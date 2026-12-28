import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (lf 286739) (lf 1387141674337476644) (lf 8120967255) (lf 3375413)) (node (lf 117110136283283) (lf 106115288604825) (lf 141302345490653) (lf 3441021)) (node (lf 1826967) (lf 11806208975238779568176) (lf 8389533805) (lf 105563317338136)) (node (lf 128105521160359) (lf 120410282221763) (lf 1711436585126035516) (lf 116561118134336))) (node (node (lf 1122437) (lf 1396149973103861798) (lf 6241869899) (lf 3408193)) (node (lf 118209782161559) (lf 855787295844221082) (lf 23891640356) (lf 12483338298)) (node (lf 15235063971) (lf 13624713411) (lf 62129856897103) (lf 109962437656616)) (node (lf 4094042157) (lf 14027432133) (lf 141303956250849) (lf 131954818023496))) (node (node (lf 1286277) (lf 35737953558569) (lf 68725987057693) (lf 3514795)) (node (lf 828750302635278472) (lf 95509714830349899919622172) (lf 132506789404873) (lf 15704563818)) (node (lf 95119098552483) (lf 117111747322053) (lf 1657386792527724592) (lf 123157382692916)) (node (lf 3288719399) (lf 123709085556937) (lf 3449251) (lf 128657222615126))) (node (node (lf 10403094675) (lf 106115288719541) (lf 69825498701911) (lf 3375473)) (node (lf 10537361557) (lf 69823350956087) (lf 131407546245291) (lf 17046683655)) (node (lf 100616656707747) (lf 126458200121538) (lf 140754200363192) (lf 136351656640566)) (node (lf 105564995944616) (lf 120960574849172) (lf 3391763) (lf 15033401440)))) (node (node (node (lf 1204357) (lf 101716973740181) (lf 8120885273) (lf 3522869)) (node (lf 117110136348821) (lf 7084382990303170461848) (lf 1013431976714698912) (lf 3383707)) (node (lf 35736342732825) (lf 141300197744829) (lf 8389501005) (lf 119856968712216)) (node (lf 8560118009301034123428) (lf 119860459299010) (lf 141304358756543) (lf 126456722931776))) (node (node (lf 73735) (lf 101717107957927) (lf 122610245001371) (lf 3547567)) (node (lf 1253401) (lf 1548349) (lf 196819964190790) (lf 13422862408)) (node (lf 12013887651) (lf 15235375299) (lf 110621361574202983892762670) (lf 123156577386536)) (node (lf 7315365933) (lf 15906480325) (lf 1157564758855909600) (lf 117661971955796))) (node (node (lf 1679533) (lf 66524279136297) (lf 123709890978005) (lf 3457381)) (node (lf 12550643867) (lf 103916399665325) (lf 128108608430249) (lf 16644087928)) (node (lf 774711505958748292) (lf 954875284611965060) (lf 141303419347177) (lf 136351522422836)) (node (lf 7449600047) (lf 131955422757064) (lf 3178761) (lf 139652339056726))) (node (node (lf 801725406134829203) (lf 106115288719529) (lf 140202833862871) (lf 3482023)) (node (lf 14832378013) (lf 12953575611) (lf 131407411962027) (lf 12482723857)) (node (lf 126455112851618) (lf 128106595147973) (lf 1040509) (lf 109963645616186)) (node (lf 12282405043) (lf 122609976533143) (lf 3178789) (lf 15436054630)))) (node (node (node (lf 1597587) (lf 103915996881045) (lf 8120868937) (lf 3473719)) (node (lf 1237015) (lf 1531963) (lf 15772475619) (lf 10201636888)) (node (lf 15101075617) (lf 7121298999747529801888) (lf 132507057873069) (lf 131951596797976)) (node (lf 8560118009301034107016) (lf 7315529805) (lf 1153061708313116862) (lf 12885917760))) (node (node (lf 1122313) (lf 828762948696850582) (lf 120960977551514) (lf 3490127)) (node (lf 84626873552489231146975240) (lf 68723570860085) (lf 131407277777123) (lf 14362386518)) (node (lf 2751766563) (lf 5704818755) (lf 140203773485287) (lf 139649252048936)) (node (lf 15906218155) (lf 7449747535) (lf 1157561459784024256) (lf 128657088397396))) (node (node (lf 139273) (lf 66524816023605) (lf 121510733455517) (lf 3424615)) (node (lf 14698111123) (lf 864795044787683500) (lf 136904835670185) (lf 17046741118)) (node (lf 56627600613411) (lf 56630687948871) (lf 9445818464107210014896) (lf 105565330604086)) (node (lf 35737416605737) (lf 5704818709) (lf 3244301) (lf 131956025983066))) (node (node (lf 46731190509587) (lf 136901614297257) (lf 14967070935) (lf 3424633)) (node (lf 1319067) (lf 17114341567) (lf 1071986469458690218) (lf 15033171985)) (node (lf 89462576903014139050622984) (lf 128107132035269) (lf 1040491) (lf 123157785346106)) (node (lf 12550856883) (lf 14430027926) (lf 3227943) (lf 15704490090)))) (node (node (node (lf 73733) (lf 846776247694688404) (lf 6510157849) (lf 3211583)) (node (lf 100615582834835) (lf 105015911276715) (lf 15772442787) (lf 12080685108)) (node (lf 2617548835) (lf 9445602263833815416992) (lf 1957999) (lf 98967321215016)) (node (lf 129205167022243) (lf 14027432139) (lf 141304358969537) (lf 119860189937736))) (node (node (lf 92369178402948) (lf 35737953558581) (lf 68725987057755) (lf 3391829)) (node (lf 6789122479188201341064) (lf 68723839311917) (lf 1071984270166999206) (lf 15033475168)) (node (lf 3020234789) (lf 97926090784102505085681668) (lf 62129856716849) (lf 109963242962996)) (node (lf 12684992677) (lf 62128917192783) (lf 3219847) (lf 139652204838996))) (node (node (lf 1204243) (lf 35737953443865) (lf 995415378645057692) (lf 3178861)) (node (lf 6241394717) (lf 1564735) (lf 1117020816129196200) (lf 14630469639)) (node (lf 56628540137507) (lf 127008023044291) (lf 2039929) (lf 119858981978166)) (node (lf 106114751766697) (lf 14765695172) (lf 3211535) (lf 126458870415456))) (node (node (lf 46732801187861) (lf 136902151184565) (lf 6510338129) (lf 3187075)) (node (lf 1269911) (lf 17114325175) (lf 1941613) (lf 92369177608216)) (node (lf 10920724719606218145800) (lf 936859236700815496) (lf 876603) (lf 136351925076026)) (node (lf 12550824083) (lf 5839167561) (lf 3457321) (lf 16644014200))))) (node (node (node (node (lf 548883) (lf 1387141674337476628) (lf 6510272537) (lf 3391797)) (node (lf 99516339658901) (lf 136902151184553) (lf 141302345490641) (lf 3473789)) (node (lf 1827007) (lf 11806208975238779568160) (lf 7584194637) (lf 109961363914776)) (node (lf 128105521160357) (lf 129206375243971) (lf 1720444884026638398) (lf 117660629778496))) (node (node (lf 1220741) (lf 1396149973103861782) (lf 122610379350219) (lf 3440961)) (node (lf 14429642899) (lf 855787295844155546) (lf 23891312676) (lf 12885426181)) (node (lf 11476983971) (lf 15235326147) (lf 62129856897071) (lf 116559507521576)) (node (lf 7315267629) (lf 14832771277) (lf 141303956250817) (lf 136352864600136))) (node (node (lf 1417349) (lf 35737953558553) (lf 68725718556749) (lf 3375461)) (node (lf 828750302635262088) (lf 106115557187765) (lf 132506789404841) (lf 16107044869)) (node (lf 99517145063587) (lf 918844288368394372) (lf 141303419363561) (lf 126455917625396)) (node (lf 7449485359) (lf 132505178579145) (lf 3482023) (lf 131955757547606))) (node (node (lf 12013707411) (lf 101717107974313) (lf 123710025195735) (lf 3408241)) (node (lf 12684861595) (lf 69823216705591) (lf 130307900334283) (lf 10200743953)) (node (lf 127004935774371) (lf 1646665) (lf 17181909176) (lf 12214829110)) (node (lf 131953275011240) (lf 120960574849172) (lf 3522835) (lf 139653010145376)))) (node (node (node (lf 1335429) (lf 103915996995733) (lf 6510256201) (lf 3359031)) (node (lf 6641530511650192507012) (lf 9150449853405433594024) (lf 1153045214564941984) (lf 1089543)) (node (lf 53330676293657) (lf 141300197744825) (lf 8389500973) (lf 123155503644696)) (node (lf 8560081976655523119240) (lf 128656552321218) (lf 140754603065566) (lf 128655746220096))) (node (node (lf 188423) (lf 105015642742935) (lf 122060556427466) (lf 3195205)) (node (lf 2214797335) (lf 35738222026805) (lf 196819964190758) (lf 14227767301)) (node (lf 15235113123) (lf 1017924579749298371) (lf 132507192090855) (lf 128654135607336)) (node (lf 11879686315) (lf 15906611405) (lf 1157564758855909568) (lf 119860995244116))) (node (node (lf 112161730035844) (lf 66524279136281) (lf 123709890977997) (lf 3539301)) (node (lf 14698127515) (lf 103916399665309) (lf 136905372803273) (lf 1015813)) (node (lf 810740302977712260) (lf 1630279) (lf 132507057856721) (lf 12080611380)) (node (lf 1450033) (lf 131956429430988) (lf 3227913) (lf 123159932829786))) (node (node (lf 1220629) (lf 106115288719513) (lf 15101321431) (lf 3252619)) (node (lf 12684861589) (lf 140200686117051) (lf 131407411765419) (lf 12885426193)) (node (lf 126456052383911) (lf 110514274869385) (lf 1024107) (lf 116560715481146)) (node (lf 12550840499) (lf 14899929286) (lf 3195173) (lf 139653412798566)))) (node (node (node (lf 1597603) (lf 846777897163571364) (lf 5704851481) (lf 3522871)) (node (lf 47832447000599) (lf 105016045559987) (lf 15504007363) (lf 11274616837)) (node (lf 123708011454621) (lf 9445602264933595545776) (lf 131957302051020) (lf 136349643374616)) (node (lf 102815948431523) (lf 6241755205) (lf 140203706269886) (lf 139650862661696))) (node (node (lf 40134926082057) (lf 855785096552431766) (lf 122060489179290) (lf 3178833)) (node (lf 84122774184073) (lf 35738221977645) (lf 128108608643271) (lf 14630469637)) (node (lf 3020202019) (lf 5167980613) (lf 131957436268774) (lf 100067638165556)) (node (lf 11879686309) (lf 7449731143) (lf 3162371) (lf 131955623329876))) (node (node (lf 270353) (lf 31339638497305) (lf 123709890928845) (lf 3457383)) (node (lf 14698373275) (lf 864795044787683484) (lf 1117024664621465800) (lf 10200743943)) (node (lf 56628003282983) (lf 118210990497987) (lf 9445818464107209818288) (lf 109963377180726)) (node (lf 62126769446957) (lf 51132995510293) (lf 3260685) (lf 136354072559706))) (node (node (lf 46732801122323) (lf 136901614297241) (lf 17114587355) (lf 3449251)) (node (lf 1319063) (lf 12819325111) (lf 1071986469458493610) (lf 15704342545)) (node (lf 10920724719606218145828) (lf 114912455598217) (lf 1040475) (lf 126456320278586)) (node (lf 12282388643) (lf 122060220711062) (lf 3375401) (lf 139653681234026)))) (node (node (node (lf 172037) (lf 846777897163456660) (lf 8120967193) (lf 3277119)) (node (lf 118207768879251) (lf 105015911211163) (lf 1053968771877191842) (lf 12214255621)) (node (lf 11208532131) (lf 1597507) (lf 62129856929895) (lf 100066832859176)) (node (lf 102266125508770) (lf 13758980293) (lf 141304358904033) (lf 123158724870216))) (node (node (lf 109961364447364) (lf 31339772813353) (lf 68725718605909) (lf 3195229)) (node (lf 720660063086346376) (lf 68723839311901) (lf 1044962122311188646) (lf 15435874309)) (node (lf 3557105701) (lf 112713432342723) (lf 1657386792662171728) (lf 116560312827956)) (node (lf 15906218149) (lf 62128917192781) (lf 3227907) (lf 119861129461846))) (node (node (lf 1543675923) (lf 66524816023593) (lf 1008927826794610844) (lf 3342701)) (node (lf 4093878293) (lf 35738356244535) (lf 1117024664621220008) (lf 15033171975)) (node (lf 56628540203047) (lf 117661167575234) (lf 25233924152) (lf 123157516910646)) (node (lf 132503030833321) (lf 120960574849172) (lf 3244303) (lf 128657893703776))) (node (node (lf 83418980732527781374738436) (lf 101716973658265) (lf 6510321745) (lf 3219847)) (node (lf 1564827) (lf 1581121) (lf 7584194667) (lf 98966247473176)) (node (lf 10920724719606218129416) (lf 1044945627757707400) (lf 745531) (lf 12483264570)) (node (lf 6863008549520194945170) (lf 8120885333) (lf 3522857) (lf 139654620758136))))) (node (node (node (node (lf 548899) (lf 1387139475112755220) (lf 8120885321) (lf 3424565)) (node (lf 117108525703317) (lf 136902151184537) (lf 141302345474257) (lf 3539325)) (node (lf 999903581619568790) (lf 11806208975238511067168) (lf 7584194605) (lf 116558433779736)) (node (lf 128104447385737) (lf 129207314784459) (lf 141304358887647) (lf 119859653066816))) (node (node (lf 1351813) (lf 1396146674501730326) (lf 122610379350171) (lf 3473729)) (node (lf 118209782145171) (lf 846779546229620890) (lf 195720318058532) (lf 12885991488)) (node (lf 12013854883) (lf 13624729795) (lf 69826572574799) (lf 117659019165736)) (node (lf 4094009381) (lf 15906513101) (lf 141303956119745) (lf 13422788680))) (node (node (lf 1417373) (lf 66524816023607) (lf 68725718556701) (lf 3391845)) (node (lf 1269787) (lf 106115557187757) (lf 136904835915977) (lf 16107217008)) (node (lf 99517413499043) (lf 954873085387358340) (lf 132507192074417) (lf 128654940913716)) (node (lf 4228243495) (lf 132506252353737) (lf 3547567) (lf 136353804124246))) (node (node (lf 12013723795) (lf 101717107974297) (lf 140202833862875) (lf 3441009)) (node (lf 14832345243) (lf 11732696719620923932718) (lf 130307900137643) (lf 12080021521)) (node (lf 127005875298467) (lf 44535120453701) (lf 16712007864) (lf 139650191573046)) (node (lf 131954281685164) (lf 1761367) (lf 3227925) (lf 128658296356966)))) (node (node (node (lf 1597573) (lf 99517816152213) (lf 8120967253) (lf 3408183)) (node (lf 7822122132367603810436) (lf 9150449853405433594008) (lf 1153045214564843680) (lf 1089553)) (node (lf 12953329817) (lf 141300197728441) (lf 110016824881924623630434348) (lf 126454038577176)) (node (lf 8560118005452542083208) (lf 1679437) (lf 140754603065534) (lf 131954281152576))) (node (node (lf 319495) (lf 855785096552530086) (lf 122060556427418) (lf 3342661)) (node (lf 3825410071) (lf 35738222026797) (lf 1612349146650951718) (lf 14228168788)) (node (lf 8338730055520019054755) (lf 1613893) (lf 140203907735787) (lf 131952670539816)) (node (lf 11611234469) (lf 8707854109071898132676) (lf 1157564758855778496) (lf 123159530176596))) (node (node (lf 647215) (lf 35737953542185) (lf 123709890977949) (lf 3359079)) (node (lf 120409073885339) (lf 106115557138605) (lf 136905372803241) (lf 1089660)) (node (lf 810742502000967812) (lf 56630687899719) (lf 141303419314385) (lf 139650057355316)) (node (lf 35737416622121) (lf 1744981) (lf 3178765) (lf 126458467762266))) (node (node (lf 29138736029715) (lf 136902151184567) (lf 17114603743) (lf 3375481)) (node (lf 14832345237) (lf 12953575607) (lf 129207851638955) (lf 13422362641)) (node (lf 126456052375714) (lf 128107132035271) (lf 1024091) (lf 117660227125306)) (node (lf 12148170915) (lf 122060220711062) (lf 3227941) (lf 131957099724906)))) (node (node (node (lf 106663500726404) (lf 846777897163571348) (lf 8120868889) (lf 3178813)) (node (lf 47832446984211) (lf 103916399648939) (lf 15504007331) (lf 11275378728)) (node (lf 123708011454617) (lf 9445602264933595545760) (lf 131957302050988) (lf 10201563160)) (node (lf 129204227498147) (lf 7315497029) (lf 141304358969585) (lf 116561655005256))) (node (node (lf 79791760533807327459983364) (lf 855784546461073558) (lf 1810525) (lf 3211601)) (node (lf 101715094462601) (lf 35738221977629) (lf 128108608643239) (lf 14630821978)) (node (lf 3557072931) (lf 5704851525) (lf 139654084813030) (lf 102266661453876)) (node (lf 12685025453) (lf 100949364644900102929465414) (lf 3187075) (lf 136353669906516))) (node (node (lf 401425) (lf 66524279119913) (lf 123709890928797) (lf 3506535)) (node (lf 120409073868947) (lf 864795044787617948) (lf 1117024664621465768) (lf 12482723847)) (node (lf 56628540153895) (lf 127007083520195) (lf 1859763) (lf 116560447045686)) (node (lf 62126769446953) (lf 1531274456545656852) (lf 3326221) (lf 14630748250))) (node (node (lf 29139004497941) (lf 106115288703145) (lf 17114587351) (lf 3473785)) (node (lf 1564833) (lf 140200551866551) (lf 1062978719843958954) (lf 1015825)) (node (lf 10920688686960707141640) (lf 128106595131529) (lf 1040443) (lf 128655343566906)) (node (lf 12282388627) (lf 122060220711062) (lf 3408169) (lf 16107143280)))) (node (node (node (lf 303109) (lf 1499191) (lf 8120770585) (lf 3350935)) (node (lf 12282175639) (lf 102816351084699) (lf 7315431461) (lf 12214902838)) (node (lf 11476967587) (lf 4765294659) (lf 62129856929871) (lf 102265856147496)) (node (lf 128654404575394) (lf 14832738507) (lf 141304358904001) (lf 126457259802696))) (node (node (lf 109962438189188) (lf 31339772813337) (lf 68725987057749) (lf 3277149)) (node (lf 828750302635278484) (lf 68723570810925) (lf 1071983720075411622) (lf 15436128358)) (node (lf 3557138469) (lf 117111478853827) (lf 1657386792662171696) (lf 117659824472116)) (node (lf 15906349229) (lf 62128917192777) (lf 3350935) (lf 123159664394326))) (node (node (lf 1234000593027235859) (lf 66524816023577) (lf 1826911) (lf 3285391)) (node (lf 6241361941) (lf 69823350956091) (lf 1925227) (lf 15704342535)) (node (lf 88858040197222780681601030) (lf 126457260597442) (lf 141303956185273) (lf 128655075131446)) (node (lf 132504104607917) (lf 14765695124) (lf 3260687) (lf 131956428636256))) (node (node (lf 99516071190675) (lf 136901614280873) (lf 53332555735073) (lf 3391869)) (node (lf 1826971) (lf 35738356260913) (lf 68727060930667) (lf 100065759117336)) (node (lf 97318121824421) (lf 1044949476249747592) (lf 8389500989) (lf 139650460008506)) (node (lf 1482805) (lf 5839167513) (lf 3178801) (lf 17046683772))))) (node (node (node (node (lf 9518817198302440767492) (lf 11363464596172608667668) (lf 5839069209) (lf 3473717)) (node (lf 117110136316053) (lf 136901614182553) (lf 1153045214564942032) (lf 3359103)) (node (lf 1318945) (lf 11806208974138999439392) (lf 68727060930605) (lf 117657945423896)) (node (lf 6789194545579406164104) (lf 129207314768067) (lf 141304358887615) (lf 123158187999296))) (node (node (lf 1613957) (lf 105015777091763) (lf 121510733373595) (lf 3522881)) (node (lf 14429905047) (lf 855786745484361882) (lf 1892455) (lf 13422362629)) (node (lf 15235080355) (lf 15235342531) (lf 69826438291535) (lf 119858042454056)) (node (lf 7315234853) (lf 14832738501) (lf 141303419248833) (lf 139651399532616))) (node (node (lf 1679517) (lf 31339772715033) (lf 105180088500219139439820828) (lf 3424613)) (node (lf 50029725442067) (lf 106115557187741) (lf 136904835915945) (lf 16643981317)) (node (lf 99517413531813) (lf 954875284410613892) (lf 141303419363537) (lf 131953475846196)) (node (lf 7449468967) (lf 123159329734856) (lf 3383707) (lf 14362312790))) (node (node (lf 12013756563) (lf 136901614297269) (lf 15101321435) (lf 3457393)) (node (lf 10805813397) (lf 106115691405495) (lf 131407411962059) (lf 12214255633)) (node (lf 100066833784994) (lf 12101424440460528091144) (lf 140754200363192) (lf 105565599039546)) (node (lf 131954281685160) (lf 52232641372183) (lf 3490073) (lf 131956831289446)))) (node (node (node (lf 1335443) (lf 103916265447573) (lf 6510256153) (lf 3424567)) (node (lf 7822230220957683957892) (lf 9150449853405433495704) (lf 1153045214430625952) (lf 10200743941)) (node (lf 15100813465) (lf 141300197728417) (lf 132507057873101) (lf 128653061865496)) (node (lf 8560118009301034123400) (lf 5436448837) (lf 140754602934462) (lf 136352327729216))) (node (node (lf 581639) (lf 855785096552530070) (lf 999920078253801626) (lf 3408201)) (node (lf 2214797333) (lf 68723839311931) (lf 196819494158374) (lf 14362001413)) (node (lf 1351717) (lf 5167947843) (lf 140203907735783) (lf 11275305000)) (node (lf 12684992683) (lf 5436465223) (lf 1157564758318907584) (lf 126458065109076))) (node (node (lf 1216014783430656006) (lf 35737953542169) (lf 121510733455565) (lf 3408231)) (node (lf 12550627475) (lf 106115557138589) (lf 132506789159081) (lf 17046683653)) (node (lf 1368103) (lf 56630687883331) (lf 9445818464107210014928) (lf 102266795671606)) (node (lf 62126769446959) (lf 6241820741) (lf 3195149) (lf 128657491050586))) (node (node (lf 29139004465171) (lf 101717107875993) (lf 140202699612375) (lf 3408249)) (node (lf 14832607389) (lf 140200686117047) (lf 1071986469458690250) (lf 14630469649)) (node (lf 1384489) (lf 128106595147913) (lf 1024059) (lf 119859250413626)) (node (lf 12148170899) (lf 14899929238) (lf 3162407) (lf 136355146301546)))) (node (node (node (lf 1089541) (lf 828761849185206420) (lf 8120967241) (lf 3277117)) (node (lf 10268893331) (lf 103916399583387) (lf 15772442819) (lf 12080021509)) (node (lf 1335331) (lf 9445602264933595480224) (lf 131957301805228) (lf 139648178307096)) (node (lf 129205167038635) (lf 7315628109) (lf 141304358969569) (lf 117661166649416))) (node (node (lf 110512261243017) (lf 1515577) (lf 53332555817045) (lf 3342673)) (node (lf 101715094446217) (lf 68723839311925) (lf 1071984270166999238) (lf 15033171973)) (node (lf 29140078370853) (lf 5704884293) (lf 1974385) (lf 105565196386356)) (node (lf 15906250925) (lf 1712209) (lf 3195139) (lf 14228095060))) (node (node (lf 663569) (lf 66524279119897) (lf 1008927827197264028) (lf 3539303)) (node (lf 4093911069) (lf 864795044384964764) (lf 1080992019110232232) (lf 13422362631)) (node (lf 56628003266595) (lf 127008023060679) (lf 1851570) (lf 117659958689846)) (node (lf 91880723694654925561987088) (lf 121510330671253) (lf 3162383) (lf 139652607492186))) (node (node (lf 46732801155093) (lf 106115288703129) (lf 1843297) (lf 3539321)) (node (lf 1826977) (lf 17114325179) (lf 1071985919098699946) (lf 17046683665)) (node (lf 10920724715757726105608) (lf 1044949476249747652) (lf 876635) (lf 131953878499386)) (node (lf 12550824099) (lf 6510272597) (lf 3424553) (lf 139654083887216)))) (node (node (node (lf 565253) (lf 34638307581975) (lf 1794139) (lf 3375425)) (node (lf 14429659287) (lf 855787295844221098) (lf 23891640388) (lf 12482723845)) (node (lf 12013838499) (lf 13356277955) (lf 69826572574823) (lf 105564391079976)) (node (lf 3288703013) (lf 15906480331) (lf 141304358772929) (lf 128656283091016))) (node (node (lf 9887797121271134814212) (lf 66524279136309) (lf 68725987057741) (lf 3490145)) (node (lf 828746454143238280) (lf 68723570810909) (lf 136905372803303) (lf 15704342533)) (node (lf 88253503491431971867082756) (lf 117111747289283) (lf 1657386792661942320) (lf 119858847760436)) (node (lf 8707709976289488486564) (lf 101553310987325458780586000) (lf 3416479) (lf 126458199326806))) (node (node (lf 10134659219) (lf 66524279021593) (lf 53332690034767) (lf 3342703)) (node (lf 10805813403) (lf 35738356211759) (lf 131407546245323) (lf 1015815)) (node (lf 88859811084653856798556166) (lf 126458200129735) (lf 17181909224) (lf 131953610063926)) (node (lf 132504104607913) (lf 14295793812) (lf 3326223) (lf 136354475212896))) (node (node (lf 117108257235091) (lf 136901614280857) (lf 12986944728738600452128) (lf 3416479)) (node (lf 1564823) (lf 35738222010417) (lf 8389501035) (lf 102264782405656)) (node (lf 101716168335497) (lf 1044949476249731208) (lf 8389369917) (lf 109964048269376)) (node (lf 33538930286629) (lf 6510272585) (lf 3211569) (lf 33538930286629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ed43e283f70fbd 0x10341fd87bc8fff 0x1ea420087ac9003 0x1ffe3ff88019002) (w 0x200e11f82450e6d 0x200c3a882510e65 0x1004202879a900b 0x1ef420b8796900f)) (q (w 0x9443a84807900e 0x202e04382169013 0xf7a406c08707bd 0x2841f8480f8102) (w 0xc8c19084ee9023 0x20562e086809027 0x176240bc5d9009d 0x1c02785b70cf6))) (q (q (w 0x206e0ac815b1033 0xa8240ec35707d5 0x12a240fc1eb0586 0xcfc1ec48218c9a) (w 0x2096344860a9047 0x20a611088278cda 0xfc2d986790b99 0x125c24c80149057)) (q (w 0x125c1c384f4905b 0x16ce2d98006905f 0x173a418c51b0955 0x173e01f85b98b72) (w 0x15a43f045d98bb2 0x20d62b687e09067 0x20cc3f148378f96 0x20ee07d829e9073)))) (q (q (q (w 0xf7a41ec0d3106d 0xcb41ef483f80d6 0x6f41cf804a9083 0x20da421c4f109ee) (w 0x11cc2194845870e 0x21143f0856d0f96 0xa9c0fb81f9002a 0x1f8c41e86b905ee)) (q (w 0x4f441548459066 0x171c410482b800e 0x211e268855e9043 0x80a424c4910aad) (w 0x20e2425c5bf0c06 0x20da426c83708e6 0x13ba41bc84d0866 0x20f441b484d8756))) (q (q (w 0x20f60aa8220906f 0x1922427c0930445 0x19d424f86498b86 0x214e1fc879a90a3) (w 0x10b242ac2e90541 0x11cc00a885781aa 0x15b43f187cb070e 0x21140cc86b90ad2)) (q (w 0x40c2164859906e 0xa8242ec2a110b7 0x3540fc82f701de 0xe1400a804b10b2) (w 0x15b43f187cb070e 0x6640cb86b90ad2 0x20de3f08837108a 0xbdc422c4750b25))))) (q (q (q (q (w 0x217e334865290b3 0x25440d48618c22 0x219633f866e90c7 0x12542ab48678c8a) (w 0x193434485f290d3 0x12ac436c17310d7 0x8e40ea81550276 0x1f6c2b587e090df)) (q (w 0x162a41bc83710e3 0x66427b48738b2a 0x21de166804a90eb 0x128a43cc5970ac5) (w 0x1a24326487b866a 0x21fe257860110fb 0x220611d8155040a 0x8c2441c35707e1))) (q (q (w 0x180a442c1e904ce 0x1914251486590ca 0x22261368562910f 0x17c2445c26d0ac1) (w 0x15a436545f18cd6 0x223e2cb888d8d9e 0x1992443c5bf110d 0x19b2448c6710ce6)) (q (w 0x1a24343489390fa 0x1b3c2b986b28d0f 0x22561f7846908c6 0x128c44bc6490c0d) (w 0x159244dc2051133 0x19fc31c489d84fa 0x227e2cc888c8c73 0x228633f86030409)))) (q (q (q (w 0x171430448a38cde 0x2296224842c8c13 0xc62453c3870865 0x11a41f741df83be) (w 0x7a4130822e88d3 0x22ae175881e9153 0x17d2456c8250c01 0x16942af48af910e)) (q (w 0x19f633f867c9163 0x17e2459c1770d25 0x99c11745f98b86 0x217c25548b583d2) (w 0x8ba45cc675116f 0x140425048bb83e2 0x22fe2ba869e917b 0x1aec0ea84bf0d85))) (q (q (w 0x7400c815502f6 0x230e268889c9183 0x1aec26881550d25 0x171c336855a918b) (w 0x19c62e086708b8f 0x187a462c8831189 0xfca463c60b0d12 0x132c2af48c986ae)) (q (w 0x179e32085e69197 0x233611088250be5 0xfba467c67f0c89 0x19fc30148d188c6) (w 0x228e451855a91a7 0x22ca46ac2790ac5 0x22ce00e801909a2 0x188230ac6150581)))))) (q (q (q (q (q (w 0x99c2b148d791a6 0x236e1a584a891b3 0x17d246ec4bf0abd 0x22bc0bd48df919e) (w 0x1a4c35186c303aa 0x157c138826d0996 0x7c00e80190ac6 0x7c417a82a0915f)) (q (w 0x22ee17388ba91c3 0x12a2471c51f0955 0x205430248e58a3e 0x22a617788a891cf) (w 0x23a600f801d0945 0x23ae33785bf0c8a 0x1adc353888f115d 0x19cc2fb48af8d8e))) (q (q (w 0x23ae475855a8bef 0xfba2fdc5c50bf5 0x15b435988ed88de 0x23a2477c88d0d96) (w 0x23bc35748f191be 0x22bc34d48ef8122 0x24c2048403080e 0xd72056c0ad11de)) (q (w 0x22ec45f48af863e 0x23be06a8432917f 0x16f602785bd0bbd 0x177e0f582c30425) (w 0x1b2a0efc27503bd 0x35403448f3856e 0x7ac2ab882d0102 0x15c434f86b30d7e)))) (q (q (q (w 0x1afe00b85750ae6 0x186a416c34d0951 0xfba2eec5dd0cba 0x23c4459461b88ea) (w 0x23c643e86429167 0x5da47ac1b9042d 0x221434d48c19182 0x1aec0a7815511ef)) (q (w 0x230c26288b30d26 0x81e44b82068d77 0x5c410f88f30601 0x642ca86c303aa) (w 0x19fc2fa4171803a 0x7400c88c0843f 0x23ce29688729183 0x17d431081711119))) (q (q (w 0x1a4c10286030b7e 0x9cc14386970d36 0x1a3c00e801b04fe 0x1b1c44f86a3015a) (w 0x22362b286c682e3 0x5c636381710ac9 0x24430d86bf0d9d 0x53c46288f68d7f)) (q (w 0x165c36748b39166 0x102c36586b70ad2 0x22cc35586a7118b 0x1b1c0b880910d7e) (w 0x1abc1ff86a69167 0x1adc04888b30d76 0x5c63638171111e 0x6c0b8889b0d2d))))) (q (q (q (q (w 0x158a0b8c01f003a 0x230434946bb84fe 0xa14143869b0d46 0x16fc2b185f504e6) (w 0x1aec34b82050c06 0x5c400e801b0abe 0x5c636380ad0d1e 0x17d4442814f02e9)) (q (w 0x9040ea85bf0d36 0x23a434986c30c8a 0x7400c88c30996 0x1afc46286aa82eb) (w 0x8dc44681750d4e 0x1b1c0b8889f0d46 0xffc35746bf8122 0x22340ba86a70d7e))) (q (q (w 0x1a8c0b882370122 0x1b1c44786b7113e 0x1afe11b856482eb 0x1aba442c6c702e2) (w 0xd9c1ff834b07e2 0xef432285bf0c5e 0x133435386c30946 0x934349888509a2)) (q (w 0x7400c81750d2e 0x1a8c0b88091003e 0x1b1c44786b7113e 0x1b1c0b882370ac6) (w 0x16fc337855a82e3 0xd9e20b86b682eb 0x2122317c8eb02e1 0x5d430146c383d6)))) (q (q (q (w 0x1b1e00d88a282eb 0x21c35182510d2d 0x24406080bf022a 0x8dc0b880ad0d1e) (w 0x9ec08780c0910b 0x2b43478091006e 0x223420686b6911b 0x2fc04386ab02e2)) (q (w 0x1a3c048803704f6 0xfec355488d815a 0x1a5c36381708d57 0x1b1e11b801d111a) (w 0x1b1c06080f707dd 0x244056868f006e 0x1abc20086b68d8f 0x228a35bc1710d8e))) (q (q (w 0x7400d86b7110a 0xdc446869702e2 0x5c435580ad0d1e 0x5c2056c6c70d5e) (w 0xd9e05686a706ce 0xd9e1b380911129 0x2b4353840502e1 0x156a056c3670d5e)) (q (w 0x96c31743678cea 0x1a3e0b880ad0d26 0x22fa10fc21f0c05 0x1a6c45486cf046e) (w 0x18bc12a86970492 0x1a8c0b880ad0d26 0x163a056c0910d1e 0xe9c1a3417185de))))))) (q (q (q (q (q (q (w 0x18be0b384ba8c07 0xb46169804505a1 0xb4e190839b068d 0x80a347c8970941) (w 0x16d42d9469380ee 0x16d619a849e8b67 0xfa34bc13b10f5 0xaac18145cd8b9a)) (q (w 0x1a8e03a82028d37 0xef429d88210cc1 0x176402746a7869a 0x16de33d85b68bb3) (w 0x12ba355c8270445 0xb6c11146af82aa 0x127a363c0930d6f 0x98418c43338666))) (q (q (w 0x209e1de85409043 0x191a442c3bd0a75 0x191c2504815902a 0x1714313488d8b82) (w 0x189e24d85568b8b 0x1282447c38b0865 0x16fe33785bf0c8a 0x14f2322c5190951)) (q (w 0x4424d489583aa 0x564255489b801e 0x228e05080c0913f 0x128a454c06b07a9) (w 0x225c43d43d187a2 0x194243dc13b0402 0x19cc30746518ce6 0x22ce0aa84aa8c1f)))) (q (q (q (w 0x22fe1ab84c506f9 0xa9a460c4f9093d 0x184411044e989d2 0x12822e1c6530b86) (w 0x20410c48c58276 0x2106035884091d7 0x21d2322c34b0c89 0x4ec10048758932)) (q (w 0x159413685ae91ef 0x23ee04380c291f3 0x198247ec1eb0541 0x9442ad46618d12) (w 0x23fe28085808d13 0x24062e0860511ed 0x1282481c501093d 0x1814101490589f6))) (q (q (w 0x223a2e0c5c100d6 0x18fa447c01101aa 0x194c254463f8c82 0x176c02746538cd2) (w 0x241e0f785568bb7 0xc42333c6690ccd 0x14042da46698502 0x242627682a68b6b)) (q (w 0x88a485c5010a75 0x18a4309490d848a 0x171e2e3860a8c27 0x158a305c4ed0865) (w 0x19cc323490f8b32 0x244e0f885569223 0x19cc1968647093d 0x24560ea85408c8f))))) (q (q (q (q (w 0x4de09b82b30401 0x245e011802707c1 0x23c625488f1093d 0x23c248cc3210715) (w 0x225c10048f1869a 0x247609d849f1237 0x23122ebc6790bad 0x157a48dc13b1236)) (q (w 0x102c3b8491f899a 0x9c1ef49218ed2 0x165446e49238046 0x5542e184a8924b) (w 0xfba493c2410b87 0x16542af492981fe 0x24b616d82209257 0x274117492f8482))) (q (q (w 0x3ac046493185da 0x14ea499c2170426 0x24d61de851b09fa 0xc2618683090459) (w 0x3fc49bc10307dd 0x5960b282349273 0x24ee3db85690f71 0x144e28980490a29)) (q (w 0xa9c14f80e31085 0x14562b487b681c7 0x169449ec4d10acd 0x1936330864c927f) (w 0xedc1bc46618a76 0x1ec42b587b69283 0x25061a589409287 0x164a4a2c56d0f55)))) (q (q (q (w 0xd4c1f5494788de 0x252e26885649293 0xb924a6c199053d 0x1484291804f0bba) (w 0x253e28c85928bbb 0x3024a8c1ad053d 0x4740a64953806e 0x18ae33d862a92ab)) (q (w 0x17fa4abc2a9053d 0x16e60eb803f0b72 0xfaa2dbc5b7000d 0x10e43d545ff88c6) (w 0x256620b87ac8873 0x8824adc4050f51 0x13a0e4c1c9038e 0x1444025404f8bae))) (q (q (w 0x19cc30245d78a1e 0x19ce01b80c28c0b 0xb5a4aec23d109d 0x3bc22d895f8092) (w 0x42c127830292c3 0x25960d581e492c7 0x2462169c02705a5 0x940a549198736)) (q (w 0x52601281488297 0xd220a6c0250299 0x9c1a14349804e 0xd1e01383468687) (w 0x232047c023011d 0x8c045408d8046 0xd1601383448117 0x177a301c0270c05)))))) (q (q (q (q (q (w 0x6b44aa496784f2 0x6600c803492ab 0xce201ac057077d 0xb40ae4339803e) (w 0x57e016815e82bb 0x75a09fc01d027d 0x6c03d41d780aa 0x1ee13589308037)) (q (w 0x20b20b2c1f302c9 0xb440d43bf8a36 0xae01588629037 0x1a2eec51f0bb9) (w 0x174c01f40078b76 0x17462e8803e8b77 0x17201fc5d5007d 0x178402e45d38bc6))) (q (q (w 0x190431883b480bb 0x174e31485d2876b 0x17ba02ec67f00b9 0x19ec2f545d58cf2) (w 0x178e33d863a8bc3 0x17922e5c66b0b95 0x19ac2f645e58cd6 0x1e33580068bd7)) (q (w 0xfa2ddc65d0b75 0xa400c403f8c3a 0x8401d401980a2 0xe601080388053) (w 0x255201dc0210079 0x1a2c00a403d804a 0x17be34680148bdb 0x5230ec6b50029)))) (q (q (q (w 0x1a5400a46298d42 0x18ee35e80148c63 0x52320c6910029 0x1aa400a465d8d32) (w 0x19e636080148cd7 0x5233dc6d10029 0x1ae400a467f8d92 0x1b3636680148d6b)) (q (w 0x52431c69d0029 0x1ab400a49318d4a 0x25a6358801492ab 0x624b5c6c50029) (w 0x9040aa81790806 0x884463830092db 0x25be16d824102aa 0x25c60858259060d))) (q (q (w 0x6c627781b109ed 0x23da4b9c3870655 0x13142b24975849a 0x8540dc814892ef) (w 0x25ee0408979842e 0x108c22881b10095 0x13bc0d8851692fb 0x1cf4200874892ff)) (q (w 0x100c38949818e82 0x25ea4c1c7df0f8a 0x25fa4bdc00f03de 0x25a24bfc321067e) (w 0x1c1a4c2c6b50802 0x1dba4c3c4010836 0x262e2b689898ade 0x25f24c6c0a5045d))))) (q (q (q (q (w 0x3b41ec497d889e 0x1024385498f87be 0x1d624c3c9870f7a 0x1bf24c8c7090126) (w 0x1be24c9c2590482 0x264e4c9871b0486 0x85410d81ed0291 0x155c0908212932b)) (q (w 0x261c4c1499783da 0x266619e83789307 0x1f7c38984190f45 0x1e6c20d87029337) (w 0x105c20e870a933b 0x155a20ec99b133a 0x15a43be499b892e 0x13ba4cfc56f133b))) (q (q (w 0x155a4d0c5430a92 0x269624c89a383da 0x269e0128023042d 0x1cc43f586af0ec9) (w 0x140427f87ec9353 0x13fe27f849e9357 0xb8e16e82e30ea1 0x15b44d6c56b0f9d)) (q (w 0x11fe085847e935f 0x26c62b7856b0ee9 0x26ce27b81b10335 0x8524dac5d709dd) (w 0x1f024dbc089059e 0xee42ec49b98ad6 0x66407145d98776 0x5419383f09377)))) (q (q (q (w 0xf7c18f83f0937b 0x25d61558974937f 0x270638c823f0e35 0x270412482550e65) (w 0x95439b49c18ab6 0x94438c471f8e3e 0x22da38fc71f04b6 0x7cc0b448b782aa)) (q (w 0x271614285629387 0x157a4b7c1d512dd 0x12fc2b049c7898a 0xfdc1ff87949393) (w 0x272c42987ac9397 0x1fb41de879e90a7 0x27360ea89709397 0xfba4e7c0a1045d))) (q (q (w 0x210410249d18142 0x210646788d30946 0x196a4e9c71f0ab5 0x81201fc50d007e) (w 0x22b44ba465b912e 0x275629584b6915b 0x14ea0bac1750401 0x13c21ddc5030776)) (q (w 0x80a4ebc499032a 0x1dc4b189d991ae 0x27764e2869093b7 0x71c0b949df80ee) (w 0x1540bd41c78386 0xb6c3b249e180a2 0xaac4ed49e38f26 0x2796207871693b7)))))))) (q (q (q (q (q (q (q (w 0x1ff24f3c1230335 0xa444cf49e98aea 0x28405f49e993d2 0x111c2dd863c93d7) (w 0x10e621e84388c7b 0xc0a4f6c4010f91 0x156a4f7c2af0216 0x22a414c1551052)) (q (w 0x5da4f8c0e100c2 0x3f421849f38276 0x27de24c855693eb 0xaac4b149f983e6) (w 0x27f60fa855693f7 0x10aa00dc5e50035 0xda41a145e593ea 0x93c4ed49f5863e))) (q (q (w 0x15e02b85d893b7 0x1c822ecc8e70405 0x10343dc48e7877a 0x28064f883e093ff) (w 0x280e190839b0685 0xc120a8c1510955 0x150212cc2590216 0x205c02b85cf0a06)) (q (w 0x281e25f8564940b 0x14ea00cc5c90031 0x4ec4f04a098cc6 0x241609d890493c3) (w 0xd0a505c44907b9 0x114c4fa4a0d863e 0x1a4a507c3dd07be 0x16944444693849e)))) (q (q (q (w 0x28462d289c49113 0x2742003c073000d 0x21941014a1388c6 0x28560ee855290cb) (w 0xfc250bc05f0115 0x4540614a19915e 0x28762ad87f89437 0xdea4d9c5551365)) (q (w 0x26dc43b4a1f806e 0x1b6036820290ef 0x288611181c50449 0x288e24984950cf1) (w 0x177a4e2c5991389 0x99c1164a2584ee 0x275624889d4944f 0x1dc2415c1351055))) (q (q (w 0xa7a514c56f106e 0x28840274a2b85ea 0x22544678662945b 0x28c609d888c945f) (w 0x156a519c0f10911 0x25ba51ac53b1122 0x17741104a37855e 0xadc43e88250956)) (q (w 0x231448d81550c86 0xa840d782a68bbb 0x212e425860c9473 0x127a51dc8990401) (w 0xd8251ec6811222 0xd4440c4a3f863e 0x21c10a4819869e 0x290e09e84a09483))))) (q (q (q (q (w 0xae628582b90b01 0x1ab2285c40f0d59 0x15bc3504a4587ee 0x1b42524c1eb148f) (w 0x29362cc8a4b8ad2 0x1654527c50112d5 0xadc2b485810da2 0x15bc31481eb0cba)) (q (w 0x2946006800b0012 0x132c318887b0d51 0x340058009099a 0x1ae41fb86b094a7) (w 0x291e0f88a4694ab 0x163a52bc56b0d81 0x296e1758a598b32 0x291252ec5310b19))) (q (q (w 0x291635886b91246 0x297e06180f3017d 0xc02530c36106f1 0x4ec0ea888d0c46) (w 0x291e5238862911b 0x1b3452288791495 0x8dc004800b001a 0x3452486cc94c7)) (q (w 0x1b32524c0090016 0x43c0614a658ade 0x2914011802114cf 0xb84280888c94d3) (w 0x165c2d086d112d6 0x9cc34e8a4514c6 0x1a9415b82870c62 0x19743668a69050a)))) (q (q (q (w 0x2c004800d1492 0xc1c4808622948b 0xa1c3188a6303aa 0x1b3414286a5056e) (w 0x240068a490cba 0x292a480ca690016 0x2ec08080ff0b1e 0x294c4b58901020e)) (q (w 0x1a9415b8a450abe 0x8c0108a69050a 0x248c3568a630d9a 0x240068a490cba) (w 0x165c52549018016 0x24041fe8640948b 0x2435889230d5a 0x1ae2480c00d0016))) (q (q (w 0x24c44588a638816 0x2c0048203056e 0x29a649186ad001a 0x18c447bc2b711ed) (w 0x159414282870d4a 0x2453480770d22 0x248c356800d0016 0x1ab434b86a894d3)) (q (w 0x104c32046979246 0x340058009050e 0x1594535c9230d5a 0x181c32486970d2a) (w 0x234234bc6a914d2 0x1ae4231842d01f2 0x10d421d843d0c3a 0x80c302868114a2)))))) (q (q (q (q (q (w 0x2414186a5056e 0x248c356800d0016 0x22045234a519202 0x2452886310276) (w 0x802440c00d0016 0x4ec15b815510fe 0x9cc31886a50d3a 0x1dc3488287050a)) (q (w 0xd2c1ab863b1102 0x1a5c1bd855f0aca 0x84006800b0012 0x240449186ad004e) (w 0x293449846978d7e 0x340058009049e 0x8c01089ea8d7f 0x24c44e28a4a90ff))) (q (q (w 0x1a4443f869d0472 0x2c00485630d7e 0x1afe11b8901001a 0xd8c34b8a6b09ad) (w 0x131c48e86309103 0x294c4b585011102 0x1a5c006800b0012 0x248c35683350d7e)) (q (w 0x24c420989dc9103 0x242b18881056e 0x248c356800d0016 0x22045228a629103) (w 0x277a440c9230d5a 0x182449882050b32 0x1b4448d864b056e 0x4ec2b485010942)))) (q (q (q (w 0x1344265863112d6 0x1a5c35f88810cd6 0x1ab4006800b0012 0x7540b946979246) (w 0x220614385628d7f 0x8401281e50321 0x1a5c36641918086 0x1a5e006800b0012)) (q (w 0x1b32480c99f0d99 0x2776368891d8ad2 0x169446a49df8b2e 0x1a5c5248698948f) (w 0x292620d867e8d2f 0x1ae2526c87f12d1 0x1054206869114ce 0x1a5c33f80230042))) (q (q (w 0x2946006800b0012 0x298e08180fd0545 0x4ec2dfc5bf0ab5 0x29a615b86cc94cf) (w 0x2472535c3c506fd 0x2476006800b0012 0x29b623985770c39 0x2944537c92312a9)) (q (w 0x2946004800d0016 0x29c62c581030b19 0x1b041788a6d0b1d 0x24743688a710a5a) (w 0x29ce006800b0012 0x34005800914d9 0x1ac404a881894db 0xfd444f815b0446))))) (q (q (q (q (w 0xb6411380ff0d3a 0x12a41a58a6d0b1e 0x19b442f88250956 0x18ec360855b0cea) (w 0x1a2c00b852f0a5a 0x2434b867f0d1a 0x294411b800d0016 0xfd44b442278a32)) (q (w 0x160c048845d07ce 0x2c00482e10446 0xd2c4128687001a 0x14ac254863a87cf) (w 0x1464006800b0012 0x29b42b886c094db 0x18a40f8869d07ce 0x19d4336885f0aea))) (q (q (w 0x1b4428c8a51046e 0x340058009044e 0x19fc2ad8a730d4a 0x3400580090d2e) (w 0x19fa113ca51046e 0x2434b83e78ab6 0x882360c00d0016 0x2ec3484a5185c2)) (q (w 0x24401180210156 0x15b430e40ab820e 0x29c2536c6cd020f 0x89e48e86d1044e) (w 0x10d421e891712a9 0x29ce006800b0012 0x8c20683df12a9 0x166c35c8a75804e)))) (q (q (q (w 0x2434b867f044e 0x19fa113c00d0016 0x2c004869714ea 0x89c5254a75801a) (w 0x292e53a86b8844f 0x2c00482270d99 0x2c0048a4f001a 0x11245364227801a)) (q (w 0x24013802307c2 0x163a527c00d0016 0xbac2cf8a6d88ca 0x16041e9849e94eb) (w 0x29d435282b70406 0x15a42b686d10c3a 0x233c1138a4f0d5a 0x1b0433788d30cfa))) (q (q (w 0x19740f8869d047e 0x1b342b7862903d6 0x2c00486970cfe 0x14f2113ca4b001a) (w 0xc020e4c1cf0392 0xc0a06bc30501ae 0x15ac36640ab8156 0x1b0645c855a8d2f)) (q (w 0x8c01082850171 0x2e420186408173 0x40407b86b90d62 0x16642c7846d08ea) (w 0xbc4006800b0012 0x22e6236858e8173 0x2612525c2f10b3e 0x2405c867f07ca))))))) (q (q (q (q (q (q (w 0xa9a05cc00d0016 0x11cc2154a7589d6 0x29e6239858e94ef 0x10ca05cca4b0171) (w 0x15bc31480d314ea 0x89c006800b0012 0x11d43668a57020e 0x2417880b912d2)) (q (w 0x89205cc00d0016 0x29943504107904a 0x342c982eb0d43 0x2e605c800b0012) (w 0x187252bc6130449 0x2c004856d08e6 0x2c00686cd001a 0x286a05cc0b90012))) (q (q (w 0x185a50dc0230042 0x29aa160c2c10b76 0x286a2ddc0270042 0x247436846178502) (w 0x59c25e40b98172 0x168c265856694cb 0x25ac2da86a894eb 0x157c1448a5309a2)) (q (w 0x3400580090ac6 0xadc34e823903fa 0x16ea529c0b90d4a 0x19ac47f86c50996) (w 0x3400580090826 0x1b345228a528b77 0x2c00486070c92 0x248c35680a9001a)))) (q (q (q (w 0x2c0048a68948b 0x29141014a53801a 0x2e4352823914a6 0x248c35680770d3a) (w 0x1ae4491850a948b 0x29cc35c450b948a 0x242858a48948b 0x1ae2524c00d0016)) (q (w 0x1ab2524ca49149e 0x142c33f8a49082a 0x142e004800b001a 0x29aa524c4c70ac9) (w 0x9e0138021099e 0x1a6e11c82db0d35 0x19fa534c59b0b15 0x34005800907f6))) (q (q (w 0x163a527ca4f0d5a 0x18742328a6b85ee 0x1b342b7856d0c52 0x165c006800b0012) (w 0x2476527891d0da2 0x2ea527c2d91171 0x8c010810f013e 0x24744b4850b0d22)) (q (w 0x2476004800d0016 0x10c02082d70541 0x3c40fe86a1044e 0x2e4004800d0016) (w 0x8401180bb01ea 0x1062858691013e 0x2952021c52d0b61 0x2c5378041123a))))) (q (q (q (q (w 0x174a020c009001a 0x67c180450b80e6 0x2372159c2b30402 0x1af436286a18b42) (w 0x18c4180815503aa 0x85c10c827d0552 0x340058009004a 0x1a9434e82270046)) (q (w 0x247602086990172 0x9410c82a90155 0x2e435282270046 0x1a7411180410d32) (w 0x1aa420986ac8157 0x1af44b488831246 0x18c432081550126 0x9410b827d04fe))) (q (q (w 0x8c006800b0012 0x2440208699044e 0xf9c34e82210446 0x2405586230ce2) (w 0xf52055c00d0016 0xcdc24f8397015e 0x12ac1d988170b9e 0x1a343458017095e)) (q (w 0x168446e863b14de 0x42436286b9123a 0x7340ea81d10216 0x18c432083030602) (w 0x86413e827f0552 0x19dc2ad86c9042e 0x233c31c885f0c46 0x1834308860f0c26)))) (q (q (q (w 0x2c00480250156 0x1a941138023001a 0x2ae02086990172 0x1a641138237134d) (w 0x2ae05580af8082 0xb843688597149d 0x42634e80b90d4a 0x1a941708a4f0da1)) (q (w 0x736055869d0172 0x12a42e783af102d 0x18ec222844303a6 0x14c43568a350a7a) (w 0x164c33c89170a32 0x1604236856b086a 0xb64346868b002e 0x1a9417086d105be))) (q (q (w 0xaa4333869d0172 0x89c01180250432 0x19d442f80410d32 0x2bc2ad866f0cfa) (w 0x2c00481090cfe 0x1b344b58501001a 0x3400581cd0b36 0x2ac17086d10012)) (q (w 0x5e05c86a50d3a 0x187429684730b25 0x15ac2b686c50cf2 0x34005800911fe) (w 0x103c32041098552 0x19c42ad86c904fe 0x1ae410b80af0d02 0x8c01289230d5a)))))) (q (q (q (q (q (w 0x24006800b044e 0x42400b80410d32 0x5c10c86cd148a 0x2ac16c82e10da2) (w 0x340058009004a 0x1a9434e82270046 0x5e02086990172 0xc02012c2630459)) (q (w 0x46410040418382 0x1060e280408157 0x261420486170d21 0x3400580090d62) (w 0x2e617a8592815f 0x9ac050c0a11175 0x164c2a1858e8213 0x73611389a6838b))) (q (q (w 0x2772113c87f002d 0x3400580090b32 0xf5616c858e84d7 0x5ca1f3c13b1141) (w 0x29a209cc1d10272 0x11c41f741d188ca 0x18361d880348a87 0x34005800914dd)) (q (w 0x294c2dd86cc8c2f 0xf3c10286050d02 0x1a9403b865b0946 0x24139826d0c82) (w 0x185c00b800d0016 0x277c2b145bb8276 0x1876006800b0012 0x104c1fc8a4d0d21)))) (q (q (q (w 0x5c006800b0012 0x16ee2dd861c8827 0x1a444b48273044d 0x2c004840f07ee) (w 0x159a30ec017001a 0x9c268819104d6 0x1a5413884130cd6 0x2430e86b90b76)) (q (w 0x185c00b800d0016 0x233c1e883e684d7 0x18c409d855b0cde 0xfec4b4887f04de) (w 0x185c20a8691002e 0x2c004826b0cfe 0x27ac057426b801a 0x95c49886950d22))) (q (q (w 0x2c004825104aa 0x5c0118021001a 0x24fc4984021846e 0x93c33586b90d2a) (w 0x1904209861d04a6 0x2449182270d5a 0x1b2411b800d0016 0x222435c40238042)) (q (w 0x2412784031262 0x1b2400b800d0016 0x8e01186b10042 0x1a5401384d10321) (w 0x1ae450d86a5049a 0x1ab4209861d0cd6 0x1b2401186911246 0x2413582370042))))) (q (q (q (q (w 0x1a62010c00d0016 0x29ba011c021039a 0x99433f8641082a 0x8434c802304ce) (w 0x5c006800b0012 0x2e26685668013 0x360a981c70955 0x5e19b83311055)) (q (w 0x522010c2b70b01 0x8e10a821904fa 0x9e4aa840d0d69 0x2be24885310979) (w 0x66a0a9c23f02e9 0x6d40f24175835a 0x71e1cd83888323 0x127a00ac0090029))) (q (q (w 0xea41a141cd919e 0x94e11d85dc844f 0x12a135c0091085 0x24499404b8012) (w 0xf9e00485d687a3 0x26f2071c00901c5 0x244be44138012 0x16ee00489b48acf)) (q (w 0x21da2ebc0091375 0x20f43df40098012 0x1cdc4b787348bbb 0x1c643a187330e8e) (w 0x187611c82208c2f 0x7e00f801d0949 0x196e1e285a7091d 0x1d8a335c38309e9)))) (q (q (q (w 0x19e63c8877b125a 0x7b4345c1ef0029 0x207408088828d1b 0x1a56178858e8d23) (w 0x1424199469988ea 0x1a761e284868667 0x12a352c1eb1481 0x14f2354c3ab01de)) (q (w 0x1ab60ea855b1122 0x1ac613e827f0071 0x1ae60fb81f910c5 0x12a32fc5bd0cbd) (w 0x84c35ec2c90596 0x66427a46c583d6 0x1b460b482308d93 0x20ae09d868f12e9))) (q (q (w 0x37c0a4817d0621 0x8b414f82a10246 0x11417382610436 0x37c070881e81bf) (w 0x28fc1bf40df85ce 0x21c1ee417d86fa 0x21de14080c09087 0x246a43fc323044d)) (q (w 0xc8c1a148918476 0x245e06a84309143 0x80a48ec323068d 0x3541524923856e) (w 0x24ce16c8962925b 0x60611a8181045d 0xc1a193c32706c1 0xe1c215493f83aa))))))))) (q (q (q (q (q (q (q (q (w 0x269e518868092fb 0x26d611789c30465 0x141e28381d30a79 0x13c24ddc2730ac9) (w 0xc941ae49bd8a6a 0x195c3098a509387 0x277612081550956 0x156a4efc5050b99)) (q (w 0x46c0a44a1b84b6 0x29162d188ca946b 0x14a2526c0110115 0x46425045298cbe) (w 0x19bc09d88868233 0x221e175858c8cbf 0x155a527c52d0b3a 0x14041294a5383d6))) (q (q (w 0x9ec043867284a7 0x23e007808e94ab 0xf6a1b3c64906cd 0x4740a443db80d6) (w 0x29ce4d3802094df 0x59a52bca570cad 0x9ec10b4a7b824a 0x3c0454a7d810e)) (q (w 0x7c417a822c94ff 0xb840aa861c9503 0x2a0e11c82008c3b 0xfdc3e34a85856e) (w 0x2a262b7876a950f 0x5d2511c4911445 0x7c45154175823a 0x1b2624c86c89457)))) (q (q (q (w 0x25fa09bc24d026d 0x954533497f8646 0x2066017881894cf 0x223200bc01d002d) (w 0x384025401d849a 0x26360fa898c911b 0x246a545c0a707dd 0x1c9415b8501049a)) (q (w 0x162a546c7830f86 0xe841a34a8f8b2e 0xd84548c37b06fa 0x212e425884e9527) (w 0x1f522bbc5770fa9 0x3ac16b484f8af6 0x2a5e04f83ee952b 0x10ac07283a708b5))) (q (q (w 0xf2a54cc2d30866 0xe8c22d4a9b8732 0x2a6c219842b01ca 0x1eb421d87ca953b) (w 0xb6c4f7443b8872 0x1bec39a8a9f8486 0x163a550c7370e66 0x15bc3b34aa381fe)) (q (w 0x2a9e2808776954b 0x15bc39a4aa98ade 0x2ab6022845a9557 0x1cdc39a82af0c2d) (w 0x2abe09d871c8c2f 0x1ba43a786d504a5 0x2ac63bb871d0ee6 0xe2a35bc2390d6d))))) (q (q (q (q (w 0x15ac3a24ab3873a 0x2ade19a88f0956b 0x63255cc5690e95 0x25c00a416382c6) (w 0x2af607f80689577 0x123255fc0a30029 0x7240274ac1822a 0x56409f4ac38b9a)) (q (w 0x3341524ac582aa 0x7e40fb865c958f 0x1134065842c9593 0x2a565c3850096) (w 0x13d2005c2830b46 0x15a43fb4acd8336 0x15cc3ea4acf8fea 0x15b43eb45738ad2))) (q (q (w 0x2b4e2b987fd15a3 0x2b5636685690cf5 0x10c256bc2e10b05 0x148c5024ad9889e) (w 0x217c25784ab0766 0x88415686110cce 0x5ca06bc30101ae 0x7ac109812f119a)) (q (w 0x1b2c0aa80d70ef6 0xc0415486f50dbe 0x75412c871504fe 0x114c22a804a81af) (w 0x23362aa862e855b 0xbf406d804f0c29 0x80410283b30342 0x12bc110800d02e6)))) (q (q (q (w 0x20942fd86090956 0x128c321864b10fa 0x68611d81550276 0xece0de81bb0435) (w 0x240dc80ef05a9 0x232a30aca41042e 0xe8c1e448cb8b42 0x532502c48b091a)) (q (w 0x21c30a4adb8372 0x1144227804a8c2b 0x9be13788a295bb 0x4f425081a90401) (w 0x36c1ca85d08353 0x228e10082050946 0x1eea56fc29b0335 0xb140254ae18ada))) (q (q (w 0x75412c4ae3858e 0x2b9e265892a95cb 0x121e24780f7090d 0x2ba612e824b0ea1) (w 0x2ba438082450df9 0x2bae138856495d3 0x9c401c4aed89a2 0x235c1004aef84e6)) (q (w 0xe1402543018602 0x235e216842b019a 0xb3e16782cd0095 0xfd2565c4671595) (w 0x16c42c54af188ea 0x2bd615683dc95e7 0x79257bc1b303c5 0x6ce0c7818d0366)))))) (q (q (q (q (q (w 0x2b320f2c5b10b1d 0x17ac2e84acd870e 0x2be617382a08bd7 0x5257dc2b70605) (w 0x2741194afd86b2 0x263c0454aff85f2 0x13ec517408b87be 0x26c0344a2f920a)) (q (w 0x2c0e23a881c9603 0x85a582c1470435 0x14c42c94b078aaa 0x2c2e1d382ce9613) (w 0x10c20b1c14302c5 0xac43be4b0d9232 0x2c3e0f681f70e9a 0xfec3f184630f91))) (q (q (w 0x224c2ad4b11881a 0x2c562d38ac09627 0x5de09d824d02ed 0x3fc58bc0f9054d) (w 0x2b1e35e8ac69633 0x16ee02583850b75 0x1fe258dc56f0c51 0x2c7e3f78b1d8ad6)) (q (w 0x1fc2590c56b0fc9 0x2c963fe8b238ae2 0x84c10c827b0119 0x1fbc2b887fa964f) (w 0x1f8c4f687fa8ae3 0x1f8c1fb87b893db 0x2cae2b587f29653 0x2ca43e44b2d8ad2)))) (q (q (q (w 0x2cbe0fb85569653 0x1b24598cb2d1649 0x1f1c1ff87e09667 0x1d341298764966b) (w 0x1bdc37087310fd6 0x1f1c23087e0966f 0x6843a544618ffa 0x1bd43f4872f0ec6)) (q (w 0x2cd43d241a18dbe 0x154a59dcb2d1673 0x1fa259ec1e10b5a 0x15a43974b3f8ad2) (w 0x2d0e13b8a409683 0x1f8a591c5691645 0x2d163d387c907fe 0x13fc3a2813b0e55))) (q (q (w 0xda41f544ff8946 0xb3c1308212968f 0x2bce1778af29693 0x12f625e81250aad) (w 0x1cf43a283bf0e71 0x193449a4b4b8e86 0x1f141ff87de969b 0x1dea3d1c8070f46)) (q (w 0x51402547df93d2 0x201e0f98b490112 0x1fc25a4c99f0fbd 0x15e64d8877b0af2) (w 0x1bfa588cb110f71 0x15d43bd4b4f882a 0x1e4a5a9c99f16a3 0x1e0a5aac7311436))))) (q (q (q (q (w 0x156a5abc7251436 0xff43894ae995d2 0x1fc427d87f48e27 0x3ec21644fb9356) (w 0x1f1a5acc1031357 0x265a5adc7a5080a 0xadc48d49978aba 0xda418f834496bb)) (q (w 0x11c02482d496bf 0x2d8e1fd87b096c3 0x2d961b883a10691 0x1edc5b3c3fb0f8d) (w 0x1edc20687e096d3 0xfec208879696d7 0x2026401880896db 0x20243b082390f1d))) (q (q (w 0x1e3e20587bc8ec3 0x723dec4c714c9 0x2464215401d856e 0x29962b787769013) (w 0x2dbe3b2823f0e99 0x2dc63bc856f0ff1 0x85a557caaf0e69 0xfe43e44b7383d2)) (q (w 0x17743924b758f4e 0x256c3ca45dd8eae 0x1de42ba87fa92b7 0x1fcc2b587fc96ef) (w 0x984004821296f3 0x7bc475400983d2 0x1fec5b7855a91d7 0x2df62b787fc96f7)))) (q (q (q (w 0x15a43fc4b7f8efa 0x156a5c1c7fb1703 0x2e163a6886590ca 0x2e1e279829b0861) (w 0x2e2626584c50a69 0x1c5a5c5c2450ab5 0x2cdc3fb4b8d8812 0x6845c8c569171f)) (q (w 0x2e5635e82189727 0x1edc3e383fb0ff1 0x2e6648c8432972f 0x3ec2194b9b81f6) (w 0x1f8420087c6973b 0x1fd44b7872e973f 0x1dec3b187910fd2 0x2e8607c843292df))) (q (q (w 0x98410a4ba387e6 0x2e9e4fa83ea974b 0x2ea60818b59074e 0x1de25d5ca031739) (w 0x20a439747798ade 0x2eb63b187e90ff2 0x3fc07a80bb1305 0xf5c2968873175f)) (q (w 0x14b440983470892 0x2eac1ba8ba9074e 0x2e72409cb590af2 0x1a400a4bb185a6) (w 0x2ed64d280149767 0x2ac25d7c449175d 0x25ba30bc6170ade 0x1e443a58bb78556))))))) (q (q (q (q (q (q (w 0x25ec30bc6170ef6 0x275c2c5855d002a 0x241c00a4bb995ba 0xa2421989a509ce) (w 0x158c07a80fb0176 0x13145dc858701fe 0xbc417c8baf09a2 0xf5c1ba8ba91026)) (q (w 0x15e45d58bb1067a 0x26743bd481396b2 0x40c4098b489753 0x2ebe1328b729027) (w 0x84a560c59f1581 0xfec3834bb184ca 0x2d2c3a34bb9882a 0x3b407782189697))) (q (q (w 0x2ef6226804a9777 0x1a2a5cec3871739 0x20a2345c557134a 0x14d42774bbf8492) (w 0x6fa5e0c4230a6b 0x1d7a149c2990526 0x26f214cc75d09fa 0x180c5ac4bc3832e)) (q (w 0x2e560f58b94978b 0x156a5e3c46f07d5 0xbdc409485190a2 0x6b406982a49793) (w 0x2b740f586bd172a 0x13c42a282929797 0x2eca149c1970aae 0x52a5e6c5550932)))) (q (q (q (w 0x155c1498bcf83ee 0x34c0818b9b179a 0xf5c4098bcb01fe 0x2d641d38bc515ba) (w 0x2f2e2488b308527 0x2f360fc81f70029 0x2f4e2488bd18aae 0x2f2414984d51662)) (q (w 0x40c5cd42939026 0x2f5626783429737 0x1ff25ebc41b0e29 0x2eca5ecc7f71206) (w 0x12642aa80ff01a6 0x132456e8b311786 0x2f541eb88130686 0x2f145e483a70526))) (q (q (w 0x27fc3f1429396b2 0x2f260cb84f4978b 0x1ffa5edc56b0fd9 0x40c2194bdd978e) (w 0xc8427a829b17bf 0xa4c14dcb9b0646 0x132c1a142939026 0x2f3e0f58bce9737)) (q (w 0x7ac5ca81450c4d 0x15ac010878a8c4f 0xbac0d08a3d156a 0x13ec3138b3105ea) (w 0xf5c56e84d1098a 0x10d419683470686 0xa4c5cd88130522 0x13ca313cb59074e))))) (q (q (q (q (w 0xbcc5c94a3d9712 0x28f421382a50d7a 0x65c17b8bc30aaa 0xd0c56e84d1098a) (w 0x204c148832d068e 0x2d641d382931736 0xa4e409829b0c4e 0x2eb214dcaa10e81)) (q (w 0x1d8c3c8824905b6 0x189e3bd87f90e5e 0x1d2a409c4490c05 0xb743c84a3d8276) (w 0xe9c2154aa18ef6 0x1f8a5c4ca030686 0x2eb63fd8b93882e 0x2f8640187610e65))) (q (q (w 0x2f8e232846f0f45 0xa4c5f2c4730389 0x218c16d882897cf 0x24c431886290cfe) (w 0x275c00a4be98c76 0x10b4446806117d7 0x3445f5804a97db 0x2fac59e4bef8196)) (q (w 0x10b4080846700d2 0x2cf62f2838517de 0x2fae24c819509e9 0x2d225f8c05f0029) (w 0xb843a74bf397ce 0x3f45864bf58ece 0x7b443448099012 0x2fe62b4879097ef)))) (q (q (q (w 0x17925fdc1470425 0xd9a5fec60305a6 0x1cd455384a504aa 0x27a45bb871d155e) (w 0x241c48043678fbe 0x1354248836717ee 0x12962398b0886cf 0xa4c19684d506ce)) (q (w 0x2b621b3c57917e6 0x280c1a18b8901fa 0x2dde264890197fa 0x163c4f888770b61) (w 0x139c07c80f10d16 0xdd414983dd17da 0x2fcc2698a990682 0x10b4215836716ee))) (q (q (w 0x15bc3b9468b8af2 0x6fc186818690ef 0x7640948141024a 0x414086898297db) (w 0x2fb400a806500ce 0x19e2c785b10aae 0x139c21980d10029 0x19e2c980670932)) (q (w 0x1602481c90314c9 0x19c56e4aa99552 0xdd41498bc70d16 0x2ddc2698a9906d2) (w 0x19e5f9857906ce 0xd9e3ad84010ead 0x80a033c0671691 0x1a2e3af8747047e)))))) (q (q (q (q (q (w 0x19e5a4847300cd 0x2dde2ba85690ef5 0x2e2421683711465 0x19e033881308ce) (w 0x1ffa519c2db0f01 0x1c4c3da4bf388de 0x12645f847138f8a 0x1f1651987548f6b)) (q (w 0x28ce3c682db0ebd 0xc5a2f5c5eb027d 0x15bc3b8431781e2 0xa2c0f68be897ef) (w 0x15bc3b64be9846e 0x2ffe065804a97fb 0x2ee43d484090e09 0x68c29d47138e26))) (q (q (w 0x98c10941a38a7e 0x9443c9426383d2 0x10f43b54bb98e9a 0x1df2600c77b0ee2) (w 0x3e421649e393c6 0x300e1b4846307e6 0x10aa06cc0d9060d 0x7bc5f44c0588c6)) (q (w 0x24be0aa892e97d3 0x301e3b583fb0ed9 0x232536c59714d9 0x302610c821304fe) (w 0x1ea25dbcbb70f21 0x1e3e42987970f1e 0x25d2429c56f0fc1 0x1e443a5813b1132)))) (q (q (q (w 0x15bc54348998e5e 0x15bc3db485390a6 0xfdc3b6485390a6 0x214e42987710ed6) (w 0x19c5af8bc714da 0x25ec3144c0b8526 0x16343ba855d134a 0x198c44a85190a36)) (q (w 0x2a9c3b3849f119e 0x18a638e87730eee 0x2dcc2ab812112f1 0x18a23bac1e904ce) (w 0x18a6268832d0ade 0xf744d280810d99 0x188c06b497b9012 0x303616d82410c1e))) (q (q (w 0xf5c3ba8763125e 0x1fd4397879112f6 0x18a43bd87e10fd2 0x18a64808a6d09a2) (w 0x22f415b824d040d 0x2abc3bb87350ece 0xf74035856f0e3a 0x81e2688be50c52)) (q (w 0x1d9c45e88150041 0x2abc3bb8aa70e6a 0x18a410384350ade 0x13441498c0b17ca) (w 0x22643bd420780ce 0x18a419684d1040e 0xa4c0338c0b17ca 0x15bc5588734840f))))) (q (q (q (q (w 0x205620187148c53 0x25ee3f088998f8e 0x271413c826d0c52 0x13441038bc7121e) (w 0x29b45f2890106d2 0x2402103c29300ce 0x19e0338207098a 0x1cc43c98a370ec9)) (q (w 0x81e3be87eb0fee 0x1ff21b4c0671691 0x147c4ee4207840e 0x1fd439787910ec6) (w 0x14b42dd49018fd2 0x2716232842a8b77 0x10be0698467085d 0x27144eecb3315a9))) (q (q (w 0x27161b482d3122e 0x2f72013c0270cfd 0x1b2459889c516be 0xb4c48b89c5004e) (w 0x29b44ee402786d2 0xfdc4b449c5922e 0x1ec235ac9550d6a 0x15ac2c08837087a)) (q (w 0xa7c08e8c088f63 0x146c44a495583d6 0x1fa43fa87f10f22 0x1a0c33187b10e5e) (w 0x13ec24f8649119e 0x1b244aa82a90586 0x2b545e386b48f63 0x134426289c50f62)))) (q (q (q (w 0x2d7c02380270996 0x245c1968347068a 0x180c1b4829305a6 0xd1650185e4804f) (w 0xd0435e80d311f9 0xa4c1b48027068a 0x1ec62328b308d6b 0x2d0a47ec46f1661)) (q (w 0x2e524aac1eb0586 0xf5c56e86bd12a2 0x7ac01386b5074e 0xa9a013c3690526) (w 0x26e43e346b58332 0x271651e872e92a3 0x2cba4eec1930259 0x34c5864a3d892a))) (q (q (w 0x245c56a4ab186d2 0x129614984a4961b 0x2b54597c1f90aad 0x2ac425283690922) (w 0x2cce5018b0c894b 0x7dc0cc80d3054d 0xda41498ab1094a 0x8b40c1812c894b)) (q (w 0x2714251418382c2 0x274c33788cf09fe 0x2c443fd44ff963e 0x7860f0855296bf) (w 0x1974318865f13a5 0x34c216465f8cfe 0x1a2605c36917bb 0x7dc35a4c0f8202)))))))) (q (q (q (q (q (q (q (w 0x10c414b84f48d6b 0x304e0fc8ad49823 0x2b524dec2951379 0x65c02580eb181e) (w 0x10a435a89bd054e 0x7e400a4c0f9822 0x2c3421482a1182b 0x302c1b4829308e6)) (q (w 0x25360fb894c982f 0x305a60cc4650f45 0x305e1b48293129a 0x3ac59e4c1b9562) (w 0x65c275804b058e 0x30442148c13054e 0x2cf6608839b08e6 0x24262aa84291211))) (q (q (w 0x242460ec9170029 0x10a435a4b3d967a 0xdc459e44298d92 0x302c21484a509b2) (w 0x306c14983691562 0x13cc2968ad4967b 0xe6c48b8431052e 0x10a460d8b3d17aa)) (q (w 0xa4c1b48ab11816 0xe6c2398c0e967b 0x24242f2439b9822 0x302c59e8c1b0736) (w 0x2ac425283690526 0xda42658b328737 0xa742ab44a58736 0x94c318429d89ea)))) (q (q (q (w 0x2cce42b80149563 0xa5c279852d0949 0xda42658a030862 0x155a252cc170736) (w 0x242450184c5137a 0x2c3414983690736 0x11cc14983690852 0xda421484a5182e)) (q (w 0x20241b48bdd0526 0x10a61ff87c88737 0x129620684110f35 0x17923cdc6bd053d) (w 0x1e521cdc39b0642 0x2cea3cac4a512b2 0x103c38a4809867a 0x2c363db87e112b3))) (q (q (w 0x2cee0fb8193054d 0x2cf659d8c151471 0xe9c1a3842515ba 0xd1e1cd829306d2) (w 0x20bc56e81971691 0x1ffc1a3839b08e6 0x1e8a605c46708e2 0xe6c1a38449067a)) (q (w 0x303c5e38b30981f 0xd1e1a38c0b063e 0x1ffa3d8cc0b0f61 0xd1c60587b111fa) (w 0x1ec65bb8b44868f 0x2e6c47ec82f032e 0x132c1a4844915ba 0x2cc41cd8347074e))))) (q (q (q (q (w 0xda25a2c47308e2 0xe6c2128293167a 0x2cf419e88fc967b 0x2024233839b15ba) (w 0x119c1cd8add167a 0x13145e08b309013 0xe9c404891d0692 0xd1e5a283470736)) (q (w 0xd1a404c56b0f15 0x2b8c151434788e6 0x2cf6430892e91fb 0x13d21a3c471068d) (w 0x132c1a44b45835e 0xd2626283489737 0x2f060ee8ae3037d 0x109c59d8c131471))) (q (q (w 0x19fa605cadd09ea 0xa7c06a8193130a 0xda45718bcd0542 0x112456e83a70526) (w 0x6bc18b49858736 0x2cc40ee882f1342 0x261419083230866 0xe6c56e83470526)) (q (w 0x28e406a865e862f 0x65c60585550932 0x9c5ea84ff15ba 0xe9c149832d06d2) (w 0x2d22013c3170736 0xc8c19083179792 0xe6c56e80271662 0x1e7c20b87da804f)))) (q (q (q (w 0x197e5e48b3089ff 0xd1c1d38ba7004d 0x26f415140278736 0x2f240cb84271472) (w 0x28e406a8ad4930b 0x2b744c285550932 0xcf41b48b31130b 0xe6c149802709a6)) (q (w 0x109c47e81e4804f 0x112456e81971792 0x2f565f38026937b 0x28e45f3c0d50029) (w 0x26f42aa8499181f 0x2b8c0f249bd95ba 0x540fb8193053e 0xda44de8b9901aa))) (q (q (w 0x9c5ea84d3067a 0x2b741a383a70526 0x2b72013c39b0892 0xe6c1d388a1062e) (w 0x64e01384cb1406 0x2e540f581ad0f35 0x64e0c98b3083cb 0x2b744c28197105d)) (q (w 0xe6c0c982931662 0x1e6e29a8b30862f 0xc5c1b483210646 0x51c10b41938326) (w 0x1f9447887c0862f 0x23c43f443698f3e 0xda42b587c70f4a 0x2284219829d09f6)))))) (q (q (q (q (q (w 0x2ac214ec32d1406 0x25ac31d85ed0bde 0x7c40fc86b90342 0xa4459d8a391592) (w 0xa7419e84d101a6 0x2b741eb832d03ca 0xa4c2c98519038a 0xe9c4fa83eb0326)) (q (w 0x79601383470736 0x19f424f857d1551 0x21dc255864f119e 0x6b40c3814f1672) (w 0x2f441780290356 0x135c07c80f10a66 0x19c190833d0866 0x14644fa83eb03ca))) (q (q (w 0x163c0e285930aba 0x2b7422480270326 0x10d4149832d07ae 0x9e1a3839b074e) (w 0x19e35e81eb1811 0x2e5c0c3c56f180d 0x79617189e28327 0x12c169891d0cbd)) (q (w 0x9c1a38a99089a 0x15c214ec39b074e 0x268429a41938326 0x2e8c078848d0326) (w 0x2d9448e89f5053a 0xd1c54c82d30866 0x64e1cd83a7004e 0xb4c14ec0d30865)))) (q (q (q (w 0x2dc2171c027068e 0x2f1c1718b97030e 0xe6c1d389f50326 0xb4c3cd4193804e) (w 0xe9c0c98b9b123a 0x2a62171c0270736 0xa4c0c982e314da 0x302a013c027068e)) (q (w 0x2f245964193832e 0x2a645cb844d0096 0xd1c169891d07d6 0xb8e1cd83a713ea) (w 0xc8c1b4c4950029 0x2b7421980d50cbe 0xb8c01383470736 0x2e642aa81928ae3))) (q (q (w 0x15c419084271472 0xd1c14982e315ba 0x15e20c9cb490736 0x64c5848919053a) (w 0x64e1498027068e 0x131450183470539 0x1ec2171c0270326 0xb8c4fa83eb0892)) (q (w 0xe6c1d38349068e 0x64e0138193098a 0xb8c0c98b090af1 0x64e01383470526) (w 0x18ec33f8bbf0c61 0x6e416b429390c6 0xd1e12d882885c7 0x2b721cdc0491559))))) (q (q (q (q (w 0x97c38a45719472 0x197e22483d88bdb 0x122c33fc44b1779 0x1e6e56e83d88d73) (w 0x19fc077839d08b5 0x28e4150843315ba 0x12a3d8c0d510ae 0x10b421580cd0702)) (q (w 0x228650987008fcb 0x14d248ec3530655 0x7e44964535870e 0x1e941a687c6925b) (w 0x261656e842c92d7 0x2b5a4d0c1f115f1 0x1fa43b187910a3e 0x1d8a4decacf0ad2))) (q (q (w 0xa4a556c74b047e 0xa9449682d903ee 0x10c4272838711fa 0x1124421429395c6) (w 0xfbc4e18ba089cb 0x2d8c3e04ab187d6 0x2b5e40689829593 0x26400a4af98ffe)) (q (w 0xfb623183ec8133 0x14ea5b1c4670859 0x272e3f687db1396 0x1e0a5b2cab10f45) (w 0xf825cac78107f6 0xbb418943e18102 0x2941a980148627 0x1a76224869c9733)))) (q (q (q (w 0x1e45180070409 0x234c5338151026e 0x128c198867510be 0x9542ad866f119e) (w 0x6a428648a38276 0x149c12a804f0cb2 0x17e400688d31146 0x299c1ca867510be)) (q (w 0x156c33788cf0946 0x1a006c13b04aa 0x234c53381510352 0x128c198867510be) (w 0x9542ad866f119e 0x142424f40078276 0x6b45374151866e 0xcb446080268663))) (q (q (w 0x14261c283ac866f 0x1436372825513c1 0xb6017802d095d 0x35433f897d0bdd) (w 0xa7c4a682a1032e 0xb7418386e90552 0xbe02a805305b2 0x143c1c2844b0759)) (q (w 0x149e0cb804a85bb 0x7a417380df053e 0x44c35c40df859e 0x144450a41138096) (w 0x44e1e285a70226 0xc122f7c8a10ea1 0xbe02a8053005e 0xb3c08985450625))))))) (q (q (q (q (q (q (w 0xbc37585a704c2 0x5e40aa86e703d2 0x127a017c05500a2 0x223410c4051872e) (w 0x253415081970292 0x2a840f586bd053e 0x444410405385b2 0x14642a288b30ec6)) (q (w 0x1562d382cf0226 0xf142d381110919 0x17bc1fd8b568223 0x15a45b542618f02) (w 0xe5e24b89728627 0x12363b189d10e29 0xb722a2c0a711a1 0x2d9a16ec50f0326))) (q (q (w 0x14c41487630a8a 0x14dc2b4800d0e96 0x23a41e282dd09ba 0x217c016866f119e) (w 0x14542ad82fb0cea 0xb74017850c801b 0x334293402f878a 0x14361508053853e)) (q (w 0x44c3a58519000d 0xb742b4879100aa 0x19bc46788e9078a 0x156c33a885f005a) (w 0x1364017800d0a2a 0x171433a85f91662 0x1bd2003c55b0cee 0x14c40f400d8ad2)))) (q (q (q (w 0x1a017c2cf03d6 0x444130400788ce 0x1e4402a874a80a7 0x217c2b483c505ba) (w 0x97c23380530cea 0x1c12d824904aa 0x1e1898b3109b2 0x37c16c88290ec5)) (q (w 0x1c5a0402f805e 0xe141e183ac800f 0x15621382a480a7 0xfa06fc3af0951) (w 0x4dc25182b5072a 0x19bc46788d30402 0xfe533825b1436 0x13ca003c007167d))) (q (q (w 0x15656e819700aa 0x44622e83eb08c1 0xeb2089c85f11b5 0xe141e18341089e) (w 0x64c32f42618a1e 0x7ac35e850c85bb 0x11864068bd6875b 0x11843a589c5007d)) (q (w 0x1b2c37a872f0f22 0xfe26e85691066 0xbe40685ed005d 0x8041ca80db0581) (w 0x234c25181a9040a 0x299c2ad866f119e 0xbc3a589c504aa 0x15a436586f50e5e))))) (q (q (q (q (w 0xfc17d8b530aea 0x64c26c82610a6e 0x2cfc598800705ba 0x123c0738a0a805f) (w 0x2b7404483dc81b7 0xb1c4d0829281cf 0x299c38e41a9819a 0x219c19b42938e6a)) (q (w 0xa4c0d4803f13a6 0x39c4f48add09f2 0x152c1f38add01b6 0x14dc01785110a92) (w 0x1364598800704c2 0xbe0c983d8800f 0xfe24b83871239 0x1ec206dcadd11ad))) (q (q (w 0x7dc2eb41a983f2 0x11c43d842938932 0x28e44c242c183f2 0x1c5c0439581a6) (w 0x65c0a381be800f 0x13765b6895a88c3 0x118616481db08c1 0x15a43d284110f6d)) (q (w 0x12a2a2c007099e 0x86a2a5c1eb158e 0x169e02586bd01da 0x13d22ebc3870539) (w 0x1ec22a5c54b070a 0x12a2f6c1f9157a 0x1b2232cc38501da 0x18410c46b9870a)))) (q (q (q (w 0x15bc3b446e583de 0x5404d83ee8dcf 0x125c1c381b08dd7 0x5040ca81be8f63) (w 0x1076406841c9043 0x20a600984971599 0xb240a381eb0425 0x107632f841c90cf)) (q (w 0x2c02230c51108c1 0x15145c0488d80fe 0xb9c571850c8a8b 0x15a43d248a183e2) (w 0x17fa451c007099e 0x10143e38c051386 0x1c26785690892 0x1f82003c8a30a8a))) (q (q (w 0x1c4518569082e 0x1ac43240079702 0x228e44d8b2e8a8b 0x23a625188971505) (w 0x34c48ec1f70549 0x65c2eb892d0cf6 0x7dc33d495b8cfe 0x26140cb892d054a)) (q (w 0x256c2eb80d3178a 0x1fec5bc856f0efa 0x3ec15249738ffa 0x6640fb894d1343) (w 0x278642b897d0cf6 0x1c4b987fd165a 0x25ce00387fd133e 0x1e9c09d84cf0e61)))))) (q (q (q (q (q (w 0x19bc46984110402 0x28563a68bb90ab6 0xe7436488ef0cf5 0xf9c2eb8a150d7a) (w 0xaa42b587f301de 0xfec3e448ef8ffa 0x1ee44778bdc942b 0x2fac33d48ef8ff6)) (q (w 0x2772213c42701aa 0x53c00a89dd83ee 0x146427386c10bda 0x109c21983c70aa6) (w 0x1ac09d8731099e 0x11242d688650402 0x36c28885d70092 0x234c3fe856b0fe6))) (q (q (w 0x2f743fd855b0cde 0x6d4164874d1772 0x1fec47780db0372 0x1ff4154856b0fe6) (w 0x154e0a786c0878f 0x1ff44b983c7133d 0x1f8a1e3c0070fd6 0x256c59648ef881a)) (q (w 0x4742a5495b8ffa 0x23ba08ec1490242 0x152e00387fb12b6 0x152c162867f11dd) (w 0x152e00383c70ff6 0x19ec0a08bcf0549 0x175c4968bc1084e 0x2cb41628511032e)))) (q (q (q (w 0x152c3dc8add089e 0x109e00387fd078e 0x2b8c33d850f0d71 0x2cb442b89e112fa) (w 0x1c3fe83c7084e 0x9e1d98026878f 0x1c3fe83c7133d 0x109e32f8b5e878f)) (q (w 0x1c5c40688f70e99 0x109c3f18b110836 0x19bc46788d3066e 0x1fec3c98b5504b6) (w 0x1c39887fd078e 0x196c08a8b8c884f 0x118c3e48b110892 0x1c26c83c70ff6))) (q (q (w 0x106c38b4427884e 0x109c23889ec8a1f 0x1fea213c007078e 0x1e9c23187c9080a) (w 0x109c00383c7099e 0x109c26787a71726 0x2c9a003c0070ff6 0x1af40a38197125a)) (q (w 0x7ac226844b0cfe 0x122c078842c878f 0x109e59183c7878e 0x2b52226c5690f8d) (w 0x50c33f87e510ae 0xf1c598454b828e 0x13542d58426878f 0x25243464427800e))))) (q (q (q (q (w 0x109e2138b528cb7 0x2b3c472834b07d5 0x1bea35cc67510be 0x2f842f78a1304a2) (w 0x1ae42ad84151006 0xfec22645ef9706 0x1c5c185ef0d73 0x109e59f84270a2a)) (q (w 0x109c23186b90a29 0xdc424344279706 0x109c243c44907b2 0x109e00385ab09a6) (w 0xb6417080250ec5 0x145624c812c804b 0x17be5c184270625 0x1134043803713d5))) (q (q (w 0x65c4d083ac8d73 0x7ac06d80490592 0x1174012858281b7 0x53c0f58b2301b6) (w 0x217c34388e316a2 0x147c3c886750cda 0x1c52012c5690fea 0x100411b87630d72)) (q (w 0x942ad8b8b0836 0x962b487e10f22 0x5424c81990305 0x36e0f8803f0582) (w 0xb6406d84010899 0x2c8c08889bd0b06 0xcdc4728b510696 0x19b4467885f0d0e)))) (q (q (q (w 0x1d2c344866f0cea 0x1e443f0851f004a 0x17bc59f85690fea 0x2e0c26984d5084e) (w 0x6640964025800e 0x60e11f822281b7 0x109e2248c030cbd 0x15d43bd854b0bbd)) (q (w 0x1d8c11f874b04ea 0xcdc32f45ef9426 0x1f9633788cf0d73 0x109c38a84090899) (w 0x1f943db480389ca 0xd2c2ff844d07f6 0x1fd433a885f11ca 0x17be23185ee8fcb))) (q (q (w 0x95c3db88030e95 0x17be2f78715082a 0x30411f809d0ec5 0x210c08a80370e96) (w 0x2da420484490e2a 0x156c11b85ef089a 0x134c26a85690fca 0x2cfc01280071706)) (q (w 0x210c5858b428bdf 0x2f5c3f047e5901a 0xcf434648038ad2 0x200c3f2c80d0fca) (w 0xd2c08843138626 0x156c33a885f11ca 0x1fa43a58763047e 0x44622e89d10ad2)))))))))) (q (q (q (w 0x2b5429d84f90d91 0xfc16083b71536 0x2c8c5a982d906f2 0xcdc47285830696) (w 0x233c333885f0d0e 0xdc33786750cda 0x4442b487e90a3e 0x942f78313159e)) (q (w 0x1c26a84d31706 0x160e23889d08223 0x4442ad823f0ec6 0x17bc18985690e96) (w 0x1c2698b83004a 0x962f78b831006 0x2b72088c569173d 0x210c043880d004e))) (w 0x1f6420087be804f 0x627 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,9372063014658829500635),(4,7859231815839407055012),(5,136905372475561),(6,1040401),(10,13020446866),(11,210470662604424519479910858758),(12,213310087823369),(13,14647093112288856678418),(14,37783101313542318113333289),(15,23891640325),(16,14020088505352482988085),(17,75262569062031781549850772),(18,76775940180054684244566143),(19,70428415481231484552388761),(20,13423018121),(21,2089303614319446410256819423412228),(22,24025817095),(23,1062977619929817301),(26,12396644407632502292552),(28,11275534473),(29,13423149193),(30,12080996517),(31,8670956121172873871555),(32,11806208974138999431207),(33,77682892866741631346016448),(37,13691617436),(39,1751943139087745030),(40,195719311499332),(41,596758434229871182594478514372),(42,4827797864400186610034670829002930),(43,279803768318201326599630012420),(46,1878015339741216787),(51,616558220159672806966648078482),(54,11363464596172608577555),(61,106115154460825),(69,959374484850278546),(70,954848893111279762),(71,954862087989067925),(76,873798943896707223),(80,7932969249239876427929),(85,11363464596172608692259),(86,188421),(87,1148547113099509926),(92,1148548761762881719),(107,3568458183078651660585481173626081272599601193),(108,96717496956335008839499805),(109,71032730672951778725888163),(111,1612349146651041871),(113,71939757254703061325463722),(115,986405428530610333),(131,1860017436120891414),(132,968380035307593881),(136,123159664648313),(137,233659576467559),(140,195720317820963),(142,584378731015118026148848926885),(155,1387144422915153961),(156,10920765256401179451430),(159,10773132750418941878306),(164,94569275629730),(165,98967322140834),(166,98967590576290),(168,195721459048525),(169,544968543952085028),(174,10846928735012546469922),(175,10847144907794660253730),(177,70126220762172394527023240),(178,1040435979809480854),(184,1153061707239137463),(186,12483649701),(187,10920765254751643549704),(190,8560325195777231626376),(192,8597038522895112151190),(193,11437526295343385714710),(195,963886880973103225),(200,131954281783473),(201,129758010237125),(208,69519950053424308047872058),(209,1657386792661942317),(212,999919526551707795),(216,1071985919098699949),(217,72544109330920246581969032),(226,1148550411768807614),(227,119860392140994),(228,911217564834510601242796285999),(230,27985281092),(232,1148550412104376539),(235,11215908654132681343016),(239,77380144655277889508679840),(240,633898146676459625116029255848),(242,9371810782839703068731),(259,628946083992517124700882927742),(271,2531625),(275,130305551278274),(297,2535581006037317224051904484605958),(300,96717644530288697490612249),(304,8892389109851255054537),(305,846777347407683748),(309,8781708649255677542556),(311,7932924203346387214472),(329,1071985916682657955),(332,8855491097757337100342),(333,6490925728341436736077993987776564),(334,122060489179323),(342,123709890928812),(345,96725429056287803458363437),(348,1711436584052072493),(352,986406528646340755),(359,112163139592373),(360,105565801365684),(361,14228742341),(366,1062977620265361621),(369,864795044384907420),(384,19647332235249631598346276),(388,9482495752530923241638),(393,1035951073959813222),(395,6789217068525815144596),(403,126459072659655),(408,11476992165),(409,195721458982985),(411,1603409575885365445),(412,11953868503918762827842),(417,112163609419970),(418,120960977535173),(419,4464575972337619755049),(420,9187528014428355788997),(435,1008923976489967670),(436,127008828309650),(458,8191340774156175630514),(459,1058466322244468931),(461,123160135106733),(470,8670956115124821647541),(473,1067454278904684692),(474,129661352860747545828737094),(477,1657386792662081613),(479,13208377722364716834889),(483,5192925800085053295806642379989161),(488,64079857656643871470452882),(490,140754602934335),(493,120960574849045),(496,990909029164687507),(499,132507057873052),(502,1013430327111630998),(521,1022435323785953426),(526,9150571465989743476917),(531,8597196168675762806985),(532,1144031961552789577),(535,1013430877135913147),(540,981901275388715101),(541,1008926177526521949),(550,14362337366),(560,8892389092256921264297),(564,140202833797270),(575,106389051217826614904102937),(579,9445782428162224464073),(582,999917323098177560),(594,123158725075029),(606,1071983720075411619),(622,117661972889721),(626,1013430326977274009),(628,72241988714110318246510746),(637,16108044397),(639,1053965471529771114),(643,13577366650333440778285),(644,71335294317890093301997764),(645,15975263202939601338387),(646,71032472495102539003814066),(647,1143997876692525153),(649,16108069098),(650,8670771448846790983843),(659,1058458075168858268),(660,311994441502579288906634756102),(666,628946084214071732561583497411),(673,14698602646),(674,671102868958674997),(677,628941550225667262401752670373),(681,752167665607172152),(691,71939757254721205549359317),(696,66801232166983733471494298),(697,1785983),(699,14630748267),(700,1917114),(705,120410953146521),(723,66800678647564632935727268),(729,14351864145614343290884),(730,1603350194404630601),(731,14499438098204019703812),(732,1541621601013594069809542570573828),(733,77077913389546309835653276),(734,1842015131635154950),(735,66527701696548),(736,1896097360766238773),(737,33249260383967549006995497),(738,3547457),(739,20871847992),(741,3252489),(742,14315015698961427202052),(743,14499483139698522718212),(744,14610163604140780027908),(745,1950072933779144723),(746,3186983),(747,1058467972921188539),(748,1715904447135522836),(749,1783468336479338502),(750,767592345487589822659620749368),(751,869297544769216676),(752,3219749),(753,3219805),(754,14765744330),(755,3514649),(757,1541591888941272553707278082113540),(758,8191340759860108230803),(759,76775940180054684647252095),(760,3252519),(763,3449129),(764,3481897),(765,3547433),(767,123709756727494),(769,121510263562434),(770,3449141),(772,3547445),(773,8670992153819391287450),(774,12396711969873451384904),(775,3449143),(777,3547447),(778,547233880191141913280371900569),(779,72544035543945052127920296),(781,17114521750),(782,93696436957034982704324649),(787,74961887183174310477234300),(788,72544035516921255206125693),(789,3219781),(791,70126220951332925597876386),(792,873790697559441448),(796,3416405),(797,1035934577795940454),(798,1947341606001797778061369811271684),(799,3514721),(800,873787398353469464),(802,196828622020711),(803,28254445676),(804,3481957),(806,3023207),(808,3449191),(809,233653603721286),(812,8670965130571285889173),(813,999917328266600627),(814,873797294629208116),(815,123709756711108),(816,1616854396015837264),(819,3481969),(820,58337681405927365620793497),(821,8707921672961913282730),(824,3449209),(825,7416419872882147139732),(828,93698835407627660078546982),(829,1144020968852832382),(830,3416445),(831,123709890977964),(836,206716306726965),(837,762643606464396684379516534804),(838,13020602547),(839,20737523748),(840,15503909065),(841,11363577191111565156377),(842,140754602934465),(843,106663500726379),(844,140754602877121),(845,11806208973589176557600),(846,77380144799411771832705225),(848,136905372786913),(849,11363464596172608610329),(850,7859159754946901352601),(851,34156213174254881401921609),(852,130306960498860),(853,1697891148137685014),(854,36574175502958527894716457),(855,1612345296145539113),(856,136901614280841),(858,1058450378587398298),(859,11437274092114985525270),(860,13135131245653316559061),(861,140754199945369),(862,112162871140533),(863,89464679908407982143356964),(864,544996034964029478),(865,129208119943349),(866,918837140670292132),(867,93694961046369001632358425),(868,1062978718233223331),(870,106663500726396),(872,69520023853916902279889046),(882,846776246755090579),(883,109963646050376),(885,999917327796682905),(905,136353804877976),(911,864790095776915513),(944,9150449851756030926901),(954,1121496924677275796),(956,136351925117048),(967,123159665344712),(970,123159531028601),(973,120410819035308),(977,136354475983048),(984,1071985918628880557),(986,1058470720022175893),(990,616566079247609641456335503522),(994,7822284278442500808763),(1007,17047175292),(1010,959377234502000793),(1023,136354475983060),(1024,123159665344633),(1026,864791196093849657),(1027,64382827035356422594650261),(1028,128655746375744),(1029,7859141737249454194841),(1030,117111143178393),(1031,117111143178387),(1032,118210789040281),(1033,1013431426891686082),(1034,83571206004823),(1035,1765453937969856518),(1036,255041944849009797556290584580),(1037,255039224581488759048977383428),(1038,127008492937417),(1039,869299194237984922),(1040,71335294173751263377039523),(1041,120960574922947),(1042,3383607),(1043,13577312604388260913200),(1044,8707921669112951423148),(1045,486424497843773481),(1046,1612349146651091017),(1047,1062978719374139562),(1048,1612350796187099174),(1049,15033426016),(1050,15033172059),(1051,15033917536),(1052,17047486560),(1053,846779546229620891),(1054,11437445230550160171049),(1055,14295793685),(1056,1878118146360385572),(1057,120960574726297),(1058,140203706212542),(1059,140754200109225),(1060,15772475570),(1061,215420307399721715249061240852),(1062,8781708649257825312970),(1063,14630748219),(1064,66527701794872),(1065,123159665344698),(1066,869298094726332570),(1067,999920078253678739),(1068,140203706212539),(1069,120960977461402),(1070,8117553784117240676506),(1071,3481959),(1072,2941239),(1073,873798394140835894),(1074,544968544019193876),(1075,842274297536159913),(1076,15503605923),(1077,2941225),(1078,13245014472893621649444),(1079,34156213151715989725290537),(1080,15705309280),(1081,1148554810352320734),(1082,1071985917487964323),(1083,126456320467046),(1084,140204444491960),(1085,3136275288292529184809),(1086,3383655),(1087,130307363242181),(1088,140754199847065),(1089,127008023060630),(1090,13577312605488510935113),(1091,1153061708312879291),(1092,136904298733751),(1093,1153058409375342775),(1094,7933059316282608001171),(1095,8634076146023561388179),(1096,486421748796268585),(1097,3088743),(1098,13577312605488510672937),(1099,2924853),(1100,117657945735265),(1101,128658297348243),(1102,136904768397481),(1103,1612349146650828835),(1104,8670956115125022974135),(1105,128658297020563),(1106,1013431976647631002),(1107,1058467972921188506),(1108,1531305793096949828),(1109,1148524020402397338),(1110,1400655222199984169),(1111,126457260597445),(1112,136904768757953),(1113,1612349146650828841),(1114,1121500773102297238),(1115,1914090321684652073),(1116,140754602959038),(1117,869297544769233046),(1118,195721459277860),(1119,9187518998432739565704),(1120,23892697156),(1121,136902688022697),(1122,195720317935657),(1123,2629943),(1124,1040453574143320214),(1125,136905372737737),(1126,70126220825223339737153698),(1127,3416421),(1128,123709756727446),(1129,3416373),(1130,140754200043701),(1131,8670969634721742938284),(1132,140754199961781),(1133,196825936937063),(1134,140754200436967),(1135,2924841),(1136,1148521271623344282),(1138,1612358493171146822),(1139,7379454296350136082472),(1140,2509049960989318357028),(1141,959370086870974611),(1142,140202431144086),(1143,1144037459111125077),(1144,4058770141606545268804),(1145,1148554810352296158),(1146,6973698021711395790996),(1148,77682855977757633108770999),(1149,7859141737248246145160),(1150,7527140881267734954138),(1151,1711436585461579836),(1152,72544035543942852164706428),(1153,1603413421222502468),(1154,1603343596931948585),(1155,15168086163),(1156,71032767728592055201939643),(1157,1657393389933281360),(1158,11437526296993122934806),(1159,140204444229816),(1160,3449189),(1161,15168135351),(1162,13577312604387119996969),(1163,990912328102273171),(1164,15705137349),(1165,486421748863377449),(1166,846779545692692634),(1167,140754200436905),(1168,1008916280176713786),(1169,11363757335096391540756),(1170,140204444623079),(1171,33249260383969198677090345),(1172,14899929279),(1173,140204444623080),(1174,986391685037899923),(1175,11437445232199628939305),(1176,873803891698974784),(1177,96721112662291393035018265),(1178,111225787599529900138831945),(1179,14429970582),(1180,1761471),(1181,17047388244),(1182,1153058407294894249),(1183,96718234826097957221507104),(1184,905331286368460871),(1185,15705210964),(1186,119860995530836),(1187,1148548761561784510),(1189,136902688047273),(1190,1058450378654703779),(1191,140202632265839),(1192,15705227350),(1193,7416419872882147139734),(1194,959372836052836505),(1195,855786745484361789),(1196,83571206004821),(1198,11437373172956055117849),(1199,923343489412268188),(1200,8265136757100646998196),(1201,96717644530288698296016921),(1202,131954281685163),(1203,1121502422638174372),(1204,963876983758012502),(1205,963880279742406727),(1206,49186790655222219092404538427870412841),(1207,594280739175997867031117398076),(1208,96717644530287597978984473),(1210,1387144423317872681),(1211,136904701452472),(1212,6789217068525479542932),(1213,123159664853116),(1214,1058467972988494019),(1215,8855509141298811019459),(1216,1117015867252965428),(1217,136354475983000),(1218,999919528095088794),(1219,123159664853113),(1220,119859250700378),(1221,14631256189),(1222,968378385838825619),(1223,14295793821),(1224,8043600154838470156311),(1225,819747501359243321),(1226,6936804533563573993620),(1227,9482747978299647369379),(1228,7859249834636969795720),(1229,15772180658),(1230,139650460000314),(1231,17047175293),(1233,15168086179),(1234,15772065955),(1235,209464213282857),(1236,108208232837426736717086790),(1237,122060556427455),(1238,128657491206234),(1239,15705260157),(1240,15704998013),(1241,8781708636061336756386),(1242,8486358059002946191510),(1243,7859182271295569412253),(1244,128657222770774),(1245,136904768413849),(1247,968391030960472212),(1248,1693453527530406009),(1249,126457461932231),(1250,98967321804837),(1251,140754200355017),(1252,1153058409979633848),(1253,911196413097301902847384584298),(1254,96718234970215894344867865),(1255,7932955736791659724953),(1256,122060220588185),(1257,1693459025088544889),(1258,1085496718383702214),(1259,1071986469458256035),(1260,1445688469493293076),(1261,29319587364915352709799961),(1262,8338770589565932830883),(1263,117269973957713831009583108),(1265,9371810782839703584831),(1266,1143997876692328533),(1267,102266125508775),(1268,2080827),(1270,1144050659828088958),(1271,792319407653467451461401509913),(1272,98966449619093),(1273,10920724722354997215240),(1274,128106796474565),(1275,15772041379),(1276,15772082339),(1277,96717644530288698228908057),(1278,15168102547),(1279,1144030862041358433),(1280,8117526766917053014168),(1281,13624737989),(1282,9445813953359817277600),(1283,136905372786872),(1284,1873559574775955536),(1285,123709756711060),(1286,112163609436357),(1287,1049462422531268756),(1288,136904298733721),(1289,1013430327111508121),(1290,1144031961552986197),(1291,810733705035440277),(1292,1035946125218586774),(1293,206716306726953),(1294,206724830036024),(1295,8560194582591139291289),(1296,1396146674501804054),(1297,127008827916394),(1298,869297544567750809),(1299,9187334333254019203238),(1300,15033409632),(1301,1148521271623344298),(1302,963211045192990294948427464710),(1303,4169459615445604016169),(1304,231454445838377),(1305,8855301946572114747451),(1306,94569275646117),(1307,37783101291024319775170601),(1308,855786745484386458),(1309,306277763768557604),(1310,15503679651),(1311,126458200121541),(1312,7859159753297432559769),(1313,195720317935661),(1314,136905372541121),(1315,136904298733749),(1316,136904701313193),(1317,17114603713),(1318,878300893853974677),(1319,1148550411902787771),(1320,11437553318590484504614),(1321,15168135349),(1322,7859218298442515480729),(1323,1616823056242884630),(1324,1148554809076883646),(1325,1148554809076883643),(1326,1153061708111863998),(1327,101165338624136),(1328,69521130771163961800278152),(1329,122608164495530),(1330,131953878605936),(1331,66527701671977),(1332,1148550412104376542),(1333,140754602934459),(1334,1148554809278423230),(1335,94569476980901),(1336,17181958382),(1337,4612172457769041305641),(1338,1121528811856863416),(1339,140202498285770),(1340,140754602909886),(1341,100067571990695),(1342,7859128224800700661913),(1343,810737553594581141),(1344,1148520721666203814),(1345,11363487116369903132708),(1346,11363757335096324431908),(1347,117656066465877),(1348,116560715817044),(1349,14899929271),(1350,72543445248124793991643189),(1351,1148554810150887646),(1352,8560244123836442230920),(1353,70126184003809280507003016),(1354,864795044384964757),(1355,14899929241),(1356,1008928377020252357),(1358,8855446083757605028049),(1359,96718677692073663307112473),(1361,140754602934423),(1362,105565599539264),(1363,1080966173539803194),(1364,14020606462192798892092),(1365,102266662002740),(1366,819754096550420537),(1367,837768498012176421),(1368,1035949974784499912),(1369,128657693171906),(1370,128654941069364),(1371,4058770141606545367113),(1372,12080635956),(1373,106663500783767),(1374,860285395698614419),(1375,118210520432791),(1376,9408852909567780593817),(1377,275398610353701809141310313729628705328442228720320516),(1378,88255385108873683681992741),(1380,1053959974776938602),(1381,1058469622188695724),(1383,17047617648),(1384,139652607492221),(1385,2080986),(1386,139650997174418),(1387,9150593984538508558517),(1388,986405430141468826),(1389,103915929772194),(1390,121510733455532),(1391,860282098304696475),(1392,119861129748566),(1393,112163139592379),(1394,96718234970215894479085593),(1395,140204444623049),(1396,1693459025222631545),(1397,136904768413865),(1398,136902688039081),(1399,136901614297225),(1400,140202162569366),(1401,631424382291869182459486134455),(1402,123709353722004),(1403,131953274978469),(1404,1117015867253096629),(1405,96718677547956825762471968),(1406,1040449724778561682),(1407,1148519072331514009),(1408,7932901677101443350675),(1409,140203236450505),(1410,6936804533563641110676),(1411,1022418282630906004),(1412,1148547113099706558),(1414,123159530635388),(1415,9371752223396405944381),(1416,9371950412572107194489),(1417,24093073464),(1418,8892344075503913148569),(1419,855786745484361879),(1420,102816283967639),(1421,873800593164091517),(1422,16643981419),(1423,16644915320),(1424,128658296512614),(1426,17047568508),(1428,1144037465017450622),(1429,139653681234045),(1430,17047568509),(1431,15168135315),(1432,2081002),(1433,8191345281054606319778),(1434,123159664623689),(1435,5152301546758361939615233331830842),(1436,123159665246332),(1437,855786745148760218),(1438,13245226151423164997673),(1441,7859182273494592667801),(1442,8707921672961711906989),(1443,1049460773398061253),(1444,2080954),(1445,886437612311621326649788104756),(1446,108505704505396984495743049),(1447,837753101695492154),(1449,17047175295),(1452,14765744319),(1453,117661166960761),(1454,4612172442925030350889),(1456,112712828297402),(1457,123709823869082),(1458,9150621011634435088584),(1460,117661972267129),(1461,123159530406009),(1463,9371765743541136859193),(1464,16644522104),(1465,828762948898160788),(1466,1144031966519083093),(1467,1523839),(1468,17047568510),(1469,13873095594086592053374),(1470,17046683707),(1471,17047175294),(1473,17047683192),(1474,76773430940915565561577492),(1475,589330793994158900944882360507),(1476,999919527222878402),(1477,206716306726967),(1479,5152326320066331323638861588832314),(1480,628946083992472085405134463034),(1482,963886881375723584),(1483,136353804877948),(1484,7933005284633897877655),(1486,1058467972921188543),(1487,123159664623737),(1488,122060489179287),(1490,7121289989799294681236),(1491,1049460773398085829),(1492,17047175226),(1493,999919527222878399),(1494,1144050659827368009),(1495,824258248618221716),(1496,6936800029964349243545),(1497,7158138430403755819156),(1498,129205636866194),(1499,4868347815329774526718913725030453),(1500,9371810779537410564153),(1501,995395035397914781),(1505,628946084214071732561583235245),(1507,140202431144134),(1508,8707921672961711890605),(1509,17047544035),(1510,13020651699),(1512,15168192699),(1513,129208120000699),(1516,1603421121427783748),(1517,131957099831408),(1518,122060556427451),(1519,120410080796826),(1520,9150449851756031451193),(1521,1148554259388391624),(1522,1148550411768783038),(1523,986394983572717723),(1524,41210733303920002489306637016455602344),(1526,636372513937292176323742294152),(1527,71939794188739549450485915),(1528,106663500767381),(1529,9408956493459728589012),(1530,7084387493899240202298),(1531,123157785583712),(1532,12885942336),(1533,6936804533563976687785),(1534,117660227444822),(1535,120410214858907),(1536,1008922877246545978),(1538,1013430877136019658),(1542,423352640342439435601632133959858642149417),(1543,66195846816388292105576610),(1548,9408956492909704298696),(1550,8117553791814291906722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1846902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17bc5c180250221 0x121c1e3877c804b 0x1ff426a85ab0ade 0x1c2698463004a) (w 0x9d42ef899e8223 0x22f409784d50222 0x943fe87f7119e 0xf4c31e4111800e)) (q (w 0x84432839301ba 0x1bdc3c98bb9056e 0x255a1e3c74d0d9e 0x2194587819905b2) (w 0x1ac0488bf10446 0x30c060876516de 0xa0408a80371426 0x280445243d38e9a))) (q (q (w 0x1c5c20a87b90892 0xf1c598803f07a6 0x1d342b7813d0efa 0x135420f84630222) (w 0x11dc2808b8309a6 0x2f6433688250cfa 0x1ff400387f7117a 0x9433788cf066e)) (q (w 0xfec32f87b88223 0x233c19b81110f92 0x4460128b830cde 0x1c5c3dc8a131429) (w 0x2e2c12e84870eca 0xf1e2ad87930b56 0x2c444cf854b1449 0xf1c3fe84d509ca)))) (q (q (q (w 0x134c5c180250222 0x109c3dc43d3800e 0x1c5c20484150f92 0x134c5c1802507a6) (w 0x27406043d3800e 0x95c38b8115006e 0xf1c1e9874d16f6 0x134c088855b046e)) (q (w 0x940038b8309aa 0xf1e1d98adc8223 0x9ec20680270f71 0x1f8c0038b8309aa) (w 0x2e0c28780250222 0xf4e01281110fc6 0x10f443283db0f71 0x19f419b8021086a))) (q (q (w 0x1a2415b866f119e 0x1e4c1e9874d1772 0x1fdc3fe85011706 0x9408887e3000e) (w 0x143c4aa899e87a7 0x1ff45c1840d0f72 0x7e444643db8fc6 0xb64071442781aa)) (q (w 0x1d945b785190442 0x4b40a781610956 0x38e24c819903ee 0x27b4213803f0cf5) (w 0x4bc3be8b3101c6 0x209445e83370ade 0x19d433688cf10be 0xf6c20687b90cde))))) (q (q (q (q (w 0x1f8c26a84d307a6 0x1fdc3fe87eb0222 0x1e01280071706 0x1c5bd858313d9) (w 0x9408883d307b6 0x58617482c0800f 0x143a160c03f0cf6 0x9408887e3000e)) (q (w 0x250429d40079706 0x233c43e86630952 0x9628f84a10c86 0x44639d83fb0e79) (w 0x44608886891729 0x1eb21e9c1971259 0x1c2a1edc41b082a 0xf6e1ed8705081a))) (q (q (w 0xf72213c25d0ab5 0x1cc00b448793e2 0xf4c417867a802f 0x55c255450f832e) (w 0x12ac0e0853c82af 0x70642f86670a46 0x742042c08507b9 0x152e00381d18a5a)) (q (w 0x5403e80d51601 0x1baa2c1c1eb15f2 0x2b7c21945ab88de 0x125c2c145ef8b12) (w 0x1c5dd85bb0932 0xe6c08e81eb0326 0x7822c1c4cf0a96 0xe6c296845b0786)))) (q (q (q (w 0x13ca0f0c1eb1776 0x116c24c83850336 0xe6c1e1c52d0b76 0x12640a48bba8d0f) (w 0x2fa410c46cf8aaa 0x99436784f114de 0x1a1c07680ef132a 0x160c1cd88290a5a)) (q (w 0x160e267854b000e 0x13cc2f7894714c1 0x116c24c8497070a 0x64c003852d0b76) (w 0x153426780390736 0x169c470828e88b7 0x116c02380e501de 0xe6c003811d03c2))) (q (q (w 0xf0c003411d899e 0xbe40e241e18736 0x29bc211821b051e 0x3bc36784f109de) (w 0x160c08e81e101da 0xe6c003852d099e 0x26c00a411d8a96 0xf0e17b8be4851f)) (q (w 0x4762a5811d0949 0x1daa22dc2f70b19 0x4743db856f0786 0x109440f411d800e) (w 0x16421e1c2eb0b22 0x1b3c277842305e2 0x1a1c07780e903be 0x4741cd859d0786)))))) (q (q (q (q (q (w 0x3a62a580070a5a 0x18c443182d9068d 0x28ac417863b1262 0x65c16483d30a1a) (w 0x7ac296804913ae 0x1364029804b000e 0x163208ec0e90326 0xe142848b870a9a)) (q (w 0x77e0c9852d0096 0x1c0ef84610239 0xbdc1d6411d81d2 0x476003811d008e) (w 0x1ffa0efcb1b0d99 0x1c2a584970b56 0x1b94239842c868f 0x6b41d6c38703be))) (q (q (w 0xd1c27884ef035e 0x14c02589d7023a 0x14b40c980e909b2 0x1f40ef41ad800e) (w 0xd1e13d8497160e 0x13c427781af0759 0x14b44eb8147068e 0x12c1c285e4868f)) (q (w 0x3a400381ad068e 0x6b62a583db023a 0xd1e2398bef0859 0x474414804701d2) (w 0x6b402280070a5a 0xbc4239859081d3 0x3a4296811d8b3a 0x11bc2c540e9800e)))) (q (q (q (w 0x3a42a487ff035b 0x3a6003852d0a96 0x7ac35e805507b1 0x2e7440781de80ab) (w 0x64c5f280070b12 0xeb6003852d13ae 0xeb41e1c4730b15 0x64c130852d00aa)) (q (w 0x15600380e909b2 0x98402a80e70095 0x107202ac0e909b2 0x3a40c98055099e) (w 0xf9c28880e680ab 0x71202ac0e900aa 0x13c427982f71212 0x39e003852d032e))) (q (q (w 0xe6c23989ab0389 0x712074c00703a2 0x2fcc00381d185ee 0x14b422d80070b36) (w 0x19fc0f043ad800e 0x2af20f0c0e9075a 0x14b40cd84f10aaa 0x3b45f2882903be)) (q (w 0xeb407481e101ca 0x4a42ab40e5800e 0x14b4072849909e2 0x14b41a340e5800e) (w 0x3a40c980531052 0x1c26c83ad01ca 0x354305892c80a7 0x3a62cd879481cb))))) (q (q (q (q (w 0x14b407481ad09b9 0x14e02984cf000e 0x3a63b1856f0e9d 0x162a0cdc3870bc9) (w 0x11cc46b41ad8a5a 0x14c00380e715ba 0x2fdc20085dc80a7 0xbe407f862707de)) (q (w 0x209438f859b05b2 0x14c26789d30cda 0x1c0e2800700aa 0x2d92029c00708e6) (w 0x11cc02980070b36 0x11cc00381ad000e 0x1c296811d000e 0x14b42a483c280a7))) (q (q (w 0x14e2bc8053000e 0x71402ac46f1251 0x2a8c1f740e788de 0x6b63ff811d88de) (w 0xfaa0f0c56b16b5 0x15c21a3c42b1386 0x74402943ad884a 0x14e0038473000e)) (q (w 0x1e7a0e8c0d31149 0xac444843c3880a 0xbdc0298b70880b 0x11cc00381c5000e) (w 0xe742194053800e 0xbdc0d48014838b 0x1edc1fe87c6883b 0x109643b87e88847)))) (q (q (q (w 0x126426f8bed0aad 0x3e400a8433130a 0xdbc02a89470146 0xfbc5a38bc7007e) (w 0x116e17885b086df 0x6bc1bc882f06c1 0x30c18883d7037a 0x261c1408037021a)) (q (w 0x2b7422781d90796 0x29dc26f802e8187 0xbe1b785930186 0xba061c1d90621) (w 0x135426985b108b6 0x164a017c00700a6 0x137c16e436f81f6 0x22941b784490856))) (q (q (w 0xd9a017c007005e 0x156c57c8981047e 0xbe017857885bb 0x1ffa1b3c3851099) (w 0xdbe01783db152e 0x15bc3b3890d0e9d 0x1a230c66d104a 0x3fc06044a580aa)) (q (w 0x12940c344cf81ea 0x1296003802f0b26 0x6be13581af05a9 0x19d442f88db178d) (w 0x2ba216ac519030e 0x13661f780a7013e 0x137604e81e90301 0x2e2c3aa83fb0ead))))))) (q (q (q (q (q (q (w 0x1c4c08884dd172a 0x12942c382d509b2 0x167c017805309aa 0x44643b800706de) (w 0x12a428c80550b25 0x217c3f48bc70696 0x1c0178b690cea 0x2e2c24642d58222)) (q (w 0x1e4416a8b69082a 0xdbc2cf81110f6e 0xaa017c007005e 0x1db43a78351069e) (w 0x12ac2b784a90dd2 0x118442f80ad10ee 0x137c0c982dd0cea 0xbc407d82f90866))) (q (q (w 0x15428c82d90a66 0x14c017858f0b16 0x9c5f0402b800e 0x9e2ad8ae9046e) (w 0x2b6017858b000d 0x2e7a088c2f90b1d 0x217c254834b178e 0x1d2a16ac7e90cea)) (q (w 0x106c11f87150fca 0x1d8c16a855b004e 0x1c05685190222 0x1f84029802f09a6) (w 0x1542c740278056 0x1c01381ac8057 0x3c42454027805e 0x61c02ac449114a)))) (q (q (q (w 0x1c01780270056 0x2b40158b68815b 0x1c017802700aa 0xae5798592804f) (w 0xbe33f8acb0855 0x14202acb610715 0xb6c35540518726 0x1d7c497872c815b)) (q (w 0x1d9a0d6c7e70f1a 0xb563bb871d112a 0x5a013c02716e1 0x125c5f8401780f2) (w 0x7a43ba85570da2 0x23cc5a94079934a 0x1e216ec0270af2 0x9fc52f407984ce))) (q (q (w 0x231c49742f1810e 0x23cc16e8b7e86df 0x5c216ec0270af2 0x28dc3c043938b32) (w 0x11863d987230eaa 0x15a246c5990d29 0x23fc15c85230576 0x19943408895122a)) (q (w 0x1edc54387e0894b 0x225432688b289b3 0x1c743b3874f09bb 0x14642b78777154e) (w 0x165c52388d90b16 0x214c16e8027133e 0x1db455b87688a13 0x29942808a890ade))))) (q (q (q (q (w 0x267c2cb858b0a32 0x9c16e850909a2 0x2cf4459450990a6 0x23643c887630a1b) (w 0x1e94268872f148e 0x165c2c5851907f2 0x1dec3db87c70fbe 0x142601388530a12)) (q (w 0x265a2a5cbf112f1 0x15742a5849900aa 0xd4c55185570b32 0xfbc1f5865b1742) (w 0x15601382dd09ae 0x9c02a84d11561 0x1536284899f00ab 0x14242a680550fbd))) (q (q (w 0xb5633282d48a13 0x1e1a230c4610ed5 0x1536394875b146e 0x20456e814716e5) (w 0x13445c48ad507c2 0x99c4d280791336 0x51c004457183d2 0x23642278add0b5e)) (q (w 0x64c32f84d707b2 0x289a004c5710a26 0x201c0f482ed02d2 0xf7c46c844f0b5e) (w 0x197c0048aed07b2 0x262b885130326 0xf7c176c0810029 0x1e44cd84d11712)))) (q (q (q (w 0x22d22b8c1e9134a 0x155c19482f91742 0xbe4513432983d2 0x15c4194849b024e) (w 0x142416e80090aae 0x16ba004c1e9004e 0x6dc2b180f10622 0x14d4104820b0866)) (q (w 0x125c4cd8b9d070e 0x2b7432f89a515aa 0x9c1ef808107b2 0x269456a41b785ba) (w 0x6f40dd88eb0417 0x64c1a0833d0a2e 0x15e416e84d7036e 0x28cc49341b78a12))) (q (q (w 0x1ddc396875f0f1a 0x19442b782d48a6b 0x170a16ac4a90a02 0x1e443b1824705b6) (w 0xb543bd872f0e2a 0xd2c28c8a590a6a 0x545ce83970b26 0x269440683df0102)) (q (w 0x554083864285ab 0x218c24f82470126 0x23ac4b486310c82 0x145c0de81bb05e2) (w 0xd0419e837509f2 0x269416a832d0326 0x135c0db80550af2 0x24284802705ba)))))) (q (q (q (q (q (w 0x41e1af83968013 0x7bc040831715b9 0x41c10581b787c2 0x9c2688ab104fa) (w 0x145c1eb83b28417 0x2e240c9842b067e 0xb7410582d59406 0x15e4013827d09a2)) (q (w 0x77a105c0090a12 0x15426881b7020e 0x15e401389a504fa 0x9c268827d05aa) (w 0xb7428480090416 0x1ff44e280248013 0x1562b7877c804b 0x1ee43e483fd0e2d))) (q (q (w 0x6de2808404820f 0x1c520efc3ab0a2d 0xfe43e3420b8846 0xc5e3db82d58f4a) (w 0xcfe3fa851f0ff9 0x1364544856f1241 0x1d9c539873486bf 0x14042b78c010e3a)) (q (w 0xd7c26c84d114ca 0xd7c2cb811086bf 0x2416e83931516 0x2a3a088cb49004e) (w 0xcd43c788f10a32 0x15bc3b6876b0ed2 0x9c16e8a650a02 0x18a218bc3171692)))) (q (q (q (w 0x19e21afc02709a2 0x5542468791115a 0x1cbc3b1874b0476 0xc5c268835f0ef6) (w 0x4445a482dd004e 0x2edc3bd43178012 0xdd62cc861686bf 0x2ac426883ef1546)) (q (w 0x9c5a48111062e 0x197a088c00905ba 0x1f8218bc449068a 0x193c1ff88cf0d72) (w 0x1ff43e3834d11ca 0xb744cf87f50f4a 0xb7453243458222 0x146417c85928757))) (q (q (w 0xf5e330882c8767 0x1da43b883bd0766 0x2ff428083170ade 0xece1d58111068a) (w 0x1a021f0c86112b9 0x2eac47f83df0b82 0xadc2c98b59086a 0xfe428c83d687f3)) (q (w 0xef424687670472 0x1d3c3b487350ee2 0x2ff428083170ade 0x4441a280090766) (w 0xc5c59c83ab004e 0x3c445243458222 0x197c1b883ab8912 0x9345ae43b38892))))) (q (q (q (q (w 0x15bc38e87350ece 0x2d2453285010726 0xb74004834509a2 0xd142688629004e) (w 0xf5e16e8009004e 0x15740a78aff0e29 0x18842c7817312e2 0x181c46982d90bf2)) (q (w 0x9340ea82ab0602 0x1fd41c9879112ea 0x12341af43018fc2 0x1cbc3a589c50602) (w 0xecc5a483d70ef6 0x2416e834509a2 0xdd2088c0270222 0x2a2c5588aa309a2))) (q (q (w 0x9c08883ef1692 0x1d12004c00905ba 0x1d0439c8b4b169a 0x2421240278e8e) (w 0x1c6444a87368013 0xb7651487e08223 0x232180c2870ac9 0x15e2046c06101c2)) (q (w 0x1592070cb4911e6 0x102c37343458012 0xe4e2b786fe86eb 0x9cc31443b3881e) (w 0x28a454483b3050e 0x1eba1d9c0e1068a 0xdfc1ba43d788c2 0x1ac40048a99153a)))) (q (q (q (w 0xd14133827d07ae 0x1f721bac0e10766 0x3841ba87710a9a 0xecc1a2827d04ce) (w 0x24fc397437590ee 0x1d8c46982710c42 0x276c03b82db0406 0xece15582370216)) (q (w 0x1c54143827312dd 0x1f843bd82ab0766 0x2b921d9c7f50f22 0x1cbc38a82db06de) (w 0x99c13e827f0ec6 0x1fd41a283b30e96 0x1fa43db87e10f22 0x123407083750ef6))) (q (q (w 0x8f438040e19692 0xc7c40943458472 0x90c363437586fa 0x12141ba837e8767) (w 0xf5e2cb855e86eb 0x384004856f133a 0x38400483d687f3 0xeca070c3f90fbe)) (q (w 0xfe64f783b3918e 0x1ea43c087550e0a 0x1e0438282430f5a 0x13d21fec7c50eaa) (w 0x90c37d417582ea 0x8f44254345868a 0xdbc4f7407780ee 0x1c5c4f187650e62)))))))) (q (q (q (q (q (q (q (w 0x257211ec7930fc6 0x1e4a1b7c9fb118e 0x101638b874d13b6 0x108e1f78b9907d5) (w 0x1e42230c27f0ac9 0x56c25544858ade 0x14d629088168a13 0x10629180410955)) (q (w 0x205c2d9852302ad 0x1aa20abc5cf0b9a 0xc840e3454d837a 0x15c60fe8760838f) (w 0x7921a2c2fb0689 0x114404241e58522 0x160e00988cc810b 0x9a25ec4950979))) (q (q (w 0x3542f64027894e 0x169e1ff896c8b23 0x29c200fc01f1585 0x16ce29885ab8b2e) (w 0x14c42ddc4750b15 0x170e12d86ac8b83 0x35a252c5010949 0x141452140d78482)) (q (w 0x1776087848a8a0b 0x1fda2f6c28514e9 0xe40be45ef8a02 0x27a2305c3c50016) (w 0xa0c49e462788ca 0x113622687c88c53 0x382318c16d0319 0x11945d446278c4e)))) (q (q (q (w 0x29aa313c62701c2 0x2ca231dc4730b2a 0x77a320c4d90ad2 0x134418046438736) (w 0x11cc2eb841c8c9b 0xbdc343c0d30d6a 0x1aae0e7853c8d53 0xefa356c89b13f9)) (q (w 0xefe28d83bd0cc2 0x2732330c2f714f1 0x28e40ce46b9856e 0x19ee48b867a8d8f) (w 0x1fc2367c3bf0efd 0x1b463fa87a5077e 0x1af220ec4730839 0x24043fe46e5870a))) (q (q (w 0x5240dc892c8dcf 0xfdc49d46e98662 0x1bae42986a91072 0x1a2382c99b0029) (w 0x1592385c07d012e 0x1c7e13e8713899a 0x35407286e50865 0x214c1fb883681cb)) (q (w 0xfdc375894287ef 0x1cbc28d84dc87ef 0x1b963c887f10ec6 0x2542375c3f70899) (w 0x214c1fb86eb0d52 0x1e94205883887ef 0x1bae14385af127a 0x1bae37589591071))))) (q (q (q (q (w 0x7c413982f3139d 0x20e437389590e47 0x2202375c3f70dd6 0x15a44f247378b5e) (w 0x1bac39b873b9072 0x1cec3918b908e6f 0xfdc39b86eb0522 0x11c407246eb9276)) (q (w 0x155c4cd8ad50e6f 0xfdc37581eb134a 0xfbc1928ba08dd7 0x8e4111473b87d6) (w 0x1d7c517871a8e7b 0x1d46399875d0ea2 0x1d5611c82410e31 0x1f6c3cf84190e1d))) (q (q (w 0xdec1918a908ec3 0x104c09382348647 0x1fd4517872e8827 0x1da63f8874b0f22) (w 0x10b2375c6eb1661 0x3e43b8c4331566 0x6760ce82a28eeb 0x3823bfc56b0fb5)) (q (w 0x1bae1fb86eb08e2 0x278c3dc84050fc5 0x6b43bb44058efa 0xdec1d083ca835b) (w 0x1cec3ba478186fa 0x7dc4fb473b87de 0x155c07280148f2b 0x1ea60f5899b134a)))) (q (q (q (w 0x1eda3d6c30113c9 0x1ebe419856912b2 0x1ece37584cd0602 0x1ee437584cd0f59) (w 0x6823d6c7b30fc6 0x15a43db87a5066a 0xfdc3d682910e46 0x1c062078700866b)) (q (w 0x1ee219ac3350f5d 0xadc3d3824d10f6 0x1e4c398874d0ffa 0x1ea219ac7ad066a) (w 0x2cc41fb833508e2 0x1e542388422866b 0xe641bf472387ee 0xfa42158a990716))) (q (q (w 0x4ac14f841312c2 0x228c1a9801505e6 0x99c57787230646 0x132c2b281f11226) (w 0xdfe1fb83350dd6 0x2a641f7803f051d 0x1eb4144879508e2 0x1bac265856506fe)) (q (w 0x1d8a147c3f7066a 0x1d2c3c8872f0c3a 0xa3c598437f8fd2 0x1e5439b8014851f) (w 0xd4c59881eb0aae 0x7ac35885570646 0x132c1fb8565051e 0x2baa147c6eb066a)))))) (q (q (q (q (q (w 0x13341804323899a 0xa3e1478b48866b 0x5211ec23d0ef9 0xfdc0b087950bae) (w 0x58614783f708e2 0x2cc2147cbf10b21 0x11428b416182c2 0x5845a4438b808e)) (q (w 0xbdc343853282c3 0x11bc070841390b2 0x163a2c8c3f702c2 0x39c2af461d85d6) (w 0xfdc0b085910b2a 0x58637287f481cf 0xbcc51c867f16c5 0x521fbc0d303e2))) (q (q (w 0x175c06981a90d6a 0x24ec2b48b748353 0x247a16ac93b05aa 0x16842af45918b42) (w 0x19e0dd80668d63 0x6a20ddcb170469 0xfdc07346e588ce 0x19345c886e687ef)) (q (w 0xfde1fb829105aa 0xfdc1058569020d 0xcfc45b8610820f 0x1ff43b1837f0e5e) (w 0x119c46b420b8fd2 0x39219fcbc30cfe 0x126424b8ad508ce 0xe1421740e5867e)))) (q (q (q (w 0xf4c033433f8896 0xcfc35e8517008a 0x41c59880e701ca 0x19e07382d51196) (w 0x1fd40d0832d0049 0xa1401c8b910fd2 0x9644482910ac6 0x92072c6e501cd)) (q (w 0x169431480e509f6 0xba403380e705aa 0x234152402580ce 0xc6410a8331022a) (w 0x259c161827915ee 0xb54314802503d6 0x9607380670b4a 0x942f684cb0c15))) (q (q (w 0x189c07382d500ce 0x270c14e402581ce 0x9423180e107d6 0xa3c56a406781ce) (w 0x4ac58c40e58f2a 0x228c00a81f70aae 0xfac033835301ca 0x9423180e107de)) (q (w 0x15ac395402581ce 0x29b2033c665112a 0x39c23280e105ee 0x1c043c34025804a) (w 0x396249836881c3 0x288a073cafd07d5 0x71444741078d2e 0xa3e023895e838b))))) (q (q (q (q (w 0x215a16ac9610859 0x5206ac0d5038a 0x920e2c5d7165e 0x2cc40e281f710d2) (w 0x65c28884f0838b 0x1d944ae8716867f 0x7121b4c7c90e9a 0xa9a0e2c0251796)) (q (w 0xea41a443d38d8e 0x1e4417087628693 0x11c423386408753 0x7e41e941c5838a) (w 0x168c2af43f7802a 0x168e13f89768a2f 0x17b63f084190e29 0x15ac3b0460b8f4a))) (q (q (w 0x12e2320c60b0c4f 0xe6c0ce46978926 0xf4c0f5842d05aa 0x28f406982f708e6) (w 0xbdc52d8b0914da 0x67601281c508e6 0xb5601283490325 0xd262cc84730d29)) (q (w 0x91c0498a570d5d 0x26d2123c34d02aa 0x64a136c2ef04da 0xef450442ef8a26) (w 0x1b3c3c1434d919e 0x1d0a34ac7890f0e 0x21fc0c94027804e 0x88c4638afa8d5f)))) (q (q (q (w 0x1b3e123872c8d8f 0x1c82372c3bf0ebe 0x1b9e3d0875309ba 0x1a9c38886e50fd9) (w 0x1e2a372c6e70efe 0x26e234ac78d0d2a 0x9f443346e58dca 0x280c43f84f68dcf)) (q (w 0x15bc01087348dd7 0x280c37584f28e03 0x1bae239800889e7 0xa6a391c6610abe) (w 0x1a1430285c51246 0xdbc3e347358d02 0x1f843b187150e96 0x1c021b7c77b0f22))) (q (q (w 0x2a7a380ca650a02 0x1f743bb81ad118e 0x1fa20d6c7110ebe 0x2a7a0b0c4fb02c2) (w 0x13f434a43b38766 0x1bfa27ec78d0f16 0x28a42b7876d0806 0x121624287668d2b)) (q (w 0x1d7c14c83bf0eb9 0x20340c985648533 0x21c13f83c704fe 0x1fc1ef43c79086) (w 0xadc4b183928dff 0xa6e34285c50536 0xe4e4c28add090d 0x25ec39185970d29))))))) (q (q (q (q (q (q (w 0x1292243c7230b2e 0x1d3c38e82230c1e 0x15bc34f86d50ee6 0x139c2c982d9035a) (w 0x8dc144865b0aae 0xcb448141ad8aca 0x1cd4488806b07be 0x6b446187010d02)) (q (w 0x159411b83ef0122 0x1d2a0d6caa51452 0x2b9434d872f113a 0x42c111860f0c46) (w 0x1f843b1871505b6 0x6b43bd87f50f22 0x1cec11b842d086a 0x159404880f91742))) (q (q (w 0xd2424383ef1562 0x2439185950b2e 0xf1c30b41ad88e6 0xa1c39183490b2a) (w 0x6b423980090aca 0x1f0c36787a0835b 0x121e3f387110ebe 0x1f043cf82470e55)) (q (w 0x1b92123c70f0eba 0x13ec24382470a36 0x1efc203879c8c2f 0x16542cb86170e1a) (w 0x266c20e44078e46 0x6b40f584070f2a 0x2c842b58246880f 0x28c43328914848f)))) (q (q (q (w 0x1ccc38d83bd0a02 0x1a1a20ec75b0ea6 0x17cc412822105b2 0x5e60aa803302f2) (w 0x1b8c36982530df5 0x1bb412987388c2f 0x75430b81790dae 0xb644a741798522)) (q (w 0x24c28086c70d4e 0x1c9439087190216 0x5e623981790df2 0x1bc43a082530e51) (w 0xa442cb81790db6 0xb6436341798e46 0x185e343810b0126 0x1c343ec87bf0e86))) (q (q (w 0x101c123841d02f2 0x16542cb8993090e 0x1d5a0bcc1ad0e46 0x91e3ad87530532) (w 0xa6639185970c4d 0x2b740d986af07b1 0x7ac373827d0aae 0x1bf420c87528367)) (q (w 0x10641ff8706880f 0x1e5c30b8738883b 0x101c1a2841d0e06 0x1e540b681b3106e) (w 0xd2401481790532 0x6b439185950b2e 0x1c841df872a8053 0x5e627d8a8d1236))))) (q (q (q (q (w 0x1ac0d9c5d90041 0x64c1ec83df086a 0x13ec0bc82870aca 0x8e443882b70a26) (w 0xf1c0138bdb048e 0xd2401486a91642 0x6b439185950b2e 0x9c35484fc804f)) (q (w 0x1c8c2ca85970692 0x100c3e04027835a 0xa6438856b0e1e 0x1d7c3a8851b0eb9) (w 0x1d1c5ae872c82f3 0x94c3a242478eaa 0x15ac36e86f30e56 0x19345908179048e))) (q (q (w 0xa4427d8029078e 0x16542cb83490d52 0x9e01381ad0e46 0xd2401386a91011) (w 0xc7c5c44027835a 0x165420980268053 0x1b42013c1ad0e46 0x16543f487c709f6)) (q (w 0x1c8c2cb80270fc2 0x584326881482f3 0xd240bc87c70fc2 0x9c35485950b2e) (w 0x1cea013c723035a 0x1aa4013816188de 0xbe41164027835a 0xca20bcc26703d2)))) (q (q (q (w 0x5e4093801508e6 0x9c0f485571136 0x15e429980b882f3 0x1c8c2ca802708e6) (w 0x8b62aa832a835b 0x9cc123c6eb0ac9 0x91a14cc0270d52 0x6fa123c1ad0d52)) (q (w 0x138c27681bf83ce 0x22c4f889fd0866 0x1aa4168859507be 0xe4c1a48723004e) (w 0x8042b78aae83cf 0xadc55486810c0a 0x25f421a8aab154a 0x1aa41a481e71712))) (q (q (w 0x52c2ca82370532 0x9c13389f904e2 0x269c38e414b8e46 0x52a0f3c56f0042) (w 0x52e0d6824708e6 0x52c39185971671 0x2a0409381688297 0xeb20d6c0091226)) (q (w 0x5e4045424783e2 0x15e20bcc0270d5a 0xf640d68589048e 0x52c57685650326) (w 0x1c8c2ca8513004e 0xa6607c8234848f 0x126c09581270375 0x49e17a891303e2)))))) (q (q (q (q (q (w 0x1cbc3bd882b0e95 0x49c2bc41bb8f22 0x91c1398179067a 0x6b2093c0270296) (w 0x52c576856508e6 0x441b04179804e 0x49c03c808b06f6 0x1574139814b15da)) (q (w 0x9c0bc8aef0e46 0x6b651f8780824f 0x5e42ae8aef024e 0x1c8c2ca85970296) (w 0x11bc5454127804e 0x9e01381270297 0x7c41d684b10b25 0x49e01382f51226))) (q (q (w 0xf6409389b10375 0x159427d85130326 0xd241e38a071492 0x12d41184127804e) (w 0x5e60fa89fd00be 0x7a419488690029 0x15941ef81790116 0x239c3944179804e)) (q (w 0x272c29d8111120a 0x6ee0f988688223 0x49e093847302f1 0x281c0bcc2ef0ac9) (w 0x1dc2093c027024e 0x22c4f884730022 0x8c6133827307be 0x163c114855d0975)))) (q (q (q (w 0x2e2424982f90aae 0x9c11884730052 0xe1c4d94127824e 0x21244fe8913002a) (w 0x6ec09384910a62 0x8455a4127804e 0x244408886630cfa 0x2f6c404806780ce)) (q (w 0x133c2c985190ed2 0xf6427d803b086a 0xd241e38a071492 0x6ca088c879004e) (w 0x6ee55a81b3856e 0x21ca088c4730221 0x21e432042318a5e 0x16544e441118222))) (q (q (w 0x446088802702f2 0x294c0408493020d 0x2022083ca3d0512 0x41c13e8b390376) (w 0x44411b8127004e 0x1ac21a834909f6 0x41e32f83d907be 0x6cc28c86970cb9)) (q (w 0x19e4048bdb00ce 0xef448a88410cc5 0x1e94397874b138a 0x19c3fa87910fc2) (w 0x1fc33081670aba 0x1ac08383c7050e 0xf641ef84fb086a 0x44411b81270692))))) (q (q (q (q (w 0x18ec0138a3d0cbe 0x41e32f864080cf 0x24c436681e70cb9 0x5e60fd85570926) (w 0x21a4094811f037d 0xa1c03f82d102f2 0x10d456e8107078e 0xf641ef84fb0a26)) (q (w 0x44409380270692 0x19e013892500ce 0x41e50184730539 0x9f40fd411f80ce) (w 0x4c24985570b06 0x11cc0148b890022 0x444093802705de 0x9c492811f00ce))) (q (q (w 0x5423985d68053 0x19e424879503f2 0x12f43de4111804e 0x2c245ce835b096e) (w 0xa423985310922 0x2c22014c027024e 0xd643ba811f9272 0xa423783ef07d6)) (q (w 0xd541bb4029804e 0xf6422780150796 0x49c19e8014824f 0x28f4088847301aa) (w 0x13142af859715ce 0x15e4088c029004e 0x28a414d8700824f 0x2ec1b78aa50253)))) (q (q (q (w 0x159c58482d901ea 0xf7c1ee836b086a 0x54031890700ca 0x12e41aa8229024a) (w 0x12442988849096e 0x2b9c1a48111024e 0x13142af859712ee 0x2072032c029004e)) (q (w 0x9c014806508de 0xa615b8864804f 0x19601385b10cc1 0x446045810d0cd1) (w 0x28e40d583250b06 0x34c47e87710866 0x35456e844f058a 0x1945ee82eb08e6))) (q (q (w 0x34c40f412788e6 0x19603282eb024e 0x49e17a81f10729 0x11cc09381d100c9) (w 0x49e17b859280cb 0x41c23980650a5e 0x41e0138c1880cb 0x16c457181d90221)) (q (w 0x34c1e9898503d6 0xa741c0866105ee 0x41c01380110026 0x5e606987708223) (w 0x9c26d81070222 0xbbc08381d100ca 0x9c3d1406580ca 0x162c2cd87a2820f))))))))) (q (q (q (q (q (q (q (q (w 0x9c032852f08e6 0x116a032c57900ce 0x14c42c58b09004e 0x26140ca816680cf) (w 0x152407d82f909e2 0xd6c05784b70986 0x2c242c58b9d00ce 0x194298849108e6)) (q (w 0x229407d8b088223 0x196032811108ca 0xbdc0698b3b01cd 0x11bc06a8bdd15ba) (w 0x47a06ac57900ca 0x19603280d508de 0x28e206ac02717c5 0x105c3d240e781a6))) (q (q (w 0x15ac27f41118fc2 0x9c58f41118222 0xf0c3e041118222 0x102438a411f83c2) (w 0x47c58f41958f8e 0x10ac4e185ff004e 0x35403281110892 0x47e132822e8223)) (q (w 0x3540328ab1020d 0x41e068843280cb 0x6ce4a3845b0b15 0xe1406583e717dd) (w 0x6ee4be842b085a 0x10ac1c283c90755 0x35403281110892 0x6fc2968a68837f)))) (q (q (q (w 0x19606a811100ca 0x1fa206ac12b0aad 0x9c56b41118952 0x1d1c15887768257) (w 0x24641ec41bf8fea 0xc420e8c4730856 0x2b8c08680b70356 0x16c4192899911fa)) (q (w 0x34c33084330ee2 0x2b7401383cb05ee 0x11cc1ef8065089e 0x20744c141ab83a2) (w 0x7462398065004e 0x6ac0e888a30115 0x74648c829c8357 0x39a0d5c4730356))) (q (q (w 0x11cc5ee40e785ee 0x7840738adc83c3 0x254a073c1ab03d6 0xc943b841ab8502) (w 0x39e073857883c3 0x119421589190cbe 0x1d22073c0e70892 0x6220f3c571100a)) (q (w 0x1aa407341f9851a 0x217c254842483f7 0x194c18942298cea 0x14645b889c10cea) (w 0x2e740b481b10466 0xd841938013070e 0x2cc01b80b70696 0x241e5817d06ee))))) (q (q (q (q (w 0x9c1ef81fb152e 0x19c2278add00ca 0x22c23983d901ce 0x2dc37f8982816f) (w 0x28c1f741b1804e 0x11cc05b81b103f7 0x2ed2095c12b016f 0x39c032812b007e)) (q (w 0xfe05b880f016e 0x275a033c06701cd 0x15bc4e240b79182 0x19bc46784a3155e) (w 0xdc5b8812b9382 0x6c6004832d035a 0xa32119cbff1309 0x5040c5818d03b2))) (q (q (w 0x9c54b81b08283 0x27e4354847300ce 0x19401f833d002a 0x8a44e041b181ce) (w 0xdac28c81250282 0xfac0d985570696 0x8cc5b881b11306 0x54004849913f2)) (q (w 0xd0419e80e70d52 0x19401f847300ce 0xdc4c14125804e 0x2dc400481ad0256) (w 0xcb403280e70d52 0x9c01f847300ce 0x27f427381068013 0x39c01380090056)))) (q (q (q (w 0x4940fd8473024a 0xcf45da400988e6 0xfc00480e700ca 0x1a405189828057) (w 0x7bc04080d10e16 0x2601380090056 0x6fc345402b8cbe 0x137c41081cb0a7e)) (q (w 0x234c33380b70a32 0xa2c3378675119e 0x27c440280c10ab6 0x10ac1ee89f900d6) (w 0x9c5b880f9005e 0x167c1688489076e 0x1aa445280f10916 0x2423280e70892))) (q (q (w 0x54078848906e6 0x11244be802b065a 0x2423288a500ca 0x11244be8bb501ce) (w 0xae073800908ca 0x229401580611415 0xa2a004c00908ca 0xae05e80bb006e)) (q (w 0x62a017c4c100a5 0x151c1bb403f806e 0x49c219858f03c2 0x2401780d305ee) (w 0x15e4239802700ca 0x14c23981d080a7 0xdc05d40538af2 0x28e0ee855080cf)))))) (q (q (q (q (q (w 0x11cc004852d0375 0x1fc01540b780a6 0x3d417c80ff1306 0x19400a81fb0b26) (w 0x275c3d88473004e 0x14c296845107ce 0xae05b8add0012 0x1a4068c0ff0b25)) (q (w 0x545f781ef0102 0x11cc03282610056 0x11441f389d70f62 0x2b7400480530a5a) (w 0x1674051402b816e 0x114456e83e70056 0x194013802f016e 0x9e00480530a5a))) (q (q (w 0x9c232859b0d39 0x1ffc004c0650012 0x1dac1fe87b6804f 0xbe2f0813e8057) (w 0x47a029c19d0af1 0x2c22032c1e9013a 0x48c0b3406985f2 0x2de29185088147)) (q (w 0x10e2c980430b1d 0xfaa073c0091511 0xf6a083c43303c2 0x11cc0138009152e) (w 0x9c3f78b1d004f 0x9c3fc87790d52 0x9c0048052804f 0xb7421e812880a7)))) (q (q (q (w 0xac1e88b0d01c2 0xec060800f0236 0x131c2ae87bd14f6 0xd6c07a80af096e) (w 0xb64248823101fe 0x16640ce8b09173a 0x9402985310b16 0xae004802708e6)) (q (w 0xe6c32189e709e1 0xac26284b9085a 0x8c403480fb0922 0x940298b090a62) (w 0x24013819d08e6 0x14c58480ff07de 0x9c2398009004a 0x12a44498b8a804f))) (q (q (w 0x9c23281068057 0x1a60048b6880a7 0x15e403480d300a5 0x14c2b58ac880a7) (w 0x163a029c1610012 0x14c58f406985ea 0x2be331854080a7 0x2ff2060c8a9042d)) (q (w 0x1aa45b480e707f6 0x2da2070c00900a6 0x2b42ad40e7830e 0x2d3a056c2450ef6) (w 0x2440568a89013e 0x2435480e711da 0x23b404880ad0ade 0x121400486a901ce))))) (q (q (q (q (w 0x3a4013859f0d52 0x382056c0530d52 0x39a056c0ad0296 0x2b408e86a90012) (w 0x1aa402940ad80a6 0x14e05687f90ef2 0x940ce85b30af1 0x2601380530012)) (q (w 0x161c08240279622 0x188c4b140538b0a 0x1d341b487170c1e 0x2444688404815b) (w 0x1a4c30088250d6e 0x1ee40e2877d0556 0x1d343b287930e2e 0x1df415580770f92))) (q (q (w 0x1d943dc82870e2e 0x278c3c9827d0e9a 0x9c41418ad3038a 0x1dc524802480ef) (w 0x55443688b280ef 0x8ac0b640e18482 0x12a073c18f0622 0xe84061c2cf0186)) (q (w 0xd54041837d06f6 0x3fc08680150ce6 0xa0401b8163012e 0x76407340978992) (w 0x2fc419d82cf0096 0xa840ba857881cf 0xc9c192804b074a 0xdec10681470422)))) (q (q (q (w 0x3fc5f880e70c62 0x27401b817d01f2 0x19cc041809f012e 0x2a4a073c281021a) (w 0x43452a80e70026 0x25e04b8037013e 0xf041bc86030911 0x40426880130ffe)) (q (w 0x1ffa073c0ff0186 0x2fc419d83790782 0x3fc06184d101ce 0x39e1fd844c8187) (w 0x1ffc560893b1706 0x19cc04180c306da 0xa0401b810d0202 0x1a04bc09709a2))) (q (q (w 0x2b843e340078012 0x25c0868a548187 0x3a64a287b6812f 0x6aa04bc09f012d) (w 0x53204bc097021a 0x4160c7818d03b2 0x1eda083c56d0fe9 0x10ec3ea87e1086e)) (q (w 0x47628189de8237 0x47e1cb86450f61 0x17c008835d07e1 0x12a008c3df0116) (w 0x276434d405f97f6 0x248c3fe408b8556 0x182a091c7930e9a 0x80c5fc8125856e))))))) (q (q (q (q (q (q (w 0x1ac31186050246 0x188c30281231572 0x106438b412780d6 0x15a43f187a70253) (w 0xb8409283028257 0x1d8c3a587910216 0x4ac3fe87e10e2a 0x15941418237024e)) (q (w 0x49e08083ea824b 0xe9c1a1831f137e 0x49609283dd07be 0x4ae35e83411019) (w 0x50651c8a950541 0x52e5bb87951661 0x5363ac82e10f09 0x2fd20b0c9910f75))) (q (q (w 0x1dba0b1c9e303ca 0x264c1fc41678aea 0x1ff43e487170efa 0x58c3f187930eca) (w 0x1540ce8ad282eb 0x1ba4475417d8ad2 0x6360228456830f 0xf7c1ee8023074e)) (q (w 0x7ac0078081030e 0x242b68708801f 0x281c13f85690e2e 0x17044d640238806) (w 0x242ca856d0f76 0x1b0c3f940238046 0x8c2b7856b0efa 0x10643d340238ad2)))) (q (q (q (w 0x1a840118a28830f 0x76280801c8047 0x63e37780090ded 0x12a0cdc19b0cf5) (w 0x125c1d38321168a 0x18a20d5c54d01de 0x14ac19f41ad8b4a 0x2b4c5988add0922)) (q (w 0x6ce28b82888363 0x6ee0d982090aad 0x6ec24984950d99 0x6ec04081b28377) (w 0x22642d087e08103 0x1a4409241b391ba 0x20413e86b11256 0x6c43ef4081897e))) (q (q (w 0x6cc040892b07ba 0x3a040c565097e 0x188c36683030552 0x8840f5860f1336) (w 0xb845988b770296 0x1c5408582430ffa 0x1cbc0aa87e10f22 0x5da007c7e90ec6)) (q (w 0x132c2fc87a50066 0xdfc10585650c22 0x554007874b0512 0x1d8c3c887fd0e5e) (w 0x6a2007c7e90e2a 0x2b4c598893908e2 0xce3f088990fbe 0x52e2b284cd0b5d))))) (q (q (q (q (w 0xcc0bbc2871102 0x16bc4e3860a8067 0x6c425f80808363 0x3e5868033001e) (w 0xc12019c14b0ac5 0x1a62040c60f0c46 0x100c384414b8b32 0x6ce44b849e8363)) (q (w 0x274407bc0f704dd 0x2b7442141bb806e 0xfe01f81f8837f 0x10c20e2c5991115) (w 0x105c3d340cb8196 0x26dc167805e8397 0x8b4109405f84ea 0x22422a83dc83a3))) (q (q (w 0x3ce079848883b3 0xd64093c12707e1 0x7960cc891c83c3 0x1d94398892f0ef9) (w 0x2b4a0fcc7eb0f26 0x25f459941fb804a 0x82e4a587988413 0x2922106c40b0f31)) (q (w 0x20ec1524211850e 0x8ae2cb8ad28453 0x1c5c3f184030f91 0x25fc3d8879a8463) (w 0xf741d383de8467 0x22ea107c6bd041e 0x237c35f424784d2 0x24dc1504261917a)))) (q (q (q (w 0x125c00a8bf100c2 0xcc40cc82190aae 0xe22030c1eb0452 0x99627884f7073e) (w 0x173a134ca670e61 0x14ea137c5b7065e 0x16ba06fc52101be 0xa262b285630996)) (q (w 0x16320f1c1e30631 0x5a411a429b8a66 0xb7608a848e853b 0x1f2a170c599110d) (w 0x2bf431742ef87fe 0xfc20f7c1e903de 0x103c3d543038202 0xc4e07a8a04860b))) (q (q (w 0x163441282d91079 0x21bc0b985190be6 0x7540aa82390276 0x26bc2bb87f08643) (w 0xc940048b30864b 0x7b60f681ee864f 0x16ba0f7c09f0a85 0xca62af85650506)) (q (w 0x263457e83e902c9 0x9cc4e888110206 0x12cc04d83f082cb 0x41c3e8409b81ca) (w 0xc52072cacf0012 0x87c09c410785d6 0x290209bc24d026e 0x27ca095c1eb0256)))))) (q (q (q (q (q (w 0x13ba09cc1550476 0x89a10fc97f044e 0x87a0c9c19312fe 0x21c5d7421f9406) (w 0x8ee08186b4844f 0x1c1218ccaf70631 0x165c45c432f920e 0x1c521a2c2f7067f)) (q (w 0xd263f087910216 0x1ff21adc47507d5 0x16400a435d8752 0x7d60fa801480b3) (w 0x52031c0630029 0x1fc00a407d80fa 0x296052801480ff 0x7d200ac0cf0029))) (q (q (w 0x541fb40cf83e6 0x1de004807683e7 0x22a0fac68d0a95 0x24287408b8472) (w 0x66e004819a86c3 0x55a160c0090581 0x244c5402d805a 0x11ac04f88c882af)) (q (w 0xdae03c832686d3 0xd5c3c0848307d5 0xe44e388bf098a 0x11ac4e840399186) (w 0x1dec0ab8b4886af 0xcfe17c833e82af 0xdb626288f9138d 0x12a139c27312ed)))) (q (q (q (w 0x11b42c541dd83ba 0xdce003854e86df 0xdf61a9833d143d 0x133438f83350249) (w 0xcd623a8a96824b 0x1cba1bfc4d107ad 0x1e443b187e90a1a 0x55c19f898b0703)) (q (w 0x271c2d585190012 0x12341a2859706fe 0x1f4426e8784867f 0x11b419f43458f9a) (w 0xc4c4798326867f 0x11b419f85970b1e 0xcfe29185348627 0xd1e1a384490049))) (q (q (w 0x2de41bfc1e117a5 0x2d242b48291166e 0xc4c4dd80e50602 0x24041bf8b248727) (w 0x26ec5a483930ffa 0xdfe18988b10602 0xd641f5846315a5 0xdfc26b809b17a2)) (q (w 0x74398409b8626 0x1f7c2ba87930e9a 0xc4c04d815702c6 0xdfc26b816501ca) (w 0x26e1898b48803b 0xc4c5698463068d 0x284400e84c702c7 0x266c03e401d86fe))))) (q (q (q (q (w 0x7411586ba82cb 0x2e9a04dc09b033a 0x210c406848108a6 0x7435d84610136) (w 0xc4c2248ad2803b 0xf7443482ec8137 0x58c0f0868d0136 0x29fc03185568137)) (q (w 0x263c259835900c7 0x157c04d801d0022 0x11c259806282c7 0x58c18f89f5115e) (w 0x283c2af809b003a 0xc4c56940638abe 0x18c0f0c5ff02c7 0x2fc44688ad280c7))) (q (q (w 0xc7c1a1804714fe 0xc4c1ec83dd03c2 0xf7a0f0c09b003a 0xfbc1f58a17141a) (w 0x784240845308aa 0x7600e809b00c6 0x16e2031c46d14d5 0x14ec2a0819f0386)) (q (w 0x70e069885c833f 0xe1c1ac82d50459 0x12442ab868d03da 0x10c45ac890883c3) (w 0x244c4fc820917ce 0x8ae0048b4883db 0x7b60f8899b03d9 0x2eca068c0d107dd)))) (q (q (q (w 0xaa44e6407d80fa 0xc7e0ce8b4885ab 0x2e3a1a1c38909e9 0x2a121a3c7fd03fa) (w 0x1cc409d85010d1e 0x16943c987f70ffa 0xd664658765138e 0x1d345be8a5302ad)) (q (w 0xd661ac83270922 0x1ff41ac8913133d 0xd1a1acc3270922 0xd6439887fd036e) (w 0x132c44487650fee 0x14045ae41b78abe 0x1e4c12687f70ffa 0x132c0db83478e62))) (q (q (w 0x9ac0f241b78abe 0xdfe0f5832f0332 0x126410782ed0431 0x5ac096438983d6) (w 0x266c1c4832f0332 0xc9c2b181fb03d6 0x904130812f040e 0x1d940aa87f70f26)) (q (w 0x1ff439887eb11b2 0x132c0db874d06b2 0x6dc3a688d50abe 0x12640a2812c836f) (w 0x12c176819702d6 0x197c03c8341067a 0x2b4c0128a0b03b2 0xc9c3a68b4903d6)))))))) (q (q (q (q (q (q (w 0x6dc2d285a1068e 0x280c217412d86b2 0x2b4c0ce84490cbe 0x4b63fe812d133e) (w 0x51601281e1064d 0x1e9c09681290fc5 0x4a40f78ad08253 0x1f8c3d384290ffa)) (q (w 0x2f2456e4129825a 0x4b4118416b8336 0x267c4aa817c833b 0x1d920dbc19d0ffa) (w 0x1fac398815506d6 0xfc411981f483b3 0x12bc255834b0a32 0xb044cf41e1934a))) (q (q (w 0x78432788cf066e 0x1fac5698145134a 0x1ff419382790aca 0x76409481b7148a) (w 0x4b41338288828b 0x29020dbc1450252 0x940df808711ea 0x6760ce8ad304fe)) (q (w 0x1820ecc27f0511 0x6741448327041e 0x7ec0968129028a 0x67411e87fc833b) (w 0x6dc3b2824103b2 0x1fac094812d0e62 0x196a0cec1450f26 0x5d20dbc34b0606)))) (q (q (q (w 0x217c25781b703b2 0x1d940fc81550c22 0x5140ce81e903d6 0x4a409687310fd6) (w 0x4a42d18230828b 0x1ff20bac145025a 0x5d42d180390046 0x2f32011c129028a)) (q (w 0xdb4317855706aa 0x124409484c5025a 0xc2c186894d064e 0x15bc0ab8977138e) (w 0x291419381290ffa 0x16bc4e340398252 0xe601c8129025a 0xd542488bd116fd))) (q (q (w 0x4a4262803913aa 0x5f43fe4039864e 0x228422781ec825b 0x1f5c2b78157166e) (w 0xc9c3fb80390ada 0x4a4011812d148a 0xd1c3a641458ffa 0xdea0bac1450046)) (q (w 0x4e44d480310696 0x181c19685f910be 0x4ec3b28a8511d2 0x4e615b87eb0e62) (w 0x27c40cec2f30281 0x28ea0dbc1f107be 0x93409d81b7065a 0x1d343c987fd056e))))) (q (q (q (q (w 0x4e45bf84cb1376 0x1e4c0ba84cb0ffa 0x1d3401c812d028a 0x8e09487310046) (w 0x1f5201cc31f15a5 0x15a400741298ad2 0x4e603f83de801f 0x51622480d316c5)) (q (w 0x3ac06583871765 0x17bc3fe40cb81de 0x8421a83e282eb 0x19bc014867d00d6) (w 0x20343a68bb90ab6 0x2ee442841b78f26 0x8dc095861483b3 0x764346884310a2))) (q (q (w 0x6dc1968341067a 0x106c20687170f72 0x5d43fe87fb0fc6 0x3da0bacbad0f4e) (w 0x9544e88731006e 0x1c5c3f2874d16f6 0x106c4f687a70f72 0x1f8c2ad8417081a)) (q (w 0x38c59640f78ff6 0x22f41be812f00fe 0x220c05f87eb000e 0x15b43eb88cf0ff6) (w 0x2fe01b856f0efa 0x1c09780e30209 0x38e3fd84a7117a 0x38c3f581011039)))) (q (q (q (w 0x244112814f1662 0x2843b28b6f017e 0x106c38b80370502 0x15b43eb88cf0ff6) (w 0xde3fe856f0efa 0x28615f84410b01 0x1d344f6803704d1 0x1ff428087fb0fc6)) (q (w 0x209433a885f0cde 0x1fdc0ba80f70cda 0x106c3f28716806f 0x5d401b87fb0fc6) (w 0x27fc3fd87e30396 0x1a01bc7fb0fc6 0x34c42a40bf8986 0x16bc4508b4881c7))) (q (q (w 0x9c422784490ac2 0x3de0048023064e 0x1de00480770045 0x266c17640f781ee) (w 0xcc4508054820b 0x9422487fd089e 0x9c419380f7098e 0x8c19180090046)) (q (w 0x1c4c01140258012 0x2f3460740f78012 0x14443ca8197105e 0x1b1c3be82d91662) (w 0x1d341d980930216 0x8dc143827d0e2e 0x1d94005879301ee 0x1f243f18add0ffa)))))) (q (q (q (q (q (w 0x942248023024a 0x29341ef40938012 0x12645954125867a 0x2f342ab8a3917ce) (w 0xecc056877d05b2 0x1f8c38b876507ca 0x1e4c3fe874d056e 0xa1c13e81250016)) (q (w 0x9456e844901ee 0x114404980090046 0x28e407c83ee804b 0x2f3449c8add075a) (w 0x49401287c91692 0x24c07b828704fa 0x9600484510046 0x960128009063d))) (q (q (w 0x8c049c4c70651 0x2401280770892 0x27d413e8010815b 0xca442381270066) (w 0x8c2d784030f92 0x61a008c7170fc6 0xa0c38b87e31296 0x113c22480ad0022)) (q (w 0x24011802500ee 0x1ec427981388023 0x1e543d388850a32 0x199402a81970c9a) (w 0x11243f18add064e 0x1dc00887fd0a02 0x2401287f70046 0x4e43ca8b488067)))) (q (q (q (w 0xcb43288add023e 0x14040198911093e 0x1fdc10887eb0ffa 0x9419380770022) (w 0x1162008c0090046 0x9b2012c049008a 0xe1c5e640338202 0x2422022c4310386)) (q (w 0x234c5e886211266 0xadc2188123070e 0x1e543a689f10412 0x443fe87e30e3e) (w 0x1e4c12180a900d6 0xf743b280230016 0x1c5a02ac01103da 0x8c005805502ee))) (q (q (w 0x12c0ed882080ab 0x21403f82d107ce 0x3da03bc00b078e 0x22c3b2408584fa) (w 0x1d32045c0230646 0x1c5c085808b010a 0x17941c2838700ee 0xf7403580550efa)) (q (w 0x2c3c987e30022 0xe45988ad30046 0xcdc28c834c8017 0x2b4c00883d90326) (w 0x13443fe87a70a02 0x1fdc3f180230652 0x24c01c800b064e 0x66a005c0230016))))) (q (q (q (q (w 0xc5c00540118d92 0x2c2c8802280ab 0x2c02a816280ef 0x230c3a640558072) (w 0x48a042c02300aa 0x197c035832d0366 0x8e40fe8ad31416 0x1e4c0428aed0eca)) (q (w 0x1fdc280800b035a 0x8c02a87fd00ee 0x5144cf400b825a 0xe1c0b5402395a6) (w 0x5aa02acbcd03ee 0x2b8c07140778d92 0x15602a8077070a 0x13b41c28ae30549))) (q (q (w 0x125c24c8be70aaa 0x2b74571836080ef 0x2f9c03b801115b2 0x4602a84970932) (w 0x11202ac2750bbd 0xf9c22880cd058e 0x2c0088023006e 0x465698b2d133e)) (q (w 0x1ee400588ef0ff5 0xba40d440118022 0x2cb40088ad308ce 0x7a45d24011933e) (w 0x11619e83de8047 0xc4c03bc5690015 0x29f40a38af4810b 0x15b437a408b810e)))) (q (q (q (w 0x18e2cd80628127 0x36049800d031d 0x24e298847501a1 0x15b451481b10f75) (w 0x1f1c20187e0815b 0x1c52056c0ad019b 0x2405687090ada 0x24e10883130126)) (q (w 0x2b62b684a90f99 0x3460ab898b109d 0x6ba07bc5690dbd 0x1772085c26b0332) (w 0x15b436c411f88d6 0x1b7c07b86e10012 0xf142358b1481ef 0x9601281e28247))) (q (q (w 0x11634680870089 0x49e1e0844b0911 0x24ea096c0451685 0x200456984e501ce) (w 0x6fc166812c81cf 0x41a073cad301ce 0x4542cf80d10586 0x1f94400800904ee)) (w 0xe781ce 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,136355080093915),(4,2089179),(5,17047691390),(6,17),(7,76775977032989541812863103),(8,139650929770621),(10,106665178579099),(11,25692219556204164505796614),(12,213310087823369),(13,14647093112288856678418),(14,9187559536327413899464),(15,275402814367539348174450523784103093035795857425956870),(16,14020088505352482988085),(17,869298094457921684),(18,42540164190657575977419437412088873120),(19,1004423127654973561),(20,4612230989720186167316),(21,4464607518426269229111),(22,487303126865505672410533518175931639922692),(23,14499375053308271304738),(25,77078208514931840039444648),(26,12396644407632502292552),(27,1144050660901912702),(28,17047691476),(29,13423149193),(30,12080996517),(31,41210773886070370195046334872392351908),(32,886461786363329514319882158127),(33,77078171643962242459238590),(34,959377233696678041),(37,13691617436),(39,1751943139087745030),(40,23891517517),(41,9482775003194067206294),(42,869297544567791780),(43,279803768318201326599630012420),(44,13020446739),(46,1878015339741216787),(47,7859231815839272812713),(48,8670938091930017767592),(49,140203907621051),(50,104465887043737),(51,7416352313939464470676),(52,1153061707239088311),(54,11363464596172608577555),(59,17047691389),(60,9187537021075908370600),(61,106115154460825),(62,58639580774394002280751254),(63,959373384130699413),(64,11474167581911739138080),(66,16711950461),(69,8301994199407677218969),(70,116558635663509),(71,954862087989067925),(73,1148554809949610153),(75,905329640121639065),(76,873798943896707223),(77,9187491976835310878901),(80,14020088505352818434077),(81,100067035119783),(82,968380584794800279),(85,11363464596172608692259),(86,13208904704545491107910),(87,1873559574641508400),(91,1612350795918270511),(92,1148548761762881719),(95,1117025214377189545),(96,841854843980283945456098779204),(97,14631485526),(101,581898014126423619816765210774),(102,123159664623641),(103,13020618931),(104,1786042),(106,11946778787),(107,435602805551593220286313619827402499088425),(108,96717496956335008839499805),(109,71032730672951778725888163),(111,13578415989046484197455),(112,33249260361445702042460196),(113,986394433884217522),(114,1966192),(115,7896111793187809599609),(116,14631469140),(121,1013431976714698903),(123,7),(130,8670929080881868193941),(132,968380035307593881),(133,71939757254704160971186332),(136,1612415118758232134),(137,233659576467559),(140,195720317820963),(141,123159933780061),(142,14315182367881767813124),(143,1153045214430683289),(145,8892344071655152689305),(146,7859218306139835039896),(147,8302034752696856682656),(148,14630772826),(149,7859218301742057169049),(150,7859218305040860487833),(155,292763115857453094),(156,959374485789884569),(159,10773132750418941878306),(160,58035449946522308326932629),(162,123709756711099),(164,94569275629730),(165,140204444410049),(166,8043645207329901330495),(168,195721459048525),(169,544968543952085028),(171,1523770),(174,10846928735012546469922),(175,10847144907794660253730),(176,8043744286523381202967),(178,8670784964043451080853),(179,119859250716762),(184,1153061707239137463),(186,9372063014108469395582),(188,1053964373293809851),(190,139654688571517),(192,8597038522895112151190),(193,11437526295343385714710),(198,1008927827197264045),(200,131954281783473),(202,117657945735289),(206,58035339248043467560140949),(207,500914421643760210727410191128293347033092),(208,69519950053424308047872058),(209,1657386792661942317),(213,1058467421688979645),(221,968384433085554841),(224,1914091971288031279),(225,990912327162749106),(226,1148554809747972279),(227,14631395525),(228,911217564834510601242796285999),(230,27985281092),(232,500187624931366537391318147236),(235,11215908654132681343016),(238,1085479673335783580),(239,131957301944492),(242,1058449279075770522),(243,1116998272919437369),(249,1053948978184806562),(260,8670969634721742938274),(261,9187460434592535363656),(262,981894676439842901),(264,136904701190297),(271,72544330885527007770771653),(275,959367338091905177),(276,103366643826858),(277,1794234),(278,909835989534924979),(285,1058468520529256602),(291,869297544702009494),(297,2535581006037317224051904484605958),(300,96717644530288697490612249),(305,846777347407683748),(306,8781708649257623896234),(311,7971157823259966379557825250639876),(313,1121523314298642585),(327,112712828297396),(329,1071985916682657955),(332,855784546461073563),(333,9445881515601370595518),(334,69520245214845786794508438),(342,123709890928812),(345,96725429056287803458363437),(348,1711436584052072493),(359,112163139592373),(361,14228742341),(362,96721038947390284756230169),(366,9445746396615688069273),(368,1148554810150625467),(369,864795044384907420),(374,959373385405841557),(375,1008926169338929225),(376,1121513417351569544),(384,136904768299161),(386,981901273509609497),(388,9482495752530923241638),(393,17114800353),(396,633897842784581568847011946656),(400,633902373304543200516036272169),(402,1917146),(403,234),(407,1058470169394167970),(408,11476992165),(409,195721458982985),(410,17114521753),(412,11953868503918762827842),(415,14462756321575989018630),(417,71335294344911141041881258),(418,4868347823188013390850727073996841),(420,1008911879848820769),(427,123709488029849),(429,17114521798),(430,1144019870683201599),(431,594280739175997867031117398069),(435,8781708649257825427661),(436,1040455223410761881),(439,140754603065569),(441,633900262407333437754310353104),(442,77682044212921552598540424),(447,71939757254701411655188634),(448,69520318997312981493989435),(452,581900432863578635952985645220),(453,16108069021),(470,67405768890801585246396594),(474,129661352860747545828737094),(477,1657386792662081613),(490,140754602934335),(496,13245154092179591176217),(499,132507057873052),(502,1013430327111630998),(529,999917328266616994),(531,206716306726937),(540,981901275388715101),(550,17047404630),(564,140202833797270),(575,106389051217826614904102937),(582,140204444467393),(594,69787005359714122083686600101830115332),(620,123159665344636),(622,34156213174254879254175785),(628,72241988714110318246510746),(642,195720653479981),(643,13577366650333440778285),(645,15975263202939601338387),(650,8670771448846790983843),(659,1058458075168858268),(660,311994441502579288906634756102),(674,671102868958674997),(678,15906611389),(681,752167665607172152),(697,1785983),(721,1121523314298626201),(723,6004246906155056041549439420465193),(730,1603350194404630601),(731,14499438098204019703812),(732,1541621601013594069809542570573828),(733,140754603065559),(734,1842015131635154950),(735,66527701696548),(737,4464621033075992174633),(738,3547457),(739,20871847992),(741,3252489),(742,14315015698961427202052),(743,14499483139698522718212),(744,14610163604140780027908),(745,1950072933779144723),(746,3186983),(747,1058467972921188539),(749,1783468336479338502),(752,3219749),(753,3219805),(754,14765744330),(755,3514649),(757,1541591888941272553707278082113540),(758,123155503874121),(760,3252519),(763,3449129),(764,3481897),(765,3547433),(770,3449141),(772,3547445),(774,12396711969873451384904),(777,3547447),(781,17114521750),(782,1153061707239137467),(789,3219781),(796,3416405),(798,1947341606001797778061369811271684),(799,3514721),(803,28254445676),(804,3481957),(806,136902687924377),(808,3449191),(812,8670965130571285889173),(813,999917328266600627),(819,3481969),(821,8707921672961913282730),(824,3449209),(828,93698835407627660078546982),(830,3416445),(831,123709890977964),(836,206716306726965),(838,13020602547),(849,11363464596172608610329),(850,7859159754946901352601),(853,13577312605488510672943),(858,1058450378587398298),(860,792319408243907378657047683097),(861,140754199945369),(862,112162871140533),(863,89464679908407982143356964),(864,544996034964029478),(866,918837140670292132),(868,1062978718233223331),(926,11437274093764252966934),(960,8855482113652927545480),(967,123159665344712),(970,15772115107),(986,1058470720022175893),(1007,17047175292),(1010,959377234502000793),(1029,7859141737249454194841),(1030,117111143178393),(1034,83571206004823),(1035,1765453937969856518),(1036,255041944849009797556290584580),(1037,255039224581488759048977383428),(1041,120960574922947),(1042,3383607),(1043,13577312604388260913200),(1046,1612349146651091017),(1048,1612350796187099174),(1050,15033172059),(1054,11437445230550160171049),(1055,14295793685),(1057,120960574726297),(1058,140203706212542),(1059,140754200109225),(1068,140203706212539),(1069,120960977461402),(1071,3481959),(1074,544968544019193876),(1077,2941225),(1082,1071985917487964323),(1086,3383655),(1088,140754199847065),(1090,13577312605488510935113),(1098,13577312605488510672937),(1103,1612349146650828835),(1107,1058467972921188506),(1109,1148524020402397338),(1113,1612349146650828841),(1118,195721459277860),(1121,136902688022697),(1122,195720317935657),(1127,3416421),(1129,3416373),(1136,1148521271623344282),(1149,7859141737248246145160),(1151,1711436585461579836),(1157,1657393389933281360),(1159,140204444229816),(1160,3449189),(1162,13577312604387119996969),(1167,140754200436905),(1169,11363757335096391540756),(1178,111225787599529900138831945),(1190,1058450378654703779),(1201,96717644530288698296016921),(1202,131954281685163),(1205,963880279742406727),(1208,96717644530287597978984473),(1210,1387144423317872681),(1211,136904701452472),(1212,6789217068525479542932),(1213,123159664853116),(1215,8855509141298811019459),(1218,999919528095088794),(1220,119859250700378),(1221,14631256189),(1223,14295793821),(1229,15772180658),(1233,15168086179),(1238,128657491206234),(1239,15705260157),(1245,136904768413849),(1250,98967321804837),(1254,96718234970215894344867865),(1262,8338770589565932830883),(1276,15772082339),(1292,1035946125218586774),(1293,206716306726953),(1294,206724830036024),(1296,1396146674501804054),(1300,15033409632),(1301,1148521271623344298),(1302,963211045192990294948427464710),(1304,231454445838377),(1306,94569275646117),(1308,855786745484386458),(1317,17114603713),(1319,1148550411902787771),(1320,11437553318590484504614),(1326,1153061708111863998),(1329,122608164495530),(1331,66527701671977),(1336,17181958382),(1342,7859128224800700661913),(1344,1148520721666203814),(1345,11363487116369903132708),(1355,14899929241),(1366,819754096550420537),(1373,106663500783767),(1375,118210520432791),(1378,88255385108873683681992741),(1385,2080986),(1389,103915929772194),(1390,121510733455532),(1393,112163139592379),(1394,96718234970215894479085593),(1395,140204444623049),(1399,136901614297225),(1400,140202162569366),(1402,123709353722004),(1409,140203236450505),(1410,6936804533563641110676),(1412,1148547113099706558),(1417,24093073464),(1420,102816283967639),(1432,2081002),(1434,123159664623689),(1441,7859182273494592667801),(1444,2080954),(1452,14765744319),(1460,117661972267129),(1461,123159530406009),(1473,17047683192),(1474,76773430940915565561577492),(1477,206716306726967),(1483,136353804877948),(1487,123159664623737),(1496,6936800029964349243545),(1497,7158138430403755819156),(1500,9371810779537410564153),(1508,8707921672961711890605),(1510,13020651699),(1512,15168192699),(1519,120410080796826),(1538,1013430877136019658),(1542,423352640342439435601632133959858642149417),(1550,8117553791814291906722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1846902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8ac16181eb01c5 0x1a340718b48820f 0x38e00480e706a6 0xc4404181dd0b51) (w 0x43408180bd062a 0x156454b827707d2 0x39a041c0e7066a 0x20c07383f1013e)) (q (w 0x52409089a28107 0x27e0418049012e 0xcec1bc839903a1 0x4863468212821b) (w 0x39c1f880b3021a 0x9dc04f821b0106 0x20c1a981208107 0x20e0738277013e))) (q (q (w 0x41c04182c301a1 0x9dc012811e8107 0x9608a87e5012e 0xb0c012859f15a5) (w 0x39c041812301a2 0xdd41698c04804b 0x84c059831906f6 0xb3c07183ed042a)) (q (w 0x118c00381270cb6 0x1f9404b8559004a 0x39c0418123022a 0x39c041836904ee) (w 0x20e07e82a6804b 0x206a04bc56912f5 0x342e6409f801a 0x38e00685ce8167)))) (q (q (q (w 0x16f2073c00d0ba1 0x13a083c0f7001a 0x176a027c00d01ee 0x205a086c0f7001a) (w 0x16da08fc0f7001a 0x3dc02b412181ee 0x48e006863c80af 0x49e07b800d04a5)) (q (w 0x28b20a3c00d1031 0x7a0a4c00d01ee 0x5a00fc00d01ee 0x129200bc00d01ee) (w 0x342dc416381ee 0xb6006802c82d7 0x14a20bbc00d0bd5 0x9ba0c3c00d01ee))) (q (q (w 0x4720c7c00d01ee 0x3419f411d801a 0x340cf40f781ee 0x64e56284a2801b) (w 0x12a20cdc8251079 0x14520cfc89f028e 0x53c04f80590332 0x6a629186aa813f)) (q (w 0xe1435a80cb0095 0x32e06982a11472 0x34c15380d503e5 0x3565e681790206) (w 0x4041d680cb0bc9 0x32e06a8bcd0206 0x1e545d9807f001d 0x51417980ff0016))))) (q (q (q (q (w 0x2f3451c82e901aa 0x34c06589850012 0xfbc04b8174801f 0x139c03f80070aa2) (w 0x1e542ab8bb30922 0x6d42a680ff0866 0x16b406a81970452 0x28e41748009001e)) (q (w 0x10b40a28bcd130a 0x1faa003c0d30196 0xa2a007c7fb0d82 0x1fe05e80bb02fe) (w 0x65c5e481bd14c5 0x125c2f28add012f 0x2cc400385d7070e 0x50c02a40078012))) (q (q (w 0x2ee17683dc80ab 0x2f617a829911c1 0x632065c27b1609 0x17c40ae40498092) (w 0x8b45e640d5821a 0x2b940cd861e8287 0x4a400541458486 0x1f2c0bac31302bb)) (q (w 0x8320bfc40f02f3 0x1f2c0bf87090c9a 0x165403b417f82ea 0xbbc3cc40778fa2) (w 0x24c4d6418d9186 0x1eea049c2fb0b5e 0x86a0bac175031a 0x6141d3845701de)))) (q (q (q (w 0xbc440680871086 0x15943e584190e12 0x230c3cc81750136 0x26e0bf87ab04fa) (w 0x5d61ec898f08ad 0x13bc24c84970271 0x5d402481df073a 0x1f3c28c870907b2)) (q (w 0x140449a88850832 0x15a400583130f96 0x37c08f40498fa2 0x248c0368075031e) (w 0x82c32682370e12 0x4d419680490f32 0x141445e849f0352 0x244430286510cce))) (q (q (w 0xadc01086810d06 0x15a400585990f0a 0x1cfc0bf87ab0d66 0x1263e885010136) (w 0x11dc02480930f99 0xa0c20c820a8127 0x84438480930f0a 0x1f2a024c0490f9a)) (q (w 0x1263ea8049010a 0x126024859502b9 0x1242af4085923e 0x211c20c87988127) (w 0x12444087090273 0x1d640a683e082bb 0x147c1418271105a 0x7400585630f76)))))) (q (q (q (q (q (w 0x1f340ae87cb0626 0x2143e88093098e 0x211c44087990e12 0x1eac04d873f0092) (w 0x93c491401d82fe 0x192c2cc86090f0a 0x14042b4849f0016 0x1f54196806b00ee)) (q (w 0x7421a83d907ba 0x82c20c81788093 0x4e4024873f04fa 0xffc3dd404982f2) (w 0x2162e5810c80ef 0x286410f897f0f69 0xc9c03b83d907ba 0x84432684350a32))) (q (q (w 0x133400e82870416 0x1de02487090602 0x2214332864707b1 0x10d43ea850100ee) (w 0x1f44143820b003a 0x1243848301099a 0x5f43ea404982f2 0x12400e811b0626)) (q (w 0x16542968a70803b 0x1872024c32715a6 0x1de2cc88ab01fa 0xbb41bf80fb1299) (w 0x84c10c83890112 0x266c15484a1025e 0x1264085408983d6 0x84c02381650127)))) (q (q (q (w 0x7ac13f86c5042e 0x28c4250873f025e 0x140400e87271222 0x34419380490fa2) (w 0x168c0b187cc808f 0x1acc34080210e7e 0xc4c3e5801d0e4e 0x1243e8850115a6)) (q (w 0x46c023809b8f0a 0x1d62023cad30626 0x1cfc1a282f700ca 0x11c51885190a62) (w 0x46c20587990136 0x2b4c18987cb0f56 0x7439383270a02 0x11e06880490fa2))) (q (q (w 0x4bc0f5827f1015 0x244451884a10e7e 0x1f44280801d0e4e 0x11e02380d10092) (w 0x25dc3ac80790e7d 0xc1c11b8241049a 0x26c23e857f064e 0x1f2c0ea88270f32)) (q (w 0xc4c0238665122a 0x1243e8850115a6 0x188c00e87270f0a 0x11ec2c04047808e) (w 0x19f406883270112 0x2444518873f0c42 0x245444a85190c46 0x1f2c28086250cce))))) (q (q (q (q (w 0x1c9c3c28ad30626 0xc1402487d1003a 0x1c2456983130f96 0x4140464065808e) (w 0xa7c4a683310432 0xaa416c81eb0542 0x1ae44b882590e7e 0x344023870900ca)) (q (w 0x74393878503aa 0x12418987d10f96 0x1d62023cad3064e 0x14c43e68033024e) (w 0x74393829105c2 0x11c24680490fa2 0x76068832715a6 0x7439f807701a1))) (q (q (w 0x763ea8ad3008e 0x2b4a019c40d0f55 0x24226404786de 0x100451440498186) (w 0x2b12024cb9f0092 0x2f42032c4ab0a0e 0x2cd203bc4910bae 0x1e619a87a50626)) (q (w 0x1e9403c83130bd9 0x242bd801c80f3 0x664080829c8113 0x7c4034829b0106) (w 0x1344044877b05ea 0x1a603c84c50996 0x13c0bd89cd0031 0x181c46985f90c42)))) (q (q (q (w 0x27140ea82ab12ea 0x1e44397874b049a 0x2a044fc81688033 0x1a42ae84d101a2) (w 0xc9c03c84c50012 0x243c142881480d3 0xc4c3f0814b0f8e 0x9fc190874a8107)) (q (w 0x1fa43fa831312f6 0x20c3c884cb098a 0x134439780690ec6 0x16ea044c55d00f2) (w 0x1fa44e280e10a32 0x1fd43c881d50ec6 0x11d41ea408d8e5e 0x23435d8715028a))) (q (q (w 0xc4c3f0855d0112 0x132c3fa84c50fd2 0x1a43b180830f22 0x22603c84d10e5e) (w 0x27142e282d500c1 0xe0407086570ef6 0x7543b187e91166 0x18638a872f0f22)) (q (w 0x55c33c82db0101 0x146442c87910ec6 0xc4c3f0834900c2 0x75426287e902aa) (w 0x1e4412084cb0fea 0x1cbc03487630106 0xb2040c07909a2 0x140c15a831d00b6))))))) (q (q (q (q (q (q (w 0x2a0c10284af044a 0x234c43e8825118a 0x17d42f981a1119e 0x1afc14881370a42) (w 0x1d2c4e2835f01c2 0x7543f481550d96 0x1d8c3c882410fea 0x303433c408d8e5e)) (q (w 0x1e44120815502ae 0x18e4060409b8ec6 0x384327849d025e 0x1edc28c88b309ba) (w 0x7ac09588590236 0x24040808d0136 0x13143f483130fc2 0x1e440ea80690ec6))) (q (q (w 0x1cbc26587f50106 0x206044807909a2 0x172416f83b9009d 0x19942d380d70a7e) (w 0x195c32885fb0b8a 0x1f8428c80c19166 0x1a43b184c50fd2 0x1fd4041879103aa)) (q (w 0x1e4268872f0996 0x30e04087c70626 0x169a060c1d50181 0x21c26c4085810a) (w 0x35c16c829312f2 0x30c04d81eb0112 0x20c3c88081011a 0x134439780690ec6)))) (q (q (q (w 0x132c3fa83130fc2 0x22603c84c50fd2 0x22431185f70109 0x23406085210a46) (w 0x75426287e90fc2 0x20c3c884cb0fea 0x134439780690ec6 0x2043e3831300f2)) (q (w 0xc9c189808112f6 0x2c0c189897a80d3 0x28c132408180f2 0x14c425c84b706aa) (w 0x193419380090922 0x1e4040806904e6 0x5cc43584ac8103 0xfa40678235029e))) (q (q (w 0x1e04211834b06a6 0x8dc18989f905f2 0x27140ea856515de 0x159413882670e5e) (w 0x1fa43fa832700f2 0x1a404081c50f22 0x1f1c4dd88148107 0xc4c3f08083010b)) (q (w 0xc4c066408380d2 0x2cc17e86a28113 0x1cf40a483bb0a7e 0x234c30986650a0a) (w 0x193c32b8651119e 0x11e41f5834b0222 0x26e365845d08be 0xc430381130f01))))) (q (q (q (q (w 0xad403a80b10406 0xed4210847e8063 0x2884059814900ae 0x233c31f86130a0a) (w 0x44432786550cae 0x179c1dd80310d96 0x44432a86510cca 0x1f8404d835b0696)) (q (w 0xc63b187e90fea 0x1d2c01880910c35 0x8dc13e87910692 0x2242b2814b00c2) (w 0x1f84004801d0152 0xc9c03480790626 0xc604180810fea 0x15942cc827f0119))) (q (q (w 0x1c54030c64d0abe 0x1a403c80830062 0x18403c40318102 0x342030c08100d2) (w 0x24189897b10b2 0x18603080310a32 0xc4c3f08069010a 0x1dec23a80b880eb)) (q (w 0x159413882670032 0x148c03081c500ea 0x1fd401885190a42 0x1e41b183130fc2) (w 0x2b9c04087e900d2 0x1c3ef401980f2 0xe400c8ad30032 0x5415040198032)))) (q (q (q (w 0x39c02d801a8063 0x2094159818312c6 0x80c33b85c50cda 0x6e122866f11a6) (w 0x11a01cc2bb01b1 0x2b4c4d7859b0a5a 0x14ec1d780ac808f 0x16e25380f7023e)) (q (w 0x13c31985b50069 0x141c0e985210a82 0x1acc21c805b01c6 0x233c3d584450886) (w 0x19d433381a910be 0x743e9855b0cde 0x2439840618a02 0x40407940698e4e))) (q (q (w 0x1e60fb80da80eb 0x1eac040c3fb0f75 0x1c240f8808b06ae 0x94412e87590e7e) (w 0x743e9855b1716 0x1c9c13d82128107 0x2452042c2a9025e 0x18d404288950c1a)) (q (w 0x694280815101c6 0x1dbc0f582bb081a 0x19bc46786b30ade 0x1e145c586750cce) (w 0x1c242088799004a 0x21600e87d3082a 0x2143ac81e91761 0x743e984150e12)))))) (q (q (q (q (q (w 0x1c22042c2a9025e 0x1054044c799004a 0x23600e87d30822 0x38a04dca4b15a5) (w 0x14fc29e81a70722 0x106c0dd87088147 0x1f2c00e87d30092 0x743e984170f32)) (q (w 0xebc08f40a98f96 0x28e051853f0952 0x299c0eb804f0bf9 0x2b402b8540815b) (w 0x199c42f81c101be 0x1acc0ff855b0cea 0x1f4c3e582bd057e 0x4243ac40ad803a))) (q (q (w 0x12420d823f0e12 0xac43b780ad0b7e 0x1e143e5801d0fa6 0x1eac0968708815b) (w 0x105c206841b0f32 0x2b439f801d0fa6 0x2b63e582a90f0a 0x106c3d5880d0e11)) (q (w 0x1f2c00e87d3010a 0x2b415b873f065a 0x1eac3528708810b 0x16fc206841b046e) (w 0xadc3b7873f010a 0x743e980ad055e 0x61a042c7cb0552 0x199c12285010392)))) (q (q (q (w 0x2e2c33688250cea 0x2c608c8220815b 0x1f4c2b585690159 0x24541d880ad803a) (w 0x19d43338501112a 0x2ce00e87d31716 0x2974060c46d0b61 0x88416c80c38b26)) (q (w 0x4fc2f485d502be 0x16c452e40cd83fa 0x48c00d847705b2 0x8400b80dd00a2) (w 0x33439f82b70052 0xbec29b84a1093e 0x19bc33e88cf048a 0x2cc3e6866d104a))) (q (q (w 0x14743e7804d0a32 0x74c35985250fae 0x140405683b10a82 0x1f4c5c586750cce) (w 0x7ac197401b803a 0x45c25081350e7e 0x14743e784910036 0x15bc3b78501015a)) (q (w 0x1f4c5c5866f119e 0x30a00dc7cd003a 0x1f5c2b587cf0a62 0x4640588a5105b2) (w 0x19bc467824505f6 0x1f4c5c5866d104a 0x14c4066404d803a 0xbec25089af15a6))))) (q (q (q (q (w 0x209433788cf048a 0x73c28380b30cda 0x199c00d853d009a 0x14043e68b8b0cea) (w 0x13629b801d0fa6 0x5c06e80570245 0xe3c39f80290042 0x73c250849f009a)) (q (w 0x6c283853d1216 0x233c35982450a02 0x19d4333866f0cfa 0x5e00e87d31716) (w 0x141401480dd003d 0x209433788cf048a 0x140442f80df0cda 0x6e5c586750cce))) (q (q (w 0xc1c01c847d088d 0x1940308539079a 0x16c2f085e30036 0x217c33382450afe) (w 0x19d40e086770b8a 0x5c24f838f0942 0x1f4c5c5866f119e 0x47a00fc501003a)) (q (w 0x23fc15c82bb01c6 0x19f4359838f003e 0x217c06f849f0382 0x233c00b86750cce) (w 0x1f4c2808b8b0cde 0xaec0bb401f803a 0xa628088ff0042 0xa402d801b005d)))) (q (q (q (w 0x70442f86670cfa 0x19bc46784a10cea 0x17a200dc5011716 0x144010813f009e) (w 0x24542a081d30036 0x70433e86b3003e 0x19d4333885f01be 0x19bc46780170942)) (q (w 0x743e985011716 0x2c413187588037 0x19bc33688cf104a 0x1f4c17f82fd0ab6) (w 0x4bc1548501003a 0x21200fc1310e4e 0x2444338849f0106 0x1c9c00f85410cca))) (q (q (w 0xabc3b785010262 0x233c17f80ae803f 0x1f4c00f84a10b7e 0x29f200fc501003a) (w 0x1eac3848727008a 0x109c50d812f0f32 0x19c4250833302a2 0x7c47f86811222)) (q (w 0x7e280801d0fa6 0x140412881350b7d 0x109c42187088043 0x110c32487ab0cea) (w 0x1cfc00f843500a2 0x7e00e87d30042 0x1c9c3b780830151 0x2e2c50d856f0eb2)))))))) (q (q (q (q (q (q (q (w 0xa600e87d30cea 0x1d643d581e914f9 0x109c5c583cf0e12 0x1632017c01d0fa6) (w 0xe605c82f50182 0x29f43e5846902c1 0x24401680610882 0xe43ac8245044a)) (q (w 0x20942b7876f03d6 0x14dc359802f0cda 0x127c2b487d705f6 0x4097885f01be) (w 0x464010873f000a 0x7c32484a10266 0x14ec28c89150e4e 0x743e980290cce))) (q (q (w 0xe3c2a040018a02 0x7e15d82fd01c6 0x41e683650671 0x7c47f806100a2) (w 0x4cc11080f70c56 0x227c257867d104a 0x19bc336849f0942 0x199c42f800502b2)) (q (w 0x5c00d855b0c92 0x91435985010052 0x51a000c01d0fa6 0x26c3c24005812a) (w 0x6e20b8798802f 0x1c244c581f100f5 0x8fc12b87850eb2 0x743e9873f04a2)))) (q (q (q (w 0x106c0958708803f 0x8dc00e87d31316 0x1f4c00d87cb003e 0x1f2c01987cb003a) (w 0x20200dc01d0fa6 0x743e9801b06ae 0x91404687848043 0x743e980210eb2)) (q (w 0x97400b4021803e 0x743e980210e12 0x7a404540178036 0x97439387590e12) (w 0x743e9825b048a 0xb641180ba8043 0x114c01680551315 0x1eac010878500be))) (q (q (w 0x7c0f4801b002e 0x2bd416680ca805b 0x1d641258709010e 0x1e1400e87d3005a) (w 0x6c00b87ab0042 0xf0416e402d803e 0xec16782ad0612 0x23ec01181b9146a)) (q (w 0x454043822703d2 0x97c12487090eb2 0x843c2802d0e4e 0x7c00d80170f56) (w 0x5e00e87d3046e 0xd0a00dc0470fa9 0x11b43eb401f8a4e 0x11c3e840218252))))) (q (q (q (q (w 0x26c3c287590002 0x14c419240018faa 0x1f542b7876f0172 0x42b980210fae) (w 0x1b0408c80d48047 0x1dbc05c85190b86 0x7043eb80df0ade 0x15a4324866710be)) (q (w 0x1f5400b85010052 0x26c3c2821d0042 0x743e987cd0fa2 0x600080230036) (w 0x59a00dc4750091 0x1f5c24c801317a2 0x12419a87088043 0x1f2c00e87d30836))) (q (q (w 0x222010c0210002 0x743e984170836 0x127a011c0010f96 0x49c39f4029810a) (w 0xc2405e402d8046 0x1634017c1f102d2 0x129c28c851f0fae 0x84360875905ce)) (q (w 0x19d442f88310f9e 0x743e980170ab6 0xce1488727005a 0xbc11a810102e1) (w 0x7c417385690fae 0xb43ac84a70042 0xcc0a782910e4e 0x14040504021935e)))) (q (q (q (w 0x32016c0010f96 0x14042c0843f08f6 0xbec3e586b30402 0xb433a866711a6) (w 0x19bc33e802102de 0x1f4c00b80010ab6 0x36011873f003a 0x156c33788cf0051)) (q (w 0x5c00e87d30002 0xc92006c00d0afa 0x2b4c00687d1149e 0x28a006c7d51312) (w 0x6c3eb401782d6 0x7400087d30ae6 0x2b4c1758b088043 0x1f34010856f0ede))) (q (q (w 0x1f544d787d5001a 0x442c8048801b 0x262c569801d0fa6 0xbdc00d858e8043) (w 0x34010852d0b62 0x26bc00e87d30002 0x63ea898b15a6 0x1e2006c00b0ff5)) (q (w 0x15b400c401b8932 0x8607782d6803b 0x2400585690031 0x2c00e80008017) (w 0x2f342748bd08017 0x3b41f3854e8033 0x125c1238bb30b5a 0x2b4c5a481f1017e)))))) (q (q (q (q (q (w 0x2c5cb401d8016 0x156c0f88aac8047 0xb624b80968053 0x1fe433f8add16d5) (w 0x10c4016802f8016 0x245a48387114e 0xe65ef8a388067 0x19fc23880491705)) (q (w 0x2f3401c823b183a 0x10cc00580091692 0x105403f87148073 0xee00587f90f6e) (w 0xec2b48077001d 0x2d2404789dd029e 0x3e00581e70012 0xee0048b850019))) (q (q (w 0xec2b483ef0045 0xb8c0078bb300d6 0x79c21680ef0042 0x1af400380f505e6) (w 0xba407f81030552 0x139c27582a7054a 0x2f3428c8039070a 0x1e00580091692)) (q (w 0x1d2c3fc82a90a89 0x171c39e400f8016 0x2d245e68bb30122 0x8e00587f90012) (w 0x245a4885b0d69 0x8c01cc09301de 0x241ae8763001e 0x3e3c8874b000e)))) (q (q (q (w 0x652011c2f30d69 0x8c3fc8099014a 0x11600580091692 0x8c022819d1765) (w 0x245a48bcd001e 0xbe0178c1c801f 0xb14571838510ea 0x11e00380091692)) (q (w 0xb2c1c28093005d 0x2d2400782c90d7a 0x3e0048047000e 0x1d8c011804500f9) (w 0x94412287150e96 0x11c3c8800f04ba 0x245a48bcd0ff2 0x7401b400f8016))) (q (q (w 0x19fc1d183670132 0x307403487170eca 0x24c12d825d048a 0x1af41658793070a) (w 0x2d2420f82c30592 0x3c2b4800d000e 0x2ee200ec00b0012 0x15a4006801d0022)) (q (w 0x4200ec009001e 0x2c645d940118012 0x8401d819700d6 0x4400e82a9179a) (w 0x2400785691692 0x2f345ac8a38803b 0x3ac0808bb28047 0x8245e680230096))))) (q (q (q (q (w 0x15a4008828f003a 0xe40048b49001e 0x1c00785690022 0xdc2488372803b) (w 0x19fc1d183670b5a 0xe140498c1d0a9a 0x7416486bd0596 0x2d2400785690022)) (q (w 0x1e00580070012 0x3fc21986591765 0x7940cb81c30206 0x2f3400382a1054a) (w 0xb2003c0091692 0x9a007c8a7070e 0x15a4006800f15ba 0xe1c45380330862))) (q (q (w 0x34c0048b49000e 0x1fe2003c0091692 0x3600580098092 0x2c000856d0011) (w 0x3445698063108a 0x34456982f7000e 0xbdc5694009800e 0x164a007c00701a2)) (q (w 0x2b4c005858d0182 0x2b4a004c009001e 0x3e00380d110b2 0x122004c0070011) (w 0x15b43fc8ad31496 0x2400580070002 0x15b450e4009801e 0x1d2a007c00b0002)))) (q (q (q (w 0x91411f87911156 0x7623680488023 0xa344b580b515e1 0x14c43f481f1007e) (w 0x8e00581890316 0xd4401f821d01a9 0x2c6457887c712d6 0x1044e2813b0046)) (q (w 0x171410080ab0222 0x19dc0a788d310be 0x1a24360866f0cea 0x6443a58adb04a2) (w 0xaa457186bd0f22 0x14b4072851901a2 0x2b4c29887e90ff2 0x4c00380010ada))) (q (q (w 0x2c1c1800909d6 0x174c41f87b68047 0x4440cf80050a16 0x19dc0ac815b10be) (w 0x8fc00786c10cea 0x1d8c1fa874b0f8e 0x298c0f580c501f2 0x8c14f82a31456)) (q (w 0x146436584eb038e 0x1fa43fc80d105ee 0x15b456980090a62 0x8e00580070002) (w 0x20d45258965007d 0x25ac19e80e9081a 0xf429687e90ff2 0xcb40d0801302da))))))) (q (q (q (q (q (q (w 0x14c4000857b0ada 0x2c0038ad30012 0x1c1ad8ad28027 0xb65898110804f) (w 0x1d8c11f80270026 0x7ac0f881430e96 0x14c43fc851901a2 0x42b68ad30012)) (q (w 0x4e0058023000e 0x44442f8675001d 0x2b4c00485310a32 0xbe00380010ada) (w 0xbc4b5833b0655 0x1fa43fc823f0067 0x15b456980090a62 0xde00580070002))) (q (q (w 0x8bc11a82370aa5 0xe600585190ff2 0x2429880330fd1 0x1c000856d15a6) (w 0x942cf878e8067 0x1e4438a83151686 0xcc11b82450496 0xe43b180370e96)) (q (w 0x3240788af10096 0xbdc3fc82a101f2 0x2429887e901a2 0x1c000856d15a6) (w 0x443fc40258016 0x29c0ca40118016 0x1d8c1178037813a 0x34417b82370022)))) (q (q (q (w 0x42b68ad30ff2 0x1fe2008c00b000e 0x42b68763006e 0x1d8c01c800b000e) (w 0x14c43f480d105ee 0x42b68ad30012 0x743fc4037800e 0x1c000856d15a6)) (q (w 0xe8403a401d8016 0x155a01dc32b0356 0x4e01184f50026 0x652011c0b7033d) (w 0x2c640cc8abb157e 0x2f34000856d0ff2 0xf6005800701a2 0x1b2c3e38b130045))) (q (q (w 0x1fe429680e50a32 0x2b4c00485310fd2 0x2c00380010ada 0x1ad402c8af1007f) (w 0x1c0688ad305ee 0xddc4b54041807a 0x71c1cc83f3005e 0x5406486c9003e)) (q (w 0x1fa401b804101fa 0x15b456980090a62 0x1c0688bcd0002 0x1d2a00fc013007a) (w 0x91411f87910586 0x11601c87630083 0x1fa417b87f9003e 0x15b456980090a62))))) (q (q (q (q (w 0x1c0688bcd0002 0x7e0058013007a 0x2f3400f894d0061 0x2b4c06882f70026) (w 0x2d0c5b54013800e 0x1d2c38a83150b3e 0x91411f824b0f22 0xbc00587f9046e)) (q (w 0x3e407880390ec6 0x14c43f4834b0542 0x2417b80010ada 0x7e0038ad301a2) (w 0x1fe406881eb0051 0x2c00380010ada 0x14641a5802c8053 0x2b4c00485310ff2))) (q (q (w 0x2c00380010ada 0x4407c8044805b 0x19d4014801f005a 0x14641a5811110be) (w 0x1fa43fc80d105ee 0x15b456980090a62 0x7e00580070002 0xb600580410ff1)) (q (w 0x7c40c080f90021 0x42b6802d0ec6 0x14c426a80d105ee 0x1c56980090a5a) (w 0x7c401b40118016 0x42b680d10ec6 0xf7c3db4037800e 0x1b2c3e3802300e6)))) (q (q (q (w 0x1fa428c835b00d6 0x394000856d0a62 0x1c56980090a5a 0x234c42f8203003e) (w 0x13d43378675038e 0x7ac14a80290e96 0x1c000856d01a2 0x4c00880370552)) (q (w 0x43c0334041803e 0x116035806d0e2a 0x67c023c3f50f8d 0x7c3658043008a) (w 0x1b040ad84d509a6 0x19bc46980370a32 0xbdc2ad867510be 0x443a5886501a2))) (q (q (w 0x14c43f487f90a5a 0x42b68ad30012 0x11600582a9000e 0x1c56984750039) (w 0xce4038805c803b 0x68c08e8193018e 0x18dc2f480350a76 0xd3c083804f0c5a)) (q (w 0x564011800506a2 0xe3402388cf02b6 0x11423b81fd0d7a 0x199c42f801d0086) (w 0x1b04015866f0cea 0x146436587910ab6 0x1fe407280d105ee 0x7c000856d0fd2)))))) (q (q (q (q (q (w 0x14b429884d306c6 0xdc0038ad30012 0x5201ac00b0022 0xc3c02982970cd6) (w 0x53c00d801d0b1e 0x1d2c0a986c1025e 0x146401a8ae30586 0x1fa43fc80d105ee)) (q (w 0x15b456980090a62 0xdc15480070002 0x2c00f80130022 0x199c42f80168037) (w 0x19d40ad806f027a 0x156c360886502a6 0xbdc01d8042802f 0x2b4c080801f01a2))) (q (q (w 0x76005803d000e 0x1d43db837107c5 0x42b6803f00e6 0x24296853109a6) (w 0xd6c005800715a6 0x840a088650086 0xaa400e86bd0e96 0x13ac0cb80f9006e)) (q (w 0xbdc00f81011632 0x243fc801101a2 0x1c000856d15a6 0x5c090401d8016) (w 0xb941c6874b0c32 0x7417d8ae30586 0x5640ad88250446 0xc6c2ad86c10cda)))) (q (q (q (w 0x10400d8091007a 0x15cc1548011006e 0x34428c86cb0af6 0x15b43f487f901ca) (w 0x4c26a816f0002 0x242968531003e 0x46005800715a6 0x15b452580270019)) (q (w 0x1c569801f0002 0x65c2758024801b 0x2f340184017853e 0x6c00f80168037) (w 0x2b4c00482f7129a 0x2da200bc00701a2 0x1fe40a18027067a 0x14c400f801309a6))) (q (q (w 0x14b417b894d0036 0x4400b8ad30012 0x1c000856d01a2 0x19c092401d8016) (w 0x142c02e87b700d6 0x2bc43e380050046 0x31407c80c901e2 0x56c00e84eb0546)) (q (w 0x1b04015885f02b2 0x1d8c33786750cee 0x7c4014874b03ce 0x343c8801703d6) (w 0x1354008894d0036 0x1464365801309a6 0x14b407280d105ee 0x2429887e90ff2))))) (q (q (q (w 0x1c000856d15a6 0x732002c00b003e 0xa40a1866f065a 0x13e400f800701a2) (w 0xca005c00909be 0x12c26f801f15e2 0xb4296838b037a 0x1fa458c80390ec6)) (q (w 0x1384005829f0a62 0x2b4c00482f7000a 0x1c06880010ada 0x12ac097809e801b) (w 0x19d4467885f0942 0xc1a8800f0cde 0xfcc3e3803f005e 0xe43b1802d001a))) (q (q (w 0xa7c58c82a701fa 0x1427c84e10016 0x34417b85190d96 0x2b4c00485310fd2) (w 0x7c00380010ada 0x125c00a80188003 0x2417b80010932 0xc9c0038ad301a2)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h61 h64 h79 h105 h114 h122 h123 h126
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u72 := (R u79 (R u71 Z301 71) 79)
  have u67 := (R u79 (R u71 Z308 71) 79)
  have u87 := (R u79 (R u71 Z311 71) 79)
  have u103 := (R u79 (R u71 Z312 71) 79)
  have u15 := (R u79 Z686 79)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1291 u25 25) u58 58),(R u44 Z2229 44),Z3563⟩,⟨Z457,Z1418,Z2464,Z3876⟩,⟨(R u79 (R u71 Z730 71) 79),(R Z1609 u64 64),(R u50 Z2764 50),Z4019⟩,⟨Z986,Z1883,(R (R Z3184 u58 58) u64 64),Z4091⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z1344 u25 25) u59 59),(R u61 Z2284 61),Z3615⟩,⟨Z510,(R Z1477 u125 125),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3912⟩,⟨(R u65 Z828 65),(R u65 Z1673 65),Z2812,Z4036⟩,⟨(R u6 Z1071 6),(R u70 Z1944 70),Z3307,Z4109⟩⟩,⟨⟨(R u70 Z274 70),Z1380,Z2345,Z3763⟩,⟨(R Z578 u108 108),Z1505,Z2679,Z3930⟩,⟨Z872,Z1730,(R (R Z2885 u52 52) u64 64),Z4055⟩,⟨(R u7 Z1116 7),Z2048,Z3333,Z4127⟩⟩,⟨⟨(R u65 Z399 65),Z1402,Z2388,Z3826⟩,⟨(R u70 Z664 70),Z1541,Z2730,Z3977⟩,⟨Z926,(R (R Z1798 u67 67) u103 103),(R (R Z3100 u122 122) u123 123),Z4074⟩,⟨(R (R Z1210 u72 72) u87 87),(R (R Z2168 u105 105) u122 122),Z3403,(R Z4145 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1298,(R u44 Z2233 44),Z3570⟩,⟨Z466,Z1422,(R Z2483 u108 108),Z3881⟩,⟨Z751,Z1617,(R u50 Z2770 50),Z4023⟩,⟨Z999,(R (R Z1900 u69 69) u103 103),Z3247,Z4096⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1350,Z2317,Z3620⟩,⟨Z527,Z1481,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3916⟩,⟨(R u65 Z835 65),(R u65 Z1685 65),Z2832,Z4040⟩,⟨(R u6 Z1077 6),(R u70 Z1950 70),(R Z3311 u126 126),Z4113⟩⟩,⟨⟨(R u70 Z279 70),Z1384,Z2356,Z3780⟩,⟨(R u79 Z609 79),Z1512,Z2683,Z3934⟩,⟨(R Z894 u114 114),(R Z1745 u114 114),Z2896,Z4060⟩,⟨(R u7 Z1130 7),(R (R Z2060 u72 72) u103 103),Z3351,Z4131⟩⟩,⟨⟨(R Z417 u105 105),Z1406,Z2414,Z3830⟩,⟨(R u70 Z674 70),(R u79 Z1563 79),Z2739,Z3987⟩,⟨(R (R Z947 u67 67) u87 87),Z1828,(R u61 (R u57 Z3106 57) 61),Z4078⟩,⟨(R u121 Z1246 121),Z2214,Z3488,(R Z4156 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1312,(R u44 Z2237 44),Z3577⟩,⟨Z474,Z1428,(R u121 Z2525 121),Z3904⟩,⟨(R u79 Z775 79),Z1634,Z2783,Z4028⟩,⟨Z1003,(R u6 Z1921 6),(R Z3261 u125 125),(R Z4100 u126 126)⟩⟩,⟨⟨Z141,(R Z1372 u123 123),(R (R Z2327 u105 105) u125 125),Z3686⟩,⟨Z548,Z1488,Z2621,Z3920⟩,⟨(R u50 Z849 50),(R u50 Z1701 50),Z2843,Z4047⟩,⟨(R u70 Z1093 70),(R u7 Z1968 7),(R Z3316 u126 126),Z4118⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1388,Z2362,Z3787⟩,⟨(R u79 Z619 79),(R Z1529 u126 126),Z2693,Z3938⟩,⟨Z902,Z1763,Z2907,Z4064⟩,⟨Z1174,(R u44 Z2132 44),Z3375,Z4136⟩⟩,⟨⟨Z428,Z1410,(R u79 Z2421 79),Z3860⟩,⟨(R u79 (R u71 Z714 71) 79),(R u79 Z1570 79),(R Z2748 u125 125),Z3999⟩,⟨Z972,Z1837,(R u61 (R u57 Z3116 57) 61),Z4082⟩,⟨(R u121 Z1255 121),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3501,(R Z4160 u126 126)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1320 u122 122),(R u44 Z2241 44),Z3608⟩,⟨Z503,Z1465,(R u121 Z2532 121),Z3908⟩,⟨(R u1 Z795 1),Z1639,Z2806,Z4032⟩,⟨Z1048,(R u70 Z1935 70),Z3297,Z4104⟩⟩,⟨⟨(R (R Z188 u67 67) u72 72),Z1376,Z2332,Z3708⟩,⟨Z574,Z1496,(R Z2642 u123 123),Z3924⟩,⟨(R u50 Z858 50),Z1715,Z2869,Z4051⟩,⟨(R u70 Z1100 70),Z2019,Z3320,Z4122⟩⟩,⟨⟨Z368,Z1392,(R Z2380 u126 126),Z3810⟩,⟨(R u6 Z648 6),Z1534,(R Z2697 u114 114),Z3961⟩,⟨Z913,Z1786,Z3052,Z4068⟩,⟨Z1200,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3384,Z4141⟩⟩,⟨⟨Z440,Z1414,(R u44 Z2440 44),Z3866⟩,⟨(R u79 (R u71 Z723 71) 79),(R u79 Z1579 79),Z2753,Z4015⟩,⟨(R Z976 u52 52),(R Z1847 u108 108),(R u61 (R u57 Z3123 57) 61),Z4087⟩,⟨(R u121 Z1261 121),(R u44 Z2225 44),Z3512,(R Z4165 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1292 u25 25) u58 58),(R u44 Z2230 44),Z3564⟩,⟨Z459,Z1419,Z2469,Z3877⟩,⟨(R u79 (R u71 Z732 71) 79),(R Z1610 u64 64),(R u50 Z2765 50),Z4020⟩,⟨Z992,Z1884,(R (R Z3236 u59 59) u64 64),Z4092⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1345 u25 25) u59 59),Z2304,Z3616⟩,⟨(R u79 Z513 79),(R Z1478 u125 125),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3913⟩,⟨(R u65 Z830 65),(R u65 Z1676 65),Z2813,Z4037⟩,⟨(R u6 Z1073 6),(R u70 Z1946 70),Z3308,Z4110⟩⟩,⟨⟨(R u70 Z275 70),Z1381,Z2346,Z3775⟩,⟨(R Z579 u108 108),Z1508,Z2680,Z3931⟩,⟨Z873,(R Z1742 u114 114),Z2890,Z4057⟩,⟨(R u7 Z1120 7),Z2049,Z3335,Z4128⟩⟩,⟨⟨(R u65 Z402 65),Z1403,Z2409,Z3827⟩,⟨(R u70 Z667 70),Z1547,Z2732,Z3979⟩,⟨Z928,Z1799,(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z4075 u126 126)⟩,⟨(R (R Z1212 u72 72) u87 87),(R (R Z2169 u108 108) u122 122),Z3410,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1301,(R u44 Z2234 44),Z3572⟩,⟨Z468,Z1423,(R Z2484 u108 108),Z3897⟩,⟨Z758,Z1620,(R u50 Z2771 50),Z4024⟩,⟨Z1000,(R (R Z1901 u69 69) u103 103),(R (R Z3258 u123 123) u125 125),Z4097⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1365,(R (R Z2323 u105 105) u125 125),Z3633⟩,⟨(R u44 Z534 44),Z1482,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3917⟩,⟨(R u65 Z837 65),(R Z1687 u105 105),Z2833,Z4043⟩,⟨(R u70 Z1086 70),(R u70 Z1951 70),(R Z3312 u126 126),Z4114⟩⟩,⟨⟨(R (R u70 (R Z280 u69 69) 70) u72 72),Z1385,Z2357,Z3783⟩,⟨(R u79 Z610 79),Z1513,Z2690,(R Z3935 u126 126)⟩,⟨(R Z895 u114 114),Z1746,Z2897,(R Z4061 u126 126)⟩,⟨Z1163,(R (R Z2061 u72 72) u103 103),Z3353,Z4132⟩⟩,⟨⟨Z421,Z1407,(R u79 Z2415 79),Z3854⟩,⟨(R u70 Z676 70),Z1564,Z2742,Z3989⟩,⟨(R (R Z949 u67 67) u87 87),Z1829,(R u61 (R u57 Z3110 57) 61),Z4079⟩,⟨(R u121 Z1249 121),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3489,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1317 u122 122),(R u44 Z2238 44),Z3579⟩,⟨Z484,Z1455,(R u121 Z2528 121),Z3905⟩,⟨Z781,Z1635,(R (R Z2800 u114 114) u126 126),Z4029⟩,⟨Z1035,(R u6 Z1923 6),(R (R Z3263 u123 123) u125 125),Z4101⟩⟩,⟨⟨Z161,(R Z1373 u123 123),(R (R Z2328 u105 105) u125 125),Z3689⟩,⟨Z555,Z1492,Z2623,Z3921⟩,⟨(R u50 Z852 50),(R u50 Z1705 50),(R (R Z2855 u87 87) u103 103),Z4048⟩,⟨(R u70 Z1095 70),(R u7 Z1977 7),Z3317,Z4119⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1389,Z2366,Z3789⟩,⟨(R u79 Z622 79),(R Z1530 u126 126),(R Z2694 u114 114),Z3943⟩,⟨Z905,Z1774,Z2909,Z4065⟩,⟨Z1178,Z2135,Z3376,Z4137⟩⟩,⟨⟨Z431,Z1411,(R u79 Z2424 79),Z3861⟩,⟨(R u79 (R u71 Z717 71) 79),(R u79 Z1572 79),(R Z2750 u125 125),Z4005⟩,⟨(R Z973 u52 52),Z1838,(R u61 (R u57 Z3117 57) 61),Z4084⟩,⟨(R u121 Z1257 121),(R (R Z2221 u108 108) u123 123),Z3508,Z4161⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1321 u122 122),(R u44 Z2242 44),Z3610⟩,⟨Z504,Z1468,(R Z2537 u114 114),Z3909⟩,⟨(R u65 Z821 65),Z1640,Z2807,Z4033⟩,⟨(R (R Z1051 u69 69) u87 87),(R u70 Z1938 70),Z3298,Z4105⟩⟩,⟨⟨(R (R Z189 u67 67) u72 72),Z1377,Z2335,Z3743⟩,⟨(R Z575 u108 108),Z1497,(R Z2644 u123 123),Z3927⟩,⟨(R u50 Z860 50),Z1720,(R (R Z2880 u52 52) u64 64),Z4052⟩,⟨(R u70 Z1102 70),Z2025,Z3321,Z4123⟩⟩,⟨⟨(R u1 Z370 1),Z1393,(R Z2381 u126 126),Z3817⟩,⟨(R u6 Z650 6),Z1535,(R Z2699 u114 114),Z3963⟩,⟨Z916,(R (R Z1794 u67 67) u103 103),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4069⟩,⟨Z1202,(R (R Z2165 u105 105) u108 108),Z3385,Z4142⟩⟩,⟨⟨Z443,Z1415,(R u44 Z2446 44),Z3868⟩,⟨(R u79 (R u71 Z726 71) 79),Z1587,(R u50 Z2754 50),Z4016⟩,⟨(R Z977 u52 52),(R Z1849 u108 108),(R u61 (R u57 Z3124 57) 61),(R Z4088 u126 126)⟩,⟨Z1263,(R u44 Z2226 44),Z3515,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1293 u25 25) u58 58),(R u44 Z2231 44),Z3566⟩,⟨Z460,Z1420,Z2475,Z3879⟩,⟨(R u79 Z735 79),(R Z1612 u64 64),(R u50 Z2766 50),Z4021⟩,⟨Z993,Z1886,Z3245,Z4093⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1346 u25 25) u59 59),Z2306,Z3617⟩,⟨Z516,(R Z1479 u125 125),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3914⟩,⟨(R u65 Z832 65),(R u65 Z1679 65),Z2814,Z4038⟩,⟨(R u6 Z1074 6),(R u70 Z1947 70),Z3309,(R Z4111 u126 126)⟩⟩,⟨⟨(R u70 Z277 70),Z1382,Z2348,Z3776⟩,⟨Z580,Z1509,Z2681,Z3932⟩,⟨Z876,(R Z1743 u114 114),Z2892,Z4058⟩,⟨(R u7 Z1127 7),Z2054,Z3339,Z4129⟩⟩,⟨⟨(R u65 Z408 65),Z1404,Z2411,Z3828⟩,⟨(R u70 Z668 70),(R Z1558 u15 15),Z2736,Z3983⟩,⟨Z939,Z1800,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4076⟩,⟨(R (R Z1213 u72 72) u87 87),Z2170,Z3415,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1303,(R u44 Z2235 44),Z3574⟩,⟨Z469,Z1424,(R Z2486 u108 108),Z3901⟩,⟨(R u79 Z771 79),Z1626,Z2777,Z4026⟩,⟨Z1001,Z1905,(R (R Z3259 u123 123) u125 125),Z4098⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1370 u123 123),(R (R Z2325 u105 105) u125 125),Z3641⟩,⟨(R u44 Z537 44),Z1483,(R (R Z2617 u49 49) u52 52),Z3918⟩,⟨Z840,Z1693,Z2834,Z4044⟩,⟨(R u70 Z1089 70),Z1952,(R Z3313 u126 126),Z4115⟩⟩,⟨⟨(R u7 Z297 7),Z1386,Z2359,Z3784⟩,⟨Z616,Z1518,Z2691,(R Z3936 u126 126)⟩,⟨(R Z896 u114 114),Z1754,Z2902,Z4062⟩,⟨Z1168,Z2117,Z3372,Z4134⟩⟩,⟨⟨Z424,Z1408,(R u79 Z2418 79),Z3858⟩,⟨(R u70 Z677 70),(R u79 Z1566 79),Z2745,Z3991⟩,⟨(R (R Z950 u67 67) u87 87),Z1831,(R u61 (R u57 Z3111 57) 61),Z4080⟩,⟨(R u121 Z1251 121),(R (R Z2218 u105 105) u108 108),Z3491,Z4158⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z1318 u122 122),(R u44 Z2239 44),Z3598⟩,⟨Z490,Z1459,(R u121 Z2529 121),Z3906⟩,⟨Z784,Z1636,(R (R Z2801 u114 114) u126 126),(R Z4030 u126 126)⟩,⟨Z1037,(R u6 Z1924 6),Z3295,Z4102⟩⟩,⟨⟨Z163,(R Z1374 u123 123),Z2329,Z3690⟩,⟨Z561,Z1493,Z2624,Z3922⟩,⟨(R u50 Z854 50),(R u50 Z1707 50),(R (R Z2857 u87 87) u103 103),Z4049⟩,⟨(R u70 Z1097 70),Z1979,Z3318,Z4120⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1390,Z2368,Z3791⟩,⟨Z625,(R Z1531 u126 126),(R Z2695 u114 114),Z3951⟩,⟨Z907,Z1775,(R u121 Z2943 121),Z4066⟩,⟨Z1181,(R (R Z2142 u41 41) u58 58),Z3380,(R Z4138 u126 126)⟩⟩,⟨⟨Z433,Z1412,(R u79 Z2427 79),Z3862⟩,⟨(R u79 (R u71 Z720 71) 79),Z1573,(R Z2751 u125 125),(R Z4011 u126 126)⟩,⟨(R Z974 u52 52),Z1841,(R u61 (R u57 Z3118 57) 61),Z4085⟩,⟨(R u121 Z1258 121),(R (R Z2222 u105 105) u123 123),Z3509,(R Z4163 u126 126)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1322,(R u44 Z2243 44),Z3613⟩,⟨(R u79 Z506 79),Z1471,(R u50 Z2560 50),Z3910⟩,⟨(R u65 Z824 65),(R u1 Z1644 1),Z2809,Z4034⟩,⟨(R (R Z1053 u69 69) u87 87),(R u70 Z1940 70),Z3299,Z4107⟩⟩,⟨⟨(R (R Z190 u67 67) u72 72),Z1378,Z2341,Z3746⟩,⟨(R Z576 u108 108),Z1499,(R Z2646 u123 123),Z3928⟩,⟨(R u50 Z863 50),Z1721,(R (R Z2881 u52 52) u64 64),Z4053⟩,⟨(R u70 Z1103 70),Z2028,Z3328,Z4124⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z1394,Z2382,Z3823⟩,⟨(R u6 Z651 6),Z1538,Z2700,Z3969⟩,⟨Z919,(R (R Z1795 u67 67) u103 103),Z3096,Z4072⟩,⟨Z1204,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3386,Z4143⟩⟩,⟨⟨Z450,Z1416,Z2450,Z3874⟩,⟨(R u79 (R u71 Z727 71) 79),Z1589,Z2755,Z4017⟩,⟨Z978,(R Z1850 u108 108),(R u61 Z3167 61),Z4089⟩,⟨Z1269,(R u44 Z2227 44),Z3545,(R Z4167 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1295 u58 58),(R u44 Z2232 44),Z3568⟩,⟨Z463,Z1421,(R Z2482 u108 108),Z3880⟩,⟨Z739,(R Z1613 u64 64),Z2768,Z4022⟩,⟨Z998,Z1895,Z3246,Z4094⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1349,Z2311,Z3619⟩,⟨(R u79 Z519 79),(R Z1480 u125 125),Z2594,Z3915⟩,⟨(R u65 Z834 65),(R u65 Z1682 65),Z2823,Z4039⟩,⟨(R u6 Z1076 6),(R u70 Z1949 70),Z3310,Z4112⟩⟩,⟨⟨(R u70 Z278 70),Z1383,Z2351,Z3778⟩,⟨Z587,Z1510,Z2682,Z3933⟩,⟨Z882,(R Z1744 u114 114),Z2893,Z4059⟩,⟨(R u7 Z1129 7),(R (R Z2059 u72 72) u103 103),Z3341,(R Z4130 u126 126)⟩⟩,⟨⟨(R u65 Z411 65),Z1405,(R u79 Z2412 79),Z3829⟩,⟨(R u70 Z670 70),Z1561,Z2738,Z3985⟩,⟨(R (R Z945 u67 67) u87 87),(R Z1822 u52 52),(R (R Z3103 u108 108) u123 123),Z4077⟩,⟨(R (R Z1214 u72 72) u87 87),Z2188,Z3437,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1307,(R u44 Z2236 44),Z3575⟩,⟨Z472,Z1426,(R Z2487 u108 108),Z3903⟩,⟨(R u79 Z772 79),Z1629,Z2782,Z4027⟩,⟨Z1002,(R u6 Z1918 6),(R (R Z3260 u123 123) u125 125),Z4099⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1371 u123 123),(R Z2326 u125 125),Z3653⟩,⟨(R u44 Z540 44),Z1485,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3919⟩,⟨Z845,(R u50 Z1699 50),Z2837,(R Z4046 u126 126)⟩,⟨(R u70 Z1091 70),(R u7 Z1965 7),(R Z3314 u126 126),Z4117⟩⟩,⟨⟨(R (R u7 (R Z298 u5 5) 7) u15 15),Z1387,Z2360,Z3786⟩,⟨(R u79 Z618 79),Z1519,Z2692,Z3937⟩,⟨Z898,Z1760,Z2906,Z4063⟩,⟨Z1172,(R u44 Z2128 44),Z3373,Z4135⟩⟩,⟨⟨Z427,Z1409,Z2420,Z3859⟩,⟨(R u70 Z679 70),Z1567,(R Z2747 u125 125),Z3997⟩,⟨Z951,Z1835,(R u61 (R u57 Z3112 57) 61),Z4081⟩,⟨(R u121 Z1252 121),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3498,Z4159⟩⟩⟩,⟨⟨⟨Z35,(R Z1319 u122 122),(R u44 Z2240 44),Z3602⟩,⟨(R u79 Z501 79),Z1462,(R u121 Z2531 121),Z3907⟩,⟨Z792,Z1637,(R (R Z2805 u114 114) u126 126),Z4031⟩,⟨Z1039,(R u6 Z1925 6),Z3296,Z4103⟩⟩,⟨⟨Z187,Z1375,Z2330,Z3696⟩,⟨Z567,Z1494,(R Z2641 u123 123),Z3923⟩,⟨Z856,(R u50 Z1710 50),Z2859,Z4050⟩,⟨(R u70 Z1099 70),Z2011,Z3319,(R Z4121 u126 126)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1391,(R Z2379 u126 126),Z3792⟩,⟨(R u6 Z647 6),(R Z1533 u126 126),(R Z2696 u114 114),Z3955⟩,⟨Z911,Z1780,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4067⟩,⟨Z1184,Z2161,Z3382,Z4139⟩⟩,⟨⟨Z437,Z1413,Z2435,Z3864⟩,⟨(R u79 (R u71 Z721 71) 79),(R u79 Z1576 79),(R Z2752 u125 125),Z4013⟩,⟨(R Z975 u52 52),(R Z1846 u108 108),(R u61 (R u57 Z3122 57) 61),Z4086⟩,⟨(R u121 Z1260 121),(R u44 Z2224 44),Z3510,Z4164⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1339,Z2276,Z3614⟩,⟨(R u79 Z507 79),(R Z1476 u125 125),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3911⟩,⟨(R u65 Z826 65),(R u65 Z1670 65),Z2811,Z4035⟩,⟨(R u6 Z1069 6),(R u70 Z1941 70),Z3300,Z4108⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1379,Z2343,Z3762⟩,⟨(R Z577 u108 108),Z1500,Z2678,Z3929⟩,⟨Z866,Z1724,(R (R Z2884 u52 52) u64 64),Z4054⟩,⟨Z1105,Z2033,Z3331,Z4126⟩⟩,⟨⟨(R u65 Z396 65),Z1395,Z2384,Z3825⟩,⟨(R u70 Z661 70),Z1539,Z2729,(R Z3975 u126 126)⟩,⟨Z921,(R (R Z1797 u67 67) u103 103),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4073⟩,⟨Z1207,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3390,Z4144⟩⟩,⟨⟨Z451,Z1417,(R Z2459 u64 64),Z3875⟩,⟨(R u79 (R u71 Z729 71) 79),Z1598,(R u50 Z2758 50),Z4018⟩,⟨Z985,(R Z1851 u108 108),(R u61 Z3168 61),Z4090⟩,⟨Z1280,(R u44 Z2228 44),Z3546,Z1280⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
