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
private def s1846902 : Store4 := (node (node (node (node (node (lf 548883) (lf 16040452263) (lf 1745091) (lf 3326247)) (node (lf 1204243) (lf 106115288719529) (lf 140202833862871) (lf 3391869)) (node (lf 981886983818403986) (lf 105015911309487) (lf 8389533805) (lf 14362484822)) (node (lf 56628540137507) (lf 1646665) (lf 1040475) (lf 117661166649416))) (node (node (lf 303109) (lf 8855234388183685070992) (lf 14430036119) (lf 3506487)) (node (lf 117108257235091) (lf 9150449853405433594024) (lf 141302345474209) (lf 12885991488)) (node (lf 10805829787) (lf 11806208975238511067168) (lf 62129856897103) (lf 117657945423896)) (node (lf 8486322024707362447494) (lf 129206375243971) (lf 1153061708313116862) (lf 119861129461846))) (node (node (lf 6198790635083801870468) (lf 105015777091751) (lf 5704851481) (lf 3342673)) (node (lf 118207768879251) (lf 68723839311925) (lf 1612349146650951718) (lf 1187975)) (node (lf 106113677910169) (lf 13356277955) (lf 140203773452495) (lf 105565196386356)) (node (lf 102816082649251) (lf 14832771277) (lf 3187075) (lf 136354475212896))) (node (node (lf 1302673) (lf 66524279136297) (lf 68725718556701) (lf 3285391)) (node (lf 101715631349897) (lf 35738356244535) (lf 132506789159081) (lf 16107233392)) (node (lf 3557072931) (lf 954875284611965060) (lf 9445818464107210014928) (lf 123157785346106)) (node (lf 12684992677) (lf 16040714439) (lf 3260685) (lf 17046683772)))) (node (node (node (lf 1335429) (lf 35737416622121) (lf 1761427) (lf 3457321)) (node (lf 10403094675) (lf 136901614297241) (lf 122610245099679) (lf 3539325)) (node (lf 6241361941) (lf 140200551866527) (lf 8389501005) (lf 15436226662)) (node (lf 96218610196643) (lf 128107132035271) (lf 745531) (lf 131954818023496))) (node (node (lf 1351813) (lf 1387141674337476628) (lf 8120885333) (lf 3350935)) (node (lf 117110136348821) (lf 103916399583387) (lf 1153045214564941984) (lf 14362386518)) (node (lf 12819095707) (lf 141300197744825) (lf 110621361578709332567638062) (lf 10201563160)) (node (lf 10920724719606218145800) (lf 129207314768067) (lf 141304358969537) (lf 131955757547606))) (node (node (lf 1286289) (lf 101167352037526) (lf 8120967193) (lf 3277149)) (node (lf 118208171532435) (lf 68723570810909) (lf 130857454854310) (lf 12214919222)) (node (lf 7084274890716363292816) (lf 1663171) (lf 8855513644349823500462) (lf 12080611380)) (node (lf 837765199746654370) (lf 8707854109071898132676) (lf 3416479) (lf 131956831289446))) (node (node (lf 1433735) (lf 66524816023605) (lf 123709890977949) (lf 3441009)) (node (lf 828750302635278472) (lf 35738356211743) (lf 1080992019110232232) (lf 17046683655)) (node (lf 3557138469) (lf 56630687948871) (lf 25233924152) (lf 136351925076026)) (node (lf 4228259887) (lf 62128917192783) (lf 3260687) (lf 4228259887)))) (node (node (node (lf 1597575) (lf 62126769446953) (lf 1744981) (lf 3391797)) (node (lf 29138736029715) (lf 101716973658265) (lf 140202699579551) (lf 1106053)) (node (lf 10805813397) (lf 9371810785588751483038) (lf 131957302051020) (lf 1015825)) (node (lf 127005338443943) (lf 1044949476249747652) (lf 141304358887647) (lf 119860995244116))) (node (node (lf 319495) (lf 103366442524820) (lf 6510272537) (lf 3473729)) (node (lf 1237015) (lf 103366643761306) (lf 7315431461) (lf 15436128358)) (node (lf 14966841503) (lf 7121298999747529801888) (lf 132507192058031) (lf 102265856147496)) (node (lf 128105521160359) (lf 5436448837) (lf 141303956250849) (lf 123159932829786))) (node (node (lf 1417349) (lf 35737953558581) (lf 122610245001371) (lf 3424613)) (node (lf 7896026205551489900678) (lf 106115557187741) (lf 136905372803303) (lf 13422878792)) (node (lf 2617548835) (lf 5704851525) (lf 62129856716849) (lf 119858981978166)) (node (lf 7315267629) (lf 7449731143) (lf 3547567) (lf 131957099724906))) (node (node (lf 1695919) (lf 35737953443865) (lf 995415378645057692) (lf 3375481)) (node (lf 102815008792731) (lf 106115691405487) (lf 130857723322538) (lf 12080783412)) (node (lf 99517413531813) (lf 118211393167559) (lf 17181909176) (lf 116561118134336)) (node (lf 11879702699) (lf 114912858317001) (lf 3391763) (lf 11879702699)))) (node (node (node (lf 873787397950718084) (lf 106114751766697) (lf 120960574849172) (lf 3359031)) (node (lf 46732801155093) (lf 136902151184553) (lf 1843297) (lf 11275378728)) (node (lf 1302559) (lf 35738356260913) (lf 62129856929895) (lf 98966247473176)) (node (lf 127005875298467) (lf 1044949476249731208) (lf 140754603065566) (lf 131955623329876))) (node (node (lf 1368199) (lf 1499191) (lf 6510256201) (lf 3195205)) (node (lf 47832446984211) (lf 68723839311931) (lf 195720318058532) (lf 1015813)) (node (lf 53330676293663) (lf 9445602263833815416992) (lf 131407411994831) (lf 11275305000)) (node (lf 8560118005452542083208) (lf 13758980293) (lf 1157564758855909568) (lf 136354072559706))) (node (node (lf 1679533) (lf 35737953558569) (lf 68725987057755) (lf 3408231)) (node (lf 2214797333) (lf 106115557138589) (lf 136904835915945) (lf 14630838362)) (node (lf 93469629776035) (lf 117111747322053) (lf 1657386792527724592) (lf 109963645616186)) (node (lf 12684992683) (lf 13893198023) (lf 3227913) (lf 16107143280))) (node (node (lf 1187977) (lf 106115288719541) (lf 123710025195727) (lf 3473785)) (node (lf 120409073901723) (lf 106115691372703) (lf 1941613) (lf 12886089792)) (node (lf 1368103) (lf 127008023044291) (lf 1024107) (lf 126456722931776)) (node (lf 11745452199) (lf 8855378520966094717072) (lf 3227941) (lf 11745452199))))) (node (node (node (node (lf 548899) (lf 16040583343) (lf 1745043) (lf 3375401)) (node (lf 1543675923) (lf 136902151184567) (lf 140202833862863) (lf 3416479)) (node (lf 1286173) (lf 105015911309471) (lf 7584194637) (lf 14630469649)) (node (lf 56628540203047) (lf 44535120453701) (lf 1040443) (lf 119860189937736))) (node (node (lf 565253) (lf 8855301943827497320592) (lf 122060220711062) (lf 3522871)) (node (lf 117110136283283) (lf 9150449853405433495704) (lf 141302345375905) (lf 13422862408)) (node (lf 12819112095) (lf 11806208974138999439392) (lf 62129856897071) (lf 119856968712216)) (node (lf 8486322024707295297670) (lf 129207314784459) (lf 140203706269886) (lf 123159664394326))) (node (node (lf 7379382255801213173892) (lf 105015642742935) (lf 8120868889) (lf 3391829)) (node (lf 100615985504407) (lf 68723839311917) (lf 196819494158374) (lf 10201653272)) (node (lf 123705863954585) (lf 13624713411) (lf 140203773452463) (lf 116560312827956)) (node (lf 129204361715875) (lf 15906513101) (lf 3195139) (lf 15033401440))) (node (node (lf 1433745) (lf 66524279136281) (lf 105180088500219139439820828) (lf 3342703)) (node (lf 6789122479188201341064) (lf 35738356244527) (lf 136904835670185) (lf 16644104312)) (node (lf 29140078370853) (lf 1630279) (lf 9445818464107209818288) (lf 126456320278586)) (node (lf 15906218149) (lf 16040845519) (lf 3162383) (lf 15906218149)))) (node (node (node (lf 1597573) (lf 62126769446959) (lf 1794243) (lf 3522857)) (node (lf 1220755) (lf 106115288703145) (lf 140202699612367) (lf 3383707)) (node (lf 10805813403) (lf 140200551833775) (lf 8389500973) (lf 15704662122)) (node (lf 100616656707747) (lf 128106595147913) (lf 8389369917) (lf 13422788680))) (node (node (lf 1613957) (lf 1387139475112755220) (lf 5839167513) (lf 3375425)) (node (lf 6641530511650192507012) (lf 105015911211163) (lf 9445746397716005126304) (lf 14630469637)) (node (lf 14966579355) (lf 141300197728441) (lf 110621361574202983892762670) (lf 139648178307096)) (node (lf 10920724719606218129416) (lf 981897982156300482) (lf 141304358904033) (lf 136353804124246))) (node (node (lf 1417361) (lf 855785096552431766) (lf 8120770585) (lf 3318163)) (node (lf 118209782210711) (lf 95509714830349899919622172) (lf 127558852591782) (lf 12482723847)) (node (lf 8265006124671624773776) (lf 1613893) (lf 9372026984762365821102) (lf 139650057355316)) (node (lf 1053937981860438178) (lf 1695823) (lf 3449251) (lf 136354877866086))) (node (node (lf 1695879) (lf 31339638497305) (lf 123709890928845) (lf 3457393)) (node (lf 828750302635262088) (lf 69823350956087) (lf 1925227) (lf 17046757502)) (node (lf 88253503491431971867082756) (lf 113812943986883) (lf 141303956185273) (lf 12483264570)) (node (lf 7449485359) (lf 62128917192781) (lf 3293455) (lf 7449485359)))) (node (node (node (lf 1335443) (lf 91880723694654925561987088) (lf 6241820741) (lf 3424565)) (node (lf 46731190509587) (lf 136901614280873) (lf 8265145767599913156766) (lf 1089553)) (node (lf 14832378013) (lf 9371810785588483047582) (lf 131957302050988) (lf 1187964)) (node (lf 127005875314855) (lf 936859236700815496) (lf 141304358887615) (lf 123159530176596))) (node (node (lf 581639) (lf 101167217803412) (lf 8120885321) (lf 3522881)) (node (lf 30238650343447) (lf 104466155389082) (lf 23891640388) (lf 15704563818)) (node (lf 8191210140627843104918) (lf 9445602264933595545776) (lf 140203907735759) (lf 116559507521576)) (node (lf 128104984289445) (lf 6241755205) (lf 141303956250817) (lf 126458467762266))) (node (node (lf 1679493) (lf 31339772813353) (lf 999920078253801626) (lf 3457381)) (node (lf 7896026205551422750854) (lf 103916399665325) (lf 132506789404873) (lf 14228185172)) (node (lf 11208532131) (lf 5704884293) (lf 1657386792662171728) (lf 12214829110)) (node (lf 4094009381) (lf 14027448519) (lf 3383707) (lf 136355146301546))) (node (node (lf 927837191354318982) (lf 66524816023593) (lf 1008927826794610844) (lf 3408249)) (node (lf 102814874558611) (lf 106115691405471) (lf 1071986469458493610) (lf 12215001142)) (node (lf 774711505958748292) (lf 127007486189767) (lf 16712007864) (lf 117660629778496)) (node (lf 11879702695) (lf 123709085573321) (lf 3227925) (lf 11879702695)))) (node (node (node (lf 1089541) (lf 132503030833321) (lf 1761367) (lf 3408183)) (node (lf 46732801187861) (lf 136902151184537) (lf 6510321745) (lf 12080685108)) (node (lf 2214846487) (lf 11806208975238779568176) (lf 69826572574827) (lf 102264782405656)) (node (lf 127005875364007) (lf 1663051) (lf 140754603065534) (lf 136353669906516))) (node (node (lf 1630343) (lf 1396149973103861798) (lf 8120967253) (lf 3342661)) (node (lf 47832447049751) (lf 68723570860085) (lf 1892455) (lf 1089660)) (node (lf 35736342732825) (lf 1597507) (lf 131407411994799) (lf 139649252048936)) (node (lf 8560118009301034123400) (lf 14832738507) (lf 1157564758318907584) (lf 14630748250))) (node (node (lf 918828892453732484) (lf 35737953558553) (lf 68725718605909) (lf 3424615)) (node (lf 88520954929301) (lf 864795044787617948) (lf 128108608430249) (lf 15033491552)) (node (lf 1351717) (lf 918844288368394372) (lf 141303419363561) (lf 116560715481146)) (node (lf 15906218155) (lf 14966972619) (lf 3178765) (lf 139654083887216))) (node (node (lf 1319057) (lf 101717107974313) (lf 140202833862875) (lf 3539321)) (node (lf 120409073868947) (lf 140200686117047) (lf 7584194667) (lf 13422960712)) (node (lf 56628003282983) (lf 127008023109831) (lf 1024091) (lf 12885917760)) (node (lf 12819226795) (lf 8855446076609906966672) (lf 3162407) (lf 12819226795))))) (node (node (node (node (lf 9518817198302440767492) (lf 8781505959783715651750) (lf 1794263) (lf 3408169)) (node (lf 1234000593027235859) (lf 101717107875993) (lf 140202833862815) (lf 3441021)) (node (lf 6241394717) (lf 140200551866551) (lf 7584194605) (lf 14630920282)) (node (lf 88858040197222780681601030) (lf 5436416069) (lf 876635) (lf 123158724870216))) (node (node (lf 1122437) (lf 1482805) (lf 6510272597) (lf 3178813)) (node (lf 99516339658901) (lf 1531963) (lf 1153045214564942032) (lf 14227767301)) (node (lf 14966595743) (lf 141300197744829) (lf 69826572574799) (lf 123155503644696)) (node (lf 1384489) (lf 129206509461699) (lf 141304358969585) (lf 126458199326806))) (node (node (lf 7379454313395251101828) (lf 104465954168998) (lf 8120967241) (lf 3490135)) (node (lf 118208171548823) (lf 68723839311901) (lf 131407277777063) (lf 11275395112)) (node (lf 106113677893785) (lf 13624729795) (lf 9372026984762366017742) (lf 119858847760436)) (node (lf 129205167055019) (lf 14832738501) (lf 3219847) (lf 139653010145376))) (node (node (lf 1695889) (lf 35737953542185) (lf 123709890978005) (lf 3375473)) (node (lf 720660063086346376) (lf 35738356244511) (lf 1117024664621465800) (lf 1015815)) (node (lf 3020234789) (lf 56630687899719) (lf 9445818464106941382832) (lf 128655343566906)) (node (lf 15906349229) (lf 8781650092566125297862) (lf 3211535) (lf 15906349229)))) (node (node (node (lf 1204359) (lf 35737416605737) (lf 1794195) (lf 3211569)) (node (lf 10403111059) (lf 106115288703129) (lf 140202699612319) (lf 3441023)) (node (lf 10537361557) (lf 140200551833759) (lf 132507057873101) (lf 16107315312)) (node (lf 127004935774371) (lf 128107132035269) (lf 1711436585126035516) (lf 139651399532616))) (node (node (lf 1105927) (lf 103915996881045) (lf 6510272585) (lf 3408193)) (node (lf 7822122132367603810436) (lf 104466222637226) (lf 1153045214564843680) (lf 14630821978)) (node (lf 12819095703) (lf 141300197728417) (lf 140203907735787) (lf 98967321215016)) (node (lf 97318121824421) (lf 1053955576194228418) (lf 141304358904001) (lf 14362312790))) (node (node (lf 1679505) (lf 104465886920854) (lf 14832853147) (lf 3375461)) (node (lf 7895918115861830975622) (lf 106115557187765) (lf 1071984270166769830) (lf 12483354682)) (node (lf 8265006124671490523280) (lf 5167947843) (lf 9372026984762097385646) (lf 102266795671606)) (node (lf 3288703013) (lf 5436465223) (lf 3482023) (lf 15436054630))) (node (node (lf 1433759) (lf 66524279119913) (lf 123709890928797) (lf 3482023)) (node (lf 50029725442067) (lf 96114251527134608856825886) (lf 131407546245291) (lf 10201735192)) (node (lf 99517145063587) (lf 118210990497987) (lf 17181909224) (lf 139650460008506)) (node (lf 7449468967) (lf 62128917192777) (lf 3326223) (lf 7449468967)))) (node (node (node (lf 1597587) (lf 106114751783081) (lf 5704818709) (lf 3473717)) (node (lf 46732801122323) (lf 136901614280857) (lf 9371954918370892693662) (lf 1187973)) (node (lf 12684861589) (lf 9371806279240076607646) (lf 131957301805228) (lf 17046683665)) (node (lf 100617059360931) (lf 1044945627757707400) (lf 141304358756543) (lf 126458065109076))) (node (node (lf 1122439) (lf 103366241058964) (lf 5839069209) (lf 3547567)) (node (lf 47832447000599) (lf 1548349) (lf 23891640356) (lf 16107217008)) (node (lf 1318945) (lf 9445602264933595545760) (lf 140203907735727) (lf 119858042454056)) (node (lf 6789194545579406164104) (lf 7315628109) (lf 141303956119745) (lf 128657491050586))) (node (node (lf 1417373) (lf 31339772813337) (lf 1810525) (lf 3539301)) (node (lf 1253401) (lf 103916399665309) (lf 132506789404841) (lf 14362402902)) (node (lf 11476967587) (lf 97926090784102505085681668) (lf 1657386792662171696) (lf 139650191573046)) (node (lf 11879686315) (lf 14966989007) (lf 3178761) (lf 15704490090))) (node (node (lf 139273) (lf 66524816023577) (lf 1826911) (lf 3424633)) (node (lf 120409073885339) (lf 140200686117051) (lf 129758144315562) (lf 12482723857)) (node (lf 810742502000967812) (lf 127008023060679) (lf 140754200363192) (lf 119859653066816)) (node (lf 12819243183) (lf 123709085556937) (lf 3178789) (lf 12819243183)))) (node (node (node (lf 73733) (lf 132504104607913) (lf 1540282755446259734) (lf 3424567)) (node (lf 83418980732527781374738436) (lf 136901614182553) (lf 53332555735073) (lf 12214902838)) (node (lf 4228128799) (lf 11806208975238779568160) (lf 62129856929871) (lf 105563317338136)) (node (lf 6715398561535624495238) (lf 129206509478091) (lf 140754602934462) (lf 14228095060))) (node (node (lf 79791760533807327459983364) (lf 1396149973103861782) (lf 6510256153) (lf 3178833)) (node (lf 87421443301523) (lf 35738221977645) (lf 196819964190790) (lf 17046741118)) (node (lf 53330676293661) (lf 4765294659) (lf 140203773485263) (lf 100067638165556)) (node (lf 8560118009301034107016) (lf 15906480331) (lf 1157561459784024256) (lf 139652607492186))) (node (node (lf 647215) (lf 66524816023607) (lf 68725987057749) (lf 3457383)) (node (lf 84122774184073) (lf 864795044384964764) (lf 136905372803273) (lf 15436144742)) (node (lf 2751766563) (lf 954873085387358340) (lf 141303419347177) (lf 117660227125306)) (node (lf 11879686309) (lf 16040714443) (lf 3195149) (lf 16644014200))) (node (node (lf 1450129) (lf 101717107974297) (lf 123710025195679) (lf 3187075)) (node (lf 837756402579759250) (lf 140200686117039) (lf 68727060930667) (lf 14227767313)) (node (lf 56628540153895) (lf 7896134315035445444742) (lf 1024059) (lf 139650862661696)) (node (lf 16040452267) (lf 1761493) (lf 3227943) (lf 16040452267))))) (node (node (node (node (lf 1204357) (lf 1450033) (lf 1761475) (lf 3424553)) (node (lf 10134659219) (lf 136901614297257) (lf 140202699612375) (lf 3473789)) (node (lf 4093878293) (lf 140200551866543) (lf 68727060930605) (lf 15033573472)) (node (lf 88859811084653856798556166) (lf 128106595147973) (lf 876603) (lf 126457259802696))) (node (node (lf 1220741) (lf 1387141674337476644) (lf 5839167561) (lf 3277119)) (node (lf 117110136316053) (lf 105016045559963) (lf 1013431976714698912) (lf 14228168788)) (node (lf 10671579287) (lf 106115691389089) (lf 69826438324327) (lf 126454038577176)) (node (lf 10920724719606218145828) (lf 129207314800843) (lf 141304358969569) (lf 128657222615126))) (node (node (lf 9887797121271134814212) (lf 104465954168982) (lf 6510157849) (lf 3195229)) (node (lf 118209782161559) (lf 68723570810925) (lf 130857454854342) (lf 12080701492)) (node (lf 123708011454617) (lf 1630403) (lf 9372026984762366017710) (lf 123157382692916)) (node (lf 129205167022243) (lf 15906611405) (lf 3350935) (lf 128658296356966))) (node (node (lf 1302663) (lf 35737953542169) (lf 123709890977997) (lf 3408241)) (node (lf 828746454143238280) (lf 35738356211759) (lf 1117024664621465768) (lf 1106044)) (node (lf 3557105701) (lf 56630687883331) (lf 2039929) (lf 131953878499386)) (node (lf 3288719399) (lf 1712209) (lf 3244303) (lf 3288719399)))) (node (node (node (lf 1335431) (lf 62126769446957) (lf 981902380739608722) (lf 3375413)) (node (lf 1220629) (lf 136902151184565) (lf 140202699579599) (lf 1089543)) (node (lf 12684861595) (lf 7084410014100092207262) (lf 132507057873069) (lf 16644186232)) (node (lf 100617059377319) (lf 128106595131529) (lf 1720444884026638398) (lf 117661971955796))) (node (node (lf 73735) (lf 103366442524836) (lf 8120967255) (lf 3440961)) (node (lf 7822230220957683957892) (lf 104466222637210) (lf 1153045214430625952) (lf 15033475168)) (node (lf 14966579351) (lf 141300197630113) (lf 140203907735783) (lf 100066832859176)) (node (lf 128104984289447) (lf 1679437) (lf 141304358772929) (lf 139652339056726))) (node (node (lf 1286277) (lf 1515577) (lf 14967070875) (lf 3391845)) (node (lf 7896026202252887867526) (lf 106115557187757) (lf 130857387475110) (lf 12886007872)) (node (lf 1335331) (lf 5704818755) (lf 1974385) (lf 116560447045686)) (node (lf 4094042157) (lf 7449747535) (lf 3514795) (lf 139653412798566))) (node (node (lf 1695903) (lf 66524279119897) (lf 1008927827197264028) (lf 3252619)) (node (lf 50029859659795) (lf 106115691405495) (lf 130857723322570) (lf 11275477032)) (node (lf 99517413499043) (lf 127007083520195) (lf 140754200363192) (lf 109964048269376)) (node (lf 7449600047) (lf 101553310987325458780586000) (lf 3358995) (lf 7449600047)))) (node (node (node (lf 1597603) (lf 132503030849705) (lf 1531274456545656852) (lf 3522869)) (node (lf 29139004497941) (lf 106115288604825) (lf 9371950412022486253726) (lf 10201636888)) (node (lf 14832607389) (lf 1581121) (lf 1957999) (lf 17046839422)) (node (lf 127005338427555) (lf 1044949476249747592) (lf 140203773386943) (lf 128657088397396))) (node (node (lf 1237127) (lf 846777897163456660) (lf 8120885273) (lf 3391811)) (node (lf 30238650327059) (lf 35738222026805) (lf 23891312676) (lf 16644087928)) (node (lf 35736342749209) (lf 9445602264933327044768) (lf 140203773485287) (lf 128654135607336)) (node (lf 8560081976655523119240) (lf 14027432139) (lf 141303419248833) (lf 131956025983066))) (node (node (lf 1679517) (lf 66524279136309) (lf 53332555817045) (lf 3359079)) (node (lf 2214797335) (lf 106115557138605) (lf 136904835915977) (lf 14630469639)) (node (lf 11476983971) (lf 112713432342723) (lf 1657386792661942320) (lf 105565599039546)) (node (lf 11611234469) (lf 16040730831) (lf 3211529) (lf 139653681234026))) (node (node (lf 663569) (lf 66524279021593) (lf 123710025195735) (lf 3449251)) (node (lf 102815008776339) (lf 106115691372719) (lf 130857655943338) (lf 12483436602)) (node (lf 810742502202318980) (lf 127007486173379) (lf 1040509) (lf 123158187999296)) (node (lf 16040468655) (lf 132506252353737) (lf 3195173) (lf 16040468655)))) (node (node (node (lf 172037) (lf 7084346957107568115856) (lf 14967038151) (lf 3473719)) (node (lf 99516071190675) (lf 7084382990303170461848) (lf 141302345490653) (lf 12483338298)) (node (lf 4228112407) (lf 11806208975238779502624) (lf 69826572574823) (lf 116558433779736)) (node (lf 8486285992611741450374) (lf 120410282221763) (lf 1153061708313116862) (lf 139652204838996))) (node (node (lf 110512261243017) (lf 1396146674501730326) (lf 8120868937) (lf 3211601)) (node (lf 100615582834835) (lf 35738221977629) (lf 196819964190758) (lf 1105937)) (node (lf 53330676293657) (lf 1450199766641705027) (lf 140203773485231) (lf 102266661453876)) (node (lf 129205167038635) (lf 14027432133) (lf 3162371) (lf 128657893703776))) (node (node (lf 9961593105864873607174) (lf 31339772715033) (lf 68725718556749) (lf 3539303)) (node (lf 88520954912905) (lf 1564735) (lf 136905372803241) (lf 15704580202)) (node (lf 3020202019) (lf 954875284410613892) (lf 141303419347121) (lf 119859250413626)) (node (lf 15906250925) (lf 14966972615) (lf 3244301) (lf 139654620758136))) (node (node (lf 1712273) (lf 136901614297269) (lf 123710025162959) (lf 3219847)) (node (lf 981871590655615122) (lf 140200686117023) (lf 8389501035) (lf 14228267092)) (node (lf 56628003266595) (lf 8486466157489704943750) (lf 1040491) (lf 116561655005256)) (node (lf 12819226791) (lf 1794261) (lf 3309863) (lf 12819226791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6c3d584250f81 0x10ec21487a28f57 0x1e3c21787928f83 0x1eae3d587c18f82) (w 0x623f1c0a70465 0x13ba3f2c4070812 0x179402f47e78686 0x170c33f85e48fd3)) (q (w 0x60c3f5c00500be 0x123c3d547ed8302 0x1fc616682ae8fdf 0x19c43f9c68b0c31) (w 0xffc3d547f58476 0x19f42ed47f7880a 0x13d23fcc0470b7e 0x16fc00247fb8752))) (q (q (w 0x1ff628c84be8b7f 0x171602385c50bb9 0x14f403945e58bca 0x20063e287ff8a7e) (w 0x1f0a401c5770f85 0x1f12402c7b10af6 0x1cc29e88079006 0x4a438386db0406)) (q (w 0x160418387c49013 0xea41d287b100e6 0x562405c7070db6 0x16c03981e303fe) (w 0x6440280f5074e 0x13c427b83bd1016 0x1c1c15681291012 0x2002404c6af0db6)))) (q (q (q (w 0x2012400c7c30aee 0x16a404c80901f6 0x13c427b81e5077a 0x201407c88011017) (w 0x1b6c3578809021e 0xc2415948018e0e 0x202640187c51002 0x1cc406c3070565)) (q (w 0x1f0c2bd87b1074e 0x20243ff84f71002 0x1b6c38388030f8a 0x103420580189003) (w 0x140b487f89007 0x2026271856c8ff3 0x8a2407c3590f55 0x8ea408c5c90c22))) (q (q (w 0x2d411e481382fa 0x194e2e68652902b 0x1e1240bc6790966 0x200c4024785884e) (w 0x20040e386db0d5e 0xc2424885a29003 0x1976336865c9007 0x2e43f648058c3e)) (q (w 0x1a0c33948198176 0x1eaa40ec64f1037 0x1a2c301481f880a 0x12fc410c1a70cae) (w 0x944108817d02ce 0x20960e082b29047 0x209e3df85790f85 0x71c00c48019002))))) (q (q (q (q (w 0x16942cc48298752 0x20b610180729057 0x20be0c684d90995 0x20b2418c1c709ed) (w 0x169c2b843e187c2 0x20ce1a884b6905b 0x89a41ac68b0cad 0x135c26542bb8576)) (q (w 0x9fc124483786ea 0x206e40d86109073 0x17f241dc2830ae1 0x19dc33445fd8cde) (w 0x20d4338483d8cea 0x21063298614907f 0x190a421c2930ae5 0x184411546438d06))) (q (q (w 0x174430b48458d06 0x211e17a87f08c2f 0x1a02424c7f30c1d 0x14bc2cd484b8d06) (w 0x213e14c856e909b 0x91a2e6c5cd0c11 0x197425f460984fe 0x140425a48518cf2)) (q (w 0x210e271884290a7 0x174c42ac6710ad1 0x19d62e5867490af 0x216630c868b0c55) (w 0x180a42dc4dd0ad9 0x193a42ec23b0fe6 0x1a0c308485f8d06 0x218e147857090c3)))) (q (q (q (w 0x18b2165c6250595 0x9fc2b8462590c2 0x219e268856c90cb 0x131a434c1ff00e5) (w 0x15042cc486b86ea 0xaba437c48f10db 0x64c2644871860a 0x21ce17782468327)) (q (w 0xc4609881ff0621 0x182a303c6770c0d 0x195c261460b8ba2 0xaca2e9c8550ba6) (w 0x171c2f6485581f6 0xb3411745c780be 0x21d61b284bc8bdb 0x21de2f486610c4d))) (q (q (w 0x181243cc8350c99 0x14b4415487b8d06 0x21fe14a857090fb 0x18442e486730ad1) (w 0x220e1b884229103 0x62c124447f88fe 0x221e0c481b8910b 0x131a43dc87b0c21)) (q (w 0x51c074488986e6 0xbec2ce488b852e 0xbf429a85a0911b 0x223e29885648b43) (w 0x9121e2c3c506bd 0x65c26448918502 0xee41af45318a62 0x210425a48938686)))))) (q (q (q (q (q (w 0x16fe2e085be912b 0x1c4a2e0c3510965 0x226638588978af2 0x17022edc5db008d) (w 0xba4190489b89f6 0x179402f41398272 0x170e33f85c28bcb 0x8f244ec17d0985)) (q (w 0x156244fc0b505c2 0x9fc11748a187da 0x172c32884b49147 0x17462e886328b97) (w 0x19cc2e4864f0969 0x18ce20680fc8b93 0x1c3a327c2110aa9 0x34c43288a58852))) (q (q (w 0x1c0403086c1010e 0x22a62148700914f 0x2194068829501d5 0x1b0445388a90e1e) (w 0x34603d807900c2 0x166c15985370395 0xb8438487170dee 0x8f40be82df05d6)) (q (w 0x229e031804b047e 0xd8c37d835f0725 0x173c322841d084e 0x1bbc37c88a70c42) (w 0x3ac127829d0536 0x4c00a8087011a 0x13434a86f301a6 0x1ec03c80610d82)))) (q (q (q (w 0x2c437f870100fe 0xa2405780ea883b 0x12434a841d017e 0x1bb220ec07b00f2) (w 0x1c0420e85cf8856 0x1bfc23a849f01a2 0x34637f8701114a 0x34420ec4250e0d)) (q (w 0x1c02068c7010dfe 0x173a20ec6ff083a 0xdfc1c945cf852a 0xd7c21386fb09ae) (w 0x194360804d0d2a 0x1bfc380807f00f2 0x39405780150ada 0x127c2e7842b0dda))) (q (q (w 0x1e40248695083a 0x34438086ff00f6 0x10762bb871281a3 0x15c22e7c5770e2d) (w 0x127c23940d181a2 0x2294026804901a2 0x12fa068c6ff0e02 0x11dc238449f8302)) (q (w 0x344026804908e6 0x11c6047841681a3 0x20ca20ac415096d 0x11de0b382271082) (w 0x1872310c6770cb5 0x5f425f461d8cee 0x196e27186ef0c8b 0x1e41ba84d7072d))))) (q (q (q (q (w 0x10e437d483380fe 0x229e0b384b4914b 0xa8615080a70545 0x1bea151c5170b35) (w 0x59c11348a9888e 0x22b605380ea9157 0x1992457c5010e19 0x14b42b148b18d16)) (q (w 0x158e2bc84f90e16 0x1c12459c57d0ded 0x344389857b07fe 0x22d6182859a81a3) (w 0x1c4c45bc57b0e09 0x22de23288b69173 0x22b245dc5010b19 0x22f603d8079052a))) (q (q (w 0x11ba45fc4310e0d 0x22dc389446f87fe 0x230627d84b4916f 0x8ea2f3c5e700bd) (w 0x103a40cc23d1032 0x19aa461c013002e 0x101445c48c58cda 0x170628085c0918f)) (q (w 0x188a464c5010aa5 0x215c30c46238c6a 0x215e46387008c6b 0x11cc25685a70b9d) (w 0x1fc03d8049009a 0x232e2d48570918f 0x231a328c6770ca1 0x22e41ff871301a2)))) (q (q (q (w 0x231e10885589173 0x89a466c3050499 0x1eaa0b1c163057a 0x21e425948cf8836) (w 0xd0c1d64879897a 0x234e1b2887891a3 0x178a46ac841044d 0xd241d645e38cfa)) (q (w 0x1b8c03943ad88a6 0x59c46a88a691af 0xc34248859c91ab 0x236e26f856c91b3) (w 0x23763ac84390ec1 0x237e10b85350ac9 0x238629a83070b35 0x1ed2434c03910d1))) (q (q (w 0x16942b648e38b12 0x239e170823a91cb 0x30c12348e984b2 0x45405642f985f2) (w 0x154a475c233045e 0x13f61f6851909fa 0x91c12485950621 0x48c12343118846)) (q (w 0x15c2088c1110296 0x444074838b0622 0x912088c289018e 0x1e7a188c32b064a) (w 0x23b63ce838b8aee 0x20a415948ef8b52 0x1ffa414c453081a 0x1d6c3cb882901f2))))))) (q (q (q (q (q (q (w 0x15f42bc84550f22 0x1bfc353858d0af6 0x16428948298da6 0x43c40545118a22) (w 0x1e72289c2b3055a 0x4bc03948f18aee 0x23ce2cd859d07c6 0x1f9636986a70fc9)) (q (w 0x23d616682d1015d 0xfcc1cb81af0662 0x64075807306d6 0x2fc01f82f9028e) (w 0x10cc21b877f0e3e 0x159c3f2878f0f56 0x21cc36986ff0d4e 0xa04122818b031e))) (q (q (w 0xbe62d488f2835f 0x16d43f2c4e30ae9 0x22c6458865691e7 0x6bc3cd82f911d9) (w 0xa044398245031e 0xe4a0d7c6ff0da6 0x15e43ce428187ce 0xfc44542f98f2e)) (q (w 0x1eac21b871f07cf 0xa0247bc79b0f1e 0x23e61a5828186c6 0x1e4247dc57b0f21) (w 0x168a47ec57b080a 0x1e443ff88ff890e 0x1bfc2bc857b0f2e 0x200e3ce88030da6)))) (q (q (q (w 0x1ffc3c885850f2d 0x166c2ce8491090e 0x87610e87988fff 0x1e72480c4e30ae5) (w 0x71c15648fd91fa 0x2416280879c9207 0xbb247ec8fd0f1d 0x1484291805f10ee)) (q (w 0x241e0bc823e90ef 0x106c2d485af0f55 0x21c47a490991fa 0x242648488ec91eb) (w 0xab2485c03f01d1 0x5540ba490d82ae 0x243e27187aa82eb 0x51c07588f50669))) (q (q (w 0xfc47e86a7119e 0x1f9447b89090fca 0x23d648488fd0836 0x24243f284370f35) (w 0x23d647e88f50e3e 0x8ea31cc67f0c71 0x183410981e903ce 0xfac02385dd0cfe)) (q (w 0x15542a982c9058e 0x200c28b85911052 0x16bc3ce87930a02 0xc5c0d286fd0d4a) (w 0x19ac33986830d02 0x1a2c30c86790cda 0xa2c3a185690ce2 0xa643cd81af0e9e))))) (q (q (q (q (w 0x1e3c47a88ed049e 0x1e642d688ec834b 0xa5c38f8437034a 0x69647a82990f36) (w 0x1b4c37f87ff0f1d 0x162e1800483d3 0x694476843703d1 0xa643cd82970e3e)) (q (w 0x1bfc3ff41a591ea 0x1e741c588ef0da6 0x19941c2855283d3 0x21e425e86570d16) (w 0x1e74280859b0a2e 0x1e543cc838b06ca 0x6943bf84d909be 0x23bc3ce81e90f1e))) (q (q (w 0x7a4477884e83d3 0x84e22c879083d3 0x1dfc2d784450f25 0xe2c0f4879b034a) (w 0x112c38f42c78f3a 0x7b411d42c9852e 0x120c2ce41ef83de 0x85403984450f26)) (q (w 0x1fc419983350242 0x1dfc36986ff059a 0x7a43cd82c7034a 0xe2e296859a870b) (w 0x1e6c0d284450efd 0x12042ce444b83d2 0x2d448381b48b87 0x89c38f804302b6)))) (q (q (q (w 0xccc19b82b5028e 0x10e36986ff0d4e 0x87415189050aa9 0x170c3c78043040e) (w 0x19ac30c844b0f26 0x1a0c336868b0c22 0x15a433986790ce2 0x6941c2874304ae)) (q (w 0x6bc3a781e90f36 0x6943bf82c9058e 0x10e3cf81e90f36 0x10a0d2c5e300bd) (w 0x16a021c79d0aee 0xaba0d7c50d0a1e 0x19dc30941e98256 0x87601f80ea840f))) (q (q (w 0x23b2151c2551029 0xf92021c04305ea 0x14e427742c7874e 0x16416e42c9874e) (w 0xe1608b8473066f 0x112e09f82670639 0x23422eec02b1125 0xa40b945e38772)) (q (w 0xd86015836082e7 0xd7a1adc02b06b5 0xe40cf435f8056 0x68e01c81a2833f) (w 0x5da0a5c07b0295 0x1f411141778052 0x34e01b80d28447 0x6820cec0390339)))))) (q (q (q (q (q (w 0xdc06741a18072 0x33601b80cc819f 0x5321f0c03b07c1 0xd4020414d80f6) (w 0x52603d81488083 0x88210fc07d043d 0x9c057422180fa 0x2b601380ac815f)) (q (w 0xfe2055c0270155 0x1fc1fd43f980fe 0x11601a804487f7 0xdf21aec02b06b9) (w 0xec1bf437d8076 0xf1601583c486ff 0x5d2306c28f0bd9 0x7401e417583ae))) (q (q (w 0xf603b83ee803b 0x6121aac02306a9 0xc40c341858062 0x5ae010816a830f) (w 0x168200fc01f0139 0xa74485409d8b5a 0x168614e87e487df 0x21da308c0310fd9)) (q (w 0x178402346138a3e 0x11e2ef80468bc3 0x17a2efc5e900bd 0x17bc042405f8bd6) (w 0x2162f880848bd3 0x17a219fc637067d 0x1a0c04245e98d16 0xcfe341833e810b)))) (q (q (q (w 0x17da2f5c67d0bf5 0x19fc32345ef8cfe 0x176633785d88be3 0x17e22f9c66f0be5) (w 0x19842f045f78cde 0x177e33085de8bc3 0x180202fc64b00bd 0xdc00c45f98c52)) (q (w 0x1ae0358018806f 0x62016c02d0031 0xe400c4035806a 0xee01d80188073) (w 0x62033c0670031 0x1afc00c406980d2 0x180636080188bf7 0x6230cc6d90031))) (q (q (w 0x1b1400c46298d9a 0x191e36e80188c6f 0x62325c6c30031 0x1b4400c46578d8e) (w 0x199636f80188cc3 0x62335c6eb0031 0x1b6c00c466d8dc6 0x19de37380188cdf)) (q (w 0x6233ec6c90031 0x1b4c00c467f8d9e 0x1a0e36a80188d03 0x1ca00cc6e10031) (w 0x3c039400d801a 0x460088072801f 0x72039c69100e5 0x10200ec075005e))))) (q (q (q (q (w 0x94022402f804a 0x11601481748083 0xd2016c68f0059 0x1a4c2fd4035804a) (w 0x5d634a860080eb 0x1862039c69500e5 0x1a7c31445fb8d5a 0x186634c86368c03)) (q (w 0x192a314c6b10c8d 0x1a6c32b46378d2e 0x192e35186608c8f 0x19aa32bc6b30cc9) (w 0x1adc33646618d7a 0x19ae357866e8ccb 0x19f2336c6bb0ced 0x1a8433f466f8d3a))) (q (q (w 0x19f635386808cef 0x6233fc6a90d05 0x10c400e40198d6a 0x6a612c817d0352) (w 0x5f411d88590635 0xc8a340c2e104b2 0x13da341c13f04e2 0x22aa0edc4ef03b6)) (q (w 0x135c2b9468b84ca 0x8c40f081728d23 0x59c15d46958466 0x13bc0ed85148d4b) (w 0xec01c84ce83b7 0x17ec22c866a8d5b 0x19ac217867e8d77 0x1b062be875e8d7f)))) (q (q (q (w 0x18424946c38af6 0x2d43a846c580ca 0x1a9439e46c78e46 0x10603c80408d4b) (w 0x1db2364c12f01a5 0x1b3e2be86cd8aee 0x1b4603580670929 0x1b4e01480270465)) (q (w 0x1b5628084ff0fa1 0x1b6625984ff0fad 0x15ec36dc5790f69 0x15f42bc87648dbb) (w 0x1b860cb84ce8dbf 0x1b8e0fe820102b1 0x195a373c12b01fd 0x15e43d346eb8af2))) (q (q (w 0xfac1f485e48dfb 0x17960e3851287d7 0x1d0e1ea83df072d 0x1e6e24784910021) (w 0x15c2345c2b70d15 0x84434047ed8536 0x3400785fa8d03 0x15b2382c7050022)) (q (w 0xa242b847ff89ae 0x1094216877e9007 0x1dfc3c287928eff 0x1e1610886828eff) (w 0xc6a414c0c7048d 0x2104115484f8422 0x2126424868a90ef 0xe2440c881044d)))))))) (q (q (q (q (q (q (q (w 0x8a2449c011001a 0x22ae04c844b0c4a 0x7ae0f581ed034d 0x7220f6c2b71155) (w 0x160c3f048ab82ae 0x23be269886a91a3 0x234646882a50d9d 0x199247ac0c701cd)) (q (w 0x3c30c48f7801e 0x118c2f0864891fb 0x84e22e82128bc3 0x34008800f0c8d) (w 0x4fc18e46498de2 0x1fd42b449058572 0x18d411e490782fa 0x7e2f9801e8c6b))) (q (q (w 0xfaa0f6c26703d9 0x4fc190407780ee 0x13442b943eb84e2 0x242615b884e8be7) (w 0x72488c3a307f1 0x1fc256401d8baa 0x344257491380f6 0x346489807b00fe)) (q (w 0x20ea460c1671181 0x206c11449138b6a 0x9c01584189037 0x245e0a380ea922b) (w 0x24660078011006d 0x8a248dc5690fb9 0x16a43f640918122 0x247e2a085a2923b)))) (q (q (q (w 0x912490c28d0bd9 0x5843fc492384fe 0x3c006866a8ff3 0x20043b049258e0e) (w 0xc1415649278afa 0x24ae42f86669253 0x146c259892d8c9e 0x24c60b385ca925f)) (q (w 0x24ce2a9883d0ad1 0x8fc11d811f0c25 0xb0441a87f3097e 0x229c46a817d0c9a) (w 0xabc0ec82b28c27 0x2046408861a91ab 0x1faa49ac34106fd 0xe623f5c36706d2))) (q (q (w 0x29c118493789ba 0x5a60b484b49273 0xb0e28582c30b19 0x1a7a285c43d0d4d) (w 0x15dc35e493b8afa 0x186423b86a2927b 0x2400384df09ba 0x109435444778016)) (q (w 0x16a42ce493f8d5e 0x135c1be494185ea 0x251626484cf1287 0xc6a4a3c5370b35) (w 0x59c10885cb0c5e 0x252e2be866c9293 0x23d24a6c5a71279 0x69a4a7c027004a))))) (q (q (q (q (w 0xa742b849518422 0x6f40f9822292a7 0x14401280290372 0x39c062814a92ab) (w 0x13c013802501d6 0x25662bb866c92af 0x25762d3895b8d7a 0x19fa431c5b510c5)) (q (w 0x17242b4495f929e 0x19b24b0c1670b93 0xfdc1cc49638582 0x24003895892cb) (w 0x15a433249678016 0x25ae175823a92d3 0x9406b80e50d2d 0x35e09a80b1004e))) (q (q (w 0x19b44b6c57b0bf5 0x25c62bd866c92df 0x15524b9c47b0b39 0x1a5a0f7c20b03de) (w 0x35c18e497581c6 0x7de0fb822081af 0x2400385790cd9 0x14f44bbc6b30016)) (q (w 0x1b4c34d497980e6 0x2146428856892f7 0x25da4bec17d04c2 0x38a4bbc9790a7e) (w 0x38e01380250536 0x1aa407184310c6d 0x124409781250d5e 0x1c2d4859d090a)))) (q (q (q (w 0x38e17f800b0012 0xbfc2d784850b39 0x1afa4bcc977024b 0x1c07186650836) (w 0x1672071c00b0012 0x25e4071441b891a 0x10144b640e392ee 0x38c4bbc67f0cda)) (q (w 0x38e0058009000e 0xbd434fc94b0d3d 0x24003800b0b46 0x24ee17a893a9297) (w 0x166a4a5c0e31295 0x188c11f49798b52 0x2606071859a92ff 0x10dc196832b12e9))) (q (q (w 0x113c35486c9055e 0x18040138025090e 0x25e433289810afa 0x24005866d01c6) (w 0x19b44b6894b000e 0x24ec00380090016 0x2c00480070cda 0x11741ff867c81c7)) (q (w 0x1b260058009000e 0x245e0138025122d 0x24ee015802512c9 0x1af24a5c297122d) (w 0x133a071c0e312ce 0x13742ba4975833a 0x11bc48a49798b66 0x1a8a029c04f00a6)))))) (q (q (q (q (q (w 0x11dc27180190b82 0x1c2b8856d053e 0x944112800b0012 0x38c35082c10d3a) (w 0x1ad426e893a853f 0x1c220864b1176 0xa7a237c00b0012 0x1854329866d129a)) (q (w 0x3540058009000e 0x258a14fc3fd0d4e 0x11de0058009000e 0x94423b829f0451) (w 0x26434e80e30d42 0x25b214fc3fd0d4e 0x1aa4215867d07fe 0x24005866d053e))) (q (q (w 0x10c4357429f800e 0x7f4159493b853e 0x142a4a6c6e700e6 0x19fc14f86af07fa) (w 0x1c00580091276 0x1c36486ba853f 0x142e357800b0012 0x2c004800712e1)) (q (w 0x1ace2c286b28d77 0x1c35d83ff0bf5 0x1a9a35dc00b0012 0xa7c33286bb0886) (w 0xa7e00380090016 0x2592364c4d90ae5 0xae015802509c2 0x7f4039853d0395)))) (q (q (q (w 0x1c21486649277 0x1aec353800b0012 0x14fc184807292c7 0x11ec2cc859d0a7a) (w 0x15ec30086570bf6 0x1c336857d0af2 0x1af42d3800b0012 0x20324b1c96312ce)) (q (w 0x195c300880d838a 0x1cc2fd85850b12 0x120c242847b0dce 0x13c0058009000e) (w 0x121423d894c92cb 0x16742cd86010906 0x2400382df05c2 0x1a8434e804f0016))) (q (q (w 0x80c189494d81c6 0x25c60fc84f092cf 0x2c004896312ed 0x24ec2d14963800e) (w 0xb7c1708601055a 0x1440058009000e 0x24ee07186a10d3a 0x21f4317884f0031)) (q (w 0x15e411e86570c3a 0x24003829d0c32 0x1a5c34e82510016 0x38c35082c1053e) (w 0x213c31a8664909f 0x1c4ab80e50162 0x9c012800b0012 0xa7c34b869d04a2))))) (q (q (q (q (w 0x24ec07186a112c6 0x24003866d05ba 0x52c11280510016 0x18d60718963009e) (w 0x1624300880d0d65 0x123c039804f0dce 0x2431a84870bf6 0x19b449e80070016)) (q (w 0x18d60058009000e 0x14402782dd055d 0x2409082250d3e 0x48c07180070016) (w 0x314012802701ca 0x13e31a829f0d2e 0x24fa028c52d0b79 0x19f2027c04f12c6))) (q (q (w 0x24027829f8d76 0xc6a027c0070016 0xaf411381cd839a 0x18d62d88866857b) (w 0x5f410886b10d6a 0xa4c15a86190636 0x1c0148233046a 0x1a74013800b0012)) (q (w 0x13c34d80e30d42 0x8d415a80d68d3f 0x38c35080270052 0x1a7411e804f0d36) (w 0x1a8c22086a681af 0x1ac433f883707fa 0x186431b817d016a 0xa41198293052a)))) (q (q (q (w 0x9c0058009000e 0x5e411e804f0d36 0x19d44b4869d0476 0x2400380d70c5e) (w 0x137432540d78016 0xff435483650ada 0x1c00488670c52 0x36420b46a38016)) (q (w 0x17141a984b3076a 0x130c25f83d10fd2 0x366349868f0036 0x130c06c86a30cf9) (w 0x1a7c2d888670c52 0x4fc09d86b50d5e 0x824108820d026e 0x186431b831d0636))) (q (q (w 0x8d41498295056a 0x19ec2b486b70466 0x217c321865d0c5e 0x186c30f861d0c46) (w 0x24003802901ae 0x38c35080270016 0x1b4a06bc04f0d36 0x366027869b049e)) (q (w 0x169c4a640d781ae 0x38c35082eb0d7a 0x253435e41378d3a 0x1a7407186a105d6) (w 0xf343f4413b81ae 0x117c10784bd0b8a 0x24cc2aa862908c2 0x245428b85370d4e))))))) (q (q (q (q (q (q (w 0x15e422a85a30cae 0x1a3c00d858d12ca 0xba417382df0d26 0x38c35082eb0d7a) (w 0x8d415a88c50d3a 0x13c34d80270052 0x19cc42586790cba 0x4dc33280d90ad2)) (q (w 0x14040058009000e 0x4ec2d5866d0032 0x1af4003800b0012 0x1a8434e80d705d6) (w 0x1144279401b81c6 0x122c039880d038a 0x17ec29685a3091a 0x15ec27c86b50cae))) (q (q (w 0x1c2c688bb0af2 0x1ce15a800b0012 0x1adc14a843d0c6d 0x36434286750ad2) (w 0x14c35386af0466 0x2c00480270052 0x6c027869b000e 0x8d4336850b00e6)) (q (w 0xbac30086bd0036 0xa406b82df05c2 0x9c0058009000e 0x1a6c07186a10d3a) (w 0x252c34b401b809e 0x1c35486bf086e 0x67a014c00b0012 0x524256404f83fe)))) (q (q (q (w 0x35e18285a280e7 0x167206cc0c710e5 0x6a071c5a30ab6 0x12840294137929e) (w 0x9440180eb122a 0x256a029c01b004e 0x2c00480070b52 0x67c10089708277)) (q (w 0x105e42088a68413 0x2112228c2df0b39 0x5940d3445582ce 0x13540c94165841a) (w 0x128609380cc841b 0xa7a26ac3cf0079 0xa7e0058009000e 0x1a1423b846f0cd9))) (q (q (w 0x12dc209822b040e 0x18dc350809910ee 0x2400382890506 0x59c14f801b0016) (w 0x1c4ae857088df 0x1a5a23bc00b0012 0x1c220842712be 0x13ce00d800b0012)) (q (w 0x4da237c46f08ed 0x109434b867f0512 0x2c0048007087a 0x4ec2ba44778036) (w 0x192c01584e312aa 0x11bc34c828709e6 0x2400384770d5e 0x4ee14f801b0016))))) (q (q (q (q (w 0x19cc42f841508a9 0xa1430c81670ad2 0x6c214867f129e 0x199414f84430d2e) (w 0x2c00480070276 0x1a5c47a80288277 0x9b413786770d32 0x2c004800704d2)) (q (w 0x93c00d8027004a 0x1a644798676804b 0x9ac133864b0d5e 0x1a9c31b84f308ee) (w 0x2400383fd026e 0x9435b824f0016 0x19dc48986ae804f 0x2400382670862))) (q (q (w 0x9435b801b0016 0x2552013c0270d52 0x99434c802b09c6 0x192c35789170d42) (w 0x14c35384f308ee 0x9435b80270d2e 0x24003813b049e 0x9e4bd80258016)) (q (w 0x10dc33e83fd0cfd 0x9f433286370886 0x9434d802704fe 0x6c0058009000e) (w 0x2626f8574800f 0x2e0bd81eb097d 0x6e1a9834f0ff1 0x19aa012c2c10b19)))) (q (q (q (w 0x133a013c67d0876 0x95c44040298a6e 0x14e0eb81c88057 0x184a09bc3b90755) (w 0x1c405413b84a6 0x16e003805a82f7 0x6ba0f5c00711d5 0x1c28941af800e)) (q (w 0xa1600386ac84cf 0xe201dc0070075 0x1c0354039800e 0xde003803680d7) (w 0x1b42033c00700cd 0x1c034429f800e 0xee600385e480d3 0x246220ac0071125))) (q (q (w 0x204c3d24007800e 0x5f405a872688ab 0x115622a823b047a 0x914124812d0199) (w 0x11de128823a88df 0x3c008800d0c6d 0x8425c44f38dda 0xe8427a40238046)) (q (w 0x1dac47387528973 0x44337450b8ef6 0x144e379800f001a 0x15d62a182fd0b35) (w 0x179624882ff0b39 0x45e1e3811700b5 0x8442b4883d0aa9 0x18062e386628bf7)))))) (q (q (q (q (q (w 0x16a309c1e500b5 0x8bc30dc2d305aa 0x8bc08a86128c6f 0x71c27a46138466) (w 0x92402782468cdf 0x59c44a868a809f 0x5cc0d683308493 0xab415781570216)) (q (w 0xbbc13c8237048a 0x4343f841ad80aa 0x13ba0d6c2ef035a 0xe62347c37f068a) (w 0x34a349c397126a 0x1a5e07580e9010e 0x196a34cc0d1117d 0x13a4379864f1162))) (q (q (w 0xa4c13f86f90dde 0x196e384854f051e 0x158e03f807d0ac5 0x12d234dc2c10451) (w 0x3ec158469d89fe 0x9340d882468d3f 0x8cc04381ea8d43 0x1a9e10883228d47)) (q (w 0x1a12354c0ad0469 0x55c15946ad9262 0x10a442b46af8626 0x1ac606885a70e1e) (w 0x141e283820f0aa9 0x2ba359c2890ae5 0x12407580e9010e 0x173a35ac07b00f2)))) (q (q (q (w 0x1bfa2e7c7130d62 0x5d2358c5cf116e 0x100c20083ab1062 0x1ade032804d07fe) (w 0x129c44b85910e16 0x173c37f807f00f6 0x107438b80d10d62 0x8a405386f081a3)) (q (w 0x34445945cf811e 0x10f438340d18e26 0x5d2358c6ff01a2 0x1bda0bac40d0816) (w 0xae615a82b91206 0x12fc32f862312d5 0x176a311c25902fa 0x9cc2b446bb8a0a))) (q (q (w 0x1b460a981728d7b 0x12d415a815b045d 0x1b9e1ff87048da7 0xd6a3fcc2890199) (w 0x1c1a1adc4190802 0x1c02405c0d10892 0x1c3c41988378862 0x202e06887071016)) (q (w 0x2242419c4490e1d 0x202c454483d85f6 0x14aa405c0d10e0e 0x54425a46018c02) (w 0x34422387069083 0x6c60d8856c908b 0x1bfc1ad84030155 0x6dc27186fb06a2))))) (q (q (q (q (w 0x1f403c8049009a 0x22ca024c5710362 0x15c2055c15b0c1a 0x17441f541b18526) (w 0x130c2cd865f05be 0xe4c32d83630a2e 0x5f442286fb0732 0x8442b8827f0de6)) (q (w 0x2ac37c81b10dde 0x344383807f00f2 0x1404259834b10a6 0x1c5c40587090e26) (w 0x12437740ab883a 0x22e40558649114e 0x354031806100ca 0x1404259885302b6))) (q (q (w 0x34438388330e26 0x1c5c2d488328093 0x1240688707083a 0x1bc420481ea8157) (w 0x15ac27186ef02ce 0x1bfc21c86fb0732 0x1c1c03f807907fa 0xd2c0ad80d501a2)) (q (w 0x153c05585bd106e 0x140442984b30092 0x12606887070e26 0x16b4055c2f50b35) (w 0x20ca0d8c52d01ab 0xff41ff86c510fa 0x1ac444c80d10e0e 0x107438b80490e1a)))) (q (q (q (w 0x116437386fe8093 0x18c030806508ba 0x13c20dbc0d10e0e 0x5d40e382b90b26) (w 0x1634385857b0e0a 0x18403281b70af2 0x1be42be86f700c6 0x6dc01242b98b52)) (q (w 0x145428082b8836f 0x112438785a50e1a 0x1c1c025804d0e26 0x1a1c20e871701a2) (w 0x4ea024c0490ca6 0x158c386413b8a02 0xae620e87170a02 0xd6e37f83fd0e01))) (q (q (w 0x344383843d0d32 0x29c10e40498092 0x62c12244498522 0x100c1fe80d288b3) (w 0x10bc1ad456381ca 0x1c3c06887070876 0x196e0e384f086b7 0x1ec03c80610ac5)) (q (w 0x1a660aa81728ac7 0x1c4a358c8ab09e1 0x107438b85a5115e 0xae438946c586b6) (w 0x21fc37642b98d8a 0x92362c35b0092 0x1be437786ad8d5a 0x1ad422e829b053a))))))))) (q (q (q (q (q (q (q (q (w 0x1bb406887070dfe 0x1b1432482b90092 0xd6c032806300c2 0x105c2e746e78e26) (w 0x93c14e82c10dde 0x1fb42b885630df2 0x12437686e71006 0x192438982b906b6)) (q (w 0x19403180610d8a 0x158e49886ee882f 0x1ad4012829d0d0a 0x18c03080650c92) (w 0x1be415c80490dda 0x1c1c37f845d0b52 0xd6c20b871301a2 0x1a3a2e7c41d0e2e))) (q (q (w 0x1c2c1a583930842 0x135c38485190966 0x228432786fb0a2e 0x344383807f00ca) (w 0x12c02685150572 0x15cc03d807901d2 0x84402486ed052a 0x16a437c85a50e1a)) (q (w 0xd6c20e8717082e 0x212c36988ba80f7 0x117415c807b0cce 0xa5406887070dfe) (w 0x169438680490dda 0x107438b84170e26 0x5d203dc35b0b9e 0x1c1411784f102aa)))) (q (q (q (w 0x15ec15a870b0a2e 0x199c45d85790c9e 0x1ec329885f0d0e 0xae4031806100ca) (w 0x1342d285150e1a 0x11742d486f90096 0x1c4c06887070dfe 0xa5420e8717082e)) (q (w 0x124376835b0b9e 0x1bbc27188a480f7 0x173c14a857300f6 0x1bb406887070dfe) (w 0x6da03dc35b0092 0x16a437c87130572 0x192420e8717082e 0x1bb41ad807b117a))) (q (q (w 0x19403180610092 0x6d435b86b080ff 0x154c0ad870b0a2e 0x1c241f684b509fa) (w 0x15cc27184d90df6 0x1f403c8063053a 0x12437680d10e0e 0x12c02685150572)) (q (w 0x105c38985a50e1a 0xd6c03d841d0e2e 0x1a1c46286850ca2 0x1fc342856300fe) (w 0xae403d88bd0c92 0x19402486ed06b6 0x197a024c06300c2 0xa44119404b92fe))))) (q (q (q (q (w 0x4c027404d814e 0x912030c1eb0d46 0xd241d54063860a 0x1e6128822680cb) (w 0x10943d6407b8582 0x1fe007841480fb 0xa12068c04910d1 0x1240068011001e)) (q (w 0x6de04684a082eb 0x19da15cc88902e9 0x124007800d0022 0xd6e2be875a8693) (w 0x3c00680110c51 0x55402944158092 0x105e0fc88aa80a7 0x25820b1c26502c5))) (q (q (w 0xcc3f5441d84da 0x6e010801a8943 0x151a010c2651291 0x24ba27ec54500e2) (w 0xdc126454589f6 0x3c00685130072 0x151e02484910f36 0x80403fc04900fd)) (q (w 0x158e01f81bc8403 0xd7a2e7c5a70b31 0x1a3e1ca8397077e 0x3433646b186fe) (w 0x1ad6024800f0022 0x152235bc8111029 0x16143dd46c58406 0x1b9e2c487ba8da7)))) (q (q (q (w 0x1662376c53f0b35 0x1bc624786ef8a7a 0x2422379c30b0dd9 0x67a37bc68b0c4a) (w 0x1be614382b302ae 0x1ec237dc18f0489 0x1bfe109879308b6 0x1e024800d000d)) (q (w 0x1cfc12d82e11209 0x1c063a0873d0e32 0x11ca382c5010ecd 0x4b4187447380aa) (w 0x1a96352872e8e0f 0x1bd43a686cb0275 0x1b2e3b387310ec6 0xf1237ac35111a5))) (q (q (w 0xbc49b83970682 0x25e4252829b0532 0x1c2602484dd07ee 0x1322385c5770e95) (w 0xd4443c419b8336 0x1c3e0c681b88e1b 0x19a389c3f90949 0x3240334717817a)) (q (w 0x1c6629985988193 0x692397c1470959 0x1d2239ec5db03de 0x6040b547418afa) (w 0x3d4158479b82fa 0x1fb62a185a28fd7 0xe9600b83a50395 0x200e1ec83450755)))))) (q (q (q (q (q (w 0x2614c85b30011 0x202e3b385890f6d 0x2062408c4250f41 0x7f40e4481984ba) (w 0x1f6a0e4c4f509de 0x1eea419c7d90aee 0x1ef241bc5770b02 0x211641b87e10af6)) (q (w 0x213e33685770cc1 0x211420688578816 0x21a6175858e90cf 0x8bc0ad885d034d) (w 0xa5418d82b502fa 0x217610883eb0e52 0x124235846d00b5 0x41c0d282ca88d7))) (q (q (w 0xf4408f81cf0632 0x2c0d382270456 0x12fc261823b047e 0x20d43f9860b0c2e) (w 0x59c25b864d0caa 0x7a2005c25302fa 0x4447e41078262 0x12430d411f8092)) (q (w 0x7a62d8885a839f 0x48c21183890959 0x1664101830f0e0e 0xfe2165c4810b86) (w 0xf0625484ad0782 0xfe62cd82010499 0x124245848d11ad 0x12400888f688db)))) (q (q (q (w 0x8cc0b680368953 0x170e20084030b63 0x44007803b0999 0x1336024807f001a) (w 0x16a0bdc04902f5 0x1241f0405b8092 0xbe024802e87c3 0x99a0d7c049035d)) (q (w 0x12408842678092 0x4602480108223 0x3a006c0490019 0x1241dc400f8092) (w 0x186e02486368773 0x45a309c0490c25 0x74c0e640498092 0x736241891e822f))) (q (q (w 0xa8611782a10469 0x145231bc57b0f41 0x13c40f28877877a 0xb3c02d48799062) (w 0x150c2cd42cf85a2 0x4d609a831c85a3 0x8ba0e1c1c3001d 0x8441f5488182da)) (q (w 0x224626e88e49113 0x16162c385850ebd 0x224e27182870ae5 0x89e18d8625044d) (w 0xc6e205840d0c51 0xb5e16c82d700b5 0x1a16cc0a50461 0x1896470859b0a66))))) (q (q (q (q (w 0x1a314c173046d 0x88244ac5410a86 0x9ec37d41dd83ba 0x226629e85a2912f) (w 0x1c18582010b45 0x34007867e914b 0x17dc02348a98022 0x15840ef821e8bef)) (q (w 0x80c00741df8aca 0x198210fc3e30262 0x80c2b0c00d0022 0x133a2b2c13107c6) (w 0x87c2b2437986f2 0x22ae10a81b48acb 0x22be46084fb1259 0x168a11bc171046d))) (q (q (w 0x5b438748b38a6e 0x16c16b82d88e1f 0x1586007856085b3 0x1eca45bc83f0ad1) (w 0xaca45cc7cd08b6 0x1faa45ec12d024e 0x15dc35a47eb839e 0x15dc2b048bf8ac2)) (q (w 0x13f41d3866e8ac3 0x12940918593001e 0x2306101821f094e 0x1f4e3e985790fb9) (w 0xf9246bc3ff0bb9 0xd7c1ae83bf070e 0x164c46b88e787fe 0x207a46bc48b002e)))) (q (q (q (w 0x13941c683ff094a 0x235e24588d710da 0x1e8c3c7843d0e41 0x109421587248e43) (w 0x1c7c21887928e4b 0x21fc390c7210e4a 0x23040d0815902ee 0x138c20282ab0b26)) (q (w 0xefc22988e709ae 0xd7c2ee835d00b2 0x122c46b830500e2 0x1f52392c3ff002e) (w 0x1eaa2bfc7e10afe 0x10943cf48c188f2 0x15e43eb47c58f8a 0x1f143d748d78aee))) (q (q (w 0x235e46b857e8f8b 0x1c942ee88eb8cde 0x1d2c09d87548e4b 0x1c54374873b0f9e) (w 0x1d4c005874891e7 0x1b9438887cd0e72 0x23de149888091eb 0x1eaa392c3ff0e49)) (q (w 0x1014473855b094a 0x1c942ee835f077e 0x156e20288c1002e 0x5c2ad84dd06b9) (w 0x16ac252455b8e4a 0x1b6640e86d88e4b 0x24e22adc3ff0ab5 0x122c229481d851a))))))) (q (q (q (q (q (q (w 0x13bc367857e9183 0x3f4460845307c6 0x4c1af85dd00ae 0x156e2ad806f002e) (w 0x16a2bfc8d10ed5 0x1b3c2bf48c182de 0x156e1ff855a91cf 0x23f6098812908a5)) (q (w 0x1b7c3b585870fa9 0x3c10184ef0dbf 0x24262ad85dd11fa 0x245610181fb09e1) (w 0x245e36785830ed5 0x246639d86bd0ef9 0x3c48fc30711ad 0x24be337845301f2))) (q (q (w 0x1b663f086d91231 0x4c4007830711d5 0x1f5427d87d89233 0x246449746d58daa) (w 0x156e484855b0bba 0x24261838309001d 0x156a48cc1c102b1 0xd041ae455b87fe)) (q (w 0x16416d4341870e 0xefc1b0438780ae 0x10a43d64361871a 0x1f0a499c79d125f) (w 0x1a249ac79d0876 0x1aa49bc40b081a 0x1b7a49cc40b081a 0x5f43fe491f923e)))) (q (q (q (w 0x138c00c811f082a 0x10a425484dd09ae 0x22a4259864d106a 0x19f432b840509fe) (w 0x4400686b506ba 0xd2c18289390a26 0x1e8a3fec5dd11fa 0x13644ba47a38872)) (q (w 0x156c3fe88d69277 0x823fec91f0dbe 0x15f43b3491f8582 0x1da42be87dc927b) (w 0x252637586b4927f 0xc3a3fec3ff0ff9 0x1bac336494b80e2 0x109c3d7494d881a))) (q (q (w 0x10a433e478d8f1a 0x255610184ee929f 0x441af80590391 0x23f44aa89390bba) (w 0x15f43f049558bba 0x1f724adc76d12af 0x257e3ef895d8aee 0x255240dc81b0ad1)) (q (w 0x25562ad87fd07fe 0x19a35fc00d0d7d 0xaac27a4961881a 0x1f9c03442ab88a6) (w 0x444ac47e78406 0x13bc2cb856507c6 0x23f420682ab0fce 0x25543fe855b0bba))))) (q (q (q (q (w 0x156e12e85688557 0x1f6a155c3ff0555 0x1eb22b2c57711e6 0x1afa2cbc7c3085e) (w 0x11b62368011001e 0x1f343ec86810e71 0x1a063b587530ef6 0x1da235fc2790461)) (q (w 0x102c1e247698afa 0x1ff615b86808fcf 0xaac3f3c3ff0fcd 0x23ce366876a8557) (w 0x1cba4aac27d0465 0x9f4117472f8b5e 0xc9c19484ac92b3 0xca6234805a864f))) (q (q (w 0x1532483c261120d 0x258e27884f5074e 0x15a24b2c915037e 0xb1a40bc6d5102e) (w 0x22fa163c48b0a7a 0xf924b4c3030602 0x149c3e843e588f2 0x146c3e345278f92)) (q (w 0x1d1a293c5270a3e 0x11941e247018e02 0x119623d85ab094a 0x11b6245848d08d9) (w 0x12923a3c1670e91 0x654003438d871a 0x1f261238245006e 0x3f22f1c3dd0bc5)))) (q (q (q (w 0x1f4622984a70242 0xa427881f902e9 0xb244a3848d0b22 0x15f43b149719166) (w 0x13bc0fe84f48ec7 0x70c1f1845292eb 0x11f43e840fd81fa 0x13d40e480fd0fee)) (q (w 0x177402b805909de 0x10341e2835f06c2 0x1dc207ec6df07fe 0x121c3d541c985c2) (w 0x21e04380368fa3 0xa160ba86e10509 0x5aa0e4c1c90e9d 0x1b8c49b45f78bee))) (q (q (w 0x25ee0ca824c92ef 0x154a4bfc57d0eb9 0x114a0e8c55703a2 0xe22f1c5a30bc6) (w 0x25ee126807f12f6 0x2606097812708a5 0x1dac3b0845d0eb5 0x23604680369307)) (q (w 0x92e03f80070495 0x23a2082c1050645 0x10a43ae48e982fa 0x169c4b949858eb6) (w 0x8bc14a80ac92e7 0x1ff43bd4987846a 0x1e043d1878e8ffb 0x15f43e1477f8efe)))))) (q (q (q (q (q (w 0x1e042be807c8f03 0x1e8e2be879c8f03 0x10943ae47818f02 0x1e044c4c7610eb6) (w 0x3f420289730f03 0x18bc42e40fd8556 0x262e17082590c3a 0x1cfa07ec3ff01f9)) (q (w 0x1ca2365c57d0d96 0x1f0c3d6898d8862 0x3f607e88e6931f 0x1dec3a9851f0c45) (w 0x188e3e687d90e72 0x15324c0c9810199 0x19bc03584ef12ea 0x1c9623d87249323))) (q (q (w 0x1aa616689210d51 0x1fb407c800f1291 0x11ec0e684531166 0x246400741cd881a) (w 0x22a44a784a89233 0xb1e16389750cde 0x1f2c3ca84290f49 0x12cc3268835097e)) (q (w 0x25dc11181b502f2 0x1f2e36a82910a2e 0x5b449b89390a91 0x168c0a482c70f96) (w 0x129c25280f90b5e 0x1014206847b08a6 0x3e423e8452858f 0x23ae475884e8f97)))) (q (q (q (w 0x10341a584e7058e 0x16402b834106c2 0x17741ae838f06be 0x213a163c0fd0556) (w 0x1b643ef494f8cde 0xb1c39288ea8db3 0x3f41b085dd081a 0x9e0138664858f)) (q (w 0x253a163c2c7103d 0x17741a0840d12e2 0xaca392c0fd0556 0x253e00781c1089e) (w 0x195c00c85450ced 0xe3423c894f0c32 0x134c1a585b90db2 0x554354438d89b6))) (q (q (w 0x151616682ad081a 0xab42a280690395 0x1c940e6838d059a 0xaac2ee840d0f96) (w 0xd7c02c805701fa 0xb1e40f835d058e 0xe36206897311d5 0x19f433584250cfd)) (q (w 0x3e424685e28a8b 0x200422e87968b73 0x261a2f1c5790b1a 0x193a335c2ad02aa) (w 0x1f643ea877b0a32 0x199c2f187390f9a 0x12cc329885f0d0e 0x19ac15a82cd0daa))))) (q (q (q (q (w 0x10142a245e38cde 0x138c26b838d0bc6 0xd7402b82c709ba 0x1774206834b06be) (w 0x2462163c0fd0556 0xb1a1c6c00f0312 0x2072163c3ff078a 0x71c15945e3859a)) (q (w 0x19de37e87ac8cd7 0x3f415581cd0f55 0x7361ff85dd080a 0x107639c841d0e91) (w 0x199433e84290cfd 0x73446b86658cde 0x1774206840501fa 0x16bc25241cd87fe))) (q (q (w 0x1eac156847b05ba 0x11620283ff008a 0x24340da824f102d 0x1eac2d782dd0446) (w 0x1c4245859d0fa6 0x10141ff8045071a 0x15c1a585b9129a 0x19941ff835f00b2)) (q (w 0x10141ff85dd081a 0x6240d98204808b 0xf9445f838d0382 0x264427e87ab0f96) (w 0xaac2738045109e 0x103420282c701fa 0xe3c1a085dd06c2 0x1160e683ff06ba)))) (q (q (q (w 0x9c227882508d9 0x1034202846501c6 0x1ce2013c3ff06c2 0x9c46b40e38e8e) (w 0x6ce15580fd008a 0x9c0d9866f10cd 0x177407e82ab008a 0x135c1ae402787fe)) (q (w 0x122c3718548808b 0x1c820d9c59d0b36 0x15ac2d4814b01d6 0x2bc20285450366) (w 0x25cc0bb83ff081a 0x3f416382ab0b72 0xd7c02c8057008a 0xd7427184dd071e))) (q (q (w 0x3ae46b802707fe 0x934289813b0015 0x19c18d80190c32 0xdc016807500d6) (w 0x19bc4ba86470072 0x177426e84e301d6 0x1034013804506ba 0xb1c155834b07fe)) (q (w 0x133a005c0fd054a 0xaca013c3df07c6 0x203c02d402d81f2 0x1d62d2838a808b) (w 0x812075c5a511c1 0x7c419940fd831e 0xb34147814b855a 0x1f0c21e87288367)))))))) (q (q (q (q (q (q (q (w 0x11f400841cd8f3a 0x102c005422388f2 0x123416880108017 0x10b43d642ab8916) (w 0xc6e49e87d8858f 0x108a199c80511d1 0x261a1a0c03b006e 0x113446a435d839e)) (q (w 0xd862be898486bf 0x11ca005c7e70015 0x119c194438b80b2 0xe3600684a88653) (w 0x3a16cc28d05b1 0x1eb21c7c3030602 0x1c621f2c78b06ca 0x55c10444658916))) (q (q (w 0x11b40ca896288db 0x11f41d641958412 0xdb401d446d80de 0x12a60b3869c88e7) (w 0x484085c10b0291 0xd4c28484b289fb 0x75e0eb869886a7 0xc601980310985)) (q (w 0x16a019c4670791 0xed425943c9837e 0x15dc202892e876b 0x3d41e4450991e2) (w 0x1c422a2c2af055a 0xf3425e45b98aee 0x47e006811e8bbb 0xb3a284c3ff0a11)))) (q (q (q (w 0x186633789030746 0x16a284c50912b9 0xe8c27a46478fd6 0xe8c33746478c8e) (w 0x151616785448ccb 0x6d233fc97f0f59 0x24920dac28b02e2 0x18cc22946998022)) (q (w 0x101421487ae8c67 0x1a761ff879f0fbe 0x1a72354c17910a1 0x55432345098a12) (w 0x15dc3d6417382e6 0x119c1fa84a48d3b 0x1b8e0e381588db3 0x22aa37ec2570479))) (q (q (w 0x101449941898312 0x10141ff89328e4b 0x12f414085528e8f 0x193442f88350cce) (w 0x1a7a140c51f096a 0x9d42b44667837e 0x6e04a801a8d3f 0x155204ac17f097d)) (q (w 0x231429184bf03ce 0x3433e417f8cba 0x79e18489090022 0x260a3efc4870b31) (w 0xee403447e78afa 0xc3435a47eb860e 0x205e185859a901f 0xfe6182862507f1))))) (q (q (q (q (w 0xd9447488051139 0x1e7421587ac8c4b 0x15c1e38632903f 0x1d8e3b187cc8c67) (w 0x1ad2412c2190661 0x3a2455c2fd05fe 0xd82475c123025a 0xb6a1b0c3ff080a)) (q (w 0x1a82478c17b03b2 0x1d1a125c24b0186 0xd84392491986c2 0x76e1d381da86c3) (w 0x1c962ce8203101d 0x1526037806d0a91 0x168a1d9c3b30769 0x1bc4a543b58616))) (q (q (w 0x246648c893e901f 0x1c3200dc09b0035 0x1d4a04dc36509fe 0x1e2c39c877b0c4a) (w 0x15e43e644ff8ed6 0x21f448b46258f8e 0xe2386c9190dbe 0x11a405747c782a6)) (q (w 0x23a642c88e8815f 0x1b7c43e870d12b5 0x16a4446470d9232 0x148c1628076922f) (w 0x193c46388bb0586 0x18bc33486850272 0x1d82492c2590422 0x15f44c44761884a)))) (q (q (q (w 0x166429e88aa925f 0x1f0a455c5a90b3a 0x252e3ce807d80fa 0x22c632788b10c89) (w 0x1c1439887570e9a 0x166428b857d0ece 0x1b3c2d3886310ca 0x1c163c0870d1232)) (q (w 0x15f43ae86f50eb1 0x145c49e850106b6 0x1b3c2d385990ecf 0x2464386870509c6) (w 0xccc32247058f02 0x21943bd87530667 0x1e2c271873910c6 0x169c2cc8517084e))) (q (q (w 0x1dac3ce87ad0afe 0x101448c87810e0a 0x14643eb470587fe 0x38c14045198a4e) (w 0x15f43b642818fc2 0x1ebc215872a8edb 0xf1c28a494d8f3e 0x207e40f8728878f)) (q (w 0x253e3c584270f59 0x109c3c4495b8f3a 0x2372213c7a90f32 0x1e264a5835b0afa) (w 0x1cc43ab86ad0e7d 0x24f4280857d1306 0x1ab63c4894b09c6 0x1cfa3b3c76712b5)))))) (q (q (q (q (q (w 0x15f43988757123e 0x1b52398c93d0a02 0x1dec39282490a7a 0x1cc43b587390e92) (w 0xb7c2cc876709c6 0x101435689730b4e 0x2464382870d122e 0x145c2e746ad91ce)) (q (w 0x1d641a8877f11a6 0x14042be875d0eb6 0x239c48c870d127a 0x138c36545cf92b6) (w 0x212428547259232 0x5f436f88ab0ef6 0x1ce43a9874904a6 0x173c27187250ed6))) (q (q (w 0x1ab4473870d1232 0x1ff43b542538e0a 0x94e20282528b9f 0x94a151c8050545) (w 0x89a129c76307fe 0x24ac25a42278422 0x1ab63eb84fb0c9e 0x182382c7610eb9)) (q (w 0x249c3e1470d84fe 0x1cc614e85728e4b 0x226044810d0159 0x102c23787c703d5) (w 0x21f436f40ad881a 0x94c2b9446f91ce 0x1c6e2be871a8eb3 0xa24365475d887a)))) (q (q (q (w 0x249c1ad875d053a 0x1c821adc46f0eb2 0xd6c3ac8295080a 0x18b4353873886b7) (w 0x8a43a98861050e 0x4fc0f6809905c2 0x1a020f6c2b7049e 0x7b4394829d0512)) (q (w 0x1dec3e1876b056e 0x23a444441ed8fb2 0x1d4c39c872905c2 0x1d2413f8293052a) (w 0x1dec3ec875903da 0x1dac3e6879d0f86 0x1b7a0f6c46f06b6 0x239c0f6835b1156))) (q (q (w 0xb8612d889e83db 0x1b341adc5a70ad9 0x11be0f682530afa 0x15fc0f6825306b5) (w 0x216417041ed88de 0x1dc43a7871f120a 0x1c7c12d87930f1e 0x7260e4874f0ee2)) (q (w 0x15ba129c80f0b45 0x14c27a42e1853a 0x42c229405392ea 0x95435b410b8956) (w 0x15f43bd40998132 0x11be2c3879684ab 0x1fa2255c183097d 0x148c04a456f8a42))))) (q (q (q (q (w 0x158e14b8562812b 0x176c3f480950b7d 0x79402440958b8a 0x4de1a181368093) (w 0x14621a1c0710749 0x8640da43a58976 0x146629f87ea836b 0x151a0d9c2f10365)) (q (w 0x16cc3844547891e 0x16ce0e388788aff 0x92a0a5c2f10295 0x10b40d4424b8522) (w 0x8e011873c8353 0x13dc48a83bd1005 0x344267817503f6 0x120c2cd81310b7f))) (q (q (w 0x14dc2d3859908f6 0x166424885be8bb7 0x14dc3ef894710de 0x6b616a81ac8b7f) (w 0x2b21d2c54f0749 0x9cc2fd40ad880a 0x92e44b824a8bf7 0x2492340c0cb1149)) (q (w 0x96442e46a78a02 0x5a628281688d6f 0x192a33ec00f0cf9 0x192e0068011001e) (w 0x166a03ec92f00f9 0x1b362d286cb8a6a 0x19f600680110cf9 0x1bb2384c29b12f1)))) (q (q (q (w 0xbc34946ed85fa 0x2342004c3f70012 0xa643f2471f88f6 0x13fe27f87ac8e7b) (w 0x1eba366c30b0d99 0x7cc0d1469d8d3a 0x7b20f9c1bd0372 0x11ec479471f8e3e)) (q (w 0x1d4a38fc71f03da 0x71c03347598aee 0x15dc3e2475d8752 0x91c37c824c8ec3) (w 0x1d863b0894a8df3 0x79a1e3c38b078d 0x20c449c41e7860e 0x13da3b1c3a70a7a))) (q (q (w 0x14fc0e285190752 0x1cc627187308a33 0x1d9e18383090691 0x19ac3c4c40b12c1) (w 0x3ec406478f81f2 0xc243c745198a32 0x1e6610585548f27 0x19f23d4c92d114d)) (q (w 0x169423281e70836 0xc242ce441b81d6 0x1e123e3c48d0f8b 0x23540e547df8582) (w 0x1c46685128397 0x188c3f0451380fe 0x201c21288ec8c47 0x3c484878e8fcb))))))) (q (q (q (q (q (q (w 0x109433e47eb8a32 0x1d8c3f587890d32 0x1f963c087e50a32 0x1ff63c084251001) (w 0x1f963fe87e505f1 0x1f1c45447fd8d3a 0x1f1e07585a508ca 0x1d8c3f587891151)) (q (w 0x1f943fe86770a32 0x31c44247818f02 0x1f960f282dc8f13 0x15320bbc1e302ed) (w 0x13c412283a70406 0x15360e381950cde 0x1cb612882590e59 0x1c3237dc3010df5))) (q (q (w 0x22bc356874b02b6 0x1f6c39d87d7074a 0xfea1d2c7cf0efa 0xfee1cb8395077e) (w 0x6ea356c43d0e39 0x68c0dd470d831e 0x15c02a85148e3b 0x1fae17a859c8faf)) (q (w 0xb723c0c4050f01 0x55c236892300ae 0x102c4c080670eba 0x103415780c30652) (w 0xc0c37c82b311aa 0x1e32236c0f900da 0x1d643aa478d8aee 0x1e363c688ec8eb3)))) (q (q (q (w 0x1bc47e8911094d 0x1e344a747fd8246 0xa240db478d91da 0x912401c7c912f6) (w 0x7040ab86f90ff2 0x13a42b647f98566 0x51c34b480592a6 0x110433e48498536)) (q (w 0x1e2a42cc4f30c96 0x1eb43ce87cd0dea 0x1dcc37a876e90bb 0x1ca23b7c7710ef2) (w 0x11063ce878b0882 0x1ce085846900e5 0x261a3b8c1e306b9 0xab407a80fb03ae))) (q (q (w 0xef42294773855e 0xa9e0e782a70092 0x3d43f2819511ad 0x67c48680bf0ff2) (w 0xa24122824708da 0xd7c25341959126 0x13f40cf890d05ba 0x33437c824d01ea)) (q (w 0x22fc23c83f3081a 0x336449819508da 0x102c15980fb1005 0x3d60368071038a) (w 0x1e043c680cd11ae 0x3ee2b28622819b 0x334152878d0e62 0x207c2bb894c819b))))) (q (q (q (q (w 0x128c34b40cd819a 0xfc170829d0d26 0x1ea439c419589c6 0xb763ec877b0e92) (w 0x1df43a587a90e75 0x13e416e85770fb6 0x24e4418854d0a2e 0x15dc16e42e1874e)) (q (w 0x235a1afc6d50a4e 0xc0c14488bf05c2 0x1e3444980cd0602 0x128e00686ea88a7) (w 0x26440e3817702b1 0xb8420689390482 0xc0445f840b074e 0xd7c1d241778606))) (q (q (w 0x1e34449845302ee 0x1c40ca4177819a 0xfc14e88eb0626 0x2661608098832b) (w 0x1df43aa874b0e56 0x9062bb879f0f5e 0x33416f82e1903e 0xa9407d435f82ee)) (q (w 0x3340bb835f032a 0x1e32066c7810f1a 0xca07dc0cd1086 0x3d41ab839f0a22) (w 0x129c23c88bf0f92 0x1a8c11980bf01b6 0xb4c23383f50da2 0x9141238773039e)))) (q (q (q (w 0xce3c0878d04fe 0x113441c80db094d 0x8bc158823102a6 0x24e44c881c7054e) (w 0x102c1d3840d015a 0x235c3c0847904fe 0x11b4019896907e6 0x3ec06687810f1a)) (q (w 0x103433288568067 0xee42058660815b 0x1df439d88b10a2e 0x13e42bb87cf0fb6) (w 0x188c3ac840d015a 0x3343b981cf11ae 0x1f2a056c03301f6 0xc4c194840d0eba))) (q (q (w 0x3d648a89650c8e 0x259c18981fb09ed 0x3ee23383a30f96 0x145402a86670ee1) (w 0x1e0407a80fb039e 0x33401980ad11ae 0xce3c0878d03d2 0x1f6447a834b0501)) (q (w 0x2b601785650f9a 0xcc2da86d90a89 0x213a066c7810f1a 0x3d642a86190ff6) (w 0xa942b8829b0159 0x3d427c80ad9226 0x33423c88bf038a 0x16d43c6873d0f1e)))))) (q (q (q (q (q (w 0x2b2066c0330f02 0x16d439e80cd0daa 0x2b601987810f1a 0x15c2066c1f10559) (w 0x22fc23c83f3064e 0x1e3405682f305e2 0x2b63c080330b6a 0x75c0a380890561)) (q (w 0x6cc0ee83390462 0x2b430682cd051e 0xcc2da878d0e7a 0x11e42bf40ad8f02) (w 0x2b438484dd0012 0x1c7c3c0878d0066 0x13ca004c4050f02 0x144c35a88a90132))) (q (q (w 0xb7c32481e70ece 0x20b2019c309060e 0xf5c0394099852a 0x1664184803307ba) (w 0x140437a403388f6 0x105435a88a90032 0x24240f38011001a 0x1ce18483070c96)) (q (w 0x19a432785790e6d 0xd740ad81710b96 0x11a41948427081a 0x42c3b7885d08ce) (w 0x14f41ee83d70daa 0x1014402803300e6 0x145c4b983091282 0x11ec0f685a70b32)))) (q (q (q (w 0x195a019c7810012 0x3420a86b50136 0x1f1c32589090022 0xcc20d846510fa) (w 0x25cc1848307080a 0x7b42d385990a2e 0xce3c0800908f6 0x47c00c85011161)) (q (w 0x4400684150d6a 0xc1c48487670a26 0x3841c940738612 0x1444234800b0292) (w 0xfcc29e84a5095a 0x15c427184dd00e6 0x145c4a080330ada 0xc242d3859907c2))) (q (q (w 0x1e0423d81ed12e6 0xe426540098012 0x13641be882f06fa 0x132c10084c68017) (w 0x26e35687768067 0x65c0ab802d0999 0x14ec007402d8992 0xec26540ad8772)) (q (w 0x53409940398072 0xf8426440cf819e 0xe2070c03301a2 0x20c207ac40b081a) (w 0x1d8207dc3a70a72 0x15c19b410b880a 0x5de1c283ad029b 0x1df439d85010041))))) (q (q (q (q (w 0x2b2010c5770fb6 0x90422041958f1e 0x1ff405780e4832f 0x240058041032e) (w 0x2e091812d05be 0x89a057c3ef05c1 0x1ce43a4877b01c6 0x8438541978fb2)) (q (w 0x15cc12780af032e 0xb7c00b80130016 0x240708123025a 0xa9c33281ce8043) (w 0x3e415882b50042 0x1014070830305e6 0x42c4338195038e 0xb4c0b940218012))) (q (q (w 0x13140058159054e 0x3e417982b10b66 0xe3c0e380170026 0x101426b84d9032a) (w 0x2408588670042 0x3c29d82848017 0x135c202837d0016 0x219c00980170042)) (q (w 0x42a005c8d70012 0x2e004800b0c6a 0x2c46b80fb1271 0x664357400b8012) (w 0x1c40378939089e 0x860058009004e 0x11f4111800d0071 0x21541d4803a804f)))) (q (q (q (w 0x2be29d81c509ee 0x235a085c1cb0565 0x5ce07c81310cd6 0x80c26b837d0dc1) (w 0x3c0e082b301c2 0x55c2a58944832b 0x1b409882b30cd6 0x10142278867032a)) (q (w 0x8400580090816 0xf7c1f184c68043 0x8426880f4832f 0x5cc00740f58012) (w 0x13440cb80f50a62 0x8600580090042 0x2b423c80af004d 0x9e23c80e10066))) (q (q (w 0x24dc01a884910b1 0x9c489819509ae 0x1034205800908f2 0x1252013c44f080a) (w 0x1014013829f01f6 0x2446b840b081a 0x1d82010c0210016 0x2c010848908fa)) (w 0x17 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019703812),(3,113261375897751),(4,136904634491092),(5,1144051209248342203),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,25692219556204164505796614),(14,213310087823369),(15,14647093112288856678418),(17,2256099855298882340245098690839372538149239665133755695110),(18,14020088505352482988085),(20,1148547113099509926),(21,544968543952085028),(22,589329584920760822978772951203),(23,11275534473),(24,24025817095),(27,106663500767378),(28,1044962120163410066),(29,109414427410578),(30,12396644407632502292552),(32,13423149193),(33,954869236425367636),(34,74961665921332865108639900),(35,14610163604140780027908),(36,15906611389),(37,1616823056242884630),(38,959366237774971033),(39,8486331036854419472534),(40,77682892866741631346016448),(41,1062978718233215141),(45,13691617436),(47,14942214005766452543494),(48,569516497928940579173858312344),(49,1148520721666203814),(50,119860593524939),(51,106663500832914),(52,106664373272722),(53,113812473921682),(57,5172608729670868491834190904754286),(58,1148554810352296126),(59,2292152470062705267505270049783812),(60,11363487116369903132708),(61,11363757335096324431908),(62,1008923978503766101),(63,113261375971486),(66,1878015339741216787),(67,106663500767381),(68,116558635663509),(70,106663500800151),(72,11363464596172608577555),(74,32702359267591966461027046038783956510260336836612),(76,1148554809278111897),(77,1008911879848501312),(78,1148550411030372527),(85,1153061708312879291),(100,968380583385489559),(102,855787295844212911),(103,304929891178954976265891548350889206153362),(104,113262516822174),(105,963870386419851410),(106,1148550412104114363),(107,1148548761762881719),(108,7932969249239876427929),(112,1044962120968954014),(113,98967321804837),(117,1148554810351902895),(126,71938096854073946102120617),(130,96717496956335008839499805),(131,122608164495519),(133,8633932013241286017178),(136,41376947724905282162450334960281919637),(139,11806208975238511042597),(143,927837192025522216),(146,140202833617055),(154,11806641322452408827960),(155,119860593516741),(156,96717644530285399425548319),(157,2535581006037317224051904484605958),(164,864779649745649816),(165,9445602263834016809135),(166,112712828297396),(177,1387144422915153961),(178,10920765256401179451430),(180,195720653479981),(181,10773132750418941878306),(186,1071983718733037726),(187,38884462686171581210291398041903988890),(189,1071985916615409820),(191,1914091971288031279),(194,10846928735012546469922),(195,10847144907794660253730),(196,58337459986447837324140680),(201,1071984270166646953),(203,127558852796623),(205,1071984270166646959),(206,819750800968704162),(207,1035923583082487970),(208,1035927981531660455),(209,1035927981531652258),(210,14351918195407746891782),(212,6004246906155056041549439420465193),(214,869297544702107805),(215,132507057873052),(216,1148550411902787771),(218,7121258459103539544200),(219,117658147291287),(225,1058459173606678686),(228,4543789653634941126760195294920763),(230,123159530635388),(231,112162871140533),(232,1657386792661942317),(235,11476992165),(237,8855509141299213754572),(238,1080961229026295973),(239,633898146676441610717519790248),(245,7822248249101095469202),(247,911217564834510601242796285999),(249,574473698252265855907775398024),(251,1080995314088116392),(256,131405465313438),(259,3449141),(260,8707921675158453280930),(262,1085498367583641769),(265,981901275388715101),(270,7416419872882147139732),(271,131406606360739),(272,1080961229026328744),(283,6936804533563641110676),(292,486424497843773481),(293,70427529906895064424325273),(297,77077802650524625250238646),(298,12885426235),(307,1071985916682657962),(322,71939609590682877617750162),(336,614082641869839596455638401188),(337,13245154092179591176217),(341,77380661335267983220039870),(348,8781695141206379839646),(349,11363757331797856657444),(350,96725429056287803458363437),(353,1711436584052072493),(355,117656066465865),(356,1062978720179642575),(357,5192928278383094168240447297110198),(359,112163139592379),(360,1153061707843092655),(363,112163139592373),(364,918840439003775129),(366,72542633537342355176013932),(380,15705210964),(392,1157531219791372454),(397,16107651184),(403,8302034746648737341625),(409,4058747602715808292905),(415,1878041731241902147),(416,999917327796682898),(417,932356736383549611),(420,927847088032825408),(425,195721459048525),(426,11953868503918762827842),(429,140204444549345),(432,120410751844473),(444,1071983719337189542),(446,963883583378350274),(447,1035945575865442498),(451,112712828297402),(453,123160135106733),(454,1117005968963780728),(455,927846539149631651),(473,23891517517),(474,1148548761762848943),(476,1071985916682657955),(480,77380107905923623541080224),(482,121510263562434),(483,1080994217731006676),(484,1058458075168858268),(498,963880279742406727),(499,8301940162808614428822),(501,96717644530288697490612249),(508,77380661380294631497326750),(509,72544109475047531433476232),(523,102266125508775),(526,810740300225912940),(548,7859218298442515480729),(549,96717644530288698296016921),(552,140754602934335),(554,767592345487454656394670039081),(556,855785096552456355),(562,1153061708514418895),(565,123709890928812),(567,128657088217147),(568,1531305793096949828),(569,968384434159239314),(571,11437274093764252966950),(575,1013428127551529110),(591,1612349146650828835),(592,2089303612203088261587729672962052),(593,70729761379808171150000253),(596,1603350194001715241),(597,1612349146650828847),(604,1062978718434615466),(614,8781695141206715383966),(618,12396711969873451384904),(639,529898790189510983017552642151),(643,13577366650333440778285),(644,17047683291),(645,93698835407627660078546982),(649,9408767321931125080118),(652,1148547112294113455),(675,9408843898519027040310),(676,1080995317913796767),(685,206716306726967),(688,1144027566728003709),(689,70125113998057619821199513),(695,970579147049783329211019296774),(698,1153061707843117231),(706,14631256171),(715,123159664623737),(720,1153058407294771353),(728,58639691468373091509502098),(732,1040401),(735,1153061708111864023),(736,1603350194404630601),(737,7859141737248850108564),(738,14499483139698522718212),(739,15089787958356128956422),(740,66527701696548),(742,3481897),(743,594280739175997867031117398069),(744,3547457),(745,544992184458739750),(748,3252489),(749,1148554809949610209),(750,1612349146651041871),(751,14794640053176776130566),(752,1947341606001797778061369811271684),(753,959372836052836505),(754,1153061706769375391),(755,14610172612439680614406),(756,1860000941231734803),(757,3186983),(758,869297544769216676),(759,3219749),(760,3219805),(761,136905372786872),(763,1541591888941272553707278082113540),(764,3350823),(765,4464621033075992174633),(766,3252519),(768,2555858464789129534723152861593606),(771,3449129),(772,1121500773102297238),(773,3547433),(776,2089281327771555914135819929124868),(777,1067465274222354596),(779,3547445),(781,918837140670292132),(782,3449143),(784,3449191),(786,15705358438),(788,56826302738952798155849876),(793,71637046152936537535758494),(794,136905372786913),(795,119861129748566),(796,3219781),(801,3416405),(802,1612349146650828841),(805,927851486079336520),(807,13577312605488510672937),(808,3449189),(809,3481957),(811,1053948976305422442),(813,1071986469458370723),(814,3481959),(821,1058450378587398298),(822,106663500726396),(823,1062978718233223331),(826,3449209),(827,15705227350),(830,954876382378442836),(831,14362820694),(832,77077212323188518793044119),(833,96717644530287597978984473),(837,1387144423317872681),(839,8560244123836442230920),(840,136904701452472),(841,70126184003807081819349128),(842,828761848514101396),(843,64684320570944889677881480),(844,1008919577906888800),(845,11363757335096391540756),(846,17047404630),(847,206716306726937),(848,1049443179064270998),(850,762626076966171254961583095862),(851,571695147906778088109560628041891235020804),(852,752167665607172152),(856,574473699359205628662618013832),(857,136904768413849),(858,113261375897724),(859,435602805551593220286313619827402499088425),(861,117269973957713831009583108),(862,206716306726953),(863,869298094457921684),(864,119859250700378),(865,14631256189),(866,8855513644349823500479),(867,8043600154838470156311),(868,136904701313193),(869,1153061708514181295),(870,1148554810351870127),(871,17047175293),(872,94569275646117),(873,14630748267),(877,128657491206234),(878,15705260157),(879,1917114),(880,1071983718196175011),(881,1058448727910678691),(883,14630748219),(886,1153061708111552687),(887,1153061708111790287),(888,1153061708111732943),(889,1153061708111470767),(891,34154552760098472675680297),(892,616563659809352239834249511062),(893,842274297670394025),(894,11437526295343385714710),(895,1008926177526521949),(896,6490925728341436736077993987776564),(898,1008923976758108218),(899,7084410014100092207255),(902,70124486763723117825433736),(903,70126220762172394527023240),(905,633897843965326331745513603272),(907,873787398823288983),(908,1153061708514443471),(909,102264782954520),(910,4706088536082561923127191480320136),(912,123159665344664),(914,1835104),(918,810740296265965623),(919,9408852909567780593817),(920,136902687924377),(928,12080078900),(929,1044957722989633672),(931,14697857145),(945,1148547112294277307),(948,136351925117048),(950,139650460008573),(959,123159665344712),(962,96718234970215894344867865),(964,7932928714643200041113),(969,1148547112294113439),(972,13577312605488510672943),(973,88255385108873683681992741),(977,14227767355),(981,136354475983060),(992,123159665344633),(994,1153061707239088287),(1000,9408956493459728589012),(1001,16644915320),(1003,16108069021),(1007,792319408243907378657047683097),(1009,959367887847719065),(1010,1067458677488124060),(1011,1008922877246808157),(1012,14462598659850004201478),(1013,1153061707239137467),(1014,1148544913472209071),(1015,9408956493459728531663),(1016,869299194237984922),(1017,3383607),(1018,1697891148137685030),(1019,16644833499),(1023,140754200355017),(1024,15033917536),(1026,9445854494003337691289),(1027,17047486560),(1028,140754200109225),(1029,131956026589296),(1030,1148547110146531482),(1031,932350688801276086),(1032,981902373021237333),(1033,11437445230550160171049),(1034,11437373172956122243097),(1035,1153061708312797359),(1036,3456780219553411529659257967432839583640895492),(1037,544968544019193876),(1038,959372836119945369),(1040,13245014472893621649444),(1041,34156213151715989725290537),(1042,58337681405931763935813792),(1043,15705309280),(1044,968378385838825625),(1045,1148554810352320734),(1048,1071985917487964323),(1049,17047617648),(1050,3383655),(1051,1785983),(1053,140754200043703),(1054,1148524020133863590),(1055,3088743),(1056,195720317820963),(1057,136902688022697),(1058,2080986),(1059,1148524020402397338),(1061,3416445),(1062,1153061708514517182),(1064,544996034964029478),(1065,195721459277860),(1069,140754200436937),(1071,3416421),(1072,3416373),(1073,136904298733749),(1074,140754199961781),(1076,14093884489946221781047),(1077,1071984270166909129),(1078,1153061707843354831),(1080,1148521271623344282),(1081,869297544769233046),(1082,1612349146651091017),(1083,131957301797036),(1085,2531625),(1086,1148554810352296158),(1087,140754199945369),(1088,846777897163497635),(1089,999917328669417622),(1091,70124486727690471777525896),(1092,96718234970215894479085593),(1093,8301904120816382165128),(1094,1153061707239137463),(1095,77380144830941916288123055),(1096,140204444623049),(1097,136902688039081),(1098,1148549312122437783),(1100,1148547112495603902),(1101,1603343596932210761),(1102,1612345296145539113),(1104,13577312604388260913200),(1105,1121499673590669476),(1107,195720317935657),(1108,963883581633183830),(1110,7859141737248246145160),(1112,34156213174254879254175785),(1113,1148547113099706558),(1114,1153061708312830135),(1115,24093073464),(1116,1035947767908507733),(1117,1711436585461579836),(1118,102815747006615),(1120,918833840860192924),(1121,119861130461347),(1122,3481969),(1123,13577312604387119996969),(1124,1657393389933281360),(1125,140204444229816),(1127,136354475966551),(1131,2081002),(1132,1153061706769293471),(1133,140754200436905),(1135,77380661380308926557708457),(1136,1153061708514156719),(1137,128657491050555),(1138,140204444623080),(1139,2080954),(1142,17047388244),(1143,1085498367583903945),(1144,8781708630563980001436),(1146,69519950053424308047872058),(1147,1121499673456353443),(1148,905298297328558149),(1149,119860995530836),(1150,990912328102305951),(1151,1148548761561784510),(1152,136902688047273),(1153,1058450378654703779),(1155,544992183921860649),(1156,1148531167496462499),(1157,7416419872882147139734),(1158,855787295844130979),(1159,8597191662327154942121),(1165,206724830036024),(1166,140204444229785),(1168,869297544567750809),(1169,1121500773102297254),(1171,15033409632),(1172,1148521271623344298),(1173,3023205),(1176,231454445838377),(1177,117661972267129),(1178,123159530406009),(1179,14698274978),(1181,616566079247609626062098907298),(1182,131953878605936),(1183,16644522104),(1184,1148554809076883643),(1185,75264229494198190269325506),(1187,1153061708111863998),(1188,70729761379808171150000274),(1189,123159665344636),(1192,89464679908407982143356964),(1193,140754199847065),(1194,824258248618221716),(1195,17046683707),(1196,846777347407642777),(1199,17047683192),(1200,120409543688351),(1205,11437553318590484504614),(1206,981891382267494525),(1207,119859787874450),(1209,1148554809278423230),(1214,544996034964021289),(1218,963886880973070394),(1219,75263454537274165730443410),(1221,423352640342439435601632133959858642149417),(1222,83571206004823),(1223,123159664853116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1846902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242400885db0945 0x169c43683070d6a 0x2c4b9800908f6 0x15041bb84c68043) (w 0x3843f68010804f 0x2c0048039004e 0xdec15c877e804f 0x240058541098e)) (q (w 0x9e0108027001e 0x1dfa019c3070fd9 0x103401384d7080a 0x8400580090066) (w 0x24dc0088038804f 0x2c013848b0012 0x24242a1802c806b 0xa54348402d801e))) (q (q (w 0xd2056c7210073 0x122c004802d081a 0x231a016c00b004e 0x195c27d889b1256) (w 0x6401d83ed0052 0x19f41a4864b023e 0x24dc008869900fe 0x135c26c848b0042)) (q (w 0x2c0138009005a 0xdf42a186e08033 0x62010c017001e 0xb426b8021081a) (w 0x2401384870916 0x344a440198016 0xaac4a3848b001e 0x16a417a894105a2)))) (q (q (q (w 0x6600c800b0012 0x3ac232852f0999 0x2400c84d10b4a 0x1b408540198016) (w 0x1dfa010c0f90612 0xb5449180cf0072 0xacc202817702ae 0x25cc2068021055e)) (q (w 0xc2407c89411166 0x2c00c806f091a 0x14e40ed400b8012 0x2d4025889c8033) (w 0x861b2817d04be 0x9e17d8283048d 0x1f32016c48b10d9 0x9439f403589fe))) (q (q (w 0x24f4280804b8afa 0x2be12a875680ff 0x1c04160844b0e35 0x1e1a05ac6890ba2) (w 0x33e39387a5086a 0x1d2207ac1b70499 0x1dec39c876b0dee 0x3ee297882a81f3)) (q (w 0x3e2085c54104a5 0x1fa08fc7530e5a 0x206a03fc927016a 0xc4449440b58582) (w 0x86c0b881bc82e7 0x1eb421b872882ef 0x66613e8246832b 0x1a5a0d9c7930719))))) (q (q (q (q (w 0x1f320dbc32b065a 0xa5c48541bd897a 0x3f610b80fc8383 0x22ca072c03f01c9) (w 0x386036807101c2 0x1f420e5c46f0eb5 0x2c0e541db87fe 0x1c120e5c3ff03b6)) (q (w 0x76c00584870b0e 0x1e9a0edc1cb07fe 0x121c0ed87bf084a 0x7243ce41cb8396) (w 0x1e8c3ad41c98eb6 0x1f41ff81cb0a32 0x121c1ff81cb0a32 0x121c21288a880fb))) (q (q (w 0x123424583ff0cfa 0x1f4245848d0d32 0x72e1ff88ce80fb 0x18920edc5ef02d5) (w 0xce03e80330a32 0x1cca0f3c519104d 0x10ec3a7804312fa 0x16742de88ff0a2e)) (q (w 0x72c28c80330cee 0x79c03e830707fe 0x8040fe85bd02e6 0x1f433b88ff0b3a) (w 0x14640e5806d00e2 0x23fc33b4033860e 0x146418380330a6a 0x101433f40338396)))) (q (q (q (w 0x16f2019c0330396 0x10e2ce85a30a6a 0x1f402183070ed1 0x1f4a021c0330fba) (w 0x10c17e85a30a7e 0x1b7a019c07d0066 0xffc01980438016 0x3844a1802882e7)) (q (w 0x7fc205807102e6 0xffc01980090fda 0x662019c40500fa 0xb9c11d40e18186) (w 0xc340ba41738306 0x6720bac8b30a6e 0x148c255419982ae 0x168c028859c833b))) (q (q (w 0x1fdc1ff804280a3 0x1d3423b873e8087 0x79e396823a8397 0x2401685a90215) (w 0x1fa016c3ff0016 0x73404d872508ba 0x4c0a981c903d6 0x15ac49d804101d2)) (q (w 0x48c01484c709b2 0xb4383830f06fa 0x102c16f80fb0066 0x16642d4800b1166) (w 0x1f400480430a6e 0x62016c3ff0fee 0xc341d382c90c66 0x13c200cc8b302ea)))))) (q (q (q (q (q (w 0x1fe1c583c7082e 0x18740e581e70d49 0x1a14025409b840e 0x47c348824f0136) (w 0xc6c057811f0fce 0x7944c3800b0012 0x13c427c851500aa 0x10340c6815702a6)) (q (w 0x1fc47e89610746 0xb426b84c902f2 0x64187840b05be 0x14dc2cc85a901f6) (w 0x1f400480431166 0xffc3fb800b0066 0x10a417c4019880a 0x10143e9867707fe))) (q (q (w 0x12f441f855a805b 0x10e21488a88067 0x8ca025c3050b39 0x1014021405588e2) (w 0xffc28c87930cfa 0x10e01683ff06c2 0x261203ec53f0769 0xb4021876307fe)) (q (w 0x10e20287470afa 0x10c01685190365 0x1fe02187dd0ed2 0x10c03f8763127d) (w 0x176c36f402d805a 0xb41ff80090016 0x46c11e40198032 0x164c099402d823a)))) (q (q (q (w 0x208432240438b22 0x34a03fc25902fa 0x6e204dc37f002a 0xdc069816d0316) (w 0x1c4036809a815f 0x8dc02d409b8346 0x5141df80e985ae 0xfc10e8397072a)) (q (w 0x34419840fb852e 0x1c403682150376 0xcc412181a281a3 0x6ea068c0d10376) (w 0x16a085c191042a 0xefc08dc2d7104a 0xdbc0528397072a 0x4b40a08067043a))) (q (q (w 0xa5c01f870f017a 0x21ac06940bd89b6 0xe5c04f83d70326 0x2f4003837301f6) (w 0xa5c01f84db0216 0x16c10c80d0817b 0x346043835705ae 0x3c05783710d1d)) (q (w 0x47600b816d110e 0x1c06982150e19 0x3441ca836b06da 0x29406d811d010e) (w 0xa5c01f80a7013e 0x108404d40d3817a 0x158c0dd816d031e 0x2f414b803f042a))))) (q (q (q (q (w 0x5c4022409b81f6 0xe6400980bf03e6 0xdc41b583d3015e 0x514421809b000e) (w 0x34c10e80fb028e 0x11605e8297007e 0xf0c15780530dbd 0x5c4116834500b6)) (q (w 0x21c06881f3072a 0x1bc3498127025a 0x31405e80c3007e 0x1140a0821d014a) (w 0x5c358409b852e 0x3140a084490136 0x2f401f804500de 0xe4c1e284a6808b))) (q (q (w 0x138c00b87ab07ea 0x26e096811b025e 0xd5c1c983f50f55 0x46c271809b010e) (w 0x10a434e409b825a 0x2fe476895f015f 0x26c1c487ab0e5e 0x504097821d014a)) (q (w 0x1142718297007e 0x34600c85088137 0x1eaa069c6370f59 0x26c34b80fb828e) (w 0x1142718297007e 0x47605385c28137 0x47204dc2970136 0x23ec3ce411d852e)))) (q (q (q (w 0xa5c07d821c823f 0x3ee08e804509c6 0x4b608e890f0089 0x1cbc17d84830495) (w 0x47409684e3017e 0x46a05fc0450136 0xfcc1fa800705ee 0x29406d812d017e)) (q (w 0xa5c04d80c301f6 0x226449086de8137 0x6240038845091e 0x46c1ab808702da) (w 0xa5c01f821d014a 0x11427180c501a2 0x6d402d40878136 0x16c400b83570346))) (q (q (w 0x5b40c440bf80e2 0x1c0748357006e 0x21c06d8145017e 0x30405e8297007e) (w 0x21e04d80c5018e 0xe4c1f882d7045d 0x5b40c4800706e2 0xfc0438407006e)) (q (w 0x26c06280c1052e 0x2940a2821c810f 0xbd436f40a5852e 0x11427180d1108a) (w 0x220401b4045810e 0x1c3788407064a 0x248418a400785fa 0x101c01b816d0312))))))) (q (q (q (q (q (q (w 0x31406380c1052e 0x30414b803f000e 0x21c022809b018a 0x124c00c8494800f) (w 0x25b2022c407006f 0x19b434784e301a2 0x1c073809f014e 0x3a043c03f052e)) (q (w 0x21a04dc16d0312 0x50404d888b008a 0xfc14b80070382 0x222c01b809b08e6) (w 0xfc14b80e7013e 0x11600381c10282 0x257c476843b100d 0x1143a184e30fde))) (q (q (w 0xa5c07380a71116 0x1eaa022c007007e 0xa5c07380a71116 0x1c72043c007007e) (w 0x16840db832f11ee 0xfc04384e31126 0x1c0e08141052e 0x8642b1408780e2)) (q (w 0xe5c1f8805b02e2 0x29401f84db06e6 0x1140038883010e 0x108c1b68340810f) (w 0x26c1a3803a817b 0x39c04f80870282 0x1c0e0803f052e 0xefc0bb805a8077)))) (q (q (q (w 0x243c349839507f6 0x42c008868e817f 0xa5c07380a709b6 0x1c0e08141007e) (w 0xec05f803b010e 0x114043809b017a 0x704053809f0282 0xfc073888b014a)) (q (w 0x1582003c007052e 0xee336896f0032 0x1f6201fc12f006d 0x115c3ce40458af6) (w 0x21e37f87bb0f86 0x20f204dc5030d75 0xbac3ba409f831e 0xd443c540a58ea2))) (q (q (w 0x2fe36387a0817b 0x18d405686350efd 0x1d7a056c845080a 0x2c42240c18b06) (w 0x1c8a073c5770eda 0x15dc39580190af6 0x3a621885f3052a 0x15ec3d085bf0db5)) (q (w 0x3ee07480190b4a 0x3ec05683fd0f5d 0x18d4493857701d2 0x1c0c00c8714815b) (w 0x3ee21e879c81d3 0x42e30e862f0641 0x44007800d0075 0x1bb437885e5001b))))) (q (q (q (q (w 0x20443c8400f8b52 0x1a4033800c8023 0x147c3db403b80d6 0x1c8a033c58f0b02) (w 0x9c40d340698862 0x120c377406b8422 0x169c376811b801a 0x123c006411d824a)) (q (w 0x16bc2ba412d8922 0x1ebc00c87a0828b 0x1ef20abc5830b12 0xab20b8c79f08b6) (w 0x78c28a417585e6 0xbfc17e800c82ef 0x62e0e382b08313 0x4b20c7c9010f05))) (q (q (w 0x10e43c141918a7e 0x68e14e86c88327 0x166c47081310019 0x101c01d41b38b32) (w 0xef41d541b58812 0x10140dbc4f109ee 0xf7427a41b9880e 0xd342e241bb89e2)) (q (w 0x17742a941c1800a 0x121400641c98a42 0x22c088840e8397 0x2413f823300c2) (w 0xf8c01b400989c6 0x16742cd854900c3 0x44624181ca8117 0x320e5c2090499)))) (q (q (q (w 0x73637886f311b2 0x12ba0f1c4830019 0x4940f141e5828e 0x33411041e3911a) (w 0x3340ea82ac819b 0xbfc00640cd8662 0x15c089871283ab 0x16a405541138782)) (q (w 0x1614471876483cf 0x7ae21687b083d3 0x1c8a0f6c87d03d1 0x16a441d41f1886a) (w 0x12442c8828483e7 0x7f62048407083e 0x3207dc0fb0f85 0x6e2100c53d0a7e))) (q (q (w 0x1e420dcc1b50386 0x123c38c41c3887a 0xf0408981488413 0x48e09183c08227) (w 0x12042cc41138226 0x6860ff81a08293 0x166c3f982df1025 0x208c0d385170c06)) (q (w 0x1cc440241a782ce 0x5f412881a6842b 0x1b4c3ea41a78422 0xc2400642178dba) (w 0x85c00c88d68433 0x6402287b68437 0xbd419a40459066 0x58c43d8164843b)))))) (q (q (q (q (q (w 0x29c4aa416384ca 0xcd40fa81dc82cb 0x22e43ca41dd8672 0x100c200803a8443) (w 0x166c29f81108447 0x46a113c5a70b3a 0x169c1138309060e 0x1bcc186811a845b)) (q (w 0x1dec09f87288237 0x14f40ea413f8f86 0x16a437685990b3a 0x8160e2820483ab) (w 0x78e2d786f303c5 0x1c4036803700f9 0x1b600980fe806f 0x3fa009c0130201))) (q (q (w 0x20401d4015802a 0x206050803a80fb 0xea050c0f70075 0x28c01d40f381e6) (w 0xc601880948077 0x239c04ac0190d85 0x237a07bc76b0147 0x46c11340ff89c2)) (q (w 0x46e14486908203 0x5604681270029 0x5600a812700d9 0x9e417788730fe2) (w 0x14bc055408d835a 0x4442cf40ab8b5a 0x23840888598835b 0x8642ce42378b56)))) (q (q (q (w 0xd6a120c5330433 0x89c10d424389c6 0x916116821a844f 0x3da125c5db0435) (w 0x8b610d8589045a 0x3408885a70e31 0x442128c2fd05fe 0x442129c599102e)) (q (w 0x9562cd8599060e 0x1eea129c5a704a5 0x97e00c8501045a 0x97c36182490ef5) (w 0x169c12a80f70032 0x1b0c39c411d823a 0x86c0228741023a 0x169c12a80f70032))) (q (q (w 0x476121835b09ba 0x7b201ac6c30069 0x6427480350902 0xd6c129824b04aa) (w 0x44a0f6c11d0b4e 0x7c2089c59f101e 0x55e0ab80190b12 0x640ab822d0f05)) (q (w 0x7c6116875082af 0x44c240815701ed 0x9540f684df042a 0x169c1ad82530496) (w 0x9441134113823a 0x92c089829909d2 0x4742d3857106b6 0x169c12a82ca8227))))) (q (q (q (q (w 0x641168734823b 0x55e2d385710526 0x56c3ce81590445 0x1eb4394806b0856) (w 0x115430f85cd0ef6 0x68416f815702fa 0x2542cc811103f6 0x135c04c811d049e)) (q (w 0x21941ad85710526 0x202c2d3825510c6 0x169c12a885b0032 0xd6c26b80950f9a) (w 0x7c42d382550226 0x169c08988650032 0x12ec01a406b844e 0xd412580ce806b))) (q (q (w 0x15c4149806b0032 0x44c431809910ca 0x169c0a485a704aa 0x1f341998738806b) (w 0x404361877b0ea6 0x145c00c80f70436 0x169c12187ff006a 0xfcc362406b848a)) (q (w 0x216c3ff859d064e 0x169c03581d50ae2 0x22c43ba406b806a 0x86a04ac7b30f6e) (w 0x1ac04cc1110a7e 0x21f410d406b806a 0x1be0378122819f 0x1bc006853d0435)))) (q (q (q (w 0x169c2ce8203019e 0xd404c806b006a 0x1ae291856e806b 0x862037c7890369) (w 0xc1c09640998222 0x2a067c5990b36 0xf6c27b410187fe 0x71c1c78883043e)) (q (w 0x13e0638829009e 0x31e3db851b0f69 0x32005c00b11cd 0x44e15683030602) (w 0x44a080c1011089 0xf741d54113829a 0x3da08ec4f109ea 0x1b3a091c9570202))) (q (q (w 0x5ec0c541018202 0x1b20a4c223038e 0x6ec08941298252 0x100411181c7023a) (w 0x1ed422d87968227 0x62e005884482af 0x4720ddc5770f75 0x100401d41ed802e)) (q (w 0xffc00c800a83e3 0x9c29e803e8017 0xbf408840278b36 0x32101c59b0b32) (w 0x16bc10181250a7a 0x17b210ac5af0dda 0xd408042198516 0x1340b682228203)))))))) (q (q (q (q (q (q (q (w 0x89e2bd8710843f 0x262079c0f300b5 0x16ac11b88e10a66 0x89c2dc80e88133) (w 0x249c03487a081d3 0x10c43e140698af6 0x1a603482278f5a 0x1a4391857b0e51)) (q (w 0x13240c681b50032 0x68c01a84d90a6e 0x3c41d0805a80d3 0x16e0e381bf0142) (w 0x6362bd84bd0f65 0x8b607b86c30dcd 0x90e17e85ad0d95 0x134c44781f51099))) (q (q (w 0x9162bb86e483eb 0x9260bd81c711e1 0xb343f5814b0259 0x642bd86d68297) (w 0x91637282450dd2 0x23b204ec09d0019 0x2be42283ff015e 0x1241dd8053042d)) (q (w 0x207416b83590832 0xa3405385e30466 0xb3410e40498032 0xa340a385af045a) (w 0x2bc02487c10032 0x108c06d82308093 0x2be202804880a7 0xb6206dc1f70b45)))) (q (q (q (w 0xa340da822f02de 0x7f416841f78092 0x4b412182fd09ce 0x1a3c15888e7091e) (w 0x159c0a080df00da 0x37e20f81b5080e 0x7742c881b9042d 0x123c09684910486)) (q (w 0x1b415888e68373 0x7740ba88e683bb 0x55406f81b903bb 0x15c0ee40df836a) (w 0x225421141b982aa 0x2720eec375099e 0x1a3a04ec5ad0412 0x3761b8888301ba))) (q (q (w 0x3740c480db0661 0x159c0ee809d09ce 0x5d40098132813b 0x6e404e82ff018a) (w 0x54c0aa805900ae 0x168c29f81e88027 0xac400688e705fa 0x504029806d06e2)) (q (w 0x8c40aa80df0026 0xa340da8407045e 0x2bc02483fd000e 0x8b2003c1f700ae) (w 0x1e0578007059a 0xacc009c12b00c1 0x3a430840498b36 0x16607485c480a7))))) (q (q (q (q (w 0x17a023c0e9008d 0x177a02fc24501d2 0x171a030c24501d2 0x692036c24501d2) (w 0x179a04ec0e9048a 0x1fa2057c24501d2 0x12062c24501d2 0x91403b4005848a)) (q (w 0x36e07485e080ef 0x37612280e90275 0x8a06fc0e90941 0x2062011c0e9048a) (w 0x6a099c24501d2 0x1a9a00dc0e9048a 0x3a4018413b848a 0x50607485f68063))) (q (q (w 0x55607482450c01 0x5d607482450381 0x1aa04dc0e90135 0x12da035c24501d2) (w 0x1fcc40940e98f36 0x127c06f84bc8313 0x14c371807c834b 0x148c3cc405382f2)) (q (w 0x5b60b682188373 0x3d618280f510e1 0x25ac16f80750245 0x248a03ac17d1026) (w 0x17f40c241c18d02 0xbec0134185815e 0x1be2013c00f006a 0x1b341fc812f0256)))) (q (q (q (w 0x4be182859b07c6 0x96c44481890c55 0x3ac12085988313 0x6ec09140eb81ee) (w 0x1ec40f4c03503bb 0x64a0fec43d03ef 0x1ec40fe87230e62 0x7ac3c1419383d2)) (q (w 0x1a436d41eb9086 0x1e82034c3170b76 0x1e441fe81e903d6 0xff43d041e98326) (w 0xd43d881eb885a 0x3120fec5770246 0x25c0ba82e90392 0x1d4434d80910896))) (q (q (w 0x1cc4449824f0e46 0x5840fe8783031e 0x5a442984b30372 0x81c31088c50ba2) (w 0x1a1434386890ca2 0x1ec43ba82c1004a 0x15dc09180350b52 0x1d140c987910d56)) (q (w 0x25e3db850103d2 0x126404b80690f65 0xa64223818e80d3 0x68c39180690eea) (w 0x1ec2034c0970f66 0x1a63dd80690202 0x1a603485a503b9 0x1a42b6409791b6)))))) (q (q (q (q (q (w 0x202422387828203 0x68e03489530e46 0x21d43a880a50545 0x1e8428f8299050e) (w 0xd41fe81230ae2 0x13643d981a30f62 0x1c8c04b87b70202 0x1a440489530f06)) (q (w 0x64c3c881e90e8a 0xff421887a080d3 0x1764057409783ee 0xa740f5818e814b) (w 0x25e0fb80970e46 0x21c01a80e70f75 0x1eea034c09700d2 0x23944224097815a))) (q (q (w 0x8443f8722815b 0x4b409787a10ea2 0x1cd415288e101d6 0x1ecc42285a500d2) (w 0x2b426e8783012e 0x24744224021845a 0x145c3228750812f 0x2ac0f3812f0f66)) (q (w 0x185c15d80f701d6 0x12a43268655106a 0x59c3dd88450b4a 0x1cd404b872304d6) (w 0x25e010874500d2 0x25c3da81b10145 0x1d204bc7bb108a 0x134430787b30fe6)))) (q (q (q (w 0xf543a881df00f6 0x3dc47081b3060a 0x14b443e859b0afa 0x59c3dd88450b4a) (w 0x1d1404b877504ca 0x86c03487350042 0x52c00981e68043 0x16a401a88470fd6)) (q (w 0x4a44814013851e 0x8d4054803b0292 0x100415a84b502b6 0x4412481b48077) (w 0xa5430d822f00ae 0x24c425a874502b6 0x1ec403487350ca2 0x86c01087b70a02))) (q (q (w 0x464228035045a 0x75c09d89290ea1 0xa5401c822f0f66 0x942c68745056a) (w 0x1a439a86ab0d0a 0x140442280350f62 0x8b43ba80210f6e 0xd404380110073)) (q (w 0x3843a84011908a 0x1d1404a8073001a 0x145c29f85370a7a 0x1e0c01c80111262) (w 0x1ec43c880870872 0x86c2808845006a 0x843db80690e6a 0xa543f14011845a))))) (q (q (q (q (w 0x24c425a874502b6 0x140403487350ca2 0x15e00880210f6e 0xc7c16f83b90445) (w 0x145c008822d0436 0xe424e858b0c9e 0x1ec410888a10f06 0xd402b8669118e)) (q (w 0x843db8501108a 0x18bc03487350eea 0x126c2c6401180ae 0x212c116821b0076) (w 0x194449887450c5a 0x231c32785170c5e 0x1ec42808631118a 0x1cd43ba8845006a))) (q (q (w 0x70c01087b700d2 0x1c8c42280350f62 0x7c404440398022 0xab448181d7046a) (w 0x1d1415a82df055e 0xe43ef868307d6 0x84411680110e46 0x1ec403487350eea)) (q (w 0x86c01080350f6e 0x3743a84011908a 0x79c29b87b3004e 0x1edc0348735054a) (w 0x440ea85a90042 0x86116821b108a 0x843a280130459 0x463dd88450022)))) (q (q (q (w 0x2112009c43b0f21 0x6434e402184aa 0x10bc493402781a6 0x1e6a013c597004e) (w 0x3ea01cc4bf0a0e 0x10e43ce403b806a 0x15e3c580350f86 0x15c3e183fd058d)) (q (w 0x4202bc0350f16 0x72a034c0190b12 0xf8c27681c7007e 0x12c2cd808b0092) (w 0xd4034876b060a 0x15c26b84dd09c6 0xfc0e6821a807f 0x130447c8556807f))) (q (q (w 0x217c41a8669096e 0x254430286030c0e 0x13c031802f02f2 0x4f403b402f8422) (w 0x231431685570646 0xb94171861510c2 0x3dc07c82b70d16 0x1ae416e8505005e)) (q (w 0x135c3e680350f86 0x15ac26e87d90422 0x1d2413280e3007e 0x1dec02b84e30e72) (w 0x6ac3c2801c805f 0xb942e6862d013a 0x1a2c07c861510c2 0x38c10882a5056e))))))) (q (q (q (q (q (q (w 0x1dec39c874904ca 0xc141dc81b4803b 0x1484291801d0ed6 0xd43e1802f0a2e) (w 0x135c3e684e30702 0x7602b84dd0fb2 0x13c2017c3050771 0x75c0b784f710ee)) (q (w 0x137401a802f0012 0x91a004c4e309ae 0x16442c9853d0382 0x6d420383fd0012) (w 0xfc2b58057003a 0x19427a40098436 0xb6c309853d03b2 0x8cc08a838711e2))) (q (q (w 0x67a00ec0191146 0xef40bb404982a6 0x248c2c984f709e2 0x19aa024c1d70092) (w 0x18c304819f002a 0x8cc00e8115060a 0x5600c80491146 0x19ac089810f0fc9)) (q (w 0x18c0cf88c3121a 0xd401b8019060a 0xd401b8015045a 0xfc2b584e309ba) (w 0x15c26b80090032 0x2632004c1f30436 0x3c3d688cb0536 0x1d22007c0350f86)))) (q (q (q (w 0xd44c78295034e 0x137426b87cd0fb2 0x243a9800f0ef6 0x15ac02b84e30e72) (w 0x1fc28b80ce802b 0x1f343a480e30b9e 0x1f643bd82110ea6 0x42c285401d8e72)) (q (w 0x1dec2cd80cf05be 0x6240968450806f 0x1ca409f80370a7e 0x15ac00a801d10fe) (w 0x1f340be80350f86 0x13743ec821109ae 0x1d4c007877b04b2 0x15c27187390012))) (q (q (w 0x10f41fe879c802b 0xc200ec7c30e52 0x140c15f833d0106 0x8ac261823f0272) (w 0x1fcc31888a700f2 0x23d442f8861106a 0x148430286030b9a 0x1fc4a882a502c6)) (q (w 0x1ae43a480e30b9e 0x8443e6817d0f86 0x1d4c3bd82590fb2 0x23040ac40318e72) (w 0x13c40d0839d0fae 0x71c1dc8831036e 0x5e00c81b5002e 0x5f407b898b0a15))))) (q (q (q (q (w 0xde3a9877b04b2 0x12c40ad864300a9 0x1914458807f0cb2 0x5c043879d0a2e) (w 0x64018803707fa 0x135c3e680350f86 0x1dec10880090ea6 0x1ce426e87d9001e)) (q (w 0x5e00a805709c6 0x175417383e90139 0x6a435b803f8aae 0x46430585d10cd2) (w 0x1914006865f0c42 0x1f0c28b853f0a7a 0x243a984d70f9a 0x1f64007877b0422))) (q (q (w 0x15c271873909ba 0x12600b87ad006a 0x6a435b8139007d 0x188430585d10cd2) (w 0x96410886450cbe 0x6a409c80a4807f 0x96432f860b0ba2 0x1a54053894a8097)) (q (w 0x5435b82df0772 0x5c0188049006e 0x243a9800f0ef6 0xd43e184e30e72) (w 0x135c3e684dd0fb2 0x3bc2f4403780ae 0x1404e808f016e 0x5742ea85d70466)))) (q (q (q (w 0x181c4a881a902b6 0xd9c01b862f0c56 0x1484291804b0986 0x1f0c35c8031007e) (w 0x84426b87cd02fa 0x1dec12c84dd0fb2 0x1ce40048753001e 0xd400a805709c6)) (q (w 0x6400880170f5a 0x86c01a8017131e 0x2601a898e800b 0x24007c3fd0075) (w 0x7e40cc40098e52 0x131c1b9836f036e 0x86c00c85370992 0x24002811b0e62))) (q (q (w 0xa2400e400980ae 0x5600280350ae6 0x543d686b31319 0x5600280350f86) (w 0x3e0078035044d 0x15cc2d482950061 0x3c39487310ada 0x1402b8035002a)) (q (w 0x1602b88910012 0x1f842c083ff0f75 0x16002818b000a 0x7b2004c0a1055d) (w 0x3e0e38903029a 0x112c0238083003d 0x19c43f982bd0dfa 0x2184114867b0ba2)))))) (q (q (q (q (q (w 0x33200ac25d0ce6 0xb3417783350b6e 0x1e8200bc14704fa 0x10a40ab88b30902) (w 0x149428e822102e2 0x663c880870a42 0x8200ec2c50209 0x211436e85ab0a5a)) (q (w 0xba4016831c803f 0x19ec2e886710fe6 0x154c1e6818c8043 0xc625d806b018a) (w 0x27431e85c10079 0x141c10785210ab2 0x84c010803100b2 0x1e44230845f0d56))) (q (q (w 0x23140dc865d10be 0x1ee42b486730cf2 0x1f1201ac5010022 0x824470800d025a) (w 0xee21487a0806f 0x1c8c10f806f0f22 0x9a413a87510e8a 0x1ee42b4855b049e)) (q (w 0xec3dc403f8022 0xa4411740478022 0x12615a815b0e6a 0x12432784d5118d) (w 0x14041a980590c7e 0x1aac162843b03a6 0x19e4462867310be 0x1e0c00387750ab6)))) (q (q (q (w 0x1ee42218723087e 0x25643a840498022 0x1ee422187230092 0x12615a815b0022) (w 0x110c3c180070e45 0x1e00887b9087e 0x12e36e81e31089 0xa8200fc01f0d85)) (q (w 0xad40248791043e 0x1260ad8011062e 0x8ec1088841030d 0xb417485f90642) (w 0x7bc29581550cc6 0x19cc42f825d0a02 0x19c43f98679118a 0xb62ad867b0ba2))) (q (q (w 0xb2027c8410475 0x443dc85790aee 0x193c46383cf005b 0x156c33c88c50a02) (w 0x16f202ac0110f72 0x251c0e280578222 0xb7c031c5a304ce 0x17d42f581870476)) (q (w 0x251a032c22502d6 0x5424c82df0b7a 0x6c08483b301b6 0x1d1416080b5004a) (w 0x153c25a84b300ca 0x217c3af825d062e 0x19c43f986731096 0x17428b80550f66))))) (q (q (q (q (w 0x14943de851d0f6a 0x156410786ab0afa 0x2314280802d079e 0x443dc855b0cf2) (w 0x22ec1118018802b 0x53c02782df0632 0xb41e78559002a 0x212c42f825d0a02)) (q (w 0x1fcc33c88c50ce6 0x443dc855b0ce2 0x1ed429b8062802b 0x25ac16f87bd0af2) (w 0x97418b8841009e 0x19c43f9867310be 0x6600887b90ab6 0x1b74422853700c9))) (q (q (w 0x217c12e8317096a 0x15433887f30ce6 0x155400c820b0a0e 0x156c33c88c5002a) (w 0x14042be875f0f66 0x662a780110f72 0x6c084807701b5 0xb0405a80250042)) (q (w 0x12cc00c83b10e8a 0x1554464820b096a 0x97428080150a0e 0x19cc425885f0d56) (w 0x1ee42ad8679118a 0x42401140158022 0x217c12e8169016a 0x72433887f30ce6)))) (q (q (q (w 0x19e446285010cba 0x127423140198ab6 0x15442088323003a 0x17c400c8039006a) (w 0x162c01080310bde 0x174432e88c504ba 0x12d433c817f0cf6 0x217c00a84b30762)) (q (w 0x443dc855b0ce6 0xba4062401b8a02 0xb140a080591026 0x6c45d82c3004a) (w 0x212c12e86ab0762 0x12cc0bf86710fe6 0x19e4462865d0392 0x19cc42f8015096a))) (q (q (w 0x443dc85010ab6 0x9416281408037 0x76a00ec5011176 0x162c01080310032) (w 0x2314425825d003a 0x12d433c817f0cba 0x14042ad867310be 0x1c8c059809c8033)) (q (w 0x5ac024823d0bea 0x22ec01283190e8a 0x156410780190766 0x8e4355801b118e) (w 0x19c43f9884b04ba 0x231432e81c902fe 0x217c00a84b50cf2 0x1ee4280855b0ce6))))))))) (q (q (q (q (q (q (q (w 0x5842e440198022 0x1cd200dc50104d2 0x1ee433c86bd007e 0x1343c8401d8022) (w 0x1ee434f84130e46 0x15c2cd40218022 0x9ec06b83050df6 0x1341fe80be804b)) (q (w 0x8fc11d8319006a 0x1d7c012875104ba 0x8433887f30afa 0x15dc3de83170a9e) (w 0x6c3a2815b0966 0x156432984b51082 0x154c28b88c70e6a 0x443dc801d118a))) (q (q (w 0xec42ac401b8a02 0x86162831900b2 0x6c208838306a9 0x8445d80350766) (w 0x8ec174806b0c72 0x130c42587f302be 0x19c425984b5093e 0x197400181810ce6)) (q (w 0x642b48653118a 0x1aac280801d002a 0xe00887b904ba 0x1e4200ac0b901bd) (w 0x12c3a84019808e 0x6406c86c08037 0x1d441348775049e 0x1ee4137872304ae)))) (q (q (q (w 0x116411140198022 0x1d4400c86c305de 0x9b412b87750e6a 0x443dc874504d2) (w 0xff40134019849e 0x1ec400980110f72 0x8600887b90027 0x1c8c3ba80170ea1)) (q (w 0x1cd413b827304c2 0xea00bc0110f72 0x64010801700de 0x5e00887b9049e) (w 0x1d4412e80070ee9 0x6400887b9002e 0x98c00d8774800f 0x1ee4003872304ea))) (q (q (w 0x1e11680210022 0x9d439a821f0e45 0x5e00887b904e6 0x1dd4111816d0d85) (w 0x640038791002e 0xc441fa81e48037 0x1b4402082d708d6 0x59445686bf03c2)) (q (w 0x1c8c3a88147014e 0x6c39a827704c2 0x1c3c880170eea 0x1ee412780190042) (w 0x150400640078022 0x16bc0a281250406 0x6600f87ba802f 0x341ce834301e5))))) (q (q (q (q (w 0x6e0e281bf00b6 0x1eec42282150db9 0x961e4811c8043 0xb6088853f042d) (w 0x1ee4010855b0ee9 0xc634686750022 0xb641b802d0f79 0x30201ac1111089)) (q (w 0x20dc3de40398602 0x120421987a08077 0xfe00887b90076 0x7d439a89070f65) (w 0xfc3c183f701fe 0xec2ca830b0ea2 0xd416f80110f72 0x1dd400187ba8077))) (q (q (w 0xd418587510042 0x6da01fc03b0f6e 0x19c06387b306f2 0xe43a8803110d2) (w 0xec01f87bd092e 0xd403881ff03f6 0x843ba82df0262 0x99a018c02d08ea)) (q (w 0x15f43af8217038a 0x444018802d0f76 0x1eda016c1bb0f7a 0x1dd43a88003003e) (w 0x85a001c7bb0042 0x15f43af80d70a6e 0x20dc01687bd0f76 0x21040c2401f8006)))) (q (q (q (w 0x8042fd88510232 0x15f43af80d70a2e 0x19740bf87bd0392 0x742bb8653118a) (w 0xb43dd80070a02 0x1edc01087750472 0x85c00887b90f66 0xe001801f0032)) (q (w 0x4b2003c12d004d 0x6649480d7038a 0x443dc80030025 0x162bd80048007) (w 0xa007c7e5001d 0x3a002c00b000a 0x2e3358903021e 0x802007c1750189))) (q (q (w 0xc0407e40118086 0x140684013838a 0x56c0bc86e2803b 0x217c3f984b50476) (w 0x13e42ad86730ce2 0x1f743bd825d05be 0x8b417a80030af6 0x196c002801d108a)) (q (w 0x211401787530772 0x74001857b045a 0x9743fa855a803f 0x5e40d8877b0043) (w 0x1d4c3ee822d108a 0x1400e80030af6 0xbe01387dc805b 0x15ec0174031800a)))))) (q (q (q (q (q (w 0xd6002802f8006 0x168c2af82050259 0x26401a8037806e 0xe600e822d108a) (w 0x1eb405d80b9001d 0xc2400683cb036a 0x8f408b8039060e 0x1fcc2e884b50966)) (q (w 0x19ec0c1818110be 0x156c01086730ce2 0xb406a877b04ba 0x7c35c822d108a) (w 0x1d4c0d7810309f2 0xc2bd87dd0f9a 0xc2007c005003a 0xc2bd8179006e))) (q (q (w 0x8b442282df0132 0x1b4331402d803a 0x174c42883d10a52 0x97417382e9005a) (w 0x20dc27580d50ef6 0x1f742a7822d108a 0x1400e80030af6 0x15ec3a987cd001e)) (q (w 0x1e2a007c01d0006 0x2004222859711de 0x8b4422800f0132 0x74001857b0fba) (w 0x73c083400f800a 0x8340cb841d0a26 0xc2bd87dd0336 0x211411680d70472)))) (q (q (q (w 0x3d2016c005003a 0x714314819f04fa 0x21c44948019021a 0x143ee841d039e) (w 0x4c2a380268033 0x166c2ae802d0032 0x8e418280d7046e 0x1f741168845001e)) (q (w 0xc2bd84f9003e 0x143c28681af003a 0xafc09a400f800a 0x17d4040879b01ca) (w 0x2743c5879d0046 0x1ca419d834f069a 0x205409980bb0866 0x217c25980210d72))) (q (q (w 0x19e446281ef0ce6 0x172433d85d1022e 0x19c43f9823d0162 0x241c39c825d0ab6) (w 0x47a009c0050fba 0x16f41fe847f017a 0x15ec1168845019e 0x61a00cc0050006)) (q (w 0x17c0aa85ff0bf6 0x643d680bb0026 0x12cc0f7823d0162 0x54442f88c50fe6) (w 0x8433986790ce2 0xf2c12e855b0b92 0xc2417a800d0ef6 0x20dc27582df060e))))) (q (q (q (q (w 0x11400f822d108a 0x74001857b0fba 0x15c2d14013800a 0x4c42280050b36) (w 0x6627c800f0ea6 0x74001857b00e2 0x1400e802e8043 0x8c2d781ac8047)) (q (w 0x1d4c00988450042 0x3c00e80030af6 0x168a010c07109f2 0x21140388021025a) (w 0xc2bd87530026 0x8627c800f003a 0x24ca011c01f0369 0x5ec156402d8446))) (q (q (w 0x4c3eb822d038a 0x15ec27c800f0ea6 0x62017c01d0006 0xbc00e80030af6) (w 0x1ce41f3878a8033 0x10cc05880350e52 0xbb411e8815120e 0x5fc0e480610c4e)) (q (w 0x1eb43ee8589106e 0x231418b80030af6 0x9a018c0050cba 0x211401887cd002e) (w 0x19c43f986790232 0x74001857b0fba 0x15ec3ee8569000a 0x5e002801d0006)))) (q (q (q (w 0x1d24423812b0b45 0x3400c801704ae 0x4c0108023005e 0x13e411688450ea6) (w 0x15ec3ee800f008a 0x4e002801d0006 0x23420e809f000d 0xc2bd87dd03c6)) (q (w 0x1400e8845045a 0x16f4240802c802f 0x4c06b88b5002e 0x1f741168845001e) (w 0x7c00e80030af6 0x246a007c00509f2 0x4e00280030af6 0x88c19f834f023d))) (q (q (w 0x5cc0998181002a 0x5e405d80290f9a 0x19c43f9823b047a 0x6d43d680130ce6) (w 0xb7c00f839b0d72 0x1dec12e83d90796 0x35c3a987dd05ea 0xc2400680030af6)) (q (w 0x8b427881c5108a 0x1400e800f09de 0x342d18844801b 0x211c3a4400d803a) (w 0x5e12e82570ef6 0x8b4278801b09dd 0x3e00e800f003e 0x21144068111000d))))))) (q (q (q (q (q (w 0xc2bd87dd045a 0x14007800d003a 0x3645b81bc800f 0x6f432e86790025) (w 0x211400385370a2e 0x3e00e80030af6 0x91c126824f0d51 0x6600285170fba)) (q (w 0x15ec3ee84011265 0x101c002801d0006 0x1400b87dc8037 0x30c0658194802f) (w 0x5c3a98247003f 0x8b41008309049e 0x15ec42280070fba 0x5e002801d0006))) (q (q (w 0x1c3ee801f0401 0x2114001857b0ea6 0x1d4c00c8005003a 0x1f3411682010612) (w 0x15ec42280070a6e 0x9a00fc01d0006 0x1c3ee8201090a 0x74001857b108a)) (q (w 0x6740d24021800a 0x1c5c06481948047 0x1f7410088bd038e 0xc2bd8845000e) (w 0x9e002801d045a 0x1ae43d688b70045 0x11410081190a2e 0x14dc3e687dd0a5a)))) (q (q (q (w 0xc2bd8845000e 0x6d4014c005003a 0x804184866b00fa 0x741168845000e) (w 0x3c1c883e4805b 0x9409b83b70846 0x4ac05080f10cde 0x14f4100801f005a)) (q (w 0x211400385370f9a 0x7411680030af6 0x1d22012c01b004e 0x97412b877b059a) (w 0xbe00c8753005b 0x80418487dd004a 0x211400385370f9a 0x7411680030af6))) (q (q (w 0x96002801b004e 0x6c01289030011 0x8b400382010612 0x24d2012c01d108a) (w 0x1ca419a85af103a 0x95c131877b0e92 0x143ee824f04ba 0x48400c8753001e)) (q (w 0x1f341b182af024e 0xc24001857b0a6e 0x211411680070402 0xd8c0064031803a) (w 0x1c29b87dd0a2e 0x74001857b108a 0x49c017400d800a 0xc24018800d002e))))) (q (q (q (q (w 0x1f343ee822d0402 0x15ec42280070a6e 0x36002801d0006 0xb6002802d0fb9) (w 0x1d4c3508127002d 0xc24001857b005a 0x14dc273822d0402 0x7442280070a5a)) (q (w 0x50c0724017800a 0xbe04780910e52 0xbc0d281b50f59 0x139408c86b900a2) (w 0x145c428818309ce 0x19743398861003e 0xc2400585690cf2 0x1d2440d822d0402))) (q (q (w 0x1f343ee852d002e 0x15ec42280070a6e 0x1415a801d0006 0x1c0c880208017) (w 0x212010c01d108a 0x3a407683550126 0xf42a981d10136 0x27431d86410bea)) (q (w 0x541b4836700da 0x217c0c181810046 0x5421187ac802b 0x126411281cf075e) (w 0x197401080510016 0xcc3398679118a 0x1ae43bd856910a2 0x80418481190a2e)))) (q (q (q (w 0x1f343ee8045045a 0xe0400680030af6 0x1c296853709ca 0x5c00f801d108a) (w 0x12e4050400b800a 0x167419680110552 0x56c0bc86e30042 0xb343a4802b10a2)) (q (w 0xc2428b800b059e 0x1f343ee822d0402 0x15ec42280070a6e 0x7c15a801d0006) (w 0x140068025002e 0x1400d8026800b 0x240c00d8008800b 0x211400382010612))) (q (q (w 0x16002801d045a 0x12d425f815b00a5 0x19cc33c885f0cba 0x3c00083690026) (w 0x6c21187ad0052 0x4ac00c8753005a 0x13b415688bd0566 0x145c35c800509f2)) (w 0x8b410083090232 0x211400385370f9a 0x3400e80030af6 0x436)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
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
  intro h44 h50 h52 h58 h59 h61 h64 h105 h114 h122 h123 h126
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u71 Z1155 71),(R u121 (R u105 Z2098 105) 121),Z3506⟩,⟨Z368,Z1406,Z2414,Z3874⟩,⟨(R Z631 u69 69),Z1571,(R u50 Z2764 50),Z3996⟩,⟨Z913,Z1799,(R u61 (R u57 Z3117 57) 61),Z4103⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),Z1212,(R u105 Z2211 105),Z3578⟩,⟨Z451,Z1423,Z2477,Z3914⟩,⟨(R u71 Z714 71),(R Z1612 u64 64),Z2812,Z4022⟩,⟨Z949,Z1884,(R Z3262 u123 123),Z4123⟩⟩,⟨⟨Z188,Z1353,(R u44 Z2238 44),Z3696⟩,⟨Z504,Z1494,(R (R Z2617 u49 49) u52 52),Z3942⟩,⟨Z771,(R u65 Z1670 65),Z2849,Z4050⟩,⟨Z1041,(R u70 Z1946 70),Z3318,Z4144⟩⟩,⟨⟨(R u71 Z301 71),Z1384,Z2348,Z3823⟩,⟨Z570,Z1535,Z2692,Z3972⟩,⟨(R u50 Z854 50),(R Z1745 u114 114),Z2906,Z4082⟩,⟨(R u70 Z1100 70),(R u71 Z2003 71),Z3376,(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1168,(R u121 (R u105 Z2106 105) 121),Z3512⟩,⟨(R u65 Z399 65),Z1411,Z2421,Z3879⟩,⟨(R u6 Z651 6),Z1576,(R u50 Z2770 50),Z4004⟩,⟨Z925,Z1831,(R u61 (R u57 Z3124 57) 61),Z4109⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1292 u25 25) u58 58),(R u44 Z2226 44),Z3613⟩,⟨Z466,Z1462,(R Z2484 u108 108),Z3920⟩,⟨(R u71 Z726 71),Z1620,Z2830,(R Z4030 u126 126)⟩,⟨(R Z976 u52 52),Z1895,Z3297,Z4128⟩⟩,⟨⟨(R u70 Z271 70),(R (R Z1372 u89 89) u123 123),(R u44 Z2242 44),Z3746⟩,⟨Z513,Z1500,(R (R Z2642 u113 113) u123 123),Z3950⟩,⟨Z786,(R u105 (R u65 Z1684 65) 105),Z2855,(R Z4061 u126 126)⟩,⟨(R Z1051 u69 69),Z1952,Z3331,Z4154⟩⟩,⟨⟨(R u71 Z309 71),Z1388,Z2359,Z3828⟩,⟨(R Z578 u108 108),Z1540,(R Z2696 u114 114),Z3977⟩,⟨(R u50 Z863 50),Z1763,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4087⟩,⟨(R u7 Z1118 7),Z2019,Z3386,(R u7 Z1118 7)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1181,Z2117,Z3564⟩,⟨Z424,Z1415,Z2427,Z3898⟩,⟨(R u70 Z670 70),Z1584,(R (R Z2800 u114 114) u126 126),(R Z4011 u126 126)⟩,⟨Z931,(R Z1846 u108 108),Z3245,Z4114⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1318 u89 89) u122 122),(R u44 Z2230 44),Z3617⟩,⟨Z474,(R (R Z1479 u89 89) u125 125),(R u50 Z2560 50),Z3928⟩,⟨(R u71 Z732 71),Z1634,Z2839,Z4034⟩,⟨Z986,(R u6 Z1918 6),Z3307,Z4132⟩⟩,⟨⟨(R u70 Z275 70),Z1376,Z2317,Z3778⟩,⟨Z525,Z1510,Z2678,Z3956⟩,⟨(R u1 Z795 1),(R u50 Z1707 50),Z2869,Z4068⟩,⟨(R u6 Z1073 6),(R u7 Z1977 7),Z3339,Z4158⟩⟩,⟨⟨(R u71 Z313 71),Z1392,(R Z2380 u126 126),Z3858⟩,⟨Z609,Z1562,(R (R Z2748 u113 113) u125 125),Z3984⟩,⟨Z882,Z1777,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4091⟩,⟨(R u71 Z1139 71),Z2038,Z3403,(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1200,(R (R Z2169 u108 108) u122 122),Z3572⟩,⟨Z437,Z1419,Z2435,Z3906⟩,⟨Z686,Z1589,Z2807,Z4016⟩,⟨Z939,(R Z1851 u108 108),(R (R Z3258 u123 123) u125 125),Z4119⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1322,(R u44 Z2234 44),Z3633⟩,⟨Z490,Z1485,(R (R (R u50 Z2567 50) u52 52) u58 58),(R Z3935 u126 126)⟩,⟨Z749,Z1639,Z2844,(R Z4046 u126 126)⟩,⟨Z1001,(R u70 Z1938 70),(R Z3312 u126 126),Z4137⟩⟩,⟨⟨(R u70 Z279 70),Z1380,Z2332,Z3786⟩,⟨(R u44 Z540 44),Z1519,Z2682,Z3962⟩,⟨(R (R Z840 u89 89) u113 113),Z1730,(R (R Z2885 u52 52) u64 64),Z4078⟩,⟨(R u70 Z1091 70),(R u71 Z1997 71),Z3353,(R Z4163 u126 126)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1402,Z2410,Z3862⟩,⟨Z622,Z1566,Z2753,Z3990⟩,⟨Z898,Z1786,(R u61 (R u57 Z3110 57) 61),Z4096⟩,⟨(R u71 Z1148 71),Z2060,Z3491,(R u71 Z1148 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u71 Z1156 71),(R u121 (R u105 Z2100 105) 121),Z3508⟩,⟨(R u1 Z370 1),Z1408,Z2416,Z3875⟩,⟨Z633,Z1572,(R u50 Z2765 50),Z3997⟩,⟨Z916,Z1800,(R u61 (R u57 Z3118 57) 61),Z4104⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1213,(R (R Z2221 u108 108) u123 123),Z3579⟩,⟨Z457,Z1426,Z2481,Z3916⟩,⟨(R u71 Z720 71),(R Z1613 u64 64),Z2813,Z4023⟩,⟨Z950,Z1886,(R (R Z3263 u123 123) u125 125),Z4124⟩⟩,⟨⟨Z189,Z1365,(R u44 Z2239 44),Z3708⟩,⟨Z506,Z1496,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3944⟩,⟨Z772,(R u65 Z1673 65),Z2850,Z4052⟩,⟨Z1043,(R u70 Z1947 70),Z3319,(R Z4145 u126 126)⟩⟩,⟨⟨(R u71 Z302 71),Z1385,Z2351,Z3825⟩,⟨Z574,Z1536,Z2693,Z3974⟩,⟨Z856,Z1746,Z2909,Z4084⟩,⟨(R u70 Z1102 70),(R u71 Z2004 71),Z3382,(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1172,(R u121 (R u105 Z2107 105) 121),Z3515⟩,⟨(R u105 (R u65 Z403 65) 105),Z1412,Z2422,Z3881⟩,⟨(R u70 Z661 70),Z1578,(R u50 Z2771 50),Z4006⟩,⟨Z926,Z1835,(R u61 Z3168 61),(R Z4111 u126 126)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1293 u25 25) u58 58),(R u44 Z2227 44),Z3614⟩,⟨Z468,Z1468,Z2485,Z3921⟩,⟨(R u71 Z727 71),Z1626,Z2832,Z4031⟩,⟨(R Z977 u52 52),(R Z1900 u69 69),Z3298,Z4129⟩⟩,⟨⟨(R u70 Z272 70),(R Z1373 u123 123),(R u44 Z2243 44),Z3756⟩,⟨Z519,Z1505,(R (R Z2644 u113 113) u123 123),Z3951⟩,⟨Z789,Z1693,Z2856,Z4062⟩,⟨(R Z1053 u69 69),Z1958,Z3333,Z4155⟩⟩,⟨⟨(R u71 Z310 71),Z1389,Z2366,Z3829⟩,⟨(R Z579 u108 108),Z1541,Z2700,Z3978⟩,⟨Z866,Z1773,Z3096,(R Z4088 u126 126)⟩,⟨(R u7 Z1120 7),Z2025,Z3388,(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1184,(R u44 Z2128 44),Z3566⟩,⟨Z428,Z1416,Z2430,Z3901⟩,⟨(R u70 Z674 70),Z1585,(R (R Z2801 u114 114) u126 126),(R Z4012 u126 126)⟩,⟨Z933,(R Z1847 u108 108),Z3246,Z4115⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1319 u89 89) u122 122),(R u44 Z2231 44),Z3619⟩,⟨Z480,(R (R Z1480 u89 89) u125 125),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3930⟩,⟨Z735,Z1635,Z2840,Z4037⟩,⟨Z990,(R u6 Z1923 6),Z3308,Z4134⟩⟩,⟨⟨(R u70 Z276 70),Z1377,(R Z2326 u125 125),Z3780⟩,⟨Z526,Z1512,Z2679,Z3958⟩,⟨(R u65 Z821 65),(R u50 Z1710 50),(R (R Z2880 u52 52) u64 64),(R Z4075 u126 126)⟩,⟨(R u6 Z1074 6),(R u71 Z1991 71),Z3341,Z4159⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1393,(R Z2381 u126 126),Z3859⟩,⟨Z612,Z1563,(R Z2750 u125 125),Z3986⟩,⟨(R Z894 u114 114),Z1778,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4092⟩,⟨(R u71 Z1142 71),Z2042,Z3415,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨Z35,Z1202,Z2170,Z3574⟩,⟨Z440,Z1420,(R u44 Z2446 44),Z3908⟩,⟨(R u7 Z691 7),(R Z1609 u64 64),Z2808,Z4018⟩,⟨Z942,Z1852,(R (R Z3259 u123 123) u125 125),Z4120⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1344 u25 25) u59 59),(R u44 Z2235 44),Z3641⟩,⟨Z493,Z1488,Z2594,(R Z3936 u126 126)⟩,⟨Z751,Z1640,Z2845,Z4047⟩,⟨Z1002,(R u70 Z1940 70),(R Z3314 u126 126),(R Z4138 u126 126)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1381,Z2335,Z3787⟩,⟨Z554,(R Z1531 u126 126),Z2683,Z3964⟩,⟨Z845,(R Z1742 u114 114),Z2890,Z4079⟩,⟨(R u70 Z1093 70),(R u71 Z1999 71),Z3372,Z4164⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1403,Z2411,Z3864⟩,⟨Z625,Z1567,(R u50 Z2754 50),Z3992⟩,⟨Z905,Z1789,(R u61 (R u57 Z3111 57) 61),(R Z4100 u126 126)⟩,⟨(R u71 Z1150 71),Z2061,Z3498,(R u71 Z1150 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1158,(R u121 (R u105 Z2102 105) 121),Z3509⟩,⟨(R (R Z391 u25 25) u41 41),Z1409,Z2418,Z3876⟩,⟨(R u6 Z648 6),Z1573,(R u50 Z2766 50),Z3998⟩,⟨Z919,(R u44 Z1810 44),(R u61 (R u57 Z3122 57) 61),Z4105⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1269,(R u44 Z2224 44),Z3598⟩,⟨Z459,Z1428,(R Z2482 u108 108),Z3917⟩,⟨(R u71 Z721 71),Z1617,Z2814,Z4024⟩,⟨Z951,Z1890,Z3295,Z4126⟩⟩,⟨⟨Z190,(R (R Z1370 u89 89) u123 123),(R u44 Z2240 44),Z3722⟩,⟨Z507,Z1497,Z2627,Z3946⟩,⟨Z777,(R u65 Z1679 65),Z2853,Z4054⟩,⟨Z1045,(R u70 Z1949 70),Z3320,Z4146⟩⟩,⟨⟨(R u71 Z303 71),Z1386,Z2356,Z3826⟩,⟨(R Z575 u108 108),Z1537,(R Z2694 u114 114),(R Z3975 u126 126)⟩,⟨(R u50 Z858 50),Z1754,Z2910,Z4085⟩,⟨(R u70 Z1103 70),Z2005,Z3384,(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1174,(R u121 (R u105 Z2109 105) 121),Z3546⟩,⟨(R u65 Z405 65),Z1413,Z2424,Z3883⟩,⟨(R u70 Z664 70),Z1579,Z2782,Z4008⟩,⟨Z928,Z1837,(R (R Z3184 u58 58) u64 64),Z4112⟩⟩,⟨⟨Z88,Z1312,(R u44 Z2228 44),Z3615⟩,⟨Z469,(R (R Z1476 u89 89) u125 125),(R Z2486 u108 108),Z3922⟩,⟨(R u71 Z729 71),Z1629,Z2834,Z4032⟩,⟨Z978,(R Z1901 u69 69),Z3299,(R Z4130 u126 126)⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1374 u89 89) u123 123),(R u105 Z2309 105),Z3775⟩,⟨Z522,Z1508,(R Z2645 u123 123),Z3952⟩,⟨Z791,(R u50 Z1699 50),Z2857,Z4063⟩,⟨(R u6 Z1069 6),(R u7 Z1965 7),Z3335,(R Z4156 u126 126)⟩⟩,⟨⟨(R u71 Z311 71),Z1390,Z2368,Z3830⟩,⟨Z587,Z1558,Z2730,Z3980⟩,⟨Z873,Z1774,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4089⟩,⟨(R u7 Z1129 7),Z2028,Z3390,(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1194,(R u44 Z2132 44),Z3568⟩,⟨Z431,Z1417,Z2433,Z3902⟩,⟨(R u70 Z676 70),Z1586,(R (R Z2805 u114 114) u126 126),Z4013⟩,⟨Z935,(R Z1849 u108 108),Z3247,Z4117⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1320 u89 89) u122 122),(R u44 Z2232 44),Z3620⟩,⟨Z484,Z1481,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3932⟩,⟨Z739,Z1636,Z2841,Z4039⟩,⟨Z998,(R u6 Z1925 6),Z3309,Z4135⟩⟩,⟨⟨(R u70 Z277 70),Z1378,Z2329,Z3783⟩,⟨Z527,Z1513,Z2680,Z3960⟩,⟨(R u65 Z824 65),Z1715,(R (R Z2881 u52 52) u64 64),Z4076⟩,⟨(R u70 Z1086 70),(R u71 Z1993 71),Z3351,(R Z4160 u126 126)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1394,Z2382,Z3860⟩,⟨Z616,Z1564,(R (R Z2751 u113 113) u125 125),Z3987⟩,⟨(R Z896 u114 114),Z1780,(R (R Z3103 u108 108) u123 123),Z4093⟩,⟨(R u71 Z1144 71),Z2048,Z3488,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1207,(R (R Z2196 u41 41) u59 59),Z3575⟩,⟨Z443,Z1421,Z2450,Z3910⟩,⟨(R u7 Z694 7),(R Z1610 u64 64),Z2809,Z4019⟩,⟨Z945,Z1881,(R (R Z3260 u123 123) u125 125),(R Z4121 u126 126)⟩⟩,⟨⟨Z163,(R (R Z1345 u25 25) u59 59),(R u44 Z2236 44),Z3689⟩,⟨Z501,Z1492,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3938⟩,⟨Z755,(R u1 Z1644 1),Z2846,Z4048⟩,⟨Z1003,(R u70 Z1941 70),(R Z3316 u126 126),Z4139⟩⟩,⟨⟨(R u7 Z297 7),Z1382,Z2341,Z3789⟩,⟨Z555,(R Z1533 u126 126),Z2690,Z3968⟩,⟨(R u50 Z849 50),(R Z1743 u114 114),Z2896,Z4080⟩,⟨(R u70 Z1095 70),(R u71 Z2000 71),Z3373,(R Z4165 u126 126)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1404,Z2412,Z3866⟩,⟨(R Z627 u69 69),Z1569,Z2755,Z3993⟩,⟨Z907,Z1794,(R u61 (R u57 Z3112 57) 61),Z4101⟩,⟨(R u71 Z1152 71),(R u121 (R u105 Z2093 105) 121),Z3501,(R u71 Z1152 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1163,(R u121 (R u105 Z2104 105) 121),Z3510⟩,⟨(R u65 Z396 65),Z1410,Z2420,Z3877⟩,⟨(R u6 Z650 6),Z1575,Z2768,Z4000⟩,⟨Z921,Z1828,(R u61 (R u57 Z3123 57) 61),Z4107⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1291 u25 25) u58 58),(R u44 Z2225 44),Z3610⟩,⟨Z463,Z1457,(R Z2483 u108 108),Z3918⟩,⟨(R u71 Z723 71),Z1619,Z2817,Z4026⟩,⟨(R Z973 u52 52),Z1892,Z3296,Z4127⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1371 u89 89) u123 123),(R u44 Z2241 44),Z3743⟩,⟨Z510,Z1499,(R (R Z2641 u113 113) u123 123),Z3948⟩,⟨Z784,(R u105 (R u65 Z1681 65) 105),Z2854,Z4055⟩,⟨Z1048,(R u70 Z1951 70),Z3328,Z4153⟩⟩,⟨⟨(R u71 Z308 71),Z1387,Z2357,Z3827⟩,⟨(R Z577 u108 108),Z1539,(R Z2695 u114 114),(R Z3976 u126 126)⟩,⟨(R u50 Z860 50),Z1760,Z3052,Z4086⟩,⟨(R u7 Z1116 7),Z2011,Z3385,(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1178,(R u105 Z2112 105),Z3563⟩,⟨Z421,Z1414,Z2425,Z3897⟩,⟨(R u70 Z667 70),Z1581,Z2783,Z4010⟩,⟨Z929,Z1841,(R (R Z3236 u59 59) u64 64),Z4113⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1317 u89 89) u122 122),(R u44 Z2229 44),Z3616⟩,⟨Z472,(R (R Z1477 u89 89) u125 125),(R Z2487 u108 108),Z3924⟩,⟨(R u71 Z730 71),Z1633,Z2837,Z4033⟩,⟨Z984,Z1905,Z3300,Z4131⟩⟩,⟨⟨(R u70 Z274 70),Z1375,(R u105 Z2315 105),Z3776⟩,⟨Z524,Z1509,(R (R Z2646 u113 113) u123 123),Z3954⟩,⟨Z792,(R u50 Z1701 50),Z2859,Z4066⟩,⟨(R u6 Z1071 6),(R u7 Z1968 7),Z3337,Z4157⟩⟩,⟨⟨(R u71 Z312 71),Z1391,(R Z2379 u126 126),Z3854⟩,⟨Z593,Z1561,(R (R Z2747 u113 113) u125 125),Z3982⟩,⟨Z876,Z1775,(R (R Z3100 u122 122) u123 123),Z4090⟩,⟨(R u7 Z1130 7),Z2033,Z3401,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1196,(R (R Z2142 u41 41) u58 58),Z3570⟩,⟨Z433,Z1418,Z2434,Z3904⟩,⟨(R u70 Z679 70),Z1587,Z2806,Z4014⟩,⟨Z937,(R Z1850 u108 108),Z3257,Z4118⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1321 u122 122),(R u44 Z2233 44),Z3623⟩,⟨Z486,Z1482,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3934⟩,⟨Z745,Z1638,Z2843,Z4043⟩,⟨Z1000,(R u70 Z1935 70),Z3310,Z4136⟩⟩,⟨⟨(R u70 Z278 70),Z1379,Z2330,Z3784⟩,⟨(R u44 Z534 44),Z1518,Z2681,Z3961⟩,⟨(R u65 Z830 65),Z1720,(R (R Z2884 u52 52) u64 64),Z4077⟩,⟨(R u70 Z1089 70),(R u71 Z1994 71),Z3352,Z4161⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1395,Z2409,Z3861⟩,⟨Z618,Z1565,(R (R Z2752 u113 113) u125 125),Z3988⟩,⟨(R Z897 u114 114),Z1784,(R u61 (R u57 Z3106 57) 61),Z4094⟩,⟨(R u71 Z1146 71),Z2054,Z3489,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1210,(R u105 Z2207 105),Z3577⟩,⟨Z450,Z1422,Z2464,Z3912⟩,⟨(R u7 Z703 7),(R Z1611 u64 64),Z2811,Z4021⟩,⟨Z947,Z1883,(R Z3261 u125 125),Z4122⟩⟩,⟨⟨Z187,(R (R Z1346 u25 25) u59 59),(R u44 Z2237 44),Z3690⟩,⟨Z503,Z1493,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3941⟩,⟨Z758,(R (R Z1661 u41 41) u49 49),Z2847,Z4049⟩,⟨Z1039,(R u70 Z1944 70),Z3317,Z4142⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1383,Z2346,Z3792⟩,⟨Z564,Z1534,Z2691,Z3970⟩,⟨(R u50 Z852 50),(R Z1744 u114 114),Z2900,Z4081⟩,⟨(R u70 Z1099 70),(R u71 Z2002 71),Z3375,Z4166⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1405,Z2413,Z3868⟩,⟨(R Z628 u69 69),Z1570,(R u50 Z2758 50),Z3994⟩,⟨Z911,Z1798,(R u61 (R u57 Z3116 57) 61),Z4102⟩,⟨(R u71 Z1153 71),(R u121 (R u105 Z2096 105) 121),Z3505,(R u71 Z1153 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
