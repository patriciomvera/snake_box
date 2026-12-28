import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2435963 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 138551351017536) (lf 286727) (lf 286727)) (lf 106114751783085) (lf 12617996333166656798742) (lf 3383707)) (node (lf 5570256915) (lf 11584825526706189451290) (lf 139103053766861) (lf 3342661)) (node (lf 4228128799) (lf 7084410014100092207262) (lf 1603340847549022244) (lf 11274616837)) (node (lf 792726454291169416) (lf 120410282221763) (lf 140203773452463) (lf 917528))) (node (node (node (lf 303109) (lf 1736816) (lf 303109) (lf 303109)) (lf 11363464596172608667668) (lf 53332287234073) (lf 3277077)) (node (lf 47832446984211) (lf 68723570860061) (lf 69825364418591) (lf 3318163)) (node (lf 14966579351) (lf 9445602263833815416992) (lf 925737) (lf 15704563818)) (node (lf 129205167055019) (lf 14027432133) (lf 138555109834932) (lf 139649252048936))) (node (node (node (lf 79791760605864921497911300) (lf 138553095848026) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737953558581) (lf 51133398278171) (lf 3309863)) (node (lf 1269787) (lf 9298010295745849426076) (lf 140202699579599) (lf 3482023)) (node (lf 11476967587) (lf 954875284410613892) (lf 130857655943338) (lf 1736711)) (node (lf 15906218155) (lf 13893198023) (lf 210015244632126) (lf 105565330604086))) (node (node (node (lf 1433759) (lf 16912449648) (lf 1433759) (lf 1433759)) (lf 66524279021593) (lf 122060489179290) (lf 3408183)) (node (lf 1946378261) (lf 69823216672815) (lf 141302345490649) (lf 3375485)) (node (lf 56628540203047) (lf 114912455614601) (lf 1957999) (lf 917521)) (node (lf 11879702695) (lf 6107619411) (lf 1157564759124213952) (lf 123157785346106)))) (node (node (node (node (lf 1204357) (lf 123158724870216) (lf 1204357) (lf 1204357)) (lf 3691421747) (lf 122609976533143) (lf 3244301)) (node (lf 84672462880915) (lf 855787295844155546) (lf 9298167940976408625308) (lf 3293515)) (node (lf 6375596059) (lf 11806208975238779568176) (lf 15973802150) (lf 12214902838)) (node (lf 1400875) (lf 129207314768067) (lf 7584210993) (lf 98967321215016))) (node (node (node (lf 1351813) (lf 119861129461846) (lf 1351813) (lf 1351813)) (lf 11437260579666835947542) (lf 119311441764553) (lf 3408153)) (node (lf 118208171532435) (lf 68723570810925) (lf 140202833862875) (lf 3440993)) (node (lf 53330676293661) (lf 6644359235) (lf 8121098313) (lf 16644087928)) (node (lf 1053944579064422562) (lf 15906611405) (lf 17249018041) (lf 109963242962996))) (node (node (node (lf 237573) (lf 15033303136) (lf 237573) (lf 237573)) (lf 35737953558553) (lf 12765570287955625001034) (lf 3260715)) (node (lf 10404224882845128286226) (lf 35738356244511) (lf 9371954918370892693662) (lf 3506547)) (node (lf 29139809902627) (lf 98531217785703672605851654) (lf 8389501035) (lf 15704580202)) (node (lf 12684992677) (lf 16040714439) (lf 140203773386943) (lf 119858981978166))) (node (node (node (lf 139273) (lf 139654889193596) (lf 139273) (lf 139273)) (lf 136902151184567) (lf 53332555816989) (lf 3359035)) (node (lf 6241361941) (lf 106115691405471) (lf 9445746397715736690848) (lf 3473789)) (node (lf 127005875314855) (lf 7969930299079227113608) (lf 69826572574767) (lf 11274616856)) (node (lf 16040452267) (lf 6107586579) (lf 3195139) (lf 136351925076026)))) (node (node (node (node (lf 1335431) (lf 136352864600136) (lf 1335431) (lf 1335431)) (lf 3959873587) (lf 122060220711062) (lf 3162383)) (node (lf 10182728842672787832836) (lf 35738222026805) (lf 69825498701911) (lf 3359063)) (node (lf 10805829787) (lf 106115691389089) (lf 925799) (lf 13422362629)) (node (lf 10994520702001000833058) (lf 6241755211) (lf 811059) (lf 14228455464))) (node (node (node (lf 319495) (lf 14362214486) (lf 319495) (lf 319495)) (lf 105015777091735) (lf 123709622493385) (lf 3195163)) (node (lf 963857191810515078) (lf 106115557187741) (lf 123710025162911) (lf 3424613)) (node (lf 123708011454623) (lf 111063963566275) (lf 61030076801067) (lf 196615)) (node (lf 3288703013) (lf 7449747535) (lf 208915598770236) (lf 123157382692916))) (node (node (node (lf 1679533) (lf 128658296356966) (lf 1679533) (lf 1679533)) (lf 35737953542185) (lf 122610379350219) (lf 3244337)) (node (lf 120409073885339) (lf 69823350956087) (lf 53332690051105) (lf 3408249)) (node (lf 3557138469) (lf 127007486189767) (lf 68727060930605) (lf 16644104312)) (node (lf 3288719403) (lf 62128917192781) (lf 140203706269886) (lf 12214730806))) (node (node (lf 1319057) (lf 1116998273120780468) (lf 68725987057693) (lf 3350935)) (node (lf 12684861595) (lf 140200686117023) (lf 811043) (lf 3383707)) (node (lf 6715398561535624495238) (lf 1663051) (lf 69826438291503) (lf 12885426200)) (node (lf 8781505959783715651750) (lf 14564368533) (lf 3293443) (lf 14228652096)))) (node (node (node (node (lf 1597603) (lf 14631469146) (lf 1597603) (lf 1597603)) (lf 11363464596172608782372) (lf 53332287348761) (lf 3293455)) (node (lf 1237015) (lf 33539064504365) (lf 69825364451415) (lf 3359067)) (node (lf 10671579287) (lf 7121298999747529801888) (lf 7584145481) (lf 14362001413)) (node (lf 102815948431523) (lf 14027432139) (lf 2040021) (lf 128654135607336))) (node (node (node (lf 1368199) (lf 123159932829786) (lf 1368199) (lf 1368199)) (lf 101167352037526) (lf 1117015867454570696) (lf 3211553)) (node (lf 84628054252200188107210772) (lf 106115557138605) (lf 140202699612375) (lf 3457387)) (node (lf 2617548835) (lf 117111747289283) (lf 130307900137643) (lf 12214919222)) (node (lf 90673421238059478307651620) (lf 100949364644900102929465414) (lf 1711436585126035516) (lf 136351522422836))) (node (node (node (lf 9961593105864873607174) (lf 15704391786) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 66524279119913) (lf 122060556427466) (lf 3473717)) (node (lf 120409073868947) (lf 34638576148511) (lf 12986944728738600452128) (lf 3506553)) (node (lf 810742502000967812) (lf 127008023109831) (lf 139104127639725) (lf 12215001142)) (node (lf 4228243495) (lf 123709085556937) (lf 141304358772929) (lf 105565599039546))) (node (node (lf 1812111379) (lf 33539064487963) (lf 123709890977949) (lf 3506497)) (node (lf 14832345237) (lf 140200551866543) (lf 7181459491) (lf 3539327)) (node (lf 101716168335525) (lf 58829979607107) (lf 131407411994799) (lf 14630469656)) (node (lf 62126769446957) (lf 52232775721043) (lf 3449251) (lf 126456722931776))))) (node (node (node (node (node (lf 548871) (lf 139650862661696) (lf 548871) (lf 548871)) (lf 106114751783081) (lf 12617996332616565440534) (lf 3178761)) (node (lf 10134659219) (lf 103916399583387) (lf 139103053766813) (lf 3227975)) (node (lf 6375612447) (lf 9371810785588751483038) (lf 1892455) (lf 12080021509)) (node (lf 828755251310133384) (lf 129207314784459) (lf 1076488969238724782) (lf 16643981336))) (node (node (node (lf 565253) (lf 16644735096) (lf 565253) (lf 565253)) (lf 846777897163456660) (lf 66526963769369) (lf 3211543)) (node (lf 47832447049751) (lf 35738221977645) (lf 105784551419033653416149022) (lf 3342687)) (node (lf 14966841503) (lf 1597507) (lf 991305) (lf 917509)) (node (lf 129205167022243) (lf 14832771277) (lf 2039929) (lf 100067638165556))) (node (node (node (lf 756683911430455428) (lf 139652607492186) (lf 756683911430455428) (lf 756683911430455428)) (lf 31339772813353) (lf 52232909905995) (lf 3457321)) (node (lf 50031738724379) (lf 9298023808193998979228) (lf 140202699579551) (lf 3359091)) (node (lf 11476983971) (lf 954875284611965060) (lf 1941613) (lf 1736839)) (node (lf 11879686309) (lf 14966972619) (lf 210015244501054) (lf 109963377180726))) (node (node (node (lf 1695903) (lf 17046683760) (lf 1695903) (lf 1695903)) (lf 106115288719541) (lf 1810525) (lf 3424567)) (node (lf 2214830101) (lf 69823216672799) (lf 9445746397716005191888) (lf 3391869)) (node (lf 88859811084653856798556166) (lf 119310502125705) (lf 69826572574827) (lf 1187952)) (node (lf 16040468655) (lf 5839151171) (lf 1157563659344150720) (lf 126456320278586)))) (node (node (node (node (lf 1335429) (lf 126457259802696) (lf 1335429) (lf 1335429)) (lf 3959857203) (lf 122060287959238) (lf 3260685)) (node (lf 1220629) (lf 103366643761306) (lf 1826911) (lf 3440975)) (node (lf 4228112407) (lf 11806208975238779568160) (lf 15503769766) (lf 12482723845)) (node (lf 58827831877675) (lf 981897982156300482) (lf 62129856716849) (lf 100066832859176))) (node (node (node (lf 1613957) (lf 123159664394326) (lf 1613957) (lf 1613957)) (lf 11437233557518980268054) (lf 123709622509769) (lf 3424537)) (node (lf 118209782145171) (lf 68723570810909) (lf 123710025195679) (lf 3490145)) (node (lf 53330676293657) (lf 13356277955) (lf 1925227) (lf 16912449541)) (node (lf 1417261) (lf 8707854109071898132676) (lf 140754200232120) (lf 14228553780))) (node (node (node (lf 9887797121271134814212) (lf 136354475212896) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 66524816023607) (lf 12765570287955625000986) (lf 3309867)) (node (lf 10404368998033204142098) (lf 69823350956091) (lf 1843297) (lf 3539315)) (node (lf 3557072931) (lf 113812943986883) (lf 68726792478797) (lf 917511)) (node (lf 15906218149) (lf 16040845519) (lf 140754603065566) (lf 123157516910646))) (node (node (lf 270353) (lf 136901614297257) (lf 68725718605901) (lf 3391803)) (node (lf 6241624093) (lf 140200686117051) (lf 843875) (lf 3506557)) (node (lf 127005338427555) (lf 936859236700815496) (lf 69826438324303) (lf 12080021528)) (node (lf 12819226791) (lf 12470404365078690807826) (lf 3219847) (lf 138550948364346)))) (node (node (node (node (lf 1597575) (lf 138551887888456) (lf 1597575) (lf 1597575)) (lf 3691405347) (lf 1777753) (lf 3211535)) (node (lf 117108525670547) (lf 35738222026797) (lf 69825498701903) (lf 3408215)) (node (lf 10805829783) (lf 106115557171377) (lf 991335) (lf 13422862408)) (node (lf 10994736874783114616866) (lf 6241787981) (lf 679987) (lf 117659019165736))) (node (node (node (lf 581639) (lf 136353804124246) (lf 581639) (lf 581639)) (lf 105015642742935) (lf 136904298930389) (lf 3244315)) (node (lf 963870386419851398) (lf 139101174472891) (lf 140202833862863) (lf 3359083)) (node (lf 123708011454621) (lf 1613893) (lf 13355938164705535475786) (lf 11274616839)) (node (lf 7315267629) (lf 5302214727) (lf 208915598639164) (lf 126455917625396))) (node (node (node (lf 918828892453732484) (lf 15435956326) (lf 918828892453732484) (lf 918828892453732484)) (lf 35737953542169) (lf 122610379350171) (lf 3375413)) (node (lf 102815008776339) (lf 69823350956079) (lf 53332555800609) (lf 3424633)) (node (lf 95119098552483) (lf 127008023060679) (lf 8389501005) (lf 16912539772)) (node (lf 7449485359) (lf 62128917192777) (lf 141304359002361) (lf 136351656640566))) (node (node (lf 1450129) (lf 1116994424628740264) (lf 12839366271999406604316) (lf 3375425)) (node (lf 14832345243) (lf 105015911309487) (lf 7181492323) (lf 3408255)) (node (lf 3288670245) (lf 58829040083011) (lf 110620845065368920025317422) (lf 13422362648)) (node (lf 1450033) (lf 14832804037) (lf 3326211) (lf 117660629778496)))) (node (node (node (node (lf 873787397950718084) (lf 15034122336) (lf 873787397950718084) (lf 873787397950718084)) (lf 11363464596172608782356) (lf 66526426882121) (lf 3326223)) (node (lf 30238650343447) (lf 33539064504349) (lf 69825364451407) (lf 3391835)) (node (lf 12819095707) (lf 9445602264933595545776) (lf 8121016361) (lf 15033171973)) (node (lf 129205167038635) (lf 13758980293) (lf 2039989) (lf 11275206696))) (node (node (node (lf 1630343) (lf 128657491050586) (lf 1630343) (lf 1630343)) (lf 855785096552431766) (lf 1794139) (lf 3277089)) (node (lf 84628054252196339615170568) (lf 106115557138589) (lf 122610245099679) (lf 3285391)) (node (lf 2885984291) (lf 117111747322053) (lf 130857723322570) (lf 12885426183)) (node (lf 11879686315) (lf 14027448523) (lf 2089087) (lf 138550545711156))) (node (node (node (lf 1302663) (lf 136355146301546) (lf 1302663) (lf 1302663)) (lf 66524279119897) (lf 122060556427418) (lf 3506485)) (node (lf 837756402579759250) (lf 69823216705591) (lf 12986944728738332016672) (lf 3539321)) (node (lf 810742502202318980) (lf 7896134315035445444742) (lf 138554371817676) (lf 1736721)) (node (lf 7449468967) (lf 941365585509941392) (lf 141304224751809) (lf 109963645616186))) (node (node (lf 3422724115) (lf 34638576050203) (lf 121510733455565) (lf 3522881)) (node (lf 14832607389) (lf 140200551866527) (lf 893027) (lf 57349)) (node (lf 101716705222823) (lf 12175256455500821782594) (lf 140203773485263) (lf 15033171992)) (node (lf 62126769446953) (lf 12617996333166656897094) (lf 3482023) (lf 128655746220096))))) (node (node (node (node (node (lf 286739) (lf 14228717640) (lf 286739) (lf 286739)) (lf 106114751766697) (lf 122610110881991) (lf 3178765)) (node (lf 10403094675) (lf 104466222637226) (lf 123709890928845) (lf 3342663)) (node (lf 2080595991) (lf 9371806279240076607646) (lf 131407143297191) (lf 12080685108)) (node (lf 828759099802173576) (lf 120410416439491) (lf 1144045712696787118) (lf 16912449560))) (node (node (node (lf 1122437) (lf 16913170556) (lf 1122437) (lf 1122437)) (lf 1499191) (lf 66526426767385) (lf 3227927)) (node (lf 84023517438318590189256710) (lf 35738221977629) (lf 123710025195735) (lf 3375457)) (node (lf 1318945) (lf 5033746499) (lf 991273) (lf 1089648)) (node (lf 837765199746654370) (lf 14832738501) (lf 206716306915384) (lf 102266661453876))) (node (node (node (lf 900799099506311300) (lf 126458870415456) (lf 900799099506311300) (lf 900799099506311300)) (lf 31339772813337) (lf 52232909905947) (lf 3162411)) (node (lf 50031738740763) (lf 1564735) (lf 8265145767599913156766) (lf 3391859)) (node (lf 93469629776035) (lf 1630279) (lf 7584194667) (lf 15033171975)) (node (lf 12685025453) (lf 16040714443) (lf 1720444884026638398) (lf 14228570166))) (node (node (node (lf 1695919) (lf 138555109113976) (lf 1695919) (lf 1695919)) (lf 101717107974313) (lf 53332555817037) (lf 3506487)) (node (lf 4093911069) (lf 106115691405495) (lf 8302034753247350751392) (lf 3416479)) (node (lf 127004935774371) (lf 114912455598217) (lf 69826572574823) (lf 16643981329)) (node (lf 11745452199) (lf 5839151123) (lf 3162371) (lf 128655343566906)))) (node (node (node (node (lf 1597573) (lf 128656283091016) (lf 1597573) (lf 1597573)) (lf 3557187619) (lf 122060287959190) (lf 3293453)) (node (lf 29138736029715) (lf 104466155389082) (lf 53332690034775) (lf 3211601)) (node (lf 6375596055) (lf 11806208975238511067168) (lf 130857387475110) (lf 12885426181)) (node (lf 58827831894059) (lf 1053955576194228418) (lf 13577312605488510795824) (lf 105564391079976))) (node (node (node (lf 73735) (lf 126458199326806) (lf 73735) (lf 73735)) (lf 11437260579666835849238) (lf 136904298930391) (lf 3490073)) (node (lf 118209782210711) (lf 106115557187765) (lf 123710025162959) (lf 3514795)) (node (lf 87045020344130017658339344) (lf 13624713411) (lf 61030211084331) (lf 16912523388)) (node (lf 3020251173) (lf 1695823) (lf 2072701) (lf 117659824472116))) (node (node (node (lf 1417373) (lf 138553498501216) (lf 1417373) (lf 1417373)) (lf 66524279136297) (lf 12765570287955624935450) (lf 3522861)) (node (lf 120407194837147) (lf 35738356211759) (lf 53332690051161) (lf 3252619)) (node (lf 29140078370853) (lf 127007083520195) (lf 68726792478765) (lf 1106032)) (node (lf 15906349229) (lf 53331750412361) (lf 140754603065534) (lf 126456051843126))) (node (node (lf 401425) (lf 106115288703145) (lf 68725718605853) (lf 3440955)) (node (lf 10805813403) (lf 140200686117047) (lf 876643) (lf 3539325)) (node (lf 127005875298467) (lf 972888033719779464) (lf 69826438324271) (lf 12214255640)) (node (lf 16040452263) (lf 14832836821) (lf 3227907) (lf 139650460008506)))) (node (node (node (node (lf 1335443) (lf 139651399532616) (lf 1335443) (lf 1335443)) (lf 3691405331) (lf 53332287348809) (lf 3244303)) (node (lf 810733704834072708) (lf 35738222026781) (lf 69825498701855) (lf 3424599)) (node (lf 12819112095) (lf 141300197728441) (lf 843849) (lf 1736709)) (node (lf 102816082665643) (lf 6241755205) (lf 203416228479026) (lf 119858042454056))) (node (node (node (lf 1122439) (lf 138552827412566) (lf 1122439) (lf 1122439)) (lf 104465954168998) (lf 136904298930377) (lf 3277083)) (node (lf 18143619768341) (lf 139100906021037) (lf 140202833862815) (lf 3391851)) (node (lf 864779649745649808) (lf 11953832472922519257092) (lf 13355938164705535475754) (lf 12080701492)) (node (lf 7315234853) (lf 7449731143) (lf 1711436585126035516) (lf 128654940913716))) (node (node (node (lf 385055) (lf 136354877866086) (lf 385055) (lf 385055)) (lf 66524816023605) (lf 121510733373595) (lf 3391797)) (node (lf 120407194820755) (lf 69823350956063) (lf 12986944728738600517712) (lf 3449251)) (node (lf 99517413531813) (lf 127007486173379) (lf 8389500973) (lf 11274616849)) (node (lf 4228243499) (lf 101553901283135817486237712) (lf 141304358969569) (lf 138550679928886))) (node (node (lf 1712273) (lf 1116998273120764072) (lf 123709890978005) (lf 3408193)) (node (lf 14832378013) (lf 105015911309471) (lf 6913024067) (lf 3441023)) (node (lf 89462576903014139050622984) (lf 58829979623499) (lf 140203773485287) (lf 1736728)) (node (lf 62126769446959) (lf 990910679573102740) (lf 3350935) (lf 119859653066816)))) (node (node (node (node (lf 73733) (lf 15436775526) (lf 73733) (lf 73733)) (lf 11363446580124630417428) (lf 66526426882073) (lf 3195157)) (node (lf 47830836387863) (lf 68723570860085) (lf 69825364451359) (lf 3440987)) (node (lf 14966579355) (lf 9445602264933595545760) (lf 991345) (lf 15435874309)) (node (lf 102816082649251) (lf 14832738507) (lf 2072789) (lf 136350717116456))) (node (node (node (lf 1122313) (lf 14630649946) (lf 1122313) (lf 1122313)) (lf 104465886920854) (lf 52233044189259) (lf 3211559)) (node (lf 84628054252200188107210760) (lf 9298023808194401697964) (lf 140202699612367) (lf 3342703)) (node (lf 2886000675) (lf 918844288368394372) (lf 130857723322538) (lf 12886007872)) (node (lf 11611234469) (lf 14966989007) (lf 69826438225983) (lf 139650057355316))) (node (node (node (lf 1433735) (lf 138554169589866) (lf 1433735) (lf 1433735)) (lf 35737953443865) (lf 999920078253801626) (lf 3522869)) (node (lf 981871590655615122) (lf 69823216705583) (lf 12986944727638820388896) (lf 3187075)) (node (lf 1368103) (lf 1646665) (lf 138554371817644) (lf 1736849)) (node (lf 7449600047) (lf 1008921229322190992) (lf 141303956119745) (lf 14228602938))) (node (node (lf 1812127763) (lf 11584834534455804051498) (lf 139103053766869) (lf 3547567)) (node (lf 2214846491) (lf 140200551833775) (lf 811045) (lf 139269)) (node (lf 97318121824393) (lf 12175328513094859710530) (lf 140203773485231) (lf 15435874328)) (node (lf 91880723694654925561987088) (lf 12617996333166656897046) (lf 3514795) (lf 12885819456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117661166649416) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 864788446912544912) (lf 119311441649815) (lf 3195149)) (node (lf 10403111059) (lf 104466222637210) (lf 9298154428528259072156) (lf 3195211)) (node (lf 4228112411) (lf 1581121) (lf 15973802182) (lf 12214255621)) (node (lf 828759099802157192) (lf 129207314800843) (lf 1144045712428351662) (lf 17046683672))) (node (node (node (lf 1220741) (lf 17047388286) (lf 1220741) (lf 1220741)) (lf 11437260579666835947558) (lf 123709622509781) (lf 3277079)) (node (lf 84023517546408279781031942) (lf 68723839311925) (lf 123710025195727) (lf 3408225)) (node (lf 53330676293663) (lf 5570617411) (lf 598057) (lf 16643981317)) (node (lf 1053937981860438178) (lf 15906480325) (lf 17249018073) (lf 105565196386356))) (node (node (node (lf 630801) (lf 128657893703776) (lf 630801) (lf 630801)) (lf 66524279136309) (lf 52232909840411) (lf 3195179)) (node (lf 50031738707987) (lf 35738356244535) (lf 9371954918371161129118) (lf 3424627)) (node (lf 1351717) (lf 47834057990211) (lf 68727060930667) (lf 15436144742)) (node (lf 15906250925) (lf 14966972615) (lf 141304358887615) (lf 117659958689846))) (node (node (node (lf 927837191354318982) (lf 139654620758136) (lf 927837191354318982) (lf 927837191354318982)) (lf 106115288719529) (lf 68725987057755) (lf 3522871)) (node (lf 6241394717) (lf 106115691405487) (lf 9445746397716005191840) (lf 3441021)) (node (lf 127005338443943) (lf 972891882211819716) (lf 69826572574799) (lf 16644186232)) (node (lf 12819226795) (lf 6107586627) (lf 3187075) (lf 12483166266)))) (node (node (node (node (lf 1204359) (lf 13422690376) (lf 1204359) (lf 1204359)) (lf 3557187603) (lf 118761685827734) (lf 3326221)) (node (lf 29139004497941) (lf 1548349) (lf 69825498701915) (lf 3227987)) (node (lf 6375858207) (lf 11806208974138999439392) (lf 130857387475110) (lf 12885991488)) (node (lf 58827831861283) (lf 1679437) (lf 811091) (lf 109962437656616))) (node (node (node (lf 188423) (lf 128657222615126) (lf 188423) (lf 188423)) (lf 11437260579116744491030) (lf 136903762043081) (lf 3162395)) (node (lf 819742003734659206) (lf 106115557187757) (lf 140202833862871) (lf 3391845)) (node (lf 87046201075363972919820304) (lf 13624729795) (lf 61030076801099) (lf 17046683653)) (node (lf 7315234859) (lf 6376005711) (lf 208915598770268) (lf 119858847760436))) (node (node (node (lf 1679517) (lf 139653010145376) (lf 1679517) (lf 1679517)) (lf 66524279136281) (lf 12765570287405265141786) (lf 3178801)) (node (lf 120407060603027) (lf 35738356211743) (lf 53332690051153) (lf 3375481)) (node (lf 3557105701) (lf 118211393167559) (lf 8389533805) (lf 16643981319)) (node (lf 8707709976289488486564) (lf 62128917192783) (lf 140754602934462) (lf 128655075131446))) (node (node (lf 663569) (lf 136902151184553) (lf 68725987057741) (lf 3522875)) (node (lf 10537361557) (lf 140200686117039) (lf 811075) (lf 3359103)) (node (lf 127005875364007) (lf 972891882211819656) (lf 69826438291535) (lf 12482723864)) (node (lf 16040583343) (lf 121510599237781) (lf 3260675) (lf 109964048269376)))) (node (node (node (node (lf 1597587) (lf 14363033686) (lf 1597587) (lf 1597587)) (lf 33538661834789) (lf 66526963769431) (lf 3260687)) (node (lf 954862087519248516) (lf 68723839311931) (lf 52232909938767) (lf 3490135)) (node (lf 14966595743) (lf 141300197728433) (lf 8121098343) (lf 1736837)) (node (lf 129204361732267) (lf 7315628109) (lf 2072825) (lf 123156577386536))) (node (node (node (lf 1237127) (lf 139652339056726) (lf 1237127) (lf 1237127)) (lf 104465954168982) (lf 1008925627905638600) (lf 3178785)) (node (lf 84626873552489231146975240) (lf 139100906021021) (lf 122610245099727) (lf 3441003)) (node (lf 1008894837821505680) (lf 117111478853827) (lf 13355929156955920744490) (lf 12214255623)) (node (lf 7315365933) (lf 7449862223) (lf 1711436585126035516) (lf 12080513076))) (node (node (node (lf 647199) (lf 138553901154406) (lf 647199) (lf 647199)) (lf 31339638497305) (lf 122610245001371) (lf 3424565)) (node (lf 120409073901723) (lf 34638576148527) (lf 12986944728738600517664) (lf 3473785)) (node (lf 810740302977712260) (lf 127008023044291) (lf 139104127639757) (lf 12080783412)) (node (lf 7449468971) (lf 123709085573321) (lf 141304358969537) (lf 139650191573046))) (node (node (lf 1543675923) (lf 1531963) (lf 123709890977997) (lf 3440961)) (node (lf 12684861589) (lf 140200551866551) (lf 7181459523) (lf 3506559)) (node (lf 97318121824421) (lf 58829979639883) (lf 131407411994831) (lf 14362001432)) (node (lf 62125695672361) (lf 1761367) (lf 3416479) (lf 123158187999296)))) (node (node (node (node (lf 172037) (lf 15705210986) (lf 172037) (lf 172037)) (lf 11363464594523139899412) (lf 66526963769417) (lf 3227925)) (node (lf 47832447000599) (lf 68723570860077) (lf 69825364418639) (lf 3277149)) (node (lf 12819095703) (lf 9445602264933327044768) (lf 925769) (lf 15436128358)) (node (lf 129204361715875) (lf 15906480331) (lf 1745077) (lf 138549740404776))) (node (node (node (lf 40134926082057) (lf 136354072559706) (lf 40134926082057) (lf 40134926082057)) (lf 1515577) (lf 51133398278219) (lf 3227943)) (node (lf 84628054252200188107194376) (lf 9298023808194401697948) (lf 140202699612319) (lf 3457393)) (node (lf 11208532131) (lf 954873085387358340) (lf 129758144315562) (lf 13422878792)) (node (lf 12684992683) (lf 16040730831) (lf 210015244632158) (lf 102266795671606))) (node (node (node (lf 1695879) (lf 16643981424) (lf 1695879) (lf 1695879)) (lf 66524816023577) (lf 120960977551514) (lf 3359031)) (node (lf 1286173) (lf 69823216705567) (lf 141302345490653) (lf 3219847)) (node (lf 56628540137507) (lf 110514274869385) (lf 138554371571884) (lf 15033171985)) (node (lf 11879702699) (lf 1008921229322158224) (lf 1157564759124410560) (lf 117660227125306))) (node (node (lf 3422740499) (lf 11584834534455804051482) (lf 121510733455517) (lf 3227973)) (node (lf 2214846487) (lf 140200551833759) (lf 7315677221) (lf 196613)) (node (lf 828759099802173604) (lf 120410416455883) (lf 140203773452495) (lf 15704342552)) (node (lf 91882494582086001678942224) (lf 12617969311018801217558) (lf 3547567) (lf 136352327729216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ae289851d10a5 0x21b642a851110bd 0x92c3d3486b90d6 0x9543d1486f848e) (w 0x2022437c86f0f82 0x201a438c4170836 0x21c6438882b083e 0x21ce1a981690a15)) (q (w 0x1b9a43ac1650a15 0x184c02c48778bf2 0x17a436f861290f3 0x58443dc00700b2) (w 0xe14198415f82be 0x102a1a5c34b02c3 0xa9c2d8487d86a6 0x1702440c54f10ff))) (q (q (w 0xab4143488385b6 0xe1c25e8458910b 0x15642ab8052910f 0x15662e985cc8aaf) (w 0x172a444c58110d5 0x1bc432f488b8ba6 0x179436e8604911b 0x1a447c0070096)) (q (w 0x17ac30345e58bca 0x224e30988918096 0x15040e6839f00a5 0xbe414648958a7a) (w 0x22662408052912f 0x8a244dc3cb08b1 0x147c404489d813e 0x228606c845a913f)))) (q (q (q (w 0x228e17d84c30ba1 0x57e05180a102bd 0x117a452c5111091 0x65403348a7873e) (w 0x35c1c0838500a6 0xdfc03348a981a2 0x6c0cc819d00a6 0x34406c80d71152)) (q (w 0x22ae0f780669153 0x1bc435948ad878a 0x152429948af8dc2 0x151429a48b189da) (w 0x68c2a048b389da 0x16041e48066916b 0x22ae1e488aa916f 0x86c18580b50451))) (q (q (w 0x17e432986730cc6 0x82437786f50c02 0x17a427780069173 0xa7410c45eb8bd6) (w 0x1aec32448bb8416 0x22f61a9850a8c93 0x142a45fc429081d 0x1b3434148c1868a)) (q (w 0x230e36a86f48d07 0x872462c353117d 0x82c463c021003e 0x19a630086689193) (w 0x1b3431f48cb84fa 0x23362cc87148c7f 0x1042467c4670b65 0x1bc437748d18972))))) (q (q (q (q (w 0x8e246ac6cf11a7 0x23542d248d784ca 0x236636885a491ab 0x144c38e48db8bee) (w 0x237e466872691bb 0x16232ec5ff0cb9 0x11d422d45718ae2 0x87446d865491c3)) (q (w 0x180436785a491b7 0x22fc38848e38cbe 0x1c0c2cf871491cb 0x17041db857091cf) (w 0x1b3c30086ef0b86 0x15c637e86fb0b4a 0x1c02474c4bb0821 0x146c38048eb8a4a))) (q (q (w 0x109c257840c8a37 0x23be131823691db 0x8e2478c88d0ca5 0x1b8c2d948f382d2) (w 0x1b8a47ac4670bee 0x23e636888f78dca 0x23ee25b838708c1 0x16fa0bac1750e01)) (q (w 0xed42df48fd8ace 0x1b7c31848ff87f6 0x16406586130c63 0x170c1db85c09203) (w 0x1b4c36a8676876f 0x18be36e862e9207 0x17e4369464f8c9e 0x22fc1a988dc8bf3)))) (q (q (q (w 0x197c3788672917f 0x1c5445f87108cbf 0x230c2e048bf884a 0x2416356862c9187) (w 0x1032357c6e50d5d 0x1b9432a4907894a 0x242e1d885be9213 0x19a486c9090ce9)) (q (w 0x242431441eb83d6 0x7c00e80bf0442 0x5a446e46298042 0x96c380870311ae) (w 0xd4c28348d784c2 0x243e2bf85ca91bb 0x107446f49118982 0x245624885c29227))) (q (q (w 0x142248bc2f7050d 0xb9411b491982d2 0x21de43b86569237 0x15bc2df491d8b66) (w 0x1c6404c88be8adf 0xa3245fc8cd0e4e 0x244c45f491f81b2 0x244e2a785ae917f)) (q (w 0x2452490c29d04fd 0x17d430d4923858a 0x186e35185f580b2 0x23941a985290e21) (w 0x1c6438e87230a52 0x233439387150a26 0x99428d46a38132 0x146e2b882c5046e)))))) (q (q (q (q (q (w 0x236a1d7c3af1215 0x15c6010801f0412 0x884153859d0e55 0x17dc32a871511ce) (w 0x8400f85a50da2 0x1c464668727117e 0x5d238cc54f0b61 0x16438e81d302d2)) (q (w 0x18dc2f386110a36 0x24540ae849f025e 0xb1411c85c30b82 0x7437d88ef04c6) (w 0x1c3402486fd0042 0x190c36786010dde 0x1262d286d70bf6 0x246c0bac26711d5))) (q (q (w 0x12438188c90e16 0x17f432a862d017e 0x169436886d90bee 0x126386801f003a) (w 0x1cbc1768175046d 0x264388870d0092 0x2334393809d117e 0x235c351809f0e0e)) (q (w 0x1c9c351809f0e0e 0x1a42024c099119a 0x1b5434a409d8de2 0x5d616885c2817f) (w 0x234c37042638922 0x17de16d89148a37 0x141a2fdc24b0b49 0x110c2ca45fd86a2)))) (q (q (q (w 0x180435986c30a66 0x2262221c5b70dc2 0x149c3cd46438906 0x14444164655901e) (w 0x147c290878e8d47 0xe941a046558caa 0x173c17888aa8d67 0xd4c40846d78b96)) (q (w 0x8d2377c51f10d6 0x5ac28446fb84ce 0xafc02682bc8dfb 0xcb41cd8340857b) (w 0xde41ba888e857f 0x112c22480c3018e 0x16ca0c5c18b031e 0x15242d74703854e))) (q (q (w 0x17962f385e48e17 0x12a2f3c25b0b49 0xa4410c46058c0a 0xc2a386c2550416) (w 0x23c10d47118522 0x1cae10482288e3b 0xffa397c09f0455 0x224c02c478f868a)) (q (w 0x17a636f85e89127 0x226611388c30cc5 0x8a245fc5490b61 0x1792464c09f058e) (w 0x12442df45e587c6 0x17fe2ff867a919b 0x1d9a33dc38d08c1 0x5b428547678a3a))))) (q (q (q (q (w 0x236e0b6850e91af 0xff2472c5630b7d 0x4ac26b48e7813e 0x180435284d691d7) (w 0x27c09583fd0d22 0x1a4604b80888c03 0x1a9634b86ad0cc9 0x1bd4477c6d50cc5)) (q (w 0x242e1688175044e 0x86248dc3d309a9 0x23dc35349258412 0xa9c26b85b3124f) (w 0x1d9c2cc875c9253 0x16bc28d85be8ecf 0x24b628d85b29257 0x8623b1c7670ec5))) (q (q (w 0x16ca3b3c6ed0cba 0x22bc29a492f853a 0x5c06c867a9263 0x24d62a385ae9267) (w 0x162355c6ad0d55 0x57c11346158c2a 0xb2c2e0415f8452 0x1afe36086be926f)) (q (w 0x104248dc4151235 0x24e600b8357015e 0x21f249dc67d0ccd 0x1b54315493d8852) (w 0x1ac636a86b08c57 0x8f249fc5750b95 0x82c10c494185ee 0x172c17585e29287)))) (q (q (q (w 0xcb41c649458ba2 0x184636e8610928f 0x214627584ed10a1 0x1efa4a4c75100cd) (w 0x173a4a5c20b0412 0x145440e494d85fe 0xbe42e6494f900a 0x7ae01c81ea92a3)) (q (w 0x1fea362c6c50b29 0xc224a9c7e5052e 0x213c3f081fb0596 0x170a4aac7971092) (w 0x256617189578942 0x11c42d980e509ad 0x8f24adc6e70d52 0xb2c3e0416d82da))) (q (q (w 0x8d24aec8830b82 0x1442ae495f82d2 0x3c444a455b8ab6 0x20622aec28d050a) (w 0x153c410496187c2 0xf2c090806692c7 0x259e2ee85aa92cb 0x25a620984191036)) (q (w 0x25ae40e85111041 0x25b6133823502d2 0x25be08880ed026d 0x2f24b8c4b90ba1) (w 0x25bc18c49738846 0xf2c0334975850e 0x25e60d1828492ef 0xa1a4bdc42f0b55))))))) (q (q (q (q (q (q (w 0xf64272497d92de 0x102c0b3896487b3 0xd4c217850b0a0e 0x25fe217840e92cb) (w 0x142c4c0c15d0455 0x26162b085069307 0x20924c3c5610ba1 0x25a43ba49898a9e)) (q (w 0x1b9437185b092d3 0x51c0ae817e9317 0x195c33182190456 0x9142d886e70daa) (w 0x20843ba854f013e 0x26364b687c50412 0x8aa4c7c09f0ee9 0x51c0ae821911e2))) (q (q (w 0x23c61048187030a 0xa124c8c4670b5d 0x5040ac49938286 0x5fc3328980932b) (w 0xa3431689950d5a 0x10d401e896f017a 0x1c5c4b485ab11e2 0xabc147809f0eba)) (q (w 0x914104831f024a 0x1dd418d82ad0f56 0xc7201ec96d0f8a 0x164c473462d92fa) (w 0x159446e881c8ccb 0x1b3433f48f18ac2 0x17a62f480068cff 0xa0c00d82b10d21)))) (q (q (q (w 0x15741ab81650c5a 0x141c284842d080e 0x207440f85ab0b36 0x1d7438b85650ac6) (w 0x1734413826f0e86 0x146c49a42838ac2 0x23dc349440791ca 0x8ac35284008c5b)) (q (w 0x1a46104809f048a 0x16c24b4c4671031 0x34c00d49818a8e 0x12641f083fa932f) (w 0x12c350860c9333 0x265e4cb82868c1b 0x19a4cdc4591031 0x3a410d4997932e))) (q (q (w 0x23c155821a933b 0x267e24a85c2811f 0x76c11349a185c6 0x11bc02541db83ba) (w 0x16c42d782ab0552 0xaae15585b29347 0x12bc2e749a588e2 0x18463088058934f)) (q (w 0xa1a4d4c08d0171 0x147441149ab823a 0xa1a4d7c5d7135b 0x26c61a880670222) (w 0x26c44d9c51f1009 0xc64284850702ce 0x26b43a1875d04de 0x26bc4138565103a))))) (q (q (q (q (w 0x262c36849b18ac2 0x23c44c688169317 0x209c18a851f100a 0xab43d5828f135e) (w 0x23c64d882b3104a 0x265e1a8834d132d 0x142428389931366 0x26c63a1875d0e2e)) (q (w 0x14242838993132d 0x15944d8881c932f 0x80c18b89af104e 0x12a478c56111e2) (w 0x181c4d1854d0a96 0x15ac02c86130dbe 0x23c44104607934a 0xf601e88168c27))) (q (q (w 0x206c478c4910d21 0x147c40284350eea 0x104c0ae83450f56 0x16ac28485070b36) (w 0x205c4138565103a 0x1f1413782830b9a 0x20844d6856112da 0xd4c4bf42838c26)) (q (w 0x263440b861392ca 0xa3c15687ab12cb 0x1d74288881d12ea 0x209413785dd0e86) (w 0x20844d988210bb6 0x1ad637286b492ff 0x26362848167132d 0x208c4cbc51d1041)))) (q (q (q (w 0x195a4bfc97f1347 0x1d744c646578daa 0x1d0c4b5897f062e 0x234c472497f8e2e) (w 0x20844bf89b2931b 0xc6c13789a292ff 0x80c4d849af92fe 0x26be4d7896b1042)) (q (w 0xf6137897b0079 0x26b24d8c8d51199 0x25fc01ec821007a 0x5741a288f0936b) (w 0x1dd428485071036 0x16ac40b8413086a 0x173441389ad12f6 0x26d4189882112d6))) (q (q (w 0x1f144d782ad0f56 0x2082478c97f12da 0x25fe402897b8a3e 0x9bc4ba48f191e2) (w 0x10040ae88c092eb 0x1b5433186950456 0x233404f82450dea 0x10bc40b87750922)) (q (w 0x116234ac2090826 0xa1445480d712ee 0x118c2338819050e 0x153c4ba82030b5e) (w 0x1b8c41088f10e2e 0x205c46686f30dca 0x1d743a1896b0c26 0x209441382831036)))))) (q (q (q (q (q (w 0x268c2eb85db0bba 0x1d0c3ae89649153 0xc5c18a828f12d6 0xacc41282ad0f56) (w 0x25f218ac9a31152 0x9bc18e85ab086a 0xc5e3ae83151346 0xf2454c98b0b49)) (q (w 0x1b0435c403d862a 0x62437488b30d73 0x207c08e828d0b62 0x15fc2ba85cf00ce) (w 0x10d440d8695104e 0x14742a788230b56 0x25b43e287430eba 0xc544b588f10506))) (q (q (w 0x1eac1598825051e 0xc5c1898203055a 0xf64bf803d1042 0x226a141c2451139) (w 0x119c40c8507115a 0x1b9437185af08c6 0xd4440b89150de6 0xb143a1875d0c26)) (q (w 0xba4033854f1366 0x25ac3a1875d05ce 0x209c41085db104a 0x177440d803d05d6) (w 0xd444c286948567 0xe1c2bb853a8627 0x208415989ac862b 0x89c20d88e28567)))) (q (q (q (w 0xd640ae8805102e 0x15844c2850906a2 0x106e2cb8988862f 0x104c40b84ad09d1) (w 0x1b4c11485a5013e 0xc4c4d946138cc6 0xf044cd43139042 0x118c4c2848b0932)) (q (w 0x1be42d785c10b86 0x199c372867d0dc6 0x91404f82290cc2 0x206c2168775102e) (w 0x1eac20d82090626 0x165c2cd85ab104a 0xb9c1748067058a 0xbac41387430eba))) (q (q (w 0xacc01e82e50f8a 0x1702189c82112d6 0xc4c4d1441b858a 0x106c16283168627) (w 0x169436986d50dea 0xc5a20dc2090846 0x201218bc823047e 0x230c30983d70a52)) (q (w 0x82420d881b062e 0x9b441187750f56 0xc4c11f826f0622 0xb9c1748067058a) (w 0xbac41387430eba 0xacc01e82e50f8a 0x201201ec82112d6 0x14416142b38a32))))) (q (q (q (q (w 0xc4e07d84890623 0xc5e09582530615 0x143220dc1bb040d 0x8a40ae85930f1e) (w 0xac15f422d845a 0x14661cd8946857f 0x55a2c9c07112dd 0xa40ac41578052)) (q (w 0xd0e015834282b3 0xd0219ec02b0679 0xa40ad43418056 0x81e039820682b7) (w 0x5c204bc027012d 0xdc05941718072 0x2c601b80b08167 0x22aa057c037015d))) (q (q (w 0x1c409b46138076 0x11601a8044826f 0x4d2021c0350085 0x9c04a407180e2) (w 0x25603a83da804f 0xcfa09ac07507b9 0xec1ad433f8056 0x1d603a83de86b7)) (q (w 0x106a015c02b0d65 0x6f44ca407380e6 0x10600e8040837b 0xcd21eac06f07a9) (w 0xcc1a440238046 0xc60188162866b 0x7f2053c02f014d 0x7c048416380da)))) (q (q (q (w 0x4be035812e8123 0x7fa096c06b0259 0xbc052406d80da 0x7f601d88b6814b) (w 0x1b5a0ffc2470ae1 0x4c49c43498076 0xf7612288b887b7 0x1a1efc5ed000d)) (q (w 0x17c4003441b8bde 0x1e2f980068ae3 0x12a2f6c60b0095 0x183c02545ef8c12) (w 0x17c630b80588097 0x6e202cc61900b1 0x1a2c1dc41b98c9a 0xfae34783ea8773))) (q (q (w 0x16522f9c6c30b29 0x1b242ca46098d8e 0x165636585948c17 0x19ba307c6ad0d2d) (w 0x19f40dc46178cfa 0x186637886988373 0x19aa2f9c6f10be5 0x1b9434d464d8dca)) (q (w 0x199e37286c48cc7 0x1912304c6d50c11 0x1b7c30e46458dba 0x191e36f86468c3b) (w 0x187a335c6df0d0d 0x1b34312461f8d9a 0xf7e36683de8c4b 0x106a1f5c6cd07d5)))))))) (q (q (q (q (q (q (q (w 0x1aec2f6441b8d76 0x17c635d85f08bdb 0x15c2337c6a10d11 0x1a8402c45718d42) (w 0x1e338800680b3 0x6a025c6710095 0x17c00d4037806e 0xd601a801a80bf)) (q (w 0x6a01cc0390035 0x16c00d403b8076 0x17602e801a80b7 0x6a338c7470035) (w 0x1cfc00d467d8e6a 0x1a263a4801a8d0f 0x6a345c7510035 0x1ce400d468f8ea6))) (q (q (w 0x1a5e39e801a8d2b 0x6a34cc7430035 0x3c033401b8e9a 0x460088066801f) (w 0x102009c01300cd 0x112020c069005a 0x940214045804a 0x19e0ef80728087)) (q (w 0xd2014c0290379 0x1c7c3384025804a 0x1ce382867c806b 0x1a220dec7130d0d) (w 0x1ca434541df8e42 0x19f6396868e8ce3 0x1a5a343c7090d29 0x1c5c34c46898e1e)))) (q (q (q (w 0x6e392801a8d17 0x1a3e29d81c10a81 0x14a34ac3890661 0x1146228847f0d1e) (w 0x157a34bc14f1175 0x143a34cc53b0d1e 0x16c234dc03b0072 0xa742a7869710ee)) (q (w 0x20cc20c87828d43 0xce434c46ad9096 0x108c3bb4339865a 0x11ec22846b3882e) (w 0x10743bd44518ec6 0x1f22359c6b31056 0x1ab235dc779013e 0x108440846ad8d66))) (q (q (w 0x1dca360c84b0f06 0x1dea361c8090846 0x1b04361841f084a 0x1b0603084c8884b) (w 0x2162361c2db0b85 0x1f3a362c54f0a92 0x1b1e36187d111ca 0x1b2616582db0f81)) (q (w 0x1b2e42384671075 0x2ca1dec3bd00e9 0xdc20740b38242 0x5ac28746cd8076) (w 0x7a40f681448da7 0x1b5e08b81368dab 0x1b7642784671085 0x22fa36fc09f0801))))) (q (q (q (q (w 0x1a1c0ef85fb11f2 0x224a371c6710d12 0x15721e8c3d1079e 0x123442146e58346) (w 0x20a2378c84f106e 0x20aa382c48f0922 0x1bc438288390932 0x1e24123878a8de3)) (q (w 0x93412c87a28e0b 0x14743cd424d8e0a 0x12343d647058a4a 0x13ac33347098f5e) (w 0x1c4e2cb88348e1f 0xecc19a80070d09 0x17b431d40078066 0x149441f4033825a))) (q (q (w 0x18ee10586668767 0x1a163c485250f71 0x223a38bc5210f6d 0x1c5c3c4471f818e) (w 0x24420d86208e2f 0x1c8627686668837 0x1cb616f82dd1125 0x8a239ac6f30b7d)) (q (w 0x17fc37c473985b6 0x1cfe48a83170e7b 0x53614c814d0431 0x23741e58121098d) (w 0x217a14cc93d118a 0x166443244c78a42 0x1e7a3a1c59d0a4a 0xf7a3a1c7430b3a)))) (q (q (q (w 0x165c41143e987d2 0x14943c84747904a 0x536105814c8e93 0x1d0e3a187490e8d) (w 0x1d1e42285651091 0x1dd23a4c5211041 0x75c480474d84ae 0x1d263a487908ea3)) (q (w 0x165c3a9c5991049 0x1e2612c84c68ebb 0x64c14080790195 0x9fa3c5c6310c8e) (w 0xe23c7c21b01c2 0xc2a404c013001e 0x1ff2093c291024e 0x1352421c7fb0ac6))) (q (q (w 0x14943c1488f875e 0x22ae0eb88929137 0x216a456c0c108b5 0x149426348b789da) (w 0x22e612d8768898f 0x23063d0852110c5 0x230e40182c70fad 0x29a0d2c1430349)) (q (w 0x158c423407d80fa 0x148442448e39092 0x17aa480c79711e3 0x158c3db45eb89e2) (w 0x124c44749398f6a 0xb0406f812c911f 0xc7c30881c50c6e 0x135409283b1063a)))))) (q (q (q (q (q (w 0x1a5a06fc4d70b7e 0x71637381258cae 0x104c2d542c1925e 0x1a5e24f88fe8763) (w 0x5340d788cb0ca5 0x9f4092866c9197 0x23fe105829d03ae 0x170c4a3c1250de9)) (q (w 0x25b612b878692cb 0x21e41d7812d09b5 0x4b637a86a90c72 0x32a31cc5551121) (w 0x86c2f680790c6a 0x16fa354c20b029a 0x192c24981930c0e 0x2244306828110f2))) (q (q (w 0x250c0a686a90292 0xb7416f820b053a 0x19b4497846f134a 0x22b4140496f8dea) (w 0x21e44bac891035e 0x82c14e848b0926 0x17ca4bbc2dd05be 0xa0406584fb0102)) (q (w 0x17b431a853d0312 0x150c16f843b0416 0x1bd42df85610cda 0x16fc303885b0aaa) (w 0xb7416f85a512ee 0x24bc2378463134a 0x1bd4336829d0b62 0x25bc32e86db0ca6)))) (q (q (q (w 0x237442a40818876 0x155444888790ade 0x1ab421285bf0ac2 0x11bc2d88423099a) (w 0x269416e82df0102 0x226c37a829d125e 0x16fc29681928103 0x183414084d10c96)) (q (w 0x24140a686a9017a 0x169436886d91212 0x4016874f0846 0x10ec1058081005e) (w 0x16c44d282dd05be 0x19b4497846f053a 0x2ea000c89b0dea 0x231c211865b120a))) (q (q (w 0x7c00e87270092 0x6105889b0002 0x2016c5250ec9 0x60e2802d024a) (w 0x25bc017c5990e81 0x206373820b118e 0x124c43c86ff12e9 0xb7c105829d0916)) (q (w 0x269431c442585ba 0x24bc237829d0b62 0x109409686ff0a5b 0x19b416582dd05be) (w 0x118c14e85b1134a 0x1cc4373892f08de 0x32c03e89a8825b 0x189c44881af0502))))) (q (q (q (q (w 0x17c443c86290c6a 0x82c249849109a2 0x1f616e82db05be 0x21e2212c5671041) (w 0x14b616e82df0a5a 0x16fc29685990849 0x7402480ba884b 0x1f421240bb803e)) (q (w 0xa742d889a50876 0xbc05d892f08de 0x20432d8905025a 0x10ec33686e70dea) (w 0x11bc01984da8177 0xce249888f075e 0xdcc2a584f70a65 0x21e41ef88910f16))) (q (q (w 0xa7424985bd0c2a 0x4b616e82df0416 0x1d6a05dc1250175 0x2ee05d83738b32) (w 0xebe37f87310849 0x7c00e8049016d 0x740178424803b 0x13342698905075e)) (q (w 0x1bd4040892f0cb6 0x2ec092843b0dce 0x600083730002 0x200ec3cd09b5) (w 0x21e2024c7430f12 0x2019c8910066 0x1d0c02485990e9a 0xa040a581928003)))) (q (q (q (w 0x18d432286070196 0x1f42f686050b7e 0x86c23781b5011a 0x24bc4d285b11286) (w 0x242432688d3120a 0x1b4436786d911ee 0xa743b484230b4a 0x1d5416e82df0416)) (q (w 0x10ec45c87330e02 0x1bac35584d68093 0x2062cc879c80fb 0x1d0c00087910092) (w 0x11bc24a86a88003 0x24bc4d2827f0b86 0x23dc484864d11a6 0x82c14e86d10d9e))) (q (q (w 0x2de10588ca8093 0x195c32686a904fd 0x23fc2e086f50de6 0x11bc05b889110f2) (w 0x82c14e892f0b62 0x1d4205dc493092a 0x9fc13e85c1011a 0x195c33488d30436)) (q (w 0xa7405d86e70dc2 0x49624984950416 0xdce4d28877011d 0x251c2e18775024a) (w 0x1d6c38a843b0416 0x19a43c743af8e82 0x269437386e10cae 0xebe3a683ae879b))))))) (q (q (q (q (q (q (w 0x12405d85a50e9d 0x1bfa024c92f099a 0x133426880490c52 0xf5205dc92f053a) (w 0xfe26d80bd007e 0x10ec01680bb12c9 0x1a44b987648177 0xfac001812500d6)) (q (w 0x29c0c985310c12 0x187c31286490122 0x125406586330c6a 0x170c0a4807903ae) (w 0x9fc13e89150b82 0x231c4a1814d0436 0x18ac32b866911a6 0x89405d86e70dc2))) (q (q (w 0x1a621d820b053a 0x133439381ff0e0d 0xfa024c92f0092 0x8a42a387d30846) (w 0x41407e80910326 0x187c325805500ae 0x52403c86a90d1a 0x9f444885ef0c1a)) (q (w 0x231c4a1821b04fe 0x195c477864d0d56 0x1bd437986f70c56 0x2dc01680490b86) (w 0xa7449785b108de 0x179a016c43b0416 0x4943b2803f8846 0x14c430483eb0006)))) (q (q (q (w 0x187c32480910326 0x125406586330c6a 0x170c0a4807903ae 0x9fc13e89150b82) (w 0x231c4a1814d0436 0x195c2fc866911a6 0x1a401686e70dc2 0xe21d820b053a)) (q (w 0xb6105829d0799 0xebc01685990005 0x1262cc87828007 0x12202bc0110ce1) (w 0xebc001825904ae 0x17040da88aa8007 0x1934469894304fa 0x82c36886cf1212))) (q (q (w 0x1242d280808093 0x24bc2d8846f099a 0x1ccc3808755053a 0x1262498495005a) (w 0x9f42e080790ea1 0x19a4469821b04fe 0x12437386e10cae 0x82c14e84950926)) (q (w 0x12601687330eaa 0x22fc02ac0550325 0x17b432586350196 0x4ec03c846f0c1a) (w 0x24bc13f827d035a 0x23dc32689430436 0x170c37a86f30cae 0x82c14e802d0092))))) (q (q (q (q (w 0x202016c7010eaa 0x1e4401680499172 0x10ec3a180010006 0x11cc2f6869e8003) (w 0x600089008007 0x2302016c1070d51 0x119c16040018002 0x170a040c81900d3)) (q (w 0x119c247892f0a36 0x166403483b2814f 0x1a600087430102 0x23c2040c5991035) (w 0x108c3b4406980d2 0x1e4205bc7970b4a 0x2dc05dc79d0b32 0x119c49786e70bf2))) (q (q (w 0x1d0c03487970f2a 0xec406f40698002 0x123c3ad87410fe2 0x1bac46986ab0ef2) (w 0x208c4b4892f0dc2 0xb7c16282770b5a 0x1e2403440b785ba 0x43a180b70b32)) (q (w 0x95c1288259047e 0x1a412b877b00d2 0x1dec0538778816f 0x43a18257016e) (w 0x1243c840b780d2 0xb02024c069016e 0x1e844b687a10dba 0x63a180010092)))) (q (q (q (w 0x3c009801100e5 0x4ac18540498eae 0x16c2039c29700d3 0x434240b78aaa) (w 0x416108873881bf 0x43d5859901bd 0xb7c16e88788003 0x16c40d7827c81bf)) (q (w 0xa6c38e4107853e 0x191c0c941ad8416 0x7fe1cb8890835f 0xa6e105829b1339) (w 0xa7e0778085004d 0xb0626d839309ad 0x117a1c9c16f0a11 0x14943cf43af823a))) (q (q (w 0xece1ab85068763 0xf3642f85210f39 0xc5a1eac2db1139 0x109616583eb8522) (w 0x22e21e6c7050799 0xebc22c447384b2 0x12562cc83cc875f 0x1822296c2cb0b85)) (q (w 0x534448453189d6 0x21f20d6c257035a 0xca419a454b885e 0xa040a481928653) (w 0xf4603783d0866b 0x4b604681490259 0x154432c86bf0b19 0x37c39681ad03ee)))))) (q (q (q (q (q (w 0x6b612b86a081bf 0x7de00f8021043d 0x193445d802d0669 0x16fc37a86f30cae) (w 0x1cb430685670c96 0x1d0441085470aa2 0x11bc23387150eb6 0xb7414e892f0b62)) (q (w 0x714105825706e6 0x258c2d8402d84ae 0xb43ba41c5853a 0x1c5406f8820805b) (w 0x16f4249846f099e 0x37e105825706e6 0x22ec10d814d0259 0x195c35c866903ee))) (q (q (w 0x24bc37386e90dc2 0xdcc247829d01be 0x86a06fc20b04ae 0x1d0406f412d90ee) (w 0xb601687750eb6 0x1834354864b00a9 0x20840a4846f0a8e 0x24bc2d8827f04fa)) (q (w 0x19340fb88bb029a 0x1bd4379865711ee 0x1d6c1058373053a 0x1d04092405584ae) (w 0x82c1b980a70e2a 0x1542e182570eb6 0x12540168775014e 0x12543c8402d8e86)))) (q (q (q (w 0x6ba016c02d00ab 0x4240eb88790ac6 0x170c1db85c10292 0x5344a1827f04fa) (w 0x19cc32b864d11a6 0x9444aa86770cea 0x1fdc42482cb0522 0x1d1410582770bb6)) (q (w 0x1c62053c7970ebe 0x6b43bd40df853a 0x29c424884d0f2e 0x600083cd005a) (w 0x2302016c6570435 0xb2c03440018002 0xcb41cd833c80d3 0x60008716814f))) (q (q (w 0x16ca092c9270b5d 0x21f20a4c4710542 0x149442f414d8856 0x6be1f08720835b) (w 0x1bb20fbc61b0945 0x186422442a18c2e 0x9a44b342dd8dc2 0xcd62cc8820865b)) (q (w 0xe6e26383738a42 0x4c01b405580aa 0x83c10d44958022 0x76411544a3811a) (w 0x46405741d98452 0x2de15480b6898f 0x133e278820d0c11 0x118407d839d00a5))))) (q (q (q (q (w 0x164410c452588b6 0xa1c0df828c8aa3 0x155608d8300837f 0x11822b7c5f30dc1) (w 0x49448d45918236 0x137449385b8824b 0x6a2dcc12b054e 0x144401a45bd8a3e)) (q (w 0x23e438145db8036 0x68429e45f18b4a 0xb840ed85c08c2f 0x186e25485ce83b7) (w 0x267a30fc20303e1 0xb2409342df85be 0xb2624585d0824f 0x1c92312c5110035))) (q (q (w 0x147400d46278a3a 0xb8c04d82288c53 0x8a408685c28137 0xf04287410d85c6) (w 0x18e62b586108c67 0x1a2a322c12d0b61 0x3431387290b32 0x7da004c00b0012)) (q (w 0x16ca005c5c3076e 0xb1c388400d8dce 0x240c18541f78482 0xa9c18446278b4a) (w 0x194e24c890a8c93 0x1c0a32cc1a1112d 0x143232dc67511ee 0x6c4184465d82ce)))) (q (q (q (w 0x8b20d8c2a30432 0x19d2116c8ef017e 0xc242d882a391ee 0x40408185c28ce3) (w 0xf8424683fc8207 0x1a1624c85c28ce7 0x1732346c1190161 0x15e430b469f8aea)) (q (w 0x2e604f80b88c2f 0x257a11dc2670475 0x16fa172c26705ca 0xe9c19e46a98932) (w 0x3ec0798288874f 0x155e00485568db7 0x14a36ec0091129 0x2432140538012))) (q (q (w 0x1576004855c8c87 0xea34dc0090d35 0x24366403b8012 0xe600480388d9b) (w 0xda02fc00900bd 0x2402d40378012 0x1146004845080b7 0x1b9202ec00900b9)) (q (w 0x2440446e58012 0x125600484948e03 0x224a004c0090a49 0x904113452583f2) (w 0x13fc2a847078412 0x1c461a6803a8aa3 0xedc08181d310f1 0x133431341038b82))))))))) (q (q (q (q (q (q (q (q (w 0x4c34344cd89a2 0x13463ac8011001e 0x189e2c082ef0b99 0x1422343c2f10b9d) (w 0xf9c1f4471782ce 0xea407d805287cf 0x12ec06a845a87d3 0x1c7628887cc8e33)) (q (w 0x7bc18280630b09 0x1c96021836a8e43 0x14ca27fc4ff0ccd 0x36422f47298a8a) (w 0x1cc6151830a8e5b 0xa2a399c29d0435 0xe2422c473981b2 0x1d0e168889c8e83))) (q (q (w 0x1a5a3a2c2970b61 0x257a34bc09d11a6 0x7d4292474d84ce 0x170c08583fc8a4b) (w 0x1d46233870a8217 0x170200ec4930039 0x8241414755925a 0x1d5e17686fa8507)) (q (w 0x135a115c2090455 0x14f2164c2c50592 0xb4438347598346 0x1e2614e85b08ebf) (w 0x19123c5c35b10e9 0xbdc11a478f853a 0x21de24888e49013 0x1356247846709a9)))) (q (q (q (w 0xa9c43ec2411249 0x1c060088700912b 0x21520f5c76303d5 0x1f4a44bc79d02d2) (w 0x1a6a44dc7d50b2e 0x1d8c00780130022 0x1a36043868c9157 0x1a222fec5fd1155)) (q (w 0x1d8c008800f0026 0x208412886a08d13 0x22e62cc87910fba 0x4400780130069) (w 0x21c26340358ec6 0x6960f281a4898f 0x1a465c5750a1d 0x13b43944007864a))) (q (q (w 0x1ca61248742864b 0x7b4380c7630e01 0x23c608f86128e87 0x12bc20685cb0816) (w 0x17544d38763085a 0xdbc1d0834091f3 0x3c33e434186da 0xdb63b180110026)) (q (w 0x165c42b851110c1 0xd3e1a7840a8743 0x173233ec2830f09 0x15ec2e548578afa) (w 0x240617e885691ff 0x240e2ca893b0cf9 0x1572485c0f70585 0x122248dc7630342))))) (q (q (q (q (w 0x118422c80f3074a 0xe6409a42bf857e 0xe8c24443bb8776 0xeec230845901e6) (w 0x249e0ce8284924b 0x214c496c515101d 0xd7c1b083aa928f 0x25564b4881a86c3)) (q (w 0x25aa45cc8b90fe1 0x3c24a49638b32 0x21c06d44958ec6 0x259e2a787fc92cb) (w 0x36a4b4c04d0911 0x25b6230845901e6 0x16ba45cc5991171 0x166c3d5496f8ade))) (q (q (w 0xe741c649738b32 0x1e9410887a292eb 0x24e649c87bc92ef 0x25f609f861f02b5) (w 0x142428383c703d5 0xdc445849858246 0x262e216840a9313 0x265605480d50111)) (q (w 0x266e49b851b0e89 0x8de0908123046d 0x267606a816d00b5 0x8ba4cfc26b12bd) (w 0x220a4d1c2db0422 0x47c04449a58de6 0x2a6054805a9353 0x1ee44d6c51d0f6d)))) (q (q (q (w 0x26d61e08506935f 0x17424b2c11912c9 0x2ac11e49b78b02 0xf04197838a9373) (w 0x187630e86229377 0x1742311c1231355 0x26ae17c828503d2 0x14224dec0f312c9)) (q (w 0x1d8c11c850b11e2 0x1c963b187248473 0x139c27483a30129 0x218c16887fc91e3) (w 0x17343a1823c937f 0x12f425f89489383 0x4c02b49498ec6 0x3c406e40578ec6))) (q (q (w 0x12544d581e9051a 0x2b42e8840b0792 0x23b425784270156 0x26ae0e4815891db) (w 0x1d8c23f847b00a5 0x14361a8850c9387 0xa1c0cd80d100a5 0x155a4e2c763050a)) (q (w 0x1d8c36e45578ec6 0x14e3b180528dbb 0x112309c7630c25 0x1d8c02140458ec6) (w 0x7f63b181fc8087 0xd22321c7630c85 0x1d8c2ae43498ec6 0x4e3b180128abb)))))) (q (q (q (q (q (w 0x42007c763001d 0x1d8c37240118ec6 0x263b180088dcb 0x24c21f4c76307d1) (w 0x152627688bf0a92 0x14a1bac3751125 0x14a15ac2b7056a 0x1732158c2b1055e)) (q (w 0x67c00842b78b02 0x1d8e2908792833f 0x1f023c9c2fd136d 0x1db2127c25f049e) (w 0x93e12787710496 0x97e184890d0431 0x23bc30484f502bd 0x40c07381fe82bf))) (q (q (w 0xc2c43f87030366 0x19dc37386f50c92 0xe0c02940e7854e 0x40e22d845901a2) (w 0x6ce15d82b900a5 0x14a0ffc56d0c71 0xc6c18e820501ea 0xbdc2e842b984de)) (q (w 0x13d62f185ca8577 0x18e62bf85810929 0x6140c181c3040d 0x1cc47a86748307) (w 0x3c01d41c3852e 0x1042449c35706b2 0x23d626180ad0a0a 0x1d32055c0ab0821)))) (q (q (q (w 0x271e0b482670472 0xc2a4e4c7430a15 0x2b431c49cb854e 0x273e1ab803a939b) (w 0xd3a286c57f0a19 0x18bc064434f8852 0x10a6150827e8193 0x1c02317c29d0f12)) (q (w 0x130424a49d18982 0x274e49e88c50986 0x1c7a4e8c4c313a1 0x15d42e840c38186) (w 0xb5c16c88788e3f 0x47c08c828c93ab 0x276628e886093af 0x205c3ba84191035))) (q (q (w 0x218428e886493b7 0x6b60d6879a93bb 0x1e6e41984911095 0x218c41884911091) (w 0x20d4248884c93bf 0xbb427a49e190d2 0x1ecc1f5877c89eb 0x1ece42287e30ff2)) (q (w 0x212a490c20b1241 0x21c44088833082a 0x3be07780da882b 0x21c60f781e70a79) (w 0x1b1442e854510c1 0xbe417d801093c7 0x279e0ce814493cb 0x16c24f4c40506b5))))) (q (q (q (q (w 0x21407749eb8d8a 0x205428f8862810b 0x27b6007801a81df 0x1fa44f7c51d0fcd) (w 0x27ce195835a93e3 0x217c3dc85450f11 0x27d63f4885b10ca 0x9fa4fbc0650601)) (q (w 0x1e7a4fcc20b0522 0x151c317439b8736 0x216c42f87b90416 0x161445549fb8fd2) (w 0x131e263841093fb 0x1cb2317c20b0c5d 0x36a1e1c00f0786 0x280607989ff8236))) (q (q (w 0x18c08d851908c1 0x281650084609407 0x88a182c0650609 0x27fa111c1550366) (w 0xcf423f8461002e 0x27fe1d28343014e 0x281e14e82970f4d 0x1f92504c1ef0b95)) (q (w 0x18c1824a0b926a 0x1edc49a87b4860b 0x11e40294a0d925e 0x5c1c48a04941f) (w 0x1eec33e87d4940b 0x48c501467d906a 0x14fe0cd853e9407 0x28462d9870b12a5)))) (q (q (q (w 0x1eea509c00f01b5 0xe9422c414f829e 0x241a19ec0a7067a 0xb6c3ea4a15884e) (w 0x5bc11e47eb8fd6 0x47608e8084942f 0x25da50cc2db0f89 0x47422f49779296)) (q (w 0x67c29e411d88b2 0x286e14e8280833f 0x28763ec82d10f7d 0x1ec250fc3c50a31) (w 0x12942054a218f12 0x28961f9802a9447 0x14f2513c0d500b5 0x1eda514c57d032e))) (q (q (w 0x161a497c7e7125e 0x54c0a2458780c2 0x28b60cf805c9457 0x3c01a80110c49) (w 0x91c12d876c8c4b 0x1f4c28e87d0945f 0x28ce16387f09463 0x1b4e45586d30d35)) (q (w 0x1f42519ca330f89 0x1eaa51ac7fd058e 0x1f6251bc7dd053a 0x7540c94a39854e) (w 0x73a0c9c28104fe 0x23943f342018402 0xa063cd886684ff 0xda3cdc8c30fd9))))))) (q (q (q (q (q (q (w 0x9fc3f247ed810e 0x28e43d2427f8d8e 0x175430d46c7940e 0x1fe416387cc8c37) (w 0x1b0603286c08f9b 0xa323fcc9e70021 0xa9c4c048c38346 0x26fe4df87d093cf)) (q (w 0x17402f805b13f9 0x53e0a7879e9473 0x24c62a389311301 0x1fe63fc816b0021) (w 0xf0a4c0c0d70519 0xf0e25f80d90cb2 0x28ee3fd81750f9d 0x1456408851510a9))) (q (q (w 0x28f63e982d10ffd 0x26fa100c1950401 0x28ee2e18a3b11ca 0x2172100c2af0401) (w 0x149c3cc4a3f89da 0x147c4094799901a 0x204c293879e9483 0x129c25580128a4f)) (q (w 0x290e1e585849027 0x143a522ca4110c1 0xa22523c1e903ca 0x14a40de4a498562) (w 0xf4c40245298036 0x1b243cd4a4b9036 0x1ffc15387b88d93 0x4c06b8460949b)))) (q (q (q (w 0x5540d981ce949f 0x29460e482c282ab 0x4a4b4c05112d1 0x6fc4e14a53870a) (w 0x283e23b8a0e94ab 0x17a02bc00f00ad 0x24143434b8696 0xe742444009837e)) (q (w 0x11844e18a0f01f6 0x36445081bf050e 0x3441c0805294af 0x1c0a52cc45b08b2) (w 0x270c22d462d8c5a 0x28f651e886694b7 0x297615781c10509 0x96612c82610ed5))) (q (q (w 0x98614e820b04f9 0x1ea63d482470f85 0x1c2c231898908b1 0x1c2385c6b511ee) (w 0x270c081498981da 0xbd4179805694bf 0x12ec0d0800e94c3 0x36452b88fb051a)) (q (w 0x35c0df8a5a91f7 0x295c4d4800e94b7 0x298e02f838c9353 0x1ed63da829d0fc9) (w 0x1f9623785530b5d 0x1372532c2b11389 0xc22035c06f00d6 0x17ca037c29104aa))))) (q (q (q (q (w 0x79c1434a678416 0x29ae0d9831894d3 0xda252fc68f14bd 0x18ec39a4135826a) (w 0x29b625c85ca8e6b 0x1b6065864f00d9 0x172327ca070b61 0x2e2537c2f90dca)) (q (w 0xbf42e64a718256 0x284c009867a94e7 0x20d453887848cf7 0x29d6400884d0faa) (w 0x297a52ac45314a9 0xe742304a5f870e 0x3c1bf805294ef 0x3b45094a79819e))) (q (q (w 0x295c02d40ed8222 0xea422c411185f6 0x21604283f494f7 0x174253ec3870d31) (w 0xe1c3474a7f89ea 0x2834505892e8d1f 0x282e4b4845a925f 0x160a506c5d90d0d)) (q (w 0x1182540c06300c2 0x18c00b838501b6 0x27de03189f6870b 0x1efc3ef8a710edd) (w 0x1f3a3b7c7e10fb2 0x1dfa3dfc7fb0496 0xe323ecc8470256 0xb1c2144a71878a)))) (q (q (q (w 0x10a610882970e8a 0x26f622c89bd08c1 0x25250cca190fb9 0x444f643998732) (w 0xec02f813493db 0x17c02e867a826b 0xea42af4a8380b6 0x161e0318586950b)) (q (w 0x97a121c2430d41 0x14843cb425f83f6 0x2a2639e8424950f 0x2a2e00b8a7108c1) (w 0x116a016c02d01cd 0x29c4027839d01b6 0x2a36007801312da 0x1e423b9c51f0ee5))) (q (q (w 0x1a863d588210d42 0x2a3e12082450ee1 0x232610882491191 0x10d42d5826f00a9) (w 0x197c4644a918bba 0x1fc43e2877500e6 0x1dd4124881b102e 0x1ce51987c50fe2)) (q (w 0x1daa549c9f70ba1 0x1f2a54aca8f0492 0xf942f248839106 0x263e4c788168bcb) (w 0x1dd41f5865f0505 0x206c40b87f10f56 0x147c3ed4a978f8a 0x1fbe28f87ee8fb7)))))) (q (q (q (q (q (w 0x1f123edc7db0fcd 0x205c3f887751192 0x2a6603c81929193 0x27a21f4c1cd07d1) (w 0xc1c54a49e9878e 0x1b2613b86c8952b 0x288a502ca050e81 0x82c50d4a23884e)) (q (w 0xf0e1e188a09437 0x29ba506c4b51419 0x82c3c74a6f8afa 0x23b617b88ec8f1f) (w 0x189245cc8b912e5 0xa44be46258026 0x96012813492fb 0x28ea09ac0d91351))) (q (q (w 0xe7c4dd49a98b76 0x22ac0f3854110e2 0x48c0f3c1eb0a1e 0x172c25484b30b9a) (w 0x79a1cfc5750baa 0x1a7c48885cb0986 0x5620f3c57514da 0x15b4303487192fa)) (q (w 0x181e5198a968adb 0x21f410d814b0835 0x44345441b8482 0x21f6129876c8d17) (w 0x3c00980110379 0x3c009868a837b 0x215e17788568d17 0x2072488c6a50505)))) (q (q (q (w 0x9bc2d5497d89d6 0x1f6095807c9377 0x28ee1c481a300b5 0x28ec1c68019034d) (w 0x122414580f9026a 0x11841ce831312d2 0x3e603080d708b6 0x16fc16285610dc9)) (q (w 0x242c0444a3b8b86 0x2a12536c623037e 0x8242b74a9792d2 0x29bc1c485409537) (w 0x293a537c57d0342 0x12fc0888a9d8712 0x44606b88c300c2 0x196653780d90cb1))) (q (q (w 0x173a537c2090c11 0xa3254fc4bf05f6 0x7d41864aa181a2 0x6fc0d342cd859a) (w 0x12544a084d0861b 0x115414444958e02 0x157c54288a68513 0x444f28110914f)) (q (w 0x1a3414641118cb2 0x4b609685b29283 0x229a144c2890a7d 0x78c0c2453f839a) (w 0x2a960e4815a9547 0x25a553c28f0509 0x90439540f781ee 0x1fbe3f787fc8e57))))) (q (q (q (q (w 0x1f443e1c51f0f85 0x11844ba845a9553 0x2aae380818292eb 0x2ab63f8872b0f55) (w 0x1f1244fc89f1091 0x2abe3f887750492 0x2ac640284210ee9 0x1182559c1470301)) (q (w 0x29a41454ab5898e 0x69c1ce8a4894d3 0x18406b805b149e 0xdc2084ab780c6) (w 0x91444c40378076 0x2aee03180f89573 0x2a7255ec2eb0b9d 0x16a54ec06100c6))) (q (q (w 0x2a7406b8a571186 0x1a36346823c957f 0x172560ca0f0205 0x22840ce819514b2) (w 0x6040688a50832b 0x7a43a1828d050a 0x16c2561c06100ca 0x16c2562c5c30a36)) (q (w 0x2a845284ac78dce 0x14423b81029543 0x28941e083669593 0x21f2512c45b08c2) (w 0xe4285487d952a 0xf242854acb86b6 0xf144da43c98a12 0xd6c43a8aca936b)))) (q (q (q (w 0x142c3a185069597 0x155c0cd8288959b 0x120415a86430906 0x50c4c088aa8337) (w 0x213a144c50902d6 0x158c40f42b591c6 0x1b4c2bc868a8903 0x2724369448386b6)) (q (w 0x1b942bc80108aaf 0x1d042ab803b0c87 0x1b4e52b896b157e 0x1612372c1670a15) (w 0x238e285850703da 0x2afc30b80130905 0x155a241ca5712d6 0x4c4c0c0110076))) (q (q (w 0x272652b8abf0c2e 0x1fe451c832f11c5 0x27f40ca828514a2 0x295c4b586d308b2) (w 0x166c07c800901a2 0x7a428446d38b2e 0xa144fe8acf83ca 0x1b4c54b83130906)) (q (w 0x165c2cd80f912d6 0x238c0ce87108907 0xc4c4e4828513fa 0x3e424186d3152e) (w 0x25ac2cb859b14ae 0xf240b286548907 0x25ac24188a100be 0x18c52984588da7)))))))) (q (q (q (q (q (q (q (w 0x120c369871180ca 0xc540cd8a968da7 0x69c0a183c88337 0x66c4b48313050a) (w 0x25ac2cb859b0da6 0x1162369c48300ca 0x120c4b58a53936a 0x2b4e15f834a95a3)) (q (w 0x6443a802b0e49 0x2b442cb8a5715a6 0x1b4c1a885fd077e 0x120c032806312d6) (w 0x1b4e52887f88907 0x1d041c18037138a 0x34406b84591142 0x273c47149c588b6))) (q (q (w 0x6541428a510ff2 0x34406b89c513fa 0x228422d859b0b2e 0x131c46d803681a3) (w 0x3441ac8711078a 0x346450845908b6 0x185c0098011006d 0x69a01bca57157e)) (q (w 0xe7424486db148e 0x25a451c89cf0662 0xc4c49389fc873b 0xdc1ce859b01f2) (w 0x295c15f80d1152e 0xde4b584830b2e 0x10441ce88d7015d 0xdc0318359062a)))) (q (q (q (w 0x165c52b8a97057e 0xde4b5848301a2 0xe601c803b0a15 0x1d0408182af12f2) (w 0x34601b88a112d6 0x65452c82af0509 0x40e01e815a81f3 0xe342cd87f900a2)) (q (w 0x3444fe80f91472 0x25ac22c845b01ae 0x25ac52980371142 0x165c54b89c881a3) (w 0x5fa07cc0d112d6 0x5fe13781670406 0x238c1a681590caa 0x28e455b80130b36))) (q (q (w 0x165c52b80d112d2 0x65607c896b006e 0x7a414282ad0205 0x25a414485850daa) (w 0x3e40ca896b0b2e 0x58207cc0d1006e 0x28e415f810386aa 0xd44392416192d6)) (q (w 0xac41d181958caa 0x64015899302ca 0x3e40cd81610792 0xdc2cb8a5701a2) (w 0xcbc01d402b92d6 0x116422d80d7159a 0x3460f78584806f 0x2b340f586130a11))))) (q (q (q (q (w 0x3e42cd8aba81f3 0x66e2cb802b12d6 0x25ac0cd82e901f1 0x29dc499402b8056) (w 0xe1c54b84588337 0x582156c96b062a 0x165c156846101b2 0xac4b589b50056)) (q (w 0xf240b2819482c3 0xac15f892512d6 0x1ce2015c59702c2 0x25a424481a701f6) (w 0x656027831082c3 0x66e06c819b1141 0x53c104824104bd 0x218444d879f1002))) (q (q (w 0x53c3aa88c0829f 0x4c2bc8698829f 0x3e452b80390712 0x16c04b813484bf) (w 0x13412f8061153a 0x25ac5648ac10b36 0x1fe209ac02b0b2e 0x72e55f89c90396)) (q (w 0x15840a28165029d 0x118c14786dd0392 0xba406b845b0516 0x72c16280f905ea) (w 0x2b042cd804d12e6 0xac2cb896b0b46 0x195209ac1350346 0x114561414f82ce)))) (q (q (q (w 0x166c3a481cb83c6 0x97e2cb896b0a12 0x80415882b902ad 0x53c2ad825f0bba) (w 0x283c527806101f2 0xdc197834d08ee 0x238c2cd819b0076 0x4d4015859712d6)) (q (w 0x11e406b86d282af 0x6541c6845908c2 0xd8c02242018032 0x56c13781850b56) (w 0xa1410081c90bba 0x238c07c828903c6 0x6743fc859b0b2e 0x25d406b801102d6))) (q (q (w 0xac09a896b0032 0x344142413582ae 0x4fe09f81410a12 0x1a3c0abca0f08b1) (w 0x1620adc3870aee 0x16616882d50e6e 0x11c02c873b10f1 0x192c323866f06f6)) (q (w 0x26a40ea810f0322 0x14040a588270eaa 0x207c45884ed0a92 0x1b8435886b911a6) (w 0x20942d986e70dd2 0x1fc2023c9e302d2 0x25cc0238825054e 0x15840d584630666)))))) (q (q (q (q (q (w 0xd5419887490a0e 0x283c06c805f0646 0xf244da845908c2 0x56c1d682770876) (w 0xac2cb896b026a 0xdbc4dd8042808f 0xefc1a185dd086a 0x17c1aa83310a0e)) (q (w 0x1164230847701b2 0x4d4023896b136a 0xd644c540478056 0x17e240882080b3) (w 0x10d41a880430681 0x4d41e481650caa 0x11c00c896b0056 0x1f5c14187868057))) (q (q (w 0x141a023c8370f7a 0x25ac087c3c70796 0xd340e541358056 0x14240f4891f0076) (w 0x3e4566859b02ce 0x25ac255813513fa 0x26a4077415b8056 0x14220e4c6e111a6)) (q (w 0x27aa0e5c1e303c2 0x122c0e4839b154e 0x2c450b41c98056 0xec1a6815b0392) (w 0x12944fe8acf123e 0xac25580f9159a 0xe20adc96b026a 0x12ac40981c9801e)))) (q (q (q (w 0x247c1c4803a83c3 0x8062bc81a10a82 0x2b3407c81e102b6 0x25ac09a802b0956) (w 0x97e186828c82b7 0xac4fe80d70246 0x273a13bc96b026a 0x1b0456780f9123e)) (q (w 0x25ac471827700c2 0x9de0ad81350056 0xa2e090812314d9 0xe241d78313050d) (w 0x35c091828b0072 0x56c4b5859b0056 0x23ec4e7428b84ee 0xa2c2648acd01f2))) (q (q (w 0x4d4015896b04ee 0x14fc534415b82b6 0x15e40d0854108ae 0x2a8409f42778c2e) (w 0x443fc819d04ee 0x1614144413f81f2 0x35c09188c30517 0x166c0ad813f00c2)) (q (w 0x165c09a802b12d6 0x1b844c68798826b 0x20840bf852713d6 0xa3c1578159104e) (w 0xac09a859b0916 0xec1a6828512d6 0x27f4567891f159a 0x25ac015810f01f2))))) (q (q (q (q (w 0x129403a83aa827f 0x6141b08acb067e 0xac42ad8aa504de 0xa34142845308ae) (w 0x4fc00c87f902d6 0x72c56681350b36 0x3e44fe8acf123e 0x1d64b5802b021e)) (q (w 0x4fe22b83811491 0x78203ac59700e9 0x2b3432184a70402 0x56e4b584a701f2) (w 0x23ec36682770021 0x2b342648357080a 0x165c0ad810f01f2 0x1d64b5802b00ea))) (q (q (w 0x97c03080630515 0x48c06b806112d6 0x29920adc02b00ea 0xebc1a68331074a) (w 0x1d44b581350246 0x5ae0ad83890056 0x21a440a854f0249 0x49641b884f10c6)) (q (w 0x1bcc47b89131041 0x4960928a450b7e 0x188a0f0c269046d 0x5ac02d808901ee) (w 0x56c46188850242 0x1d409a812301ae 0xf40b840f78056 0x230c4b580610a16)))) (q (q (q (w 0x78409180d702b6 0x4d60158075026a 0x2a1429d85610249 0xcbc1d7846312d2) (w 0x122c07b813506b6 0x56c2cb84ab00c6 0xae01580750976 0xbe44f280130391)) (q (w 0x25ac25485d5121e 0x141a03ac02b0c36 0x4a07bc57f06aa 0xe407b80f9136e) (w 0x1952092c02b12d6 0x15fc1e481650bfa 0x494008896b0056 0x4d617c89b6824b))) (q (q (w 0xe1c1bf888b02c1 0x228400784610afe 0xac09a801501b2 0x25ac09a812512d6) (w 0x141a03ac0750056 0x4962c0805d069a 0x25ac09280130071 0x4960158075097a)) (q (w 0x56e00985bd0379 0x16040a7c14f0a11 0x49425e896b02b6 0xada092c02b00ea) (w 0x1604144415b85f2 0x247a0b0c01113ca 0x3c17c816b959e 0x12f44b58161024a))))))) (q (q (q (q (q (q (w 0xe4a03ac02b00ea 0x22092c4950b02 0x12fc17d800981ae 0xe1203ac02b00ea) (w 0x5c6230845901e6 0x1424285861312bd 0x2b320e4c16904d6 0x257a0f0c9b5065e)) (q (w 0x8060b4826b0472 0x29f213bc35b1599 0x15e438b42898aee 0x175c25f86868517) (w 0xabe25e890e855b 0xae6114865f1395 0xc3655587431545 0x4a188c32b0679))) (q (q (w 0x60a189c4bd097e 0xbf415b432382d2 0xd0617e8a16867f 0x2a4a1a1c2450f1d) (w 0xcbc28343558afe 0x46c4ba846106c3 0x254445543638ba2 0x4a6094830a86df)) (q (w 0x9da07bc0f7149d 0x25921bdc4bd097e 0x26f41c68975009e 0xe161a6836686ff) (w 0xdb402482a70dc5 0x16041898689001e 0x58425485e306de 0x10542cf84bd097e)))) (q (q (q (w 0x1262ce85990952 0xa121b7c2eb14a9 0x78456783ab0562 0x12fc2ad837b0626) (w 0xdbc17584a9077a 0x894092436f8b3a 0x12fc25e836f0092 0x77c38586d08093)) (q (w 0x15c1b686890bf6 0x2a7c0b084d10026 0x66c2b081350bc6 0x4962cc89450afe) (w 0x584009852900ad 0x204428f885e83bf 0x4d400481de86db 0x16644a2857f0336))) (q (q (w 0x15a004c2eb0092 0x4920dec1bd0a46 0x1242cc84150012 0x26d40de40098b3a) (w 0x11d4470845901ae 0x1252092c1350b32 0xaec17b857f14b6 0x220dec135044a)) (q (w 0x2602481bd024a 0x12f425f89f31599 0x29c07b40498012 0x12407bc135067a) (w 0x40c00940098012 0x12f425f88aa8093 0x1c7c17d88aa8207 0x15d432c810314be))))) (q (q (q (q (w 0x27ec43240098012 0x77e51087e0824b 0x53a112c78913dd 0xdec566831303fa) (w 0x1ee20a7c4bf097a 0x1e743f487d30486 0x10e41fa424390ca 0x784283811d0656)) (q (w 0x5a431988aa823b 0x11642e8811b0602 0xc9442e42bb88b6 0x22c44a942eb90c2) (w 0x23dc35a82eb13d6 0x172c17785e285d7 0x22aa1b7c581136e 0x174415d82f1136a))) (q (q (w 0x46c07c42bb88b2 0x5e40e7439b88b6 0x1ea21cec2050632 0xe7402943a38a46) (w 0xcbc1c081a90a16 0x1e2c02d43ab8032 0x27641d188a8875f 0xebc1d5828f06da)) (q (w 0x2a3406680d50e9a 0x3b41cd85cf0bc6 0x278c22d82bb0afe 0x167c2ce836f0ab6) (w 0x53c2cc841508b2 0x26d41cd42bb8012 0xaec32a439b88b2 0xe8e1d185a48577)))) (q (q (q (w 0x276449786e70bf2 0x3042cf81250757 0xeac1b6412588c2 0x22ac4da8124877b) (w 0xdbc2f184f505e2 0x174416285cb0b32 0x10e60318362824b 0xd562e8835501f1)) (q (w 0x10540a780090249 0xaec23e84630b32 0x1efc35c88b0824b 0x1b4450885a50dd2) (w 0x11841b882eb13b2 0x178c2e7811b05fe 0x29aa229c59906da 0x141411d83ab04da))) (q (q (w 0x3b406a83af0662 0xeaa23bc9bd08c2 0x6a4285816902aa 0x11dc5388019065e) (w 0xbc432a855b040a 0x16041b6867b08a6 0x53c09285610afe 0x270c23f8463082a)) (q (w 0xaec23e800908f6 0x6cc1d541258b32 0x19542ad8169073a 0x3b40d485e306da) (w 0x640b885cf136e 0xcf44ff84610a16 0x11f409280a70622 0xaec23189c308f6)))))) (q (q (q (q (q (w 0x53c0048599082a 0x55612785a4824b 0x1fa43ff84290fa5 0x142c0b4815510ca) (w 0x55632a83af065e 0x554209839909c9 0x2a3407686d101aa 0x15842bf89e305d6)) (q (w 0x173c4db85d10bb2 0x116406083710736 0x49423a88e10b3a 0x3b60a780090b32) (w 0x12fc228811d06f5 0x3b42ba80090b32 0x178c17888aa8013 0x270c23e868f06de))) (q (q (w 0x15d42e5871f0b32 0x2408ec71f0736 0x7ac465400981da 0x1d0438f811b06b6) (w 0x11d425488e1110e 0x25c2004c0ed0012 0x7f401d837f13ca 0x21c08c835906ae)) (q (w 0x12e450a88e11446 0x22ac23e8a52810f 0x4d42cc88a3128a 0x35c0b040ed8972) (w 0x155a01bc45b006e 0x4962bf804903fa 0x49417d80d7037d 0x15fc0cd80371386)))) (q (q (q (w 0x12e409a80f701da 0x25c201bc009010e 0x3b625c843901f2 0x2407683590a0d) (w 0x1c2c291880c81db 0x3de4ec83a30da2 0x167c07b86ef10bd 0xec209816d0b3a)) (q (w 0x464474840d06ae 0x116c1cd8a8d0e32 0xdc00484b90b32 0x3b42c0857f0ac2) (w 0xdfc1f6840c81ef 0x9b4111414f86ae 0x104c1f783bd0caa 0x53c208840b139a))) (q (q (w 0x270c23185cf0bc6 0x3b425c857f08f6 0x11f42cc8009010e 0x273a043c03701ee) (w 0x2a2c4ba88e90032 0x25d20a7c11b023e 0x53c043415581aa 0x3dc23f847b0cf6)) (q (w 0xdc076857f0b02 0x22aa01bc0090972 0x12e409a8a5f1146 0x47c04240878aea) (w 0x11d450a88e1084e 0x21c502833d023a 0xdc00484b90e3e 0xde2cc886a8013))))) (q (q (q (q (w 0x440ce89e50509 0x144c291880a810b 0x242cc85150012 0x21e2a7862e8013) (w 0x216396808500b9 0x143c19881e5027d 0x172076c337069a 0x14443887f902d6)) (q (w 0xac404240f78bc6 0x178c07680f7071a 0x12f400485990b9a 0x21ac2ce82f9097e) (w 0x18a2042c59f0b32 0xc4c00780ed8022 0x12fc25e808501ef 0x27ac14e89f0810b))) (q (q (w 0x26b451788d911ee 0xd34198413f93b2 0x17637e805c829f 0x1eb43b5872f0f45) (w 0x1b3c47b888d044a 0x169412689770da2 0x1424517815d02ce 0xe4c4f189d9135a)) (q (w 0x1664356886b0b3a 0x6b2042c0850972 0x1ab409f41618a3a 0x3dc2cf8084827f) (w 0xec2042c4bf097a 0x169436888f70b5e 0x14240b7824d02d7 0x278c356886b0e2e)))) (q (q (q (w 0x11f425c859908c6 0xc4c0764171810a 0x5c625f84bd02e2 0x1b9c2fc8a2f0b49) (w 0x27640cdc9ad0b5e 0x99c0b5419d93c6 0xcfc11a85e3047e 0x278c0ce82fd02de)) (q (w 0x5c400786ad10d6 0x118c25f84b90b32 0x167c042847d097a 0x12f407b85991112) (w 0x1c5c4a44085897e 0x1e7443585810b32 0x21442f89490a42 0x92405c40858b32))) (q (q (w 0x22bc4f540b98256 0x4d409240f78a66 0x16744a28a1f10d6 0x116422d88a101ae) (w 0x2762092c0850b32 0x1ab40cd812508fa 0x242cc81bd127a 0x11f44f18463010a)) (q (w 0x4962cc886b024a 0xdc449a88af1161 0x35c22d846108c6 0x25142b0857f00ae) (w 0x1664432885f026a 0x49442d859d10d6 0x4962cf80850b32 0x13c1c0805b01b5)))))))))) (q (q (w 0x298c066801280b7 0x3361a5805b00a6 0x16940b5ca2f1359 0x27ac45887b482e3) (w 0x5c436888f70d6a 0x276414f83f50826 0x46c2e8816d0ac2 0xdc402780db12ca)) (q (w 0x16642ce836f019a 0x494042845908b6 0x26d41c6419b8012 0x33400c819b033b) (w 0x16741b78459024a 0x24042859908b6 0x19b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1144037462735388731),(1,237712598388855283939478208516),(3,30830375736082308503060484),(4,140202431127752),(5,63473212902461088240154199512083202054),(6,230905831194684),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,106663500726384),(14,106390158035979637269012512),(17,1459208065542299714),(18,554662427121286466494000283794),(19,98966516703378),(20,12080996517),(21,1144051209248342203),(22,1416267472091390162436849299826904521204875268),(23,2039815),(24,10847144907794660253730),(25,19184980752107337114846954213117265831977365234230374820790276),(26,1035941175671111782),(27,1884373),(28,127006613454994),(29,109414427410578),(30,116561186087081),(31,1693419986854780953),(32,145140367032329),(33,1376393),(34,1638537),(35,93701122929993593387991102),(36,8523382158137434161310),(37,15089778950057228369924),(41,13691617436),(42,168),(43,1117005968963780728),(44,9187519003931237343439),(45,66196252703304158041825426),(46,1071983717927739538),(47,128657088569455),(51,12886352043),(52,792320012116377257676477235225),(53,1585320401323098129),(54,18611017479185178991377928238252908562),(55,96718529974004236287385648),(56,105563922088092),(57,67707742059751467805286459),(58,136903896236219),(62,115153763410032676957593625),(64,16711942240),(66,9408893443064945402069),(67,4612194959274101088282),(71,93091900048575593386844185),(72,1243008891927830546),(74,114912791199944),(75,116560313417877),(77,93696436745360302324047897),(78,3383639),(82,10256777031044749778962),(83,13624737989),(84,968380583385489559),(85,999917328065290387),(87,100066162565266),(88,117658348609682),(89,122609909285015),(91,208915598319661),(92,693275741697957414579277602836),(93,11275272232),(95,3449175),(97,15121510078609214046209153087049875460),(100,14351828114618972332050),(102,2843663555494094631748083436054617074695291001),(104,1144045712696787135),(111,1711436585461309493),(115,69787045954232404243156014271750520836),(118,7600932352364161155193),(119,17047289982),(123,579393721376191069620806434876),(124,127007418998942),(129,9408911461311745581230),(130,11437553315291949621270),(131,114859537981652103437107245),(133,945889557857503962288917987359),(134,115463853326510728799469599),(135,15503974607),(136,77078319217912082282799267),(142,77077692010601927501635797),(146,9408893443064676917435),(147,96717644530287048760139807),(148,96717644530288698296041501),(150,37782326334113491792052244),(151,10625756967207516225564),(154,1148544913472184495),(155,123156108132508),(159,5111781309110132048124472943083641),(164,1711436584387567645),(166,1040455223880638665),(167,1040442578087477443),(170,70730351788226114873450643),(171,1013431976647540908),(172,98967590576290),(173,1153061707843068079),(175,4694447075082885402826061706540818800977166340),(176,16644374649),(177,11215908654132681343016),(181,100067638714425),(182,1040435979809480854),(184,1693453527530020952),(186,1720444882952658999),(191,9187518986335896805540),(193,7084378482304758366344),(197,470968576149796767899684002923542193684484),(201,6369414459848786694579663816376346),(202,1135019818925662388),(206,1053969320089575618),(207,8781713157804248031390),(210,102266125508775),(215,1878059874593202226),(216,792374714829109685930913316909),(220,130870204740245898366631972),(223,104466155413658),(225,309514329630070912962005499929),(226,1711484415022424117),(228,1121523313090568350),(229,15503597743),(236,11437233557518980341782),(237,115463853326510728799469615),(239,114856217842503288603115616),(240,127007217705118),(243,1153061708111864023),(251,11806208973589176557600),(254,1148549312122773662),(255,117572721930475793989894150),(256,136904701305001),(259,105564995961004),(277,11437233557519181594646),(278,8539483772414766191041708695150614),(283,122607896027295),(284,1040436529632567462),(285,7121298996997744017558),(289,623996740063656315077446795377),(300,98964167139369),(303,8633932013241286017178),(304,11585118262331840045098),(305,14093884482798926438455),(315,8523359645637191155870),(319,14094366416893698367582),(320,9372063005311704694879),(321,11437373172956055117849),(324,9298217486070337626316),(325,129208119845033),(332,76775312950217184135258313),(333,11363613216609780801565),(335,12080865429),(336,3121467),(337,3121473),(341,1711436584051974173),(342,1148554808875557023),(343,1153061707843330255),(344,112163139592379),(345,116561655242855),(346,1144042963245850720),(347,1153061707843092655),(348,2535462151401982389519270893846550),(350,1135012671898730676),(351,9298167941526634266821),(352,12986944728738331992096),(356,871586865458995224971913453600),(358,96718234826095758131191840),(366,14056842373115293614154),(367,1720444883153936415),(370,1040437629345521833),(373,126039814907786119481245770),(386,1144028117624897718),(390,72240918645324756391542920),(393,1148540515224412334),(394,1062978720179642575),(395,96717644530288698296016921),(401,69822550461232087735541896),(402,1630365194897940554),(404,12027736557651680100423),(406,1121520016770474167),(410,2039920),(412,9298230999067840258243),(416,1148544910854840470),(417,37782916625419701114314772),(420,1153061707239186625),(423,999917329072120009),(426,631421359645206677371137474718),(432,130857387516099),(433,631421359755927690704930324639),(439,77078319276465475716628655),(441,2039849),(442,145655974592827369775372087065332959723524),(447,70730351788226114873671831),(450,8523368653936024649923),(457,130857387352239),(463,1148554809949610209),(464,16711991420),(467,130305551278274),(473,130857387614403),(475,210015244378174),(476,126941269766614630185648198),(477,15034097867),(481,9408897944465280819347),(484,15503843494),(486,2031784),(488,2292152470062705267505270049783812),(490,767561210961707746907247755289),(492,68010268698602297154412704),(493,8523395679381676802206),(494,115757045584086491657052185),(495,14647012050793696116740),(499,14647124667723489001476),(500,15906611389),(501,96717644530288698228908057),(515,4686036006805235810396),(525,3434404605919777638068939945755324289921368068),(530,96718751479049958145302553),(532,4612172442925231693850),(545,20771418766623103065175181218470658098),(552,8781708647608557986005),(569,92367097372725),(593,11363464596172608577555),(611,999917328065282203),(614,299610809463487925791524094008),(615,231452701007907),(618,106390158162085375443140688),(639,1878060973500547109),(646,1148544912465666214),(652,128656686538949),(653,3137917),(658,18776927656597554358921924727409786884),(662,1720444882952659003),(664,231454110531634),(677,1121523315708190921),(680,11363685296194319745077),(682,7084410014100092207259),(684,1148557009912447166),(685,16913375466),(686,1071985916682657962),(694,517250301749835605491336490396707723460612),(695,209463542431794),(696,14942159955973048942596),(707,139654017630367),(712,999919527357046943),(713,15033704603),(714,237501088940082),(732,2535568624824790168057856701931545),(749,126456857641106),(754,14351958748145626693636),(755,1693419986250801177),(756,14499438098204019703812),(757,1769969080590188548),(758,14794631044877875544068),(759,14610163604140780027908),(760,37783396389402548013301813),(761,227055728476210),(762,15089787958356128956422),(763,14093884482798926389303),(764,3449209),(766,1071983718397493406),(767,3547457),(768,1967626492090138552566260229922841),(770,14315015698961427202052),(771,67707742059751467805737019),(772,231453774987314),(773,235302065684530),(774,14942204997467551956996),(775,3514711),(776,14351918195407746891782),(777,131404995747998),(778,14610172612439680614406),(779,1062978720179380399),(780,3383643),(781,1148554809278423230),(782,2285845),(783,71938207566063035659657382),(785,122608164495519),(786,126457663045790),(787,1153061707843117231),(789,3449113),(790,1544803397839364149),(791,4612172441275964235802),(792,3219739),(796,1148549312122437783),(797,1878054926186668085),(799,3252519),(802,37782916629923850497703956),(803,3219755),(804,96718677547956825762471984),(806,3416379),(807,14020390286112150356027),(809,314464276250909056229360156710),(810,1638568),(811,3449141),(812,1148547112294113455),(813,1445724206037213237),(814,1071983718196175017),(817,3416411),(818,103366625961301251488899097),(819,229254751731762),(820,3383611),(821,3219787),(824,37782916652445147639250992),(825,12618009845614873600022),(829,4746633558828223189341617905713308),(830,93701049143017298549768254),(831,3252549),(833,3252551),(834,1720444882751512638),(837,116562058395806),(838,963874786144207003),(840,232759326963731764562383650841),(842,1058466322244468931),(843,15237582610421116452943),(844,1135037963753324746),(845,1071983717927633042),(847,1153061708111863998),(848,7822230227553142399032),(849,126458199416918),(850,2810167),(852,1720444884026613847),(853,3514721),(854,136354475982937),(855,3416421),(856,3449189),(857,123159664599129),(858,3416427),(860,3481963),(861,981884780365406231),(863,3481969),(865,1720444882952609847),(866,15704498285),(867,864793395117137981),(868,1144019870682701883),(869,8634085152667758051421),(875,123160268906652),(879,103366625961301252495564825),(882,127006881996969),(888,1144037465285902431),(893,869299193969451174),(896,113261375971486),(897,1711436584052072501),(898,1376377),(899,11437274093764252966950),(900,8043744285420178628660),(901,15385584476995955048555),(902,11363739320698083385380),(903,229255087276082),(905,136903559970902),(910,126456051933238),(911,1148547113099706558),(912,9372022478411073536182),(914,936859236700815528),(916,93696436884977388666372121),(917,11437274093764252966934),(920,14056711752231344865312),(921,93091900062088041737895956),(922,38387453497865138430500917),(926,3137857),(927,314466089639638481471992668185),(928,1058467972988494019),(930,1711436585125814331),(931,1035951068121260128),(932,1736872),(934,1040437629546848425),(936,1711436585058967643),(937,16913473660),(939,1148524020133863590),(940,1071986469458370723),(942,2039932),(943,11437553318590417379366),(945,117659019386966),(947,14056689230934203318308),(951,46527523642119645642300970085850218516),(953,13422698520),(964,1711436585125765173),(969,1148544913472151727),(973,9371810782839703584831),(985,792351146642277355529981182014),(986,8633913994991197044797),(993,109963377516598),(998,8486367065097252626491),(1004,1053965465221079073),(1005,13423296570),(1010,208915598680141),(1013,9297996782744386895935),(1014,106663500800151),(1015,13423345728),(1028,1148520721666203814),(1033,1013432526403297454),(1057,1053947874444697664),(1064,15705358435),(1067,1153061708111552687),(1077,2031846),(1078,16644882552),(1079,864791196093849657),(1081,1040449724912951465),(1082,127006881947811),(1083,14093884491596361900119),(1084,14462598659850004201478),(1085,1582191371073917402547305542893572),(1086,819754092590473269),(1087,1711436585125814325),(1088,1711436585461358645),(1089,115460680734267066616119355),(1091,1148547112361484495),(1093,1148557009912447198),(1094,3383607),(1095,115465402853035462873514063),(1096,14499483139698522718212),(1097,8523364145386782736542),(1098,11363757335096324431908),(1099,9150409311109021220904),(1100,38387453335714659312222246),(1101,100063880609846),(1102,93694961032856553415655449),(1103,15034024032),(1105,1148548761293119647),(1106,15033229408),(1107,1135037412923506842),(1108,4612231013361833705528),(1109,1071983718733037726),(1110,122060556427291),(1112,1630371791967707210),(1113,1630365194897940522),(1114,1071985917487964323),(1115,136355146301539),(1116,1121501872815145085),(1117,11363757331797856657444),(1118,127008023060646),(1119,208915598762044),(1122,1040449725718405270),(1123,1387139475112869893),(1124,11437945212581298225211),(1125,1148547113099509926),(1126,1720444884026662999),(1127,1711436584387829820),(1128,1148538315932745878),(1129,3383679),(1130,210564597612600),(1134,130857387614409),(1135,983045),(1136,1013431976647631002),(1137,1144042963716391110),(1138,1720444884228071518),(1139,103366625961301253300871193),(1141,106389051217826615440973849),(1142,77077323017168709748220087),(1143,3449143),(1144,77379554490087314837536928),(1145,1040432681274646678),(1146,77077839584549566758051999),(1147,3416445),(1148,140204444491991),(1150,1720444884227965007),(1151,1153061708111790287),(1152,1153061708111470767),(1153,5111474258871856404499380545429554),(1154,3514649),(1155,1013430327178879126),(1156,3416373),(1157,9298023808193998979221),(1158,2629941),(1159,1153061707843354831),(1160,12654858281820885524505),(1161,208915598811228),(1162,1720444883154165822),(1163,1148521271623344282),(1164,130857387352233),(1165,1071985916682657967),(1166,169882935853116),(1168,11585118262331840045082),(1169,1720480069539602519),(1170,9298167941526634266833),(1172,309514329740872988888255602720),(1173,4686036005156035477596),(1174,13422690407),(1176,37783101322572609528234026),(1178,1711436585461702748),(1179,1720444884026400827),(1180,1144042960293060660),(1181,3547447),(1182,1040453574143418569),(1183,1153061708111864030),(1184,963874786412675223),(1185,11363464597822077575204),(1187,15436677232),(1188,9408956492909703970936),(1189,102266795630643),(1190,1153061707239055519),(1191,15436775624),(1194,1008926177526521949),(1195,1720444882482872351),(1196,1720444882482815007),(1197,15495828025202067570717),(1198,14094177263506634424379),(1199,1040435979876753577),(1200,119860995219539),(1201,2040038),(1202,102265051635863),(1203,105561505767488),(1204,1135030266232471725),(1205,1884372),(1206,8191340768108593004690),(1207,4612172461069388365874),(1209,2039860),(1210,8634076146023695663258),(1211,102266796671027),(1213,1736777),(1214,15436775523),(1215,1736904),(1216,8523323610241357299858),(1217,93700274307639331088908310),(1218,130857387679935),(1219,140202632265839),(1220,105563922088091),(1223,117661971701783),(1224,1711436585126076507),(1225,855787295844130979),(1226,986406526565646483),(1227,1736825),(1228,12618144953603694714950),(1229,4686036005156035239995),(1230,571994493996662073095202496662),(1231,1121523313560445097),(1232,1720444883153903647),(1233,11437553315291882373142),(1234,1873567271356948535),(1235,1153061707440644286),(1236,14094366420192233250910),(1237,103915929772194),(1238,12080586804),(1239,16644472884),(1240,38387859380279605239406648),(1241,14228717681),(1242,15503843531),(1243,1148544913472209071),(1244,968378385771577491),(1245,1153058408301600937),(1246,999919527357005975),(1247,1144019870683103295),(1248,77380661222659848177696918),(1249,121510733455532),(1251,127006546518185),(1253,96718677547956825762471968),(1254,9408915964910835785879),(1255,1040449724778561682),(1256,1148540514955804839),(1257,9408879927317589729454),(1258,118477608298068373619736582),(1259,102815747006615),(1260,16912449657),(1261,123159665344601),(1262,16913465468),(1263,1144037465016631391),(1264,9372081019710214209631),(1265,16913350765),(1267,14020088508102268690485),(1268,1004422027338637506),(1269,208922913775676),(1270,927848187544453232),(1274,114857251139424284143157368),(1275,932350688801276086),(1276,11584848046354197815322),(1277,614088988508995584237096124442),(1280,995400533492850834),(1281,1053962722549948575),(1283,864790092890742843),(1284,1153061707239121071),(1285,76170591776986187913601178),(1286,140202833617055),(1287,123709890977964),(1288,14020579443897663463516),(1289,7600896323567142273179),(1292,954865387798782015),(1293,11585118260682169860122),(1294,7084387493899240202298),(1295,131407344656581),(1298,549711574101263045380489625754),(1299,986394981894971547),(1300,1148547663123570861),(1301,779216205366214819),(1302,589330793994095836804391616658),(1304,16644489270),(1305,954868686333141051),(1306,864791191529971771),(1307,954865387664547901),(1309,14094370921041806483550),(1310,9372062987717371166783),(1311,138554169589859),(1312,138551887888497),(1313,1144045712696926382),(1314,16913072252),(1317,1008922878186233937),(1318,9150449850652828827709),(1326,1067459227311104173),(1328,9150512907099087233144),(1329,8633995072433504403602),(1331,1860040527677186101),(1335,1896069324696117301),(1336,1076488967493869762),(1337,1153061708312797359),(1338,46528091574353997988149275245066780692),(1340,66196178785715777160044691),(1341,1067475172176011466),(1343,77078319276469324007325879),(1344,131407344877727),(1345,4746633558828149357329325988479122),(1347,123156577525856),(1348,115759333137980367646924825),(1351,105556941922357),(1352,136904298799297),(1354,98960409042999),(1355,1135037413259452628),(1356,52178243255081260601996605983754985491),(1357,1715925339601297461),(1364,13423263798),(1366,93699573304411102552449046),(1367,116561118937145),(1368,116561655111769),(1369,792726454290939941),(1370,8191340775256492654774),(1372,314470017726169984386585640985),(1374,1153061707239137467),(1378,4686036004055584063548),(1379,230905831325756),(1381,69823362217059869948977298),(1382,127007419056286),(1383,15503581355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2435963,get4 s2435963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2435963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116406680d514f1 0x21422d859d06de 0xfc41b340cd8b32 0x27ac38587b48337) (w 0x104c0b886d111ee 0xeec4ec819b07ea 0x1c920cdc59d08b2 0x178c2b0819b0e9a)) (q (w 0xe342e785d1069a 0x11641dd80630236 0x14400485990b3a 0x21422d8125019a) (w 0x1444da8a1280a3 0x16641b780cd009a 0x116c2ce8459024a 0x1462cc886b010a))) (q (q (w 0xa74162898701ed 0x21943f489fb09da 0x278c028885b0f72 0x116c1b880c10b3a) (w 0x494042859908b2 0x217451f853480a3 0x1b4447b86b50b5e 0x51435681710312)) (q (w 0x15840b0815302ca 0x280401285d102da 0x278c23d89c308c6 0x21449e847d0b32) (w 0xfb423f812512ca 0x240288455029e 0x3c2bf85fc804b 0x11f41b7802501aa)))) (q (q (q (w 0x24042859900a2 0x11ec1c28a62804b 0x9423083bb0012 0x33602883ed010a) (w 0x640a2ca250719 0xeec004847b019a 0xfb4042802508c2 0x5c0a240cd80a2)) (q (w 0x11841dd83ed019a 0x11ec0428009004a 0xcbc4ba402580a2 0x9443540cd8782) (w 0xf3c2c640258b32 0x1584328861502c6 0xb640c785d107be 0x286c21482c505ae))) (q (q (w 0x1d943a7872713f6 0x1fa43dc885f10b6 0x9ec1418782828b 0x30423083710a6e) (w 0x299c1f283e3028a 0x278c4e181ab0fa6 0x13b43f488651096 0x1ba435c86bf11de)) (q (w 0x1b9c29086e10cd2 0x14423e812513ea 0x20cc3dc885b10be 0x940048085127a) (w 0x8ec2f141618b32 0xdc417f89bd0b9e 0x15842bf853300ae 0xdbc0b08a7f112e))))) (q (q (q (q (w 0x13b44f180850a06 0x14843ce86e90d72 0x14423e812513ea 0x1664012885b10be) (w 0x4fa012c59910d6 0x167450f8a7f024a 0x1464004834f0b32 0x1460428459004a)) (q (w 0x494042893d027d 0x4fe2cc80090b3a 0x2a0a0b0c35f0a15 0xdfc50180d502da) (w 0x29fc2bf867b12ea 0x2142cc836f027e 0x9419d8337024a 0x14423f859d0012))) (q (q (w 0x116a028c59910d6 0xf8c0a280c107e6 0x212c3e9860907ca 0x1afc43287e90416) (w 0x54437086690dd2 0x24f441985210a02 0x27d437386b110d6 0x151427681250b3a)) (q (w 0x1ee4199885b10be 0x1440048085004a 0x280c11e413f8b32 0x225c2bf805706fe) (w 0x21ac1b7813f14fe 0x217c2ce85110a42 0x1664012833700a2 0x167c09280850012)))) (q (q (q (w 0xfd42cf829e804b 0x11d400488e10862 0x2622028c0250952 0xf5c27184e50bb2) (w 0x1164028851900c6 0x11d4254843111c2 0x1e9a012c009004a 0x1dac3d187ad0172)) (q (w 0x145c01a40518f62 0x3c01d801b1196 0x4444a483130e02 0x12f401285990cb2) (w 0x53a00dc59d097e 0x2b3c2a040358712 0x2241c980b2810b 0x67a059c3f100ba))) (q (q (w 0x9c34d804d114e 0x1dbc3998a74804f 0x1464bb886f00a2 0xc640f8816704e5) (w 0x2424482805105de 0x1ab40b886d10db2 0x1f4c1a1878280a3 0x1443dc87e910ca)) (q (w 0x150c0e681c70682 0x1b5c0298a29032e 0x22c01380930106 0x115c1c180b307ea) (w 0x12f425c8599010a 0xd400d859d097e 0x2401285750206 0x28b200dc0370b3e)))))) (q (q (q (q (q (w 0x13434c855f0712 0x15f42284027809e 0x232c01b4035804a 0x1c04008800f0076) (w 0x12fc00d80350626 0x21aa00dc025097a 0x166401ac025023a 0x196406d401b8036)) (q (w 0x90c42f403780c2 0x15d402e81028077 0x9400d833710d6 0x166401a85990012) (w 0x146567853c809f 0x59c0b787050075 0x157c0e381c103e2 0x167443580f900a2))) (q (q (w 0x12fc00786590afa 0xcec0128599097a 0xd402780090036 0xda004c59f0b32) (w 0x6e030857d004e 0x21aa013c0ed00ad 0x1664013811b0e3e 0x11d444387410036)) (q (w 0x2425488e10b3a 0x3e4435401b804a 0x354509857d0ba2 0x221c00d80cf0786) (w 0x12a423a859911c2 0x1182004c0250012 0x5a4286401b819a 0x9e5258820804b)))) (q (q (q (w 0x265a01ac523101d 0x13b453340378012 0x2401b88228077 0x16041c98606806f) (w 0x12e44b5859b0fba 0x13e004803700ea 0x1463ee80731049 0x189a02bc2550be1)) (q (w 0x13c01b896b0bae 0x12f425f868b0012 0x19407c404f8012 0x17602789b700c2) (w 0x21aa039c2931121 0x147c408405d80ba 0x2162f185ce8107 0x26dc17e82ef06a9))) (q (q (w 0x1f42049c0610b02 0x24a059c8610852 0x1744b5804f00ea 0x1474041405d8012) (w 0x20c01a885e8107 0x148428e879c806b 0x24e0b283c88107 0x22aa042c2f70109)) (q (w 0x2e638f857505fe 0x1fc43d583eb0ee9 0xc943e840cd9036 0x26e44e740cf8f9e) (w 0x273447a88d102da 0x46c00d88d081b7 0x1f343d940ed823e 0x44651980cc8207))))) (q (q (q (q (w 0xffa08dcaad0f89 0x165c01b411d8c1e 0x7f4380850a824b 0x13c2e8813f8afe) (w 0x516004896b00ba 0x25b4007805b0719 0x25fa02dc00f12ea 0x171c2fe81638012)) (q (w 0x514004896b00ba 0x4c008805a828b 0x174027890f0023 0xdc004807512d6) (w 0xd8c4b5405b828a 0x13c0a2c0630012 0x10a4520416f80b6 0x278c05989e30f86))) (q (q (w 0x1d402840b38fde 0x24092805b055a 0x8043924171806e 0x26744ba4197869a) (w 0x5c4031819706fe 0x25ac02782bf124a 0xdc02d800900ea 0x5bc2e38163024a)) (q (w 0x173c17f805082c7 0x16c156804f02c6 0xdc0048075024a 0x19840ae822e82c7) (w 0xdc404c82eb0a16 0x30400d846111a2 0x1fbc05982c70422 0x2aa415680750fb6)))) (q (q (q (w 0x514092854b0ac2 0x25ac027805b02c6 0x51406d8009006e 0x13c02d816301da) (w 0xa2202dc00912d6 0x2e41c3831514f6 0x2a5c0d2853c8167 0x1a843ee40b992d2)) (q (w 0x142405c845a81b7 0x175c09280b30aaa 0x16c38f85750b96 0x1d402e804f12d6) (w 0x2532027c009006e 0x281c3d2405b897e 0x2ce2c085ca80bb 0x4205cc2f70b9d))) (q (q (w 0x27b2008c04f0952 0x165c41240ed8026 0x89a092c0370012 0x1ae44b980cf151e) (w 0x19842cd86e912ee 0x118c175815d1422 0x6c22d83710a16 0x172c2b082c508c2)) (q (w 0x17540598555024a 0x25ac1cf85970c36 0x2401b80750952 0xab4008401b809e) (w 0xabc059839f00ea 0x12a42ea800912d6 0x42067c037009e 0x1d41cf801b00b6))))))) (q (q (q (q (q (q (w 0x244b582af0166 0xdc02784a90baa 0xd4c4714009819e 0x3fc1144011896e) (w 0x24008401b8202 0x12dc20288e28023 0x158c19240378012 0x16e47780e6809f)) (q (w 0xa9c0fd865b0611 0xefc1e584e8819f 0x131400484c88203 0xb6153802c824b) (w 0x19ca0a2c9551049 0xfaa0b1c09f0832 0x28742e0416f8e7a 0x242c143417192ba))) (q (q (w 0x10b42064197837e 0x23ac3f9419b8962 0x1fd20cfc7771056 0x20a20d5c7c905a2) (w 0x1b2450e41ad8d76 0x258440b41b38f36 0x7064138009037b 0x23bc05f86650e51)) (q (w 0x1f643fd41c78dea 0x1ce14a8072839b 0x1f220c6c18d04f9 0x124424687d70012) (w 0x7ae004883c83cb 0x7c62ee84351375 0x138c27480f500e1 0x2b34090840e80e3)))) (q (q (q (w 0x7f61a9840b021e 0x4845664223885e 0x12141ec42258812 0xf8c27b8666844f) (w 0x4c0078980845f 0x824016400f8c4a 0x1802009c2d10482 0xe42ed402d891a)) (q (w 0x6ee0dd81808073 0x8ee0a583e70ccd 0x90e2a682a90b61 0x1372126c48f0a59) (w 0x2642127c12b0842 0xf8430042678a9e 0x1dfc41d87cf0832 0x9ce20c860084db))) (q (q (w 0x27dc2e683cb0b9d 0xa2617f800e84f7 0xa4e00784b311fd 0x170a14ac41709ad) (w 0x3a0eec5bf03ba 0x9617e82ff004a 0xab640180090fe9 0x1584285815d1131)) (q (w 0x3a157c8dd06a6 0x130426183530cba 0xb5e2ec86268577 0x24a216cc0450645) (w 0x1064246812b08ce 0x1edc3c0884910c2 0x3e2175c83d1062 0x147441e4305860a))))) (q (q (q (q (w 0xc4e2b1885e8623 0xc740bb87210a11 0x45418243158642 0x14241e48584860b) (w 0xc1418d820302ee 0xba40074177862a 0x15dc2bc800e85d3 0xc560878acc860b)) (q (w 0x102a18dc11309c9 0x12b4112c40f044a 0xc8e1ab83218816 0xcbe3c0841d1061) (w 0x54e0a981bb1455 0x6ee0c180610619 0xc3623382dd1321 0x206c40c802709a9))) (q (q (w 0x3cc0294027904e 0x93a029c28714ba 0x130c00740f387a6 0xbec17c800e849f) (w 0x234c2e280468663 0x11e37386e111de 0xcce2e0851b0c9d 0xcee27584f10061)) (q (w 0x182a16ec2dd0b5d 0x12d4007411d823a 0xcfe1e58124867b 0x1ef219ec4b30679) (w 0x1eb438484910012 0xcfe19f85cc8683 0x14e1d483e900a5 0x172a178c2f1001d)))) (q (q (q (w 0x207a1a1c5cd0246 0x22401c434b89da 0x1f1c0b781748113 0x20ac3bb87ad0fe6) (w 0x1f220b7c1b30fbe 0xdd21a7c7c707c2 0x2744521435586ee 0x444486894286b7)) (q (w 0x1fc43d587dd0522 0x161403183da8223 0x2a3c3d3435b86b6 0x454478435f952a) (w 0x2cc17d800e86c7 0x782059c5cf121e 0xf142c28a7100c2 0x7841b0819c83c3))) (q (q (w 0x201c28f8830833b 0xad444187e083c3 0x1b8446988170922 0x20921b0c9e10b62) (w 0x9fc37988f713d6 0x9fe41389e306c2 0x67600483810339 0x184264801112fd)) (q (w 0x240b285090b0a 0x1f72008c96b0126 0x23bc1b0c67d0c9e 0x26a40d986f5008e) (w 0x2c40f8816d104e 0x122c00884a51596 0x165c4f1859b0056 0x161403080d10ac2)))))) (q (q (q (q (q (w 0x24c00481650a12 0xd82008c96b0072 0x1bd437988ef11ee 0x5b441381b30b82) (w 0xac56580b103e2 0x14242b080930012 0x11e4b5803902ca 0x114057826b0309)) (q (w 0x11c21688bd120e 0x11e4b5803902ca 0x8fc13781470221 0x1140c281810402) (w 0x16140f1859b0056 0x25ac04981650a12 0x164c4ba40af8012 0xa3c028826f0632))) (q (q (w 0xd4c058816d04fe 0x1840088047015e 0x14242c281e301a2 0xe4049816510ea) (w 0x278c2cd80090056 0x2092008c96b0b2e 0x5a4023c27f146e 0x28dc13f40518a16)) (q (w 0x1441a68a450402 0x444b5859b0056 0xd6a028c5970012 0xecc372850b02d2) (w 0x1612049c019139e 0x72448c806300c2 0x25b2030c96b0012 0xac409858500c6)))) (q (q (q (w 0x2be4b5819d0012 0x19f44f5887f00b9 0x1bcc47788f70fe2 0x9bc0d981710dea) (w 0xd3402280ef030a 0x2bc37281670396 0x166c2cb89e30ac2 0x24c02880610056)) (q (w 0x176004896b0022 0x1f74199862f1271 0x73c507845d0182 0x5e40bd82bd0366) (w 0x24015859704de 0xa9c43e8766815f 0x17740bb40d190fe 0x51c4d580d11086))) (q (q (w 0x55a068c93912ee 0xa8c3244111840a 0x6cc421887f10fa 0x3440c381f30222) (w 0x6a405780451272 0xd3407781671026 0x174284802b0a0e 0x24c028801900c2)) (q (w 0x25ac008819d0012 0x166c2cb89e30ab6 0x6cc19987dc81a3 0x4442c8831e828f) (w 0x3440a385dd0262 0x156c4f1859b015e 0xcac024819d0b2e 0x184283834d01de))))) (q (q (q (q (w 0x6a404980511026 0x25ac02e850902ce 0x2401580110032 0x1eec2b18ab88033) (w 0x1e1443087d50fd6 0x25dc2cb801910ba 0x3bc284815d0b36 0x18402e8507069a)) (q (w 0x24015896b0022 0x664d581768023 0x116c4da80d504ed 0x283c0f880170222) (w 0x27a44714049840a 0x7c42168049021e 0x9bc2d580170012 0x48c08b831c8093))) (q (q (w 0x552028c10f0992 0x2ad202ec01700c6 0x3c4498061936a 0xde00a803700ba) (w 0xd441e4817d06d5 0xafc492805d001e 0x10dc13f828f00a2 0x16ac1008049006e)) (q (w 0x25ac004802b0b2e 0xde101826f0022 0x182024c4bb00b9 0x1240078893021e) (w 0x165c1008047002a 0x166c4b580090056 0x80c01b85dd0022 0x61c5058158806f)))) (q (q (q (w 0x16405584c7008a 0x165c25b83590a96 0x4400a859b12d6 0x11a024c03704de) (w 0x2401585970402 0x61a023c59b12d6 0x7c402282010032 0xc6200cc26f0bba)) (q (w 0x25c4ca80f9026e 0x25ac4d58159009a 0x14613780150b36 0x11400784bb0a95) (w 0x124028818702fe 0x9bc01b8019008e 0x166c4b580090056 0xcca008c011002a))) (q (q (w 0x209c3ee805f0596 0x444f188250fe2 0x166c004802b0b2e 0x1f2c0f287c68023) (w 0x1e8c12987c08033 0x42015c35f0eda 0x29bc3e840118b32 0x11e09180f8806f)) (q (w 0x1c1a024c91d0431 0xe9c29d405180b6 0xa5202cc0a70672 0x277a02dc0e501d6) (w 0xfdc265848d03d6 0x3c2bb85fc80bb 0x1fca049c28b00c3 0x25e24c87c705a2)))))))) (q (q (q (q (q (q (q (w 0x1dd43f881c31035 0x29e41288190fba 0x173c2e6857d0679 0xbfc14940ab8baa) (w 0x106401640af9202 0x34617587fc805b 0x172c2e7857b05e1 0x206a06ac5d710ae)) (q (w 0x5405840e59562 0x5600a80dc8163 0xe200bc01701b9 0x34c01c40d981b2) (w 0x34e2ba853a8073 0xf5206ec00911d9 0x944067410f8422 0x44610482b8819f))) (q (q (w 0x3da081c1030fc5 0x16ec0b740f78a56 0x1461208050822f 0x17a430a89d50319) (w 0x982091c21107be 0xc2098c7890542 0xcf42e741378c82 0x15a416985c0828f)) (q (w 0x55e16a895682ab 0x71a0acc8d312b1 0x5b613184190922 0x23f2055c0af0155) (w 0xf8401640af893e 0x5be2cc87dc805b 0x5de24e82d50b85 0x43612382090219)))) (q (q (q (w 0x5e621383590815 0x5e3f68119002d 0x5e00b81190029 0x3a085c4a10215) (w 0xfea08cc4bb096e 0x5ee1f084670c5a 0x3a0bec4171361 0x172a0bfc4ad0962)) (q (w 0x11b41554185867a 0x181413c80c8830f 0x199c22580ff00fe 0xff402d829500d6) (w 0x16e331841707c2 0x16a035c4c1049d 0x27435585b3036e 0x1b4436786d911ee))) (q (q (w 0x16ca02dc48d08ce 0x14bc4b7407f8e62 0x32623383e1061a 0x1b9c37a89a10ad9) (w 0x6362dd800081ff 0x1754059815b0679 0x10b421a81e082b7 0x51e15b8146833b)) (q (w 0x10d449641a98baa 0x6dc0a38852836f 0xd144c141478baa 0x4762ca811d1276) (w 0x10cc21a89b3028d 0x6de4a089c0828f 0x56c21982b31039 0x56c21a8947086a))))) (q (q (q (q (w 0x10cc21a894e82b7 0x27c1a5811c838f 0x4764bb85bb0382 0x7263c084350ee5) (w 0x4720e5ca3f1205 0x1f140ce81c9048a 0x10cc216841312e6 0x4760e3839f02b6)) (q (w 0xbfc19e890f001d 0x51c2ea811d05fa 0x6da08ec59b038e 0x12d419e84b303d2) (w 0xbdc05c85cd134e 0x17542e641478baa 0x6764c285ca82b7 0x17320adc15b0baa))) (q (q (w 0x29cc19e419d833a 0x82c4b941b78b96 0xcf20e3c14702de 0x7262e685cb05f2) (w 0x17540e481c712ed 0x6de2ea81b6838f 0x199c0e7c6611191 0xbbc0b785bb0382)) (q (w 0x17342e5833d12fa 0x71c0db859911f2 0x166c2ea81c902b6 0x6de2ea85ce82b7) (w 0x71e47c88ef1191 0x1b1c2738463001a 0xe7c18083a1022a 0x7bc08e85d50156)))) (q (q (q (w 0x16642cd815b036e 0xf5c076400d82de 0x139c2718881022a 0x1b842db84630fe2) (w 0x214436286c70be6 0x7bc08e85d50742 0x7042cd815b036e 0x82c2dd88f90b32)) (q (w 0x2ae006897302de 0x3b62db81c70dcd 0x168c44d81cb1069 0x3b20e3c9730b2e) (w 0x7042cd81c70d8e 0x82c2dd88f90b32 0x165c4f1897302de 0x45417f84e708c6))) (q (q (w 0x34055857f001e 0x7bc162811d0baa 0xd9a006c15b036e 0x138c07a8487074a) (w 0x184c00783d70202 0x16642cb800d05f6 0x175400481b703de 0xda2006c15b023a)) (q (w 0x4cc0218487074a 0x3c1eb810109c6 0x173c506834903de 0x26ec00485990b2e) (w 0x56c00685d5023a 0xa74142816e801b 0x51c3e24043851e 0x1824105820902de)))))) (q (q (q (q (q (w 0x278c02185b10dce 0x165c4b983a10382 0x172447c85bb0b32 0x15f42c0885103d2) (w 0x360ad800d067a 0x1c72055c06306c5 0x82c104816f05ee 0x138c231894712de)) (q (w 0x15ec1df88510d8a 0x173c0f780ab001e 0x340ad811d0baa 0x16640e083a112e6) (w 0xda076c5bb11f2 0x8240b781470f86 0x70400686090416 0x10c56385bb11f2))) (q (q (w 0x15f40f488510d8a 0xe84076833d0b92 0xde0ad859912e6 0x6a419e80ab001d) (w 0x175401b85810afe 0x36006815b023a 0x2a6201bc59900e9 0xab2002c091000a)) (q (w 0x65a021c48d0922 0x444aa40ab853e 0x25cc060808681db 0x3b4145811908b6) (w 0x8043e282db1042 0x1d40b7882712d6 0x9a043c46312aa 0x99a013c6eb0d56)))) (q (q (q (w 0x2272060c6a711ee 0x1dac3d181630d4a 0x24440b140ed8f5e 0x20f442488310fa2) (w 0x166402f40f58f02 0x406544824c80bf 0x162c2e8848b09b1 0x4ac4e5830f058a)) (q (w 0x1aac2ff8561054e 0x46612986eb0dda 0x1b2a08ec5990fe1 0x16e2099c70313ce) (w 0x20943ba87f11496 0x3ba0a3c89f01ca 0x47c07c415b80be 0x141c1ac840d0ba2))) (q (q (w 0x5144f1814681f3 0xcd4004800d023f 0x165c2b088dd0b32 0x2374077896312e6) (w 0x51e4b1805f0ac2 0x16ac28389e90691 0xecc02f80ef0bae 0x88c4b181470ac2)) (q (w 0x88c32a419792c6 0x258c0a3819704de 0x65e1e3888a828f 0x3bc0cec5d70339) (w 0x3be4b1805f0ac2 0x84c05f800707f5 0x32418686e7042a 0x25ca003c48d1322))))) (q (q (q (q (w 0x242cb8599023e 0x32619a80ef02b6 0x11e44580470ab1 0x643b6807d1269) (w 0x1c3bc407d8f9e 0x9b413985470dfe 0x8b435582c8800f 0x20ec49a86e70dd6)) (q (w 0x106404f812b005a 0x30426b40ef8012 0x119c3b484190256 0x1e5c0048795091a) (w 0xcd402f83730f42 0x6743c640c18eba 0x206208fc5610f42 0x148408f415b8b32))) (q (q (w 0x17c19a89630182 0x4cc2768a9a8183 0x47e41c83e1108e 0x47c0d4c59b0f61) (w 0x15840ce87f70f96 0x944cf411f8012 0xcd415a811f004b 0x3043ae80c912c6)) (q (w 0x15840ce87f0823f 0x92407741b792c6 0x1f4003848d0ef2 0x7044aa81b713b6) (w 0xcd402f85610b32 0x1d741ae81470a06 0x3040128009023e 0x209a003c9630192)))) (q (q (q (w 0x1c02f807d8b32 0x1eb408c8132800f 0x20ac004882908ce 0x1fcc41b87770b36) (w 0x51c003805f066a 0x20dc4b18561033a 0x1c4c003814700be 0x1f2003c147000e)) (q (w 0x1e003805f001a 0xa1417a82f3001d 0x170404b81aa80bf 0x153c3b040978b7e) (w 0x37a060c8f70f12 0x23dc0e240c991ee 0x37c43140ef8b32 0x233c41e411991ee))) (q (q (w 0xa743c4854f1092 0x154411d411f91ee 0xa7410582550e1a 0x2408f41479212) (w 0xf9c09d8a1a823f 0xbbc0c2413b8882 0x1c9c43d41858b9a 0x176442b41ab8e9e)) (q (w 0xa7447b89eb023e 0xa7447b89ea836f 0x28342bd800e838b 0x6dc0e285d9030a) (w 0x15d40c241b7823e 0x153c42f41c58bb2 0x71e47b80ef0f12 0x72e3c4825512cd))))))) (q (q (q (q (q (q (w 0x3243a581470ff9 0x6d42f784cb0006 0x3043c483971176 0x231c14e85b30536) (w 0x47c0db81c70396 0x47e484820b11ee 0x1934105813b09fd 0x23dc14e85b30f12)) (q (w 0x188432580048277 0x2dc29585ed0c1a 0x96c1cb80e90d8a 0x23dc42f87890b66) (w 0x32407780c10c9a 0xa7410f801f1286 0x17ba002c9090416 0x84060846d0276))) (q (q (w 0x6d414e85b3072e 0x3a600288f70f12 0x1b3c06588d305bd 0x192c01f814b0326) (w 0x17b430680030c6a 0x2424105825b011e 0x6d401080c10c9a 0xa742d98397000a)) (q (w 0x128c45f88f70f12 0x1d2c3c080e904b6 0x242447b829d10be 0x464002c0c901de) (w 0x18f419d403f823e 0x32628e87608183 0x1d6c06485990ec9 0x3a612081108193)))) (q (q (q (w 0x1ac0f385a701f1 0x106434840f98aea 0x141c0cb80468223 0x4662468110808f) (w 0x5ec08fc59913b5 0x1e14246859b0ed6 0x1dc43bb877b0ef2 0xa2c07c80470012)) (q (w 0x15d40ce8507068a 0x99c418413b801a 0x119c01686a711ee 0xbec0e1816e828f) (w 0x20c4079880700c2 0x67c245871f058a 0x119c016811f028e 0x15d40ce828b01f2))) (q (q (w 0x20409d8249001a 0x99c3fe402d801a 0x1fcc0b1869311ee 0x3e4006802d0fee) (w 0x4ec2ba828b033a 0x26442a180d2805b 0x23dc331844906e2 0x4ac20c84d70d4e)) (q (w 0x1f043e587c708ce 0x24016834f0032 0x67448c828b01f2 0xb609d800d0aea) (w 0x3a424582c50e3d 0x1eba030c12b0222 0x6b43e480610b36 0xb43fa88391052))))) (q (q (q (q (w 0x57414580f90012 0x246428383450a12 0x4ec0068575033a 0x4642cd87ba805b) (w 0x20d442688410faa 0x34004813b005a 0x3e40ae8507068a 0x11c14589190a12)) (q (w 0x1d40b8402d8aea 0x22043f84047812e 0x824120865280c3 0x210440087d5106a) (w 0x22c096409780c2 0x20943638089010e 0xac03a8a271296 0x9c48940898152))) (q (q (w 0x9e0728145104a 0x21c02482071565 0x2094363816502a6 0x9c03a80891296) (w 0x11401589730516 0x166c2cc88210446 0x126100802d0b2e 0x59447885a90305)) (q (w 0x10b40cd80a90226 0x3c02280490962 0xa2c1ab83590446 0x1bcc47b8060810f) (w 0x11e4108825008e 0x5bc41280ef039d 0x1fc43af87c480c3 0xdc04b86e711de)))) (q (q (q (w 0x1584284815d00c2 0x11e03e8821008e 0x16641008973010e 0x25ca030c597005a) (w 0xb42cb8599008e 0xafc34a40478402 0x10b401380490976 0x3c0238223044a)) (q (w 0x18428388210aee 0x165c01685990516 0x88c2cc897e804f 0x9c2cc803c808f) (w 0x1f1450c8282804f 0x143308775102e 0x1f4013816f104a 0x11c2cb859912e6))) (q (q (w 0x1ec2023c02d0402 0x14743a740498682 0x1fca017c74b005e 0x1daa021c7f70086) (w 0x3240c5406182da 0x3243024087805e 0x25e06488908113 0x12a072c0c90bdd)) (q (w 0x3242fa404b8192 0xbc30840e9805e 0x32430a40f38192 0x32443c40f9805e) (w 0xbc1ef4111805e 0x46601785708227 0xca08fc02f07a1 0xa019c02f0192)))))) (q (q (q (q (q (w 0xbc2f540038192 0x4ee01783e6825b 0x51601780c902bd 0x51e01780c903fd) (w 0x39e064802f01cd 0x30e01780c90185 0x54e01780c90a49 0x17920aec02f0835)) (q (w 0x324009415f805e 0x3240394013805e 0xbc064805080e7 0x324017835480a3) (w 0xbc064812282cb 0xbc06480fe8247 0xbc064800a81ff 0xbe06481aa8017))) (q (q (w 0x392064c2a50251 0x113c226813b08d2 0x1234004883e8253 0x4ee42588330502) (w 0x216a0b6c8bf10c9 0x1b142d741718626 0xe075800282f7 0x14f4075c00702e1)) (q (w 0xbf414441718ac2 0x62e33581108307 0x3d2039c0730221 0x173a07ac7b7146a) (w 0x64e092800f1412 0x1e9c3d180610f59 0x17602e883080c3 0x65e17b868d122d)))) (q (q (q (w 0xdf20cdc5870605 0x15ec0c1418b8316 0x1140dd419b8336 0x6762b085ca808b) (w 0x19c20cfc5670221 0xc520d5c54f03f6 0x6b649e83530976 0x123403e800902b5)) (q (w 0x153c02e41b58922 0x6dc2a78848836f 0x211c0da882e836f 0x1740da86a28377) (w 0x25bc10481a88387 0xf842cc84f312aa 0x6ec0e1882b108a 0xbec00c81930af6))) (q (q (w 0x2cc2e785cb0172 0xdc24586f102b6 0x24844b94037836e 0x25a40d281708167) (w 0x22b40594171952e 0x5c42dd86f10916 0x1b8433482cb0b46 0x1d1c28485990e8a)) (q (w 0x5bc2d6899b0ac2 0x2ce01b81b70086 0x77c12081450dcd 0x64108859b0f62) (w 0x66c42283e1092e 0x24fc0ad82c50afa 0x1f400485cf0b96 0x122c38d882b0166))))) (q (q (q (q (w 0x10c01b816f036e 0x152059c1bb0386 0x2ce05981bb008e 0x13b4214844701ed) (w 0x46409b4145852e 0x60c0a280188233 0x10c24585cf121e 0x1c01b816f036e)) (q (w 0x240ad80b30a56 0x2a1c0da8762826f 0x6dc4cd8042828b 0x14ac003803702de) (w 0x20b201bc07d0166 0x342059c845036a 0x4dc059859b0a22 0xde2d680370012))) (q (q (w 0xdc2d680090bc1 0x1e4c01282d8806f 0x13b4221402584d6 0xdc003815b087a) (w 0x1ae410483250376 0x151c15381330dd2 0x10c2d680d10092 0x6401681bb000e)) (q (w 0x122c01b86f1004a 0x144405940078b36 0x229200cc831000e 0xdc0ad8019091a) (w 0x5a003c0070166 0x174424401981e2 0x940038144804b 0xde3238110800f)))) (q (q (q (w 0x16ec37880110289 0x6340b74011804a 0x1d42cd896b008e 0x122c06a807d0de2) (w 0x44021c599000e 0x110a008c00900fa 0x13b40ce80f7087a 0x56c02181bb0d8a)) (q (w 0x2af40b7820b053a 0x122c00886f10bae 0x1e2cd8049000e 0xa1a008c20112d5) (w 0x4402a40398072 0x32c31881108023 0x173c11b833e8087 0x12621a832c808f))) (q (q (w 0x14202ec0770451 0x8240ec405185a2 0x1694269830a80ef 0x1bd437c85f90bfe) (w 0x2cc26681748167 0x48a059c24b05a2 0xde41bb860909f2 0x112c22480c5018e)) (q (w 0x1b9c37086690c32 0x32e2cc87c4818b 0x48418d40d19462 0x3de119823881ab) (w 0x48e0ad8311107d 0x74407e807900d9 0x6c4184817301c6 0x86c13e89f90616))))))))) (q (q (q (q (q (q (q (q (w 0x195c32685ff0e1a 0x95437a86f30df2 0x10a036c2910416 0x75c084807901c2) (w 0x193410d827d13f2 0x82c33b86750cae 0x6414240438522 0x38619e85e280f3)) (q (w 0x61416b8a0d027d 0x6c09740e38bb2 0x4be17382e881fb 0xa32099c20903b5) (w 0x17e02f80198032 0x44a00ac0f10029 0x1ec02e40f1841e 0x1ee03e886680bb))) (q (q (w 0x882089c16f0fd1 0x25aa00fc01f0042 0x644c940218446 0x3ec16140198286) (w 0x462cc801081f7 0x6e00d82cf00fd 0xc5c048861d0149 0x90408d80c900ba)) (q (w 0x1d2203fc7f10f56 0x16644b580270b32 0xf601e8748804f 0x201411181bd0be5) (w 0x207c03a84ed0a3e 0x20844f386e1004e 0xf43f88027103e 0x32c2cd87ab0412)))) (q (q (q (w 0x25ac2cc875d0022 0xdc0c840118b32 0x1bd407f88cc804f 0x9740d58820806f) (w 0x3403e82cb0eea 0x440b787f1052e 0xf62cc875d0f22 0x94c08280b50025)) (q (w 0x4c10080ca8027 0xa5c16582530616 0x1f407786750cc2 0x1d74008816f001a) (w 0x1c543f889630eea 0x4e4b9803d0b32 0x3142da403d8102 0x84414b854708ce))) (q (q (w 0x5bc51980a680eb 0x1ca040c0130022 0xb041668069079e 0x1aac2ff809b09b6) (w 0x1bd437b86f911de 0x1a6124812b02ea 0x1ce09484650899 0x48a040caaf0101)) (q (w 0x166c00040918012 0x296008816f0026 0x1cfa039c0c300e5 0x22e43a940a78596) (w 0x25ac00882010b2e 0x29cc03540b58b32 0x25dc15740c38b96 0x32c03e802b0366))))) (q (q (q (q (w 0x25ac05a859b0022 0x6c03f40c58b32 0x1eac3f882410436 0x23bc2ff85991466) (w 0x233c37386ed0cae 0x165c3a986c708ce 0x2d44bb80cb007a 0x2409183f70b36)) (q (w 0x6e008816f018a 0x20843d580cf0f21 0xb1c2cd803d08ce 0x2d4065801102de) (w 0x242cb808080ff 0x24da040c599016a 0x1aac00e80438086 0x4ac034810107ba))) (q (q (w 0x3343ba82910cf2 0x1eac3f88715100a 0x6cc410802b1562 0x4c0b7808100fa) (w 0x2d44bb80cb007a 0x166400d859b0022 0x48c03f87f08037 0x16643ae80a50012)) (q (w 0x6c030803c803b 0x3b2015c0b50b36 0x168c015807b0012 0x5bc1638977007a) (w 0x1eb405a80cb0022 0x2a52015c59b0036 0xac05a80cb0b36 0xf8c277863a8057)))) (q (q (q (w 0x1be42ff80c902ba 0xf405385f70de6 0x25dc10d805d003e 0x195c16388ef0b36) (w 0x904008816f0522 0x17601580b50196 0x166c0088013022d 0x18600d805d016a)) (q (w 0x1ddc18b83dd0085 0x174030848f0926 0x5bc14882c70036 0x32c01e82410022) (w 0x1dda021c02b016a 0x19dc37a8425122a 0xb1c00d803d0086 0x32c015801102de))) (q (q (w 0x6c3bb4043816a 0x19dc288810280bb 0x6c05a801301ea 0x440b780090b36) (w 0x1862d1804300f6 0x1cc0a983470771 0x5940c7811f08ca 0xb40e686ff010e)) (q (w 0xf841a1856100c2 0x9ec02e8193036a 0x7d446787530ba6 0x3240fb830903f2) (w 0x1b9c13e83eb024e 0x25dc33686770d3a 0x90414882c7003a 0x3d409180cb0056)))))) (q (q (q (q (q (w 0x168c021807b0012 0x440b780b50026 0x17601e859b0036 0x3d43bf80750eb9) (w 0x7c2cd801b0026 0xf40da82910cae 0x2409183e10506 0xac120805d11de)) (q (w 0x5bc05a80cb058e 0x1ec00e802d0022 0x1df2009c5a30086 0xa0c1f080130a62) (w 0x2409182c712ee 0x166c2d1804300f6 0x440b7805d11de 0x4e05a80cb0056))) (q (q (w 0x4c00d8599102d 0x6e01f86928027 0x1402009c0130239 0x163c0af80230272) (w 0x239c4d1854f064e 0x1dd44c788210802 0x394044867f13b6 0x19340a481070fca)) (q (w 0x1ac447780bf11ee 0x206c2fb86f50de6 0x5bc16d8211000e 0x1c5440b807d0022) (w 0x165c3a98a910b32 0x166401080130196 0x7e0248012803b 0x5a437989230df5)))) (q (q (q (w 0x5bc3d58001007e 0x8440b807d0022 0x165c3a9801f1036 0x744b5859b0026) (w 0x6c47340018b32 0x1c40b87750f56 0x1d744ed801102de 0x16ec0e0859b001a)) (q (w 0x8fc06d83a0800f 0x10bc11185ab1376 0x175c008859b000e 0x1e00085990026) (w 0x30c11a81ed00d5 0x9a417680470b9e 0x342eb80070196 0x166440280130002))) (q (q (w 0x1af2000c59912f6 0x38438f400781d2 0x1742006c0010d3e 0x4600085cd01c2) (w 0x275c14280150519 0x69c02680168027 0x5612f807904be 0xfd404a83650301)) (q (w 0x21aa00bc06301aa 0x5a41e6401b8002 0x400d82f7047a 0x7e3ab8054803b) (w 0x19402f8acf0035 0x86004801d05ee 0x6440482650799 0xbdc00e8021002a))))) (q (q (q (q (w 0x24c2015c0010012 0x217c0088a4d0ac2 0x1d5c1e6402d8002 0x6442d88b7005a) (w 0x8400a80130312 0xac00482f7003a 0x413a402d8002 0x22a42098016807b)) (q (w 0xa3c0ca80fb0bc6 0x273409081970172 0xbdc055823f0c72 0x21200bc0011012) (w 0x160c05883cb01ba 0x4401e80171502 0x5040cc89e300ce 0x5400980191012))) (q (q (w 0x2417b801d0042 0x4016802b0b42 0x8400a8019003e 0x277400482f7003a) (w 0xf844b740098002 0x4e00088548023 0x1ee200ac0010f05 0x441140178002)) (q (w 0x7600088328033 0x217a00fc00110c9 0x43e940218002 0xb600082708057) (w 0x1ffa01ec00110b5 0x442540438002 0x12600085de808f 0x26ba026c001112d)))) (q (q (q (w 0x4436405d8002 0x1860008a4c80bf 0x2982032c0011479 0x404140698002) (w 0xd6000803480d7 0xba039c001116d 0x40b6402f8002 0x6000813a80eb)) (q (w 0x1636180050de5 0x89a00cc9970031 0x6b414c40798862 0x1fe123813280fb) (w 0x48a040c3830245 0xe1c09140838712 0x21e23a8122810b 0x48a04ac4a50245))) (q (q (w 0x12ac09140a5894e 0x2c606b8122814f 0x48a05ac0d90245 0x116409140b988b6) (w 0x31622f81228187 0x5e2064c43b0715 0x8c407b40cb895a 0x33e3708788819b)) (q (w 0x32c4518135001d 0xa2c00640d5895e 0x35e12b8014801b 0xaa06cc3710185) (w 0x36e10481130012 0x9a05ac0b50189 0x91400a402783aa 0x7c0008406818b))))))) (q (q (q (q (q (q (w 0xaa06ec03d0042 0x29406140e182d6 0xca420140e9810a 0x8c28040ed8d06) (w 0x25641c7818a8047 0x13bc1b888d30d32 0x1b842b085690ace 0x16bc495896f05ba)) (q (w 0xf84295801f0042 0x28401740ef8932 0x31400b402f8146 0x72050c0e102d6) (w 0xb8c01940118022 0x4b4304403385c2 0x44400580c7088a 0x15a40cf400b8212))) (q (q (w 0x3c15880388147 0x2140418081025e 0xe630b87590a76 0x2692040c2db0261) (w 0xe400940c5807e 0x158401080eb0aca 0x30e04280c28027 0xaa063c337029d)) (q (w 0x148410480bb05ca 0x1cd437a81130c12 0x8403d80eb10ee 0x160415d40e18a56) (w 0x23ca07ac93d13a6 0x20aa066c95f019a 0x235435485bf091e 0x218c16587e681ef)))) (q (q (q (w 0x1e0419785e681ff 0x52080c51d0f6e 0x20c063410384a6 0x1f9c01d88588107) (w 0x31e46280348077 0x4162ba89190175 0x3da078c20d01e1 0x1c2b940f78d66)) (q (w 0x3c05880b8800f 0x4262bc8577020f 0x15dc08480a7001d 0x45e2ce80188213) (w 0x10a08dc91900a9 0x237400d41038206 0x6c1a98320823b 0x29c05c411f8856))) (q (q (w 0x74c03740a78162 0xd4439805480df 0x2e62ba811a8163 0x2394027848b01b1) (w 0x2540a68034809f 0x214c104870e81b3 0x212208dc7d10f6e 0x41a090c7810846)) (q (w 0x1fc00340c38186 0x22340ac86970a06 0x1b44367811b11a6 0x20c407b85a507c2) (w 0x1edc05087d10d66 0x2340a8821c80ff 0xd2046c12d012e 0x2540a640f780fa))))) (q (q (q (q (w 0x45c10580da812b 0x284066847281b7 0x36c2f940cd847e 0x16c2d240db80e6) (w 0x41e08b886080b7 0x1a5c08581dd000d 0x234c1f084990d52 0x140c418832f013a)) (q (w 0x1b3c3688831035e 0xb940688209023e 0x1b4401f87e7006a 0x203c20f888e81a3) (w 0x25c086807d0222 0x1f943e8807f03ba 0xb94233848f0ea2 0x34439187e71092))) (q (q (w 0x234c01f80550032 0x1b6435586cf111a 0x1b4447b80b7030e 0x266203fc107135a) (w 0x2b41da8831065e 0x126c11e800f0b7e 0x25c0888169075a 0xb1416989bf0c2e)) (q (w 0x5dc4f585430aa6 0x1ff4153887f01ce 0x2dc0c387230fce 0xfc469809d00fe) (w 0x1b4436785f911ee 0x1fe0838055135a 0x104c01a81fd0201 0x1fe431807f0b4a)))) (q (q (q (w 0xe601c86170211 0x13f410b815f0ccd 0xe436240ad8296 0x52c01340d18a86) (w 0x22c428085370ad6 0x29742af402789da 0xb1401388590072 0xe441ca8781113a)) (q (w 0x8240868003071e 0x3443e885af0b62 0x223405b87e705ca 0x23dc35a803f11a6) (w 0x40436886cf0d5e 0x6404384cb1062 0x36408b8723020e 0x3cc1da86de8007))) (q (q (w 0xb943e881590066 0x1f9c2e181dd0112 0x1aac4ad80b70fca 0x23dc01f88d3013a) (w 0x1b4436786d90bf2 0x1acc41885a502fa 0x21243918307004a 0x4842d2402581ee)) (q (w 0xc0128106804f 0x15403f89ad0032 0x278c19788a88007 0x26b400187fd054e) (w 0x1a012c11710c2 0xedc33a815700de 0x3fc01f806d126e 0x1e08b88610fce)))))) (q (q (q (q (q (w 0x14ac00380a70125 0x140c04a8831004a 0xc3fe8055135a 0xd400c807f010e) (w 0x2cc48c87d0800f 0x1acc0be80570ac2 0x1ff4153807d1062 0xd408b884910c2)) (q (w 0xc00c89ad000e 0xe28e886300aa 0x103405481a313ad 0xc8c145817f001e) (w 0xd3403c80c8800f 0x34283833d022a 0x15d41458093136a 0x150c36280d3038a))) (q (q (w 0x24f2012c1170122 0xec0674033895e 0x15bc43f40398fce 0x38c3e887fd0412) (w 0x216427680390012 0x32434c4009822e 0x18c08a834d00f2 0x24c0068507067a)) (q (w 0x240e285750516 0x94019883107c2 0x1740488019006a 0x45c02a81070006) (w 0x20c4359805a8013 0x154c27d8575023a 0x212439180910d8a 0x17e40134025806a)))) (q (q (q (w 0x212401289910dce 0xc04881070012 0x24c17d800c8007 0x14740014009822e) (w 0x3c433340038036 0x11ac0728379087e 0x61c0bd82430a66 0x3636288f70d6a)) (q (w 0x12200fc117003d 0x45c02c4025822e 0xe608b8074804f 0x3ea01dc1170155) (w 0x45c0774049822e 0x16608b80dc80af 0x51c07982e10b81 0xb9c0d0861e80b7))) (q (q (w 0x17a031c1670af2 0x1b6001801901ee 0x2b1401582c50e99 0x1be00f829d000a) (w 0x20c29c80530169 0x4e2b0855d0026 0x842a7846700ad 0xb140094053803e)) (q (w 0x4e2e185bf1476 0xc1404288b50169 0x118c0618623024a 0x23dc2d885af051e) (w 0x14c04180130de6 0x403d804700c6 0x7c010854f003a 0x4e02f82e50056))))) (q (q (q (q (w 0x22434080ad0045 0x23dc01c80b70096 0x11c437983e30d62 0x21dc070803708de) (w 0x4c01e807300b2 0x44c172802b0412 0xd42a7851f00de 0x74010805f00aa)) (q (w 0x237c00c806d0002 0x1ec0238017003e 0x158448c40138006 0x40ba85bf0056) (w 0x1ec00c803500fa 0x234c29080bb00be 0x7c01088810dc2 0xc0098043002e))) (q (q (w 0xac0b180148003 0x740488047020a 0x3d400e83e101b6 0x15401a85210036) (w 0x99c37386e1017e 0x5c00f80190042 0x40488003008e 0x32c21380068027)) (q (w 0x4bc48d40078032 0x29c0748305001e 0x2564051400f810e 0x43c00540238d52) (w 0x1bcc0eb85670c5e 0x1416d86e70cc2 0x37c01f8081018a 0x3e2002c2090a9e)))) (q (q (q (w 0x5a005c02f01da 0x6a01bc25901ae 0xe02e8003019a 0x17a018c1390061) (w 0x4f408c40398006 0x1dc11583e51166 0x23bc30486b5045e 0xfe10486f50de6)) (q (w 0x23c07e83f90179 0x18ac32b88ef0c12 0x180c31b86b70082 0x16fc4ac805b009e) (w 0x1cc04f803f015e 0x3c00e803d01d6 0x140c1838095010e 0x44c104851f0a42))) (q (q (w 0xac2658015000a 0xe400b8035138e 0x1ac00c800100f6 0xc46f801f0042) (w 0x6240dc86ec801f 0x157405b82a902a2 0x170c01182c5012e 0x2a011c4990a9e)) (q (w 0x1824267809b09de 0x8c37a88ef017e 0x15842b485670b12 0x147c28188df003e) (w 0x2e24c83e10412 0x1dc115808d0181 0x1bd432b88ef0c12 0x11b4235800b0d52)))))))) (q (q (q (q (q (w 0x7402b809f07c2 0x8242a78521000e 0x132c00a80050226 0xe400b89c70056) (w 0x84035800100f6 0x3c00188df003e 0x74245814c800b 0x3437986a90b7e)) (q (w 0x1401e80eb00e6 0x237c00f8035001e 0x4001807b002e 0x38c00940018072) (w 0x2ea000c0010036 0x40508037138e 0x1922000c0030072 0x2c400d40058b12))) (q (q (w 0x6c0638018800f 0x39c477872b0132 0x7c003802b00ca 0xc021801711be) (w 0x266a005c5bb0002 0x17fc2a782cb000a 0x5c00f88810dda 0x400180430042)) (q (w 0xfd40b08180800b 0x6fc02480670052 0xec3468287051a 0x3600d80010032) (w 0x1a1405283d700e1 0x34162806905ea 0x9400d8503009a 0x64218801d0b76)))) (q (q (q (w 0x7c44086e111a6 0xc0218021002e 0xc444a400d8002 0x44c006802b00a2) (w 0x55407c863f000a 0x195c4698157015e 0x220402a86e70dc2 0x140c00980350a42)) (q (w 0x5c46f801f0036 0x7401080010086 0x36a002c0030016 0x1c00e83e10172) (w 0x6c002807b0122 0x5c00f88810dc2 0x400180430042 0x138426f83f4800f))) (q (q (w 0x4422086088017 0x10a401a84fd01ea 0x1403d80910036 0x2ec2a780190412) (w 0x1b9c32b88950a42 0x10c00b80211102 0x7c003802b0002 0xb4022400d8006)) (q (w 0x32c06a840b0a0a 0x6c0198427095e 0x64003800500f6 0x8429080bb0026) (w 0xc00681130002 0xeb40fa802e801f 0xb1419883090e56 0x13bc0e4800b0ba2))))) (q (q (w 0x18242ba8009004e 0x3c00e83e101b6 0x22540a5800d0226 0x22c32b88ef0bfe) (w 0x2ec37386e10dda 0x153c29088810c8a 0x18402180190026 0x244010801f0002)) (q (w 0x82400d800500f6 0xc00b80070056 0x400180170206 0x190b3e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h50 h52 h58 h59 h61 h64 h76 h114 h120 h122 h123 h125
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2435963 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4100,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1191,(R Z2195 u59 59),Z3341⟩,⟨(R u1 Z386 1),(R Z1453 u61 61),Z2363,Z3641⟩,⟨(R u7 Z694 7),Z1581,(R (R u50 Z2566 50) u58 58),Z3905⟩,⟨(R Z1000 u116 116),Z1883,Z2850,(R (R Z4028 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z4119 u42 42) u120 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1295 u58 58),Z2241,Z3417⟩,⟨Z490,Z1491,Z2401,Z3756⟩,⟨(R u71 Z730 71),Z1639,(R u52 (R u50 Z2660 50) 52),Z3930⟩,⟨Z1045,(R u70 Z1944 70),(R u122 (R Z2998 u114 114) 122),Z4047⟩⟩,⟨⟨⟨Z164,Z4138,Z164,Z164⟩,Z1376,Z2283,Z3505⟩,⟨Z580,Z1532,Z2425,Z3830⟩,⟨(R u65 Z824 65),(R Z1744 u114 114),(R (R Z2752 u113 113) u125 125),(R Z3957 u42 42)⟩,⟨(R u70 Z1093 70),(R u71 Z1997 71),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4064⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4163 u120 120),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1395,(R (R Z2328 u105 105) u125 125),Z3574⟩,⟨(R u6 Z638 6),Z1552,Z2467,Z3873⟩,⟨Z916,Z1832,Z2806,(R Z4007 u120 120)⟩,⟨(R u71 Z1142 71),(R u57 Z2076 57),(R Z3314 u120 120),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4105,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1220 57),Z2214,Z3375⟩,⟨(R (R Z417 u89 89) u105 105),(R Z1478 u125 125),Z2381,Z3668⟩,⟨(R u7 Z701 7),(R Z1609 u64 64),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3910⟩,⟨Z1004,Z1895,(R u52 Z2866 52),Z4032⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4123,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1345 u59 59),Z2251,Z3433⟩,⟨Z513,Z1499,Z2411,Z3760⟩,⟨Z755,(R u1 Z1656 1),(R u52 Z2664 52),Z3934⟩,⟨(R Z1056 u69 69),(R u70 Z1951 70),(R u122 Z3091 122),Z4051⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z4143 u120 120),(R u6 Z258 6),(R u6 Z258 6)⟩,Z1381,(R Z2297 u61 61),Z3522⟩,⟨(R Z601 u5 5),Z1537,Z2433,Z3840⟩,⟨Z847,Z1769,(R u50 Z2758 50),Z3970⟩,⟨(R u70 Z1100 70),(R u71 Z2003 71),Z3257,Z4068⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4167,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1408,Z2333,Z3589⟩,⟨(R u6 Z651 6),Z1563,Z2486,Z3877⟩,⟨Z933,Z1847,Z2815,(R Z4015 u76 76)⟩,⟨(R u71 Z1152 71),(R u57 Z2083 57),Z3319,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4110,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1229 57),(R (R Z2222 u105 105) u123 123),Z3382⟩,⟨(R Z443 u42 42),Z1482,Z2388,Z3716⟩,⟨(R u71 Z714 71),Z1619,(R u52 (R u50 Z2648 50) 52),Z3915⟩,⟨(R Z1025 u5 5),(R u6 Z1914 6),(R u57 Z2927 57),(R Z4037 u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4128 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1354,Z2260,Z3443⟩,⟨(R Z522 u76 76),Z1510,Z2415,Z3778⟩,⟨Z775,(R (R Z1687 u105 105) u113 113),Z2713,(R Z3943 u76 76)⟩,⟨(R u6 Z1069 6),(R u7 Z1968 7),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4055⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4153,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1386,Z2304,Z3547⟩,⟨Z616,Z1541,Z2439,Z3859⟩,⟨(R u50 Z863 50),Z1778,Z2768,Z3974⟩,⟨(R u7 Z1113 7),Z2025,(R (R Z3263 u123 123) u125 125),(R Z4073 u120 120)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1424 u76 76),Z2345,Z3613⟩,⟨(R u70 Z667 70),Z1570,(R u57 (R u50 Z2497 50) 57),Z3881⟩,⟨Z945,Z1852,Z2824,(R Z4019 u76 76)⟩,⟨Z1158,(R u122 Z2159 122),Z3325,(R Z4091 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4114 u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1291 u58 58),Z2230,Z3388⟩,⟨Z474,Z1486,Z2394,Z3733⟩,⟨(R u71 Z723 71),Z1634,(R u52 Z2653 52),Z3919⟩,⟨Z1035,(R u70 Z1935 70),(R u122 (R u121 Z2975 121) 122),Z4043⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4132,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1372 u89 89) u123 123),(R Z2274 u76 76),Z3470⟩,⟨Z550,Z1518,Z2420,Z3806⟩,⟨(R u1 Z795 1),Z1724,Z2736,Z3950⟩,⟨Z1079,Z1979,(R (R Z3184 u58 58) u64 64),Z4060⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4158 u120 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1390,(R (R Z2323 u105 105) u125 125),Z3568⟩,⟨Z625,Z1546,(R Z2459 u64 64),Z3863⟩,⟨(R Z896 u114 114),Z1789,Z2788,Z3986⟩,⟨(R u7 Z1127 7),Z2048,Z3300,Z4077⟩⟩,⟨⟨(R u1 Z373 1),Z1434,Z2359,Z3618⟩,⟨(R u70 Z677 70),Z1575,(R u57 Z2506 57),Z3886⟩,⟨Z979,Z1869,Z2845,(R Z4023 u76 76)⟩,⟨Z1178,Z2171,Z3333,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4101,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1194,(R Z2196 u59 59),Z3351⟩,⟨(R u65 Z396 65),Z1462,Z2365,Z3645⟩,⟨(R u7 Z695 7),Z1584,Z2594,Z3907⟩,⟨(R Z1001 u116 116),Z1886,(R Z2855 u120 120),(R Z4029 u76 76)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4120 u42 42),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1316 u89 89),Z2242,Z3424⟩,⟨Z493,Z1492,Z2404,Z3757⟩,⟨(R u71 Z732 71),Z1640,(R u52 (R u50 Z2661 50) 52),(R Z3931 u120 120)⟩,⟨Z1048,(R u70 Z1946 70),Z3052,Z4048⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4139,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1377,Z2287,Z3512⟩,⟨Z590,Z1533,Z2427,Z3833⟩,⟨(R u65 Z830 65),(R Z1745 u114 114),Z2753,(R Z3958 u42 42)⟩,⟨(R u70 Z1095 70),(R u71 Z1999 71),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4065⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4164 u120 120),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1402,Z2329,Z3575⟩,⟨(R u6 Z644 6),Z1553,Z2482,Z3874⟩,⟨Z921,Z1834,Z2808,(R Z4008 u120 120)⟩,⟨(R u71 Z1146 71),(R u57 Z2078 57),(R Z3316 u120 120),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4107,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1223 57),(R (R Z2217 u105 105) u123 123),Z3376⟩,⟨Z421,(R (R Z1479 u89 89) u125 125),Z2382,Z3683⟩,⟨(R u7 Z703 7),(R Z1610 u64 64),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3911⟩,⟨Z1013,(R Z1900 u69 69),Z2869,Z4033⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4124,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1346 u59 59),Z2254,Z3434⟩,⟨Z516,Z1500,Z2412,Z3762⟩,⟨Z758,(R u65 Z1670 65),Z2700,Z3935⟩,⟨Z1057,Z1952,(R (R Z3103 u116 116) u123 123),(R Z4052 u42 42)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4144,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1382,(R Z2299 u61 61),Z3524⟩,⟨(R Z602 u5 5),Z1538,Z2435,Z3841⟩,⟨(R u50 Z854 50),Z1773,Z2761,(R Z3971 u120 120)⟩,⟨(R u70 Z1102 70),(R u71 Z2004 71),(R (R Z3258 u123 123) u125 125),Z4069⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1410,Z2337,Z3591⟩,⟨(R u6 Z653 6),Z1564,(R u57 (R u50 Z2490 50) 57),Z3878⟩,⟨Z937,(R Z1848 u116 116),Z2820,(R Z4016 u76 76)⟩,⟨(R u71 Z1153 71),(R Z2086 u42 42),Z3320,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4111,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1231 57),Z2223,Z3384⟩,⟨Z454,Z1483,Z2390,Z3718⟩,⟨(R u71 Z717 71),Z1624,(R u52 (R u50 Z2649 50) 52),Z3916⟩,⟨(R Z1027 u5 5),(R u6 Z1920 6),(R u57 Z2928 57),Z4038⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4129,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1365,Z2261,Z3445⟩,⟨(R Z525 u76 76),Z1511,Z2416,Z3801⟩,⟨Z781,Z1693,(R Z2721 u61 61),Z3945⟩,⟨(R u6 Z1073 6),(R u7 Z1971 7),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4057⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4154 u120 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1387,Z2306,Z3563⟩,⟨Z618,Z1543,Z2448,Z3860⟩,⟨Z872,Z1780,(R u50 Z2770 50),Z3976⟩,⟨(R u7 Z1120 7),Z2028,Z3291,Z4074⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1425 u76 76),(R Z2351 u42 42),Z3614⟩,⟨(R u70 Z668 70),Z1571,(R u57 Z2499 57),Z3882⟩,⟨(R u52 Z964 52),Z1858,Z2829,(R Z4020 u76 76)⟩,⟨Z1163,(R u122 Z2160 122),Z3327,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4115 u42 42),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1292 u58 58),Z2231,Z3390⟩,⟨Z480,Z1487,Z2396,Z3735⟩,⟨(R u71 Z726 71),Z1635,(R u52 Z2656 52),Z3923⟩,⟨Z1039,(R u70 Z1938 70),(R u122 (R u121 Z2976 121) 122),(R Z4044 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4135,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1373 u123 123),Z2276,Z3472⟩,⟨Z551,Z1519,Z2421,Z3823⟩,⟨(R u1 Z798 1),Z1730,(R (R Z2747 u113 113) u125 125),Z3953⟩,⟨(R u70 Z1086 70),(R u71 Z1988 71),Z3211,Z4061⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4159,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1391,(R (R Z2325 u105 105) u125 125),Z3569⟩,⟨(R Z627 u69 69),Z1547,(R Z2460 u64 64),Z3864⟩,⟨(R Z897 u114 114),Z1794,(R (R Z2800 u114 114) u120 120),(R Z3993 u42 42)⟩,⟨(R u7 Z1129 7),(R Z2060 u120 120),Z3303,Z4078⟩⟩,⟨⟨(R u1 Z376 1),Z1442,Z2360,Z3619⟩,⟨(R u70 Z679 70),Z1576,(R u52 (R u50 Z2542 50) 52),Z3895⟩,⟨Z982,(R Z1874 u5 5),Z2846,(R Z4024 u76 76)⟩,⟨Z1181,(R Z2191 u59 59),Z3335,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4102 u42 42),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1200,Z2201,Z3372⟩,⟨(R u65 Z399 65),(R (R Z1476 u89 89) u125 125),Z2366,Z3651⟩,⟨(R u7 Z697 7),Z1586,Z2639,Z3908⟩,⟨(R Z1002 u116 116),Z1889,(R Z2856 u120 120),(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4121 u42 42),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1322,Z2243,Z3425⟩,⟨Z496,Z1493,Z2409,Z3758⟩,⟨Z739,(R u1 Z1653 1),(R u52 (R u50 Z2662 50) 52),(R Z3932 u120 120)⟩,⟨(R Z1051 u69 69),(R u70 Z1949 70),(R (R (R Z3075 u58 58) u59 59) u64 64),Z4049⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4141,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1378,Z2289,Z3517⟩,⟨Z596,Z1534,Z2430,Z3835⟩,⟨(R (R Z840 u89 89) u113 113),Z1746,(R u50 Z2754 50),Z3963⟩,⟨(R u70 Z1097 70),(R u71 Z2000 71),(R (R Z3237 u59 59) u61 61),(R Z4066 u42 42)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4165,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1403,Z2331,Z3578⟩,⟨(R u6 Z647 6),Z1561,Z2483,Z3875⟩,⟨Z928,Z1838,Z2811,Z4009⟩,⟨(R u71 Z1148 71),(R u57 Z2080 57),Z3317,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4108,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1225 57),(R (R Z2219 u105 105) u123 123),Z3378⟩,⟨Z424,(R (R Z1480 u89 89) u125 125),Z2383,Z3690⟩,⟨(R u7 Z704 7),(R Z1612 u64 64),(R (R Z2645 u116 116) u123 123),Z3913⟩,⟨Z1019,(R Z1901 u69 69),(R Z2883 u64 64),Z4035⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4126,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1347 u59 59),Z2255,Z3437⟩,⟨Z519,Z1508,Z2413,Z3763⟩,⟨Z760,(R u65 Z1673 65),Z2704,Z3936⟩,⟨(R u6 Z1063 6),Z1958,Z3158,Z4053⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4145,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1384,(R Z2300 u61 61),Z3534⟩,⟨Z610,Z1539,Z2436,Z3854⟩,⟨Z856,Z1775,Z2762,(R Z3972 u120 120)⟩,⟨(R u70 Z1103 70),Z2016,(R (R Z3259 u123 123) u125 125),Z4071⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1412,Z2339,Z3593⟩,⟨(R u70 Z661 70),Z1567,(R u57 (R u50 Z2493 50) 57),Z3879⟩,⟨Z939,(R Z1849 u116 116),Z2821,(R Z4017 u76 76)⟩,⟨(R u71 Z1155 71),(R u122 Z2155 122),Z3321,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1232 57),Z2228,Z3385⟩,⟨(R Z468 u76 76),Z1484,Z2392,Z3719⟩,⟨(R u71 Z720 71),Z1626,(R u52 (R u50 Z2650 50) 52),(R Z3917 u42 42)⟩,⟨Z1032,(R u6 Z1923 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4039⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4130,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1370 u89 89) u123 123),Z2266,Z3446⟩,⟨Z528,Z1516,Z2418,Z3803⟩,⟨(R Z786 u76 76),(R Z1715 u42 42),(R Z2722 u61 61),Z3948⟩,⟨(R u6 Z1076 6),(R u7 Z1977 7),(R (R Z3182 u61 61) u64 64),Z4058⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4155,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1388,Z2311,Z3564⟩,⟨Z619,Z1544,(R Z2456 u64 64),Z3861⟩,⟨Z882,Z1784,(R u50 Z2771 50),Z3981⟩,⟨(R u7 Z1124 7),Z2034,Z3296,Z4075⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1427 u76 76),Z2356,Z3615⟩,⟨(R u70 Z674 70),Z1572,(R u57 Z2502 57),Z3883⟩,⟨Z972,Z1860,Z2843,(R (R Z4021 u42 42) u76 76)⟩,⟨Z1172,(R Z2165 u105 105),Z3328,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4117 u42 42),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1293 u58 58),Z2233,Z3413⟩,⟨Z481,Z1488,Z2398,Z3737⟩,⟨(R u71 Z727 71),Z1636,(R u52 (R u50 Z2658 50) 52),Z3927⟩,⟨Z1041,(R u70 Z1940 70),(R u122 (R u121 Z2978 121) 122),Z4045⟩⟩,⟨⟨⟨Z141,(R Z4136 u120 120),Z141,Z141⟩,(R (R Z1374 u89 89) u123 123),Z2278,Z3500⟩,⟨Z552,Z1529,Z2422,Z3825⟩,⟨(R u1 Z804 1),(R Z1742 u114 114),(R (R Z2748 u113 113) u125 125),Z3954⟩,⟨(R u70 Z1089 70),(R u71 Z1993 71),Z3231,Z4062⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4160,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1392,(R Z2326 u125 125),Z3570⟩,⟨(R Z628 u69 69),Z1549,(R Z2461 u64 64),Z3866⟩,⟨Z898,Z1799,(R (R Z2801 u114 114) u120 120),(R Z3994 u42 42)⟩,⟨(R u7 Z1130 7),(R Z2061 u120 120),Z3309,(R Z4079 u42 42)⟩⟩,⟨⟨(R u1 Z379 1),(R Z1450 u61 61),Z2361,Z3620⟩,⟨(R u7 Z688 7),Z1578,(R u52 (R u50 Z2545 50) 52),Z3899⟩,⟨Z983,(R Z1875 u5 5),Z2847,(R Z4026 u76 76)⟩,⟨Z1184,(R Z2193 u59 59),Z3337,(R Z4098 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4103,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1213 u120 120),Z2205,Z3373⟩,⟨(R u65 Z405 65),(R (R Z1477 u89 89) u125 125),Z2380,Z3663⟩,⟨(R u7 Z700 7),Z1587,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3909⟩,⟨(R Z1003 u116 116),Z1892,(R Z2857 u120 120),(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4122 u42 42),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1344 u59 59),Z2250,Z3427⟩,⟨Z500,Z1494,Z2410,Z3759⟩,⟨Z749,(R u1 Z1655 1),(R u52 (R u50 Z2663 50) 52),Z3933⟩,⟨(R Z1053 u69 69),(R u70 Z1950 70),(R u122 Z3090 122),Z4050⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4142,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1379,Z2291,Z3519⟩,⟨Z599,Z1535,Z2432,Z3837⟩,⟨Z845,Z1757,Z2755,Z3968⟩,⟨(R u70 Z1099 70),(R u71 Z2002 71),Z3246,Z4067⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4166,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1406,Z2332,Z3579⟩,⟨(R u6 Z648 6),Z1562,Z2484,Z3876⟩,⟨Z931,(R Z1846 u116 116),Z2814,Z4010⟩,⟨(R u71 Z1150 71),(R u57 Z2081 57),Z3318,(R Z4086 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4109 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1226 57),(R (R Z2220 u105 105) u123 123),Z3380⟩,⟨Z433,Z1481,Z2385,Z3701⟩,⟨(R u7 Z706 7),(R Z1613 u64 64),(R (R Z2646 u113 113) u123 123),Z3914⟩,⟨Z1022,Z1905,(R u57 Z2926 57),Z4036⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4127,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1348 u59 59),Z2257,Z3441⟩,⟨(R Z521 u76 76),Z1509,Z2414,Z3776⟩,⟨Z763,(R u65 Z1679 65),Z2712,Z3937⟩,⟨(R u6 Z1067 6),(R u7 Z1967 7),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4054⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4146,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1385,(R Z2302 u61 61),Z3545⟩,⟨Z613,Z1540,Z2437,Z3858⟩,⟨(R u50 Z860 50),Z1777,(R u50 Z2764 50),Z3973⟩,⟨Z1105,Z2019,(R (R Z3260 u123 123) u125 125),Z4072⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1419,Z2343,Z3596⟩,⟨(R u70 Z664 70),Z1569,(R u57 (R u50 Z2496 50) 57),Z3880⟩,⟨Z942,(R Z1850 u116 116),Z2823,(R Z4018 u76 76)⟩,⟨(R u71 Z1156 71),Z2156,Z3323,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4113 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1274,Z2229,Z3386⟩,⟨(R Z473 u76 76),Z1485,Z2393,Z3722⟩,⟨(R u71 Z721 71),Z1628,(R u52 Z2652 52),(R Z3918 u42 42)⟩,⟨Z1034,(R u6 Z1925 6),(R u122 (R u121 Z2973 121) 122),Z4040⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4131,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1371 u89 89) u123 123),(R Z2271 u76 76),Z3469⟩,⟨Z548,Z1517,Z2419,Z3805⟩,⟨(R Z787 u76 76),Z1721,(R Z2725 u61 61),Z3949⟩,⟨(R u6 Z1077 6),(R u7 Z1978 7),(R (R Z3183 u58 58) u61 61),(R Z4059 u120 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4156,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1389,Z2317,Z3566⟩,⟨Z622,Z1545,(R Z2458 u64 64),Z3862⟩,⟨(R Z895 u114 114),Z1786,Z2787,Z3984⟩,⟨(R u7 Z1126 7),Z2042,Z3297,Z4076⟩⟩,⟨⟨(R u1 Z370 1),Z1428,Z2357,Z3616⟩,⟨(R u70 Z676 70),Z1573,(R u57 Z2505 57),Z3885⟩,⟨Z978,Z1866,Z2844,(R Z4022 u76 76)⟩,⟨Z1176,Z2170,Z3331,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4118 u42 42),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1294 u58 58),Z2240,Z3415⟩,⟨Z484,Z1490,Z2399,Z3746⟩,⟨(R u71 Z729 71),Z1638,(R u52 (R u50 Z2659 50) 52),Z3928⟩,⟨Z1043,(R u70 Z1941 70),(R u122 (R u121 Z2982 121) 122),Z4046⟩⟩,⟨⟨⟨Z161,Z4137,Z161,Z161⟩,Z1375,Z2281,Z3501⟩,⟨Z553,Z1530,Z2424,Z3829⟩,⟨(R u65 Z821 65),(R Z1743 u114 114),(R (R Z2751 u113 113) u125 125),Z3956⟩,⟨(R u70 Z1091 70),(R u71 Z1994 71),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4063⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4162 u120 120),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1394,(R (R Z2327 u105 105) u125 125),Z3572⟩,⟨Z633,Z1550,Z2464,Z3868⟩,⟨Z913,Z1829,(R (R Z2805 u114 114) u120 120),Z3999⟩,⟨(R u71 Z1139 71),(R Z2062 u120 120),(R Z3312 u120 120),Z4080⟩⟩,⟨⟨(R u1 Z382 1),(R Z1451 u61 61),Z2362,Z3635⟩,⟨(R u7 Z691 7),Z1579,(R u50 Z2548 50),(R Z3903 u76 76)⟩,⟨(R Z999 u116 116),Z1880,Z2849,(R Z4027 u76 76)⟩,⟨Z1186,(R Z2194 u59 59),Z3339,Z4099⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
