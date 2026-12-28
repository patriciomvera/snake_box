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
private def s2176902 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 140200686117047) (lf 1024059) (lf 117661166649416)) (node (lf 1220629) (lf 14027432139) (lf 3506487) (lf 1220629)) (node (lf 1351717) (lf 1117015867454570708) (lf 1105944) (lf 1351717)) (node (lf 1396146674501730326) (lf 9445746397715736690848) (lf 12885426200) (lf 1396146674501730326))) (node (node (lf 1220741) (lf 106115557171377) (lf 140754603065566) (lf 139652204838996)) (node (lf 963870386419851398) (lf 16040714443) (lf 3490135) (lf 963870386419851398)) (node (lf 1384489) (lf 53332555767885) (lf 14630469639) (lf 1384489)) (node (lf 35737953542185) (lf 925737) (lf 117659019165736) (lf 35737953542185))) (node (node (lf 630801) (lf 117111747322053) (lf 1157563659344150720) (lf 15033303136)) (node (lf 4093878293) (lf 990910679573102740) (lf 3416479) (lf 4093878293)) (node (lf 3288703013) (lf 1826911) (lf 196625) (lf 3288703013)) (node (lf 104466222637226) (lf 8389501035) (lf 12080513076) (lf 104466222637226))) (node (node (lf 1433735) (lf 8486430125394151096454) (lf 3244303) (lf 138555109113976)) (node (lf 12819095707) (lf 53332287348809) (lf 13422862408) (lf 12819095707)) (node (lf 12819226791) (lf 140202699612375) (lf 15435874321) (lf 12819226791)) (node (lf 139100906021037) (lf 140203773452463) (lf 123157785346106) (lf 139100906021037)))) (node (node (node (lf 1204359) (lf 105015911309471) (lf 876635) (lf 13422690376)) (node (lf 83417800140907063963435012) (lf 14832771277) (lf 3522881) (lf 83417800140907063963435012)) (node (lf 810742502000967812) (lf 122610379350171) (lf 12080701492) (lf 810742502000967812)) (node (lf 101167352037526) (lf 15973802182) (lf 15033171992) (lf 101167352037526))) (node (node (lf 188423) (lf 9445602264933595480224) (lf 140203706269886) (lf 14362214486)) (node (lf 84628054252200188107194376) (lf 62128917192783) (lf 3490145) (lf 84628054252200188107194376)) (node (lf 828759099802173576) (lf 123709890977997) (lf 15435874311) (lf 828759099802173576)) (node (lf 66524279119913) (lf 8121098313) (lf 138549740404776) (lf 66524279119913))) (node (node (lf 1417373) (lf 1630279) (lf 3227907) (lf 128658296356966)) (node (lf 12684861595) (lf 12617996333166656798742) (lf 3441023) (lf 12684861595)) (node (lf 15906250925) (lf 69825498701911) (lf 12080783412) (lf 15906250925)) (node (lf 104466155389082) (lf 139104127639757) (lf 102266795671606) (lf 104466155389082))) (node (node (lf 1695919) (lf 972891882211803272) (lf 3424537) (lf 1695919)) (node (lf 14966841503) (lf 53332287332425) (lf 15033475168) (lf 14966841503)) (node (lf 1450033) (lf 140202699579599) (lf 917521) (lf 1450033)) (node (lf 9298023808193998979228) (lf 2040021) (lf 136351925076026) (lf 9298023808193998979228)))) (node (node (node (lf 1597587) (lf 140200551833775) (lf 1711436585126035516) (lf 117661971955796)) (node (lf 1237015) (lf 8707854109071898132676) (lf 3375445) (lf 1237015)) (node (lf 88859811084653856798556166) (lf 122060556427418) (lf 12885426183) (lf 88859811084653856798556166)) (node (lf 31339772813353) (lf 130857387475110) (lf 16643981336) (lf 31339772813353))) (node (node (lf 1237127) (lf 13356277955) (lf 141304358969569) (lf 123159932829786)) (node (lf 120409073885339) (lf 941365585509941392) (lf 3252619) (lf 120409073885339)) (node (lf 129204361732267) (lf 139103053766869) (lf 917511) (lf 129204361732267)) (node (lf 66524279021593) (lf 131407411765419) (lf 105565196386356) (lf 66524279021593))) (node (node (lf 253969) (lf 127007083520195) (lf 3383707) (lf 139653412798566)) (node (lf 14832345237) (lf 122060287959190) (lf 1187973) (lf 14832345237)) (node (lf 8707709976289488486564) (lf 123710025195727) (lf 13422362641) (lf 8707709976289488486564)) (node (lf 35738221977645) (lf 138554371571884) (lf 12214730806) (lf 35738221977645))) (node (node (lf 1187977) (lf 129207314784459) (lf 3375413) (lf 1187977)) (node (lf 53330676293657) (lf 66526963769369) (lf 15704563818) (lf 53330676293657)) (node (lf 1482805) (lf 9371950412022486253726) (lf 16912449553) (lf 1482805)) (node (lf 35738356244511) (lf 1745077) (lf 116561118134336) (lf 35738356244511)))) (node (node (node (lf 172037) (lf 1581121) (lf 141304224522429) (lf 128657088397396)) (node (lf 118208171532435) (lf 14966989007) (lf 3539285) (lf 118208171532435)) (node (lf 127005338427555) (lf 1810525) (lf 14227767303) (lf 127005338427555)) (node (lf 35737953558553) (lf 8121098343) (lf 102265856147496) (lf 35737953558553))) (node (node (lf 79791760605864921497911300) (lf 5704818755) (lf 141304224751809) (lf 138553095848026)) (node (lf 120409073868947) (lf 1531274456747122756) (lf 3506553) (lf 120409073868947)) (node (lf 129205167055019) (lf 139103322218701) (lf 16912449543) (lf 129205167055019)) (node (lf 136902151184553) (lf 129758144315562) (lf 119858847760436) (lf 136902151184553))) (node (node (lf 9961593105864873607174) (lf 127007486173379) (lf 3244301) (lf 139653681234026)) (node (lf 10805829787) (lf 53332287348821) (lf 12214902838) (lf 10805829787)) (node (lf 11879702699) (lf 140202833862871) (lf 14362001425) (lf 11879702699)) (node (lf 106115557187757) (lf 131407411994799) (lf 109963645616186) (lf 106115557187757))) (node (node (lf 10134659219) (lf 981897982156300482) (lf 3522869) (lf 10134659219)) (node (lf 11208532131) (lf 136904298930391) (lf 16644087928) (lf 11208532131)) (node (lf 11363464596172608667668) (lf 9445746397716005191888) (lf 11274616856) (lf 11363464596172608667668)) (node (lf 106115691405471) (lf 140754200232120) (lf 12885819456) (lf 106115691405471))))) (node (node (node (node (lf 1204357) (lf 140200686117039) (lf 1040491) (lf 123158724870216)) (node (lf 46732801122323) (lf 13758980293) (lf 3522871) (lf 46732801122323)) (node (lf 3557072931) (lf 1117015867454570696) (lf 11274616839) (lf 3557072931)) (node (lf 105015642742935) (lf 9445746396616225063072) (lf 14227767320) (lf 105015642742935))) (node (node (lf 1351813) (lf 7121298999747529801888) (lf 140754603065534) (lf 123159664394326)) (node (lf 84628054252200188107210772) (lf 14966972615) (lf 3539287) (lf 84628054252200188107210772)) (node (lf 22542605918217) (lf 68725987057749) (lf 14630838362) (lf 22542605918217)) (node (lf 35737953542169) (lf 991305) (lf 119858042454056) (lf 35737953542169))) (node (node (lf 9887797121271134814212) (lf 918844288368394372) (lf 3162371) (lf 136354475212896)) (node (lf 6241624093) (lf 1540282755513507910) (lf 3441021) (lf 6241624093)) (node (lf 11611234469) (lf 53332690034775) (lf 1187864) (lf 11611234469)) (node (lf 104466222637210) (lf 8389533805) (lf 136351522422836) (lf 104466222637210))) (node (node (lf 1695879) (lf 972891882211819716) (lf 3277077) (lf 139654620758136)) (node (lf 14966579355) (lf 66526963769431) (lf 14228168788) (lf 14966579355)) (node (lf 16040452263) (lf 122610245099679) (lf 15436226662) (lf 16040452263)) (node (lf 139100906021021) (lf 1076488969238724782) (lf 126456320278586) (lf 139100906021021)))) (node (node (node (lf 1335431) (lf 140200551866551) (lf 876603) (lf 136352864600136)) (node (lf 117108525670547) (lf 14832738501) (lf 3547567) (lf 117108525670547)) (node (lf 810742502202318980) (lf 121510733373595) (lf 12214919222) (lf 810742502202318980)) (node (lf 104465886920854) (lf 15973802150) (lf 15435874328) (lf 104465886920854))) (node (node (lf 319495) (lf 9445602264933327044768) (lf 141304359002361) (lf 136353804124246)) (node (lf 102815008792731) (lf 62128917192781) (lf 3514795) (lf 102815008792731)) (node (lf 828759099802157192) (lf 139103322218715) (lf 15436144742) (lf 828759099802157192)) (node (lf 66524279119897) (lf 8121098281) (lf 139649252048936) (lf 66524279119897))) (node (node (lf 1679517) (lf 47834057990211) (lf 3416479) (lf 15435956326)) (node (lf 14832345243) (lf 122610110881991) (lf 3506559) (lf 14832345243)) (node (lf 12684992677) (lf 53332690001951) (lf 12214255633) (lf 12684992677)) (node (lf 1548349) (lf 139104127639725) (lf 105565330604086) (lf 1548349))) (node (node (lf 927837191354318982) (lf 1663051) (lf 3490073) (lf 927837191354318982)) (node (lf 1318945) (lf 66526963769429) (lf 15435874309) (lf 1318945)) (node (lf 62126769446957) (lf 140202699579551) (lf 1187952) (lf 62126769446957)) (node (lf 1564735) (lf 2039989) (lf 138550948364346) (lf 1564735)))) (node (node (node (lf 1597603) (lf 140200551833759) (lf 17249050861) (lf 119860995244116)) (node (lf 47830836387863) (lf 5436465223) (lf 3391829) (lf 47830836387863)) (node (lf 127004935774371) (lf 999920078253801626) (lf 12886007872) (lf 127004935774371)) (node (lf 31339772813337) (lf 925799) (lf 16912449560) (lf 31339772813337))) (node (node (lf 1368199) (lf 13624713411) (lf 141304358969537) (lf 128657491050586)) (node (lf 102815008776339) (lf 1008921229322190992) (lf 3375481) (lf 102815008776339)) (node (lf 129205167038635) (lf 121510733455517) (lf 1106032) (lf 129205167038635)) (node (lf 106115288719529) (lf 130857723322570) (lf 109963242962996) (lf 106115288719529))) (node (node (lf 385041) (lf 118211393167559) (lf 3211529) (lf 15704391786)) (node (lf 14832607389) (lf 118761685827734) (lf 1089560) (lf 14832607389)) (node (lf 1433647) (lf 140202833862875) (lf 13422960712) (lf 1433647)) (node (lf 68723839311925) (lf 1957999) (lf 136351656640566) (lf 68723839311925))) (node (node (lf 1319057) (lf 120410416439491) (lf 3391797) (lf 1319057)) (node (lf 864779649745649808) (lf 123709622509781) (lf 917509) (lf 864779649745649808)) (node (lf 1387141674337476644) (lf 12986944728738600517712) (lf 16912621692) (lf 1387141674337476644)) (node (lf 69823350956087) (lf 2039929) (lf 119859653066816) (lf 69823350956087)))) (node (node (node (lf 303109) (lf 11806208975238779568176) (lf 1153060608667254972) (lf 14227996756)) (node (lf 118209782145171) (lf 16040730831) (lf 3359063) (lf 118209782145171)) (node (lf 127005875298467) (lf 53332555817045) (lf 14228185172) (lf 127005875298467)) (node (lf 66524816023607) (lf 7584145481) (lf 105564391079976) (lf 66524816023607))) (node (node (lf 756683911430455428) (lf 5704851525) (lf 141304224555201) (lf 139652607492186)) (node (lf 837756402579759250) (lf 1531274456747122708) (lf 3539321) (lf 837756402579759250)) (node (lf 129205167022243) (lf 139103322218653) (lf 16912539772) (lf 129205167022243)) (node (lf 1116994424628740264) (lf 130857655943338) (lf 123157382692916) (lf 1116994424628740264))) (node (node (lf 1302673) (lf 127008023044291) (lf 3260685) (lf 16643981424)) (node (lf 12819112095) (lf 48934106603593) (lf 12482723845) (lf 12819112095)) (node (lf 11745452199) (lf 140202833862863) (lf 14362484822) (lf 11745452199)) (node (lf 106115557187741) (lf 140203773485263) (lf 116560715481146) (lf 106115557187741))) (node (node (lf 10403094675) (lf 1053955576194228418) (lf 3359031) (lf 10403094675)) (node (lf 11476967587) (lf 136903762043081) (lf 16912523388) (lf 11476967587)) (node (lf 1499191) (lf 8302034753247350751392) (lf 12080021528) (lf 1499191)) (node (lf 140200686117051) (lf 1040509) (lf 136352327729216) (lf 140200686117051))))) (node (node (node (node (lf 1335429) (lf 140200686117023) (lf 1040475) (lf 126457259802696)) (node (lf 46732801155093) (lf 14832738507) (lf 3375425) (lf 46732801155093)) (node (lf 3557105701) (lf 1117015867454554312) (lf 11275395112) (lf 3557105701)) (node (lf 104465954168998) (lf 1892455) (lf 14362001432) (lf 104465954168998))) (node (node (lf 1613957) (lf 9445602264933595545776) (lf 140754602934462) (lf 126458199326806)) (node (lf 84628054252196339615170568) (lf 16040714439) (lf 3408225) (lf 84628054252196339615170568)) (node (lf 828759099802173604) (lf 53332555767837) (lf 15033171975) (lf 828759099802173604)) (node (lf 66524816023605) (lf 991273) (lf 11275206696) (lf 66524816023605))) (node (node (lf 1286289) (lf 954875284410613892) (lf 3187075) (lf 138553498501216)) (node (lf 10805813403) (lf 1540282755513507862) (lf 3539325) (lf 10805813403)) (node (lf 12684992683) (lf 69825498701915) (lf 11274616849) (lf 12684992683)) (node (lf 855787295844155546) (lf 68727060930605) (lf 138550545711156) (lf 855787295844155546))) (node (node (lf 1433759) (lf 936859236700815496) (lf 3375385) (lf 139654889193596)) (node (lf 12819095703) (lf 53332287348761) (lf 14362386518) (lf 12819095703)) (node (lf 16040583343) (lf 140202699612367) (lf 15704342545) (lf 16040583343)) (node (lf 139101174472877) (lf 1144045712696787118) (lf 128655343566906) (lf 139101174472877)))) (node (node (node (lf 1597575) (lf 140200551866543) (lf 745531) (lf 138551887888456)) (node (lf 810733704834072708) (lf 15906480325) (lf 3391811) (lf 810733704834072708)) (node (lf 1368103) (lf 122610245001371) (lf 12482723847) (lf 1368103)) (node (lf 1515577) (lf 15503769766) (lf 15704342552) (lf 1515577))) (node (node (lf 581639) (lf 1597507) (lf 141304359002337) (lf 138552827412566)) (node (lf 120407194837147) (lf 62128917192777) (lf 3391851) (lf 120407194837147)) (node (lf 1400875) (lf 123709890977949) (lf 15704342535) (lf 1400875)) (node (lf 66524816023593) (lf 13355938164705535279146) (lf 100067638165556) (lf 66524816023593))) (node (node (lf 1679533) (lf 98531217785703672605851654) (lf 3514795) (lf 136354877866086)) (node (lf 14832378013) (lf 122609976533143) (lf 3539327) (lf 14832378013)) (node (lf 15906218149) (lf 69825364451415) (lf 12215001142) (lf 15906218149)) (node (lf 35738222026805) (lf 138554371817676) (lf 116560447045686) (lf 35738222026805))) (node (node (lf 139273) (lf 120410416455883) (lf 3522841) (lf 139273)) (node (lf 53330676293663) (lf 53332287332377) (lf 15436128358) (lf 53330676293663)) (node (lf 62126769446953) (lf 8265145767599913156766) (lf 16643981329) (lf 62126769446953)) (node (lf 35738356244535) (lf 2072789) (lf 139650460008506) (lf 35738356244535)))) (node (node (node (lf 873787397950718084) (lf 7084410014100092207262) (lf 17249050845) (lf 123159530176596)) (node (lf 47832447000599) (lf 6375989319) (lf 3424597) (lf 47832447000599)) (node (lf 127005338443943) (lf 120960977551514) (lf 13422362631) (lf 127005338443943)) (node (lf 66524279136309) (lf 991335) (lf 98967321215016) (lf 66524279136309))) (node (node (lf 1630343) (lf 13624729795) (lf 141304358772929) (lf 14630649946)) (node (lf 120407194820755) (lf 1008921229322158224) (lf 3408249) (lf 120407194820755)) (node (lf 102816082649251) (lf 139103053766861) (lf 16643981319) (lf 102816082649251)) (node (lf 136902151184567) (lf 130857723322538) (lf 116560312827956) (lf 136902151184567))) (node (node (lf 647185) (lf 127007486189767) (lf 3178765) (lf 136355146301546)) (node (lf 1302559) (lf 122060220711062) (lf 11275378728) (lf 1302559)) (node (lf 3288719399) (lf 123710025195679) (lf 14227767313) (lf 3288719399)) (node (lf 68723839311917) (lf 140203773485287) (lf 138550679928886) (lf 68723839311917))) (node (node (lf 1450129) (lf 129207314800843) (lf 3424565) (lf 1450129)) (node (lf 1008894837821505680) (lf 119311441764553) (lf 1089648) (lf 1008894837821505680)) (node (lf 1387141674337476628) (lf 12986944728738600517664) (lf 17046683665) (lf 1387141674337476628)) (node (lf 69823216705591) (lf 206716306915384) (lf 126456722931776) (lf 69823216705591)))) (node (node (node (lf 565253) (lf 11806208975238779568160) (lf 1720444884026638398) (lf 136353669906516)) (node (lf 118209782210711) (lf 13893198023) (lf 3408215) (lf 118209782210711)) (node (lf 127005875364007) (lf 68725987057755) (lf 14362001415) (lf 127005875364007)) (node (lf 66524279136297) (lf 991345) (lf 109962437656616) (lf 66524279136297))) (node (node (lf 237585) (lf 5704884293) (lf 141303956119745) (lf 126458870415456)) (node (lf 2214830101) (lf 1531272257522401300) (lf 3187075) (lf 2214830101)) (node (lf 837765199746654370) (lf 9298154428528259072156) (lf 17046683655) (lf 837765199746654370)) (node (lf 105016045559963) (lf 1941613) (lf 126455917625396) (lf 105016045559963))) (node (node (lf 1695889) (lf 127008023109831) (lf 3162383) (lf 16912449648)) (node (lf 14966595743) (lf 66526426882133) (lf 12483338298) (lf 14966595743)) (node (lf 12819226795) (lf 140202833862815) (lf 14630469649) (lf 12819226795)) (node (lf 139101174472891) (lf 140203773485231) (lf 117660227125306) (lf 139101174472891))) (node (node (lf 10403111059) (lf 5436448837) (lf 3408183) (lf 10403111059)) (node (lf 11476983971) (lf 123709622493385) (lf 17046741118) (lf 11476983971)) (node (lf 1396149973103861798) (lf 9445746397716005191840) (lf 12214255640) (lf 1396149973103861798)) (node (lf 106115691372719) (lf 1024107) (lf 138551351017536) (lf 106115691372719))))) (node (node (node (node (lf 1597573) (lf 105015911309487) (lf 1040443) (lf 128656283091016)) (node (lf 46732801187861) (lf 15906480331) (lf 3408193) (lf 46732801187861)) (node (lf 3557138469) (lf 122610379350219) (lf 12080021511) (lf 3557138469)) (node (lf 104465954168982) (lf 131407143297191) (lf 14630469656) (lf 104465954168982))) (node (node (lf 73735) (lf 9445602264933595545760) (lf 1153061708313116862) (lf 128657222615126)) (node (lf 84628054252200188107210760) (lf 16040845519) (lf 3440993) (lf 84628054252200188107210760)) (node (lf 828755251310133384) (lf 123709890978005) (lf 15033491552) (lf 828755251310133384)) (node (lf 31339638497305) (lf 598057) (lf 136350717116456) (lf 31339638497305))) (node (node (lf 1679505) (lf 954875284611965060) (lf 3219847) (lf 139653010145376)) (node (lf 10537361557) (lf 1540279456911376406) (lf 3383707) (lf 10537361557)) (node (lf 15906218155) (lf 53332690001999) (lf 11275477032) (lf 15906218155)) (node (lf 103366643761306) (lf 8389500973) (lf 139650057355316) (lf 103366643761306))) (node (node (lf 1695903) (lf 972891882211819656) (lf 3408153) (lf 1695903)) (node (lf 14966579351) (lf 66526426882073) (lf 14630821978) (lf 14966579351)) (node (lf 8781505959783715651750) (lf 140202699612319) (lf 15704662122) (lf 8781505959783715651750)) (node (lf 139101174472861) (lf 2072825) (lf 12483166266) (lf 139101174472861)))) (node (node (node (lf 1335443) (lf 140200551866527) (lf 2072701) (lf 139651399532616)) (node (lf 954862087519248516) (lf 15906611405) (lf 3162439) (lf 954862087519248516)) (node (lf 30239724199971) (lf 122060556427466) (lf 12483354682) (lf 30239724199971)) (node (lf 35737953558581) (lf 130857387475110) (lf 917528) (lf 35737953558581))) (node (node (lf 1122439) (lf 1450199766641705027) (lf 141304359002305) (lf 139652339056726)) (node (lf 120407060603027) (lf 123709085573321) (lf 3285391) (lf 120407060603027)) (node (lf 102816082665643) (lf 121510733455565) (lf 15704580202) (lf 102816082665643)) (node (lf 66524816023577) (lf 130307900137643) (lf 102266661453876) (lf 66524816023577))) (node (node (lf 918828892453732484) (lf 113812943986883) (lf 3547567) (lf 138553901154406)) (node (lf 12684861589) (lf 122060287959238) (lf 1106053) (lf 12684861589)) (node (lf 15906349229) (lf 123710025195735) (lf 12482723857) (lf 15906349229)) (node (lf 68723570860085) (lf 138554371817644) (lf 119858981978166) (lf 68723570860085))) (node (node (lf 663569) (lf 120410282221763) (lf 3227943) (lf 663569)) (node (lf 53330676293661) (lf 66526426865689) (lf 15704342533) (lf 53330676293661)) (node (lf 106114751783081) (lf 9371954918370892693662) (lf 16644186232) (lf 106114751783081)) (node (lf 35738356244527) (lf 2072757) (lf 109964048269376) (lf 35738356244527)))) (node (node (node (lf 73733) (lf 9371810785588483047582) (lf 141304224653533) (lf 126458065109076)) (node (lf 47832446984211) (lf 14027448523) (lf 3490133) (lf 47832446984211)) (node (lf 127005875314855) (lf 122060489179290) (lf 13422878792) (lf 127005875314855)) (node (lf 35737953558569) (lf 843849) (lf 100066832859176) (lf 35737953558569))) (node (node (lf 1122313) (lf 111063963566275) (lf 141304224751841) (lf 136354072559706)) (node (lf 120409073901723) (lf 1744981) (lf 3449251) (lf 120409073901723)) (node (lf 129204361715875) (lf 139103053766813) (lf 16644104312) (lf 129204361715875)) (node (lf 136901614297257) (lf 1071986469458493610) (lf 117659824472116) (lf 136901614297257))) (node (node (lf 647215) (lf 127008023060679) (lf 3195149) (lf 138554169589866)) (node (lf 6375612447) (lf 1777753) (lf 12080685108) (lf 6375612447)) (node (lf 4228243495) (lf 123710025162959) (lf 14228267092) (lf 4228243495)) (node (lf 106115557187765) (lf 131407411994831) (lf 105565599039546) (lf 106115557187765))) (node (node (lf 1712273) (lf 129207314768067) (lf 3506485) (lf 1712273)) (node (lf 2617548835) (lf 123709622509769) (lf 16643981317) (lf 2617548835)) (node (lf 1387139475112755220) (lf 12986944728738332016672) (lf 17046839422) (lf 1387139475112755220)) (node (lf 106115691405487) (lf 17249018073) (lf 128655746220096) (lf 106115691405487)))) (node (node (node (lf 1122437) (lf 11806208974138999439392) (lf 141304358756543) (lf 138552693194836)) (node (lf 819742003734659206) (lf 14966972619) (lf 3424599) (lf 819742003734659206)) (node (lf 6715398561535624495238) (lf 68725718605909) (lf 14362402902) (lf 6715398561535624495238)) (node (lf 66524279136281) (lf 925769) (lf 116559507521576) (lf 66524279136281))) (node (node (lf 368657) (lf 117111478853827) (lf 1157564758855778496) (lf 128657893703776)) (node (lf 6241394717) (lf 14564368533) (lf 3391869) (lf 6241394717)) (node (lf 1053937981860438178) (lf 9298167940976408625308) (lf 17046757502) (lf 1053937981860438178)) (node (lf 105015911211163) (lf 7584194667) (lf 128654940913716) (lf 105015911211163))) (node (node (lf 1302663) (lf 7896134315035445444742) (lf 3211535) (lf 17046683760)) (node (lf 10671579287) (lf 48934106603545) (lf 12885991488) (lf 10671579287)) (node (lf 16040452267) (lf 122610245099727) (lf 15033573472) (lf 16040452267)) (node (lf 139100906021045) (lf 140203773452495) (lf 119859250413626) (lf 139100906021045))) (node (node (lf 84672462880915) (lf 6241755205) (lf 3424567) (lf 84672462880915)) (node (lf 93469629776035) (lf 136904298930377) (lf 196615) (lf 93469629776035)) (node (lf 1396149973103861782) (lf 9445746397716005126304) (lf 12482723864) (lf 1396149973103861782)) (node (lf 106115691372703) (lf 1024091) (lf 116561655005256) (lf 106115691372703))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x187431582d90c85 0xbac16e86228ccf 0x184417186148cd3 0x192a333c6670cd2) (w 0x196a325c395073a 0x192c334c64d0726 0x6540cd85b08cd7 0x172c0d285ac8cdb)) (q (w 0xe6430d466f8cda 0x6942e546718c2e 0x19d6089838c8ce7 0x8da33bc45f00b1) (w 0x93e127867984e6 0xc3a33dc1d70385 0x19fe13a867d86ca 0xf261e583c9009d))) (q (q (w 0x10821e5c3e10cd5 0x131c23d46818856 0x110c25e84548d07 0x1a1e00086858086) (w 0x115a221c4430001 0x117c223c043088e 0x53c143804e88af 0x72222fc3b50776)) (q (w 0xcd40274689841a 0x408386848d17 0x1a3622884908d0b 0x1a3e225847302e9) (w 0x5fa346c68d0935 0x2e41884691812a 0x83c1b584288d27 0x1a5e1df83ac8d2b)))) (q (q (q (w 0xc5234cc2a1061d 0x594035469b850e 0x1a7e09d83ba8d3b 0x1a861f082a500d5) (w 0xe3234ec2a50d39 0xbd416946a384ae 0x12c423742f584ae 0x1a961b082d488df)) (q (w 0x11da353c4c10925 0x113424b46a98956 0x7960f2804e889b 0x124c22584b507e9) (w 0x11e622784788897 0xb52355c3270621 0x1a0c23846ad86c6 0x7400c82bc8d5f))) (q (q (w 0x12fe26084be8d63 0x1ace1af8275062d 0x85a0efc1df0385 0x131c24246b581d2) (w 0x12ac235448588f6 0x1ae61a782d08d6f 0x121c239c4c108e5 0x5860b0806a8d77)) (q (w 0x108235ec2570711 0x2e40e446bf87be 0x124c26084a48d83 0x1b0e263849a8927) (w 0xe2a24fc4b7093d 0x4340be46c5821a 0xe42363c38b03da 0x66c1fa46c98492))))) (q (q (q (q (w 0x1b360d283f48d97 0x1a2a367c2550711 0xe9c2d2468b866e 0xe4c31243a78c12) (w 0xe7c1d0859c8c4b 0xa2c12243a7874e 0x19ac12b860a8b3b 0x4641c546d1873e)) (q (w 0x7960f381e48da7 0x9120f3c1170251 0x154a36ac2330506 0x1b5e17f856b073e) (w 0x15aa36cc08502e9 0x1b762b786db873a 0x15aa221c4450885 0x21415d4445873e))) (q (q (w 0x159c1fe85728dbf 0x115622a80428acf 0x159c370c3e70db9 0x115e22b80588acf) (w 0x151c371c3a10ad5 0x113e22784888dcb 0x15ba244c27b062d 0x10dc36e46e7873a)) (q (w 0x1ba608d838c886f 0x11c208dc11b0721 0x6dc0f346eb8d86 0x5d203ac07500e2) (w 0x126c16241e78dd6 0x1146248809508a2 0x12ca24dc0950589 0xfac2b746eb8d86)))) (q (q (q (w 0x1bbe07883748ddb 0x1202378c3fb0aed 0xcf2250c4a10956 0x114370833f06a6) (w 0xfec2b94045808e 0x15dc1b783710656 0x11602e805b008a 0x11fa02dc44b0575)) (q (w 0xab41b9405d896e 0x5de0428176855b 0x99a1b8c2ed0ddd 0x1dc038825705f6) (w 0x112e1c9856284cf 0xe7c2a986e704ce 0x5ca022c56b008a 0xfa4022447f820a))) (q (q (w 0x1042022c56b0dce 0x2e424445638786 0x12ac25444898022 0x118623080588953) (w 0x5d2370c4a102fd 0xab224bc4970d52 0x122c24142ad85c2 0x1aa621886f08907)) (q (w 0x1082234c4b708d1 0x12dc24a46ef87aa 0x1bc6105818a892b 0x10a421081fb0881) (w 0x1bd6119827a8de7 0x1aa22ec4bd08b9 0xdac21246f78a6e 0x83421146f98426)))))) (q (q (q (q (q (w 0x58601981608df7 0xae237ec1ed02f9 0xa4c16146ff85b2 0x13a149c34706ee) (w 0x61219cc3390676 0x12f4247433b822e 0xf3402683ce868f 0x704064845e86ef)) (q (w 0x10f41fc40c98392 0xb5c1728615079b 0x185c1c9861a879f 0x6cc0c2811708bf) (w 0x18441738582891f 0x36406280f4897b 0x1c061b084288c2f 0xfe2381c13b0381))) (q (q (w 0x185c0e1470585f6 0x1c2608681808e0f 0x18821e7c3cf0b05 0x602385c43307f6) (w 0x40408681730d5e 0x702094c12b0252 0x3ec084412b81fa 0x49424087088d5f)) (q (w 0x72423586af0956 0xbfc01b8617014e 0x138c1e783f90252 0x7640e580950aae) (w 0x16d40c9822b01d6 0x17342c1822503ae 0x4e40e04037891e 0x60425082c8814f)))) (q (q (q (w 0x184a094c0950326 0x2cc00a422b863a 0x1092059c06b0386 0x117402c42c986b2) (w 0xf3e09981c080b3 0x187222ec0e30385 0xe7c2ff446b873a 0x95412880b28903)) (q (w 0xe2c1c4812b0902 0x2ce28d855709c6 0x4a201bc0370c21 0x1c2c30f41298692) (w 0x130425644398872 0x12ae1ce861a8903 0x10e621c84ad8c3a 0x12b223ac4b708e9))) (q (q (w 0x89621c82250372 0x117c30d816f0165 0x1c1401b40b3844a 0x10e430d846b0372) (w 0x4341248128806f 0x160c1c583890c2a 0xfe430882d705fe 0x108c310846b0e0a)) (q (w 0xdc110861b08be 0x173405981d70b6a 0x186a01bc439091e 0xdc059c5ff073e) (w 0xfe417f8706806f 0x10e425681b9044e 0xfec30f41298aae 0xf541fe861883af))))) (q (q (q (q (w 0x117c01b83fb0c42 0x2cc09481dd0c3e 0x2ce0c98690806f 0x4a613a83d70765) (w 0x7ec31083e703ad 0xe4201bc4ad006e 0x1340f441d784ba 0x872110c0d3067e)) (q (w 0x5fa112c0f10346 0xfd425984c708f6 0x1b5221cc2e7012a 0xa0c37a446b804a) (w 0x123e039861688f7 0x91a084c0230211 0x941214247804a 0x91601282448487))) (q (q (w 0x23a085c0230215 0xcc08f408f8042 0x28601880a0823f 0x1a7204fc031013d) (w 0x1cc07a44ad806a 0xbe017803a81eb 0x23201dc07301e5 0x1dc15840218042)) (q (w 0x3ce03b82b2811b 0x97a130c03504c1 0x1dc15a425f806a 0x96012859c8563) (w 0x2220a1c1430d5d 0x5c01c40198032 0xe6016824c802f 0x1a82015c02b0221)))) (q (q (q (w 0xb8c3664089806a 0x9360cf84388223 0x10a000c4490001 0x116402142b388b6) (w 0x8be246822e8087 0x8ba15ac48b08d9 0x12c4000422f8982 0xace25782b28003)) (q (w 0x52018c0310029 0xcc00a406380c6 0xd601a80148067 0x5202fc05f0029) (w 0x148c00a406180c2 0x112628780148873 0x5222cc5050029 0x140400a445b8a56))) (q (q (w 0x122e284801488db 0x52246c5170029 0x14fc00a44af8a5e 0x12de29b80148963) (w 0x52260c5270029 0x142c00a44c78a76 0x141628980148a03 0x52284c51b0029)) (q (w 0x14cc00a450b8a3e 0x26004806a802b 0x1aa005c00b00d5 0x133c035400d801a) (w 0x1b4013801680d7 0xbe00f802e802f 0x1aa036c0230285 0x139c21c406b89a2))))))) (q (q (q (q (q (q (w 0x10e626e84488287 0x116a224c4d508b1 0x134c236445989da 0x11b626b848a88b7) (w 0x12ba245c4e10919 0x13f4258448d89e2 0x12c627c84b6895f 0x131a25bc4e90981)) (q (w 0x136428044c189f6 0x133e26f8504898f 0x142a268c4e30a11 0x13d400a44e789ca) (w 0xecc0a383ba802b 0x6860d0847e89db 0xc1c19984ed009d 0xecc27683d0860f))) (q (q (w 0xd4019839088ff 0x18ac172859089e3 0xc7425b44fb8c86 0xbc42c2431d8286) (w 0x10042ef42e385c6 0xcbc183450187fe 0xb9c2c44307808a 0xb8e27d82e30c46)) (q (w 0x1004173c3fb0bd9 0x1416032836e89f7 0xf061e183c10ca5 0x14261ff83fd0c65) (w 0x282158c2990561 0xc416940a181ce 0xff42f2450b806a 0x4641c8450f8802)))) (q (q (q (w 0x37606e80f48a27 0x3d60cf819d0af1 0x3d42cb81b10af9 0x6c61fe848c81eb) (w 0x145e15582a908ad 0x682064c13b0191 0x6542cb41a1839a 0x6a42d6451b8b2a)) (q (w 0x16c20cec51b033a 0x16520d4c59b0352 0x6a60d481ad034a 0x6b61d2839d0b49) (w 0xe96190823d0571 0x146e16f82d90b11 0x17fa28fc2ed0b09 0x180a291c2d905c2))) (q (q (w 0xb6e291861505b6 0x115e2b0852908ad 0x111a291c2ed0dbd 0xca223c3250642) (w 0x5d2293c00d0012 0x14ae04282250d76 0xaea297c3a10cbd 0x14bc2d54533892e)) (q (w 0x14ae0e6852a8a5f 0x148a29bc0fd0279 0x101c332453b888e 0x15861a482c48a7f) (w 0x12c22bcc25705a9 0xc8c11545958016 0x34005846c8457 0xfd22cbc5490012))))) (q (q (q (q (w 0x1ec010459b85e2 0x4741c8459d818e 0x16ae08e838a8b4b 0x169a2ffc0e30629) (w 0x185e32d86038742 0x892310c1f50d21 0x6b430b4225839a 0xaae15583728c2f)) (q (w 0x14aa2ffc5ff061d 0x1bc28b452b8346 0x8cc141824280df 0xa0e1c985bc8467) (w 0x145e03980770701 0x1cc03b80450705 0x68c36c40458a2e 0xe0e0da83cc80e7))) (q (q (w 0xf36005800d0061 0x145e0bf81570301 0x10a234ec0df013d 0x1a12350c36907be) (w 0xa1402746858206 0x1abe188831701a6 0x157c0058009096d 0x19461c98650896f)) (q (w 0x5160e181450391 0x5fc347c68f08f9 0x1b5616f86de8d9b 0xb7c04284970579) (w 0x1b6618d8522892f 0xf1e1e381d50821 0x148a37ac0e10429 0x148e16c849b0d1a)))) (q (q (q (w 0x1a1e11e82390d0d 0xab4253849f0585 0x7ec21984248d1b 0x1c1e1cf80148e0b) (w 0x3c436f849306e9 0x79c24d470985b2 0x125a0f3c2df010a 0xe4c22c423b8476)) (q (w 0x1c2e1d08014892f 0xd3c188869d0d71 0x1c3e24b80148e1b 0x1c00280030e15) (w 0x1c4e09c83b48e23 0x59a38ac3530849 0x30415d471782de 0x2f415d40c18186))) (q (q (w 0x2f6060821d017e 0x125a05fc42d0841 0x14001801507be 0x52060c06b000e) (w 0xf8438740c38726 0x3040038003000a 0x138c18e85228183 0xfac1f484c108da)) (q (w 0x13a4272845b07ce 0xd041ae836706d6 0x140018433084a 0x72210ec205000e) (w 0xe7427a431d8762 0x87438cc4b108db 0x1400184d90182 0xc7418b40c1800e)))))) (q (q (q (q (q (w 0xe7400a421d816e 0x10cc258c4b1063b 0x1400180070842 0x72c1de84108e37) (w 0x1c6a1dec1c1076a 0x1b8424d471b8182 0x10340a146e1812a 0x81426e806b06ca)) (q (w 0xc21181fb0406 0x1c6c2178007000a 0x10cc211406b8182 0x1400380c10962) (w 0x100426e40c18006 0xc00280070982 0x1ae03580c103f6 0x1400183eb0e31))) (q (q (w 0x8ec27040c1800e 0xbe417f84e508b6 0x8ee00380050006 0xfd226ec3e70981) (w 0xfec27e44e185ba 0xfa4268406b80d6 0x1b7c1a684508e37 0x1ac26e445185be)) (q (w 0x14001846d09f2 0x158c27a406b800e 0x2140ba84750986 0x13040e984d9031e) (w 0xc002800707ce 0x50a236c06b09be 0xf9c260831f0e1a 0xfa4271846d0632)))) (q (q (q (w 0x1c002800305f2 0x13f4218837c8287 0x28c0f9831901d6 0x113435b817f0dbe) (w 0xd0423884770d06 0xb7c11d81e702ea 0x130427181d3010a 0x1400183e707d2)) (q (w 0x1ac26f818f000e 0x13640a184e5012a 0x50e04f82d481d7 0x21419182ed0a65) (w 0x130438d81e783a6 0xc07584e907ce 0x137c0c78007000a 0x52035c4d900d6))) (q (q (w 0x1ac25840eb8732 0x134c0018007000a 0x8ee09c868880d7 0x86a015c46f0055) (w 0x5060e881730282 0x1ae03580c109ad 0x86a060c2df0935 0x3dc0b9415582aa)) (q (w 0x5560ab8154889b 0x10a20abc2010845 0xef2236c3db06ca 0x28a1dec3dd02b6) (w 0xd34162446f81e2 0x5408b84968937 0x140018023024e 0x7e035801f000e))))) (q (q (q (q (w 0x14001870b0891 0x62a00fc01f000e 0x98416a4023813a 0x7440838178824f) (w 0x13540db871883a3 0x1ac00380050006 0x108a001c711003e 0xf64389400587aa)) (q (w 0x7e04a80a2800f 0x24c16280d70145 0xb1c14a82c480d7 0x8f411c86848127) (w 0x35e0e984108147 0x8e606980cb0389 0x2a429d8453002d 0x5e04280f103a2))) (q (q (w 0x13a054c0030791 0xc345404f8006 0x79600181e483a3 0x13c211ec0030671) (w 0xc01a42958006 0xb16001850a806b 0x18a019c0030065 0xc01840638006)) (q (w 0x17e001805e8063 0x182183c003060d 0xc06440618006 0xce600185268193) (w 0x1aba1e4c0030799 0xc941ba40038006 0x63c0be40ef81de 0x34004845a879b)))) (q (q (q (w 0xd2224c5430016 0x1bf42ea445384a2 0x131a22dc5fd0bd6 0x15340058009001a) (w 0xf841018422892f 0x1092263c42f0963 0x4541c544d3840a 0xbe017826489ab)) (q (w 0x5d2132c0b90629 0x2e40e344d7839e 0x1b7436b804489b3 0x137613b830e808b) (w 0xcea21bc4370089 0x1aa42b744df8366 0x10dc2b980450db6 0xfec1f38572808b))) (q (q (w 0x8d413044378dce 0x10de21b856a84c3 0x79a271c2d90ac1 0x1d437241e78346) (w 0x25417a855a89cb 0xf542b342f58122 0x43421b85770716 0x67c376854889d3)) (q (w 0xb1c2ad44f18326 0x1b9a27ac24904ae 0x602272c56b09ca 0x166c2af42f585ea) (w 0xbd227cc4f1008a 0x13c427c84b30d06 0x11142a984e90a9a 0xbd627283e90ade)))))))) (q (q (q (q (q (q (q (w 0x944180824504d1 0x1c402383890d7a 0x154c1f9804500ee 0x159c1ea82f5088a) (w 0x13d2023c4370aee 0x13c404a81810942 0x1b8c2a380750a9a 0x15bc133855b0712)) (q (w 0x15dc2b383d5008e 0x11142a984e9086e 0x157c17a855705da 0x1162b5844b008a) (w 0x150a023c1fb0845 0x7cc1e64045808a 0x1d6105818480e3 0x1bfa03bc18f02e5))) (q (q (w 0x2c19c42458646 0x586022816084cf 0x9a62ea83e70ba5 0x24006800b0529) (w 0xce636782f5808a 0x2c004800d099d 0x10042ed43cd808a 0x240068458886f)) (q (w 0x1a72222c0450016 0xa74130444b80fa 0x11660ad853684c3 0x115a267c3d50721) (w 0x6c051445789d6 0x28e02282668037 0x394256426782c6 0xb4421082cf09cb)))) (q (q (q (w 0xb2402282f906b2 0x2426042c98862 0xd66022800b001a 0x130632783930cb9) (w 0x1a3c34844e987ce 0x13c60b283e289d7 0x108227ac3dd0845 0x13f61b484f987b6)) (q (w 0xeca285c21109e9 0xa7c131847f051a 0x7a2146c2a30532 0x68c2374299819e) (w 0xa2c19f446f810a 0x11ac18b830f0196 0xa5c14080f28a4f 0x32c144833e81e7))) (q (q (w 0xa060798317061e 0x181214bc1350381 0xc7c3184537873e 0x163a115c22b0c2a) (w 0x14ee32085f903ce 0x79c2c545438b82 0x151e2de863d0bea 0x10cc1f585430726)) (q (w 0x35c2f9454389d2 0x117a2a4c3ff0b72 0xf222a1c3e90a86 0x17021e4c0450012) (w 0xe6c2d9454d8506 0x18222a9c5c10b7a 0x18d22abc3970726 0xf0e2a483c307fe))))) (q (q (q (q (w 0x11421284e50841 0x156e03e80ba8a93 0xb3c16885430a91 0x157e20085ae8a87) (w 0x2ea2b0c049067d 0x158e18b830f0196 0x159e2f383930bc5 0x171a2b5c28504f5)) (q (w 0xfec2e2456f87f6 0x16e22b9c3eb07ce 0x171c1a9857787fe 0xfac1f385c50ae6) (w 0x3e438b810a8ae7 0xf9c1fe85c48217 0xa8c0b0458b87d6 0x166e074838b0712))) (q (q (w 0x16ca2dec5730b75 0xc8c2de45b3873e 0xf9c2e283e90b6a 0xbe416745bd87d6) (w 0xd9c1de85968c7b 0x12fc20083c30b5e 0x92416c82c3093a 0x1af41c583890b6e)) (q (w 0xd042e283e90b6a 0x10cc2b985bb0b7a 0x16fc21183f7051a 0xa0c1f383eb0b16) (w 0x157a146c3eb0b82 0xf9c2e28597041a 0xd942bb43bd87d6 0x171414680e9077a)))) (q (q (q (w 0x17042d983eb07ce 0xf9c2e2856f07d6 0x3a40c3428d87d6 0xf642a643bd81ce) (w 0x171c1ea82828787 0x171414685c107f6 0xfac2c585bf07ce 0x11b41e185968507)) (q (w 0x162c2df8429043a 0x171c20085af0506 0x17141ff85b907f6 0x11fa141c3eb07ce) (w 0x19fc13a83b3051e 0x83c106859707b6 0x16bc2e385b90506 0x171420083fb07fe))) (q (q (w 0xfac2c585bf07ce 0xa36072807e8507 0x165a04cc09900bd 0x17021e1c2050406) (w 0x15be2e1855f873a 0x15ce07480e10621 0x15de2d881af0af5 0x156a2c5c29d0711)) (q (w 0xf84214455b81be 0x26e04d818a8b67 0x16f614e823504f1 0x171e2f3840d0c69) (w 0x4f22d1c3a10b45 0x3421c413d82ba 0x10e6022800b0012 0x18e2342c3a10b31)))))) (q (q (q (q (q (w 0x18ea344c3fb080a 0x1a26344866507fe 0x156a22ec0e908b9 0x1a94187868b8196) (w 0x13941c5468f862e 0x6260228189071a 0x139602280a90769 0x232017c045005d)) (q (w 0x2361be83810512 0x1141b283670ded 0x114006859486fb 0xccc197804e8b2b) (w 0x2c40274333808a 0x1140e081c30266 0x2a602280a88d3b 0x12b2027c045009d))) (q (q (w 0x11404444ad808a 0x74602281d08113 0x8f20f2c04503c9 0x114006423d808a) (w 0x260228008801b 0x322005c0450015 0x11400140c9808a 0x1160df813c8007)) (q (w 0x13a09ec39d0c51 0x13a354c1e303c2 0x108a0edc1db03b2 0x4dc00546af87c2) (w 0x102c20485de826f 0x6bc0cf85ca8d9f 0x16040cd857c833f 0x7841e7419f833e)))) (q (q (q (w 0x86c35d8172835f 0x2c4138804e83c3 0x10a21e7c311061e 0xf841e446bb8416) (w 0x8440c246d787be 0x2c2734185823a 0xb52273c00d0012 0xe1e1b5809d070e)) (q (w 0x12be004800d095d 0x45c0d9818909bd 0x1b6e12d83908367 0x8a36ec2670719) (w 0x1b6c01840238426 0x8c0c5809b0dae 0x1b5e12d80348137 0xe4236dc35b017d))) (q (q (w 0xb3428941838306 0x26e08e818b0136 0x10a236fc0850af9 0x2c25746e387aa) (w 0x1b961ce865c895f 0x147e311851f0c21 0x146c2c182e50c29 0x4f431542e58a3e)) (q (w 0x19741ce86608a37 0x18ac1a486428a3f 0xfec1fe86588693 0x19741cd864e8dcf) (w 0x100c32b46ed8c1a 0x31c05d46f787f6 0x1bf61c985e6818f 0xed237bc6f70cc9))))) (q (q (q (q (w 0x17aa37fc16502ba 0x1bda385c4fb080e 0xe7432f46e78dce 0x195c1df865c8def) (w 0x83c00543c18782 0x4d407f470d841a 0x17ac20586568e23 0x1ec06347138a1e)) (q (w 0x31e37b866280f7 0x19662f6840b0cb1 0x196420384030bc9 0x19b633686728cb3) (w 0x19b42e9818f0bf5 0xba617486228cdb 0x179a311c0090029 0x8c412f4673873a))) (q (q (w 0x1c6620086608e2f 0x1a410a471b8bd2 0x17d41cd85f88e3b 0xf9417a439b8bde) (w 0x17d622582d48bdf 0xa7e004829f04c9 0x2ea328c6510cbd 0x32e18b80cb01c2)) (q (w 0xb7617782dd0b09 0x16162ee80950afd 0x32a196c32d009d 0xee2008c01104ee) (w 0x123c11440cb8266 0x1c7e00480ba8453 0xc3a082c1050b89 0x90e11982430516)))) (q (q (q (w 0x187235cc2f30d71 0x1c86321859105da 0x1ea08ec11d0315 0x38e187831501c6) (w 0x11ea09bc1370769 0xd3c167418b8542 0x1c961ca864e8e47 0xed2393c0b500bd)) (q (w 0x179a394c3dd0262 0xe54222472b8802 0x1cbe09b80608e5b 0x24222800b0185) (w 0x6540d5857c8187 0x1cc61ce85d0832b 0x7b42f847338ba6 0xbd428982948e6b))) (q (q (w 0x1cd639a85cc8e6f 0x1ce62fc81ed0ba1 0x164216ec2dd0979 0xb74315861d05be) (w 0x12f6200866485bb 0x176a1a4c3490cc5 0x1cee2f585e10646 0x190238ac4310e29)) (q (w 0x184239ec65d0646 0xb6e16d860105d2 0x2a174c0690a09 0x4ec0e445058e22) (w 0x1c4639e861a8c03 0x184031805f0bdd 0x41608285a88e7b 0x141628281190015))))))) (q (q (q (q (q (q (w 0xa7a39fc0b70391 0xa7e1b380b90476 0x1c442e885230b1d 0x170432086290c36) (w 0x182c1cb864c8e23 0x174c0f985fa872f 0x18fc237858c83e7 0x19362df86190bee)) (q (w 0x323a0c39f0c19 0x19723a1c35106aa 0x56c1c847418e82 0x76c0e2474582be) (w 0x91e14582468e8f 0x1d2600a83a90915 0x1d2e00680b7062d 0x15820f4c14b03d1))) (q (q (w 0x9cc0064561809a 0x1d360a2833284e7 0x49e00683c9024d 0xcb2130c26105a9) (w 0x1bfc053432d8652 0x16560048594814f 0x70a127c24f00c5 0xcfa001c1450006)) (q (w 0xccc19680d3050a 0x1a4c0a281c3062e 0x9bc027474f8172 0x1d46188830f0162) (w 0x71a0f9c1f30cc5 0x31401d43af875e 0xf3a062c0d90077 0xccc1e740d983a2)))) (q (q (q (w 0x82410385948ea7 0xd8c09c80088eab 0x2e43a786b30392 0x1d3c14680088d67) (w 0x1d5e13b84ec851b 0x12da3acc1db0d39 0x5740e144b7801a 0x7dc11481c28eb7)) (q (w 0x13b43a9422983ba 0x1d7605c80628ea7 0xbc617882ef0c29 0xc5a00dc0830035) (w 0x1342022c41f008a 0x83c386800d0012 0x18b420085dc883f 0x8141b384268ebf))) (q (q (w 0x1d861b08420884f 0x104620884010e75 0x1d8e10680c900c1 0x164c3b2c0f1003d) (w 0x17f432285d50c5a 0x1d36184874c8ecf 0xc5a3a9c2750ea5 0x1d3c02f4769850a)) (q (w 0xa3c187476b841e 0x1ee03d82c08edb 0x13b23b7c27508fd 0x10d426944ed84ea) (w 0x19c03283e289a7 0x1dce21784208ee3 0x15fa38ec0670e39 0x175c2e485dd0eca))))) (q (q (q (q (w 0xe742fc47658bc2 0x1704237858e8eeb 0x1dde320861b0bf2 0xc3c15084f10849) (w 0x13c605f832b085a 0x1b323bcc2a104f5 0x6a041c0970106 0x1c9c188401b810e)) (q (w 0x1a2c18b46cd89ba 0x1dc4213468b861e 0x1c9e3b6876e884f 0xf42311c00b0c45) (w 0x69c2be428f851e 0x5b40f041918322 0x69e38585ec82db 0x12c14280bb0621))) (q (q (w 0x2400685630ef2 0x394130831683c3 0x49e17d812701c2 0x1602130c4010acd) (w 0x18a22b1c18f0326 0xbfc2ab46258c4a 0x18f421885488aaf 0x130217cc2f905a2)) (q (w 0x1c74214426184c2 0x19dc0b584468a93 0x12a42438293043e 0x11c423b84730d86) (w 0x1cc29981f103de 0x3c404281a30a56 0x15ea039c1cd05b2 0xc4a0b5c5630332)))) (q (q (q (w 0x13aa0f7c37f0076 0x2ca0f8c0850326 0x16d42c18225090a 0x173430a86110be2) (w 0x179c1cf85d88167 0x8961f38260843f 0x3b41ba42618cd6 0xc9429940ed8696)) (q (w 0xaa41b94087810e 0xaa60b8866c8527 0xbe205fc353017d 0x8640b542f9869e) (w 0x4600884dc82d7 0x1a4a10cc2f30e45 0xd74269429f853e 0xc961ee87628627))) (q (q (w 0x11ba1a5c3610d1d 0xb242a1434f85da 0x26e1f0809a8593 0x21a061c00d0185) (w 0x1b4085408785b2 0x5be0b782288217 0xa32114c40f0821 0xb84346428d8172)) (q (w 0x5e0d1801685c3 0xeec37f82870b79 0x5841c882f502ba 0xd4c1ad842301d2) (w 0xdd61ea84310842 0x42204dc2110135 0x1cd405941098216 0x42e00584d08167)))))) (q (q (q (q (q (w 0x122a0d1c1a30af9 0xdfe004800d0016 0x42e004800d0215 0x14fa207c20309e9) (w 0x6e41fc44118802 0xf0c27a859687f3 0xf0e1b283670866 0x111e13b813b00bd)) (q (w 0x111c13d8013027d 0xcfc0e380d1051a 0xc5c14282210ac2 0x34603280b70622) (w 0x1fa223c01b02e5 0xa6622e81450532 0x1942237c561051d 0x83420f447187f6))) (q (q (w 0xa3c0df83b6883f 0xf6c33e83170ac2 0x11de1b2846d04ea 0x4e419282770775) (w 0x9dc3a5432587ba 0x83410783cc890b 0xd9c242876a879b 0xe4c29d448780ca)) (q (w 0x121a22fc45f0a8e 0x8ea243c0b70c02 0x121a11dc3250172 0x8ec1ac8325841e) (w 0x117c260448b88ee 0x11c623884c088bf 0x117e1f3845f0a99 0x13461b3820f0849)))) (q (q (q (w 0x4fa269c0b10391 0x1141dd44eb828a 0xf243788496808b 0xc2c0e244978146) (w 0xf44147869a89eb 0x117e1f5845e851f 0x8ec005870d090d 0x1d60da80748a57)) (q (w 0x1122238c3e708e1 0x42c24b83230a46 0x13441a083c3096e 0x109423b823b0916) (w 0xf9c238843303f6 0x1b9a085c45f04c2 0x122e08583c387ce 0x193a25bc3930e21))) (q (q (w 0xd0425b864907fa 0xf9c21981fb084a 0x108c1b2826700ea 0x10cc0fd8425084e) (w 0x117c130810b0916 0x32a03ac62507d6 0x53c147410b89ea 0x117e0e581c0884f)) (q (w 0x5a067c0cf011d 0x15ac188401785da 0x17d418b448b862e 0x13d63ad81c6896f) (w 0x1d2c09f82850e8d 0x19c03280b700be 0x5de0c981768a77 0xc601a803105a9))))) (q (q (q (q (w 0x34225bc2a1096d 0x121c3b8453f80ce 0x121e0338695041e 0x150e30c83fd0c3d) (w 0x82c25684b7024d 0xfdc3b08425041a 0xd841f382c9090e 0xb260fd8424824f)) (q (w 0x1d423881270449 0x194033848480eb 0x1d3c300805e824f 0xf3a1fbc127016e) (w 0x1d440304485865a 0x121e3498135025e 0x7c225bc4d303d1 0xca41e744d383a6))) (q (q (w 0xfec1ac4329809a 0x134c22444af895e 0xf3424b835909ce 0x8340f58597083e) (w 0x1b7c0bc43cd841e 0x5a40a8810100ee 0x5ac0d140778436 0x6fc0de80768203)) (q (w 0x4042a1831703d6 0x130c2628475089e 0xcb42a981d301ae 0x7bc1cd86ed0632) (w 0xa8414d83c106ee 0x108410783cd07b6 0x1c1417c820b06a6 0xd4c21882250e2a)))) (q (q (q (w 0x11c41f583e700ea 0xe04062831680ef 0xbfc1e682af0542 0x108438282f900ee) (w 0xd4c11287150862 0x11c41f583e700ea 0xe2c152838c80eb 0x316150858a80ef)) (q (w 0x35e1c682670711 0x42a080c39f0c0d 0x74419b80a90266 0xbd2085c3350d52) (w 0xe2c08c80fd0e7e 0x1cdc1ec84ae8233 0x1b7439b415184be 0x3241ec800a82d3))) (q (q (w 0x13740b480350193 0x5ae3a7807507ee 0xe341c4816307c9 0x1c006815082c7) (w 0x5463a7807507ee 0x5e6005803502d1 0x1d3c1fb8007001a 0x1cf411a81628347)) (q (w 0x121c0e081e90a0a 0x1d40b5830f0bde 0x34400180b10e9e 0xe2a0b5c3e707d6) (w 0x17bc0afc15b02be 0x11bc11081510382 0xfac068807502d6 0x4d4229415187ce))))))))) (q (q (q (q (q (q (q (q (w 0x68c0e085ef02c6 0x5440b5846f0442 0xf9c1f5874f01a2 0x44c1d3415180ea) (w 0x544349806300ee 0x9cc187406380ea 0x18c0b5c06900ce 0x42c237406382a2)) (q (w 0x3f403b410b8252 0x158411081c1027e 0xf9c1f580630216 0x18e0a8806900ea) (w 0x1d407ec0c5061d 0x149c12741bd82a2 0x19d4012802e837f 0xf9c3a781bf0026))) (q (q (w 0x95419c829b037a 0x1a4033807500c6 0x7a4282406382a2 0x137413880310d3a) (w 0x2c405b830f0d26 0x1b5c0b141518622 0x121c0e081e90a0a 0x2c405b81510bde)) (q (w 0x1a4c18883eb07ce 0x17d408d803082a3 0x54412e816b0542 0x46e349830f0622) (w 0x546006800b0061 0x5ae3a783f7000e 0xcfc11c8745027d 0x1cf436b8237050a)))) (q (q (q (w 0xa5c2f741bd8ac2 0x6f41f580d10442 0x149c08d846f02d6 0x1d403183e70e9e) (w 0x6f4374809e81a3 0x19c12e812905aa 0x1d3c237852701a2 0x1d4031811b07ce)) (q (w 0xcc01a838c80c7 0xf3c0ec87030067 0x18c349807509ba 0x68a04fc3e70dce) (w 0x27c03a83e708de 0x96433c40d18786 0x1d439e85270237 0xe9c12a802e82d7))) (q (q (w 0x44c0ed8289005f 0x1dc00980250256 0x27c068810b02d6 0x1d403183e70e9e) (w 0x18e0808652804b 0x2dc06b82350069 0xf9204fc30f0622 0x12b41c540d182ca)) (q (w 0x14fa080c0d702c2 0x9403a810107d6 0x7e4080410b87ce 0x9601280750216) (w 0xc3a085c7690911 0x1d4094827508de 0xc5c05c816a8257 0x31401283e70256))))) (q (q (q (q (w 0x1a7a095c02500ea 0x44c017416b87ae 0x149c140807500ee 0x961f3812b004a) (w 0x1362017c27502d5 0x158419f813f01a6 0x191416c862c81a7 0x42c349412b8c3e)) (q (w 0x63c0b6410b8172 0x9a42d485fd020a 0xfec29741058cba 0xf6423f4105820a) (w 0x1d3c0198277001a 0x23c146413f8202 0x4fc032812700be 0xca424283eb0092))) (q (q (w 0x23e01283e700ea 0xfdc0d1814d0a09 0x3fc0898104824f 0x2dc0e381cb0296) (w 0x7ac080820903f2 0x12141f58283024e 0x941f3807507e6 0xe9a047c08f0276)) (q (w 0x23c1e140ff822a 0xe2c06881c0811f 0xc3a068c0f901f6 0x9d41eb84ed065a) (w 0xf9c03a808f0dce 0xa9c1c44025804a 0x9403a808f8546 0x3ee004803281f3)))) (q (q (q (w 0xd2082c3550e86 0x4e41dd86c104ee 0x414373812787b2 0x941aa80d70202) (w 0x72209fc07501f2 0x2dc074814b89d6 0x1d407c80250bde 0x40436086d6829b)) (q (w 0x53403282e902be 0x3e4012807502c6 0x3a414c414d827e 0x8840e1416381ce) (w 0x58c01982770bfe 0xfac01280b701d2 0x58e0a6813f00ea 0x35c08086b30dad))) (q (q (w 0x1d40a6816306de 0x4fe09f80f9004a 0xeec186842709e9 0x1e00383d90272) (w 0x4d400384b701a1 0x346080800b0a0a 0x18040a6c3e50231 0x34403280b701d2)) (q (w 0x9403a83eb027e 0xb0c31440d181f2 0x3461f380d081f3 0x4fe186826f0e8d) (w 0x3241a881270209 0x1d41a8810101ae 0xb14003800a8193 0xdbc12d82cb0d66)))))) (q (q (q (q (q (w 0x324047810101ae 0x1d401283c307ce 0x194033814c800f 0x2dc03280750296) (w 0x326012800701d2 0x94411b828b0eb1 0x1d406880e90bfe 0x32413b8025000e)) (q (w 0x197c170860e820b 0x1d02093c62f0c8e 0xef2093c12707f6 0x33c22e414b836a) (w 0x39c082805f00fe 0x2dc06486010cf6 0x9400380d101d2 0x8dc12385fe819f))) (q (q (w 0x124c156410584ee 0x1834322814d8576 0x183a0b1c65d0c5a 0x18bc323865f029a) (w 0x17fc18c816307f6 0x1b0403f83b10102 0x47c01b810500be 0x1941a08389071a)) (q (w 0x180403a83e701ce 0x52c07480b70192 0xd8c06782db01a2 0x17e012800706aa) (w 0x8d42ff8319024d 0x33c02f824904be 0xf9c1aa80670682 0x1e012800706c6)))) (q (q (q (w 0x3ea012c15b0d81 0x1afc106870d001a 0x1c5403a83530862 0x9641c4405f800e) (w 0x16cc00640c987be 0x1d401980c90202 0xce41d340cf800e 0x1c1ef80770226)) (q (w 0x1de067800b00ea 0x34a067c20d0b65 0xf7c13a826d0d02 0x2e43498009062e) (w 0x1d400380cf001e 0x1c03a80cf00ee 0x9441c4400f80be 0xca02fc3e100c2))) (q (q (w 0xd9403a805f001a 0xdfa03bc007001e 0xe2a068c00d0e0e 0x344069c3e101fe) (w 0x3c03b836500ea 0xf8408c4077800e 0x1b02068c00b0e1a 0x2410680fb82be)) (q (w 0xd9403a80d100ee 0xa007c007001e 0xd9c1078003816e 0x1742007c007001e) (w 0xf641dd407782fa 0x31411a80d681ff 0x6dc0c4833a820b 0x97c06b4119822e))))) (q (q (q (q (w 0x49e1eb876e823f 0x1afa0a5c3d909a9 0x3400a414d86ca 0xd9c00641638012) (w 0x84408e416b86ca 0x5b61ef8548823b 0x122c18b82350711 0xbd20c4c42901c2)) (q (w 0x3243a5418f8df6 0xd941b3811e8193 0x122c025855a823f 0x181a0d1c68b04f6) (w 0xd620dbc6550752 0x5ac00481b18362 0xd4c220818f07c2 0xfa41b2836701a2))) (q (q (w 0x7ec3a6418f87da 0xa440ed81c0837b 0x47c0b5810502be 0xd4c158836706ee) (w 0x63c1f681bd03f6 0x34400681b0831f 0x42c067844109a2 0x6c61f486f307be)) (q (w 0x34400687490b29 0x182c1cf865a837b 0x33c00181bc837f 0xfa437983df0216) (w 0x1652001c1fb031e 0x6c20dec37f0746 0xe1f6818f0006 0xc3c05b80c50379)))) (q (q (q (w 0x33c1f483270d56 0x35a001c18f0006 0xc1b283670e2e 0x90c11980c8831f) (w 0xc0c780c9819e 0x4bc3a384408007 0xccc19783310612 0x63e106874c825f)) (q (w 0xbd208dc11b0019 0xbd20d8c36506ce 0x6c43a986e3041e 0xe00183d50476) (w 0x17a20dec4010ce5 0xf8426a41d18802 0x8c418182c083a7 0x38e082838901c6))) (q (q (w 0x16cc21082030881 0x384080410587c2 0xfb438941d98622 0x7620f7c00303d3) (w 0x1b92062c30f018a 0x6220dfc1bf0a1e 0x5b4080418980ce 0xfa40df416d8852)) (q (w 0x67e0cf83f4837f 0xd9c18380e3023d 0x7bc1ea800307d2 0x38e10282f48007) (w 0xcc427681050882 0x108437183e90666 0x31637180c507aa 0x133a001c1ef0006))))))) (q (q (q (q (q (q (w 0x1b8c070825f02c2 0xd4c355867f09ba 0xe0f78003064e 0xd40d1870d0e01) (w 0x37c12e825b0112 0x1ae4355821900fa 0xcc407e407d86c2 0xfa434a86f305ea)) (q (w 0x34207ec361019e 0x27e188809f016e 0xf7c08d808902d1 0x83c05b8144820b) (w 0x42c04f8333020a 0x33c06480fd07be 0x1f6001807d06c2 0xd840c481010e01))) (q (q (w 0x27c12e8388813f 0xe8c303409f8006 0x196a064c6e507fa 0x1ab41f680c90da2) (w 0xfa418881e101be 0xf7c03e800306c2 0x6fa04fc09f07c2 0x1f603e809f0662)) (q (w 0x33c3a9869505e9 0x1ea04fc3d506c2 0x1ae435582f301ca 0x4412180c5064e) (w 0xc1b086e3013e 0xfa4335400380fa 0x4d438681c08023 0xe8c302407b8016)))) (q (q (q (w 0xfa41cb8003072a 0xc942ca40038006 0x99403d806080fb 0x8dc0ad813e80f7) (w 0x27e11f82510722 0x42428280fb00c1 0x1ea026c441009a 0x27c026827b03b6)) (q (w 0xc1f484230882 0xfb4106836706ca 0x1361f883e90cd6 0x2403dc00b0639) (w 0xd94026809f82d6 0x94411b404d86ce 0x18636980608193 0xfb407dc1bd0dc9))) (q (q (w 0x9f41b9404d809a 0x4bc21140fd84fe 0xcc438983e9041a 0x5ac03d4109809a) (w 0x4261b383650212 0x424004818f0e25 0x134198836506ce 0xd9404f83e90796)) (q (w 0x13541be404d86ce 0x169c33583e107d2 0x13432d837d0742 0x66400f404d87d2) (w 0x33c082401f81e2 0xfb4379818b0cd6 0xc3c1888693016e 0x1b92026c04d07d2))))) (q (q (q (q (w 0x194a026c04d0662 0x3c61fe809f873a 0xff4330404d809a 0x19541f683e9020b) (w 0x157a026c3e9009a 0x46e1fa8109832a 0x122a026c04d03d1 0x17a208fc29d046a)) (q (w 0xfc42ce412f8816 0xc35582fd0582 0x4d60268353064e 0xde41bd84350075) (w 0x4d423d8067055e 0xd4c17e86ab061e 0xee001804d064e 0x16b42db801f0b61))) (q (q (w 0x111200fc5bb0af6 0x54267804d8732 0x5ac0518009006a 0xfa411d852b06fa) (w 0xfb41b383650076 0x32613b80c8802b 0x28209ac15f0775 0xafc030807f0b56)) (q (w 0x12414781368143 0x1d9a010c021052a 0x19bc00f876509ae 0x59c08a81ba803f) (w 0x1adc00f82030446 0x46c25a84b908e6 0x52408e871b05c6 0x13c3948131029e)))) (q (q (q (w 0x84045807901ba 0x9c405082c10102 0xd841f48135061a 0x541f6836706ca) (w 0xec1ea81b10192 0x5600883f10006 0x11fc1e882770e5d 0xc1a00fc04b0092)) (q (w 0x42010c03b07ba 0x2c0048035099e 0x54010816b0146 0x4601d836506ce) (w 0x5601d80c50cd5 0x2ea008c01107d2 0xc72010c0650476 0x12e2ca800b001a))) (q (q (w 0x19ac1ea80610361 0xc01d8011047e 0x1861f4801507d2 0x1c6a03cc15f0769) (w 0x51c0b38115035a 0x40403c83d10292 0x8ec1ee83ed0cd6 0xfa41b283670012)) (q (w 0xc00882410076 0xe1f4801500c2 0x1941ee801f0041 0x5603d85948023) (w 0x5407086e30cd5 0x19fc26e801107d2 0xd4c35583ed064e 0x19aa008c03b0006)))))) (q (q (q (q (q (w 0x1c7c1ee84290202 0x44057829f016a 0xc9c1f486ab0cfe 0xe01d800306a6) (w 0x46092806d02cd 0x10a200ac1a907e9 0x47c18b401f841e 0xee069866a8043)) (q (w 0x442030c3a30c11 0x18a42fc80f90dd6 0xe3c124839d0c82 0x34402f86c102b6) (w 0xd9c1b283410abe 0xec00183610cce 0x169a01dc20d07c2 0x196c1d083e109aa))) (q (q (w 0x179a01dc03b00db 0xe7403cc6530816 0x1952045c03b00f7 0xec04580a1825e) (w 0xfbc220403b8cd6 0x22e1f0820d0846 0x22c050803b00f6 0x2ca01dc66b0076)) (q (w 0x1772045c3e10b56 0x1632050c5e105b2 0x14b427785bf00e6 0x189c2f285f70aca) (w 0x22c2ed40af8c7e 0x102c0e986848117 0x1d41f5808b015e 0xc01d800f06c2)))) (q (q (q (w 0xc01d800f00f2 0x1640ea84548077 0x22e19180ef01da 0x186c01b83ab0b3d) (w 0xde001803b0c3a 0x194a057c3fd0e81 0xe3a057c0af036e 0x144c057805f004a)) (q (w 0x12cc36182c30492 0xd8433382030682 0xc01d84c707c2 0x19ec008819c804b) (w 0x2e40ad8159030a 0x344069805f0d82 0xd9401284e1031a 0xec10183e106ce))) (q (q (w 0x41432a4011806e 0xec2638011004b 0xb0c12480d68023 0xd941a084b30d86) (w 0x4403d403786ce 0x19ac1b0851b00da 0x1d421984b08023 0x46001803b0022)) (q (w 0x168201dc19b02f9 0x35c0a582490586 0xd9c1b283410756 0x4400183610cce) (w 0x1da02fc4b30d86 0x43439c85d10336 0x3e412484cf0b4a 0x1b0c02f85f90bce))))) (q (q (q (q (w 0x8ec1a084b30d06 0xc1b0866707ba 0xfbc00a405f8022 0xd84333805f0296) (w 0x180a00ac0110006 0x4400a865b0296 0x11040808004802b 0x441b38365002a)) (q (w 0xf1411440158cd6 0xdcc07e806f0116 0x1cec077824501da 0x1ac42f085e70bd6) (w 0x1b620085d480bf 0xda03bc42f081d 0xde00183610cce 0xdc1fa814b01e9))) (q (q (w 0x4400183610cce 0x4f400883dd0b56 0x8ec0e8403786c2 0x5403b80370cc2) (w 0x4411d82610022 0xde1cc864e802b 0x40203bc3990bc5 0xc03a836706ca)) (q (w 0x10ac200861e80f7 0x1ec002823b0bb6 0xc00a80750022 0xd9c1b280d68117) (w 0x5f2057c00300ea 0x128c24180b38d8a 0x65c05782490586 0x17ac2ea85a903da)))) (q (q (q (w 0xd841a0862d0bfa 0x10ac21983dd0476 0x1d40a5807b000a 0x2be00880150006) (w 0x12fc253829300bd 0xb0c24e849f0d4e 0x177439d80d70492 0x14342a785e70bae)) (q (w 0x10ac04584010bc2 0x1d403d80050866 0x54c008823b002a 0xd041b0836506ce) (w 0x16aa02fc0af0006 0x2be001807507ba 0x17c05084010255 0x14215808b015e))) (q (q (w 0x8ec00a807500f6 0x461b080030022 0x24005831d06f9 0x441b3836502d6) (w 0x17e205848c802b 0x1d400784cf0872 0x240058035002a 0xd9c008816b0146)) (q (w 0x402008c00306ca 0x442d9806500d2 0x10dc30f40158cd6 0x3cc1808262806b) (w 0x95c182407b88d6 0xe7c305408b85a2 0x2be22084248143 0x16cc108820302d9)))))))) (q (q (q (q (q (q (q (w 0x44007806507c2 0x56001801500ea 0x196a032c39d0141 0x12a030c06500c2) (w 0x47c03d404b87be 0x5402580b7062e 0x10a41ef810b0006 0xce2032c0610022)) (q (w 0x1941078061002a 0x83c386816280f7 0xf7c004804a816b 0x194107801500f6) (w 0x110c04b80928097 0xb1c28e406580b2 0x1642016c02d0052 0x15b429a84f700e6))) (q (q (w 0xc30e85fb0c86 0xfbc2e140738bd2 0x12c1ce862b00e6 0x17a025c04b00f2) (w 0x10e40058009001a 0x109435f81fb040a 0x54008804b085e 0x7c2ca400b8cd6)) (q (w 0xf8c35d404b87c6 0x1ce21782c880bf 0x5fc34880970031 0xe941e382b308c6) (w 0x6605e84bf0d4e 0x1e62e5824d0b01 0x403280970a2d 0x1b92000c04308aa)))) (q (q (q (w 0x2c01280f10016 0xbc27680448017 0x83c21082f504ea 0xeda012c6e307aa) (w 0x19f406c84170266 0x94335402f84ea 0x10e008800b002a 0xbe1ed802f0841)) (q (w 0x82c23683f7092d 0x87400f404582f6 0x7e0178595041e 0x192a017c0eb0889) (w 0x19600580110dc6 0xfd425986830d8d 0x17342ed85f10336 0xc33386710006))) (q (q (w 0x1ee00887730086 0x138425986830165 0x443b987750336 0x1ec03281eb0e62) (w 0xf5433540658cd6 0xbd2032c00b00ca 0x1ee37183d50426 0x4400a80b38cd6)) (q (w 0x19609e800b00ca 0x13b41dd84590715 0x1941ed804304ea 0x1722032c66b0016) (w 0x1a0c22d817d0802 0x2ee33783f50966 0x1a9c341844f0031 0x12d425984bb00b6))))) (q (q (q (q (w 0x1cec2e486cb0336 0x178426d854f0bd6 0x1a0c01d806c8033 0x5c400c819f0966) (w 0xe2c03c810d0176 0x7ac10280350ebe 0x4437183d505ea 0x10c0058667002a)) (q (w 0x2cc335800300ca 0x6600580150022 0xd637183d501c5 0x9d41ed87270251) (w 0x4400580650032 0x111c15c40198cd6 0x1b1a01dc6a708e6 0x1b24117405b88fa))) (q (q (w 0x115436684430226 0x41c081801b0632 0xe940d085a70076 0x1a9c2b6853509ee) (w 0x734239817302ea 0x734043805b0106 0x174c2fd862b0552 0xc5c13583ef0b86)) (q (w 0xf542f480030c3a 0x1b8c2ca80e103d6 0x5438c803500f6 0x9842f486430cce) (w 0x10c00880030032 0x954050401b8016 0xeec32d84590722 0xf5400d827509da)))) (q (q (q (w 0x2c021801904c2 0xf2404486a48017 0x193434b87768033 0x12d425c84810d6e) (w 0x77c1e98073033e 0x1ab4048826b0006 0x4b408f82cf05ae 0xc4418b8419038a)) (q (w 0xf8c00c80b7084a 0x4400a800b0e02 0xc5c08f86ad013a 0x1c041f18019016e) (w 0x6e00580150022 0x83c386800d0061 0x4c2b0853a8063 0x6405b848b0622))) (q (q (w 0xc43808003015e 0x2c00880150216 0x1c0400d801387c6 0x54008810b0062) (w 0x240a840198016 0x37c20a83108037 0x109400d825b0d5a 0x2c380801107c6)) (q (w 0x102c0314031802a 0x68c3528257043e 0x441f180190062 0xc600a800b0e02) (w 0x39407080210d49 0x8401887128043 0x4400580150036 0xc1416840198032)))))) (q (q (q (q (q (w 0x1b8c1ea80e50d7a 0x54005801b0006 0x6633580190022 0xbc42c182eb0b11) (w 0x105415087608037 0x50c2258693062e 0x9741ef83888043 0x66335800b0032)) (q (w 0x96c2ca80b70915 0x94c305403184ba 0xc40258035873e 0xeb2018c65b003e) (w 0xd3c09684670902 0x9ac20c85c3038a 0xc5c18881df0b22 0x1a5405b84d107a6))) (q (q (w 0x17ec001861d041e 0x165201dc09100e6 0xc4352803b0042 0x7c32a865b077e) (w 0x190c00580150022 0x6408280218032 0x1f2018c0190caa 0x54001803108ee)) (q (w 0x4a010c0210032 0x4e00886f3002a 0x17c011c3870045 0x19aa018c6bb0b2a) (w 0x1aec00f803107be 0x7c0228012803f 0x54010800b0032 0xf7c33440138022)))) (q (q (q (w 0x4401086bb0026 0x195409780138032 0x95c050401f8032 0x196c37180e50d4a) (w 0x54008866b0b2a 0x8600f80190016 0x8413a80350695 0x4c005801f0cb6)) (q (w 0x4e1f3800b8032 0xf7c04480a30719 0x3c00987128033 0x49a00fc0030016) (w 0x1ec13a81290eda 0x11bc22c83b48043 0x1bd41c583110ac2 0x108421980130042))) (q (q (w 0x1d400f86e307aa 0x2c00780150022 0x33c389400b8006 0x19ac005842d06a6) (w 0xd4c10684248023 0x13c2009c0110016 0x2c1a980bf07c2 0x7e1f08420802b)) (q (w 0x7c00a87250cc1 0x4600583530022 0x4600880130a1d 0xd4c05f81650849) (w 0x10b437240138016 0xe7405a40158016 0xd4c0a684250022 0xcac2b9401f8016))))) (q (q (q (q (w 0x2c1a984250063 0x53400f81e0806b 0x2c05f801106a6 0x1a6405f401f806a) (w 0x1cb400583530656 0x1b9400f80350022 0x5604f83fd002a 0x41200fc14d0cd5)) (q (w 0x5432a800b085a 0x134401a87128077 0x5400885950076 0x4401d801e8023) (w 0x34004802e8023 0x8ec012852b064a 0x3ec00ac00b06a6 0x7e008800b085a))) (q (q (w 0x9601b840100ed 0x1d72017c00d0c45 0x1a7c24283170eae 0x9d41ed800b06a6) (w 0x2c1a98020806b 0x11b410a866b00d2 0x7c0338069006a 0x440058435085a)) (q (w 0xc6018800a803f 0x4c1ea8425009a 0xbc0058353017e 0xd4c00984250062) (w 0x5600a80138016 0x2c1a986ef0049 0x4400f8013002a 0x1bbc0098724804b)))) (q (q (q (w 0x2c1a98011003e 0x4c00a872a8027 0x13e4008801f004a 0x440058353003e) (w 0x4411d807c8027 0x2c216871b0026 0x1bbc33540138026 0x4c00583530022)) (q (w 0x19c01082148027 0x1a421084350852 0x2c1ed80bf06a6 0x19ac0088013006a) (w 0xdd41f387128023 0x440018075001e 0xf9c25e40038016 0xe02003c0070bda))) (q (q (w 0xdba005c29b054e 0x39c008c36d0006 0x191418d861e8027 0x15d200ac22b0c72) (w 0xfe200fc55d0006 0xb4a010c43d05fe 0xb3c04780d701ce 0xbe17d802584ae)) (q (w 0xc616680e701ad 0xd6024813309c9 0x30c006800902f1 0x36019870e8013) (w 0x13e2019c2130011 0x126a01bc00906b6 0xee04a86910942 0x18d2021c4350961))))))) (q (q (q (q (q (q (w 0x22c16a4045873a 0x1360fc80088097 0x16e1eb83d90011 0x1c8202fc08f01ad) (w 0xbbc30d401b8036 0xc416740638b1e 0xc6167835705a6 0x702032c13b038d)) (q (w 0xdac004406983ba 0x83c106800880db 0x704070821680e7 0xa1c13c4075838e) (w 0x75a03bc3b50776 0xa841dc407987ae 0xd74004407b876a 0x20e153801080fb))) (q (q (w 0x2203ec35b00f9 0x21e27e850b0df2 0x22044c43b0835 0x11a045c425040a) (w 0x103431940478866 0x3204ac6cf0bca 0x44c351407f80fe 0x27e2048638813b)) (q (w 0x195a046c0db0119 0x27e1f38509013e 0x27e04f80030785 0xce2050c0e90201) (w 0x69a051c00907ae 0x52c05140af8822 0x108c1ee807c8147 0xda059c431084a)))) (q (q (q (w 0x10c4059820f041a 0x17cc0f38586806f 0x19141a1862c8167 0x2e400640b58c72) (w 0x1e0018006801b 0x196205cc07d0849 0x4642cc40bb8006 0x179c37e83a10bc6)) (q (w 0x20403f40bd8b92 0x206203867280ff 0x2fe33983e70bd1 0x2bc061c0030a01) (w 0x2ec04a40c58bd6 0x2ee05f80c4812b 0xc7c2ef800305cd 0x176a05fc3e70bd6))) (q (q (w 0x87a05fc0bf07d2 0xaa064c567005e 0x5dc07b84610246 0x145c04980a500d6) (w 0x1b0c15a84790302 0x1b5424884990d06 0x14342d780850326 0x2fc2b383850a9e)) (q (w 0x3242ee82df0b0a 0xfac1f485db0afe 0x7fc004402b817a 0x1f4210406b83fa) (w 0x1b61b4806c8127 0x27a05cc6af0171 0x155c29b4037806e 0xdc17f80030b8e))))) (q (q (q (q (w 0xdc1ba809e806f 0x2f62188422806f 0x2f4218859b0841 0x1084106807c817b) (w 0x30c27440bf8846 0x2f621880bf017a 0x13a2061c4310849 0x27c00183750a02)) (q (w 0xcf414582628193 0xabc0058379019a 0x32410784ad0012 0x30c0b283e907ce) (w 0x2f401b84310006 0x1f41ee809e8017 0x2e05e800b0187 0x27a046c0670119))) (q (q (w 0x594046800907b6 0x2f401b8431084a 0x2e05e80c30016 0xaa01bc3e9001d) (w 0x10cc0ab408d8802 0x30e0078688817b 0x70410482070011 0x30e06184fa8193)) (q (w 0x2be344800f015d 0x24a047c08f0141 0x1602049c4230406 0x1992050c1ab034a) (w 0x1c31d83e707fe 0x31e063800787d2 0x115a066c3a10ad1 0xe742b440cf8726)))) (q (q (q (w 0x34e1cf856881a3 0x15c200fc3ff003d 0x3442b6801f07ce 0x35e1cf8550803f) (w 0x36606883e70ad9 0x35e2b4802501ad 0x35c17d80d30aa1 0x1502069c0d10ada)) (q (w 0x15c400f831f08a2 0x35e069855901b2 0x73c0fa81f10a81 0x35c2ae800f0a9e) (w 0x7c068856d0aaa 0x34c2ac80d90ae2 0x3e068856d07d2 0x15b400781190a95))) (q (q (w 0xa0c066854501a2 0x10406780d10ada 0x14c01f8055007a 0x16e2007c56900a2) (w 0xfac2e2401f87d6 0xf9c1f480ae807b 0x14042068638807f 0x1461c985308083)) (q (w 0x14a41cf80250a29 0x14c2012c53100a2 0xbec28a8051873e 0xd3c27f4025804a) (w 0xfa428c84650052 0x14c1f5850680a7 0xfec29c40538a4a 0x14c00583e70a7a)))))) (q (q (q (q (q (w 0x146436c84fe80a7 0xfac290850707d2 0x1244292803f0006 0x21416f80a4807f) (w 0xe0c28c84ff0322 0xbfc1f485030a0e 0x144401f802107d6 0x9c014846500a6)) (q (w 0x14428a80250a3a 0xb416f84fe8043 0x147401086c30a32 0x14d2010c3e9004a) (w 0x862988021073a 0x1152012c0410189 0x8402c4027801e 0x840374029801e))) (q (q (w 0x5e0078016805b 0x6010800f0001 0x3e010800f0d0d 0xd241a180030c6d) (w 0xca010c6430c56 0x79404440338422 0x1bbc0478004807f 0x2c05986308083)) (q (w 0x14ca028c3fb000e 0xef40414053810a 0x10cc0238705010e 0x27c34480250016) (w 0x14c0c985cf07ce 0xf9c31c80510372 0x18e41fd8006804b 0x89c24781c2808f)))) (q (q (q (w 0x6e4023843303f6 0x15600580c280a7 0x72c0e7802b00a6 0xf9c31c8051004a) (w 0xf9c0234025856e 0x9417686310016 0x184a00fc587003e 0x5200fc01f07d2)) (q (w 0x18e41f4801f00aa 0x168c31a401f87ce 0xdc1ff801f803e 0x4c0c34025811a) (w 0x1914291803c8027 0x4c21240378016 0x6d405e820107be 0xfac2e287090bfa))) (q (q (w 0x18b42c980370baa 0xbc00a861f016a 0x2c322800307d2 0x1c2431640138e82) (w 0xbc00a861f016a 0x2c322800307d2 0x4c21985fd0e82 0x13041f585930b8a)) (q (w 0x2e1f383e9015e 0x4e12e818305a9 0x1b200ac0230011 0x9400540238136) (w 0xfcc01282688017 0x4e400440258e66 0x7c0228636805f 0x10c1898018803f))))) (q (q (q (q (w 0x13200cc4350126 0x1ac26f403783ee 0x22a01ec11700f2 0x10e21784c70d7e) (w 0x322022c4c700d9 0xee41da80750542 0x1c3314047814e 0xae01585e8800f)) (q (w 0x10a026c003003d 0x2c28f4043808a 0x1141fd80c6808b 0xffc28f40458006) (w 0x1160058045003e 0x19aa028c00b0c2d 0x8d403b40538016 0x5840ae84cf01fe))) (q (q (w 0xc37780e900fa 0x6e005801a8007 0x170a02ac00b0b21 0x2c30e40598016) (w 0x1b6005862a80d7 0x174a037c00b0cb5 0x2c32a40758016 0x1e6005843e80ef)) (q (w 0x13da03ec00b0bf5 0x2c32140878016 0x22e005856e8113 0x7ca046c00b05b9) (w 0x2c3aa408f8016 0x18600580608127 0x82025c00b0095 0xc5c00f400b8016)))) (q (q (q (w 0x26e05085768043 0x1ba04fc4ab00d5 0x74007406380c6 0x76138801e801f) (w 0x7a050c277003d 0x9d400f40a586be 0x2ce195801e815f 0x7a05ac351003d)) (q (w 0xd8c00f40bd86aa 0x31619a801e8187 0x7a05bc0b7003d 0x2b400f40b18162) (w 0x326185801e815b 0x7a066c337003d 0xc4400f400d801a 0x346187801e819f))) (q (q (w 0x1200fc315003d 0xf5421686db0006 0x10a42d980148007 0x2e2002c0230d42) (w 0x8c0094015885a 0x22009c03307be 0xd3a011c0c3014a 0x22402a804b0122)) (q (w 0x4c0024033856e 0x2241b8807c800b 0x12e0c980548027 0xaea006c00d019d) (w 0x2cc06840a58632 0x34e20180768173 0x1d206bc0b1003d 0x7406840d98212)))))))))) (q (q (q (w 0x10e021805281b7 0x364084804b00b1 0xecc00e804e8097 0xdc064874681b3) (w 0x1ee03d81330196 0x2fa064c0af01a1 0x192039c07307be 0x1aa4027800d0162)) (q (w 0x2cc05c801d0142 0x7605480d8801b 0x33a05cc4070175 0xf5c05dc009016e) (w 0xd400640bf87b2 0x22006c0b3017e 0xf641eb80bf017a 0x78c05884f48197))) (w 0x2d401a801d0012 0x2cc00680cb017a 0x1b 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31243054233247672175441756324571937805213538418692),(1,1148557008972865761),(2,140203236450487),(3,17046683768),(4,13825851550),(5,123159664590943),(6,9335110974218159218778),(7,3136257265096450080786),(8,1008928926440472734),(9,871577494586896340705740496921),(10,1148557008704381118),(11,462835199969628904653715635878186010746884),(12,140203236532417),(13,15034122329),(14,9335124487212507562074),(15,120959836307546),(16,122059347935322),(17,122609976328282),(18,1490998),(19,1747438439814627332),(20,213860246470686),(21,12483231802),(22,279803768318201326599764410372),(23,1058459174680486046),(24,1040455223477985478),(25,5679646685028654785520090867048501),(26,1139541563380555949),(27,113262651236539),(28,12027736546106405347394),(29,314464276287901626867183443993),(30,8671010164367865340073),(31,9335115474518916300993),(32,140754603040999),(33,140204712845505),(34,252),(35,76775497467183221668536490),(37,12215287865),(38,2089050),(39,13691617436),(40,168),(41,230),(42,983064),(44,12080578612),(45,131407411994782),(46,3449143),(47,127008559906974),(48,200),(49,14227996761),(50,1058449279075770522),(52,1139516821349032106),(53,14228062292),(54,14362280022),(55,983152),(56,11437553318590417379366),(57,9445881510652963971259),(58,12214796342),(59,15704457322),(60,141304291655872),(61,4787230565080937023368633322389594),(62,12885884992),(63,873787398487719957),(64,12483289209),(65,1076483471210889374),(67,983045),(68,15033368672),(69,1474612),(70,14363033689),(71,1144019870683168831),(73,927846539149631608),(74,1917114),(76,968380583385489559),(77,105565196853305),(78,1040449724912836771),(79,1736788),(80,129206240960602),(81,1058472919515340958),(82,1531345375247114260),(83,1062978717293699247),(84,139104127639708),(86,87421711769690),(87,129206509461594),(88,102814874558554),(89,139103322218586),(91,102815008776282),(92,1523839),(93,8191345273907310870618),(94,123710024704090),(95,72241988732142311156703322),(96,12617996332616766644249),(97,122609976205402),(98,139103053652058),(99,2080894),(100,1058467972988395610),(102,139103053258842),(103,122060555894874),(105,15704514680),(107,990902981246558298),(109,1058467972988379226),(119,106389051217824416216391709),(160,96725429056287803458363437),(170,11806208974138999431207),(183,77380587516749996168175785),(214,1376377),(215,1139539911093215405),(217,127006546518185),(286,139103322218668),(341,106389641527148872808988749),(370,123159665344601),(419,3187015),(466,1531277205526192205),(471,8744815148463807750298),(549,12215083159),(550,11363464596172608692259),(551,3547457),(552,314464578630037007611051024409),(558,122608164495519),(559,104466155388989),(564,3449113),(569,3416373),(570,3449141),(586,3449173),(591,3449175),(596,3514721),(625,12618144956902162472982),(700,1040453574143320214),(784,93696436884974090198638617),(851,3416405),(852,139101912670395),(858,9371950397727291392174),(859,3514649),(876,12544222869319833788441),(880,28413003779748014686920729),(891,17046683769),(900,240188780772717486579781115929),(954,12885893184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x2d61ce84030ca5 0x100c00340cb8dee 0x32e065807701a3 0x32c202800d00a5) (w 0xc2006c0c70172 0xc617b805304ae 0x13cc1d180170b1d 0x11cc35381210c82)) (q (w 0xe7425c86b7096a 0x26c1fa808b0eea 0xfbc028809f0036 0x6e006801787da) (w 0xaaa04dc0c701a6 0x9e07780270642 0x2c420d83af01ad 0xd400e80cd03c6))) (q (q (w 0x27e20284070056 0x1e404d801b07a6 0x15205cc00d018e 0x4cc02340cb8db2) (w 0x31405486a9009e 0x27c01580bf019a 0x31c1a08345080e 0x6c006808900f2)) (q (w 0x31400f40478136 0x70c0e486a90762 0xf5c00480b701b3 0xac202809f07b2) (w 0x11c20e840703d6 0x2e40068079018e 0x36205cc01b0136 0x16c1eb80b70126)))) (q (q (q (w 0x36601180328127 0x113435a83b108bd 0xc6400080bf003e 0xb401483730496) (w 0x16c05b80d507b2 0xb0c24a83a501de 0x9c02e807500e2 0xfbc02c804b0282)) (q (w 0x23c23a84cd089e 0x132424f806d0126 0x101c0158079013e 0xb9404d80c7080a) (w 0x2e426584a9010e 0x22403783ed00d6 0x34023801b00fa 0xaf4032807e8003))) (q (q (w 0xe400781cb045a 0x402b810f02aa 0x1c416180b7070a 0xd1c03a809700ba) (w 0x1640258141004e 0x11d4266844f07de 0x138c0488093011e 0xe7c20284070056)) (q (w 0x12a402380ef092a 0xb94036806b0996 0x1e404f805b07da 0x2e4264849f0136) (w 0x21c03e808900de 0x36400680c70036 0x11a4202809f07b2 0xfbc05c80590992))))) (q (q (q (q (w 0x3403e8079018e 0x26c1f6801b00d6 0x3606280da8003 0x152000c00100a5) (w 0x334027400f8182 0x4200dc00d019e 0x1cc00a401188ba 0x40018095085a)) (q (w 0x5600b800380a6 0x13404486a70195 0x1b4005800e802f 0xd04009400f80ea) (w 0x1f400780550066 0x134044806b0636 0x2c3848054801f 0x1294007800500da))) (q (q (w 0x1f400b8467093a 0x134044806b0636 0x541f683ef0116 0x602980010006) (w 0x18a42c781f50075 0xe32f85d10bce 0x33c01f80ad0151 0x28c002c0bd001a)) (q (w 0x2a2005c00100a2 0x7e420d81c30156 0xc006c00103ba 0x194c00580510146) (w 0x421d865f0806 0xe7403083ef0096 0x1600280008007 0x18a42e084510b1d)))) (q (q (q (w 0xfbc012839d0c36 0xfb400180b30632 0x6cc0d640038dee 0xe02980030002) (w 0xba005c03100c1 0x2c001400f801a 0xe741f680628007 0x8f400740038006)) (q (w 0x10ec01b81af00d2 0x4cc03d400b8002 0x33406280a9009e 0x2bc004400f8002) (w 0x2a40b7800d01ae 0x2600780010826 0x35c00d80af0021 0x40ee80490162))) (q (q (w 0x4606480ba801b 0x20c00680350039 0x29c008802308ba 0x774202800f0012) (w 0x20400180098002 0x26405080208007 0x2742bc80a30896 0x14400180b4801b)) (q (w 0x3e01e80528007 0x3412b80c300bd 0xe00186f6801b 0x46000842f0081) (w 0x13400884090ca5 0xe0298003073a 0x1c202800d00c1 0x400780530006)))))) (q (q (q (w 0xc068400d80a2 0x10c001800d00ee 0x294002400d8002 0x11f437086a7069a) (w 0x2c015862103ea 0x23404280a300ce 0x3403683ed00d6 0x12c0008019000e)) (q (w 0x1541f7805900ea 0x64003806101a6 0x40d980030002 0x101c004802a8003) (w 0x4400180070006 0x102402640018002 0x1dc0018403000e 0x14402980030002))) (w 0x8a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  intro h50 h52 h58 h59 h61 h64 h76 h114 h120 h122 h123 h125
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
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
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1567,(R u61 (R u57 Z3112 57) 61),Z4103⟩,⟨Z421,(R u70 Z1935 70),Z3578,Z421⟩,⟨Z845,(R Z2272 u76 76),(R Z3944 u76 76),Z845⟩,⟨(R (R Z1346 u25 25) u59 59),Z2486,(R Z4019 u76 76),(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1624,(R (R Z3258 u123 123) u125 125),Z4122⟩,⟨(R Z525 u76 76),(R u71 Z2000 71),Z3722,(R Z525 u76 76)⟩,⟨Z951,Z2340,Z3961,Z951⟩,⟨Z1386,(R u52 (R u50 Z2660 50) 52),Z4038,Z1386⟩⟩,⟨⟨(R u6 Z257 6),Z1730,(R Z3316 u120 120),(R Z4143 u120 120)⟩,⟨(R u6 Z650 6),(R Z2165 u105 105),Z3875,(R u6 Z650 6)⟩,⟨(R u6 Z1069 6),Z2382,(R Z3979 u76 76),(R u6 Z1069 6)⟩,⟨(R (R Z1476 u89 89) u125 125),(R u50 Z2758 50),(R Z4059 u120 120),(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z309 71),Z1795,Z3385,Z4165⟩,⟨(R u71 Z726 71),Z2228,Z3916,(R u71 Z726 71)⟩,⟨(R u71 Z1153 71),Z2420,Z4003,(R u71 Z1153 71)⟩,⟨Z1516,Z2850,Z4082,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1572,(R u61 (R u57 Z3122 57) 61),(R Z4109 u120 120)⟩,⟨Z442,(R u70 Z1946 70),Z3619,Z442⟩,⟨(R Z896 u114 114),Z2306,Z3948,(R Z896 u114 114)⟩,⟨(R (R Z1372 u89 89) u123 123),(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z4024 u76 76),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1637,(R (R Z3263 u123 123) u125 125),(R Z4128 u120 120)⟩,⟨Z553,Z2019,Z3762,Z553⟩,⟨(R Z1002 u116 116),Z2357,Z3967,(R Z1002 u116 116)⟩,⟨Z1390,(R u52 Z2664 52),Z4046,Z1390⟩⟩,⟨⟨(R u70 Z277 70),Z1746,Z3321,Z4153⟩,⟨(R u70 Z667 70),(R Z2195 u59 59),Z3883,(R u70 Z667 70)⟩,⟨(R u70 Z1099 70),Z2388,Z3984,(R u70 Z1099 70)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2787,Z4063,(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1851 u116 116),Z3434,(R u71 Z313 71)⟩,⟨(R u71 Z732 71),Z2234,Z3924,(R u71 Z732 71)⟩,⟨Z1163,Z2425,(R Z4007 u120 120),Z1163⟩,⟨Z1533,(R u122 (R u121 Z2975 121) 122),Z4087,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1578,(R (R Z3184 u58 58) u64 64),Z4113⟩,⟨Z474,Z1952,Z3707,Z474⟩,⟨Z921,(R (R Z2325 u105 105) u125 125),Z3953,Z921⟩,⟨Z1377,(R (R Z2646 u113 113) u123 123),(R Z4029 u76 76),Z1377⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u65 Z1670 65),Z3296,Z4132⟩,⟨Z616,(R Z2060 u120 120),Z3854,Z616⟩,⟨Z1034,Z2361,(R Z3971 u120 120),Z1034⟩,⟨Z1395,Z2742,Z4050,Z1395⟩⟩,⟨⟨(R u7 Z285 7),Z1775,Z3341,Z4157⟩,⟨(R u70 Z677 70),(R (R Z2219 u105 105) u123 123),Z3902,(R u70 Z677 70)⟩,⟨Z1105,Z2410,Z3991,Z1105⟩,⟨Z1492,(R (R Z2805 u114 114) u120 120),(R Z4073 u120 120),Z1492⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1886,Z3563,(R u71 (R u70 Z342 70) 71)⟩,⟨Z758,Z2242,Z3930,Z758⟩,⟨Z1269,Z2434,Z4011,Z1269⟩,⟨Z1537,(R u122 (R u121 Z2982 121) 122),Z4091,Z1537⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1587,Z3200,Z4118⟩,⟨Z513,(R u71 Z1993 71),Z3715,Z513⟩,⟨Z937,Z2329,Z3957,Z937⟩,⟨Z1381,(R u52 Z2652 52),Z4034,Z1381⟩⟩,⟨⟨Z164,(R u50 Z1701 50),Z3303,Z4138⟩,⟨Z625,(R (R Z2138 u41 41) u58 58),Z3863,Z625⟩,⟨Z1045,Z2369,Z3975,Z1045⟩,⟨Z1419,(R (R Z2751 u113 113) u125 125),Z4054,Z1419⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1784,Z3375,Z4161⟩,⟨(R u71 Z714 71),Z2224,Z3910,(R u71 Z714 71)⟩,⟨(R u71 Z1139 71),Z2414,Z3995,(R u71 Z1139 71)⟩,⟨Z1509,Z2845,Z4078,Z1509⟩⟩,⟨⟨(R u65 Z396 65),(R Z1900 u69 69),Z3570,(R u65 Z396 65)⟩,⟨(R u65 Z821 65),Z2255,Z3934,(R u65 Z821 65)⟩,⟨(R Z1295 u58 58),Z2482,(R Z4015 u76 76),(R Z1295 u58 58)⟩,⟨Z1563,(R (R Z3103 u116 116) u123 123),(R Z4098 u120 120),Z1563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1569,(R u61 (R u57 Z3116 57) 61),Z4105⟩,⟨Z431,(R u70 Z1938 70),Z3579,Z431⟩,⟨(R u50 Z854 50),(R Z2274 u76 76),Z3945,(R u50 Z854 50)⟩,⟨Z1365,Z2487,(R Z4021 u76 76),Z1365⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1634,(R (R Z3259 u123 123) u125 125),Z4124⟩,⟨Z550,(R u71 Z2002 71),Z3724,Z550⟩,⟨Z954,Z2341,Z3962,Z954⟩,⟨Z1387,(R u52 (R u50 Z2661 50) 52),Z4039,Z1387⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1742 u114 114),Z3317,Z4144⟩,⟨(R u6 Z653 6),(R (R Z2191 u41 41) u59 59),Z3876,(R u6 Z653 6)⟩,⟨(R u70 Z1089 70),Z2383,(R Z3980 u76 76),(R u70 Z1089 70)⟩,⟨(R (R Z1477 u89 89) u125 125),(R u50 Z2764 50),Z4060,(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z310 71),(R Z1846 u116 116),Z3417,Z4166⟩,⟨(R u71 Z727 71),Z2229,Z3918,(R u71 Z727 71)⟩,⟨(R u71 Z1155 71),Z2421,Z4004,(R u71 Z1155 71)⟩,⟨Z1517,(R Z2855 u120 120),Z4084,Z1517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1573,(R u61 (R u57 Z3123 57) 61),Z4110⟩,⟨Z454,(R u70 Z1949 70),Z3620,Z454⟩,⟨(R Z897 u114 114),Z2311,Z3950,(R Z897 u114 114)⟩,⟨(R (R Z1374 u89 89) u123 123),(R (R (R Z2642 u113 113) u116 116) u123 123),(R Z4026 u76 76),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1638,Z3291,Z4129⟩,⟨Z609,Z2025,Z3763,Z609⟩,⟨(R Z1003 u116 116),Z2358,Z3968,(R Z1003 u116 116)⟩,⟨Z1391,(R u52 Z2665 52),Z4047,Z1391⟩⟩,⟨⟨(R u70 Z278 70),Z1757,Z3331,(R Z4154 u120 120)⟩,⟨(R u70 Z668 70),Z2201,Z3885,(R u70 Z668 70)⟩,⟨(R u70 Z1100 70),Z2389,Z3985,(R u70 Z1100 70)⟩,⟨Z1481,Z2788,Z4064,Z1481⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1852,Z3437,(R u71 (R Z314 u69 69) 71)⟩,⟨Z739,Z2235,Z3927,Z739⟩,⟨Z1178,Z2427,(R Z4008 u120 120),Z1178⟩,⟨Z1534,(R u122 (R u121 Z2976 121) 122),Z4088,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1579,(R u122 Z3195 122),Z4114⟩,⟨Z481,(R u7 Z1965 7),Z3708,Z481⟩,⟨Z928,(R Z2326 u125 125),Z3954,Z928⟩,⟨Z1378,(R u52 (R u50 Z2648 50) 52),(R Z4030 u76 76),Z1378⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u65 Z1673 65),Z3297,Z4135⟩,⟨Z618,(R Z2061 u120 120),Z3858,Z618⟩,⟨Z1039,Z2362,(R Z3972 u120 120),Z1039⟩,⟨Z1406,(R (R Z2747 u113 113) u125 125),Z4051,Z1406⟩⟩,⟨⟨(R u7 Z286 7),Z1777,Z3352,(R Z4158 u120 120)⟩,⟨(R u70 Z679 70),(R (R Z2220 u105 105) u123 123),(R Z3904 u76 76),(R u70 Z679 70)⟩,⟨Z1110,Z2411,Z3992,Z1110⟩,⟨Z1494,Z2806,Z4074,Z1494⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1889,Z3564,(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z786 u76 76),Z2250,(R Z3931 u120 120),(R Z786 u76 76)⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z2456 u64 64),Z4012,(R (R Z1291 u25 25) u58 58)⟩,⟨Z1541,Z3052,Z4093,Z1541⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1609 u64 64),(R Z3208 u125 125),(R Z4119 u120 120)⟩,⟨Z516,(R u71 Z1994 71),Z3716,Z516⟩,⟨Z939,Z2330,Z3958,Z939⟩,⟨Z1382,(R u52 Z2653 52),Z4035,Z1382⟩⟩,⟨⟨(R Z188 u76 76),(R u50 Z1707 50),Z3306,Z4139⟩,⟨(R Z627 u69 69),(R (R Z2140 u41 41) u58 58),Z3864,(R Z627 u69 69)⟩,⟨Z1048,Z2371,Z3976,Z1048⟩,⟨(R Z1425 u76 76),(R (R Z2752 u113 113) u125 125),Z4055,(R Z1425 u76 76)⟩⟩,⟨⟨(R u71 Z301 71),Z1786,Z3376,(R Z4162 u120 120)⟩,⟨(R u71 Z720 71),Z2225,Z3911,(R u71 Z720 71)⟩,⟨(R u71 Z1148 71),Z2416,Z3996,(R u71 Z1148 71)⟩,⟨Z1510,Z2846,Z4079,Z1510⟩⟩,⟨⟨(R u65 Z399 65),(R Z1901 u69 69),Z3572,(R u65 Z399 65)⟩,⟨(R u65 Z824 65),Z2257,Z3936,(R u65 Z824 65)⟩,⟨Z1322,Z2483,(R Z4016 u76 76),Z1322⟩,⟨Z1564,(R u61 (R u57 Z3106 57) 61),Z4099,Z1564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1570,(R u61 (R u57 Z3117 57) 61),Z4107⟩,⟨Z437,(R u70 Z1940 70),Z3614,Z437⟩,⟨(R u50 Z860 50),(R Z2275 u76 76),Z3946,(R u50 Z860 50)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2594,(R Z4022 u76 76),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1635,(R (R Z3260 u123 123) u125 125),Z4126⟩,⟨Z551,(R u71 Z2003 71),Z3759,Z551⟩,⟨(R Z999 u116 116),Z2342,Z3963,(R Z999 u116 116)⟩,⟨Z1388,(R u52 (R u50 Z2662 50) 52),(R Z4044 u120 120),Z1388⟩⟩,⟨⟨(R u70 Z271 70),(R Z1744 u114 114),Z3318,Z4145⟩,⟨(R u70 Z661 70),(R (R Z2193 u41 41) u59 59),Z3879,(R u70 Z661 70)⟩,⟨(R u70 Z1091 70),Z2385,Z3981,(R u70 Z1091 70)⟩,⟨(R Z1478 u125 125),Z2768,Z4061,(R Z1478 u125 125)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1848 u116 116),Z3432,Z4167⟩,⟨(R u71 Z729 71),Z2230,Z3920,(R u71 Z729 71)⟩,⟨(R u71 Z1156 71),Z2422,Z4005,(R u71 Z1156 71)⟩,⟨Z1522,(R Z2856 u120 120),Z4085,Z1522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1575,(R u61 (R u57 Z3124 57) 61),Z4111⟩,⟨(R Z468 u76 76),(R u70 Z1950 70),Z3623,(R Z468 u76 76)⟩,⟨Z898,Z2317,Z3951,Z898⟩,⟨Z1375,(R (R (R Z2644 u113 113) u116 116) u123 123),(R Z4027 u76 76),Z1375⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1640,Z3293,Z4130⟩,⟨Z610,Z2028,Z3803,Z610⟩,⟨Z1004,Z2359,Z3969,Z1004⟩,⟨Z1393,(R Z2723 u49 49),Z4048,Z1393⟩⟩,⟨⟨(R u70 Z279 70),Z1769,Z3337,Z4155⟩,⟨(R u70 Z674 70),Z2214,Z3886,(R u70 Z674 70)⟩,⟨(R u70 Z1102 70),Z2394,Z3986,(R u70 Z1102 70)⟩,⟨Z1482,(R (R Z2800 u114 114) u120 120),Z4066,Z1482⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1880,Z3439,(R u7 (R u6 Z316 6) 7)⟩,⟨Z749,Z2236,Z3928,Z749⟩,⟨Z1181,Z2430,Z4009,Z1181⟩,⟨Z1535,(R u122 (R u121 Z2978 121) 122),Z4089,Z1535⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1581,(R u122 Z3196 122),Z4115⟩,⟨Z484,(R u7 Z1976 7),Z3710,Z484⟩,⟨Z931,(R (R Z2327 u105 105) u125 125),Z3955,Z931⟩,⟨Z1379,(R u52 (R u50 Z2649 50) 52),Z4032,Z1379⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u65 Z1679 65),Z3300,(R Z4136 u120 120)⟩,⟨Z619,(R Z2062 u120 120),Z3859,Z619⟩,⟨Z1041,Z2363,Z3973,Z1041⟩,⟨Z1408,(R (R Z2748 u113 113) u125 125),Z4052,Z1408⟩⟩,⟨⟨(R u7 Z287 7),Z1778,Z3372,Z4159⟩,⟨Z686,(R (R Z2222 u105 105) u123 123),Z3906,Z686⟩,⟨(R u7 Z1116 7),Z2412,Z3993,(R u7 Z1116 7)⟩,⟨Z1496,Z2843,Z4075,Z1496⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1892,Z3566,(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z787 u76 76),Z2251,(R Z3932 u120 120),(R Z787 u76 76)⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z2458 u64 64),Z4013,(R (R Z1292 u25 25) u58 58)⟩,⟨Z1547,(R (R (R Z3075 u58 58) u59 59) u64 64),Z4096,Z1547⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1610 u64 64),(R (R Z3236 u59 59) u64 64),Z4120⟩,⟨Z519,(R u71 Z1997 71),Z3718,Z519⟩,⟨Z942,Z2332,Z3959,Z942⟩,⟨Z1384,(R u52 (R u50 Z2658 50) 52),Z4036,Z1384⟩⟩,⟨⟨(R u6 Z255 6),(R u50 Z1710 50),Z3309,Z4141⟩,⟨(R u6 Z644 6),(R (R Z2141 u41 41) u58 58),Z3866,(R u6 Z644 6)⟩,⟨(R Z1051 u69 69),Z2380,Z3977,(R Z1051 u69 69)⟩,⟨Z1457,Z2753,Z4057,Z1457⟩⟩,⟨⟨(R u71 Z303 71),Z1789,Z3382,(R Z4163 u120 120)⟩,⟨(R u71 Z721 71),Z2226,Z3912,(R u71 Z721 71)⟩,⟨(R u71 Z1150 71),Z2418,Z3997,(R u71 Z1150 71)⟩,⟨Z1511,Z2847,Z4080,Z1511⟩⟩,⟨⟨(R u65 Z405 65),(R u6 Z1918 6),Z3574,(R u65 Z405 65)⟩,⟨(R u65 Z830 65),Z2260,Z3938,(R u65 Z830 65)⟩,⟨(R (R Z1344 u25 25) u59 59),Z2484,(R Z4017 u76 76),(R (R Z1344 u25 25) u59 59)⟩,⟨Z1565,(R u61 (R u57 Z3110 57) 61),Z4100,Z1565⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1571,(R u61 (R u57 Z3118 57) 61),Z4108⟩,⟨Z440,(R u70 Z1941 70),Z3615,Z440⟩,⟨(R u50 Z863 50),Z2304,Z3947,(R u50 Z863 50)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2639,(R Z4023 u76 76),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1636,(R Z3262 u123 123),Z4127⟩,⟨Z552,(R u71 Z2004 71),Z3760,Z552⟩,⟨(R Z1001 u116 116),Z2356,Z3964,(R Z1001 u116 116)⟩,⟨Z1389,(R u52 (R u50 Z2663 50) 52),Z4045,Z1389⟩⟩,⟨⟨(R u70 Z273 70),(R Z1745 u114 114),Z3320,Z4146⟩,⟨(R u70 Z664 70),(R (R Z2194 u41 41) u59 59),Z3881,(R u70 Z664 70)⟩,⟨(R u70 Z1093 70),Z2387,Z3982,(R u70 Z1093 70)⟩,⟨(R (R Z1479 u89 89) u125 125),(R u50 Z2771 50),Z4062,(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1850 u116 116),Z3433,(R u71 Z312 71)⟩,⟨(R u71 Z730 71),Z2233,Z3922,(R u71 Z730 71)⟩,⟨Z1158,Z2424,Z4006,Z1158⟩,⟨Z1523,(R u122 (R u121 Z2973 121) 122),(R Z4086 u120 120),Z1523⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1576,Z3158,Z4112⟩,⟨(R Z473 u76 76),(R u70 Z1951 70),Z3642,(R Z473 u76 76)⟩,⟨Z909,(R (R Z2323 u105 105) u125 125),Z3952,Z909⟩,⟨Z1376,(R (R Z2645 u116 116) u123 123),(R (R Z4028 u76 76) u120 120),Z1376⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1661 u41 41) u49 49),Z3294,Z4131⟩,⟨Z613,Z2042,Z3823,Z613⟩,⟨Z1032,Z2360,Z3970,Z1032⟩,⟨Z1394,Z2736,Z4049,Z1394⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1773,Z3339,Z4156⟩,⟨(R u70 Z676 70),(R (R Z2217 u105 105) u123 123),Z3898,(R u70 Z676 70)⟩,⟨(R u70 Z1103 70),Z2409,Z3987,(R u70 Z1103 70)⟩,⟨Z1488,(R (R Z2801 u114 114) u120 120),Z4068,Z1488⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1883,Z3501,(R u7 (R u6 Z319 6) 7)⟩,⟨Z755,Z2239,Z3929,Z755⟩,⟨Z1194,Z2433,Z4010,Z1194⟩,⟨Z1536,(R u122 (R u121 Z2979 121) 122),Z4090,Z1536⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1585,Z3198,Z4117⟩,⟨Z490,(R u71 Z1988 71),Z3713,Z490⟩,⟨Z933,(R (R Z2328 u105 105) u125 125),Z3956,Z933⟩,⟨Z1380,(R u52 (R u50 Z2650 50) 52),Z4033,Z1380⟩⟩,⟨⟨Z141,(R (R Z1687 u105 105) u113 113),Z3302,Z4137⟩,⟨Z622,Z2117,Z3861,Z622⟩,⟨Z1043,Z2365,Z3974,Z1043⟩,⟨Z1410,(R Z2750 u125 125),Z4053,Z1410⟩⟩,⟨⟨(R u7 Z297 7),Z1780,Z3373,Z4160⟩,⟨(R u7 Z695 7),Z2223,Z3908,(R u7 Z695 7)⟩,⟨(R u7 Z1127 7),Z2413,Z3994,(R u7 Z1127 7)⟩,⟨Z1508,Z2844,Z4077,Z1508⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1895,Z3569,(R u71 (R u70 Z345 70) 71)⟩,⟨(R u1 Z795 1),Z2254,Z3933,(R u1 Z795 1)⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z2460 u64 64),Z4014,(R (R Z1293 u25 25) u58 58)⟩,⟨Z1562,(R u122 Z3090 122),Z4097,Z1562⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1613 u64 64),Z3247,Z4121⟩,⟨(R Z521 u76 76),(R u71 Z1999 71),Z3719,(R Z521 u76 76)⟩,⟨Z945,Z2335,Z3960,Z945⟩,⟨Z1385,(R u52 (R u50 Z2659 50) 52),Z4037,Z1385⟩⟩,⟨⟨(R u6 Z256 6),Z1721,(R Z3315 u120 120),Z4142⟩,⟨(R u6 Z648 6),(R u122 Z2159 122),Z3874,(R u6 Z648 6)⟩,⟨(R Z1053 u69 69),Z2381,Z3978,(R Z1053 u69 69)⟩,⟨Z1468,(R u50 Z2754 50),Z4058,Z1468⟩⟩,⟨⟨(R u71 Z308 71),Z1794,Z3384,(R Z4164 u120 120)⟩,⟨(R u71 Z723 71),Z2227,Z3914,(R u71 Z723 71)⟩,⟨(R u71 Z1152 71),Z2419,Z4000,(R u71 Z1152 71)⟩,⟨Z1514,Z2849,Z4081,Z1514⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u6 Z1923 6),Z3575,(R (R Z417 u89 89) u105 105)⟩,⟨(R (R Z840 u89 89) u113 113),Z2266,(R Z3943 u76 76),(R (R Z840 u89 89) u113 113)⟩,⟨(R (R Z1345 u25 25) u59 59),Z2485,(R Z4018 u76 76),(R (R Z1345 u25 25) u59 59)⟩,⟨Z1566,(R u61 (R u57 Z3111 57) 61),Z4102,Z1566⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
