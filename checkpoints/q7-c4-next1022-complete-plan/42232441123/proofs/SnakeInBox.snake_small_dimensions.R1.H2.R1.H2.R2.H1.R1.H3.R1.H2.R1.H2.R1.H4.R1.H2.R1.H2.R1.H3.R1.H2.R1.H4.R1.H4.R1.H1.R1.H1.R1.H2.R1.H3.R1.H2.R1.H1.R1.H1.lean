import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (lf 11879702695) (lf 118210990497987) (lf 140202699612367)) (node (node (lf 12282224791) (lf 102266661453876) (lf 12282224791) (lf 12282224791)) (lf 105015777091751) (lf 5436465223) (lf 991335)) (node (node (lf 4228112411) (lf 123159664394326) (lf 4228112411) (lf 4228112411)) (lf 68723570860085) (lf 990910679573217428) (lf 140754200232120)) (node (lf 100617059360931) (lf 35738356260897) (lf 999920078253801626) (lf 3244301))) (node (node (node (lf 385055) (lf 3391845) (lf 385055) (lf 385055)) (lf 106114751766697) (lf 114912455614661) (lf 12986944727638820388896)) (node (node (lf 14563844233) (lf 117659958689846) (lf 14563844233) (lf 14563844233)) (lf 66524279119913) (lf 14966972615) (lf 131407411765419)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 1777753) (lf 139104060407996)) (node (lf 792726454291169416) (lf 141300197728433) (lf 68725987057693) (lf 3227927))) (node (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (lf 12148170915) (lf 12175328513094859710530) (lf 843875)) (node (node (lf 120409073885339) (lf 136351925076026) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 5839167571) (lf 1135037413930401964)) (node (node (lf 11476967587) (lf 139654889193596) (lf 11476967587) (lf 11476967587)) (lf 35738356244511) (lf 136904298930391) (lf 140203706269886)) (node (lf 129205167022243) (lf 13356277955) (lf 139103322218701) (lf 3309867))) (node (node (node (lf 14295408787) (lf 3441023) (lf 14295408787) (lf 14295408787)) (lf 11363446580124630417428) (lf 6241787981) (lf 811045)) (node (node (lf 10805813403) (lf 123158724870216) (lf 10805813403) (lf 10805813403)) (lf 103916399583387) (lf 14698569923) (lf 1076488969238724782)) (node (lf 99517413531813) (lf 106115691372703) (lf 51133398278171) (lf 3162371)) (node (lf 12685025453) (lf 117111478853827) (lf 69825364451407) (lf 3408193)))) (node (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (lf 12819226795) (lf 127008023060679) (lf 8265145767599913156766)) (node (node (lf 118209782210711) (lf 117659824472116) (lf 118209782210711) (lf 118209782210711)) (lf 828762948696850582) (lf 6375989323) (lf 991305)) (node (node (lf 6375858207) (lf 136353804124246) (lf 6375858207) (lf 6375858207)) (lf 68723839311925) (lf 1761367) (lf 208915598770268)) (node (lf 819750800968704162) (lf 11806208975238779568160) (lf 53332555817045) (lf 3162383))) (node (node (node (lf 1695903) (lf 3285391) (lf 1695903) (lf 1695903)) (lf 1466419) (lf 114912455614601) (lf 141302345490649)) (node (node (lf 972865490509791368) (lf 1490998) (lf 972865490509791368) (lf 972865490509791368)) (lf 12416639157) (lf 1712209) (lf 1062978719843958954)) (node (node (lf 12953329823) (lf 136354877866086) (lf 12953329823) (lf 12953329823)) (lf 139101174472885) (lf 53332287348809) (lf 210015244632126)) (node (lf 1400875) (lf 9445602264933595545776) (lf 123709890978005) (lf 3195163))) (node (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 129207314784459) (lf 7181492323)) (node (node (lf 837756402579759250) (lf 116561118134336) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711688377) (lf 6107619411) (lf 61030076833839)) (node (lf 12013854883) (lf 69823350956079) (lf 16711885015) (lf 141304358969569)) (node (lf 3288703019) (lf 14161600707) (lf 8265136760400524181660) (lf 3424565))) (node (node (node (lf 14295474325) (lf 100066832859176) (lf 14295474325) (lf 14295474325)) (lf 103915996881045) (lf 14027432139) (lf 1603340847549022244)) (node (node (lf 10805813397) (lf 138551887888456) (lf 10805813397) (lf 10805813397)) (lf 7010609527555859234970) (lf 48933972369429) (lf 811059)) (node (lf 98967590600869) (lf 105015911309487) (lf 12765570287405265141786) (lf 3227907)) (node (lf 15906349229) (lf 116561655931074) (lf 123710025195735) (lf 3457347)))) (node (node (node (node (lf 13423149193) (lf 3391835) (lf 13423149193) (lf 13423149193)) (lf 16040583343) (lf 127008023109831) (lf 53332690051161)) (node (node (lf 12416376981) (lf 128654940913716) (lf 12416376981) (lf 12416376981)) (lf 35737953558581) (lf 7449862223) (lf 59930565173291)) (node (node (lf 14966595743) (lf 1785946) (lf 14966595743) (lf 14966595743)) (lf 68723570810909) (lf 12617969311018801217558) (lf 141304224653533)) (node (lf 3288670247) (lf 141300197744829) (lf 51133398294605) (lf 3293455))) (node (node (node (lf 1543675923) (lf 3391859) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 972888033719779464) (lf 141302345375905)) (node (node (lf 972878685320413320) (lf 105565599039546) (lf 972878685320413320) (lf 972878685320413320)) (lf 136902151184567) (lf 123709085573325) (lf 68726792478797)) (node (node (lf 15101075617) (lf 136355146301546) (lf 15101075617) (lf 15101075617)) (lf 139100905971869) (lf 66526963769429) (lf 141304358887647)) (node (lf 102816082665643) (lf 9445602263833815416992) (lf 121510733455565) (lf 3211553))) (node (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 129207314768067) (lf 7181459491)) (node (node (lf 1946378261) (lf 126456722931776) (lf 1946378261) (lf 1946378261)) (lf 34638576115739) (lf 6107586579) (lf 13503516619794991923246)) (node (lf 29139809902627) (lf 69823216705567) (lf 14564368585) (lf 141304224751809)) (node (lf 7315267629) (lf 8338874188302428700867) (lf 69825498701915) (lf 3424567))) (node (node (node (lf 1237015) (lf 116559507521576) (lf 1237015) (lf 1237015)) (lf 846776247694688404) (lf 14027432133) (lf 131407143526567)) (node (node (lf 14832345237) (lf 123159530176596) (lf 14832345237) (lf 14832345237)) (lf 846779546229620890) (lf 12544200349672429731860) (lf 1859763)) (node (lf 56628540203047) (lf 140200551866527) (lf 121510733439131) (lf 3350935)) (node (lf 3288719399) (lf 47833655337027) (lf 123710025162959) (lf 3342663)))) (node (node (node (node (lf 1417373) (lf 3408225) (lf 1417373) (lf 1417373)) (lf 1369121227842879528) (lf 1646665) (lf 12986944728738600517712)) (node (node (lf 10805747849) (lf 102266795671606) (lf 10805747849) (lf 10805747849)) (lf 66524816023607) (lf 16040730831) (lf 13355938164705535279146)) (node (node (lf 12819095703) (lf 126458870415456) (lf 12819095703) (lf 12819095703)) (lf 139101174472891) (lf 999917878962176150) (lf 140754468831452)) (node (lf 92919941079177) (lf 141300197744801) (lf 53332555767885) (lf 3227925))) (node (node (node (lf 1812127763) (lf 3539315) (lf 1812127763) (lf 1812127763)) (lf 3959840803) (lf 58829979623499) (lf 9445746397716005126304)) (node (node (lf 10404224882845128286226) (lf 123157785346106) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288703145) (lf 123159329751244) (lf 139104127639725)) (node (node (lf 2885984291) (lf 2064508) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401632412) (lf 119311441764553) (lf 140754603065566)) (node (lf 129205167038635) (lf 5033746499) (lf 139103053766813) (lf 3309863))) (node (node (node (lf 1243022086335799314) (lf 3539325) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 33538930286613) (lf 5436448843) (lf 15772442819)) (node (node (lf 6241394717) (lf 138551351017536) (lf 6241394717) (lf 6241394717)) (lf 11584825526706189451290) (lf 14295916691) (lf 140203773485263)) (node (lf 3557138469) (lf 106115691405487) (lf 16711950553) (lf 1157564759124410560)) (node (lf 11611234469) (lf 5704851525) (lf 53332690001951) (lf 3440955))) (node (node (node (lf 1252047977422446610) (lf 1376296) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 11437260579666835947542) (lf 15906480325) (lf 130857387704486)) (node (node (lf 2214846487) (lf 136353669906516) (lf 2214846487) (lf 2214846487)) (lf 35738222026797) (lf 121510599237781) (lf 206716306915384)) (node (lf 127004935774371) (lf 9371810785588751483038) (lf 122610245001371) (lf 3547567)) (node (lf 4228243495) (lf 56630687883331) (lf 140202833862815) (lf 3178833))))) (node (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (lf 12819243183) (lf 127007083520195) (lf 140202699612319)) (node (node (lf 14429708439) (lf 105565196386356) (lf 14429708439) (lf 14429708439)) (lf 105015642742935) (lf 6376005711) (lf 843849)) (node (node (lf 6375596059) (lf 126458199326806) (lf 6375596059) (lf 6375596059)) (lf 68723570860077) (lf 972894631594852500) (lf 16711876792)) (node (lf 127005338427555) (lf 35738356228129) (lf 990912328639266970) (lf 3260685))) (node (node (node (lf 647199) (lf 3424613) (lf 647199) (lf 647199)) (lf 97318457409704) (lf 119310502125765) (lf 123710025212121)) (node (node (lf 14564139157) (lf 123157516910646) (lf 14564139157) (lf 14564139157)) (lf 66524816023593) (lf 16040714439) (lf 1071986469458690250)) (node (node (lf 53330676293663) (lf 139653010145376) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021021) (lf 53332287348821) (lf 2089087)) (node (lf 828755251310133384) (lf 141300197728417) (lf 68725718556749) (lf 3277079))) (node (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 120410416455883) (lf 876643)) (node (node (lf 120407194820755) (lf 138550948364346) (lf 120407194820755) (lf 120407194820755)) (lf 16711622837) (lf 6107603027) (lf 138554371571884)) (node (lf 12013838499) (lf 69823350956091) (lf 15101272279) (lf 141304359002361)) (node (lf 837765199746654370) (lf 13624713411) (lf 139103322218653) (lf 3178801))) (node (node (node (lf 117108525670547) (lf 3506559) (lf 117108525670547) (lf 117108525670547)) (lf 11363464594523139899412) (lf 6241755205) (lf 7315677253)) (node (node (lf 10537361557) (lf 126457259802696) (lf 10537361557) (lf 10537361557)) (lf 105015911276699) (lf 14698569875) (lf 1144045712696787118)) (node (lf 94569275629730) (lf 140200686117047) (lf 52232909905947) (lf 3187075)) (node (lf 15906250925) (lf 117111747289283) (lf 69825364451359) (lf 3440961)))) (node (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (lf 16040452267) (lf 118211393151171) (lf 9371954918371161129118)) (node (node (lf 963870386419851410) (lf 119858847760436) (lf 963870386419851410) (lf 963870386419851410)) (lf 855785096552431766) (lf 7449731147) (lf 991273)) (node (node (lf 10805829787) (lf 138552827412566) (lf 10805829787) (lf 10805829787)) (lf 68723839311917) (lf 52232775720983) (lf 208915598770236)) (node (lf 1035923583082487970) (lf 11806208975238511067168) (lf 53332555817037) (lf 3211535))) (node (node (node (lf 1695919) (lf 3309935) (lf 1695919) (lf 1695919)) (lf 3691421747) (lf 972891882211819716) (lf 141302345490641)) (node (node (lf 972878685320429716) (lf 136351656640566) (lf 972878685320429716) (lf 972878685320429716)) (lf 136901614297269) (lf 53331750395977) (lf 1071985919098699946)) (node (node (lf 15100813471) (lf 138553901154406) (lf 15100813471) (lf 15100813471)) (lf 139101174472877) (lf 66526963769431) (lf 210015244501054)) (node (lf 58827831894059) (lf 9445602264933595545760) (lf 123709890977997) (lf 3244315))) (node (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (lf 12550824099) (lf 120410416439491) (lf 6913024067)) (node (node (lf 981871590655615122) (lf 117660629778496) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622825) (lf 5839151171) (lf 69826438324303)) (node (lf 12013887651) (lf 69823350956063) (lf 123709622493385) (lf 141304358969537)) (node (lf 3020251173) (lf 15235342531) (lf 9298167940976408625308) (lf 3522869))) (node (node (node (lf 14295670933) (lf 102265856147496) (lf 14295670933) (lf 14295670933)) (lf 846777897163571364) (lf 13758980293) (lf 1892455)) (node (node (lf 12684894365) (lf 139651399532616) (lf 12684894365) (lf 12684894365)) (lf 855787295844221098) (lf 51132995624981) (lf 679987)) (node (lf 1368103) (lf 105015911309471) (lf 122610379350219) (lf 3260675)) (node (lf 8707709976289488486564) (lf 116561924366530) (lf 123710025195727) (lf 3227973)))) (node (node (node (node (lf 368669) (lf 3277149) (lf 368669) (lf 368669)) (lf 8781505959783715651750) (lf 963883583378350274) (lf 53332690051105)) (node (node (lf 14563860629) (lf 1474612) (lf 14563860629) (lf 14563860629)) (lf 31339772813353) (lf 14027448523) (lf 61030076801067)) (node (node (lf 10671579287) (lf 136354072559706) (lf 10671579287) (lf 10671579287)) (lf 106115557187765) (lf 122610110881991) (lf 141304224653501)) (node (lf 3288670245) (lf 106115691389105) (lf 68725718605909) (lf 3326223))) (node (node (node (lf 1812111379) (lf 3424627) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 972891882211819656) (lf 9445746397716005191888)) (node (node (lf 1269787) (lf 109963645616186) (lf 1269787) (lf 1269787)) (lf 12416639145) (lf 123709085573321) (lf 8389501005)) (node (node (lf 1008911880453079196) (lf 138554169589866) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 7084401006900703232156) (lf 66526426865737) (lf 141304358887615)) (node (lf 129204361732267) (lf 1597507) (lf 139103053766869) (lf 3277089))) (node (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (lf 31339638579221) (lf 981897982156300482) (lf 15772475619)) (node (node (lf 6241361947) (lf 128655746220096) (lf 6241361947) (lf 6241361947)) (lf 94902964506261946789871642) (lf 14430150867) (lf 140203773485287)) (node (lf 3557072931) (lf 69823216672815) (lf 16711885013) (lf 141304224555201)) (node (lf 7315234853) (lf 1613893) (lf 53332690034719) (lf 3522871))) (node (node (node (lf 47832446984211) (lf 117659019165736) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163456660) (lf 14832771277) (lf 127008828350631)) (node (node (lf 14832607389) (lf 126458065109076) (lf 14832607389) (lf 14832607389)) (lf 855786745484361882) (lf 12544182333624451366932) (lf 1728691)) (node (lf 10847144907794660253730) (lf 140200551833775) (lf 121510733373595) (lf 3416479)) (node (lf 7449485359) (lf 47834058006599) (lf 140202833862871) (lf 3162443)))) (node (node (node (node (lf 1679517) (lf 3440993) (lf 1679517) (lf 1679517)) (lf 97318524526761) (lf 44535120453701) (lf 12986944728738600517664)) (node (node (lf 12416458901) (lf 105565330604086) (lf 12416458901) (lf 12416458901)) (lf 66524279136297) (lf 13893198023) (lf 131407546245323)) (node (node (lf 14966579351) (lf 128657893703776) (lf 14966579351) (lf 14966579351)) (lf 103916399665325) (lf 972895731106496662) (lf 140754468831420)) (node (lf 101716168319113) (lf 106115557171361) (lf 68725987057749) (lf 3277077))) (node (node (node (lf 3422740499) (lf 3252619) (lf 3422740499) (lf 3422740499)) (lf 3959840787) (lf 58829979639883) (lf 9445746397715736690848)) (node (node (lf 10404368998033204142098) (lf 126456320278586) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953526453) (lf 123159329751240) (lf 138554371817676)) (node (node (lf 3422871587) (lf 2080894) (lf 3422871587) (lf 3422871587)) (lf 9298023808193998979228) (lf 136903762043093) (lf 140754603065534)) (node (lf 102816082649251) (lf 6644359235) (lf 123709890928845) (lf 3162411))) (node (node (node (lf 1243039678521843730) (lf 3359103) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 31339638464533) (lf 5167996997) (lf 15772442787)) (node (node (lf 4093878293) (lf 139650862661696) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 14698602707) (lf 140203773485231)) (node (lf 95119098552483) (lf 106115691405471) (lf 16711885001) (lf 1157564759124213952)) (node (lf 12684992683) (lf 5704884293) (lf 69825498701903) (lf 3522875))) (node (node (node (lf 10671546515) (lf 136350717116456) (lf 10671546515) (lf 10671546515)) (lf 11437233557518980268054) (lf 15906611405) (lf 127008761233574)) (node (node (lf 4228128799) (lf 138552693194836) (lf 4228128799) (lf 4228128799)) (lf 68723839311931) (lf 121510330671253) (lf 141303956054201)) (node (lf 100617059377319) (lf 9371810785588483047582) (lf 120410684874907) (lf 3383707)) (node (lf 7449468967) (lf 56630687948871) (lf 122610245099727) (lf 3244369))))) (node (node (node (node (node (lf 141841429446674) (lf 3490133) (lf 141841429446674) (lf 141841429446674)) (lf 16040468655) (lf 118211393167559) (lf 140202699579599)) (node (node (lf 14429905047) (lf 109963242962996) (lf 14429905047) (lf 14429905047)) (lf 855785096552530086) (lf 7449747535) (lf 843817)) (node (node (lf 4228112407) (lf 128657222615126) (lf 4228112407) (lf 4228112407)) (lf 35738221977645) (lf 990909030104334484) (lf 140754200232120)) (node (lf 127005875298467) (lf 35738222010401) (lf 999919527894007962) (lf 3293453))) (node (node (node (lf 148439304618014) (lf 3391851) (lf 148439304618014) (lf 148439304618014)) (lf 105564995961004) (lf 110514274869385) (lf 141302345490653)) (node (node (lf 12416458889) (lf 126456051843126) (lf 12416458889) (lf 12416458889)) (lf 106115288719541) (lf 16040845519) (lf 1071986469458690218)) (node (node (lf 53330676293661) (lf 128658296356966) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138605) (lf 48934106603593) (lf 69826438225983)) (node (lf 828759099802173576) (lf 141300197630113) (lf 68725718556701) (lf 3326231))) (node (node (node (lf 14161191059) (lf 3506553) (lf 14161191059) (lf 14161191059)) (lf 12550856883) (lf 120410282221763) (lf 811075)) (node (node (lf 120409073901723) (lf 139650460008506) (lf 120409073901723) (lf 120409073901723)) (lf 12953526441) (lf 5704933443) (lf 1957999)) (node (lf 15235063971) (lf 35738356211743) (lf 136903762043081) (lf 141304359002337)) (node (lf 1053937981860438178) (lf 15235326147) (lf 139103053717709) (lf 3375413))) (node (node (node (lf 117110136283283) (lf 3539327) (lf 117110136283283) (lf 117110136283283)) (lf 99517816152213) (lf 7315497029) (lf 7315677221)) (node (node (lf 12684861595) (lf 1638472) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 8043744303020015894674) (lf 1144045712428351662)) (node (lf 98967322140834) (lf 140200686117039) (lf 12765570287955625001034) (lf 3195139)) (node (lf 12684992677) (lf 117111747322053) (lf 69825364418639) (lf 3522881)))) (node (node (node (node (lf 13020446866) (lf 3539287) (lf 13020446866) (lf 13020446866)) (lf 12819226791) (lf 127007486173379) (lf 9371954918370892693662)) (node (node (lf 10805764245) (lf 123157382692916) (lf 10805764245) (lf 10805764245)) (lf 855784546461073558) (lf 6375989319) (lf 598057)) (node (node (lf 10805829783) (lf 139652339056726) (lf 10805829783) (lf 10805829783)) (lf 68723839311901) (lf 12617996333166656897094) (lf 208915598639164)) (node (lf 1035927981531652258) (lf 106115691421881) (lf 68725987057755) (lf 3244303))) (node (node (node (lf 13825851550) (lf 3482023) (lf 13825851550) (lf 13825851550)) (lf 3959857203) (lf 7969930299079227113608) (lf 141302345474265)) (node (node (lf 972878684649324680) (lf 138550679928886) (lf 972878684649324680) (lf 972878684649324680)) (lf 106115288719529) (lf 1513254010252525640) (lf 1941613)) (node (node (lf 12953329821) (lf 139653412798566) (lf 12953329821) (lf 12953329821)) (lf 139101174472861) (lf 66526426882121) (lf 1720444884026638398)) (node (lf 58827831861283) (lf 9445602264933595480224) (lf 139103322218715) (lf 3277083))) (node (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 129206509461699) (lf 6913024035)) (node (node (lf 981886983818403986) (lf 119859653066816) (lf 981886983818403986) (lf 981886983818403986)) (lf 1531963) (lf 5839151123) (lf 69826438324271)) (node (lf 8338730055520019054755) (lf 69823216705591) (lf 15101272277) (lf 141304358772929)) (node (lf 7315234859) (lf 14161633475) (lf 1826911) (lf 3359031))) (node (node (node (lf 117110136348821) (lf 105564391079976) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163571348) (lf 14832738507) (lf 7449927751)) (node (node (lf 14832378013) (lf 117661971955796) (lf 14832378013) (lf 14832378013)) (lf 855787295844221082) (lf 51133264076821) (lf 203416228479026)) (node (lf 56628540153895) (lf 140200551866551) (lf 122610379350171) (lf 3293443)) (node (lf 1433647) (lf 116561924391109) (lf 140202833862875) (lf 3162439)))) (node (node (node (node (lf 630829) (lf 3318163) (lf 630829) (lf 630829)) (lf 35737416622121) (lf 1035941177416278210) (lf 53332690018337)) (node (node (lf 14563942551) (lf 136351522422836) (lf 14563942551) (lf 14563942551)) (lf 66524279136309) (lf 14027448519) (lf 13355938164705535475786)) (node (node (lf 12819095707) (lf 138553095848026) (lf 12819095707) (lf 12819095707)) (lf 106115557187757) (lf 122609976533143) (lf 141304224522429)) (node (lf 97318121824421) (lf 141300197744825) (lf 51133398294557) (lf 3178773))) (node (node (node (lf 3422724115) (lf 3473779) (lf 3422724115) (lf 3422724115)) (lf 3691405347) (lf 972891882211803272) (lf 8302034753247350751392)) (node (node (lf 50031738724379) (lf 116560715481146) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297257) (lf 123709085556937) (lf 8389500973)) (node (node (lf 1335331) (lf 139653681234026) (lf 1335331) (lf 1335331)) (lf 9298023808194401697964) (lf 66526963769417) (lf 141304358756543)) (node (lf 102815948431523) (lf 4765294659) (lf 121510733455517) (lf 3326241))) (node (node (node (lf 46732801122323) (lf 3473789) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834789) (lf 1053955576194228418) (lf 15504007363)) (node (node (lf 2214830101) (lf 1572928) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051498) (lf 14698586323) (lf 131407411994831)) (node (lf 29140078370853) (lf 69823216672799) (lf 136904298930377) (lf 141303956119745)) (node (lf 7315365933) (lf 46734412128323) (lf 53332690001999) (lf 3359035))) (node (node (node (lf 47832447049751) (lf 123156577386536) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 15906513101) (lf 131407143297191)) (node (node (lf 1302559) (lf 128657088397396) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 117112149942421) (lf 15168323762)) (node (lf 96218610196643) (lf 140200551833759) (lf 122610245066955) (lf 3449251)) (node (lf 4228243499) (lf 56630687899719) (lf 123710025162911) (lf 3195211)))) (node (node (node (node (lf 1679533) (lf 3490145) (lf 1679533) (lf 1679533)) (lf 106114751783085) (lf 48933166964805) (lf 12986944728738600452128)) (node (node (lf 14563942549) (lf 109963377180726) (lf 14563942549) (lf 14563942549)) (lf 35737953542185) (lf 14966972619) (lf 131407546245291)) (node (node (lf 14966841503) (lf 1835104) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 999917878962077846) (lf 140754468700348)) (node (lf 6789194545579406164104) (lf 141300197728441) (lf 53332555767837) (lf 3162391))) (node (node (node (lf 5570256915) (lf 3375481) (lf 5570256915) (lf 5570256915)) (lf 12282405043) (lf 58829979607107) (lf 9445746396616225063072)) (node (node (lf 120407194837147) (lf 128655343566906) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184565) (lf 123159329734856) (lf 138554371817644)) (node (node (lf 6644129827) (lf 138555109113976) (lf 6644129827) (lf 6644129827)) (lf 1564735) (lf 14564384981) (lf 140754602934462)) (node (lf 129204361715875) (lf 6644392003) (lf 139103322218709) (lf 3195179))) (node (node (node (lf 10537312403) (lf 3383707) (lf 10537312403) (lf 10537312403)) (lf 11363464596172608782372) (lf 6241755211) (lf 1053968771877191842)) (node (node (lf 6241361941) (lf 116561655005256) (lf 6241361941) (lf 6241361941)) (lf 103916399648939) (lf 14430134467) (lf 140203773452495)) (node (lf 99517145063587) (lf 140200686117051) (lf 1794139) (lf 1157564758855778496)) (node (lf 15906218155) (lf 11953868503918762827842) (lf 69825498701855) (lf 3350935))) (node (node (node (lf 12282159251) (lf 138549740404776) (lf 12282159251) (lf 12282159251)) (lf 11437260579666835849238) (lf 8707854109071898132676) (lf 130857387475110)) (node (node (lf 6375612447) (lf 139652204838996) (lf 6375612447) (lf 6375612447)) (lf 33539064504365) (lf 990910679573217476) (lf 17181909208)) (node (lf 127005338443943) (lf 1581121) (lf 999920078253867210) (lf 3178765)) (node (lf 7449600047) (lf 12027736546106405347394) (lf 140202699612375) (lf 3342673))))) (node (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (lf 11745452199) (lf 127007486189767) (lf 140202699579551)) (node (node (lf 118209782145171) (lf 116560312827956) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552530070) (lf 5302214727) (lf 8121016361)) (node (node (lf 6375596055) (lf 1753174) (lf 6375596055) (lf 6375596055)) (lf 35738221977629) (lf 990910679573102740) (lf 2072701)) (node (lf 127005875364007) (lf 11806208975238779568176) (lf 1810525) (lf 3326221))) (node (node (node (lf 1433759) (lf 3457387) (lf 1433759) (lf 1433759)) (lf 105564995961000) (lf 119311039013063) (lf 123710025179345)) (node (node (lf 828750302433935496) (lf 128655075131446) (lf 828750302433935496) (lf 828750302433935496)) (lf 101717107974313) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 1297071879269629980) (lf 1884262) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 106115557138589) (lf 66526426882133) (lf 210015244632158)) (node (lf 828759099802157192) (lf 7121298999747529801888) (lf 105180088500219139439820828) (lf 3162395))) (node (node (node (lf 10403111059) (lf 3539321) (lf 10403111059) (lf 10403111059)) (lf 12282388643) (lf 129206375243971) (lf 811043)) (node (node (lf 120409073868947) (lf 109964048269376) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184553) (lf 5704933395) (lf 69826438324327)) (node (lf 11476983971) (lf 69823350956087) (lf 14564384969) (lf 141304359002305)) (node (lf 1053944579064422562) (lf 13624729795) (lf 139103053717661) (lf 3391797))) (node (node (node (lf 12147990677) (lf 98967321215016) (lf 12147990677) (lf 12147990677)) (lf 103916265447589) (lf 7315628109) (lf 565285)) (node (node (lf 14832345243) (lf 136352864600136) (lf 14832345243) (lf 14832345243)) (lf 102816351084699) (lf 1744981) (lf 811091)) (node (lf 98967590576290) (lf 140200686117023) (lf 12765570287955625000986) (lf 3219847)) (node (lf 15906218149) (lf 112163609419970) (lf 69825364418591) (lf 3547567)))) (node (node (node (node (lf 13490266249) (lf 3359067) (lf 13490266249) (lf 13490266249)) (lf 16040452263) (lf 127008023044291) (lf 1843297)) (node (node (lf 10134659209) (lf 126455917625396) (lf 10134659209) (lf 10134659209)) (lf 1515577) (lf 7449731143) (lf 1925227)) (node (node (lf 12819112095) (lf 123159932829786) (lf 12819112095) (lf 12819112095)) (lf 68723570810925) (lf 12617996333166656897046) (lf 1711436585126035516)) (node (lf 26940786663461) (lf 106115691421857) (lf 53332555816989) (lf 3260687))) (node (node (node (lf 1204243) (lf 3359091) (lf 1204243) (lf 1204243)) (lf 3557187619) (lf 936859236700815496) (lf 141302345474209)) (node (node (lf 972878685320429704) (lf 139650191573046) (lf 972878685320429704) (lf 972878685320429704)) (lf 12953526455) (lf 114912858317001) (lf 8389501035)) (node (node (lf 15100813469) (lf 1917034) (lf 15100813469) (lf 15100813469)) (lf 139100905971885) (lf 53332287332425) (lf 1720444884026638398)) (node (lf 10994736874783114616866) (lf 9445602264933327044768) (lf 123709890977949) (lf 3178785))) (node (node (node (lf 14161240211) (lf 3391869) (lf 14161240211) (lf 14161240211)) (lf 6863008549520194945170) (lf 129207314800843) (lf 7181459523)) (node (node (lf 2214830107) (lf 123158187999296) (lf 2214830107) (lf 2214830107)) (lf 33539064487963) (lf 6107586627) (lf 69826438291535)) (node (lf 1351717) (lf 69823216705583) (lf 136903762026697) (lf 141304224751841)) (node (lf 3288703013) (lf 15235375299) (lf 53332690034775) (lf 3408183))) (node (node (node (lf 954862087519248530) (lf 109962437656616) (lf 954862087519248530) (lf 954862087519248530)) (lf 828761849185206420) (lf 15906480331) (lf 61029808365639)) (node (node (lf 12684861589) (lf 119860995244116) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 12544200349672429731908) (lf 1859795)) (node (lf 56628540137507) (lf 140200551866543) (lf 121510733439179) (lf 3326211)) (node (lf 3288719403) (lf 1630279) (lf 123710025195679) (lf 3227975)))) (node (node (node (node (lf 147339658756124) (lf 3375457) (lf 147339658756124) (lf 147339658756124)) (lf 35737416605737) (lf 1035945575865442498) (lf 53332555800609)) (node (node (lf 12416376969) (lf 139650057355316) (lf 12416376969) (lf 12416376969)) (lf 35737953558569) (lf 14966989007) (lf 13355938164705535475754)) (node (node (lf 14966579355) (lf 139652607492186) (lf 14966579355) (lf 14966579355)) (lf 106115557187741) (lf 999917878962176198) (lf 139104127525053)) (node (lf 101716168335525) (lf 141300197744817) (lf 68725718605853) (lf 3195157))) (node (node (node (lf 5570207763) (lf 3506547) (lf 5570207763) (lf 5570207763)) (lf 3691405331) (lf 1663051) (lf 9445746397716005191840)) (node (node (lf 50031738707987) (lf 117660227125306) (lf 50031738707987) (lf 50031738707987)) (lf 16711622839) (lf 114912791199944) (lf 139104127639757)) (node (node (lf 2617548835) (lf 2031736) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401697948) (lf 123709622509781) (lf 140203773386943)) (node (lf 129204227498147) (lf 5033730115) (lf 139103053766861) (lf 3211559))) (node (node (node (lf 46732801187861) (lf 3506557) (lf 46732801187861) (lf 46732801187861)) (lf 33538661834773) (lf 1053962173398221003) (lf 15504007331)) (node (node (lf 4093911069) (lf 136352327729216) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051482) (lf 14295916739) (lf 131407411994799)) (node (lf 3557105701) (lf 106115691405495) (lf 15101272265) (lf 1157564759124410592)) (node (lf 11879686315) (lf 5704818755) (lf 69825498701911) (lf 3391803))) (node (node (node (lf 1252030385236402194) (lf 126455112319016) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 11437260579666835947558) (lf 14832738501) (lf 130857387704518)) (node (node (lf 2214846491) (lf 1736788) (lf 2214846491) (lf 2214846491)) (lf 35738222026805) (lf 121510599237829) (lf 2039929)) (node (lf 100616656707747) (lf 7084410014100092207262) (lf 122610245066907) (lf 3514795)) (node (lf 7449468971) (lf 47834057990211) (lf 140202833862863) (lf 3244363)))) (node (node (node (node (lf 13691617436) (lf 3514795) (lf 13691617436) (lf 13691617436)) (lf 106114751783081) (lf 48933703852103) (lf 12986944728738332016672)) (node (node (lf 12416360585) (lf 116560447045686) (lf 12416360585) (lf 12416360585)) (lf 66524816023605) (lf 16040714443) (lf 130307900137643)) (node (node (lf 8191210140627843104918) (lf 136354475212896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021045) (lf 999917328870719638) (lf 1153060608667254972)) (node (lf 828759099802173604) (lf 106115557105825) (lf 68725987057741) (lf 3211543))) (node (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 12175256455500821782594) (lf 1859683)) (node (node (lf 120407060603027) (lf 1523770) (lf 120407060603027) (lf 120407060603027)) (lf 12416622761) (lf 1728595) (lf 130307833036972)) (node (node (lf 11208532131) (lf 139654620758136) (lf 11208532131) (lf 11208532131)) (lf 35738356244535) (lf 123709622509769) (lf 1153061708313116862)) (node (lf 129205167055019) (lf 97322144410151951708749891) (lf 123709890928797) (lf 3260715))) (node (node (node (lf 12147925139) (lf 3408255) (lf 12147925139) (lf 12147925139)) (lf 11363464596172608782356) (lf 5436448837) (lf 893027)) (node (node (lf 6241624093) (lf 117661166649416) (lf 6241624093) (lf 6241624093)) (lf 103916399648923) (lf 14430134419) (lf 140203773452463)) (node (lf 99517413499043) (lf 106115691372719) (lf 52233044189211) (lf 1157563659344150720)) (node (lf 11879686309) (lf 112713432342723) (lf 69825364451415) (lf 3375425))) (node (node (node (lf 14429642899) (lf 100067638165556) (lf 14429642899) (lf 14429642899)) (lf 11437260579116744491030) (lf 1695823) (lf 1071983720075411622)) (node (node (lf 2080595991) (lf 119861129461846) (lf 2080595991) (lf 2080595991)) (lf 33539064504349) (lf 8117540287063797563540) (lf 17181909176)) (node (lf 127005875314855) (lf 35738356260921) (lf 999920078253867162) (lf 3195149)) (node (lf 11879702699) (lf 113812943986883) (lf 122610245099679) (lf 3375445))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x247a4a1c0e3003d 0x251647c89090a46 0x251e29885271201 0x251c476852b11e1) (w 0x1a044934945928a 0x220a4a4c937128f 0x23824a5c2950532 0x237a4a6c52b0a5a)) (q (w 0x25364a689010a6a 0x253e44d82a310d1 0x140a4a8c29f1135 0x5fc33d495380d6) (w 0x146a4abc40912ab 0x5e433d4959810a 0x257615980ae92b7 0x257e37c829911a9))) (q (q (w 0x1c244b0c77510a5 0x25963c5802492c7 0x943b2884b0f15 0x5bc0b88967800a) (w 0x5c622583d082df 0x102428b496987fe 0x25b6184870a92d7 0x25524b7c34d0e51)) (q (w 0xc4c17649558de2 0x18042be4971847e 0x1adc00f4973889e 0x1b7c4a449758d72) (w 0x25e63a1873892ef 0x1df23e6c85d0f99 0x25ee00b87611092 0x1144354497d800a)))) (q (q (q (w 0x1d84002497f8cb2 0x5c3b3877e8ec3 0x7a4c0c78b0eff 0x1a9435581e908de) (w 0x261619189749307 0x25ea4c3c5b7003d 0x1ffa4bdc00502b2 0x194c37a49898ef6)) (q (w 0x1dcc3e3825e9317 0x263e1fa88e0931b 0x15fa4c8c989100d 0x181c3a04993818e) (w 0x14c278499586e2 0x1d4039816e932f 0x26660d882ee82df 0x266e37982df0afd))) (q (q (w 0xa124cec46f0e31 0x11bc2c1499f856e 0x268e0dd82f29343 0x269623781dd003d) (w 0x1a524d3c2110059 0x1aaa4d4c6430d5e 0x128c01649ab8382 0x128c4d349ad8dbe)) (q (w 0x134c29d8518934f 0x1d943228004935f 0x11b44ce47678ece 0xc96192801e933b) (w 0x26c6116830104b9 0x1c6a3dfc8290f7d 0x26d63a389b38652 0x26de26985390a35))))) (q (q (q (q (w 0x19ea3f7c83b0fdd 0x210c43049b98812 0x26da4dec80b1377 0x1dec3ea49b78812) (w 0x1c324dfc2d50fab 0x17f428f49c18b1a 0x271642e885a9387 0xb0438149c7907a)) (q (w 0x272e42888009393 0xa223bbc7771009 0x1be2402c23d054e 0xcac00f49cd938e) (w 0x1dcc41f86f8939f 0x1f2a4e9c80113a3 0x16a42bf47cb8ef2 0x275e3a886fe93ab))) (q (q (w 0x27524e8c9d10f8d 0x17fc28f49d589aa 0x14dc2f9851893b3 0xa9414349db89a6) (w 0x173428c49dd847a 0x27862e8872a93bf 0x1bf24f1c7cd0f89 0x134c28d49e58a8a)) (q (w 0x1d2c15e86fe93cf 0x27ae3aa86fc93d3 0x20fc4f6c851109d 0x27c616386fe93df) (w 0x27ce2fd844f0b09 0xa1a4fac2fb0e19 0xa1a4fbc23d0556 0xc7c17649f9848a)))) (q (q (q (w 0x1dec42d872a93f7 0x1434247872693fb 0x2806228858293ff 0x1c0a4fec9fd0f89) (w 0x212c3d44a038a9e 0x9405d878b0f53 0x281611f82ec8f17 0x281e39584910e51)) (q (w 0x282642088430fc5 0x1f0c3d3c8490f4d 0x1dd63ba88408f87 0x1472505c3e509f9) (w 0x26ec3944a0d8812 0x208642888209377 0x1f1a507c5e90a31 0x121439347c790a2))) (q (q (w 0x284e3e387e09423 0xb242dc98910b5 0x271440b4989841a 0x20160bf8804942b) (w 0x1ce250bc4090ced 0x286e3028a198dba 0xbb250ec5d70e55 0x19e250fc24506da)) (q (w 0xd5c4fc4a2182fe 0x288e4b0880293f3 0x27724b0c9610f91 0xad438149dd86c6) (w 0x289e3678726944b 0xbca514c3290e39 0x214440c4a2b818e 0x136c50748019002)))))) (q (q (q (q (q (w 0x28b60638584941f 0xb5a517c6f10d49 0xcf450e4a318602 0x943b887929467) (w 0x8fc189826a8ee3 0x28462418a108f27 0x28d63ce88490f5d 0x1c82258c4b108f9)) (q (w 0x15243814a378b8a 0x1c0a51dc2c31473 0x21744034a3d8586 0x29064c8850c947f) (w 0x1432405c8431015 0x290e50e89bd937a 0x1caa522c3f50bae 0x29262eb8a47868e))) (q (q (w 0x1432525c9c51099 0x19da3bdc77b100e 0xb0c37f48078ca6 0x293e0b58678949b) (w 0x272c41f4a518c7e 0x29560b5827694a7 0xa2252bc3ef0cfd 0x8fc4c54a59830a)) (q (w 0x2976202851c94b7 0x1be252fc1770511 0xa7c37c4a618532 0x279e29e89e694c7) (w 0x9b2532c4070ced 0x4c40574a678652 0xd8c39e4a69858a 0x261e2dc898694d7)))) (q (q (q (w 0x21be341868510dd 0x21bc471868d10ed 0x2394346887890df 0x29be196871c94db) (w 0x1b02538c47707d5 0x1b0623d801f0b86 0x19e2539c2ad0509 0x60c33d4a758306)) (q (w 0x273e19689ce94ef 0xab453cc17f0349 0x29f626a857e94f7 0xcd619b80190669) (w 0xcde1e1846b07d5 0x25f23f9c8490fe5 0x20aa53fc43d0872 0x943688791102a))) (q (q (w 0x20ae26d89f28da3 0x1c224f9c3090e19 0xfd42864a818d5e 0x1d863b187609507) (w 0x5a3b1c9631081 0x5fc146477d8efa 0x8b417b825c9083 0x8ac13c4963853e)) (q (w 0x26064c08024950b 0x1f423b2c84b0ec9 0x1c2a4ddc2771376 0xcfc13c4a878d5e) (w 0x2a2e357870e9513 0xec2546c4cb0ec1 0x8f41354a8f854a 0x288c3874a918556))))) (q (q (q (q (w 0x1c3e260859b09e2 0x1f92549c5d70e4d 0x197437a47798ef2 0x1f961a189e08cbb) (w 0x1c7254ac4550b09 0x61433d4a978b5a 0x2a6e0c2867e9533 0x32254ec4c109e1)) (q (w 0x173c30c4a9f89c6 0x2a8e26084ee9543 0x32a552c3d909dd 0x28fc41e4aa7809e) (w 0x29065208a9c9553 0x1c32312c6250df9 0x26442774aab85ea 0x13041fa83d90a1a))) (q (q (w 0x202442888309323 0x2abe04280ae955b 0x13c2558c6530d45 0x1ddc27749d393a6) (w 0x210c3e84ab390c6 0x2ad61c0861a8fa3 0x97255bc22b04b9 0x292c3934ab982ae)) (q (w 0x292c3864abb8e12 0x21643e5825c957b 0x27ca55fc70d02ae 0x20fc3b9c773109e) (w 0x2b0e180870c9583 0x1612562c2b70e05 0x1bcc228897f05ce 0x240638a9485cf)))) (q (q (q (w 0x2b1e269896a952b 0x29aa40ec81f1039 0x285430d481f8e8e 0x1e363c680249593) (w 0x5be13c816f04ed 0x2b2e17b822d04bd 0x1396003800b09c9 0x145a566c3430e51)) (q (w 0x90c37a4acf89a6 0x294e52984ee95a3 0x1bd2569c33d0509 0x11c1764ad5849e) (w 0x2b6616283a695af 0x1f4a026c04d0191 0x21428c47d38fce 0x2b1e29c8ac695b7))) (q (q (w 0x208a56ec2cb14d9 0x91437a48239086 0x2b86369873895bf 0x267a401c8431005) (w 0x8b412e4ae3830a 0x1e3c41487a295cb 0x1d7a573c02500ee 0x2ba63a0873906ba)) (q (w 0x2ab63768aad0a19 0x1e22575c3c308a9 0x3942c147899092 0x1904321892495db) (w 0x16041e6845495df 0x46428f43cd8afe 0x2bce34188de95e3 0x2bd61ba86070e79))))))) (q (q (q (q (q (q (w 0x2bde269853b0a01 0x2be6116822b1131 0x1bfa57dc1e10665 0xdd439e4afd8596) (w 0x14bc2618aa495ff 0x2c0634188f2954b 0x1862581c36f0e75 0x1bb220ec41d0836)) (q (w 0xcfc13b48319062 0x2c1e14b8b058466 0x22f645e82fb11a5 0x2c261b08081050d) (w 0xde2585c5231545 0x741994b0d823a 0xe441424b0f8036 0x12042864b11873a))) (q (q (w 0x7a589c5d50c3e 0x7a58ac5c10b86 0x2a9a58bc5c70b8a 0x1bd417582f106d6) (w 0x195c54c4aa7848a 0x2c662f3872a9533 0x35c30d4b1b86aa 0x214c40d85a10e1a)) (q (w 0x3944ce801e9037 0x29f458ec57d03d2 0x2c7e26a85b30e3a 0x2c8600d80190d7d) (w 0x226a591c1850519 0x25bc3948b258686 0x8cc1a682d6964f 0x2cae0bf82849653)))) (q (q (q (w 0x1af23f6c8490fd9 0x260a35dc6bb003a 0x1af617982eb01ca 0xf424c1c4c911dd) (w 0x1d543824b2d889a 0x2cc626d86f4965f 0x2b5a599c5fd0e81 0x7041754ad7849a)) (q (w 0x2cde3638726966b 0x1c0a59cc4b50c69 0x213c3854b3b8ab6 0x3c21a484f90a2) (w 0x2cfe2c68708967b 0x2d06007855b015d 0x2d0e0a4814705d5 0x59a5a2c00f014d))) (q (q (w 0x156c3824b478282 0x2d2e18c871a9693 0x201a5a6c1bf05d5 0x20ec3f54b4f8812) (w 0x28be51782ea8fd7 0x23ba3b2c7650009 0x13242864b518b1a 0x20543c24b538bbe)) (q (w 0x37412f4785802e 0x7f40fd827696ab 0x2d66188870c96af 0x17cc39e45a18b42) (w 0x2d760ee81c496b7 0xbaa3c4c7890049 0x13244764b5f8372 0x2d8e08b82ec96c3))))) (q (q (q (q (w 0x692427c84f107d 0x21444124b65801e 0x1f2642187c8904b 0x2c25b3c9cd1525) (w 0x1dd437c4b69801e 0x2db60cc842e96d7 0x209a427c84f0df1 0x194c33f4827905a)) (q (w 0x194c36a86a296df 0x104433f4b71889e 0x2dd600780ae96e7 0x172c5bbc01d0675) (w 0x9145954b7981e6 0x2df60eb822496f7 0x2dfe0ae81610389 0x1e4a575c46b15d5))) (q (q (w 0x1d445a54b81857a 0x2d1e0ec8b469697 0x298a5c1c65712b5 0x195c53b4a638a56) (w 0x27ee11f89fa94ef 0x2d02584c2af1611 0x91c5914b418596 0x2e161658b489647)) (q (w 0x26aa54ac4e31529 0x1da400249ab8cb6 0x1dae3b580048ed3 0x123b6c76d0009) (w 0x1e0c00b40058ede 0x1e063c080168edf 0x9200bc787002d 0x1e4401247838f1e)))) (q (q (q (w 0xefe3f483be804b 0x1bb23c3c8350dd9 0x20cc376478f905e 0x1fa641b86ec8f23) (w 0xefa376c8390dd9 0x1f9c3ed43bf905a 0x1f9e42e880e8fb7 0x1f5a3c7c85d0f1d)) (q (w 0x214440847d790a2 0x20464288830901f 0x1e723c8c8430f21 0x21243dd479d9092) (w 0x1e5e42587968f77 0x1fd23dec84b0f79 0x20ec3cc47f59096 0x1e8641d87a08f33))) (q (q (w 0x1daa3b4c83b0ed1 0x20a43b7476b9052 0x1e0e41487828edf 0x923b6c8150ed9) (w 0x1f743d24025902a 0x1ed63ee87b48f4b 0x5a002c7dd0009 0x7fc5be40178fba)) (q (w 0x205629289908fbb 0x1aaa387c5230e1d 0xf42414c6a303ba 0xa7455c482d88a2) (w 0x7940b1482f845a 0x194418c26f04da 0x16d4414801e9067 0x55c4d848358ad6)))))) (q (q (q (q (q (w 0x1a8c41486c2906f 0x222429588949073 0x90c419483b911a 0x21c1434833800e) (w 0x20d62d888349087 0x29b2424c83710fd 0x514135484b9406 0x19da428c2410dea)) (q (w 0x46c045485d8caa 0x2ae61f0842c9323 0x1bd25bec3e50859 0x1bd25c3c4d70cb2) (w 0x2e2e32d8b898482 0x1caa5c6c0270c19 0x1abc4974b8f869a 0x22c452388989723))) (q (q (w 0x2e5608b80c89727 0x24d25cbcb8f1151 0x2e3c5924b998d5e 0xd3444d4b258e56) (w 0x2c945c94b9b8686 0x2e4e2508416964b 0x127435588290385 0x60c33f4b9d8056)) (q (w 0x82c107814c973f 0x1b4193826c9743 0x2e8e340890280db 0x1a2c43a852b10e5) (w 0x70435e48738df2 0x341e5851a8d7b 0x125c2508432974b 0x2ea6303802c974f)))) (q (q (q (w 0x8cc13b4bab8c0a 0x24342e78916975b 0x175c47f49179246 0x177c4804baf8ba2) (w 0x245e48b8baf121e 0x21a2417c2f7105d 0x21fa5d7c867052a 0x2ebe5d7829b0542)) (q (w 0x2ec643682a11105 0x2ec4151829f10cd 0x2ece264850e9763 0x25925dac64712cd) (w 0x27f441747a98f52 0x1ebc09349fd8686 0x2ed63228bb4976f 0x222e44585cf1111))) (q (q (w 0x13ba5dcc6411021 0x2ef62cc8bbb87b6 0x121c1fe80050fe1 0x49c3b787b2890f) (w 0x49c51a8076977f 0x28d607c80b5016e 0x2e3c5e0c81110bd 0x2f1616487009787)) (q (w 0x25d23d0c7a10f19 0x2f1e38c871d065a 0x121e3208647090d 0x1eaa5e4c2b70dfd) (w 0x204405c822f0ed2 0x1434287848701fe 0x1ea63d480b89797 0x1bf25e6c22d1021))))) (q (q (q (q (w 0x1e5402c4bcf8ab6 0x1a2c43b4bd18ec2 0x159c5e5856490ef 0x273c38d4bcb901e) (w 0x171c2e28bd392ea 0x154c3804bd5978e 0x2f663cc878097af 0x25f25edc5531789)) (q (w 0xadc3804bdd816e 0x1dac3cd4bdf8aa6 0x1e5402d4be180b6 0x2f96321881097c7) (w 0x9e25f3c85f0e4d 0x1e643d54be9869a 0x3dc5f5c0bb00b6 0xb5c1c480cf0066))) (q (q (w 0x14a446e4bed84be 0x14944704bef8a46 0x20f25f7cbef11e2 0x55412e477b8ef6) (w 0x2141434bf185fa 0x2fd615086f897e7 0x285c252811b0c15 0x18625fbcac7136e)) (q (w 0x13f2255c58b0956 0x133c4084bf98a7a 0x14f456d4bfb8c9e 0x13443b44bfd89a6) (w 0x2f162a48bc497ff 0x2fc24f1c9e3105d 0x1f6c4324bf1845a 0x7c1e18aec9803)))) (q (q (q (w 0x14142a7847907ce 0x7a426a85b30a02 0x2e560208b9495db 0x3bc00f899d0b06) (w 0x7a426a8b1f15da 0x2bb62d9871d0e32 0x2baa58fcc0105ad 0x25d438d4c03893a)) (q (w 0x16dc2dc8bd2980b 0xcc5f54bd3978e 0x1c6458e857e97d7 0x1e643c64b1d8e3a) (w 0xcc067821500b6 0x97c16b83870712 0x1e2e0fb878a819f 0x8b41a182f717d9))) (q (q (w 0x217c3eb88610f92 0x14125f6c8650ef2 0x267423c8583172a 0x33a196c32d139e) (w 0x33e116834305ee 0xb5a438c68b10e1 0x97a5cac25f01a2 0x301e11682ff00ae)) (q (w 0xe22604cbcf14d9 0x143a605c2f70246 0x6dc3524c0d8982 0x1e42607c9750cb6) (w 0x10d2608c4c50c9e 0x16e45374c138a8a 0x305616483a894df 0x6ba60bc5231539)))))))) (q (q (q (q (q (q (q (w 0x1da43df8c199822 0x1be23dfc7ab0f5a 0x284430c4c1b8a62 0x2d5c3d08078983b) (w 0xf5427747a184f2 0x151c28b43d5898a 0x2cc2bf4c1f8812 0x308e32189309843)) (q (w 0x21e4612c68b126d 0xb2614cc09184f 0x102428d4c2b8822 0x30be0428c2d8a8e) (w 0x30c646d833f115d 0x277a619c4c11219 0x217c13c872b00e2 0x21445649df8f9e))) (q (q (w 0x136c2a4851913be 0x2874395890b0b9a 0x30d63e287c7138a 0x1d9261bc1470385) (w 0x246a61cc4c5098e 0x175c6064c3b8d8e 0x1d9e3238766987b 0x1d9261fc4090a3d)) (q (w 0x2c721eac77d07aa 0x1c6438e84d5065a 0xf544b2432d8b66 0x176c60e43d58f12) (w 0x31063e48836983b 0x123c2864c4390a6 0x27fe2f289fe988b 0x301c12f80550175)))) (q (q (q (w 0x152456d4c47845a 0x15c1314c4989b6 0x1f12626c1571897 0x26fe5f881cd137e) (w 0x98a627c7a70ef9 0x4c0aa80bb00aa 0xb5409e8693035e 0x1f243c887d505ae)) (q (w 0x31461168853109a 0x7dc16a8c410fb1 0x2ea629c22d0602 0x97c3b780330f5a) (w 0x143a62ac22d17e2 0x23b262bc4cd0072 0x6ba62cc89f1892 0x2efc30f46918d22))) (q (q (w 0x176c60e8a110b3e 0x13f41e0800c9423 0xa1c4f382470492 0x55413149e7810a) (w 0x98c029850082ab 0x28444b24bbf82ae 0x13342874c5b8efe 0x14f44f34c5d8062)) (q (w 0x215c40e861a93cf 0x31865ec805a98bf 0xb5a4dfc22d137d 0x217c3e487d718aa) (w 0x2594629872910c2 0x1c2c2cf89bf0efe 0x177411683011586 0x15244ef4c538bb6))))) (q (q (q (q (w 0x314c47689ed09b6 0x318e2ae822d0bae 0xb5c07f859f18a9 0x27b43eb82791586) (w 0x218442f87c90fa2 0x8b41808c630e56 0x1f545ca4c558aba 0x1684429884d0f92)) (q (w 0x314c5cac22d0602 0xb5c0198c6098a7 0x217c3e487d704be 0x26fc629872b10c2) (w 0xc04561870b0b3e 0x204a629cb95045a 0x1f622d3c5a70ede 0xb5c409c25f0f92))) (q (q (w 0x26fc2d380d301ba 0xc04561870b08ce 0xe405d4c61845a 0x292c395403981fe) (w 0x16342e88ac318c7 0x319e07680b098cb 0x186c3c480d5176d 0x166c5a84bb7983a)) (q (w 0x31a626d8c2e96a3 0xb442458bb50f21 0x1f9c2b38565016e 0x1c2a168c853109a) (w 0x8cc5f44bb58d6a 0xd441a7896497d3 0x1c2c0e682d498d7 0x6a43524c6d8606)))) (q (q (q (w 0x1ef63de81ae98df 0x2d52638c4670efd 0x40c3c542ff85fe 0x97c16b82d500aa) (w 0x1a2c43a478b845a 0x226c5fe88ca90eb 0xbfe11682fe96ab 0x31ce4658bfd1735)) (q (w 0x186a63ac1870cfd 0x1eca63bc61f08c2 0x19e23d9c1270f06 0x45c2c14c79830e) (w 0x31f6345887c98f7 0x159a52bc16b14ad 0x196c37a4c7f816a 0x2fb2641c2471903))) (q (q (w 0x163c63f4bed853a 0x138c12486f48b1f 0xac43a888ac98ff 0x31ee63d857c990b) (w 0x2352643c49b08a9 0x97a644c3430ea2 0x32144254c8b85ea 0xd0c1a68c8911b2)) (q (w 0x552642cc29184e 0x23520aac22d05fa 0x303c57542fd97da 0x250c0648029001a) (w 0x11ac1e1806900c2 0x15f453e850109fa 0x16cc39585cd0aa6 0xb3436282fd09aa)))))) (q (q (q (q (q (w 0x309c3a8855d09ce 0xbf43944c0f9852 0x139c6148751181e 0xbf6642855d184e) (w 0x212e46c82c91095 0x1f343eb87df019e 0xa4c13c89df186a 0x26bc0388bfd115a)) (q (w 0x17342ee890b0a76 0x8b43958a1d140e 0x212a067c4d509ce 0x321417e80cf17da) (w 0x33e61384e70aba 0x1caa17ec4950971 0x1f9446a453b8686 0x30a461387511222))) (q (q (w 0x1d845fd81ae8fbf 0x54402d87950f76 0x2fc409282150066 0x97c57282d705aa) (w 0xbdc14e8389070e 0x8b448888d50686 0x154c56247e58fae 0x1f243bc87e49097)) (q (w 0x1f7c430885f10ca 0x139c6138c290ea2 0x25aa067c0cf1272 0x301c3c547df8a8a) (w 0x22a44ef87c70fae 0x241c26d8c490a92 0x28743948a070b9a 0xd0c17b829d0e56)))) (q (q (q (w 0x157411688f711aa 0x5443df8c468f17 0xb545f882150066 0xe1c12f8ae505ae) (w 0xd0c17b829d1816 0x1f2411688f711aa 0xeee1dd83fc842b 0x21943eb87790429)) (q (w 0x15743c5886110be 0x23542e889fc842b 0x8563a882151222 0x24e23c5c4c10a19) (w 0x309c61480cf042a 0x1a1449340cf90f2 0x1efe2a98702842b 0x26be61387e58592))) (q (q (w 0x14324efc9ed13bd 0x212c5cd4ae58996 0x13542c38bbe9097 0x27b44668ac30aa6) (w 0x218442f8bed0f92 0x8b44258c650e56 0x31ca425c4e70602 0x135448b4bbf8686)) (q (w 0xa4c5aa4bed89a6 0x2fac16b4b55853a 0x21343e487d504be 0x2d545ca8c5310a6) (w 0x17442ee85d7177e 0x139c4d7884b0b9a 0x33c1808c27045a 0x26be2cd88f69097))))) (q (q (q (q (w 0x1ecc30d4b559586 0x1872508ca11177f 0x1ec46358127090a 0x15427487910ece) (w 0xd44508815704c6 0xc043e48343069e 0x23dc6268727045a 0xc0442987c9135e)) (q (w 0x207442689c5045a 0x249a242cb5510ae 0x2444472890718d2 0x1872274c6cf1152) (w 0x1dc43d987fd095a 0x23dc291852f09d2 0x540aa89af176e 0xd341a884850026))) (q (q (w 0x214c3e48343069e 0x207442689c50e4e 0xb42009cb5510ae 0xd3c1a888f70986) (w 0x163442689c50e4e 0x97a009cb550026 0x3164477415592c2 0x2444624890685a3)) (q (w 0x17342e885d71152 0x2b0a009c013069a 0x27b45aa434f92c2 0x3152242c72b10be) (w 0x23bc1688293172a 0x12142eb85cd18ca 0x2ec0a88c4a85a3 0x1eb462884c71872)))) (q (q (q (w 0x943c189650f82 0x7dc16b88530f92 0x8b442687d505aa 0x2b0c42689c50e52) (w 0x17742ed82d10b36 0x4c6328301090a 0x21e40678c271096 0x33e3e4825e8027)) (q (w 0x2bdc16b80531025 0xb4611685870abe 0x2472242c13d0d21 0x1f2441740138026) (w 0x1402274cac310a6 0x14022afc4d50b66 0xc403c45db8a7a 0x134c29c84fc8c3b))) (q (q (w 0x1b3e009893a8d23 0xf9a3b3cc5f1585 0x224a3d8c3c308d6 0x14fc4b546cf8d9e) (w 0x212e22484b69027 0x2f924b0c59109dd 0x5c3fe496b8992 0x26be2de871c802f)) (q (w 0x3014195c32b1629 0x134c2804a11978e 0x190c3c84af78b7a 0x2f1c2e18a1096ab) (w 0x2e562aa86fc9423 0x1b3c5368bb78eaa 0x27f446a4beb984e 0x1a3447249fd97d6))))))) (q (q (q (q (q (q (w 0x14025f5c9eb0aaa 0xcca603c4d50b52 0x1c740758c0f83d2 0x30a62d686370e32) (w 0x2594349813d0f79 0x158c0fb82170f1e 0xb5416b8729070e 0x1f1c3ea89c50fc2)) (q (w 0x17842f1882f0f8a 0x8b41668c291222 0xbdc1a1874f0b9a 0x24e42ac88d5053a) (w 0x309c36789fd17d6 0x85e3a786fc827b 0x4c431b45638ab2 0x4f42b1887c8d27))) (q (q (w 0x16a09ec6cf184e 0x21623dec0b7016a 0xac459747db8fb6 0xd341a188a911aa) (w 0x241c2768c0c93fb 0xe40ab8bc504c6 0x1d545ef88f70b26 0xa7414988d51152)) (q (w 0x119c3b787ad1882 0x1c2c63682d701a6 0x202c4f687d71586 0x1cac430885f0f92) (w 0x1564180822d13fa 0x27f62ac89fc89db 0x31842ef82d1120d 0x310c47b83011586)))) (q (q (q (w 0x1d545ef42d18c1e 0xa7414988d51152 0x2592149c8f705a2 0x1ca4503810303ee) (w 0x1f544e282d505ae 0x26fc3bf88370f8a 0x2b0c38585a30b4a 0x3062168c301045a)) (q (w 0x1e3401287690f82 0x54402a810303ee 0xb5416b8729140e 0x27144d8825f17e2) (w 0x214c42687c90faa 0x40e180822d05a2 0x40c14e89eb11a9 0x13b44fe85590526))) (q (q (w 0x54606985a68207 0x4f436781031849 0x4e40e581ae8207 0x72e2938c0c827b) (w 0x159a081c10310f1 0x178439341f78986 0xb462f08a268527 0xc92276c00f0861)) (q (w 0x7e413d406d80da 0x1b743a045e184f2 0xaac14248378c0a 0x191c1178810937f) (w 0xc3e1878bb493fb 0x1e424bdc15312f5 0xbaa513c647045e 0x1ba412e4b2f86da))))) (q (q (q (q (w 0xbb40ed82f2976b 0x9e44c687ce978b 0x2f7e0ee82f0931b 0x7a5f5c3c1082d) (w 0x1c64190832308f2 0x2bb657685b30e3a 0x2c5c00f84790e31 0x30a63e986ec9833)) (q (w 0x306619083231831 0x30d61978331003d 0x259e1fc83fb12cd 0x4ca61cc06b04d9) (w 0x26464c880a70222 0x160a620c11506ed 0x1e3c4264c43893a 0xd743a5873c988f))) (q (q (w 0x313610686789897 0xbf621882fd0869 0x2c4056810d0265 0x314e2ac86fc98a3) (w 0x1c0262ac5590e05 0x191c3b04c598596 0x45c1774c5f8c8a 0x198c2774c61823a)) (q (w 0x27b438489cb1022 0x31961a382768cc7 0x1a92560cac10df1 0x2d5c3944c69837e) (w 0xc1412e4c6b86a6 0xd7c145415982b2 0xc044274c7382f6 0x32263a9871c990b)))) (q (q (q (w 0x84a646c5ed0e79 0xb740e14c8f843e 0x37c06d8a9c85bb 0x36406a8a9c9923) (w 0x2a8a648cc910712 0x1ce2230c45f08c2 0x149c54e4c938e8a 0x302e1a08c0a992b)) (q (w 0x143a64bc78f1079 0xedc21f407580ea 0x326e357884e9933 0x3276137838d04e1) (w 0x1be24f5c55913d5 0x13542824c9f8a4e 0x982651c5b31943 0x199c1304ca58cc2))) (q (q (w 0x1bb43bb87cb09e6 0x2aa428846678fd2 0x41c39547778df2 0x1e22083c35504f2) (w 0xb2437f47cb8d96 0x150410b47e98ea2 0x329e10582f2842f 0x1da2654c9ef14c1)) (q (w 0x4340454cab87ae 0x17941f9850c995b 0x1be4504838887e7 0x282618483868bcb) (w 0x164c2ef8c6313e5 0x63e0c78a0898c7 0x1f443bc825d04ee 0xa4443088650f92)))))) (q (q (q (q (q (w 0x32be18483470456 0xbca658c7490df9 0xdea659c1bf06de 0x166c5614cb58422) (w 0x32e60be867c996f 0xc1412e81cf070d 0xc162c9870c839f 0x12b265dc31f04e1)) (q (w 0x2042241c6210906 0xe1a310c237098e 0x4dc12e41f183e2 0x7e40f8413b8276) (w 0x7e62c3870883e3 0x283a0c5c20d0315 0x32fe0428cbd8a86 0x1caa660c2030449))) (q (q (w 0x1d0207dc0fb01fa 0x1a8a07ec6d90c02 0x143a661c57d094a 0x1caa662c4c90b9e) (w 0xd2c4c04cc78bbe 0x332e36286a49993 0xa32666c0890519 0x173c2864ccf80e2)) (q (w 0x2e52668c3f50992 0x1b4c39d4b958e9e 0x194c36b8c6899a7 0xd3e1a789b098d3) (w 0xd8c66ac2ad0515 0x54c117826099af 0xab41ab8b7a845f 0x28463a98a1099b3)))) (q (q (q (w 0x1236288848d0a1d 0x25ee1ed83d712f5 0x186266dc7450e31 0x7640e14cdd8bae) (w 0x2dae14c8b6a99bf 0x892670c0e50191 0x76c16e41e183c2 0x338e2a880a885bb)) (q (w 0x33961f2855109f9 0xbba673c5df0e4d 0x2b92674c0f301ce 0x167430d43b5876a) (w 0xa4413b4ae5824a 0x200454e4ceb8456 0x2006291805715ca 0x310e26a8c4314f9))) (q (q (w 0x325dac6651769 0x19e433b8403030a 0x3ec0f9896499db 0xe22677c729140e) (w 0x1dd43bc86f90c2a 0x179230ac85310b2 0x1c34308c6130c22 0xd9439d46138c2a)) (q (w 0x33c63a386158dbe 0x19ea679c3670e79 0x5f433c4cf58806 0x25d4198871c99ef) (w 0x40406987a899f3 0x32a3d4c5690aca 0x8fc61c40e181c2 0x2ffe2678bfe99f7))))) (q (q (q (q (w 0x33f623d80f3003d 0x138c67fc4e10019 0x340e33288109a03 0x3416125824d0019) (w 0x1c9c286848f07f9 0xc7400f4d078bae 0x704354431b8636 0xa240c58286863b)) (q (w 0xc7c11f82ea8317 0x10cc5f584349a13 0x342e0bc81a097d7 0x187a686c06b0a01) (w 0xfc0454d0f895a 0x622688c0b1015e 0x2f046634d139686 0xb1c0d24d158992))) (q (q (w 0x34661e283e69a2f 0x12b268dc0c70b05 0xab41434017802e 0x31c1784d1d8de2) (w 0x34863a2871c9a3f 0x1c2a691c4510af9 0x138c4c94d2585f6 0x28fc4e289fe9327)) (q (w 0x12462488c4493ff 0x1c32622c2ad1655 0x34a61868d278b4a 0x1cac695c1050a1d) (w 0x34be115825e9a5b 0x1c0a698c0d90711 0xf1c20a4d338596 0x34d62e88a46882b)))) (q (q (q (w 0x30f269bc58d1501 0x8f44df4c3d8a46 0x34ee2ad89c89a73 0x1c2269ec2ab1675) (w 0x1d1c5144d3f8b36 0x15440358b689a83 0x11c2bf4d43857e 0x351e0bb82849a8b)) (q (w 0x14024e1c4db1385 0xc7c3904d498aa2 0x35360a081629a97 0x2f6a6a7c52b1989) (w 0xd1c6754d518e96 0x3556180870a9aa7 0x355e03582bf04dd 0x3566122836d0509))) (q (q (w 0x2ada6adc4d30de9 0x166c5854ab78522 0x357e2ea850c9abb 0xb26b0c3190e39) (w 0x125421a4a6594ca 0x50466f4d638862 0xb760a582dc99bf 0x30da20ac49b0829)) (q (w 0x7342424c37840e 0x12161228b2e839b 0x31ca57bc53715ed 0x1b4c5b74b2f855a) (w 0xc7632d831c98e7 0x2e925cfc657173d 0x12945ce4ba58dde 0xef61de8486973b))))))))) (q (q (q (q (q (q (q (q (w 0x40a243c4d313cd 0x13245e5410384a2 0x210e124884293cf 0x1462081c7230205) (w 0x83c0164bcb8112 0x359e00781a69acb 0xfaa6b4c119134d 0x35ae218843308e2)) (q (w 0x1cea6b6c2110dc1 0x1b6439c4d6f8db6 0x35ba6b9c6051ae3 0x3bc19d4d7586e6) (w 0x3a400780ac9aef 0x11dc2e54d798266 0xcdc2c2857d01ce 0x124c23484b89af7))) (q (q (w 0x35fe23985ca9afb 0x35f42c2857d01ce 0x360e34188e49b03 0x10a423e4d85924e) (w 0x164c4874429884a 0x21e25a8cb5111e2 0x36264938d878d0a 0x362e1848157156d)) (q (w 0x363639e8d690e71 0x172a6c7c0470191 0x39c0644d918032 0x21a26c9c5850afa) (w 0x55c43548499092 0x3656623870890d3 0xa445444d978982 0x2a862918aa09b33)))) (q (q (q (w 0x21fa6cdc46d08a9 0x36526cec8810466 0x122c3684d9f8466 0x1cac393856503fa) (w 0x14ea245c9c50fce 0x368e6928da19496 0x323e09f8c8f02d1 0x1cba6d2c4371351)) (q (w 0x2b32397c81110be 0x150428b4da7938a 0x36ae0bc81a29b53 0x10aa6d6c5490a31) (w 0x2c8c0064daf8ab6 0x1ec0064db18186 0xfec35a80169b67 0x1c3466e83db01b6))) (q (q (w 0x2a8c54e850d0e12 0x200c40589ed103a 0x1304430885f10c6 0x166c2eb88150a46) (w 0x218e08c8050802f 0x290a5f2c23317c9 0x101428b4a438982 0x36d608780a899bb)) (q (w 0x363a6dbc49b0ced 0x1b7c3a04d8f8226 0x36ee043828c9b73 0x36f624d83c708a5) (w 0x301267cccf90e31 0x36fe2db85b9186a 0x1e7a6e0c2090385 0x82c0e147978f2e))))) (q (q (q (q (w 0x1cb20e1c6a90d46 0x16fc00f479f868e 0x740b345bf8b76 0x370e004800707d6) (w 0x19ec42e820f0311 0x4745b14dc58de2 0xbac105874096c7 0x39c6c74dc786de)) (q (w 0x16144e1857d1b93 0x19e26e5c49f09b6 0x35a6144867b1ad2 0x7c4c384490b01) (w 0x3736191832105b6 0x2a026e7c9750d49 0x79c1394dd18b36 0x3cc19c4dd383d2))) (q (q (w 0x30e4137806d03ca 0x18ec23984b680db 0xd1c46a43398c6e 0x3594146463b9276) (w 0x180c0164c398e76 0x79c1384dd58c02 0x37661598bf29baf 0x1b26edc1e502cd)) (q (w 0x574006406d80d6 0x1bcc26b84d904de 0x134c29e85029bbb 0x16d42d8801e9bbf) (w 0x2abe1598aae9bc3 0x327a6f1c4070cf9 0x244a6f2c4c1192e 0x21da6f3c91f0b12)))) (q (q (q (w 0x1846a448778d02 0xb961728dc09bd3 0x45419081b505d5 0x1b426e0c0cb003e) (w 0x2c5a6f5c729140e 0x11bc3614ded8642 0x26ac352898503d2 0x134c4834def8dde)) (q (w 0x10e621c89809be3 0xc8c6f9c321003d 0xc5c18a801e9beb 0xbc408a80ca862f) (w 0x37e636f873a9bef 0xb26fdc5bd19b5 0x57413541bd837a 0x37fe3a88bd49bfb))) (q (q (w 0x1bc44aa89ad1441 0xd8c66b8a730102 0x171461a4a7382fe 0x2d6a66bc71b0e32) (w 0x16f46904e018e8a 0x2d7e1908b5e9a43 0x284e1c38a1304b9 0x1aac701c829186d)) (q (w 0x3646384e058dde 0x25b44f981d119de 0x214c4308a090712 0x7a06cc3090fc6) (w 0x7462be80c10892 0x15fa3f1c4d514fa 0x1a400f41d183a2 0xc9619383249413)))))) (q (q (q (q (q (w 0x327c50e83830c35 0x215c3ba89c5103a 0x166c2eb8853109a 0xe145648a1c864f) (w 0x28721bfc5d706fe 0x21144e2881d156a 0x1c341bf8c9f107a 0x14ac2eb859b064e)) (q (w 0xdfe0bf8288864f 0x7a1c1c6cd0f95 0xea41d5822101da 0x7fc1114385858e) (w 0x11ec0f1801f19d2 0x2ab23e5c751182a 0xdb43a04ab58982 0x2eac26e851e9593))) (q (q (w 0x31c63af8738982b 0x1b74677c6df0059 0x61c1b982849c0f 0x15342df85009c13) (w 0x88e0ef82229c17 0x195c706c6550019 0xb5c2c38c209c1f 0x1b745b94c2193ea)) (q (w 0x38460c28657005a 0x384e11e82a71655 0x305428f84df0019 0xdd40138b230cea) (w 0xb270ac6070112 0x147a1afc36106be 0x311270bc08709be 0x21c7074c459ad2)))) (q (q (q (w 0x12dc31e4e19936e 0x3876156837e9c37 0x19ea70fc40f0cfd 0xdac0164e219aca) (w 0xdd4666436986d2 0x387e70f800c999b 0x33346dd8e071c1e 0x2260448e069c47)) (q (w 0x1d02712c40f0019 0x1b746f14e278942 0xb42058c149bc7 0x38ae10f819c9c53) (w 0x2552716c5f71925 0x5ec1454e2f8806 0x38ce1ba802c9c63 0x14e466e4e3586e6))) (q (q (w 0x1e9e3d380b899bb 0x2d6c39c8375134d 0x150e04285430a3a 0x1cf23edc7db05ad) (w 0x19fa50dca1b1c6a 0x3432a8e290506 0xdd43998e111856 0x30540064e1186e6)) (q (w 0x36e40448b231c4a 0x36ea60ace110e82 0x385c12487410cea 0xdcc1ba8c2a9c23) (w 0x286a708ce171c22 0x2ea250dce11182a 0x305650d86050dbe 0x384639d83730059))))) (q (q (q (q (w 0x286c3028607182a 0xb40c38dba982b 0x14545cf4e298492 0x388e0c3828d1c46) (w 0x388c37882471c3d 0x181c3028e29030e 0x305439a87311752 0x286e50d86078c0a)) (q (w 0xbcc5b181db0389 0x2b1a0edc117048a 0xcdc2174ba99756 0x2f7605a8bdc982b) (w 0x285a70fc16104e5 0x2c2711c6530da6 0x1b4c3a04e2980a6 0x3c2ab80b09c6f))) (q (q (w 0x173c295850c9c73 0x5746d54e3b8992 0x10bc23483d09b57 0x130c47f446987be) (w 0x97a71ecaa309de 0x13f4029852113a2 0x2bac2c149d18a0a 0x32ea621c4d51886)) (q (w 0x11dc31e4cbb847e 0x13846914e3f88e2 0x44c023808a9a47 0x390e191801e9c83) (w 0x1d72722c2bf04d5 0x391e39087190632 0x392648485d7123d 0x2472725c6570de9)))) (q (q (q (w 0x393649d89070bae 0x1602160c2c11bf9 0x130445a4dfd8c02 0xa941354e4f916e) (w 0x31c61b18c70854b 0x394647b84c1120d 0x2b405780e900dd 0x19fc0a486f49ca7)) (q (w 0x28c61168a309cab 0x239c4848529123d 0x38c064494d929a 0x396636788be9caf) (w 0x396e08e81150b01 0x397610882090d49 0x24e272fce4d0e55 0xdc40164e619722))) (q (q (w 0x6ec0a64e6386de 0x47408a8a7c9ccb 0x39a65c8870a9ccf 0x15f272bc0411cad) (w 0x2542735c6011a02 0xa4446b494b9296 0x24024a5c94b1156 0x5940f549518a5e)) (q (w 0x39be15f826c9cdb 0x225a738c3c10825 0x2202739c8af052a 0x8f4137486990d2) (w 0xf0e1e1800c9ceb 0xb5a73bc02b06ed 0x237273cc22d05ee 0x8b416b4b019602))))))) (q (q (q (q (q (q (w 0x145a73dc8c1112a 0x138c68d4e7d8a92 0x39fe016849d1a37 0x3a064c983c30af9) (w 0x45400684e30afd 0x235465788929d07 0x322657c8a910f2 0x3a1e0738e85822a)) (q (w 0xa408a8aeb0b09 0x3a2e74385849d13 0x3a3612382490019 0x9ca747c17f0cfd) (w 0x9b2748c161064a 0x247424e93864a 0xf9c26a85b50b0a 0x3a1623b83ed0f62))) (q (q (w 0x220a74ac0510019 0x2aea74bc30105f6 0x90c64e4abb8bae 0x3a661088738993b) (w 0x224a74dc2a71ce9 0x16bc00f4e9d9586 0x242288e8a9d3f 0x3a86121800c9d17)) (q (w 0x3a2a751c6f51716 0x4640164e8b89c2 0x3a9e12581649d4b 0x1bd2754c24b0019) (w 0x4747444eab9a0a 0x3ab62fd802c9d13 0x6e43544eaf958e 0x3a9e11f8ea69d63)))) (q (q (q (w 0x24ba516ca2d0019 0x22f2759c9270d8e 0x2baa75ac70d1502 0x16cc5384eb78052) (w 0xf9c23b857c9d73 0x14dc50743e78f62 0x20cc65680ac9d77 0x61c14640b18162)) (q (w 0x45e08b8e56995b 0xb275ecc430abe 0x3afe142800d0302 0x160a57ccaf91b39) (w 0x326cec57d022e 0x6dc3544ec180fa 0x6f43524ec38cb6 0xfc0064ec58cb6))) (q (q (w 0xb62763c51b007f 0xd1c44c4ec98602 0x127c5754ecb9162 0x3b3e4a588929d9b) (w 0x9aa768c5e9159d 0x3b342be4ed382c2 0x1a044954ed58e82 0x7ac1ce819c9daf)) (q (w 0x8840a5815b0292 0x3a7674e88be9db3 0x53276dc0270dc9 0x3b140064edd82b6) (w 0x224c14a825e9d8b 0x56c0ce4edf9152 0x1a8c10586a89dc3 0x3b962cd89189dc7))))) (q (q (q (q (w 0x3b9e0168b9f0019 0x3ba646a833f1151 0x3bae480859b11d9 0x3bb63798ba11a01) (w 0x6ba777c2331559 0x6be16c82d703ea 0x1c9a0fac0e50099 0xa9c1354ef18cde)) (q (w 0x175c45b4ef3847a 0x8740f54ef59172 0x330e2278cc2843b 0x18e277bc0690a01) (w 0x3be62f785810216 0x3492619cc3311f9 0x23144a088db1732 0x3926724893e9df7))) (q (q (w 0x234277ec3471161 0x22d277fc8bb0686 0x3c0646188b90b36 0x23124ecc4db13b1) (w 0x11c0064c319862 0x22fc08188929e07 0x2e5e5cb88be9e0b 0xa32783c54d1a19)) (q (w 0x2352048c2850122 0x27cc4584f098a76 0x3c2e3868e971102 0x27d20b6c16d160d) (w 0x1d246464b079b42 0x3686161826a991b 0x2472772cee51255 0x242a786c9390b36)))) (q (q (q (w 0x3b944794eeb9dd6 0x237c4a888ec9e1f 0x514418495197de 0x8f41558e750dea) (w 0x20c60148e56828b 0x13546ce8c4315d6 0x3c460c382849ceb 0x1b925c6c02b1719)) (q (w 0xb2372c6a31dc6 0x17bc2c04e659cca 0x15dc1794f13818a 0x3c5e2cd88f49e2b) (w 0x23da78cc1c105e5 0xd1c4524f1b9e1a 0x18ec4544f1d91a2 0x3c8611588a89e3f))) (q (q (w 0xb2791c1b50299 0x92c32b8e650306 0x1284252867e9ccb 0x3c9e06282f29e4b) (w 0x3ca6453834711a5 0x3c62795ceb30e4d 0xb843544f198496 0x2cd61258b349e5b)) (q (w 0x31ec6618ee30059 0x291c4534cc389c2 0xa6c4364f2f91a6 0x24a24a7c94f0532) (w 0x2a0a473c8e70d06 0x14cc4704a838982 0x8760d8821c9e63 0x872799cf1f0e55)))))) (q (q (q (q (q (w 0xf8c6f9421d862a 0x14d44784df38e42 0x190c4994f3591ba 0x1c9c3638f2e9e6f) (w 0x3c5e78b891a9e73 0x3cee451859b113d 0xb279ec23f0de9 0x12943714f3f8bde)) (q (w 0x92c0da82f29e83 0x266619089989e87 0x18043018df90059 0x82c103867e9e8b) (w 0x3d2618b82ee9e8f 0x9ba7a5c47707d9 0x15c45e2426f82c2 0x2e6c6184f4d8de6))) (q (q (w 0x249654089249737 0x2a0601680c50b09 0xc940f54f4f89c2 0x79419d4f5182c2) (w 0xbc410481c48677 0x14c47984f53940a 0x746c84f319e6a 0x3cd6225802c9b23)) (q (w 0x37827aac44b0019 0x1ac2824f57978a 0x3d6e2d484fc9eb3 0xbca74fc5ab1d3d) (w 0x2d0c7914f5d8de6 0x25a40064f23862a 0x3cc23685ca92d3 0xbb42c28de11d3e)))) (q (q (q (w 0x3d7e0638993178a 0x15f40608445003d 0x347a7b0c4e10afe 0x3140164d1f849a) (w 0x3d9619089869ec7 0x3d9e171844b0b09 0x23827aacf551cd5 0x346a46ec8dd0b36)) (q (w 0x23744744f6988aa 0x3dae6f08a7c91bb 0xbaa7b6c7570761 0x1ca27b7c31503ba) (w 0x8b416a4f719d66 0x6a46654f738602 0x1f6443082d50e52 0x1f6605f857e8353))) (q (q (w 0x332e6808ad10019 0x3dd64438295113d 0x3dde44282951139 0x254e2a884d512a5) (w 0x3de601485ef0799 0x25be45f896f1151 0x327bdc0651941 0x34a46644f7d8802)) (q (w 0x35360ec8d4c9993 0x3d6e26a854b1eb5 0x742693c3111a4d 0x34c43864f7f930e) (w 0x1de441f89ed061a 0x6e400f430d908e 0x20b632c882c9a63 0x1ad635a830b0e15))))) (q (q (q (q (w 0xbb417580c11a61 0x187c3fc84ac9a63 0x30d43904f818f12 0x34c45af8e429f07) (w 0x1f8e6f087e296bf 0x3d7a664c3491991 0x92c35e4d31849a 0x6fc01646bd8cb6)) (q (w 0x3d7c41582f30bfe 0x20ae26d80c7049a 0x390e0628bc51ed5 0x9347af88630059) (w 0xc76224831c90c7 0x3d7e45989f5118d 0x3dae45d89f511a1 0x3e1632c84511051))) (q (q (w 0x3e1e16281310761 0x3e260ad81b703d5 0x167e2cf86b30e11 0x3e2e440853b1105) (w 0xe1a6a3c2471a8d 0x39e27c6c2f7053e 0x135427e4f8f8166 0x3e4e12686f49f23)) (q (w 0xbaa7cac4c1113d 0x2a7c2c04f978362 0x8b43c74a9f8afa 0x3e6e10482ec9f33) (w 0x34327cec24b05e1 0x5d47154d0d8aa2 0x38ae19283a682eb 0x33e23f1c8290fc5)))) (q (q (q (w 0x19c4ba4dbf9b7e 0x3e863908e6f1f3f 0xd0c17b822d0351 0x234414f888e8353) (w 0x1e7e2eb879e9f47 0x326a4c4d51a91 0x2f345f34fa5818e 0x12e424c86a297cf)) (q (w 0xd140b74fa79afa 0x261438e43458532 0x11bc6ce8ca0930b 0x1c6418f8c3508f2) (w 0x3ea62d984d50e3a 0x1612196cd610659 0x32172c73505ca 0x180c7414fab80fe))) (q (q (w 0x232c4fa88b69f5b 0x20b2775c90b1dd6 0x23747af482d89c2 0x114466148dd91d2) (w 0x1f0c10c4cc38cb2 0x1af400642198176 0xeba7afc36f0f87 0x37444674faf858a)) (q (w 0x3c5c3578d251192 0x24ca7d8ceb51e02 0x15b47ab4f179e2e 0x274611589d09eaf) (w 0x31ba7d9c2331021 0x1f5c69282d50d5a 0x1f8a637c2fb13da 0x9347ab47e3889e)))))))) (q (q (q (q (q (q (q (w 0x29f472b8ca09f6b 0x328408a8e569f6f 0x11b42c24fb994fa 0x3ef6085802c9f77) (w 0x3dae4798ee51ed5 0x34698c4e31a61 0x11ec54f4fbf86e2 0x395c27f4fc18036)) (q (w 0x3f0e384893889ff 0x22b426082330f1d 0x3f1646188fb1216 0x1d027e3c221074d) (w 0x3ecc4544fc98dc2 0xae47494fcb9ca2 0xae40ae82729d27 0x22fc17d88d49f9b))) (q (q (w 0x2ba7e8c70d1f9f 0x20e27e9c10f0232 0x31c43a04fd5889e 0x3f6622788289faf) (w 0x33ca6e5c4a31b95 0x9c3704fdb8e9a 0xf440064fdd8052 0x224a7efc4a3093e)) (q (w 0x3bca7f0c8d505ee 0x3f8e4c3871502c2 0x1bbc4c3856f1051 0x3f9e3a387389fcb) (w 0x336a7f4c5511f21 0x3242c24feb8d36 0x112e01480090896 0x229a73bc0291ced)))) (q (q (q (w 0x1cf2453c8d30532 0x3fb62be849f1ada 0x3fb27f7c49f0b01 0x3fb664985ad0e8a) (w 0x1cf46708fef1ad9 0x3f747f684e3152e 0x33863a285ad1926 0x21e27f6c5b31f6d)) (q (w 0x3fbe46a88a902da 0x1f6a7f8c49f08a9 0x8cc17d8d25067e 0x365e2cd8d968fb7) (w 0xd947f9c3670059 0x1cc02a898c9feb 0x15bc35c8ec2931b 0x37242c2456f930e))) (q (q (w 0x16cc58e4dc98afa 0x149c47b4b1d89aa 0x243436389049d87 0x145c20a8dc88d8f) (w 0x62c32c803e9fef 0x2e2c11e81450dea 0x3fdc28c418b8556 0xd7c75f4b8b89b6)) (q (w 0x5c5c74ebf847a 0x3fe609f800c9fef 0x2c27fdc5af00dd 0x2c603582c30aa6) (w 0xcf43628e05137d 0x247400b8e5f1526 0x8f4391890711ee 0xaf45848ebf089e))))) (q (q (q (q (w 0x62c27084e3047a 0x39347fb88a8802f 0x1c8c48388f7123a 0x1d6c5264017802e) (w 0x5e39180170317 0x3c344728e4d1029 0xaf6391890711ee 0x3f2c46a87cf02d9)) (q (w 0x2c2a0b6c8791152 0x24741ec8fd11446 0x247240ac8e51e36 0x1c3e48388f70e1e) (w 0x34fa4dfcfc11fa9 0x9bc6f04a239496 0x1967bd824300ca 0x3b6a137c47b0d85))) (q (q (w 0x18bc3804b098052 0x24ea317c5590156 0x13a446a4d3f9e0a 0x22fc43c8f1b1126) (w 0xce40148d1089d3 0x1d542ac81310592 0x397e3a88a4c9c0b 0x3f0275fce5b153d)) (q (w 0x30d423784751df2 0x1d3c2d68a970e32 0x2f4e3a88bd29db7 0x267423a8ef9153d) (w 0x2a5c2d68a6f139e 0x16042498638953f 0x3be607280eb079a 0x242718ff10b09)))) (q (q (q (w 0x23544f18fee9fef 0x21e445f89271126 0x21be2ad886e93c7 0x8a4375899704d9) (w 0x3fbe2a48d32932f 0x217a7fec1e5003d 0x33c06c4fff979a 0x3643e88d98819f)) (q (w 0x24ec59d82bc9b33 0x1c0c2a28d82a003 0x2cec5c55001a002 0x400449350038a92) (w 0xb0c1658d3ea003 0x2cec5795001a002 0x3c2c42987910982 0x8b444950058b36))) (q (q (w 0x190447b9005117e 0x2e2a802c91d124e 0x400c8024b8b8a92 0x400c16584e8a007) (w 0x1c0c2ad8b00a007 0x249c40a8af29603 0x1c0c2a4855b1602 0x2bce320816c902b)) (q (w 0x24e480182c31029 0x2c063a586fe902b 0x20541649001102a 0x31b40a882d6902b) (w 0x21ac34688b282a3 0x15546998af28d1b 0x20542aa8ac5102a 0x22fc4938d83124e)))))) (q (q (q (q (q (w 0x249c6c18815176e 0x20542a086fc9167 0xa446cc4af39166 0x28f44494bb78466) (w 0x22a47748bb71b33 0x1d24624893b11aa 0x150428c807115e6 0x22ce45984db102a)) (q (w 0x14646d487491b19 0x22fa579c4db0a82 0x24e440a89eb1166 0x22ce73b8740902b) (w 0x2ede7718cdf0d51 0x1da624c05f04d9 0x15645624cdf8f46 0x31662ac8c58958b))) (q (q (w 0x21ba546c4cd1519 0x1d0c37e86ff0596 0x2bf472c486f902a 0xcca800c86f149a) (w 0x7a454f8b0f1df2 0x16b476d8a970e32 0x1afa54fc8152002 0x3941994ef988de)) (q (w 0x217a800cef90e42 0x25bc32490039f96 0x24ec75988bf125e 0x2bbc408500590de) (w 0x2c9c260823310be 0x22ec4798903114a 0x1d4449d8eb3200a 0x40164378815153e)))) (q (q (q (w 0xd0c5668c011cf1 0x23941a18a449803 0x22fc728890711aa 0x24ec522c927123a) (w 0xadc38185210ab6 0x1d3c3a8886f200a 0x3962802c815153e 0x401451c82cb0586)) (q (w 0x21bc40a8a9f0e9e 0x40161658b3a953f 0x3962803c86f1275 0x21be4379009a00a) (w 0x21bc805c2c31675 0x403615a8a6c90df 0x401c43789511489 0x21be40a8a9f17a6))) (q (q (w 0x18e42aa844f096d 0x39407586fd0b02 0x2a5c38c8b0f12ea 0x2f4c3a785ad1db6) (w 0xcdc04b8c128c73 0x14643818dc91afa 0x2e2c26d86390a8a 0x205454f863910de)) (q (w 0x18e66238f0a812f 0x2cda40ac033035d 0x25c4a4486f8bae 0x2a7e091861a948b) (w 0x48c2f24b8b8bb2 0xb146b341238682 0x166c6238ac28683 0x7a467e45e5845a))))) (q (q (q (q (w 0x38608580e09827 0x32620fac2df03e9 0x1bbc77642df88b6 0x252e128894a88b7) (w 0x324a64cc5b31f21 0x17a45794c938bda 0x2e6e1668b9a95e7 0x150a668c52919a1)) (q (w 0x134c66e45438be6 0x2a6e32b8a9a99bb 0xb0267ec4d91bd1 0x3a2c69142c18482) (w 0x39fe73f89929bd3 0x3b22745c5371da1 0x17e47ed4ec9845a 0x3b6e36d8f5e9da3))) (q (q (w 0x2a82541c5251505 0x2c6e24aa18b12 0x3a0e08e8e829b8b 0x25a273ac4fb1ce9) (w 0x167440049699a02 0x1c5e38b87ca9003 0x37ba0edc02703b5 0x195c72a47cb8382)) (q (w 0x395675e8c989bdf 0x3d4a75ec24b1e45 0x16cc7f44eed847e 0x323e5a38c8e9e17) (w 0x218a6e0cdc10199 0x1c8c7994863818e 0x341e2958d069e47 0x1aac72e846f1b79)))) (q (q (q (w 0x262433f802d0412 0x194c2fb873b023a 0x1b4c3a487390bda 0x36ee1248dba9ea7) (w 0x76a38bc7171695 0x16cc72a41db823a 0x323e64781669cab 0x48a6e0c0071b81)) (q (w 0x15c27841238a56 0x15c2ce84f09ebf 0x155c09586369f23 0x17944c78aac9fb7) (w 0x12e24c7c22d0982 0x179448e500788ea 0x179645f88f71ca2 0x2f82807c3f51569))) (q (q (w 0xa4455b825f02a6 0x278c5c28d8297c3 0x278e49c874304a2 0x278c49c87431791) (w 0x3ffc78445e58bca 0x46c0888b4093c7 0x156c0078ba70c1a 0x13044f1893a9e13)) (q (w 0x17342f2890713c7 0x179645f8a4511ee 0x8b44c7900f11d1 0x263e1b28d6e91d3) (w 0x23a26b7c2c91601 0x9443678f0912a2 0x3c2447548e98b9a 0x2a0c2e686cf1e56))))))) (q (q (q (q (q (q (w 0x1e4440888611012 0x94411688e917a6 0x23dc2608d6f0b9a 0x29142f28907117e) (w 0x190449345e5924e 0x1f5c0a845e58bca 0x14ec233885f13da 0xbdc58383431b46)) (q (w 0x8b446488fd11f6 0x1e0409c876882a3 0x13ac63682d504c6 0x27b43eb84c7098a) (w 0x218442f87c90f22 0xbdc2d185a50a76 0x232c4858b070686 0x15740a889e3121a))) (q (q (w 0x17344f5822d0c1e 0x131652285e50bda 0x2e5425b85590c79 0x944587833301d6) (w 0x16b438c871d03d2 0xe6c38248e98e9e 0x11d46c185550c7a 0x1c6438e88e9139e)) (q (w 0x17ac26285ad0e9e 0xe6e45f8a450bca 0x217c4f5853b11a1 0x22ec49684c1179a) (w 0x17341cd88f31206 0xe6e52285e50bda 0x3dcc3c287c10399 0x217c4f687d718da)))) (q (q (q (w 0x368c39585a30b4a 0x24ac0f68eff160e 0x1904016892d11a2 0x183c2e6855d02a2) (w 0x1ba42f685eb0bde 0x15645c28e1a82a3 0x3ac320892d0206 0x1c640f48b0f0666)) (q (w 0x5442d6874f152e 0x27ac2f685eb04a2 0x54432088ba82a3 0x252452285e50736) (w 0xe6e1598e3082a3 0x223457c859b0c71 0x2222262c4c11a76 0x5b60b684c51a76))) (q (q (w 0x2ab442683f511b9 0x8cc45443f58f1e 0x254448384c107ea 0x259a0b6c93902da) (w 0x202c40e850d1716 0x214c42b823b0472 0x148c0f6870d0c72 0x220c0168e970b36)) (q (w 0x2f421fac4c1111a 0xed411d823915ca 0x1e4440e8d5d153a 0x214c42b88031016) (w 0x148c2cd84c113ea 0x20445558996898b 0x143c40489cb13da 0xb41b989f700e2))))) (q (q (q (q (w 0xaac260859b0a46 0x18042e683f5123a 0x5b448380970c06 0x5b649c80970b9a) (w 0x5b43a18a4d1125 0x24ec8018f3282db 0x25c47b816d0b9a 0x202c61e42ab82a2)) (q (w 0xd0c50e807110c2 0x235448e893b13ee 0x25c5c68b0d1126 0x23dc155890702da) (w 0x29320b6c8bf02a2 0x223c262892b0e86 0x22ec04b85cd1206 0xaae479891911a2))) (q (q (w 0x1c44fb8fb31149 0x218442f880b187a 0x2e344968b0d0a76 0x234444784c10556) (w 0x246447989031176 0x25c2e6815102da 0xe4594416d8c82 0x1da43be87ab05f2)) (q (w 0x249a01cc64718be 0x3984511416d82da 0xaf478480171e56 0x25c2e6891d1276) (w 0x27a449c88f71cbe 0x249c44988bf1cbe 0x16200bc16d02a2 0x5c4a44097824a)))) (q (q (q (w 0x68c100818c802f 0x8cc5e14151834e 0x11440e0800c82db 0x115400581c48557) (w 0xbc407888630556 0x11b45bc8d910b96 0x9c062857f0b0a 0x166c1158d948557)) (q (w 0x30cc4a088af1732 0x1af215ec8fd1246 0x1cac393833d0d8a 0x2f146bb805087eb) (w 0x9ba262c24d16c6 0x114435545e59b22 0x1b6c0df8edb0cb2 0x1eae2288f4e8c73))) (q (q (w 0x3c6401386031f7e 0x31c6594883818a 0x220a31cc639049a 0x3d9438d488386e2) (w 0x40146c148af8e32 0x23764938d87124e 0x23a630183710e79 0x712475c0c105e5)) (q (w 0x340417248f3978a 0x15cc17742e58d56 0x7c0608eec921b 0x180c7df492d8636) (w 0x1b0c13789a09283 0x18e4441802c932f 0x26862608a409107 0x24724f1ceb30e59)))))) (q (q (q (q (q (w 0x1c3c49c49e98a46 0x8dc11a8caa8e1f 0x200c3c88a2389de 0x29165bf8d4c9483) (w 0x3ac20aac1550e19 0x2624144490d921a 0x297e0428a5e9507 0x1bd2555c1e9132d)) (q (w 0x7940b44b078496 0x278c59b8f28961b 0x2cda4f1c9e31e3a 0xbaa30fc61f142a) (w 0xa445424a1586f6 0xa4414b8866950b 0x10c41e28d6a90cf 0x129c2db84bc9653))) (q (q (w 0x366c2bf4b378afa 0x7141774b7f8b0a 0x2e6615b8a38972b 0x2f0e13c8be91df9) (w 0x10cc21884710971 0x22b44f9887e97d3 0x32061258c8090ff 0xd1c115829113bd)) (q (w 0x32ae26d8e7c93bf 0x1c3438586af1e2d 0xf2e1e58caa9967 0x24aa655cf9b05e1) (w 0x2a0c5f94d3b9ed6 0x3582541c085056e 0x3d2238bc7510e2e 0x347a781c508da)))) (q (q (q (w 0x35be0148027018a 0x32aa0c6c18d0349 0xa41554d77873a 0x11d42ac86329b07) (w 0x16b454b88af1bea 0xa43d548af8e9e 0x3c640064d87804e 0x366e6c380c51a62)) (q (w 0x556115829102a9 0xa472d884b0c69 0x1f2c178484b821e 0x38c674f81d09c37) (w 0x3274bcf951141 0x264c0dd81b11ec2 0x684060833a9db7 0x82c6b282f305d6))) (q (q (w 0x15fa77ec0270056 0x1c2a78ecedb1eba 0x16027aec72b1496 0xc6c16d8c1308de) (w 0x23ae475833a9ecb 0x2f02515c24d1455 0x347c7544bc18456 0xb2c7294f6b9956)) (q (w 0x16ac0e84f95801e 0xb2c5b24f9b803a 0x314e3a48c529f67 0x128e33c84a30cf5) (w 0x37d47a68adf1a25 0x36da689c5b7130e 0x2e0c0064db7893e 0x359433b4fbf8826))))) (q (q (q (q (w 0xf1c06290038cf6 0x13842be857f201f 0xb9a808c9931f7e 0x26f43cf42e792ea) (w 0x2474726893b1152 0x23544a889071ca2 0x5f41f786790d8a 0x1e7e46e8f4f07a2)) (q (w 0x15cc33b89990dc5 0x1e7c4ccc987078e 0x92c126800d05ce 0xfb47a68adf0dea) (w 0x40442dc85b7130e 0x16dc4c9479f91ba 0x26f63298e0f152a 0x2dea3cfc8dd0f3e))) (q (q (w 0x1ae43905011856a 0x266e37a8f7f1336 0x11243908f2d0b01 0x266c3798b5f0d6e) (w 0x15fc8078d048d6f 0x3eca4cdc6f50afa 0x5e433c86e3040a 0x1adc4cd84e1001a)) (q (w 0x2d7e46e879f1326 0x16e44ba81b91219 0x24362db8df5130e 0x266433d817d1e9d) (w 0x1bd44868d050806 0x23745af89871e9a 0x1e7e46e89bd0f3e 0x19fc77381471e4d)))) (q (q (q (w 0x51c793802c9333 0x5a24dec6790306 0x116c17583211a12 0x344de86e31db6) (w 0x1adc4cd86f309c2 0x1ade3cf88dd1326 0x37124cdc79f14d9 0x1bd4682899b0806)) (q (w 0x1adc4c38f4d15be 0x383a35bc79f11ba 0x383a3cfc8dd1326 0x1e7c2db899b952a) (w 0x237435b8b5f8ca6 0x3c9e36b802c8d6f 0x1af2710ce211dcd 0x348c0068f2d9e4e))) (q (q (w 0x3dfe69888dd1b36 0x15ec175847d1ff9 0x3c7476d845b0182 0xfa437a89990dc6) (w 0x266646e8d05001a 0x37147fec17d0cf5 0x1bd42bf80c5005a 0x23744cc84e115be)) (q (w 0x1adc7bf86bb1a62 0x13842be500f8976 0x403e8078413078e 0x19ec33b820f0dc5) (w 0xbac133833a841f 0x116c78e8edb0182 0x3437a89bd0dc6 0x1bfc10784031a0a)))))))))) (q (q (q (q (q (q (w 0x1d6c46e8f7f201e 0xb2133c6b71a62 0x403e6cd8f7f98d2 0x83c46e501391ba) (w 0x405e7268f22a02b 0x405420984e115be 0x24e4384884d138a 0x161c8098e611276)) (q (w 0x404e35b82670bca 0x26f42b88ca70dc5 0x100c682800d0dea 0x1794809900f041e) (w 0x1adc69888dd04ce 0x237435b8d311c1e 0x1ade1e3820e84cf 0x329e103820b0cf1))) (q (q (w 0x264c36a8d230f85 0x128c0bc8a6ca027 0x23741338993001a 0x138479a857ca02b) (w 0x29b280cc02b0052 0x406480a501b9706 0x24342f2501584ce 0x3cd459b501d96e2)) (q (w 0x9346828fdf081a 0xfb47a686f50496 0xac01485b7130e 0x406c0064b3791ba) (w 0x3cd46bd83d09fbf 0xac0148fdf09c2 0x3f7e59b88dd1a62 0x2de40a38d39202d)))) (q (q (q (w 0x392c2b882ed05e6 0x3f7c206800d1a0a 0x24e4384884d138a 0x2cdc6988e611276) (w 0x237480a8587203a 0x219c6324d3984ce 0x3f7e40888d50f9e 0x3f7c80ac22b1125)) (q (w 0x24ec454892f0c86 0x3f7c6a5818a9fbf 0x2e0c6d783eb08f2 0x341400684bf15c6) (w 0x101c4c990190afa 0x1b54251816b1b6e 0xa469c8a650932 0x62e13388dd0056))) (q (q (w 0x40442c28e411681 0x261c68981331e9a 0x34e42518db70b72 0x2374133802b0052) (w 0x35ec4b443eb8316 0x29c46d74b839a02 0xfac6988b830016 0x101c53284990316)) (q (w 0xac01488dd1a72 0x2f144c3418b84ce 0x340638d311326 0x62c37886550cae) (w 0x389473e418b91ba 0x32133c6f50496 0xcec73243eb8cae 0x344e712820e9707))))) (q (q (q (q (w 0x136c4c98e0f04cd 0x34e62088e7c84cf 0x2cc454a824b1a25 0x266a73ec5b7121a) (w 0x266e2db8e7d0ca6 0x151456b8e0f166d 0x266c20885170a3e 0x99c26d85b71bea)) (q (w 0x7124cdc8dd0316 0x11b42e58ce91e8e 0x36440068e2507a2 0x99c2f2900f160e) (w 0x266c6988e0f1af6 0x34e446e818b09b6 0x62e46e818b09b6 0x32133c7511ac1))) (q (q (w 0x348c0e88315166a 0x8720e8c18b1326 0x3ff41758ea70d76 0x99c7b083c7062a) (w 0x7440168eab1db6 0x23742be857f018a 0x3cb467f41d18316 0x99c4c988dd1b36)) (q (w 0x26624cdc1d10316 0x13844c984bb0826 0x99c4cd86bb03a2 0x345c0b449998316) (w 0xc4c18b83150852 0x82c78e82eb0af6 0x19d4371820508b6 0x1aec4cc820f137a)))) (q (q (q (w 0x1bcc270899b001a 0x99c4c988dd03a2 0x125433b41d18316 0x2d0c18b847d0932) (w 0x1aec1f4845b8946 0x3c5c55d457b84ce 0x24ce48d89051266 0x214c3c88f211125)) (q (w 0x24cc49c8cb30c86 0x2e0417a893b1cc2 0x2b8c3628ff91686 0x12fc2bd8a650946) (w 0x346828db70afa 0xa401590132032 0x264c133879f03a2 0x27c20e8c18b11ba))) (q (q (w 0x403a2bdc7170ea2 0x23740c5857b0bca 0x87c0cf471783a2 0x59c53682c702fa) (w 0xb479e820f0806 0x36440068d6f09c2 0x62c2bd8d3103a2 0x5a2499c71711ba)) (q (w 0x82c17583131f66 0x19d437182051742 0x364410789bd0826 0x92c00588dd0af6) (w 0x7440c587171266 0x1c5e70788dc82d3 0x35ec0b8c40d02e1 0x1c5c46e8d01001a)))))) (q (q (q (q (q (w 0x26662038dae9267 0x5e418b847314da 0x128c0058a711686 0x1c5c0e881691266) (w 0x23740c5857b1a62 0x348c34d87c282d3 0x237480785e50afa 0x1c5c68984db1a62)) (q (w 0x62c2bd81691a62 0x92c725418b91ba 0x5a426d818b03a3 0x5a426d8d3911ba) (w 0xf1c006416991ba 0x15f42bf80c52006 0x161417386b68317 0x1bd40c582e30b72))) (q (q (w 0x3e4a171c00d09c2 0xb8e17182e789c6 0x1c8417880c112e9 0x92c6e6856f0382) (w 0x39344f48ab48adf 0x22a4449822b120e 0xc7c47b892f0c86 0xfbc1b4814705e2)) (q (w 0x2cc4725856f041e 0x23740b482e30496 0x1f0e10886e28d6f 0x19e44c480c50d6d) (w 0x92c725856f0f86 0x2d7c0b488dd05c6 0x32ac43142e391ba 0x172c00680f1049a)))) (q (q (q (w 0x16145bc846d08a2 0x19e22b7cf3d0afe 0x1ade8018989134e 0x361c00684e30add) (w 0xf1c682456f818a 0x31479e8d830b0a 0x1adc2b7820f1a02 0x15be171816911ba)) (q (w 0x23742b7835b0d6d 0x3cf4155456f82d2 0x22b479d887e8557 0x405413b48639136) (w 0x217c3e889ed10c6 0x5ac49d872910c2 0x156c20948638cf6 0x1f2c362886310ff))) (q (q (w 0x136c00584490636 0x237437f828f0dfa 0x304c35447cb8eb6 0x70417887cb1cb6) (w 0xd6c1b4824b067a 0x1f2e46e86b7018a 0x1bf43e5887f041d 0xd6c3ad82ab09b6)) (q (w 0x2c17188dd0d6e 0xaae0b4856f0496 0x31c171cfbb1529 0x1bbc32987170f3e) (w 0x32155c8dd0556 0x340417386f51ece 0xbc22b7c1690556 0x126c54d4717836a))))) (q (q (q (w 0x614251479f893e 0xac014837b0f97 0x5a42b788dd0556 0x21fe36a89aa90c7) (w 0x200c27783d911c9 0x21fa499c70910a6 0xb2459d487f889e 0x128c0bc8a6d1337)) (q (w 0xaac2b7886311ba 0x5fc6d78a6c8adf 0x2d2c431c37b0cfa 0x5a46fa8d1f16ba) (w 0x11b4329802b0052 0x127c6be899314e2 0x3406385850936 0x1bbc46e86570caa))) (q (w 0x347a0b4c2ab0ade 0x36442e581c501e6 0x1614236816901e7 0x194c00680c71326) (w 0x15bc37786550cae 0x5a646e82ab0056 0x225c49a86430579 0x557))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(9,1008898684031033397),(11,8486511200633811009722),(18,222656339492894),(28,3501389876062725722850045386373051083030454290),(31,106663500767381),(38,837767947586076827),(50,66196547819683041766613139),(54,623988580810597178802244591794),(58,103366625961301253300871199),(68,9408915964910835785879),(72,855784546461073557),(75,83419460514522278003908626),(88,75263528436841002149675144),(103,2576175524320915724159657292742676),(108,126941897095516477280682037),(112,119857573224594),(121,343043510318989666872213315918765422297235),(125,210015244001311),(126,1148547112294277310),(129,92367500042293),(131,115463853326510728799469599),(139,122608030015637),(145,299610809168213917073624465439),(157,11363464596172608692259),(158,1342130966160039973),(162,9187424405246566531220),(168,69520023849408354581758088),(170,37782326356633689086402580),(172,11363487114170745634861),(180,76775977033006036970799291),(182,4685914399168258334775),(183,6287802019077125185725624383627314),(184,69823804997469932564807875),(186,58337459986447837324140680),(197,38386042752571747551020661072985342098),(198,569508035374384771429181964424),(199,6490680577825688097965428208623653),(212,1039940968294064292019197927477),(215,6369414459848786694579663816376346),(222,1058459173606678686),(225,71335294344902343740719266),(229,12618117933655130808342),(230,1342132618984276011),(231,792374714829109685930913316909),(232,127007687401635),(237,8634080632029593223327),(240,105565801291950),(248,11806208974138999431207),(250,103915862605979),(251,12765570287955625025562),(252,208922041360492),(263,9371999958766018216134),(266,1884201),(267,139104932864215),(268,1825538196356770724629394328084498),(270,8707732500335073534116),(273,97318457376933),(279,1387139475112747028),(307,1139547609687924923),(311,138554371711148),(329,1720444884026613839),(338,7121289989799294681252),(341,5152356031837749672028860289810558),(352,1121499673456353443),(360,1720444883556851791),(366,103915862737067),(367,1486237360290619461),(369,4746633559433165741527442694291603),(370,42706621968369845023650999375186198690),(371,124259512311955),(382,8265114234705067671688),(383,11363613216609780801565),(386,1711436583985127484),(390,13909408017268712341533),(391,208915598319661),(395,112163139592379),(397,112162871140533),(398,8707921669113622519971),(402,112163139592373),(403,38388007003771790749769793),(405,1139534415615500477),(406,9445872497405992804545),(410,1135012671898730676),(411,14228742341),(412,77379554490087314837536928),(413,9298023808193998921884),(416,905329639786094756),(418,51510039263269477034498124828954214431),(423,4612100382032457539620),(431,113262651236535),(436,113262516986039),(447,8523224525002509721750),(449,1751970081485447198),(450,633900563900765432433706762409),(461,855784546259771542),(474,12617996333166656790595),(477,12027736557651680100423),(478,445897599628140562),(479,128451984265228652957433923),(481,111613651992722),(485,9187500987883259093187),(486,70730351792736862132076698),(490,462799306919490355346504152959616456818706),(499,8191340772507579359426),(501,127008828309650),(505,103367843446410118131474505),(506,14094370921041806483550),(522,126457461932231),(526,106389051217826614434390085),(532,71334740848004541286244489),(540,264946674347497482404600463388),(549,67103463608385938268831900),(557,321264940416113525567183342451970230673571),(560,12544182334724164427853),(564,68312057364085944201273480),(577,7140240105511744186182476296159264),(578,1148521271623344298),(579,8117535783462827917495),(581,8376949635118416150647697652203550),(582,12617969311018801291286),(584,12618072894360322195535),(593,127008761307302),(597,106389051217826065685258313),(600,71334925383002021839847620),(610,343041682346469918873851497681319313457299),(626,981902380739748003),(628,623989487468014358430909530237),(630,972888033719779497),(639,544758907139085350017688649883),(669,1720444882952659003),(673,1153061707440644279),(687,1139531116745236628),(689,16980582625),(701,1139547607875961019),(711,104575662488404121520398365),(719,208915598680141),(720,1711436584387518493),(723,29017651170518961221894172),(735,123709890928812),(749,990910129817403540),(752,11437233557518980341782),(754,1135037413259452628),(771,1148544913539522743),(776,299610809463487925791524094008),(777,309521583406484639259858272312),(778,1153061707843117231),(782,1252047977422446613),(783,314469112544627461185776255008),(784,1878054926387961875),(786,1121520017240465624),(791,9187491980131899195540),(796,1148547112294113455),(797,139650862145591),(814,8634112169872106864802),(817,126035128795223068785655858),(819,242662847204281874212022796308),(838,109963646402618),(840,990910129817329860),(841,9445746397716005191873),(858,208915598417965),(859,1040455772562514078),(861,16913375466),(862,1071985916682657955),(864,1067481769648562348),(867,9371999949412451016790),(871,1144037462735388731),(872,4095654622004349616158),(882,76775497467204114939756746),(886,237501088940082),(903,76170591740953535623692308),(907,6936818042713255731354),(919,38387453497865138430525490),(944,213859441066002),(945,207266331328604),(946,216058464321554),(947,309514329740872988887852949536),(948,218257487577106),(949,220456510832658),(950,222655534088210),(951,220457182003228),(952,224855362748446),(953,1878069770264780853),(954,3449209),(955,36573253062157757671997462),(956,3547457),(957,13909268418326325510214),(958,213310356422684),(959,216059135492124),(960,217708402933788),(961,220457316237342),(962,222656205258780),(963,233103042428978),(964,213860246470686),(965,12617996333166656921670),(966,217708537167902),(967,227055728476210),(968,231453774987314),(969,869297544769216676),(971,2285845),(972,3252501),(974,3186967),(975,1040445327000658083),(976,51509836397080758508655971241354838034),(978,3350807),(979,14351828114618972332050),(980,57491017589530227767376192838092308498),(981,71032583243129772234465454),(984,13624737989),(985,2877980331165824040988),(986,3350817),(989,3186987),(990,10183012602437211217941),(991,16711852216),(993,1144045712696787135),(995,3416373),(996,3449141),(997,1040455772629557411),(998,3383607),(1000,3449143),(1001,3547447),(1002,3383611),(1003,3416379),(1004,8191345281055679815827),(1005,4612172442925231693850),(1006,12886352043),(1007,9187519002281500098761),(1009,589330491430671611160809824443),(1010,16711852225),(1011,3383643),(1012,16980582593),(1013,3252549),(1014,3187015),(1015,3252551),(1017,3187019),(1018,3219787),(1024,29319919505400516070252573),(1025,3449173),(1026,1040432131384615062),(1027,130857656180934),(1029,3449175),(1031,3416411),(1032,229254751731762),(1033,8523409194030192017609),(1034,52178243255081260601996605983754985491),(1037,15495828025202067570717),(1038,3514721),(1039,1148557008100139191),(1040,3416421),(1041,3449189),(1042,3416427),(1043,3481963),(1044,1071985919098699949),(1045,76170997591842810142089363),(1046,1058466322244468931),(1047,1387144423317872681),(1048,113811936993429),(1049,959367887847751827),(1050,71939757254721205549359317),(1051,1148544913002586302),(1052,9298230999068712730826),(1053,9150593984536293089332),(1056,8523251546600273944726),(1057,968378385838825619),(1060,762626076966171254961583095862),(1061,4766923396979321513162739130294431),(1063,4612231013361833705528),(1064,945859288190328995),(1069,3137877),(1070,130857387475139),(1073,345768261840827761224028552156875897290910),(1075,810740296265965623),(1076,837768498012176421),(1079,14093884488297558581335),(1080,116559507824724),(1081,13872960467405133258808),(1082,123156577591392),(1083,15436415097),(1087,8671010166567828152483),(1089,9408974513905283481787),(1093,8043744285420178628660),(1107,8633941017688204460089),(1111,9335174021314206458043),(1113,77077802650524625250238646),(1118,8633941019887496151101),(1134,2040038),(1139,136354878521464),(1140,1153061707037761695),(1141,41875124190354455748022019254446801061),(1145,579413369261873683508621492378),(1158,76473229078274965308424379),(1163,1144037465285902431),(1170,14020579464784290562140),(1174,70730241040197231972810914),(1177,60450903153189229320380498),(1184,77078319145840743074250911),(1185,112161730027669),(1186,1117015867253227609),(1187,1884281),(1188,2031846),(1189,1116998272918429749),(1190,1117015867253129305),(1191,864791195288543289),(1192,1008923978503880793),(1193,986405429872984245),(1194,1040440377856123049),(1195,8523413693780588945577),(1196,972895731106496695),(1197,1040455772025462947),(1198,7969817691493806293128),(1199,1693459021128466487),(1200,102762052371028396944760900),(1201,11363739320698083385380),(1202,215509513912350),(1203,31133049908326391303356434),(1204,68312389414486470093455506),(1205,1878059874593202226),(1206,1711436585125814325),(1207,1720477324451766382),(1208,869299194237984922),(1209,9408897944465281007823),(1210,139104127639708),(1211,140204377497775),(1212,1148557009912447198),(1213,3136257270044453732370),(1214,2804202360970796040210),(1215,1062978719374139562),(1216,2878034374362090684444),(1217,981901272838471763),(1218,9445872506752915439803),(1219,139103053766828),(1220,113262516822174),(1221,129208120131762),(1222,1764780104064937907077560326832147),(1223,1153061708111552687),(1224,37222907389215630806516957811234193544),(1225,999920078253678739),(1226,1148548761293119647),(1227,9298226486671918334106),(1228,9187518994584381759684),(1229,16711753921),(1230,140754468577483),(1231,1121500773102272678),(1232,28413151358217949832331284),(1233,7010605019008228155546),(1234,130305752391836),(1235,131404995747998),(1236,1630371791967707210),(1237,1071985917487964323),(1238,1148549312122773662),(1239,1153060607929000124),(1240,11363757331797856657444),(1241,1153060608667033781),(1242,1148557009039663285),(1243,1040449725718405270),(1244,1040455773166575782),(1245,38387453335714659312222246),(1246,4827785482279636816563271749746851),(1247,343044175196693548614710660753373657514142),(1248,1711436584387829820),(1249,1148538315932745878),(1250,3383679),(1251,3137913),(1252,136903694655657),(1253,3416405),(1254,210564597612600),(1255,139101912703165),(1256,4462657538735940263678972145360949),(1257,36573400640615597048528916),(1258,1013431976647631002),(1259,139104932602040),(1260,986406529182982294),(1261,1148541614467752086),(1262,1148524020133961878),(1263,943375599862764736888772681781),(1264,1720444883154198590),(1265,115461049885357061880930398),(1266,140754200223945),(1267,38094199978327063972382305031269435786983974862866),(1269,16711950529),(1270,3416445),(1271,3121529),(1272,140754200043689),(1273,1711436584052072501),(1274,1711436584052072507),(1275,1121500773102297238),(1276,869297544769233046),(1277,1139515171880214682),(1278,229253677752355),(1279,15237582610421116452943),(1280,8670960626972128469146),(1281,136903493492920),(1282,855787295844245658),(1283,210015244378174),(1284,117111679975573),(1285,8117540287063797637321),(1286,8523395679932774949014),(1287,1013430327178879126),(1288,139103993340097),(1289,160950945671164982053787009060),(1290,5152207465129023297632302068482206),(1291,1071983720075550921),(1292,1153061707843354831),(1293,140203236450487),(1294,1720444883154165822),(1295,1148521271623344282),(1296,1071983720075288745),(1297,983027153281856454814268317747),(1298,136903694672041),(1299,231452701007907),(1300,1153060607593291957),(1301,986392784549527699),(1302,67103463608383189422661794),(1303,71939794188723605458084010),(1304,11585118262331840045082),(1305,1720480069539602519),(1306,27505423845216315590795287),(1307,1139540462392680636),(1308,16711868600),(1309,16711868597),(1310,16711876789),(1311,3383639),(1312,1042465502581863161407658934327),(1313,314466089897996495040929120318),(1314,1053941830285353125),(1315,1720444882952658999),(1316,14093884482798926438455),(1317,3137917),(1318,17181909173),(1319,130857387704359),(1320,130857386663975),(1321,13909259411126936551492),(1322,11437733460926311882802),(1323,1071983720074371111),(1324,8523224525002509672598),(1325,1058472920119468213),(1326,8191327264457946112150),(1327,7932928714643804070051),(1328,1693419986250899511),(1329,13872496532316647596085),(1330,8781690634857973399710),(1331,9334921797192333541524),(1332,8302007716803024961672),(1333,1153061707239137463),(1334,1638568),(1335,1153060607526183069),(1336,121510263562434),(1337,1148544911525994665),(1338,1071983720075223203),(1339,127006881996963),(1340,8523224525002375504008),(1341,8523265057399021838472),(1342,999920078253891738),(1343,32342123319906909152313362),(1344,67103463608385388982788270),(1345,9187446935889221402782),(1346,11437274093764252966934),(1347,208915598762044),(1348,93694149362606511313272854),(1349,1711436585058926652),(1350,213860850753570),(1351,77378373745326066475860128),(1352,1121499673590669476),(1353,1720444884026662999),(1355,1153060607929049276),(1356,127006882062499),(1357,1071983718196240547),(1358,12544200349672563974164),(1359,106389051217826615440973855),(1360,12986944727088997507152),(1361,12544200349672563974212),(1362,12544222869869992517705),(1363,68312352435422232300568732),(1364,3088727),(1365,9298226486671918473370),(1366,29622150964808873643917362),(1367,7969961814379067605128),(1368,1071986469458731210),(1369,14130620340011451170884),(1370,29622150964808873845243954),(1371,11363487116369903132708),(1372,65289853509024612403929224),(1374,210564866080828),(1375,37782326334113491792052265),(1376,37783396389402548013301813),(1377,1711436584052023349),(1378,16711950519),(1379,1040453574143418569),(1380,1148548761762881719),(1381,11363487115820214427668),(1382,1720444884026400827),(1383,999917878962200774),(1384,124258908283027),(1385,828762948696850495),(1386,68312057278507104712540306),(1388,7121298999746992873632),(1389,999917878962176183),(1390,16711745721),(1391,124258908332215),(1392,1153061708111864030),(1394,106389051217824416216391709),(1395,2877935295169348952082),(1396,77078319276469324007325883),(1397,128656686538949),(1398,9445872513348911407301),(1399,15705358435),(1400,8191322758108935610527),(1401,1148554809278423255),(1402,1153061706769293471),(1403,1139534415213011092),(1404,102266796671027),(1405,7084401006900703273116),(1406,17181909161),(1407,1153061707239055519),(1408,140204444229816),(1409,1153061708312830127),(1410,11437274092115052650534),(1412,139654017630367),(1413,12544222869869724082244),(1414,103915929796773),(1415,923343489412317364),(1416,9482495752530923241638),(1417,871613154393549479224541831200),(1418,139103322218668),(1419,139103053717676),(1420,1720444882482872351),(1421,1720444882482815007),(1422,1153060607727722709),(1423,14130485216627722174490),(1424,15906717853),(1425,1040435979809480854),(1426,14094177265709348806750),(1427,14094177263506634424379),(1428,8375794703545371508872),(1429,8523251547150365376681),(1430,71032730776550515221758147),(1431,869295345141883030),(1433,1148548761561784510),(1434,1058450378654703779),(1436,68010268698602297154412704),(1437,16711753912),(1438,972891882211803305),(1439,1711436585126076507),(1440,1121506819476553878),(1442,7416419872882147115156),(1443,12080996517),(1444,140754200109240),(1446,8670825501939333480623),(1447,1071985919434350793),(1448,1008926177526521949),(1449,12618144953603694714950),(1450,231454378967090),(1451,11437481256048577101871),(1452,1711436584051974173),(1453,1153061707440644286),(1456,963886874597425235),(1457,1004406083547447455),(1458,905324691983769766),(1459,38387859380279605239406648),(1460,7969898764534040232084),(1461,1896081969482571831),(1462,62871559102898838026117285),(1463,1071985919434211494),(1464,1062978720179642575),(1465,8781690634858913194150),(1466,7969898764534040232086),(1467,9298082356639026282652),(1468,76170591772478738653487284),(1469,8523251548799699968169),(1470,65289853509026811628535944),(1471,70730351788228314702299290),(1473,41875367613932625130967561632218333340),(1474,140754200109225),(1475,129206912049330),(1476,124258908283043),(1477,106389051208817217095868447),(1478,1144037465621446831),(1479,1720444882952609847),(1480,15704498285),(1481,1035950524204638402),(1482,579413369298807704052754038938),(1483,1720477324451766366),(1484,16711868599),(1485,1144019870682701883),(1486,8670987650768714547362),(1487,1071983718196175011),(1488,8818561578617231671459),(1489,126458199482454),(1490,8375794705192021311634),(1491,1004421478052601992),(1492,9408879927317589729454),(1493,140202699579566),(1494,11437260581316170539046),(1495,819754099503210553),(1496,864790095776915513),(1497,12617996334815991488534),(1498,11363685296194319745077),(1499,8707921672961711882405),(1500,229255087276082),(1501,12544200349672429731917),(1502,12544222867670566584397),(1503,58487999441028388546279534619038826524),(1504,1724932538856038453),(1505,767580859659038056000489144342),(1506,855786745484386458),(1507,1153060608600146113),(1508,17181909175),(1509,8191327264458147291295),(1510,1878054926186668085),(1511,17181909193),(1512,2435204423603860971538),(1513,1139547610694770881),(1514,1153060608600088769),(1515,140754200207544),(1516,152287461081116),(1517,140754200207553),(1518,27505866598602031528951835),(1519,8744603470484557111450),(1520,51176981723553700291208133365740044306),(1521,1747442836787339282),(1522,1878059873988993079),(1523,38387453497865138430500917),(1524,8265114235804579315848),(1525,69521204585165703364550792),(1526,1144037464950333535),(1527,1008922878186037335),(1528,11363460092572981370921),(1529,968378385838825650),(1530,1693419986250801193),(1531,628943363761993171978040287433),(1532,990910129817403588),(1533,1878059874593038386),(1534,122060220833975),(1535,218259165700130),(1536,4685968426419324624922),(1537,128657827389637),(1538,1153060608599883932),(1539,1013430327178862740),(1540,17181909160),(1541,96717644530287048760139807),(1542,12617996333166656921622),(1543,8744621485983115149468),(1544,1896074272699867186),(1545,15906611389),(1546,7822356347589263671432),(1547,12544222869869724082196),(1548,9445872493556225515707),(1549,1693419986855043128),(1550,115465402853035462873514063),(1551,1040453574143393993),(1552,517281374421898235633436216954623013380146),(1553,136355146301539),(1554,2031657),(1555,2031784),(1556,170980635459634),(1557,1040449724778659998),(1558,1040449725517078678),(1559,1040449725517078711),(1560,9371810782839703584831),(1561,1144031967324389459),(1562,139101912670389),(1563,102266125508775),(1564,633902376736029476273035395222),(1565,8634085102639039438944),(1566,12618144956902162472982),(1567,8523395679382683590806),(1568,7084410014100092207259),(1569,8634067138824910708890),(1570,571996609579925888952350089382),(1571,209463542431794),(1572,846777897163571347),(1573,1148554809076883643),(1574,1071983720075354287),(1575,155585995964444),(1576,67707815756651370304929928),(1577,17114800353),(1578,16711950520),(1579,12617996333166656446483),(1580,140754200305833),(1581,4259921471596003675862841356262681509642879004),(1582,12617996333166656397331),(1583,26106159122),(1584,1004406083547381919),(1585,314474552268048828302413512757),(1586,93696436785893249061896230),(1587,8154433759264740901000),(1588,1062978720179380399),(1589,115463853326510728799469615),(1590,114859537981652103437107245),(1591,8458354135214176801463328211165234),(1592,631425591512836702268013666487),(1593,1148547113099509926),(1594,8781690634857772146863),(1595,12986944728738331992096),(1596,1071983720075288751),(1597,990912328639266975),(1598,138549740404857),(1599,124259512279187),(1600,129206710657187),(1601,129206710624419),(1602,37783396461460141648576565),(1603,1053954476615459010),(1604,1139534415548391612),(1605,11364045560524539576340),(1606,1148554809278423230),(1607,71938207566065784774295717),(1608,6896811573466288735350374797869085),(1609,1148557009174143195),(1610,12544330956260780974100),(1611,207264519176242),(1612,1139531116745236676),(1613,4612231012812077891640),(1614,7121303499497524068499),(1615,1693419986183954488),(1616,990912328840544404),(1617,1139531116543770772),(1618,11363640236558076231700),(1619,127008761045163),(1620,1715937984387751991),(1621,846779546229661850),(1622,8523251546600273993878),(1623,115761731597579147449196669),(1624,140204444491992),(1626,9372022455321329320094),(1627,14020088499304699224117),(1628,1071983718196175017),(1629,1139513522209980564),(1630,123709756727446),(1631,123709756727479),(1632,105565935509676),(1633,1062978719441445059),(1634,12618009845614873600022),(1635,1720444882751512638),(1636,7707630123939681408462028938928172),(1637,1017933925329576098),(1638,9408807852129016660127),(1639,855784546461073431),(1640,12618036870511374032969),(1641,1153061708111863998),(1642,7121298996997744017558),(1643,1153060608667197621),(1644,1040437629345521833),(1645,1148557009039925468),(1646,999917329072120009),(1647,1801469539775602706),(1648,631425893227746743614176977082),(1649,7859218286896368222344),(1650,990909030104408265),(1651,1720444884026613847),(1653,11437274093764252966950),(1654,8781690634857973473426),(1655,1148549312122831006),(1656,1148557008704118959),(1657,1153061707239137439),(1658,1040455772227002534),(1659,1071983720075223209),(1660,1153060608600146101),(1661,959370087273791669),(1662,120960574890131),(1663,120410684539026),(1664,14698569890),(1665,1878060973500547109),(1666,13020651699),(1667,520008287764393781459795698734764506284098),(1668,1139515171880214698),(1669,8523188488507969790088),(1670,990909030104375477),(1671,7140240105511707274674432809435168),(1672,65289890294415920855236744),(1674,4685914397519326462002),(1676,124808261599429),(1677,990912328102273171),(1678,8375691108658105884822),(1679,986391685037899923),(1680,1148557008301629628),(1681,1058467972988494019),(1682,1711436585125814331),(1683,1711436583582212125),(1684,1711436583582310429),(1685,103366625961301253300936735),(1686,945889557857503962288917987359),(1687,11363464596172743024660),(1688,9298158932676165722259),(1689,16711876777),(1690,14093884482799194873911),(1691,1711436585058967643),(1693,940910600670035927345384603750),(1694,136902688039093),(1695,139650460450984),(1696,1148557007965921461),(1697,959377233696596128),(1698,8191345281055679766675),(1699,855785096552456355),(1700,990912328840585364),(1701,1139540462862295221),(1702,11476992165),(1703,12618117935304666701846),(1704,140204444393665),(1705,11437553318590417379366),(1706,1711436585125765173),(1707,959366238378991780),(1708,1148520721666203814),(1709,124259244089522),(1710,12544348973408069525572),(1711,103366736641765695558377542),(1712,1153060607593291963),(1713,972891332455989384),(1714,131405465313438),(1715,905324691983769764),(1716,69823804871354847736512678),(1717,7969948313477736579208),(1718,1076488969238724799),(1720,1153061708111790287),(1721,1153061708111732943),(1722,1153061708111470767),(1723,77680605195727223452459162),(1724,4543794602070552273357612181078166),(1725,76170591776986187913904325),(1726,15034097867),(1727,9298167940976408666268),(1728,76170591776986187913904337),(1730,1884360),(1731,8670969634170376511647),(1732,1884328),(1733,11363757335096324431913),(1734,1153061707239186583),(1735,102265051635863),(1736,1135030266232471725),(1737,67103463608383188885553298),(1738,4612172461069388365874),(1739,37782916801083178608140338),(1740,16711876660),(1741,76170997605355808047456415),(1742,8117553796212875280533),(1743,37782916801080429493313591),(1744,1121499673456427172),(1745,4686036004055584088123),(1746,1630414673927848043),(1747,1860056472474886203),(1748,9187491980683735875782),(1749,8523224523902394065032),(1750,1121518367436062870),(1751,1121510669915046084),(1752,571994493996662073095202496662),(1753,106663500832919),(1754,7969853714792596013192),(1755,127008761307339),(1756,1148544913472209071),(1757,968378385771577491),(1758,119860459299015),(1759,1153060608600137909),(1760,76472601789873624123146395),(1761,954871434978828435),(1762,8523287581994631192744),(1763,9408839380075791401135),(1764,8191340772507713486999),(1765,77077839544019371282784442),(1767,9335124487216131555484),(1768,1711436585058967637),(1769,1067454278904684692),(1770,140202699612334),(1771,8744603467186022228116),(1772,968378385771675817),(1773,103915929772194),(1774,7859263336088862007444),(1775,118211795779732),(1776,121510733455532),(1777,1148544912465666214),(1778,4464553466435654320178),(1779,9150593986731289845845),(1780,8670969634170376544442),(1781,115457101723629448165965854),(1782,1139532216055341243),(1783,1071983719001669795),(1784,14295916630),(1785,626468994619286449688080244892),(1786,139101912670395),(1787,539799590273130441112164728978),(1788,1153061707843092655),(1789,1148557009039925461),(1790,9408830389920309264538),(1791,1139547610694721729),(1792,1148557008301646014),(1793,71939757254709658328064167),(1794,616562149832790948802255569032),(1795,140203773452446),(1796,9408879910273146044591),(1797,1013427028240990356),(1798,127008828047506),(1799,15504007314),(1800,9445881514499979534494),(1801,1040435979809628329),(1802,77077839584549566758051999),(1803,999917328065290387),(1804,8523418197381021769911),(1805,589330490877111640419690897562),(1806,8523265057399156056214),(1807,6936804533563641110676),(1808,69823804938916539466498194),(1809,1148547113099649225),(1810,1040449724778561682),(1811,1148548760756347070),(1812,972878685320314901),(1813,61662338099343636215234720),(1814,1148557009174143183),(1815,8523301092793580413097),(1816,71032693937112161206100140),(1817,1148531167496429742),(1818,140201558532279),(1819,1148547113099706558),(1820,8301940157860812161172),(1821,12618117935304666701894),(1822,102766738411480520912969796),(1823,9445746394416463519904),(1824,117659959255191),(1825,67103463621887390765170847),(1826,846776247694729380),(1827,76776124715052714621108411),(1828,9372063005311704694879),(1829,127007687327907),(1830,139653010866271),(1831,963886880972759098),(1832,14363033683),(1833,65289816507438525834215560),(1834,76473192171274919294443706),(1835,102265185853589),(1836,1144037463138140328),(1837,990912328102305951),(1838,1062978719843868847),(1839,139104932602037),(1840,16913350765),(1841,140201558532283),(1842,8523323606392395554974),(1843,990912328840503455),(1844,208922913775676),(1845,9408830389920309264546),(1846,584364524697841972512619298978),(1847,846776247694729364),(1848,963883583378350277),(1849,9371765743541136859193),(1850,8634062631925674623125),(1851,932350688801276086),(1852,11584848046354197815322),(1853,777501304935034428973220593690),(1855,8117553783566612283539),(1856,67103500542408131735937186),(1857,8117553787416043864223),(1858,67103537435890781596934330),(1859,995400533492850834),(1860,8634062630276407222431),(1861,1013430327111753926),(1862,13020618931),(1863,8781690634857772146857),(1864,61662338072320388646641812),(1865,7527140876319328641172),(1866,63475763668198435427893396),(1867,963886880704323638),(1868,1153061707239121071),(1869,824258248953856148),(1870,1711470125062791260),(1871,123709890977964),(1872,106664776065186),(1873,1058470171340456117),(1874,113262516879511),(1876,106665178718354),(1878,1004423127856693406),(1879,69823546725040150986211486),(1880,8707921672961711890605),(1881,128658296529007),(1882,14020579443897663463516),(1883,128656485163167),(1884,1139532216458059970),(1885,1013430327111753878),(1886,68311430107225745406591139),(1887,67103500542403733286764700),(1888,106664910143639),(1889,116556353445975),(1890,71939794188732401953521810),(1891,65289927305006456960729237),(1892,11585118260682169860122),(1893,7084387493899240202298),(1894,131407344656581),(1895,1116998272919437369),(1896,140202833617055),(1897,6936804533563976687785),(1898,631420150387336677060953809086),(1899,138553901154425),(1900,636372513937292176323742294152),(1902,68310876628332994337489059),(1903,93094003535883734136274964),(1904,55617081735402543207702664),(1905,1062978719843958959),(1906,9298194964216057405525),(1907,71939609590682877617750162),(1908,105565330595899),(1909,940910600448629962464596279382),(1910,70729097265500169176367258),(1911,242664660703714292890971103287),(1912,14093884486098266865735),(1913,846777347407683748),(1914,8265105217605241397306),(1915,990910679573217437),(1916,130307833028780),(1917,114857324944414977893548158),(1918,2810219241349146010734283482082606881048961160),(1919,8486367067297953923135),(1920,9298167936026860560442),(1921,106663500800151),(1922,102266662355071),(1923,1013430876733325493),(1924,76775977033006586390978729),(1925,1139531116543811780),(1926,138553498247253),(1927,9298194964223439454301),(1928,8523251547150365376687),(1929,8302025745497400500383),(1930,67405695067783848804106410),(1931,9298212978621948969053),(1932,1058450378587398298),(1933,138553499222109),(1935,139650863120447),(1936,12214247475),(1937,1720480622986649694),(1938,1040455773703495846),(1939,1076489519061647518),(1940,8633941017688607113279),(1941,1720503715952058462),(1942,71032915225967507220488350),(1943,115461049714214774791553118),(1944,1008922878186299481),(1945,14094456492184780660830),(1946,986399931912011934),(1947,138554169589859),(1948,115461049714214774791528542),(1950,124258908332213),(1951,1013432526403387566),(1952,1144045712696926382),(1953,855786745148760218),(1954,9445881510652829982910),(1956,7527140881267734954138),(1957,121510263587013),(1959,67103463590368790980288686),(1960,584369360880758296593372102825),(1961,1148554809949610209),(1962,9408830389920308936850),(1963,67405768890801585246396594),(1964,990909030104334517),(1965,1013430326977437892),(1966,4686036004055584063548),(1967,102762089264516544363667485),(1969,986401580642582683),(1970,71637046152928840081957045),(1972,579422437386238531228627591315),(1973,66195846807381092649484442),(1974,5152356036068989946091276221153440),(1975,8744625990132565426349),(1976,1720503715952058430),(1977,11585118262331840045098),(1978,7822239241349198676025),(1979,7379517383580169338937),(1980,70730462473201304254800026),(1981,8117553797861740028051),(1982,968384434159239314),(1983,8707921675710759395486),(1984,58487999441027179251516035714464874526),(1985,1139540462862434485),(1986,1071985918628880557),(1987,9445746381770938777769),(1988,71335294173751263377039523),(1989,115459500160689885913268276),(1990,96718529974004236287385648),(1991,11585253371970129977397),(1992,102762273731957281459183645),(1993,124258908332179),(1994,616559429380703376620538478738),(1995,7010609527555859275949),(1996,1860040527677186101),(1997,71032693937112161206247611),(1998,846779545692692634),(1999,1139541013624692885),(2000,76473229051235223052107945),(2001,8486367063999016386617),(2002,986394983572717723),(2003,8707921672963188465868),(2004,1153060607526346933),(2005,118210520432791),(2006,77077138554220025931382943),(2007,9445602264932790116512),(2008,940910600817609879935061016701),(2009,1121506819946389670),(2010,67405768890801585246396563),(2011,67103500542409780936261790),(2012,67103500542409780936302778),(2014,113261375922331),(2015,69823362217059869948977298),(2016,71637046152936537535758494),(2017,208924121595996),(2018,1022614642672521157640169947234),(2019,58337681405931763935813792),(2020,77077655112609079869554862),(2021,15385548444354470494267),(2022,7121289988698977624212),(2023,105565599539261),(2024,1711473424000327772),(2025,972882535221813384),(2026,76171108344370895697600716),(2027,77078319276469324007325879),(2028,8781708649257691111597),(2029,9445746397716005068959),(2030,131407344877727),(2032,105565196361787),(2033,77682818958157147962515625),(2034,9335124487215796412627),(2035,1148557009174118593),(2036,990912328840585412),(2037,77078356129423425579745483),(2038,76472749431399451878441118),(2039,16711868585),(2040,1076488967493869762),(2041,1148531167630713006),(2042,140201558548671),(2043,72241951798120116749811859),(2044,106663836426386),(2045,68010231800608349406535826),(2047,1724932538856071221),(2048,5132029052160668496919233169817755),(2049,1040455772562571422),(2050,16711753897),(2051,130307161989326),(2052,9372067508910460190900),(2053,16711753909),(2054,136902620946615),(2060,999920078253842627),(2061,127007016403107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2458785 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3415ec01b16ed 0xb8c4c943cd96f2 0x3e4c00642e3818e 0x20e22b7cd011b0e) (w 0x34228802d0dae 0x3e6c2b786b71a62 0x5a445788dd1a02 0x92c72588dc8adf)) (q (w 0x366c79649358ade 0x1adc0628e1a93d3 0x70412588af13d2 0x2aee6578728952b) (w 0x15644258ffb0151 0x46446e8fbf0022 0x2aec49d484b821e 0x212c5a089391577))) (q (q (w 0x46419e800b000e 0x212e46e86b7021e 0x212c7b2831d0635 0x3141788a950d8a) (w 0x136c35b836b06b6 0x27a40e0824b126a 0x23740b488af0ade 0x24e478f8aba863b)) (q (w 0x15be0be8a6c86d7 0x212e10282cb033d 0xcec425899f06d5 0x1b140138f3d03ea) (w 0x18ba19dc8dd0cf2 0x9140b28e410596 0x3cf419d82eb03d6 0x3a7c0d885af1a02)))) (q (q (q (w 0x1aec46e8679040a 0x59219dc169115e 0x1d5410e8317070a 0x1adc2b786bb0676) (w 0x3d3c2c2806f004e 0x100c2d585af1d3e 0x3894006818b078e 0x34041078f3d05c6)) (q (w 0xc740b488af11ba 0xcee7128da8843b 0x16142d780c51705 0x2c15e84550afa) (w 0x22bc35b82eb13d6 0xb40dd824b1e7a 0x23740058b7f018a 0xdae10e8169063a))) (q (q (w 0x2e843e1819b1df9 0x5e433c86e3040a 0x33ac46a419b8496 0x224c42987d11152) (w 0xcf40b589390e16 0x1b8c4de867919da 0x66c5868e65004e 0x83c209824b000e)) (q (w 0xb0c73082f50016 0x104c2aa8703115e 0x874005831d041e 0xdac46e816909b6) (w 0x19e43e182ea8337 0xe16125813f0282 0x1b8c17881470cf1 0xe147328027018a))))) (q (q (q (q (w 0x92c18e88dd0336 0x1554209419b843a 0x66c3aa820f0dfa 0x874005836b09b6) (w 0x66e0b488dd063a 0x3f646808e9f0af9 0x87643f844f0daa 0x22c1f685551f29)) (q (w 0x2b7c0c4431d82fe 0xcec20683d1063a 0x16142d580c7001a 0xa42518db70afa) (w 0x66c6808f3d0056 0x266218ec16911ba 0x10446d4433b8966 0x23740e8831c86d7))) (q (q (w 0x35ac05286348c5f 0x155420384b30e06 0xdec179857114da 0x128c0bc8185028e) (w 0x5a40cd802b0052 0xc74125800b11ba 0x110c25840a58c5e 0x3af474f845a8963)) (q (w 0x116e251813f1b6e 0x3a7c06084b1003d 0xe341c981eb05e2 0x15541f486bb08b6) (w 0x1bfc37e813f028e 0x92c00588dd0946 0x22bc18e80a50eaa 0x23740b4819b043a)))) (q (q (q (w 0x1bfc3168702814b 0x127c24d867d0502 0x34c44c9858506f6 0xa4015800d018e) (w 0x29432b86550dde 0x66e0b488af11ba 0x66c10ec2e30019 0x194c32b86550dde)) (q (w 0x38120cdc8dd014a 0xd5c538833b0022 0xdac0068d311326 0x27c410e88af11ba) (w 0x1954377819b0eaa 0x237405286530cae 0x71468f40a582d2 0x1284252867682d3))) (q (q (w 0x87605288dd0337 0x34ca18ec6230c49 0xcee0528c590c52 0x21344e28f231275) (w 0x189c31586fc86d7 0x8141008678871b 0x7c1c6847c8403 0xbd42c181eb0182)) (q (w 0x24e43848e690b0e 0x398405285cd06d6 0xadc788436b8d76 0xcec0b2836b048a) (w 0x341e083c70402 0x3cf40168ca71456 0x2942f786b72006 0x320b2c8dd043a)))))) (q (q (q (q (q (w 0x6fc3558a2b08a2 0x3cfc0b2833b8dae 0x87405285ef0d6e 0x7e463d416591ba) (w 0x7e673083c71272 0x34141b5c8f305e5 0x217c4f681f9071b 0x76c08e82ab1e46)) (q (w 0x173401685ff018a 0x76e79e821d014a 0x329c35b8a2b1c49 0x83c0ed8027171a) (w 0x59410e80a511ba 0x11dc78483ec83b7 0x17fc228882d18f6 0x46c08e84c483f3))) (q (q (w 0x23740fc8dc48557 0x7e42018adc83f3 0x91446e875b0dfe 0x114463d8b7905da) (w 0x31408e82ab001a 0x76c0b28f3d014a 0x1adc4158e2483f3 0x76c0fc860d2006)) (q (w 0x59410e80a511ba 0x1834712900282cb 0x11445558f6a83b7 0x1b5c0df86ab0af2) (w 0x23ac1c241f998d2 0xb473281bb03f2 0x26f2155c24b0d6e 0xe1608e8f190dc6)))) (q (q (q (w 0x92c1558027018a 0x29446e8f3d02ca 0xaae6808165843a 0xb40dd86b705e5) (w 0x51c37186788727 0x9c08e82f31e32 0x1bcc2bb82ab0726 0x87405288dd02ca)) (q (w 0x2a5c0fa858282cb 0x400c3a785ad078e 0xb9c052800d03b6 0x1432155c8dd0dea) (w 0x202c1f6c9071ca2 0x2544791845b90c2 0x83c1f784031276 0x2374173800d0b9a))) (q (q (w 0x87415585ff0bde 0x12c60b28adf014a 0x34258890d1401 0x29415580c5023a) (w 0x33fc0b282e7043a 0x9c1c2416585ce 0x92c72585770726 0x29446e821d02ca)) (q (w 0x28ac0ed89eb02cb 0x66c35b802d194e 0x11f210ec8dd014a 0x3efc1f485e90976) (w 0x2c3416381a50852 0x15b42bc83170d76 0x39940c182f305d6 0x3cf410e800b0496))))) (q (q (q (q (w 0x28ac100900302ca 0x66c35b802d194e 0x3c5210ec8dd014a 0x1adc653821d0de6) (w 0x29446e819b005a 0x15e42228f48843b 0xd640cd802c8557 0x29446e821d0af6)) (q (w 0xcec79f421d82ca 0x17ac35b8f2d0bd6 0x7e401642e791ba 0x59410e8bd30336) (w 0xbc20fcc8dd014a 0x21fc306433b9a9a 0x138c26d82e7001a 0x237410e81f909c2))) (q (q (w 0x394449941f9814a 0x23dc2c38e611272 0x100c1e3895118f6 0x15ec01485ef041e) (w 0x3141b58d0502ca 0x17fc46e8027023a 0x26f210ec0a503f2 0x9c01486e30496)) (q (w 0xdac379821c85cf 0x31401388dd05ce 0x87605281f9023a 0x1c9a173c99b02c9) (w 0xe164a8893b08b6 0x31ea1c9cabd0e4d 0xfa622883d11e96 0x161c49c83931275)))) (q (q (q (w 0x2d8c35082f518f6 0xfa4006824d1456 0x15ec2e686770d8a 0x31410e8f1911ba) (w 0x7e41738165023a 0x1b141c24393814a 0x31ec6c8826f0d46 0xe4c1f78413078e)) (q (w 0x17bc01485cd05ce 0x59410e811d0af6 0x340405281f90bfe 0x31408e821d1e32) (w 0xe320b2c0a503f2 0xb0c15e41f9804e 0x31c68d8cab08aa 0x1c0c3a7800d005a))) (q (q (w 0x195437885550dfa 0xc742f586530cae 0x87646e80a502ca 0x3d041058a2b0019) (w 0xb9e1038a2a84df 0x9bc016867d001a 0x26243e1867c84df 0x874209826f84de)) (q (w 0x195405285e90bd6 0x23740b286530cae 0xdac5388862843b 0x129400680c71cfe) (w 0x294137802b092e 0x194c32b86550de2 0x1c0a18ec8dd02ca 0x1834204851315ba))))))) (q (q (q (q (q (q (w 0x29410e831d0942 0x1f44542421d91ba 0xe164f5821c863b 0x275c1c88d9102d1) (w 0xdac0c482c713e2 0x12940638e7f0cfa 0x18345c6800d0942 0x195c32a86f1014a)) (q (w 0x87446e81650ca6 0x35dc3814169870a 0x144c61580c70dfa 0x5a42fd826f001a) (w 0x195c32a86f1014a 0x87446e81650ca6 0x34063836a82d3 0x5a41ab82b11e22))) (q (q (w 0x195c32a86f1043a 0x5a646e81650ca6 0x87615e8b791ed1 0x5a4062811d03f1) (w 0x59432a86570ca6 0x314c052c8dd014a 0x1b74206867682cb 0x1adc6dc802c82d3)) (q (w 0x2374706800d02d2 0x2994536426f814a 0x29436e84a302f2 0x9bc01688dd0cae) (w 0xac61b78db884df 0x113c221897901e5 0x264c01685850dba 0xac400384e3018e)))) (q (q (q (w 0xac413788dd014a 0x3ce0b280a511ba 0x1b7c006840310b9 0x180446e802d04df) (w 0x19e215ec0a501e6 0x3432a82c78ade 0x237401686df06af 0x29407982bd0c02)) (q (w 0x398c36f89bc857b 0xe1632b824b005a 0xe364828f171341 0x87433e900b0825) (w 0x37e45158743040e 0x32ac36f836f0c72 0x2412680c7005a 0x59446e8385057a))) (q (q (w 0x29407986010bfa 0x37e4300802c81e7 0x23743a5835d1896 0x2e52079c0f3014a) (w 0x8fc2bf83cd1b22 0xa44a0836b09c2 0x3141b88603004e 0x402c209867a82cb)) (q (w 0xbcc26d83cd028e 0x195c1258e4b05da 0x32343a181650016 0x3144748c4b1c6e) (w 0x3cc014860306e2 0x112a079c8dd014a 0x39e2c2857d01ce 0x59645f8bad1151))))) (q (q (q (q (w 0x400a10ec6d70d55 0x2caa15ecdb7078e 0x5fc15a83939ad2 0xfa636a8fd4879b) (w 0x33ca206c6d719ed 0x2862214c74b0c06 0x2bb464c445b8c02 0x2c1e78ad488fb)) (q (w 0x4542c28b7f0012 0x140224bc3770e6e 0x154c51e44b19b3a 0x12c626a84b08977) (w 0x24005824f170d 0x3a40768500898b 0x19647d240e98266 0x1b6422787e30b0a))) (q (q (w 0x34cc6c445138c02 0x135428945718a9e 0x15c62b88d848a27 0x5522bdc3c107cd) (w 0xdcc3a041558612 0x3cd43cf800c8c47 0x71c73646259b26 0x18ae1238e4a8c4f)) (q (w 0x32b2317c3731bf1 0x195437a46a186e6 0x20b632a84129057 0x19da425c6dd1165) (w 0xf1c42e48638826 0x4545bf8585115f 0x2c0c01648b38e82 0x496092838891d7)))) (q (q (q (w 0x400a479cadd0f7d 0x3d3a486c5b11a32 0x1eaa499c65502d2 0x934289800d1baa) (w 0x13544c58c810c72 0x363a3d5c5710a27 0x372422a8b7f0036 0x3d5c62184fc926b)) (q (w 0xb4137824d018e 0x1bf430086030e6a 0x15c40e888f30a9e 0x10aa4a0c7ab09aa) (w 0x16c400684b90806 0x324cfc4d509fa 0xb8c4cfc99f07c2 0x34cc0c449bd89aa))) (q (q (w 0x26f436e8de31592 0x7443d589410562 0x15c437e874909aa 0x10d23d5c8f30a9e) (w 0x140c2d884b9013e 0x25062a784d509fa 0x400c024842519c5 0x21a433449bd8dea)) (q (w 0x21a657c8279067e 0x235443488491131 0x214c41187c90fa2 0x402c69989391d3a) (w 0x18fc378805100e2 0x3984501828f137a 0x153c280858707a6 0x14042b680e9056e)))))) (q (q (q (q (q (w 0x135450189411cea 0x52433c48238a9e 0x3432b8e4b1093 0x1cc44a083e11046) (w 0x280c6a886010c06 0x1bf43a187ab0e92 0x23cc2b884d50a9e 0x21a621280a89047)) (q (w 0x392c0a4810b0cf6 0x2bac4cf8d930cae 0x39d41f08b7f126a 0x153c26a8a031282) (w 0x2624434867c9133 0xb407486df1b72 0x2dfc49a88990186 0x35444a083e11cea))) (q (q (w 0x1bf43d587491406 0x23cc2b884d50a9e 0xa043a048699046 0x21a436e884b1bc6) (w 0x23cc5018d511046 0x2622140c7ab0ae2 0x109441a8e371b6a 0x10c02485030a02)) (q (w 0x100c2038149001a 0x1b4c4c586770cf2 0x15c426a82810ca6 0x23aa140c8f30a9e) (w 0x180c2f6875f19de 0xd5c016454f8c02 0x1cdc7a243578e62 0x1414030835711d6)))) (q (q (q (w 0x1804301838509aa 0xd5e140854f0b66 0x15b47a481b11ba9 0x153e1ae8de10b62) (w 0x8042c181f5074d 0x3432a82bd0dea 0x28c04e80611baa 0x13543018ca109fa)) (q (w 0xd743008603070a 0x24f20fac3570a9e 0xb2100c9310d5e 0x1b74158875f11d2) (w 0x2b621abc28115d2 0xf1c6e2854f8252 0x2dfc2c28bc503ae 0xc5401680c51e92))) (q (q (w 0x1b741588de10b62 0x13540fa828115d2 0x3d8c2bf431586ba 0x2ba436e82b1062a) (w 0x7d4140835709aa 0xd5e1c2800c862b 0x15c66db86571ea9 0x264c0628f3506ae)) (q (w 0x16cc2bf83578afa 0x7d415884d5062a 0x16a41ab89d4862b 0xb21abc2b109aa) (w 0xdb412286dd1c86 0xc5239bc2b11592 0x7d60fa873706ae 0x15c20b4c65502d1))))) (q (q (q (q (w 0x3218ac57d1326 0x400c32a890d1a36 0x180c60183851ce2 0x24ca1abc1f50c02) (w 0x1eae15883e70f62 0x7d626a81f506ae 0x15b40d88f490ebd 0xd5e6f085b10b66)) (q (w 0x208e1b78fb50019 0x5c632a81710059 0xb1a0fac51303e9 0x18048018dd5135a) (w 0x2c1446742c78c06 0x15bc33e45139146 0x19542098dd50dbe 0x19f2163c601058e))) (q (q (w 0x1b7c0be8679105a 0x20b63a28b1c8adf 0x24e473489a91179 0x1d7a434c9ed104a) (w 0x1b7c6dc873906ca 0x9c5758fb69133 0x23ae26a857d0056 0x1bd4127895514d9)) (q (w 0x11540058655078e 0x40040208029003a 0x2c743a38ca31fda 0x13542be87b10afe) (w 0x50c0a481a291e7 0x28c53980a1049e 0x135465084fd0dea 0xe9c0cb81ea8143)))) (q (q (q (w 0x1a247bb40a38442 0x30c70780a08293 0x3ee439e875f1f6e 0x1ec47ac88f30afe) (w 0xb1c14084d50afa 0x1be2050ca6d03ea 0x3a7442987750292 0x65e49b81499272)) (q (w 0x19626a8d9300ca 0x36dc3788ed3032d 0x20cc313406580ca 0x195c6db4833800e) (w 0x1944198d93001a 0xe541cb8171005a 0x1d7c63883670722 0xa0426a86bb1132))) (q (q (w 0x15ba032c7410e72 0x19f2419c3771096 0xdcc0bf802d0936 0x22ca419c7411066) (w 0x104c33e48f38052 0x1d041bb884b041a 0x243432a86b6921b 0x192486c7411096)) (q (w 0xa044a682c703ea 0x2842d98de10b0e 0x229c41389a89267 0x20fc75a86f910aa) (w 0x161421b88691272 0x1d7c39e811506ea 0x2506140893709aa 0x33540a482b91c55)))))))) (q (q (q (q (q (q (q (w 0x383c7df83d10cea 0x37242c28fbd0186 0x5fc7a881489327 0x19541e381c70cf6) (w 0x8844c98ff10016 0x25041b38a6d0d76 0x1b7436f8937005a 0xb1c26a89330d8a)) (q (w 0x16c46f08587129a 0xa0405085b303ea 0x28c19281489267 0x24dc53686bb02fe) (w 0x36e47de81c70ebe 0x19ec00580e70e7a 0xf9c7428d190b0a 0x16cc49987b10af6))) (q (q (w 0x2842c38de10b62 0x7d414084d5129a 0x153431a40a1858e 0x16a47df8445096e) (w 0x3edc7de80c314da 0x3ee46dc87410dba 0x16a44ea857d0f62 0xb1c0fa84d50142)) (q (w 0x22647f9875e8143 0xa046f085b31fb2 0x1b4c39c8e370ca6 0x39e71b8fb90147) (w 0xb1c71b8de907ce 0x52605081f509aa 0x454209898918e5 0x27544b98d231c6e)))) (q (q (q (w 0x2840a485a90bda 0x398c59940a189aa 0x104420789ad126a 0x3aec4ea8e8b0226) (w 0xc520a4c5fd09aa 0x2654574802d0b66 0x17f4158828109aa 0x62c062838483eb)) (q (w 0x26b4710418b8afe 0x22a2163c6dd02e2 0x1be441e87cd04f6 0x14840b583a7051e) (w 0x145c33d8071021a 0x8a471281d70a3e 0x2f147a183171e92 0x23a41b880c50ebe))) (q (q (w 0x16c42d98937058e 0xb8c707818b1bc2 0x1cdc3d581f50dba 0x17f414084d50562) (w 0x23aa086c0a10292 0xa0401688990b66 0x13542fe88f30292 0x161c0328de08317)) (q (w 0xf9c2908fb91fda 0x62c20881690a2e 0x17f426a8b3311e6 0x19608680a10292) (w 0x3edc089853d0a31 0x13542be857f0f62 0x62e08680a10bfa 0x2c8c37a8241032d))))) (q (q (q (q (w 0x30c28c800d0a42 0x13542078b7f126a 0x3a420fac5b30b0e 0x13e40cb8a6d0572) (w 0x147c28b80890a42 0x161c39e875f03ea 0x1b742d8802d1bc2 0x135403286df0bfa)) (q (w 0x16cc14080a10292 0x3892086c10d0316 0x3fdc5bf89d90016 0x2dfa0a4c1150232) (w 0x43432a8e0f0186 0x62c2d8802d0292 0x135403286dd0dbe 0x1892032c0a10bfa))) (q (q (w 0xac208884b1c2e 0x2654016410d8bfa 0x194c2fe82b10fc6 0x46427f41498da6) (w 0x16a475d89d50a6e 0x37a426a83e701ce 0x2842fe8e370292 0x306438e406580ca)) (q (w 0x39e0f48ef88143 0x1c747d48b21181d 0xa044a441498e32 0x6ec73182ea8317) (w 0x238a0cbc24b005a 0x239c03286810d12 0x1c82032c0650502 0x29a0ddc2e1134a)))) (q (q (q (w 0x398442741f58022 0xb1e2a6869284f7 0xa1a170c6391ba9 0x1bac16b43158552) (w 0x13e63a38bd487cf 0x1d7a27fca8d1021 0x1cfa2bdc73906ce 0x3c2a312c3650db6)) (q (w 0xf94785469387c2 0x346c0cb800c8e6f 0x1cdc22a8df50e7f 0x180c30080650d26) (w 0xf4410382aa8d27 0xf8420186550cfe 0x148442742ab89aa 0x2ebc7308c7d09fa))) (q (q (w 0xbd41ce8b11033e 0x28ac655820703fe 0x3994006824d018e 0x135400e83e5191e) (w 0xc5c39f47ab8ebe 0x1d7c15587ab08aa 0x180403282810e76 0xaae349836f0c06)) (q (w 0x1a4e1ce83a31a21 0xaae14082ab1291 0x252439fce0f0de9 0x19411f83e51ef6) (w 0x24b23d5c28109aa 0xc6c0cb82eb0362 0xdbc155823f0f56 0x180401686030c02)))))) (q (q (q (q (q (w 0xf947f441978c06 0xaae7f480648363 0x108c3d5cdef1291 0xf8473a800d0a02) (w 0x19414084d50556 0x33f40324197832e 0x1f8e64288be8f63 0xf420cbc7b1032d)) (q (w 0x29d400647b18806 0x118c22f861891c7 0x3e0c61a8dd691cf 0xdbc1ab873a91d7) (w 0x1c2463e43578502 0x2ebc37c883f13da 0x154459e8c269267 0x25247078a749283))) (q (q (w 0xa044a083e1001a 0x18042d884b900ca 0x1804016894d832e 0xa3c3f149938c06) (w 0x10940d289391126 0x24cc10d817d0cfa 0x1f402847e39cc2 0x24e23f1c7e30492)) (q (w 0xa3c0a788bf069e 0x5f400781a50342 0x1f8c41d8c270436 0x208c4a08e751292) (w 0x264c0038009005a 0x17f4032828109aa 0x15b46f085870c06 0x16cc30085b10972)))) (q (q (q (w 0x27b47e1414f832e 0x20fc439421b9cc2 0x1b414782bf0436 0x17f41ab894d0486) (w 0x65c2d985b10b0e 0x180c300802d029e 0x1804016828112ee 0x254c032406d8c06)) (q (w 0x1afc02688ea829f 0x24da0cbcf831642 0x1eaa036c28100da 0x3a045758ecd0936) (w 0x15f403282811fd2 0xb210dc4d500da 0x75c1d3434f8562 0x3d2418b8129013e))) (q (q (w 0x2dfc3af83c71572 0xdc406288e90b0a 0x2ba436e84b9069e 0x16c46f0828109aa) (w 0x62c03285510b66 0x19426a85510a06 0x2a0204fc21b00da 0xac45748ecd0dba)) (q (w 0x27c4a4828109aa 0x86c2d9806d0502 0xdc40628bc4813f 0xc5e1b78f968437) (w 0x2dd21a7c4450019 0x4543a04357858a 0x8841a0456d9fba 0x1d7c0a18c270f57))))) (q (q (q (q (w 0x1ec439e8e8d049e 0x13547078e870dea 0x27c2d98de10502 0xaac2b9806500da) (w 0x1042a885028287 0x50e03284d50286 0x342258551133d 0x27c15585b500ca)) (q (w 0x37ba127c06d09aa 0x2c22a8ff10936 0x378c5b681ea8fc7 0x1d7c61383970722) (w 0x115439c87410936 0x71c12780091fee 0x1aec2d88de10fc6 0xaac2d98899013e))) (q (q (w 0x16146be80650502 0x50e03684d50286 0x71e24d83c716fd 0x50e14081431291) (w 0x19404f8e751a91 0x15c20f5c1430b66 0x50c575806519fa 0x252426a806d0afa)) (q (w 0xe645b4424f8502 0x1d0439c8377072a 0x13dc73a84d511e6 0x27c0368c271132) (w 0x1940a1824f03d6 0x109433d43918502 0x1d7c37a81791db2 0x30c39e8e0f001a)))) (q (q (q (w 0x1b740168b7f1d12 0xf8426a8c270722 0x50c1278de10d76 0x1b414081eb1132) (w 0x3a246d8424f80ca 0x1b740168b7f126a 0x135444c824f1fae 0xf8404f806d0502)) (q (w 0x25240f580650286 0x53e0a781438502 0x24d414681150059 0x1b7432a867116fe) (w 0xa047eb84d51132 0x15f475b819683d7 0x39d426a85b30afe 0x93e121826c832f))) (q (q (w 0x1ce42b88325072a 0x3b345758e8906ee 0x6221c8c57d1daa 0x1c4258de31d26) (w 0x1946c9802d009a 0x32026c4d50b0a 0x1340618e0f1712 0x622026c4d50b0a)) (q (w 0xf0c2198c9d0332 0x71c3a0884b1bc6 0x15cc7668aeb0fc6 0x16d427b804d1afa) (w 0x39d41f084d50722 0x1941f281971132 0x7ac37a404d8502 0x65c26a804d047a))))))) (q (q (q (q (q (q (w 0x50c4a4806507ca 0xa040a7806d013e 0x1347ad8064809b 0x10cc04c8c0680db) (w 0x2bac259849b0c6a 0x17b42a5857d00da 0x19426a804d0b52 0x32036c2e1009b)) (q (w 0x367402184511092 0x194c26a8ca11316 0x62c036804d0da6 0x1b0c2288ec480db) (w 0x27e00d80191072 0x1b6c41a86530315 0x180c036802d009a 0x18e4064406d8c02))) (q (q (w 0x28c0c540c9804e 0x1b603682ab009a 0x37520a1cc131bad 0x252432986d311c6) (w 0x194026806d07c2 0x399c35b414f8502 0x28c71b865312e6 0x28e4a4804d09aa)) (q (w 0x19da0a7c281029e 0x20d402185010846 0x19426a86531316 0x1804301802d0db6) (w 0x53c03682811292 0x1a2c43c406d809a 0xa0403680a2829f 0x3432d809e80db)))) (q (q (q (w 0x27e01386db0192 0x454051ce371291 0x348c04f8281005a 0x20b426a85a912e6) (w 0x13403685ed13aa 0x1340208c06809b 0x17b403289d50a96 0x2d1c109404d80da)) (q (w 0x91c1464065833e 0x1be2036c3730302 0x3c0d0409f9762 0x6062a884ec8193) (w 0x378a0c5c1c70b09 0x1a047d1419782fe 0x338a0f5c6f90333 0x26c1d44213801e))) (q (q (w 0x6f4355409b875a 0x38dc32986b6837b 0x2402140c0270056 0x29b2155c8f1153a) (w 0x18042fe82e18ade 0x268c68043919292 0x23921d6c6f30aee 0x10741f643c38d12)) (q (w 0xfbc33e441d91ca 0xfb45548a628847 0xfbc48e890711aa 0x9bc51582070cfa) (w 0x18042e68893070a 0x1342fe89450c06 0x24dc1b786df0722 0x10963218f988723))))) (q (q (q (q (w 0x298c3218f991079 0x241c49788d5117e 0x17f4449891d1ca2 0x252449b8391009a) (w 0x27ec063873e8723 0x8fc39d83ad0ebe 0x228a1d6c6df06de 0x204411482330d42)) (q (w 0x22e2276c8b90c86 0x13447b44f78a26 0x3f2c1b98e128a27 0x32e41f7878b1012) (w 0x1b7c321868b10f2 0x1734026892f117e 0x241c2b7c5130bfa 0xeb402685fd128a))) (q (q (w 0xe464a489370722 0xfbc3e98a550cf9 0xcfc4338aad0dda 0x1e2c31f8a56875b) (w 0x1f44405879104ee 0xfbc55645718982 0x241c36f85cd1972 0x1d0c7d889388aef)) (q (w 0x22a43e4862f10a6 0x15dc43c83ad105e 0x1b7c2e68893045a 0x241c29188d51ca2) (w 0x190c47b88bf123a 0x3cc170900b125e 0x17f4026839111ba 0x190c6f243918c02)))) (q (q (q (w 0x23d464d88fa875b 0x27bc7d8457791f2 0x18be77289248b63 0x1eca338c29f1581) (w 0x27b47d846a181f2 0x166c20e8d5c8d87 0x20fc4e5891d1272 0x211440e883d147e)) (q (w 0xb9c33e46ed928a 0xfbc5cf86ed04de 0x173441e8a3f0f16 0x1b7c2fe894506ca) (w 0x144c026839119e2 0x25c40328bae85cf 0x31c10381ff1c12 0xb841378a2b049a))) (q (q (w 0xb9c64f828f070a 0x1b7c30186010bfa 0x24dc289839106ca 0x20442b78af8818f) (w 0x19f480181870c7e 0x20f451f878b07de 0x180c30085cd107e 0x1920ffc4c10dbe)) (q (w 0x15bc613821f02fa 0xd940ff8c9f051e 0xe4436f85fd128a 0x24dc28980c7009a) (w 0x1964a485fd120e 0x19446e874b0c29 0xa640b240658722 0x31d40b58ee91152)))))) (q (q (q (q (q (w 0x22fc1f683ef18e6 0x20f43e68a3f11aa 0x251436d86390b9a 0x194329804d0bfa) (w 0x60c2288cca818f 0x329c33c809f0d56 0x251436d80c7081a 0x194329804d0bfa)) (q (w 0x229204fc949126e 0x32a445040c79952 0x263a0ffc8cb1dd6 0xfbc801424d8e8e) (w 0x173441e8a3f0f16 0x17f44a286030c02 0x144c0328653009a 0x17c6e9899684df))) (q (q (w 0x15d42288579001a 0x2ebc35286ab0306 0xa3c2068ca70cf2 0x251436d826f0df2) (w 0x27c026824d0bfa 0x1b6c63c80650ca6 0x17f448380650ca6 0x17f400b409f926e)) (q (w 0x1340328639013e 0x186c24086a0813f 0x206c3c581cb0c32 0x21143ba8a3f103a) (w 0x1ada0c1c59b107a 0x237432986030c02 0x9be329840c849b 0x194c30186012005)))) (q (q (q (w 0x293c13b42e191ba 0xfbc3c5880d0fa6 0x8cc19f829705c2 0x236446188ad10fa) (w 0x18e42fe85cd1216 0x1d0c3a586530db6 0x2374137824d19a6 0xb862898065013e)) (q (w 0x8cc14b857110a5 0x22a443c8ee913ea 0x237413786db1e1a 0x1e2c331880885cf) (w 0x166c119900307de 0x130417388cf1136 0x1d2c3a18513117e 0x2374329824d19a6))) (q (q (w 0x180c0328639013e 0x241c17085cd0c02 0x1b6c63c424d8bfa 0x241a170c8dd0ca6) (w 0xb84126891d0a46 0x17f4032809f0a26 0x27e14c83ac80cb 0x2f62126c22d0759)) (q (w 0x186402c845f0616 0x206c6ae8a8b18ba 0x272c4f68a3f103a 0x20fc41e88450eea) (w 0xa643388a6113a6 0x3752170c5230982 0x383c35b406580ca 0x36e4173c0270056))))) (q (q (q (q (w 0x13841e38d92870b 0xe1603283848723 0x1a946e787110fb1 0x138c276891b0ca6) (w 0x1f3413c8071070a 0xa6437c883f107a 0x247c45188b90466 0x1ce4158804d128a)) (q (w 0xdcc104833d0dbe 0x130428480651b72 0x108c3c543858a26 0xa6460d883d147e) (w 0x14244a288a90dbe 0x117e3218aac875b 0x130422f82811261 0x22ac15888c10466))) (q (q (w 0xeb42118db906e6 0x83436f804d128a 0x14240328db906e6 0x19fa1d6c3850a26) (w 0xe4600486550722 0xf5402c813712c5 0x272c00a859913a6 0x1e6c60d883f0f8e)) (q (w 0x72416940158f06 0x1df209bc2f9070e 0x8cc5d68137002a 0x1e243d680bb117e) (w 0x1f343bc8c910f06 0x20f442389cb0fae 0x130414c8c1b107e 0xbc45485d50bb2)))) (q (q (q (w 0xcf40f6855d05ce 0xe141d6893706e6 0x36e41588513128a 0x2354026850900ca) (w 0x35f460a401599e2 0x5600a8948826f 0x15dc41f865318dd 0xbec14c8a610466)) (q (w 0x23ec45a88c9113e 0x3ec479b8fc48393 0x7b641f883d13da 0xa3c4868b65129d) (w 0x166c6cf42d38df2 0x22ac10084c10c86 0x23e44608931127a 0xa040f682d3123e))) (q (q (w 0xd941b9820d0406 0x1946dc82b10dbe 0x542848945004e 0x176403a4015809a) (w 0x7b6317892a80eb 0x234200ac0151291 0x31e34081ed018e 0x1d43c689671abd)) (q (w 0x8dc11a880b1482 0x8046e88d9710a6 0x24c432484c10b36 0xac44a441ed927a) (w 0x1941588926846f 0x5448342d38d02 0x270c20483c2802b 0x1b7c1068391126a))))))))) (q (q (q (q (q (q (q (q (w 0x9c01580651b72 0x5600a84db05a6 0x22e4451833f119d 0xa0400a894885a7) (w 0x3c09b401580ca 0x5600a894885cf 0x246c46786af0fb5 0x308217cc9211146)) (q (w 0x25140ff438585f6 0xe16119838483ff 0x1cf200ac015126d 0x36e44a443ad8ebe) (w 0xdcc1b2890c87ab 0x108e01386df1b72 0x2be217cc2f91171 0x230c7808d952016))) (q (q (w 0x365c46544ed9c9e 0x15be46c889b0466 0x15c649c87db1151 0xbe427688f70ade) (w 0x2cc21186b70c7e 0x39841b9836516fe 0x9c079839112f2 0x1b7c0328db9041a)) (q (w 0xac026801511ba 0x1b7c377867885f3 0xa0417c442391ba 0x23746dc820d0846) (w 0x36b217cc065002a 0x8341c8802b126a 0x9c36f80f31b72 0xbe426d804d11ba)))) (q (q (q (w 0x2374140801500ca 0x24da00ac065002a 0x1b7401642818786 0x1bd41738dc485f3) (w 0x383c2c28b7f038e 0x13400a82f9018a 0x1943a086dd05c6 0x51c33d41c78502)) (q (w 0xb406281f905e6 0x104c37986ef002a 0x1d0436e81c709c2 0x32461342e380ca) (w 0xbcc1128141028e 0xbe406281f90436 0x1bcc0328741002a 0x32617181c709c2))) (q (q (w 0x71e32b81790945 0x71c37782e71459 0xb45328169080e 0x5a600a8065009a) (w 0x309a0fcce0d12d1 0x3241b8828102d2 0x3241b8801505f2 0xdac0408b228193)) (q (w 0x91436e802d018a 0x540648ac906da 0x17543c540c980ca 0x22a4119809e82d3) (w 0x24dc45f88d5125e 0x32402688f7120e 0x1d84039848c813f 0x7840ce42258f12))))) (q (q (q (q (w 0x3a6c77982a7011e 0x35120f0c80502fe 0x40640ae800d1a02 0x116c4028fe303c2) (w 0xb8e040831483c3 0x384c1ba81e10059 0xb8e11e82e283c3 0x2354449829f0499)) (q (w 0x9340f0814e849b 0x241c49b88bf125e 0x54064809f11ee 0x3fca04fc065009a) (w 0x1d1c0f0c73d1432 0x27e00a8065013e 0x2522126c22b1bc9 0xfec0b4409f813e))) (q (q (w 0xb9e0ec81c482d3 0xb8218ac1c71ea9 0xcfc14c82fb0c26 0x22a449c8f0d117e) (w 0x23dc48e88d5125e 0x13404f80c903fe 0x27c063851283ff 0x31e0ff804d128a)) (q (w 0x7fe062837105d9 0x194170c36d0759 0x1cf2176c0c7013e 0x383a1c8ca191c66) (w 0x1d7c1c843fb80fa 0x39aa1c8c01500ca 0xdd40cb81c71066 0xe4406344238e82)))) (q (q (q (w 0x27c76b8391813e 0x13b602686c2891b 0xbb404f804d0b61 0xdd4171456f891a) (w 0x7ae4a281eb005a 0x1e8c1fe80770a21 0x8e4002876b0fe2 0x1e3c34483d70476)) (q (w 0x200c5c58aa315de 0x214c42688091032 0x234469d88bb09da 0x9d402689191e1e) (w 0x7ac340847f0982 0x27c4a280150ade 0xe4428980c7009a 0xe445d1848d05da))) (q (q (w 0x27b41008708800b 0x24f402688f90b36 0x32421288c0818f 0x130444a89f3109a) (w 0x23e449e859b1262 0x14484891f11ae 0x2f420f5c09f009a 0x30440688033035a)) (q (w 0x22ac11982d705aa 0xb436e8fd681a3 0x1f5454e80d106ea 0x27d4429884d1006) (w 0x94406488c105f6 0x166c1d6833d03d6 0x235c49e893111f2 0x27c002891f1212)))))) (q (q (q (q (q (w 0x19400a804d128a 0x1fdc16f89a88193 0x200c52088271546 0x3744364885310aa) (w 0x24f4260859b03da 0x5a42ae89310c92 0x242406388091252 0x1447c809f123e)) (q (w 0x31e02689450192 0x5c06382e11155 0x19402680050192 0x1cc2f04005813e) (w 0x1e043be8769044a 0x31e04f8938802f 0x7fc1b581851621 0x3261b18245018a))) (q (q (w 0x190c068c2950499 0x228c48d888d035b 0x190c1298d9683d7 0x1dd464a86f91126) (w 0x166c38488531006 0x7ae73081eb125e 0x22a40f6c2951125 0x7ae0f589068403)) (q (w 0xc4c11f81ff0059 0x5457486dd03d6 0x14026809f128a 0x7ae063851300ca) (w 0x24bc73086431b2d 0x247445f823303ff 0x27c0f588a9120e 0xb20f5c0c70a26)))) (q (q (q (w 0x8b40ff40c98192 0x224c171802c83ff 0x241c48e88bf03fe 0x29ac7eb86dd0192) (w 0x144c06381eb06c6 0x1404f801500ca 0xb92002c9371292 0xb4227887f1fb2)) (q (w 0x1b4c32983710e72 0x1400a89491c6e 0x38dc4a3409f80ca 0x1612063c00500ca) (w 0x9c2064ce5b1fca 0x3f947fc87211f3e 0x8a461a8ea309c6 0x33ac5d682771102))) (q (q (w 0x20f43e6867902d6 0x23543298299193e 0xcf445480651fce 0x310406484491bd2) (w 0x3f9c00a809f06ee 0x142898065018e 0x1b4c4a440c79292 0x38da063c005018e)) (q (w 0x544a480c99c66 0x241c00280c700ca 0x1aac61b8678818f 0x27c22786531fb2) (w 0x252400280c70db2 0x1b4c2bd802c818f 0x1400a80651c6e 0xb620f5c949018e))))) (q (q (q (q (w 0x2dc20ffc0bb0272 0x1b640148653137e 0x27c06381eb089e 0x24dc4a48065000a) (w 0x27e04189d8800b 0x31e45182d304f1 0x270c5918dbb1c49 0x270a0f5c0891c2a)) (q (w 0x136c08c81150316 0xf0c204809e8477 0x25240028015005a 0x1fc7078676813f) (w 0x93620889c30dba 0x164a48005013e 0x27e6e58e771665 0x43601484db0219))) (q (q (w 0x3332002c005126d 0x39c72d42539c2a 0x104a073c7190e3a 0x62c50c84e1179e) (w 0x1b4c4d6823b022a 0x1d0c39e88dd12f2 0xb2138c00500ca 0x1943a18a19002a)) (q (w 0x125a169c00511ba 0x3cc16cc015149a 0x23744bc86d31432 0xb4c1ba8429009a) (w 0x19400287430e7a 0x34138901a85bf 0x237416f84e309c2 0x3ae425c8daf000a)))) (q (q (q (w 0xb7c27080e70b6e 0x1b4c3a18a190e7a 0x1446e806512f2 0x1d02073c2d304e2) (w 0x237400a806505f2 0x19cc63f4271800a 0xadc00288dd0512 0x126c7468d931b92)) (q (w 0x9c43a583770826 0x540328d7b02e2 0x1407980e711ba 0x89c31342d3809a) (w 0x3cc21188dc844f 0xcd411342df809a 0x2fc00f82df028a 0x395c016800d0886))) (q (q (w 0x134079857f0afa 0xa0c33e40bf8d76 0x15cc2e580f100a2 0x3a34253800d0886) (w 0xb4c54d80bf005a 0x9c43a583770e66 0x35ec0b88d8101e6 0x237400a80e700ca)) (q (w 0x32028c04d000a 0x1384271802d0f96 0xddc46e80510dde 0x3cc00a82710e96) (w 0x2662028c04d000a 0xb43778d7b1b02 0x194399805114ca 0x1402688dd002a))))))) (q (q (q (q (q (q (w 0xb2028c27101ce 0x237400a80651432 0x43401640bf800a 0x5405f874b00a2) (w 0x13400280f311ba 0xa445988dc80a3 0x1bbc2708862817f 0xa446e8065017e)) (q (w 0x15c20a2c00500a2 0x1c413f41719cc2 0x19ec076816b023e 0xf3c119833f0b96) (w 0x21a43e78b7f088a 0x62c2c2857f086e 0x22fc46a81710166 0xa407988dd00ca))) (q (q (w 0x22a439980510852 0x1407381450d8a 0x5c446a411f809a 0x44c806828a82e3) (w 0x237403286750316 0xf32138c00500a2 0xd3c00f822712aa 0x383c19a800d07a2)) (q (w 0x30c05e89f71646 0x29b2061c6bb0226 0x2dfc32a867b02fe 0x237400a82710186) (w 0x144214802901e6 0x39c0328d7b000a 0x514399811f009a 0x47e7df8a6c8187)))) (q (q (q (w 0x30c0a2c4e109c6 0x14028802911ba 0x24e480584e88187 0x10a40799005044f) (w 0x13407380c300a2 0xdd416c40c3800a 0x1cf421480290e72 0x3cc02880650186)) (q (w 0xa40a2804d000a 0x2f3c00288dd00a2 0x9fa061c0050186 0x21a433d87cf02d6) (w 0xf2c4e1843700e2 0x2cc5bf818b0b0a 0x23540b8833f0466 0x10a401480f3117e))) (q (q (w 0x2fc07386c51152 0x19402880c309b6 0x7ac026800511ba 0x30c26d823b017e) (w 0x1446e806500a2 0x116c3a5884a80a3 0x218c02680f311ba 0x3cc71b8de90ca6)) (q (w 0x19446e80510da6 0xfa205fc04d000a 0xdd42278b711f82 0x30e3298e370192) (w 0x36442f28c370d49 0x5e40798226828b 0x2fc33c81451f5a 0x30c1bb8de90ca6))))) (q (q (q (q (w 0x1b4c39c874b01ce 0x19446e80511c6e 0x13400280f3002a 0x15fc0a28678817f) (w 0x30c62080bf09b6 0x38dc07380f3002a 0x1b4c39c874b0ca6 0x19402688dd00a2)) (q (w 0x180c57f4005800a 0x1460948fae802b 0x213c4298b55114d 0x22fa032cfcf1cd2) (w 0x398449c80650466 0x241c032c4c11152 0x149c48340bf8392 0x2fe05f80e791ee))) (q (q (w 0x8cc6928643188d 0x230449e88d70982 0x23e449889091156 0x188c19e8e61017e) (w 0x17b415886df1b72 0x13400287450e9a 0x5c0118344817f 0x149c6f2864b0c9a)) (q (w 0x2fc4a440178982 0x142f682368047 0x23541c288a8817f 0x1f5c00285ed117e) (w 0x51645f8ee913da 0x29840388521141d 0x5143e7883f1512 0x235445482330532)))) (q (q (q (w 0x51626d8005117e 0x1d143a680bf1272 0xf52011c023000a 0x1401185ed06e6) (w 0x62c31685168047 0x136c00285ed0afe 0x8e0118936817f 0x251c0b8c6df0e71)) (q (w 0x8e00285ed0046 0x24da0e4ce9916b5 0x84439e40238046 0x7ae00285ed1926) (w 0x89e4088a5104ed 0x8de00287451271 0x45472d899d1ef1 0x142f6873d0b5a))) (q (q (w 0x9fe22d802c84e3 0x2a5a158c2710046 0x324c24f8dfd05b6 0x142f6873d0b5a) (w 0x33841388023005a 0x24e400285ed0562 0x36947894237846e 0x8fc4494271800a)) (q (w 0x161c74f89f30436 0x20fc4f6882504e2 0x235210dc00514c2 0x22a2138c0050e9a) (w 0x1d0436282710436 0x24bc00283710bda 0x86e11b8023005a 0x3564730828f109d)))))) (q (q (q (q (q (w 0xbcc1b582f5028e 0x31410d8245143e 0x8dc016870706e2 0x86e02680e70046) (w 0x9c63bb8a5704f9 0x1da402c83d709e5 0xc2c2d187810f32 0x3984734870912da)) (q (w 0x9c418680730e0e 0x27b43e688a911aa 0x1be441f883d1396 0x1d0419e8ac90e9a) (w 0x130436e80050bda 0x195c09a82370a26 0x86c0148e7f1eaa 0x39fc18a42718046))) (q (q (w 0x9c44a780230052 0x86c36e8ac90e9a 0x1c22138c0050bda 0x1be441f89ed1cc2) (w 0xa6445442b18e0e 0x161c15882d391aa 0x1b74564874d04e2 0x8dc10d80050bda)) (q (w 0x134761421b920e 0x86e4a3821b120e 0x22fc17d870704f5 0x9c602688f70a4e) (w 0x5fc7198de30785 0x22a443c89491c26 0xa7c14c82a31126 0x8dc10d802304e2)))) (q (q (q (w 0x241c002874d11aa 0xb412689488437 0x86c01180bf018a 0xb40898cbc849b) (w 0x2fc002874d021a 0xb465f809e821b 0x1d342f6810d0ada 0x8c12680bf000a)) (q (w 0x23a413f409f8436 0x4361b6873c817f 0x8c04f80bf1291 0x1963838064817f) (w 0x1cf4719852706fa 0x2fc28980050bda 0x241c0118237013e 0xb476888c88437))) (q (q (w 0x1962938064849b 0x194138ced10059 0x8c1268237017e 0x232a032c04d000a) (w 0xb205fc02d1da2 0x19405f4015802a 0x27c10d8015000a 0x8ec01640658046)) (q (w 0x142f6806516b6 0x2522011c09f0046 0x24dc04f802308b6 0x241c41f8c9e8047) (w 0x8cc14c814518de 0x24e447b88a911aa 0x1b4c329833d117e 0x13444185ed1c6e))))) (q (q (q (q (w 0x8c002874d0e8a 0x31b42d1801680cb 0x1f5c3e68a3f13ea 0x20fc41e830d13da) (w 0x5144838c9f002f 0x235477482330532 0x24e447b89271152 0x8c4418065117e)) (q (w 0x13400287450e9a 0x38dc1b980c880cb 0x8c2f680651292 0x3e147d24065800a) (w 0x26ac6808e310b0a 0x113c36c80050bda 0x142f680c2813f 0xddc4a4809f0056))) (q (q (w 0xa4015809f01fa 0x143a6874500ca 0x3fac72d40658046 0xb400285ad1926) (w 0x142f681eb0e7a 0x105205fc883013f 0x283c4e185850a7e 0x7240168119022a)) (q (w 0x142f684db16b6 0x2b8404f8ed68187 0x142f6802300ca 0xa6400b895e813f) (w 0x22a477485270466 0x23544838927117e 0x2fc061804d11ee 0x5e00285ed15c2)))) (q (q (q (w 0x27a05fcd750029 0x8c03280bf002e 0x17b43128270802f 0x8c0328017000a) (w 0x142f680651ae2 0x62200bc9370046 0x2c32a867b18b2 0x310422d8b7f0316)) (q (w 0x3d4c646874902e2 0x5c07985ed11ba 0x47a011c005009a 0x138427186fd0aaa) (w 0x237422d8af30046 0x8e00280170e92 0x116c0b884290059 0x142f6874911ba))) (q (q (w 0x54011404d802e 0x1d2446e845b02e2 0x13400b80050bda 0x224c17a89d0800b) (w 0x16cc7d480a10e3a 0x24e446a88a90532 0x1354002875d126e 0x79c732800c802b)) (q (w 0xf946fa89430e42 0x13f46218cfd07c2 0x1a2429088e5180e 0x291c43087750df2) (w 0x24e446a88a90532 0x17ac2f7893b126e 0x173400280150b52 0x16cc0a4401589aa)))))))) (q (q (q (q (q (w 0x5c314875c802f 0x5449c80051caa 0x24742f48906802b 0x21843ba8c1b193e) (w 0x23544548a470532 0x5449d893711ee 0x232200ac5cd000a 0x252200bc8cb0a4e)) (q (w 0xf847634015802a 0x3abc3488a770abe 0x8e2ff84090a72 0x3dbc7f483e11a09) (w 0xcf42d987370d7e 0x145cb872b1c8e 0x3434449404d8b66 0x14ac4e64065852a))) (q (q (w 0x24742e68907009a 0x239403280051276 0x13542d988a90d12 0x16cc34488e50046) (w 0x352a011c01509aa 0x261c49681f908f2 0x29140b0815d1a3e 0xae45b187930c1a)) (q (w 0xc640688893047e 0x3944483816d117e 0x24ec47b85cd171a 0x27e4978643000a) (w 0x1dd437c828f16c9 0x32e4362872710c2 0x1024016821f02fa 0x239404f85ff0bf6)))) (q (q (q (w 0x14c4345868910f2 0x24ec454891d11ee 0x542e680050046 0x1d4c2d6832c8047) (w 0x241c0d68892813f 0x27c49788a911ee 0x17a42d687531452 0x8c4a44015802a)) (q (w 0x5649b8939002a 0x37d475481bb1429 0x38c02080290056 0x2bac23583e11cea) (w 0x142a58f5b0abe 0x143ae83c30b66 0x147404784328047 0x20f44e2804c8143))) (q (q (w 0x1a2447280650df2 0x8c04f88a91c9a 0x16cc53e84d50afa 0x136002893b163a) (w 0x25243448ac711c9 0x23c28e404d809a 0x2bac24d80a080cb 0x32642af88e5120e)) (q (w 0x13429085350a56 0x8c04f8d7d123a 0x2c742d98a7d0afa 0x5649c84d5002a) (w 0x1de412e818f18c9 0x36442c87c90fa2 0x8e184834713e6 0x1432026c6f11d1d))))) (q (q (w 0x9426585d507ee 0x5cc3db87b90eca 0x23e2e08c34804b 0x27e38c84750c79) (w 0x1ec050c1291689 0x30e004808a817f 0x11c41928e1f003d 0x2da42198431025a)) (q (w 0xe9a064c2c5001e 0x9c10f81a51312 0x162448a40fd8056 0x156c4a4411f96a2) (w 0x5265a8870c828b 0x1ec0068e0f19e9 0xb8cde3005a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2089179),(9,1008898684031033397),(10,74962034878738933499265145),(11,7896161332229927804992),(17,2576175532481275669007898214023209),(18,465523227572401710992236101796336790388754),(28,3501389876062725722850045386373051083030454290),(31,106663500767381),(38,8781690619463602692265),(40,9445602264932790116511),(50,8191327264457341706377),(54,1148518522038804630),(58,103366736641765695558180895),(68,9408915964910835785879),(71,1139534415615467701),(72,855784546461073557),(75,83419460514522278003908626),(77,9445602264933595480213),(79,77380587521268441148924064),(80,60755643707602818756165780),(81,1148554260193722558),(82,1144051209248342203),(88,75263528436841002149675144),(95,60755643707602818756149395),(97,963877534856102039),(99,6288101632304920031792335543484438),(100,65289410742126447913410708),(103,2576175524320915724159657292742676),(104,4464553466435654311989),(108,126941897095516477280682037),(112,119857573224594),(115,117661972242521),(116,67707815851241258546897054),(121,136903896236219),(125,210015244001311),(126,58337607600936122517291144),(129,92367500042293),(131,115463853326510728799469599),(134,1153061707239088311),(139,122608030015637),(143,76170591758967933395247189),(145,299610809168213917073624465439),(146,96717644530288698296041501),(155,8265096219756802392200),(157,11363464596172608692259),(158,1342130966160039973),(161,8744752085973725454484),(162,15436816585),(164,14020534422196785750076),(167,1376377),(168,69520023849408354581758088),(170,4612100385330925314068),(172,11363487114170745634861),(178,11437819095290332250150),(180,103366958043227526810738767),(182,4685914399168258334775),(183,6287802019077125185725624383627314),(184,77077544301513857454850199),(186,58337459986447837324140680),(192,959377234837668009),(193,62642404902175426395966832864261570606),(198,569508035374384771429181964424),(203,9408879922918737764521),(204,1035933479492067385),(205,127008761438415),(212,1039940968294064292019197927477),(215,6369414459848786694579663816376346),(216,990912328840618185),(222,71939757254711858424995998),(225,71335294344902343740719266),(227,127007485927587),(228,9445881507354227957935),(229,12618117933655130808342),(230,1342132618984276011),(231,792374714829109685930913316909),(232,127007687401635),(237,5152304035938248087357152946274450),(240,9445881510652762661038),(246,98964167139383),(248,11806208974138999431207),(250,7379526384184972198036),(251,12765570287955625025562),(255,427441509965115563361383630296997228150802),(256,100067638714425),(263,9371999958766018216134),(265,7859218291844841652372),(266,1884201),(267,139104932864215),(268,1825538196356770724629394328084498),(270,8671010170415783207082),(273,97318457376933),(274,64640648097029727267599450736297263134),(275,8458532399486712534718189014540338),(279,1387139475112747028),(295,846777897163325587),(297,77077839584549566758142111),(307,1139547609687924923),(311,129208119845033),(320,2031816),(329,1720444884026613839),(338,7121289989799294681252),(341,841866934456118285616611524628),(350,1040455772361220254),(352,1121499673456353443),(355,9445746397716005167297),(360,1720444883556851791),(361,105565331071033),(366,103915862737067),(371,1053937981793280162),(382,8265114234705067671688),(383,11363613216609780801565),(386,1711436583985127484),(391,208915598319661),(395,9408686257138100986029),(397,112162871140533),(398,15532451278127773425686),(402,112163139592373),(403,38388007003771790749769793),(405,1139534415615500477),(411,14228742341),(412,77379554490087314837536928),(413,6936818042712920203418),(416,905329639786094756),(427,7969898769481842557078),(431,113262651236535),(436,113262516986039),(437,70729171052474814881349786),(447,8523224525002509721750),(449,1751970081485447198),(454,343043510318972333592131931075298544107540),(457,69823804839829100253487270),(461,855784546259771542),(474,12617996333166656790595),(477,12027736557651680100423),(478,445897599628140562),(479,128451984265228652957433923),(481,1638521),(499,11584929111147557642266),(501,127008828309650),(502,12618536833292132089926),(505,103367843446410118131474505),(506,14094370921041806483550),(509,127008828219543),(518,1058472921193111721),(526,58492968928523164540769363946256400453),(530,1860045475479511093),(540,264946674347497482404600463388),(549,67103463608385938268831900),(559,32342234058941789287006258),(560,12544182334724164427853),(564,68312057364085944201273480),(574,9445872513348911431893),(577,7140240105511744186182476296159264),(578,1148521271623344298),(579,8117535783462827917495),(581,8376949635118416150647697652203550),(584,12618072894360322195535),(593,127008761307302),(597,106389051217826065685258313),(600,8117553799512148492474),(605,16711852213),(610,8670929088578986623156),(626,981902380739748003),(635,767590531287221683568400334886),(636,1148557008972718273),(639,15386336511610721812514),(669,1720444882952659003),(673,1153061707440644279),(679,7121298999746992873631),(687,1139531116745236628),(689,16980582625),(711,104575662488404121520398365),(719,208915598680141),(720,1711436584387518493),(723,29017651170518961221894172),(735,123709890928812),(749,990910129817403540),(771,1148544913539522743),(776,299610809463487925791524094008),(778,1153061707843117231),(782,1252047977422446613),(783,314469112544627461185776255008),(784,1878054926387961875),(789,127007687368867),(797,139650862145591),(814,8634112169872106864802),(817,126035128795223068785655858),(819,242662847204281874212022796308),(824,4612231004565740724277),(838,109963646402618),(840,990910129817329860),(841,636366470083020413465418514568),(858,208915598417965),(859,1040455772562514078),(861,16913375466),(862,1071985916682657955),(864,1067481769648562348),(867,9371999949412451016790),(871,1144037462735388731),(872,4095654622004349616158),(882,76775497467204114939756746),(903,76170591740953535623692308),(907,6936818042713255731354),(919,38387453497865138430525490),(944,213859441066002),(945,207266331328604),(946,216058464321554),(947,309514329740872988887852949536),(949,220456510832658),(950,222655534088210),(951,220457182003228),(952,224855362748446),(953,1878069770264780853),(954,3449209),(956,3547457),(957,13909268418326325510214),(958,213310356422684),(959,216059135492124),(960,217708402933788),(962,222656205258780),(963,233103042428978),(964,213860246470686),(965,12617996333166656921670),(966,217708537167902),(967,227055728476210),(968,231453774987314),(969,869297544769216676),(971,2285845),(974,3186967),(975,1040445327000658083),(976,51509836397080758508655971241354838034),(978,3350807),(979,14351828114618972332050),(980,57491017589530227767376192838092308498),(981,905329639584768164),(984,69823804956933137469309123),(985,2877980331165824040988),(986,3350817),(989,3186987),(990,10183012602437211217941),(991,16711852216),(993,1144045712696787135),(995,3416373),(996,3449141),(998,3383607),(1000,3449143),(1003,3416379),(1006,12886352043),(1007,9187519002281500098761),(1010,16711852225),(1011,3383643),(1012,16980582593),(1013,3252549),(1014,3187015),(1015,3252551),(1017,3187019),(1018,3219787),(1024,29319919505400516070252573),(1025,3449173),(1026,1040432131384615062),(1027,130857656180934),(1029,3449175),(1031,3416411),(1032,229254751731762),(1033,8523409194030192017609),(1034,52178243255081260601996605983754985491),(1037,15495828025202067570717),(1038,3514721),(1039,1148557008100139191),(1040,3416421),(1042,3416427),(1044,1071985919098699949),(1045,127007687467186),(1047,1387144423317872681),(1048,113811936993429),(1051,1148544913002586302),(1052,9298230999068712730826),(1056,8523251546600273944726),(1057,968378385838825619),(1063,4612231013361833705528),(1064,945859288190328995),(1069,3137877),(1070,130857387475139),(1079,14093884488297558581335),(1080,116559507824724),(1082,123156577591392),(1083,15436415097),(1093,8043744285420178628660),(1111,130857387516099),(1118,8633941019887496151101),(1134,2040038),(1139,12986944728738331992133),(1141,76472675576851569235566740),(1163,1144037465285902431),(1185,112161730027669),(1186,1117015867253227609),(1187,1884281),(1188,2031846),(1189,1116998272918429749),(1192,1008923978503880793),(1194,1040440377856123049),(1195,8523413693780588945577),(1196,972895731106496695),(1197,1040455772025462947),(1198,7969817691493806293128),(1200,102762052371028396944760900),(1201,11363739320698083385380),(1202,215509513912350),(1203,31133049908326391303356434),(1205,1878059874593202226),(1206,1711436585125814325),(1207,1720477324451766382),(1210,139104127639708),(1213,3136257270044453732370),(1214,2804202360970796040210),(1215,1062978719374139562),(1216,2878034374362090684444),(1217,981901272838471763),(1218,9445872506752915439803),(1219,139103053766828),(1220,113262516822174),(1221,129208120131762),(1222,1764780104064937907077560326832147),(1223,1153061708111552687),(1224,37222907389215630806516957811234193544),(1229,16711753921),(1232,28413151358217949832331284),(1235,131404995747998),(1236,1630371791967707210),(1237,1071985917487964323),(1238,1148549312122773662),(1239,1153060607929000124),(1240,11363757331797856657444),(1241,1153060608667033781),(1242,1148557009039663285),(1243,1040449725718405270),(1244,1040455773166575782),(1245,38387453335714659312222246),(1248,1711436584387829820),(1250,3383679),(1251,3137913),(1252,136903694655657),(1253,3416405),(1254,210564597612600),(1255,139101912703165),(1257,36573400640615597048528916),(1259,139104932602040),(1261,1148541614467752086),(1262,1148524020133961878),(1263,943375599862764736888772681781),(1264,1720444883154198590),(1265,115461049885357061880930398),(1266,140754200223945),(1267,38094199978327063972382305031269435786983974862866),(1269,16711950529),(1270,3416445),(1271,3121529),(1273,1711436584052072501),(1274,1711436584052072507),(1276,869297544769233046),(1278,229253677752355),(1279,15237582610421116452943),(1281,136903493492920),(1282,855787295844245658),(1283,210015244378174),(1284,117111679975573),(1285,8117540287063797637321),(1286,8523395679932774949014),(1288,139103993340097),(1289,160950945671164982053787009060),(1291,1071983720075550921),(1293,140203236450487),(1294,1720444883154165822),(1296,1071983720075288745),(1297,983027153281856454814268317747),(1298,136903694672041),(1299,231452701007907),(1303,71939794188723605458084010),(1304,11585118262331840045082),(1305,1720480069539602519),(1306,27505423845216315590795287),(1307,1139540462392680636),(1308,16711868600),(1309,16711868597),(1310,16711876789),(1311,3383639),(1313,314466089897996495040929120318),(1315,1720444882952658999),(1316,14093884482798926438455),(1317,3137917),(1321,13909259411126936551492),(1324,8523224525002509672598),(1325,1058472920119468213),(1326,8191327264457946112150),(1327,7932928714643804070051),(1330,8781690634857973399710),(1331,9334921797192333541524),(1332,8302007716803024961672),(1333,1153061707239137463),(1334,1638568),(1335,1153060607526183069),(1337,1148544911525994665),(1340,8523224525002375504008),(1341,8523265057399021838472),(1343,32342123319906909152313362),(1345,9187446935889221402782),(1346,11437274093764252966934),(1347,208915598762044),(1351,77378373745326066475860128),(1352,1121499673590669476),(1353,1720444884026662999),(1356,127006882062499),(1357,1071983718196240547),(1359,106389051217826615440973855),(1360,12986944727088997507152),(1361,12544200349672563974212),(1362,12544222869869992517705),(1363,68312352435422232300568732),(1364,3088727),(1366,29622150964808873643917362),(1367,7969961814379067605128),(1368,1071986469458731210),(1369,14130620340011451170884),(1370,29622150964808873845243954),(1371,11363487116369903132708),(1375,37782326334113491792052265),(1377,1711436584052023349),(1378,16711950519),(1379,1040453574143418569),(1381,11363487115820214427668),(1382,1720444884026400827),(1383,999917878962200774),(1384,124258908283027),(1385,828762948696850495),(1389,999917878962176183),(1391,124258908332215),(1392,1153061708111864030),(1394,106389051217824416216391709),(1395,2877935295169348952082),(1397,128656686538949),(1399,15705358435),(1400,8191322758108935610527),(1402,1153061706769293471),(1403,1139534415213011092),(1404,102266796671027),(1405,7084401006900703273116),(1406,17181909161),(1408,140204444229816),(1410,11437274092115052650534),(1412,139654017630367),(1413,12544222869869724082244),(1415,923343489412317364),(1417,871613154393549479224541831200),(1418,139103322218668),(1419,139103053717676),(1420,1720444882482872351),(1421,1720444882482815007),(1423,14130485216627722174490),(1424,15906717853),(1425,1040435979809480854),(1426,14094177265709348806750),(1427,14094177263506634424379),(1428,8375794703545371508872),(1429,8523251547150365376681),(1430,71032730776550515221758147),(1431,869295345141883030),(1434,1058450378654703779),(1436,68010268698602297154412704),(1437,16711753912),(1438,972891882211803305),(1439,1711436585126076507),(1442,7416419872882147115156),(1443,12080996517),(1444,140754200109240),(1446,8670825501939333480623),(1447,1071985919434350793),(1449,12618144953603694714950),(1451,11437481256048577101871),(1452,1711436584051974173),(1456,963886874597425235),(1457,1004406083547447455),(1459,38387859380279605239406648),(1460,7969898764534040232084),(1461,1896081969482571831),(1463,1071985919434211494),(1465,8781690634858913194150),(1469,8523251548799699968169),(1470,65289853509026811628535944),(1471,70730351788228314702299290),(1474,140754200109225),(1477,106389051208817217095868447),(1478,1144037465621446831),(1479,1720444882952609847),(1480,15704498285),(1481,1035950524204638402),(1483,1720477324451766366),(1484,16711868599),(1485,1144019870682701883),(1486,8670987650768714547362),(1490,8375794705192021311634),(1491,1004421478052601992),(1492,9408879927317589729454),(1493,140202699579566),(1494,11437260581316170539046),(1496,864790095776915513),(1497,12617996334815991488534),(1498,11363685296194319745077),(1499,8707921672961711882405),(1500,229255087276082),(1501,12544200349672429731917),(1502,12544222867670566584397),(1503,58487999441028388546279534619038826524),(1504,1724932538856038453),(1505,767580859659038056000489144342),(1506,855786745484386458),(1507,1153060608600146113),(1508,17181909175),(1509,8191327264458147291295),(1510,1878054926186668085),(1511,17181909193),(1514,1153060608600088769),(1515,140754200207544),(1517,140754200207553),(1518,27505866598602031528951835),(1519,8744603470484557111450),(1520,51176981723553700291208133365740044306),(1521,1747442836787339282),(1522,1878059873988993079),(1523,38387453497865138430500917),(1524,8265114235804579315848),(1525,69521204585165703364550792),(1526,1144037464950333535),(1527,1008922878186037335),(1528,11363460092572981370921),(1529,968378385838825650),(1530,1693419986250801193),(1531,628943363761993171978040287433),(1532,990910129817403588),(1533,1878059874593038386),(1534,122060220833975),(1535,218259165700130),(1536,4685968426419324624922),(1537,128657827389637),(1538,1153060608599883932),(1539,1013430327178862740),(1540,17181909160),(1541,96717644530287048760139807),(1542,12617996333166656921622),(1545,15906611389),(1547,12544222869869724082196),(1548,9445872493556225515707),(1549,1693419986855043128),(1550,115465402853035462873514063),(1551,1040453574143393993),(1553,136355146301539),(1554,2031657),(1555,2031784),(1556,170980635459634),(1558,1040449725517078678),(1559,1040449725517078711),(1560,9371810782839703584831),(1561,1144031967324389459),(1563,102266125508775),(1564,633902376736029476273035395222),(1565,8634085102639039438944),(1566,12618144956902162472982),(1567,8523395679382683590806),(1569,8634067138824910708890),(1570,571996609579925888952350089382),(1571,209463542431794),(1572,846777897163571347),(1574,1071983720075354287),(1575,155585995964444),(1576,67707815756651370304929928),(1578,16711950520),(1579,12617996333166656446483),(1581,4259921471596003675862841356262681509642879004),(1582,12617996333166656397331),(1583,26106159122),(1584,1004406083547381919),(1585,314474552268048828302413512757),(1587,8154433759264740901000),(1588,1062978720179380399),(1589,115463853326510728799469615),(1593,1148547113099509926),(1595,12986944728738331992096),(1597,990912328639266975),(1599,124259512279187),(1600,129206710657187),(1601,129206710624419),(1603,1053954476615459010),(1604,1139534415548391612),(1605,11364045560524539576340),(1610,12544330956260780974100),(1611,207264519176242),(1612,1139531116745236676),(1615,1693419986183954488),(1618,11363640236558076231700),(1621,846779546229661850),(1623,115761731597579147449196669),(1624,140204444491992),(1626,9372022455321329320094),(1627,14020088499304699224117),(1628,1071983718196175017),(1629,1139513522209980564),(1631,123709756727479),(1632,105565935509676),(1633,1062978719441445059),(1634,12618009845614873600022),(1635,1720444882751512638),(1636,7707630123939681408462028938928172),(1639,855784546461073431),(1640,12618036870511374032969),(1641,1153061708111863998),(1642,7121298996997744017558),(1643,1153060608667197621),(1644,1040437629345521833),(1645,1148557009039925468),(1646,999917329072120009),(1647,1801469539775602706),(1650,990909030104408265),(1651,1720444884026613847),(1653,11437274093764252966950),(1656,1148557008704118959),(1660,1153060608600146101),(1661,959370087273791669),(1664,14698569890),(1665,1878060973500547109),(1666,13020651699),(1667,520008287764393781459795698734764506284098),(1668,1139515171880214698),(1669,8523188488507969790088),(1670,990909030104375477),(1671,7140240105511707274674432809435168),(1672,65289890294415920855236744),(1674,4685914397519326462002),(1676,124808261599429),(1678,8375691108658105884822),(1680,1148557008301629628),(1682,1711436585125814331),(1683,1711436583582212125),(1684,1711436583582310429),(1685,103366625961301253300936735),(1686,945889557857503962288917987359),(1687,11363464596172743024660),(1689,16711876777),(1690,14093884482799194873911),(1691,1711436585058967643),(1694,136902688039093),(1695,139650460450984),(1696,1148557007965921461),(1697,959377233696596128),(1699,855785096552456355),(1701,1139540462862295221),(1702,11476992165),(1703,12618117935304666701846),(1705,11437553318590417379366),(1706,1711436585125765173),(1707,959366238378991780),(1708,1148520721666203814),(1709,124259244089522),(1710,12544348973408069525572),(1712,1153060607593291963),(1713,972891332455989384),(1714,131405465313438),(1715,905324691983769764),(1716,69823804871354847736512678),(1717,7969948313477736579208),(1718,1076488969238724799),(1720,1153061708111790287),(1721,1153061708111732943),(1722,1153061708111470767),(1724,4543794602070552273357612181078166),(1726,15034097867),(1727,9298167940976408666268),(1733,11363757335096324431913),(1734,1153061707239186583),(1735,102265051635863),(1737,67103463608383188885553298),(1740,16711876660),(1744,1121499673456427172),(1745,4686036004055584088123),(1747,1860056472474886203),(1749,8523224523902394065032),(1751,1121510669915046084),(1753,106663500832919),(1755,127008761307339),(1756,1148544913472209071),(1758,119860459299015),(1759,1153060608600137909),(1760,76472601789873624123146395),(1761,954871434978828435),(1763,9408839380075791401135),(1764,8191340772507713486999),(1767,9335124487216131555484),(1769,1067454278904684692),(1772,968378385771675817),(1773,103915929772194),(1774,7859263336088862007444),(1775,118211795779732),(1778,4464553466435654320178),(1779,9150593986731289845845),(1781,115457101723629448165965854),(1782,1139532216055341243),(1783,1071983719001669795),(1784,14295916630),(1785,626468994619286449688080244892),(1786,139101912670395),(1787,539799590273130441112164728978),(1788,1153061707843092655),(1789,1148557009039925461),(1791,1139547610694721729),(1792,1148557008301646014),(1793,71939757254709658328064167),(1795,140203773452446),(1797,1013427028240990356),(1799,15504007314),(1800,9445881514499979534494),(1801,1040435979809628329),(1804,8523418197381021769911),(1806,8523265057399156056214),(1807,6936804533563641110676),(1809,1148547113099649225),(1810,1040449724778561682),(1811,1148548760756347070),(1812,972878685320314901),(1814,1148557009174143183),(1815,8523301092793580413097),(1817,1148531167496429742),(1818,140201558532279),(1819,1148547113099706558),(1820,8301940157860812161172),(1821,12618117935304666701894),(1822,102766738411480520912969796),(1823,9445746394416463519904),(1826,846776247694729380),(1827,76776124715052714621108411),(1828,9372063005311704694879),(1830,139653010866271),(1832,14363033683),(1833,65289816507438525834215560),(1835,102265185853589),(1836,1144037463138140328),(1838,1062978719843868847),(1839,139104932602037),(1840,16913350765),(1841,140201558532283),(1842,8523323606392395554974),(1844,208922913775676),(1847,846776247694729364),(1849,9371765743541136859193),(1850,8634062631925674623125),(1851,932350688801276086),(1852,11584848046354197815322),(1853,777501304935034428973220593690),(1856,67103500542408131735937186),(1857,8117553787416043864223),(1862,13020618931),(1865,7527140876319328641172),(1866,63475763668198435427893396),(1867,963886880704323638),(1872,106664776065186),(1874,113262516879511),(1878,1004423127856693406),(1880,8707921672961711890605),(1881,128658296529007),(1887,67103500542403733286764700),(1888,106664910143639),(1892,11585118260682169860122),(1893,7084387493899240202298),(1895,1116998272919437369),(1896,140202833617055),(1902,68310876628332994337489059),(1903,93094003535883734136274964),(1904,55617081735402543207702664),(1905,1062978719843958959),(1907,71939609590682877617750162),(1908,105565330595899),(1910,70729097265500169176367258),(1911,242664660703714292890971103287),(1912,14093884486098266865735),(1914,8265105217605241397306),(1915,990910679573217437),(1916,130307833028780),(1917,114857324944414977893548158),(1919,8486367067297953923135),(1921,106663500800151),(1922,102266662355071),(1923,1013430876733325493),(1924,76775977033006586390978729),(1933,138553499222109),(1935,139650863120447),(1936,12214247475),(1937,1720480622986649694),(1938,1040455773703495846),(1939,1076489519061647518),(1940,8633941017688607113279),(1941,1720503715952058462),(1943,115461049714214774791553118),(1944,1008922878186299481),(1945,14094456492184780660830),(1948,115461049714214774791528542),(1950,124258908332213),(1952,1144045712696926382),(1956,7527140881267734954138),(1957,121510263587013),(1965,1013430326977437892),(1966,4686036004055584063548),(1967,102762089264516544363667485),(1974,5152356036068989946091276221153440),(1976,1720503715952058430),(1977,11585118262331840045098),(1978,7822239241349198676025),(1982,968384434159239314),(1983,8707921675710759395486),(1984,58487999441027179251516035714464874526),(1985,1139540462862434485),(1987,9445746381770938777769),(1988,71335294173751263377039523),(1989,115459500160689885913268276),(1990,96718529974004236287385648),(1991,11585253371970129977397),(1992,102762273731957281459183645),(1998,846779545692692634),(2000,76473229051235223052107945),(2002,986394983572717723),(2003,8707921672963188465868),(2005,118210520432791),(2009,1121506819946389670),(2019,58337681405931763935813792),(2020,77077655112609079869554862),(2022,7121289988698977624212),(2024,1711473424000327772),(2025,972882535221813384),(2029,9445746397716005068959),(2030,131407344877727),(2032,105565196361787),(2039,16711868585),(2040,1076488967493869762),(2042,140201558548671),(2047,1724932538856071221),(2049,1040455772562571422),(2050,16711753897),(2051,130307161989326),(2052,9372067508910460190900),(2053,16711753909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2458785 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9c1b3824f0115 0x151c07e8171032a 0xb140078dab012a 0x5c60a28a730126) (w 0x244448e8cc5120d 0x524429880b0313 0x1403881499272 0x14840b882f50652)) (q (w 0x5c62a385510aae 0x9cc17a83290291 0x1c4162800502e2 0x154404985570a42) (w 0x160c0a441718a8e 0xcdc29082f500e2 0x12c0238a6704da 0xf7c23b800d0486))) (q (q (w 0x36ac2a385510aae 0x24c0a282c5001e 0x62e257842e8097 0x65433d418f880e) (w 0x3470783a70806 0x3f4016807b0232 0x3c6d5809504e6 0x3f60498145058a)) (q (w 0x100c23484e10291 0x1c403d800d1c1e 0x5f410f81a48293 0x3c025818e82fb) (w 0x299c7b6404b828a 0xc9453d808b0486 0x19ec3788e92835b 0xc940d68273032a)))) (q (q (q (w 0x156c01684070096 0x24c04a85470aae 0xb140a2817d02e2 0x524192404b801e) (w 0xa407e82f50652 0x151c0a28dab0096 0x3c29085570aa2 0x3f1c00f404b858a)) (q (w 0x10cc2188471064a 0x345b4840300ce 0x12c03d81190252 0x1ee162800f1b56) (w 0x2ca45108a170115 0x10cc035805f0932 0x1ec01684070192 0x12c162800f02fa))) (q (q (w 0x12c4e4894880f7 0xca4722404b80f6 0x23fa03dc15d0482 0x13c2045c4c30982) (w 0x72a049c08b023e 0x4b45b440959552 0x3f616280670193 0x1eaa08fc3df0861)) (q (w 0x5c600f814982c2 0x3f403d800d023e 0xb1402580ad00be 0x1d444a4411f801e) (w 0x87c20183290136 0x3409483ff005a 0xb14056805f00f6 0x26e0258357001e))))) (q (q (q (q (w 0x26c4c48fb31291 0xffc016821f0806 0x1ec00683570252 0x3c16280ad00be) (w 0x183203dc11f0096 0x146a04dc609000a 0x35aa08fc09b09ba 0xb1402580ad00d6)) (q (w 0x5d401641ad801e 0x47c0d6417582ba 0x12c1ab812914d2 0x26c0ba8f7d001e) (w 0xb14056805f14d2 0x12c1ab8129001e 0x63208fc00f174e 0x2e1434983a50582))) (q (q (w 0xb140078949144a 0xac02583570252 0x10cc2578170831b 0x63407e800f080e) (w 0x5c608f804b14ba 0x2faa0c6cf7d0a39 0x23120d6c57d1afe 0x148c1c6861f1dde)) (q (w 0x22a447b84c1124e 0x2c0448b8907123a 0x11d4353894915de 0x3594103801f05d2) (w 0x58413482651312 0x2fac0a881a50952 0x87c1f7812100a6 0x6b4070802d165e)))) (q (q (q (w 0x3420183c9078e 0x5c40948175031a 0x3f4035807b023e 0xb14056805f14d2) (w 0x2fa40258357001e 0x12c0078a6902e2 0x2d12070c14500f7 0x12c1628067025a)) (q (w 0xb41ff818a81fb 0x11d4390411f87be 0x32096c32908e6 0x3f341218129023e) (w 0xb140078a67168a 0xf420a2c3290096 0x10ba0a8c6f10de6 0x17c006840307be))) (q (q (w 0x36ac0be812d028a 0x7c07082c5001e 0x1c3a096c0fd0292 0x9ac0e182f51cc2) (w 0x3c6d585470f26 0x155c0a480e1058a 0x51603d8551025a 0xe9c1d883670ead)) (q (w 0x19ec0a28269032a 0x156c32a811f02a2 0x4dc09682c502fa 0x10bc23a85510aae) (w 0x52400f800f01c2 0x1ec04e805301fa 0x12c006811f0142 0xb140078dab02fa)))))) (q (q (q (q (q (w 0x3f40a4801f01c2 0x2861ef800c813b 0x28404e84030019 0x384162800f1b56) (w 0x27607e8149003e 0x93a050c39f04d9 0x47e162809d00be 0x39a442689c512dd)) (q (w 0x1b7436a893b1272 0x4b402588050d8a 0x27402f80bf005a 0x3c07082c502fa) (w 0x51608f831305ea 0x24ec7348a4b172d 0x129c2e6873b1272 0xe8c61b81450d4e))) (q (q (w 0x47c17a8313071e 0x4dc23c80a1034a 0x2d142578407031e 0x90c02f80bf005a) (w 0xb140be8557013a 0x12c0708805001e 0x4b407e8149003e 0x2fa025c07b0aa2)) (q (w 0x13c203dc2c500ba 0x27647c8de70116 0x10c21786730de9 0x6403780451b86) (w 0x4642a880a702ce 0x6941a0802d1fa6 0x5f402583970732 0x1be2050c00f058a)))) (q (q (q (w 0x217c396893f1ce6 0x1ec00640bf907e 0x8840b3407b805a 0x1bd2070c1a50346) (w 0x10e03780450086 0x11647e8c3309e5 0xa547ba8e9709e5 0x1cb443087750df2)) (q (w 0x221c05f89cb008a 0x2fc4e5809d0126 0xf4c48b8bc7123a 0x10bc10786c50b02) (w 0x3c4201885d026e 0x5fc19e804300f6 0x4741b380a1170a 0x4a40538053022a))) (q (q (w 0x5f4070802d0232 0x10e025800f058a 0x1f4404e81ed04ed 0x2e5c45488611006) (w 0x2dfc48b8af91276 0x10c37786550ca6 0x5ac0508b85067a 0x4741b3835b02fe)) (q (w 0x4a40538053022a 0x12c070802d0232 0x10e00782c502fa 0x10a022cfd30059) (w 0x14842a885470aae 0x3c162817d008a 0x2b9c00183fc8087 0x1fc42608c0d0a1a))))) (q (q (q (q (w 0x46c04d40458ee2 0x1ee6db845480df 0x38f204ecd3d14d9 0x239447b83d90b12) (w 0x1574290855b0aa6 0x3314038837e8143 0x23946688529124e 0x27411e82b7200a)) (q (w 0x284381409d9012 0xadc284809d1396 0x2fe80288e4813b 0x33a070cc1319ad) (w 0x194440840cf8612 0x47e0428e5281fb 0x22a2096c24b0e2d 0x3c7c46a8893150a))) (q (q (w 0xd1c18e8860826f 0x164c4644145948e 0x22c4c1414991b2 0x30c45cd8eca82cf) (w 0x59c04588ec82e3 0xbac08a8cb48117 0x190c794416785e2 0x30cc002808a82eb)) (q (w 0x6362eb8a428317 0x34d20c7ca471141 0xd43314195938a 0x95c62f8810835b) (w 0x1dbc3cd81ad00b2 0x75406d84650efa 0x130c182870909de 0x146a0d6c9ed1396)))) (q (q (q (w 0x6ee0cd90030236 0x70e28a811b2005 0x2ce20e5c2991835 0x1f740ce41eb8b76) (w 0x14fc506419d968e 0x25604a8c9e83db 0x373a0fcc5531a65 0x19f210dc0190372)) (q (w 0x16f428042378d8a 0x90e25a8b7c8477 0x34842de81e919b5 0x1a409780a8849b) (w 0xa4411580ce825f 0x2acc69a40cf868e 0xd8c145424f8986 0x9c64ba872084af))) (q (q (w 0x3620d0c1d70341 0x2ffc40841d7853e 0x23c38d427b82a6 0x13ba13fc74519b6) (w 0x1ac438442a391ce 0x17cc0e442b18b46 0xb065d38be88393 0x254216ccdf71a11)) (q (w 0xb6e2908b3d1476 0x11cc16d84f111ed 0x7147d0801f08ee 0x32ac6a6814103b2) (w 0x1d3c2b380b305e2 0x9b4033805304d6 0x200c11f831f0586 0xb6e42f880f10c2))))))) (q (q (q (q (q (q (w 0xb6c4778c1711fd 0x244404e890685b7 0xb0c51d8cfb01e6 0x401419d42df863e) (w 0xaac2b38bef0166 0x203c43088030116 0x2404079890f10be 0x1d3c16f891c8557)) (q (w 0xb863a1893a85bf 0xb6611f831f05b1 0x196404180cb1dd9 0x8fc26e86f5174a) (w 0x33ec0798549001a 0xb0c136805f00ce 0xdec50242e3847e 0xb9611f80cb1956))) (q (q (w 0x22c48b805305b5 0x352c2c3874f05c6 0xb9401381c512ea 0x7643a8874305be) (w 0x17c16c826b0282 0x9b40338cfb01e6 0x200c11f831f0586 0x245c02982ab10c2)) (q (w 0x352c2c3874f05c6 0xb9401381c512ea 0x7643a8874305be 0x17c16c826b0282) (w 0x9b40338cfb01e6 0x1c9c11f831f0586 0x111c32c86a30d8a 0xb9401381c512ea)))) (q (q (q (w 0xb7c17082e3122e 0x7c3a787510e86 0xb640a0800d03b2 0x9ac67d80f300ce) (w 0xc7c161826d00be 0x11ec38e408b847e 0x76400f808b0e36 0x3cc033805f05b2)) (q (w 0xb0c67d826b04da 0x250a045c23f063e 0x76627e850108f2 0x1cf2155c02b06f5) (w 0xb6673b873b094a 0xb6e01685f71ae1 0x1caa16fc52b0c35 0x76a170c72703fa))) (q (q (w 0x76e2be8c7b0c52 0x21455781111af1 0x1aaa171c00f15b6 0x65c01642e5986e) (w 0x23320cbc37306ea 0x8ea174c8db000a 0xbe603582ed8a9a 0x1b1433d816b1375)) (q (w 0x2fca186ca170812 0x27345c743138552 0x4c42ab8356862b 0xc9623c8504863b) (w 0x2bc2120c2411d41 0x128c371432d823a 0x8847c343358cf2 0x19fc1968988866f))))) (q (q (q (q (w 0x397c140432d9c4a 0xd6c016433b8096 0xd0636a8f26867f 0x34421a2c35b05d5) (w 0xb94639434f8236 0x400a172c6530da6 0x70c28b435b8336 0x145c2f881c38a36)) (q (w 0x10aa1b9c655081e 0x3b721c2c40307c2 0x3e720adc15b0342 0xc6417541a18382) (w 0x18e031800c871b 0x279a1c7cb210e35 0xf5c039880b07b2 0x20040a2886110be))) (q (q (w 0xdea1c8cd35049e 0x45617882eb022a 0x235448883911275 0xe4655288e486f7) (w 0xde21cbc95506fd 0x2b21cfc0290056 0xe8e2a982c300d6 0xe9626f84dd0019)) (q (w 0x114a1d3cbc1148d 0xeb635286ab08de 0xec637784dd09b6 0x1aa21e4c6d516e5) (w 0x1bbc1e5c6a5093e 0x8cc6148bac879b 0xf5611f82f0879f 0x1d6a155c0290555)))) (q (q (q (w 0xad437f87030aaa 0xdfc1fd8d68856b 0xb21f4c17f1656 0x129404d43fb8bf2) (w 0xfee2fb83fa87ff 0xaa602f82a904d9 0xe92033c06718cd 0x150465844158d7a)) (q (w 0x175c00288968847 0xb2214c8891116 0x10ae6b98d7515ea 0x14ea1c7c331071d) (w 0x155c31e44318bbe 0x81401644438262 0x207c768873b0bee 0xffc39d420586c6))) (q (q (w 0x111e51a8566888b 0x213440587e7198a 0x16343b38ac310a6 0x381a22dc4c90b9e) (w 0x1d6c398851d0106 0x11a62a289e50812 0x10243ef84a50385 0x47439c44718a8a)) (q (w 0x162412744778e76 0x10e2246c52f049f 0x5e44dc44398876 0x38d42088a9a8877) (w 0x1b6436d802c892f 0xce60878338894f 0x8a25cc2c91471 0x47a011c22b053a)))))) (q (q (q (q (q (w 0x152426984df056e 0x164c011893a823f 0x23dc49c88a90846 0x134c26d891111aa) (w 0x108e2f987388047 0x21e4008811f0045 0x85c48e84b91126 0x32a011cfef123a)) (q (w 0x12141798323008e 0x3f743708c390416 0xdb4086873b094a 0x154c23e4047848a) (w 0x66c49340f381e6 0xa4411587d102de 0x3c8c4548f1f10c2 0xf1404d8adf08fe))) (q (q (w 0x99c0068e810766 0x157c030808b1126 0x154c27e8c43018a 0x1d3c72685b309aa) (w 0x1449d890701e6 0x10dc784857c821b 0x1ab4342869510f2 0x23940d88df50e42)) (q (w 0x3acc42f88250d06 0x4340e88f2b124e 0x1d3c2d984d51c9a 0x190c002893b01e6) (w 0x47e0e88214821b 0x146c45480710289 0xf141e085cd15be 0x21e408f800d1d02)))) (q (q (q (w 0x157c030810d1fde 0x16cc26a855309fa 0x1449d808b1126 0x16cc13388d5125e) (w 0x47e2a98c98821b 0x43473a85530abd 0x7941348332821b 0x43408f41b181de)) (q (w 0x9c70782bc821b 0x47e24f86e31fe2 0x47c45783eb00f5 0x34270882a80f7) (w 0x6c5908f82823f 0x11bc587872083a3 0x2948059008842b 0x5b210bc10d000a))) (q (q (w 0x22a47268e510c86 0x9a645f8267925e 0x43400282671275 0x1408680a5117e) (w 0x3fbc10b8a6c8523 0x85403d42918522 0x15f40cd81da842b 0x275c37f8703042a)) (q (w 0xadc00280a518fe 0xa4408688dd0c56 0x8344eb837883b7 0x1f414382891d06) (w 0x1437886551c1e 0x8f40ed420d856e 0x294315820d0dea 0xa4408688dd000a))))) (q (q (q (q (w 0x104c3e18ee683b7 0x1d445378ebe841b 0x8343cf839f1e4a 0x61414482850102) (w 0x1bcc27084e3001a 0x237400280a50dde 0x85c1488b99056e 0x76e2b181db021a)) (q (w 0xb0c106c6cf0d19 0x1408680a50596 0x8560ed85ad042e 0x3fbc49d800504d1) (w 0x43400280a5041a 0x8360ed85ad042e 0x224c29d86431ffd 0x235445f8e4d1ca2))) (q (q (w 0x8345cc892f1276 0x16b40868005014a 0x57c08f420d83b6 0x47e11e8a910552) (w 0x138c6d0815f0019 0x7d20afc6f309c2 0x364c6e485850216 0x237400280a500f6)) (q (w 0x16b410b85b7021a 0x15244c8821503b6 0x584132801118a2 0x8542d682170b72) (w 0x57c56886f5023e 0x8340ed8987065e 0x2684483407b91ba 0x3d0433b83ef11ee)))) (q (q (q (w 0x254402985cd171a 0x63413388b883eb 0x24ec1f788f7120e 0x112c4a88171041e) (w 0x47c03d827303ea 0x161c2d68217042a 0x16e446e86f50482 0xcbc0af8005014a)) (q (w 0x4340ed8987041a 0x145c2b5815080f7 0x3d2c03d85491c4a 0x85c37a8ad10482) (w 0x8540af88510b5a 0x834197810d11ba 0x383a03dc1db130e 0xcbc03d86f11892))) (q (q (w 0x76c4c388dd041a 0x1ee10a89d7042a 0x248a086c471142d 0x57e48c811f9876) (w 0x1ada0edc06b18a1 0x145459141f5823a 0x924196420d9c4a 0x47454189a7048e)) (q (w 0x15244ac841115b6 0x836421820c842b 0x47410a86f11505 0x2b6c4ac8411041a) (w 0xe92106c2b70a92 0x21410686f314b2 0x1234011420d856e 0x23dc26d891111ca)))))))) (q (q (q (q (q (q (q (w 0xc3447283d909a6 0x23dc377893b0c76 0x224c11588d509a6 0x32c43a184688047) (w 0x8c53689e5142e 0xb0c16486ef1152 0x15247f78a39051e 0x3fbc5364023841a)) (q (w 0x1fe03f8e0e841b 0x8c1068c2d021a 0x107458588f68047 0x2c4401880b103a) (w 0x1c3404e885310ae 0x272447280110a52 0x241c2e788932016 0x27649c858d0046))) (q (q (w 0x7e447b8aa5017d 0x1f24401882f10f2 0xbec04e89f310a6 0x1d2448e858d117e) (w 0x1d0c49c874b11aa 0xe4204ec0051222 0x23dc4fa88531006 0x22fc04e855b0aa6)) (q (w 0x24742c6874b11aa 0x24443a189390e92 0x389c33b409d800a 0x204703802d1c1e) (w 0xdb40c3828700fa 0x24a058cd59048a 0x24742c689cb035a 0x24e47b89111272)))) (q (q (q (w 0x2e605c830b189d 0x1f9c4298567060a 0x1cc58587ff1006 0x107403a8ae50956) (w 0x24c4048819198a 0x239447b80b11152 0x14842ad86fb0aa6 0x173c3a588d50992)) (q (w 0x24742c68023120e 0x24443a189390e92 0x2fe04e82cd000a 0x159c18284590171) (w 0x200c3f388530aca 0x36bc20e40b98ffe 0x12a405c8aa307a6 0x2b9430c807307de))) (q (q (w 0x206466283ed00ea 0x23dc29180931012 0x163448385cf0992 0x8c4888939123a) (w 0x55444940b99152 0x43605483a300a6 0x224c184822b157d 0x48408680112016)) (q (w 0x7e443c82970c36 0xbd41618cfa821b 0x5564f9870d1126 0x173c66280710219) (w 0x22a4011858d120e 0x402c6c58892821b 0x2074086852911ca 0x214c42b87c91016))))) (q (q (q (q (w 0x2e40fc887902aa 0x24742c68023120e 0x22a416689111272 0x2e415b80b08173) (w 0x1d2446a809d017e 0x276002874b0e86 0x2745e78afd14d9 0x2c6c1708bbe813b)) (q (w 0x27144ff88191036 0x175c3ff89cb1006 0x23dc48e8f1b1aba 0x14941ec89eb1272) (w 0x39443f48b4911ca 0xdf41648bdb11ee 0x27449d8023120e 0x292442d8d5c8163))) (q (q (w 0x241c3828559123a 0xf6446a809d1276 0x2f5c47b8b4911ca 0x2e601188a90162) (w 0x1ec0798dbf1e09 0x156448e824f1222 0x2e449c8afd0e02 0x23dc472852507b2)) (q (w 0x24ec4838bd71692 0x22a405888d5013a 0xb2c60440b18046 0x3c12058cbc90162) (w 0x24442ac80a51a66 0x24ec38385930eb6 0x139c12880b1013a 0x3fc01c8cde8173)))) (q (q (q (w 0x1f5c61e876b05ae 0xfc44058a270f22 0x634430885f11ca 0x3f841a1853b200a) (w 0x29445f8f05045a 0x39345de85891222 0x2e449c874f123a 0x13bc27980dd00aa)) (q (w 0x944058809d1276 0x241c26084e711aa 0x16241bd40398046 0x4c45480a51222) (w 0x247472682b71e0a 0x241c3a78b3b200a 0x2c404e893b0046 0x112009c4e704a2))) (q (q (w 0x214c426880b13fe 0xc141a3834b0692 0xc2426085df18c6 0x18c471480ce8173) (w 0xad459e800f1152 0x24440528f050596 0x4c49c875b0172 0xf4c1ec88e50ab6)) (q (w 0x241c33584e70072 0x2c404e893b0046 0x22a201cc8d504a2 0x1840678e0f15be) (w 0x24ec26a8c0700a6 0x291a05cc553013a 0x177c56288a9195e 0x1c1c3ad80b91222)))))) (q (q (q (q (q (w 0x9447828023120e 0x7e4058809d1276 0x64467540bf91aa 0x2adc50987c50f9a) (w 0x33e115829d02ae 0x16cc2af806904e1 0x982079c55300f6 0x1cc3e4876117c6)) (q (w 0x51443086450c8e 0x3cc4888d351a2a 0x18ec06782f5060e 0x55c49d89070456) (w 0x23540fc8879053a 0x24e43a78e4d123a 0x27405888f7017e 0x1a409940cf8046))) (q (q (w 0xa1c05780ad1fa6 0x28740c28ad281e7 0x33144058861001a 0x43626a891081ff) (w 0x383c56f84d701fe 0x44079807100fa 0x22a415b82451676 0x24e43a7891d019e)) (q (w 0x154c0fc8f05017e 0x8c483803911ee 0x944058809d1276 0x2e466389108073) (w 0x266c47240b9995e 0x241c47b8d5d07b2 0x24e40118755123a 0x1efc05880390ea2)))) (q (q (q (w 0x224a01cc0390592 0xe46cc40ff8976 0x317c0b680768267 0x35943ca80f50f3a) (w 0x30f462e86d500b2 0xfbc40586770cf6 0xd0c29d818d10c2 0x1ec45f88d50ca6)) (q (w 0x167478d80a50ea2 0x28455184f31222 0x239449d890707b2 0x27472688932016) (w 0x247407f8e5111ee 0x2c409980230072 0xe444982c318aa 0x12ec05f88928073))) (q (q (w 0x2c43a789390eaa 0x2e4432981a880f7 0xc1448880a5117e 0x224c4b683090d5a) (w 0x2354429809d1276 0x1ec51e80a191ee 0x1d542ac874f1272 0x1ee01c88030162)) (q (w 0x235405fc53b117d 0x24ec3a8808b0267 0xe43ff89c50162 0x8c04e807b1c9a) (w 0x186c08287b28117 0x2874170837d02ab 0x24e43ad8f1b1036 0x402c47283f30116))))) (q (q (q (q (w 0x20644e288030162 0x30f47288e4d1396 0xe43ff8a3f11ee 0x27449d8023120e) (w 0x552045c07b123a 0x287417089ff13e6 0x214c4e2881b0b36 0x2b9a0aaca3f187a)) (q (w 0x7dc1708b8b18ae 0x29448885891a6a 0x239429d83f3117e 0x24e43a8801311aa) (w 0x30f4045889302aa 0x24ec48388f71ca2 0x28fc4e288030162 0x272c40c87ff0fce))) (q (q (w 0x1ec726891d0072 0x2b7a009c023013a 0x1f40c48e0f09aa 0x2cec00880f300e2) (w 0x33c45482b7048a 0x1d4446a853b117e 0x28fc4e280b11276 0x27472680390ffe)) (q (w 0x7e42a984e70046 0x4603d801301fe 0x4c00887e50eb5 0x46058809d00f6) (w 0x148c4728a0311ed 0xb243aa891d0a52 0x440588023120e 0x3c1478f80b88027)))) (q (q (q (w 0x241c8058ac51126 0x1d6c46a893b0046 0x2c404e87070026 0xe60fc8a6d03f2) (w 0x1caa03dd00b1125 0x3c7c65781370a16 0x1c1c3ad9005158a 0x94405087d10162)) (q (w 0x23dc29288e500f6 0x4c01189070022 0xe604e893b0072 0x1ec15b80cf1151) (w 0x148c47288f71406 0x24e43a7891d0a52 0x2c400880130072 0x3012008c023120e))) (q (q (w 0x2372009c71d0b8e 0x116c45f40118022 0xe600289108047 0x1ee03485b50a01) (w 0xb7a045c0110501 0x2c5a04ec0d701be 0x350415d8cd71ba6 0x271417040a180d6)) (q (w 0x296295883d0306 0xa5443c804b1125 0x2c600889370536 0x30f4082866d0089) (w 0x2a4c39582e10f16 0x1164e28a3f13fe 0xeac02582030445 0x4844498a8f04e6))))))) (q (q (q (q (q (q (w 0xb7c029825905ea 0x213440b84f10e1a 0x2c445480450ffe 0x1d5c05286f9051e) (w 0x14ac1be893b1c9a 0x23dc20c8011126e 0x3c6c49c85091ca2 0x116307808b0aa2)) (q (w 0x27744fc80231125 0x1c414780b11152 0x202441f8c0d0df2 0x1448880930b9e) (w 0x14241be8939008a 0x4449b852b0c1e 0x8e045855111ee 0x101c21382470085))) (q (q (w 0x5fc1cb8e1d0516 0xb2021c0111292 0x5fc0be8e0f0946 0x10c040807d1292) (w 0x1be405888a9051e 0x14ac5fa8879001e 0x224c0458011126e 0x116025814e8087)) (q (w 0x22c00889370086 0x21e40088c248087 0x624002893a80fb 0x24e3078509187a) (w 0x162445f844705bd 0x207c48889f90b9a 0xdf40088937000a 0x1c42848e5111ee)))) (q (q (q (w 0x2f3205cc2af04ea 0x27e445f40cf9de2 0x33540bf8927019e 0x24ec7268a330f16) (w 0x1f402588930172 0x1424728860f055e 0x271441f880f0046 0x24c0388845103a)) (q (w 0x23dc021883d147e 0x24dc295808b0aa2 0x31dc68740238022 0xd4c3c487b30ff2) (w 0x24ec1158f9102de 0x2e6284860f1c9a 0x224c025868710f1 0xdf40b483f90172))) (q (q (w 0x1f3441f89cb0832 0x1d40588845103a 0x14ac51f878b1ca2 0x154447b8011126e) (w 0x22a4021883d0116 0x14243078e4d0046 0x4402289368173 0x1ebc3f683fc819f)) (q (w 0x18641da81270902 0x14ac3c58b0b05be 0xd4c5ab872c81af 0x3fe3d98f8081e7) (w 0x1ebc029822f0449 0xfdc0908127014e 0x3c07980ff1626 0x35c2cc807d058a))))) (q (q (q (q (w 0x33c449822b1f22 0x24ec726878b0172 0x272c20c860f06fa 0x1f344e2883f0f8e) (w 0x2c40388845103a 0x22a42848e5100ea 0x20f451f80930046 0x22c2a888f70086)) (q (w 0x24e00889370a56 0x35409387b50ff9 0xb7c2308481095a 0x16245508e3b192a) (w 0x24c00289110b9e 0x207401188a900ea 0x20f442289cb147e 0x14ac1be8043107e))) (q (q (w 0x23dc20c8011126e 0x142404585511ca2 0x350423d871a8047 0x194c41482e48087) (w 0x173c01c8e4c80eb 0x7a049c5090c1e 0xeac1d480ed03c6 0x33644a440a788f6)) (q (w 0x22a449b868b10f2 0x2c611688bf0456 0x2e6375853109e1 0x224c49b80450501) (w 0x1b5453240b18162 0x294c64f40d7805a 0x27fa076c5270982 0x327a079c4c10a4e)))) (q (q (q (w 0x3fe26085270ef6 0xb6a06bc40d01ad 0x2572093cd7506ea 0x162454f4155801e) (w 0x10142a3851c82af 0x5b600380ca82d3 0x32a003c0070199 0xbc00640098012)) (q (w 0x106020800c805f 0x32065c4d90019 0x13c00640498092 0x17e02f800c809f) (w 0x32030c0610019 0x21c006405d80ba 0x21e26b80ca801b 0x2ac2065ce2f1d19))) (q (q (w 0x8f418940cd8da6 0x60e26e837282df 0x297a03dc4d500f5 0x9d40ba4189848e) (w 0x1d6369807482eb 0x11a0c6c22b1319 0x107c2774047800a 0x17c456741918836)) (q (w 0x110a0d4c4b7092a 0x195c01f41ad8e9a 0x1ee40b9403f8caa 0x7de1fd873c82e7) (w 0x49e3a281271aea 0x7e6159854705c5 0x186a106c6811175 0x2c6207dc5dd01f6)))))) (q (q (q (q (q (w 0xe0c39442158696 0x34a4158877d1992 0x3b42328708842f 0x327c41f89ed0b46) (w 0x88e1628e3881db 0x8962fa808303d9 0x22da117c9c51635 0xabc1d742478a4e)) (q (w 0x38467c42498262 0x173456340e18026 0x19dc1f78e3a849f 0x178c1a5872a84b3) (w 0x9964e38cc684c3 0x41a0ebc34703ad 0xa12083c2950456 0x44c00442679ad2))) (q (q (w 0x44c0b642699e06 0x179c696411384d2 0xdfc2078e8c84d3 0xe92139c085072e) (w 0xd6a142c6ef12b6 0x146c28b808300fe 0xacc139428b850a 0xa46142851a84e7)) (q (w 0x3ab207ec23501f9 0xe9461742358bfe 0x339a14bc4091532 0x14ac5b3429b938e) (w 0x17c42fa802c853b 0xa0c32a867e8553 0x15f2141ca9b001a 0x1ce2157c4a10936)))) (q (q (q (w 0x16fc16342b187f6 0xade2cb8b58856b 0xec3be82cf0f4d 0xb7c408856701f2) (w 0x14ac264850f013a 0x207438681d5101e 0x20f442289ed147e 0x2762e7858d107e)) (q (w 0x3e620083e10301 0x2f2a0c0c0610159 0xafc0ed41d58bea 0xaee6fc81f683b7) (w 0x3842027c04f0cb9 0xfea15ece2d08ee 0xb0e39d873906de 0xce2108c2111d49))) (q (q (w 0xdbc5d542c78052 0x38ca164c7390e76 0xb2e33f828d0dba 0xb3e02d80011029) (w 0xb6e2e785d705d1 0x9843c483830525 0x1d3430a81f68527 0x2cbc2f8802c83ef)) (q (w 0x75604281d517fa 0x75216fc6f309f9 0x7562a689071be2 0xbaa0cbc1971c25) (w 0x313408a42e386d2 0x114a172c2eb02ce 0xba635286a9093e 0x13f403489751be5))))) (q (q (q (q (w 0x247217dc4d70a02 0xabc28f430d8ba2 0x2cbc143823506be 0x196c1744235855a) (w 0x18428143138016 0xce64c28718865b 0x4e19c8ded0025 0x8e632382390f1d)) (q (w 0x1e2a0abc5d302ad 0x2f5219cc565077a 0x13fc483434b8ea6 0x8405d435f8cca) (w 0x66e0cd81f486d3 0xc0448e89c11221 0x2ed413d41f593da 0xc04116829f12c6))) (q (q (w 0x140fa427b8f8e 0x2ffc09c8ec883eb 0xd94158436f8ac2 0x363428b42b18e76) (w 0xdce2f9853713b6 0x39a40fa874d131d 0x39a21bac30113da 0xb21bcc30113da)) (q (w 0x1d341588ed10db2 0xdd60fa837506f2 0xde63a686d30561 0x7dc15886dd1fe9) (w 0x4449b41f78e9a 0xdee14f88d48563 0x139c2d3827b11a9 0x26c40e987810c1e)))) (q (q (q (w 0x1c3417f8d5508ce 0xdd4158837b0602 0x7d63e389ed03ea 0x9ee488830511ed) (w 0x9ea182c13d1ee5 0x27b4180800503ea 0x8b41b78d0283eb 0xc043868d550fae)) (q (w 0xda40e6427b93da 0x2ec0808f731462 0x8b427580551022 0xc043868d550fae) (w 0x6bc2c989ed1a4e 0x1eb43cd87c1059e 0xc3c4fe876f0f0a 0x355423387d7045a))) (q (q (w 0x27b4180870d01ba 0x1a3c3e3830104c6 0x8b44f68d551722 0x1e6c187876e839b) (w 0xc043868d5508ce 0x13ac01b805b13da 0x27b438680dd039a 0x1f1c116830104c6)) (q (w 0x165c13d8780806f 0x74c180870d08ce 0x73601b89ed1aaa 0x1f1c12f84eb0b4e) (w 0x199440881d30c1e 0xc043868d5508ce 0x98e116803713da 0x3b7c74680850469))))))))) (q (q (q (q (q (q (q (q (w 0x39a41af82cf1986 0x1e6c3e08153150e 0x1dbc3c2877d09aa 0x183c65b85a11e36) (w 0x1ab43eb87c7045a 0x119c2c3803703a6 0x27b46aa83010e1a 0xb340fa82511a7e)) (q (w 0x8d60e689110e0e 0x1f0426684cb0ed9 0x2a1c33281af1022 0x9ee0e987d713da) (w 0x3b7c76481d50272 0x23dc2d380dd01a6 0x74c3eb87c7045a 0xc043868467006e))) (q (q (w 0x94469f89ed1aaa 0x75648e82cd03ea 0x204476f8cbf1ca1 0x349c131866504b6) (w 0x8d448e81d509ce 0x8b412881cd1222 0x355418080370f8e 0x40418241d593da)) (q (w 0x6bc01e80bb0042 0x1eb43eb822d150e 0x119c3c287c10ede 0x35540e983010e1a) (w 0xac2010c03713da 0x1584010403d83aa 0x34c33288110177 0xd0c7b98a310272)))) (q (q (q (w 0xdc3eb822d11ae 0xf46aa83010e1a 0x2ea080c9ed0022 0x1f5c7b98a310272) (w 0x27b4180870d006e 0x8400081fe8177 0x204405d8351039a 0x8b43b786650f5a)) (q (w 0x119c01b81d30fae 0x27b46aa83010e1a 0x121c13d88ca8003 0xa7c19e81391192) (w 0xb5c764828f1296 0x8b400080d305fe 0x355401b87d70f8e 0x4401e870d0b0e))) (q (q (w 0x8608089ed0602 0x27b40108d270001 0x282a000c1f51276 0x186a010c01f0b7e) (w 0xf8428140378906 0x2ee1f084fc807b 0x34e11e83290549 0x40674683e105bd)) (q (w 0x382a0d7c2211dc1 0x7360358d5702c2 0x7346ab815d010d 0x736065839282bb) (w 0x1420e9c1dd03b1 0x46c08c82b50442 0xb14098831d1a22 0x168c5dd4051801e))))) (q (q (q (q (w 0x69c0bc8dda83ab 0xd5a0ecc3a1034a 0x4520fac1291b66 0x7fe013802905c6) (w 0x2d8c39e87430145 0x10a444640a386e2 0x35a401f826c846b 0x5fc70982a7100a)) (q (w 0x30c056425b847a 0xafc0958241047a 0x1ac6a1815d001e 0x30e1598188815b) (w 0x62620485470515 0x98e20482851025 0x1bcc2a8806b0079 0x14c44e9403d8482))) (q (q (w 0x1c22120c4c30b12 0x44c28d427b9722 0x4a404180aa8517 0x35e32980d6854b) (w 0x232a153c4151e79 0x49215ac8cf05b6 0x1448942cf860e 0x247c4848e490b9e)) (q (w 0x15f4249863485af 0xb6e26a85eb0a9a 0x1a4217fc0df0b4d 0x1544283430187ca) (w 0xd5e7c58896860b 0x1ec21afc7f512c9 0x377468643698caa 0x32221b7c06b057e)))) (q (q (q (w 0x24c48343758652 0x1c4477b89748127 0xe0e36a86aa86ff 0x14021c8c2bf1c3d) (w 0x1c821c9cd190b8a 0x134c2ed43979bea 0xea63028cdc8747 0x1ac58b87150721)) (q (w 0xef6630860a875f 0x11021e2c7f30ef9 0x1fbc3c6435f86be 0x33e40478c0487a7) (w 0x3c4198826c811f 0x1274250807484db 0x2b84669835d1fea 0x54468243d98e8e))) (q (q (w 0xfae20586e482a3 0x66e570819b19a5 0x10d21f5c3c707d5 0x6921f6c3e5095e) (w 0x6020d1c1a303be 0xf840d181771d82 0xacc1f6801f1ac6 0x2040aa4181801e)) (q (w 0x11cc080809083bf 0x7c62883e5086a 0x6940d1821f0406 0xacc0c0802d02f6) (w 0x19c0ed417b801e 0x2472033c00f057e 0x34520edc9070a56 0xb1406442038686)))))) (q (q (q (q (q (w 0x87e26488108193 0xc4a1f6c6ef0a01 0x171458b85b3036e 0x37d46e0812c8627) (w 0xfc62e28b170b66 0x83a1fbc9af03b5 0x108437b89490cae 0x10ca107cd210966)) (q (w 0xabc16d83f98132 0x34146e0801505c6 0x16f438386f7025a 0x3c685401580c2) (w 0x252449d8103055f 0x83c00a88bf1126 0x1840f181e703ba 0x1bdc59086bf05f2))) (q (q (w 0x13d40ed8d210a42 0x25d200ac3e108f2 0x5600a810380d2 0xe7c1218a79082d) (w 0x244553801f1982 0x5dc159819d1dba 0x190c2ef83a71152 0x24bc4498911001e)) (q (w 0x148437b88d5184e 0x2c8449d806b03b6 0x37c404384d70206 0xb7c27e86ef097e) (w 0xfdc3a980151eb6 0x76c69085bd0a42 0x76c2de8720802b 0x40c00a82808207)))) (q (q (q (w 0x26b45c940158dee 0x26419982430586 0x3bc00f81ad00d6 0x13f426b86330222) (w 0x7c04f847508f2 0x1c4c2de80ef03d2 0xe0c701867c8133 0x35f43298be90932)) (q (w 0xbf48038a36813f 0x27e04f8421080e 0x5e40d78a0916d1 0x101c01681f50252) (w 0x10d41c2843307ca 0x25240be81d9013e 0x3c1a58bd51bfe 0x32c0bf8c44813f))) (q (q (w 0x154404f4103855a 0x309c14082c50096 0x17fc1ad409f9bfe 0x273a0cecac70812) (w 0x1ec25882710892 0x1a4064407b8b66 0x1841c9832c8193 0x14620d6c6590cb6)) (q (w 0xba40d9802d173a 0x256426241af9f56 0x377c15281af0782 0x2cb20d7c2c509a6) (w 0xd8426241b38816 0x23428e41e38a9e 0x39747718fc71b7a 0x6cc0f1802d0c16))))) (q (q (q (q (w 0x8840d784fb00c2 0x2c5c2e283130e2a 0x1ec27c834b17aa 0x1ee16284d3035a) (w 0x1aa45db8147033d 0x273c1f1846b00c2 0x1c8427e85010742 0x134c0d68bd500f6)) (q (w 0x391c04f407b858a 0xdfc27c834b1bfe 0x10b2046cbd509a6 0x377c7d383bd00ca) (w 0xf8420086590366 0x2aa032c53d09a6 0x3eac1758399072a 0x6e40328d0500c2))) (q (q (w 0x2c5c2e285b30626 0x37fc04f8e470632 0x14f41bf84f90696 0x2b3a032cbd509a6) (w 0xba46de844d077a 0x396204fc1b91d62 0x16cc38a809f00f6 0x6b40468b170b8a)) (q (w 0xd2c29e837f00ca 0x1962698bd509f2 0x5ca03dc0931239 0x15c4be408d8eda) (w 0x394089405580aa 0x27e08e898880af 0x2ae1ed85911545 0x10441d282830a3d)))) (q (q (q (w 0xc413c4147892e 0x20f44e280fa82e7 0xe9207dc845103a 0xe22061c1f90186) (w 0x1dd43bc86f90c2e 0x291a0cfc86110ca 0xa641a3819f0c22 0x6b62228a6a833f)) (q (w 0x201a0cdc6530335 0x18c00f41af8da6 0x21c27e850107ca 0x2c2424f8d6480c7) (w 0x26020d9c6a90d4a 0x1be441e89ff01da 0x3dc019821881db 0xe1c0c980d503de))) (q (q (w 0xb5473c8389039e 0x1f5c3bc896304be 0x218442f88650f92 0xce17b822d053e) (w 0x11c39e86df07f5 0x11e3a281270586 0x1d7a06ac05705d5 0x4a40ef40f787f6)) (q (w 0x4a62a880c902f6 0x19e2a8806706dd 0x12d4221417b8096 0xdd40f386c08327) (w 0x73e3a98a111366 0x10fa0efc359067d 0x193c22e8489078a 0x31aa0f1c6970d32))))))) (q (q (q (q (q (q (w 0x133440841f58456 0xb8c02b82f283f3 0x2c841994057848a 0x86618f825a841f) (w 0x18e04380bb00c5 0xb8a05dc0e31975 0xe940c281c10792 0x38e11e865314b6)) (q (w 0x1d1c12b811b0359 0x171c1f841ad86c6 0x6ae0d581e2847b 0x78e1d281c10799) (w 0x7863a38cf103c1 0x2c5a121ccf11755 0x4c3888a2f0372 0xa0647383dc84af))) (q (q (w 0x38d4042860502d1 0x131c3d0416982de 0x2e629889d30172 0x1e2430e81fb04f9) (w 0xd40b9416f8f3a 0x16406d8124806b 0x1660b78795006a 0x36e4b3823103f1)) (q (w 0x1df406e830704bd 0x56206ecc770c36 0x42c0744125853e 0x1847d582131d2a) (w 0x18a074c0f91a0a 0x9144c54063962e 0x25fc1e3828a81f3 0xbbc3788d051d62)))) (q (q (q (w 0x1e2085c1b905d6 0x8ac5f040798f2e 0x5060a082e682b3 0x38da0b7c24303c1) (w 0x3de0088cd301ee 0x44a02ec05d1d29 0x44e1b581c50032 0xa1a0b9c4b5085d)) (q (w 0x1f4122836d0566 0xdac08980d4838b 0xdb41598d4681ab 0xdb40e280d500fa) (w 0x1f206ac245000a 0x81c6ac81138566 0x14015836d00ae 0x394004405781aa))) (q (q (w 0x61c17582f3009e 0x15c146806d040e 0x91400280d5004e 0x444a4404f86da) (w 0x8741e383ac80af 0xfec4c4820918e6 0x143298ae1023a 0x2eac39a8b4c800b)) (q (w 0x3960618f3081ab 0x22520c3c0111251 0x444a241c58022 0x7ee008890883f3) (w 0x22aa103c0110ebd 0x443ae42098022 0x87600888d68427 0x21ea118c011123d))))) (q (q (q (q (w 0x443ac42438022 0xa0e0088e7a84fb 0x308a058c0110161 0x4416b428b8022) (w 0x460088ece851b 0xe6a02ecfab00b9 0xacc144429f810a 0x1bc41f44085810a)) (q (w 0x68c6608b2a8513 0xa960bf80cb14f2 0x66216bc5851221 0x1a24442800f054a) (w 0x6665d88011051e 0x21216dc5811221 0xa92042cdd9013e 0xdec0cc409f801e))) (q (q (w 0x5e00b821c8333 0xaf2152c6570875 0x92c11e42bd8e8a 0x92e2e28300847b) (w 0x4ba169c2d30561 0x152c0f5412f8a9a 0xb7e32983c883d7 0x282102c7450409)) (q (w 0x304c05340a18e8e 0x10e1948042814f 0x322171c24505c5 0x47416340c98aa2) (w 0x7fe1a281fe823b 0x82056c5570159 0x3940fc40218a96 0x1761d2805c81cb)))) (q (q (q (w 0x6020d4c1a90979 0x6745fb41818aa2 0x7661ce81d8833b 0xfaa028c55100a1) (w 0x26469042c78cb2 0x7d614a81f48133 0x244214ac4db1221 0x112448842e79a02)) (q (w 0xbbe228891085d3 0x244217cc5fb1221 0x16a448842fd889e 0xc1e2d589108603) (w 0x2442189c5ad1221 0x17a4488432d8b5e 0xcfe2f589108667 0x24421a2c5ef1221))) (q (q (w 0x16dc48843598bfe 0xd862d9891086b7 0x2442062c0c51221 0x2f448840c18182) (w 0xdae2b98910817b 0x24421bac5b91221 0x15fc488437b9f4a 0xe162be89108707)) (q (w 0x114a1c3c5831221 0x157422b43898aba 0xe562ae84e48727 0x5b2004c55d0011) (w 0x1574003416d8aba 0xe662ae85c8800f 0x11a021c7470085 0x2b40bd404786da)))))) (q (q (q (q (q (w 0x7600e88ea815b 0xb1a052c5d70149 0x2646fd417b881e 0xb1e4268d548133) (w 0x99e32b818504cd 0x1f21cdc189111d 0x398c59a439d8312 0x159a0f1c3a503c6)) (q (w 0x1fc43d2807718ae 0x1de24084c907fa 0x1d14716800519a5 0x9bc07b40058da6) (w 0x36e4129802c81ef 0x94e30388370e82 0x51a15dc7450575 0x51e71a86dd0c0e))) (q (q (w 0x1f5c2c780b507cd 0x4469740b5901e 0x182008c1c50412 0xe0a1d0c6570caa) (w 0xeb66018aeb1062 0x45e1c28117070d 0x1c6c38c835b139d 0xd6417c802c877b)) (q (w 0xf54655814085f3 0xf062698bf88283 0x94a1e2c2e70709 0xf1c6434253828e) (w 0xf261898d4a878f 0x7a004c0090081 0xa4a183c307065a 0xdec1c1429385c2)))) (q (q (q (w 0xf1618983c4865b 0xf4a150c2a110f1 0xb841348d070922 0xf36264852b19ce) (w 0x18f21e9c0c1070d 0x18da1eec753162a 0x373a057c0af069e 0xbf4351434f8d8a)) (q (w 0x8840f48f8687c7 0x1afc23a83dc87cf 0xac21eec75307ce 0xf7435d42018402) (w 0x5e41d243dd8262 0x17c420882df0a2e 0xd4c1aa8c5a87d3 0x1440ec8fc686a7))) (q (q (w 0x46c08c81eb003e 0xba400f40519a22 0x1c7c1108b148233 0x1a8a0ecc7531f0e) (w 0x17341c241198232 0x194c36a83e286ab 0x77c1b58f4887c7 0x273a1b5c1b91d62)) (q (w 0x7641958443096a 0xdec17843eb8ea6 0xdaa178c6f10cb2 0xc72178c2f10796) (w 0x624007813100a2 0x145a028c5510192 0xbf41c241bb8376 0xda61f0836886d7))))) (q (q (q (q (w 0x2c5c28080ef0e41 0x16a077c6bf003e 0x4246954035806a 0x426109871c80b7) (w 0x15a197c32f0721 0xf941824197832e 0xc1400e801e860b 0x744035808b007a)) (q (w 0x2eac5d48fc8803b 0xf61d483171cc6 0x2c5c035832f00f9 0xdbc03e401d803a) (w 0xebc03e406b8116 0x7600e80e100d6 0x1ae4f08cc71201 0x2fa070c5df1e45))) (q (q (w 0x2fe46a89070bbe 0x43408b83ad09f9 0x386070890683a3 0x6d409681ff02d9) (w 0x1c9c2e88900825b 0xcbe4e6831799ce 0x8fc05184a70435 0x4340e8850086df)) (q (w 0xdee77488be83a3 0xe4649d8cc7120d 0xeb649d8343117d 0x22e20cbc19700f9) (w 0x1c821d7c9230686 0x37d468280ef17be 0x3c8c1278f7087e3 0x1f247f0825e849f)))) (q (q (q (w 0x5c445f824f10c2 0x24ec44983f115f2 0xf8412584d30402 0x278a127c01d0d22) (w 0x27147328aeb06aa 0x454096883d0056 0x341403086f903fe 0x1c8400a81e703ba)) (q (w 0x1a46fa80ef07c2 0x16f41768ce509fa 0x74045854d0402 0x4bc0b682f28057) (w 0x89c03887c30416 0x2042013c02704f2 0x3c19a802702ea 0x1f41158179038e))) (q (q (w 0x217c3e888a900ae 0x43404380e110c2 0xac37784bf0de6 0x74449808b0402) (w 0x14c6458014804f 0x1bcc0ad8086802b 0xc1428083ed003e 0x5ac038812f002a)) (q (w 0x1f413b8279001e 0x1f443ba86f91152 0x74405f88610f92 0x224c0138af902e2) (w 0x153400e82010b7a 0x7444940278116 0x33941bf83968057 0x5418240e18026)))))))) (q (q (q (q (q (q (w 0x15c172822b1bea 0x1f243ba86f91152 0x177c0e083f510c2 0x1bbc08680871be2) (w 0x80417d8d0501c2 0xabc03e4115803a 0x7940308afb00ae 0x1a400f83e104e2)) (q (w 0x741768ce509fa 0x2a2097c54d0b7a 0x3c06b80710256 0x22a402b807d1786) (w 0x1f443ba86f9002a 0x37c466388610f92 0x2be40b8812f021a 0x16f4013802b022a))) (q (q (w 0x22c2a6801d0402 0xe1200ac2b11276 0xbac19982ab08aa 0x34146fa81b5025a) (w 0x1c1274027803e 0x134c2a6802703a2 0x18403480530496 0xe8c045869107c2)) (q (w 0x395a003c5bd002a 0xccc56383831612 0x1aa435283cb0712 0x3844ba865b036e) (w 0x92c00f84d30a9a 0x1a441f0806100d2 0x5400385bd0746 0x129c0de40078116)))) (q (q (q (w 0xe2407586370bf2 0x306416c801f0d7e 0x141c1f6800b07ca 0x22c2a580630132) (w 0x336c1268d210072 0x5600387450b7a 0x1d1400a84d306e5 0x74c1714007800e)) (q (w 0xf1c1fc40158e42 0x12cc19f83850c6a 0xfc40778015025a 0x37d4070806900c2) (w 0xf841f2823b0202 0x562de854b09fa 0x2441cf87c30cf1 0x18402b83a1030a))) (q (q (w 0x8ec0038101002a 0x16f42a584fd07c2 0x6cc0a640278116 0x25d432d81b70362) (w 0x84013898b04e2 0x8ec080806900c2 0x16f42a584fd07c2 0x56003808b002a)) (q (w 0x40403e82b304cd 0x27a010c54b00ae 0x16f401040278566 0x54043808b000e) (w 0x860138056802b 0xae44485df06ad 0x22fc145822d0405 0x87449d81c503f6))))) (q (q (q (q (w 0x336c093820e80d3 0x546908047049a 0x1e00e85bd000e 0x4410481950f89) (w 0x291c4514015843a 0xcf412b4047919e 0x273418b806b0d8a 0xc84003801d0332)) (q (w 0x233a048c361162e 0x84c0094099875e 0x2a621e87648027 0xc401a8c0b00f1) (w 0x5143e880b50ef2 0x54430885f10ca 0x71417b8b250412 0x174410e88bf0686))) (q (q (w 0xc61b08108802b 0xd840188ce51be9 0x33946fa81088063 0x22c0038030806b) (w 0x1e621e87a88063 0x2a6c1fe8655005e 0x246c0af811f15be 0xfbc0fe86c5059a)) (q (w 0x3ae32080da81c3 0x1fbc07080f91232 0x2d4c4fe89ff0f1a 0x223402382610992) (w 0x28fc40788cf1202 0x271418b81fd0e4a 0xf340018078808f 0x63c46540798992)))) (q (q (q (w 0x3ce403c8f2e81c3 0x38426489ff0026 0x203c166808b0832 0x7f43928a3f107e) (w 0x20f44e2806b062e 0x740cc81db0df2 0x1b2c03c4013800e 0x1c94444889110de)) (q (w 0xee43d4407983fa 0x27f406d40038006 0x1fbc0018d070cde 0x2d4c02d89ff0f1a) (w 0x28fc4e2880f0992 0x1ea202dc1fd0e4a 0x2a640789fd0152 0x54c06e838104b9))) (q (q (w 0x2a43758bff024a 0x2b7c32a8657005e 0x1b2c48189650f1a 0x241436382610526) (w 0xb3403c805b1196 0x271441f880f0f8e 0x211440e883d147e 0xbe0fe87250df2)) (q (w 0x4c01780910069 0x27140358317008e 0x76c37c883f107a 0x1c0cc808b0832) (w 0x26da009c031003a 0x3a2017c19d00fe 0x21dc29c8035047a 0x4c01780070116)))))) (q (q (q (q (q (w 0x24ec158808b000e 0xff433788108027 0xc3b287ef0076 0x2d4c5d989650f1a) (w 0xb84395872704d2 0x203c4e28a3f13fe 0x76c37c883f107a 0x134c25f81991be2)) (q (w 0xbe0868087026a 0xb340098bed0562 0x74003808b0832 0xd0c7c740139276) (w 0x8d415a8ef50706 0x15440e840318b9a 0xbbc1b4403586c2 0x3bfa01dc98b1d1a))) (q (q (w 0x1cac592803b0d02 0xd84018808b006a 0x4c41e89c50fae 0x6640ed86f9107e) (w 0xf32018c01d000e 0x12444fe800301d6 0x98445b8e3b0992 0x7f4392880f0a76)) (q (w 0x19043f783ba8007 0x132424888110f1a 0x232c11683511c76 0x2640fe80031162) (w 0xc4015806b062e 0x20fc41e89c5147e 0x22c20c81db0df2 0x7400381990026)))) (q (q (q (w 0x22fc58f8b268007 0x5c46e782f50d8a 0x196c0db810915f2 0x1044a180bd15b6) (w 0x1c1c180b31cae 0x4c0e8824b003a 0x1a441f085390a02 0xae045800306c2)) (q (w 0x7445928c8300c1 0x1a441f085390a02 0x22ea018c5cd06c2 0x1a04030886b054a) (w 0x4c4498acb0d16 0x22c1b0869107c2 0xd600e819900a6 0x1a04367818911a1))) (q (q (w 0x1f2401a803b9162 0x1c009803110c2 0x14e41b08501003a 0xae015808b0006) (w 0x220436786810735 0x102470c86768063 0x2c9429d86c5041a 0xc015830d0e4e)) (q (w 0xd6003808b0026 0x1a0443581891175 0x2fec09e40478d16 0x1ef43ca87bb0ec2) (w 0xb5409c80b703de 0x258c73c8f8d04be 0x11c116834305ee 0x21943e487d70ef2))))) (q (q (q (w 0x139c01a886110be 0xc01580310332 0x74003808b0026 0x7400380030076) (w 0x42001c0130116 0x1bc029811102aa 0xe0c28082fd0136 0xbdc1b081d1070e)) (q (w 0x740e2821d117e 0x32c4c5402b8aa2 0x19140c381590412 0x345405a80b70c82) (w 0xa0c059802b00d2 0x218442f87c90fae 0xa340fd86cf0a76 0x1c118808b09ce))) (w 0x22fc17b8343045a 0xc0e2821d0026 0x2b803a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229256563482677),(1,76776124557412431863734393),(2,1148557008972865761),(3,139103322153152),(4,5977456734395329323099),(6,968380584794800279),(8,93094372479804847201681428),(9,1144053407868780731),(10,261367766038026983900485894320476918546488),(11,963886881375461440),(14,16980287669),(16,110513804992681),(17,119309964419159),(18,465523227572401710992236101796336790388754),(19,1040442027727577257),(21,76776124561917681967038591),(23,37222704557691953906278766875066826810),(25,115759111745526285942087733),(27,871611341004838072228642357280),(28,2089050),(30,5172593869857183538663812022812845),(31,127008827957397),(32,106663500800149),(33,1148557006959288501),(34,110513872085113),(36,106664641708183),(37,110513872085161),(38,8781690619463602692265),(39,140203437547703),(40,4685793755843930643948049813373097),(42,25692477869176789232009237),(43,230),(44,29233489513225320157486568780859598266494202658837),(46,7932973747890224865434),(47,106664775925909),(49,9335025395928023793826),(50,9335110965421260939444),(51,8265100722256314015913),(54,1148518522038804630),(55,1008928926440472727),(58,9408897950511454011578),(59,2121229752659214568640411246865997993638615450919427620887),(61,15034138719),(62,168),(66,8228216244056324718761),(67,14295916706),(68,9408915964910835785879),(69,200),(70,30830043577578349324943378),(71,9445872505652732403868),(73,14362091615),(74,4464535452037144838166),(75,83419460514522278003908626),(78,7646777942160528969853535636873292),(79,8523301091144380113065),(80,1148557007496159413),(81,77078356111383185996529823),(82,933445177628180499064689434688),(83,9445800440359965671608),(85,12544195846072936603725),(86,963887431736008873),(87,5192853998051396085770135612424328),(88,1581107),(90,1032471312683530551535730122781),(92,254446522970133052245708892340593341227347518205181972),(93,9334894773944160854171),(94,87421711769690),(95,14094276348199954276443),(96,102814874558554),(97,8265109729455568773289),(98,102815008776282),(99,6288101632304920031792335543484438),(100,959377234501902493),(102,1148547663124029642),(103,13490462901),(104,4464553466435654311989),(105,1139516820879220900),(106,636378257884660029478548234418),(107,1058472919515340958),(108,126941897095516477280682037),(113,71032915266498804355358901),(114,67707668182698231744897113),(115,117661972242521),(118,1416267481396513542438483257125509646218674204),(119,76473192139746422965239980),(121,15237582628563058335823),(123,77078319217918678413066409),(125,13909417042062166655007),(126,1878059873988960291),(127,4464535452037144952888),(128,8117540287063193477299),(129,8523413686083470680233),(131,115463853326546462927396895),(132,9372085523310244790460),(133,39216992776766960875788799210740359324),(134,14295916634),(137,1515703),(139,8117513259417108389978),(140,71939794188743395593388122),(142,9445746394416127926431),(145,299610809168213917073624465439),(146,11363739320697680707629),(148,8265100722256381141161),(153,1720480623255085150),(155,11438125345570605662230),(157,11363464596172608692259),(160,70729097265500169579045018),(161,8744752085973725454484),(163,1148544913002455223),(164,9298113881829974696000),(167,1376377),(168,909835989534859443),(171,106389051204313617334280223),(172,6247190151800988805079117842317330),(174,1013427026294882473),(178,11437819095290332250150),(179,628945780359091657592909742250),(180,1148536115969843381),(182,734173611150237787),(183,1148557008704299201),(185,8301958181607116931208),(189,9372008968163557957827),(190,8523265057948710543496),(192,7859245331036335579292),(193,1040455223477985475),(195,15436021862),(196,127008023060649),(197,117661972283475),(198,215427258796989490610053750803),(200,102762089251004096147169351),(201,9445746396615486808257),(203,140201222922421),(204,105565196853305),(205,140754603040999),(206,76775312959227681924882633),(207,38387859321730609516609591),(208,1058449279075770522),(209,828757450534731912),(212,7969961830874426736840),(213,492747146377226122766426051674968863113244),(214,5172640914299128470678191757254822),(215,140203505017030),(221,8523413694331284504774),(225,69823804983961882663174342),(226,12080578612),(228,1153061707440644271),(229,13872496532316513378359),(230,69823804916390844010143910),(231,1139534413736353957),(232,8634067137175643177050),(234,12544348968460132958285),(235,126941897095547263807578165),(236,9335115474517104230569),(237,123159664599129),(239,113262651236539),(240,1148557008704356545),(241,77077728922099524889444539),(245,8302034749398321799328),(246,8523409194030191943830),(248,11806208974138999431207),(250,115463853326546462927396911),(251,140203236532417),(252,123159665344601),(253,14362280022),(256,12215287865),(258,9408979012005607694513),(259,141304157438144),(260,12214796342),(264,131405465510039),(265,141304291655872),(266,1720444882482896927),(267,63478344428853673424253514697448718366),(268,9335092935627575304361),(269,9335124487216131694765),(270,12885884992),(271,1878054926790877234),(273,8301940162808614486164),(274,1040455223410761887),(279,1860056470931300383),(280,15033368672),(283,127006881923183),(284,227054654545955),(288,4464548965035050205204),(289,11275272232),(291,7896044199604805869626),(292,9445746381771073052848),(293,1139528917520589001),(297,1148544913002389682),(300,846822926480880820563458351191),(301,1040434880298000553),(304,1720444882751332383),(305,8523409194030191943849),(306,1697926884614660158),(308,115465033918149040544563231),(310,9335047897981899915421),(311,129208119845033),(312,1139539913106489500),(313,127008022913193),(317,208922913775708),(318,141304291885248),(319,1148557009039925429),(320,7140210394950764425551133496877122),(322,1040449725584162985),(324,1040456320841867433),(328,8523368657784113799318),(330,14430134362),(331,127008023060663),(333,1697926885889761367),(334,4686017990756787740728),(335,968378385771651241),(336,92367097372725),(337,7140250009032021575736528674111565),(338,1040449724912836771),(339,71939757254716805422211253),(340,123710025162926),(341,1144028117692047542),(344,120),(346,1008923977160843328),(347,1711436583984865309),(349,1148557008704381118),(350,1148557009174143159),(352,8265145766499529048200),(353,1153061708313141435),(355,1855551773201621045),(356,1153061708313059515),(357,5172586445540940346929889848639638),(359,96717644530288698027581469),(360,1720444883556851791),(361,12886392889),(363,999914579554418778),(364,9445881497456609804470),(365,999920077112557658),(366,103915862737067),(367,1058472920455176358),(368,210015244501039),(371,14161297498),(372,129206375243866),(375,129206240960602),(376,321265604928659751693847392038308258529370),(380,122609976328282),(382,129206509461594),(383,29017651170518961222033452),(384,123709890928730),(387,123709890592858),(391,208915598319661),(393,139103322218586),(394,38387859308217061452742711),(397,112162871140533),(398,1013420430030348438),(402,8744747599968431874196),(403,38388007003771790749769793),(405,1139534415615500477),(406,67103500501866938325287002),(407,554661819817217736572039528504),(409,123710025162842),(411,9445746381770938753193),(412,3858494442074848869453247879760616882411470866),(413,139101174407337),(415,123710025097306),(416,131407411994782),(418,123710024704090),(421,1139539913442238657),(423,9335110971465688907887),(425,4259921471596003675862841356262690856230027292),(428,122609976205402),(429,139103053652058),(431,32039412254177979615526942),(432,139103053717594),(437,8670969634721139122266),(439,631425893264622197019772362925),(442,139103053258842),(444,1148547113099731137),(445,105565600006207),(449,999920077649428570),(452,927853687049044059),(454,9334921800491271078058),(455,1153060608532717725),(456,1720514709994299454),(457,1053955576194228315),(458,963886882651136091),(459,1139540462862434491),(460,8265136757101452034139),(462,15503909065),(464,127008828465301),(466,14430134434),(467,38387010757986372681130037),(468,1148536116775346377),(470,139650459508799),(472,8781708643209840279722),(474,12617996333166656790595),(478,1153060608667033690),(479,128451984265228652957433923),(480,120960709206212),(481,1638521),(482,9335065933272539480154),(484,9335115474516701519962),(487,29621708125842119395303462),(489,8117513259417175564378),(490,846779546430947482),(492,1148557008972865729),(494,8744810656960687382697),(497,1062978720179544154),(499,9445800442558988787881),(500,71032915311550195671097513),(501,9335115474517641142441),(502,1022438076189417620),(505,103367843446410118131474505),(509,140202833862830),(511,1076483471210889374),(529,1153061708313141463),(530,1860045475479511093),(533,1153061708111732919),(536,14093884479500391555131),(540,32342123319908009335046172),(559,32342234058941789287006258),(581,8376949635118416150647697652203550),(584,12618072894360322195535),(595,140203773485214),(610,8670929088578986623156),(635,767590531287221683568400334886),(639,15386336511610721812514),(669,1720444882952659003),(673,1153061707440644279),(719,208915598680141),(771,1148544913539522743),(784,1878054926387961875),(797,139650862145591),(819,242662847204281874212022796308),(824,4612231004565740724277),(840,990910129817329860),(858,208915598417965),(871,1144037462735388731),(872,4095654622004349616158),(919,38387453497865138430525490),(945,207266331328604),(949,220456510832658),(953,1878069770264780853),(954,3449209),(956,3547457),(958,213310356422684),(959,216059135492124),(960,217708402933788),(963,233103042428978),(995,3416373),(996,3449141),(998,3383607),(1000,3449143),(1003,3416379),(1006,12886352043),(1013,3252549),(1026,1040432131384615062),(1031,3416411),(1032,229254751731762),(1033,8523409194030192017609),(1037,15495828025202067570717),(1038,3514721),(1039,1148557008100139191),(1040,3416421),(1042,3416427),(1047,1387144423317872681),(1052,9298230999068712730826),(1056,8523251546600273944726),(1063,4612231013361833705528),(1080,116559507824724),(1082,123156577591392),(1083,15436415097),(1118,8633941019887496151101),(1185,112161730027669),(1187,1884281),(1195,8523413693780588945577),(1197,1040455772025462947),(1200,102762052371028396944760900),(1201,11363739320698083385380),(1202,215509513912350),(1205,1878059874593202226),(1206,1711436585125814325),(1210,139104127639708),(1213,3136257270044453732370),(1221,129208120131762),(1236,1630371791967707210),(1237,1071985917487964323),(1239,1153060607929000124),(1242,1148557009039663285),(1243,1040449725718405270),(1250,3383679),(1253,3416405),(1255,139101912703165),(1263,943375599862764736888772681781),(1264,1720444883154198590),(1270,3416445),(1271,3121529),(1273,1711436584052072501),(1278,229253677752355),(1279,15237582610421116452943),(1283,210015244378174),(1288,139103993340097),(1293,140203236450487),(1296,1071983720075288745),(1297,983027153281856454814268317747),(1311,3383639),(1343,32342123319906909152313362),(1360,12986944727088997507152),(1366,29622150964808873643917362),(1370,29622150964808873845243954),(1379,1040453574143418569),(1382,1720444884026400827),(1403,1139534415213011092),(1404,102266796671027),(1410,11437274092115052650534),(1418,139103322218668),(1424,15906717853),(1426,14094177265709348806750),(1439,1711436585126076507),(1447,1071985919434350793),(1456,963886874597425235),(1457,1004406083547447455),(1461,1896081969482571831),(1463,1071985919434211494),(1469,8523251548799699968169),(1480,15704498285),(1486,8670987650768714547362),(1497,12617996334815991488534),(1500,229255087276082),(1506,855786745484386458),(1507,1153060608600146113),(1518,27505866598602031528951835),(1522,1878059873988993079),(1523,38387453497865138430500917),(1526,1144037464950333535),(1528,11363460092572981370921),(1536,4685968426419324624922),(1550,115465402853035462873514063),(1551,1040453574143393993),(1558,1040449725517078678),(1563,102266125508775),(1567,8523395679382683590806),(1571,209463542431794),(1582,12617996333166656397331),(1588,1062978720179380399),(1589,115463853326510728799469615),(1593,1148547113099509926),(1600,129206710657187),(1611,207264519176242),(1615,1693419986183954488),(1618,11363640236558076231700),(1621,846779546229661850),(1626,9372022455321329320094),(1628,1071983718196175017),(1629,1139513522209980564),(1634,12618009845614873600022),(1635,1720444882751512638),(1639,855784546461073431),(1644,1040437629345521833),(1651,1720444884026613847),(1660,1153060608600146101),(1666,13020651699),(1668,1139515171880214698),(1674,4685914397519326462002),(1678,8375691108658105884822),(1682,1711436585125814331),(1691,1711436585058967643),(1695,139650460450984),(1696,1148557007965921461),(1701,1139540462862295221),(1703,12618117935304666701846),(1705,11437553318590417379366),(1709,124259244089522),(1712,1153060607593291963),(1715,905324691983769764),(1717,7969948313477736579208),(1718,1076488969238724799),(1722,1153061708111470767),(1735,102265051635863),(1745,4686036004055584088123),(1747,1860056472474886203),(1749,8523224523902394065032),(1755,127008761307339),(1763,9408839380075791401135),(1767,9335124487216131555484),(1778,4464553466435654320178),(1781,115457101723629448165965854),(1783,1071983719001669795),(1784,14295916630),(1786,139101912670395),(1792,1148557008301646014),(1806,8523265057399156056214),(1809,1148547113099649225),(1818,140201558532279),(1821,12618117935304666701894),(1823,9445746394416463519904),(1826,846776247694729380),(1832,14363033683),(1835,102265185853589),(1840,16913350765),(1841,140201558532283),(1844,208922913775676),(1847,846776247694729364),(1851,932350688801276086),(1852,11584848046354197815322),(1862,13020618931),(1916,130307833028780),(1917,114857324944414977893548158),(1921,106663500800151),(1923,1013430876733325493),(1933,138553499222109),(1935,139650863120447),(1936,12214247475),(1937,1720480622986649694),(1944,1008922878186299481),(1945,14094456492184780660830),(1950,124258908332213),(1957,121510263587013),(1966,4686036004055584063548),(1967,102762089264516544363667485),(1983,8707921675710759395486),(1988,71335294173751263377039523),(1990,96718529974004236287385648),(2022,7121289988698977624212),(2024,1711473424000327772),(2025,972882535221813384),(2029,9445746397716005068959),(2030,131407344877727),(2032,105565196361787)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2458785 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x300432d81b7069d 0x395c0208943017a 0x74412583830166 0x1a441f085390a02) (w 0x404042403186c2 0x1f2441780110486 0xc42e6872b10c2 0x1404029811705fa)) (q (w 0xbdc1a1836103a2 0x71410e8013117e 0xac29c801d0006 0x80400a40118116) (w 0x1f2441782430186 0x442e8872b10c2 0x8c41a1802b0a12 0xc10e81c5117e))) (q (q (w 0x22c003801d09ce 0x5dc66740038026 0x1cac5928bb3067a 0x1b3c41e89c5147e) (w 0x37c40ed802f0df2 0x2fb404386f30332 0x822008c4d3021a 0x61c05b8159004e)) (q (w 0x2d432086451cf2 0x217c68a87c90fae 0xbdc11686cf10c2 0x8c40fd853b0686) (w 0x4410e81c5117e 0xc08684d317da 0x106400e800709ce 0xe49d80130116)))) (q (q (q (w 0x2102008c00700f5 0x8a411588a906da 0x24bc321807d1022 0x143402b83ef035e) (w 0x353c03881db0992 0x224c48e883f0072 0x20f451f80030022 0x76c00e81990df2)) (q (w 0x461588907000e 0x542009c24504a5 0xf468283e10802 0x14e401c80ef0726) (w 0x561258df50752 0x18c00c86b90215 0x546fa8e631902 0x22c12585390752))) (q (q (w 0xb2a008c0030022 0x256c03e4015830a 0x247471d83ef00ae 0x37c437c883d147e) (w 0x74003819903b6 0x134c37780030072 0x461588011010e 0x6645f8425125d)) (q (w 0x224c01c89070992 0x1be441e80110006 0x74003819903b6 0x1c403680148057) (w 0xe471d8cc507de 0x2e0058e8d0cae 0x5637c80191079 0xdec7f082cf02b1))))) (q (q (q (q (w 0x211c3bc88bf1152 0x133c268883f0f8e 0x1be400a891d11aa 0x22428f40158332) (w 0x51c7468741081e 0x2392017c2530c0e 0x5448e8535073a 0xbc27380391126)) (q (w 0x44001802b09a6 0x23200ac01d000e 0x1a2c322807303e2 0x31c27b89fd05ee) (w 0x22e448088a3043e 0x20f43e6883f119e 0x76c37c88470ef2 0x1cc0f880248057))) (q (q (w 0x48c3458239160a 0x241c4548bb305ee 0x28fc3e6807b117e 0x1be44238779107a) (w 0x126c1c4402583b6 0x37bc6e786ab0036 0x194c36980390296 0x9401c401b9316)) (q (w 0xe401588d50cd6 0x19ac00381991126 0x74008800315f2 0xae4db808a804b) (w 0x134c6ad801b0092 0xc2628653004a 0x9600a801d0022 0xe4264802b120d)))) (q (q (q (w 0x12fc4c5801b0092 0x4400184c5004a 0x31ca00dc015003a 0x38ec43c83ef02fe) (w 0xe445f8907105e 0x20fc41e87c7147e 0x9644981db0df2 0x2472015c4d3005d)) (q (w 0x2f72012c02b004a 0x15a42b28bf10b16 0x1d4026843710da 0x21c1f786451316) (w 0x2c71d89fd1022 0x233c15a822d0992 0x28fc01288b11196 0x20fc41e87c7101e))) (q (q (w 0x6c01581db0df2 0x66400888930072 0x54369801d000e 0xe15880570006) (w 0xcba003c0270115 0x1b74161400b83b6 0xb9c19640119cc6 0x6e4d583c4802b)) (q (w 0x5400ec0c10341 0xba41778df5003e 0x46200ac3130036 0xf6c4b0401b92ea) (w 0x7041d840258986 0x3cf415383a50556 0xba434d83968057 0x1b5401680c505b6)))))) (q (q (q (q (q (w 0x86c00a40318dae 0xd618986530062 0x1b5401883450059 0xc7c07140318dae) (w 0xf614c8b048077 0x32ac35582ef1a09 0xb419180c1037e 0xd1419f821b0036)) (q (w 0x194c18980350062 0xe940e081668037 0xc7c01d8f3d0056 0x5ca015c653047e) (w 0x17c4a1840307be 0x9ac6d5814103ce 0x8fc15f8e6f001e 0xc6045807d063e))) (q (q (w 0xc7c11f81611c89 0xc46a58b1500fa 0xc7c11f8e448063 0xc60188056806b) (w 0x34401dc0271151 0x23dc03e88930c86 0x15c1588907125e 0xc023c08b0083)) (q (w 0x32d417940318062 0x3414781800d0416 0xaa40c182911972 0x14fc13182a50bea) (w 0x3602b807d0812 0xe0a018c08b0062 0xcc46c785cd0626 0x201439580bf0dde)))) (q (q (q (w 0x22a44e28a2104b6 0x379464f8233107a 0x22fc483800311ee 0xa3c04f82d28093) (w 0x20f43628da6809b 0x1f40268c9f0092 0x241c45f83ad0c86 0xc46a892f11ee)) (q (w 0x15c15880310116 0x22c00180411276 0x1061ce80568063 0x102465c82a904c5) (w 0x16e14a88128093 0xc604580410061 0x6c36883490721 0xb202fc68f0cd6))) (q (q (w 0x546558b63067e 0xf2413886b90182 0x5618f823f0626 0x3c7c030c265193d) (w 0x15c03e8219009a 0xc404586c5002a 0x18e001890711ee 0x9c434e80c107a9)) (q (w 0xc7c18983c9002a 0x1a60268c9e802b 0x218402b807d0eea 0x22c031801519ce) (w 0x241c00188f70062 0x6c130805e802b 0x28fc4e2849100ae 0x241c29386f9107a))))) (q (q (q (q (w 0x339c00d805680bf 0x1be441e89c500be 0x394429380150332 0xc400188f7120e) (w 0x6e00188f6802b 0x1f200ac01511a9 0x54158405f9442 0x8cc3e68c6a802b)) (q (w 0x1be44548deb107a 0x13451088bf075a 0x85447b807d0a4e 0x1b14347808b0006) (w 0x13601886530cd6 0x1dd447b806900f9 0xc026806390c2 0x15c00a89070116))) (q (q (w 0x2b3445f404d91aa 0xc02b890700c6 0x54045804d11aa 0x8403e40158562) (w 0x69c0b08c368043 0x732026c7dd034a 0x24ea031c65302fe 0x2d3c02b4015802a)) (q (w 0xfa414281c280d3 0x15c03e84090ca6 0x10245b7406b8a7e 0xc4035801480db) (w 0xa6c64f40158116 0xe0a018c8f7120e 0x3d7a039c0c5068a 0x3e3203ac4c30b2a)))) (q (q (q (w 0xc7c084407983e6 0x1fe0018047002a 0x7c0f3803500f9 0x2c8423d8003008e) (w 0xc7c38d403580fe 0x84c0018035008e 0x6240454035802a 0xd403fc07d008f)) (q (w 0x24ec03d8132806b 0x1f414c803a810b 0x21843ba86f90786 0x21646a81db010a) (w 0xb4a043cc1f0115 0x22637c83c3052e 0x1cac14a85cd010d 0x22441e89c513c2))) (q (q (w 0x21448e83ad0a62 0xd446a893b11ee 0xac402b8003002a 0x21600a891c806b) (w 0x24ec03d805f1e65 0x1b1401a8653002a 0x354c0158892810f 0x3c7c01a893b02ca)) (q (w 0xf0a046c2d31152 0xd4046816b00da 0x22441e87cd0d8a 0xc04288f70a62) (w 0x17e329805e811b 0xd43628087011a 0x24ec03d8726810f 0x173461f88e4811b))))))) (q (q (q (q (q (q (w 0x1cb40388689052a 0x1c678f813713c2 0x22c329895700f9 0xac41e87cd00e2) (w 0x2b3445f808d0112 0xd400a893b010e 0x21400188f70a62 0xf0c01d807c802b)) (q (w 0x5443087750396 0x56042800311ee 0x2352015c1cb1151 0x561588057002a) (w 0x288a01ac5990545 0xedc1af403b8dd6 0x13bc2b282e105a2 0x2714245881d006a))) (q (q (w 0x211407d89cb101e 0x1744261883f107a 0xdc40b68008806b 0x7740a18d0907aa) (w 0xc7c11f871d162a 0x2613f87450072 0x20fc4978be51151 0x22fc16984c30df2)) (q (w 0x6c3a2838f0012 0xf0a038c0150072 0x1b7471a4085832e 0x1c2043c2bd0576) (w 0x33e2038c015010a 0x1c4044c08f0b86 0x25a038c0150e8a 0x1fec3b580370f36)))) (q (q (q (w 0x94277803b07ae 0x3f43108811103a 0x20fc42286891396 0x130c2c486430482) (w 0x24bc45482d30396 0xc48e88d511ee 0x1c412880150072 0xee0428014806f)) (q (w 0x2ec0d04037806e 0x262c16f83a5027e 0x78a042c23f063e 0xb44c5808512ea) (w 0x129c16480d51b8e 0x21618f823f0146 0x1c401c85891239 0x58a046c01b002a))) (q (q (w 0x262c06b836f072a 0x28c01c80030ca6 0x23e18f8015047e 0x237a048c0711239) (w 0xe4329808f04b2 0xc7c11f80a3094e 0x14c65d8057002a 0x20f44e58a3f09e2)) (q (w 0x1a24048802b107e 0xdc01c84c3011a 0x15a047c01b002a 0x5401b808f010a) (w 0xce46f2408591aa 0x1ec483823318ba 0x203c34484c3117e 0xa6426189cb09e2))))) (q (q (q (q (w 0xac41f883d147e 0xf40b5806c811f 0x1a2436988bf11ca 0x1f340478057002a) (w 0xe448e802b107a 0x23dc46a88a9002a 0x1c401b8003011a 0x1da015c03b010a)) (q (w 0x353c55083b50322 0x162427785cf1c76 0xee00180e6806f 0x89408e403d8056) (w 0x2416c83771ada 0x380421181c9071e 0x21c2004c0150e8a 0x14c443a406d8006))) (q (q (w 0x3cc40c4802b00da 0x2402b80030056 0x2601e802b0a42 0x222036c5311239) (w 0x388c79840718e8a 0x1c4001802b03f2 0x2602b80150012 0x1c600a87450a85)) (q (w 0xf403881691e61 0x54001802b0012 0x21c02b40098562 0xf60f6808a8057) (w 0x463a280110575 0xecc1df83ef1ad5 0x155c007897b14fe 0x258c092813b00aa)))) (q (q (q (w 0x22c43c80750156 0x63433383cf0f0e 0x190c34587ff0f8a 0x24bc4548019120e) (w 0xe457c82f70986 0xc46a81991126 0x22fc00482bb067a 0x5400d80050022)) (q (w 0x108c108803c800b 0x39dc3a280050be6 0x1600a80110576 0x7b408e403b8076) (w 0x108c0e4821106ee 0x14290803b0be6 0x1d1415d80111cee 0x540158057002a))) (q (q (w 0x15465240058562 0x4944fe86450023 0x20fc3e389cb004a 0x2042012c6e90df2) (w 0x1be441f80251e42 0xe447b819911aa 0x130c47b40259126 0x23da012c039004a)) (q (w 0x54001802500da 0x62a012c009000a 0xae39184bf005e 0x55c0098037120d) (w 0x9d401c891d0032 0x20f44078a3f0cd6 0x20fc4e58845103a 0x4e01588d50df2)))))) (q (q (q (q (q (w 0x224c00986d300bd 0x9400480050332 0x15c00d8003002a 0x39450d88768013) (w 0xc012800903f2 0xe1588005002a 0x3be44e781170649 0x4341de89af03d2)) (q (w 0x1d4c2de8d610696 0xcec03e40058006 0x5ac11b40098006 0x117c1e7872f07de) (w 0x190c1a685df0992 0x24bc45488bf120e 0x2457c82011276 0x1d4c2de8d610696))) (q (q (w 0x1602b80050006 0x38fc0d484210375 0x1d4c09883a10c7a 0x14dc27e8af70006) (w 0x1402b85bd09a6 0x387401f83ec800b 0x152c03e81010206 0x1400185bd0116)) (q (w 0x114001400580ae 0x73c06940098116 0x14c09882228027 0x1a2c32188790cce) (w 0xc7408d8fda802b 0x54497807d01ae 0x22a472888930456 0x14001875311ee)))) (q (q (q (w 0x6e04580090402 0xa012c4c316c1 0x541e1402b9422 0x224c497822b005f) (w 0xde012820111ee 0x25d400181d900f9 0x244548003006e 0xc4c2e180030656)) (q (w 0x5200dc0050036 0x56001808b0162 0x224c00a802b125d 0x2400288f71ca2) (w 0xfac0d186be806f 0xc3a98193001e 0x224c150817f0116 0xc4c004803b851e))) (q (q (w 0xde015801b006e 0x23dc4498015125d 0x140128009002b 0x4143684025806e) (w 0x3fc04a81fd091e 0x177c47b803100c2 0xac0124031920e 0xcac19b8b14804b)) (q (w 0x1d4c449803b0542 0x2400d80250006 0x6e02b80031422 0x130c19988130115) (w 0x8ac0178025897e 0x24bc00482011126 0x1400188f71152 0xa004c0570036))))) (q (q (q (q (w 0x9cc15040138026 0xbc0128014805f 0x15c47b80131126 0x16004801b000a) (w 0x2ee2004c06b0115 0x22a444989270456 0x6c00480048027 0x1d4c1ee8718800b)) (q (w 0x562de85210006 0x23dc299818911c9 0x54012c0e70037 0x15c03e802b000a) (w 0x1ec18a88be800b 0xfbc11b40159152 0xbe329819c8057 0x1a7c68281df0719))) (q (q (w 0x9c41e982ef05fa 0xde00183190e42 0x6e41108f8905e1 0xdd41ad8975003e) (w 0xb9a01dc0030632 0xc6401b8271003a 0xf4200ec03b0006 0xde14a82ef02f6)) (q (w 0xdac1c180c50059 0xf0a01dc29505f2 0x7d4368403d808a 0x1f3411789ff0cd6) (w 0x20fc41e8013138a 0x241c00586f90992 0x224c10088a903b6 0x162401a86f88017)))) (q (q (q (w 0x2c03288f70a62 0x1a3c002891d0006 0x7403e40138402 0x4e001803d0026) (w 0x241c37c84c9192d 0x15c045818903b6 0x241a00ec22b0c86 0xc1e084fd0046)) (q (w 0x359a01ac10d06c2 0x1afc472822103ce 0x1c8401a84790d12 0xc162801d06c2) (w 0x1f44978005123a 0x1fc4a3401d9126 0x7447b8de5120e 0xc6410088930456))) (q (q (w 0x24bc32188a90006 0x4e001803d0026 0x251a00ac1db0029 0x34fc00a808b0312) (w 0xf400980050402 0x18c04540138006 0x15c0098003055a 0x761398056802b)) (q (w 0x2f9a01ac1290115 0x23dc7288ab50056 0x33640bf88bf006a 0x76c49786431126) (w 0x15c483891d0126 0x2c40028015003a 0xf403e80030026 0xa002c93b0006)))))))) (q (q (q (q (q (q (q (w 0x8c160401387b2 0x2ab41f7808b001e 0x241c49784c90c86 0x4c48e81db0126) (w 0xe40fb816f03c2 0x224c454822b0006 0x6b2009c057000a 0xab440f816f02fe)) (q (w 0x11b44e740158006 0x34741d582dd0d52 0x1bc08880a7050e 0x10ac6ba84a7178e) (w 0xd8c40f873b094a 0x760018747055a 0x3f74370829f07fd 0x1cec2528015003a))) (q (q (w 0xc40f874706c6 0x541028248802b 0x143a3801306c6 0xa009c07d0006) (w 0x129c39c40158142 0x1bc47e68b21173a 0xd74194826d01e2 0x29c1b28367005a)) (q (w 0x35043a389b50572 0x7600180050026 0x741cc83e7003d 0x35043a38039002a) (w 0x140098043136a 0xe158807d0006 0x16a002cbc5060d 0x9a407640138666)))) (q (q (q (w 0x1be441e8a3f138a 0x19140ea8010802b 0x21d2008c6e70c8e 0x40a00ec5310312) (w 0x1ba4008401f8512 0x7e156801e8023 0x22fa011c0031271 0x8c000807d19b2)) (q (w 0x241a015c6f9107e 0xc3c454801101a2 0x27b44e5802b0046 0x4637c883f0f8e) (w 0x8c2c9806b04f5 0x20fc4f680110026 0x39c015c8930df2 0xd400d814e806b))) (q (q (w 0x7c150401b8056 0x224c00d801f8402 0x75a00dc0570116 0x62445480e716d6) (w 0x22c46a893b004e 0x6c449802300fa 0x235401286708057 0x224c011859300fa)) (q (w 0x15c00d802b0072 0x74798401b91ee 0x624008401d83f2 0x224c00e807d0116) (w 0x1dcc46a40118036 0x7437c883f1e36 0x8c00d88930022 0x7c1e140118006))))) (q (q (q (q (w 0x224c00881990037 0x46158805711ee 0x9a41f981fd0da1 0x14b42648cc719ce) (w 0x1be200eca3f138a 0xb14028401f813a 0x44483801d11ca 0x20fc483896b0cd6)) (q (w 0x10e44d4401d907a 0x1ac024892f0d8a 0x8ac0fa8107003a 0x22fc0458cd91152) (w 0x1f344e28001104a 0x27b418782b7107a 0x14d460e401d907e 0x41c017896511ca))) (q (q (w 0x2c5c882e10efe 0x174469b859f1152 0x247466c8b3f0b1a 0x1f4008801d117e) (w 0x20f43e689c50002 0xc3c15b8845103a 0x8c449883f13da 0x3c7c1598b7a8017)) (q (w 0x22fc46a80d9067a 0x20fc3ba80010016 0x2e011807d1126 0x5f404081810059) (w 0x32418e800f00a2 0x760458011058a 0x1f400e804703b5 0xe9a015c00b0df2)))) (q (q (q (w 0x3c7c4548f5d0cbe 0x241c26485df004e 0x22fa016c8d50612 0x398400685cd1b46) (w 0x22c0168009158e 0x1f4449801111aa 0x26001802b0046 0x9cc4f989df1139)) (q (w 0x148447088c70b1a 0x240ed84d30312 0x2c37c86890056 0x1f444980110046) (w 0xed414040099276 0xbfc3c085d70fd6 0x13fa005c0df08c6 0x360a9866104aa))) (q (q (w 0x1cac66c83531151 0x206c187859f117e 0x27b400089c5103a 0x20fc41e88450eea) (w 0xdf403d81db0df2 0x740118047123a 0x1df200ec07d1126 0x167c3218669001a)) (q (w 0x232c46788d30016 0x9ec427896d0622 0x20f451f88211722 0x27b41878845103a) (w 0x1a240ed86f9107e 0x3c8c28581368017 0x21343e889c5004e 0x3984734884f10a6)))))) (q (q (q (q (q (w 0x7446a830900fa 0xc48389391126 0x85403c86d0801b 0xcc5668a070fc2) (w 0x24e445f83ad0002 0x1cc06b40018006 0x241c006868f0002 0x434449866b0026)) (q (w 0xc0400e88d500fa 0x3dfa000c0110012 0x4e039800d87c6 0x2a000c0010115) (w 0x2e00189390312 0x1b140cf8a211151 0x241c0ed829d0ce2 0x139c0058653005e))) (q (q (w 0x247449c88d50612 0x224c000808b0006 0x1f400e80110012 0x7ac1c440019276) (w 0x19dc1fd810f0806 0x9bc06b8db701ee 0x3341bc86530da6 0xc01c86ad1722)) (q (w 0x2e2f98ac68013 0x6645f8019058d 0x23541158c4712d9 0x6402781f71152) (w 0x20e200cc92f0c86 0x43c20181eb0712 0x3dc33b83fb0052 0x194c369826f01ae)))) (q (q (q (w 0x241c264801906f2 0x4404580090016 0x8c00088930072 0x7a004c00300fa) (w 0x1b4c034890703b6 0xe45c886b30cbe 0x76a005c08b123a 0x214c3ba86f90312)) (q (w 0x2474045800b167e 0xe4011807d0012 0xdc407b40018002 0x15a004c00301ae) (w 0xc2e540018002 0x4600182068017 0x3bea00cc00304f9 0xc730401d8006))) (q (q (w 0xa60018f1a803f 0x232a001c0030291 0xd44395402b814a 0x6c02b402d8bce) (w 0x23c200dc8930002 0xbe59f87090b26 0x200dc01b0561 0x6158801b0332)) (q (w 0xc04783401b84a2 0x20fc4f6802e8067 0x3cc10b402f8df2 0x22d445b82150d6a) (w 0x6aa01ac9c51162 0x130407682e10d9a 0xc0c46588c9005a 0x20944f680351a4a))))) (q (q (q (q (w 0x1be441f883d138a 0x23b2016c84f01be 0x164c47e88b50862 0x43401940038006) (w 0x91c45a40338002 0xf60678000806b 0xd2018c0311275 0x8200bc0171a4a)) (q (w 0x134c0dd4021807a 0x15c32984090a72 0xfe056807c806b 0xd0201ac001006a) (w 0x13405786a50256 0x194c2ab800f057e 0x3f442c380290002 0x6402b883f13da))) (q (q (w 0x10401a8021007a 0x39c37c40218d5a 0x22fc69288d48087 0xf4021883f13da) (w 0x1f2022c0350082 0x10402180450042 0x10401f4021806a 0xb445e40358002)) (q (w 0x7473480170006 0x20f44f689c51fa2 0x10401a8043107e 0xe01e80211722) (w 0x164c02189ef1fa1 0xd403e88f70312 0xf402b80030072 0x130400a40038116)))) (q (q (q (w 0xe0018022802b 0x1f4000804b0115 0x5c0038056802f 0x1f4001801705a6) (w 0x1e01588ce8007 0x200ec2bf0001 0xc6c0004021847e 0xb66d580008057)) (q (w 0x201ac15d0001 0x6c02c400180ce 0xa641a387290172 0x5c01383c28037) (w 0x3400f402780ae 0x9c03e400d8d5a 0x5c000808a807b 0x6c450400180fa))) (q (q (w 0x20743bc8327183a 0x1c4e589c50f9a 0x20fc41e8845108e 0x1e0ed803d002e) (w 0x1c00dc2d30085 0x401e801711ee 0x2c0d0805c800f 0xb5c01b82e90056)) (q (w 0xd640418c2d1e96 0xa400382950076 0x194c63480f5018a 0x1ab400f891d001a) (w 0xc00080570042 0xa2003c0391276 0x62400d400b8002 0x214c3ba83c300fa))))))) (q (q (q (q (w 0x5c003800b0e12 0x1e000803d00ae 0xc2005c07f00ad 0x7c34782d30336) (w 0x15c33580170022 0x4003800b007a 0x44169802e8023 0xf400b800b03b6)) (q (w 0x1f2000c0070002 0x40018021006a 0x3147e98004800f 0x1ab400f800d0026) (w 0x7cc00a40058042 0x94185838b0e52 0x24ec46a863b120e 0x1de441e89c51152))) (q (q (w 0x23dc2d2870b108e 0x1c242c380af0242 0x27b401682e7000a 0xcc1698043107e) (w 0x400580270aae 0x3c00b80390032 0x15c001801d0116 0x27c045400180fa)) (q (w 0x15c00b811300fa 0x1a3c0048030800b 0x1f4045801f05a6 0x19ac00580170006) (w 0x14003800100ae 0x164c3b180428007 0x2c00b88f705a6 0x1400180070002)))) (w 0x2b10046 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  intro h50 h52 h56 h58 h59 h61 h64 h76 h114 h120 h122 h123 h125
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1142 71),Z1774,Z2422⟩,⟨⟨(R u76 Z506 76),Z4049,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1353,(R u7 Z1965 7),(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨(R u7 Z700 7),Z4124,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1488,(R Z2166 u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨Z935,Z1590,(R Z2326 u125 125),Z3375⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3776,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1200,Z1826,(R Z2461 u64 64)⟩,⟨⟨(R u76 Z568 76),Z4067,(R u76 Z568 76),(R u76 Z568 76)⟩,Z1390,(R u71 Z2002 71),Z2742⟩,⟨⟨Z739,Z4145,Z739,Z739⟩,Z1516,Z2223,(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z1000 u116 116),Z1628,Z2345,Z3425⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3860,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1251 121),(R Z1875 u5 5),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z616,Z4087,Z616,Z616⟩,Z1416,(R u57 Z2067 57),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z824 65),Z4167,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1537,Z2255,(R (R Z3263 u123 123) u125 125)⟩,⟨Z1048,(R u65 Z1670 65),Z2369,Z3524⟩⟩,⟨⟨⟨(R u76 Z451 76),Z3883,(R u76 Z451 76),(R u76 Z451 76)⟩,(R Z1293 u58 58),(R u6 Z1920 6),(R u52 (R u50 Z2545 50) 52)⟩,⟨⟨(R u70 Z661 70),Z4105,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1462,(R u121 Z2107 121),(R Z2855 u120 120)⟩,⟨Z882,Z1566,Z2283,Z3317⟩,⟨(R u70 Z1097 70),Z1721,Z2396,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1150 71),Z1780,Z2430⟩,⟨⟨Z519,Z4053,Z519,Z519⟩,(R Z1372 u123 123),(R u7 Z1973 7),(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨(R u7 Z706 7),Z4129,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1494,Z2170,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z945 u67 67),(R Z1610 u64 64),Z2330,Z3382⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3823,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1216,Z1832,Z2467⟩,⟨⟨(R u76 Z575 76),(R (R Z4073 u56 56) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,(R u76 Z1404 76),Z2011,(R Z2751 u125 125)⟩,⟨⟨(R u76 Z771 76),Z4155,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1520,Z2228,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z1004,Z1635,Z2356,Z3443⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3866,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1258 121),Z1886,(R u57 Z2499 57)⟩,⟨⟨(R Z627 u69 69),Z4091,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u76 Z1420 76),(R u57 Z2076 57),Z2819⟩,⟨(R u65 Z832 65),Z1543,(R u76 Z2259 76),Z3296⟩,⟨(R u6 Z1060 6),(R u65 Z1681 65),Z2377,Z3566⟩⟩,⟨⟨⟨(R u76 Z460 76),Z4033,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1312,(R u70 Z1935 70),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u70 Z670 70),Z4111,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1475,Z2121,(R u57 Z2927 57)⟩,⟨(R (R Z897 u66 66) u114 114),Z1571,(R Z2302 u61 61),Z3321⟩,⟨(R u70 Z1103 70),(R (R Z1743 u66 66) u114 114),Z2409,Z3627⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3735,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1156 71),Z1789,Z2436⟩,⟨⟨(R u76 Z556 76),Z4058,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1376,(R u7 Z1978 7),Z2707⟩,⟨⟨(R u71 Z721 71),(R (R Z4136 u56 56) u120 120),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1500,(R Z2194 u59 59),Z3198⟩,⟨(R u52 Z958 52),Z1617,Z2334,Z3388⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3835,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1226 57),(R Z1849 u116 116),Z2481⟩,⟨⟨(R u76 Z579 76),Z4077,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1408,Z2039,Z2761⟩,⟨⟨(R u76 Z784 76),Z4159,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1526,Z2235,Z3245⟩,⟨Z1032,Z1639,Z2360,Z3470⟩⟩,⟨⟨⟨Z417,Z3875,Z417,Z417⟩,Z1269,Z1895,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z638 6),Z4096,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1440,(R u57 Z2083 57),(R Z2829 u56 56)⟩,⟨Z847,Z1550,(R u76 Z2264 76),Z3303⟩,⟨(R u6 Z1073 6),Z1687,Z2385,Z3575⟩⟩,⟨⟨⟨Z474,Z4037,Z474,Z474⟩,(R Z1320 u122 122),(R u70 Z1944 70),Z2633⟩,⟨⟨(R u70 Z677 70),Z4115,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1479 u125 125),(R Z2140 u58 58),(R u121 Z2943 121)⟩,⟨Z916,Z1576,Z2309,Z3328⟩,⟨(R u7 Z1116 7),Z1748,Z2413,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3759,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1186 u8 8) u56 56),Z1799,(R Z2456 u64 64)⟩,⟨⟨(R u76 Z564 76),Z4063,(R u76 Z564 76),(R u76 Z564 76)⟩,Z1382,(R u71 Z1994 71),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z729 71),Z4141,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1511,(R Z2219 u123 123),(R (R Z3205 u122 122) u125 125)⟩,⟨Z980,Z1623,Z2340,Z3415⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3841,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1234 57),Z1860,Z2485⟩,⟨⟨(R Z601 u5 5),Z4082,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1412,(R (R Z2061 u72 72) u120 120),Z2788⟩,⟨⟨(R u1 Z798 1),(R (R Z4163 u56 56) u120 120),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1531,Z2251,(R (R Z3258 u123 123) u125 125)⟩,⟨Z1039,(R u1 Z1653 1),Z2365,Z3505⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),Z3879,(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,Z1281,(R u6 Z1909 6),(R u121 Z2531 121)⟩,⟨⟨(R u6 Z648 6),Z4100,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1453 u61 61),(R u121 Z2100 121),Z2846⟩,⟨(R u50 Z863 50),Z1562,(R u76 Z2268 76),(R Z3312 u120 120)⟩,⟨(R u70 Z1089 70),(R u50 Z1707 50),Z2389,Z3593⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u12 12),(R (R Z4044 u56 56) u120 120),(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,(R Z1345 u59 59),(R u70 Z1950 70),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u7 Z691 7),Z4120,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1483,Z2156,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨Z928,Z1584,Z2317,Z3339⟩,⟨(R u7 Z1127 7),Z1760,Z2418,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1144 71),Z1775,Z2424⟩,⟨⟨(R u76 Z507 76),Z4050,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1365,(R u7 Z1967 7),(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨(R u7 Z701 7),Z4126,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1490,(R Z2167 u122 122),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨Z937,Z1593,(R Z2327 u125 125),Z3376⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3778,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1212 u72 72) u120 120),Z1827,Z2462⟩,⟨⟨(R u76 Z569 76),Z4069,(R u76 Z569 76),(R u76 Z569 76)⟩,Z1393,(R u71 Z2003 71),(R Z2747 u125 125)⟩,⟨⟨Z749,Z4146,Z749,Z749⟩,Z1517,Z2224,Z3211⟩,⟨(R Z1001 u116 116),Z1629,Z2346,Z3427⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3861,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1252 121),Z1880,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z619,Z4088,Z619,Z619⟩,(R u76 Z1417 76),(R u57 Z2070 57),(R (R Z2805 u114 114) u120 120)⟩,⟨(R u65 Z826 65),Z1538,(R u76 Z2256 76),Z3291⟩,⟨(R Z1051 u69 69),(R u65 Z1673 65),Z2371,Z3545⟩⟩,⟨⟨⟨Z454,Z3885,Z454,Z454⟩,(R Z1294 u58 58),(R u6 Z1923 6),(R u50 Z2547 50)⟩,⟨⟨(R u70 Z664 70),Z4107,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1466,(R u121 Z2109 121),(R Z2856 u120 120)⟩,⟨(R (R Z894 u66 66) u114 114),Z1567,Z2289,Z3318⟩,⟨(R u70 Z1099 70),Z1724,Z2398,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1152 71),Z1783,Z2432⟩,⟨⟨(R Z526 u67 67),Z4054,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1373 u123 123),(R u7 Z1974 7),(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨(R u71 Z714 71),Z4130,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1496,Z2177,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z947 u67 67),(R Z1612 u64 64),Z2331,Z3384⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3824,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1220 57),(R Z1846 u116 116),Z2469⟩,⟨⟨(R u76 Z576 76),Z4074,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1405,Z2022,(R Z2752 u125 125)⟩,⟨⟨(R u76 Z772 76),Z4156,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1522,Z2229,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z1019,Z1636,Z2357,Z3445⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3868,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1260 121),Z1889,(R u57 Z2502 57)⟩,⟨⟨(R Z628 u69 69),Z4092,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u76 Z1421 76),(R u57 Z2078 57),Z2820⟩,⟨(R u65 Z835 65),Z1544,Z2260,Z3297⟩,⟨(R u6 Z1063 6),(R u65 Z1682 65),Z2381,Z3570⟩⟩,⟨⟨⟨(R u76 Z463 76),Z4034,(R u76 Z463 76),(R u76 Z463 76)⟩,(R Z1317 u122 122),(R u70 Z1938 70),Z2594⟩,⟨⟨(R u70 Z673 70),Z4112,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1476 u125 125),Z2124,(R u57 Z2928 57)⟩,⟨Z898,Z1572,Z2304,Z3323⟩,⟨Z1105,(R (R Z1744 u66 66) u114 114),Z2410,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3746,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1158,(R Z1794 u67 67),Z2439⟩,⟨⟨(R u76 Z557 76),(R (R Z4059 u56 56) u120 120),(R u76 Z557 76),(R u76 Z557 76)⟩,Z1377,(R u71 Z1988 71),Z2713⟩,⟨⟨(R u71 Z723 71),Z4137,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1508,Z2201,Z3199⟩,⟨(R u52 Z964 52),Z1618,Z2335,Z3390⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3837,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1229 57),(R Z1850 u116 116),Z2482⟩,⟨⟨Z580,Z4078,Z580,Z580⟩,(R u76 Z1409 76),Z2042,(R u50 Z2770 50)⟩,⟨⟨(R Z789 u72 72),Z4160,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1528,Z2237,Z3246⟩,⟨Z1034,Z1640,Z2361,Z3472⟩⟩,⟨⟨⟨Z421,Z3876,Z421,Z421⟩,Z1272,(R Z1900 u69 69),(R u121 Z2525 121)⟩,⟨⟨(R u6 Z642 6),Z4097,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1449,(R u121 Z2093 121),Z2843⟩,⟨(R u50 Z854 50),Z1552,(R u76 Z2265 76),Z3306⟩,⟨(R u6 Z1076 6),Z1693,Z2386,Z3579⟩⟩,⟨⟨⟨Z490,Z4038,Z490,Z490⟩,(R Z1321 u122 122),(R u70 Z1946 70),Z2636⟩,⟨⟨(R u70 Z679 70),Z4117,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1480 u125 125),(R Z2141 u58 58),(R u121 Z2944 121)⟩,⟨(R Z921 u3 3),Z1578,Z2311,Z3331⟩,⟨(R u7 Z1120 7),Z1751,Z2414,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3760,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1190,Z1800,(R Z2458 u64 64)⟩,⟨⟨(R u76 Z565 76),Z4064,(R u76 Z565 76),(R u76 Z565 76)⟩,Z1384,(R u71 Z1997 71),Z2729⟩,⟨⟨(R u71 Z730 71),Z4142,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1512,(R Z2220 u123 123),(R (R Z3206 u122 122) u125 125)⟩,⟨Z991,Z1625,Z2341,Z3417⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3854,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1235 57),Z1866,Z2486⟩,⟨⟨(R Z602 u5 5),Z4084,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u76 Z1413 76),(R (R Z2062 u72 72) u120 120),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R u1 Z806 1),(R (R Z4164 u56 56) u120 120),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1533,Z2252,(R (R Z3259 u123 123) u125 125)⟩,⟨Z1041,(R u1 Z1656 1),Z2366,Z3517⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),Z3880,(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,Z1283,(R u6 Z1912 6),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z650 6),Z4101,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,(R u121 Z2102 121),Z2847⟩,⟨Z872,Z1563,(R u76 Z2269 76),(R Z3314 u120 120)⟩,⟨(R u70 Z1091 70),(R u50 Z1710 50),Z2390,Z3596⟩⟩,⟨⟨⟨(R u76 Z501 76),Z4045,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1346 u59 59),(R u70 Z1951 70),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u7 Z694 7),Z4121,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1485,Z2161,Z3097⟩,⟨Z929,Z1585,Z2320,Z3341⟩,⟨(R u7 Z1129 7),Z1763,Z2419,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3713,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1146 71),Z1777,Z2425⟩,⟨⟨(R u76 Z510 76),Z4051,(R u76 Z510 76),(R u76 Z510 76)⟩,(R Z1370 u123 123),(R u7 Z1968 7),(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨(R u7 Z703 7),Z4127,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1492,(R Z2168 u122 122),(R (R Z3103 u116 116) u123 123)⟩,⟨Z939,Z1599,(R Z2328 u125 125),Z3378⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3803,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R Z1213 u72 72) u120 120),Z1829,Z2464⟩,⟨⟨(R u76 Z570 76),Z4071,(R u76 Z570 76),(R u76 Z570 76)⟩,Z1402,(R u71 Z2004 71),(R Z2748 u125 125)⟩,⟨⟨Z755,Z4153,Z755,Z755⟩,Z1518,Z2225,Z3231⟩,⟨(R Z1002 u116 116),Z1633,Z2348,Z3430⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3863,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1255 121),Z1883,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z622,Z4089,Z622,Z622⟩,(R u76 Z1418 76),(R u57 Z2072 57),Z2806⟩,⟨(R u65 Z828 65),Z1540,Z2257,Z3293⟩,⟨(R Z1053 u69 69),(R u65 Z1676 65),Z2372,Z3563⟩⟩,⟨⟨⟨Z457,Z3886,Z457,Z457⟩,Z1303,(R u6 Z1924 6),(R u50 Z2548 50)⟩,⟨⟨(R u70 Z667 70),(R (R Z4109 u56 56) u120 120),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,Z2112,(R Z2857 u120 120)⟩,⟨(R (R Z895 u66 66) u114 114),Z1569,(R Z2297 u61 61),Z3319⟩,⟨(R u70 Z1100 70),Z1730,Z2399,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3724,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1153 71),Z1784,Z2433⟩,⟨⟨(R u76 Z554 76),Z4055,(R u76 Z554 76),(R u76 Z554 76)⟩,(R Z1374 u123 123),(R u7 Z1976 7),(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨(R u71 Z717 71),Z4131,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1497,(R Z2191 u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R Z950 u67 67),Z1614,Z2332,Z3385⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3830,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1223 57),Z1847,Z2473⟩,⟨⟨(R u76 Z577 76),Z4075,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1406,(R (R Z2034 u8 8) u56 56),Z2753⟩,⟨⟨(R u76 Z777 76),Z4157,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1523,Z2231,(R (R Z3236 u59 59) u64 64)⟩,⟨Z1022,Z1637,Z2358,Z3446⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3873,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1261 121),Z1890,(R u57 Z2503 57)⟩,⟨⟨(R Z631 u69 69),Z4093,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1428,(R u57 Z2080 57),Z2821⟩,⟨Z840,Z1547,(R u76 Z2262 76),Z3300⟩,⟨(R u6 Z1067 6),(R u65 Z1684 65),Z2382,Z3572⟩⟩,⟨⟨⟨Z466,Z4035,Z466,Z466⟩,(R Z1318 u122 122),(R u70 Z1940 70),(R u52 Z2600 52)⟩,⟨⟨(R u70 Z674 70),Z4113,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1477 u125 125),Z2130,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z907,Z1573,Z2306,Z3325⟩,⟨Z1110,(R (R Z1745 u66 66) u114 114),Z2411,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3756,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1168,(R Z1795 u67 67),Z2442⟩,⟨⟨(R u76 Z560 76),Z4060,(R u76 Z560 76),(R u76 Z560 76)⟩,Z1379,(R u71 Z1991 71),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z726 71),Z4138,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1509,Z2214,Z3200⟩,⟨Z978,Z1620,Z2336,Z3412⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3839,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1231 57),(R Z1851 u116 116),Z2483⟩,⟨⟨Z590,Z4079,Z590,Z590⟩,Z1410,Z2048,(R u50 Z2771 50)⟩,⟨⟨Z792,Z4161,Z792,Z792⟩,Z1529,Z2240,Z3247⟩,⟨Z1035,(R u1 Z1644 1),Z2362,Z3475⟩⟩,⟨⟨⟨Z431,Z3877,Z431,Z431⟩,Z1274,(R Z1901 u69 69),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z644 6),(R (R Z4098 u56 56) u120 120),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1450 u61 61),(R u121 Z2096 121),Z2844⟩,⟨Z856,Z1553,Z2266,Z3309⟩,⟨(R u6 Z1077 6),Z1698,Z2387,Z3589⟩⟩,⟨⟨⟨Z493,Z4040,Z493,Z493⟩,Z1322,(R u70 Z1947 70),Z2639⟩,⟨⟨Z686,Z4118,Z686,Z686⟩,Z1481,Z2152,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z925,Z1579,Z2313,Z3333⟩,⟨(R u7 Z1124 7),Z1754,Z2415,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3762,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1191,Z1801,(R Z2459 u64 64)⟩,⟨⟨(R u76 Z566 76),Z4065,(R u76 Z566 76),(R u76 Z566 76)⟩,Z1386,(R u71 Z1999 71),Z2730⟩,⟨⟨(R u71 Z732 71),(R (R Z4143 u56 56) u120 120),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1513,(R Z2221 u123 123),(R (R Z3207 u122 122) u125 125)⟩,⟨Z998,Z1626,Z2342,Z3422⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3858,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1246 121),Z1869,Z2487⟩,⟨⟨Z610,Z4085,Z610,Z610⟩,Z1414,(R (R Z2063 u72 72) u120 120),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u1 Z811 1),Z4165,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1534,(R u76 Z2253 76),(R (R Z3260 u123 123) u125 125)⟩,⟨Z1043,(R u1 Z1659 1),Z2367,Z3519⟩⟩,⟨⟨⟨(R u76 Z448 76),Z3881,(R u76 Z448 76),(R u76 Z448 76)⟩,(R Z1291 u58 58),(R u6 Z1914 6),(R Z2537 u114 114)⟩,⟨⟨(R u6 Z651 6),Z4102,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1459,(R u121 Z2104 121),Z2849⟩,⟨Z873,Z1564,Z2276,(R Z3315 u120 120)⟩,⟨(R u70 Z1093 70),(R Z1715 u2 2),Z2392,Z3613⟩⟩,⟨⟨⟨(R u76 Z503 76),Z4046,(R u76 Z503 76),(R u76 Z503 76)⟩,(R Z1347 u59 59),Z1952,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u7 Z695 7),Z4122,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1486,(R Z2164 u122 122),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨Z931,Z1587,(R Z2323 u125 125),Z3372⟩,⟨(R u7 Z1130 7),(R Z1769 u3 3),Z2420,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1148 71),Z1778,Z2427⟩,⟨⟨Z516,Z4052,Z516,Z516⟩,(R Z1371 u123 123),(R u7 Z1971 7),(R u52 Z2656 52)⟩,⟨⟨(R u7 Z704 7),(R (R Z4128 u56 56) u120 120),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1493,(R Z2169 u122 122),Z3158⟩,⟨Z942,(R Z1609 u64 64),Z2329,Z3380⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3806,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1214 u72 72) u120 120),Z1830,Z2466⟩,⟨⟨(R u76 Z574 76),Z4072,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1403,Z2005,(R Z2750 u125 125)⟩,⟨⟨(R (R Z760 u8 8) u12 12),(R (R Z4154 u56 56) u120 120),(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,Z1519,Z2226,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z1003 u116 116),Z1634,Z2351,Z3441⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3864,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1257 121),Z1884,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z625,Z4090,Z625,Z625⟩,Z1419,(R u57 Z2074 57),Z2817⟩,⟨(R u65 Z830 65),Z1541,(R u76 Z2258 76),Z3294⟩,⟨(R Z1056 u69 69),(R u65 Z1679 65),Z2374,Z3564⟩⟩,⟨⟨⟨(R u76 Z459 76),Z4032,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1306,(R u6 Z1925 6),(R u52 (R u50 Z2557 50) 52)⟩,⟨⟨(R u70 Z668 70),Z4110,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1471,Z2117,(R u57 Z2926 57)⟩,⟨(R (R Z896 u66 66) u114 114),Z1570,(R Z2299 u61 61),Z3320⟩,⟨(R u70 Z1102 70),(R (R Z1742 u66 66) u114 114),Z2401,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u76 Z187 76),Z3733,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u71 Z1155 71),Z1786,Z2435⟩,⟨⟨(R u76 Z555 76),Z4057,(R u76 Z555 76),(R u76 Z555 76)⟩,Z1375,(R u7 Z1977 7),Z2700⟩,⟨⟨(R u71 Z720 71),Z4132,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1499,(R Z2193 u59 59),(R (R Z3183 u58 58) u61 61)⟩,⟨Z952,Z1616,Z2333,Z3386⟩⟩,⟨⟨⟨Z368,Z3833,Z368,Z368⟩,(R u57 Z1225 57),(R Z1848 u116 116),Z2477⟩,⟨⟨(R u76 Z578 76),Z4076,(R u76 Z578 76),(R u76 Z578 76)⟩,(R u76 Z1407 76),Z2038,(R u50 Z2758 50)⟩,⟨⟨(R u76 Z778 76),(R (R Z4158 u56 56) u120 120),(R u76 Z778 76),(R u76 Z778 76)⟩,Z1525,Z2234,(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z1027 u5 5),Z1638,Z2359,Z3469⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3874,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1263,Z1892,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z635 6),Z4094,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1434,(R u57 Z2081 57),Z2823⟩,⟨Z845,Z1549,Z2263,Z3302⟩,⟨(R u6 Z1069 6),(R u65 Z1685 65),Z2383,Z3574⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4036,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1319 u122 122),(R u70 Z1941 70),Z2606⟩,⟨⟨(R u70 Z676 70),Z4114,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),(R Z2138 u58 58),(R u121 Z2942 121)⟩,⟨Z913,Z1575,Z2307,Z3327⟩,⟨(R u7 Z1113 7),Z1746,Z2412,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3758,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1174,(R Z1798 u67 67),Z2448⟩,⟨⟨(R u76 Z561 76),Z4062,(R u76 Z561 76),(R u76 Z561 76)⟩,Z1380,(R u71 Z1993 71),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z727 71),Z4139,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1510,(R Z2217 u123 123),Z3204⟩,⟨Z979,Z1622,Z2339,Z3413⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3840,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1232 57),Z1852,Z2484⟩,⟨⟨Z599,Z4080,Z599,Z599⟩,(R u76 Z1411 76),(R (R Z2060 u72 72) u120 120),Z2787⟩,⟨⟨(R u1 Z795 1),(R (R Z4162 u56 56) u120 120),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1530,Z2250,Z3257⟩,⟨Z1037,(R u1 Z1647 1),Z2363,Z3500⟩⟩,⟨⟨⟨Z440,Z3878,Z440,Z440⟩,Z1275,(R Z1902 u69 69),(R u121 Z2529 121)⟩,⟨⟨(R u6 Z647 6),Z4099,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1451 u61 61),(R u121 Z2098 121),Z2845⟩,⟨(R u50 Z860 50),Z1561,(R u76 Z2267 76),(R Z3311 u120 120)⟩,⟨(R u70 Z1086 70),(R u50 Z1701 50),Z2388,Z3591⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),Z4042,(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,(R Z1344 u59 59),(R u70 Z1949 70),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u7 Z688 7),(R (R Z4119 u56 56) u120 120),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1482,Z2154,Z3052⟩,⟨Z926,Z1581,Z2315,Z3337⟩,⟨(R u7 Z1126 7),Z1757,Z2416,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3763,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1194,Z1804,(R Z2460 u64 64)⟩,⟨⟨(R u76 Z567 76),Z4066,(R u76 Z567 76),(R u76 Z567 76)⟩,Z1388,(R u71 Z2000 71),Z2736⟩,⟨⟨Z735,Z4144,Z735,Z735⟩,Z1514,(R Z2222 u123 123),(R Z3208 u125 125)⟩,⟨(R Z999 u116 116),Z1627,Z2343,Z3424⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3859,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1249 121),(R Z1874 u5 5),Z2488⟩,⟨⟨Z613,(R (R Z4086 u56 56) u120 120),Z613,Z613⟩,(R u76 Z1415 76),Z2064,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u65 Z821 65),Z4166,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1535,Z2254,(R Z3262 u123 123)⟩,⟨Z1045,Z1661,Z2368,Z3522⟩⟩,⟨⟨⟨(R u76 Z450 76),Z3882,(R u76 Z450 76),(R u76 Z450 76)⟩,(R Z1292 u58 58),(R u6 Z1918 6),(R u52 (R u50 Z2542 50) 52)⟩,⟨⟨(R u6 Z653 6),Z4103,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1460,(R u121 Z2106 121),Z2850⟩,⟨Z876,Z1565,Z2280,(R Z3316 u120 120)⟩,⟨(R u70 Z1095 70),Z1720,Z2394,Z3614⟩⟩,⟨⟨⟨(R u76 Z504 76),Z4048,(R u76 Z504 76),(R u76 Z504 76)⟩,(R Z1348 u59 59),Z1958,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z697 7),Z4123,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1487,Z2165,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨Z933,Z1588,(R Z2325 u125 125),Z3373⟩,⟨(R u71 Z1139 71),Z1773,Z2421,Z3707⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
