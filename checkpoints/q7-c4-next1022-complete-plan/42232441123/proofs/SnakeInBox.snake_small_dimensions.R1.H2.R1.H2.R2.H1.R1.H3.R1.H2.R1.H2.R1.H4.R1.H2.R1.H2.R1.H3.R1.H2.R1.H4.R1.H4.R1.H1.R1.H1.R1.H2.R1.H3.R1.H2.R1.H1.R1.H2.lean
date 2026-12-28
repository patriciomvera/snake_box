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
private def s2476082 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3227927) (lf 548883) (lf 548883)) (node (lf 58827831861283) (lf 15436775508) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545760) (lf 139103053766861)) (node (node (lf 82814444134824463330082835) (lf 3359067) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 864788446912512144) (lf 58829979607107) (lf 123710025212121)) (node (node (lf 50031738740763) (lf 14362001413) (lf 50031738740763) (lf 50031738740763)) (lf 12953526453) (lf 1008921229187940496) (lf 68726792478765)) (node (node (lf 15100813471) (lf 14228455508) (lf 15100813471) (lf 15100813471)) (lf 9298023808194401697964) (lf 136903762043081) (lf 69826438225983))) (node (node (node (lf 565253) (lf 3260715) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 138553095848026) (lf 1417261) (lf 1417261)) (lf 15235342531) (lf 53332690034775)) (node (node (lf 10537312403) (lf 3359083) (lf 10537312403) (lf 10537312403)) (lf 12282388627) (lf 1679437) (lf 811075)) (node (node (lf 981886983818403986) (lf 12080021511) (lf 981886983818403986) (lf 981886983818403986)) (lf 11584834533905444192282) (lf 14430134467) (lf 7449960495)) (node (node (lf 15235063971) (lf 123157382692916) (lf 15235063971) (lf 15235063971)) (lf 34638576148511) (lf 51133398278219) (lf 141304359002361))) (node (node (node (lf 1286289) (lf 3359035) (lf 1286289) (lf 1286289)) (lf 8707709976289488486564) (lf 1630279) (lf 105784551419033653416149022)) (node (node (lf 12282159251) (lf 3449251) (lf 12282159251) (lf 12282159251)) (lf 846777897163571364) (lf 15906480325) (lf 131407143526599)) (node (node (lf 12684861589) (lf 1884167) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 990910679573217476) (lf 909393)) (node (node (lf 810742502202318980) (lf 139650191573046) (lf 810742502202318980) (lf 810742502202318980)) (lf 105015911309471) (lf 122610245001371) (lf 3195139))) (node (node (node (lf 1695903) (lf 3195211) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 119310502125765) (lf 140202699579551)) (node (node (lf 14564139159) (lf 3539327) (lf 14564139159) (lf 14564139159)) (lf 828762948696850582) (lf 16040714443) (lf 131407546245291)) (node (node (lf 14966595743) (lf 1638417) (lf 14966595743) (lf 14966595743)) (lf 106115557187757) (lf 122609976533143) (lf 2072701)) (node (node (lf 8486322024707295297670) (lf 128655746220096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11806208975238779568160) (lf 68725718605853) (lf 3260685)))) (node (node (node (node (lf 1335429) (lf 3244315) (lf 1335429) (lf 1335429)) (node (lf 129204361732267) (lf 139652204838996) (lf 129204361732267) (lf 129204361732267)) (lf 1597507) (lf 123709890928797)) (node (node (lf 14161191059) (lf 3277149) (lf 14161191059) (lf 14161191059)) (lf 3557187619) (lf 129206509478091) (lf 141302345490641)) (node (node (lf 10404369013426501156891) (lf 1884165) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16711622837) (lf 5704933443) (lf 8389500973)) (node (node (lf 8265006124671624773776) (lf 1884328) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298023808193998979228) (lf 136904298930389) (lf 1720444884026638398))) (node (node (node (lf 1613957) (lf 3244337) (lf 1613957) (lf 1613957)) (node (lf 7315267629) (lf 16644833376) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 53332690001999)) (node (node (lf 117110136283283) (lf 3285391) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 5436448837) (lf 15772475619)) (node (node (lf 6241361947) (lf 12482723847) (lf 6241361947) (lf 6241361947)) (lf 103916399648939) (lf 8043744303020015894674) (lf 69826438324271)) (node (node (lf 15235113123) (lf 139650057355316) (lf 15235113123) (lf 15235113123)) (lf 69823216672815) (lf 52232909840411) (lf 141304358969537))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (lf 7449485359) (lf 118210990497987) (lf 123710025195679)) (node (node (lf 14429905047) (lf 3391869) (lf 14429905047) (lf 14429905047)) (lf 846777897163456660) (lf 5436465227) (lf 130857387704518)) (node (node (lf 1302559) (lf 2031751) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 990909030104334484) (lf 811059)) (node (node (lf 100616656707747) (lf 117660227125306) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833775) (lf 999920078253801626) (lf 3293443))) (node (node (node (lf 401425) (lf 3244369) (lf 401425) (lf 401425)) (lf 16040583343) (lf 114912455598217) (lf 9371954918371161129118)) (node (node (lf 12416360585) (lf 1089553) (lf 12416360585) (lf 12416360585)) (lf 35737953558581) (lf 8781650092566125297862) (lf 131407411765419)) (node (node (lf 12819095703) (lf 1884305) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 999917878962077846) (lf 1711436585126035516)) (node (node (lf 101716168335497) (lf 14228717652) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744829) (lf 68725987057741) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3277089) (lf 1597575) (lf 1597575)) (node (lf 102816082649251) (lf 128657222615126) (lf 102816082649251) (lf 102816082649251)) (lf 6644392003) (lf 139103053717661)) (node (node (lf 12013756563) (lf 3375457) (lf 12013756563) (lf 12013756563)) (lf 3691405331) (lf 120410416439491) (lf 9445746397716005191888)) (node (node (lf 120407060603027) (lf 2031749) (lf 120407060603027) (lf 120407060603027)) (lf 16711622825) (lf 5839151123) (lf 139104127639725)) (node (node (lf 6644080675) (lf 17047027838) (lf 6644080675) (lf 6644080675)) (lf 35738356244511) (lf 16711885013) (lf 141304358887615))) (node (node (node (lf 581639) (lf 3473717) (lf 581639) (lf 581639)) (node (lf 12684992683) (lf 2031846) (lf 12684992683) (lf 12684992683)) (lf 112713432342723) (lf 69825498701855)) (node (node (lf 117110136348821) (lf 3482023) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608782372) (lf 14027432139) (lf 15772442787)) (node (node (lf 4093878293) (lf 1638535) (lf 4093878293) (lf 4093878293)) (lf 105015911276699) (lf 12544200349672429731908) (lf 140203773485263)) (node (node (lf 3557138469) (lf 116560447045686) (lf 3557138469) (lf 3557138469)) (lf 106115691405471) (lf 12765561280206010400794) (lf 141304224555201))) (node (node (node (lf 9961593105864873607174) (lf 3522881) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 127008023060679) (lf 140202833862863)) (node (node (lf 7896026205551422750854) (lf 3506557) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437260579666835947542) (lf 7449731143) (lf 1071983720075411622)) (node (node (lf 6375612447) (lf 17046757502) (lf 6375612447) (lf 6375612447)) (lf 35738221977645) (lf 48934106488855) (lf 1859763)) (node (node (lf 127005875314855) (lf 138550948364346) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588751548574) (lf 53332555817045) (lf 3449251))) (node (node (node (lf 1450129) (lf 3490133) (lf 1450129) (lf 1450129)) (lf 4362477613) (lf 972888033719779464) (lf 53332690051105)) (node (node (lf 828750302433935496) (lf 12080685108) (lf 828750302433935496) (lf 828750302433935496)) (lf 136901614297269) (lf 12396644407632502292496) (lf 1071986469458493610)) (node (node (lf 1318945) (lf 16912621692) (lf 1318945) (lf 1318945)) (lf 106115557138605) (lf 189122443157588) (lf 141304224522429)) (node (node (lf 792726454291169416) (lf 1884360) (lf 792726454291169416) (lf 792726454291169416)) (lf 141300197744801) (lf 105180088500219139439820828) (lf 3326223)))) (node (node (node (node (lf 873787397950718084) (lf 3309863) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 837765199746654370) (lf 123159932829786) (lf 837765199746654370) (lf 837765199746654370)) (lf 14161584323) (lf 9298167940976811278492)) (node (node (lf 46732801122323) (lf 3514795) (lf 46732801122323) (lf 46732801122323)) (lf 12148170915) (lf 981897982156300482) (lf 9445746397715736690848)) (node (node (lf 120409073901723) (lf 1105937) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115755) (lf 14698586323) (lf 138554371571884)) (node (node (lf 3422904355) (lf 13423247412) (lf 3422904355) (lf 3422904355)) (lf 69823350956087) (lf 16711885001) (lf 140754603065534))) (node (node (node (lf 1630343) (lf 3408183) (lf 1630343) (lf 1630343)) (node (lf 15906250925) (lf 139653681234026) (lf 15906250925) (lf 15906250925)) (lf 918844288368394372) (lf 69825364451407)) (node (node (lf 47832447049751) (lf 3473779) (lf 47832447049751) (lf 47832447049751)) (lf 99517816152213) (lf 14027432133) (lf 7315677253)) (node (node (lf 14832345243) (lf 14362402902) (lf 14832345243) (lf 14832345243)) (lf 855787295844221082) (lf 12544200349672429617172) (lf 1076488969238724782)) (node (node (lf 99517413531813) (lf 15436529718) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117047) (lf 121510733439179) (lf 1157564758855778496))) (node (node (node (lf 1302663) (lf 3162439) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 127008023109831) (lf 122610245099679)) (node (node (lf 14563860629) (lf 3408255) (lf 14563860629) (lf 14563860629)) (lf 101717107859607) (lf 14966989007) (lf 13355938164705535475754)) (node (node (lf 6375596055) (lf 12215001142) (lf 6375596055) (lf 6375596055)) (lf 68723839311901) (lf 12617969311018801217558) (lf 17181909176)) (node (node (lf 127005875364007) (lf 117660629778496) (lf 127005875364007) (lf 127005875364007)) (lf 1581121) (lf 51133398294605) (lf 3383707))) (node (node (node (lf 1812111379) (lf 3424599) (lf 1812111379) (lf 1812111379)) (lf 106114751783081) (lf 43435877294147) (lf 12986944728738600517712)) (node (node (lf 972878685320429704) (lf 1638405) (lf 972878685320429704) (lf 972878685320429704)) (lf 12416639145) (lf 123709085556937) (lf 893035)) (node (node (lf 10625756950164884652048) (lf 12215189558) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 139101174472861) (lf 14564384981) (lf 140754468700348)) (node (node (lf 1400875) (lf 17047289982) (lf 1400875) (lf 1400875)) (lf 141300197728417) (lf 123709890977949) (lf 3195157))))) (node (node (node (node (node (lf 548899) (lf 3277079) (lf 548899) (lf 548899)) (node (lf 10994520702001000833058) (lf 128657088397396) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595480224) (lf 139103053766813)) (node (node (lf 10134659219) (lf 3391835) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 12175256455500821782594) (lf 141302345490653)) (node (node (lf 50031738707987) (lf 14362386518) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184565) (lf 1728595) (lf 1024109)) (node (node (lf 12953329821) (lf 14362673238) (lf 12953329821) (lf 12953329821)) (lf 9298023808194401697948) (lf 14564384969) (lf 210015244632158))) (node (node (node (lf 1122437) (lf 3309867) (lf 1122437) (lf 1122437)) (node (lf 3288703019) (lf 139652607492186) (lf 3288703019) (lf 3288703019)) (lf 14161633475) (lf 53332690034767)) (node (node (lf 12147925139) (lf 3391851) (lf 12147925139) (lf 12147925139)) (lf 12550824099) (lf 5167996997) (lf 811043)) (node (node (lf 2214830107) (lf 12080701492) (lf 2214830107) (lf 2214830107)) (lf 105016045559987) (lf 14430134419) (lf 8523735119)) (node (node (lf 11476983971) (lf 15436513332) (lf 11476983971) (lf 11476983971)) (lf 69823216705591) (lf 51133398278171) (lf 141304359002337))) (node (node (node (lf 1417361) (lf 3391803) (lf 1417361) (lf 1417361)) (lf 1433647) (lf 47834057990211) (lf 123710025195735)) (node (node (lf 14429642899) (lf 3187075) (lf 14429642899) (lf 14429642899)) (lf 846777897163571348) (lf 15906611405) (lf 131407143526567)) (node (node (lf 14832345237) (lf 1884295) (lf 14832345237) (lf 14832345237)) (lf 35738222026805) (lf 8117540287063797563540) (lf 909361)) (node (node (lf 1368103) (lf 105565599039546) (lf 1368103) (lf 1368103)) (lf 140200551866551) (lf 120410684874907) (lf 3219847))) (node (node (node (lf 1695919) (lf 3244363) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 110514274869385) (lf 9371954918371161194702)) (node (node (lf 10805747849) (lf 57349) (lf 10805747849) (lf 10805747849)) (lf 855785096552431766) (lf 14966972615) (lf 130307900334251)) (node (node (lf 10671579287) (lf 1638545) (lf 10671579287) (lf 10671579287)) (lf 106115557187741) (lf 999917878962176198) (lf 208915598770268)) (node (node (lf 97318121824421) (lf 16644571200) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238511067168) (lf 53332555767885) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3277083) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 119861129461846) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 139103322218701)) (node (node (lf 10403111059) (lf 3342685) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 120410282221763) (lf 141302345474265)) (node (node (lf 102815008792731) (lf 1884293) (lf 102815008792731) (lf 102815008792731)) (lf 12953526441) (lf 5704933395) (lf 8389501005)) (node (node (lf 1335331) (lf 15704850538) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 15101272277) (lf 1720444884026638398))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 7315365933) (lf 138553498501216) (lf 7315365933) (lf 7315365933)) (lf 5704818755) (lf 69825498701911)) (node (node (lf 12147990677) (lf 3408241) (lf 12147990677) (lf 12147990677)) (lf 33538661834789) (lf 6241755205) (lf 15504007363)) (node (node (lf 2214830101) (lf 12885426183) (lf 2214830101) (lf 2214830101)) (lf 103916399648923) (lf 1744981) (lf 140203773485287)) (node (node (lf 8338730055520019054755) (lf 102266795671606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216672799) (lf 12765570287955625001034) (lf 141304358772929))) (node (node (node (lf 1679533) (lf 3375425) (lf 1679533) (lf 1679533)) (lf 3154468903) (lf 127007083520195) (lf 123710025162959)) (node (node (lf 100615985488019) (lf 3416479) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 5302214727) (lf 130857387704486)) (node (node (lf 2214846491) (lf 16912449543) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 990910679573102740) (lf 679987)) (node (node (lf 127004935774371) (lf 123157785346106) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833759) (lf 990912328639266970) (lf 3326211))) (node (node (node (lf 663569) (lf 3375445) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 972891882211819716) (lf 9371954918370892693662)) (node (node (lf 14563844233) (lf 1187973) (lf 14563844233) (lf 14563844233)) (lf 106115288719541) (lf 1712209) (lf 129207851638955)) (node (node (lf 14966579351) (lf 15704662122) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 999917328870719638) (lf 1711436585126035516)) (node (node (lf 101716168319113) (lf 14362935382) (lf 101716168319113) (lf 101716168319113)) (lf 106115691389105) (lf 68725987057693) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 129204361715875) (lf 16644751446) (lf 129204361715875) (lf 129204361715875)) (lf 97322144410151951708749891) (lf 9298167940976811344076)) (node (node (lf 14161240211) (lf 3408225) (lf 14161240211) (lf 14161240211)) (lf 3959840803) (lf 129206509461699) (lf 8302034753247350751392)) (node (node (lf 120409073885339) (lf 16912523388) (lf 120409073885339) (lf 120409073885339)) (lf 9150449853405433594024) (lf 6107586627) (lf 138554371817676)) (node (node (lf 2886000675) (lf 100067638165556) (lf 2886000675) (lf 2886000675)) (lf 69823350956091) (lf 136904298930377) (lf 141304358756543))) (node (node (node (lf 1122439) (lf 3506485) (lf 1122439) (lf 1122439)) (node (lf 15906218155) (lf 16913318012) (lf 15906218155) (lf 15906218155)) (lf 117111478853827) (lf 52232909938767)) (node (node (lf 7822230220957683957892) (lf 3359091) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782356) (lf 13758980293) (lf 1053968771877191842)) (node (node (lf 6241624093) (lf 14227767303) (lf 6241624093) (lf 6241624093)) (lf 105015911211163) (lf 12544200349672429731860) (lf 140203773485231)) (node (node (lf 95119098552483) (lf 117659958689846) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117051) (lf 12765570287405265141786) (lf 141303956119745))) (node (node (node (lf 1302673) (lf 3547567) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 118211393151171) (lf 140202833862815)) (node (node (lf 10805764245) (lf 3539325) (lf 10805764245) (lf 10805764245)) (lf 11437233557518980268054) (lf 7449862223) (lf 1925227)) (node (node (lf 2080595991) (lf 1376273) (lf 2080595991) (lf 2080595991)) (lf 35738221977629) (lf 12617996333166656897094) (lf 1728691)) (node (node (lf 100617059360931) (lf 139650460008506) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588751483038) (lf 53332555817037) (lf 3482023))) (node (node (node (lf 1712273) (lf 3539285) (lf 1712273) (lf 1712273)) (lf 11215908654132681342992) (lf 972891882211819656) (lf 53332689952801)) (node (node (lf 972865490509791368) (lf 12214902838) (lf 972865490509791368) (lf 972865490509791368)) (lf 106115288719529) (lf 114912858317001) (lf 1062978719843958954)) (node (node (lf 53330676293663) (lf 17046683665) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138589) (lf 123709622509781) (lf 139104127525053)) (node (node (lf 828755251310133384) (lf 15705112682) (lf 828755251310133384) (lf 828755251310133384)) (lf 141300197728441) (lf 123709890978005) (lf 3358995)))) (node (node (node (node (lf 1089541) (lf 3162411) (lf 1089541) (lf 1089541)) (node (lf 1053937981860438178) (lf 15436824666) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235326147) (lf 9298154428528259072156)) (node (node (lf 46732801187861) (lf 3391845) (lf 46732801187861) (lf 46732801187861)) (lf 12148170899) (lf 1053955576194228418) (lf 9445746396616225063072)) (node (node (lf 120409073868947) (lf 1187975) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051498) (lf 14295916739) (lf 1957999)) (node (node (lf 6644129827) (lf 116560312827956) (lf 6644129827) (lf 6644129827)) (lf 69823350956079) (lf 1794139) (lf 140754602934462))) (node (node (node (lf 13490266249) (lf 3424567) (lf 13490266249) (lf 13490266249)) (node (lf 12684992677) (lf 16913465468) (lf 12684992677) (lf 12684992677)) (lf 954873085387358340) (lf 69825364451359)) (node (node (lf 10256632915856606773254) (lf 3506547) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 103916265447589) (lf 14832771277) (lf 7315677221)) (node (node (lf 10805813397) (lf 14630469639) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 119311307530389) (lf 1144045712696787118)) (node (node (lf 774711505958748292) (lf 128655075131446) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200686117039) (lf 121510733439131) (lf 1157563659344150720))) (node (node (node (lf 1433735) (lf 3227975) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 7896134315035445444742) (lf 140202699612367)) (node (node (lf 14563942551) (lf 3441023) (lf 14563942551) (lf 14563942551)) (lf 105015642742935) (lf 16040730831) (lf 13355938164705535279146)) (node (node (lf 10805829787) (lf 12482723857) (lf 10805829787) (lf 10805829787)) (lf 68723570810925) (lf 12617996333166656798742) (lf 140754200232120)) (node (node (lf 6715398561535624495238) (lf 119859653066816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356260897) (lf 68725718605909) (lf 3178765))) (node (node (node (lf 3422724115) (lf 3490135) (lf 3422724115) (lf 3422724115)) (lf 106114751766697) (lf 50033081294923) (lf 106389051217826615441096736)) (node (node (lf 972878685320413320) (lf 1638533) (lf 972878685320413320) (lf 972878685320413320)) (lf 136901614297257) (lf 941365585509941392) (lf 8389501035)) (node (node (lf 10805829789) (lf 12483625018) (lf 10805829789) (lf 10805829789)) (lf 139100905971885) (lf 123709622509769) (lf 1153060608667254972)) (node (node (lf 32438747504683) (lf 117661971955796) (lf 32438747504683) (lf 32438747504683)) (lf 141300197630113) (lf 121510733455565) (lf 3227925))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162395) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10994736874783114616866) (lf 16644735060) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933327044768) (lf 123709890928845)) (node (node (lf 10403094675) (lf 3440987) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 12175328513094859710530) (lf 123710025179345)) (node (node (lf 10404224882845128286226) (lf 15033171973) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416622761) (lf 5839167571) (lf 893005)) (node (node (lf 15100813469) (lf 14631108698) (lf 15100813469) (lf 15100813469)) (lf 9298023808194401632412) (lf 16711885015) (lf 210015244632126))) (node (node (node (lf 1220741) (lf 3457327) (lf 1220741) (lf 1220741)) (node (lf 3020251173) (lf 15436873824) (lf 3020251173) (lf 3020251173)) (lf 15235375299) (lf 69825498701915)) (node (node (lf 14295408787) (lf 3441003) (lf 14295408787) (lf 14295408787)) (lf 12550824083) (lf 6241755211) (lf 7181459523)) (node (node (lf 1946378261) (lf 12214255623) (lf 1946378261) (lf 1946378261)) (lf 105016045559979) (lf 14698569923) (lf 8523735087)) (node (node (lf 12013854883) (lf 128654940913716) (lf 12013854883) (lf 12013854883)) (lf 69823216705583) (lf 52232909905995) (lf 141304359002305))) (node (node (node (lf 1679505) (lf 3440955) (lf 1679505) (lf 1679505)) (lf 3288719403) (lf 1468216364241534982) (lf 123710025195727)) (node (node (lf 12282224791) (lf 3219847) (lf 12282224791) (lf 12282224791)) (lf 828761849185206420) (lf 8707854109071898132676) (lf 127008828350631)) (node (node (lf 14832607389) (lf 15704580202) (lf 14832607389) (lf 14832607389)) (lf 35738222026797) (lf 990910679573217428) (lf 1657385143260282928)) (node (node (lf 1324083581831888902) (lf 13423296570) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 140200551866543) (lf 999920078253867210) (lf 3227907))) (node (node (node (lf 927837191354318982) (lf 3342667) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 114912455614601) (lf 8265145767599913156766)) (node (node (lf 12416458901) (lf 1105925) (lf 12416458901) (lf 12416458901)) (lf 855784546461073558) (lf 16040714439) (lf 130307900137643)) (node (node (lf 12819095707) (lf 14362484822) (lf 12819095707) (lf 12819095707)) (lf 139101174472891) (lf 999917878962176150) (lf 208915598770236)) (node (node (lf 92919941079177) (lf 138551351017536) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421881) (lf 68725987057749) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3178785) (lf 1204359) (lf 1204359)) (node (lf 129204227498147) (lf 123159664394326) (lf 129204227498147) (lf 129204227498147)) (lf 5033746499) (lf 139103322218653)) (node (node (lf 12013723795) (lf 3318163) (lf 12013723795) (lf 12013723795)) (lf 3959873587) (lf 129206375243971) (lf 141302345474257)) (node (node (lf 120407194837147) (lf 15704563818) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184553) (lf 6107619411) (lf 8389500973)) (node (node (lf 2617548835) (lf 2031784) (lf 2617548835) (lf 2617548835)) (lf 35738356244535) (lf 136903762026697) (lf 1720444884026638398))) (node (node (node (lf 188423) (lf 3391797) (lf 188423) (lf 188423)) (node (lf 11879686315) (lf 139653010145376) (lf 11879686315) (lf 11879686315)) (lf 5704884293) (lf 53332690001951)) (node (node (lf 14295474325) (lf 3441009) (lf 14295474325) (lf 14295474325)) (lf 33538930286629) (lf 7315628109) (lf 15504007331)) (node (node (lf 4093911069) (lf 12886007872) (lf 4093911069) (lf 4093911069)) (lf 103916399583387) (lf 51132995625029) (lf 131407411994831)) (node (node (lf 1351717) (lf 105565330604086) (lf 1351717) (lf 1351717)) (lf 106115691405495) (lf 12765570287955625000986) (lf 141304224751841))) (node (node (node (lf 918828892453732484) (lf 3408193) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468971) (lf 118211393167559) (lf 140202833862871)) (node (node (lf 118209782145171) (lf 3441021) (lf 118209782145171) (lf 118209782145171)) (lf 34638441930775) (lf 7449731147) (lf 127008761233574)) (node (node (lf 2214846487) (lf 16912539772) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 1761367) (lf 203416228479026)) (node (node (lf 100617059377319) (lf 128655343566906) (lf 100617059377319) (lf 100617059377319)) (lf 7084410014100092207262) (lf 999919527894007962) (lf 3350935))) (node (node (node (lf 1187977) (lf 3391829) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 7969930299079227113608) (lf 9371950412022486253726)) (node (node (lf 14564139157) (lf 1376261) (lf 14564139157) (lf 14564139157)) (lf 101717107974313) (lf 6510223439) (lf 1071986469458690250)) (node (node (lf 14966841503) (lf 2031633) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 1777753) (lf 141304224653533)) (node (node (lf 6789194545579406164104) (lf 14631370842) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744825) (lf 68725718556749) (lf 3260687)))) (node (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 138552827412566) (lf 129205167055019) (lf 129205167055019)) (lf 13356277955) (lf 8265136760400524181660)) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 129207314800843) (lf 9445746397716005191840)) (node (node (lf 102815008776339) (lf 17046683653) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 6107586579) (lf 138554371817644)) (node (node (lf 3422871587) (lf 102266661453876) (lf 3422871587) (lf 3422871587)) (lf 35738356211759) (lf 15101272265) (lf 140203773386943))) (node (node (node (lf 1237127) (lf 3522869) (lf 1237127) (lf 1237127)) (node (lf 11879686309) (lf 16644915306) (lf 11879686309) (lf 11879686309)) (lf 117111747289283) (lf 69825364451415)) (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (lf 11363446580124630417428) (lf 14832738507) (lf 811077)) (node (node (lf 10537361557) (lf 14228185172) (lf 10537361557) (lf 10537361557)) (lf 102816351084699) (lf 12544182333624451366932) (lf 140203773452495)) (node (node (lf 99517145063587) (lf 119858981978166) (lf 99517145063587) (lf 99517145063587)) (lf 106115691372719) (lf 122610379350219) (lf 1157564759124410592))) (node (node (node (lf 1433745) (lf 3391811) (lf 1433745) (lf 1433745)) (lf 91277957943850287122169894) (lf 127007486173379) (lf 122610245099727)) (node (node (lf 10134659209) (lf 3359103) (lf 10134659209) (lf 10134659209)) (lf 11437260579116744491030) (lf 14027448523) (lf 61030076801099)) (node (node (lf 4228112411) (lf 1376401) (lf 4228112411) (lf 4228112411)) (lf 68723839311925) (lf 103366625961301253300994070) (lf 15168323762)) (node (node (lf 127005338427555) (lf 13423345728) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588483047582) (lf 68725987057755) (lf 3514795))) (node (node (node (lf 1204243) (lf 3359063) (lf 1204243) (lf 1204243)) (lf 97318524526761) (lf 972891882211803272) (lf 53332555800609)) (node (node (lf 972878685320429716) (lf 12885426181) (lf 972878685320429716) (lf 972878685320429716)) (lf 12953526455) (lf 123709085573325) (lf 1071985919098699946)) (node (node (lf 53330676293661) (lf 17046839422) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472885) (lf 119311441764553) (lf 140754468831452)) (node (node (lf 828759099802173576) (lf 2031816) (lf 828759099802173576) (lf 828759099802173576)) (lf 106115557105825) (lf 123709890977997) (lf 3391763)))) (node (node (node (node (lf 172037) (lf 3195179) (lf 172037) (lf 172037)) (node (lf 1053944578930204834) (lf 128657491050586) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624729795) (lf 9298167940976408625308)) (node (node (lf 10182836931262867980292) (lf 3424613) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12550856883) (lf 1053962173398221003) (lf 1859683)) (node (node (lf 837756402579759250) (lf 1376263) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051482) (lf 14295916691) (lf 8523735147)) (node (node (lf 11208532131) (lf 117659824472116) (lf 11208532131) (lf 11208532131)) (lf 69823350956063) (lf 52233044189259) (lf 1153061708313116862))) (node (node (node (lf 7379454313395251101828) (lf 3506487) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906218149) (lf 17047683198) (lf 15906218149) (lf 15906218149)) (lf 954875284410613892) (lf 69825364418639)) (node (node (lf 10256777031044682629126) (lf 3539315) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103916265447573) (lf 15906513101) (lf 6644342821)) (node (node (lf 12684894365) (lf 15033171975) (lf 12684894365) (lf 12684894365)) (lf 846779546229620890) (lf 121510599237829) (lf 1144045712428351662)) (node (node (lf 810740302977712260) (lf 16644489270) (lf 810740302977712260) (lf 810740302977712260)) (lf 140200686117023) (lf 121510733373595) (lf 3162371))) (node (node (node (lf 1695879) (lf 3342663) (lf 1695879) (lf 1695879)) (lf 16040468655) (lf 8486466157489704943750) (lf 140202699612319)) (node (node (lf 12416376969) (lf 3473791) (lf 12416376969) (lf 12416376969)) (lf 855785096552530086) (lf 13893198023) (lf 131407546245347)) (node (node (lf 10805829783) (lf 12483436602) (lf 10805829783) (lf 10805829783)) (lf 68723570810909) (lf 12617996332616565440534) (lf 16711876792)) (node (node (lf 8486322021408760414342) (lf 123158187999296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738222010401) (lf 51133398294557) (lf 3195149))) (node (node (node (lf 1812127763) (lf 3539287) (lf 1812127763) (lf 1812127763)) (lf 797232803100295312) (lf 58829979623499) (lf 12986944728738600517664)) (node (node (lf 1269787) (lf 14227767301) (lf 1269787) (lf 1269787)) (lf 16711622839) (lf 1008921229322190992) (lf 8389501035)) (node (node (lf 106113677910173) (lf 12886278208) (lf 106113677910173) (lf 106113677910173)) (lf 139100905971869) (lf 136904298930391) (lf 139104060407996)) (node (node (lf 58827831877675) (lf 119860995244116) (lf 58827831877675) (lf 58827831877675)) (lf 7121298999747529801888) (lf 139103053766869) (lf 3277077))))) (node (node (node (node (node (lf 1204357) (lf 3195163) (lf 1204357) (lf 1204357)) (node (lf 102816082665643) (lf 138552693194836) (lf 102816082665643) (lf 102816082665643)) (lf 9445602263833815416992) (lf 139103322218709)) (node (node (lf 12013707411) (lf 3490139) (lf 12013707411) (lf 12013707411)) (lf 3959857203) (lf 120410416455883) (lf 141302345490649)) (node (node (lf 10404368998033204142098) (lf 15033475168) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280873) (lf 6107603027) (lf 8389501005)) (node (node (lf 15101075617) (lf 15033761888) (lf 15101075617) (lf 15101075617)) (lf 9298010295745849426076) (lf 123709622493385) (lf 210015244501054))) (node (node (node (lf 1351813) (lf 3211569) (lf 1351813) (lf 1351813)) (node (lf 3288703013) (lf 128657893703776) (lf 3288703013) (lf 3288703013)) (lf 8338874188302428700867) (lf 53332690034719)) (node (node (lf 117108525670547) (lf 3457387) (lf 117108525670547) (lf 117108525670547)) (lf 6863008549520194945170) (lf 7315497035) (lf 7181459491)) (node (node (lf 4093878299) (lf 12214919222) (lf 4093878299) (lf 4093878299)) (lf 105016045559963) (lf 14698569875) (lf 69826438324303)) (node (node (lf 12013887651) (lf 16644472884) (lf 12013887651) (lf 12013887651)) (lf 69823216705567) (lf 52232909905947) (lf 141304358969569))) (node (node (node (lf 1417373) (lf 3522875) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 113812943986883) (lf 140202833862875)) (node (node (lf 14429708439) (lf 3375485) (lf 14429708439) (lf 14429708439)) (lf 846776247694688404) (lf 1695823) (lf 131407143297191)) (node (node (lf 8117414157133615939732) (lf 2031623) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311931) (lf 972894631594852500) (lf 811091)) (node (node (lf 96218610196643) (lf 116560715481146) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 999920078253867162) (lf 3260675))) (node (node (node (lf 270353) (lf 3391821) (lf 270353) (lf 270353)) (lf 16040452263) (lf 119310502125705) (lf 9371954918371161194654)) (node (node (lf 14563942549) (lf 1089543) (lf 14563942549) (lf 14563942549)) (lf 1515577) (lf 16040845519) (lf 131407411962027)) (node (node (lf 14966579355) (lf 15033573472) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 972895731106496662) (lf 208915598639164)) (node (node (lf 97318121824393) (lf 139650862661696) (lf 97318121824393) (lf 97318121824393)) (lf 106115691421857) (lf 53332555767837) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3211553) (lf 1335431) (lf 1335431)) (node (lf 129205167038635) (lf 15436791894) (lf 129205167038635) (lf 129205167038635)) (lf 6644359235) (lf 139103053717709)) (node (node (lf 14161207443) (lf 3342687) (lf 14161207443) (lf 14161207443)) (lf 3691405347) (lf 129207314784459) (lf 141302345474209)) (node (node (lf 102814874558611) (lf 2031621) (lf 102814874558611) (lf 102814874558611)) (lf 16711688377) (lf 5839151171) (lf 139104127639757)) (node (node (lf 2885984291) (lf 16912810108) (lf 2885984291) (lf 2885984291)) (lf 35738356244527) (lf 14564368585) (lf 141304358887647))) (node (node (node (lf 319495) (lf 3424565) (lf 319495) (lf 319495)) (node (lf 11611234469) (lf 15705358442) (lf 11611234469) (lf 11611234469)) (lf 11953868503918561476612) (lf 69825498701903)) (node (node (lf 14295670933) (lf 3457393) (lf 14295670933) (lf 14295670933)) (lf 33538930286613) (lf 100344827939109294114947140) (lf 15772442819)) (node (node (lf 6241394717) (lf 1638407) (lf 6241394717) (lf 6241394717)) (lf 105015911276715) (lf 51133264076821) (lf 131407411994799)) (node (node (lf 3557072931) (lf 13423263798) (lf 3557072931) (lf 3557072931)) (lf 106115691405487) (lf 12765570287955624935450) (lf 141304224751809))) (node (node (node (lf 253959) (lf 3440961) (lf 253959) (lf 253959)) (lf 4228243495) (lf 127007486189767) (lf 123710025162911)) (node (node (lf 118209782210711) (lf 3473789) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579666835947558) (lf 6375989319) (lf 130857387475110)) (node (node (lf 4228128799) (lf 17046683655) (lf 4228128799) (lf 4228128799)) (lf 68723570860061) (lf 52232775720983) (lf 1859795)) (node (node (lf 127005338443943) (lf 16644522042) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751548590) (lf 1810525) (lf 3416479))) (node (node (node (lf 1319057) (lf 3424597) (lf 1319057) (lf 1319057)) (lf 4362477615) (lf 936859236700815496) (lf 1843297)) (node (node (lf 12416458889) (lf 1376389) (lf 12416458889) (lf 12416458889)) (lf 12416639157) (lf 6510223437) (lf 1071986469458690218)) (node (node (lf 8191210140627843104918) (lf 2031761) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 53332287348821) (lf 141304224653501)) (node (node (lf 828759099802173604) (lf 15034024032) (lf 828759099802173604) (lf 828759099802173604)) (lf 141300197744817) (lf 68725718556701) (lf 3293455)))) (node (node (node (node (lf 1597603) (lf 3260711) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 139652339056726) (lf 129205167022243) (lf 129205167022243)) (lf 13624713411) (lf 9298167940976811344028)) (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 129207314768067) (lf 9445746397716005126304)) (node (node (lf 120407194820755) (lf 17046741118) (lf 120407194820755) (lf 120407194820755)) (lf 33539064487979) (lf 14430150867) (lf 130307833036972)) (node (node (lf 6644097059) (lf 105565196386356) (lf 6644097059) (lf 6644097059)) (lf 35738356211743) (lf 16711950553) (lf 140754603065566))) (node (node (node (lf 1368199) (lf 3359031) (lf 1368199) (lf 1368199)) (node (lf 12685025453) (lf 138554169589866) (lf 12685025453) (lf 12685025453)) (lf 117111747322053) (lf 52232909938719)) (node (node (lf 47832446984211) (lf 3424627) (lf 47832446984211) (lf 47832446984211)) (lf 11363464594523139899412) (lf 15906480331) (lf 811045)) (node (node (lf 12684861595) (lf 14362001415) (lf 12684861595) (lf 12684861595)) (lf 855787295844221098) (lf 12544200348022960848916) (lf 140203773452463)) (node (node (lf 99517413499043) (lf 123157516910646) (lf 99517413499043) (lf 99517413499043)) (lf 106115691372703) (lf 122610379350171) (lf 1157564759124213952))) (node (node (node (lf 1695889) (lf 3342661) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 127008023044291) (lf 140202699612375)) (node (node (lf 12416376981) (lf 3383707) (lf 12416376981) (lf 12416376981)) (lf 105015777091751) (lf 14027448519) (lf 13355938164705535475786)) (node (node (lf 6375596059) (lf 12080783412) (lf 6375596059) (lf 6375596059)) (lf 68723839311917) (lf 12617996333166656897046) (lf 17181909208)) (node (node (lf 127005875298467) (lf 116561118134336) (lf 127005875298467) (lf 127005875298467)) (lf 9371806279240076607646) (lf 53332555816989) (lf 3547567))) (node (node (node (lf 1543675923) (lf 3408215) (lf 1543675923) (lf 1543675923)) (lf 106114751783085) (lf 1663051) (lf 53332555735073)) (node (node (lf 972878684649324680) (lf 12885991488) (lf 972878684649324680) (lf 972878684649324680)) (lf 136902151184567) (lf 123709085573321) (lf 1941613)) (node (node (lf 10625612834976808796176) (lf 12080971828) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 139101174472877) (lf 136903762043093) (lf 140754468831420)) (node (node (lf 828759099802157192) (lf 16913072252) (lf 828759099802157192) (lf 828759099802157192)) (lf 141300197728433) (lf 139103322218715) (lf 3178773)))) (node (node (node (node (lf 303109) (lf 3244331) (lf 303109) (lf 303109)) (node (lf 1053944579064422562) (lf 16644784218) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14161600707) (lf 1826911)) (node (node (lf 10182981046450943836164) (lf 3457381) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12282388643) (lf 1053962173263995074) (lf 876643)) (node (node (lf 981871590655615122) (lf 1376391) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584825526706189451290) (lf 14698602707) (lf 7449960527)) (node (node (lf 11476967587) (lf 119858847760436) (lf 11476967587) (lf 11476967587)) (lf 34638576148527) (lf 52233044189211) (lf 140203706269886))) (node (node (node (lf 9887797121271134814212) (lf 3522871) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906349229) (lf 139654889193596) (lf 15906349229) (lf 15906349229)) (lf 954875284611965060) (lf 69825364418591)) (node (node (lf 10671546515) (lf 3252619) (lf 10671546515) (lf 10671546515)) (lf 103915996881045) (lf 14832738501) (lf 1603340847549022244)) (node (node (lf 14832378013) (lf 15033491552) (lf 14832378013) (lf 14832378013)) (lf 855786745484361882) (lf 121510330671253) (lf 7449976913)) (node (node (lf 810742502000967812) (lf 138550679928886) (lf 810742502000967812) (lf 810742502000967812)) (lf 105015911309487) (lf 122610245066907) (lf 3187075))) (node (node (node (lf 1433759) (lf 3162443) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 114912455614661) (lf 140202699579599)) (node (node (lf 14563860617) (lf 3506559) (lf 14563860617) (lf 14563860617)) (lf 855785096552530070) (lf 14966972619) (lf 131407546245323)) (node (node (lf 12819112095) (lf 12886089792) (lf 12819112095) (lf 12819112095)) (lf 106115557187765) (lf 122610110881991) (lf 140754200232120)) (node (node (lf 8486322024707362447494) (lf 15436611648) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 11806208975238779568176) (lf 68725718605901) (lf 3244301))) (node (node (node (lf 3422740499) (lf 3211609) (lf 3422740499) (lf 3422740499)) (lf 864788446912544912) (lf 58829979639883) (lf 12986944728738332016672)) (node (node (lf 50031738724379) (lf 14228168788) (lf 50031738724379) (lf 50031738724379)) (lf 106115288703145) (lf 1008921229322158224) (lf 68726792478797)) (node (node (lf 12953329823) (lf 1638568) (lf 12953329823) (lf 12953329823)) (lf 7084401006900703232156) (lf 15101272279) (lf 2089087)) (node (node (lf 58827831894059) (lf 123159530176596) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595545776) (lf 121510733455517) (lf 3211543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2814509856f1451 0x290e05785469483 0x1b32522c1b50589 0x29262288a4783a2) (w 0x1b32525c0c90acd 0xbe407c4a4d8396 0x106c20b86ec949f 0x294e3e888cc94a3)) (q (w 0x1f0c52ac7e900a1 0x1f0446287e894af 0x109a52cc00500a2 0x29762238a5b8922) (w 0x1d9252fc4510ac5 0x298e3818a6186aa 0x291a532c3a30f09 0xd7c19c4a478ea2))) (q (q (w 0x196c2e24a67852e 0x1c3c0264a69892a 0x1e843cc4a6b8e22 0x29be39b8a3094db) (w 0x20da538c7a10f2d 0x230c3ed4a7391ae 0x1453ac03f0f7a 0x1abc24b86f294ef)) (q (w 0x1ef63de800494f3 0x29ee01f87c30fb9 0x12dc0264a7d8fd2 0x29fe37786f5047e) (w 0x132540c36f14d5 0x6c453a4a838c02 0x1f644354a75800a 0x2643e08004950b)))) (q (q (q (w 0x1aa43aa4a878f86 0x1f3c41682b29513 0x2a2e26186ec8f9f 0x227a542ca8510e9) (w 0x46c2e347d38fa6 0xce40b685c6913f 0x2a3e28e8754951b 0x171a548c2070675)) (q (w 0x1dd2549c7530656 0xbf416e4a95896e 0x2a6625b85ca952f 0x19254dc211067d) (w 0x235c4504a9d84d2 0x1b5a550c8c7153f 0x1b62551c69f0dfa 0x1bd2552c69f0df2))) (q (q (w 0x13940324aa7842e 0x139454e4aa98e6e 0x2aae1228202953b 0x2ab628b85770ac9) (w 0x1f0c3e086a10009 0x2a5625a8a948f87 0x1c263838709007d 0x186425a84c30de5)) (q (w 0xd2c1584aaf828a 0x22a44104ab1850e 0xbc417048219016 0x141c47e4ab3852a) (w 0x145c2ba8566956b 0x216e45f885a956f 0x236a55cc4510d99 0x2af643c8abb9182))))) (q (q (q (q (w 0x1d6a55bc451156d 0x7415a4abf85ee 0x1e943ba4ac1803e 0x21063ec88409587) (w 0x2b163d782f70eb1 0x1d9a40ac8bf1029 0x195c2b54ac78baa 0x2b2e46b88d49593)) (q (w 0x21b2566c3070eb9 0x22644194acf9196 0x21c2568c8711067 0xbb417047d58faa) (w 0xddc0264ad3852a 0x20d63eb883495ab 0x1d6256bc5f30b8d 0x23543c24ad98f5e))) (q (q (w 0x146456b4adb8fb2 0x2b7638d86ca95af 0x159256fc6590ad5 0x2b8628b85730c9a) (w 0x1e1a571c61f0ac9 0xecc5334ae58c4a 0x2ba62c0875695cf 0x1d62575c5170acd)) (q (w 0x15dc3ab4aed8606 0x2bc6178875c95df 0x2322579c7b30ead 0x179429c4af59196) (w 0x2bde18687588a73 0x173257cc4350a81 0x1d9a57dc655092a 0xbc416f4afd868e)))) (q (q (q (w 0x141429a4aff852a 0xb7a580c021003a 0xdac19c4b03853a 0x2c1e3918782960b) (w 0x2c262a984d10f05 0x1d72585c4970b95 0x23144034b0d8b1a 0x14408387e9100f)) (q (w 0x2c4614b8338961f 0x2c4e3c384d30f09 0x201258ac16d07a9 0x98419e48059186) (w 0x235c4254b1787aa 0x10dc2a04837906e 0x2c6e22885689633 0x226a55dcabb0f09))) (q (q (w 0x232c416489b9196 0x2c76178875a905b 0x2b4a58fc26500c9 0x11443644ad383a2) (w 0x2c8e39a87969643 0x18ac3c34b258cbe 0xa741e18338964f 0x2cae0e886ca9653)) (q (w 0xeb45814b2d8d52 0x2cbe529886e9607 0x1d9c529ca53105d 0x2cce2b687569663) (w 0x1de259ac2fb0eb9 0x46c19f4b3786ea 0x2cee38187629673 0x21b643688cb1125)))))) (q (q (q (q (q (w 0x1bba59ec11b0b99 0x18842d64b3f8ea2 0xd2c18e4b418a1a 0x1443e687f09687) (w 0xb023f8c88f0f9b 0x14e2447c29706be 0x1d9229cc021003a 0x13d42624b458e06)) (q (w 0x2d1e307877c89eb 0xc245a4c5850eb9 0x2d36184875c9697 0x21d25a7c59911f1) (w 0x2a142a94b5191ae 0x21e64608878950b 0x2c9c5a9cabd0aa5 0x2d5e1cc878696ab))) (q (q (w 0x23b25acc355158d 0x18ac5ab4b5b8622 0x2d3c5ad875c96bb 0x16143ab4b4f921e) (w 0x2d7e56588c696b7 0x1aa43644b618ec6 0x2d96184875896c7 0xb3a5b3c3a3164d)) (q (w 0x1b2c1c68b698386 0x2db622086d096d7 0x2a225b7c1d705c1 0x11342b44b71852e) (w 0xb825bac64b16e7 0x15e45754b778392 0x2de622786c895d7 0x3e25bdc3750585)))) (q (q (q (w 0x1e6a5bec30b030e 0x16943a64b7f8772 0x1f6445088b30dae 0x2a0a3b4c769118e) (w 0x180c08e48a18c06 0x17342e2856b0116 0xde43bc4a838a3e 0x2e0e25f843c9703)) (q (w 0x1e5c3cd83bd1539 0x2e1e54a8498970b 0x28c45c4c45113e9 0x2e3617982dc9717) (w 0x1b325c7c1d50d95 0xde456a4b9183aa 0x2e4e0e881f495ab 0x23545324b9585e6))) (q (q (w 0x2e5e3b388c70fb2 0xe025ccc5190b8d 0x10f21c0c383008e 0x217a1c1c4170966) (w 0xe4c3c4485f9186 0x120423e8a768f13 0x16b42d580ff0206 0x2bea5cdc1fd0402)) (q (w 0xd543b34afb8a3e 0x2e7e37e8762973b 0x1f723dec7bf0f79 0x16644b147bf94ae) (w 0x1f6c01f4a5792de 0x2e861a183e08fb7 0x1425d1c28505a1 0x23143e04a7d94fa))))) (q (q (q (q (w 0x2e9600288130f83 0x2aee1678abb1075 0x1d925d3c3410581 0x143c3de4ba98dfa) (w 0xbc414a82c09757 0x2ebe14682d0975b 0x1d625d8c31112a9 0x18ac3c14bb38f42)) (q (w 0x1f5e3eb8850976b 0x2b92428c6b30ea9 0x126c2e64ae58726 0x2ee62fb8778976f) (w 0x1b425ddc1d70d99 0x14142994bbd83ae 0x2f061838758977f 0x4725e1c2fb05c1))) (q (q (w 0x1c743c14bc58a4e 0x2f263108678978f 0x25ba5e5c5050a61 0x246c04180d1163a) (w 0xc2407d4b1d80a6 0x1bc0368b1d12de 0x2f365d880fa963b 0x14c48d80d10106)) (q (w 0x3ea5e7c06f00da 0x2f3c06082fd0166 0x1bc036804111d6 0x25bc3418b1d963a) (w 0x25bc3d08b1c979f 0x1045e7866b0c3a 0x2c7602b8053008a 0x1d5a542ca85177d)))) (q (q (q (w 0x2ec407c4bcf8d06 0x25bc0368b1d00de 0x21dc46588b4963b 0x4c00a86b29763) (w 0x2c7652b8b1c8d67 0x1bb25e8c0c901f1 0x1f542984bd38d52 0x230441d4bd591be)) (q (w 0xb3c5ebc8db1077 0x1d725ecc39916ae 0x16042394bdb8b02 0x25a4039806d08a2) (w 0x2c7658e896312de 0x19f25eec6e7067d 0x3f42d643db87b6 0x2f8614282b097bf))) (q (q (w 0x18644b787a115dd 0x193402080450cae 0x181c3344045963a 0x2c7402b80530bfa) (w 0x1d9c57a889297c7 0x2a244b44be58cfa 0x257414e8bc712d6 0x1f6446a87870726)) (q (w 0x255c1aa8767118e 0x173c17b82f112be 0x2f8c4b885170c3e 0x2f9e58e804512ea) (w 0x1bd41c383290ea9 0x25ac4b483fd0d52 0x1e1c5e3871b0716 0x1bc02180410f06))))))) (q (q (q (q (q (q (w 0x2f9c3ae404180e2 0x10e4b78b1d0aee 0xe1e3b18b5f0f05 0x3ea5f3cb5f0ecd) (w 0x2c444ae4be9815e 0xd041aa834712ae 0x23543ec88c70ece 0x14c4af83d516ae)) (q (w 0x2fae4ac897500aa 0xe2c1d18a6712b9 0x1f6446a87870082 0x25c43818763118e) (w 0x2a9c0ed404192ea 0x25a44ae86a90d96 0x2f1c38d83a312d6 0x15448d87830f0e))) (q (q (w 0x231c59d405592b2 0x15446ac8d50fb2 0x25c45f58041061a 0x16dc4b7895912ea) (w 0x14c34186690b6a 0x145c30f85cf00ae 0x10c0228be3163a 0x2c74577896e8083)) (q (w 0x17cc33640418082 0x2c7402b80530cd6 0x181c33240438082 0x2c7402b80530bfa) (w 0xd2c3b340458082 0x1d6c2c6896280a7 0x25bc3d48b1d061e 0x2d42ad40438086)))) (q (q (q (w 0x163423980f30882 0x20bc159809712c6 0x23343ec87d110ea 0xa141748767118e) (w 0x1bc036895706aa 0x1564af897100e6 0x1b4184859117d1 0x15602a805780de)) (q (w 0x20bc15980971799 0xba43b388cd0fa2 0x15c4ab8355050a 0x1bc03680550ada) (w 0x1044b2861f0b9e 0x2c744b7804512e2 0x1d72020c04312be 0x1162c6804385fa))) (q (q (w 0x25644b78b1d12c6 0xcd42e640418082 0x1563a9849714f2 0x15e00a811b176d) (w 0x225a336c51714bd 0x1e945bf47d19132 0x1fae3f580508fb3 0x14a600980170a51)) (q (w 0xaca43ac3930f09 0x158a419c8711066 0xa6c3aa48718a2e 0x22be45888ae912f) (w 0x1e124aec4410aa5 0x72c365495f8e36 0x259606b854692c7 0xce24b4c2a70ea9))))) (q (q (q (q (w 0xc2c1fe496b8116 0x246048811c92e3 0x25d600a808b176d 0xb4241fc853107d) (w 0x1592577c8cd1076 0x15d43364b1d8192 0x2e741748aee8cdb 0x1e843ab4b7f850a)) (q (w 0x2f36188897e976f 0x21ec44c88df0f05 0x2276460889c97c7 0x1e5a5f4c29d0ea9) (w 0x23044374beb8e56 0x1d8c597853090df 0x2a5e0eb8a9697db 0xac25f7c3c305c9))) (q (q (w 0x22a44014bf1850e 0x200e02880bb0fda 0x1e7c3cb83b30f75 0x94014854897e7) (w 0x1d345d8855297eb 0x2fde20b849a9763 0x172a3f3c8c30fcd 0x108c24d4bf9826e)) (q (w 0x25a25fdc5c70b92 0x15aa5fec015002e 0x25240324bff82d2 0x145c2bb85449803) (w 0xa1c14289aa9807 0x301e1888758980b 0x2c7a604c3cb0f35 0x22d43a64b1f806e)))) (q (q (q (w 0x302e1c682ce916b 0xd1c4f04c0d851a 0x31416f4c0f939a 0x15bc5e54c11876e) (w 0x124025837e9827 0xfcc1f482dc982b 0x30660f58474982f 0x306e305860d0099)) (q (w 0x3076308860f0099 0x2eea60fc3c11539 0x18fc3c34bbb8d5a 0x19f2611c3ab1843) (w 0x22542f58767025a 0x17c1e74c25919a 0x5b455643cf87a2 0x2a5402643d182d2))) (q (q (w 0x309e2e2823f026e 0x14642fe87791732 0x12402387169853 0x30b60eb82e49857) (w 0x1e14617c3931359 0xe8c18e4c3194ca 0x74416e4c33851a 0x21664618858986b)) (q (w 0x1c4e389804b0e29 0xcfc19b813714fd 0x30de28689fc8e2b 0x1d7a61cc493084d) (w 0x147c3aa4c3b8f66 0x30fe32b879e987b 0xac24b5c2a512d5 0x85c19b4c41835a)))))) (q (q (q (q (q (w 0x31160d681f69887 0x1d72623c4f90d25 0xec23a4c498b32 0x31362ea87629897) (w 0x313e01d859901f1 0x31460d281a3066d 0x6fa629c03b01e1 0x16643af4c55833e)) (q (w 0x316637c8a0298af 0x310262dc3650eed 0x85419b4c418682 0x317e2288b6298bb) (w 0x1259fcb3f066d 0x16143af47c18f82 0x2f1c5af8b9e98c3 0x319657a887698c7))) (q (q (w 0x2d12633c5d513f9 0x154a464c8cb1192 0x31ae31a8c698a1a 0x1f8e01f888d0fc5) (w 0x1e1a384c7bf0e11 0x31be1d58c6d8c62 0x9461298251059d 0xd741ad85e9007d)) (q (w 0x1d9a638c7650ec6 0x1e6a639c5eb06ba 0x8cc10d4c758c9a 0x31bc639870898ef) (w 0x1f9e3f380508e13 0x1c2463787bf18e1 0xcda384c7230e4a 0x59c19c47bf841e)))) (q (q (q (w 0x31ee09c833898f3 0xfa63ec03b03e9 0x1f7463887010dfe 0x1c9c02887e9118a) (w 0xc3462446ff98e6 0x232c451470193d2 0x1c063808a048fbb 0x1b323f4c8c1105d)) (q (w 0xec07d482f8882 0x229e45888a69147 0x1bb2638c6a90da1 0x31fe24a86a90e5a) (w 0x3e2640c4590da1 0x12c1c44c838076 0x321e0a2861d190b 0x9fa644c29d1869))) (q (q (w 0x6e410d4c8b845a 0xa41c14c8d836a 0x2fde2598bf68707 0x6ea0dec0270379) (w 0x9c0df41bb804e 0x10fe014843e837f 0x10f221cc0290871 0xdc0f0443d8052)) (q (w 0x77601b81dc83c3 0x702037c06f0311 0x1c413f4189804e 0x34601a80d08383) (w 0x77a0edc03703b5 0xe454e41df806e 0x2a761118aaa84ff 0x9f2140c0710501))))) (q (q (q (q (w 0x94059427d80e2 0x2ce03984fa804b 0x140227dc07309f9 0xcc01e44fd80e6) (w 0x10ee014843a807b 0x117222dc03908b5 0x1cc27f445d8072 0xa60148b8280e7)) (q (w 0x223a038c0711915 0x1ebc62d44ff8606 0x2aae1178c548a03 0x293204ec01d0139) (w 0x1ac2784b838d5a 0x10be010842e89e3 0x712222c0310889 0xb405d41c5805e))) (q (q (w 0x9ce03482728177 0x5e204fc01d013d 0x19c0bb417980ce 0x2f601680bc82ef) (w 0x2e42554c0391551 0xa5c5824b918d5a 0x304617a8c10960b 0x30b2627c311189d)) (q (w 0xe460f4c2d853e 0x31561888c56983f 0x15a5c2c0391709 0x149c4ba40578a4e) (w 0x2a9e3588aa692eb 0x123e2c7c50009 0x1f2400247c78f8e 0x163e580048f93)))) (q (q (q (w 0xfa3e5c7e1007d 0x1f9401f47df8fbe 0x1f863f68050807f 0x202028c7ef00a1) (w 0x1fd404047e58fe6 0x95641282548103 0x12ba209c8550825 0x22e43a644af90ce)) (q (w 0x1fbe459874c8fdb 0x1d323f9c8b70e99 0x22f43a647f59176 0x95645882548e9b) (w 0x221a412c89910f5 0x214c42348559132 0x214e46b8880908f 0x1fba3f2c8d70fc9))) (q (q (w 0x232c42147ef91ae 0x219e46588829087 0x104a040c8cb0101 0x232c25744139196) (w 0x21ee46588b4895f 0x206a3f9c8c10fe5 0x23143fc481b9186 0x2076462881c8ff3)) (q (w 0x1fea430c8c510c1 0x22fc40047fb917e 0x1f1645f87c49003 0x1f1a40bc8a9102d) (w 0x22a43e547c79152 0x1f8645487e08f97 0x1423e4c88d0f91 0x21240024051911a)))))))) (q (q (q (q (q (q (q (w 0xfe424803e800b 0x6201ac0350031 0x239400c405d80ba 0xae01580189093) (w 0x62019c0330031 0xe400c4037806e 0x16602c80188073 0x6202dc05b0031)) (q (w 0x246c00c48819232 0x221e48f80189107 0x62446c9430031 0x24c400c48999246) (w 0x22c64a280189153 0x62459c9510031 0x24fc00c48b59292 0x22e64a68018916f))) (q (q (w 0x6245dc9270031 0x24d400c48bd925a 0x6649c8018917f 0x192006c00d00c9) (w 0x44032400f801e 0xf6011803c8023 0x2aaa032c25700e1 0x6c4244027804e)) (q (w 0xae473802a8037 0x2202011c0230065 0x23ac441403391d2 0x2126477888680e3) (w 0x2262440c90b1119 0x23ec454488391e2 0x223648688b0910f 0x22d244cc9171165)))) (q (q (q (w 0x241c45b48a99222 0x22ce48988b89163 0x22f245ac8f31175 0x23fc45f48b791ee) (w 0x6648180189173 0x22ee37682330de9 0x6ea45ec497084d 0x22fe16282c30476)) (q (w 0x16d42ff88bb0099 0x1bb445d87189183 0xe401b86d09187 0x105c21a88c2918b) (w 0x235e06682de9197 0x10602085fb1181 0x1502460c29b151d 0x1502472c5470286))) (q (q (w 0xf2473c8e50c32 0xa640dd403d80da 0xb02036c2c30592 0x23a614c87550342) (w 0x11b2475c6ab0d91 0x10dc23648ef8866 0x146c357875491e3 0x17402c866a91e7)) (q (w 0x199c030866291ef 0x199e14c87548cc7 0x17c33548ff8d62 0x241e1d187869207) (w 0x242e4e18b571355 0x26ea486c1670239 0x28e2489c907178e 0x241c61749178dfa))))) (q (q (q (q (w 0xe8c4d649198f0e 0x2464485491b8726 0x289c2ea8a1c9217 0x248e271845c923f) (w 0x249e01c80350acd 0x24b627184df084d 0x24c637a88bb0431 0x1b4249ac06309be)) (q (w 0x99c0d5493983aa 0xdcc161493f84c6 0x13b453e49438162 0x85c38a494589de) (w 0x249c21085669293 0x13642718472929b 0x197c330801092a3 0x28a42ea8a1e943b))) (q (q (w 0x2aae10486f0951f 0x288a617c28d059d 0x315e5168a170c42 0x316e312862b1415) (w 0x316c50c86351419 0x201c52a4c5798ae 0x267c310899c98b7 0x12143e288629917)) (q (w 0x178c2168530991f 0x1114002885c9923 0x324e01884cb000b 0x5dc64ac7cb1021) (w 0x2efc04c8004992f 0x1635186a10062 0x241c64cc87b11b1 0x3276187875a9937)))) (q (q (q (w 0x29aa64fc8010fd5 0x32863ba877906f2 0x1d62651c6a31925 0x1f144044ca585fa) (w 0x21ec0828289194f 0x154c2ab8ca302a6 0x32ae62d81049953 0x214c54f8b9b0db1)) (q (w 0x32b6143887a953f 0x16aa657c5990ead 0x32c643385ad1952 0x32ce5358ad50eed) (w 0x32d665086110c1e 0x19fe03580670cfd 0x327265bc58d0ead 0x40c53b4c9d8b22))) (q (q (w 0x27c3e387fc9973 0x32f63fb809e9977 0x24444b78cb51469 0x32fe272845a9223) (w 0xb42660c8d90f05 0x1fec4044cc38746 0x1e40a58107013e 0xacc18e83e10246)) (q (w 0x27bc2b789e88247 0x33160a286148ff7 0x21144428b9b0635 0x332606482de998f) (w 0x2c84273816b0cd1 0x19e2665c66d156e 0x144c43d4ccd89d6 0x14543e24ccf8d4a)))))) (q (q (q (q (q (w 0xbf416889788a2b 0x142c3de4cd185ce 0x211c4704cd38a12 0x335e38e8a6499ab) (w 0x10b408184c9191d 0x1a7c2d685ab0cf2 0x1f4429886a10d46 0x237c43787f310ce)) (q (w 0x174428388db11b2 0x13420b8bf88993 0x15242c684c10872 0x14642fe8bf50a8a) (w 0x2144864bf9847e 0x13454a85cb121b 0x2fd46148bf90282 0x1de43ba823f0a32))) (q (q (w 0x137c5fb4bf58bfa 0x30a6535877697f3 0x328430086031965 0x1dd461385c6991f) (w 0x9345874c278ef2 0xe4c1a18122961f 0x210c46d87e9050e 0x48e47087d711b2)) (q (w 0x13042e5890d0a91 0x24361bc8ad5152a 0x32ce008800d006d 0x316a66cc1610805) (w 0xf7c03c8107048a 0xd0c18e831b0566 0x236c3f482870726 0x23843eb88d91086)))) (q (q (q (w 0x336e04d82b298b7 0x12ba66ec2870692 0x178c23c870509de 0x202c3e287cb0856) (w 0x1e40c781071012 0xc7418d8bf10566 0xa1c1c9834318b6 0x1fa466e88d91086)) (q (w 0x32bc4bf447991b6 0xd0c0b983e08e0b 0x337e282855698b7 0x11e61c984790f0d) (w 0x338628486a50fe5 0xffa5c0c6031701 0x20841024ce3861e 0x1aa43774821820e))) (q (q (w 0x339e2b78bbe99cb 0xb441288c9f0179 0x33a62c18562993f 0x28d2675c0fd0b8d) (w 0x1c144c64ced8d3e 0x75c22c8cb299df 0x160c228856699e3 0x2efa67ac0c919e7)) (q (w 0xe344e048339066 0x141450b4cf793ce 0x1e1c05a8ae299f3 0x2b8e41c88d905a2) (w 0x1f0267dc1a30431 0x289a284c5090a16 0x18ac66f4cfd8e3a 0x1f0e35187c299ff))))) (q (q (q (q (w 0x1de428c890d184d 0x154a486c5fd0eea 0x18f458444d189a2 0x142c04c85329613) (w 0xacc04c81069a03 0x2c72681c28719ba 0xada682c51f0b0a 0x1f42ab4d078136)) (q (w 0xd2c5a24d098a22 0x1dc28885569a17 0x343e00788a89a1b 0x2222688c00f1091) (w 0x1512444c5f10f96 0x1f40834d138b22 0x2d7c3c34d1582a6 0x345e2ea862500a6))) (q (q (w 0x319a68cc13f01f5 0x3c4414c678bca 0x220e4ab800d0022 0x1d924abc51f19e9) (w 0xa346614d1b8e1a 0x34760fc86ee9987 0x2c3a68fc4ad14f5 0xc7418d809902ae)) (q (w 0x1522587c2870566 0x1f844084d21826a 0x7643654d2382ee 0x349e0b385ca9a4b) (w 0x16ca694c45711d5 0x3fc2d64d2b90ce 0x34be35887549a5b 0x13bc64a4d31853e)))) (q (q (q (w 0x19f433c814d02ee 0x32562eb8d2c82ef 0x34b629382a10ea9 0x126a693cd270b89) (w 0x135c27d4d3389ba 0x34de1c987869a6b 0x206c3de8ccf0409 0x10a40dc09f0fee)) (q (w 0x160452f4ccf8b22 0x34ee17e8c489a73 0x154a69ec40f0889 0x11042b78d3f8a0a) (w 0x350e05a8cde9a83 0x2fdc4bc8d311091 0xba420b84df014a 0x172c2e385450a82))) (q (q (w 0x166c28c85fd0246 0x210c18e80fd0a56 0xa1c1a1839311b2 0x89440d41238b22) (w 0x2fc4159824b0326 0x3fc18d82e917b2 0xe4c421831d0206 0x25fa40dc2870686)) (q (w 0x261440d8979008a 0x236c46c87e90246 0xe4c48e88ed0f0e 0x26344c787af12fa) (w 0x472022c52b19de 0x15140b1808b015a 0x17f42bb8aad0b8e 0x18ac4c289830a32))))))) (q (q (q (q (q (q (w 0xc54022861f0c4a 0x340a022c98d131e 0x1ffc40480bb05d2 0x54c0cd87c10f8a) (w 0x342466f87f3081e 0xa1c2b785050aa6 0x48e43c87e90686 0x11e240dc9571311)) (q (w 0x1fa45f88c5b044a 0xc6c47087d711b6 0xe4c3c388d91086 0x1ba23cc2870686) (w 0xf407b80f90276 0x3414064881b0cb2 0x161417382e912f2 0x166c091898308f2))) (q (q (w 0x236c48e88ed12a6 0x2364421831b063a 0xe4c3c382870686 0x3344624412392fa) (w 0x1ffc264856f017a 0x66c4bf84110f82 0x40c08087f30b56 0x48c4c285070ba2)) (q (w 0x210c433831d0636 0x1e1c46d88d91076 0xe4c48e88ed050e 0x48e3d7897d0686) (w 0x337458788e10f09 0xb444168843107e 0x25e405a82e915c6 0x147c2c28d050aca)))) (q (q (q (w 0x18bc31589851306 0x2604091861f0c4a 0x25f41c98343008a 0x263c4a9891d0f5e) (w 0x1164c6828719de 0xc3c091c5910eb9 0x1ae035894488f3 0x132628b851918ad)) (q (w 0x14a40dca530565 0x232446c494594a6 0x25f417b81229193 0x26341d1839312f2) (w 0x294e1a588c892af 0x1c24587caf51071 0xa7c0e2897905aa 0x1d5404688490316))) (q (q (w 0x115c05a88150d52 0x2ab43f5898b1312 0x1c9438e857710e2 0x1e1430f86311306) (w 0x294c3c38b271626 0x24744768953050e 0x255c68b89850a32 0x2572384c045131a)) (q (w 0x350436449578a0a 0x26243548b211306 0x2f1c38d898b12fe 0x34144c1495d8f06) (w 0x187c312862b130a 0x25761d1897912ba 0x26243548b2112fd 0x260c38d871d1316))))) (q (q (q (q (w 0x2b2c4ae8b270f0a 0x14c46688c710f2 0x11438489810bca 0x23243c34045931a) (w 0x1fa415947098696 0x116022898692bb 0x334628c85fd0a89 0x2f266ec5790a89)) (q (w 0x15d42a04cef80ee 0x1a943e24d038a2e 0x11602289909a0b 0x345e20b84b30871) (w 0x346a022c04512ed 0x35c3ae4d41869a 0x297e2bd8a5e9a8b 0x14c26a3c48f0165))) (q (q (w 0xd2468345d98bb2 0xb42ac4349850e 0xddc60d4d078062 0x1e126a4cca11852) (w 0xe961d28d4b8e4a 0x35226a6c69f0fe5 0x1d5a650cca10c1a 0x353e3d98d498b26)) (q (w 0x1512320c7f10c81 0xdfa3f8c5190be6 0x1eb43ab4d51847e 0x1a526aac5971aa7) (w 0x9bc1ef4d57830e 0x356e3ea87f49ab3 0x1144c68d55131d 0x357e42388d29abb)))) (q (q (q (w 0x358646388530b55 0x2a1e67086a7150d 0x211c52a88e10749 0x177c2f0831d14f6) (w 0xa1c0298d410b3e 0x167e31d86390696 0x32722efc2f71875 0x4a444448478f66)) (q (w 0x35042cf831d0e0e 0x2bd442180530eca 0x231a2cfc34b050e 0x165c2ef4adb95b6) (w 0x25e44be898d0bbf 0x81261dc3a30726 0x27a112c18f044a 0x89415b8079024a))) (q (q (w 0x1f8402887fd1046 0x210418d831d02ae 0x342c46688c70fd2 0xe943c28b130e3a) (w 0x19bc384859f11b2 0x23b44a9834b050e 0x1f0c3f9459f923a 0xd2404c81070a0e)) (q (w 0x202c4118225056e 0x55c3f0805114aa 0x1fa4420831b063a 0x1c7468588cd118e) (w 0x1e1c1d287851626 0xd2c143859f14a6 0x30ec48e88ed12a6 0x16b2112c0451aba)))))) (q (q (q (q (q (w 0x4401a43498a0e 0x1d44498459f801e 0x24c601d84708e13 0x30ee0e882fb03e5) (w 0x3576168824f05a5 0x358e32f87350f3d 0x2b461598ad10a65 0x21ea6b2c2f105b9)) (q (w 0x346a6b3c6a30512 0x6bc53a435b86b6 0x1a8c14487f294eb 0x3c00688b08513) (w 0xf0c19b496792ce 0x35ae3a482b09ad3 0xe641428aef14c1 0xce4118833e95df))) (q (q (w 0xb443e788389adb 0x35be119833c8f9f 0x172a6b8c50d0fe5 0x13040264d738226) (w 0x1de43ba836d06de 0x1dd25facbf50bfa 0x35d660e804d0982 0xb446bbc83f0e99)) (q (w 0xdb41b78d749af3 0xdec1be804c9aeb 0x35f605782c29af7 0x21226bfc1650799) (w 0x137c2e54d818622 0x361639687089b07 0x29da6c3c7ef118d 0x1e6a53bc42d0856)))) (q (q (q (w 0x1b2a6c4c3b30f52 0x34d423a4d8b84ca 0x312447d4d3588e2 0x3dc0ae806e91f7) (w 0x165c3ab415d81f6 0x363e31a8b569b1b 0x23ea6c8c5970eb9 0x24003800b1b02)) (q (w 0x3606188875a91f7 0x364e35086a30f79 0x36560b681670675 0x2b3c43d86b90a61) (w 0xb3a35ccaf50ec6 0x8543774d978732 0x1c47d88a89b33 0x1e6a003c00b0012))) (q (q (w 0x9e413540098c8e 0x23ee2c185648017 0x4c60998131177d 0xf84097812b177d) (w 0x1e8c3cb412b8262 0xf8c09683de8263 0x4ce1c88c5a825b 0x120a1c8c35f066d)) (q (w 0xf941634c5b8816 0x165c5794d9b858a 0x367e2f687629b3b 0x16b41c580fd0671) (w 0x15226d0c6250f0e 0x5643c34da38a32 0x2a920acc3ab05a2 0x206c3b24da58e3a))))) (q (q (q (q (w 0x36a62be8d529b4f 0x19026d5c263067d 0x1e12320c7871626 0xe345d04dad8e3a) (w 0xd4c66d4ba185d2 0xe5c05c82d099b7 0xf7a1cbc28505d2 0x18d45ec4daf86aa)) (q (w 0x36ce3d387569b63 0x36d610a83c5067d 0x7126dbc26907a9 0xe346bc4db9902a) (w 0x36ee39588809af3 0xf7a6dec1cf0d9d 0x89e1a882b1044e 0x14ca5d2cba50389))) (q (q (w 0x1d9a6dfc5070bb6 0x142c43d4dc18bb6 0x91c1ef450b8522 0x6540c682b0848f) (w 0x91e12782469b87 0x2132127c5cf0ec5 0x96c0e04dc595ea 0x53c0a887869b8f)) (q (w 0x1cc432d879e829f 0x171427386ec82a3 0x372e28285589b93 0x373628686210aad) (w 0x155a6e7c6350f0d 0x13ac2374dd18c6a 0x37462868dd09ba7 0x35226eac0cf05c9)))) (q (q (q (w 0x18d45e34d498f5a 0x376639587989baf 0x3666354872f1b31 0xb8a4a2c9451561) (w 0x376e1dc8ab185e6 0x377617983ad1911 0x155a650c7b11941 0x29d2267c559099e)) (q (w 0x1daa2acc42d0856 0x1e8c3ba476b86aa 0x377e315867894eb 0xf5a650c0071941) (w 0x50c20082c3052e 0xc0c3d78779027e 0xd402d88a91566 0x1c1be8059006e))) (q (q (w 0x8c0fa806c87af 0x21226f0c007006e 0x378415c8de383da 0x1c4535837d0046) (w 0x1c4402d83d90382 0x212215cc007006e 0x22dc15c8de1860e 0x1c0388a6b07ae)) (q (w 0xb040fa81ba8573 0xf5c0e082b91bc2 0xdf4388805b0046 0x1c01b807114d6) (w 0xb1c18381ba8573 0x36ec38443d78586 0x50c5c383d7052e 0xae43d087791142))))))))) (q (q (q (q (q (q (q (q (w 0xdf4388805b00ba 0x22a4003807114d6 0x1c2609c811e8573 0x1de25c3c3031151) (w 0x101a6ddc375027e 0x36ee1ba8dbb170e 0x130c38b823d1bc5 0x30a401b80230eee)) (q (w 0xdd45c380711b76 0x1c61ba8779000e 0xae411c84c30e2d 0x1c41ba8b370eee) (w 0x1c43d788a880e3 0xae6117821880e3 0x12625c3c2370381 0x163c0794dbb8966))) (q (q (w 0x10dc2c785409bc3 0x379631a87829bc7 0x22026f3c4c10871 0x1d4401b80390d9a) (w 0x4e419d4881800e 0x1c5404de9828a 0x29ae0038a6a9503 0x13253fc00714fd)) (q (w 0x1c450404d800e 0x2b560038ad49143 0x306a38ac0070e29 0x1c60e4c1b800e) (w 0x2536003894c983b 0xe2462c0071189 0x1c4934039800e 0xde0038036924f)))) (q (q (q (w 0xd202ec00700b9 0x1c02c4035800e 0x106003804080b3 0x16a47bc00711ed) (w 0x1c4a4405b800e 0x2436003890c9293 0x33c2659c0071965 0x1c6474cf1800e)) (q (w 0x309e0038c26991f 0x30a265ac0071969 0x1c2cf4c29800e 0x35ee0038d7a8b3f) (w 0x2fd26bac0071ae9 0x9c453e4007800e 0x5d42f3867c97eb 0x13bc2f18dde9bd7))) (q (q (w 0xa1417482ce8bc7 0x37ac4368bbe9bdb 0x2e62436c56f0136 0x35aa6c1c5191b06) (w 0x92452a46bb8d76 0x53e3c28b13029e 0x3c00680111169 0x1ea457b424992b2)) (q (w 0x1cdc1dd879892b3 0x1e6a6f8c7a51bdf 0x112c3664df3877a 0x37de0e786ca9beb) (w 0x37e6535837d0ef1 0x16ac0aa81291955 0xa4c43d41298b66 0x202c3e287c3020a))))) (q (q (q (q (w 0x94c3f087eb14aa 0x13340aa8079024a 0x219c2d583490f0e 0x1f8614b8d7c899b) (w 0x13228ac5130a29 0x1502655c4c3028a 0x237a6fdc5170aee 0xd3c3ed4dfd90aa)) (q (w 0x37fe3b187670e0e 0x22d615182a51169 0x132700c23f0099 0xb04701c36706d2) (w 0x5047004e05852e 0x1bca700c2c50582 0x1be436b4e07842e 0xdac14b83369c13))) (q (q (w 0xde61bc8a6a9c17 0x342706c0af0a89 0x383e07d80f90106 0x1e2a708c1c30d99) (w 0x76a709c3a90e4a 0x32646e74e1598a2 0xc340fa4e178a1a 0x386e20d8de69c33)) (q (w 0x172a70ec41b0871 0x106c21e4e1f8236 0x388e2f28b9e9c43 0xcf25f6c6fb17d9) (w 0x1e8c3bc4e258236 0x38a611483de9c4f 0x1d92715c4970b89 0x149c44f4e2d868e)))) (q (q (q (w 0x2d445658b08913f 0x134626984d09613 0x1d52269c2f31869 0x9bc5fa4e2f8a4a) (w 0x38c62f7876697eb 0x1d72719c2850565 0x18945ab4e358622 0x7d40ce81be9c6f)) (q (w 0x2d8471b4e3983ee 0x15bc67f4e3b8baa 0x359614a8d6499ff 0x1d8a71ec2f11891) (w 0x14142f2855318ca 0x17943b14c658c56 0x39065f387849c7f 0x2cda721c28505a5))) (q (q (w 0xecc3cc4e458f4a 0x163c05788a29c8f 0xe345d74e49860a 0x392e0e482dc975f) (w 0x1bba564c51f1591 0x163c2a24e4d842e 0x39461b5877c9c9f 0x38d2729c19f0375)) (q (w 0x25564aa896f14ae 0x37b24b7c7a91939 0xd2c3b24a578732 0x395622d8a4c993b) (w 0x395e05783050589 0x396614e83c305b9 0x19e272dc62b178d 0x2f8272ec6250baa)))))) (q (q (q (q (q (w 0x397e1aa8be185d2 0xb0a730c5e51825 0x30ba731c341012e 0xd943bc4e658746) (w 0x32ce0078cb29ccf 0x28c258fc955163d 0x2312734c98d03a2 0x25540068011001e)) (q (w 0x22da5bccb791cd7 0x2554007800d0022 0x11c426b8474916f 0xae60cf82b89cdb) (w 0x35a267dc25f19f5 0x1cac6384d69853a 0x381e3588e069cdf 0x253249cc6ad1271))) (q (q (w 0x139c49a494d8e9e 0x328e2088ca2926b 0x3822649c40d1925 0x106c4654e098d3e) (w 0x348e0338d229197 0x892577c2e915dd 0x7c2ac42258552 0x5de33f8176803f)) (q (w 0x32a22acc50d1961 0x12430b467f9a12 0x4d402646138c26 0xa8446b461792aa) (w 0x8963bf822491af 0x32ca33fcd070cfd 0x32c61338ca992aa 0x9fa659c03b03ed)))) (q (q (q (w 0x96c0fa4d0782d2 0x11cc25c843c9ce3 0x344594e7388e2 0x22ce4aa800f0022) (w 0x1e5a73ac7330f31 0x39e632f8e778e62 0xe2273dc3c91ce9 0xec07b4e7d8282)) (q (w 0xb7273fc06f0276 0x5c46274e81839a 0x4e425f861c9d07 0x3a161c185cd0b8a) (w 0x3a1e26a84b109f5 0x171409c84bb0c39 0x7ba744ce870b9a 0x11942624e8b84da))) (q (q (w 0x9407d446588c6 0x176c50c4e8d8186 0x167a633cc6713fe 0x1e5a2cfc955001a) (w 0x3a3e4aa879b1a0e 0x1872748c08b0239 0x4e408e4e93808e 0x25e274ac5cd0b8a)) (q (w 0x361c3b14e9785d2 0x2f2274dc5051d33 0x12d424d4bc98ade 0x265414689929d3b) (w 0x3a861468e989d3f 0x3a8e7168b5f1a6d 0x158a752c56f18c9 0x72c0f94ea78afa))))) (q (q (q (q (w 0x3aae2c285649d53 0x3ab643a8b5f1c59 0x2e32757c59908d5 0x2d7c5ab41cd839a) (w 0x30b402c4eb18ec6 0x2fc02c4eb3822e 0xe8c14682d49d6b 0x3ae60b480949d6f)) (q (w 0xf7a75dc1870d31 0x38b275ec35704e2 0x14145aa4ebf8e06 0x3b06226856296ab) (w 0x1d8a761c15f01e5 0x13743644ec58bb6 0x3a460b18e909d8f 0xb92764c7370f3d))) (q (q (w 0x107424c4ecb819a 0x37e43ba4ecd89ba 0x35ec6144df992aa 0x3b3e4aa86010c06) (w 0x1ac4768c2610431 0x1fe63fc87fe9da7 0x3b4e3768ed30de1 0x1bcc37682630431)) (q (w 0x3b5e2fd85ca9dab 0x255430286090099 0x10f402581be8c13 0x76a76cc0150026) (w 0x1b344758edb84ce 0x5b463c4edd8ea2 0x3b7e09c8e9098f3 0x147c2e68ac90b8a)))) (q (q (q (w 0x1b2a771c4e11dc3 0x255417086cd1a0e 0x25540088d109a0f 0x228424785c89a23) (w 0xdbc1b68327009a 0x29ac3774ee592aa 0x8f41644ee792aa 0x5141c24ee9847e)) (q (w 0x25547014eeb8476 0x1a6425d80b29c07 0x130c2a446998d2a 0x3bbe3a78eed8982) (w 0x3bc63cc8cb105c9 0x197c0078a1d1151 0x32779c9550cc2 0x255477986610cbe))) (q (q (w 0x196c32e8c009de7 0x446874c0192aa 0x8f41634d0f92aa 0x3bde17c8cc89deb) (w 0xd277cc23b037d 0x146c28e82c5036a 0x15e42a34efb8ea6 0x17ec0264efd8a2e)) (q (w 0x1d1277fc9550bfe 0x2f42780c26f049a 0xe43674bd185f2 0x32a40068011001e) (w 0x113c3674f0392aa 0x1c260b287089e0b 0x29aa540c9551501 0x255453f4a6b92aa))))))) (q (q (q (q (q (q (w 0x1364aa804c94ff 0x2aa213fc95504fd 0x25544504aa992aa 0x2b564aa8ad49143) (w 0x1c525c2c9551709 0x255460d471592aa 0x307e4aa8c1e9837 0x287260ec9551839)) (q (w 0x25540084a1d92aa 0x364aa800c8023 0x2522007c955001d 0x2554486494992aa) (w 0x33c64aa8cf0921b 0x309a647c955191d 0x255465a4c2792aa 0x30a64aa8c28996b))) (q (q (w 0x35d26bdc9551af5 0x25540034d7592aa 0x32864aa8ca0800f 0x3802702c9551c09) (w 0x25546554e0192aa 0xde64aa83789957 0x255651485d1143d 0x3b42783c0a51c9d)) (q (w 0x8ac7144ed18666 0x3c261d682dc9c53 0x3072785c0c50b3d 0x12dc38c4f0d86da) (w 0x2a9c3778a81047e 0x11f453e4f0f8e9e 0x3c461b6804c94fb 0xd840264f1386de)))) (q (q (q (w 0x59408f4f1586c6 0x1cdc3cc4f17867a 0x3c6e3038a749e33 0x1b62109c213001d) (w 0x23643ee87f3062e 0x32fc366431791b6 0x6d41604cbf8d96 0x3c7e3d78cb49e3b)) (q (w 0x2caa790c3c91d91 0x3143a88a471552 0x7441dc8ddb171a 0x1dd43078d7a9bb7) (w 0x181c7134f238eee 0x1efe1b687be9c4f 0x33ea792c57710e1 0x1d3c37a8f279176))) (q (q (w 0x53c0978d1e9e53 0xf845308b9d0452 0x213c46688db1b5e 0x123c026414f86aa) (w 0x2e64114c5c50226 0x8a42e34d1f8a32 0x36be056804c8453 0xdc61b983710099)) (q (w 0x2c9a2d8c5db0b61 0x74417043db87b6 0x2c0e17a8b029e57 0x100413d813f0099) (w 0x9f2796c30d07fe 0x8e40268de904ae 0x338e3d78ce30986 0x2ec2797c25904f9))))) (q (q (q (q (w 0xf0c3cf4f318a0a 0x2874290856a9e67 0x3cde3dd87969e6b 0x3ce639a87370b3d) (w 0x3cee0ec83c905b9 0x3cf62c586090a89 0xd279fcaf51899 0x7027a0c6ad0d56)) (q (w 0x3d0e0fa81f3046a 0x2bf418e85cf19d5 0x3400780189e8b 0x3401c40198022) (w 0x3d2622b84591e8f 0x3d2e14a82ed1869 0x1627a6c4971da9 0x1b1c79a856b0a46))) (q (q (w 0x33c1e5805f185a 0x1cb42cf4f358cc2 0x167c1704f4f8e5e 0x2c7c14a82eb076a) (w 0x148c2b542eb876e 0x9a40074f51819a 0x22627a9c4e702da 0x134a44cc00d0022)) (q (w 0x3347a04f559a0e 0xbcc7954f57956e 0x3d6e22b86d09eb3 0x3c0a7aeccb10d99) (w 0x116460f83bf0782 0x3d7e1aa83e0983f 0xd26eac3cb1ba9 0x3b2c79c8f411eb6)))) (q (q (q (w 0x3ce27adcdd505ca 0x115c01c40cf819e 0xf2c06282e29ec3 0x3c1639a8f049ec7) (w 0x32e1e580cb05c9 0x4c27b2c27903d9 0x1a0c2a04f678ca2 0x3dae17c8f629ed3)) (q (w 0x3da27b6c44b148d 0x3642a04f698d0e 0x15d47604f6f8a92 0x3dc614f80589d83) (w 0x32746afcd5f0639 0x7647654f738696 0x24e27bac2a1001a 0x7641728f5b0ac2))) (q (q (w 0xa7c7b086d09eb7 0x3dd40ec8f5b0ea2 0x86a7adc6610cbe 0xa7419f8c790462) (w 0x1dbc0a34f7582ce 0x197c2cf4f77815a 0x3de63368ab70cc2 0x76a7bdc38308dd)) (q (w 0x3fc65c4f7d84ca 0x3dfe0dc82c89973 0x3aa27c0c72b0f3d 0x12c42134ea9836a) (w 0x172a7c1c43108de 0x3e1628c8d8317ee 0x38aa44cc00f1131 0x22c0684e2b8a4a)))))) (q (q (q (q (q (w 0x9941ea4f8782c6 0x3e2e1b7804c9f13 0x2fb27c6c5e513b9 0xc141604f8f8bca) (w 0x1dd41b287b89f23 0x18ac5144f938efa 0x3e3c5144f959426 0x285a7cbca35140a)) (q (w 0x3e665168a090ade 0x283a7cdc6ad0ea9 0x3c727ceca250c56 0x14144e34f1d860e) (w 0xee479b4f9f9392 0x3e409d80249e6f 0x6943aa4fa181ee 0xa1c5a14fa38da2))) (q (q (w 0x3e9609a811c9687 0x3e9e1e583c9001d 0x3ea60b681650b91 0x3eae13482610ddd) (w 0x28da7d6cf9d0f0d 0x3a7d7c7030df2 0x6aa7d8c3c5078e 0x5945cc4fb38422)) (q (w 0x12c1c24fb582da 0x149c02d43858092 0x14147cb4fb78a4a 0x29045028a3b1426) (w 0x3e960428fa49f2f 0x3ee6292852700b9 0x278a7ddc65b0b8a 0x9027dec9bd05d2)))) (q (q (q (w 0xc141614fbf837a 0x3f0e20a845a9f83 0x28ec4d386f91939 0x171264ec9cf146a) (w 0xa541624fc58a32 0x2fdc20b805c9f8f 0x3f2e03183cc9f93 0x3f3614383430639)) (q (w 0xc727e7c6fb1421 0x3f464e789a7050e 0x269c14386fb1ee5 0x39aa7e9c9cf146a) (w 0x13f42744fd58e76 0x3f662c285629faf 0x3f3a7b9c2871ee5 0xfa41204fcf8a0a))) (q (q (w 0x387e2938e1e9fb7 0x17127eec00d09be 0x171a7efc89f1f92 0x3f860b280590a4e) (w 0x4727f1ce03058d 0x17327f2c13902ca 0x3f9e030816517ee 0x1727f2cfe50b99)) (q (w 0xb0a7f4c29f0542 0x25402c4feb86e2 0xd2c1a389969fdb 0x3fc631583869fdf) (w 0x3f1a6cdc29b1b35 0x1eac75d4ff385de 0x3fd613487969d77 0x26927fbcb9f1399))))) (q (q (q (q (w 0x1b424d2c053173e 0x195458f801104d2 0x17e40264ff982da 0x5424b8fe49ff7) (w 0x23fc14d80589fcb 0x14947f24ffd8eaa 0x3ffe0b4859e9fcb 0x3fb27f1c2971fc5)) (q (w 0x6f27f6c7510d62 0x16c1ea50018546 0xa941518926a007 0x5b47f350058eaa) (w 0x2adc32a859e9fcf 0x83c37950078cda 0x98412d8240a013 0x400614b9000a017))) (q (q (w 0xb0a59ecb3d00b9 0x1c74517500d8606 0x1d9c5cf8c0e945f 0x40460308bf6a01f) (w 0xa2809c00d0239 0xe4c4f050158bfa 0x8741355017939a 0x40660b38fa4843b)) (q (w 0x2c9a80dcf8519a2 0x405e5088a27202e 0x172a602cc051d3d 0xd274fc5c52032) (w 0x834379501d8182 0x84c377501f8d62 0xd2c18f50218d62 0x270c1cc89aa863f)))) (q (q (q (w 0x40962708bf6a047 0xb02813cfbd134d 0x40942e250298372 0xa847b8502b8f3e) (w 0x40b608b80589ee3 0x6aa817c05f0e79 0x408402d50318366 0x7b60d981eca043)) (q (w 0x40ce37682630de5 0x289281ac2ff0589 0x20c01a50378bca 0x39ac49c88c4a073) (w 0x40ee14689bc9273 0x40f650685e513f5 0x40fe3a9893f1f6d 0x270a820c28d1761))) (q (q (w 0x19142e2504386aa 0x4dc0485045892a 0x9de13b8240a08f 0x15126e4c4951b91) (w 0x33e45045049815a 0x412e0b185c899f3 0x270a7cacf951479 0x5ac825504d8732)) (q (w 0x272c2f289c6a097 0x147c56f504f93a2 0x274e67b89d295bf 0x273267bc08b0069) (w 0xb8a489c913178e 0x38324e6cca90b3e 0x35c17250518b16 0x410c4ca505385ba)))))))) (q (q (q (q (q (q (q (w 0x2e744e150439fde 0x41563b38fef132a 0x154628285510a61 0xb02004c7a70011) (w 0x40dc51950578612 0x40f681e8a14a06f 0x27aa81bd0371401 0x68445f50598ff6)) (q (w 0xa541788fc70eaa 0x3f1e0308fa48343 0x146474f8f8517ee 0x41760ec82dca0b7) (w 0x25ea481c0631205 0x3ecc007505f808a 0x41862df833e9f67 0xcfa831c5e51405))) (q (q (w 0xd545d45065842e 0x277c1cc89b8a0cf 0x17402c8fd4a0d3 0xa144bc506b80b6) (w 0x41be151906aa0db 0x3a838c20b0355 0xa8c3568fb303aa 0x138c27386d0a0e7)) (q (w 0x41de08c833ea0eb 0x41e64dd839913c1 0x1bca832c2a320c9 0xa8c621432d865a) (w 0x41ee19a86f29887 0x4283ec92711ed 0x14946938dc92066 0x27845ab89ba9b93)))) (q (q (q (w 0x26f41cc89e29377 0x9de1038276a0ff 0x9da4ddcbc71375 0x380c19b427786c2) (w 0x1df421a8f10a103 0x418e8318a269e23 0x420e4db85e51361 0x42842c2970ea9)) (q (w 0x1cea843c6450c92 0xdb4548508989ce 0x197478c80109523 0x97c368508b8cb6) (w 0x3c5419d508d84c6 0x424625f843ea11f 0x15a2849c2310de5 0x420284ac039006a))) (q (q (w 0x42067f18297045e 0x425e3a985bb1ad9 0x269a48dc91b13a5 0x173284cc9e306aa) (w 0x426e29280110232 0x86a84ec23b0711 0x427e588833d04c2 0x42749c04b1d25)) (q (w 0x124402e50a18922 0x42966b68efea147 0x1502853c0af0a91 0x17d47fd50a98be6) (w 0x31767d58c5c9ff7 0xcfa45ac29d1169 0x149c02c50ab8ea6 0x3468750ad8a4a))))) (q (q (q (q (w 0xd8462890709a1f 0x42be57a8ba8a0e3 0x187252eca5d00b9 0x3bfc7fd8145096a) (w 0x227c6b683390b9a 0x122c02650b18236 0x14942e385c50226 0x2d865b08784a167)) (q (w 0x389285ac159193d 0x4640074e25854a 0xf041df800ea16f 0x42ee1b688a0a173) (w 0x124619884910b99 0x387a851d0a31f75 0x3bfc5cc50bd8936 0x41fe83f8a3ca17f))) (q (q (w 0xcda860c7b5080d 0x1e1a861c3610466 0xa1c18d50c5a0d2 0x201c68a50c78696) (w 0x432e08885c6a193 0x290e2c785191485 0x17b62f785ed0fb5 0x2fea866c8a711b9)) (q (w 0xb7a867c0610c92 0x112401c50d185d6 0x236418b90aea1a7 0x394e1178e52862f) (w 0x42a628c85872151 0x8a2718c35d1c61 0x83c02650af9142 0x22f635788bca1ab)))) (q (q (q (w 0x1c3638683570ec9 0xce419b811321a9 0x43666bd877ca1af 0x3e2e86b87bf1f15) (w 0xf8a688c00d1a21 0x347a033c06700d2 0xa9485840699dfe 0x1ac415189489a3f)) (q (w 0x196410a800c9293 0xa948588afb067e 0x3286bc51f0236 0x3ae615290b11d72) (w 0x22c645c85e51161 0x22ea858c48f1c0d 0x101a86dc6af092e 0x90286ec30b030e))) (q (q (w 0x3d3286fc1b3041a 0x126a7a6c0170d5e 0x1c2c3b150e180ba 0xa7c725470b8bd2) (w 0x27ac31589ee9c97 0x40243a8833ca1c7 0x1502872c36d041e 0xa943aa50e78a32)) (q (w 0x259e0088966a1d3 0x2efa875c207066d 0x2f142e450ed812e 0xa1c3f74bc58b8a) (w 0x43c61308338a1df 0xcf266cc16d19b1 0x163c70650f38546 0x43d610b81aa9c1b)))))) (q (q (q (q (q (w 0x1a20e3c1c71ec9 0x3b3c6fc4f659176 0x43de27d846c9d9f 0x1df47e080ab14d5) (w 0x2ac0c288a2a1f3 0x3c4a0c2c595060a 0x146472750fb891e 0x43f608d805c9c9f)) (q (w 0x1bb2660ccad1981 0x43fe74384fb09b6 0x1de2880c5051981 0x29ac30191039502) (w 0x12dc74f8da2a20b 0x1dd41b58d7b0982 0x368e2fe85190ef2 0x5e2486ce671219))) (q (q (w 0x26400f414d829a 0x5de0bb8cde803f 0x3b463c98ed10b99 0x3f82883c0c30069) (w 0x149445e51098cba 0x442e32b8796917b 0x372635784971b91 0x16a7f7cfef0ec9)) (q (w 0x1012886c3c51292 0x388c4ee510f8616 0x418c37e8e2d13ae 0x1e62888d00f209e) (w 0x418c51b51138792 0x42962db90a4a0c7 0x38b418d86f71a39 0x34761a38af51086)))) (q (q (q (w 0x17327b2c4951ec9 0x121c0265115896a 0x347e2938d1ea22f 0x2f1288cc3c700b2) (w 0xff288dc0490986 0x1ce43cf511d84f6 0x2a2e2478a8aa23f 0xb227f5c2ff1fd5)) (q (w 0x3e2890c2ff036a 0x167a891c15f02d2 0x448c07c8e0f0792 0x449e24a88c2a24b) (w 0x22ea79bcf370f3d 0x26947fb5129892a 0x3fde1178a78934b 0x25d42e684b50b8d))) (q (q (w 0x139477149758116 0x44ae3d58df29dc7 0x44b6030805f0e71 0x1394270842700b9) (w 0x22842dc88baa25f 0x123c37651318e9e 0x52c4105133a1b2 0x52e1ef83e1048a)) (q (w 0x3f2a122c58f21cd 0x138424d482180c2 0x38b41c68d5e9f97 0x3a6a6afc28d068e) (w 0xef46874e9b8bca 0x211418e51358776 0x2dc04c87cea26f 0x7e04d801e8f9f))))) (q (q (q (q (w 0x40b6715902d0b8d 0x22842dc8711203d 0x171476f85cc8b73 0x14642fe8c269dbf) (w 0x407e0ce8036984f 0x1fd289cc5f90049 0x1edc5b2513b904a 0x17cc2c48540a27b)) (q (w 0x17487b513f8a32 0x130c38c50f78072 0x40be030902ea283 0x165c07a868f0eb5) (w 0x450e0d7814a8d1f 0xc3c34c80611c1d 0x45163d98597030e 0x2f128a3c7af16c9))) (q (q (w 0x356c29851499f52 0x323e3d78c8e9ab7 0x27144f590e32201 0x452e2cc89f0a203) (w 0x1328a6c5851c69 0x25740a7514f8476 0x454662489f092bb 0x45468a883111311)) (q (w 0x11aa8a9c7a90eb1 0x26228aac44109d6 0x1e9c74751579c6a 0x147c2be85651d4e) (w 0x456e410879ea2b3 0x457681982b90de5 0x10a8afc0a30585 0x165c6c040438b2e)))) (q (q (q (w 0x2eae2888baaa2c3 0x1e848b1d14b0ead 0xacc877882aa2cb 0x45a626e8472a2cf) (w 0x3f328b5c4b70e2d 0x33561c9887519aa 0x45b6188830920bd 0x31228b7c3111891)) (q (w 0xbec4bf51718612 0x41566c39054a2e7 0x19f28bad1511461 0x45e6316917782e6) (w 0x20ce04d85e71065 0x32ca8bdc4ed0cf1 0x361c0294cb38616 0x32aa029c2870bca))) (q (q (w 0x105c6dd4cab847e 0x411e19590469b77 0x40fa251c4a318b5 0x17f48734c5b8e9e) (w 0x4c63238130a07f 0x246a873c64322b1 0x764678491b862a 0x3b5e28c8ed699e3)) (q (w 0x2ef2760c5171d81 0x14747834bbd8d5a 0x3c7614c8f1c9e0f 0x227a7f2cfe51c55) (w 0xa1c18f4fdd9fba 0x44ae329912a863f 0x3b82886c7332219 0x17445e44ee18cae))))))) (q (q (q (q (q (q (w 0x3b7600b8edc9793 0x3fb27d9c2a31f65 0x5b47f04fed8e9e 0x3fe63558ff89fc3) (w 0x420282dc53f20b5 0x3ee452e50818096 0x178e2b785e294bb 0x338a436c5e710d9)) (q (w 0x17c7ba47738ee6 0x3c3e10b8f0e99c7 0x3d6a7bac6ad1f45 0x406c81f4f5b8e6e) (w 0x406e15190709f47 0x41ba838c297213d 0x17f4122506f8ea2 0x20ce2b78832a13f))) (q (q (w 0x43da8acc5891aa5 0x46c75c50f78046 0x5de2b781769d73 0x3b32266c01d0999) (w 0x98437a8fab096e 0x45f658f86d11cd6 0x1aa4328879902da 0x1cac3d387970c8e)) (q (w 0x1e5c330917ca2ff 0x442c3548dd9164a 0xa84765510b8e56 0x32e15080ca9d97) (w 0x3fb22d8c5070b61 0x115c7fc4fed8d5e 0x439638890e49ff3 0x338a3b9c7730a01)))) (q (q (q (w 0xf247ad4ce382da 0x3e8e2fe8fa29eb7 0x37fa837c2a520dd 0x1bec18b4dff9a82) (w 0x1bfe39486fe862f 0x14ca266c5070999 0x179c29947298136 0x149c81645e78136)) (q (w 0x1a52816ce2b1152 0x13ea8bec5950302 0x6bc65d5181897a 0x32ee1748be10566) (w 0x221a45cc00f1171 0x460e0068011001e 0x19ac0b58161189d 0x46162cc803b12a2))) (q (q (w 0x22e600680111171 0x39d28c3cb5f120d 0xc3c8a94e758776 0x45968b28a32a2a7) (w 0x1d8a3afc30d0ebd 0x33fa7c6ce2d1f1a 0x19ea8c4c8db10f2 0x19ee237817109d6)) (q (w 0x16264dc28d1935 0x86a8c5c497042e 0x3ae48c5849b002e 0x3a4c30e833d0286) (w 0x171c2e684b5190e 0x3a628c5c05f0232 0x245c2f2918d850a 0x28b467c8a3f1382))))) (q (q (q (q (w 0x7c15849179412 0x38be3578e2ea31f 0x1e0c1c5871b1291 0x39f404a51918f0e) (w 0x464e1528c791ada 0x1bc28cace932281 0x173474991410666 0x1cc45538fb91f76)) (q (w 0x465e32d8151092a 0x1abc8ccc4970de9 0x44363998215221a 0x44648cdc4972135) (w 0x464832805f0cba 0xa9408d8db4a33b 0xf1c8ce4db5a21a 0x1dd485d8776a21b))) (q (q (w 0x1ace3598d2ca177 0x1e6a8cec2850fe5 0xcfa8cfc65d078e 0x2dc72151a18226) (w 0x469614e82dca347 0xe561ca826f07c5 0x3b428d3cd6d0435 0x2fba768c6f51f72)) (q (w 0x442cf8249116a 0x66c68248b59952 0x219425186db0dae 0x18a431687eb0f9a) (w 0x1b6e2de833a8947 0x2a62432c65d2231 0x25254cc7192282 0x2a125f7c0a3017e)))) (q (q (q (w 0x28bc3c54a858a0a 0x2f063db8bc0945f 0x172a682c2910f89 0x1dca88cc4951f72) (w 0xd9473386011e5a 0x38fa8d4c3b30f52 0x40dc3818bbf165e 0x2804512856f1466)) (q (w 0x2cbe40d87669467 0xb8236dc6db2011 0xb8281bc035006e 0x441485d51ab963e) (w 0x46b6260843ea20b 0x2a625bbc0c916ed 0x8fc1c44a99847e 0x46c612e81f4a35f))) (q (q (w 0x6228d9c2a30ea9 0x41a451751b58476 0x2e8e1748ba2945f 0x3a028dbc2e912ed) (w 0x39ca740c29d077e 0x13f220dc4710836 0x13f62e284e90c02 0x3a762e68e9d0b8d)) (q (w 0x2d228dcc21b0675 0x32a47a151bb85fa 0x275c5d1899aa37b 0xb44661904ca37f) (w 0x11c425c84faa09b 0x2e744c951c188e6 0xa8c69751c3937e 0x471628f8fd89a5f)))))) (q (q (q (q (q (w 0x1d9c3b286fd20c5 0x108621091c4a38f 0x2732878d0f10679 0x46ac66449cd87a6) (w 0x399a8d5c0c905fa 0x423a3b9c7af0ee6 0x16484d821b096a 0x4716030805f0232)) (q (w 0x15aa0f0c1e103e9 0x43c28e4c039006a 0x11c38c51cb87e6 0x1848c551cd8092) (w 0x47461d9879aa39f 0x3c4c25e85970d21 0x1eb42fb8bb92176 0x17c030919aa3a7))) (q (q (w 0x347c8328058a3ab 0x2cba8ebd1d50232 0x1a4a8ecc28505d2 0x57c0308fa91a8e) (w 0x476e787833c9a8f 0x44128eecffb0451 0xc246c851058f5a 0x81c859805a9b23)) (q (w 0x42728efc89f0422 0xcfc19b81f10226 0x17c03182631962 0x477c85585c6a3c3) (w 0x478e11e81bea157 0x1e1c8f2cb5f0ec9 0x32ac25b85c8a3cf 0x42728f4ce03064e)))) (q (q (q (w 0xa9459c51a1a342 0x47ae38d8b609673 0x16a8f6c2851931 0x47be8788e250546) (w 0x47c601d83111f41 0x47ce02585f50451 0x31f2740c2fb1d01 0x1e9c6c64c7d8622)) (q (w 0x116c01b86cc9b1b 0x1b2c27286cca3eb 0x425c5f48e14a3ef 0x385630088a11e26) (w 0x47d2763c4e11d8d 0x1b228fcc45b1706 0x4648fdc6cd1962 0x17142e391fd883a))) (q (q (w 0x47fe44f91f90a4a 0x3cc202aca6b00a9 0x1a7c4fc89eb21c6 0x11044f489f320b2) (w 0x2a4439d4f31884e 0x228420e85bd0d92 0x47d402a8f311523 0x1d5414182a3054a)) (q (w 0x1804450843f212e 0x3cc68a891ff0c06 0x47d635686ab110d 0x47d402b8601113d) (w 0x3cc68a88f310d52 0x1df28ffc2fb1911 0x42bc54992018e22 0xcb42e44a938eaa))))) (q (q (q (q (w 0x3e2c387848f0efa 0x41ba196ca930ea6 0x1d542e285c723fa 0x1d7423381f49527) (w 0x1cec12e8c7c88cf 0x149483581cb0d96 0x3cc444f832d1526 0x83c36d4f8ba2a2)) (q (w 0x3c4c450860314d6 0x73c84d46db8c02 0x41bc2258a910d9a 0x228484b87550db6) (w 0x2a4679891511f16 0xe40118e8708dd 0x3e2e44f85c51fbe 0x47f601c802308dd))) (q (q (w 0x180480a84fb00ae 0x1aac35686a91f16 0x45447988a910e9e 0x24e40d190769523) (w 0x41dc7814f318da2 0x41de36581d50346 0xcdc1b68e0b0311 0x41dc39d91df18b6)) (q (w 0x2a4c3a9852520d6 0x2a448a8889f065a 0x33f667e8a2c9527 0x3b72901ca9112fd) (w 0x1d5483792030896 0x228436d909717d2 0x2a4654891511526 0x47d401c8e871d5d)))) (q (q (q (w 0x1d3c44f85c51fbe 0x454435486ad0d56 0x47d401c8eae9527 0x180480a84fb00ae) (w 0x1aac35686a91526 0x2a468a88a912407 0x116c49c872f2305 0x3d767ae8938a40b)) (q (w 0x481e4a4872f001d 0x475c7158f5d0072 0x453a904cd1f22a2 0x44c2e18337098a) (w 0x1cec85591df18b6 0x41ac21d87551e62 0x1b32798d15120de 0x4476e914f839e))) (q (q (w 0x2fa43aa85c70232 0x347c8a88f310a4a 0x1cc54892090e26 0x107429285c49e63) (w 0x1cea798cf3108b6 0x482e36686c904ce 0x44c19b82bb2139 0x1cec62d90ab23be)) (q (w 0x41bc835875520ee 0x3cc43ac920b0896 0x347c3db91512412 0x4490242bb9522) (w 0x347c8a891d71b32 0x48269059150a40b 0x2fa4906d0e31375 0x2b2c904845b0a4a)))))))))) (q (q (q (q (q (q (q (w 0x27e44fb8763118e 0x46542e792051f5e 0x3d72902ca910576 0x440078f5d8072) (w 0x482668f91d71b32 0x41dc2dd8dab0e75 0x112c837906b0eaa 0x465490292092416)) (q (w 0x2a4468f91510576 0x3a1474491fc8577 0x1d3c35586ad23ea 0x2a4468f82bb1b57) (w 0x107490542bba2a2 0x97c13186ca9523 0x38ac4a4805ca3eb 0x25fa8fec89f0e5a))) (q (q (w 0x227c02e91f70396 0x1712902d1510576 0x18c03085252142 0x48465c1897ea41f) (w 0x481615d920f2409 0x484e63f86db2329 0x44bc22a90a109f9 0x1d5415182a520de)) (q (w 0x1804450843f212e 0x4544909806300c2 0x44be908805c89fb 0x14948508e85084d) (w 0x347c0318061225e 0x4832897c4fd22a2 0xcfc64381a31aca 0x41bc7cd85bb0672)))) (q (q (q (w 0x2b2c89784550072 0x27e44fb8763118e 0x484c27e8d1f1f5e 0xaec8a892050b9e) (w 0x481637c898aa25f 0x25f441c91b71b2d 0xa144bb520d90f6 0x25e44c5869f241a)) (q (w 0x3e3c51f520d9322 0x394489e4f8f9472 0x3abc21e84c1241a 0x1742818a971706) (w 0x227c90785c520de 0x47dc0e18ec7089e 0x44bc5bc84db0e5a 0xaec8a8806300c2))) (q (q (w 0x17347c38c4e887b 0x3854037909723fe 0x47dc76386031142 0xaec0318061225e) (w 0x297270ac43d22a2 0x3aba52ecfb91d0a 0x347c52e80170052 0x2de426d843d1c2a)) (q (w 0x1848a8912f089e 0x228221ec2bb00c6 0x46c68f889f1ada 0x1d4435586ad00ba) (w 0xaee8a882bb087a 0x1d541518f611fb1 0x1aac35691c8887b 0x385684e907294bb))))) (q (q (q (q (w 0x10f284bcf612415 0x10f628f889f14ba 0x425a897c4591fb1 0x1b6c61e80570546) (w 0x15c52e4c3d8c02 0x180428f8c3d0d52 0x25ac52e84fc987b 0x11642b1856b0b02)) (q (w 0x147c3008f13187a 0x13f68a882bb087a 0x3664008800f2391 0x25ae68f851f23ae) (w 0x18746f4908d0435 0x41ac7b08427096a 0x46544b591b31d26 0x347c52e8e85087a))) (q (q (w 0x454415d851f09fa 0x454415d851f225e 0x10f63d78e668577 0x13f601b80390d99) (w 0x38ac11483611886 0x8a615d889f22a2 0xcdc800871304ed 0x42cc20e8361229e)) (q (w 0x28da61ed1df087a 0x399e5138a1118ca 0x3f5461e906f0ea9 0x17142e381190452) (w 0x4542114c2bb22a2 0x475c90385251eba 0xaec21e889f22a2 0x399c5014c3d8452)))) (q (q (q (w 0x119470c81889ccf 0x170c1af8f1506c2 0x316c13190ab066e 0x41dc363873b04ba) (w 0x41ac3898f312416 0x8a43a98525187a 0xaec21e889f22a2 0x136c26b86c88453)) (q (w 0x47dc6288f15098a 0x27bc72d89f289af 0x10ec26b45c393d6 0x3fc261ec43d0e26) (w 0x289c5088a3720c6 0x1fcc836897698b7 0x263c8e3869f119a 0x3e3a70ccfaf18b6))) (q (q (w 0x38645048a2d1f32 0x314421484ff0682 0x2a5c5c1871b203e 0x113c5bc91f709ae) (w 0x3b1c2e28503187a 0x483c835906f0e26 0x8a4030806323fa 0x454444f843d1526)) (q (w 0x1ebc57b42298576 0x482254bc77309ff 0x454415d8a97232a 0x9e40f74c3d8452) (w 0x6fc4bf830d039e 0x44842920b0896 0x3a4c83591c50a4a 0xaec54b8d1f0452)))))) (q (q (q (q (q (w 0x62270ccc3d22a2 0x98c19b835f18fa 0x1b1c39d825d127e 0x3a4c905907708b6) (w 0xa8c00b9151152e 0x8a415d8c3d1c32 0x36ae6d59150987b 0x3a1452dc45514b5)) (q (w 0x36ac8a88fb920d6 0x3cc62278eae9c33 0x72c78a84bb12fe 0x47dc00b802918a2) (w 0x8a461e92131c32 0xaec54b8d1f1b56 0x25248e44229a2a2 0x46542e28e2b0dbe))) (q (q (w 0x147c68f915112d6 0x8a468f8dab212e 0xaee8a882bb152e 0xaec4b5c2a31f35) (w 0x44bc8a882290a3e 0x8a68a882290a3e 0x4648fd841d0071 0x27aa15dc5c50b8e)) (q (w 0x1545484c3d98ca 0xaec19886030b9a 0x15627e85250eaa 0x154548c52721d1) (w 0xcf40898a6a80ab 0x3b942dc82170efa 0x43343c245b98546 0x1be434f8c518dae)))) (q (q (q (w 0x1c746284c658e3a 0x48144c58c518d3e 0x18042e484771322 0x72c0d1833d1e26) (w 0xa8c7cd85b90716 0x38668a8822900aa 0x3862772c2690e75 0x3b943658b1f0232)) (q (w 0x1541518f9b0b72 0x4544901822922a2 0xa948788eb880ab 0x125c30e84fd0286) (w 0x171c2e68c87096a 0x1b2a2dcd151210a 0x38668fd8b1f04fe 0x475402c85270b71))) (q (q (w 0x107483745b98232 0x454484291cf0b9a 0x149c27e4eb98232 0x482c75c8f5d8a4a) (w 0x8a48a88e190b72 0xec470c45b980aa 0x16e611491510b72 0x470a75cd0852315)) (q (w 0x26fe4d689bf2106 0x26fc16782851331 0x236c46c883b15ea 0x70c75789910f0a) (w 0x116a167c6cd1706 0x1c6c16789bf8b32 0x123c7018f0f0706 0x1d5c28f80171d0e))))) (q (q (q (q (w 0x1edc8a8875905ce 0x3ea465586f2859f 0xe2c10b833d059e 0x4641d890b90546) (w 0x482a167d1511c32 0x147c3ab82cf137e 0x38641d887b71d72 0xa8c00b805522a2)) (q (w 0x15a167c2290b72 0x2a4c08d8057a22a 0xb3c3a786a91b56 0x17202ad15100aa) (w 0x3ee454887550922 0xcf2167c22900aa 0x13745de44918416 0x75c8fb45b989c2))) (q (q (w 0x18c03083d5137f 0x8a4167915100aa 0x36ae3968aa69527 0x1d8c4638acb0b85) (w 0x36ae24a8daa8b87 0x25fc75cc30f1891 0x45448fb81cb1e1f 0xb3e02a82cf1526)) (q (w 0x1b3c0e88eaf12fd 0x31dc2808a9387aa 0x1841148f131c4a 0xa425a86a900c6) (w 0x13742708e87113e 0x1aac02e811b0b9a 0xb3c3a791510d5a 0x514712422980aa)))) (q (q (q (w 0x31de749861d0436 0x227c2e684b50452 0x1ab4354805d0236 0x18c167874f0d56) (w 0x245a02ad15100aa 0x8a64d48a390d3e 0x27744db8ded1341 0x245e0248c84859f)) (q (w 0x227a642cc8717f6 0x16202bc11b00ae 0x45447ae91d521d2 0x4439788c29f1f) (w 0x386468f84fd092e 0x45447ae91f31f1e 0x45427c7c05523a6 0x3e667c782a31f36))) (q (q (w 0x476a7f8d1d7240d 0x474c7f88e190232 0x1e12800c2170546 0x44e407948c99192) (w 0x47e401e85971a8e 0x351e0af816922a2 0x263c831c8c91321 0x5c0098d47189e)) (q (w 0x38640af81690716 0x42c47014d47a2a2 0x400438d8d4723d2 0x386408c833d0682) (w 0x85c1518f990a3e 0x1548e98f8f1fe2 0x1c744f94d47a2a2 0x3e660e7897e9f1f))))))) (q (q (q (q (w 0x9747f8c31103dd 0x1b2c842909d12fe 0xc443475001a2a2 0x90414e81bd1f0e) (w 0x3d748429001066e 0x9747fd82070bf2 0x474c38991510d96 0x3cb40de468f80aa)) (q (w 0x1a3c3d982771e2a 0x17c70c8f990e26 0x3fec84d85cd004a 0x107422585f50bf2) (w 0x15c7b080390576 0x45447ae920b210a 0x9de6a3805523a6 0x385215dcf611d4d))) (q (q (w 0x17142e685f90232 0x367400b89170936 0x42148e98e19066e 0x46400782110546) (w 0x351c8a880171d3a 0x4782347c27700aa 0x97449f8ee503d6 0xa8c0e586cb0e76)) (q (w 0x264438e898a83d7 0x41dc1c5898f20c6 0x46d4839805f0e76 0xc241a082a303d6) (w 0x116c2c9875d23a6 0x9dc00b8d472416 0x1a3c8a880550a3e 0x1b2c772833683d7)))) (q (q (w 0x3856151819d033e 0x1cec19e81a30d95 0x3854839805f0232 0xa8c6a3915103d6) (w 0x164c22d41eb84ee 0x7ac3d9920b0eae 0x9dc00b868f0a3e 0x7ae02a91511a8e)) (w 0x44a47dc8ffb0b89 0x9de6d584950e5a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,56494198007217252920441580942581473284),(3,9445872513348911407301),(4,1148554809278423230),(5,71938207566063035659657382),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,963883581633183830),(13,106663500726277),(15,25692219556204164505796614),(17,106663500726409),(18,954862087519248530),(19,12080996517),(20,121510263562434),(21,106663500726279),(25,106663500726289),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,13423149193),(31,15089778950057228369924),(32,71939757254721205549359317),(33,16711950519),(34,1144037462735388731),(38,13691617436),(40,14942214005766452543494),(41,37782547861691507384213557),(42,76775977033006036970799291),(43,70730351788228314702241939),(44,106663500832914),(45,106664373272722),(46,113812473921682),(50,12886352043),(51,1441187619047669777),(52,8670969634171584471212),(53,240184850066509599230654464004),(54,6936804533563573993620),(55,1008911880453079196),(56,9334926305739763105938),(57,123159329751240),(64,126033542186047456325828627),(72,837767947586076827),(78,1243022086335799314),(79,1243039678521843730),(89,114912791199944),(93,1252030385236402194),(94,1252047977422446610),(101,1148518521434792083),(103,9408915964910835785879),(104,963870386419851410),(145,16711852216),(148,3858156880637391879129872562009310750438457350),(149,6896811573466288735350374797869085),(150,11806208975238511067165),(152,1148557009174143195),(153,96717644530287048760139807),(165,29231214808626033813761762493379106538569716686866),(166,1297089471455658007),(167,69787045954232404243156014271750520836),(168,1148547112294277310),(172,115463853326510728799469599),(174,67707815756651370304929928),(187,479174399089127653800099735076773168381956),(188,1297089471455674396),(194,1013420429225042077),(196,98967590600869),(208,9187424405246566531220),(221,94569275629730),(222,98967322140834),(223,98967590576290),(224,105564995961004),(226,161631296610338),(227,58337459986447837324140680),(230,7121298996998348071081),(237,819750800968704162),(238,1035927981128999074),(239,1035927981531660455),(240,569508035374384771429181964424),(245,628948803928172431159626154171),(246,55617081735402543207702664),(265,1058459173606678686),(270,4827792899038322532088157576675490),(274,92367500042293),(275,792374714829109685930913316909),(276,5152356031837749672028860289810558),(290,990912328840585412),(291,11806208974138999431207),(292,927841590474686518),(295,208922041360492),(296,11437481256048577101871),(298,128452426897000134244384806),(313,1369129474381430828),(315,581901642269153227330792579259),(318,97318457409704),(319,131404995747998),(320,105564995961000),(324,231452701007907),(348,102266259726501),(349,616563963332236872232771797138),(359,767590531287203668070379274278),(373,927847638929694901),(395,115759259409573960326201403),(399,11585118260682169860122),(406,626468692609233019957941878971),(420,12765570287955625025562),(429,208915598319661),(440,112163139592373),(444,1139541013624791229),(448,1135012671898730676),(449,14228742341),(450,1135019818925662394),(451,4686036005156035477596),(456,7121298999197572677802),(458,11806208971939909066784),(459,11437373174605322559519),(466,210015244214319),(487,1144019871287689398),(488,1121514519010992287),(491,75262569062031781549850772),(493,63477776521376308217160526550167724093),(521,126034132625999394608021571),(525,8375794703545371508872),(528,9187500987883259093187),(535,1459212463857246274),(540,112163609419970),(541,116561655931074),(542,1139547609687924923),(543,116561924391109),(546,179225630400578),(557,963883583378350274),(558,1035945575865442498),(562,71334740848004541286244489),(563,75263048758445790094237862),(572,16711852225),(584,6936818042713255731354),(593,270890608497601418121618723933438416947722526518198276),(599,126034501605920164077453380),(612,1144037464950333535),(614,4650225346454036132294450151205226163478855686),(615,12617969311018801291286),(616,12618072894360322195535),(617,8523265061247782371497),(619,321264940416113525567183342451970230673571),(632,1513262256791076940),(634,71334925383002021839847620),(637,123159329751244),(638,1040455771756970130),(639,139104932602025),(640,1139547610761666747),(644,14499523693536048365572),(645,1878054926387961875),(650,14647124667723489001476),(660,981902380739748003),(668,12544348973408136634373),(680,102762089260012943998222359),(684,312067686222455308061755842814345534067113856258326532),(719,113261375897751),(728,12765709898993914953754),(732,1040445327000658083),(737,579423646127563641187113730140),(748,102762052371028396944760900),(751,136904298733751),(753,12987079838376353505357),(755,102762273731957281459183645),(758,117270416607518954876960772),(772,123709890928812),(777,1135030266232520916),(779,112161730027669),(800,63473212902461088240154199512083202054),(817,1144037465621479638),(819,124258908283043),(822,1040453574143418569),(829,58490109069150131256158564355878387800),(831,38094199978326399277239915251256021820046525554692),(844,77379554490087314837536928),(857,1053968771340230803),(860,126035128795223068785655858),(861,11363685296194319745077),(877,76473229078274965308424379),(895,517250301749835605491336490396707723460612),(896,116561185939540),(898,17181909160),(900,995415377235370130),(901,208915598680141),(902,208915598417965),(905,16913375466),(906,71939757254703061325463722),(916,102762089264516544363667485),(934,237501088940082),(943,1153058408301600937),(948,20771418766623103065175181218470658098),(949,14020088505352482988085),(953,9335174003719872667816),(964,14093884489946221781051),(990,14351864145614343290884),(991,9335110951675620638893),(992,14499438098204019703812),(993,1769969080590188548),(994,14647012050793696116740),(995,14794586003383372529668),(996,14942159955973048942596),(997,14794631044877875544068),(998,15089787958356128956422),(999,1764780104064937907077560326832147),(1000,3514721),(1001,3481957),(1002,3514709),(1003,3547457),(1004,1148557008100139191),(1005,14315015698961427202052),(1006,3416427),(1007,14610163604140780027908),(1008,959370087273791669),(1009,14942204997467551956996),(1010,124824616366432827151122451),(1011,14351918195407746891782),(1012,3449141),(1013,14610172612439680614406),(1014,233103042428978),(1015,227055728476210),(1016,1013430327178862740),(1017,231453774987314),(1018,235302065684530),(1020,2285845),(1021,1008922878186037335),(1024,3252503),(1025,193134968324319695793813585926),(1026,3186971),(1027,3219739),(1034,3252519),(1035,3285287),(1037,14056689230934203318292),(1038,3219755),(1040,932350688801276086),(1042,3514711),(1046,3416373),(1047,127008760971335),(1049,240186664894157130813128720413),(1050,3547445),(1051,2629943),(1053,3449143),(1055,3547447),(1056,3383611),(1057,3416379),(1059,136904298897601),(1060,106663903510674),(1064,8634112169872106864802),(1065,3383643),(1066,3514715),(1068,3187015),(1069,3252551),(1071,3187019),(1072,3219787),(1074,77078319145840743074250911),(1075,3416411),(1078,29319919505400516070252573),(1079,3449173),(1080,999917878962200774),(1082,1720444884026400827),(1084,3449175),(1085,229254751731762),(1088,106664641708178),(1089,927840490963058740),(1091,109964183224466),(1092,1947341606001797778061369811271684),(1094,1053948976305422442),(1095,869297544769216676),(1099,124258908283027),(1100,1144027566728003710),(1101,3416421),(1102,3449189),(1103,999920078253678739),(1104,139103053766828),(1105,7969898764534040232084),(1107,3481963),(1108,136352462291090),(1111,3481969),(1112,67707668191693884584075357),(1113,1135020367473262716),(1114,9408767321931125080118),(1115,927847088032825408),(1116,954876382378442836),(1117,1071985919098699949),(1118,1058466322244468931),(1119,6789217068525479542932),(1120,124259109609619),(1121,9298230999068712730826),(1122,8781690634857503539346),(1124,572025879535271996),(1125,9298230999067840258243),(1130,25703719004),(1131,968378385838825619),(1138,972894631594852509),(1139,623989487689483388551901577412),(1140,945859288190328995),(1141,130857387475139),(1143,65289853509024612403929224),(1144,65289853509026811628535944),(1145,129206912049330),(1147,76775054691294352141205650),(1149,999917328870744214),(1151,129206710608035),(1153,1144037465621446831),(1155,1720444882952609847),(1157,14094177265709348806750),(1158,9445872497405992804545),(1160,9445872512798752776298),(1161,14094366416893698367582),(1163,1135019818925662388),(1164,14094177263506634293307),(1165,1144019870682701883),(1167,8634085152667758051421),(1169,1035950524204638402),(1171,7969961829224152318098),(1174,8338932739496235008195),(1176,972888033719779497),(1178,8670987650768714547362),(1180,589329282504779927391449628818),(1183,8818561578617231671459),(1185,7859182271295569412253),(1186,4612100382032457539620),(1188,1071985916682657955),(1190,8375794705192021311634),(1192,1004421478052601992),(1194,1117015867520688213),(1195,12618469214426132832341),(1196,140204444229801),(1198,1416267472091390162436849299826904521204875268),(1199,210022760964158),(1201,1071983720075174051),(1202,7969952822025031983255),(1203,1008919577906888800),(1204,68312057278507104712540306),(1205,127007687401635),(1207,140204444393665),(1208,7121298999746992873632),(1210,70730351788228314701947027),(1234,14020579440598725927004),(1245,14094366420192233250910),(1247,1040455772629557411),(1254,628935806721070828053763309726),(1257,9371810782839703584831),(1294,1148540514955976878),(1303,115461049885357061880930398),(1305,9298194964223439331348),(1312,1117015867253227609),(1313,986405429872984245),(1314,6789217068525546659988),(1315,1040440377856123049),(1316,8523413693780588945577),(1317,972895731106496695),(1318,1040455772025462947),(1319,7969817691493806293128),(1320,1071986469458452675),(1321,210564865810485),(1322,14462598659850004201478),(1323,11437553318590417379366),(1324,1582191371073917402547305542893572),(1325,69823804997469932564807875),(1326,8523418201229446758546),(1327,8523409194030192017609),(1328,1711436585125814325),(1329,208915598417973),(1330,1720444884026351671),(1331,869299194237984922),(1332,9408897944465281007823),(1333,139104127639708),(1334,1148557009912447166),(1335,140204377497775),(1336,1148557009912447198),(1337,3383607),(1338,1148557009039925468),(1339,1724175665335251888982071854546948),(1340,1062978719374139562),(1341,14499483139698522718212),(1342,145655974592827369775372087065332959723524),(1343,8781708649255677542556),(1344,1139541013624758459),(1345,626464763342033320286784798878),(1346,28413151358217949832331284),(1347,69958594530104525375331509517569540100),(1348,129208120131762),(1349,8781708649257825427661),(1350,544759813722670512407171031194),(1351,1117015867520950365),(1352,124259512311955),(1353,345768261840827761224028552156875897290910),(1354,140754468577483),(1355,1139547607875961019),(1356,9298226486671918473370),(1357,7010605019008228155546),(1358,1342104578082299938),(1359,37726237701609613682603340368872850858710633857028),(1360,3121515),(1361,1630371791967707210),(1362,199018987479082),(1363,1071985917487964323),(1364,1148549312122773662),(1365,8781713157803979694253),(1366,1121518367436087446),(1367,623992812530671267157087068330),(1368,7121298996997744017558),(1369,1121496924677259414),(1370,116554340130821),(1371,1040449725718405270),(1372,1040455773166575782),(1373,38387453335714659312222246),(1374,3137879),(1375,1153058408301600951),(1376,1387139475112869893),(1377,1148557009039884481),(1378,139104932602039),(1379,1711436584387829820),(1380,1148538315932745878),(1381,3383679),(1382,136903694655657),(1383,3416405),(1384,1866199586675567109017255218135060),(1385,1040432131384615062),(1386,139101912703165),(1387,1013431976647631002),(1388,139104932602040),(1389,209465488818238),(1390,127008760971375),(1391,986406529182982294),(1392,1148541614467752086),(1393,8438017250203577189429330403844146),(1394,14093884482799194873915),(1395,1148524020402397338),(1396,140754200223945),(1397,118211795796118),(1398,140754200043701),(1399,38388006945207401260163094),(1400,136903694672053),(1401,136904298922177),(1402,3416445),(1403,140754200043689),(1404,8117540287063797637315),(1405,1058466323385409690),(1406,1711436584052072507),(1407,1121500773102297238),(1408,1531272257656758277),(1409,106115422937238),(1410,1139515171880214682),(1411,210015244501071),(1412,15237582610421116452943),(1413,8670960626972128469146),(1414,136903493492920),(1415,3121463),(1416,855787295844245658),(1417,210015244378174),(1418,9371950397727291392174),(1419,5152207466035754578351618797060250),(1420,8117540287063797637321),(1421,8523395679932774949014),(1422,999917878962176183),(1423,113262516822174),(1424,1071983720075550921),(1425,1153061707843354831),(1426,1153061707843297487),(1427,1720444883154165822),(1428,1148521271623344282),(1429,1071983720075288745),(1430,1071985919434088617),(1431,37782326334113491792052244),(1432,169882935853116),(1433,17181909081),(1434,136903694672041),(1435,1153060607593291957),(1436,986392784549527699),(1437,25502392412),(1438,549711573879897610147098747042),(1439,71939794188723605458084010),(1440,12765583798754507153434),(1441,11585118262331840045082),(1442,25502392380),(1443,1139540462392680636),(1444,16711868600),(1445,16711868597),(1446,16711876789),(1447,5),(1448,3383639),(1449,14130629347210840129606),(1450,314466089897996495040929120318),(1451,1720444882952658999),(1452,14020088499305101926453),(1453,17181909207),(1454,14093884482798926438455),(1455,3137917),(1456,4686036005156035461182),(1457,130857656180934),(1458,17181909173),(1459,14093884482798926389303),(1460,11437733460926311882802),(1461,6288136306414521976267066569056306),(1462,1071983720075149383),(1463,8523224525002509672598),(1464,1058472920119468213),(1465,8191327264457946112150),(1466,8302007728900203421846),(1467,7932928714643804070051),(1468,8781690634857973399710),(1469,9334921797192333541524),(1470,8302007716803024961672),(1471,37782326356634788598030358),(1472,1153060607526183069),(1473,127006881947811),(1474,1153061707239186625),(1475,105565801291950),(1476,136354945753287),(1477,16644759751),(1478,7121298996998348021926),(1479,1071983720075223203),(1480,127006881996963),(1481,8523224525002375504008),(1482,8523265057399021838472),(1483,38388006954229444257472567),(1484,999920078253891738),(1485,470968576149796767899684002923542193684484),(1486,1711436584052072501),(1487,208915598762076),(1488,11806208973589176557600),(1489,11437274093764252966934),(1490,19948973299755241034530820),(1491,828761849185206333),(1492,208915598762044),(1493,14351958748145626693636),(1494,1121499673590669476),(1495,11437274092115052650518),(1496,29622150964808873643917362),(1497,140204713124024),(1498,1720444884026662999),(1499,140204713124056),(1500,1153060607929049276),(1501,127006882062499),(1502,1071983718196240547),(1503,12544200349672563974164),(1504,76776087826061567611805865),(1505,9187302805307043135638),(1506,67103500542403732950991004),(1507,210015244607582),(1508,12986944727088997507152),(1509,12544200349672563974212),(1510,16711745721),(1511,1121520017240465624),(1512,7969961814379067605128),(1513,1071986469458731210),(1514,14130620340011451170884),(1515,3137847),(1516,38386863053415099488682022),(1517,136903627710648),(1518,72241988714110318246510746),(1519,12765845008632473411666),(1520,11363487116369903132708),(1521,188574767890526),(1522,37782510954696409776357408),(1523,210564866080828),(1524,124258908332215),(1525,1153061708111864030),(1526,37782879880568485488246852),(1527,7748447760357772181651),(1528,11363464597822077575204),(1529,77078319276469324007325883),(1530,1582216135617654155650000949919748),(1531,128656686538949),(1532,128657827389637),(1533,70730351792736862132076698),(1534,8338874184453332582580),(1535,8191322758108935610527),(1536,1148554259388391598),(1537,1121517267924459668),(1538,102266796671027),(1539,17181909161),(1540,1153061707239055519),(1541,93694149362606511313272870),(1542,11437274092115052650534),(1543,8633941019887496151101),(1544,106115154460831),(1545,12544222869869724082244),(1546,923343489412317364),(1547,9482495752530923241638),(1548,65289669010055928265121957),(1549,139103322218668),(1550,139103053717676),(1551,8523364145387923792055),(1552,1720444882482872351),(1553,1720444882482815007),(1554,15495828025202067570717),(1555,1153060607727722709),(1556,1153060608599883932),(1557,15906717853),(1558,1040435979809480854),(1559,11437260581316170539046),(1560,14094177263506634424379),(1561,11585127268431583174682),(1562,8523251547150365376681),(1563,981901272838471763),(1564,71032730776550515221758147),(1565,9187518980837935972488),(1566,4340930869585178568059667085959238),(1567,1148548761561784510),(1568,11364045620448124641330),(1569,1058450378654703779),(1570,828759099801927717),(1571,68010268698602297154412704),(1572,16711753912),(1573,972891882211803305),(1574,1711436585126076507),(1575,1121506819476553878),(1576,572016533485207614),(1577,7416419872882147115156),(1578,140754200109225),(1579,1144037465285902431),(1580,128657088421972),(1581,5111746643766348564519088959619178),(1582,71335294344894647226482863),(1583,1071985919434350793),(1584,140754200223928),(1585,572025879334207580),(1586,69826169618494),(1587,1008926177526521949),(1588,12617996334815991488582),(1589,12618144953603694714950),(1590,1720444883153960991),(1591,1720444883153903647),(1592,1071985919434211494),(1593,1711436584387518493),(1594,1153061707440644286),(1595,343043510318989666872213315918765422297235),(1596,1004406083547447455),(1597,8154316667875466035357),(1598,1121506819946389670),(1599,1062978720179642575),(1600,8781690634858913194150),(1601,7969898764534040232086),(1602,343043510318992142752291895689264261136538),(1603,76170591772478738653487284),(1604,8523251548799699968169),(1605,8043744285420178628660),(1606,8633891473697612832933),(1607,1139547610694770881),(1608,12544222867670566584397),(1609,337809006997422084),(1610,104575662488404121520398365),(1611,188186230407953749620159545348),(1612,210563054059570),(1613,4685914399168258334775),(1614,14020660539480503435444),(1615,3456766605433942619774236396823993001365864454),(1616,139103993340097),(1617,445897599560597508),(1618,17181909175),(1619,10441154401987918348292),(1620,113261375971486),(1621,15906611389),(1622,1878054926186668085),(1623,17181909193),(1624,131405465313438),(1625,905329639786094756),(1626,1153060608600088769),(1627,140754200207561),(1628,15121510078609214046209153087049875460),(1629,3434429106416450869539447017735310892685377540),(1630,1747442836787339282),(1631,8523413693230766112934),(1632,38387453497865138430500917),(1633,11437553315291949621270),(1634,8265136760400524181693),(1635,38365611197765780921311502653806152128594427559940),(1636,968378385838825650),(1637,628943363761993171978040287433),(1638,12987449133546267705432),(1639,16711852215),(1640,1139531116745236628),(1641,14351949740946371952644),(1642,4685968426419324624922),(1643,1720444883825025079),(1644,9445737374571684036767),(1645,93090424349583742737989661),(1646,990910129817403540),(1647,12617996333166656921622),(1648,1896074272699867186),(1649,8634080632029593223327),(1650,1071986469458731178),(1651,12544222869869724082196),(1652,999917328870744262),(1653,999920078253867035),(1654,16644915299),(1655,1252047977422446613),(1656,8523364145387386757278),(1657,1040449725517078678),(1658,1040449725517078711),(1659,106663500800151),(1660,1144031967324389459),(1661,102266125508775),(1662,1144042963245850720),(1663,12618144956902162472982),(1664,12544200349672429494291),(1665,990910129817329860),(1666,119988322814695694584037380),(1667,69823804871354847736512678),(1668,12617996333166656446483),(1669,208915598368821),(1670,12617996333166656397331),(1671,136353267695774),(1672,113261375979678),(1673,1121517267790217364),(1674,1270064574820999191),(1675,13624737989),(1676,8154433759264740901000),(1677,208915598377005),(1678,8458354135214176801463328211165234),(1679,9298158932676165722259),(1680,8117526774614708166811),(1681,23576414872910430543773702),(1682,1071983720075288751),(1683,990912328639266975),(1684,130857387614403),(1685,15385007945872021471258),(1686,124259512279187),(1687,129206710657187),(1688,129206710624419),(1689,1053954476615459010),(1690,8265114234705067671688),(1691,1720444882952659003),(1692,9187519002281500098761),(1693,16711753911),(1694,179227039744071),(1695,12617996333166656921670),(1696,208915598368813),(1697,12618253041644019048533),(1698,136903694409877),(1700,139104932864201),(1701,210015244238895),(1702,231454378967090),(1703,136904298799297),(1704,8744621485983115149468),(1705,139104932864216),(1706,16980582625),(1707,9445746397716005191873),(1708,11806208975238779568175),(1709,29622077177831479294066738),(1710,11437233557518980341782),(1711,4612172442925231693850),(1712,14056842373115293614154),(1713,1148544913002586302),(1714,1121500773102297254),(1715,229253677752355),(1716,1148521271623344298),(1717,11363640238757300838436),(1718,855786745484386458),(1719,8744603470484557111450),(1720,1896069325300359218),(1721,8117553796212875288733),(1722,9445872493556225515707),(1723,170980635459634),(1724,242661033077579106528583368726),(1725,139101912670389),(1726,959370087072440498),(1727,7084410014100092207259),(1728,140754200232105),(1729,990912328840634522),(1730,581901641568073349944506171554),(1731,209463542431794),(1732,1148554809076883643),(1733,1071983720075354287),(1734,17114800353),(1735,14093884479500391555127),(1736,16711950517),(1737,1751954682080706564),(1738,1004406083547381919),(1739,93696436785893249061896230),(1740,1062978720179380399),(1741,7121303499497524068499),(1742,16711950529),(1743,1711436585125978189),(1744,63477654977974575030106340879084773458),(1745,1153060607526346933),(1746,199020128329770),(1747,37782916629923850497703956),(1748,139104932864215),(1749,8671010166567828152483),(1750,210015244607550),(1751,117111679975573),(1752,314464276250909056229360156710),(1753,140204444491992),(1754,1148547112294113455),(1755,9372022455321329320094),(1756,218256145440802),(1757,119860593516741),(1758,1071983718196175017),(1759,12544348970109601751060),(1760,1711436583985127484),(1761,11363464596172608692259),(1762,3121473),(1763,105565935509676),(1764,1062978719441445059),(1765,12617969311019002544150),(1766,12618009845614873600022),(1767,1720444882751512638),(1768,12618144953603694714902),(1769,905332389907071057),(1770,9408807852129016660127),(1771,1720444883825287255),(1772,1153061708111863998),(1773,1148544911525994665),(1774,1040437629345521833),(1775,106390158035981836896362576),(1776,7859218286896368222344),(1777,990909030104408265),(1778,1720444884026613847),(1779,130305551278274),(1780,995399983804268701),(1781,106389051217824416216391709),(1782,11437274093764252966950),(1783,1153061707843117231),(1784,1148557008704118959),(1785,1153061707239137439),(1786,1040455772227002534),(1787,1071983720075223209),(1788,1153060608600146101),(1789,1121517267924459716),(1790,3137883),(1791,117279824591115584121470980),(1792,8744675526429528965284),(1793,112162871140533),(1794,918837140670292132),(1795,1062978718233223331),(1796,199018987479114),(1797,1139515171880214698),(1798,990909030104375477),(1799,65289890294415920855236744),(1800,127008761233447),(1801,1720444882952577071),(1802,5152311465089714784562296055439523),(1803,4685914397519326462002),(1804,1040455772562514078),(1805,130307363242181),(1806,124808261599429),(1807,990912328102273171),(1808,124808798503109),(1809,1711436585058967637),(1810,986391685037899923),(1811,1148557008301629628),(1812,11806407135271785529389),(1813,1058467972988494019),(1814,1711436585125814331),(1815,129207314702514),(1816,1711436583582212125),(1817,11363464596172743024660),(1818,16711876777),(1819,14093884482799194873911),(1820,6789212563826609037448),(1821,38388006945224995862224951),(1822,136902688039093),(1823,1711436585126076501),(1824,4686036005154961473596),(1825,11437233557519181594646),(1826,1148557007965921461),(1827,1153061708312879291),(1828,959377233696596128),(1829,855785096552456355),(1830,8781713157805590405283),(1831,990912328840585364),(1832,1139540462862295221),(1833,11476992165),(1834,571996610354788228586875986083),(1835,959366238378991780),(1836,1148520721666203814),(1837,1720444883825336407),(1838,106390158162085375443140688),(1839,11363757335096324431908),(1840,12544348973408069525572),(1841,828761849184362517),(1842,11437553315291949621286),(1843,41875428505733927440540375657554313286),(1844,16644497575),(1845,8781690634858308944030),(1846,972891332455989384),(1847,1148547113099509926),(1848,7047484994707095077000),(1849,7969948313477736579208),(1850,1153061708111552687),(1851,1153061708111790287),(1852,1153061708111732943),(1853,1153061708111470767),(1854,9298023808193998979221),(1855,4543794602070552273357612181078166),(1856,1121499123834806441),(1857,1121506819476471841),(1858,76170591776986187913904325),(1859,15034097867),(1860,76170591776986187913904337),(1861,828755251310133297),(1862,4381532852685511177221188602749064),(1863,1153061707239186583),(1864,102265051635863),(1865,1135030266232471725),(1866,67103463608383188885553298),(1867,819747495520706613),(1868,4612172461069388365874),(1869,37782916801083178608140338),(1870,70730351788228314702299290),(1871,8117553796212875280533),(1872,37782916801080429493313591),(1873,4686036004055584088123),(1874,38388006945224995593953350),(1875,9187491980683735875782),(1876,8523224523902394065032),(1877,1121518367436062870),(1878,4686036005156035239995),(1879,1121510669915046084),(1880,38388006945223346661892151),(1881,571994493996662073095202496662),(1882,106663500832919),(1883,11437553315291882373142),(1884,16711753921),(1885,9408852909568317587649),(1886,11806479192865823457325),(1887,208915598417979),(1888,999917329072120009),(1889,7969853714792596013192),(1890,1711436585126027349),(1891,127008761307339),(1892,1148544913472209071),(1893,968378385771577491),(1894,119860459299015),(1895,1153060608600137909),(1896,349852647164885770433749009405572065624226),(1897,71939794188730202729169068),(1898,71335294344902343740719266),(1899,986405430141468826),(1900,954871434978828435),(1901,1076460377775333538),(1902,8523287581994631192744),(1903,8191340772507713486999),(1904,9408825884121323061434),(1905,77077839544019371282784442),(1906,1144045712696787135),(1907,9335124487216131555484),(1908,1067454278904684692),(1909,9298154414233064259749),(1910,1067470223769706644),(1911,1067477920552427668),(1912,633902376736029476273035395222),(1913,1148554259388358830),(1914,8744603467186022228116),(1915,968378385771675817),(1916,103915929772194),(1917,64383085249239957565005972),(1918,118211795779732),(1919,121510733455532),(1920,13577290070994813575211),(1921,1071983718733037726),(1922,1148544912465666214),(1923,120960574890131),(1924,7121285486749557342374),(1925,113261980008599),(1926,1139532216055341243),(1927,16711688360),(1928,626468994619286449688080244892),(1929,139101912670395),(1930,112163139592379),(1931,539799590273130441112164728978),(1932,1153061707843092655),(1933,1148557009039925461),(1934,1121499673456353443),(1935,1139547610694721729),(1936,1148544913472151727),(1937,1153060608667197621),(1938,1121518367436087494),(1939,71939757254709658328064167),(1940,8781708641010212880551),(1941,8523224525002509721750),(1943,97318323159207),(1944,9187518994584381759684),(1945,1148548761762881719),(1946,77077839584549566758051999),(1947,77078319276469324007325879),(1948,1148549312122437783),(1949,9408879910273146044591),(1950,1013427028240990356),(1951,1878069771338784859),(1952,127008827957394),(1953,7084378482304758366344),(1954,517281374421898235633436216954623013380146),(1955,7600954881358488158366),(1956,8523364145386782736542),(1957,1040435979809628329),(1958,8707921669112951423148),(1959,1076489519061254295),(1960,999917328065290387),(1961,131406606360739),(1962,571996609579925888952350089382),(1963,8523418197381021769911),(1964,8523265057399156056214),(1965,9408879931715770310831),(1966,1040455773435093154),(1967,96718677547956825762471968),(1968,1040449724778561682),(1969,1148519072331514015),(1970,589330491430671611160809824443),(1971,1148557009174143183),(1972,9482639886412710297796),(1973,1148518521636176031),(1974,8523301092793580413097),(1975,990909030104334487),(1976,106664910282911),(1977,4612172441275964235802),(1978,1071983719001669795),(1979,636377653495523686558526054554),(1980,9408879927317589729454),(1981,7822356347589263671432),(1982,860287595661549730),(1983,6936804533563641110676),(1984,1148547113099706558),(1985,68312057364085944201273480),(1986,8634067138824910708890),(1987,117659959255191),(1988,9371810785588482990238),(1989,38884462686171883700018738077778796706),(1990,114856217869494648656535611),(1991,128656283263087),(1992,846776247694729380),(1993,76776124715052714621108411),(1994,1144050659828088927),(1995,76171477274747670414131268),(1996,127007016214695),(1997,127007687327907),(1998,1035951073959862367),(1999,963886880972759098),(2000,65289816507438525834215560),(2001,76473192171274919294443706),(2002,102265185853589),(2003,1148531167496429731),(2004,990912328102305951),(2005,1062978719843868847),(2006,14094348423388057296958),(2007,16913350765),(2008,1148531167496462499),(2009,68311909709049317496742046),(2010,990912328840503455),(2011,120410684645538),(2012,120410684907682),(2013,9408830389920309264546),(2014,1116998272918429749),(2015,584364524697841972512619298978),(2016,846776247694729364),(2017,963883583378350277),(2018,999920078253891786),(2019,113811936993429),(2020,1053953926456688786),(2021,1076488967493869762),(2022,11584848046354197815322),(2023,8634040065543119741011),(2024,94909827262577441050689562),(2025,74962034730102000028467226),(2026,76775423662211221226373278),(2027,589327166737026156099416948934),(2028,1121518367436062918),(2029,636372513937346221168806674596),(2030,8117553783566612283539),(2031,579423041886100376784526074018),(2032,8117553787416043864223),(2033,918837140468826260),(2034,8670969634170376544442),(2035,8634062630276407222431),(2036,113812474093747),(2037,7527140876319328641172),(2038,8670992119180412764308),(2039,14020390286112150356027),(2040,1121493075581255844),(2041,100617461989524),(2042,1153061707239121071),(2043,8707921669112951316645),(2044,8523400185181669712063),(2045,123709890977964),(2046,8670987643621016510623),(2047,113262516879511),(2049,628932179943634501063454998674),(2050,8338901217047823794363),(2051,69823546725040150986211486),(2052,8707921672961711890605),(2053,8707723493685574607012),(2054,9187347846801680384148),(2055,14020579443897663463516),(2056,128656485163167),(2057,7600896323567142273179),(2058,1139532216458059970),(2059,945856920439583206737387184234),(2060,122608030015637),(2061,68311430107225745406591139),(2062,106664910143639),(2063,106663836426386),(2064,589330793994095836804391616658),(2065,7084387493899240202298),(2066,131407344656581),(2067,1116998272919437369),(2068,6936804533563976687785),(2069,631420150387336677060953809086),(2070,74962071785741730574516383),(2071,139654017630367),(2072,68310876628332994337489059),(2073,1062978719843958959),(2074,7121258461852318597268),(2075,7158165463548002844818),(2076,106663500767381),(2077,136351656140851),(2078,9298167937128117018710),(2079,1139531116745236676),(2080,242664660703714292890971103287),(2081,864793395117137981),(2082,8670983145520625238223),(2083,103915862605979),(2084,990910679573217437),(2085,990912328102043799),(2086,767580859659038056000489144342),(2087,9298167936026860560442),(2088,1013430876733325493),(2089,855784546461073557),(2090,475425196777588976188991881266),(2091,1121499673456427172),(2092,1008923978503880793),(2093,8634062631925674623125),(2094,8523251547150365376687),(2095,1144037463138140328),(2096,67405695067783848804106410),(2098,1058450378587398298),(2099,1711436585058705461),(2100,1035933479626334271),(2101,76775423662211220420968594),(2102,100066832850995),(2103,9371999958763870576819),(2104,70729097265500169176367258),(2105,8523323606392395554974),(2106,1040455773703495846),(2107,4827785482279636816563271749746851),(2108,8633941017688607113279),(2109,71335294344902343807885467),(2110,628941248031092348738252062866),(2111,1144050657680343103),(2112,855786745685713044),(2113,8265096208206829166646),(2114,124258908332213),(2115,1013432526403297454),(2116,1144045712696926382),(2117,77380661335267983220039870),(2119,7527140881267734954138),(2120,121510263587013),(2121,8707921672961711906989),(2122,8191327264457073377426),(2124,1116998272784769085),(2125,67103463590368790980288686),(2127,1139531116543811780),(2128,986399931912011934),(2129,9408830389920308936850),(2130,67405768890801585246396594),(2131,990909030104334517),(2132,1013430326977437892),(2134,120410684539039),(2135,76473229060259466683310252),(2138,34896808379662966597458531865153021359442513494022),(2139,8080601748624037404827),(2141,1153060608667246779),(2142,579422437386238531228627591315),(2143,999919528095088794),(2144,5152356036068989946091276221153440),(2145,8744625990132565426349),(2146,14094348405793723768926),(2147,11585118262331840045098),(2148,1769964133459124247),(2149,8191345281055679815827),(2151,70730462473201304254800026),(2152,62266800982128803282567318),(2153,968384434159239314),(2154,1058458075168858268),(2155,76170997591842810142089363),(2156,1139540462862434485),(2157,1071985918628880557),(2158,9445746381770938777769),(2159,71335294173751263377039523),(2160,8633995072433504403602),(2161,1008923977697976415),(2162,9335110958272690364570),(2163,1148554809278423255),(2165,7010609527555859275949),(2166,12544457057050414473301),(2167,1860040527677186101),(2168,846779546229661850),(2169,846779545692692634),(2170,71032730672951778725888163),(2171,554662427121286466494000283794),(2172,76473229051235223052107945),(2173,9335110967619613073595),(2174,8080606256072827879579),(2175,8707921672963188465868),(2176,4543789650007942059266352194691125),(2177,9445872506752915439803),(2178,9335174026811965923515),(2179,118210520432791),(2180,77077138554220025931382943),(2181,1153061708111864023),(2182,77078319217912082282799263),(2183,9445602264932790116512),(2184,940910600817609879935061016701),(2185,1153061708312797359),(2187,986402131472122012),(2188,8670960626971926872218),(2189,71637046152936537535758494),(2190,58337681405931763935813792),(2191,77077655112609079869554862),(2192,7121289988698977624212),(2193,972882535221813384),(2194,631414709925937440260623696008),(2195,76171108344370895697600716),(2196,8781708649257691111597),(2197,140202833617055),(2198,131407344877727),(2200,9335124487215796412627),(2201,626469599672591162497771987125),(2202,1148554258247327935),(2203,15495544278082228994074),(2205,188572821504050),(2207,1121520016971964612),(2208,138554371711148),(2209,239462111712264469002336358348481760792121526676840466),(2210,616562149832790948802255569032),(2211,139104932602037),(2212,67103500542403733286764700),(2213,16711991513),(2214,16711868585),(2216,2040038),(2217,17114800321),(2218,972888033584619591),(2219,16711991512),(2220,139104932864213),(2221,77077802650524625250238646),(2222,8707921672961711882405),(2223,846777897163571347),(2224,140754200305833),(2225,17181909222),(2226,140204444532860),(2227,242661032893111665791353634836),(2228,7969930302378097582216),(2229,130307833028780),(2230,1144051209583673529),(2231,16711753897),(2232,16711753909),(2233,136902620946615),(2234,230),(2235,106389051217826615440973855),(2236,106389051208817217095868447),(2237,12986944728738600517711),(2238,9445746397716005068959),(2239,1148554809949610209),(2240,130307161989326),(2241,113263120859294),(2242,76775977033006586390978729),(2243,1715941283325239351),(2244,14130777970946345705494),(2246,37782916801080429493280821),(2247,51177002013389432873733359235772841990),(2248,14094370921041806483550),(2249,343041682346469918873851497681319313457299),(2250,1135037413259452628),(2251,631425591033158303207332110523),(2252,8781708649257691013290),(2253,71032583243129772234465454),(2254,1896069324696117301),(2255,1153061707037761695),(2256,41875124190354455748022019254446801061),(2257,93694961005834405761302547),(2258,855786745887121574),(2259,579413369261873683508621492378),(2260,9408979025201492140219),(2261,9187446935889221402782),(2262,130306356609221),(2263,9298226471827102138524),(2264,8818372425783212032136),(2266,103915929796773),(2267,810740296265965623),(2268,579413369298807704052754038938),(2269,16711868599),(2270,62266764088635707255668872),(2271,767586904509735764204760522774),(2272,8265114235804579315848),(2277,77680605195727223452459162),(2278,16913375389),(2280,1153061707239137467),(2281,9335174021314206458043),(2282,8670969634170376511647),(2284,37782326356633689086402580),(2286,71032693937112161206100140),(2289,130304208838818),(2290,210564866211900),(2291,4686036004055584063548),(2293,8818115693112566972478),(2294,1724932538856038453),(2295,66195846807381092649484442),(2296,616559429380703376620538478738),(2298,127008761045163),(2299,127008761307302),(2300,571996610354788228586875986066),(2301,1040455772562571422),(2303,9187518984687434784937),(2304,1139539913106489517),(2306,15704850541),(2307,71032915225967507220488350),(2309,9371999958766018216134),(2312,127007016403107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476082,get4 s2476082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34421f859323e1 0x2fa40ed468f83a2 0xaec22a84270d1e 0x17342fa811b00ba) (w 0x1848fb8ec70b8a 0x7ac7dc908500c6 0x3cc215dc05522a2 0x1164753468f89ee)) (q (w 0x45444b582ba9a8f 0x39cc07786929d4f 0x164c22784f70eba 0xf5419f85bb12fe) (w 0x47dc0e581d70346 0x1540f5806300c2 0xaec151801722a2 0x121c27a40ef9d4e))) (q (q (w 0x406c7fd84d689eb 0x135e8fb819d1d8e 0x3fec08984f50099 0xf941f58241067a) (w 0x164c21d871309ae 0x1d643ab819d0346 0xa8c00b915123ee 0x474c15d80ef0f66)) (q (w 0x454402a81eb04ee 0x1d64345875c81df 0x138426e86cf05ae 0x347c44f85cd07aa) (w 0x184031805d0236 0x3bc35686ab0e9e 0x7ae02a91d322a2 0x16c02c873b1e05)))) (q (q (q (w 0x1aac3a781eb00ae 0x454407786a90d5a 0x1a3c01e914483d7 0x347c44f83ad0052) (w 0x474c8a88d4700ba 0x9dc02b884884ef 0x1d3c0f587b315ee 0x3bc35486ad0d56)) (q (w 0x389202ac05522a2 0x139c36440ef8436 0x1548a881eb89c6 0xaee3408bce84ef) (w 0x1548b086871c69 0x2b2c4dd89f887cb 0x1a243ab43eb918e 0x96436544d78d0a))) (q (q (w 0x135c262425984ba 0x172c1208113009a 0x1d8c5a285cf0682 0x15430f83eb131e) (w 0x4172120c7131f5e 0x6f4120829d05fa 0x112c20e825907ca 0x47d459c8039082a)) (q (w 0x38648fd90851faa 0x454413b80550c92 0x421c00684fc837b 0x125c01c42418c92) (w 0x1cbc10a86f51672 0x386412081bd04bb 0x9dc02a864923f6 0x93c69341bda2a2))))) (q (q (q (q (w 0x3ebc225841d13ee 0xf968d3833e849f 0x236457a824f20de 0x338c0b682291376) (w 0x187c7ea86590232 0x4544842827700aa 0x386459c8f60849f 0x93c02f890323ea)) (q (w 0x9dc02a91512416 0x461421f424f837a 0x125c45e8d27097e 0x5b48c943eb8cb2) (w 0xfac76e443f82d6 0x112c5e643eba2a2 0x45443db875907d6 0x349c6438339053a))) (q (q (w 0x5b421f84fd092e 0x454484280550232 0x3d821f5c24f037a 0x19ac8fd8e1921ae) (w 0x1548a8824f07d6 0x47ea0dec1bd04ee 0x47ba127c66b1ec2 0x1bd42e084971532)) (q (w 0xfae6cc872f042a 0x8441f591a11c29 0xa8c70c800f20e6 0x419439d9076887f) (w 0x17c08c84f582da 0x42140de82a3087e 0x6f613b805522a2 0x10fe0de8f5d22a1)))) (q (q (q (w 0x3c1088e19067d 0x68c39d86ca8b77 0x17c0b6833f20ca 0x1d4c2df843f0b76) (w 0x9dc02a9151037a 0x2ee482385ca837b 0x47ec3d685f7083a 0x2a4402a84fd049e)) (q (w 0x27ca21fd1510eaa 0x26ec46c87dd1b4a 0x3c4c6ca81f913f2 0x112c20e8d270c02) (w 0x2a4402c861f2416 0x15413b843f22a2 0x2c2a340c1bd17d2 0x5b402c86810db6))) (q (q (w 0x9dc02a843f0232 0x23da21fc1bd1522 0x149428f906b220a 0x6f45488055087e) (w 0x17c27a41bda2a2 0xa8c7cd85bf0b76 0x1548a88277037a 0x2ce41278d9d037b)) (q (w 0x7ac70c8fd523ea 0x131213bd15100aa 0x47e421d864300e6 0x46d418681f508ca) (w 0x16dc2e08f150e26 0x41cc0ea833f066e 0x421413b80170546 0x2ce412c91fb037a)))))) (q (q (q (q (q (w 0x7ac70c8fd523ea 0x4182039d15100aa 0x38648fa80730ea6 0x1548a881eb1faa) (w 0xebc0f58fd480e7 0x1548a88073152e 0x9741204073837a 0x38648fd92070c8a)) (q (w 0x3a0ead1510c8a 0x157c86b892707d6 0x38648fd866b08ae 0x1cc64781d503d6) (w 0x9068a88055037a 0x19aa12cce530679 0x147c0ea88f71b56 0x1cc12085250a4e))) (q (q (w 0x27da039c05522a2 0x173c7d782290b86 0x482c225841d1a4e 0x2a5c0308a670c92) (w 0x4641f2906f037a 0x338c8a8805f02da 0x75602a80730cb2 0x18439d82a320ed)) (q (w 0x1d4c0ea422980be 0x17c8a8822907ca 0x154039816d0232 0x8a675c81bc83ab) (w 0x27dc120c8d50f05 0x2f9c3c1425d93f2 0x109c8488d2684ef 0x9dc4fc43eb892e)))) (q (q (q (w 0xd0469385cf13ee 0xa9459c8c790dd2 0x1b2438d83eb00b2 0x41948a88a970c3e) (w 0x6f40b6811903aa 0xfae02a80730452 0x4504376871b04b9 0x107469385cf1d26)) (q (w 0x187c11483eb08b6 0x5b454b864900c2 0x1cc32c81bd03aa 0x75483290ad00aa) (w 0x154039811902da 0x16415283e480e7 0xe0c70f41bd80be 0x756239846b0046))) (q (q (w 0x43c424d8309122d 0xe4781811b1c3e 0x1d743d681d50d82 0x1aac3a885930eae) (w 0xaec32286a90d5a 0x454402a807309ae 0x98c59c805a83ab 0x97c59c4229a112)) (q (w 0x8a478186cf00b6 0x2c7c77286ce8453 0x75422d82298452 0x1aac02a86430c8a) (w 0x454403986a90d5a 0xf940148a9283ab 0x139c02e811b1fba 0x154114806309b2))))) (q (q (q (q (w 0x1aa435686ab0ea2 0x1d7212ed15100e6 0x19ac228855f179a 0x1540ea825d09c6) (w 0x20ec5d141d5a2a2 0xaee6ce81d484bb 0x2b641f48e9301dd 0xf940ed830d15ee)) (q (w 0x139c08d8fdd0d9e 0x19ac48188f709c6 0x1ab4355875100aa 0x7548a880730d52) (w 0x472c3ae40ef8576 0x157c7a4811b0eae 0x3bc32a82290072 0x1ab4355875100aa))) (q (q (w 0x7548a880730d52 0x40dc08d83e481df 0x3bc1d682f720ba 0x1ab4355875103aa) (w 0x3be8a880730d52 0x106c2b380dd0eb9 0x7563a784510b02 0x8a648b8c872179)) (q (w 0x6f215dc2bd0eb9 0x1aa4077811902da 0x15403986ab0d5a 0x1ce6c68055a2a2) (w 0x3be39a84550d91 0x3bc70c8ec90021 0x12ec27d42bd89fa 0x221c7c5802908de)))) (q (q (q (w 0x1aa401c802300ba 0x454415e874f0d56 0x25fa014c07300aa 0x47dc0e582bd96f2) (w 0x454435680550e6a 0x3b22014c029001e 0x29c463b430d878a 0x173439a8495090e)) (q (w 0x149c08d889f001a 0x454402a830d0026 0x1548a8830d0052 0x166420d402980e6) (w 0x4427e80390046 0x16c22588ea87d7 0x45441f5843b8e6e 0xfae02a80290cb6))) (q (q (w 0x16c3558f990d95 0x196c8a891830e6e 0xfae02a802907d6 0x3c7d8873720ed) (w 0x116a21fc6ad0546 0x97c11486cf22e2 0x36d478c8b390f42 0x348788737078a)) (q (w 0xfac00a82a50236 0x195c0399151087e 0xa602a80290cb6 0x221c0b8859901e5) (w 0x1f445df867d012e 0x2e7c46688d110de 0x2234459856f0bca 0x22e4007800d0046))))))) (q (q (q (q (q (q (w 0x196c79c801912ce 0x422c6ec861f0cae 0x36243cc8f190012 0x45443d483b32352) (w 0x46e2014c02900aa 0xa5c2e38c851d26 0x18443283e50a4a 0x4641e3865d00be)) (q (w 0x45c422d86cc80e7 0xcfc28f8c850346 0x1ab41518f9b0672 0x243d08073002e) (w 0x4648cf8d891f02 0xa4030865d078e 0x1bd2014d15100aa 0x10748fd40738e5e))) (q (q (w 0x341c61a42299d8e 0x11960e882fb07d7 0x37da26bc72d224d 0x3b1c2e644d98e5e) (w 0x19746f944f583d6 0x196c591455f8f52 0x1e003903e8b77 0x5400b842512d1)) (q (w 0x1e540b285cd1d3a 0x20dc7af45c1879a 0x16446c045c385a2 0x345c70d86f48d03) (w 0x3fbc3b589948d0b 0x345c34286f08d13 0x1e5674f85448d1f 0x1e5241bc5911699)))) (q (q (q (w 0x2c7c73847958a32 0x46c2432c821079a 0x23ca443d1bd1962 0xa9e00a8017054e) (w 0x5d40c780790295 0xd547af90c71686 0x4ec09f8544917b 0x44011413b80de)) (q (w 0x1abc87e48f7801a 0x1cc424a8f650b9a 0x16348ab49278cb6 0x249e28c892692d3) (w 0x27c2548c0392381 0xba440d496992d2 0x1dae1aa876b050a 0x4240dc35523b1))) (q (q (w 0x1e7a549c65b0cba 0x16e48704a998792 0x7447a14af7a142 0x2bde57b8e949617) (w 0x3e6a5a1c21f1f7d 0x1aac3aa4b4d853e 0x2f3e355845a9773 0x1b225f3c73522b5)) (q (w 0x10744754c7788b6 0x59474e85cd190b 0x8bc19e4c878f3e 0x323e14b8fe306ce) (w 0x48a0bac17507c1 0x2a4c8cd4123979a 0x36d41528927118a 0x2a2439586a91a5e))))) (q (q (q (q (w 0x3a42493c9690a32 0x3b7c24d8e9d0092 0x42947c28540979b 0x3c0c21d82a50236) (w 0x196c32e87930f1e 0x25ac091858d0eae 0x347e493851912d2 0x43dc27d844b08d5)) (q (w 0x351e28c85410bf6 0x351c21980231521 0x351e28c80571523 0x3c147998e3503b5) (w 0x347c1868d470e6a 0x1e9c28c896b124e 0x48c2c689690eae 0x13ec0748474924f))) (q (q (w 0x14642a085470bf6 0x118c6f04d1f8b1a 0x36063aa91fb011a 0x3014168838d12f5) (w 0x233441d897d12f2 0x45c471a898f134a 0x36043a88095016a 0x15142e78b0d05ce)) (q (w 0x16dc09d82fd0b1a 0x2c3468f905b0a8a 0x1b2a4d2c58d0a32 0x16c3568f9b034a) (w 0x3c0c68f8433134a 0x25bc32d865d0f1e 0x1e8449387a7161a 0x25a428c858d0eae)))) (q (q (q (w 0x118c07949a58246 0x6940ad86cd1b03 0x2a4474a86ad1f36 0x10cc74e8bcd17ee) (w 0x14645868d1f20b6 0x36043674d898b1a 0x4ec39b8ec9163e 0x2f346c48117001a)) (q (w 0x347c219905b1d3a 0x249c3d38b0d12de 0x25a428c858d0eae 0x1e7a68fc9a50246) (w 0x1cd45f38f0505ae 0x2c344b789a51a3e 0x249e49389690246 0x1047c08ec3163d))) (q (q (w 0x2342a3854508c6 0x113c0d28037010e 0x2a2436486cb0896 0x146449386a90e56) (w 0x236091858d12d2 0x249e51a86fd1475 0x428a4b4c17f12e1 0x3ba4b8cec70d5a)) (q (w 0x227c4b840ef8d56 0x423c3dd49a58b8a 0x17ec2fe85b7040e 0x296c00842079dfe) (w 0x19747354a5b8d56 0x2f3c3674d1f8cb6 0x2f3e39b81cf0d96 0x360657a900f131d)))))) (q (q (q (q (q (w 0x28da613c7a3184d 0x2a8c6074a379c12 0x2bd43ee8a37168a 0x1e5c1dd87ba946f) (w 0x162607c7371d92 0x1626c4c6ab0d5a 0x27d26d2cd891caa 0x2f9c5e74df3811a)) (q (w 0x13743674df7879a 0x37dc1e481d11e06 0x1846434df78f3e 0x99422d86ce9c2b) (w 0x386e3cf83cd17ce 0x2f9c70d86ab1c31 0xef47354e1b8f3e 0x44a460787bb1c4b))) (q (q (w 0x1aa40468eff0bfa 0x395639587971f02 0x11645f38f5115ed 0x1de257bc65700c6) (w 0x8fc8b54e919aea 0x35466158d509d3f 0x368e3ba87791b46 0xcda753c08d1461)) (q (w 0xa8c00782111f62 0x3b0e01e80f08423 0xb7a6abc58b1aad 0x371475e4f2d85de) (w 0x1d2c18e4dc59a82 0x3d263d28cb49d7b 0x1e727a8d10d1a1d 0x427a3cec3bb0e66)))) (q (q (q (w 0xfe47074f5f886e 0x163c2a14f6587e6 0x1ab402d4543814a 0x3e663aa8f8b8d56) (w 0x28c27dfc2451be5 0x112c2134fd59eea 0x3f8e5c7805a9fbb 0x73c21d86ad0d95)) (q (w 0x12ac25486789fdf 0x43646bd8ef48957 0xf141038798a003 0x3e2c5c74207811a) (w 0x3d7c11f8716971f 0x3d7e2fe87750ef2 0x37cc28c85431fdd 0x28c439b808d1802))) (q (q (w 0x150e0468c01131a 0x2346008a6f040d 0x29be1178cb2840f 0x9d43cc826b0f76) (w 0x402a135c737039e 0xe044de8be1035a 0x9ac89a83c913c6 0x81c4e7834b1462)) (q (w 0x2e7c46687e9131a 0x3bfc2fe8a3b0e26 0x196c6f985430b9e 0x2344d38a351802) (w 0x8ec8398a30840f 0x44c454804d0422 0x84632e865b1c3e 0x84482d8e4f1be5))))) (q (q (q (q (w 0x10cc21b8bf91f0a 0x84604682071be6 0x6b4231c46303e1 0x9d40e786bf0d9e) (w 0x23344c68737113a 0x17f451d87631462 0x10a410885cf1dfe 0x1a7c6008df3040e)) (q (w 0x81e0468a350df2 0x81c108ca431be5 0x1c5c04890009487 0x3832805d0d91856) (w 0x406e6f982070a32 0x6e413a84630d9d 0x28c44c68737039e 0x81c521901b1dfe))) (q (q (w 0x81e6f9808d1802 0x2fdc81284dd1fa9 0x37cc04682451fbe 0x91628c82070b8a) (w 0x2aa400788f708d9 0x2a845a24275861a 0x8b41fe44638dae 0x423c78a817f01d2)) (q (w 0x3a743dd841d11de 0xf1c08c919f0b9a 0x2fcc39a84fb04ea 0x17ec77f808d0a32) (w 0x3a9c6f9858f0bfa 0x37cc28c858f0a8e 0x351a074c245040e 0x409439a85cd216e)))) (q (q (q (w 0x23428c830d17e6 0x3a429e8a311be6 0x9142fe8207011a 0xf1c08c8d6c81d3) (w 0x9d61e290ea848b 0x12424580590239 0x290e1858c8291df 0x2a8689681650f3d)) (q (w 0x3dd2641c27b1965 0x5c24d8fcb09ba 0x137420e8e9c9a8f 0x9cc27687449fab) (w 0x1f1438d88290fd6 0xe7c1d082010f3e 0x3f4c18f8d5f0716 0x28d44b68947121e))) (q (q (w 0x11aa18fc9cf134e 0x17347ea8e870b1e 0x1444287831f01fa 0x88428c89bd21de) (w 0x28ec5148faf1dfe 0x233c457869f139e 0x3a464e88c71082 0x269c51a8fbf0bfa)) (q (w 0x37cc103866d1426 0x2ac43dd439f811a 0x11dc1e58edf0f36 0x1c6c39a86d71a1e) (w 0x303c1cf8f371cd2 0x1a7c7d782070a32 0x32744c688cf114e 0x28d47df85fd01d2)))))))) (q (q (q (q (q (q (q (w 0xe7e0468a31011a 0x37cc074905b1c9d 0x3f6a1d0c39f0bfa 0x2f9c3cf821f03ce) (w 0x351c23986cf1646 0x3a7429e8e87204a 0x171c2e690bf1faa 0x1444287831f01fa)) (q (w 0x10cc28c89bd0fe6 0x273c1438a29086e 0x233c45787131476 0x6c40d688c71082) (w 0x284c607898d0d7e 0x233444e8a310cda 0x1a7c07483a1193a 0x269c2148a350df2))) (q (q (w 0x2346f98207073e 0x3f9c7b882e483cf 0x39a439a8d0f179a 0x28c460781e71e6e) (w 0x14641cf84330742 0x3a41038df3011a 0x404a108c21103cf 0x3a745e682e502ca)) (q (w 0x303c39a86ab0d86 0x87e0468f370a32 0x171c2e290112015 0xc7e82d85190bfa) (w 0xfb41cfc29b0585 0xf343cb897106e2 0x40ac8128bf71fce 0x3fac0ed43a18b8a)))) (q (q (q (w 0x2440098be71e0a 0x17346f98e952026 0x199c02c40918a32 0x173404881171b12) (w 0x7940ed40918a32 0x3c147e484731b36 0x351c7ea879f17ce 0x3a1c2de902517ee)) (q (w 0xe842ff853d0122 0x303c82d84330a32 0x2346f98437063e 0x17142ff821e8123) (w 0x3cdc14a90250eaa 0xc7c04685190122 0x79c5188df3086e 0x234108820701d2))) (q (q (w 0x2448548df28123 0x11cc07187f081d3 0x2fdc27b84dd0d26 0x191c2c385c501d2) (w 0x37cc28c80910be6 0x1c6424b90208123 0x3a602480471186 0x1ccc02086a91d4d)) (q (w 0x39bc75341e78122 0x32a4007800d0072 0x19742a181e71526 0x4720f3c0910cb6) (w 0x3a5208ec05f1b6a 0x3a9a103c061092a 0x79c7df80911caa 0x8466558ef483cf))))) (q (q (q (q (w 0x1aa43958fe31a3d 0x2440f384331462 0x386210fc08d1be6 0x3e043548a691f6a) (w 0x28c404885191caa 0x87e046821f063f 0x21c2a284610d91 0x14643548a890082)) (q (w 0x197400687331be6 0x1c0c4c740418cb6 0x2340208a308743 0xc7c048821f03ce) (w 0x1ac40744041811a 0x17c399811d00b6 0x4767c08a3081d3 0x3a40468d0f02ca))) (q (q (w 0x14642f98a691c56 0x1043238ad7184e 0x2143f8408d8122 0x37cc56b8587011a) (w 0xb92020c0410c8e 0x2361e481d3053e 0x73c048c03b03e1 0x74e2c7893081d3)) (q (w 0x17320f3c3c70f3d 0x744782421f9faa 0x100c07283fe863f 0xffe10986f481cb) (w 0x18c7c086a91c31 0x2efc506446180be 0x2f3c4bf451193fe 0x28c432d86570a7b)))) (q (q (q (w 0x16fc54d8fb68a87 0x35443ba45bf8ea6 0x110436746678ef2 0x19401380e89053) (w 0x1cdc4c68fef1672 0x36f2074c543078a 0x1a7c5d8898d0882 0xa1c50985050e6e)) (q (w 0x28d44d389cf140a 0x195c520861f01d2 0x3e62074ca310082 0x16fc3dd8b050236) (w 0x1cdc1e282970f32 0x24c61e48f4a8a87 0x24c450990411379 0x1a7c4c68dbd0882))) (q (q (w 0x28d45098a050a0a 0x187c39b8543139e 0x3a402086571482 0x45bc4c040e99462) (w 0x1b3a498c9e90a87 0x1d34220883f16d2 0x1a7c1c691b71762 0x25f44bc89830a0a)) (q (w 0x14142aa4971980a 0x260c2b789869537 0x2c168b7898a95af 0x3cea5b4d16f12f5) (w 0x764365875105fa 0x45bc56b873712e2 0x14f44988b690c3e 0xa48b8853d160a)))))) (q (q (q (q (q (w 0x3a402091510a7a 0x1f6a074c6570cb6 0x37ac8bc87e706ae 0x104502453d8bca) (w 0x46c6a180949263 0x27d421f843b054a 0x21bc43c8bbf012e 0x1bec2f28763119a)) (q (w 0x24c451a8a291476 0x197432d861f0b7e 0x37c432b8a410776 0x10ea21fc04101d2) (w 0x87221dc737171e 0xeec13c81cf04d6 0x4c4c68df10e6e 0x3a421f89f50876))) (q (q (w 0x87651886571426 0x8748a887a91bdd 0x13644c640e981d2 0x87651880e90d52) (w 0x12ac035853d1a35 0x37ac73091790cf2 0x2c044e589d1209e 0x197432d8e1880d7)) (q (w 0x1362135d1510d52 0x45444c0843b8d52 0x10fe074821d0082 0x9ac6ec87a1131d) (w 0x3a410e91510876 0x22548bd806a8957 0x21dc43c8acf15ea 0x413c8fd84411a7e)))) (q (q (q (w 0x24a44ad89c31392 0xb4401406b9396 0x13ac4ab8eae8a7b 0x398433c842912fe) (w 0x234443788790fa2 0x261c2f28afd119a 0x21da2dfd1510876 0x47ec2208d3f0d72)) (q (w 0x27744d685e5051a 0x10fc03585050b7e 0x9ac6ec87a90f42 0x36d410e91510d52) (w 0x196c32e824301d2 0x12ac020861f0cae 0x454421d86571306 0x3492035c0e9043a))) (q (q (w 0x9ae8a886a90e66 0x10fc1358ad700d5 0x3a410e91510876 0x3a6600806b8cae) (w 0x460a10ecccd08dd 0x1ac32e865b195e 0x872135c0e90f42 0x23448c184290fa2)) (q (w 0x22cc4588b9f17da 0x4544737888d04d6 0x141401c856f01d2 0x344b3800f0046) (w 0x22e454980191952 0x195c32d865d00d6 0x386200cc0410c3e 0x1ae02f80631f16))))) (q (q (q (q (w 0x3a6292841d1d29 0x1bbc773876d2195 0x1a7c5d8421d8d52 0x9ac2308a3484d7) (w 0xc344e7828d0a0a 0x20a476483c9137a 0x99439b80411482 0x24c42a680191d92)) (q (w 0x1aac07486d084d7 0xd141ef443f802a 0x4ac0338bf514f6 0x4ae293821c80cf) (w 0xb9c10ecc531319 0x212c648806713ea 0x4443f7806f10d6 0x4ac4ba8e9d1f4a))) (q (q (w 0x1ac03a85270f86 0x273c4de8a55051a 0x18a4487894712da 0x90c514826b0c5a) (w 0xe2c3cb8df11482 0x24c428283c904c2 0x99402f830d087e 0x153439b80191d92)) (q (w 0x37c44f1804100c6 0x4ae7438f7a80d7 0x19e580806714a9 0x3a82035c06b1461) (w 0x9ae282869f0bca 0x28d451d89bd124e 0x11845148a05139e 0x64764830d0792)))) (q (q (q (w 0x1ae518804100d6 0x641a2c30d1461 0x16fe01d812a8957 0x289c4ee86fd1abd) (w 0x3d12316ca2b136e 0x195e57a8843068e 0x994564843f1799 0x18c764873708a2)) (q (w 0x28c44fa851f00be 0x12ac00c806b1426 0x1ac2308a3080d7 0xeec70d406b8032) (w 0x17c39b8ec90792 0x18b631689ca8957 0x413c74c91711809 0x264a32dcf9f13a2))) (q (q (w 0x45c44c78f731abe 0x3a6c4ec46b998fa 0x20a64f289ad051a 0x18b432d85430d72) (w 0x3f42558e190d3a 0xf241dd838b1d3a 0x10fc5388faf04b6 0x3b24132805f0052)) (q (w 0x1ac8a887370032 0x1b2a255c0630082 0x150e8a887370e9e 0x9942a184610955) (w 0x6403591511d92 0x18c5e68eaa8957 0xa47648265087e 0x1048a8805f0e6e))))))) (q (q (q (q (q (q (w 0x1ac00c84ab0a3e 0x64035915108c2 0x10fe39a8d0e80d7 0x3f543aa85bf1db9) (w 0x4646c485cd1d3a 0x15c020806b087e 0x27d400c879f0e6a 0xcfc0d186cc80af)) (q (w 0x1ac8c18119037a 0x149422d87530e9e 0x643cf873500ae 0x68c048898c8957) (w 0x91419f81c1033e 0x1ac21f8119037a 0x14943a980190f3e 0x47da02bc4ab00ae))) (q (q (w 0x2cf2122c6ad0396 0x113c122874f0b7e 0x1047818b7901de 0x27d44c6806b0032) (w 0x1ac21f8057078e 0x30b202bc057078e 0x4641f2843f818a 0xf0c14e8735116a)) (q (w 0x1ac02b82cb1e66 0x258c7ae40578032 0x150e70a874f0957 0x141412884d100cd) (w 0x34fa2dfc28d071a 0x80464980670c52 0x2dc36c86d703fe 0x20fc1c682d10b7e)))) (q (q (q (w 0x20943ea874d0fae 0x14143f988a50fea 0x128c5e54067851a 0x349c64985cf1a7e) (w 0x11dc16a8f5d016e 0x70c36181ff0402 0x3aa47a186d90dae 0x26342a1803b0e36)) (q (w 0x19c1738fbd134e 0x20944528c9113ea 0x1fd43f9883f0faa 0x1a7c37c838d0e9a) (w 0x273c0a48505051a 0x284c51a89e3137a 0x25b45148d0f140a 0x1ac2cd890f128e))) (q (q (w 0x15c00c8be71482 0x2dc26740578082 0x24da033c7e70f7a 0x128e018802d1b96) (w 0x27d2267c0c51e59 0x3dac68745bf863e 0x1ac4c681d10b7e 0x133e14a84ce8c5b)) (q (w 0x44d202bc62d00ad 0x1e94316c79b1646 0x196e518801900ae 0x1ae639c81e71a1d) (w 0x445a361c22f0435 0xf1c19c488d8226 0x37dc7dd48a58232 0x1e7c1e5831f048a))))) (q (q (q (q (w 0x15e02b8a309163 0x1f1403380b71ab9 0x305a033c7df0fb6 0x46445283e503ae) (w 0x3a6a45cc3b9053a 0x22e445a49318d3e 0xa1449848b58596 0x4644de8a67134e)) (q (w 0x1cd437d8d0f116a 0x28a4035879f0f36 0x28d45098041140a 0x6402b83b31476) (w 0x26f245aca310cb6 0x284c51a86fb04d6 0x39a47b1426b9476 0x3cdc39a8d0f05ea))) (q (q (w 0x22d48ba89cf04d6 0x196c02b8a29140a 0x15e020806b0032 0x12546d591291da1) (w 0x1aa41e387971cd6 0x1bc2135cf810e56 0x3eec857876d041e 0xbd624a8aa71f72)) (q (w 0x15c035826b1461 0x1b6c196426b8032 0x1643738b38865b 0xcb608c9065065a) (w 0xbd639882f50f2d 0x47541e3832d03cd 0x17320f3c2f51a1e 0x39aa17acfa92262)))) (q (q (q (w 0x3e0439586a90796 0x196e0d181da865b 0x1b6e7c0872b1c49 0x17b66a085ed1bfd) (w 0x14c245ac09718a5 0x22e6567882d231e 0x24c6146883916d5 0x364c0e58b6d0825)) (q (w 0x173c3ed902d0f7a 0x22e40d881af003e 0x251c4878c91131a 0xacc56786a912da) (w 0x1f3c1a1882d0562 0x3ef41a188331262 0x278c3548a130a0a 0x51a00fc9bd051a))) (q (q (w 0x44c48998a6b0156 0x269a209cffd1af6 0x11dc2478413003e 0x273c0208a0505ea) (w 0x57c7f2838b0e56 0xcb47c08d0f02ca 0x87200fc6a90db6 0x302c5df82e7012e)) (q (w 0x23340e1845b10de 0x20e457e86cb0d92 0x7c51d8d1d0bca 0x57c4de89e3051a) (w 0x343c19686db02d2 0x28145148a4100d6 0x1cac35489cf1426 0x45d47c08fe50716)))))) (q (q (q (q (q (w 0x15c13580190082 0x1b4422789f4803f 0x125489486f519f6 0x45d439586a9003e) (w 0x2b7a00fc05704d6 0x15e2e68fd5018e 0x2b246168ecb1ec1 0x2b22067c0cf1e6a)) (q (w 0x147c0b48165043e 0x9ae06388fa843b 0xbd674991411e99 0x104e0618a5d0d91) (w 0x3a5236dd1bf1361 0x208461f46b38d66 0x121c54148339dc6 0x18428f845915ee))) (q (q (w 0x147c2098ac89173 0x2bdc2438ee08827 0x23ee030851f08b2 0x3a72498c0c91591) (w 0x115c68789578232 0x27d24adc51f08b2 0x256c35c844d889a 0x160c4fa41e783ce)) (q (w 0x6428f81e70ac6 0x33a20f3c01f00d6 0x173408c8d0f09ca 0x1c6c4fa8aa308ee) (w 0x147c035801917e6 0x388c46788a7003e 0x28140f38a3b1452 0x3d4235cca350082)))) (q (q (q (w 0x1ac02086b9232e 0x3cd46ea41e783ce 0x147c13589f48d73 0x6400f806b1a1e) (w 0x147c26e86b292b7 0x1e9445c883300c2 0x20cc4988ee30f2e 0x256c77187970f4a)) (q (w 0x1ace0f3801f0032 0x3e040b48b891591 0x1ac00c8a311a1e 0x3b82419c6b3003e) (w 0x1acc4198495089a 0x7a359c1e7003e 0x30fc39c88339712 0x640358d0f043a))) (q (q (w 0x31c56448b9803e 0x7c0358d0f1172 0x113600f844d1173 0x79c2268ee30825) (w 0x28c400c801f1172 0x11364198a308827 0x3a4c30e911b1da5 0x2bec53482070222)) (q (w 0x1840a88731092a 0x4720a8c51f0082 0x343c2268ac902d2 0x104c03581e702a2) (w 0x7e00f80190d66 0x1dd43bc8e9f1f51 0x1494657845a82a3 0x8740b2821f1646))))) (q (q (q (q (w 0x4544538872b1552 0x7c00c87a10f36 0x1b343a78e9483cf 0x3c47b91830256) (w 0x1ac103c00d1952 0x643d08b230052 0x79c020801f22a2 0x1ac5b285c08827)) (q (w 0x1cac5918029089b 0x157c020915114e2 0x1e843cd84130796 0x48422e0c019003e) (w 0x149c292805903ce 0x7c8a884130b82 0x180480a84fb1d5e 0x1e6c2e0852502a2))) (q (q (w 0x29c439587a11646 0x79c00f91510032 0x2aa410341518826 0x1ac00c879f0e6a) (w 0x7c020802922a2 0xb843628d2c83cf 0x3b7c17e801f22a2 0x116c26e8fe91d2a)) (q (w 0x296c0f387a9079a 0x454403580191d0a 0x10400f802902a2 0x34477849a840f) (w 0xa061408b428827 0x10401488b122a1 0x6841c0828089f7 0x121c088804d09f6)))) (q (q (q (w 0x17147d2841300ba 0x1c4c02080290b8e 0x3a742098e948223 0xb6c36741a1801a) (w 0x16f430e8143012a 0x3fa4274805d090e 0x81c5de81110342 0x79c3d483cd0f22)) (q (w 0x3a1452d8e890052 0x454403581510032 0x172088c041003e 0x14942938e6b137e) (w 0x1e448a881110e9e 0x1ac0f387a9079a 0x446020801f0052 0x1d3c7428e891e61))) (q (q (w 0x1e440888b791e06 0x1048a8806b0032 0x4460f38151003e 0x3c0d0874f1c31) (w 0x1ac00c8b230022 0x7c020802922a2 0x23ec781420783ce 0x81c3d487910222)) (q (w 0xa48a8806b03ce 0x4542088c041003e 0x31da0f3c061190e 0x640f3874f0a4a) (w 0x7c088806122a2 0x26bc6af89f6840f 0x2d416a44139f5e 0x1b3409f81c302de))))))))) (q (q (q (q (q (q (q (q (w 0x1094146838d0c3a 0x28dc41c8e9d0916 0x87c2e685c708ee 0x27144ea841301fa) (w 0x18401491510032 0x26bc3c881110abe 0x7c0a882070e36 0x104c4ea44fb8082)) (q (w 0x58c8b982e28827 0x454400c86c7043e 0x11922e0c01f0222 0x23bc0268281148e) (w 0x36241c08059084e 0x45c0868aff185a 0x25fa140c71302c6 0x1aac366838183a2))) (q (q (w 0x1ac2e082811d3a 0x157c030802922a2 0x64742801f0222 0x116a140c04102a2) (w 0xa0427d45c1883a 0x30ba103c2070f22 0x25fa140d1b71072 0x1d3c292852723f2)) (q (w 0x1848a8820709f7 0x3a62103c01f0222 0x271c4d8828d0d3e 0x265230eca071406) (w 0x30ba359c9ab1bda 0x1acc4bc8833a36e 0x45c46c088390d67 0x270c34f88289163)))) (q (q (q (w 0x22c4414c9dd13c2 0x20ca458cfaf0c3a 0x263c4bc9111161e 0x2fec1c2905712fa) (w 0x407c45885cf209e 0x149429386cb0386 0x5943a785030ea6 0x79c2a1838b0796)) (q (w 0x54401480190f3e 0x81c088855f00c2 0xe1600f804122a2 0x25e22a1c44b1d5d) (w 0x45bc4c7897b1abe 0x20a44eb48339f5e 0x3f47d788331053 0xa48a885431d3a))) (q (q (w 0x81c088855f00c2 0x1040a88e891d0a 0x3a72419c01f0032 0x1842a18bcd1d66) (w 0x26042f2898e8a87 0x150c41948b1a2de 0x454400c8e851d12 0x7c08880410052)) (q (w 0xe143c8820702a2 0x371434f88bc8a87 0x261c4bc838d1d36 0x231c6d389451082) (w 0x2134807834712ee 0x36044c1898f12f6 0x3014624916f05ce 0x157c41482070b36))))) (q (q (q (q (w 0x150c281861d0222 0x7c01481511f5e 0x7c10391710082 0x45bc45889868c3b) (w 0x54400f80410c3a 0x1d3c7ae843f040e 0x45441c287910a86 0x1132103c01f0222)) (q (w 0x157c03087970796 0x44400c82070f36 0x13ec020801f0052 0x7c8a8811100c2) (w 0x81e00f8207195e 0x1b3441c81c305a9 0x2b2423b80b5146e 0x3a7410f85cd0842))) (q (q (w 0x104c1c6828d01fa 0x18401489c513aa 0x34e438d89af0abe 0x81c28f81e702a2) (w 0x7c8a880190222 0x8740f380cf0082 0x6408882070a3e 0x135a067c01f22a2)) (q (w 0xf2c24a8c7f2236 0x4463548f81065a 0x3a4c8ca8cfb0ddd 0x81e41d86b283cf) (w 0x263c10388cd0d11 0x420c68e8280840f 0x25f44c78207209e 0xa460291510d52)))) (q (q (q (w 0x1bdc38c823f20ae 0x72c0d1819d0dde 0x171c884848f0ea6 0x1b2c0e181e71f52) (w 0x35fc7f2838b0d52 0x1ea40a88111079a 0x33c7c0872b0f2e 0xa4035801922a2)) (q (w 0x302200cc041003e 0x5fc887401f8cba 0x33e34f8d8680d7 0x278c282828d1c5a) (w 0x284c4de89cf1476 0x2a647d78a05146a 0x1eac323830d0e6e 0x28c402080190f46))) (q (q (w 0x64323834482a3 0x87c345856283cf 0x147c00c86470b8e 0xf247648a30840f) (w 0x79c4e78d5f137a 0x278c37d820701fa 0x1e8c0a88a351476 0x54600c86470f56)) (q (w 0x31d20f3c7370f2d 0x79c51842819fea 0x54600c864702a2 0x5947d48a95219d) (w 0x64323879b0bee 0x171444685c6868b 0x1d4c2e343859ff6 0x2e7c1a085cf114a)))))) (q (q (q (q (q (w 0x46400c86471752 0x10863838d9e8827 0xe1221fc3c30f35 0x195a1c2c0190c8e) (w 0x682226c0190c8e 0x643238011001e 0x135e2dd8a308343 0x1fcc0fc8283067d)) (q (w 0x1e7c38d869f154a 0x233432383c70232 0x28d420988cf114e 0x1e8c51d81511a1e) (w 0x281450985050032 0xa346a644138082 0x28145098505137a 0x1bec0208e2d119a))) (q (q (w 0x278c3d18a3b146a 0x3daa27dc0190f56 0x343c27d898d03a2 0x28c420989cf02a2) (w 0x357c61689bc8827 0x46456489cf1ec2 0x3f45508163022e 0x1bec2098207043a)) (q (w 0x1eac3d189e31476 0x343c51a80190c8e 0x33c3b2411782a2 0x44ac4f183470df6) (w 0xd1451d8a350032 0x467c4e789bd051a 0x5446878117003e 0x1045028a130a0a)))) (q (q (q (w 0x33c10e8c74819f 0x643238d0f022e 0x11ac4fa40cf82a2 0x1a3410f84f51c42) (w 0x269408d804b0d16 0x1047dc88a9070a 0x191c39a879f1042 0x33c07780190f56)) (q (w 0x45c122898c822f 0x16fc4c64117819e 0x135c51880cf022e 0xf2419640cf819e) (w 0x43f208bca311f02 0x3ee48ee85cd21b6 0x1cc400c8647154e 0x1d3c68e4151892a))) (q (q (w 0x36d47a84207889a 0x191c230421d819e 0xcb65188019019e 0x23144d3829b17dd) (w 0x70c0e58ded1eba 0x3f943548d0f0d96 0xcb43238f811afe 0x1cac103898d1072)) (q (w 0x26f4067828d071a 0x273c3d589e31476 0x28c400c87a3043a 0x640678647022e) (w 0x33c5f58a30822f 0x45e08b80190c8e 0x1e7c03081110799 0x191c03187970f56))))) (q (q (q (q (w 0x54400c87310262 0x33e51880cf022e 0x1aac366916103b5 0x16ec74e821f002e) (w 0x243d381e71afe 0xa4323915122fe 0x44600c8041019e 0x1d5c2c98da512fd)) (q (w 0x439c08885250a4e 0x45440f383cd0b76 0x10401486470f4e 0x44600c80cf0012) (w 0x32c408bc74f0d99 0xa42af8b850342 0x45442dd81e722fe 0x191c3d387970082))) (q (q (w 0x45a098c0cf0032 0x7c0d08cb104fe 0xa48bf80090222 0x1048a885bb03ce) (w 0x6432387a70f2e 0x27d2004c131019e 0x28ec00487b91ebe 0xcdc83990028033)) (q (w 0x185c3be8233047a 0x10cc21b906f1e26 0x3e143f88e1f13ea 0x247b4868717f2) (w 0x192432285f30a32 0x3a442c5903e803f 0x6451d85f3003e 0x7e2fe8da28033)))) (q (q (q (w 0x3e8c00f86870f71 0x6600c8a3b0012 0x41bc1ea8ff91205 0x8cc19e8d950676) (w 0x242db88a11956 0x370c1238ba4803f 0x142c3f48ce10fae 0x236c46c88e117b2)) (q (w 0x269c8138bc7050a 0x281451e89bd13c6 0x28d434f890f128e 0x7c3bc834106d6) (w 0x243dc861f2176 0xb5405a8cf2803f 0x8042848813038a 0x1f7450986d903fe))) (q (q (w 0x236428185051076 0x1c741468c9b11b6 0x273c34f86f91226 0x28d451e89bd20fe) (w 0x1064878947140a 0x187c004801f13ea 0xec7388e0a803f 0x1b644d381f9060a)) (q (w 0x236443d87dd050a 0x2f1c38e8505039e 0x284c687869f0df2 0x281451a8a3d137a) (w 0x19244fa898d0082 0x2400f86430c8a 0x28c451d80190c3e 0x1ec42fb890c8033))))))) (q (q (q (q (q (q (w 0x10cc783805c803f 0x1b3c0e585fd213e 0x240c335908909c6 0x382423b85fd1a4e) (w 0x2451e871d0fba 0x2a42020c519146a 0x401c5c88cd10106 0x19545c58575156e)) (q (w 0x27d44c6804113ea 0x382423b85fd1a4e 0x187c5e388d90fba 0x28d40048a3d0e3a) (w 0xa3c64940418a32 0x29042828d3f0fe6 0x281443c890f1426 0x13b427784828107))) (q (q (w 0x209c43182730e8a 0x80467085090f8a 0x273c1468c9b03fa 0x36f47c58ee51672) (w 0x2e2c68791fb0486 0x263404186590caa 0x28c40208a050a16 0x243c1ec859b1452)) (q (w 0x1be434f89bd128e 0x382446e88af11b6 0x23643ee8aa503f2 0x28f438e861f178e) (w 0x269a020ca350012 0x2cdc5028505233a 0x17dc3d8801f1426 0x1a7c46d80410c86)))) (q (q (q (w 0x28f44de8a3b178e 0x6430f8009146a 0x7e06a85688033 0x53a020cff71e99) (w 0x110c2a940839076 0x1f04028850f0c52 0x1460e288131032 0x3814058823d0099)) (q (w 0x35ea058c2970586 0x12f434d40cf8c16 0x5fc62940d58eea 0x34208bc0bf0223) (w 0x3dfc0264131802a 0x60c25c815186e2 0xec451847308e2 0x2c7c1fe41a18616))) (q (q (w 0x18c02f827903ea 0x319c2e88a20840f 0x9ce2cc8a30843b 0x37d216acc670ecd) (w 0x167c05f80591e82 0xe7c068432d9e0a 0xcb40f183fd077a 0x3aa406d8583040e)) (q (w 0x376c06c830b0076 0x3734514432d84e6 0x233443c8a1f1426 0x2d41a2ca3b05aa) (w 0xcb41a083750012 0x160c2c785950ada 0xdd41a2432d8b32 0x2419682c90682))))) (q (q (q (q (w 0x16642b680b50616 0x160c2c780d90b2a 0x2d42e58344865b 0xb0c1c1856d0682) (w 0xa6c047808b16f6 0x166421884bf006a 0x3aa42c1858f0b2a 0x364139830b0076)) (q (w 0x23e279846e806b 0x78c3664385889e 0x1647a083fd0896 0x81c2cf80bf02d2) (w 0xec75480db0592 0x81e06c82730616 0x112c7c185250689 0x2d405f80591e82))) (q (q (w 0x73c13c81f4868b 0xec01a83848827 0x2dec860403584e6 0xdc45ca80d10536) (w 0x1b343a88fea8887 0xdc422182c903c6 0x16642cf844f006a 0x36406d85830b2a)) (q (w 0xc2c1398413065a 0xd141b840358076 0x184103834106ea 0x160c1398ea9006a) (w 0x15b42cc85950b1e 0x13201ac30b0076 0x11c425c8371223a 0x228c22580ab08e6)))) (q (q (q (w 0x2fc0b4817f00b2 0xc2c01d8ea9006a 0x2cac59080d0817f 0x2bc05184db0836) (w 0x167c22781a108e6 0xc2c01d8413017e 0x2b3451840bf806a 0x3e4201ac0bf006a)) (q (w 0x2fe0da829906ea 0x34628385051415 0x366068821d0a65 0x2ac0d0c1831145) (w 0x130c30a42078616 0xcb62188470843b 0x1341a2c1b91905 0x2fc038832d0837))) (q (q (w 0xd407b80a3040e 0x28c2196c03b0616 0x112c1ba80e50f5e 0x5fc223801104f2) (w 0x3dc05180bf00e2 0xd4521803b0616 0x2c7c63e8a3081cb 0x4413c844b01ca)) (q (w 0x1c4521817f088e 0xc2c07b80a3017e 0x2fe19680350076 0x39633280090cd5) (w 0xcb607285210acd 0xd407b80af1ce5 0x3a221c03b0616 0x110a0e3c1b5038e)))))) (q (q (q (q (q (w 0x290c0bf8b7d065a 0x71c869803b006a 0x3dc0518b7d01ca 0x290c0bf803b0616) (w 0xcb601d8951006a 0x3d941fd8f1d03c1 0xec5188b3518aa 0xd4521817f0616)) (q (w 0x13cc20d41e180c6 0x81c01d844f08e6 0xcb401a8b7303c2 0x15a4224909483c3) (w 0x25c5198a0e840f 0x71c10380390896 0x2fc19681e102fe 0x3dc0518b7d015e))) (q (q (w 0xd4521803b0616 0xec5be81e12382 0x71e13980bf806a 0xc2c055818318a5) (w 0x111c04741e1806a 0x1df2047c4310022 0x81e1ba84bb097a 0xa6c0bf808f00e1)) (q (w 0xec5bd8c532242 0x9ce1ba80350616 0xcb63a88753084d 0x1c4225843108dd) (w 0x104c10382730146 0x71c185803b1d52 0x1c60f08345009a 0x2bd406c82d5140d)))) (q (q (q (w 0x1d1445688ab10de 0x9b476a83411f5e 0x160c659888f0582 0x71c185803b1d52) (w 0x1c42ca8a29068a 0x2fc2b685990b1e 0x101c1de87b4840f 0x81c15f81e307fa)) (q (w 0x149447586cd0e36 0x1aac0478fdd065a 0x1c418584130b32 0x13ac2c785950256) (w 0xec0e3846f097a 0x25c0f08345009a 0x23c08880bf01ce 0x2fc2cc80351152))) (q (q (w 0xc2c01d8ea90826 0x7841a2804d038e 0x44621888a8811f 0x444047844b1151) (w 0xec75480bf0b32 0xd1402681c70616 0xfd4161408f83c2 0x23c051839e8223)) (q (w 0x1cb47cb42078616 0x1664038858f0b06 0xe1421480bf0b2a 0x23c0518117001a) (w 0xd14026830b0826 0x9ce01d81c703c2 0x33ec13986f11f2d 0x4440fa820706be))))) (q (q (q (q (w 0xe1409584290982 0x45c0068c53089e 0x1654047829b0146 0x71c01d830b0826) (w 0xd140268583006a 0x163c2cc807103c2 0x28408b4035817e 0x34429940718616)) (q (w 0x1d52047ca0512aa 0x3b64043846f0d8a 0x6fc02380250112 0x448c0b4858f01e2) (w 0xfc40fa8cb31952 0xc2c209803507de 0x1e2c51e40bf8076 0x1c401b411191b2))) (q (q (w 0x9ec0df40379952 0x1d52038c1f503e6 0x960128089010e 0x315c0888acf011d) (w 0x23ac095871b0b92 0x9401b81430896 0xef405f8c550716 0x3c404b816502da)) (q (w 0x1c4654816902fe 0xd401d830b0826 0x236c437808e804b 0x3a7462b8a3d1226) (w 0x943a786ab0d52 0xec40e880bf18aa 0x25c0b2816d077a 0x32a40b4817f01e2)))) (q (q (q (w 0xc2c209803500e2 0x112c7a340258076 0x9201bc4732246 0x15b42c785830b2a) (w 0xec1858413006e 0x200c0008444804b 0x21742828cdf0aa6 0x5ac07240018f9a)) (q (w 0x1c6763849a806f 0x3d0a043ce3d12fd 0x1192047cf2b01be 0x32ac79140bf8d52) (w 0x45e1aa895c8223 0x306a0e3c6a710f5 0x7863bb877506da 0x288451585d1140d))) (q (q (w 0x3247d0420798ce 0x1de43888c1a84e7 0xd166b88a2285ab 0x1321cfc60f0871) (w 0xa8c24843efa052 0x26dc1cc8ba28837 0x1e12213c9a113ba 0x236a21ccc312046)) (q (w 0x9765ab839904ba 0x110e6b68e7d0671 0x11364f285db13ad 0x276a230c0d1186d) (w 0x27da241c9b50732 0x246c81144919b7e 0x1c6c21c449b93a6 0x118406889fa8973)))))))) (q (q (q (q (q (w 0xcdc0b28db681a3 0x1a7c83c4461867a 0x13d637b876489af 0x13ee67c800901a1) (w 0x2d52284c6351a7d 0x41f47e2450b8c56 0x38da2a1c5191f92 0x75c65f455f9596)) (q (w 0x16de3a785251eba 0x283450a85d51415 0x3e2c02e8f028b77 0x3e6a2dfc6ad1b12) (w 0x75c365461d8532 0x191e1a082768c53 0x1fc232bc0470c31 0x244da465d8b12))) (q (q (w 0x199631586211382 0x12fc20b90930099 0x19ae65581450d5e 0x1a263d985930ebd) (w 0x1e0a345cedb0d99 0x30ac10e44cd899a 0x15840b591fa8d1b 0x1c1e3028c468d67)) (q (w 0x38d23afc57b1635 0x12fc60147cd8b22 0x1a9443d48038a8e 0x83c77348278a1e) (w 0x181c2a24829808e 0x217627c88f09067 0x389c303823f14e9 0xba4142811690c7)))) (q (q (q (w 0xa744e641178732 0x44007800d206e 0x141c5ea8e36911b 0x22a62cc9182914b) (w 0xe401185992381 0x19bc0078011001a 0x164c8c14039a306 0x374431a8be29157)) (q (w 0x259c4548af2915b 0x1a047d048a98072 0x8c2cf82a90622 0x22c6008800f001a) (w 0x22c444183070eb5 0x44007800d1092 0x22ac01c89670f4e 0x22323d3c03912ce))) (q (q (w 0x21263d388a905f6 0xc4434085971f41 0x3400880230b3e 0xaa401c8967001e) (w 0x165c07b42a99a22 0x92408b80970622 0x1eb44598d111092 0x6c015859f0552)) (q (w 0x3c00680330046 0x22dc01c89670022 0x6e3d388991152 0x3401183072379) (w 0x220c4548011001e 0xb52006cd110036 0x348c33e400f9502 0x6e535877c8023))))) (q (q (q (w 0x7c2011c00d1a1d 0x3c0f0402b845a 0x29d40678776801f 0x193414040338f46) (w 0x7863818c4c8073 0x7c665f841f0d99 0x4162124cf171c15 0xa062b68c4b1696)) (q (w 0x312a154c53313d1 0x12ec14082a90b32 0x86c87c804d097e 0x43c4729819f045e) (w 0x1eb42d680fd067a 0xb0c05580970582 0x21bc14b836b0612 0xa0646c886711b6))) (q (q (w 0x1744043916f13d1 0x21e184836b0fc2 0xaa64f6916f1309 0xc243f08029010e) (w 0x339c505408786d6 0x21c140c28113fa 0x3443d08c57012e 0x1eb414b82c31696)) (q (w 0xc241b587e10052 0x962043c8db10de 0x16b43fd80fd22de 0x236c43780d10a22) (w 0xa450c88d910ce 0x259941a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,465521898161861763160137338280847079505926),(2,56494198007217252920441580942581473284),(3,9445872513348911431893),(4,2089179),(5,71938207566063035659657382),(6,136903023509662),(7,1153060608600187067),(8,479133691420904558971121947599166066884614),(12,9150639025482987126908),(13,1139539913106489500),(15,8191327264457341706377),(17,13825851550),(18,571991169893429535729608106146),(19,12080996517),(20,136903896236219),(21,6383343657959659176072),(25,1148557009039925429),(26,110513872085161),(27,1008928926440472727),(28,1153061707440644271),(30,13423149193),(31,15089778950057228369924),(32,8707921669112951423141),(33,16711950519),(34,1144037462735388731),(38,13691617436),(40,3813559473130374518498295806749257240456249348),(41,37782547861691507384213557),(42,1144051209248342203),(43,70730351788231063749517466),(44,106663500832914),(45,106664373272722),(46,113812473921682),(50,12886352043),(51,140706207402770414577313733230421839910680591713272024777334243332),(52,8670969634171584471212),(53,9445602264932790116511),(54,6936804533563573993620),(55,1008911880453079196),(56,8634116682268498550978),(57,8671010170415783207082),(64,126033542186047456325828627),(65,51676314511662925474841643075430825988),(67,948339752911685530918072000609),(70,1148518522038804630),(71,4685773942455814290549046789873830),(72,905320293467472036),(78,1243022086335799314),(79,1243039678521843730),(88,71636714043979869497786549),(89,114912791199944),(93,1252030385236402194),(94,1252047977422446610),(95,9187537021625664159913),(101,1148518521434792083),(103,1139534415615467701),(104,119861130461267),(106,77380587521268441148924064),(108,56497301542742076772539275214978719764),(114,1008928926440472734),(116,67103463558839744693780626),(119,140203236384963),(136,9445872497955345768629),(139,2576175524320657438197634274738180),(142,1148554260193722558),(145,16711852232),(148,3858156880637391879129872562009310750438457350),(149,8265096219756802392200),(150,11806208975238511067165),(152,963877534856102039),(153,96717644530287048760139807),(157,67707815851241258546897054),(165,29231214808626033813761762493379106538569716686866),(166,1297089471455658007),(167,69787045954232404243156014271750520836),(168,61662338072320388378099860),(172,115463853326510728799469599),(174,67707815756651370304929928),(186,96717644530288698296041501),(187,479174399089127653800099735076773168381956),(188,1297089471455674396),(194,1013420429225042077),(196,98967590600869),(208,65289410719603501168828564),(221,94569275629730),(222,70729318639943150436868250),(223,98967590576290),(224,105564995961004),(226,161631296610338),(227,1878059873988919331),(230,7121298996998348071081),(233,959377234837668009),(234,9187519005030279184585),(237,819750800968704162),(238,1035927981128999074),(239,1035927981531660455),(240,208915598680155),(243,1153061707843354799),(245,127008761438415),(246,55617081735402543207702664),(248,8523413693231504359590),(259,1135030266031145053),(264,8744752085973725454484),(265,1058459173606678686),(270,8744765618765524795548),(271,8634076146023964139674),(274,92367500042293),(275,792374714829109685930913316909),(276,1040455772361220254),(288,572025879535534172),(290,127007485927587),(291,11806208974138999431207),(292,5131989428407414462479049675735186),(295,5152304035938248087357152946274450),(296,11437481256048577101871),(298,128452426897000134244384806),(300,34987472191314267577466294595630078482803440975892),(302,4685896368825018261526),(309,999917328870744223),(313,534855084556336815276242911368),(314,9408686257138100986029),(315,4686036005155095937084),(318,97318457409704),(319,131404995747998),(320,2348037610289759727437694047624491662851191006022915997716),(324,231452701007907),(339,8670929088578986623156),(340,16711893082),(348,102266259726501),(349,1121515067156111509),(350,8781690634856161411230),(359,767590531287203668070379274278),(373,927847638929694901),(378,623992812456870778963452518586),(390,1148544913472184495),(395,115759259409573960326201403),(399,9408879922918737764521),(406,909835989534924979),(418,127248814442283159666745394),(420,12765570287955625025562),(429,208915598319661),(440,112163139592373),(444,1139541013624791229),(448,127007016280231),(449,14228742341),(450,8523328119890110873736),(451,4686036005156035477596),(456,7121298999197572677802),(458,11806208971939909066784),(459,11437373174605322559519),(463,9335047913926093742274),(464,16912810093),(466,210015244214319),(487,1144019871287689398),(488,1121514519010992287),(491,75262569062031781549850772),(493,63477776521376308217160526550167724093),(498,70729171052474814881349786),(501,69823804839829100253487270),(503,61662153604879651886669980),(511,71939757254711858424995998),(521,8523265057948710543496),(525,846779545894019226),(528,208915598581837),(531,767590531287203668072459927574),(535,1459212463857246274),(540,14094177265709348806766),(541,129208119845033),(542,1139547609687924923),(543,1153061707239088311),(545,623979815249778180857485541525),(546,179225630400578),(550,9298113881829974696000),(557,963883583378350274),(558,1035945575865442498),(560,628945780359091657592909742250),(561,37782990633100968016298044),(562,9187519004478375608489),(563,75263048758445790094237862),(572,16711852225),(577,8043645207329901330495),(584,102767992727026588623478804),(589,1144019870952112191),(593,1540348726211158023),(597,8781690634859181662377),(599,126034501605920164077453380),(604,14094388938190638989439),(612,1144037464950333535),(614,567654461237022866989639338716439488102406),(615,104465887043743),(616,12618072894360322195535),(617,8523265061247782371497),(619,8633941017688607055935),(620,1058472921193111721),(632,1513262256791076940),(634,208923115102268),(637,117661972283475),(638,1040455771756970130),(639,139104932602025),(640,1139547610761666747),(644,103367843459921467104993350),(645,38386973837479377619173438),(650,14647124667723489001476),(660,981902380739748003),(668,12544348973408136634373),(670,23576045938027306615455760),(673,345765769254354698699989356508154992803986),(680,102762089260012943998222359),(684,312067686222455308061755842814345534067113856258326532),(687,15237582615369187074103),(728,12765709898993914953754),(731,8523382168034112766135),(732,1040445327000658083),(733,9298167939327274491990),(735,1071983720142487698),(736,963883583579685063),(737,2535462151401982389519270893846550),(748,102762052371028396944760900),(751,136904298733751),(753,12987079838376353505357),(755,102762273731957281459183645),(758,117279824591111735830773764),(772,123709890928812),(777,1135030266232520916),(779,112161730027669),(782,127007687352483),(788,1071983720075288739),(790,9445881519999215714497),(800,63473212902461088240154199512083202054),(803,6973441285741746045020),(811,9298167940976811278509),(813,819750801170038951),(814,1121520016971964564),(817,1144037465621479638),(818,819708464871432246),(819,77380587561800836184490164),(821,1058467421688979645),(822,1040453574143418569),(829,58490109069150131256158564355878387800),(831,38094199978326399277239915251256021820046525554692),(834,8781717661403473027242),(836,1121520015763841193),(837,72241841135658526653612194),(838,8744810656411267317972),(839,1071985917353828522),(844,77379554490087314837536928),(857,8523413698179575169175),(860,77077839584549566758142111),(861,11363685296194319745077),(865,1053937981793280162),(877,767586904509744824182049849366),(895,517250301749835605491336490396707723460612),(896,116561185939540),(898,17181909160),(899,68010268680586249377489056),(900,995415377235370130),(901,208915598680141),(902,208915598417965),(905,16913375466),(906,71939757254703061325463722),(916,102762089264516544363667485),(934,237501088940082),(943,8523409194030191943830),(948,20771418766623103065175181218470658098),(949,37782916774043986510127124),(953,9335174003719872667816),(964,14093884489946221781051),(970,8117553799512148492474),(974,9445881512851785916591),(990,14351864145614343290884),(991,9335110951675620638893),(992,14499438098204019703812),(993,1769969080590188548),(994,14647012050793696116740),(995,14794586003383372529668),(996,14942159955973048942596),(997,14794631044877875544068),(998,16711852201),(999,1764780104064937907077560326832147),(1000,3514721),(1001,3481957),(1002,3514709),(1003,3547457),(1004,1148557008100139191),(1005,14315015698961427202052),(1006,3416427),(1007,14610163604140780027908),(1008,959370087273791669),(1009,14942204997467551956996),(1010,124824616366432827151122451),(1011,14351918195407746891782),(1012,3449141),(1013,14610172612439680614406),(1014,233103042428978),(1015,227055728476210),(1016,1013430327178862740),(1017,231453774987314),(1018,235302065684530),(1020,2285845),(1021,1008922878186037335),(1024,3252503),(1025,75263602232841540619313300),(1026,3186971),(1027,3219739),(1034,3252519),(1035,3285287),(1037,4612100385330925314068),(1038,3219755),(1040,932350688801276086),(1042,3514711),(1043,1878059874324602930),(1044,9335124487216131694765),(1046,3416373),(1047,127008760971335),(1049,9335065929974743187604),(1050,3547445),(1051,16711852213),(1053,3449143),(1055,3547447),(1056,3383611),(1057,3416379),(1059,136904298897601),(1064,8634112169872106864802),(1065,3383643),(1066,3514715),(1068,3187015),(1069,3252551),(1070,68010047306142167665787016),(1071,3187019),(1072,3219787),(1073,1148557008301629613),(1074,475426708156490181922646114440),(1075,3416411),(1078,29319919505400516070252573),(1079,3449173),(1080,999917878962200774),(1082,1720444884026400827),(1084,3449175),(1085,229254751731762),(1088,106664641708178),(1091,72240918645324756391542920),(1092,1947341606001797778061369811271684),(1095,869297544769216676),(1099,124258908283027),(1101,3416421),(1102,3449189),(1103,999920078253678739),(1104,139103053766828),(1105,7969898764534040232084),(1106,2576106207840035062536018516779063),(1107,3481963),(1110,4685968440714922221590),(1111,3481969),(1114,7416419872882147115029),(1117,1071985919098699949),(1119,6789217068525479542932),(1120,124259109609619),(1121,9298230999068712730826),(1124,572025879535271996),(1125,9298230999067840258243),(1130,25703719004),(1131,968378385838825619),(1138,972894631594852509),(1139,623989487689483388551901577412),(1140,945859288190328995),(1141,130857387475139),(1144,65289853509026811628535944),(1145,129206912049330),(1151,129206710608035),(1155,1720444882952609847),(1157,14094177265709348806750),(1160,9445872512798752776298),(1163,1135019818925662388),(1164,14094177263506634293307),(1167,8634085152667758051421),(1169,1035950524204638402),(1171,138555110015085),(1174,8338932739496235008195),(1178,8670987650768714547362),(1180,589329282504779927391449628818),(1183,8818561578617231671459),(1185,7859182271295569412253),(1188,1071985916682657955),(1190,8375794705192021311634),(1192,1004421478052601992),(1195,579423041849166354041236054175),(1196,140204444229801),(1199,210022760964158),(1201,1071983720075174051),(1202,7969952822025031983255),(1204,7121298999746992873631),(1205,127007687401635),(1207,140204444393665),(1245,14094366420192233250910),(1294,1148540514955976878),(1303,115461049885357061880930398),(1312,1117015867253227609),(1313,7969898769481842557078),(1314,6789217068525546659988),(1315,1040440377856123049),(1316,8523413693780588945577),(1317,972895731106496695),(1318,1040455772025462947),(1319,7969817691493806293128),(1320,1071986469458452675),(1321,210564865810485),(1322,14462598659850004201478),(1323,11437553318590417379366),(1324,1582191371073917402547305542893572),(1327,8523409194030192017609),(1328,1711436585125814325),(1329,208915598417973),(1330,1720444884026351671),(1331,869299194237984922),(1333,139104127639708),(1334,1148557009912447166),(1335,7416460409127956734121),(1336,1148557009912447198),(1337,3383607),(1338,1148557009039925468),(1339,1724175665335251888982071854546948),(1340,1062978719374139562),(1341,14499483139698522718212),(1342,145655974592827369775372087065332959723524),(1343,8781708649255677542556),(1344,1139541013624758459),(1346,28413151358217949832331284),(1347,69958594530104525375331509517569540100),(1348,129208120131762),(1349,8781708649257825427661),(1350,544759813722670512407171031194),(1351,1117015867520950365),(1354,140754468577483),(1355,1139547607875961019),(1357,103366625961301253502320662),(1358,1342104578082299938),(1359,37726237701609613682603340368872850858710633857028),(1362,199018987479082),(1363,1071985917487964323),(1364,1148549312122773662),(1365,8781713157803979694253),(1366,1121518367436087446),(1367,623992812530671267157087068330),(1368,7121298996997744017558),(1369,1121496924677259414),(1370,116554340130821),(1371,1040449725718405270),(1372,1040455773166575782),(1373,38387453335714659312222246),(1374,3137879),(1375,1153058408301600951),(1376,1387139475112869893),(1377,1148557009039884481),(1378,139104932602039),(1379,1711436584387829820),(1381,3383679),(1382,136903694655657),(1383,3416405),(1384,1866199586675567109017255218135060),(1385,1040432131384615062),(1386,139101912703165),(1388,139104932602040),(1389,209465488818238),(1390,127008760971375),(1392,1148541614467752086),(1393,8438017250203577189429330403844146),(1394,14093884482799194873915),(1395,1148524020402397338),(1396,140754200223945),(1397,118211795796118),(1398,140754200043701),(1399,38388006945207401260163094),(1400,136903694672053),(1402,3416445),(1404,8117540287063797637315),(1407,1121500773102297238),(1408,1531272257656758277),(1409,106115422937238),(1411,210015244501071),(1412,15237582610421116452943),(1413,69822550461232087735541896),(1414,136903493492920),(1416,855787295844245658),(1417,210015244378174),(1418,9371950397727291392174),(1419,5152207466035754578351618797060250),(1420,8117540287063797637321),(1422,999917878962176183),(1423,113262516822174),(1424,1071983720075550921),(1425,1153061707843354831),(1426,1153061707843297487),(1427,1720444883154165822),(1428,1148521271623344282),(1429,1071983720075288745),(1430,1071985919434088617),(1431,37782326334113491792052244),(1432,169882935853116),(1433,17181909081),(1434,136903694672041),(1437,25502392412),(1439,71939794188723605458084010),(1440,12765583798754507153434),(1442,25502392380),(1443,1139540462392680636),(1444,16711868600),(1445,16711868597),(1446,127007687368867),(1447,5),(1448,3383639),(1449,14130629347210840129606),(1451,1720444882952658999),(1452,14020088499305101926453),(1453,17181909207),(1454,14093884482798926438455),(1455,3137917),(1456,4686036005156035461182),(1457,130857656180934),(1458,17181909173),(1459,14093884482798926389303),(1460,136902688063546),(1463,8523224525002509672598),(1464,1058472920119468213),(1466,8302007728900203421846),(1467,7932928714643804070051),(1468,8781690634857973399710),(1469,9334921797192333541524),(1471,37782326356634788598030358),(1472,1153060607526183069),(1473,127006881947811),(1475,105565801291950),(1477,16644759751),(1478,7121298996998348021926),(1481,8523224525002375504008),(1483,38388006954229444257472567),(1484,999920078253891738),(1485,470968576149796767899684002923542193684484),(1486,1711436584052072501),(1487,208915598762076),(1488,11806208973589176557600),(1489,11437274093764252966934),(1491,828761849185206333),(1492,208915598762044),(1493,14351958748145626693636),(1494,1121499673590669476),(1495,11437274092115052650518),(1496,29622150964808873643917362),(1497,140204713124024),(1498,1720444884026662999),(1499,140204713124056),(1500,127007687467186),(1501,127006882062499),(1502,1071983718196240547),(1504,76776087826061567611805865),(1505,9187302805307043135638),(1506,67103500542403732950991004),(1507,210015244607582),(1508,12986944727088997507152),(1509,12544200349672563974212),(1512,7969961814379067605128),(1513,1071986469458731210),(1515,3137847),(1516,38386863053415099488682022),(1517,136903627710648),(1518,72241988714110318246510746),(1519,12765845008632473411666),(1520,11363487116369903132708),(1522,37782510954696409776357408),(1524,124258908332215),(1525,1153061708111864030),(1528,11363464597822077575204),(1530,1582216135617654155650000949919748),(1531,128656686538949),(1532,128657827389637),(1534,8338874184453332582580),(1535,8191322758108935610527),(1537,1121517267924459668),(1538,102266796671027),(1539,17181909161),(1542,11437274092115052650534),(1544,106115154460831),(1545,12544222869869724082244),(1546,923343489412317364),(1548,65289669010055928265121957),(1549,139103322218668),(1550,139103053717676),(1551,8523364145387923792055),(1552,1720444882482872351),(1553,1720444882482815007),(1554,15495828025202067570717),(1556,1153060608599883932),(1557,15906717853),(1558,1040435979809480854),(1559,11437260581316170539046),(1561,11585127268431583174682),(1562,8523251547150365376681),(1564,71032730776550515221758147),(1565,9187518980837935972488),(1566,4340930869585178568059667085959238),(1568,11364045620448124641330),(1569,1058450378654703779),(1570,828759099801927717),(1572,16711753912),(1574,1711436585126076507),(1575,1121506819476553878),(1576,572016533485207614),(1577,7416419872882147115156),(1579,1144037465285902431),(1580,128657088421972),(1581,5111746643766348564519088959619178),(1582,71335294344894647226482863),(1583,1071985919434350793),(1584,140754200223928),(1585,572025879334207580),(1586,69826169618494),(1587,1008926177526521949),(1588,12617996334815991488582),(1589,12618144953603694714950),(1590,1720444883153960991),(1591,1720444883153903647),(1592,1071985919434211494),(1593,1711436584387518493),(1596,1004406083547447455),(1597,8154316667875466035357),(1599,1062978720179642575),(1600,8781690634858913194150),(1602,130857387516099),(1604,8523251548799699968169),(1605,8043744285420178628660),(1606,8633891473697612832933),(1607,7527113854721228750996),(1609,337809006997422084),(1610,104575662488404121520398365),(1611,188186230407953749620159545348),(1612,210563054059570),(1613,4685914399168258334775),(1614,14020660539480503435444),(1615,3456766605433942619774236396823993001365864454),(1616,139103993340097),(1617,445897599560597508),(1618,17181909175),(1619,10441154401987918348292),(1621,15906611389),(1622,1878054926186668085),(1623,17181909193),(1624,131405465313438),(1626,1153060608600088769),(1627,140754200207561),(1628,15121510078609214046209153087049875460),(1629,3434429106416450869539447017735310892685377540),(1630,1747442836787339282),(1631,8523413693230766112934),(1632,38387453497865138430500917),(1633,11437553315291949621270),(1634,8265136760400524181693),(1635,38365611197765780921311502653806152128594427559940),(1636,968378385838825650),(1637,628943363761993171978040287433),(1639,16711852215),(1640,1139531116745236628),(1641,14351949740946371952644),(1642,4685968426419324624922),(1643,1720444883825025079),(1644,9445737374571684036767),(1645,93090424349583742737989661),(1646,990910129817403540),(1647,12617996333166656921622),(1649,8634080632029593223327),(1650,1071986469458731178),(1653,999920078253867035),(1654,16644915299),(1655,1252047977422446613),(1656,8523364145387386757278),(1657,1040449725517078678),(1658,1040449725517078711),(1659,106663500800151),(1661,102266125508775),(1662,1144042963245850720),(1663,12618144956902162472982),(1664,12544200349672429494291),(1665,990910129817329860),(1666,119988322814695694584037380),(1667,69823804871354847736512678),(1668,12617996333166656446483),(1669,208915598368821),(1670,12617996333166656397331),(1673,1121517267790217364),(1674,1270064574820999191),(1675,13624737989),(1676,8154433759264740901000),(1680,8117526774614708166811),(1681,23576414872910430543773702),(1682,1071983720075288751),(1683,990912328639266975),(1684,130857387614403),(1685,15385007945872021471258),(1686,124259512279187),(1687,129206710657187),(1688,129206710624419),(1689,1053954476615459010),(1690,8265114234705067671688),(1691,1720444882952659003),(1692,9187519002281500098761),(1693,16711753911),(1694,179227039744071),(1695,12617996333166656921670),(1696,208915598368813),(1698,136903694409877),(1700,139104932864201),(1701,210015244238895),(1703,136904298799297),(1705,139104932864216),(1706,16980582625),(1707,9445746397716005167297),(1708,11806208975238779568175),(1709,29622077177831479294066738),(1711,4612172442925231693850),(1712,14056842373115293614154),(1713,1148544913002586302),(1714,1121500773102297254),(1715,229253677752355),(1716,1148521271623344298),(1717,11363640238757300838436),(1718,855786745484386458),(1719,8744603470484557111450),(1721,8117553796212875288733),(1722,9445872493556225515707),(1723,170980635459634),(1724,242661033077579106528583368726),(1725,139101912670389),(1726,959370087072440498),(1729,990912328840634522),(1730,581901641568073349944506171554),(1733,1071983720075354287),(1734,17114800353),(1735,14093884479500391555127),(1736,16711950517),(1737,1751954682080706564),(1738,1004406083547381919),(1739,93696436785893249061896230),(1740,1062978720179380399),(1742,16711950529),(1744,63477654977974575030106340879084773458),(1747,37782916629923850497703956),(1748,139104932864215),(1750,210015244607550),(1751,117111679975573),(1752,314464276250909056229360156710),(1753,140204444491992),(1755,9372022455321329320094),(1756,218256145440802),(1757,119860593516741),(1758,1071983718196175017),(1759,12544348970109601751060),(1760,1711436583985127484),(1761,11363464596172608692259),(1763,105565935509676),(1764,1062978719441445059),(1766,12618009845614873600022),(1767,1720444882751512638),(1768,12618144953603694714902),(1769,905332389907071057),(1771,1720444883825287255),(1772,1153061708111863998),(1773,1148544911525994665),(1774,1040437629345521833),(1775,106390158035981836896362576),(1776,7859218286896368222344),(1777,990909030104408265),(1778,1720444884026613847),(1779,130305551278274),(1780,995399983804268701),(1781,106389051217824416216391709),(1782,11437274093764252966950),(1783,1153061707843117231),(1784,1148557008704118959),(1788,1153060608600146101),(1789,1121517267924459716),(1790,3137883),(1792,8744675526429528965284),(1793,112162871140533),(1795,1062978718233223331),(1796,199018987479114),(1797,1139515171880214698),(1798,990909030104375477),(1799,65289890294415920855236744),(1800,127008761233447),(1801,1720444882952577071),(1803,4685914397519326462002),(1804,1040455772562514078),(1806,124808261599429),(1809,1711436585058967637),(1811,1148557008301629628),(1812,11806407135271785529389),(1813,1058467972988494019),(1814,1711436585125814331),(1815,129207314702514),(1816,1711436583582212125),(1817,11363464596172743024660),(1818,16711876777),(1819,14093884482799194873911),(1820,6789212563826609037448),(1821,38388006945224995862224951),(1823,1711436585126076501),(1824,4686036005154961473596),(1825,11437233557519181594646),(1826,1148557007965921461),(1827,1153061708312879291),(1828,959377233696596128),(1829,855785096552456355),(1830,8781713157805590405283),(1832,1139540462862295221),(1833,11476992165),(1835,959366238378991780),(1836,1148520721666203814),(1837,1720444883825336407),(1838,106390158162085375443140688),(1839,11363757335096324431908),(1840,12544348973408069525572),(1841,828761849184362517),(1842,11437553315291949621286),(1843,41875428505733927440540375657554313286),(1844,16644497575),(1846,972891332455989384),(1847,1148547113099509926),(1849,7969948313477736579208),(1850,1153061708111552687),(1851,1153061708111790287),(1852,1153061708111732943),(1853,1153061708111470767),(1855,4543794602070552273357612181078166),(1856,1121499123834806441),(1857,1121506819476471841),(1859,15034097867),(1861,828755251310133297),(1862,4381532852685511177221188602749064),(1863,1153061707239186583),(1865,1135030266232471725),(1867,819747495520706613),(1868,4612172461069388365874),(1869,37782916801083178608140338),(1873,4686036004055584088123),(1874,38388006945224995593953350),(1876,8523224523902394065032),(1878,4686036005156035239995),(1880,38388006945223346661892151),(1882,106663500832919),(1883,11437553315291882373142),(1884,16711753921),(1885,9408852909568317587649),(1886,11584929111147557642266),(1887,208915598417979),(1888,999917329072120009),(1889,7379526384184972198036),(1890,1711436585126027349),(1891,127008761307339),(1892,1148544913472209071),(1894,119860459299015),(1895,1153060608600137909),(1898,71335294344902343740719266),(1899,986405430141468826),(1906,1144045712696787135),(1907,9335124487216131555484),(1908,1067454278904684692),(1909,9298154414233064259749),(1910,1067470223769706644),(1911,1067477920552427668),(1912,633902376736029476273035395222),(1913,1148554259388358830),(1915,968378385771675817),(1916,103915929772194),(1917,64383085249239957565005972),(1918,118211795779732),(1919,121510733455532),(1920,13577290070994813575211),(1922,1148544912465666214),(1924,7121285486749557342374),(1925,113261980008599),(1926,1139532216055341243),(1927,16711688360),(1928,626468994619286449688080244892),(1929,139101912670395),(1930,112163139592379),(1932,1153061707843092655),(1933,1148557009039925461),(1935,1139547610694721729),(1936,1148544913472151727),(1937,1153060608667197621),(1938,1121518367436087494),(1939,71939757254709658328064167),(1940,8781708641010212880551),(1941,8523224525002509721750),(1943,97318323159207),(1948,1148549312122437783),(1950,1013427028240990356),(1951,1878069771338784859),(1952,127008827957394),(1953,7084378482304758366344),(1956,1148557008972718273),(1957,1040435979809628329),(1959,1076489519061254295),(1961,131406606360739),(1962,571996609579925888952350089382),(1963,8523418197381021769911),(1964,8523265057399156056214),(1965,9408879931715770310831),(1968,1040449724778561682),(1969,1148519072331514015),(1971,1148557009174143183),(1974,8523301092793580413097),(1975,990909030104334487),(1978,1071983719001669795),(1979,636377653495523686558526054554),(1980,9408879927317589729454),(1982,860287595661549730),(1983,6936804533563641110676),(1984,1148547113099706558),(1986,8634067138824910708890),(1987,117659959255191),(1988,9371810785588482990238),(1989,127008828154002),(1990,114856217869494648656535611),(1991,128656283263087),(1992,846776247694729380),(1993,76776124715052714621108411),(1994,1144050659828088927),(1997,127007687327907),(1998,1035951073959862367),(2000,65289816507438525834215560),(2002,102265185853589),(2003,1148531167496429731),(2005,1062978719843868847),(2006,14094348423388057296958),(2007,16913350765),(2008,1148531167496462499),(2009,68311909709049317496742046),(2014,1116998272918429749),(2016,846776247694729364),(2017,963883583378350277),(2019,113811936993429),(2021,1076488967493869762),(2022,11584848046354197815322),(2023,8634040065543119741011),(2024,94909827262577441050689562),(2027,589327166737026156099416948934),(2028,1121518367436062918),(2030,69823804956933137469309123),(2031,579423041886100376784526074018),(2032,8117553787416043864223),(2034,8670969634170376544442),(2038,8670992119180412764308),(2040,1121493075581255844),(2041,100617461989524),(2045,123709890977964),(2046,8670987643621016510623),(2047,113262516879511),(2048,76472675576851569235566740),(2050,8338901217047823794363),(2052,8707921672961711890605),(2054,9187347846801680384148),(2055,14020579443897663463516),(2059,945856920439583206737387184234),(2060,122608030015637),(2062,106664910143639),(2067,1116998272919437369),(2071,139654017630367),(2072,68310876628332994337489059),(2073,1062978719843958959),(2074,7121258461852318597268),(2075,7158165463548002844818),(2076,106663500767381),(2077,136351656140851),(2078,9298167937128117018710),(2079,1139531116745236676),(2080,242664660703714292890971103287),(2081,864793395117137981),(2082,8670983145520625238223),(2084,990910679573217437),(2085,990912328102043799),(2086,767580859659038056000489144342),(2087,9298167936026860560442),(2088,1013430876733325493),(2089,855784546461073557),(2090,475425196777588976188991881266),(2091,1121499673456427172),(2092,1008923978503880793),(2093,8634062631925674623125),(2094,8523251547150365376687),(2095,1144037463138140328),(2098,1058450378587398298),(2099,1711436585058705461),(2100,1035933479626334271),(2101,76775423662211220420968594),(2102,100066832850995),(2104,70729097265500169176367258),(2106,1040455773703495846),(2109,71335294344902343807885467),(2111,1144050657680343103),(2112,855786745685713044),(2114,124258908332213),(2116,1144045712696926382),(2119,7527140881267734954138),(2120,121510263587013),(2122,8191327264457073377426),(2124,1116998272784769085),(2125,67103463590368790980288686),(2130,67405768890801585246396594),(2131,990909030104334517),(2138,34896808379662966597458531865153021359442513494022),(2143,999919528095088794),(2145,8744625990132565426349),(2146,14094348405793723768926),(2148,1769964133459124247),(2152,62266800982128803282567318),(2154,1058458075168858268),(2156,1139540462862434485),(2157,1071985918628880557),(2158,9445746381770938777769),(2159,71335294173751263377039523),(2161,1008923977697976415),(2162,9335110958272690364570),(2166,12544457057050414473301),(2167,1860040527677186101),(2168,846779546229661850),(2169,846779545692692634),(2170,71032730672951778725888163),(2172,76473229051235223052107945),(2173,9335110967619613073595),(2175,8707921672963188465868),(2176,4543789650007942059266352194691125),(2177,9445872506752915439803),(2179,118210520432791),(2181,1153061708111864023),(2185,1153061708312797359),(2188,8670960626971926872218),(2190,58337681405931763935813792),(2191,77077655112609079869554862),(2192,7121289988698977624212),(2193,972882535221813384),(2194,631414709925937440260623696008),(2195,76171108344370895697600716),(2196,8781708649257691111597),(2197,140202833617055),(2198,131407344877727),(2202,1148554258247327935),(2203,15495544278082228994074),(2205,188572821504050),(2207,1121520016971964612),(2208,138554371711148),(2209,239462111712264469002336358348481760792121526676840466),(2211,139104932602037),(2212,67103500542403733286764700),(2213,16711991513),(2214,16711868585),(2216,2040038),(2217,17114800321),(2218,972888033584619591),(2220,139104932864213),(2222,8707921672961711882405),(2223,846777897163571347),(2225,17181909222),(2226,140204444532860),(2227,242661032893111665791353634836),(2228,7969930302378097582216),(2230,1144051209583673529),(2231,16711753897),(2232,16711753909),(2234,230),(2235,106389051217826615440973855),(2238,9445746397716005068959),(2239,1148554809949610209),(2240,130307161989326),(2243,1715941283325239351),(2244,14130777970946345705494),(2246,37782916801080429493280821),(2248,14094370921041806483550),(2250,1135037413259452628),(2252,8781708649257691013290),(2257,93694961005834405761302547),(2258,855786745887121574),(2261,9187446935889221402782),(2262,130306356609221),(2263,9298226471827102138524),(2266,103915929796773),(2267,810740296265965623),(2269,16711868599),(2272,8265114235804579315848),(2278,16913375389),(2280,1153061707239137467),(2282,8670969634170376511647),(2289,130304208838818),(2290,210564866211900),(2291,4686036004055584063548),(2293,8818115693112566972478),(2294,1724932538856038453),(2295,66195846807381092649484442),(2298,127008761045163),(2299,127008761307302),(2301,1040455772562571422),(2303,9187518984687434784937),(2304,1139539913106489517),(2306,15704850541),(2309,9371999958766018216134),(2312,127007016403107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb564f7916f130d 0x47a043c7ad010e 0xdac705833d0782 0x133c08f441f852e) (w 0xe2c3c544cf8e12 0x1bb438d84cf1622 0x1abc53590f9091a 0x21c7298e810436)) (q (w 0x1eb43d08b4b18ae 0x8bc026819f206e 0x1f8401480a3083e 0xc2416180ab0582) (w 0x27e2043c29706d6 0x21c72984cfa2de 0x1f8401482c1083e 0xc2416180a30156))) (q (q (w 0x21e3d0829706d6 0x1e8426787a11321 0xa5c1b58248883f 0x31c08f90708493) (w 0x14843aa894d0d5e 0x19a484a44cf852e 0x1614267805d00b2 0x28c05587e10052)) (q (w 0x133e14b83090586 0x17402d80590019 0x43c41ea8b108a23 0xa022cfc297023e) (w 0x133c0688c57012e 0x29ac72885cf0f5a 0x21c2cf805f0436 0x67c11787af0f42)))) (q (q (q (w 0xa405182490582 0xc2416180ab0fc2 0x236c437829706d6 0x133c62b809704b2) (w 0x29ac72885cf0f5a 0x21c2cf805f0436 0x67c11787af0f42 0xa405182490582)) (q (w 0xc2416180ab0fc2 0x1c6c3c1829706d6 0x29ac24686af0dda 0x315c2cf805f0436) (w 0x1e84043841f099e 0x8bc02687ad0f5e 0x2ac124819f0a22 0x28c16087e10052))) (q (q (w 0xa5c1b583090586 0x1ddc2618778810f 0x924117804d010e 0xb0c01480ab0146) (w 0xdac18487e10582 0x130430b4087852e 0xb0a117c5410a8a 0x18c1ea424985e2)) (q (w 0xa06260854084b3 0x20843cc84e70f35 0x133e1e58022883f 0x144601186511ced) (w 0x94e3c182530f0d 0xb40178e431249 0x349c343824e8b3f 0x58473f46818b8a))))) (q (q (q (q (w 0xec58e80c917a2 0x1e9e67d86f48e13 0xf241e5831f0045 0x279c00489da8fc3) (w 0x18d45a98dce9043 0x373c55e8dd09093 0x22362838e989107 0x2aea44cc58b1065)) (q (w 0x114438d86cd0386 0x8b413e48a99642 0x11446de80229157 0x37ba458c65f0cc2) (w 0x30417248b38f56 0x76469287511f16 0x32c01148b78792 0x27d44c681d1063e))) (q (q (w 0xc7e69d897e8197 0x74417d808f0eb9 0x32c18f8959011f 0x22dc3a886ab0b7e) (w 0x61c2ca8a428197 0x3c541d88402863f 0x22e608685ca916f 0x5f40a3816507f9)) (q (w 0x1b3439681e31962 0x152421984150d0a 0x1d4c14d88810572 0x2dec16491210162) (w 0x29ac1bc870f183a 0x2c617f8ee90d52 0x5f617f8ee90e31 0x146c81a81b509f9)))) (q (q (q (w 0x5f20f1c7530a3a 0x78c26c80b11dda 0x461a058c0af0d52 0x429a0bec7630c6a) (w 0x16c01141e38ea6 0x2bc0a8405b80ba 0xbfc2608c2b00bb 0x17426181e282a3)) (q (w 0x2c417f81511856 0x250c1b883ee80bb 0x146c5dc40b185fe 0x16402d415180ba) (w 0x3d2a02dc15100b3 0x14742a4415185d6 0x1b8436541e38152 0x6d435681ab0e26))) (q (q (w 0x130c0f1805b0396 0x16e02e80b10982 0x35f20f1c50d1091 0xbfc02e805b06ea) (w 0xa6414d906a80b7 0x8a46c2405d8ea2 0x2ffa175c6a90046 0x149402c43ef82da)) (q (w 0x47dc39d44fd8a4e 0xfbc58f46858d96 0x27d2424cf610da2 0x8a440c035228e) (w 0x1cbc01148bd8762 0xec419b48c58e5a 0x23de0b58e0e91df 0x461a47dc62513fd)))))) (q (q (q (q (q (w 0x1e9c73749038c4a 0x47ea3d3c6a90e56 0x76c83a490d83d6 0x1acc2b149138046) (w 0x158c32586b38ace 0x11aa48dc6ab08ae 0x40c2235c44b0866 0x221a015c1b30056)) (q (w 0x31320d9cf4300be 0x43ca443c5d51ac2 0xd544ef4931842e 0x38ac44f80589287) (w 0x25161b28336913f 0x132053c0a700b1 0x253619c90c30272 0x184a4aac625070d))) (q (q (w 0x28924acc02909fe 0x1a7438d81c30d96 0x29cc3f787851bda 0x256e14283991596) (w 0x8a330c6610045 0x1dda4aec3c7078a 0x14a47cd49679856 0x2dc43c855892e3)) (q (w 0x97446d88d90856 0x156671b88a510da 0x16ac0828411194d 0x236466d88670692) (w 0x2e405b81971056 0x256c1cc8e1716ae 0x97414282e91b62 0x27744db8a0d145a)))) (q (q (q (w 0x315c49e89051432 0x45bc04789f090db 0x23e4ac829d1d02 0xcf419b816507a9) (w 0x26bc2ac89f8914b 0x275449788f913da 0x173c18a886d13d6 0x1e840688c5712b2)) (q (w 0x27a40148613180e 0x23c3ae8c490ada 0x3a0c4cc408f8622 0x1f442ab867d016a) (w 0x156646d88df10f2 0x264c4d1838b1911 0x15bc2ac8e371b9e 0x267c4cb899d1352))) (q (q (w 0xc44047899b1342 0x315c4ac80870b9e 0x3443098c070f42 0x2662047d14d0052) (w 0x398c6e04559a2de 0x224c4378af50922 0x291c7954491912a 0x18422e91c08c27)) (q (w 0x3e8462780151cfe 0xf4a436c5990076 0x151a44ac06100c6 0x148402c4959897e) (w 0x47b45ab495b8a46 0x1bd425b849892eb 0x148428f897b8dde 0x1cb464049958e9e))))) (q (q (q (q (w 0x1bbc27086f2934b 0x30ba4d6c74f1357 0xcf24d8c28d1aee 0x18412c49b5852e) (w 0x26fe35181c484b3 0x1d643ae85930f6d 0x35843b149c385f6 0x5c3568cbe938f)) (q (w 0x138c0b580229393 0xa961528058939b 0x27468f790f1034e 0x3b524e9c6530045) (w 0x9f24f0c0170846 0x96e200840704b6 0x274a13ec4e701c9 0xbbc16144078ca2))) (q (q (w 0xa6c02c46518146 0x33143bb429b8532 0x37f42d549d38eea 0x281e0558d1893cb) (w 0x36ca505c94912b5 0x6944b8457d8afa 0x28668c48e5a834b 0x322c31580091351)) (q (w 0xdf44b34a21933a 0x1de410e877692cf 0x1a2e34586c8843b 0x288e0c385950d35) (w 0x28ae14e8f2f05b9 0xff4515822d066d 0x9f43cc4a2b853a 0x1f663d287d91822)))) (q (q (q (w 0x25362618cab1299 0x8a202c3bb0809 0x391a516c79b077a 0x31c79c4a338f52) (w 0x11443db878f0ad2 0x1aca51bc58115d2 0x16042288d3909ce 0x283c31a8a1a948f)) (q (w 0x1e640b6879694b7 0x25604a805894bb 0x29a64c285071301 0x274a47dc8fb13f9) (w 0x2b524fec777182a 0xa1c3fa460b8c16 0x24d42718bbc9507 0x2fac0b680e5083e))) (q (q (w 0x2a463548dd90e56 0x2ae253ec47f14f9 0x11645de4a938396 0x1ccc0114a999f4e) (w 0x1a343334aa18e62 0x1d4c3a784648d1b 0x1a660af86989547 0x9ca55cc30f1691)) (q (w 0x161428b852305fa 0x148e326879684e7 0x20ec56587232169 0x233446380991c82) (w 0x26446e08b2f0732 0x3a5c2ed857d06aa 0x254c4c2898f050a 0x25e448e897d1302))))))) (q (q (q (q (q (q (w 0x9cc28b851f0a9a 0x261c55c8977007a 0x9ce8a689871b52 0x47a2bec26503bd) (w 0x35a419f836f0116 0x44b439c8ef104c6 0xf0c21f879909ce 0x43c410d408b853a)) (q (w 0xf1c011443f867a 0x79e3cd8b2303ce 0x1e0148591000d 0x150c35584151219) (w 0x46c004896b1fbe 0x3e1408c80070f5a 0x150e2fe85190a82 0x27c239ccd4519a1))) (q (q (w 0x150c39c8989189e 0x3e14089811900de 0x17f421e85190a82 0x1e2c880070f5a) (w 0x3342037c591207d 0x1e003905b0b22 0x50411d82bf06fd 0x1e003806e8477)) (q (w 0x3f2c02f8f8b0451 0x1c2037c4e10e76 0x1be0378c850b7e 0x2ee2038c3071489) (w 0x4362114c0590a4a 0x1622a1c0491856 0x1df22dfc6ab0d5a 0x405a39cc4b7182a)))) (q (q (q (w 0x45bc82f4a459b5a 0x1c004805522e2 0x2712564c97f157b 0x291256bc9af051a) (w 0x291624d869f1932 0x27e43d789f315ae 0x2b24603800900aa 0x27aa56fc007157a)) (q (w 0x2bde4f48af38a0a 0x2b7e55e800715be 0x2b2656f914d1591 0x1a02037c73900dd) (w 0x1d7403785c503d6 0x1546968ad90eb2 0x45445a682fd0012 0xf4a037cac9000e))) (q (q (w 0xb847f0826515b2 0x1aac2df80c105be 0x99617e80090ea2 0x9943aa829500dd) (w 0x45440048055169a 0x24e2037cac9000e 0x4522132c45b1dca 0x225483a87af1702)) (q (w 0xb7406282650b72 0x149c02c81d705c2 0x1543a787530a4a 0x46ec17e91510012) (w 0x1bc0038abd1592 0x1548b6406f9aaa 0x1bc2fb8009000e 0x27a45798a4484cb))))) (q (q (q (q (w 0x27e400489f3180a 0x2402a905f229a 0x1bc2fb8abd000e 0x1a7c88089988b73) (w 0x27a44f989f90e3a 0x2402a85b92376 0x1bc2fb8abd000e 0x19440db82288b73)) (q (w 0x162114c295175a 0x14942939057036e 0x29144f941b78ea6 0x27e44f489eb0a0a) (w 0x17dc55e82290506 0x2402a91510eaa 0x22842dc837b036e 0xcb2114c00700de))) (q (q (w 0x16147b085630b6a 0x225c02e90910452 0x17dc55e80090eaa 0x454413281b711d2) (w 0x22842dc837b000e 0x457c2df400780de 0x16e41bd80070ea2 0x99403788a122a2)) (q (w 0x1192003c26515b2 0x8d40df405d8542 0x3a62037cc3b1726 0x141418b41b795ee) (w 0x413c38e89e914ca 0x399c34f81b7207a 0x482c56b89af0882 0x27dc82c8faf1656)))) (q (q (q (w 0x17c030873b13f2 0x289c18b8a64836f 0x3a6c2828cfd1396 0x2b5c4d789e913d6) (w 0x1b340748cbe837f 0x316a074c1d100ba 0x3ebc0df869f1f1e 0x3a20dfc9f913ee)) (q (w 0x6dc02e91f7049e 0x1540df81d11392 0x1768a88009000e 0x1d442df80c11eb1) (w 0x2402a81bf00ba 0x3ae400391511b3a 0x3065238b2080bb 0x6fa02ed14d00b9))) (q (q (w 0x15400387b718c2 0x165c71a40558012 0x174188805501d3 0x1d6402187b680ab) (w 0xc44003800900aa 0x1561888c4900ba 0x19944d9405d8f9a 0xe644d441b7936e)) (q (w 0xbec03741bf932e 0x135401d916880df 0x479a114cd1717ee 0x572127d0691286) (w 0x5b470c415d815e 0x3d842b08c2c84cb 0xa7c150884888cb 0x2c740b691ab04fe)))))) (q (q (q (q (q (w 0x9fe2c28a4b08b2 0x46aa232c8d708c9 0x11940b6827f0ea2 0x161458e8a4b08b2) (w 0x2dbc4ad427f85fa 0xbf4064827f0ea6 0x36cc3d08a3684ff 0xac2232cae91642)) (q (w 0x45344bf44d59662 0x30e0618f408a4b 0x1494293ccf30182 0x39426f8aa68ac3) (w 0x2a4452e83c51226 0x1cac6ec917f17d6 0x301c4bf45b98d52 0x42328ccaf0b7f))) (q (q (w 0x224c6128c2304a6 0x2b3c4378acb1612 0x6a008c62b10d6 0x1c2fe8cd1015a) (w 0x184461446658b22 0x20c6f646118ef2 0x232c6f386ec8107 0x1ce62ea89548d03)) (q (w 0x3fca340cd170d01 0x17fc2a2473b815e 0x3ba460e4849815a 0x2bc72283011e46) (w 0x235e1158c96912f 0x1e9a42cc8590889 0x2de23d3c6a91176 0xa92474c0230e5a)))) (q (q (q (w 0x2d452142a58546 0x136626c88e89273 0x23a66578eb90f6d 0x25566968d3100b1) (w 0x413c7168f8d13ad 0x28de3128a1a9397 0x18d44d9839913b1 0x230447980589367)) (q (w 0x39ec1e585109183 0x2b42c880f28a23 0x291e3d48abe948b 0x1e6c39883bd0019) (w 0x2af63d48e750f2e 0x51a50eca1d0ac5 0xec5274abf82be 0x2b262e89176949f))) (q (q (w 0x47a226c44d13b5 0x5408f40138026 0x5600a8120823f 0x16203ac07500b1) (w 0x21402c41218542 0xa8628e8058810b 0x162044c08900b1 0x46c02c40938126)) (q (w 0x28e05180588237 0x162052c0a500b1 0x33402c40a18142 0x45608a8058819b) (w 0x162087c10f00b1 0xa7c09040598152 0x48628d82a08153 0x2f4a150cf6d0151))))) (q (q (q (q (w 0x148448d451d8e56 0x1c614c80709237 0x3f7a424c5191091 0x4540de49db89fa) (w 0xa7e14f8b76837b 0x135a56bcb331481 0x147c2db42cb8596 0x16de39587a689af)) (q (w 0x1f3a290c5211439 0x5c17547a7850a 0x142e2b7850a85d7 0x170a002cb010009) (w 0x14ac06c45c3850a 0x22e004808a81b3 0x20a3e7c7611395 0x4843aa408385d2))) (q (q (w 0x28763d58a229397 0x1e6a40cc8190389 0x144473d8adf880e 0x26415a45118f46) (w 0x160c384428b8516 0xe6c3c2470985f2 0xe746104af38e4a 0x193c063875e95ef)) (q (w 0x2bf62468ed495f7 0x2c160e882a105c9 0x8dc0fb803b1a2d 0x33443ca823b06fe) (w 0xc4433285fd207e 0x37e211bc5911092 0x2c1a088c6110222 0x165c56646658c7a)))) (q (q (q (w 0x27165b489c4960f 0x105c587c5910a81 0x2cc647f80589637 0x1e1a4aac6a912a9) (w 0xb72599c63b073a 0x58c08f4b379a0e 0x58c0094b3999ee 0xa548684b399672)) (q (w 0xed41db8022967b 0x2d4e21b85469687 0x184c79584570151 0x29344ad4b558192) (w 0x30c4864a4d8e9e 0x29342b38563018e 0x2d5617c8b548187 0x71a5b4ca4d0acd))) (q (q (w 0x2f5c5b341c7851e 0x196432a802296d7 0x2db6475901c8cab 0x2dbe325864f0045) (w 0x33416d86ab0da1 0x46453342db977a 0x2dde203879696e7 0x19825bcc6091aad)) (q (w 0x29407b46618cbe 0x2df61778d7c96f7 0x31b25c0c4bf1c39 0xc140ae4b85873a) (w 0x3b04135802282bb 0x1b5474c4b898cc2 0x1b562ea850d110e 0x233446d8c6f0dfd)))))))) (q (q (q (q (q (q (q (w 0x2e3e35580cc8dff 0x2e464e2822512ed 0x15725cac77f0089 0x46d47d94ba59926) (w 0x2ef678c8ade9773 0x25c2049c09310a1 0x444c01142998532 0x101a428cf6714ba)) (q (w 0x25c63cc8797078a 0x1fca52ec2691ffd 0x18434c4bbfa0da 0x2f3635490048d33) (w 0x19825e7c1351671 0x2f463cb8799078a 0x149a124c2950491 0x1faa5e9cb210e9e))) (q (q (w 0x2082319c6330c6e 0x2b7a410c6210c56 0x150256fc7ab1bde 0x4645464bd58ea6) (w 0x172c26f8022951b 0x2a3654690f10b8e 0x1bd23d6c7ad001d 0x1ab402c4be389be)) (q (w 0x16647c74be78d56 0x1c744c583110eba 0x2d407e809497db 0x2fce458866c97df) (w 0x247a5fdd14d12ed 0x25fa5ffcb9d20ce 0xc4438d915117a6 0x300c5c085469803)))) (q (q (q (w 0x27e25c0c5170aee 0x5a470c4c0997da 0x1b2422c85650f3e 0x2d266008b489817) (w 0x371a600c4e314e1 0x2e4c3a882dd046a 0x30ec59581d105f6 0xb5c27186ce85bb)) (q (w 0xf240b687590046 0xb5e5388a6d0f42 0x23443e887411791 0x27ac4f689f71c46) (w 0x2f0a3a0c9f313d2 0x74416e875101be 0x27ba16ecb351656 0x333c60480090e82))) (q (q (w 0x454438d82d71692 0x301c0ed42d79812 0x7ac36787418d5a 0x5b4072806309c6) (w 0x2f0e5388a6d0f42 0x244f5850d13d9 0x154a607cb491812 0xa4414788791926)) (q (w 0x313436a8887119a 0x20dc4cc4c158c42 0x1b5460a828520b2 0x26bc4f686fb0c42) (w 0xb5c00489f311f2 0x27bc6078b491812 0x302416b8bc313ee 0x27ac38d91511692))))) (q (q (q (q (w 0x45bc4c742d79692 0x29b25e1c2d711f3 0x2642604ca7104ca 0xb5c5f68c0fa2de) (w 0x7ac3a08f04982b 0x1e840b680e500c6 0x2f0c60a8a7114da 0x1c6c8a88b4905ae)) (q (w 0x2f0e3f08f4a8e83 0x1d0616b8d3b0e81 0x18c02f80e50619 0x3056220855c861b) (w 0x45c44bb82850da9 0x25e236ac6210df6 0x244c286d51a76 0x2fb44c58991130e))) (q (q (w 0x32ba36ac74105ae 0xa8461a47418f52 0xb5a3f0c7e105f6 0x1b5636a82d7a2de) (w 0x2d2436a82d71305 0x28fc6a489f885af 0x1b565f682d71b1a 0x26424c2cd8d13f1)) (q (w 0x27043b089851386 0xb5c5f686d51b1a 0x36345f689c10bbe 0x1a244c845df85ae) (w 0x2fb416b8d8d13f2 0x282454387f28d13 0x261648a894f09f6 0x1b2c3e081c32345)))) (q (q (q (w 0xd1434e86a50d4e 0xe5c52a89850cba 0x23346d3883b012e 0x419c1aa828505d2) (w 0x1bec4b98915129e 0x27e21a2cd8d142e 0x26a44c88acd0b26 0x177c34489e7068a)) (q (w 0x28e4390871f0daa 0x2fb438d91511692 0x27e216bc2d71b1a 0x2b6c8334345981e) (w 0xefc01143978732 0x1a2619b85df8782 0xcdc2308d8b1149 0x1a9e49f873c8d4b))) (q (q (w 0x1bbc37984e10931 0x85c53f8930922b 0x4a49fc2971182 0x2942a2497382ca) (w 0x2b45358f10930b 0x264628d85450a82 0x3024d4c44b0549 0xa943aa40c18a2e)) (q (w 0x270e27e87549383 0x10a433c91551a7d 0x120a4f3cc130ade 0x2d7c76244839366) (w 0x27e651b8a249367 0x28263c184830f09 0x32e43e1847b14a9 0x2a3223dc6a10206)))))) (q (q (q (q (q (w 0x13f408d85cb21f6 0x5c3588914946f 0x28fe05285469473 0x17cc08c86491731) (w 0x417478582de950f 0x22e424b809495b7 0x22e627e81450282 0x18425a4d1030ee9)) (q (w 0x1fba308cb491e1a 0x2b22149c6a30526 0x102c24246278c4e 0x13b431186788817) (w 0x276c5fc85ca89db 0x241a2462389fa 0x16ac6518d3e9593 0x305e3d88cb4981f))) (q (q (w 0x342a610c0091275 0x7ac1324c2795ea 0x1e641dd8b7683d7 0x251c4878a5884cb) (w 0x2b8474785628777 0x8a2b9c64d0ae6 0x29663d58e792256 0x2b7c13287352269)) (q (w 0x1e7452c4adf8f56 0xa923cec64d0f56 0x349c1754a59892e 0x182458c4ae1892e) (w 0xd1451e4b19809a 0xbfe17f888e96ef 0x125c6e490091ff5 0x3d3c170488f8d5e)))) (q (q (q (w 0x151a618c6a90da2 0x10cc2a04c378866 0x30fe14e8f089877 0x311e054843317a9) (w 0x3cf20f6c27b03d9 0x312e0578e570372 0x313e72b81b50241 0xa841f54c4b9896)) (q (w 0x3156119822e87d7 0x5a45bc827b00d5 0x61c18f8e0f02d6 0x7c2035c03b0616) (w 0x1ab451f41f18e9e 0x316e3d08c0696f3 0x25b44a9916f12c1 0x170e17485c292a7))) (q (q (w 0x302a4b0c29d017d 0x1cac4ad86610b0a 0x3004604496d8d52 0x7844f64c018d92) (w 0x154c43b89ef15ea 0x27bc31089ec9813 0x1b2422080091812 0x13ec82c86a90e56)) (q (w 0x31244fb89eb0efe 0x25b43e68c011b1a 0x10ec35486cb0396 0x1bba4b6c72b0622) (w 0x6ca013c02723c6 0xa421c41b38d8e 0x298c22644399412 0x72c77c444d9676))))) (q (q (q (q (w 0x27b61fb81f503ee 0x230a600cc0913d5 0x1aa436491270b82 0x5fc75a8a429817) (w 0x31b676688c298c3 0x17c03086891149 0x1e6c3d0811c98eb 0x268208ec3c718f2)) (q (w 0x17445064a219442 0xa3c6824c7793f6 0xa5409880f698fb 0xec18281810536) (w 0x4c60578e491896 0x18841a28d8d1279 0xbe414f41818c6a 0x24945778920853f))) (q (q (w 0x24740168b35159a 0x30a640c92b0e06 0x250448e892f08a2 0x30844a749418b0a) (w 0x155467f81811843 0x320e69d892e8aab 0x2094444852f0945 0x4bc71484ad0566)) (q (w 0xd542e1883d0c6a 0x2e74530828505d2 0xb44718a5704ba 0x20ac42588c7005e) (w 0x4be4a98399126e 0x4bc4908acd1239 0x164c6a9894f1296 0x24bc4a0866f1b1a)))) (q (q (q (w 0x3082097cc83124a 0xc42ad8dcd0c56 0x2d644a544a3805a 0x12b600487a11276) (w 0x32dc2568b5d129d 0x236c251856f1266 0xb4c41e883b104a 0x45c4490828505d2)) (q (w 0x320c492812f127a 0x250449b802f005a 0x377a097c8c7125e 0x17947528bb50e7e) (w 0x24ac44887af1296 0x34fc43c88db025e 0x24dc31580310ade 0x12a446b44a39282))) (q (q (w 0x3a946ef87670cfa 0xc44a585e51cc2 0x2244463804f11c6 0x179c4a7862b025e) (w 0x250449b85050ade 0x13e4a9893310d6 0x2b6456282e70b3d 0x34fc43e883f009e)) (q (w 0xc423c89330ade 0x253c315812f1256 0x13e4a08937127a 0x2bb458684a31265) (w 0x253c02789210606 0x24f4097892b125e 0x4bc495892f0e82 0x13e097892b1b3a))))))) (q (q (q (q (q (q (w 0x295c4928b350449 0xa4490892b1252 0x18d449d91711b3a 0xc449985050aba) (w 0x2d44539802f005a 0x253c4978593009e 0x4be4a089371b1a 0x252c09788471901)) (q (w 0x36342c98d53129e 0x333c492412f925e 0x18ac2ae874b05a6 0x24dc017802d0062) (w 0x13c5a88a731282 0x2c34173812f127a 0x6042ae402f925e 0x253c004893b0a1a))) (q (q (w 0x24dc0168031005e 0xbe0278b511282 0x24cc282856f0aa9 0x2d44097893d005e) (w 0xc44a08937009e 0x160c061402d805a 0x293452f402f88a2 0xb44a3403188a2)) (q (w 0x184c5dd8b8e805b 0x13e22882f31492 0x30e3d5864d0d29 0x1d4c2c780af186d) (w 0x49c68a412f8536 0x22aa0c0c31b0642 0x2ce42b3425784ae 0x5fc06380f485a7)))) (q (q (q (w 0x12b635484d88947 0x273a26cca0b2109 0x12d451c4555a076 0xe644bc455b9c0e) (w 0x1d8a2cfc78712fa 0x1c6c32345c38f9e 0x277441089d88c8f 0xb44a98b9a8e7f)) (q (w 0x1f3e4a987da8e97 0x1f7a3edc95314f5 0x254c01f47df92a6 0x1f8e4a987e2807f) (w 0x1f9a3e5c9530f95 0x1faa3f3c953005a 0x29523f5c02d12a6 0x1ef2410c02d12a6))) (q (q (w 0xb43e247bd805a 0x254c0168cc68f8b 0x1f0601687c0904b 0x1f223e3c02d0f8d) (w 0x254c64f47c9805a 0xb4691483d805a 0x1f0e01687c2907f 0x145243ec02d19a5)) (q (w 0x254c54f4515805a 0x254c0944889805a 0xb46c94129805a 0x254c016814e9123) (w 0xb44a98cb8829f 0xb44a98bf49157 0x238e0168cba91af 0x14f248ec02d1755))))) (q (q (q (q (w 0x254c2f6453d92a6 0xb44a980668bdb 0xb44a9811680cf 0xb44a98050822f) (w 0xb44a98a7680a3 0xb44a980009243 0xb44a984cc8003 0x460168010899b)) (q (w 0x20e01689530105 0x24964a9802d14f9 0x1bfe01689530dfd 0x190601689530c81) (w 0x18ce01689530c65 0x11ee016895308f5 0x31f21ddc9530775 0x45c4ce402d805a))) (q (q (w 0x1f3a480c901142a 0x1ef43e749298fce 0x2674286899e9257 0x5d61a98174925f) (w 0x21b23e3c7c71015 0xe6436d480b8622 0x155c213856f13ae 0x202e405898890db)) (q (w 0x236c002c86f0009 0x286c2e884ed1332 0x41645008a250aa6 0x1fcc46f87d11016) (w 0x344507886d016a 0x431446d883b10f2 0x279a405c34518ae 0x146454649338fa2)))) (q (q (q (w 0x18840048a1e926f 0x24ee5148a131f2a 0x24f627e811b0b95 0x3c4c0a08f150711) (w 0x349c2a48d950916 0x17c28c8eff0436 0x22e40264941802e 0xce46b6848f20ca)) (q (w 0x2ea451d48b98232 0x1c7638e8a34928f 0xcfc0de81a90ea9 0x18428c895702da) (w 0x349a0d4c2a50232 0x5b40b590a51172 0x22e60d482a50a32 0x146469780a50129))) (q (q (w 0xa946b681a902d2 0x6a608c88b9217e 0x3d407981e90625 0x3bfc107908e81e7) (w 0x146424b8d271dae 0x7a61d881a90232 0xff418780090f69 0x423c11688b702c2)) (q (w 0x17f477f85fb06c2 0x5841d88119150e 0x8b407683fc8627 0x15044a08f15211e) (w 0x349c311848b0a92 0x46428c81610626 0xec45b981a9002e 0x3844b2431383d2)))))) (q (q (q (q (q (w 0xd840b783fd01c3 0x18428c85cd17ee 0x423c85f822d03d2 0x4641898b990bf6) (w 0x479a0f4c17f0762 0x28ec493907f2132 0x7a45438a3d1276 0xf041f2422d8012)) (q (w 0x46402f822d053a 0x3652116c1a9002e 0x3bfc1079009047e 0x475424b86af1a4e) (w 0x15a189c1a90a32 0x17c28c822d0caa 0x3c9202bc3130232 0x8b628c8655043e))) (q (q (w 0xec62c88e35131d 0xd14517805d0d15 0x1dac4d043c18012 0x6dc39f890116ba) (w 0x14642a380970782 0x231c5658703068a 0xec42c880091676 0x173c5fb842517d2)) (q (w 0x14645cc85cd043e 0x2a1c0d4801700c2 0xc4c02b822d03d2 0x2b7210fc05f0232) (w 0x164402b422d83b6 0x1e0c02e822c8783 0x8b60048345145e 0xec62e78b3b0761)))) (q (q (q (w 0x2bd41d886230a81 0x1d441e0822d11b2 0x187c0b68ce307ca 0x17c28c8057043e) (w 0x7a40d480170232 0x338c00c40578626 0x1d842fe80071732 0x6a400b811900ae)) (q (w 0x10943aa40198626 0xa5c1f2816d0b9a 0x6a400b83130032 0x6628c805f0232) (w 0x1c7202bc1b505fd 0x1c6c67281a985ae 0x87e08d862283d3 0x152a116c4371a05))) (q (q (w 0x2b40a342ff8b1e 0x1ddc3078ad48627 0xf2426743b19586 0x2a416c80948783) (w 0xf260e589c885b3 0x109671b8bd71b2d 0x313a267c8611041 0x1aac7ee46238ea6)) (q (w 0x383477d80f68cab 0x2bc182858f0076 0x1db48248a6a81ef 0x1ed639686f48e3b) (w 0x3dfa02cc0590a89 0xa545be48b7860a 0x387430785449173 0x2506789877c924f))))) (q (q (q (q (w 0x337232bc04b0cad 0x197c760494b8a2e 0x30743b888b68cbf 0xe3c492494f815e) (w 0x255e6ca866892a7 0x2712267c4cf0909 0x7f449249658746 0x66412a41ff83fe)) (q (w 0x33c6144195832a 0x14a447f40cf9bf2 0x137c27185b684ab 0x2fac6ec83b3226a) (w 0x263e51887a511ff 0x2c9477991350f35 0x4043908924933f 0x32543a585ad0db2))) (q (q (w 0x1fb442a88a70b56 0x225c48789a71506 0x24ec51485cf0dee 0x2450f8a130a1a) (w 0x1e946f8899f15be 0xee41d989cf0aaa 0x8e466c827d0f32 0x33b438b821d0442)) (q (w 0x1ddc26180091856 0x2b7c4c78a350ef2 0x28c43168df1133e 0x17c07242218f4a) (w 0xa5c1c8427d80c6 0x18b619682a48723 0x1d2e5f581eb1bb1 0x1ba44bc3a91a95)))) (q (q (q (w 0x21e4499406f969a 0x249646688d110de 0x28a499c7231041 0x31d409a8013023e) (w 0xb0c1608e53136a 0x30ac10e498f852e 0x58407c499f8eee 0x25464a8803701ca)) (q (w 0x272621b84f308e9 0x8d60f9823503e9 0x8d40e4901d16f5 0x27240268e6d0866) (w 0x3e20e4c03b05f2 0x5720b1c15b02c6 0x57601d8305140e 0xb824e4c3931c2d))) (q (q (w 0x6824f3c2f9203a 0x1d3c2a241a18616 0x17f41068a38940f 0x11ca505c60f183a) (w 0x2b45354a1581c6 0x25c455489229437 0x2bc071837f10ba 0x5840a0804d143a)) (q (w 0x13042a0851b0d22 0x8fc02680d5097a 0x3563b786070282 0x136c3da8f270d9d) (w 0x38e74386a92382 0x113c69a9181168d 0x228a071c0e308be 0x5fc0e581ed1b5e))))))))) (q (q (q (q (q (q (q (q (w 0x10dc227802318c2 0x38c23a846b08e6 0x3c7c518841313da 0x38e01d8c17196a) (w 0xbcc15081d11ea9 0xd42c780e283db 0x3c7c4c689f50616 0x114432c890c81c7)) (q (w 0x123c56a42f38cda 0x17f442487950036 0x68605681a088bf 0x1ac40528927147d) (w 0x24d42b2446b8d5e 0x441c48a82090046 0x105452582a68413 0x145c77e84a30412))) (q (q (w 0x114c61c42098616 0x25a41db82a688a7 0x3b340698568876f 0x19a47d59033223a) (w 0x29422983b70046 0x1dc413d82090a7e 0x32d460e860f1416 0x11ac22f8f49182e)) (q (w 0x7ba069c30b0a2e 0x294379915d0346 0xfdc56a84350966 0x34c3be85410a8a) (w 0xc2c28b846b196a 0x3c7c7c980e281a7 0x145c38e8f49182e 0x7c23641a3996a)))) (q (q (q (w 0x114c77e90ff12ae 0x145c21984490d5e 0xfb407a401f8af2 0x294883833707e2) (w 0x282c107801f054a 0xd9460e860f0bfa 0x305c78f80e31f26 0x145c2bc871d1e92)) (q (w 0x255c438401f996a 0x402448a8ecd0926 0x34c4c640e3841e 0x183c2fe877101c6) (w 0x7c23581a3183a 0x305c78f85790e3a 0x7e28b8cb51e92 0x44c6b98a59126d))) (q (q (w 0x34e28c85fd0036 0x18841a280090551 0x289c50880e38c56 0x28940718a0e81eb) (w 0x187c62b81e70347 0x1d5c2c690e283cf 0x79c0048029068a 0x2f147948d2683cf)) (q (w 0x7be0248a8b091e 0x82618e82831511 0x46547498cfb03d1 0x187c675820883d3) (w 0x302a104c77f18ae 0x1aa436581ef195e 0x1d84756871b144a 0x315c381873f138a))))) (q (q (q (q (w 0x7be30f81e70efe 0x7bc1a28beb1449 0x301c4c141ef8c3e 0x7be07a81ef01c6) (w 0x1a7c6af85a908c5 0x1f2440c431d868e 0xf0418e81b6876f 0x1cfc30f879b1646)) (q (w 0xb5c0f389c50e06 0x2415481ef0da6 0x261c071898287e3 0x1c0c756873e87ef) (w 0x1b4c16b81e7138a 0x68a0f3c34503de 0x1eda0f3c1e707e2 0x7be0f387610012))) (q (q (w 0x37c16e879105c5 0x3c840e88b351616 0x26c49543f185f6 0x1a7c3b444538132) (w 0x7bc16b82a90b3a 0x229c1428e0901ea 0x1bec1aa8bff119e 0x3d416b873f1442)) (q (w 0x315c1f881b712da 0x117e30f81e703de 0x27142318297174d 0x1d847d7831d0d3e) (w 0x3d416b82a90e7e 0x315c1f881b712da 0xc1c30f81e703de 0xf1c08f446b88be)))) (q (q (q (w 0x10fc19b8135010a 0xa5c1a08c8d07ae 0x1a7c4e28463061a 0x6d40dc8faf063a) (w 0xaa439f876108d6 0x6dc4b680f505ae 0x79c0f78c5707e2 0x3c0209ac45f0c3e)) (q (w 0xb443487eb09e2 0x10fe31086370fde 0x8421f916f13d5 0x11f423f81ad0d7e) (w 0x6dc46384810b4a 0x227439f861f07e2 0x229c36c88af119a 0x4d42ce8b9f119e))) (q (q (w 0xaa434f81e705ae 0x315c4b680f50dfa 0x3ac0fb413583de 0x4d416082c5170e) (w 0xc744e2830d052e 0x3d416b873f0dfa 0x315c1f881b712da 0x2b34183861f03ce)) (q (w 0x68c0f782a908be 0x2ca45e78afe81d7 0xd1c12489c50786 0x4dc59c41358682) (w 0x79e07583f68347 0x7c20f7c2f51c55 0x1d544e1819d1d72 0x1aa40f7829b0582)))))) (q (q (q (q (q (w 0x6768a880290606 0x6740f3805d1e1d 0x6760f387610c3e 0x1dfc62b805d07ed) (w 0x1ed4039909a80bb 0x3e7435489c1092e 0xa40348519041e 0xbd63bf8c570c3e)) (q (w 0x1f34183cb951389 0x47ac461431d85ea 0x6dc2e785fb0746 0xa6c14a84971c56) (w 0x1aa43aa8703063a 0x1d8430f85191f3a 0xbd44e2877f18ae 0xc7601481ee85eb))) (q (q (w 0x84c5cb8c11036d 0x2a2c63f86f30e36 0xa44e285cf232a 0xd048a886a91386) (w 0xd140ce8371091e 0x315c3b0831d0536 0x84e30f81e7157a 0x3f459e8c33036d)) (q (w 0x2f142e480612096 0x123c46388410426 0xd041b983710eca 0xd141818703033a) (w 0x2af462b8029138a 0x12aa0cec61f03ce 0xe8c53282090e36 0x309c46c834b0d52)))) (q (q (q (w 0x45441a28029138a 0x187c0f38abd18ae 0x84e55189548413 0x82438d81e90d95) (w 0x210410981b714ca 0x7bc1838d0b118e 0x23648a886a90ec2 0x27140ce8a21184e)) (q (w 0x2af41a28c570052 0xd1417a81e70c3e 0x6760f3861f157a 0x241a2805d80ba) (w 0x79c4b78c56836f 0x43bc51041b7836e 0x319c5cf88c709f6 0x3d4004869f036e))) (q (q (w 0x1ea48e889c5033a 0x79c30f805d068a 0x1741a287a915da 0x754232405d83ce) (w 0x6de12f865a81eb 0x1b24227844b12f6 0x24354872b0d96 0x7a647c89f683cf)) (q (w 0x25ea104c4990de1 0x5b458f42f584b2 0xc765b58cc28607 0x1edc0b581eb1561) (w 0x10c21d81ef05d6 0x7443ac80bf0d52 0x454417d80550426 0x4942d640558052))))) (q (q (q (q (w 0x236c43785dd0a66 0x1b5205fc8d910ce 0xce20f7c71b16c6 0x10ac2664213822a) (w 0x2b3c46d8bcb0a66 0x24aa1b8c87710f2 0x7f6240847d03fa 0xf7a1b9cd5503d1)) (q (w 0x2a8c037443f91ae 0x113e00488e880df 0x79a22fc9ef0ec2 0x46344d041e792da) (w 0x289c34f8987159a 0x1c0c4f789b703ce 0x117c63382a90a0e 0x1f844c341e78a56))) (q (q (w 0x1d8447489ef03ce 0x28944f7859913de 0x117e3b088e883cf 0x263a231c4810059) (w 0x2bd40f044658612 0x179446a446b91b2 0x26bc71b89d488db 0x2082239c46d068a)) (q (w 0x2662083c107100e 0x2b8c174897f1782 0x27ac146851f0b0a 0xd143b089af13aa) (w 0x2c9c014849b138a 0xa459d849b15ea 0x179423684730552 0x117c0f383450a56)))) (q (q (q (w 0x11b623681e688e7 0xd144838ab900b9 0x2714236845f135e 0x11b6239852b0052) (w 0x2592120c2d70481 0x16b407e89af14ce 0xe2c0f088c710a6 0x141c2f2846b0f0e)) (q (w 0x30f2251c3450c4a 0x4534350856d088a 0x25fc74c830f0eba 0x1fac381828510b6) (w 0x1c8c0aa89af1332 0x141c46388530b5a 0x1e0c3c385e50946 0xd14312846b04a6))) (q (q (w 0xaa4239845f03c2 0x4120aac1e708da 0x552222c079024a 0x397222fd15104fe) (w 0x115427484eb0922 0x407415486630926 0x2b6c35481d71386 0x1c6c5f68aff1aca)) (q (w 0xd143c387830716 0xbc414a805d03ce 0x45c482c915102aa 0xbc622f852b0ec2) (w 0x3f3c014804112a9 0x25c29980d90a06 0x1bdc1a08249175a 0x21bc57a87630ece))))))) (q (q (q (q (q (q (w 0x416417888db11b2 0x1d8429585e522e2 0x454422f815503ce 0xb5c565878a8083) (w 0x47dc59d86a9118e 0x3660e8838b1686 0x31406f84130045 0x2e34171875123ee)) (q (w 0x7443ac87b701b2 0xd143b082fb0eba 0xd148d2830681b3 0x28ac32386c88493) (w 0x2b6c80e80db08aa 0x1144e2829d1606 0xbdc12481d70eba 0x1042f2805d01b2))) (q (q (w 0x5540f3834508be 0x36c354824081b7 0x17941a2845f00ba 0x1edc65240db83ce) (w 0x5543b080db0493 0x2e441d6824881b7 0x17402080d90ec2 0x17941a2815508be)) (q (w 0x1068a880db03ce 0x16b46f580790139 0x21bc42987d10a66 0x141c46688c711a2) (w 0x21e46e68a0e813b 0x283a06ccdc1119a 0xb7c05a80d90ade 0x2c046848ca281b3)))) (q (q (q (w 0x36e507856f1a7e 0xa0c1e182fd01b1 0x36c02987ef138a 0x16ac466887910de) (w 0x370446388530b5a 0x17428381e70bca 0x10400482a92376 0x14c57889a280a7)) (q (w 0x2409a89de80a7 0x214c46381e081b3 0x410c59480fd0692 0x79c2f2834101b2) (w 0x291c02e80090552 0x452c02980412376 0x256c16d856a80a7 0x198206cca9908b2))) (q (q (w 0x1e7c02040db9eb6 0x14c1e582bc826b 0x3c841f880cb0082 0x10409a83b900a6) (w 0x10409a83c11646 0x34ec1c040cb80a6 0x32c39a80231ec6 0x14c17e80411e42)) (q (w 0xbf43c787588197 0x1bec6078888826b 0x16b403c89eb13e6 0x21e442985390a66) (w 0x403c46688c710de 0x141c0f385e505ae 0x1ea402e80090552 0x9fc29590590082))))) (q (q (q (q (w 0x3b0a0aac9c500a6 0x11dc0b885b7139a 0x14cc2d5867d012e 0x234443788530fa2) (w 0x9f428388cd118e 0x55459d852b20b2 0x2415481e70bca 0x329413f805d05fa)) (q (w 0x14c69d80cb0082 0x75c2718b6c82ab 0xa7472c8adb05be 0x32c09a82fd02aa) (w 0x4d416e80530082 0x32943d480530196 0x1e4c3ac40538082 0x10417e80cb00a6))) (q (q (w 0xa3c29c8c9280a7 0x221c74d886f1812 0x1c0c4d789eb119a 0x1a7435580751676) (w 0x14ac82c85070bca 0x14ac82c8c008197 0x32c3648441026b 0x25fc8a683c900ba)) (q (w 0x24154850703ce 0x104328879100a6 0x5560d28f7c8197 0x2a6c2d6809717dd) (w 0x21bc43c88530a66 0x1ab446688c70ade 0x1104225874f0ea2 0x1b3c3658b3b1306)))) (q (q (q (w 0x2f4c8b7805d02aa 0x14ac32887910196 0xaa428381e70bca 0x32e02980410012) (w 0x3a6c46684cb0009 0xa143818b3b110e 0x179409a89eb135e 0x14ac82c85070012)) (q (w 0x103442c87f6800b 0x14443809d0996 0x1c0c59d813513aa 0x416428380090bca) (w 0x25fc8a6805d0a56 0x79c02980090552 0x1602085bf0f52 0x17944c189251675))) (q (q (w 0x1740f380050b32 0x3d0c36391c0813b 0x25443cf8ec90e6a 0x32c04e83110076) (w 0x10400287410b32 0x142cc874101ea 0x22c204ec0410a56 0x114452685630f1e)) (q (w 0x5da065cae90b02 0x3d64668c2506b6 0x15bc69f8d011945 0x55604e89a2826b) (w 0x3a620bbc09d22c5 0x141c0f385e50e06 0x69602080090552 0xba40d286b709a9)))))) (q (q (q (q (q (w 0x26e44ef82851286 0x5540bb87a90bca 0x79c0208053013a 0x381a002c00522e2) (w 0x2bec658404188ee 0x1aa459086cd0e5a 0x14e002898908a2 0x482c73980dd16e9)) (q (w 0x11440ea8bdb1236 0x14c4c485931b1a 0x2522029c52b000a 0x7740ef857d04ce) (w 0x14e8a68052813b 0x2b2c4c186350b3d 0x3762ed8b3b118e 0x14c01482a91a76))) (q (q (w 0x146c683450a56 0x367400285931c6a 0x8941a24053800a 0x353c0024155938a) (w 0x69671a815482ef 0x146c6859300a6 0x70c732899283ab 0xaa44bb86cb00aa)) (q (w 0x2fb431a883b0d52 0x3a8c46682e70e36 0x1c0c75f875d1d5a 0x7544d18997133a) (w 0x14c4e2834502ee 0x146c6859322e2 0x2fea02ac7610a56 0x1520bbc05522e2)))) (q (q (q (w 0xd140bb8225229a 0x146c68053138a 0x69202ac99900a7 0x1402a85971b1a) (w 0xaa471a80dc80ab 0x165c29280550052 0x14ac0028d8d068a 0x10c0028d9d00a6)) (q (w 0x1dc1684043800a 0x1564d98dce80a7 0x160028d910085 0x2802021cec70b81) (w 0xe6404140dd800a 0x162459a898882ef 0x2ab452d41a581ba 0x2bbc12780b50c3e))) (q (q (w 0x45c04b87030fe2 0xd1448481a51372 0x277c06e85891b1a 0x310c48b8a38822f) (w 0xa7c4ad41a5842e 0x1ccc33041d58e12 0x2804002916483bb 0x15fc0c380c283bf)) (q (w 0x79e55a85148187 0x160c05a8dcd1425 0xc144518c530ada 0x32544a985aa844b) (w 0x2a0c3f98855104a 0x9264d38287121e 0x2a22133c7f31049 0xc444bc427d852a))))) (q (q (q (q (w 0xa7c62489ae853f 0x34c3b78dc8853f 0x1aa43a540d38bfa 0xb4614d88c0857b) (w 0x28da16dc72b16c5 0x18442fe80d3054a 0x166090805881a7 0x151421b80a70099)) (q (w 0x32c2178c1210a82 0x1bcc377902f09c2 0xc1e15190f485ef 0x41a154c2a9143d) (w 0x9340ab8079024a 0x210c159831b1f9a 0xa1c427884d0fd2 0x1cdc20341078686))) (q (q (w 0x14444b8808b0f36 0x68c19b408b8f46 0xe066dc87ea849b 0x3da1d6c4070f75) (w 0x57601a858f02ba 0xe961d287e70bd9 0x1660908af900b1 0x8a1e4c7cb1021)) (q (w 0x994459912b0e6a 0xebc45e42658f56 0x5b427380228797 0x68c19f43f184d2) (w 0xdfa0d1c29d0d12 0x30ec178437f9856 0xf240a642f18242 0x10361078c1a8793)))) (q (q (q (w 0x75c10b89a50d11 0xa543548b7112b6 0x59c09b801288bf 0x100a0b3cc4320ca) (w 0x2c8c516440382b6 0x1982235c7a51be2 0x83c60e446d9be2 0x11ce308876d167e)) (q (w 0x33c2029c07b00a5 0x30b407682d9022a 0x115c60f8cc905ca 0x32414e8b1d0ad6) (w 0x3b63588e4c80f7 0x1a2216cc3530565 0x1bcc37788a509c2 0x3074178449198ba))) (q (q (w 0x120423e892a85e3 0x12ae4e289ce8947 0xf82266c2851c2d 0x44da26ac173073a) (w 0x40614381010fe6 0x16ac215867f1331 0x14242e885510b5a 0x21bc43c886713de)) (q (w 0x2d3c46d88d9017e 0x41644f588ad1bca 0x14ac154850718ae 0x1b54043831506e6) (w 0x34ec13f800503d2 0x2d41a2888313f6 0x3cac2b68e590716 0x9fc59a81d123fe)))))))) (q (q (q (q (q (q (q (w 0xa4154829d12c2 0x136e4bf915105f6 0x1abc371810f0679 0x87663d821c89c3) (w 0x25da26dcd3b09b5 0x379446c8af514c2 0x306060852489f7 0x2772284c29d1511)) (q (w 0x31343b289a106aa 0x136e66784da86ab 0xc1a274c4e90045 0x48040c445158d62) (w 0x26120c4c515236a 0x23cc28dc1210b22 0x6968d781a48a73 0x2ab21c4c1450711))) (q (q (w 0x2b2c3c3805d220e 0x1d9c55588c70b6a 0x436c4e883411956 0x7a42e785f31dfe) (w 0xd1428c8d2f01a6 0x45c4d140d38012 0x172c24b851a822f 0x136c1ea8db701a6)) (q (w 0x34bc00c80090716 0x1d4489440d38a32 0x3c5410783f1067a 0x12542fd8eff0b9a) (w 0x34c28c83cb2232 0x1522069c5191a5e 0x26d470184b50966 0x2a846db43f18dd6)))) (q (q (q (w 0x1bc47778e028aa3 0xc941eb4565936a 0xfc42a88565041e 0x4214598809502d2) (w 0xa5c47984db1a5e 0xfc627a81e887af 0xd1227ac5890d25 0x1c6c2a883c71192)) (q (w 0x24c41a08369127e 0x136c1eb874f0242 0xda604381e90716 0x403449880891661) (w 0xa5c479836906be 0xf5e2bb880286d3 0x4842c889590a35 0x5a40528fec8acb))) (q (q (w 0x270423c84db0aa2 0x45c0f445798242 0x5a41c48b16822f 0x29428d80950cae) (w 0x45c152812109b6 0x2704354836901a6 0x1bc21c4c4790242 0x15f613090f11502)) (q (w 0x29ac00d83250de1 0x8c0b48fed014e 0xe248728c1d0afa 0xa9423c84db04b2) (w 0x29e2bc81211382 0x277a192c7a10c21 0x2dfc4ef43899036 0xa7c04a80b51346))))) (q (q (q (q (w 0x15e605281e90242 0x15e62bc85cf0a35 0xe2c26d80a7064a 0x1aa4152847906d2) (w 0x146a053c1211382 0xcf42bc86110ee2 0x270435480a70dd6 0xda41c584db054a)) (q (w 0x32053c4790242 0x271a1e2c3c7078a 0x2764381850d0c6a 0x373a2bcc4771036) (w 0x2674497863513ca 0x15f623b82a90af2 0x2f542a385cf012e 0x124c1e283450b22))) (q (q (w 0xe2c26d829f082e 0x11e4090836901a6 0x15fe0f480a711e6 0x10d405984f506a9) (w 0x2d842e785410866 0x164450488d915ea 0x57c0b683c7068a 0x1c6c2a886f700c2)) (q (w 0x7a42bf86f50de6 0x34c154838b09b6 0x1abc23c812106d2 0x2ce05388f3065e) (w 0x15fe0af85910275 0x10922c9c3130035 0x28344ec82e91c22 0x10742d5850d125e)))) (q (q (q (w 0x1bbc379873d08ee 0x164c2e7876d1f56 0x1e1c46c88670afe 0xc9462b834504b2) (w 0xa7c05991590c22 0x34c154838b09b6 0x1abc23c812106d2 0x23cc19783230506)) (q (w 0x35c3ad40b3814e 0x159c1e286690d06 0x124c6fd85471e4a 0x154437a8417083a) (w 0xcbc059857707a2 0x11e405388f30d5e 0x29e06984db0242 0x2ce10b8cab0ab5))) (q (q (w 0x2a041b491cd235d 0x289206bc0a71262 0x3d4c39686970e72 0xd1453f84bd0e36) (w 0xd8c1f48f1507ce 0x7a406b83cb0766 0x1ac415486f71502 0x29c49880b3042e)) (q (w 0x163460c40d781a6 0x72c22d84670a2a 0x34bc28b80171706 0x25dc52b897c8647) (w 0x20ec19181890386 0x371c39e878d11b6 0x245c1a284f518ae 0x8c1e58fb102be)))))) (q (q (q (q (q (w 0x12cc258871b1ea6 0x3b47d589ad0096 0x2cc06b8a391c0e 0x1ac410b89310a2e) (w 0x34c1b480a71a5e 0x29e1c584db053e 0x25ec12c83252399 0x24540b284db0aa2)) (q (w 0x23cc35889730092 0xccc69785190662 0x3c7c8e640d3814e 0x25cc024891501a6) (w 0xccc69786b10a32 0x34e053833111e6 0x2e041eb8b750c31 0x283a06bc5771806))) (q (q (w 0x35c1a289a3099a 0x3c7c1e583b3201a 0xc9c1c584db053e 0x4840878cf7010a) (w 0x1a74479811b0552 0xcc406989cb0d52 0x12d42a440d7814e 0x93a0c4c4991b76)) (q (w 0xb1c08b89a313f2 0x1bdc777804d047a 0xf141a281890de2 0x7a44e586a9064e) (w 0x21408781650aa2 0x23cc06981210236 0x136c05383330662 0x1634347418981ae)))) (q (q (q (w 0xc8e50382c78a92 0x18642448eef0de1 0x46c0c482591b1a 0x35c2a88323021e) (w 0x2144e584db02ca 0x34c090833111e6 0x8220c4c0a70666 0xc94535860f04b2)) (q (w 0x35c2a883230312 0x46c04289cb021e 0x59447980d30242 0x136c05383310666) (w 0x34e08b8618814f 0x1d4435487bf0646 0x13484089490242 0x162430c40d7814e))) (q (q (w 0x3b9c46585490a8e 0x252409080d71382 0xb1c2a240d7814e 0x59605389490242) (w 0x162415288cb0a8d 0x3c7c78a8619066e 0x37a44a4812101ae 0x1bc206bc0a702ca)) (q (w 0x35c0c4c4c3096a 0x21422140d782ca 0x3c4c78a87510d5e 0x252459f86ef1c06) (w 0x15e40df857c82cb 0x31b44238aeb068a 0xa5c59c8d8d0dea 0xcec0f486190ea2))))) (q (q (q (q (w 0x59411f8a6b066e 0x173c6f48189009a 0xaa405384db053e 0x1bd20b2c0d7012e) (w 0x4843a882a51636 0x5960b280a71292 0x6264798085067d 0x29c4a480d702ca)) (q (w 0x23cc08d833e81af 0x1d448cc82a482cb 0x29c4a480d702ca 0x24f419a8e2e81af) (w 0x3bfc01184df1b06 0x854107801900d2 0x29c4a4853880d3 0x8262c88546837f))) (q (q (w 0x21402681bf097e 0x484479820f021e 0x6fe06b80a71292 0x13447980a50ac9) (w 0x83c0df8339028a 0x516053894901ae 0x6fe286913b0aad 0x252447981450a35)) (q (w 0x12d43764145814e 0xb1e2a088e70986 0x211c2c88f1f1196 0x29c4a480690242) (w 0x35c0a282a50ea2 0xc9e48089d88647 0x296c127c24f1345 0x18b43cf8455068a)))) (q (q (q (w 0x136c0f488cb125a 0x29c4a480690242 0x51415282970ea2 0x35c37286f70646) (w 0x198c7eb43319436 0xcce0f4837314da 0x10d419987610d01 0x2524034832d0866)) (q (w 0x5141528751014e 0x2752199c0d70dca 0xd140f4819d1d62 0x1e7c2e78c1d0c12) (w 0x111c20a84e30a92 0x48426d829f0666 0x35c10780a71292 0x1bdc1918145054a))) (q (q (w 0x16444c843318662 0xca4053833388e6 0xd8e0a282a501ae 0x277a0bdc17b0625) (w 0x5ac3cf83451d62 0x76c01e86d1148a 0x4fc0ce829f0f9a 0x7a40bd85cf0c12)) (q (w 0x10cc21a804d06c6 0x252410784db065a 0xca41528751014e 0x1bdc1918145066a) (w 0x854198800d0dca 0x1644163417b81ae 0x1a410781210c12 0x35c3a880a71292))))))) (q (w 0x514152817b082a 0x29c4a48121161e 0x514152817b082a 0xca415280a70666) (w 0xbdc0d7028a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6936816843775835084321161184919582),(2,16711131221),(3,139104932937947),(4,2089179),(5,71938207566063035659657382),(6,136903023509662),(7,1153060608600187067),(8,56660919495866032511736614891656052791),(9,981874339568910491),(10,981891933634003099),(12,120410818961567),(13,1139539913106489500),(15,9335110965421260939444),(17,13825851550),(18,571991169893429535729608106146),(19,8781708649255073521826),(20,136903896236219),(21,68310876628332444380323976),(22,1787965339641208836),(23,127008023060649),(24,8523409194030191943849),(25,1148557009039925429),(26,110513872085161),(27,1008928926440472727),(28,1153061707440644271),(30,13423149193),(31,1842014031989407748),(32,1062978717226393675),(33,8523413693230967488711),(34,1144037462735388731),(38,13691617436),(39,8523364146487569604777),(40,56826464431440450526748535137612480516),(41,11437260579666835709971),(42,38388006945221697059070014),(43,869297544567791779),(44,8117540287063461896354),(45,8744797139563191902377),(46,1121519466879885407),(50,12886352043),(51,2096685877483642318506743509030667542080291982192874323972),(52,8670956120072422514850),(53,5192853996842396474684958559355049),(54,6936804533563573993620),(55,9187518980838674210952),(56,1121495824360300692),(57,8671010170415783207082),(58,13020446739),(61,8523395679382683476151),(64,126033542186047456325828627),(65,314474551308705529985352646660),(66,106663500800149),(67,139104932552885),(68,116011497177237),(69,9408979012005406400695),(70,1148518522038804630),(71,9187487476534151176361),(72,905320293467472036),(73,8634112161074939969691),(74,63475763668198435427893396),(78,8671005645374336860327),(79,1243039678521843730),(80,106663500816533),(81,106664775925909),(82,117111008805013),(83,1121525514127270075),(84,13020618931),(88,7859231815839272812713),(89,8670965130020590674083),(93,1252030385236402194),(94,1252047977422446610),(95,115758115625862551181082653),(96,1121523315976626389),(97,1148541614803312833),(101,9408961000907109638313),(102,968380584794800279),(103,9445872505652732403868),(104,119861130461267),(105,5111783783781174136830246094536860),(106,42374274402125505990007009168535822485),(107,9187550534625582866602),(108,631421359645206690016930554039),(109,1148544913539522743),(110,136904634433661),(112,959382182505685143),(113,136895707996247),(114,1008928926440472734),(116,16711950505),(117,75263897376231572720558175),(118,1071986469458370723),(119,140203236384963),(121,5030572429837740316502458289537172),(122,38368343376618192095424086563767552897478505701380),(123,990909029500231849),(128,242663753787876050948525039647),(131,53337524913571565908830741389195542581),(135,873801142919995547),(136,1153060608600088757),(138,873801142920011931),(139,9298280535915767529652),(141,986394983572717723),(142,77078356111383185996529823),(143,981891931754954907),(144,14295916706),(145,16711852232),(148,57491017589530227767376192838092308498),(149,8265096219756802392200),(150,11806208975238511067165),(151,117111478722739),(152,68010047310650165339529385),(153,96717644530287048760139807),(154,465562772145863416484782964224079157436420),(157,67707815851241258546897054),(162,9187550534625582866610),(165,29231214808626033813761762493379106538569716686866),(166,1297089471455658007),(167,1039908021006470981883347247108),(168,8523323609692205654185),(170,1144051207033389109),(172,115463853326510728799469599),(174,1008923428009713833),(177,972878685253361800),(178,581898015011921392295656898722),(179,8670974137219912523939),(186,96717644530288698027581469),(187,38388006751547119590752260),(188,1297089471455674396),(189,75264413988672070538141883),(190,314474552895260648106686373943),(192,777511577262194832877031866391),(194,1013420429225042077),(196,581896200774628227214034092181),(202,128452426897001783578976291),(206,9187537017779453403231),(208,7969952817077028200605),(209,65894058083342404176658583),(210,41875448773281600717400883214907891868),(212,15704514671),(217,591805161845449396496268337288),(219,100067035119783),(221,94569275629730),(222,8633950029289935356063),(223,29622150978320222617223190),(224,105564995961004),(226,161631296610338),(227,1878059873988960291),(228,65289853504521011769712796),(230,7121298996998348071081),(233,959377234837668009),(234,8265109729455568773289),(238,1148549312391405783),(239,140204444532948),(240,208915598680155),(241,4685882870672667492414),(243,1788045606406217762),(244,16913473660),(245,127008761438399),(246,8523413686083470680233),(247,1121523314096832623),(248,1040449175828365478),(254,2170443155347414701820859834843140),(255,264946674236744958718098243588),(259,1135030266031145053),(260,1121513419298078868),(264,8744752085973725454484),(265,58639912860837070832418975),(270,42540427869410970600658439724846244018),(271,70730278001244872233148578),(272,1148557009844969660),(274,6937198163463557751792416680845403),(275,792374714829109685930913316909),(276,1053961073685209257),(278,990910129817362633),(279,71636972352453842398707867),(282,828757450534731912),(283,626472923591306706336095830185),(285,864795044787560597),(288,9187532460847539142748),(290,127007485927587),(291,11806208974138999431207),(292,185592074988371976527678445926510913764113509664522270),(294,65893467774016297914032279),(295,569510453226041989244564373598),(296,11437481256048577101871),(297,210015244501039),(298,8670951617024228761763),(299,11879669928),(300,1144028117692047542),(301,77378373745326615627628704),(302,4685896368825018261526),(306,140203236532417),(307,145657137991884338798340874955976585134084),(309,999917328870744223),(313,9187446938639141339232),(314,9408686257138100986029),(315,4686036005155095937084),(318,1058472920119435445),(319,136904701567159),(320,8744747601617900683469),(324,231452701007907),(325,11363577186163292930067),(329,227054654545955),(332,8523377664434552348835),(333,13020602547),(335,16711598134),(336,1040442027123564713),(338,13020651699),(339,8670929088578986623156),(340,1785946),(348,102266259726501),(349,1121515067156111509),(350,140754603040999),(357,8633940987450157948983),(359,767590531287203668070379274278),(360,8670987645270283952290),(361,65894427130826514442191003),(362,16711942240),(363,16712024175),(364,93089686439286748240650260),(365,140203505017030),(366,9187550532425150292137),(373,71032915176425711759376542),(376,9335025395928023793826),(377,8523413695980551971017),(378,42207816661556878878847949391676227754),(379,76775497467204114939461799),(383,990909029500354708),(385,122609372487847),(387,8670987630974753603747),(390,9408879932265459048623),(393,8117526762517664342170),(395,115759259409573960326201403),(398,38386973832960382882734102),(399,1013420430030348438),(402,9408979025202566045883),(403,623986464415541483272160075796),(406,909835989534924979),(418,17047691390),(420,12765570287955625025562),(426,114856217869524886367338587),(429,208915598319661),(440,6957180959235652813733030173253714),(441,16711950460),(444,1139541013624791229),(447,71637488753188319459180716),(448,351306062319861790),(449,14228742341),(450,8523328119890110873736),(451,4686036005156035477596),(452,69520318740566016661037076),(456,869299194237984938),(458,11806208971939909066784),(459,38388006954237690930192437),(463,9335047913926093742274),(464,16912810093),(466,7748821341412801832588530250137604),(470,77682892884760976852254894),(472,9445881522748330254529),(475,2435177404755278446596),(477,74956278805445373977673746),(480,140201558532279),(482,1148554808003125435),(484,29017023774026831470190596),(485,113262651236539),(487,1144019871287689398),(491,9187446939739324260500),(493,63477776521376308217160526550167724093),(498,70729171052474814881349786),(501,69823804916390844010143910),(503,968389381894693023),(504,1711506413577936956),(507,1121519466880237663),(511,71939757254711858424995998),(513,77378373754336014173986971),(514,77380661164109754017374368),(515,140202833862830),(517,12175328513094859710533),(518,9335110970919355900075),(521,8523265057948710543496),(525,846779545894019226),(527,9445881497456609804470),(528,208915598581837),(530,314466089787212430762798628902),(531,767590531287203668072459927574),(535,1459212463857246274),(540,945861453542462872923078123630),(541,129208119845033),(542,1139547609687924923),(543,53170702047532253050058401711535652868),(546,1270046982769172501),(550,114857251004304201096339509),(551,1135044010329202889),(553,210472778704296257388619669508),(557,963883583378350274),(558,1035945575865442498),(559,71032915266498804355358901),(560,628945780359091657592909742250),(561,119989835609852520901795844),(562,628948803632889400947344056488),(565,1148557008704356545),(566,9408979015306156105921),(572,16711852225),(573,16451042332821105475138180444626051076),(577,65894353240252030246445119),(584,5152316418058797682647630043562154),(589,1144019870952112191),(593,264946674236677399775751061508),(597,1523770),(598,1058472919515340958),(599,126034501605920164077453380),(604,14094388938190638989439),(612,1144037464950333535),(615,32039412254177979615526942),(616,12618072894360322195535),(617,8523265061247782371497),(618,96718751479049958212435999),(619,1040451924607434935),(620,71939757254716805422211253),(621,16711639223),(624,586854611388841198776564859037),(628,71939277558298949392384158),(630,12986944727639021781071),(632,1513262256791076940),(637,3651249714898507518321113768321089),(638,14698569890),(639,139104932602025),(640,1139547610761666747),(644,1058472920119468215),(645,4685909891720541683774),(648,1148557008972816567),(653,1121517267790086306),(654,1148547663124029642),(656,9408812373322172489902),(657,1153061708313141463),(658,16711868616),(659,1121523315238387913),(660,981902380739748003),(670,2877935295169348952082),(673,1139539363350618269),(680,8818602118711533289630),(682,136351925583923),(684,136901278638132),(685,71335294322393141763981475),(687,15237582615369187074103),(688,136904701567186),(697,9445881507353758179538),(728,12765709898993914953754),(732,5192928283219166453645179050442920),(733,9298167939327274491990),(737,114856217959603480078295148),(748,102762052371028396944760900),(751,113262516986039),(753,12987079838376353505357),(755,102762273731957281459183645),(772,123709890928812),(773,1139534415615500477),(776,1153060608600088763),(777,8523287575947384266902),(779,112161730027669),(782,127007687352483),(785,117112149811369),(787,106389051204313617334280223),(788,1071983720075288739),(790,909835989534859443),(793,1783477685348655150),(800,945824576950983527901086203934),(810,8523341629039725543619),(814,1121520016971964564),(815,1148536116775346377),(816,140202699579566),(817,1144037465621479638),(818,210015244443727),(819,77380587561800836184490164),(821,1058467421688979645),(822,1040453574143418569),(829,58490109069150131256158564355878387800),(832,76171108344370895294890181),(834,9371999958766017953958),(836,7600905337914900496554),(837,8523413684433464918178),(838,42540427901601340852380036994216444084),(844,77379554490087314434810015),(850,5152304035937067338100004558880938),(851,628945781761215354425767657635),(857,69823804983961882663174342),(860,77077839584549566758142111),(861,11363685296194319745077),(865,1053937981793280162),(877,767586904509744824182049849366),(895,8518926508086707586727685281718276),(896,116561185939540),(898,17181909160),(899,68010268680586249377489056),(901,208915598680141),(902,208915598417965),(905,16913375466),(906,71939757254703061325463722),(910,77682819030223540308320466),(916,102762089264516544363667485),(924,4686036005156035502171),(925,117110270763172),(934,237501088940082),(943,8523409194030191943830),(949,37782916774043986510127124),(953,9335174003719872667816),(964,14093884489946221781051),(974,1148547112696996033),(979,215427258796989490610053750803),(982,1139547610694820027),(990,1751936541212688388),(991,9335110951675620638893),(992,1769950939722170372),(993,216060678782980),(994,1787965338231652356),(995,1274554980711415812),(998,16711852201),(999,1747438439814627332),(1000,3514721),(1001,3481957),(1002,3514709),(1003,3547457),(1004,631425892858739786951614193842),(1005,1769956437951479812),(1006,3416427),(1007,1783467236833591300),(1009,1823999633479925764),(1010,124824616366432827151122451),(1011,213860246470686),(1012,3449141),(1013,217708537167902),(1014,233103042428978),(1015,227055728476210),(1017,231453774987314),(1018,235302065684530),(1020,2285845),(1021,1008922878186037335),(1024,3252503),(1026,3186971),(1027,3219739),(1029,2832533599670691072058737543954222085554233394),(1034,3252519),(1035,3285287),(1038,3219755),(1040,215509513912350),(1043,1878059874324602930),(1044,9335124487216131694765),(1046,3416373),(1047,127008760971335),(1049,9335065929974743187604),(1050,3547445),(1051,16711852213),(1053,3449143),(1054,51509836397080758508655971241354838034),(1055,2877980331165824040988),(1056,3383611),(1057,3416379),(1059,136904298897601),(1060,120411020501149),(1064,9445881522748464570551),(1065,3383643),(1069,3252551),(1071,3187019),(1072,3219787),(1073,1148557008301629613),(1074,475426708156490181922646114440),(1075,3416411),(1078,31243054418382051320913173351226788044310579699734),(1079,3449173),(1082,1720444884026400827),(1084,3449175),(1085,229254751731762),(1086,1751946989861617668),(1088,139101174407337),(1089,4685882870672667426838),(1091,37782916796577929981739082),(1094,37782916801080430097506354),(1095,8707921672413096992955),(1096,213861655527428),(1098,1144028117692047546),(1099,210015244181551),(1100,1139534415078768788),(1101,3416421),(1102,3449189),(1103,8670969634721742938274),(1104,139103053766828),(1105,7969898764534040232084),(1106,628931575333132726761755623594),(1107,3481963),(1108,4685796232328471827211260126486578),(1109,225328059175747842285173432324),(1110,4685968440714922221590),(1111,3481969),(1112,77077802691065819533222057),(1114,7416419872882147115029),(1115,846776247359185044),(1116,117110606323893),(1117,1071985919098699949),(1119,6789217068525479542932),(1120,8670987645269411512482),(1121,9298230999068712730826),(1122,131407411994782),(1131,23576857680345388586074116),(1137,419241834279351912785577028532142442954756),(1138,972894631594852509),(1141,130857387475139),(1143,7121289991998116544671),(1144,65289853509026811628535944),(1145,129206912049330),(1147,552186547411574018525864583304),(1149,8265123246297402040404),(1151,9445881519999484223681),(1152,623986463972580912181482545172),(1153,14056990994651775721527),(1155,1720444882952609847),(1157,14094177265709348806750),(1160,9445872512798752776298),(1161,571996610686721521227194974366),(1164,14094177263506634293307),(1165,1040455223477985475),(1166,1751948089373245444),(1167,8634085152667758051421),(1168,25692219515670119061798916),(1172,23576857594774246886965252),(1173,22972025741072761161400324),(1175,981902378591215668),(1176,1058449279075770522),(1177,1765480880367058974),(1180,7969898769481842556951),(1181,136354475982943),(1184,1139540462862434491),(1186,9334921800491271078058),(1187,1711506413509763132),(1188,1071985916682657955),(1189,120960709206164),(1190,8744752092571600642226),(1191,9482765986102764806313),(1192,67708074119171288990154888),(1195,628941248031101353738081099946),(1197,14430134434),(1198,140201558532283),(1199,210022760964158),(1201,1071983720075174051),(1203,1153060608532717725),(1204,7121298999746992873631),(1205,127007687401635),(1206,1148554809949610153),(1207,140204444393665),(1208,1153061708313141435),(1210,38387010757986372681130037),(1213,71939757254718455763452074),(1224,76473229051250618362519739),(1226,8781708643209840279722),(1231,77380587561803036952789180),(1234,8671010170416655884454),(1236,1040442028197372083),(1237,1062978719843999914),(1238,1062978718837366954),(1240,29621708125842119395303462),(1241,1724947384008138837),(1242,846779546430947482),(1245,14094366420192233250910),(1247,161634853437479),(1248,124258908389563),(1250,16711630906),(1251,37782916783066031587999818),(1252,38387010744478322578120754),(1253,124259109585058),(1257,77380587570810236207530188),(1261,70730351792736861527957666),(1264,71335294344907292147138732),(1267,7158160957198992457890),(1270,636371002780062700081599815816),(1276,1035951074228297823),(1278,5192923327529594511459018358603956),(1283,1022438076189417620),(1284,115460459517489109137350766),(1290,7969930299079226826901),(1292,4685954933214507868182),(1297,9445746396615688134849),(1305,1148554810150625467),(1308,8707921668563799457955),(1312,1117015867253227609),(1313,7969898769481842557078),(1316,8523413693780588945577),(1318,1040449725584162985),(1319,7969898763984284418198),(1320,1071986469458452675),(1321,210564865810485),(1323,11437553318590417379366),(1326,131405465510039),(1327,8523409194030192017609),(1329,208915598417973),(1330,1720444884026351671),(1332,119860995883091),(1333,139104127639708),(1334,1148557009912447166),(1335,7416460409127956734121),(1336,1148557009912447198),(1337,3383607),(1338,1148557009039925468),(1340,1062978719374139562),(1343,8781708649255677542556),(1344,1139541013624758459),(1346,28413151358217949832331284),(1348,129208120131762),(1351,1117015867520950365),(1352,633902377806125302675316146362),(1353,8523413693780588830883),(1354,140754468577483),(1355,1139547607875961019),(1358,1342104578082299938),(1360,140203773485214),(1361,1121523314969731241),(1362,199018987479082),(1363,1071985917487964323),(1367,623992812530671267157087068330),(1369,1121496924677259414),(1371,1040449725718405270),(1373,38387453335714659312222246),(1374,1148554809949536449),(1375,66497967581804913314971796),(1376,1387139475112869893),(1379,1711436584387829820),(1380,16711901310),(1381,3383679),(1382,136903694655657),(1383,3416405),(1384,1866199586675567109017255218135060),(1385,1040432131384615062),(1386,139101912703165),(1387,1153044664272191577),(1392,4766938251655293093886633455280302),(1394,14093884482799194873915),(1395,1148524020402397338),(1401,210015244263471),(1402,3416445),(1403,1720444882482896927),(1406,584378731273453515671596269730),(1407,1121500773102297238),(1410,8523301090044801261718),(1411,136904298635433),(1412,15237582610421116452943),(1414,136903493492920),(1415,1121517267790217412),(1416,855787295844245658),(1417,210015244378174),(1418,9371950397727291392174),(1420,68010047306144916444643484),(1423,113262516822174),(1424,1071983720075550921),(1427,1720444883154165822),(1429,1071983720075288745),(1430,1071985919434088617),(1431,37782326334113491792052244),(1433,1720444882751332383),(1434,136903694672041),(1435,8523413676736950714534),(1436,119857237680279),(1437,25502392412),(1440,12765583798754507153434),(1442,25502392380),(1444,1153060608600146107),(1445,16711868597),(1447,5),(1448,3383639),(1449,7969952822025636094100),(1450,127008022913193),(1451,1720444882952658999),(1453,17181909207),(1455,3137917),(1456,4686036005156035461182),(1458,17181909173),(1459,14093884482798926389303),(1460,8523368657784113799318),(1463,123710025162926),(1467,2080894),(1468,69823841877448930570567874),(1474,1720444883153985567),(1476,9408807868623838847150),(1477,16644759751),(1481,8523224525002375504008),(1486,1711436584052072501),(1488,11806208973589176557600),(1489,11437274093764252966934),(1490,6936816843473419116916579118497796),(1494,1121499673590669476),(1495,11437274092115052650518),(1496,29622150964808873643917362),(1497,140204713124024),(1498,1720444884026662999),(1499,140204713124056),(1500,4584334658850107962300436151820446),(1502,1153061707843379390),(1503,15532978257561177964597),(1505,9408879919618994905257),(1507,210015244607582),(1508,12986944727088997507152),(1509,12544200349672563974212),(1510,71032915271017248933298363),(1512,1153061708313059515),(1516,38386863053415099488682022),(1517,136903627710648),(1518,72241988714110318246510746),(1519,12765845008632473411666),(1520,11363487116369903132708),(1521,8781708649257959547050),(1522,37782510954696409776357408),(1523,1040456322788008085),(1524,124258908332215),(1525,1153061708111864030),(1528,11363464597822077575204),(1529,77077802691061421352493225),(1531,128656686538949),(1532,128657827389637),(1534,8338874184453332582580),(1537,1121517267924459668),(1538,102266796671027),(1539,17181909161),(1542,11437274092115052650534),(1545,12544222869869724082244),(1546,12618469214426065682454),(1548,65289669010055928265121957),(1549,139103322218668),(1550,139103053717676),(1553,1720444882482815007),(1555,229256563482677),(1556,1153060608599883932),(1558,1040435979809480854),(1559,11437260581316170539046),(1560,581901641235950890175106957470),(1561,11585127268431583174682),(1562,8523251547150365376681),(1567,869297544769233062),(1568,11364045620448124641330),(1569,1058450378654703779),(1570,828759099801927717),(1571,8117540287063193477299),(1572,16711753912),(1573,1013427026294882473),(1576,572016533485207614),(1577,7416419872882147115156),(1578,71636972352453842398699675),(1579,1144037465285902431),(1580,128657088421972),(1581,140204713124009),(1583,1071985919434350793),(1584,65289410724112048598565023),(1585,572025879334207580),(1586,69826169618494),(1588,12617996334815991488582),(1589,12618144953603694714950),(1591,1720444883153903647),(1592,1071985919434211494),(1593,1711436584387518493),(1594,76773873942032803291283615),(1595,8265105231896610824278),(1596,1004406083547447455),(1607,7527113854721228750996),(1609,337809006997422084),(1610,104575662488404121520398365),(1612,210563054059570),(1613,4685914399168258334775),(1614,14020660539480503435444),(1616,139103993340097),(1617,445897599560597508),(1621,15906611389),(1622,1878054926186668085),(1623,17181909193),(1624,131405465313438),(1626,1153060608600088769),(1627,140754200207561),(1630,1747442836787339282),(1632,38387453497865138430500917),(1633,11437553315291949621270),(1637,628943363761993171978040287433),(1639,16711852215),(1642,4685968426419324624922),(1643,1720444883825025079),(1645,93090424349583742737989661),(1647,12617996333166656921622),(1654,16644915299),(1655,1252047977422446613),(1658,1040449725517078711),(1659,106663500800151),(1661,102266125508775),(1663,12618144956902162472982),(1664,12544200349672429494291),(1665,990910129817329860),(1668,12617996333166656446483),(1669,208915598368821),(1670,12617996333166656397331),(1673,1121517267790217364),(1674,1270064574820999191),(1680,8117526774614708166811),(1684,130857387614403),(1685,15385007945872021471258),(1687,129206710657187),(1689,1053954476615459010),(1690,8265114234705067671688),(1691,1720444882952659003),(1692,9187519002281500098761),(1693,16711753911),(1694,179227039744071),(1695,12617996333166656921670),(1696,208915598368813),(1708,11806208975238779568175),(1709,29622077177831479294066738),(1711,4612172442925231693850),(1713,1148544913002586302),(1715,229253677752355),(1717,11363640238757300838436),(1718,855786745484386458),(1719,8744603470484557111450),(1722,9445872493556225515707),(1724,242661033077579106528583368726),(1725,139101912670389),(1734,17114800353),(1735,14093884479500391555127),(1739,93696436785893249061896230),(1740,1062978720179380399),(1744,63477654977974575030106340879084773458),(1747,37782916629923850497703956),(1750,210015244607550),(1752,314464276250909056229360156710),(1755,9372022455321329320094),(1757,119860593516741),(1758,1071983718196175017),(1759,12544348970109601751060),(1761,11363464596172608692259),(1763,105565935509676),(1766,12618009845614873600022),(1767,1720444882751512638),(1768,12618144953603694714902),(1769,905332389907071057),(1771,1720444883825287255),(1772,1153061708111863998),(1773,1148544911525994665),(1774,1040437629345521833),(1775,106390158035981836896362576),(1776,7859218286896368222344),(1777,990909030104408265),(1778,1720444884026613847),(1780,995399983804268701),(1781,106389051217824416216391709),(1782,11437274093764252966950),(1788,1153060608600146101),(1790,3137883),(1792,8744675526429528965284),(1793,112162871140533),(1795,1062978718233223331),(1796,199018987479114),(1797,1139515171880214698),(1799,65289890294415920855236744),(1801,1720444882952577071),(1803,4685914397519326462002),(1806,124808261599429),(1811,1148557008301629628),(1816,1711436583582212125),(1817,11363464596172743024660),(1819,14093884482799194873911),(1820,6789212563826609037448),(1821,38388006945224995862224951),(1823,1711436585126076501),(1829,855785096552456355),(1832,1139540462862295221),(1833,11476992165),(1836,1148520721666203814),(1837,1720444883825336407),(1839,11363757335096324431908),(1840,12544348973408069525572),(1842,11437553315291949621286),(1844,16644497575),(1847,1148547113099509926),(1861,828755251310133297),(1862,4381532852685511177221188602749064),(1868,4612172461069388365874),(1869,37782916801083178608140338),(1873,4686036004055584088123),(1876,8523224523902394065032),(1878,4686036005156035239995),(1883,11437553315291882373142),(1884,16711753921),(1885,9408852909568317587649),(1886,11584929111147557642266),(1887,208915598417979),(1890,1711436585126027349),(1891,127008761307339),(1892,1148544913472209071),(1895,1153060608600137909),(1906,1144045712696787135),(1907,9335124487216131555484),(1909,9298154414233064259749),(1915,968378385771675817),(1918,118211795779732),(1922,1148544912465666214),(1929,139101912670395),(1930,112163139592379),(1933,1148557009039925461),(1935,1139547610694721729),(1940,8781708641010212880551),(1950,1013427028240990356),(1951,1878069771338784859),(1956,1148557008972718273),(1957,1040435979809628329),(1961,131406606360739),(1963,8523418197381021769911),(1971,1148557009174143183),(1975,990909030104334487),(1978,1071983719001669795),(1979,636377653495523686558526054554),(1980,9408879927317589729454),(1982,860287595661549730),(1984,1148547113099706558),(1987,117659959255191),(1988,9371810785588482990238),(1992,846776247694729380),(2002,102265185853589),(2005,1062978719843868847),(2006,14094348423388057296958),(2014,1116998272918429749),(2016,846776247694729364),(2017,963883583378350277),(2019,113811936993429),(2022,11584848046354197815322),(2024,94909827262577441050689562),(2028,1121518367436062918),(2034,8670969634170376544442),(2040,1121493075581255844),(2046,8670987643621016510623),(2048,76472675576851569235566740),(2052,8707921672961711890605),(2060,122608030015637),(2062,106664910143639),(2067,1116998272919437369),(2073,1062978719843958959),(2076,106663500767381),(2080,242664660703714292890971103287),(2082,8670983145520625238223),(2086,767580859659038056000489144342),(2088,1013430876733325493),(2089,855784546461073557),(2090,475425196777588976188991881266),(2092,1008923978503880793),(2098,1058450378587398298),(2099,1711436585058705461),(2109,71335294344902343807885467),(2111,1144050657680343103),(2112,855786745685713044),(2114,124258908332213),(2116,1144045712696926382),(2119,7527140881267734954138),(2124,1116998272784769085),(2148,1769964133459124247),(2154,1058458075168858268),(2156,1139540462862434485),(2158,9445746381770938777769),(2159,71335294173751263377039523),(2166,12544457057050414473301),(2167,1860040527677186101),(2168,846779546229661850),(2170,71032730672951778725888163),(2172,76473229051235223052107945),(2175,8707921672963188465868),(2181,1153061708111864023),(2190,58337681405931763935813792),(2191,77077655112609079869554862),(2193,972882535221813384),(2194,631414709925937440260623696008),(2207,1121520016971964612),(2208,138554371711148),(2209,239462111712264469002336358348481760792121526676840466),(2211,139104932602037),(2214,16711868585),(2216,2040038),(2217,17114800321),(2220,139104932864213),(2222,8707921672961711882405),(2227,242661032893111665791353634836),(2231,16711753897),(2232,16711753909),(2234,230),(2238,9445746397716005068959),(2248,14094370921041806483550),(2262,130306356609221),(2267,810740296265965623),(2272,8265114235804579315848),(2290,210564866211900),(2291,4686036004055584063548),(2298,127008761045163),(2299,127008761307302),(2306,15704850541),(2309,9371999958766018216134),(2312,127007016403107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1234026859111c9 0x4840bd86ed14a2 0x1d440538949041e 0x5ee06b8145054a) (w 0x294424688e50099 0x130c14041db8dda 0x453448989f08503 0x10542b3856302d6)) (q (w 0xa0402688e50866 0xa940bd857703b6 0x83c10a81450ea2 0x136c4a4812101ae) (w 0x37a411740d7814e 0x10cc2924145808e 0x18b4224852482f7 0x272c4e0817b03b7))) (q (q (w 0x34bc06b86dd0dbe 0x1074169417b8a2e 0x1d44152900914f2 0x8be10783370676) (w 0x23cc0b28bcd01a5 0x83c0258d2f0656 0x8bc1b0836d06ce 0x29c28b857702f6)) (q (w 0x384341875a81a7 0x107430c85670ac6 0xa948048a790cd6 0x12c0698d6d0ea2) (w 0x5ec117836d041e 0x34e05385170aee 0x1d4415284172011 0x1504601818901c3)))) (q (q (q (w 0x15dc053820f01a6 0x34e0bd85171a5e 0x23cc357848d20f5 0x12340ed4165810a) (w 0x34c02688f3086a 0xa945ee89c08313 0xf5c0b2818903b7 0x35c05380d3009a)) (q (w 0x34e0bd85171a5e 0x148406384e70cd1 0x158c42480ad1e7a 0x105c20a90330ace) (w 0x15dc47280470d5e 0x43c0ed40c78a2e 0x34bc0bd80d3018e 0x31e06b80a70a2e))) (q (q (w 0x76c47284330245 0x34e2c880a701ae 0x48e42387cd12f9 0xdcc3e6870309f5) (w 0xaa414b8d8d068a 0xd1419381238246 0x4564447884702cb 0x1c6c26d829f1b1a)) (q (w 0x23cc14b80c701ae 0x240423c89d882f7 0x136c4798297053e 0xcea0c4c345018e) (w 0xa063b88c1d041e 0xe22163c6111322 0x16ec0c4872b12de 0x7a406b84db053e))))) (q (q (q (q (w 0x26740538591058e 0x62606388f3052e 0x1502034c06914f1 0xcec3798aaf082e) (w 0x49c49542d38d5e 0x16b43518b4f016e 0x1fcc433822b0aba 0x23641c3827710f2)) (q (w 0x14340f4878311b6 0x110438d8345053e 0x25bc1c489a28457 0x15042e7822b0e56) (w 0x13425084350c5a 0x624169820f0dd2 0x5ec16381e9033a 0x136c14f80970b22))) (q (q (w 0xa5c1418409018e 0x1a415480d311e6 0x34bc05380d703b6 0x10d4070804c8313) (w 0x8ae140861081c3 0x34c0c480e10411 0x29c06b81db11e6 0x1340a08d1281a7)) (q (w 0x8fc6558b0f086a 0x76c06986e10676 0x512069c0d7014e 0x34c19a80a70b22) (w 0x16b41c4892e81c3 0x231c4298a250baa 0x24154872b06aa 0x5160f4819d0f6e)))) (q (q (q (w 0x8c30f872f049d 0x48c00c889f208a 0x5146c68345064e 0x35c38d84db053e) (w 0x34c07e8d2f018e 0x1d5c23c829703d2 0x29ac2c88545012e 0x6637b88f301c2)) (q (w 0x211c1a2819d070d 0xe1c56440e192de 0x7a42e7819d0c32 0x363489f81648247) (w 0x25c29f80e10246 0x35c38d84db053e 0x130c2e786f7018e 0x37a414b8a6b03d2))) (q (q (w 0x34c47983350032 0x120c5b040e1814e 0x363432e8345070e 0x5160f485cf0246) (w 0x19743d98403023d 0x8e407081450246 0x37a42618a6b009a 0x29c26d86f70032)) (q (w 0xcd406380d70e36 0x6606988f30656 0x16242a3809702f5 0x1abc00c86f3082e) (w 0x38606988f3066a 0x16bc091cdfd0f05 0x1864192834518ae 0x31c06b871b0b9e)))))) (q (q (q (q (q (w 0x3f40708b0f0552 0x123423b8d2f00d2 0x1abc00c86f3082e 0x1a606988f3066a) (w 0x105c0348de91a41 0x1abc19a80190de6 0x6606980a711e6 0x1862034cd2f0a36)) (q (w 0x9dc0f440e19e26 0xd1462b80e10c1e 0x45a070c5cf0682 0x456430483612102) (w 0x2a8419b806901c2 0x46c08a86a90dce 0xa944e0810f010a 0x29c69780d30032))) (q (q (w 0x6606380d70e36 0x419462181370349 0x12f42588e0680d3 0x1a543d980691c06) (w 0x59c2c491590d26 0x4dc009815b0166 0x48483285191886 0x152a069c0a70032)) (q (w 0x1846dd80b30576 0x381c62181370026 0x6409090650a32 0x25fa070c591014e) (w 0x4842c6853b00e2 0xc1c566809c80e3 0x1cac038854b057e 0x136c07084c10f6e)))) (q (q (q (w 0x1464059874f01ae 0x380c10b839101a6 0x29c00c81211886 0xfc402085b280e3) (w 0x1e0c46c8af510ce 0x1c6c038879b068a 0xd040b3850301ae 0x4848328c4301fa)) (q (w 0x6428c82a9014e 0x34c06381e9033a 0x11dc09185b28083 0x1c61a2819d0e36) (w 0x27637b91e52321 0xd1404e80711c0d 0x6740208069157a 0x140c06380d703d2))) (q (q (w 0x3f41a081670552 0x48483285191886 0x10606980a70032 0x282423b8d2b11b1) (w 0x29ac1a284c91c0e 0x34c0208f1f064a 0x310c832813701fa 0x140c28c82a90242)) (q (w 0x35c38d80c70032 0x25fa00cc4db014e 0x16148a6856908a2 0x3eac7a98a5d0e7a) (w 0x219c2d980fd20ca 0x140c358919111b2 0x34bc4d680ed0a52 0x1e841a28e0708ee))))) (q (q (q (q (w 0xaa410b855b0eea 0x2f6a020c0190052 0x22a435389871832 0xa141cc82e90b02) (w 0x18944d089dd04e6 0x12c43d083450082 0x26b43ba85011b76 0x28e42ad8e0701da)) (q (w 0x21c15484db053e 0x14a410b86b10546 0x10600c80291a5e 0x10f43d0855105e9) (w 0x24c409c810b1692 0x1045408a6b1886 0x136c00b86b1042e 0x202a020c0190052))) (q (q (w 0xa7c58f86d11fb2 0x1b2440540698506 0x136c14f806907de 0x1f0a034c2830052) (w 0x27744108cff016e 0xeac47a89d713b2 0x10e43c38b570e46 0x219c43c87f311b2)) (q (w 0x315c12185b3110a 0x42c7ec802301a2 0xa0c034833b01fa 0x11dc211841d0eaa) (w 0x21c4bd89570dea 0xa7c3d78a6b1502 0xaa43d0834509b6 0xa7a034c0190052)))) (q (q (q (w 0xe644ea40719016 0x112c82c89eb03c6 0x27614f86c90882 0x27403882851345) (w 0x2761a282a9053e 0x1b22053d14d1311 0x136c04e80a708ae 0x1ebc3d080870052)) (q (w 0xce40448abe8167 0x42c05982a51382 0x640348215001a 0x1db45358a810082) (w 0x1a63a884e0801b 0x96404e810f0671 0x6401484db001a 0x256c3d787a1010e))) (q (q (w 0x2a0453580690eaa 0x1b84230400d8082 0x1e8454084db001a 0x3f64038400d8f5e) (w 0x1d4c27384e50e5a 0x45bc34540c78506 0x27aa069c32d235a 0x1104225905918d6)) (q (w 0x10e446d887901a6 0x2a04535806900e2 0xa0c15483450082 0x3415286df0e36) (w 0xa404387a10f5e 0xcb206bc4db0032 0x1d4c22b8d39235a 0x255c06b80a701c3))))))) (q (q (q (q (q (q (w 0x21c36f86e1018e 0x1e8426d87af1502 0x3415280190052 0x6400682a50166) (w 0x1045408a6b00d2 0xcea053cb5b001b 0x272059c1b71efa 0x1bd41978a9714da)) (q (w 0x21c01486d1083a 0x29ac09c80b300d2 0x640068b49011e 0xa9426d80411502) (w 0x124c37a40c7814e 0xa943b9832f0796 0xcbc5f183c481af 0x35c038879914e2))) (q (q (w 0xa426d80a7018e 0x1045408069010e 0x345a48019011e 0xf12053c28314d6) (w 0xc3c12d40c78e62 0x21c26d807101af 0x11040f1410f8052 0x2b5c65780d313d6)) (q (w 0x1a438884db021e 0xa0c09f808f0082 0xd141c586df054a 0x2a04370833b018e) (w 0x29ac0068b490272 0x6401482a9014e 0x1cf44ab80e081a7 0x1b7c15280190052)))) (q (q (q (w 0x13947ec40e18dc2 0x31c06980e109ce 0x29c370833b04d2 0x2d2409c8a810ea6) (w 0x962053ca6b001a 0x1b2c22e40d381ae 0x25dc142807081af 0xf2c04e80d70d92)) (q (w 0xa426d829f01a6 0x28cc2dc898880e3 0x256c19e86e100e2 0xa4053821d0eaa) (w 0x4fc26d81390166 0x2a043888a6b00d2 0x2d2404780870082 0x1e6a006c019001a))) (q (q (w 0x1a653887a1018e 0x64014861f18ae 0x276043897680e3 0x202422282d90209) (w 0x1f40a984110f8a 0x1fa443385ad0b56 0x236c46c8b4f032e 0x2d5c12e897517b2)) (q (w 0x25f2053c28505d2 0xd14053800d0a02 0xaa426d829f062a 0x1c400c802901a2) (w 0x2a544e9409d813a 0x2743d081df0a3a 0x27600680190052 0x1562059d16f13a9))))) (q (q (q (q (w 0xa7c18a80b3014e 0xa406882a909b6 0x2d243d0834501a7 0x1404043809d011e) (w 0x2760388019001a 0x35e4eb85d113b9 0x644123905900a1 0xba44ba8a5722de)) (q (w 0x1fa42e8899b17c2 0x2e45a788e10fae 0x21e441d886d016e 0xd1406b8b5711b6) (w 0xaa463b829f01a2 0x43e74583de81c3 0xba418881c3035a 0x3844d082cf17c2))) (q (q (w 0x236c41d87e90732 0x35c5ab88e10fae 0x3861a282a9053e 0x3844c385d11301) (w 0x1df45a483410f42 0x136c038809d0b9e 0x21c00c80290552 0x33ba038c00d0a02)) (q (w 0xacc26a87db0ffe 0x1b6c14282e9044e 0x175c2e888fd1336 0x236c41d87e90732) (w 0xf8204ec8e10fae 0xa1417482270792 0x268448284270bba 0x20ec3eb809d13fe)))) (q (q (q (w 0xe6446d88e10fd2 0xca4773409d81ae 0x1c6c4fc86a90eaa 0x2743c3878501c3) (w 0x1e8425083450732 0x2d241a0836f1e26 0xa7c2e780d70efa 0x6401482a909b6)) (q (w 0x15340068501010e 0x276020807112b6 0x256c00c802901c1 0x1061b7804100e2) (w 0x1fa43eb8cdb087d 0x1043c288db11c2 0x23ec1a08f130942 0xa14482863b0c72))) (q (q (w 0xe6404389a105d2 0xa4154862513ba 0xa7c00685010032 0x23c4c3404189b6) (w 0xaa431280410efa 0x10600680190052 0x187c020806916ed 0x31c0ee879a8083)) (q (w 0x29a034c7a117a2 0x25f4154897714d2 0xa426d829f062a 0x2740068501010e) (w 0x640388069068a 0x36038914d0082 0x453400c802908c9 0x2e744cd87670682)))))) (q (q (q (q (q (w 0x23ec5ab88d915ea 0x275c26d829f068a 0x1400c8029040e 0x1572020c00d03d2) (w 0x102405b84850996 0xb0c0a480a3020a 0xc241ea880510be 0x129c19c90f10f9e)) (q (w 0x27ec2d685ab01fa 0xa5c02080d104aa 0xd041ab83591336 0x2bd44338767173a) (w 0x2d5c46d88d910f2 0xc541a288fb1c76 0x81c36984db053e 0x27fc47e80290552))) (q (q (w 0x7a4002801913ae 0x45c44f44041801a 0x1c60f4800500d3 0x64420887bd1979) (w 0x260203cc12500f2 0x1fe405e408f92da 0x1040478a00813b 0x6400681e9000a)) (q (w 0x23e38089808083 0x340f480050082 0x644c0400d8032 0x1060068373000a) (w 0x113205ecb070019 0x1c6c3c288d915ea 0x266c04181c30d96 0xa43d686a9017a)))) (q (q (q (w 0x1c044eb839911fa 0xdcc00280190082 0xa7c0068d8d068a 0xdcc00c80dd09b6) (w 0x3443f7400d801a 0xa434f89e90196 0x231c5bb800d1406 0x280c16b9067072e)) (q (w 0x260404789d7001a 0xa7c034899b050a 0x316c0f4401989b6 0x1f7a020c9810032) (w 0x25d423e819303ce 0x316434f8c51154a 0x1f743eb822702ea 0x236c46c88e10fd2))) (q (q (w 0xe6447d8e37084a 0xa141748041068a 0x21c4ff82d71336 0x275c00c81e906e6) (w 0xa7c47e8a03011e 0xa4154800d09b6 0x18948a680d28033 0x7a404382a90ba2)) (q (w 0x27ba020c029000a 0x13fc1b9804122de 0xd1400c800503d2 0x141b989870083) (w 0x29c4bb40698032 0xc5403485d10c4a 0x21c01482a90a0e 0x10426d829f068a))))) (q (q (q (q (w 0x25f400c800503d2 0xd944cf40418082 0xa400680410f5e 0x6400281e906e6) (w 0x7a43d087048053 0x301c0148019000a 0x140f480290f42 0xa63e680198032)) (q (w 0x482a020c8370031 0x87c32286ab082a 0x17cc89f896b13b6 0x646c6800d0a32) (w 0x260c27d897c80d3 0xdcc0208029108e 0xd14006801905ae 0x1a603482a91b1a))) (q (q (w 0x1a2041c0190182 0x1a6041874f0ac2 0x149c041c02912fd 0x397a043c0190a2e) (w 0x1fcc4be876b00f2 0x25dc2d682851582 0x231c44387e910a6 0xd542ea850d119a)) (q (w 0x136c14f89871306 0x17402080290a56 0xb9c043806903d2 0xaa400c8083161a) (w 0x143434f8bbe80f3 0x16ec48f88db1342 0xd1412087830e72 0x136c15480790f52)))) (q (q (q (w 0x10400682d70052 0x21c03481e900ba 0x113c00c8083196e 0x1a9202ec0690106) (w 0x47d4152851b1772 0x1b34342844b00be 0xb9c55d81c323ee 0x6426d829f161a)) (q (w 0x3416b80410052 0x1a74165897f068a 0x14344bb82850fe6 0xa7c2e7843d1306) (w 0x236c15480410052 0x315c16b83450f06 0x1a4006805d000e 0x25f4053808709b6))) (q (q (w 0x11e44c189770a1a 0xa7c18a834518ae 0x104014801909b6 0x1c154808700d2) (w 0x238a020c00d00ba 0x32dc4bf4069850a 0x17402080798f42 0x481200cc0290032)) (q (w 0x454400680190052 0x660cf86c2801b 0xa646d86ff1769 0x3634006815512ed) (w 0x1062c4875d0612 0x10202ec7031d45 0x144c040418f9a 0x3a402083730107)))))))) (q (q (q (q (q (q (q (w 0x10400689fc8083 0x23e8858a90810f 0xb5205ec00d15c1 0x9f400340c18082) (w 0x110469f89e8818f 0x32e2a690590d16 0x1dc44f490ed116d 0x10ec05e85cf1142)) (q (w 0x18743aa829b0196 0x3b3c2a6917120b2 0x4842003c0070d52 0x140c27e85530882) (w 0x15348b89059000e 0x236c43c886f106e 0x344e280411232 0x3040718009068a))) (q (q (w 0x7a438185c2800f 0x246446c8af5000e 0x271402080c101c6 0x20dc0048345001a) (w 0x1402e89d6800f 0xd1400689c503d2 0x17426b80c680bb 0x38c0049171000e)) (q (w 0x2eb2003c8370182 0x108c4f0915d06f6 0x22fc05580a314d6 0x1d3c14a8309001a) (w 0x1104905405d9546 0x21e457f8c6b112a 0x379445688db016a 0x1d3c294805d05ae)))) (q (q (q (w 0x416400680070552 0x20dc020854d22e2 0x28a02ec7a1068a 0x3b940af80f111d6) (w 0x22541e9803d0882 0x2b4c63581d703b2 0x2d443c8ab315fe 0xb5c6f288ad11b6)) (q (w 0xc2400680070552 0x1042a6917120b2 0x1745448345106e 0x5ba01ec7a1052a) (w 0x17605580e7002a 0x2f633e85d113d1 0x79400a837d0591 0xbac02e80f102de))) (q (q (w 0x1a2c566843b0d9a 0x56184800d0536 0x16b461983dd01ad 0x32c4732816f01fa) (w 0x7c436481c30e5a 0x5c400689c50082 0xa6400a875480bb 0x1a741e7866300ba)) (q (w 0x1104068829f1936 0x210c46d883b03c6 0x2f40b888d910ce 0x271448c88df0fa2) (w 0x220c05a80c101c6 0x4164006803d0936 0xd1441b80410a9a 0x45c400382a90f42))))) (q (q (q (q (w 0x22ac0fd87ea802b 0x30cc18d819b0f8a 0x174c6ef405d851a 0x27541ee805d09de) (w 0x399400a920b098e 0x1f4405e86cd0386 0x2dc05c883b1086 0x1a742078441169e)) (q (w 0x220c46d88d911be 0x126c48c8c9b03c6 0x1e841a2803d053e 0x304071800d138a) (w 0x416400380d10552 0x20dc020854d22e2 0x27ac41b807116ca 0x7fc36b4007a2e2))) (q (q (w 0x2d2c00340158db2 0xf600482a8800f 0x114003c00722a1 0x17600689c50082) (w 0x7a2038c2fb0c25 0x27aa05ec0051766 0x3b947f282a903c6 0x139422d838b03d6)) (q (w 0x1c417184410d82 0x2cd416e806f01be 0x2f41a2805d03a2 0x4164003800d05fa) (w 0x1be66780411a76 0x333c0378d3b13d1 0x1be8a8827f22a2 0x1c4e2914d0089)))) (q (q (q (w 0x7a2038c00d0082 0x1c42c08083176e 0x145c2934071a2de 0x14948b780711312) (w 0x21c2dc868c80e3 0x1c020800d0f42 0x174004807100de 0x172041c08303d2)) (q (w 0x7a2041c08303be 0x20c4268c2700f2 0x99a03cc00d138a 0x199c4c585cf0d3e) (w 0x30144e287a10b72 0x1041fb8989001a 0x143403788ed000e 0x2415480711306))) (q (q (w 0x271c351847a8107 0xe842ea90551abe 0x9bc286808303d2 0x260c1fb88ed04e2) (w 0xd0c03c813307be 0x46dc1c682a9180a 0x10400480c1053e 0x1c400689c500de)) (q (w 0x25f40038977000e 0x1c2ac805d80ba 0x6b47f8805c80f3 0x1c6028d970386) (w 0x9b43f48bf11076 0x2d9c47087d707be 0x27141c680c10686 0xa7c03c82e9001a)))))) (q (q (q (q (q (w 0x1f5c087408380de 0x17448388e10622 0x1fa45f881ad071a 0x365c0e189c50686) (w 0x1c0068c051076 0x1bc14f807905d2 0x1ffc66d90c8810f 0x20f467789fb19aa)) (q (w 0xacc0298cc3046e 0x1c60283430fd2 0xe3441d807905d2 0x1bc14f800d138a) (w 0x18c431786250106 0x7a43bf8c570182 0x174020808701d6 0x10c37a408380e2))) (q (q (w 0x7bc18886a91892 0x19c43b3871b05ae 0x3eb443a8d3703f2 0x233446d831b1742) (w 0x1040418845109e 0x1c40038c050182 0x27141a1838d00ba 0x1bc14f8079001a)) (q (w 0x20e62d805c8087 0xaa44668ac703d2 0x1e44e283430012 0x10c5bb800d0182) (w 0xec3fd8552810f 0x6b436681f30882 0x1f343f98bf10d3a 0x1c60280410622)))) (q (q (q (w 0x21e43f4834300ba 0xaa428680c101c6 0x70c0218b770012 0xba4043883b185e) (w 0x1bc14f838d00f2 0x77a003c00d138a 0x10c5bb805d0f9a 0x1f344fd4007800e)) (q (w 0x1c04181e9000a 0x174038804316ee 0x1c059805c800f 0x1a020c479000f) (w 0x454c00340439d72 0x148a381e880bb 0x1c020804313d2 0x1c27f804480df))) (q (q (w 0x141b981e900ba 0x10c037804113d2 0x11aa002c00d138a 0xa346bc400788da) (w 0x1060028a3a801b 0x146ec83ad1f01 0x17615282128087 0xf9410d80471671)) (q (w 0x1c6002898c80df 0xb7a03cc4f908dd 0x1c414e83c305f2 0xf94037824c8107) (w 0xf0c17c8e4a80df 0xf0c041806f00e2 0x1c2037c29d0012 0x68c12f8e5905f2))))) (q (q (q (q (w 0x1bc00480630786 0x24c09b811e80c7 0x97c0ec8337067e 0x17c03182e5011a) (w 0xf0c14e800900de 0x28ec54785aa80bf 0xaa4509850d1276 0x25ea031c0050012)) (q (w 0x9847378073083a 0x2fac0b68407163e 0x19a004c0090d52 0x35aa033c6a10d46) (w 0x143474c406f8d6e 0x2d5c129853c80e7 0x2c2429985571a1a 0x5cc43788791596))) (q (q (w 0x1d9c5f288cd118e 0x269a041c5050bca 0x145024087800a 0x24e0028a40811b) (w 0x27d2059c0051425 0x143dd40bd800a 0x31e00289bc8183 0x1ee2065c0051469)) (q (w 0x144f140d1800a 0x35e0028a2881a7 0x244206ec0051715 0x1473440df800a) (w 0x38e0028c9c81c3 0x3ef2073c0051fa1 0x1484c40e9800a 0x3c6002907e81d7)))) (q (q (q (w 0xeea082c00519d9 0x142aa410f800a 0x45e00288fe822b 0x882091c005128d) (w 0x1449d4125800a 0x4e60029026826f 0x922079c00501e5 0x141124145800a)) (q (w 0x54e5298906800b 0x1f411181930295 0x39c18d817507be 0x236447088430fae) (w 0x24641a1825d17b2 0x35c04380d3018e 0x1f660281390956 0x32606482f905c1))) (q (q (w 0x2e4c11a8dc71869 0xaa20a5c1d10542 0xc0c06441558b92 0xec0a540c99dee) (w 0x56e3568a928297 0x8b20b2c7a310a1 0x161c38341678c1e 0x5ee35489a482df)) (q (w 0x1a220c4c5171711 0x163c0d04191853a 0x6761da81cc8337 0x24820cfc04b191d) (w 0x1d3c4f040218042 0x5b60b686988343 0x4c20d1c8ef18e9 0x1d3c5bc41318b2a))))))) (q (q (q (q (q (q (w 0x2a605489e6834b 0x2c6200ec01d08a5 0xee43ec41b78b0e 0x7262c781c8839b) (w 0x2fa0edc2f31995 0xfcc4f640bf8a0e 0x1ae2c7806a83bb 0xdc206ac0d51c4d)) (q (w 0x1d2403341df8a1a 0x79628c82a880cf 0xaa20f3c51f0551 0x123c15441e989fa) (w 0x7be24b82a883d7 0xaa20f8c4870551 0x17cc15441fb892a 0x81e2fa82a883ff))) (q (q (w 0xaa2104c5f70551 0x190c15442138bf2 0x87632282a88437 0xaa210fc6490551) (w 0x122c15442218c02 0x8962fe82a88447 0xaa208cc1190551 0x43415441138226)) (q (w 0x8b62de82a8821b 0xaa211bc6030551 0x17ec15442398bfe 0x46e08d82a88483) (w 0xaa2123c5c70551 0x172c15442498b8a 0x93e2cd8662849b 0x127212ac59b0931)))) (q (q (q (w 0x166c24f425b8b36 0x9862cd852884bf 0x4a08fc59b023d 0x166c30a40138b36) (w 0x9b62cd861a84d3 0xec2045c3c30115 0x4c40ae42738f4a 0x57635581a48263)) (q (w 0x3c6a0d2c04b2001 0x18d40ef40d581aa 0x19e3a3806683bf 0x9de35681d7166d) (w 0x26c213fc28722cd 0x31c25581050a1a 0xbc03842818166 0x16ac430840a8533))) (q (q (w 0x5cc33b86731042 0x246ec41738952 0x2639587a31ece 0x8a021c43b0085) (w 0x358c3cf8ec90d72 0x1e8c5de429f81b6 0xaa637c80ca8547 0xf0439a80db01b1)) (q (w 0x325407f8ebc81b3 0x38ca06dc8671086 0xaee04380c70272 0xafe35686ab0149) (w 0x2fe45fb8fc7048d 0x92480c824c858f 0xb3e01780bc8597 0x62169cb5500e1))))) (q (q (q (q (w 0x28a16ac9b521e2 0x31a16bc11f0026 0xb6614284ab00be 0x92216ec11b0499) (w 0x10645fe42df83d2 0x36606c829e85c3 0x91a14fc41d1a65 0x46410f83390ea6)) (q (w 0x47e08f808485c7 0x84e10382130099 0xb7a174c11b048d 0x4dc63142df8412) (w 0x932175c0cb0082 0x306c34d42f38226 0x163c49c42f58f62 0x3e447b869485f7))) (q (q (w 0xbf638d8ee681f3 0x318a181c1fb0dd9 0x4372183c6350bb6 0x290a11fc27b047e) (w 0x3b1404643098b06 0x173c08582e30626 0x2bd461387630956 0x42e0438139030e)) (q (w 0x7a405081ef0499 0x2860898931028e 0x8fc38b84bd05e9 0x447438c430f8f62) (w 0x1a5434981dd09f2 0x32ac88e91408623 0x383c891816b0622 0xec0c38595063e)))) (q (q (q (w 0x130423a4311805e 0x216c69e855c8627 0x2c9c70987eb059a 0x21dc46c866518de) (w 0x3f404043238e8e 0x1f144a88247016e 0x173c157858f03ca 0x1c2c639808d0fbe)) (q (w 0x39841ad87630eca 0xc8c5678af51e7e 0x1d1c35086a30d6a 0x35c1428b4f05ce) (w 0x1afa040c1370166 0xab442b8323885e 0x1c2c639850f007e 0x2bd443d835b0eca))) (q (q (w 0xc4a156ce9b1136 0x7dc13d8719097a 0x12ac1c58949004e 0x1e0c5b38b270e36) (w 0x2342c782ad11b2 0x2cc09b80811d36 0x1c4c8ba802f0d52 0x2d3c37b82e70082)) (q (w 0x35c01d8087050a 0x33fc0cd808c804f 0x2c9c06582cd14d6 0x20643b88d9178e) (w 0x29ac4a882290491 0x8940cd858f0a82 0x140c282850d011a 0x51a114c0b30076)))))) (q (q (q (q (q (w 0x173c04b8c531f0e 0x2340498bcb0a6a 0x29ac1bc81830336 0x2b3c43d81050d6a) (w 0xa1409c82e70102 0x35c5bb80c7010e 0x45d401781370166 0x8dc050408180e2)) (q (w 0xbc1148080828f 0x2ddc01382e722ea 0x9e09c8071018e 0x2060c3830f0e25) (w 0x204650831122e9 0x4e417380270b2a 0x450407c402780e2 0x8fc040879d1942))) (q (q (w 0xec0c387ab0b2a 0x8fe08b91748453 0x45d2166c02f22e9 0x383c1de816b1f02) (w 0xc3e01d8a43059a 0x1fbc34e88bb1c71 0x2cc031850d08ee 0x2a841668853007a)) (q (w 0x231c01d83fb02fe 0xf406b823f03c2 0xc4604382850082 0x18c09b81351d35) (w 0x160c04681358166 0x214c188830f0b1e 0x2334463886f10f2 0x1bdc02081e10baa)))) (q (q (q (w 0x31c0438285169e 0x9c11480d7007a 0xc3e173813900e2 0x9c18787a5047d) (w 0x2d445a423f8272 0x17442b78cdf0a66 0x3054478430f8a1a 0x290c56a80b5097a)) (q (w 0xc3c046858f024a 0xc4601e850d0076 0x4941bb83f51c71 0x21ac43b83110076) (w 0x4dc28687ef10f6 0x31c04382850166 0x4e4038822901ae 0x8fc082871305ce))) (q (q (w 0x45d2114c027007a 0x8fc3898229000e 0x133a003c139004e 0x2b2c4618c230942) (w 0x1c9439186a108ee 0x3a644e388c70e36 0x1b4c0208763070e 0x43a013c6350a1a)) (q (w 0x256a05cc0b9016e 0x11640bd85630396 0x1c05e42298c96 0x1ce03980b2800f) (w 0x40c2d387c30fe5 0x8fe0ab88210c82 0x13403581dd2239 0x383c0b5816902de))))) (q (q (q (q (w 0xc460f5804c82df 0x43743bd827b1835 0x448c70743138f62 0xc9601d802f0b2a) (w 0xc0a188c3110dd9 0x20fa181c6a90e5a 0x225c63787830e46 0x31bc4998782864f)) (q (w 0x1c944994329912e 0x8c78a805c8657 0x7ec0f781eb0796 0x366435480ed0dda) (w 0xf2c116908e81db 0x2b52116c20f2012 0xc4c3058a2309f2 0x1c3ba43138f62))) (q (q (w 0x12ac1d1850a865b 0x1004235836516ee 0x25c6298169006e 0x11040118a8502fe) (w 0xe1405981370126 0x45d4017841308de 0x183c25d84bf011a 0x31c173832d0b9e)) (q (w 0x2f418980d70076 0xcb609c8071000e 0x24c22081df1a7d 0xec017846f0166) (w 0x35c312808d00e2 0x88425d84bf22ea 0x2f418985cf0c1e 0x1e945bb8071000e)))) (q (q (q (w 0xc22197c139065a 0xc262c1803b1d1a 0x140c2828de30119 0x41464c8bc68663) (w 0x31c04382850196 0xec0ee801b0667 0xcb43d28b770092 0x4e40038313026e)) (q (w 0x45d401780b30662 0xcb605e832f00e2 0x2d405981df1b99 0x228c629802f0ada) (w 0x9a40c1814322ea 0x25a20c1c5cf01ae 0xc0c87f8023004a 0x9601d84130d52))) (q (q (w 0x1d44357811b0679 0x9a44d5822c84d3 0x437c0129174845b 0x2cc09b85050666) (w 0x1c05e831305ce 0x8dc026827b15aa 0xb3409c8071065a 0xb9c0c18071017a)) (q (w 0x1c400380bd0626 0x960468139065a 0x2dda0c1cad50249 0xcb409c8183004a) (w 0x3ec29f8d34804b 0x8aa07dc58f0076 0xe2c44284ab17be 0x385c3f983331936))))))))) (q (q (q (q (q (q (q (q (w 0xa1416680b30a1a 0x18942e780c7010e 0x941398b77044a 0x1c05e831301ae) (w 0x45d20c1c13900e2 0x1a740828ee7118a 0xb9c07d817f0306 0xc4c012819b065a)) (q (w 0x4e40388007017a 0x9460e827b14de 0x1df403880bd0272 0x4e4003832d15aa) (w 0x141416680b2804b 0x1d9c5af832681f7 0x14cc2f382af17ca 0x24c28285e50022))) (q (q (w 0x31c09c83d9011a 0x2cc0128041010e 0x58c011401181ae 0x17540f28303048e) (w 0x241c25541638b9e 0x231c38d8acb01da 0x58c3b18027070e 0x1c0c20986a912a2)) (q (w 0x35c008858f22ea 0xa14003813905ce 0x2f401d80c7010e 0x2cc012804100e2) (w 0x12ac01380ec8023 0x2b2c8ba89070d52 0x1d8c1c388c70e36 0x21c14280070272)))) (q (q (q (w 0x2cc0128041018e 0x58e01280410e06 0x176c48380a10955 0x66c085808d11b2) (w 0x1c0c0ee911d009a 0x45f434984f922ea 0x5a40b581630b9e 0x61c2ca831f1c1e)) (q (w 0x31c09c82e70022 0x10403880bd0076 0x2f403882cd004a 0xadc09381088023) (w 0x26fc35e87e51d6e 0x141474c85370f86 0x1fa443788c7050a 0x201c3b188cd1076))) (q (q (w 0x7fc0f282468143 0x1fac40a80a1011a 0x3e1c44b80971042 0xc7c56588a3016a) (w 0x18f431f81870b2a 0x2cc09b88c70c6a 0x45d4381802f0ec6 0x31c038813905ce)) (q (w 0x10405e8087169e 0x286008861f004a 0xe8c36588d912bd 0x13425581cb0216) (w 0x447417181a10112 0x3e1c0ee84f9048e 0x1a5434988a31c1e 0x61c2ca831f064a))))) (q (q (q (q (w 0x1aa405981370c6a 0xb9c8ba8703005e 0xec00380c70272 0x940208071017a) (w 0x2842e780110c3e 0x2260a183088023 0x38c70781dd05c5 0x61c2ca83250d2a)) (q (w 0x35c30f88cd0b9e 0x3a6c19987f31d32 0x4e417380fb060e 0xec0638087050a) (w 0x41415480cb0082 0x45d401780b30022 0x28603880bd004a 0xec0c3816f063d))) (q (q (w 0x3ee2c7819b005e 0x35c5da82ad11b1 0x2cc050808d01f6 0x6a48ba8105005e) (w 0x4e417380110552 0x21c1428b4f00e2 0x9402080bd018e 0x11dc28e91748023)) (q (w 0x17540398063020a 0xb3401e804101ae 0x1c0c0f088c710a6 0x31c0438285000e) (w 0x10406b8071017a 0x445bb803d004a 0x62413c8404800f 0x1c0c387ab00d6)))) (q (q (q (w 0x2f4038813905ce 0x30a003c01116ee 0x16540c388a30112 0x194c27c8eba80d7) (w 0x3e4707814304da 0x16543d588a300d6 0x1ae01e803b030e 0x21bc5a8889301e9)) (q (w 0xc3a044c86b159e 0x2f9457a817110ee 0x2246df82af0ece 0xf6405981370126) (w 0x2342ed8087169e 0x1ac06b803d0082 0x2f40088b77000e 0x94173813900e2))) (q (q (w 0x1e03880bd059a 0x45d2008c6ad12c5 0x1ae38d81a901da 0x97a044c5db1119) (w 0x7ec12440a1896a 0x3b621986548187 0x61c17a84bd0ee9 0x3d6307858b0f62)) (q (w 0xa140388ddd018d 0x330446d84ab0fe6 0x1b4c5bb81a91cb6 0x9413f84aa81f3) (w 0x4940e6834106ca 0x152c082809701f2 0x140c3a980b3026e 0x378c21b81670b1e)))))) (q (q (q (q (q (w 0x3d43078087017a 0x1b207ac6d30096 0xdd418080af1102 0x2bf4054406d8096) (w 0x1aa402580e11c96 0xc7417d80bc8213 0x12ac0848025018e 0xd945bb80b300e2)) (q (w 0x7c1f483f307f2 0x37c00d8a6b1e92 0x183c02480f50196 0x7f436c401f80da) (w 0x1b4c1548b4f0dae 0x15140a0877c804b 0x22c2036c04d183a 0x37e3368f790e6e))) (q (q (w 0x27a036c71700d9 0x3443bc409f80a6 0x4261bd88b681eb 0xbfa085cbc322e9) (w 0x6940264127886e 0x2bc05e812f024e 0x3de488f41278a86 0x197c13a895d0cc2)) (q (w 0x2bc08480708273 0x1c2084c127183a 0x1c207bc0bd01ee 0x42408880f7129e) (w 0x18843128a1681ef 0xb2c16385408213 0x42433c411183ca 0x106c0d180128213)))) (q (q (q (w 0x2a8441441278416 0x15120a0c297023a 0x1c2088c1e50222 0x35bc3be410b8216) (w 0x58e78982a500da 0x25020b5cacb0971 0x5be3088de30e3a 0x2a941258193076d)) (q (w 0x236441387dd169e 0x2e8c05b80cb1b5a 0x36b455d88db1076 0x34c00380cb0352) (w 0xa140598b7701e2 0x60e07b8087018e 0xaec773816b1055 0x2941a182310d62))) (q (q (w 0x10cc255801b036e 0x15040b78097015a 0x2f42c586071132 0x3dc0438b7701a6) (w 0x15c441781e282d7 0x2dc8ba87c110fe 0x62c12e81c30d42 0x48431a8db11c2e)) (q (w 0x14ac0b5874f03ca 0x34c5a780070cde 0xa140598b7701e2 0x60c07b8087018e) (w 0x60e166807082d7 0x45d20b5c0bd02d6 0x2a841ff40098012 0x95409e86950ca6))))) (q (q (q (q (w 0x35d420f804d0e2e 0x152c5038017086e 0x2f42c382f101aa 0x29d44318e27007a) (w 0x5e0b587a30c0e 0x1e8c00b85170ae5 0x31540c8401782d6 0xafc5f440d58efa)) (q (w 0x1a4c14f8a14827b 0x49c27b821d0492 0x2940b1806d01aa 0x311c789816f015a) (w 0x150421984371066 0x1b2a06ac6070b0e 0x75c82988951dca 0x3540529175057e))) (q (q (w 0x10cc4198017188e 0x2f430385870a82 0x8ec17b81aa824f 0x6c53586b1041a) (w 0x2940db81271512 0x10cc4198c47015a 0x35430385870a82 0x9da056c017017a)) (q (w 0x311c06ac07105f2 0x52a093c58722ea 0x181c093414b85f2 0x2b409080bd002e) (w 0x49e0a59174815b 0xa1c4e4416380e2 0x21c05984ab020a 0xdfa0b5c0d316ee)))) (q (q (q (w 0x22c4318a750a22 0x181c00b80ad1c4e 0x1b14274401781ee 0x6f480e82e503b2) (w 0x22e14e8be90d5a 0xaec063855f1055 0x34430840ad81a6 0x61e24087c082df)) (q (w 0x1dc04f81330139 0x97441d80db0fae 0x2b446d88d911c2 0x21c1a1890b018e) (w 0x189406984ab0726 0x276089833880ef 0x3c4a056c22501e9 0x2b611280ad1bc6))) (q (q (w 0x3d66f18f1301e9 0x4a20c4c0170159 0x4a64338d67030e 0x22a05dc0bb1ba1) (w 0x5740508de108d2 0x4ec07a813d203a 0x4a443b80bb0ada 0x1d40de824f0a1a)) (q (w 0x1aac3568801015a 0x1c9c41087eb17d2 0xe2c078871b22ea 0x1e1c3c18b8516ae) (w 0x34c5a7831504a6 0x2cc06b80f7010e 0x22e0658017026e 0x40742e78bdf0129))))))) (q (q (q (q (q (q (w 0x1aac35680f5027a 0x219c00b813717d2 0x2cc0c4850d11b2 0x25d406391750116) (w 0xa0c00b813701a6 0x2cc0c4850d0fe6 0x3dc043808b11b6 0x5c0b780bd020a)) (q (w 0x45d47ab8be88117 0x2d455b9174812b 0x21c06980c704ba 0x3dc05680950c4a) (w 0x2f4045801701ae 0x58c063408b96ee 0x34c043810512ea 0x2f404584c90a06))) (q (q (w 0x5c0b780f7002e 0x7bc076408b96ee 0x58452782ba812b 0x7ec0728037012e) (w 0x44412682470a8a 0x34c2558343044a 0xde2c780f7010e 0x1a406382a11511)) (q (w 0x36c08186a122ea 0x3f401b816b1c2e 0x23643f4884301ce 0x2cc0228d3711b6) (w 0x2d3c05e852b026e 0xe4c143801701ae 0x34c04584ab0686 0xbf201bc0f7010e)))) (q (q (q (w 0x43466a86b1041a 0x3f47d280850c2e 0x15140888167048e 0x89468184330aea) (w 0x1c462380c8810b 0x1e1c46d87e90576 0xb2c0fd80850c3e 0x8940888545012e)) (q (w 0x22c25583430726 0x15d407b808701a6 0x1da042c0bd006e 0x21403881d5000e) (w 0x14ac06b80370a9a 0x22c05e801701ee 0x1de0a580c6806f 0x3f348ba810300d2))) (q (q (w 0x1fa442180db0d42 0x11446d88d91c2e 0x34dc1c98343050e 0x21c25580d70166) (w 0x145c2648b4f01a6 0x5c295803703ca 0x2ddc04580bd01ee 0x1c0708e58806f)) (q (w 0x26a4544404585ce 0x2c14038408585b6 0x1aac1e183e519ee 0x1d54063808b8d5a) (w 0x3ca050c283050a 0x91478280a50276 0x74c8e0843300c2 0x1104038803b0b1e))))) (q (q (q (q (w 0x4dc0df8bb1016a 0x2b601e80b30a1a 0x2b414e808b17d1 0xc3404281050142) (w 0x2f48ba80f7010e 0x34d2045c017006e 0x5d2056c5410c1e 0x3f42518d6d0716)) (q (w 0x281c2e78b410b56 0x1d5435682bf00ea 0x1b415281b1035e 0x10a421b84330d7e) (w 0x2214038803b015a 0x1d343f987d30fae 0x143406b8b4f0fda 0xf406581050552))) (q (q (w 0x21c18680850142 0x114045856d026e 0xdc05e80d30166 0x2168ba801701ee) (w 0xa9421984490c59 0xf4036825b0272 0x59c789865f0aea 0x11c388822e80db)) (q (w 0x3c4c4ae8d2f05e2 0x59c2ba865f00da 0x11e01b8085017a 0x2cc06382851761) (w 0x4843a980d480db 0x2446208336810b 0xac36c81c103f2 0x1d3401d88a7106a)))) (q (q (q (w 0x21406382850fda 0x9140e5871b12ba 0xc3402280710022 0x140c3a780f7010e) (w 0x5c05e81210ea6 0x41415480470a2e 0xae8ba80370196 0x25245538ec712b9)) (q (w 0x48401591750e56 0xae01b80470e9e 0x1bd402484dd04a9 0xf40d38f751dce) (w 0x11654486a90e56 0x252a023c6a1076d 0x2f2024cefd073e 0x144c0344085956e))) (q (q (w 0x21ec07f81030686 0x39c4168b4f0a56 0xf414380c7071a 0x34c01584ab0686) (w 0x210c07b8037010e 0x13bc23b84ae80d3 0x1cac45586f50ba6 0x41435086bb0d7a)) (q (w 0xc6c0fc80690d3a 0x2d3c063838d01ce 0x210c01e801701ae 0x20b415881af0362) (w 0x12ac14380d30686 0x3dc01b80870056 0x22e0a580bc80d3 0x142034c07100d2)))))) (q (q (q (q (q (w 0x14340a280530cea 0x2d3c05981370502 0x12ac063838d01ae 0x387417040518196) (w 0x252c77e80490c1e 0x25c0d78051005e 0xd0c14382b30562 0x52028c0710956)) (q (w 0x14441888a70e86 0x12ac5a782a90196 0x1ff200ac26f04e2 0x26c404f81c5102e) (w 0x14606380b30a1a 0x6bc028802f0091 0x14ac15982b1012e 0x3dda024c071050e))) (q (q (w 0x7e43778ee70eda 0x2104073831b01fa 0x1aa415380491056 0x9bc00a808f0e56) (w 0x2e841ef817502e2 0xa1c01e80c7071a 0x4cc43b88390686 0xac2558069109a)) (q (w 0x3dc01b808701a6 0x1c200ac01701ae 0xe3c6ac40178116 0x5600b80148093) (w 0x1d405985170089 0x2ebc60683b7016e 0x1245a780c7054e 0x11625580870686)))) (q (q (q (w 0x1cac024cb2b00e1 0x41435186a1008a 0x20e442680150d3a 0xac06980f700d2) (w 0x5c0034015806e 0x45d407b80150057 0x257439a8970802b 0x1160f482e8806f)) (q (w 0x24c2028caa705bd 0x13402280538226 0x1440f581ef1e26 0x29ac18840518412) (w 0x141c21685d880d3 0x96410b899480eb 0x23e84284d912b6 0x5540f586df1281))) (q (q (w 0x1cbc39680230232 0x24441480508123 0x8a028c2090d52 0x1cbc3968091043e) (w 0x27e1b5845e8123 0x43c437a81ef0549 0x8c1b78113042a 0x87c10e882900d2)) (q (w 0x1aa410480510122 0x256c10b846080a3 0xdac04f9085011e 0x295a047c6a9052e) (w 0x2c4c5798b330702 0x72048cacb14e6 0x20ac29a8075044e 0x1a8c283886b1096))))) (q (q (q (q (w 0x1034248401d8d42 0x27e14b836b1ca2 0x185c225843100f1 0x3aa416a823d0146) (w 0xc147e0803b0582 0x2f4038836b052e 0xa5c0dc8f9080f3 0x394460d807106d6)) (q (w 0x3c203cd17500f2 0x1c45bb8dad0296 0x1fcc14280768143 0x236c05040778a0a) (w 0x2cc043807100ee 0x45d4065808d020a 0x1e603c8015017a 0x3341318db7067d))) (q (q (w 0x2da46de82a519ee 0x56c3278b6f1236 0x286228857b0062 0x2f403c917500e2) (w 0x1fcc0a5811480f3 0x141443a88db00e2 0x6a408280b30956 0x2f400a80d3011a)) (q (w 0x1e65bb917500f2 0x11446de8b6f0061 0x2b60f38a5e8063 0x1e605e818300f1) (w 0x2ee6f2805122e9 0x1aa46e7804901e1 0x43e403840c9a2ea 0x306c1b5829701ab)))) (q (q (q (w 0x1c6c8ba86a91052 0x52c03840db80f2 0x3b602480e881cf 0x31c5ec828b076d) (w 0x2cac3a486a10d6e 0xa24076807100ee 0x236c3f480db010e 0x1aa402886350192)) (q (w 0x2f438d872522ea 0x14140698b4f00f2 0x32600a808d0166 0x1aa404f876d01a9) (w 0x45d4007836b052e 0x2ec03c400f80f2 0x2ee07380e8813f 0x37b44ba80b7008d))) (q (q (w 0x2d3c07880c71746 0x29a023c50501a6 0x31c15a801d0a5e 0x1d2435b86b501e2) (w 0x2ec03880770296 0x1e405e80510c6a 0x23428280d3062a 0x1fa45658087002a)) (q (w 0x324007809f11b6 0x4362007d1750166 0x7653580690096 0x4134025c6a10171) (w 0x12ac53982930fde 0x122028c0c7022a 0x1e48ba809f8d52 0xf8c0968178814f)))))))) (q (q (q (q (w 0x29c028884b0e86 0x5404685050cde 0x203425583930e36 0x1c8c0698af70fce) (w 0x61403840518e4a 0x3b4043801d014f 0x2f46e7820900a2 0x1c6c06984ab0726)) (q (w 0x7603c91750d52 0x1fcc82686a30095 0x12441d8115018e 0x2cc00a808d0a0a) (w 0x70c75b404b8d52 0x1a8403280b903ea 0x1fcc01d8ee70d46 0x4540638071014e))) (q (q (w 0x5404685050956 0x3b404382e71076 0x236c02580490d52 0x1c948ba86a9003a) (w 0x1e405e871b0e46 0x53200ec0b3001e 0xedc1378395025a 0x1a8405b87c3101e)) (q (w 0x2aec3f9904d032e 0xe4c5a78115018e 0x23843eb88db1076 0x58c06984ab10ea) (w 0x23428280bd0cde 0x3c00e80b3002a 0x7dc0dc8cfa8097 0x6ca028c06503ea)))) (q (q (q (w 0x1bcc1c184711356 0x29ac8ba80510dde 0x29c2ca803b0d3a 0x45400380710fe6) (w 0xfaa028c2e7002a 0x45d4032c6a903a2 0x12c173805100e2 0x141400e887511b6)) (q (w 0x34c04680b30956 0x1e405e8015001e 0x2934359400f96ee 0x1c422886a90452) (w 0x1f0a00ec57b22ea 0x74007404b8516 0x91a007c0bd00f2 0x1ca2028c119043e))) (q (w 0x1dda03cc5070bba 0x3c43c240a786d6 0x42241df8b048193 0x1aac367807b019a) (w 0x56c5268a4903a2 0x32405e807108a2 0x32c72d80b30352 0x33600780d716ee))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6936816843775835084321161184919582),(2,846811742072118294137776382043),(3,12215287865),(4,140204713009377),(5,71938207566063035659657382),(6,29621708139352918277414934),(7,139654957113536),(8,130857387237539),(9,734173611150237787),(10,16980287680),(11,15503720631),(12,128654538793125),(13,1139539913106489500),(14,129207717519561),(15,9335092949922702958689),(16,3136257265096450080786),(17,13825851550),(18,7342504655672929123519164234039314),(19,41875448793068993275695299854183358514),(20,8518926508086559967733601773461508),(21,127006479384633),(22,1787965339641208836),(23,127008023060649),(24,8781690634309157331113),(25,1148557009039925429),(26,110513872085161),(27,9445881510652963971259),(28,1153061707440644271),(30,2089050),(31,1842014031989407748),(32,2064508),(33,77078319217918678413066409),(34,8191345267310241005658),(35,421992341865503158235832961417726086463522),(36,130857387704503),(37,973113961819257385869864370180),(38,13691617436),(39,8523364146487569604777),(40,8302025740548591312986),(41,8670816494188712140890),(42,38388006945221697059070014),(43,869297544567791779),(44,8117540287063461896354),(45,8744797139563191902377),(46,7158192487895150117023),(47,140203437547703),(49,12766295455465488433226),(50,8671010156670679965865),(51,3813849395534700036205296175829909152198787076),(52,76473339799274549836742746),(53,8707732500331851800666),(54,529893346554920448480334364725),(55,1387163115082678325),(56,168),(57,64682143521843730235220018),(58,1531273906991308877),(59,8539466432191109840690435618152501),(60,12544195846072802123805),(61,8523395679382683476151),(62,37222278565190252942381805418559782974),(64,8744810656960687382697),(65,2576175533993502998815242245906492),(66,127008023158934),(67,1474612),(68,4612172461069321281586),(69,127006479409321),(70,1736788),(71,628950013186073969311853535413),(72,1022576859202097061022442889250),(73,123159665344601),(74,71032915257503700668145754),(78,7010609527555859128410),(79,130857656180919),(80,628943363725059142086582296745),(81,106664775925909),(82,117111008805013),(83,1153060608666984629),(84,873798944366575778),(86,8523409194030191943770),(88,7859231815839272812713),(89,1753174),(92,26297014565961498303414295),(93,1040442027726544949),(94,200),(95,14130629348860174704669),(96,141304157438144),(97,8670969634721139122266),(99,1490998),(100,14094456492184780660846),(101,1917034),(102,115461787858725894725566651),(103,9445872505652732403868),(104,141304291655872),(105,1572928),(107,1835104),(108,1148544913002389682),(110,1761479),(111,9408879927317589729449),(112,1499303),(113,1711506412570886324),(114,1008928926440472734),(115,127007083462839),(117,105565196886077),(119,140203236384963),(120,139650863120447),(124,42207674580666720046394022714246053941),(125,4685793755843930643948049813373097),(128,242663753787876050948525039647),(130,1917027),(131,53337524913571565908830741389195542581),(132,871586562342096605776762830928),(133,140201222922421),(135,2877989338365145890834),(137,102814874558554),(138,12483739699),(139,1153061708111864001),(140,102815008776282),(141,873801142919979098),(142,77078356111383185996529823),(143,5977456734395329323099),(144,14295916706),(145,208924121587772),(146,140204712665276),(147,110513804992681),(149,8265096219756802392200),(151,117111478722739),(152,963887431736008873),(154,2121229774400846851728889670816946012828924616827342307332),(155,15034138719),(160,631425893264622197019772362925),(163,76473228907119483810979930),(165,1040442027727577257),(167,1039908021006470981883347247108),(168,8523323609692205654185),(169,4686035996356653801525),(172,115463853326510728799469599),(178,1148557009174143159),(182,9445746394416127926431),(185,470968410057142044995956428420578411921441),(186,96717644530288698027581469),(187,38388006751547119590752260),(189,1058472920455176358),(190,314474552895260648106686373943),(192,777511577262194832877031866391),(193,1761481),(194,1013420429225042077),(202,128452426897001783578976291),(205,959377234501902493),(206,869295345343258793),(207,842272647731691668),(212,15704514671),(221,94569275629730),(224,105564995961004),(226,161631296610338),(227,1878059873988960291),(228,7859245331036335579292),(237,76775312959227681924882633),(238,77682007175300622300029064),(239,103670074919330373360607317),(240,208915598680155),(242,14295916634),(243,14430134362),(244,14161297498),(245,129206375243866),(246,8523413686083470680233),(247,129206240960602),(248,113813212455002),(253,129206509461594),(259,123709890863194),(264,8744752085973725454484),(265,123709890592858),(269,123710025162842),(272,139103053652058),(273,112713566543962),(275,792374714829109685930913316909),(278,321265604928659751693847392038308258529370),(282,828757450534731912),(283,139103053258842),(284,121510330343514),(287,38460021447481697443082510522913339224355288342532),(288,121510330736730),(291,999920077649428570),(292,999920077649821786),(294,990907380299677786),(296,11437481256048577101871),(298,927853687049044059),(299,11879669928),(304,963886882651136091),(306,140203236532417),(307,145657137991884338798340874955976585134084),(309,999917328870744223),(318,1058472920119435445),(319,29621708116834920140546068),(320,579420622779915851897711820838),(324,231452701007907),(325,11363577186163292930067),(329,227054654545955),(332,15503909065),(333,13020602547),(336,1040442027123564713),(337,1148557008704381118),(338,13020651699),(340,1917037),(348,102266259726501),(349,11364059140601177145364),(350,140754603040999),(359,15503909033),(360,8670987645270283952290),(361,15503909047),(363,6678433009196292284507),(364,1148546551732674611),(366,66498668621149352527937626),(373,9298212978622083358812),(377,8117513259417175564378),(390,9408879932265459048623),(391,465562774214884620293956923643797911035989),(393,9335115474517641142441),(395,115759259409573960326201403),(399,1013420430030348438),(401,881511234947517659560662286372),(403,945824576987895018351917015068),(404,14463967798671442690103),(405,215512802779166),(420,12765570287955625025562),(429,208915598319661),(456,869299194237984938),(466,7748821341412801832588530250137604),(480,140201558532279),(485,113262651236539),(493,63477776521376308217160526550167724093),(521,8523265057948710543496),(527,9445881497456609804470),(528,208915598581837),(535,1459212463857246274),(541,129208119845033),(546,1270046982769172501),(561,119989835609852520901795844),(593,264946674236677399775751061508),(597,1523770),(598,1058472919515340958),(616,12618072894360322195535),(617,8523265061247782371497),(630,12986944727639021781071),(632,1513262256791076940),(644,1058472920119468215),(645,4685909891720541683774),(657,1153061708313141463),(728,12765709898993914953754),(751,113262516986039),(753,12987079838376353505357),(782,127007687352483),(785,117112149811369),(787,106389051204313617334280223),(788,1071983720075288739),(790,909835989534859443),(793,1783477685348655150),(818,210015244443727),(821,1058467421688979645),(822,1040453574143418569),(829,58490109069150131256158564355878387800),(832,76171108344370895294890181),(902,208915598417965),(905,16913375466),(906,71939757254703061325463722),(924,4686036005156035502171),(925,117110270763172),(943,8523409194030191943830),(964,14093884489946221781051),(979,215427258796989490610053750803),(991,9335110951675620638893),(993,216060678782980),(994,1787965338231652356),(995,1274554980711415812),(999,1747438439814627332),(1000,3514721),(1002,3514709),(1003,3547457),(1005,1769956437951479812),(1006,3416427),(1009,1823999633479925764),(1012,3449141),(1013,217708537167902),(1014,233103042428978),(1015,227055728476210),(1017,231453774987314),(1018,235302065684530),(1027,3219739),(1034,3252519),(1038,3219755),(1040,215509513912350),(1044,9335124487216131694765),(1046,3416373),(1050,3547445),(1053,3449143),(1056,3383611),(1057,3416379),(1065,3383643),(1074,475426708156490181922646114440),(1075,3416411),(1079,3449173),(1084,3449175),(1085,229254751731762),(1086,1751946989861617668),(1088,139101174407337),(1096,213861655527428),(1098,1144028117692047546),(1099,210015244181551),(1102,3449189),(1106,628931575333132726761755623594),(1107,3481963),(1111,3481969),(1112,77077802691065819533222057),(1115,846776247359185044),(1116,117110606323893),(1117,1071985919098699949),(1120,8670987645269411512482),(1122,131407411994782),(1131,23576857680345388586074116),(1153,14056990994651775721527),(1155,1720444882952609847),(1166,1751948089373245444),(1172,23576857594774246886965252),(1186,9334921800491271078058),(1188,1071985916682657955),(1190,8744752092571600642226),(1197,14430134434),(1198,140201558532283),(1203,1153060608532717725),(1208,1153061708313141435),(1210,38387010757986372681130037),(1241,1724947384008138837),(1242,846779546430947482),(1245,14094366420192233250910),(1247,161634853437479),(1292,4685954933214507868182),(1316,8523413693780588945577),(1318,1040449725584162985),(1326,131405465510039),(1329,208915598417973),(1330,1720444884026351671),(1333,139104127639708),(1343,8781708649255677542556),(1348,129208120131762),(1358,1342104578082299938),(1362,199018987479082),(1363,1071985917487964323),(1381,3383679),(1383,3416405),(1384,1866199586675567109017255218135060),(1385,1040432131384615062),(1386,139101912703165),(1394,14093884482799194873915),(1395,1148524020402397338),(1401,210015244263471),(1402,3416445),(1403,1720444882482896927),(1416,855787295844245658),(1417,210015244378174),(1418,9371950397727291392174),(1424,1071983720075550921),(1429,1071983720075288745),(1430,1071985919434088617),(1431,37782326334113491792052244),(1437,25502392412),(1442,25502392380),(1444,1153060608600146107),(1447,5),(1449,7969952822025636094100),(1450,127008022913193),(1451,1720444882952658999),(1456,4686036005156035461182),(1459,14093884482798926389303),(1467,2080894),(1489,11437274093764252966934),(1490,6936816843473419116916579118497796),(1505,9408879919618994905257),(1508,12986944727088997507152),(1520,11363487116369903132708),(1523,1040456322788008085),(1528,11363464597822077575204),(1529,77077802691061421352493225),(1542,11437274092115052650534),(1545,12544222869869724082244),(1549,139103322218668),(1553,1720444882482815007),(1555,229256563482677),(1556,1153060608599883932),(1558,1040435979809480854),(1560,581901641235950890175106957470),(1561,11585127268431583174682),(1567,869297544769233062),(1570,828759099801927717),(1573,1013427026294882473),(1583,1071985919434350793),(1584,65289410724112048598565023),(1586,69826169618494),(1588,12617996334815991488582),(1589,12618144953603694714950),(1591,1720444883153903647),(1592,1071985919434211494),(1596,1004406083547447455),(1609,337809006997422084),(1613,4685914399168258334775),(1616,139103993340097),(1617,445897599560597508),(1622,1878054926186668085),(1626,1153060608600088769),(1643,1720444883825025079),(1658,1040449725517078711),(1663,12618144956902162472982),(1664,12544200349672429494291),(1668,12617996333166656446483),(1669,208915598368821),(1674,1270064574820999191),(1684,130857387614403),(1690,8265114234705067671688),(1696,208915598368813),(1709,29622077177831479294066738),(1711,4612172442925231693850),(1715,229253677752355),(1725,139101912670389),(1735,14093884479500391555127),(1744,63477654977974575030106340879084773458),(1747,37782916629923850497703956),(1750,210015244607550),(1761,11363464596172608692259),(1769,905332389907071057),(1771,1720444883825287255),(1773,1148544911525994665),(1774,1040437629345521833),(1778,1720444884026613847),(1781,106389051217824416216391709),(1788,1153060608600146101),(1790,3137883),(1792,8744675526429528965284),(1793,112162871140533),(1796,199018987479114),(1797,1139515171880214698),(1816,1711436583582212125),(1819,14093884482799194873911),(1821,38388006945224995862224951),(1823,1711436585126076501),(1833,11476992165),(1837,1720444883825336407),(1839,11363757335096324431908),(1842,11437553315291949621286),(1873,4686036004055584088123),(1876,8523224523902394065032),(1878,4686036005156035239995),(1887,208915598417979),(1890,1711436585126027349),(1909,9298154414233064259749),(1929,139101912670395),(1940,8781708641010212880551),(1950,1013427028240990356),(1957,1040435979809628329),(1963,8523418197381021769911),(1975,990909030104334487),(1988,9371810785588482990238),(2016,846776247694729364),(2017,963883583378350277),(2022,11584848046354197815322),(2046,8670987643621016510623),(2076,106663500767381),(2080,242664660703714292890971103287),(2088,1013430876733325493),(2154,1058458075168858268),(2159,71335294173751263377039523),(2167,1860040527677186101),(2168,846779546229661850),(2170,71032730672951778725888163),(2193,972882535221813384),(2194,631414709925937440260623696008),(2209,239462111712264469002336358348481760792121526676840466),(2234,230),(2248,14094370921041806483550),(2291,4686036004055584063548),(2298,127008761045163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2476082 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1e2431281e719e9 0x32405980cd0956 0x6a405e80d31cb6 0x32c00780d716ee) (w 0x1fc0cc8c92819b 0x141450c855310f6 0x2d3c04980b3026e 0x1c4017808d01ae)) (q (w 0x21e43ee86d70db2 0x2f406688db11b2 0x6a41548015020a 0x45d40078b770196) (w 0x8846bd8c2880ff 0x19f2066cdf9046e 0x3c4c61440d5864e 0x36e5a482370442))) (q (q (w 0x3a6354862912b5 0xbbc0dd870f1c01 0x12ac7a587bf014e 0x9843c38ae50716) (w 0x31c13e829501d2 0x18948ba871b1c6e 0x1403840a7819a 0x1bb45358143027e)) (q (w 0x219c2d580bd08ee 0x29c46d88d910f2 0x3342e785070c4a 0x35c06980d11bf2) (w 0x1aa438d8015011a 0x1fc0078b7722ea 0x41c3a183de800b 0x1e0406d84ab0686)))) (q (q (q (w 0x21c39180d70c4a 0x3a667a80bc814f 0x272076c78716ed 0x276414806906de) (w 0x24c05981df0001 0x606b808d0ba2 0x274000895b01d1 0x12ac8c8829d0003)) (q (w 0x3b41c58393073a 0x540698b57018e 0x1aa439287230e36 0x1fc0078b7722ea) (w 0x34403f80d3014e 0x1a074c00f16ee 0x1268ba86a90092 0x110402380e118e1))) (q (q (w 0x2cc282850b0512 0x2f2023c83b22ea 0x23406b80471642 0x45d43548087002a) (w 0x3860078b7700fe 0x12ac14e89490001 0x3c41c9839d0732 0x3a446d80e10716)) (q (w 0x1aa40028049014e 0x1c6c391872522ea 0x34c03f80d116ee 0x12aa000c015001e) (w 0x37943c480b3011e 0x1fc066862501a6 0x3c06b8b7701a2 0x1fcc1cd8194800b))))) (q (q (q (q (w 0x235c65181731926 0x19f429884ed1a12 0x1d4313810918d6 0x2d3c04980b3017e) (w 0x237c3e8887911ba 0x16ac1a488db10de 0x35c31288d910ce 0x2f414c808d0a0e)) (q (w 0x3342e78005011f 0x1b4c0688b771bf2 0x5400780d300fe 0x1ec25540058002) (w 0x187c06980f10726 0x2ddc312813703ce 0x1e1403dc00f01ae 0x932053c00116ee))) (q (q (w 0x7a478986e90442 0x1e0a05fc339067e 0x29e0008b77014e 0xac418d80992285) (w 0xd0c7e682bb044e 0x5d425582d3050e 0x1b4c068804901b6 0x5404680d300fe)) (q (w 0x236c3f48005010e 0x23843eb88d91086 0x189409b807b014e 0x1ee00780d716ee) (w 0x1ea04cc26b0179 0x18940f38099118a 0x35c5bb861f026e 0x1a203dc07f001e)))) (q (q (q (w 0x5c42558829028e 0xf7c1f183410686 0x34c5bb804704de 0x236c04386a901ae) (w 0x1ec05388e10fae 0x5404680050092 0x272023c00f00fe 0x3c41c984ab053a)) (q (w 0x34c5bb80470716 0x19a023c07f0d52 0x1c1428975044e 0x1260438b4f018e) (w 0x177c14e8c2d017d 0x1a6462872d0232 0x342468a86a10f8d 0x1a42558fcd195a))) (q (q (w 0x210c0438b4f0092 0x23140a480b50a0a 0xe4c03484aa8093 0x2d4023804901e2) (w 0x141467f85e30512 0x2ddc04980b31bd6 0x3c06b80d300fe 0x140438015011a)) (q (w 0x21e441d87e911b2 0x1f5c46f87d111b6 0x11e03d80a711c2 0x12ac1c982d300f9) (w 0x11c06d80d316ee 0x3c03f86d301a2 0x2f2002c07b000a 0x174404740478532)))))) (q (q (q (q (q (w 0x1fc3698b77000a 0x23400780d701a6 0x45d40538001002a 0x14cc22283488003) (w 0x28c162400590ce 0x2b3c002400f8536 0x4c08f40058a0e 0x84470589b5078e)) (q (w 0xa5c3bc8c1b0466 0xcc3d1803d06d6 0xa8c39a83c08027 0x18346fc403382ca) (w 0x9840dd4049819e 0x1aa454484ad0282 0xa5c08e803d002a 0x2192034c36b0002))) (q (q (w 0x1ee182803b2246 0xa8a024c7a30091 0x1e8c4b3801300f6 0x4e2ca80010092) (w 0x12603880bd22ea 0x64077895d1c15 0xc347e082c10146 0x66182836b052e)) (q (w 0x224c2148dd31791 0x410443d8d5b0882 0x41400c84ab022a 0x2f401d83051d52) (w 0x174428380c7026e 0x401e8015011a 0x66059804901ae 0x3ca437784b704a9)))) (q (q (q (w 0x3c7fe80690572 0x1b2c36480610896 0x1cac35484ad0876 0xec1828ea90032) (w 0x45d4000803d017a 0xcc8ba400f80e2 0x1c45e180bc8033 0x3e8ba800f0002)) (q (w 0x3a024c75f0179 0xa8a007d175008e 0x1c201bc7a3006e 0x24a009c0bd0026) (w 0x3c00a8013008e 0xcc0494013a2ea 0x45d4000801501b2 0x3e0078013052a))) (q (q (w 0x19342918a5d0091 0xf343af816c8027 0x1934291803914ba 0x94426889288067) (w 0x2fc46e180250362 0x20ac453809b00ea 0x9fc41c887710d6 0x21ec3f787ed0202)) (q (w 0x2d3c05982810f4e 0x41406382850a0e 0xd0c00984ab0196 0xdc20f838b0956) (w 0x34c3d180870546 0x401e8015011a 0x2f82009c00f000e 0x45d2012c1b106a2))))) (q (q (q (q (w 0x14bc13340138026 0x2cc006827f0a9e 0x31c1428507169e 0xe2c25580330686) (w 0xf41518037083e 0x34c00087a3010e 0x3c0038015011a 0x41400991750ada)) (q (w 0x6400080090196 0x1cac04f40098002 0x946b38020801b 0x20b401e8507018e) (w 0x340429880bd01ce 0x141c0698acf00f2 0x4e01e80d70ba2 0x6604d835315a1))) (q (q (w 0x20d401280671ab5 0x11bc2148c1310e6 0x13ac27784410076 0x2cc09b8bc90aa6) (w 0xa1400c8627169e 0x141c06b85d1018e 0x2f4038802f0033 0x5c01e808d01a6)) (q (w 0x4c41c88771126 0x540078087011a 0x3c01580010012 0x11c8ba4001a2ea) (w 0x240008093001f 0x7405e4001802a 0x4e4df8e648013 0x41898ca10101)))) (q (q (q (w 0x5e35481da802b 0x251200ec1e50129 0x7ec37282a50796 0x1df400d82f303de) (w 0x8b2010c00106ca 0x134107827b21be 0xd9411b822114d6 0x14c0f440258002)) (q (w 0x41b280210036 0x464011401b804a 0x12010c0c3048e 0x17446378329100e) (w 0x43d282bc800b 0xae1679174804b 0x5605e85950029 0x2d9c25580050035))) (q (q (w 0x2cc43b887911b6 0x24c046813701ae 0x37f419440058056 0xce65187c30b56) (w 0x12ac31683651b41 0x326c214888511b6 0x17440198d5b0fe6 0xce2208b4f0002)) (q (w 0x2024009824b0301 0x210c3e288131cca 0x1a8c35087c31076 0xe8c64d88db11b2) (w 0xcc00d84ab16ce 0x4ac0438007050a 0x2dc22080350076 0x14140028cff0aa6))))))) (q (q (q (q (q (q (w 0x2d3c000808d0126 0xac09b80d70166 0x945bb80bd018e 0x31842564005802a) (w 0x134219827b21be 0x66c0ee8d3514d6 0xd401d801f0b1e 0x35c0008005196a)) (q (w 0x21a002c0bd002a 0x35c3bf80f9006a 0xc3a009c08d0a0a 0x10a4185803b0cf6) (w 0x110443b88930faa 0x1b443d87f51ab6 0x220404385d1050a 0x14140098b77007a))) (q (q (w 0x2cc000808d0126 0x31c015813701ae 0x9ec62286be8027 0x66c69a804d0852) (w 0xc2c01d801f0b1e 0x472d88db113a 0x4c06b802b0166 0x1415480cb020a)) (q (w 0x2b5200dc015017a 0x6c5bb8125003e 0x1406581050026 0x5406b8001017a) (w 0x1ab435580a8800b 0x140e880bd03da 0x603891750002 0x112002c21b0159)))) (q (q (q (w 0x2cba009c24903de 0x561ae85ef0136 0x2ca00dc28705b1 0x35c02081370106) (w 0x1c200fc00116ee 0x40204025809e 0xd6c21087da8057 0x224435b828a8067)) (q (w 0x31c282828510f6 0x1f3c0028ddd0166 0x108476284ab01a6 0x309c718835b14c6) (w 0x1c0c5a78af5105a 0x208201bc0010082 0x31c6118665112e 0x12ac0028ddd0166))) (q (q (w 0x342c762803301a6 0x1c0c5a78e3114c6 0x43ba019c0010082 0x37740f684ab0d3a) (w 0x2401380b28073 0xa14044869d020a 0x141c2ed8039018e 0x2f403880410e06)) (q (w 0x1adc02540098002 0x56444b87f31042 0x199401c80c7050a 0x2400280b30a0a) (w 0x1fa44638839169e 0xdc46c8033119a 0x242004c071017a 0xa240a580c701e2))))) (q (q (q (q (w 0x11e0698b770a0e 0x14059806f00ed 0x1fa400480eb008e 0x236401988cd118e) (w 0x2340438041006e 0x405e807116ee 0x41400d87ee800b 0x397c35b80768013)) (q (w 0x52c01780c70166 0x1c405e826501a6 0x176c3b188cd0fd2 0x2340438005007a) (w 0x1600080410e06 0x38c2828039118d 0x13c0328c3f0166 0x1c405e81d10176))) (q (q (w 0x1c173808d010e 0xbaa002c001000a 0x2ddc0f6804f0d52 0x24c06a401b8002) (w 0x23406b85e5026e 0x5401780010082 0x1c400d80c7050a 0x2b2c05e808707b2)) (q (w 0x1d8c46887d1118e 0x1404680d70bca 0x45bb80410e06 0x7e049801e802b) (w 0x34c0758071005e 0x10400280bd002a 0x1c200ac001011a 0xde00a80339bb6)))) (q (q (q (w 0xa14038802f0269 0x2f45a78037018e 0x54463885310f2 0x1d8c466886f010e) (w 0x23402087030bca 0xde000800501ae 0xbc0a580930031 0xf401b80d300e2)) (q (w 0x20ec05e8087002a 0x23443e888cd10f2 0x23406b85e50ec6 0x40208703000a) (w 0x179400d8070802b 0x21c00a80bb000e 0x10400280d7017a 0x2ec0198001011a))) (q (q (w 0x21c05e8015000e 0x7240114005a2ea 0xec07d8413018a 0x14185819b063e) (w 0x247443d4007817a 0x560d786b70556 0x12b200cc1ef0de9 0xf1c021401b80a2)) (q (w 0x1c4a011c001095a 0x438c40338002 0xe600080c0806f 0x3baa020c0010d01) (w 0x409140478002 0x12e00080628093 0x9a021c0010085 0x417540278002)))))) (q (q (q (q (q (w 0xebc10a800a8003 0x134a005c1cf0e5e 0x479c063838b0542 0x13e015834b02a6) (w 0x74372894d05b9 0x1aa438a812100d6 0x175401340518e36 0x142013c02b0e06)) (q (w 0x1e1c3c191910716 0xb72028c01d054a 0x39446281fb154e 0xd042e7802118f2) (w 0x236457a87650ec6 0x79400e82a500a2 0x35c354800b004e 0x1c0c059813716ee))) (q (q (w 0x45d46ee80c70056 0x215c00a83228017 0x1241ad803f0f9e 0x2364287889d15ea) (w 0x3e401485e90bd6 0x32c08280011cb6 0x377406382850016 0x2f4381804f0956)) (q (w 0x4dc059917500e2 0x2d3c002852b001e 0x2ddc06b80870056 0x187c7ab89ba8003) (w 0x2e33681db002e 0x31c38d8b2d0351 0x2c09b8b570f06 0x45d45bb8005017a)))) (q (q (q (w 0x298c4638acb00e2 0x406980870056 0x17401d81dc8003 0x112c00883bd0432) (w 0x1c436484ad23ea 0x1bd408b872b0d52 0x1aa439580391176 0x143423b8009057a)) (q (w 0x45d406f80b30096 0x231c4298071017a 0x21c015800503c2 0x2e000803d01ae) (w 0x13200ac1570b55 0x23200bc2390482 0x26cc3c1401f803e 0x231c42985ac8043))) (q (q (w 0x1e1a013c5db0ec6 0x712014c63f074e 0x1c8ba4049831a 0x2a000c0710002) (w 0x6000917504ca 0x1c405e8f571491 0x12003d175000a 0x2e8c05a9175010a)) (q (w 0x31c078814f1076 0x21c5a7802b000e 0x12e3bf800101a6 0x397a026c001024d) (w 0x13406381770092 0x199457987eb102a 0x231c3f48acb15ee 0x2f45318071119a))))) (q (q (q (q (w 0x34c0438b4f0056 0x12602580b30002 0x2cc286800d0011 0x1245bb803d000e) (w 0xac53188c722ea 0x1e00080d3010e 0x3634386830a95 0x37c03985a30fe5)) (q (w 0x45d46af80bd0d6e 0xa140248b77007a 0x397c0388703000a 0x21c53188cd0fd2) (w 0x1c063800101a6 0x9bc05c404b8056 0x25741ef8ba3098e 0x25c4006879f0716))) (q (q (w 0x1cac01180410d42 0x143400487f30d52 0x12c255800f0166 0x20ec3eb8e5f035e) (w 0x231c46980970fd2 0x298c6d38071119a 0x34c002800b0e06 0xf4015800101d6)) (q (w 0xa148ba804916ee 0x160438007018e 0x21c00280bb0179 0x4c4000c00122ea) (w 0x13cc12084c4800b 0x54405881f1086e 0x1e0388001052a 0xb42004c10b0001)))) (q (q (q (w 0x1cac36480110896 0x192005c0010d52 0x1c2006c00105da 0x10600081830262) (w 0x122437882b90e75 0x5440ce80b10e5a 0x126000805b052a 0x2c2025c12f0001)) (q (w 0x12c0ed8be716a6 0x42288a4d0aea 0x401a80bc8097 0x11c7b7404d80e2) (w 0x11e000873b1172 0xff4055817f05ad 0xe4472982570592 0xd7c01e8ae70766))) (q (q (w 0x2027c0010602 0xbb40004051860a 0x16e0da800080a7 0x202ec3670001) (w 0xb0c0004063852e 0x19e164800080cb 0x2034c2950001 0x2c44000406b815e)) (q (w 0x1be701800080db 0x203acf4b0001 0x3aa4000407795a6 0x1ee828800080f3) (w 0x203ec1850001 0xd4000407f833e 0x2060588000806b 0x2041c29b0001)))))))) (q (q (q (q (q (q (w 0x2b9c00040858146 0x23e3118000810f 0x2048cc4b0001 0x18740004095916e) (w 0x15e02b80008133 0x202cc0590001 0xeac3c340019182 0x264000409b8c76)) (q (w 0x1422000c6a90a2e 0x72c87a4099811e 0x16e354806300b6 0x15c040860500b1) (w 0x44c86a405780c6 0x92202cc06d066e 0x162040c2410446 0x91a02cc06f00c6))) (q (q (w 0x18c878806d162a 0x151c335809480db 0x162c03d8f3d0106 0x1ae035808f0122) (w 0x71c148870d0945 0x17842d087f315ea 0x11203dc8db11b2 0x1bc8f3861f0102)) (q (w 0x11601581e50682 0x2ddc022811b00d9 0xf6a022c0f103ca 0x2cc09b801f0126) (w 0x23406b85e516ee 0x13c08a401f8056 0xf406b85d500e6 0x2f401a802b0e06)))) (q (q (q (w 0x141c00a85b0809f 0xaa00ac02b0bb6 0x25401b406d8e06 0x1bbc03c81eb010a) (w 0x1f437a801914fe 0xc6c0fc803b00a2 0x231c38d81371082 0x3afc1a38ead1d46)) (q (w 0x1b435484ab022a 0xd4069800d005e 0x5a00cc02b22ea 0x29408d804500fe) (w 0x6a00bd175003a 0x38fc3b180d70b9e 0x45d402d81e900da 0x448c7c4401b8056))) (q (q (w 0x81c1098059046a 0x7c30f85950026 0x234456587d116ae 0xec028801b118e) (w 0x34c01780c716ee 0x16c00b808d03d2 0x648ba806d001a 0x345bb803501e2)) (q (w 0x177c03a4013a2ea 0x4c05e4017a2ea 0x6602491748027 0x22545aa8fc3008d) (w 0x5a4618808f0032 0x1dc03a81d100a6 0x668ba8069001a 0x6e015890303c1))))) (q (q (q (q (w 0x31c00d806b01ad 0x12ac0098b770032 0x45d400680bc8033 0xc841a68204801b) (w 0xcac11f881d1866 0x241c149809b1626 0x6c0be889714ca 0x3406381150746)) (q (w 0x23344638acb1082 0x23428385db1d8a 0x1b436984ab0032 0x2d3c015801316ee) (w 0x5ec02a80b2801b 0x26400b838b011a 0xac036807503a2 0x40024017a2ea))) (q (q (w 0x3405e917500c6 0x35c05080b28003 0xd40698e3b1b1e 0x2b2c0068017018e) (w 0x40468ec5118e 0x45d45bb801300da 0x2f2000c0bd0056 0x2e8ba80010016)) (q (w 0xb9c01d85952249 0x10c01c8c0d02be 0x1840e1803501a6 0x317c25682bd0d96) (w 0x1cac3548b2b018e 0x20ec05e91750002 0x2342ed8763119a 0xf403684ab0016)))) (q (q (q (w 0x8a005c02b0002 0x45d4000800b006a 0x32c000c071017a 0x45d401980068017) (w 0x34a003c0bd0002 0x6a4003800d9d5a 0xac00084ab16ee 0x948ba400780da)) (q (w 0xc6436c4013817a 0x233446787f3114e 0x19940148dad074a 0x6a40598505062e) (w 0x2d3c005806d16ee 0x3200bc0010056 0x1c04680170026 0x12ac5bb81a9020a))) (q (q (w 0x1e000806d0056 0x2cc6eb850d062d 0x2c0828b770352 0x2f2009c0010056) (w 0x12ac0038013004a 0x2ddc0d4800d22ea 0x1b401580010956 0x1c6ee8070800f)) (q (w 0x1c48ba808b22ea 0x2f40258070800f 0x17c4059808d0cde 0x804445891d10fa) (w 0x2a941a7803f0f9e 0x1f742528b451a82 0x2d8463280d315ea 0xe8c75688d9062e)))))) (q (q (q (q (q (w 0x31c5bb81a919ae 0x2c8ba8105000e 0x40158b4f00da 0x1afc296842e801b) (w 0x80c00181c7031e 0x229441188570486 0xd640fc87e3007e 0x1c345a28aa50682)) (q (w 0x129444e8af50fba 0x2d8463288db11b2 0x13406980f10192 0x41400684ab00c6) (w 0x1c0638b770352 0xac5a7800b00da 0x168463240038002 0x335c1d1831716c2))) (q (q (w 0x1c0638b770352 0xac00581050006 0x1c2006c00100da 0x1ce406b858700ae) (w 0x12ac5bb81a90006 0x4015806d001a 0x1ec632400d817a 0x34c07880c916c2)) (q (w 0x2ddc0d48105001a 0x2c0018007018e 0x4036802b169e 0x38242318088801b) (w 0x3b1446788a7020a 0x2d841d4863b0fd6 0x8431c80c70bb6 0x1c0d4800d011a)))) (q (q (q (w 0x2c5a78b770006 0xe000806d0056 0x2fcc0024007807a 0x45d438d8071017a) (w 0x187c01340058006 0x21c1d980fd0f3e 0x1c036802b0a0e 0x2e9400a400d8006)) (q (w 0xfb403240138c66 0x1e5c3cf803907d2 0x22c42b580832072 0x3745268d290062) (w 0x45d400180710022 0x1740e781c08023 0xec03381f303ee 0x14dc0d6809700a2))) (q (q (w 0x176c28381050d7e 0x1c8ba808d017a 0x56000802b00da 0x2e40168013021d) (w 0xa4400680150856 0x2cc0398115051e 0x1c400480c70022 0x21bc43c8853017a)) (q (w 0x2cec46688c7113a 0x1404685070bb6 0x41438d871f0e42 0x1b40158007169e) (w 0x16000800b0006 0x17c0828265009d 0x36000800322ea 0x13c4310856f18d1))))) (q (q (w 0x207c4348a9d0e8a 0x10b423f8c93005a 0x545528e090856 0x21bc43c88af114e) (w 0x2334467800d113a 0x454146828f0522 0x2342ed80891676 0x1c400480c70082)) (w 0x3c0598005020a 0x2c5a7806d000e 0x2f400180010056 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h52 h56 h58 h59 h61 h64 h76 h114 h120 h122 h123 h125
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u51 := (R u56 (R u52 (R u50 Z2648 50) 52) 56)
  have u60 := (R u56 (R u52 (R u50 Z2658 50) 52) 56)
  have u36 := (R u56 (R u52 (R u50 Z2659 50) 52) 56)
  have u20 := (R u56 (R u52 (R u50 Z2660 50) 52) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476082 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1022,(R Z4117 u51 51),Z1022,Z1022⟩,Z1636,Z2363⟩,⟨⟨Z391,Z3733,Z391,Z391⟩,(R Z1214 u120 120),Z1869,Z2462⟩,⟨⟨Z596,Z3919,Z596,Z596⟩,(R u76 Z1413 76),(R Z2063 u120 120),Z2762⟩,⟨⟨(R u76 Z772 76),(R Z4037 u20 20),(R u76 Z772 76),(R u76 Z772 76)⟩,Z1529,Z2257,Z3231⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3522,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1057,Z4138,Z1057,Z1057⟩,(R u65 Z1682 65),Z2383⟩,⟨⟨(R u76 Z448 76),Z3801,(R u76 Z448 76),(R u76 Z448 76)⟩,(R u121 Z1258 121),Z1905,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R Z631 u69 69),Z3947,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1454 u61 61),(R u121 Z2104 121),(R u56 Z2810 56)⟩,⟨⟨(R u65 Z828 65),Z4055,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1546,Z2281,Z3291⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3589,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1105,Z1746,Z2404⟩,⟨⟨(R u76 Z503 76),Z3861,(R u76 Z503 76),(R u76 Z503 76)⟩,(R Z1317 u122 122),(R u70 Z1950 70),Z2632⟩,⟨⟨(R u70 Z676 70),(R Z3967 u51 51),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,(R Z2164 u122 122),(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨(R Z897 u114 114),Z4076,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1572,Z2317,Z3319⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3663,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),Z1827,Z2427⟩,⟨⟨(R u76 Z563 76),Z3886,(R u76 Z563 76),(R u76 Z563 76)⟩,(R Z1372 u123 123),(R u71 Z2000 71),Z2730⟩,⟨⟨(R u71 Z721 71),(R Z3991 u36 36),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1509,Z2214,Z3158⟩,⟨⟨Z950,Z4097,Z950,Z950⟩,(R Z1610 u64 64),Z2339,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3445,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1034,Z4122,Z1034,Z1034⟩,Z1640,Z2368⟩,⟨⟨(R u65 Z403 65),Z3746,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1225 57),Z1881,Z2469⟩,⟨⟨(R Z604 u5 5),(R Z3927 u51 51),(R Z604 u5 5),(R Z604 u5 5)⟩,(R u76 Z1417 76),(R u57 Z2072 57),(R u56 Z2768 56)⟩,⟨⟨Z789,(R (R Z4042 u20 20) u51 51),Z789,Z789⟩,Z1533,Z2261,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3547,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1073 6),(R Z4144 u60 60),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,Z2387⟩,⟨⟨Z457,Z3823,Z457,Z457⟩,Z1269,(R u6 Z1918 6),(R u121 Z2525 121)⟩,⟨⟨(R u6 Z642 6),Z3951,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1459,Z2112,Z2821⟩,⟨⟨(R u65 Z837 65),Z4062,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1552,Z2291,Z3297⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3613,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1120 7),Z1774,Z2412⟩,⟨⟨(R u76 Z510 76),Z3874,(R u76 Z510 76),(R u76 Z510 76)⟩,(R Z1321 u122 122),(R u7 Z1962 7),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z686,(R Z3974 u60 60),Z686,Z686⟩,Z1487,(R Z2168 u122 122),(R u57 Z2927 57)⟩,⟨⟨Z926,Z4080,Z926,Z926⟩,Z1578,(R Z2326 u125 125),Z3325⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3691,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),Z1838,Z2432⟩,⟨⟨(R u76 Z567 76),Z3901,(R u76 Z567 76),(R u76 Z567 76)⟩,Z1376,Z2005,Z2742⟩,⟨⟨(R u71 Z729 71),(R Z4004 u51 51),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,(R Z2221 u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z985,(R Z4102 u36 36),Z985,Z985⟩,Z1617,Z2343,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3472,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1041,Z4127,Z1041,Z1041⟩,(R u1 Z1659 1),Z2374⟩,⟨⟨(R u65 Z411 65),Z3758,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1232 57),Z1889,Z2482⟩,⟨⟨Z613,(R Z3934 u60 60),Z613,Z613⟩,(R u76 Z1421 76),(R u57 Z2080 57),Z2788⟩,⟨⟨(R u1 Z802 1),(R Z4047 u20 20),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1537,(R u76 Z2265 76),Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3568,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1091 70),(R (R Z4155 u51 51) u60 60),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1720,Z2392⟩,⟨⟨Z466,Z3830,Z466,Z466⟩,(R Z1291 u58 58),(R u70 Z1935 70),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z650 6),(R Z3956 u36 36),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1466,(R Z2138 u58 58),Z2846⟩,⟨⟨(R u50 Z863 50),Z4066,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1563,(R Z2301 u61 61),Z3306⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3619,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1129 7),Z1780,Z2416⟩,⟨⟨Z526,Z3878,Z526,Z526⟩,(R Z1345 u59 59),(R u7 Z1977 7),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3978,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1492,Z2179,(R u121 Z2943 121)⟩,⟨⟨Z933,Z4088,Z933,Z933⟩,Z1583,Z2330,Z3333⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3713,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u56 Z1178 56),(R Z1849 u116 116),Z2439⟩,⟨⟨(R u76 Z574 76),Z3908,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1405,(R Z2033 u36 36),(R Z2750 u125 125)⟩,⟨⟨Z739,Z4012,Z739,Z739⟩,Z1518,(R (R (R Z2249 u12 12) u36 36) u60 60),Z3200⟩,⟨⟨(R Z1000 u116 116),(R (R Z4107 u36 36) u51 51),(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1623,Z2351,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3505,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1051 u69 69),Z4132,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1675 65),Z2379⟩,⟨⟨Z431,Z3763,Z431,Z431⟩,(R u121 Z1251 121),(R Z1900 u69 69),Z2486⟩,⟨⟨Z622,Z3941,Z622,Z622⟩,Z1439,(R u121 Z2096 121),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u1 Z809 1),(R Z4051 u36 36),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1541,(R u76 Z2269 76),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3574,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1099 70),Z4161,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1742 u114 114),Z2396⟩,⟨⟨Z493,Z3839,Z493,Z493⟩,Z1303,(R u70 Z1944 70),(R u50 Z2547 50)⟩,⟨⟨(R u70 Z668 70),Z3960,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1477 u125 125),(R Z2143 u58 58),(R Z2855 u120 120)⟩,⟨⟨Z882,(R Z4071 u51 51),Z882,Z882⟩,Z1567,Z2307,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3642,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),Z1789,Z2421⟩,⟨⟨(R u76 Z557 76),Z3882,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1356,(R u71 Z1993 71),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3986,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1497,(R Z2194 u59 59),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z942,Z4092,Z942,Z942⟩,Z1587,Z2334,Z3341⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3719,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1194,Z1853,(R Z2456 u64 64)⟩,⟨⟨(R u76 Z578 76),(R Z3915 u36 36),(R u76 Z578 76),(R u76 Z578 76)⟩,(R u76 Z1409 76),Z2048,(R u56 (R u50 Z2754 50) 56)⟩,⟨⟨(R Z761 u12 12),(R Z4033 u20 20),(R Z761 u12 12),(R Z761 u12 12)⟩,Z1523,(R u76 Z2253 76),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z1004,(R Z4112 u36 36),Z1004,Z1004⟩,Z1629,Z2359,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3427,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1025 u5 5),Z4118,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1637,Z2365⟩,⟨⟨(R u65 Z396 65),Z3735,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1216,(R Z1874 u5 5),Z2464⟩,⟨⟨Z599,Z3920,Z599,Z599⟩,Z1414,Z2064,(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨(R u76 Z777 76),(R Z4038 u20 20),(R u76 Z777 76),(R u76 Z777 76)⟩,Z1530,(R u76 Z2258 76),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3524,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1060 6),Z4139,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1684 65),Z2384⟩,⟨⟨(R u76 Z450 76),Z3803,(R u76 Z450 76),(R u76 Z450 76)⟩,(R u121 Z1260 121),(R u6 Z1912 6),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u6 Z635 6),Z3948,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1455,(R u121 Z2106 121),(R u56 Z2814 56)⟩,⟨⟨(R u65 Z830 65),(R Z4057 u51 51),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1547,Z2283,Z3293⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3591,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1110,Z1757,Z2409⟩,⟨⟨(R u76 Z504 76),Z3866,(R u76 Z504 76),(R u76 Z504 76)⟩,(R Z1318 u122 122),(R u70 Z1951 70),Z2633⟩,⟨⟨(R u70 Z677 70),(R Z3968 u51 51),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1482,Z2165,(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨Z898,Z4077,Z898,Z898⟩,Z1573,Z2320,Z3320⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3665,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),Z1829,Z2429⟩,⟨⟨(R u76 Z564 76),Z3895,(R u76 Z564 76),(R u76 Z564 76)⟩,(R Z1373 u123 123),(R u71 Z2002 71),Z2733⟩,⟨⟨(R u71 Z723 71),(R Z3992 u36 36),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1510,(R Z2217 u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z978,(R Z4099 u60 60),Z978,Z978⟩,(R Z1612 u64 64),Z2340,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1035,Z4123,Z1035,Z1035⟩,(R u1 Z1647 1),Z2369⟩,⟨⟨(R u65 Z405 65),Z3749,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1226 57),Z1883,Z2473⟩,⟨⟨Z609,(R Z3928 u51 51),Z609,Z609⟩,(R u76 Z1418 76),(R u57 Z2074 57),(R u50 Z2770 50)⟩,⟨⟨Z792,(R Z4043 u20 20),Z792,Z792⟩,Z1534,(R u76 Z2262 76),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨(R u6 Z1077 6),Z4145,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u50 Z1701 50),Z2388⟩,⟨⟨(R u76 Z459 76),Z3827,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1274,(R u6 Z1923 6),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z644 6),Z3953,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1460,Z2117,Z2843⟩,⟨⟨Z840,Z4063,Z840,Z840⟩,Z1553,(R Z2297 u61 61),Z3300⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3614,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1122 7),Z1775,Z2413⟩,⟨⟨Z512,Z3875,Z512,Z512⟩,Z1322,(R u7 Z1971 7),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3975,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1488,(R Z2169 u122 122),(R u57 Z2928 57)⟩,⟨⟨Z928,Z4082,Z928,Z928⟩,Z1579,(R Z2327 u125 125),Z3327⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3707,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R Z1846 u116 116),Z2433⟩,⟨⟨(R u76 Z568 76),Z3902,(R u76 Z568 76),(R u76 Z568 76)⟩,Z1402,Z2011,Z2745⟩,⟨⟨(R u71 Z730 71),Z4006,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,(R Z2222 u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z991,(R Z4103 u36 36),Z991,Z991⟩,Z1618,Z2345,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1043,(R Z4129 u60 60),Z1043,Z1043⟩,Z1661,Z2376⟩,⟨⟨(R u65 Z412 65),Z3759,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1234 57),Z1890,Z2483⟩,⟨⟨Z616,Z3936,Z616,Z616⟩,Z1423,(R u57 Z2081 57),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R u1 Z804 1),Z4048,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1538,Z2266,Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3569,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1093 70),(R Z4156 u51 51),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1721,Z2393⟩,⟨⟨Z472,Z3833,Z472,Z472⟩,(R Z1292 u58 58),(R u70 Z1938 70),(R Z2537 u114 114)⟩,⟨⟨(R u6 Z653 6),Z3957,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1468,(R Z2140 u58 58),Z2847⟩,⟨⟨Z872,Z4067,Z872,Z872⟩,Z1564,(R Z2302 u61 61),Z3309⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3620,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1130 7),Z1783,Z2418⟩,⟨⟨(R u76 Z554 76),Z3879,(R u76 Z554 76),(R u76 Z554 76)⟩,(R Z1346 u59 59),(R u7 Z1978 7),Z2700⟩,⟨⟨(R u7 Z697 7),(R Z3981 u20 20),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1493,(R Z2191 u59 59),(R u121 Z2944 121)⟩,⟨⟨Z935,Z4089,Z935,Z935⟩,Z1584,Z2331,Z3335⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3715,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1184 u20 20),(R Z1850 u116 116),Z2444⟩,⟨⟨(R u76 Z575 76),Z3910,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1406,Z2038,(R Z2751 u125 125)⟩,⟨⟨Z749,Z4013,Z749,Z749⟩,Z1519,Z2250,Z3204⟩,⟨⟨(R Z1001 u116 116),(R Z4108 u36 36),(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1626,Z2356,Z3401⟩⟩⟩,⟨⟨⟨⟨Z35,Z3517,Z35,Z35⟩,⟨(R Z1053 u69 69),(R Z4134 u51 51),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1676 65),Z2380⟩,⟨⟨Z440,Z3776,Z440,Z440⟩,(R u121 Z1252 121),(R Z1901 u69 69),Z2487⟩,⟨⟨Z625,Z3942,Z625,Z625⟩,(R Z1450 u61 61),(R u121 Z2098 121),Z2806⟩,⟨⟨(R u1 Z811 1),Z4052,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1543,Z2276,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3575,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u70 Z1100 70),(R Z4165 u60 60),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1743 u114 114),Z2398⟩,⟨⟨(R Z495 u12 12),Z3840,(R Z495 u12 12),(R Z495 u12 12)⟩,Z1306,(R u70 Z1946 70),(R u50 Z2548 50)⟩,⟨⟨(R u70 Z670 70),Z3961,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),Z2147,(R Z2856 u120 120)⟩,⟨⟨(R Z894 u114 114),Z4072,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1569,Z2309,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3645,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1144 71),Z1794,Z2422⟩,⟨⟨(R u76 Z560 76),Z3883,(R u76 Z560 76),(R u76 Z560 76)⟩,Z1365,(R u71 Z1994 71),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3987,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1499,(R Z2195 u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z945,Z4093,Z945,Z945⟩,Z1590,Z2335,Z3372⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3722,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1200,Z1854,Z2457⟩,⟨⟨(R u76 Z579 76),(R Z3916 u36 36),(R u76 Z579 76),(R u76 Z579 76)⟩,Z1410,(R Z2060 u120 120),(R u56 Z2755 56)⟩,⟨⟨(R u76 Z766 76),(R Z4034 u20 20),(R u76 Z766 76),(R u76 Z766 76)⟩,Z1525,Z2254,(R Z3208 u125 125)⟩,⟨⟨Z1006,Z4113,Z1006,Z1006⟩,Z1633,Z2360,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3441,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1027 u5 5),(R Z4120 u60 60),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1638,Z2366⟩,⟨⟨(R u65 Z399 65),Z3737,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1220 57),(R Z1875 u5 5),Z2466⟩,⟨⟨(R Z601 u5 5),Z3923,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u76 Z1415 76),(R u57 Z2067 57),(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨(R u76 Z778 76),(R Z4039 u20 20),(R u76 Z778 76),(R u76 Z778 76)⟩,Z1531,(R u76 Z2259 76),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3540,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1063 6),(R Z4141 u51 51),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1685 65),Z2385⟩,⟨⟨(R u76 Z451 76),Z3805,(R u76 Z451 76),(R u76 Z451 76)⟩,(R u121 Z1261 121),(R u6 Z1914 6),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z638 6),Z3949,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1456,(R u121 Z2107 121),(R u56 Z2815 56)⟩,⟨⟨(R u65 Z832 65),Z4058,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1549,Z2287,Z3294⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3593,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1113 7),(R (R Z1769 u36 36) u51 51),Z2410⟩,⟨⟨(R u76 Z506 76),Z3868,(R u76 Z506 76),(R u76 Z506 76)⟩,(R Z1319 u122 122),Z1952,Z2636⟩,⟨⟨(R u70 Z679 70),Z3970,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1483,(R Z2166 u122 122),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R (R Z921 u20 20) u51 51),(R Z4078 u36 36),(R (R Z921 u20 20) u51 51),(R (R Z921 u20 20) u51 51)⟩,Z1575,(R Z2323 u125 125),Z3321⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3670,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1153 71),Z1832,Z2430⟩,⟨⟨(R u76 Z565 76),Z3896,(R u76 Z565 76),(R u76 Z565 76)⟩,(R Z1374 u123 123),(R u71 Z2003 71),Z2736⟩,⟨⟨(R u71 Z726 71),Z3996,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1511,(R Z2219 u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z980,Z4100,Z980,Z980⟩,Z1614,Z2341,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3469,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1037,Z4124,Z1037,Z1037⟩,(R u1 Z1653 1),Z2371⟩,⟨⟨(R u65 Z408 65),Z3756,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1229 57),Z1884,Z2475⟩,⟨⟨Z610,Z3930,Z610,Z610⟩,Z1419,(R u57 Z2076 57),(R u50 Z2771 50)⟩,⟨⟨(R u1 Z795 1),(R (R Z4045 u20 20) u60 60),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1535,Z2263,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3564,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1086 70),Z4146,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u50 Z1710 50),Z2389⟩,⟨⟨(R u76 Z460 76),Z3828,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1280,(R u6 Z1925 6),(R u121 Z2529 121)⟩,⟨⟨(R u6 Z647 6),Z3954,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1462,Z2122,Z2844⟩,⟨⟨Z845,Z4064,Z845,Z845⟩,Z1561,(R Z2299 u61 61),Z3302⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3615,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1126 7),Z1777,Z2414⟩,⟨⟨Z516,Z3876,Z516,Z516⟩,Z1328,(R u7 Z1974 7),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3976,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,Z2170,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z929,Z4085,Z929,Z929⟩,Z1581,(R Z2328 u125 125),Z3328⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3708,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,Z1847,Z2434⟩,⟨⟨(R u76 Z569 76),(R Z3905 u20 20),(R u76 Z569 76),(R u76 Z569 76)⟩,Z1403,(R u56 Z2019 56),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z732 71),(R Z4009 u60 60),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,Z2223,Z3198⟩,⟨⟨Z998,(R Z4104 u36 36),Z998,Z998⟩,Z1620,Z2346,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1045,Z4130,Z1045,Z1045⟩,(R u65 Z1670 65),Z2377⟩,⟨⟨Z417,Z3760,Z417,Z417⟩,(R u121 Z1246 121),Z1892,Z2484⟩,⟨⟨Z618,Z3937,Z618,Z618⟩,Z1428,(R u57 Z2083 57),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u1 Z806 1),Z4049,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1539,(R u76 Z2267 76),Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3570,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1095 70),(R Z4159 u60 60),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1724,Z2394⟩,⟨⟨Z474,Z3835,Z474,Z474⟩,(R Z1293 u58 58),(R u70 Z1940 70),(R u52 (R u50 Z2544 50) 52)⟩,⟨⟨(R u70 Z664 70),Z3958,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1471,(R Z2141 u58 58),Z2849⟩,⟨⟨Z873,Z4068,Z873,Z873⟩,Z1565,Z2304,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3623,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1132,Z1784,Z2419⟩,⟨⟨(R u76 Z555 76),Z3880,(R u76 Z555 76),(R u76 Z555 76)⟩,(R Z1348 u59 59),(R u71 Z1988 71),Z2712⟩,⟨⟨(R u7 Z700 7),(R Z3982 u20 20),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1494,Z2192,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z937,(R Z4090 u36 36),Z937,Z937⟩,Z1585,Z2332,Z3337⟩⟩,⟨⟨⟨Z368,Z3716,Z368,Z368⟩,Z1190,(R Z1851 u116 116),Z2448⟩,⟨⟨(R u76 Z576 76),Z3913,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u76 Z1407 76),Z2039,(R Z2752 u125 125)⟩,⟨⟨Z755,Z4014,Z755,Z755⟩,Z1520,Z2251,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z1002 u116 116),(R (R Z4110 u36 36) u60 60),(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1627,Z2357,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3519,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1055 u69 69),Z4135,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1679 65),Z2381⟩,⟨⟨(R Z442 u12 12),Z3778,(R Z442 u12 12),(R Z442 u12 12)⟩,(R u121 Z1255 121),(R Z1902 u69 69),Z2488⟩,⟨⟨(R Z627 u69 69),(R Z3945 u20 20),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1451 u61 61),(R u121 Z2100 121),(R u56 Z2808 56)⟩,⟨⟨(R u65 Z821 65),Z4053,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1544,Z2278,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z190,Z3578,Z190,Z190⟩,⟨(R u70 Z1102 70),(R Z4166 u60 60),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1744 u114 114),Z2399⟩,⟨⟨(R Z496 u12 12),Z3841,(R Z496 u12 12),(R Z496 u12 12)⟩,Z1307,(R u70 Z1947 70),(R u50 Z2551 50)⟩,⟨⟨(R u70 Z673 70),Z3963,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1479 u125 125),Z2154,(R Z2857 u120 120)⟩,⟨⟨(R Z895 u114 114),(R Z4074 u60 60),(R Z895 u114 114),(R Z895 u114 114)⟩,Z1570,Z2311,Z3317⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3651,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1146 71),Z1798,Z2424⟩,⟨⟨(R u76 Z561 76),Z3884,(R u76 Z561 76),(R u76 Z561 76)⟩,(R Z1370 u123 123),(R u71 Z1997 71),Z2727⟩,⟨⟨(R u71 Z717 71),Z3988,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1500,(R Z2196 u59 59),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z948,Z4094,Z948,Z948⟩,Z1599,Z2336,Z3373⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3724,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1212 u120 120),Z1860,(R Z2458 u64 64)⟩,⟨⟨Z580,Z3917,Z580,Z580⟩,(R u76 Z1411 76),(R Z2061 u120 120),(R u50 Z2758 50)⟩,⟨⟨Z768,(R Z4035 u20 20),Z768,Z768⟩,Z1526,Z2255,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z1013,Z4114,Z1013,Z1013⟩,Z1634,Z2361,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3443,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,Z4121,Z1032,Z1032⟩,Z1639,Z2367⟩,⟨⟨(R u65 Z402 65),Z3739,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1223 57),Z1880,Z2467⟩,⟨⟨(R Z602 u5 5),Z3924,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1416,(R u57 Z2070 57),(R u56 Z2767 56)⟩,⟨⟨(R u76 Z784 76),(R Z4040 u20 20),(R u76 Z784 76),(R u76 Z784 76)⟩,Z1532,Z2260,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3546,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1069 6),Z4142,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1687,Z2386⟩,⟨⟨Z454,Z3806,Z454,Z454⟩,Z1263,(R u6 Z1915 6),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z641 6),Z3950,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1457,(R u121 Z2109 121),Z2820⟩,⟨⟨(R u65 Z835 65),(R Z4060 u60 60),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1550,Z2289,Z3296⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3596,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),Z1773,Z2411⟩,⟨⟨(R u76 Z507 76),Z3873,(R u76 Z507 76),(R u76 Z507 76)⟩,(R Z1320 u122 122),Z1958,Z2639⟩,⟨⟨Z682,(R Z3973 u60 60),Z682,Z682⟩,Z1485,(R Z2167 u122 122),(R u57 Z2926 57)⟩,⟨⟨Z925,Z4079,Z925,Z925⟩,Z1576,(R Z2325 u125 125),Z3323⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3672,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),Z1834,Z2431⟩,⟨⟨(R u76 Z566 76),Z3897,(R u76 Z566 76),(R u76 Z566 76)⟩,Z1375,(R u71 Z2004 71),Z2739⟩,⟨⟨(R u71 Z727 71),Z4000,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,(R Z2220 u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z983,Z4101,Z983,Z983⟩,Z1616,Z2342,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3470,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1039,(R Z4126 u51 51),Z1039,Z1039⟩,(R u1 Z1656 1),Z2372⟩,⟨⟨(R u65 Z409 65),Z3757,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1231 57),Z1886,Z2477⟩,⟨⟨Z612,(R Z3933 u60 60),Z612,Z612⟩,(R u76 Z1420 76),(R u57 Z2078 57),Z2787⟩,⟨⟨(R u1 Z798 1),(R Z4046 u20 20),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1536,(R u76 Z2264 76),Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3566,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1089 70),(R Z4153 u51 51),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1715 u36 36),Z2390⟩,⟨⟨(R u76 Z463 76),Z3829,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1281,Z1926,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z648 6),(R Z3955 u36 36),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1465,Z2130,Z2845⟩,⟨⟨(R u50 Z854 50),(R Z4065 u36 36),(R u50 Z854 50),(R u50 Z854 50)⟩,Z1562,(R Z2300 u61 61),Z3303⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3616,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1127 7),Z1778,Z2415⟩,⟨⟨Z519,Z3877,Z519,Z519⟩,(R Z1344 u59 59),(R u7 Z1976 7),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3977,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1491,Z2177,(R u121 Z2942 121)⟩,⟨⟨Z931,(R Z4087 u60 60),Z931,Z931⟩,Z1582,Z2329,Z3331⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3710,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u56 Z1172 56),(R Z1848 u116 116),Z2435⟩,⟨⟨(R u76 Z570 76),(R Z3906 u20 20),(R u76 Z570 76),(R u76 Z570 76)⟩,(R u76 Z1404 76),(R u56 Z2025 56),(R Z2748 u125 125)⟩,⟨⟨Z735,(R Z4010 u60 60),Z735,Z735⟩,Z1517,Z2224,Z3199⟩,⟨⟨(R Z999 u116 116),(R Z4105 u36 36),(R Z999 u116 116),(R Z999 u116 116)⟩,Z1622,Z2348,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3503,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1048,Z4131,Z1048,Z1048⟩,(R u65 Z1673 65),Z2378⟩,⟨⟨Z421,Z3762,Z421,Z421⟩,(R u121 Z1249 121),Z1895,Z2485⟩,⟨⟨Z619,Z3938,Z619,Z619⟩,Z1433,(R u121 Z2093 121),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u1 Z808 1),Z4050,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1540,(R u76 Z2268 76),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3572,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1097 70),Z4160,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1730,Z2395⟩,⟨⟨Z490,Z3837,Z490,Z490⟩,(R Z1294 u58 58),(R u70 Z1941 70),(R u52 (R u50 Z2545 50) 52)⟩,⟨⟨(R u70 Z667 70),Z3959,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1476 u125 125),(R Z2142 u58 58),Z2850⟩,⟨⟨Z876,Z4069,Z876,Z876⟩,Z1566,Z2306,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3641,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1139 71),Z1786,Z2420⟩,⟨⟨(R u76 Z556 76),Z3881,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1353,(R u71 Z1991 71),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z701 7),Z3984,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1496,(R Z2193 u59 59),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z939,Z4091,Z939,Z939⟩,Z1586,Z2333,Z3339⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3718,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1191,Z1852,Z2450⟩,⟨⟨(R u76 Z577 76),Z3914,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1408,Z2042,Z2753⟩,⟨⟨(R Z760 u12 12),(R Z4032 u20 20),(R Z760 u12 12),(R Z760 u12 12)⟩,Z1522,Z2252,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z1003 u116 116),(R Z4111 u36 36),(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1628,Z2358,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3521,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1056 u69 69),(R Z4137 u60 60),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1681 65),Z2382⟩,⟨⟨(R Z443 u12 12),Z3780,(R Z443 u12 12),(R Z443 u12 12)⟩,(R u121 Z1257 121),(R Z1903 u69 69),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R Z628 u69 69),(R Z3946 u20 20),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1453 u61 61),(R u121 Z2102 121),(R u56 Z2809 56)⟩,⟨⟨(R u65 Z824 65),Z4054,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1545,Z2280,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3579,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1103 70),Z4167,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1745 u114 114),Z2401⟩,⟨⟨(R u76 Z501 76),Z3854,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1312,(R u70 Z1949 70),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u70 Z674 70),Z3964,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1480 u125 125),Z2161,(R u56 Z2862 56)⟩,⟨⟨(R Z896 u114 114),Z4075,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1571,Z2315,Z3318⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3661,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),Z1826,Z2425⟩,⟨⟨(R u76 Z562 76),Z3885,(R u76 Z562 76),(R u76 Z562 76)⟩,(R Z1371 u123 123),(R u71 Z1999 71),Z2729⟩,⟨⟨(R u71 Z720 71),Z3990,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1508,Z2201,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z949,(R Z4096 u51 51),Z949,Z949⟩,(R Z1609 u64 64),Z2337,Z3375⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3726,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1213 u120 120),Z1866,(R Z2460 u64 64)⟩,⟨⟨Z590,Z3918,Z590,Z590⟩,Z1412,(R Z2062 u120 120),Z2761⟩,⟨⟨(R u76 Z771 76),(R (R Z4036 u20 20) u36 36),(R u76 Z771 76),(R u76 Z771 76)⟩,Z1528,(R u76 Z2256 76),Z3211⟩,⟨⟨Z1019,Z4115,Z1019,Z1019⟩,Z1635,Z2362,Z3424⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
