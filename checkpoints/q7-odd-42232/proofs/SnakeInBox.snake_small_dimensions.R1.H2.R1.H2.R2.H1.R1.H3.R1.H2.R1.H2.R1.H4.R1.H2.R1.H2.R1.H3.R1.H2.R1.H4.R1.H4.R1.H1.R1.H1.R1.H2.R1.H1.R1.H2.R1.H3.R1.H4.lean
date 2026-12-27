import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2473645 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126458065109076) (lf 155655) (lf 155655)) (lf 132504104607919) (lf 118761551593620) (lf 68726792364093)) (node (lf 1187857) (lf 1548349) (lf 139103322218715) (lf 3285391)) (node (lf 981871590655615122) (lf 46734412161093) (lf 7181459523) (lf 15033171975)) (node (lf 127005875314855) (lf 14027432139) (lf 132507057873069) (lf 123156577386536))) (node (node (node (lf 172037) (lf 16644784218) (lf 172037) (lf 172037)) (lf 1482805) (lf 119311441764505) (lf 141303956250849)) (node (lf 10403094675) (lf 139101174472885) (lf 1826911) (lf 12214255621)) (node (lf 1302559) (lf 56630151028807) (lf 128108608413863) (lf 12080783412)) (node (lf 58827831877675) (lf 14966972615) (lf 7449960495) (lf 131953475846196))) (node (node (node (lf 40134926082057) (lf 16913465468) (lf 40134926082057) (lf 40134926082057)) (lf 30239925518358) (lf 1794139) (lf 3244301)) (node (lf 6641530511650192507012) (lf 106115691405487) (lf 122610245099679) (lf 15435874309)) (node (lf 123708011454623) (lf 44535120453701) (lf 1117024664621465800) (lf 15436226662)) (node (lf 4094009381) (lf 132506252353743) (lf 62129789599792) (lf 109963645616186))) (node (node (lf 253969) (lf 16711688373) (lf 53332555816989) (lf 3162411)) (node (lf 118209782210711) (lf 12953559201) (lf 141302345490641) (lf 11274616839)) (node (lf 3020234789) (lf 58829979623499) (lf 7584194667) (lf 117657945423896)) (node (lf 12819243183) (lf 6107586579) (lf 811059) (lf 15705047146)))) (node (node (node (node (lf 1204357) (lf 138552693194836) (lf 1204357) (lf 1204357)) (lf 132504104607913) (lf 51682885648406) (lf 68726725247036)) (node (lf 663569) (lf 68723570860077) (lf 121510733455517) (lf 1105925)) (node (lf 4093911069) (lf 117111478853827) (lf 7315431461) (lf 15704580202)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 1135039063399415980) (lf 16644374568))) (node (node (node (lf 1220741) (lf 131956428636256) (lf 1220741) (lf 1220741)) (lf 32988906012708) (lf 136903762043081) (lf 1157563659344150720)) (node (lf 46730922074131) (lf 139100905971869) (lf 6510338135) (lf 1572869)) (node (lf 10805829787) (lf 98530627489893313900199942) (lf 127558852591782) (lf 1572881)) (node (lf 129204361732267) (lf 1712209) (lf 132507192058063) (lf 12886392886))) (node (node (lf 237585) (lf 104465886920854) (lf 423388948615282762) (lf 3162383)) (node (lf 47830433718291) (lf 105015911309487) (lf 1008928926440472734) (lf 16107044869)) (node (lf 8264866511433774596240) (lf 43985364631560) (lf 1117024664621220008) (lf 16107315312)) (node (lf 11879686309) (lf 8265082710607389065360) (lf 141303419363537) (lf 123157785346106))) (node (node (lf 647199) (lf 16711688361) (lf 68725718605853) (lf 3277117)) (node (lf 13745371906056) (lf 9445602264933595480224) (lf 9445746397716005191888) (lf 12214919222)) (node (lf 774711505958748292) (lf 12175256455500821782594) (lf 7315742765) (lf 128653061865496)) (node (lf 16040452267) (lf 46734814781461) (lf 17249018089) (lf 116561655005256)))) (node (node (node (node (lf 1335431) (lf 128657222615126) (lf 1335431) (lf 1335431)) (lf 3959857203) (lf 122609976533143) (lf 16980353213)) (node (lf 1712273) (lf 11658617006051033448476) (lf 139103322218701) (lf 1089553)) (node (lf 6241624093) (lf 918844288368394372) (lf 59380205125668) (lf 2031751)) (node (lf 26940786663461) (lf 5436465227) (lf 62129856929895) (lf 12886376500))) (node (node (node (lf 73735) (lf 131956831289446) (lf 73735) (lf 73735)) (lf 32988905898004) (lf 136904298930389) (lf 3195139)) (node (lf 46732801155093) (lf 9298023808193998979228) (lf 6376087639) (lf 14227767301)) (node (lf 12819095707) (lf 127007486189767) (lf 132506789404841) (lf 14227767313)) (node (lf 129204361715875) (lf 53331750395977) (lf 1080995317913796814) (lf 119858981978166))) (node (node (lf 1417361) (lf 16711606453) (lf 423388398255423514) (lf 3178773)) (node (lf 47832446984211) (lf 864796144030826654) (lf 53332622934048) (lf 16912449541)) (node (lf 3615787041520735256611) (lf 128107132035269) (lf 59930565173291) (lf 16912621692)) (node (lf 15906349229) (lf 5839167571) (lf 132506789224625) (lf 16644522042))) (node (node (lf 1695889) (lf 1531963) (lf 68725987057741) (lf 3342663)) (node (lf 50031738724379) (lf 5570650179) (lf 9445746397715736690848) (lf 1572999)) (node (lf 30239321546787) (lf 5167996997) (lf 7584194637) (lf 98967321215016)) (node (lf 1450033) (lf 46734747664404) (lf 2072811) (lf 126457259802696)))) (node (node (node (node (lf 1597603) (lf 123159932829786) (lf 1597603) (lf 1597603)) (lf 3691405347) (lf 999917878962077846) (lf 141304224751809)) (node (lf 1812127763) (lf 103916399665325) (lf 8265136760400524181660) (lf 11274616837)) (node (lf 10805813397) (lf 1630279) (lf 60480052543526) (lf 10201735192)) (node (lf 11342766217) (lf 14027448519) (lf 7584210991) (lf 119858847760436))) (node (node (node (lf 1122439) (lf 16644915306) (lf 1122439) (lf 1122439)) (lf 103366241058964) (lf 136904298930377) (lf 3326211)) (node (lf 117110136283283) (lf 4228341791) (lf 123710025195679) (lf 14630469637)) (node (lf 1318945) (lf 7896134315035445444742) (lf 136905372803273) (lf 14630469649)) (node (lf 1417261) (lf 101553901283135817486237712) (lf 1076488969238724782) (lf 131953610063926))) (node (node (lf 1417373) (lf 16711606441) (lf 1810525) (lf 3277083)) (node (lf 118209782161559) (lf 12953575601) (lf 141302345490653) (lf 1105937)) (node (lf 1351717) (lf 7969930299079227113608) (lf 486447590205374506) (lf 102264782405656)) (node (lf 4228243499) (lf 6107619411) (lf 9445818464107209818288) (lf 14362869846))) (node (node (lf 1433759) (lf 279256166205636634) (lf 105180088500219139439820828) (lf 3342673)) (node (lf 10404368998033204142098) (lf 1613893) (lf 811075) (lf 14362001415)) (node (lf 56628540137507) (lf 7315529805) (lf 8389501005) (lf 109962437656616)) (node (lf 11215841098488869093392) (lf 121510330671253) (lf 1925307) (lf 138551887888456))))) (node (node (node (node (node (lf 286727) (lf 128657088397396) (lf 286727) (lf 286727)) (lf 106114751766697) (lf 120960574849172) (lf 8389492828)) (node (lf 139273) (lf 33539064504365) (lf 123709890977949) (lf 3252619)) (node (lf 1946378261) (lf 5167980613) (lf 7315677253) (lf 15033491552)) (node (lf 127005338427555) (lf 13758980293) (lf 139104396091597) (lf 126455112319016))) (node (node (node (lf 303109) (lf 138553095848026) (lf 303109) (lf 303109)) (lf 33538661834789) (lf 123709622509769) (lf 141303956250817)) (node (lf 10403111059) (lf 139101174472877) (lf 53332690034775) (lf 12214902838)) (node (lf 2214846487) (lf 56630687899719) (lf 130857454854342) (lf 12215001142)) (node (lf 58827831894059) (lf 16040714439) (lf 7449927759) (lf 16644472884))) (node (node (lf 79791760605864921497911300) (lf 34088551759894) (lf 51133398278219) (lf 3260685)) (node (lf 7822122132367603810436) (lf 106115691405471) (lf 1008928926708973774) (lf 15436128358)) (node (lf 123708011454621) (lf 43985364631620) (lf 1117024664621465768) (lf 15704342545)) (node (lf 7315234853) (lf 123709085556937) (lf 62129655382064) (lf 116560715481146))) (node (node (lf 385041) (lf 16711590057) (lf 68725718605909) (lf 3244331)) (node (lf 6715326495144419672198) (lf 141300197728433) (lf 123710025113761) (lf 11275395112)) (node (lf 3557105701) (lf 58829174300739) (lf 68727060930667) (lf 119856968712216)) (node (lf 16040468655) (lf 1744981) (lf 679987) (lf 16107700336)))) (node (node (node (node (lf 1335429) (lf 119861129461846) (lf 1335429) (lf 1335429)) (lf 7084346957107568115856) (lf 47834259308566) (lf 17249050845)) (node (lf 1187977) (lf 68723570860061) (lf 123709890928845) (lf 1089543)) (node (lf 6241394717) (lf 117111747289283) (lf 7248560196) (lf 16107044871)) (node (lf 8486285992611741450374) (lf 14832738501) (lf 1080994218401956012) (lf 138549740404776))) (node (node (node (lf 1351813) (lf 16644833376) (lf 1351813) (lf 1351813)) (lf 32988906012692) (lf 119311441666201) (lf 1157563658807279808)) (node (lf 46732801122323) (lf 9298023808194401697964) (lf 53332690001951) (lf 1572997)) (node (lf 10805829783) (lf 98531217785703672605851654) (lf 130857387475110) (lf 1573009)) (node (lf 102815948431523) (lf 53331750412361) (lf 132507192058031) (lf 109963377180726))) (node (node (lf 368657) (lf 12953510069) (lf 423388948615282714) (lf 3211535)) (node (lf 30238650343447) (lf 864796144299327662) (lf 1004422578034032798) (lf 16107217008)) (node (lf 1335331) (lf 43985364615176) (lf 1925227) (lf 2031633)) (node (lf 12685025453) (lf 8855378520966094717072) (lf 141303419363505) (lf 126456320278586))) (node (node (lf 9961593105864873607174) (lf 16711688345) (lf 53332555767885) (lf 3309885)) (node (lf 17593863946248) (lf 1597507) (lf 8302034753247350751392) (lf 12482723847)) (node (lf 810740302977712260) (lf 12175328513094859710530) (lf 68726792478797) (lf 131951596797976)) (node (lf 12819226791) (lf 51132995510293) (lf 17249018073) (lf 117661166649416)))) (node (node (node (node (lf 1597575) (lf 131955757547606) (lf 1597575) (lf 1597575)) (lf 3557187619) (lf 122060287959238) (lf 1153060608667254972)) (node (lf 1812111379) (lf 106115557187765) (lf 139103322218653) (lf 1187973)) (node (lf 10805813403) (lf 954873085387358340) (lf 7248314404) (lf 16912449543)) (node (lf 22542538801160) (lf 5302214727) (lf 7584211051) (lf 109963242962996))) (node (node (node (lf 188423) (lf 16644882534) (lf 188423) (lf 188423)) (lf 12685058213) (lf 123709622493337) (lf 3219847)) (node (lf 46732801187861) (lf 1564735) (lf 6376054863) (lf 14228168788)) (node (lf 14966579351) (lf 127008023060679) (lf 136904835915977) (lf 14228267092)) (node (lf 837765199746654370) (lf 62127843418185) (lf 1080995317913796782) (lf 123157516910646))) (node (node (lf 1679505) (lf 12953510057) (lf 14967087323) (lf 3277077)) (node (lf 47832447049751) (lf 860289795624386718) (lf 53332622835744) (lf 16912523388)) (node (lf 11208532131) (lf 128107668906181) (lf 59930564976683) (lf 92369177608216)) (node (lf 8707709976289488486564) (lf 6107603027) (lf 9445818464107210014928) (lf 138550948364346))) (node (node (lf 1302663) (lf 33539064487979) (lf 68725987057693) (lf 3162443)) (node (lf 50031738740763) (lf 3615931174303144902723) (lf 9445746396616225063072) (lf 13422878792)) (node (lf 30239724216359) (lf 6241755211) (lf 7584194605) (lf 100066832859176)) (node (lf 62125695688749) (lf 414377900465750036) (lf 2072795) (lf 128656283091016)))) (node (node (node (node (lf 873787397950718084) (lf 126458467762266) (lf 873787397950718084) (lf 873787397950718084)) (lf 3691405331) (lf 123709622509781) (lf 141304224686305)) (node (lf 5570256915) (lf 103916399665309) (lf 9298167940976811278492) (lf 11275378728)) (node (lf 12684861589) (lf 43435608825923) (lf 56631426072614) (lf 11274616849)) (node (lf 15637749927) (lf 14966989007) (lf 7449960551) (lf 123157382692916))) (node (node (node (lf 1237127) (lf 138554169589866) (lf 1237127) (lf 1237127)) (lf 1499191) (lf 123709622395033) (lf 3227913)) (node (lf 117108525703317) (lf 4228309039) (lf 123710025162959) (lf 14630821978)) (node (lf 53328528793625) (lf 8486430125394151096454) (lf 136905372803241) (lf 14630920282)) (node (lf 3020251173) (lf 132505178595533) (lf 1974385) (lf 16644489270))) (node (node (lf 1679517) (lf 16711606425) (lf 53332555817045) (lf 3178785)) (node (lf 100615985488019) (lf 12953575585) (lf 123710025212065) (lf 1187975)) (node (lf 2751766563) (lf 8560262138234951729288) (lf 495454789460115498) (lf 12886147096)) (node (lf 4228243495) (lf 5839151171) (lf 9445818464106941382832) (lf 14631305306))) (node (node (lf 1695903) (lf 270248416591036442) (lf 105181121517887267174711324) (lf 3277149)) (node (lf 87421711769747) (lf 4899512387) (lf 811043) (lf 14362402902)) (node (lf 56628540203047) (lf 6241755205) (lf 8389500973) (lf 116559507521576)) (node (lf 11216124826914795126800) (lf 120960776315076) (lf 1794235) (lf 117661971955796))))) (node (node (node (node (node (lf 286739) (lf 131955623329876) (lf 286739) (lf 286739)) (lf 132503030833321) (lf 1761367) (lf 8389492796)) (node (lf 270353) (lf 33539064504349) (lf 121510733455565) (lf 3187075)) (node (lf 4093878299) (lf 5704851525) (lf 7315677221) (lf 15436144742)) (node (lf 127005875298467) (lf 14027432133) (lf 139104396091565) (lf 128654135607336))) (node (node (node (lf 565253) (lf 126458870415456) (lf 565253) (lf 565253)) (lf 33538661834773) (lf 136904298930391) (lf 141303956119745)) (node (lf 1220629) (lf 139101174472861) (lf 6510338139) (lf 12482723845)) (node (lf 2080595991) (lf 56630687883331) (lf 130857454854310) (lf 12482723857)) (node (lf 58827831861283) (lf 16040845519) (lf 7449927727) (lf 138550545711156))) (node (node (lf 6198790635083801870468) (lf 12819292327) (lf 51133398278171) (lf 3293453)) (node (lf 1237015) (lf 106115691372719) (lf 1008928926708973726) (lf 15704342533)) (node (lf 123708011454617) (lf 360328107062231048) (lf 1080992019110232232) (lf 15704662122)) (node (lf 7315365933) (lf 132506252353741) (lf 132507192107217) (lf 117660227125306))) (node (node (lf 253959) (lf 16711590041) (lf 51133398294557) (lf 3309867)) (node (lf 1253401) (lf 141300197728417) (lf 123709890961617) (lf 12080021511)) (node (lf 3557138469) (lf 58829979639883) (lf 8389501035) (lf 123155503644696)) (node (lf 11745452199) (lf 51132995625029) (lf 6577340466) (lf 2031808)))) (node (node (node (node (lf 1597573) (lf 123159664394326) (lf 1597573) (lf 1597573)) (lf 8855301943827497320592) (lf 51682885550102) (lf 16980484317)) (node (lf 1319057) (lf 68723570810925) (lf 139103322218709) (lf 139269)) (node (lf 4093878293) (lf 117111747322053) (lf 7248560164) (lf 16107233392)) (node (lf 8486322024707295297670) (lf 15906480325) (lf 1135037413930401964) (lf 100067638165556))) (node (node (node (lf 1613957) (lf 138553498501216) (lf 1613957) (lf 1613957)) (lf 29140413874196) (lf 136903762043033) (lf 3162371)) (node (lf 29139004497941) (lf 9298023808194401697948) (lf 6510338127) (lf 13422362629)) (node (lf 14966595743) (lf 127007083520195) (lf 136905372803303) (lf 13422362641)) (node (lf 129204227498147) (lf 62127843434569) (lf 131407411994831) (lf 116560447045686))) (node (node (lf 9887797121271134814212) (lf 12282405033) (lf 423388948615217178) (lf 3244303)) (node (lf 47830836387863) (lf 864796144299327646) (lf 1843297) (lf 2031621)) (node (lf 2885984291) (lf 114912455614661) (lf 61030211084363) (lf 2031761)) (node (lf 15906250925) (lf 8855446076609906966672) (lf 141303419347177) (lf 128655343566906))) (node (node (lf 1302673) (lf 16711491737) (lf 68725987057749) (lf 3350935)) (node (lf 10268893333) (lf 5033730115) (lf 9445746397716005191840) (lf 12483354682)) (node (lf 810742502000967812) (lf 981897982156300482) (lf 68726792478765) (lf 16644243480)) (node (lf 16040452263) (lf 50583239802948) (lf 16712016089) (lf 119860189937736)))) (node (node (node (node (lf 1335443) (lf 16644751446) (lf 1335443) (lf 1335443)) (lf 3557187603) (lf 122060287959190) (lf 141304224751857)) (node (lf 3422724115) (lf 106115557187757) (lf 139103053717709) (lf 10200743941)) (node (lf 10537361557) (lf 954875284410613892) (lf 1892455) (lf 16912539772)) (node (lf 26391030824968) (lf 4058707078566841499718) (lf 7584211047) (lf 116560312827956))) (node (node (node (lf 319495) (lf 138553901154406) (lf 319495) (lf 319495)) (lf 12685058197) (lf 136903762026697) (lf 3227907)) (node (lf 83417800140907063963435012) (lf 4228341815) (lf 123710025195735) (lf 14362001413)) (node (lf 14966841503) (lf 127008023044291) (lf 136904835915945) (lf 14362001425)) (node (lf 1053937981860438178) (lf 62128917192781) (lf 1080995317913600174) (lf 126456051843126))) (node (node (lf 1286277) (lf 12953510041) (lf 14967070875) (lf 3162395)) (node (lf 118207768879251) (lf 12953575613) (lf 123710025212121) (lf 139271)) (node (lf 11476983971) (lf 128107668971721) (lf 495455339820105802) (lf 98966247473176)) (node (lf 1433647) (lf 5704933443) (lf 9445818464107210014896) (lf 13423345736))) (node (node (lf 1433735) (lf 32439015923739) (lf 68725718556749) (lf 3244363)) (node (lf 50031738707987) (lf 13356277955) (lf 843875) (lf 14227767303)) (node (lf 56628003282983) (lf 7315497035) (lf 68727060930637) (lf 102265856147496)) (node (lf 62125695688745) (lf 50583239688212) (lf 2072763) (lf 131954818023496)))) (node (node (node (node (lf 1089541) (lf 128657491050586) (lf 1089541) (lf 1089541)) (lf 3959840803) (lf 119311441764553) (lf 141304224686273)) (node (lf 3025491222364862709779) (lf 106115557138605) (lf 9298154428528259072156) (lf 12080021509)) (node (lf 14832345237) (lf 47833655337027) (lf 60480052314150) (lf 11275477032)) (node (lf 15637749925) (lf 16040730831) (lf 61030076833871) (lf 126455917625396))) (node (node (node (lf 1368199) (lf 16644964464) (lf 1368199) (lf 1368199)) (lf 34088551858214) (lf 136904298930329) (lf 3178765)) (node (lf 117110136316053) (lf 4228309023) (lf 123710025162911) (lf 15033171973)) (node (lf 53328528777241) (lf 8486466157489704943750) (lf 132506789159081) (lf 15033171985)) (node (lf 7315234859) (lf 123709085573321) (lf 62129789829200) (lf 138550679928886))) (node (node (lf 1679533) (lf 12953493673) (lf 53332555817037) (lf 3211553)) (node (lf 118208171532435) (lf 17248559295) (lf 123710025179345) (lf 10200743943)) (node (lf 3557072931) (lf 8560262142083443769480) (lf 1071986469458493610) (lf 109961363914776)) (node (lf 11879702699) (lf 5839151123) (lf 9445818463007429755056) (lf 15033958496))) (node (node (lf 1695919) (lf 279255615845777434) (lf 123709890978005) (lf 3342685)) (node (lf 120407194837147) (lf 46734412128323) (lf 7181492323) (lf 14630469639)) (node (lf 127004935774371) (lf 7315497029) (lf 139104396091627) (lf 117659019165736)) (node (lf 106114751783085) (lf 990910679573102740) (lf 138554170359994) (lf 119860995244116))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644735060) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132504104607917) (lf 51682885648454) (lf 8389361724)) (node (lf 401425) (lf 68723570860085) (lf 139103053766869) (lf 3219847)) (node (lf 6241361947) (lf 5704884293) (lf 6644342821) (lf 15704342535)) (node (lf 127005875364007) (lf 14832771277) (lf 1135039063399416012) (lf 131952670539816))) (node (node (node (lf 1122437) (lf 128657893703776) (lf 1122437) (lf 1122437)) (lf 29140480991253) (lf 123709622509721) (lf 141303419248833)) (node (lf 29138736029715) (lf 139100905971885) (lf 53332690001999) (lf 12483338298)) (node (lf 4228112411) (lf 56630687948871) (lf 1071984270166769830) (lf 12483436602)) (node (lf 10994736874783114616866) (lf 8781650092566125297862) (lf 132507192090855) (lf 102266795671606))) (node (node (lf 7379382255801213173892) (lf 12282290327) (lf 50033349713947) (lf 3326221)) (node (lf 30238247673875) (lf 106115691372703) (lf 1008928926708908190) (lf 15704563818)) (node (lf 7084274890716363292816) (lf 40136872591368) (lf 1117020816129196200) (lf 16107044881)) (node (lf 11879686315) (lf 132506252353737) (lf 132507192107185) (lf 119859250413626))) (node (node (lf 385055) (lf 12953395353) (lf 68725718605901) (lf 3211569)) (node (lf 18143619768341) (lf 12953460897) (lf 123709890961569) (lf 12080701492)) (node (lf 99517413499043) (lf 58829979607107) (lf 7315742797) (lf 126454038577176)) (node (lf 12819226795) (lf 51132995624981) (lf 141303956185305) (lf 16913006716)))) (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 3691421747) (lf 423386199232135190) (lf 16980484285)) (node (lf 1450129) (lf 68723570810909) (lf 123709890928797) (lf 1187845)) (node (lf 6241361941) (lf 7822338331541218279556) (lf 6577225764) (lf 2031623)) (node (lf 1384489) (lf 15906611405) (lf 1957999) (lf 102266661453876))) (node (node (node (lf 1105927) (lf 128658296356966) (lf 1105927) (lf 1105927)) (lf 270245118056103956) (lf 123709622493385) (lf 3187075)) (node (lf 46731190542357) (lf 9298023808194401632412) (lf 6510338079) (lf 13422862408)) (node (lf 10671579287) (lf 118211393167559) (lf 132506789404873) (lf 13422960712)) (node (lf 102816082649251) (lf 62128917192783) (lf 131407411994799) (lf 117659958689846))) (node (node (lf 1286289) (lf 12282405017) (lf 414381199000682522) (lf 3260687)) (node (lf 47832447000599) (lf 864796144299262110) (lf 53332622934096) (lf 2031749)) (node (lf 6644129827) (lf 128106595147973) (lf 61030211084331) (lf 16912449553)) (node (lf 15906218149) (lf 8855446076609772716176) (lf 132507057856721) (lf 131953878499386))) (node (node (lf 1433745) (lf 864791196094234776) (lf 53332555767837) (lf 3211591)) (node (lf 10805780629) (lf 5570601027) (lf 9445746397716005126304) (lf 1572871)) (node (lf 1368103) (lf 1053955576194228418) (lf 8389533805) (lf 138548666662936)) (node (lf 16040583343) (lf 50583239802900) (lf 140754200363224) (lf 123158724870216)))) (node (node (node (node (lf 1597587) (lf 138552827412566) (lf 1597587) (lf 1597587)) (lf 3959873587) (lf 118761685827734) (lf 141304224751841)) (node (lf 5570207763) (lf 106115557187741) (lf 139103053717661) (lf 10201636888)) (node (lf 12684861595) (lf 954875284611965060) (lf 60480052543558) (lf 10200743953)) (node (lf 11342766245) (lf 14027448523) (lf 7584211023) (lf 117659824472116))) (node (node (node (lf 581639) (lf 131957099724906) (lf 581639) (lf 581639)) (lf 12148056213) (lf 136903762026649) (lf 3260675)) (node (lf 83418980732527781374738436) (lf 4228341807) (lf 123710025195727) (lf 14362386518)) (node (lf 8191210140627843104918) (lf 127008023109831) (lf 128108608430249) (lf 14362484822)) (node (lf 1053944579064422562) (lf 62128917192777) (lf 1080995317645164718) (lf 128655075131446))) (node (node (lf 1679493) (lf 16711688375) (lf 999920078253801626) (lf 3244315)) (node (lf 118208171548823) (lf 141300197744829) (lf 123710025212113) (lf 1187847)) (node (lf 93469629776035) (lf 8560262142083443769540) (lf 495455339820105770) (lf 100065759117336)) (node (lf 3288719399) (lf 5704933395) (lf 8892402629997261095088) (lf 14228652116))) (node (node (lf 1695879) (lf 279256166205636650) (lf 68725718556701) (lf 3342667)) (node (lf 10404224882845128286226) (lf 13624713411) (lf 876643) (lf 14228185172)) (node (lf 56628540153895) (lf 6241787981) (lf 68727060930605) (lf 12886278184)) (node (lf 62125695672361) (lf 121510599237829) (lf 1925339) (lf 16644636744)))) (node (node (node (node (lf 73733) (lf 131956025983066) (lf 73733) (lf 73733)) (lf 3959840787) (lf 136903762043093) (lf 141304224555201)) (node (lf 10134659219) (lf 106115557138589) (lf 9298167940976408625308) (lf 12080685108)) (node (lf 14832607389) (lf 47834058006599) (lf 131407277777095) (lf 12080021521)) (node (lf 8560081976655523119240) (lf 16040714443) (lf 7449960527) (lf 128654940913716))) (node (node (node (lf 1630343) (lf 138554572243056) (lf 1630343) (lf 1630343)) (lf 34088551858198) (lf 9150562459341049888920) (lf 3195149)) (node (lf 117110136348821) (lf 106115691405495) (lf 122610245099727) (lf 15033475168)) (node (lf 10625473221738958618640) (lf 1646665) (lf 136904835670185) (lf 15033573472)) (node (lf 7315267629) (lf 132505178595529) (lf 62129789829168) (lf 12886425658))) (node (node (lf 918828892453732484) (lf 12953493657) (lf 68725987057755) (lf 3277089)) (node (lf 118209782145171) (lf 12953559217) (lf 123710025179297) (lf 10201653272)) (node (lf 29140078370853) (lf 8560262142083443753096) (lf 1941613) (lf 116558433779736)) (node (lf 11879702695) (lf 6107586627) (lf 811091) (lf 15436611686))) (node (node (lf 927837191354318982) (lf 855787295844155546) (lf 123709890977997) (lf 3318163)) (node (lf 837756402579759250) (lf 5704818755) (lf 6913024067) (lf 14630838362)) (node (lf 127005338443943) (lf 7315628109) (lf 132507057873101) (lf 119858042454056)) (node (lf 132503030849705) (lf 120960776315028) (lf 2072701) (lf 123159530176596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x192a421c64b00d5 0x1c03586310d0e 0x211e0bc817b108b 0x18f2424c3330825) (w 0x212e026862d0d0a 0x18b4003484d800e 0x213e2c885188c5b 0x134319c6330c7d)) (q (w 0x212a429c64b10a3 0x8f2425c00702ca 0x33c11f485582ee 0x2166052822c90af) (w 0x216e3b280b10f35 0x217606980d1108d 0x1fa42fc4f70ab5 0x15942aa486183de))) (q (q (w 0x14d4294486389ee 0xe8c430486582fa 0x219e20f841490c3 0x1432434c3d30bc9) (w 0xc14287486b89ea 0x844143822890db 0xccc299852890df 0x21ce31085ee90e3)) (q (w 0x107420b48758a5a 0x21e61e983f090ef 0x21da43dc3330a51 0x95c354487d8666) (w 0x8c010822c90ff 0x220e43f86a09103 0x181a442c4f50a1d 0xa8c02f488788be)))) (q (q (q (w 0x1ae42f986d09113 0x222e1fa845b08da 0x21e6012802110f1 0x1094446c6250bdd) (w 0x22460c98698911f 0x1a62449c3d107e1 0x2256360853f02ee 0x225232ac6850ca9)) (q (w 0xfea44ac16f10e2 0x14e42f74897861a 0x5dc13486989133 0x226e43b83330d82) (w 0x17ba44ec58500bd 0x105244ac429112a 0x14fc448489f896a 0x17ba448c023003e))) (q (q (w 0x7ac03f48a18a5a 0x229619985229147 0x229e27a85950a31 0x145a454c4f50a35) (w 0x22b62ca88ab89ea 0x2272441c0cf1105 0x8c442489d8b06 0x226c28e4885804a)) (q (w 0x14762ca82570d42 0xfd244dc56f0c05 0x22c635888af88da 0xc64199851d0d81) (w 0xedc1a2451d882e 0x105c18c851d0d5a 0x189435e8025003e 0x1b4445886230d92))))) (q (q (q (q (w 0x1aa431286190d7a 0x1ad406280250042 0x186445786d0868b 0x107c35e86b10d52) (w 0x940108345084a 0xbd419d43458d6a 0x224444a86a08a3b 0x7c1a386ad10fe)) (q (w 0x17bc20b8319004a 0xd161a286b5018a 0x1ac401280211115 0xd14212841f0d7a) (w 0x221436043458d6a 0x1b3444183448d43 0x21fe2b78604868b 0x13f4441c3230a2d))) (q (q (w 0x1a8629686a09117 0x224619184a9080d 0xd1434a826b0d51 0x16a429143458d9a) (w 0x22be1998416912b 0x148a458c5df10d9 0x10ec27848b38662 0x17cc2528820916b)) (q (w 0x22e61c58314916f 0x148c29485ab0311 0xc3a45dc019066a 0x124c2c6430f8716) (w 0x225245ec38f00be 0x60c2924895866e 0xa9444448bf8b56 0x20cc2d38838854b)))) (q (q (q (w 0xaaa444c4f509ee 0xc52155c2ad00b2 0x19ca156c2f70706 0x58c11646738d0a) (w 0x2132461c0b11183 0x3c407a836706c2 0x6840d2844b0892 0x231e182850a918b)) (q (w 0x1d22464c0b10455 0x159430148cb8bba 0x233e1918406919b 0x2346159828105d1) (w 0xfba316c62f0c59 0x234e1e8862f8162 0x146231ec63d0099 0x2c444948d58b36))) (q (q (w 0x2366056822a91af 0x90246dc5b90bb1 0x33c20548dd819e 0x214e429806a91bf) (w 0x142a318c6870c61 0x238e27b88e18ac2 0x1caa472c2690e55 0x85c2f248e784c2)) (q (w 0x23ae2b2860491d3 0x23c2af85611195 0x5dc28d48cb8122 0x23b630d86128a37) (w 0x132a477c46d0c05 0xc0c28548f18be6 0x23d61db85bc91e7 0x8fa47bc1910b7d)))))) (q (q (q (q (q (w 0x58c39048f9842e 0x1d3413482610e3a 0x166c28b48fb8e56 0x23fe27b850c91fb) (w 0x14aa480c61f0e55 0x4ec2694903830a 0x241e1e883ee920b 0x17ac2f688cb0a19)) (q (w 0x17ae47d874509ee 0x232e27b85610a19 0x143247dc3d107d9 0xc141f649098aca) (w 0x243606784089217 0x243e17c831906b1 0x1c403684530995 0x24461e888ce8997))) (q (q (w 0x1272489c1770e39 0x14c027849f096a 0x58c28949158996 0xc141308721122f) (w 0x58c11449198e56 0x15842f887449237 0x1cbc3a4871d1232 0x17bc299852d0a6a)) (q (w 0xfcc48785169233 0x22c12d87190162 0x1792487c5950122 0x243c391891d841e) (w 0x1d0427a85bb0a8a 0x21b4397490f831e 0x58c48787490a72 0x1c72487c74109ea)))) (q (q (q (w 0x239c390890f11ca 0xf4c3a685ef1232 0x135426c84b50e76 0x2454265873308b2) (w 0x23961db84ce89ab 0x13d4487c1770a31 0x246629f871d122b 0xd7248fc0b10459)) (q (w 0x248619985330852 0x142a491c0910116 0x14b42ed49258abe 0x249e048808f0c2a) (w 0x13c26a84530931 0x58c43544d580a6 0x29417c84009253 0x27c18884009257))) (q (q (w 0x14c34980e3002e 0x145a349c06d0db6 0x131a496c59109fa 0x1c40368487091a) (w 0x114c263492f89aa 0x24ce12b872a9263 0x1d32498c4d91261 0x1b449849339266)) (q (w 0x27c071493180e2 0x24d603686db01da 0x24de29c889b0e91 0x24dc349826b0e55) (w 0x146a349c41f0bde 0x14b438e874109ea 0x180c2b787490a76 0x17bc34984170632))))) (q (q (q (q (w 0x11643a68723083e 0x24cc497875109aa 0x181a265c4cb1262 0x56428744d5850e) (w 0x24be15a88f88d27 0x193c340865f027d 0x23943a4464f80d6 0x169c2f549318946)) (q (w 0x233c3a04927924e 0xf642518931124e 0x10d420f872f0e6e 0x126c39f84590e9a) (w 0x1cec02780530932 0x1936326806a924f 0x17aa498c3231155 0x1d34218849d0be2))) (q (q (w 0x249e493804f00a6 0x1492499c5930b79 0x1894395493782fa 0x126c27889398e9a) (w 0x244046804f00a6 0x182c49dc9270996 0x24fe27a85e4927b 0x1bc03888a111b5)) (q (w 0x1cda46dc091011e 0xc64462841307b2 0x20434788ad0aae 0x164c2b084f70dae) (w 0x14cc47a872e8103 0x15842c980810e82 0x1c9c3a288db0e92 0x17d42f8860d0bde)))) (q (q (q (w 0x1cec2658459094a 0x24ec246873f124e 0xc2419e4081927a 0x1b6c038835d06be) (w 0x1d3219ec0910116 0x182c27840818102 0x249c0408499093a 0x244046804f00a6)) (q (w 0xc141fa40818996 0x12762b785bc8933 0x1d32306c41d1091 0x188c450468f91ce) (w 0x17ec26a87268daf 0x20422c868f0e42 0x1a3e04085f30ea2 0x22b236dc4590c05))) (q (q (w 0x242c39747278646 0x231617c850a8e8b 0x8a246dc5390679 0xb420148e78422) (w 0xbdc1b749278052 0x1926342864886df 0x24ee27a84f7105d 0x1e9a49ec41f07fd)) (q (w 0x22624a0c211041e 0xf4c48549438852 0x1f0c3e087c7128b 0xa40168400928f) (w 0x252e1e983ec9293 0x133a451c03d1145 0x13d446343418682 0xe261c483c8929b))))))) (q (q (q (q (q (q (w 0x253e248849300bd 0x254624b849500bd 0xb2e16680790595 0xb3602d80590b15) (w 0x162e10b82b504f1 0x16224a9c5f11005 0x14622c3c58700ba 0xf1c2ed458989ea)) (q (w 0xf643fe49558c4e 0x2566067875e92af 0x200a4adc45f0c05 0x18cc333495d8ac2) (w 0x7e60fc8633809a 0x2372318c631000d 0x117c3fe4667841e 0x25862b1860492bf))) (q (q (w 0x258e25883d9080d 0x1916026867f0c89 0x8aa087c10f0455 0x13233fc0ad051e) (w 0x180c147828d08e2 0xa3c30349658c0a 0x1924035496788e6 0x25a613488068c93)) (q (w 0x16062bf858100bd 0x25942b6856b0099 0x1ac32586870c7e 0xd5a035c9670b3e) (w 0x14a21abc3330846 0xe742ee463f85ea 0x174158464b8baa 0x71e0e3820c8563)))) (q (q (q (w 0xdba156c02d0559 0xac0b5436f8706 0x5a6015816882d7 0xc5a0b6c02b02d9) (w 0xb41884317805a 0xc5601683148623 0x6320c5c03d0315 0x23c106418d807a)) (q (w 0x62601e8188841b 0x2182071c03b01c5 0x2340a44687807e 0x11e01c80468293) (w 0x51a022c0390089 0x23c1054147811a 0x30e01480c28417 0xf2a060c0290181))) (q (q (w 0x2441e643cb8122 0xf2604883c8879b 0xc4a1e7c091079d 0xfc19d4313805a) (w 0xce601f83388677 0xc3a430c02d1171 0xfc28e402d805a 0xe260488388861f)) (q (w 0x2d20e3c08f038d 0x7c02140b58042 0xee604483b88087 0xca2195c0370655) (w 0x8405b4329806e 0x4fe042813e816f 0x222a0fdc08703f5 0x10d446d451d8b22))))) (q (q (q (q (w 0x211e01a88469117 0x22ea019c03310b9 0x13dc434485d8026 0x18d631a80069173) (w 0x1a31bc637000d 0x190c02640078c72 0x1906320804c8c73 0x1982026c6470099)) (q (w 0x1a0c31d46438d0a 0x18d634186348c77 0x18e231bc6810c6d 0x19b400346398d02) (w 0x136336804c800f 0x6a01dc03b0035 0x1a2400d407780ee 0xbe017801a8c8f))) (q (q (w 0x6a01cc0390035 0xfc00d403d807a 0x1ce039801a807f 0x6a03ac0750035) (w 0x1bfc00d46618db2 0x1a06376801a8cdb 0x6a341c6e30035 0x1b7c00d46858e0a)) (q (w 0x1b66373801a8d13 0x6a36fc6f30035 0x1c4400d46e38e12 0x1bb6381801a8dcf) (w 0x6a379c7150035 0x1bc400d46e98dd2 0x1bde37b801a8de3 0x6a37dc6fb0035)))) (q (q (q (w 0x3c03f401b8e1a 0x46008807e801f 0x10a009c01300fd 0x11a021c0830062) (w 0x9c0224047804e 0x1fe0ee81c6808b 0xba00ec01d0c8d 0x9c01c402f8d16)) (q (w 0xe63488660804f 0x1a020e3c6bb0cd9 0x1a6c34141dd8d4e 0x198636186848c8f) (w 0x1b62336c6970d11 0x1abc36f46818d3e 0x1a1636386e28d07 0x1bb2344c6cf0dcd))) (q (q (w 0x1b4c379468b8d7e 0x1a6e35186e88d23 0x1bda357c6ab0de1 0x1adc37d46b38d66) (w 0x6e365801a8d87 0xfea365c16110d5 0x58c43746d38622 0xfc01e852a8db3)) (q (w 0x1b8e02d80fe8dbf 0x1b9e200811d07f5 0x1ba63b180cf0f61 0x130a376c30d06b1) (w 0x105a261c4c500f6 0x1e409985b70a3e 0x131626183a5098e 0x147e2b78565106d)))))) (q (q (q (q (q (w 0x142a2dbc4f70a15 0x1bce49d86f18aca 0x1ea237bc5910aa9 0x117c40e46fb856a) (w 0x13f446a46ff904e 0xfc01d84168e07 0x1c2629785228e0b 0x55a386c1830a55)) (q (w 0x1eda388c1e903da 0x33c20647158aca 0xed41d788529177 0xe6c1d0835c875f) (w 0x100417a841691ab 0x259610b823c91b7 0x202a45bc8b71055 0x20324b5c4a50952))) (q (q (w 0x25ae4b588190962 0x4fa4b6c3d90811 0x2c431680f30cb6 0x112c26880930206) (w 0x17941f784f909f6 0x25be141884c8cb7 0xdac4b8c6350ce9 0x25d627a880092e7)) (q (w 0x11ac4bbc30707d9 0xa0c316863d12f3 0x13e427d80b30156 0x8442f2822d11ce) (w 0x1ce437e86b912f7 0x20724bec3d102c6 0x260627b897f8be2 0x20643bf897d1015)))) (q (q (q (w 0x1cd435a897a92fb 0x58c1e9880d0df2 0xcac00386709307 0x101c003c0370726) (w 0x13e427d83050156 0xfb4483844909ea 0xf4c10885e510f2 0x18e432f432b88b6)) (q (w 0x17c4413465f827e 0x8442f284f70ce3 0x260c195882d130b 0x1dda195c3d312d6) (w 0x25ea4c1c77304ae 0x116c2f283ed0a0e 0x1e0438d86990dc2 0x8444be83d30656))) (q (q (w 0xc0c1ba85128657 0x25f61c9800706d6 0xf642f284f712a5 0xcac3fd88090ffa) (w 0x95c3c8432b8422 0x1a4c4c78d130f 0x1b2a4c5c4f509f6 0x19d4320836b0ad2)) (q (w 0x179410e8635000e 0x3d420383931316 0xc1418382ff01e2 0xf4c1f6844b0892) (w 0x1c7c3cc879708b6 0x1dc43cd869d0dca 0x1e4b5832b0f2a 0x3dc10986350cad))))) (q (q (q (q (w 0x10244c581250bca 0xbfc05980ab080e 0x241c2258449067e 0x116c1e9894707da) (w 0x1bac3c787c70f8a 0x1c3e487c30d4a 0x8442f2400792d6 0x3c00881c681ef)) (q (w 0x1e6a195c73b0026 0x24ea1b5c82d130a 0x21426946eb8be2 0x14cc2f7473b8112) (w 0x1f824c2c435128f 0x17c43db498b8be2 0x263e12b87bc931b 0x17c43b449918fce))) (q (q (w 0x264c486898c9327 0x262c27b825704d6 0x239a4c6c4f707b2 0x1dbc20480c912de) (w 0x1d3c36887e704d6 0x13e427d898d0e26 0x1174230816307b2 0x32610883d90bca)) (q (w 0xd1407a897112f9 0x10242258449006e 0x13e427a83d9080e 0x3242f284f709f6) (w 0xde10883d902c6 0x13dc064c5f10f09 0x84401b878b0bca 0x3d4426403787b2)))) (q (q (q (w 0x25be2f8879e868b 0xad44c4497189ee 0x262610b898892fb 0xdc3d289710bca) (w 0x9ac3b7403787b2 0xf6401b836a92e3 0x75c31981fa806f 0xdae12b87da83f7)) (q (w 0xa1405b86370ca5 0x239c1168171019e 0x1ec415a823d047e 0x17941ed83dd06d6) (w 0x8442f8881d09ee 0x1dfc3cc882302c6 0xf8c01b86b90dfa 0x64c0fd8194806f))) (q (q (w 0x18ce12b87d883f7 0x117405b80e709a1 0x18d431686410ca2 0x8b40b882850506) (w 0xad411e823f11ce 0xf841ef86330f5e 0x17c440884f70bca 0x1e5c40681630422)) (q (w 0x1ad439a86f91016 0x25ac01b88170efa 0x13dc2f2403787c6 0x18ce2f88838816f) (w 0xf642f2463789ee 0x214a35ac2110ca3 0x208215bc2b9056e 0x20543d186370d6a)))))))) (q (q (q (q (q (q (q (w 0x9c400380371082 0xde2f8882e800f 0x179231bc3a30671 0xad411f46b589fa) (w 0x1be60bb89648d73 0x264e3de898d856a 0x2656058845b07dd 0x1eaa339c6730c79)) (q (w 0x1ea24cbc7d504ae 0x266e3ab899984d6 0x8a24cec1770e05 0x131a0afc28302be) (w 0x21f445283a50266 0xec4267499f8c1a 0x17924d0c45d0763 0x269628089a387be))) (q (q (w 0x36621080d90829 0x24ae287892b0459 0x52417449a782c6 0x6dc03c82c51353) (w 0x5ac0b881d30f76 0x81c0a581a502a2 0x190424b89510c6a 0x1d2c3f2883d0c26)) (q (w 0xa14367874d0e1e 0x239c20f84210502 0x152c10882711256 0x14342b485670abe) (w 0x58c27b850f004a 0x143c177822d012e 0x232c27b82110bca 0x107c2f7409782c6)))) (q (q (q (w 0x26ae20f892a82a3 0x20d44c9c2571325 0x20fc420841f1142 0x25c3f381631196) (w 0x1ae44c14097800e 0x145c18c8417018a 0x107c27b82110b36 0x24ce1db89329307)) (q (w 0x1de43c389ad8ac2 0x260c3c189471142 0x1c04b8789083e 0x25c064878a812f) (w 0x58c10889aa8193 0x21024c1c63309ea 0x260e4c689831322 0x14ac03e82470311))) (q (q (w 0x104c09984c5098e 0xc4400c82f511b6 0x29449e8401092a 0x251c450841f045a) (w 0x58c108841f02a2 0x24f201bc633006e 0xedc267845910b2 0x251c45087f9107e)) (q (w 0xdc4208835083e 0xde0b182111306 0xdc252897f1045 0xde00380970192) (w 0x1e4c22c834111f9 0x14b44a183fb0f3a 0x232c28787a105f2 0x25e0a8841f09ee))))) (q (q (q (q (w 0xe543c983b70f41 0xccc45083650b3e 0x105c3ce864d0632 0x31c0bb81730c6a) (w 0x25944d280c50196 0x1e3410b82b5047e 0x1e4413582570eaa 0x1a7420f809702b6)) (q (w 0x25e252871f0dca 0x1e8a064c3e10c69 0x1e644b78771012e 0xde00380370f4a) (w 0x1e040b184f71255 0x20ac338841f0422 0x1c01b882d0f36 0x25e0588752806f))) (q (q (w 0xf4c3bb826b07de 0x1e243bf877b08b6 0x26342968800848f 0x95c46587ad100a) (w 0xd063eb81630bde 0x239c142828303f5 0x232c286856703f7 0x10a43af87e90082)) (q (w 0x1ac43988341085a 0x84427b85e507a6 0xf4c4a9434182c6 0x1bbc4bd43958bca) (w 0x25ea262c5df0e52 0x131413587170dba 0x8b444089530162 0x8441ca85df0422)))) (q (q (q (w 0x116c485439582c6 0xe52319c3d3098b 0xfa411643418682 0x58c1cac5e50a1e) (w 0x18b21f4c2111302 0x1ff2338c3d507ae 0x196a1a0c34107d2 0xfa61e9845b094a)) (q (w 0x201c366870f1042 0x1f6a1a0c2110682 0x196a358c76304d6 0xf4c36887130422) (w 0x1f9a32dc4a508b6 0x196c41146dd84ae 0x57a1a0c3411012 0xd04123415f8422))) (q (q (w 0x1d92003c037000e 0x8b405887dd04d6 0x1ffc3c081630422 0x148a123c037000e) (w 0x91c41543418b4e 0xe444b94007800e 0x1124267830701ea 0x13e427d84f70896)) (q (w 0x116c1e985e507da 0x262425286e50d3a 0x1e8c3ca879b0f32 0x263a003c037000e) (w 0xde10880e7047e 0x91e026867d08f5 0x1d3c26884d306ee 0xdc4b843778da2)))))) (q (q (q (q (q (w 0xdc15a898e806f 0x8b4142828306ee 0x1f9c0b1821111ce 0x1ae43de40378f16) (w 0x31410887e704ae 0x1284254881710ce 0x11042f98809006e 0xed42de4037800e)) (q (w 0x17dc41d43778ae2 0xd2e020834a876b 0x196e009800f0079 0x210233ec12d05d1) (w 0x1c01b86b98be6 0xa14059822a806f 0xf442f246d18422 0x254e1e884088e2f))) (q (q (w 0x16fc2de81f5075d 0x1cec32f84d092df 0x1a5e135869692e7 0x1d5a4bdc0b10931) (w 0x20424bfc26b04ae 0x164c3f1498189ee 0x10a44a349838fc2 0x269613587689313)) (q (w 0xbf61ea82fd07d9 0x22c618288b107d9 0x6524d5c4f71071 0xfc2041c083010e) (w 0x10ac45749af860a 0x26c62f98006915f 0x26ce3f3826b1081 0x8b20d9c1550365)))) (q (q (q (w 0x26d60b180b10422 0x26c43c589b30ede 0x164c4134037806e 0x17cc41649b19052) (w 0x254a01bc007006e 0xbf431849538952 0x14bc45242fd8c7a 0x1e7c2c987a09367)) (q (w 0x26e627b879e936f 0x1c01b85f30f49 0x192417e8842800f 0xbf623684d4806f) (w 0x1e024ddc4b3080d 0x1c17e89bd8db2 0x27064d287e0937f 0x134a2a8c551034d))) (q (q (w 0x166c41949c38756 0x271e10385dc938b 0xec24e4c6d9000d 0x95c3c443b188e2) (w 0xad44e487730eee 0x273600886889397 0x3e44758067034d 0x191431c86650cb2)) (q (w 0x6ec0a6809308e2 0x8ac26a827904ee 0x844143896711ce 0x191a049c6990e36) (w 0x1b6404949cf8022 0x24e22080071396 0x11e623c86390cf5 0xad43d982571055))))) (q (q (q (q (w 0x41c13c49cb8fba 0x18141bf815f08f2 0x1af4108828709aa 0x24c3c089cb0e7a) (w 0x24e4df8441000e 0x1af61d5831f0691 0x266092809901f1 0x1dfc092c45f09a9)) (q (w 0x24c00389c90f02 0x257e236895e8127 0x1e424dfc9650f19 0xda4e4c75504d6) (w 0x2594063817102e6 0x261c3c68217047e 0x1b9434e84af095a 0xa2c144897d0e3e))) (q (q (w 0x1e8c4e4846d0c0e 0x1a0201bc79b0ee2 0x1c8400780130022 0x5c433883ee8e43) (w 0x85c11f896501ce 0xde431e89870f1a 0x272401b84d1099e 0x181c30182890516)) (q (w 0x11b438f86e50d3a 0x1e6c3b887a312fa 0x39e1c083c8806f 0xa241bcc57b0c09) (w 0x272e04987a292fb 0x1b2a4e8c2570f19 0x226c3d046cb8af6 0x25940bb879d1142)))) (q (q (q (w 0x107c12b878d056a 0xad44e849d38f22 0x275e10b885693ab 0x1e5c4ea82570f1a) (w 0x274e3c889c913a6 0xa2430281bd04ed 0x167c1b1855493b3 0x210c30081a70a02)) (q (w 0x5cc13c827d0c5a 0x32c063809902e2 0x190c4e4823f12ca 0x2764428863d0caa) (w 0x261c3c68217056a 0x272c4e9847108e6 0x1a743cd87710882 0xdc3ca871f0dca))) (q (q (w 0x1e8a04cc093000e 0x2643cc845f13a6 0x1dc43cd80370f2a 0x1f92003c0070126) (w 0x29446040378c3a 0x84414288d88127 0x5ce0d3827c8133 0x43e1088285021d)) (q (w 0xd8e08a80a10181 0xc401a81630325 0xd60c3852a8063 0x112a280c041068d) (w 0xad442b465581e2 0x91e1bf824691b3 0xedc472810b09a5 0x116404984028217))))))) (q (q (q (q (q (q (w 0xedc1a584cf05f2 0x58c4658838930f 0x118432a49c98be2 0x1e244e4883c8cab) (w 0xde4208007006e 0xde01b86d90f11 0x272e12b86190f79 0xc424e9c5f30fcd)) (q (w 0x25ba4ecc2f5069e 0x844440810f048e 0x272c3f3415f82be 0x1c01b82b50be6) (w 0x20fc2c983b4848f 0x1fe40af88e4876b 0x20d4433887d0942 0x33c0658177102e))) (q (q (w 0x1ef411f823d018a 0xf8c10883b504ae 0x20fc3a787130882 0x17cc3f3862312e2) (w 0x57e01b8007048e 0x262a123c13b10a5 0xed63f181631196 0x1c01b86150c32)) (q (w 0x1d3e2b087e08e27 0x33c41a887d102d 0xad411f898d018a 0x1fe24b7c2111396) (w 0x1294108896f130e 0x1c4b88623107e 0x57c3898823006e 0x21220afc7130fce)))) (q (q (q (w 0x1bbc1f447138852 0x8443eb87db0d52 0x101a1f4c6190be6 0x26d44b8496f87a2) (w 0x57c1f488090fce 0x1dda0afc037000e 0x1c0af878b0c32 0x95c3dc415f806e)) (q (w 0x21fe143887e87d3 0x57a1d7c089075d 0x15dc2df49718db2 0xf6c20341f783ee) (w 0x168c1908516930f 0x262e22c84d48643 0x21fc3c386230eed 0x25c40af8037000e))) (q (q (w 0x25c630c87dc82bf 0x20b20a7c14f0aa1 0x1c01b8971137a 0x121c1ff403782be) (w 0x154620e83fa82bf 0x261a4b8c0a50805 0x18ec320431d863a 0x261e01b87a28c77)) (q (w 0x26d617b83830621 0x1e944c386190f21 0x26fa4e5c037000e 0x14940b789bf84ae) (w 0x163c2ca879d0a66 0x15bc47b886a93b7 0x27763ce88f7914e 0x5bc06788710f2d))))) (q (q (q (q (w 0x9ac4df823f0eaa 0x95c3c689dd042e 0x26fe3c989d513b6 0xa242bbc5770c09) (w 0x117c2fb879893ab 0x11cc12349db91ca 0xedc47283b109a6 0x164c4ed879e93bb)) (q (w 0x12743d0879b137e 0x1e6c3b889bf076e 0x18ac01b87a1130e 0x127600389cb0bfe) (w 0xc6419988ad0f39 0x181a456c4290826 0x180a239c4730516 0x11cc31e84710aea))) (q (q (w 0x17024dfc64913aa 0xedc4df859903ea 0x12a43cb88ad0f26 0x127425084af095a) (w 0x1a743cd87710f42 0x272c01b871f0dca 0x177c203449d930e 0x1e42456c3230a2e)) (q (w 0xdc4c3849d0c46 0x108c4244007800e 0x21261ec80b6893b 0x19e24c3c2f911c5) (w 0x12341ff49bf809a 0x1aee2f986ba9397 0x276e046809109e1 0x272641e89c91081)))) (q (q (q (w 0x23404884cb09e5 0x58c04144cb93b6 0x276e18288e28107 0x21e04480870b81) (w 0xfa2044c9c90f11 0x10e44a38831131a 0xc0c28743e98c4a 0x1040b184f703f6)) (q (w 0x17c441b826b0ed6 0x1b243a383e90fea 0xc1444941fb907e 0x58c46543e98162) (w 0x2c44e588029127 0x26940b1822d014a 0x232e2f882111126 0x224c3b488c31005))) (q (q (w 0x17c4465843d0862 0x122c18848cb8422 0x205c49e840111b6 0x1dbc05880cf1012) (w 0x8fc05280c504d6 0x263441a8947045a 0x84412b87bd056a 0x1fe24e4c1630c4a)) (q (w 0x1dbc404881707d2 0x10f421884250872 0x1c0fd88cb1392 0xed43f341fb8112) (w 0x11f41ff41fb83f6 0xfa617a8310876b 0x24f4200848b13b1 0x272625887da9197)))))) (q (q (q (q (q (w 0x1dcc067826b0ea5 0x95c3b9823f04ae 0x12344c383fa93bf 0x261c45c877a930f) (w 0x8fc062889f0efe 0x1dcc15a89df0efa 0x17c43c2821104ae 0x1df41e880b6930f)) (q (w 0x261c21884250ef6 0x1ddc10885f10f0a 0x2240fd878b0f0e 0x7ee36c8089800e) (w 0x69a4c3c31f080d 0x1e1a4efc14d0376 0x22604481fb10fe 0x3024f0c2070bb1))) (q (q (w 0xf1427949e3813e 0x25c617c897093cb 0x1f5a4f3c5cf09e5 0xf4c35a49e984ae) (w 0x13dc0b1886c93d7 0xe8418749ed8eba 0x169c29249ef882e 0x27ce10888c893e3)) (q (w 0x27d600880130075 0x213a4fbc30d0aa1 0x76c120484f89fa 0x107c20941db847e) (w 0x75c08881f893f3 0x21c2df81c106f6 0x229c47b86030c0a 0x15bc435850b110a)))) (q (q (q (w 0x1792043c59509ea 0xde20ebc4fb0426 0x57442541f9851a 0x44007868a86f3) (w 0x4b40a3468b8e7e 0x14342f08228825b 0x129e25388ba9097 0xfc2442c3c706b9)) (q (w 0xf4c4ca48a78162 0xa9c154805e91ef 0xd7e29c835e8553 0x163602d80590b19) (w 0xffa47fc16511fd 0xf4448649958836 0x27f62b7801a93f7 0x27fe18382ff1099))) (q (q (w 0x2429d891b0c8d 0x191a500c00d0016 0x14b429a801b1126 0x280e006800b0012) (w 0x13aa502c4311291 0xfc2503c4ef0bce 0x13ec3164a098bbe 0x16ac0c44a0b89f2)) (q (w 0xfb2506c5230a52 0x26ca281c5e50a06 0xfac1164a0f8b4e 0x140e281860287d7) (w 0x8e2259c4b3130d 0xa6014802b0542 0xae31c86690521 0xda2334c0d30811))))) (q (q (q (q (w 0x98434442ed85da 0x261e006800b0012 0x1a0401b82690d9d 0x340058009130e) (w 0xa1c5004a118d4e 0x223c42b86b69403 0x19b410b8a01042e 0x34005800904d6)) (q (w 0x24134864703f6 0x88415a800d0016 0x1adc42b866c9403 0x1a2235bc425087a) (w 0x3400580091402 0x284e23a86029403 0x284450089870d3d 0x1ada34fc6a70d46))) (q (q (w 0x85c006800b0012 0x191a35bc6a7056a 0x280c134866110aa 0x18642f886c70bde) (w 0x2400680290d02 0xad410b86b70016 0xad44eb46b78d4e 0x1a42353c6a70d8f)) (q (w 0x2c006869f0d76 0x107c4a446bb8012 0x1a9c36188f70d66 0x1adc35f86bb0d2e) (w 0x1a4435180290d02 0x24005800d0d3e 0x2c00486888053 0x1a42014c029001a)))) (q (q (q (w 0x32c11f469f8bea 0xa342bb46a7857a 0x245c1bd86028aef 0x62429546b78af2) (w 0x1afe10788c28d77 0x98434082690c8e 0x2c004800d0d9e 0x1a5e36786970d46)) (q (w 0x4e609c81f111a1 0x126a0f8c1770ccd 0x281402a80570bf6 0x1a5c35989270bfe) (w 0x2400680290d9e 0x24014869f0016 0x9ba014c00d0016 0x128c48640558a76))) (q (q (w 0x126e17f863480af 0x1aaa210c4210801 0x118c1f740298052 0x185445044a387a6) (w 0x1a7e23186068d2f 0x1a8e1828a09118d 0x1aae10d83d70bc9 0x832367c14109d5)) (q (w 0x12c420448d183c2 0x23042f0886c924f 0xf6449348c182c6 0x2526043801a924f) (w 0x2b614780ad0461 0x1a22118c4390bdd 0x2401486af04ae 0x2302004c00d0016))))))))) (q (q (q (q (q (q (q (q (w 0x10e44a3400b8162 0xa629c8230801b 0x1a260ae82130459 0x21360b0815b1099) (w 0xbfe18382ff06f1 0x5a21bcc4a9099d 0x19824c3c23904c6 0x275e2c785950dbe)) (q (w 0xba2500c5f505a5 0x244eb4a038232 0x45e08b80fe93af 0x17a502c38d0621) (w 0x24152405f8012 0x2276004889c854b 0x160245ec0091179 0x244a745818012))) (q (q (w 0x25460048950929f 0xfa36fc0090dbd 0x24382403f8012 0xf6004803c8e0b) (w 0xea03bc00900ed 0x24039403b8012 0x1d6004807480e7 0x27d232dc0090cb5)) (q (w 0x2415449f58012 0x22c2f6819e8013 0x46c06042a9811e 0x4c007866c9413) (w 0x144a508c7190022 0x13ca50ac0250046 0x177250bc3c70c4e 0x38a50cc61d0412)))) (q (q (q (w 0x286e306887d0266 0x4400780130d35 0x4244294a1d8e46 0xec426784d10756) (w 0xeae2bc88f28213 0x14c4479c17f0a49 0xf1c21784e8943f 0x4a408980fe9443)) (q (w 0x322089c4570bf6 0x47c02f40c987be 0x107c1fd4a23871e 0xb4c03d85b4944b) (w 0x14142f24a2783de 0x98c13280449453 0x15d4145863c9457 0x17a516c6030c0e))) (q (q (w 0x30a517c2990536 0xb608e802d002e 0x28c63d3899d0f99 0x1752519c5610aa9) (w 0x2f41ff4a358412 0x28e621284ca946f 0x28ee30b80870ea1 0x142a51ec4630c05)) (q (w 0x26fc1dc4a3f8ade 0x29062bc8602937f 0x13420cdc19b0491 0x12040404a438276) (w 0x1b403888f08103 0x244046808109de 0x24043a684cb084a 0x1d0449187448103))))) (q (q (q (q (w 0x28e431087491476 0x12d4195846307a6 0x1a3c3a6842509d6 0x1bc03680710e6e) (w 0x2043a88091011a 0x95c48687228103 0x13bc250872b07a2 0x1c64048808d0d1e)) (q (w 0x2063a680811272 0x23623a830107d9 0x1d32180c4770c0d 0x1d1639584cb0c4a) (w 0x2043a2843d0e99 0x132c218874c8103 0x20649c80810e66 0x18f2265c5f70655))) (q (q (w 0x12b44e147458ae6 0x23c6254896e895b 0x1c8c38e86bf0e31 0x95c134826b0e42) (w 0x1bc036807104c2 0x83c48f49018e56 0x1c6418c88ba9273 0x9ac1ae84a90e46)) (q (w 0x248c299873704ae 0x20439f80910116 0x240439984350e56 0x188c4a1888a8117) (w 0x10d448c833c9117 0xd3c43b433d8e82 0x54449e8a25126a 0x186412b8723067a)))) (q (q (q (w 0x1d2404385950ea2 0x1cac04587411116 0x22e48087330d1e 0xc4419ec0170181) (w 0x24f4512826b04c2 0x222e347804f00a6 0x302369c0170da5 0xffc48cc26b04c2)) (q (w 0x13c02986d38da6 0x1cac48087330d1e 0x83c42b49238116 0x199c1548912926b) (w 0x1d040378723031a 0x640c6c16d04ae 0x1c8406084030622 0x1bc028804f00a6))) (q (q (w 0x1cdc38c80710d1e 0x98421b888b00da 0x2e40c687208553 0x5400b83110806) (w 0x248c21b87190552 0x1c4029888b0e6e 0x1cac037806d00a2 0x22c48087330d1e)) (q (w 0x14b42d385da80a3 0xd22047c091011e 0x17ac0478749076e 0x1cac134871d0082) (w 0x1c64028808b0e5e 0x1ccc040873f086e 0x132c2f5408f9202 0x1d443a488e508be)))))) (q (q (q (q (q (w 0x1c404786190c46 0x1cbc395806f00da 0x20439f84a90116 0x2404399841f0e6e) (w 0x5bc2f685288103 0x1c8c067820f0482 0x1c84040831904ae 0x1cac037806d00e2)) (q (w 0x1cdc21b871900a2 0x9844808733083e 0x13c02986d30e56 0x2404399868f0e56) (w 0xce2027c74d0116 0xc1451f40518032 0x1b6107824080a7 0x24a2037c327094d))) (q (q (w 0xf4448540718ade 0x24f404f88668103 0x23e14386048117 0x302048c2870455) (w 0x54c294418d802a 0xaa615a896482a7 0x228a1a4c0110cb5 0x4436f44a7809e)) (q (w 0x132e027800f0026 0x4c35745eb9166 0x196e0278011001e 0x4400780130cc1) (w 0x7940d94661809e 0x53e0de814e8367 0x287a0dec41b1395 0x13f447e468f8b56)))) (q (q (q (w 0x1b4e27b8a328d5f 0x222042c0850c9d 0x8c17f40898442 0x193e011884c85ff) (w 0x16c62d8807d0b65 0x1bca2d9c56911fd 0x88401b47198a96 0x7ee0c781fa806f)) (q (w 0x10521a4c04f0691 0x7b41a4471d81c2 0x4c00786908e47 0x2062348c04f0022) (w 0x1cae4af87ff08c6 0x27d2397c4f50a15 0x3fa399c04f001e 0x15bc3e740a38146))) (q (q (w 0x1cfe0b187748e6f 0x1f3c3ba80710f95 0x1e3c10b878c80e3 0xd7417a88608e83) (w 0x9ac134804506be 0x14e41e3843909d2 0x13dc378435f809e 0x1d3619186ae8e93)) (q (w 0x104a0c3c1870a49 0x21c3d04751884a 0x222e003878e909b 0x39a451c5df1215) (w 0x15ec4df40e7872e 0xde4183810d064e 0x241c20386030c0e 0x12a448883d111f6))))) (q (q (q (q (w 0xea42e9437988da 0x37403943a98abe 0x23f629e85dc9167 0xece1d983030685) (w 0x51a197c32f0825 0x4bc05148ff8232 0x21ee29b887a8147 0x13c245848f00bd)) (q (w 0x100c21783109203 0x7b40c4491187fe 0x248e13087e69227 0x273a4afc09f01c5) (w 0x23324dfc04f0026 0x13c51749c388da 0x13c41c383ca939f 0x5dc41249f589da))) (q (q (w 0x15944a64a1f8f66 0xe841d28902945f 0x13c00989cc9467 0x28e60e78238939b) (w 0x17a484c4f71211 0x12160278489090a 0x4c008803f0a4d 0x12260278349001e)) (q (w 0x17a51dc1c50055 0x13c343405f809e 0x11e02780468d0f 0xa92022c04f0089) (w 0x13c44e42a5809e 0x22f602788bc913b 0x253a2c0c04f0b01 0x13c4a8494f809e)))) (q (q (q (w 0x4e027801292a3 0x42007c04f001d 0x13c0044011809e 0x28ae0278a2a8013) (w 0x233a027c04f1445 0xd844294a238962 0xa5c14a805e948b 0x6c60d88010852b)) (q (w 0x9ce2f282730aad 0xa5e29286370a51 0x4b6279812d09d1 0x17a31bc6231285) (w 0xa7402f40bb8176 0x14c450c429d853e 0x250e1cc8338853f 0x1b0a293c5370a4d))) (q (q (w 0x1b0e009800f0022 0xcd419b800f007d 0x174c0e6820a9433 0x16ac3994a478bb6) (w 0x7842ec4a498b52 0x13cc25d83ca9497 0x293e19a852a949b 0x21ea528c335007d)) (q (w 0x1b9c06041818302 0x1074197487b8802 0x149e1998526865f 0x10821a2c0f10689) (w 0x117c3d840bd817a 0x22d61e388b48843 0x23ec1f683d31015 0xba412a814891f7))))))) (q (q (q (q (q (q (w 0xe141c584f294a7 0x279631389e494ab 0xfb21a1c3230685 0x238c41d4a5788da) (w 0x147c2894a59907e 0x80e10181d294b7 0x297640a84a91055 0x295e4038a571055)) (q (w 0x297e41883230fe9 0x29864188703106d 0x205c41d851d1069 0x205c254882c94c7) (w 0x204c52f86ae94cb 0x142a52fc831106e 0x29a649d8a678a3e 0x29a43fc8a63107d))) (q (q (w 0x27164e2883894c7 0x2102535c93b0a1d 0x1f82536c8390e32 0xb642ec4a6f8e32) (w 0x1d2442042d985ba 0x58c3c24a719072 0x24ec28787190f3e 0x17dc2f98a6c94e7)) (q (w 0x29d4519845694eb 0x16c07f82d305f2 0xab400a8019062a 0x95c2fd807d00f6) (w 0x1f403d82d3059e 0xd3c2094a758bf6 0xf443e14a7786a6 0x287c3c04a798f8a)))) (q (q (q (w 0x29ee27e8518943f 0x1e5c3cf851d0f25 0x64188451d8f3a 0x29fe5338a5894fb) (w 0xe9451982d914c5 0x115c2fb85f3097e 0x16c1c1838501fe 0x6400a82f90622)) (q (w 0x17ec03e82d3059e 0x1c3e8438380f6 0x2a0e00387d29503 0x3fa28ec51d0f41) (w 0xe7c22b4a85822a 0x28821cfc9031466 0x150c29e8a810c4e 0x240e04387ce8a87))) (q (q (w 0x2a0c510c0070f96 0x94c12b85429467 0x14e451945438496 0x150c25b82531502) (w 0xffc542839f0496 0xb3c03d80150be6 0xd3c03d807d05a6 0x17ec53a838306a6)) (q (w 0x129c0f381568707 0x4c422b439f8022 0x29aa1cfc39f026a 0x189c2ec454382b2) (w 0x2a1e0fd87a294eb 0x147c41d8561107d 0x2a2e49d8a7e9513 0x56441c89091081))))) (q (q (q (q (w 0x296e52d8a58951b 0x296a546c5f31519 0x5642f98a8d0a5a 0xe0c1b782f9073e) (w 0xbe42a1839e94b7 0x17dc52d838306de 0x115c2fb836e8707 0x74a1cfc1350262)) (q (w 0xbd4189454382ce 0x1741574a5b869e 0x44c27542af80b6 0xd441c28316951b) (w 0xc5c00b86e2951f 0x14f45404a918626 0x2a5617c8a6c9527 0x296c0f581ef0a56))) (q (q (w 0x21c41e4a978be6 0x2a6e00387be9533 0x2a3c54ec5e90bb1 0x2a5e54b81ef03c2) (w 0x181254fc2511441 0xbe453f4aa18a3e 0x7bc295893b0be6 0x2a2a53fca5b03d6)) (q (w 0xb6c2794aa385f2 0x29fe54b8a7e85b7 0x210440a83d114ad 0xf4435a4a57900e) (w 0x2845424a97842e 0xb6e16e82da950b 0xb7641c88e11079 0x20aa470c61d0bb1)))) (q (q (q (w 0x201c41c88411386 0x2a4c16e4aa5896e 0x1a141a984f705b6 0x4c007824b0626) (w 0xb4c54782f9154a 0x1f0a16ec135059e 0x95c16e4685800e 0x115c09a82d3059e)) (q (w 0xb7653f82ad0706 0x4c00786e30629 0xb3c16d8a56862b 0x1b8e22a84130262) (w 0x1b8c29c85330b61 0x2a441a98315074e 0xbe416e813108aa 0x29fc5478a5b055a))) (q (q (w 0x5dc42741318be6 0xb7629a86ba855b 0x4c20b5c16b03a5 0xe141e441318bf6) (w 0x179c314431586a2 0x20d21d3c3150bb2 0x29b222ac83b0b36 0x1f419c86bb8a56)) (q (w 0x1aee17a86ba8dc7 0xe9c218841b0dc6 0x7ac0f7807d05f2 0x2a141ff835303c2) (w 0xb621d3c13100f2 0x1aec18842d9862a 0xb642188a75070a 0x7bc03e82f9074e)))))) (q (q (q (q (q (w 0xffc1a981e103d6 0xe9e0988079150a 0x1f442db808f0f3d 0x152412687e70a3e) (w 0xbd419c424d85f2 0xb2c2f6824c8d77 0x23c3d1424d86a6 0x210428f825d0fa2)) (q (w 0xffc2f683530a92 0xd4e1b78457150a 0x932371c6bb0a55 0x2a141ff83a706a6) (w 0x1f403c836f08ae 0x1ec1cf424d8262 0x14b453787e686a7 0xbe418a85d90c52))) (q (q (w 0x29b429786e2873f 0x12d40f5807d05f2 0x784126807d073e 0xe7e1a982cf03de) (w 0x14b41288a730fcd 0xb2c17c839f0a76 0xe9e17c8a70873f 0x1b8e3e780910f41)) (q (w 0x299c00384f70f99 0xe9c12885350fce 0x37c03a4a5785f2 0x296e1a7830910ee) (w 0x1504533c2590a89 0x1f42648a5714b6 0x1aee1a786ba94af 0xbe452c852b14d1)))) (q (q (q (w 0x295c25a807d0d76 0x7bc0f5824d073e 0xd4c1c182cf0596 0x14b4538439f8262) (w 0x4c007870494af 0x295c12b8a6c94b7 0x1d252bc39f05f2 0xd3c1848877013e)) (q (w 0x1f40f782d8869f 0xe7c1a98a5705a6 0x29a654283fe85b3 0x1dba53fc6bb0a55) (w 0x1ef43d28817126a 0x12d453f8a94926b 0x7bc0f5824d05b2 0xd4c52b82d300fa))) (q (q (w 0x98453989349527 0x29fc549853b04d6 0x7bc0f5824d096a 0xb6452b82d300fa) (w 0xe7c1a982b305f2 0x295e534845685b3 0x1cfc3c74a698bda 0x29c2549c00714ff)) (q (w 0x298a54ac2f904ae 0x294420b4aa58a6a 0x28dc1ff895f0172 0x2944549851294a3) (w 0x2a4e20f8a890a6a 0x2a4c553c2690a89 0xb4c03e84c905f2 0x13241d3893d069e))))) (q (q (q (q (w 0xd4c54a82d300fa 0xb6c1a88544869f 0xe9c218852b04d2 0x9341a784b50d76) (w 0xb4c513807d03d6 0xe0c1cf82d9152a 0x4c62f9813106a6 0x93631485d90a81)) (q (w 0x1402098c5fb0261 0xab43c042d38646 0x20a441288270f66 0x1e2c0fd87a485b3) (w 0x28c22b42db8fa6 0x1f4454387888147 0xd462da84ca869f 0xd4e3e58a310ee9))) (q (q (w 0x1e7c3ca8a970f39 0x1f2a1c1c78f0f1a 0x2243e68a790d6a 0xe0c3cb439f9282) (w 0x26743c54383873e 0xe7e41d87bd106a 0x20bc40882d30ed1 0x74a169c7f30f0a)) (q (w 0x2a6441942d785ae 0x17dc09844cb9082 0x14064e782388263 0x1f82314c93b0a15) (w 0x14bc53649cf8aca 0x29b654486029463 0x2a1e22c88411462 0x2a1c29c85331515)))) (q (q (q (w 0xbe4098838b062e 0x2a4e10388e0950f 0x20f2543c5f3150d 0x24ea51fc841147e) (w 0x28c451f4a958a56 0x28c60f581ef152a 0x944155869303a5 0x24ec0f081e7058a)) (q (w 0x98451089348557 0x14cc15582cb04d6 0xc4451885390a7e 0x121424382b305f2) (w 0xe2c4ec83f70826 0xaae0988a8708fa 0x29ac4f0815905ad 0x299a126c541049a))) (q (q (w 0x278216bc2cb153a 0x93416b8a8b0c46 0xc5415583090a56 0x7bc0f581e703c2) (w 0x121423e82f900fa 0xe2c4ec8a87090e 0x222437841e18262 0x29c20f3c8391082)) (q (w 0x4c454382f9090e 0x1f3437987d283d7 0xb2c128824d800e 0x98416a816a8557) (w 0x14ec29682ab040e 0x14ac2a242ab836e 0x1ec2da824504b2 0xb72122c2cf0596)))))))) (q (q (q (q (q (q (q (w 0x9145458257144e 0xbe418880190556 0x2a1c243848508fa 0x784098838b13b2) (w 0x94416541e183d6 0x14fc299824d04c2 0x11f417c81eb03c2 0x7860988a87090e)) (q (w 0x7820f5c1ef1495 0x1e42098c13108a6 0x17dc09841e1850e 0x1f1406787588263) (w 0x47408f8238848b 0x8e412780c2823f 0x1f0c0448794849f 0x1f140f887588557))) (q (q (w 0x1e9c3ba878f0f96 0xb3e25f87328597 0x105a16ac5390621 0x4c2167c9f9059e) (w 0x166c41b41318bf6 0x164c41742d79062 0x1f8216bc2d70b2a 0x11f443043f7919a)) (q (w 0x1a4e0b187a48a83 0x1c64300858b0f99 0x24ec285871507ee 0x13ac0948a568de3) (w 0x13dc28746f388ae 0x1ef2430c7cd14fe 0x205a444c7d3056a 0x28863fc88351106)))) (q (q (q (w 0xe9a513c2b50f59 0x25043a043a78be6 0x105c04f87048e83 0x28c6143827a9283) (w 0xe9a51fc141142d 0x12dc00843a78bee 0x1b7c3868a8d0972 0x1c360ac85128dbf)) (q (w 0x1f8a525c08f0f35 0x1f7c3f38a67810e 0x29c604387b894d7 0x2a1e3e784d50f41) (w 0x1a4433080111291 0x11b44124691801e 0x2a3604f803a9293 0x280a54ac2170f75))) (q (q (w 0x7640d34a038236 0x16f20d3c27b04f2 0x13ba0dfc5c1037e 0x4a625c84570252) (w 0x4be099812f08ad 0x1f4c3e4846d0f85 0x1f34044879e83b3 0x1f3c04487a0952f)) (q (w 0x2a761d0833a9533 0x181c554c1e10f7d 0x8e413280c29557 0x20044a48834955b) (w 0x1c6038878e9293 0x4b2051c0a30829 0x295a557c5e904b6 0x2ac61e5807b0736))))) (q (q (q (q (w 0x12fc4af833b082d 0x2243c844bf8982 0x13a41cb836e9567 0x12d4379436f88ae) (w 0xd8c25f8456872f 0x5dc15a823c897f 0x2243ce87710f1a 0x1ef44448854956b)) (q (w 0x22263a088350f16 0x2ade17c85f71515 0xe9c18985330a72 0x222455a80708627) (w 0x21c52f40718e82 0x17dc3f387df1113 0x163c5398a2094bf 0x4b413082e714ea))) (q (q (w 0xe5c2fb893b01de 0x26d402d838509e6 0x14e429d82d50c42 0xed42a082f9156e) (w 0xb9e1d383130862 0x1b7c03a870d0e21 0x12e41a88a890172 0xed42fb86f3096e)) (q (w 0x16dc54b43518862 0x17dc54485350dbf 0x1aec1a8870d8a5a 0xe143798397096e) (w 0x14cc29689b50622 0xbe42a0843105ce 0xe7a173c3a70626 0xbe42fb835194de)))) (q (q (q (w 0xe9c29f839784a2 0xe9c29f82e71466 0x1dc03986908a83 0x9841d346bb80ea) (w 0xe9c29f8a330a82 0x98c2a2454185ce 0x9b425f8a5e8de7 0x29be2a283ff04b2)) (q (w 0x2a9c537841f14bd 0x26d4188838b0de6 0x15061d383130a82 0xe5a379c25106a1) (w 0xb2a1cbc53b04c2 0x9ac25f82cb800e 0x17b41ff8a9b04ae 0xb544da838b072e))) (q (q (w 0xc4c2a085390a76 0x1f6216ac2e7074e 0x16dc3f042e78952 0x1f721cbca890627) (w 0x9841cb42e785ce 0x17dc1cb44bf8bee 0x14b417c84be872f 0x150654486de897f)) (q (w 0x14b429a84bf0bee 0x17cc1d382f905aa 0x12fe236880285ab 0x20fa36fc5fb05a9) (w 0x1a4c3c54a5f8b26 0x1ee444987728d27 0x6ac0ab4a6f841e 0x29d62c985be8357)))))) (q (q (q (q (q (w 0x176250fca1f0e05 0x1d6a553c39b074a 0x58c3bd4ab793f6 0x23743af4ab98f2a) (w 0x1d243f048dd8f5a 0x23a55dc2f90fce 0x280c48c4abd8aca 0x2afe53986929407)) (q (w 0x15e4083874308f1 0xe7c378871907ee 0x143c0e18abf04a2 0x24ec29d86a10a16) (w 0x13cc2e88a030a5a 0x11041f1843107fe 0x41e31084cd05f2 0x13ca2e8ca73073d))) (q (q (w 0x18840838a8f0bda 0x24640778146820f 0x3be00b83ff0232 0x1a8613082570ba1) (w 0x51c55782650ba1 0x3bc18b805b0d42 0xbe408384e309be 0x12e429d8539002e)) (q (w 0x4c41d385fb0a5a 0x41e2f986df0bee 0x9842fb800706a5 0x28bc3e1414784ae) (w 0x1c3e687c10f96 0xe7e12b8261073e 0x2aec296853b028d 0xe9c2fb81070bf6)))) (q (q (q (w 0x51e0038860820f 0x1da2083c5f3020d 0x1e143cf88030016 0x245c3c244df8fe6) (w 0x16dc3cf44e38b6e 0x174654484e389c6 0xbd400c82dd1545 0x12fe25f88268d43)) (q (w 0x20ec3fc89331059 0x1e2c461876e8de3 0x12e400948619012 0xe942da44b7896e) (w 0x130420f82ce9233 0x1f0449987c8859f 0x2a240038a971532 0x151412b82dc9407))) (q (q (w 0x2a8e1678aa51232 0x151416e82511535 0xb3c5518aa51232 0xbd400c82f90612) (w 0xa0430242cf896e 0x16c02e8169049e 0x296454483171406 0x14cc54f424f85f2)) (q (w 0x6400b86a1049e 0x2a2a127c2f914b2 0xb3c12786a18a6a 0xb3e17c84b71232) (w 0x17a421880ef09e5 0xc2418583cb00f2 0x1502077c2cf00fa 0x9442e844b794a2))))) (q (q (q (q (w 0x107c03c8545096e 0x9b412c80e2896f 0x2946134862a9233 0x107c20b8919096d) (w 0xbe418480ef0992 0x1f417a8019002e 0x1502077c2cf00f2 0x2ab438642cf84c2)) (q (w 0x5a402d82cf055e 0x18a225bc05d0a8a 0xbe418b84b70a6a 0xb3c53544b79512) (w 0xbe425b853f0a66 0x3be0778019002e 0xb3e54486f1107d 0xabe1578aad1535))) (q (q (w 0x1b7c2fb80ef074d 0xffa077c5fb020e 0x9ac13083630bda 0x12de21b8a36820f) (w 0x4bc0c5824906a1 0xbe40838a6900f2 0xbdc00c85fb08ae 0x4a2083c52d0a76)) (q (w 0x21843d241298c42 0x14ec296839e8317 0x5a409482af0a72 0xc5c54780fd00ba) (w 0x14e429d81071522 0x642fd8457002e 0x2ac427540fd85ee 0x95c54d41078862)))) (q (q (q (w 0x1e42da82dd04a2 0x4a62a28a6900f6 0x2a1408b8059130d 0x2a94094405981fe) (w 0xc244fc830b020e 0x5c08982f505f2 0x3f417b80190bf6 0x44c5478a0681ff)) (q (w 0x280c12882dc820f 0x1e42da86a10a8a 0x44e17c8a9100f6 0x28cc02c8079049d) (w 0x44c29f85330b62 0x17ec07e80ff020e 0x17dc2f980ef08ae 0x6417b82f5074e))) (q (q (w 0x16609886df002e 0x79429540ef88a6 0x5dc53040fd83d2 0x3fe3c388310f72) (w 0xc5a083c539062d 0xec20c41138a66 0x9841654117807e 0x932094c25704d6)) (q (w 0x17dc2fd81290de6 0xbe429d89d913f2 0x11f424380ef0716 0x298a094c3a700b2) (w 0x17dc2fd82d50612 0xbe409489d913f2 0x16424380ef0716 0x5dc3d64129874e))))))) (q (q (q (q (q (q (w 0x5dc53d41318ef6 0x1df440788110f5e 0x93e31387e4849b 0x93c02f81e713c1) (w 0xe2c3f28a8f0906 0xbe409485f700b2 0x143c0ac811e83cf 0xbe40f3849f1502)) (q (w 0x14f42fb893b0bf6 0x4a402c838b062e 0x9841c1411f8996 0x17ec2fb8a6b04ae) (w 0x47c53b853f020e 0x4a402c838b062e 0x280a077c5f301de 0x17dc2fd839704c2))) (q (q (w 0x14d4089848708fa 0x3bc1d385330a5a 0x16617c80590716 0x41e41986af1071) (w 0xfea089c28d0c0d 0x3c4e6411f88fa 0x13a417284ea8253 0xa1c108827683cf)) (q (w 0xabe27f8516849f 0xb2e23b84750c79 0x258216ac6fb0f7d 0x58c484427384e6) (w 0xb960a288b485bb 0x4441c9867305d9 0x23ac431837b0382 0xbde46689090e32)))) (q (q (q (w 0xc1e18385790a15 0x3be17c892501dd 0x290208fc42f023d 0xa3c180430988e2) (w 0xc2e1bf850a8603 0xc5e0ba85a50b11 0x150a1a8c00f137d 0xee44824383835a)) (q (w 0xc9c28b43979086 0x19e41cb439f8b46 0x41a1cbc04d10a2 0x166c3a586cd05ee) (w 0x21042fb88331072 0xfc2083c5f30882 0x177c0464227844e 0xc8c45d43a78756))) (q (q (w 0x169409181088757 0x22b4206860709a2 0xc8c22c84850372 0x166c17b86ae8773) (w 0xbde356872d0fe6 0xad43f282530f75 0xa5416082e88833 0x115e009868a88a7)) (q (w 0xa8e2c282a30c25 0x19f2242c3d10f59 0x21c404449f826a 0x17ec3e944c9900a) (w 0x150e04388288a83 0x13ba2d1c1e10c09 0x270c3ee45b18286 0x18a61fb84bf0fae))))) (q (q (q (q (w 0x2a1a339c4bf1075 0x234c3d246799136 0x27f233ec809102e 0x1f8a345c00f0022) (w 0x1bda350c6030ade 0x13d43ce46df89fa 0xc2e1bd830a8de3 0x1eb43c6862f0ead)) (q (w 0x204442b87688de7 0x1e4448f875a8def 0x1c5c40a470d8fae 0x1fc42b288c68e5b) (w 0x24ec41788351002 0x218e2cd880290c3 0x2042456c59b0fe5 0x146c3db48b58b36))) (q (q (w 0x22b42cd83230f0a 0x1fcc4ce87aa915b 0x22b444189058ef2 0x289c3e148ad9276) (w 0xfec1b1836e9233 0x10c413583ff04c2 0x5c071436f88fa 0x22d645a824c924b)) (q (w 0x1dec3ca85651251 0xc1453949bf9006 0x24164df89051387 0x20ec3c5899d0f79) (w 0x14ec29c8261120a 0x41c12b810706de 0xc1448b879c920b 0x1fc441a856504c2)))) (q (q (q (w 0x24143c1882f1002 0x41c29d853906de 0x22b645688b486df 0x1d4418c86af0fc1) (w 0x41c29d8539115a 0x1c661828718915b 0x22d63ea87d70fc2 0x1f5c3f389c30fa9)) (q (w 0x14ec29c88ad04a2 0xdbc3ef810706de 0xfec2e7805886df 0xdbc23e843109d2) (w 0x984003436f820e 0x1f32456c7c30b9f 0xdbc45687190b9e 0x265a38cc1070a76))) (q (q (w 0x1c643bc87f3133a 0x1c66083853b0a72 0x1c643e989930f15 0x22d238cc1070a76) (w 0x1f9c456c1070a72 0xc142db47198e32 0x14e438c8860916b 0x9843f04719820e)) (q (w 0xc6435787cd000e 0x220c3e2486193f2 0x1c6449d88610b9e 0x166c083853b06de) (w 0x241444187d8920b 0x24ec43082f70b36 0x14e41b7853b0e32 0x19222cdc441020e)))))) (q (q (q (q (q (w 0x18f42068317019a 0xb4c18186cb08e6 0x1d0c38386c50ed2 0x204425483230f0a) (w 0xc841dc8007096e 0x1d0c40888270952 0x166c3e686c50e0e 0x24ec220886105ee)) (q (w 0x14e429d836f0e32 0xc6435740cd820e 0x20ec22a8a2113f2 0x41c49d8539019a) (w 0x9843ef40cd8e32 0x3343e5800705a7 0x336083853b06de 0x22b41fd845907ed))) (q (q (w 0x16408386230bce 0x188c3f380cd0b9a 0x21ba066c107019a 0x1ea21b7c7951572) (w 0x17dc06643b9931a 0x41c1308a66819b 0x248c083440d819a 0x72c11c440d881a)) (q (w 0x25343fa41c98392 0xfea0e5c0870992 0x1dba22ac47d0862 0x1c9c40b44b78cfa) (w 0x20fa2cdc83f0ff2 0x72c16745cd8b2a 0x21c16d41cb9512 0xb3e066840d1532)))) (q (q (q (w 0x13d42f3c3d101ed 0x19f63e98809102e 0x14fc06685f70395 0x166a0e5c107059e) (w 0x14fc06685f71112 0x22aa167c107059e 0x1d442fb831905ae 0x41c06682cf0396)) (q (w 0x1642fb85868397 0x47e29f8a33023e 0x100404f826d10f5 0x15142fb858700b2) (w 0x219c20f840d019a 0x47c08381cb059e 0x41c0e5840d019a 0x72e08382d3023f))) (q (q (w 0x20bc418828712c1 0x3340e5879d0bee 0x33608f88350f96 0xc1446185e307d9) (w 0x1f0c3ba87c10eb2 0x1f2a08fc0071116 0x17cc06641cb800e 0xb3e27a8716819b)) (q (w 0x1d62206c8170e82 0x1c53c878f0c5e 0xa1c48d459b8d0a 0x1ef44c6878a8e33) (w 0x222655587e690c3 0x1d6a445c5f70f99 0x18a2456c7d512f6 0x24243f049058bee))))) (q (q (q (q (w 0x28408a80c292c3 0x142c2c783a88143 0x13d418289310686 0x1034236859a822b) (w 0x11b408f43438d0a 0x17bc34284290316 0x1e6a08fc7410686 0x47c41687c9137a)) (q (w 0x9a412b826b0396 0x47e066862304c2 0x1dda0c5c46d0fad 0x1bec3d481cb8df2) (w 0xd0e12882630f7e 0xd0c3eb846d1111 0x1f7408f87e7023e 0x14a08fc11f0fbe))) (q (q (w 0x9a451940539146 0x150c412434384c2 0xd0c53343a9905a 0xd0c3ef83430fce) (w 0x23243ad411f823e 0x1df20f0c21103c2 0x17dc4df440d9236 0x20043eb826104d2)) (q (w 0x98c1dc87728a87 0x1f641678741042e 0x1d042f243b98a86 0x1efc1dc87de8b37) (w 0x150c0f087908773 0x7861dc825104b6 0x1d6400582310f81 0x96c0f0878f0eea)))) (q (q (q (w 0x3341dc825104b2 0x78608f85430c42 0x784118c4250bdd 0x78608f8621019a) (w 0x1e0c3b3800b0fe1 0x1c643be43b98f3a 0x1f02167c2cf0f2e 0x1dd43ac86858016)) (q (w 0xee4167878f0e33 0x9a4135888f0e82 0x78412b835f04c2 0x47c06686210a86) (w 0xb3e264880083c3 0xd7e3ef81e114cd 0x784130826900e1 0x1c61af825706be))) (q (q (w 0x19f43d241e18fce 0x1c441a81e104c2 0x78444787e683c3 0x1c6066811f00e2) (w 0xf2208fc9590ff5 0x23d20f0c5dd0c96 0x230c3c3435f8ac2 0x1792264c7a10ed6)) (q (w 0x17cc03845439276 0x20ac17e86b880e3 0x13e0e8804e85fb 0xbb2016c3f90059) (w 0x121c1fd42ed86e2 0xa8e30e82a286e3 0x2a4a243c2111461 0x844048467d8b0a)))))))))) (q (q (w 0x1a2e009868a8123 0x1a420fdc22103f5 0xc9c4dd46918026 0x42639d8108864f) (w 0x28b21cbc73b072d 0x158c139473b93aa 0x1ae2d0806a84e7 0x1c440382fd0fa1)) (q (w 0x222603887e485fb 0x1fdc17288c90ed9 0x201c40a8627022a 0x20cc42082870996) (w 0x1f4406685f30422 0x33644482fd00e2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,123157383282747),(4,139101912670389),(5,382846104058011673),(6,1153058409308496073),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,106663500726277),(19,106663500726409),(20,1153058409979584713),(21,188185324230183448801647394820),(22,995405482033348757),(23,106663500726279),(24,3557105671),(25,2089303614319446410256819423412228),(26,1071983718196240559),(27,123156577083445),(28,106663500726289),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,145140367032329),(34,11275534473),(35,13423018121),(38,15089778950057228369924),(39,15906611389),(40,963883583378350243),(41,563012082002993225),(42,75264524651098472638218392),(43,3579078225700002914329),(44,129758010237125),(47,13691617436),(53,2535576055487524739163338091577348),(54,30240126844950),(55,3800466176182080430105),(56,9187514498682141180090),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,131954281685163),(64,50583374045257),(65,3557105681),(66,23575750731575332442406918),(67,8389533799),(68,131952670105653),(69,9187478468785342161043),(70,562996688169050185),(71,68726724976693),(72,68723436593172),(73,81917173448745),(75,6198790602642570936341),(76,32439150026777),(80,116558635663509),(81,549711876443434446675173130396),(86,562979092895604761),(90,10182836931263069331474),(91,7181320242),(93,959378882359926933),(94,968391031027835033),(96,810733705035423890),(97,954848893111279762),(100,14647124667723489001476),(102,69521425968615884953436213),(108,999917329071923353),(113,819742003801809042),(115,123159329726664),(119,1049465171712974946),(123,53881573171253),(126,127006881996971),(127,8855491124149441855600),(131,16644882651),(132,170157302256692429612278710131862196502532),(133,508960090515644445),(135,51131250548765),(137,68725651185709),(139,8191327264457073377426),(143,7896161310237211942935),(146,563003285842649141),(148,136353267695774),(150,633893310309008307953239031960),(151,990912328102043799),(152,7822239234750920949799),(156,9445602195106083250209),(159,1297054836638056472),(163,8634085135079263502404),(164,1008894837821505688),(167,1342132618984276011),(168,1153058409375523029),(169,1044962120431870115),(175,1139531116745236628),(180,94569275629730),(181,584364524697841972512619298978),(182,98967590576290),(185,6044420523917053431987282521636890),(192,1040449724912951465),(195,1071984270166646959),(196,819750800968704162),(197,954868682508214365),(198,810737553594581141),(205,1049443179064270998),(211,737844302162181460226912567322),(213,842268249215500451),(216,1058459173606678686),(217,102266125508775),(222,1139534415213011092),(223,62129789599789),(227,981891382267494490),(228,99517682000020),(229,7084306385670876127287),(235,5503361059),(236,9298167936026860560442),(237,30239925592086),(238,873800593164091450),(240,633898146602654643219580125360),(243,68010268698602297355673789),(245,9445818463005819003055),(248,3800421122591875735577),(251,563012083210625065),(252,8389042221),(253,131945355190313),(257,71333744647247422305935524),(261,864788446912544936),(262,1080969475564880044),(275,3136315825087020687397),(280,1153058409375604951),(290,7896044216645155479575),(291,132042519879860060414092993991965904257028),(294,70730646913600100204658774),(295,562984042241630250),(313,37783101322572609528414267),(330,112163139592379),(331,8560329699376322068646),(334,112163139592373),(335,76473450484245342916714665),(337,1139543211641413805),(338,139101912703165),(340,3959873574),(341,8855392020768249675860),(342,508965588677615657),(343,60480052314179),(344,9298082356639026282652),(347,1582216135013560243774555336785924),(357,117270416607518954876960772),(358,131957302050973),(359,1135039062929473620),(361,136904634179686),(362,105565600006207),(363,131957100691567),(364,72544183289055318365241440),(365,9298239979326845288572),(366,68726657818665),(371,123159665180767),(374,1486237360290619461),(379,70730646850518364977840200),(383,210470662604424519479910858758),(384,68725181423645),(387,68726054101069),(388,8389402701),(389,6577430605),(391,1035941177416278213),(392,112163609419970),(393,128655746236484),(394,1049461872507076805),(395,6912598057),(398,51682885574723),(400,56631426146377),(403,56630687973455),(404,12027664488512367419458),(405,981897980142665818),(407,999917329072120009),(412,963883583378350274),(413,1035941177416278210),(414,878300893853974677),(416,1085496718383702214),(417,76171514195260714803273914),(418,15121510078609214046209153087049875460),(420,113261375971486),(421,360328106927792153),(423,1117024661466939560),(424,927837192025522216),(425,8634112156677161943098),(427,70126220946838673564442820),(431,508967238213836873),(433,98966449619093),(437,136903828889690),(439,7822230227553142603835),(440,1139531116745236676),(443,62129789739085),(444,309518863544760454524155592708),(449,71335294173754012357468323),(452,1067476271016558792),(458,441399496283668516),(459,1248973776296091386660318682958286283830509572),(463,56631426211919),(467,68725181620297),(468,1135039062929571936),(469,3800452665382795665433),(471,2292152470062705267505270049783812),(472,563003286044123209),(473,62127574949958),(474,1013430327178862740),(476,69520614136210963471056981),(484,1008921229322191048),(485,1080978823360118984),(486,1080987069898670284),(487,1080987069898653896),(500,112163609436357),(501,3431477241615011430436),(507,128655746375772),(518,7895963115568113295410),(524,136350783758395),(528,8043600139995532992566),(553,77378779596215884910551200),(554,1121520016971964612),(555,1008919577906888800),(569,68725986779165),(572,1947341606001797778061369811271684),(578,954863182399823926),(579,562982392571445274),(580,8781695141206715383966),(588,50583239729172),(589,119989023854011543407607812),(590,1040455223880638665),(591,9445737374571684036767),(593,68725584338964),(595,113262516822174),(598,53331616145440),(601,47834259382345),(603,76170222797047272945188956),(607,8634085149369223168093),(609,123160269373654),(610,436899197338927177),(612,72542190761432593719795762),(618,68725651234869),(623,70729982767761952366329962),(625,1053941280126369860),(640,918837140468826260),(641,563000536661114930),(653,463924642386993193),(654,72544183289049822015160372),(655,131957099831405),(659,8781690628810659405990),(672,138553162956858),(673,128658296160306),(680,990910129817329860),(699,68727060471853),(704,132507057873052),(707,138554573168874),(708,7382818854),(709,32989308706842),(710,138554371817629),(717,837769598329438290),(721,864790092891127867),(728,77379554490089513994952861),(729,7181082669),(731,7248633924),(742,1135039055815106663),(743,1121519465470951483),(744,9298240005715124355140),(755,441400597942853685),(757,8781695141206379839646),(774,1040453574143418569),(788,1053965472335659133),(790,14351864145614343290884),(791,414377900465627161),(792,14499438098204019703812),(793,53332421550153),(794,14647012050793696116740),(795,1121528812796453057),(796,14794631044877875544068),(797,9777116656828877504516),(798,14315015698961427202052),(799,1044962120365007014),(800,14610163604140780027908),(801,3186987),(802,14942204997467551956996),(803,873790697559441448),(804,14351918195407746891782),(805,9445818463007429746864),(806,14610172612439680614406),(807,188186834760201105790816354310),(808,53882177380402),(810,3579091738697908314141),(813,113262583988382),(815,188180185373013794954013704196),(816,1035941175671111782),(819,391843407708078105),(820,423386199232012319),(822,873787398353469464),(824,14351949740946371952644),(825,9298212978621948969053),(828,1080966177230921820),(830,9335137999663073337517),(831,562979093835128857),(832,873797294629208116),(833,900826588974825544),(834,60453153552364736409313305),(835,131404995747998),(836,3557056532),(837,8855364992571938938989),(839,132506654728361),(840,9298240003517845979294),(841,1135006073419169829),(843,1139547611097522392),(845,873798394140835894),(847,68725584339004),(848,131954281259100),(849,59379332751380),(851,30239925461017),(853,53881774465043),(855,7181492294),(856,136903828127768),(857,954869784503271508),(858,58830784970802),(859,68724644552745),(860,16644792444),(861,9298240003517040574610),(862,436896997912944648),(863,382836208453361689),(865,963883581633183830),(867,47832715681817),(869,68726389317673),(871,68010268698602297355673759),(872,46733204037661),(873,62129789821002),(875,1121528813870317761),(876,68723436593193),(877,14832083052),(878,138555176706172),(879,508966138702258250),(881,72542412176389830355599380),(883,118761551593629),(884,8043600154838470156311),(885,16980426851),(886,65289853509026811628535944),(888,126455917600820),(889,64079783865149678521303094),(891,70730056338524776046190642),(892,463904850439495721),(893,105565330595899),(895,8634085152667758051421),(897,7181492262),(898,972895730032459922),(900,1085498367583789254),(902,7822284277347552477220),(904,131403384914083),(905,1121523315708190921),(906,1053942376752324662),(907,53881908928562),(908,60453153926215184675192885),(910,999917878961954975),(912,927840490963058740),(913,131405465313438),(915,62129319895113),(917,1008926177526521949),(918,1117010361909420082),(919,7248601156),(921,113261375897751),(923,1080966173539803194),(925,117270416697594796721700868),(927,837761893560393765),(928,102266796671027),(930,117269973957713831009583108),(932,8389484612),(934,58830785011785),(935,128655746277485),(936,1121520017173307590),(1057,14462598659850004201478),(1058,1582191371073917402547305542893572),(1059,2089281327771555914135819929124868),(1060,58829979705394),(1061,59377654865956),(1062,1080962875004870708),(1063,62129588461606),(1064,14499483139698522718212),(1065,1582216129875072045039775274549252),(1066,463904850171019305),(1067,391847256133091353),(1068,81917173448740),(1069,8264952076524132671509),(1070,72846340961481333518287016),(1071,60480320782378),(1072,9297978760649094520891),(1073,1053958868487168084),(1074,1121523314097201315),(1075,1121518367436087446),(1076,53882177364018),(1077,7248601124),(1078,53881774612516),(1079,68723436593188),(1080,1121523315238314150),(1081,1121528813937500376),(1082,1121528813870391512),(1083,968391031363518614),(1084,6107602949),(1085,7969952814327376576658),(1086,1040449725718405270),(1087,68727060521013),(1088,3557179397),(1089,495452590436966473),(1090,72846340934460285912662152),(1091,68725987041340),(1093,120409006358586),(1094,1121523865665339585),(1095,1121523865665331393),(1096,463924093772251209),(1097,62129588052009),(1098,1085495069049020623),(1099,990910679573176521),(1100,1153058409979510985),(1101,8389533788),(1102,139104396091548),(1103,1013430327178879126),(1104,1153058409979633880),(1106,1071984270166909129),(1107,382851052867067929),(1108,6912786470),(1109,7382818886),(1110,7379562404181334204469),(1111,1040449724912705686),(1112,50583239729188),(1113,968380583385489559),(1114,59380809244745),(1115,139104865747039),(1116,58829979689010),(1117,423386198426705945),(1118,1067481769648562348),(1119,1085495069048692899),(1120,382846104058011668),(1121,382835108740407321),(1122,13221331042),(1123,59380205264969),(1124,382838957232504857),(1125,616564567795119657949796556948),(1126,8389484636),(1127,463922444504809545),(1128,1080969476504428716),(1129,414379000178581529),(1130,8560293671679284551816),(1131,391859901389250585),(1132,391845606865649689),(1133,7969961830873486770324),(1134,64079783739013154289893414),(1135,391858252256043033),(1136,76473450493255290950525104),(1137,7584178244),(1138,508960090515800137),(1139,32989308690468),(1140,53881573171255),(1141,8389484604),(1142,9335137998564702781628),(1143,68726725288021),(1144,53332153114694),(1145,1071984270166581417),(1146,508967238280945737),(1147,436899197338689561),(1148,34088820334614),(1149,981902372685652036),(1150,77380144848943669944123561),(1151,864779649745617045),(1152,123709890928812),(1153,1080966173539754042),(1154,1008926727282884733),(1155,50583374045204),(1156,8389484580),(1157,50583239802953),(1158,423386199232012313),(1159,495452590436704297),(1160,8302025742198999892116),(1161,1076460377775333538),(1162,60480052191273),(1163,59378191736873),(1164,954865387798429759),(1165,32988906012713),(1166,53881573138485),(1167,382835108740366361),(1168,9187518998432739565704),(1169,138555176689788),(1170,878301993499820183),(1171,6107619350),(1172,59380540547113),(1173,7969952760442783154212),(1174,62129588461638),(1175,3959873558),(1177,508966138702209097),(1178,76170222661939284124074046),(1179,1071984270166532259),(1180,382836208453320729),(1181,15705358435),(1182,1121517267924459668),(1183,6912884786),(1184,7969961822627082551445),(1185,963885232645791938),(1186,50583642480713),(1187,1153058409308422345),(1188,9298194964223439454301),(1189,50583642480708),(1190,59380540809289),(1191,139103322218668),(1192,139103053717676),(1193,53332153114646),(1194,72846562326919315621159088),(1195,981901272838471763),(1197,68726725288027),(1198,1053958868621434964),(1199,819742003801809045),(1200,128655746375716),(1201,6107619398),(1202,34088820334630),(1203,68725986730013),(1204,116561185939540),(1205,123159933796447),(1206,51683154124822),(1207,51682885673030),(1208,120960573808661),(1209,1967626492089695637025117438148612),(1210,126458065084500),(1211,50583239802957),(1212,53332018872397),(1213,414377899861647385),(1214,8389091373),(1215,136902150111256),(1216,128657222557782),(1217,131957100380271),(1218,1153058409308397769),(1219,9187325324954648723604),(1220,1153058409308414153),(1221,121504423960629),(1222,56628808704041),(1223,1135044008248049718),(1224,138555176222774),(1226,1013430876867567764),(1227,136902620020790),(1228,136901412724790),(1229,136901411913752),(1230,58830784749609),(1231,70126220942336723674374345),(1232,436900847008981065),(1233,53882177216562),(1234,1121524963028582424),(1235,7969952760442783154217),(1236,5192851514010108884821016019435672),(1237,16644915299),(1238,62129588412489),(1239,46734747705364),(1240,1080992568462663776),(1241,1085498367583903945),(1242,13624737989),(1243,1080992565509873716),(1244,128654940856372),(1248,136904902000664),(1250,136355147202671),(1251,77380144848956864553558189),(1252,119859653107799),(1253,1139534415280119956),(1255,128655746375789),(1256,1121502422167371828),(1257,14698414204),(1258,68727060521005),(1259,873787397950546031),(1260,128106796474565),(1261,62129588314185),(1262,1393950398656808399067026775367510177429372932),(1263,1342130966160039973),(1264,77380144857966262831554733),(1265,810733705035440277),(1266,72846082657525256110481568),(1267,633898146639552635517456285856),(1268,136903426236500),(1269,481941791085076530),(1270,60451899272861759368929304),(1271,69521462848593782441025686),(1272,1085496718383702182),(1273,382838957635182617),(1274,633897843965326329546490314912),(1275,990910129817362633),(1276,1121518367436087494),(1277,423386199433338905),(1279,1724175665335251888982071854546948),(1280,1139515721300426910),(1282,130305551278274),(1284,851279295821291666),(1285,1751954682080706564),(1286,72846340961471986796920994),(1287,1085496718316462281),(1288,927837191354384408),(1289,68726725189709),(1290,884741),(1291,72846082657525255842046112),(1292,8523364145386782736542),(1293,69823399142073763710042258),(1294,927841590474686518),(1295,69521499588933697764384864),(1297,463920795237367881),(1298,1121517267924459716),(1300,59928887050277),(1301,16711590025),(1303,563008784206307401),(1306,77380144857966264442167465),(1308,1067456477927940244),(1309,269893900405549592242462785540),(1310,68726725238869),(1311,72846082657525255842046111),(1313,436900847075713049),(1314,145655974592827369775372087065332959723524),(1315,633898146676441610717519790248),(1316,1085498917339250839),(1317,8264952061681531093051),(1318,42540164200562607744228500713282011296),(1319,1071983719337189542),(1320,9482761497898112516265),(1321,5192851514010108884824865518108828),(1322,9445746394416463519904),(1323,549711876443434445575661502622),(1325,7969961827023786885278),(1326,136354475982943),(1327,1135039055815106667),(1330,1135030265761988703),(1331,131954281259111),(1333,138554573111488),(1334,1135039063197196380),(1335,8855256902878924021811),(1336,1080963974516498486),(1338,62129655603248),(1340,963886880972759098),(1342,112163609419939),(1343,837768498012176421),(1345,9298167921732807360636),(1348,138554573144173),(1350,106663500767381),(1354,136351656140851),(1355,8855491099960051826794),(1356,1080966177231274096),(1357,1008911882130981032),(1358,1035950523265114306),(1360,131957099831356),(1363,9445818463006825767088),(1364,864793395117137981),(1365,864793395117138012),(1366,75263454537274165730443410),(1369,1080969475766157371),(1370,72544035498905756378816562),(1371,7084234323130713808951),(1372,954862088324022309),(1374,68726657867829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473645,get4 s2473645 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473645 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea208ac3db0bc9 0x24144e942e591d2 0x132e00886b285fb 0x3c00980110d05) (w 0x3c00984ca8d07 0x176c1c485d48997 0x1f5c2f387d88713 0x2024134836e9113)) (q (w 0x179c134840c86df 0x22241b782870422 0x1c5c40b440d8442 0x884444836f081a) (w 0x1d021b7c5f30422 0x1f14110871704ae 0xdbe1b787bf0f86 0x222206c4f50fbd))) (q (q (w 0x95c3da45e784d2 0x1284135876713f6 0x103427a880f1002 0x1cb2066c0cd06de) (w 0x20cc3e884f50422 0xb921b7c0cd100e 0x9443ec82e587a2 0x10361b787d70f22)) (q (w 0x1efa396c2510f21 0x10363ef84f5081a 0x9843c78269000d 0xde21b7c40d06de) (w 0x1d2c3668379810e 0x20cc35c88151056 0xb921b7c36f100e 0x1f6427a87d704a2)))) (q (q (q (w 0xb963df87df0f22 0x1e5c1e888e913a1 0x103617286f10f2a 0x134235cca710f79) (w 0xaba09ec46f027a 0x86424d42af864a 0x8662f283ed0436 0xdba10dc1310e05)) (q (w 0x26743f043258bf6 0x1d521b7c7df0eee 0x15843dc449b841e 0x1c0c3f046f18f6e) (w 0x24bc3df48898fbe 0xf32498c7a91147 0xd6e1ae835b070a 0x25324acc46d07ed))) (q (q (w 0x1e7a4c9c7ab0e2a 0x78c10549bb8aca 0x1f9a105c5dd0ba6 0x1afc34046298c52) (w 0x1acc323869b0cda 0x1c1c3a188528cdb 0x86c40146818d8a 0x218c400421b9002)) (q (w 0x1e7442687a490a7 0x20d443087d2909b 0x218e12b82fc90c3 0x28bc3e6898d0f09) (w 0x20ba17bc99305ee 0x287a17bc2f7119a 0xbdc4a4867308da 0x9a443188610436))))) (q (q (q (q (w 0x17ec17e84410be6 0x17cc1a1421b8bee 0x17ec17e821b0c6e 0x299c3ef421b864a) (w 0x1d9c043876a85ef 0xc9610788c885fb 0x17ba1a1c4850f5d 0x121621e826d0a8a)) (q (w 0x1e3a0fec1fd08a5 0x3341728261081a 0x33c3ad40cd8bf6 0x132c005872085cb) (w 0x103650883510d06 0x1ddc3f0899d0f51 0x2adc3d444538fbe 0x83c42a44cb8fb2))) (q (q (w 0xbf617e876e90c3 0x33425a85fb00e1 0xf429440718436 0xe8c29440cd8672) (w 0x2194066421b8a4a 0x148a066c5350672 0x200a391c5290e46 0x7b42da48638b26)) (q (w 0x180a432c5290a46 0x14a2339c83b0ce6 0x1b4a01ec03d007e 0x7bc2da46d38b26) (w 0x129c34385249193 0x16c15844a78e46 0x1a1e44987788563 0x252621c819906b9)))) (q (q (q (w 0x11246ec8dd0ff5 0x218c402499384d2 0x7940f4852490c7 0x137427085ee937b) (w 0x78c0ef852489bb 0xe841d2852283c7 0x22fe45f8010937f 0x25224e1c4cb0fad)) (q (w 0xef610d8331077a 0x23ca4a4c6170bdd 0xc8c28d48f38b5e 0xc8c2ef88de939b) (w 0x14fc2f749d1939a 0x6dc0b549d3886a 0x1642f9858682d7 0x20e42b28840836f))) (q (q (w 0x280e52587c893fb 0x452503c5e304f1 0x4ec1d7411589fe 0x13e0278a38875f) (w 0x20e38f80830e35 0x209c3cd88930f01 0x288627b88e8943f 0x1f52513c53511e5)) (q (w 0x12ac33440818102 0x19a610b85028957 0x622516c3050fed 0xb2c39d4a2f82aa) (w 0x215c3ec42cb93aa 0x15d62ba8a128e77 0xba24eac0f9034d 0x1cea509c1cd03a2)))))) (q (q (q (q (q (w 0x1cee3d4875b042e 0x1e8a516ca2d100d 0x15a518c7d10122 0x23c3c6405787b2) (w 0xe942784a338f4e 0x32423c4a37873a 0x88c14785e50c82 0x13dc46688eb0616)) (q (w 0x88e484815d0b66 0xc2e1e983d11015 0x20f4419884f1071 0x1e3c3338758909f) (w 0x1f3a51cc7c50f4e 0x116c4044a418bea 0x1cae3958823105a 0x21442b981f30b85))) (q (q (w 0x48c042813f0cba 0x2161db810b09a6 0x2522091c6231131 0x15c43a2413f8862) (w 0xe940cc852683e7 0x3740af84c711aa 0x286c43e860d013e 0x219c54e841681bb)) (q (w 0x100443d809f002e 0x14ec30a815082bf 0x5c24a83108333 0x149e4af80e307fe) (w 0x1ec099830f13f1 0x15ce20f85270ae3 0x15cc2e1c9ef10cd 0x98c12c857382be)))) (q (q (q (w 0x274c0a8826d0a6a 0x107c2e1465d883e 0x1d1622c8a248b87 0x1f8c3ee874f11e9) (w 0x17c416b874f8faa 0x1f7a44cc6170c32 0x14d444c49d38a2e 0x226632e81990a7e)) (q (w 0x24c22b9c41f0ae5 0x96432e86190bea 0xb5c4e949ef818a 0x21dc18c85f11276) (w 0x197430c819913de 0x9b413182590ae6 0x15c62b8895e90ef 0x174060801502d9))) (q (q (w 0x18fc188416d80b6 0x149a0cbc19702da 0x149e20b84130266 0x1ea411e82b50f7d) (w 0x67c0b785f50e82 0x22c2638079041a 0xc4402d805d0182 0x65c29382f5066e)) (q (w 0x664512893d0be6 0x37402382630c32 0x107c12c861710ee 0x182c44c826d0cba) (w 0xa1c3df408b8cba 0x1f9c3a087910456 0x122426087da81bb 0x172c0ff83df0676))))) (q (q (q (q (w 0x67c1d085e505d6 0x219c20b8a0b0c5a 0x8f406280c702de 0x1aa43778151047e) (w 0x1f6a0cbc41f04d2 0x4220ccc45f0bf6 0x18f409d81970576 0x1bbc39483b109a2)) (q (w 0x1f5404587e70d52 0x5640e0819904d2 0x1a24116822b0cfe 0x1d6c3d487dd041e) (w 0x18ac02387910fce 0x9a40a880a501ba 0x16c188413b8116 0x27c43d80c105ea))) (q (q (w 0x4ec25089f910ce 0x4cc209409f883e 0x5c17a88db01c6 0xffc200838b0622) (w 0x2aaa04fc41f013e 0x37405283ff08b2 0x12943d840c1883e 0x1ec4af40dd8f66)) (q (w 0x1052071c5c3061e 0x8c209dc4bd084a 0xa6c13f41978c42 0x83637d896483ff) (w 0x1d643e28a7911bd 0x1f5a14dc20d0463 0x255a15dc7e708c6 0x16a4523433b8616)))) (q (q (q (w 0xa0430289228763 0x157c00a858d155a 0x1f0445a87cc8913 0x1edc45a87aa8943) (w 0x17d43eb84a1041a 0x944130855f0912 0x18842f784310872 0x47430944898a5a)) (q (w 0x82a08ec2350186 0xa9c00484a1878a 0x128208ec11d0472 0xa6611c85010532) (w 0x1ff440e88b50fd9 0x178c18588dc8943 0x1eb408f82428a03 0x172e18287f8823f))) (q (q (w 0x47c305c4a307e2 0x202a280c4a10a02 0x1c5423182430dd2 0xc2c1f883ef0b96) (w 0x208c2b2881c8b97 0x14042e5811e8c7f 0x28406181ff0566 0x10e42fe8299014a)) (q (w 0x5408e819704a2 0x10c4130826504c6 0x28629686210bde 0x30e4b282450485) (w 0x1ea208fc7150f79 0x30e2fd82d50186 0x5bc0aa84890142 0x65c13282610a52))))))) (q (q (q (q (q (q (w 0x286296834104a2 0x1edc3d5811f1169 0xc2c3fd41ff8f5a 0x28450642438676) (w 0x286296826304a2 0xce44a1807d0761 0x17bc21c8a0d0533 0x9441318261032e)) (q (w 0x2840a9852d0c42 0x98c0cb82610532 0x14b431085ef0872 0x54e39d82308143) (w 0x1f82118c2d50f52 0x242c3ea429989ee 0x102a185c4630567 0x1f5c185880b0dd2))) (q (q (w 0x237c40b430b8486 0xc2c19cc76f0f7a 0x184c11885fb0486 0x7240e785dd09ca) (w 0x984119823702d2 0x65c2f784310872 0x64506831904ca 0x14b4310825104c6)) (q (w 0x193c28841c98142 0x1bf439c877f0c7e 0x23447d847708c6 0x1f5c3ea83050d56) (w 0x9840ff82430672 0x64506831905d6 0x17bc21c84310142 0x9940cb825104c6)))) (q (q (q (w 0x98414c86210a5a 0x283418c8152811b 0x17ec132819705aa 0x98c0508019011a) (w 0x17bc218826104a2 0x9843d4852d0c42 0xa6c3d4408d84a2 0x169c292816f0bf2)) (q (w 0x10c41328261011a 0x6450683190bde 0x188412882630142 0x25ba046c52d032e) (w 0x260446341538962 0xc640a941ff8fd6 0x157c25081ff141a 0x17cc2f8811d0fae))) (q (q (w 0x5c00c81c9011a 0x17bc21c84310142 0x9940cb825104c6 0x5e29682610c42) (w 0x23640683d10ffd 0x2863ec84a91385 0x47613080170fb9 0x28613082650142)) (q (w 0x98408e818b0fcd 0x2bc1ea864e8317 0x126445883a707da 0x31c43887d5060a) (w 0x85c106823f02de 0x1bbc3ad87a90eee 0x1efc3eb82d50e52 0x9942fd818b0fce))))) (q (q (q (q (w 0xaca0c5c2610142 0xd044ac41c98666 0x1f5c3ed83d30392 0x5c395852d04c2) (w 0x98408e818b0fce 0x25143ea418b8142 0x9843eb87db0393 0x62c34b84290be6)) (q (w 0x85c45c40a18142 0x17c440c87c9104e 0x1ecc0c585f30bea 0x1f6a0ffc0170ffe) (w 0x62c2f987d708b6 0x261a0c5c26103fe 0x160c05f840314fa 0x18543098585113a))) (q (q (w 0x82c1c2840283ff 0xa9c11a860f0012 0x1a5c30a843503fe 0x2832004c52d04c2) (w 0x22ec3ad420b85ea 0x33c2fd88a28463 0x1d6c3d487d90fb6 0x1f7422f841f086e)) (q (w 0x11640c580090fce 0x28a119c261002e 0x22fc3ed85fb0982 0x1c1450d89b5112a) (w 0x24f451280b9017e 0x994296826110ba 0x62c119811d08be 0x5bc06140a388b2)))) (q (q (q (w 0x14b41308019052e 0x82c01e40c384ca 0xffc1fd80c30172 0x30e29682610fb6) (w 0x82e29185c906b9 0x1f6425482310f51 0x14b4130820b0632 0x30c51582651142)) (q (w 0x8cc08e845f0146 0x9843f384590316 0x2622c818b0012 0x22051c1990fcd) (w 0x117c405400984c6 0x1f9a061c80d102e 0x944004411d88be 0x1d6c48687a88013))) (q (q (w 0x1294411418b87b2 0x5bc10687be8333 0xfdc3d485a70a4a 0x94429682610012) (w 0x82c2fc83f68417 0x140a105c2610012 0x282c2f24095812a 0x194c04a80b5044a)) (q (w 0x4341be863d0c72 0x1a7c30183ed038a 0x16742aa409587a6 0x282430940b586ca) (w 0x2922118c48d037a 0x8ce45789b301ae 0x28214bc9130a51 0x1c8a14cc00904a2)))))) (q (q (q (q (q (w 0xea14dc4110266 0x35606b80d5117e 0x24f2153c2690fcd 0x1bb2175c4010716) (w 0x14e4442430b8786 0x14b429443398872 0x4c007803f0692 0x107c382433b8022)) (q (w 0xe9e12b865a86fb 0xd4410788550cc1 0xcec1d38a1d056a 0x44009800f03ba) (w 0xec621a81228677 0x7c4330852d1419 0xd441d38a1d007e 0x44009837d0d86))) (q (q (w 0x7c61358a11001e 0x234c3618429022d 0x115c2638a1108b6 0xfc013833904d6) (w 0x44009800f0d66 0xcec0f885fb0656 0x2c1358a10822f 0x3c0f886b306a2)) (q (w 0x45c34180110026 0x45c1308720822f 0x1aea08bc65b04d2 0x296a0f8c03d1292) (w 0x98433643398022 0x44009837d04d2 0xce41d3842d001e 0x2144a943398cb6)))) (q (q (q (w 0x12a425989790696 0x7401783d1060a 0xedc19c86c30072 0x3c00981170036) (w 0x19ec23d433b8022 0x2143458639124e 0xddc2de810b099e 0xe400e802f037e)) (q (w 0x6c1db83390d86 0x440078013022e 0xcec08b801b13ae 0x12a40088013001e) (w 0x197a042c3390d86 0xecc08584ad037e 0x275c0428069063e 0x1b0c01c801d0952))) (q (q (w 0x45c00d83b70672 0x1a60088013001e 0x42c26981f5048d 0xd2c18181bf0b82) (w 0xbc25489d70d7a 0xce43618039003a 0x4c08b801b076e 0x1a40208011001e)) (q (w 0xbc0668646805f 0x3c009833f0672 0x1c9c330402f8022 0x4c08b801b005e) (w 0xce43618011001e 0x92415f865a805f 0x94439080f703ba 0x13d428c80330d36))))) (q (q (q (q (w 0x1ccc1a483270812 0x3c0098039003a 0x1b0c15784a90022 0x3bc1b8401d8672) (w 0x71c21a835b0d22 0x177c1e883d90d66 0x4c007803f004e 0xce436181170022)) (q (w 0x1a0c2668515003a 0x14cc01e401d805e 0x9c00e8660804f 0x44009802f0d06) (w 0x9c3308595001e 0x3c00981170036 0x7601786830022 0x19840388a230655))) (q (q (w 0x1acc1e884390d06 0x3c00e84570862 0xce436180110026 0x4c008800f007a) (w 0xf6451140278bda 0x251c48a8660805f 0xe62fb81b68067 0x103449381c708aa)) (q (w 0x287450880cf0066 0x9a412b826b06a2 0x45c00d826113ae 0x1894008800f0026) (w 0x1b0c013801d08ae 0x4c08b81f10672 0x7422b8011001e 0x3e094865b004e)))) (q (q (q (w 0x46104853d12a9 0x1eda009c56f12b5 0x116c472401b93b6 0x9e46a835a803b) (w 0x107c19985330c1a 0xf6182875c8067 0x1c3201fc38d07f5 0x2522034c22102c6)) (q (w 0x1bc42854085884a 0xc143da84f50be2 0x12c420340cd8f56 0x1e34005899a81df) (w 0x45e13087a88217 0x33429d87730216 0x3363d586170bde 0xd0c07783230f55))) (q (q (w 0x65c21c84310f5e 0xf4c51140ef8bde 0x1ebc21280cc8217 0x3363d587b50216) (w 0x12344e5823503fd 0x14e406687ad0862 0x1ed42f987b101de 0x14d404440cd8c2e)) (q (w 0x5bc11e40ef8a5a 0x2fc02f410b8a52 0xfec1ff830d0253 0x1fac00587fa836f) (w 0x270a0dfc7610efa 0xcc438441c792d6 0x13b41e3843e83bb 0x16a400741f189de)))))))) (q (q (q (q (q (q (q (w 0x10f443a41ff8b56 0x6ce0d989f0846b 0x91e14a82c305d1 0xe042fc81b30ab9) (w 0x169c02e857f0bae 0x1dc03a800e8367 0x164c41e407380e6 0x1ec422d87b280eb)) (q (w 0x149410d85b480ef 0xa56161800e8437 0x1da2157c9bf0e45 0x123c1ff42c38b26) (w 0x4ac2754327817e 0xcae00784bd082a 0xce620b829b0825 0xcd419dc4130976))) (q (q (w 0x60c38885248687 0xd2625e86ce8307 0x16c21a5c4ff1345 0x24343b243518c4e) (w 0x75c31a435b901a 0xdde4a287f486e3 0x21ca1bec0cf124d 0x9c20943818862)) (q (w 0xe3630f8612804f 0xebc26743a78542 0xa5c29143af89a2 0xece24688ec852f) (w 0x1e0a01ec03d0ebd 0x15943c243b7810e 0x175c17185d28787 0xfde52a89d885c7)))) (q (q (q (w 0x101e3c989db0f29 0xccc38983a50671 0x1752204c4290a66 0x1eb20efc1ed03be) (w 0x1e343b9897f1186 0xee06d803a83db 0x8443e1800b0eb1 0x102e39d87be81b7)) (q (w 0x1d6c3c8800b0fad 0x1ec03c85b8881b 0x1efc1088068885b 0x1da2034c7910eee) (w 0x13dc21fc7b7121a 0x166c12184579302 0x25ac121806904ae 0x9a412c81c680d3))) (q (q (w 0x1a401485ef0852 0x10a42f885f50be6 0x1a630a80290bde 0x9840e3c2d50815) (w 0x10a4034840b84a2 0x1a630a85ef0bea 0x1dd2205c5f50815 0x11de3c787c30d0a)) (q (w 0x1f543bb840b0819 0x28844cb447b80d2 0x1dcc00587ac8913 0x6fc3cb44998f1a) (w 0x122446c8498837f 0x11dc23d82570e82 0x6fc2f884df0bea 0x1a42f982430816))))) (q (q (q (q (w 0x1d7c4f6875288ef 0x17c426f84770eaa 0x71a205c40b00d2 0x102c134847784b2) (w 0x23dc3ed440b8bea 0x23a223dc7dd0fae 0x11ee23d878f1372 0x12263cc83d30f29)) (q (w 0x11ec3eb83d30fb5 0x116c1f6447b8f52 0x1d9401e83d30933 0x96423d875f0ec6) (w 0x13143ea447b84d2 0x1d94005879a8943 0x128625087810fde 0x1e643b180db1185))) (q (q (w 0x1f5c25087ed0efe 0x1d8c35f87fc81b7 0x1de2250c77f0f32 0x1e4a256c781098a) (w 0x12b435f879b098a 0x1d9401e8498895b 0x200a24cc4a1095a 0x1d040f68499016e)) (q (w 0x190205bc0db04ae 0x26418181710192 0x7b42d9850f0326 0x2ae43eb804104ae) (w 0x1dec3e187e90ebe 0xf4c39886f51006 0x36e2f188810bbe 0x1dfc3b188c30ff9)))) (q (q (q (w 0x2dc2f1848901b6 0x17c42fa85f308f6 0x17bc205842500d2 0x263440d40698c2a) (w 0x2de3bf87c70f62 0x1efc1e982170a85 0x1f5c14c80b70f52 0x1a4128826304c2)) (q (w 0x1a62f885f50be6 0x994135826d1535 0x17bc2fa8069087a 0x17d454d40698c2a) (w 0x18542f780690862 0x7b61ec8a2081b7 0x23643b188490ed1 0x81c0f0440b8e82))) (q (q (w 0x2942018951092a 0x143411682f90abe 0x11ee0b184038a1e 0x102e3a0840b0efa) (w 0x1d04205873f0805 0x100c23d87728807 0x17d43a084350be2 0x17cc21880db04ae)) (q (w 0x17bc034841f086e 0x177c22b44038c2a 0x25ac06d82570806 0x107c21b85f30862) (w 0x17c430a85ef00d2 0x1d541ec890c8807 0x100c3cc87970f1a 0x25ac21b80db04ae)))))) (q (q (q (q (q (w 0x17bc034841f0862 0x1f6206dc5f30c2a 0x94413087db0316 0x10c44b5843701b6) (w 0x18542f78069083e 0x212437440db8be6 0xb543a089310dee 0x21243d8418b8fb2)) (q (w 0x1d043ec818b0f6e 0x36c134825904c6 0x17bc034841f086e 0x18542f985f50be2) (w 0x1d5c00587aa80d3 0x36e3c687730f5a 0x5dc10685f50f7d 0x1a429d87770f52))) (q (q (w 0x62e034852d0fbe 0x14b410785f10a85 0x274440d420d80d2 0xf643f6877f0ec6) (w 0x102e4ce88108807 0x100c22bc77d101e 0x1a429c852d0a76 0xf643d844038be6)) (q (w 0x15cc201847b8f5e 0x1a429c852d0442 0x100e13585f10be6 0x1dfc3d889cd1035) (w 0x12662ef83d90fda 0x14e429682610ae5 0x1e5a256c26b00d2 0x100c24c84ad04c2)))) (q (q (q (w 0x1a429c852d0a76 0x257c20044038be6 0x105c29381330933 0x1abc3c244b38826) (w 0x100e201818a898b 0x17cc3ec83d90fb5 0x1e3c39f892a899f 0x17d42f185df000e)) (q (w 0x107c034853b04a2 0x279a268c403099e 0x12340de823111fe 0x37c07084d10463) (w 0x107c128815f0b86 0x1a429c852d099e 0x133e30a840304b6 0x100e26782570805))) (q (q (w 0x133e3af83d30ec5 0x13463bf83d30ef5 0x134e3f683d30fd1 0x137e40d83d31001) (w 0x58c436840313d1 0x134c29d84d10bbe 0x17cc20180690a72 0x1394128848889cb)) (q (w 0x64a272c5f30806 0x134413584cf0082 0x1394098853909a6 0x14ec29685f309be) (w 0x2ae20c9c40300d2 0x14ec3eb819304c2 0x2da0c9c0690806 0x17cc296853b0bea))))) (q (q (q (q (w 0x64c1e984e500d2 0x62c12d840c8327 0x229c3a9440387c6 0x96c18284030ee2) (w 0x1a40c9853b0316 0x100c128818a8807 0x100e03485390faa 0xa92206c20111c1)) (q (w 0x95c20144918922 0x100e1308402899f 0x17d42f887410a85 0x1a429684cf0806) (w 0x64c2f244038326 0x1ed2267c4f50e82 0x14b4267879d041a 0x8362fa819300d2))) (q (q (w 0x1f0c098891912c9 0x100c034853b0f5a 0x25943df41318bea 0xb5418c84c502ee) (w 0x14ec20f84ad0966 0x4c42f885f50a72 0x23a43ba44ad80d2 0x133e49d851a898b)) (q (w 0x133c19182a90f89 0x12b449d84c502ee 0x14b42f881930a76 0x14e43ea85f500d2) (w 0xaa6106826100d2 0x1f6418c841f0965 0x1edc06e88cf0d5e 0x98415487ab019a)))) (q (q (q (w 0x14e429681310be2 0x8340c985f300d2 0x1a4296820d05a6 0x334135818a819b) (w 0x1a429c87d4819b 0x4c451187d88263 0x1a429687df0326 0x51a098c5f30fb6)) (q (w 0x37c07085f10462 0x107c0af82f90b86 0x14e4296853b0fae 0x4c412d840300d2) (w 0x9442fa8615019a 0x1a60668257019a 0x2912066c8cf0f2d 0x1ad440040df86ca))) (q (q (w 0x293427640e19006 0x51e20387a08263 0x1f5c0c5c62f0eb5 0x1dbc31788088327) (w 0x8c6107893e841b 0x1e2a02ac0550bdd 0x20243fc87a50016 0x50425e89f48553)) (q (w 0xaa43b742d380f6 0x100e38c87c28553 0x1eaa203c00b0f01 0x260a00dc7b90036) (w 0x168c3df44ad84d2 0x9a454487e7098b 0x133e13185fb0be6 0x18a223bc5fb08ed))))))) (q (q (q (q (q (q (w 0x133c29a85f3032e 0x65e134807108ee 0x65a204c4091149 0x17ec262419784da) (w 0x9a42f987e7139e 0x29440a8447784c6 0x134629d8872898b 0x1312267c4cf0a89)) (q (w 0x9a43f144d38116 0x1026299840889bf 0x42e29983330215 0x1432272c26b0fc5) (w 0x13d44d344ff82c6 0xf942854501841e 0x17aa1f2c5df0c06 0x16fa28cc00f0b5a))) (q (q (w 0x23bc3ca41f583ea 0x2443e3451b811e 0x13943b545278f32 0x14e651e880a8a53) (w 0x123c4ca81190261 0xaee15d87da8263 0x1ca00ac0150201 0x2e403940fb81f6)) (q (w 0x2e6131829880e7 0x41a05ac4fd0169 0x1a420c4101899e 0x28613180a0820f) (w 0x7f2066c0cd0f39 0x122c48084d909b6 0xe6425d841283fb 0x158c49942998796)))) (q (q (q (w 0xccc211833a8797 0x11f40978a568677 0x4be20d889f096a 0x10662ef85e30729) (w 0x290a04ac0950945 0x7bc00744cf895e 0x50c1d2849f05d2 0x161444e88bd06a2)) (q (w 0x14f400885dd0afa 0x1d421a8c209078e 0x14cc199802709c2 0x98c02289891242) (w 0x4ac4af44db8852 0x57420c81d68257 0x106613587be83af 0x1f2c1e984f50b35))) (q (q (w 0x9843df44e18476 0x1f1c3e184e10ac7 0x95c3df44e180e2 0x138627087a70ae7) (w 0x17c412b826906a5 0x1f2c48187d30f7e 0x15fe2f987c686a7 0x1efc13087410481)) (q (w 0x166e3e587a702ee 0x31420b83191151 0x5dc270841f0b36 0x3022cdc7cb0f4e) (w 0x306034826304d2 0x1384060859b0ee9 0x15cc1a980690fa6 0x138613487be86a7))))) (q (q (q (q (w 0x984122806d0f1d 0x1efc3d3817704d6 0x15cc1a987cb0eea 0x1894006435389c2) (w 0x16761a987bf0b37 0x1efc13582690805 0x1f242ce878f07c6 0x224c2f887cc8807)) (q (w 0x100e2b184028b3b 0x133422d857f03b1 0x28e20ecc3e30806 0xf2c445440382de) (w 0x1f2422f87c70f82 0xbe448b878e8aff 0x10d41fd82610e6e 0x16ec0ec87c308b2))) (q (q (w 0x13843df857f0eea 0x1f344d687c089c3 0x13843e987c90be2 0x13843e98619130a) (w 0x7643e183530f7e 0x1dd416e878e89c3 0x1f3420189f08aff 0x10dc3df82690afe)) (q (w 0x1a43e983530a5a 0x17bc31187be8807 0x13843e783530a5a 0x15fc20f84028aff) (w 0x13843e780090ae6 0x260ec87c306a6 0x245a201c92708f1 0x9ac122840306f6)))) (q (q (q (w 0x212c3df828d0222 0x133435287250e6e 0x17bc29a877510ea 0x7643e180090862) (w 0x1f4a088c7c506a6 0x21d43e781110b3a 0x14d453f87750f4e 0x10c41a9878f0bde)) (q (w 0x4460ec87c30012 0x29fc08888591329 0x14d422c878f0e82 0x1f0c00484310bde) (w 0xa62088c35303b2 0x2894193812d070a 0x3a21bdc43104c2 0x91402083ff014a))) (q (q (w 0x444132875906f6 0x17bc3e085350eea 0x10c443a8459001a 0xd4c0ec87c30012) (w 0x18943df41118f4e 0x262b980090222 0x17f40b381ad02ad 0x180a088c4551202)) (q (w 0x263e9856f0012 0x5bc4f882dd0f99 0x1e9c3a082450482 0x9a412b81510eea) (w 0x243e7852d0c46 0x1e3c3e9841906a6 0x10c444640098ac6 0x1f34449877482af)))))) (q (q (q (q (q (w 0x1a42f887cf04d2 0x1efc2b1878f0012 0x59e21888748013 0x95c3ac89390f4d) (w 0x9a43c78a7f04d6 0x1efc00487c304c2 0x6b621e89488013 0xccc3128993004d)) (q (w 0x32013c4291312 0x141c1f541d98c2e 0x81c50985dc848b 0xfae1c5831086a7) (w 0x18f40f981650a25 0x81610288fc83e7 0x100e20d83370825 0x3a20cc5650ed1))) (q (q (w 0x1fca162c2c5058e 0x1594401443d8aca 0x141e2b2881089c3 0x209a21dc43b142d) (w 0xcdc06a45638aca 0x35c15740d5866a 0x240206bc4170826 0x1c0044573840e)) (q (w 0x25623180948aff 0x18fa2cec48b1279 0x47c06785fb124e 0x20ba2d6c5070bfe) (w 0x192c2dc45658aca 0x95c4e745b18baa 0x7722d9c5ff13fa 0x12f400741dd8b52)))) (q (q (q (w 0x118c48345b58976 0x170605884a28b7f 0x17fc4fe826b139d 0x247c28483f28b93) (w 0x1384058846307a6 0x26ec2d9811f041e 0xfce2ff89fd04c2 0x5442b180570a0d)) (q (w 0x16cc08f83f302ce 0x27f428f86230a5a 0x273c2e484190bfe 0x221f9c5ff0c7e) (w 0x16b400445098bf6 0x984311800702a2 0x27f40b385b30a5a 0x13822b1c51f0bfe))) (q (q (w 0x11dc1e185631186 0x9844dd820f07e6 0x16cc08f89fd139e 0x9ac20c43f38bfe) (w 0x27f44e783f30ac7 0x15962b283f38bfe 0x189c10483c711f9 0x16ce2fd86fe8b5b)) (q (w 0x128a2e4c26102bd 0x118c30385e5044a 0x18fc270893b07a6 0x17fc4fe83f300e2) (w 0x17fc4fe82611376 0x17fc13089fc844b 0x8941d8851e89c3 0x158a28fc5ff13fa))))) (q (q (q (q (w 0x147c21e856513a2 0x95c08f82690786 0x9022b1c5ff13fa 0x9ac0af85c3018a) (w 0x5dc10785630a0e 0x9a412b83c3023e 0x27f4112856507e6 0x147c27089bb0bfe)) (q (w 0x274413483c289c3 0x107c28384370832 0x17fc4fe822509c2 0x8962b2851f087a) (w 0x27f41128257023d 0x8964e7811f8bfe 0x14ec131826d013d 0xf0e02c8454813f))) (q (q (w 0x1c7220cc0070a11 0x12ec197443d897a 0x180c17c874489c3 0xb743c645078a16) (w 0x9a43b9451f84c2 0x147e3db87a90a3e 0x158e00482571565 0xfc4054c0a91415)) (q (w 0x95c2d145658a16 0x1e6a2e5c56f0012 0x146e20f84250a36 0x231c16580a90d45) (w 0x15bc28d87a28153 0x193c063809c8a37 0x4bc2938467068a 0x177c27d84f90a26)))) (q (q (q (w 0x141c17c89b5014a 0x11641388a25127a 0x2740548794813b 0x9ac4a387550f26) (w 0x1d0451980070c4a 0xa2c28d87a30b96 0x25f42d186051136 0x1c7c372869d04e2)) (q (w 0x21343d087710ade 0x29bc10787b6813b 0x15bc2d140a98bca 0x4be272800905b6) (w 0x258228dc5f91511 0x1e443bb85f902c6 0x223c042826d025e 0x21644780850fce))) (q (q (w 0x1ddc3c888930fc1 0x272097c4e50bf2 0x149e00482db0112 0x14d4535412f825e) (w 0x214135812f0b97 0x1e440778008825f 0x185c24280ef8bea 0x9941358085025e)) (q (w 0x116435087e6810b 0xcaa097c61704c2 0x8dc03983850306 0x4bc51289950622) (w 0x10942f48343066e 0x4be30b826114d6 0x13644ca825112bd 0x4bc3a88417097a))))))))) (q (q (q (q (q (q (q (q (w 0x1002097c425010a 0xcae4af89250622 0x10943a88417097a 0x8dc0d581108bbb) (w 0xcd4290840100e6 0x12342a285dd13b2 0x944131848b1202 0x1094097815106f6)) (q (w 0x24404e4111810a 0x7f400482db025f 0x2a341698867001e 0xcd4246818d04de) (w 0xfec3738535066e 0x544088808502be 0x17420d5c0a5084a 0x184c29381fd8bf2))) (q (q (w 0xe1429a812d05c2 0x38c502805b14aa 0xbe417a802d13b2 0x54408880850356) (w 0x1094465402d884a 0x123409787e681c7 0x4b41fb8a24825b 0x104412482c90012)) (q (w 0xcdc29089f5001e 0x96421e854511fe 0x38c052802d04ae 0x10940a88111010a) (w 0x13cc52a8298805b 0x1094512899511fe 0x6344a040e3810a 0x16bc2e8412d867a)))) (q (q (q (w 0x4b420082f9006a 0x1514071848f091a 0x444042825704b2 0x12ec007842502a2) (w 0x38e0168751097a 0x38c2ee895f0b39 0xb43a88417097a 0x22016c085084a)) (q (w 0x232413f87e7025e 0x151401a80fd0b5e 0xd62e58363014a 0x29aa071c5f91075) (w 0x3c4af80350672 0x4b425d84bd0236 0x18942128751082e 0x4444ca802d0c2e))) (q (q (w 0xbe40fe4035810a 0xb430b8527144a 0x168c3f340fd8222 0x234403f827f0012) (w 0x289c0bf8a89033e 0x4ec50c80fd0a6a 0xac40c68a8d0b86 0xc4402d805d02da)) (q (w 0x26541b1803505ea 0x18940428047144a 0xd6088802d0c2e 0x27e44f183e90801) (w 0x1364245848f10ce 0x1094088802d006a 0x6a42ae402d810a 0x1fe22f8112806b))))) (q (q (q (q (w 0x994042c6c70eb5 0x9443d485fb0f7e 0x173441a40fd8fb2 0x44e29982d68223) (w 0x1e8208dc11d0fb5 0x164c3c382dd04c2 0x297c4c182d70a6a 0x1edc1be8810823b)) (q (w 0x118c4018257005a 0x20744ad88270c06 0x260c08e883b134a 0xfea097ca890226) (w 0x180c22c84bf0bda 0x161c02c8a89099a 0xb2a09dc12f1076 0x5b618283d10aca))) (q (q (w 0x12d43a88319068d 0x1c1c020816d1022 0xc143c287430d8a 0x27042fd80090fe6) (w 0x4ec41383c310c6 0x44c29a88371076 0xb5c0978a890b0e 0x116c1bb4113823a)) (q (w 0x164c07289a4823b 0x2072072c98309ca 0x260a097c81f0b26 0x269c4db413b84c2) (w 0x1e1c409841f0276 0x177c16b85350b26 0xf4c43183d90bc6 0x5fe08985f3025e)))) (q (q (q (w 0x9840d4c5f5152d 0x5fc4c181ab8a6a 0x24320bfc11305ae 0x2a44db41fd8962) (w 0x20dc27b825704c2 0xb5c0bf89830a6a 0x260c0d582d68153 0x2a605485930226)) (q (w 0x25ac40883d9087d 0x17cc097813f02a2 0x2a430c825704d6 0x44c35f88628227) (w 0x26dc3db87850586 0x98412b826904d6 0xc644b141138b26 0x44e0898982827f))) (q (q (w 0x277425786b70d01 0x1b1438385970b32 0xeba0bfc5930e86 0xcc40884a90b66) (w 0xa3c146817f0fe6 0x58c36c884b0012 0x12b43c280451512 0x1b14383859905ae)) (q (w 0x13342c981131076 0x5fe09d89b70586 0x24604885091039 0x26dc05883f3147a) (w 0xb0c0bf88630276 0xb5c2c981131076 0x2a40ab898282ff 0x5fe2c9817f104e)))))) (q (q (q (q (q (w 0x164c0898a6d1075 0x6ac23180908357 0x44c41d89b70162 0x5fc43185930586) (w 0x3a048c0e50276 0x1a9c03540e58306 0x9843dc89b7041e 0x1d1c364870b04ae)) (q (w 0x26c404888370a52 0x1ae054898302ae 0x1b8a089c2571305 0x5fe294820f0162) (w 0x5fc2fd84a3025d 0x26dc05881130f72 0x218c04885290276 0x18644c1406b80d6))) (q (q (w 0x1ac41f80a902a2 0x98426440a98122 0x290427282170fc6 0x2a443181130f72) (w 0x137c048806b107e 0xdf440940a98122 0x4bc08987b90152 0x14a4035883f0be6)) (q (w 0xfac200406b8122 0x1fac48587fa8123 0x44e2fa80088153 0x22097c6210051) (w 0x4cc195413b8bf2 0x5fe20f89f9082e 0x60e20f86d70b91 0x29aa076c0ed0b85)))) (q (q (q (w 0x27244e141ab84c2 0x98412880fd0fb2 0x3f60d5826509b6 0x6ae54488cd0ce5) (w 0x1dfc3cc81fb0f8d 0x1a3427c837083f7 0x8de10885e50daa 0x198c07c814f090d)) (q (w 0x18402482370cae 0x8442f2808f00c6 0x2ac282822e8093 0x118c04785e50092) (w 0x8aa024c211050e 0xa1c108804907ce 0x17dc112404989aa 0x28d2031c08f00c3))) (q (q (w 0x1414047414f8a62 0x1cd44c58994846f 0x21bc11b85e507b2 0x1cf402487310422) (w 0xa1c0318739110e 0x32433181a68093 0x17942fb8739088a 0x181c47582250a0a)) (q (w 0x57436a868d011e 0x124052804b045e 0x2ae2024c2870422 0x21bc11086d9012e) (w 0x9a414382110456 0x9b43ad404b84d6 0x8ac36c80b10eee 0x12c14382110fae))))) (q (q (q (q (w 0x58c134877e8097 0x18c3ed809790de 0x1e02031c287110e 0x1f74473816304d2) (w 0x1822031c28700c6 0x5341a284670af2 0xad41a5824f0376 0x1b843c1877f0b16)) (q (w 0x21bc44080490ee6 0xed436c82870422 0x95c134822b014a 0x59c21882870422) (w 0x1f6a0ddc0630096 0x8ac1ec80a5076a 0x10c429d81510fb2 0x1b643bb42378c42))) (q (q (w 0x84427a85e5046e 0x59c0dd87df050e 0x1f8a025c0630096 0x179a031c04b10fe) (w 0xe02025c0630096 0x53424340638a76 0x6220ddc4450192 0xf041e381e300a2)) (q (w 0x174c2ea85250a46 0x1c3c366884480a3 0x8de4ef824e83c7 0x23c10881bb1451) (w 0x11a432082870c0e 0x181c1bf80230092 0x21bc04781c3050e 0xc55e81a68377)))) (q (q (q (w 0xf9c23c81bb088a 0x191433284cd0456 0xdfc28285e50386 0x8c1438607011e) (w 0x8ae108804910de 0x1c0444388eb13a9 0x600080650006 0x3e40338127046d)) (q (w 0x84447581a70136 0x191433286390cb2 0x181c1bf80490046 0x21bc04781c3050e) (w 0x9ec15c80f88007 0xc002814d04ee 0x14142f280010376 0x191432c86650456))) (q (q (w 0x8c02482110c72 0x181c1bf886f0386 0x181c087808f050e 0x10bc50b4001850e) (w 0x17c48088968007 0x1d2c1308728800b 0xa92011c18f0106 0x1262d683510b06)) (q (w 0x1ca2032c48b13c9 0x8c38d874b04d2 0x7c31d80428047 0x98c426401f8046) (w 0x19e23a89768087 0x1424041c2bb1135 0xe642ed409b8096 0x83c28140f98712))))))) (q (q (q (q (q (q (w 0x90c37984b712d2 0x1a4410410f8e56 0x9ac0134127903e 0x1b920a6c533004f) (w 0x9a437082610062 0x10ac06b40318dde 0x1c3a0c7c5370666 0x12ec20140318062)) (q (w 0x6ee24f84f0834f 0x180a0e1c1450875 0x118c44d406180c2 0x8de54a87d08457) (w 0x6de480842f036d 0x4a648081291221 0x211a124c52f0675 0x8c31e424f8046))) (q (q (w 0xac60118850850f 0x13215cc0230c81 0x8c322404d8046 0x8c01886488577) (w 0xc4011864c8587 0xc401188428593 0xb4e018862c8597 0x18c216bc0310c69)) (q (w 0xc415b42e18062 0xc433842b78046 0xc401182fe8657 0xc4011864e85ff) (w 0x4260188108866f 0x28ea064c0310191 0x8c1bc43398046 0xd1e0188a0a8677)))) (q (q (q (w 0xd1601880230689 0xaa1a5c031072d 0xc410c402b8046 0x8c01882228433) (w 0xc401189fe8447 0x8c01880de86a3 0x8c018816c81bf 0x7ce01181f282db)) (q (w 0xc601880230129 0xa1a011c02303c5 0xb4c14340958586 0xb4e05783ee83c7) (w 0xdc600487411569 0xdde3cb83d90f31 0x25ca164c2d70591 0x12ac4b3807f1342))) (q (q (w 0x1d9434a845f07b2 0x1fe21a84370eba 0x113406484610571 0x15ac143437988a2) (w 0x1d441c437b8ada 0xdfe112860280eb 0x1b7a03ac06b00e9 0x13f42ca85170726)) (q (w 0x73c00c81688703 0x73e0d2834482d3 0x5fa1c4c07307fd 0x170a1c5c38b13b2) (w 0x68406f43938ae2 0x16a414d40df8346 0x26cc306887d0a5e 0x80e15282028343))))) (q (q (q (q (w 0x1f6a14dc2a50719 0xe4c49e438d84d2 0x17d40fd4393944a 0x206a1cbc069071a) (w 0x8921ccc7ed029a 0x2dc4a683af8bf2 0x9ac25080a11036 0x1ec41c686370fda)) (q (w 0xdac41183e30e56 0x14c1cc40a1899a 0x1cac050881f010e 0x1f6c41183e3099a) (w 0x21e13087da80a7 0xdac3d889fb0d61 0x14c40584cd12d6 0x1e62029c087072e))) (q (q (w 0xb743bf40a184c2 0x20742fa8823071a 0x2dc0438798816f 0x16640fa40b78bf2) (w 0x16ec04381fa83eb 0x208a043c0b7071a 0x240438127012e 0x21e3ed80a1016e)) (q (w 0xefc1ae40979042 0x130415740a18662 0x148a05bc60d0666 0x3e6104853101f2) (w 0x78a093c2210831 0x1062059c0ab0166 0x9844b582e704d2 0x1b4414341fb85ce)))) (q (q (q (w 0x7960f28a2e855f 0x1ef2173c26b0fcd 0x20d40888257122a 0x4463f382a70f16) (w 0x95c3de86c70a81 0x21a198c2e70ede 0x1ef40678331124e 0x205c173876f04ae)) (q (w 0x116447243318fce 0x8b40cc80a5127a 0xcc43fc802d105a 0x166c01940a5907e) (w 0x83c34980a48333 0x1ef416d85fb0f4a 0xb9c022819904c2 0x29612b83310222))) (q (q (w 0x1834490853309b9 0x2943f340338066 0x666204802c814b 0xcc40528535098a) (w 0x4e449a40a58222 0x8ec07581950452 0x205c067820f0442 0x5443fc80410ede)) (q (w 0x29429686230762 0x1e940b182e70ede 0x1e2c4c887e704c2 0x27343c540eb854e) (w 0x20d427a8817054e 0x44636e87bd01d6 0x188c0c1838b0bdd 0xe4c3f38139883e)))))) (q (q (q (q (q (w 0xb9c36e80a501d6 0x1f9a075c7f90222 0x29607580a50762 0x9843c586bf0f49) (w 0x1f9c13480a51012 0x1f9c13587bd0ede 0x4462fb819681d7 0xaa20c1c9230f49)) (q (w 0x294075892304b6 0x40c22540eb854e 0x263a081c46507de 0x205c0438927019e) (w 0x656173876f0fce 0x17ec08880fd0ac5 0xa9c07e82da845b 0x2940ca85fb01d6))) (q (q (w 0xb6c28d8928832b 0x3f43d2878b106a 0x3ac20480a501d6 0x26220cac2a7032a) (w 0x1ef20a6c14d0c56 0x294106820f04b6 0x1cac404808707a6 0x8360c180a500e2)) (q (w 0x2a0c10686b501c5 0x202404383d3106a 0x60c11080a500e2 0x3ac0ca812f054e) (w 0x29944fd898e81c7 0x1dbc4c48817025e 0x3ac404826b0c46 0x1f9c0ca80a501c6)))) (q (q (q (w 0x1f7c1568776814b 0x17c43f087e30f52 0x10e44a4853f00d2 0x224c41740e383b2) (w 0x3ae3c188310f3a 0x14fc13085f1055a 0x1a40ec84391292 0x60c449878c8307)) (q (w 0x2d4165418384c2 0x5ec0bc82e10d4e 0x17942c483df07c2 0x1dc43a9820f0ac2) (w 0x21c0c186990ee6 0x17c4075806b1276 0x252429f80e304c2 0x1a40ec84390be6))) (q (q (w 0x1edc430879e816b 0x17c407580b50f0a 0x252429f80e304c2 0x2d603481d90872) (w 0x20dc3c3899d0f71 0x9842f880eb016a 0x10e44a4853f01c6 0x1dca05ac06903b2)) (q (w 0xad4378878d1252 0x3ac05a85f50012 0x1a407182610be2 0x10e44a4853f03b2) (w 0x9444498790816b 0x252429f81a904ae 0x17c421c80b504a2 0x95c03487e300d2))))) (q (q (q (q (w 0x44a071c0a5016a 0x38c3b880eb8112 0x14fc03480b504a2 0x38e05284391292) (w 0x9ac3c8806901d5 0x252429f80e304ca 0x3ba071c0a50872 0x121413581ad04ca)) (q (w 0xfea075c0690c2e 0x1f5c2468431118a 0x1f842b084f7118e 0x1a43f187d50be2) (w 0x44e0a3879e81df 0x84400588b90f09 0x21c03485f10226 0x1a1a005c2690be6))) (q (q (w 0x1fd43c987f304d2 0x2e03485f10016 0x1da43b5803d11c5 0x17c407580690016) (w 0x9a455c850c8017 0x2014401895d09ee 0x1a42f880090016 0x204c449877c8017)) (q (w 0x1b1c3b4403d9022 0xf642f284f70f6e 0x1e3201ec069007a 0xf43aa87970d8e) (w 0xb412b874104d2 0x2407580690016 0x9842f980870be2 0x105c062823e8017)))) (q (q (q (w 0x2c077403d884a 0x2942fa80a501c6 0x3ae2fa80a481c7 0x1a42f8806b0e9d) (w 0x1eca077c0a501c6 0x9a4203411386b6 0x51e3ee87650fde 0x17ec0c1c04b0011)) (q (w 0x51c130879a832b 0x51e3ee826b0fba 0x6a6004804b0f35 0x44a0d6c26b0fb9) (w 0x7ec0d687dd04ae 0x1f72046c3e3011a 0x2360a3808d0c6e 0x27ec50182650ec9))) (q (q (w 0x20340fd822d0f66 0x17ec414856f028e 0x53404685ff07c6 0x44e04681470bfe) (w 0x21c046822b1051 0x2342ff83a90226 0x44e0fd84ca811b 0x9a40a3c2630f21)) (q (w 0x2562116c183041b 0x17fc0a68a0f04d2 0x11b40c5423b811a 0x8c43d4418b87a6) (w 0x8ec13487df0463 0x17ec04383d3041a 0x9b4089423b845a 0x17fc135810e8227)))))))) (q (q (q (q (q (q (w 0x8b42fd820d0442 0x6aa087c23b07c6 0x23423683e30bfe 0x8ec08781128357) (w 0x44e1a0837e821f 0x17ec04381530632 0x11b405c87d91556 0x23423686a107c6)) (q (w 0x14e20a9c4090a66 0x44c18c83af11e2 0x2e400380090bf6 0x43c04683e308da) (w 0x17e42bf41138a66 0x44c0d580fd041b 0x44e08785ff07c6 0x54c08986370299))) (q (q (w 0x18bc17e41138bfe 0x5362ff83d308da 0x21340a6822b09c9 0x1c404385ff01fa) (w 0x17e41bf414d87c6 0xf4c118879082a7 0x21c13582650fbe 0x1e420d5c3e300e2)) (q (w 0x1c404386370316 0x234089814d07c6 0x86405782b88317 0x1ddc365806707de) (w 0x98408b86a90eb6 0xf4c23684f50316 0x6ac1f18071010e 0x2be046810f0226)))) (q (q (q (w 0x53405781230fbd 0x2be04681130852 0xc2419c80b10061 0x21e41f786030d3e) (w 0x12941e9846d0206 0x43c0438261000e 0xf8c0898071011a 0x1f7c354833a8063)) (q (w 0x44c05780310fb2 0x11b40e44031811a 0x2aa405c86a0815f 0xf8c30380710bf6) (w 0x43c0578086821f 0x2be046803108da 0x186046846d00c1 0x1572087c0130239))) (q (q (w 0x77c073818902aa 0x9a42d389f10ba6 0x14b4301837f0abe 0x25143d540e78c46) (w 0x11b4073810e8227 0x18404380af0062 0x83c14840af811a 0x13d433585e511d2)) (q (w 0x251435687f10576 0x112c1ba8105038a 0x11b430186070892 0x44c04684a507a6) (w 0x11b40308087015e 0xb0a018c031011a 0x17e433c4061899e 0x944046846d06fe))))) (q (q (q (q (w 0x96c0c940af8062 0x11b41f183d30062 0x39e018872d011a 0x2e40048111000d) (w 0x39c02980710bf6 0x95c057808d07c6 0x118c0a940318062 0x2132029c5fb010e)) (q (w 0x224004400d801a 0x1894134800d011b 0xf8c01880fd00a6 0x27cc3ad400d8bfe) (w 0x2aa4004808d04da 0xf8c07e8053001a 0x3f400687910bfe 0xc409785ff07c6))) (q (q (w 0x118c46987d8801b 0x152057c7910eb6 0x2acc00440b98c42 0x21c2fd819701cf) (w 0x109405c86a108c6 0x9ba05cc03107c6 0x2e40578087032e 0x9b422940b987c6)) (q (w 0x2e601880b9046a 0xf8c05c809b0fc5 0x21a04dc7910bfe 0x15421280af0bee) (w 0x17fc1f1808280ab 0x20e3c887e3032a 0x1f7c04383d30461 0x1e441f1823500e2)))) (q (q (q (w 0x188402a80310106 0x156018809b0106 0x23c4dc87170f2d 0x10942fb82250e82) (w 0x1c42fd88750012 0x1e4a041c3e30062 0x2426a808f9216 0x21c23183d3001a)) (q (w 0x169c21280508137 0xee2028c8750a5a 0x9a4312805109ea 0x118c1bf8055001a) (w 0x20c0438a3d0abe 0x247406d40518062 0xb4c01540af87c6 0x2bc34e87550af2))) (q (q (w 0x28f434f81c500a2 0x9c4043846307a6 0x3413480830136 0x5b40df405180aa) (w 0x21c2fd8009013a 0x17fc1f1890b08c6 0x1e4c3d0856f0d3a 0x22041c755001a)) (q (w 0x12243cb85fb013a 0xf8c2ff808307a2 0x22402980088107 0x15413480510106) (w 0x4ea028c05504d6 0x8942d1405389aa 0x17ec00482570bee 0x34047405180a2)))))) (q (q (q (q (q (w 0x144043846307a6 0x118c029837e80ab 0x14602a8051010e 0x17e400486690f51) (w 0x21c23183d3044a 0xc400b83e300e2 0x21c1288a3d00a2 0xf8c028801700e2)) (q (w 0x5e02882610062 0x14e25389bd04fd 0x2a202ac5fb038d 0x21c12184630102) (w 0x99400683e300aa 0x156028825100a2 0x118c1e9800d0565 0x944497801a8103))) (q (q (w 0x31400b8051001a 0x17ec44f80090bee 0x1542128081010e 0x3602882610062) (w 0x1f5a00bc2d70ce9 0x1344535401b801a 0xc600d84310bfe 0x1ea401885010eed)) (q (w 0x6e3ef801b0862 0x58c4b085f90305 0x6e00d82590eee 0xaf40fc81090c0d) (w 0x1f6444185a510ae 0x1aa404f84f503f6 0x343eb826d0eb6 0x1ea410787dd0faa)))) (q (q (q (w 0xbdc00d82590fbe 0x7ec1d587d88063 0x1ea401884590726 0x6c13682590eb6) (w 0x1f5400687d70fbe 0x3428087d68063 0x49a028c7df0eee 0x1d6a02ac0310036)) (q (w 0x256c12d837b00c2 0x5d41908607051e 0xdbc44484fd0f52 0x1f7c3bb86a90fc2) (w 0x46c2fc801b0fba 0x1f5402a80870fba 0x6c2ff80370012 0xf7412740318062))) (q (q (w 0x1a9c036890d00de 0x9b43ad80cf022a 0x1ea410784a90d52 0x1f7c3ee87a900a2) (w 0x343eb8031086a 0xc241a540558036 0x1b2c0568317073e 0x1ddc3ad84f502c6)) (q (w 0x12a402a825904b6 0xcfc2dd86a90fba 0x6c01882f70fbe 0x17e4051837e80ab) (w 0x88412c80070012 0x302030c5ff0fba 0x1f5c030826f02a6 0x1ea2037c221001a))))) (q (q (q (q (w 0x10d400d806100a2 0x14600687d70062 0x9b406080a300dd 0x1543ec806100a2) (w 0x17fc3ee87d705ee 0xffa028c01b001a 0x10cc03282a30176 0x253a02ac145091a)) (q (w 0xf1c50b80618cfa 0x20610781da80df 0x1e9a041c9eb100d 0x224c3db4087800e) (w 0x23e13487a88113 0x83204dc5f908ed 0x1eb428f820b02ce 0x23c03487bd001a))) (q (q (w 0x1ee41e587b6813b 0x1ef42f880888147 0x1e343dc808f0ee6 0x242fc80a28113) (w 0x23c3b9878d0db2 0x2743d581170112 0x10c436d83fa8147 0x1dcc2b789168153)) (q (w 0xbe405440ad811e 0x15bc05187b3015a 0x1ee408b878d0112 0xb743db4089813a) (w 0x1e343de808d0bf2 0x2244c282610c32 0x1ea404e808f0ee6 0x17cc03b88d28113)))) (q (q (w 0x38c4cc87570f7a 0x1ebc04487ad001a 0x28c130878c8147 0x37400e40a38f52) (w 0x1ec405189890f56 0x38c30c85f30f66 0x2243d6800d0f7a 0x7604e87b90f52)) (q (w 0x17e42fd842106fd 0x23c3d482610afe 0x98437940898f66 0x1c43d8807707a6) (w 0x1eb400680e31332 0x3bc7a9003a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8389091381),(1,72846082657523606574604448),(2,8302007727800288903324),(3,123157383282747),(4,16711630906),(5,9335174021312729850042),(6,16711131221),(7,13825851550),(8,8892402623947866644649),(9,68727060832347),(10,981874339568910491),(11,1490727762825199620),(13,9187514500329595969589),(14,136904701296694),(15,2804229382568962916361),(17,74956278805445373977673746),(19,75264487753128168283250881),(20,1153058409979584713),(21,22971841336692315527544836),(22,9187559536327413899464),(23,56630956449865),(24,9187514486585700622389),(25,75264487748615772428640392),(26,8781713157803979694253),(27,123156577083445),(28,131957033492677),(29,873798943896756375),(30,75263934274226611120693298),(31,1067474072463122637),(33,9298280541413661024308),(34,11275534473),(35,13423018121),(36,77380587593328782959190185),(37,136897586749493),(38,1842014031989407748),(39,1067474619869798548),(40,1121522763938373685),(41,574474001295404530302396383386),(42,9335137992516583301273),(43,436899197472923673),(44,129758010237125),(47,13691617436),(48,76473450493249244509110465),(49,1121528813467639977),(50,72846082639509208333557920),(51,68725181661261),(52,16980582641),(53,136905305702511),(54,30240126844950),(55,626470506440697808269384097952),(56,136904634491092),(57,959373385405841557),(58,16108044399),(59,136903426228278),(63,338958460238946971485510730311807187460120),(64,30240126918678),(65,9150539882511725191218),(66,864774697177800759),(67,8264979114620209135670),(68,1121519464732401718),(69,1139547609352544425),(70,1121528261094211637),(71,136901412855862),(72,8154433775210545561748),(73,81917173448745),(74,23576857594774246886965252),(75,1785946),(76,32439150026777),(77,136903896031401),(79,616566985609860894360715313321),(80,72846340961481884079562888),(82,16913473660),(89,210472778704296257388619669508),(90,9335174021312796868760),(91,8560329702126107926729),(94,968391031027835033),(97,9298167939327274491990),(100,1787979085415464964),(102,69521130645004340710416436),(106,72846340961481333786484887),(107,8560329700476840362137),(108,999917329071923353),(111,264946674236744958718098243588),(112,8634112170964235730994),(113,16711950460),(114,8560329694975859384478),(115,9187559518183525613736),(117,16711639164),(118,616563660731806546457431056533),(119,136902621003900),(123,53881573171253),(124,633898146676437115914522468521),(125,873787398823321755),(127,8855491124149441855600),(128,8855491125801930940616),(129,423388398456815645),(131,1139543208217796667),(133,75264155635157144902754354),(143,128655813484653),(146,563003285842649141),(148,8301994212053134778540),(149,819743653069250709),(150,65289927250953363277414549),(151,136905372737737),(152,5192891137763731926216213077229725),(156,5050916745209286081892008704000152),(158,436900846605934617),(159,13355409495),(163,136902083944500),(164,1008894837821505688),(167,77380144857966264375058601),(168,1153058409375523029),(169,12550381660),(171,1121523865665315009),(175,5050889509017264529007674656194712),(179,1121528813870391509),(180,130305215496357),(181,39216972425023949205077171292744253602),(185,6044420523917053431987282521636890),(191,616559127186155482906608713880),(192,1040449724912951465),(193,136901680930869),(195,1071984270166646959),(198,810737553594581141),(199,1040449724912836761),(204,9187559539626619887829),(205,1049443179064270998),(208,1085494518219448521),(211,1040455223410860239),(212,9187487457290549698656),(214,136904231297120),(216,1058459173606678686),(217,8892389116999288594608),(219,1013427027637084332),(221,5192853996842175023676933530714271),(222,1139534415213011092),(225,8892344074403931758745),(229,7084306385670876127287),(231,2170443155649904483204641665015812),(235,5704687651),(236,1139547610426384585),(238,132506654990537),(240,633898146602654643219580125360),(241,22972025741072761161400324),(242,100067035119783),(243,68010268698602297355673789),(245,9445818463005819003055),(246,481935193746661431),(248,42540326499454122751438858546780045464),(249,117269973809090646937665540),(250,62129655111721),(251,563012083210625065),(252,8389042221),(253,136904231796831),(254,409875400349900825),(255,132507192058014),(257,626468994028900554141009780900),(258,77380144848943669944098985),(261,1121528813870030973),(269,8855491125252241866918),(273,4612167956369712259076),(274,15704498285),(275,3136315825087020687397),(281,1085494518219350169),(283,136351925583923),(289,119861130461267),(290,3652874208093711802418),(291,77378779596215884910428319),(292,1085494518890553545),(294,70730646913600100204658774),(313,37783101322572609528414267),(323,1747438439814627332),(330,927847638929727662),(331,8560329690579020873890),(332,72543851184606650820034760),(333,9335115474518916300993),(334,112163139592373),(335,76473450484245342916714665),(337,1139543211641413805),(338,139101912703165),(341,8855392020768249675860),(342,508965588677615657),(343,117268940791417571400581124),(344,1769956437951479812),(347,23576857671343687828996100),(348,1783467236833591300),(353,213860246470686),(354,113262651236535),(356,23576488659887275137712132),(357,215509513912350),(358,131957302050973),(359,1135039062929473620),(362,105565600006207),(363,1787965338231652356),(364,72544183289055318365241440),(368,1769950939722170372),(369,72846562344937562891100349),(370,864774697177767959),(373,9187451444438664585364),(374,1486237360290619461),(382,1135039062928982040),(383,3136257270044453732370),(384,68725181423645),(387,68726054101069),(388,8389402701),(389,68010047306142167665787016),(391,1035941177416278213),(392,112163609419970),(393,128655746236484),(394,1049461872507076805),(398,51682885574723),(402,382838957366747161),(403,1013428677709832349),(404,12027664488512367419458),(405,1751946989861617668),(407,999917329072120009),(411,2804202359321729925138),(414,878300893853974677),(416,1085496718383702214),(417,8560329705424709935299),(418,225328059175747842285173432324),(419,213861655527428),(420,68010194893611054252171423),(423,1117024661466939560),(424,25692219515670119061798916),(425,633898146454972587195476844704),(427,70126220946838673564442820),(431,508967238213836873),(433,98966449619093),(440,75264487744096227802120360),(443,981902378591215668),(444,1967626491787464317237145949650948),(446,50033617985561),(447,15704498268),(448,508966138702258255),(449,71335294173754012357468323),(452,8117540287062723698850),(453,5050896938168657515807610586448024),(457,616563660916283001540808458392),(458,441399496283668516),(467,9335115474518916210869),(469,3800452665382795665433),(471,12550381677),(472,1121528812662235329),(473,9335137998564702724284),(475,1035920281661481000),(478,75264192600716090231300265),(484,1008921229322191048),(486,1080987069898670284),(487,1080987069898653896),(498,68726725189715),(516,136904701567177),(517,8634040053446948085801),(518,76473450493255290950525103),(534,131407344877727),(554,1121520016971964612),(555,8634112172069384536119),(569,68725986779165),(571,136904902926505),(573,981902378725433398),(584,1139534415615500477),(588,65289853454970968830312599),(589,810731499501805592),(590,1040455223880638665),(591,9445737374571684036767),(593,68725584338964),(601,626462949805720937454579925144),(609,123160269373654),(610,623997044287584782869151260841),(616,1121528813467664553),(617,75264487753124319992651945),(621,75264487748615771623170200),(624,1013428127954231497),(625,1053941280126369860),(639,59380205002793),(641,563000536661114930),(643,9187446939733619212386),(652,8671014676764122529950),(654,72544183289049822015160372),(655,1121524962290540598),(673,128658296160306),(680,990910129817329860),(697,8892344074954492879025),(698,68727060734029),(699,68727060471853),(703,1121519465001287848),(704,132507057873052),(708,7382818854),(710,138554371817629),(717,1121523315909402817),(728,633898146602663654818626011310),(730,123710025162926),(731,7248633924),(735,562999987039543316),(736,562999986905063449),(743,1121519465470951483),(773,9298059783108572102676),(774,1040453574143418569),(791,414377900465627161),(793,53332421550153),(801,3186987),(805,9445818463007429746864),(808,53882177380402),(810,3579091738697908314141),(819,391843407708078105),(836,3557056532),(839,132506654728361),(847,68725584339004),(848,131954281259100),(851,30239925461017),(858,58830784970802),(860,1135039059707355190),(863,382836208453361689),(867,47832715681817),(869,68726389317673),(873,7584178250),(875,1121528813870317761),(876,68723436593193),(885,16980426851),(892,463904850439495721),(897,7181492262),(900,1085498367583789254),(907,53881908928562),(913,1044962120969011358),(919,7248601156),(928,102266796671027),(932,8389484612),(934,58830785011785),(1062,1135039062929211444),(1063,1117024664688574502),(1065,1053968770869878868),(1066,463904850171019305),(1067,391847256133091353),(1069,8264952076524132671509),(1071,60480320782378),(1074,8855491125252242129094),(1076,53882177364018),(1077,7248601124),(1078,53881774612516),(1086,1040449725718405270),(1088,3557179397),(1092,128658297061414),(1096,463924093772251209),(1097,62129588052009),(1098,1085495069049020623),(1102,139104396091548),(1109,7382818886),(1110,7379562404181334204469),(1113,968380583385489559),(1114,59380809244745),(1115,139104865747039),(1117,423386198426705945),(1118,1067481769648562348),(1120,382846104058011668),(1123,59380205264969),(1126,8389484636),(1131,391859901389250585),(1137,7584178244),(1138,508960090515800137),(1140,53881573171255),(1143,68726725288021),(1145,1058473471284469929),(1146,508967238280945737),(1147,436899197338689561),(1148,34088820334614),(1151,864779649745617045),(1152,123709890928812),(1154,1008926727282884733),(1156,8389484580),(1157,50583239802953),(1158,423386199232012313),(1159,495452590436704297),(1163,59378191736873),(1165,32988906012713),(1166,53881573138485),(1167,382835108740366361),(1170,878301993499820183),(1171,6107619350),(1172,59380540547113),(1174,62129588461638),(1175,3959873558),(1179,1071984270166532259),(1180,382836208453320729),(1181,15705358435),(1183,6912884786),(1189,50583642480708),(1190,59380540809289),(1191,139103322218668),(1192,139103053717676),(1194,72846562326919315621159088),(1197,68726725288027),(1199,819742003801809045),(1202,34088820334630),(1203,68725986730013),(1204,116561185939540),(1205,123159933796447),(1206,51683154124822),(1208,120960573808661),(1210,126458065084500),(1213,414377899861647385),(1214,8389091373),(1220,1153058409308414153),(1226,1013430876867567764),(1228,136901412724790),(1230,58830784749609),(1231,70126220942336723674374345),(1236,5192851514010108884821016019435672),(1237,16644915299),(1238,62129588412489),(1239,46734747705364),(1242,13624737989),(1246,127558852403371),(1250,136355147202671),(1251,77380144848956864553558189),(1253,1139534415280119956),(1260,128106796474565),(1264,77380144857966262831554733),(1268,136903426236500),(1272,1085496718383702182),(1275,990910129817362633),(1277,423386199433338905),(1278,138555110015085),(1280,1139515721300426910),(1282,130305551278274),(1283,373832857959227418),(1287,1085496718316462281),(1290,884741),(1292,8523364145386782736542),(1295,8634085131779922862176),(1297,463920795237367881),(1298,1121517267924459716),(1301,16711590025),(1302,136353670561861),(1304,1116994974249885716),(1306,77380144857966264442167465),(1307,9445809449759787311264),(1310,68726725238869),(1311,72846082657525255842046111),(1319,1071983719337189542),(1321,5192851514010108884824865518108828),(1326,136354475982943),(1333,138554573111488),(1338,62129655603248),(1348,138554573144173),(1356,1080966177231274096),(1360,131957099831356),(1363,9445818463006825767088),(1369,1080969475766157371),(1370,72544035498905756378816562)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473645 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x288a04ec1390725 0x1ec404e87af08f6 0x1dc28f89990bee 0x1ae431080290f56) (w 0x22400e87b50bfe 0x17d4043401d8f52 0x1ef404787a904c2 0x175a00ec01d01c6)) (q (w 0x106c09840298b4e 0x26f40da405b80b6 0x434015407784fe 0x265425e895e810f) (w 0xa52044c60d10fa 0xe94007408f8582 0xba427781ef026a 0x227415284930286))) (q (q (w 0x17142e386270b06 0xd9c1b081e2813b 0x2a600487d08147 0x1f5a056c00d01d5) (w 0x17d4052800d12d2 0x29400689e8815f 0x3416740b98bea 0x59c0cc40bb814a)) (q (w 0xbe412884e28183 0x8941bf845907f6 0x2e42fc843104b2 0x31622f837e8173) (w 0xebc06dc95b0fb9 0x2e612b80970172 0x17e404b822501b5 0x37622f815281b7)))) (q (q (q (w 0x2e62fd80b901d5 0x1d5207ec41f05d5 0x1fe21880cf00fe 0x13aa01fc38f007d) (w 0x1f62082c3a5073a 0x292084c24105ca 0x13fc402811f00d2 0x200c3ca84f71126)) (q (w 0x9844b4877b0bf2 0x14cc3118026821b 0x4343eb40279312 0x36c05240ad815a) (w 0x36e2fc84770bea 0xef403b805d0621 0x86c00782d102fa 0x59c29a85f90172))) (q (q (w 0x1f40294077815a 0x126a029c53500ee 0x5bc2078109019e 0x1e4432821b0632) (w 0x414391407780f6 0x23fc02982f50a46 0x1f641ec84b100ee 0x741ff83fb06c6)) (q (w 0x25c218826d0a6a 0x1814140837f08b2 0x26c2fa80a5044a 0x36c2fc80ad02ce) (w 0xbd40bf40538172 0x107c07e84010622 0x2e404f862a80ef 0x26e056853502a2))))) (q (q (q (q (w 0x2b404d81670059 0x9a42fa80530812 0x374052405384c6 0x17ec04b409b8bea) (w 0x9843ee809b013f 0x1f8c0fb802a8137 0x119c23487770d52 0x884138837f0c0a)) (q (w 0x59c029806b014a 0x17d4056809b04c2 0x294112809f0bf2 0x1f8204dc5f90bea) (w 0xf8c3c886a90446 0x2b407184cd0136 0x24c1fe40db8bf2 0x138c11182f90f0a))) (q (q (w 0xf8c50a860308b2 0xdf43cb4093841e 0x24e04b80930eaa 0x304049826b01b5) (w 0x26c02980b9003a 0x2b40718431099a 0x20a2049c5fb0bf2 0x17d405280c5143e)) (q (w 0x17e4049809b00a6 0x1fc4b64053813e 0x1b5c0a8896b0186 0x14b405687dd0c46) (w 0x26c22f80b9003a 0x24c0298069014a 0x24c22f81ad0882 0x180c0298069014a)))) (q (q (q (w 0x27c0298069014a 0x17e411280ea80a7 0x256c3cd405380a6 0x10a03fc05300a2) (w 0x107c26882690036 0x27a021c08b014a 0x894134826300fe 0x10c2fc808b014a)) (q (w 0x141a021c053015e 0x29403fc0531276 0x3416785f91512 0x24e2fa8053014a) (w 0x214c400890f0ef5 0x2e4021893b003a 0x1a4052800d00a6 0x1fa021c5f90126))) (q (q (w 0x24c03480a5044a 0x1dc2021c0430bf2 0x1e7c3ce8269133a 0x17e405c801d04c2) (w 0x5dc444407f80a6 0x2e42fc801d0eee 0x1fc049c0530fbe 0x26c03f81468137)) (q (w 0x17ec12180e080ff 0x83c2fc85428137 0x14c03f80b9003a 0xf64205877c815b) (w 0x17e405c801d015a 0x13fa056c0970086 0x2b43c1893b044a 0x14c071807f0bf2)))))) (q (q (q (q (q (w 0x38c00d82690bf6 0x142056c07f00a6 0x14603f805304d2 0x7403f820f0d69) (w 0x14c3ef87e10172 0x10c13487d907b2 0x2942fc85f3012e 0x24e049805180a2)) (q (w 0x2be2fa81530149 0xae4120817105ad 0xf6c17e8881019e 0xedc2f2826b07ba) (w 0x2e400e820f1276 0x24c03f857700a2 0x17d405285f900a6 0x1fc4b380af08e2))) (q (q (w 0x3fa057c5f5014a 0x17e402980510172 0x93405782d88183 0x2e42fc806b0182) (w 0x10c056805100a6 0x5dc333807e815f 0x1d72060c0b9003a 0x9ac06087690e9a)) (q (w 0x24c05785f90762 0x14c02185f90136 0x17d4052800d041e 0x26e03f80b9003a) (w 0x1a9c04081710591 0x29c18f820f00da 0x33c07488bb063a 0x9ac3f887670082)))) (q (q (q (w 0x26c36088010762 0x1fc02980b9003a 0x17d405281fb001a 0x24c0578043015a) (w 0x1de41d587528083 0x1e0c3bd83b104d6 0x2e400e80530082 0x2940fd800d00a2)) (q (w 0x2bc02180ad0bea 0x10c02884570126 0x2e400e85f900a6 0x289407683928083) (w 0x57a021c41f07fe 0x1dda021c0430716 0x72c004405190aa 0x2415a87df0082))) (q (q (w 0x14e03181670082 0x38c2ff801b1099 0x1b602080e680c7 0x38c2ff803314d5) (w 0x25a019c06d1456 0x2143ec407f8bee 0x944132801d0066 0xce03680410012)) (q (w 0x115417c85f70625 0x1b6071856f012e 0xf6448682510039 0x9943ad806d0962) (w 0xb43f187d91566 0xce01980410012 0x1d0402588570ea9 0x964136801d05aa))))) (q (q (q (q (w 0xcc07180410012 0xf2036c03304c6 0x1d043ec802d0666 0x18c12c801d05aa) (w 0xcc03682630082 0x59c00d87908067 0x7200dc03301c6 0xcc00d825100a6)) (q (w 0x6e071800d0fae 0x1f72019c0410afd 0x17cc04b403d8036 0x292031c3d300a7) (w 0x21400e406d8416 0x104004826504a2 0x18ac0a887d68103 0x1b4052800d0036))) (q (q (w 0x25c22f86a0810b 0xe45124093807a 0x24c3508459120a 0x21403680a50036) (w 0x1f6201cc0810fb2 0x37c2aa406d8102 0x17fc07740818aae 0xe4034826509b6)) (q (w 0x1174226403980da 0x1443ef406d86f2 0xb54004801d042e 0x98c01c82510082) (w 0x146474801c8073 0x21600d80390065 0x10400480010f21 0x24e03480a50072)))) (q (q (q (w 0x21204dc34500d9 0x26404040a784b2 0x26627a88688103 0x1c404b87df0fae) (w 0x10401c80a70e82 0xb543a0810a815b 0x29c01c8041003a 0x14fc26940ad815a)) (q (w 0x1c05680930036 0xe400d80410012 0x2be29a84d2815b 0x22e052808b000d) (w 0x10400485150062 0x2b401c87910036 0x1f7c05780848063 0x6e049801b0062))) (q (q (w 0x11ac1958283055d 0x22b41f883250d12 0x1f543ad83050162 0x9b43eb86a90f22) (w 0x29c00e803d0012 0x6c05680390082 0x9b4042401b810a 0x10449780088063)) (q (w 0x1d6c053801d019e 0x6e00d87d90062 0x173c004403184d2 0x133400d80410073) (w 0x9ac00d40318062 0x9a455a8008807b 0x95c02082610e82 0xe2042c01b0762))))))) (q (q (q (q (q (q (w 0x104042859b04d2 0x43c940398036 0x1fbc042c0e304c2 0x10400480310072) (w 0x21400440318036 0xda01cc01b0082 0xe401bc01b04d2 0x98400d40398f26)) (q (w 0x24e12b801a810b 0x9a413080b5000d 0x10400480bb04d6 0x9e00d8093004e) (w 0x9a4130812f000d 0x6c0208009004e 0x344ba88e8804f 0x1040048069014a))) (q (q (w 0x29e01380710486 0x90c02080510011 0x29c05d86eb00e2 0x173a013c01d004e) (w 0x10400481d904d2 0x9843ca40518036 0x104004801b0002 0x1440528031001a)) (q (w 0x9e0498031004e 0x2401380850071 0x25c31980278082 0x9ac42d89ae8063) (w 0xc400d809707a6 0xc6013800d01c6 0x17c401cc0010149 0x14602080090f36)))) (q (q (q (w 0x38c042c0410305 0x1d54486801c8127 0xddc13584b104ae 0x6c02880930f2e) (w 0x1a401c4051812e 0x24b402080091052 0x209440688270646 0xe602880270f36)) (q (w 0x1e5c1bb84b10199 0x25c01380390126 0x54412b80428073 0x1894013833f04d6) (w 0x1e52021c4250036 0x10400480e30002 0x1da021c0430062 0xcfc0af839307f2))) (q (q (w 0xf412b841f004e 0x10c3ff803d8036 0x204201cc0310072 0x3dc1ec881306be) (w 0x25c02080091276 0xf42f8851d00d6 0x9c19f803900d2 0x1e741bb88908087)) (q (w 0x10c05281250f2e 0x25c01380410012 0xda01ec03d0072 0xe40208009099a) (w 0xc6018803d0f2a 0x104269825706e1 0xc400d84cd00e2 0xc4013833f0202))))) (q (q (q (q (w 0xdc025851c806f 0x9c19f80410012 0xde01885f3014a 0x17cc05280410351) (w 0x55a01bc031006e 0x9c19f801b0202 0x17dc018803700e2 0x163419e40378062)) (q (w 0xfec02c8a050bee 0x17cc013833f07fe 0xc4038801b04d6 0x2421880068073) (w 0xc403882690082 0x11f4003403d8036 0x104004803d0072 0x6c018807104d2))) (q (q (w 0xc401e85ee8063 0xc601b801b0c46 0x107c36b85350989 0x10400480070036) (w 0xc420f86d7005a 0x17fc013833f0036 0x107c36b802d0116 0xcfc00d80410012)) (q (w 0x1d52016c031004e 0x95c135801d0d8e 0x1e5c00d80410012 0x2405286d9005a) (w 0x7b43cf40378082 0x25c02080090f2e 0x1da201cc01d005a 0xe4449881100ae)))) (q (q (q (w 0x95c04b8a1f003a 0x17cc2f8826b0016 0xb400d8041006e 0x1dc2005c027067e) (w 0x2a64020800b011a 0x59c003400b8082 0xc402080090016 0x1e52003c01b04d2)) (q (w 0x1a4052800d010a 0x9a40194009800e 0x9a4155400b8036 0x1c00680090036) (w 0x984020800b01c6 0x23a43e840078036 0xe22004c0070f76 0x11a005c0730122))) (q (q (w 0x151a006c19f04ce 0x1c2a4401b800e 0x9e0038832803b 0x1e8a016c0070ed9) (w 0x1c4034031800e 0xde00388148067 0x210201cc0070fed 0x1c41e403d800e)) (q (w 0x10e00387ba8083 0x1f92023c0071071 0x1c366404b800e 0x166003882a80a3) (w 0x22da034c0070f11 0x1c1a7406b800e 0x1de00389fc80e3 0x28c2042c0071459)))))) (q (q (q (q (q (w 0x1c427408b800e 0x24600381f0811b 0x8a049c0071355 0x1c11b4023800e) (w 0x29e0038a5c814b 0x2712041c0070105 0x12544fb4007800e 0x2be217830a815b)) (q (w 0x282024c61f0091 0x941a840a18a5e 0x8601080b2804b 0x1202ec05d0405) (w 0xa641e74005885e 0x2d605b899e8167 0x23d205bc3d30205 0xcd414b40b98b22))) (q (q (w 0x11f404b40198032 0x30623f80968177 0x25a061c481012d 0x12d404b40c58906) (w 0x25e25c8096819b 0xdb206dc4410985 0x110400a40dd8882 0x37e22084c6802b)) (q (w 0x182a070c4410bf9 0x178412240e387a6 0x156413a844e81cf 0x102075c5e30bc2) (w 0xbca076c0470ac2 0x32416582fb0636 0x68c0d280f3068a 0x13dc13b82790aa6)))) (q (q (q (w 0x159c2b482b90562 0x156c13a845081df 0x178c10f821d0146 0x3be2b484f701de) (w 0x3de32a80f1140d 0x113407980f10129 0x2562cf85a10a9a 0x11240d283df0135)) (q (w 0x111c13e409b8ab6 0x178c13e40f18bc6 0xac416580f308a2 0x153c2a6809508c2) (w 0x3f6252859f0b42 0xb8a07fc5f50151 0xeec1d282090036 0xb7c2d84101954e))) (q (q (w 0x3dc07741038036 0x28d40cd8043056a 0x4cc21681350206 0xe408080df00f2) (w 0x157c14082a5015a 0x1874023805900a2 0x1c2fa80a900d6 0xcc025805301b6)) (q (w 0x37a06dc07701da 0x25441038aa7093e 0x18742af80db0c26 0x3b4019804b00a6) (w 0x67402e40db80ee 0xf2400d85d903d2 0x176103861d03c2 0x8141a682670931))))) (q (q (q (q (w 0xb144d440df84a6 0x1a44ce804301b2 0x107420a841301be 0xb1452940d9840e) (w 0x36401b83d90012 0x14c27b800f00ba 0x125424b80270bea 0x18743098951040e)) (q (w 0x1a4133814880bb 0x10c500899d05d2 0x37e1ec803681b3 0x84419780ef8bca) (w 0x92c12980310036 0x17403e864b01b2 0x17d4054805309ee 0x25441038497004e))) (q (q (w 0x5aa00dc61d0c26 0x10c12a824b031a 0xd542008069133a 0x27841e483150a7a) (w 0x1ec03c842d0b62 0x254424a82070036 0x18740238613092e 0x9da00dc0270bea)) (q (w 0x17941ef8279039e 0x154c0d2806c80bb 0x111404d406d84f6 0x1a2036c06d088e) (w 0x144036407984a6 0x17942b4856709ee 0xa0415080310422 0x157c00380db0036)))) (q (q (q (w 0x1ac02384f700b2 0x12c2fa80a900a6 0x6e03b80ed0066 0x58c2878971045d) (w 0xad4021825300d2 0x159c27b805100ba 0xc410880330ad2 0x14c14086110542)) (q (w 0x172036c5f50152 0x1a202ec051020e 0x159c27b805d1236 0x17d405480530ad2) (w 0x52c051885e80bb 0x3cc16181d502d6 0x11c15b827d01ea 0x1ee02882870152))) (q (q (w 0x11c03d836510bd 0x69406485e480f7 0x11c27b807b00a6 0x184c4a8820700a6) (w 0xa1415c82210c3a 0x1ee02885f50152 0x7842f281a101bd 0x11c27b807b0a62)) (q (w 0x2544103849500a6 0x17404a861d0c26 0x1ac2b4856700a2 0xcc2fa80a900a6) (w 0x6c036861308b2 0x12c30e855f008e 0x3f200dc0ed00ee 0x154c078405d856a)))))))) (q (q (q (q (q (q (q (w 0xad402e809b0bca 0x6c018824b0086 0x159c27b805900a2 0x2a4029806b0ad2) (w 0x1b430984590bea 0x1dc30e855f008e 0xc200dc0ed0096 0x29402ec2110496)) (q (w 0x17d4054801b00d7 0x1aa00dc0770096 0x12a035c04b04e2 0x21a4029406d8496) (w 0x6c03584f700f7 0x10a00dc04700ee 0x6c07f406b933a 0xbc01b401b80ee))) (q (q (w 0x36104800c805f 0x12a03ec2f907d9 0x12341fd830d0536 0x6c2af842f00ee) (w 0xc3c2d5840c812b 0xfec0f383a10b6a 0x194401b841b0966 0x12c02a829b078a)) (q (w 0xecc2fa8053014a 0x1dc04980ed091a 0x15604a801b0abe 0x154019809300f5) (w 0xf202ac077014a 0x15602a82250bea 0x247c14083b30065 0xc410881630452)))) (q (q (q (w 0x2a412980690496 0x1dc12a802d0bea 0x6e00d80550abe 0x15606080c500bd) (w 0xba02fc21101fd 0x6c025402f8836 0x25604f80a880ef 0xf3203bc07701d9)) (q (w 0x1141ac83870736 0x154405e83330c1a 0x5c176409b883a 0x1cbc28686d302ba) (w 0xdc0c780270702 0x1441e883d707aa 0x2f6301803c802f 0x3061d685970b79))) (q (q (w 0x31606980d10045 0x1622068c3d300fd 0x1da069c5a502f6 0x1fc02340d980fe) (w 0x894477805881b7 0x9fc00a809e81bf 0xdf402140158526 0x3b601b802d057e)) (q (w 0x99c034825500d5 0x2dc05180ea80d7 0x2a42f2821f043a 0x108c01b80ed0962) (w 0xba40f5800f146e 0xf1c2a5807700a2 0x16da051c03307a6 0xe8c1ac80b785f2))))) (q (q (q (q (w 0x21aa075c54b00ee 0x16e40f481d302b2 0x10b405184e701d6 0x1840dc82070b0a) (w 0x30c246894f0922 0x152c03b84fd08b2 0x12402283c70c36 0xc2030c02700d6)) (q (w 0x12403483a71252 0x2a402e800880d7 0xdc1e884fd0bea 0xcc04e806f0846) (w 0x1ac44e81430006 0xf4435a854b00ee 0xc2118033006e 0x227404e814300de))) (q (q (w 0x152c03b806100d6 0x2dc1fd4003804e 0x1dc029802f00bb 0xca017c0390a96) (w 0xbe35a802f00c6 0xc42fa824b0149 0xca017c02f00be 0xe4017848d129a)) (q (w 0x9c2a580770006 0xbe45a80388007 0x17e023892d004d 0x148a030c3850165) (w 0x281427982f50b8a 0x12344e583fb0232 0x20c0294063913a 0x1be06582ca80d7)))) (q (q (q (w 0x143a041c0cd0825 0x27610a8025044e 0x13dc2b481610a19 0xc4419a84b28147) (w 0xe9c01f83fb0112 0xfe20d848d0096 0x12ec0a2830f0259 0x16c03084e909e6)) (q (w 0xd1a02dc41b07f6 0x2ae1f881f30156 0x12a059c25d0095 0x94c02540b784ce) (w 0x2d629b80b48187 0xe2038c5f500e1 0x155422188e5016a 0x16402084a50bca))) (q (q (w 0xc40298043041e 0x24c03a804700ee 0x2e401c40b58be2 0xb8205cc0590082) (w 0xca4381866f02f2 0x14402f83e107be 0x1dc02380270702 0x247405c833f00a6)) (q (w 0x10402180b5004e 0x11c03b84050062 0x17e06185f10126 0x238c1ca813d05fd) (w 0xb447b8052816b 0xcc02c818f0173 0x75c25780228197 0xf5c1ea802d016a)))))) (q (q (q (q (q (w 0x34c1c0891d002e 0x83c06580270132 0x24c03b80310086 0x17c019835f0072) (w 0x17c403a804700b2 0x5e02582530082 0xc6414d82cd0259 0x2dc02d88ab015a)) (q (w 0x187c246841b037a 0x9c00b80750096 0x10c107806a8047 0x8c01380470062) (w 0x83c03d40238186 0x16e04980310086 0x16c0c088c70071 0x8e011809300ee))) (q (q (w 0xcc246841b00b9 0x5c03b80470046 0xe200bc0b30be2 0x53a011c041135a) (w 0x12c30e85a70afa 0x14440ac800c80b7 0xad4298896502de 0x12402185f50152)) (q (w 0x12c00b805b0036 0x94c02d80850126 0x3602580170092 0x18c14f83c50535) (w 0x124006848d0836 0x5c298804b0c3a 0x16405c8032801b 0x12c006803104ce)))) (q (q (q (w 0x7c06380e88093 0xfc449c816505fe 0x2c4317846b08de 0xb404080a8803f) (w 0xc400d80470126 0x14c2fa804b00a2 0x484133805b00bb 0x225407c800f0b1e)) (q (w 0x3402481a10d1e 0x12c00b861d0a62 0x12c0018046801b 0x10c353805c8007) (w 0xc42fa80a90422 0x340038253005a 0x99c02580170be2 0x14a003c0b30096))) (q (q (w 0xdc01680cf124e 0x83c38b8032801b 0x1c0064017806e 0x21428540078086) (w 0x94c05b8006801b 0x99c01640078096 0x92c00380708093 0x6c286405b8096)) (q (w 0x1c03481630be2 0xc4049805b0096 0x6e025824b0be2 0x1dc00384ff00d1) (w 0x16e2f880310126 0x14c2fa83d30011 0x17c404980330036 0x8fc0d1806e80bb))))) (q (q (q (q (w 0xc0c170834504fa 0xf8428685b702b6 0xd942aa405f87be 0x28c02f40638b3e) (w 0x267401381a10072 0x194401b806300a2 0x31c19b405f856a 0xb402f85e480c7)) (q (w 0x17d405280a904be 0x6c021800700d2 0x17e025805b00ba 0xdc47182f90135) (w 0xb40c88057011a 0x8c53a825f0a1a 0x12c02d805f0082 0x1a400d804300ba))) (q (q (w 0x24c03b8059000e 0x6e2f88053008e 0x247c01c81c30059 0x8e0b1821110da) (w 0x2fc09481690471 0xecc151889d0b06 0x12c1508007091a 0xdc124802e80af)) (q (w 0xc02183d303fa 0x15c016806d0066 0x17c4023807704be 0x6c02d80530096) (w 0x9c01f80ee8007 0x1b402180a5055a 0x10402e825f0bea 0x1a402380930006)))) (q (q (q (w 0x1c02d85f100a6 0x152001c04b0036 0x170404b809106a6 0x189c0ff82c70282) (w 0x2a42df809e800f 0x174c10388bd0046 0x14bc1e380070bb6 0x189c03488c10072)) (q (w 0xdc01680b1007a 0x1e00180930066 0x50409b85bf012d 0x14642c0803b01f6) (w 0x27c40c385d3030a 0x14bc1e382c5065a 0x169c01c81dd0e12 0x94c03480071182))) (q (q (w 0xcc01680370162 0xc313803d0062 0x6e2fc8076800f 0x5a003c0070095) (w 0x21446b40178126 0x169c35f80690022 0xdc021804b002e 0x1c0188033005a)) (q (w 0x38c04f808a800f 0xf4c231807c8023 0x108c1e3808306ae 0x4200bc52f0666) (w 0x1c01e80170162 0xc01680330062 0x460668414800f 0x169c03f813f0e11))))))) (q (q (q (q (q (q (w 0x8e12a804a802f 0xf44011891d0085 0x2dc034402f806e 0xc401780068077) (w 0xda017c0930066 0xbe0178017802e 0x242c48d86010019 0xe401983d1007a)) (q (w 0x15ec48b400d8006 0x860338020807f 0x3427d84f9007e 0xcc1e8803d1182) (w 0xec00180850072 0xbc0118043041e 0x3601b8031000e 0xc40b180930729))) (q (q (w 0x13ec27c8020805f 0xfc0b188c110da 0xf401780d10043 0xc11980390062) (w 0xee231894a805f 0x14c406b80d50022 0x109c01e802f00d2 0x8c021820f0006)) (q (w 0x1c0068233010a 0x272003c0330062 0x75c2f281f90602 0xfc41808024801b) (w 0xf412a802d0162 0x10c10a82130bc6 0xc40258003041e 0xc018803d03f2)))) (q (q (q (w 0xae40eb82d68047 0x24fc1eb83d5060e 0xc27a803d00a2 0xc01e80310602) (w 0xc018803d03f2 0xf5c01283f4805f 0x9c011802e807f 0x5a003c0070066)) (q (w 0x164236837f141e 0xf200bc003007a 0xda011c00301be 0xfb2017c0a713f6) (w 0x84c10a8301004a 0x1b2c0b183950bc6 0x1e4012c4f508da 0xc01e8059004e))) (q (q (w 0xfa029c031002e 0x181c14683010d12 0xc01e805908da 0x12402c80b1003e) (w 0x9403480530086 0xcfc01e80590062 0x1c0018017004e 0x34401140178066)) (q (w 0xe404280690042 0x7e0018033007a 0x164236897b0059 0xc01c803d0066) (w 0x5c018801f04ce 0x2aa003c04b000e 0xc041f2800d01ce 0x1442ba856f0c06))))) (q (q (q (q (w 0x1c02080330062 0x174a003c003007a 0x3a006c3c70a5e 0x7fc05089550402) (w 0x10bc0e18a3f008a 0x256c04f40178a5e 0xf1c4e38900803f 0x86313852f002e)) (q (w 0x28642da88b30829 0x169c1a088f3126e 0x8e20d85310686 0x176c0ff81410375) (w 0x8448081d1039a 0x10bc29783c7002e 0x860e0850c802f 0xc401e80010151))) (q (q (w 0x252012c5f90006 0x9403b895b0002 0xc02c8031007a 0xf6001803c8003) (w 0x2f201fc00301c1 0x6c00f40038006 0x9411180468037 0xf4028800707c6)) (q (w 0x600084cd0062 0x1942768573048d 0x12f40a086270836 0x7e1108000800f) (w 0x2012c24b0001 0x97c000403184ba 0x1a7c04384a28093 0x97400b4053803e)))) (q (q (q (w 0x16bc01a40178002 0xc9c002892501ba 0x138405785b5097a 0x10bc199860d10fa) (w 0x6cc1e440058002 0x82401188950052 0xd240d840238a62 0x293c4ec8073070a)) (q (w 0x15740f289f10a56 0x69c4ca83fb136a 0x401185a70836 0x2c19a84128047) (w 0x81c4f0838309ae 0x189c20d80231202 0xa72014c0010b4e 0x401180290916))) (q (q (w 0x5e31380168047 0x200fc01f0055 0xc9c0004029809e 0xd60db80008057) (w 0x2005c00b0001 0x1be40344001802a 0x9402182b50062 0x11a00ac0270152)) (q (w 0x9402185f9133a 0x9c00a803100d2 0x12402540158096 0xc6018804a804f) (w 0x16dc47c82ef00c5 0xad423985e51212 0x11c0498309007a 0x2a405280d900fe)))))) (q (q (q (q (q (w 0x9c01680690086 0xd1c474404f807a 0x31c14382b90192 0xc244be847302e2) (w 0x14415a823d11f2 0x10c052804f007a 0x2a4013802d004a 0x12c018806900b2)) (q (w 0x265409584ec809f 0x106c06680bb0022 0x5c2c080228023 0xfc20d802b002a) (w 0x13c31380270022 0x215c01b4011804a 0x10c05282b50022 0x2a4013802d004a))) (q (q (w 0x9402540118096 0x4400d80588047 0x27c008401b807a 0xcd44928416807f) (w 0x2c0d78000809f 0x23c007802b009e 0x940d3841b000e 0x5400b8011004e)) (q (w 0x243402140018036 0xdc25883d9004a 0x9c016803f0002 0x1d2406d40018096) (w 0x2942814007810a 0x3e01e83d108da 0x11b400a8a0f06fd 0xf4000803300b2)))) (q (q (q (w 0x10c024802d005e 0x1c0008033004a 0x22d2003c03d0002 0xcc03f804700ee) (w 0x5412480390002 0x27c0044007800e 0xf44012807f0126 0x40198007006e)) (q (w 0x9c402940078096 0xe45078037001e 0x1c00a80590c66 0x15e42bd80010066) (w 0xf4028802300ee 0xcc01d80068013 0x189c0068001010a 0x1dc2d3855f0012))) (q (q (w 0x1a004c03d002a 0x40048033147a 0x104000c04b007a 0x1c2b7803c800f) (w 0x1c009803c8013 0x257c0148004801b 0x12f40228089006a 0xc424e887d0092)) (q (w 0x190c0b94005802a 0x13ec1448287068a 0x1814234846709f2 0x1401b80030ca2) (w 0xad400681f500b2 0x152c0128043014a 0x2a42b7803100d2 0x1c01e805100fe))))) (q (q (q (q (w 0x56407240038096 0xbe403085130692 0x2c301845907f6 0x3402c841b034e) (w 0x742b780250032 0x5403f80310006 0x16003803d0002 0x13e427d80c512d9)) (q (w 0x7d4012804311d2 0xdc25883d90182 0x2a42b78069000a 0x1fc01880030072) (w 0xe0258007007a 0xcc2b78a3d00fd 0x17e4003803d0006 0x16f2002c0470007))) (q (q (w 0x13433b83690722 0xdcc550897d0516 0x9cc30186d305e2 0x14000809300ea) (w 0xf40288009000e 0x1b4a005c0950006 0x1d413986030886 0x1400380930016)) (q (w 0x40018009007a 0x119c010801e800f 0x24c4668aa108d2 0x2400280070016) (w 0xc000803d00a2 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h63 h64 h92 h114 h125 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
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
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2473645 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4117,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1198,(R (R Z2167 u105 105) u122 122),Z3178⟩,⟨Z315,Z1481,Z2358,Z3823⟩,⟨(R Z628 u69 69),Z1704,(R u57 Z2505 57),Z3963⟩,⟨Z933,(R u70 Z1935 70),Z2783,Z4040⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4137 u60 60),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1269,Z2253,Z3307⟩,⟨(R u65 Z399 65),Z1520,Z2382,Z3909⟩,⟨Z686,Z1752,Z2630,Z3984⟩,⟨Z1013,(R u71 Z2002 71),(R u63 Z2821 63),Z4059⟩⟩,⟨⟨⟨Z161,(R Z4165 u60 60),Z161,Z161⟩,(R (R (R Z1346 u28 28) u59 59) u155 155),Z2276,Z3375⟩,⟨Z468,Z1562,Z2421,Z3927⟩,⟨Z775,Z1800,(R Z2694 u114 114),Z4004⟩,⟨(R u6 Z1074 6),Z2045,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4078⟩⟩,⟨⟨(R u7 Z285 7),(R u92 Z1414 92),Z2333,Z3517⟩,⟨Z519,(R u92 Z1625 92),Z2469,Z3945⟩,⟨(R u50 Z858 50),Z1860,(R u50 Z2754 50),Z4022⟩,⟨(R u71 Z1144 71),(R u57 Z2083 57),(R u57 Z2927 57),(R Z4097 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4121,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1207,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u7 (R u6 Z319 6) 7),Z1490,Z2362,Z3896⟩,⟨(R u6 Z647 6),Z1721,(R u50 Z2560 50),Z3970⟩,⟨Z945,(R u70 Z1947 70),(R Z2801 u114 114),(R Z4045 u60 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4143,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),Z2257,(R Z3313 u127 127)⟩,⟨Z425,Z1526,(R u63 Z2388 63),(R Z3913 u32 32)⟩,⟨(R u71 Z714 71),Z1768,(R (R Z2644 u113 113) u123 123),(R Z3989 u32 32)⟩,⟨Z1034,Z2011,Z2838,(R Z4064 u32 32)⟩⟩,⟨⟨(R u6 Z255 6),(R (R Z1374 u89 89) u123 123),(R (R Z2297 u61 61) u173 173),Z3382⟩,⟨Z478,Z1571,(R Z2433 u127 127),Z3931⟩,⟨Z787,(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2699 u114 114),Z4008⟩,⟨(R u70 Z1095 70),Z2059,Z2893,Z4082⟩⟩,⟨⟨(R u7 Z296 7),(R u92 Z1419 92),Z2339,Z3602⟩,⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z1637,Z2482,Z3950⟩,⟨(R Z894 u114 114),(R Z1874 u5 5),(R u50 Z2760 50),Z4027⟩,⟨(R u71 Z1152 71),Z2126,(R u92 Z3096 92),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4127,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1223 57),Z2214,(R u125 Z3194 125)⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1502 u32 32),Z2369,Z3901⟩,⟨(R u6 Z653 6),(R Z1742 u114 114),(R (R (R u50 Z2566 50) u58 58) u178 178),(R Z3974 u60 60)⟩,⟨Z952,(R u7 Z1962 7),Z2807,(R Z4050 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4154,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),Z2261,Z3319⟩,⟨Z437,Z1533,(R u63 Z2394 63),Z3917⟩,⟨(R u71 Z726 71),Z1778,Z2680,Z3993⟩,⟨Z1043,Z2022,(R Z2853 u127 127),Z4068⟩⟩,⟨⟨(R u70 Z272 70),(R u92 Z1405 92),(R (R Z2302 u61 61) u173 173),Z3412⟩,⟨Z490,(R Z1585 u127 127),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3935⟩,⟨(R Z814 u145 145),Z1837,Z2707,Z4012⟩,⟨(R u70 Z1103 70),(R u57 Z2067 57),Z2904,(R Z4087 u60 60)⟩⟩,⟨⟨(R u71 Z303 71),Z1428,Z2343,Z3651⟩,⟨Z590,(R u1 Z1658 1),Z2486,(R Z3954 u32 32)⟩,⟨Z900,(R u6 Z1912 6),(R u50 Z2765 50),Z4032⟩,⟨Z1163,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u125 (R u121 Z3136 121) 125),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4132,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1231 57),(R Z2221 u123 123),Z3303⟩,⟨(R u1 Z379 1),Z1512,Z2377,Z3905⟩,⟨(R u70 Z670 70),Z1746,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3980⟩,⟨(R u92 Z985 92),(R u71 Z1991 71),(R u63 Z2815 63),Z4054⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4159 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1320 u89 89) u122 122),Z2266,Z3327⟩,⟨Z457,(R u63 Z1550 63),Z2412,Z3921⟩,⟨Z739,Z1794,Z2690,Z3997⟩,⟨Z1057,Z2034,(R Z2858 u127 127),Z4073⟩⟩,⟨⟨(R u70 Z277 70),(R u92 Z1410 92),Z2329,Z3446⟩,⟨Z510,(R u92 Z1618 92),Z2464,Z3941⟩,⟨Z845,Z1847,(R (R Z2725 u61 61) u181 181),Z4018⟩,⟨(R u7 Z1124 7),(R u57 Z2076 57),Z2909,(R Z4092 u32 32)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1451 u61 61) u157 157),Z2351,Z3696⟩,⟨(R Z602 u5 5),Z1693,(R u57 (R u50 Z2496 50) 57),Z3959⟩,⟨Z913,(R u6 Z1921 6),(R u50 Z2770 50),Z4036⟩,⟨(R Z1184 u32 32),Z2161,(R u125 (R u121 Z3149 121) 125),Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4118,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1200,(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 (R u6 Z316 6) 7),Z1486,Z2359,Z3854⟩,⟨(R u6 Z638 6),(R u50 Z1705 50),(R u50 Z2547 50),Z3964⟩,⟨Z937,(R u70 Z1938 70),Z2793,Z4042⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4138,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1274,Z2254,Z3308⟩,⟨(R u65 Z405 65),Z1522,Z2383,Z3910⟩,⟨(R u7 Z691 7),Z1754,(R (R Z2641 u113 113) u123 123),Z3986⟩,⟨Z1019,(R u71 Z2003 71),(R u63 Z2823 63),(R Z4060 u60 60)⟩⟩,⟨⟨Z164,(R (R (R Z1347 u28 28) u59 59) u155 155),Z2281,Z3376⟩,⟨Z469,Z1563,(R Z2429 u127 127),Z3928⟩,⟨Z781,(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2695 u114 114),Z4005⟩,⟨(R u6 Z1076 6),Z2048,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4079⟩⟩,⟨⟨(R u7 Z286 7),(R u92 Z1416 92),Z2335,Z3521⟩,⟨Z521,Z1628,Z2470,Z3946⟩,⟨(R u50 Z860 50),Z1864,Z2755,Z4023⟩,⟨(R u71 Z1146 71),Z2117,(R u57 Z2928 57),(R Z4098 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4123,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1210,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u125 Z3187 125)⟩,⟨(R u71 (R u70 Z342 70) 71),Z1491,Z2366,Z3897⟩,⟨(R u6 Z648 6),Z1724,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3971⟩,⟨Z947,(R u70 Z1949 70),(R Z2802 u114 114),Z4046⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4144 u60 60),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),Z2258,(R Z3314 u127 127)⟩,⟨Z431,Z1529,Z2389,(R Z3914 u32 32)⟩,⟨(R u71 Z717 71),Z1769,(R (R Z2646 u113 113) u123 123),(R Z3990 u32 32)⟩,⟨Z1035,Z2016,Z2839,Z4065⟩⟩,⟨⟨(R u6 Z256 6),(R u92 Z1402 92),(R (R Z2299 u61 61) u173 173),Z3384⟩,⟨Z480,(R Z1582 u127 127),(R Z2434 u127 127),Z3932⟩,⟨Z792,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2700,(R Z4009 u60 60)⟩,⟨(R u70 Z1097 70),Z2060,Z2894,Z4084⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u92 Z1420 92),Z2340,Z3603⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z1640,Z2483,Z3951⟩,⟨(R Z895 u114 114),(R Z1875 u5 5),Z2761,Z4028⟩,⟨(R u71 Z1153 71),Z2135,(R u92 Z3097 92),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4128,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1225 57),(R (R Z2217 u105 105) u123 123),(R Z3210 u122 122)⟩,⟨(R u1 Z373 1),Z1508,Z2371,Z3902⟩,⟨(R u70 Z661 70),(R Z1743 u114 114),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3975⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R u7 Z1971 7),(R u63 Z2808 63),Z4051⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4155 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 Z1306 92),Z2262,Z3320⟩,⟨Z440,Z1534,(R u63 Z2399 63),Z3918⟩,⟨(R u71 Z730 71),Z1780,Z2681,Z3994⟩,⟨(R Z1051 u69 69),Z2023,(R Z2854 u127 127),Z4069⟩⟩,⟨⟨(R u70 Z273 70),(R u92 Z1406 92),(R u125 Z2305 125),Z3417⟩,⟨Z493,(R Z1586 u127 127),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3936⟩,⟨(R u65 Z821 65),Z1839,Z2710,Z4015⟩,⟨Z1105,(R u57 Z2070 57),Z2906,Z4088⟩⟩,⟨⟨(R u71 Z308 71),Z1433,Z2345,Z3661⟩,⟨Z596,(R Z1661 u161 161),Z2487,Z3956⟩,⟨Z903,(R u6 Z1914 6),(R u50 Z2766 50),Z4033⟩,⟨Z1167,(R (R Z2142 u58 58) u170 170),(R u125 (R u121 Z3137 121) 125),Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4134,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1232 57),Z2250,Z3304⟩,⟨(R u1 Z386 1),Z1513,Z2379,Z3906⟩,⟨(R u70 Z676 70),Z1747,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3981⟩,⟨(R u92 Z986 92),(R u71 Z1993 71),(R u63 Z2817 63),Z4055⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4160,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1322,Z2267,Z3353⟩,⟨Z460,(R u63 Z1552 63),Z2413,Z3922⟩,⟨Z746,Z1795,Z2691,Z3998⟩,⟨(R u6 Z1063 6),Z2040,Z2859,(R Z4074 u60 60)⟩⟩,⟨⟨(R u70 Z278 70),(R u92 Z1411 92),Z2330,Z3469⟩,⟨Z512,(R u92 Z1619 92),Z2465,Z3942⟩,⟨(R u50 Z849 50),Z1849,(R (R Z2726 u61 61) u181 181),(R Z4019 u32 32)⟩,⟨(R u7 Z1127 7),(R u57 Z2078 57),Z2910,(R Z4093 u32 32)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1453 u61 61) u157 157),Z2354,Z3746⟩,⟨Z607,(R u50 Z1696 50),(R u57 (R u50 Z2497 50) 57),Z3960⟩,⟨Z916,(R u6 Z1923 6),(R u50 Z2771 50),Z4037⟩,⟨(R Z1187 u32 32),(R (R Z2164 u105 105) u122 122),(R u125 (R u121 Z3150 121) 125),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4119,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1202,Z2170,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 (R u6 Z317 6) 7),Z1487,Z2360,Z3866⟩,⟨(R u6 Z641 6),(R u50 Z1707 50),(R u50 Z2548 50),Z3968⟩,⟨Z939,(R u70 Z1944 70),Z2794,Z4043⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4141,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1275,Z2255,Z3309⟩,⟨Z421,Z1523,(R u63 Z2385 63),Z3911⟩,⟨(R u7 Z697 7),Z1760,(R (R Z2642 u113 113) u123 123),Z3987⟩,⟨Z1022,(R u71 Z2004 71),(R u63 Z2824 63),Z4061⟩⟩,⟨⟨Z188,(R u92 Z1353 92),Z2283,Z3378⟩,⟨Z474,Z1565,(R Z2431 u127 127),Z3929⟩,⟨Z784,(R (R Z1821 u44 44) u164 164),(R Z2696 u114 114),Z4006⟩,⟨(R u6 Z1077 6),Z2051,Z2888,Z4080⟩⟩,⟨⟨(R u7 Z292 7),(R u92 Z1417 92),Z2336,Z3524⟩,⟨Z527,Z1629,Z2472,Z3947⟩,⟨(R u50 Z863 50),Z1866,(R u50 Z2758 50),Z4024⟩,⟨(R u71 Z1148 71),Z2122,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R (R Z4099 u32 32) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4124,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1213,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u125 Z3192 125)⟩,⟨(R u71 (R u70 Z343 70) 71),Z1499,Z2367,Z3899⟩,⟨(R u6 Z650 6),Z1730,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3972⟩,⟨Z950,(R u70 Z1950 70),(R Z2804 u114 114),Z4048⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4145,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),Z2259,Z3317⟩,⟨Z433,Z1530,(R u63 Z2390 63),Z3915⟩,⟨(R u71 Z721 71),Z1775,Z2678,Z3991⟩,⟨Z1037,Z2017,Z2844,Z4066⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u92 Z1403 92),(R (R Z2300 u61 61) u173 173),Z3385⟩,⟨Z481,(R Z1583 u127 127),Z2435,(R Z3933 u60 60)⟩,⟨(R u1 Z798 1),Z1826,Z2703,(R Z4010 u60 60)⟩,⟨(R u70 Z1099 70),Z2061,Z2896,Z4085⟩⟩,⟨⟨(R u71 Z301 71),(R u92 Z1421 92),Z2341,Z3613⟩,⟨(R u92 Z556 92),(R u1 Z1647 1),Z2484,Z3952⟩,⟨(R Z896 u114 114),(R Z1900 u69 69),Z2762,(R Z4029 u60 60)⟩,⟨(R u71 Z1155 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u92 Z3098 92),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4129 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1226 57),(R (R Z2219 u105 105) u123 123),Z3301⟩,⟨(R u1 Z376 1),Z1509,Z2372,Z3903⟩,⟨(R u70 Z664 70),(R Z1744 u114 114),Z2594,Z3976⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),(R Z1979 u167 167),(R u63 Z2811 63),Z4052⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4156,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 Z1307 92),Z2263,Z3321⟩,⟨Z442,(R u63 Z1547 63),Z2409,Z3919⟩,⟨(R u71 Z732 71),Z1786,Z2682,Z3995⟩,⟨(R Z1053 u69 69),Z2025,(R Z2856 u127 127),Z4071⟩⟩,⟨⟨(R u70 Z274 70),(R u92 Z1407 92),(R u125 Z2318 125),Z3441⟩,⟨Z504,(R u92 Z1614 92),Z2462,Z3939⟩,⟨(R u65 Z830 65),Z1842,(R (R Z2721 u61 61) u181 181),Z4016⟩,⟨Z1110,(R u57 Z2072 57),Z2907,(R Z4090 u32 32)⟩⟩,⟨⟨(R u71 Z309 71),Z1445,Z2346,Z3665⟩,⟨Z599,(R u65 Z1670 65),(R u57 (R u50 Z2490 50) 57),Z3957⟩,⟨Z905,(R u6 Z1915 6),Z2767,Z4034⟩,⟨Z1170,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u125 (R u121 Z3138 121) 125),Z4109⟩⟩⟩,⟨⟨⟨⟨Z35,Z4135,Z35,Z35⟩,(R u57 Z1234 57),Z2251,Z3305⟩,⟨(R Z391 u137 137),Z1518,Z2380,Z3907⟩,⟨(R u70 Z677 70),Z1748,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3982⟩,⟨(R u92 Z992 92),(R u71 Z1994 71),Z2818,Z4057⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4162 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1344 u28 28) u59 59) u155 155),Z2268,Z3372⟩,⟨Z463,(R u63 Z1553 63),Z2415,Z3923⟩,⟨Z752,Z1798,Z2692,Z3999⟩,⟨(R u6 Z1067 6),Z2042,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4075⟩⟩,⟨⟨(R u70 Z279 70),(R u92 Z1412 92),Z2331,Z3470⟩,⟨Z513,(R u92 Z1620 92),Z2466,Z3943⟩,⟨(R u50 Z854 50),Z1850,(R Z2749 u113 113),Z4020⟩,⟨(R u71 Z1139 71),(R u57 Z2080 57),Z2911,(R Z4094 u32 32)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1454 u61 61) u157 157),Z2356,Z3749⟩,⟨Z610,Z1698,(R u57 Z2499 57),Z3961⟩,⟨Z928,(R u6 Z1924 6),Z2781,Z4038⟩,⟨Z1191,(R Z2165 u105 105),(R (R u125 Z3155 125) u127 127),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4120 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1204,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 (R u6 Z318 6) 7),Z1488,Z2361,Z3868⟩,⟨(R u6 Z642 6),(R u50 Z1710 50),(R u50 Z2551 50),Z3969⟩,⟨Z942,(R u70 Z1946 70),(R Z2800 u114 114),Z4044⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4142,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1277,Z2256,Z3310⟩,⟨Z424,Z1525,Z2387,Z3912⟩,⟨(R u7 Z700 7),Z1763,(R Z2643 u113 113),Z3988⟩,⟨(R Z1027 u5 5),Z2005,Z2833,Z4063⟩⟩,⟨⟨Z189,(R u92 Z1356 92),Z2294,Z3380⟩,⟨Z477,Z1566,(R Z2432 u127 127),Z3930⟩,⟨Z786,(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2697 u114 114),Z4007⟩,⟨(R u70 Z1086 70),Z2054,Z2889,Z4081⟩⟩,⟨⟨(R u7 Z295 7),(R u92 Z1418 92),Z2337,Z3546⟩,⟨Z528,(R u92 Z1630 92),Z2474,Z3948⟩,⟨Z876,Z1869,(R u50 Z2759 50),Z4026⟩,⟨(R u71 Z1150 71),Z2124,Z3095,(R Z4100 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1220 57),(R (R Z2196 u59 59) u171 171),(R u125 Z3193 125)⟩,⟨(R u71 (R u70 Z344 70) 71),Z1500,Z2368,Z3900⟩,⟨(R u6 Z651 6),Z1741,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R Z3973 u60 60)⟩,⟨Z951,(R u70 Z1951 70),Z2806,Z4049⟩⟩,⟨⟨⟨Z88,Z4153,Z88,Z88⟩,(R (R Z1294 u58 58) u154 154),Z2260,Z3318⟩,⟨Z434,Z1531,(R u63 Z2392 63),Z3916⟩,⟨(R u71 Z723 71),Z1777,Z2679,Z3992⟩,⟨Z1041,Z2019,Z2845,Z4067⟩⟩,⟨⟨(R u70 Z271 70),(R u92 Z1404 92),(R (R Z2301 u61 61) u173 173),Z3386⟩,⟨Z484,(R Z1584 u127 127),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3934 u60 60)⟩,⟨(R u1 Z811 1),Z1828,Z2704,Z4011⟩,⟨(R u70 Z1102 70),Z2063,Z2897,Z4086⟩⟩,⟨⟨(R u71 Z302 71),(R u92 Z1422 92),Z2342,Z3644⟩,⟨(R u92 Z565 92),(R u1 Z1649 1),Z2485,(R Z3953 u32 32)⟩,⟨Z898,(R Z1901 u69 69),(R u50 Z2764 50),Z4030⟩,⟨(R u71 Z1156 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3099 u122 122) u123 123),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4130,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1229 57),(R (R Z2220 u105 105) u123 123),Z3302⟩,⟨(R u1 Z377 1),Z1510,Z2374,Z3904⟩,⟨(R u70 Z667 70),(R Z1745 u114 114),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3979⟩,⟨(R u92 Z979 92),(R u71 Z1988 71),(R u63 Z2814 63),Z4053⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4158,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 Z1309 92),Z2265,Z3323⟩,⟨Z443,(R u63 Z1549 63),Z2410,Z3920⟩,⟨Z735,Z1789,Z2683,Z3996⟩,⟨(R Z1056 u69 69),Z2028,(R Z2857 u127 127),Z4072⟩⟩,⟨⟨(R u70 Z276 70),(R u92 Z1408 92),(R Z2324 u105 105),Z3445⟩,⟨Z507,Z1617,Z2463,Z3940⟩,⟨(R (R Z840 u89 89) u113 113),Z1846,(R (R Z2722 u61 61) u181 181),Z4017⟩,⟨(R u7 Z1116 7),(R u57 Z2074 57),Z2908,(R Z4091 u32 32)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1450 u61 61) u157 157),Z2348,Z3670⟩,⟨(R Z601 u5 5),(R u65 Z1673 65),(R u57 (R u50 Z2493 50) 57),Z3958⟩,⟨Z907,(R u6 Z1920 6),Z2768,(R Z4035 u32 32)⟩,⟨Z1176,Z2154,(R u125 (R u121 Z3148 121) 125),(R Z4110 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4136,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u57 Z1235 57),Z2252,Z3306⟩,⟨(R u65 Z396 65),Z1519,Z2381,Z3908⟩,⟨(R u70 Z679 70),Z1751,Z2626,Z3983⟩,⟨Z1000,(R u71 Z2000 71),(R u63 Z2820 63),Z4058⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4163,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z1345 u28 28) u59 59) u155 155),Z2273,Z3373⟩,⟨Z466,Z1561,Z2419,Z3924⟩,⟨(R Z760 u32 32),Z1799,Z2693,Z4000⟩,⟨(R u6 Z1073 6),Z2043,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4077 u32 32)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u92 Z1413 92),Z2332,Z3472⟩,⟨Z516,(R u92 Z1624 92),Z2468,Z3944⟩,⟨Z856,Z1851,Z2753,Z4021⟩,⟨(R u71 Z1142 71),(R u57 Z2081 57),(R u57 Z2926 57),(R Z4096 u32 32)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1475 u89 89),Z2357,Z3756⟩,⟨(R Z627 u69 69),(R u50 Z1701 50),(R u57 Z2502 57),Z3962⟩,⟨Z931,(R u6 Z1925 6),Z2782,Z4039⟩,⟨Z1196,(R (R Z2166 u105 105) u122 122),Z3158,Z4115⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
