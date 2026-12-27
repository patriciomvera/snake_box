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
private def s2475277 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 12080685108) (lf 286727) (lf 286727)) (lf 129205167038635) (lf 127007486173379) (lf 13355938164705535279146)) (node (node (lf 663569) (lf 13422960712) (lf 663569) (lf 663569)) (lf 864788446912512144) (lf 114912858317001) (lf 206716306915384)) (node (node (lf 120407060603027) (lf 128655343566906) (lf 120407060603027) (lf 120407060603027)) (lf 34638576115755) (lf 136904298930377) (lf 3260687)) (node (node (lf 3422871587) (lf 139653681234026) (lf 3422871587) (lf 3422871587)) (lf 140200686117023) (lf 9371954918371161129118) (lf 3490133))) (node (node (node (lf 73733) (lf 15704563818) (lf 73733) (lf 73733)) (lf 4094009381) (lf 972891882211803272) (lf 68727060930637)) (node (node (lf 10403111059) (lf 100066832859176) (lf 10403111059) (lf 10403111059)) (lf 11363446580124630417428) (lf 102157552558725185994768402) (lf 141304358887615)) (node (node (lf 237589) (lf 116561655005256) (lf 237589) (lf 237589)) (lf 33539064504349) (lf 122060489179290) (lf 3178785)) (node (lf 6641602578041397330052) (lf 11806208974138999439392) (lf 843875) (lf 3424613))) (node (node (node (lf 9740205138888510980100) (lf 12483354682) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228259887) (lf 663629) (lf 69826572574767)) (node (node (lf 47832447049751) (lf 105565196386356) (lf 47832447049751) (lf 47832447049751)) (lf 104465886920854) (lf 122610110881991) (lf 141304224555201)) (node (node (lf 6375596059) (lf 136353669906516) (lf 6375596059) (lf 6375596059)) (lf 139100906021021) (lf 1826911) (lf 3473717)) (node (lf 127005338443943) (lf 13356277955) (lf 1892455) (lf 3539315))) (node (node (node (lf 253969) (lf 917511) (lf 253969) (lf 253969)) (lf 16040452263) (lf 7449731143) (lf 1076488969238724782)) (node (node (lf 14564139159) (lf 117659958689846) (lf 14564139159) (lf 14564139159)) (lf 12953526455) (lf 66526963769429) (lf 3449251)) (node (node (lf 53330676293663) (lf 138553095848026) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956087) (lf 123710025195727) (lf 3547567)) (node (lf 6789194545579406164104) (lf 954875284611965060) (lf 8121016361) (lf 3506557)))) (node (node (node (node (lf 9518817198302440767492) (lf 12483338298) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 8486430125394151096454) (lf 131407411765419)) (node (node (lf 1712273) (lf 14630469649) (lf 1712273) (lf 1712273)) (lf 3557187603) (lf 941365585509941392) (lf 141303956054201)) (node (node (lf 120409073901723) (lf 139650460008506) (lf 120409073901723) (lf 120409073901723)) (lf 11584825526706189451290) (lf 9150593986187843240136) (lf 3178773)) (node (node (lf 11208532131) (lf 138555109113976) (lf 11208532131) (lf 11208532131)) (lf 140200551866543) (lf 6510338081) (lf 3490135))) (node (node (node (lf 1122437) (lf 16644087928) (lf 1122437) (lf 1122437)) (lf 12684992683) (lf 58829979607107) (lf 139104127639725)) (node (node (lf 46732801187861) (lf 116559507521576) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 5973385237) (lf 140754603065534)) (node (node (lf 12684861595) (lf 126457259802696) (lf 12684861595) (lf 12684861595)) (lf 35738221977645) (lf 8389353557) (lf 3227943)) (node (lf 1368103) (lf 141300197630113) (lf 7181492323) (lf 3441003))) (node (node (node (lf 368657) (lf 13422878792) (lf 368657) (lf 368657)) (lf 7449468971) (lf 15906480331) (lf 69826438324271)) (node (node (lf 12282159251) (lf 119858847760436) (lf 12282159251) (lf 12282159251)) (lf 66524279136309) (lf 122060287959190) (lf 1157564759124213952)) (node (node (lf 10805829787) (lf 123159664394326) (lf 10805829787) (lf 10805829787)) (lf 139101174472877) (lf 69825498701911) (lf 3424567)) (node (lf 127005875298467) (lf 1613893) (lf 15973802182) (lf 3424633))) (node (node (node (lf 647199) (lf 16912449543) (lf 647199) (lf 647199)) (lf 35737416622121) (lf 14966989007) (lf 7584210993)) (node (node (lf 14564139169) (lf 128655075131446) (lf 14564139169) (lf 14564139169)) (lf 16711622839) (lf 119311441764553) (lf 3383707)) (node (node (lf 12953329823) (lf 15033303136) (lf 12953329823) (lf 12953329823)) (lf 69823216705583) (lf 140202833862871) (lf 3342661)) (node (lf 828759099802173576) (lf 56630687899719) (lf 991305) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 14228168788) (lf 1204359) (lf 1204359)) (lf 1053944579064422562) (lf 5973286921) (lf 130857655943338)) (node (node (lf 5570207763) (lf 917521) (lf 5570207763) (lf 5570207763)) (lf 3959840787) (lf 6107603027) (lf 17249050861)) (node (node (lf 981886983952629915) (lf 119859653066816) (lf 981886983952629915) (lf 981886983952629915)) (lf 104466222637210) (lf 6107586587) (lf 3162391)) (node (lf 1351717) (lf 7084410014100092207262) (lf 141302345490641) (lf 3318163))) (node (node (node (lf 73735) (lf 17046741118) (lf 73735) (lf 73735)) (lf 15906250925) (lf 120410282221763) (lf 138554371571884)) (node (node (lf 12147925139) (lf 126455112319016) (lf 12147925139) (lf 12147925139)) (lf 11437260579666835947542) (lf 1761367) (lf 141304359002361)) (node (node (lf 846764701413228692) (lf 138551887888456) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723839311901) (lf 6510256205) (lf 3195179)) (node (lf 56628540137507) (lf 9445602264933595480224) (lf 7181459491) (lf 3342703))) (node (node (node (lf 1286289) (lf 14362402902) (lf 1286289) (lf 1286289)) (lf 11879702699) (lf 1062963875027697860) (lf 131407411994831)) (node (node (lf 14429905047) (lf 12080513076) (lf 14429905047) (lf 14429905047)) (lf 35737953542185) (lf 1777753) (lf 3195139)) (node (node (lf 10671579287) (lf 136353804124246) (lf 10671579287) (lf 10671579287)) (lf 9298023808194401697948) (lf 52232909938767) (lf 3391803)) (node (lf 8486322024707295297670) (lf 97926090784102505085681668) (lf 130857387475110) (lf 3539321))) (node (node (node (lf 1695879) (lf 11275477032) (lf 1695879) (lf 1695879)) (lf 91882494582086001678942224) (lf 16040714443) (lf 203416228479026)) (node (node (lf 972878684649324680) (lf 139650191573046) (lf 972878684649324680) (lf 972878684649324680)) (lf 12953526441) (lf 15101272279) (lf 3195149)) (node (node (lf 15100813469) (lf 128658296356966) (lf 15100813469) (lf 15100813469)) (lf 106115691405495) (lf 122610245099727) (lf 3162443)) (node (lf 58827831877675) (lf 98531217785703672605851654) (lf 8121098281) (lf 3539327)))) (node (node (node (node (lf 1597587) (lf 15033171973) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 7969930299079227113608) (lf 8389501035)) (node (node (lf 5570256915) (lf 16912449553) (lf 5570256915) (lf 5570256915)) (lf 33538930286613) (lf 5839151171) (lf 210015244632158)) (node (node (lf 237595) (lf 12885819456) (lf 237595) (lf 237595)) (lf 1548349) (lf 14899962058) (lf 3162395)) (node (lf 3557105701) (lf 35738356260913) (lf 1153045214564909216) (lf 3490145))) (node (node (node (lf 1122439) (lf 12080701492) (lf 1122439) (lf 1122439)) (lf 8707709976289488486564) (lf 129207314768067) (lf 62129856929871)) (node (node (lf 7822230220957683957892) (lf 138549740404776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465954168998) (lf 12617996333166656897046) (lf 141304358969537)) (node (node (lf 4228128799) (lf 123159530176596) (lf 4228128799) (lf 4228128799)) (lf 106115557187757) (lf 8389402653) (lf 3211569)) (node (lf 96218610196643) (lf 5033746499) (lf 7315677221) (lf 3391859))) (node (node (node (lf 1417373) (lf 15033491552) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 7449747535) (lf 140203773452495)) (node (node (lf 12416376981) (lf 102266795671606) (lf 12416376981) (lf 12416376981)) (lf 101717107974313) (lf 53332287348809) (lf 3293443)) (node (node (lf 14966579351) (lf 126458467762266) (lf 14966579351) (lf 14966579351)) (lf 35738356244511) (lf 69825364418639) (lf 3375425)) (node (lf 3288670245) (lf 117111747322053) (lf 843817) (lf 3391869))) (node (node (node (lf 927837191354318982) (lf 12215001142) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751766697) (lf 8781650092566125297862) (lf 2072789)) (node (node (lf 50031738740763) (lf 117660227125306) (lf 50031738740763) (lf 50031738740763)) (lf 9150449853405433594024) (lf 123709622493385) (lf 3326221)) (node (node (lf 1335331) (lf 139653412798566) (lf 1335331) (lf 1335331)) (lf 106115691372719) (lf 140202699612319) (lf 3277139)) (node (lf 10994736874783114616866) (lf 118211393167559) (lf 59930565173291) (lf 1187973))))) (node (node (node (node (node (lf 286739) (lf 12214255621) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 127008023044291) (lf 13355929156955920744490)) (node (node (lf 1187977) (lf 14227767313) (lf 1187977) (lf 1187977)) (lf 3691421747) (lf 123709085573321) (lf 17249018073)) (node (node (lf 120409073885339) (lf 12483166266) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455804051498) (lf 15101272265) (lf 3293455)) (node (node (lf 6644097059) (lf 16643981424) (lf 6644097059) (lf 6644097059)) (lf 105015911309487) (lf 9371954918370892693662) (lf 3359063))) (node (node (node (lf 172037) (lf 917509) (lf 172037) (lf 172037)) (lf 7315234853) (lf 1663051) (lf 68727060930605)) (node (node (lf 84672462880915) (lf 102265856147496) (lf 84672462880915) (lf 84672462880915)) (lf 11363464594523139899412) (lf 1744981) (lf 141304358756543)) (node (node (lf 499741) (lf 117661166649416) (lf 499741) (lf 499741)) (lf 68723570860085) (lf 6510305365) (lf 3211553)) (node (lf 810740302977712260) (lf 141300197744801) (lf 876643) (lf 3424615))) (node (node (node (lf 13490266249) (lf 12885426183) (lf 13490266249) (lf 13490266249)) (lf 7449485359) (lf 893005) (lf 69826438324327)) (node (node (lf 10256632915856606773254) (lf 109963242962996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1515577) (lf 122610110881943) (lf 141303956119745)) (node (node (lf 4228112407) (lf 138552693194836) (lf 4228112407) (lf 4228112407)) (lf 106115557138605) (lf 53332690034775) (lf 3522869)) (node (lf 127005875314855) (lf 13624713411) (lf 61029808365639) (lf 3252619))) (node (node (node (lf 385041) (lf 1106032) (lf 385041) (lf 385041)) (lf 16040583343) (lf 7449862223) (lf 1144045712696787118)) (node (node (lf 10805747849) (lf 119858981978166) (lf 10805747849) (lf 10805747849)) (lf 136902151184567) (lf 66526426865737) (lf 3482023)) (node (node (lf 53330676293661) (lf 139652607492186) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956079) (lf 140202833862875) (lf 3391811)) (node (lf 828759099802173604) (lf 1630279) (lf 991345) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 12885991488) (lf 1204357) (lf 1204357)) (lf 837765199746654370) (lf 8486466154191170060422) (lf 130857723322570)) (node (node (lf 1204243) (lf 15033171985) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 1008921229322190992) (lf 140754200232120)) (node (node (lf 120409073868947) (lf 109964048269376) (lf 120409073868947) (lf 120409073868947)) (lf 11584834533905444192282) (lf 1794139) (lf 3195157)) (node (node (lf 11476967587) (lf 139654620758136) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 6510288929) (lf 3539287))) (node (node (node (lf 1220741) (lf 16912449541) (lf 1220741) (lf 1220741)) (lf 15906218155) (lf 12175256455500821782594) (lf 138554371817676)) (node (node (lf 10182836931262867980292) (lf 117659019165736) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1499191) (lf 12544182333624451366932) (lf 140754602934462)) (node (node (lf 10805813397) (lf 128656283091016) (lf 10805813397) (lf 10805813397)) (lf 35738221977629) (lf 6107602973) (lf 3309863)) (node (lf 30239321546787) (lf 7121298999747529801888) (lf 6913024067) (lf 3457387))) (node (node (node (lf 630801) (lf 14227767303) (lf 630801) (lf 630801)) (lf 4228243495) (lf 14027432133) (lf 69826438291535)) (node (node (lf 14429642899) (lf 123157382692916) (lf 14429642899) (lf 14429642899)) (lf 35737953558569) (lf 118761685827734) (lf 1157563659344150720)) (node (node (lf 10805829783) (lf 126458199326806) (lf 10805829783) (lf 10805829783)) (lf 139101174472861) (lf 53332690001951) (lf 3506487)) (node (lf 127005875364007) (lf 5704818755) (lf 15973802150) (lf 3449251))) (node (node (node (lf 9961593105864873607174) (lf 16912539772) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446959) (lf 16040730831) (lf 13577312605488510795824)) (node (node (lf 828750302433935496) (lf 12214730806) (lf 828750302433935496) (lf 828750302433935496)) (lf 106115288703145) (lf 14564384981) (lf 3211529)) (node (node (lf 15100813471) (lf 136354475212896) (lf 15100813471) (lf 15100813471)) (lf 69823216705567) (lf 123710025162911) (lf 3211591)) (node (lf 828759099802157192) (lf 47834057990211) (lf 991273) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 14362001413) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 110514274869385) (lf 1941613)) (node (node (lf 1812127763) (lf 1187952) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 5704933443) (lf 140754468831420)) (node (node (lf 2214830107) (lf 123158187999296) (lf 2214830107) (lf 2214830107)) (lf 855787295844155546) (lf 52232909840411) (lf 3211543)) (node (lf 29139809902627) (lf 9371810785588751483038) (lf 141302345375905) (lf 3342687))) (node (node (node (lf 188423) (lf 11274616839) (lf 188423) (lf 188423)) (lf 12684992677) (lf 129207314784459) (lf 1957999)) (node (node (lf 14295408787) (lf 128654135607336) (lf 14295408787) (lf 14295408787)) (lf 11437233557518980268054) (lf 52232775720983) (lf 141304359002337)) (node (node (lf 1302559) (lf 139651399532616) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 8389402709) (lf 3260715)) (node (lf 56628540203047) (lf 9445602264933327044768) (lf 893027) (lf 3408241))) (node (node (node (lf 1286277) (lf 14630469639) (lf 1286277) (lf 1286277)) (lf 11879702695) (lf 1695823) (lf 131407411994799)) (node (node (lf 118209782145171) (lf 136351522422836) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023605) (lf 53332287348821) (lf 3219847)) (node (node (lf 12819095707) (lf 138552827412566) (lf 12819095707) (lf 12819095707)) (lf 9298023808193998979228) (lf 69825364451415) (lf 3440955)) (node (lf 1384489) (lf 112713432342723) (lf 925799) (lf 3187075))) (node (node (node (lf 1433759) (lf 12080021521) (lf 1433759) (lf 1433759)) (lf 91882494649641645491191824) (lf 14966972615) (lf 2072825)) (node (node (lf 972878685320429704) (lf 105565599039546) (lf 972878685320429704) (lf 972878685320429704)) (lf 136902151184553) (lf 136903762043081) (lf 3244301)) (node (node (lf 123708011454621) (lf 15435956326) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405487) (lf 140202699612375) (lf 3178833)) (node (lf 58827831894059) (lf 113812943986883) (lf 7583899689) (lf 1089543)))) (node (node (node (node (lf 1597603) (lf 15033475168) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 936859236700815496) (lf 68726792478797)) (node (node (lf 82814444134824463330082835) (lf 16912621692) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 31339638464533) (lf 5839151123) (lf 210015244632126)) (node (node (lf 2214830101) (lf 136352327729216) (lf 2214830101) (lf 2214830101)) (lf 35738222026805) (lf 14899962010) (lf 3195163)) (node (lf 3557138469) (lf 11806208975238779568176) (lf 1153045214564843680) (lf 3514795))) (node (node (node (lf 1237127) (lf 12214255623) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 981897982156300482) (lf 62129856929839)) (node (node (lf 1237015) (lf 139649252048936) (lf 1237015) (lf 1237015)) (lf 104465954168982) (lf 12617969311018801217558) (lf 141304358772929)) (node (node (lf 6375612447) (lf 126458065109076) (lf 6375612447) (lf 6375612447)) (lf 106115557187741) (lf 8389304397) (lf 3375413)) (node (lf 100616656707747) (lf 5570617411) (lf 892965) (lf 3424627))) (node (node (node (lf 1679517) (lf 15435874311) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 5302214727) (lf 140203773452463)) (node (node (lf 14563860629) (lf 105565330604086) (lf 14563860629) (lf 14563860629)) (lf 12416639157) (lf 66526963769431) (lf 3326211)) (node (node (lf 14966841503) (lf 128657491050586) (lf 14966841503) (lf 14966841503)) (lf 69823350956091) (lf 69825364418591) (lf 3408193)) (node (lf 89462576903014139050622984) (lf 918844288368394372) (lf 8121098343) (lf 3416479))) (node (node (node (lf 139273) (lf 12482723857) (lf 139273) (lf 139273)) (lf 7084346957107568115856) (lf 53331750412361) (lf 2072757)) (node (node (lf 10404368998033204142098) (lf 119859250413626) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 15101272277) (lf 3162383)) (node (node (lf 2617548835) (lf 15704391786) (lf 2617548835) (lf 2617548835)) (lf 106115691372703) (lf 140202699579599) (lf 3375445)) (node (lf 102816082665643) (lf 127007486189767) (lf 61030076801067) (lf 11274616837))))) (node (node (node (node (node (lf 548883) (lf 12214902838) (lf 548883) (lf 548883)) (lf 129204361715875) (lf 127008023109831) (lf 131407546245323)) (node (node (lf 1319057) (lf 14228267092) (lf 1319057) (lf 1319057)) (lf 3959857203) (lf 123709085556937) (lf 17249018041)) (node (node (lf 102815008776339) (lf 136351925076026) (lf 102815008776339) (lf 102815008776339)) (lf 11584834534455804051482) (lf 16711950553) (lf 3326223)) (node (node (lf 3422904355) (lf 16912449648) (lf 3422904355) (lf 3422904355)) (lf 105015911309471) (lf 1843297) (lf 3408215))) (node (node (node (lf 303109) (lf 1089648) (lf 303109) (lf 303109)) (lf 11879686315) (lf 58829979623499) (lf 8389500973)) (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (lf 11363464596172608667668) (lf 5704933445) (lf 140203773386943)) (node (node (lf 10805813403) (lf 119860189937736) (lf 10805813403) (lf 10805813403)) (lf 68723570860077) (lf 8389402715) (lf 3277089)) (node (lf 810742502000967812) (lf 141300197728441) (lf 811075) (lf 3359083))) (node (node (node (lf 7379454313395251101828) (lf 12886007872) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3154468903) (lf 14027432139) (lf 61030076833871)) (node (node (lf 10256777031044682629126) (lf 116560312827956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 35737953558581) (lf 122609976533143) (lf 1157564759124410592)) (node (node (lf 6375596055) (lf 139652204838996) (lf 6375596055) (lf 6375596055)) (lf 106115557138589) (lf 69825498701915) (lf 3359031)) (node (lf 100617059360931) (lf 13624729795) (lf 13208364209366475784230) (lf 3375481))) (node (node (node (lf 647185) (lf 16643981319) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 14027448523) (lf 1144045712428351662)) (node (node (lf 12416360585) (lf 123157516910646) (lf 12416360585) (lf 12416360585)) (lf 12416639145) (lf 66526963769417) (lf 3514795)) (node (node (lf 10625612834976808796176) (lf 126458870415456) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 69823350956063) (lf 123710025195679) (lf 3424579)) (node (lf 792726454291169416) (lf 47833655337027) (lf 925769) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 13422862408) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 1646665) (lf 130857723322538)) (node (node (lf 1543675923) (lf 15033573472) (lf 1543675923) (lf 1543675923)) (lf 3691405347) (lf 1008921229322158224) (lf 2072701)) (node (node (lf 837756402579759250) (lf 116561118134336) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911211163) (lf 6376087627) (lf 3227925)) (node (node (lf 11476983971) (lf 139654889193596) (lf 11476983971) (lf 11476983971)) (lf 140200551833775) (lf 12986944728738332016672) (lf 3490139))) (node (node (node (lf 1351813) (lf 16912523388) (lf 1351813) (lf 1351813)) (lf 11879686309) (lf 113813212455107) (lf 138554371817644)) (node (node (lf 10182981046450943836164) (lf 119858042454056) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 34638441930775) (lf 14564368533) (lf 1153061708313116862)) (node (node (lf 12684894365) (lf 13422690376) (lf 12684894365) (lf 12684894365)) (lf 68723839311925) (lf 8389353549) (lf 3457321)) (node (lf 30239724216359) (lf 9445602264933595545776) (lf 6913024035) (lf 3285391))) (node (node (node (lf 368669) (lf 14228185172) (lf 368669) (lf 368669)) (lf 7449468967) (lf 15906513101) (lf 110620845065368920025317422)) (node (node (lf 12282224791) (lf 126455917625396) (lf 12282224791) (lf 12282224791)) (lf 66524816023607) (lf 999917878962077846) (lf 3162371)) (node (node (lf 12819112095) (lf 128657222615126) (lf 12819112095) (lf 12819112095)) (lf 7084401006900703232156) (lf 69825498701903) (lf 3522871)) (node (lf 6715398561535624495238) (lf 5704851525) (lf 15503769766) (lf 3473785))) (node (node (node (lf 1302663) (lf 17046683655) (lf 1302663) (lf 1302663)) (lf 62126769446957) (lf 13893198023) (lf 811091)) (node (node (lf 972865490509791368) (lf 136351656640566) (lf 972865490509791368) (lf 972865490509791368)) (lf 12416622761) (lf 123709622509769) (lf 3227913)) (node (node (lf 123708011454623) (lf 138553498501216) (lf 123708011454623) (lf 123708011454623)) (lf 69823216672815) (lf 140202833862863) (lf 3227975)) (node (lf 1400875) (lf 56630687883331) (lf 598057) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 14362386518) (lf 1597575) (lf 1597575)) (lf 3020251173) (lf 114912455614601) (lf 7584194667)) (node (node (lf 3422740499) (lf 16643981329) (lf 3422740499) (lf 3422740499)) (lf 33538661834789) (lf 5704933395) (lf 2089087)) (node (node (lf 1946378261) (lf 126456722931776) (lf 1946378261) (lf 1946378261)) (lf 103366643761306) (lf 12765570287405265141786) (lf 3227927)) (node (lf 3557072931) (lf 9371810785588483047582) (lf 1153045214564909264) (lf 3375457))) (node (node (node (lf 319495) (lf 11275395112) (lf 319495) (lf 319495)) (lf 15906218149) (lf 120410416439491) (lf 62129856929895)) (node (node (lf 12147990677) (lf 11275206696) (lf 12147990677) (lf 12147990677)) (lf 11437260579666835849238) (lf 12617996333166656897094) (lf 141304359002305)) (node (node (lf 2214846491) (lf 117661971955796) (lf 2214846491) (lf 2214846491)) (lf 68723570810909) (lf 6510256157) (lf 3309867)) (node (lf 88859811084653856798556166) (lf 9445602263833815416992) (lf 811077) (lf 3482023))) (node (node (node (lf 1417349) (lf 14630838362) (lf 1417349) (lf 1417349)) (lf 12819243183) (lf 5436465223) (lf 140203773485263)) (node (node (lf 118209782210711) (lf 138550545711156) (lf 118209782210711) (lf 118209782210711)) (lf 66524279119913) (lf 48934106603593) (lf 3227907)) (node (node (lf 14966579355) (lf 139652339056726) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 69825364451407) (lf 3522875)) (node (lf 26940786663461) (lf 117111478853827) (lf 991335) (lf 3219847))) (node (node (node (lf 1695903) (lf 12080783412) (lf 1695903) (lf 1695903)) (lf 106114751783085) (lf 16040714439) (lf 2040021)) (node (node (lf 972878685320413320) (lf 109963645616186) (lf 972878685320413320) (lf 972878685320413320)) (lf 16711688377) (lf 14564384969) (lf 3260685)) (node (node (lf 15101075617) (lf 136354877866086) (lf 15101075617) (lf 15101075617)) (lf 106115691405471) (lf 122610245099679) (lf 3342673)) (node (lf 58827831861283) (lf 118210990497987) (lf 8120770601) (lf 1106053)))) (node (node (node (node (lf 873787397950718084) (lf 15435874309) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 972888033719779464) (lf 68726792478765)) (node (node (lf 10134659219) (lf 17046683665) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608782372) (lf 6107586627) (lf 210015244501054)) (node (node (lf 4093911069) (lf 138551351017536) (lf 4093911069) (lf 4093911069)) (lf 68723839311931) (lf 122060489179290) (lf 3244315)) (node (lf 99517145063587) (lf 11806208975238779568160) (lf 9445746397715736690848) (lf 3375461))) (node (node (node (lf 1368199) (lf 12214919222) (lf 1368199) (lf 1368199)) (lf 3288719403) (lf 1053955576194228418) (lf 69826572574823)) (node (node (lf 30238650327059) (lf 100067638165556) (lf 30238650327059) (lf 30238650327059)) (lf 101167352037526) (lf 12617996333166656798742) (lf 141304224751841)) (node (node (lf 2080595991) (lf 128657088397396) (lf 2080595991) (lf 2080595991)) (lf 139101174472891) (lf 8389304349) (lf 3391797)) (node (lf 127004935774371) (lf 6644359235) (lf 565285) (lf 3473779))) (node (node (node (lf 1679533) (lf 15436144742) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 6375989323) (lf 1144045712696983758)) (node (node (lf 12416458903) (lf 109963377180726) (lf 12416458903) (lf 12416458903)) (lf 136901614297269) (lf 66526426882121) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 14630649946) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356211759) (lf 105784551419033653416149022) (lf 3440961)) (node (lf 97318121824421) (lf 954873085387358340) (lf 7584145481) (lf 3441021))) (node (node (node (lf 270353) (lf 12885426193) (lf 270353) (lf 270353)) (lf 797232803100295312) (lf 101553310987325458780586000) (lf 1745077)) (node (node (lf 102815008792731) (lf 123157785346106) (lf 102815008792731) (lf 102815008792731)) (lf 34638710399027) (lf 14564368585) (lf 3211535)) (node (node (lf 2885984291) (lf 136355146301546) (lf 2885984291) (lf 2885984291)) (lf 140200686117047) (lf 140202699579551) (lf 3391829)) (node (lf 129204361732267) (lf 127008023060679) (lf 13355938164705535475786) (lf 11275378728))))) (node (node (node (node (node (lf 548899) (lf 12482723845) (lf 548899) (lf 548899)) (lf 129205167055019) (lf 7896134315035445444742) (lf 130307900137643)) (node (node (lf 1450129) (lf 14362001425) (lf 1450129) (lf 1450129)) (lf 3557187619) (lf 8265082710607389065360) (lf 16711884985)) (node (node (lf 120407194820755) (lf 138550948364346) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455803985946) (lf 16711885001) (lf 3391763)) (node (node (lf 6644129827) (lf 17046683760) (lf 6644129827) (lf 6644129827)) (lf 140200551866551) (lf 6510338137) (lf 3424599))) (node (node (node (lf 565253) (lf 16643981317) (lf 565253) (lf 565253)) (lf 11611234469) (lf 58829979639883) (lf 139104127639757)) (node (node (lf 46732801122323) (lf 109962437656616) (lf 46732801122323) (lf 46732801122323)) (lf 12148056213) (lf 5704933397) (lf 140754603065566)) (node (node (lf 10537361557) (lf 123158724870216) (lf 10537361557) (lf 10537361557)) (lf 68723570860061) (lf 6107603021) (lf 3211559)) (node (lf 810742502202318980) (lf 141300197728433) (lf 811043) (lf 3391851))) (node (node (node (lf 237585) (lf 13422362631) (lf 237585) (lf 237585)) (lf 4228243499) (lf 13758980293) (lf 69826438324303)) (node (node (lf 10671546515) (lf 117659824472116) (lf 10671546515) (lf 10671546515)) (lf 31339772813353) (lf 122060287959238) (lf 1157564759124410560)) (node (node (lf 6375858207) (lf 119861129461846) (lf 6375858207) (lf 6375858207)) (lf 139101174472885) (lf 53332690001999) (lf 3408183)) (node (lf 127005338427555) (lf 111063963566275) (lf 131407143297191) (lf 3408249))) (node (node (node (lf 385055) (lf 16644104312) (lf 385055) (lf 385055)) (lf 1450033) (lf 14027448519) (lf 7584211025)) (node (node (lf 14564139157) (lf 126456051843126) (lf 14564139157) (lf 14564139157)) (lf 136901614297257) (lf 123709622509781) (lf 3547567)) (node (node (lf 10625756950164884652048) (lf 128657893703776) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 69823216705591) (lf 123710025162959) (lf 3457347)) (node (lf 828755251310133384) (lf 47834058006599) (lf 925737) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 14227767301) (lf 1597573) (lf 1597573)) (lf 1053944579064430763) (lf 5436416071) (lf 129758144315562)) (node (node (lf 1812111379) (lf 15435874321) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 5839167571) (lf 208915598770236)) (node (node (lf 981871590655615122) (lf 117660629778496) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466222637226) (lf 6376087579) (lf 3277077)) (node (lf 93469629776035) (lf 140200551833759) (lf 141302345490649) (lf 3277149))) (node (node (node (lf 1613957) (lf 17046683653) (lf 1613957) (lf 1613957)) (lf 12685025453) (lf 120410416455883) (lf 130307833036972)) (node (node (lf 10537312403) (lf 123156577386536) (lf 10537312403) (lf 10537312403)) (lf 11437260579666835947558) (lf 118761551593620) (lf 140203706269886)) (node (node (lf 12684861589) (lf 136352864600136) (lf 12684861589) (lf 12684861589)) (lf 68723839311917) (lf 8389353501) (lf 3162411)) (node (lf 56628540153895) (lf 9445602264933595545760) (lf 7181459523) (lf 3309935))) (node (node (node (lf 9887797121271134814212) (lf 14362001415) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449600047) (lf 15906480325) (lf 140203773485287)) (node (node (lf 14429708439) (lf 128654940913716) (lf 14429708439) (lf 14429708439)) (lf 66524279136297) (lf 122060220711062) (lf 3187075)) (node (node (lf 14966595743) (lf 14362214486) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401697964) (lf 69825498701855) (lf 3359035)) (node (lf 8486285992611741450374) (lf 5704884293) (lf 130857387475110) (lf 3506553))) (node (node (node (lf 1433735) (lf 11274616849) (lf 1433735) (lf 1433735)) (lf 62126769446953) (lf 14966972619) (lf 811059)) (node (node (lf 972878685320429716) (lf 138550679928886) (lf 972878685320429716) (lf 972878685320429716)) (lf 16711622837) (lf 136904298930391) (lf 3178765)) (node (node (lf 12953329821) (lf 139653010145376) (lf 12953329821) (lf 12953329821)) (lf 69823216672799) (lf 140202833862815) (lf 3342663)) (node (lf 32438747504683) (lf 56630687948871) (lf 8121098313) (lf 3506559)))) (node (node (node (node (lf 1335443) (lf 14630821978) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 972891882211819716) (lf 68727060930667)) (node (node (lf 5570224147) (lf 16644186232) (lf 5570224147) (lf 5570224147)) (lf 33538930286629) (lf 6107619411) (lf 69826438225983)) (node (node (lf 4093878299) (lf 128655746220096) (lf 4093878299) (lf 4093878299)) (lf 104466155389082) (lf 122610245001371) (lf 3277079)) (node (lf 29140078370853) (lf 1581121) (lf 1013431976446263456) (lf 3440993))) (node (node (node (lf 581639) (lf 12080021511) (lf 581639) (lf 581639)) (lf 15906349229) (lf 129207314800843) (lf 69826572574827)) (node (node (lf 14295474325) (lf 136350717116456) (lf 14295474325) (lf 14295474325)) (lf 101717107859607) (lf 103366625961301253300994070) (lf 141304358969569)) (node (node (lf 2214846487) (lf 119860995244116) (lf 2214846487) (lf 2214846487)) (lf 106115557187765) (lf 8389402701) (lf 3178801)) (node (lf 88859811120685952352403462) (lf 1597507) (lf 811045) (lf 3359091))) (node (node (node (lf 1679493) (lf 15033171975) (lf 1679493) (lf 1679493)) (lf 16040468655) (lf 6376005711) (lf 140203773485231)) (node (node (lf 7896026205551422750854) (lf 139650057355316) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023593) (lf 66526426882133) (lf 3260675)) (node (node (lf 12819095703) (lf 123159932829786) (lf 12819095703) (lf 12819095703)) (lf 35738356244535) (lf 69825364451359) (lf 3350935)) (node (lf 3288670247) (lf 117111747289283) (lf 843849) (lf 3375485))) (node (node (node (lf 1695919) (lf 12214255633) (lf 1695919) (lf 1695919)) (lf 106114751783081) (lf 16040845519) (lf 2039989)) (node (node (lf 1269787) (lf 116560715481146) (lf 1269787) (lf 1269787)) (lf 16711622825) (lf 16711885015) (lf 3293453)) (node (node (lf 8265006124671624773776) (lf 138553901154406) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117051) (lf 140202699612367) (lf 3227987)) (node (lf 10994520702001000833058) (lf 127007083520195) (lf 1925227) (lf 1089553)))) (node (node (node (node (lf 1089541) (lf 15436128358) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 972891882211819656) (lf 8389533805)) (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608782356) (lf 6107586579) (lf 1720444884026638398)) (node (node (lf 270365) (lf 139650862661696) (lf 270365) (lf 270365)) (lf 33539064504365) (lf 14698496154) (lf 3277083)) (node (lf 99517413531813) (lf 11806208975238511067168) (lf 1153045214162190496) (lf 3391845))) (node (node (node (lf 1630343) (lf 12482723847) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 630859) (lf 69826572574799)) (node (node (lf 47832446984211) (lf 102266661453876) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552431766) (lf 12617996332616565440534) (lf 141304224751809)) (node (node (lf 4228112411) (lf 14227996756) (lf 4228112411) (lf 4228112411)) (lf 139100906021037) (lf 12839366270349736509468) (lf 3424565)) (node (lf 100617059377319) (lf 97322144410151951708749891) (lf 1603340847549022244) (lf 3506547))) (node (node (node (lf 918828892453732484) (lf 15704580202) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226791) (lf 6375989319) (lf 1144045712696983726)) (node (node (lf 14563942551) (lf 116560447045686) (lf 14563942551) (lf 14563942551)) (lf 106115288719529) (lf 53332287332425) (lf 3416479)) (node (node (lf 1318945) (lf 136354072559706) (lf 1318945) (lf 1318945)) (lf 35738356211743) (lf 123710025195735) (lf 3522881)) (node (lf 101716168335525) (lf 954875284410613892) (lf 7584145449) (lf 3473789))) (node (node (node (lf 401425) (lf 13422362641) (lf 401425) (lf 401425)) (lf 864788446912544912) (lf 101553901283135817486237712) (lf 2039929)) (node (node (lf 120407194837147) (lf 126456320278586) (lf 120407194837147) (lf 120407194837147)) (lf 33539064487979) (lf 16711885013) (lf 3244303)) (node (node (lf 2886000675) (lf 138554169589866) (lf 2886000675) (lf 2886000675)) (lf 140200686117039) (lf 8265145767599913156766) (lf 3424597)) (node (lf 102815948431523) (lf 118211393151171) (lf 13355938164705535475754) (lf 12080021509))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25044a884d312d5 0x138426b8948931f 0x24d426d89389323 0x25ca4c7c98f1322) (w 0x260a4c8c5d50bc6 0x26444c9c9750ba6 0xb2416688c0932b 0x136c26e8926932f)) (q (w 0x252427289229333 0x176c49f44e59332 0xb5c45049999276 0x236a4cec8db1337) (w 0x176c473499f85a6 0x268e02181e69343 0x25a24d2c98f0d01 0x34426549a78bc6))) (q (q (w 0x26ae0de85cc9353 0x24624d6c2e501e5 0x26be34085db059a 0x1f724d8c5e312d5) (w 0x1bf403549b38dc2 0x1b443ea86fc936b 0x6cc4dbc00900d6 0x10d41e349b98362)) (q (w 0x131a4dec3f31377 0xcb434749bf87fa 0x1a6a4e1c61f1383 0xcdc18849c586ce) (w 0x271e2bb8518866f 0x189c02f49c9886e 0x26c44b446278c52 0x26c635886a88c53)))) (q (q (q (w 0x1a9a4e5c65b1329 0x1f9c3a249cd8d62 0x1b343e986ee939f 0x10e430749d1809e) (w 0x1b36366800893a7 0x275602786d30de1 0x97c0c749d78dfa 0x8dc224805e93b3)) (q (w 0x27424edc60d0c22 0x25924e8c0090336 0x224eec9690ba6 0x277e36980a70da2) (w 0x278636f873d053d 0x14624f1c3e9124d 0x179449349e588ee 0x27a6085851a93cf))) (q (q (w 0x27ae1c5857d0d5d 0x26e606080bf1371 0xae24f6c5d312d1 0x112428f49ef85d2) (w 0x27ce31a896493e3 0x10d402f81fb00f1 0x27d608181090862 0x80c02f842f00f1)) (q (w 0x4244fa801d03fe 0x1e24fac1030216 0x27e623889f784c6 0x1e963eb87e70f49) (w 0x27ee2d186190bf9 0x27f62d186150bfd 0x1e24ffc2090c21 0x27da500c65b08ea))))) (q (q (q (q (w 0x169400449f788ea 0xa72369c6d30da2 0x1cca501c2850646 0x132a399c71f0f5a) (w 0x1f0c3b64a0589d2 0x281e1fe85cc8edb 0x1e1c504c7cb0fd5 0x28161fe8a049417)) (q (w 0x283601280230541 0xc0c3a7c6e90e9d 0x1ca63e18728941f 0x1f92508c573099d) (w 0x28563e28a138fce 0x1e023bec7db0ef9 0x285434046e58dca 0xd261a4805e8f03))) (q (q (w 0x1b7e36f87c70d01 0x14823a1c6e70e85 0x1b7c39e4a158872 0x1a6a50bc2a10dbf) (w 0x133a374c6e90fca 0x15a426447e58aea 0x150426444e789ce 0x286e4e7873a9433)) (q (w 0x1f1c50ec7db0fb1 0x15c421b8520943f 0x1cec3f387b69443 0x1b8c3964a238ce2) (w 0x8c24784aa8dc7 0x18fc34c472d804e 0x12d42308698944b 0x1c6e3ea871a944f)))) (q (q (q (w 0x28a603580fb0dfa 0x28ae34e84630d35 0x28b63e487cb0eb9 0x1cdc38cc7d30e31) (w 0x1f2637087c88e6f 0x1d163a287e70eb1 0x1a6a266c3fd0999 0x1f6c3cf4a099412)) (q (w 0x28be2af84c88f3f 0x1a6239ec7db0e79 0x28c62c6845988b2 0x1cf43ad4a338a9a) (w 0x28de12f8078946b 0x1a9a51cc3fd0b91 0x152434e4a3b8cb2 0x28fe1c38310947b))) (q (q (w 0xaea520c1c30b95 0x18642df4a4386e2 0x26ce4d9873e948b 0xc5a325c64b0d31) (w 0xc8c1824a478216 0x292e1aa8a3c9493 0x1b7603586dd0e09 0x115c22c47058f26)) (q (w 0x8c1418a1688af 0x187c3474459804a 0x1e0e3f387828f27 0x12d23c3c7cb0f0d) (w 0x285e51e8a0b9416 0x1524526c3610d39 0x294633a880e949f 0x172a529ca130fad)))))) (q (q (q (q (q (w 0x90c1cf4a558352 0x29661b38a3c94af 0xd5c52dc1a9055d 0xf8c2e84a5d8b96) (w 0x2986166868094bf 0x1a02396c4d70e59 0xfec2e44a6385a6 0xbc40ba80f294cb)) (q (w 0x29a61be86aa94cf 0x29ae2eb85d9114d 0x29ac49485ed1161 0x24b42f688b494d7) (w 0x29be2f6880c94db 0x229a538c5d31295 0x229e53685e50bce 0x1a9c355838113ed))) (q (q (w 0x29ce0b9859894db 0x172a53ac2df0571 0xd2c1a44a77838e 0x29e60e181e88693) (w 0xd3e1a88059069d 0xd461e1844707bd 0x3ea3b8c7d30ee1 0x1e443d74a7b8132)) (q (w 0x29f6035864d0e06 0x224a440c5e51101 0xfa425a4a7f8bc6 0x1b3636786cc9503) (w 0x13a367c5071101 0x29fc44b46ef8dde 0xa1418d829c9103 0xc6c1ce4a7f85a6)))) (q (q (q (w 0x2a1614182b09507 0x886110821b0741 0x1b421d0c9d700d5 0x2439386d18faa) (w 0xabc504874893af 0x2a1e30c868e9413 0x1b32544c3570561 0x152434c4a8b8932)) (q (w 0x1b9e373875e951b 0xaf23afc1c90ba1 0x18dc34c4a8f85ce 0x2a4e3c187c49523) (w 0x2a563c287db0f71 0x1d223d1c7cb0f45 0xabc3f587498f96 0xa7254bc361149a))) (q (q (w 0x66414e4a998506 0x1b86370873f1537 0x1e6254ec7a50bfd 0x1ad453447998f36) (w 0x1bfe37f806a953f 0x26e615889b9055d 0x1a6a505ca0b0d31 0x1d843a64aa186b6)) (q (w 0x2a8e06884c88e9b 0xac2552c4e9137d 0x21c2553c39d0e8a 0xbdc45348718bce) (w 0x1e863e587a09553 0x1dfa555c64f0d4d 0xe1c160477f8f96 0x2abe142829c955b))))) (q (q (q (q (w 0x30c38087ad0e2d 0xddc365471780d6 0x12d2558c6af0d4e 0x10f254ac671152a) (w 0x1f4c37d4ab38786 0x16842d189708df7 0x2ade4338078956b 0x2ae6142828311b1)) (q (w 0x1aa255dc38f0d55 0xf451b4abd8712 0x1ee63dc8670946f 0xa2c55fc357055d) (w 0xc7448b4ac18596 0x33415d4ac39202 0x115425a4ac586f6 0x27da563c5470b1a))) (q (q (w 0xd6c1cd4ac9870a 0x25a44b788fd04de 0x156c34e4acb915e 0x12f2567c36f159b) (w 0xb02568c6811526 0xd6c46d4ad38392 0x2b5e4e2869b15ab 0xae256cc1c314e9)) (q (w 0x1743164adb8386 0x4a44ed462b8c56 0x24da316c317061e 0x187c49f4add892e) (w 0x2b86361868a95bf 0x1a3a571c5d3127d 0x2b8c49d4ae58632 0x2ba62b986ae95cf)))) (q (q (q (w 0xc3a575c47700f1 0x12142cb4aed8412 0x8cc113830e95df 0x7a433b8189034a) (w 0x1a3a578c04303d6 0x1082579c7db0fb2 0x20445784af58086 0x10c28380f295ef)) (q (w 0x2bee0c6830e95f3 0x69257ec04301d5 0x49c05c4aff8316 0x141c3454b01813e) (w 0x2c16103830e9607 0x906120823f055d 0x1a2a368c6d10011 0x149449b4b0789ee))) (q (q (w 0x2c2e30b868e9613 0x1e4a586c1050039 0x12d23ecc7db0fb2 0x1bda587c553092e) (w 0xc4237bc04f0f22 0xa7a586c079161a 0x153c34e4b118242 0x9341574b1386de)) (q (w 0x14dc0274b15849e 0xcd634783350666 0x1aa58bc5690d55 0x55418846fb8df6) (w 0x2c6e2f189409633 0x1f1a58ec5e51241 0xfdc5864af395e6 0x172c2e48afb07f6))))))) (q (q (q (q (q (q (w 0x2c7e02181e8961b 0xcd430e861b009d 0x1ac37e87d50de2 0xeb219ac5390c8e) (w 0xbcc58146f185e2 0x2bda37ec93f1636 0x2c8649f8b1d05e6 0x2c323d3c7db0f4d)) (q (w 0x24fa586c5cb0382 0x2c964a08b238bc6 0x1f2c39f4b219642 0x2c32593c29d0e7f) (w 0x2b9c59083a7110a 0x24fc58e8811109a 0x2c863c08a8c961b 0x24fa586cb0d0df9))) (q (q (w 0x2c34594c9210bca 0x2bc61798af0961b 0x1462595c04301e9 0xc3c4fa810915d6) (w 0x9dc29289370622 0x2134586881115e2 0x1b0c4a18939110a 0x1f2434049f58d7e)) (q (w 0x27d64fa8b2495d7 0x27d41d383a515ed 0x1a0237ec6fd164a 0x1ed43d549f595e6) (w 0x1bf637e8b288f57 0x24dc2e489f913c9 0x213444283fb0a4a 0xdcc1ba8079163a)))) (q (q (q (w 0x250c573884d110a 0x24e437e893f0d7e 0x1bf649f8b1b0d86 0x2c72442c16f0769) (w 0x1bf4345893f0a0e 0x3ca37ec2f1164a 0x1741a949e58086 0x2bc6112827e93f3)) (q (w 0x2aca1a8c02f06a1 0xac5804ab3888e 0x68601681a095e7 0x6920d1c02d0345) (w 0xbc1f041a5805a 0xf6e01783da87c3 0x73a1efc02f07bd 0xf40e841cf807a))) (q (q (w 0x5de042817683a3 0x9fa0d3c02d034d 0xec06b427f810e 0x73601e81cc81af) (w 0xa024fbc03f13ed 0x21c13d4281810e 0x9f6043827c84f7 0x122205cc02b0171)) (q (w 0x22424544898112 0x121e04484868917 0xf72022c0390089 0xfc20443dd805e) (w 0x102e01f840a8813 0x1232203c03f080d 0x21c57840898112 0x12361138afe810f))))) (q (q (q (q (w 0x11fa055c0230155 0x84020447f8102 0x106040847c8043 0xfc2013c02707a1) (w 0xd40db4081806e 0x6d601a81b4836f 0x2b2061c0330185 0x1f40b340ad8046)) (q (w 0x59603e816482cf 0x9ca138c07f04e1 0xcc062407f80fe 0x9ce01f8a00818b) (w 0x11621e8c4db14c5 0x1b0453943f18592 0x11f61708ac488b3 0x2b22500c2f715f1))) (q (q (w 0xbdc5814a63807e 0x29b601f8a6c94e7 0x224d2c9a512d5 0x1b5c00446d58daa) (w 0x1b6636c80088daf 0x13a004c6db0011 0x1bcc02746db8dea 0x13e37c804e8de7)) (q (w 0x1aa37ac70100d5 0x1c1c04d406b8e06 0x1be63b283be8137 0xefa380c763077d) (w 0x1ddc25043bf8ece 0x12863bc84a08e07 0x19c2383c7bd0ce1 0x1eec33847638f6e)))) (q (q (q (w 0x1d9e3df86708ecb 0xefa338c7c10ce1 0x1e6c3c443bf8f6a 0x1de63cd878c8eef) (w 0x1d8a3aac7610ea9 0x1f6c3a847618fce 0x26e3ed809a8ea3 0x1ee2380c7db0e01)) (q (w 0x1f2c37c47638fb6 0x1d963e587648df3 0x1cba388c7d30e21 0x1f54385472f8fa6) (w 0x1cc63ea87308e17 0x1c32376c7c30dd9 0x1f0c38a470d8f86 0x1b563e186d48e2b))) (q (q (w 0x1b5a381c7c30e05 0x1eb436d46d78f5a 0x1bd63d686f48db7 0x1aa36cc7910db1) (w 0x1d5c004406b8f22 0x13e3ab804e8013 0x7201dc03b0039 0xe400e407180e2)) (q (w 0xf601e801c8073 0x7201fc03f0039 0x1bc00e406d80da 0x1d5e42a801c80df) (w 0x723c4c8410039 0x217400e478d906a 0x1e6e41c801c8f23 0x723d6c8490039)))))) (q (q (q (q (q (w 0x219c00e47b590be 0x1ee642c801c8f6f 0x723ddc86b0039 0x211400e47bd907a) (w 0x1f06426801c8f7f 0x723e1c8510039 0x4403c401d90c6 0x4e00980788023)) (q (w 0x1e200ac01500f1 0xc401040798fea 0xa4022402180f6 0x11612880868063) (w 0xe203dc02d0919 0x1fe403c40398052 0x21e40b875680f3 0x1e32246c8090f11))) (q (q (w 0x207c3c847578ffa 0x1e36400879a8f13 0x1ed23c8c80d0f59 0x20a43db479b9042) (w 0x1ed640d87b88f5b 0x1ef23dbc82d0f75 0x202c3df47b9900a 0x1ef640887c08f77)) (q (w 0x723dfc8150f85 0x1d141cd401d904a 0x68611381a08e8b 0x1f06305822b0c21) (w 0xe6a3e1c439078d 0x2a6a3e5c3570596 0x280a3e9c28505a2 0x62c0d047d58332)))) (q (q (q (w 0x1eb40c682b88343 0x1f0431847db91da 0xf42e847e78c16 0x26cc34747f5807e) (w 0x1fe6191861f0faa 0x205e1e183d70fcd 0x234a40fc0d30575 0x208645b89050ff2)) (q (w 0x259a018c0830061 0x56406b482593e6 0x20e60398582906b 0x25ea41ec3670d39) (w 0x432420c61f0c32 0x18d42fe484582aa 0x23ac54888e89093 0x18644c0484d907a))) (q (q (w 0x1a7441e8ad490a3 0xd6c1b388da90ab 0x259c292895a90b3 0x217e234808890bb) (w 0x218e01f803b0995 0x219e4be8ab51489 0x63a435c1c70ba1 0x43a4f9c25d04c2)) (q (w 0x287c5434a4582aa 0x1eec3dc879b14c2 0x8243164a1f8f5a 0x11a4239841e9537) (w 0x25ac292895e88d3 0x2b2614582ae958b 0x25bc4aa854312c5 0x15142a4894695ab))))) (q (q (q (q (w 0x255c2a9894895e3 0x1f4a56acad515e2 0xb2445047d38636 0xb5445e4af1913e) (w 0x2302578caf1059e 0x227a57bc8a505aa 0x2bde57b82d705a6 0x2be651985310741)) (q (w 0x17ac57fc5e31169 0x2c36291895e9603 0x231a58dc94112d6 0x1bba58ec8c90a86) (w 0x29c18f86cd0a62 0x2abc2d285a70152 0xa1439e87630542 0x2cbe3398952965b))) (q (q (w 0x116c04080090edd 0x1b6c3924009806e 0x19cc4b6445b82ca 0x2cce3b187e89663) (w 0x19cc45c4b35907a 0x1c5638a86fe966f 0x25aa38bc3690e2d 0x2cee4578b398bd6)) (q (w 0x1d8a59ec5eb12bd 0x17ac4a04b3f850a 0x22c25a1c8a91683 0x17ac4694b458bd6) (w 0x23425a4c89f168f 0x1d8a5a5c89f0bce 0xda41d04b4d8b46 0x11d42034b4f86d6)))) (q (q (q (w 0x2d4e3f4869896a3 0x1c725aac3670561 0x2d5e07d80ad0e1a 0xe74089808f026a) (w 0xe6a089c29f060a 0x1fc25acc26f05a2 0x13644904b5b8dce 0x13544934b5d89a6)) (q (w 0xa725aecb5d1272 0x2d8618f8b5f832e 0x1a025b1c0d10575 0x5642c04b6585aa) (w 0x2a945028a3908ee 0x2d9e2758aa28b03 0x2da6447885b0741 0x26225b5c5e71305))) (q (q (w 0x2db633c85eb0cea 0x2db65b686791171 0x22da24fc49f0da9 0x22e43398b6f95fe) (w 0x124c24a86cc96e3 0x19cc586894096e7 0x2dd62e9895c961b 0x258250dca1b0fa5)) (q (w 0x2c3658689430a46 0x2d825b8c5eb16e1 0x2dde16a8b61850a 0x2de629a853113a9) (w 0x2c365b68b711619 0x2712596c1991659 0x2c345984b6d8c6e 0x2c3658688af1672)))))))) (q (q (q (q (q (q (q (w 0x227c46a8673168d 0x2d1e2f3893e9663 0x22a2514c2491451 0xc6c0894b47968e) (w 0x1fac39f828506b6 0x1fc437387e90ea2 0x19cc33a89428227 0x2d0e33c8b4296e3)) (q (w 0x2dee45c85eb1311 0x2df600a80110079 0x2d0e5b88b4316f5 0xa1419080a9053d) (w 0xc6c0b0839c96e3 0x2dfe24784b896f7 0x2e0624985af0ec9 0x1cce07d873303f1))) (q (q (w 0x12aa5c1c63d1229 0x7e25c2c3cd014e 0x13843404b879702 0x5945bc87229713) (w 0x1c540624af995f2 0x26d238ac2b1162a 0x9241d04b8b96f2 0x2e3e27a84c6971b)) (q (w 0x25f25c8c0f70a35 0x1bb40104b938b46 0xc2c07d85f50e3a 0x90c124824d03b6) (w 0x1a742a7854d1716 0x1f3437187510d36 0x2dc450687c51426 0x1cf415080a716c2)))) (q (q (q (w 0xa1427086810f8e 0x17d62708af8849b 0x2dbc3e6c5eb16d5 0x2df25b5c67315f3) (w 0x18425cac1c9080a 0xff42654b97886e 0x261a5ccc0d109ea 0xd5c4784b9b8bce)) (q (w 0x123c4aa4b9d923e 0x1e645b885f4973f 0xdac3e28a130f9e 0x21a40cc824d06d2) (w 0x1f1c39e8b61072e 0x20ac44c84e10d02 0x24740cc8a7e849b 0x1a043e3873d049a))) (q (q (w 0x2cb43f4424d89c2 0xd9c5b188ee8beb 0x2c1c4a94ba186aa 0x262417a848f1747) (w 0x2e9628588b9049a 0x2ec59687850971 0x254c15d854909a6 0xd541b38ba111de)) (q (w 0x2cb6415889910d2 0x28f25d0c2f5160d 0x2ec50c45f58bea 0x1d1c3f482b10d3a) (w 0x2cb42fa8ba29433 0x20ac44c8869174a 0x22e4126898905ea 0x34447745f58a16))))) (q (q (q (q (w 0x150427b84c91432 0x284c51e869d12a6 0xd6c3e9873b0e7a 0x9344c485f5123a) (w 0x93645c82850a16 0x1fbc3ca8a311715 0x2ec25c87770f06 0xda41d782bb02be)) (q (w 0x134c2a4835506d6 0x114c5be45f5891e 0xaf4518c1cb0392 0x2ec4bb876b0102) (w 0x16842d28b79079a 0x1d9425584b50972 0x28f43f5877f0f0e 0x1524269848f0bea))) (q (q (w 0xa645d0847d12a6 0x21a41428319063e 0x226c415882d1132 0x23bc168891d0586) (w 0x93416a8989058e 0xdac38b45f59172 0x25dc51889b48e2f 0x16842d280a70da2)) (q (w 0x1cf43b182a30b4e 0xaec05d84b90f0a 0xd541b583690572 0x20b444c8869050a) (w 0x1dae247889b1056 0x1b5409e871d01f5 0x169418280a9014e 0x1d4415184b90b4e)))) (q (q (q (w 0x1fa439f87870eca 0x123c3b58a3d0fd6 0x254c0cc854909a6 0x24742fa8ba108fa) (w 0xb5416888ef1312 0x142c12682c3058e 0x22e44158869050a 0x17d60c6820a849b)) (q (w 0x1dae24984950da1 0x2d0c5b5824d1319 0x18dc4b3424d961a 0x179c4b4482d92d2) (w 0x2dfa126c24d115e 0x169c369489b8a92 0x28c61fe84ce8da7 0x2c36467863711a1))) (q (q (w 0xc22126c24d1661 0x1cbc2d780fb03f2 0x1bcc36a87610e32 0x64c05384a70dde) (w 0x2abc5b8829f0886 0x1cf43a8868f16ee 0xc8c3e387c5143a 0x2592596c2d5050a)) (q (w 0x138c2f089271732 0xb545968681134a 0x206444588e512d6 0x128c285853310ae) (w 0x17861b4836706d6 0x22ba4d2cb631155 0x1f522f0c5e10a66 0x2cc63ee8b2d8e7e)))))) (q (q (q (q (q (w 0x12d25a1c4d10d15 0x15645134b6b88c2 0x17b45818926944f 0x22bc48988e505c6) (w 0xd9c1ad85e10a66 0x29c07d45e1849a 0x2e8e1428b71053e 0xa8a5d2c4f71545)) (q (w 0x2e8c1824ba78152 0x1f743eb873f0e9e 0x283c39d4ba9850a 0x1bbc507cb610432) (w 0x2ea4347853b0a7a 0xc8c37a86fb0e3e 0x1c643774ba9850a 0xc1429d8ba31757))) (q (q (w 0x1cfc3a88b7116c2 0x28ac5b8c7eb0fd2 0x2e8e14283231752 0x3ec5d4c0a70545) (w 0x17ec0fc804d032e 0x1d3c1828303030e 0x1f743eb873f0eca 0x189437745fb850a)) (q (w 0x17ec347853b0a7a 0x1ac37d871f0e6a 0xc8c34d8a2b0dea 0x2eb642b88191116) (w 0x86437b873503f1 0x14ec29e85f9030e 0x28743a8868f0606 0x2ebe3f587e90eca)))) (q (q (q (w 0x2e844a4848f175a 0xc8c5d182d11226 0x206442b850b050a 0x2e8e59d88af1116) (w 0xc0c5d6cb2d0ea5 0x2ec614283230492 0xc8c5d88b710d35 0x2dc64458819050a)) (q (w 0x4a5d9c64112d1 0x22c23887b508fa 0x1c7c30680fb0c1e 0x7bc36d896713a6) (w 0x14f430985f903da 0x1a3c18283030a76 0x1fa43b28a1d0ea2 0x123c5d9869b0fd6))) (q (q (w 0x23944898ba11292 0x8ec5b882c705a2 0x142c14283231746 0x22bc446888b1032) (w 0x2eb4182408b9676 0x7be14283230282 0x1a744e9cb2d0fd5 0x1a720f7c1ef16e3)) (q (w 0x2524247855b175e 0x7bc16889131742 0x22bc59d808b00ce 0x178429988191116) (w 0x22e142824d0646 0x934045853312dd 0x115c0b2858c8117 0x1bd4390854d03df))))) (q (q (q (q (w 0x1fac3cb871f0e32 0x275436f8b768bc3 0x15345b389b51282 0x2cee1b4836b0a82) (w 0x1e5c39181ef1369 0x29ec18441ef8fd6 0x2cec0f789d50432 0xda41b582850bc2)) (q (w 0x823cbc75306b6 0x1d0437181db0822 0x65c5b0821f036e 0x1bd436d80070c96) (w 0x1c7c37687290e06 0xdac04c80fb0e3a 0x12820dbc36906ce 0x1cd40fc8003000e))) (q (q (w 0xc2410c86f70db6 0x161c34c8335036e 0x14e41b4836b050a 0x1d4c29b83230d1e) (w 0x17ac47641b78fd6 0xd9c0db87970823 0x14dc191868f0a72 0x128631289d4836f)) (q (w 0x1a3c29b8b3b03de 0xda41ad85390646 0x10461b3841106d6 0x1b6c047871f01f5) (w 0x1bb61428b61053e 0x1bb439d85b30ec1 0x1c0e1b582850646 0x7e40c38a230fa9)))) (q (q (q (w 0xc2410c86f70e6a 0x161c34c83350e06 0x142c14281b70822 0x1a3c29c836906d6) (w 0x1fac3a985370646 0x10462f58826836f 0x10440db85eb10c9 0x6dc2f58950836f)) (q (w 0x126c04984b8836f 0xc243c180fb0823 0x27545b082190e76 0xdac14285e103de) (w 0x15243a9835b06d2 0x76c52a89748bc3 0x26d4010807f0c96 0x275437186eb0e72))) (q (q (w 0x6643ea86250e82 0x178426d84d91042 0xda41b5850b05f6 0xc8c347853906b6) (w 0x2a3431985490a6e 0x136c56840218fd6 0x1fe01b803310ca 0x209c50684db0dbd)) (q (w 0xa142a4807f0042 0x17ac44a4021836e 0x13ac25c895080ff 0x25040568091011a) (w 0x1fc5968020836f 0x2e9449a40219662 0x2e8449a41db91be 0x142c407890d0bc2))))))) (q (q (q (q (q (q (w 0x14e425045e186b6 0x192e29b83230d1e 0x1a3c29c86750bc1 0x17863ee85370646) (w 0x178436fc6751095 0x1b8e31f893e8bc3 0xda41b5864b1369 0x17e62fc81f88c97)) (q (w 0x115c29b845b0b19 0x2cb42f044578a9a 0x178633a888288b7 0x19d4371445b88b6) (w 0x294436f86990c96 0x2cb43ee87eb0b0e 0x842f0802108b6 0x15245b389508043))) (q (q (w 0x14dc250445b8a82 0x1f7429c81ef0d1e 0xd6c1b4836b0646 0x116c44a8865104e) (w 0x12f22f0c36711da 0x1c3c23080ad011a 0xa8c4ea86db136a 0x2d8c4a881990c4a)) (q (w 0xda41b58355050a 0x116c44a8865104e 0x1e1c39f836711da 0x14dc29c89410bc2) (w 0x2b1a325c3230d1e 0x1c3c0b280ad0936 0x275436d8723136a 0x25440cc86250546)))) (q (q (q (w 0x219441382c316c6 0x1632375c2d5112a 0x1c8c4da816508f6 0x1c0e0cb82a288f7) (w 0x11ec38589d5036e 0x1a620dbc4fd125e 0x1bac3ca8a130c96 0xc8c29c868f0a6e)) (q (w 0xda41b58355050a 0xd9c476845b06b6 0x25042f087870e7e 0x12e223dc2c305aa) (w 0xaec2df80bb0cda 0xa8c05284af0792 0xb0c5b189510332 0x1bac0db82d51282))) (q (q (w 0x1f843cc85370a72 0x1e8439f878708f6 0xd5414283230bc2 0x2194413836906d6) (w 0x23b422d835b112a 0x8416a894106ce 0x260a0dbc24d0116 0x11ee191868f0c3e)) (q (w 0x7144338b970025 0x3243ed87ad0392 0xf5423e82bb0572 0xa8c05284af0792) (w 0x254426c892f0332 0x1344476889716c6 0x1cfc50986990c66 0x11ec3ee87d70f42))))) (q (q (q (q (w 0x23b448d845b036e 0xd5414283231282 0xb54161835b06ce 0x6de126808b0042) (w 0x12f223ec6e30d31 0x2b1c22a849b0186 0x1fbc3cc84558b1a 0x26d40b2878708fa)) (q (w 0x2754389872303de 0x14e434785370c4a 0x1b7c1b4836b0646 0xd6c1b38883101e) (w 0x115c4da447d8a92 0x126c25c445793aa 0x118425e45e1811a 0x1c2438886fb0186))) (q (q (w 0x65c15185e1015a 0x1a6429b853908ae 0x1cfc3c38a130f32 0x11f43ee87d70fc2) (w 0xda41b582850646 0x220c40783670dbe 0x24d45a1854906b6 0xb0c1ad890d1742)) (q (w 0x178405640218042 0x19d401041978546 0x86045824d036e 0x2abc29b822308ad) (w 0x284c3cc85390d1e 0x1f143e78a1d0e7a 0x6de19186810f8e 0x6dc23ec4db1349)))) (q (q (q (w 0x20cc3fd886f05c2 0xda41b58355114a 0x6de1b388a106b6 0x15042a48b671155) (w 0x12d404b80c28c97 0x26d43c38461097a 0x22ac250871303de 0x20cc3fd886f16c6)) (q (w 0x7be29c88a10c96 0x1c8c4da816508a9 0x88c0cb44558e26 0x22ac22a870b13aa) (w 0x1cfc3c3879916c6 0x7bc34c87eb0fde 0xc8c29c868f0a6e 0x20cc3fd886f050a))) (q (q (w 0x65e45488a10c96 0x12f425a80970e2d 0x1634333847f081e 0x1b74392877502ca) (w 0xda41b3836b0dea 0x1c44061409786b6 0x12f425a87210936 0x25c519846102ca)) (q (w 0x14dc29c8b631156 0x1e1c50987990d32 0x65c3ee87d70fc2 0x21bc1b4836b06aa) (w 0x2284325835b1066 0xb0c23e88a906ce 0xd9c4508355036e 0x30e33a88b6812f)))))) (q (q (q (q (q (w 0x93401088a9012e 0x153c37640218116 0x14e4182869d0a6e 0x1f1439e87511426) (w 0x25e14283230f8e 0x2e8434e81131219 0x142c0ed89350a82 0xa1450741138556)) (q (w 0x1d443768304832f 0x1a6c3f587e90e7e 0x65c4ea89b51762 0xa14191868f0a6e) (w 0x44a0dbc54d0a9e 0x2862089c9d3147a 0x6dc49a8a1d09ee 0x203c28582850a92))) (q (q (w 0x1bb20f7c84b1106 0xac4182813d0a6e 0x1fa439f87490ea2 0xc8c0f7869d0fd6) (w 0x220c407850b050a 0x44c46f81ef8a72 0x12e41dd86d48227 0xa8c09e8193097a)) (q (w 0x2d0c20880ad01f6 0x1b6c37987190e1e 0xc1429b86250dde 0x28743a885390d1e) (w 0x1fac3f4873f0f0e 0x2e8449a8549147a 0x44c16182d1121a 0x203c441884b1682)))) (q (q (q (w 0x44e28582850646 0x25c0db868110c9 0x2d9c40940978b0e 0x2dc42a08549012e) (w 0x2b20dbc50b00fe 0x153c5ab43bb8e1a 0xa7c182869d011e 0x1f5c39f874f1426)) (q (w 0xc8c0db840f8fba 0x200a0dbc50b050a 0x25c2c3882707e2 0x1bcc04783ba812f) (w 0x1d44506829f060a 0x1a743f587e90e7e 0x14dc0cb807f012e 0x142c14283230d1e))) (q (q (w 0xa1419181b7081e 0x44c29c86750a16 0x19d422d88ec80ff 0x6de00987ac812f) (w 0x664151808f0159 0x209c44a86f30e1a 0x1a3c29b82190cea 0x287414283230a72)) (q (w 0x1cfc3a883050606 0x25c34e87eb0fd2 0x44c03f82c705aa 0x2e3203fc2850646) (w 0x2abc181869b0446 0x1f1439e87511426 0x30a04bc2850f8e 0x14dc2c380970d02))))) (q (q (q (q (w 0x1fec43783230d1e 0x15342a785391066 0x1a6c0478a28812f 0x284c14f83050606) (w 0x1f743eb873f0e9e 0xc8c2a7854d012e 0x14e4419886f050a 0x2a1c03381f8812f)) (q (w 0x1b6c39a871f01f6 0x5f404785370dee 0xa7c1828303042a 0x1cfc50e8751155e) (w 0x25c34e87eb0fd2 0x21bc14283230a72 0x192c57840978ff6 0x16ec15140c38186))) (q (q (w 0x44a1ddc08f0227 0x1d5a089c3bb015a 0x1c3408943bb8026 0xc0c29b82190de6) (w 0x1d4429c868f060a 0x1fac3f4873f143a 0x1fec04b80c30d3a 0x8403f88a910de)) (q (w 0x142c142824d0646 0x1b6c3c740218116 0x19d44b5407f8a7e 0x8445789390bd6) (w 0x151c4da40218116 0x19d44a24097828e 0x8445d85eb1316 0x24c07d40218116)))) (q (q (q (w 0x14cc584408b827a 0x19d42928b3c8187 0x44e010824d0186 0x14a41f8c6751271) (w 0x93408989571672 0x149445641138042 0x93408988af081f 0x14cc46540218042)) (q (w 0x54009878c8227 0x1a3a22ac8750022 0x845a4445b8c4a 0x11f61458b5488c3) (w 0x44c462867508c1 0x26d2010c021049a 0xc0a126c36b06d2 0x1186192868f0432))) (q (q (w 0x7e2250c1ed0c19 0x110c4ea44bd8e62 0x15361908b108a7f 0x153e1b38aa311c9) (w 0x17422a6c2850a99 0x1bd439245bb8396 0x72c2e5464b82ca 0x1b7e0aa851e8ccf)) (q (w 0x297a375c4030b91 0x20425f46ed8352 0x160568005011a 0x24ba384c5e7116d) (w 0x1cbc0fc47118be6 0x1b7e36f85188e2f 0x1c0a38cc67515f1 0x122a18fc285063e))))))))) (q (q (q (q (q (q (q (q (w 0xd6c34e470388ce 0x1cc618d8b588e4b 0x25da040c3bd0101 0x123c25a43bd8ba6) (w 0x19cc2f389848e73 0x1d0657c8b3715f2 0x1e3e01180250545 0x2b7a3caca1d1431)) (q (w 0xc8c3cbc68f0a66 0x14cc3718b4e8fb7 0x14cc44146e38a6e 0x1e3c29c86e28fc3) (w 0xa1419187dd0e7e 0x1f843eb8a130d32 0x13642f046e38fb6 0x2b449a849b000a))) (q (q (w 0x1b74385876f16c6 0x24fc31f863d049a 0xdac1aa853311be 0x13418f836906ce) (w 0x1f743c3873f0dc6 0x1f843eb8a130d32 0x179c43040058fb6 0xa7a002c2f5000a)) (q (w 0x14cc0ed404d9366 0xd9c00285410a92 0xc7e299890c800b 0x1e5a002c35b000a) (w 0xc8c34e87e9143a 0x76c16381ee8bc3 0x15242a08525126e 0x64c5d341db8bc2)))) (q (q (q (w 0x17ec24a876b01f6 0x1bd44da87350e3e 0x1f7439f878f00d6 0x1d3c1818249060a) (w 0x76a0f7c2850fae 0x2be438c80050a66 0x1f643f440058e82 0x22a22f0c32303b7)) (q (w 0x1d0400287190a66 0x26d431b84bc800b 0x1a6c0c981410492 0xc14181869d1456) (w 0x1d445098b61155e 0x1d743ad87590e7e 0xd6c18d82d11596 0xbec35f891312d2))) (q (q (w 0x22bc4458857050a 0x14f43118b4e897b 0x1a64347863f0a76 0x1cec3a18a130fc6) (w 0xc8c3c945fb8646 0x6645d486d28dc7 0x123c3b5c7650e17 0x24e440c88570edf)) (q (w 0x1e3c5b189488f1f 0x284c34c863f049a 0x17ec37187dd0fae 0x222c40c8857050a) (w 0x12f44b68323115e 0xd9c47283550042 0x17ee002893915f2 0x1e3e5d285591291))))) (q (q (q (q (w 0x14ec29e8623169e 0x222c40c88570d1e 0x15041b388e50646 0x1e3e2a0878e8f2f) (w 0x93419182850edd 0x215c40c888b1272 0x153e27b854e849b 0x153c39f824d1291)) (q (w 0x15043cb87dd0f1e 0xb8c38c89390bf6 0x25b4457836711ca 0x1425e86c912d2) (w 0x1a72126c02115f2 0xa7a0edc32303b6 0x61c2fc454f8e7e 0x7bc248876a830f))) (q (q (w 0x1d3c1828141136a 0x1b8c3ee87d70e7e 0x1a74515869b0c82 0x93433a89390bc2) (w 0x206442b828512d2 0x25b419188af1116 0x140108af9097a 0x865cd88ba800b)) (q (w 0x111c1ed4005800a 0x179c44f41ef8786 0xf0e2e988cc849b 0x2d2a25ec5f31185) (w 0x188c3474005800a 0x13b44df45f9864a 0x188e2f589828bf7 0x1c6616a82d11235)))) (q (q (q (w 0x2e9a3b5c4971699 0x1dd2190c2850642 0x1d8a3b7c041009e 0x190434d47758b52) (w 0x1d921b4c3690f1f 0x19cc4c247978b46 0x1576382855c8fb3 0x1a2a382c4d51261)) (q (w 0x1fbe36187db85ea 0x22a2401c4650911 0x5d42cc4821891e 0x21d63aa87e290cf) (w 0x225e5c085b113bd 0x1d544da87f106d1 0x14b4297830513aa 0xc8c14285f90a1e))) (q (q (w 0x2b82287c5570aaa 0x23ac48c852d85c6 0x2dfa2aac36706b6 0x2e84151894f0952) (w 0x24fc294808b0332 0xb4448c86c30cea 0x110c36d871f165a 0x1a3c23083050232)) (q (w 0x1cfc3c38a1d0ea2 0x155434e87eb0fd2 0xc8c14288231122 0x15523aac5050bce) (w 0x19d449f45558a0a 0x50412489b4934b 0xc0c182869b1456 0x1f5439d874f1426)))))) (q (q (q (q (q (w 0x14ec29e819713aa 0x65e19182850d1e 0x1ac36a8735170d 0x29c0a082490dfe) (w 0xc1434d8a2b0326 0x280c14f8b610606 0x1f5c39f874f1426 0xc8c14281970fba)) (q (w 0xb443f789188327 0x208c43089a50326 0x1d542aa85051122 0x46403f41938bce) (w 0x143c1828621032f 0x28743a8868f0bf2 0x26d2287c323050a 0x1ba43eb45558e16))) (q (q (w 0x140c987cc8c43 0xf9c50541938e82 0x141429646e98c7e 0xd6c45088a516de) (w 0x8540fc470b86ce 0x454056421582fa 0x1cd410a82a3011e 0x50437a806b0e1e)) (q (w 0x1cfc3a78303060a 0x18dc37187dd0fae 0x1fa41b4869b1456 0xa142c281db0a1e) (w 0x20cc3fd886f0646 0x143e26b8b7e83b7 0x1d5614f84a90d01 0x3ec24886d30ec9)))) (q (q (q (w 0x8541518321014e 0x1ac4da871f0e6a 0xc0c18281410dea 0x1f743eb873f0e9e) (w 0x1a6c51586370dc6 0x76c2f0869d06d2 0x1fec4378323050a 0x64c45a870b1066)) (q (w 0x3d20edc0050e82 0x5401d432182ea 0xb9c0f345e18026 0x92c15946f58386) (w 0xa1c3b142b38562 0xccc22d470b8b4e 0x116e0ca89d08667 0x1d062d382870ec9))) (q (q (w 0x223400980110f69 0x1f56337829c8f9b 0xcc419784410edd 0xd7c37d44418d1e) (w 0x25e23b7c2b10566 0x8a418b47fb8ba6 0x27843a342298622 0x176445d48338562)) (q (w 0x1d34338488d92f2 0xfb41f789b69367 0x27460a7817687df 0xe424e9c14d0d55) (w 0x29bc3ab49df82a6 0x3b4075850705ee 0x3c006800b13c3 0x147a505c02b0052))))) (q (q (q (q (w 0x1d843eb4a0f88de 0x28ce13787569453 0x38607080e91415 0x1aaa074c5d70f11) (w 0x72505c3770d72 0x106c3c84a518bca 0x1074381842094f7 0x1c0e017802900ae)) (q (w 0x3d4078814b02ed 0x2b462e987889597 0x723e5c26f0f95 0x1b843ae4adf8bce) (w 0x2b862f387568dc3 0x9fa584cad10039 0xb40f381eb04a6 0x1b32588c0550052))) (q (q (w 0x5da596c5a50b4e 0xa407a80f1019e 0x1e22598c0530056 0x2ec5534b378baa) (w 0xa407a80f102be 0x57c0754aa78056 0x274c0bb4b398176 0x17a440649d393a2)) (q (w 0x2cf62f587569677 0x3b25a0c5eb0f59 0x2ec015802909a2 0x81c3064b4382be) (w 0xdb458a869a9693 0x66c194829c969b 0x6fc1bc82be969f 0x2d5e32d807896ab)))) (q (q (q (w 0x200a5acc5630d55 0x5d42cc859b0a06 0x2d8613b82649007 0x1ff2374c5590dd1) (w 0x6b413f8b6f83ca 0x154014802d0476 0x13d42644b718352 0x2e1e08f839c96ef)) (q (w 0x1acc3534b8d8246 0xe7c08e839a972f 0x2dee1ac8b7a823b 0x29ea5cdc5d30039) (w 0x3c006800b0bba 0x1f1253dc02f0052 0x182418b4ba18ec2 0x725d1c1090a42))) (q (q (w 0x2ea63d68ba78bc6 0x1e225d6c0c10971 0x18644fa4baf9502 0xac01483209763) (w 0x1fbe28287ee8643 0x1ef2190c2f50641 0xf944db4bb38cf2 0x2ed626b868087cb)) (q (w 0x3c006800b174d 0x2ee62db82a0976f 0x1d0c25585bd0541 0x16f63b386710dca) (w 0x1d0e3408a930975 0xdbc15881450d39 0x2ef623685d09777 0x172a323c6470df5))))))) (q (q (q (q (q (q (w 0x18dc4fe4bbf84b2 0x136026868e9783 0xc8628383210e05 0x20a41908a511019) (w 0x34005800f176e 0x1e412e83168e07 0x15cc2bd857d148a 0x20c435886a90d56)) (q (w 0xd541ab8361091a 0x14c007800d0016 0x2f0e381880b100a 0x12ba5e2c5db0039) (w 0x35a5e3c02f0056 0x2c07880f50296 0x2f1a0a5c02b0052 0x2edc3d64bc989f6))) (q (q (w 0x2f2e007800d0016 0xd5c5e6c3110919 0x35c0a882b102ae 0x3c006800b0176) (w 0xa0c381880b058a 0x1a6a5e7c8050962 0x19541064bd18c6e 0x2a0a5e9c25d00f2)) (q (w 0x3b2541c2c506ae 0xf9c25a4bd582be 0x28b41ce43e78ab2 0x75c5b74a2d8d02) (w 0x99c0d48029005a 0xd7c06082b083af 0x1eda5ebc283058a 0xcb41cd4bd98ce6)))) (q (q (q (w 0x2f762a98a9697b7 0x1d243ae8bdb17b1 0xd7413481ad055e 0xa0c381880b058a) (w 0x52c17b8757100a 0x2c5e584b10a0a 0x2f2a134c00f001a 0x7545ed4bdf8ce6)) (q (w 0x1d24373829d055e 0xb143f587f10e7e 0x2f8619683610506 0x2e0450e89c30c99) (w 0x57c1ce875d0eb6 0x2f3c05f80ed0da2 0xac014801f0562 0x1a6c1968283058a))) (q (q (w 0x2b3c03587af136a 0x202c1b08be11456 0x6ac3fb87f30e06 0xbdc3ab8805035e) (w 0x3400584b10296 0x15543b1406b801e 0xcb400f87470e7a 0xaba0d5c7f70fe6)) (q (w 0x28ac56781ab00d6 0x2f7c3db835317c2 0xa4c02a805306c2 0xa0c381880b058a) (w 0x2f24408848f100a 0x14140a582f70eae 0x340058bcb0962 0x1b82035c269001e))))) (q (q (q (q (w 0x20d42cc41ab865a 0x6ac1ce815f01da 0xa0c162802b0052 0x52c17b8757100a) (w 0x3400584b10a0a 0x1ac41886b7001e 0x1c0c405832d1796 0xc442b18a448297)) (q (w 0xd541ab848d0d56 0x14c007800d0016 0x52c381880b100a 0x3400587b706a6) (w 0x1c0c02a8053001e 0x1ac41886b70526 0xe2418b406b9796 0x19cc035414b840e))) (q (q (w 0x98c1ca406b9796 0x9a639481b48357 0x47c121813b0741 0x1a6c51582230886) (w 0xa745ed839d0d3a 0x1cf43ae87eb1382 0x7c3a38749143a 0x155619687f70fe6)) (q (w 0x28ac5dd808d0e29 0x1cfc509829f0d36 0x57c1ce875d0eb2 0x155415880bb01da) (w 0x1fcc015802906c2 0x201414182c50fee 0xcb403587bf09e2 0x340078bdf0f6e)))) (q (q (q (w 0x236381880b0016 0x28bc4088529010d 0x3c006800b09ce 0x1d543d644e789e2) (w 0x2f1c2cc88110d6e 0x1d1c3a6873d0fa2 0x139c05d80dd0562 0x2a9c04688310ad2)) (q (w 0xcb403587bf09e2 0x340078bdf0f6e 0x1c0c40582c50016 0x3b206ec8050506) (w 0xac014816b019e 0x2f4c35744e789e2 0xd541ab848d061e 0x154007800d0016))) (q (q (w 0x1b46381880b100a 0x372370c65916ad 0x1efc2b484e70da2 0x2c007800d00d6) (w 0x2f7c1a9808d1062 0x15402982930e06 0x236299881080d7 0x376035881b0cea)) (q (w 0x1f441ce858b14c1 0xac43a4874d0eba 0x3b405d80dd0f5a 0xa4007800d0016) (w 0x201414182c50056 0x202c196806b1036 0x13ac04640dd8e06 0x1edc1a986d101ba)))))) (q (q (q (q (q (w 0x154007800d0016 0x14c0bb881b0526 0xaba046c70300d6 0x1a043e289cf03ae) (w 0x3b427b87ad01bb 0x3400580bb1686 0xa0c0158029001e 0x2014162839d0736)) (q (w 0x28ca273c7031016 0x13dc598801d05ee 0x202c007800d0016 0x1a042708bb28eab) (w 0x1f441cd87550f5a 0x2c3a4874d0eba 0x206c405800f001a 0x1f4437384e68eab))) (q (q (w 0x134427b87ad0d02 0x1d5415880bb01da 0xa4007800d0016 0x1c0c40582c50056) (w 0x1d5603588050506 0x2c3aa8bc31751 0x14c0bb800f001a 0x1ebe046870300d6)) (q (w 0x7c0628b790e25 0x12545c240c58fee 0x3b427a880d018a 0xac41cf80bb02c2) (w 0x1f443be89cf0dce 0x138434087c70f8a 0x202c162802b0052 0x206c40282830e06)))) (q (q (q (w 0x138406e84b100d6 0x206c4028283058a 0xca433c881100d6 0x20a2062c7031016) (w 0xc6436880c50ce6 0x1ac02981770f5e 0x1eb2046c08d0e06 0x1ac41a940c58bb6)) (q (w 0x12ba0b0c31101bb 0xbc01586d189d6 0x1c4c29188108e27 0x342b980871036) (w 0x1ac046800b001e 0x2de4194829e811b 0x7c38a89b5014e 0x1ac40d87f70fe6))) (q (q (w 0x2c543e3873d06c2 0xb143e289cf0506 0x1c4e381880b100a 0x1edc05d85550561) (w 0x2c27b867301da 0xac014800f001a 0x14c0bb8283058a 0x234418836100d6)) (q (w 0x1556381880b100a 0x2c4c34d8a2b0e25 0xd84035881b0962 0x284c381880b100a) (w 0x13d459d47138f8a 0x273c15880bb01da 0x1eb427086810f8a 0x3c006800b0aaa))))) (q (q (q (q (w 0xa0c162802b0052 0x1ac40d805302ee 0x2014046883106c2 0x1ef2046c7031016) (w 0x34005808d0da2 0x236017802b001e 0x155607689d10991 0x14c015802909d6)) (q (w 0xa401585548da3 0x1ac04680cf00a6 0xc645e645558e06 0x34005839d1506) (w 0x202c40282c5001e 0x3143c447158e06 0xd4c32786b1003a 0x2c18b8311041a))) (q (q (w 0x154029800f001a 0x1e242048a7a818b 0x15f4357864f003a 0x1d402b84f5090e) (w 0x3c006800b0aaa 0x139a243c06b011a 0x273c38a82b102be 0x1a043e886e70f8a)) (q (w 0x155427b87ad09a2 0xa0c007800d0016 0x1c0c4058805058a 0xd84243883089cf) (w 0xc44106831909ce 0x201402a800d062e 0x23403987031016 0xe2c3898830890f)))) (q (q (q (w 0x1eb42688681090e 0x34005855509ee 0x33c3688811001e 0x2014162806b011a) (w 0x21a243c7031016 0x204424381090a46 0x206c04680cf0da2 0x34005870300d6)) (q (w 0x1d543db4487801e 0xc6c541853302be 0x1b9c243880906ae 0x13dc3d686810fa2) (w 0x1b44408855509a2 0x34005808d019e 0x202c40282c5001e 0x236035881b0e06))) (q (q (w 0xe6c13381d516dd 0x1f443738029005a 0x1f144e78ac90352 0x1f1c39e8aaf06ae) (w 0x202c40282c50636 0x17b43ab41d58e06 0x2c2998bd884cf 0xf44414800f001a)) (q (w 0x202c035881b03aa 0x75604688150e06 0x57c4e78bcf01d9 0xa43408a2d0f8a) (w 0x23440a82c50056 0x202c18d880506ae 0x15402982fb069a 0x1eb426d87030526)))))))) (q (q (q (q (q (q (q (w 0x2054035881b0cea 0x340ea87bd011a 0xe6a1a6c00b001e 0x1b9c56481d783ae) (w 0x1a043e287d1139e 0xd3426884ff0f5a 0xd5c18d81d50f7a 0xb14007800d0016)) (q (w 0x75640287031016 0xabc3e886e703ad 0x136c34087c5139e 0x202c162806b1036) (w 0x205440282830e06 0x19e43db41d7811a 0x3400581d7065a 0x75e381880b001e))) (q (q (w 0x5341a6c1490e29 0x1eb2243c15f02ee 0x3c006800b03ae 0x1eb427e8b3a83af) (w 0x139e007800d0016 0xca4110c2210539 0x1fdc00f858916f2 0x1fcc5bf8097812e)) (q (w 0x1f4437387830fee 0x1a043e3873d0f8a 0x2054035881b09b6 0x20141628283011a) (w 0x25a2aac7031016 0x1f1c39e87f70fe6 0x136c34087d10dce 0x1abc32c848a812f)))) (q (q (q (w 0x1c4e0e085ce8da3 0x15e42bb86e100f2 0x106c29180870da2 0x3c00680570016) (w 0x2cdc40d802f0052 0xd5404b84b507c6 0x204424787c50f06 0x2c3d684db0d02)) (q (w 0x205440d800f001a 0x202c40282c50506 0x1ac27385090e06 0x86c1cd402f811a) (w 0x6d202bc329053a 0x12d41f783eb13ae 0x1fcc00f8b8b0a8e 0x1a043e287830fee))) (q (q (w 0xc3a03cc48f09b6 0x794022827f0712 0x1e40bd829d0632 0xabc05f81a900ae) (w 0xa4016802f0562 0x1b9c0ea848d00aa 0x1f144e78bd70fa2 0x1f1c39e84e71022)) (q (w 0x2c3d684db0d02 0x1ac40d800f001a 0xb14141808d102a 0x1ff4381880b100a) (w 0xd745b882ae805f 0x1f144e78283005e 0x1c0c40582c50d02 0x3400587ad09b6))))) (q (q (q (q (w 0x201440a881b001e 0x2d7a017c08d00d6 0x2ce428740798652 0xac0148547158e) (w 0x2e2a043c48f09b6 0x2f5c3fb87f3003e 0x1cf403c87c5139e 0x206c26d86810f8e)) (q (w 0xa0c046881500d6 0x1c0c4058805058a 0xd740d682ae80f3 0x74c17c808700f2) (w 0xa4c2738811005e 0x1f143c189cf0506 0xb1434087cf0f32 0x1eb426d87031016))) (q (q (w 0x206c007800d0016 0x2014046881500d6 0xe7c05d8bd4805f 0xa41ae82410566) (w 0x1c0c40582c50056 0x3b203cc8050506 0xa415880bb090e 0x202c16280530056)) (q (w 0x201403582830e06 0xc641108b78810f 0x5245638311136a 0x2ec076815f02ee) (w 0x14c0158029003e 0x1cf414187f70fe6 0x1f3c3cc87830f8e 0x21c1aa807917ae)))) (q (q (q (w 0x273c3e886e7005e 0x136c16286810f8a 0x1ac40d87ad100a 0x75424687031016) (w 0x123c005800f001a 0x1e42aa808d102a 0x1f44373802f010e 0xb1434087c5139e)) (q (w 0x2014046881509b6 0x202c035881b0f5a 0x2c007800d0e06 0x1e45e387bc80f3) (w 0xbc005800f001a 0x5240b089d2805f 0x1540298177029a 0x2f3c06e86aa80f3))) (q (q (w 0x14c06b883502ae 0x2054149870300aa 0x2784017800b011a 0xbc03c802b0052) (w 0x3c00681d5091a 0x1c0c149806b0016 0x1b842a08bae812f 0x203435486ab091e)) (q (w 0x13fc28386891022 0x35c07680eb09a2 0x23440a802b0052 0x754246802f00f2) (w 0x1ac005800f001a 0x1d2c3bb87030526 0x3143574097812e 0xa4c41a81510d56)))))) (q (q (q (q (q (w 0x754246808d0e06 0x1cc005800f001a 0x1a1c0754097812e 0xac014809701da) (w 0x754246802f00f2 0x1ac005800f001a 0x278204bc7030526 0x1e404b838b01ae)) (q (w 0x2c0ea848d005e 0xac014800f001a 0x23403582930e06 0x1e62068a6e805f) (w 0x1ff417b81d70a11 0x234035840d00f2 0x2014017883106c2 0xbe203cc7031016))) (q (q (w 0xa4016850703ca 0x203204bc7030526 0x97c03cc09700f2 0xe5407680eb04aa) (w 0xa4005817701ae 0x23401780530056 0x3aa04bc70300d6 0xac0ab80ed00f2)) (q (w 0x1e604b814d0052 0x1a043e28a13149d 0x9ec17b80c58f5a 0x3c006800b00f2) (w 0x20c440d82c500aa 0x23440a8805005e 0x1cc381880b00d6 0x55c07684d101d6)))) (q (q (q (w 0x25c0a680290056 0x1eb43e8868080ab 0x73415782f70e9a 0x3ac26880550352) (w 0x1cc0ab814d01da 0x3c006800b012e 0xa0c162802b0052 0x2014017883106c2)) (q (w 0x293a02ac7031016 0x25e3a480798fd6 0x3400580e10189 0x202c40282c5001e) (w 0x206c01788310e06 0x1344046881500d6 0x57c1a68176818b 0x1b9c15880bb01d6))) (q (q (w 0xa43e287d1139e 0xa0c16280530056 0xbc418836100d6 0x154381880b100a) (w 0x12d40bd83e481bb 0x1cfc3c3829d07ce 0xc4438a83190eba 0x296434f848d162a)) (q (w 0x3c006801f0016 0x1542a487f70fe6 0x123c283880d09a2 0xf4441484ff1022) (w 0xabc5eb881b01ba 0x5dc0a4815f017e 0xd8415880bb01d6 0x202c162802f1062))))) (q (q (q (q (w 0x2014141808d102a 0x14c062802b0052 0x1c52070c70300d6 0x52407087f10dce) (w 0x2ec075815f02ee 0x14c01580290562 0x20c402a8361058a 0x1c0c40580c5005e)) (q (w 0x14e402828300d6 0x3ac4da815f14ad 0x1a7c05d80c113aa 0x2dfc1f3853100ae) (w 0x1ddc3ae87eb171a 0x1d1c3a587490e7a 0x2044406848f00a6 0xf4441484ff0a0e))) (q (q (w 0x7c26880c501ba 0x1fdc3f9802b0052 0x20141b08283058a 0x20c42a487031016) (w 0x2054035881b005e 0x25c402401f811a 0xbc41887031016 0x23440a806b1036)) (q (w 0x1ac527881a8057 0x1c0c405802f1062 0x14e402808d102a 0x14c3f886e7010d) (w 0x20c41b0801f0056 0x1c0c4058805005e 0x2edc33b8828803f 0x1eb200fc01f1002)))) (q (q (q (w 0x8fc1cd402b967a 0x6040bd829c805f 0xbe125802e80a7 0x28ba02aca1d0eb5) (w 0x21e068806b89e2 0x1a72046c25504fd 0x1aba04bc1390276 0x182a062c6550aee)) (q (w 0x12ea06ec51908ee 0xb437a40e1891e 0x12e209cc01f0052 0x1a7209dc4970a86) (w 0xd941d041618aa6 0x745888ae08303 0x6b6006800b001e 0x3a20eac6330c19))) (q (q (w 0x3c006800b0272 0x2c59d882904ce 0x3a6406800f001a 0x79c00e81c315a1) (w 0x3c006800b005a 0x2d02014c01f0052 0x3c006800b0642 0x2c3ab80e9035a)) (q (w 0xa6014800f001a 0x1aa2016c5750991 0x194c5a440e98c9e 0xba4172802a8273) (w 0x3c006800b0052 0xb7c15f400b803e 0x65414382a0801b 0xb7c1b88ada801f))))))) (q (q (q (q (q (w 0x12ec22f84b8803f 0xf3c1e5845a8053 0x6b6113820a8057 0x3b20ebc2cd15d5) (w 0x154c34c40ed89fa 0x86e22783da83cb 0x1e24110c5d70f21 0x8fe0058626844f)) (q (w 0x17a120c00b13b5 0x2c1a4405f8016 0x99e005862c8497 0xfa13dc00b0fe9) (w 0x2c431403f8016 0xf6005803c850f 0xea038c00b00e1 0x2c036403b8016))) (q (q (w 0x1be005806e80db 0x2df217cc00b1535 0x2c5ca43218016 0x2e00585e08693) (w 0xaba1a6c26d0741 0x146a1d0c283058a 0x16e43ea43cf941e 0x25c12189b487b7)) (q (w 0x28b204bc69b1456 0x1ee21f2c5890b0e 0x21e40098011002a 0x196c1bf86a887df) (w 0x1aaa22fc6b508b7 0xfdc2e644878702 0x13fe0e085ca89cf 0x127a284c1250219)))) (q (q (q (w 0x16e43b1449d893a 0x8d44ec8266893f 0x824307450f8c0a 0x155630a85fc8a8f) (w 0x35a1a5c34b047d 0x161e07a80f3013a 0x16261b686410d3d 0xc522f0c10b0a3d)) (q (w 0x10e428c46278216 0x1a2618e868e8c5b 0x1b463c18a13144d 0xd32231c46316d5) (w 0x27405c434d84d6 0x20c02880f501e6 0x156c4da4051810a 0x1a740a184b88107))) (q (q (w 0x27600b810c810b 0x1e20a1c283053d 0xf1420440798f0e 0x1b86269889a8973) (w 0x29d237ac32f13a9 0x6ec15c470386fa 0x1d2e104860c8e2b 0x22023aac2f710e1)) (q (w 0x1d5402846cf8d9e 0x19dc44088930d9e 0x14644086751102 0x1a3a367c3610741) (w 0x101c4d547558646 0x1ee618e87ca8f5f 0xae23f9c3230099 0x152454847f5870e))))) (q (q (q (q (w 0x1ff61628a988fef 0xd9c5644801865a 0xc860098320900b 0x25d2404c051146d) (w 0x23b2405c8b70386 0x9ea406c8ef0ce6 0x14400880150026 0x9cc40485cc9023)) (q (w 0x204240ac0510cb2 0x543dd481b94ca 0x1eee02880130022 0x2052414c2d10ff1) (w 0x543c44815871e 0x1e2602880130022 0x119e20e84670841 0x12e20d6c18b0359))) (q (q (w 0x9642fa44b988da 0x61e10c81868beb 0x174210cc2df16a9 0xee400448318c9e) (w 0xee62d185548013 0x192a2aac81d16d1 0xa4c0ed464b80fa 0xae012802a83b7)) (q (w 0x197a0c9c6950325 0x76a32ec65d00ee 0x74c0c941db8d2a 0x74e2f388b08327) (w 0x1322190c0510641 0x984190465f81aa 0x218e02181ea906b 0x131c438c15713ed)))) (q (q (w 0x13bc2b484c90d4e 0x17944b9487980a2 0x21e458b48819252 0x112c1ef48798d6e) (w 0x22e21efc41d083e 0x443db48938bb2 0x1ede0288013002a 0x226e4bb85d31309)) (q (w 0x288c3e949d38ce6 0x27661fc84c693af 0x1aa24edc2630cc1 0x195435349e18cae) (w 0x2782513c57b141f 0x6340e74a2d871a 0xe7c2e7062e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1144037462735388731),(4,30830375736082308503060484),(5,7600842271575050961040),(6,7121298996997744017558),(7,1387139475112747028),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,106663500726384),(15,1040437629345521833),(16,17047027838),(19,11953868503918762827842),(20,12617969311018801291286),(21,210470662604424519479910858758),(22,986407080079646870),(23,11806208974138999431207),(24,13423149193),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(32,12396644407632502292552),(34,12886352043),(38,37782916629923850497703956),(39,15089778950057228369924),(40,145),(41,11363464596172608692259),(42,3121473),(43,792374714829109685930913316909),(47,112161730035856),(53,123709756727446),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,12655038445049581412407),(61,12080996517),(63,237711691473129644083082559492),(64,12027736557651680100423),(65,970583377699784130053646974982),(66,945889557857503962288917987359),(67,123709756727479),(68,123159329751240),(69,1270064574820999191),(70,105565935509676),(75,970660447901263577446470516742),(77,126033542186047456325828627),(78,837759151493054619),(85,1243022086335799314),(86,1243039678521843730),(92,954862087519248530),(97,119860995530849),(98,1148547112294277310),(107,963870386419851410),(110,1062978719374237898),(112,12617969311019002544150),(116,1153061708111863998),(118,7859218286896368222344),(137,1008905280966795316),(142,11806208975238511067165),(156,1062978720179380399),(157,12618009845614873600022),(161,11363464596172743024660),(165,1148547110146531482),(176,1720444882751512638),(178,1297071879269629980),(179,1297089471455674396),(187,1008911880453079196),(192,172876403910419723494068121908872589918212),(195,1342132618984276011),(201,810717755874910249),(203,237711691473129644083015450628),(208,98967523492005),(209,98967322140834),(210,98967590576290),(211,98967590600869),(213,9372022455321329320094),(214,102266259726501),(218,10847144907794660253730),(219,614080526323379183558149144696),(230,819750800968704162),(231,5050889501158213557734320394002586),(232,1035927981531652258),(233,126455112409190),(234,129758144053359),(235,1896081969482571831),(237,92367500042293),(242,1720444884026613847),(247,13624737989),(266,1342130966160039973),(268,869295345141883030),(269,130305551278274),(272,900826588974825575),(275,1035937878478438546),(276,104466155413658),(287,1139541013624488080),(288,8781708628913437245584),(293,1139522868864327824),(294,98967321714740),(307,8781708629464334024848),(308,14647174186978827886626),(312,11216124826914795126824),(313,9408915964909761839248),(317,1071983717927633042),(318,97318457409704),(319,105564995961004),(320,105564995961000),(323,972895730032459922),(345,11437233557518980341782),(380,8781708629464333967504),(399,954868682508214336),(400,113261375971486),(409,208915598319661),(410,4237314471934653280185028529401894961879760900),(411,869299194237984922),(420,571993285255278369058466283664),(421,9335119983614289748112),(422,18776927656597554358921924727409786884),(423,1135012671898730676),(424,14228742341),(436,1720444884227678255),(464,11437274093764252966950),(476,1630365194897940554),(477,510089935508051612032952303656),(478,138553901154417),(479,128451984265228652957433923),(481,126455917715508),(487,14698537114),(488,13872496532316647596085),(493,11363685296194319745077),(494,116561655931074),(495,7969948313477736579208),(496,116561924391109),(498,36573585139570535077216312),(499,103367843446410118131474505),(503,927841590474686518),(504,136904230830164),(515,963883583378350274),(516,1035941177416278210),(517,1035945575462789314),(519,981877086132903976),(520,12617996333166656446483),(544,63140865368408026115770579546793967620),(554,927840490963058740),(555,2341916595716227675152216090468416239255049467068600598532),(556,9335065933273479258269),(557,1153061707843117231),(559,1148557008704118959),(560,114859537981652103437107245),(561,12618072894360322195535),(563,972891332455989384),(564,1004421478052601992),(573,14020642457454377394229),(574,11437553315291949621270),(575,12396716465226540220488),(579,1153061707239137439),(580,114912791199944),(581,123159329751244),(582,873800593164091450),(590,14647124667723489001476),(591,1878060973500547109),(592,130857723322411),(604,126457461932231),(606,900818889104326697),(614,8523395679932774949014),(626,1008923977697927257),(627,127007083487398),(639,130857387286697),(644,837758051981418642),(647,4807512969243795235155753087295632),(662,1121520016770474167),(671,14499631758486225944580),(675,1062978718233223331),(678,1387141124581662749),(679,15532428756830967447572),(682,569483248557709473859642834972),(686,1947346557762028715567063146561542),(704,76775312950217184135258313),(707,65289890294415920855236744),(708,14093884491595489140783),(733,1071983718196240559),(734,242662847204281874212022796308),(752,120410080764051),(762,102266125508775),(764,1711436585461309485),(765,1040455223880638665),(784,209465488818238),(785,16643915817),(787,986391685037899923),(788,16644833376),(789,16913375466),(790,129207516225731),(803,963155738054457713162245505030),(805,23576414872910430543773702),(814,139654017663206),(815,999917878961954975),(819,130857387352239),(824,237501088940082),(836,1711436585125814331),(870,14351864145614343290884),(871,11437553318590417379366),(872,15237582610421116452943),(873,1769969080590188548),(874,14647012050793696116740),(875,14794586003383372529668),(876,14942159955973048942596),(877,14794631044877875544068),(878,15089787958356128956422),(879,14698496159),(880,12618144956902162472982),(881,1711436585461309493),(882,3514709),(883,3547457),(884,38387564133289736123572297),(885,130857387614403),(886,130857386434599),(887,14315015698961427202052),(888,9445602264933595480233),(889,14610163604140780027908),(890,973058652614369719949035962372),(891,14942204997467551956996),(892,127243058445614023782727747),(893,14351918195407746891782),(894,954869236425367636),(895,14610172612439680614406),(896,126034132625999394608021571),(897,1148524020133863590),(898,9298059801250782437461),(899,233103042428978),(900,136350717116529),(901,229253677752355),(902,3252501),(904,1117002666804650025),(905,1071983718196175017),(906,855785096552456355),(907,14352044296198253010978),(908,1116998264529788969),(909,3219739),(914,1720444882952659003),(916,3252519),(918,1531290399598616581),(919,3186987),(920,96718234826099056934559785),(921,17614096474918247351157474233877225490),(923,2498843),(924,12617996333166656921670),(926,3416373),(927,3449141),(928,231452701007907),(929,36573253062157757671997462),(930,11474167581912007639088),(932,3449143),(933,1071986469458370723),(934,3547447),(935,3383611),(936,3416379),(938,1711436585125765173),(939,873790697559441448),(943,1071983718196240547),(944,227055728476210),(945,229254751731762),(946,231453774987314),(947,235302065684530),(949,1878059874593202226),(950,3252551),(951,64639999035156959577150164286625153030),(952,3187019),(954,1878059875398467634),(955,3514711),(956,3514715),(958,3416405),(959,3449173),(960,210564597612600),(961,3383639),(963,3449175),(964,1035941175671111782),(966,873797294629208116),(967,1720444884227702831),(968,900826588974825544),(969,208915598811196),(970,943375599862390902384969048114),(971,231454378967090),(972,3514721),(973,1053948976305422442),(975,3416421),(976,3449189),(977,3449191),(978,3121515),(979,3416427),(981,3481963),(982,1116999371088609400),(983,69823362217059869948977315),(986,1008912980031717472),(987,1135020367473262716),(988,96718677764131257345040425),(989,927847088032825408),(990,954869784503271508),(991,963876983758012502),(992,130857655943341),(993,1058466322244468931),(996,3449209),(997,96718234826097957422948393),(998,8265069193209423577184),(1001,1387144423317872681),(1002,11363640238757300838436),(1004,16711123056),(1005,140754200232129),(1008,116556621946897),(1010,986406529182982294),(1011,1135037963753324746),(1015,16711950529),(1017,37782916625420250870333460),(1018,1148520721666203814),(1019,14093884491596361900119),(1020,4612194957624632320041),(1021,139653412798577),(1022,11363487116369903132708),(1024,11363757335096324431908),(1025,9445746397714931343553),(1026,11437553315291949621286),(1028,113262516822174),(1029,9150409311109021220904),(1030,100063880609846),(1032,1071983718733037726),(1034,1148549312122708151),(1035,9298230999067840258243),(1037,1071983718397493406),(1039,968378385838825619),(1040,954855485818429480),(1042,8634112177563251892320),(1044,4612194960923368529961),(1046,1053965466630742112),(1048,1148547113099509926),(1049,153522700824964436900500914196),(1050,131405465313438),(1052,9371954918370892693679),(1054,1720444882952609847),(1056,15704498285),(1058,1004404981955256466),(1060,109411956125732189210689610),(1062,14094366414690983854139),(1064,1144042956669296749),(1066,14094177263506634293307),(1068,864791192536604731),(1070,1053965472737763434),(1071,123160269299912),(1073,905324691983769764),(1075,1153045214564909249),(1077,1071983718196175011),(1080,1076469725167542416),(1082,3121467),(1084,140204444491991),(1088,15436677222),(1090,9445602263833815416989),(1094,139653413142654),(1097,138549740404839),(1099,69958594530104525375331509517569540100),(1101,16913318012),(1107,1638568),(1223,1117015867253227609),(1224,1884281),(1225,16644882552),(1226,2031846),(1227,864790092622274615),(1228,126458065264724),(1229,6715371514092491055158),(1230,7084369471803746623542),(1231,7084369445960928378933),(1232,1035927977974439990),(1233,905324691513983140),(1234,16711024724),(1235,15033376864),(1236,118761685827767),(1237,127006881947811),(1238,7969817691493806293128),(1239,13872816301085404364855),(1240,1148557009912447166),(1241,170980635459634),(1242,14462598659850004201478),(1243,1582191371073917402547305542893572),(1244,3456755716564354659121853792878012350811127812),(1245,986402131136774339),(1246,986402131338100931),(1247,1040453574210543817),(1248,1711436585125814325),(1249,1711436585461358645),(1250,1720444884026351671),(1251,140202431078602),(1252,140203504918735),(1253,140204377497775),(1254,1148557009912447198),(1255,3383607),(1256,1008928924963709084),(1257,16711991420),(1258,14499483139698522718212),(1259,29621708139352918076047401),(1260,999917878962151625),(1261,1076488969238724799),(1262,15436873824),(1263,7084410014100092207259),(1264,1153061708111528111),(1265,8265042121578645217351),(1266,7969898764534040232086),(1267,123158725009504),(1268,122060489056403),(1269,1148548761293119647),(1270,15033229408),(1271,136901949841574),(1272,130306826412186),(1273,131403384914083),(1274,4612231013361833705528),(1275,1076469725167599760),(1276,9298082356639026282652),(1277,1630371791967707210),(1278,1630365194897940522),(1279,1071985917487964323),(1280,1121506819476553878),(1281,11363757331797856657444),(1282,1040449725718405270),(1283,127008023060646),(1284,38387453335714659312222246),(1285,1148554809076883643),(1286,1387139475112869893),(1287,1153061708111790287),(1288,1148538315932745878),(1289,3383679),(1290,1058467972921188506),(1291,314466089897996495040727793726),(1292,1030031402612367521627907743794),(1293,1400655222199984169),(1294,3416445),(1295,41210814433558416948310777629386670140),(1296,1058466323385409690),(1297,169881123831858),(1298,1720444884227965007),(1299,1153061708111732943),(1300,209463542431794),(1301,210015244378174),(1302,1153061708111470767),(1303,1013430327178879126),(1304,1040453574143320214),(1306,2629941),(1308,130857387614409),(1309,1153061707843354831),(1310,1720444883154165822),(1311,1148521271623344282),(1312,130857387352233),(1313,869297544769233046),(1315,986392784549527699),(1316,94905288805022433649508378),(1317,1720480069539602519),(1318,1720444882952658999),(1320,106663500726345),(1321,3137917),(1322,15973802023),(1324,14093884482798926389303),(1325,11437733460926311882802),(1326,767594763965891369342295531570),(1327,130857387212871),(1328,1693419986250899511),(1329,8818439988574923710608),(1331,8302007716803024961672),(1332,1153061707239137463),(1333,15436677288),(1334,9445881505703416832144),(1336,126458199416918),(1337,140754200109225),(1338,869299193969451174),(1339,130857387286691),(1340,8523224525002375504008),(1342,2271904730338006148787891343589382),(1343,11363739320698083385380),(1344,103366958029716727928602697),(1345,11806208973589176557600),(1346,11437260579666835972118),(1347,208915598762044),(1348,93694149362606511313272854),(1349,117571246064808974679588868),(1350,1720444884026662999),(1351,1121496923871953046),(1352,1720444884228071518),(1353,3088727),(1354,29622150964808873643917362),(1355,38386863053415099488682022),(1358,14056914439506498437162),(1359,1148557008100139191),(1360,1720444884026400827),(1361,122060287959223),(1362,1040453574143418569),(1364,16711745721),(1365,1153061708111864030),(1366,1148520721598955670),(1367,11363464597822077575204),(1368,77078319276469324007325883),(1369,128656686538949),(1370,15705358435),(1371,9150512897751291920504),(1372,102266795630643),(1373,1153061707239055519),(1374,1153061708312830127),(1375,93694149362606511313272870),(1376,11437274092114985426982),(1377,8633941019887496151101),(1378,1117015867520950392),(1379,871613154393549479224541831200),(1380,11437260581316170539046),(1381,67707815756651370304929928),(1382,1720444882482872351),(1383,1720444882482815007),(1385,1040435979809480854),(1386,1144037465285902431),(1387,14094177263506634424379),(1388,1040437629546848425),(1389,1040435979876753577),(1390,981901272838471763),(1391,106663500726313),(1393,14227923028),(1394,208919893876844),(1395,15436775508),(1396,1148548761561784510),(1398,1058450378654703779),(1399,8302034751047589240992),(1400,819754099503210553),(1401,116560313409685),(1402,972891882211803305),(1403,864790095776915513),(1404,2031784),(1405,855787295844130979),(1406,7416419872882147115156),(1407,11275280424),(1408,1376377),(1409,140754200109240),(1410,1058450378654703791),(1411,140754200223928),(1412,126456857641106),(1413,1711436585461702716),(1414,1053941277374930996),(1415,12618144953603694714950),(1417,1720444883153903647),(1418,11437481256048577101871),(1419,1153061707440644286),(1420,1004407183126257823),(1421,1117015867521663096),(1422,8043744285420178628660),(1423,905324691983769766),(1424,38387859380279605239406648),(1425,14228070484),(1426,16644735060),(1427,15532428756830967447588),(1428,14228717652),(1429,7969898764534040232084),(1430,1751954682080706564),(1431,136903559970902),(1433,210563054059570),(1434,38387010757986372278476850),(1439,1878054926186668085),(1442,126455112474726),(1443,14228455508),(1445,12080971828),(1446,115463853326510728799469615),(1447,11363487114170745634861),(1448,1076477972109123778),(1449,228706942304350),(1452,1153061707440677054),(1453,3137857),(1454,1008922878186037335),(1456,71938207566063035659657382),(1457,118210252177591),(1458,1693419986250801193),(1459,122060220833975),(1462,14093884491596361588791),(1465,14351949740946371952644),(1466,14630576218),(1467,122060220735638),(1469,96717644530287048760139807),(1473,8486367034861421453376),(1475,11806208975238779568157),(1476,1693419986855043128),(1479,122060220735686),(1480,14899961883),(1481,136355146301539),(1483,1148557009174143198),(1484,127008023060663),(1485,106663500726375),(1486,9371810780636921716795),(1487,1144031961552691283),(1488,207264519176242),(1489,72241988691608263229661343),(1490,136904097587383),(1491,106663500726393),(1492,136352462291090),(1493,10441199443482421362692),(1494,103366625961301253300871199),(1496,4612231012812077891640),(1498,1693419986183954488),(1500,11363640236558076231700),(1501,115463853326510728799469599),(1502,1071983718800384166),(1503,130857387286699),(1504,1630372891680661546),(1506,873787397950611559),(1512,1720444884228071486),(1515,11437373174605322559519),(1517,96718677547956825762471984),(1518,314464276250909056229360156710),(1520,115759333264081156944863273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475277,get4 s2475277 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475277 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99a097c12f06a5 0xae2519c051040e 0xd4428c4a37837e 0x1194222848a948b) (w 0x24a2527c51908cb 0x24b252bc5d30bca 0x299652b89730bae 0x104e209841508a1)) (q (w 0x30c49c852912ad 0x17642e988b48187 0x10540e98972882b 0x105633a80c283a7) (w 0x2a2ecc25b0c21 0x2342537c0510022 0x17744614a7b8786 0x24b254cc8d1119a))) (q (q (w 0x43254dc5d70ba6 0x187c48c4aa78142 0x240c2e988fe95a3 0xc7e18f891295c3) (w 0x29ea575c2c51511 0x14cc46a4b118cee 0x19d433b88c50ce6 0x2cde33b83c29663)) (q (w 0x22f259cc0430499 0x115259dc8bf0516 0x2cf623b856f0cb6 0x2d0618782ff117d) (w 0x1a3c2d183190eca 0x234442088cf1782 0x115412e82630ca6 0x1e9c29488c90aca)))) (q (q (q (w 0x1a643f587e9143a 0x11dc5888b3d11ae 0x123c33988d50c66 0x150433a8677118a) (w 0x1594404830e9623 0x232445f85cb0ac2 0xc6429481ed05fe 0x28743d3868f1782)) (q (w 0x2a443f587e90eca 0x150433a88c50b46 0x19dc33988d50c3e 0x2d0e0e3818e967b) (w 0x1b0c40481750761 0x8c434488c10b96 0x10cc18a8631117e 0x2efc308860d0a2e))) (q (q (w 0x234430f868f0632 0x159422a867311aa 0xae21d8c6770ac2 0x230445e81cb05c6) (w 0x28cc45f8725107a 0x1f5c509869d06aa 0x15842b284550762 0x23221d8c6770a82)) (q (w 0x233c1d88b498a52 0x231424788d1167a 0x19cc46a8b110cea 0x287434443b18cee) (w 0x1a2452987249623 0x19dc1d88a7a967b 0x235c2b18b488763 0x231433988d50762))))) (q (q (q (q (w 0x23121d8c6750cee 0x19cc46a86750a52 0x4b41204b498cee 0x96412983ad0766) (w 0x22f446082e30572 0x28cc45f883d0e4a 0x17a096c0510cee 0x144094824103fa)) (q (w 0x5cc13a805e83fb 0x14417a83af075a 0x184c250830685c7 0x2304344835b063a) (w 0x235451988bf05c6 0x10cc0fe80f70ce6 0x2d24464851b0a32 0x19dc1d886a711ae))) (q (q (w 0x7f63f48751143a 0x42c02f850f00dd 0x14421c84330206 0xc2c2d381f885c7) (w 0x1cd445e828b0ec6 0xc9446086f706f2 0x1a3c17188bf0d12 0xd5412d860d0c26)) (q (w 0x1fa450e875103fa 0x14ec11d88730ffe 0x146433988d50a7a 0x2d24464851b01ee) (w 0x19d4462848f0762 0x4b20fec5f70cee 0x235c0fe869d06aa 0x4b633b83b10d4e)))) (q (q (q (w 0x27ec32185cb1199 0x202434e87e90f4e 0x19dc33988d506aa 0xc640f68b4083fb) (w 0x28743d38a870c06 0x168c3f587e90eca 0x19dc33988d50c32 0xc1c54888d0860f)) (q (w 0x108c09688cf03fa 0x123c5a488c90a32 0x1a9c46b8675118a 0x7f603b86770762) (w 0x1044ea821d0cd5 0x1794543853b0a7a 0x1eac3d387df0f66 0x108c468863713f6))) (q (q (w 0x26d43ff8675118a 0x8ec2ad86fb0ee6 0x7f42ac8873106e 0x232c1d886a711ae) (w 0x19cc46a88cf0c32 0x2c3446b40418cee 0x7f633b83b10d4e 0x10bc03881ff00bd)) (q (w 0xc3c0208455086a 0x22fc08481030216 0x1f7c543831905fa 0xd543d487ab0eca) (w 0x1614247869b13f6 0x168c2fb86a711ae 0x232428c84230a36 0x231433988d50a52)))))) (q (q (q (q (q (w 0x1441d886770cea 0x7da020c5f703fa 0xbfc10b86ef0e5e 0x180c4fd8249030a) (w 0x14f446485190846 0x1e9c543853b0a52 0x1fac3f48765143a 0x1ffc2d186190082)) (q (w 0x19d4462848f10e6 0x19dc33988d50762 0xfb42e488cc8083 0x123c1e586f907c6) (w 0x7f633a8677118a 0x98c4f98233061d 0x1e3410282e30c1a 0x10cc21c845500be))) (q (q (w 0x42c0818109086e 0x2d840d3421780a2 0xe64335421d8312 0x1b0c2ac88c10882) (w 0x231c020869b1522 0x230c2998a391196 0x1fb43d985e5150e 0x23143d587a70fbe)) (q (w 0x186443987ff0cea 0x19dc33988d50c6e 0x14a428c88c88083 0x19cc46a8675118a) (w 0x27ec21182fd8cee 0x19cc46a86370082 0x2cc446540418cee 0x235c35386b70733)))) (q (q (q (w 0x2022020c6770082 0x56c2e585c908e6 0x23242af88c687db 0x110646585290762) (w 0x28e446383b10225 0x19d446285e51186 0x10433b867311aa 0x21e41d888c68083)) (q (w 0x1041e146038cee 0x19dc1cc40418cee 0x11ac59c841e8733 0x14042e682610cc6) (w 0x17dc020865d0732 0x1bd4460466b8cee 0x15643618a87136a 0x1a642ca87df028e))) (q (q (w 0xc1c22287ab0d36 0xbf4211843d13f6 0x8ec131853b0a7a 0x19ac23a83f70cc6) (w 0x14044df88c7091e 0x1ffc33a88c5106e 0x19741cc863310e6 0x235446b85f70082)) (q (w 0x27ea0a3c6770ce6 0x179446143078846 0x51e33b81470cd7 0x1bd628d815308a9) (w 0x14a417e88c908e2 0x19cc46a8675118a 0x1aac37cc2630cee 0xe640a386b70e5f))))) (q (q (q (q (w 0x180c08941478082 0x19cc46a8675118a 0x160a089c1470cee 0x230c1fe88c70762) (w 0x1cc13085e50b9a 0x11dc089865d0cc6 0x17dc33b8041028e 0x231429984408083)) (q (w 0x19dc33988d50cea 0x19dc02088d08227 0x51e27784c68083 0x1a221ccc1bd03cd) (w 0x12e21d8caa114a6 0x141c20b444189e6 0x5640ad82ba8c07 0x1ece3298a7a8f1b))) (q (q (w 0x27ce46b864f0785 0x195435c848708a9 0x10446787b30226 0x44c37c4a7b8cee) (w 0x287457283ae961b 0x232c3f486c302da 0x19d446285330d32 0xebe33b867311aa)) (q (w 0x14cc465816d0b31 0x2c341d786870d0a 0x174c466865108aa 0x19d44628a7b11ae) (w 0x1ecc319861f0226 0x19cc46a8041119e 0x42445f43af8cee 0x232450e851b0d12)))) (q (q (q (w 0x231452685290fd2 0x19cc46a81130cea 0x2b4c03646878cee 0x146c21c8151020e) (w 0x231429482fd1192 0x233c33988d50cea 0x29ee08986770082 0x179c44f82e715b5)) (q (w 0x1be433b85d3119a 0x194422a8687117a 0x187c08985d3119a 0x230402088cf0f66) (w 0x19dc33988d5075e 0x19dc02088cf13e6 0x232423686f4875f 0x19d4462852905fa))) (q (q (w 0x44c33b867311aa 0xebc2e585c904be 0x2842844687966e 0x13bc517859702a2) (w 0x146c24485c9080e 0x4b40b684548a13 0x2cf446086c30b32 0x142451c8501118e)) (q (w 0x146c21c8217117e 0x232c46484370866 0x2314299852905fa 0x187c02088cf0cea) (w 0x1a1c35788d7166e 0x19cc46a83af0226 0x31c036412d8cee 0x1adc39786a682db))))))) (q (q (q (q (q (q (w 0x235429988cb0226 0x19dc33a88c50ce6 0x166c3418596875f 0x173428488350292) (w 0x142628d84070912 0x1b0c3f48b111181 0x52445e8599138a 0x1ecc37c845514f6)) (q (w 0x10dc29988cb0c66 0x233c28d8217117e 0x235429488c90082 0xbf433a88c50ce6) (w 0x19dc1d788d70226 0xa440fe86d48b37 0xc1437f866f051e 0x1f5c509874f06d2))) (q (q (w 0x1a241ad831d0fba 0x108c43987ff106e 0x156c2ac88bf01ee 0x1424280859b025a) (w 0x10cc21c851b042e 0x10446782fd086e 0x44c25885291192 0x19d446285331196)) (q (w 0xebc46b85d3119a 0x19dc33988d50c3e 0x23043618802825b 0x232c4648433025a) (w 0x2314299852905fa 0x44c02088cf0cea 0x10633b867311aa 0x10446384f30cd5)))) (q (q (q (w 0x26fc335412d8cee 0x1044638113025a 0x10633b83c30cee 0x2342089c2f71655) (w 0x1c5a020c6770082 0x185c377802f02fe 0xc1418184430232 0xa2c34485f91592)) (q (w 0x1f1c3a88a1d063a 0x1f4437387c5139e 0x4b62f188d0805f 0x85e02081fd91a6) (w 0xe6a148c1750b39 0x1a22136c32f04da 0x123c50b42fd8c3e 0xf0e0a9851a875f))) (q (q (w 0x11b42e4450982b6 0x16760a88aa68b37 0x10ea335c65b0d5d 0x22b2343c46d078a) (w 0x96c10546f58bce 0x4400a848c8417 0x228a246c0510026 0x56c58c46f98bce)) (q (w 0x1cbe23885188e2f 0xaf42e688710b95 0x541dd47b380a2 0x8fc30643bb80a2) (w 0xd5c01747ff80a2 0x8d4154402f94c2 0xd8448c4803846e 0x15e455b4871930e))))) (q (q (q (q (w 0x6da439c0510aee 0x6920dbc051002a 0xfec2e748bd8466 0x804081805e937f) (w 0x27ce028830f0622 0x285e2478ba11769 0x90211fc051047d 0x14402f424180a2)) (q (w 0x27de02889f680bf 0x92a139c05104e5 0x144536424b80a2 0x99e028826694db) (w 0x52531c05114c5 0x144008401580a2 0x4e02880128023 0xd2217cc05105f1))) (q (q (w 0x144005434980a2 0x143e028850e8017 0x2d12028c0510695 0xc34105434b8baa) (w 0x1a6c5158a7c8417 0x29ee1b882b8861b 0x29ba53ec5e3129d 0xcfc02f4aa7819a)) (q (w 0xce402f433f8682 0x196c354433b8676 0x8161028012956f 0x17fa572c5db1295) (w 0x1fa43d3876505fe 0x2d442e642ff8fd6 0x179c4554b0d8b96 0x1f4c2d08a229623)))) (q (q (q (w 0xe6c51a829c9447 0x1d942d589b8946b 0x47c29f4b198e92 0xe744e0821f012e) (w 0x1d743ee87eb17b6 0x10cc02f4097865a 0x47e28d85190206 0x87e1a2834300bd)) (q (w 0x191a1a1c1c30579 0x94c13e43458c92 0x14fe2478a9484fb 0x1a9a323c3870d5d) (w 0x196c5374b318d96 0xe3415c4b378cb2 0x8b413f4b398396 0xc1213fc1e903ce))) (q (q (w 0x112c1e34b419722 0x1efa5a2c42d08f2 0x1efe00a80110026 0x100c2028011007d) (w 0x2d4616c8ada9693 0x2b625aac0d3099d 0x2d5e0e182df0f66 0x20425afc8350b99)) (q (w 0x10145318383070a 0x2da6196839c94c7 0xafa5b5c403007d 0x26fa5b7c38f019a) (w 0x9dc0f049bf8cb2 0x2de62b68b9696e3 0x525bec2e516dd 0x27625bfc38d071e)))))) (q (q (q (q (q (w 0x21d418244e989d2 0x2e06191875510eb 0x1aba398c0550e61 0x106a5c2c38f0ade) (w 0x67c1544b8b86a2 0x2e5605280f4971b 0x3d25d0c64f0d5d 0xe6207ac0430a06)) (q (w 0x11141e34399833a 0x147a222c3d30836 0x25621e7c3cf1566 0x35a5d7c9770a52) (w 0xe525d9c1510142 0x54418b4bb784be 0x178c4c24bbf82ae 0x2f0e53e89509783))) (q (q (w 0x2f1e4c285e31311 0x25aa5e4c6231169 0x25e25e5c9510a92 0x2f3649989870bba) (w 0x25a25e7c5dd12ed 0x2f4e4c3894f0a92 0x26344a9854912d9 0x224e449897697ab)) (q (w 0x2f3e4988bcf1309 0x253a598c37d1661 0x2e25ecc93f091e 0x2e607880f30256) (w 0x25aa524c2851491 0x1394497895109b2 0x1396093810c89b3 0x4a5edc5d31205)))) (q (q (q (w 0x234a5efc38f071a 0x96c3064be38326 0x178c4c34be584c6 0x25fc30a898497cf) (w 0xe2c0094be99082 0x80c0c74beb8712 0x101a12fc25f17db 0x21043474bef8982)) (q (w 0x27e04f84e497e3 0x261a272cbe71315 0x267a5f9c9330bca 0xb1448d4997932e) (w 0x25224cbc99711da 0x4400e44df89be 0x68e0d18238933f 0x24145fac5e31205))) (q (q (w 0xf061e0840697ef 0xa1a1ffc3ff007d 0x2fe62b880150022 0x2fee47882c911ad) (w 0x260c46986150ea9 0x2ff6482897d1312 0xc125ffc0770721 0x2462600c2850636)) (q (w 0x177648589150bba 0x241446982850609 0x22e40c988d49807 0x22da602c907131a) (w 0x2f8e482898b17c6 0x131a603c6631021 0xa145c04c0989ee 0x4423785e09703))))) (q (q (q (q (w 0x1fee3fd89869817 0x2306191831d1181 0x1a9a148c6bb0521 0x76c4624c0d84c6) (w 0x254a607c8f7128a 0x29ba608c943091e 0x10dc3324c1382ae 0x2f94100860d0c1e)) (q (w 0x11e62b08478982b 0x190e4b9864312f5 0x190c31e863712e1 0x305e008810c8c87) (w 0x23ba60cc1ef0a31 0xb0260dc90706ce 0x2e008800b0642 0x2cea60ec155013d))) (q (q (w 0x307428f4b3b9572 0x32401d4c1d8a32 0x307e102860c8193 0x2362610c3230611) (w 0x2aca611c8f306c2 0x1d544654c2588e2 0x7f64cb81fc984f 0x30a648a85d31231)) (q (w 0x131a615c5d311d5 0xb9415c4c2d8abe 0x2e0058c2f837e 0x1b2618c5d512ed) (w 0x1cc3324c33820e 0x3c41788176986b 0x17543c440ed81da 0x2344164829e82ef)))) (q (q (q (w 0x4c5cd4c3791d6 0x183a5cdc0110f12 0x259261cc60b04ba 0x178c4754c3b8a66) (w 0x243261fc8ed187b 0x21ac13d4c4186ae 0xa2c4764c439022 0x310662088de988b)) (q (w 0x311e48c835711d5 0x7e2624c28b1529 0x7e61848305048e 0x312e21b85610a31) (w 0x24622e1c5c30d31 0x9d411c4b839706 0x37621b80dc84eb 0x2512626ca911205))) (q (q (w 0x21443444b9f973e 0x2146484898d123e 0x23ca5e5cbcb1315 0xd6c48a4c4f86c2) (w 0x14cc47b4c5191fe 0x2422629c90711fa 0x28401d4b9d973a 0x240c0ed88d098ab)) (q (w 0x5cc2ce851a98af 0x2134626890082e7 0xae406c82c0909b 0x1c945c1869881b3) (w 0x2b060d78ac09707 0x25da5acc6b716b1 0x14cc4b44c3b9876 0x24ea62cc985189b)))))))) (q (q (q (q (q (q (q (w 0x137c49a4c5b9876 0x233226fcb5d1246 0x22c645889150fa6 0xf3c5598075013d) (w 0x72c15c4b5d983a 0x20e603b8838983b 0x1c43058c390cc9 0x2fb40094c5d8a8e)) (q (w 0x4242b2851c97db 0x4c0e28bec8a3b 0x317e299893c838b 0x2c2a630c209062d) (w 0x316449f4c63865a 0x24541b088e698cb 0x31a643888ea98cf 0x1bc038806d180d))) (q (q (w 0x185c54e8b0a98d7 0x31b62f388a0953b 0x4a0ffc1ff031d 0xc5a637cbed038e) (w 0x190c34c4c718212 0x37461c801498e7 0x293447440dd8dbe 0xb3c4524c75922e)) (q (w 0x25d24cec99d059a 0x2a022ebc92f0bae 0xd8448d4a81891e 0x7ec13a4c7791da) (w 0x31d45488c6884eb 0xce413a4c758d3a 0x23140cc88a884eb 0x31ee2d1897e98f3)))) (q (q (q (w 0x259a63ec5d318d1 0x17944984c5f98be 0x15842b2801498ff 0x320e63f89849903) (w 0xc4a642c5e71171 0x21645ce43138676 0x246c19688d290b3 0x13c627884c6990f)) (q (w 0x322600a81090a41 0x52645c23306a5 0x10d40384c8d886a 0x2c165f28b04991f) (w 0x1c20dbc011036d 0x2bec0ff49bd937a 0x287458541ff8672 0x40c218805e9923))) (q (q (w 0x1992649c51b0a32 0x63c21b860d04c2 0x4a2a3c5470412 0x199618b82650212) (w 0x32561c283830025 0xd4a647cc8f138d 0x31dc4c54c978206 0x1b1636283b498ef)) (q (w 0x319a64cc6430d35 0x1a7434c8c690c7a 0xc8c14283029937 0x1a6c0f681d4993b) (w 0x7563a987eb0606 0x327e46282c911bd 0x328646182c911b9 0x328e29e853b0ddd))))) (q (q (q (q (w 0xfa3f6c7ab0fd9 0x3242652c0d307ea 0x146217fc7e905fe 0x14f40c04c91860e) (w 0x1b9c1988b868303 0xcbc3474b878fa2 0x1dcc23f4ca78c4a 0xeea23fc6fb0b1a)) (q (w 0xe0c0db43bb8022 0xd8c0c0458d870a 0x15d410380108303 0x42c4f48a21062e) (w 0x2886084851a8ee7 0x1ed63de85330f69 0x1f022aec1410ab9 0x5d41da4ca98872))) (q (q (w 0x1c421e4cab85e2 0x1894192868e995b 0x32be19d89f28c4b 0x32c618d82d30735) (w 0x237a3e6c0150f99 0xa143b04cb3891e 0x32de12d8310996b 0x1bc619e83730de1)) (q (w 0x165265cc5d3129d 0x1ec0f04cbb890a 0x2dc60dc8b7083c3 0x2caa65ec7c1023d) (w 0x140c17680b502e2 0xc6c14281d482e3 0xb4c46641d586b6 0x42c03848cd922a)))) (q (q (q (w 0x2d4e59f8b52997f 0x330612c818d03a1 0x246446881d51205 0xb341af89b89987) (w 0x4de09b81669373 0x1482662c0a70055 0xea105c6a30416 0x10e406e40cb8196)) (q (w 0x3ec39b827081bb 0x1a8e460868e84e3 0x1cde1c482f900dd 0xc7a663c5331225) (w 0x314c62f86190d12 0x332e1c686a89993 0x25fa666c28b0609 0xa2c3b14c5f98be))) (q (q (w 0x33461c681b6999f 0x1a2418186130941 0x128618e8a1d0ea2 0x17a65ec4371979) (w 0x334e0808011085e 0x23fc473831d1999 0x49460b4ccd922a 0x27a403641258292)) (q (w 0x335e13c83aa99ab 0x333e5ec8ccf11d5 0x33660a6815701e5 0x1f02598cb310d5d) (w 0x16a44244cdb886e 0x337635d84869093 0x1982534c6bb14d1 0x1a9a66fc07500e6)))))) (q (q (q (q (q (w 0x4d43994ce18d6a 0x1cce1cd839d047a 0x2ffa5d5cbab0115 0xb344744bff80ea) (w 0x178c48c4ce3922e 0x11c44ed86aa99cb 0x276e5cb86b30a32 0x24644758ac11169)) (q (w 0x339e238843c9583 0x2cc45c28cd10d5d 0x1a241ab88749663 0x6da43ac28b063a) (w 0x1d925c2c37f0702 0xc12598cb31188a 0x29c41947538ea6 0x2a46624833817e))) (q (q (w 0x18b4619851a998b 0x334616388d29867 0x882674c4d7127d 0x1e240098011002a) (w 0x131c25c85188443 0x208641088aa99d7 0x33b657185d318b1 0x2602677c013133d)) (q (w 0x30d2678c6430c6a 0x174c5ec4c3580ea 0x33d662b898699e7 0xb1c3fc4cf78ba6) (w 0x246414289d6858f 0x240c5ec88b511a2 0x65439949d78b42 0x1d163a283a099f3)))) (q (q (q (w 0x229267dc5e7115d 0x286c5604cfd8bce 0x240c4b988d11232 0x2cfc3f44a1b916a) (w 0x33fe24787251583 0x2baa2a7c54f012d 0x1082680c0970e92 0x10c681ca45149e)) (q (w 0x316a683c5071a0b 0x43428d4ced99da 0x5428c8ce700b6 0x28a44e14d098022) (w 0x11840cb83049a17 0x228c2f688f4832f 0x3436538894e8bdb 0x19dc17385d313ad))) (q (q (w 0x330c4c349d78d16 0x2fc435186130c3e 0x230414287650fba 0x230667986770082) (w 0x1a2c33b82e71161 0xbbc2e98a1a9163 0x33b4280868b05ee 0x230635b88c09437)) (q (w 0x286e2d08ced1436 0x168450d88c113ad 0x21d2460cced0a02 0x275e30f88e71722) (w 0x25e41428c511681 0x275c45886b70082 0x1f743eb873f0e9e 0x245430f831d0d12))))) (q (q (q (q (w 0x33b428088c112e6 0x275e554868a9183 0x230444088c11535 0x14043ed48c195c2) (w 0x33b446087db8d86 0x1f6c4404a1b9536 0x1f6e50d8ced1182 0x19dc43c8a7319ed)) (q (w 0x3402440c7db19da 0x104460c28b058a 0x224448c88eb188e 0x174c4c3882310c2) (w 0x2ec44086b7174a 0x1f6c67684ef0992 0x239c59d8aea9103 0x13bc45886770082))) (q (q (w 0x28ac2ae48b1922a 0x216c64d8ccd06d2 0x25e46288973111e 0x1d3c45886b7174a) (w 0x1f5c39f87491426 0x245430f86890fba 0x1614285888112e6 0x13bc26480bb0962)) (q (w 0x2b8453287db19da 0x157644d8ced0fde 0x183a3edcbff0d5d 0x1a2a0d6cc39035a) (w 0x141c089488185ee 0x226e24d8a8a8227 0x1cea2aec6730ab9 0x29c2458c29f196a)))) (q (q (q (w 0x17944854a1b891e 0x132465284c694cb 0x11042674a8b89e6 0xb9c45344418992) (w 0x2aa604781f89537 0x218a575c55d1329 0x11cc5f7486385e2 0x265e1498996974b)) (q (w 0x21625cbc563172d 0x72c1a4485985f6 0x2fbe60589e88693 0x33c2605c2851841) (w 0x15bc66e4c218b82 0x1cde32b87369873 0x1fca540c4d51501 0x15cc28c47f3850a))) (q (q (w 0x64e1498192994b 0xb8a287c2090a1d 0x545cd42e38c0e 0x330e20184f09737) (w 0xba10ec07b0439 0x9dc378402f859a 0x1d1616287448de3 0x31d2076c4fd01d9)) (q (w 0xd844604c758d2a 0x2f9422486869183 0x1744408825b0c22 0x15b4354815b1012) (w 0x193c35b86a70ac6 0x2fe62ba8bf88d0f 0x3b210ec21d0349 0x185c17f40ed8086))))))) (q (q (q (q (q (q (w 0xcd6324833485ff 0x3336281816b0b31 0x123c29989e31529 0x1f5c4e149e3850a) (w 0xa14299876112d2 0x337450d8bd899bb 0xc7e5ed8ae3063e 0x24744a98cff1319)) (q (w 0xfa61f4853e9437 0x1e4229fc0130f79 0x1e4600880150026 0x274a3dec4a7053d) (w 0x2b045c1431f863e 0x5640a78a0099bb 0x141c02184690b06 0x4400a853e99e3))) (q (q (w 0x278c1f489308a7f 0xdfc4f043e9850a 0x278e29989d293c3 0x1f5c32b8b0b12cd) (w 0xc8c1bf87610d52 0x278c4b4896d0f9a 0x19cc24782850d72 0x15dc2bc8ae31972)) (q (w 0x137c1f449e397b6 0x1504149800519e2 0x2f6c57189e30ce6 0xc7e575831f1a1a) (w 0xc7c49d86731875 0x19cc2d08c5a863f 0x1d440cb431f863e 0x1c9422187e9143a)))) (q (q (q (w 0x250c18d835b167a 0x2434441880f128a 0x187c4c34197850a 0x1d843eb86a319ba) (w 0x123c14282931436 0x1bcc0be86d487d3 0x129c23083030546 0x28743a884950926)) (q (w 0x1fac3f4873f0eca 0xc6c29d853d0e4a 0x213c487895306b6 0xfa444389551026) (w 0xa142c2850b032e 0xc7c2b185410fde 0xfa65ed867315d6 0x1fa43f787251229))) (q (q (w 0x23fc4bc848f167e 0x15041f4893b1296 0xfa6575831f0ac6 0x327437b8735030d) (w 0x1fa450e875108c2 0x2cf434e853b0a7a 0x24544bb823b18a2 0x2074447878912f2)) (q (w 0x150428581970b42 0x158c2b085650b0a 0x1a2a0cbc6730cde 0x1fbc0cb449385e6) (w 0x65c2d088fe832f 0x65e575831f07d2 0xfa6020831f932a 0x12563f587870dc1))))) (q (q (q (q (w 0x7421f4c3e91329 0x7460f581e704a6 0x168440ec28b1669 0x25bc299898c911f) (w 0x18cc17c49e3928a 0x286e34e869906aa 0x73e15d81cf0581 0x1c5c114812f0145)) (q (w 0x2b8e2bc8a20825f 0x1842575c2831451 0x195c10387370872 0x2cd621c8c888e6f) (w 0x30ee1c4838b0f75 0x1cc2bc8b3519a9 0x52a628c10918c2 0x31420a5c7370216))) (q (q (w 0x19cc67647378716 0x3226141876498b7 0x32e62bc838b0d55 0xe7a66ac103062d) (w 0x83266ec35d04d6 0x82c30842298452 0x29bc55683ee8417 0x27c43184aad8642)) (q (w 0x4c5f58c5093e3 0x31c0514c518296 0x32144c24ced8162 0xaf640482bc99e7) (w 0xd4a67bc23713e1 0x95c0f44353846e 0x340611981a699ff 0x343e1c183851735)))) (q (q (q (w 0x2462542c2c51509 0x179446e4d1194ca 0x227a68ac8eb1a27 0x28da44fc2c50596) (w 0x4c5fc4a378706 0x2a3a5fcc5710aea 0x15c42ba84c30642 0x345e190827e8987)) (q (w 0xd3268cc2e90d15 0x2dec1cd85310a6a 0x25a21a6c31b0eba 0x19cc36449e793ce) (w 0x11f46274b7b94e6 0x112c245447d8562 0x130a245c41f083a 0x28dc5fc82e7146e))) (q (q (w 0x42c1ff44c385ce 0x6ec29083851012 0x2a3c26784410576 0x1d8a1ffc4c305ce) (w 0xb1450c873d0f7a 0x1106141832d06c2 0x1866347861918bd 0x28dc4ec80d514dd)) (q (w 0x13cc17384c307fe 0x130e65b831487ff 0x34417482bd16c5 0x1ef62998c82857b) (w 0x133a547c8bd061d 0x73a5fcc03f0076 0x4240398385019a 0x1cc03a8b34839f)))))) (q (q (q (q (q (w 0x27a4630806c966b 0x239a59acb350212 0x270454c4c2b9856 0x1fa450e85dd179e) (w 0x30a2627c6430d36 0x287454c8cb79382 0x18b45844d1b8fd2 0x319e63e8c669a3b)) (q (w 0x143c58282330a8d 0x312c08f8d1d0026 0x2382119c9e90a32 0x346c639450f9966) (w 0x24544e1897298fb 0x2a6414187650b42 0x1fac3f4848f143a 0x30ac5738c9b1a1a))) (q (q (w 0x7ec649806e9533 0x6920fdc9e90406 0x294c34741a5846a 0x1f743474a538d3a) (w 0x32ce66a8c8a9937 0x1bc5f68cd58342 0x2fb64f480770c5a 0x11e268dc5651669)) (q (w 0xfce24183f3191a 0x2d2a68ec2831665 0x28743478c29065a 0x190c449869b0fd2) (w 0x47a5a5c7fb17d2 0x2f9460a83950aca 0xe542b28a2097cb 0x178406e8c5c9a3f)))) (q (q (q (w 0x6ac2ec839481bb 0x2e6a2ecc4330a3a 0x7fc13a8b0907e6 0x325a0ffc07b00be) (w 0x19941878317045e 0x316c0e78232845f 0x8ce68d823284eb 0x1f0c12f8627044d)) (q (w 0x81c3188235046e 0x176468f8be507c2 0x18b420542278466 0x316c3398275044e) (w 0x2d141f083c6844f 0x2c38a8b09086a 0x1354494423385ce 0x2ec0d484bb0b8a))) (q (q (w 0x8cc15d82b907c6 0x1e1c3d18a6b05ce 0x27a461587dd0212 0xd541b089c10a36) (w 0x190c627848f0bba 0x2f3455a8be91a1a 0x19dc02082270cba 0x89e3398ae7179e)) (q (w 0xe0c519883513dd 0x8cc5f48c7c8467 0x15945e68b9b1532 0x2f3c11385410ac2) (w 0x89e339867718b6 0x2fb212fcc4b0015 0x81c519830f106a 0x19dc12f8c4b1736))))) (q (q (q (q (w 0x97e62d8673039e 0x316c12f8c4b1a1d 0x10c17b80b884bf 0xf8602e811e84eb) (w 0xd4c64585471611 0x27a408189f30c5a 0x130a205c3e10a36 0x8dc3f382e385c6)) (q (w 0x2f9413184358c62 0x97c1f0840b1a3e 0x97e33b867318b6 0x30bc38a83f31611) (w 0x105a005c2e70016 0x120c280847906a2 0x27a400581d287e7 0x73c12f865d044e))) (q (q (w 0x11b428c400b98b6 0x316c68783f3039f 0x97c32e82270016 0x319c3f58c988017) (w 0x2ad4686848f0eca 0x247c685898c83a7 0xa0c0e98b9f130e 0x97c55a800b1856)) (q (w 0x2e3398ae70082 0x40c28b835301b9 0x10d206ec30f062e 0x3742ec8be50356) (w 0x2e6c33b8233040e 0x3762b286730ac2 0x32da113c2e7146d 0x8463987e9143a)))) (q (q (q (w 0x1fea119cbe91126 0x89c615828303a6 0x15945cd80dd0466 0x2b9c00585410ac2) (w 0x1fbc020867318b6 0xf84657400b98b6 0x197431581fe81bb 0x37418781090206)) (q (w 0x37619d851b13d2 0x316c2af84ef19d5 0x335418741d38016 0x35464a81c50342) (w 0x19dc3398a8b07fe 0x22342208c2881ab 0x80c11781b91126 0x102c5fc865d156a))) (q (q (w 0x13245108a6f13d2 0xb8a0d0cc2b0abe 0x30543f3805906a6 0x2c7a0dcc3e1023e) (w 0x9540dc8b4b05ee 0x6841aa8bb70356 0x19dc020867315ce 0x29bc06a814707ea)) (q (w 0x74c4ec84c91442 0x2c62d84ef0abe 0x51e2af8cea81ab 0x32ec537837301b9) (w 0x354361814713b2 0x157c27784c91442 0x19dc3398c5b0016 0x65c2af855c8017))))))))) (q (q (q (q (q (q (q (q (w 0x2e62d80410016 0xcb413781af0e89 0x1e243db83bb003a 0x30ec55680150022) (w 0xe241aa845517d6 0xe2411040d58716 0x15745ac872f0716 0x316c2b186b70d4e)) (q (w 0x9d406a40dd8016 0xe2c1c48a6f0022 0x51e241859481ab 0x282c06e850101aa) (w 0x158c2ae8b590d6e 0x2c33b867318b6 0x101c01e85cc8017 0x172c23a85cc81ab))) (q (q (w 0x65e238859a81bb 0x35620389ab01a9 0x6862e688350b91 0x20420d7c5e51255) (w 0x172c0e3818d18e2 0x716416896e8373 0x310a0e9c6371279 0x194c00941ff96be)) (q (w 0x7fc01f822185f2 0x27a40058b350c5a 0x17241308662844f 0xfc0ff422f8b9a) (w 0x2cd409c80150026 0xf14117423393d2 0xc3c6458c6f18d6 0x89c28c8c0703f6)))) (q (q (q (w 0x146c08189e90016 0x89e33986771442 0x97e12c825d0b95 0x2c13ac1970a31) (w 0x2dac1174227844e 0xd4e2028c0885c7 0xeee00a801317f1 0xfce4f48b350272)) (q (w 0xf601e803f0b99 0x18b408f833915da 0xffe11389e90016 0x7ec6498339061d) (w 0x69c68380d483f7 0x10f433b8c6f00ba 0xffc60381fb18d6 0x2c28c851b0212))) (q (q (w 0x2c13a822713d2 0xffe20089ba83f7 0x102e0058c6b148a 0x10d645383fb0c05) (w 0x18b430282f917f1 0x27a400583f30a32 0x7ec4f482e307e7 0x6bc4bd42e38016)) (q (w 0x11d62118518835f 0x1f7c3d58c91035d 0x281c3198c830c32 0xc3c18c8339043a) (w 0x301c6378203038e 0xfcc171851b0212 0x89c33981fb0cee 0x2c0fd83530016))))) (q (q (q (q (w 0x6841e2803e835f 0x7ee28c851b0212 0x247447780790969 0x1e65ea896d12a6) (w 0x168c2fe87ed0d35 0x198a113c6370c2a 0x27dc2e542e384c6 0x288419cc1a11012)) (q (w 0x6be0d7800b07e7 0xf1a23cc4370a31 0x42c20544bb8802 0x65c0d784790a42) (w 0x1d7a205c1af0016 0x27fa2a3c47108da 0x6f421a455d8ca2 0x2914527800b01ba))) (q (q (w 0x15720d7c40b035e 0x134c4a9440b886e 0x16c4fc443592da 0x10d621a89428abb) (w 0x166e0d785091a35 0x10e400a86530fcd 0xf842cd89e9007a 0x31ba1f0c6730016)) (q (w 0xfcc59a8233046a 0x8ce1f0800b023e 0x78a1f0c1c1114d 0x7ea1f9c25705ee) (w 0x14622cdc00b13d2 0x1fbc00d855d087a 0x19dc3398339061e 0x146c08480130406)))) (q (q (q (w 0x166c0d782330016 0x172c171830e835f 0x6ba0c4c1890316 0x24fa0c5c00b04ea) (w 0x11dc2e441af83a6 0x62c00581d388e6 0x97454783f28467 0xce433b81c10b96)) (q (w 0x2c2b28233180e 0x31d45f942e38316 0x172a1f9c7d71426 0xc3a129c25704a6) (w 0xfcc6798bf10632 0x30721f9c18b0a82 0xfdc17183f305d2 0x301c12f8a47007e))) (q (q (w 0x62c2b283390342 0xf2171c00b0466 0xfce2b28c810022 0x18445238439007d) (w 0xb8c2aec653040e 0x15940d0833907e6 0xb8e00582330316 0x56c114c229062d)) (q (w 0x8cc0c58c070212 0x291c5b5459b8016 0x1cc41c825f0672 0x62c005822f0b36) (w 0x4ba117c2e30466 0x1b7a097c15902b6 0x424097803d0872 0x8bc00586770316)))))) (q (q (q (q (q (w 0xce43b98b6a825f 0x8bc09785830342 0xb8c119818b0016 0x160c5b581a0825f) (w 0x145c67b84c2845f 0x4e432982070c22 0xb8c659818885c7 0xce40098c6f0406)) (q (w 0x166e33181b88313 0x1cc084815b18c2 0x2c33b812f0312 0x12d2097c2330316) (w 0x4ba0c4c94f17b2 0x143c25a412f8ce6 0x10d403c423391c2 0x8bc3f7812e80f3))) (q (q (w 0xce4603825f148e 0x8be005818b03a6 0xf742af808908a1 0xbcc0f4841301aa) (w 0x145c19d862b1a02 0x31bc0e38317061e 0x4bc33b822f0036 0x97c52382530342)) (q (w 0x62c0e98339180e 0x10c418940898016 0x19cc04440d58a2e 0x15842ae83f28113) (w 0x158419c81a10442 0xb8c00942218016 0x100c2608773050e 0x74c19c81a10b06)))) (q (q (q (w 0x62c04486730442 0x1d42cd40898016 0x1cc005822900e6 0x62c044815b0212) (w 0x32bc21986de8443 0x224097815b0442 0x96452340898316 0x62e3a48a84825f)) (q (w 0x88632c84010b91 0x88419c866b0029 0x8be044800b007a 0x3740de881b114d) (w 0x4c00580890cb2 0xe24335422f845e 0x94c4f4822e84a7 0xf2117c0890016))) (q (q (w 0xfdc2e4403d802a 0xf4143c65b00de 0x22411785770016 0xb8e5288790807b) (w 0xf842e54313802a 0xc4c1f0c65b07bb 0x8bc01e85770016 0x196c0dc403d8112)) (q (w 0x291a0dcc01317d6 0x441c4831384be 0x15dc00581b9007a 0x2245718089045e) (w 0x240c56488ea807b 0xfce3298610845f 0x10060cb83c50341 0xb9c209c7b315b5))))) (q (q (q (q (w 0x101c0d042e78386 0x143e32984fe8983 0x15760e981970a41 0x121e35c8579090d) (w 0x33fa2cdc5771475 0x722e2cd17106a 0xe200ec011002a 0x522ecc011002a)) (q (w 0x1aba2eec5770af2 0x151c6564605871a 0x68a30cc519191a 0xe3455b41a38422) (w 0x190e32c87da8c4f 0x1aba32ec3c50b91 0x2af440846638786 0x58e0b1839c8ccb))) (q (q (w 0x13062bb85790981 0x10f428d805b0b39 0xcb450f47158a32 0x1eec00887b708aa) (w 0x1b2c332865b0bba 0x15dc2bc81b90ac6 0x19d42b184d90cfa 0xcec18746658cf2)) (q (w 0x1774200825f08a2 0x217c2bc862b0982 0x100633c83770ac6 0xaac556865b0ccd) (w 0x15e42bb84010cca 0x24bc2f289828557 0x1e442f481b68803 0x146c28c8109032e)))) (q (q (q (w 0xaae15582530cea 0x15dc2bc83c10341 0xaae1558c190556 0x20421e0c3ff0029) (w 0x20421ffc5770af2 0xffc65e8ba10716 0xaae155864f0296 0x19964838c011239)) (q (w 0x19944e08b8111e5 0x23f23afca1d0ea2 0x9cc1ee4773984e 0x15dc26081a10bba) (w 0xb1c46944c18af2 0x262445b890511da 0x1e8e32d84fe858f 0x1ece0e18bbd1021))) (q (q (w 0x146435781530722 0xee44bf47c38a36 0x27ec56147db930a 0x28743d387db17e2) (w 0x1a9c1bf86ca8fb7 0x20423f6c65b0cd6 0x1abc3e18381032e 0x54c19c47c38a32)) (q (w 0x77c11c47fb8a36 0x32820efc2790756 0x77c02f42398bd2 0xf1421882110b9a) (w 0x1ebc03641df8036 0x2f0411c89f48423 0x8440ef83190802 0x342407f810715b2))))))) (q (q (q (q (q (q (w 0x4943fd86ab0d96 0x2fa428d87c30cb2 0x19f433c87ed0c56 0x130433a84d90a32) (w 0x65c3fd41df8556 0x77c45342398a32 0x10063d1839083bf 0x1abc200838d0f65)) (q (w 0x1abc32183388803 0x122427d859689b3 0x41c45382110862 0x1abc32c8d09024a) (w 0x146c28c82390cd6 0x77e26082ab03be 0x2e82108c3811021 0x77c26082398472))) (q (q (w 0x27ac13a881083bf 0x6e2155c57304a6 0x7ee28d81fb0212 0x19641e0827303fd) (w 0x19644f481fa83ff 0x7ee0ef85730556 0x15cc331833915d1 0xaac20285c88557)) (q (w 0x13ac26442ab83be 0x15cc28d8d0902a2 0x196c32c81fb03be 0x41c28d41fb8556) (w 0x190c5aa86188557 0x12262b98077080a 0x7ec0ef85730471 0x7ee33a899483bf)))) (q (q (q (w 0x4c1018beb061d 0x17542f489288407 0x77c33a85d703be 0x13065f489f483bf) (w 0xaea275c4fb10cd 0x15413642db85b6 0x21d447340558bf2 0x9b648a897711fe)) (q (w 0x1b2a2ebc89b0ec5 0x6da30cc6a70702 0x195c35647af8e6e 0x80c03746ad86fe) (w 0x96406a42038bc2 0xf541fb85d1078e 0x31bc189806e81ab 0x876365805d043a))) (q (q (w 0x87421e833b0405 0x19d435486cb01aa 0xe242bc857703be 0x13f425740d58cf2) (w 0x265210ec0b30407 0x35633e867501aa 0x17740088013174d 0x15e42bb80d50627)) (q (w 0x1bc53b899481ab 0x211428f84310bc3 0xfdc1e347b380b6 0x1f0e53b806e878f) (w 0x197421e47fb878e 0x26542bb81df0ff6 0x197633a80d50f66 0x19d432e83d50bc1))))) (q (q (q (q (w 0x8740ef45e183be 0x178c5e4465d8bc2 0x40405080ed0f67 0x178432e8b5d079e) (w 0x3542bc81df0cea 0x272c2bc85770626 0x15e42bb83130cea 0x19d427f887281ab)) (q (w 0x179c45b89950cb6 0x19d406a898310e6 0x4c2ec841881ab 0x2fc2076c25304e6) (w 0x7fa189c5fd0f4a 0x2ac4612899504a6 0x146c4f481090cf2 0x7fe06a86750a32))) (q (q (w 0x4321e7c5e312f5 0x10c602d843100da 0x17c65680ff0029 0x27922ecc9bd0862) (w 0x171c20b45e185e2 0x12b42f081a7031e 0x1aac35786cb0406 0x4342ce812502a6)) (q (w 0x83c232805b085e 0x19d433c87ed0bb2 0x7fc06a85190a36 0x65c21e405b83be) (w 0x7fc2ec801b00b6 0x146c33c87ed0a32 0x16e0ef80d50cea 0x146402d810719a5)))) (q (q (q (w 0x35428d86790fda 0x12b420b405b8cea 0xfdc28c84650406 0x77c28c8075087a) (w 0x43606a805b00ba 0x1640868197182d 0x7fc33a87ed00b6 0x35428d86790a32)) (q (w 0x337c0a986ae80b7 0x19d402d8994821b 0x49613c886280b7 0x2acc2368c250b91) (w 0x265406a851900b6 0x204202dc67d0cea 0x94c217848501da 0x38c20c40d58ac6))) (q (q (w 0x10f424183fb0b2e 0x146412983c101aa 0x4240ef84f9095e 0x19d44ca85630a36) (w 0x10c0e640d580b6 0x1072071c5cd083a 0xfdc07182bb01ca 0x1abc2428ce70036)) (q (w 0x5ac08681530b2e 0x35404f859d00e6 0x146c27c84af024e 0x16c2b1851903be) (w 0x2acc0cb89948037 0x16c2b185190036 0x176c3c4401b8cea 0x307c11a8b4280b7)))))) (q (q (q (q (q (w 0x10cc13d805f040a 0x12bc3fd80b70872 0x15e42bb84fd043a 0x77c00d864f07fe) (w 0x8e44ca409f83f6 0x27c33a80d58036 0x38e1638982813f 0x3960098015174d)) (q (w 0x1f0c1ff40ed836e 0x27c1ea89950c9e 0x35433a81df0036 0x97c30641278cea) (w 0x69e2f588b4831f 0x7040e58b0101c5 0x18c4118822b04ca 0x19e44ca8339031e))) (q (q (w 0x15e4008814b0cae 0xf6400d86750aee 0x35409381df013e 0x99200dc67d0cea) (w 0x1a0204fc1e300f6 0xe2c35740d595ee 0x49e0e189be81c7 0x2e820c7c5d51199)) (q (w 0x72e03980770672 0x24b20e6c3e11329 0x2a4c1e841df8bd2 0x25a44a789190312) (w 0x9642e783e30bc6 0x4b40dc8287148e 0x263c2bc85770a82 0x196c0e6801b0ae6)))) (q (q (q (w 0x13fc45b41cd8712 0x7344c185e70cb6 0x78e2d18cb4839b 0xf442d18cb50f89) (w 0x253c4bd89191206 0x4b42f1896917b2 0x7ee0e6801b0ae6 0x2a5445b83e30e25)) (q (w 0x123c32d85a30bce 0x24144a0828512a2 0x7ec4be898311a6 0x15cc4c78541039a) (w 0x1b2a0e6c9950036 0x196c1c486a90cf6 0x7fe00d8b2283f7 0x333c101c38d16a1))) (q (q (w 0x1c4c1f187390f0a 0x196c2d185eb116a 0x6c2f1897b1206 0x8160ff85730a82) (w 0x6c2b9898f14fa 0x23b2107c1cd03f6 0xf8c10189511892 0x168c2f388b70e26)) (q (w 0x260c4a88941091e 0x7ec107890512fa 0x15cc4c785410cb6 0x7364ca81cd0036) (w 0x196c2f384ff1151 0x80e16e8b3883f7 0xf8c3a68a5b0b9d 0xd5c44f8a950ce2))))) (q (q (q (q (w 0x2c4424785a3041f 0x87659d8cfd18da 0x8ae47e84d311f1 0x8c658884d319f5) (w 0x25fc1aa86b1156d 0x66416887f9146a 0x8d613782850636 0x233c11a84ff1165)) (q (w 0x8d648089170cb6 0x150438983e31529 0x1be211cc94f0cb6 0x199c10e42658f46) (w 0x15043d182310cb6 0x19dc11a81fb04ca 0x73400d800b007a 0x33244c241fb8ae6))) (q (q (w 0x1cfc31387dd0d62 0x22d410787d311d6 0x150446882850472 0x134c48c8bd90cb6) (w 0x24fc4818969129e 0x7ec33b897b0b46 0x6c0e6800b007a 0x168c50b41cd8ae6)) (q (w 0x24f45d8894283f7 0x17c4454420f9282 0x7344a0893f0dfa 0x1ef44f3421d8036) (w 0xa1c09785ce8463 0x1ce41f1886b0462 0xdfc2a087c50f06 0x117c32d8573131e)))) (q (q (q (w 0x4be10e801b039a 0x2ce419b809f15e1 0x291c085825904a2 0xb0c0dc83e1050e) (w 0x15e42bb812f176a 0x8740e6837f0cb6 0x6e62998988825f 0x874097823192d6)) (q (w 0x2c92097c1cd08be 0xf8c0d0421d8036 0x15043e287830e72 0x27a11ac5790aee) (w 0x8143d982770382 0xdfc11a8bb50586 0x73432d8573131e 0x8c410e812f0036))) (q (q (w 0x2f0c0e6845f043a 0x25c204fc9950ae6 0x1ae422d412f8bb6 0x6c0e6809f0016) (w 0x17c428788a8813f 0xf8c25a88aa839b 0x17c40d0850f1042 0x263c2bc85770a82)) (q (w 0x1e0c04f801b0ae6 0xb3411742058f8a 0x16ec0d48c4711d6 0x240c0c483e31062) (w 0x273c3c182051232 0x195c0a585410f8a 0x27c00d8573131e 0x143c33d80d48313)))))))) (q (q (q (q (q (q (q (w 0x6c2b9898f0312 0x143c38440d5813e 0x35604f80d51306 0x354365833901d1) (w 0x265404f85790aee 0x62635a89e081ab 0x27c00d81cd127d 0x15cc4c78234839b)) (q (w 0x27c20e6c1cd0036 0x145c01f80b11006 0x183430881c70872 0x143c12f85cb15e2) (w 0x73434082c30342 0x263c32b85790aee 0x35400d81890ae6 0x27c32b8667013e))) (q (q (w 0x25020e3c57314fa 0x71c0e6c96b0372 0x6c04f80d50312 0x3542b983e881ab) (w 0x35600d809f0296 0x23fa0c4c5db12ed 0x15dc19c41c78bb6 0x81600d800b0af2)) (q (w 0x1f2c10ec4a10eb5 0x195c46f8c410516 0x23dc3588943063a 0x24fc28788a90296) (w 0x81407486b9121a 0x6c06a800b013e 0x80c41488c4845f 0x24344a188a9045e)))) (q (q (q (w 0x1ae40a588f7127e 0x143c10280e90d62 0x27c06a801b0016 0x15e42bb81a08407) (w 0xaba117c01b0016 0x1ce43c5874d14aa 0xd5c165822f07c6 0x241c47788b90516)) (q (w 0x15cc2a08953123a 0x1ac435c86570296 0x2c287820501d2 0x80c04f80d50036) (w 0xd5c10e87b8845f 0x87647288af0516 0x2c28786570a66 0x314c6638c590036))) (q (q (w 0x3a435c86b10406 0x52c06a800b040a 0x8be117801b013e 0x6c00586570ccd) (w 0x244c10e89688463 0x253c3dc88aa843b 0x874269890f11c2 0x184c35187e30dce)) (q (w 0x10d412f860d0cee 0x80c118822f0456 0x3a435c86b10a1e 0x195c06a800b040a) (w 0x15cc00d809f0296 0x4c5d38872813f 0x15e42bb85dd0022 0x80e16681fa81ab))))) (q (q (q (q (w 0x11542d182c9142d 0x81600d853f0cf6 0x3520fdc28503f5 0x1eda06ac673013e) (w 0x4400980d50f6a 0x15dc2bc809f0bba 0x1dc19c409f8036 0x35604f866b00e6)) (q (w 0x2e2a10ec5a31529 0x3544ca422b88ca 0x83c25087c681ab 0xc741668a610516) (w 0x250c47b890d11be 0x8be166899a841f 0x8c61bf838d09b1 0x2e3a11ac54b1759))) (q (q (w 0x94c4ca423987ea 0x9662f181de84a3 0x18741828bab0561 0x27d43a889cf0c36) (w 0xb343e387c5170e 0x237c18e8a610516 0x250c47b893d121a 0x2d02132c80f1106)) (q (w 0xa1e3a8826f863a 0x24ba137c28b04dd 0x19ac4ca42b18bca 0x196c118866a858f) (w 0x21d4475423180e6 0xf411842dd930a 0x6c06a800b013e 0x5400982e281ab)))) (q (q (q (w 0xb8e2f182b08463 0xb8c19bc1df1305 0x3b632c80ec87a3 0x1abc4f480d51442) (w 0x178c45b43e1813e 0x6f406e43f58bce 0xf4406a881a87ff 0x7220bc3e10716)) (q (w 0x3b200ec38b17d6 0x35420b86590022 0x1b7a076c3e10716 0x198c31985fd0846) (w 0x168c30a87650f52 0x23b4482848f0516 0x6dc4a0895112fa 0x27c32180d50bc6))) (q (q (w 0x80a1f0c01b01da 0x24644bd88eb0516 0x24fc4a789831206 0x80e076801b07c2) (w 0x1bec36680bf0051 0xcc070884e8053 0x33416d40e1806e 0x49e09382b085b7)) (q (w 0x70c0938b7d036d 0x178c06a85e7116e 0xb4c0fd42038406 0x267a0fdc91911a2) (w 0xf861c78bdf16fe 0x240c4bd867b03f5 0x80c49f894f1306 0x1e6a076c01b01da)))))) (q (q (q (q (q (w 0x4400a828b040a 0x2e141f7848d0026 0x28ec1bb83810f7e 0x3b435a8a9f0d56) (w 0x285a076c0d5013e 0x3b44ca41fb8506 0x80e2ea897281db 0x81633080e3036d)) (q (w 0x323a1f7c38f0a7d 0x3b4632441787fe 0xc4220cc5e30036 0x99222ac1090716) (w 0x1aaa132c8f71882 0x271a1f7ca3b07de 0x1006357838f0802 0x732236c5e307c1))) (q (q (w 0x3b600d80ed0832 0x1b5401480bf0565 0x7ea0e6c6f30dde 0xb2446841fb8592) (w 0x336c10542b391d6 0x1a9c40884370816 0x82e5d0864f0716 0x27c07680d5132a)) (q (w 0xe2c5d180e28817 0x1e22071c9c9036e 0x2e844c84419978a 0x2972246c0ed013e) (w 0xb3434087c5139e 0x237c47b828b121a 0x6c4c789990036 0x12b604f8ce10816)))) (q (q (q (w 0xe84564867b117d 0x1f144e785cb0352 0x338467282cd176a 0x102c1aa8c3d013e) (w 0x12364ca84ad091a 0x3b4246864f1329 0x193c1c78810891b 0x3544ca84ad9742)) (q (w 0x29f4076848d013e 0x18442fa85ca891b 0x1954205843719b6 0x12364ca80ed091a) (w 0x2e8432786191021 0x123407680d5013e 0x193c108448d932a 0x17e465142119742))) (q (q (w 0x3ec0be830889b3 0x3b423c848c8613 0x1d1c52e448d813e 0x297c38045178516) (w 0x30cc3668b2d037a 0x66c0ca8cc50dde 0x209c29887d3116e 0xa7414f889510ca)) (q (w 0x145c419831b0e7a 0x123c4cb831b0a6a 0x23b4145891b12a2 0x1484211867b11a6) (w 0x193c482801b1282 0x2e840db815306aa 0x3540dc8211095a 0x12341f4894112d6))))) (q (q (q (q (w 0x3b4205809f0036 0x17441fd82b08423 0x336c30889830bea 0xfa43278211086e) (w 0x6c076840b091a 0x84606787e481db 0x77a158c0110775 0xff410842e385c6)) (q (w 0x3b406a82b105c6 0x33c5bb4211813e 0x846108899485c7 0x84420286590b91) (w 0x2ba2108c99501da 0x32921ddc72f17fe 0xfa603a8489085e 0x6da205c0d11421))) (q (q (w 0x24ba244c4051442 0x122410285e507f2 0x24ba071c98301c6 0x38c26385e509ea) (w 0x3b406a809f1306 0xb8c49740e38422 0x3540db89830bca 0x816108809f01da)) (q (w 0x1ad41dd81cf0815 0x27c102872f0d4e 0x25040dc80e301da 0x38e108896b0036) (w 0xc842e640ed8ce6 0x1abc0dcc65904e6 0x6c00580d5013e 0x10c421e420581c6)))) (q (q (q (w 0xa040d142118022 0xf4200800a8347 0xd3c0d142738036 0x40402f82730cee) (w 0x14641088071085e 0x18ac00d803d0a36 0x146c10885188203 0x4042a38bde8347)) (q (w 0x27c52283c10a32 0xe4435080ed0016 0xf406a82050d72 0x68a080c01b01c6) (w 0x28ec0d1c0150026 0xf400580d5013e 0x40608080e30036 0x816080809f0cc5))) (q (q (w 0x2fa4689887518fd 0x3dc6888be905ba 0xf404f8c530a36 0x38c08084870036) (w 0x2a6c15f40ed81da 0x27c2e3851b02a2 0x38c080801b0016 0x17340e188a68423)) (q (w 0x6c071800b0422 0x3b610286a101da 0x3ba102c3f70c05 0x1a14341821195e6) (w 0x1c5428d81490cee 0x1d401e800b040a 0x293c52280ed0202 0x3b6071809f0036))))))) (q (q (q (q (q (w 0x3b4102c3c30d55 0x12b2076c101013e 0x277c28d410188f2 0x1a9c35c810104e7) (w 0x2c0768ba10c9e 0x38c01e80d5013e 0x15e455d409f8036 0x2fd418e8ce481ab)) (q (w 0x1f743cb8ce281c7 0x3b60718bf113ea 0x2f04076828b17e9 0xa062478c3d17d2) (w 0x243c4a9802f11c1 0x204c44388f9129e 0x29f2017c20f0502 0xbc107cb2309ae))) (q (q (w 0x1a242d18a28805f 0x262448d848f0516 0x25f44a888ed120a 0xd545f4802f1282) (w 0x94c32d866b0c0a 0x27c35986bb0ac6 0x1a44dc402f8036 0x285c2d585ad039a)) (q (w 0x2652034c48f09ae 0x158c278402f805e 0x158c1284253813e 0x17bc4984251813e) (w 0x62404f85630bf6 0x9bc47542bf930a 0x27c2b189031232 0x330c38a806a84df)))) (q (q (q (w 0xb7603b809f0ac6 0x27c2b18b9104d9 0x9ba136c6170bb6 0x9be4818c470ea2) (w 0x298405d84d1145d 0x9bc3a387c71512 0x2464475828b059a 0x4ba137c09f1206)) (q (w 0xafc16e826f04da 0x27c35986bb04a2 0xe34163402f805e 0xbe04f802f0ac6) (w 0x4be04f85630a35 0x19ac4ba84751091 0x1f7c47687ab071a 0x944482868910ea))) (q (q (w 0x246c30b812f01ee 0xbc4be89891306 0x27c2b186bb0d66 0x158c1c486aa805f) (w 0x276a128c02f013e 0x27c2b18b970cb6 0xafe32d86a684db 0xafc1368c311311)) (q (w 0x9b604f8563005e 0x158c01782bf1321 0x303458b42c7813e 0xc861c686aa85bb) (w 0x9dc175837f0759 0x1a2445b83191236 0x260c30b85df1616 0x234c14587610fae))))) (q (q (q (w 0x23b4482848f0b52 0x25f44a88975063e 0x9b412882c71282 0xc8415f82dd0036) (w 0xbe04f8563005e 0x158c5cb82630d55 0x1acc5e04251813e 0x178c00e426d813e)) (q (w 0x158c2cd86ab005e 0x158c102401d813e 0x746844205813e 0x2e5c01785630b36) (w 0x2e5a00ec205013e 0x5dc04f85630e5e 0x2f0400e8205005e 0x44072401d84da))) (w 0x2c2c18c845481cb 0x27c183851c82ef 0x9b653087c70f4e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1144037462735388731),(4,30830375736082308503060484),(5,136904634491092),(6,7121298996997744017558),(7,1387139475112747028),(8,113261375897747),(9,113261375938718),(10,113262785314974),(13,17114554581),(14,9408956498957017514105),(15,1040437629345521833),(16,17047027838),(19,11953868503918762827842),(20,35536572104830376109329802411514862757740141395972),(21,210470662604424519479910858758),(22,986407080079646870),(23,1148554260126589103),(24,13423149193),(28,106663500726409),(29,106663500767378),(30,136903896236219),(31,109414427410578),(32,2039860),(34,12886352043),(38,37782916629923850497703956),(39,15089778950057228369924),(40,1139541013624791229),(41,11363464596172608692259),(42,37783101119885884667658285),(43,792374714829109685930913316909),(45,8486430111097747873905),(47,13691617436),(52,17176050733040991094951624258120141656621926683555733411250180),(53,123709756727446),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,345768760017330357363726197819526666141766),(61,12080996517),(63,237711691473129644083082559492),(64,12027736557651680100423),(65,970583377699784130053646974982),(66,945889557857503962288917987359),(67,123709756727479),(68,1144051209248342203),(69,1270064574820999191),(70,105565935509676),(75,69787045954232404243156014271750520836),(77,126033542186047456325828627),(78,837759151493054619),(79,17114595547),(85,1243022086335799314),(86,1243039678521843730),(92,65289816507438525834215560),(97,123159933780093),(98,1148547112294277310),(100,106664910143639),(101,118210520432791),(106,1153061707037728927),(107,963870386419851410),(108,104465886920853),(110,15503843494),(112,1540348726211158023),(113,864793391426117693),(114,113261375897721),(116,1153061708111863998),(118,38883813559921395754342695637204222002),(122,8301940157860812161172),(128,77077692010600827788386478),(134,9408893446363412684955),(137,1121506819476553876),(142,11806208975238511067165),(143,1058467972921122988),(146,905329639584768164),(147,631424381959688155000719999089),(150,12080586804),(151,17114554522),(155,1297089471455658007),(156,1062978720179380399),(157,12618009845614873600022),(161,11363464596172743024660),(163,9445746397715736682697),(165,1148547112294113455),(176,1720444882751512638),(177,96717644530288698296041501),(178,1297071879269629980),(179,1297089471455674396),(182,106663500832919),(184,1013420429225042077),(185,68010268694086051867926679),(187,940911506958405606367887761515),(192,172884213307468836678417861077559169564676),(195,1342132618984276011),(196,1135033558257049713),(197,15532451278127773425686),(199,1035933479492067385),(201,69822948220969),(203,15503843531),(208,127007419056286),(209,70730351788226114336702622),(210,130304208838818),(211,11275280496),(213,9372022455321329320094),(214,1062978718233215141),(215,1053958869560975444),(218,10847144907794660253730),(219,1117005968963780728),(220,1148549312122568862),(226,1144042963245850720),(227,1035930176997695546),(229,1148547113099706543),(230,140706207402770414577313733230421839910680591713272024777334243332),(231,122060489220295),(232,69520023849408354581758088),(233,15503974607),(234,126945918981154590035501109),(235,1896081969482571831),(237,92367500042293),(239,13422764144),(240,55617229322867031479206024),(241,1860045475479511093),(242,1720444884026613847),(247,13624737989),(252,6369414459848786694579663816376346),(253,4464553466435654311989),(254,1116998272919437369),(255,140202430373972),(257,15436030064),(258,140754602909855),(261,77077692010600827788419246),(263,117661972242521),(264,65289816507438526505377942),(266,1342130966160039973),(267,1474612),(268,869295345141883030),(269,130305551278274),(270,32342234058941789287006258),(271,112163139592373),(272,140203236384963),(275,572019282264277054),(276,8633932013241286017178),(277,8265096219756802392200),(279,819747499278868537),(280,927851486079336594),(281,846815672224788684759831724086),(282,103366736641765695558180895),(284,122060220735683),(287,139104127639708),(288,1071985916615409820),(293,139101912703165),(294,98967321714740),(296,1153061709319725231),(297,140202431144134),(300,1638521),(303,15503581355),(306,41875428476016716446700381891874979924),(307,1071985916682657962),(308,14647174186978827886626),(310,347124405668946143403414431982020872118327),(311,5172556731655230146447172141260912),(312,18611017479185178991377928238252908562),(313,67103463527312348279128238),(314,127008492970191),(317,1071983717927633042),(318,97318323159207),(319,7084378482304758366344),(320,5111746634093908854822638994514005),(323,1032509096227232651161559851058),(328,9408852909568317587649),(341,122060488827027),(344,999917328602087582),(345,819754096349020217),(350,1121514518541164702),(351,1153061707843354799),(365,104465887043743),(366,9445881507354227957935),(369,122060220735647),(371,136904701305001),(380,1071985916682657955),(382,1711436585461358651),(383,948299853193923863182257569851),(388,427441509965115563361383630296997228150802),(390,63473212942080005790860637184259653638),(393,579393721376191069620806434876),(409,208915598319661),(410,517250301749835605491336490396707723460612),(411,16644636784),(412,127007418998942),(413,112163139592379),(415,139101912670395),(417,1040432681274646678),(418,117572721930475793989894150),(420,8523364145387386757278),(421,15436415097),(422,38365678104083601578022462212288349093724548022276),(424,14228742341),(425,1121523315708190927),(436,1720444884227678255),(460,8523224523902394065032),(464,11437274093764252966950),(471,314466089897996495040929120318),(472,4686036005156035239995),(476,1630365194897940554),(477,631416523499174844134757712054),(478,138553901154417),(479,128451984265228652957433923),(481,122060489089183),(483,1040442578087477443),(487,15704465514),(488,2031816),(493,11363685296194319745077),(494,130857387491503),(495,7969948313477736579208),(496,9408767324130752446576),(498,36573585139570535077216312),(499,103367843446410118131474505),(500,631420150719373564588873744570),(502,130857387679935),(503,633902377658510811089843109972),(504,136904230830164),(505,1058472919582498986),(506,16644374641),(511,127007485927587),(515,963883583378350274),(516,1035941177416278210),(519,981877086132903976),(520,12617996333166656446483),(521,1040432681274646694),(522,136904231829629),(523,9408879929516210069650),(524,569514684909105495861609250937),(538,9298167937128117272665),(544,4381532826993660425273213675036725),(546,923348437818695816),(555,2341916595716227675152216090468416239255049467068600598532),(556,9335065933273479258269),(557,1153061707843117231),(559,1148557008704118959),(560,114859537981652103437107245),(561,12618072894360322195535),(562,15034097867),(563,972891332455989384),(564,1004421478052601992),(566,9408767324130752446585),(573,14020642457454377394229),(574,767580859659038056000489144342),(575,32154284995056160494696775645000089795147140825094),(579,1148554808875557023),(581,8265114235804579315848),(585,1153058408301600937),(586,14130777970946345705494),(590,14647124667723489001476),(591,1878060973500547109),(592,1032513932520806920036964327474),(598,77077692010600826915971246),(604,126457461932231),(605,1040445326933655747),(606,900818889104326697),(608,76170960274964613857509432),(609,103366643802266),(614,8523395679932774949014),(620,960756323050513455011801989124),(623,1008923978503880793),(626,17047683198),(627,127007083487398),(628,999917329072120009),(629,1153045214564884673),(639,130857387286697),(644,14698406047),(647,129208119845033),(662,1121520016770474167),(671,954876382378442836),(678,1387141124581662749),(679,1416267472091390162436849299826904521204875268),(682,569483248557709473859642834972),(686,127008291545242),(704,76775312950217184135258313),(707,65289890294415920855236744),(708,14093884491595489140783),(710,9150512907099087233144),(717,1153061707843330255),(734,242662847204281874212022796308),(737,14093884486098266865735),(738,72240918645324756391542920),(747,1032559564415918351057835573252),(752,7969898769481842557078),(758,109963646402618),(762,102266125508775),(765,1040455223880638665),(784,209465488818238),(785,16643915817),(786,208915598368813),(788,16644833376),(789,16913375466),(790,129207516225731),(803,1148548761762881719),(805,23576414872910430543773702),(815,999917878961954975),(818,777502514082241996283697340442),(835,1148554809949610209),(836,1711436585125814331),(854,9445881512851785916591),(866,5152356036068989946091276221153440),(870,14351864145614343290884),(871,11437553318590417379366),(872,15237582610421116452943),(873,1769969080590188548),(874,14647012050793696116740),(875,14794586003383372529668),(876,14942159955973048942596),(877,14794631044877875544068),(878,15089787958356128956422),(880,12618144956902162472982),(881,1711436585461309493),(882,3514709),(883,3547457),(884,38387564133289736123572297),(885,130857387614403),(886,130857386434599),(887,14315015698961427202052),(888,9445872482560438034601),(889,14610163604140780027908),(890,119858042642522),(891,14942204997467551956996),(893,14351918195407746891782),(894,954869236425367636),(895,14610172612439680614406),(897,1148524020133863590),(898,9298059801250782437461),(899,233103042428978),(900,136350717116529),(901,229253677752355),(902,3252501),(904,1117002666804650025),(905,1071983718196175017),(906,70730351788226114873671831),(907,122608164495519),(908,1116998264529788969),(909,3219739),(914,1720444882952659003),(916,3252519),(918,1531290399598616581),(920,115154353575222151848828969),(921,29231214808626033813761762493379106538569716686866),(923,9408897943914652590239),(924,12617996333166656921670),(926,3416373),(927,3449141),(928,231452701007907),(929,36573253062157757671997462),(930,19647332235249081842532390),(932,3449143),(933,1071986469458370723),(935,3383611),(936,3416379),(937,15495544278082228994074),(938,1711436585125765173),(939,873790697559441448),(943,1032518162175030324116823908378),(944,227055728476210),(945,229254751731762),(946,231453774987314),(947,235302065684530),(949,1878059874593202226),(950,3252551),(951,64639999035156959577150164286625153030),(952,3187019),(953,114856217842503288603115616),(954,1878059875398467634),(955,3514711),(956,3514715),(958,3416405),(959,3449173),(960,210564597612600),(961,3383639),(963,3449175),(966,122607896027295),(967,1720444884227702831),(968,927851486079336520),(969,208915598811196),(970,943375599862390902384969048114),(971,231454378967090),(972,3514721),(975,3416421),(976,3449189),(979,3416427),(981,3481963),(982,1116999371088609400),(983,631424382107316163431516979320),(988,96718677764131257345040425),(989,927847088032825408),(991,963883581633183830),(992,130857655943341),(996,3449209),(998,1008919577906888800),(1001,1387144423317872681),(1002,11363640238757300838436),(1004,16711123056),(1005,126039814907786119481245770),(1008,116556621946897),(1011,1135037963753324746),(1015,16711950529),(1017,4612172439626495467540),(1018,1148520721666203814),(1019,14093884491596361900119),(1022,11363487116369903132708),(1023,1139541563380416668),(1024,11363757335096324431908),(1026,11437553315291949621286),(1028,113262516822174),(1029,9150409311109021220904),(1030,100063880609846),(1034,1148549312122708151),(1035,9298230999067840258243),(1037,1071983718397493406),(1038,4685914399168258334775),(1039,968378385838825619),(1042,8634112177563251892320),(1048,1148547113099509926),(1049,1764780104064937907077560326832147),(1050,131405465313438),(1054,1720444882952609847),(1056,15704498285),(1062,14094366416893698367582),(1064,114857324944414977893548158),(1066,14094177263506634293307),(1068,1144019870682701883),(1070,1053965472737763434),(1080,1144019865985081399),(1082,4612172442925231693850),(1084,140204444491991),(1088,140754200232105),(1090,9445602263833815416989),(1095,4685936917166395187255),(1099,69958594530104525375331509517569540100),(1101,14351958748145626693636),(1107,1638568),(1112,242661032893111665791353634836),(1118,103915929772194),(1120,21104029895236034733470232989577297924),(1223,1117015867253227609),(1224,1884281),(1225,16644882552),(1226,2031846),(1227,1116998272918429749),(1228,126458065264724),(1230,864791195288543289),(1232,1035927977974439990),(1233,905324691513983140),(1234,16711024724),(1235,15033376864),(1236,118761685827767),(1238,7969817691493806293128),(1239,13872816301085404364855),(1240,1148557009912447166),(1241,170980635459634),(1242,14462598659850004201478),(1243,1582191371073917402547305542893572),(1247,1148544912465666214),(1248,1711436585125814325),(1249,1711436585461358645),(1250,1720444884026351671),(1254,1148557009912447198),(1255,3383607),(1256,1008928924963709084),(1257,16711991420),(1258,14499483139698522718212),(1259,140754200232136),(1262,15436873824),(1263,7084410014100092207259),(1264,1153061708111552687),(1265,1144052858851328126),(1267,15034024032),(1269,1148548761293119647),(1270,15033229408),(1274,4612231013361833705528),(1278,1630365194897940522),(1279,1071985917487964323),(1280,1121506819476553878),(1281,11363757331797856657444),(1282,1040449725718405270),(1283,127008023060646),(1284,38387453335714659312222246),(1286,1387139475112869893),(1287,1153061708111790287),(1288,1148538315932745878),(1289,3383679),(1290,1058467972921188506),(1291,4464553466435654320178),(1292,1030031402612367521627907743794),(1293,14094370921041806483550),(1294,3416445),(1297,31132865413871204544430121),(1298,1720444884227965007),(1299,1153061708111732943),(1300,209463542431794),(1301,210015244378174),(1302,1153061708111470767),(1303,1013430327178879126),(1304,1040453574143320214),(1308,130857387614409),(1309,1153061707843354831),(1310,1720444883154165822),(1311,1148521271623344282),(1312,130857387352233),(1313,869297544769233046),(1316,11585118262331840045082),(1317,1720480069539602519),(1318,1720444882952658999),(1320,106663500726345),(1321,4686036004055584063548),(1323,15436677233),(1324,14093884482798926389303),(1329,8523364145387923792055),(1330,109964048605248),(1331,8302007716803024961672),(1332,1148541614937350327),(1334,1153061707239186625),(1335,113261375897751),(1336,126458199416918),(1337,140754200109225),(1338,869299193969451174),(1340,8523224525002375504008),(1341,869297544769233062),(1342,14362288214),(1343,11363739320698083385380),(1344,12618036868861838139465),(1345,11806208973589176557600),(1346,11437274093764252966934),(1347,208915598762044),(1348,93694149362606511313272854),(1350,1720444884026662999),(1352,1720444884228071518),(1354,29622150964808873643917362),(1355,38386863053415099488682022),(1358,37783101322572609528234026),(1359,1148557008100139191),(1360,1720444884026400827),(1361,122060287959223),(1362,1040453574143418569),(1363,113261980008599),(1364,52178243255081260601996605983754985491),(1365,1153061708111864030),(1367,11363464597822077575204),(1370,15705358435),(1371,1153061707843092655),(1372,102266795630643),(1375,93694149362606511313272870),(1376,1724932538856071221),(1377,8633941019887496151101),(1378,1117015867520950392),(1379,871613154393549479224541831200),(1380,11437260581316170539046),(1381,67707815756651370304929928),(1382,1720444882482872351),(1383,1720444882482815007),(1384,105561505767488),(1385,1040435979809480854),(1386,1144037465285902431),(1387,14094177263506634424379),(1388,1040437629546848425),(1389,1040435979876753577),(1390,981901272838471763),(1391,106663500726313),(1392,15436562490),(1394,1035945570160484438),(1395,15436775508),(1397,1715925339601297461),(1399,8302034751047589240992),(1400,819754099503210553),(1401,116560313409685),(1402,972891882211803305),(1403,864790095776915513),(1404,2031784),(1405,855787295844130979),(1406,7416419872882147115156),(1407,11275280424),(1408,1376377),(1409,140754200109240),(1410,1062978717293699247),(1411,140754200223928),(1413,1711436585461702716),(1414,1040449175090118822),(1415,12618144953603694714950),(1416,117659019386966),(1417,1720444883153903647),(1418,11437481256048577101871),(1419,1153061707440644286),(1420,4694447075082885402826061706540818800977166340),(1421,1117015867521663096),(1422,8043744285420178628660),(1424,38387859380279605239406648),(1425,14228070484),(1427,15532428756830967447588),(1428,14228717652),(1429,7969898764534040232084),(1430,1751954682080706564),(1431,136903559970902),(1432,573077880149007326984755692462864843030587),(1433,210563054059570),(1435,1148549312122437783),(1437,102266796671027),(1438,4686036004055584088123),(1439,1878054926186668085),(1443,14228455508),(1444,8523364145386782736542),(1446,115463853326510728799469615),(1447,11363487114170745634861),(1448,1040435979809628329),(1449,38387453497865138430500917),(1451,127006546518185),(1452,1148554809278423230),(1453,3137857),(1456,71938207566063035659657382),(1457,118210252177591),(1458,1693419986250801193),(1459,122060220833975),(1460,96718677547956825762471968),(1461,1040449724778561682),(1462,14093884491596361588791),(1463,1148519072331514015),(1464,58337459986447837324140680),(1465,14351949740946371952644),(1466,14630576218),(1468,1148557009174143183),(1469,9372067508910460240041),(1470,1148518521636176031),(1472,4612172441275964235802),(1473,14094348405790032511035),(1474,9408956483562110443640),(1475,13909408017268712341533),(1476,1693419986855043128),(1478,6936804533563641110676),(1480,14899961883),(1481,136355146301539),(1482,972878685320314901),(1483,1148557009174143195),(1484,127008023060663),(1486,9371810782839703584831),(1487,1144031967324389459),(1488,1148547113099706558),(1490,1004422027338637506),(1492,136352462291090),(1495,1135033564565127253),(1497,117659959255191),(1498,1693419986183954488),(1500,11363640236558076231700),(1501,115463853326510728799469599),(1503,102815747006615),(1504,16912449657),(1507,16913465468),(1509,9372063005311704694879),(1512,1720444884228071486),(1513,1144037465016631391),(1514,9372081019710214209631),(1515,11437373174605322559519),(1516,117661972168787),(1517,12483092538),(1518,314464276250909056229360156710),(1520,115759333264081156944863273),(1521,9372062984418702459000),(1523,17046683769),(1524,16913350765),(1527,986391134409572499),(1528,208922913775676),(1529,17047289982),(1530,12483239994),(1531,16644522042),(1533,9371765743541136859193),(1534,114857251139424284143157368),(1535,932350688801276086),(1536,11584848046354197815322),(1537,777501304935034428973220593690),(1538,9372080998817211940988),(1541,11585118260682169860122),(1543,9371900854832117121108),(1544,1135024768069632083),(1545,113262516879511),(1549,9297996782744386895935),(1550,1040435979876753583),(1552,1144042955796766823),(1553,7084387493899240202298),(1558,1013430327178879174),(1560,138553901154425),(1562,139654017630367),(1563,762626076965959578632338161684),(1564,140202833617055),(1566,12214804534),(1567,16644489270),(1570,1116992771199557683),(1571,864791191529971771),(1573,129207717552335),(1574,123153691836501),(1576,9408897943914652590243),(1577,1135030265628278842),(1578,106663500800151),(1579,837768498012741744),(1581,136904634532052),(1583,1135035763991937130),(1585,14020088508102268690485),(1586,138553499222128),(1588,1144019870683103295),(1594,14094366420192233250910),(1595,9372062987717371166783),(1596,954862088324022309),(1597,138554169589859),(1600,1013432526403297454),(1601,16913072252),(1602,138549740404849),(1603,9150449850652828827709),(1604,1896069324696117301),(1607,1148538315395580050),(1613,230905831325756),(1614,11585118262331840045098),(1615,7822239241349198676025),(1619,208915598417965),(1620,1071985918628880557),(1621,9445746381770938777769),(1624,96718529974004236287385648),(1628,1153061707037761695),(1631,8080606256072827879579),(1632,126456052408487),(1637,1153061708312797359),(1638,1153045214564786335),(1640,9150395774467387613225),(1643,58337681405931763935813792),(1644,972882535221813384),(1646,96718234826095758131191840),(1650,12885893184),(1652,954829648972947543),(1654,99516473884819),(1655,927848187544453232),(1656,76775977033006586390978729),(1657,16912810108),(1658,1144016572014461040),(1660,239462111712264469002336358348481760792121526676840466),(1661,123156577525856),(1665,67708037239195040703127688),(1666,67708037239195040703127721),(1670,15436791894),(1673,109963377516598),(1674,13423263798),(1676,140754200232119),(1678,1724932538856038453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475277 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1e04f86bb19c9 0x18cc163826d1879 0x27c1c585630d5e 0x7401780e5079e) (w 0xb1e2f388b284db 0x1fd45f482c313e9 0xc5c1148319031a 0xe2c084826d147e)) (q (w 0xbc00e80e50d1a 0xbae26b8b2284db 0x9b600d820f04d9 0xad63a186ed0569) (w 0x1b5405583cb0955 0xcbc29d86f30e1a 0x1a345f48bf11382 0xad45c380bf1122))) (q (q (w 0x3842f188eb1232 0x28744e787830e5a 0x1a043e387c50efa 0x1abc1aa86470d76) (w 0x123c32c809f0ac6 0x323c0bc801d03fe 0xbc136807517de 0x1d45f784168157)) (q (w 0x1aec055899d005e 0x158c13686590c8e 0xbaa055ca7d013e 0x26440558a7d0036) (w 0x3862ed89148157 0x240c18e868d0981 0x5e600d893f09ae 0x70c1f089bf03bd)))) (q (q (q (w 0x23ac45a899516a2 0xb4c16682d711a2 0x2ac01785e302f2 0x38c4fa4179803a) (w 0x243426b89190c2e 0x38e00d809f0d76 0x23cc46d828b01d9 0x27c35d89190c2e)) (q (w 0x2bdc0e18b6e81db 0x7fe161838f05b6 0x19642f88a411149 0x246407681ff0f76) (w 0x1aec48684d7091e 0x2ac0bc80e3013e 0x384017801d0036 0x27c35d81791232))) (q (q (w 0x94a055c3cf14fa 0x4241588995080a 0x27c2b1802f025e 0x54403540e38156) (w 0x1aec2b183e90562 0xeea035c12f013e 0x1ac08682b1010e 0x4bc04f86bb0ac6)) (q (w 0x3b62f7890a80d7 0x2ac01780e300d5 0x32e42cd80e480d7 0x38e5da8ae48157) (w 0xbc03580ab1329 0x53426885988157 0x142c29f83ef04ca 0x1aac1cb868d0036))))) (q (q (q (q (w 0xa020bcc09f0ac6 0x135c1cb81ff8d1a 0x27c2b186ab08da 0x7403580ab02f2) (w 0x1a9a0bcca7d005e 0x158c14342538cc2 0x158c1294265813e 0x1ac0178179013e)) (q (w 0x14fc61c890c82f3 0x7fe26b81fe84a7 0x2ac0ff8c3901c9 0x27c0178253003a) (w 0x30e4487401d8036 0x3543dd40ab8f7e 0x7fe04f856314d2 0x7fc04f801d0155))) (q (q (w 0x76017806b02f2 0x2ae04f85630345 0x7458b83c30561 0x1ac017809f0ac6) (w 0x5e62cd8994803b 0xc5a00ec06b003a 0x1abc31989fd03da 0x1eac2b1838b0212)) (q (w 0x260c4be81770fbe 0x1acc4c4802f036e 0x1e5a035c01d013e 0x254424788ed0516) (w 0x6c34487dd1282 0x26244be89830c2e 0x27c35d891b0d66 0x70c5be4177803a)))) (q (q (q (w 0xbc0db81770e12 0x744c1806b120a 0x19842d48b3082ef 0x1a243ee817712ea) (w 0x2544247806b120a 0x246c4a0802f0ac6 0x260c30b801b0d76 0x25f404f86b31312)) (q (w 0x2b4c476406b803a 0x28444828b6b10ea 0x4340a881070212 0x1ac09783c301ee) (w 0x260c48d89890c2e 0x27c2b186bb0d66 0xbc00e81b712fa 0x7401781b7040a))) (q (q (w 0x1eb4085855c80d7 0x19643578bff003a 0x88404f86bb0ac6 0x1c4445b410780d6) (w 0xbc08383ff1036 0x196400e898300ea 0x49c384402f80d6 0x744c1806b005e)) (q (w 0x760358179132a 0x1cdc00a80110831 0x158c0a5820b18a2 0x1f1c5da402f813e) (w 0xb3413784a1129e 0x24fc47589190516 0xd542f18903130a 0xbc2b18ba10c9e)))))) (q (q (q (q (q (w 0x27c35d86b30036 0x24c399406b803a 0x2e1c181830502fe 0xd5c02a8abf1512) (w 0x1f1c3a881c7063a 0x1f4437387c5139e 0x1564cc82cd01c6 0x38402a828b038d)) (q (w 0x1562fb81891342 0x2844276862d0811 0x38e04f8563145e 0x1d1a083c02f038d) (w 0xa2c1ab8a8904ca 0x2ec1668189020e 0x1acc017805501c6 0x142c00d809f0d76))) (q (q (w 0x268404f86bb01c2 0x118429d806881c3 0x28743a889cf0f06 0x1a63e387c5170e) (w 0xb34137894f176a 0x23ac48c8c470516 0x2244430882312e6 0x3844818985127e)) (q (w 0x1aec00e802f00d6 0x1ae00d809f0d66 0x3865d0838d0959 0x2652071c01519dd) (w 0x158c03580e181c2 0x32fa035c09f003a 0x27fc08f85211952 0x10dc32a809f0ac6)))) (q (q (q (w 0x27c2b18100820f 0x3141c8899500ee 0x1ac03a8077020e 0x1ae00e809f0d76) (w 0x193c355850900b5 0x27c2b18b9704a2 0x944355850901c6 0x12e2062c09f0ac6)) (q (w 0x28bc508852109da 0x28b406a805a821b 0x2aac00d850b00aa 0xbc1cb809f0ac6) (w 0x54c086411f818a 0x2c5c16e82b102ae 0x7fa086c09f0ac6 0x30e402d4127945a))) (q (q (w 0x47c093805513c2 0x2aac01780c5021a 0x142c00d809f0ac6 0x30c202ac01d00d6) (w 0x740358aab018a 0x26ba02dc09f0ac6 0x135c14582cd00d2 0x25cc48188eb188e)) (q (w 0x21844118919129e 0x43400d893f1122 0x27c2b18aab005e 0x28b406a80e2805f) (w 0x1a4017805a80d3 0xbe00e806b00aa 0x158c3568c3901c5 0x1ac02a802f013e))))) (q (q (q (q (w 0x158c0358a0f003a 0x1eba017c01d013e 0x156017801d0296 0x27c00e85630395) (w 0x33b4469405b932a 0x6a40de83a104f6 0x277c31681b70b96 0x1d1c02d85631742)) (q (w 0x9943ad87b9116e 0x7414583570c9e 0x246c4c4898311da 0x1acc02a89050d76) (w 0x3844ca802f013e 0xbe04f801d0ac6 0x158c00e8aab1329 0xe42017c02f013e))) (q (q (w 0x1aec35780750202 0x19542b180770d4e 0x740178107013e 0xafc139401d932a) (w 0x158c0058b590d6e 0x27c00d801d007a 0xf424380aa805f 0x2c2cd82bf0d0e)) (q (w 0x27c2b186b70036 0x3540554055803a 0xafc01e8687005e 0x1adc00d800b0b36) (w 0x15400e809f0ac6 0x243c26b890c8037 0xbe3a48096803b 0x24ca02ac67313c5)))) (q (q (q (w 0x2a0c0af85e50226 0x1fcc3f180a50dce 0x261c16289c30c3e 0x23c402a86c3123e) (w 0x19cc02082e7131a 0x1a2c00580891212 0x5a457e405b85ee 0x2e3402f4069818e)) (q (w 0x10740b7844b043e 0xbc40218b2b083e 0x7a440483aa80d7 0x27e03b807304ee) (w 0x1b2055c5071329 0x26fc53780c709ce 0x1a841c0881a818b 0x3140ee83b50756))) (q (q (w 0x10c1cc80df013e 0x253a062c0ab05e2 0x3564ae89690276 0x6c070c0c3178d) (w 0x13f428180c5068e 0xd1c07040c58a0e 0xbc400d80c50552 0x13f406d85030a0e)) (q (w 0xd4428f80e0818b 0xf4c01d80a10cf6 0xe6427e85030a0e 0xee05582f10086) (w 0x2861fd84810835 0xfdc070c1dd0b99 0x31c0ab806d0756 0x37c154809f14de))))))) (q (q (q (q (q (q (w 0x2ac17880430732 0xfdc222409f81b6 0x7a2080c0c700da 0x282083c1c104ee) (w 0xee05580430076 0x28610f867b0d89 0x87c05080e10551 0x141c53783fb0076)) (q (w 0x31406d80df0a06 0x10c17880ab020e 0x27c080821e8077 0x2ac1cc803b00ea) (w 0x17a01dc2f10086 0x1074225821f19ae 0x2cac1fb80b5083e 0x31c0ab816900da))) (q (q (w 0xbc402183990076 0x290451c80d6813f 0x1ac20f80b108d6 0x41c04f8a6f07f6) (w 0xee01d82f10086 0xec035c6771329 0x124424789468077 0x2860b78b2a813f)) (q (w 0x492062c2f1016a 0x35e02f80c7833e 0x36e2bf801b0b05 0x37e0ce8b710025) (w 0xfec20f848101ad 0x1ae03580c50086 0x5410c82a703a1 0x5a406f803f07ee)))) (q (q (q (w 0xbc407880b100d6 0x122c01d85e10086 0xec0218a6700d6 0x2bf2055c0ab00d7) (w 0xec17880b502de 0x140c11583c6816b 0x1ac02180ab09fa 0xe6403585071752)) (q (w 0x31605582f10086 0x2ea206bc3d31751 0x141c06b80c507ee 0xbc4021839900d6) (w 0x2d4063805f0156 0x1bf42998bc0818b 0x146408886291636 0x141c33d81d30146))) (q (q (w 0x13f428183fb0456 0x1a4008803b00d6 0xbc408380c50162 0xee05a80430156) (w 0x153a034c15901b5 0x16c43b1406b865a 0x25b429189428157 0x3ba05ac0c312c2)) (q (w 0x2a1447540c58176 0x31e634891911a2 0x35e56b8c230d35 0x29341b0818b0fd5) (w 0x15ac27784c881bf 0x2474294890c81c3 0x40604f8adc81df 0x43647183611221))))) (q (q (q (q (w 0x4465ce88591845 0x6c080809f1269 0x15241d7409f973e 0x44e29289468203) (w 0x150c478801b11c5 0x1404249411f8a92 0x19142fe41258d86 0x5642654127884e)) (q (w 0x4be26381d30342 0x52e279813b87fa 0x5de26281590341 0x13320bcc2cd1711) (w 0x8043ff418989da 0xa0c035419d80b2 0x8c2035c361058a 0x4456f41a38022))) (q (q (w 0x29420e3c0150026 0x72e0098011002a 0xfc01c85070915 0x161400980150022) (w 0x68a01fc1cb0f22 0xa1451141a38a02 0xbdc33a80b88397 0x4401c8a6f0526)) (q (w 0x1d5c02080150026 0x540098011038e 0x4601f87cd0346 0x4e00880e5036d) (w 0x1d8a00ac2d3012d 0xb7201cc195093a 0x11a4245403f8ad2 0x3962f289248173)))) (q (q (q (w 0x2ffc35484770d55 0x24443e988ac8347 0x71e1c78012836f 0x746009856d141d) (w 0x77634c824f0d39 0x24420ffc5f50c21 0x20f2102c91f0036 0x1aec22d420b8f02)) (q (w 0x10dc2b88518843f 0x8c62a989608443 0x9460ba85030bc1 0x1b4038806f0025) (w 0x1be2f1895c80db 0xf42038c6371305 0x4a129c03b0cee 0x143c009426586ea))) (q (q (w 0x1944329801284db 0x9ce0ac858684df 0x7fe32781ff1061 0x131a0d0c1d30341) (w 0x159c13dc4cb02ee 0xa1e2018281898e 0x1ce13f80730b89 0x9fe472883d11f9)) (q (w 0xc3a104c2090629 0x15f400942a7867a 0xe2c1c480128553 0xc3c0a983948563) (w 0x347452642b5862a 0x1844224843a857f 0x11c430742d78c1a 0x26cc56442db8c1a)))))) (q (q (q (q (q (w 0x1e4c4ae42dd8516 0x1a6c3f48529143a 0xc1e2d381b485d7 0x36a18ac56f0025) (w 0x15b418a431f88ee 0xc8624a87f6862b 0x2c742a4801b11ad 0x154c3924347918e)) (q (w 0x5d4281859e869f 0x15b412b8012872b 0xdf454f8c390d52 0x9f613e82b884af) (w 0xeac13e8225061d 0x9f618f86a8844b 0x4a1d5c37f0765 0x25621d6c6ab0702))) (q (q (w 0x1a9a1d7c94b0aa6 0x1b21dac6a902b6 0x72c48640a38146 0x23dc454893b118a) (w 0x22ac0e5894a8777 0x72e47c88c7121e 0x1d9a1e0c35705b9 0x6f450343c3850a)) (q (w 0xf3e0a685988797 0x253a1e9c5690d4d 0x2a1f0c9230bca 0xbfc4e2435386a6) (w 0x71447e896912ce 0x2ca41f08533091e 0x168c62f43e19a2a 0xf865f98c8307c2)))) (q (q (q (w 0x6c339808905ce 0x340a1f4c7ef0016 0xfa4021850719e2 0x1d521f4c7ef0036) (w 0x21343f48c53143a 0xd4c201871487df 0xfbc2a084c70992 0xb9c5f4814b1906)) (q (w 0xfa427b805b0082 0x6c04486730fde 0x2c1c1f043538016 0x6c04486730d92) (w 0x108c07b851e87c3 0x35c3f487db0ebe 0x4443398be90082 0x141402d83e98036))) (q (q (w 0xbdc00d808907c2 0xfbe00582e706a6 0xb627b80cf0059 0xf821f7c63307dd) (w 0x8421fcc35305ee 0x159433b851b02a2 0xbdc1fc850502d6 0xf842b082748423)) (q (w 0xd4c17b800b0026 0xfbc27f8a410422 0x159467842118016 0x6f41fb806d0556) (w 0x6c40d85cb0b92 0x2241f442758296 0x141c02d82e706a6 0xaae00582110036))))) (q (q (q (q (w 0xaac31984ff04e9 0x19d4108c00b0422 0x239408f88e084eb 0xaae291893e823f) (w 0x9b21a9cc8911d5 0x2c01682750442 0x886291895c805b 0xce2136c93f005a)) (q (w 0x131456943e182b6 0x56c15e43e996d6 0x13dc4d484051546 0xaf440f83e8857b) (w 0xba427b8aa31352 0x25c1968b26857b 0xfbe0cc87d907d3 0x1a3c49f83db0881))) (q (q (w 0x286439f8a1d0cea 0x19cc4c28097065a 0x208c48c8871058a 0x261c27b889110c2) (w 0xaf447588d10506 0x9b43f7896887f3 0x19dc1fc88a70cea 0xfe6292896884db)) (q (w 0x6c4ae83ff8d6e 0x275c4c2814b04da 0x9b6339814b09ee 0x257435883ff1309) (w 0xfe44ae43ff8036 0xd4a204c01b0803 0x24644e087dd1a32 0x2fa446885a30fde)))) (q (q (q (w 0x1414343867712f6 0x9b44a784970812 0x6c4ae868d07fe 0x1fbc63243ff8fb2) (w 0x3132204c6750ce6 0x24fc205c68b0a0a 0xfba20bc7d90cea 0xbbc45a88d10506)) (q (w 0x21c420b82c305ee 0x208c47584091232 0xffc4c3889110c2 0x19cc205898487df) (w 0xfbc33a893f05d2 0x23040b580c487df 0x143c62588eb01c6 0x315c17b827505ce))) (q (q (w 0x257428280891206 0x208c34685290d92 0xffc4c3889110c2 0x128c48c829307de) (w 0x123c25580a50fb2 0x1aa062c26d129e 0x10c4758593172a 0x315c17b82e715ea)) (q (w 0x1b24294895d0112 0x24b42838673130a 0x128c06283c9079a 0x261c44888611046) (w 0x246414983ef07fe 0x1b0c632406b934a 0x19d41f7806b0d7e 0x754420406b8082)))))))) (q (q (q (q (q (q (q (w 0x14a44ae80891206 0x261c46889c10c26 0x24fc48c87dd07fe 0x261433a86770113) (w 0x1dfc1f786c30d7a 0x14cc3ec406b80d6 0x19d40358969127e 0x25a426989a480d7)) (q (w 0x9b44a786c3018b 0xa920eac06b07de 0x22d416881990952 0x66639f832d127e) (w 0xb141ed84b314a5 0x23ac6348353018e 0x1cfc3a4819905ce 0x104149832d0112))) (q (q (w 0x9b44a7867517b2 0x246403583ff130e 0x1af4062408983aa 0xfbc0358089130a) (w 0x20d2035c26d129e 0x1aac354856f0ada 0x2263fa83870d6e 0x2692017c02f0741)) (q (w 0x2a062c7d90a52 0x1ac062895d0cea 0x205c10d860a80d7 0x6c4ae40c583de) (w 0x75603583368333 0xb2445a803b11a1 0x7be0358983059e 0x86e03583431329)))) (q (q (q (w 0x70c08380dd01c5 0xb0c10d80cd132a 0x10c34081ef11d6 0x260c26d8b65116a) (w 0x37646881d500d6 0x3740d3c03b034d 0x3760ea806b1306 0x86e45a806b0c45)) (q (w 0x1b8406a801b130d 0x88206ac5850962 0x9b649f82218036 0x240a152c5c3167d) (w 0x70c4b982a51486 0x2f4c5258739001a 0xec468826d130e 0x2f642c282e10436))) (q (q (w 0x2ec50987c70962 0x3743e2878301aa 0x136c0ea84fd127e 0x260a006c06b1306) (w 0x1a7a0d3c06b034e 0x11fa136c36d162a 0xa9644888610c96 0x1c84052800f0051)) (q (w 0xfac0af816501d6 0x10c13682a5158e 0x14d4298821b05e2 0x1ce40d388d10506) (w 0x2184411898717a6 0x10342c283971122 0x273c50987c70e7a 0x7bc05d87cf0f32))))) (q (q (q (q (w 0x23ac2588bd9046a 0x1f143c180d5001a 0x75427e893f01ba 0x884035898309b6) (w 0x360ea84fd127e 0x2f4a007c7c103fd 0x12c42c285430332 0x4c328881a8053)) (q (w 0x123c26b86d081ab 0x3ae28780d481bb 0x243a0b2cbaf1275 0x6662a988e106c2) (w 0x1aac35486570629 0xe3c0e841a78d6e 0xe0400841d1945a 0x278435386ab0caa))) (q (q (w 0x150c4a940118d72 0x26b20f7c96112da 0x3bc48841ff8086 0x5e00b810e8443) (w 0x1b200cc019021d 0x2c4036410b8216 0x2ce059806c8163 0x1b2057c0af00d9)) (q (w 0x41403640d381a6 0x416327860a80db 0x49a02dc01b00b5 0x193c007410f8b52) (w 0x49e1418832801f 0x1e2080c4d30201 0x17dc18940798d2a 0xbe162802e846b)))) (q (q (q (w 0x1aaa136c72b0369 0x29c15042a5862a 0xb9c45142898512 0x240c5ed85e711fe) (w 0x19041b1869a859f 0xcde1b28acc8627 0x1bbc0c083450d35 0x3d20c0c53d0a76)) (q (w 0x135c47c40f585e2 0x5d417083b2868b 0xe3e3398bf68703 0x20fc4798111005d) (w 0x242446c880710f6 0x69e0e881a68767 0x2f8445182f71345 0x6442e586330d36))) (q (q (w 0xb1401783e90352 0x20fc46c81111676 0x22fc570880710f6 0x23ec00d8909072e) (w 0xff461641918a52 0xf362ac8a2483a3 0x19cc48382cf0321 0x6443f788f28323)) (q (w 0x1a2c17985ec8323 0x2d6c02b42f38d86 0x18cc1db81cd0d36 0x1e1c2e58b0d17ae) (w 0x6a40bd873f0e92 0xecc162809707d2 0xb3c46c81111676 0x6c48482f311e6)))))) (q (q (q (q (q (w 0x14a429e853b11f6 0x21ec41f8673120e 0x12c445f8ae1100e 0x64447a84d5091e) (w 0x5cc2cc42cf8a0a 0x5ce2af84ef0d86 0xbce57082e70bd9 0x444162818b012d)) (q (w 0x5cc47982f311b2 0x14a447d8a2f0176 0x21e43398909120e 0x64416788f909de) (w 0x23f4403887b107e 0x314a0b9c677117e 0x128c0b985850ce6 0x5cc33a88f682e7))) (q (q (w 0x155c1b2869c82e7 0x561b080148317 0x64649e852912b5 0x6662a81510031) (w 0x6600c8151002d 0xb3e1bc837b0025 0xd0a042c55b0109 0x2aa179c2e501a2)) (q (w 0x15c400940ab851a 0x136c590428d8aea 0x159c2b580128687 0x73e23981ce86cb) (w 0xaa21bcc3150d4d 0x2cc07842a98af6 0xdee2b5865e8167 0xaa427482e30025)))) (q (q (q (w 0x1fac58983348767 0x76c12643358fba 0x12126cc5702e6 0x2adc15243eb8d2a) (w 0x2221f7c6b7054b 0x1cc4631408985d2 0xffe35b86a885d3 0x1adc1f6c3ed0d4d)) (q (w 0xfb435443ff87fe 0xed4665801287db 0xa1402043b596f2 0xc52204c08902e6) (w 0xe2635486a70712 0x1adc1c484091675 0x24344e1893e8813 0x16841e187771502))) (q (q (w 0x270c035440b82e6 0x72a20cc90b082f 0x1f7420c840b1102 0x1adc0b285a10eca) (w 0x6c34a809f0a0a 0x102e35b8a728397 0x102c1dd8529036d 0x1a5404f87610e76)) (q (w 0x6de1bf801b02e6 0x72c0db85a102c9 0x1a9c2a0831506fe 0x10443c89d30d52) (w 0xffc20486750ce6 0x19dc35b83890036 0x6de1318c1282cb 0xe420e5c6b70d55))))) (q (q (q (q (w 0x141435b81a7079e 0x69e0b281cb04c6 0x270c0a6848301c5 0x1f5c11085990b2a) (w 0x6c4e98ab50ec2 0x72c13185050d6e 0x19d404f867302ca 0x5cc142869510f2)) (q (w 0x4a071c1a70082 0x38c32c81a7879e 0x72c13185050d6e 0x51c00940e382ca) (w 0x72c13180e30716 0x38e0b285050d6e 0x98c00984830521 0x1adc28286ab1872))) (q (q (w 0x5ca071c16501c6 0x51e18c8323061e 0x224471852911bd 0x1d94142828302e6) (w 0x2fa40a3868f0fba 0x19cc02089d3013e 0x21e400d86950cea 0x196c55a825d0d4a)) (q (w 0x59407183150cae 0x4c235859481c7 0x1adc3558263079e 0xd4a0e5c1650a0a) (w 0xa0c0b980891a26 0x27c0718765050a 0x51c64d869510f2 0x195c12e8ab51082)))) (q (q (q (w 0x274c0e583150d4a 0x2260b286750082 0x19641f78315034d 0x141435b80890cb6) (w 0x1e544e0408982ca 0xb1430f828306c2 0x3c409589d081c7 0x4ae33a803c81e3)) (q (w 0x51e05680031551 0x5962a185490409 0x2d9c10c85670025 0x13ec4a780d106f6) (w 0x72e6108978834f 0x19cc4bf82750321 0x18dc16384a30c6e 0x64433a81ae8323))) (q (q (w 0x18cc1ee419180d6 0x27ac20283fd0026 0x6be31985c90c66 0x2172102c5e500d5) (w 0x18d44ac426398c6 0xa46412885d0a4a 0xa42163c5e700d5 0x6440e580890036)) (q (w 0x174c03541cb80d6 0x72e0e589d28523 0x224339885d12fd 0xd4e0c889810036) (w 0xd5c45085f311b9 0x6bc0e5435782e6 0x103c17484bc835f 0xaf40d7817306ae))))))) (q (q (q (q (q (q (w 0xbdc31981cb1472 0xd4c035801b05de 0x22417b806b19f6 0x24c42f988b8835f) (w 0x28e417b806b035e 0x22920d7c6330396 0x1ac0d7890b0be6 0x18cc0e58a3905ee)) (q (w 0x19cc17b81910042 0x1abc0ab8338835f 0xaf62e484050992 0x70401880f101e5) (w 0x22415e82a902ee 0x17242028a390b96 0x6bc27b81cb0c66 0x6443198a3917e6))) (q (q (w 0x2e9453640318396 0x2fcc35c868b0b92 0xc431986eb0322 0xbd40e5814b0396) (w 0x11cc4e640318062 0x5de35c83ec81e3 0x2a520d7c01b0169 0xa0c1f1801b03de)) (q (w 0x27c21a898d18f6 0x19cc020880d0b92 0x26c20f7c67f0cea 0x7ba15ec9cd07c2) (w 0x18cc0c881cb0062 0xba6339898c83df 0x7bc33982e71909 0x103a0f7c1cb00d6)))) (q (q (q (w 0xb1c45d88af0036 0x2baa163c1ef0322 0xb9c13188e50b46 0x255c24b89670082) (w 0x6c31981771226 0x7bc0e5806b038a 0x6c20a4177858e 0x258a177c1ef038b)) (q (w 0xb1c0bb852504ea 0x5de177819103de 0x6444aa801b0225 0x2cbc01881771292) (w 0xba2089c03102ee 0x5de0c881130112 0x22447882e70041 0x72e08981910396))) (q (q (w 0x2245f981250041 0x1d920f7c1910226 0x21b404f8945112e 0x2f5c4da8675105e) (w 0xb143ee804d0e92 0x21b4631832d0506 0x2244aa8617113a 0x27c33b88d6813f)) (q (w 0x5dc0e581ef123e 0xc44c0863b0c72 0x44c044819100d6 0xd843108c628063) (w 0xe141c18012813f 0x6640864113861e 0xebc2a98b7482ef 0x1a640bb869a8333))))) (q (q (q (q (w 0xb3c0e784ce82ef 0xb7c10c82bb051a 0x307455382ba8397 0x169c1478760839f) (w 0x86609c801283df 0x2242146c01b10a5 0xa3e50e87550c3e 0x253a163ca1d0dc5)) (q (w 0x16e430f88610bae 0xbbe50e841685d3 0x3ea19cc5f71081 0x1b8c035435380ce) (w 0x74c1f04357943a 0x1d5430f840083a7 0xf6c01c437b943a 0xc8c14282d314fe))) (q (q (w 0x6c1bd40398e7a 0x12740be8c0a86f7 0xdfc1bc43838a22 0x209c4db43798d52) (w 0xce43aa437f90ca 0x1aec4f04339943a 0xc8c50e8bf106f6 0xc8c50e8bf0870b)) (q (w 0x289c61c8012875f 0x195400943bb8d76 0xebc35d83791872 0xde21c2c37b070a) (w 0xeea1d7c6bb0c9e 0xeee2b486bb0d5a 0xf6e50e835708f5 0xf763aa82d315a1)))) (q (q (q (w 0xc1460582470429 0x2462123c323050a 0x1fc16388610072 0x88c37985850946) (w 0xa3c3aa84431406 0xf6c1ee8a0d0a9a 0xa1450e837b070a 0x14a449f40398e7a)) (q (w 0x85464e437b92ba 0xd660338359042b 0xd6407d8511093d 0xdec5858247011e) (w 0x1c7c39a80390442 0x153411186db0dee 0xf745068a03053e 0xe143aa844307b6))) (q (q (w 0xc8c34682850036 0xa3c3a8873d143a 0xa141c1849e8073 0x91e50e87550ea2) (w 0x32745248353030d 0x29c3b180fb027e 0x1d543a88285094e 0x7e42948a1d0a7a)) (q (w 0x1c7c3878735028e 0xccc38586db0dee 0x8c1478751050a 0xc8c09087550886) (w 0x1cf419182a3143a 0x28743aa88410bee 0xccc36d4187850a 0x1d54221828f0e1e)))))) (q (q (q (q (q (w 0x129c04880ad143a 0xa8c0908023030e 0x24639e82850646 0xa3c29782470de5) (w 0x1d541118443004a 0x7e2056c091143a 0x2b428880010672 0x1cf414f84a700fe)) (q (w 0x1bdc39a85850ea2 0x110c2dc87630446 0x9450e83230eaa 0x6142828f0122) (w 0x51c61b80d10395 0x1cd40ca8a8705d2 0x1b6c37b86ef0e1e 0x1cf414285330a72))) (q (q (w 0x88c012828f0ea2 0x1d5419184430122 0xe41498cf5143a 0x2184056895d05f6) (w 0x126436c4147858e 0x7e43b187350936 0x1d4450e8a870b72 0x5f40c3c223004a)) (q (w 0x46461b8c0b034e 0xa1449f807f0242 0x9414787510e7a 0xc8c22180910446) (w 0xa4c67a8a1d0eaa 0x25a443082fb0072 0x21c5ec407f858e 0x16e414d8763186e)))) (q (q (q (w 0x1fc251853d0002 0x2b44ae814712d2 0x1cf4142829310c2 0x1d541918091058e) (w 0x4fc10a4001943a 0x7e404c80fb00ce 0x1c7c3a88285150e 0x9437b87350db6)) (q (w 0x88c1918443051e 0x19e0488a1d0eaa 0x19a000c00107b5 0x16e43b1807f8a22) (w 0x3274524817d0232 0x1d44142891b06b6 0xd5c00087550122 0x5f403f4087943a))) (q (q (w 0x2443a88c9d1492 0x19c001830880ff 0xdac1ad8843015a 0x16e438f876300fe) (w 0xa3c3a882850db6 0x110c0488223004a 0x287400087550646 0x2d8c0c3890e8007)) (q (w 0xb4c1aa817d1086 0xc1460582c3132e 0xa1400181190a9a 0x1d5404887510e7a) (w 0x287419183570002 0xb1c4c38001810e 0x13b40e840038072 0xe633a8054804b))))) (q (q (q (q (w 0x251402d852912c5 0x19d40108673131a 0x8601c8bf30a02 0x2c3c4a9403989ca) (w 0x179c448405592c2 0x19e3f7888a80b7 0x224203fc5d30aa9 0x56427540878bc6)) (q (w 0xbc40ba82510b0e 0x19d444a40918086 0x22444587e1010e 0x2660438895113a) (w 0x225404c86731131 0x179443f4099810e 0x21c3398894815b 0x224409d80ac8233))) (q (q (w 0x2b6043889509ee 0xb145b482ef0eb5 0x21c44a807d06c2 0x1f604c81191132) (w 0x48608c85291131 0xd5c3f48a5900cd 0x484444803d10f6 0x26404388951106)) (q (w 0x2b444381191132 0x225433a807d10fa 0xb9c43b4067810e 0x225402d886f00ce) (w 0x21c44a8041010e 0x194023804b00fe 0x224403080630092 0x172407882bc808f)))) (q (q (q (w 0x12e04481ae8093 0x12632786750092 0x16e03d81a50c19 0x1b22025c6750095) (w 0x6f40b68a0102d6 0x29cc33980490b96 0x1ca030c50f01aa 0xfec03080638b8e)) (q (w 0x18617b804307ee 0x33c34580e10d91 0x1e2032c67309ee 0xf406b40679822) (w 0x270c110407382ee 0x254c382894280f3 0x285202ac07900aa 0x19c3328c8101ee))) (q (q (w 0xf40b9811106ae 0x1e1c50e875100aa 0x101c03987eb0fd2 0x1944035801300ca) (w 0x19d402080210c66 0x2d2202ac3e30ce6 0xb145ee406580ca 0x247447789530506)) (q (w 0x20a033c07912c2 0x2a5c37486d304d6 0x13541e08745024e 0x254c608831b058a) (w 0x247447789431262 0x1b8c023882b10d2 0xf40b981111572 0x19cc33a804100ce))))))))) (q (q (q (q (q (q (q (q (w 0x344c3678a6480f7 0x19403d87dd0e92 0x6f4020802100d6 0x18402a85cb0352) (w 0xb9c024850f05ee 0x1b242c8862c80ab 0x29cc021841f07be 0x287403d80670a0e)) (q (w 0x10401080730fd2 0x124339867500d6 0x18cc2e681a905ce 0x9ea030c0550b92) (w 0x1724328806109ee 0x6f445e405580aa 0x1861d381e903d6 0x2d2032c6751651))) (q (q (w 0x19cc33a87ef005a 0x47c34c402d80aa 0xd5c6414067938a 0xf40b980670fd2) (w 0x19cc33a8041016a 0x254c080896c80cf 0x1ee1ab83671286 0x5cc03ec12b0169)) (q (w 0x1e1c119807b00ff 0x10401087eb0fd2 0x137c02482e70ce6 0x306a03dc675005a) (w 0x10403e817306ae 0x17241f1807b0d3a 0xb9c01680670c66 0x19cc02480210cea)))) (q (q (q (w 0x8cc41e807e8107 0x137c03d80830f0a 0x17241f186730cea 0xb9c01680670c66) (w 0x101a03dc0490042 0x2e0407b8a150aba 0x2f4c30f803d02e6 0x15045ea869715aa)) (q (w 0x19c31985c900f6 0x10433980490042 0x19e01682e70cea 0x19a03dc23112a5) (w 0x29cc033c0550fde 0x20e09280b480ff 0x4940418cf11a09 0xb4033807f0d06))) (q (q (w 0x124339867500aa 0x19e1a388ca805b 0x215a03fc5d310c1 0x154c2a180210112) (w 0x179409d8846810f 0x13dc430807f10b6 0x21c146886c8133 0x2182043c4b70dc2)) (q (w 0x21a441b89c10c3e 0x2b63eb86730cee 0x19cc425853310d1 0x2c0a06ac8570cea) (w 0x35206bc6b905ea 0x2b605688430fde 0x1b3c41d82e703b5 0xf441b8843107e))))) (q (q (q (q (w 0x154c42986770fde 0xdc425848f097e 0x1e0c4e780350066 0x21b403f885b015a) (w 0x19d404c884f0112 0x123c2698086806b 0xd442b86751096 0x26442780ad0f06)) (q (w 0x4ba019c033006e 0x218201ac3fd09ea 0xce01988650bc6 0xde2f5803b15fd) (w 0xc0c18581170115 0x21e674894e80ff 0x24144ba888f11d9 0x311448240999316))) (q (q (w 0x244c0b2890e815b 0x38602386ee81ab 0x1bca078c04713a9 0x11c0274111808e) (w 0x45e02386f6809f 0x46601980470db9 0x48602380330df5 0x4be01980470dfd)) (q (w 0x4fe01980471369 0x1b520a3c0330d99 0xcc36b41658066 0x5de01986d882db) (w 0x61e019804708ad 0x2dca0d2c0330da5 0xcc3b741a78066 0x11c01541af808e)))) (q (q (q (w 0x11c58c402b8066 0xcc59641bd8066 0x11c01980968397 0x11c019830c812f) (w 0x7e6019889a83a3 0x85601980470699 0x732110c04709b1 0x6020e6c033008e)) (q (w 0xfa20c0c033008e 0xba111c0470066 0xcd2017c033008e 0x52118c033008e) (w 0xdfa00ac033008e 0x6646864033808e 0x66609080e0808f 0x58a0a3c14701c1))) (q (q (w 0x5b438f41638656 0x22dc66888ec82db 0x6c4af423395e2 0x25ac4a88bcb0a86) (w 0x9ee5438988848f 0x23a2038c07112f9 0xa364be88cf0592 0x4c2038c03100e1)) (q (w 0xe340e3428f816e 0x28e15b80a2838f 0x2e32014c029129d 0x30d41c9429385da) (w 0xade3b880e08547 0xa8e1518655038d 0x2e142378473001d 0x3e55580e906ee)))))) (q (q (q (q (q (w 0x74e55581d301d1 0xbaa15ec36d0f1d 0xb9c016810d0062 0x844b08937065a) (w 0x2d40448b7512b2 0x2322086c9110cea 0x392086c10d0cee 0x2d44ae810d024a)) (q (w 0x257205ac6730cea 0x3ca05ac0b50dea 0x11a403480db029e 0xf64240842080d3) (w 0x79c11681e881cb 0x6ec06480b2821b 0x17c23383d5021a 0x2ce02182e501ca))) (q (q (w 0x2b2a072c0cd03fd 0x7a413b825501b2 0xb940598013037e 0x54407940d98086) (w 0x136c4d341498292 0xbc4050414f94fa 0xff42ba81a08143 0x2dc0504151954a)) (q (w 0x246416688ea816f 0x8400d80b48343 0xa20ddc5490a86 0x187c4b441bf8c3e) (w 0x6ec4a641bf837e 0x6ec53841ff92ce 0x4ac20a422d8052 0x2e4452480408257)))) (q (q (q (w 0xd6c34a8ad50a82 0x5cc34487d70e9e 0x95609581bf01aa 0x1dcc16281bd0fb9) (w 0x47c14586771196 0xa8c4b284970aa2 0x2aac05a83550cae 0x8400d86ab0d4e)) (q (w 0x150440c894904aa 0x3540958173037e 0x9320dec1ff045a 0x6c0108677005a) (w 0x8b60de81ff0256 0x6f41168aab15a9 0x8d20dec54103fe 0xc742d188750a26))) (q (q (w 0x5de0bb826c845b 0x28ec0e3822d023d 0x6fc06a85410d56 0x17dc018812b02e6) (w 0x47e00d80b5037a 0x71e67d81bb1621 0x5cc0df83b101a9 0x6f42fb80310256)) (q (w 0x6ec4a5412b8042 0x47c14881bb92ca 0x6c364411f8256 0x51a08fc11f0d1a) (w 0x2d2095c0a70152 0x1eac1dc811f0a1a 0x1ac03382630fbe 0x1240ff803101aa))))) (q (q (q (q (w 0x12633b811f15aa 0x253c02485d30375 0x19c2a189ec80cf 0x1240dd811f016a) (w 0x19e09480188093 0x71a06ac02912d1 0x35434a8ad504ea 0xb41f58172823f)) (q (w 0x2b5401e867718b6 0x1242a080110042 0x82008c11f0cea 0x2a008c011038a) (w 0xb9c0054025804a 0x47e03683108093 0x1544778c7b057d 0x19dc46a8cf305ce))) (q (q (w 0x1ec48e86751822 0x26141de804b131a 0x1540418cf280ab 0x93202ac6751906) (w 0x12601e80490cee 0x19d4005802d0421 0x1ec33b8c0480f7 0x19d402a803d0096)) (q (w 0x13cc09d83bc8097 0x12e64189850096 0x10a421281f1028d 0x1ee339804a80ab) (w 0x1fa450e86770ee5 0x187c008804904fe 0x84251803d12d2 0x30c4f3814b0036)))) (q (q (q (w 0x14a405a40118946 0x14cc00889dc8093 0x3ec38d813e8023 0x1aac3c6827c8107) (w 0x128c01e80488187 0xb4018807281f7 0x14b2018c02105ce 0x76c01040738a02)) (q (w 0x494020813b82e6 0x6ee008808901f6 0xc400580471705 0x5cc1ab813b0fd2) (w 0x22407d81bb0042 0x2e02084a30022 0x128c00580250091 0x27c485400b8022))) (q (q (w 0x1fbc2f2892b11ba 0x2c01682e70322 0x224010806b0082 0x2c0358a570022) (w 0x2b9c005c00b114e 0x961b0802e8023 0x2212016c6750021 0xb403d404785e2)) (q (w 0x1a042c5839c805b 0x1fac3f887c90dce 0x1241f28a4c8093 0xaba024c2cd06c2) (w 0x1dd2035c1b306ba 0x203204fc9410922 0x19d433f88df0016 0x66209dcc3f01f7))))))) (q (q (q (q (q (q (w 0x1a043e286d10a76 0x2d4037895e8323 0x4d4047827080df 0xe6c0ec811b047a) (w 0xc0c600839d00ae 0x1d443738a7f053e 0x1fac3f487f10e7e 0x2d618d828505a6)) (q (w 0x50404781150105 0xa7c1818c010492 0x1d743ad873f0ea2 0xc3a041c31b050a) (w 0x9a4097408f80ce 0x46e18a86ca822b 0x39209ac35f027d 0x13f405b80d902d2))) (q (q (w 0xda4090822081b3 0x87c61c81b881cb 0x9920a0c6bb06f2 0xadc21541b386e6) (w 0x18042d7843f08ba 0xb840e741b98bfe 0x19e03383168377 0x4a400b41138226)) (q (w 0x4a60f981b8802f 0xeb2065c2390195 0x6e635a845f1476 0xd220dec45f0551) (w 0x2b4c07380a300da 0x100c5318b630582 0x1b60688aa3099e 0x51a051c2d3169d)))) (q (q (q (w 0x262a068c429084a 0x5cc48240e78042 0x3e43b28752828f 0x2c03d40f9850a) (w 0xb9c0e2cae7037f 0x12c0058b46838f 0x71e33a81c70ce6 0x19e0c6806715f5)) (q (w 0x1f6339867500f9 0x1ec0058675168d 0x1fa450e8078831b 0x172c319869b127e) (w 0x19dc462802f0352 0xd84407803d0ce6 0x19d40c686fd121a 0x224010807b0016))) (q (q (w 0x440e380fb00fa 0x2a32008c07b0cea 0x88a017c7eb0462 0x231414282d118f2) (w 0xd6c40788a90cee 0x1ec0058675121a 0x440b980890042 0x3ec0718030807b)) (q (w 0x1fa449f850505ce 0x224010802d06ae 0x19d4486801102e6 0x10401e807b0016) (w 0x12c00583f0805b 0x1ba018c673005a 0x332c154403d8036 0x2dec00240798d4e))))) (q (q (q (q (w 0x44016867702e6 0x19cc292804a805b 0xb400d806f0062 0x12c0058064805b) (w 0x712016c02d0ce6 0xc02040318296 0x5cc49c8a590fd2 0x2c49a80210022)) (q (w 0x19dc60740418cea 0x12c0058041024a 0xb400880fb0ce6 0xb2020c6750062) (w 0x292c53a406580e6 0x1400181c30fd2 0x840088173118a 0x19449c8031126a))) (q (q (w 0xb4339804b0016 0x19d402081c50cee 0x1406b802c800b 0xae413082a8800b) (w 0x2e06186ab00f2 0x19d400281bf1241 0x6f40dc4005840a 0x860028bc68023)) (q (w 0x2e82016c1190f61 0xc600280e90236 0x14354811b0d5d 0xc3c00b83168083) (w 0x16400c4017977e 0x2be200cc229041a 0xb9415d404b800a 0x23a02cc04b070e)))) (q (q (q (w 0x265200cc2290032 0x1c0c0254065800a 0x44c12f806480e7 0x6c02c838700ee) (w 0x1fd416c8af880ef 0x16403b801900ce 0x1e6002801b070e 0x10464386331539)) (q (w 0x2be203dc0051306 0x25f45c9807b0e06 0x6400b81ed00ce 0x6c1c3805900ee) (w 0x2cda00bc00500f2 0x104172834b019a 0x1dc00c80670fea 0x5c00d838700b2))) (q (q (w 0x1dc00c806700e6 0x2f1c00d838700b2 0x2b144c44017800a 0xb5a00cc0050036) (w 0x96c41883f3078a 0x2aac0ad83151012 0x169c0e6401b8036 0x16dc3ea40418b4a)) (q (w 0x19e002897480b3 0x2502039c00511a5 0x144c74077800a 0x1ee002895080f3) (w 0x262203ec005125d 0x144c14089800a 0x30e00288ec811f 0x246a06bc00512f9)))))) (q (q (q (q (q (w 0x1441340e3800a 0x44e002896a81f7 0x1b1a08cc005116d 0x1438c411b800a) (w 0x52e002880a824b 0x2ff20b9c00517c5 0x14601418d800a 0x6fe0028992837b)) (q (w 0x321a0e2c005132d 0x1463b41c7800a 0x73e002858c839b 0xf420ecc00507e9) (w 0x145c941db800a 0x266002809883e3 0x2b2019c0050065 0x1400740ad800a))) (q (q (w 0x7ce002827a801f 0x8ca0ffc005048d 0x140fe4205800a 0x836002828c83fb) (w 0x1fa2002c005013d 0x19a000c83d0002 0x5fc399409f8ba6 0x58c1cd80930426)) (q (w 0x1d4437381bd0606 0x37c54b87e90fe2 0x38c06188550636 0x7f40a3811300e6) (w 0x23456d40939676 0x2360e18a79021a 0x17a44618043031e 0x37e57b81fd0586)))) (q (q (q (w 0x3b4046c0430119 0xb4c2ea89151232 0x2bdc0fe82c301be 0x3b639680fa81bf) (w 0x39a086caff0231 0x327c03b417f97f6 0x7600e80e2831f 0xed20decb2300ed)) (q (w 0x68404742118d66 0x84e27c8aee8343 0x2da10fc6b304ad 0xb3c0dd40b789fa) (w 0x56e0ad83ce8377 0x2ca011c0230255 0x5442c040b389fa 0x54617082248257))) (q (q (w 0x242030c3a500c1 0x19bc020409189fa 0x886219806e8083 0x1ba111c43900dd) (w 0x10dc03742258ae2 0x8b62af806e8453 0x1ba118c56100dd 0x15d403742338aca)) (q (w 0x426084806e846b 0x1ba081c10300dd 0x42c03740ff81fe 0x8e628d806e8217) (w 0x1ba11ec51900dd 0x142c21d406f8a3e 0x5461b88150848f 0x1d52020c66d0081))))) (q (q (q (q (w 0xa1445842498fae 0x7c424b82dc849b 0x95603d80c3028e 0x8bc06182cb0231) (w 0x2de400d80e8845f 0xc200dc64f0d66 0x1acc15240318a1e 0x35c30a808e81d3)) (q (w 0x30c0fe814284af 0xbcc08c414380e6 0x4a12dc0e30fa6 0xc42112c235044a) (w 0x5c061425f8212 0x1322130c283028e 0x42c03740cb8196 0x42e085823884c7))) (q (q (w 0xaca086c2d50219 0x40c03742658bc6 0x9b6360859e84d3 0x572138c2650185) (w 0x5a466c8149046a 0x9cc2cc40cf819e 0x8a430540f381e6 0x9e411b8caa82bb)) (q (w 0x8de294818e846b 0x51c07e825f051e 0x1cc0fe81750006 0x2bc111806e84e7) (w 0x2be08182090262 0x8d4317844d04d9 0x335c31842358d82 0x16642cb8061090a)))) (q (q (q (w 0x9442c38cd902b2 0xd402181750a06 0x9d6227842084db 0xab43b68081097d) (w 0x2c4c51e8589025e 0x19b43c287e9079a 0x2fc07b809a8103 0x13f40b280690472)) (q (w 0x14e403b81110532 0x14cc199868f0a6e 0x169c0408a1d0a4a 0x3ec161866d0b4a) (w 0x174c089840d0506 0x16fa040c1ff00f6 0xa5c3b4809b804e 0x14dc29c8499009e))) (q (q (w 0x28743b183330d1e 0x9d207bc5330f3e 0x7ac13c8631089a 0x51c1aa82f900b6) (w 0x1a6452c8a3d0c66 0x1dc27e80f70fd2 0x1ec0ff80810a66 0x22431581bf006a)) (q (w 0x23c07d86130586 0x10c20680730506 0x2dc03b405b8226 0x35c156823f0dc2) (w 0x1e143f48a91147a 0x44633c80768103 0x9e603d8275891e 0x29457e8bb30261)))))))) (q (q (q (q (q (q (w 0x2dc0c780790956 0x16d411f805102de 0x2043be876303e2 0x1cc14181fd0586) (w 0x1ec089817f04e2 0x814032803503fe 0x23c032803504f2 0x9c4132817f00b6)) (q (w 0x18aa02dc1fd040a 0x3ca040c175046a 0x11c22c827706ca 0x5d4360823f00a2) (w 0x11c13681be808f 0xb0c02d85030102 0x814021826503fa 0x2041dd80f280a3))) (q (q (w 0x10c0ba86bb0a06 0x23c01a809e80b7 0x14402d8018813f 0x99416181fd040a) (w 0x1ad400780648033 0x9940fe80510032 0xf42918110801f 0x446291818e8033)) (q (w 0x16c00cc0190225 0x18ac16181fd040a 0x3e028800f04ca 0xce06080bf0065) (w 0x16fa007c00f03b5 0xdbc0c340518536 0x18466b405b86da 0x55c109805f0122)))) (q (q (q (w 0x17a060c58702b2 0x1b0434941318442 0x140c66c858682df 0x182a0c3c043006a) (w 0x19440ae42358262 0x4c19d811e82bb 0x8a411182210366 0x47e09c874b0c16)) (q (w 0x19440d9825f0025 0x4e619e811f0272 0x54c11e8cd70261 0x1f207fc15501fe) (w 0x121412541318bca 0x54e360816f072a 0x9c40bf81f11039 0xd403d848f03fe))) (q (q (w 0x5560c7826503b6 0x5540b7c5230079 0x1a4c19e81470226 0x76c0fe800f02a6) (w 0x79a0aac18f04ca 0x6b60d6860f0bea 0xcf402182c302aa 0x76c0a984650d26)) (q (w 0x6fc0fe8205001e 0x6fa0aac26500ba 0x19e40aa41e784ca 0xa0c10e820c82ab) (w 0x876138826500e6 0x123c10e85230441 0x1ec0ff807907c6 0x11440f380350836))))) (q (q (q (q (w 0x76c0a981130086 0x9940fe800f040a 0x12aa0aac18f02aa 0x1d84372879d00a2) (w 0x6b412b81f10786 0xd403d8079091e 0x9c403982830586 0x81400781530086)) (q (w 0x63c132814703fa 0x5541e4844700ca 0x1a4c19e805d03b6 0x14633c81fd001e) (w 0x2620aaccc103c1 0x5540c782a7091e 0xb0c1d183a90cf2 0x7f435a8265040a))) (q (q (w 0x4e411081ac82ab 0x2ccc548405d80ba 0x1cc141820d03e2 0x1720d6c27104ca) (w 0xb0c0d686790222 0x5fc0898043011e 0x54c0ff80510d6a 0x1ec13a81fd001e)) (q (w 0x76c10281e7006a 0xd4032405184ca 0x446247807b00bb 0x4440d6805d03fd) (w 0x76c0a98265011e 0x92c34986b502fe 0x63c0fe800f00a2 0x2c1404e41e18cf2)))) (q (q (q (w 0x2bcc06580130142 0x8e427a80cf0452 0x15042a281ff047a 0x8aa04ec1130086) (w 0xd9c037810107c6 0x4e40b4814701fe 0x54c089804301d6 0x80416d81b28143)) (q (w 0x264057805f19ae 0x123c29180a102aa 0x78404e809f00f6 0x1ad40bf8679031e) (w 0x44c028824b0d26 0x3c0fe82c302a6 0x76c021826504e2 0x14cc0c74051840a))) (q (q (w 0x99408980510112 0x8e40a480128133 0x41c034852502ba 0x44c04c84fd037e) (w 0x10c00781fd0586 0x144044820503b6 0x2bc0a3400f84ca 0x63c3f48529107a)) (q (w 0x335c02f80b704e6 0x165c24281bf00c2 0x161c0ab8159199a 0x3c0ba850304a2) (w 0x10c13881fd0586 0x144044820503b6 0x9940ed809f04ca 0x9445d98238801f)))))) (q (q (q (q (q (w 0xd403d81ff0aa6 0x8140ed81fd037e 0x3e007854104ca 0x6342c3806104bd) (w 0x5d428181870b32 0x1d9408985410fba 0x4442948533035a 0x1cc14181fd0586)) (q (w 0x224047804304e2 0x6fc01a800f03e2 0x99410281db00a2 0x5d4060825080c3) (w 0x13f405b80350086 0x2a3407b87e880d3 0x18403b80690226 0x6fc0f8803500f6))) (q (q (w 0xb0c007825700e2 0xa0c07d820503fa 0x76c206827100e6 0x3e13280510112) (w 0x14404485250225 0x99400780e7007a 0xecc13b83aa80c3 0x1840ba86bb0122)) (q (w 0x76c10281fd0586 0x186132800f01ce 0x18401e82370111 0x144132800f01ce) (w 0x18f408f8066801f 0x146319808f00e2 0xf1a030c2290479 0x7c061409187aa)))) (q (q (q (w 0x1d942f382830232 0x1fdc5a987eb028e 0x17dc04780e700e2 0x17f402a85fe8133) (w 0x1562fb825701f6 0x46204ec35d0269 0x5844a7409f8bce 0xd6c48140a1930e)) (q (w 0x6c03240c1930e 0x33e172808c8197 0x40c18840f780ca 0x246111809081ff) (w 0x25ea088c0cf0185 0x24b208fc90303c6 0x16940bb4135806a 0x52650281da8273))) (q (q (w 0x76a0aaca410231 0x19641c44157819e 0xb432641698562 0x42c0818208805b) (w 0x884111833f00be 0x8fc11a405f847a 0x4c08482388217 0x61e329865102ff)) (q (w 0x17e0c3819d00bd 0x19440c382330025 0x40c26141878ca6 0x67408580130682) (w 0x17c0c382330462 0x62c08a86ce80bf 0x284c4e78a2b0626 0x149c02b8022822b))))) (q (q (q (q (w 0x1dec3ac873b0956 0x61e2d285a70922 0x168c0fd80cf11d5 0x25ec49f821b11a2) (w 0x7320c6ca7d0bc6 0x39c0478bd1019e 0xa0c088418f8232 0x63a088c48f0eca)) (q (w 0x179c08c81110fd6 0x1dc0f8807b00e6 0x1940c680d7011e 0x63e33d867903b6) (w 0x34c12e81ab062d 0xa1c265871318aa 0x17ec1e5856b06ca 0x19402583fd09da))) (q (q (w 0x682069c1db031e 0x4ea046c2c3011a 0x63403241ab819e 0x2a842478ac0831b) (w 0x7c403d8073028e 0x634071807700e2 0x76c33c867b0072 0x34e0ed805d01a6)) (q (w 0x17c01683630141 0x2ed2050c5f70b82 0x62c050418d811a 0x284c231806500be) (w 0x135c34087c50f06 0x17c03240a1929e 0x284c050818b83ca 0x19ec06f86810f8a)))) (q (q (w 0x24fc4a78bd909ae 0x33942f180d30cf2 0x6b6520804a8143 0x6ce0338161039a) (w 0x5520f0c0cf0231 0x5da0aac1c5024a 0x16dc0618a970512 0x444520866f0b4a)) (q (w 0x1d040aa804b0bce 0x1fac39f867b00e6 0x19c02f85530366 0x76c319863d0c82) (w 0x23c07180fb01a6 0x28403b807b091e 0x1b38cf2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4686035996356653801525),(1,229256563482677),(2,126038338654803130382508082),(4,30830375736082308503060484),(5,9445881506802324406455),(6,977387229528465495),(7,12215287865),(8,1148557008704299201),(9,13825851550),(10,1039908021006723185111680327684),(11,1148556459149582519),(12,140204712919160),(13,1148557008972865761),(14,963886881375461440),(15,1040437629345521833),(16,2064508),(17,25692477869176789232009237),(18,38388006751547119590752260),(19,11953868503918762827842),(20,117655261159519),(21,3136257270044453732370),(22,33854018603831621241389086),(23,8518926508086559967733601773461508),(24,77078319217918678413066409),(25,297131906443057227474093228055),(26,15503909065),(27,110513872085113),(28,2080894),(29,110513872085161),(30,2089050),(31,1153061707440644271),(32,3813849395534700036205296175829909152198787076),(34,12886352043),(35,42041642879673858437818161611480047752),(36,4686017983607814455351),(37,168),(38,37782916629923850497703956),(39,1842014031989407748),(40,71333744642718530555207770),(41,11363464596172608692259),(42,60150000970799032473778193407108415506),(43,792374714829109685930913316909),(44,1387163115082678325),(45,34897276695314462112668396390503963494236383576068),(46,1761481),(47,9335110974218159218778),(48,129207516127322),(49,591805161845449396496268337288),(50,230),(51,15436021862),(52,4685793755843930643948049813373097),(53,93695551342177711003418671),(54,1040453574143205559),(55,13557252186),(56,128651384258671),(57,12080578612),(59,14228062292),(60,123159665344601),(61,14362280022),(62,13422755912),(63,777511577262194832877031866391),(64,8744810656960687382697),(65,53337524913571565908830741389195542581),(66,115465033918149040544563231),(67,963886876610920537),(68,16912449656),(69,1270064574820999191),(70,8523301091143372898361),(71,983152),(72,8671010163268890681434),(73,304924906006038552103991813045833863741502),(75,1039908021006470981883347247108),(76,345765270164853959781201255097961621897269),(77,7221340036690064667120945852858404),(78,1765453939245310007),(79,11275272305),(80,628950012817062513999277449337),(81,11363739320697680707629),(85,1878059873988960291),(86,102266796179507),(87,8670816494188510814298),(88,106664775925909),(89,7859245331036335579292),(90,948298644231120665320956059701),(91,959377234501902493),(92,8265145766499529048200),(96,1144016567450214463),(97,12214796342),(98,9298230999067840282821),(99,93701122830914401585725462),(100,106664910143639),(101,140204713009377),(103,1040442027727577257),(104,264946674236677399775751061508),(105,1144053409278337216),(106,123159664525407),(107,15704457322),(108,8265100722256381141161),(109,1008928926440472734),(110,15237582628563058335823),(111,105565196853305),(112,1747438439814627332),(113,12885884992),(114,63478344428853673645614443581560569860),(115,17046683768),(116,1148557008704381118),(117,1058472919515340958),(118,186922815889413),(119,1135023667215556672),(120,1769956437951479812),(121,633893310161425334969497288840),(122,8301940162808614486164),(123,110513804992681),(124,242663753787876050948525039647),(125,983045),(127,855787295844048986),(128,4685909891720541683774),(129,102814874558554),(130,1148547663124029642),(131,8523265057948710543496),(132,102815008776282),(133,9335124487212507562074),(134,92367097372725),(135,13355929156956256428111),(136,69955309012509571815035133823155871797),(137,15033368672),(138,562167573939988279667090927112294842564642),(139,1823999633479925764),(140,11275272232),(141,141304291885248),(142,11806208975238511067165),(143,15238064549458992578613),(144,213860246470686),(146,105556941905961),(147,215427258796989490610053750803),(148,492747146377226122766315231592340886093828),(149,9371986444118107267273),(150,12080586804),(151,217708537167902),(152,13422755953),(154,127008022331464),(155,1297089471455658007),(156,252569690625533658360627478532),(157,1490998),(159,215509513912350),(160,140203236532417),(161,93094372479804847201681428),(163,12483231802),(164,127008023158934),(165,824250549083619368),(167,123159664599129),(168,7121289991998452072608),(169,1139540463197954241),(170,8781690616160838950965),(171,127006479409321),(173,1153045214162051231),(174,1062978720179544154),(176,1720444882751512638),(177,96717644530288698027581469),(178,1787965338231652356),(179,1297089471455674396),(180,9445881510652963971259),(182,1274554980711415812),(183,17113555029),(184,1013420429225042077),(185,1144016572014461048),(187,252559716987521837669936152580),(188,13872496532316513378359),(191,999912379524694106),(192,63473212974266748416618197523143835652),(195,560801791728071603192967489940465954234418),(196,8523409194030191943830),(197,945862663243104282690739617879),(198,7626758000026784671625455371739221),(199,1144053409278247104),(200,11602063207600238939656054842372175021823379079172),(201,69822948220969),(203,15503843531),(204,23576857594774246886965252),(206,1139541563380555949),(208,105565330997305),(209,9445881497456609804470),(210,216060678782980),(211,1751946989861617668),(213,1040442027727462454),(214,15973802167),(215,963211045193030827897044484118),(217,628950012817062513999277449327),(218,10847144907794660253730),(219,131405465510039),(220,1148557008704356545),(221,127007419015351),(222,1736788),(223,1884280),(226,105565330546741),(227,864790092891226173),(229,213861655527428),(230,1144019870683168831),(231,927846539149631608),(232,945824577541351404649922805790),(233,140754603040999),(234,1638512),(235,1896081969482571831),(236,1376369),(237,200),(238,210015244501039),(239,13422764144),(240,8523301091144312487976),(242,1720444884026613847),(247,227054654545955),(248,15704457315),(249,1711506404919828540),(252,1751948089373245444),(253,4464553466435654311989),(255,123159664590943),(257,15436030064),(261,38387859308217061452742711),(263,117661972242521),(264,1148557009174143159),(265,8302034749398321799328),(266,571693153740221285492516491000180677976068),(267,1474612),(268,8707921675710759395486),(271,9408979012005607694513),(272,129206375243866),(273,129206240960602),(274,122609976328282),(275,572019282264277054),(276,129206509461594),(278,123710025162842),(279,100066832949305),(281,123710024704090),(284,14899429466),(287,139104127639708),(288,1071985916615409820),(291,927853687049044059),(292,1855551773201621045),(294,29621708116834920140546068),(296,1013420430030348438),(297,12953493673),(298,4746613741813070789366387751452710),(299,15704457325),(300,1638521),(301,762640887598841737609629622325),(304,77078319213354046896644147),(305,909833789907419226),(307,1071985916682657962),(308,111063225049178),(311,131407411994782),(320,1040455223477985478),(324,11363577186163292930067),(329,846776247359185044),(341,116555749531739),(344,140201558532283),(346,76773873942032803559751850),(350,1720444884227645487),(351,38387010757986372681130037),(365,129758144356522),(366,29621708125842119395303462),(369,122060220735647),(377,127008022913193),(382,1711436585461358651),(383,948299853193923863182257569851),(387,10847144936932121051175),(393,1720444884227727407),(394,140202833862830),(399,1076483471210889374),(400,38387564218863626937344022),(409,208915598319661),(411,1720444882482896927),(413,112163139592379),(417,4686017990756787740728),(418,7896044199604805869626),(423,14093884479500391555131),(424,14228742341),(448,9445746381771073052848),(452,1153061708313141435),(455,16980066362),(460,8523224523902394065032),(464,11437274093764252966950),(471,1148547113099731137),(472,4686036005156035239995),(479,128451984265228652957433923),(486,1720444884227907663),(489,1153061708313141463),(495,7969948313477736579208),(499,103367843446410118131474505),(508,123153691836507),(520,12617996333166656446483),(521,1040432681274646694),(561,12618072894360322195535),(574,767580859659038056000489144342),(605,1040445326933655747),(609,103366643802266),(647,129208119845033),(734,242662847204281874212022796308),(762,102266125508775),(765,1040455223880638665),(786,208915598368813),(836,1711436585125814331),(871,11437553318590417379366),(880,12618144956902162472982),(881,1711436585461309493),(883,3547457),(888,9445872482560438034601),(899,233103042428978),(907,122608164495519),(916,3252519),(926,3416373),(927,3449141),(928,231452701007907),(932,3449143),(935,3383611),(936,3416379),(944,227055728476210),(945,229254751731762),(946,231453774987314),(947,235302065684530),(949,1878059874593202226),(956,3514715),(958,3416405),(961,3383639),(963,3449175),(972,3514721),(976,3449189),(979,3416427),(981,3481963),(996,3449209),(1011,1135037963753324746),(1019,14093884491596361900119),(1022,11363487116369903132708),(1024,11363757335096324431908),(1026,11437553315291949621286),(1034,1148549312122708151),(1038,4685914399168258334775),(1056,15704498285),(1064,114857324944414977893548158),(1080,1144019865985081399),(1082,4612172442925231693850),(1235,15033376864),(1248,1711436585125814325),(1249,1711436585461358645),(1255,3383607),(1274,4612231013361833705528),(1278,1630365194897940522),(1279,1071985917487964323),(1284,38387453335714659312222246),(1289,3383679),(1291,4464553466435654320178),(1293,14094370921041806483550),(1294,3416445),(1300,209463542431794),(1301,210015244378174),(1304,1040453574143320214),(1312,130857387352233),(1313,869297544769233046),(1318,1720444882952658999),(1321,4686036004055584063548),(1324,14093884482798926389303),(1341,869297544769233062),(1342,14362288214),(1343,11363739320698083385380),(1346,11437274093764252966934),(1354,29622150964808873643917362),(1360,1720444884026400827),(1362,1040453574143418569),(1367,11363464597822077575204),(1377,8633941019887496151101),(1383,1720444882482815007),(1388,1040437629546848425),(1389,1040435979876753577),(1408,1376377),(1410,1062978717293699247),(1418,11437481256048577101871),(1425,14228070484),(1437,102266796671027),(1438,4686036004055584088123),(1439,1878054926186668085),(1446,115463853326510728799469615),(1451,127006546518185),(1456,71938207566063035659657382),(1462,14093884491596361588791),(1484,127008023060663),(1500,11363640236558076231700),(1501,115463853326510728799469599),(1504,16912449657),(1512,1720444884228071486),(1516,117661972168787),(1523,17046683769),(1524,16913350765),(1528,208922913775676),(1530,12483239994),(1535,932350688801276086),(1536,11584848046354197815322),(1586,138553499222128),(1588,1144019870683103295),(1594,14094366420192233250910),(1619,208915598417965),(1624,96718529974004236287385648),(1638,1153045214564786335),(1646,96718234826095758131191840),(1650,12885893184),(1660,239462111712264469002336358348481760792121526676840466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475277 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x7820c5c18b01a5 0x4e2092c1c5024a 0xe842f382bf017e 0x3ec0e680c3150a) (w 0x61a09cc48f01c6 0x16d40e682a10952 0x444067866f0b6e 0x76c02f81250096)) (q (w 0x19e403b80e301a6 0x1fac39f8a1300e6 0x1ec0d9867b0316 0x2d3202fc0650142) (w 0x7443e2828b139e 0x240c060868111d6 0x178c26b808d1482 0x19e419b81bd0096))) (q (q (w 0x170431985f703b6 0x178c0c6408d81a6 0x1fac3e481bd0096 0x76c33c808d0143) (w 0x3394032805f14fa 0x2845508bf4811b 0x339433c806514fa 0x23602f81db011a)) (q (w 0x11f4050c5a50065 0x51c4e781ef0ec2 0x5ca0c3c0c3015a 0x62e0338a410cf6) (w 0x19a41cf811d02cd 0x16140c581870eb2 0x18cc33c8077091e 0x1c840a3835b0c7a)))) (q (q (q (w 0x18fc07183370242 0x8ba0b3c08f0c82 0x19ec039418782e2 0x18cc0b3815582aa) (w 0x59e047863d00ce 0x1d9423e85a70141 0x6b43a480ad0186 0x1ec33c8077091e)) (q (w 0x19c0b387eb02aa 0x18cc31e863f0c82 0x23403d808f00be 0x337408e81368143) (w 0x179c0bb411d84d6 0x2fc0d28723023a 0x11f40c185a10b4a 0x2b40618a090eca))) (q (q (w 0x1fac3a4835b01f6 0x51c55087f10dce 0x3dc025411d81c6 0x76c2c2811d026f) (w 0x1ec33c8077091e 0x234047805f0142 0x7ac0cf85f4823b 0x18a022c04503d2)) (q (w 0x183c1a8841d05b6 0x8fc03380450c1a 0x61c28180430b42 0x2b4007822f0eca) (w 0x18e16180e30cf2 0x1940aac1c30825 0x47416180630096 0x123c0508aa10fd6))))) (q (q (q (q (w 0x38c03b807b028e 0x76c33c805f011a 0xa0202fc03901a6 0x18e276806507fa) (w 0x692046c3fd0ba1 0x18c02f40a18512 0x8cc11c405f83b6 0x90c65840d38212)) (q (w 0x178c01a81d4823b 0x6820bbc18f02cf 0x60e34082591732 0x1a6a0bbc17700c9) (w 0x2e6403e4187839a 0x1ec03881870bca 0x23c01c80d70fee 0x62e0bb805f0226))) (q (q (w 0x1d8c04a81850011 0x7fc2478321096a 0x44c07d807900f6 0x17f42ff803500ee) (w 0x1fac3f487870f4e 0x7c42f2807d0316 0x1c412b8679011e 0x17c01c817701ae)) (q (w 0x269a004c0650b82 0x31a434e409580be 0x17c01c80d5035a 0x19ec46841778c66) (w 0x61647580390d9e 0x6140d4808d03bd 0x60c3e289cf0c66 0x19e404a893f09c2)))) (q (q (q (w 0x2363198177035a 0x5de01c80d50d31 0x17a42a08a311259 0x31a4063869f0176) (w 0x62e5cc81da830b 0x19ec3e289cf030a 0xe404681770306 0x19e449f84e100be)) (q (w 0x6ac025408d812a 0x1fac3e4817904b2 0x25433c893f011a 0x2560768812811b) (w 0x892046c5e30119 0xd0408182390986 0x3392076c19d0216 0xe6a046c065011a))) (q (q (w 0x51c18d80830cd2 0x7fc2a2869701da 0x23c31f86330226 0x1cfc10a408380e6) (w 0x24076814704b6 0x17c08980e301f6 0x19e40468077011e 0x5e634e803882ef)) (q (w 0x674085834101fd 0x44c291807681ff 0x51c29180fe8307 0x38c0bc835506b6) (w 0x18cc33c80770226 0x24046805f0072 0x2404680e30106 0x3a0bcc05f0072)))))) (q (q (q (q (q (w 0x52a0c2c067035a 0xf8c09c85d10bce 0x1ec24781010e82 0x24a080c74900ce) (w 0x17c01c817701da 0x23403980090bee 0x23c08981010a46 0x19c039867900ee)) (q (w 0x4e602f8039011a 0xd6c0a3818301fd 0x5e43f5813906aa 0x190433d81850106) (w 0xe4319863d0c7e 0x23c02f80e30012 0x5ca041c08d0cf2 0x1b40a3413985e6))) (q (q (w 0x150407181cd06b6 0x17c046803903fe 0x20c01c869b00db 0xc5c304806e8297) (w 0xe40a5869880df 0x29c67c40838106 0x50c02b829d0606 0x4e4142831b1802)) (q (w 0x6140768163028e 0x1dc07180090bee 0x19ec03985c10cf2 0x1fa43a887eb0e7e) (w 0x1b404187f10dce 0x44c01c854503fe 0x4c2036c05f011a 0x9bc03640a785c6)))) (q (q (q (w 0x17c2a081ff014e 0x1b60468009011e 0x51c0ce80af0215 0xe7c18c831b02be) (w 0xe4080826b0736 0x1cc047811301c6 0x20c3f886e70fd6 0x19ec2e0818500da)) (q (w 0x24046867900ee 0x3fc0a340af80be 0xe4057835506b6 0x2be004808d01c6) (w 0xa0c15f80570081 0x1cc07d80c3001e 0x4240e7806e8083 0x5b202bc26f0ca2))) (q (q (w 0x2cfc208808b0b4a 0x10402b81471802 0x123c3a8807301f6 0x51a020c26f0266) (w 0x1040e6835b00ae 0x1b842988741015e 0x1e403d8535091e 0x44c07180090072)) (q (w 0x1cc33c807700be 0x1cfc3f4808d0cf6 0x1b9c3f587870e92 0x10603680830fe2) (w 0x51c1ad825b0125 0xe603980e30072 0x194c1378225014d 0x17dc020803901da))))) (q (q (q (q (w 0x19ec047805f0012 0x20c3f5873f011a 0x17c089852300da 0x194046867900ee) (w 0xe62f181a08013 0x106108881501d1 0x83a02bc71701b5 0x104032405f8cf2)) (q (w 0x1b60c481da8083 0x1be359816901d1 0xf7a03cc6791645 0x3441db83bf07c6) (w 0x8c28180430056 0x149c53f80a300a6 0x1c1c0ea88b50a56 0x1cec09385bd05ba))) (q (q (w 0x47c4a785a30bd6 0x1244411897b11d6 0xf459d85e30636 0x19e467280df042e) (w 0xe3c33d80e906aa 0x2403c801b00de 0xf4c0db806c8037 0x1acc00d802b8ad2)) (q (w 0x2403780e917fe 0xe4202fc05f0037 0x134402f803f02b6 0x1acc074806f0036) (w 0x2402080650012 0x2c5423181988037 0x2abc02980550336 0x1cec3d580a90a4e)))) (q (q (q (w 0x3e412687470f0a 0x49c3b187610e0e 0x124407d807b04aa 0x35c0f880c30506) (w 0x51c18d802b028e 0x3a403781a306aa 0x1dc07186b3042e 0x3c004803d0cf2)) (q (w 0x1ff2015c01b0cf6 0x34201fc19b0652 0x51415785150362 0x48404e813d017a) (w 0xfc07080f1035e 0x1ac2958527021e 0x1d1c39d87790f56 0x143b087670e0e))) (q (q (w 0x38c07d802b00ce 0x3c33c80770922 0x19ec10b80c30506 0x6c06b81f104ae) (w 0x932002c009007a 0x51c18d84910952 0x2410b803d00de 0x3c33c807701c6)) (q (w 0x7c400281bf0cf6 0x10400480cb0036 0x8c5dc40058012 0xf429189688037) (w 0x193c0d640238bc6 0x2400280228057 0x24002801900f2 0x260ed8037000b))))))) (q (q (q (q (q (q (w 0x16f4052817501e9 0x662f585a3116a 0x1a4c18880fd047d 0x8e002833d06ea) (w 0x3ac12881591999 0xa0c00c897b0096 0x24fc4758bd911a2 0x3c33c80050d82)) (q (w 0x262f181db0012 0x240028b571601 0x94c45a400980ca 0x18c0ed40198bd6) (w 0x64c1838804807f 0x2601f80088083 0x14e49f84e30269 0x178c33c8055810e))) (q (q (w 0x202004c0650012 0xbc40218153008e 0x82c4814047800a 0x4a02fc8eb01aa) (w 0x1bc401182690452 0x8e0028691047e 0x9a411c822900ad 0x15e002833d0206)) (q (w 0x42a030c06102fd 0x1c5c18f8057033a 0x8c5828061044a 0x962011c005067a) (w 0x19e41554037806e 0x12a02bc00912d2 0x178c00480570046 0x19e01a81da80af)))) (q (q (q (w 0x285c4a7806b8406 0x23441418679127e 0x25ec2d188eb001e 0x178c00c85e300ae) (w 0x53c02f4019800a 0x64004800f00d6 0x2600280370bc6 0x1940048b570009)) (q (w 0xec02540098096 0x260048be68033 0xde00286b503a5 0x76c021800d0171) (w 0x125c2d18a9507c6 0x53c014894f12f6 0x440dc803712d2 0xa0c002803d0282))) (q (q (w 0x2410b85e311d6 0xdf4005400d80ca 0x2e00286b505be 0xdf4005821f0701) (w 0x1400486b5001a 0x1f2004c67b0096 0x2e04785e500ba 0x140c023400d8012)) (q (w 0x460028b5703b6 0x29640a385230045 0x44c03d87870fd6 0xa6006800900ee) (w 0x1c74020824500fd 0x1d440b28727100a 0x169c2d281a50e92 0xd9c40e87eb0fd2))))) (q (q (q (q (w 0x148c011814714b2 0xec039800f0506 0x123c01486e1017e 0x1ec07d800500ee) (w 0x340ff81130b82 0x2407381db0186 0x8e33c8011006e 0x1a5404c803b00e5)) (q (w 0xa603b848f0226 0x1dc014816f01cd 0x7fc089807b000a 0x7c433c8009001a) (w 0x440ed802301ae 0x1940028b570012 0x8b42fd40058096 0x284c04281908013))) (q (q (w 0x3634087c50f06 0x46002828504c1 0x169c2d2853b0035 0x145e0401b8cde) (w 0x178c00f89028047 0x1f1c01180030096 0x7ec4a740298d02 0xccc09d85e30036)) (q (w 0x1cf450e80290046 0x8200dc6810f8e 0x18c00d4021800a 0x8e107801b842e) (w 0x6c01185e300a5 0x3c5ab810c8037 0x76c10b801b0047 0x75c00a401b80ca)))) (q (q (q (w 0x33c01a88eb010e 0x178c48c8823130e 0x85c010804b03b6 0x14a401040158036) (w 0x6f40328015007a 0x542f18c64802b 0x14ec0784015800a 0x16dc144401b8666)) (q (w 0x123c14187630396 0x2400f807b0186 0x14a40a380e301c2 0x14f419989c30a76) (w 0x3ec50e873d0006 0x4fa014c0050112 0x30c56783cd057a 0x51c004801f00f6))) (q (q (w 0x1b8c294801b01c6 0x22407d853d1386 0x14a4044401b800a 0x16dc0504037800a) (w 0x2eec15e8765027e 0xf345ab80c30506 0xdc004807b091e 0x1f7439f874701f6)) (q (w 0x76c01487e90036 0x45201bc08f0096 0x1d0406780c3039a 0x39c2e0808f0922) (w 0x164088404181c6 0x71c020800900f6 0x1f743eb873f006e 0x22401487e90036)))))) (q (q (q (q (q (w 0x12c073807700e6 0x5404785e703b6 0x443b0401b800a 0x14a401e401183e2) (w 0x5404480770036 0x2d5c092401b800a 0x54039804b03b6 0x44a00dc01b001e)) (q (w 0x22400d80770a66 0x540df8005002a 0xf9c127802c802b 0x125c0b081e5010a) (w 0x6e3c18a1309ba 0x1a2014c0051309 0x253c00d892d05e2 0x253c3b585c1002a))) (q (q (w 0xa0c03187c50f8e 0x240c0ed801f0276 0x12c1fc87c70006 0x2b6a00dc029025a) (w 0x25c1aa8c6905ca 0x1f2400d88231232 0x6e014804b025a 0x41c06680b30025)) (q (w 0x2dc128804300d2 0x4e0ed801505e2 0x12c0098067029d 0xafa01bc01b0d02) (w 0x31a44758a530b66 0x253c24b8553019e 0x76c01f8919065a 0xdc014804b025a)))) (q (q (q (w 0xd42928926806f 0x1a042f48037029e 0x6e4c380290036 0x16dc14a81f90ec5) (w 0x88c3084037832a 0x7c02d88ea807f 0xccc29b89030d3a 0xc50987990a72)) (q (w 0x1f1c3e287cf143a 0xe5c06a814f0d02 0xa403389691046 0x106025812d0026) (w 0x33c63a84b3018d 0x1f743eb87491426 0x12c5f48bf113ea 0x4b40208919065a))) (q (q (w 0x11e002894f130a 0x1d6c19b811d0059 0xc05a8aa11456 0x144c289030182) (w 0xb606980ea8007 0x253c02385f70006 0x12c09685c10012 0xe00d80411232)) (q (w 0x26069815d0431 0x23aa001c00303b5 0xd0c31980491482 0x2464196812b129e) (w 0x76c0028969130a 0x10400a812d0006 0xe2f189870096 0x5341fb8213048d))))) (q (q (q (q (w 0x65c01885c9062a 0xebc327850f01d6 0xf43098841020a 0x15a4552401b800a) (w 0x240c08f82488083 0xa0c51489c0808f 0x5c0a088eb1232 0x144bd85a3008e)) (q (w 0x84c12387e6802f 0xc5403a814d07ee 0x143c07580310b92 0x125c00b83af0c9e) (w 0x76c00d8041129e 0xc10b803d002a 0xfe4002804b0052 0xe001803d0052))) (q (q (w 0x14075838b0061 0x1942f18002802f 0x6e00286308007 0x46a014c0050111) (w 0x144284031800a 0x11e0028be88083 0x3ba024c00518c9 0x140624053800a)) (q (w 0x1600281f280af 0x194c1b9820716c1 0xc00540598382 0x30c1aa8ad88017) (w 0xa4191800114a6 0x24430382628003 0x146319826700a2 0x14202dc5250051)))) (q (q (q (w 0x1a7434c8a1b06aa 0x8a44ff826280a3 0x18438b80db04de 0x1fa450e868f0632) (w 0x16402d809100a2 0x187c0ff80e70226 0x1460df8029011e 0x3843b480370135)) (q (w 0x28740028333009e 0x14e43f484990f42 0x1fdc04c802f0a6e 0x30c02880d703e2) (w 0x17940008147003e 0x6fc02581db0c3e 0x2c0ff807b011e 0xa407d80150946))) (q (q (w 0xc073811300e6 0x30c3198a408003 0x4ac0ff8a4d0d32 0x6fc073801503b6) (w 0x1f5c50985e70232 0x1cc014808f1386 0x6001800101c6 0xf4001805b0225)) (q (w 0xdac34e40058002 0x8c032402f8ab6 0x6d2011c2170006 0x8c0df403782f6) (w 0x764000801300a3 0x12000c023011e 0x600080650282 0x3c04780d9013d)))))))) (q (q (q (q (q (q (w 0x76c01180150002 0x45ab800e8027 0x10b425d405980a2 0xcec0e480c907ae) (w 0x5440dd8a7b1486 0x8c0ba805902e6 0x3c02880130586 0x1440a080150002)) (q (w 0x37c00140018026 0x62c03240038002 0x1940a48014801f 0x25c3a48a850176) (w 0xa400780c3039a 0xc071807301f6 0x3da009c6950002 0xdc40040238002))) (q (q (w 0x1ca401180c3004a 0xcdc1e68313025e 0x1f743eb873f1426 0x76c2f389c30096) (w 0x3ec01480650b82 0x23c00080e300e6 0x4e001801300f6 0x1ec24b802b0021)) (q (w 0x4c073803d001e 0xa44e187d700ca 0xc071808f00e6 0x163c25740238002) (w 0x16dc2888764804b 0x4c073803d10ea 0x1cfc400861f0506 0x1cc04789c30fba)))) (q (q (q (w 0x8c061800101c6 0xca015c0030052 0xe6c542845304d6 0x9435783550562) (w 0x5c02b85a50712 0x125c00887650c9e 0xac0a3800b00f6 0x1d243738801032a)) (q (w 0x1f5c3f180a50e7e 0x270c02681190fba 0x54002861f0bce 0xa400081c701c6) (w 0x4c073803d011e 0x8c061828300ca 0x76a002c00300e6 0xc0398005024a))) (q (q (w 0x19f4000c00100ca 0x1604a880e8007 0xcdc65380dd0301 0x284c47988f711f2) (w 0x77432481288017 0x2434017848f0322 0x2c3448325121e 0x1f1450987a7143a)) (q (w 0x1a043e3877d000a 0x24d2005c9f50246 0x14a44a288f7069e 0xd1447b401180a6) (w 0x5600c80008027 0x55200bc61f0091 0x4a00cc00105b2 0x4da009c01d0d12))))) (q (q (q (q (w 0x5ac137401d802a 0xbb402280f30c1a 0x5c00085030086 0x7400a803100ca) (w 0x5e309805d0006 0x339200ec20f0d01 0x1f1c50e8bf50d12 0xc02e8015003a)) (q (w 0x8c00b804a8047 0x440058ac2802f 0x284c0208bf10026 0x743e387c5143a) (w 0x5c420805d0006 0x14a40de400b802a 0x2c01e80030023 0x123c006400b83b6))) (q (q (w 0x2e0058020801b 0x4e02582530001 0xe4009815700c9 0x2e025800b0026) (w 0x200ac2ed0001 0x5c400040178732 0x9601d80008047 0x2014c0b10001)) (q (w 0x33c12c40018526 0x122015c0650026 0x192019c0030bc6 0x24023403782ce) (w 0x90c00640098c26 0x154197839f0d36 0x261c48c8871129e 0x1b9c3e28a130276)))) (q (q (q (w 0x1a3c3be80050fa2 0x3cc0af81bd0a7a 0x743e38a1d0012 0xac28180030072) (w 0xf40188033006e 0x540ed80430026 0x12c2f180650016 0x1601080030022)) (q (w 0x14047400981f6 0x2c30f80208017 0xa4000801a801b 0x90430680170442) (w 0x540118611007e 0x1d3c18181ed0086 0x2cf43eb863303fe 0x2b417e831d0762))) (q (q (w 0x6401a800d028e 0x14032802501c6 0x44a000c00b0042 0x140328533005a) (w 0x1400180770042 0x39c01281cd0002 0x76c03280050032 0xc29480768003)) (q (w 0x1401080010023 0x4008803c8003 0x60258021000a 0x56000800501ad) (w 0x1d943d583010bfd 0x2f4407287dd0fbe 0x123c17f83cd005e 0x34073807100f6)))))) (q (q (q (w 0x2c0108009002a 0x1dc0078001000a 0x140a381f10006 0x7c04f400f8002) (w 0x2c0028065001e 0x1794067807c801f 0x2c0328005001e 0xc03b400f8096)) (q (w 0xc9c07081f5034e 0x10fc5f8862513fa 0xbfc1138a1d0f4e 0x1c45b683670fd2) (w 0x7c400780c301ce 0x240058005002a 0x9a001c0010042 0x5f42df85e5094a))) (q (q (w 0x8ec0fb80070156 0x13c15a87350ed2 0xc6419881ed022e 0x1e9c6538bf113fa) (w 0x1fa421f87a1143a 0x7340c382270fd6 0xc0a3801301c6 0x30c073807103e2)) (w 0x54006800b001e 0x1400080210012 0x840028011007a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  intro h46 h50 h52 h58 h59 h61 h64 h76 h114 h120 h122 h123 h125
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u12 := (R u76 Z527 76)
  have u110 := (R u46 Z2329 46)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475277 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3908,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1039,Z1784,(R Z2724 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3992,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1214 u120 120),Z2038,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z613,Z4085,Z613,Z613⟩,Z1439,Z2266,Z3386⟩,⟨⟨(R u1 Z806 1),Z4161,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1570,Z2432,Z3713⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3930,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1074 6),(R Z1851 u116 116),Z2767⟩,⟨⟨(R u65 Z405 65),Z4033,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1293 u58 58),Z2086,Z3246⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4102,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1487,(R (R Z2328 u105 105) u125 125),Z3469⟩,⟨Z892,(R Z1613 u64 64),(R u57 (R u50 Z2490 50) 57),Z3778⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3952,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u7 Z1118 7),(R u46 (R u6 Z1920 6) 46),Z2815⟩,⟨⟨Z493,Z4050,Z493,Z493⟩,(R (R Z1374 u89 89) u123 123),Z2201,Z3306⟩,⟨⟨(R u7 Z701 7),Z4120,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1517,Z2382,Z3568⟩,⟨Z931,(R u65 Z1670 65),Z2594,Z3841⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3971 u120 120),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1155 71),(R u7 Z1977 7),(R Z2855 u120 120)⟩,⟨⟨(R u76 Z563 76),Z4067,(R u76 Z563 76),(R u76 Z563 76)⟩,(R u76 Z1407 76),Z2235,Z3333⟩,⟨⟨Z749,Z4138,Z749,Z749⟩,Z1541,Z2410,Z3620⟩,⟨Z998,(R Z1745 u114 114),(R u52 Z2656 52),Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3912,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1048,Z1795,Z2742⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3997,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1226 57),(R Z2060 u120 120),Z3097⟩,⟨⟨Z622,Z4089,Z622,Z622⟩,(R Z1453 u61 61),Z2270,Z3412⟩,⟨⟨(R u65 Z821 65),Z4165,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1575,(R u46 Z2439 46),Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3934,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1091 70),Z1869,Z2788⟩,⟨⟨Z440,Z4037,Z440,Z440⟩,(R Z1316 u89 89),(R u46 Z2130 46),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4107,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1492,(R u46 Z2335 46),Z3501⟩,⟨Z898,Z1633,(R u57 Z2499 57),Z3805⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3956,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1126 7),(R u70 Z1941 70),Z2821⟩,⟨⟨(R u76 Z503 76),Z4054,(R u76 Z503 76),(R u76 Z503 76)⟩,Z1379,(R (R Z2219 u105 105) u123 123),(R Z3314 u120 120)⟩,⟨⟨(R u71 Z714 71),Z4124,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1522,Z2388,Z3575⟩,⟨Z939,Z1693,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3860⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3975,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1168,(R u71 Z1993 71),(R u52 Z2866 52)⟩,⟨⟨(R u76 Z572 76),Z4072,(R u76 Z572 76),(R u76 Z572 76)⟩,(R u76 Z1411 76),Z2251,Z3341⟩,⟨⟨(R u76 Z771 76),(R Z4143 u120 120),(R u76 Z771 76),(R u76 Z771 76)⟩,Z1549,Z2414,Z3641⟩,⟨(R Z1002 u116 116),Z1754,(R u52 (R u50 Z2661 50) 52),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3918,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1056 u69 69),(R u52 Z1819 52),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z377 1),(R Z4007 u120 120),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1235 57),(R u57 Z2070 57),(R u122 Z3195 122)⟩,⟨⟨(R Z630 u69 69),Z4093,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1477 u89 89) u125 125),(R u46 Z2283 46),Z3422⟩,⟨Z845,Z1581,Z2469,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3938,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1099 70),Z1883,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u76 Z450 76),Z4042,(R u76 Z450 76),(R u76 Z450 76)⟩,(R Z1345 u59 59),Z2170,Z3291⟩,⟨⟨(R Z682 u110 110),Z4111,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1497,(R u46 Z2340 46),Z3519⟩,⟨Z913,Z1637,(R u57 Z2506 57),Z3825⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3960,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1139 71),(R Z1952 u110 110),Z2844⟩,⟨⟨(R u76 Z510 76),(R Z4059 u120 120),(R u76 Z510 76),(R u76 Z510 76)⟩,Z1386,Z2223,Z3319⟩,⟨⟨(R u71 Z723 71),Z4129,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1530,Z2393,Z3591⟩,⟨Z950,Z1715,(R (R Z2646 u113 113) u123 123),Z3864⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3982,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1186,(R u71 Z2000 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u76 Z577 76),Z4076,(R u76 Z577 76),(R u76 Z577 76)⟩,(R u76 Z1418 76),(R u76 Z2256 76),Z3373⟩,⟨⟨(R u76 Z778 76),Z4153,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1561,Z2419,Z3661⟩,⟨Z1013,Z1769,(R u52 Z2665 52),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1067 6),Z1847,(R u50 Z2758 50)⟩,⟨⟨(R u1 Z386 1),Z4011,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1281,(R u57 Z2078 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),(R Z4098 u120 120),(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1481,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3441⟩,⟨(R u50 Z860 50),Z1589,(R Z2484 u110 110),Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3948,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1105,Z1895,Z2809⟩,⟨⟨Z472,Z4046,Z472,Z472⟩,(R (R Z1370 u89 89) u123 123),(R Z2193 u59 59),Z3297⟩,⟨⟨(R u7 Z694 7),Z4115,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1509,(R u46 Z2345 46),Z3546⟩,⟨Z925,(R u1 Z1653 1),(R u50 Z2548 50),Z3835⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3964,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),(R u7 Z1968 7),Z2849⟩,⟨⟨(R u76 Z556 76),Z4063,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1403,Z2228,Z3325⟩,⟨⟨(R u71 Z730 71),Z4134,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1537,Z2399,Z3614⟩,⟨(R u52 Z964 52),Z1730,(R u52 (R u50 Z2651 50) 52),Z3874⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3986,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1200,Z2005,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z596,Z4080,Z596,Z596⟩,Z1423,Z2260,Z3380⟩,⟨⟨Z792,Z4157,Z792,Z792⟩,Z1565,Z2424,Z3703⟩,⟨(R Z1027 u5 5),Z1777,Z2707,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3909,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1041,Z1786,(R Z2725 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3993,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1220 57),Z2042,(R u122 Z3090 122)⟩,⟨⟨Z616,(R Z4086 u120 120),Z616,Z616⟩,(R Z1450 u61 61),(R u76 Z2267 76),Z3388⟩,⟨⟨(R u1 Z808 1),(R Z4162 u120 120),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1571,Z2433,Z3716⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3931 u120 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1076 6),Z1852,Z2768⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4034,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1294 u58 58),Z2117,Z3247⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4103,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1488,(R u46 Z2330 46),Z3470⟩,⟨(R Z895 u114 114),Z1623,(R u57 (R u50 Z2493 50) 57),Z3787⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3953,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u7 Z1120 7),(R u46 (R u6 Z1925 6) 46),Z2817⟩,⟨⟨(R Z495 u12 12),Z4051,(R Z495 u12 12),(R Z495 u12 12)⟩,Z1375,Z2203,Z3309⟩,⟨⟨(R u7 Z703 7),Z4121,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1518,Z2383,Z3570⟩,⟨Z933,(R u65 Z1673 65),Z2606,Z3854⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3972 u120 120),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1156 71),(R u7 Z1978 7),(R Z2856 u120 120)⟩,⟨⟨(R u76 Z564 76),Z4068,(R u76 Z564 76),(R u76 Z564 76)⟩,Z1408,Z2237,Z3335⟩,⟨⟨Z755,Z4139,Z755,Z755⟩,Z1543,Z2411,Z3623⟩,⟨(R Z999 u116 116),Z1746,(R u52 (R u50 Z2658 50) 52),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1051 u69 69),Z1796,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z368,Z3999,Z368,Z368⟩,(R u57 Z1229 57),(R Z2061 u120 120),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z625,Z4090,Z625,Z625⟩,(R Z1454 u61 61),Z2276,Z3413⟩,⟨⟨(R u65 Z824 65),Z4166,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1576,(R u46 Z2448 46),Z3724⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3935,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1093 70),(R Z1874 u5 5),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R Z442 u12 12),Z4038,(R Z442 u12 12),(R Z442 u12 12)⟩,Z1322,(R Z2141 u58 58),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4108,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1493,(R u46 Z2336 46),Z3505⟩,⟨Z900,Z1634,(R u57 Z2502 57),Z3806⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3957,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1127 7),(R u70 Z1944 70),Z2823⟩,⟨⟨(R u76 Z504 76),Z4055,(R u76 Z504 76),(R u76 Z504 76)⟩,Z1380,(R (R Z2220 u105 105) u123 123),(R Z3316 u120 120)⟩,⟨⟨(R u71 Z717 71),Z4126,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1523,Z2389,Z3578⟩,⟨Z942,(R u50 Z1701 50),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3861⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3976,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1172,(R u71 Z1994 71),(R Z2883 u64 64)⟩,⟨⟨(R u76 Z574 76),(R Z4073 u120 120),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1412,(R u76 Z2253 76),Z3352⟩,⟨⟨(R u76 Z772 76),Z4144,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1550,Z2415,Z3644⟩,⟨(R Z1003 u116 116),Z1757,(R u52 (R u50 Z2662 50) 52),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3919,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1060 6),Z1829,Z2753⟩,⟨⟨(R u1 Z379 1),(R Z4008 u120 120),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1269,(R u57 Z2072 57),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R u6 Z635 6),Z4094,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1478 u125 125),Z2291,Z3424⟩,⟨Z847,Z1584,Z2481,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3945,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1100 70),Z1886,Z2806⟩,⟨⟨(R u76 Z451 76),Z4043,(R u76 Z451 76),(R u76 Z451 76)⟩,(R Z1346 u59 59),Z2177,Z3293⟩,⟨⟨Z686,Z4112,Z686,Z686⟩,Z1499,(R u46 Z2341 46),Z3522⟩,⟨Z916,Z1638,(R u52 (R u50 Z2542 50) 52),Z3827⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3961,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1142 71),Z1958,Z2845⟩,⟨⟨Z516,Z4060,Z516,Z516⟩,Z1388,Z2224,Z3320⟩,⟨⟨(R u71 Z726 71),Z4130,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1533,Z2394,Z3593⟩,⟨Z951,Z1720,(R u52 (R u50 Z2648 50) 52),Z3866⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3983,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1187,(R u71 Z2002 71),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u76 Z578 76),Z4077,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1419,Z2257,Z3375⟩,⟨⟨Z781,(R Z4154 u120 120),Z781,Z781⟩,Z1562,Z2420,Z3689⟩,⟨Z1019,Z1773,(R u52 Z2666 52),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3924,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1069 6),(R Z1848 u116 116),Z2761⟩,⟨⟨Z391,Z4012,Z391,Z391⟩,Z1283,(R u57 Z2080 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4099,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1482,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3443⟩,⟨(R u50 Z863 50),(R Z1609 u64 64),(R Z2485 u110 110),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3949,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1110,(R Z1900 u69 69),Z2810⟩,⟨⟨Z474,Z4047,Z474,Z474⟩,(R (R Z1371 u89 89) u123 123),(R Z2194 u59 59),Z3300⟩,⟨⟨(R u7 Z695 7),Z4117,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1510,(R u46 Z2346 46),Z3563⟩,⟨Z926,(R u1 Z1655 1),(R u52 (R u50 Z2554 50) 52),Z3837⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3967,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),(R u7 Z1971 7),Z2850⟩,⟨⟨(R u76 Z557 76),Z4064,(R u76 Z557 76),(R u76 Z557 76)⟩,(R u76 Z1404 76),Z2229,Z3327⟩,⟨⟨(R u71 Z732 71),Z4135,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1538,Z2401,Z3615⟩,⟨Z972,(R Z1742 u114 114),(R u52 Z2652 52),Z3875⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3987,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1210,Z2016,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R Z602 u5 5),Z4081,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1428,(R u76 Z2262 76),Z3382⟩,⟨⟨(R u1 Z795 1),(R Z4158 u120 120),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1566,Z2425,Z3707⟩,⟨Z1032,Z1778,Z2713,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3910,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1043,Z1789,Z2729⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3994,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1223 57),Z2048,(R u122 Z3091 122)⟩,⟨⟨Z618,Z4087,Z618,Z618⟩,(R Z1451 u61 61),(R u76 Z2268 76),Z3390⟩,⟨⟨(R u1 Z809 1),(R Z4163 u120 120),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1572,Z2435,Z3718⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3932 u120 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1086 70),Z1860,(R u50 Z2771 50)⟩,⟨⟨Z421,Z4035,Z421,Z421⟩,(R Z1295 u58 58),(R u46 Z2122 46),Z3257⟩,⟨⟨(R u70 Z661 70),Z4104,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1490,(R u46 Z2332 46),Z3472⟩,⟨(R Z896 u114 114),Z1626,(R u57 (R u50 Z2496 50) 57),Z3801⟩⟩,⟨⟨⟨Z190,Z3954,Z190,Z190⟩,(R u7 Z1122 7),(R u70 Z1935 70),Z2818⟩,⟨⟨(R Z496 u12 12),Z4052,(R Z496 u12 12),(R Z496 u12 12)⟩,Z1376,Z2214,(R Z3311 u120 120)⟩,⟨⟨(R u7 Z704 7),Z4122,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1519,Z2385,Z3572⟩,⟨Z935,(R u65 Z1679 65),(R Z2620 u59 59),Z3858⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3973,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1158,(R u71 Z1988 71),(R Z2857 u120 120)⟩,⟨⟨(R u76 Z567 76),Z4069,(R u76 Z567 76),(R u76 Z567 76)⟩,(R u76 Z1409 76),Z2240,Z3337⟩,⟨⟨(R Z760 u12 12),Z4141,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1544,Z2412,Z3625⟩,⟨(R Z1000 u116 116),Z1748,(R u52 (R u50 Z2659 50) 52),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3916,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1053 u69 69),Z1799,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z370 1),Z4000,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1231 57),(R Z2062 u120 120),Z3158⟩,⟨⟨(R Z627 u69 69),Z4091,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1468,(R u46 Z2278 46),Z3415⟩,⟨⟨(R u65 Z830 65),Z4167,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1578,(R Z2460 u64 64),Z3739⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3936,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1095 70),Z1879,(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R Z443 u12 12),Z4039,(R Z443 u12 12),(R Z443 u12 12)⟩,Z1328,(R u122 Z2159 122),(R Z3262 u123 123)⟩,⟨⟨(R u70 Z673 70),(R Z4109 u120 120),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1494,(R u46 Z2337 46),Z3512⟩,⟨Z903,Z1635,(R u57 Z2503 57),Z3823⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3958,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1129 7),(R u70 Z1947 70),Z2829⟩,⟨⟨(R u76 Z506 76),Z4057,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1382,(R Z2221 u123 123),Z3317⟩,⟨⟨(R u71 Z720 71),Z4127,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1528,Z2390,Z3579⟩,⟨Z945,(R u50 Z1707 50),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3862⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3977,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1178,(R u71 Z1997 71),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z575 76),Z4074,(R u76 Z575 76),(R u76 Z575 76)⟩,(R u76 Z1415 76),Z2254,Z3353⟩,⟨⟨Z775,Z4145,Z775,Z775⟩,Z1552,Z2416,Z3645⟩,⟨Z1004,Z1760,(R u52 (R u50 Z2663 50) 52),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3920,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1063 6),Z1832,(R u50 Z2754 50)⟩,⟨⟨(R u1 Z382 1),Z4009,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1274,(R u57 Z2074 57),Z3211⟩,⟨⟨(R u6 Z638 6),Z4096,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1479 u89 89) u125 125),(R Z2302 u61 61),Z3425⟩,⟨(R u50 Z854 50),Z1585,(R Z2482 u110 110),Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3946,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1102 70),Z1889,Z2807⟩,⟨⟨(R u76 Z459 76),(R Z4044 u120 120),(R u76 Z459 76),(R u76 Z459 76)⟩,(R Z1347 u59 59),(R Z2191 u59 59),Z3294⟩,⟨⟨(R u7 Z688 7),Z4113,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1500,(R u46 Z2342 46),Z3524⟩,⟨Z921,Z1639,(R u52 (R u50 Z2544 50) 52),Z3830⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3962,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1144 71),(R u7 Z1965 7),Z2846⟩,⟨⟨Z519,Z4061,Z519,Z519⟩,Z1390,Z2225,Z3321⟩,⟨⟨(R u71 Z727 71),Z4131,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,Z2396,Z3596⟩,⟨Z952,Z1721,(R u52 (R u50 Z2649 50) 52),Z3868⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3984,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1191,(R u71 Z2003 71),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u76 Z579 76),Z4078,(R u76 Z579 76),(R u76 Z579 76)⟩,(R u76 Z1420 76),(R u76 Z2258 76),Z3376⟩,⟨⟨(R u76 Z784 76),Z4155,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1563,Z2421,Z3696⟩,⟨Z1022,Z1774,(R u52 Z2667 52),Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3927,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1071 6),(R Z1849 u116 116),Z2762⟩,⟨⟨(R u65 Z396 65),Z4013,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1291 u58 58),(R u57 Z2081 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4100,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1485,(R (R Z2326 u110 110) u125 125),Z3445⟩,⟨Z873,(R Z1610 u64 64),Z2486,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3950,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1113 7),(R Z1901 u69 69),Z2811⟩,⟨⟨Z486,Z4048,Z486,Z486⟩,(R (R Z1372 u89 89) u123 123),(R Z2195 u59 59),Z3302⟩,⟨⟨(R u7 Z697 7),Z4118,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1511,(R u46 Z2348 46),Z3564⟩,⟨Z928,(R u1 Z1656 1),(R u52 (R u50 Z2557 50) 52),Z3839⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3968,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),(R u7 Z1973 7),(R Z2853 u120 120)⟩,⟨⟨(R u76 Z559 76),Z4065,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1405,Z2231,Z3328⟩,⟨⟨Z735,(R Z4136 u120 120),Z735,Z735⟩,Z1539,Z2404,Z3616⟩,⟨Z978,(R Z1743 u114 114),(R u52 Z2653 52),Z3876⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3989,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1212 u120 120),Z2033,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z609,Z4082,Z609,Z609⟩,Z1429,(R u76 Z2264 76),Z3384⟩,⟨⟨(R u1 Z798 1),Z4159,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1567,Z2427,Z3708⟩,⟨Z1034,Z1780,(R Z2721 u61 61),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3911,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1045,Z1794,Z2736⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3995,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1225 57),Z2059,(R u122 Z3094 122)⟩,⟨⟨Z619,Z4088,Z619,Z619⟩,(R Z1452 u61 61),(R u76 Z2269 76),Z3403⟩,⟨⟨(R u1 Z811 1),(R Z4164 u120 120),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1573,(R u46 Z2436 46),Z3719⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3933,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1089 70),Z1866,Z2787⟩,⟨⟨Z431,Z4036,Z431,Z431⟩,(R u122 Z1315 122),(R u46 Z2124 46),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4105,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1491,(R u46 Z2334 46),Z3500⟩,⟨(R Z897 u114 114),Z1628,(R u57 (R u50 Z2497 50) 57),Z3803⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3955,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1124 7),(R u70 Z1938 70),Z2820⟩,⟨⟨(R u76 Z501 76),Z4053,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1377,(R (R Z2217 u105 105) u123 123),(R Z3312 u120 120)⟩,⟨⟨(R u7 Z706 7),Z4123,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1520,Z2387,Z3574⟩,⟨Z937,(R (R Z1687 u105 105) u113 113),Z2639,Z3859⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3974,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1163,(R u71 Z1991 71),(R u52 Z2865 52)⟩,⟨⟨(R u76 Z569 76),Z4071,(R u76 Z569 76),(R u76 Z569 76)⟩,Z1410,Z2250,Z3339⟩,⟨⟨(R Z761 u12 12),Z4142,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1547,Z2413,Z3627⟩,⟨(R Z1001 u116 116),Z1751,(R u52 (R u50 Z2660 50) 52),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3917,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1054 u69 69),(R u52 Z1805 52),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z373 1),Z4003,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1234 57),(R u57 Z2067 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4092,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1476 u89 89) u125 125),(R u46 Z2280 46),Z3417⟩,⟨(R (R Z840 u89 89) u113 113),Z1579,Z2467,Z3746⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3937,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1097 70),Z1880,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u76 Z448 76),Z4040,(R u76 Z448 76),(R u76 Z448 76)⟩,(R Z1344 u59 59),(R (R Z2165 u105 105) u110 110),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4110,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1496,(R u46 Z2339 46),Z3517⟩,⟨Z907,Z1636,(R u57 Z2505 57),Z3824⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3959,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1130 7),(R u70 Z1950 70),Z2843⟩,⟨⟨(R u76 Z507 76),Z4058,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1384,(R (R Z2222 u105 105) u123 123),Z3318⟩,⟨⟨(R u71 Z721 71),(R Z4128 u120 120),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1529,Z2392,Z3589⟩,⟨Z947,(R u50 Z1710 50),(R (R Z2645 u116 116) u123 123),Z3863⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3981,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1181,(R u71 Z1999 71),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z576 76),Z4075,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u76 Z1417 76),Z2255,Z3372⟩,⟨⟨(R u76 Z777 76),Z4146,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1553,Z2418,Z3651⟩,⟨Z1006,Z1763,(R u52 Z2664 52),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3922,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1065 6),(R Z1846 u116 116),Z2755⟩,⟨⟨(R u1 Z383 1),Z4010,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1280,(R u57 Z2076 57),Z3231⟩,⟨⟨(R u6 Z641 6),Z4097,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1480 u89 89) u125 125),Z2317,Z3427⟩,⟨Z856,Z1587,(R Z2483 u110 110),Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3947,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1103 70),Z1892,Z2808⟩,⟨⟨(R u76 Z460 76),Z4045,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1356,Z2192,Z3296⟩,⟨⟨(R u7 Z691 7),Z4114,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1508,(R u46 Z2343 46),Z3545⟩,⟨Z924,Z1640,(R u52 (R u50 Z2545 50) 52),Z3833⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3963,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1146 71),(R u7 Z1967 7),Z2847⟩,⟨⟨Z526,Z4062,Z526,Z526⟩,Z1393,Z2226,Z3323⟩,⟨⟨(R u71 Z729 71),Z4132,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1535,Z2398,Z3613⟩,⟨(R u52 Z958 52),Z1724,(R u52 (R u50 Z2650 50) 52),Z3873⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3985,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1194,(R u71 Z2004 71),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z580,Z4079,Z580,Z580⟩,(R u76 Z1421 76),(R u76 Z2259 76),Z3378⟩,⟨⟨Z789,Z4156,Z789,Z789⟩,Z1564,Z2422,Z3701⟩,⟨(R Z1025 u5 5),Z1775,Z2700,Z3901⟩⟩⟩,⟨⟨⟨⟨Z35,Z3928,Z35,Z35⟩,(R u6 Z1073 6),(R Z1850 u116 116),(R u50 Z2764 50)⟩,⟨⟨(R u65 Z399 65),Z4032,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1292 u58 58),(R u57 Z2083 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4101,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1486,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3446⟩,⟨Z882,(R Z1612 u64 64),(R Z2487 u110 110),Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3951,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1116 7),(R u46 (R u6 Z1914 6) 46),Z2814⟩,⟨⟨Z490,Z4049,Z490,Z490⟩,(R Z1373 u123 123),(R Z2196 u59 59),Z3303⟩,⟨⟨(R u7 Z700 7),(R Z4119 u120 120),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1516,(R u46 Z2351 46),Z3566⟩,⟨Z929,Z1661,(R (R u50 Z2566 50) u58 58),Z3840⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3970,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1153 71),(R u7 Z1976 7),(R Z2854 u120 120)⟩,⟨⟨(R u76 Z560 76),Z4066,(R u76 Z560 76),(R u76 Z560 76)⟩,Z1406,Z2234,Z3331⟩,⟨⟨Z739,Z4137,Z739,Z739⟩,Z1540,Z2409,Z3619⟩,⟨Z979,(R Z1744 u114 114),(R u52 Z2654 52),Z3877⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3991,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1213 u120 120),Z2034,Z3052⟩,⟨⟨Z610,Z4084,Z610,Z610⟩,Z1433,(R u76 Z2265 76),Z3385⟩,⟨⟨(R u1 Z804 1),Z4160,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1569,Z2430,Z3710⟩,⟨Z1035,Z1783,(R Z2722 u61 61),Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
