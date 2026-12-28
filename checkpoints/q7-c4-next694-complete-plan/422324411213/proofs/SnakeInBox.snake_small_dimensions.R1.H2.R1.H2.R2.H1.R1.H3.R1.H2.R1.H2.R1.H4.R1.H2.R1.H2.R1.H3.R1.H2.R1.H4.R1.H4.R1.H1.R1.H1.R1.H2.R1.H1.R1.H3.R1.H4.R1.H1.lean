import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2441140 : Store4 := (node (node (node (node (node (lf 286739) (lf 103366241058964) (lf 68725718605901) (lf 3293453)) (node (lf 12416376981) (lf 69823216705583) (lf 1153045214564843680) (lf 3162443)) (node (lf 29140078370853) (lf 128106595147913) (lf 68727060930605) (lf 3441023)) (node (lf 4094042157) (lf 5704933395) (lf 140754200363192) (lf 1966192))) (node (node (lf 1679517) (lf 101167352037526) (lf 139103322218653) (lf 3244315)) (node (lf 837756402579759250) (lf 5033746499) (lf 1612349146651181094) (lf 3277149)) (node (lf 56628540153895) (lf 5436448843) (lf 62129856897071) (lf 136350717116456)) (node (lf 4228259887) (lf 120960574849172) (lf 208915598639164) (lf 123159530176596))) (node (node (lf 10403111059) (lf 16711622837) (lf 69825364418591) (lf 3178801)) (node (lf 14832345237) (lf 112163609419970) (lf 136904835915945) (lf 3391851)) (node (lf 1035923583082487970) (lf 5436465223) (lf 140203773452495) (lf 139650057355316)) (node (lf 16040583343) (lf 14430027926) (lf 17114587327) (lf 126458467762266))) (node (node (lf 1237015) (lf 68723570860085) (lf 9371954918371161194702) (lf 3359035)) (node (lf 158331889238044) (lf 127008023060679) (lf 13355938164705535475754) (lf 3408249)) (node (lf 8560081976655523119240) (lf 8781650092566125297862) (lf 9445818464107210014928) (lf 116560715481146)) (node (lf 3691405347) (lf 52232909905995) (lf 3219847) (lf 139653412798566)))) (node (node (node (lf 1335443) (lf 31339772796967) (lf 68725987057693) (lf 3244303)) (node (lf 101165808402580) (lf 11732412989545260630046) (lf 811075) (lf 3457359)) (node (lf 95119098552483) (lf 936859236700815496) (lf 132507057873069) (lf 98967321215016)) (node (lf 7315365933) (lf 6107586627) (lf 2072763) (lf 116561655005256))) (node (node (lf 148439304618014) (lf 31339772813353) (lf 9298167940976408625308) (lf 3277089)) (node (lf 6241361947) (lf 13624713411) (lf 131407277777063) (lf 3514795)) (node (lf 10847144912193109418018) (lf 5436448837) (lf 69826438324303) (lf 102266661453876)) (node (lf 7449468971) (lf 1761367) (lf 1153060608667254972) (lf 136353669906516))) (node (node (lf 46732801122323) (lf 34638710399027) (lf 140202833862875) (lf 3195187)) (node (lf 6375596055) (lf 1630279) (lf 132506789159081) (lf 3342703)) (node (lf 31338833174565) (lf 6375989323) (lf 9372026984762365821102) (lf 116560447045686)) (node (lf 1369121227842879528) (lf 5839167561) (lf 141304358969569) (lf 138553095848026))) (node (node (lf 1252047977422446610) (lf 68723570810909) (lf 9371950412022486253726) (lf 3178813)) (node (lf 1335331) (lf 1035941177416278210) (lf 7584194667) (lf 3187075)) (node (lf 58827831877675) (lf 62128917192781) (lf 9445818463007429755056) (lf 128655343566906)) (node (lf 92484965266054652776169490) (lf 12765561280206010400794) (lf 3326211) (lf 139653681234026)))) (node (node (node (lf 17717329929) (lf 11437233557518980268054) (lf 139103322218715) (lf 3178773)) (node (lf 50029859676187) (lf 140200551833775) (lf 7181459523) (lf 3227987)) (node (lf 94569275629730) (lf 1663051) (lf 1135039063399415980) (lf 109962437656616)) (node (lf 12685025453) (lf 5704933397) (lf 1925339) (lf 126457259802696))) (node (node (lf 13825851550) (lf 101717107974313) (lf 53332690034719) (lf 3375401)) (node (lf 6241624093) (lf 5704818755) (lf 130857454854310) (lf 3457381)) (node (lf 100617059377319) (lf 7315628109) (lf 110620845065368920025317422) (lf 117659824472116)) (node (lf 11879702695) (lf 6376054855) (lf 210015244632126) (lf 123159664394326))) (node (node (lf 12147925139) (lf 34638576115739) (lf 123710025162911) (lf 3424565)) (node (lf 12819112095) (lf 56630687883331) (lf 1080992019110232232) (lf 3457393)) (node (lf 10920724715757726105608) (lf 100949364644900102929465414) (lf 1657386792661942320) (lf 126456051843126)) (node (lf 97318457409704) (lf 8120885321) (lf 141304224686305) (lf 131956428636256))) (node (node (lf 12282224791) (lf 139100905971885) (lf 6510338129) (lf 3547567)) (node (lf 6644129827) (lf 4899528773) (lf 7315742797) (lf 3416479)) (node (lf 10994736874783114616866) (lf 114912858317001) (lf 203416228479026) (lf 139650460008506)) (node (lf 29140480991253) (lf 14967070923) (lf 3482023) (lf 138555109113976)))) (node (node (node (lf 630813) (lf 101717107859607) (lf 121510733455517) (lf 3211543)) (node (lf 50031738707987) (lf 1144019321196298398) (lf 195719646969892) (lf 3424599)) (node (lf 30239321546787) (lf 12175256455500821782594) (lf 69826572574827) (lf 123156577386536)) (node (lf 15906349229) (lf 5704818709) (lf 2072701) (lf 138551887888456))) (node (node (lf 3422773267) (lf 136901614297257) (lf 69825364451415) (lf 3162411)) (node (lf 10805813397) (lf 11953868503918762827842) (lf 136905372803303) (lf 3424615)) (node (lf 127005338427555) (lf 14832738501) (lf 132507192058031) (lf 128654940913716)) (node (lf 12819226795) (lf 12617996332616565440534) (lf 141304358887647) (lf 136353804124246))) (node (node (lf 14295474325) (lf 855787295844155546) (lf 140202699612375) (lf 3408183)) (node (lf 12819095703) (lf 118210990497987) (lf 61030211084363) (lf 3424627)) (node (lf 128104447402121) (lf 16040714443) (lf 141303419347177) (lf 138550679928886)) (node (lf 3959857203) (lf 8120967241) (lf 1157564759124345056) (lf 128658296356966))) (node (node (lf 118209782145171) (lf 1135011022429913244) (lf 1153045214564942032) (lf 3342661)) (node (lf 29139809902627) (lf 44535120437257) (lf 8389533805) (lf 3539325)) (node (lf 1417261) (lf 1080978823360118984) (lf 17181909224) (lf 1785946)) (node (lf 11363464594523139899412) (lf 53332555817037) (lf 3178765) (lf 11363464594523139899412))))) (node (node (node (node (lf 548883) (lf 846777897163456660) (lf 68725718605853) (lf 3326221)) (node (lf 12416458903) (lf 69823216705567) (lf 1153045214430625952) (lf 3195211)) (node (lf 3020234789) (lf 128107132035269) (lf 8389501005) (lf 3473791)) (node (lf 7315267629) (lf 6107619411) (lf 2089213) (lf 2031736))) (node (node (lf 1679533) (lf 855785096552431766) (lf 139103053717709) (lf 3277083)) (node (lf 981871590655615122) (lf 5570617411) (lf 13208364209366475784230) (lf 3318163)) (node (lf 56628540137507) (lf 5167996997) (lf 69826572574799) (lf 138549740404776)) (node (lf 7449485359) (lf 14765695124) (lf 1711436585126035516) (lf 126458065109076))) (node (node (lf 84672462880915) (lf 16711622825) (lf 105784551419033653416149022) (lf 3211569)) (node (lf 14832607389) (lf 116561655931074) (lf 128108608430249) (lf 3457387)) (node (lf 1035927981128999074) (lf 6376005711) (lf 140203773452463) (lf 102266795671606)) (node (lf 8781505959783715651750) (lf 122060220711062) (lf 1153061708313116862) (lf 128657491050586))) (node (node (lf 47832446984211) (lf 68723570860077) (lf 9371954918371161194654) (lf 3391803)) (node (lf 15100813471) (lf 127008023044291) (lf 13355938164155175485482) (lf 3424633)) (node (lf 8560118005452542083208) (lf 1712209) (lf 8892402629997261095088) (lf 117660227125306)) (node (lf 3691405331) (lf 12765570287955625001034) (lf 3227907) (lf 131957099724906)))) (node (node (node (lf 1597587) (lf 34638307680295) (lf 68725718556701) (lf 3260687)) (node (lf 101165137297544) (lf 105015911309487) (lf 811043) (lf 3178833)) (node (lf 99517145063587) (lf 1044945627757707400) (lf 139104396091597) (lf 100066832859176)) (node (lf 11879686315) (lf 6107586579) (lf 2089195) (lf 117661166649416))) (node (node (lf 1433759) (lf 66524279136309) (lf 1826911) (lf 3211559)) (node (lf 2214830101) (lf 13624729795) (lf 128108608413863) (lf 3375461)) (node (lf 96218610196643) (lf 6241787981) (lf 69826438324271) (lf 1474612)) (node (lf 4228243495) (lf 6376054867) (lf 2089087) (lf 138552693194836))) (node (node (lf 46732801187861) (lf 34638710399019) (lf 123710025195679) (lf 3277107)) (node (lf 6375858207) (lf 56629748359235) (lf 136904835670185) (lf 3375473)) (node (lf 31339370061861) (lf 7449731147) (lf 1974385) (lf 117659958689846)) (node (lf 1369155862660497452) (lf 8120885333) (lf 141304358904033) (lf 139652607492186))) (node (node (lf 10671546515) (lf 11658617006051033448476) (lf 1843297) (lf 3277117)) (node (lf 2885984291) (lf 1035945575865442498) (lf 68727060930667) (lf 3219847)) (node (lf 58827831894059) (lf 62128917192777) (lf 811091) (lf 131953878499386)) (node (lf 1482805) (lf 12765570287405265141786) (lf 3350935) (lf 136355548954736)))) (node (node (node (lf 13490266249) (lf 11437260579116744491030) (lf 123709890977949) (lf 3195157)) (node (lf 50029725442067) (lf 140200551833759) (lf 7315677221) (lf 3277139)) (node (lf 98967590576290) (lf 58829979623499) (lf 1135037413930401964) (lf 116559507521576)) (node (lf 15906250925) (lf 51132995624981) (lf 1925307) (lf 128656283091016))) (node (node (lf 1543675923) (lf 12416639157) (lf 69825498701911) (lf 3408169)) (node (lf 10805813403) (lf 5167980613) (lf 127558852591782) (lf 3539301)) (node (lf 127005338443943) (lf 13758980293) (lf 132507192090855) (lf 119858847760436)) (node (lf 12819243183) (lf 5839052823) (lf 210015244501054) (lf 126458199326806))) (node (node (lf 14295408787) (lf 11584834534455804051498) (lf 140202833862863) (lf 3473717)) (node (lf 14966595743) (lf 12027664488512367419458) (lf 1117020816129196200) (lf 3482023)) (node (lf 10920724719606218129416) (lf 14027448519) (lf 1657386792527724592) (lf 128655075131446)) (node (lf 131953275027628) (lf 6510256201) (lf 141303956250849) (lf 136354475212896))) (node (node (lf 14429708439) (lf 139100905971869) (lf 12986944728738600452128) (lf 3178821)) (node (lf 11208532131) (lf 40136939708425) (lf 7315742765) (lf 3441021)) (node (lf 96218878664867) (lf 123709085573321) (lf 2039929) (lf 1638472)) (node (lf 11363464596172608782372) (lf 999920078253801626) (lf 3547567) (lf 139654620758136)))) (node (node (node (lf 630829) (lf 105015642742935) (lf 123709890928845) (lf 3277079)) (node (lf 10404224882845128286226) (lf 1144019321196232862) (lf 195720318058532) (lf 3359067)) (node (lf 56627600613411) (lf 12175328513094859710530) (lf 62129856929839) (lf 126455112319016)) (node (lf 8707709976289488486564) (lf 12544200348022960848916) (lf 68726792364093) (lf 139651399532616))) (node (node (lf 5570256915) (lf 16711622839) (lf 69825364451407) (lf 3195179)) (node (lf 12684894365) (lf 117111478853827) (lf 132506789404873) (lf 3457383)) (node (lf 127005875298467) (lf 15906480325) (lf 140203907735759) (lf 131953475846196)) (node (lf 16040452267) (lf 122609976533143) (lf 141304358887615) (lf 138552827412566))) (node (node (lf 14295670933) (lf 1548349) (lf 122610245099679) (lf 3424567)) (node (lf 14966579351) (lf 127007083520195) (lf 59930565173291) (lf 3473779)) (node (lf 128105521160357) (lf 14966972615) (lf 132507057856721) (lf 139650191573046)) (node (lf 3557187619) (lf 1794139) (lf 3162371) (lf 131956831289446))) (node (node (lf 118209782210711) (lf 1135011022429847708) (lf 1013431976714698912) (lf 3211591)) (node (lf 2751766563) (lf 128106595147973) (lf 7584194637) (lf 3359103)) (node (lf 3020251173) (lf 5839167571) (lf 140754200363192) (lf 1835104)) (node (lf 103366442524836) (lf 68725987057755) (lf 3195149) (lf 103366442524836))))) (node (node (node (node (lf 548899) (lf 1499191) (lf 68725987057749) (lf 3162383)) (node (lf 12416458901) (lf 69823216672815) (lf 843875) (lf 3244363)) (node (lf 3557105701) (lf 128106595131529) (lf 8389500973) (lf 3506559)) (node (lf 4094009381) (lf 5839151171) (lf 2072811) (lf 2064508))) (node (node (lf 13691617436) (lf 104465886920854) (lf 139103053717661) (lf 3178785)) (node (lf 1946378261) (lf 6644392003) (lf 1612345298024710182) (lf 3342687)) (node (lf 56628540203047) (lf 6241755211) (lf 69826572574767) (lf 139649252048936)) (node (lf 3154468903) (lf 14295793812) (lf 17249050845) (lf 128657088397396))) (node (node (lf 1220629) (lf 1116994424628740264) (lf 123710025195735) (lf 3309873)) (node (lf 4228112411) (lf 116561924366530) (lf 136905372803273) (lf 3285391)) (node (lf 1384489) (lf 7449747535) (lf 9372026984762366017742) (lf 1490998)) (node (lf 1450033) (lf 122060220711062) (lf 141304359002361) (lf 131956025983066))) (node (node (lf 47832447049751) (lf 68723570860061) (lf 9371954918371161129118) (lf 3440955)) (node (lf 15100813469) (lf 127008023109831) (lf 1071986469458493610) (lf 3449251)) (node (lf 8560118009301034123400) (lf 62128917192783) (lf 9445818464107209818288) (lf 123157785346106)) (node (lf 3959840803) (lf 12765570287955625000986) (lf 3260675) (lf 136355146301546)))) (node (node (node (lf 1597603) (lf 11437260579666835947558) (lf 105180088500219139439820828) (lf 3293455)) (node (lf 101165808402568) (lf 105015911309471) (lf 7181492323) (lf 3211601)) (node (lf 99517413499043) (lf 1044949476249747592) (lf 139104396091565) (lf 102265856147496)) (node (lf 12684992683) (lf 102157552558725185994768402) (lf 2089179) (lf 119860189937736))) (node (node (lf 1695903) (lf 66524279136297) (lf 53332690034775) (lf 3227943)) (node (lf 4093878293) (lf 1613893) (lf 131407143297191) (lf 3391845)) (node (lf 100616656707747) (lf 6241755205) (lf 69826438291535) (lf 109963242962996)) (node (lf 7449468967) (lf 5839151175) (lf 69826438225983) (lf 139652204838996))) (node (node (lf 1243022086335799314) (lf 34638710399003) (lf 123710025162959) (lf 3375413)) (node (lf 10805829787) (lf 56630151028807) (lf 1117024664621465800) (lf 3408241)) (node (lf 10920724719606218145828) (lf 6375989319) (lf 1657386792662171728) (lf 119858981978166)) (node (lf 132503030849705) (lf 6510272585) (lf 141304224751857) (lf 126458870415456))) (node (node (lf 12282159251) (lf 103916399665325) (lf 6510338141) (lf 3277119)) (node (lf 3422855203) (lf 1646665) (lf 62129722712141) (lf 3375485)) (node (lf 58827831861283) (lf 12396644407632502292552) (lf 811059) (lf 136351925076026)) (node (lf 33538930286643) (lf 14967087323) (lf 3416479) (lf 138554572243056)))) (node (node (node (lf 13423149193) (lf 105015777091751) (lf 121510733455565) (lf 3227925)) (node (lf 50031738724379) (lf 860289795624386718) (lf 195720318304324) (lf 3391829)) (node (lf 98967590600869) (lf 50033081278531) (lf 1957999) (lf 117659019165736)) (node (lf 12684992677) (lf 46734814781461) (lf 1794235) (lf 131954818023496))) (node (node (lf 1812111379) (lf 136901614297269) (lf 69825498701903) (lf 3424553)) (node (lf 10537361557) (lf 5704851525) (lf 1071984270166769830) (lf 3359079)) (node (lf 127005875314855) (lf 14027432133) (lf 140203907735783) (lf 123157382692916)) (node (lf 16040468655) (lf 52232641470535) (lf 1720444884026638398) (lf 128657222615126))) (node (node (lf 117110136283283) (lf 11584834534455804051482) (lf 140202833862815) (lf 3522869)) (node (lf 10671579287) (lf 12027736546106405347394) (lf 1117024664621220008) (lf 3359091)) (node (lf 128104447402149) (lf 14966989007) (lf 141303419363561) (lf 131953610063926)) (node (lf 131953275011240) (lf 8120967253) (lf 1157564759124410608) (lf 138553498501216))) (node (node (lf 14429905047) (lf 851282596235411612) (lf 141302345490653) (lf 3195205)) (node (lf 93469629776035) (lf 5436416071) (lf 68726792478797) (lf 3473789)) (node (lf 129204361715875) (lf 132506252353737) (lf 25233924152) (lf 1736788)) (node (lf 11363464596172608782356) (lf 1810525) (lf 3383707) (lf 139654889193596)))) (node (node (node (lf 147339658756124) (lf 104465954168998) (lf 139103322218709) (lf 3162395)) (node (lf 10404368998033204142098) (lf 4765294659) (lf 1892455) (lf 3391835)) (node (lf 30239724216359) (lf 981897982156300482) (lf 69826572574823) (lf 128654135607336)) (node (lf 1433647) (lf 121510330671253) (lf 208915598770268) (lf 117661971955796))) (node (node (lf 10134659219) (lf 12416622761) (lf 69825364451359) (lf 3260715)) (node (lf 14832378013) (lf 117111747289283) (lf 132506789404841) (lf 3539303)) (node (lf 127005875364007) (lf 15906611405) (lf 140203907735727) (lf 136351522422836)) (node (lf 12819226791) (lf 14899929286) (lf 141304358756543) (lf 139652339056726))) (node (node (lf 117110136348821) (lf 33539064504365) (lf 140202699579599) (lf 3473719)) (node (lf 14966841503) (lf 118211393167559) (lf 61030076801067) (lf 3252619)) (node (lf 128104447385737) (lf 16040714439) (lf 141303419314385) (lf 1523770)) (node (lf 3557187603) (lf 52233044189211) (lf 3187075) (lf 136354877866086))) (node (node (lf 963870386419851410) (lf 1564735) (lf 1153045214564941984) (lf 3227975)) (node (lf 3020202019) (lf 110514274869385) (lf 7584194605) (lf 3383707)) (node (lf 7315234859) (lf 6107603027) (lf 17181909176) (lf 1884262)) (node (lf 103366442524820) (lf 53332555816989) (lf 3244301) (lf 103366442524820))))) (node (node (node (node (lf 141841429446674) (lf 34638441930803) (lf 68725987057741) (lf 3211535)) (node (lf 87970997764232) (lf 69823216672799) (lf 876643) (lf 3342667)) (node (lf 3557138469) (lf 1044949476249747652) (lf 132507057873101) (lf 3539327)) (node (lf 7315234853) (lf 5839151123) (lf 2072795) (lf 2080894))) (node (node (lf 385055) (lf 1515577) (lf 9298167940976811278492) (lf 3211553)) (node (lf 4093878299) (lf 13356277955) (lf 1612349146650951718) (lf 3490145)) (node (lf 10846928735012546469922) (lf 7315497035) (lf 69826438324327) (lf 100067638165556)) (node (lf 4228243499) (lf 120960574849172) (lf 141304224522429) (lf 131955623329876))) (node (node (lf 29139004465171) (lf 1531963) (lf 123710025195727) (lf 3326257)) (node (lf 6375596059) (lf 116561924391109) (lf 136905372803241) (lf 3309935)) (node (lf 26940786663461) (lf 5302214727) (lf 9372026984762366017710) (lf 109963377180726)) (node (lf 62125695672361) (lf 6510272597) (lf 141304358969585) (lf 136354072559706))) (node (node (lf 1252030385236402194) (lf 68723570810925) (lf 9371954918370892693662) (lf 3522875)) (node (lf 123156108132508) (lf 963883583378350274) (lf 1941613) (lf 3473785)) (node (lf 8560118009301034107016) (lf 62127843418185) (lf 9445818464106941382832) (lf 126456320278586)) (node (lf 3959840787) (lf 12765570287955624935450) (lf 3293443) (lf 138554169589866)))) (node (node (node (lf 13020446866) (lf 11437260579666835947542) (lf 123709890978005) (lf 3326223)) (node (lf 101165808386184) (lf 140200551866551) (lf 6913024035) (lf 3342673)) (node (lf 99517413531813) (lf 1044949476249731208) (lf 1135039063399416012) (lf 1376296)) (node (lf 11879686309) (lf 1744981) (lf 2089147) (lf 123158724870216))) (node (node (lf 1695919) (lf 66524279119913) (lf 69825498701915) (lf 3309863)) (node (lf 6241361941) (lf 4899512387) (lf 130857454854342) (lf 3424613)) (node (lf 127004935774371) (lf 7315497029) (lf 69826438291503) (lf 116560312827956)) (node (lf 7449600047) (lf 5839151127) (lf 210015244632158) (lf 119861129461846))) (node (node (lf 1243039678521843730) (lf 33539064487979) (lf 140202833862871) (lf 3391797)) (node (lf 10805829783) (lf 56630687899719) (lf 1117024664621465768) (lf 3441009)) (node (lf 10920688686960707141640) (lf 7449862223) (lf 1657386792662171696) (lf 123157516910646)) (node (lf 132503030833321) (lf 8120967255) (lf 141304224751841) (lf 128657893703776))) (node (node (lf 14429642899) (lf 103916399665309) (lf 53332690051153) (lf 3350935)) (node (lf 2886000675) (lf 44535120453701) (lf 8389501035) (lf 3391869)) (node (lf 10994520702001000833058) (lf 12396716465226540220488) (lf 679987) (lf 138550948364346)) (node (lf 33538661834789) (lf 14832853147) (lf 3449251) (lf 139654083887216)))) (node (node (node (lf 368669) (lf 105015777091735) (lf 139103053766869) (lf 3277077)) (node (lf 50031738740763) (lf 1144019321196298414) (lf 195720318304292) (lf 3424597)) (node (lf 1368103) (lf 58829979607107) (lf 62129856929895) (lf 119858042454056)) (node (lf 15906218149) (lf 6241820741) (lf 1144052859522465978) (lf 136352864600136))) (node (node (lf 5570207763) (lf 12416639145) (lf 69825498701855) (lf 3457321)) (node (lf 12684861595) (lf 5704884293) (lf 130857387475110) (lf 3408231)) (node (lf 100617059360931) (lf 14832771277) (lf 132507192058063) (lf 126455917625396)) (node (lf 11745452199) (lf 47834326425623) (lf 1720444884026638398) (lf 131955757547606))) (node (node (lf 12147990677) (lf 11584825526706189451290) (lf 122610245099727) (lf 3359031)) (node (lf 12819095707) (lf 113812943986883) (lf 1925227) (lf 3391859)) (node (lf 128105521160359) (lf 13893198023) (lf 132507192074449) (lf 136351656640566)) (node (lf 3691421747) (lf 8120868937) (lf 1157564759124410592) (lf 139653010145376))) (node (node (lf 118208171532435) (lf 1135011022429913260) (lf 141302345474209) (lf 3227973)) (node (lf 1351717) (lf 5436416069) (lf 68726792478765) (lf 3506557)) (node (lf 1053944578930204834) (lf 1008921229322191048) (lf 141303956185273) (lf 1753174)) (node (lf 11363446580124630417428) (lf 53332555817045) (lf 3211529) (lf 11363446580124630417428)))) (node (node (node (lf 1417373) (lf 104465954168982) (lf 123709890928797) (lf 3195163)) (node (lf 120407194820755) (lf 5033730115) (lf 1612349146651181126) (lf 3440987)) (node (lf 56628003282983) (lf 1053955576194228418) (lf 62129856897103) (lf 131952670539816)) (node (lf 3288719399) (lf 14765695172) (lf 208915598770236) (lf 119860995244116))) (node (node (lf 10403094675) (lf 136901614280873) (lf 69825364418639) (lf 3309867)) (node (lf 12684861589) (lf 117111747322053) (lf 136904835915977) (lf 3359083)) (node (lf 819750800968704162) (lf 5436465227) (lf 131407411994799) (lf 138550545711156)) (node (lf 16040452263) (lf 14899929238) (lf 17114718431) (lf 123159932829786))) (node (node (lf 954862087519248530) (lf 33539064504349) (lf 140202699579551) (lf 3522871)) (node (lf 1318945) (lf 127007486189767) (lf 13355938164705535475786) (lf 3375481)) (node (lf 6789194545579406164104) (lf 16040845519) (lf 141303419314353) (lf 109963645616186)) (node (lf 3959873587) (lf 51133398278171) (lf 3195139) (lf 138553901154406))) (node (node (lf 10134659209) (lf 69823216705591) (lf 9445746397716005126304) (lf 3342663)) (node (lf 3557072931) (lf 128107132035271) (lf 68727060930637) (lf 3408255)) (node (lf 3288703013) (lf 5704933443) (lf 16712007864) (lf 1917034)) (node (lf 101167217803412) (lf 68725718605909) (lf 3260685) (lf 101167217803412))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea43dc83c70fa5 0xf541e587b08fef 0x1e741e787a08ff3 0x1caa3fbc7f70ff2) (w 0x1fee3a287f98456 0x1ff63a383d10e95 0x1ffe1e783d10f1d 0x1ffc3d883d90f15)) (q (w 0x200602d83a48fff 0x1b7a401c0750781 0x15c42ba86d50dfa 0x201e2f786f2900b) (w 0x181c01448098b3a 0x177c37586069017 0xef2406c0070052 0x9fc2d8480f85c2))) (q (q (w 0x204e37e86569023 0x1ba42ed48158dbe 0x176c37485f8902f 0x1a40cc007003a) (w 0x145c25045db8bb6 0x20762f085fa9037 0x2086303881f803a 0x1fda411c5df000d)) (q (w 0x4841064825877a 0x1ac62f886b0904f 0x20ae3738829892a 0x1974416c6d30d75) (w 0x20c637886e0905f 0xab424c48338d5a 0x20de0e08030906b 0x137a35fc6fd0d7d)))) (q (q (q (w 0x138241cc48709de 0x20da41dc48709d2 0x1ba4339483786ba 0x122400346738d02) (w 0x15c241ec5e10bbe 0x17242be483f86fa 0x210e24284969083 0x1ad2422c2b50931)) (q (w 0x9840f948478dfa 0x1b1431e484983b2 0x212e2e985788c7b 0x193a426c2350441) (w 0x1b7433e48319062 0x213e37287008cfb 0x1982428c2e10781 0x1b7431646618bea))) (q (q (w 0x214e24284988c5b 0x215637085ed0d5a 0x1b3a42bc3fb0b41 0x1b7a42cc6e30dca) (w 0x1bf437d485b908e 0xe7a42fc6df10bb 0x1ac43294861883a 0x219611f857e90c7)) (q (w 0x88234ac6f10d29 0x17cc32a48678462 0xf1232ac1f70be7 0x113c1df486988b6) (w 0x21b621785b290d7 0x1bba437c5ed0d6d 0xb8c1e248718de2 0x193437e86d490e7))))) (q (q (q (q (w 0x17c431b48758ae2 0x18de11a821e8be3 0x187a43bc4f91085 0x274303861f8dd6) (w 0xd3c2d848798052 0x132c432434f8b66 0x17bc371857490cb 0x21f636f857490f7)) (q (w 0x220637d887f8bea 0x1b8a30ec6e90c39 0xafc1cf48838bde 0x221e2628578910b) (w 0x92444c84f0b61 0x1bc4356450d8a1a 0x223622283be9117 0x193a447c8810b5d))) (q (q (w 0xd142d748918de2 0x224e11a857c868b 0xc244ac4b90af1 0xb842574897837a) (w 0x226e21985b29133 0x2276242851d0941 0x127a44fc4850949 0x228e28e88a1890a)) (q (w 0x1432452c8070ca1 0x1aac24c450b8a16 0xa6a286c6fb0bea 0x1aaa453c0dd037a) (w 0x1b9431a48a990ba 0x22ae29685ae8c6b 0x21f42fa86b5113d 0x22b60eb81f690fb)))) (q (q (q (w 0x16ba457c2a705d1 0x98412a48b19152 0xa42f5860e9167 0xd12307c6a50bd7) (w 0x13e42cf43458686 0x22d6167849e8d4b 0x1b1433648b7891a 0xa2601482890c16)) (q (w 0x15fa336c8470d55 0x9042be48b98482 0x1a6637286989177 0x167445ec85d0dd9) (w 0x2306113857c917f 0x14742fa86fb0b6d 0x9042bd45b78d56 0x230e37085748af7))) (q (q (w 0x12ba327c64f0bda 0xb741e148c58a6e 0x58a464c44d118f 0x6d42b048cb8256) (w 0xb7c25748cd8ad2 0x1fcc21787c6919f 0x159a468c5830b0e 0xce416248d38a72)) (q (w 0x94210851291ab 0xb94462433d867a 0x14e409c84b08843 0x235e09a8164918b) (w 0x9de13c801f04ed 0x9e615483330589 0x2062340c6e90d01 0x25404c83170626)))))) (q (q (q (q (q (w 0x5a40b683e507c6 0x183435186c682db 0x1aba189c0290a62 0x236624a86c79012) (w 0x13bc2ce48db856a 0x176e2ee85da91bb 0x1b8a2eec2b50929 0x17e400e46e39012)) (q (w 0x202626184ae8bf3 0x12822eec4e90bb9 0xc9c18c48df822e 0xa2470c4e309c2) (w 0xac441148219042 0x1bac2ef45e18bc2 0x208e27484948bbf 0x13bc2cf48e3890e))) (q (q (w 0x239e02281fe91cb 0x121c27882b70929 0x23ae09084a491d3 0x1252476c4ef0b45) (w 0x149c25048ef8566 0x23ce16784a491e3 0x153247ac36b0aa5 0x8d40fd48f786d6)) (q (w 0x201e40386ae91f3 0x16ba47dc1470a9d 0x1abc24b48fd8866 0x23f247fc6f30bde) (w 0x149c24f49018a32 0x241635584969207 0x125a483c6fb0bea 0x1ab424b4909890e)))) (q (q (q (w 0x16ba356c6e10bda 0x12ca483c519120e 0x4ec25b490b8276 0x121c2748906921b) (w 0x243e28c85ae920f 0x1682488c10503ed 0x1b542b8491384b6 0x48c25046d58bea)) (q (w 0x1d40464123890a 0x245e022839a922b 0x1c0448cc6e50d71 0x196e372865a9237) (w 0x21bc36b491d8e02 0x247e09084a090df 0x16ba490c4e70929 0x17be35c85ef0e02))) (q (q (w 0x210a491c51d0b5d 0xab41d24925820a 0x91602d8244924f 0x127a493c045124d) (w 0x232494c517091a 0x1bca495c0750476 0x24be2d0892d90f6 0x16ba498c6e30ae9)) (q (w 0x24d62ce8933917a 0x23a49bc8bd0b41 0x1bf4365493980b6 0x1bee2a686fb1277) (w 0x1b8a49ec48511d5 0x1892371c57509f2 0x1672312c007102e 0x16722f6c5ed0dde))))) (q (q (q (q (w 0x17d635a85f50dda 0x168240bc4c70af1 0x8ec2be493f84c2 0x250e030820e9283) (w 0x12624a2c4eb0b39 0x1aa4353494781ee 0x1b4c35d849e8d4f 0x182630480288d53)) (q (w 0x1b4235dc4e91211 0x1bec48746d18da6 0x9f410e49498a32 0x25362f788a29297) (w 0x15c42d7884f0db1 0x253e4a183be909f 0xefa4a8c2c90779 0x13e42a6495380ea))) (q (q (w 0x197e338865e92ab 0x195a4abc65b041d 0x9f44a1465790fe 0x13e42fa88a290ff) (w 0x1aa635487028beb 0x1672357c6e50d5d 0x17b436648ff91fe 0x1b9434b45ed8a9a)) (q (w 0x250e0ec81f28d2f 0x19c30586c50c35 0x19b424a40678052 0xaa418f461b893e) (w 0x256643181f2863f 0x1812414c8290db5 0x21bc24f46058dd2 0x1f62437c2cf0ae2)))) (q (q (q (w 0x24924adc485090e 0x20fa4acc10512b2 0x1d0a414c2b51052 0x1dca3a1c1d903ae) (w 0x14f42b3483f87a6 0x171c44a495d839a 0x1b5e36b857092bf 0x25862c685950ee1)) (q (w 0xdac28b84eb0a99 0x25962e3857892c7 0xefa4b3c0dd0535 0x25a605c80e701a6) (w 0x25a404683010781 0x9d24b4c23b00ea 0x9213ac0210046 0x7ca212c4250846))) (q (q (w 0x222435c496b9062 0x15b435485b08d73 0x25b637d88109113 0x25be14384410b65) (w 0xa5e14c802b052d 0x1d1214cc13b0449 0x9fc12a49719022 0x16143d2497383be)) (q (w 0x25de09a821c92eb 0x125c24d84890571 0x143c011851092f3 0x144643886cc8a1f) (w 0x12824bdc54f0b3e 0xe0c3cf497d890a 0x2606265858092ff 0x153435ac93b0d69))))))) (q (q (q (q (q (q (w 0x260e265857e9277 0x7160e2811702bd 0xef24c2c2d90779 0xb244c3c5af0856) (w 0x262e29385ae9313 0x2324c6c3fb0b39 0x132c3fb498f8026 0x264e27487a49323)) (q (w 0x19da33ac6eb0ce9 0x207432146778dba 0x1a40ec1c9003a 0xb8440445df8bbe) (w 0x26561e687889013 0x1bee1b586fb11f9 0x1e824cbc3fb0f3d 0x1a924ccc78907b2))) (q (q (w 0x1802377c6f10dde 0x7d2300c01d0d46 0x10dc2d9499b815e 0x6bc0d6820c933b) (w 0x99c203801c933f 0x26862cf859d04d2 0x10244d1c2690b41 0x18163028028934b)) (q (w 0x141e28385090049 0x268427b84f50039 0xa430386eb0bf6 0x1b0227ac9a50a52) (w 0x1b9432844f78de2 0x17ee009808e8a13 0x592303c6d30d85 0xbbc2a646518026)))) (q (q (q (w 0x1b0617284b685df 0x263a18fc333063d 0x90c4c046c38486 0x22de28b88b69303) (w 0x23fa30dc4850c35 0x178c00348ff89f2 0x17962f280068bc7 0x1a2f3c5e7000d)) (q (w 0x17fc00e40078bd2 0x17f62fe801c8bd3 0xa200ec6030039 0x183401445ff8c16) (w 0x180e32481e88053 0xd420f4c64b03d1 0x1a441c643518d12 0xe36349838c8c17))) (q (q (w 0x15c2306c6db0ae1 0x1b4c1a845718db2 0x1926338866686a3 0x198a325c6fd0d35) (w 0x1bc434e46638de2 0x19c637886d68ccf 0x18e22b8c6e50ae1 0x1bac30946398dd2)) (q (w 0x18ee375863a8c27 0x180a341c6eb0d05 0x1b7430a46038dd6 0x178e36e85e28c2b) (w 0x1792305c6dd0c15 0x1b142f445e58d8a 0x17fe36285fe8bd3 0xa22f3c6a30bcd))))) (q (q (q (q (w 0x19bc32340298d46 0x1e33780068c8f 0xe9200ec66f0039 0x25a41e0808b05fa) (w 0x15fa17ec57f00ea 0x654088466f897e 0x154344c1ff03fa 0x1a4e08288488d23)) (q (w 0x2821dbc3b70421 0x22942cf469b8042 0x98427c869d8d26 0x1cc41e7873c8d47) (w 0x2434846c58e6a 0x1b4e03c821e8d23 0x1cf236bc6930e4d 0x1b66390876d0d46))) (q (q (w 0x1186231802d08c1 0x1c943f0893d0eb5 0x1b6e13f85b288c7 0x1b7627c84ef0fc5) (w 0x1252372c4870929 0x1bae4ad86e989de 0x1d4a378c6e50fd1 0x1bf636d8755121e)) (q (w 0x1bc4452c4ef0fd1 0x24f636d87448de3 0x1d724b4c27f0e89 0x1234478498f927a) (w 0x26861ad82ea91e3 0x12da4d3c8e50fc9 0x6fc07a41398272 0xf6438849a98376)))) (q (q (q (w 0x13bc3a949ab8e32 0xda41b28820935b 0xd541ad830c86cb 0x117422f8030935f) (w 0x1f4c1fd87c69363 0xe9415383c09367 0x26de0ef820c936b 0x1f2a468c8d10fa5)) (q (w 0x26e63eb87bd085a 0x26ee21784330f5d 0x26ec3df84390f61 0x8ac38549b99372) (w 0x8bc39349bb8e12 0x15d44ddc9bb045a 0x1c3c117872a937b 0x2706245880c937f))) (q (q (w 0x27024e1c61f1015 0x12143d949c18912 0x271e24287a2938b 0x1b6c4e4c6710dfd) (w 0x19a4e6c4851397 0x123c16a40678502 0x26e4e1809a85ab 0x1d943b083c70ec5)) (q (w 0x1afc0b684e0891f 0x764338416d8c96 0x273e25f85789387 0x20624e8c6150bf9) (w 0x22543e649d38132 0x16bc48785270fa2 0x1f3c24386710dfe 0x27560ec87d70b0a)))))) (q (q (q (q (q (w 0x12143be89cf0ee5 0x250449e87010ae2 0x24f24ebc78703b2 0xf344eb49d99282) (w 0x27224eac38313aa 0x1d04393893d03be 0x273c39b84851282 0x275439a83cd0e5a)) (q (w 0x27343ef493d8706 0x1e644a089cf0eb2 0x1cfc3fa83cd03b2 0x1de41c1893d0faa) (w 0x19c249ec9b90eee 0x1b843e789cd890e 0xe0c11785750b0a 0x76438c87bf0fa6))) (q (q (w 0xf3c2c287e48f7f 0x15d24eac7bf090e 0x1b7c3c189d7845e 0x276e0ec83830daa) (w 0x276e4ed83cf0e41 0x277614182811041 0x14a427884f304be 0x7cc4efc5b30b5e)) (q (w 0x224442e87c3092e 0x1b8436f85851116 0x1f1c082822f13ae 0x27544ed87cb0e2e) (w 0x1b144dc81d90f7e 0x202c278881e8f7f 0x121c29489d5892e 0x97c12e82830502)))) (q (q (q (w 0x7cc2d985af0f6a 0x222c448885d0b0a 0x4140ec86e10dbe 0x1c54398822f13ae) (w 0x26e43df87b90f7a 0x276e1e787ba8f7f 0x24f43df87d50fe2 0x1234293884e8f7f)) (q (w 0x24f613f820e909f 0x27402786150c41 0x209e13f882693c3 0x8a4090891d136d) (w 0x26524f1c6db04fe 0xf243c749e5878e 0x17e24f2c9e50f42 0x25c40649e78d02))) (q (q (w 0x23c24f4c38b0712 0x4040f949eb8242 0x1d410f49ed84ba 0xd7c06d846493df) (w 0x27c640788511132 0x27ce24883890ce1 0x224424c892703ed 0x27de08289f59116)) (q (w 0x7642ba86e1090e 0x7644fa49f9845e 0x1e0a4fdc105090e 0x27e44fd82270afa) (w 0x27f60e5815293f7 0x1e0c3c088950ef9 0x27ec37f85af0a4e 0x241e4fc8105120e))))) (q (q (q (q (w 0x13a41b585190a99 0x203c44a878d0f8a 0x1adc36689030f82 0x15f4164822713ea) (w 0x1f1c2438105077a 0x27e4483842b085e 0x277c4a1490783b2 0x222c448885d092e)) (q (w 0x8bc2ba86e10dbe 0x1efa4efc105090e 0x26ea483c787120e 0x127c2ba82c91006) (w 0x16bc38089191106 0x16ca4fcc42f0a4e 0x217c36d49fb8506 0x27fe4dd870b0aea))) (q (q (w 0x26ac500c07510a1 0x121c4fc871b13fe 0x8ec38549ab885e 0xb241e08061127a) (w 0x1c0432d8919093e 0x121c0ec85270b5e 0xdac4a449f9844e 0x2254388871f09d2)) (q (w 0x15f44fc871b139e 0x1c5c21789ab0e42 0x1efe3c387bf120e 0x1dfa483c9bf0ae9) (w 0x26ae3c289498b0a 0x27d6082848513e9 0x1264405832f103d 0x41424289251156)))) (q (q (q (w 0x1efe3df89aa93f3 0x1caa4ffc38b0bc5 0x1841df47bf8f7e 0x1dea502c42b1407) (w 0xf5439047bf8f7e 0x28261be8774940f 0x1bfc0ec84870ce2 0x19c41be89749417)) (q (w 0x273c41f4a0d8dfe 0x28343ba84850efa 0x176a505ca0b03b2 0x1de2506c37f0702) (w 0x10bc3bc4a0b9416 0xc8419f831a941f 0x189c34380e108e6 0x121c24585df000e))) (q (q (w 0x25404c8097054a 0x15c4190c3e507c6 0x1f1c1be83f7085e 0x1c040ec8a0b0f52) (w 0x1c1435386ff0cce 0x283c4ec87828c4f 0x1a9c19046278c4e 0x1bfc38285710cce)) (q (w 0x189c3c243218e02 0x1eac4ef89748c4f 0xe5424c49758e1e 0x27660fb83958ad6) (w 0x27b24bac3d512e9 0x27b611789df83b2 0x25d421783d50f3d 0x1dec3c387bf0c4e)))))))) (q (q (q (q (q (q (q (w 0x1efe29984ae8c4f 0x1caa4bac2e10976 0xd44f046278c4e 0x21e60d4887893c3) (w 0x189c505c5870f09 0x284602283a28c4f 0x126a509c50903ea 0x193c4a14a15820a)) (q (w 0x384239464f820a 0x121c29589d4942f 0x121c27884e093ab 0x13ec1b4854c89e3) (w 0x95c01a809c9433 0x286e30f863b02e2 0x2960fa80a504a9 0x76412f804b03e9))) (q (q (w 0x287e28c8780943b 0x14743be4a218efe 0x289615a849a9447 0x1e0a513c9410e89) (w 0x254c3ab4a2987aa 0x68c0d6814c9457 0x28b6094814c835b 0x2412517c2e50061)) (q (w 0xdec3de49058daa 0x83c50285b29463 0x19a519c6590dfe 0x10cc49140678506) (w 0xdfc1c085de9247 0x284e509870086ff 0x178241ec48b1079 0x20f436a849903ca)))) (q (q (q (w 0x178625d889883cb 0x1ce251ac3d50e69 0x5c412b4a37890e 0x187431c8491013a) (w 0x17e42fe85e30daa 0xcc407c80490726 0x27b44a18a1d03ea 0x2244331893f0b3e)) (q (w 0x98437086df10e2 0x8bc2ba822f03b2 0xa0c1ed8a290fa6 0x281c38c44918502) (w 0x142434944918922 0x24fc31cc6f30c3b 0x12fc3be49ed880a 0x1b542c08773090a))) (q (q (w 0x4140fc839107a6 0x76413089ed044e 0x24fc37686f30a12 0x250438549ed880a) (w 0x27b613f89ed1473 0x1dea51dc82d0c19 0x1246313849113da 0x28740fa80490139)) (q (w 0x8a451549ed83b2 0xf54405861f13da 0xe3c1ed82610fee 0x101449f86f30a12) (w 0x10d421b842b140e 0x12e02581f88c3f 0x15c431e84dd02e1 0x27b407c83910c46))))) (q (q (q (q (w 0x7644a189df03ea 0x1dda1c8c1a90a12 0x8a43a2863d92a6 0xf6c1308391140f) (w 0x131438f43918de6 0x89c38d85810a3a 0x188c1de89ed05c2 0xe4438a87110bfe)) (q (w 0x10dc21a861f07a6 0x16cc44d81a90856 0x217412a82530b62 0x1bcc37685090cc2) (w 0x7641308405127e 0x8bc327439187b6 0x226e02481f88c3f 0x5c400b8101013a))) (q (q (w 0x95412980f109ba 0x1bb428485710cc2 0x17e200bc1d90de6 0xe443bd49ed8a0a) (w 0xe463c386270922 0x4a432985f10299 0x22ac08089df0306 0x182c2ff85e9000a)) (q (w 0x27431086230c5a 0xa0413f82830076 0x4002838c8203 0x18042f4863f02e2) (w 0x13d4080825702fa 0xa0c0ec846d0b5e 0x9842cf89a50502 0x1c04332893f080e)))) (q (q (q (w 0x406282881e800b 0x17a401a86230139 0xe360ec89df03ea 0x72c00081051459) (w 0x188c4558523013a 0x17a431586431016 0x194c2f88505103e 0x9fc1418261071a)) (q (w 0x1a4a1c6c5af0502 0x18fc0b880f110ea 0xe3412b817d0c02 0x1423685af09ea) (w 0xa0414183db03b2 0x101c130859f134a 0x163808665127e 0x17dc321801113f9))) (q (q (w 0x1414329881f0be2 0xf3436c81050d26 0x26941408247079e 0x24fc20382610b3e) (w 0x95a002c61d000a 0xdc01a857109ba 0x202c30b8a1b009e 0x18e4002438d8bfe)) (q (w 0x167c4d28100800b 0x202c49f840704c2 0x5c2080c2810506 0x22543a8449189b6) (w 0x22ac29189410eaa 0x11b413f85af0202 0x18743798701127e 0x254c3dc4005800a)))))) (q (q (q (q (q (w 0x269a080c42b0866 0x254a26dc2610b22 0x402744dd87da 0xe362ff838d0c2e) (w 0x16bc29485910fc9 0xe3408281f889eb 0xa0c1ed81d909ea 0x4042d785090502)) (q (w 0x6c117827f0eae 0x207c27a880a8c17 0x105420c802502f2 0x28440fc41798202) (w 0x182c0bc461d820a 0x1d5c3d482810506 0x25e20bcc22f04fe 0x2ac239836f09f2))) (q (q (w 0x19e4347810503f2 0x641e684f50bd6 0xfd426e81790f72 0x198442e86a70c3a) (w 0x1bb437b86af0a12 0x1d5c08084db0de6 0xa0c0ec82610f52 0x14117828104fe)) (q (w 0x89c2be86270722 0x161c88627000a 0x661e789ef0e29 0x13a002c0050e1d) (w 0x198405240ab93a2 0x269437986ed0a12 0x5e6236893e814b 0x2960ec82610149)))) (q (q (q (w 0xfd40bc8a130b65 0xdbe0ec8261127e 0x1d5a236c7750c72 0x13a080c57d0202) (w 0x185408281f9006a 0x167c203817d0bfa 0x764130893f134a 0x198c12a825310e2)) (q (w 0x16cc38086ff0a12 0x89c114822f0202 0x11b60ec826108da 0x94c2d8803510f1) (w 0x198442e81f504aa 0x5e437986ed0a12 0x7641308437086a 0x9c0b84179814a))) (q (q (w 0x18fc311809d11ca 0xd420386010bd2 0x954129817b01d6 0x198c4a181f5127e) (w 0x1c0437f850910e2 0x98405281790b66 0x15f4390417983b2 0x5e411389bf09b7)) (q (w 0xf6c313800508da 0x17a435040058722 0x143bd4179881a 0x22f42d940058f0e) (w 0xfec217893f0723 0x11b605e808e881b 0x1be449f83fb0ef1 0x1431386930be6))))) (q (q (q (q (w 0x265a26ec70f0ef6 0xb541dc44f5880a 0x182403385df0cfa 0xd2c15280991016) (w 0xf342b883e307ca 0x16bc4f787b90706 0x1bb434c864b10ba 0x26cc3ab893f0de6)) (q (w 0xa0c13e81d90f8e 0x189c00281010502 0x13741138229045e 0x19e26e82270afa) (w 0x4063a789410fa5 0x1374117822900ce 0x1d344a087c680cf 0x8bc0338101081a))) (q (q (w 0x137400286270452 0x1c64113801880cf 0x9f413f870b09b6 0x19c38c8717081a) (w 0x1431384dd044e 0x661e787bc800b 0x1cb2002c0050f0d 0x27042b8406787a6)) (q (w 0xf8c04c82510696 0x1bcc376864b07ca 0x946282859e8203 0x1439542d584c6) (w 0xee60ef893c800b 0x136e14182811015 0x1dd226ec0451221 0x3e40fb460b9452)))) (q (q (q (w 0x188612f899a8c2b 0x2752305c60b0ef5 0x7643104627820a 0x1ddc4a989688c43) (w 0x137626e83a28c73 0x203c3a688270f81 0x161c4dc878d12a6 0x10ac0ec86df1026)) (q (w 0x1c5a332c22f0aea 0xf6421786650b0e 0x15d440a89b68ccb 0x1d643ef827f0242) (w 0x1e641178953101e 0xf6433287230f76 0x1fc2332c4330856 0x18e2332c66511a2))) (q (q (w 0x4dc10e4699879e 0x199434c85b28d43 0x1b6609e84b68d33 0x38607085ff0c51) (w 0x1df42ba89f50dc1 0x11841ec87731402 0x1b6c0ec87450b0e 0x182c3328699045e)) (q (w 0x182e1b28a1688c3 0x189a230c4610e1d 0x11842eb46278a52 0xc6c1f54461800a) (w 0x118623087828c53 0xc961f2832507d5 0x1532332c09507c9 0x1dea1b3c36709da))))))) (q (q (q (q (q (q (w 0x220c4eb446188c2 0x118638784610e02 0x176c291831506a1 0xc5640f85f91016) (w 0xf8c30582a50c49 0x1941b2831507f2 0x83c08e83b300c6 0x196c381827f041a)) (q (w 0x1a9c37f86670e02 0x1992031c3830e0a 0x11843c1406587fa 0xa942cc85d6854b) (w 0xbec16042a5800a 0x243c4a44315854e 0xece1e6877286a3 0x27bc33784618eee))) (q (q (w 0x9f428e823b0efa 0x10bc2d985af131e 0x17343c082470ef2 0x1dda276c005054a) (w 0x14644a4460b879a 0x199624285708c4b 0xbf43be87770706 0x1dfa17ec23b0cde)) (q (w 0x15342c2869989d2 0x189417e877306d6 0x15c4032806285fb 0x1c0442887770706) (w 0x18e21786ff0cce 0x185c23983f90bd1 0x97c043804f01be 0x7dc4a180450066)))) (q (q (q (w 0xdac082806103b2 0x1df403180150ee6 0x278c4ef80610232 0x1d14114820f041a) (w 0x1de421782fd12d2 0x1c0c368865b03b2 0x14243c087050d4e 0x13b41c785cd0e02)) (q (w 0x1eea019c2a5000a 0xcc3c24063879a 0x26dc3a240339416 0x836337883e81bf) (w 0x83217ec67b05a5 0x263c28e877d0476 0xc8421782470b5e 0x1de4217837d07ee))) (q (q (w 0x161c3c081d90eea 0x1401987850b9a 0x27b2019c70f054a 0x24fc4d2859f080e) (w 0x984352420d84c2 0xb3435488aa8643 0x249c0fc42cd8a5a 0x1bcc35785090932)) (q (w 0x12141668605041a 0x13143be8773020a 0x25a411d857f0972 0x9840ec82830502) (w 0x24fc1fa861c841b 0x1c0437f850910e2 0x9840ec820d0b66 0x7d44f08254841b))))) (q (q (q (q (w 0x1bcc37685090cc2 0x18e450380a506de 0x10ac21784370866 0x141c785d9041a) (w 0x9842cc82a503b2 0x27bc3bb40058066 0x1dd44b4823b078e 0x3e402540a584fa)) (q (w 0x5c1c0837f013a 0x17fc405863f0c46 0x95437985090052 0x1bb433082530352) (w 0xd3c2d880c703b2 0x198442e82550b66 0x1dd4202893f0dda 0x76400280a5081a))) (q (q (w 0x160198261054a 0x1c3a00bc6ef0dfd 0x226c41e4005800a 0x5c2d94029820a) (w 0xce0788490802f 0x1e6a002c0050ef5 0x143c3404b87b2 0x3e6130861e814b)) (q (w 0x25e2052c0a50e55 0x6a633a881f0206 0x83615483330581 0x227427c88fb1085) (w 0xdbe280859e854b 0x9942d0437f84c6 0x15fa204c4090703 0x161c3bc440d8972)))) (q (q (q (w 0x1df440787768923 0x140621c849089db 0x17fe21589690c7a 0x1e0a30ec3cb0ee9) (w 0x1c0444186258aea 0x1d406f46398b62 0xb8425b83c3022e 0x1b7c409877d0eee)) (q (w 0x18e428a851d0c4a 0x1e042ff842b0a02 0x1406117878281bf 0x1eaa312c4d5095d) (w 0x1144517463987ae 0x1d4112813d077e 0x1df431283d10eee 0x263c13e85150a3a))) (q (q (w 0x1b7c42e85b30b5e 0x1e043c187730aea 0x1d12312c501048e 0x1dd231ec953129e) (w 0x18f43bb46a587ae 0x204c2ff877307a2 0x10ac0ec85750dbe 0x13722ffc6250f06)) (q (w 0x285226ec1d9083a 0x19c2312c2b709f6 0x67c0e5463d891a 0x16c2354c15302a2) (w 0x10741d146ef8a32 0x1b7c42e83508df3 0x1e0c28087810aea 0x37e3c2850101be)))))) (q (q (q (q (q (w 0x1c1614085250b61 0x20f43a6c6b10c19 0x7dc40f80490c4a 0x4140ec89df143a) (w 0x1e1428085fe8c4b 0x1c4a06fc0a501be 0x22a448745ff8796 0xc23e3c8e30f53)) (q (w 0x1c3a40ac451089a 0x14743ec40df81be 0x1aea413c5af121e 0x21d64a486bb820a) (w 0x1e041a887010d5e 0x161c3e143518f0a 0x183c22148798b0a 0x183e20783a28887))) (q (q (w 0x1de244dc3c90f31 0x255c3a248bd8872 0x1a438289410e02 0x186440584db0092) (w 0x764082862503ee 0x10f426e877506fa 0x22f42e787790876 0x194c358887480d3)) (q (w 0x173c2c388c100d2 0x2941a887850f02 0x13a034c70f01be 0xf8a06fc099012a) (w 0x27721a8c6ed0c96 0x1c1226ec4010806 0x207c324880b0e0e 0xf74200840304aa)))) (q (q (q (w 0x9840ec893f06fe 0x53a1eec43d0876 0x71c15c855305f2 0x11c094838d0036) (w 0x182433a883d0c5a 0x7640fc86351016 0x12242458a150a12 0x53e3578105092e)) (q (w 0x40406f832d0c51 0x202c0a786130d06 0x192c33086f50da2 0x14240ec81f90dda) (w 0x125c244856b142a 0x13e437986af020a 0xa0413f828304c2 0x16bc291851d121e))) (q (q (w 0x125a06fc6ed10ba 0x202c08284f90052 0x142435782810506 0x148c0ec82610de6) (w 0x37c376885d0b5e 0x1e0400b87810642 0x11c41e401784c2 0xd1419484db103e)) (q (w 0x125c50a81f90a9a 0x1abc28486d110ba 0x1bcc37a86ed038e 0x41427c859f12f6) (w 0x5c2d6826103b2 0x2a40bc40298f02 0xf7412a84ff008f 0x198c49f859f06fe))))) (q (q (q (q (w 0x37e13081d910e2 0x122406380351019 0x7e4129825501e2 0x1abc2848661092e) (w 0x13e42cf86f30dda 0x1bfc382834f020a 0x9840ec846b01be 0x126c1cc81f8818f)) (q (w 0x167c37986af0a12 0x9840ec810509f2 0x5c3c08029018e 0x5c200bc069014a) (w 0x7d2014c0eb02f6 0x5c38740699062 0x37e41a83a0818f 0x3c609481cb0299))) (q (q (w 0x16bc29488790f09 0x152c4fc85308203 0x1b24370888b0b5e 0x1c042d786270bd6) (w 0xa0c12f86e11116 0x1c04080825d0502 0x7dc02280de8203 0xf9c2b583f5020a)) (q (w 0x37e117834b07d6 0xe2402786150bbd 0x277430983250716 0x224408080df09b6) (w 0x8bc0ec86e11116 0x1a7c126825d04be 0x15d43ba87010b5e 0x193c117887b045e)))) (q (q (q (w 0x1e1206fc22f018e 0x22440fb80450df2 0x76408285750dc2 0x13c44ee4101845e) (w 0x16143cf87a50876 0x1b8427b85ad0b0e 0x97c12e824b0aea 0x40432787ab045e)) (q (w 0x1e0c052822f01be 0x4061be83e481bf 0x190c245848501e1 0xe540f286710c56) (w 0x22442f881f70092 0x1b8437386df1116 0x8bc0ec81050aea 0xa0413f854b04ba))) (q (q (w 0x37c3c1822f0c9e 0x10ec2d740df818e 0x174c4a0896881e3 0x796156839e829f) (w 0x31c052814f01bd 0x1404327878281bf 0x12c206fc0df04c2 0x10ec455414f8a66)) (q (w 0x936246881a8497 0x97610781ab0421 0xd3412fc0cb1015 0x227435a854e8503) (w 0x147427c81ab0342 0xe3640f8280864b 0x61415980b1064a 0x12542ce859f0b62))))))))) (q (q (q (q (q (q (q (q (w 0x1abc438885d1086 0x13e436786cd0d96 0x15321cac51d090a 0x147427c839505ea) (w 0x1b44177849485eb 0x16bc38087030d5e 0x147424284f905ea 0x67c058881c85df)) (q (w 0x167c2a78185065a 0x125444e82a50b3a 0x246443886d11086 0x1c0437f87030d5e) (w 0xa9628e848509f2 0xca4169843306d9 0xdb217ac34d053a 0x1bd42ce832b08de))) (q (q (w 0x19fc17a84950d62 0x153430285eb0d16 0xc94065848509f2 0x16bc1a682ef0b62) (w 0x87217ac51d054a 0xe5c15c4325846a 0xb4a195c32d0cea 0xa74195867b0762)) (q (w 0x1abc43884950b3a 0xd3417a86cf0d9a 0x16bc24284f905de 0xdb2177c51d054a) (w 0xd14237868f05ee 0x15340588185003a 0x21c436788430b3e 0x1adc48c832d1116)))) (q (q (q (w 0xbbc24f861b0bea 0x121428e82a50b5e 0x76c33842a589f2 0x99c12842ef8916) (w 0xbd63a6849484a3 0x7ca17bc3230571 0x1abc28484970ada 0xdb40d4868c8657)) (q (w 0xd1644586cc8353 0x6960d280ef02dd 0xe562a688590ae9 0x1eb21cbc1050e49) (w 0x12521ccc7d7078e 0xa9c17543dd8d5e 0x9c4139802485d7 0x9ce02d81fc84e3))) (q (q (w 0x41c484446f8482 0x140636a86ec89b7 0x14c615b82b11031 0x23c04580cf01cd) (w 0x16b6379859e8adb 0x176a2f5c2430af9 0x39a244c4890916 0x122e047808b00e6)) (q (w 0x4142fac6ad0ae9 0xa144cf85b08c27 0x148c21a85ae8c2b 0x1896141899c8c33) (w 0x9aa313c6d50dbd 0xc62314c5e90cd6 0x99c1b7462b853e 0x18d6196859c86df))))) (q (q (q (q (w 0x16ca324c503142a 0x326143820f0192 0x1812143c34b07d5 0x4fc25b464f8a52) (w 0x198628c883a8ca7 0x15fa335c10511fd 0x33c03e46758982 0x1ab61a6849e8d1b)) (q (w 0x168235ac5d31129 0xfd42ce46c987fe 0x1d360de81408e0f 0x74a3cfc0751119) (w 0x10e42d941d38366 0x206e29385b0901b 0x89221fc43f1155 0x10f42d9483180f6))) (q (q (w 0x216621c890e906b 0x87a425c4c71095 0x76c0fb487580f6 0x3ec40c487981fe) (w 0x8fc08848198206 0x97a44ac1fd0402 0x25ac2ba425f8686 0x28245ec22b03ae)) (q (w 0x10e42d740b7816e 0x15d441988e291a3 0x23be28188ee9067 0x12f447dc1330961) (w 0x24461ba847891ff 0xf8c06280a90135 0x2cc050409b87d6 0x2ce1f98595019a)))) (q (q (q (w 0x19c2493c38913fd 0x9942fc493d8926 0x13fe2ce85a109fe 0x2526136826f0049) (w 0x253e110874d043d 0x137a1dbc56f076d 0x18bc093495789d2 0xc34175830e92d7)) (q (w 0x265e02d83a285d7 0x20320f4c5e503d1 0x28ea2f2c3831392 0x101446d499b83be) (w 0x15341a2849491b7 0x17ba4cec36b056a 0x1b1c375499f8866 0x13e446c46c789de))) (q (q (w 0xf8c26c85ae934f 0x26ce277849689b3 0x27061128157043d 0x16c24e4c52f0b61) (w 0x15fa292c525050a 0x102c2d049d18476 0x100c200881e93ab 0x2786121857e93bf)) (q (w 0x13f42fc49e38996 0x27d6079811093db 0x125c12d80f703f5 0x27e6277848711ca) (w 0x16d249bc9370b61 0x6ac4be45b59236 0x269a4fec52f0b62 0x281e15a89ff880a)))))) (q (q (q (q (q (w 0x282e11e805b0bf5 0x250a508c05b0401 0x8a40828a1510c6 0x236e24288da9287) (w 0x7fa509c2610b3d 0x97a50bc05b047a 0x8cc110425f903e 0x233c0184a1b80ea)) (q (w 0xc2c1a9830e919f 0xce0be803286a7 0x23fa0bec29f05ed 0x123448142f78a72) (w 0x240e243895691ff 0x12309c22f0c25 0x7ac06340058b56 0x5e2d58016818f))) (q (q (w 0x151a06fc14501bd 0x136a2a2c545005e 0x135c37544db89e6 0x160f580048a8f) (w 0x5a063c5ab018d 0x7ac06f4017828a 0x13d627a859c81bf 0xc22d5c07b077d)) (q (w 0x36441b41bf837e 0xc3419a82c48dd7 0x4c045430b8616 0x8724abc0e70172) (w 0x28ec4944a298262 0x28b61e987909457 0x28251ec4850929 0x36414a4a3f8082)))) (q (q (q (w 0x1b5e36b870a9483 0x1672521c1050e19 0x77c3934a458a02 0xb3c30d4a478e52) (w 0x1ba624386e89493 0xf8c0d7834b0625 0x217432585b30b5e 0x2936293861a9497)) (q (w 0x24cc46e4a4f859e 0x294e09e84b094a3 0x23fa52ac2b50c35 0x62c0e84a578592) (w 0x2966152873a8317 0x3a52dc0a50e51 0x77c109406b80d6 0xf44398421384fe))) (q (q (w 0x121c3134a5d8e5a 0x77c4e646278aea 0x1946264865094bf 0xef2530c5270e71) (w 0x28fa531c44d05ba 0x1e41124a3f81aa 0xd5c155831c94cb 0x20b438189228557)) (q (w 0x14742da889c863b 0x106c20f802486af 0x12cc37584b08b6b 0x65c10146eb8442) (w 0x30c13d41998332 0x9cc0ff889d832a 0x299e2e988869247 0x83e494882f041d))))) (q (q (q (q (w 0x11f4240833706f1 0x20be11b89ee866f 0x248a4d9c4871365 0x29a6119892380b6) (w 0x29ae10e80830449 0xe8c19c810f0049 0x16c1d280e503fe 0x9ca505c23d1416)) (q (w 0x10540124a6d8176 0x8dc48a44158832 0x12d616f84b4922b 0x18a2537c4bb0a6e) (w 0x7fc4dd4a718312 0xd3c1894a73844e 0x91410043138b62 0x157423e424583f6))) (q (q (w 0x5d60ba80308abb 0x208253ac92d0b3d 0x277c27f4a778806 0xd3c21e86051016) (w 0x1b84438837f0b66 0x277e36f885d0e0a 0xdfc26e860509fd 0x148c07844dd8506)) (q (w 0x217438289df09ba 0x3c637086df10e2 0x13dc2b8824f09c1 0x23c2127c7010dfe) (w 0x87226ec5270bde 0x218c34944e1827a 0x13144b244ff8d76 0x132c11c857e8bdf)))) (q (q (q (w 0x218e46488968e0b 0x193a464c1350441 0x150c018464f8a56 0xa4410e49df8a82) (w 0x29ee2da83a294f3 0x233e258813d119d 0xc253ec8711319 0x1b0253fc53d0a76)) (q (w 0x1b0609d80310a82 0xf12540c23112ed 0x12b622f807b095a 0x159c2b0819303a1) (w 0x14dc29c80309507 0x2a1617184b68a6f 0x3a418c2931061 0x20c453289df150a))) (q (q (w 0x2a16171800e94cb 0x88a25ac5410969 0x4e2111c9b10262 0x4f41128a650776) (w 0x11742e085bf0062 0x2544e9445f88be 0x17060398030812b 0x9c4101c10f0405)) (q (w 0x16c1d18339084a 0x79c36a49b19002 0x274e19a837883cf 0x1ef2515c48d1455) (w 0xf541e587d7088a 0x25f442d857494cb 0x13a424382f490b7 0x2a26202877a950f))))))) (q (q (q (q (q (q (w 0x2a2e3db88e30f69 0x1fac546c3d50fa1 0x1f3c41987d2951f 0x1e943e387a69523) (w 0x1f1c3f34a938f5a 0x1fda54ac7ed0fea 0x126a54bc457088e 0xa943e64a998dba)) (q (w 0x1bee28c86fa9537 0x16cc54ec8a90929 0x1f5c00c87f2953f 0x1c04357849a8033) (w 0x217441386f09543 0x2a8e37086df1116 0x1f7a1ccc3990f79 0x2a963fa87e709ba))) (q (q (w 0x13a424a88a91201 0x1fd43dd87e70faa 0xb3c3ca4aa78fda 0xc7445b4aa98fb6) (w 0x1eec3f387d50fbe 0x10cc3e8431d8fea 0x1eca555c7ef0f6e 0xa94556c7cd0866)) (q (w 0x1edc5548a4c955f 0x1b743f787db0fc6 0x1bc41a28962949b 0x1f5c3cd87e90fc2) (w 0x2aa454e88269553 0x209e4ad86dd149a 0xc763cc831d0fd9 0x1d02558c12109b9)))) (q (q (q (w 0x1fcc39288a50c26 0x2ad62eb85649567 0x2acc3fa4ab783a2 0x2ae623c87f69567) (w 0x1fc440d88a90a8d 0x184a55dc7e50fba 0x1ba43f84abd89de 0x41438e4abf8fca)) (q (w 0x256c24c85470e72 0x16ca561c6af1583 0xa6a562cac30e02 0x1654017802d0b1a) (w 0x2b2617d83bc958f 0x17a250c48d0941 0x2b2e045808d0172 0x1f9a4a1c2611285))) (q (q (w 0x7644594acd91c6 0x2b3e36e84949167 0x2b3c566cacd0fd9 0x1f84479879a959f) (w 0xf343e948f38f7a 0x1e5e3ff87970f72 0x2823dcc0a50edd 0xa943b547d3816a)) (q (w 0x2943b8876715a3 0x1da23dcc7b915a7 0x143b7870d157a 0xb4017829a957b) (w 0xa4c148803095ab 0x225c0dc80f495af 0x35c1f94ad98062 0x2b6656c8adb81ba))))) (q (q (q (q (w 0x133a56ec00d0585 0x45256fc10b1176 0x159409c8adf1322 0x7042de844908b2) (w 0x2841f980310366 0x15d43f944598012 0x1ac442e86e70b66 0xf2c55d49918d56)) (q (w 0x21742d9878695bf 0x2b8e24c8ae18d56 0x2b8a55dcabb0fe5 0x10ac07b827d12b6) (w 0x2b960e0813915c7 0x16cc532ca650f59 0x10ac24c86ab10ba 0x2b96572803095cf))) (q (q (w 0x2b92574c50d0b65 0x2841f9859108b2 0x8456c80230012 0xab4162827915b6) (w 0x2b7418182fb001a 0x5c39e4459958e 0x2aac28e8aac8e7b 0x1db2556c5b30b62)) (q (w 0x1e8a4dec0a5137a 0x2b7c1d887a511fe 0x211c3c385b30eee 0x256c24c86ab10ba) (w 0x1aac423824c95b7 0x1fbc3ad86f10242 0x1c943fa87e10fd2 0x1f9c27487ec95bb)))) (q (q (q (w 0x1abc5674adf8dba 0x2b74567c5b30e02 0x2bae2158ae592b6 0x2ad222cc59508b1) (w 0x22f255ac1b30382 0x1d6c3fa874104c2 0x25862c389610fe6 0x2bb63f387c70fd9)) (q (w 0x16cc38086af1532 0x42c0ad822112c2 0x6f413e8ab509aa 0x4520adc58701ee) (w 0xe8c0ad84c100b6 0x4e417384450776 0x2b6405083f30856 0xb040108023066a))) (q (q (w 0x11640068009055a 0xc7c2c681c10056 0xbec09c415b958e 0x1ef20adc1c102b6) (w 0x2ba44b0c79b07a2 0x1f4c1d14a9992b6 0x8ac4194ab587e6 0x2b663f487ef0eb6)) (q (w 0x56c2c682ad15c5 0x24563831f156a 0xac0de81b901ea 0xc7a0adc59108b2) (w 0x37406b83f30b22 0x11640ad803088b3 0xf443dd415b958e 0x2a7c3c34ab58f32)))))) (q (q (q (q (q (w 0x16540ad4a9f8dba 0xbec15382c282b7 0x84011827a958f 0x2ba61e587a495c7) (w 0x2bc64fc8aef8eee 0x1ddc57883cb0f55 0x220c4388575044e 0x16cc22287010dfe)) (q (w 0x2aec3c3842b15c2 0x11ea579c58d0b0e 0x175c5798af58166 0xb1c00583030aca) (w 0x163413c82ad058a 0x2bde56384b70b0e 0xfc43381110401 0xfca433c0a1147e))) (q (q (w 0x15942eb886715e6 0x84011833515c6 0x56c13e82ad15ee 0x16340d9802b04f2) (w 0x6f40e084b70b0e 0x219e2c68297158e 0x2bce1818335058d 0xb0c163800b0d35)) (q (w 0x222c56087848d37 0x2bde4df85750dc2 0x1bc43fa4af99576 0x1e4c1eb87a495f7) (w 0x1eac1e587ba95fb 0x11145708afd0a8e 0x132434d83f30856 0x2aec13c85d715f2)))) (q (q (q (w 0x2bfe156858d0b0e 0x2c063d583d50fa9 0x9f42b2886715fd 0x12dc0d9802b15e6) (w 0x219e56381bd0382 0x2ae62ea83bd1571 0x2b8454f8aed15f5 0x2ae4581c42b15db)) (q (w 0x256c2c3858d04fa 0x219c0de81c1096e 0x219e5638af3055a 0x1f8445288db0fad) (w 0x236e3d6879b0fea 0xa5c110807508cd 0x1a6c2e9857707e6 0x2bcc13c84c50aca))) (q (q (w 0x16340d9802b005e 0x2ae643381bd0382 0x1e62582c58d0f0d 0x1f9c3d587ed0bba) (w 0x10ac57084950dba 0x9e413e869b07e6 0x70425b895b0056 0x161c2c68ac7037a)) (q (w 0x224c56945dd855a 0x2b864ad85d9154e 0x15dc05980410441 0xef4570847908f6) (w 0x1b742cf404187e6 0x1f9c41187ec95c3 0x2c2607b88f8960f 0x17742658b030081))))) (q (q (q (q (w 0x2bcc13c827d055a 0x70425b895b0b0e 0x163414b8ac7037a 0x2a9c5578aaa8083) (w 0x2b3c46d45dd92b6 0x2ae40204acf92b6 0xfc3e9404190ce 0x1fcc56c87408fa7)) (q (w 0x57e07b815e90cf 0x2ae63de83cb0fe5 0xf2c3f288230fd5 0x16cc38086af1516) (w 0x121c50348239572 0x1e6c3fa87ef0fae 0x2a9a503c7ad0fd2 0xfca553c7e7090e))) (q (q (w 0x1634020827912ce 0x163406b829a95b3 0x2afa020c04115b2 0x16cc38088830aea) (w 0x1e2a06bc99115f6 0x22da4c8c3cb07ae 0x1f843cd86ab108e 0x1fa43f78afb0f7a)) (q (w 0x2b663fd8782957f 0x1ec2126c1210499 0x13043294b0387a6 0x2c2e22b87f68ca7) (w 0xdda020c5950081 0x7f21bbc303066a 0x20cc3b54b0d847a 0x1f7a587c7690eda)))) (q (q (q (w 0x2c4e3f38b118a4e 0x12dc173c2a705cd 0xfcc3e983a2962b 0xbc015831f162f) (w 0xb422c4b198082 0x12e4457880288b3 0x119c2b285d7098a 0x12ec58a4b1b86ee)) (q (w 0x134c0af8a98962b 0xf400782bb00fe 0x89c1d182ad0442 0xab458a8abb01ae) (w 0xf443b9407f805e 0x6f40ad807e82bf 0xbc58d84450856 0x6cc58c827d052e))) (q (q (w 0x11642c6829b0382 0x2b14582407f8082 0x174c44987851533 0x2c6c03f84c70972) (w 0xbc14b827d055a 0x2c6421581b30382 0x1fe22c858d0536 0xeec110822701ad)) (q (w 0x2b1621582ad096e 0x2a7c05284870ed1 0x2b1444984c10f0a 0x2a7e2ec842b055a) (w 0xf04562c079001d 0x2c7617d82bb1637 0x134458fc2390af9 0x119c54f8b1d099a)))))))) (q (q (q (q (q (q (q (w 0xb9a54fc02f0bb2 0x256c57642e785f6 0x2a7c22282e7096e 0x6f458c842b00fe) (w 0xa6c14b802f0382 0x11640ad827d055a 0x293a020c58d0082 0x298439b407f89de)) (q (w 0x1dac21987c682b7 0x11663b487630eca 0x1fca521ca430e51 0x293e3eb879b07b2) (w 0x29863fa8aa90fdd 0x1ef43cd83d10fe5 0x1062c38040953f 0x102554c2bb0f2d))) (q (q (w 0x206c3be40418b2a 0x85c0474aed8efe 0x246c47f4217810e 0x2c764c887749633) (w 0x2c863cd83c90f79 0x2c8e3b180c70e61 0x5e39180170e7d 0x1eb2592c76f0fea)) (q (w 0x5c3b74b219642 0x1fcc39e8720802f 0x27ac391473d8eda 0x2c9e3f387590fbe) (w 0x102594c91b1035 0x252410040418b22 0x21c42ce8b069657 0x21745764b2d9116)))) (q (q (q (w 0x940cd89130dda 0x2b6c2eb80f70826 0x9f42b283f5160a 0xef41568af30b1a) (w 0x6f425b81b30372 0x10419c81c1158e 0x244e56f88d88827 0x256c15683f50826)) (q (w 0x70456381bd096e 0xf2c3f844138082 0x104c56dc7ab0f76 0x2362209cac7077a) (w 0x2cbe56f88d992b6 0x104c2628b318f0a 0xfd40e081bd096e 0xce41638ac7055a))) (q (q (w 0x13bc57744138082 0x12ec13e8abb11b2 0x2aac47187ce91b3 0xc406885d50902) (w 0x16c4219851506c2 0x217457d8a8b0b66 0x167437986ed0d5e 0x2b6c13e88d915be)) (q (w 0x23661de858d07ea 0x236426284bf1661 0x2bcc16383f50826 0x10419c8279158e) (w 0x89c0474413855a 0x10a406080bd01ae 0x306215827d088a 0x2a4c2ce83911571))))) (q (q (q (q (w 0x119c23a856515be 0x10ac1fa827d0182 0x6cc0e0802f01ba 0x35c0a48ae68183) (w 0x13243ef872309ba 0x1fc454a84870976 0x9f406087e70fea 0x16dc3ef40c18856)) (q (w 0x256c59787ed160e 0x30426284bf0f0e 0x30621583f504fa 0x131425f8b2f154d) (w 0xc454b844708ae 0x163420980dd0182 0xc1457983f5055a 0x161c0208339058e))) (q (q (w 0x1fc44d387ea8183 0x104e56f8b2c8723 0x1bd42ce89db0fa9 0x2b7c1c884950d62) (w 0x10a425b895a8853 0x6f40e085d70aca 0x1abc4a345b78366 0x9dc380819b11b3)) (q (w 0x17643c38893155a 0x256c0d981b904fa 0x16dc26284bf052e 0x105c1fa82ad0582) (w 0xc542c683bd082a 0x103c01783770672 0x85a0cdc0410182 0x2c7a0dcc4c7002a)))) (q (q (q (w 0x39c0dc84d10bb2 0xaec25b8797052e 0xac0e081bd0336 0xef420b839d081e) (w 0xc5406084190b1a 0x1e5a0cdc0410672 0xc5406083bd081e 0x21a0dcc0410672)) (q (w 0xe7414d80d901a2 0xc142c680410336 0x1dba0dcc0c10372 0x85e05287690d8e) (w 0xa6c14b80d9109a 0x9de26384b90e9a 0x85411c84b709a1 0x1764016857d0a92))) (q (q (w 0x3413b829b052e 0x103c1fa82ad0582 0xc54060858d082e 0x6e40cd80410672) (w 0xa5c2ec88928337 0x131426584bf042e 0xfd415681b90336 0x1040608417081e)) (q (w 0x10602083ed0b1a 0x1caa060c3150779 0x1644020419b84c2 0x6e611981fe8083) (w 0x1e943d6881b0f45 0x1eb4063872e842b 0xf643ea42778ec2 0x2943b842978f32)))))) (q (q (q (q (q (w 0x106641585748537 0x2a2a2dbc4570061 0x2a4437084331116 0x1d3626482c08d8f) (w 0xe42415c66d13d5 0xb021c8c7e5090e 0x16dc1de484d898a 0x1062ca80408b6f)) (q (w 0x1f6e3ed85270fc5 0x1f6c28e85190fb1 0x251e46e877e8fb7 0x2a463d283d50f9d) (w 0x1bd42ba8a130ed9 0x2b0427786b10dce 0x3dc5398574952f 0x220c2a384990fca))) (q (q (w 0x256c4a386f30d5e 0x103c46a4aad873a 0x2bbe082873e95cf 0x1db43ab827f1575) (w 0xfcc51f83be9577 0x83416080210672 0x4f455b4b079592 0xfcc51f82250952)) (q (w 0x8401183350672 0x10410682c109a6 0x2c7e4cb87f6956f 0x1b1458f8a6911a9) (w 0x12ec4ad8783157a 0x16345838b05156e 0xfcc51f89c094d3 0x1d3401083330672)))) (q (q (q (w 0x1da2199c04114d2 0x251c2a3859b12e6 0x1d364ad8495135a 0x23524b9cb070f2d) (w 0x1b1458f83f5155a 0x256c55d8785157a 0xccc4b984bb0992 0x16341568b05160e)) (q (w 0xd8404f80308667 0x12ac254813d001e 0x87c0ab84d30532 0x8419a8a3f044a) (w 0x27e10682c107e6 0x1c6c3b380df0e6d 0x1b9c3bf882d11e2 0x89c119857515fe))) (q (q (w 0x334112821f022e 0x9e401083f3147e 0x132425d8b05058a 0x265c57b40df813e) (w 0x11ec23c878301be 0x27c18184bb0992 0x33458b409f855a 0x126206fc3f308f6)) (q (w 0x55e3b48a43090e 0xb04161833501bd 0x70a255cae7041a 0x24018814302ee) (w 0xfcc0598361019a 0x50e16282790046 0x25a43bf8a970e51 0x50c4cb8af9137e))))) (q (q (q (q (w 0x1e143c185550abe 0x12ec264847b08f2 0x27c25582fb0606 0xccc57382ad160a) (w 0x1fda04fc58d0082 0x2af43b641779592 0x1b920e1c6c5014a 0x1da2199c753135a)) (q (w 0x149c40844ab8dd2 0x1dbc3ef87e70eb2 0x157e18184788aab 0x1fd457d880711b9) (w 0x1a3404546c58fd2 0x12aa346c08f0d22 0x1d62255c33304fe 0x1d92374c76f04fe))) (q (q (w 0x2943b6875f07b2 0x25ce16183ed132e 0x16ca4d6c82f0f2d 0x222c42e85550956) (w 0x2b62534c6e10dbe 0x29a42ba8a97932e 0x25cc25e89ad1576 0x10ac15682c3149e)) (q (w 0x2c7c0e1497387da 0x256c1f688030032 0x2acc4cb8a648387 0x23640fd49ad8fe6) (w 0x23664c78ae30e02 0xccc2a3822d0e39 0x89c46c82c48667 0x29a44de8575132e)))) (q (q (q (w 0x256c0e189ad1576 0x25cc17d84bb0992 0x10ac02082ad07da 0x3a0e1c58d013e) (w 0x116c36980310d42 0x4f458a46a188ae 0x8724b9c0310a72 0x26b60188131046e)) (q (w 0x111c225897309a6 0x222c25549bd888a 0x35c2ba86e90dc2 0x35c4cb89ba81af) (w 0x2ab645486e494d3 0x1fc43ab84ef0db6 0x29a4559c76d0fca 0x11142158a9f14d3))) (q (q (w 0x1ff44cb87f8956f 0x2a7c3fccabb01ae 0xb0c4de8ab7097a 0x2b9c2158041055a) (w 0x163404f81c3088a 0x151c58885ae8ffb 0x1b8436f888b10ba 0x7ea4dec5750efe)) (q (w 0x89c4df821d13ea 0xb140118ae3137a 0x2ade15687870856 0xab44de8997137d) (w 0x2b9c3c3842b156e 0x151c29388b0956f 0x2adc3f287f10fba 0x22c615687870856))))))) (q (q (q (q (q (q (w 0x211c40983b70949 0x1aac090822d05ea 0x1f84392875b03be 0x1ef43fa8afb114a) (w 0xede4ad87710fe6 0x1e1438086af0665 0xcce1db80d7131e 0x1d5c3ee882b0a8d)) (q (w 0xccc3f287210fe2 0x12ec26488b1076e 0x10ac0e184450ffa 0x163402082ad013e) (w 0x70e53287f2813f 0x27a1dbc27f0e91 0x1d0c523409f8b0e 0x1d5e42a85748e43))) (q (q (w 0x1e1c3bb88fd0ef5 0x1ff64df888e8fe7 0x20ae052876d0ee2 0xf0442ac03d001d) (w 0x22c61308256914b 0x1ca43b3822f0ead 0x2943b6870d1486 0x27e2c8809e845f)) (q (w 0x1d5e0188b0b07e5 0x291e00780a10272 0x444532cae30401 0x116c5644ab78046) (w 0x245238abd8fee 0x8413c88d5156e 0x133c26a82fb058a 0x2af43e98756948f)))) (q (q (q (w 0x9e446a800f0272 0x22943fb475785f6 0x133c52387570012 0xc23abc4d505f6) (w 0x2bd4523c44b088e 0x14455ec00f0272 0x2354181875714ca 0xbec25b89f504f2)) (q (w 0xb1401184cf09aa 0x2945398b0e84f3 0x3c02f813b0e7a 0x64052845880bf) (w 0x35c4528a7288b3 0x10ac03c88670e7a 0x2422c8ac90782 0x27d401082ad00be))) (q (q (w 0x133c26a82fb096e 0x157a02fc2c50046 0x1d5e26a855f8baa 0x4f439e89bb01ad) (w 0x111454980311572 0x1d5c215844b088e 0xab425b827900be 0x235426a82fb099e)) (q (w 0x9e60bb84d480bf 0x3dc0e18aa10b5d 0x10ac56f800f01ea 0xf455b4757855a) (w 0x119c1e087570012 0xd7c2a4802b0376 0xb1426a82fb04f2 0x133c02f84a90a2a))))) (q (q (q (q (w 0x1f94243824e84f3 0x2b841bd83cb0eda 0x1bfc35788711516 0x2a4c55c85af0e02) (w 0x157c2158445152a 0x135456f82ad04f2 0x93e02f851511aa 0x26a413cc06f001d)) (q (w 0xf0422d84570062 0x1d5e26a82fb1592 0x9dc55c83cb1645 0x4543ab82778e7a) (w 0xb14011805f049e 0x456486800e80bf 0x93e2ba86c71555 0x43453986c781ae))) (q (q (w 0xe4400c800f022a 0x89c10c86c6822b 0x12dc08a86910086 0x802021c3910032) (w 0x45608680f5031a 0x1a24113824f111d 0x10c28a84a9022a 0xe7420a83ef0722)) (q (w 0x2b2400c899707ea 0x135417d84cf055a 0xfb44cb404380be 0x157a021c05f0086) (w 0xc0c17d8abd07e2 0x6361ac831e822b 0x6ec007810d01e9 0x63406f84470a92)))) (q (q (q (w 0x15401281150952 0x10c573860f00ba 0x17c15f8303099e 0x1454415404389aa) (w 0xc41d188a50272 0x116c22b842b07da 0x133c15684591592 0x10c02f84d505f6)) (q (w 0x4e65348866822b 0x112c2238031027a 0x1354156855f0856 0x20410e4201899e) (w 0x10ac09c8219844a 0x80425b818d01be 0x10c08a8ae70c1e 0xc0c17d84cf055a))) (q (q (w 0x1042c6805f09aa 0x2a6c3e84043813e 0x2a540e18abb07aa 0x15d202fc42b1526) (w 0x89c54787831546 0x1a843fb4115952a 0x10ac549805f022a 0x2a742d7405f904a)) (q (w 0x2a4c55c81158fb6 0x17c2af842b088a 0x256c5638adf055a 0x17e2c682c30986) (w 0x3c2a4812f096d 0xfc016802b05ce 0xfcc1d18b17077e 0x4e65098734807f)))))) (q (q (q (q (q (w 0x17c1f98a3f007d 0x842c684cd041a 0x1d44e040218582 0x2acc54b80d6807f) (w 0x12aa01fc42b007e 0xfc3cb418d9152 0x16341568021149e 0xa943c0402180be)) (q (w 0x1df40e1c785007f 0x89615287548403 0x1e0a00cc2010031 0x5cc07a424f937a) (w 0x4ac02c80250212 0x116c22b88a50062 0xafc1d18019077a 0x163401082fb0986))) (q (q (w 0x8dc4bb401980be 0x1abc0af8a8a8043 0x2acc2d787010257 0x12dc28a8021153e) (w 0x111401882e70266 0x37c215844b088e 0x86266820d055a 0x29aa18fc2c1066a)) (q (w 0x17540078483025a 0xf618189c1007a 0x186a1acc4450779 0x77c28b8a87075a) (w 0x1fa43f087bd0eb6 0x45456f87710fde 0xf41ac855f0856 0xbec26183a312b6)))) (q (q (q (w 0x2b7c1568019063e 0x261a00cc05f0b1a 0x1f6c21484130dfe 0xc5416084c312b6) (w 0xfd419c8ae70d8a 0xab4021858d0032 0x662c8809f0082 0xf63a987c70ea9)) (q (w 0x9fc3b487c70ed5 0x10e55c8823007a 0x6202fc0690ae9 0x10143ce40198b0e) (w 0x26543d040698f62 0xc0c23d409f8f3a 0x9540d381708607 0x60c2a6417184ae))) (q (q (w 0x8c40fd41838aa2 0xc7e51187808463 0x11fa0bac17501e9 0x243c3b540cd819a) (w 0x112c06683f286b3 0xe4651887ac819b 0x35606d80d507e5 0x1ce21f7c82d11e5)) (q (w 0x1cea1f8c769018e 0x1dda209c76b018e 0xd643b444298c3a 0x13ac2a743598dfa) (w 0x1d9c509873688b3 0x12a6293877c88ff 0xfbc30645518efe 0xe440ef8121091a))))) (w 0x1fa43f087250eb6 0x246c2aa43918ee2 0x3ef964e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1008898684031033397),(3,224854557343762),(11,76171181910645516604006524),(12,74962108728768922662748346),(14,224855228514332),(16,12756615667408485163876610590418762313959948485541591271293097),(20,1342130966160039973),(25,1342132618984276011),(30,72544183072829204031111222),(31,131949919182951),(32,1062977619862528191),(33,345768095727900536770029436772633652404292),(35,29017651170518961221894171),(37,1144024264971591777),(47,4464382312605236477972),(49,1135024762163830857),(50,104575662488404121520398365),(51,900818888030855220),(52,8265105231898758324310),(53,106663500832919),(63,38388006940724694501367876),(74,27505866598602031528951835),(77,57491017589530227767376192838092308498),(79,1008923978503880788),(82,1144037462735388731),(85,3099395302146019860498),(89,8191345281055142977682),(91,851282594758877330),(96,1049460773398085829),(99,1080956278068961333),(100,115463853326510728799469599),(102,77379554481081764984471711),(106,990912328102043799),(107,345768760504157697594550693127412781711416),(111,557140121178963533486347600058),(112,351306061917175836),(120,13909417057456738754619),(124,563016477834649641),(128,12765570287955625025562),(138,594281949503504278197575073860),(145,1612349146650828835),(149,127248298005555075194232900),(156,114856217815451453128179771),(161,97919273305122441191423629892101890194912019195924401416712814753),(167,1085496718383702182),(171,107603031859696990631264314),(173,8634112153374935605300),(175,13422764119),(182,68623626614880074489707731788935872571),(184,6369414459848786694579663816376346),(186,8670897547437199876254),(187,74961998007773734033236165),(188,29017651170518961221894172),(190,1459212463790161989),(193,1657386792661942317),(197,97318457401512),(198,948332799116057266758961627199),(204,1067454278904684692),(205,98964435607611),(210,1342104577746755623),(212,59152836550375828698353982977071194140),(214,10920972421984172711972),(220,100617461989524),(223,131405465313438),(225,138554572267623),(226,6789163017631221293095),(233,131954214576300),(242,14765695045),(243,1860040527677186067),(244,19949416089176902293798930),(256,138554573111423),(257,6936804533563641110676),(262,13624737989),(263,2292177235513468507785855307759638),(265,11437553315291882373142),(266,115461787773155301506318398),(267,42208100612816659070807632221452337220),(268,104465886920853),(273,631416825582943192566702874774),(274,8855256880340144021558),(279,628948501844300469147173978180),(280,846777347407683748),(290,74961259975859206752632996),(293,1720444883556851791),(294,13208377722364716572713),(295,623996741834759889793652916280),(296,208915598319661),(302,11437233557518980341782),(303,28714976930695593230434332),(312,139101912670389),(313,117110606332085),(314,112712626946228),(315,628948502213190328919145218216),(316,118210520432791),(320,1765463285496799278),(323,104576178997238185388007450),(324,2877975834164675854366),(331,1135030264822464633),(332,1040435979809480854),(333,9371954898027645567102),(338,69827377897575),(341,119860459299015),(358,4685936919366223913033),(362,208915598368813),(371,1049456374747553989),(373,70126184003807081819349128),(375,229253677752355),(378,486442641329258546),(379,132506654728361),(382,14462634706242028232770),(385,70428231027305395770663072),(389,8560244123836442230920),(393,945824577541351404649922805790),(394,128106796474565),(398,5152356033651507408396471498244220),(399,131956831412335),(400,1711436585461309493),(402,1121500773102297254),(405,15532644931812305838116),(409,2832537686050059967642956318760707692784500804),(411,77380107905923623541080224),(414,1067481769648562348),(418,3023205),(423,210015244378174),(424,14056842373115293614154),(425,1044948926493917320),(427,4685981958111276548134),(428,115461271264297046370148446),(434,34155733437280435375947804),(435,13577312605488443662409),(439,1711436585461260333),(443,1049461872507076805),(447,1711436585461309485),(448,1711436584052023325),(454,28714792440736857998065692),(456,42207735519535436880519696380266348670),(458,4464621033075992297528),(459,1144006672784990245),(460,1144037465017450622),(473,13422567511),(475,7822239212209657339963),(476,11437553315291949621270),(494,231454446207044),(503,623992510446619157859797033084),(504,72544183090872744565268586),(516,1711436584387567645),(518,136905372786872),(521,8855274923878597517424),(522,121510733455532),(524,544994935116955704),(528,1085495069049020623),(530,139103053717676),(532,14363033721),(543,1720444883556819023),(545,29017724957496355705962526),(556,13577366650333441122352),(559,1148544913539522743),(560,14362935393),(561,108208232837426736717086790),(566,995396683255939208),(567,136903493386421),(575,114856439203432173117735014),(580,26106159122),(581,8265109720107303731336),(583,1008923978503766074),(584,2072666),(592,1612349146919657510),(596,126452360929387),(597,881484036994646731914408919103),(598,77077839584549566758051999),(602,9408884439712907468966),(620,7748737161489540230007468514304082),(621,195720250826797),(622,572015983461122086),(624,1040435979876753583),(630,122059280400470),(632,1630363545428926506),(634,14020507397294648033377),(635,3416427),(639,37783101309035419548426281),(640,209463542431794),(643,132507057873052),(644,3449141),(645,139104396091548),(646,210563053944868),(647,138554573168874),(648,3121521),(658,1720444884227645487),(664,3136257265096450080786),(667,132507192058014),(674,1144046262788374758),(675,1603407919570575428),(680,128658296529007),(686,72846377827951733141807264),(694,1008907482070941832),(696,231453774987314),(701,140754200363189),(725,122060220588191),(726,230905831325756),(730,123709890928812),(731,986406529183105182),(736,118211325837463),(749,213859441066002),(750,42208100627673148689583894508717465668),(751,216058464321554),(752,1085498367583903945),(753,218257487577106),(754,4685914397519326462002),(755,222655534088210),(756,220457182003228),(757,17181909161),(758,4612194985665668808784),(759,140204444623049),(760,3481897),(761,3547445),(762,544994935116857380),(764,213310356422684),(765,905324691513933972),(766,217708402933788),(767,954855488100163624),(768,222656205258780),(769,118779101842672837326028818),(770,213860246470686),(771,3481963),(772,217708537167902),(773,14362091593),(775,123709756711060),(777,544994935116832809),(778,115463853326510728799469615),(780,1720444884227989583),(781,495455339551440964),(782,14228070487),(783,544968544220520489),(784,11363613216609780801565),(786,1720444883153936415),(787,544994384287301682),(788,2804179850670448672796),(789,12175256455500821782597),(790,3252519),(794,1711436585125912645),(795,1121500773102297238),(796,1135023662652399689),(797,3219755),(798,1878059875398467634),(803,3350833),(804,14021128846211247677481),(805,3383643),(807,1751970081485447198),(808,8892235968219987648678),(809,616566079247609626062098907298),(810,15975132598552018321428),(811,20871847992),(813,3449143),(815,3547447),(816,1630372891680661546),(817,3416379),(818,231454110531634),(819,3416411),(821,4612194979067524980777),(822,2941285),(823,136904701452472),(824,229254751731762),(825,2711877),(826,136904701313193),(827,3252549),(830,3252551),(832,3187019),(833,3219787),(836,828761848514101396),(838,529902718903258810434752512136),(841,11363757331797856657449),(842,3416405),(843,3449173),(844,15704399981),(845,7822320315492702863515),(846,37782916629925499966496809),(849,4612194957624632320041),(850,14228070473),(851,3514721),(852,752757008528485587979675664392),(854,13208364209366475989071),(855,3449189),(856,3481957),(858,136905372786913),(860,197370860912702),(861,1603343596931948585),(863,3383659),(864,77077544364569200577241246),(865,1121506819476553878),(868,1711436583985127484),(872,3481969),(873,968378385838825619),(874,227055728476210),(875,762626076966171254961583095862),(876,1071983718196240559),(877,1720444882952609847),(878,131957099831405),(881,563016481458847800),(882,195720318378052),(884,9297996782744386895935),(885,8560329686730864517286),(887,1720444884228071486),(888,13135225823437870047300),(892,139103322153108),(893,38387564223372724793958473),(898,136902688039081),(899,208922041360492),(912,102266796671027),(926,76775940211555689762717816),(929,102266795630643),(934,517288354734894934225781330160116908458010),(971,136354475983048),(975,123709756727479),(980,1607854893543809118),(988,628949711139082007739427618984),(991,1085496718383702214),(1001,102265185853589),(1005,1080992568865448047),(1017,1720514710666395758),(1019,136354475983060),(1020,190088386348008171560517319945287447089084375388373060),(1021,100067638714425),(1022,6641584541099946262622),(1023,123159665246329),(1024,14295793845),(1025,14430027959),(1026,544989436484976690),(1027,3121509),(1028,1071983719337238697),(1029,215509513912350),(1030,1720444882751512638),(1031,127008492937417),(1032,1720444884026351671),(1033,3383607),(1034,123710025162926),(1035,140754200436905),(1036,2804202359321729925138),(1037,1720444883825385534),(1038,2804125800877313556508),(1039,216059135492124),(1040,2878034374362090684444),(1042,1117015867790098630),(1043,42207857223901415250888656636233891908),(1044,3984938122718229372978),(1046,3481959),(1047,118210252169385),(1048,1148536114761744543),(1049,544997684500004920),(1050,1720444882751307807),(1051,131404995747998),(1052,1630371791967707210),(1053,1630365194897940522),(1054,26374594578),(1055,13422567509),(1056,140204444491960),(1057,195720318345252),(1058,1603335349118509092),(1059,3383655),(1060,11363757331797856657444),(1061,136905372737705),(1062,9187564044324349452482),(1063,4685954936513512489010),(1064,127008023060630),(1065,195719982514212),(1066,106663500767381),(1067,1711436584387829820),(1068,14093884491596361850967),(1069,544996034964029478),(1070,3383679),(1071,3137913),(1072,139103322153156),(1073,68010010358603125854814358),(1074,136902688022697),(1076,986406529182982294),(1077,140202833797270),(1078,1720444883154198590),(1079,33249260510082084213694514),(1080,3416445),(1081,1040453574143271062),(1082,968378385838825631),(1083,1603350194404778020),(1084,1387139475112747028),(1085,28253823032),(1086,544992184458739750),(1087,11437841596245636210738),(1088,25703686200),(1089,3449209),(1090,120960574922953),(1091,140754200436937),(1092,4685968447310783823923),(1093,3416421),(1094,123709756727446),(1095,572023680512278584),(1096,3416373),(1097,140754199961781),(1098,9187325324954648723604),(1099,113262516822174),(1100,1071984270166909129),(1101,1135017065582354517),(1102,1135028614817333413),(1103,196819494158374),(1104,196819964190790),(1105,1612358493171146822),(1107,1144036913717919911),(1109,1720444883556876367),(1110,11363446581224343371796),(1111,1035941177416278213),(1112,94905288791508336031121434),(1113,11585118262331840045082),(1114,13208364209366475923529),(1115,13208377722364716834889),(1116,16712007861),(1117,17181909173),(1118,544968543952085028),(1119,210564866211932),(1120,17181909049),(1121,27918278712),(1122,1085495069048692899),(1123,999917328669417622),(1124,1040432681274646678),(1125,70124486727690471777525896),(1126,9445818463007429755055),(1127,8781695141206379913374),(1128,1720444884026613847),(1129,77380144830941916288123055),(1130,121510263562434),(1131,70126220762173494508462216),(1132,41874840221762910506200630978251833412),(1133,628949710917721078856657993854),(1134,208915598762076),(1135,1612380483202375778),(1136,7343049350197241128486661276581930),(1137,195720653922372),(1138,208915598762044),(1139,101167217803285),(1140,195720251088973),(1141,13208332681418425950249),(1142,1711436585058926652),(1143,1603350193397932105),(1144,1612358492768493606),(1146,13577312604388260913200),(1147,13577312605488510935113),(1148,1121499673590669476),(1149,1071984270166581417),(1150,1720444884026662999),(1151,1612358492768493638),(1152,14093884491596361900119),(1153,1630365194897940554),(1154,486442641329111076),(1155,206720266993785),(1156,195720318378020),(1157,1044962120432017571),(1158,1071983718196240547),(1159,1720444884228071518),(1160,9445818456959444811977),(1161,76171182126788057450119236),(1162,968374536541307016),(1163,12544457057050213105732),(1164,3449191),(1165,3137895),(1166,3137847),(1167,13208364209366475661353),(1168,195728975347780),(1169,9298154425777735008437),(1170,1603340847884443689),(1171,218259165700130),(1172,1612350796187099206),(1173,1121514516997472392),(1174,25569468472),(1175,563016480049299512),(1176,563016481123303480),(1177,209465488818270),(1178,4686036005156035477596),(1179,4686036005154961473596),(1180,959367887847686280),(1181,1616854396015837264),(1182,1878060973500547109),(1183,1711436584052023349),(1184,17181909175),(1185,37782916665954296918351913),(1186,1711436585461702748),(1187,208922913775708),(1188,112162871140533),(1189,101167352037439),(1190,4685981961960171487302),(1191,8486331036854419472534),(1192,14899929159),(1193,14899929271),(1194,1657393389933281360),(1195,67707262318292115997835414),(1196,32644797429120939409686569),(1197,15705358435),(1198,77380661380308926557708457),(1199,140204444623079),(1200,1144031966519083129),(1201,111225787599529900138831945),(1202,140204444623080),(1203,1144036913717919918),(1204,100064081469499),(1205,14905212431228647825442),(1206,38387564232380472663433271),(1207,1720444882482815007),(1208,1720475121737383995),(1209,596757527387905490287794249886),(1210,1085496718316462281),(1211,1040435979876753577),(1212,107606351922296704683540516),(1213,4612194985665668546608),(1214,196819964190758),(1215,981901272838471763),(1216,140754200109225),(1217,136902688047273),(1218,122060220735683),(1220,1720493263679242311),(1221,1720444883825385566),(1222,1711436585126076507),(1223,1720477324451766366),(1224,117661166936149),(1225,1053958868621434964),(1227,14765695157),(1228,1008922878186299476),(1229,1616846147799179319),(1230,34156213174252132622835785),(1231,1616862092597141591),(1232,1035950524204638402),(1233,1711436584051974173),(1234,1711436584387518493),(1235,563012082405703748),(1236,131403384914083),(1237,1015914),(1238,927845989125267614),(1239,1044957722989633672),(1240,1139527816062607529),(1241,195721459228708),(1242,968391030960472212),(1243,11437260581316170539046),(1244,1144037465285902431),(1247,98967321780281),(1248,1049443179064270998),(1249,1878054926186668085),(1250,126458199302230),(1251,126458065084500),(1252,1720444883556614191),(1253,38387010757986372278476850),(1254,229255355711538),(1255,140754200355017),(1256,16712007863),(1257,1080978823360086213),(1258,1711436583582269469),(1259,206716306628649),(1260,881506398395621404264207106084),(1261,1135024762164027489),(1262,38386272807148185243189276),(1263,140203773452446),(1264,16712007849),(1265,16711753897),(1266,123159531028567),(1267,181974275031068),(1268,27506124907062259125338139),(1269,13208440772759499759657),(1270,1747458785142210588),(1271,118210252177591),(1272,76775349875233827682181321),(1273,1878059874593038386),(1274,94569275646117),(1275,126038375449184045097173033),(1276,14021128878653820608619),(1277,1720444882952609823),(1278,1720571878760570927),(1279,4612194979067860787268),(1280,127008023060663),(1281,14899929111),(1282,14429184023),(1283,628949711139100022139682095230),(1284,14227824723),(1285,1013427027637084329),(1286,213860716535842),(1287,119855291048031),(1288,117110606307492),(1289,1711436585125765173),(1290,1603340845535633449),(1291,117110136447140),(1292,1657386792662081613),(1293,118209782390950),(1294,11363577187812761837597),(1295,131949919068267),(1296,131957099847791),(1298,1603340846676647972),(1299,17181909046),(1300,855785096552505513),(1301,4169446102448839639090),(1302,1035937872303890517),(1303,1040449724778659998),(1305,125736217911864370571698226),(1306,1008905280698359860),(1307,128654940856372),(1308,1153058405079236648),(1309,197368914526258),(1310,195720318345284),(1312,860289795624386711),(1313,837768498012176421),(1314,4612172461069388365874),(1315,123710025195694),(1316,4058770141606545268804),(1317,68623971425746554798507030023783464990),(1318,5152326321277028183824546329919556),(1319,1144050659827974270),(1320,4686036005155968368732),(1321,1071984270166646959),(1322,4058770141606411051078),(1323,1612398076529303655),(1324,8855247873140889280564),(1325,9371954898027645567028),(1326,963880283500650548),(1327,1878059873988993079),(1328,5152356033651507408396470558113860),(1329,123709488226505),(1331,136905372737737),(1332,2832537686050059942883853301598198537910992964),(1334,959367887847694493),(1335,1085494517682479270),(1336,4021732515179359797276),(1338,563016481123041336),(1339,309513120704309852823695491102),(1340,1148519072331587750),(1341,123709353722004),(1342,1878069771338784859),(1343,140203907735710),(1344,1040435979809628329),(1345,77380144857964063808143528),(1346,1040449724778561682),(1348,123153691680853),(1350,1080987063992320085),(1352,1053965472335077482),(1353,76775645036643200524779588),(1356,4746653365867892362571056335585342),(1360,210563725033508),(1362,76776087758510867172016166),(1363,628949711139100022139815690308),(1364,9150593984538508566723),(1366,210563725353028),(1367,69521499733026347059912799),(1368,4685954936513512267817),(1369,5111781309108729951427243186831428),(1370,1135024767264325753),(1372,1144050659156279381),(1374,39549218668359207433866884238842282130),(1375,5152356033651507408390972999974980),(1376,107603032057855374236033092),(1377,127248076626593098325008452),(1378,968380584794800279),(1379,128107333345477),(1380,1049460773398061253),(1381,7822248248550400082056),(1382,13135216819544397938756),(1383,345768760341898434065071254848346331316286),(1384,8855274894738653503546),(1385,628946083992661239888824565885),(1386,139651869827258),(1387,140201558532279),(1388,136351657132089),(1389,1135043459902242940),(1390,5152356033651507408373378666446916),(1391,138554573144173),(1392,1711499815500619836),(1393,138552223965370),(1394,42208100627673148689394718033385652286),(1395,1013431426891686082),(1396,1053958869158281303),(1397,42208100627673148689579373319655292990),(1398,1720503715952058430),(1399,1135006070465699877),(1400,7708197133425662560639326293565561),(1401,128107333427397),(1406,1053958874460004458),(1408,1135030265627771001),(1409,1008923970047221833),(1410,1794174),(1412,1121499673590669349),(1414,103366241099924),(1417,9298212981914779746415),(1419,67103500542409781338914974),(1420,1724948483452756038),(1421,968382784556425378),(1422,117661972889721),(1424,1144031967324995710),(1425,72543445221109796183203926),(1426,76776087785508279439130748),(1427,886441239089080152942978261116),(1428,1616862092395864126),(1429,918837140468826260),(1431,76171182126845783622516804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441140,get4 s2441140 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441140 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c522aac31f0b5d 0x1b742ce455f8bfe 0x17fe0cd875c8bab 0x18363b083cb0ec5) (w 0x7ea348ca570779 0x10143e846a18482 0x1a43dd46c58fda 0x1e2c581879c80d3)) (q (w 0x1e1236ec9e50d8f 0x250a37ec77b080a 0xd5458b475589f2 0x1caa1aac379005a) (w 0x1db63ae8757818e 0x247c39347c78f0e 0x111406f47098e12 0x27d457181fa9047))) (q (q (w 0x20ae0118235064a 0x11ea433c59115b9 0xd620a1c8d50286 0x50c2158aeb031a) (w 0x7542c8854507de 0xb1441588670046 0x2bcc2c68041055a 0x12fc26584c5158e)) (q (w 0x244a0a1c0190586 0x1e1c1f787750dfa 0x1764449859112b6 0x1f5c24289fe83ab) (w 0x1fd43f087ef0f5a 0x50c15681d4858b 0x12fc26584c50b1a 0x1f1a0a1c0190586)))) (q (q (q (w 0xb0c26584c50b1a 0x265a0a1c1430032 0x132c3e3814315ce 0x1d6a0eac58d0032) (w 0x1fbc39287410eaa 0x2932161c7710fea 0x2afc3c2877d054a 0xcd441183598b22)) (q (w 0xab40ea820d0582 0x7560a18ae70b1a 0x120c042c0850af9 0x75442685d3066a) (w 0x640a1860f15ce 0x2c14550898e83ab 0x2af400789a901ee 0x10ac56f882b00aa))) (q (q (w 0x37c223844b0062 0x138202ac60f0b22 0x1abc37244e18476 0x263c55683f08c1f) (w 0x130458284e10dfb 0x138625c859115be 0x1382161c6fd0585 0x112c173803100aa)) (q (w 0x37c411842b088e 0x130410682c1066a 0x2b9c0ea84bf0972 0x640a18041055a) (w 0x7564cb814280ab 0xfd43c28591165d 0x1543dc82ad03aa 0x75600c84cb0b1a))))) (q (q (q (q (w 0xcd61608339132d 0x1bf62ec85eb09a1 0xc745268aaf104d 0x75437e431d94c2) (w 0x75602a80190b1a 0x1bf64268ae308dd 0x1bf43aac0a50eb9 0x50c2c681d5098e)) (q (w 0xcd20eac0550032 0x7542608755097e 0x163400c814300aa 0xf443d940558b0e) (w 0x27f441041438f22 0xcd6277877e83ab 0x1e9a37ec59500a9 0x14643fa46c58d8a))) (q (q (w 0x2bbc39148238fda 0xd6c1af84b6904f 0x219e3ed85ae9057 0x41438d85270e39) (w 0x256c3fe815b0932 0x1ff648386e11116 0x20aa452c9191169 0x6c425b413f827e)) (q (w 0x1dda415c5390aca 0x8b438748a987a2 0x1e3a489c74511e7 0x1e8a4a1c3d507ae) (w 0x1eac3ce878900fe 0x1e0203fcafd1322 0x1b924c3c77f121e 0x13a43f287eb0f52)))) (q (q (q (w 0x26723f5c7e50fd6 0x16ba4cac4870a32 0x1b64534499d8aa2 0x10ac22380310a72) (w 0x265c03a8ad88a73 0xab43f5888f0782 0x26ee1ea877a9353 0x2c824dec7870fd6)) (q (w 0x28a24f2c85d133a 0x134c12787f9044e 0x1fe425e85388ff3 0x112c01884450856) (w 0x1fc3c14539888e 0x25cc58e8ab280ff 0xab4582853900fe 0x164421582a70082))) (q (q (w 0x112c22386fd0b2a 0x2a9203fc58d088a 0x1abc438811715e2 0x89c38086ff043a) (w 0x93c4ce87fd0666 0x12ec2648b050f06 0xab4222807f0576 0x16342c8842b0082)) (q (w 0x266203fc6fd0b2a 0x8b43a443339286 0x265c46c82c68a73 0x89c3ff89ef15b2) (w 0x10ac4ad8783049e 0xc23fcc2ad149e 0x115c22d83771056 0x175c3fc8797054e)))))) (q (q (q (q (q (w 0x16542c685910082 0x1dfa1bbc07f0dfa 0x21c458085d793f2 0x89c38086ff0d5e) (w 0x2c143c1824f133a 0xaec25d84c9045e 0x1bf4156807f06ee 0x16442c685950856)) (q (w 0x4f4119821c80ff 0xaf41bc8020845f 0x111c26a858d0b22 0x2ae44c887ea8043) (w 0x10ac15680211526 0x862c684450b22 0x256c26789ad0085 0x10e15685910b1a))) (q (q (w 0xf406b822d0abd 0x8bc5498ab90fd6 0x2a4c02184c304ee 0x112c01880210576) (w 0x10ac1568447088a 0x2a4a010c5910b1a 0x14543f589a91286 0x116c0188133096e)) (q (w 0x1354527879708ae 0xab421582a7099a 0x10ac4de8a92807b 0x1fc010803d0576) (w 0x104156858d0b22 0x862c385950dfa 0x2cc01ec55d08f5 0x1bf400582a90042)))) (q (q (q (w 0x1f4c1d1869a8087 0x354434879680ff 0x165415383f300fe 0xaec0bb40d78552) (w 0x8402180d702ef 0x274c23d40438dfa 0x2c059807f005a 0xc0c15483f30b2a)) (q (w 0x1fe00582a90166 0xa9c06bc3bd0f2d 0x10c03f817700fe 0x120a010c6fd0042) (w 0x2b0c413404395e6 0x251c281804680ff 0x1fc4498b270e9a 0x131c24a8499030e))) (q (q (w 0x12e448c86af12b6 0x1c0437f88710cc6 0xe3c58284b9133a 0x174c23582ad07b6) (w 0x10e2e9842b0086 0x2a62023c0850745 0x1aac12083ef0956 0x15f458289e50476)) (q (w 0x10ac1568043008e 0x11142e984c7098a 0x842ca858d0972 0x2672021c5870b22) (w 0x1e1c3c28ac30e02 0x10ac156858d132e 0x842c884b9098e 0x1c04357815680ff))))) (q (q (q (q (w 0x236c350899d014a 0x8c57181110b1a 0x34156807f058e 0x131426384b90856) (w 0x16442ca80430042 0x1c72021c5870dfa 0x2b7203fc6e5142a 0x1b9439c40858402)) (q (w 0x1c04357807f80fe 0x454590415795be 0x256c24a411592b6 0x219c38086af15be) (w 0xab43298add055a 0xc720bbc2a7001a 0x26543ea422f8982 0x93e3f387990f56))) (q (q (w 0x28a213bc4cb0db9 0xd7c2a443038472 0x133622d85b686ef 0x104c3af86fb0ec9) (w 0xa6c0528b2307e2 0x13344cb829b95be 0xab415d84cd045e 0xc2266ca47054e)) (q (w 0x2b4a267c45708b6 0x1b7425f8141064a 0xab4553800d02ee 0x1334267827702ef) (w 0x9de2158a4706ee 0x1382023c0470905 0x175c3c243778856 0x1c0437f86af10e2)))) (q (q (q (w 0x10ac2688377130e 0x13041ac4377960a 0x1114023857706ee 0xaec15e8379055a) (w 0xb0a023c277005e 0xf0403a899715be 0xb0c2ec85ea8587 0xa9c156804708ce)) (q (w 0x9dc015802f0856 0x2b8c35084e0808f 0xb0e01184d10222 0x4521acc95b07b9) (w 0xab416382c30982 0x237c192411595be 0x219c38081571232 0x2c14042877d0fb6))) (q (q (w 0x132c25f895b0856 0x341568445022a 0x21602382770856 0x45656f824f0fd9) (w 0x55e57186a10ea9 0x219a127c0230222 0x454567818d831a 0x13041818115940e)) (q (w 0x93e15682c7049e 0x1d4572818d07dd 0x132c25f83c1058a 0x11c0428467049e) (w 0xab413b802f0056 0x84153800d0082 0x10c21586fd0b22 0x1d52021c58d0b2a))))))) (q (q (q (q (q (q (w 0x2c059803d132e 0x131c154858d0b2a 0x55c2e980cc807b 0xb1c57980230222) (w 0x1314263803d0d36 0x1634006859507e6 0xd5423d403d8552 0x194c31b8754808f)) (q (w 0xb401580d50a92 0x2252042c4d1162e 0x2843e980b7003e 0x11c11780848143) (w 0xab415d83bd057a 0x165400580b3054e 0xf4154858d001a 0x2cc579847a808f))) (q (q (w 0xa6c31b8652810b 0x177408a40b389a2 0x21a405984c11382 0xb401580d50a92) (w 0x1634156869b140e 0x28401581768167 0x151416287b90bba 0x2cc26584bf1592)) (q (w 0x163401e8047010a 0x161c02183f30b2a 0xaa415380210b22 0xab437e800b001a) (w 0xf61f680218082 0x1e8a020c40f1551 0xb1a021c79107ae 0x12fc1634047898a)))) (q (q (q (w 0x16545548018810b 0x1f3a00cc021081e 0x62050c79307b2 0x8401e83390182) (w 0x85c12086888033 0x213400685910b2a 0xce41fa82ad098e 0x842078417073a)) (q (w 0xaec18e40198032 0xef42c8859500aa 0xce41568019062a 0x842078417007a) (w 0x2ba43f240198b1a 0x1c4c09087488167 0x2ce05987b4816f 0x3363d0836b0f11))) (q (q (w 0x1ed43a581210941 0x1e1a06ac7150f66 0x33c19b411592d2 0x2b24214878282af) (w 0x8419c803d058e 0x8043c341778032 0xce40bb8047031b 0x662c680190042)) (q (w 0x62023c3151049 0x183c37940198b0e 0x2b7c56d80b30b3a 0x10415682c70976) (w 0x165402a82a7077a 0x8419c83f50b22 0x11a020c019007a 0x105c208803d0672))))) (q (q (q (q (w 0x22ea020c0210082 0x164414d80478bb2 0x103c1de858d0b2a 0x13040428315082e) (w 0x6402084bf0972 0x860108339007a 0xf63ee88ff0fc9 0x10630286410395)) (q (w 0x16c202ac40f073d 0x10143c74085917e 0x103c4cb40b38f12 0x9840ec825282ef) (w 0x1cbc1158748842f 0x1cb41158746845f 0x1cd4115874e849f 0xf5c117839f081e))) (q (q (w 0x8be2ba824f07b2 0x1d72036c06d001d 0x25c43ae424f92d2 0x1d9c293876884a7) (w 0x165452189b284ef 0x241c370888b0efe 0x1c3c30f872a8537 0xa6e3c2829b0336)) (q (w 0x252a154c1051365 0x15d440d8117044e 0x1adc37086ff11e2 0x1bfc4c488fe857b) (w 0x692161c5270d6e 0xc6426f84e309e6 0x2442001c6030006 0x17442d442c58ba2)))) (q (q (q (w 0xa6e2c3829a858f 0xe341863b0005 0x92612488e50f09 0xd341da82a305a5) (w 0x6c0b784f08547 0xa8c33882490006 0xa04304863b0cfa 0x32c1a684f710e2)) (q (w 0x47c44781eb07b6 0x149c42d811b0242 0x1b9c41688ff0dc2 0x15d436f885d1036) (w 0x21c44fc40038b0e 0x1d1415e801b9116 0x161c113822d0f0a 0xe4ad82ed0006))) (q (q (w 0x61419680b10719 0x239447f89fd1036 0x21744d9854711ba 0x1b7c4458871105a) (w 0x1c5208dc6e10dce 0x23fc16483b1077a 0x15d4113801b0d6e 0x161c21587230236)) (q (w 0xd1c4f3862a82df 0x20e419681850162 0x29444d9854711ca 0x13dc43887010d5e) (w 0x1c8a116c5af0dfe 0x246447f822d0b0e 0xc0b785af0e02 0xa6c26983db0a4e)))))) (q (q (q (q (q (w 0x5be1a4862a8007 0x1252001c0030ef9 0x1dfa124c2b70a06 0x248400c40038006) (w 0x9a44ea429b855a 0x140c31a8a3c8547 0x125215ec8711116 0x14bc4be43038662)) (q (w 0x1644001411f823e 0x6840d5814c8007 0xe020d0c1ad0b62 0x10244ee41ad8816) (w 0xc761a0849e8633 0x8b42d7891b0079 0xf63ee87e50a4e 0x1e62001c0030f05))) (q (q (w 0x1bc1df43418c72 0x254c1174355801e 0x1f3408d87ce845f 0xde6352877286ef) (w 0x20821c0c0030992 0xddc21a84370812 0x1da415e89fd00aa 0x20b437088710fb2)) (q (w 0xdde36f885d0dce 0xdda127c24f15d9 0x1b84438876905aa 0x96c118824e86ef) (w 0xddc4d988e501ee 0x217437088711116 0x46c23f42318dbe 0x1654118877f09de)))) (q (q (q (w 0x1b84445829b10e2 0x8bc3cb411b92b6 0x1324400839f081e 0x37c06b422f8856) (w 0x1bd42ce83f50b2a 0x834273855b0d62 0x8bc00c83150536 0x10ac00184c90046)) (q (w 0xcec28940d792b6 0x35c20a839f0032 0xe042c880030236 0x13cc0bd84968033) (w 0x3bc093827f034a 0x18ec341862d11c2 0xa0416580cb0c12 0x23fc40d81ab069a))) (q (q (w 0x13dc416885d11e2 0x1b8437386df1116 0x5dc4a98ad881af 0xf441ec87bb0faa) (w 0x1e6458980d70aea 0xf6c00c87df0fce 0x10ac00184c9028a 0x661c0859112b6)) (q (w 0x35e26d880704a1 0xc6200cc0190f05 0x222c43888ef05aa 0x16bc1168b1881bf) (w 0x46e3c980ef8a4e 0x46c1e880ef0f69 0x1d4a077cab50286 0x9dc13f80a10f3e))))) (q (q (q (q (w 0x2862d785b30a4e 0x1dfc2a382f111fd 0x28438086af1232 0x164408d80ef0b2a) (w 0xf6c00184c90032 0xa6c1cf40a18efa 0x16bc20787010d5e 0x2845898341052e)) (q (w 0x132400c859112b6 0xf43f840038006 0xf6c00c85910006 0x1e2c219878e8007) (w 0x1d8c0ec87308033 0xe2c38002807b 0x222c44889d90ce1 0x3be0ec86d48143))) (q (q (w 0x1e1a0a1c3d70f59 0x50c3cd40038006 0x5de164889e8287 0x5ee50681e70bb5) (w 0x6963db82a50f75 0x6ae3d382a50f55 0x2ee05c80bb03f9 0x1f42001c0030401)) (q (w 0xfd44cb41e7854a 0x6660cc8414841b 0x1dd2001c0030f0d 0x161c001422d9376) (w 0x25f40cf854e8007 0x67e41686d10a42 0x167a001c58d0005 0xa542e1422f8336)))) (q (q (q (w 0xb6016802f0a76 0x1e02118c5c1077d 0x21c4127c59d09f2 0x34406c808c8503) (w 0xa6e072847a852f 0xb2e3af83d10ec5 0xc0a18cc4850e6d 0x28ec4754303865a)) (q (w 0x149c3d6434183be 0x149c3cd43778f4a 0xad437843818f26 0x222c38185b1042a) (w 0x256c45a86b7105a 0x1ef429387b4842b 0x1c741a08752871b 0x9dc293837b059e))) (q (q (w 0x22d213bc3770702 0x266c4f543418d72 0x1e243af874706f6 0xd041cec7110f26) (w 0xea44ad839104ee 0xed61db87608683 0x1adc44584ab056a 0x9dc1ce86e9116a)) (q (w 0x9de4ad83410722 0xad406a866d0a8d 0x1eec3da879d071a 0xad456040d58f16) (w 0x35613b80d48683 0x1aac293884708c5 0xad427785470c36 0x1dd43c287730efe)))))))) (q (q (q (q (q (q (q (w 0x131406a83bd0592 0x356001858d098e 0x211c16788ff0f0d 0x1ddc15a85470d56) (w 0xe361e487b484ef 0x9de3b9877504ee 0x1dd413b889b0f75 0x211c2a8849e84ef)) (q (w 0xd043b943918d56 0x1dd43c2895b0722 0xef444982c90f0e 0x131c26280d504ee) (w 0x3563be80030b1a 0x11e41cf855b0041 0x85213bc0d5081e 0x23f416686ff01be))) (q (q (w 0x1e243d683770866 0x256c3d0879d0ec2 0x1bcc034859c81bf 0x13bc29383591492) (w 0x1a615a8399071a 0x2cc1c0801914a1 0x37c03487930f36 0x149c4a88a5480d3)) (q (w 0xf4c3e740b389de 0x3dc4d940b38166 0x1a4059877281bf 0x163426288db0eea) (w 0x1c1c1cf40698006 0x186c35b82ad10e2 0x1dfc277852711fe 0x46a059c3bd0592)))) (q (q (q (w 0x22943bb40198032 0x6429387f30e02 0x163406a895b0166 0xf6c00184c504ee) (w 0x1ed41e687ce8237 0xf6c05980190236 0xc262827701aa 0x29200cc58d0f0e)) (q (w 0x197c1dc87591126 0xb2411388ff0d7a 0xefc1de857d00c2 0x1e643ea80630fea) (w 0x131400c876f0fce 0x9dc2c68003098e 0x1cdc130869c8033 0x13bc2be82271176))) (q (q (w 0x1d9c38d87d90fbe 0x6600184c70032 0x1bcc48c88ff0efd 0x18e1de82c9128e) (w 0x21743bf85270fe5 0x1e1c03189470dda 0x1634034839f07ea 0x156401080030ba6)) (q (w 0x663be87850032 0x1a32031c3c90ebd 0x62034c05b0482 0x3dc47340198b22) (w 0x35601f87868167 0x1e1a08dcad10ee1 0x6406a4215854a 0xc9200cc7850b1a))))) (q (q (q (q (w 0x145c3f442778282 0x104c3f743418fb6 0xd6410a8b2486b3 0x161c00c877c842b) (w 0x1e603c894e8033 0x15e21acc4e90e71 0x90c05243778032 0x642bf43818eba)) (q (w 0xe4611a857e871b 0xe021ccc9c30dfd 0x1f5a1c0c38d0482 0x79e3ea87cd03ce) (w 0x1d743bf819b11d9 0xe062c683808337 0xdde1c085d306ed 0x8521c6c5c90af1))) (q (q (w 0x160412182410b1a 0x35200cc3770032 0xe041bb80190b92 0x6ac3d640198efa) (w 0x6600c878481ab 0x15e20d5c3c90ee5 0x3bc32642158b8a 0x17342bc41f583ea)) (q (w 0xe062e7857886ef 0x5c200cc5870031 0x140449f439d806a 0x18aa1dbc1d9080a) (w 0x7ac56c43dd8646 0x5be191816e87df 0x22c209ec13d145d 0x12741a043f383b2)))) (q (q (q (w 0x8f44d843418a96 0x10462a18a528817 0x210a03cc00900f1 0x1e0a083c4fd020e) (w 0x173440b44138032 0xe661cc8554886b 0x119c06d80d30d85 0x1b7400984cb135e)) (q (w 0x104c0f5858d014a 0xdd44664463891e 0x1fba233c5d3098a 0x1dcc233839909f2) (w 0xf24117803109ce 0x7ac3c286d50dda 0x1dd43bb837b03b2 0x1124223844b0856))) (q (q (w 0x1d742c3841308c6 0xe64242877c8733 0x104e544859c8733 0x15fa223c1df0e89) (w 0x9343a2444b898a 0xf1c3bd424d8e1e 0x77c4e544638eee 0xdec23fc74508cf)) (q (w 0x10ac2e988930f0e 0x123e3ba80190892 0x70c00c84490f0d 0x161c3bb8485091e) (w 0x15ea0e1c77d0e56 0x46c03184c50ba6 0x161c3b387630ede 0x1ca400c84490ec2)))))) (q (q (q (q (q (w 0x8943ac40638386 0xdac49d88b68237 0x1e8a0e1c7730a2e 0x225c11040d581aa) (w 0x1c3c558877e844b 0xd6439d44498efa 0x123e59488fe86b3 0x12ae3be84dd0efd)) (q (w 0x79a266ca2d0f45 0x133e2c380d5107e 0x133a269c3b90eb9 0x2dc1ab44cf93c6) (w 0x161c2ec40b7876a 0x133c2ca87551176 0xed626389e086af 0x133e2ca83570eaa))) (q (q (w 0x1dcc3bd83d30ee9 0x263a26fc8b9098a 0x137c26744e1923a 0x4c40b2435786ae) (w 0x8944f744cf839a 0x1cfa112c0750476 0x137e39b874114b2 0x1d421abc58d06ad)) (q (w 0x1df208dc75b0236 0x6943d9403f807e 0x138e1e48792834b 0x17ac278c4d10af1) (w 0x16541cc806289e7 0x15a2031c3570ae6 0x165400c43998322 0x661ab8063088a)))) (q (q (q (w 0x12ba031c2411081 0x1e920dfc4b3037e 0xb941de43578a32 0x7060e085488967) (w 0x6fc44b88370961 0xd5e1ab87a689fb 0x6ee0db81bb0961 0x6c60da81b10961)) (q (w 0x6d61ad835f095d 0x39a257c8c50061 0x90433740bb8176 0x146427187b48a03) (w 0x8e4375897689c7 0x14fc47d4513826a 0xd161a2854c8a5f 0x1df43bd81c30eed))) (q (q (w 0x15fa0e1c7810efe 0x66412088010042 0x6664cb805b0482 0x39c05c80bd0745) (w 0x2f635788768173 0x1d9229fc4870cd5 0x9843ef41398272 0x65c2b145458e6e)) (q (w 0x59a2a3c1cf02ce 0x1e620b3c1cf021e 0x24b446e454987b2 0x1566119821e8aa3) (w 0x5f60be867307b9 0x1daa1eec5450ecd 0x15163f6873b04c2 0x4ce099801302c1))))) (q (q (q (q (w 0x1e9a25ac1350969 0x1aec38c40cd819a 0x1caa2adc7cf0e6a 0x15622aec75d01de) (w 0x4944be455980e2 0x3ac12b41258a42 0x191c3474257813a 0xf5c3b9455f8392)) (q (w 0x240a2b9c80f0ad3 0x90c33a45198a32 0x904536808e8af3 0x249c0bc457b80ba) (w 0x7bc13486710bfa 0x121c46e88e50606 0x26cc07f84db10e2 0x4b40b141ef9116))) (q (q (w 0xc0e007807d0216 0xc2a2dbc1a50f79 0x232c018830305ba 0x1eba181c00d0216) (w 0x79a185c37d06f6 0xa5c05d437b87aa 0x144e26085128b83 0x169c13882bf074d)) (q (w 0x23a2ebc46f00b6 0x5540ae821d0b82 0x8ec02d8a170afe 0x5561808014811f) (w 0xb4a0aec5bd0445 0x13ec4f64223853a 0x13ee08a848e853b 0x1df22d2c5a5073d)))) (q (q (q (w 0x13ee3ae877f09f6 0x17062d78a0f0ef5 0x169601183150b49 0x246437282f1093d) (w 0x13a42a686cf0d5e 0x12141b587e90682 0x1fbc3eb879b0fc2 0x127e34c88f685e3)) (q (w 0x1b443b987810ef6 0xbc43ed899d0e06 0x16941de842b0b0a 0x1702178c5c50b9e) (w 0x1dec24f86cb10ba 0x127e3c087db0ee6 0xd0427483451479 0x1e6c3f087e906d6))) (q (q (w 0x161424f87ef0fae 0x164012833b0042 0x10941cf83a3055a 0x13042e785c505e2) (w 0x27842f584350996 0xc9c0538a7085e3 0x2002193c59d0b42 0x234a19dc949057e)) (q (w 0x4544db43418362 0x1e141ff8774868b 0x127e185897e886b 0x1e7208ac1150eb9) (w 0x1dfa185c49f0616 0x29bc018449f890e 0xcae19585ac8b4b 0x20044cb8339084d))))))) (q (q (q (q (q (q (w 0x22d22d6c57b0332 0x1cc29b45c1933e 0x1a422eec8510bc2 0x223c373842b105a) (w 0x34405d45e18aea 0x2ee120892b13de 0x9042bd805b0915 0x6fc06d83c08917)) (q (w 0x36c0df4603836a 0x12bc007460f8776 0x3a257c07300de 0x8f4039806f0606) (w 0xce41d143038026 0x131c2ec461b874a 0x21a30fc5eb0afe 0xc32315c05901ca))) (q (q (w 0x129a186c3750992 0x129e455852d069a 0xf0a316c4e90f25 0x286c03a815902aa) (w 0x26320acc8b90176 0x10941d1463589f2 0x18ee11a81fc8c73 0x17b2323c38310dd)) (q (w 0x31a329c36b07f6 0x16ca32fc4b90982 0x255a0d7c5af035e 0x254c03a891501a6) (w 0x12d4018466b8026 0x1de2148c2910526 0x12d63c382938b1a 0x21e40f980ad0155)))) (q (q (q (w 0x1dda055c0ff0002 0x149c24686470bc2 0x164c3bf88f10416 0x1b9c4168745022a) (w 0x82e3be87870aea 0x1ddc3ae8a030771 0x16cc40685930856 0x2174409820b15da)) (q (w 0x1e1c3a285750dbe 0x191e49189968417 0x1324181c2d90605 0x191c3ba83d70ee6) (w 0x10ac3bb83bd077e 0x16c42d9880d063e 0x19b633287008b63 0x1d740ef837d0b62))) (q (q (w 0x1fec3be81150f0e 0x16c63a288f3044e 0x1644222895109f5 0x191c3ba85b10ef2) (w 0x13ee3c382270ff6 0x7ec0b9805704f5 0x4bc07a803103fe 0xef454282e50216)) (q (w 0x2234222806f00e6 0x42c097817481eb 0xb940378073001e 0x1be1de83bf05c6) (w 0xc437f82f70501 0x10ac228844d131e 0x1de42cb843500de 0x1e143c384fb01ea))))) (q (q (q (q (w 0x1fec323874511e6 0x113c2b9406f844e 0x734328856881eb 0x29fc08b85c31482) (w 0x1adc3c084a50b96 0x1df4246863d1456 0xdf4164807301ea 0x1de41de83bf0efe)) (q (w 0x1bc2c6844f0b16 0x1d740ef86470eea 0x1d1447987fb044e 0x37c50b842880df) (w 0x1ddc1c186d50d56 0x162c3bf858d0ef2 0xce4061842681bf 0x16c4cb80c3874a))) (q (q (w 0xf543ba80f584e6 0x16343fd82270ef6 0x5cc03780de82e7 0x1d740ef85830f0a) (w 0x162c3bf84870b1e 0x37e3fd874511e6 0x1dda0b9c415132d 0x1bfc576880d0bba)) (q (w 0x1d742c9877f0036 0x5d611381df040e 0x291207aca0b01e9 0x1dd421a827b86fa) (w 0x1de424384ef01ea 0x1bbc3c042818b32 0xa0437f820702ea 0x1de447982270036)))) (q (q (q (w 0xf54037877a8037 0x3d43ba806f8852 0x1dfc2c98599044e 0x37c3c388f30036) (w 0x2bb200dc7450ff6 0x119c380842b101e 0x102c3ba837d0ae2 0x1dfc24385e50eee)) (q (w 0x16243ae81df0b0a 0x6c3c28589022a 0x1e1c3a288f30ff6 0x15a400dc77901be) (w 0x1dd207ac58701bf 0x165403740df81be 0x1be3ba80f501be 0x5ca06fc3d90ee5))) (q (q (w 0x1d144798a17021e 0x37a07ac7fb00de 0x29ec3bd80f50036 0x1d144798a17021e) (w 0x6e3fd806f00b6 0xefc24080cf0061 0x33e009830c80df 0x230a06fca050771)) (q (w 0x22044c740f58036 0x5d621c801b02e7 0x26a103c01b10f5 0x7840f185e3062e) (w 0x26c24f86708137 0x23440d785290c12 0x81c380880d12de 0x5d412385930efe)))))) (q (q (q (q (q (w 0x3d433387450872 0x297c3bf409b8706 0x1e1c2c7858b0eba 0x3d43a283830136) (w 0x1dfc4e680f48137 0x16543ae81df0b22 0x3d63a2809b0ef2 0xebc1d584e109a5)) (q (w 0x16342ca878701ea 0x6c3a2809b0ef2 0x3d600d85748137 0x217440980df0db5) (w 0x6c3a280f50dbe 0x195a07ac09b0eee 0xfec4a341758036 0x172c22785c283c3))) (q (q (w 0xa061ec877a840f 0x16fc29d853d0461 0x26c3bb80f50f0e 0x21ac43f82068463) (w 0x21c440981e10ef6 0x8c42ba86e10dbe 0x160c2c587790f0a 0x1d1407a87870b1a)) (q (w 0x15bc04d87770036 0x78629385e081eb 0x214425d81b50c1d 0x1ddc0f0877d09da) (w 0x1824074892683c3 0x223c03b843b150a 0x45c25885150a6e 0x204c064825d0422)))) (q (q (q (w 0x15bc2ba86df10ba 0x108430783bd00c2 0x1dcc10587770e8a 0x1e1c2c9877f03c2) (w 0x16543bc858f0136 0x1de00d80f50eba 0x125c47784031031 0x13bc44588710b3a)) (q (w 0x12f42ba870f0dc2 0x614058826a840f 0x26cc47288dd01fe 0x193c3048669124e) (w 0x21c442e88130192 0x1b7c294852b1116 0x1d142ba888f0dc2 0x1dc1df842b0ade))) (q (q (w 0x7843b9820b040e 0x16543bc83890716 0x164c3bf85890f0a 0x3d43ae858f0f0e) (w 0x26c3bb801b0ad6 0x1b8433384d880ef 0x106207ac6df10ba 0xab400d848709de)) (q (w 0x16641fa8435073e 0x20120f0c01b0aa2 0x77c03b801b090a 0x7843bf85930eba) (w 0x25d43be42078e8a 0x1dfc04d8777040e 0x324189420783c2 0x1c3c36f811d10ba))))) (q (q (q (q (w 0x45c25884bd0aea 0x5d424e8533068a 0x77c10387730416 0x164c3c3875d022a) (w 0x1d140f0877f0b16 0x263a08ec54b0036 0x1b7c42e881301be 0x1e1c04d87770036)) (q (w 0x1e142c4875d0b06 0x6c2ba8745023a 0x1d740ef86268137 0x1de42c885950efe) (w 0x6c3a280770136 0x1e14078877880ef 0x1bbc3bf85850b22 0x1dc3c086df10ba))) (q (q (w 0x60453b409b92d2 0x10f4292859d0b3e 0x13ac1b3854f0876 0x28844c387850ef2) (w 0x164c2c485950efe 0x21c4368885d0eba 0x1b8437386df0136 0x1e0400d87450aea)) (q (w 0x265c21a40df80ee 0x21c42ea822f07ea 0x1dfc27585750dc2 0x162c3bc87850eba) (w 0x1e1c2c685830b1e 0x1dc3c0801b01be 0x19e415c88e281bf 0xffc2018401003a)))) (q (q (q (w 0x1de43bf85d513e6 0x1e1c1bf858d0b16 0x1b8404d888b10e2 0x77c06f80770f02) (w 0x37e00d85750e8a 0x160c3c3809b0ae9 0x26e00d80df0f0a 0x20ca06fc01b1259)) (q (w 0x25141fa843503ca 0x1dfc3c2877901be 0x1d742c985890b2a 0x6c03b87810136) (w 0xfd41cf84348037 0xafc02e802480ef 0x27ba04dc39f0746 0x20541e240df8466))) (q (q (w 0x4d425e814e823b 0x5d62c98770829f 0x6063c7842f0f35 0xef20dac1b5037d) (w 0x4fc01841bf8c06 0x17420f83a2827f 0xf0430783bc80bb 0xb8c1de844d03c3)) (q (w 0xb6c15d8306840f 0x164415584e48417 0xfec1a8898c8423 0xac06c82768463) (w 0x24d206cc235129e 0x7c41cd425d885e 0x1abc34b8571108a 0x1e64152879083e3))))))))) (q (q (q (q (q (q (q (q (w 0xc742a6426b8f2a 0xd442ce42778a3e 0x286c45381588557 0x17620acc23b13de) (w 0xae62bf857d098a 0xbde1ad80db0061 0xc1e22984550061 0xb1a02bc05708d9)) (q (w 0x1cc4ef42c7883a 0xb842ec85b90786 0xd7c0f0430d939e 0x78625f82e1101e) (w 0xc4e39086650ef9 0xc5e3d984390f81 0x8a40a882f310a5 0x1d1409088eb020a))) (q (q (w 0x196444584850e1e 0x1dcc32e882d0be2 0x5461bb84c7098a 0x1d04384858502b5) (w 0x131c32e882d02a2 0x12141bb84b90b06 0x56e2c4875c82a3 0x1d140908229068a)) (q (w 0x160c0a8872b0e1e 0x12e43be8377098e 0x25042e688bb06ee 0xdf43c441518b9a) (w 0xdf43d142f38f1a 0x10e43bb431d8f82 0xd462428828868b 0x13ca1bbc083066d)))) (q (q (q (w 0x78444c437f93c6 0xebe02d856c83c3 0xa620f0c4bf03c1 0x89214cca850776) (w 0x200c172895301ba 0xeec36982988777 0xa6611d89531006 0x22641c685c50619)) (q (w 0x24e2186c4bf139e 0x9044cb848b08ee 0x75c08289048777 0xa5c02c80e68783) (w 0x87e10f808d0116 0x200c10f81550afd 0x9ca0aac0750476 0x129c020421f8676))) (q (q (w 0x1bfc0a680c9023e 0x48431986590d6e 0x121411489f68083 0xfec12e411f83ae) (w 0x6e602d81b884bb 0x5403483bb1175 0xa5e2e284f080d3 0xcee1c1866d1019)) (q (w 0x2b2a1ddc44d12a5 0x8ec00a80790176 0x104c3ba407980ea 0x104e47b87728177) (w 0x1de220aca090ef1 0x2403e4419886a 0x2e00580a28013 0x3a028c051001d))))) (q (q (q (q (w 0x1074162400f80a6 0x1f6242827680a7 0x28203cc29900f1 0x7da050c56b0ade) (w 0x19aa051c1dd0092 0xaf40ea41f7846e 0x254c098881483ab 0x13244ae42779436)) (q (w 0x3fc05082ee858b 0x107e2e484f28143 0x62226c5c91301 0x17142f544538332) (w 0x11b62e9858088ab 0x79223bc5d31281 0x2c2424d41e587ea 0x39c2e78ae28917))) (q (q (w 0x15ec49c8071004a 0x11bc00a808b032a 0x15e44a0805b0372 0x1a2073c2350cde) (w 0x11be2bc82358a02 0x322253c23b0cdd 0x87225cc22b03ae 0x14b435644d38dd6)) (q (w 0xc1c2e144d99156 0xb8c17284ae89c3 0x11e646a8478895f 0x1d7210dc21b096d) (w 0x100c4d144b78b2a 0x13b62da891089cb 0x102278c00f0115 0x13ee0eb8105023e)))) (q (q (q (w 0x152292c58f0eb9 0x34c11240218042 0x200c00a808d06b6 0x1564a9823b00ea) (w 0x16aa112c23304e5 0x232c018445188a2 0x23402880e30216 0xb7400983030116)) (q (w 0x8f41d742d985b2 0xc0e071848085bb 0x149c2e081550eed 0x1df43bf877b0f0e) (w 0x174c4ad84c70ee6 0x10342bf844b0b8e 0x5563a2823b1282 0x21c424a81e50b39))) (q (q (w 0x13fc3e141e59116 0xf02206c7c90f8a 0x103456f8383093e 0x1edc27f87b48783) (w 0x1ad41e0449f8f76 0x163c3ae858b0b1a 0x1dc0cd43c18b06 0x1b5417a86ed055a)) (q (w 0xe0c1ac85830e7e 0xf043998a370d6a 0x1de2c7858b0b1a 0x1de03b82290e55) (w 0x21ac22784b306ed 0x17244e786b50afa 0x66c2c1849e8337 0x163c3ae858b0d6a)))))) (q (q (q (q (q (w 0x172403b88c10e56 0xe34260870e80ef 0x130451c407780ee 0x1e120cdc5c9071a) (w 0x1d74395878109fe 0x89c35a819b0b1e 0x1dfc03b85c90afa 0x1c8203bc58b0b06)) (q (w 0x17242c780771282 0x66e2e4894080ef 0x1c3a17ac58f0e42 0xd6636a86ab124a) (w 0x1f643ef84ff0e35 0x1c5a1acc78106b2 0x1cac1ac8383081a 0x16341accadf12b6))) (q (q (w 0x17242be82270eba 0xdde226838d098a 0x15143f3820f0eb1 0x212403082c907ba) (w 0x9f41df83bd03e6 0x113c35985c30be6 0x163c082849f092e 0xef4164820e8783)) (q (w 0xefc2e1806104fa 0x1c7c38e8715089e 0x1caa107c71b0e16 0x2b7c1bb820f0782) (w 0x1dc2c7875d12b6 0x15f4113819b05ea 0x11341c684c50b92 0x1c3a107c5830b16)))) (q (q (q (w 0x1d7436a864d0d26 0x121426881510f0a 0x22bc1d2877486ef 0x21ac1de802d0102) (w 0xdf41c18777089e 0x17242c787790afa 0x163c26883770b1a 0xe340cd82f500ee)) (q (w 0x83c2e4857d044e 0xb4263837e805b 0x1cac2e4838d00ee 0x2062c5895a805b) (w 0x18c03b802d0ef9 0x14ec2ab806e805b 0x107c037c44f0a7a 0x1de2e4802d071a))) (q (q (w 0x150443581570061 0x1bc22780770a86 0x1be2e4802d071a 0xef417f80830901) (w 0xe342e4857d089e 0x1be22783bf00de 0x1ddc1ac81d90e55 0x11343ae822700c6)) (q (w 0x160c2be8887139e 0x17242c6858b0b1e 0x38c018406380de 0x14d42a18541066e) (w 0x172401685bf00c6 0x1bc031841e80df 0x155c181803080c7 0xe34031853d0a76))))) (q (q (q (q (w 0xb601685c90b7e 0x142436b8a330f0d 0x8ba031c6f310e2 0x454592806309f2) (w 0x89c3c0875d0e42 0x1be2c98ade80c7 0x15341b3828504bd 0x21743668a33130e)) (q (w 0x1de13486ab1116 0x1dfc19589b301ae 0x1c3c2c981051442 0x1dcc395806f03ae) (w 0x18c11387870e8a 0x15fc4e8878113c2 0xe043c2802d0702 0x1aec03b832a80c7))) (q (q (w 0x1dfc08281d701ae 0x1be387872b1442 0x1ba03bc02d0f0d 0x1cac27c82290b26) (w 0x1dc3a287730e1e 0x134414c87810f0a 0x1be01687c700c6 0x18c03784c10319)) (q (w 0x197c3ae406f805a 0x1de03b85890e56 0x18c03785cf09e6 0x22c20c891680c7) (w 0x84c030c061111a 0x289424a81490ad6 0xad435786970cb6 0x1644510406f8eea)))) (q (q (q (w 0x1c042ce88110832 0x182041c7850de6 0x1bc24a83b90ad6 0x20c35786970cb6) (w 0x1e143ba84f9056a 0x1e043b9870f0e8a 0x22ec2e7875d0482 0x22e426080150532)) (q (w 0x186016878700c6 0x18c45d85cf0401 0x13e41a8406f80c2 0x1fd43cd87e10f96) (w 0x9dc08d81df00de 0x184268801901aa 0x173c3c0802d0eba 0x18603188b91176))) (q (q (w 0xad451280b30735 0x1abc34b8773082a 0x13e42ca859d0de6 0x1e043ba85950832) (w 0x22ec2e780610482 0x22ec2e7878500c6 0x106c060406180c6 0x1844cb880108ea)) (q (w 0x18603188bb1172 0x18e3f686610fcd 0x1be0dd818b0ac5 0x223a041c2cf0ee5) (w 0xe72045c5230876 0x12d2059c04f0002 0x2072060c42d0866 0x15342a9817f0346))))))) (q (q (q (q (q (q (w 0x46e26188d681af 0x1df20a4c2b50dc9 0x1e043bf84bf0a2e 0x1df428b877e82af) (w 0x15ec1d7418b8f02 0x6ee3ba819b8482 0x1dec00a877307a6 0x83e0c581570982)) (q (w 0x84e3c2853f0e55 0x8be3bc83fb0f09 0x84e3bd870f0426 0x62c2608781041e) (w 0x28843c3420f8efe 0xfc2107c20f005a 0x16343f481990b2a 0x55c3c983d30f4a))) (q (q (w 0x62e107818b0982 0x841ab806109c5 0x1f8c3f4818b0f9e 0x83c2c6850f02ae) (w 0x160c1078b05143e 0x84a010ca210f0e 0x1dfc3c0858d005a 0x28843c382430482)) (q (w 0x55c10a878682af 0x842bf80211442 0x55e1488a808043 0x22ea08fc11f0d6d) (w 0x174c45d418b8bae 0x7440118210841f 0x18d405e86f28047 0x8461a28778817b)))) (q (q (q (w 0x269c1cd80351079 0xc8c158831a8427 0x31440586830426 0x16bc2d981af0a46) (w 0x1bb442e86f30d2e 0x6be1f284f90b3a 0xc5c21c82a50f91 0x8442d742138b6e)) (q (w 0x856280818c8423 0xb4c1a3834d07c5 0x9a61fa893084bf 0x272148c403125d) (w 0x164419a42a5804e 0x215c3bc88711426 0xb3e3bd887104c2 0x1c3c3498229144d))) (q (q (w 0xb3c2e988911096 0x21c41908780859f 0x162c19a42cf859e 0xbd64388a1305a7) (w 0xf7c49380eb07e5 0xa6014821685ff 0x198c0ec82ff1279 0x21c413085a11426)) (q (w 0x22cc152803285ff 0x19c404e80c5042e 0x198c0ec83930092 0xa8c13085a11426) (w 0x2cc0b883ff10e2 0x180431186170c7e 0x76412882ef0bd2 0x2bc50983310cc6))))) (q (q (q (q (w 0x7e443882610b42 0xcd426b889104c2 0xce0ec88711426 0xcc430b82510bd1) (w 0x21c413085a11426 0xcc1c98037009e 0x7e443885a1015e 0xce44881d904c2)) (q (w 0xcc420182ff0bf9 0x284c0c382610b42 0x179a01bc03310e2 0x19c431f8387070a) (w 0x21c4472849302e2 0xa2024c1870cc6 0xec04e8027018a 0x198c0ec88e502e2))) (q (q (w 0x180431f85e90c46 0x61c13085a10662 0x9e01988711426 0x85c45980eb07be) (w 0x9842d080330cc6 0x412b402990e2 0xa41418037004e 0x17a424986230ce2)) (q (w 0xcc0c3866303b2 0x284c13085a10662 0x1243bb400190e2 0xfbc13e80eb13de) (w 0x188412a83f3044e 0x22440ec80010152 0x168450980330cc6 0x1e1c4388261059e)))) (q (q (q (w 0x664061400185ea 0x90c02d8273132e 0x24421883e6804f 0x190434086050636) (w 0xa60bf80d70392 0xce01285b51109 0x2a01bc3351261 0x6dc12c8595016a)) (q (w 0x3cc0a080d910aa 0x23e431d83250c6e 0x24ac06980b88017 0x540cd403b92a6) (w 0x285c0878a7a8093 0x1a1c18d404f80b6 0x27625d83408123 0xa7c34184ef0635))) (q (q (w 0x130c17081be8153 0x2ce5008332815f 0x1c7205ac537119d 0x243c0d740b98b26) (w 0x1674376885d0c96 0xffc1be84f90556 0x3164d9877e8187 0x26a069cad70439)) (q (w 0x3043bb409b8b6a 0x84c3e240c18ef6 0x11b206bc5b70872 0xc9a06cc4c7047e) (w 0x1c041f283e30db6 0x17f2075c69f0de6 0xfac1f3892707fa 0x7404985de821f)))))) (q (q (q (q (q (w 0x19fc33d810701fe 0x24e0588178803b 0xc2083c00d0221 0x5c6210853714a6) (w 0x80a0bcc6831015 0x16c21285a7047a 0x14742c18786830f 0x16ec2de8360835f)) (q (w 0x1ac04341b795ae 0x162c010406b81c6 0x7260738068810f 0x256444885050081) (w 0x4140eb822903e6 0x7e62e388ba83e7 0x12ec29a809d1505 0x84e11b85fa8407))) (q (q (w 0x85e15f8371061d 0x58e0b1818f02c9 0x58c096806d09e1 0x85c01283530576) (w 0xb72036c013046e 0xf3c3bd405780ae 0x15c4cb412d8eee 0x6d202bc013047a)) (q (w 0x6d640782e108b6 0x1eda10bc58b0f0d 0xe8211fc7b1017a 0x3cc0a04255860a) (w 0x1f42ef82fc81e7 0x1adc36688a10246 0x5e2c980168283 0x88406ec0dd112d)))) (q (q (q (w 0xb244a6425786b6 0x9664a988030856 0x47e242811f123d 0x1262152c1e100c1) (w 0xf8428c42ab8912 0x56a16ec6bf0daa 0xb43c38151018e 0xe0426588bb0e56)) (q (w 0x1da177c7850b9e 0x173c27983811176 0x16243c2407782a2 0x1e14177807685eb) (w 0x5ee0bd868a80ef 0x972177c3c70eed 0x784231425d866a 0x10bc061878085fb))) (q (q (w 0x1e1c1c780190ef2 0xc0e2c9894685ff 0x8a408286710081 0x99c3a2870f03ae) (w 0x75c3a24041890a 0x10436486f30ae2 0x1df4242837d0e56 0xe3c00c87791172)) (q (w 0xbfc262854b0f0e 0xbf63bd89e305fa 0xbfe3b983d30ef5 0x24cc4a342fd85fa) (w 0x17644a043178042 0x20fa190c2fd0b32 0xc8417e823b0896 0x129c36e42fd8ef6))))) (q (q (q (q (w 0x18dc16481b68643 0x20e439584a30622 0x1c3c3bf8925028e 0x125c2e380210efa) (w 0x1b4430383630a9e 0x1bd42f686af1232 0x256c4a383350de6 0x171c3bd84050042)) (q (w 0x1d44f1858b05fa 0xbf44a085c70f02 0x1e40ae8952828f 0x8ec1c78941028e) (w 0x1df20a3c2fd00ea 0x16020dbc781017a 0x171c17f84c50476 0x7412f42ff85fa))) (q (q (w 0x227c12480bd0542 0xf4c1e389c50f66 0x2464357821d022e 0x192c1f283e30de6) (w 0xdf420286c90dda 0x97e1e389c4803b 0x1d74147823b0039 0xbfc3c0825f076e)) (q (w 0x51c060837d0ef6 0x7617e858d0ef2 0x3ec14f809503d1 0x28f412487150206) (w 0x1ecc382823f09f2 0x8141c783c70dba 0x741f186f30d5e 0x192c1f286d50072)))) (q (q (q (w 0x101417f86c90dda 0x51c060837d0ef6 0x97c17e858d0ef2 0x1dec0a382ff0f02) (w 0x23e407b81b6803b 0xe612d858d0ef2 0x1dec01c858f0bfd 0x7600e82fd05fe)) (q (w 0x2b5c172821b0789 0xc425688308073 0xc8204ac5410a86 0x7600e8299071e) (w 0x251c28883350825 0x3ee2c5854b0042 0x40e17e877b080a 0xbf4081895f0f01))) (q (q (w 0x257c18684628207 0x8c2081c2fd0206 0x202c28b84310636 0x177c03e81410d0e) (w 0x78c15882b7000e 0x3b448c86d1033e 0x1bd44388a45134e 0xf4c27c80bd0de6)) (q (w 0x2f61be84050c6a 0x1cec2e3888700cd 0x1c9c39b8319017a 0xbf42c687790ef6) (w 0x118c1d48103003a 0x98416985a280cf 0x15c4379858f0eba 0x1de41be877b080a)))))))) (q (q (q (q (q (q (w 0x1d0a05ec2fd0b1a 0xbf404080bd0b1e 0x760338103003a 0x176a033c2fd03f2) (w 0x269c24b829f01fa 0x135c18d40818912 0x25ec2f180210d0a 0xa7c0db817f01fa)) (q (w 0x204308804d0736 0x40c1be840504c6 0x1a5c033801d03d6 0xe3c27a86f30d5e) (w 0xbf42c687790ef6 0xc6c28d816c803b 0x1a0424489a7053e 0x19400e85f906ca))) (q (q (w 0x192c1f280970132 0x10141c784f50dda 0x8c419f83690eba 0xbf42c6877906fa) (w 0xd2c2f6401d8ef6 0x68c070404d867e 0x744aa84730aa6 0x1bd43688231009a)) (q (w 0x25c03286f70d4e 0x13d4376864b07ca 0xdf43bd8405071e 0xbf42c687790eba) (w 0x163c17e401d89f2 0x21c4aa401d803a 0x18d437a86d108e2 0xbf42c6877900ce)))) (q (q (q (w 0x19c3c0801d0ef6 0x74016818c803b 0x7453381e10b32 0x1ddc21c80c2809b) (w 0x16543bc878100cf 0xb43c3804d14ce 0x164c18b404d803a 0x1de41ff87770872)) (q (w 0x7401687870b2a 0x1d7406387868103 0xb402689e3010f 0xb410a872b003a) (w 0x745338599003a 0x263c00c80d6809b 0xb3c12186ff0cea 0xb43c3875d010e))) (q (q (w 0x1cac0308599071e 0x1de2043c04d003a 0x184043859500ce 0x7401687870f02) (w 0xad40f84067809a 0x1042d087730de6 0x1de4242837d07fe 0x1ad440b80190efa)) (q (w 0x1341c7802d0f0e 0x19c2e9854b0e56 0x2043b64041803a 0x174c030802d0f0e) (w 0x13400e80411282 0x9ac1e481a480cf 0x174c03080670a26 0x7401687871282))))) (q (q (q (q (w 0x106020804d0b32 0x19e07180710119 0x10600e820f0081 0x1843bb804d0355) (w 0x76020804d003a 0x212c10040418eea 0xb43c3804d8b32 0x20601f878680c3)) (q (w 0x99c27d4087805a 0x8a4043854b03e6 0x1043a280610e1e 0x11dc01687870efa) (w 0x166401687870402 0x148428f802880c3 0x23d415982af12c6 0x278c3b9836b0ca6))) (q (q (w 0x1bb438786d10c96 0x13e44d381050dea 0x8bc0db8635090a 0xfc3c3858d0ef2) (w 0x1843bd85990f02 0x21e1da80298efa 0x7cc133822909f5 0xa42a5801d0eea)) (q (w 0x2363be87870e1e 0x1843c38005096d 0xec3bb4097810e 0x123429387450b82) (w 0x743ba877f0892 0x1843bd842f0efa 0x5404b87790b26 0x1e1c002875d0ee6)))) (q (q (q (w 0x1492002c08700c2 0x31435985f30d26 0x15f411381050b16 0x21c38780050b8e) (w 0x278c04640058052 0x1401485ef0e8a 0xa42f782b90476 0x21e2cc8061000a)) (q (w 0x12ec48582071635 0x1614010408d85c2 0xc4007806a812f 0x4c0b08133025e) (w 0x30e2998562817b 0x254a062c1f70259 0x13640ea40c7902a 0x75c30a40d7890a))) (q (q (w 0xdd42e5820281c3 0x3f614289c881db 0x2c32081c98504f1 0x834497414180b6) (w 0x1d422e88c6828f 0x1420b0c0df15ae 0x5b609d868910e6 0xf6409680af0f35)) (q (w 0x67e020878482ff 0x1ea415441a38b12 0x6ae35a82a4834b 0xab412d848b00fd) (w 0x1abc438839f0b3e 0xc5c38086ff07ea 0x8419a843911a2 0x1ad40d58777036f)))))) (q (q (q (q (q (w 0x2a0f4c7870a26 0x298c13680310516 0x16dc26884510136 0x1e1c26f81b70722) (w 0x164c0f480610b32 0x794161400b8346 0x8140aa800a836f 0x1342c981a30ef2)) (q (w 0x1de43c3859303d2 0x10bc18b400b8346 0x164c3bd804d87f6 0x2e00587870ef2) (w 0x1e1a0f2c98d0ef5 0x164c0aa404d809a 0x2e0d182050016 0xbd20aac6bb0efd))) (q (q (w 0x2e2ca858f0016 0x69424382dd0d55 0x1dec3298780834b 0x16543bc41e98ee6) (w 0x15e411a81a283e3 0x55438741f38016 0x1dfc0f786fe82ab 0x7cc1c782110e56)) (q (w 0x1ad4010807708d6 0xb43c385930346 0x6920d5c1ab0b2a 0x1cd438c855b03ae) (w 0x1e1402687cf0fa2 0x2c3a287870b12 0x164c0d581f30af2 0x1dea026c1f10b1e)))) (q (q (q (w 0x1e140d581a587f6 0x1caa0d5c04d02a2 0x15e43bf870f0552 0x6ac2ce86f30d5e) (w 0x7cc02681510f0a 0xbd2026c1f10b26 0x1360268593066a 0x2020d5c3d30c59)) (q (w 0x20617a858f009a 0x1dfa0f9c04d0ef9 0x1344ad81f3036e 0x1e1419a858f0f0e) (w 0x68c2c9808102a2 0x164c2c48ade8103 0x1de453e86b68347 0x70c4328453049a))) (q (q (w 0x1dec2c4878509d6 0x1e043bf877d0e56 0x20402685930016 0x1e1c293825c836f) (w 0x1df42c9877f0bde 0x5443c2877b009a 0x1ddc0db87790766 0x1dd40cc877b0102)) (q (w 0x5443c2801d0e56 0x10e42554199836e 0x1c3c09085950ef2 0x1e1c00585930e8a) (w 0x1df40408777005a 0x802090c199009a 0xb43c3804d01b2 0x66403b872b0b32))))) (q (q (q (q (w 0x13403040d98242 0x21a090c0d900ee 0x1e1a0ccc0d9009a 0x75c2be85c5109e) (w 0x304005874501b2 0x1343be877f0242 0x1de404087770706 0x1e1412185930b0e)) (q (w 0x24043c340c18332 0x93441687030b06 0x1dec3c281510f02 0x1ddc3bf877d010e) (w 0x364040804d0b26 0x2e06081210016 0x16343bc802103d1 0x1caa026c335005a))) (q (q (w 0x514102808700d2 0x5140a882968103 0x1e12040c0810f0a 0x194c3c240c18b06) (w 0x16343bc84e90b06 0x8401687b10f6a 0x1e2c38a83b50f6e 0x131c38740d98102)) (q (w 0x1343c2412192ca 0xbc414b404d8242 0x20406c8121009a 0x18426f404d8b16) (w 0x20603b8599005a 0x366016800b0f8d 0x362090c5910ef1 0x19bc10040d98482)))) (q (q (w 0x1664016878701b2 0x7243ab40d980ee 0x1dc005875d007e 0xb606c802d0f0e) (w 0x13c01685790101 0x184395402d805a 0x90401680770d6a 0x1dd401685d30afa)) (q (w 0x1e12016c077003a 0x289a01fc151000a 0xfc52d804d0b8e 0x16b41d4802d0016) (w 0x1dd40a88015005a 0xfe0a88785003a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229256563482677),(1,136355080093915),(2,1121522764475244597),(3,224854557343762),(4,963870386755453079),(5,2039995),(7,117111008805013),(11,76171182131321898345160828),(12,136904634491092),(13,1491065),(14,16711131221),(16,136905305702511),(17,589330793994064302261084176552),(19,9298280532616427249833),(20,1121528264046649397),(22,2040033),(25,1013427027637010588),(27,1053911040402358328),(28,77077802691065269777326263),(29,9187487473235683369096),(30,963872586918969395),(31,9187564042675820232872),(32,16711843965),(33,1035944475950522470),(35,9372081033455855206581),(36,9187487472135299309736),(37,1144024264971591777),(38,77078208514926342950273079),(39,123709353795753),(40,106664775925909),(41,9335137992517187444937),(42,1121514518138511528),(43,1008923428009713833),(46,123709353795741),(47,4464382312605236477972),(49,109417084915129651878133802),(50,104575662488404121520398365),(51,1013411083510341768),(52,9187437925391364694184),(53,8301908620568121475208),(54,70125556782979528468537500),(55,596759038729728527849284264104),(60,75263897380746169545056424),(62,13578415989046484197455),(63,13135135721761327120452),(65,109958075703367),(66,4686036005156035461182),(67,136904633720885),(69,4686017992405652463672),(70,8892371098751414640823),(71,9187487472134158459049),(72,15053020588593549762626),(73,29017651170518961222033452),(74,1148549312122904759),(75,139104932986991),(77,1013427027637084332),(78,9445818460257040015535),(79,1008923978503880788),(80,1878047777616207907),(81,11363577186163292930067),(82,1144037462735388731),(84,118781573954090989240541253),(85,762596454446163486473927884835),(87,127008023060649),(89,8523404686582072402041),(90,8892375605648637223070),(91,4300331404681091761832755601326164),(92,102815612354600),(93,1711491017931202668),(94,38552297671518404429357827829213241508),(96,2089084),(97,72846488553457669969150128),(98,1008916829731889273),(99,123709488029870),(100,115463853326510728799469599),(102,8855446078258770772049),(103,1085491218744918185),(105,1148531167026667686),(106,9372081028507381694548),(107,8458710699116307488826641302667292),(110,122609372487847),(111,118210252169397),(112,115463853326510728799494191),(115,9187518997331751395509),(117,8518926508086080329871888023478324),(118,9408924972110761762984),(119,1860040527677186101),(120,13909417057456738754619),(121,1035923583082487973),(122,933445177037821636662268747858),(124,563016477834649641),(125,77078208379769969779155036),(126,1720444883556556847),(128,12765570287955625025562),(129,999917328266444951),(131,107213927809189),(135,7017953911644213741138536682504218),(138,139650460467263),(141,69822882502625414641688712),(142,1013428126947328150),(143,7858808427987819995177),(144,1925210),(145,1612349146650828835),(146,1612350795918270511),(149,127248298005555075194232900),(150,15034138745),(153,70126220838730839815954596),(156,114856217842503288603115616),(158,8523364145387386757278),(159,69823694150352510267965598),(160,117110606307497),(161,1144030867007455353),(163,7859128195660420448312),(164,1603340848153141321),(167,1085496718316200105),(168,16980582641),(170,1603410121479561269),(171,77077581330124838243049641),(172,76775977033002186465271989),(173,2072634),(174,636378257441902125869734109334),(175,13422764119),(176,1148536115969843381),(177,8560118007651766681736),(179,72846340749793457857699976),(182,4685786328807530607137562400448662),(183,1486240109874995269),(184,8892375605649576747166),(185,6863008520379243937848),(186,139653748342842),(187,196825936879654),(188,181974409265182),(189,124834024422115639682359330),(190,3320792278522405650501),(191,76775312950190240126935137),(192,9371954905718522077256),(193,1657386792661942317),(195,9482765986102764806313),(197,1139547609218228405),(198,139654890127590),(205,1121519466813235336),(207,16913473748),(208,115463336817676664395079716),(209,16107659373),(210,123153691680859),(212,59152836550375828698353982977071194140),(213,8633977008551266885717),(214,1711436583582261277),(215,139095805124711),(216,127558852419759),(218,1044962121841565897),(220,117110270763172),(221,1121519464665382996),(223,127558852731078),(224,9372026984762365821119),(226,6789163017631221293095),(233,131954214576300),(234,69293758047160790948467864244087668764),(240,136904701567177),(242,1711491012092592219),(243,9372081028507381792864),(247,15385147566257502584885),(248,1531994),(250,242661032893111665791353634836),(251,1008924527521357993),(256,138554573111423),(259,1044962122244219075),(261,8560329698827103183043),(262,14295670877),(265,905324141758120084),(267,1925246),(268,104465886920853),(271,959377234099372213),(273,12027664488512367419461),(274,117110606323893),(278,15034122361),(290,74961259975859206752632996),(292,1603350193397997645),(293,1720444883556851791),(295,208923316428892),(296,208915598319661),(297,1720477324451766382),(298,8597173647378151014537),(299,8228144178216016732310),(300,7932924180253488562279),(303,1035945568683958357),(308,995364245246672952),(309,9298240003517442941000),(312,139101912670389),(313,117110606332085),(314,112712626946228),(315,1013428125940752553),(316,118210520432791),(317,37782916801080430097506354),(320,15033376841),(323,104576178997238185388007450),(324,2877975834164675854366),(328,4612231004014105788445),(329,2089050),(331,77078356174462170967900328),(332,136904701567159),(333,1013431976714698909),(334,213312839983132),(337,1711436583582212125),(340,1603350194001715241),(341,1752095972680564754),(348,9372081033454781276344),(350,229256563843149),(354,77380661380295731948413097),(355,9335137998564702724284),(357,963880283903303738),(358,4685936919366223913033),(362,208915598368813),(364,4706076166052451088585976752545961),(371,1049456374747553989),(373,70126184003807081819349128),(375,14362091605),(376,1139547609352544425),(377,981901280421765192),(379,122608902586519),(385,208919759659100),(387,140202833862830),(389,119861130461267),(393,15533194440244534345810),(394,128106796474565),(398,1035947775290556499),(399,131956831412335),(409,123159531028601),(410,15704498285),(413,4685936915517463314482),(414,1067481769648562348),(423,210015244378174),(426,122060220678306),(439,1711436585461260333),(444,14228717689),(445,76776087785532471647346773),(458,4464621033075992297528),(459,1144006672784990245),(460,77380144848956864553525421),(474,16712081577),(477,123709488226487),(516,1711436584387567645),(517,139102516584617),(520,1148545463831945391),(521,13577704420305493917793),(522,14631469139),(530,139103053717676),(532,14363033721),(538,138552692940891),(543,1720444883556819023),(545,29017724957496355705962526),(547,12214296627),(549,136905372541112),(552,123709488029855),(553,136904634491061),(554,140204713124009),(556,13577366650333441122352),(559,1148544913539522743),(560,14362935393),(563,4685914399168258334775),(567,1121523315103940789),(572,77379554490085115948474562),(575,6715186853865331507259),(580,26106159122),(583,572015983460925502),(584,2072666),(592,1612349146919657510),(595,136904701452471),(596,126452360929387),(599,8892375605649576878231),(604,115463853326546462927396895),(614,1035944475950366817),(615,72846340749794557503545480),(617,1044962119492493478),(620,14094924830806597451855),(621,195720250826797),(622,572015983461122086),(624,9445881514501254660270),(626,1711436583984865309),(630,77380144799411771429953708),(635,3416427),(638,1044962120968954014),(640,136904701452469),(643,132507057873052),(645,139104396091548),(646,210563053944868),(652,1630372891680661578),(663,1058473471284469929),(664,3136257265096450080786),(667,132507192058014),(668,7822239208911122407465),(675,596759038582046463027678879880),(676,1135017065582633057),(682,1720507014486941790),(684,104465887043743),(685,107603032030833776471711840),(686,1860088912765796434),(687,1517740015546105896),(692,13422764117),(696,231453774987314),(700,16711999657),(722,8892371085554523357342),(730,123709890928812),(750,132506655056073),(755,222655534088210),(757,17181909161),(759,140204444623049),(760,3481897),(762,544994935116857380),(764,213310356422684),(766,217708402933788),(767,102266662002749),(768,222656205258780),(773,14362091593),(774,963886880973070394),(777,544994935116832809),(778,115463853326510728799469615),(780,1720444884227989583),(781,14295867540),(782,14228070487),(783,9372081033454781137065),(786,1720444883153936415),(788,2804179850670448672796),(789,1013427024684040328),(794,1711436585461620827),(796,139102516510868),(797,1121499673590669460),(803,1135024216569479349),(804,14021128846211247677481),(809,37783101322573159217193033),(810,15975132598552018321428),(819,3416411),(824,229254751731762),(827,3252549),(842,3416405),(844,15704399981),(849,4612194957624632320041),(852,752757008528485587979675664392),(855,3449189),(856,3481957),(864,77077544364569200577241246),(866,9298240000219713241181),(867,1008923978503880790),(872,3481969),(874,227055728476210),(876,1071983718196240559),(877,1720444882952609847),(878,123159665344712),(881,563016481458847800),(887,1720444884228071486),(892,139103322153108),(898,136902688039081),(912,102266796671027),(926,76775940211555689762717816),(938,1144037463138140328),(991,1085496718383702214),(1019,136354475983060),(1024,14295793845),(1025,14430027959),(1028,1071983719337238697),(1029,215509513912350),(1031,127008492937417),(1032,1720444884026351671),(1033,3383607),(1034,123710025162926),(1039,216059135492124),(1041,9372081028500267327595),(1046,3481959),(1047,118210252169385),(1049,544997684500004920),(1050,1720444882751307807),(1053,1630365194897940522),(1063,4685954936513512489010),(1064,127008023060630),(1068,14093884491596361850967),(1070,3383679),(1071,3137913),(1072,139103322153156),(1073,68010010358603125854814358),(1078,1720444883154198590),(1080,3416445),(1082,968378385838825631),(1086,544992184458739750),(1088,25703686200),(1089,3449209),(1092,4685968447310783823923),(1093,3416421),(1095,572023680512278584),(1096,3416373),(1099,113262516822174),(1102,1135028614817333413),(1105,1612358493171146822),(1108,14362288201),(1110,11363446581224343371796),(1111,1035941177416278213),(1116,16712007861),(1117,17181909173),(1118,544968543952085028),(1121,27918278712),(1124,1040432681274646678),(1140,195720251088973),(1151,1612358492768493638),(1156,195720318378020),(1158,1071983718196240547),(1159,1720444884228071518),(1161,100066833408057),(1164,3449191),(1171,218259165700130),(1172,1612350796187099206),(1174,25569468472),(1175,563016480049299512),(1176,563016481123303480),(1179,4686036005154961473596),(1184,17181909175),(1187,208922913775708),(1188,112162871140533),(1193,14899929271),(1197,15705358435),(1199,140204444623079),(1200,1144031966519083129),(1202,140204444623080),(1203,1144036913717919918),(1205,14905212431228647825442),(1206,38387564232380472663433271),(1211,1040435979876753577),(1212,107606351922296704683540516),(1217,136902688047273),(1221,1720444883825385566),(1222,1711436585126076507),(1223,1720477324451766366),(1225,1053958868621434964),(1227,14765695157),(1232,1035950524204638402),(1234,1711436584387518493),(1237,1015914),(1242,968391030960472212),(1244,1144037465285902431),(1247,98967321780281),(1249,1878054926186668085),(1251,126458065084500),(1256,16712007863),(1259,206716306628649),(1261,1135024762164027489),(1262,38386272807148185243189276),(1265,16711753897),(1268,27506124907062259125338139),(1271,118210252177591),(1272,76775349875233827682181321),(1277,1720444882952609823),(1278,1720571878760570927),(1286,213860716535842),(1288,117110606307492),(1289,1711436585125765173),(1291,117110136447140),(1292,1657386792662081613),(1293,118209782390950),(1294,11363577187812761837597),(1296,131957099847791),(1302,1035937872303890517),(1306,1008905280698359860),(1310,195720318345284),(1314,4612172461069388365874),(1317,68623971425746554798507030023783464990),(1326,963880283500650548),(1329,123709488226505),(1338,563016481123041336),(1340,1148519072331587750),(1341,123709353722004),(1350,1080987063992320085),(1352,1053965472335077482),(1378,968380584794800279),(1382,13135216819544397938756),(1386,139651869827258),(1388,136351657132089),(1391,138554573144173),(1392,1711499815500619836),(1406,1053958874460004458),(1408,1135030265627771001),(1422,117661972889721),(1429,918837140468826260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441140 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x5431d889d04a9 0x2c0cd805b0372 0x1dea030c9d1005a 0x17140524077805a) (w 0x1260c580488103 0x1d5206cc5c51175 0xbc430f41998016 0x16142ec41b7805a)) (q (w 0x54415c803e8387 0x7406041c9805a 0x39e073846e83d3 0xb40dd41f38016) (w 0x130400a8785003a 0x1b720ddc5011172 0x2c016850101ce 0x6ae0d5899281cf))) (q (q (w 0x19404c84890539 0x10bc1be810108ce 0x16443bc877507ee 0x199c36884130356) (w 0x1e1c40886ff0e06 0x140414c85c50e8a 0x2c3ae81f31176 0x1e0407381bb00ee)) (q (w 0xf9a032c1bb02a2 0x25a04cc10f07f2 0x1960dd806502a2 0x70a04bc0b70f45) (w 0x90403288bb0392 0x97c04b40b7805a 0x6418589b908ce 0x1dc0a880490f02)))) (q (q (q (w 0x2dc3ae8787005a 0x126005874500ca 0x1dd2023c02d008d 0x74023844b00d2) (w 0x11e12080490f0a 0x16143c280610081 0xf1c04f4041808e 0x23c01680770d8e)) (q (w 0x278c016800b02b2 0x904016861e808f 0x17ac0c389968093 0x271c2428a2c80c3) (w 0x1c048809880d3 0xb340c18a1913d2 0x33428e81250246 0xe2c1be82f3063a))) (q (q (w 0x18403484670712 0x1b4402481510f02 0x1bfc38189190cce 0x11c3a2898f0e02) (w 0x114c4f18779085e 0x135c03280770082 0x2c3ae8787005a 0x7fc44e83a68083)) (q (w 0x66c005830504e6 0x16c120857f005a 0x1062c580408093 0x66c00a8061004d) (w 0x194c3c44027805a 0x843c28adf003a 0x11c0c0847e80c3 0xb4005875d0f0e))))) (q (q (q (q (w 0xbcc020895b0ef2 0x36403280270032 0x19400c877900c2 0x1dc0208781004e) (w 0x1d140d5896c811f 0x1d7406c8787008e 0x1de403080210016 0x10401380650032)) (q (w 0x1e0403b808f06d6 0x8645c806509a2 0x119c3a2815905dd 0x1e142e28787085e) (w 0x1de43ba801d06fa 0xb4005875d0032 0x22ec020895b00ee 0x62c024404180ca))) (q (q (w 0xfa010c0210082 0x1e241e6879d076a 0x112c3c28027003a 0x194120802102a2) (w 0xe0c3bb401d80ee 0xcd42d186f30626 0x131c01f89410b16 0x7400585ff12ca)) (q (w 0x1de41fd85c70bde 0x5443c280770b1a 0x8400e81988043 0x292010c3b5005a) (w 0x1d7400e802d076a 0x86010895f0016 0x129c013c46100ed 0xb400e80a4807f)))) (q (q (q (w 0x1e12020c00b0eba 0x1d7439580870102 0x250400e802d0016 0x1c14013403f807e) (w 0xfe02a8027807e 0x274401d83011005 0xfc01dc027005a 0x11c3828772808f)) (q (w 0xbb401f40478eea 0x147412c403f808e 0x1e1c0db87a7008f 0xfc11c80270042) (w 0x254c0ae857c8093 0x12402ac23900ea 0x9a01fc027007e 0x6dc26840498532))) (q (q (w 0x1244e8823b0076 0x1342032c0270042 0x844e8803b00aa 0x104201dc065004e) (w 0x1b0409e80d30aee 0xb94171807b158a 0xef41df80390b86 0x19401d845f012a)) (q (w 0xa643d14039804e 0xe6013803f0072 0x1543c380471459 0x1dc02480210f02) (w 0xb403c80270072 0x9e01c838f004e 0x1c1405281e90071 0xb4005875d004e)))))) (q (q (q (q (q (w 0x278c0524027803a 0x2c016801d0eba 0xe40f487748073 0x1e140d7811e8073) (w 0x1e0401c877d0052 0x1c3c00e872b0042 0x784013874513c6 0x160c07d87848053)) (q (w 0xfb409f802f08ca 0xb8c4da83bd00e6 0xe941fa82c1001a 0x1dc01683a30c36) (w 0x292006c029004e 0x134002878505e2 0xb4005875d093a 0x1cac1d480270e8a))) (q (q (w 0x1952002c029003a 0x41400686b3008a 0x2c390858b02aa 0x143be80210f02) (w 0x74395870f0452 0x15e402080270e8a 0x182002c0050efa 0xa401080770b06)) (q (w 0x162c2c68779000a 0x842bc87810082 0x140148077099a 0x1a420a8570801b) (w 0x1e1c217898f0e02 0xa400e872100ee 0x127400c8779004e 0x660058005001a)))) (q (q (q (w 0x62002c005033d 0x1414b800508aa 0x127401480210032 0x1a8c0604005801a) (w 0x1d14395870f0452 0x8400e80270f02 0x2e020800b0eba 0x1603b80050c15)) (q (w 0x90c00289830ee5 0x252444e40058016 0xce40a08a170816 0x143c1400b9002) (w 0x6619a81e4801b 0xcca005c00b132d 0x143fb401d83ee 0x9e00284d48043))) (q (q (w 0x1f92014c0050fe1 0x1439e402d800a 0xee00282448073 0x2b62001c0050005) (w 0x8dc1104005800a 0x2054098803f80ea 0x74c4bb404192a6 0x11e09a811b02c6)) (q (w 0x130c02384cf0b49 0x26fc0628004808f 0x20bc06e803e8093 0x1561408772809b) (w 0x1d446440498092 0x4d4009804680c3 0x26fc03088a8808f 0x11a032c227000a))))) (q (q (q (q (w 0x1dca023c01300ce 0x14113804700ca 0x29e2023c049137e 0x179c4b540658262) (w 0xec442781dd03b6 0xec426e82d1075a 0x81411380650f0e 0x674023877d028a)) (q (w 0x1cac40187770efe 0xa22034c005137e 0x10fc06583ab1386 0x1ce3c3848f1316) (w 0x1adc416870300ca 0x200c3bb80691252 0x26fc0028205044e 0x1dfc246819d0e56))) (q (q (w 0x1ca032c0470efa 0x12343958005040a 0x29e4023877d0efe 0x14098819d044e) (w 0x20b438186b7137e 0x11c3be877f1252 0x1a401f877680d3 0x1409880650592)) (q (w 0xcec3bc403f937e 0x6cc44481650006 0x1e1c18f821d04fa 0x11c3be822714f2) (w 0x1043bb81310026 0xe00289bf0092 0xb200dc01b0019 0x10a4006402d95fa)))) (q (q (q (w 0x18611b806080cb 0xa2034c4c302ad 0x130c09940299602 0x1de19780a880e7) (w 0x27c200ec01d0041 0x8ac0704079836a 0x20611e82d880f7 0x1de2043c4570ef1)) (q (w 0x11143bc408f881e 0x25622d87788123 0x165a04bc4170ef1 0xf6c213409987b6) (w 0x2a61ed8468813f 0x2aa05bc04f00ad 0x218410040ab83b6 0x200c03240c18f0e))) (q (q (w 0x26aa062c0050592 0x3363c084f909d2 0x1e1436a81ed0b3d 0x1bd4077875d0b12) (w 0x33451e86ab0d62 0x1df424282ad0e56 0x162c06040cd808e 0xc241b98031007e)) (q (w 0x1ddc06283ad019a 0x11c3c082c91006 0x89c4df801300ce 0x56a01fc0050092) (w 0x80445186b71386 0x3063be84850f02 0x3bc27c86ed1425 0x163c2c1875d0f0a))))))) (q (q (q (q (q (q (w 0x12143c080c10f0e 0x124410040c18efa 0x3041c182930f0e 0x30406387768183) (w 0x11c024803f0006 0xe0af872b000a 0xc01fc0410eed 0xe4df80050092)) (q (w 0x200c06780830eed 0xea403240418592 0x1b42da829a8107 0xb5c4d085470106) (w 0x33c1ba82eb06ba 0xf443b984c90026 0x11c00182270752 0xfc0248005137e))) (q (q (w 0xe0248005137e 0x1650d81bd01bd 0x158c007806b0a6d 0x73c05e81970212) (w 0xb7c00983750416 0x44c039403f819e 0x36c17b8009039a 0x18ac02c821308f6)) (q (w 0xfc2da802501ca 0x4c05b830f057e 0x1940968375019e 0x4ec2694009801a) (w 0xfe0ec81f4804b 0x1d4401825712a5 0x1ae2e584e0808f 0x5b2036c6990f01)))) (q (q (q (w 0x1450d807512ce 0xc2039c23301be 0xefa041c095010e 0x7c43ae40878206) (w 0xc540028274812b 0xc429b81710db2 0xe6205bc39f08a2 0x22bc019837505f6)) (q (w 0x1be41cf80bf1006 0x74205ec5d10b52 0x15942b081910992 0x81c1aa40bf86ea) (w 0x306258812f102a 0x1252062c3ff04f5 0x10bc44740cd80da 0x366096800c81a7))) (q (q (w 0x18e206dc0550019 0x89c0ff81fd032a 0x108c4cb40dd80b6 0x1ddc42c878081c3) (w 0x21b402540e78efe 0x15d408a86df10ba 0x37411285890ef6 0x265c04b841d001a)) (q (w 0x162408a404b8b06 0x256c286886c81bb 0x9e4428877b0f0e 0xab415d80dd025a) (w 0x25c212810d074a 0x1be450880f7132e 0x12c006805b044a 0x9c2025c5850b06))))) (q (q (q (q (w 0x1e1a025c04b01c2 0x1614095870101ce 0x10741cf82ad0922 0xb9c2584097801a) (w 0x86456a81c1121a 0x256c06640dd8276 0x39c38086af01ba 0xab43c3800f0922)) (q (w 0xaec37c801b0b12 0x161404b841d073e 0x15d442f8554812f 0x33642883bf0856) (w 0x9e457802709f9 0x9c01c80cd0f0d 0xa2c4a9804d0096 0x4dc11082270432))) (q (q (w 0xeec01886f9001e 0xe7c40182a708a2 0x6c04b8075083a 0x1d7c243803e801f) (w 0x96c02283d10f26 0x1be402c850b058e 0x12c2c4858514ba 0x9e00784910706)) (q (w 0xc013803d00bd 0x1142c4804b14ba 0x16428582c704b6 0x9e006800f0df2) (w 0xb1c017835f017d 0x394071850b0152 0x107402983750906 0x3c01384910ba2)))) (q (q (q (w 0x142c05b82c6804f 0xeec02c82a705d2 0xe7c37c85891006 0x9c00d800f083a) (w 0x2f402c850a805f 0x1be420e808d14c6 0x6c0078027005e 0x10bc3bd400f8b06)) (q (w 0xbe0248173004f 0x4b2018c00f01b5 0x7dc4c74039801e 0x9c3ae80a51102) (w 0x3c02480390922 0x342c480310096 0x32007c5830f0e 0x1d82013c00f06f2))) (q (q (w 0x3c03240318b26 0x1bbc13e80de8073 0x52c2af403d84a6 0xcfc0b5816906da) (w 0x146441d854d0a9e 0x1b4447489090aea 0x1c0c357888309ee 0x1d7401e87010dfe)) (q (w 0x28843bf878100da 0xf6176846b0eea 0xca4158817b06d9 0x20cc07f83430dbe) (w 0x17d41ca8575111e 0xc395875d090e 0x28843bf878100da 0xf4176846b0eea)))))) (q (q (q (q (q (w 0x162401c800d0f0e 0x9e2c28027001e 0xf6417828b018d 0xde201fc09112a5) (w 0x9c0078039011a 0x8cc02340398036 0x116007806501be 0x10438781050d51)) (q (w 0x207c2fb86430022 0x23a426d8a1d11fe 0x18c432686b707ae 0xc2ae89c30d56) (w 0x1d741be80450e56 0x16243ba877f0efa 0x3c01c895b0922 0x1e1c00d80270a96))) (q (q (w 0xf12008c00d0b0a 0x286c03a811702ee 0xe6059812c804f 0x3e008800f0459) (w 0x4601380050105 0x3e2c1800f0019 0x5f2013c4c300f1 0x20cc30c842f07b2)) (q (w 0x1c6438e890f0a32 0x1b7c42e86e109ee 0x3cc50d40418aea 0x2444074045800a) (w 0x1cc42ee872c808f 0xefa025c3cb07ae 0x12bc0eb80c50122 0x12f403081bf0e8e)))) (q (q (q (w 0xcd424386130e22 0x1942ee8799005a 0x136007804b07ae 0x14cc25e852f0181) (w 0x17e429882aa80a7 0x94415186490146 0x222c43888910142 0x16608289d70dc2)) (q (w 0x177402987990e22 0x12c00183d700ca 0x1e92025c00f009a 0x1b840f780010062) (w 0x1eac00180318aea 0x3c235804b0e5e 0x3c3c2404b801a 0xb24067870e809b))) (q (q (w 0x18bc25c812710fa 0x27f426c860103aa 0x1643be8485057a 0x217440982510546) (w 0x1b7c43880a1105a 0x12c2ba86e10dce 0xe5c24c405f8006 0x7743ad8531007a)) (q (w 0x17e4506867103ae 0x92412882a30ee2 0x222c43880010142 0x1f8424285750dc2) (w 0x194026800300be 0xf62b4804b0e56 0x162c19a80031261 0xf4026829307fe))))) (q (q (q (q (w 0x1eac2358030807b 0xf43978003001e 0x16438c4031801a 0x34018822c807b) (w 0x19421a80468063 0xf5c3c086e30ee6 0xc4026800f0006 0x166007818c8097)) (q (w 0x1341ff86e30f01 0x12c02c82930006 0xa4025c7750062 0x2bc01e4029801e) (w 0x28d4010833307aa 0x2a32010c0290096 0x8201ec3ff0dc6 0x252010c04b0092))) (q (q (w 0x15d41fd86e10002 0x1e9c02587a10dc6 0x843d5872f0062 0x860258049001e) (w 0x3c01e829306f5 0x8402580290092 0x8600687750062 0xa61ba84bb0ac1)) (q (w 0xc61ba84bb00dd 0x154c0a982f90351 0x222c0c281c70936 0x1b9c2f886d10dc2) (w 0x18d420086290aea 0x167c058808b01e2 0x13e42ba86e110e2 0x2ac094403d8dc6)))) (q (q (q (w 0x4140d081cb029a 0x249c21d8a4a8093 0x12e408c859b1016 0x414024814d117a) (w 0x217437385f11122 0x207c27786df1026 0x19140e585fd0c5e 0x21c427285030c02)) (q (w 0x1ec28285750dc2 0x17c4448870f0092 0x1b7c409885d0dce 0x139430086450c5e) (w 0x140c2ba86e110e2 0xe3c026849d0a0a 0x223a025c72b0042 0x202c01a843b050e))) (q (q (w 0x15ac24484b9115a 0x41430980490342 0x1b9c2f886671122 0x207c36f881310ba) (w 0x1804322862f0bf2 0x1b84200887104a2 0xd649884030aea 0x7bc01a80b90e19)) (q (w 0x24c437083fb0002 0x13424e838f0aea 0xd639580210096 0xaa43f480f902e9) (w 0x1c942ba86e11116 0x1cac01a800f0fea 0x10e407a8a4a806b 0x22024c6df0706)))))))) (q (q (q (q (q (q (q (w 0x22a43b94009897a 0x7bc3bf40098012 0xe3c00480530097 0xba004c46b0042) (w 0x2400c814f0b26 0x1cac37088710f02 0x262ba804d006a 0x11ac2ba81ef0dc1)) (q (w 0x1fa43fa8021071e 0x66007872b042e 0x2400c817f0fad 0xcd453a4009806a) (w 0x660f885ff0242 0x132017c5dd0259 0x4b2004c0090032 0x164c3bf4019804e))) (q (q (w 0xe3c0f780278eba 0x1b84000846b0042 0xd6026872b0aea 0x5e007854b002d) (w 0x1524007880913b5 0x145441187e7002e 0x242a587d501a6 0x1b8a00bc00f006a)) (q (w 0x2401a8017034a 0x5bc0658178802f 0x243c37781a70692 0x1f9c56680630a32) (w 0x2174090800f0a96 0x1b8444584f70dbe 0x14e00480170aea 0x251c049832d00fd)))) (q (q (q (w 0x841c78adf15c2 0x21c41b7888b0a96 0x48400785750dc2 0x5c004872b08d6) (w 0xf644bc405f80a6 0x1b844458041020a 0x101c2fe86770aea 0x2b7c2ad8947134a)) (q (w 0x222c2a58021071e 0x15d4370887106de 0x17c395800900a6 0x5c0904009801e) (w 0x12c37040098012 0x1cac010838f0aea 0x5c090846b00a6 0x5c00c8054802f))) (q (q (w 0x1da2004c7870012 0x4e200bc58b0b1e 0x162c19a898d0b1e 0x7bc00b40198526) (w 0xe3c2ba86e10002 0x24010846b0e56 0x21c400c4017809a 0x13400485750dc2)) (q (w 0x277441a4009802e 0x121426c82bd03aa 0xa4200bc87105aa 0x20b4370801704ca) (w 0x15d436f885d0dce 0x167c0c28496802f 0x262c01340198a0a 0x20b406b8001086e))))) (q (q (q (q (w 0x6436f885d0dce 0x1b8443884851116 0x1dea000c77b0aea 0x15d43708871134a) (w 0x1cac00787850002 0x243be80350f0e 0x26340f787ce8003 0x1b843c28871066a)) (q (w 0xd4010838f0aea 0x42c5872b0526 0x3c3624001801e 0x8600781e68013) (w 0x10d2013c00f01a9 0x3c1354035801e 0x12e00786468083 0x2272029c00f0401))) (q (q (w 0x3c04f4055801e 0x3e007809880bf 0x21d2000c0010019 0xfec3d04063851a) (w 0x102431280d680db 0xc000406f90e2 0x11044fd4001801a 0x1e614188348007)) (q (w 0x6e203dc1eb0001 0x9a03fc001008a 0x42010c02107aa 0x1b9c416875d002e) (w 0x15d43be87870002 0x3242214011809a 0x204c36d8615069e 0x1d1413f81df10ba)))) (q (q (q (w 0x217416a801700de 0x1b9c36f8871105a 0x1d741d485750dc2 0x1e1c3be8011009a) (w 0x5e04789968023 0x9940a3406f825a 0x1d743bb800301ae 0x222c43880190022)) (q (w 0x1214373882d0dc2 0x42ba86df10ba 0x35c0d687748107 0x20c30687770006) (w 0x21c4416885d0032 0x1b8437386df1116 0x1df400884850aea 0x265a001c04d0f0e))) (q (q (w 0x162c19a800104d2 0x65453d40118006 0x402d81b9044a 0xa4c01a89308033) (w 0x44001858b066a 0x460b080008007 0x11e2001c0030099 0xa9c0b3830709da)) (q (w 0x33c00982c5061e 0x8f42e583750992 0x265c00040838002 0x93a046c3f50117) (w 0xd4127408f841a 0x2462ba86e110e2 0xda017c02f0005 0x1441fa82db0f7e)))))) (q (q (q (q (q (w 0x1c44b3808908f6 0x9401580e30ab2 0xdd425d8233016a 0x960008003005e) (w 0xba015c04f0001 0x141a01bc001009e 0xea028c00100ba 0x30c04d8191031e)) (q (w 0x41ba84bb00a2 0x3c00b80008077 0xbc01280370076 0x6c4011400f8006) (w 0x14cc06187bf0062 0x19200bc3750976 0x3e001800f0bba 0xa54068833d08f9))) (q (q (w 0x1a4183806b0326 0x3b404e80290ace 0x3c2c585350b96 0xc25d802f06ea) (w 0x3c43d3400f8002 0x23a011c7ad0ec2 0x3c2ba86e110e2 0x13e400440258002)) (q (w 0x1b84438824f0176 0x3c00180470aea 0x260128065004a 0x24012800f0121) (w 0x3e1ff806c8013 0x162c001814f00e5 0x1dda00dc01b0002 0x217403c89310092)))) (q (q (q (w 0xb2c04685750dbe 0x6c2a58003093a 0x244b080090242 0x6c58e801b0b16) (w 0x22c01140038012 0x48412783f507fe 0xc2ba86e110e2 0x8344a340038b16)) (q (w 0x6e49680010006 0x1dd2011c06f0001 0x222c3bf87730292 0xc00488c3066a) (w 0xd42ce40038036 0xe001804c8013 0x254a005c00b0001 0x400280df12ce))) (q (q (w 0x14063401b825a 0x6403240258002 0x36a00dc01b004a 0x4001891300ae) (w 0x13240404025845a 0xde4014c001019e 0x94489802b1226 0x13c48940258006)) (q (w 0x9406c80650002 0x12a00dc0030036 0x960008003044e 0xbe1eb80410f35) (w 0x72018c5390e25 0x6c02c401d8016 0xee0578378806f 0x940328025006e))))) (q (q (q (q (w 0x89402a808a806f 0xc01b89130372 0x14c03980650002 0xdc48987870036) (w 0x19200dc0010006 0x400e8277009e 0xde02b822c803b 0x106000801b0106)) (q (w 0x1b5201bc0370001 0x1d743be8485088e 0x194057877506fa 0xdc01580090dda) (w 0xa4c020878109f2 0x2600e804d0036 0x26004800b06f1 0x94032801106f1))) (q (q (w 0x6c00180091226 0xf2004c1f10007 0x1ec38987ad0062 0xdc00583328023) (w 0x13c01480648037 0xde200ec01b0002 0x6c00e8001009e 0x2d414685588037)) (q (w 0x8cc10f8002803b 0x12a404240258002 0x164c13e83351522 0x8cc001812d13de) (w 0x72007c00f0002 0xc012800f0976 0xfd4181400f8002 0x402d801d8746)))) (q (q (q (w 0xc2ba86e110e2 0x8b400780259226 0x3e3c3801b0012 0x2cac160801f020d) (w 0xe8c400833900be 0x3c000805b0006 0x3c19980090036 0x139c00b8334801f)) (q (w 0x9bc01940179262 0x40dc8225032a 0x1d40318862803f 0x41198a1b13de) (w 0xc00f80650053 0x21c400e401f801e 0x244c00185750dc2 0x6c00f801d80b6))) (q (q (w 0x1dc40540318002 0x29c21e839b07d2 0x3f412580eb015a 0x1df43a2862906fa) (w 0x62400182470eea 0x199c34a850300f6 0x24c442e8913125e 0xd437086df1106)) (q (w 0x5a019c9130aea 0x1e1c4898033006a 0x6c004801f0062 0x8c58e4017801e) (w 0x7e00b800f007e 0xd2011c13d0239 0x149c01640318032 0x96c49b85930086))))))) (q (q (q (q (w 0x27bc022827d03f6 0x64119800300ca 0x14011402d8002 0x2c740338a1b00ea) (w 0xc401680010466 0x640a18019002a 0x5c007801b003e 0x400d801d001f)) (q (w 0x2401a8302802b 0x15d437088710006 0x5400d800f1226 0x244c134400f809a) (w 0x402d800b0746 0x3c2c78002802b 0x5e11e8000801f 0x200cc2330001))) (q (q (w 0x9b4000401b8216 0x7e02d8000803b 0x2011ca1b0001 0x894000402d8372) (w 0x600280008063 0x2c03f81a30029 0x82002c00f0006 0xc002858f001e)) (q (w 0x4ec0884005825a 0x4b4016802300c2 0xc0028031003a 0x92002c0050072) (w 0x24c2002c0050016 0x68c001400b9226 0x141164015801e 0xc40d1800a800b)))) (q (q (q (w 0xe8c53d83f5003a 0x3c001801f0056 0xbc013401d800a 0x225c40a83c305ca) (w 0x1d40008063051e 0x64014802313de 0x74002800f0006 0x6600780588003)) (q (w 0x145c25081c508b1 0xc3a885930efe 0x1b4448c8781002e 0x3c2ce86f30dea) (w 0x19fc11140178036 0x78c1048007094a 0x28f403e8a450562 0x3a400b877d090a))) (q (q (w 0x113c1d48013010e 0x24c43c080050032 0x1abc37a86d11232 0x1bcc3ba837d07ae) (w 0x400a80350b3a 0xde4004801d001e 0xd40054005803a 0x2400e8015000a)) (q (w 0x7401d40058002 0x163c0084005800a 0x1400583ff0f4e 0x740048001002a) (w 0x18743bb800f0006 0x6804d003a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h76 h96 h114 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2441140 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1320 u89 89) u122 122),Z2337,Z3378⟩,⟨(R u76 Z556 76),Z1549,(R Z2486 u108 108),Z3661⟩,⟨Z856,Z1835,Z2768,Z3883⟩,⟨(R u6 Z1071 6),(R u57 Z2074 57),(R (R Z3103 u108 108) u123 123),(R (R Z4098 u32 32) u96 96)⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1372 u89 89) u123 123),Z2371,Z3445⟩,⟨(R Z627 u69 69),(R u1 Z1653 1),(R (R Z2616 u52 52) u59 59),Z3746⟩,⟨Z907,(R u6 Z1909 6),Z2813,Z4045⟩,⟨(R u7 Z1118 7),(R (R Z2165 u105 105) u108 108),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4115⟩⟩,⟨⟨(R u65 Z405 65),(R u76 Z1417 76),Z2401,Z3545⟩,⟨(R u70 Z677 70),(R (R Z1742 u66 66) u114 114),Z2682,Z3803⟩,⟨(R Z947 u67 67),(R u7 Z1965 7),Z2849,Z4062⟩,⟨(R u71 Z1156 71),(R (R (R Z2220 u105 105) u108 108) u123 123),(R u125 Z3253 125),Z4134⟩⟩,⟨⟨Z474,Z1488,Z2429,Z3589⟩,⟨(R (R (R Z760 u8 8) u12 12) u32 32),Z1780,(R Z2722 u61 61),Z3859⟩,⟨Z1000,Z2005,Z2906,Z4079⟩,⟨(R u57 Z1231 57),Z2287,Z3320,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1324,Z2345,Z3385⟩,⟨(R (R u76 Z576 76) u108 108),(R Z1555 u32 32),(R u57 (R u50 Z2496 50) 57),Z3684⟩,⟨Z872,(R Z1847 u108 108),Z2783,Z4032⟩,⟨(R u6 Z1077 6),(R u57 Z2081 57),(R u125 (R u121 Z3138 121) 125),Z4102⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1377,Z2381,Z3472⟩,⟨(R u6 Z642 6),(R u65 Z1673 65),Z2627,Z3763⟩,⟨(R Z924 u3 3),(R u6 Z1918 6),Z2820,Z4049⟩,⟨(R u7 Z1126 7),Z2170,(R Z3210 u122 122),Z4120⟩⟩,⟨⟨Z431,Z1429,Z2411,Z3555⟩,⟨(R u7 Z704 7),Z1746,Z2692,Z3825⟩,⟨Z953,(R u7 Z1973 7),Z2856,Z4066⟩,⟨(R (R Z1184 u8 8) u32 32),(R u44 Z2225 44),Z3296,Z4138⟩⟩,⟨⟨(R (R Z496 u3 3) u12 12),Z1500,Z2434,Z3598⟩,⟨Z792,(R Z1795 u67 67),(R u50 Z2754 50),Z3866⟩,⟨Z1013,Z2025,Z2911,Z4085⟩,⟨Z1237,(R Z2301 u61 61),Z3327,Z4161⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R Z1346 u59 59),Z2358,Z3412⟩,⟨Z584,Z1578,(R u57 Z2505 57),Z3701⟩,⟨(R (R Z894 u66 66) u114 114),Z1852,(R Z2801 u114 114),Z4036⟩,⟨(R u70 Z1097 70),(R u44 Z2121 44),(R u125 (R u121 Z3148 121) 125),Z4107⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1403,Z2386,Z3508⟩,⟨(R u6 Z653 6),(R u50 Z1701 50),(R (R Z2642 u113 113) u123 123),Z3780⟩,⟨Z929,(R u6 Z1925 6),Z2829,Z4053⟩,⟨(R u71 Z1142 71),(R u44 Z2175 44),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4124⟩⟩,⟨⟨(R u76 Z450 76),Z1440,Z2415,Z3566⟩,⟨(R u71 Z720 71),Z1760,(R Z2696 u114 114),Z3829⟩,⟨(R Z975 u52 52),Z1979,(R (R Z2884 u52 52) u64 64),Z4071⟩,⟨(R (R Z1210 u72 72) u96 96),(R u44 Z2231 44),Z3304,Z4143⟩⟩,⟨⟨(R u76 Z506 76),Z1525,(R u44 Z2440 44),Z3620⟩,⟨(R u1 Z811 1),(R u44 Z1801 44),(R u50 Z2759 50),Z3875⟩,⟨(R Z1027 u5 5),Z2038,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4089⟩,⟨Z1277,(R u125 Z2316 125),Z3335,Z4165⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1356,Z2362,Z3424⟩,⟨Z599,(R Z1583 u96 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3719⟩,⟨Z900,(R Z1874 u5 5),Z2808,Z4040⟩,⟨(R u70 Z1103 70),(R u44 Z2132 44),Z3158,Z4111⟩⟩,⟨⟨(R u1 Z385 1),Z1410,Z2394,Z3517⟩,⟨(R u70 Z670 70),(R Z1715 u2 2),Z2678,Z3787⟩,⟨Z937,(R u70 Z1949 70),Z2839,Z4058⟩,⟨(R u71 Z1150 71),(R Z2196 u59 59),Z3245,Z4129⟩⟩,⟨⟨(R u76 Z460 76),(R Z1475 u89 89),Z2420,Z3574⟩,⟨(R u71 Z729 71),Z1774,Z2703,Z3837⟩,⟨Z987,(R u71 Z2000 71),Z2896,Z4075⟩,⟨(R u57 Z1223 57),(R u44 Z2240 44),(R Z3314 u96 96),Z4153⟩⟩,⟨⟨Z516,(R Z1530 u96 96),(R Z2482 u108 108),Z3641⟩,⟨Z847,Z1812,(R u50 Z2764 50),Z3879⟩,⟨Z1057,(R Z2060 u72 72),(R (R (R Z3099 u108 108) u122 122) u123 123),(R (R Z4093 u32 32) u96 96)⟩,⟨(R Z1294 u58 58),Z2331,Z3372,(R Z1294 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1321 u122 122),Z2339,Z3380⟩,⟨(R u76 Z559 76),Z1550,(R Z2487 u108 108),Z3663⟩,⟨(R u50 Z858 50),Z1837,(R u50 Z2770 50),Z3884⟩,⟨(R u6 Z1073 6),(R u57 Z2076 57),(R u125 (R u121 Z3132 121) 125),(R (R Z4099 u32 32) u96 96)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1373 u123 123),Z2372,Z3446⟩,⟨(R Z628 u69 69),(R u1 Z1655 1),(R Z2617 u52 52),Z3756⟩,⟨Z913,(R u6 Z1912 6),Z2814,Z4046⟩,⟨(R u7 Z1120 7),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3183 u58 58) u61 61),Z4117⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u76 Z1421 76),Z2404,Z3546⟩,⟨(R u70 Z679 70),(R (R Z1743 u66 66) u114 114),Z2683,Z3806⟩,⟨(R Z948 u67 67),(R u7 Z1967 7),Z2850,Z4063⟩,⟨Z1158,(R (R Z2221 u108 108) u123 123),(R Z3262 u123 123),Z4135⟩⟩,⟨⟨Z490,Z1490,Z2431,Z3591⟩,⟨(R u76 Z772 76),Z1786,(R Z2726 u61 61),Z3860⟩,⟨Z1001,Z2011,Z2908,Z4080⟩,⟨(R u57 Z1232 57),(R Z2297 u61 61),Z3321,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1333,Z2348,Z3386⟩,⟨(R (R u76 Z577 76) u108 108),Z1571,(R u57 (R u50 Z2497 50) 57),Z3689⟩,⟨Z873,(R Z1849 u108 108),Z2793,Z4033⟩,⟨(R u70 Z1086 70),(R u57 Z2083 57),(R u125 (R u121 Z3142 121) 125),Z4103⟩⟩,⟨⟨(R u71 Z311 71),Z1379,Z2382,Z3500⟩,⟨(R u6 Z644 6),(R u65 Z1679 65),Z2630,Z3775⟩,⟨Z925,(R u6 Z1920 6),Z2821,(R (R Z4050 u32 32) u96 96)⟩,⟨(R u7 Z1127 7),(R u44 Z2171 44),Z3211,Z4121⟩⟩,⟨⟨Z440,Z1430,Z2412,Z3559⟩,⟨(R u7 Z706 7),Z1749,Z2693,Z3826⟩,⟨Z962,(R u7 Z1974 7),Z2859,Z4067⟩,⟨(R (R Z1187 u8 8) u32 32),(R u44 Z2226 44),Z3298,Z4139⟩⟩,⟨⟨(R u76 Z501 76),(R Z1502 u32 32),Z2435,Z3602⟩,⟨(R u1 Z798 1),(R Z1798 u67 67),Z2755,Z3868⟩,⟨Z1019,Z2028,(R u57 Z2926 57),Z4086⟩,⟨Z1269,(R Z2302 u61 61),Z3328,Z4162⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z1348 u59 59),Z2359,Z3413⟩,⟨Z587,Z1579,(R u50 Z2548 50),Z3703⟩,⟨(R (R Z896 u66 66) u114 114),Z1860,(R Z2804 u114 114),Z4037⟩,⟨(R u70 Z1099 70),Z2124,(R u125 (R u121 Z3149 121) 125),Z4108⟩⟩,⟨⟨(R u1 Z370 1),(R u76 Z1404 76),Z2388,Z3509⟩,⟨(R u70 Z661 70),(R u50 Z1705 50),(R (R Z2644 u113 113) u123 123),Z3783⟩,⟨Z931,(R u70 Z1938 70),Z2833,Z4054⟩,⟨(R u71 Z1144 71),(R u44 Z2179 44),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4126⟩⟩,⟨⟨(R u76 Z451 76),(R Z1450 u61 61),Z2416,Z3568⟩,⟨(R u71 Z721 71),(R Z1768 u3 3),(R Z2697 u114 114),Z3830⟩,⟨(R Z977 u52 52),(R u71 Z1991 71),(R (R Z2885 u52 52) u64 64),Z4072⟩,⟨(R (R Z1213 u72 72) u96 96),(R u44 Z2234 44),Z3307,Z4144⟩⟩,⟨⟨(R u76 Z507 76),Z1526,(R Z2459 u64 64),Z3632⟩,⟨(R u65 Z821 65),Z1803,(R u50 Z2760 50),Z3876⟩,⟨Z1031,Z2042,Z3052,(R (R Z4090 u32 32) u96 96)⟩,⟨(R Z1291 u58 58),(R Z2324 u105 105),Z3339,Z4166⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1365,Z2366,Z3427⟩,⟨(R Z601 u5 5),(R Z1584 u96 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3733⟩,⟨Z902,(R Z1875 u5 5),Z2810,Z4042⟩,⟨Z1105,(R Z2142 u58 58),Z3178,Z4112⟩⟩,⟨⟨(R u1 Z386 1),(R u76 Z1411 76),Z2396,Z3519⟩,⟨(R u70 Z673 70),Z1721,Z2679,Z3789⟩,⟨Z939,(R u70 Z1950 70),Z2840,Z4059⟩,⟨(R u71 Z1152 71),Z2214,Z3246,Z4130⟩⟩,⟨⟨(R u76 Z463 76),Z1481,Z2421,Z3575⟩,⟨(R u71 Z730 71),Z1775,Z2707,Z3839⟩,⟨Z992,(R u71 Z2002 71),Z2897,Z4076⟩,⟨(R u57 Z1225 57),Z2276,Z3317,Z4154⟩⟩,⟨⟨Z519,(R Z1531 u96 96),(R Z2483 u108 108),Z3644⟩,⟨(R u50 Z849 50),Z1828,(R u50 Z2765 50),Z3880⟩,⟨(R u6 Z1063 6),(R u57 Z2067 57),(R (R Z3100 u122 122) u123 123),(R (R Z4094 u32 32) u96 96)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2332,Z3373,(R (R Z1317 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1322,Z2341,Z3382⟩,⟨(R u76 Z565 76),Z1552,(R u57 (R u50 Z2490 50) 57),Z3665⟩,⟨(R u50 Z860 50),Z1841,(R u50 Z2771 50),Z3885⟩,⟨(R u6 Z1074 6),(R u57 Z2078 57),(R u125 (R u121 Z3136 121) 125),(R (R Z4100 u32 32) u96 96)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1374 u89 89) u123 123),Z2374,Z3469⟩,⟨(R u6 Z638 6),(R u1 Z1659 1),(R (R Z2618 u52 52) u59 59),Z3757⟩,⟨Z916,(R u6 Z1914 6),Z2815,Z4047⟩,⟨(R u7 Z1122 7),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u125 Z3187 125),Z4118⟩⟩,⟨⟨Z421,(R Z1423 u96 96),Z2409,Z3550⟩,⟨(R u7 Z700 7),(R (R Z1744 u66 66) u114 114),Z2690,Z3823⟩,⟨Z951,(R u7 Z1968 7),Z2853,(R (R Z4064 u32 32) u96 96)⟩,⟨Z1163,(R (R Z2222 u105 105) u123 123),Z3291,Z4136⟩⟩,⟨⟨Z493,Z1491,Z2432,Z3593⟩,⟨(R u76 Z778 76),Z1789,(R Z2749 u113 113),Z3861⟩,⟨Z1002,Z2019,Z2909,Z4082⟩,⟨(R u57 Z1234 57),(R Z2299 u61 61),Z3323,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1344 u59 59),Z2351,Z3388⟩,⟨(R (R u76 Z578 76) u108 108),Z1572,(R u57 Z2499 57),Z3690⟩,⟨Z876,(R Z1850 u108 108),Z2794,Z4034⟩,⟨(R u70 Z1091 70),Z2086,(R u125 (R u121 Z3143 121) 125),Z4104⟩⟩,⟨⟨(R u71 Z312 71),Z1384,Z2383,Z3501⟩,⟨(R u6 Z650 6),Z1693,Z2639,Z3776⟩,⟨Z926,(R u6 Z1923 6),Z2823,Z4051⟩,⟨(R u7 Z1129 7),(R u44 Z2172 44),Z3231,Z4122⟩⟩,⟨⟨(R (R Z442 u2 2) u12 12),Z1431,Z2413,Z3563⟩,⟨(R u71 Z714 71),Z1752,(R Z2694 u114 114),Z3827⟩,⟨(R Z973 u52 52),(R u7 Z1976 7),(R (R Z2880 u52 52) u64 64),Z4068⟩,⟨Z1196,(R u44 Z2228 44),Z3301,Z4141⟩⟩,⟨⟨(R u76 Z503 76),Z1512,(R u44 Z2436 44),Z3610⟩,⟨(R u1 Z800 1),Z1799,Z2756,Z3873⟩,⟨Z1022,(R Z2033 u8 8),(R u57 Z2927 57),Z4087⟩,⟨Z1270,(R u125 Z2305 125),Z3331,Z4163⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1353,Z2360,Z3415⟩,⟨Z590,(R Z1581 u96 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3708⟩,⟨(R (R Z897 u66 66) u114 114),Z1863,Z2806,Z4038⟩,⟨(R u70 Z1100 70),Z2126,(R u125 (R u121 Z3150 121) 125),Z4109⟩⟩,⟨⟨(R u1 Z373 1),Z1405,Z2390,Z3510⟩,⟨(R u70 Z664 70),(R u50 Z1707 50),(R Z2645 u123 123),Z3784⟩,⟨Z933,(R u70 Z1944 70),Z2837,Z4055⟩,⟨(R u71 Z1146 71),Z2181,(R (R Z3236 u59 59) u64 64),Z4127⟩⟩,⟨⟨Z457,(R Z1451 u61 61),Z2418,Z3570⟩,⟨(R u71 Z723 71),(R Z1769 u3 3),(R Z2699 u114 114),Z3833⟩,⟨Z981,(R u71 Z1993 71),Z2890,Z4073⟩,⟨(R (R Z1215 u72 72) u96 96),(R u44 Z2235 44),(R Z3312 u96 96),Z4145⟩⟩,⟨⟨(R u76 Z510 76),(R Z1528 u96 96),Z2464,Z3633⟩,⟨(R (R Z840 u89 89) u113 113),(R u44 Z1804 44),Z2761,Z3877⟩,⟨Z1043,Z2054,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R Z4091 u32 32) u96 96)⟩,⟨(R Z1292 u58 58),Z2329,Z3341,Z4167⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1370 u89 89) u123 123),Z2367,Z3441⟩,⟨(R Z602 u5 5),(R u1 Z1644 1),Z2594,Z3735⟩,⟨Z903,(R Z1900 u69 69),Z2811,Z4043⟩,⟨Z1110,Z2161,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4113⟩⟩,⟨⟨(R u65 Z396 65),(R u76 Z1415 76),Z2398,Z3522⟩,⟨(R u70 Z674 70),Z1724,Z2680,Z3792⟩,⟨Z942,(R u70 Z1951 70),Z2841,Z4060⟩,⟨(R u71 Z1153 71),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3247,Z4131⟩⟩,⟨⟨Z466,Z1486,Z2425,Z3577⟩,⟨(R u71 Z732 71),Z1777,Z2713,Z3854⟩,⟨Z993,(R u71 Z2003 71),Z2902,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u57 Z1226 57),Z2280,Z3318,Z4155⟩⟩,⟨⟨(R Z526 u67 67),Z1534,(R Z2484 u108 108),Z3645⟩,⟨(R u50 Z852 50),Z1829,(R u50 Z2766 50),Z3881⟩,⟨(R u6 Z1067 6),(R u57 Z2070 57),(R (R (R Z3101 u108 108) u122 122) u123 123),(R (R Z4096 u32 32) u96 96)⟩,⟨(R (R Z1318 u89 89) u122 122),Z2333,Z3375,(R (R Z1318 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1323,Z2343,Z3384⟩,⟨(R (R u76 Z575 76) u108 108),Z1553,(R u57 (R u50 Z2493 50) 57),Z3670⟩,⟨(R u50 Z863 50),(R Z1846 u108 108),Z2782,Z3886⟩,⟨(R u6 Z1076 6),(R u57 Z2080 57),(R u125 (R u121 Z3137 121) 125),(R (R Z4101 u32 32) u96 96)⟩⟩,⟨⟨(R u7 Z295 7),Z1375,Z2379,Z3470⟩,⟨(R u6 Z641 6),(R u65 Z1670 65),(R (R Z2619 u52 52) u59 59),Z3762⟩,⟨(R Z919 u3 3),(R u6 Z1915 6),Z2817,Z4048⟩,⟨(R u7 Z1124 7),(R (R Z2169 u108 108) u122 122),Z3200,Z4119⟩⟩,⟨⟨Z427,Z1428,Z2410,Z3551⟩,⟨(R u7 Z701 7),(R (R Z1745 u66 66) u114 114),Z2691,Z3824⟩,⟨Z952,(R u7 Z1971 7),Z2854,Z4065⟩,⟨Z1176,(R u44 Z2224 44),Z3295,Z4137⟩⟩,⟨⟨(R (R Z495 u3 3) u12 12),Z1499,Z2433,Z3596⟩,⟨(R (R Z789 u72 72) u96 96),(R Z1794 u67 67),Z2753,Z3862⟩,⟨Z1003,Z2023,Z2910,Z4084⟩,⟨(R u57 Z1235 57),(R Z2300 u61 61),Z3325,Z4160⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1345 u59 59),Z2356,Z3390⟩,⟨(R (R u76 Z579 76) u108 108),Z1573,(R u57 Z2503 57),Z3696⟩,⟨Z882,(R Z1851 u108 108),(R Z2800 u114 114),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u70 Z1095 70),Z2117,(R u125 (R u121 Z3144 121) 125),Z4105⟩⟩,⟨⟨(R u71 Z313 71),Z1390,Z2385,Z3505⟩,⟨(R u6 Z651 6),(R u50 Z1696 50),(R (R Z2641 u113 113) u123 123),Z3778⟩,⟨Z928,(R u6 Z1924 6),Z2824,Z4052⟩,⟨(R u7 Z1130 7),(R u44 Z2174 44),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4123⟩⟩,⟨⟨(R (R Z443 u2 2) u12 12),Z1433,Z2414,Z3564⟩,⟨(R u71 Z717 71),Z1754,(R Z2695 u114 114),Z3828⟩,⟨(R Z974 u52 52),(R u7 Z1978 7),(R (R Z2881 u52 52) u64 64),Z4069⟩,⟨Z1202,(R u44 Z2229 44),Z3302,Z4142⟩⟩,⟨⟨(R u76 Z504 76),Z1513,Z2437,Z3613⟩,⟨(R u1 Z804 1),Z1800,(R u50 Z2758 50),Z3874⟩,⟨(R Z1025 u5 5),(R Z2034 u8 8),(R u57 Z2928 57),Z4088⟩,⟨Z1274,(R u125 Z2312 125),Z3333,Z4164⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1354,Z2361,Z3417⟩,⟨Z596,(R Z1582 u96 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3710⟩,⟨Z898,Z1869,Z2807,Z4039⟩,⟨(R u70 Z1102 70),(R u44 Z2128 44),(R u125 Z3155 125),Z4110⟩⟩,⟨⟨(R u1 Z377 1),(R u76 Z1409 76),Z2392,Z3512⟩,⟨(R u70 Z667 70),(R u50 Z1710 50),(R (R Z2646 u113 113) u123 123),Z3786⟩,⟨Z935,(R u70 Z1946 70),Z2838,Z4057⟩,⟨(R u71 Z1148 71),Z2185,(R (R Z3237 u59 59) u61 61),Z4128⟩⟩,⟨⟨(R u76 Z459 76),(R Z1453 u61 61),Z2419,Z3572⟩,⟨(R u71 Z726 71),Z1773,Z2700,Z3835⟩,⟨Z986,(R u71 Z1997 71),Z2891,Z4074⟩,⟨(R u57 Z1220 57),(R u44 Z2237 44),(R Z3313 u96 96),Z4146⟩⟩,⟨⟨Z513,(R Z1529 u96 96),Z2477,Z3635⟩,⟨Z845,(R u44 Z1810 44),Z2762,Z3878⟩,⟨(R Z1055 u69 69),(R Z2059 u72 72),Z3096,(R (R Z4092 u32 32) u96 96)⟩,⟨(R Z1293 u58 58),Z2330,Z3352,(R Z1293 u58 58)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z1371 u89 89) u123 123),Z2368,Z3443⟩,⟨Z619,(R u1 Z1647 1),(R (R Z2615 u52 52) u59 59),Z3737⟩,⟨Z905,(R Z1901 u69 69),Z2812,Z4044⟩,⟨(R u7 Z1116 7),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4114⟩⟩,⟨⟨(R u65 Z399 65),Z1416,Z2399,Z3524⟩,⟨(R u70 Z676 70),Z1730,Z2681,Z3801⟩,⟨(R Z945 u67 67),(R u7 Z1962 7),Z2845,Z4061⟩,⟨(R u71 Z1155 71),(R (R (R Z2219 u105 105) u108 108) u123 123),(R u125 Z3251 125),Z4132⟩⟩,⟨⟨(R Z472 u66 66),Z1487,Z2427,Z3579⟩,⟨Z739,Z1778,(R Z2721 u61 61),Z3858⟩,⟨Z998,(R u71 Z2004 71),Z2903,Z4078⟩,⟨(R u57 Z1229 57),Z2283,Z3319,Z4156⟩⟩,⟨⟨(R u76 Z555 76),Z1547,Z2485,Z3651⟩,⟨(R u50 Z854 50),Z1831,Z2767,Z3882⟩,⟨(R u6 Z1069 6),(R u57 Z2072 57),(R (R (R Z3102 u108 108) u122 122) u123 123),(R (R Z4097 u32 32) u96 96)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2335,Z3376,(R (R Z1319 u89 89) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
