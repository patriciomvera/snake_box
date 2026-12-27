import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (lf 548883) (lf 12148170899) (lf 122610110881943) (lf 3211535)) (node (lf 10134659219) (lf 105015911211163) (lf 121510733455517) (lf 1105925)) (node (lf 8117414157133615939732) (lf 954875284611965060) (lf 131407143526567) (lf 11274616856)) (node (lf 1384489) (lf 15906611405) (lf 2007267) (lf 139651399532616))) (node (node (lf 1122437) (lf 99517816152213) (lf 66526426882073) (lf 3506487)) (node (lf 117108525670547) (lf 68723570810909) (lf 140202833862875) (lf 15033475168)) (node (lf 1318945) (lf 7896134315035445444742) (lf 131407546245323) (lf 102265856147496)) (node (lf 129204361732267) (lf 16040714439) (lf 140754200461496) (lf 123159932829786))) (node (node (lf 900799099506311300) (lf 105015642742935) (lf 123709622493385) (lf 3539285)) (node (lf 963870386419851398) (lf 105015911309471) (lf 9371954918371161194654) (lf 14228185172)) (node (lf 15235080355) (lf 119311039013001) (lf 15906726061) (lf 128654940913716)) (node (lf 12684992683) (lf 14295916739) (lf 1720444884026638398) (lf 15704490090))) (node (node (lf 1302663) (lf 66524279119897) (lf 990912328639266970) (lf 3252619)) (node (lf 837756402579759250) (lf 13624713411) (lf 123709622460577) (lf 12482723857)) (node (lf 56628540153895) (lf 981897982156300482) (lf 131407411994831) (lf 117660227125306)) (node (lf 16040468655) (lf 134705007206597) (lf 3219847) (lf 16040468655)))) (node (node (node (lf 1597573) (lf 12550824099) (lf 972895731106496662) (lf 3277077)) (node (lf 12013723795) (lf 846779546229620890) (lf 1008927826794610844) (lf 1187973)) (node (lf 4228112407) (lf 56630687899719) (lf 127008761233574) (lf 13422362648)) (node (lf 97318121824393) (lf 6376005711) (lf 1859763) (lf 126458065109076))) (node (node (lf 1105927) (lf 9002857885867424759972) (lf 66526426865737) (lf 3408193)) (node (lf 1237015) (lf 103916332548252) (lf 123710025162911) (lf 1015813)) (node (lf 6509830169) (lf 44535120453701) (lf 131407411962059) (lf 128654135607336)) (node (lf 102816082649251) (lf 53331750412361) (lf 1024107) (lf 14630748250))) (node (node (lf 1679505) (lf 855784546461073558) (lf 1008925627905638600) (lf 3490135)) (node (lf 84628054252200188107210772) (lf 140200551833775) (lf 12986944728738600517712) (lf 15033491552)) (node (lf 3557072931) (lf 972888033719779464) (lf 69826438291503) (lf 102266795671606)) (node (lf 15906250925) (lf 14430134419) (lf 140754603065566) (lf 17046683772))) (node (node (lf 1695903) (lf 101717107974313) (lf 68725987057755) (lf 3449251)) (node (lf 4093878293) (lf 14161633475) (lf 9445746397716005191840) (lf 14362484822)) (node (lf 100616656707747) (lf 6241787981) (lf 140203773452495) (lf 128655343566906)) (node (lf 12819226791) (lf 8117540287063797563540) (lf 3449251) (lf 12819226791)))) (node (node (node (lf 1335443) (lf 1387141674337476644) (lf 53332287348821) (lf 3522841)) (node (lf 1220629) (lf 8389107771) (lf 53332690001999) (lf 12214902838)) (node (lf 12819112095) (lf 127007083520195) (lf 843849) (lf 15033171992)) (node (lf 6789194545579406164104) (lf 14027448523) (lf 16712114357) (lf 139652204838996))) (node (node (lf 1122439) (lf 9002857885867424645268) (lf 53332287234073) (lf 3547567)) (node (lf 47832447049751) (lf 4228341815) (lf 140202699612375) (lf 1105937)) (node (lf 123156108116112) (lf 119310502125765) (lf 1071986469458690218) (lf 100067638165556)) (node (lf 837765199746654370) (lf 14027448521) (lf 1040475) (lf 136354475212896))) (node (node (lf 1417373) (lf 66524279136309) (lf 1794139) (lf 3342687)) (node (lf 120407194837147) (lf 1144019321196298398) (lf 123710025212121) (lf 1015815)) (node (lf 99517145063587) (lf 120410416455883) (lf 16040943823) (lf 123157516910646)) (node (lf 8707709976289488486564) (lf 1531274456747122756) (lf 140203706269886) (lf 8707709976289488486564))) (node (node (lf 139273) (lf 101717040857256) (lf 53332555767837) (lf 3219847)) (node (lf 10537361557) (lf 5704818755) (lf 15772475619) (lf 15033573472)) (node (lf 127005875314855) (lf 13758980293) (lf 17248919729) (lf 116561655005256)) (node (lf 1450033) (lf 9003002018649834291348) (lf 3211529) (lf 1450033)))) (node (node (node (lf 1089541) (lf 103916265447603) (lf 53332287348809) (lf 3506485)) (node (lf 46732801155093) (lf 8389107765) (lf 69825364418591) (lf 14228168788)) (node (lf 12819095703) (lf 118211393151171) (lf 6912811049) (lf 1015832)) (node (lf 828759099802173576) (lf 13893198023) (lf 206716306915384) (lf 128657222615126))) (node (node (lf 1122313) (lf 1396146674501730326) (lf 136903762043093) (lf 3375445)) (node (lf 118209782210711) (lf 8523341879) (lf 140202699579599) (lf 12080701492)) (node (lf 11476967587) (lf 119310502125705) (lf 1941613) (lf 117659824472116)) (node (lf 4094009381) (lf 15101206729) (lf 745531) (lf 136354877866086))) (node (node (lf 9961593105864873607174) (lf 66524279136281) (lf 122610245001371) (lf 3490145)) (node (lf 102815008776339) (lf 1441185969646010400) (lf 141302345490593) (lf 1187864)) (node (lf 810740302977712260) (lf 129207314784459) (lf 16040911023) (lf 12214829110)) (node (lf 4228243495) (lf 119311307530389) (lf 17249018081) (lf 4228243495))) (node (node (lf 1319057) (lf 1531963) (lf 123709890978005) (lf 3506557)) (node (lf 14832378013) (lf 117111747322053) (lf 15772442787) (lf 1015825)) (node (lf 127005875364007) (lf 14832771277) (lf 140753462198448) (lf 126457259802696)) (node (lf 797232803100295312) (lf 1540279456911376406) (lf 3260685) (lf 797232803100295312))))) (node (node (node (node (lf 9518817198302440767492) (lf 12550856883) (lf 122609976533143) (lf 3326223)) (node (lf 10403094675) (lf 855787295844221098) (lf 123709890928845) (lf 1089543)) (node (lf 1302559) (lf 1630279) (lf 130857387704518) (lf 12080021528)) (node (lf 3288670247) (lf 8707854109071898132676) (lf 2007251) (lf 117661971955796))) (node (node (lf 1220741) (lf 103916265447573) (lf 53332287332425) (lf 3522871)) (node (lf 117110136283283) (lf 103916399665325) (lf 123710025195679) (lf 15436128358)) (node (lf 53328528793625) (lf 8486430125394151096454) (lf 130307900334283) (lf 109962437656616)) (node (lf 102815948431523) (lf 16040845519) (lf 136905573990584) (lf 126458467762266))) (node (node (lf 9887797121271134814212) (lf 855785096552530086) (lf 136904298930389) (lf 3359063)) (node (lf 18143619768341) (lf 140200551866551) (lf 9371954918370892693662) (lf 14362402902)) (node (lf 15235113123) (lf 972891882211819716) (lf 130307833036972) (lf 136351522422836)) (node (lf 15906218155) (lf 14295916691) (lf 141304358887615) (lf 139653681234026))) (node (node (lf 1433735) (lf 3825541145) (lf 999919527894007962) (lf 3375481)) (node (lf 981871590655615122) (lf 15235326147) (lf 141302345441441) (lf 12483436602)) (node (lf 56628540137507) (lf 1053955576194228418) (lf 131407411994799) (lf 119859250413626)) (node (lf 11745452199) (lf 121510330671253) (lf 3227907) (lf 11745452199)))) (node (node (node (lf 1204359) (lf 12550824083) (lf 999917878962077846) (lf 3375385)) (node (lf 12013756563) (lf 855786745484361882) (lf 1826911) (lf 1089560)) (node (lf 6375858207) (lf 56630687883331) (lf 130857387475110) (lf 14227767320)) (node (lf 101716705222821) (lf 6375989319) (lf 1728691) (lf 128657088397396))) (node (node (lf 73735) (lf 9002857885867424759956) (lf 48933972287513) (lf 3440961)) (node (lf 47830836387863) (lf 103916332482716) (lf 140202833862863) (lf 1089660)) (node (lf 123705863954589) (lf 40136939708425) (lf 131407411765419) (lf 136350717116456)) (node (lf 129204361715875) (lf 53331750395977) (lf 1024091) (lf 139652607492186))) (node (node (lf 1286277) (lf 1515577) (lf 1117015867454570708) (lf 3539287)) (node (lf 84628054252196339615170568) (lf 140200551833759) (lf 12986944728738600517664) (lf 15436144742)) (node (lf 3557105701) (lf 972891882211819656) (lf 13503584176538450182190) (lf 109963377180726)) (node (lf 12684992677) (lf 14698569923) (lf 140754603065534) (lf 12684992677))) (node (node (lf 1695919) (lf 136901614297269) (lf 68725718605909) (lf 3506553)) (node (lf 6241361941) (lf 15235375299) (lf 9445746397716005126304) (lf 14630469649)) (node (lf 127004935774371) (lf 7315529805) (lf 140203773452463) (lf 136351925076026)) (node (lf 16040452263) (lf 9003002018649834406036) (lf 3514795) (lf 16040452263)))) (node (node (node (lf 1597587) (lf 1387141674337476628) (lf 48934106603593) (lf 3375413)) (node (lf 29138736029715) (lf 68723570860085) (lf 69825498701911) (lf 12482723845)) (node (lf 10671579287) (lf 118211393167559) (lf 843817) (lf 15435874328)) (node (lf 828759099802173604) (lf 14027448519) (lf 16443416757) (lf 119861129461846))) (node (node (lf 1237127) (lf 1499191) (lf 66526963769369) (lf 3440975)) (node (lf 100615985488019) (lf 8523341883) (lf 122610245099679) (lf 1187975)) (node (lf 1335331) (lf 110514274869385) (lf 1071986469458493610) (lf 102266661453876)) (node (lf 1053937981860438178) (lf 15101206735) (lf 1040443) (lf 15033401440))) (node (node (lf 1679517) (lf 3825655849) (lf 122610379350219) (lf 3375457)) (node (lf 102814874558611) (lf 1144019320927797406) (lf 141302345490653) (lf 1106044)) (node (lf 99517413499043) (lf 129206509478091) (lf 16040943791) (lf 126456051843126)) (node (lf 1433647) (lf 1531274456747122708) (lf 17249067257) (lf 1433647))) (node (node (lf 270353) (lf 136351858475188) (lf 68725987057741) (lf 3391869)) (node (lf 12684861595) (lf 5704851525) (lf 15504007363) (lf 15436226662)) (node (lf 100617059360931) (lf 14832738507) (lf 15906513073) (lf 117661166649416)) (node (lf 11879702701) (lf 1761367) (lf 3178765) (lf 11879702701)))) (node (node (node (lf 73733) (lf 101716973740181) (lf 66526963769431) (lf 3359031)) (node (lf 46732801187861) (lf 8389107757) (lf 105785658228184424664121374) (lf 14362386518)) (node (lf 14966579351) (lf 127007486173379) (lf 991305) (lf 17046683672)) (node (lf 828759099802157192) (lf 14966972619) (lf 136905641107641) (lf 136353804124246))) (node (node (lf 40134926082057) (lf 11437260579666835849238) (lf 123709622509769) (lf 3391829)) (node (lf 819742003734659206) (lf 8523341871) (lf 140202699579551) (lf 12214919222)) (node (lf 15235063971) (lf 119311039013061) (lf 8389501005) (lf 119858847760436)) (node (lf 7315234853) (lf 8265082710607389065360) (lf 1711436585126035516) (lf 15436054630))) (node (node (lf 1302673) (lf 3825639465) (lf 999920078253867210) (lf 3514795)) (node (lf 120407194820755) (lf 1441185969377509408) (lf 123709890961617) (lf 11275477032)) (node (lf 810742502000967812) (lf 120410416439491) (lf 17114718415) (lf 139650191573046)) (node (lf 11879702699) (lf 134705007239381) (lf 141304291852512) (lf 11879702699))) (node (node (lf 1450129) (lf 105016045559979) (lf 123709890977997) (lf 3359103)) (node (lf 12684861589) (lf 918844288368394372) (lf 1053968771877191842) (lf 1187964)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 130857723101360) (lf 128656283091016)) (node (lf 12282405043) (lf 12617996333166656798742) (lf 3293453) (lf 12282405043))))) (node (node (node (node (lf 1204357) (lf 12282388643) (lf 999917878962176198) (lf 3178773)) (node (lf 12013707411) (lf 855787295844221082) (lf 123709890928797) (lf 1106053)) (node (lf 2214846487) (lf 47833655337027) (lf 130857387704486) (lf 12214255640)) (node (lf 97318121824421) (lf 1695823) (lf 2007219) (lf 119860995244116))) (node (node (lf 1351813) (lf 103915996881045) (lf 66526963769429) (lf 3350935)) (node (lf 117110136348821) (lf 103916399665309) (lf 123710025162959) (lf 15704563818)) (node (lf 6509830175) (lf 8486466157489704943750) (lf 130307900334251) (lf 119858042454056)) (node (lf 129204227498147) (lf 8781650092566125297862) (lf 140754200232120) (lf 128657491050586))) (node (node (lf 1286289) (lf 855785096552530070) (lf 136903762026697) (lf 3408215)) (node (lf 48930482233367) (lf 140200551866543) (lf 1843297) (lf 14630469639)) (node (lf 8338730055520019054755) (lf 7969930299079227113608) (lf 1957999) (lf 12080611380)) (node (lf 11879686309) (lf 14698602707) (lf 141304358756543) (lf 16644014200))) (node (node (lf 1695879) (lf 8120639529) (lf 1810525) (lf 3408249)) (node (lf 2214830101) (lf 13624729795) (lf 9445746397716005191888) (lf 13422960712)) (node (lf 56628540203047) (lf 1679437) (lf 140203773485263) (lf 123157785346106)) (node (lf 12819226795) (lf 134704470204565) (lf 3350935) (lf 12819226795)))) (node (node (node (lf 1335431) (lf 6863008549520194945170) (lf 999917328870719638) (lf 3424537)) (node (lf 14161240211) (lf 1548349) (lf 53332690034775) (lf 11275378728)) (node (lf 10805829787) (lf 56630687948871) (lf 1071983720075411622) (lf 14362001432)) (node (lf 97318121808009) (lf 7449731143) (lf 134155586912434) (lf 136353669906516))) (node (node (lf 319495) (lf 9002839869819446395028) (lf 66526426865689) (lf 3506497)) (node (lf 47832447000599) (lf 103915929829532) (lf 140202833862815) (lf 17046741118)) (node (lf 88521290514576) (lf 48933703852103) (lf 129207851638955) (lf 11275305000)) (node (lf 129205167055019) (lf 12396576851988690042896) (lf 1024059) (lf 126458870415456))) (node (node (lf 1417349) (lf 3825655861) (lf 1117015867454570696) (lf 3342685)) (node (lf 84628054252200188107210760) (lf 860289795624386718) (lf 12986944728738332016672) (lf 15704580202)) (node (lf 3557138469) (lf 972891882211803272) (lf 16040943847) (lf 116560447045686)) (node (lf 15906218149) (lf 14698569875) (lf 140754602934462) (lf 15906218149))) (node (node (lf 927837191354318982) (lf 136901614297257) (lf 53332555767885) (lf 3539321)) (node (lf 6241624093) (lf 8338874188302428700867) (lf 9445746397715736690848) (lf 14630920282)) (node (lf 100617059377319) (lf 6241755205) (lf 9372022478413690945710) (lf 12483264570)) (node (lf 16040583343) (lf 9002984002601856041108) (lf 3547567) (lf 16040583343)))) (node (node (node (lf 1597603) (lf 1387139475112755220) (lf 66526426882133) (lf 3391797)) (node (lf 46732801122323) (lf 4094074925) (lf 53332690001951) (lf 12483338298)) (node (lf 12819095707) (lf 127007486189767) (lf 8121016393) (lf 15704342552)) (node (lf 792726454291169416) (lf 14966989007) (lf 136355885252788) (lf 123159664394326))) (node (node (lf 1368199) (lf 1396149973103861798) (lf 123709622509781) (lf 3178833)) (node (lf 118208171532435) (lf 4228309039) (lf 140202699612367) (lf 1105944)) (node (lf 2617548835) (lf 119311039013063) (lf 1062978719843958954) (lf 109963242962996)) (node (lf 1053944578930204834) (lf 14027432137) (lf 876635) (lf 139653010145376))) (node (node (lf 1679533) (lf 3825655833) (lf 122610379350171) (lf 3408225)) (node (lf 120407060603027) (lf 4228358177) (lf 123710025179345) (lf 17046683655)) (node (lf 99517413531813) (lf 120410282221763) (lf 17114718439) (lf 128655075131446)) (node (lf 3288719399) (lf 1531272257522401300) (lf 141304358969569) (lf 3288719399))) (node (node (lf 663569) (lf 136351858475176) (lf 68725987057693) (lf 3416479)) (node (lf 14832345243) (lf 5704884293) (lf 15504007331) (lf 15704662122)) (node (lf 127005338427555) (lf 15906480331) (lf 17248690353) (lf 119860189937736)) (node (lf 11879702697) (lf 1540282755513507910) (lf 3195149) (lf 11879702697)))) (node (node (node (lf 172037) (lf 103915996995749) (lf 53332287348761) (lf 3408183)) (node (lf 83417800140907063963435012) (lf 8389107741) (lf 123710025195735) (lf 14630469637)) (node (lf 14966841503) (lf 127008023044291) (lf 991273) (lf 98967321215016)) (node (lf 96218878664867) (lf 16040714443) (lf 141303956054201) (lf 14362312790))) (node (node (lf 79791760605864921497911300) (lf 101717107957927) (lf 136904298930391) (lf 3424597)) (node (lf 963857191810515078) (lf 69823216705591) (lf 9371954918371161194702) (lf 12483354682)) (node (lf 11476983971) (lf 114912455598217) (lf 8389500973) (lf 123157382692916)) (node (lf 11879686315) (lf 14430150867) (lf 2089087) (lf 139653412798566))) (node (node (lf 1433745) (lf 3825639449) (lf 999920078253867162) (lf 3285391)) (node (lf 120409073901723) (lf 1441184869865881632) (lf 123709890961569) (lf 12080783412)) (node (lf 810742502202318980) (lf 129207314800843) (lf 17114718383) (lf 109963645616186)) (node (lf 11879702695) (lf 121510599237781) (lf 3162371) (lf 11879702695))) (node (node (lf 1712273) (lf 103916399648923) (lf 123709890977949) (lf 3383707)) (node (lf 14832345237) (lf 954873085387358340) (lf 1892455) (lf 17046683665)) (node (lf 8486285992611741450374) (lf 14832738501) (lf 140753461969072) (lf 136352864600136)) (node (lf 12550840499) (lf 119311441748167) (lf 3326221) (lf 12550840499))))) (node (node (node (node (lf 1335429) (lf 12282388627) (lf 999917878962176150) (lf 3227925)) (node (lf 10403111059) (lf 855787295844155546) (lf 1008927827197264028) (lf 1089553)) (node (lf 4228128799) (lf 47834058006599) (lf 1071983720075411622) (lf 12482723864)) (node (lf 101716705222823) (lf 5436465223) (lf 1859795) (lf 123159530176596))) (node (node (lf 1613957) (lf 6936804533563976614036) (lf 53332287332377) (lf 3375425)) (node (lf 810733704834072708) (lf 103916332548268) (lf 140202833862871) (lf 16644087928)) (node (lf 6509830173) (lf 1646665) (lf 130307900137643) (lf 126455112319016)) (node (lf 129205167038635) (lf 1712209) (lf 1040509) (lf 136354072559706))) (node (node (lf 1417361) (lf 828762948696850582) (lf 136904298930377) (lf 3424599)) (node (lf 48930482233365) (lf 140200551866527) (lf 53332690051105) (lf 14630838362)) (node (lf 1351717) (lf 936859236700815496) (lf 69826438291535) (lf 139650057355316)) (node (lf 12685025453) (lf 14430134467) (lf 140203773386943) (lf 139654620758136))) (node (node (lf 1433759) (lf 8120639513) (lf 53332555817045) (lf 3424633)) (node (lf 6241394717) (lf 15235342531) (lf 8302034753247350751392) (lf 14228267092)) (node (lf 96218610196643) (lf 5436448837) (lf 140203773485231) (lf 126456320278586)) (node (lf 16040452267) (lf 9003002018649834406084) (lf 3416479) (lf 16040452267)))) (node (node (node (lf 1597575) (lf 1482805) (lf 1777753) (lf 3490073)) (node (lf 7748434236364146507923) (lf 4094124085) (lf 69825498701915) (lf 12080685108)) (node (lf 10805829783) (lf 118210990497987) (lf 991335) (lf 14630469656)) (node (lf 101716705222793) (lf 100949364644900102929465414) (lf 16712114389) (lf 14228095060))) (node (node (lf 581639) (lf 9002857884217955877012) (lf 66526963769417) (lf 3522881)) (node (lf 47832446984211) (lf 1564735) (lf 122610245099727) (lf 1187847)) (node (lf 123156108132496) (lf 5436416009) (lf 1071986469458690250) (lf 139649252048936)) (node (lf 129205167022243) (lf 14027448525) (lf 1040491) (lf 128657893703776))) (node (node (lf 1679493) (lf 31339772813337) (lf 1117015867454554312) (lf 3318163)) (node (lf 84628054252200188107194376) (lf 1144019321196298414) (lf 12986944727638820388896) (lf 16644104312)) (node (lf 95119098552483) (lf 1663051) (lf 17114718443) (lf 119858981978166)) (node (lf 15906349229) (lf 1744981) (lf 1153061708313116862) (lf 15906349229))) (node (node (lf 1187857) (lf 136901614280873) (lf 68725987057749) (lf 3187075)) (node (lf 10805813403) (lf 46734412128323) (lf 9445746396616225063072) (lf 15033171985)) (node (lf 127005338443943) (lf 14027432139) (lf 17248936145) (lf 139650460008506)) (node (lf 8781505959783715651750) (lf 9003002017000365523092) (lf 3383707) (lf 8781505959783715651750)))) (node (node (node (lf 873787397950718084) (lf 11363464596172608667668) (lf 48934106603545) (lf 3424565)) (node (lf 29139004497941) (lf 4094074909) (lf 69825364451415) (lf 13422862408)) (node (lf 14966579355) (lf 127008023060679) (lf 8121016361) (lf 16643981336)) (node (lf 828755251310133384) (lf 16040730831) (lf 2039929) (lf 126458199326806))) (node (node (lf 1630343) (lf 1396149973103861782) (lf 119311441764553) (lf 3342673)) (node (lf 118209782145171) (lf 4228309023) (lf 140202699612319) (lf 11275395112)) (node (lf 11208532131) (lf 114912455614601) (lf 1071985919098699946) (lf 116560312827956)) (node (lf 3288703013) (lf 15101206733) (lf 876603) (lf 128658296356966))) (node (node (lf 918828892453732484) (lf 8120639543) (lf 121510733373595) (lf 3440993)) (node (lf 120409073885339) (lf 1441185969646010416) (lf 141302345490641) (lf 17046757502)) (node (lf 774711505958748292) (lf 129206375243971) (lf 16040911055) (lf 136351656640566)) (node (lf 4228259887) (lf 12544200349672429617172) (lf 17249067233) (lf 4228259887))) (node (node (lf 1187977) (lf 136351858458792) (lf 105181121531399715726917660) (lf 3441021)) (node (lf 12684894365) (lf 117111478853827) (lf 15772442819) (lf 16644186232)) (node (lf 127005875298467) (lf 14027432133) (lf 140753462198480) (lf 123158724870216)) (node (lf 11879686313) (lf 1540282755513507862) (lf 3244301) (lf 11879686313)))) (node (node (node (lf 303109) (lf 103915996995733) (lf 66526426882121) (lf 3424567)) (node (lf 83418980732527781374738436) (lf 68723570810925) (lf 123710025195727) (lf 14630821978)) (node (lf 8191210140627843104918) (lf 127008023109831) (lf 598057) (lf 100066832859176)) (node (lf 102816082665643) (lf 14966972615) (lf 140754200461528) (lf 139652339056726))) (node (node (lf 756683911430455428) (lf 105015777091751) (lf 136903762043081) (lf 3490133)) (node (lf 963870385950048390) (lf 105015911309487) (lf 8265145767599913156766) (lf 13422878792)) (node (lf 12013854883) (lf 119310502109321) (lf 15906726093) (lf 126455917625396)) (node (lf 11611234469) (lf 14698586323) (lf 8523604031) (lf 136355146301546))) (node (node (lf 1695889) (lf 8120639541) (lf 999920078253801626) (lf 3309935)) (node (lf 120409073868947) (lf 13356277955) (lf 141302345474257) (lf 12215001142)) (node (lf 1368103) (lf 129207314768067) (lf 140203773485287) (lf 116560715481146)) (node (lf 12819243183) (lf 134704738771093) (lf 3195139) (lf 12819243183))) (node (node (lf 1543675923) (lf 105015911276699) (lf 121510733455565) (lf 3441023)) (node (lf 14832607389) (lf 954875284410613892) (lf 131407143526599) (lf 17046839422)) (node (lf 8486322024707295297670) (lf 15906480325) (lf 140753327751344) (lf 13422788680)) (node (lf 12148170915) (lf 122610110881991) (lf 3162383) (lf 12148170915))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e343cd84110f61 0x109420a87948f1b 0x1e0c20d87868f97 0x1cc23c6c78d0f96) (w 0x1dda3e5c25704be 0x1dca3e6c41b083e 0x1f363e68795085e 0x14223e7c2650e3d)) (q (w 0x180402c47d182e2 0x177c33886008fa7 0x5943eac00300b2 0xd6c17647d782c6) (w 0x1f6e18b84048fb3 0x116a3e8c5890fa1 0x186a3eec35d096a 0x19bc2f947df8cfa))) (q (q (w 0xc2eec0430bba 0x13dc27c80168fc3 0x13dc1af85348fc7 0x10c2f085f48fcb) (w 0x1b22fac6010bc3 0x1ed4300c5670aca 0x1fa62d387b28fcf 0x1fae0af81470289)) (q (w 0x1fb63d085ab0f65 0x15943f7c7e90f69 0x1bc436481ed00da 0xb143da47f1822a) (w 0x1fd60f481448fe7 0x1f9e3d985a70fcd 0x1b2406e835f0a6e 0x169c3f947f78de2)))) (q (q (q (w 0x14dc1ae87b300da 0x5c10482830fe2 0x1f8c3f680dd0fee 0x1fc637886c90d42) (w 0x1fc63f880df0fd9 0x14dc0e7837500ad 0x1f8c3f387f38a62 0x3cc3f680dd01be)) (q (w 0x1bc436486a10fe2 0x82410580168fcf 0x1fde1af87ec8fe3 0x16ac3d084b708c5) (w 0x82c00b87f70f66 0xb1c145858b0412 0x1ed43f386c90d42 0x1fc414547f98fd2))) (q (q (w 0x1e841ae806d058a 0x1a843fb87b30b56 0x1fe430085370fce 0x1b2437887e90f6a) (w 0x1b41ae87ec8fef 0x1fa43da82c7058a 0x162414586f10d92 0x118a3fcc7e70fee)) (q (w 0x1ecc2d587a1096a 0x1b2416382c500da 0x162414585870de2 0x1fbc3fc87e70fee) (w 0xf341e580168fcf 0xc0a685dc8fef 0x1fe62f786388bbb 0x16323fdc54f0b95))))) (q (q (q (q (w 0x185410947fd89e2 0x12d403647ff8bce 0x1b243f78801896e 0x1f9c0d687ed0de2) (w 0x200c23187ec9007 0x20161c0852e9007 0x18043f1805708b6 0x37406f80d71002)) (q (w 0x1a843d985ab0f42 0x6b40d386f10d92 0x18063f788030fce 0x8da3f7c7f90c85) (w 0x1fdc3f647f9815a 0x6bc36486a10c02 0x37c22e46018fce 0xd7c40080170fdb))) (q (q (w 0x169c2d587b50f42 0x6bc37886c90d42 0x200630087e7035a 0x200e142811d08b9) (w 0x82c16380ff0509 0x1b402b880101be 0xd741ac87f7002e 0x16ac3da87a106be)) (q (w 0x1bc436486a10b4e 0x1f9c0d681af034e 0x1632300c7b30c02 0x12ec2e847e78786) (w 0x19d433247f7858e 0x201e2ad85c89003 0x1172404c19f050d 0x1eca13ec58b04fa)))) (q (q (q (w 0x1804405c7af0b52 0x203627a80168c03 0x1b2407c5d30b91 0x16442c6481183da) (w 0x20562a685369027 0x1b240bc1af0a6d 0x204240cc56b0742 0x10e420348118742)) (q (w 0x161c204481b877a 0x207618b843f0a12 0x10f440fc5d90b3d 0x7ec13582469043) (w 0x200640086149047 0x1022412c5550af9 0xc5c413c3bd086e 0x81c10280169053))) (q (q (w 0x20b6221859e9057 0x19ea417c4b10819 0x9bc2d1467b8cfa 0x19d431d48318b22) (w 0x20d632d86189067 0x91a2f5c5eb0c7d 0x166241bc1fb04d2 0x20ee2f388398cca)) (q (w 0x11e422e483d8c76 0x21061af8462907f 0x84441dc83b0c29 0x20fe1df883e9087) (w 0x186c2f786630b31 0x163c21c859e908b 0x164413585a2908f 0x19ce33a86729093)))))) (q (q (q (q (q (w 0x118a425c5550b95 0x912426c4af06ba 0x1682427c1fb04d6 0x168a428c26b0b22) (w 0x7f41424853888a 0x215e08e82d290ab 0x189a42cc5e90ccd 0x216e30d86278cfa)) (q (w 0x19ac307c65b0c1d 0x217e24e840690bb 0x18a430ac6750c29 0x17a62f4865690c3) (w 0x20da431c1e900d9 0xc5c281483782e2 0x219e2b485c890cb 0xb0c14248698972))) (q (q (w 0x5c4282486b8406 0x214e2c7885290db 0xa2a437c26d0b45 0xb7c191487181be) (w 0x18ec33a865490e7 0x217e1e2885e8ceb 0x180a43ac5890a61 0x179632880590bca)) (q (w 0x180e05180df011d 0xfd2328c67d0c85 0x19a432348778fde 0x21e62a7880e8c8f) (w 0x140a43dc5550a09 0x95c2cc487d8aae 0x220618a850290ff 0x220e1ce83910af9)))) (q (q (q (w 0x221628885130e45 0x22143bc851f0e4d 0x1e7c21c8790910b 0x222628f8696910f) (w 0x15fa445c51f0f01 0x11c024807d0a86 0x1bc421e84ec911b 0x223e03c807d0dd2)) (q (w 0xbfa448c5590af9 0x15640bd489386fa 0x5418e85030a12 0x21f618f887c912b) (w 0x156444bc1750a09 0x226e0b881989133 0x117244ec0890175 0x144153489f877e))) (q (q (w 0xdc417f42a78552 0xf1442642a985c2 0x22861a386e4909b 0xfd2451c07b1119) (w 0x146c37248a58612 0xf4a454c43b114f 0x9842cc48ab8132 0x17ce2f98042915b)) (q (w 0x1bca457c5af0dfd 0xa3c16c48b18a1e 0x22d609484cc9167 0xb7245bc09907a9) (w 0x15ea0dcc1b9036e 0x11c2aa88b98a86 0x22ee03e807b0092 0x177a2fac5f500b1))))) (q (q (q (q (w 0xcac06545df8ce2 0x22ec457432b87f2 0x19f430546718dea 0xac411b467d8c36) (w 0x11941f748af815a 0x17b62f6862e917b 0x1662317c36308c5 0xc0c1a348bf84ce)) (q (w 0x230e45386f69183 0x1f403b851f1141 0x23160bb85089143 0x1bd2463c1770a19) (w 0x48c26646f58b52 0x232613785a08247 0x184a465c26d048d 0x128427548cd8ca2))) (q (q (w 0x234617983d0919f 0x84a469c2eb06c1 0x2b41fb48cd919a 0x20f641e83d291ab) (w 0x1b9246bc6510cc5 0x4a426548d9869a 0xf4c31d85e70caa 0x18ee20885e78132)) (q (w 0x190c2f786530995 0x2b409483f70ca7 0x21de43b83d291b7 0x199a46ec5a70dfd) (w 0x4a42cc84cb0bd2 0x155445845e984ce 0x1a24279880c8ccf 0xbfc1a3480d8d66)))) (q (q (q (w 0x1acc0248689064a 0x237e03e807700be 0xbcc1fa87ef07a1 0x4c27d47ef8612) (w 0x196c31048e18022 0x169c37d46498c92 0x22fe21688be91c7 0x20f2472c4f10a5d)) (q (w 0x187a473c42d0132 0x23842c6461f8cd2 0x17a621985e891d3 0x172a475c0a3045d) (w 0x52c10848ed855e 0x23be47186fe8297 0x1f403b851b11b1 0xf861ed83e111b3))) (q (q (w 0x228a478c51d0db5 0x1f403d857d0a9e 0x153c44648f391de 0x1bdc2f486d8911b) (w 0x23cc26985d30de2 0x23d6477848b08ca 0x1742269c4d30b3d 0x174c37b88f50cce)) (q (w 0x23de05482368ccf 0x23e600980df0c5d 0xab405188f7011d 0x37c231852d0512) (w 0x11c02286890fc6 0x16241df88f50d66 0x1bd433185ef0c36 0x95c02280490912))))))) (q (q (q (q (q (q (w 0xc5c45845ef8df6 0x10bc37486e5080a 0x17bc2cc840f0836 0x23d440786f704ae) (w 0xb0c36f85c3055e 0x12241df86f10cce 0x1bd22e1c0450092 0x1fc413f846306be)) (q (w 0x12241df85c30b1a 0x1acc02480450d12 0x175c37d866711ea 0x17be1de87da8b87) (w 0x1142e185d7090d 0x196c32c45c38092 0x196642282368c37 0x196e37685ab0df5))) (q (q (w 0x235415c8649046d 0x84a333c0ad04aa 0x101231fc63f106a 0x8342c646f5877a) (w 0x1f8e45886f68fb7 0xf5a3f8c5550b91 0x2ec206483585e6 0x20aa422c013063a)) (q (w 0x382415c6890d66 0x14b414548b18116 0x140c18b88a691ef 0x1bcc2aa88bb09e2) (w 0x21c31748a78a1e 0x18c431148fb8026 0x23f630f82368c47 0x229e37d88a711b9)))) (q (q (q (w 0x1ba22f7c4370bdd 0x20ac2c648a7914e 0x20361e2831d101a 0x1bcc13685130db5) (w 0x10e42c7880d0b46 0x10e440d8405016e 0x23d402280490912 0x229c37b865b078a)) (q (w 0x175446e480d8dd2 0x23d440684c5111e 0x203637d88a70dee 0x12424485d909d9) (w 0x1bdc03e8079008a 0x118a415c8f5114e 0xa2c2c6852d8a5a 0x216c11b488f91f2))) (q (q (w 0x223c371829105b2 0x124169812904aa 0x16f402e805b00be 0x21c05486fb0dbe) (w 0x1b8a2dec3c5080e 0x16f415782bd111e 0x21c36f805f0092 0xb322dec3c5080e)) (q (w 0x14a42e885c90b86 0x1bfc2c688fb08c6 0x2ec44e80870b7a 0x1acc02f80490db2) (w 0x101c406805d00b6 0x163c47a86e9078a 0x11e437888a70dee 0x12222dec65b1056))))) (q (q (q (q (w 0x1140248439087a 0x16f445386f70dd2 0x1836334860c8b7b 0x18f2359c2030b19) (w 0x1534281463d8cd2 0x1b8e2d686e2901b 0x1ec2e9888d101d 0x20ae47a86fb11ba)) (q (w 0x922446c27f01c1 0xf842e1488f8586 0x14142448171059a 0x15f42e884f10bae) (w 0x147436d85551176 0x17402d80450092 0x1bdc47a807d00f6 0x11647186ff1056))) (q (q (w 0xf86011802707dd 0x170e3d384450ee9 0x1e8a453c2e106c5 0x19bc2ff48dd8a22) (w 0x117c17483628bff 0x14443b942e988ba 0x23ee367806c8cdf 0x23fe1de843907d5)) (q (w 0x2406011802707d9 0x15f2481c5d30b3d 0x172a482c1f50aba 0x24262ae8907858a) (w 0x8d2431c03510c5 0xdec1dd490b8562 0x243e20883d0921b 0xc841c983a10af5)))) (q (q (q (w 0x231627a88c49223 0x235416c86270c85 0xb3a313c2550252 0x206a167c2d100ce) (w 0x90a168c119023a 0x234474464382e2 0xa0c07987f2811b 0x108438548e98516)) (q (w 0x182c06649138f06 0x245e25885d0922b 0x1c2a48cc30f0811 0x4e40ad491b815a) (w 0x75c0ea8234923b 0x21d643a8282923f 0x19122efc5df0005 0x19241fd46458ce6))) (q (q (w 0x2486056824f0472 0xdee2bc837b0af9 0xa12491c4690f09 0x193c2fd49258b16) (w 0xa8410945fb8086 0x129c2e64097812e 0x1662ff80588543 0x17fe29f854100ad)) (q (w 0x185a327c1170509 0x93c3fc46178cd2 0x249e1e284048cd3 0x14ba494c4f10a19) (w 0x24ae1ae84f10ac2 0xe5e2bc83970afd 0x1224496c0550559 0x97416c492f81fe)))))) (q (q (q (q (q (w 0x2b432c49318252 0x9c15446598842 0x229e1b888a68553 0x55a0acc02502b1) (w 0x940ad4157804a 0xc06013830082b7 0xbfa17dc02705f5 0xd40be42ff804e)) (q (w 0x5fe01a817e82fb 0x5ea0aec02502b9 0xcc05f417b806a 0x30601980c0817f) (w 0x2ea05ec0330179 0xdc40840bb8066 0x10601880409023 0xfa098c0790261))) (q (q (w 0x1e4097403f8062 0x4b603c812c825f 0x29a0fcc07b03f1 0x1f41dd40a78046) (w 0xbf601382fc8777 0xc82191c0370645 0xdc1924321806e 0x2276019889c864b)) (q (w 0x21ca449c0271125 0x163c47f4873806e 0x243603e890c91ff 0x27248ec1bf1239) (w 0x6c01e409d803a 0xf603a83ac8037 0x205204fc01d013d 0xdc40c43ad89e2)))) (q (q (q (w 0x206627a8898902b 0x23e244cc5911191 0x3c42248c9879a 0x22e045808c908b) (w 0x1f5a046c0371221 0x3c44a402d805a 0x196612c86588faf 0xa40bc4f9102d)) (q (w 0x17e402140038bc6 0x17de2fb80428bc7 0xe3a021c5fd0085 0x18c4308438f8c66) (w 0x17f633086068bf3 0x178a001c6610005 0x189402145e38cba 0xce01980168087))) (q (q (w 0x5a032c065002d 0xa400b46078d02 0xc601880168053 0x5a01ac035002d) (w 0x18400b4037806e 0x18e031801680c3 0x5a308c6b1002d 0x1af400b46258d8e)) (q (w 0x18ce35b80168c63 0x5a32ec6cb002d 0x1ae400b46618d6a 0x1ac635f80168d03) (w 0x5a35ac6cd002d 0x1b3c00b46b78dae 0x1af636480168d73 0x5a35fc6d3002d))))) (q (q (q (q (w 0x1b0400b46bb8d76 0x5e36180168d83 0x1b2005c00b00d9 0x3c036400d801a) (w 0x1b6342806c801f 0x6e038802b0035 0xfa015c0210081 0x9448e403f8042)) (q (w 0x1c600c86068083 0xc2014c6830051 0x1a1c30840318042 0x1b6344806c8c0f) (w 0x18c2308c69f0c49 0x1a3431946258d2a 0x18ce351865c8c63 0x1a0232ec68b0cc1))) (q (q (w 0x1a5c35846618d1e 0x1a1635286b48d03 0x1ae2344c6ad0d6d 0x1a8435e469f8d4e) (w 0x1aae35586be8d63 0x1b0235ac6910d75 0x1a6c00b46b78d32 0x1ae620987ee802f)) (q (w 0x1f5a35dc3c71089 0x70c29b46bd89e6 0xd7c17646bf8a5e 0x96e12d814a8d83) (w 0xd6422982fb07cd 0x55a361c3bf06be 0x8b411586c78396 0x15a365c0a30d93)))) (q (q (q (w 0x1b3622984810d7e 0x1b3e01b80350a19 0x1b4e01280230461 0x1ec43cd841d0e2d) (w 0x4410086ca8daf 0x11a435846cb8b26 0x106c00b47d78c22 0x10cc38647ef8d62)) (q (w 0x16b43b148458836 0x91247cc5ab112b 0x11fc3664911816e 0x8043f346cd91ea) (w 0xfb407e83e68fcf 0x1e542108710923b 0x2b43a74845908a 0x1c10649338e1e))) (q (q (w 0x94c382420d800a 0x954380426384c6 0x140a131c2630e3e 0x211436b470189e6) (w 0xd1617c83448daf 0xfdc38fc6490471 0x24de08d80bc926b 0x24e61e084f70b19)) (q (w 0x24ee2d685a70edd 0x24f603280610985 0x12f626080690979 0x130627c81ff0b19) (w 0x24fe01280230459 0x1e924a0c0670985 0x25162d589438b52 0x3024a3c39f0649)))))))) (q (q (q (q (q (q (q (w 0xcc20449498236 0x16a43b4494b806e 0x1afc0d8494d8b5a 0x17fc297494f8a6e) (w 0x6bc2ff853092a3 0x25560ba850c92a7 0x38a4abc51d0e5d 0x2b41fd40e3822e)) (q (w 0x25662d4868487f7 0x23a24adc33b0af5 0xa4416b495d835e 0xb9c204495f8562) (w 0x12ec00749619296 0xb7c20449638972 0x684299496587da 0x1e7c24687aa92cf))) (q (q (w 0x124c3c949698f6a 0x125c3ca496b891e 0x125e4b4896b0f42 0x1c7212dc28f04b5) (w 0x1c82132c26504be 0x147439247218a3a 0x25ae28987b892d3 0x25b623682f507a1)) (q (w 0x25be20b84110e21 0x1e9a4b8c4270e19 0x147439349738a3a 0x2c00686108e4f) (w 0x1332376c6ed001e 0x167a039c07500e6 0x17f42fb4075888a 0x25de28987bc92eb)))) (q (q (q (w 0x27a4bcc3a10641 0x10643b846058c0a 0x104c3bb47718822 0x1322209c7710f0e) (w 0x109c45543ab8756 0x1dde31e83d08ee3 0x25ee238846d0bc1 0x1f124bec39b114d)) (q (w 0x2c01a497f8a3a 0x16cc3e44981801e 0x13e40d285309307 0x261e4308212930b) (w 0x1a2a4c4c0991262 0x10942cc498b8132 0xbbe17783d0931b 0xf4a391c51b0e45))) (q (q (w 0xac43ad498f8c7e 0x264e14789889323 0x1dfa4cac13d0361 0x25ec3b8499790ca) (w 0x266624983f692f7 0x1f4c2f982ef0bbd 0x2541e942ef80b2 0x260c13c893a9337)) (q (w 0x267603f83f69307 0x1a7a1d5c4730755 0x34318499f801a 0x42c24887d29343) (w 0x268e1de83ec8923 0x132a491c46f1245 0x3433049a58186 0x1b7636e800b001e))))) (q (q (q (q (w 0xa444d3c12905b1 0x26a61b585f48523 0x16624d5c0a10201 0x145c3dd49ad8866) (w 0x3c404180a6935f 0x26ce0bc850c9363 0x26d626683690995 0x11824dbc1790a09)) (q (w 0x45c04749b9822e 0x26f628e872c9377 0x8144dfc4f90b19 0x270e14789309383) (w 0x81c2c649c58566 0x17f404f49c7879a 0x26e64dc845a9393 0x272e47f89b1113d))) (q (q (w 0x125a4c9c25d1325 0xf9a4e6c3bd077e 0x132a4e7c3bd086e 0xfba075c12701d6) (w 0xdc417d49d19362 0x26941fb49d385c2 0x18f4323861b07a6 0x27560218636934b)) (q (w 0x13b24ebc5830809 0x13ba4ecc07900fa 0x276403c807d11ea 0x12a4252898091eb) (w 0x12a6223859e894b 0x27661df847907d5 0x3344edc5f90c95 0x22b4400821293bb)))) (q (q (q (w 0x21ca400c42d0132 0xfc2439c409073e 0x14124efc023004e 0x3c01949e18a9a) (w 0x16244a749e3801a 0x24e0498212929f 0x27960b8826d032d 0x8e2182c30507f1)) (q (w 0x1f4a4f3c23703b2 0x1a124f4c38b0216 0x2ea4f5c4f309ea 0x9ac12149ed8226) (w 0x2036278880c93df 0x15a2eec1490bb9 0x117423180ff06e6 0x2c35849f18b06))) (q (q (w 0x1d924f9c6f1001a 0xa0a4fac5ad0c02 0xb0405e49f78586 0x9ac41182430102) (w 0x1b0e361846093f3 0xa2a1f8c58f07e1 0x18724fdc2850382 0x27f611b87ff8ffe)) (q (w 0x1cba4ffc4171155 0x280e3de8a018a26 0xc92502c0ad0e35 0xee41a54a0785be) (w 0x26431f83d49413 0x35c23043d5882e 0xc2c18687d49417 0x14c02885428617)))))) (q (q (q (q (q (w 0x14f414d85ba861b 0x161421c89008a7b 0x7f431247d58b16 0x2641588a0d8d1e) (w 0x17e431180c9046e 0x9540048007000a 0x283e1cd84608bf3 0x28462d385d30d59)) (q (w 0x19043b885ad1419 0x1405681290bf2 0x11bc2088009000e 0xbd417887e08bf3) (w 0x266c0a681490136 0x17e4345414987a2 0x1aac350869b0d22 0x1a6400280070012))) (q (q (w 0x17e62c2858b07c2 0x80c320c5ad0d29 0x1435585f90ee3 0x118a2fcc009000e) (w 0x12d41cc85d1111a 0x1554281832100d2 0x16240258009000a 0x169c356488d8b16)) (q (w 0x18ca446c88d141b 0x1c34b888d0a22 0x24042228009000a 0x121c2c2858b0912) (w 0x17e62fc804b009e 0x1422446c55b00d9 0x17e4355423d847a 0x17e600280070012)))) (q (q (q (w 0x105c04c88cd11a9 0x284e17983d4919b 0x1b4a50ac25d0d15 0x285434781fd0556) (w 0x1614026804b0496 0x142d686aa942b 0x7f434a8009000e 0x16142218900942f)) (q (w 0xa641ea4a198b16 0x167c223869705e6 0x285c330865d0bb2 0x1aac50a8a190d32) (w 0x1c002869b0bf2 0x84a2fcc5850012 0x1a644c58a158532 0x1a6250bc5f90faa))) (q (q (w 0x262e2fc87d51316 0x117421e89ed080d 0x11bc30886a1093a 0x10ac1eb846508d6) (w 0x1c002826d0cba 0x1f5434c858b0012 0x11bc3504a198bf2 0x168c207843d07ae)) (q (w 0x262c444868d1432 0xbcc50b86190bd6 0x17e43ea86990d2e 0x27b442f43d78b0a) (w 0x167a3eac49d08ba 0x17e41eb843f1422 0x97432e43d78b0a 0x24003800507ae))))) (q (q (q (q (w 0x2400380050d56 0x174c49d86aa87af 0x7f40048007000a 0x16142cf83d70d1e) (w 0x14242ac817a9317 0x10fc4444a118a06 0x1413786311316 0x1a3c2fc8009000e)) (q (w 0x207444445f987ae 0x13402582aa903b 0x1a3c0fe85f90da6 0x1a921ebc58507ae) (w 0x1ab42e5854f0b6e 0x7f434a82af057a 0x1a7a15ec1fb0d22 0x1c00283d70cb2))) (q (q (w 0x157444645f98012 0x1a442fc868a911b 0x17e634d82bd03f6 0x15544c5c50f0c65) (w 0xf5c34f85c9142f 0x28660048007000a 0x22fc26588bd0d6d 0x18ac31688590c36)) (q (w 0x8c219812905b2 0x1a7c2c58585004e 0x24003800507ae 0x129c35082570d16) (w 0xa342fc8a190916 0x7ec34885850da6 0x1c00283d70d3e 0x1a5215ec2bd0012)))) (q (q (q (w 0x7f415e86ad0b66 0x97c400865c857b 0xaf433083d70d3e 0x17e600380050012) (w 0x1a5616382cb0419 0x15742ad84ad00d9 0x832369c5cb0b9a 0x83603689090592)) (q (w 0x22f608e8117050d 0x1aaa50cc8650d45 0xaf433085f90532 0x17e60048007000a) (w 0x197250dc3b90699 0x1b4c24586a10bd2 0x11941eb869f0b9a 0x1c2fc86b707de))) (q (q (w 0x8c2c580050012 0x1a2a369c585004e 0x13443508a1d8bd2 0x1a7c2ad85c90916) (w 0xfbc232890107ae 0x2400385f90d6e 0x9c011858b000a 0x1b4c34a820d0b0a)) (q (w 0x169c355420d857a 0x240038005057b 0x83610685f98d5a 0x262a34ac51b0d2d) (w 0x166434f46d38a9a 0x24003800507ae 0x287e2a688649317 0x1a7a510c51d0c61))))))) (q (q (q (q (q (q (w 0x1c00283d7142e 0x1b4c34f4a178012 0x24003800507ae 0x1b4c2d786a48da7) (w 0x5a352ca170d5a 0x1054351868110ca 0xfb434c850f0a36 0x9c011898b081e)) (q (w 0x1a7c2c585850b12 0x24003800507ae 0x1b4e352820d0496 0x1a4450bc2b90469) (w 0x1a34282886d02be 0x1624287851d0d46 0x1c00283d70d3e 0x3143454a238012))) (q (q (w 0x198c3ef8a22944b 0x83412586a50da6 0x1b4e2d58610841b 0x1400380090d56) (w 0x1b448486409447 0x172408e8a23096a 0x2435586a50b96 0x8343568005000e)) (q (w 0x243b886aa841b 0x1ada320c005000e 0x14232846f07c2 0x16141f0c009000e) (w 0x6b429846a58b16 0x12d429c806d0ee3 0xa642e885bb096e 0x184434286610a9e)))) (q (q (q (w 0x18942d585a903fa 0x1aac35285890b5a 0x1a8400280070012 0x1ada330c20d0bae) (w 0x262c4c6840f07da 0x162c2c280270046 0x1a4412b85d70d42 0xf5c34f820d0c82)) (q (w 0xf5e0048007000a 0x1a14231835d00d9 0xb1c13f82c50c22 0x171431285ab0b52) (w 0x199433986610b5a 0x1c00286ab07ae 0x2834106858b0012 0x2400380050d56))) (q (q (w 0x9fe25085cc841b 0xf4a1ebc1950d19 0xf4a074c0ed01d2 0x3a416c80e701ca) (w 0xd9c1b483d081cb 0x3a6130880081cf 0x1b2076c45b0fad 0xefc35b4367835a)) (q (w 0x1c002846f07c2 0x2644fe43698012 0x284c34b43e1815a 0x10f4223869b0cba) (w 0x19060048007000a 0x1662330c3bd1201 0x286c44446a5882a 0xfba480c0270042))))) (q (q (q (q (w 0x10ec1a6498b877e 0x283601380210772 0x235e2cc88d707f1 0x121a509c38506cd) (w 0x13c1f689df077e 0x13e02580270046 0x1a02215c42b1069 0x1c002842b141a)) (q (w 0x84c30c85eb0012 0xa64348824d0132 0x1400380090d56 0x8c2c789a28857) (w 0x1f543084487804e 0x20842c186ab08d6 0x121c34c842b08ca 0x240038005087a))) (q (q (w 0x1ab42ea84e88857 0xae423284e98242 0x183c11b88ab0192 0x184c30c87df0bd6) (w 0x190446682130916 0x1a6414c8099082e 0x1c002858f0d56 0x1a6c056824d0012)) (q (w 0x13a22f5c6910856 0x183c11b80c90572 0x122c30986190fbe 0x26420b88cd0426) (w 0x9c01183f10d32 0x10ac34d80ad049a 0x22aa1f8c2990d22 0x13a604c84170c7e)))) (q (q (q (w 0x13a435b89d90da5 0x93401183f108ca 0x17ac348842b0d36 0x1c00486ab0532) (w 0x183c19543f1800a 0x84c30986190ca2 0x1a6434b809907aa 0xfc42078443088e)) (q (w 0x1c00286ab0532 0x1a6c056824d0012 0x121a195c6910856 0x79c14543d58872) (w 0x10321f8c0e300da 0x1fe434d442b8176 0x1adc31583d50c3e 0x1a44126898905b2))) (q (q (w 0xa6419586a10252 0x1400380090d56 0x1f4c18383fa890f 0xc1409a85df0922) (w 0x191c04982110472 0x1a0c00c86170c3e 0x1f5a1fdc0ad0d0e 0x24003800506d2)) (q (w 0x21e434243698d42 0x132c2d4848b0923 0x1a5c1fd865706d2 0xf5420784450d36) (w 0x4a4126858f009e 0x1aac14c832b0d42 0xad400280070012 0xf563488487056e)))))) (q (q (q (q (q (w 0x2642378427131d 0xf5435643fb8532 0x121c1fd82b90d6e 0x1419586a10d56) (w 0x1a441268009000e 0x133c1c489a88657 0x1a0c00c85e90b76 0xe2609484330d0e)) (q (w 0x3743e98a1312b1 0xe2423987d70bc2 0xadc3128283050a 0x6e415782b1056a) (w 0x25c15682111262 0x13402580190532 0x83c10686870d06 0x19cc09484c5049a))) (q (q (w 0x19ac30d86650c2a 0x1a44456866d0bda 0x14195869f0866 0x143558009000e) (w 0x1aaa1c4c009000e 0x1c00283d58b56 0x4d43f044878012 0x25c11c83050a76)) (q (w 0x16ec29e82110126 0x19cc30a87df0ca2 0x1a6c3328663015a 0x110421a88ad0d2e) (w 0x1aac1f48299081e 0x121c30883bf08f2 0x1a0c01380230032 0x1a7c348824d0d0e)))) (q (q (q (w 0x2400380050656 0x200204bc3890d42 0x239c34c44878532 0x934195869f012e) (w 0x1400380090d22 0x10d41de83e8812f 0x1a52267c0270046 0x9c01183e90882)) (q (w 0xc142ef453b88ca 0x235422089e90d2e 0x14ec2c189df07f2 0x8dc4f38239026a) (w 0x1f7c32880930422 0x22b433286630c2a 0xa6434386830032 0x1adc267869b015a))) (q (q (w 0xcac34f86ab090e 0x140048007049a 0xe24350809708ca 0x133c34d84210d22) (w 0x119435584870d6e 0x1a7c1c486a1012e 0x2400380050656 0x286a049c691049a)) (q (w 0x25e34080270042 0xc1612682b11165 0x84012818307ad 0x8da0c1c1f102be) (w 0xcae12682b70162 0xa22049c0930d15 0x128407143898366 0xac431285cd050a))))) (q (q (q (q (w 0x240038005055e 0x38e348820d0096 0xf5e0d682c50515 0x12ac25684a107e1) (w 0xac42e685cb0c4a 0x240038005055e 0xfc6348820d0096 0xb6a243c1ed05a5)) (q (w 0x6b414544cf8306 0x60e0c182d68a77 0xb5a2efc16f0a15 0x6de14a8211036e) (w 0x24c3478591103d 0x18fe23583d28bd7 0x18fc320c85f0c21 0xa340c146d3802e))) (q (q (w 0x8340118025045e 0x1a4411a80930d1e 0x30c41986d28307 0x166432e8665015a) (w 0x240038005144a 0x8dc11a84cf0152 0x1c00486ab0d22 0x60c2c98699000a)) (q (w 0x272061c0930d1e 0x243c1e982f512ea 0x6405680af01ca 0x133e04986910d0e) (w 0x101c369c48b1439 0x19cc29e84cf002e 0x11bc21286651066 0x1a6406186a1131a)))) (q (q (q (w 0x60c2c185930d56 0x1a3c0048007000a 0x1a4411b80a90126 0xa344d3865c8187) (w 0x16442f5822f0d42 0x1401280c30d4e 0x8340118009000e 0x1ab2061c0930d1e)) (q (w 0x169c2d4848b0922 0x1c00283690996 0x1a84316861b0012 0x1a8c40e80168307) (w 0x18c432e8161015a 0x942c8822d04de 0x8c0048007000a 0x2a4049868f041a))) (q (q (w 0x1a4411a815f046e 0x5c33086b68923 0x1405685eb917e 0x1a2c3488009000e) (w 0x1a8432080168cc3 0x1a6421284150b56 0x19842c985990d56 0x18ac42c84910d3e)) (q (w 0x1411b80a90186 0x1a3c3488009000e 0x25c35040c38126 0x166434c84250852) (w 0x2400380050b26 0x197421085ea812f 0x2400380050b32 0x25e049868f012e))))))))) (q (q (q (q (q (q (q (q (w 0xb6409489010d41 0x9bc14686310cba 0x1a9c2c8822d045e 0x188c315866d012e) (w 0x1401280c30c3e 0x8340118009000e 0x1a9a061c0930d1e 0x92c12b893f0b22)) (q (w 0x24c3478691041a 0x1ab2061c0c30923 0x30c34882b907e2 0x30c15c86ad0bae) (w 0x11bc36943f18d22 0x1a842c986990d56 0x1a3c2c8869f07e2 0x2400380050126))) (q (q (w 0x17442a789588bd7 0x1ab415786ab0bd6 0x1c34880c30572 0x14ca2f5c0050012) (w 0x1b41eb81ad08b2 0x153c2e884b7096a 0x16ac29c86850c22 0x1c00285bb0b52)) (q (w 0x1b6146820d0012 0x132c24585d30b99 0x1a9c32e8129084e 0x19e442c861b012e) (w 0x1ab415784910cee 0x1aac1b486a10572 0x1a44061804f0d32 0xfc40028009000e)))) (q (q (q (w 0x1aac1b4806d0bd6 0x1ab41f885eb045e 0xabc15882b90c4a 0x1c00280250186) (w 0x1a4410680230012 0x8ea027c0930d1e 0xb6204bc65d015a 0x4a40c1884b055e)) (q (w 0x124421e86a10d56 0xa34027859d081e 0x1644116865d045e 0x1a3c1068023004a) (w 0x2400280070126 0xfc6157884a8187 0x18ac117828d134d 0x16741f888fd0bd7))) (q (q (w 0x14003865d015a 0x8b4061869b0012 0x94049868f0b22 0x1244027820d0046) (w 0x111c44440c38d22 0x18c402780c30d42 0x942c8822d04de 0x24c347820d0046)) (q (w 0x30e0048005000e 0x2b411d861f0bd5 0x18c40b084910cba 0x942c8822d04de) (w 0x24c347820d0046 0x1c06186330d22 0x1a5a11dc009000a 0x8ec35084470a32))))) (q (q (q (q (w 0x8b41378631009e 0x83401180250b22 0x30c31980930d1e 0x30e0048005000e) (w 0x1aac094818305b1 0x30c00b843d0d42 0xa34027840f0922 0x942c8865d045e)) (q (w 0x24c347820d0046 0x30e0048005000e 0x153c0d981170515 0x172c48485cd111a) (w 0x30c15782b10c4a 0x1340048007000a 0x1644116859d0d22 0x8c01280930d1e))) (q (q (w 0x30e2fc804f041a 0x18442c084590a5d 0x16ac29c822f10aa 0x9423785bb00da) (w 0x19cc157820d0046 0x1894355887f0cca 0x103c049868f0562 0x14061869f009e)) (q (w 0x1ab42a78009000e 0x60e35086910572 0x164c117836900d9 0x8c01281830d6e) (w 0x199433982af041a 0x13c20786ab10fe 0x24c34780c30d3e 0xac431282b90d5a)))) (q (q (q (w 0x1400480070d22 0x153c2e585d10bae 0x1a4415c86ad055e 0x1c00286ab12b2) (w 0x175c071406d8012 0xa3434882b90d5a 0x153c0d940e380da 0x132c24585d10aba)) (q (w 0x13407186a108de 0x1aac43f866b0c36 0x30c34f804f081e 0x1ab4157828305aa) (w 0x1a4415886250572 0x1a640028009000e 0x1b4146822f0b26 0x1a3c1068023004a))) (q (q (w 0x146c34f406d8126 0x1400380090186 0x2b446088d681c7 0x10ec1dc869b0cba) (w 0x103c24880270042 0x1a44061869f009e 0x9e00280070012 0x1a7c23786a10d2a)) (q (w 0x1aac2c986990186 0x8c012828d045e 0x24049868f041a 0x5a0c1c005000e) (w 0xc26781631432 0x153c01385f70d42 0x1a0417882f500fe 0x8dc11a86ad0d0a)))))) (q (q (q (q (q (w 0x16a428d83d307a2 0x1a0c00c81830b4e 0x1994419806d0d0e 0x19b42f686630fbe) (w 0x13c20784910b32 0x160434880c30d3e 0xa6c14e85930d32 0x94146822f0d56)) (q (w 0x24c347820d0046 0xe00280070012 0x6601080250329 0x10ec32e81290d41) (w 0x13c0048007000a 0x9e510869e8047 0x2400380050186 0x640af80968127))) (q (q (w 0x1a04011869b0126 0xb5c16c81f101c6 0x19b43ef85ed0006 0x103c24885990cc6) (w 0x1a7c0368691009e 0x2400380050186 0x660ea82d68007 0x62011c1350421)) (q (w 0x7a40be401983b2 0x159425a85d0809f 0x116c1d1852e80db 0x1a340b881968127) (w 0x9428786a30a3a 0x14ba010c0030042 0xfda012c35d0aa2 0x8434f4097891a)))) (q (q (q (w 0x860048005000e 0x174c2a782c30b95 0x16b42d486250d0a 0xc0048007000a) (w 0x1400380210d56 0xaf435640218012 0x2400380050042 0x30e05c82488043)) (q (w 0xfd2071c3230819 0x85a09ac309091a 0xd9a0c1c295029a 0x21ac4fb806d01ba) (w 0x1ab430886250586 0x142d385ab0b5a 0xc1068009000e 0x134025820f055a))) (q (q (w 0x1c00285a90d0a 0x44c05e404b8012 0x1c02586aa809b 0x210a025c0050012) (w 0x157c2e541d5853e 0x9ac134802683b3 0x1c002804b0d1e 0xe00180210012)) (q (w 0x1627885630ee1 0xfda003c0ad0191 0x141a004c3f90716 0x143c31984f10a9a) (w 0x860018035006e 0x9e17a82f10bb9 0x1322025c2990b75 0x6fc0d8420d8926))))) (q (q (q (q (w 0x8ee2dc8624842f 0x252a079c0f301c1 0xa6e001858b0872 0x1a0214ec37f05f5) (w 0x1e4467429f8a22 0x17c400d42bd80fa 0x4a40c180cf12f6 0xc3f9401b8132)) (q (w 0x15e00180568307 0x23a216ac0030bfd 0xc4b042f18006 0xd9e00186ce85eb) (w 0x252a01bc003006d 0xc01a43698006 0x1960018064806b 0x182019c0030065))) (q (q (w 0xc36640618006 0xe2e001895086ff 0x18a21dc0031279 0xc4ae40638006) (w 0x133e00189528923 0x278a283c0031301 0xc25245bb8006 0xe00189f0894b)) (q (w 0x6520a6c14d03a9 0x29a0eac07b00ee 0x11c426545dd81f6 0x93411a45eb824e) (w 0x3c005865c8be3 0xf4a2fcc6d9001a 0x104404d85eb0cea 0xefc507889e8bd7)))) (q (q (q (w 0xc440bb80368bff 0x18462a6880d0a0a 0x89e1188585044d 0x7f44a782e50a05) (w 0x80427881ff06ce 0x1db448587588463 0x7fc100829a8c63 0x20a408d80ba8537)) (q (w 0x3c35a46418bde 0x198636f800d0016 0x139233ac16f0a09 0x15a341c3b90882) (w 0xfa342c38101fe 0x82c35a468784de 0x1fd4178468b8412 0x1a3627c8521039a))) (q (q (w 0x1a3e15182a500ad 0x14d2348c1fd0452 0x13c1224695835e 0x11bc0a4404f848e) (w 0x10a446841499066 0x126e2df849a8853 0xd322dfc26d0b41 0x23c234bc34b140e)) (q (w 0xc0c406469982e2 0x1a8621e88f48d37 0x11c44c815b03a9 0x1a8e171829c83ab) (w 0x167a353c2e305f5 0x37c23046ad8b02 0xb8e17182fe8d9b 0x1ab635685d311dd))))))) (q (q (q (q (q (q (w 0x1b3e46f82e7068d 0x1ec02380491171 0x16740cc46d380fa 0x13fc45086db03aa) (w 0x13c427a86d30a02 0x756356807b00ee 0x1444372843f0d9d 0x12417181d50de6)) (q (w 0x1b3e356807d00ee 0x1a9c28881d50de5 0x12436784450dca 0x275401e41d58d5a) (w 0x1b3e27888ba8d5b 0x11c02484f10a85 0xd2c27f86f2808f 0x1ec03b850f0af6))) (q (q (w 0x1b4e0ea86f700fa 0x176a36dc1d50fc5 0x13fc1a382e30882 0x1b3c02388a30af6) (w 0x143c37286f309e2 0x1ec03b80490a36 0x1b3e0ea86f700fa 0x2362149c2930425)) (q (w 0x75437b804905c6 0x1b4a171c6cf079e 0x1a9c28786f3008e 0x12417186e707ce) (w 0x75437b85870b02 0x37c14440478d9e 0x11c02286da83ab 0x11e1578930808b)))) (q (q (q (w 0x1fe2171c2e70649 0xd7c22d42e78fbe 0x1b4e15c87f88d9f 0x139a36dc1fd045d) (w 0x16ac376849d1152 0x1e402e805b00be 0x16f437486fb00fa 0x1bdc2ec86a08b7b)) (q (w 0x1bfa2dec6e90b7a 0x179424d46a18bae 0x279c3fc80090216 0x1a82004c0ad11aa) (w 0x1bc004410b8b4e 0x42c37d40098d5e 0x42e1e687ec80df 0x2ae055849907ed))) (q (q (w 0x26414c87ff0da5 0xf2c2c6449984aa 0x17962d586ec8937 0x17402d805f0942) (w 0x1a8647186ff0df6 0x1abe2e682c30dc5 0x1bec46a86df0d42 0x1bc2de86d9082e)) (q (w 0x198c32888e30dfe 0x1bdc12c80088d43 0x194422887df098a 0x16f436c84170cc6) (w 0x122c32d86af0dbe 0x1bc47186ff0d42 0x122c275882b0df6 0x1bc03e80790d42))))) (q (q (q (q (w 0x20ac15e85e48013 0x1bec02e805b00be 0x16e47186ff00de 0x2402d88bf0ded) (w 0x1ec41240098db2 0x6dc2fa405b80fa 0x110c22088c280bb 0x1bc00486e711ea)) (q (w 0x17e17283228013 0x2662037c13702ad 0xf1435940798822 0xaf60fd89ee80f7) (w 0x29a191c25d07f5 0x20a437443fb8026 0x1bfa220c0a9015a 0x16f602288e310f6))) (q (q (w 0x1bfc022815f10f5 0x174c02d45e591c6 0x146c2fac6f700b7 0x1bfa32dc8e30dfe) (w 0x1bc202dc8e300b6 0x1a8612a8009135a 0x1a8433187df0471 0x179436f82550882)) (q (w 0x16c37b865b0dca 0x110434c85bc8883 0xd3202dc05b0dee 0x2194188844b05fe) (w 0x1f403b80490a06 0x1b942cb8009008a 0x19c42af805b0cb6 0x1bfc2fa88e30dfe)))) (q (q (q (w 0x23ca004c7e311c6 0x238c37f80090ba6 0x1161e2882e8013 0x14c2004c0090db1) (w 0x4e40ab4049835e 0x1de09f817e80b7 0x19e203ec2b90be1 0x90a09fc677134a)) (q (w 0x210a220c2030586 0x1632225c25f0532 0x93410845bd877a 0x11bc48745e58532) (w 0x1f2403c879c8beb 0x3428340798f1e 0x196e00488628a0f 0x2c007800d06cd))) (q (q (w 0x21c02646718012 0x19e64408670809b 0x34005800f0c65 0x13c44f546338012) (w 0x1a8604389ec8d33 0x17a09cc139042d 0x78c4ca405f8732 0x1abe10189f6842f)) (q (w 0x1a52369c55f1251 0x164c3f3469589f2 0x1b7e27a89548db3 0x1842371c5590ce9) (w 0x161c17a461189e2 0x1b961e0896485eb 0x27e2373c24f1199 0xbc18546e98406)))))) (q (q (q (q (q (w 0x7e00f80268617 0x522013c41d0c4d 0x81c4884149803a 0xd401982488c4f) (w 0x258c006800b0cc2 0x141a378c0090976 0x2e420345078012 0x1bde0f585068de7)) (q (w 0x275c37dc1191021 0x10f425384070b92 0x1c62253c0090b06 0x163c3c786ff9326) (w 0xa823b8c5910e8a 0xbfa150c5d5094e 0x129e1a4834b06ee 0x1aaa3eac5130e59))) (q (q (w 0x24006800f0016 0x12ac256855d0faf 0x1f862ea85cb0b9a 0x1ea416285b90ed9) (w 0x12ac08e84a10fae 0x1f9e288877e8fc7 0x1c623f6c7ff0ff1 0x1db4126828f07c2)) (q (w 0x1e3c16582c70eb2 0x1e742c887450b1e 0xd0a150c2af0542 0x156c3eb43e1888e) (w 0x1f8c2e481ed0542 0x322150c5d50fc2 0x26409487f90cfa 0x1f861268411015a)))) (q (q (q (w 0x1c623f1c31313ad 0x19a438c46e78dce 0x1fd62b385ca8fe7 0x1ffe25c85650b91) (w 0x2006163828f0ed9 0x1db23fac2c90fe9 0x1dc615782c30ee2 0x12c440ec5b90f51)) (q (w 0x21e424586e70f3a 0x1b9c3ce48258eda 0x1d142c7878f0ffe 0x2092373c48b0b22) (w 0x47437387d71212 0x1d142c7878f10f2 0x1ecc3b887590b22 0x1ffe2db876c8dcf))) (q (q (w 0x16d43d448259212 0x20943eb84b51057 0xb1c3ff4825823a 0x17240f6855b0fae) (w 0x1b9e37387c1104a 0x12e43ce87e10e31 0xb143eb855b0b92 0x2004157828f0eda)) (q (w 0x1e3c3b887590dce 0x1ecc2c887450b1e 0xa2c09e817c8dcf 0x12dc415417d84da) (w 0x153c2ae87c10fae 0x1b9c2e585cd0746 0x3ec15642a18542 0x16040d682f08dcf))))) (q (q (q (q (w 0x90a3b8c0090b0a 0x109c2f3424382da 0x3d41be84888bcf 0x1f86154846308b6) (w 0x1e82150c5d30541 0x1ffe491878708d6 0x20062d5804b0e75 0x2096004800b0b75)) (q (w 0x20be12a82b10521 0x242e686fb0b91 0x218e04380e0906b 0x382440c0510911) (w 0x2226231845b01ea 0x1d02446c37306c5 0x169c3a348a18b52 0x22a62d387449147))) (q (q (w 0x16b439948ab8b22 0x22ce2d5873a915b 0x1d1445587470942 0x1a3403148ab8b22) (w 0xd6406b80df00ae 0x196a346c00906be 0x16042828503073e 0x22ac39e48b9823a)) (q (w 0x1d142c7873708de 0x16a43a248bb8b22 0x10f420248bf8b22 0x230e45187449183) (w 0x17a466c16b032d 0x12c445948cf887e 0x1c0a459c5910e8a 0x79436e413f827e)))) (q (q (q (w 0x160429785310736 0x4742c888bf0e82 0x12d409f880091a3 0x1cdc20888bb0916) (w 0x22ac39e87450b1e 0x2424456413f8b22 0x22cc39c813f0dba 0x172c08e88d10a72)) (q (w 0x228c2c887450ba6 0x228a09fc5910e8a 0x22fc3a087450a9e 0xfa09fc13f0b22) (w 0x1cde34b8009031e 0x1d0409f88791145 0x4fe2c88745117e 0x1cd23a0c119011d))) (q (q (w 0x143c39f47358a36 0x1d0c2c085031003 0xc5440048a3827e 0x228c39a813f0e86) (w 0x22b239ac13f0e86 0x1cd436e4801858a 0x22b239ac7451002 0x1cd63a28735058e)) (q (w 0x1d1439a854f1141 0x1d0c12b87308e6b 0x228618984049003 0xa2239ac7351185) (w 0x22ae2c288a381ae 0x218a456c3990a05 0x15ac2e848638226 0x22ee05b82489167)))))))) (q (q (q (q (q (q (q (w 0x15c23e80d108b9 0xd8245fc00906b2 0x26ea468c39905ca 0x23662c485870236) (w 0x14cc27c81e50361 0x3c31241b18a5e 0x237e004800d0016 0x238e2d385b10f51)) (q (w 0x1f24473c5ab0f55 0x124c33348e991c6 0x23be2d386888ccf 0xf341e588f18d56) (w 0xae42e048f391d2 0x23f623f846091eb 0x15a480c4191149 0x120e0048483090a))) (q (q (w 0x218a242c11d0c9d 0x11422d864f81ea 0x242e1ce83c508c6 0x91c28486fb0a09) (w 0x3c4d046fb8012 0x3ac356490f8012 0x73411346ad8992 0x243474911839e)) (q (w 0x172c37b82488d1f 0x12d425b88fa9247 0x3c4cf48fb8012 0x73411749298012) (w 0x24fe0e5815a927b 0x24240847f00ad 0x3401b850a9297 0x24283800b001e)))) (q (q (q (w 0x254e18a850a92a3 0x240c149558aae 0x15e00480568307 0xaa408c0091021) (w 0x2401f402b8012 0x20560048814807f 0xbc216ac00905a9 0x2400742f18012)) (q (w 0x2e004800a801f 0xe2a006c0090019 0x24248438b8012 0x133e00484ce8923) (w 0x12922ddc0090b75 0x2400144a58012 0x1a4600486908007 0x1a12343c0090d0d))) (q (q (w 0x143c39340098012 0x15442a9800a8d0b 0x1fae3f582348e4f 0x324aec56b0b95) (w 0x16a43cc41ab8356 0x14144bc850892c3 0x2596222890292c7 0x16d62db85b50ec5)) (q (w 0x25d613382570e09 0x25e62c7844510dd 0xfa4bdc4390de9 0xd6402b498184da) (w 0x227c4c9c45b01ae 0x264c22e4995877e 0x26660b882469327 0x24242e5855b1049))))) (q (q (q (q (w 0x154c0fa857a933f 0x22fe25188be9343 0x20924d1c2c30ba1 0xc824d2c5690ad6) (w 0x13cc01943938726 0x9a412149a789ea 0x3400b49a983f6 0x4b24d6c00f0016)) (q (w 0x9a432149bb81ee 0x7240fc49d583f6 0x1a224ebc57d0aee 0x10321e3c3c9078e) (w 0x321e4c0b70792 0x27661d1811d03da 0x277e005800f0d11 0x14224f1c31d0a19))) (q (q (w 0xa6416c49e78dee 0x30e16580c293d3 0x26944d389e30065 0x30e06182491176) (w 0x14ba4d2c31d006d 0x15a44a949a786be 0x1f4618887d092a7 0x24761f6891d014d)) (q (w 0x22824f1c16d0491 0x5e445d48a1886e 0x1b7a45dc2070016 0x5e412480c30806) (w 0x8144d2850c8187 0x22ec0bc80c30b12 0x1c8a061c4bb0972 0x12e428347238a3a)))) (q (q (q (w 0x13d427986b4934b 0x269625d89a48d6b 0x27ae2c085890459 0xfd24f6c55f0ba1) (w 0x23324f7c48d0836 0x154c41248cd82a2 0x20ec10949f18aa2 0xfbc1f38091081e)) (q (w 0x17fc45384609077 0x344ef49f7877e 0x1b3e1e586ce93bf 0xb4a4fcc48111fd) (w 0x1a3c4514a0783d2 0x14c429f82d51147 0xd641c54a0d83fa 0xb411a4a0f80ae))) (q (q (w 0x1e544b88782805b 0x1c2c20e878692e3 0x1e423c3c97112de 0x1f0a2fac7b50bea) (w 0x25c62d3896f8b52 0x1e7a2fac5f50f3d 0x284e3da87910822 0x1eca50cc4f50b19)) (q (w 0x286e3e4879d0926 0x8a250ec7d50f75 0x164c1144a2184de 0x28962d787c09447) (w 0x26bc3964a278b4e 0x10643d849af8f8a 0x1f363e6877d0f36 0x32514c0f101c1)))))) (q (q (q (q (q (w 0x117a515c2cb0592 0x1f22516c11d022a 0x7942984a2f944e 0x16cc3b64a3183da) (w 0x25c45174a339276 0xb14163800c92e3 0x28d60d48144945f 0xc8251bc20903d2)) (q (w 0x96c3964a3987fe 0x1ef251dc76d0e8a 0x28fe3c08a3d8a22 0x29061e583cd00c5) (w 0x25343b685b70f81 0x20e0418a289487 0x28a61e583cd00c9 0x1d5a522c4b508b6))) (q (q (w 0x1e52523c25f049a 0x21c05e44238846 0x292e16f83209493 0xda218cc319006d) (w 0x2936257800f0016 0x192527c1fb0459 0xb32170c8a705c2 0x8044754a5180d6)) (q (w 0x1b361e686cc91d7 0x116a529c00b0736 0x117252ac10b05c2 0x295e08a8061079a) (w 0x8ba526c3c51499 0x4540704a598d1e 0x229c2314a5b81ea 0x118a52ec069022a)))) (q (q (q (w 0x106c3ce4a5b94b6 0x1054386441b8f66 0x22c4231442d885a 0x297e1348a4e8e1b) (w 0x1c6a530c47d00ad 0x1ed43c887470bce 0x29964c1876e94c7 0xf2c009835f14b5)) (q (w 0x299e2d6876a94b7 0x249a52cc1fd14b1 0x1fcc3ac49278962 0x17223f9c79d0e8a) (w 0x249e25889271022 0x20944f8835d0a65 0x297608e8a5c93e3 0xe22534c1a70a69))) (q (q (w 0x55a1c4c2bf0406 0x2c0704a6b8022 0x29be159876c94db 0x274c17d837d08b5) (w 0x217e21a885e94e3 0x29ce3be851f0e55 0x2c2dd85070491 0x29d60bc82488b77)) (q (w 0x8ba53bc1170105 0x26140304a798106 0x116c53b846094f7 0x36c53d805694ef) (w 0x6ac29840db81a2 0xae43a44a7b89f2 0x29fe1ce88a694fb 0x288a37ac49d0de9))))) (q (q (q (q (w 0x29fc22d4a2382aa 0x29241244a818ba2 0x1eea2ddc5bb02da 0x6842984a498a1e) (w 0x53c0a24a838ace 0x1d1445b8718950b 0x143c31948b78f1e 0x14bc0f38534950f)) (q (w 0x2a2e23787ac9513 0xc2a546c0810065 0xd9a547c165015e 0x1bba36fc6710dbe) (w 0x22943a946ef80e6 0x2a0c02b4a918e96 0x117c06880569527 0x244a0d2c52b034a))) (q (q (w 0x2354389442d885a 0x9cc0c849138f2e 0x127c22d41918056 0xd740494a9586ba) (w 0x2a5e08684ea8127 0x16ce2d985a70ed9 0x2a5e2518a9708bd 0x2a6608d811308bd)) (q (w 0x1db43b2846f0ebd 0x26464c8876e9537 0x1eea13fc5d504fd 0x1e0a3c4c7891516) (w 0x104e20987730846 0x293c2c6813b0d91 0x20a211c1fb04d6 0x29dc4fb88a700d2)))) (q (q (q (w 0x1ac4a04773877e 0x2a2e54c80bc9283 0x117a51aca350019 0x1ca254cc0dd0946) (w 0xa2a54ec7bf0a3a 0x5d40064a9f835e 0x28d610484f5146a 0x2a861cf83a30a19)) (q (w 0x15a551c0dd0515 0x116c22e837101ae 0x2a9e0b381ee954b 0x82c06f83d714a5) (w 0x82454f4aa9896e 0x162422c88f6953f 0x2aae1b4843a91ef 0x3a556c5d31211))) (q (q (w 0xf2c4dc80931512 0x1df428887b88127 0x2ac60b681ee955f 0x912559c0ad0471) (w 0x3cc53c427784ee 0x1dec28f872894f3 0x1d44237874c8e53 0x1dfc28f872c8ef7)) (q (w 0x2ade0fe858c956b 0x2ae624f84a3001d 0xa2a54bc5d9152d 0x16320d1c2090346) (w 0x16b43b24abb83f6 0xdc019840a957b 0xace15989908817 0x118a3dbc5a90f6d))))))) (q (q (q (q (q (q (w 0x2afe1e5800f01ba 0x6ca560c1cb0559 0x1a3c42a828903ca 0x2202561c46306e6) (w 0xd6c007488180aa 0x2b1e1ad8064958b 0xf9a564c9fb1295 0x20940714acb889a)) (q (w 0x154c3b840e3801e 0x2b3e02f840c959b 0x2982568ca311599 0x80c3454a6188f6) (w 0x2b4e2c5828a8d17 0x2c4d6841f0d01 0x24a220fc00d001e 0xc1424ad58016))) (q (q (w 0xe2c289fb0b0a 0x298407f83730911 0x27ec14284631296 0x15a56bc0df0216) (w 0x117422d80d706aa 0x2b0c08543558796 0xfba561c1fd01be 0x82c0ea4ad99296)) (q (w 0x7bc06e800c83ab 0x3256dc2090516 0x201a56ec2c1057e 0x145c4874adf896a) (w 0x291228bc6331252 0xb1c28b4929958e 0x35c1564517858a 0x2b861b186cc958f)))) (q (q (q (w 0xb1c162800b0a2d 0x2b8e4a5889e8a2f 0x117c2c585270511 0x29456c4ae59326) (w 0x252c4e84ad9877e 0x3d423149d195c6 0x1a425182e895cf 0x2bae051898a95d3)) (q (w 0x262a341c4790d05 0x3bc0964aed9362 0x6fc02d40ef821a 0x4361ac838280b7) (w 0x14fc1ac847b0705 0x2bbe0d38056837f 0x2bba360c4f70d81 0x2bbe142828301ae))) (q (q (w 0xe0a578c00b121d 0xd641da82f908fe 0x1a3c57743838a7e 0x252c4ca4aef83fa) (w 0x1f4c01e8122932b 0x48e02185e10c6e 0x124231bc20b15ad 0x2a248c4f90412)) (q (w 0x213414584b3035a 0xf1406f820b15ae 0x1a7c27b89a695e7 0x27ec57149a78922) (w 0x5540e84af581ba 0x2bde15181f7034e 0x15a0dfc3b7037d 0x118a451c1fd1146))))) (q (q (q (q (w 0x3f41134af981ae 0x2a113c0570d1e 0x1d061058ad70e82 0x1ac635b846f0d61) (w 0xd6456bc0fd00ad 0x1a561ac869495f7 0x2bf627b835f0d7d 0x29ea57fc5530019)) (q (w 0x13e4012800d0aa6 0x2c06032836294f7 0xa8c0aa81fd0451 0x150457b4b038b26) (w 0x2c162c98aca95ef 0xb541af894b1415 0xefc4d3869f0a82 0x154c4b349a78922))) (q (q (w 0x3c4f9496785aa 0x282e0cf828293e7 0x35c583c1e50509 0xa22584c5851156) (w 0x14fc34a4b0b8412 0x2b462c08ad08d2b 0x2c3638385ad0e31 0x8da587c1af0289)) (q (w 0x193423b425184a2 0x1afc4ca40438086 0x193612f873e88ef 0x7a588c0df00c9) (w 0xa443b0401f812a 0x1ada589c7950f3a 0xb1c517800f0016 0x18962d68624962b)))) (q (q (q (w 0x1e7458bc5ad0ec1 0x1b061e586c09633 0x1aaa58dc4b10b91 0x14456c46258c4a) (w 0x16241454ad98b26 0x14b40ea4b1d8a62 0x24a296c58701be 0x1892049c4f706be)) (q (w 0x243a312c00b001e 0x18a487c00b0a3a 0x1a58fc2c50922 0x1c543aa8b218252) (w 0x3c3174b238f5e 0x2c8c3cc462f94da 0x1e7459087188f33 0x252a591c7b30eb2))) (q (q (w 0x262c364822d02a6 0x11545644b258b26 0xb0c4cf89229593 0x1e3c20a879c9247) (w 0x248e1018922933f 0xfb2575c59315d5 0x153c2e44b27889a 0x2cae16a80249653)) (q (w 0x1f7223bc35d08ed 0x2b9e1ae8b2b15ce 0x2aa4596c20b1591 0x23ec2ae82c5134e) (w 0x262c08a8082934f 0xdcc2314aa9913e 0x18de1e68636965f 0x1d12598c2c700c2)))))) (q (q (q (q (q (w 0x27fe3c7879d13fe 0xaaa402c3591009 0x1afa0e0c1830382 0xe844854b3386ba) (w 0x298445f845a9217 0xe741768064966b 0x38423143a18742 0xd6e034801306b6)) (q (w 0x1c1a528c06914a1 0x1d943a487611642 0x2ce61ce8362966f 0x256057809513f9) (w 0x118a00fc09b003d 0xa7a04dc45b0c9e 0x18cc006800b001e 0x13c27b8a8c853f))) (q (q (w 0x13040fd84230b1a 0x8ba027c26b0b22 0x1e02211c1c5038e 0xf9a327c79105e6) (w 0x27f61df84790886 0x18403280630c5d 0x1e7c274871a9677 0x27fc38c44e98f22)) (q (w 0x1d76288875c93ff 0x1cba33bc6770095 0x118a59ec7810a3e 0x2ce600983cd1672) (w 0x2cfe3b385ad0f75 0x29925a0c5ad0f1d 0x18ec3834b439466 0x2d1e35c877e968b)))) (q (q (q (w 0x1e7450d863b0e31 0x2d264fa87b28c77 0x1bfe3e48a6f0dfd 0x1c6a537cb410ebd) (w 0x16b43a24b418646 0x1c6c19187469697 0x28cc3e44b4d8f92 0x2d3e2d387b49467)) (q (w 0x2d465a188791485 0x45408c8acf08c5 0x38e1e2843f01c6 0x1d2a567c5a70f21) (w 0x15042b64b538a22 0x19c39b857f0afa 0x3e4530812d00d2 0x17641dc84ed09ca))) (q (q (w 0x3e4087812c8e6f 0x13961dc84ed09ca 0x20d2457c255115d 0x10f420388c10baa) (w 0x1cdc2d24835878a 0x139239bc5d9088e 0x216c45744e58bb2 0x1742148c29116ab)) (q (w 0x93c3f64a5194a2 0xdb402140998132 0x93e5a087b48087 0x173456f855d01c5) (w 0x246c3c140e38b92 0x270c42d866886db 0x15fc1cb83ba8fdb 0x244e48987529237))))) (q (q (q (q (w 0x233e20388cf0819 0x18ba225c1490895 0x143c3de49c38596 0xaec2a485c09683) (w 0x125409284ca8577 0x260e78008892b 0x28e24b2c58f12c9 0x163c4fe4a39873e)) (q (w 0x23ae2c988ea93fb 0xaca41ac49d1069 0x13e4267427984f2 0xf861dc83e08567) (w 0x4d2267c3bf11f9 0x164451041358832 0x231e27a88c691fb 0x42a510ca5b0d9d))) (q (q (w 0x10d437a4a5394a6 0x296e2b38b1e8deb 0x199a4b3c05112cd 0x47452b4667883a) (w 0x1dce1f1877294af 0x17aa573c4b515cd 0x12e4378447188e2 0x149e293868c8bd7)) (q (w 0x2622061c56b0185 0x37c3a0468d84ba 0x1ab603986ac8de3 0x6a039c0730245) (w 0x2bc016401b84ba 0x2342016c2370162 0x79429b8a3106ea 0x48e32d850d0ce2)))) (q (q (q (w 0x13c425585cb023a 0x157c2ea85c90942 0x172425d812284bb 0x2c6c27881d910d2) (w 0xb2406141238abe 0x7662598a4c8187 0x1f1200ec01d0d59 0x2d44356c76b0b5a)) (q (w 0x1d942458b448e83 0x16b43b0875f1536 0x23b24c4c78f10d3 0x1f5c147868d0aba) (w 0x12dc25a87b30e32 0x1d0443489890ba6 0x23b437f87b291db 0x1db43a0898910d2))) (q (q (w 0x1ada37fc74110d2 0x343404869801a 0x172a340c00b001e 0x21a2476c5d30aba) (w 0x1d6a434c00b001e 0x1f5a4c4c71b11aa 0x29364f985f90646 0x24362be890d0af1)) (q (w 0x260a58dc1f50af1 0x1d0437f8b1f8942 0x2d142d9876e968b 0x1bfe3a086ff0942) (w 0x58c18547418d5a 0xcac2f883f502c7 0x13a185c7df0ca2 0x2b449a49a99352)))))))))) (q (q (q (q (w 0x1cb43ac871902c2 0x168412585ad0f3a 0x23b20b0c5d30f0e 0x141c4114b458592) (w 0x22640b08b45104a 0x12d4245813f1696 0x260c2e98b51096e 0x236c38341618e82)) (q (w 0x10445a8848b1536 0x1d243b0875f0eca 0x12dc5a288de8e83 0x1d043b6893b096a) (w 0x58659f8b5102c2 0x299a00ec3870039 0x19f4003438782c2 0x1d060948255115e))) (q (q (w 0x5860b083870f89 0x66c0cb81dd02fd 0x65e58f8b5082ff 0xee42d286870d2d) (w 0x1d9c3ae85d9088e 0x65c3998b51093e 0x2c0078958832f 0x173443c8a2f058e)) (q (w 0x21a21c3c5d3155a 0xe1c25b875d949a 0x2ab42e982a115be 0x293609f859702c2) (w 0x182567cacf0f1d 0x6ca58fc35f035e 0x2d2e58f8363002a 0x122414480fd0de2)))) (q (q (q (w 0x118c1b9892f1102 0x2d5e03380dd08ba 0x11bc14c824d09d1 0x1e443da87c90eb6) (w 0x1f5a274ca4d027e 0x24bc5844b598b4e 0x2b442a082d51326 0x2d644b88b098b06)) (q (w 0x2d5c52684e916b7 0x165c0b085830b0a 0xc2dd8a0089d3 0x2d5c3de89df057e) (w 0x13a45ad85830b0a 0x160c2cb816116ae 0x2d2a274ca4d0b0a 0xab402980fb011e))) (q (w 0x24bc14589fb08c2 0x121408b811b023a 0x58427484c31282 0x29342c285830b2e) (w 0x9d3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9039904515644231999642),(2,1062978720179380399),(3,693273021577830176428665282580),(4,15906611389),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,963876983758012502),(12,1441184869865873447),(13,3791545958151199994354807991994546026184835076),(14,479133691420904558971232682121100255395861),(15,25692219556204164505796614),(16,1058452575932792953),(17,11363464596172608692259),(18,1062978719844098255),(19,29319919505387871351005209),(20,106663500726279),(21,1638537),(22,51509674140279809521464314950674677764),(24,106663500726409),(25,106663500767378),(26,106663836401810),(27,109414427410578),(30,1513254010252525640),(31,1376393),(32,12080996517),(33,2515256503451195956328201246081028),(34,1148538315932745878),(35,11806776448033281712153),(36,8781713157805590405283),(37,1711436585126035509),(38,14362566807),(39,75264303276668684913254568),(43,13691617436),(44,14351918195407746891782),(45,11476992165),(46,29233467167559359482978311187072986274094100037636),(47,126457461932231),(48,106663500832914),(49,106664373272722),(50,113812473921682),(54,1148547112294277310),(55,94569275646117),(56,106663500726277),(57,32154117735382785988146064872088966711526622806020),(58,1153058410180813001),(59,1035927981867253927),(60,103372529486927115701723158),(61,9003029041897000100023),(62,1396185707164639270),(65,102265185853589),(69,1099006967375159443),(70,8707827083075684679856),(73,1062978719441445059),(74,215427258796989490610053750803),(75,12618009845614873600022),(76,26297272802366881110859801),(77,8191340772507713486999),(78,10182836931263069331474),(79,10182981046451145187346),(83,98966516703378),(85,12618144951954359705625),(93,100066162565266),(94,117658348609682),(95,117659959222418),(96,117659959279767),(97,9408879931715770310831),(109,589330793994154389098380648603),(113,633902378322629632040380342487),(114,102770500979814154577051677),(115,1531272257522507853),(116,544982288182976537),(117,12986944728738331598869),(118,37222887121666748456596196141531373661),(119,1319067),(121,851282594758877330),(133,999920078253678739),(134,71335294317890093301997764),(145,1153061708111864023),(150,10805821596),(151,15033704606),(152,15033704604),(154,12618036870511374032969),(156,102266259726501),(159,16712114228),(164,69288544821676163459494435249046290438),(165,1387141674337476649),(166,4612231002364569886765),(171,94569275629730),(172,98967322140834),(173,98967590576290),(174,98967590600869),(176,69521499755592179791642744),(177,17115575191170419564783211159427874820),(189,819750800968704162),(190,41376886793488085464959554867162308762),(191,69520023849408354581758088),(193,8781708649255677542556),(200,614078712491954935340270403748),(203,75264118786714899563626548),(209,855786745148760218),(210,4848077794194713902457427101769887),(213,1058459173606678686),(216,71939794188730202729169068),(219,11807303349947962138669),(220,1441182670104338464),(223,1058469622188712132),(224,8781708649255677673628),(234,986391685037899923),(236,8228234263954539790498),(252,97318457409704),(262,106390158035981836896362576),(267,102266125508775),(275,66800678647564632935727268),(280,8781708652003919814830),(285,873800593164091483),(286,8523413684433666367667),(289,7010591510958326538409),(295,9371954865038605066293),(296,11437526295343385714710),(301,169328750534697),(302,1148554809949610209),(305,12215189561),(306,98967321780281),(315,74960411403112718263451798),(316,139650191056955),(318,8191345281054270775475),(319,1148554809278423230),(328,309514329482483447923978199065),(329,11363757331797856657428),(333,9187446939738250322099),(334,130305551278274),(335,1035941177416073374),(336,140204444655740),(339,12685099188),(340,14228742341),(345,1071985916481134748),(349,1720444883556876335),(350,1121500773102297254),(359,139650796044470),(360,1121514519010992287),(362,15906726044),(368,1053953926456688786),(369,1035952723227951303),(371,15237402452140289875993),(372,70730351792736862132076698),(375,254426609642326730393683722865885989214686525366779908),(376,71939757254703061325463722),(378,8375794705192021311634),(381,112163609419970),(382,116561655931074),(383,116561924366530),(384,116561924391109),(386,1441184320042999840),(389,4605244095451959123312262802497947618827698180),(390,15906717853),(396,968387732694122642),(400,963883583378350274),(401,563003285439946777),(402,1035945575865442498),(405,1396163716932083743),(418,65289853509026811628535944),(426,8191345281054673428652),(429,67103463608385938268831900),(435,8781690634857503539346),(436,7969961829224152318098),(438,963886874127425559),(445,140753461944496),(447,71939757254721205549359317),(449,1058466323251175625),(451,9408960995958703218813),(452,579413671530262612657850040474),(453,1071985919098699932),(455,126941269766614630185648198),(457,963885232645791938),(459,140753327743152),(464,72241656596165144261968018),(469,106390084249006641569701961),(470,129208120066218),(477,1008921229322191048),(483,1144032517013389438),(484,999917328065290387),(490,106663500726363),(491,9408897926320587399322),(496,1121520015763882180),(504,140754603008063),(509,107214464581781),(517,8191327264457073377426),(521,1008923978503880793),(525,1008923972597653593),(527,64685132308756622771953753),(529,9002826357371229806740),(532,1531290399934160969),(533,67103316034428399917449362),(534,117661972242521),(541,76775054691294352141205650),(544,1148520721666203814),(549,69288544881100005539111409786273529862),(568,3579091736499086336029),(571,589330491430671611160809824443),(577,123709890928812),(578,1004406083547447455),(579,1144045709810909342),(584,1071985916682657955),(586,12986944727638820446239),(587,1144037465285902431),(588,38388006850642804201660441),(589,1099002568590778546),(594,8302039254095380144290),(595,7969948313477736579208),(596,1153058410180911305),(606,1144037465621479638),(608,1099007515789009059),(615,986405430141468826),(617,9187577550726460317912),(626,9187491980683802910871),(628,5050926651450015527489745932894388),(643,113261375971486),(651,77078171621434346637320360),(659,586854611093760847591622697115),(662,71032767724088454567911571),(669,8670825501388973662362),(670,208915598639149),(729,1523839),(730,14631256171),(733,529900603504439915668638515355),(734,1099002568322490546),(735,1153058410180567209),(737,8043757814362546061384),(750,103915929641106),(751,1071983718196175017),(752,14499483139698522718212),(753,14794631044877875544068),(754,1387177408398270500),(755,3579091739247865405465),(756,544988887534764057),(757,77077249216667869783638070),(758,3547457),(759,1040453574143418569),(760,1396149973036736550),(761,14315015698961427202052),(762,841876001768709347782824009796),(763,14610163604140780027908),(764,113261375897624),(765,14942204997467551956996),(766,3252501),(767,990912328840634522),(768,15033917536),(769,542282120255365823015448395923),(770,14315051718962084749330),(771,106663500726289),(774,3449113),(775,3514649),(776,1058472919515455634),(778,3416373),(779,3449141),(781,3514721),(783,3449143),(785,3547447),(786,927843789497974942),(787,968378385838825619),(791,38884422113922013366774196199052525724),(792,11437819095294492999718),(793,1035941175671111782),(795,999919526551707795),(797,628941247698636562116509343797),(798,3449173),(799,12544348970109601751060),(800,8523364153085176234130),(801,8523251547150365376681),(802,3121495),(803,3449175),(804,2810167),(806,1035926878462722105),(807,1144030867007455301),(808,3383639),(809,12654903335411828588576),(812,544983387828838425),(813,113262516822174),(814,106663500726296),(816,927841590474686518),(819,572010484828921881),(820,11437373172956055117849),(823,117661166788694),(824,8781690634858308944030),(825,3416445),(826,1071983720075223209),(827,1891580570220855349),(828,8781690634857973399710),(829,3383679),(830,2547993),(832,927851486079336520),(833,9445746397715938058441),(834,15436415097),(835,136901614280841),(836,1144020968852832382),(837,106665178718262),(838,3579051190356866932761),(839,112162871140533),(840,9002929945110931480740),(842,1058466322714157219),(843,69521204585165703364550792),(844,127008827916394),(845,15772475463),(847,1116999371088609400),(848,12215083159),(849,130307363242181),(850,1693419986183954488),(851,124808261599429),(853,106663500726396),(854,16644522104),(855,1148521271623344298),(856,67707668191693884584075357),(857,1099002567986733239),(858,1040456320707346486),(859,954869784503271508),(860,3800452668132514504777),(861,8523395679381676802206),(862,1040449724510290088),(863,1071985919098699949),(864,1058466322244468931),(865,40546220789884548788120949068599459994),(867,103915124465826),(868,73751264213560905136619668),(869,959367887847751827),(870,990912328102273171),(871,1058467972988494019),(873,1148547113099509926),(875,136354475982937),(876,124259109609619),(877,9002857887516692086932),(878,927840490963058740),(879,589329282504779927391449628818),(881,127008761045161),(882,73752444958323253143847060),(883,103915929829525),(884,75263528319747961593839765),(886,981897980142665818),(887,1585390220445679633),(888,549711573879893098299791671443),(889,8191327264458147291295),(890,1013430327111753926),(891,131405465313438),(893,69823804871354847736512678),(895,75263712908801831882129461),(896,130857387475139),(902,549711573879875083351862001820),(911,1544765462204956694),(912,102265856663610),(913,13423149177),(915,131407411396755),(916,128656283598954),(922,134702993670196),(923,628948804075759896197921947849),(928,29319698144457337233154068),(942,8265096221404257566773),(952,9039976582034362949807),(953,8634062631925674623125),(955,1896066026564132932),(957,8265096208206829166646),(963,123159665344601),(964,1035951073825439837),(966,1117015867253227609),(972,5679654112668595201270076825600020),(987,128658296512614),(997,100067638714425),(998,1117015867253129305),(999,819747499278802998),(1000,8523301092793580413097),(1001,14462598659850004201478),(1002,11275305063),(1003,113261375897724),(1004,68312389428000567644946627),(1005,604183051228544081255485161618),(1006,9408897944465281007823),(1007,3383607),(1008,8265141264549907415237),(1009,9039904513996642443465),(1010,1062978719374139562),(1011,13422788711),(1012,15033426016),(1013,6288106579833246423264789705187365),(1014,29319661138379199130017817),(1015,67707741978670179422249049),(1016,140754603008222),(1017,11437945196087818027070),(1018,1153061708111470767),(1019,1148548761293119647),(1020,11437373172956122243097),(1021,140754603040958),(1022,1099007517198532786),(1023,1008926177526521949),(1024,1116992775226073140),(1025,544759813722670512407171031194),(1026,8781708649257825427661),(1027,140754602934479),(1028,7010609527555657932954),(1029,15705309280),(1030,15772475590),(1031,140204444598494),(1032,131404995747998),(1033,1121520566123536562),(1034,1148549312122773662),(1035,1071985917487964323),(1036,15503581347),(1037,1121518367436087446),(1038,14630748219),(1039,136905574064344),(1040,136905574064343),(1041,1121496924677259414),(1042,113261375897751),(1043,968391031363518614),(1044,1040449725718405270),(1045,14630748267),(1046,1153058410180911317),(1047,11806479210457808166937),(1048,136903694655657),(1049,3416405),(1050,1148554809278423255),(1051,1040432131384615062),(1052,228706539470904),(1053,4949452701291341560526097938317365),(1054,4464526445387645911060),(1055,1013431976647631002),(1056,8670969634171383210138),(1057,4464508415594027458596),(1058,123159664599129),(1059,140754200223957),(1060,136903694672053),(1061,140754603008190),(1062,1058466323385409690),(1063,1121500773102297238),(1064,140754199961781),(1065,136903493492920),(1066,855787295844245658),(1067,1144036913717887150),(1068,3449209),(1069,2629943),(1070,3088665),(1071,1013430327111753878),(1072,2629941),(1073,102265051635863),(1074,1071983720075550921),(1075,1153061707843354831),(1076,954876382378442836),(1077,1148521271623344282),(1078,1071983720075288745),(1079,1121530462130856105),(1080,8080529691030267969683),(1081,569519823655680271254642270358),(1082,71939794188723605458084010),(1083,28413151358217949832331284),(1084,140204444573918),(1085,140203236540582),(1086,127008761372879),(1087,206716306915383),(1088,123160135106733),(1089,140751381553328),(1090,15436677288),(1091,9372067505057135509588),(1092,67103463608383188885553298),(1093,139651399532585),(1094,1053963822665654466),(1095,9408681751339450286230),(1096,1153048512159940783),(1097,121510263562434),(1098,119859250700378),(1099,1071983720075223203),(1100,140754199945385),(1101,8523224525002375504008),(1102,100067571908759),(1103,999920078253891738),(1104,8191322759759008489673),(1105,8080592741425252499626),(1106,12618036868861905264713),(1107,128656686538949),(1108,12080635956),(1109,9039890987802718191773),(1110,1071983720075485387),(1111,1396163717200535577),(1112,837767947586076827),(1113,1148544913472209071),(1114,12986944728738332016665),(1115,12544740832207866363972),(1116,1103512766093451455),(1117,69823399110542519071654035),(1118,1004406083547381919),(1119,71032693923596414051778719),(1120,9187491980683735875782),(1121,17047126068),(1122,127006882062499),(1123,1071983718196240547),(1124,70730351788226115544768659),(1125,9187302805307043135638),(1126,8523224523902394065032),(1127,75264118773201901389963414),(1128,119860459299015),(1129,1022436976006627531),(1130,12617996333166656675865),(1131,4464508430438373982230),(1132,1022439721631121555),(1133,29319919527920164950958105),(1134,126458467663945),(1135,927843789497942074),(1136,128658297348243),(1137,1785983),(1138,1071986469458731210),(1139,139652607492221),(1140,2080986),(1141,959370086870974611),(1142,140204444205231),(1143,1144020968852832381),(1144,139650997174418),(1145,17047380130),(1146,1720444884026638391),(1147,71032767728592055201939643),(1148,14631256189),(1149,9408956492909703970936),(1150,9187325324955051434148),(1151,1121517267924459668),(1152,12618036870511575359561),(1153,140204444647640),(1154,1153061706299465897),(1155,1153061708312830127),(1156,140754602647727),(1157,77077839544019371282784442),(1158,9445804945609732980912),(1159,927837192025522297),(1160,1067454278904684692),(1161,103371644043195083492409432),(1162,124522606299482950872514568),(1163,1148548761561784510),(1164,7969961829224622350486),(1165,9445795938410344022192),(1166,73752444949314404689019026),(1167,1396146674501820463),(1168,232759326963731764562383650841),(1169,9445881496906518421662),(1170,950363987597811866),(1171,77380661281220939132428446),(1172,9408830389920308936850),(1173,1062978720179642575),(1174,112712626897052),(1175,1008927826794487988),(1176,11806353090426855399449),(1177,981884780365406231),(1178,28413003779744716084789270),(1179,122609909031058),(1180,1099007515990450354),(1181,17047175293),(1182,73753219599959565679304852),(1183,103915929772194),(1184,1144037465621446831),(1185,128657491206234),(1186,15705260157),(1187,1035950524204638402),(1188,122609909285015),(1189,121510733455532),(1190,15704998013),(1191,71939757146614470708412578),(1192,1071983718733037726),(1193,1148544912465666214),(1194,127007486189734),(1195,139649252049017),(1196,1053948976305422461),(1197,8781713147908308115632),(1198,1153061707843092655),(1199,11806479189566885912624),(1200,128657222770774),(1201,8523413693230766112934),(1202,140204444393673),(1203,129206173687981),(1204,119858042708058),(1205,136354877866025),(1206,1531277205526192205),(1207,139653681234045),(1208,2081002),(1209,136354072313897),(1210,12214804537),(1211,139653412798505),(1212,1121513418693992617),(1213,1121518367436087494),(1214,128657827389637),(1215,16644014121),(1216,136901614297225),(1217,2080827),(1218,1071986469458256035),(1219,1445688469493293076),(1220,103372529342764646612533335),(1221,9003002020299101733012),(1222,1693419986855043128),(1223,27808540860932401333182484),(1224,1144016572148334655),(1225,71032583247640519694049452),(1226,8670969634171584471212),(1227,8781690634858912514120),(1228,8523224525002509721750),(1229,12544200349672429494291),(1230,12617996333166656397331),(1231,963886876812320857),(1232,1062978718635778217),(1233,1148548761762881719),(1234,1148540514955804839),(1235,631424382107334184978596978808),(1236,616565172442469870657806442671),(1237,66498779238544706291056787),(1238,963883581633183830),(1239,136354878259324),(1240,12080865429),(1241,8781690634857772146863),(1242,12986944728738331992096),(1243,1071983720075288751),(1244,990912328639266975),(1245,12684894366),(1246,11275305081),(1247,1099007515788984483),(1248,1099007515789025443),(1249,2843663553998611699679304694000453327187722396),(1250,11806488217657062891545),(1251,1099002568590680211),(1252,14647093112288856678418),(1253,75263823616291722141278388),(1254,1144037464950333535),(1255,9003002018100078518468),(1256,604181842634887472537258066092),(1257,13624737989),(1258,1040435979809628329),(1259,1153052360450621608),(1260,131406606360739),(1261,2810137),(1262,103668635911130597608833032),(1263,1144027566728003710),(1264,129208120262822),(1265,7010587004609718722710),(1266,9187518980837935972488),(1267,8818584123005728243870),(1268,11806479191216153337888),(1269,1022418282630906004),(1270,1148547113099706558),(1271,12618117935304666701894),(1272,71335294313361752112480407),(1273,1008919577906888800),(1274,15033409632),(1275,8634067138824910708890),(1276,9187464955237546303636),(1277,855786745484386458),(1278,1121520016971964612),(1279,12544749857003065540700),(1281,139653413142654),(1282,1143983580423577623),(1283,1144019320927740062),(1284,1013428676904665224),(1285,7010609527555859275949),(1286,71939757254719004244091050),(1287,8781708649257690824860),(1288,8523413684433464918178),(1289,9371954913422955495513),(1290,1387177408465379348),(1291,1396185707231764518),(1292,1099005316765728931),(1293,1144037465016729695),(1294,15436415100),(1295,1058472921193439433),(1296,8670969634170376544442),(1297,64382236699012567529791657),(1298,15704514684),(1299,1917055),(1300,120410684907682),(1301,1148531167496429731),(1302,990912328102305951),(1303,1148531167496462499),(1304,1062978719843868847),(1305,17047175292),(1306,8523323606392395554974),(1307,8338788611661627687075),(1308,1004422027338637506),(1309,1387210951892467836),(1310,139653412798537),(1311,139653413404798),(1312,120410684645538),(1313,1917114),(1314,9408830389920309264546),(1315,136351656124469),(1316,15436054649),(1317,963883583378350277),(1318,631424684707755498056655225044),(1319,9002839870919159349396),(1320,9408911456362869244086),(1321,8117553783566612283539),(1322,579423041886100376784526074018),(1323,8117553787416043864223),(1324,9002929945110730014868),(1325,9408897930169482076306),(1326,8634062630276407222431),(1327,9002835366219215044756),(1328,123709890977964),(1329,76775054641736059978498140),(1330,17047175294),(1331,136351925117048),(1332,8707921672961711890605),(1333,94569275629715),(1334,7600896323567142273179),(1335,14228602964),(1336,8191340772507579359426),(1337,136352864993400),(1338,8523251546600273993878),(1339,8117553796212875280533),(1340,604170960900400739994484039826),(1341,1062978719373877406),(1342,837769594772381754),(1343,131407344656581),(1344,631420150387336677060953809086),(1345,9408902456311715061933),(1346,68310876628332994337489059),(1347,1035941175671111801),(1348,1062978719843958959),(1349,8117553798411898249362),(1350,106663500767381),(1351,17115575191170419306506276129692844036),(1352,846820507485345285507501449270),(1353,77077728922105571733528732),(1354,8670983145520625238223),(1355,75263934296756163928735903),(1356,8302025745497400500383),(1357,1008922877246545978),(1358,136355146694762),(1359,1058450378587398298),(1360,1040455773703495846),(1361,8080529691030267969695),(1362,67103500542408131735937196),(1363,71938096822548198619160739),(1364,604181842671807983931708924090),(1365,628941248031092348738252062866),(1366,140204444180655),(1367,136354878521464),(1368,71938096854073946102120617),(1369,11437373169657520111641),(1370,13423149180),(1371,1099002567986733237),(1372,1013432526403297454),(1373,1099002567986700469),(1374,123157785583712),(1375,67103463590368790980288686),(1376,103915929772188),(1377,4746633558828370686730265003573395),(1378,986399931912011934),(1379,8080525187430774833307),(1380,67405768890801585246396594),(1381,5030641764152748960412167417954500),(1382,1103511114074251439),(1383,17047388244),(1384,1103511666849964207),(1385,950363987530563738),(1386,1117005968963780728),(1387,121509726486677),(1388,986405429537317021),(1389,4827755765672994872631162500858019),(1390,927846539149631651),(1391,140754602909903),(1392,579422437386238531228627591315),(1393,999919528095088794),(1394,4807512974987410561600737579991194),(1395,9408897947763815891151),(1396,70730462473201304254800026),(1397,8117553797861740028051),(1398,73752592550290241397096603),(1399,8670956115124821647541),(1400,927837192025522216),(1401,8670956121172135600275),(1402,67103463621887390765170847),(1403,1058448728917385385),(1404,8191340772507713495197),(1405,8670965130571285889173),(1406,1071985918628880557),(1407,1076489517383573662),(1408,8633995072433504403602),(1409,7859155249697805148329),(1410,5030592245342030360152408197726389),(1411,6936818042713390014618),(1412,4969772252421160621789119155437743),(1413,846779545692692634),(1414,1523736),(1415,71032730672951778725888163),(1416,8080606256072827879579),(1417,792349332884585975530763255833),(1418,77076843347766401886961748),(1419,117660227444822),(1420,14362820694),(1421,1153052362329677993),(1422,71939794188723605390835866),(1423,71032472490597288967921810),(1424,693275741697957409631475277844),(1425,693314129741737560032789594132),(1426,542282119738843478152698986644),(1427,5030641764152527594978033337401492),(1428,140754603040990),(1429,1058470171944542364),(1430,67405768890801585246396563),(1431,8191349784655307579546),(1432,77077212341196320501153951),(1433,8781708649257691111597),(1434,71032693937112161205977247),(1435,5679629350844461926949980553543700),(1436,72241951798120116749811859),(1437,38884422113922013292942183907135291538),(1438,139651399876734),(1439,15436562534),(1440,139653412798585),(1441,2080954),(1442,140204444147887),(1443,60450866237184183544504405),(1444,1835104),(1446,1144013269855117397),(1447,139653010137184),(1448,16711925946),(1449,109963377434678),(1450,1445703313101611033),(1451,37222887119191473136137205027379232927),(1452,113261375897727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1846902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28061ae8af91655 0x165c0b0858112e2 0x2be652684e90b06 0x298a5a5c5a70f39) (w 0x1e443da87c908de 0x18ec3c74a638916 0x118423285a70f66 0x5844b88b2b01ae)) (q (w 0xe6c2c185810b2e 0x293457c84e914c6 0xe1c3eb44e9827e 0x174c55685cd058e) (w 0x12dc3ae86dc870f 0x2ab42e98adf070e 0x8421c3c59702c2 0x18f430b85f5003e))) (q (q (w 0x11bc4c786fd0daa 0x7e3c88a130f6a 0x126a108c24f0f21 0x37457f424f89ee) (w 0x8462d382108937 0x18ec3d945f5870e 0xfd40b281628c77 0x191c4cd832b0be2)) (q (w 0xb20b1c63d0c3e 0x18e43ef830b0002 0x16431a803d01ce 0x125415d85c10a8e) (w 0x58c32b867f0992 0x93415c84110d72 0x8dc54783f48003 0x187c323832b0be2)))) (q (q (q (w 0x184c02e402d849a 0x25416c830b024a 0x14406b8ae5051a 0x15142a382b30a62) (w 0x18ac33f82bb0b82 0x4cc27c81af005a 0x11b408586cf0d56 0xae4126800108ca)) (q (w 0x104437c86d10d52 0x126c54f402d88e2 0x42c3558add0922 0x80c31d824f08ca) (w 0x286c513802d0eb2 0x1f243d987bb0f1e 0x165c0b085f50f3a 0xe1c461838709d2))) (q (q (w 0x9140be8248805b 0x1b9c047405d8406 0x256105848513f6 0x23cc4dc835f0876) (w 0x289c0008a9f08ca 0x1aa436886f90eb2 0x1f243d987bb0f1e 0x17424582110f3a)) (q (w 0x130c08b811b023a 0x5841c3802d1282 0x61c388c30b2e 0x1544127881700c9) (w 0x13dc595402d86ba 0x294c230806501ae 0x205c479863b08ca 0x1e3c513835d0aa2))))) (q (q (q (q (w 0x165c0b085f50f92 0x40358069070e 0x1dc2000c3871186 0x2c52073c2c50ace) (w 0xd7c29b4117858a 0x159c0d68a5b09ee 0x58e1af8abe8267 0x59603384b71662)) (q (w 0xf5a0bec0dd153e 0x4ce099820b01be 0x6a108c2c702f9 0x6e31e860d0c2e) (w 0x1ca185c8e1138d 0x232a039c129136a 0x12dc2e6432b8406 0x174c56f811710d2))) (q (q (w 0xb1c2e64387955a 0x2b7c2fc83d7896e 0x23d2236caad0ba6 0x6ca238c7c91436) (w 0x1a2c447449593f6 0x141c00788250cc2 0x13a623788da8937 0x8aa2a2c4b71661)) (q (w 0x118c13d835915ae 0xf340fe89930c6e 0xd6434745f581be 0x55c0e581d48c1b) (w 0x28bc0be405b80b6 0x2d620bec133001a 0xb4344806300c2 0x1d62345c24f0c77)))) (q (q (q (w 0x6b4506447188e2 0x1644345475d8aa6 0x165c0b0800103fa 0x23c4a486f08ee3) (w 0x17d2447c0df079a 0x223c11281d5090a 0x922fac1fd00d2 0x2c52982850012)) (q (w 0x2622012c0df05a6 0x19ec32884710b4e 0x1e3a238c3d30c72 0xf342c6467b8b4e) (w 0x5840fe85910ee2 0x213a3b8c0010b2e 0xaf2461c2c10166 0x27c42bd827b030a))) (q (q (w 0x7f41128009011e 0x118c1ca8a530e4e 0x230c00580df06ba 0x15ec0c288229197) (w 0x7541158525151a 0x13dc0fe85911196 0x118c1ca872704de 0x2c06f858706ba)) (q (w 0x9ec42745259186 0x27ac0048a8d0a66 0x294c1ae852511fa 0x9bc27b81fd0016) (w 0x26a2292c8c30e4e 0x164431d8525057e 0x161c2cb816103fa 0x834300452589ee)))))) (q (q (q (q (q (w 0x152402c8635007a 0x19544c486ef1226 0xe3431c88330ca2 0x11c443b83d3005e) (w 0xb9c30580ca805f 0xdb438582b904aa 0x122c01787910e9a 0xd64086846308ca)) (q (w 0xcfc01c83650a7e 0x1a440488327076a 0x17d4447844902fe 0x2bdc2c380690206) (w 0x37c13785a3081e 0x7f43b885250d16 0x165c0b080010b22 0xf65a387ba8073))) (q (q (w 0x169c3de86b90f01 0xf60c68347007a 0xfdc05580b10e09 0xbc31c86511312) (w 0xac048832707a6 0x2b3c01e817f13d6 0xebc24589470af6 0x1194449800906ca)) (q (w 0x294c5778637050a 0xe439382d30016 0x9bc2d1840f09ee 0x1dc4292868b01be) (w 0x584000859103fa 0xd6445140398b2e 0xe44a081ad08c6 0x164457b868b01be)))) (q (q (q (w 0x42cb816103fa 0x118a01cc7710b0e 0x37c2c3852d0c1a 0x18e43288912807b) (w 0xbc43b83d30612 0xd943668465159e 0x1e1c34788f70122 0x40c242811d11b2)) (q (w 0xbe01e848b03fa 0xe5400481f90af5 0x2c52989fb050a 0x1c9c01e80df05a6) (w 0xe4027868b005e 0x16440fe87710b0e 0x25042cb81610002 0x16443b8868b007a))) (q (q (w 0x42cb816103fa 0xa2434a868e805f 0x28342a8800d01ba 0x7f427c81af0eba) (w 0x104446d846c8073 0x2c3eb89f30d62 0x2b7c24584b70936 0xe1c2e98879049e)) (q (w 0x164401c802f0266 0x165c0b0800103fa 0xf62e98898805f 0x6000802f12e2) (w 0x2bc2017c02f12e1 0x2b7c1eb86330a26 0x5840178aad0ba6 0x1e7a000c0010b2e))))) (q (q (q (q (w 0x13e000802f9696 0x174c56f83d71359 0x5944d640ab955a 0x2ac02740b182fa) (w 0x62cb81610002 0x13e1ae8a2908c1 0x2ae0198035048d 0xb04426865b048d)) (q (w 0x2ac31380df016e 0x1ec136824f09f2 0x73c156407b8406 0x101402f845a8157) (w 0x7340ae40b7878a 0x40e35084628197 0xf14202840705ca 0x5761268236821b))) (q (q (w 0x59612682530e39 0x63610182bf0485 0x12bc259800d03b1 0x8360a0824883b3) (w 0x12cc20085070655 0x223422e4243895e 0xc3c350825388c6 0xf1420284070626)) (q (w 0xd960d98286867f 0xdb6411865b109d 0x1014203805f0205 0x169c3dd4103878a) (w 0x9b40c68242870f 0x766136818d03b2 0xb0432d80df0631 0x233c122816908c6)))) (q (q (q (w 0x80c1e2832b081a 0x1eea121c1d904da 0x56c0bf43198f6e 0xebe10489be871b) (w 0x28fc1c385a70fcd 0x940f281d4870f 0x2d4579820b0a5a 0xf14203810d0816)) (q (w 0x17042a38072804b 0xa5c012848b0576 0x195c33f828d052a 0x109c15c801b0d1a) (w 0x1d143ac86f90da2 0x1e3c3dd86a90e32 0xda405d89188037 0x1fa42d3801a804b))) (q (q (w 0x6041e2807b075e 0xe1c21f8831064e 0x2e441240738002 0x764121818d0fc6) (w 0x209203dc43f04da 0x2c243f1840716ae 0x22aa05cc585078a 0x29ec34682d5051a)) (q (w 0x1d6400d82b9035e 0x12cc33d85a70e32 0x4fc03d87e90172 0x20c4193818100e6) (w 0x25c40008387087e 0x1ce4188b4c8037 0x6c3c887b5087e 0x7e200dc001070e))))))) (q (q (q (q (q (q (w 0x1ee2bf857703c2 0xa2205cc2bf1599 0x169c50e410d960e 0x1eea00dc01b1406) (w 0x6c5a141818a22 0x7d40b681988037 0xdc019840c82db 0x1a0428f8af083b3)) (q (w 0x90e0348b5683cb 0x12c42e980e30b3d 0x173215dc0010036 0x90c2e980e3124e) (w 0x2d441e285850b22 0xaec000801b0962 0xaf402982ac8003 0x18458f813d15d2))) (q (q (w 0xa1453083551516 0x17414589fb0c6e 0x37403382030582 0x19c03481628037) (w 0x18dc54f806080bb 0x1d1a071c05d01ba 0x29844c942438532 0xe1e04c871a8577)) (q (w 0x9b4195865b0489 0x126436e44018406 0x21a44ef86610bf2 0x18a205c7d7135a) (w 0x42c0d4819f06aa 0x117407b8924884f 0x3de27580ef025a 0x15da236c1df0af9)))) (q (q (q (w 0x138454b8ae906ea 0x15b408f859f09ba 0x16fc31b80e3017e 0x11c606e80690bb2) (w 0x1c6224ccb530ea5 0x1e743c787450132 0x126624c85a709bb 0x1e7c3ad83870e8d)) (q (w 0xe1e14684990f22 0x295c0d2858b0512 0x15e42bf84db08ba 0x6fc15780dd0bb2) (w 0x696000805d05fa 0x161c2c58b1f0289 0x2cd40858a9914ae 0x7dc0c5818714c2))) (q (q (w 0x16fc2cf85a1034a 0x11c402e80010bb2 0xe1c57241458002 0x5142a08a610317) (w 0xabc06e85d90b7e 0x2ba20a2c00108e2 0x29820d2c3b709b6 0x13ac2bb857d0392)) (q (w 0x5142b6881f034a 0x1a406e84710222 0xa0a088c0010bb2 0x734055819500ee) (w 0x29840fb83970386 0x102c1d980f708fa 0xac2df811105a6 0x176444c80010bb2))))) (q (q (q (q (w 0x35c56040778002 0x1bdc1458283032a 0x446033806b03ce 0xa1a0a2c0ab1415) (w 0x79c08884db04fa 0x7d42ec8b1b0afe 0x109c569845c834b 0x29840048808837f)) (q (w 0x25c20d2c1a5037e 0x42ec8b1b0aa6 0x6fc16a8970837f 0xac2cf81a501ae) (w 0x69603b80010bb2 0x15c2a180d70315 0xdec0ca81cd14c2 0xabc2438a071636))) (q (q (w 0x176401585bf034a 0x1dc0fa80670002 0x69653083548317 0x59c0aa863700c6) (w 0x9bc0cc819b140e 0x1dc03381f50316 0x42ec802b0b7e 0x62e2d389de80ef)) (q (w 0x7340ad41bf8fae 0x1bdc08881950412 0x167c26a857d0afe 0x7d4251849f0bb2) (w 0x15f426a859e84fb 0x7d4015827d090e 0x1dc24f84a3037e 0x9f600085d90b7e)))) (q (q (q (w 0x66426a81eb0af9 0x7d413e826f0b4a 0x1dc24f84a3037e 0x1de00085d90056) (w 0x22120f5c7e70f75 0x128c0f2407780ee 0x1bfc0cb427d893e 0x1de000859700ee)) (q (w 0x6a0cbc20b10e1 0xae426e401b8946 0x27fc02188b685fb 0xa5c14a861d1066) (w 0x1c6417e8669082e 0x1f2437c87590e8a 0x10e3ce878f0d52 0x1c6c04cc2990131))) (q (q (w 0x1e443cf875b0e8e 0xbf60e181d4852b 0x63c20585530af9 0x121c23682d2870f) (w 0xc340558282882f 0x102c2be857f03ce 0x111c40f418f831e 0x2b1a03bc00100ee)) (q (w 0x2b6c141828b038e 0x208403b44278412 0x11ec4c940778002 0xe641a1446d80aa) (w 0x1266136818c88e3 0xbfc20083e103c9 0x6c0078825064a 0xa5205cc0010172)))))) (q (q (q (q (q (w 0xabc02182958b4e 0x131422880e30087 0x15045688a010816 0x280423680b90576) (w 0x16442c185810002 0x209420040b980ee 0x29840fb888285ff 0xc962c1845d08c6)) (q (w 0xc040fb83a10af9 0xcac23d8a6102d2 0x37c077804d09d6 0x1cdc17f83b3064a) (w 0x17642c185810932 0x221400080770036 0x150a00dc0010e6e 0x4442bc837b028a))) (q (q (w 0x7341cb414583ea 0x29842cd81f70336 0x102c1d980f709da 0x37406b80ef028a) (w 0x17642c885850006 0x3dc157829481ef 0x2e42c8802b03d6 0x6c00080770e6e)) (q (w 0x6e0008737110a 0x221405cc49905fd 0x6c24f84a301ef 0x260434b41698002) (w 0x5a422383b90b4a 0x400d849f0bb2 0x11440218acc82d3 0x5141868b1a8087)))) (q (q (q (w 0x7d42c885850222 0x2c6c0e685428223 0x281c24383b7032a 0x7d40218111082e) (w 0x1644262802b0816 0x128c24f85d900ee 0x22140b480010036 0x105c1c3818e8087)) (q (w 0xee42d2869704e2 0x128c0b48043088e 0x42ec801b093e 0x6e03b85910b0a) (w 0x176427683b301ed 0x10f405b847d025a 0x230402f846301ba 0x400d849d0b06))) (q (q (w 0x127421e810300ee 0x101c272801b0002 0x6c24e8583087a 0x2d4200dc0770002) (w 0x4fc00d86ff093a 0x6e000859700ee 0x1f5c4d680990bf1 0xabc36e81170936)) (q (w 0x18ca021c2c7058a 0x2b7c14f405f8a22 0x175413f82c7058a 0x400d84a116a2) (w 0x6c00085d50952 0x164456f804280ef 0x128413f8b5100ee 0x400d88350baa))))) (q (q (q (q (w 0x6e1ce88ac8003 0x10e28486f70a05 0x5d409e8aa312a1 0x279c36f40778a0a) (w 0x3c00680370133 0x2de31b80e3000a 0x3de0f181e70a09 0x44627984f503b1)) (q (w 0x4b6007800d03b1 0x4fe01a80370a11 0x1f620a2c1fd1025 0x24bc14341698636) (w 0xf2c0d980dd028a 0x140c01a85590dee 0x63e44080010a12 0xd9c06b8a411081))) (q (q (w 0x2dc2a682d50ce2 0xda05bc63701c6 0x117406e804305ca 0xde42bd41d988b6) (w 0x141424481dd0702 0x2afc231855901ae 0xf2c0ec818f05ca 0x18dc00080b7027e)) (q (w 0x2fc098811e816f 0xab40ecc2bd031f 0x14c07f82e883cf 0xa14145813d03ce) (w 0x342a680dd13f6 0x2dc104881900ee 0x1aaa03bc6370002 0x13cc27a86990b52)))) (q (q (q (w 0x194248897083cf 0x1dc2ab85030636 0x1de31b800103ce 0x286400680dd0005) (w 0x21f405b82091032 0x18dc03b83c50222 0x43437840778002 0x122409f80fd0416)) (q (w 0x118c497837306be 0x2de000814508ba 0x10c32d88110a09 0x1841e680b681fb) (w 0x4fa05bc0dd00ba 0x2d5a0f5c3cb079a 0x32c0024295828a 0x51414a800d146a))) (q (q (w 0x2322065c2090002 0xe644634295965e 0x158440b429f873a 0x3fc0ea42bd86ba) (w 0x3f217fc4890366 0x280205bc001016e 0x1dc4b880b71452 0xfd432485f0816f)) (q (w 0x1e7450d87590e8a 0x1e72192c5a70603 0xc942d387b30822 0x7c33b4325959e) (w 0x1d6c3e4816508de 0xc943c887b50e8e 0xa24065828d078a 0x2b740af816b0a72)))))))) (q (q (q (q (q (q (q (w 0x1414181853101ae 0x20340d782b3057a 0x1dc15780390a9a 0x7e05b82090002) (w 0xba403bc0531259 0x7c4b840b7925e 0x37c14a810a803f 0x1ac1a882fe8197)) (q (w 0x42c06584631102 0x13d427881e701be 0x7e000801f0b0e 0xc820b2c13d0a09) (w 0x14c20f3c59f088e 0x79a14ac1a70a82 0xaec0d28583078a 0x17642a6880d052a))) (q (q (w 0x696000801f12e2 0x1d1c3ad86690e35 0x3bc22f41e78f3e 0x15dc0e48a6109d6) (w 0x155c1d9801b0afa 0x7c00081a50bb2 0x6962788970803f 0x140a00fc001003e)) (q (w 0x134a0e4c39f0746 0x135c2cf42bb89a2 0x77428242bd89aa 0xd7c01b41dd83c2) (w 0x158c0d68537032e 0xbfe24a828a83c3 0x25608d811d0129 0x254203ec07d0e89)))) (q (q (q (w 0x1d620f0c0fd03c2 0x169c18083258572 0xfd4322804a8603 0xc043cf87470f92) (w 0x24bc29c84850406 0x26e4297841308ca 0x25409f835f0622 0x35c0f084a30966)) (q (w 0x14141818a0f02be 0x25c42a6880d052a 0x72424581eb028a 0x25c204ac001003e) (w 0x3406e811d153e 0x40e480951032 0x20640064095803e 0x18410582fe83c3))) (q (q (w 0xaa4366430180ce 0xaa61a583430062 0xd8c1a6868700ed 0x37c366810d12fa) (w 0xaa427f803712a2 0x13cc2c484470b46 0xaec24f84f109ea 0x7c04a8581057a)) (q (w 0x78c0cb42a98002 0xcae16982fe8577 0xde627a84f311e1 0x22421bdc001012a) (w 0xdec005819703b6 0xaf42ec849f082e 0x400f80950b02 0x1dc4978ae086f7))))) (q (q (q (q (w 0x23c11185a28703 0xaea1c3c40307fe 0xe041c3850b0cb6 0x1ac2ac8941021a) (w 0x7c1bc80df0656 0x13cc2c485870b02 0x404a84f109ea 0x5e428542bb86f6)) (q (w 0xaa413e83210ab2 0x7c24e849f0172 0xaec000809509e6 0x9f6004857a8173) (w 0x22040b881f90712 0x37c529850b05fe 0x10ec1cf83950746 0x22ea154c4c31282))) (q (q (w 0x12bc1bc800b057e 0x13cc2c4801f0552 0x404a84f109ea 0xc0205cc0b90576) (w 0x13c405c80dd023a 0x7c04a84f309ea 0xc6c281401f8002 0xb1445940958ad2)) (q (w 0x18c18887008173 0x15544a842a98ad6 0x174c5568adf0577 0xd92195c01f0002) (w 0x7f422e80b71102 0x1a42a282ff0796 0x37416384b700ce 0x4f415281d885ff)))) (q (q (q (w 0xa1414583c5016e 0x18dc17f82091432 0x3744f6827f0006 0xcac03484b7058e) (w 0x14da001c001003e 0xb9402141d98ac6 0x1bec321427f8036 0x10a195c17104da)) (q (w 0x158c33a43658642 0xdee100881286f3 0xa1a1c3c4b510cd 0x229c22d43898bba) (w 0xefc23c89fd0942 0x1d9c3a08752872f 0xe8638987ad0f2e 0x23b41f0c1df1219))) (q (q (w 0xffe1cb89650aba 0x203c2e584b70599 0x100e4b288848803 0x4c00a82eb0fb5) (w 0x171c08a846304a6 0xac4148440b859a 0x1f5c4d6866111be 0x173425b85f913e6)) (q (w 0xf42d0824b0816 0x163c1df84010806 0x27a21cbc3ff072e 0x1f5a200c23710b6) (w 0x1046006840b92b2 0xe5c1eb800f0016 0xf5c24d439787fe 0xffc1cb82331486)))))) (q (q (q (q (q (w 0x9bc5814397908e 0xe5e56f839687ff 0x104e4e986a30a6d 0x105e09480ad0801) (w 0x26b44f986dd0cc2 0x92c0fa85f90fae 0xf42df85a1121a 0x12dc25082af0806)) (q (w 0x211c2a788790b96 0xe5c2c78adf12ca 0x1b045758062872f 0x1d143f6879c8807) (w 0x1db43d987590e32 0x1d62c7807488db 0x20c223dcb55105d 0xac4200447d888a))) (q (q (w 0xfaa158c0ad0252 0x1cca244c3bf14ee 0x1d843a48707082e 0x2c00780308923) (w 0x118c27b8b10892b 0x12d42b2835d08ee 0xb7c5384499877e 0x12d425b800e893b)) (q (w 0x12a61df89d0893f 0xe5a268c2c90ba1 0xa7c58043978ba6 0x286214fc889158a) (w 0x174c2d044d3840a 0x257226dc58f09ab 0x2b2431b44dd8592 0x13861df83e7123a)))) (q (q (q (w 0xe1c1eb84dd0935 0xb0c10184e10b3a 0x9ac11983970b1e 0x139659c880e89c3) (w 0x2c27fc2c914e9 0x20427284b5096e 0x247423f89b1040e 0x163c1cb83e707da)) (q (w 0x1444e144e5877e 0xefc25485cd00aa 0xe5c26e83870b1e 0x12a425b81e48953) (w 0x13942ce838709ba 0x9ac136839709c2 0x1b34031849a83cb 0x29c423f84b5096e))) (q (q (w 0x8cc35984f30d4e 0xefc2c7839709a6 0x8f42c644a993a6 0x8f624e8a7109e6) (w 0x1a9c24f856b1365 0x167426e44e185f6 0x11fc267848914da 0x12dc52584e100a6)) (q (w 0x274c254823d096a 0xe5c2c783bf03ca 0x2d144a741e589b6 0x271c359836706be) (w 0x794278855f0ffa 0xe5c2c783bf09a6 0xb1c06e818e83cb 0x42c1ee808e847b))))) (q (q (q (q (w 0x82c06f8b310182 0x2862060c3bf0026 0x155440744a98412 0x28e226ec39709b7) (w 0xaea270c50b09e6 0x137425a84b7155a 0x13cc19044dd872e 0x14962b48a5089cb)) (q (w 0x1c02296c3210a05 0x94c231854585ca 0x25422a3c5d1022a 0x49c16c4549920e) (w 0x7a427080fc824f 0x17242e584b7059a 0x174c2aa8903070e 0x7941cb858f09ba))) (q (q (w 0x13cc04a8abe83cb 0x12d425b8364870f 0xd9c24f816286cb 0xebc099820b0932) (w 0xefc3fe855f09e2 0xda20b1c3970b1e 0xefc25481630196 0xc7418f84390b1e)) (q (w 0x58e1cb84b112f6 0xd8c129805310c5 0xb4407e44dd8136 0x58c26e84f113da) (w 0x206c4bd831f063a 0xe5c1df81e50962 0xefc565416392ca 0xeec13e828683cb)))) (q (q (q (w 0x11fc22a819f03e6 0x16a43e2427d9296 0xeec2bd43978f7e 0xa0c06b80ab00ee) (w 0x161407b81dd0516 0x9f458281e50b02 0x15542a489510b8a 0xefc25a84b70942)) (q (w 0x13d449441e582c6 0x2bd424d427d8036 0x268c16182030ad2 0x252270c0b90466) (w 0x73c17e409589e6 0x142c0bd81f70af6 0x37c23183910732 0x1c8c53942fd80ca))) (q (q (w 0x13d4282816b0723 0x25441df894b05fa 0x116c085827c8a93 0x254404a85490ac7) (w 0x13842aa85d1058e 0x58c1df81e50172 0x29c44e98386812b 0x37c26741e58172)) (q (w 0x254438086a700c6 0x78452585550086 0x274c0f284b5096e 0x18a021c3bf012a) (w 0x3a04ac2c5165a 0x19c20b4c4f302d2 0x142a0f0c4b5096e 0x15ac0b7850509ca))))))) (q (q (q (q (q (q (w 0xe1e2d6872083cb 0x139630a894d1475 0x29dc16f844d07d1 0xefc279827f0e02) (w 0xe460f2839084ff 0x58c25b84b512a2 0x28c593444d8aaa 0x22bc3ac45498b26)) (q (w 0x160407e456d8f3a 0xefc22e8aa9022a 0x13cc27a80608aff 0x15fc2c0801a8b07) (w 0x15fe1df845b1552 0x15fc2cdc5550ba1 0x10c1df845b13a6 0x14940f245a5889a))) (q (q (w 0x160459345c1859a 0x45404185c110da 0x10c0b183bf08c6 0x142a041c44d0ba2) (w 0xb240b889510732 0x151a2e0c5d10b82 0x1704041454780d2 0xefc22685470086)) (q (w 0x7a4190850a8107 0x17062e882cd0a4a 0x29cc27282651071 0x170427980fc84cb) (w 0x25422e0c5d10a4a 0x15242e082c9053e 0x17442a3808304ca 0x1f342268043077e)))) (q (q (q (w 0x15542d2847f02c6 0x29c42aa87008107 0x11341df8083093a 0x12764ba85988107) (w 0x274c2bf85d70b99 0xefc041847908b6 0xd92041c44d0086 0x58c25b837f04fe)) (q (w 0x20c2af84f10086 0x2884573852c84ff 0x10c1df827f13da 0x10e041855f09e2) (w 0x454190865b0da5 0x20fc3ee86cf13da 0x20c02184790942 0x28bc48b4043877e))) (q (q (w 0xc7440a803709ba 0x1bd40438113063e 0x12c41df885f107e 0x2b8c00882fc8107) (w 0x103435d86a10176 0x13843fb8951063e 0x155425883bf0172 0x274c2bf40878086)) (q (w 0x245c25883bf08b6 0x44e04380430aaa 0x22c420383db0b79 0x143418e825309ba) (w 0x196c24084b1077e 0xf2414f427f922e 0x12c4035831f0a4a 0x6442078264853f))))) (q (q (q (q (w 0x7340e7840711d6 0x13cc088857b09ba 0xeec13f82c903be 0xefc14f89510cb6) (w 0x11fc4a5808302c6 0x21c2aa89170226 0x15542a380430962 0x20e02184b1077e)) (q (w 0x2e423b87f712a1 0x21e2af84f10962 0x15ea088c57f13d9 0xeec2988113837a) (w 0x12044a5847f05aa 0x28842af8a710222 0x175c25889ed010e 0x48c27883bf15ce))) (q (q (w 0x20ea021c0430106 0xa0a041c28f04be 0x82400681a9145e 0x66c0e6857a810f) (w 0x76c24f411183ee 0x11842e283630516 0x150c06b857b0aee 0x1eda0c8c4b500ae)) (q (w 0x146c3bc42658a1e 0x58c55780430a1e 0x37424d40438086 0x268c4fd855d0ab6) (w 0x66a13fc2330406 0x9fa0cdc1f702aa 0x44c299427f8586 0xa7e2878b3e8227)))) (q (q (q (w 0xd961df8aed08b9 0x15941ae88170931 0x34416a80da8793 0x1b3c22d845d06b2) (w 0x113614a8994881b 0x1d4a23bc21115a9 0x1eb438987971642 0x1386053898a8933)) (q (w 0x149627984f500c5 0xbe427045438b1a 0x26cc3ed454780a6 0x15fe2c088968a93) (w 0x18a2d2c31105d9 0xb944a345c1912e 0x17d629288968b8f 0xe264c589b10711))) (q (q (w 0x11544a581a30129 0x189e0fe8ac88c1b 0x1d5a31ac68f010d 0x65c1c446378e82) (w 0x1cfc04187668713 0x4a412a80068107 0xb1c06e89fa800f 0x10dc00880c08c73)) (q (w 0xb1450540c18086 0xe6417282528c77 0x2a0452e82cc8c8b 0x1cc400387388c93) (w 0x1c5a32ac73d0e06 0x1dac3ab879b0e82 0x3dc29b46758f62 0xd9e2bf836681ef)))))) (q (q (q (q (q (w 0xd9c04789b71291 0x2c8a1efc58507be 0x1f2c32a8b370526 0x15fe16489e28527) (w 0x222232aca471001 0x2aca33bc06906ba 0x1c643a2875904c2 0x844005467b8f3a)) (q (w 0x2449e467f8792 0x15b62b6876c8d0f 0x13c42af85c103c1 0x342b3837e83c3) (w 0x170625b84b509f2 0x2141f583310a05 0xefc27887fd06fe 0x12dc00585670086))) (q (q (w 0x7344754331896a 0x16a43cc468b839e 0x1a36335860f1646 0x98c348c397093a) (w 0x76c0f182730326 0x58c162838910d6 0x262c04883e7081e 0x143c0414389877e)) (q (w 0x1a560fa8ab08107 0xe242a480830d59 0x5417582e502b6 0x1774078846106c6) (w 0x13842a3898b00a2 0x12c40218163077e 0x18a028c55d096a 0x3c62d2887b02ea)))) (q (q (q (w 0x43218cc50f0631 0x1442c289b10bba 0x140c17280f08713 0xd9e2c0855d06ce) (w 0xce434281110719 0xefc00a82ed066a 0x9cc22c85810aba 0x1a121c6c04302c6)) (q (w 0x18c0d4842702ce 0xd9c162855d071a 0x12d4028838907d2 0x9da1c6c3bf0086) (w 0x12d40b1838d0b76 0xb140288585096e 0x1a121c6c4b1126e 0x9241a0827302fe))) (q (q (w 0x6a402081e30322 0x4344fd828b00ee 0xb142c2855d071a 0xfa41b384b1126e) (w 0xefc02180510712 0x5fe0b1839702c6 0x160443d81750551 0x64c02081ee82eb)) (q (w 0x1f7c132867a8323 0x24121b3c49d0cc6 0x6640c883410b8a 0x1a141a0c55d03ea) (w 0x2441f4836702be 0x19ac30a860f0526 0x1b5c139849d0cca 0x58c2588043077e))))) (q (q (q (q (w 0x9de2bf82768713 0x12c40b182c9126e 0x13864578716871b 0x5fc1c683890d59) (w 0x10c02881750b0a 0xcd448e405182c6 0x161417680090af6 0x2b2430682870b12)) (q (w 0x10c1df82c5033e 0x7cc22984550aba 0x3c20bfc0511296 0x5fc35683190a4a) (w 0x10c028845302c6 0x127c2084051877e 0x14625b84b500a2 0x1a14078c96b0e55))) (q (q (w 0x1a142d487be82ff 0x109c51a8167143a 0x21c06b81a91582 0x157425b84b5058a) (w 0x922043c9f702c6 0x67e1648173040a 0xbdc03180871485 0x7ba043c0510086)) (q (w 0x68a0b9c2c902e6 0x53c0c941a3858a 0x1d5a0a7c1f302ce 0x12743b5879b09c2) (w 0x53c272861d0cca 0x5cc0d186d704e6 0x252c22a81f3033a 0x12c42ae8063010e)))) (q (q (q (w 0x10c02882f702c6 0x143c15d863280a3 0x12d40b1805111f6 0x143c24c4051896e) (w 0x25d4043c66b0c1e 0xa0a0a7c397093a 0x914124822303c6 0xb140fe8543029e)) (q (w 0x25d4346414f8122 0x18a0b9c675093a 0x5cc55d819f05d6 0x1b5c1df814f14ee) (w 0x244258893702c6 0x53e02885931316 0x1eca0cec2c50c4d 0x68e586894d0bd2))) (q (q (w 0x68e0d1894d0f89 0x122c0a78465033a 0x142a0a7c05102c6 0x143c47d41a98aaa) (w 0x12d425b863302c6 0x141c00680370352 0x12dc25a814f093e 0x8ac0a88274829f)) (q (w 0x24dc0cf80f314f2 0x164c258816313ee 0x18c31a877303fe 0x12dc02182f905ee) (w 0x11940d14151896a 0x58c031863502a2 0x14425b84b50916 0x10c0a782f905ee))))))))) (q (q (q (q (q (q (q (q (w 0x143c0d4863280a3 0x23ec283800d006e 0x58c0a782f700a2 0x14625b84b50086) (w 0xa140a7c07706c5 0x37c366820b058a 0x13fc18541518026 0x244040808502e6)) (q (w 0x12d425b800b1316 0x58c25880510dae 0x91619a857a833f 0x1f7c0af83870cf5) (w 0xe24331887b0dc6 0x67c2c086d7093a 0x14425b800b02a2 0xbb60b184b1096a))) (q (q (w 0x1d5c38b8a470561 0x1d0c3b587c50f36 0x58c17682b18f62 0x12dc00581510962) (w 0x9da176c4b500a2 0x1a5401f42778592 0xed44a381b5068e 0xfa41b183df00aa)) (q (w 0x9dc0268a8d08c2 0x16042c282ed0592 0x442588163033e 0xefc021855d0026) (w 0x14425b800b02a2 0x58c0d1419f896a 0x4c04a84650916 0x144005819f0022)))) (q (q (q (w 0x6a20cfc4b5096e 0x25241858179048a 0xfb4047868703e6 0x2bac051894b08aa) (w 0xefc0cf85930402 0x2c2ae84b10086 0x67e25a84b700a2 0x290a0d4c3871379)) (q (w 0x12dc028800b02a2 0x122c0d14151896a 0x4c04a81a388ca 0x12dc00581510022) (w 0x2560b18051096a 0x15c0f9868b12b5 0x27dc366848901aa 0x68a0a8c59305f2))) (q (q (w 0x25f404a8151033a 0x12dc005819f0aba 0x58c0218051096a 0x2560d480f080a3) (w 0x1442ae82c50ba1 0x2c344a6856c82a3 0x1ab424e86630fbe 0x10dc19f419d8dae)) (q (w 0x6760ce819f8086 0x1442ae815109a2 0xec4238415182c6 0x12541da83448347) (w 0x68c0068363006e 0x117408580dd158a 0x10420d4c3bf08b6 0xb1c2e84245801e))))) (q (q (q (q (w 0x37c0d1846285db 0x12c33d433f8196 0x199433186730fbe 0x1d5a1a2c397093a) (w 0x1f143cd8717082e 0x2a140af83670f62 0x291c02b8347007e 0xec41a889290732)) (q (w 0x91415787350502 0x116c4d186790ba2 0x117406b80dd0216 0xd942c28581077e) (w 0x5440d48437081e 0x6a6021816300a2 0x3740d4839d0489 0xefc22d845d0216))) (q (q (w 0xd20d4c15100a2 0x64c22b8ac51616 0x2ac0e681c3074a 0x7dc088857b0672) (w 0xc540bf41118762 0xd1218ac03f068e 0xa0c0c9873502be 0x2ac0e681c30b0a)) (q (w 0x4442bd891d0a72 0x9141d8831503ee 0x252c2408465077e 0xcfa088c6d704e6) (w 0x30602183bf0182 0x67c0a882ed0221 0x6a44a5827f0182 0x4460b1804300a2)))) (q (q (q (w 0x4442ad823d0489 0x252c13f819f0182 0x54402881a90902 0x191423141119486) (w 0x6a60b8895282a3 0x8f62cc850f0c99 0x2a02122c4370de5 0x9943f94315877e)) (q (w 0x99624e86630fbe 0x1c5c3ab8a47082d 0x1ec43a187c50f36 0x1b5c18a82af04ca) (w 0x42c453827d1142 0x4440b183bf08b6 0x9f602889a30086 0x19e44a884f505f9))) (q (q (w 0xbf64d18043077e 0xb1417e8265072d 0x67c36b85d1055e 0x268c13e894b05da) (w 0x44417b816300a2 0x37420842658086 0x15742ad84630196 0x1441df826514fe)) (q (w 0x290c021811105ee 0x25445438ad48223 0x58c2e882c504cb 0x9f61df845d01ba) (w 0x92c1cb80870b31 0x1a3c01f8a23010f 0x158c1cc834700ae 0x58c13e83b106a2)))))) (q (q (q (q (q (w 0x10c4e78ad908b6 0x2441df83e7081e 0x4440fe85931316 0x174213ec0511346) (w 0x164c028827d1552 0x217443f427d8222 0x2b544f989ad000e 0x58c06e849b0bf2)) (q (w 0xbac0a084fa85db 0x5cc0fd8abb0492 0x15742ad82ed1552 0x244026827d0aaa) (w 0xf9c4c589cf081e 0x117422d859302c6 0xefc088804300a2 0x8a404880868283))) (q (q (w 0x1a3c2b18153045e 0x7f452a8aa51346 0x1b5c53f82f90b26 0x116c0a088a71142) (w 0xefc088804300a2 0x8fc364408782c6 0x20dc4a98a8103f6 0x29fc2c98649118e)) (q (w 0x2284026839900d6 0x1174021845b114e 0x8ba026c773077e 0x3cc0fd8abb0276) (w 0x2a0404582cd05c2 0x1ac0438773009a 0x11740a088a700d2 0x164c02883bf08b6)))) (q (q (q (w 0x3c205404d8222 0x92c34840878c6a 0xf741a6803f1446 0x15ea045c6d70122) (w 0x22c52c8687038a 0x18ec2c980870762 0x21c2ad81fd0d1e 0x18e431d80c1033e)) (q (w 0x58c0fe868f04fe 0x13423f894b00a2 0x672043c0430222 0x22e0b1808700a2) (w 0xd1c1ee8a5f007d 0x2cec32281a302a6 0x252c2c9888901c2 0xefc1ad83b108fe))) (q (q (w 0x8fc59240c18902 0xc2c05189530352 0x1744165862f0182 0x164c02183bf09a2) (w 0x3060fd847f0902 0xf7401f815514bd 0xfe2c98343068e 0x15bc01f824505c5)) (q (w 0x156c31782cb0b9a 0x2aec06085550aba 0x164c02883bf0116 0x13423f894b0902) (w 0xfe04380430222 0x2964115815504e9 0x58c0fe868f04fe 0x58c0ce40878b26))))) (q (q (q (q (w 0x11fc01f83e3010e 0x144088804d1296 0x29741d8862e8117 0xefc26885d10af6) (w 0x28ac10640c18086 0x29fc2ad84fb0136 0x1a1c21180c10aaa 0x21c04581fb1576)) (q (w 0x11fc01f82f707c6 0xefc02684811296 0x4442c980510086 0x186c45a85f8807f) (w 0x16641a3866b074e 0x12543f7803704ae 0x19fc24f849b13e6 0xfc4d3813302fa))) (q (q (w 0x12c424581630086 0xfba026c4b7096a 0x14c403185810142 0x76c53d809300ae) (w 0x1461df857103e6 0x2a9c045c08301e1 0xd7c03181ab0bea 0xefc1f78a770142)) (q (w 0x12dc25a81630a9e 0x26aa04dc03f009a 0xe1c4d740a181aa 0x116429b81e30322) (w 0x183c14980910202 0x8f4332866b0c2a 0x30613986d7054e 0x2f40ba82770562)))) (q (q (q (w 0x26c2c085850142 0x13415384b102c6 0x10c1c180510b8a 0x12dc01f812f0a9e) (w 0x24404186748137 0x13c40ac83ef0d2a 0x68454181d10b02 0x26c16a805714f6)) (q (w 0x58c1df80510dae 0x10c01f83830a9e 0x13415384b70962 0x16b446f40518b8a) (w 0x12d402880838fae 0x22a028c04d096e 0xf9c1a083350da6 0x12443b2408b84e6))) (q (q (w 0x22c39a8a470b5a 0x7a40ef846d0afa 0xefc3fa87fb055e 0x58c021803f0a9e) (w 0x20c028804d0962 0x14602684b7096a 0x4e40de8195121d 0x14cc47d8507092a)) (q (w 0x170422982d512ce 0x13402884811296 0x12d40b1803f0a9e 0x2544543404d896e) (w 0x153c4d3813300a3 0x12dc25a8163007e 0x18c09780a08117 0x15c40f98a7b00ae))))))) (q (q (q (q (q (q (w 0x143c1d0409b8706 0x13c4048808104ee 0x2a0c03183eb0b12 0xb5402b8a7b12b6) (w 0x22c1c1854f077e 0x12dc02682f70dae 0x58c2588043007e 0x13e44e080c081c3)) (q (w 0x38405081e100c6 0x12c40b1854f077e 0x22c153809b0b8a 0xfc02682f7025e) (w 0x18da060c4b70086 0x1624048808104ee 0x256c541806307d6 0xefc16a805714f6))) (q (q (w 0x58c38b83830a9e 0x3c2070c04305ee 0x1a7c0f081ab154e 0x1dac3cd80e10142) (w 0x1b5c09780c10f62 0xfc2a781630136 0xbdc25b84b50962 0x22c1538043009a)) (q (w 0xb54549409b8b8a 0x11640d585368183 0x4bc050810100c6 0x26c2c083e50182) (w 0x12d401f83830a9e 0x10c02682f7096e 0x15e204dc08b054e 0x30616a805703e6)))) (q (q (q (w 0x7d40b3833d0331 0x7840318095120a 0x12dc09782730142 0x22c153804d05ee) (w 0x58c04d80c10fea 0xfc2a780430706 0x2c00680208117 0x12dc25a803f11f6)) (q (w 0x10c02682f702c6 0x13622989668043 0x8404580959296 0xaa42e34021807e) (w 0xfbc575840314ee 0x130409984b10086 0x256a045c593077e 0x26e16a805703e6))) (q (q (w 0x118429189a102fd 0xfac19d809b01aa 0x18c05186d90662 0x153c260808b05ee) (w 0x58c01f85930706 0x2541df80210086 0x14447d4021807e 0x58c01f854f0042)) (q (w 0x3f2010c4b7096a 0x19c03589ed09e2 0x144099829e80a3 0x1ab2045c021007e) (w 0x22c01f813302c6 0x2562d687488117 0x198c3ef82370eb2 0x1f740b182648137))))) (q (q (q (q (w 0x842a7840d0116 0x652050c3bf007e 0x145c14481f71582 0x125429985d108ae) (w 0x69c4a885890a0e 0x58c1e4844d0422 0x153c24082d5130a 0xd7408940c19296)) (q (w 0x261431240e18762 0x252c24082d501c2 0x22c05080c10a9e 0x3c601f80430042) (w 0x2c3458980ad0129 0x1274336809b0bda 0xb2c3e586d708da 0x101a04dc5d1055e))) (q (q (w 0x1ab404d8437016a 0xefc06080f100c2 0x22c01081630086 0x120416a898515fa) (w 0x2844a5803f0a9e 0xf8c1ee83488137 0x19fc0438495006e 0x22c01083830422)) (q (w 0xb54070898515fa 0x153c050894b0902 0x21e04d8043007e 0xb54070808b0105) (w 0x153c050894b0902 0x20e0438043007e 0x28c04781190ba1 0x20c03080db0402)))) (q (q (q (w 0x10c1c183bf0136 0xb544c28afd0042 0x252c01f854f0902 0x175c34140218142) (w 0x8602180210942 0x2ad201fc1c30369 0x12d40f287290b52 0xe0408640438962)) (q (w 0x4c01080df0416 0x7342e285788107 0x1574020815b03de 0x1a5401f857a8083) (w 0x64c13983370592 0x5bc2ef8041032a 0xfe40c855d03ea 0x2a72020c7210ed5))) (q (q (w 0x20c01f80410b6e 0x12d402188190552 0x12d42588390807f 0x241ba86cc8083) (w 0x76c34783b50af6 0xb1406f819710aa 0xfd458c40438aba 0x290a041c6630ca2)) (q (w 0x10440c82a90086 0xfe1cb8319007e 0x142c48683351121 0x7a40ef88b90b3e) (w 0xfc00088ed0ba6 0xfe25a80210aba 0x1f3a020c2570469 0x166412b850502f2)))))) (q (q (q (q (q (w 0x4cc258848b0106 0xc0c27886e30ace 0x4cc356803f101a 0x84258878d007e) (w 0x20e2d687588087 0x1eb43c485e90e25 0x4cc02181610a1e 0x8424584b1007e)) (q (w 0x12dc25a80fc8087 0x21e010800109e2 0x23b2045c4f106f1 0xfe01f8043010e) (w 0xfc25b84b50575 0x12d425b88fb150e 0xaec0004043807e 0x12d425b803f0086))) (q (q (w 0xb94444403f8042 0x4c279850d0796 0x2e40288a428087 0x4cc18c4087807e) (w 0x26e043829f010e 0x26c0b08133072d 0x21e01083f3010e 0x245a04dc30f0855)) (q (w 0x2e404387970aba 0x28628782c5007e 0x1142038317089d 0xf14033804309ba) (w 0x157448b81e900d6 0xfc04380a11632 0x10e050829f0042 0x10c01f8051053d)))) (q (q (q (w 0x4c04d40438142 0x21e2ae85d080a3 0xfc04382c514cd 0x203a021c0430f8a) (w 0x10c000856b007e 0x16a43c540438042 0x1fe4057809c810f 0x14f42f18609046e)) (q (w 0x26e339883312da 0x196438c409d81ca 0x15542e882af0eb2 0x196438a40a1807e) (w 0xabc05085a90eaa 0x2862aa803f0ba2 0xc6405089610f39 0x37416382848143))) (q (q (w 0x11041348684815f 0x2bc14580b7027a 0x156c24d82ff01ba 0x268c16182030aaa) (w 0x8cc0108043007e 0x99c38c40a18142 0x160427a86c8815f 0xe5c0508a42816f)) (q (w 0x2e62a785d08143 0x26a060c03f0142 0x181c01480710896 0x20f4005800d001e) (w 0x17b407286630fbe 0x20cc12b82af0cda 0x8408b887f0cca 0x27cc35882c70fae))))) (q (q (q (q (w 0x1984005800f001a 0x84021878d0fae 0xb2014c0c1058e 0x118c2c0858901be) (w 0xd7440b8a2915ce 0x28401f80290aca 0x1b4071849a8053 0x2012016c2330586)) (q (w 0x15c00b807189ee 0x118c44080d701be 0xd7440b8a29148a 0xb401480b10aca) (w 0x284021803f0042 0x15c038869e8053 0x118c44080d701be 0xd7440b8a29148a))) (q (q (w 0x8401484770aca 0xa60508043007e 0x157c27882cb0ce1 0x85c282407193da) (w 0x18c411a80948137 0x1f2c2cc86630fbe 0x1f7c2f6809c8163 0x198c336883d1066)) (q (w 0x1d2443f82570cca 0x1a4c370876d1536 0x104041409d8eca 0x27424e86630fbe) (w 0x14140af80b1041e 0x13c41578a6f1632 0x1e3401f89ed0abe 0xa7c01080290142)))) (q (q (q (w 0xb2c54340418052 0x28402080710172 0x26a020c03f0086 0xd7427883ad1666) (w 0x35416a81b080e3 0x19dc3ee84631102 0x20e1ae85650042 0x1042b28071053d)) (q (w 0xa435680290142 0xbfc00a82528053 0x84065812d01ba 0xa41e28043007e) (w 0x1c6005812c8083 0x46408a81510089 0xf14038859b078a 0x11601f80290086))) (q (q (w 0x1160228041053d 0x464432844f080d 0x844f6855f09e2 0x10c01483c500e2) (w 0x84414f8045007e 0xfc0218071008a 0x752022c029078a 0x22040d98ac3125e)) (q (w 0xfc01080650216 0x13d428140718086 0xc7c2b4816900e2 0x11403480430137) (w 0xa41e2803f0fc2 0x1f9204ec3190042 0xa0403280a185aa 0x1b440b80d701be)))))))) (q (q (q (q (q (w 0x2742b2835d109a 0x290a04ec0450052 0x242c48b83c50106 0x27401f8029008a) (w 0x20e06e8252808b 0xf1418f831d15aa 0x2741898aae813b 0xf143f0809a813b)) (q (w 0xa4010804100d2 0x1c204dc03f0086 0x1df4028842b0022 0x27404d87b90a22) (w 0x10c01f804100d2 0x460228029078a 0x37c14080a10d3d 0x2134036881701ae))) (q (q (w 0x4423b856506ba 0x4602280290086 0x10c008802d0081 0x444d1855b007e) (w 0x1143e28a67007e 0xba2014c5d30023 0x63c08f805301f2 0x1fc2016c069017e)) (q (w 0x84000803f0052 0xa62eb80118022 0x1284014855d0b91 0x12843f8403f8022) (w 0xfc1eb8a870022 0x290c0148adf0052 0x442508b29072e 0x136c00040298052)))) (q (q (q (w 0x4401480210942 0x41c08282368023 0x187c31589308043 0xa63a381e70e36) (w 0x51425484f30d11 0x1eac00f83bf0146 0x3244ed8096807f 0x1062c88091007e)) (q (w 0x1eac24b846911b5 0x2992021c4c507e6 0xf0c344401f803e 0x143c3e240458782) (w 0x4426140518f76 0x1c608d806d897e 0x19a420e867d000d 0x1ecc233878e800f))) (q (q (w 0x221a04dc7ff0f52 0x25a04ec3cf140a 0x206a04bc0ad083a 0x28621c83bd10e6) (w 0x2c614789870609 0x2fe3a38a150f91 0x25c423286c31395 0x10c409484cb11d2)) (q (w 0xa643d987190efe 0x30621c83bd0b1e 0x18b430d89b10426 0x22a4048862b0c2e) (w 0x2443158617017e 0x33c19784cc8193 0x188430d80c08197 0x7c40ca815f142e))))) (q (q (q (q (w 0xae410a82db028e 0x1ecc38c87590252 0x26c401582130532 0x24406480bf1152) (w 0x10e42c785a30496 0x10c409480ca819f 0x169c3da87810e36 0x163c2d1824b0122)) (q (w 0x186430d860f0872 0x30416c40cb819e 0x1d643a281290572 0x32c3e487b30e32) (w 0x32406786190c36 0x10e42c785a30496 0x14c17d40c19362 0x20448e80a705be))) (q (q (w 0x304245897b1036 0x20621c83bd0b1e 0x1b9405d811b0809 0xdf417d801305be) (w 0x163c04083eb07da 0xa12009c439077a 0x2d22040c9fb0dce 0x29e2c8859f0bb2)) (q (w 0x8d2060c1dd1121 0x155c4eb40c984f2 0x2c8c173860a8197 0x1c643ac82b90f3a) (w 0x35615c874e819f 0x1dfa06dc55512e1 0x24cc3c940e185e6 0x264413c8a7c81cb)))) (q (q (q (w 0x13d406d850281e3 0x20344b840db901a 0x12b40f482cc81e7 0x155440785cb0a16) (w 0x3ce2ec885101e6 0x1554556817b0a15 0x203406d80f312e2 0x36e2ec889910a2)) (q (w 0xc841c9806b0195 0x167c22380db0197 0x176444c85911042 0x3ce28f872481b7) (w 0x7a406082bd0b9d 0x17642aa850502f6 0x111c5138b3c8183 0x5427980c10b3e))) (q (w 0x1764428889901b6 0x3dc0bd40c18b22 0xb94060854d0a0a 0x36c00a84f31422) (w 0x3062ec88511132 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136904634491092),(1,136903896236219),(2,1062978720179380399),(3,29319661138376999972315156),(4,15906611389),(5,113261375897747),(6,113261375938718),(7,113262785314974),(8,2089179),(9,5152348601174867364807114489233577),(11,963876983758012502),(12,1441184869865873447),(13,127008761307339),(14,479133691420904558971232682121100255395861),(15,1144051209248342142),(16,1396146674501689375),(17,11363464596172608692259),(18,534855084482626399624106328210),(19,29319919505387871351005209),(20,628938224203748122348547981372),(21,1638537),(22,38884462686171581284006311243132649618),(23,17047404630),(24,106663500726409),(25,106663500767378),(26,106663836401810),(27,109414427410578),(28,1058466321506148515),(30,140204444131497),(31,5152348607220086641586581181284442),(32,190088112126830856600766980443217707394040667647975446),(33,5152271819270428154259252441440281),(34,1144031417501761662),(35,11806776448033281712153),(36,8781713157805590405283),(37,1711436585126035509),(38,8670974138871126024365),(39,8670960626971926872218),(40,16644882556),(43,13691617436),(44,14351918195407746891782),(45,8080516169785152913555),(46,8670969634170376511647),(47,1035941175671111753),(48,106663500832914),(49,106664373272722),(50,113812473921682),(54,1008928926440472734),(55,94569275646117),(56,1008928926440472727),(57,76775976996948096651632725),(58,140754200207561),(59,13758865588),(60,103372529486927115701723158),(61,1153051260938977448),(62,11437792043460159004710),(64,7010605020107941036181),(65,579423041849166354041236054175),(67,128657088553044),(69,129208119845033),(70,8707827083075684679856),(73,1062978719441445059),(74,102266796220470),(75,12618009845614806229017),(76,69823804938916539466498194),(77,123159933780061),(78,76775977001475885534470167),(79,10182981046451145187346),(80,75264118741675603815604374),(83,136903694655584),(85,130304812941468),(87,8322490425),(88,2176968032516986634260),(91,69823841733316148160954516),(92,140203504943294),(93,100066162565266),(94,117658348609682),(95,11364338362674938576916),(96,136904701649077),(97,9408879931715770310831),(100,93701122785810777024946214),(101,77379775814978605770358952),(103,554661821846386613974234234900),(106,981884782848458815),(112,109959484973125),(113,8670969634170040967327),(114,981902378725490711),(115,1148552610925994159),(116,544982288182976537),(117,12986944728738331598869),(118,37222887121666748456596196141531373661),(119,1319067),(120,139650460467263),(121,119858042454089),(129,69521425968616984666505398),(133,999920078253678739),(134,846779546229661850),(145,1153061708111864023),(147,11806353090426855424029),(152,15033704604),(154,12618036870511374032969),(159,1040455771756970130),(162,1121520566123585717),(164,69288544821676163459494435249046290438),(165,1387141674337476649),(166,4612231002364569886765),(167,8634004079632759365812),(171,94569275629730),(173,98967590576290),(174,1396149973036736534),(178,1071983720075190435),(182,828762948495548552),(189,819750800968704162),(192,15436054601),(193,8781708649255677542556),(197,1144027566728003709),(198,842274297670394025),(205,828761848849703048),(210,17047544035),(213,1058459173606678686),(219,11807303349947962138669),(220,1441182670104338464),(223,139651802579102),(224,8781708649255677673628),(228,127008761438415),(234,986391685037899923),(236,8671010170415783207082),(238,127008761061551),(245,1040455773435093154),(252,97318457409704),(275,66800678647564632935727268),(280,8781708652003919814830),(285,873800593164091483),(289,1144013269855346749),(295,1099007516393103538),(296,11437526295343385714710),(301,169328750534697),(302,1148554809949610209),(305,12215189561),(328,309514329482483447923978199065),(330,1071985919098577069),(333,9187446939738250322099),(334,130305551278274),(336,140204444655740),(345,1071985916481134748),(349,1148544912398336158),(359,139650796044470),(360,1121514519010992287),(362,15906726044),(371,15237402452140289875993),(375,254426609642326730393683722865885989214686525366779908),(376,71939757254703061325463722),(378,8375794705192021311634),(381,112163609419970),(384,70729318639943150436868250),(390,15906717853),(400,963883583378350274),(401,563003285439946777),(402,100064081969215),(405,9187519004478375608489),(426,8191345281054673428652),(436,7969961829224152318098),(438,9187406390848056967318),(444,1058472921193111721),(445,1121520566123536531),(447,71939757254721205549359317),(453,1071985919098699932),(455,126941269766614630185648198),(469,106390084249006641569701961),(471,1099007515789058211),(477,1008921229322191048),(483,1144032517013389438),(490,106663500726363),(496,77380034114434932579754159),(504,140754603008063),(509,107214464581781),(511,9187437918244471939241),(512,37781219511454120953511958),(518,71939757236705157638144159),(521,8781717661403473027242),(525,1008923972597653593),(527,64685132308756622771953753),(529,9002826357371229806740),(532,1531290399934160969),(534,117661972242521),(541,76775054691294352141205650),(573,4612122915423958523929),(574,1121513418693976233),(577,123709890928812),(578,1004406083547447455),(579,1144045709810909342),(580,73752592550291891805569210),(587,1144037465285902431),(594,8302039254095380144290),(595,7969948313477736579208),(596,1099005316765802659),(606,1144037465621479638),(608,1099007515789009059),(615,986405430141468826),(617,1099005316765769891),(618,140204444647608),(621,140204444541150),(628,309514329740854973941332500505),(643,113261375971486),(658,127008828154002),(659,586854611093760847591622697115),(662,71939609680763667063832770),(669,8670825501388973662362),(674,130857387516099),(705,127008828022930),(729,1523839),(730,14631256171),(734,1099002568322490546),(735,1153058410180567209),(737,8043757814362546061384),(751,1071983718196175017),(752,14499483139698522718212),(754,1387177408398270500),(755,3579091739247865405465),(756,544988887534764057),(757,77077249216667869783638070),(758,3547457),(759,1040453574143418569),(760,1396149973036736550),(761,14315015698961427202052),(763,14610163604140780027908),(764,113261375897624),(765,14942204997467551956996),(766,3252501),(767,990912328840634522),(768,15033917536),(769,542282120255365823015448395923),(770,14315051718962084749330),(776,1058472919515455634),(778,3416373),(779,3449141),(781,3514721),(783,3449143),(785,3547447),(791,38884422113922013366774196199052525724),(798,3449173),(799,12544348970109601751060),(800,8523364153085176234130),(801,8523251547150365376681),(803,3449175),(807,1144030867007455301),(808,3383639),(809,12654903335411828588576),(810,136351657132089),(813,113262516822174),(814,106663500726296),(816,927841590474686518),(819,572010484828921881),(823,117661166788694),(825,3416445),(832,927851486079336520),(836,1144020968852832382),(839,112162871140533),(844,127008827916394),(845,15772475463),(847,1116999371088609400),(848,12215083159),(849,130307363242181),(850,1693419986183954488),(851,124808261599429),(853,106663500726396),(855,1148521271623344298),(857,1099002567986733239),(858,1040456320707346486),(859,954869784503271508),(862,1040449724510290088),(863,1071985919098699949),(867,103915124465826),(868,73751264213560905136619668),(869,959367887847751827),(870,990912328102273171),(871,1058467972988494019),(873,1148547113099509926),(875,136354475982937),(877,9002857887516692086932),(881,127008761045161),(884,75263528319747961593839765),(886,981897980142665818),(893,69823804871354847736512678),(896,130857387475139),(902,549711573879875083351862001820),(911,1544765462204956694),(928,29319698144457337233154068),(953,8634062631925674623125),(955,1896066026564132932),(957,8265096208206829166646),(1000,8523301092793580413097),(1001,14462598659850004201478),(1002,11275305063),(1003,113261375897724),(1007,3383607),(1011,13422788711),(1013,6288106579833246423264789705187365),(1015,67707741978670179422249049),(1019,1148548761293119647),(1020,11437373172956122243097),(1022,1099007517198532786),(1025,544759813722670512407171031194),(1027,140754602934479),(1029,15705309280),(1030,15772475590),(1031,140204444598494),(1033,1121520566123536562),(1035,1071985917487964323),(1037,1121518367436087446),(1038,14630748219),(1040,136905574064343),(1042,113261375897751),(1043,968391031363518614),(1044,1040449725718405270),(1045,14630748267),(1046,1153058410180911317),(1048,136903694655657),(1049,3416405),(1051,1040432131384615062),(1054,4464526445387645911060),(1056,8670969634171383210138),(1057,4464508415594027458596),(1058,123159664599129),(1059,140754200223957),(1060,136903694672053),(1061,140754603008190),(1063,1121500773102297238),(1064,140754199961781),(1065,136903493492920),(1066,855787295844245658),(1067,1144036913717887150),(1068,3449209),(1069,2629943),(1072,2629941),(1074,1071983720075550921),(1078,1071983720075288745),(1079,1121530462130856105),(1082,71939794188723605458084010),(1084,140204444573918),(1085,140203236540582),(1086,127008761372879),(1087,206716306915383),(1091,9372067505057135509588),(1093,139651399532585),(1098,119859250700378),(1100,140754199945385),(1101,8523224525002375504008),(1102,100067571908759),(1103,999920078253891738),(1106,12618036868861905264713),(1111,1396163717200535577),(1118,1004406083547381919),(1119,71032693923596414051778719),(1122,127006882062499),(1126,8523224523902394065032),(1128,119860459299015),(1129,1022436976006627531),(1130,12617996333166656675865),(1131,4464508430438373982230),(1133,29319919527920164950958105),(1134,126458467663945),(1137,1785983),(1138,1071986469458731210),(1139,139652607492221),(1140,2080986),(1143,1144020968852832381),(1145,17047380130),(1147,71032767728592055201939643),(1148,14631256189),(1151,1121517267924459668),(1152,12618036870511575359561),(1153,140204444647640),(1156,140754602647727),(1158,9445804945609732980912),(1160,1067454278904684692),(1161,103371644043195083492409432),(1162,124522606299482950872514568),(1165,9445795938410344022192),(1166,73752444949314404689019026),(1167,1396146674501820463),(1168,232759326963731764562383650841),(1169,9445881496906518421662),(1173,1062978720179642575),(1176,11806353090426855399449),(1177,981884780365406231),(1178,28413003779744716084789270),(1180,1099007515990450354),(1181,17047175293),(1183,103915929772194),(1185,128657491206234),(1186,15705260157),(1188,122609909285015),(1189,121510733455532),(1192,1071983718733037726),(1194,127007486189734),(1195,139649252049017),(1199,11806479189566885912624),(1201,8523413693230766112934),(1202,140204444393673),(1204,119858042708058),(1207,139653681234045),(1208,2081002),(1209,136354072313897),(1211,139653412798505),(1212,1121513418693992617),(1215,16644014121),(1217,2080827),(1218,1071986469458256035),(1221,9003002020299101733012),(1222,1693419986855043128),(1227,8781690634858912514120),(1228,8523224525002509721750),(1230,12617996333166656397331),(1231,963886876812320857),(1233,1148548761762881719),(1234,1148540514955804839),(1238,963883581633183830),(1240,12080865429),(1244,990912328639266975),(1245,12684894366),(1246,11275305081),(1248,1099007515789025443),(1250,11806488217657062891545),(1252,14647093112288856678418),(1254,1144037464950333535),(1257,13624737989),(1258,1040435979809628329),(1259,1153052360450621608),(1260,131406606360739),(1262,103668635911130597608833032),(1263,1144027566728003710),(1264,129208120262822),(1266,9187518980837935972488),(1268,11806479191216153337888),(1269,1022418282630906004),(1270,1148547113099706558),(1271,12618117935304666701894),(1273,1008919577906888800),(1274,15033409632),(1276,9187464955237546303636),(1277,855786745484386458),(1282,1143983580423577623),(1284,1013428676904665224),(1287,8781708649257690824860),(1288,8523413684433464918178),(1292,1099005316765728931),(1293,1144037465016729695),(1294,15436415100),(1295,1058472921193439433),(1298,15704514684),(1299,1917055),(1302,990912328102305951),(1303,1148531167496462499),(1304,1062978719843868847),(1305,17047175292),(1307,8338788611661627687075),(1310,139653412798537),(1311,139653413404798),(1316,15436054649),(1319,9002839870919159349396),(1322,579423041886100376784526074018),(1323,8117553787416043864223),(1324,9002929945110730014868),(1328,123709890977964),(1330,17047175294),(1332,8707921672961711890605),(1333,94569275629715),(1348,1062978719843958959),(1349,8117553798411898249362),(1350,106663500767381),(1352,846820507485345285507501449270),(1354,8670983145520625238223),(1357,1008922877246545978),(1359,1058450378587398298),(1360,1040455773703495846),(1362,67103500542408131735937196),(1365,628941248031092348738252062866),(1366,140204444180655),(1371,1099002567986733237),(1372,1013432526403297454),(1374,123157785583712),(1375,67103463590368790980288686),(1377,4746633558828370686730265003573395),(1380,67405768890801585246396594),(1388,986405429537317021),(1390,927846539149631651),(1393,999919528095088794),(1397,8117553797861740028051),(1401,8670956121172135600275),(1405,8670965130571285889173),(1406,1071985918628880557),(1408,8633995072433504403602),(1413,846779545692692634),(1415,71032730672951778725888163),(1419,117660227444822),(1422,71939794188723605390835866),(1426,542282119738843478152698986644),(1433,8781708649257691111597),(1438,139651399876734),(1440,139653412798585),(1441,2080954),(1444,1835104),(1447,139653010137184),(1452,113261375897727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1846902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d0c06dc00311d1 0x13041bd803681ef 0x3e62c8880d09e2 0x30407b80110135) (w 0xb9c094891481fb 0x1c3c39289330076 0x103c2e1874f0f26 0x1a9c0ee81f88203)) (q (w 0x1ee03d83771236 0x1f243ce82b9004d 0x402013c7190eb2 0x9c23487ab01aa) (w 0x203440584390b2e 0x262c1e089cd0196 0x10e4060846507de 0x168412580fd088a))) (q (q (w 0x108c48d40278b22 0x284203dc07b00aa 0x1a8c00a80cb85be 0x864013807b053a) (w 0x3042c885a10446 0x9e14680fd088a 0xfbc50882df027d 0x8b44f5858b03fe)) (q (w 0x1f2412a80ce80f7 0x1dba067c7190eb2 0x163206ac71b0e82 0x1b2c03d821f07b2) (w 0x3f42c880270b3a 0x13d4477410188ca 0x244067810109e6 0x304232859100f6)))) (q (q (q (w 0x16743658439081e 0x258a03dc0fd004e 0x1b2405b806f002a 0x1ec112821d0396) (w 0x10e42c880270b3a 0x2842013c0fd088a 0x4dc0e281cd011a 0x3b2037c96300de)) (q (w 0x28c355843b1602 0x55c02a82fb07de 0x1bc2c384f109ea 0x8842c6406f88ca) (w 0xf0450882df07de 0x1644037801509e6 0x10e422280c108ca 0xb9c48a406f81fa))) (q (q (w 0x4a412a803b015a 0x1f243ce877f0572 0x1c6439687b30eb2 0x1dbc02086da80f7) (w 0x33430587df115e 0x27413181290076 0x1cbc443871b0f02 0xf3c2c885a70eb6)) (q (w 0x1ec4fa8445081e 0x10e4222802700de 0x9e06080fd081e 0xef40518a1906d1) (w 0x1be35e829b11fe 0x204a03dc5a70f55 0x2361df81ff09ea 0x1dca04ec4f30195))))) (q (q (q (q (w 0x27407c8aab14aa 0xfac1f3808d0146 0x1644060807b077e 0x3f401380a708d2) (w 0x199c3ce407b88ca 0x1c643ac806f0f92 0x164401380a700f6 0x2772013c46501fa)) (q (w 0x4a404b803b015a 0x1d643d4877f0f3a 0xee38c872d0f66 0x165c23480f30b85) (w 0x122c26d406f8022 0xe54036407b91aa 0x23640789d7058e 0x22bc3b28aad1096))) (q (q (w 0x1e5403d864b0c46 0xec03787510e22 0x25941258847081e 0x13542e989030aaa) (w 0x164407e80270022 0x180c21d40278182 0xefc0fe881309e6 0xc01c806f897a)) (q (w 0x30425e85b312e2 0xa443b74039807a 0xac466806f01e2 0x11bc12a879108fa) (w 0xe43e4879f0e36 0x9c01e826f1692 0x1dba01cc9490182 0x1e7c38d806f88f6)))) (q (q (q (w 0x2d2401e85b30f92 0x1f2203dc0c1004e 0x2a944c5409d8cce 0x1644022803f0f56) (w 0x27423485a7008b 0x42c00b40a788ca 0x11a43c9801786aa 0x197205bc4650f3a)) (q (w 0x11a438783550216 0x2dc05384650e32 0x11f41ff802b119a 0xc04d40a784de) (w 0x2d2401c807b014e 0xe60608027007a 0x1ad457589d30d99 0x2541df81fd1026))) (q (q (w 0x1dec234847d0e9e 0x3045a480390eb2 0x260a01cc02708ca 0x26c0018a9b007a) (w 0x9c41880390872 0xc7407c40278182 0x6941954039901a 0x1ee2c884d503f6)) (q (w 0x1c0204ac02704d6 0x155c0bb80350636 0x7ec05e836d048e 0x25436588490872) (w 0x29e013826b01fa 0x9ac2c884d511d1 0x28b442740b7804e 0x16cc59e40bd9516)))))) (q (q (q (q (q (w 0x3361df88128197 0x1b2c0538583016e 0x9ac0fd80fd012a 0x14040a24027804e) (w 0x7ec59280cb0dd2 0x214c4e983bf0872 0x5142d78698812b 0xefc2288591007e)) (q (w 0x1d6c06a879e807f 0x10e420785b30f6a 0x7f401f8b24814f 0xfe42989d30d96) (w 0x11fc229802d0c5d 0x29c048898b08ae 0x153404a803f059e 0x135406085570ab2))) (q (q (w 0x1b2c2c885a30872 0x214c4e98ad9077e 0x14940328950805b 0x14b201fc4f50b06) (w 0xb42a2803f0036 0x16442d1843910a6 0xf74592402d8d96 0x19c0bd81fb017a)) (q (w 0x1c3204ac6cb0872 0x25403680cd03fa 0x141416f831b15b2 0x10e400a84f30e02) (w 0x7fc50c4095877e 0x164404a803f027e 0xa4201fc3bf0d96 0x1e7c38d876f04c6)))) (q (q (q (w 0x3c43da875b0f92 0x29e04e8758812b 0xb401f854d12e1 0x16442d184d50182) (w 0xb62c884d511d2 0x29c38c403f80f6 0x1d6c46d871a80f7 0x9c017807b0b4e)) (q (w 0x168c21c840f09aa 0x1ba017c03f0b22 0x124c3ad871b008a 0x5c3b040458916) (w 0x11444a580450b5a 0xbc24584971436 0x168c21c84d50182 0xb4466819b0b22))) (q (q (w 0x2d2401f88530056 0x13a43c840178182 0xb64fa85a70e36 0xb438c809d0f65) (w 0x20dc46286c6805b 0x2a41818a4f0456 0xf4c03c83f50122 0x132c32b863d0c8e)) (q (w 0x1d643c7812903f6 0xbe1f987190f66 0xa54527832b14d5 0x244278854d0c22) (w 0x1dbc2d483d30f86 0x18f42d685a70f22 0x103c26a80270cae 0x16442d180170892))))) (q (q (q (q (w 0xfe0fd80c107e6 0x132c09485a70e35 0x5c016802f007e 0x9c26a85a3081e) (w 0x1d6a01fc5910182 0xb4017803f0b4e 0x13542d1840f002e 0xfe2c880c1004e)) (q (w 0x164426a80c1169d 0x304016802f007e 0x168c20784d5004e 0x195a016c0170b22) (w 0xbe09484cb0eee 0x1e7421f871901c2 0x169c01fc40f0f66 0x9c2c885a3005a))) (q (q (w 0x234429740458182 0x512037c80d0a9a 0x1e640684f107fa 0x10fc38d864f005d) (w 0xb420780450f3e 0x16442d184d5002e 0x16a43d7402f804e 0x164406085a300f2)) (q (w 0xfc0178795157a 0x16442d180270182 0x1e43af402f805a 0x1e3c3c185ad010e) (w 0x16442d1802d005e 0x123c3d4402d802e 0x135406d402f8f92 0x2c5c00bc0170b22)))) (q (q (q (w 0x164426a802d1436 0x16b43b7403f8182 0x2d2401f8493008b 0x3040168a1b002e) (w 0xe201fc59109aa 0x135401f8971078a 0x123c44a40398b22 0x2d2401c802f008a)) (q (w 0x164426a802d002e 0x13c40a240178182 0x191c20e88d4805b 0x2342e5402f8cae) (w 0x1d242e98555155a 0x132c2d6802f0eb6 0x9ac01380c10252 0xfcc2d3801704de))) (q (q (w 0x16ac3874027883a 0x9c2d3871b0022 0x1e4c0918942804f 0x9c00885d30b56) (w 0x1dbc01687c2805f 0x1e7c1de85ad0b52 0x169c013802f01ee 0x1e7c2f7888a804f)) (q (w 0x5c13780f70e5e 0xb6013848b0b4e 0xbe1dd805503f1 0x16c561805514b1) (w 0x286427884f30d12 0x2540fe8041028a 0x107405683f3092e 0x1d6c01689cd0252))))))) (q (q (q (q (q (q (w 0x122c26d80f70e36 0x92c0608591004e 0x169c00b826f04d6 0x1d3a013c0c113ea) (w 0xb62d5875b0022 0xe637580110df9 0xbe486802f13ad 0x1e7201fc2571319)) (q (w 0x153414a404180f6 0x23a44b8894b09e2 0x1ecc2de8040808b 0x163c13880c10436) (w 0x13cc27a86aa80ab 0x10e4221803a80b7 0x444b28903081e 0x92c2c7805b00aa))) (q (q (w 0xec05182708077 0x1041f880068077 0x1d64221859d0f66 0x1eca003c79d0e32) (w 0x240c2cf80410bb2 0x1e2c7800700ab 0x208441489030025 0x13d454680070872)) (q (w 0x1d142c7809109e6 0x4a003c03b04de 0x163c2c680850c82 0x10e44108903077a) (w 0xec137858f000e 0x212c15787f8800f 0x1ea404b864b0c46 0x16743d980410022)))) (q (q (q (w 0x1c643ce80550886 0xee3ac858f0496 0x240c1f580451465 0xec1de8439000e) (w 0x10e4003c5a30b1e 0xee2c787b30082 0x1a84412889d0219 0x101420484b3095e)) (q (w 0x6b416882d2808b 0xc3c35581d515e6 0x1f041d78013008a 0x16c42d7828d0f52) (w 0x1f430f862b1262 0x1c642c787c90572 0x1ecc0208a33077a 0x40a009c7590e8a))) (q (q (w 0x28202ac39f0626 0x75448e80250176 0x163c1d787d7035a 0x961de804500aa) (w 0x11616884b301c5 0xccc02b81c70329 0xfb44fc84090142 0x84c0ae80910152)) (q (w 0xb6431586170c3e 0x941468077127e 0x1d1412682b9008a 0x163c1d784fd0eb2) (w 0x57c4748a25077a 0x1040948a330026 0x4e3d987c90e32 0x163c00980070f75))))) (q (q (q (q (w 0xec50e40079062 0x5a003c0f7000e 0x28243f7401384de 0x2c01b8031083e) (w 0x142200bc00d001e 0x103c00b802585ea 0x34412800f006e 0x1a0200bc00b0a0e)) (q (w 0x15bc4f9834b0832 0x2642c0859f0bb2 0x944d680170d3e 0xc441285070a16) (w 0x34007800b006e 0x17e200bc05f081e 0xee44f989ad083a 0x2c01b80310696))) (q (q (w 0x1a04207800d001e 0x1a042538827002e 0xdc0188825002e 0x103c006800f0016) (w 0x961de8368802f 0x174c491823b0dd9 0x3c006800b0022 0x1162238a088077)) (q (w 0x9201dc03b037d 0x176441640258872 0x16e21f84a680ab 0x1aac0c582bb00bd) (w 0x17e007800d0016 0x2c01b803100b5 0x17c340800d001e 0x1e624688da80b7)))) (q (q (q (w 0x277c00886ed08ce 0x5c35b85f90cce 0x17c340804513e6 0x3c00580370062) (w 0xec33089ad001a 0x5c4b281be802f 0x16a00bc05f0d02 0x340058017004a)) (q (w 0x2c1ea4017801e 0x44376800d001e 0x236a005cb5913be 0x10842cc400d883a) (w 0x962ea859e801f 0xe2a018c55510c9 0x13c44f0403789e2 0x15642ab800a8077))) (q (q (w 0x16e0b8803a808b 0x7ac02fc8bf11a1 0x1e0203dc4f111a2 0x15f41dc807d8a36) (w 0x322042c54d0f8e 0x10b2043c95f10b6 0x13b427784a50906 0x103c16a85730256)) (q (w 0x1ee03d880c811b 0x256297857706de 0x2362a684f1011a 0x2562a684f10129) (w 0x25e3ad8a050471 0x8c4113848509d5 0x13aa04cc12b054a 0x12c3cf8465094a)))))) (q (q (q (q (q (w 0x4ac04c8747012e 0x14e429f82d50ae6 0x198c33987df012a 0x21c3b7887f0cca) (w 0x57c046854d0f92 0x1f1c0f8875b04ae 0x7dc0b58187030a 0x23602d808503ea)) (q (w 0x141204aca6111d1 0x2362a684f1011a 0x90a007c00f0e35 0x26ec07782dd10aa) (w 0x72427540978242 0x3c33685ed012e 0x1f242d6876f012a 0xb4c43e83b30f3e))) (q (q (w 0x7d412b808d0016 0x1f1c04281f103ee 0x3e02d875b09e2 0x14c037c4f100dd) (w 0x2160fa800b1256 0x1dbc043815f0075 0x2360f8805b0eb6 0x14c429781af00f5)) (q (w 0x13c40298085011a 0x1d6c12b87c90a9a 0x1e42029c1f700b6 0x281446b407b8c7e) (w 0x1ea042c3030f3e 0x101c04784350122 0x2141e384a5016a 0xd42cc86651066)))) (q (q (q (w 0xd34252832080f7 0x140c03d840f09ce 0xd5c01a80d90416 0x14bc3b7837306e2) (w 0x57c0b58189010e 0x16c3ad82570f92 0x1eac02b81f503e2 0x15342788053141e)) (q (w 0x13c4282806903ee 0xd4c01b40358a9a 0x14c02b80350016 0xd60fa81f70a9a) (w 0xc8408783c7080d 0xd5c00d834d0016 0x5ac0c4852f06e2 0x1534278803b0a06))) (q (q (w 0x1a6c46b401b83ea 0x21f43cf8421015a 0x15c095800b0e36 0xd426c84e30036) (w 0x15d42b881f703ea 0x16c3ad825709e2 0xd654a88e88037 0x103201bc46b07a1)) (q (w 0xecc005806f03d6 0x13c42bd84df09ae 0x34423040538a9a 0x17e02f88e900df) (w 0x140c02f80350015 0x14c2a082d50a9a 0x6c27886e302d6 0x150447980950076))))) (q (q (q (q (w 0x1b8c01d816b00a6 0x1f1c007801b09e2 0x14fc1db857a806b 0x1f1c007801b006a) (w 0x2b446b400f8a9a 0x1c6c36b879f04b2 0x16c3ad87c710ca 0x13c42818303001e)) (q (w 0x3e3e3807d0a9a 0x18403280630015 0xd61e683cb0037 0x2102029c1af1615) (w 0x42c00d405f8796 0x12ec00540618d9e 0xa0c08a82d280c7 0xafc29d40658512))) (q (q (w 0xfe4246893280f7 0xdd41b0407d87ea 0x1f1a042c5310a6e 0x154c00540879682) (w 0x1074021408d8aa2 0x28f402d896e8087 0x2564bc87c90f02 0x25c202ac58f00a9)) (q (w 0x82c00d409780b6 0x276256800a8133 0x272050c3a300d9 0x16e43d2409d8956) (w 0xca051c5b50ed2 0x23c00d40338166 0x96c43089c4811f 0x2ce403800a814f)))) (q (q (q (w 0x2d62b285670015 0xcaa05bc4b9100d 0x1f0205dc58b0b0e 0x2a05ec9451056) (w 0x444b840c1858e 0x56a065c0bd0193 0x3364f2889b038a 0x1eca067c2cf023d)) (q (w 0x9b406640418082 0x3460088a3e819b 0x205a04cc2090131 0x27206aca9f13b2) (w 0x17542e685cb0ace 0x2294056870881c3 0x38e4898a9107ee 0x1f2203cc41d00f1))) (q (q (w 0xc8c38740ed864a 0x1ecc246879c81df 0x81c00d40f18f52 0x3e61e1801a81e7) (w 0x6a044c0890035 0x36400d40df81be 0x6e069801a81b3 0x3e2069c20501e5)) (q (w 0x1f4406940f38782 0x3e62af88e481a7 0xc0203dc20300f5 0x4400f40d981b2) (w 0x2c612680b0803f 0x38a021c5a70085 0xcb41e840e387e6 0x13d454640fd8652)))))))) (q (q (q (q (q (q (q (w 0x4447c410189e6 0x416048808e8207 0x41e3b681031685 0x11a424686530269) (w 0x43e20a887e8217 0x44625984af0015 0x5b42ef83370af5 0x464005804503be)) (q (w 0x255406986431332 0x2742e4404582e2 0x44e2eb80d39212 0x1732031c4b900c5) (w 0x4562ad80c18182 0x2ca070c0e10195 0x175416282c7013a 0x22bc38740b381c2))) (q (q (w 0x2cc08380110b72 0x38a08bc64b0c46 0x1e8a071c8790916 0x47e08380110b72) (w 0x144438488af0e95 0x16e43ba41218c3a 0x45c07180a28247 0x103c22380b30022)) (q (w 0x1d6417980368147 0x48c051874d0e9e 0x4408f81211066 0x41c2218447081e) (w 0x175440340378166 0xb24165800b013a 0x19ba01bc0e1006e 0x10f401b8797088e)))) (q (q (q (w 0xdc12e80ca806f 0x40c1504025804a 0x962ea80d3004a 0x32a01bc55d0139) (w 0x96012803710f2 0x200a01bc09d0181 0xe6c005409d81ba 0x274086845d08c2)) (q (w 0x143c00787bc813b 0x23da007c59712ae 0x11842ff800b14ae 0x270403080df00f6) (w 0x93c2c783bf0d66 0x2a051c58f0406 0x2ce14182c1057e 0x1ef2060c0db1275))) (q (q (w 0x36e1818309101a 0x2994070c0990b19 0x2cf4406831109e2 0x38c1df88e881c7) (w 0x1f2406080cb0b1e 0x2d0a060c72f12ee 0x128c44f40038006 0x23a071c47901ba)) (q (w 0x3fc07d806f06be 0x254000406f806a 0x600880c1012e 0xfb204bc02b0335) (w 0x25ba081c2f707f6 0x16344fd80df09f2 0xa43b782af0132 0x1c6c3ad83f308f6))))) (q (q (q (q (w 0x1f243a382990f6a 0x11e4429826f0206 0x4406080011296 0x12042c780d1088a) (w 0x1a8440d4029877e 0x45e4a58ac913f6 0x2a4065804d1035 0xabc16882d30802)) (q (w 0x444a58099022e 0x40c014879f1686 0x9bc38d87470252 0x34422288530496) (w 0x1f24000875b0182 0x1ed42c78481077e 0x33a014c01108f2 0xa5422b80170112))) (q (q (w 0x2bf409883790b1a 0x13c435f8b3306fe 0x32c2a68541130a 0x120423c858f0052) (w 0x30400083bf1296 0x4400140018022 0x3443d540018002 0x1c6c09487bd0216)) (q (w 0x103c1e788870f02 0x1f2407b84450f6a 0x5e06080130007 0x36c245815f1241) (w 0x32c25480610076 0x10c3b78001077e 0x2543e4875b08f6 0x1e0400180170e8e)))) (q (q (q (w 0x163c22288870e36 0x30420780f7079e 0x11c47b40038f6a 0xd7c30a80e10c52) (w 0x18414c8461017e 0x20c41d787471362 0x24400087c90f6a 0x1d6c060800304aa)) (q (w 0x163c00183bf07d6 0x5e38d80010146 0xa61378853012d 0x30404a80b10eb5) (w 0x2940148056808f 0x1c6c09480470e8e 0x5c3b7848906b2 0x41df83eb0122))) (q (q (w 0x163c06080030f6a 0x1e42000c97111d2 0x1ed4060800100e6 0x239a000c0550006) (w 0x600087c9003e 0x4001c00f0f8d 0x24c5348a60801f 0xe200bc4f706be)) (q (w 0x169c37c401f8b56 0x24242ad80368053 0x1be201bc5d70226 0x100200fc029003e) (w 0x18c26d4029849a 0x107438f807c8073 0x1e4c072874f0e1e 0x24d2023c5ab13ea)))))) (q (q (q (q (q (w 0x1d64056841d04aa 0x1363ce87b301e2 0x16ac02382550e9d 0x16ac38c4047809a) (w 0x44023c0470e1e 0x14140af808b0072 0x13c443685030606 0x19201cc0250abe)) (q (w 0x13603380690166 0x702030c8f91039 0x1b52032c183035e 0x16ac36280110b4e) (w 0x169c01640738da2 0x1860308106805b 0x1f629b839b0109 0x17ca042c08d0715))) (q (q (w 0x7c2f04089803e 0x25600f85f68117 0x16204bc01f0bf5 0x1f4a02cc01f00e6) (w 0xbba051c073003e 0x522052c073003e 0x22200fc073003e 0xa5c093407380b2)) (q (w 0x10e02187a0815b 0x2c601a80df08c1 0xd6454f806f00ad 0x15e06e828513f6) (w 0xa2c06c81430b19 0x1a4041811d01ba 0x53a037c3bf0132 0x1214037859300d2)))) (q (q (q (w 0x20c08e8ac91372 0x1a61df809900d2 0x46c56480571371 0x1a404c83bf023a) (w 0xf742d3800680af 0xefc00083af011e 0x1a407182c10232 0x2b8c008809913f6)) (q (w 0x1be06e8057113e 0x118c2c685290af1 0x1340e38009077e 0x1bc2ed8069034e) (w 0x38c04c8ae30022 0x13606e8057113e 0x101c02085a70005 0xb04026858f07b6))) (q (q (w 0x227c57189fb0232 0x4404c806900ae 0xe07180dd077e 0x69c53481cf1179) (w 0xd7c27b89b91296 0x32400183bf00ba 0x13627c85348007 0x167c2ec8903000d)) (q (w 0x3344bc802a800f 0x15e2b085368057 0x203c017839513ad 0x19c036402f8ba6) (w 0x143c3d1405d80d6 0x2ab408a85c880cf 0x3bc3d04069820e 0x1ea42d38001004a))))) (q (q (q (q (w 0x42d387a880df 0x23a2059c0250107 0xf6037873b007a 0x3205fc5d30105) (w 0x1e8423d80690916 0x1d3c3c984430086 0x16fc3d488470b3e 0x1e1405f870f0b1e)) (q (w 0x1543d0400d807a 0x2ec269802a807b 0xfc4014402b8b1e 0x4a433380010f52) (w 0x211c3a7879301ca 0xf444c802b0e76 0x1d43ba88dd017e 0x26a014c70f017e))) (q (q (w 0x36014800d0166 0x1dd44b2806f0f09 0x3404187250a3e 0xa4013873a8053) (w 0x1c9428987a30f52 0x13e4032400d801a 0xa606988e8804f 0xf6392800d12e5)) (q (w 0xd7c02b81d9157d 0x18a021c4f101c2 0x203c05b85cb07c2 0x32a02bc5d3004a) (w 0xba02bc0570a9e 0x942aa84db00ba 0xbc28c87ba805f 0xbe396877f00ae)))) (q (q (q (w 0x60401780390195 0x1e4006402f8efe 0xe601287b30022 0x214202bc2a11205) (w 0x1d642f387450ba6 0x1e7404d878f0072 0x15c21f844501e2 0x943d980110e32)) (q (w 0x10e40204025805e 0x1542c78025000e 0x238c1df87fc805f 0xba01cc58f0196) (w 0xe2009c0130056 0x1d14053876d0406 0x1114429800704d6 0x4c396851f0efe))) (q (q (w 0x943e480550f66 0x1f52003c7190b1e 0x1c3dd858f10de 0x4c22287e68027) (w 0x2a003c0070f76 0x1c017401386ba 0x18a003c02501ee 0x1fc11b40258186)) (q (w 0x4e00985328057 0x24c404a807f1391 0x198c3ef81b704a2 0x1854109866d0bda) (w 0xa2017c2570cca 0x23a44a285d70a9e 0xadc01082d88053 0x19b42f686630fbe))))))) (q (q (q (q (q (q (w 0xe612086fa8043 0x1e9a020c209161d 0x1563d1800d0a1e 0x1e8a014c02911f1) (w 0x1474287872500b6 0x1ea202bc00d0f4e 0x1763b1805b8b5a 0x343d384330e1d)) (q (w 0x98438740658f42 0x1a600687a70e76 0x343d382590e1d 0x24440c682aa80df) (w 0x1604080800b0456 0xc3408c803912aa 0x1144ea883702e2 0x1bc3a781fb00ae))) (q (q (w 0x146c28787750f46 0x1a4125800d0f4e 0xe600687a712d2 0x11600685150f4d) (w 0x2a02bc5150f45 0x7b4034c11d0746 0xa601487a880df 0x17602e85551345)) (q (w 0x1d8c16189d50079 0x52c392403d80b6 0x199430a824902e2 0xb0c10180390b32) (w 0x1ea414c805b0ec6 0xa4422803d0e76 0x174012800d0f4e 0xf405483f6807b)))) (q (q (q (w 0xe42cc86630ca2 0x343d38029108a 0x17424580250f26 0x4f455081aa804b) (w 0x1dd201ec07d023a 0x1e9c21788450bde 0x17601487a1001a 0x205c0af83990da5)) (q (w 0x1f7c3b18235145e 0xe42cc86630b5a 0x157c00687a70f52 0x17415780250e9e) (w 0x13e400a803d11d2 0x1f201ec8e90abe 0x157c01e89ed02ca 0x15427c801511d2))) (q (q (w 0x18a02ec0bd007b 0x1d635789a3035a 0xe3a032c02900c9 0xea43c983070a96) (w 0x28c32f848b00c6 0xad404b808b0172 0xbc01081bb055e 0x143a7834f0bca)) (q (w 0x1a743d1802501f2 0xa6402d87630f56 0x185429c88590f4a 0x97c21785990cca) (w 0x343d380290f42 0x14c403b88d280b7 0x6b416288750a66 0x174079406b80d6))))) (q (q (q (q (w 0x12627c804880bb 0x23a44a2806b11f1 0xfd41b5801c80d7 0x23a405c848b0992) (w 0x19ac30d86630ca2 0x210c0dd86150426 0x19cc02583270532 0xe403285990cca)) (q (w 0x343d380290f42 0x18c05c401d928a 0x23a44a2801d0f26 0x19cc025853900d6) (w 0xe403285990cca 0x76107800d0f4e 0x8c05280590c09 0x247c2f8802b070a))) (q (q (w 0x24c43a786ed024a 0xb1c4f480ad05ae 0x1ac00e82af0586 0x83c47488f90d3a) (w 0x17b433187df1066 0x14e430a82130cda 0x1994339804b0376 0x1e8403288430b32)) (q (w 0xe400687a70052 0x153c4a2401d8532 0x27b402b402391d2 0xb1c4a2800d0f4e) (w 0x16a015c8e911f2 0x13241fa890101fa 0xac24583ab01d6 0x23e42d387f70f26)))) (q (q (q (w 0x194441988e90b52 0x84c335861b0cc6 0x743ba82990c2a 0x166433286730096) (w 0x1e9c01487a10072 0xae0328023001a 0x16a02bc9a30e9d 0xeac075801f008a)) (q (w 0x19ac30d85a90b4e 0xa6442186150426 0x19cc025801d0eea 0x1e8401c85990cca) (w 0x8c00687a70052 0x57c369401f80ca 0x3e415783990be2 0x1d3c28a87a313da))) (q (q (w 0x1bb400f848b1346 0x1ac00e87750056 0x23e402585390046 0x19cc10788e9128a) (w 0x166433187df0cca 0x343d3803900ca 0x247c15b8072803b 0xb744f481b90e9e)) (q (w 0x1a7424584c71346 0xa6442188e911f2 0x19b42f686630fbe 0x1e9c01c80650b32) (w 0x742398475001a 0x22200fc0290f42 0x1e9c032869d029a 0x11cc23a8039001a)))))) (q (q (q (q (q (w 0xae01487a1003a 0x343d380650299 0x18c02b40458072 0x267403f87930472) (w 0x16404f81d30032 0x23a447c81250252 0x17b433186510fbe 0x199430a82130cda)) (q (w 0x343d380650b32 0xac23782990072 0x7c02280950bfa 0x1e8400e847308ea) (w 0x6a00cc69d0052 0x1ec0e782ad1272 0x17ac03a80e700d6 0xfdc10189a30f26))) (q (q (w 0x16401081090e9e 0xb744f482af03ae 0x23e400f802b0032 0x194414c820f11d2) (w 0x166433685ed0cc6 0x343d3803900ca 0xa400e809b007a 0x23a44a2854f128a)) (q (w 0x287c20983ee8033 0x1b407381ad000a 0x27a002c4f10016 0x1fdc3c9899d11aa) (w 0x11404a85fd000a 0xbc15780b90916 0x8c02a80250e9e 0x11cc02e8019070a)))) (q (q (q (w 0x119404d846f08ea 0x19441098091003a 0x166433286630c2a 0x1e8434e829900ca) (w 0xe400687a70052 0x16474894511f2 0x23e42c9805d156d 0x251427880050e76)) (q (w 0xc0c0af8046800b 0x1dd4018850310f6 0x25142af84f10852 0xfc33288330136) (w 0xa43d080050f0a 0x1e9c47480250e9e 0x343d38067001a 0x43e340058f52))) (q (q (w 0x1c2d58004801b 0x6e27c80408033 0x4400085a7000d 0x1e05a84868003) (w 0x2922000c0010031 0xe7c00087c5101a 0x23a401a835d08c6 0x20f200cc7c9144e)) (q (w 0x1f14048899f015e 0x6200ec0010f1e 0x3a438c401f8022 0x35c06e80848043) (w 0x13dc0088b430047 0x1c143402586be 0x1ec54485370012 0x17c2598111035a))))) (q (q (q (q (w 0x13dc0088b43004a 0x7b4143400786be 0x2ae400b81a7039e 0x1b200bc0a114c2) (w 0x5c57e8a61003e 0x17c00a80111686 0x1ecc2f48718802b 0x17c24580150946)) (q (w 0x400384650f8a 0x2d0c27b835f0046 0x6400540078022 0x3fc07a810d00a6) (w 0x137c2ed40159686 0x2c740ef85790af6 0x37c00c800b035a 0x26400a82b305aa))) (q (q (w 0x40088b43000e 0x3740468816802b 0x5e22b80111686 0x2d0c00cc0dd0119) (w 0x37c27b838b0022 0x2d0c06b8457002e 0x10943c740178022 0x1f14530894b0f66)) (q (w 0x1c230401f8002 0x118a003c35f0796 0x73c29a858700d2 0x69c4fd828903da) (w 0x962d3800e8047 0x444038808f003a 0x252c037828b035a 0xd4058846514c2)))) (q (q (q (w 0x26401183a301aa 0x14a00ec0111686 0xd40d7804d0012 0x2d0c00e846308be) (w 0x1f7c3f540098022 0x105400ec6631086 0x1e443cf8747021e 0x19542d3802d001a)) (q (w 0x74352400d8002 0x1e3c3ce899f0eb2 0xd400687c50e8a 0x432a8011078a) (w 0x1d14010878e801b 0x10a00ec0010f8a 0x742d380870b2a 0x400680111686))) (q (q (w 0x3e008800e803b 0x2c00182c10039 0xabc037828d0d1e 0x148414582891462) (w 0xd641ae85290a56 0x445a180990012 0x14c42788a488013 0x3ec04080ab04f6)) (q (w 0x1c6200ec0010f8a 0x94416c8599018a 0x18543ef86290cca 0x43e282130c26) (w 0x166406387188043 0x188c315866d05b2 0x23c054815d0c3e 0x445a18099006a))))))))) (q (q (q (q (w 0x8600080210f8a 0x215c001800d08b9 0x6bc00d8a370cb6 0x445a18a9f09f2) (w 0x143c01d87ba8007 0xd7407f8003026e 0x740108817004e 0x2d0c04c80ed0eb2)) (q (w 0x1f1414680090022 0x2b72001c0010e8a 0x3640b8a9f06ba 0xcc0058015009d) (w 0x2d0c004800d00f6 0xb04009400b8022 0x3ec04080ab04f6 0x3401a800b011e))) (q (q (w 0x2d0c04c800300f6 0x412001c0090022 0x118c00a883d0236 0x1e3c01a8465003e) (w 0xd6426780270162 0xc151868f054a 0x1f140048b430132 0x1f1405780010022)) (q (w 0xe00880250002 0x23a005c5a7001d 0x47408c846315f6 0x2c00a400d806a) (w 0x69c01a809d001a 0xc142828900a6 0x445a180990012 0xc01280068007)))) (q (q (q (w 0xb5404940038022 0x2d0c00180d7002e 0x6400140078022 0xb4a004c0111686) (w 0x124293835d15ba 0x13e4004853705e2 0x1c04c80df035e 0x445a1800301ba)) (q (w 0x142d580508007 0x25fa003c0010006 0x400180050b56 0x1e744d289ec8013) (w 0x194411a89ef055e 0x16ac3e288e90fbe 0x40af8003000a 0x146c4cb841a8017))) (q (q (w 0xc0c00586630b32 0x1cb443d86e3101a 0x13c430082570012 0x23a43ac8007006e) (w 0x142d587c500c2 0x26f2003c0010006 0x16ac3e284f110da 0x29240008003000a)) (w 0x142d587c5000e 0x23a42a780010006 0xcb0006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h50 h52 h58 h59 h61 h64 h76 h114 h120 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z1252 121),Z2203,Z3384⟩,⟨(R u65 Z396 65),Z1468,Z2362,Z3896⟩,⟨Z682,(R Z1745 u114 114),Z2633,(R Z4015 u76 76)⟩,⟨Z951,(R u70 Z1951 70),(R u121 Z2932 121),Z4112⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1303,Z2233,Z3578⟩,⟨Z454,Z1500,Z2411,Z3924⟩,⟨Z739,Z1794,Z2729,Z4034⟩,⟨Z1034,(R u71 Z2003 71),(R (R Z3100 u116 116) u123 123),Z4132⟩⟩,⟨⟨(R Z189 u76 76),Z1365,Z2260,Z3715⟩,⟨(R Z525 u76 76),Z1572,Z2431,Z3958⟩,⟨(R u65 Z834 65),Z1843,(R u120 Z2783 120),Z4058⟩,⟨(R u70 Z1091 70),(R u121 Z2098 121),(R (R Z3236 u59 59) u64 64),(R Z4160 u126 126)⟩⟩,⟨⟨(R u71 Z308 71),Z1391,(R Z2327 u125 125),Z3854⟩,⟨(R Z627 u69 69),(R u65 Z1673 65),Z2479,Z3987⟩,⟨Z907,(R Z1900 u69 69),Z2844,Z4080⟩,⟨(R u71 Z1146 71),Z2160,Z3320,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1260 121),(R Z2220 u123 123),Z3417⟩,⟨(R u65 Z408 65),(R Z1479 u125 125),(R Z2381 u126 126),Z3902⟩,⟨(R u7 Z703 7),Z1754,(R (R Z2644 u116 116) u123 123),(R Z4020 u76 76)⟩,⟨Z983,(R u7 Z1967 7),(R u121 Z2943 121),Z4117⟩⟩,⟨⟨Z88,Z1317,Z2237,Z3615⟩,⟨Z474,(R (R Z1530 u96 96) u126 126),Z2415,(R Z3935 u126 126)⟩,⟨(R u32 Z758 32),Z1800,Z2738,Z4043⟩,⟨Z1041,Z2016,(R u61 (R u57 Z3110 57) 61),(R Z4138 u126 126)⟩⟩,⟨⟨(R u70 Z273 70),(R Z1374 u123 123),(R Z2271 u76 76),Z3722⟩,⟨Z550,Z1578,(R Z2456 u64 64),Z3964⟩,⟨(R u50 Z854 50),(R Z1849 u116 116),Z2824,Z4063⟩,⟨(R u70 Z1099 70),(R u121 Z2106 121),(R (R Z3258 u123 123) u125 125),(R Z4167 u126 126)⟩⟩,⟨⟨(R u71 Z312 71),Z1403,Z2332,Z3861⟩,⟨(R u6 Z650 6),(R u65 Z1684 65),Z2484,Z3996⟩,⟨Z926,(R u6 Z1920 6),Z2849,Z4085⟩,⟨(R u71 Z1153 71),Z2165,Z3333,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1291 u25 25) u58 58),Z2224,Z3439⟩,⟨Z421,(R u32 Z1485 32),Z2387,Z3910⟩,⟨(R u71 Z720 71),Z1775,(R u52 (R u50 Z2650 50) 52),(R Z4024 u76 76)⟩,⟨Z998,(R u71 Z1988 71),(R u121 Z2976 121),Z4122⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1321,Z2241,Z3620⟩,⟨Z493,(R u32 Z1535 32),Z2420,Z3941⟩,⟨(R (R Z791 u76 76) u96 96),Z1827,(R Z2748 u125 125),Z4048⟩,⟨(R Z1051 u69 69),(R u120 Z2043 120),(R u61 (R u57 Z3117 57) 61),Z4144⟩⟩,⟨⟨(R u70 Z277 70),Z1379,Z2276,Z3757⟩,⟨Z610,(R Z1583 u96 96),Z2462,(R Z3975 u126 126)⟩,⟨Z873,Z1880,(R u120 Z2835 120),Z4069⟩,⟨Z1105,(R (R Z2138 u41 41) u58 58),(R (R Z3263 u123 123) u125 125),Z1105⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z1422 u76 76) u96 96),Z2342,Z3868⟩,⟨(R u70 Z664 70),(R u50 Z1701 50),(R u121 Z2525 121),Z4000⟩,⟨Z933,(R u70 Z1938 70),(R u120 Z2900 120),Z4102⟩,⟨Z1163,Z2169,Z3352,Z1163⟩⟩⟩,⟨⟨⟨Z35,Z1296,Z2228,Z3569⟩,⟨Z437,(R u32 Z1494 32),Z2401,Z3918⟩,⟨(R u71 Z729 71),Z1783,(R u52 Z2657 52),(R (R Z4030 u76 76) u126 126)⟩,⟨(R Z1002 u116 116),(R u71 Z1997 71),(R (R (R Z3075 u58 58) u59 59) u64 64),Z4127⟩⟩,⟨⟨Z141,(R (R Z1346 u25 25) u59 59),Z2252,Z3707⟩,⟨Z519,(R u32 Z1541 32),Z2425,Z3948⟩,⟨(R u65 Z824 65),Z1834,Z2753,Z4053⟩,⟨(R u6 Z1074 6),(R u120 Z2054 120),(R u61 (R u57 Z3124 57) 61),Z4155⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1385,Z2317,Z3762⟩,⟨Z618,(R (R u32 Z1610 32) u64 64),Z2471,(R Z3980 u76 76)⟩,⟨(R Z895 u114 114),Z1886,(R u120 Z2839 120),(R Z4075 u126 126)⟩,⟨(R u7 Z1127 7),Z2147,(R u120 Z3307 120),(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1428,Z2356,Z3878⟩,⟨(R u70 Z674 70),Z1730,(R u121 Z2532 121),(R Z4011 u126 126)⟩,⟨Z942,(R u70 Z1946 70),(R u120 (R Z2907 u116 116) 120),Z4107⟩,⟨(R Z1210 u96 96),(R (R Z2194 u41 41) u59 59),Z3376,(R Z1210 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1255 121),Z2214,Z3390⟩,⟨(R u65 Z399 65),(R Z1476 u125 125),Z2366,Z3897⟩,⟨Z686,Z1746,(R (R Z2641 u116 116) u123 123),(R Z4016 u76 76)⟩,⟨(R u52 Z958 52),Z1952,(R u121 Z2933 121),Z4113⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1307,Z2234,Z3579⟩,⟨Z457,Z1512,Z2412,Z3928⟩,⟨Z746,Z1795,Z2732,Z4036⟩,⟨Z1035,(R u71 Z2004 71),(R (R Z3102 u116 116) u123 123),Z4134⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1370 u123 123),Z2261,Z3716⟩,⟨Z528,Z1573,Z2433,Z3960⟩,⟨(R u65 Z837 65),(R Z1846 u116 116),(R (R Z2804 u114 114) u126 126),Z4060⟩,⟨(R u70 Z1093 70),(R u121 Z2100 121),Z3246,Z4161⟩⟩,⟨⟨(R u71 Z309 71),(R u32 Z1392 32),(R Z2328 u125 125),Z3858⟩,⟨(R Z628 u69 69),(R u65 Z1676 65),Z2480,Z3988⟩,⟨Z913,(R Z1901 u69 69),Z2845,Z4081⟩,⟨(R u71 Z1148 71),Z2161,Z3321,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1261 121),(R Z2221 u123 123),Z3432⟩,⟨(R u65 Z411 65),(R Z1480 u125 125),Z2382,(R Z3904 u76 76)⟩,⟨(R u7 Z706 7),Z1760,(R (R Z2645 u116 116) u123 123),(R Z4021 u76 76)⟩,⟨Z988,(R u7 Z1976 7),(R u121 Z2944 121),Z4118⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1318,Z2238,Z3616⟩,⟨Z481,(R (R Z1531 u96 96) u126 126),Z2416,(R Z3936 u126 126)⟩,⟨Z769,Z1803,Z2742,Z4045⟩,⟨Z1043,Z2022,(R u61 (R u57 Z3111 57) 61),Z4139⟩⟩,⟨⟨(R u70 Z274 70),Z1375,(R Z2272 u76 76),Z3724⟩,⟨Z551,Z1579,(R Z2458 u64 64),Z3968⟩,⟨(R u50 Z860 50),(R Z1850 u116 116),(R Z2828 u56 56),Z4065⟩,⟨(R u70 Z1100 70),(R u121 Z2107 121),(R (R Z3259 u123 123) u125 125),(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z313 71),Z1405,Z2335,Z3863⟩,⟨(R u6 Z651 6),(R u65 Z1685 65),Z2485,Z3997⟩,⟨Z928,(R u6 Z1921 6),Z2850,Z4087⟩,⟨(R u71 Z1155 71),Z2166,Z3337,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1292 u25 25) u58 58),Z2225,Z3563⟩,⟨Z424,Z1488,Z2388,Z3911⟩,⟨(R u71 Z723 71),Z1777,(R u52 (R u50 Z2651 50) 52),(R Z4026 u76 76)⟩,⟨(R Z999 u116 116),(R u71 Z1991 71),(R u121 Z2982 121),Z4123⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1322,Z2242,Z3683⟩,⟨Z512,(R u32 Z1538 32),Z2421,Z3942⟩,⟨Z792,Z1829,(R Z2750 u125 125),Z4049⟩,⟨(R Z1053 u69 69),(R u120 Z2045 120),(R u61 (R u57 Z3118 57) 61),(R Z4145 u126 126)⟩⟩,⟨⟨(R u70 Z278 70),(R u32 Z1380 32),Z2304,Z3758⟩,⟨Z612,(R Z1585 u96 96),Z2464,(R Z3976 u126 126)⟩,⟨Z876,Z1881,(R u120 Z2836 120),Z4071⟩,⟨Z1110,(R (R Z2140 u41 41) u58 58),(R u120 Z3295 120),Z1110⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z1424 u76 76) u96 96),Z2343,Z3874⟩,⟨(R u70 Z667 70),(R u50 Z1707 50),(R u121 Z2528 121),Z4004⟩,⟨Z935,(R u70 Z1940 70),(R u120 Z2901 120),Z4103⟩,⟨(R u120 Z1193 120),Z2170,Z3372,(R u120 Z1193 120)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1298,Z2229,Z3572⟩,⟨Z440,(R u32 Z1496 32),Z2406,Z3920⟩,⟨(R u71 Z730 71),Z1784,(R u52 (R u50 Z2661 50) 52),(R Z4031 u76 76)⟩,⟨(R Z1003 u116 116),(R u71 Z1999 71),Z3094,Z4129⟩⟩,⟨⟨Z161,(R Z1347 u59 59),Z2254,Z3708⟩,⟨(R Z521 u76 76),(R u32 Z1543 32),Z2427,Z3950⟩,⟨(R u65 Z828 65),Z1836,(R u50 Z2770 50),Z4054⟩,⟨(R u6 Z1076 6),Z2059,(R (R Z3184 u58 58) u64 64),(R Z4156 u126 126)⟩⟩,⟨⟨(R u71 Z301 71),(R u32 Z1386 32),(R Z2323 u125 125),Z3763⟩,⟨Z619,(R (R u32 Z1612 32) u64 64),Z2472,Z3982⟩,⟨(R Z896 u114 114),Z1889,(R u120 Z2840 120),Z4076⟩,⟨(R u71 Z1139 71),Z2155,(R (R Z3313 u96 96) u126 126),(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1456,Z2357,Z3880⟩,⟨(R u70 Z676 70),(R Z1742 u114 114),(R Z2537 u114 114),(R Z4012 u126 126)⟩,⟨Z945,(R u70 Z1947 70),(R u120 (R Z2908 u116 116) 120),Z4108⟩,⟨(R u121 Z1246 121),(R Z2195 u59 59),Z3378,(R u121 Z1246 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1257 121),(R Z2217 u123 123),Z3412⟩,⟨(R u65 Z402 65),(R Z1477 u125 125),Z2368,Z3898⟩,⟨(R u7 Z691 7),Z1748,(R (R Z2642 u116 116) u123 123),(R Z4017 u76 76)⟩,⟨Z978,Z1958,(R u121 Z2934 121),Z4114⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1312,Z2235,Z3613⟩,⟨Z466,Z1513,Z2413,Z3930⟩,⟨(R u32 Z749 32),Z1798,Z2733,Z4039⟩,⟨Z1037,Z2005,(R (R Z3103 u116 116) u123 123),Z4135⟩⟩,⟨⟨(R u70 Z271 70),(R Z1371 u123 123),Z2263,Z3718⟩,⟨Z534,Z1575,Z2435,Z3961⟩,⟨Z840,Z1847,Z2806,(R Z4061 u126 126)⟩,⟨(R u70 Z1095 70),(R u121 Z2102 121),Z3247,(R Z4165 u126 126)⟩⟩,⟨⟨(R u71 Z310 71),(R u32 Z1393 32),Z2329,Z3859⟩,⟨(R u6 Z644 6),(R u65 Z1679 65),Z2482,Z3992⟩,⟨Z916,Z1905,Z2846,Z4082⟩,⟨(R u71 Z1150 71),Z2163,Z3328,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1263,(R Z2222 u123 123),Z3434⟩,⟨(R u65 Z412 65),Z1481,Z2383,Z3906⟩,⟨(R u71 Z714 71),Z1763,(R Z2646 u123 123),(R Z4022 u76 76)⟩,⟨Z989,(R u7 Z1977 7),(R (R (R u121 Z2945 121) u123 123) u125 125),Z4120⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1319,Z2239,Z3618⟩,⟨Z484,(R (R Z1533 u96 96) u126 126),Z2418,Z3938⟩,⟨(R (R Z786 u76 76) u96 96),Z1804,Z2745,(R Z4046 u126 126)⟩,⟨Z1045,(R Z2034 u56 56),(R u61 (R u57 Z3112 57) 61),Z4141⟩⟩,⟨⟨(R u70 Z275 70),(R u32 Z1376 32),(R Z2274 u76 76),Z3749⟩,⟨Z552,(R Z1581 u96 96),(R Z2460 u64 64),Z3970⟩,⟨(R u50 Z863 50),(R Z1851 u116 116),(R u120 Z2833 120),Z4066⟩,⟨(R u70 Z1102 70),(R u121 Z2109 121),(R (R Z3260 u123 123) u125 125),(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1410,Z2340,Z3864⟩,⟨(R u6 Z653 6),Z1687,Z2486,Z3998⟩,⟨Z929,(R u6 Z1923 6),Z2858,(R Z4088 u126 126)⟩,⟨(R u71 Z1156 71),Z2167,Z3339,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1293 u25 25) u58 58),Z2226,Z3564⟩,⟨Z431,(R u32 Z1492 32),Z2389,Z3912⟩,⟨(R u71 Z726 71),Z1778,(R u52 Z2655 52),(R Z4027 u76 76)⟩,⟨(R Z1000 u116 116),(R u71 Z1993 71),(R (R Z2998 u114 114) u126 126),Z4124⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1344 u25 25) u59 59),Z2250,Z3689⟩,⟨Z513,(R u32 Z1539 32),Z2422,(R Z3944 u76 76)⟩,⟨(R u1 Z795 1),Z1830,(R Z2751 u125 125),Z4051⟩,⟨(R Z1055 u69 69),(R u120 Z2049 120),(R u61 (R u57 Z3122 57) 61),Z4146⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1381 32),Z2306,Z3759⟩,⟨Z613,(R u32 Z1590 32),Z2466,Z3977⟩,⟨Z882,Z1883,(R u120 Z2837 120),Z4072⟩,⟨(R u7 Z1116 7),(R (R Z2141 u41 41) u58 58),Z3296,(R u7 Z1116 7)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z1426 u76 76) u96 96),Z2345,Z3875⟩,⟨(R u70 Z668 70),(R u50 Z1710 50),(R u121 Z2529 121),Z4006⟩,⟨Z937,(R u70 Z1941 70),(R u120 Z2905 120),Z4104⟩,⟨(R u120 Z1196 120),(R (R Z2191 u41 41) u59 59),Z3373,(R u120 Z1196 120)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1300,Z2230,Z3574⟩,⟨Z442,(R u32 Z1497 32),Z2409,Z3921⟩,⟨(R u71 Z732 71),Z1786,(R u52 (R u50 Z2662 50) 52),Z4032⟩,⟨Z1031,(R u71 Z2000 71),Z3097,(R Z4130 u126 126)⟩⟩,⟨⟨Z164,Z1350,Z2255,Z3710⟩,⟨(R Z522 u76 76),Z1547,Z2429,Z3952⟩,⟨(R u65 Z830 65),Z1838,(R u50 Z2771 50),Z4055⟩,⟨(R u70 Z1086 70),(R u121 Z2093 121),Z3211,Z4157⟩⟩,⟨⟨(R u71 Z302 71),(R u32 Z1387 32),(R Z2325 u125 125),Z3823⟩,⟨Z622,(R (R u32 Z1613 32) u64 64),Z2474,Z3984⟩,⟨(R Z897 u114 114),Z1892,(R u120 Z2841 120),Z4078⟩,⟨(R u71 Z1142 71),Z2156,Z3317,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1460,Z2359,Z3881⟩,⟨(R u70 Z677 70),(R Z1743 u114 114),Z2594,Z4013⟩,⟨Z947,(R u70 Z1949 70),(R u120 (R Z2910 u116 116) 120),Z4110⟩,⟨(R u121 Z1249 121),Z2198,Z3380,(R u121 Z1249 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1258 121),(R Z2219 u123 123),Z3415⟩,⟨(R u65 Z405 65),(R Z1478 u125 125),(R Z2379 u126 126),Z3901⟩,⟨(R u7 Z694 7),Z1751,(R Z2643 u116 116),(R Z4018 u76 76)⟩,⟨Z982,(R u7 Z1965 7),(R u121 Z2942 121),Z4115⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1316,Z2236,Z3614⟩,⟨(R Z468 u76 76),(R (R Z1529 u96 96) u126 126),Z2414,Z3934⟩,⟨(R u32 Z755 32),Z1799,Z2736,Z4042⟩,⟨Z1039,Z2011,(R u61 (R u57 Z3106 57) 61),Z4137⟩⟩,⟨⟨(R u70 Z272 70),(R Z1372 u123 123),Z2266,Z3719⟩,⟨Z540,Z1576,Z2439,Z3962⟩,⟨Z845,(R Z1848 u116 116),Z2823,Z4062⟩,⟨(R u70 Z1097 70),(R u121 Z2104 121),Z3257,Z4166⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1394 32),Z2330,Z3860⟩,⟨(R u6 Z648 6),(R u65 Z1682 65),Z2483,Z3994⟩,⟨Z925,(R u6 Z1918 6),Z2847,Z4084⟩,⟨(R u71 Z1152 71),Z2164,Z3331,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1269,Z2223,Z3437⟩,⟨Z417,(R u32 Z1482 32),Z2385,Z3908⟩,⟨(R u71 Z717 71),Z1774,(R u52 (R u50 Z2649 50) 52),(R Z4023 u76 76)⟩,⟨Z994,Z1979,(R u121 Z2975 121),(R Z4121 u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1320,Z2240,Z3619⟩,⟨Z490,Z1534,Z2419,Z3940⟩,⟨(R (R Z790 u76 76) u96 96),(R u52 Z1818 52),(R Z2747 u125 125),Z4047⟩,⟨Z1048,(R u120 Z2040 120),(R u61 (R u57 Z3116 57) 61),Z4142⟩⟩,⟨⟨(R u70 Z276 70),Z1378,(R Z2275 u76 76),Z3756⟩,⟨Z553,(R Z1582 u96 96),(R Z2461 u64 64),Z3974⟩,⟨Z872,Z1852,(R u120 Z2834 120),Z4068⟩,⟨(R u70 Z1103 70),Z2117,(R Z3262 u123 123),(R u70 Z1103 70)⟩⟩,⟨⟨Z315,Z1416,Z2341,Z3866⟩,⟨(R u70 Z661 70),Z1698,Z2487,Z3999⟩,⟨Z931,(R u70 Z1935 70),(R u120 Z2893 120),Z4089⟩,⟨Z1158,Z2168,Z3341,Z1158⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1295 u58 58),Z2227,Z3566⟩,⟨Z433,(R u32 Z1493 32),Z2394,Z3916⟩,⟨(R u71 Z727 71),Z1780,(R u52 Z2656 52),(R Z4029 u76 76)⟩,⟨(R Z1001 u116 116),(R u71 Z1994 71),Z3052,Z4126⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1345 u25 25) u59 59),Z2251,Z3696⟩,⟨Z516,(R u32 Z1540 32),Z2424,Z3946⟩,⟨(R u65 Z821 65),Z1832,(R Z2752 u125 125),Z4052⟩,⟨(R u6 Z1069 6),(R u120 Z2051 120),(R u61 (R u57 Z3123 57) 61),Z4153⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 Z1382 32),Z2311,Z3760⟩,⟨Z616,(R (R u32 Z1609 32) u64 64),Z2469,Z3978⟩,⟨(R Z894 u114 114),Z1884,(R u120 Z2838 120),Z4074⟩,⟨(R u7 Z1118 7),(R Z2143 u58 58),(R u120 Z3298 120),(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z1427 u76 76) u96 96),Z2353,Z3876⟩,⟨(R u70 Z673 70),Z1721,(R u121 Z2531 121),Z4010⟩,⟨Z939,(R u70 Z1944 70),(R u120 (R Z2906 u116 116) 120),Z4105⟩,⟨(R u120 Z1202 120),(R (R Z2193 u41 41) u59 59),Z3375,(R u120 Z1202 120)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1301,Z2231,Z3575⟩,⟨Z443,Z1499,Z2410,Z3922⟩,⟨Z735,Z1789,(R u52 (R u50 Z2663 50) 52),Z4033⟩,⟨Z1032,(R u71 Z2002 71),(R (R Z3099 u116 116) u123 123),Z4131⟩⟩,⟨⟨(R Z188 u76 76),Z1353,Z2257,Z3713⟩,⟨(R Z524 u76 76),Z1571,Z2430,Z3956⟩,⟨(R u65 Z832 65),Z1840,(R u120 Z2782 120),Z4057⟩,⟨(R u70 Z1089 70),(R u121 Z2096 121),(R u61 Z3227 61),Z4159⟩⟩,⟨⟨(R u71 Z303 71),(R u32 Z1388 32),(R Z2326 u125 125),Z3824⟩,⟨Z625,(R u65 Z1670 65),Z2475,Z3986⟩,⟨Z898,Z1895,Z2843,Z4079⟩,⟨(R u71 Z1144 71),Z2159,Z3319,(R u71 Z1144 71)⟩⟩,⟨⟨(R u1 Z370 1),Z1466,Z2360,Z3883⟩,⟨(R u70 Z679 70),(R Z1744 u114 114),Z2632,Z4014⟩,⟨Z950,(R u70 Z1950 70),(R u120 (R Z2911 u116 116) 120),(R Z4111 u126 126)⟩,⟨(R u121 Z1251 121),Z2201,Z3382,(R u121 Z1251 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
