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
private def s2108728 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139653412798566) (lf 286739) (lf 286739)) (lf 12282388627) (lf 66526963769431) (lf 3383707)) (node (lf 139273) (lf 105016045559963) (lf 69825498701915) (lf 3514795)) (node (lf 6241394717) (lf 5704851525) (lf 127008761233574) (lf 13422878792)) (node (lf 1384489) (lf 6375989319) (lf 134155586912434) (lf 126455112319016))) (node (node (lf 565253) (lf 9002839869819446395028) (lf 136903762043093) (lf 3490073)) (node (lf 14161240211) (lf 4094074909) (lf 140202699612375) (lf 3359103)) (node (lf 12819095707) (lf 118211393167559) (lf 1071986469458690250) (lf 17046757502)) (node (lf 102815948431523) (lf 14027432137) (lf 1040491) (lf 116560447045686))) (node (node (lf 900799099506311300) (lf 855785096552530070) (lf 122610379350219) (lf 3506487)) (node (lf 1237015) (lf 4228309023) (lf 12986944728738600517664) (lf 12214902838)) (node (lf 11476967587) (lf 972891882211819716) (lf 16040943823) (lf 14362484822)) (node (lf 12684992677) (lf 1531272257522401300) (lf 140753327849660) (lf 116561655005256))) (node (node (lf 385041) (lf 66524279119897) (lf 123709890977997) (lf 3424597)) (node (lf 84628054252200188107210772) (lf 4228358177) (lf 15504007363) (lf 16643981317)) (node (lf 1368103) (lf 1679437) (lf 16040960209) (lf 12482723864)) (node (lf 12819226791) (lf 1540282755513507862) (lf 17249067233) (lf 123159664394326)))) (node (node (node (lf 1597573) (lf 1482805) (lf 66526426882073) (lf 3195149)) (node (lf 1187977) (lf 105015911276699) (lf 69825498701855) (lf 3309935)) (node (lf 10537361557) (lf 117111747322053) (lf 843849) (lf 14362402902)) (node (lf 3288670247) (lf 14966989007) (lf 2007253) (lf 100067638165556))) (node (node (lf 1613957) (lf 1396149973103861798) (lf 123709622493385) (lf 3211569)) (node (lf 46732801122323) (lf 12685107381) (lf 140202699579599) (lf 1089543)) (node (lf 14966841503) (lf 127008023109831) (lf 1071985919098699946) (lf 11275477032)) (node (lf 129205167022243) (lf 14698586323) (lf 876603) (lf 128655075131446))) (node (node (lf 9887797121271134814212) (lf 1515577) (lf 122610245066955) (lf 3375425)) (node (lf 47832447000599) (lf 105015911309487) (lf 141302345490653) (lf 14227767301)) (node (lf 15235080355) (lf 972891882211819656) (lf 16040911023) (lf 15033573472)) (node (lf 1433647) (lf 121510330785941) (lf 8523604031) (lf 126457259802696))) (node (node (lf 9961593105864873607174) (lf 66524279021593) (lf 14832853205) (lf 3408215)) (node (lf 10404224882845128286226) (lf 1441185969377509408) (lf 1053968771877191842) (lf 1187847)) (node (lf 88859811084653856798556166) (lf 13758980293) (lf 140753462198480) (lf 14630469656)) (node (lf 1450033) (lf 122609976533143) (lf 17249018081) (lf 139652339056726)))) (node (node (node (lf 1335443) (lf 11363464596172608667668) (lf 48933972287513) (lf 3162383)) (node (lf 1543675923) (lf 855787295844221082) (lf 140202833862875) (lf 3424633)) (node (lf 12684861589) (lf 47833655337027) (lf 991305) (lf 15033491552)) (node (lf 6789194545579406164104) (lf 16040714443) (lf 206716306915384) (lf 119858847760436))) (node (node (lf 581639) (lf 105015777091763) (lf 1008925627905638600) (lf 3375413)) (node (lf 46732801187861) (lf 12685058205) (lf 9371954918371161194654) (lf 1187973)) (node (lf 2214830105) (lf 1646665) (lf 15906726093) (lf 12215001142)) (node (lf 1053944579064422562) (lf 14430134467) (lf 17248985309) (lf 116560715481146))) (node (node (lf 1286277) (lf 3825655849) (lf 990912328639266970) (lf 3522881)) (node (lf 100615985488019) (lf 140200551866527) (lf 141302345474265) (lf 14630469637)) (node (lf 3557072931) (lf 129206375243971) (lf 131407411994831) (lf 15704662122)) (node (lf 7449468967) (lf 9003002018649834406084) (lf 141304358756543) (lf 117661971955796))) (node (node (lf 1302663) (lf 136901614280873) (lf 15101305045) (lf 3391835)) (node (lf 102815008776339) (lf 14161584323) (lf 7449927719) (lf 11274616839)) (node (lf 127005338443943) (lf 14832771277) (lf 140753461969072) (lf 16643981336)) (node (lf 11879686313) (lf 999917878962077846) (lf 3187075) (lf 136354072559706)))) (node (node (node (lf 1089541) (lf 103915996881045) (lf 66526963769369) (lf 3277079)) (node (lf 10403111059) (lf 1548349) (lf 123710025162911) (lf 3187075)) (node (lf 4228128799) (lf 56630687948871) (lf 131407546245291) (lf 15704580202)) (node (lf 828759099802173576) (lf 1712209) (lf 140754200461528) (lf 136351522422836))) (node (node (lf 1630343) (lf 105015642841239) (lf 1117015867454554312) (lf 3522869)) (node (lf 117110136348821) (lf 4228341807) (lf 1843297) (lf 11275378728)) (node (lf 123156108116112) (lf 119310502125765) (lf 1957999) (lf 13422960712)) (node (lf 11611234469) (lf 8043744303020015894674) (lf 15906611389) (lf 126456320278586))) (node (node (lf 1679517) (lf 3825639465) (lf 53332555767885) (lf 3211601)) (node (lf 963857191810515078) (lf 1144019321196298414) (lf 9445746397716005126304) (lf 15435874309)) (node (lf 99517413499043) (lf 129207314800843) (lf 140203773452495) (lf 17046839422)) (node (lf 16040468655) (lf 9003002017000365523092) (lf 140754602934462) (lf 128657088397396))) (node (node (lf 1695903) (lf 136351858458792) (lf 14832803997) (lf 3375457)) (node (lf 981871590655615122) (lf 14161633475) (lf 131407143297191) (lf 12214255623)) (node (lf 127005875364007) (lf 1695823) (lf 2007219) (lf 116559507521576)) (node (lf 12148170915) (lf 48934106603593) (lf 3416479) (lf 136354475212896))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136355146301546) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12550824099) (lf 53332287348761) (lf 3178761)) (node (lf 270353) (lf 103916399648923) (lf 53332690001999) (lf 3391845)) (node (lf 4093878293) (lf 5704884293) (lf 130857387475110) (lf 14227767303)) (node (lf 26940786663461) (lf 7449731143) (lf 2040053) (lf 128654135607336))) (node (node (lf 1122437) (lf 9002857884217955877012) (lf 123709622509769) (lf 3522841)) (node (lf 7748434236364146507923) (lf 11658617006051033448476) (lf 122610245099679) (lf 3383707)) (node (lf 14966579355) (lf 127007486189767) (lf 1071986469458690218) (lf 196625)) (node (lf 129204227498147) (lf 15101206729) (lf 1040475) (lf 119858981978166))) (node (node (lf 237585) (lf 828762948696850582) (lf 122610379350171) (lf 3522871)) (node (lf 30238247673875) (lf 8523341879) (lf 12986944728738332016672) (lf 12482723845)) (node (lf 15235063971) (lf 7969930299079227113608) (lf 16040943791) (lf 14630469649)) (node (lf 15906218149) (lf 12544200349672429617172) (lf 134156258083004) (lf 117661166649416))) (node (node (lf 647185) (lf 3825541145) (lf 15101305051) (lf 3490133)) (node (lf 84628054252196339615170568) (lf 11806195463340117327904) (lf 15504007331) (lf 16644087928)) (node (lf 56628540153895) (lf 5436448837) (lf 16040960177) (lf 13422362648)) (node (lf 16040452263) (lf 1540279456911376406) (lf 17249067257) (lf 126458199326806)))) (node (node (node (lf 1204359) (lf 1387141674337476644) (lf 66526963769429) (lf 3244301)) (node (lf 1319057) (lf 105015911211163) (lf 69825364451415) (lf 3252619)) (node (lf 12684861595) (lf 918844288368394372) (lf 843817) (lf 14630469639)) (node (lf 3288670217) (lf 16040730831) (lf 2007221) (lf 102266661453876))) (node (node (lf 73735) (lf 1396149973103861782) (lf 136904298930389) (lf 3244337)) (node (lf 29139004497941) (lf 12685107373) (lf 140202699579551) (lf 1106053)) (node (lf 8191210140627843104918) (lf 7896134315035445444742) (lf 1941613) (lf 12080021521)) (node (lf 837765199746654370) (lf 14295916739) (lf 745531) (lf 136351656640566))) (node (node (lf 1286289) (lf 3825655861) (lf 999920078253867210) (lf 3408193)) (node (lf 47832446984211) (lf 105015911309471) (lf 141302345490649) (lf 14228168788)) (node (lf 12013887651) (lf 972891882211803272) (lf 17114718415) (lf 15435874321)) (node (lf 3288719399) (lf 121510599237781) (lf 1720444884026638398) (lf 128656283091016))) (node (node (lf 1302673) (lf 101717107974313) (lf 121510733455517) (lf 3424599)) (node (lf 102815008792731) (lf 1441184869865881632) (lf 565285) (lf 1187975)) (node (lf 100616656707747) (lf 14832738507) (lf 140753462198448) (lf 15033171992)) (node (lf 3288703017) (lf 999917878962176198) (lf 2105569) (lf 123159932829786)))) (node (node (node (lf 1597587) (lf 103916265447603) (lf 66526426865689) (lf 3211535)) (node (lf 10134659219) (lf 855787295844155546) (lf 123710025195679) (lf 3449251)) (node (lf 14832345237) (lf 47834058006599) (lf 991273) (lf 15435874311)) (node (lf 828759099802173604) (lf 14966972615) (lf 141303956283609) (lf 123157382692916))) (node (node (lf 1122439) (lf 101717107957927) (lf 1117015867454570708) (lf 3391797)) (node (lf 99516339626131) (lf 851282596235411612) (lf 9371954918371161129118) (lf 196613)) (node (lf 6509830173) (lf 40136939708425) (lf 15906726061) (lf 12482723857)) (node (lf 1417261) (lf 14430134419) (lf 17248919773) (lf 117660227125306))) (node (node (lf 1417349) (lf 3825655833) (lf 999919527894007962) (lf 3547567)) (node (lf 118209782145171) (lf 140200551833775) (lf 9445746397716005191888) (lf 14630821978)) (node (lf 3557105701) (lf 129207314784459) (lf 131407411994799) (lf 16643981329)) (node (lf 7449600047) (lf 8117540287063797563540) (lf 140203773386943) (lf 119860995244116))) (node (node (lf 1433735) (lf 101717040857256) (lf 15101305037) (lf 3277149)) (node (lf 120409073901723) (lf 15235326147) (lf 61029808136231) (lf 11275395112)) (node (lf 127005875314855) (lf 15906480325) (lf 140753327751344) (lf 17046683672)) (node (lf 797232803100295312) (lf 999917328870719638) (lf 3195139) (lf 139652607492186)))) (node (node (node (lf 73733) (lf 6936804533563976614036) (lf 66526426767385) (lf 3375385)) (node (lf 12013723795) (lf 4094124085) (lf 140202833862863) (lf 3195259)) (node (lf 6375858207) (lf 98531217785703672605851654) (lf 130307900334251) (lf 16643981319)) (node (lf 828759099802157192) (lf 12396576851988690042896) (lf 140754200461496) (lf 139650057355316))) (node (node (lf 40134926082057) (lf 100617327796375) (lf 1794139) (lf 3359031)) (node (lf 810733704834072708) (lf 4228341791) (lf 53332690018337) (lf 12080021509)) (node (lf 1335331) (lf 119311039013063) (lf 13503516619794991923246) (lf 14227767313)) (node (lf 12684992683) (lf 1744981) (lf 140753864851676) (lf 128655343566906))) (node (node (lf 1679533) (lf 3825639449) (lf 53332555767837) (lf 3342673)) (node (lf 963870385950048390) (lf 1144019321196298398) (lf 9445746397715736690848) (lf 15436128358)) (node (lf 99517413531813) (lf 129207314768067) (lf 140203773452463) (lf 11274616856)) (node (lf 11745452199) (lf 9003002018649834291348) (lf 140203706269886) (lf 136353669906516))) (node (node (lf 1695919) (lf 1531963) (lf 8265136760400524181660) (lf 3408225)) (node (lf 981886983952629915) (lf 15235375299) (lf 130857387704518) (lf 12214919222)) (node (lf 6715398561535624495238) (lf 5436465227) (lf 1859795) (lf 117659019165736)) (node (lf 12148170899) (lf 66526426882133) (lf 3449251) (lf 139653010145376))))) (node (node (node (node (node (lf 1204357) (lf 139653681234026) (lf 1204357) (lf 1204357)) (lf 12550824083) (lf 66526426882121) (lf 3211529)) (node (lf 401425) (lf 103916399583387) (lf 69825498701911) (lf 3211631)) (node (lf 6241361941) (lf 117111478853827) (lf 1071983720075411622) (lf 14228185172)) (node (lf 2751782949) (lf 7449862223) (lf 16712114389) (lf 136350717116456))) (node (node (lf 1220741) (lf 9002857885867424645268) (lf 136904298930391) (lf 3162395)) (node (lf 1220629) (lf 103916399665325) (lf 140202699612367) (lf 3441023)) (node (lf 12819095703) (lf 127008023060679) (lf 1071986469458493610) (lf 1187864)) (node (lf 129205167038635) (lf 8265082710607389065360) (lf 1040443) (lf 123157516910646))) (node (node (lf 368657) (lf 855785096552431766) (lf 121510733439179) (lf 3277117)) (node (lf 47830433718291) (lf 69823216705591) (lf 12986944727638820388896) (lf 12483338298)) (node (lf 11476983971) (lf 936859236700815496) (lf 17114718439) (lf 14630920282)) (node (lf 15906349229) (lf 119311307530437) (lf 2089087) (lf 119860189937736))) (node (node (lf 385055) (lf 8120639529) (lf 123709890977949) (lf 3539285)) (node (lf 84628054252200188107210760) (lf 1441185969646010416) (lf 15772442819) (lf 17046683653)) (node (lf 56628540137507) (lf 6241787981) (lf 17248936145) (lf 14227767320)) (node (lf 16040583343) (lf 12617996333166656798742) (lf 17249067233) (lf 128657222615126)))) (node (node (node (lf 1335431) (lf 1387141674337476628) (lf 53332287332377) (lf 3260685)) (node (lf 1450129) (lf 102816351084699) (lf 69825364418591) (lf 3375481)) (node (lf 14832345243) (lf 954875284410613892) (lf 8121016361) (lf 14630838362)) (node (lf 101716168335525) (lf 13893198023) (lf 16443416757) (lf 116560312827956))) (node (node (lf 188423) (lf 1396146674501730326) (lf 136903762026697) (lf 3260721)) (node (lf 46731190542357) (lf 12685107357) (lf 9371954918371161194702) (lf 1187845)) (node (lf 1318945) (lf 8486430125394151096454) (lf 1941739) (lf 12080783412)) (node (lf 1053937981860438178) (lf 14295916691) (lf 1702429935492874298) (lf 139650191573046))) (node (node (lf 1417361) (lf 31339772813337) (lf 999920078253867162) (lf 3440961)) (node (lf 47832447049751) (lf 140200551866551) (lf 123710025179297) (lf 14362001413)) (node (lf 15235113123) (lf 129206509478091) (lf 17114718383) (lf 15436226662)) (node (lf 4228259887) (lf 119311307415701) (lf 141304358887647) (lf 136352864600136))) (node (node (lf 1433745) (lf 136901614297269) (lf 14832853197) (lf 3490135)) (node (lf 102814874558611) (lf 13356277955) (lf 195720318058532) (lf 196615)) (node (lf 127004935774371) (lf 15906480331) (lf 130857723101360) (lf 15435874328)) (node (lf 11215841098488869093392) (lf 999917878962176150) (lf 17249018081) (lf 126458467762266)))) (node (node (node (lf 1597603) (lf 101716973740181) (lf 66526963769417) (lf 3293455)) (node (lf 10403094675) (lf 846779546229620890) (lf 123710025162959) (lf 3506553)) (node (lf 14832607389) (lf 56630687899719) (lf 598057) (lf 15436144742)) (node (lf 792726454291169416) (lf 16040714439) (lf 136905641107641) (lf 126455917625396))) (node (node (lf 1237127) (lf 105015777091751) (lf 1117012018962530504) (lf 3424565)) (node (lf 117108525670547) (lf 1564735) (lf 9371954918370892693662) (lf 1089560)) (node (lf 6509830169) (lf 5436416009) (lf 1941709) (lf 12483436602)) (node (lf 3288703013) (lf 14698569923) (lf 17248788669) (lf 119859250413626))) (node (node (lf 1679493) (lf 8120639543) (lf 1810525) (lf 3227975)) (node (lf 118209782210711) (lf 140200551833759) (lf 8302034753247350751392) (lf 15033171973)) (node (lf 3557138469) (lf 120410416439491) (lf 140203773485263) (lf 16644186232)) (node (lf 11879702695) (lf 9003002018649834406036) (lf 140754603065566) (lf 123159530176596))) (node (node (lf 1695879) (lf 136351858475188) (lf 15101304989) (lf 3342685)) (node (lf 120409073868947) (lf 13624729795) (lf 131407143526599) (lf 12080021511)) (node (lf 127005338427555) (lf 15906611405) (lf 2007267) (lf 102265856147496)) (node (lf 12282405043) (lf 1777753) (lf 3219847) (lf 126458870415456)))) (node (node (node (lf 172037) (lf 9002857885867424759972) (lf 123709622509781) (lf 3408153)) (node (lf 14161207443) (lf 33539064504349) (lf 140202833862815) (lf 3219847)) (node (lf 12819112095) (lf 118210990497987) (lf 130307900137643) (lf 16644104312)) (node (lf 102816082665643) (lf 14027448521) (lf 1153058410180837560) (lf 102266795671606))) (node (node (lf 79791760605864921497911300) (lf 105015642742935) (lf 12765570287955624935450) (lf 3408183)) (node (lf 954848892909928580) (lf 8523341883) (lf 12986944728738600517712) (lf 12080685108)) (node (lf 2617548835) (lf 114912455614601) (lf 16040943847) (lf 14228267092)) (node (lf 15906218155) (lf 1531274456747122756) (lf 140753864851644) (lf 136351925076026))) (node (node (lf 918828892453732484) (lf 8120639541) (lf 12839352759550854397980) (lf 3375445)) (node (lf 18143619768341) (lf 1144019321196232862) (lf 9445746396616225063072) (lf 15704342533)) (node (lf 774711505958748292) (lf 981897982156300482) (lf 9372022478413690945710) (lf 12080021528)) (node (lf 12819226795) (lf 1761367) (lf 17249067257) (lf 139652204838996))) (node (node (lf 927837191354318982) (lf 105016045559987) (lf 1826911) (lf 3440993)) (node (lf 981886983818403986) (lf 1613893) (lf 130857387704486) (lf 12483354682)) (node (lf 8486285992611741450374) (lf 5436465223) (lf 1859763) (lf 119858042454056)) (node (lf 12550856883) (lf 48934106603545) (lf 3514795) (lf 128658296356966))))) (node (node (node (node (node (lf 1335429) (lf 139654620758136) (lf 1335429) (lf 1335429)) (lf 6863008549520194945170) (lf 48934106505241) (lf 3178765)) (node (lf 663569) (lf 105015911276715) (lf 69825498701903) (lf 3285391)) (node (lf 6241624093) (lf 117111747289283) (lf 991335) (lf 14362001415)) (node (lf 26940786663433) (lf 14027448519) (lf 16712114357) (lf 139649252048936))) (node (node (lf 1351813) (lf 1499191) (lf 136903762043081) (lf 3211559)) (node (lf 29138736029715) (lf 103916399665309) (lf 140202699612319) (lf 1105925)) (node (lf 14966579351) (lf 127008023044291) (lf 1062978719843958954) (lf 11274616849)) (node (lf 129205167055019) (lf 14430150867) (lf 876635) (lf 126456051843126))) (node (node (lf 630801) (lf 855784546461073558) (lf 121510733373595) (lf 3350935)) (node (lf 47830836387863) (lf 69823216672815) (lf 123710025212121) (lf 13422862408)) (node (lf 12013854883) (lf 972888033719779464) (lf 16040911055) (lf 15033171985)) (node (lf 8707709976289488486564) (lf 119311307530389) (lf 8523735103) (lf 123158724870216))) (node (node (lf 647199) (lf 8120639513) (lf 121510733455565) (lf 3359063)) (node (lf 84628054252200188107194376) (lf 1441185969646010400) (lf 15772442787) (lf 17046741118)) (node (lf 56628540203047) (lf 14027432139) (lf 17248936113) (lf 14362001432)) (node (lf 8781505959783715651750) (lf 122610110881991) (lf 2105593) (lf 136353804124246)))) (node (node (node (lf 1597575) (lf 1387139475112755220) (lf 66526426865737) (lf 3326221)) (node (lf 1712273) (lf 855787295844221098) (lf 123710025195735) (lf 3408249)) (node (lf 10805813397) (lf 1630279) (lf 6912811049) (lf 15033171975)) (node (lf 101716705222823) (lf 14966972619) (lf 2039929) (lf 117659824472116))) (node (node (lf 319495) (lf 11437260579666835849238) (lf 136904298930377) (lf 3309873)) (node (lf 46732801155093) (lf 12685058221) (lf 8265145767599913156766) (lf 1089553)) (node (lf 6509830175) (lf 8486466157489704943750) (lf 15906726061) (lf 12214255633)) (node (lf 1053944578930204834) (lf 14698602707) (lf 17248985325) (lf 109963645616186))) (node (node (lf 1679505) (lf 66524279136309) (lf 999920078253801626) (lf 3506497)) (node (lf 84023517438318590189256710) (lf 140200551866543) (lf 123709890961617) (lf 14362386518)) (node (lf 1351717) (lf 120410282221763) (lf 140203773485287) (lf 15704342545)) (node (lf 4228243495) (lf 121510330671253) (lf 141304358887615) (lf 139651399532616))) (node (node (lf 1695889) (lf 136901614297257) (lf 14832853149) (lf 3539287)) (node (lf 120409073885339) (lf 13624713411) (lf 1892455) (lf 1105944)) (node (lf 100617059377319) (lf 14027432133) (lf 1153052362329948336) (lf 15704342552)) (node (lf 11879702697) (lf 972895731106496662) (lf 3162371) (lf 128657491050586)))) (node (node (node (lf 873787397950718084) (lf 103916265447573) (lf 53332287234073) (lf 3211543)) (node (lf 14161191059) (lf 855786745484361882) (lf 140202833862871) (lf 3539321)) (node (lf 2214846487) (lf 56630687883331) (lf 1925227) (lf 15704342535)) (node (lf 828755251310133384) (lf 16040845519) (lf 141303956054201) (lf 128654940913716))) (node (node (lf 1368199) (lf 105015777091735) (lf 1117015867454570696) (lf 3506485)) (node (lf 117110136283283) (lf 4228341815) (lf 9371950412022486253726) (lf 11274616837)) (node (lf 88521290514576) (lf 114912455614661) (lf 1941677) (lf 13422362641)) (node (lf 4094042157) (lf 14698569875) (lf 16443613405) (lf 123157785346106))) (node (node (lf 1417373) (lf 66524279136281) (lf 53332555817045) (lf 3178833)) (node (lf 819742003734659206) (lf 860289795624386718) (lf 9445746397716005191840) (lf 15033475168)) (node (lf 99517145063587) (lf 129206509461699) (lf 140203773485231) (lf 17046683665)) (node (lf 12819243183) (lf 9002984002601856041108) (lf 140754603065534) (lf 126458065109076))) (node (node (lf 1433759) (lf 136351858475176) (lf 14832804045) (lf 3318163)) (node (lf 837756402579759250) (lf 15235342531) (lf 131407143526567) (lf 12080701492)) (node (lf 127005875298467) (lf 8707854109071898132676) (lf 2007251) (lf 109962437656616)) (node (lf 12550840499) (lf 53332287348821) (lf 3227907) (lf 128657893703776)))) (node (node (node (lf 303109) (lf 9002857885867424759956) (lf 119311441764553) (lf 3424537)) (node (lf 12013756563) (lf 4094074925) (lf 122610245099727) (lf 3416479)) (node (lf 10671579287) (lf 127007083520195) (lf 131407411765419) (lf 17046683655)) (node (lf 129204361732267) (lf 15101206735) (lf 136905573990584) (lf 109963377180726))) (node (node (lf 756683911430455428) (lf 855785096552530086) (lf 122610379350227) (lf 3424567)) (node (lf 954862087519248516) (lf 4228309039) (lf 106389051217826615441096736) (lf 12214255621)) (node (lf 11208532131) (lf 119311039013001) (lf 17114718443) (lf 14362001425)) (node (lf 12685025453) (lf 1531274456747122708) (lf 140753864720572) (lf 139650460008506))) (node (node (lf 253969) (lf 31339638497305) (lf 123709890978005) (lf 3391829)) (node (lf 84626873552489231146975240) (lf 1144019320927797406) (lf 15772475619) (lf 15704563818)) (node (lf 810742502000967812) (lf 1053955576194228418) (lf 17248936173) (lf 12214255640)) (node (lf 16040452267) (lf 1540282755513507910) (lf 2105599) (lf 119861129461846))) (node (node (lf 1187857) (lf 105016045559979) (lf 53332690034775) (lf 3490145)) (node (lf 2214830101) (lf 5704818755) (lf 1071983720075411622) (lf 13422362631)) (node (lf 8486322024707295297670) (lf 6376005711) (lf 1728691) (lf 123156577386536)) (node (lf 12282388643) (lf 53332287348809) (lf 3547567) (lf 136354877866086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6c3f383f70ff1 0x102c1fd87e09013 0x1f4420087d49017 0x1e22404c8091016) (w 0x1f1a405c25504ba 0x1f0a406c401080a 0x203640687e1082a 0xc94407c1730a01)) (q (w 0x204e0b685009023 0x20561d883b3002d 0x184a40bc61300d1 0xc03485f30d3a) (w 0x16c4145844c9033 0x206e2bb85d50bb6 0x112c14585b10bb1 0x129440d839108a6))) (q (q (w 0x16842d387fb0fd6 0xc941f5481b8aee 0x203e2be880e903b 0x17240fc5890b85) (w 0x16fa410c5330a62 0x17742ea48238bbe 0x209e29b805c904b 0x181a414c6a30c75)) (q (w 0x20ae02485ef0d32 0x20b627284e7002d 0x20be272835b0a4d 0x18222f7c5ef0005) (w 0x184c2fac0490bea 0x155c2aa807c8c13 0x1fac2d187fb0c27 0x139c00b80f501e2)))) (q (q (q (w 0x1b5c293852509ca 0x172418c7490e22 0x168c3f582ab06a6 0x16ea419c7490dae) (w 0x148c2ba88358bbe 0x1d24388807d0aae 0x20de3f585a30ff6 0x139c41cc53f0a45)) (q (w 0xd3441b80f1002e 0xaac02e835106d6 0x1d2438886d70216 0x1fac2d187fb1062) (w 0x1fac0778820906f 0xe443fd88310b46 0x1b5c0f2807d0aaa 0x20ee09087490e22))) (q (q (w 0x1f42d182cf0ff5 0x1c441ad83570fd6 0x2084417483d8e92 0x20fe3a486d701de) (w 0x1d2407588211071 0x1fec36b8711105a 0x170a41cc7eb0b46 0x14a2420c5790a5a)) (q (w 0x2104147883b107a 0x43436b8711105a 0x148a41cc83901f2 0x80c147883b0a5a) (w 0x1c444168839002e 0x208429148398dae 0x80c147883b1083 0x20e4077883f002e))))) (q (q (q (q (w 0x1d2438886d7105a 0x20fe2ef85bc9073 0x1fec41085230aea 0x1fac14785a31076) (w 0x20e407a820501da 0x20da076c7490dae 0x42c3a486d71042 0xdb402e483781da)) (q (w 0x20e62918529038a 0x1fec41988211061 0x3d441688390c26 0x3b4085883701e6) (w 0x3b63a487110dae 0x11bc14a857f08a1 0x20c62938821055a 0x5a419c2ad1065))) (q (q (w 0xa5441bc203040a 0x1fac418835b1066 0x1d2438886d70b46 0xaac02e483181da) (w 0x1b5c1a8883b855a 0xab441048438e92 0x5c4218527108b 0xa4c14b8203040a)) (q (w 0x1d2438886d705a2 0x210e41887fb01da 0x184c29186d71089 0x1d2441887fb1086) (w 0x20f400b48478e22 0xa541498203040a 0x210c3098529108e 0x1c4436b88310ff6)))) (q (q (q (w 0x20ea418c0ed0e92 0xb44167807d069a 0x1c4436b88330ff6 0x15f414a82970e92) (w 0x14921a6c0ed1062 0x1b5c1688613108a 0xa5414b87490e22 0xd3407688310afa)) (q (w 0x20f6236805c9077 0x1fac15682ab08a2 0xd3441d87fb0b46 0x20c42bd857d052a) (w 0x3b63a486d701da 0xd361db83b5002d 0x174418c46d08a2 0x1b5c2d187eb055a))) (q (q (w 0x6a40d287490e22 0x20aa142c0ed050a 0x1972415c00302aa 0x14fc290483b8c02) (w 0x177c29f85d69087 0x212626f8580908f 0x212e2fc86330419 0x1fec076827f108d)) (q (w 0x129403e4285850a 0x11bc02e484d894e 0x1c4436b84511062 0x174414848318e92) (w 0x15d42be851b0b7a 0xa442bc85bc909f 0x173628c85d30b9a 0x1734428c52d0a41)))))) (q (q (q (q (q (w 0x1fac2d187fb109e 0x3b40d481a51062 0x16bc29045cd850a 0x146c2c045af8aea) (w 0x184c2ea85af0b86 0x176a143c28705a2 0xa442bc85c30a32 0x14fc3fd4287850e)) (q (w 0x114c28dc7eb0b46 0x20fc3fd45af8b9a 0x173422987eb0b46 0x16cc2ea4613850a) (w 0x168c3fd82870c26 0xa142e684530fd6 0x16bc388874901da 0x184c2d885d48c27))) (q (q (w 0x168c3fd82870b5e 0x1c442e684530fd6 0xa1614280ed0e92 0xa14076828b108d) (w 0x11b41cb844a850f 0x20b4410805d0a42 0x3cc07a80ef00fa 0xa1c3fd85a30fd6)) (q (w 0x1d2438886d7050a 0xa1607681a7034a 0x6a4142834d0a35 0xa1e36b871101da) (w 0x8aa145c83b0ccd 0xa1c428451b8192 0x1132142c2850af6 0x175a143c2910252)))) (q (q (q (w 0xa1428f85af8bbe 0x177c2ea45cd81da 0xb4403e838f0c27 0x69c3a487110b9a) (w 0x173607682850a3e 0x3d4102846f050d 0xd3400b807d00ba 0x1fac1ad835906a6)) (q (w 0x1c4436b85a31066 0x69c0d481a50e92 0x1fea076c28501da 0x1a3a076c0ed0b9a) (w 0x152c2ea42858d3e 0x1fec1a6c5df050f 0xb3c03e884d0b42 0x16843fd871105a2))) (q (q (w 0x1fdc2d387eb0e92 0x206c41f45cd81da 0x6f40ce80f300fa 0x1c442e6828f0522) (w 0x17415585a10ff6 0x11b43a486d708de 0x3b43fb85a70fd6 0x206e2ef85d88b9b)) (q (w 0x12941aa84530512 0x169c3f585a10ff6 0x5c2bf80ed0fee 0x81438886d70406) (w 0x177c3fd43558b9a 0x173607687f70b42 0x20c616882cf00f9 0x2134221819d0525))))) (q (q (q (q (w 0x110c2e685d88887 0x17415583551062 0x1c4436b846d08de 0x1fec2d387eb0e92) (w 0xd5607687f70b42 0x1fdc2d0881b0ff5 0xa0c226444381da 0xdb42dd42838afe)) (q (w 0x15dc14085be86db 0x20c41c8844b089e 0x1d2438884430b9e 0x16843fd85a70fd6) (w 0xd561aa80ed0fee 0x1fac1aa854d1099 0x1fec38887490b4e 0xd5607687f70b42))) (q (q (w 0x1c4442682cf0b5d 0x1d242d387eb06aa 0x3b43fb85a10ff6 0x110c1aa86128887) (w 0x3b43fb85a10ff6 0xd56271801681db 0xe561ca81e500f9 0x110e1d3842107d9)) (q (w 0xfba1b6c36b06d9 0xc9421385010af6 0x173e2f685988b9b 0x20ce0fa826d0485) (w 0x15c2142c2850c65 0x107c1f7483b8a8a 0x1a2c32a484f874e 0x214e19285008cab)))) (q (q (q (w 0x213a42ac20f0d75 0x741074857864a 0xb2403e4859803e 0x216e35686a70596) (w 0x217610081ff002d 0xfca42fc42b0b31 0x1a8c35048618942 0x1b942d186d08d43)) (q (w 0x10741f68497091e 0x9c42cf4863874e 0x1a7c32f48658b0e 0x21a6340863690cf) (w 0x21b6107886b8cc6 0x90a437c5fd0cc5 0x1f2438c1f504d6 0x1642439c4ab0a9a))) (q (q (w 0x197c43ac5f90d1e 0x21e628386d890ef 0x18e243dc1350da9 0x117c226487d8bfe) (w 0x21d643a863290ff 0x220e35d8881841e 0x164243ac8750415 0x18ec30088858d1a)) (q (w 0x222628986b6910f 0xe9c20e849707d9 0xfb42bb85989117 0x20a4318488d892e) (w 0x22462138598911f 0x1614449c4210b31 0x225e2bc859a912b 0x2266010801d0781))))))) (q (q (q (q (q (q (w 0xf4244dc5450bad 0x9b4120489d860e 0x126c1a6489f83ea 0x228e2c3859a9143) (w 0x9ac44448a584da 0xa42444c1f50482 0x128422648a783ee 0x4a416f48a9875e)) (q (w 0x22b62c185989157 0x22be34886930c99 0x1a42312c6990c49 0x1a8c32448b18bf6) (w 0x1a0431046498c76 0x215245ac6951167 0x215600f801d0b0e 0xfb2247c48f07d9))) (q (q (w 0x1a7c31948b78846 0x167245dc64b1173 0x19f245ec26d0b0e 0x198426288bf8bf6) (w 0x96c45186ba8cc3 0x78403e48a38492 0x175c43985d89183 0x230e45c861c90e7)) (q (w 0x21e2462c17310e1 0x1adc35d887102e6 0x13ea43cc26904c2 0x16142e748c7864a) (w 0xff437086d50d92 0x23261fa84090806 0x232e0fe82cd0521 0x209a466c17309f9)))) (q (q (q (w 0x218c36448278a6a 0x142c35b48cf8daa 0x179c2cc486590ca 0x234e2c183f511a3) (w 0x233a431c8630da9 0x234c37084130832 0x232646480c10d9a 0xfb41c9812900f9)) (q (w 0x5bc0b5881507de 0x1aec35b889f1066 0x94c12d82630d7e 0x233e35686a70032) (w 0x1b62330c6610785 0x7e42c084e310ca 0xf5417680b7002e 0x11f4260845507a2))) (q (q (w 0xe9c210844307de 0x83c1e086bb0d92 0x18cc32f867d10aa 0x187430f85f90bf6) (w 0x6c00c813501ce 0x1a9c010801f003a 0xbb42f486d485db 0x1b441d7848e8887)) (q (w 0x109444686e50b46 0xbb622182ed0daa 0x127c1ac80f508a5 0x1b742c0885b105a) (w 0x168440a86c30da2 0x1b940b585a50b46 0x178c44f883303ea 0x96c13186bb0d6e))))) (q (q (q (q (w 0x1a9c00c88cf0b26 0x228c17682530d7e 0x232406086cd05da 0x110e29584ec85db) (w 0x21ea247c5e71149 0x39c44c86c90856 0x17e42fe861d0cc6 0x83c45686330c6e)) (q (w 0x179c00f801d0036 0x96c35f848f0d76 0x32435f848f0d76 0x2202176c8c905da) (w 0x218a247c01f003a 0xf0407386c9026a 0x17e42fe865f0c42 0x7400d868f0d2a))) (q (q (w 0x1b8436685910042 0x99c06088c905da 0x170a276c2ed0dc2 0x226436484690886) (w 0x1a3c2fc865f0d06 0x7c2c582a90b22 0x1b0c36888830042 0x7c00e85a50b46)) (q (w 0x17542aa86dc8043 0x1b0c2f0849b0b52 0xb5416682d300fa 0x39c09a86d51112) (w 0x6c34a85fd0c42 0x1b9435686a7003a 0x7444185910042 0x1b8446480c1003e)))) (q (q (q (w 0x13b406486bf05da 0x13b406486bf10f2 0x8606082ed0dc2 0xf7a176c6a30ccd) (w 0x1a4c33544438516 0xe8c29e856889db 0x164e29f88248a57 0x17ee300866707bd)) (q (w 0x1a3a319c0210d65 0x151427e466b90ce 0x1a9e2a384fa8d07 0x164235bc2550b21) (w 0xc8c27d46c984ba 0x1b56237883c8d9b 0x1dde284850b0eed 0x1ddc3e485150f01))) (q (q (w 0x1f2628a86c68eef 0x1c2240ac5150e71 0x20b601a803907e6 0x136a41ec50f0e01) (w 0x23c3a08749084a 0x15242b848558116 0x109c21787e090b7 0x1f1c21287c290c7)) (q (w 0x11d402e47c390c6 0x1a9a432c37510c7 0xdb41ae46a78652 0x15240ba84fc90f3) (w 0x22060b9819890f7 0x209a04dc09b01ad 0x16242df85bd08f2 0x22261d4844c9107)))))) (q (q (q (q (q (w 0x832446c3450e71 0xc541ef4899815e 0x17be2f885ee913f 0x1ce22f8c2b5051d) (w 0x1d0421188a38a22 0x232605783be914b 0x1cc2467c3f50e4a 0x1642469c19902e6)) (q (w 0x2342b948d584c2 0x181c02448d7811e 0x2342ef883a8c0f 0x16843ac483b811e) (w 0x82a46cc7511076 0x1d3246dc25d0536 0x237e46c88dd8a0e 0xb9a470c5830eaa))) (q (q (w 0x2bc1e048e38536 0x10b4396873d0e4a 0x66c3aa873904e2 0x224283850909d6) (w 0x23960a783f5011a 0x2392473c0ab0419 0x182403448e58cbe 0x17ce34e85f28c13)) (q (w 0x2ae09880ab01c1 0x4c61f1833301c5 0xcce47288d90e99 0x23960fb85a90e69) (w 0x88c2d482a90e69 0xfd41e088e5014a 0x10b439e875111c2 0x186a472c5150e72)))) (q (q (q (w 0x166a31dc63b0d46 0x109c40a48e98bce 0x53c27588e491d7 0x1ca40a9872d0cbe) (w 0x144c3aa44eb8666 0xcce199872909d6 0x324275c2b70455 0x23b60fa873111cb)) (q (w 0x1642477c45507b1 0x1ca40cd88f18492 0x53c04680890a26 0xfd419985f90d1e) (w 0x224137819a91e7 0x2240cd48f5811a 0x169c3a248f7811a 0x1d043ac85d90942))) (q (q (w 0x8a406482b50586 0x1cc43928161045a 0x54c394826f032a 0x9240a7808d0112) (w 0x23ac39448f98b2e 0x1d5447c872d04e2 0xccc2fc863d11e6 0x10bc3a448eb8ea2)) (q (w 0x38401d81350e72 0x88a47dc3f501c6 0x23ec05288fd8552 0x7dc47587410192) (w 0x92430e814f11c2 0x9b439882710e52 0x18f447c872d0e4a 0x1d543a883330bf2))))) (q (q (q (q (w 0x61411448eb91e6 0x1cc44758735056e 0x1cb4138826d0e52 0x18f43a8824911f2) (w 0x23cc3aa83330bf2 0x1d242128740830b 0xb8c392813511da 0x94415b82290306)) (q (w 0x8940fa82990e62 0x39a128c14f0442 0x1c9409a803b04c6 0x109421387490e72) (w 0x17742cd48eb87ea 0x1cc412082dd11f3 0x23ec47680c10192 0x1d04036806b04c6))) (q (q (w 0x1cd412880a511d6 0x54c39687250e52 0x9460a788f70e52 0x9440fb82a90439) (w 0x23dc39481530e5a 0x192c4798755030a 0xccc2fc861d0c7a 0x11420c2c8e1029e)) (q (w 0xf1c009809506be 0xaa405f80bb0796 0x16a42d387350e8a 0x1bc027804b0d62) (w 0x17fc32842518ea2 0xf1e27485808667 0x16422ffc35f08a5 0x16843a8465184ce)))) (q (q (q (w 0x1d52479c75911d7 0x145444648f79146 0x1402446c08f0112 0x5dc28248fb82ee) (w 0x160441d84e891ff 0x44009809703f6 0x16fc1e580bf017a 0x23cc470804b0d62)) (q (w 0x2fe47985df04a2 0x224124825711a5 0x9c42cd4251811a 0x234e176863089d3) (w 0x1cb4064820f07c2 0x1ca413782710e62 0x166c3a682490a16 0x23841fa85e31076))) (q (q (w 0x24064798725030a 0x234044826f1101 0x83c447822a9207 0x9c4398872d0192) (w 0xad4285872904de 0x166c2ec874d0492 0x240423e85e31076 0x1c940c288e111e6)) (q (w 0x223e23f84bc830b 0x15ba480c3010779 0x23c046853f0a5a 0x11ec24b83b8920b) (w 0x4421f804f0096 0x234c10643b9802a 0x1bac04e80d891a7 0x924106409d80d6)))))))) (q (q (q (q (q (q (q (w 0x242606483e0920f 0x1ac02580a101f1 0xefc43589068143 0x5f2435c3fd015e) (w 0x1cc4123826b0a8a 0x1b437583e10192 0x17842dc88d6920f 0x11ec035806f096e)) (q (w 0x242e21f804f0096 0x294057821f0e59 0x21de43b83be921b 0x1c941fd8267121a) (w 0xc322cec59d0eaa 0xc5439c834305e2 0x1cc411a85050e9a 0xf841ef80c9061e))) (q (q (w 0x23c044804f0d62 0xa6c39a490d8af6 0x11f42e9890c921f 0x244632e86010cce) (w 0x241c396829b10d5 0x199c2eb82910e6a 0x11f4488865d0c02 0x1cf42bb857f0b3a)) (q (w 0x1ac4135815c90d7 0x146c3984911809a 0x19b42fe86411222 0x11f415a85d3121a) (w 0x1904115490d8492 0x19b406482b70bfa 0x92448889070e62 0x24342eb82910e6a)))) (q (q (q (w 0x294057872d0446 0x167423e886b077e 0x1c9439e85770afe 0x16741fe87248b3b) (w 0xbb4346459d8e7a 0x242c04e859c90d7 0xee42f084c70142 0x12c21f84b708f6)) (q (w 0x1154037806b009e 0xc0439c409d8e82 0xee609a84c08143 0xefc32f85f90cf6) (w 0x16761fb843f815e 0x1c9233dc153041d 0x1302483c73d0b3a 0x199c30086798cf2))) (q (q (w 0x242e064813507c2 0x1cb445e87310e4a 0x12d41fb85dd120e 0x1154037806b0e92) (w 0x22f639e874108fa 0x22b2221c443077d 0x1a42264c8bd0992 0x4d42c884c1117e)) (q (w 0xfec392869184ce 0x1d5423e84550e92 0x22f639e87410992 0x15c445fc54511b9) (w 0x24361338724920f 0xc3c17e83430141 0x199c32f83df077a 0x1a3434786010bf2))))) (q (q (q (q (w 0x1d541fd890d0b22 0x23c04484c70992 0x1cf43a0847d08aa 0x1ac427083548143) (w 0x2bc39643438dd6 0x241413881850e4a 0x1774285859b0e52 0xcbc1868344830b)) (q (w 0x1bc375804f0d62 0xd12197c08f0112 0x22419782f705e6 0xa2c1de4355811e) (w 0x132618a830107be 0x115426483550e71 0x2843a483f708fa 0x20ec3a6873d0e82))) (q (q (w 0x190204ec09d0b02 0x243a1aac66d0d02 0x2424106873103fa 0x18042fe86670c6e) (w 0x233c057865d0cc6 0xd5447644c98492 0x7dc39887351212 0x1c94264872d03ea)) (q (w 0x1cf43a0874907ee 0x10cc22a88f90492 0x28445e847d013a 0x16c42db88d6813b) (w 0x12da04ec09d0143 0x1ac04e84b508c6 0x34c05e409d80de 0x1942264c04b0d62)))) (q (q (q (w 0x168c3ac45f98826 0x104c05788768bfb 0x18fe349863e8c03 0xd22328c0af041d) (w 0x23c0448325084e 0x233e2f38570917b 0x15b2476c08f011a 0x23c04685710b66)) (q (w 0x243e2838754920b 0x14f42b9874d0bce 0x14b4047808d120a 0x11ea489c8f31223) (w 0x27448984970942 0x225404ec04f0096 0x20ec46e48958bbe 0x225448ac7551227))) (q (q (w 0x1a4620c8690912b 0x12ca48bc1530415 0x1bc035846908e2 0x1ca244ac895013a) (w 0x11c425749198a26 0x274037806b08d2 0x22fc2ed409d912a 0xd7a44ac755013a)) (q (w 0x178c44a451f8a3e 0x246e1d3881c912b 0x8aa33fc6810cfd 0x9443944887910e) (w 0x22fc482425184d2 0x241a134c5a30eb2 0x1d3245fc08f011a 0x17542a289078a12)))))) (q (q (q (q (q (w 0x17f421687390bba 0x11ec04e82690eaa 0x9a63a2804b009e 0x23c04483450869) (w 0xf7c187858f07ba 0xfd434686a30cce 0x11c439e83bd05fa 0x1644347869f0cbe)) (q (w 0x243413483f508aa 0x122c45f875885fb 0x1d1413484d105fa 0xb0c1aa822a85fb) (w 0xd5606482531212 0x17542a281850e99 0x10ac39e85fd0b06 0x1d1404e82fd0eaa))) (q (q (w 0x83217ec26909a2 0x197e331843590d2 0x1d0442a842311ed 0x9a425c84d105fa) (w 0xe9c1f54269813a 0x13462f584da85fb 0x1c92333c66b0779 0x1574482466b8812)) (q (w 0x15cc036806f0a5a 0x2342351c08f011a 0x160242ac2690b12 0x4c00a82f7040e) (w 0x23743aa4869865a 0x20ec2fe485590aa 0x17522fec74510aa 0x11ea41dc5df0a8a)))) (q (q (q (w 0x13c13485fd09a2 0x274047808b0096 0xbdc0a1801684d3 0xf0a268c5810446) (w 0x1bac42e45fd8602 0x27c07b48558d62 0x12e035804b013f 0x217604e88950bb1)) (q (w 0x17fa44ac2c30e61 0x16022ffc0130132 0x140429e823b11c2 0xebc46e8343120a) (w 0x22fe3a080d304d2 0x16042d885b70ae5 0x2341a1832710aa 0x23de13483af011e))) (q (q (w 0x2bc39681f509a1 0x1a54340862101c2 0x16d42fc8267026a 0x22fc47b80a10d46) (w 0x30406984c90e4a 0x244c1d786b10dd6 0x11a439e840b0e82 0x132613484630e92)) (q (w 0x16dc470853d0add 0x2412268c08f011a 0x16c426845b789ea 0xc9c42a85b70b02) (w 0x27426483f311ba 0x13261348741075e 0x14f4291814b0355 0x12c229835f0a5a))))) (q (q (q (q (w 0x16dc0508581106e 0x1bac037804f064e 0x274036804d0d62 0x2374050c269075e) (w 0x134632986428297 0x1cf42058255110d 0xfcc060889508d2 0x1cc41d7809d0296)) (q (w 0x1d6413484630e92 0x52e3a084c91226 0x246a264c63f0455 0x22b43aa45b1883e) (w 0x52c3aa85e70296 0x187e349861e8b6f 0xcb2310c5dd1159 0x1bc17a80a18142))) (q (q (w 0x1d542db84270dd6 0x20ba321c7410296 0x20dc42e88f30a5a 0x114c0258289051a) (w 0x1ac437585810c86 0x9a43a083af013a 0x12e0a587550b06 0x1bc02582f70141)) (q (w 0x1d542db84270dd6 0x17fa025c7410296 0x1bc027834309be 0xa2628487388143) (w 0xd0e2db828d884e 0x12c1f980a10e9a 0x1d041d7814b0eaa 0x1d52050c09d04d2)))) (q (q (q (w 0xd0e3a0814b0686 0x8ec1a185010e99 0xfcc05085810136 0x52c3aa85830096) (w 0x1ac3758741075e 0x2342025c269013a 0x7f42c040a18b06 0x8ee29e84fa8297)) (q (w 0x1a8c1a1c91111b1 0x61405045b78bce 0xd0c3a6804b0b6e 0x9a4234873d0b06) (w 0x23aa1a1c90f0097 0x20ec48287590a7a 0xd0e04e83430e9a 0x16de012802907b1))) (q (q (w 0x17fe0128111104d 0x190e3f8842d0f89 0x1dda351c2ef06bd 0xbcc2c0820704de) (w 0xf141858013002a 0x1ffc2cc859b085a 0x1f2a417c0290412 0x169c40148378b4e)) (q (w 0x21563218837085a 0x1fc2308c6990c21 0x166434cc8030b4e 0xab4417850910aa) (w 0x14d42ef8029104e 0x151429f8589106a 0x21562848836905f 0x10b442a85090c85))))))) (q (q (q (q (q (q (w 0x16a43dc46438d32 0x1ff441382ad0d33 0x20bc1ed86430db6 0x14fc2c488350bfe) (w 0x42c22846438a8a 0xa43518827105f 0x14d42c483a907b2 0x162432188350bfe)) (q (w 0xd7a321c53f0a96 0x2156226844f05f2 0x16a43d8484d909a 0x160c41a8827055a) (w 0x190c3ed87d90d96 0x21a41f946438a7e 0x21a609283f290bb 0xefa44ac71d00f9))) (q (q (w 0x1f1432984570cca 0x42c106884d0c72 0x1c043b18827015e 0x152c29f86c70f86) (w 0x20d429a82990a9a 0x142431cc3f50b06 0x160c2cd82490b32 0x12ac2ec484d8bbe)) (q (w 0x166245fc07d1062 0x178c2a2874d051a 0x178c046808f0ae2 0xdc42dd428d8b06) (w 0x230c10648eb874a 0xec09a80af01ce 0x1c4437987050dde 0x9cc169807d0e02)))) (q (q (q (w 0xe9201dc2490412 0x15ac2b888c38a6a 0x9bc16b81d711ef 0xfd421084270076) (w 0x12a4255859b0b32 0x178c2ea85d7092e 0xee14c828d0b06 0xaca475c56111d5)) (q (w 0x16ec2b98115037e 0x2bc32f83bc920b 0x1fb43fa876d08ae 0x151414c8301109a) (w 0x163c32183f50c72 0x16e4159810b1152 0x10944758905038a 0x166c2cc8249084e))) (q (q (w 0x152c104858307ba 0x18e62f1828d0076 0x190e012802907ad 0x5ea426c5e30b31) (w 0x138c01b81e1046a 0xf9c2cd84fb0a06 0x1ddc2a2883b0bae 0x18842c185e31122)) (q (w 0x7bc2a6857082f7 0x1c5428487009153 0x20de41b87c491d7 0x24163e085090fad) (w 0x198c057829b0869 0x14241de87b90eda 0x10d648288370602 0x10d2331c4a90699))))) (q (q (q (q (w 0x16fc22a859b0492 0x2244310863907ea 0x22fa21ac5e30b06 0xb3c2eb462191d6) (w 0x10d431086398a9a 0x178c2c18891051a 0x178c2c188930cc6 0x14940078878886b)) (q (w 0x175c01d827f1062 0x178c296853f107e 0xee331828d0b06 0x140c310c0371181) (w 0x16642eb84ab07ce 0x160c2f185451076 0x10d21f3c663051a 0x217201dc3e70076))) (q (q (w 0x153403e82d5024a 0x17642ea882d1062 0x82401d84a1075e 0x160c448828d07ba) (w 0xee1f386630bc6 0x1e2a21ac8910eed 0x166c13887970b52 0x164c418803b02f6)) (q (w 0x1f425585e30b06 0x23da0bdc663051a 0x15340eb85d5092e 0x160c448828d02f6) (w 0x178c43986630bc6 0x8a20bdc663051a 0x224441e428d856e 0x178c2c184e90de6)))) (q (q (q (w 0x5ec38a803b0dee 0x44405e403b87ce 0xaca0bdc221043a 0xf7a1f3c05900b6) (w 0x198e24184c306fa 0x218a416c4810d21 0x11dc02e483188e6 0x138c47d483788f2)) (q (w 0xb6c03b82d8907b 0x42c1b6805c85b3 0x16fc444844b038a 0x8fa16dc3a908d2) (w 0x42c41c485d82e6 0x1f5a431c297051e 0x22d407248738a0e 0x22d61d785809127))) (q (q (w 0xa3a45fc31d07d5 0x3243b248c18352 0x23de22a84c091d7 0x8a247dc14102bd) (w 0xa482c1cd0396 0x122c1ef45f38be6 0x74c0e882289223 0x74e279822883a3)) (q (w 0x6b2489c4970bb1 0x1844034491b837a 0x24762c585bc8c23 0xa4248fc1a5051d) (w 0x1a4c31a49218246 0x147628e84508c6b 0x15ca349c24d0a35 0x16f2491c56b0716)))))) (q (q (q (q (q (w 0x96c17349258a5a 0x10244844927826a 0x102406488869253 0x1a8e1b486a2910f) (w 0x57a0aec02702b9 0xa4185415f804e 0xc36014830c8617 0x5fa0bec03702f9)) (q (w 0xd406d417f806e 0x36601a80d881b7 0xe5206bc03501ad 0xcc02043958072) (w 0x4e604581388083 0x4da01fc033007d 0x2340f941378116 0x2f601280bc83e7))) (q (q (w 0xe9205dc0250175 0xe419643a5811e 0xcae01c832a865b 0x230a04dc0350135) (w 0x6e447d48c3811e 0xf600d803c91f7 0xc6a1cdc0870735 0xbc0b4431b8062)) (q (w 0x7b604281ec82d3 0x1b22067c02d019d 0x93c24746c98802 0x123e271887a849f) (w 0x2aa274c58709d1 0x95c44340ab84b6 0x6162c1818490f7 0x122001c5f70005)))) (q (q (q (w 0x182c02445f78c1a 0x12630780488c17 0x16b2034c61500d1 0x1a0433645ad8d36) (w 0x183e32986228c1b 0x16b230ac69f0ce1 0x1a2c00145ad8d3a 0x188e343862c8007)) (q (w 0x1a22fbc6870bed 0x191c02440698cee 0xd601a80168093 0x5a03ac075002d) (w 0xdc00b40338066 0xe601c8016806f 0x5a038c071002d 0x1bac00b407380e6))) (q (q (w 0x191e38680168c5b 0x5a329c6fd002d 0x1c5400b466d8de6 0x19de37780168ce3) (w 0x5a340c6f7002d 0x1c6400b46878e02 0x1a6e39080168d17 0x5a34ec71d002d)) (q (w 0x1bec00b469f8e22 0x1bbe38280168dd7 0x1f200bc709002d 0x3403e400b8016) (w 0x3e007807c801b 0xf203ec6ab00f9 0x10201ec0810056 0x8c01f40418046))))) (q (q (q (q (w 0x1aae01388fa807f 0x18b2019c0230065 0x1ac403e462d8d62 0x191e369864680fb) (w 0x19b2329c6c50ca5 0x1b6c338466d8d72 0x19de35a86768ce3 0x1a1a340c6bd0d01)) (q (w 0x1b7c34546878d8e 0x1a6e373869a8d17 0x1a7a34ec6e30d39 0x1b04375469f8dae) (w 0x1bae36586ee8da7 0xbaa00bc6cf002d 0x14a2377c13504c6 0x245a379c521037a))) (q (q (w 0x7040ae425984b2 0x141237bc221043e 0x89237dc039006e 0x1dc237ec027004a) (w 0x1c063fc87e70806 0x1c1634f8401002d 0x1c2620084190ecd 0x1daa386c0d30481)) (q (w 0x1c2638487e10812 0x1c463b480c90f45 0x1c560028007040d 0x7e42c081430439) (w 0x1c7627084fa8e33 0x1f32380c7090e01 0x105e3fc8771082e 0x1c863e384190ec5)))) (q (q (q (w 0x1c8420a841b0ed5 0x49c06c4417882e 0xeac27285808e43 0x1d403884b4910f) (w 0x12c403c84ac91f7 0x139c0fc8580895b 0x9c01282208963 0x24ae09180f6922f)) (q (w 0x24b601c803507dd 0x2102497c8210a41 0x5d428248418352 0x24c6289878682eb) (w 0xf92499c12301f1 0xbdc1f749358192 0x67c2924937925a 0x1fa423f87f29273))) (q (q (w 0x12143ef493b8ff6 0x122c3f0493d8902 0x24ee49d893d0fd6 0x24f62d285a30f69) (w 0x1dd212cc29b04b1 0x24c440347758a26 0x2506289877c927f 0xef24a1c5130ef5)) (q (w 0x1daa4a2c4590606 0x1d9a4a3c3fd07ee 0x16ac3f94949881a 0x144c3f8494b8b4a) (w 0xbb409a8678929b 0x1e0628987808cf3 0x3c005800d0c8d 0x20c26147458e8a))))))))) (q (q (q (q (q (q (q (q (w 0x14b42dd494f810e 0x11ea4a9c45512a3 0x17ec3464955822a 0x1d2c38986088bf7) (w 0x256620688c892af 0x17d24adc0af10da 0xe6a4aec45b08b2 0xbbc41746578cae)) (q (w 0x10b41b9830b00ba 0x11a42db83d507b2 0x20be0e283a90b06 0xdb422880951255) (w 0xb6c417811100ba 0x16ec0e283a90b6e 0xb6e2c184690b7e 0x16f2417c38f0d45))) (q (q (w 0x144c403492b9042 0x1a26344853a92bf 0x2586007800b006d 0x1e1c3ee82db12bd) (w 0x252c13d85a50eb2 0x257e058820c85b7 0x258e14d812f05cd 0x2bc49388bb0419)) (q (w 0x259620585909177 0x25824b3c0a910ed 0x1a6a4b4c1770652 0x1eb24b5c1ff0402) (w 0xa6c45d496d856e 0x201c2c1895092df 0x1a5c4ac88d508aa 0x19ec31b887d10de)))) (q (q (q (w 0x1dcc206825f015e 0x16942d48787100a 0x5140d5425f85b6 0x19ee4ae895885b7) (w 0x97e12f85a50ff5 0x1e6a4b8c48507c1 0x97e12f89738b4a 0xefa4bac38307bd)) (q (w 0x144c38d40a98152 0x18dc45980e292ef 0x25ee289875292f3 0x7400d802101c5) (w 0x93e12786be92fb 0x1a7235fc41911a9 0x34336497f801a 0x260e1d383d69303))) (q (q (w 0x1a024c2c4010fd1 0x1cb4005800f001a 0x262609a82e6930f 0x239a4c5c4190b21) (w 0x19fc4a7429d853a 0x2ea473c5910d2a 0x14124c6c109012a 0xd94260498f82f2)) (q (w 0xc9c38e43658986 0x7fc27385808e3b 0x264e14d89269323 0x33a4cac25b12dd) (w 0x107c1e849978122 0x4142604999874e 0xc441ef41058266 0x179c2d2893e9337))))) (q (q (q (q (w 0x26341ec425f84be 0xbbc1b4830a933b 0x98c09a82e886d3 0x2076211881c933f) (w 0xf8a4d0c0490cb5 0xfaa4d1c031005a 0x23c26d49a58aee 0xe9c1ea49a78116)) (q (w 0x26ae2c484711353 0x22c047809d09b9 0x1b2c23883da813b 0x269a26ec0250052) (w 0x10bc2cc409d813a 0xea422f83d4934f 0x173e2c185ce935b 0x1aca44cc25b1131))) (q (q (w 0x6c319885912f2 0x2bc071401b803a 0x18ce4358590803b 0x8324bcc3fb07c1) (w 0x104c05788d5050a 0x26be2f585be850b 0x26c6012802907b5 0xd24d9c53d09f9)) (q (w 0x8324dac00d001e 0x9bc0cb49b7814e 0xc441f149b982e6 0x8ac0e7822c8623) (w 0xe0408d88169377 0x26f601885f50703 0x20aa11dc4df0475 0x2c34f482b82a2)))) (q (q (q (w 0x1eda34fc749001a 0x16ac3db49bf81da 0xb0430849c181da 0x246a4e1c22b1376) (w 0x2716453829503ba 0x271e14881bb052d 0x232231ec84b0c79 0x43414a484b87fa)) (q (w 0x200428587869393 0x27361d183489397 0xff4057865f0781 0x274622b8958939f) (w 0x183c11582e101c1 0x274e32e86651052 0x275615782b100b9 0xc5e18b83191031))) (q (q (w 0x1b524d4c41d1351 0x161c37e85bf0096 0x133408e85d893af 0x23e209bc139026e) (w 0x183448444cd8af2 0x23e6064822b0c82 0x15fc2bc84210c85 0x1af40fb865293b3)) (q (w 0x38411580af056e 0x1c002860f09a2 0xb5a4edc2530012 0x9f40f2844d0242) (w 0x11fc41285d90c8e 0x24003800508fa 0x15e42ee85bf0afe 0x1c5410984cc84fb)))))) (q (q (q (q (q (w 0x277e3e4866c93bb 0x4d448489db0cdd 0x1b0413e86770192 0xfdc0048007000a) (w 0x1b5c2bf85b70d96 0xaca13ec5790d9e 0x9f40fa89db83fa 0x14c02885dd0b7e)) (q (w 0xe3c228427d8af2 0xaf44ca86b493c3 0x7d40fe86810d8a 0x1b2c0048007000a) (w 0x1b9c2bc857f0b6e 0x1ad24f1c6d704fa 0x278c360848506aa 0x15fc2db86cb07ee))) (q (q (w 0x1b9c36786d70af2 0xa2c4ac427d84fa 0x1ad44acc3f71212 0x1f4090845293c7) (w 0x17642a6854b06be 0x2402a88250b26 0x142433849e58afe 0x27962f189e493cf)) (q (w 0x121423f86e70c8e 0x24003800508fa 0x27ae2a5807c93d3 0x176441281e505a2) (w 0x19e444f49ed8bba 0x10b41fa86c70cee 0x19c44f2847b0c86 0x240038055000a)))) (q (q (q (w 0x11542bf857900a2 0x20942a286d713d2 0x27960f084fc8cf3 0x1425285ab0c8d) (w 0x27be3628009000e 0xfdc33b824911f1 0x1c544ee86cb13ae 0x12bc16984690d82)) (q (w 0xad409489ef00fa 0x177436b89e900a6 0x1400380090cf2 0x1f24ebc6cf04fa) (w 0x275c2eb83970a9a 0x1b3c13e86790bba 0x1413789de93bb 0x15e42cd8009000e))) (q (q (w 0x8b40b1866c93bf 0x1334064824904e2 0x13444ef86c10e2a 0x1b1c33b889f0cde) (w 0x11ec321842d07ea 0x15433889dd094e 0x27a42bf857900a2 0x1b3c13e86790dae)) (q (w 0x1400380090bba 0x15f4119850093bb 0x175c2a289dc8467 0x279a4ebc5dd13ae) (w 0x175c1cb832b0a02 0x8b41158161056a 0x324484866f09a2 0x10b41fa86c70cee))))) (q (q (q (q (w 0x15fc2bc857d0c86 0x19e42ee86d713d2 0x9f400280070012 0x1b3c4eb81fd0d82) (w 0x1b2a266c4cd0492 0x1a0436084cd13c6 0x11544eb81f703fa 0x1c00489e904fa)) (q (w 0x133636786d7000a 0x7f434089590d81 0x24003800503ee 0x1b4c0fa86bc8cf3) (w 0x7d41aa86c093af 0x9bc0a9866c93bb 0x2774340820712b6 0x1c00286770cf2))) (q (q (w 0x9244f484550012 0x19e636b86cb07ee 0x1b4c36d830f0465 0x14484889f07be) (w 0x8ce1fa8009000e 0x227e23485a30c8d 0x1c004827d0cf2 0x1b3c26686e7000a)) (q (w 0x9f42bc88e884fb 0x9f42f4889684fb 0x8c428d86c0899b 0x122c37385d9056a) (w 0x166426386770466 0xef432e882905da 0x11542bc83f90602 0x118c32384cd0492)))) (q (q (q (w 0x17a40028009000e 0x9f423886cb0d9e 0x8cc4d386868467 0x15e40048007000a) (w 0x1b9a119c27d0bd2 0x81c4f683f98b46 0x17a411985bf0426 0x1c002857904fa)) (q (w 0x14c02889da899b 0xa0c323465d8426 0x19741038009099a 0x17a411985bf0426) (w 0x14003857904fa 0x2bc46989088507 0x11f435a84cd87fa 0x1a0432e86c10506))) (q (q (w 0x1c00282490426 0x16dc36586cf0012 0x8cc2df82990afe 0x166c2bc827d0bd2) (w 0x8ce13e85790bd2 0x19da13ec50b0cd9 0x183c073428384b6 0xf0c3308665066a)) (q (w 0x22ec14c85bf08aa 0x4d401d86e70586 0x1f2435c826f0d82 0x19dc36b8301015e) (w 0x109c21282490d8e 0x15e42cc859b07ea 0x2411989d90d96 0xcd62f38005000e))))))) (q (q (q (q (q (q (w 0x1f221e1c57911a1 0x9c433683c3084e 0x8cc0048007000a 0x1f22119c3350d7a) (w 0x8cc44b43358b9a 0x16a436f42338bce 0xb1437385d70a7e 0x1b040fb86c5056a)) (q (w 0x21ec34e42c583ea 0x2400380050466 0x19762a689ea8787 0x7d436083c30d69) (w 0x19c21e1c6cf058a 0x19e62a286618a0e 0x14119869d0baa 0x1baa43dc009000e))) (q (q (w 0x19fc2fc84c111de 0xb9c326864f1162 0xa40128419026a 0x8cc34e857f0af2) (w 0x1ad40048007000a 0x11f424b86d704aa 0x1bf414c83c310f6 0x1a740fa86c10af2)) (q (w 0x2400380050466 0x169436242c5858a 0x7dc16286e70787 0x9741428676858b) (w 0xb1434082330d3a 0x1bf600380050012 0x21ee16882d50e29 0x15342a5849d00f9)))) (q (q (q (w 0x1c5244bc5d70bb2 0x234e03e863905a6 0xd3445084a508f5 0xa4a477c05100aa) (w 0x1f416885d90246 0x1c31c81ad11de 0x16f429685bf00a6 0x168437348ef8af2)) (q (w 0x16f429686df11de 0x1bf414c829b0ca6 0x1416286810af2 0x1bf61dd8009000e) (w 0x19da477c3a30695 0x225c23e86d70d22 0x1154119869d0bb2 0x1c37e86eb07b2))) (q (q (w 0x942bf80050012 0x1ad244bc5790052 0x131c36b895b8d22 0x1a742a585d508fa) (w 0xf6422a86430466 0x2400386fd0dd6 0xa4012857f000a 0x225c43d88d30af2)) (q (w 0x227c1ec42c5858a 0x15e401480250afe 0x240038005098f 0x1bf437582c50dce) (w 0xb160048007000a 0x1a72330c53d0cc1 0x1411986fd8b22 0x231a43dc009000e))))) (q (q (q (q (w 0x144c33648978a7a 0x8cc33c869c913f 0x19e60048007000a 0x1411986610d39) (w 0x1b7a330c009000e 0x1b9c33086df8b42 0x231c00b46618cf2 0x14441fd86db0d0e)) (q (w 0xfd41eb86cb0a0e 0x15f4014802510f6 0x8cc34e857f0af2 0x9240048007000a) (w 0x8a233cc661058a 0x584360887b8586 0x1b6c35c84fd119a 0x1a742be85070a26))) (q (q (w 0x2400380050466 0x198433c868d1052 0x1b12469c2c50492 0x1f432386390b56) (w 0x1c00288a10922 0x175c2ea81290012 0x1b1633088d30dce 0x19c40b38165062d)) (q (w 0x1c141ef830f0a0a 0x1b3c06580cd0d8a 0x15f435786a90032 0x1c00282330d3a) (w 0xbb42ea847d0012 0x20a411481610456 0x8c43608249056a 0x198446986e70bae)))) (q (q (q (w 0x11544ad46c5858a 0x18e438a82130b7e 0x125c25486d700fa 0x8cc34e85790d8a) (w 0x11f40048007000a 0x175c11885d50252 0xb1433088d30dce 0x148a109c6790d1a)) (q (w 0xf5c3754231834e 0x19862ef8212858b 0x941fa840b0589 0x1a742bf85790052) (w 0x2400380050466 0x97412a89d6858b 0x1c00282330d3a 0x131c37346798012))) (q (q (w 0x2400380050cc2 0x19842d286e6898f 0x5944d986da8d8b 0x1a34414822902c2) (w 0x194c0fe86c10586 0x1b9c2d0868b0d8a 0x1a7433c85910cc2 0x17ac36b82c50466)) (q (w 0x14003857d0426 0xa7c10547158012 0xc30588d382aa 0x2c418182ff0e2a) (w 0x1a040548877077a 0x1154362865303ee 0x219c35786a90032 0x19e42c8868f1172)))))) (q (q (q (q (q (w 0x84c2f586d7058a 0x1c00282330d3a 0x2a626386cb0012 0x5540c1890503d9) (w 0xb0c114820b05ca 0x170c34086c10532 0x194c29681f703fa 0x15e42d085a50d16)) (q (w 0x1a3c45c86610dce 0x1a5c199868d1052 0x1b5c16286790b22 0x8cc34e82130bd6) (w 0x2a40048007000a 0x1b9c0fe83c28153 0x18ac05446c58cc2 0xe35480190006))) (q (q (w 0x7dc4ae88d30d01 0x169405486530c52 0x1abc00c82ff077a 0x22e443386610dce) (w 0xb1433c85910d1e 0x1a7410985eb0dae 0x2400380050466 0x1ad2054c4c70d96)) (q (w 0x2a438a80030186 0x1b1436082c30456 0x19e42c8868d1052 0x1b9c2f586d7058a) (w 0x8cc34e82130cc2 0xe0048007000a 0xefa054c1950d71 0x98414240c388aa)))) (q (q (q (w 0x8ce15d89628427 0xc6a130c03d01c5 0x15dc1e942c58caa 0x10ac26e431b9362) (w 0x2400380050dd6 0xe9c32144c78b06 0x18ae1fd85908c53 0xa401188ef0f91)) (q (w 0x19560b081968c87 0xf62322c5f70c89 0x9423486618752 0xd2a33cc5890052) (w 0xa401183a30846 0x164443583e28d8b 0x1ad2482c4090e2b 0x1b1436b495b8822))) (q (q (w 0x256c3438677081a 0x1b160048005000e 0x1b1436783fd0d69 0x109621285ce8d8b) (w 0x260a208c4110bf9 0x17f601480250b0a 0x256e14c85e90b7d 0x2bc1fe865f1191)) (q (w 0xbb445981308cbf 0x273c10686310c6e 0x30a098c3fd015e 0x324125895b13a6) (w 0xff405785830d82 0x30e21286cf098e 0x10bc070812d09ad 0x115431b86871166))))) (q (q (q (q (w 0x197c106813108fa 0x2bc1fe80c3099a 0x1b3c06485e9098e 0x240038005084a) (w 0x26f2061c6c10496 0xf8c22c845b053e 0x83411589bb07c2 0x22e441482ed1192)) (q (w 0x38430e861b10ce 0x92c3578019015e 0x1b040648403026a 0x146447b85ba8263) (w 0x12bc14b8077035a 0x175c32983971266 0x8ac15a82b70bb2 0x13b42ee84d10cfa))) (q (q (w 0xd541f086e70cde 0x1bac33c864708fe 0xf7420180c90262 0x1440048007000a) (w 0x1b04125800300a6 0x160c06186d7026a 0x135e21085fc884b 0x24cc03e81df052d)) (q (w 0x176425084a90956 0x194c37385dd0bae 0x1415a82b70586 0xc0288009000e) (w 0x22cc32745198d82 0x16f429686de8bfb 0x92c45d82990bce 0x135c36585830d82)))) (q (q (q (w 0x5c28c80c30dae 0x140048007084a 0xe5406b83f28c37 0x12842ea85d905a2) (w 0x194c2df847b075e 0x177445d89950532 0x1b2c28c861b0dce 0x160c212801709ae)) (q (w 0x240038055000a 0x1b0412586b100a2 0x24a2061c0c30dae 0x191c1d386cf08fe) (w 0x142c486790b6e 0x147a212c009000e 0x205c22585db06f2 0x17d4250828f075e))) (q (q (w 0x5c14c829f0c8e 0xa1422b845908b6 0x115421286cb0262 0x1abc354801900aa) (w 0x1a34176824b0006 0x30c34e841911aa 0x1b9c16082bf056a 0x1b0415b86530586)) (q (w 0x4c600280070012 0x4c4348847d1035 0x1b0415a82c30dce 0x1c00480c30d3a) (w 0x20ec3734131800a 0x1154348847d0902 0x1bac33c84250c8e 0x58c07386db015e)))))))) (q (q (q (q (q (q (q (w 0x7a40c8866d030e 0x4c411482e902c2 0x20a417688b30666 0x235434686950d2e) (w 0x8c0138419026a 0x1b0410482750496 0x1c00280c30d3a 0xe2c03e41318012)) (q (w 0x176426c82cf05a2 0x16fc2ea82b3026e 0x162423884dd0bc2 0x4de1dd805300a2) (w 0x61e09886d70412 0x23e21c5c47d07f2 0x61c24b86cf0812 0x92c1c585a30dce))) (q (q (w 0x1c00280c30d3a 0x4c436b86c10012 0x77c2f085d6830f 0x1274499807d052e) (w 0x1400180510936 0x4dc21d81310dae 0xad409886d70412 0x2400382b70ca6)) (q (w 0x61c16186e7000a 0x19e432340518d82 0x24003800500a2 0x14430086ca80a3) (w 0x1b0412580c30d3a 0x14600280070012 0x242409e85f30701 0x26ec11683e30622)))) (q (q (q (w 0xbb44db820b0456 0x1a3c34688b91052 0x1b3c46a86c70192 0x26c44d483f50852) (w 0x1414286eb0b12 0x9400480070032 0x26ba09ec6af0d52 0x14422a813d0532)) (q (w 0x30c34e81310dae 0x2400386c10496 0x19541144187800a 0x82413a8023004e) (w 0x54c35c868d1052 0x17e434788b9041e 0x1c00280c30d3a 0x1b2c057824b0012))) (q (q (w 0x77e0c386c10b12 0x17840648913002d 0xb0c17086e701c2 0x1a5445981df056a) (w 0x1b2c05784130bf2 0x115409e81870b12 0x1a7409886d700a2 0x2400380050186)) (q (w 0xc6a028c6c10496 0x23ba061c029004a 0x4c634380290046 0x4f612582b711c5) (w 0x61e2c888af05cd 0x8c01381890151 0x257a054c1e902c2 0x33411541898542))))) (q (q (q (q (w 0x1ad20efc24b0582 0x6b414a405180a2 0xb860f282de850b 0xa5a188c5070d39) (w 0x2a4172431b834e 0xa8409981868153 0x5c428143818802 0x82c0da82e48717)) (q (w 0xa6405441b5853e 0xc01280270446 0x1b0411480510d7a 0x2a602886bd0b16) (w 0x32436d8335002d 0x9c4336867702c6 0x1401385870442 0xc0128009000e))) (q (q (w 0x8ac06080510d7a 0x82e360822902c2 0x17e400b86290dd5 0x1c00280c9066b) (w 0x162c35a86c10012 0x1934458820b0d3a 0x1c002822b0152 0x14435e86c10012)) (q (w 0x103c09886d68153 0x16342c886cb0816 0x4c60048007000a 0x164433b84090669) (w 0x4c40048007000a 0x1b5a098c0510d7a 0x19dc17381350c86 0x88c13882990cda)))) (q (q (q (w 0x4c437185870442 0x18fc268864d0d2e 0x1c00280270152 0x1af400180250012) (w 0x161c37140a980a2 0xc1248255122e 0x4c602886bd0d82 0x2a2105c3fd1211)) (q (w 0x162c35e40a98262 0xadc32988fd00a2 0x1c00280270152 0x1b0400180250012) (w 0x1f2054c0510d7a 0x324117407d8936 0x162c47e43358cee 0xff60018025004e))) (q (q (w 0x2622212c2b51135 0x116632682230532 0x3242cb84250992 0x2400280070cee) (w 0x161c110803b0d9e 0x9401380510d7a 0x1b0409880a90006 0x1b5c21787c8884b)) (q (w 0x9c433680a9084a 0x9401385870442 0x1c02886bd0006 0x1162212c009000a) (w 0x19dc064822f0c7e 0x9c433681630262 0x9401385870442 0x1b0402886bd0006)))))) (q (q (q (q (q (w 0x1400384250ce2 0x143c36341638012 0x2a40b186d7085e 0x161c11082710cda) (w 0x1af40018025004e 0x1c212867100a2 0x5a0b1c009000a 0x1400381630076)) (q (w 0x48c14b41638012 0x176432e853f035a 0xadc32985d70c72 0x1c0028163056a) (w 0x165c36080530012 0x14435e85870442 0x2a40018025004e 0x88c15483c282c7))) (q (q (w 0xc01280270b0e 0x58c37380510d7a 0xadc1fe865282c7 0x1436080510d7a) (w 0x1a721e1c009000e 0x1c00481630a22 0x162c11143fd800a 0xc01280270532)) (q (w 0xe6a028c0510d7a 0x652212c4c506fe 0x1b5a22cc023004e 0x142118677026a) (w 0x13260548009000e 0x58c26ec89f0d39 0x14660048007000a 0x146422c81610669)))) (q (q (q (w 0xff434384c90d9e 0x14417282e703d2 0x1a3434b88290666 0x2a41fa81310b22) (w 0x58c34e83c30d82 0x1460048007000a 0x2a60e781cb05c9 0xfca098c1e102f9)) (q (w 0x5cc0cb416389f2 0x141c36d85130d72 0x5f60288023004e 0x9c4dc41cb8492) (w 0x8820e7c0510046 0xc01280270b0e 0xcd41418680866b 0x1c00281cb0dc6))) (q (q (w 0xf820e5c2490012 0x5f434e428388fe 0x4dc169807c82fb 0x1442d186e705aa) (w 0x2400386790c8e 0x160c474407d800a 0xcd609a80e0826f 0x14004813702f9)) (q (w 0x7a4172417d800e 0xe640f4856c8787 0x116606a824687fb 0x24003800504f9) (w 0x9f4137831084fb 0x1c002805102fa 0x11fc1ef427d8012 0x5541084311862a))))) (q (q (q (q (w 0x3141304155853e 0x181c2fa85ef0c0a 0x98635786a90032 0x1b5a264c8670781) (w 0x39c1a381350846 0x181400b803d064a 0xbfc2fa868704c2 0x54426483030602)) (q (w 0x1445c820f0312 0x8c00480070032 0x6605786af0052 0x9bc34e81cb0b21) (w 0x1c002805102fa 0x22cc00c41898012 0x1ae40c4868f0d2a 0x6613e86db0396))) (q (q (w 0x22b2130c8b9041d 0x9e2211c5e9085e 0x5f410481810142 0x62c17540a18032) (w 0x4d407385bf0532 0x10bc2cb85950dae 0x1a1c46484550142 0x2400380050602)) (q (w 0x5f4104818104f2 0x54c130864b0c3a 0xf040e580af0032 0x640a9886d015e) (w 0x23ba00cc0af0396 0x145436b8687085e 0x19b413c81eb0dde 0x22e4325868f0312)))) (q (q (q (w 0x1400c829f02aa 0xa40118009000e 0x2bc104817d0396 0x2862b084d88033) (w 0x15ec39084fd0b76 0x11c42f583d91352 0x4d415a86d7048e 0x7a417582e5025a)) (q (w 0x9c13c8173032a 0xc01480250046 0x9f436d817d0396 0x1bac2c4820900a2) (w 0x1400480070032 0x10b43e440258c9a 0x73c468866d0053 0x162413e86db004a))) (q (q (w 0x2400380190dd6 0x11c44d74025800a 0x6b42f841898b12 0x6540f481ef05d2) (w 0x14c0118007004e 0x1b6c0b981cb0006 0x1b5c09a805104fa 0x8240be82790312)) (q (w 0x2400c86eb0c9a 0x16fa011c005000e 0x130422a80c30b2e 0x9e36b847f026a) (w 0x8c26b84c70d9e 0x9414c829b0ca6 0x19e4323858902fa 0x2400380190dd6))))))) (w 0x11c67d000a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1466501),(5,927837191354343568),(6,927837191689978000),(7,927848737300267152),(11,963876983758012502),(12,599027134656585753),(13,48382270152709),(14,693273021504043199033845661704),(16,1677910021),(17,15496318937352257314841),(19,3925270116724840586230331109824413923927580697),(20,1121515618522144809),(25,106663500726409),(26,873787398286360708),(27,873790147803627652),(28,896322989347455108),(29,17114800343),(30,145140367032329),(31,11275468937),(32,13422952585),(36,15089778950057228369924),(37,16711917713),(40,1491077),(52,14942214005766452543494),(56,873787398823231620),(57,873794545850138756),(58,932351786366419076),(62,1013427026965987461),(77,100067571908759),(78,140752589619345),(79,837767947586076827),(80,77380071066480321991770272),(84,1441184869865873447),(85,10330573027183562006550),(93,98966516703378),(94,116558702747794),(95,128657424294033),(97,120960776315013),(103,10256777031044749778962),(107,100066162565266),(108,117658348609682),(109,117659959222418),(118,15033917536),(130,12986944728738331598869),(152,1035932928931324066),(155,2039992),(156,15033704604),(158,1441184320042999840),(165,1099002567986733239),(170,1387139475112828948),(174,94569275629730),(175,98967590576290),(177,72241841117653475872006294),(180,10847144907794660253730),(186,8781690634857772081315),(189,604178819028922218022243025028),(190,1507461),(191,1035927981531652258),(194,77078208456342157889560661),(195,4464508416693807546400),(218,11807303349947962138669),(229,1089593),(231,136904701190277),(232,1396176911138742319),(233,93695846661227923003342903),(239,1396163716932083743),(246,1369121227842879528),(249,97318457409704),(261,12617996332616766644249),(265,544982288182976537),(280,8781713157805590405295),(281,11806353088777319522335),(285,15772475590),(295,819721658540924933),(296,1040411236636237849),(300,169328750534697),(303,1144037462735388731),(308,14832844945),(318,1089639),(321,12618009845614873600022),(322,579412764798963876194101248154),(323,140754602934479),(324,13422960743),(325,2810197),(326,1396148323836420134),(334,11363460092572981239833),(354,14647174204573161676866),(364,139650796044470),(365,837765199746654375),(368,1144045709810909342),(374,3383639),(382,999917878962200774),(389,112163609419970),(390,116561924366530),(392,103366958043229176145305673),(395,17115575191167699038926681480905146372),(397,8670825501388973662362),(405,963883583378350274),(406,1035941177416278210),(407,8486466160788374044817),(409,3547457),(410,84628386437721897094529044),(417,1810577),(422,17114579151),(426,4685896381471549480985),(434,12986944728738331992096),(436,13624737989),(438,140753864597707),(448,36573585103540088388100125),(453,1071983718196175017),(458,1076469725167599760),(461,1513254010252525640),(466,1008921229322191048),(476,12986944728738600517657),(481,1441249191698858040),(483,73753109108662251763941538),(499,112712626946228),(508,17046741083),(510,130857722060849),(520,12544200348022356516884),(523,136354475868249),(529,16711950537),(530,7140240105511744186182476296159264),(538,9445854496202361069736),(543,29319919527920164816723993),(545,28413151358217949832331284),(556,7932955736241568268447),(583,15503581347),(598,1144037465621479638),(600,1099007515789009059),(611,136904298242132),(614,232759024658444849163868217369),(616,3547447),(622,1116999371491393682),(628,140754199945385),(629,1396148323836420118),(630,3449175),(653,11437373172956122243097),(654,71637525772793750729613466),(661,9445795944459470119113),(713,140204444573918),(718,29319919527919615060910105),(726,1769983929903431738),(727,17114710206),(728,1040453574143418569),(742,9187518998432269516950),(743,16711950552),(761,14499438098204019703812),(762,14499483139698522718212),(763,14794631044877875544068),(764,206716306890777),(765,1697908742471475270),(766,2629913),(767,130304812687504),(772,1582216129875072045039775274549252),(773,14610163604140780027908),(774,3514711),(775,3547417),(776,14351918195407746891782),(777,17114710238),(778,3416411),(783,3449113),(784,927846537807249552),(785,3285297),(786,3186971),(788,1098997070764351621),(789,1693419986183954488),(790,106663500726417),(793,188574365057080),(794,3449141),(796,140754602647727),(797,2547993),(798,1400652473219588116),(799,3449143),(802,11695578040494670872580),(803,981891382267494490),(804,2629943),(808,11363577186163292930073),(809,873800593164091450),(811,1747441190875791432),(815,27808503967444253914079257),(816,9003002020299101733012),(817,106398090135931332913127456),(819,1697907642959831108),(821,79722713915479),(822,873790697559441448),(824,1035934577795940454),(827,106663500726296),(828,14698586245),(829,7971828802781407846060460454576132),(831,3514721),(833,140203236540582),(835,900826588974825544),(836,14905469169396917846062),(837,1053948976305422442),(840,544988887534764057),(841,11437373172956055117849),(844,126456320319590),(845,1144020968852832382),(846,1116999371088609400),(847,8265069193209423577184),(848,3383679),(849,128656686538949),(851,127008761372879),(853,12080996517),(859,206716306915383),(863,1693419986854780953),(866,8926208085),(868,1693419986855059509),(870,1071983720075485385),(873,873798394140835894),(874,995415925716025476),(885,954869784503271508),(889,1071985919098699949),(891,73751264213560905136619668),(893,71939609680752668994322564),(894,113648177502623100310323256),(896,136354475982937),(898,67707741978670179422249049),(900,123159664599129),(902,7932955736791659724947),(904,981884780365406231),(906,4464508430438373982230),(908,9002956967258451517603),(910,130857387614403),(930,981897980142665818),(954,102265856663610),(955,15436677288),(960,126455112474726),(993,1121515610670022728),(1028,1117015867253227609),(1029,100067638714425),(1030,1008923977697927257),(1031,1040440377856123049),(1032,8523413693780588945577),(1033,1040455772025462947),(1034,13422960681),(1035,14462598659850004201478),(1036,1582191371073917402547305542893572),(1037,17114579134),(1038,8523409194030192017609),(1039,129757137772732),(1040,1067482314773233796),(1041,140204108906684),(1042,140204444598494),(1043,130302598054020),(1044,3383607),(1045,1541626553982344917482255098626052),(1046,4686017983609626648601),(1047,128657827389637),(1048,1013431423737135236),(1049,1121496924677259414),(1050,140204109037788),(1051,995412627181142148),(1052,589330491430522965431245996164),(1053,17114652894),(1054,127006882062499),(1055,140204109037756),(1056,589330491430513954383700557956),(1057,1148547663123988682),(1058,8744815140767158894724),(1059,17114685630),(1060,1099007517198532786),(1061,12544200349122673680409),(1062,140204444647640),(1063,968391031363518614),(1064,130857656139978),(1065,1040455773166575782),(1066,70730351792736862132076698),(1067,1040449725718405270),(1068,169328549208069),(1069,1153048512159940783),(1070,8523251547150365376681),(1071,1153058410180911317),(1072,9408825884121859932310),(1073,4827795385798881102874204657811588),(1074,8744770122362064601220),(1075,3416405),(1076,8191322758108935610527),(1077,3088727),(1079,3514709),(1080,824258248953872534),(1081,126458065264724),(1082,4464508415594027458596),(1083,4464526445387645911060),(1084,9445831963908962345154),(1085,1396185707231764518),(1086,3547445),(1087,8302034752697393627290),(1088,8523224525002375504008),(1089,1153038615212851332),(1090,226507516215352),(1091,1099007515990450354),(1092,999920078253891738),(1093,1148541614467752086),(1094,108864805675049),(1095,106389051208818866430599248),(1096,1153058410180829385),(1097,113944505377854945593835528),(1098,9150512897751291920504),(1099,1058472921193439433),(1100,1387155418501259289),(1101,140754603008190),(1102,73752592536779443454714051),(1104,17114603727),(1105,13422960761),(1106,1013429222901751894),(1107,855787295844245658),(1108,1153061706299465897),(1109,1144036913717887150),(1112,3449209),(1113,3514649),(1114,1099002568590942386),(1115,8302034750498168971414),(1116,3416373),(1117,29319587351403454114734105),(1118,1121523315238314129),(1119,8191327264458147438787),(1120,8670825501939333480611),(1121,1067476271016558792),(1122,1040432131384615062),(1123,1071983720075550921),(1124,12544200349672429494297),(1125,1148521271623344282),(1126,1071983720075288745),(1127,136905171271856),(1128,16712106200),(1129,169328549208109),(1130,1693419986250801177),(1131,17181802641),(1132,15705366673),(1133,1387175209643450404),(1134,15436226681),(1135,15704662137),(1136,16443588753),(1138,11437373171306854801433),(1139,4464548966684518973457),(1141,954810955395948567),(1142,16712056977),(1144,206720602153048),(1145,17047568529),(1146,1121496923871936657),(1149,628941248031083332740756684932),(1150,9002853380618328506516),(1151,8781690634857772146851),(1152,1531274456747122761),(1153,1121523313090568337),(1154,4464503917491957997590),(1155,15436226633),(1156,12617996333166656675865),(1157,29319919527920164950958105),(1158,9731776569),(1159,16644186215),(1160,12618144953603694714950),(1162,17114792081),(1164,11275477113),(1165,1067481766225600674),(1166,140753327587509),(1167,8670825501939333480621),(1168,8228103644170304241823),(1169,140753327743152),(1170,140753864843452),(1171,11806353090426855399449),(1173,77380255524893514437623940),(1174,65289927305004255789858948),(1175,71939757254709656314577028),(1176,139649252049017),(1178,103366625961301252495564825),(1179,562090067762867631467000905860),(1180,8781713157803979694253),(1181,1144037465285902431),(1182,14631256191),(1183,139654621102206),(1184,119858042708058),(1185,117659019452502),(1186,1531277205526192205),(1187,123151275712597),(1188,963823652544626773),(1189,17047437371),(1190,136354072313897),(1191,1585320401457315857),(1192,140753864843484),(1193,140753864843357),(1194,8265136760400524181693),(1195,4665206772184756009858194104090628),(1196,240188780772717486579110027289),(1200,62266099929281262238433412),(1202,1693419986855043128),(1203,36573400640615595303673875),(1204,4685768992811240399326955795775620),(1205,1144020970262388862),(1206,1144014369366466619),(1207,29319587351402904358920217),(1208,12618144956902229598230),(1209,139650056806452),(1210,12618072897658924228687),(1211,16643334151),(1212,12618117933655130808342),(1213,16643334161),(1214,1261056277933662213),(1215,614080526323379183558149144696),(1216,510089935508051612032952303656),(1218,9371909829042063024217),(1219,927840490963058740),(1221,1693419986854805529),(1222,12080865429),(1223,8781690634857772146863),(1224,1099007515789025443),(1225,11806353090426788290585),(1226,3579051190356799823897),(1227,10256777031044749778965),(1228,9003002018100078518468),(1229,12617996333166656823363),(1230,73752592523266994365431963),(1231,11806353090426049994777),(1232,12433447803443052937220),(1233,188022394642439),(1234,1103503968993730758),(1237,1013428677844312212),(1238,9003024538297440051348),(1241,129208120262822),(1242,62266099888742817472839812),(1245,1396146674501804054),(1247,15033172026),(1248,15033172059),(1249,963211045192990294948427464710),(1250,586854307718535750471763902618),(1251,855786745484386458),(1252,8154307660125851435165),(1253,139653413142654),(1254,1013428676904665224),(1256,12544222869319833788441),(1258,918838239980290180),(1264,8228238769203099328666),(1266,1071983720075354287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108728,get4 s2108728 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108728 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191c0be84c7004d 0x16041d386cf0cf2 0x9f436d858909be 0x2400386eb0006) (w 0xb341fc4025800a 0x47c06c402780a2 0x9c1238291023f 0x194c012827902e6)) (q (w 0x8240be82990536 0xe9c33e86790c8e 0x1b6c2c484df0b02 0x1bac001805104fa) (w 0x1400480070032 0x14b429e8520804b 0x15406c807906ba 0x137c2c083a70cf2))) (q (q (w 0xc13e86db0b12 0x2400380190dd6 0x179c2b54027800a 0x9e40f9852d0a7a) (w 0x144029817302f2 0x82413e86db02fa 0x249c03e86d680a7 0x9c0298247056a)) (q (w 0x8240288003004a 0x2400380190dd6 0xe011864d000a 0x19b42c4802911a1) (w 0x240038005039e 0x1400480070dd6 0x72c00188b10dfa 0x1c00c827d0db6)))) (q (q (q (w 0x1372001c0050012 0xc35e826d04d6 0x5f40048007000a 0x154c118400380a2) (w 0xc35a401989be 0x1b5c20186b48007 0x162423886290d9e 0xc37583f50186)) (q (w 0x1600280070012 0xe00286c50005 0x83a002c0c901c1 0x14f427f400782a2) (w 0x141c338800989be 0x8e00180370072 0x9618182ff1055 0x87c111827102b9))) (q (q (w 0xa608680f8804f 0x194a028c5d307e5 0x4d40c340538b56 0xdcc185405584ce) (w 0x19ec302803c80fb 0x2bc09a815501ce 0x54600188448187 0x20e20aac0031041)) (q (w 0xc02e417d8006 0x62600186d480bb 0x21920c5c003104d 0xc44141cb8006) (w 0x5ee001817a839f 0x20c20f5c00310c5 0xc41b420f8006 0x98600189368463))))) (q (q (q (q (w 0xe2138c0030df5 0xc49640398006 0xde001803684fb 0xd203ac00300e9) (w 0xc03840358006 0xc06001892e80e3 0x1ca1fcc00311f5 0xc42040738006)) (q (w 0x13260018960898f 0x24aa26bc00312d1 0xc4da44dd8006 0xe00189d489f3) (w 0xea41ef847f0e89 0x13fe036806b00de 0x146604680890329 0x19da28fc24b0451))) (q (q (w 0x1c94006800f0016 0xea44f088888aa7 0x8942bc821a8ac3 0x2c00786d28437) (w 0x13f2112c731001a 0x10a4269459582e2 0xac42df44d38746 0xab40c545b782aa)) (q (w 0x16f22f7c5bf0b76 0x11d4107818b0556 0x45402e45f18bde 0x814369460186ea) (w 0xa9c02e46078406 0x6a429342a7854a 0x90c09882408c37 0x187620789008263)))) (q (q (q (w 0x18a615481f7051d 0x1c92321c26f0b35 0x13543a4425184a2 0x23c045847d090a) (w 0x193e0b989188c97 0xc3c12885fb0b21 0x1d3404780890692 0x228c28383430c96)) (q (w 0x115443b42518cd6 0x13a40af85188c97 0x15144764519809a 0x1976179807c8cab) (w 0x1d3401d81850e81 0xbcc18541858caa 0x19b62ba85988cd7 0x19b2179c2f30619))) (q (q (w 0xbdc1a2466d8bce 0x165c0cc432f865e 0x13d444687290a32 0x22427188ed09ee) (w 0xcba1a2c66d011a 0x1d342848739084e 0x22402782f3068a 0x1d32179c66d011e)) (q (w 0x1ce43358509068a 0x19b402782f3085a 0xcbe32c839a85e7 0x3fe07f89a10735) (w 0xbcc3aa84df11b9 0xe6e435862a868b 0xbcc3aa834511bd 0xcb617b832c85e7)))))) (q (q (q (q (q (w 0x16ea134c46304d1 0x14b447943458b06 0x195448344f591ae 0x274217873909ea) (w 0x238227bc91509eb 0x39a28cc8d70a5a 0x17cc0808605007a 0x1c17f802502a6)) (q (w 0x2bc46483c10422 0x1fc3568725018a 0x22e443383f50dd2 0x144434a88b30d1e) (w 0xf8428c85bf0532 0x11f404e83f505da 0x23c045826909b2 0xfd42c884f50eaa))) (q (q (w 0x1e27a8755013a 0x228a03fc3f51109 0x1fc003873d0852 0x1e27a8755013a) (w 0x1cb415485a50e69 0x14642df8759000e 0x274452826909ee 0x1d5448684f50eaa)) (q (w 0x88a003c5eb09ea 0xe144ba407f817a 0x2760a282968117 0x3da05ec255045d) (w 0x179c4a841018022 0x12c2d087510b06 0x148c29e88dc8097 0xd6c07a862d0352)))) (q (q (q (w 0x1d041d7844b089a 0x1cd43a283430a5a 0x168c23e84850ea2 0x1bc2e585a10b4a) (w 0x1ac003874905e6 0x1ae39882c300da 0x1ce41a483250e81 0x14441fa84010e9a)) (q (w 0x1a9445885910a0e 0x12c3aa825500d6 0x1c3a4808f0112 0x231c3a0406b8e62) (w 0x1444200874d0e72 0x1d2417985910a0e 0x58443d406d800e 0x20a446e82f309fa))) (q (q (w 0x14e412a806d0d1a 0x662036c73100d6 0x234044819b027e 0x1b4467875480df) (w 0x23c046806b0a72 0x1b609f815c80d7 0x1ca20a9c3f712e1 0x142428a874d1206)) (q (w 0x9b42cf84270e72 0x9ac44042118b0e 0x144c28387290e9a 0x23404482110eaa) (w 0x1d344088738811b 0x144c28385110e52 0x2054394421185e6 0x8443aa8903117a))))) (q (q (q (q (w 0x23d4037815e845f 0x1d34285872904de 0x2341088755045e 0xbb427f404d809a) (w 0xce42c883d90d1a 0x99c47080bf061e 0x1c94219853d0a02 0xd0c39c88cd02e6)) (q (w 0x100412887290e9a 0x1d5428985070a22 0xbcc02687410096 0x12e03580070e92) (w 0x30406488570e81 0x12c3418758809b 0x584341406b85e6 0x1be025875905e6))) (q (q (w 0x1444046c6550ea9 0x1d6205fc04b0eb2 0x1d22108c04b0caa 0x8be12980071316) (w 0x8bc34688290459 0x1bc3988253009a 0x8443aa80bf0e72 0x134327806a809b)) (q (w 0xd2a026c2110eaa 0x231c18f8433061a 0x23c044804f09f6 0x1ce42c7800705e6) (w 0x23642a7804d017e 0x1d64046804b0eb2 0x4fc0bd40078096 0x614426404d8022)))) (q (q (q (w 0x243c02587590b06 0x13e39e80070e9a 0x16243a6884d121d 0x243a025c04b0eb2) (w 0xa243a6804b085a 0x1e02780070e9a 0xb9c17581cd03d9 0x13e0b5823e8097)) (q (w 0x1c92035c3af10c1 0x6a42914007800e 0x22632282a280df 0x2362c582a90b85) (w 0x832047c4010505 0x2ea05fc0af049a 0x3426440bb8022 0x5ee0038620827f))) (q (q (w 0x6163c281730ffd 0x2c007800d04e1 0x26408f41cd800e 0x2c00786708133) (w 0xb6a08fc007001a 0x10744d5421183b6 0x946273861a845f 0x16520bac4e302e9)) (q (w 0x15ec13042698a92 0x9b636c895684c3 0x9a141c24d0999 0xc418b40278b0e) (w 0x7e00f80248513 0x96003810900b9 0x4fa151c2010e19 0x3541f6413f800e))))))) (q (q (q (q (q (q (w 0x78e0f1813e85b7 0x662179c1250729 0xdbc186431783ae 0x146a186c3470692) (w 0x18ec07043438c7a 0x32405781350a36 0x175a1a5c24b07ee 0x15542ea43858aae)) (q (w 0xe1616983848783 0x15e42ba81a703d5 0x96c19a41eb800e 0x5bc11f4335815e) (w 0x10ce206843e87c3 0x10fe003800b09f1 0x1c2ec82f30ba9 0xfde1fb888e8993))) (q (q (w 0xd7a266c0c90eb9 0x16943c544d986d6 0x13ec1c9817a89eb 0x13de094857509fa) (w 0x113227cc25f0f15 0x1d7227fc1290242 0xc841f5451984ce 0x15e407782948a37)) (q (w 0x16562bb887e8a9f 0x1e6a2cbc5a30f21 0x34c123459f8b42 0x1c2db85ba8be7) (w 0x11bc00184dc8b6f 0x6aa302c00708da 0x175c30dc4e703ba 0x1c29f83010a4a)))) (q (q (q (w 0x16e4001836b0c43 0x252c49282af022a 0x1c2db860504f6 0x148430d85248b73) (w 0x2c00786528c37 0x1882316c007001a 0xabc001836b022a 0x16dc302893d0f7e)) (q (w 0x1c2dc85bd0552 0x12141aa45b98a5a 0x1816094892086ab 0x13f2310c09301ad) (w 0x1c121850105e6 0x1c007898085e7 0x2862af80a08c77 0x1740c48353089d))) (q (q (w 0x1c15682ab0502 0x1c0aa85228503 0x7140e1821a8c7b 0xa9e00382a68437) (w 0x19162eb81e3048d 0x1c25284a71129 0x1c007897e8c9f 0x19660e182228cab)) (q (w 0x19b600380030b7a 0x1c235846700b9 0x11ae296852488cf 0x3c00680390a05) (w 0x19c6003813f0016 0x151c191c3230a05 0xa3c09080288cef 0x1c0a84029852a))))) (q (q (q (q (w 0x556003815482a3 0x1720bec00702f9 0x1c1ca405d800e 0x1060038040872b) (w 0x62201fc007007d 0x1c0c54189800e 0x72e00381ca8317 0x17fa0e7c007039d)) (q (w 0x1c10745ff800e 0x8c60038230841f 0x2a007c007001d 0x1c006400b800e) (w 0xc060038300801b 0x135a263c007098d 0x1c26e44d7800e 0xe003800289bb))) (q (q (w 0x17c22f7c0070bdd 0x1c30045f1800e 0x18062838780800f 0x48415581a1051d) (w 0x23233cc0f900ba 0x168c3f4467b8462 0x5c0b689428d03 0x141c3f183ad0756)) (q (w 0x15143404683874e 0x141c3f1868309fa 0xe9c1d487df0af6 0x17c62f585f08d03) (w 0x17ba341c2770439 0xaac11846a98bbe 0xab4155805c8d5b 0x15dc05c82228d5f)))) (q (q (q (w 0x48407c46b18afe 0xabc11146b5852a 0x1ae62bf857702b2 0x16ec35ec5350005) (w 0x55c10e46c18b7e 0x16ec23b80028d8b 0x10b442646c78b7a 0x162435e86c68d97)) (q (w 0x169c3da46cf839e 0x9543af46d58b52 0xaac48f46d784ce 0x1b6e21082fc8db3) (w 0x15ec29486f30421 0x3bc1a9805c8a53 0x90a36fc44d0896 0x152c21f46e382e6))) (q (q (w 0x6aa373c6390bae 0x6ae2928521029a 0x1ba62a181ef0ad9 0x1bbe2ac855b087d) (w 0x1bce0bc82d3047d 0xd21c3c3870655 0xf8237dc4e309c2 0xf21f0c1f504d6)) (q (w 0x135c1f946fd8c06 0x3400b44d782f2 0xe200bc00f0016 0x1c3619383290016) (w 0x1c860fa826b10b9 0x1c962a38549087d 0x1ca61d983b10d35 0x1a6e005800f0d35)))))) (q (q (q (q (q (w 0x1402396c3270a09 0x4d43fd473183c6 0x116616a84588e6b 0x1bbc37d872d0069) (w 0x116622c82470be6 0x1442f9c0d50ddd 0x203c281857b08b2 0x5cc1928853107a)) (q (w 0xc8e2ac832280a3 0x3a22cc31f101d 0x91a2acc2d305aa 0x107c28d46ef82de) (w 0x1cb62a685ae8a37 0xa5c30281bb0359 0x1b3a39cc12303fa 0xc9428146cf8bbe))) (q (q (w 0x11fc20083de8e7b 0x158435184508e83 0x7dc47e45618752 0x14dc48e47498b16) (w 0x3434d474d855e 0x1f844a487d08d37 0x1d9420187d48ea3 0x201a3a8c751128e)) (q (w 0x16023aac7fb130a 0x249c3b7475989c6 0xccc2d080ed0f2e 0x163410e47818d2e) (w 0x51e0a385808f93 0x1f343f383ff0ff1 0x42407b480d901a 0xb54169800c901f)))) (q (q (q (w 0x4a4090844e9023 0x7940ee8522889f 0x20862858778902b 0x203a413c4190ee5) (w 0x16a4402480f812a 0x16843dd482b8f7e 0x20ae41585a51063 0x88241bc3a90895)) (q (w 0xbbc03a422183ea 0x1ec16b42ef8d46 0x1ace4be86b29073 0x186e0f289390c35) (w 0x28a153c2a70445 0x49409080710402 0x211613582209083 0x218608981150445))) (q (q (w 0x218e0fc81fb04f9 0x1dca232c46500b9 0x1fec3ee879b0866 0x21b612f87be90cb) (w 0x9f2153c1f7054d 0x21fe2c082050406 0xa12441c49f087d 0x71a142c2c903fa)) (q (w 0xfba442c1dd03ae 0x1b6e1d486db1106 0x1fe43b8840d0fb5 0x220e091880e8ff3) (w 0x149a446c211048d 0x9f2447c4e70346 0x1e7244ac3ef0126 0x56c3e4489f8586))))) (q (q (q (q (w 0x2296283811e9147 0xd2456c2770ded 0x13343c748af8126 0x7340ba8270899b) (w 0x73615b87a082eb 0x1a6a138c94f0e8d 0x1e6a45ec62d0b4a 0x12143d948c984ba)) (q (w 0x25b43df48cd8f6e 0x4fc21f8244919f 0x203e03c880e848b 0x234640185130f05) (w 0x1ea246bc2c30f4d 0x80c46048d98586 0xfe613e83f89183 0x1ea43f282830edd))) (q (q (w 0xe241cb856e8507 0x103e20787c691bb 0x1dba3e3c16f03cd 0x1e5c3ec87f7066a) (w 0x1f0420a87d491bf 0x1f2c28a8782882b 0x1b6e21086da8f83 0x6b2470c2bd119d)) (q (w 0x229e453829503ba 0x103e20a840b081d 0x119220ac43707a1 0x7f4303446188c2) (w 0x5c202868688cb 0x181e006800f0016 0xa1a32ac00b0ca9 0x119c44448e3894a)))) (q (q (q (w 0x23a4233899c91d3 0x1e4249885488cf 0x994133875a90ab 0x23b62f585c091d3) (w 0x26fa477c1a500b9 0xc2e148f38b4a 0xe841bb48f58b16 0x12f40d980fe86ef)) (q (w 0x11540c483bf0982 0x6ce005863a81ff 0x23de041808505d1 0x266247cc4190e45) (w 0x56c0e348fb8b12 0x23f615281f1034a 0xa940ad81f70439 0x14bc47e421d8b1a))) (q (q (w 0x10562c6841491fb 0x1312027c1ff009d 0x1702043c0870106 0x3c34f49018d5e) (w 0x42c2b086608d3f 0x25442dd818b0bfe 0x15862348589039e 0xa422ffc19d051d)) (q (w 0x80c14a466183ba 0x218e45f88629207 0x15dc077851d0a9d 0x76c0a2817e8a3b) (w 0x106420987d4828b 0x54428e85be83b7 0x18ea28ec15508de 0x175a2a7c00b0a26)))))))) (q (q (q (q (q (q (q (w 0x1b9c322463b85a6 0x1752322c1fd059a 0x22fe2ef86e78a7e 0x2054220857512a1) (w 0x7760ee852d08d6 0x1ea241cc0791071 0x4d43b7490784aa 0xcd43b0490d8fee)) (q (w 0x243e3db87b10f16 0x223a489c5a90f05 0x223e0c484450a66 0x1bda48ac34d0ca9) (w 0x1af42df46f7915e 0x1d340c48345122f 0x1fda48cc5830bce 0x54e3ec87e502a6))) (q (q (w 0x197e3f0865f0ed5 0x1edc3b084850b39 0x21b427c87b30f62 0x94c47244f984be) (w 0x2bc126834291cb 0x247e2d087d88687 0x1f82475c8eb0fa1 0xd0e14d89950686)) (q (w 0x13341a185a90edd 0x25bc3af434391d6 0x13363d087890f4a 0x190445985a911bd) (w 0xd0e26683430456 0x13363b0834b0f39 0x1ec43db87b30f16 0x176415a83f50686)))) (q (q (q (w 0x17742cc859b0492 0x160c48c88bf0076 0x18b42d4868a8687 0x156416a88110016) (w 0x118c05088348c83 0x190416b8343023a 0x7942c188bf11c6 0x28641285dd0bb2)) (q (w 0x1d944c986490d25 0x1e843ea87d10f1a 0xd0e050882a823b 0xe962b989230749) (w 0x6240c585bd037e 0x51a2eec46d08de 0x6540bf888f09ce 0x166c2cc8273067e))) (q (q (w 0x150c2b981c10b06 0x118c2ee81bf0ad6 0x14b42de81891232 0x51e2c185e712a2) (w 0x22440a3864309f1 0x254422a84630bba 0x160c2f389190686 0x141c3fe40a18142)) (q (w 0xcfe2d2880682ff 0xbaa1a1c5071001 0x61a175c083010a 0x201a097c2bb025e) (w 0x16a42d28803117e 0x1e0e28006830f 0x1b2a0e2c58b0b71 0x9ec47042bb8b0a))))) (q (q (q (q (w 0x131e27384c689f3 0xc422dbc58b0b6d 0x162c363431187fe 0x146e1d3851a8b73) (w 0x1cb2320c4e311fd 0x15fc4314693859e 0xe0612e83808d8f 0xfda1aac40306a9)) (q (w 0x103419a43f788ae 0x1b2e0fb89c4866b 0x1ce2336c05b0cd9 0x100402a473980ee) (w 0x1fe2c3807e80ab 0x17722c3c1f7114d 0x10ac2e745dd88c6 0x19e633c80fc8857))) (q (q (w 0x22ea341c58d0d05 0x96c061486384b6 0x1d3410786c08187 0x19b212dc58b0bd6) (w 0x4a439c466d8b16 0x19e600886788e73 0xefa097c401025d 0x1ef21dfc0b108b6)) (q (w 0x4720c3c0a1030e 0x190c410411d839a 0x179c2c18209023a 0x7362d48282823b) (w 0x14fc0c481f10ad5 0x190c0e689510a5a 0x1d6a0e6c5e30536 0x96614d889904b2)))) (q (q (q (w 0xa0e4a8850b1225 0x115432f894501fd 0xf7c13883190506 0x18dc176886f0cfe) (w 0xa6c3a882590c62 0x92400d8331039a 0x6e3a885e30b36 0x1d9c39682b510c5)) (q (w 0x213207fc7e1002e 0xa6c07f801b0862 0x160c25384a508fa 0x20aa00dc187023a) (w 0x160c2f38643028e 0x6e00d820904be 0x1cb415a82d30999 0x3fe25284a70c5a))) (q (q (w 0x167422a89511061 0x1ecc3df85e70b06 0x3fc3b087b70f62 0x6c3d987b10f6e) (w 0x1a1a00dc18708fa 0x3fe005800f001a 0x4762f1854d0bad 0x7363b989090f59)) (q (w 0x1db212cc84b0ee5 0xad416987a70696 0x47c3fa87d7023a 0x9c63f184a7094a) (w 0x1ee413885a51001 0x15aa00dc1870036 0x20aa138c5711186 0x118c1a282838a5a)))))) (q (q (q (q (q (w 0x61c00d84910bd2 0xc660ee872c8037 0x15342ef85a91006 0x1ef40c3833f0c9e) (w 0x594144401b8036 0xbb40ef851f07be 0x16a43cb41659052 0x261c08e854d03ba)) (q (w 0x129425385e31232 0x24644b941878142 0x1e2a0c3c01b030e 0x61e00d81871232) (w 0x20d20eec58b0f31 0x177c3a68189122e 0x6c3cc81dd0513 0x61c3de833f030e))) (q (q (w 0x1abc0c585bc8037 0x179c2f7846d08de 0x163c00d81878b06 0x129c16885d883bb) (w 0xd2e37e80e4867f 0x6b222dc5dd0bdd 0x4d43b944cd938e 0x197e2d087e48c5b)) (q (w 0xde01a80370485 0x30a343c24b0455 0x136422640c3881a 0x179c321440d88a6) (w 0x179c22d44d98b06 0x179c448445b8b06 0x116e2c181dd08b6 0x15cc2b481d903e5)))) (q (q (q (w 0x1986330829483e7 0x7742f384d90869 0x22d20a3c147086b 0x4c00a82fb040e) (w 0x62c085845106be 0xebc2df85bb07ce 0x179c0a388910bba 0x116c050849f086a)) (q (w 0x662050c91903ba 0x9120a3c1ef02de 0x160c050419985ba 0x77612686508143) (w 0xd601c803507e5 0x1b7438b874f0c11 0x3fc28a81b2840f 0x93623086de848b))) (q (q (w 0x3fc08f850f0365 0x10d60e1815e86bf 0x47a22dc51501fd 0x78c27d44618a12) (w 0x1cc40ba41e38a02 0x1384271803482eb 0x3c00680348a1f 0x5ec1ca84fc8a2b)) (q (w 0x68414a439583c6 0x69429785228343 0x1f7412c87e88a5f 0x7640ea84fc84b3) (w 0x766266829683ab 0xa5e03b8071040a 0x2172266c5450ce1 0x17760b9826f05e6))))) (q (q (q (q (w 0x119a304c2730b35 0xb4c2ed44678752 0x19462a288248bb7 0xa52195c4e10655) (w 0x7dc15382a50372 0x4ce09982e68ce3 0x140a36fc5890d51 0x156c0b884fd0656)) (q (w 0x156e2ef85608657 0x1f2a37ec6d70b21 0x70c2b647318a22 0x170a0cdc1f10336) (w 0x11a42c485330556 0x23d400186588e9b 0x4d412980048cb3 0xe3417a840c800b))) (q (q (w 0xe3616986ee85eb 0x3da206c2750325 0x1f1a07bc05d0e9a 0x151428146ef83de) (w 0xbd617a84528e9b 0x1c8a191c1730645 0x6f40d7479981ca 0x1ef428887ae835f)) (q (w 0x1f1c2d487c08f8f 0x1284252832b0d26 0x70c2e8856a8657 0x1534355815f03ce) (w 0x1bbc0d7856c83cf 0x64c13a833d05a6 0x5c41c581e7032a 0x6be247854d03de)))) (q (q (q (w 0x23420f3c7750f79 0x1a4c0d781e70b52 0x162c14441af8656 0x1a620d7c1af03cf) (w 0x1a4c00d82758a0e 0xa262ad84a1035e 0x25e415b80cb02c9 0x1ff43dd87970f52)) (q (w 0xa2417686dd0e9e 0x18ec40585910d1a 0x11f42ef81e710e6 0x6c404854d0392) (w 0x6bc250855b0d26 0xa6c10987668197 0x1f443d981e70f1e 0x1a4c00d80cb0ab6))) (q (q (w 0x32e250855b035e 0x140c138833b10b5 0x7840eb84f70b32 0x32c050811d0bc6) (w 0x32e252855b0a9a 0x32c2ab85df0631 0x47628387f48197 0x32c25384a50999)) (q (w 0x1294253864f114a 0x133405041658196 0x129425380cb02ca 0x59641d80cb8ab6) (w 0x6be065854d0c25 0x7261f683250871 0x1c1a08ec40b0239 0x79e018802d07c6))))))) (q (q (q (q (q (q (w 0x177c19f834d023d 0x32c0d781650a0e 0x5940bf816504ea 0x177c19f891482ff) (w 0x32c2ad817f0036 0x6b200dc165035e 0x2c01b417f8372 0x1dc20d6c2d50ab2)) (q (w 0x22fc00d425384a6 0x32c40d401b8196 0xa26005851484eb 0x49409082f500d5) (w 0xebc1448275075e 0x22fc065801b035e 0x102c3b5401b8196 0xd32035c1db0eca))) (q (q (w 0x35a00dc01b0196 0x218403f40cb8022 0x156c0b280a080ff 0x153431d401b8036) (w 0x5962f2801a81af 0x12440b2854d0ba9 0x124441d41af8036 0xdb442a41db8036)) (q (w 0x13fc090844f0aee 0x6c24885d908c6 0x76c45088a484eb 0x59413a81af0036) (w 0x2c006868a83b7 0x59413a4289801e 0x238c0ed81af0caa 0xa042e041af82ca)))) (q (q (q (w 0x1b9c0d741db8a3a 0x5960b2801b0922 0x156c24886510141 0x8aa00dc01b02ca) (w 0x134a08bc119022e 0x157c40f41198bd6 0x21ac4bc4165839e 0x9d61ba847a835f)) (q (w 0xa06257801b0969 0x15d42ee42f5824e 0x1c2dc43198af2 0x16ec155820e8657) (w 0x14cc107433f8b7a 0x1444403436d8b7e 0x68610181a087c7 0x113e2d085a30fdd))) (q (q (w 0xf161e283cd1081 0x8a20eac1d510b5 0xee43f043cd89f2 0xb0c3d143b98ece) (w 0x124638887de891f 0x128646784f9113d 0xa54147812105c1 0x1f742d187d285c3)) (q (w 0xbbc1fc8836894b 0x7e43ac42ef8752 0x1dac47287b687f3 0x6c3ab44a78f4a) (w 0x1a041ea44af8e86 0xfa409381e2896b 0x134e12a896483c7 0x13e60c580b9045d))))) (q (q (q (q (w 0x8a0d7c1af0c55 0xa24006800f0016 0x195400d869b0b42 0x265448c89868047) (w 0x1bac0c386530aa6 0x3c01c80230db6 0x894161800b001a 0x12e4140801b0d36)) (q (w 0xd61d780348047 0x1c1227fc0170c8e 0xe40198607139a 0x1456006800f0016) (w 0x1454130c2610a01 0x10fc007803907ea 0x1456005813f001a 0x1a7c1a483ff01fd))) (q (q (w 0x15d42cc85ed0aca 0x5c28a869d02ea 0x10fc09f850304c2 0x3c00580390066) (w 0x98623083f5001a 0x1a7c00b84030aa5 0xe401983490746 0xfd4006800f0016)) (q (w 0xc34427826101fe 0xcc21f826101fe 0x34007800b0072 0x11c41ea426187ea) (w 0xad428f43498b12 0x9f61d3827c87ff 0x2c01b81fd0331 0x254228ac00f001a)))) (q (q (q (w 0x14c3a2451d88e2 0x2c00d85e30c8a 0x2732029c00f001a 0x1a7c1af842f885e) (w 0x1bac01c803308ae 0x1d14006800f0016 0x10cc34f435f8142 0x110c18a80ff085e)) (q (w 0x3c00580390066 0xd7c0578261001a 0x47c05087450916 0x34007800b0dd6) (w 0x11542f7435f8d36 0x91c24282dd0b3a 0x10bc2ba857d0d3e 0xcc1af824502ea))) (q (q (w 0x4fc41989870072 0x9bc34d8553087e 0x2c37580530a2a 0x116a0bac00d001e) (w 0x6cc21f813f0b9a 0x109c25989a48367 0x284122842f1122 0xcc0ba80170366)) (q (w 0x14c28a826f0072 0x179c006800f0016 0x5d6210827c80a7 0x15840d9c5a30e89) (w 0x14c34d82458bce 0x191436a828884fb 0x9f42c9801b0bc6 0x3c02981750502)))))) (q (q (q (q (q (w 0x217a13ec00b001a 0x14c2c2827d0bda 0x9f6213830c80a7 0x2840c3823b1055) (w 0x3c00580390036 0x168c34d430d801a 0x1d1423084cd06bf 0x1334230430d861a)) (q (w 0x1a6c122830c8843 0xcc13e42458842 0x34007800b0072 0x242a13ec24501fe) (w 0x1d1422b830d88fe 0x154c1aa869b0036 0x10bc34f82610dd6 0xe4019824501fe))) (q (q (w 0x5c006800f0016 0xd7a029c053044a 0x14c12280ff0576 0xf5408480f6844b) (w 0xbbc1d4800b1112 0xc24112864708d2 0x161421682bb068e 0x3fc217828100a6)) (q (w 0x2c01c8033048a 0x9f2019c00d001e 0x34005803302ea 0x5441b64033801e) (w 0x3de0aa85c280a7 0x11f4242848109fd 0x3fe007800d0016 0x1b4c0a8c465048d)))) (q (q (q (w 0x22f42e582b50586 0x3c006813f0016 0x23c20bac5c5087e 0x896019865504c2) (w 0x66423286e31149 0x3400586d3044a 0x19542e2843f001e 0x89635b81998066)) (q (w 0x9840ba86a51162 0x91607f80330caa 0x4d417483fd0985 0x14b401b82490aa6) (w 0x14e413086d308ca 0x1a5c19986950cfe 0x171c2e280ff117a 0x2c006800f048a))) (q (q (w 0x5a01bc5a10512 0x13cc01183df006a 0xe409f8009023e 0x191c07f82ed04c2) (w 0x2c006800f0b46 0x8a411385a10512 0xcc32a803704aa 0x1a3441482450b8e)) (q (w 0xcc32a8261044a 0x19541308590802f 0x19540cc82550066 0x168414440238066) (w 0x2c01c813f0012 0x932004c00d001e 0x191c2bb85790db2 0x194c23e85a30be2))))) (q (q (q (q (w 0x3400585a502ea 0xa641e14035801e 0x17ac23185c10ad6 0x147c2788034806f) (w 0x1684144825b130e 0xb0c16f8009023e 0x5c34f85c5044e 0x8c34688290d42)) (q (w 0x97401b81b28073 0xa24296825b130e 0xccc01986550b42 0x5c34f80230d2e) (w 0xaf40a88652806f 0x76a07fc6d3056a 0x11f42d1864708c6 0x16940ba80350ca6))) (q (q (w 0x2401b85390aba 0x4fc00585eb01fe 0x171421f800f001a 0x1a3435080170d3e) (w 0xcfa004c0390046 0x9fc235401780a6 0x14b42eb8879107e 0x8e2ef853f0036)) (q (w 0x9fc1ae836b0b81 0x8c2ba85230a42 0x177c296853f0bae 0x3c2d382890036) (w 0x2434d801b0e8a 0x6c2d587448047 0x8c32980090d36 0x153c007800b001a)))) (q (q (q (w 0x18a2004c0330caa 0x2e0fb82a90d6a 0x1fc0898141004d 0xa40de823100ba) (w 0x160c2df837503ee 0x9a006c2a9123a 0x19b2007c0570226 0x137402e86cb012a)) (q (w 0xdd40fb8011001e 0xaa448e85830b7e 0x3c0c3800c801f 0xf541b98024801b) (w 0x11ec046400f87a2 0x161c02b805b037a 0x8e0fb82a9052a 0x1ae2006c5e70019))) (q (q (w 0x1762012c2310792 0x9e41c85d7072e 0x15bc17d839f06b9 0x1372014c52502fa) (w 0x22019c5bf08ea 0x254c208403585aa 0x173a01bc5830bd2 0x1ebc3cf88e50f86)) (q (w 0x20a405784b9006e 0x226431b886f0c62 0x17a40198299002e 0xf0200bc4230b06) (w 0x1be201bc0090936 0xe6016802f045a 0x14e135821d0cf5 0xf6a02bc4df1365))))))))) (q (q (q (q (q (q (q (q (w 0x2203fc3d30aee 0x73207fc5490a8e 0x47e3f482590516 0x1f3a09fc17300ad) (w 0x15c41d181518a22 0x1aba0bac53d100e 0x15a42e0821106ce 0x14b410785230a42)) (q (w 0x5d40f8853d09be 0x17ac29e84df09fa 0x95c064871482eb 0x231c3b987010fd2) (w 0x5d409f87ad100e 0x14f426f84fb061e 0x201a0bac80702a2 0xe9c21b417d82a2))) (q (q (w 0x220ccc07f07b2 0x1c6038807500e6 0xfca039c12910d1 0xed403840758392) (w 0x70c0ae41b3876e 0x1ae03587f882bb 0x12541f781e307d5 0x6f6270832707d6)) (q (w 0xffa0e1c3050681 0x6a448141c982c2 0x2d605a807083b7 0x14b4108c5a10fdd) (w 0x1da443182990b7a 0x190c3f58583091e 0x13f2112c5830f22 0x168c112422d8ac6)))) (q (q (q (w 0x143a112c187001a 0x9162bd857d0146 0x58a0cac22d0329 0x63c0b682710e52) (w 0x200412286a7032a 0x22443e7859b0a12 0x62c089810d0b06 0x2fc0a782990b7a)) (q (w 0x30426c87ad03ba 0x22443b98041066a 0x21f430787fb0b06 0x1e6c3b989d10cca) (w 0x24ec11287f30ff6 0x2fe23e8187001a 0x794168834d0011 0x11f405f85d50bb2))) (q (q (w 0x1f7401d87d0817f 0x1f543e9848108fe 0x2205fc187017e 0x10cc3b441638956) (w 0x82a0c7c7910fd6 0x1f843b5884b0516 0x10cc3af41958f26 0x168c0c741dd8f12)) (q (w 0xec252803b10ca 0x3a41bd843c8077 0xf430186250c22 0x26ec25f8331014e) (w 0x1407280ab03be 0x183c268867d0862 0x19bc27685990c2a 0x23ac48481350cd2))))) (q (q (q (q (w 0x1cec38187510eca 0x1e843e8824b0faa 0x60413d878d0fa6 0x2fc01d84d90b06) (w 0x160c38455001a 0x16f42b483a10d5d 0x1dba01ec52d0a7e 0x1664218803d0b4e)) (q (w 0x25643b485a3023e 0x61c3a8858308aa 0x3a62d38796814f 0x1e6c4268431007a) (w 0x29c3ae879106aa 0xf60c3800d0b06 0xf43c784330ecd 0x13640ee8455001a))) (q (q (w 0x115400680bf0076 0x1e9201ec005030e 0xec002803d032a 0x3422a80bf09b2) (w 0x48416f4005830e 0x1201dc295051e 0xb2418d40058bce 0x29e4c68290807b)) (q (w 0x2fe1d983b100e1 0xd1208fc1f70529 0x16242f841218bd2 0x15042a18008830f) (w 0x159c0208880831f 0xc7c18c864304de 0x5cc27084fd0a02 0x140418f87cf07c6)))) (q (q (q (w 0x1fea0cac17309c2 0x87c14c805504b6 0x34c04987e90ee6 0xbcc40385750df6) (w 0x23143908137056a 0x6544b5817304d6 0xcf421a856c8127 0x240f781470326)) (q (w 0x4de0b985030cee 0x1040cd815f032d 0x140c0698137070e 0xbcc39286fb09c6) (w 0x5cc42e86e3024a 0x4dc137817c826f 0x57e0ca896b0126 0x201416585a90f7d))) (q (q (w 0xe8c2f5885a82fb 0x1efc14d80550ff6 0x1cf40f782c90fd2 0x19dc0be80ff0012) (w 0x1e6c09f817302be 0x4dc13788070ee6 0xad40ca896b0126 0x35448287e880ab)) (q (w 0x140427e830f01fe 0x25ac12380c1100e 0x1024060871482bf 0xc3c40380d30fd2) (w 0x1bec06887250a06 0x924137877302be 0x1541238093026e 0x1560b9819512d6)))))) (q (q (q (q (q (w 0x22049c20500e1 0xe5c14040d1893a 0x34624d80d0826f 0x1c2059c0b300e1) (w 0x16f20afc1f903f6 0xa020bec34512aa 0x9d42de41958252 0x11c447641978b7e)) (q (w 0x254084800a8337 0x7dc1548749052a 0x1427482b2812b 0x11cc23b837103e6) (w 0x4262f3811500b6 0x28411d801b1055 0xe94216833b02fa 0x1abc0df8573099e))) (q (q (w 0x4542cc810900ba 0x179c2c185bb0b7a 0x1eec2d587ee8143 0x14b400681098daa) (w 0x3605085370312 0x342c185e70c11 0x3fc0a684fc82fb 0xb2c14a8285046a)) (q (w 0x4220eec1fd0522 0x166c0be81dd0312 0x62c08685830bce 0x2842968537000e) (w 0x1db42ce87e282fb 0x1de20eec7d70fea 0x1dec3ad877f0b3a 0x165c49d81dd0a16)))) (q (q (q (w 0x11543bb84271396 0x14dc11881890396 0x342f385830b32 0x4220bec17d0142) (w 0x62400382731196 0x14dc296818b021a 0x160c2cd80a102fa 0x1752003c00d0bce)) (q (w 0x422006c5d70252 0x14b40e58007000a 0x28429b82310312 0x1cb4068881a800b) (w 0x42600d8108800f 0x142f780a10a5a 0x17bc14185e70b06 0x2842c185e7000a))) (q (q (w 0x2860518070800b 0x228400380d70069 0x426084882a8147 0xa60dd81bf0051) (w 0xa1a0bec8110359 0x169c3f941898952 0x220d6c44f100a 0x167c3cb41cb85a2)) (q (w 0x70410c82b283bb 0x3fc28141e58222 0x7ce094839483df 0x19603280670a75) (w 0x19e2df847909b9 0x15f412181490261 0xb1c0e885ca8293 0x2dc0dc800a83f3))))) (q (q (q (q (w 0x2e089823108d2 0x18aa049c2030125 0x18aa089c3fb0cce 0x1c20fdc3fb0bf6) (w 0xda102c2a3009e 0xc3201bc38505aa 0x4406c420b8806 0x36600980da8023)) (q (w 0x3f206dc01301f1 0x80403840138026 0x3f61d6807081f3 0x1c204bc09700e1) (w 0x34c03840f581ea 0x3c6078807081a7 0x3e2038c0b700e1 0xeac07e40b783fe))) (q (q (w 0x3f622c80b681f3 0x46201ec1fd0079 0xec40de411988e2 0x80605f8894837b) (w 0x1bda10cc0f1052d 0x89c1e6422582be 0x138427188ae845b 0x140c1d18386846b)) (q (w 0x7cc0bd88a909c2 0x9c006849701a2 0x9e41d85451136 0xdc1c280d10bb1) (w 0x30c3b040378bc2 0x6043db86c30e66 0x22cc34788b910ce 0x162c3c585110d2a)))) (q (q (q (w 0x160c3de85890f62 0x7ce28387b882f7 0x1edc205817b0b21 0x160c3de85890f62) (w 0x1ef42c5878b04ba 0x160c3de87750b06 0x5cc07e824682f7 0x17ac296852a8477)) (q (w 0x141c28887b90f5e 0x205400682d6848b 0x14b44a888470aea 0x67c16b424b8a7e) (w 0x15d42918007001a 0x92c107853f0a5a 0xa401940078146 0x11d41078473000e))) (q (q (w 0x14b4051853f0496 0x5c3d840078036 0x9143de87610856 0x3601b81c50f16) (w 0x118c09082450f79 0x3200bc52d127a 0x42400b87bf0bc2 0x5e09a8760801b)) (q (w 0x16da014c93d0f7d 0x1c2019c0670656 0x49400840378962 0x19e1c781948023) (w 0x8fa090c00d02f5 0x17ac28e417b85e6 0x107419483ea832b 0x15ec40980be841f))))))) (q (q (q (q (q (q (w 0xe2c19e856c848b 0x2407f81d7028e 0x3f442e86e3024a 0x26b20a3c1730cee) (w 0xb2c0f7424b8b2a 0x9660b98502849b 0x98624a84990011 0x18e4137c0d10ba9)) (q (w 0x12a40b142718bca 0x9ce24c82da82c7 0x70a13ac4950a35 0x72c2ec41c3863a) (w 0x9f627080d28397 0xa0e2eb84f70ba9 0x72a142c54d01a1 0x101c49a428781a2))) (q (q (w 0x5d44004289862a 0x5d62c789310a0e 0x1fa145c53d0a45 0x138c038407f866e) (w 0x31440c429789c2 0xb2400440c5818e 0xea063c28f0596 0xa8e14782e113ca)) (q (w 0x148c293839106b9 0xaf618783468577 0xaea163c6490519 0xca00ac01509ce) (w 0x49c06540338b16 0xa52065c5b110ae 0x141c13642bb8126 0xb56288873684db)))) (q (q (q (w 0xfaa145c4df0515 0x125c20e888b0992 0x140ba880685af 0x1f3c00283e282eb) (w 0xb8621284c085b7 0x24fa177c4df112d 0xadc17142fb800a 0x25ea171c0850106)) (q (w 0x99c391430d800a 0xc660528348862b 0x23dc326861f01be 0x5bc15a88710182) (w 0x9cc13a800907c2 0x1cec39b873f0d02 0x104c20d84090e8e 0x20c1fa87230832))) (q (q (w 0xc3439383150102 0x23dc2fe80e48637 0x5bc15a88710182 0x204041800907c2) (w 0xc6c18a830d0e4e 0x11fc24284ae8637 0x49433b831a863f 0x1c9c0b98721118a)) (q (w 0x1141368723061a 0x18402f80470086 0x1e6218dc2d500c6 0xc5447343278182) (w 0x197219ac31f0657 0x207c2c083f30672 0xe9c2c483d907aa 0x39c06080af0e76))))) (q (q (q (q (w 0xa444c6872301ca 0xa6c15a873303fa 0xbac17484550532 0x19fc199873f010e) (w 0x1a5c23e831f1166 0x20c2c8832b0d2a 0x1cac18a80850102 0x21e3a388f90636)) (q (w 0x193431a83190419 0x1cac18a829b05d6 0xd22057c0870636 0x29e1758299014e) (w 0x187c06f80a5045d 0x91c06080a70c9a 0x2bc39981fd0592 0x9d4139800902de))) (q (q (w 0x106c39d8737074e 0x20404187230826 0xc6c18a830d0e4e 0x1c8a043c3f5010e) (w 0x21e043873f0812 0xc34393817304d9 0x1140318043008e 0x91a053c05f00c2)) (q (w 0x29c0408083064e 0xa6c15a873303fa 0x22cc19982eb05d2 0x21c2c886950d2e) (w 0x214041831b0e56 0x152c1434087862a 0x29e2f282710c72 0x17942a288a904dd)))) (q (q (q (w 0x16843ab40af8746 0x1d2c02b8207015e 0x17c18687270a0e 0x18c02380610086) (w 0x16841034057808a 0x100419a40af8eae 0x8642d2873281bf 0x3fc2a280730eae)) (q (w 0x15ec26f84e309c2 0x1cfc429873d064a 0x1d2c02b874701be 0xba202bc2d50a0e) (w 0xc5404280830586 0x172a039c0870e5e 0xb1c171408583a6 0x14f405740e78e66))) (q (q (w 0x10c283874b0a8a 0x11c02f806100c6 0x1abc0734043808a 0x21c39783150532) (w 0x1ca022c05702c2 0xa343ab863f0c9a 0x1cbc18a8733004e 0x1d2c02b8161010e)) (q (w 0x17ac18687270a0e 0x15e414182a2804f 0x11401385f10aea 0x15a429685351236) (w 0x5c404385eb0086 0x1c9c283874b02da 0x1cdc1d18057061a 0x23e419540278a22)))))) (q (q (q (q (q (w 0x37c39f85b108fa 0x141c3a580270e8e 0xfca021c5110e6e 0x1a5423e88b3064e) (w 0x1cec20585910656 0x1cfc05f83250086 0xc54040808301be 0x1d2c0b685110e6e)) (q (w 0x15c18687270a0e 0x1d4a013c0270e8e 0x1fc2013c027000a 0x31c01d4043800a) (w 0x17201dc07700f2 0x69407880eb06a2 0x55442140458352 0x230407884e501d6))) (q (q (w 0xb44148828f008a 0xbcc11a821e808b 0x5cc390826b118a 0x7a42b8404783ea) (w 0x216c0eb889a80af 0x14283871a80bf 0x4d4449859080c3 0x18e015802d0832)) (q (w 0x175c2ea881502c5 0x14288871a80e7 0x1bcc191817c8103 0x2040fa87210dfe) (w 0x99412e86f10dea 0x1438d80610e26 0x183434a862b0492 0x1438d83fb03ce)))) (q (q (q (w 0x79a041c3dd0e06 0x1438d83fb0736 0x95c376408787ba 0x1c6c04186f9010e) (w 0x1bfa041c703000a 0x1438d80878a22 0x1bb412b8062815f 0x14437c80050e36)) (q (w 0x1c4c0418707015e 0x125c40e405180c2 0xc9412280510e1e 0x1c1c0308713015e) (w 0x144bb40518106 0x144057c6f10107 0xb4209801c80a3 0x76002871b0056))) (q (q (w 0x1c6c38383fb03cd 0xb0c05e40bf800a 0x31e41e827c817b 0x20a4017802d0179) (w 0x104c13385910d1a 0x14438f87030dda 0x1cf2017c0050e36 0x35404086ff01fe)) (q (w 0xbc37c8173118a 0x22cc05f801d0dea 0x1644346869505da 0x1bc4376841304ce) (w 0x18438987030106 0x214a00ec0050e36 0x7442b8325018e 0xbe030871302e6))))) (q (q (q (q (w 0x140426f85a10e2d 0x146030871302e6 0x294096807f09a9 0xf9407180e508fa) (w 0x10a417688b308be 0x1c3c34686950e16 0x18c20488d50b46 0x1b8c37a82490dda)) (q (w 0xac0168031118a 0x3f4002871b003a 0xbc38380610e26 0x1c2c052824a80ff) (w 0xf9448880e308fa 0x1a3434a82ed1166 0x26438785910852 0xc413380630812))) (q (q (w 0x1c6c00e802b005a 0x1fc3768707000a 0x1c6c043802f00a2 0x22015c0af000a) (w 0x83c2f980d50bb6 0x1c4c00e84971116 0xae015871f00c2 0x1c3c376826700c5)) (q (w 0xae002871b0056 0x1024016c6331345 0x1c1c002871b04ce 0x1a02015c6ed0056) (w 0xac002871b005a 0x1024376402d803a 0x1438d8681005a 0x1bb2015c01d0056)))) (q (q (q (w 0x1438d802b04ce 0xc940de82008057 0x12d438386ff0196 0x16441fa84090836) (w 0x11c42c480610e26 0x95437680630e1e 0x1438d802b0df2 0x95401c401d803a)) (q (w 0x1438d802b0df2 0x134434b801c8057 0x7ec3d8401d8056 0x65a015c7bd0f66) (w 0xb62c582a91392 0x461218011047d 0x182a017c0270be9 0x9c0244031804e))) (q (q (w 0x12601385f68073 0x14600e802700d1 0x186013801d0c21 0x18e00e8027102d) (w 0x1a6013801d1385 0x7e00e8027003d 0x30a03fc0270111 0x9c0624081804e)) (q (w 0xa84099401d803a 0x20e25387e0804f 0x1ed2043c14d0b01 0x23ea044c7910c52) (w 0x6dc03f40998612 0x26e093809a815f 0xd205ec4f50f35 0x18bc0f6403585a6)))))))) (q (q (q (q (q (q (q (w 0xc241bb40bf80a2 0xd2a061c4770a6a 0x22142ff406980d2 0x31e03883d4818b) (w 0x32e0fa826b1145 0x3e206fc1571089 0x107c0e14025804a 0x460ff801081c7)) (q (w 0x78a072c4f90335 0x231c2d888570a8e 0x1ec03b828081cf 0x3c628387ec81d7) (w 0x19e2eb80670a41 0x2534021c58f0085 0x68c00a40fd8efa 0x5623b823108d2))) (q (q (w 0x11a435786790341 0x62a093c4770462 0x252c014413388f2 0x18603086568053) (w 0x72a087c10f0271 0x53631c818902c6 0x1fc20b6c0510c5d 0xb9a0b8c0430a22)) (q (w 0x1a3441482c1022e 0x8a208bc6970666 0x8a0b3c167057e 0xb4430810d0282) (w 0x162c15481f7032e 0x14fc03385d48047 0x274123402d8a5a 0x9fc2de409d8e72)))) (q (q (q (w 0xb41c785750a4a 0x152c0a6852d069a 0xb616882cf0012 0xd320c4c6ad0dbd) (w 0x7d4424419791ba 0x6260c481ce8337 0x31e07c858d018d 0xbca0d0c58901ed)) (q (w 0x119c49d41a9847a 0x46c0d741bd88fa 0x1da208dc0cd0456 0x141c3f841c384ce) (w 0x1fb20e5c7ed0086 0x144c283877d027e 0x2720e7c0430fe2 0x152c09b82f50246))) (q (q (w 0x12e440d82cd03fa 0x27616685af059a 0x74e40d834d0069 0x1a5c199805705c9) (w 0x1ed412e829b0d92 0x1fac06b81630fbe 0x10c3f885df0146 0xd41c485d3056a)) (q (w 0x1a443b4403583a6 0x1e442c586c108aa 0x177c05187eb006a 0x42201ac0430fe2) (w 0x177c01a85d70a7e 0x7a4206877c806b 0xb940a781610306 0x20a419988db051a))))) (q (q (q (q (w 0x1a3c34686971172 0xadc12a87df0d92 0x1fc414d82090f46 0x188c30c40578086) (w 0x24406bc0cf03da 0xb944c981830152 0xadc14684eb036a 0x8cc3f980350f46)) (q (w 0xccc46d820d0b4a 0x1a3434b88b91052 0x1ed414d825d0d1e 0x1da20a7c0430fe2) (w 0xf740a781638d7e 0x1fca0a7c0430fe2 0x53c02b85a5006a 0x1c08440578f6a))) (q (q (w 0x16943f587f30bd6 0x1fba0a7c7b500ae 0x1ed42f580070b52 0x6d405f82e483c7) (w 0x45c0b3850d0906 0x1e8c3f687eb056e 0xa40e9883b03c6 0x1fc412e814f08fa)) (q (w 0x20a445c829b0086 0x1a3c34b83330d1a 0x10243b440bf8f6a 0x97405f8591029f) (w 0xb5a0b3c0430fe2 0x74c3d141e38bca 0x58c34b8333027a 0x78c3f5805708fa)))) (q (q (q (w 0x9ec02187f10d02 0x20ec078413d8fbe 0x1f4c109876883c7 0x10c3f88167027a) (w 0x15a09ec29b04f6 0x14443e241e78976 0x179426d83a303d3 0x16441fa81e70fd6)) (q (w 0x4b402187f104ba 0x24406e80d6825b 0x6d417280a90306 0x236c106828d09d6) (w 0x45c45c88290666 0x1a3c3468697017e 0x74c3d182b7025a 0x10c3f8825d027a))) (q (q (w 0x1fb2048c29b04f6 0x17e02f877d0a1a 0x1fac24b81670fbd 0x9ec048847d00ae) (w 0x1da202bc27b0052 0x1fac02187f10832 0x3e444e80c68123 0xa143f940a98b1a)) (q (w 0x113c29e80f0817f 0x2fe05f80430fe2 0x141c3be82590fd9 0x31e02187f10a26) (w 0x3443a282df0726 0x1f1206bc129017e 0x141c28887ed0e7a 0x2fc25b80430fe2)))))) (q (q (q (q (q (w 0x35c0f0807b0252 0xe8c454805e81bb 0x17440b887c500bf 0x35c02187f101ba) (w 0x17c40f5821081af 0x96c3c880570f6a 0x1fcc13080d7017e 0xf8407e40dd892e)) (q (w 0x1c843c840fd8f22 0x99412e87a30efa 0x45e02187f104aa 0x19143da805701f9) (w 0x1274068849b01ae 0x17c06840fd8bca 0x17e02187f10bca 0x226c3f682890ed1))) (q (q (w 0x1e8c2f280d708fa 0x1f7c02f87c501fa 0x164434682ed01ba 0x95402f87c5080a) (w 0x10c3f880fd0f46 0x1fc202fc0dd0fbe 0x1fb2068c0430b22 0xc3c04281610a0a)) (q (w 0x17c42ba83df0452 0x1a8441482ed127a 0x2fc23e80d10d1a 0x1fc412a80dd0fbe) (w 0x17c3f982c30086 0x1fc406e87df029e 0xc3c06340d18086 0x1ed40c387d303f6)))) (q (q (q (w 0x1f7c05f847d0b4a 0x1fc402f87f301ba 0x17e06887a30086 0x35c02f811701e1) (w 0x46402fc0430fe2 0x10c3f881e90fa6 0x1fc42098768817f 0x22da05fc0bf0086)) (q (w 0x1a1c06084910aee 0x2fc2c8868d1052 0x1fc412a822700be 0x29c3f982c30086) (w 0x7a402b87b50be2 0x1e4202fc0430fe2 0x113a02fc05f04b6 0x17ac05187f3039e))) (q (q (w 0xd202fc05f0f46 0xd641d847d059a 0xd4051c5df1135 0x2fe23c8126806b) (w 0x175a048c05f0121 0xb629f85df005a 0x3c2063c5df0311 0x11c3f640d1806a)) (q (w 0x35e02187f10a0e 0x1fc402f81630fd5 0x135c12340dd8086 0x138c270821901a6) (w 0x3c60fe814b1092 0xcba037c4e700dd 0x14b40d640fd805e 0x1b3c01441178d9e))))) (q (q (q (q (w 0x250208bc117011a 0x1b3c014874902b6 0x45c11880430fe2 0x2c0d280948233) (w 0x45c1188029035a 0x21da04ac6cf0232 0x2543e9840b0386 0x10c3f8805f0fd6)) (q (w 0x4242aa8528822f 0xe3412082cd02fa 0x208a08cc1f510e2 0x162c0a48127842e) (w 0x30401a811708aa 0x17e434a88b301c2 0x4d404a87d30816 0x1da4133805f0fd6))) (q (q (w 0x4a605280430fe2 0xa6407b84e50165 0xad416682e70212 0x9ac438824102d6) (w 0x45c22a858b0252 0x30434b833303ea 0x17e434a88b301c2 0x4d404a87d30816)) (q (w 0x1da4133805f0fd6 0x2ce05280430fe2 0x4640b582f9012d 0x4c204bc26b10e2) (w 0x49c0fa8243009a 0x3040598581012e 0x17e434a88b301c2 0xd43b48267026a)))) (q (q (q (w 0x1f4c205858b03ea 0x1fc402f87eb012a 0x29408b84550086 0xb9c09a8768806b) (w 0x170c3da8299056e 0xccc12a858b011a 0x134c08b84550d2e 0x17c3f580350f46)) (q (w 0x1f4c05280430fe2 0x1af44114035812a 0x29408b84550b16 0x35c3be4035806a) (w 0x21dc12a82650f46 0xaa4296808d08aa 0x29401a8029035a 0x2543e9840b0b16))) (q (q (w 0x10c3f8805f0fd6 0x267c05782e6806b 0x1a4426285c906c6 0x1df43b48135015a) (w 0x252c10486d104d6 0xccc34a867f10ee 0x1a3c43383bd0d2e 0x7dc10f824912ca)) (q (w 0x115401a858b0552 0x6b43f9852d011a 0x2543e9840b0052 0x10c3f8805f0fd6) (w 0x121c0db80fc809b 0x251426282e705d2 0x4d405686910c3a 0xccc026848f0ed2))))))) (q (q (q (q (q (w 0x1a5c43b88670cfe 0x259422a868f0d2a 0x87c2968249011a 0xa40d681f70552) (w 0x102c2c586d10fe6 0x17c3f580950fa6 0xa601a80430fe2 0x1fc081810710ed)) (q (w 0x251417382e9036e 0x1b4413d8769026a 0x219c12a840b0412 0x134c34b83330d1e) (w 0x2543e9805f0fd6 0x71201ac0430fe2 0xd4084804d8bbe 0x18a01ac0290f46))) (q (q (w 0x69c2d6874506f2 0x1ed42e28517008a 0x177c01186a8808b 0x1ed40fb82a9008a) (w 0xadc15f82c10112 0x2542c58209056a 0x1e8c01a802900be 0xa402187f101a2)) (q (w 0x28c0e4874c8047 0x2743d185070fda 0x3743468829061e 0x1ed42ef814d005a) (w 0x1fac011879100ae 0xa602187f100be 0xbb41ef847d03c5 0x1f4c20580dd0d1a)))) (q (q (q (w 0x177c0a687df018e 0x8c3c880570f6a 0x10c3f8805f0fd6 0x7c40e340298052) (w 0x8342e48104806b 0xb82013c2a1004e 0x1da409a808108ba 0xe4289865b0cea)) (q (w 0x9c45988670da2 0x1a5c19980290fe6 0x1a3c45c86950cfe 0x8c3c8825d01ba) (w 0x17c3f580430fe2 0x974469403982e2 0x14b414581ca808b 0x8c40d28029035a))) (q (q (w 0x251435787d3103e 0x1ed4296803906c2 0x219c02f87eb00ae 0x22e40228029035a) (w 0x8c3c880dd0d1e 0x8e04880430fe2 0x201a01cc8270b21 0x143de4043800a)) (q (w 0x17e0fe884880af 0x213a031c14102fd 0x57c363831d0136 0xa600d802880ff) (w 0xe63fd80390085 0x47a044c25d0a31 0x9e2048c2a5033a 0x94c3d54095800a))))) (q (q (w 0x1a04bc0050dae 0x19a003c5e5014e 0x14fc2ba861300e6 0x19e29685df000e) (w 0x18f4272887908d5 0xacc0df81bb032e 0xb429f801b022a 0x2544026852d000e)) (q (w 0x19c41f85df00ce 0x1438040078a5a 0xb6002806a8037 0x262a026c5070ed9) (w 0x137c196406784ce 0x1ce00287fe80d7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,13691756725),(2,249),(3,2089195),(4,13825851550),(5,8154420250116736983189),(6,15101018170),(7,604186376143618027993171329179),(8,963871487609323683),(9,981891933634003099),(10,1062978719508504739),(11,102261091418145),(12,1062978720179380399),(13,15034138713),(14,215425143324316055107249823748),(15,3136257270044453732370),(16,1677910021),(17,1785946),(18,121510330785973),(19,7140200555202504652824082695757853),(20,2089050),(21,614082944839155207476097794104),(22,15034122329),(23,1769956437951479812),(24,1783467236833591300),(25,140753260683445),(26,8707709974640019710116),(27,73753145925589205517770901),(28,1693493112901451832),(29,9371792768990681841823),(30,1058448729051619482),(31,1376393),(32,1638537),(33,17046683768),(34,169332911284269),(35,9003051542850559189161),(36,1805985234970443780),(37,96725281459813916304801824),(38,15436029976),(39,855785096552456355),(40,222656339492894),(41,8707822572328157880489),(42,1144041311227420798),(43,12483231802),(46,13691617436),(47,9003069580890380656823),(48,2988723862498156331038),(49,128654538793125),(50,1648378493627318303),(51,206716306989081),(52,421996659746861352280342699212297270927382),(53,1058470720827883719),(54,94569275646117),(55,1071986469458370723),(56,959373385405841557),(57,15436021862),(58,614088083216772623535689056406),(62,130305551278274),(63,65289927318518904305131699),(64,56498437496292590900111765359844073476),(65,11437990249676680904800),(66,7748648029806490263139349709652023),(67,1098993769746096291),(68,12080586809),(69,1540292101362344015),(70,129757137559733),(71,12618117935304666701846),(72,842272647866065050),(73,13020651699),(74,12416614568),(75,1491001),(76,990910129817362633),(79,837767947586076827),(80,63475763668198435427893396),(83,17114603707),(84,8117540287063461896354),(85,10330573027183562006550),(90,959373384130732181),(91,13020618931),(93,98966986522773),(94,139650460450868),(95,995412628188053667),(97,117111747330249),(98,71333560175305834697695396),(99,17114505403),(101,7859159752747676704937),(103,10256777031044749778962),(105,968380584794800279),(108,117660831891607),(109,981891931754954907),(111,9002835366219215036564),(113,968391031833305283),(114,1013428127954075829),(115,1040455773166674121),(116,128654940790836),(117,123160269340847),(118,15033917536),(120,604184562828671077094010609847),(122,986394983572717723),(124,14295916706),(127,16040911006),(128,837759151493054619),(132,1917114),(135,15033704597),(137,4464526444837890195512),(141,93696215524059499335180319),(142,1035951067718426709),(143,846779546430947482),(144,16443195450),(151,36573585103538989077823519),(153,15906611413),(155,1076483471210889374),(156,15033704604),(159,129208119910569),(162,126456052408487),(163,8707903644818099069097),(165,1099002567986733239),(166,140754602877115),(168,139651399532665),(169,846821717296752795736613928982),(170,15906726044),(174,130303403532450),(175,13020602547),(178,131406405214396),(180,10847144907794660253730),(182,167680758104094),(186,17047576702),(189,8523413676736950714534),(194,9150409311109021220904),(195,15101239483),(197,1941660),(199,16040943774),(202,134156191015125),(204,614092012225677362780935061652),(205,9003069580890380624053),(208,1058466873006850204),(212,69823804871354847736512663),(213,71939794188730202393526444),(215,4464535452037144838166),(217,14698569890),(218,11807303349947962138669),(222,5152336221774437617514018921349215),(230,103372529342764646612533335),(232,1396176911138742319),(234,1153048513368162479),(236,70729171052474814881349786),(237,1058449279075770522),(238,139653681676340),(239,1396163716932083743),(242,103916332425365),(247,127006881923230),(249,126456320434234),(252,115463853326531619587547183),(253,4464535452037144952888),(258,7932973754488771240105),(261,3579082731498989084697),(269,1067454278904684692),(270,7859155249697805148329),(272,9002839870919159349396),(274,73751633161954827477205143),(278,11438125272444625674278),(280,14832804012),(281,11806353088777319522335),(282,127008827957397),(285,8523301090044801261718),(294,8523287579795943514278),(295,819721658540924933),(296,1062978718233223331),(301,1843381),(303,1144037462735388731),(308,127008761045161),(331,1040456322788008085),(334,11363460092572981239833),(339,9002929945110730014868),(349,873801694353637530),(350,972888033585070151),(354,14647174204573161676866),(364,139650796044470),(365,17047289982),(374,3383639),(375,129208120172745),(381,17047027838),(382,999917878962200774),(384,1071985919098699932),(389,112163609419970),(392,12618036870511374032969),(395,7047484994707095077000),(409,3547457),(417,139653412798585),(434,12986944728738331992096),(436,13624737989),(448,4464548962834483421213),(476,106393737231254392731795542),(479,12544222867670566346781),(482,537330359618640486694688931999),(483,73753109108662251763941538),(499,112712626946228),(507,12986944727088997507152),(508,1099005316765753507),(519,1008922878186299481),(522,5030592245342030360152408197726389),(523,136354475868249),(565,130857655943338),(592,139650460467263),(598,1144037465621479638),(611,1071985916481134748),(617,1693419986855043127),(629,1396148323836420118),(663,1071985919098577069),(728,1040453574143418569),(760,16376406203),(768,15436415097),(770,1004406083547447455),(781,8707921659766834151599),(784,100066162565269),(790,139646433239073),(798,1071985919098437788),(800,1071983718196240547),(805,8154005864518749978644),(812,73752592482718653592477844),(815,128657222787158),(816,846779546229661850),(817,106398090135931332913127456),(821,124808261599429),(824,73752002110347100885827732),(831,3514721),(833,614082641722238621718240624804),(836,14905469169396917846062),(840,544988887534764057),(848,3383679),(849,128656686538949),(855,13691756731),(856,7859263338287885222045),(857,153937533927429),(864,140753864720565),(866,73751411801025943633731747),(869,71637488735172821102379162),(870,1071983720075485385),(871,17114505397),(881,8523224525002509721750),(884,1062978718635778217),(894,206720400826456),(900,123159664599129),(902,8523364145386782736542),(908,9002956967258451517603),(910,130857387614403),(912,1040435979809628329),(920,128656283213930),(922,1144037459110404121),(926,1071983719337238694),(928,12618117935304666701894),(936,123159665344601),(938,9372063005311704744025),(960,933477520046607800197427216444),(996,7859159753297432559780),(1030,1117015867253129305),(1031,113811936993429),(1034,1062978719843868847),(1039,129757137772732),(1044,3383607),(1046,4686017983609626648601),(1047,128657827389637),(1060,1099007517198532786),(1063,968391031363518614),(1064,130857656139978),(1068,169328549208069),(1070,8523251547150365376681),(1072,9003006503005659103389),(1075,3416405),(1078,9371954898027645567102),(1081,126458065264724),(1082,4464508415594027458596),(1083,4464526445387645911060),(1085,1396185707231764518),(1087,73752813897709427480871099),(1089,122608030015637),(1091,1099007515990450354),(1094,57430839444746905639542934),(1109,1144036913717887150),(1110,614092010675975200960264028308),(1111,106663500767381),(1113,3514649),(1116,3416373),(1122,1040432131384615062),(1123,1071983720075550921),(1124,1144013269855313977),(1126,8265105217605241397306),(1131,1035927978377003071),(1132,1053942376886517823),(1138,1396163717200535577),(1140,11275280441),(1143,1058458075168858268),(1145,15033426016),(1146,129757137698997),(1149,990910129817329860),(1150,1058448728917385385),(1152,1153051261744545979),(1155,1053942376483864633),(1158,128657893703713),(1159,693314129667968628922786463766),(1160,12618144953603694714950),(1166,140753327587509),(1167,128657088569428),(1171,11806353090426855399449),(1176,139649252049017),(1186,1531277205526192205),(1202,1693419986855043128),(1203,36573400640615595303673875),(1222,12080865429),(1223,8781690634857772146863),(1224,1099007515789025443),(1225,11806353090426788290585),(1227,10256777031044749778965),(1229,12617996333166656823363),(1248,15033172059)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108728 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1f6a04dc0050ee1 0x1421c409d800a 0x2b600287e68147 0x1f32057c005086d) (w 0x1440140b3800a 0x35e00286e081a3 0x9da06ec0050f09 0x1420b40e1800a)) (q (w 0x3f6002818481ef 0x1d52081c0051019 0x143414105800a 0x4560028414820f) (w 0x1d2015c0050055 0x144564075800a 0x160028198822f 0x5e427080d3048d))) (q (q (w 0x8a08cc57d09c6 0x2324021412788a6 0x4b648380d08253 0x2fa098c5890329) (w 0x11dc04c40bf8406 0x35e12780d68133 0x1b3209ec58b0d81 0x16c33841418a8e)) (q (w 0x76010801c8293 0x272010c2390351 0x162c32c409d90e6 0xde2c68036829f) (w 0x8a016c02d121d 0xebc01141638752 0x5c60d9802282cf 0x8a0bec3530045)))) (q (q (q (w 0x127c011417f86b6 0x6161ac80228307 0x8a0c4c4630045 0x128c01141958926) (w 0x6662368022832f 0x8a0cec34f0045 0x111401141a988d2 0x6ce2248022835b)) (q (w 0x8a079c0f30045 0x111c01140ef81de 0x6fe2378022836f 0x8a0e1c4410045) (w 0x113401140f581ea 0x71e2258022838b 0x12b2011c4510045 0x10ec07d41c98876))) (q (q (w 0x36e21d80da81f7 0x12ca009c43b0025 0x8dc01041cb8876 0x53e02d814e8043) (w 0xee203fc41f00fd 0xac402341cf8036 0x8410d857500ba 0x11e1358721028e)) (q (w 0x5de271817702f5 0x8940a38535008d 0x842ba84e1046a 0x7d40bb8243047e) (w 0xa400380e8808f 0xa42d380d081d3 0x1ce2848072828f 0x5de0ec80eb0389))))) (q (q (q (q (w 0x3420bdc4e310fd 0x74e02180d18b42 0x20bc351880f0389 0x71c441802283b3) (w 0x78e09180fa83c3 0x60e0cb81830011 0xb240bc8095047d 0x1d204ac1fd04d2)) (q (w 0x52404882350306 0x664270805d01ea 0x7dc1fc8581037e 0x2460b3858b011a) (w 0xee03b80630075 0x18e08f866100c5 0x7120a4c6af0b85 0x3bc01141e781ea))) (q (q (w 0x7ae0be81c683d3 0x1720f6c1850a41 0x148429781ff82fa 0x7fe0ff85208403) (w 0x7b626f855103d9 0x15f427280f50529 0x5fc27285208407 0x81c26380f4840f)) (q (w 0x48c04f40f581de 0x1c204fc023038e 0x8262c6815f0d8a 0x12622e80490ce5) (w 0x4dc07581ab03a5 0x71c2dd81230996 0xc1b483730046 0x53c1ea83d90552)))) (q (q (q (w 0x7d41248589043e 0x58c0d483dd012e 0x874007808c81d7 0x4541b481e10046) (w 0x58c0d48589015e 0x26c13180dd04b6 0x168c1ee824901d6 0x3ec050400f8086)) (q (w 0x37c10280d3078a 0x26c183826301ba 0xac411883d507b2 0x87c0e082a90006) (w 0x7d412485890442 0x75c16e40eb874e 0x13c1218191024a 0x142407e404f82d6))) (q (q (w 0x1ce462807281fb 0x3f411f831705b9 0x7d4124807301aa 0x25c04d826301ba) (w 0x3f615780ca80e7 0x824365803b01b5 0x14c38c87c90342 0x3f411880730552)) (q (w 0x26c020826301ba 0x9242c480eb0172 0xe9c04b80b303ea 0x14e05c818a8077) (w 0x92410f8073903e 0x2ce04b81f50b12 0x784027819d00e1 0x60a027c1f503ca)))))) (q (q (q (q (q (w 0x34c0e3824302de 0xf6406f8369060e 0x2cc1548003009e 0x7d412485890082) (w 0x1060d483a7012e 0x13e06e82630135 0x3c056803b0082 0x460b58010801f)) (q (w 0x3a01dc3a701f2 0xc24001400f8d9e 0x1062c4821f07b2 0x1c42d1819d0185) (w 0x2e402e80990022 0x8c40fa803b0082 0x3c367804301fa 0x3e0278249012e))) (q (q (w 0x2e402e815b11d1 0x1624001821f0f92 0x3c04b81f50492 0x13e13287868023) (w 0x10404dc0af07a9 0x99c02640418b12 0x1b8c14b8020809b 0x10402681f510ba)) (q (w 0x96c00884770076 0x25c00788e903ea 0x63c23540218492 0x144413387628077) (w 0x3c00880210132 0x462d181a8801f 0x8606886cf0085 0x234020c5a500ad)))) (q (q (q (w 0x41c0058116809b 0x8c42c481f711fa 0x14b400a80330b6a 0x14b4008804c80af) (w 0x8636780430042 0x382026c17d03c1 0x1f204bc21f02ae 0x2e400283d505e2)) (q (w 0x1f6057881f0316 0x16241d3805307b1 0x4242d181e880a7 0xda4185871d0686) (w 0x14c0c585350abe 0xe9c2c485bf103e 0x96c2c4807d0042 0x14b440f40538d9e))) (q (q (w 0x542029c05300fb 0x12043f440ad8b46 0x2b40d440b388fe 0x45a029c02100a6) (w 0x7dc15380ad82b6 0x2b6056822281b7 0x8c42c480bf01b5 0x56405640db88ee)) (q (w 0x1b3c02940ad8446 0xd5c0cf800880a7 0x13940c783010c7a 0xb64009812a81bb) (w 0x37409c805701b2 0x6a40e4823108f2 0x18b4260401388e2 0x1e403540578b46))))) (q (q (q (q (w 0x1ae0f180fb07e6 0x58c0f081d907a1 0x2cc25e40798b12 0x1fdc2d087fa81b3) (w 0x6c34a867f01b2 0x3760c5881e81b3 0xbdc1a0839901b1 0x7dc05f80710b02)) (q (w 0x9422a80530b12 0x1cc0d483cb079e 0x2cc02b40d984b6 0x11540d480d90106) (w 0x1a54414867f00e6 0x1bf412d801b0d1a 0x15e12d801b0042 0x3663f080b3039d))) (q (q (w 0x19fc06c82bd1221 0x6c346869505da 0x32c01f89310b22 0x6a411883cf0796) (w 0x6c02b807308aa 0x14c010800f04b6 0xbf202bc0e5007f 0x38c1ce80090c0a)) (q (w 0x2c0628071063a 0x17420f81f7017e 0x2e09980b90132 0xfc205fc29701cd) (w 0x1ec03b86210396 0x107c03881b1063a 0x5140c98215010e 0x18040ad81f1006a)))) (q (q (q (w 0x2fc05c805d074e 0x26401085890016 0xfc03981a90266 0x1802005c05300ae) (w 0x17400580cb017e 0x14c05c803f0132 0x20bc0e2400b8042 0x25c35840358046)) (q (w 0xf1a01fc57f01f2 0x3840ab818d0a06 0xce40af8223043e 0xfc1ea83d9060a) (w 0x50c27e8600807f 0x87c135815d00da 0x14dc01f81f50446 0x162440f80dd02ca))) (q (q (w 0xfe029800b0042 0x3643b9820b0f59 0x20a433f85a30106 0x36c2c8868d0d2a) (w 0x6a422a8021001e 0x168c49840578036 0x96c01080570196 0xfc11881a90016)) (q (w 0xc8409181ca80af 0x34c42783ed0142 0x57c11180ad02b2 0x15c20f83d7060a) (w 0xfc0d48231004a 0x14c2c4800b04b6 0xfe03e800b8d9e 0x141c3fa882d0ed9))))))) (q (q (q (q (q (q (w 0x8400980bf02ea 0x6a4238845500a6 0xcc2d9801500e2 0x56367800b007e) (w 0x57c03f86cf0025 0x14c2c48015015a 0x4e005803f0462 0x212411880cb0c01)) (q (w 0x4c0fa80250b12 0x2e010803f0016 0x4e3df88e50fd1 0x16240b1807907a9) (w 0x961548108802b 0x4c3d640338016 0x4c401940138ee6 0x60c3748116807f))) (q (q (w 0x48c1b780af0202 0x71c01183d907aa 0x58c0be81e1013e 0xaa423b82b10b12) (w 0xcc00580030a62 0x168c0094053807e 0x4e2c8868d1052 0x14c02bc5a302e9)) (q (w 0x4c0be40538066 0x14c04c80c30036 0x840078033007e 0x1b3c00580030552) (w 0x1d842d287728027 0x5402683d48067 0xfe23b858902c6 0xcc2d1873505cd)))) (q (q (q (w 0x72026c6970666 0x1d04047899b0626 0x1fa43fd82b908fe 0xcc2d187bf0f9e) (w 0x1a3417680f7009a 0x2a409d803f0b22 0xa64010800f015e 0x2c00184770552)) (q (w 0x223200ec25b01ee 0x65c0c1803b0c36 0x139c44381c701a6 0x160429a847702fa) (w 0x740848589074e 0xc157801303ea 0x28201fc00b0552 0xdc2c080d300d6))) (q (q (w 0xaa42c48991110e 0x941d381f50562 0x2c009801d007e 0x7840be81088027) (w 0xaa42c4816307b2 0xc009830908ee 0x184261401d8016 0x4bc05981350cc6)) (q (w 0x1efc3f487fb0572 0xbb433f80330b46 0x16443468695009a 0xaa414c8021001e) (w 0x26400d833106c2 0x96c00580030026 0x422005c6cf003a 0xd2007c131030e))))) (q (q (q (q (w 0x19ac2934013931a 0xda4011401b86d2 0x76088810b07b2 0xf42010c5a30085) (w 0xd41e84025815e 0x162400580af131a 0x3c2c4809b001e 0xce0e981510b46)) (q (w 0xd607a80f3031d 0x168c011c17d0046 0x200402f81cc806f 0x1f3c3f480b30622) (w 0x1a3417680370ff6 0x8c08180890b22 0x170c35780230042 0x2c2c480330a5a))) (q (q (w 0x4616d8011001e 0x4400780af0029 0x6c01240218352 0xf9c00e82b30376) (w 0x2c2c4852d103e 0x840d48011001e 0x1efa00ec5a30037 0x4400d801d0b56)) (q (w 0x26341b480048023 0x122002c1c5038e 0x1cc200dc4c106ca 0x5f40a4401d8b42) (w 0x16240d3803b0a5a 0x7406840218352 0x140cb81830042 0x442c4800b0352)))) (q (q (q (w 0xfca002c2db001e 0xb2416580d30e1a 0x460a580f109c2 0x42002c5a30009) (w 0xb6a008c14b09c6 0x16943d74005800a 0x1402080050a22 0x168c0b1400585b6)) (q (w 0x1616d80050043 0xaac35783090379 0x11f40e280ef01ba 0x960d4800b0b12) (w 0x23ca019c0230d5d 0xcc2e14037801e 0xce0d485890a5a 0xee019800b03b9))) (q (q (w 0xe0c01fc0510d11 0x77c0fc85cb010a 0x1f943d488d907be 0xbb441486a10b42) (w 0x22438485910d1a 0xa42024c00b001e 0x1360d480dd01de 0xf644c680bb02ed)) (q (w 0x13435782ad0612 0xcc0d4800b0b12 0x14614f801a809b 0x16843c08027121a) (w 0x1240fe804d056a 0xccc01d80370d66 0x1a5c45c88b30cfe 0x942c8868f0d2a)))))) (q (q (q (q (q (w 0x2c04483bb0e12 0xde00780050066 0x107c47d801307a9 0x16240d48033006e) (w 0x3442d180050016 0x4c2d180328027 0x114055801a8027 0x249a019c1350192)) (q (w 0x13415a838100a2 0x4d401987ad03fa 0x1e6c1dd80250ee6 0x1c243fd86e50016) (w 0x963f48043001e 0x2012019c05505f5 0x9401bc5a702ea 0x22cc34788b9000a))) (q (q (w 0x1a5c19986950cfe 0x3c00981290072 0x16c41a140258016 0xd0a01dc04308fa) (w 0x37418280b502f6 0x107c2c488fb07aa 0x9400280990d5e 0x1a42024c0130086)) (q (w 0x1dcc02484550076 0x4c02187fb004a 0x84009c005001e 0x4e0098163006e) (w 0x6a010c5a51199 0x16940138045002e 0x8405e885911e6 0x1a3c45c80130776)))) (q (q (q (w 0x1a5c19986950cfe 0x3c04487090b22 0x7ca00bc5a30016 0x6a400a85a505de) (w 0x1400b841f0026 0x5600980410b46 0x12c15c848302d9 0x4d44c9829d0036)) (q (w 0xa6c37283bb0ee6 0x1fa408285ab0466 0x19fc43681810ff6 0x11434b83330d2a) (w 0xe434788b90086 0x4a43cd87bf001e 0x16ac0d440178016 0x162400b841f07aa))) (q (q (w 0x1a3c45c820d014a 0x1efc14d800f0072 0x2e00581290f36 0x1efc00585ab02c5) (w 0x160028013002a 0x1c084400b818e 0x79a002c00b000a 0x74401f400b82e2)) (q (w 0x5540ff400f8236 0x123406681ae8027 0x362d2800c802b 0x554009805b11e9) (w 0xdf41bf81fa802f 0x862d087fc8037 0x235a00ec01d02a1 0x141c01040258a0e))))) (q (q (q (q (w 0x3cc0ca81c48043 0x242d180278312 0x15d42bb814103aa 0x741d185eb0be2) (w 0x9a01bc021001a 0x5040ea80090b4e 0x17ac2f885750aee 0x201408483430746)) (q (w 0x240200ec01d006e 0x14b42f581890046 0x9e2d185f10aee 0xde00e8175003a) (w 0x7401b800d02e9 0x3201bc1d3003b 0x740218037004e 0x762d281f2801b))) (q (q (w 0x1aea013c2a91239 0x6640f5403781ae 0xee00688f28073 0xaa40c580ef0d95) (w 0x59c2c583f90122 0x11e0b98046808b 0x12601d84850cbd 0x422025c0c100e9)) (q (w 0x1360068005008a 0xfaa028c005123d 0x2446383290146 0x1d404a80d501fe) (w 0xb2008c0110aea 0xb600880750182 0x23643d4804b0455 0x22cc2d2802d0b42)))) (q (q (q (w 0x259434686951052 0x14026808900a2 0x59c01d847d001a 0xb62d180210092) (w 0xf7c2e58383001d 0x1f9409688d90f52 0x1a8441482ed0b42 0x13bc37e840b0d1a)) (q (w 0x1cf43e5400f8816 0x14e443d851102c2 0x4b446c87a90b96 0x1a3435088290b42) (w 0x3e20586fd001e 0x1e0c0b9824d0475 0xc3c28887cb0a26 0x4240a983df0182))) (q (q (w 0xbb400285a10fca 0x102c016800d0d1a 0x4641f4898e8093 0x3fc0bc82c9048e) (w 0x7f400881970306 0x59c2d087bb008a 0x3400285a50092 0xb401d8051001e)) (q (w 0x23a402387628023 0x14444b282490112 0xb4007801100ce 0x168c01080510076) (w 0x4d40648068801f 0x1a54459868d1052 0x144417d81810ee6 0x1f7400687fb0816)))))))) (q (q (q (q (q (q (w 0x3c3d68255000a 0x343fd87e90906 0x2043b94011801e 0x22e443386e50a22) (w 0x144c34a88b30d1e 0x4402281dd0043 0x1f7400687fb0212 0x3c0198005001e)) (q (w 0x1fa2008c00f0686 0xb634682ed039a 0x58403a819703dd 0x1efc275822d0182) (w 0xb40b38045064a 0x144402a87cf0f5a 0x343fd840b05f6 0x20a4002800f0fba))) (q (q (w 0x3c1a180110d1a 0x1eb402a83428023 0x440278255005b 0x843fd4011801e) (w 0x1e6c00680050fba 0x202008c00f0022 0x1a3c45c88670a22 0x42010c6951166)) (q (w 0x4600788050b4e 0x4417d84d30059 0x1400787dd0ff6 0x33a007c1d3001a) (w 0x21401f40018002 0x172c0fd808b03a2 0x1fda008c485002a 0x4aa00ac7d90816)))) (q (q (q (w 0x88c00488af021e 0x68c0dc819f05b2 0x70c0db80130402 0x57c00188f5037e) (w 0x2144103852302fa 0x3429e84df03da 0xe2c5800f0a5a 0x47c0df819911dd)) (q (w 0x14b401a82a9011a 0x4c001801c8027 0x6fc0054003801e 0x24c35782911156) (w 0xd400c806f0402 0x137c290817d040e 0x2e007852d0a7a 0x1eba009c5a50f61))) (q (q (w 0x4428887b305de 0x145c47985a50f3a 0x3c00580130942 0x1a3417688290d42) (w 0x3400180890b22 0x14439400b800a 0x265c32540138016 0x6623e8489038a)) (q (w 0x7e4032800102d1 0x59c01080190b96 0x185c31386850a26 0xefc0da802f0fc6) (w 0x251400882290456 0x219c01b87a70f2a 0x20a4350868f1172 0x1a5c199868d05da))))) (q (q (q (q (w 0x145c00985070b22 0xd400580030112 0x34076800f0a5a 0x2c00e800b004a) (w 0x272000c00f02ea 0x4207875105de 0x474006800f000a 0x4207875105de)) (q (w 0x6007800d000a 0x714001c1bf00b9 0x6fc0f4400b8072 0x694004805d030a) (w 0xa4414a81710596 0xf40fe86af03b6 0x8c12881708013 0x24008c19902fa))) (q (q (w 0x23d2004c52d006a 0x5f42c5819b035a 0x137c09f852104be 0x5a009c52d0a7a) (w 0x23d402c80390af6 0x66c29081b3035a 0x162c296853d09be 0x662d287b8802f)) (q (w 0x3c0008009002e 0xac1878640802f 0x21240b38171119a 0x4c1038121016e) (w 0x64004852d0a7a 0x3400280170112 0x141c00780010012 0xaea000c00f02ea)))) (q (q (q (w 0x2c09381a502fe 0x2e29680350d5e 0x15e40d280030b85 0xe35782910526) (w 0x22ac0d382031029 0x76c0b8800b0006 0x3c29680350d5e 0x104007852d0022)) (q (w 0x102001c0010086 0x10c00780030012 0x15c00740018002 0x43403140018002) (w 0x7dc013818b10c2 0x42409e858b0552 0x2001c0010bbe 0x532001c003000e))) (q (q (w 0x29c08440098bbe 0x2e00080070002 0xb12006c5a70fb1 0xa7c1fb80310036) (w 0x1a540fd88750cfe 0x2c418182ff003e 0x44c4b3896508fe 0x1b743f2851110ee)) (q (w 0x3e4e085a708ae 0x3a004c0090211 0x24044800d0a0e 0x40748029000a) (w 0x52001c0030016 0x2c00180290b4e 0x40038001000a 0x400381468007)))))) (w 0x6 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108728 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4157,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u121 Z1258 121),Z2229,Z3341⟩,⟨(R u7 (R u6 Z316 6) 7),Z1457,Z2385,Z3763⟩,⟨(R u6 Z648 6),(R u50 Z1707 50),(R (R Z2644 u116 116) u123 123),Z3956⟩,⟨Z951,(R u7 Z1976 7),(R (R (R u121 Z2945 121) u123 123) u125 125),Z4042⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1319,Z2252,Z3437⟩,⟨(R u65 Z412 65),(R u32 Z1493 32),Z2420,Z3880⟩,⟨(R u71 Z726 71),Z1777,(R Z2747 u125 125),Z3978⟩,⟨Z1035,(R u120 Z2049 120),(R u61 (R u57 Z3116 57) 61),Z4066⟩⟩,⟨⟨(R Z189 u76 76),(R Z1371 u123 123),Z2304,Z3578⟩,⟨Z474,(R u32 Z1540 32),(R Z2458 u64 64),Z3910⟩,⟨(R u65 Z824 65),(R Z1846 u116 116),(R u120 Z2835 120),Z3996⟩,⟨(R u70 Z1100 70),(R (R Z2141 u41 41) u58 58),(R u126 (R Z3208 u125 125) 126),Z4102⟩⟩,⟨⟨(R u7 Z286 7),Z1391,Z2357,Z3710⟩,⟨Z550,(R u32 Z1590 32),(R u121 Z2528 121),Z3933⟩,⟨Z898,Z1905,(R u120 Z2888 120),(R Z4018 u76 76)⟩,⟨(R u71 Z1153 71),(R (R Z2193 u41 41) u59 59),(R u126 Z3293 126),Z4124⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1269,Z2233,Z3373⟩,⟨(R u71 (R u70 Z342 70) 71),Z1466,Z2392,Z3824⟩,⟨(R u70 Z664 70),Z1730,(R u52 (R u50 Z2650 50) 52),Z3960⟩,⟨(R u52 Z958 52),(R u71 Z1993 71),(R u126 (R u121 Z2978 121) 126),Z4048⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1344 u25 25) u59 59),Z2260,Z3546⟩,⟨Z431,(R u126 Z1514 126),Z2425,Z3897⟩,⟨(R u71 Z732 71),Z1789,(R Z2752 u125 125),Z3982⟩,⟨Z1048,(R u121 Z2096 121),(R u61 (R u57 Z3123 57) 61),Z4072⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1375,Z2313,Z3614⟩,⟨Z484,Z1571,Z2464,Z3917⟩,⟨(R u65 Z834 65),(R Z1850 u116 116),(R u120 Z2839 120),Z4000⟩,⟨Z1110,Z2150,(R u61 Z3227 61),Z4107⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1395,(R u126 Z2361 126),Z3718⟩,⟨(R Z601 u5 5),(R (R u32 Z1612 32) u64 64),(R Z2537 u114 114),Z3940⟩,⟨Z921,(R u70 Z1938 70),(R u120 (R Z2906 u116 116) 120),(R Z4023 u76 76)⟩,⟨Z1163,Z2214,(R u126 Z3302 126),Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1295 u58 58),Z2238,Z3382⟩,⟨(R u1 Z370 1),(R Z1477 u125 125),Z2411,Z3860⟩,⟨(R u70 Z676 70),Z1748,(R u52 (R u50 Z2661 50) 52),Z3964⟩,⟨Z998,(R u71 Z2000 71),(R (R (R Z3075 u58 58) u59 59) u64 64),Z4054⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1349,(R Z2271 u76 76),Z3563⟩,⟨Z440,(R u126 Z1526 126),Z2431,Z3902⟩,⟨(R u32 Z751 32),Z1799,(R u126 Z2787 126),Z3986⟩,⟨(R Z1056 u69 69),(R u121 Z2104 121),(R u126 Z3196 126),Z4079⟩⟩,⟨⟨(R u70 Z274 70),(R u32 Z1380 32),(R Z2327 u125 125),Z3619⟩,⟨Z512,Z1576,Z2473,Z3921⟩,⟨(R u50 Z854 50),Z1884,Z2844,Z4006⟩,⟨(R u7 Z1129 7),Z2164,Z3247,Z4113⟩⟩,⟨⟨(R u71 Z308 71),Z1416,(R u126 Z2367 126),Z3735⟩,⟨Z618,(R u65 Z1675 65),(R u52 Z2601 52),Z3945⟩,⟨Z931,(R u70 Z1946 70),(R u120 (R Z2910 u116 116) 120),(R Z4029 u76 76)⟩,⟨(R u120 Z1202 120),(R Z2221 u123 123),Z3318,Z4137⟩⟩⟩,⟨⟨⟨Z35,Z1312,Z2242,Z3427⟩,⟨(R u65 Z405 65),Z1481,Z2415,Z3866⟩,⟨(R u7 Z694 7),Z1763,Z2730,Z3970⟩,⟨(R Z1002 u116 116),Z2011,(R (R Z3099 u116 116) u123 123),Z4060⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1360,(R Z2275 u76 76),Z3570⟩,⟨Z466,(R u32 Z1536 32),Z2435,Z3906⟩,⟨(R (R Z791 u76 76) u96 96),Z1827,Z2806,Z3992⟩,⟨(R u70 Z1089 70),Z2112,(R u126 Z3204 126),Z4084⟩⟩,⟨⟨(R u70 Z278 70),(R u32 Z1386 32),Z2340,Z3690⟩,⟨(R Z522 u76 76),(R Z1582 u96 96),Z2485,Z3927⟩,⟨Z876,Z1892,Z2849,Z4014⟩,⟨(R u71 Z1146 71),Z2168,(R (R Z3260 u123 123) u125 125),Z4118⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1427 u76 76) u96 96),(R u126 Z2374 126),Z3758⟩,⟨(R Z628 u69 69),(R u65 Z1684 65),Z2639,Z3949⟩,⟨Z942,Z1958,(R u121 Z2934 121),Z4037⟩,⟨(R u121 Z1251 121),Z2225,Z3331,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4159,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u121 Z1260 121),Z2230,Z3351⟩,⟨(R u7 (R u6 Z317 6) 7),Z1460,Z2387,Z3776⟩,⟨(R u6 Z650 6),(R u50 Z1710 50),(R (R Z2645 u116 116) u123 123),Z3957⟩,⟨Z952,(R u7 Z1977 7),(R u126 (R u121 Z2973 121) 126),Z4043⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1320,Z2254,Z3439⟩,⟨Z417,(R Z1506 u62 62),Z2421,Z3881⟩,⟨(R u71 Z727 71),Z1778,(R Z2748 u125 125),(R Z3979 u76 76)⟩,⟨Z1037,(R u120 Z2054 120),(R u61 (R u57 Z3117 57) 61),Z4068⟩⟩,⟨⟨(R u6 Z255 6),(R Z1372 u123 123),Z2306,Z3579⟩,⟨Z477,(R u32 Z1541 32),(R Z2460 u64 64),Z3911⟩,⟨(R u65 Z828 65),Z1847,(R u120 Z2836 120),Z3997⟩,⟨(R u70 Z1102 70),(R Z2143 u58 58),(R u126 (R Z3209 u125 125) 126),Z4103⟩⟩,⟨⟨(R u7 Z287 7),(R u32 Z1392 32),(R u126 Z2358 126),Z3713⟩,⟨Z551,(R u32 Z1608 32),(R u121 Z2529 121),Z3934⟩,⟨Z907,(R u6 Z1918 6),(R u120 Z2889 120),(R Z4020 u76 76)⟩,⟨(R u71 Z1155 71),(R (R Z2194 u41 41) u59 59),(R u120 Z3295 120),Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1291 u25 25) u58 58),Z2235,Z3375⟩,⟨(R u71 (R u70 Z343 70) 71),Z1468,Z2394,Z3854⟩,⟨(R u70 Z667 70),(R Z1742 u114 114),(R u52 (R u50 Z2651 50) 52),Z3961⟩,⟨(R u52 Z970 52),(R u71 Z1994 71),(R u126 (R u121 Z2979 121) 126),Z4049⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1345 u25 25) u59 59),Z2261,Z3547⟩,⟨Z433,(R u126 Z1516 126),Z2427,Z3898⟩,⟨Z735,Z1794,Z2753,Z3983⟩,⟨(R Z1051 u69 69),(R u121 Z2098 121),(R u61 (R u57 Z3124 57) 61),Z4074⟩⟩,⟨⟨(R u70 Z271 70),(R u32 Z1376 32),(R Z2323 u125 125),Z3615⟩,⟨Z490,Z1572,Z2467,Z3918⟩,⟨(R u65 Z835 65),(R Z1851 u116 116),(R u120 Z2840 120),Z4003⟩,⟨(R u7 Z1116 7),Z2156,(R (R Z3236 u59 59) u64 64),Z4108⟩⟩,⟨⟨(R u71 Z301 71),Z1403,Z2362,Z3719⟩,⟨Z609,(R (R u32 Z1613 32) u64 64),(R u52 (R u50 Z2557 50) 52),Z3942⟩,⟨Z926,(R u70 Z1940 70),(R u120 (R Z2907 u116 116) 120),(R Z4024 u76 76)⟩,⟨(R u32 Z1174 32),(R Z2217 u123 123),(R u126 (R u120 Z3304 120) 126),Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1296,Z2239,Z3384⟩,⟨(R u65 Z396 65),(R Z1478 u125 125),Z2412,Z3861⟩,⟨(R u70 Z677 70),Z1751,(R u52 (R u50 Z2662 50) 52),Z3967⟩,⟨(R Z999 u116 116),(R u71 Z2002 71),Z3090,Z4055⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1350,(R Z2272 u76 76),Z3564⟩,⟨Z453,(R Z1528 u96 96),Z2432,(R Z3903 u76 76)⟩,⟨(R u32 Z755 32),Z1803,(R u126 Z2788 126),Z3987⟩,⟨Z1057,(R u121 Z2106 121),(R u126 Z3198 126),Z4080⟩⟩,⟨⟨(R u70 Z275 70),(R u32 Z1381 32),(R Z2328 u125 125),Z3620⟩,⟨Z516,Z1578,Z2482,Z3922⟩,⟨(R u50 Z860 50),Z1886,Z2845,Z4009⟩,⟨(R u7 Z1130 7),Z2165,Z3257,Z4114⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1422 u76 76) u96 96),(R u126 Z2369 126),Z3746⟩,⟨Z622,(R u65 Z1676 65),Z2613,Z3946⟩,⟨Z933,(R u70 Z1950 70),(R u120 (R Z2911 u116 116) 120),(R Z4031 u76 76)⟩,⟨(R Z1210 u96 96),(R Z2222 u123 123),Z3319,Z4139⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1316,Z2243,Z3432⟩,⟨(R u65 Z408 65),(R u32 Z1482 32),Z2416,Z3867⟩,⟨(R u7 Z706 7),Z1769,Z2733,Z3973⟩,⟨(R Z1003 u116 116),(R Z2034 u56 56),(R (R Z3100 u116 116) u123 123),Z4062⟩⟩,⟨⟨Z161,Z1362,Z2276,Z3572⟩,⟨(R Z468 u76 76),(R u32 Z1537 32),Z2442,Z3907⟩,⟨Z792,Z1830,(R Z2829 u56 56),Z3993⟩,⟨(R u70 Z1091 70),Z2117,(R u126 (R Z3205 u125 125) 126),Z4085⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1387 32),Z2342,Z3696⟩,⟨(R Z524 u76 76),(R Z1583 u96 96),Z2486,Z3928⟩,⟨Z882,Z1895,Z2850,(R Z4015 u76 76)⟩,⟨(R u71 Z1148 71),Z2169,(R (R Z3263 u123 123) u125 125),Z4120⟩⟩,⟨⟨(R u71 Z313 71),Z1428,Z2377,Z3759⟩,⟨(R Z630 u69 69),(R u65 Z1685 65),(R (R Z2641 u116 116) u123 123),Z3950⟩,⟨Z945,(R u7 Z1962 7),(R u121 Z2942 121),Z4038⟩,⟨(R u121 Z1252 121),Z2226,Z3333,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4161,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1261 121),Z2231,Z3352⟩,⟨(R u7 (R u6 Z318 6) 7),Z1462,Z2388,Z3820⟩,⟨(R u6 Z651 6),Z1721,(R Z2646 u123 123),Z3958⟩,⟨(R u52 Z955 52),(R u7 Z1978 7),(R u121 Z2975 121),Z4045⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1321,Z2255,Z3441⟩,⟨Z421,Z1512,Z2422,Z3883⟩,⟨(R u71 Z729 71),Z1780,(R Z2750 u125 125),(R Z3980 u76 76)⟩,⟨Z1039,Z2059,(R u61 (R u57 Z3118 57) 61),Z4069⟩⟩,⟨⟨(R u6 Z256 6),(R Z1373 u123 123),Z2307,Z3602⟩,⟨Z478,Z1547,(R Z2461 u64 64),Z3912⟩,⟨(R u65 Z830 65),(R Z1848 u116 116),(R u120 Z2837 120),Z3998⟩,⟨(R u70 Z1103 70),Z2145,Z3211,Z4104⟩⟩,⟨⟨(R u7 Z295 7),(R u32 Z1393 32),Z2359,Z3715⟩,⟨Z552,(R (R u32 Z1609 32) u64 64),(R u121 Z2531 121),Z3937⟩,⟨Z913,(R u6 Z1920 6),(R u120 Z2893 120),(R Z4021 u76 76)⟩,⟨(R u71 Z1156 71),(R Z2195 u59 59),(R u120 Z3298 120),Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1292 u25 25) u58 58),Z2236,Z3376⟩,⟨(R u71 (R u70 Z344 70) 71),Z1471,Z2401,Z3858⟩,⟨(R u70 Z668 70),(R Z1744 u114 114),(R u52 Z2656 52),Z3962⟩,⟨Z979,(R u71 Z1997 71),(R u121 Z2982 121),Z4052⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1346 u25 25) u59 59),Z2263,Z3548⟩,⟨Z434,(R u126 Z1517 126),Z2429,Z3900⟩,⟨Z739,Z1795,(R u126 (R u120 Z2781 120) 126),Z3984⟩,⟨(R Z1053 u69 69),(R u121 Z2100 121),(R (R u61 Z3129 61) u62 62),Z4076⟩⟩,⟨⟨(R u70 Z272 70),Z1378,(R Z2325 u125 125),Z3616⟩,⟨Z493,Z1573,Z2468,Z3919⟩,⟨(R u65 Z837 65),Z1881,(R u120 Z2841 120),Z4004⟩,⟨(R u7 Z1118 7),Z2158,Z3245,Z4110⟩⟩,⟨⟨(R u71 Z302 71),Z1405,(R u126 Z2363 126),Z3722⟩,⟨Z612,(R u65 Z1670 65),(R (R u50 (R Z2566 u49 49) 50) u58 58),(R Z3943 u76 76)⟩,⟨Z928,(R u70 Z1941 70),(R u120 (R Z2908 u116 116) 120),(R Z4026 u76 76)⟩,⟨(R Z1186 u56 56),(R Z2219 u123 123),(R u120 Z3307 120),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1298,Z2240,Z3388⟩,⟨(R u65 Z399 65),(R Z1479 u125 125),Z2413,Z3863⟩,⟨(R u70 Z679 70),Z1754,(R u52 (R u50 Z2663 50) 52),Z3968⟩,⟨(R Z1000 u116 116),(R u71 Z2003 71),Z3094,Z4057⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1353,(R Z2273 u76 76),Z3566⟩,⟨Z454,Z1534,Z2433,(R Z3904 u76 76)⟩,⟨(R u32 Z758 32),(R u52 Z1818 52),(R u126 (R u120 Z2793 120) 126),Z3988⟩,⟨(R u6 Z1069 6),(R u121 Z2107 121),(R u126 Z3200 126),Z4081⟩⟩,⟨⟨(R u70 Z276 70),(R u32 Z1382 32),Z2329,Z3645⟩,⟨Z519,Z1579,Z2483,Z3923⟩,⟨(R u50 Z863 50),Z1889,Z2846,Z4010⟩,⟨(R u71 Z1142 71),Z2166,(R (R Z3258 u123 123) u125 125),Z4115⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1424 u76 76) u96 96),(R u126 Z2371 126),Z3749⟩,⟨Z625,(R u65 Z1679 65),Z2632,Z3947⟩,⟨Z937,(R u70 Z1951 70),(R u121 Z2932 121),Z4034⟩,⟨(R u121 Z1246 121),Z2223,Z3320,Z4141⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1317,Z2250,Z3433⟩,⟨(R u65 Z409 65),Z1487,Z2418,Z3868⟩,⟨(R u71 Z720 71),Z1774,Z2736,Z3974⟩,⟨Z1032,(R u120 Z2043 120),(R Z3101 u123 123),Z4063⟩⟩,⟨⟨Z164,Z1365,(R Z2298 u41 41),Z3574⟩,⟨(R Z469 u76 76),(R u32 Z1538 32),(R Z2456 u64 64),Z3908⟩,⟨(R u1 Z795 1),Z1832,(R u120 Z2833 120),Z3994⟩,⟨(R u70 Z1093 70),(R (R Z2138 u41 41) u58 58),(R u126 (R Z3206 u125 125) 126),Z4087⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 Z1388 32),(R Z2354 u62 62),Z3707⟩,⟨Z528,(R Z1584 u96 96),Z2487,Z3929⟩,⟨(R Z894 u114 114),(R Z1900 u69 69),Z2858,(R Z4016 u76 76)⟩,⟨(R u71 Z1150 71),Z2170,(R u126 Z3291 126),Z4122⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1455,Z2382,Z3760⟩,⟨(R Z631 u69 69),Z1693,(R (R Z2642 u116 116) u123 123),Z3952⟩,⟨Z947,(R u7 Z1965 7),(R u121 Z2943 121),Z4039⟩,⟨(R u121 Z1255 121),Z2227,Z3337,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4166,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1263,Z2232,Z3372⟩,⟨(R u7 (R u6 Z319 6) 7),Z1465,Z2390,Z3823⟩,⟨(R u6 Z653 6),Z1724,(R u52 (R u50 Z2649 50) 52),Z3959⟩,⟨Z957,(R u71 Z1991 71),(R u121 Z2976 121),Z4047⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1322,Z2257,Z3500⟩,⟨Z424,Z1513,Z2424,Z3896⟩,⟨(R u71 Z730 71),Z1786,(R Z2751 u125 125),Z3981⟩,⟨Z1045,(R u121 Z2093 121),(R u61 (R u57 Z3122 57) 61),Z4071⟩⟩,⟨⟨(R u6 Z257 6),(R Z1374 u123 123),Z2311,Z3613⟩,⟨Z481,Z1552,Z2462,Z3916⟩,⟨(R u65 Z832 65),(R Z1849 u116 116),(R u120 Z2838 120),Z3999⟩,⟨Z1105,Z2147,(R u61 Z3226 61),Z4105⟩⟩,⟨⟨(R u7 Z296 7),(R u32 Z1394 32),Z2360,Z3716⟩,⟨Z553,(R (R u32 Z1610 32) u64 64),(R u121 Z2532 121),Z3938⟩,⟨Z916,(R u70 Z1935 70),(R u120 Z2894 120),(R Z4022 u76 76)⟩,⟨Z1158,Z2201,(R u126 (R u120 Z3301 120) 126),Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1293 u25 25) u58 58),Z2237,Z3380⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1476 u125 125),Z2409,Z3859⟩,⟨(R u70 Z670 70),Z1746,(R u52 Z2657 52),Z3963⟩,⟨Z982,(R u71 Z1999 71),Z3052,Z4053⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1347 u59 59),Z2266,Z3550⟩,⟨Z437,(R u126 Z1525 126),Z2430,Z3901⟩,⟨(R u32 Z749 32),Z1798,(R u120 Z2783 120),Z3985⟩,⟨(R Z1055 u69 69),(R u121 Z2102 121),(R u126 Z3195 126),Z4078⟩⟩,⟨⟨(R u70 Z273 70),Z1379,(R Z2326 u125 125),Z3618⟩,⟨Z496,Z1575,Z2472,Z3920⟩,⟨Z845,Z1883,Z2843,Z4005⟩,⟨(R u7 Z1127 7),Z2161,Z3246,Z4112⟩⟩,⟨⟨(R u71 Z303 71),Z1410,(R u126 Z2365 126),Z3724⟩,⟨Z616,(R u65 Z1673 65),Z2594,(R Z3944 u76 76)⟩,⟨Z929,(R u70 Z1944 70),(R u120 Z2909 120),(R Z4027 u76 76)⟩,⟨(R u120 Z1196 120),(R Z2220 u123 123),Z3317,Z4135⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1307,Z2241,Z3424⟩,⟨(R u65 Z403 65),(R Z1480 u125 125),Z2414,Z3864⟩,⟨(R u7 Z691 7),Z1760,Z2700,Z3969⟩,⟨(R Z1001 u116 116),(R u71 Z2004 71),Z3097,Z4058⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1354,(R Z2274 u76 76),Z3569⟩,⟨Z457,(R u32 Z1535 32),Z2434,Z3905⟩,⟨(R (R Z786 u76 76) u96 96),Z1826,(R u126 (R u120 Z2794 120) 126),Z3991⟩,⟨(R u6 Z1071 6),(R u121 Z2109 121),(R u126 Z3201 126),Z4082⟩⟩,⟨⟨(R u70 Z277 70),Z1385,Z2330,Z3689⟩,⟨(R Z521 u76 76),(R Z1581 u96 96),Z2484,Z3924⟩,⟨Z873,Z1890,Z2847,Z4013⟩,⟨(R u71 Z1144 71),Z2167,(R (R Z3259 u123 123) u125 125),Z4117⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1426 u76 76) u96 96),(R u126 Z2372 126),Z3756⟩,⟨(R Z627 u69 69),(R u65 Z1682 65),Z2633,Z3948⟩,⟨Z939,Z1952,(R u121 Z2933 121),Z4036⟩,⟨(R u121 Z1249 121),Z2224,Z3321,Z4142⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1318,Z2251,Z3434⟩,⟨(R u65 Z411 65),(R u32 Z1492 32),Z2419,Z3875⟩,⟨(R u71 Z723 71),Z1775,Z2742,Z3977⟩,⟨Z1034,(R u120 Z2045 120),(R (R Z3102 u116 116) u123 123),Z4065⟩⟩,⟨⟨(R Z188 u76 76),(R Z1370 u123 123),Z2303,Z3575⟩,⟨(R Z473 u76 76),(R u32 Z1539 32),Z2457,Z3909⟩,⟨(R u65 Z821 65),Z1843,(R u120 Z2834 120),Z3995⟩,⟨(R u70 Z1097 70),(R (R Z2140 u41 41) u58 58),(R u126 (R Z3207 u125 125) 126),Z4089⟩⟩,⟨⟨(R u7 Z285 7),Z1389,Z2356,Z3708⟩,⟨Z548,(R Z1585 u96 96),(R u121 Z2525 121),Z3930⟩,⟨(R Z896 u114 114),(R Z1901 u69 69),(R u120 Z2887 120),(R Z4017 u76 76)⟩,⟨(R u71 Z1152 71),(R (R Z2191 u41 41) u59 59),(R u126 (R u120 Z3292 120) 126),Z4123⟩⟩,⟨⟨Z315,Z1456,Z2383,Z3762⟩,⟨(R u6 Z644 6),(R u50 Z1701 50),(R Z2643 u116 116),Z3955⟩,⟨Z950,(R u7 Z1967 7),(R u121 Z2944 121),Z4040⟩,⟨(R u121 Z1257 121),Z2228,Z3339,Z4155⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
