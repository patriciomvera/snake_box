import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s2441559 : Store4 := (node (node (node (node (node (lf 286739) (lf 66524279136309) (lf 53332555767885) (lf 3522881)) (node (lf 102815008776339) (lf 4228358201) (lf 876643) (lf 3473791)) (node (lf 99517413499043) (lf 58829979623499) (lf 7449960495) (lf 123158724870216)) (node (lf 7449485359) (lf 12544182333624451366932) (lf 141304157569248) (lf 7449485359))) (node (node (lf 13691617436) (lf 32439015923739) (lf 123709890928797) (lf 3359063)) (node (lf 14832378013) (lf 13356277955) (lf 15503769766) (lf 2064508)) (node (lf 127005875364007) (lf 14027432139) (lf 141303419363537) (lf 126458199326806)) (node (lf 3288703017) (lf 122609976533143) (lf 3244301) (lf 3288703017))) (node (node (lf 10403094675) (lf 4094074925) (lf 6376054863) (lf 3424613)) (node (lf 14966595743) (lf 1630279) (lf 7583899689) (lf 109963242962996)) (node (lf 32438747504683) (lf 14027448519) (lf 141303956054201) (lf 131956831289446)) (node (lf 3959840803) (lf 66526963769417) (lf 3326229) (lf 3959840803))) (node (node (lf 47832447049751) (lf 516155) (lf 12986944728738600517664) (lf 3449251)) (node (lf 2885984291) (lf 963883583378350274) (lf 7584194605) (lf 126456051843126)) (node (lf 7315234853) (lf 132506252353737) (lf 208915598770236) (lf 7315234853)) (node (lf 101167217803412) (lf 51133398278171) (lf 3375413) (lf 101167217803412)))) (node (node (node (lf 1597587) (lf 8120639541) (lf 68725987057693) (lf 3162439)) (node (lf 2214830107) (lf 4094042145) (lf 7181459523) (lf 1474612)) (node (lf 1368103) (lf 12175328519692063703115) (lf 132507192090855) (lf 136352864600136)) (node (lf 7449468967) (lf 120960776315076) (lf 3219847) (lf 7449468967))) (node (node (lf 1695903) (lf 11584825526706189451290) (lf 9298167940976811278492) (lf 3178841)) (node (lf 1302559) (lf 1613893) (lf 991335) (lf 109962437656616)) (node (lf 3288670245) (lf 14832738501) (lf 1153054011731837136) (lf 138552827412566)) (node (lf 97318524526761) (lf 999917878962077846) (lf 3162383) (lf 97318524526761))) (node (node (lf 46732801122323) (lf 8389107741) (lf 123710025195727) (lf 3309935)) (node (lf 12819095703) (lf 56630687883331) (lf 61030076801067) (lf 123157382692916)) (node (lf 10994736874783114616866) (lf 16040714443) (lf 16711876792) (lf 136355146301546)) (node (lf 33538661834773) (lf 136903762043093) (lf 3244315) (lf 33538661834773))) (node (node (lf 118209782145171) (lf 516127) (lf 141302345490649) (lf 3219847)) (node (lf 11476983971) (lf 48933703852101) (lf 8389500973) (lf 109963645616186)) (node (lf 15906218155) (lf 6107603027) (lf 16980484285) (lf 15906218155)) (node (lf 11437260579666835947558) (lf 12765561280206010400794) (lf 3359031) (lf 11437260579666835947558)))) (node (node (node (lf 1638537) (lf 136901614297269) (lf 123709890978005) (lf 3260747)) (node (lf 6241394717) (lf 1441184869865881632) (lf 892997) (lf 1736788)) (node (lf 10847144907794660253730) (lf 1053962173398221003) (lf 131407411994831) (lf 123159530176596)) (node (lf 12819243183) (lf 120960574849172) (lf 3350935) (lf 12819243183))) (node (node (lf 1812111379) (lf 4094124085) (lf 53332690001999) (lf 3318163)) (node (lf 2080595991) (lf 5704851525) (lf 7584145449) (lf 123156577386536)) (node (lf 101716168335497) (lf 5436465227) (lf 1153054011731607728) (lf 136354072559706)) (node (lf 131953275027628) (lf 48934106603593) (lf 3293455) (lf 131953275027628))) (node (node (lf 1243039680132513813) (lf 103916399665309) (lf 122610245099727) (lf 3391859)) (node (lf 1318945) (lf 127007083520195) (lf 1071986469458493610) (lf 136351522422836)) (node (lf 1053937981860438178) (lf 1712209) (lf 2072763) (lf 138555109113976)) (node (lf 11363446580124630417428) (lf 123709622493385) (lf 3309863) (lf 11363446580124630417428))) (node (node (lf 117659959222418) (lf 4228309039) (lf 123709890961569) (lf 3441021)) (node (lf 2751766563) (lf 119310502125705) (lf 139104396091565) (lf 126456320278586)) (node (lf 12684992677) (lf 5839151171) (lf 25636487230) (lf 12684992677)) (node (lf 101717107859607) (lf 1810525) (lf 3359035) (lf 101717107859607)))) (node (node (node (lf 147339658756124) (lf 136351858475176) (lf 139103053766869) (lf 3375445)) (node (lf 10805813403) (lf 5033746499) (lf 7449927751) (lf 1884262)) (node (lf 127005875314855) (lf 7315529805) (lf 1974385) (lf 136353669906516)) (node (lf 12819226791) (lf 12617996333166656897094) (lf 3547567) (lf 12819226791))) (node (node (lf 3422773267) (lf 33539064504349) (lf 6510338079) (lf 3440993)) (node (lf 6375596055) (lf 117111478853827) (lf 925737) (lf 136350717116456)) (node (lf 792726454291169416) (lf 7449731147) (lf 679987) (lf 131956428636256)) (node (lf 3557187603) (lf 66526426882121) (lf 3195157) (lf 3557187603))) (node (node (lf 98966516703378) (lf 1135011022429847708) (lf 1004422578034032798) (lf 3252619)) (node (lf 123705863954589) (lf 118211393151171) (lf 8389501035) (lf 116560447045686)) (node (lf 3020251173) (lf 123709085573321) (lf 138554170359994) (lf 3020251173)) (node (lf 103916265447573) (lf 1008925627905638600) (lf 3309867) (lf 103916265447573))) (node (node (lf 10404224882845128286226) (lf 105015844192430) (lf 9445746397716005126304) (lf 3359103)) (node (lf 3557105701) (lf 972888033719779464) (lf 7584211047) (lf 138550948364346)) (node (lf 1433647) (lf 1744981) (lf 141304224751841) (lf 1433647)) (node (lf 104465886920854) (lf 68725718605909) (lf 3350935) (lf 104465886920854))))) (node (node (node (node (lf 548883) (lf 3825655849) (lf 68725987057749) (lf 3547567)) (node (lf 120407194820755) (lf 4228358177) (lf 811075) (lf 3506559)) (node (lf 99517413531813) (lf 58829979639883) (lf 7449927759) (lf 126457259802696)) (node (lf 4228243499) (lf 12544200349672429617172) (lf 3162371) (lf 4228243499))) (node (node (lf 385055) (lf 11584834534455804051498) (lf 139103322218653) (lf 3408215)) (node (lf 12684861589) (lf 13624713411) (lf 130857387475110) (lf 98967321215016)) (node (lf 819750800968704162) (lf 13758980293) (lf 141303419363505) (lf 128657222615126)) (node (lf 62125695672361) (lf 122060287959238) (lf 3260685) (lf 62125695672361))) (node (node (lf 10403111059) (lf 4094074909) (lf 6376054815) (lf 3391851)) (node (lf 10671579287) (lf 47833655337027) (lf 1925227) (lf 116560312827956)) (node (lf 58827831894059) (lf 14966989007) (lf 17181909208) (lf 136354877866086)) (node (lf 3959840787) (lf 12691792317210438565960) (lf 3227927) (lf 3959840787))) (node (node (lf 1252047977422446610) (lf 4228309023) (lf 12986944728738600452128) (lf 3506553)) (node (lf 6644080675) (lf 1035941177416278210) (lf 68727060930637) (lf 128655075131446)) (node (lf 7315365933) (lf 1008921229322191048) (lf 208915598639164) (lf 7315365933)) (node (lf 103366241058964) (lf 52232909905947) (lf 3391797) (lf 103366241058964)))) (node (node (node (lf 1597603) (lf 66524279119913) (lf 68725718556749) (lf 3227975)) (node (lf 1946378261) (lf 1441185969646010416) (lf 811045) (lf 1490998)) (node (lf 30239321546787) (lf 120410282221763) (lf 132507192090799) (lf 138551887888456)) (node (lf 7449600047) (lf 990910679573102740) (lf 3227907) (lf 7449600047))) (node (node (lf 1695919) (lf 11584834533905444192282) (lf 1826911) (lf 3359067)) (node (lf 2214846491) (lf 46734143692867) (lf 843849) (lf 116559507521576)) (node (lf 97318121824421) (lf 15906480325) (lf 1153054011731837104) (lf 123159932829786)) (node (lf 132503030849705) (lf 122060220711062) (lf 3211535) (lf 132503030849705))) (node (node (lf 46732801187861) (lf 68723570810925) (lf 123710025195679) (lf 3457393)) (node (lf 14966579351) (lf 56630687948871) (lf 13355938164705535475786) (lf 126455917625396)) (node (lf 96218878664867) (lf 14966972615) (lf 140754200232120) (lf 138554169589866)) (node (lf 29140480991253) (lf 123709622509769) (lf 3277083) (lf 29140480991253))) (node (node (lf 118209782210711) (lf 4228341815) (lf 141302345490641) (lf 3375485)) (node (lf 93469629776035) (lf 114912455614661) (lf 132507057873101) (lf 116560715481146)) (node (lf 11879686309) (lf 5704933443) (lf 1153060608667254972) (lf 11879686309)) (node (lf 11437260579666835947542) (lf 12765570287405265141786) (lf 3408183) (lf 11437260579666835947542)))) (node (node (node (lf 368669) (lf 136901614297257) (lf 123709890977997) (lf 3342667)) (node (lf 4093878293) (lf 1597507) (lf 892965) (lf 1753174)) (node (lf 127004935774371) (lf 1053962173398212802) (lf 131407411994799) (lf 126458065109076)) (node (lf 16040468655) (lf 1761367) (lf 3416479) (lf 16040468655))) (node (node (lf 3422724115) (lf 4094124077) (lf 6510338135) (lf 3342687)) (node (lf 4228112411) (lf 5704884293) (lf 6912811049) (lf 126455112319016)) (node (lf 101716705222821) (lf 6376005711) (lf 1153054011597390000) (lf 138553095848026)) (node (lf 3691421747) (lf 66526426882133) (lf 3326223) (lf 3691421747))) (node (node (lf 117108525670547) (lf 139100906021045) (lf 122610245099679) (lf 3424627)) (node (lf 6509830175) (lf 118211393167559) (lf 1941613) (lf 138550545711156)) (node (lf 1053944579064422562) (lf 62128917192781) (lf 1925339) (lf 1053944579064422562)) (node (lf 11363464594523139899412) (lf 136904298930389) (lf 3162411) (lf 11363464594523139899412))) (node (node (lf 1269787) (lf 4228309023) (lf 123709622460577) (lf 3473789)) (node (lf 3557072931) (lf 114912455598217) (lf 1135037413930401964) (lf 128655343566906)) (node (lf 15906218149) (lf 5839151123) (lf 25636356158) (lf 15906218149)) (node (lf 104465954168998) (lf 53332555817045) (lf 3391803) (lf 104465954168998)))) (node (node (node (lf 1417373) (lf 136351858458792) (lf 121510733455517) (lf 3391829)) (node (lf 10537361557) (lf 6644359235) (lf 131407143297191) (lf 1917034)) (node (lf 100617059360931) (lf 6241755205) (lf 13577312605488510795824) (lf 138552693194836)) (node (lf 16040452263) (lf 12617996333166656897046) (lf 3383707) (lf 16040452263))) (node (node (lf 5570256915) (lf 68723570860085) (lf 6376087639) (lf 3490145)) (node (lf 10805829787) (lf 117111747289283) (lf 991305) (lf 138549740404776)) (node (lf 828755251310133384) (lf 6375989319) (lf 203416228479026) (lf 136354475212896)) (node (lf 3959873587) (lf 53332287332425) (lf 3227925) (lf 3959873587))) (node (node (lf 116558702747794) (lf 1135011022027194524) (lf 1843297) (lf 3375481)) (node (lf 10805821596) (lf 127007486173379) (lf 68726792478797) (lf 117659958689846)) (node (lf 7315234859) (lf 132505178595529) (lf 2072701) (lf 7315234859)) (node (lf 101716973625493) (lf 1794139) (lf 3457325) (lf 101716973625493))) (node (node (lf 10404368998033204142098) (lf 105015844192414) (lf 9445746397715736690848) (lf 3383707)) (node (lf 3557138469) (lf 972891882211819656) (lf 7584210991) (lf 116561655005256)) (node (lf 3288719403) (lf 51132995624981) (lf 141304224686305) (lf 3288719403)) (node (lf 1515577) (lf 51133398294557) (lf 3375425) (lf 1515577))))) (node (node (node (node (lf 141841429446674) (lf 8120639543) (lf 53332555767837) (lf 3391811)) (node (lf 837756402579759250) (lf 4228325409) (lf 811043) (lf 3539327)) (node (lf 94569275629730) (lf 58829979607107) (lf 7449927727) (lf 128656283091016)) (node (lf 7449468971) (lf 121510599237781) (lf 3187075) (lf 7449468971))) (node (node (lf 148439304618014) (lf 11584834534455804051482) (lf 139103053717709) (lf 3424599)) (node (lf 14832345237) (lf 13624729795) (lf 130857387475110) (lf 100066832859176)) (node (lf 1384489) (lf 14027432133) (lf 132507191877809) (lf 131955757547606)) (node (lf 7583703081) (lf 122060287959190) (lf 3293453) (lf 7583703081))) (node (node (lf 84672462880915) (lf 8389107765) (lf 105784551419033653416149022) (lf 3457387)) (node (lf 12819095707) (lf 56630687899719) (lf 59930565173291) (lf 117659824472116)) (node (lf 58827831861283) (lf 16040730831) (lf 17181909176) (lf 138553901154406)) (node (lf 1482805) (lf 123709622509781) (lf 3162395) (lf 1482805))) (node (node (lf 100615985488019) (lf 516151) (lf 141302345490653) (lf 3539321)) (node (lf 6644129827) (lf 1035945575865442498) (lf 68727060930605) (lf 131953610063926)) (node (lf 90673421238059478307651620) (lf 1080987069898670284) (lf 1711436585126035516) (lf 90673421238059478307651620)) (node (lf 1499191) (lf 12765570287955625001034) (lf 3424565) (lf 1499191)))) (node (node (node (lf 13020446866) (lf 8120639529) (lf 68725718556701) (lf 3342663)) (node (lf 6241361947) (lf 1441185969646010400) (lf 7315677253) (lf 1523770)) (node (lf 56628540153895) (lf 981897982156300482) (lf 132507192058063) (lf 117661971955796)) (node (lf 11879702699) (lf 120960776315028) (lf 3260675) (lf 11879702699))) (node (node (lf 13825851550) (lf 855787295844155546) (lf 53332690034775) (lf 3391835)) (node (lf 4228128799) (lf 5704818755) (lf 843817) (lf 117659019165736)) (node (lf 101716168335525) (lf 15906611405) (lf 1085498367919390896) (lf 128657491050586)) (node (lf 132503030833321) (lf 1777753) (lf 3244303) (lf 132503030833321))) (node (node (lf 1243022086335799314) (lf 68723570810909) (lf 123710025162959) (lf 3482023)) (node (lf 14966841503) (lf 12027736546106405347394) (lf 13355938164705535475754) (lf 128654940913716)) (node (lf 102815948431523) (lf 16040714439) (lf 2072811) (lf 136355548954736)) (node (lf 11363464596172608782372) (lf 136904298930391) (lf 3178785) (lf 11363464596172608782372))) (node (node (lf 100066162565266) (lf 4228341807) (lf 123709890961617) (lf 3391869)) (node (lf 1351717) (lf 119310502125765) (lf 132507057873069) (lf 117660227125306)) (node (lf 12685025453) (lf 5704933395) (lf 7449862207) (lf 12685025453)) (node (lf 11437233557518980268054) (lf 14967087323) (lf 3424567) (lf 11437233557518980268054)))) (node (node (node (lf 630813) (lf 136901614280873) (lf 123709890977949) (lf 3178833)) (node (lf 6241361941) (lf 4765294659) (lf 1603340847549022244) (lf 1785946)) (node (lf 100617059377319) (lf 1679437) (lf 1080995317913600174) (lf 128657088397396)) (node (lf 11745452199) (lf 52232775721043) (lf 3449251) (lf 11745452199))) (node (node (lf 5570207763) (lf 8389107771) (lf 53332690001951) (lf 3375457)) (node (lf 6375596059) (lf 11953868503918762827842) (lf 991345) (lf 128654135607336)) (node (lf 101716705222793) (lf 7449747535) (lf 811091) (lf 126458870415456)) (node (lf 3959857203) (lf 53332287348809) (lf 3424531) (lf 3959857203))) (node (node (lf 117110136283283) (lf 139100905971885) (lf 1008928926708908190) (lf 3506547)) (node (lf 6509830173) (lf 127007486189767) (lf 7584194667) (lf 102266795671606)) (node (lf 1417261) (lf 62128917192777) (lf 1925307) (lf 1417261)) (node (lf 11363464596172608667668) (lf 136903762026697) (lf 3195179) (lf 11363464596172608667668))) (node (node (lf 50031738724379) (lf 105015911309487) (lf 9445746397716005191888) (lf 3506557)) (node (lf 29140078370853) (lf 972891882211819716) (lf 1957999) (lf 131953878499386)) (node (lf 15906349229) (lf 6107586627) (lf 210014103650366) (lf 15906349229)) (node (lf 104465954168982) (lf 68725987057755) (lf 3440955) (lf 104465954168982)))) (node (node (node (lf 1679517) (lf 1531963) (lf 123709890928845) (lf 3424597)) (node (lf 12684861595) (lf 6644392003) (lf 15973802182) (lf 1966192)) (node (lf 127005338427555) (lf 7315497029) (lf 141303419363565) (lf 119861129461846)) (node (lf 16040583343) (lf 12617969311018801217558) (lf 3178765) (lf 16040583343))) (node (node (lf 82814444134824463330082835) (lf 68723570860077) (lf 6376087631) (lf 3514795)) (node (lf 10805829783) (lf 117111747322053) (lf 991273) (lf 100067638165556)) (node (lf 828759099802173576) (lf 7449731143) (lf 2039929) (lf 138553498501216)) (node (lf 3691405347) (lf 66526963769429) (lf 3277077) (lf 3691405347))) (node (node (lf 1237015) (lf 1564735) (lf 53332690051105) (lf 3408249)) (node (lf 15033704604) (lf 127008023044291) (lf 68726792478765) (lf 119858981978166)) (node (lf 3288703013) (lf 132505178579145) (lf 68726792364093) (lf 3288703013)) (node (lf 103366442524836) (lf 52233044189259) (lf 3178801) (lf 103366442524836))) (node (node (lf 87421711769747) (lf 105015844126878) (lf 9445746396616225063072) (lf 3408255)) (node (lf 95119098552483) (lf 972891882211803272) (lf 7449960551) (lf 117661166649416)) (node (lf 3288719399) (lf 12544200349672429731908) (lf 141303956250849) (lf 3288719399)) (node (lf 3825655861) (lf 68725718605901) (lf 3408193) (lf 3825655861))))) (node (node (node (node (lf 1335443) (lf 3825639465) (lf 68725987057741) (lf 3227973)) (node (lf 981886983818403986) (lf 4094107681) (lf 7181492323) (lf 1376296)) (node (lf 98967590576290) (lf 12175328513094859710530) (lf 110620845065368920025317422) (lf 131954818023496)) (node (lf 4228243495) (lf 121510330671253) (lf 3195139) (lf 4228243495))) (node (node (lf 1433759) (lf 11584834534455803985946) (lf 139103053717661) (lf 3539287)) (node (lf 14832607389) (lf 111063963566275) (lf 925799) (lf 102265856147496)) (node (lf 26940786663461) (lf 15906513101) (lf 132507057660081) (lf 136353804124246)) (node (lf 11216124826914795126824) (lf 118761685827734) (lf 3326221) (lf 11216124826914795126824))) (node (node (lf 1220629) (lf 8389107757) (lf 123710025195735) (lf 3285391)) (node (lf 14966579355) (lf 47834057990211) (lf 61030076801099) (lf 119858847760436)) (node (lf 10994520702001000833058) (lf 13893198023) (lf 140754200232120) (lf 131957099724906)) (node (lf 33538661834789) (lf 119311441764553) (lf 3195163) (lf 33538661834789))) (node (node (lf 118208171532435) (lf 516143) (lf 123710025179345) (lf 3187075)) (node (lf 11208532131) (lf 1646665) (lf 8389501005) (lf 138550679928886)) (node (lf 11879686315) (lf 5839167571) (lf 17249050845) (lf 11879686315)) (node (lf 34638307680279) (lf 12765570287955625000986) (lf 3522869) (lf 34638307680279)))) (node (node (node (lf 1376393) (lf 101717107974313) (lf 105180088500219139439820828) (lf 3244363)) (node (lf 2214830101) (lf 1441185969377509408) (lf 7315677221) (lf 1638472)) (node (lf 56628540203047) (lf 1053955576194228418) (lf 132507192058031) (lf 119860995244116)) (node (lf 11879702695) (lf 118761551593620) (lf 3326211) (lf 11879702695))) (node (node (lf 1543675923) (lf 1548349) (lf 6510338139) (lf 3277149)) (node (lf 6375612447) (lf 46734412161093) (lf 7584145481) (lf 119858042454056)) (node (lf 101716705222823) (lf 8707854109071898132676) (lf 9445818464107209818288) (lf 131956025983066)) (node (lf 97318457409704) (lf 53332287348821) (lf 3260687) (lf 97318457409704))) (node (node (lf 1243039678521843730) (lf 103916399665325) (lf 123710025162911) (lf 3359091)) (node (lf 8191210140627843104918) (lf 118210990497987) (lf 13355929156955920744490) (lf 131953475846196)) (node (lf 837765199746654370) (lf 16040845519) (lf 2072795) (lf 138554572243056)) (node (lf 11363464596172608782356) (lf 136903762043081) (lf 3211559) (lf 11363464596172608782356))) (node (node (lf 117658348609682) (lf 4228341791) (lf 141302345474265) (lf 3416479)) (node (lf 29139809902627) (lf 110514274869385) (lf 139104396091597) (lf 123157785346106)) (node (lf 15906250925) (lf 6107619411) (lf 25636487262) (lf 15906250925)) (node (lf 105015777091751) (lf 999920078253801626) (lf 3522871) (lf 105015777091751)))) (node (node (node (lf 630829) (lf 101717040857256) (lf 121510733455565) (lf 3342673)) (node (lf 6241624093) (lf 5033730115) (lf 1892455) (lf 1835104)) (node (lf 127005338443943) (lf 5436448837) (lf 1076488969238724782) (lf 131955623329876)) (node (lf 16040452267) (lf 52232641470487) (lf 3514795) (lf 16040452267))) (node (node (lf 1812127763) (lf 33539064504365) (lf 6510338127) (lf 3408225)) (node (lf 4228112407) (lf 112713432342723) (lf 925769) (lf 131952670539816)) (node (lf 828759099802173604) (lf 5302214727) (lf 811059) (lf 128657893703776)) (node (lf 3557187619) (lf 66526963769431) (lf 3178773) (lf 3557187619))) (node (node (lf 117110136348821) (lf 139100905971869) (lf 1008928926440472734) (lf 3539315)) (node (lf 1297089471455674396) (lf 127008023060679) (lf 68727060930667) (lf 109963377180726)) (node (lf 3288703019) (lf 12396716465226540220488) (lf 1794235) (lf 3288703019)) (node (lf 103916265447589) (lf 136904298930377) (lf 3260715) (lf 103916265447589))) (node (node (lf 50031738707987) (lf 105015911309471) (lf 8302034753247350751392) (lf 3539325)) (node (lf 3020234789) (lf 936859236700815496) (lf 7584211051) (lf 136351925076026)) (node (lf 8707709976289488486564) (lf 6107586579) (lf 141304224751857) (lf 8707709976289488486564)) (node (lf 101167352037526) (lf 51133398294605) (lf 3522875) (lf 101167352037526)))) (node (node (node (lf 1679533) (lf 33539064487963) (lf 139103322218709) (lf 3490133)) (node (lf 10805813397) (lf 97322144410151951708749891) (lf 15973802150) (lf 2031736)) (node (lf 127005875298467) (lf 7315628109) (lf 132507192107217) (lf 123159664394326)) (node (lf 1450033) (lf 122610110881943) (lf 3195149) (lf 1450033))) (node (node (lf 10134659219) (lf 68723570860061) (lf 6376087583) (lf 3391845)) (node (lf 12819112095) (lf 112163609419970) (lf 598057) (lf 102266661453876)) (node (lf 1400875) (lf 7449862223) (lf 206716306915384) (lf 128658296356966)) (node (lf 3691405331) (lf 66526426865737) (lf 3293461) (lf 3691405331))) (node (node (lf 47832446984211) (lf 4228341815) (lf 12986944728738600517712) (lf 3424633)) (node (lf 1335331) (lf 127008023109831) (lf 8389533805) (lf 123157516910646)) (node (lf 7315267629) (lf 132506252353741) (lf 208915598770268) (lf 7315267629)) (node (lf 103366442524820) (lf 52233044189211) (lf 3309873) (lf 103366442524820))) (node (node (lf 120407194837147) (lf 105015575691422) (lf 843875) (lf 3441023)) (node (lf 99517145063587) (lf 1663051) (lf 7449960527) (lf 119860189937736)) (node (lf 4228259887) (lf 12544200349672429731860) (lf 141304157634784) (lf 4228259887)) (node (lf 31339772813353) (lf 68725718605853) (lf 3440961) (lf 31339772813353))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c6439383af0e75 0xef41d9871e8ea7 0x1c341db87108eab 0x823a9c7530eaa) (w 0x1d4c29f475580ae 0x1d662ca86708eaf 0x16aa3adc5ab0049 0x1401285870cd2)) (q (w 0x1d7e15887008ebb 0x15823b0c2d70745 0x1d9626f8763848a 0x17a23b3c26b0ae1) (w 0x199c2ce45e98cf6 0x1da600280190b06 0x167a2c1c5830009 0x16ac3b5c0190b12))) (q (q (w 0x18662cd86188edb 0x18823afc75f0e21 0x4340f4476f8c32 0x1dce25b87008ee3) (w 0xb23bac04706fd 0x13642654777833a 0x135426644cb8902 0xd343bb44cd8902)) (q (w 0x51e0bd81468eef 0x123bcc3c90749 0x16262c485870906 0x1dee0da823b0399) (w 0x175e2e586470bad 0x150a3bec2d70941 0x1e061e6877f8afa 0xe9a3c1c21103ed)))) (q (q (q (w 0x19643054785878e 0x1e1e330867e8c17 0xb5c3c247898c4a 0x17c62cd85f08f17) (w 0xf4c2a1478d8446 0x1e461fa85628f1f 0x196c3c9c67b0cf1 0x1e5e10a85488f2b)) (q (w 0x187a3ccc66f0c35 0x83c0fb45978b2e 0x1e6e3ca853e8c3f 0x15c22f3c5990bcd) (w 0x127a3cec59b0cf2 0x10ac1d2479f89ea 0x1e8e21785728f43 0x150a3d2c5e90bc1))) (q (q (w 0xf242a147a7879e 0x1eae10885488f53 0x158a3d6c3c90a91 0x19b23d7c5930cda) (w 0x1ece32e87b18cde 0x158a3dac2bb0711 0x8440fa47b7846a 0x1eee10885448f73)) (q (w 0x1ef62cd86790ae5 0x1efe1cc833d0add 0x15223dec7bd0bc1 0x19a42e347c187aa) (w 0x9403d85ab0b8f 0x15cc19f85708f87 0x1f1e1d685428f8b 0x17742e2c6670b89))))) (q (q (q (q (w 0x16562ca865e8f93 0x15c232fc2bd0711 0xf243cb47878f0e 0x1f3627880208f97) (w 0x178a31fc66f0c7d 0xcd42b745e38cde 0x1f3e1088546866b 0x151230cc6190cf1)) (q (w 0x66401647d183f6 0x18d63c986348fa7 0x46430f47d58ade 0x1f5e16b849c8c3f) (w 0x127a3ecc4330ae5 0x1d6430e47db8232 0x1d663ac85e48fbb 0x158a3e6c4ef0f99))) (q (q (w 0xeb42a447df8eb2 0x1f8e10985488fc3 0x157a281c5030add 0xa8417147e589be) (w 0x186c337863685c7 0x1f9e0fd85468c37 0x16ca3f4c23b0449 0x18cc2c8c0250b22)) (q (w 0xcce19983348b67 0x188219ac4df0ac1 0x1dbc1cc46218cf6 0x189633086248c67) (w 0x15ca3c4c7890731 0x1fb621987eb84ca 0x157c3f7c7930cd5 0x1fce13285708fe3)))) (q (q (q (w 0x1f623fac7990cb9 0xb0425247f784d6 0x1fee286849c8ff3 0x1ff629981930a51) (w 0x1cc23ffc2d50939 0x1aa2400c54f085e 0x1aca401c4ab095a 0x200e4018703097e)) (q (w 0x201638384bf0d6d 0x1aa2403c50f0a61 0x201425b88098972 0xf3c1eb871e900b) (w 0x1c041e686fc9017 0x143c091480d9016 0xb74407c49d0942 0x1fc1f748118016))) (q (q (w 0x1fee16f87fa9027 0x476287811d093d 0x1d9a40ac1190279 0x158c335859b0cf2) (w 0x39c0f881e08b37 0x16c431886488cf3 0x158a283c0250a0e 0x13642af4649848a)) (q (w 0x20661628398902f 0x622c1c5850b05 0x8c40e645858b3a 0xa322cec209036a) (w 0x1db4012481b8462 0x161e33485868edb 0x17b240ec4f50939 0x15823c3c1e90f0e)))))) (q (q (q (q (q (w 0x15dc2a2481f89b2 0x208e12f81ea9043 0x7a2412c3710b05 0x20a60d9882784ca) (w 0x13dc415c4330add 0x16662cc8600905b 0xbda300c2610f45 0x1282417c3990582)) (q (w 0x47c2524831823e 0x20d627a856e9067 0x117a41bc36706fd 0x8542a248398866) (w 0x20f627b856e9077 0xdf241fc36706f9 0x188432d48418562 0x18ce31988369087))) (q (q (w 0xdf2422c22f0ac5 0xb1415883990ede 0x19bc328476f86ce 0x19842f648478c46) (w 0x117a424c67f0bdb 0x1522425c3bb06aa 0xf3c17d484d879e 0xa0c230484f85ae)) (q (w 0x214e0d981cc90a3 0x18da42ac0f90399 0x215e23085630f62 0x157c42cc7ef0add) (w 0x21763f7856290b7 0x164e2c9866d0abd 0x18ea42fc23b0ac5 0x21240f5463b8c7a)))) (q (q (q (w 0x18d631a84608c7b 0x15c22d6c5ad0049 0x1fd41be486184c2 0x192e326864a8feb) (w 0x127a431c4f50ae1 0x180c2f748658226 0x219e1e387608bdf 0x1872320c6610c81)) (q (w 0x1f741be461d8cc2 0x21a626f82b10abe 0xe62435c1b50399 0xc3a423c53b108e) (w 0x199c2d4486d8546 0x11fc240873e8b53 0x21c61e4838c90df 0x21ce0da81b30da9))) (q (q (w 0x21d61dd83691081 0x200a43bc2151005 0x194429d48798f4e 0x6ec12f81e88ca3) (w 0xd8a43ec20310f7 0x8d4379487f864e 0x774051805a9103 0xebc41f488383c2)) (q (w 0x221e066827c910b 0x222621384250041 0xb841a0834d0a59 0x223622185729117) (w 0x9e613d802704f1 0x89213dc11f03f1 0x7ca447c1bb04d6 0x199c30448918232))))) (q (q (q (q (w 0x224e25487128c13 0x1c5a44ac36f0e1d 0x13f42b74897894e 0x19bc33685609133) (w 0x22761fa855e9137 0x7a244fc2c10939 0x181a450c17f02fa 0x161c00246078cb2)) (q (w 0x14ac19385308b0f 0x228e1fa870e864f 0x19b6337866d0669 0x229621d836f0731) (w 0x169600c86310b49 0x7a2453c4390ae5 0x620c4c18b0312 0x157c126824b080e))) (q (q (w 0x9342b148a98ac2 0x92456c4091157 0x13b401045a98b52 0x226c32e48af89d6) (w 0x137426d80189137 0x16ac334859f1152 0x167e45684ff004a 0x190a2d5c4bb0df5)) (q (w 0x10ec38746438cde 0x179633085e49153 0x129c38948b1839a 0x1e6c41548b38e2e) (w 0x226e44d853e916b 0x1282322c64d0c89 0xd1429948b78542 0x7c12d48b98a56)))) (q (q (q (w 0x22ee0b381b084b7 0x51a436c32310d9 0x1d5c39d414782ae 0x162e2c580048eaf) (w 0x122c6c58d0009 0x168c00c40058b1e 0x16862d080188b1f 0x9200cc5a70031)) (q (w 0x16c401245a38b5e 0xf62da803c804b 0xa7a0b2c5db02c9 0x193c29d429f8c0a) (w 0x16be329853a8b4f 0x14ea2d8c6550a75 0x19340b2453b8cae 0x16d630185f682cb))) (q (q (w 0x169a2edc67b0c55 0x19bc2f945a78cf6 0x17de337862c8be7 0x194214fc66f053d) (w 0x198401e46038cde 0x16be33085ae807b 0x16e22e9c6670ba5 0x19a42ea45b98cd2)) (q (w 0x16ee32c85ba8bab 0x162a2e1c6590b85 0x191c308458b8cb2 0x1636323858c8c0b) (w 0x168a2c7c6470b1d 0x18c42df45a38c8e 0x9631880248b7f 0x122e0c5f90b81))))))) (q (q (q (q (q (q (w 0x17e400c40058bf2 0x6360c688ba8033 0xa2a2fcc3b10edd 0x2152308c25f0406) (w 0x412315c1b5040e 0x18b60f081df02e2 0x3e43bd463180aa 0x18c600386308c8f)) (q (w 0x7d2326c3b70d25 0x2941c4464f80d2 0x193434b4651871e 0x1a1c101868a8c9b) (w 0x1956326869e8ca7 0x1a7c34783c10d2d 0x1966065806e8caf 0x15ca22bc02708ad))) (q (q (w 0x13643a3466184d6 0x1fac36a466789be 0x19be11a881e8cd3 0x19a433dc2610ae5) (w 0x1dbe330868a8cd3 0x21560cb819b01d5 0xa2a45dc4d90dc5 0xd2c17d48bd846a)) (q (w 0xa841d343438686 0x6ec0f448bf871e 0x230e400873a9183 0x231621784330e39) (w 0x2314395843b0e3d 0x18ae118862a918b 0x231e10682090d45 0x1a9a464c5c70eb5)))) (q (q (q (w 0x1ef431548cb897a 0x12f435647bd84c2 0xc1c2c5860e919b 0x1004159837c919f) (w 0x8dc2c1858511a3 0x120c242804b0092 0x178c30181d110d6 0x1832469c1b50f32)) (q (w 0x1619b82cd000a 0xcde240854d0e6d 0x1984306c6030cf9 0x235e33e867a91ab) (w 0x1c522e1c5c30b59 0x121400248d98a9a 0x232403c48db88fe 0x1ab43de86c49193))) (q (q (w 0x1ac425e873a91bb 0x23860da860291bf 0x1b42471c4bd0d65 0xf542a148e5897a) (w 0x23a62dd85a091cf 0x1ad2475c54d0d35 0x235a476c4810a9a 0x1ef435d88ed0c06)) (q (w 0x23b6344836f036a 0x23be027858d0b79 0x23b435787bd0d8d 0x1db246ec8c511ba) (w 0xb82476c26f04da 0x19f42b748f1869a 0x121e24384fd0c06 0x1ec02785bb0b91))))) (q (q (q (q (w 0x22401880ab11e7 0x23d60e78225051a 0x23de1d783b50df5 0x23dc38883b10e01) (w 0x13e43ea884a91ef 0x23e631d845e8fab 0x8de11b80f50399 0x14fa47dc1a50515)) (q (w 0x32c22a420b8416 0x219c3c587d7069e 0x23fe11881ce91fb 0x240624483750c05) (w 0x12fc38488fd0e85 0x237425e87a9095a 0x1aa447e86b29207 0x1ea435c84bb0952))) (q (q (w 0x162a481c8dd1206 0x12fc37d437786ee 0xda42a183cf120b 0x6d424089078c06) (w 0x234c46c49098cfa 0x19f429a8543075a 0x3e433e81b5120e 0xda41f9884091a7)) (q (w 0xeb41e786910d1e 0x242446981fb0a8e 0x1a72420c67f0c3a 0x12fc37f48d39096) (w 0x21042a183cf11b3 0x241e21787bc9083 0xdf2420c8410e62 0x1a52484c2b10c3a)))) (q (q (q (w 0x210433d890b885e 0x210448387329083 0x243625e86869083 0x210211bc1b5046d) (w 0x240c46e8687121a 0x178419b85a69083 0x1cf435881b50c56 0x2104388872b06d2)) (q (w 0x142424e43379206 0x1dc19888ce9083 0xf9c1f2845f0566 0xdf424184850902) (w 0x18742d785f70c76 0xda433f867d0d06 0x233e217867b07e6 0x3dc27081a302c9))) (q (q (w 0x160c30a858506ae 0x88403a821f0662 0x117c15682b30562 0x18ec1be83e707ca) (w 0x1a04341861d0bee 0xfcc1b4867f0cfa 0x233c33d81c30382 0x1b0c36486c7085e)) (q (w 0xcdc35188e50f8e 0x12e438b41659206 0x87e01888f28347 0x88604581850f85) (w 0x6d4130823111e9 0x19f42f9867f0bca 0x1aaa19bc6850b32 0x12f43a844e1897a)))))) (q (q (q (q (q (w 0x8a4018807a919f 0x23762e385d50292 0x892467c8cf0d75 0x233a472c1cf0116) (w 0x12c0e748f58a9e 0xe6a481c1b50472 0x12242d7490f86ce 0x1204391448986d6)) (q (w 0x1ec2eb81489223 0x122624481489227 0x117a48ac3bd0a7d 0x170c03149178666) (w 0x892031c1eb0312 0x1d22031c063006e 0xb7c01645c38902 0xeac228802c9233))) (q (q (w 0x12ec35443ab9232 0x5962a781649237 0x19742f180f90b39 0x15cc02e87a0923b) (w 0x1e862f5867d03d6 0x161a0a7c0e9029d 0x1a8248fc36b06da 0x173406b416582ca)) (q (w 0xcfc490c0890b52 0x15cc14680b5030a 0x17f411282230ae2 0x17842f185f10f26) (w 0x81c1188261036a 0x249627e87369247 0x243a491c9230c55 0x12142c449278866)))) (q (q (q (w 0x1b3427b86ce8b13 0x24ae24086cc9253 0x245a496c54f0da5 0x17943234917886e) (w 0x140a498c671125f 0xe62499c4410f12 0x11043df4935867a 0xdb4024837e8883)) (q (w 0xdfc077891e8f7f 0x1efc03d804b03a6 0x6d411d875b0b8e 0x217c33885e50c3a) (w 0x12403d49378806 0x24e60da8903039e 0xf6c49b83bd0d3d 0x24de21b84390d0e))) (q (q (w 0x247a49dc04b03a5 0x12c0e9837f01c2 0x168c3ad85cb00f6 0x179430e83db0f7e) (w 0x88c0c282250ce2 0x15c411d81b50be2 0x1e4c2b984370872 0x24f6201885f0cd6)) (q (w 0x168c2e587e71271 0x10dc49b893d075a 0x15c42b981850872 0x17c43c982250446) (w 0x217c338866b0bca 0xf6c0da823b0806 0x17c449c82248fcf 0x6d4338866b0bca))))) (q (q (q (q (w 0x56c3c685e0926f 0x10342c2878d846e 0x24dc42f85610816 0x8ec2d185a90b96) (w 0x17142c24937836a 0x217c112840b1272 0x1ec42f98903046e 0x171633f867d0bca)) (q (w 0x6d411d89370f8a 0x1ec02481d2926f 0x13240a4801301ea 0x17c4112822301ca) (w 0x19c433585e50b5e 0x81c49b40f5836a 0x17d249bc6b107b6 0x6141118939925e))) (q (q (w 0x15c249ec1b50476 0x6d411d893d0b8a 0x1ac41ed89370fa2 0x24e411245c591be) (w 0x1f460da823b016a 0x24de2b9892f0cfd 0x1ac42e282070fa2 0x17160b282610fce)) (q (w 0x163c01885cb00f5 0x1f460da8237039e 0x1f9e1b980370735 0x1a4a262c4c50291) (w 0x23a402749398792 0x1e360da878c91d3 0x17942f987d10449 0x24f42b8867f0cfa)))) (q (q (q (w 0x101c3c6876b0eb6 0x6d411d885f0ac2 0x23923e8c4370872 0x19c433585e50be2) (w 0x1f4449b48ad915a 0x16ec02748e587b6 0xc421c88f2926f 0x1e4c0e782250ae6)) (q (w 0x19c433585e50be2 0xf6c0da823b11ca 0x1684018893691cb 0x17942f981cf044a) (w 0x1f442b9867f0cfa 0x217c2b084070f1a 0x22b2479c1b50476 0x23cc456c1b50476))) (q (q (w 0x81c45688e491e7 0x17140b282610d0e 0x103c2c7862e91cb 0x18be2f285f4881f) (w 0x254112893f839e 0xc7c3c6840f011a 0x6d411d885f0ac2 0x24f405a87c29283)) (q (w 0x15cc3e2808b0062 0x1e4c0e782250ae2 0x19c433585e50be2 0x81c0da823b1282) (w 0x59447286b104c2 0x1ea2e2c5c507b6 0x15ca01bc0b1006e 0x10bc42f80b18fde)))))))) (q (q (q (q (q (q (q (w 0x1f442b948e587ea 0x17842f387930cee 0x98445688e50c8e 0xf7c42f47d182ca) (w 0x1e4c33b82250ae6 0x191c2f085e70be2 0x8ec3e8872b04c2 0x179e2e281b502ca)) (q (w 0x1ac4357826111c9 0x17140b285e70fa3 0x228e20188a28bcf 0x5943e882070bcd) (w 0x6ec3d041658b8a 0x179e27485608b8b 0x88c11381c300f5 0x8f418c876c8fa3))) (q (q (w 0x158c2af845f122e 0xc662b9826d04de 0x1a22411c1bb1045 0x56c111416582ca) (w 0x1d4249ec23d0ac2 0x247410549438a9e 0x17540a4420b877a 0x247618f876a8bab)) (q (w 0x1abc387820b0e61 0x12f4358420b885e 0x12f42a786ae8e63 0x1d424a2c8cf085e) (w 0x162461c9451186 0x12924a2c09b0082 0x48424f44a58242 0x252616e849c928f)))) (q (q (q (w 0x19ea3fcc1090ff1 0xcda461c8df1186 0x16fc2ef4337840e 0x5ec0d3804f0b7f) (w 0x73c0ae807500ee 0x167411282230516 0x6d446382610462 0x19f42f9867f0bca)) (q (w 0x1abc25a86850b32 0x230c47a8379097a 0x177c3de86b88bbf 0x177c400875091eb) (w 0x231c29f45df91ea 0x165425e86ab077a 0x177c4a187518cfe 0x82c3de48019186))) (q (q (w 0x230c3a886b91002 0x15fa105c8df0bbe 0x82e0b2820b0ab6 0xd922efc54f0d41) (w 0x11fc2d747518682 0x230e1e787609003 0x1d6a46fc9070e5d 0x10bc27d84f711ba)) (q (w 0x1f1404580ef016a 0x8dc11285730ae2 0x17cc3c981cf10d6 0x17fc2fe85fb0bca) (w 0x8c410381a50516 0x15dc2a788df04c2 0xd9c1cc48dd836a 0x59446e86a091bf))))) (q (q (q (q (w 0xcd20b2c6870416 0xfd442f420b8476 0x23763d887a0866b 0x15ca47ac3710731) (w 0xde413088e5066e 0x73c10f8224866f 0x19c433585e50be2 0x98410388ad11e6)) (q (w 0xde419b842f0872 0x87e0b2823b036a 0x217a19bc759039d 0x3bc49d48ad8eb2) (w 0x3d41b6891f00f6 0x168c3ad85d90b96 0x89433885e5004a 0x19ac2f88223030a))) (q (q (w 0x1f142b880b5036a 0x17c43c982250ae6 0x1a44201885f0cd6 0x6d410f826111ca) (w 0x19f207ac1650476 0x87e11d81658cda 0x175207ac0f50d0d 0x2d40c2875b09ee)) (q (w 0x19b63e2857101de 0x59611d81650ae5 0x24fa472c5e5039d 0xf7c4388225008e) (w 0x1312479c1b507e2 0x248c35844c581ca 0x10641c640f581ea 0x247e1e38388920f)))) (q (q (q (w 0xdf2161c2c311e9 0xc8c15f492386d2 0x12e435142a38546 0x158249fc6cf0647) (w 0x158a272c23d09ca 0x1a2211fc409047e 0xf2c3b040f581ea 0x1d3625e874c8ec3)) (q (w 0x88a47dc23111f5 0x8dc43582250cda 0x17ec2f285f30f26 0x1d322fdc5ff0bfa) (w 0xfdc1be466d8972 0x6d411c893a8e9b 0x6600c86168473 0x15c249dc41f0719))) (q (q (w 0x23ea136c26d09f6 0x113401644fb8bf6 0xf5c2a145fb889e 0x20f427c873e91f7) (w 0x16242d3494b8ade 0x11162d98444929b 0x1d6a2d9c4110719 0xa8415f494d929a)) (q (w 0x132407285d4929f 0x6140d085a70eb6 0x8942b8828b07c6 0x17c43c985fd0446) (w 0x10fc31585e10bc6 0x6d42a7872f087a 0x12e4103823104c2 0x8c410384fa81cb)))))) (q (q (q (q (q (w 0x1ef4072874f04c2 0x15e42a140e5836a 0x13ee2cb85b08993 0x13a072c0e50d0d) (w 0x19da03ac07700ea 0x176c1f245d58b6a 0x1a1413647bd8cd6 0x8943b585b50eb6)) (q (w 0x13941ef83fd07fe 0x10f411d81b510be 0x81c49743df887e 0x16d613085730cfe) (w 0x250421d88f30e49 0x24c438b823b10be 0x1d6a479c20708b6 0x15c43e280b5030a))) (q (q (w 0x17c43c98223044a 0x1e343b586470bc2 0x217c2b0840b081a 0x1222323c23b036a) (w 0x16b4012858b0bb2 0x3bc02480b5030a 0x88c11285710f8a 0x1e4c3bd81cf046e)) (q (w 0x19c433585e50be2 0x81c11d81b50c8e 0x12e42da826111e6 0x8de046840e81df) (w 0x13941ef822509c6 0x1ec42f9885f0ac2 0x19aa1efc23b036a 0x3bc33644898f3a)))) (q (q (q (w 0x522077c0e501ea 0x13a0acc0e102b2 0x5640e980310116 0x168c01285bd0bb2) (w 0x17c41118225016a 0x82c338866b0bca 0x9b42b887c509ee 0x116c0b283df0cfa)) (q (w 0x243a0b2c23b036a 0x16242d743df8766 0x8e4024807b06d2 0x172c2ec815903a6) (w 0x2d42d180250eb6 0x17942f88223044a 0x13dc10586710cd6 0x15cc13685710f8a))) (q (q (w 0x8ec0da8165043e 0x39407786b704c2 0xd3c28b40e581ea 0x59601f805881df) (w 0x15ba105c36907cd 0x12fc406421f887a 0xe9c1a582e28473 0x10f6284849e85c7)) (q (w 0x4ea271c2bd123d 0x7b2272c1190426 0x7ca0f6c1eb030e 0x6dc30145b58422) (w 0x92c2f34647890a 0x12140db85ae8497 0x30606080da8bcf 0xb92336c5370399))))) (q (q (q (q (w 0x17bc29d42e58542 0x95412b80208a77 0xb24165875c8f1b 0x7400d84f28ebb) (w 0x23ce1e2838c8f3b 0x24be27482470ac9 0xbf2498c5a70cd5 0x1faa3a8c2f90ea2)) (q (w 0x69430849418876 0x120c24285828c23 0x180c246837c92a3 0x14243eb49538f32) (w 0x1ec44a9855e92ab 0x14fc3d9864892a7 0x9c40c4857092af 0x3ec12081cc8313))) (q (q (w 0x25c049883684e3 0x244047883692b3 0x229a4acc959051a 0x169c32d495b84de) (w 0x257e3d9891492bb 0x14fa4b0c4d91135 0x2e42b949638766 0x16a2139c27303d6)) (q (w 0x13dc266496589fe 0x259e19b8560899b 0x7aa264c3cd0991 0x19c4324496984ca) (w 0x162a4b5c1cf0bca 0x97c40d496d855a 0x1840f5481b83fa 0x98e0d981fd04c6)))) (q (q (q (w 0x19224b7c2450515 0x2c61fc843b0162 0x7340f4812712dd 0x49e2f285ed0b32) (w 0x19224b8c3bf0a7d 0x45c25149738806 0x7340ae828a92eb 0xfe41bf415d8482)) (q (w 0x15dc2a1497786d2 0x25ee1fc856292f3 0x25f60df836d0c05 0x5f60c3817d0515) (w 0xa2c2b087b10bf9 0x6460c881b0830f 0x2b605680af0ae5 0x2be1b7842d0735))) (q (q (w 0x1db24bfc43b0ae5 0x10ec1cd476d84d2 0x260e27e85709303 0x7e24c0c36f1301) (w 0x3ec0ea498580d6 0x15e447d42418482 0x26263388762930f 0x742456c8ad0ef5)) (q (w 0x1da24c5c0f3036e 0xe6a078c0f701e2 0x159207bc39d0676 0x854082433b848a) (w 0x15ba1cec1df03c6 0xcac15f45658876 0xa5614a88f48657 0x1da60f4810d0d31))))))) (q (q (q (q (q (q (w 0x23d606a840508c1 0xd4e1a984011071 0x6cc200c1fd03d1 0xc1c30285ca931b) (w 0x263e247866c8c0b 0x26464be81bd0b15 0x1f1405681810eb5 0x32c03649938ae2)) (q (w 0x127a4cac8670f16 0xf4423a4997822e 0x234464499986c2 0xfae1f583e50166) (w 0x162403c81c10c05 0x16b43ad85cb0b16 0xc4045818b0b46 0x82c2b983390166))) (q (q (w 0x17ea2c4c5f707ca 0x12741d185a38a1e 0xdda464c2d70796 0x29c010437586ea) (w 0xf241c440a7865a 0xdde10a800e865b 0x15bc1cc833d0599 0x5d401042cd8866)) (q (w 0x93c1288020867b 0xcf24cec1dd1337 0xcf60f081dd0146 0x1b524cfc2130a89) (w 0xb9417e49a1846a 0x9144b342e585f6 0xdbc306897e92cf 0x6600c83568c1b)))) (q (q (q (w 0x268e0f0803f1105 0xa2a417c367105d 0x8d42b049a5848e 0x18843c98440934f) (w 0x24d619f89348883 0xabe20582af06f9 0x9244d4c40d0ac5 0x164e2c986229357)) (q (w 0x2de2b980b70735 0xe6e1b7843b1031 0x1fc44d6c42f0fd5 0x39c08249af87ea) (w 0x249e1d789269363 0xd9c20185930731 0x100c2af45938866 0x26d600480589367))) (q (q (w 0xa34148817f034d 0xa46084879e82ff 0x1e7e438803f0ef1 0x140a4dbc23b0ac1) (w 0x257c2af4503886e 0x1c02c495f8806 0x39e07384a09373 0x26ee21783f508bd)) (q (w 0x914429c1fd10a5 0x22162018884937b 0x26fe38d89270e51 0x270635c81190e85) (w 0x1b5a4e1c7ff0059 0x6540a749c590d2 0x56e0ad84c4829f 0x265a262c3c51275))))) (q (q (q (q (w 0xa7446d493b8a1e 0x1614c800491b7 0x2642072c1c501c9 0x12e435949918a6e) (w 0x1ae03583a4938f 0x1dda4e4c19b0059 0x129c3a749cb8192 0x273e255870a939b)) (q (w 0x1caa4e8c11503e5 0x228e451871107f2 0x274e25684a70d6d 0x271e4e989c70e81) (w 0x274e25584a70e0d 0x1bd2021c0430109 0x129c37849d589be 0x24c42af49d78dea))) (q (q (w 0x1af24ecc3671263 0x141a4edc6bf0376 0x15bc1f2818b0672 0x27763c985db0ae6) (w 0x269c4efc7ef0cf5 0x164e1d7859293c3 0x205a4f1c4b70d81 0x19f42ba49e590b2)) (q (w 0xf341d149e78c06 0x27ae089813a93d3 0x21844f6c7ef134d 0x6ba4f8c6bf13df) (w 0x1fbc3f549f382ce 0x1e824fbc55f13eb 0x3a4fcc1bb0c06 0x6209ac2e5026a)))) (q (q (q (w 0xacc04982cb09d2 0xe642af85631072 0x1ec431d883f106e 0x19f4341861d0c4a) (w 0x17e41d783670cfe 0x3200cc4030866 0x12ec36045f980ce 0x1ec426f89a69073)) (q (w 0x27f627e86cc93f7 0x157a4ffc2d30745 0xd1c24e4a0187f2 0x281604f80da9407) (w 0xc32021c0c30085 0x1aba186c347054a 0x108401043478972 0xf4415f4a07883a))) (q (q (w 0x1b2504c38d0722 0x272c24f4a0b807e 0x1e9a4e5c1f70942 0x5cc0f14a0d8afa) (w 0x106c20b8020941f 0x143416a84a2882f 0xd9c4ae89628837 0x238e25488e292bb)) (q (w 0x80c0de810b104d 0x15c43e285068217 0x284e10c81dc9423 0x23c624f88f10941) (w 0x1c8250ac4b90d59 0x11d250bc6ad095a 0x1a2a060c47d0182 0xf543f14a19840a)))))) (q (q (q (q (q (w 0x28761e483a29437 0x57c4c980911239 0x25bc14687630c92 0x9142ff86710cfe) (w 0x1f6414284608123 0x16543c9863b12c6 0x10cc338866b0cea 0x18d43ec415f8806)) (q (w 0xa062198281050e 0x1e4c31d88510fb1 0xa044b1865b0cc6 0x10cc201815f0ac6) (w 0x14044b2415f876e 0xa1e1b388468503 0x18d628581ab0a59 0x270a1a0c34105c1))) (q (q (w 0x2272423c49f0242 0x6c08248518f62 0x2242441c88300b6 0x5bc0d7491d841e) (w 0xa320b7c5310a52 0xefc3474965848a 0xe3c3288058943f 0x27fe1e389fe9443)) (q (w 0x26dc2eac5d50449 0x12f448d4a238476 0x289616b84a29237 0xdbc21683b70731) (w 0x27ae07f89ea885b 0xadc17b8321054d 0xdf41b4871c856f 0xebc34b42f7907e)))) (q (q (q (w 0x1aaa513c6930d22 0x10cc39d4a298972 0x10cc3904a2b8e4e 0x10cc39e4a2d8e6a) (w 0xd9c3754a2f8e52 0xd9c3924a318dda 0x2c15f4a338e2e 0x1fa60da87e8946b)) (q (w 0x1bd2042c09b0109 0x3141f74a37894e 0x13543a74a39819a 0x96226ac6670e96) (w 0x158251dc01d003e 0x10404246678cce 0x28f61dd871e810b 0x3251fc2a105c1))) (q (q (w 0xe8c016806905b2 0x2141c642d9874a 0x27f64fe86ca810b 0xb62042c08507dd) (w 0x8c411242d9878a 0x135c3914a41836a 0x290e02183ee89af 0x291637884f90de9)) (q (w 0x291e1dc83b30df5 0x135a511c1b51445 0x78a26bca3306ce 0x16043e74a339336) (w 0x29261d986928f9f 0x292e38a89830e25 0x1bb220ac4150041 0x13f43a3482b9056))))) (q (q (q (q (w 0x13dc39f47478e82 0x22023a3c74709f2 0x1bca526c563102e 0x13f44304a4f84c2) (w 0x294e13086f894a3 0xee634983b90d1d 0x1c8c39b8a4f0fb1 0x276e43989da94ab)) (q (w 0x21b252bc2650da9 0x26dc3644a598692 0x1bd442f86ce94b7 0x297607e80ea90bf) (w 0x18b252fc4030e69 0xfc0064a618432 0x43c02f875c94c7 0x8940c18148821f))) (q (q (w 0x292434841498452 0x83c0ee41838d3e 0x1bbc21986ec8453 0x1bba532c2611493) (w 0xfba415c8611056 0x1bc2061c0cb0186 0x100c3754a6784c2 0x1b3a534c6f90dde)) (q (w 0x299a535c6f501ca 0x293e2b98a4f09fa 0x1bba536c2610dd1 0x1afa528c73514a2) (w 0x1afa537c235048a 0x29c62b182350c92 0x2182086c10d10f9 0x1eda43ec7b70fde)))) (q (q (q (w 0x1e6441f49df93be 0x29d602d81e294e7 0x1ce252fca5f0e89 0x1c4a3a7c74f0806) (w 0x28f43864a7794be 0x1b2a47bc8f70dfa 0xe9251ec6b30c56 0x28ec0ee4a439486)) (q (w 0x19fc33441dd9362 0xac22b49b18b5e 0x30e061806e88af 0x29e63a484bd0d69) (w 0x1c5a53dc4030e29 0x994370474f8e9e 0x29fe13286e494fb 0x1b8a0a6c14d01d5))) (q (q (w 0x6bc2974a8184ca 0x2a163f586e29507 0x1c0240cc3671031 0x20f453f4a87877e) (w 0x1aaa41ec573150a 0x15ba544c6c301f2 0xf043884a4f949e 0x83c0ef4a8b8df6)) (q (w 0x1a4c1d8868e951b 0x1c1425f86b4951f 0x29ee53d87369523 0x2a4e36f84030db1) (w 0x2a5638584bf0d75 0x2a5e224844b0059 0x1bba54cc34f0a29 0xd5437d4a9b93be))))))))) (q (q (q (q (q (q (q (q (w 0x2443a54a9d8e22 0x2a2c1de8a86953f 0x104e2098414950f 0x1c0220ac7f10ae1) (w 0x1c2c3f8c6fb0806 0x2a863d887629517 0x2a8e11d81b50445 0x2a9637884fd0de5)) (q (w 0x1a42106c20d0d0d 0x26406d4a1f943e 0x15ec2b540998176 0x1db64d5876c8177) (w 0x2692126c24d1351 0x91c2b041a18342 0x18541ab49a589d2 0x23b611f88ec9353))) (q (q (w 0x1ba23b6c2670ed9 0x1edc3784aa78f6e 0x2aae05a84449553 0x8f6274823d0ac1) (w 0x2ab620384e70abd 0x1afa476c23d11d9 0x6d43624aaf8cf6 0x8241454ab18dda)) (q (w 0x6d42d34ab38462 0x1a343db86a0956b 0x2ae63db86ee956f 0x2a9a55dc7b70dd9) (w 0x1a22545c70b1516 0x1f240d34aa78ef6 0x19bc53d47c980f6 0x892337ca4d14d2)))) (q (q (q (w 0x29ec3a54abd8376 0x29ee0dd86028e97 0x2aa63898a5f1551 0x157c2b1823513a9) (w 0x8a6081822893ab 0x244a2ebc5d700f5 0xa2c146817b0156 0x5c404e80209227)) (q (w 0x5c610286e2813b 0x1b32371c349061d 0x97c2ea46cd8b3a 0x17560dd8235134e) (w 0x1aaa4ecc40313b1 0x1c5255fc6fb0966 0x13f43824ac189fa 0x2b1627e87229587))) (q (q (w 0x1c5456084d913dd 0x20aa563c71b0dd6 0x1ab2564ca5509fa 0x5b40f14acb897e) (w 0x298c3164acd82d6 0x2b463f789b2959f 0x2b4e20883d30711 0x1ac256ac4ab0dd1)) (q (w 0x12b43534ad7895a 0x13ee27d837c895b 0x277a56cc4b90d61 0x28b44ef4adb8866) (w 0x1c32516c6f10e8a 0x1a4a56ec71b15b6 0x3d43464adf8866 0x56448185d695c3))))) (q (q (q (q (w 0x8943448aa70a0a 0x260c4ad85710446 0x16bc3c985f106da 0x8d4338866b0bca) (w 0x1a8413089db14e2 0x16bc1b386928baf 0x1a3a481ca710ce2 0x2b7437549838956)) (q (w 0x84c23f85d6954f 0x1a3434881fb01ea 0x154c33745d787b6 0x1b1456d86d295bb) (w 0x6d448186a095c7 0x1d741cc490395c6 0x187431285e70f7e 0x1f64338850504d2))) (q (q (w 0x10cc00c8a710ade 0x1bb437c8a31075e 0x1dd40ef4505954e 0x12ac56147758a72) (w 0x10404d805a8f7f 0x19ac3c98ac88083 0x1a4204dc553149a 0x26e04d8aa78806)) (q (w 0x2a411381410b59 0x168413e80370466 0x16342c581990b96 0xb2c37387b90f06) (w 0x70c47a805d0592 0x26fc1cc81bb0382 0x16bc2f9863b11a2 0x19f4341861d0c4a)))) (q (q (q (w 0xebc1b3867b0cfe 0x1ca45178a5308fe 0xf6c04d86f90e36 0x78451d809c806f) (w 0x21f204dc04103be 0x2b1c56a84030f7e 0x15241e78553139e 0x1afa01bc699006e)) (q (w 0x100c23f89030a0a 0x154c563409d8d22 0xdc28c809c8283 0x19ec470867c813b) (w 0x11fc0e0c3670333 0x1c6c3948a2f0da6 0xde01b809d0df2 0xdc04eca771459))) (q (q (w 0x15241e78982806f 0x7f43d04037806e 0xde01b86988387 0x19ba113c4ab0e01) (w 0x154c164cac90fde 0x141601b873d0e6a 0x1cd42a484ab1019 0x2394048458d8726)) (q (w 0xdc2c685048f7f 0x14162d78090806f 0x17b4345810d0d0d 0x12b420187b70ce2) (w 0x163610882150d22 0x16340a084030bad 0x1a6434b86a1006e 0x5060da89d8806f)))))) (q (q (q (q (q (w 0x1a722c6c5810a89 0x203634c85d7894e 0x132c38a4037806e 0x240e0dd868a91cb) (w 0x8de49e82370449 0xdc4dfc57d0a89 0xdc1eb898293b3 0x14c42768516945b)) (q (w 0xa401381350a66 0x11d4050841301b6 0x2862be836108f6 0x2b2c37e40db9306) (w 0x276451680da826b 0x1ba206dc699006e 0x150a209c6a7097e 0xdc2be80db079a))) (q (q (w 0x21842a9874681b7 0x8d42b0866b0f26 0x175a23dc74109be 0x275c06d847b01b6) (w 0x2842a540db81b6 0x1d144e7857d07ae 0x36c3a28037139a 0x1d143bf89cc8143)) (q (w 0xdc06d80a1079a 0x2862018ada806f 0x1a2206dc6970d26 0x10cc243447b83fa) (w 0x2092243c6970d36 0x21f434644ed86e6 0x1a5c201869b09fa 0x12c435444fd8d32)))) (q (q (q (w 0x12bc35b44b18e0e 0x1a42258c4b10966 0x2ad42f044b389fa 0x14cc45c836289fb) (w 0x1ade56b873486c7 0xda3a3c4b70df9 0xc40a440378a9e 0x10d40698460904b)) (q (w 0x29e0ba80a681a7 0xeaa21ac3b11031 0xde426b41218242 0xd4e1d783528757) (w 0xb32165c2cb1265 0x14042cf42cd876e 0x16261b4858889af 0x12e025840506fd))) (q (q (w 0xb22202c0370d3d 0x1a1a164c5530ab6 0xb242ef459f8c56 0x151e1ec85468593) (w 0x214c0e780f311dd 0x7f4345481983fa 0x297c18c874490a7 0x19c42cb804b0a9e)) (q (w 0x16bc2d886370cfa 0xebc1b381b511c2 0x1cd438987210de2 0x12e202842b0592) (w 0xb26298887f0a55 0x12e025847f0d31 0x19f43d885f3046d 0x9844f0867b063e))))) (q (q (q (q (w 0x6d438d823113be 0x6ae0d5852a846f 0xc662be83610ff9 0x74c2d080e10b15) (w 0xdac1bd893d0446 0x16bc3d885f306da 0x19ec33f867d0bca 0x984118840b081a)) (q (w 0x8dc0e0872913be 0x10ac0da845b07b6 0xdae2a784050096 0x16bc4ed82130959) (w 0x134c2a587630ce2 0x1be40e2857d0632 0xa7a256ca3707ae 0x184c2c383090556))) (q (q (w 0x226413485910eb6 0x1e6433f82af0ae6 0x188c31281b70372 0xec421a82870596) (w 0x1be425686e9058a 0x1bac1ed854f02f2 0xdac3768a31005a 0x12c224844b0856)) (q (w 0x153c3a24287880a 0x1c840e086f0853f 0x101421582870e26 0x16942ec815a8383) (w 0x1ec42f9893d1546 0x15cc205840d0cfa 0x5e453389df13c2 0x8dc23f802d0e8a)))) (q (q (q (w 0x112c22d842b07b6 0x5e62a785370892 0x7040bc847f0de1 0x662025c4050096) (w 0xd9c3a1842b08fe 0x101437b87190e4e 0x36c35041798096 0x21143ba40db8a9e)) (q (w 0x6663cc87b10c06 0x36c34841c18c46 0x1be400c866881b7 0xdc21585190a9e) (w 0x28dc37686eb0dde 0x1740e08926846f 0x29a422b88870f72 0xebc518854f0df2))) (q (q (w 0x84437686eb0dde 0x5e406d86bf046e 0x29ec37040db806e 0x1894493805d0f72) (w 0x221c33d867f0cfa 0x1bc4365836708ae 0x36c39a87130e42 0x11fc01b842b02f2)) (q (w 0x36c2a7809c81b7 0x36e0dd88d4813b 0x1e643d888d111d9 0x188c24c839882f3) (w 0x642b7857302f2 0xd9c165873b094e 0x1d4c3a189430e4e 0x27437b8a2b0e32))))))) (q (q (q (q (q (q (w 0x1b043128434813b 0x1b3c55783190cfe 0x24b44f084a709a6 0x112401686cb0856) (w 0x1b1401b86c30896 0x6ac18c8abe82f3 0x27842be850b09a6 0x10ac38d8ac7112e)) (q (w 0xdc2258449005a 0xc6436b41ab8a9e 0x18944f0843509a6 0x36c33f802d0dce) (w 0x1eec13083670ae6 0x1124225842b0afa 0x199a0d5c1ab006e 0x19f43d882350aa6))) (q (q (w 0x10ac0d589cd0cf6 0x1c8a0d5c47f006e 0x1ca44f084d90aa6 0x153c01b842b0356) (w 0x154c39f417982f2 0xdc21589e109b2 0xb920bcc179053e 0xf5c1b0854b06ee)) (q (w 0x1bc451b8ad50afa 0x5e435f80370892 0x9940fe850482f3 0x43c1cc41ab8366) (w 0x1894131898d03d6 0x18ca087c1fd0bda 0x2b6439c41c186ce 0x98e2c0883a846f)))) (q (q (q (w 0x27da143c9d30e05 0x6f44b6429f89b2 0x20da0dec37d037e 0x100c21985730c32) (w 0x14f42ab809c8557 0xb160d98688813b 0xb2e37284b70dad 0x1c0a172c27513a1)) (q (w 0x12c43a086b30982 0x1e0c3e987b88613 0xdae3b987388633 0xbec17c832506c9) (w 0x1a3c1dd869086cb 0x10d62bb899e880b 0x134c1a886350059 0x12b620189b308be))) (q (q (w 0x1a0c3d8863b044e 0x6ba258c7eb0cfa 0x141629985290326 0x1a6a285c22f0f5d) (w 0x16463c986991132 0x21e2259c4b30d41 0x203404e8577086a 0x10d62ab85530966)) (q (w 0x19f43d88aa714e1 0x153c35086970cd2 0x155c01b842b086a 0x165e25587448967) (w 0x18ec33e87b10959 0x1b7a256c6690d06 0x165c55484ad0962 0x19a433e87b11516))))) (q (q (q (q (w 0x165c54544ad8d22 0x12b433e87b10cde 0x1e5c1d683cf0cd2 0xdc22984510856) (w 0x12cc2a7809d0aae 0x1b9a04ec435101a 0x114637c86bb021a 0x1bbc36f810d0d61)) (q (w 0x12b62018ab6821b 0x19f43d88451021a 0x1a44334867f0bda 0x2124334410d8d32) (w 0x10d404e810c88a3 0x155c01b842b0a9e 0x4365608712813b 0xa3221ac7e510bd))) (q (q (w 0x5cc08344b1815a 0x165e26c8a808967 0x16c62b987ef0ac1 0x14f42ab804b02f1) (w 0xc2c197404b813a 0x111c2ab803682f3 0xb9201bc09d0096 0x2b0c381404b8426)) (q (w 0x14f623d868a85cb 0x184e24f834d0941 0x127230cc3491405 0x4f2319c4a11392) (w 0x1452359c54905e2 0x66e250849d0336 0x65e0ca8197093d 0x1c12372c9e30d9d)))) (q (q (q (w 0x1bf43808707105a 0x1f4c3bb849e8def 0x7412d473b8c66 0x12540e585ae84b7) (w 0x4c42a441cb8c82 0x1c923a1c3d705f6 0xd3c24e4745942a 0x11ac2a1434b8696)) (q (w 0x63c24f446788ce 0x21742b747738326 0x1dde08e802c8eeb 0x1aca3d7c2db0939) (w 0x241435546b3842a 0x1ff6441862c8fa7 0x211630c82a50c65 0x184c16a83590e85))) (q (q (w 0x84c4e588908e87 0x144c4cb485d8232 0x217e12281cc8a27 0x1bc2184c2130611) (w 0x217c3444879947a 0x217e4ed86710bca 0xcda43fc3d50f2d 0x91419d81b303fa)) (q (w 0xcee1038686866f 0xa32441c2a50939 0x296c37748d581aa 0x241640f86f291db) (w 0x1c0a493ca190a7d 0x13b4301492d8976 0xa9e16882a69267 0xc5e18d831708bd)))))) (q (q (q (q (q (w 0x1c7a053c0a7141d 0x237a41bc711106e 0x17b431281e90ff2 0x250e25d86e88ff3) (w 0x1c6438a89610e35 0x255e104895692c3 0x1cd24b6c9a70dd5 0x13642ea498d8952)) (q (w 0x26ce39e86df0e6e 0x1bba4e6c4b70e11 0x12d44e649b39366 0x160c02f80f6939b) (w 0x6cc4ae40f78b52 0x7ac02f804c939f 0x163c2d085bd1322 0xd9c468892f055a))) (q (q (w 0x23464ac87b10f32 0x162c07b805f03d9 0x273a07bc5a10b0a 0x24be24081ed8402) (w 0x1a5a4c8c0e90245 0x1b824e7c691077a 0x2ac49049d18952 0x274e0dd89429243)) (q (w 0x275e36a89b70d79 0x192404881270ced 0x29c2093c24504ca 0xe624ecc6690fde) (w 0x941b88431058e 0x4442e785d10b0e 0x224408c89ca804b 0xade16882b68223)))) (q (q (q (w 0xb1e45183f30e65 0x10c61b483670e39 0xb1e21882c706fd 0xc3a2e7c84307bd) (w 0x1754376430f8c32 0x9143df45d18db6 0x210e20286968f7f 0x1ccc39e83f30e35)) (q (w 0x4c451249e39146 0x241c22a8343069e 0x1e2c433803f00ce 0x15dc3d44067932a) (w 0x2421282be920f 0x280e505806d071a 0xb8e1e482e30ef1 0x15c24b4c9690d15))) (q (q (w 0x25a2507c86114ae 0x241c406496993b6 0x16400381069457 0xafa516c01d003e) (w 0x22de0968a2d116e 0xe9c1d180cb1405 0x28be2f689689407 0x19fc2f688270d15)) (q (w 0x15442a689db107a 0x9c0d881390212 0x1643cf842b08aa 0xb7c15f801d003e) (w 0x153c45b8a030542 0x1e5c483832d10e2 0x28ac033801103f6 0xf242a482130af2))))) (q (q (q (q (w 0x19e3d485670f52 0x276c3448245039d 0x19fc2f286a10f3f 0x6cc34548b78cd2) (w 0x9143504907839e 0x7ec0238689120e 0x241e03383c90a92 0x17843c987eb0d15)) (q (w 0x7415f4907920e 0xfc51080590542 0x241c2158a1d0ef2 0x32c1d149078792) (w 0x2415088bf00da 0xe341c78329057e 0x276245fc3c9120e 0x22dc023838d07e2))) (q (q (w 0x28bc33848b78792 0x25a43d2879e920f 0x29c41f88871008e 0x10ac3bc805d120e) (w 0x15f434b479f916e 0xf341d247a58a86 0x94411648b7889e 0x201e3b98806920f)) (q (w 0x25a62f6887b0d19 0x5ba44ac4311129 0x99436e4a2b8a1a 0xfe41ee88e4945f) (w 0x1bf415882f687bb 0x28bc21d83dd0e1a 0x19143c985710ade 0x19c4339866b0c3a)))) (q (q (q (w 0x9642ab8a950ac2 0x1e7453a822f02ea 0x1b5a12cc4d3000e 0x21ec1eec6a5097e) (w 0x9842ba867f0bda 0x36423c842b0826 0x9642a887cd0846 0x20ec3dd87810a3e)) (q (w 0x150c1e983d7075a 0x13d42be854503f6 0x16c052856a84b3 0xd7c28240a583b2) (w 0x78c12a878d0847 0x93c21140a5814a 0x1aba211c1e31466 0xac4385447991b2))) (q (q (w 0x147c1fc86948a3f 0xe06218838106fe 0x147e39984d90e59 0x19fc30e83810d21) (w 0x16c483825d0ae2 0x156421180470082 0x2943c083d7075a 0xf4c41d8545000e)) (q (w 0x33a1c0c57d0a86 0x106020805b013e 0x1b9a02dc8c10d19 0x11c406744239176) (w 0x283a238c44b07de 0x108c02d85ed0cfe 0x1cb648286f88d4b 0x17ac3d885f3157a)))))))) (q (q (q (q (q (q (q (w 0x27bc36a473380b6 0x1a9635287330dce 0x1a94399c26114ad 0x28ec187847100e6) (w 0x9e402081e3045e 0x2941c0844b0aae 0x272408480e904b2 0x127425084f50a1a)) (q (w 0x1eec3c0800700e2 0x7ec2a183d31076 0x106420857d0a8a 0x1ec42f9888f0e59) (w 0x29433e8a0e814b 0x2254218870c814b 0x1eec020880e84b3 0x28aa020c57d1076))) (q (q (w 0xd0617083410056 0x1e042a183d7101e 0x39c2be87bb1076 0x20ec3c083410082) (w 0x1062be854307ae 0x1a82073c0a507b9 0x1b9a1a0c413046a 0xd0407343819342)) (q (w 0xd0611a841281cf 0x9e4067807301cd 0x10c6240869a81cf 0xa7a352c4bf0d0d) (w 0x1a9437e87050876 0xf74348847907f2 0x15ac0738557152a 0x119c2368473005a)))) (q (q (q (w 0x14cc27a850f0a12 0x41456681730a56 0xf4c1eb81d703b6 0x2403885450a86) (w 0x2c40782db0f02 0x1042be87bb1076 0x147c078849481cf 0xbdc20683f90d5e)) (q (w 0x18fc3cc897d055e 0x19f43f940f18562 0x136420a40f181e2 0x1bfc382826507f2) (w 0x96454a869101e2 0x5d453a40f1875a 0xc9c29584f30f3a 0x13d424f81230ee6))) (q (q (w 0xa4c00483dd01e2 0xf4c020800b01ce 0x1eec41d854307ae 0x39e218857d0f02) (w 0x8d429584d30ac1 0x25a434687730ce2 0x3c624f81090246 0x11c403983410149)) (q (w 0x3c427a850f005a 0x24038854503f6 0x2a5413c82db054a 0x39c2ab878107ae) (w 0x20ec020800b101e 0xf742be85430f76 0x150c1eb883b0f76 0x19c44d340718afa))))) (q (q (q (q (w 0x29654a89690d1a 0x1b7436a843b13c1 0x155454a80a50db6 0x1dcc29584d30aa6) (w 0x142424f81090246 0x7ec2a183d700e2 0x20ec020800b0a8a 0x1c63c0857d0f76)) (q (w 0x189c2f7805b07b9 0x39e21d88de814b 0x13d424f81090149 0x39c312867f0aea) (w 0x4d440782c10876 0x153c399869108f2 0x10400580710aa2 0xeb41eb83d303f6))) (q (q (w 0x1eec41d85430a8a 0x1a5c020c57d0f02 0x1a4c05086a080e3 0x28634880710d1a) (w 0x12043fc85090d35 0x6ec3f6860d0cfe 0x1a5c34886930d2a 0x289c399868b0d1a)) (q (w 0x20840fd80a5918a 0x28602080a10a9e 0x194c41f88d106fd 0x166451386910d42) (w 0x19f4342861d0bda 0x7143f682650cfe 0x1a2c02089e304b2 0x28605085570aa2)))) (q (q (q (w 0x1a4a078c9090cfd 0x28602086970142 0x48e40b85550e6d 0x1c443af884306f9) (w 0x5d625f870082e7 0x75e0388aa70d41 0x277c05c87c500c5 0x6ec41187930be2)) (q (w 0x1edc345859b0cd6 0xe4c3998653046a 0x18e350868d0bda 0x75c0318671156d) (w 0x1a6a031c0a10aae 0x136434680b98aaa 0x1a5421789af13be 0x1a8402089e30d16))) (q (q (w 0x3c2031c07100c6 0x1a5434789ad06d2 0x1ac2078c68b0d22 0xe4c02080f10472) (w 0x25e41e783ad0a9e 0x11e2078c0a100c6 0x25e41e7869107e6 0x1c405080630a9e)) (q (w 0xe4451a839c80e3 0x13c43e684ef00ae 0xe42050c5770ad6 0x15a43c68505064a) (w 0xf54050825503b2 0x28641089790aee 0x16c20ebc2a1101d 0x136434d41db84ca)))))) (q (q (q (q (q (w 0x24e2149c5b10473 0x2c478429f8866 0xc9e11a868c855f 0x6fc02f87e70079) (w 0x16ec2c584ed00a2 0x68416185a10b0a 0x1664343868f0216 0x19fc34285ed0c4a)) (q (w 0x4d413287ed0866 0xf241d68379038a 0x1a2c203840907aa 0x28435086970ca6) (w 0xf602083f100e2 0x11e42ab84531485 0x265415187fb0eee 0xcb402a8057001a))) (q (q (w 0x1e941fa881110e2 0x1461f88071007a 0x16c34d8381103d 0x19fc33e85ed0f62) (w 0x14242ab8733141e 0xc940d7852d09ea 0xe2419582bf003e 0x2c08e88f10212)) (q (w 0x4d62a481fb0142 0x4d402a81d70019 0x4d634a838d0712 0x17420d0c3270525) (w 0x6820dfc72309b2 0x6fe39981bf0866 0x1cc1f7842b0341 0xc3c2ab8733037e)))) (q (q (q (w 0xe2415c82bd0aa6 0x1e941fa8051026a 0x1a541f88071007a 0xf601e87a507ea) (w 0x1a82028c7931359 0xfc403880a1007a 0x13642a9869a807b 0xfd44f080718d2a)) (q (w 0x1a4c350868d0866 0xf434b82151042 0x155c34a40738082 0x1cc35083f50143) (w 0xf410a88210d2e 0x2a4c37340738082 0x85441086a0826b 0x2aac4d941bf807a))) (q (q (w 0x133c553833f0286 0x136433986450996 0xbfc3a5866f0902 0x10ac04d83ef0aa6) (w 0x29a41ed839307e2 0x19820a1c9e30aae 0x50c56e866b0f26 0x4d42ab8a69037e)) (q (w 0x208403983c913c6 0x10401e82150f2e 0x2b3c0048658807b 0x221c2da87b9023e) (w 0x1ff2039c21108ae 0x16d201fc62d007e 0xfc3bb811f0192 0x7c0ee41358422))))) (q (q (q (q (w 0x47c3fe8009061e 0x154c30c813503ee 0x155c04d811107de 0xf4108882113c6) (w 0x7da09ac04107e2 0x1cc1cf84530242 0x155c3d58111026a 0xf4108882113c6)) (q (w 0x217401e40738082 0x47c3d7800c8243 0x1bc18c81f70a1a 0x48431887ab0792) (w 0x4d601e821100e6 0x1c7c39483f50e39 0x1a5c1fa86a08287 0x84441080410d2a))) (q (q (w 0x28e43dc41bf807a 0x132c35040c38186 0x20ac33e86430d36 0x47c152800c83af) (w 0x75a0eec49f093a 0xbfc0ee84f50792 0x6fc2ab85530186 0xf240908631026a)) (q (w 0x1eac108882100e6 0xf602083f1007a 0x1ccc46281a10d41 0xdbc1cc82c11082) (w 0x19fc31286930d2a 0x1ce46283ad0cd2 0x30e33f87ed0d15 0x1f04090c6a50d1d)))) (q (q (q (w 0x5d60ba86b0826b 0x1a2a09ac85d0269 0x155c51741a1935a 0x68633487d90342) (w 0x1a340dfc8170171 0x68433e87b10f6e 0x15241e481350d26 0xa7c41086a1007a)) (q (w 0x4d602086970a92 0x22141b3848d0331 0x1fb430e86910cfa 0x1a5c0f280c313ee) (w 0x97415540c38d42 0xfc31687b9008e 0x47c4e581f28343 0x9dc20d802c83af))) (q (q (w 0x68448e81190096 0x1a444ef868d03ae 0x4d4350839307b2 0xf44108549075a) (w 0x4d4061868b0082 0xf44108549075a 0xf4091404b8082 0x187c31641238082)) (q (w 0x20dc487804700ba 0x48c338861d0c4a 0x1c444ef86ef03ae 0x30c350804b0dbe) (w 0x15241d6803d0082 0x12e1c98821026a 0x93c44881d70209 0x155c0ef81e1145e))))))) (q (q (q (q (q (q (w 0x19e43fe40c384ba 0x1ee444885b50c9e 0x15cc12e80c30cd2 0xdf41c18369008e) (w 0x416158868e8187 0x11c33e850b03bd 0xf3c08283830186 0x208409a86a1075a)) (q (w 0x12c349803d0a92 0x187433881be8187 0x12b401e88210d42 0x1a84061861d0ce2) (w 0x1f740b940c39042 0x1cac39b8369102e 0x4d401e85570aaa 0x202c54d81238082))) (q (q (w 0xf402086a10186 0x1a4402588210a92 0x48c388404b826a 0x23141e7890b0e7a) (w 0x20842a480410aae 0x1a5a061c04b026a 0x104025812395be 0x894110822282e7)) (q (w 0x218429c836d0343 0x1a3c158837d0706 0x19ac30e87930be2 0x1edc13082350ce2) (w 0xf3c34883db075a 0x1a5c21b843902e6 0xf42a481350096 0x1a84061868d0082)))) (q (q (q (w 0x12c34b890b1042 0xf24039404b8082 0x85410880630082 0x1ec455b40738096) (w 0x156c46286690cfa 0x19ac3c986688187 0x5ce21789de826b 0x17120ebc6950d1a)) (q (w 0x2ae437786df0f62 0x10403980c303ae 0x1ccc2ad81fb007a 0x1a2a039c04b0422) (w 0x240c34989390f42 0x19ac3d887930fb2 0x154c52640c38e66 0x30c34641d7807a))) (q (q (w 0x104039869703ae 0x8442ad806303f6 0x26ba039c04b042a 0x1a54345869b09b2) (w 0x84403985570aaa 0x85402081750096 0xf543d240738096 0x8442ad806300e6)) (q (w 0x2a12061c04b042a 0x10a20bac6690aaa 0x1ccc02d41d78036 0x142424f81090172) (w 0x5d433f85ed0d36 0x7ec01e89f5102e 0x844345804b0422 0x219c34940b98096))))) (q (q (q (q (w 0x30c05c842b0866 0x854108806300e6 0x16ca031c55b0096 0x23e4341407387a6) (w 0x30e01989528173 0x1340e489510c05 0x16142c785bd0186 0xdf40b18093063a)) (q (w 0x1e641b4897b0abe 0x19fc3ec40c38f62 0x58e376805b0bda 0x5d637f84b70e5d) (w 0x12c01e821101e1 0x7262c4856e81e3 0xd2c31980cb074d 0xe84065863283bb))) (q (q (w 0x1f3402b84c483cb 0x8862e7896283ef 0x12a149c5810f51 0x15f43c7429f842a) (w 0xb0e0b381388557 0x157a17fc2090121 0x227218cc40b09b6 0x186c43a432589be)) (q (w 0xd061a18364864f 0x212a1a1c2110f81 0x8440ef4327864e 0xe7631586ae86cb) (w 0xe7e2b7818b0ae5 0x262c0e6809311d1 0x19fa049c0f30002 0x1e244bf43a19002)))) (q (q (q (w 0x2451043dd8876 0x19841cb8822881b 0x1d521cbc7930bd2 0x115e1c4838d057a) (w 0x1a1a233c79b0cc1 0x11ec052446d8972 0x16bc23f868b0d32 0x21cc0e286690cfe)) (q (w 0x23aa052c259118a 0x21cc4d844718902 0x169a238c47104b2 0x1af435f89db072e) (w 0x143c286802c872f 0x11e608c843c88e7 0x1554268814f0879 0x7c275852d0642))) (q (q (w 0x1ec44d3414f8a12 0xf761b783dc88f7 0x12b624f86130a29 0x1c42265c11301d5) (w 0x287c34f44cf885e 0x13b60c182d709d7 0xe8a279c34b0c65 0x13b40c181dd83ba)) (q (w 0x273c34f44ed875a 0x13de27b869a8a0b 0x2a6428a834d0745 0x10841c6434d90aa) (w 0x2f423b450b80ae 0xee61dc869e8a1f 0x147e1d381e50745 0xb742b4c3a3089a)))))) (q (q (q (q (q (w 0xb4415c82f48ad7 0x3f41618a5c85eb 0x154c18684d081fb 0xfd43de889c8587) (w 0x28043ee8976861b 0x14e029800c8b13 0x18122c5c42f10b5 0x34c22f80790662)) (q (w 0xcc643a870681a7 0xc9e3a083270e05 0x6440ce86b30945 0x268c064810304fa) (w 0x12c30f891d0232 0x19ac3c98574833b 0x166e4f6857084fb 0x14ee0dd853b1181))) (q (q (w 0x1b0c21d83f913ed 0x169e36386bd0d8a 0x7e22d9c3d70b01 0x44205ec0bf017a) (w 0x21b41f740bf841e 0xd041d1420f8712 0x2e605c867a8683 0x19ea05dc41f0175)) (q (w 0x41434845b58876 0x230c1a7851e820b 0x1a2a2e2c3cf05ae 0x194006405b80b6) (w 0x296052868880cb 0x1b12022c0450019 0x13f42cf45cf92fe 0xf3c4cf80a489fb)))) (q (q (q (w 0x153c57088fb0a86 0x2962bb88fb0aa2 0x1a3434581bb090d 0x20ec0788699142e) (w 0x23ec12c80a50422 0x15342a8854f079e 0x2962bb85430a8a 0x106020883b1005)) (q (w 0x2942bb854307b2 0x1b0424084fc890f 0x104c2a68a910d4a 0x2942a78259090e) (w 0x10ec23844138aa2 0x15442a786930d2a 0x15dc209899f0d12 0xfcc27d4413890e))) (q (q (w 0x1a5c08283690902 0x276c34886950d36 0x4842a183ad133e 0x2942a685510a9e) (w 0x15dc2a18413079a 0x20ec07888028827 0x2962bb80a50826 0x150c05283d50241)) (q (w 0x120430644138aee 0x1ccc4ed869b0d2a 0x104c4cf883b0d26 0x15342a180a50792) (w 0x2962bb854f0aa2 0x280c0658a0b071d 0x1c3a209c3a3074e 0xfcc43a4471899e))))) (q (q (q (q (w 0x133e089877c890f 0xc9a19dc33b0d11 0x81c09343278956 0x9c42241278366) (w 0x81e1a485150dc6 0x81e1038883061d 0xc3e37e84b70e49 0xdc1a4c29f04c5)) (q (w 0xb840cd44fb8a9e 0xf3404d83ef0c32 0x13ec23483d708de 0xa7c2ab854f0012) (w 0x85401b87971076 0x81e18582068337 0x34103809b07dd 0xf5c237801113d6))) (q (q (w 0xa7c2ab854f08d2 0x85401b87971076 0xdc14f883b0b02 0x1a3204dc19b0a9e) (w 0x166c346419b934e 0x24a44f842078e66 0x13dc4f7868c8617 0x153c26a869d0d42)) (q (w 0x50434944698aae 0x1a4434686970d12 0x1e4c52a848109b2 0x506350866f0cd6) (w 0x11be24f812f0a61 0x50427dc3d70efd 0x153c04d84690aae 0xac41b381ca8283)))) (q (q (q (w 0x2443df848109b2 0x14f434d868f0d26 0x1ccc350869113b6 0x5ac08341cb8d12) (w 0x139440a82af09fb 0x440e582130232 0xdc2ab854f0282 0x13f440a41418136)) (q (w 0x122433741cb89ca 0x148c2a583cd0d42 0x153c095849f09ea 0xdc0a0885d0e66) (w 0x1a22244c4690aae 0x19c42f6868b0802 0x4243c086a10cde 0x153c244813b0803))) (q (q (w 0x217439989db08d2 0x155c01b809b0282 0x11a42a784008913 0x50442e873313b6) (w 0x10062ab80370136 0x1e04350885f0cdd 0x4f409c81fb01da 0x50442e84690a9e)) (q (w 0x10042ab809b006e 0x25bc34444e58022 0x1a8433786770b32 0x67c24481fb0f02) (w 0x11a42a7801109ca 0x26c0a0885d0e66 0x11ca04dc557006e 0x26c4618a2508a6)))))))))) (q (q (w 0x11a401b81410802 0x5062e287d68137 0x25141518a9707dd 0xa8e0398ad30822) (w 0x19ac49583970d89 0xfc40238a7112ce 0xcac4ed8085071e 0xb6c445855709a6)) (q (w 0x216016834b0c32 0xb8416dca3f0819 0x127409780850052 0x1a842c081fb093e) (w 0x84c2a787970546 0xa604d85430a92 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3763473600595984924690),(12,115759259418578960490618965),(18,465523227572401710992236101796336790388754),(20,41377049161716937573979407150124220585),(27,136904634491092),(30,1121528813870030941),(31,7822248249101363986583),(32,9445854494552757960885),(33,102265051635863),(34,873787398487720084),(37,1121528813870055605),(40,227055661441079),(41,959373384130732181),(45,11437819095290332250150),(49,1121528813870030973),(50,873798943896756375),(51,1139547609352544425),(53,999917878961954975),(56,8389501018),(57,1121520016971964564),(58,10183012602437211217941),(72,1891580567133552693),(73,762596454446163486473927884835),(76,1319067),(77,1121524964774281385),(78,1121522766086627540),(80,1531994),(82,16980582641),(83,1067474619869798548),(86,25635856415),(87,12618009845614873600022),(88,4612095893827939188789),(91,115465033769530252841336863),(92,3579091739248066953275),(93,9335137998564702724284),(94,100616455331999),(95,127005875413161),(96,9445746396616225063068),(97,126035128795224718254448661),(105,263407354616386068348778508926413780314130742725795858),(109,441404446032224311),(114,131952670105653),(115,12617982822367774810182),(119,1076488969238864046),(120,9187564043225374564520),(122,123157383282747),(123,255943100278764931458342713504720158945348142357528604),(126,779215655409049736),(130,14228717637),(133,170427993628707),(134,1053968770869878868),(135,573052621612070509751519844110112584515618),(136,127005942538409),(142,132506654728355),(144,1638568),(145,15034138719),(147,563000534647611433),(154,209469448831070),(160,136904701567177),(161,9298167939327274491990),(163,1342104578082299938),(164,6369414459848786694579663816376346),(166,842268249215500451),(167,1085496718316380336),(172,1342130966160039973),(173,1342132618984276011),(174,96725429042773705840017453),(175,563016480385065045),(177,529894555443702443279594741798),(178,98966516719765),(183,9445818464105330491560),(184,1053942376483864633),(185,563003285910020155),(186,131956026703962),(188,71334740911058234872725699),(190,1441184869865873447),(191,792373507637275007030577659936),(193,136353804877913),(195,4612172441276031369264),(196,14094708618988599263279),(198,16107577515),(200,131954214576300),(203,15503581355),(204,8458220421365709051710911130804306),(205,208919692550252),(206,5050891983687900649713544507859113),(208,427413097716750227533077983790864315621394),(209,131955623100457),(213,563003834994450485),(222,983027153281856454814268317747),(223,208919759659100),(224,28413151358217949832331284),(225,125736255201669285132279858),(228,1032557448648182613408651690005),(229,616563961819428198558916165768),(235,9298167940976811278509),(237,563009333357936695),(238,127008090284230),(242,1040454123899175063),(246,4464553466435654311989),(251,76473450488745644479127733),(259,837769594638549100),(261,12765570287955625025562),(262,11275280441),(263,579423041886100380084134854810),(271,210014103625807),(272,4464535452037144838166),(275,123158724927584),(276,846777347407716521),(283,131956429095008),(284,15704498285),(286,208915598368813),(287,1711436584387567645),(288,1387139475112828948),(293,208915598319661),(294,1711436583582212125),(300,119861130461267),(301,138552223965364),(305,9298280541413258469545),(310,210014304690223),(312,1387139475112869933),(313,14094708618988599263263),(316,12819316918),(317,1040435979809480854),(318,209464347836478),(320,213862461562910),(323,131956832010312),(328,15503056935),(329,9298280541413258748117),(330,12617996333166656790595),(335,1121528813870031017),(339,1040442578087477443),(341,136905372737749),(343,1040449175089889443),(347,1040444227354910856),(353,8781713157804114108586),(354,12080046131),(355,56497301542742076772539275214978719764),(356,77380144857959665627627696),(357,131954818596918),(358,63477574189987661186125746889952919618),(364,557140120994469054656531415198),(365,534854782361874488305294794932),(369,75264118741675603815604374),(370,1053968770064572488),(378,8523368656685273522371),(379,102766738411480520912969796),(383,1891580571093024821),(388,9187559539075186106551),(389,72544183090872741679431732),(390,37782916796577929981739082),(391,131955758268502),(395,12986944728738331992133),(396,1711436585058869325),(401,98967321714740),(402,1711436585461620827),(403,4868347817744342249144500909416521),(406,1121517267924459716),(408,841871769642437550656461693013),(409,25636249679),(410,14020088499305101877301),(411,4612172457768370216980),(413,12080971833),(414,1067465274222354596),(416,72543814291118502864011400),(417,1121513418693992629),(419,119858042642522),(420,9298280536465456144553),(421,15503974607),(422,72544367774506058138288291),(425,12987016787981570318413),(433,77380144848952466238668976),(434,1121499673590669460),(437,131956429357152),(442,218259165700130),(443,136901614280841),(448,1135009372893061174),(461,12618036867212637823049),(462,11364176226488867577909),(463,25636356143),(464,210563389603890),(469,72544183216943293602111571),(476,136353804779609),(494,409875950441381950),(495,12618117933655130808342),(501,57491017589530227767376192838092308498),(514,116561655111769),(519,29017651170518961221894172),(521,76472528052456169122873526),(522,563010433809350718),(523,121510733455532),(525,1085494517682479270),(529,1135035761172521014),(534,12618117935304666701894),(536,1917027),(538,14020606462196490149980),(542,132506923622566),(544,1860035030454779983),(546,29017724957496355705962526),(552,170986541858910),(555,8117540287063193460908),(563,4464535452585155821623),(566,1376369),(567,77380144857963514052419753),(568,1008926177526276180),(569,132507192058014),(572,1085496718316200105),(573,229256563884091),(579,1531277205727518793),(594,1071983718196240559),(598,1080992568932941990),(600,14094753658283743445023),(601,130304208838818),(610,1139534415213011092),(612,139104932864215),(613,1040424983753687203),(614,199019188805674),(615,1040449724912836771),(618,138554573144173),(619,114852565049366588005195806),(624,116559507824724),(625,990910129817362633),(629,136353670561881),(630,136354945728601),(633,127008559906974),(635,15704399983),(637,136905372737737),(641,210013633912911),(642,136354475966553),(643,33854018603831621241389086),(645,1013428677709832349),(647,68010268698602297355395223),(649,129208119845033),(655,1040450275608477894),(669,29621708125842119395303462),(670,12215287865),(675,77380439942808953041780920),(690,210014103625815),(692,1040455223477985478),(693,1040455223477985475),(705,213859441066002),(706,213310356422684),(707,216058464321554),(708,4612172457220829257748),(709,4612181473766536872027),(710,1135044011402985656),(711,220457182003228),(712,227064856494174),(713,4612172460519297032262),(714,3449209),(715,1053942376752324671),(716,3547457),(718,1387175209643450404),(720,217708402933788),(721,8892407130847639757015),(722,222656205258780),(723,539806542482014423866332250164),(724,213860246470686),(725,116561655308372),(726,217708537167902),(727,231453774987314),(728,563009333357953084),(729,9482761497898112458953),(730,210012828524603),(732,3219733),(733,3252501),(735,2498837),(736,3350805),(737,136355146301539),(738,1121527714358681801),(739,3219739),(743,14094276341596508635188),(745,3186987),(746,563009331009085466),(747,1966183),(749,3383643),(751,1794172),(753,3416373),(754,3449141),(755,231452701007907),(756,3383607),(758,3449143),(760,3383611),(761,3416379),(763,3416411),(764,968380583385489559),(765,123710025162926),(768,210013231210555),(769,229254751731762),(771,3252549),(772,3187015),(773,3252551),(774,441402797100351538),(776,11806425146921314607145),(780,15503843531),(782,3449173),(783,1040432131384615062),(784,3383639),(786,3449175),(791,2580789),(793,127007419056286),(794,8892393622246639657129),(797,3514721),(798,14130485214428430483478),(799,3416421),(800,3449189),(801,3416427),(803,229253677752355),(804,208915598639157),(805,3481969),(806,123159664599129),(808,118761551593629),(809,12215189561),(810,136354475982937),(811,136354475868249),(815,990910679573176521),(816,210013029621815),(819,1711499815500619836),(820,210019204644958),(822,11363640238757300838436),(823,114857251076368393546711165),(829,25636356155),(859,126458870956128),(870,93095921997267403016724516),(882,131954818580532),(891,115461271264317939239157832),(920,123156577591392),(921,12483739711),(925,127007418998942),(929,9187519003930230595753),(930,131955758006358),(931,117661166870614),(934,102762052371028396944760900),(935,9298240000219713241181),(936,72543814291112455550042248),(937,1117015867253227609),(938,959378882964062357),(939,113648177637759680863010872),(940,3121461),(941,215509513912350),(942,31133049908326391303356434),(944,1040455223880638665),(945,208915598770229),(946,208915598811189),(947,210014103363639),(948,93700236801661634347417641),(949,216059135492124),(950,114852564932257053365755948),(951,210018935488571),(952,93695551328666912121307177),(953,15503597743),(954,563010432869826620),(955,1085494517615059102),(956,1121518367436087446),(957,11363757331797856657444),(959,136905372737752),(960,136905372737751),(961,1121496924677259414),(962,968391031363518614),(963,4058562950183015301158),(965,1040449725718405270),(966,139101912670389),(968,1711436584387829820),(969,3383679),(970,3137913),(971,136903694655657),(972,3416405),(973,210564597612600),(975,5111783779247407021242923827044408),(976,125736255201669285199405106),(977,210013231210558),(979,140754200223945),(980,140754200223957),(981,136903694672053),(982,136903627808952),(984,3416445),(985,3121529),(986,990910679573176515),(988,1121500773102297238),(989,140754199961781),(992,136903493492920),(993,27203708840586732533669906),(994,25636233278),(995,17181909081),(996,18611017479185178991377928238252908562),(997,1121514519010910377),(998,139104396091548),(999,76171514195257415731437749),(1000,6369374840931900075437192479227932),(1001,116561655693396),(1002,34155954870293305429237833),(1003,130857387614409),(1004,210013231177790),(1005,130857387352233),(1007,169882935853116),(1008,16711614553),(1009,136903694672041),(1010,208915598811228),(1011,12617996333166656446483),(1012,11585118262331840045082),(1013,25636356151),(1015,3137917),(1016,8265096218102433816648),(1018,13909259411126936551492),(1019,1720428389808431159),(1021,132506655056079),(1023,130857387548873),(1025,15436677288),(1026,16107765928),(1027,1153054011261845679),(1028,109962437992520),(1030,1966310),(1033,8191345281055142961309),(1035,208915598762076),(1036,6247190151800804315119282896994322),(1037,1441184320042999840),(1038,15503769711),(1039,208915598762044),(1041,1396148323836420118),(1042,52178243255081260601996605983754985491),(1043,1396146674501828646),(1044,1396146674501853222),(1045,1720498217320661102),(1046,1720437187243941975),(1047,6937099128260968175037560423899221),(1048,127006882062499),(1049,1071983718196240547),(1050,25637544030),(1052,109963243364404),(1053,140754199945385),(1054,1720507014755827806),(1055,12544200349672563974212),(1056,132506923622598),(1059,1071983718397567134),(1060,3137847),(1062,136903627710648),(1063,9187518998432739565704),(1064,1878069771338784859),(1065,12214280245),(1066,131403384914083),(1067,37782510954696409776357408),(1068,25569378398),(1070,136904701305001),(1071,115157047326842945460961316),(1072,25636487227),(1073,25637543998),(1074,130857387237539),(1075,1040453574143418569),(1076,37783101241497370002866249),(1077,11363464597822077575204),(1078,128656686538949),(1079,15705358435),(1082,12544222869869992517705),(1083,1121522764475736245),(1084,11364230279586041364582),(1086,68726859464763),(1087,1121513418693976233),(1088,1053944575775555645),(1092,139103053717676),(1094,210012559884319),(1097,126458065264724),(1099,131955623256148),(1100,210013902397534),(1101,4612231013361833705528),(1102,1711436585126076507),(1103,15973802055),(1104,11437233557518980358191),(1105,1008926177526521949),(1106,1540281106246066246),(1107,210013230972959),(1108,981901273375367252),(1109,1711436584051974173),(1110,4612100382032457539620),(1111,132507057873052),(1112,15532428756830967447588),(1113,131956832108628),(1114,4464607515128942485560),(1115,1121520016703086742),(1116,1153054011597381808),(1118,11806479191216354689072),(1119,75263565330339045240635561),(1122,123159933796447),(1123,98967321780281),(1124,1085494518890553545),(1125,102265856663610),(1126,117659019452502),(1127,138555109474428),(1129,106394327000143595035074633),(1130,11806353090426855424029),(1131,27918057531),(1133,445897599628140562),(1134,115158154280041279920726066),(1135,12617996333166656921670),(1136,1878054926186668085),(1137,15436415097),(1139,140754200207561),(1142,114856217842503288603115616),(1143,3099350260652188016658),(1144,1040449175090118822),(1145,1013430876867567764),(1146,12986944728738332057629),(1147,1008923978503880793),(1149,140754200305865),(1150,8523404688231541416137),(1151,11363460092572981411860),(1152,1878059874593038386),(1157,14630527071),(1158,1376377),(1160,128657222557782),(1161,3568263526443546791099684667418792828747341842),(1162,1693419986855043128),(1163,14094897792715420532815),(1164,1040449724778659998),(1165,13423149177),(1167,990910129817329860),(1168,432388448268328987),(1169,12544200351321898524740),(1170,1053965465556934752),(1171,206720400826456),(1174,126457259958374),(1175,4464593998832300646453),(1176,4612172461069388365874),(1177,15386336511610721812514),(1178,12618072894360322195535),(1179,1787975233433673746),(1181,132506654728361),(1182,114859537981652103437107245),(1183,131953476304948),(1184,210012828524599),(1185,109963646017594),(1186,12080865429),(1187,130857387352239),(1188,130857387614403),(1189,1720503715951943774),(1190,124824616492546812467724306),(1191,112163609436357),(1193,126035128795223068785655858),(1194,1085496718316462281),(1195,563016480049528885),(1196,841895944026646574139248672797),(1197,210013230948383),(1198,4464553466435654320178),(1199,4612231013362437890104),(1200,623996741834678803559212351544),(1201,1693419986183954488),(1202,11806479191216153337888),(1205,37782326334113491792052244),(1206,14020480361403232649300),(1208,1693419986049638456),(1209,1711436584387780661),(1210,1071983718196175017),(1211,12544348970109601751060),(1213,1711436583985127484),(1215,210012828524606),(1216,1540281106246066198),(1217,1638503),(1218,968378385771577503),(1219,139104932864201),(1220,230905831325749),(1222,126458870571104),(1223,11363685296194319745077),(1224,819750801170038951),(1225,1765621064811290657),(1227,130857387286697),(1228,77380144799411771899814089),(1229,112162871140533),(1230,918837140670292132),(1231,140754199961769),(1234,25502392365),(1235,208915598770235),(1236,14315177848892333588552),(1237,208915598581789),(1238,210013231210551),(1239,563009333559517239),(1242,107214464581781),(1243,1711436585125765173),(1244,98966986522773),(1245,12987070831177367224400),(1246,1387177408398270500),(1247,136905372737720),(1248,9150409311109021220904),(1249,1071983718397493406),(1250,4056932568687735204706883541286966),(1251,16108011688),(1254,16644636785),(1256,126456051998774),(1257,900822188176105523),(1258,1711499812279394396),(1259,114854815871939288167710774),(1260,6863008549516570509404),(1261,102266796671027),(1262,8376912496917237589239450678476830),(1263,68725785722939),(1264,68726725263419),(1265,1135030266031145053),(1266,563010433742258268),(1267,4058725100662133604402),(1268,1121520017173307590),(1271,68726859595835),(1273,97318457401512),(1276,534855080350019732779898961975),(1277,229256563925051),(1278,1053968768722395188),(1279,999917329072120009),(1280,1711436585126027349),(1282,10805821589),(1283,123709890928812),(1284,8302025742198999892116),(1285,100066162565269),(1286,1121528813467656393),(1287,210019204644974),(1288,115456548321307236879417374),(1289,9150431837357589463204),(1290,117659019386966),(1292,12214804537),(1293,1121513418693992617),(1294,1121518367436087494),(1296,972894630655197330),(1297,4612172441275964235802),(1298,1071983719337238694),(1299,123159665344601),(1300,116559507759188),(1302,112712022794389),(1303,119858981978175),(1305,918837140468826260),(1311,963883583378350277),(1312,1414164371814653978),(1314,1080990366889271354),(1315,954873080286224471),(1316,1008923976758190138),(1317,14094366441084967092286),(1318,1711496513744511068),(1319,1720503715952541790),(1320,14094348423386178084960),(1321,138550948364351),(1322,14094366437786567262314),(1324,131407344656581),(1328,9150404815209196961940),(1329,106663500767381),(1330,1008923976758190143),(1332,9298167936026860560442),(1333,1080966177231274096),(1334,109963645616191),(1335,102266662002749),(1336,1711470125062791260),(1337,15384998937023834923076),(1340,136355146694762),(1341,1878054926186668087),(1342,126456051843135),(1343,131953610063935),(1345,633898146676459625114821296296),(1347,1008922878186299481),(1348,954862088324022309),(1350,846777347407683732),(1351,117661166674005),(1356,1080995317913739438),(1358,8265096218101628436561),(1359,126946509272449804040339509),(1360,229256563884085),(1361,11585118262331840045098),(1362,1053968769125048378),(1366,208915598680141),(1367,1720477324317278260),(1368,963872586918969395),(1369,11806461176817845182512),(1370,1860040527677186101),(1373,14020489368602487259222),(1378,1053959967998795862),(1382,99517682000020),(1384,1724947384008187989),(1385,1121520016971964612),(1387,123156577443936),(1392,123157786034344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441559,get4 s2441559 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441559 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15241098797117d 0x2144cb8028810b 0xd6c2c040298136 0x128c09882fb06b2) (w 0x9e406742a385aa 0x298c06e855707da 0x20c1c4838f0ca2 0x17b402d40cf801a)) (q (w 0x275a02dc7330ce2 0x16c47689a702c6 0x14b426985570e66 0x1a842c080cf05d6) (w 0x83a06ec5430a9e 0x20c06e84110896 0x44c09782d1001a 0x50424f849d0212))) (q (q (w 0xa44cb82a3005a 0x7ec2a787970a86 0xa604d85490426 0x17940e8830b0d41) (w 0x4e4076883d0cfe 0x45c0c98a3f05de 0x112c22384f313b6 0x155c215834b1532)) (q (w 0x251452c83ef09aa 0x2b4c208857d008e 0x7ec2a7879700e6 0x26c2a185490426) (w 0x74434440738052 0x20ac4ed867f0bca 0x11c2ab813901da 0x20e1c4838d05de)))) (q (q (q (w 0x376399827d14e1 0x7ec3cb83ed0105 0x1604291821309ea 0xa42a1854f0a92) (w 0x204c01041638136 0xaf417780fd082e 0x64e0038a2114b2 0xfc4076885f14e1)) (q (w 0x33c17780830272 0x12840b185570326 0x1a8427a81fb0f2e 0x171429184730426) (w 0x1cc2c0852105ea 0xa42a1854f0a92 0x126c17d40838136 0x160429080830262))) (q (q (w 0x150c2a7854900e6 0x251410740838052 0x16c53840cf871a 0x42406783f10aae) (w 0x1e1c21189d680b7 0x21642ab873313b6 0x16e084805b0856 0x16c25082db11e1)) (q (w 0x16042868083010a 0x1e5c2a780730d42 0x150c2a4821303f6 0xa601484f50136) (w 0x41a02dc8590ec5 0x4f409d82af035a 0x99426c8a9e80e7 0x17b43d882450ac2))))) (q (q (q (q (w 0x1a2c2a788290bd6 0x1a242a786a10a7a 0x72a041c1090232 0x1cc2c040858426) (w 0x6a425640738a8a 0x33c3b981b0819f 0x1bdc25b8a7e819f 0x157c3358793082a)) (q (w 0x1641c883f109aa 0x128427a80090542 0x6c350849f11e2 0x440678139020e) (w 0x7c1b14009855e 0x16609984b3020e 0x23c429282bb02f1 0x155c10340cf893e))) (q (q (w 0x207a098c49f09ea 0x1ec406e869b0aba 0x204c33e85570856 0x13d423982a50ae2) (w 0x8424f88f10942 0x128a06ec597082e 0x33c06e413388e6 0x105c350813109a6)) (q (w 0x240088139035a 0x1cc2a0800900b2 0x153c04182af010a 0xf5400883d30792) (w 0xf4c1a4809b0052 0x2604d854f0052 0xf4c3bf8029901a 0x249439a40598136)))) (q (q (q (w 0x20e033829280e7 0x22c2042c0cd0e75 0x732066c091048a 0x3e406640cf8fbe) (w 0x4c6424877081bb 0x37610181b301b9 0x270a09dc3f50b15 0x258a09ec02d0a22)) (q (w 0x58e1d983670fea 0x5e61b383b30881 0x64e4638a6f1135 0x1a5a0d4c9a714d1) (w 0x280435741b19216 0x1b6a0e5c6bb0d56 0x1af20e8c43b04ca 0x6c4469420384ca))) (q (q (w 0x29120d8c68f0d2e 0x1a82103c56f0cf6 0x83e348869512f6 0x1b2037c00700dd) (w 0x1c043406d800e 0x1a6034800c800f 0x32040c0810019 0x154006407d80fa)) (q (w 0x15614f80f0801b 0x62043c7c70ea5 0x156c3374019894e 0x9e61bc82c681e3) (w 0x6a20ceca1b0339 0x1f402241a98ab6 0xf2c2b4407d80ca 0x12a4378427d85ae)))))) (q (q (q (q (q (w 0x1e6406189768527 0x10e405684608187 0xabe13385708547 0x15c215dc2691119) (w 0xc642c2876d0502 0xc742af42c79356 0x19743d8840b02c6 0x11ac4f4416392c6)) (q (w 0x1e9c42782d70682 0xb6e1e78797001e 0xbae19f81810b51 0x2943cb853d0f3d) (w 0x111c1d1430b8792 0x1dfc16d431985ae 0x324037431d87a6 0x84408f81f30f06))) (q (q (w 0x10fc134857280df 0x7ce3ca897e8193 0xafa195c26505fd 0x1e543d1433f8652) (w 0x110c05b43418a7e 0xd26239852c816f 0x1fda061c3f90185 0x84402543599092)) (q (w 0x1524109830a8097 0x22e428b43638792 0xedc45a43978a56 0x146028866a8767) (w 0x22aa1f6c5570d19 0x1f2c45f440187fe 0xd7c19480c08817 0x9a42584329803a)))) (q (q (q (w 0x1ae227806a881b 0x229a20ac44d13fd 0x3d41f6441784d2 0x1a34072832287db) (w 0x23743b1442394d6 0x201221cc1b304ca 0x11a61e6843f8f2e 0x282c2a4851f0611)) (q (w 0x27a41d3844d089e 0x1b4a184c8f3079a 0x17943d889a711fe 0x276c41e867f0cfa) (w 0x6440c6822d0d1a 0x45c29e84d50272 0x246440287e30a26 0x1de417188b70856))) (q (q (w 0x28b412d89b914c6 0xa8415f801d003e 0x23cc02389450612 0x15e400883cd065a) (w 0xe3a08bc4690f52 0x1de450e8165129e 0x45c232841d0842 0x45e1e684690f52)) (q (w 0x1a720c6c11301f9 0x27cc2964191896a 0x148425142e3832e 0x1e2c16b82fb03e2) (w 0x13c000882483e3 0x16a4140821e8613 0x8bc1b2421f8192 0x1542608716889b))))) (q (q (q (q (w 0x2743f886ab01ea 0x119645185570d1a 0x154c45180090139 0xf41f684699146) (w 0xf341e488a3013a 0x100c26086b0807b 0x1d3c23487f108ca 0xf3c1e6855b007a)) (q (w 0xf3c1b5403d8792 0x18dc0d8436b879a 0x11961b4837d0f32 0x119438b84c10d55) (w 0x1136023844c88cb 0xc92234c8090e0d 0xd544dd86370f62 0xeb41e7836b08d2))) (q (q (w 0xdac158871686d7 0xf3401e846908ca 0xdae1d683c9079e 0x5d61b583cf02e9) (w 0x1a72198c3f30661 0xcfc1c7436b89ee 0x1ca4434870c867f 0x29cc31144658dfa)) (q (w 0x9c22c446991be 0x1074060446b8056 0x11344bb448986be 0x7c161444d92f6) (w 0xb0417c44a3835e 0x1eec2d987aa85f3 0x12c6454870c894f 0x28020e8c1d1145d)))) (q (q (q (w 0x254c33e44b38fde 0x283c4fd867c89ab 0x139635085570d1a 0x1ec426f84b90395) (w 0x7442b841cb8cfa 0x13940e581d18ade 0x271c16d84a70d42 0x13962aa86688397)) (q (w 0xd1a27bc6950876 0x19f43d884df1402 0x1a845148a1509ee 0xdac4e382db094e) (w 0x72c1b585530396 0x4d44ea41cb8d3a 0x1e2c065806c826b 0x236c46f406d90ce))) (q (q (w 0xf84301434787ca 0x1a7227ec47f09ef 0x83a288c7b10eca 0x154c3d8823b0ab6) (w 0x1f04170420f86f2 0x11e409789e30616 0x63c29481af0afa 0x186400f814f0642)) (q (w 0x13442a982a50586 0x874284843d1082 0xcd4489414f8ab6 0x214c34b87e70126) (w 0x24f42f18549075a 0x1fa4046831f036a 0x83c11d881f0c92 0x17cc1308aa30472))))))) (q (q (q (q (q (q (w 0x19fc31287b10ec6 0x24e33d86850b32 0x263c2c280e11265 0x8ec04981fb0ef6) (w 0x2a8c0da893d0bc6 0x1fa40468763063e 0x1ec432485f304c2 0x286c4c186988127)) (q (w 0x156c46281430126 0x2a8c09f8239029e 0x1d8c26985f304c2 0xaac28887b10c92) (w 0x24e288821d06c6 0x8741ce84fd10f1 0x24c2f181b5038a 0x144411c814f0fd2))) (q (q (w 0x17cc1308aa3027e 0x1ec4324876309a6 0x1ec43b182390aa6 0x11fc27b870e8127) (w 0x53c0498713006e 0x4fc2888239041e 0x19242698aa30fd2 0x1ec40da876304c2)) (q (w 0x8c03d40938be6 0x2161a58084827f 0x56a0a1c1591545 0x2cc55187e9027e) (w 0xdec024860300f6 0x158c4db85f3036a 0xfe43d8824d0476 0x16f42ec83090292)))) (q (q (q (w 0x191c2c785a50b96 0xc7c2f981b50496 0x8ec2b18095136e 0x178c11d81d30f62) (w 0x1ec44db82390986 0x92c2c7413f836a 0x158c4db831f0b7a 0xd402787b10476)) (q (w 0x158c04a813f06f6 0x6d411d81d30f62 0x2cc0a140358bc6 0x52401d807b0046) (w 0x172c2f981b5103e 0xc7c2d285d90b1e 0x26dc0b0823b0ac6 0x180c1f080350f62))) (q (q (w 0x1fa4070808d091e 0x17cc0da82611546 0x26dc11d8563006a 0xaa41c540238f62) (w 0xee1e58318806b 0x16203dc05504c5 0x281c32f40598aa6 0x139c2d2408d8042)) (q (w 0x2562b1855f0492 0x2541ff83fd0b49 0x4fe15c8388812b 0x1b9a0a1c89f1149) (w 0xefc3864149938a 0x25320a7ca470dfa 0x5e42b9839f03ce 0x18841ef805f0f26))))) (q (q (q (q (w 0x586239884682b7 0xafa0c7c0c70459 0xf4422b41d38652 0x74c1c441e7940e) (w 0x281c3aa8a0883a7 0x8ee25d870a841f 0x1b6a0d4c1a90abd 0x1b143568729024e)) (q (w 0x72615681c8824f 0x70446f84690c46 0x10ec1fc85650932 0x92615e832e8383) (w 0x200a113c2270e69 0x90c46a426389f6 0x137426d85848487 0xb8611c855e854b))) (q (q (w 0xb2184c097081d 0xc663fd8473128e 0x1c0435884c10e71 0x1bf42608724863f) (w 0x1a3c25b869c8643 0xcbe006838c8653 0x1c820ebc01f03ad 0x182c2d64335958a)) (q (w 0x10ac1f788c486c7 0xe7627880ba86f7 0x7920fbc1f70175 0x1f5c433878b0a1a) (w 0xcb4328842883cb 0x5d43e743bf8792 0x137c0d2818682eb 0xb541ad82fa830f)))) (q (q (q (w 0xbee21387cc85ab 0x219c16b845309e5 0x6560ca899086b7 0x208a01dc03b006d) (w 0x16a44d4435986b2 0x227c1cc43338666 0x154c04d439989ea 0x3241cf875a87bf)) (q (w 0xdfc04583e687c3 0x17dc33f861d07f6 0x7241bf43fb8cfa 0x18943cc867f107e) (w 0x72c21141c98c46 0x1e9a207c55707be 0x261c35044278b02 0x17431e85748853))) (q (q (w 0xf344f483a70856 0x11a62a886a088a7 0x123e35080a50d39 0x183224cc4c90e8d) (w 0x6d413084990862 0x1a342a6854f0d2a 0x11a43508429091e 0x15e441d88088933)) (q (w 0x126424784b70d82 0x235a214c6a10852 0xda247c68d0126 0x14434544998282) (w 0x702028c4030c92 0x66200cc6db0032 0x644d6867d08fe 0xf3c1b484030d32)))))) (q (q (q (q (q (w 0x1543cb8215075a 0x160434b869506f2 0x662ad86891076 0x1b6c33084df15a1) (w 0x6ec26a41998e4a 0x6641b3868b0cd2 0x15434441998806 0x5040918a270332)) (q (w 0x6401b85570d1a 0x1dba00cc3790d2e 0x64049867d0246 0x10bc24c86948333) (w 0x24c33e81990cd2 0x6434b83790d1a 0x6402886968333 0x660cc85570d2a))) (q (q (w 0x1602485e70009 0xc342d385890ce2 0xb04420823905c2 0x155c34a81c901ce) (w 0x49c4ec83af06ce 0x156c1bc840300aa 0x142c44049892e 0x19c418685a70b26)) (q (w 0x9641d7832509be 0x155c093869d0d2a 0x48c02481350396 0x1a5c2ad83790806) (w 0x50424b801905ce 0x662aa8238800b 0x19f4024c7b1037d 0x100c0df40518806)))) (q (q (q (w 0xccc23140e78d2e 0xe403c80150112 0x11fc3ad85af0b8e 0xf9c53e83390166) (w 0x15bc2b9839f07ca 0x19d43c985db0c76 0x1a3407386710cd6 0x10bc1b482e70806)) (q (w 0x14641bc80370d2a 0x277c34b8005101a 0x1401b8695085e 0x1634b840306f2) (w 0x10bc4ef80510d19 0x1544ea40398806 0x158c01b855714de 0xe434a405186f2))) (q (q (w 0x100c33e87b100a2 0x39e4d686d68167 0x11842b182830ae5 0x1e6430e86370ce2) (w 0x10bc07383bb10ea 0x682073c0b30806 0xe0c29c836d046a 0x245c507895b06fa)) (q (w 0x1a3405983bb0562 0x19c430e85570e66 0x19d431d866b0be2 0x14073869500a2) (w 0x1434786970806 0xdac42c82e0800b 0xc4045807880a3 0x1a743ea86988167))))) (q (q (q (q (w 0xdc34a842f0806 0x2174347869706f2 0x39e0028213109a 0x100c17085550869) (w 0xfb40d841278d2e 0x49c33a863b084e 0x1a5c201855b01ce 0x1a5c201887c81cf)) (q (w 0x155c2a9868d06d6 0x49e34b842f0d2a 0x1a5c201855300a1 0x156c42e812702ea) (w 0xa1a093c00501ce 0x1a54217884d064e 0x39c1088127006e 0x1434b83790806))) (q (q (w 0x97401f87b881cf 0x48c108857300de 0x39c1bc880d000a 0x9e42a983aa807f) (w 0x8bc1b2804706fe 0x18743d8855f0ac6 0x23dc01f867f0cfa 0x156c1bc84030396)) (q (w 0x2fc07380050d2e 0x163201fc005101a 0x34a037c55b0426 0xa5c0458031105a) (w 0xf941f38693062e 0x176c31d827905ee 0x19ac33a861d0f26 0x1a7410e87e50ce2)))) (q (q (q (w 0x103c211869504b2 0x16042a1808707b2 0x48c01f806f0ab6 0x1a5c201800501ce) (w 0xf7c07a403f86f2 0xdc2ab80550d1a 0x15ba037c03f06f2 0x161a043c42f0072)) (q (w 0x24c43ad81b9036e 0xf9426383050606 0x15542ed89dd0472 0x32434486490cd6) (w 0x125c0438039073e 0x1a341b4803f0a32 0x1bc34a842f13be 0x164201cc6970806))) (q (q (w 0x1a34324866b0aaa 0x1bc34a842f13be 0x1a2401c86970806 0x23d4018804c8073) (w 0x176c31d837f07ce 0x19c433586750c3a 0x30c33e403f86d2 0x1262018048810f)) (q (w 0x16b44bd85bb007d 0x18dc23089170506 0x15cc1cf80c90092 0x7142178403010e) (w 0x1a3401c82110fc2 0x1bc34a842f13be 0x1600286970806 0x117c3498351105d)))))))) (q (q (q (q (q (q (q (w 0x70a01cc379144e 0x203201fc1b304ca 0x14506800504fa 0x1be236869c8093) (w 0x1ba043c7970395 0x1a2a069c00509f6 0x10ec3f5880d10ba 0x19ac3c986950d26)) (q (w 0xfe4069869d0fca 0x12427d85570d2a 0x3943464049800a 0x1f14490896481a7) (w 0x14f4345826d0baa 0x116c3f184df04c2 0x24c33e85fd000a 0x12434680d30d3a))) (q (q (w 0xde400283d7010e 0xf7c35140e78ab6 0x7ec21d81870d2a 0x137c130854913c2) (w 0x29bc07386cf0d8a 0xf5c04380490d1a 0x39e2ad8379000a 0x14f44ed87a10d79)) (q (w 0x1a3449f87e304c2 0x124537897b0f62 0x1a542ad83d7010e 0x141bc80e70076) (w 0x1f8c2158668824f 0x1e4c40683d70ec2 0x21c537897b0cd6 0xec34a855b07ae)))) (q (q (q (w 0x124002837901ce 0x124346812701ca 0x2c201dc00509f6 0x1a24349868b04ca) (w 0xf3401f82ca8093 0x1a743f287b10076 0x21e01d86e5000a 0x1a542ab809b0845)) (q (w 0xf343bf808707f2 0x392043c00506f2 0x1a343448217137e 0x12434a85570136) (w 0x21e1bc8005010e 0x12404dc5530d29 0x1a2a058c543079a 0x1243d883cd007e))) (q (q (w 0xfe00286950eca 0x1a2c0f482910ecd 0x1ccc04985eb0cfa 0xdc2ab868d13b6) (w 0xde434e853d007e 0x15f4058403f8d12 0xfe0028087007e 0x201401f885d1019)) (q (w 0xec09040498076 0x142be899f010f 0x10201fc049007e 0xec01f80050afa) (w 0x1e643d8844c8083 0x65c1164049807e 0x10434e40b18e76 0x8e41b589ee81cb))))) (q (q (q (q (w 0x1042ab868d0aa6 0x187408282f681cf 0x9942b9867f020b 0xfe423281490876) (w 0x2a3c073869504b2 0x39401d855b06f2 0xbe01781ea81cb 0x21a073c4b312fd)) (q (w 0x137c073869507be 0xf7c402408786f2 0x2604024862281cf 0x12e43f186a88093) (w 0xec02483ad0762 0x12407386948093 0x21c12e81f500ba 0x844020803b06f2))) (q (q (w 0x10434e803f01ca 0x126020803b061e 0xec020843f007d 0x160028049079a) (w 0x15f425588fb0df5 0xee00287131166 0xec1e9877f1019 0x1f8c33e86688077)) (q (w 0x71410e80f50126 0x8e421c868a807f 0x15240fd830b0aaa 0xec2a185810fc6) (w 0x76c34540418ab6 0xfc34685550472 0x1f8c12280410246 0xfe00286910076)))) (q (q (q (w 0x2cc4b581b900f1 0x16b42e3837507ce 0x9a41cf824507c2 0x192433585db0ae6) (w 0x140c27f873e8083 0x6dc02781ce8093 0x179412280410002 0xf842dc86490ce2)) (q (w 0x21bc07c84948003 0x118c19982e90472 0x5406a817f10ae 0x16a42ee80010026) (w 0x914002894b0092 0x15bc2b98269073e 0x19d431d86710c82 0x1cc32486770b32))) (q (q (w 0x1a3419d86950aaa 0x15bc0e2803f01ea 0x1e4c15140018076 0x126331863b0cb6) (w 0x13e18083f707c9 0x20c42b58069074d 0x10203cc3cb05ae 0xf943ba808b0672)) (q (w 0x75429c81b707ce 0x1d6412280cf115a 0x155400440418c92 0x33e25d86d6810f) (w 0xe3415e80530041 0x32c28740538712 0x396284852c8197 0x39e116819702a1)))))) (q (q (q (q (q (w 0x48638d89570e31 0x5ec05580310f91 0x5741458129011e 0x73c1118a41051a) (w 0x17942f985990b3a 0x82433f867d0d0a 0x1f0a047c231036a 0x61405a80310116)) (q (w 0x17cc0e782231482 0x6d42ff85fd0bca 0x1ed419740ab8462 0x23cc2278a0a816b) (w 0x622093c8670f16 0xdcc30141298366 0x52609f832e826b 0x4ca029c13f00a5))) (q (q (w 0x135c2b7413385be 0x197432d87b10f26 0x4fc21b875a827f 0x54618b82b4827f) (w 0x171c3b581570fa1 0x55e13089930512 0x4d2017c033005d 0x4fa09ac75d0372)) (q (w 0x2443b5841704ce 0x196c2ca84dd0f26 0x14fc44d8409080e 0x246122820912ae) (w 0x9c209fc1ad02ed 0xf5440241758412 0x5de2a285430426 0x18ec41f82a90071)))) (q (q (q (w 0x19fc341861d0c4a 0xfcc1bc8a270aca 0x61600286908073 0x6662a881978d42) (w 0xc8a01cc0390d25 0x159433e87b10ec6 0x19f455086ce8343 0x5043a285650342)) (q (w 0xdac2ad8805094e 0x68611c885d0556 0x98c0cc8555138e 0x15540cc86950342) (w 0x6860cc83d30fc6 0x12c0bbc58102ed 0x12e0d0855b0332 0x6642ad81a102ed))) (q (q (w 0x6c612d80e682ef 0x66419683bf03ae 0xafc00f81b0836f 0x127c08f8081036e) (w 0x1ea43d681f10632 0x66442e800f0792 0x4cc01640819292 0x1eb413b827503de)) (q (w 0x126c28f41338332 0x204239850d130a 0x2060cc83c90266 0x22742b082450d91) (w 0x10407c86868267 0x1e4c19d868907ea 0x48c34b80418bb6 0x19ac0bb885d0102))))) (q (q (q (q (w 0x64025855b0266 0x662aa86950342 0x1b12025c9810d25 0x16e3908ac500b6) (w 0x1e4c2b7804100e5 0x7d410981330cd6 0x10609182390f72 0x27f405783ad0001)) (q (w 0x1a541fa856f00b6 0x16e1da86928003 0x8443e082e50096 0x19c402e86250002) (w 0x9741fa855f0082 0x1a542b7857300e6 0x4ca000c1230472 0x1ec444e82270686))) (q (q (w 0x8e434a80010cfa 0x1e4c44c86988003 0x1a541fa88170cd6 0x1f8c35b842f0d36) (w 0x6642aa80010792 0x60d080190d2a 0x11a200cc3210d59 0x11da000c5570002)) (q (w 0xd1423b404187a6 0xa74477404b869e 0xc6045803101c6 0x2622040c1850851) (w 0x136454489bd0bca 0x1c54000868b038a 0x68a045c1250aaa 0x22e04586c300c6)))) (q (q (q (w 0x1aac2ad808100f5 0xf3421c408b8116 0x6ac4d782590e22 0x1b0c0fe848109b2) (w 0x1a54000868b0116 0x11a42aa87150aae 0x2be00284688117 0x10c42d7408b8116)) (q (w 0x6cc34a869306de 0x8e409986710d12 0x434586a10d2a 0x155400485510aaa) (w 0x39c00f82be81c7 0xb413f81130e86 0xaac2aa8001095a 0xac058401f8116))) (q (q (w 0xb14413401f803e 0x2c601384ad0212 0xa8424e804b0c65 0x25140588a05003e) (w 0x14f4345838d0712 0xfc433f85ed07a6 0x8e42b0822f05c2 0x19f43d885510d42)) (q (w 0xaac1b5808703a2 0x407185550116 0x117c1aa868e803f 0x22c000840a8097) (w 0x2c61558116810f 0x7e00f8141010d 0x15bc33e88510d2d 0x48c14f836b0472))))))) (q (q (q (q (q (q (w 0x1a843cb83d30792 0x7c00486950aa2 0x2142004c5550116 0x10bc41e867d0472) (w 0x1a8400080630aaa 0x239c18f80a10aa2 0x2404580630b02 0x2c400fc5510d42)) (q (w 0xaac00480190116 0x1d1200cc08b003e 0x2421d8019063a 0x6600f808b0556) (w 0xa3c1a880d10081 0x17640a340418a36 0x69435a84cd012a 0x190c1b5821d0082))) (q (q (w 0x1a142cc86810c96 0x1441f8814901be 0xf4c2b0824704ca 0x19f43d880090ca6) (w 0x43458019107a 0x1554045801f0556 0xaac34e85510d42 0x63a020c08b003e)) (q (w 0xd2c256802d032a 0x8bc020846b010a 0x24350831d0ac2 0x20f433e87b107b6) (w 0x7c15580010032 0x20142aa85510116 0x7c004808b0556 0x154435082390142)))) (q (q (q (w 0x85c2a440198aaa 0x22c1e980190012 0x24402401f8002 0xc44de40418282) (w 0xf9c0d985af066e 0xc342f285db0646 0xfd41b786710cd6 0x1a7411b87450266)) (q (w 0x241bc80010d16 0x7c35081230032 0x155c34a808b0082 0x99406640318aa2) (w 0x1ac40d980f903fe 0x434583f50d92 0x1a8400f80190012 0x1ac2020c031014a))) (q (q (w 0x9944d686c901ba 0x7c00480010d16 0x1042af866b0f26 0x6401880a50d42) (w 0x8e423440098142 0x1b22004c5550012 0x1a2c21c89fd0276 0x2400083c90aaa)) (q (w 0x19c01d86a08033 0x14f400c80a0803f 0x8e41e480010f2e 0x7c2aa80670d42) (w 0x271a00cc0090332 0x28200fc0190012 0x1e0435b8031935e 0x6400480010d16))))) (q (q (q (q (w 0x7c05286a10472 0x2434c40198aaa 0xaac020c5d7003f 0x1a2c0188ad680a3) (w 0x155411c801f0002 0x10405286a100a2 0x21fc12286888063 0x1a2c132868f0b62)) (q (w 0x48c2aa82390002 0x6405286a100a2 0x7c25580310082 0x279404089e28003) (w 0x155c00c810d0962 0x1a8400080090e2a 0x29444b40198aaa 0x243898019003f))) (q (q (w 0x10a2000c0af0002 0x9840c340098076 0x1f040fd80d30d46 0x43468a6f14d6) (w 0x61c34340198852 0x6410887330852 0x10a434e82350002 0xf4c2a480010d1a)) (q (w 0x640fd87c08033 0x24c3444019900a 0x16434a897f0cfa 0x1a34004885d0e66) (w 0x1e5c00c84290002 0x1e5a018c3d30032 0x13d4229403b87a6 0x1a4c08b82d70fae)))) (q (q (q (w 0x1a2c39989db03f6 0x4004885d0a92 0x64018803b07a6 0x6ec3b486868013) (w 0x66000868d0d16 0x2041e9877f0011 0xc60008ae08013 0x1a5201dc0090d2d)) (q (w 0x19ec34640418a9e 0x18c35040518002 0xca2031c0a500b3 0x1ba033c29f10fe) (w 0x3da031c06700c6 0x42c308829b0466 0x1a1c4ac80db06a6 0x16641b388df0d3a))) (q (q (w 0x18742f686250c76 0x1a0c342869100c2 0x19ec0dd83590cfe 0x844513868b0e66) (w 0x434681fb042a 0x2401d84330726 0x72c2c0854680cf 0x19c1c9800900f6)) (q (w 0x153c02ac06300aa 0x12c082863880f7 0xf643cb87d307e6 0x1ec34a803b0866) (w 0xe4c0318009144e 0x29403385488103 0x7241cc803880cf 0xfcc21983930012)))))) (q (q (q (q (q (w 0x2451382590076 0x1ec34a839300c6 0x36c2fb83468073 0x15bc345805f0cfa) (w 0x20740ce81c91302 0xe41bb800f05e2 0x96401d843307e6 0x4346807b0d2a)) (q (w 0xb9c1c98009144e 0x1a44031808100ce 0x154052869d00c6 0x16043d486908073) (w 0x16435080050012 0x1f6a02ac0390d26 0xe4349405989ea 0x19e1f986908073))) (q (q (w 0x10bc341863b0096 0x1a3442e868b0ece 0x18c01d84050002 0x1a5401c80a505b6) (w 0xb6c40280550a9e 0x1a7401c8055014a 0xdaa01cc055014a 0x15401c80a50a9a)) (q (w 0x6622880188073 0x6202ac03910ed 0x6600087330ca6 0x1ec401d87910135) (w 0x2409180510cfa 0x434686a1046a 0x1462a680550f5a 0x4c434340558686)))) (q (q (q (w 0x1a5421786990cd2 0x1a2c0dd86530076 0x18e00087330d1a 0x21fc01c80550aa6) (w 0x48c00c405180a2 0x15340cb40198012 0x2a7405c405180a2 0x12c19840558e2e)) (q (w 0x19fc341861d0c76 0x43468055040e 0x1a542178009080a 0xec033803b006e) (w 0x18a025c0370d2a 0x1a4202ac3db0072 0x65a02ac05510fe 0x68a00fc87f003e))) (q (q (w 0xd0c3558197014a 0x1e8200fc055003e 0x1ccc00c81bb08f6 0x8e40fd82110d16) (w 0x21fc1ea86a10f82 0x4346809d0a9e 0x6602880390012 0x1435080a50bad)) (q (w 0x1a6400c8695003e 0xe440180198072 0x1560048122803f 0x16c187839b0d31) (w 0xec0148695050e 0x293c33f86250032 0xe4000801f00aa 0x8e44f0402980a2))))) (q (q (q (q (w 0x15401480a50d42 0xa602880010d1a 0xdc002847113bd 0x1e5c3e586a1007a) (w 0x24000868d014a 0xf6014801f0072 0xa4025c7ad0095 0xf401c8019042a)) (q (w 0x5cc34a4019803e 0x4346803713c6 0x294350803b0012 0x2400c8030803f) (w 0x1a24000848e8053 0xc600c80090246 0xc41e4803f0d11 0x1a8400c801f0052))) (q (q (w 0xc2c018401f814a 0x217400080a50d42 0x1a840028691003e 0x6400480f5014a) (w 0x1a62002c0010d1a 0x1a3a00fc02910ba 0x7c0148a1b095e 0x1a2200fc0050d3a)) (q (w 0x217401440318032 0x19ec1d086988073 0x96401881b5118a 0x43468039006e) (w 0x12a00fc01f0012 0x7c1098039000a 0x3d201cc0391006 0x7c01c83cf0fc6)))) (q (q (q (w 0x6400480010d1a 0x11fc1b489e6803f 0x10bc34c869109f2 0x276c01d80370d2a) (w 0x6434e801f0e66 0xde0a080050002 0xdc00280090105 0x24000868d01ea)) (q (w 0x1419440378032 0x43c0124005806e 0x97c3488a2706ce 0x18941ac805f00c2) (w 0x7f4118817d0cfe 0x963fb86850b32 0x20641b8848311c1 0x1664121802506f2))) (q (q (w 0x10cc3fb867d0d0a 0xa409280050012 0x73c01788270076 0x97c2f6801913b6) (w 0x8c42f2886b01e6 0x1a2c0fe80010d1a 0x143498031003e 0x158c2ef8694800b)) (q (w 0x206c300867b08ba 0x142ff86710cfe 0x434682310076 0x600f868b0062) (w 0x8e40994005919e 0x450c869e8013 0x120c24280f68033 0x962ca8926803f))))))))) (q (q (q (q (q (q (q (q (w 0x1412014c4a90d31 0xcfc197402f8002 0xc1c1f44031801a 0xe6000869e806f) (w 0x1c6201dc0010da1 0x43ab403d8002 0x12e0008726807f 0x15fa028c0010e11)) (q (w 0x43a440558002 0x17e00086b880b7 0x862031c0010435 0x432a40678002) (w 0x206000865680f7 0x284a041c0011381 0x453c40878002 0x24e00081828117))) (q (q (w 0x273204ac00112c1 0x4275409d8002 0x2be00084ec814b 0x170a058c0010771) (w 0x453040b98002 0x60008120819b 0x1a22068c3ef0d29 0x5c402d40d38412)) (q (w 0x37621284e281b7 0xb6206fc50d0ffd 0x233402540e38bf6 0x16e366805a81cf) (w 0x232027c369009d 0x224c01e408d87a2 0x7600e8488807b 0xfea07ac35b11f9)))) (q (q (q (w 0x80409440f786d2 0x7e29b801e81f3 0x1a52082c4110d29 0x112434a410b888e) (w 0x43e2258694821b 0x1a5208bc4190d29 0xf6c189407f80fe 0x48e1ed83108243)) (q (w 0x1152003c3db000d 0xf6c2ac412987b6 0x4ee1ed84588263 0xe3200fc535003d) (w 0xd5c22f4141878e 0x5c600e878c828f 0x1fc02180c503f1 0x10e098810f01a2))) (q (q (w 0x15ec1d3817102c9 0x1fe26280a3078a 0x2dc166893506c5 0xdbc1db8565073e) (w 0x3161fa809a8147 0xa9a0a2c1450455 0x89437641658572 0x12ac04141719562)) (q (w 0x83408880288107 0x7ec00c803902e7 0x5f625d868e82ef 0x60e12a82570119) (w 0x283a05ac0b50041 0x1e4c39987a300e6 0x1ce040853f0cb6 0x1c020c2c7330681))))) (q (q (q (q (w 0x2040c281878976 0x5dc2a881858082 0x7dc194418f8072 0x25fc38f4195831e) (w 0x25fc19a41978f46 0x14fc32d8793141e 0xa84033812d0942 0x83c0ef839103c6)) (q (w 0x1f3427784f100ae 0xe40bb83290176 0x2c42a887330082 0x29b20c7c195031e) (w 0x2fc49641958976 0x293a0ccc91b0952 0x66401c419d885e 0x65a0c7c54d031e))) (q (q (w 0x66629f865b0f26 0x45c2a880810e66 0x5dc01c818f083e 0x78c08180cc8343) (w 0x4040c68086819b 0x4420982dd001a 0x22241c2855100e6 0x63c20f81170342)) (q (w 0x332039c1770072 0x1cc066c1e30202 0x104a039c18f1112 0x8a448d418d8542) (w 0x63c444803900e6 0x64401c40738a9a 0xf4422b839d031f 0x1020d0c41f00e6)))) (q (q (q (w 0x1e4c2a88733032e 0xe449381a10cb6 0x20320d1c1a100f6 0x48a0d2c06f017e) (w 0x127a091c121056e 0x1c08f837b106a 0x3c0918165001a 0x1e4c02b80df017e)) (q (w 0x293c5328196800f 0x14fc32d8793000e 0xe40bb81a50082 0x15440d1807b00e6) (w 0xbe445240078342 0x1ec32d86210d26 0xe14114800f0a7e 0x1c08b8889070e))) (q (q (w 0x5dc0d0807b0346 0x2032003c0730072 0x7dc039841f024e 0x46c0a580ea81bf) (w 0x37c0358415005a 0xf1c20f81490202 0x1cc00380dd0042 0x3bc1d140df80ae)) (q (w 0x4e417982ef0a5a 0x6b409f80e90296 0x1b4043880d0f9a 0x841e381490202) (w 0x1cc003891f01ba 0xb5c419406d80ae 0x1cda074c34d101a 0x238a075c19d14a2)))))) (q (q (q (q (q (w 0x8a407480ef83ca 0xe40a4810100da 0x1c06e8021078e 0x772036c07300ae) (w 0x1cc40683c705ae 0x282c09483a881d3 0x54c167802b004e 0x14ac42a83c7001a)) (q (w 0x40c0d6813f072e 0x15442b388e303ca 0xe407482fb03ca 0x15c00380dd0042) (w 0x1b408b807301be 0x3bc1e38750804f 0x8a40368387001e 0x1c06e8021004e))) (q (q (w 0xe406f807300ae 0x107c1e8838c800f 0x4b42508028804f 0x10bc38f402b80ce) (w 0x1e6c036c5650ade 0x2a34471849d09ea 0xe440f182ed0056 0x1ec02081df071a)) (q (w 0x1c013803902ee 0x1c039814100e6 0x154444f80ea8057 0x1b434984f5114a) (w 0x14fc32d87930c42 0x9c01c817700f6 0xac08b8073000e 0xb4c063812881bf)))) (q (q (q (w 0x1a43c283a5008a 0xae40f180cd0202 0x222406f83c7071e 0x1c013802b022e) (w 0x19340cc400780e6 0x1e2a68006804f 0xa2c0cf88630a5d 0x196c33287930b32)) (q (w 0xd7c00e83ad124e 0x60c194857b09de 0x1e34117803902ee 0xae00382530e66) (w 0x94c01c81770309 0x1a4a022c02b000e 0x196c3c986970fb2 0x11406e807b0a7e))) (q (q (w 0x1e3401c81770056 0xae00382530e66 0x1a32022c97f0d25 0x14ca034c6930b6a) (w 0x2a0a039c28b033e 0x293c27a861f094a 0x10ec2b2805d0582 0x9843768981114a)) (q (w 0x166403986210f26 0xf1429f865b0cca 0x13bc1af801d075a 0xca42a6857b0082) (w 0x94c117803902ee 0xac003878d04aa 0x1c12b8255011a 0x196c3c980688057))))) (q (q (q (q (w 0x5dc02080698a7e 0x20400382530072 0x55c34640738056 0x2b40c0844501aa) (w 0xa342b985710f8a 0x17cc3c985990516 0x65432e865b0cca 0x14fc1c98315045e)) (q (w 0x5dc01c802b0102 0x1c129878d00e6 0x1e4c3d1818680e7 0x98434640ad8cb6) (w 0xe429f8253015a 0x1cc0bb802b0102 0x5dc0344073800e 0x37403d82530072))) (q (q (w 0xac003878d00e6 0x98437740078082 0x1e4c02280408057 0x1c29e853f0cb6) (w 0x74a022c0b10e66 0x107c1c4857b031a 0x11401c4069878a 0x116194855100d2)) (q (w 0x30423e809f0719 0x63c2bd806986c2 0x11620f804507a2 0x2aba039c2030b9d) (w 0x5c203dc6c50876 0x8c41308ab507c6 0x27e21d86ed1222 0x1ec04f81950ae5)))) (q (q (q (w 0x19742f985510a9a 0x1c29f865b0f26 0x2c400380d30082 0x9843068040815b) (w 0x12c34680b9036a 0x15442a680ad0076 0xf44034403b800e 0xec025c57b083e)) (q (w 0x45409c403b831e 0x2ec08385271236 0x11f4071807f0036 0x4400582a1136a) (w 0x13142bd81d3140a 0xe240c7804500d6 0x1c20f803b078a 0x20c293813880d3))) (q (q (w 0x12fc05d810700be 0x11f4028807f0036 0x1a400582a1136a 0x1c0e98a050022) (w 0x1ac262818f0af6 0xec1e28389008a 0x2e0c7804b083e 0x161a00dc7eb0dbd)) (q (w 0x10bc0c3403b860a 0x22842df81a6808b 0x290455981cf00ea 0x1b5c09281750462) (w 0xf0404e891b0d82 0x17cc2cc853f0d1a 0x1a142f285ed0b2a 0x1ccc334867f0cfa))))))) (q (q (q (q (q (q (w 0x34c022818713b6 0x1460be80388097 0xfaa02fc47f0269 0xfaa001c0030532) (w 0xee2fb86470076 0x28a034c8671319 0x24d4323800300be 0x324376842d06de)) (q (w 0x62c2b685f70cf6 0x1ec0cb806d0056 0x196c3c986210082 0xb9c326853f0cba) (w 0x2c069855100a2 0x25543654003800e 0x10bc034402b8952 0x1f5c149405f8856))) (q (q (w 0x17c2b7867b09ea 0x1442a880030082 0x24040ac40038016 0x1d42db85d30b06) (w 0x88c070807702f6 0x16745208ab3039e 0x1a340da82610462 0x1a142f285f30b32)) (q (w 0xde4001867f0cfa 0x1544020868901a6 0x882001c039000e 0x1d32003c44300c2) (w 0x1d82005c3690566 0x14616b89750bf6 0x14ea02fc1f312c5 0x1b6c3768369040a)))) (q (q (q (w 0xb041ee870d1222 0x18624f849d0212 0x13d42b880250cfd 0x119a012c14f00c2) (w 0x1c8437882050876 0x94030c4a90dc2 0x53c02085510e66 0x27c03940258006)) (q (w 0x4ac19e40698f26 0x127c294853109de 0x24c29f406b88de 0x15c4039c67f0b2a) (w 0x15ec035807589ea 0x1d40b7406b86c2 0x15ec403800300d6 0x182035c01906c2))) (q (q (w 0xc2a880410126 0x942a8873300d6 0x1a43344025831e 0x197432d85f30f26) (w 0xc049853f0082 0x15342a880250a7a 0x6242408a10804b 0xdd41f1814480c3)) (q (w 0x14040dd85ad0c06 0x1a62f987150dd6 0x1a41b489d30c05 0x1a429b806080d3) (w 0x283c33487c50192 0x197432d87930bd2 0x14fa030c205092e 0x14641028061015e))))) (q (q (q (q (w 0x104001827d019e 0x1d842d1805080c3 0x122c02d86f280d3 0x1840c7405b8902) (w 0x1862a88733004a 0x283c1b48a7b1549 0x197432d87931496 0x27e4346406b8e66)) (q (w 0xf429f8369075a 0x94001804100d6 0x18443785510e66 0x9603089d1040a) (w 0x9201ec1891421 0x25fa012c0390a9a 0xf82030c70d00e6 0x196c3c981790076))) (q (q (w 0x10ec4b181b90cba 0x99c1b486ad12ba 0xee04584bd0902 0x1384073820d00bd) (w 0x1ae0018041017e 0x2fc03582611195 0x182035c0250aa2 0xc375826101a6)) (q (w 0x29040c0892080c3 0x2acc14688610f8a 0x16bc2fe867d0bea 0x2ac4376823111c2) (w 0xda402f86c51222 0x88402e81f880e7 0x97413086ed0876 0x116c08c80d300e6)))) (q (q (q (w 0x98401d86be80bb 0x18402e88c700e6 0x1ac020855108b6 0x2fc48d403b804a) (w 0x176012803b00f2 0x196c3c980590ae1 0x2944a182610a7e 0x17403c891b01a6)) (q (w 0x9400185510076 0x9601c854d0052 0x289201dc1fb0221 0x12f40c386b10232) (w 0x1762a886ee80b3 0x10bc030c0250d2d 0x19ec02e406b8082 0x176012865b0f26))) (q (q (w 0x12f401f803b0d61 0x164012800300ba 0xc2a886ea8077 0xfe32d87930cf6) (w 0x1fac27a803b0dbd 0x9432d87930ade 0xef424381468077 0x18ec32e879907e6)) (q (w 0xec39a40598cc6 0x185401f804f00b2 0x146444c821f09fe 0x15bc32e85f7031e) (w 0x9432d8793073e 0xfcc25489dc8077 0xec38a873706d2 0x1ac0c785190006)))))) (q (q (q (q (q (w 0x1e4c02080250192 0x2cc105403b8cb6 0x18dc30e85f706fe 0xf8423085c70c72) (w 0x32433d84ff050a 0xfcc1b4856f0ae6 0x1342e08616807f 0x117c019830306ae)) (q (w 0x18ec1bf800b07ca 0x3dc30e85af0bee 0xfc33f867d0d06 0xef448a84bb0412) (w 0x1464240806107e6 0x1ac020869106d2 0xce01d8003031e 0x1cfc0fd811101b5))) (q (q (w 0x1cdc04584a9122a 0x9400186910066 0x1b62001c0390076 0xa012c711135a) (w 0x14e40de40038a9a 0xfcc02489dc8067 0x9400d83690952 0x9629f865b0f26)) (q (w 0x172430780b3006d 0x17dc30181bb0066 0xdf4156837f0016 0x56a005c3690f32) (w 0xce36186c50876 0xde36183670d89 0xb1a01dc3d105f9 0xc350403f82f2)))) (q (q (q (w 0x12611c87628083 0x14fc32e87b10082 0x252026c09301a6 0x1a22027c71b048a) (w 0x17c04d404d809a 0x26940bc81630eda 0x196c36986c30d8a 0x34c29f865d0f62)) (q (w 0xbfa02cc0030126 0x4f403281f504ba 0x10f44a382d1023e 0x165448d8509093a) (w 0x14fc23c804100c6 0x13402c809301a6 0x24bc345404d8072 0x1a24348869b0d26))) (q (q (w 0x196c019809a80b3 0xdc35e853f000e 0x14f404986c30d8a 0x7b2019c04d00b2) (w 0x1a2c0b18007003e 0x1884126824b0d26 0x197432d87b10bd2 0x14f404980410a7e)) (q (w 0xe43488033009a 0x7e001823a800f 0xce003807902f9 0x5f201bc10b0ec1) (w 0x1ec4500810b0ec2 0x10411c853f0cba 0x2324052404d8a7a 0x1360198007009a))))) (q (q (q (q (w 0x25c432e80c30135 0xcc29e80410d1e 0x1c0268955014a 0x13e001804e809b) (w 0x1aac02780690149 0x25542d54059897a 0x14f4344804d00b2 0x1e01c80070066)) (q (w 0x26a002c0030009 0x1b6a019c5090286 0x1c014404d8656 0xac36240078072) (w 0x1b244af823902be 0x1a5a015c0030da6 0x14fc32e87b112e6 0xbc003802b0082))) (q (q (w 0x314000402b800e 0x1c38886c3009e 0xbc001802b0e36 0x61a000c0d3000e) (w 0x19743d8801f12e6 0x454388390a7e 0x16aa003c0d3000e 0x64401c80070002)) (q (w 0xd8417140018072 0x9ac139803c800f 0x1e2c2fc8472803f 0xbe1b0803a8057) (w 0x32410f8281055d 0xdbc21d83e68077 0x5fc1ff80890786 0xf62ee86290b0a)))) (q (q (q (w 0x19b402380350929 0x55407d8241140e 0xf400a80d6806b 0xac028401582fe) (w 0xf441b082f5099e 0x2dc1cf85068057 0xdbc21d85650882 0x13201ec6210f26)) (q (w 0x8e423c84e50876 0x11e3d887930ec6 0x24642fd85f90749 0x1424420851310ca) (w 0xf14024804d8ad6 0x11e3d88001008e 0x1bd412285550ccd 0x15b44dd801a8093))) (q (q (w 0x6e036864d032e 0x6c0f285550095 0x11e4284852906a2 0x154099800909a6) (w 0x1e4c31d8049008e 0x198c2ca87b10046 0x41bc865d0cb6 0xc020890d0d12)) (q (w 0x6e2aa87328013 0x25fc50880f90db5 0x1e4c2f480c90036 0x6e449b401b892e) (w 0x10040e681d50b42 0x11e400d866b0bc2 0x136427484e70926 0x91400083790472)))))))) (q (q (q (q (q (q (w 0x11e0208689121a 0xec2e685dd0029 0x91433b85990bb6 0x1d8c33587930192) (w 0x1a6c23c801a802b 0x19042f28035002a 0x11c3b186710cd6 0x1a240008379048a)) (q (w 0x12ec020890d024a 0x116c004853f075a 0x19042f280348037 0x9143b180150ce2) (w 0xac02682390e0a 0x1a2400083790036 0x12ec020890d024a 0x116c004853f075a))) (q (q (w 0x3d432640158d3a 0x14fc00a80810037 0x542004c0010012 0x16842198607052a) (w 0x5604b831b0612 0x3cc24581c71265 0x14d424182cc8057 0x1614304802b092a)) (q (w 0x1ab43588015155a 0x18843c9863f097a 0x92c331863b0cb6 0x1ec42b0855f012e) (w 0x12ec326853f0cba 0xae0f2891a802b 0x1a9c55a83950cf5 0x1e4c25e80e700b6)))) (q (q (q (w 0x1584338866b0bca 0x26c050819314de 0xd6344800500e2 0xd601a80371235) (w 0x14038802b0029 0x1a2424b8379006a 0x1603780010012 0x5c0ae862f02ad)) (q (w 0xbac2ee81a70026 0x2acc206828d0302 0x218433d87c50156 0x294c0da8231011e) (w 0x49405080030df2 0x4e3448009000a 0xe24239886d0085 0x106c1e884790fb6))) (q (q (w 0x5608280030232 0x26c30c886d0711 0x41423b809901a2 0x134c31a8238802f) (w 0x43c08685b1005a 0x5439980170856 0x248200ac3d106c2 0x21844b287c50a02)) (q (w 0x1ba453687051446 0x19dc3c985990976 0xae11c85610cd6 0xaa01ac3c50099) (w 0x1a2453780150136 0x56050845b0002 0x244334847914a9 0x28432686ef1492))))) (q (q (q (q (w 0x197432d80230f26 0x8e0f2864d0a7e 0xae11c80811135 0x20429f859505fd) (w 0x29bc01584790e66 0x434480150046 0x1400480130142 0x12a434c84b50d3a)) (q (w 0x1600180548003 0x4c2004c0030701 0x401c40038006 0x16141fe855e8003) (w 0x34c0004013854a 0x9bc2b940018072 0x281c05a40158886 0x8e000810301fe))) (q (q (w 0xae00083d10291 0xecc2c282810d35 0x8f4556823f0066 0x1a3434b8693002a) (w 0x18843c9865d0f62 0x794326853f0cb6 0x2fc00040158052 0x19743d880f08067)) (q (w 0xa44aa80af0a7e 0x59c1614043802a 0x14ac29481af06ba 0x142423c8841128e) (w 0x1ec40d484d301e2 0x10c326853f0cba 0x11e0028029002a 0x22f2024ca490cd1)))) (q (q (q (w 0x3c4284852b033e 0x166439980050052 0x196c3c980490cca 0x19743d881a909a6) (w 0x54021864d0a7e 0x2b340724015808e 0x3403e8a07115e 0x10f40b0811f0056)) (q (w 0x41b083d105ea 0xac08787768087 0xf441b08105002e 0x11f406c813a808f) (w 0xf441b089990182 0x11dc042827a8093 0x47c3bb80bd0196 0x12e1e883610056))) (q (q (w 0x3c16a8003008d 0x10e01983d10086 0x128a023c3f909c1 0x157c26980e5000e) (w 0x21044a3809b008e 0x10c01983610a12 0xaec4d2803e800f 0x269c3c986eb0dda)) (q (w 0x14fc32e865b0f62 0x8e444d8881007f 0x19743d88079000e 0x5402180af0a7e) (w 0x16d438640078052 0x392021c3f90dd6 0x345038acd014e 0xbd428488650056)))))) (q (q (q (w 0x11e000836107a2 0x13e33e87b10335 0x32028c8650055 0x14b40b480a70996) (w 0x1445038103035a 0x8e40278a0f09ea 0xf4417a8007008e 0x4014801506c2)) (q (w 0xf4428588ae809f 0x5ac04340558002 0x15407281e702da 0xd2202ac00106c2) (w 0x21c19e810f02da 0x4040338017057a 0x142c0158389011a 0x41b083d1020a))) (w 0x1c02780550006 0x3c029002a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,180),(1,15704997979),(2,2105568),(3,72845639850082596117487672),(4,102266795696182),(5,69288159458370783303665336693821988894),(6,959373385405841557),(9,117279824591123832606392348),(10,72846045678452217727623224),(11,69823768117495882965450842),(12,1491001),(13,8523404685481822068825),(14,9445818456959042101453),(15,7748648025273129156071132108349490),(17,8302007727798141362332),(18,37222684203460367033906342855533330488),(19,8265105181868697305144),(20,1884281),(21,1013430876733251746),(23,8892344070555641086088),(24,7969952816527339593890),(25,15503646889),(26,72846451641951274676166825),(27,1040455223410761818),(28,120),(29,213880648065115),(30,124825723423320614929891415),(31,4340960597977777315054888736718904),(32,124),(33,115460311934526017845829723),(34,1008916275814719579),(35,72846451641951274541850793),(36,5192893613643958066425753058746459),(37,596756922703661779535351324855),(38,72846451641951274743292073),(40,71939609676263366441115817),(41,8117540287063193387170),(51,12416630952),(55,1966248),(64,15034024025),(69,15704850538),(70,1013427027637010588),(77,1925210),(80,1531994),(82,14228717657),(87,15503884377),(88,14362935385),(126,779215655409049736),(130,123709890928730),(133,123710025162842),(142,132506654728355),(144,1053955576127045723),(164,8117540287063193460898),(166,842268249215500451),(185,101167351668793),(190,1638521),(195,123158725075040),(200,1966201),(242,1085494518219448521),(262,11275280441),(284,15704498285),(292,71334740884036637108551881),(356,77380144857959665627627696),(362,8892371093803075444872),(368,208922913775708),(378,8523368656685273522371),(404,1966280),(542,132506923622566),(572,1085496718316200105),(624,116559507824724),(645,1013428677709832349),(693,1040455223477985475),(706,213310356422684),(725,116561655308372),(756,3383607),(765,123710025162926),(800,3449189),(806,123159664599129),(920,123156577591392),(921,12483739711),(969,3383679),(972,3416405),(984,3416445),(985,3121529),(994,25636233278),(1021,132506655056079),(1074,130857387237539),(1088,1053944575775555645),(1101,4612231013361833705528),(1165,13423149177),(1169,12544200351321898524740),(1171,206720400826456),(1181,132506654728361),(1184,210012828524599),(1185,109963646017594),(1188,130857387614403),(1194,1085496718316462281),(1206,14020480361403232649300),(1213,1711436583985127484),(1215,210012828524606),(1229,112162871140533),(1230,918837140670292132),(1280,1711436585126027349),(1283,123709890928812),(1305,918837140468826260),(1318,1711496513744511068),(1347,1008922878186299481),(1373,14020489368602487259222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441559 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1e4c01e80431575 0x197432d87b10136 0x130c4aa80af0a7e 0x1c0148519092e) (w 0x5401b803e8087 0x560148007015e 0x293400a83f912d9 0x226c32e88810f62)) (q (w 0x10c11c80af0a7e 0x1baa003c0070052 0x1ec41be8563046a 0x5629f865d0f32) (w 0x7a003c0070321 0x1bac36c801f8376 0x1b6a01bc029092e 0x4ac0f0401f803e))) (q (q (w 0x14164800d025e 0x1fec21e88651292 0x246c0008509006a 0x92002c029000e) (w 0x130c0038a87008a 0xa423c85190136 0x24246800a804b 0xfe44bd8a01002a)) (q (w 0x17a401b87c506d2 0x197432d87b10f26 0x9402683ad0a7e 0x1ccc3fd802d0152) (w 0x26c26184791276 0x246c00280290a32 0x7c3764005800e 0x125c3c985e912fe)))) (q (q (q (w 0x2c429f40098052 0x11e439980090cb6 0x146426180070052 0x1404d80071236) (w 0xafa002c0070652 0x42c1c4801706be 0xeb4040856b020a 0xa44a182351136)) (q (w 0x260028239000e 0x226c005c2351285 0x8e400380090162 0xe0028003000a) (w 0x8e43d8800b0ac1 0x1974052853e8013 0x1400380030012 0xe02080070652))) (q (q (w 0x1600181fb02e5 0xe00280190005 0x155400140058142 0x14fc3d982e0800f) (w 0x2e01d80128013 0x4e36f8265004d 0x5636c89410e19 0x200bc0ff0001)) (q (w 0x944000401f8202 0x9e1278000804b 0x2016c1df0001 0x764000403583c6) (w 0xfe02b8000806f 0x2021c99d0001 0x28cc00040459336 0x13e2858000809b))))) (q (q (q (q (w 0x2006c00d0001 0xc400040558292 0x53401f808c8003 0x149423a4031806a) (w 0x4e42fd8a070a46 0x44c432811d01fa 0x15ac02780010046 0xf43914001878a)) (q (w 0x13201dc7930076 0x1244500403d807e 0xc05083f91246 0x14fc32e87b10f32) (w 0x640238012809b 0x4a023c0290066 0xf401040138032 0x534024851d0492))) (q (q (w 0x5c089850d0242 0xd84015805105ea 0xcc023801307a2 0xfc4014800303ca) (w 0xcc014401387ea 0x91c01d85848043 0x64493889b0cb6 0x2c400382390042)) (q (w 0x4c00881870002 0x125c1ff83f507fa 0x600285190052 0x4da008c01b0051) (w 0x14401b81130a46 0x1074011838b00a6 0x9c01282bd003a 0x4e0148003008a)))) (q (q (q (w 0x15400b81130061 0x5e00980290006 0xd400681130299 0x5c2108a070046) (w 0x441b082f50026 0x640038009075a 0x401480030066 0x13400a400182fa)) (q (w 0x249c32d87930032 0x16aa008c029015e 0x640088955009a 0xa400080af08f2) (w 0x2c38a4011800a 0xffc12387b10f26 0x226c32e865b07f2 0x2bc00c89270012))) (q (q (w 0x4401982390052 0x6440148001000a 0x241fa87308003 0x410680070c9a) (w 0x120424a400b800a 0x19c407686410116 0xfc41c3855f006a 0xaa415e804b008a)) (q (w 0x2c1e8802f05aa 0x3c014800303ca 0x1c11c891b00de 0x7c04640118002) (w 0x10c016803f001a 0xbc17a82bd008a 0x79400583d106c2 0xa4001801100ce)))))) (q (w 0x448d806f001e 0x241fc80048007 0xc05784e1041a 0x1040008029000e) (w 0x72 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  intro h12 h32 h50 h52 h58 h59 h63 h64 h76 h114 h123 h125
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have good : Claims4 f s2441559 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1379,Z2340,Z3619⟩,⟨Z618,(R u32 Z1588 32),(R u57 (R u50 Z2493 50) 57),Z3884⟩,⟨Z876,Z1860,(R u63 Z2821 63),Z4105⟩,⟨(R u7 Z1120 7),(R Z2141 u58 58),(R (R Z3314 u96 96) u127 127),(R u7 Z1120 7)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1445,Z2368,Z3716⟩,⟨(R u70 Z674 70),(R u65 Z1670 65),(R (R (R Z2644 u113 113) u116 116) u123 123),(R (R Z4030 u12 12) u76 76)⟩,⟨Z942,(R u70 Z1935 70),Z2893,Z4126⟩,⟨(R u32 Z1174 32),Z2214,Z3375,(R u32 Z1174 32)⟩⟩,⟨⟨(R u65 Z399 65),(R u32 Z1492 32),(R u63 Z2399 63),Z3778⟩,⟨(R u71 Z721 71),Z1746,(R u52 Z2666 52),Z4051⟩,⟨Z1006,(R u71 Z1991 71),Z3097,Z4154⟩,⟨(R u57 Z1234 57),Z2240,Z3420,(R u57 Z1234 57)⟩⟩,⟨⟨Z493,(R u63 (R u32 Z1538 32) 63),(R Z2458 u64 64),Z3861⟩,⟨(R u1 Z798 1),(R Z1794 u67 67),(R u50 Z2766 50),Z4071⟩,⟨(R u6 Z1076 6),Z2054,(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z1076 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2283,Z3563,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1388 32),Z2345,Z3642⟩,⟨(R u6 Z635 6),(R u32 Z1601 32),(R u57 Z2505 57),(R (R Z4016 u12 12) u76 76)⟩,⟨Z898,(R Z1876 u5 5),Z2833,Z4110⟩,⟨(R u7 Z1129 7),(R (R Z2164 u105 105) u122 122),Z3320,(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1453 u61 61),Z2379,Z3725⟩,⟨Z686,Z1693,(R u52 (R u50 Z2649 50) 52),Z4036⟩,⟨(R u52 Z964 52),(R u70 Z1949 70),(R Z2906 u116 116),Z4130⟩,⟨Z1190,(R Z2221 u123 123),Z3382,Z1190⟩⟩,⟨⟨Z431,(R u32 Z1497 32),Z2410,Z3824⟩,⟨(R u71 Z729 71),Z1760,Z2713,Z4055⟩,⟨(R Z1027 u5 5),(R u71 Z2000 71),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4159⟩,⟨Z1275,Z2252,Z3445,Z1275⟩⟩,⟨⟨Z516,(R u63 (R u32 Z1544 32) 63),Z2467,Z3868⟩,⟨(R u65 Z830 65),Z1810,(R u50 Z2771 50),Z4078⟩,⟨(R u70 Z1093 70),(R u57 Z2070 57),(R u125 Z3193 125),(R u70 Z1093 70)⟩,⟨(R Z1344 u59 59),(R Z2301 u61 61),Z3572,(R Z1344 u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z1405,Z2356,Z3666⟩,⟨(R u6 Z648 6),(R (R u32 Z1613 32) u64 64),(R u52 (R u50 Z2553 50) 52),(R (R Z4021 u12 12) u76 76)⟩,⟨(R Z921 u3 3),(R Z1902 u69 69),Z2844,Z4115⟩,⟨(R u71 Z1144 71),(R (R Z2168 u105 105) u122 122),Z3328,(R u71 Z1144 71)⟩⟩,⟨⟨(R u1 Z373 1),(R u32 Z1482 32),Z2387,Z3756⟩,⟨(R u7 Z697 7),(R u50 Z1707 50),(R u52 Z2654 52),Z4040⟩,⟨Z985,(R u7 Z1962 7),(R Z2910 u116 116),Z4137⟩,⟨(R (R Z1213 u72 72) u96 96),Z2225,Z3388,(R (R Z1213 u72 72) u96 96)⟩⟩,⟨⟨(R (R Z447 u2 2) u12 12),Z1513,Z2419,Z3835⟩,⟨Z739,Z1775,(R Z2749 u113 113),Z4060⟩,⟨(R Z1053 u69 69),Z2011,(R u125 (R u121 Z3138 121) 125),Z4165⟩,⟨(R Z1293 u58 58),Z2260,Z3505,(R Z1293 u58 58)⟩⟩,⟨⟨(R (R Z524 u67 67) u76 76),(R u63 Z1552 63),Z2474,Z3876⟩,⟨(R u50 Z849 50),Z1834,Z2794,Z4084⟩,⟨(R u70 Z1100 70),(R u57 Z2078 57),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u70 Z1100 70)⟩,⟨Z1356,Z2329,Z3589,Z1356⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1426 u76 76) u96 96),Z2361,Z3707⟩,⟨(R u70 Z661 70),(R u1 Z1653 1),(R u52 Z2600 52),(R (R Z4026 u12 12) u76 76)⟩,⟨Z933,(R u6 Z1921 6),Z2859,Z4120⟩,⟨(R u71 Z1153 71),(R Z2191 u59 59),Z3339,(R u71 Z1153 71)⟩⟩,⟨⟨(R u1 Z385 1),Z1487,(R u63 Z2392 63),Z3760⟩,⟨(R u7 Z704 7),Z1721,(R u52 (R u50 Z2660 50) 52),Z4045⟩,⟨(R Z1000 u116 116),(R u7 Z1974 7),(R u57 Z2928 57),Z4143⟩,⟨(R u57 Z1226 57),Z2231,Z3413,(R u57 Z1226 57)⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),(R Z1531 u96 96),(R Z2434 u127 127),Z3854⟩,⟨Z769,Z1783,(R u50 Z2758 50),Z4066⟩,⟨(R u6 Z1063 6),Z2042,(R (R u125 Z3155 125) u127 127),(R u6 Z1063 6)⟩,⟨Z1307,(R Z2271 u76 76),Z3524,Z1307⟩⟩,⟨⟨(R Z601 u5 5),(R (R Z1582 u96 96) u127 127),Z2485,Z3880⟩,⟨(R u50 Z860 50),(R Z1849 u116 116),(R u63 Z2811 63),Z4088⟩,⟨Z1110,Z2117,Z3302,Z1110⟩,⟨(R (R Z1374 u89 89) u123 123),Z2335,Z3613,(R (R Z1374 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u32 Z1380 32),Z2341,Z3620⟩,⟨Z619,(R u32 Z1590 32),(R u57 (R u50 Z2496 50) 57),Z3885⟩,⟨Z882,Z1866,(R u63 Z2823 63),Z4107⟩,⟨(R u7 Z1124 7),(R Z2143 u58 58),Z3317,(R u7 Z1124 7)⟩⟩,⟨⟨(R u7 Z295 7),(R Z1450 u61 61),Z2371,Z3718⟩,⟨(R u70 Z676 70),(R u65 Z1673 65),(R (R Z2645 u116 116) u123 123),Z4032⟩,⟨(R Z945 u67 67),(R u70 Z1938 70),Z2894,Z4127⟩,⟨Z1176,(R (R Z2217 u105 105) u123 123),Z3376,Z1176⟩⟩,⟨⟨(R u65 Z405 65),(R u32 Z1493 32),(R u63 Z2401 63),Z3803⟩,⟨(R u71 Z723 71),Z1748,Z2700,Z4052⟩,⟨Z1019,(R u71 Z1993 71),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4155⟩,⟨(R u57 Z1235 57),(R Z2245 u12 12),Z3425,(R u57 Z1235 57)⟩⟩,⟨⟨(R (R Z496 u3 3) u12 12),(R u32 Z1540 32),(R Z2459 u64 64),Z3863⟩,⟨(R u1 Z802 1),(R Z1795 u67 67),Z2767,Z4072⟩,⟨(R u6 Z1077 6),(R Z2059 u72 72),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z1077 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2289,Z3564,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1390,Z2346,Z3645⟩,⟨(R u6 Z638 6),(R (R u32 Z1609 32) u64 64),(R u52 (R u50 Z2545 50) 52),(R (R Z4017 u12 12) u76 76)⟩,⟨Z900,Z1883,Z2836,Z4111⟩,⟨(R u7 Z1130 7),(R Z2165 u105 105),Z3321,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1454 u61 61),Z2382,Z3733⟩,⟨(R u7 Z688 7),Z1695,(R u52 (R u50 Z2650 50) 52),Z4037⟩,⟨Z978,(R u70 Z1950 70),(R Z2907 u116 116),Z4132⟩,⟨Z1196,(R (R Z2222 u105 105) u123 123),Z3384,Z1196⟩⟩,⟨⟨Z440,Z1499,Z2412,Z3829⟩,⟨(R u71 Z730 71),Z1763,(R Z2721 u61 61),Z4057⟩,⟨Z1031,(R u71 Z2002 71),(R (R Z3103 u116 116) u123 123),Z4160⟩,⟨Z1277,Z2254,Z3446,Z1277⟩⟩,⟨⟨Z519,(R u63 Z1547 63),Z2469,Z3873⟩,⟨(R (R Z840 u89 89) u113 113),Z1826,Z2782,Z4079⟩,⟨(R u70 Z1095 70),(R u57 Z2072 57),(R Z3210 u122 122),(R u70 Z1095 70)⟩,⟨(R Z1345 u59 59),(R Z2302 u61 61),Z3574,(R Z1345 u59 59)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1410,Z2357,Z3670⟩,⟨(R u6 Z650 6),Z1640,(R u52 (R u50 Z2554 50) 52),(R (R Z4022 u12 12) u76 76)⟩,⟨Z928,(R Z1904 u69 69),Z2845,Z4117⟩,⟨(R u71 Z1146 71),Z2170,Z3331,(R u71 Z1146 71)⟩⟩,⟨⟨(R u1 Z376 1),(R u32 Z1483 32),(R u63 Z2388 63),Z3757⟩,⟨(R u7 Z700 7),(R u50 Z1710 50),(R u52 Z2657 52),Z4042⟩,⟨Z988,(R u7 Z1967 7),(R Z2911 u116 116),Z4138⟩,⟨(R u57 Z1220 57),Z2226,Z3390,(R u57 Z1220 57)⟩⟩,⟨⟨Z454,Z1514,Z2421,Z3837⟩,⟨(R u32 Z749 32),Z1777,Z2753,Z4061⟩,⟨(R Z1056 u69 69),Z2025,(R u125 (R u121 Z3148 121) 125),(R Z1056 u69 69)⟩,⟨(R Z1294 u58 58),Z2261,Z3517,(R Z1294 u58 58)⟩⟩,⟨⟨Z580,(R u63 Z1553 63),Z2479,Z3877⟩,⟨(R u50 Z854 50),Z1838,(R Z2804 u114 114),Z4085⟩,⟨(R u70 Z1102 70),(R u57 Z2080 57),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u70 Z1102 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2330,Z3591,(R (R Z1370 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z1427 u76 76) u96 96),Z2362,Z3708⟩,⟨(R u70 Z664 70),(R u1 Z1656 1),Z2639,(R (R Z4027 u12 12) u76 76)⟩,⟨Z935,(R u6 Z1923 6),(R Z2883 u64 64),Z4121⟩,⟨(R u71 Z1155 71),(R Z2193 u59 59),Z3341,(R u71 Z1155 71)⟩⟩,⟨⟨(R u1 Z386 1),Z1488,(R u63 Z2394 63),Z3762⟩,⟨(R u71 Z714 71),Z1724,(R u52 (R u50 Z2661 50) 52),Z4046⟩,⟨(R Z1001 u116 116),(R u7 Z1976 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4144⟩,⟨(R u57 Z1229 57),Z2234,Z3415,(R u57 Z1229 57)⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),(R Z1533 u96 96),Z2435,Z3858⟩,⟨(R (R (R Z786 u72 72) u76 76) u96 96),Z1784,Z2761,Z4067⟩,⟨(R u6 Z1067 6),Z2043,Z3158,(R u6 Z1067 6)⟩,⟨Z1309,Z2276,Z3531,Z1309⟩⟩,⟨⟨(R Z602 u5 5),(R (R Z1583 u96 96) u127 127),Z2486,Z3881⟩,⟨(R u50 Z863 50),(R Z1850 u116 116),(R u63 Z2815 63),Z4102⟩,⟨(R u7 Z1113 7),Z2124,Z3304,(R u7 Z1113 7)⟩,⟨Z1375,Z2336,Z3614,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u32 Z1382 32),Z2342,Z3623⟩,⟨(R Z627 u69 69),(R u32 Z1593 32),(R u57 (R u50 Z2497 50) 57),Z3886⟩,⟨(R (R Z894 u66 66) u114 114),Z1869,(R u63 Z2824 63),Z4108⟩,⟨(R u7 Z1126 7),Z2156,Z3318,(R u7 Z1126 7)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1451 u61 61),Z2372,Z3719⟩,⟨(R u70 Z677 70),(R u65 Z1679 65),(R (R Z2646 u113 113) u123 123),Z4033⟩,⟨Z951,(R u70 Z1944 70),Z2895,Z4128⟩,⟨(R u32 Z1181 32),(R (R Z2219 u105 105) u123 123),Z3378,(R u32 Z1181 32)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u32 Z1494 32),Z2404,Z3806⟩,⟨(R u71 Z726 71),Z1754,Z2707,Z4053⟩,⟨Z1022,(R u71 Z1994 71),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4156⟩,⟨Z1269,Z2250,Z3441,Z1269⟩⟩,⟨⟨Z512,(R u63 (R u32 Z1541 32) 63),Z2464,Z3864⟩,⟨(R u1 Z811 1),(R Z1798 u67 67),Z2768,Z4073⟩,⟨Z1079,(R Z2061 u72 72),(R (R Z3184 u58 58) u64 64),Z1079⟩,⟨Z1322,(R Z2297 u61 61),Z3566,Z1322⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u32 Z1393 32),Z2348,Z3651⟩,⟨(R u6 Z642 6),(R (R u32 Z1610 32) u64 64),(R u50 Z2547 50),(R (R Z4018 u12 12) u76 76)⟩,⟨Z907,(R Z1900 u69 69),Z2838,Z4113⟩,⟨(R u71 Z1139 71),(R (R Z2166 u105 105) u122 122),Z3323,(R u71 Z1139 71)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1475 u89 89),Z2383,Z3735⟩,⟨(R u7 Z694 7),(R u50 Z1701 50),(R u52 (R u50 Z2651 50) 52),Z4038⟩,⟨Z979,(R u70 Z1951 70),(R Z2908 u116 116),Z4135⟩,⟨Z1202,Z2223,Z3385,Z1202⟩⟩,⟨⟨(R (R Z442 u2 2) u12 12),Z1500,Z2413,Z3830⟩,⟨(R u71 Z732 71),(R Z1769 u3 3),(R Z2722 u61 61),Z4058⟩,⟨Z1035,(R u71 Z2003 71),(R u125 (R u121 Z3136 121) 125),Z4162⟩,⟨(R Z1291 u58 58),Z2255,Z3469,(R Z1291 u58 58)⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),(R u63 Z1549 63),Z2472,Z3874⟩,⟨Z845,Z1827,Z2783,Z4080⟩,⟨(R u70 Z1097 70),(R u57 Z2074 57),(R u63 Z3231 63),(R u70 Z1097 70)⟩,⟨(R Z1346 u59 59),(R u125 Z2305 125),Z3575,(R Z1346 u59 59)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1416,Z2359,Z3689⟩,⟨(R u6 Z651 6),(R u1 Z1644 1),(R (R u50 Z2566 50) u58 58),(R (R Z4023 u12 12) u76 76)⟩,⟨Z929,Z1905,(R Z2856 u127 127),Z4118⟩,⟨(R u71 Z1148 71),Z2171,Z3333,(R u71 Z1148 71)⟩⟩,⟨⟨(R u1 Z377 1),(R u32 Z1485 32),Z2389,Z3758⟩,⟨(R u7 Z701 7),(R Z1715 u2 2),(R u52 (R u50 Z2658 50) 52),Z4043⟩,⟨Z994,(R u7 Z1968 7),(R u57 Z2926 57),Z4141⟩,⟨(R u57 Z1223 57),Z2228,Z3405,(R u57 Z1223 57)⟩⟩,⟨⟨Z457,Z1525,(R Z2432 u127 127),Z3840⟩,⟨(R u32 Z755 32),Z1778,(R u50 Z2754 50),Z4063⟩,⟨Z1057,Z2028,(R u125 (R u121 Z3149 121) 125),Z1057⟩,⟨(R Z1295 u58 58),Z2263,Z3519,(R Z1295 u58 58)⟩⟩,⟨⟨Z590,Z1571,Z2482,Z3878⟩,⟨Z856,(R Z1846 u116 116),Z2806,Z4086⟩,⟨(R u70 Z1103 70),(R u57 Z2081 57),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u70 Z1103 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2332,Z3593,(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1428,Z2366,Z3710⟩,⟨(R u70 Z667 70),(R u1 Z1659 1),(R (R (R Z2641 u113 113) u116 116) u123 123),(R (R Z4028 u12 12) u76 76)⟩,⟨Z937,(R u6 Z1924 6),Z2887,Z4123⟩,⟨(R u71 Z1156 71),(R Z2194 u59 59),Z3372,(R u71 Z1156 71)⟩⟩,⟨⟨Z391,Z1490,(R u63 Z2396 63),Z3763⟩,⟨(R u71 Z717 71),Z1730,(R u52 (R u50 Z2662 50) 52),Z4048⟩,⟨(R Z1002 u116 116),(R u7 Z1977 7),Z3052,Z4145⟩,⟨(R u57 Z1231 57),Z2235,Z3417,(R u57 Z1231 57)⟩⟩,⟨⟨Z474,Z1534,Z2439,Z3859⟩,⟨(R (R (R Z791 u72 72) u76 76) u96 96),Z1786,Z2762,Z4068⟩,⟨(R u6 Z1069 6),Z2049,Z3178,(R u6 Z1069 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2278,Z3545,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z607,(R (R Z1584 u96 96) u127 127),Z2487,Z3882⟩,⟨Z872,(R Z1851 u116 116),(R u63 Z2817 63),Z4103⟩,⟨(R u7 Z1116 7),(R Z2138 u58 58),Z3307,(R u7 Z1116 7)⟩,⟨(R u32 Z1376 32),Z2337,Z3615,(R u32 Z1376 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u32 Z1386 32),Z2343,Z3635⟩,⟨(R Z631 u69 69),(R u32 Z1599 32),(R u57 Z2499 57),(R (R Z4015 u12 12) u76 76)⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1875 u5 5),Z2829,Z4109⟩,⟨(R u7 Z1127 7),Z2161,Z3319,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1452 u61 61),Z2374,Z3724⟩,⟨(R u70 Z679 70),(R (R Z1687 u105 105) u113 113),(R u52 (R u50 Z2648 50) 52),Z4034⟩,⟨Z952,(R u70 Z1947 70),Z2901,Z4129⟩,⟨(R Z1186 u8 8),(R (R Z2220 u105 105) u123 123),Z3380,(R Z1186 u8 8)⟩⟩,⟨⟨Z421,(R u32 Z1496 32),Z2409,Z3823⟩,⟨(R u71 Z727 71),Z1757,Z2712,Z4054⟩,⟨(R Z1025 u5 5),(R u71 Z1997 71),(R (R Z3101 u122 122) u123 123),Z4158⟩,⟨Z1274,Z2251,Z3443,Z1274⟩⟩,⟨⟨Z513,(R u63 (R u32 Z1543 32) 63),Z2466,Z3866⟩,⟨(R u65 Z821 65),Z1799,(R u50 Z2770 50),Z4075⟩,⟨(R u70 Z1086 70),(R u57 Z2067 57),(R u125 Z3187 125),(R u70 Z1086 70)⟩,⟨Z1334,(R Z2299 u61 61),Z3570,Z1334⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z1403,Z2351,Z3665⟩,⟨(R u6 Z644 6),(R (R u32 Z1612 32) u64 64),(R u50 Z2548 50),(R (R Z4020 u12 12) u76 76)⟩,⟨Z916,(R Z1901 u69 69),Z2839,Z4114⟩,⟨(R u71 Z1142 71),(R (R Z2167 u105 105) u122 122),Z3327,(R u71 Z1142 71)⟩⟩,⟨⟨(R u1 Z370 1),Z1481,(R u63 Z2385 63),Z3746⟩,⟨(R u7 Z695 7),Z1704,(R u52 Z2653 52),Z4039⟩,⟨Z982,Z1952,Z2909,Z4136⟩,⟨(R (R Z1210 u72 72) u96 96),Z2224,Z3386,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨(R (R Z443 u2 2) u12 12),Z1512,Z2415,Z3833⟩,⟨Z735,Z1774,(R Z2725 u61 61),Z4059⟩,⟨(R Z1051 u69 69),(R u71 Z2004 71),(R u125 (R u121 Z3137 121) 125),Z4163⟩,⟨(R Z1292 u58 58),Z2257,Z3500,(R Z1292 u58 58)⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),(R u63 Z1550 63),Z2473,Z3875⟩,⟨Z847,Z1829,Z2793,Z4082⟩,⟨(R u70 Z1099 70),(R u57 Z2076 57),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u70 Z1099 70)⟩,⟨Z1353,(R Z2324 u105 105),Z3579,Z1353⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z1422 u76 76) u96 96),Z2360,Z3696⟩,⟨(R u6 Z653 6),(R u1 Z1647 1),Z2594,(R (R Z4024 u12 12) u76 76)⟩,⟨Z931,(R u6 Z1918 6),(R Z2858 u127 127),Z4119⟩,⟨(R u71 Z1152 71),Z2183,Z3337,(R u71 Z1152 71)⟩⟩,⟨⟨(R u1 Z379 1),Z1486,(R u63 Z2390 63),Z3759⟩,⟨(R u7 Z703 7),Z1720,(R u52 (R u50 Z2659 50) 52),Z4044⟩,⟨(R Z999 u116 116),(R u7 Z1971 7),(R u57 Z2927 57),Z4142⟩,⟨(R u57 Z1225 57),Z2229,Z3412,(R u57 Z1225 57)⟩⟩,⟨⟨Z466,Z1526,(R Z2433 u127 127),Z3841⟩,⟨(R (R Z761 u8 8) u12 12),Z1780,Z2755,Z4065⟩,⟨(R u6 Z1060 6),(R Z2034 u8 8),(R u125 (R u121 Z3150 121) 125),(R u6 Z1060 6)⟩,⟨Z1306,Z2266,Z3522,Z1306⟩⟩,⟨⟨Z599,Z1572,Z2483,Z3879⟩,⟨(R u50 Z858 50),(R Z1848 u116 116),(R u63 Z2808 63),Z4087⟩,⟨Z1105,(R u57 Z2083 57),Z3301,Z1105⟩,⟨(R (R Z1372 u89 89) u123 123),Z2334,Z3596,(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1434,Z2367,Z3713⟩,⟨(R u70 Z670 70),Z1661,(R (R (R Z2642 u113 113) u116 116) u123 123),(R (R Z4029 u12 12) u76 76)⟩,⟨Z939,(R u6 Z1925 6),Z2888,Z4124⟩,⟨Z1163,Z2203,Z3373,Z1163⟩⟩,⟨⟨(R u65 Z396 65),Z1491,(R u63 Z2398 63),Z3776⟩,⟨(R u71 Z720 71),(R (R Z1742 u66 66) u114 114),(R u52 (R u50 Z2663 50) 52),Z4049⟩,⟨Z1004,(R u7 Z1978 7),(R (R (R Z3075 u58 58) u59 59) u64 64),Z4153⟩,⟨(R u57 Z1232 57),Z2237,Z3418,(R u57 Z1232 57)⟩⟩,⟨⟨Z490,(R u32 Z1535 32),(R Z2456 u64 64),Z3860⟩,⟨Z792,Z1789,(R u50 Z2764 50),Z4069⟩,⟨(R u6 Z1073 6),Z2051,(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z1073 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z2280,Z3550,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z610,(R (R Z1585 u96 96) u127 127),(R u57 (R u50 Z2490 50) 57),Z3883⟩,⟨Z873,Z1852,(R u63 Z2820 63),Z4104⟩,⟨(R u7 Z1118 7),(R Z2140 u58 58),(R (R Z3313 u96 96) u127 127),(R u7 Z1118 7)⟩,⟨Z1377,Z2339,Z3616,Z1377⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
