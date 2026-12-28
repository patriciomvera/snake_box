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
private def s2474192 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (lf 32438747504683) (lf 936859236700815496) (lf 7449927779)) (node (node (lf 1695889) (lf 12214255621) (lf 1695889) (lf 1695889)) (lf 3691421747) (lf 132506252353741) (lf 7584211047)) (node (node (lf 12416360585) (lf 13422362641) (lf 12416360585) (lf 12416360585)) (lf 1116994424628740264) (lf 136904298930391) (lf 25636356158)) (node (node (lf 6509830173) (lf 136351925076026) (lf 6509830173) (lf 6509830173)) (lf 4228325409) (lf 6510338139) (lf 3244331))) (node (node (node (lf 73733) (lf 3506533) (lf 73733) (lf 73733)) (lf 4094042157) (lf 5167996997) (lf 6912811049)) (node (node (lf 1712273) (lf 15704342533) (lf 1712273) (lf 1712273)) (lf 11363464596172608782372) (lf 51132995625029) (lf 1080995317913600174)) (node (node (lf 10404368998033204142098) (lf 16643981329) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094124077) (lf 1794139) (lf 3260675)) (node (node (lf 1351717) (lf 131955623329876) (lf 1351717) (lf 1351717)) (lf 13624713411) (lf 123710025162911) (lf 3424567))) (node (node (node (lf 13490266249) (lf 3408249) (lf 13490266249) (lf 13490266249)) (lf 3288719399) (lf 15906480325) (lf 61030076801099)) (node (node (lf 46732801187861) (lf 12214255623) (lf 46732801187861) (lf 46732801187861)) (lf 11437260579666835849238) (lf 1761367) (lf 2039929)) (node (node (lf 6241361941) (lf 138549740404776) (lf 6241361941) (lf 6241361941)) (lf 103916399665325) (lf 68725987057755) (lf 3162383)) (node (node (lf 30239724216359) (lf 126458870415456) (lf 30239724216359) (lf 30239724216359)) (lf 1630279) (lf 12986944727638820388896) (lf 3424579))) (node (node (node (lf 1417373) (lf 3408255) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 13893198023) (lf 8389533805)) (node (node (lf 10256777031044682629126) (lf 15704342535) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 66524279136297) (lf 53332287348821) (lf 2072701)) (node (node (lf 4228112411) (lf 117659958689846) (lf 4228112411) (lf 4228112411)) (lf 516143) (lf 139103322218715) (lf 3162395)) (node (lf 8486285992611741450374) (lf 127008023109831) (lf 811075) (lf 3211601)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (lf 58827831861283) (lf 1663051) (lf 15973802182)) (node (node (lf 1433759) (lf 13422362629) (lf 1433759) (lf 1433759)) (lf 3959873587) (lf 5839167571) (lf 61030076833871)) (node (node (lf 828750302433935496) (lf 14362001425) (lf 828750302433935496) (lf 828750302433935496)) (lf 33539064422427) (lf 16711885015) (lf 141304224751841)) (node (node (lf 1008894837821505680) (lf 119860189937736) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1441185969646010400) (lf 6510338127) (lf 3178801))) (node (node (node (lf 1122437) (lf 3211631) (lf 1122437) (lf 1122437)) (lf 90673421238059478307651620) (lf 7315529805) (lf 991305)) (node (node (lf 3422724115) (lf 16643981317) (lf 3422724115) (lf 3422724115)) (lf 11363464596172608667668) (lf 12544200349672429731908) (lf 141303419347121)) (node (node (lf 120409073868947) (lf 98967321215016) (lf 120409073868947) (lf 120409073868947)) (lf 33539064504349) (lf 52232909905947) (lf 3416479)) (node (node (lf 3020234789) (lf 123159664394326) (lf 3020234789) (lf 3020234789)) (lf 4899512387) (lf 1008928926440472734) (lf 3359035))) (node (node (node (lf 630801) (lf 3506553) (lf 630801) (lf 630801)) (lf 4228243499) (lf 5436465223) (lf 13355938164705535475754)) (node (node (lf 14295408787) (lf 13422362631) (lf 14295408787) (lf 14295408787)) (lf 105015642742935) (lf 12617996333166656897094) (lf 17181909176)) (node (node (lf 12684894365) (lf 116560312827956) (lf 12684894365) (lf 12684894365)) (lf 139100905971885) (lf 51133398294557) (lf 3293455)) (node (node (lf 88859811084653856798556166) (lf 138553498501216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630687899719) (lf 123709890961617) (lf 3342661))) (node (node (node (lf 253969) (lf 3539327) (lf 253969) (lf 253969)) (lf 7583703087) (lf 16040845519) (lf 68727060930605)) (node (node (lf 14429642899) (lf 16643981319) (lf 14429642899) (lf 14429642899)) (lf 8120639529) (lf 66526963769431) (lf 208915598639164)) (node (node (lf 10805829787) (lf 128655075131446) (lf 10805829787) (lf 10805829787)) (lf 4228341791) (lf 139103322218709) (lf 3178785)) (node (lf 3288670247) (lf 1646665) (lf 7181459523) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (lf 837765199746654370) (lf 58829979607107) (lf 130857387475110)) (node (node (lf 1187857) (lf 14362001413) (lf 1187857) (lf 1187857)) (lf 3959840787) (lf 6107619411) (lf 7449927727)) (node (node (lf 972878685320429704) (lf 15033171985) (lf 972878685320429704) (lf 972878685320429704)) (lf 11584834534455804051482) (lf 136903762026697) (lf 141304157634784)) (node (node (lf 6644080675) (lf 131954818023496) (lf 6644080675) (lf 6644080675)) (lf 1597507) (lf 6376087583) (lf 3375413))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 100344827939109294114947140) (lf 8121098281)) (node (node (lf 5570224147) (lf 139271) (lf 5570224147) (lf 5570224147)) (lf 103366241058964) (lf 12544200349672429617172) (lf 1085498367919390896)) (node (node (lf 2214830107) (lf 116559507521576) (lf 2214830107) (lf 2214830107)) (lf 4094074925) (lf 12765570287955624935450) (lf 3547567)) (node (node (lf 95119098552483) (lf 136353804124246) (lf 95119098552483) (lf 95119098552483)) (lf 5704851525) (lf 53332690051153) (lf 3277117))) (node (node (node (lf 630829) (lf 3375485) (lf 630829) (lf 630829)) (lf 7449600047) (lf 6375989323) (lf 1941613)) (node (node (lf 14295474325) (lf 14362001415) (lf 14295474325) (lf 14295474325)) (lf 855785096552431766) (lf 12617996332616565440534) (lf 140754200232120)) (node (node (lf 14832607389) (lf 126455917625396) (lf 14832607389) (lf 14832607389)) (lf 1135011022027194524) (lf 68725987057749) (lf 3227925)) (node (node (lf 127004935774371) (lf 138553901154406) (lf 127004935774371) (lf 127004935774371)) (lf 98531217821735768226848774) (lf 9445746397716005191888) (lf 3457353))) (node (node (node (lf 385031) (lf 139269) (lf 385031) (lf 385031)) (lf 7583703081) (lf 62128917192781) (lf 132507057873101)) (node (node (lf 118208171532435) (lf 11274616849) (lf 118208171532435) (lf 118208171532435)) (lf 136901614297269) (lf 66526426865737) (lf 17249050845)) (node (node (lf 12819095707) (lf 109963645616186) (lf 12819095707) (lf 12819095707)) (lf 105015911309471) (lf 139103053717709) (lf 3309861)) (node (lf 92919941079177) (lf 5436416071) (lf 7315677221) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 981897982156300482) (lf 843817)) (node (node (lf 663569) (lf 15033171973) (lf 663569) (lf 663569)) (lf 31339638579221) (lf 6107586579) (lf 132507192058063)) (node (node (lf 50031738724379) (lf 15704342545) (lf 50031738724379) (lf 50031738724379)) (lf 12819341499) (lf 15101272265) (lf 3195139)) (node (node (lf 87650737709102135901454371) (lf 119860995244116) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 6644359235) (lf 123710025195735) (lf 3506485))) (node (node (node (lf 1122439) (lf 3506547) (lf 1122439) (lf 1122439)) (lf 15906218149) (lf 14027432133) (lf 61030211084363)) (node (node (lf 10403094675) (lf 11274616839) (lf 10403094675) (lf 10403094675)) (lf 34638307680279) (lf 120960776315028) (lf 811091)) (node (node (lf 2214830101) (lf 126455112319016) (lf 2214830101) (lf 2214830101)) (lf 8389107741) (lf 999920078253801626) (lf 3244301)) (node (node (lf 774711505958748292) (lf 128657491050586) (lf 774711505958748292) (lf 774711505958748292)) (lf 117111747289283) (lf 12986944728738600517712) (lf 3440961))) (node (node (node (lf 1679505) (lf 3506557) (lf 1679505) (lf 1679505)) (lf 11745452199) (lf 7449862223) (lf 7315742797)) (node (node (lf 1237015) (lf 15033171975) (lf 1237015) (lf 1237015)) (lf 31339772813353) (lf 118761685827734) (lf 1925339)) (node (node (lf 2214846487) (lf 138550545711156) (lf 2214846487) (lf 2214846487)) (lf 516155) (lf 68725718556749) (lf 3162391)) (node (node (lf 127005338427555) (lf 136355548954736) (lf 127005338427555) (lf 127005338427555)) (lf 118211393167559) (lf 9445746397715736690848) (lf 3342667))) (node (node (node (lf 647215) (lf 11274616837) (lf 647215) (lf 647215)) (lf 132503030849705) (lf 123709085573321) (lf 1080994218401956012)) (node (node (lf 12416376981) (lf 12214255633) (lf 12416376981) (lf 12416376981)) (lf 12416622761) (lf 119311441764553) (lf 1153060608667254972)) (node (node (lf 14966841503) (lf 123157785346106) (lf 14966841503) (lf 14966841503)) (lf 105015575691422) (lf 9298154428528259072156) (lf 3408169)) (node (lf 828755251310133384) (lf 110514274869385) (lf 565285) (lf 3178841))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 286725) (lf 286725)) (lf 58827026571307) (lf 972888033719779464) (lf 7449927751)) (node (node (lf 1302663) (lf 12214902838) (lf 1302663) (lf 1302663)) (lf 3959857203) (lf 132506252353737) (lf 7584211023)) (node (node (lf 14564139157) (lf 13422960712) (lf 14564139157) (lf 14564139157)) (lf 1531963) (lf 15101272279) (lf 210014103650366)) (node (node (lf 10625756950164884652048) (lf 138550948364346) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 4094107681) (lf 53332690034719) (lf 3260715))) (node (node (node (lf 172037) (lf 3359083) (lf 172037) (lf 172037)) (lf 7315267629) (lf 6241755211) (lf 991345)) (node (node (lf 1204243) (lf 15704563818) (lf 1204243) (lf 1204243)) (lf 11363464596172608782356) (lf 51132995624981) (lf 1076488969238724782)) (node (node (lf 87421711769747) (lf 16644186232) (lf 87421711769747) (lf 87421711769747)) (lf 4094124061) (lf 52233044189211) (lf 3293443)) (node (node (lf 29139809902627) (lf 136353669906516) (lf 29139809902627) (lf 29139809902627)) (lf 13624729795) (lf 122610245099727) (lf 3506487))) (node (node (node (lf 7379454313395251101828) (lf 3424633) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228259887) (lf 15906611405) (lf 61030076801067)) (node (node (lf 10182836931262867980292) (lf 12214919222) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11437260579116744491030) (lf 52232775721043) (lf 8120901689)) (node (node (lf 6241624093) (lf 100067638165556) (lf 6241624093) (lf 6241624093)) (lf 103916399665309) (lf 53332555816989) (lf 3211535)) (node (node (lf 56628540153895) (lf 128657893703776) (lf 56628540153895) (lf 56628540153895)) (lf 43435608825923) (lf 123710025212113) (lf 3490115))) (node (node (node (lf 1679517) (lf 3441023) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 16040714443) (lf 7584194637)) (node (node (lf 10256777044238822162438) (lf 15704580202) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 3825639465) (lf 48934106603593) (lf 68726792364093)) (node (node (lf 6375596059) (lf 119858981978166) (lf 6375596059) (lf 6375596059)) (lf 516127) (lf 123709890977949) (lf 3195163)) (node (lf 8486322024707295297670) (lf 7896134315035445444742) (lf 811043) (lf 3342673)))) (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994520702001000833058) (lf 43435877294147) (lf 15973802150)) (node (node (lf 1695903) (lf 13422862408) (lf 1695903) (lf 1695903)) (lf 3691405347) (lf 6107603027) (lf 7449960527)) (node (node (lf 972865490509791368) (lf 14362484822) (lf 972865490509791368) (lf 972865490509791368)) (lf 34638576115739) (lf 123709622493385) (lf 141304224686305)) (node (node (lf 1335331) (lf 123158724870216) (lf 1335331) (lf 1335331)) (lf 1441185969645944864) (lf 6510338079) (lf 3211569))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (lf 11879686315) (lf 6241755205) (lf 991273)) (node (node (lf 5570207763) (lf 16644087928) (lf 5570207763) (lf 5570207763)) (lf 103366442524836) (lf 12544200349672429731860) (lf 141303419117745)) (node (node (lf 837756402579759250) (lf 100066832859176) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860085) (lf 50033349713947) (lf 3449251)) (node (node (lf 3557105701) (lf 126458199326806) (lf 3557105701) (lf 3557105701)) (lf 46734412128323) (lf 1004422578034032798) (lf 3391803))) (node (node (node (lf 237573) (lf 3539321) (lf 237573) (lf 237573)) (lf 7449468971) (lf 6376005711) (lf 13355929156955920744490)) (node (node (lf 99516339626131) (lf 13422878792) (lf 99516339626131) (lf 99516339626131)) (lf 104465954168998) (lf 12617996333166656897046) (lf 140754200232120)) (node (node (lf 14832378013) (lf 117659824472116) (lf 14832378013) (lf 14832378013)) (lf 139100905971869) (lf 68725718605901) (lf 3326223)) (node (node (lf 88859811120685952352403462) (lf 128658296356966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 56630687883331) (lf 141302345474265) (lf 3162439))) (node (node (node (lf 385041) (lf 57349) (lf 385041) (lf 385041)) (lf 3288703017) (lf 8781650092566125297862) (lf 8389501005)) (node (node (lf 12282224791) (lf 16644104312) (lf 12282224791) (lf 12282224791)) (lf 11511308765289750364200) (lf 66526426882121) (lf 1711436585126035516)) (node (node (lf 10805829783) (lf 131953610063926) (lf 10805829783) (lf 10805829783)) (lf 4228309039) (lf 123709890928797) (lf 3211553)) (node (lf 3288670245) (lf 44535120453701) (lf 893027) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (lf 1053937981860438178) (lf 12175256455500821782594) (lf 925799)) (node (node (lf 139273) (lf 14362386518) (lf 139273) (lf 139273)) (lf 1482805) (lf 5839151171) (lf 110620845065368920025317422)) (node (node (lf 972878685320413320) (lf 15033573472) (lf 972878685320413320) (lf 972878685320413320)) (lf 11584834534455803985946) (lf 14564368585) (lf 141304157569248)) (node (node (lf 2886000675) (lf 136352864600136) (lf 2886000675) (lf 2886000675)) (lf 4765294659) (lf 6376054863) (lf 3391797))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (lf 12685025453) (lf 14027432139) (lf 7583899689)) (node (node (lf 3422773267) (lf 1187847) (lf 3422773267) (lf 3422773267)) (lf 846777897163456660) (lf 121510330671253) (lf 9445818464107209818288)) (node (node (lf 1946378261) (lf 117659019165736) (lf 1946378261) (lf 1946378261)) (lf 4094074909) (lf 12765561280206010400794) (lf 3383707)) (node (node (lf 99517145063587) (lf 138552827412566) (lf 99517145063587) (lf 99517145063587)) (lf 5704884293) (lf 53332690051105) (lf 3350935))) (node (node (node (lf 9887797121271134814212) (lf 3391869) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702695) (lf 7449731147) (lf 7584194667)) (node (node (lf 14295670933) (lf 14362402902) (lf 14295670933) (lf 14295670933)) (lf 104465886920854) (lf 122609976533143) (lf 2072811)) (node (node (lf 8117414157133615939732) (lf 128654940913716) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 53332555767837) (lf 3277077)) (node (node (lf 100617059377319) (lf 131957099724906) (lf 100617059377319) (lf 100617059377319)) (lf 113812943986883) (lf 8302034753247350751392) (lf 3162443))) (node (node (node (lf 647175) (lf 1187845) (lf 647175) (lf 647175)) (lf 91882494582086001678942224) (lf 62128917192777) (lf 132507057873069)) (node (node (lf 118209782145171) (lf 11275477032) (lf 118209782145171) (lf 118209782145171)) (lf 12416639145) (lf 66526963769417) (lf 16980484317)) (node (node (lf 14966579355) (lf 116560715481146) (lf 14966579355) (lf 14966579355)) (lf 105015844192430) (lf 139103053717661) (lf 3162407)) (node (lf 101716705222823) (lf 5436416069) (lf 6644342821) (lf 3408215)))) (node (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (lf 4094009387) (lf 1053955576194228418) (lf 8121098343)) (node (node (lf 1187977) (lf 15033475168) (lf 1187977) (lf 1187977)) (lf 33538661834789) (lf 1744981) (lf 132507192058031)) (node (node (lf 50031738740763) (lf 15704662122) (lf 50031738740763) (lf 50031738740763)) (lf 855787295844155546) (lf 16711950553) (lf 3219847)) (node (node (lf 11208532131) (lf 123159530176596) (lf 11208532131) (lf 11208532131)) (lf 6644392003) (lf 123710025195727) (lf 3522869))) (node (node (node (lf 1237127) (lf 3539315) (lf 1237127) (lf 1237127)) (lf 15906349229) (lf 14832771277) (lf 61030211084331)) (node (node (lf 84672462880915) (lf 11275395112) (lf 84672462880915) (lf 84672462880915)) (lf 11437260579666835947558) (lf 118761551593620) (lf 811059)) (node (node (lf 4093911069) (lf 128654135607336) (lf 4093911069) (lf 4093911069)) (lf 68723570810925) (lf 1810525) (lf 3260685)) (node (node (lf 810742502000967812) (lf 131956025983066) (lf 810742502000967812) (lf 810742502000967812)) (lf 117111747322053) (lf 12986944728738600517664) (lf 3522881))) (node (node (node (lf 1286277) (lf 3539325) (lf 1286277) (lf 1286277)) (lf 16040452267) (lf 100949364644900102929465414) (lf 7315742765)) (node (node (lf 47832446984211) (lf 15033491552) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136309) (lf 999917878962077846) (lf 1925307)) (node (node (lf 4228128799) (lf 102266795671606) (lf 4228128799) (lf 4228128799)) (lf 4228309039) (lf 68725718556701) (lf 3211543)) (node (node (lf 127005875298467) (lf 138554572243056) (lf 127005875298467) (lf 127005875298467)) (lf 127007486189767) (lf 9445746396616225063072) (lf 3391821))) (node (node (node (lf 9961593105864873607174) (lf 11275378728) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833321) (lf 132505178595529) (lf 1135037413930401964)) (node (node (lf 14563860629) (lf 12215001142) (lf 14563860629) (lf 14563860629)) (lf 136901614280873) (lf 136903762043093) (lf 7449862207)) (node (node (lf 8191210140627843104918) (lf 126456320278586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228358201) (lf 9298167940976408625308) (lf 3457321)) (node (lf 828759099802173576) (lf 114912455614601) (lf 7315431461) (lf 3359067))))) (node (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (lf 58827831877675) (lf 972891882211819656) (lf 7449927719)) (node (node (lf 1433735) (lf 12482723845) (lf 1433735) (lf 1433735)) (lf 3557187619) (lf 8265082710607389065360) (lf 7584210991)) (node (node (lf 12416458889) (lf 14227767313) (lf 12416458889) (lf 12416458889)) (lf 33539064487979) (lf 136903762043081) (lf 210014103650366)) (node (node (lf 15100813471) (lf 116561655005256) (lf 15100813471) (lf 15100813471)) (lf 4094042145) (lf 6510338135) (lf 3309867))) (node (node (node (lf 303109) (lf 3391851) (lf 303109) (lf 303109)) (lf 7315234853) (lf 7315497035) (lf 925769)) (node (node (lf 1543675923) (lf 16107044869) (lf 1543675923) (lf 1543675923)) (lf 11363446580124630417428) (lf 51133264076821) (lf 1974385)) (node (node (lf 102815008776339) (lf 16912449553) (lf 102815008776339) (lf 102815008776339)) (lf 8389107771) (lf 51133398278171) (lf 3326211)) (node (node (lf 3557072931) (lf 138552693194836) (lf 3557072931) (lf 3557072931)) (lf 1613893) (lf 122610245099679) (lf 3522871))) (node (node (node (lf 237585) (lf 3449251) (lf 237585) (lf 237585)) (lf 7449485359) (lf 1695823) (lf 61030076604459)) (node (node (lf 10182981046450943836164) (lf 12482723847) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 105015777091751) (lf 52232775720983) (lf 206716306915384)) (node (node (lf 10537361557) (lf 102266661453876) (lf 10537361557) (lf 10537361557)) (lf 139100906021045) (lf 51133398294605) (lf 3244303)) (node (node (lf 56628540137507) (lf 131956428636256) (lf 56628540137507) (lf 56628540137507)) (lf 47833655337027) (lf 141302345490653) (lf 3178821))) (node (node (node (lf 1679533) (lf 3473791) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 14966972615) (lf 7584194605)) (node (node (lf 10671546515) (lf 16107044871) (lf 10671546515) (lf 10671546515)) (lf 8120639541) (lf 66526426882133) (lf 208915598770268)) (node (node (lf 4228112407) (lf 123157516910646) (lf 4228112407) (lf 4228112407)) (lf 4228341815) (lf 139103053766869) (lf 3244315)) (node (lf 1384489) (lf 8486430125394151096454) (lf 7181492323) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (lf 10994736874783114616866) (lf 58829979623499) (lf 15503769766)) (node (node (lf 1695919) (lf 14227767301) (lf 1695919) (lf 1695919)) (lf 3691405331) (lf 5704933443) (lf 7449960495)) (node (node (lf 972878685320429716) (lf 14630469649) (lf 972878685320429716) (lf 972878685320429716)) (lf 32439015923739) (lf 136904298930389) (lf 141303956250849)) (node (node (lf 2617548835) (lf 126457259802696) (lf 2617548835) (lf 2617548835)) (lf 1441185969377509408) (lf 6376087639) (lf 3260721))) (node (node (node (lf 1351813) (lf 3309935) (lf 1351813) (lf 1351813)) (lf 11611234469) (lf 7315497029) (lf 598057)) (node (node (lf 1812127763) (lf 16912449541) (lf 1812127763) (lf 1812127763)) (lf 103366442524820) (lf 12544182333624451366932) (lf 1153054011731837136)) (node (node (lf 981886983952629915) (lf 102265856147496) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860077) (lf 12765570287955625001034) (lf 3482023)) (node (node (lf 3557138469) (lf 128657222615126) (lf 3557138469) (lf 3557138469)) (lf 5704818755) (lf 1843297) (lf 3440955))) (node (node (node (lf 368669) (lf 3187075) (lf 368669) (lf 368669)) (lf 4228243495) (lf 7449747535) (lf 13355938164155175485482)) (node (node (lf 117110136283283) (lf 14227767303) (lf 117110136283283) (lf 117110136283283)) (lf 104465954168982) (lf 12617969311018801217558) (lf 16711876792)) (node (node (lf 12684861589) (lf 119858847760436) (lf 12684861589) (lf 12684861589)) (lf 851282596235411612) (lf 68725718605853) (lf 3178773)) (node (node (lf 96218610196643) (lf 131956831289446) (lf 96218610196643) (lf 96218610196643)) (lf 56630687948871) (lf 141302345474209) (lf 3227975))) (node (node (node (lf 647185) (lf 1105925) (lf 647185) (lf 647185)) (lf 62125695672361) (lf 1712209) (lf 8389500973)) (node (node (lf 14429708439) (lf 16912449543) (lf 14429708439) (lf 14429708439)) (lf 101717107974313) (lf 53332287332425) (lf 1711436585126035516)) (node (node (lf 12819112095) (lf 136351656640566) (lf 12819112095) (lf 12819112095)) (lf 4228309023) (lf 139103322218701) (lf 3277089)) (node (lf 89462576903014139050622984) (lf 48933166964805) (lf 811045) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 12175328513094859710530) (lf 991335)) (node (node (lf 270353) (lf 14630469637) (lf 270353) (lf 270353)) (lf 33538930286643) (lf 5839151123) (lf 132507192090855)) (node (node (lf 1269787) (lf 15435874321) (lf 1269787) (lf 1269787)) (lf 11584825526706189451290) (lf 16711885013) (lf 3162371)) (node (node (lf 3422904355) (lf 138551887888456) (lf 3422904355) (lf 3422904355)) (lf 5033730115) (lf 6376054815) (lf 3424565))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (lf 15906250925) (lf 13758980293) (lf 8120770601)) (node (node (lf 5570256915) (lf 1105937) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 120960776315076) (lf 1153054011731607728)) (node (node (lf 4093878299) (lf 119858042454056) (lf 4093878299) (lf 4093878299)) (lf 8389107765) (lf 12765570287405265141786) (lf 3178765)) (node (node (lf 99517413499043) (lf 123159932829786) (lf 99517413499043) (lf 99517413499043)) (lf 97926090784102505085681668) (lf 53332690018337) (lf 3375425))) (node (node (node (lf 1286289) (lf 3416479) (lf 1286289) (lf 1286289)) (lf 12819243183) (lf 6375989319) (lf 68727060930667)) (node (node (lf 117110136348821) (lf 14630469639) (lf 117110136348821) (lf 117110136348821)) (lf 1515577) (lf 122060287959238) (lf 2072795)) (node (node (lf 1302559) (lf 131953475846196) (lf 1302559) (lf 1302559)) (lf 4228341815) (lf 68725987057741) (lf 3293461)) (node (node (lf 127005338443943) (lf 136355146301546) (lf 127005338443943) (lf 127005338443943)) (lf 118210990497987) (lf 9445746397716005191840) (lf 3195211))) (node (node (node (lf 385055) (lf 1089553) (lf 385055) (lf 385055)) (lf 97318524526761) (lf 101553901283135817486237712) (lf 139104396091597)) (node (node (lf 118209782210711) (lf 12080021521) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297257) (lf 12691792317210438565960) (lf 16980353213)) (node (node (lf 12819095703) (lf 117660227125306) (lf 12819095703) (lf 12819095703)) (lf 105015844192414) (lf 8265136760400524181660) (lf 3227943)) (node (lf 828759099802173604) (lf 99135164195684672269221896) (lf 892997) (lf 3424599)))) (node (node (node (node (lf 873787397950718084) (lf 3424613) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234859) (lf 1679437) (lf 8121016393)) (node (node (lf 1319057) (lf 15435874309) (lf 1319057) (lf 1319057)) (lf 33538661834773) (lf 51133264076883) (lf 131407411994831)) (node (node (lf 50031738707987) (lf 16107044881) (lf 50031738707987) (lf 50031738707987)) (lf 1548349) (lf 16711885001) (lf 3227907)) (node (node (lf 11476983971) (lf 126458065109076) (lf 11476983971) (lf 11476983971)) (lf 97322144410151951708749891) (lf 123710025195679) (lf 3359031))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 15906513101) (lf 59930565173291)) (node (node (lf 1220629) (lf 12080021511) (lf 1220629) (lf 1220629)) (lf 11437260579666835947542) (lf 120960574849172) (lf 679987)) (node (node (lf 6241394717) (lf 131952670539816) (lf 6241394717) (lf 6241394717)) (lf 68723570810909) (lf 53332555817045) (lf 3293453)) (node (node (lf 1368103) (lf 136354072559706) (lf 1368103) (lf 1368103)) (lf 918844288368394372) (lf 12986944728738600452128) (lf 3547567))) (node (node (node (lf 1417349) (lf 3359103) (lf 1417349) (lf 1417349)) (lf 12819226791) (lf 14027448519) (lf 68726792478797)) (node (node (lf 47832447049751) (lf 15435874311) (lf 47832447049751) (lf 47832447049751)) (lf 3825655849) (lf 122060220711062) (lf 1794235)) (node (node (lf 6375612447) (lf 109963377180726) (lf 6375612447) (lf 6375612447)) (lf 4228309023) (lf 105180088500219139439820828) (lf 3227927)) (node (node (lf 127005875364007) (lf 138555109113976) (lf 127005875364007) (lf 127005875364007)) (lf 127008023060679) (lf 843875) (lf 3457359))) (node (node (node (lf 1302673) (lf 12080021509) (lf 1302673) (lf 1302673)) (lf 797232803100295312) (lf 132506252353743) (lf 1957999)) (node (node (lf 14564139159) (lf 12482723857) (lf 14564139159) (lf 14564139159)) (lf 16711622837) (lf 14564384981) (lf 25636487262)) (node (node (lf 1318945) (lf 128655343566906) (lf 1318945) (lf 1318945)) (lf 4228358193) (lf 1826911) (lf 3162411)) (node (lf 828759099802157192) (lf 972891882211819716) (lf 1603340847549022244) (lf 3391835))))) (node (node (node (node (node (lf 286739) (lf 3162463) (lf 286739) (lf 286739)) (lf 58827831894059) (lf 972891882211803272) (lf 131407143297191)) (node (node (lf 1695879) (lf 12483338298) (lf 1695879) (lf 1695879)) (lf 3557187603) (lf 8855446076609906966672) (lf 7449960551)) (node (node (lf 14564139169) (lf 14228267092) (lf 14564139169) (lf 14564139169)) (lf 33539064487963) (lf 14564384969) (lf 141304224751857)) (node (node (lf 15100813469) (lf 117661166649416) (lf 15100813469) (lf 15100813469)) (lf 1441185969646010416) (lf 53332690001951) (lf 3457325))) (node (node (node (lf 565253) (lf 3441003) (lf 565253) (lf 565253)) (lf 7315365933) (lf 5436448837) (lf 925737)) (node (node (lf 1812111379) (lf 16107217008) (lf 1812111379) (lf 1812111379)) (lf 11363464594523139899412) (lf 48933972254741) (lf 62129856946225)) (node (node (lf 120409073901723) (lf 16912621692) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504365) (lf 51133398212635) (lf 3350935)) (node (node (lf 29140078370853) (lf 119861129461846) (lf 29140078370853) (lf 29140078370853)) (lf 46734143692867) (lf 1008928926708908190) (lf 3178809))) (node (node (node (lf 368657) (lf 3473785) (lf 368657) (lf 368657)) (lf 3154468903) (lf 5436465227) (lf 13355938164705535475786)) (node (node (lf 12147925139) (lf 12483354682) (lf 12147925139) (lf 12147925139)) (lf 101717107859607) (lf 52232641470487) (lf 17181909208)) (node (node (lf 10805813397) (lf 109963242962996) (lf 10805813397) (lf 10805813397)) (lf 139100906021037) (lf 68725718605909) (lf 3260687)) (node (node (lf 56628540203047) (lf 136354475212896) (lf 56628540203047) (lf 56628540203047)) (lf 47834058006599) (lf 141302345490593) (lf 3227973))) (node (node (node (lf 918828892453732484) (lf 3506559) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719401) (lf 16040714439) (lf 68727060930637)) (node (node (lf 12282159251) (lf 16107233392) (lf 12282159251) (lf 12282159251)) (lf 66524279119913) (lf 53332287348809) (lf 208915598770236)) (node (node (lf 6375596055) (lf 126456051843126) (lf 6375596055) (lf 6375596055)) (lf 4228341807) (lf 123709890928845) (lf 3277083)) (node (lf 26940786663461) (lf 8486466157489704943750) (lf 6913024067) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (lf 129204361715875) (lf 58829979639883) (lf 130857387475110)) (node (node (lf 927837191354318982) (lf 14228168788) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840803) (lf 5704933395) (lf 7449927759)) (node (node (lf 972878684649324680) (lf 14630920282) (lf 972878684649324680) (lf 972878684649324680)) (lf 11584834534455804051498) (lf 15101272277) (lf 141304157634800)) (node (node (lf 2885984291) (lf 128656283091016) (lf 2885984291) (lf 2885984291)) (lf 1441184869865881632) (lf 6376087631) (lf 3309873))) (node (node (node (lf 1613957) (lf 3342703) (lf 1613957) (lf 1613957)) (lf 12684992683) (lf 7315628109) (lf 8121098313)) (node (node (lf 3422740499) (lf 16912523388) (lf 3422740499) (lf 3422740499)) (lf 101167217803412) (lf 12544200348022960848916) (lf 1153054011731837104)) (node (node (lf 1286173) (lf 109962437656616) (lf 1286173) (lf 1286173)) (lf 68723570860061) (lf 12765570287955625000986) (lf 3514795)) (node (node (lf 88253503491431971867082756) (lf 131955757547606) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 46734412161093) (lf 53332690051161) (lf 3522875))) (node (node (node (lf 630813) (lf 3219847) (lf 630813) (lf 630813)) (lf 7449468967) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 12147990677) (lf 14228185172) (lf 12147990677) (lf 12147990677)) (lf 101167352037526) (lf 12617996333166656798742) (lf 140754200232120)) (node (node (lf 14832345237) (lf 123157382692916) (lf 14832345237) (lf 14832345237)) (lf 1135011022429847708) (lf 53332555767885) (lf 3195157)) (node (node (lf 100616656707747) (lf 136354877866086) (lf 100616656707747) (lf 100616656707747)) (lf 98531217785703672605851654) (lf 141302345375905) (lf 3342663))) (node (node (node (lf 253959) (lf 1089543) (lf 253959) (lf 253959)) (lf 7583703085) (lf 53331750395977) (lf 139104396091627)) (node (node (lf 14429905047) (lf 16912539772) (lf 14429905047) (lf 14429905047)) (lf 12416639157) (lf 66526963769429) (lf 17249050861)) (node (node (lf 14966595743) (lf 138550679928886) (lf 14966595743) (lf 14966595743)) (lf 105015911309487) (lf 139103322218653) (lf 3522851)) (node (lf 97318121824421) (lf 4899528773) (lf 7315677253) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (lf 3288703019) (lf 12175328519692063703115) (lf 843849)) (node (node (lf 401425) (lf 14630821978) (lf 401425) (lf 401425)) (lf 31339638579237) (lf 6107586627) (lf 132507192090799)) (node (node (lf 50029725442067) (lf 15436226662) (lf 50029725442067) (lf 50029725442067)) (lf 11584834533905444192282) (lf 136904298930377) (lf 3187075)) (node (node (lf 6644129827) (lf 117661971955796) (lf 6644129827) (lf 6644129827)) (lf 5033746499) (lf 105784551419033653416149022) (lf 3473717))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (lf 12684992677) (lf 14832738507) (lf 1925227)) (node (node (lf 10134659219) (lf 1187975) (lf 10134659219) (lf 10134659219)) (lf 34638441930775) (lf 990910679573102740) (lf 1153054011597390000)) (node (node (lf 6241361947) (lf 123156577386536) (lf 6241361947) (lf 6241361947)) (lf 8389107757) (lf 14967087323) (lf 3195149)) (node (node (lf 99517413531813) (lf 126458467762266) (lf 99517413531813) (lf 99517413531813)) (lf 117111478853827) (lf 53332555800609) (lf 3408193))) (node (node (node (lf 1417361) (lf 3441021) (lf 1417361) (lf 1417361)) (lf 16040468655) (lf 7449731143) (lf 8389501035)) (node (node (lf 7822230220957683957892) (lf 14630838362) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3825655861) (lf 122060287959190) (lf 2072763)) (node (node (lf 2214846491) (lf 136351522422836) (lf 2214846491) (lf 2214846491)) (lf 4228341791) (lf 68725987057693) (lf 3326229)) (node (node (lf 127005875314855) (lf 138554169589866) (lf 127005875314855) (lf 127005875314855)) (lf 127007083520195) (lf 9445746397716005126304) (lf 3244363))) (node (node (node (lf 647199) (lf 1187973) (lf 647199) (lf 647199)) (lf 132503030849709) (lf 114912858317001) (lf 139104396091565)) (node (node (lf 7896026205551422750854) (lf 12080783412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16711622839) (lf 123709622509781) (lf 141304224653533)) (node (node (lf 14966579351) (lf 119859250413626) (lf 14966579351) (lf 14966579351)) (lf 105015844126878) (lf 9298167940976811278492) (lf 3309863)) (node (lf 792726454291169416) (lf 114912455614661) (lf 892965) (lf 3490135)))) (node (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 5436448843) (lf 8121016361)) (node (node (lf 1450129) (lf 15436128358) (lf 1450129) (lf 1450129)) (lf 29140480991253) (lf 48933972369429) (lf 131407411994799)) (node (node (lf 10404224882845128286226) (lf 16107315312) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094124085) (lf 9150593986187843240136) (lf 3252619)) (node (node (lf 93469629776035) (lf 128657088397396) (lf 93469629776035) (lf 93469629776035)) (lf 13356277955) (lf 123710025162959) (lf 3408183))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (lf 3288719403) (lf 14832738501) (lf 59930564976683)) (node (node (lf 46732801122323) (lf 12080701492) (lf 46732801122323) (lf 46732801122323)) (lf 11437233557518980268054) (lf 990910679573102740) (lf 203416228479026)) (node (node (lf 4093878293) (lf 136350717116456) (lf 4093878293) (lf 4093878293)) (lf 95509714816837451367415836) (lf 53332555817037) (lf 3326221)) (node (node (lf 30239321546787) (lf 138553095848026) (lf 30239321546787) (lf 30239321546787)) (lf 954875284410613892) (lf 12986944728738332016672) (lf 3391811))) (node (node (node (lf 1679493) (lf 3383707) (lf 1679493) (lf 1679493)) (lf 16040452263) (lf 14966989007) (lf 68726792478765)) (node (node (lf 10256632915856606773254) (lf 15436144742) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 8120639543) (lf 1777753) (lf 138554170359994)) (node (node (lf 2080595991) (lf 116560447045686) (lf 2080595991) (lf 2080595991)) (lf 516151) (lf 123709890978005) (lf 3277079)) (node (lf 6715398561535624495238) (lf 127008023044291) (lf 876643) (lf 3178833))) (node (node (node (lf 1433745) (lf 12080685108) (lf 1433745) (lf 1433745)) (lf 1080961229026328720) (lf 132505178579145) (lf 7584211051)) (node (node (lf 10805747849) (lf 12483436602) (lf 10805747849) (lf 10805747849)) (lf 16711622825) (lf 123709622509769) (lf 25636487230)) (node (node (lf 6509830175) (lf 131953878499386) (lf 6509830175) (lf 6509830175)) (lf 4228358177) (lf 53332690034775) (lf 3195179)) (node (lf 1400875) (lf 7969930299079227113608) (lf 1892455) (lf 3440987))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x268c4d884e1138d 0x13bc27289a893bf 0x265c274899a93c3 0x27324efc9df13c2) (w 0x27624f0c6150c46 0x27844f1c9cf0c26 0xb7c172894293c3 0x2574275896093cb)) (q (w 0x13a4275898a93cf 0x26a4279898693d3 0xba449549e993d2 0x27b602081f893d7) (w 0x27124f7c9df0d89 0x75c30649f18c46 0x13624fac3dd13e7 0x1cac42b49f781de))) (q (q (w 0x1ea4fdc6e513f3 0x213c3a149fd8e86 0x27fe005807b0e32 0x262a0e2c1c5038e) (w 0xf7426a4a018762 0x281619a86e69407 0xd9437f4a078cc2 0x282e42f879c9413)) (q (w 0x14c38a884d0e69 0x2a507c00b141b 0x1c6c39b47158e2a 0x1d0c509c0531423) (w 0x2c0d68a0c942b 0x285e39987e4941b 0x28664e286131381 0x286e39487930545)))) (q (q (q (w 0x1fc2500ca011335 0x1cb440f4a1d942e 0x2886312898a943f 0x1932511c0bd0955) (w 0x9840474a258bbe 0x208e42f8822944f 0x28143238a2990a2 0x191a515c5df0cae)) (q (w 0x1922516c5df0cae 0x289a517c5df0ca6 0x21343e24a2788ce 0x13ec26b47c58fa6) (w 0x1c642f0800a8fa7 0xcac150471b8e36 0x20ac3c14a318506 0x1832519c7670f07))) (q (q (w 0x1c343634a3587ba 0xb3a51cc501146f 0x122c4464a3b85e2 0x28fe27c84d8947b) (w 0x1f32520c48b0959 0x211443147cd907a 0x28fa522c7f51487 0x291e4448a3f87ba)) (q (w 0x292601280230549 0xdbc0474a4b8506 0x2936439886d06e2 0xc3c3d4c7330f51) (w 0x1d1441e8774949f 0xc435807b0396 0xd4c16941cb90e2 0x294628686c68eeb))))) (q (q (q (q (w 0x2172529c5410dd1 0x295e41f8a5590be 0xbec3664a598dfe 0x297642a87e694b7) (w 0x297e40f88310fd5 0x1cbc3f64a61895a 0x299617682ce94c7 0x1b12533ca570d89)) (q (w 0x1f9c534c7291082 0x29b630a889c94d7 0x1e4a3cdc7310f35 0x29c61528a6f94d2) (w 0x21e2539c67d0c15 0x15f426b4a758c56 0x29e62c0870094ef 0xaec53dca0b0f21))) (q (q (w 0x940118281054a 0x29fe28286c694fb 0x2902540c4fb0d8d 0xb3a520c0270046) (w 0xbc43664a8383ae 0x2a1e27d86ca950b 0x1b32544c2f51505 0x21544294a8b89f6)) (q (w 0x1372547c841151b 0x15442584a9187be 0x1e4442f88329527 0xc943744a958d7e) (w 0x2a6617882cc952f 0x1b2254dc4890959 0x1a9c3734a9d85e2 0x1edc42b86ff070e)))) (q (q (q (w 0x1ccc394872b10ba 0x9c0118a9a8d4f 0x1e4c35387949537 0x8c19a82a90f22) (w 0x217438046a7804a 0x115c37e4a9f8e66 0x295c3804aa18992 0x1e42551c5850d8a)) (q (w 0x14443664a9f953e 0x1d8e4278762954b 0x2a9e03d81210e86 0x2aa638084590dfd) (w 0x1b1a555c6231149 0x21143dc4aad89be 0x21343b04aaf9086 0x210a558c7890ec3))) (q (q (w 0xf745364ab38e56 0x1e7442f87b4956b 0x2ae61dd84b4956f 0x15f455dc3dd09b5) (w 0x290c37f4abd913a 0x2afe33b80669487 0x135a40dc8551035 0x21543c94ac18b32)) (q (w 0x2b1622686fc9587 0x1c12563cac30f6d 0x2172564c58f0d16 0x1cbc42c4a17942e) (w 0x1b22565c7ed0dd2 0x9740474acd85aa 0x2b4652a880e959f 0x29b2569c1d714c9)))))) (q (q (q (q (q (w 0x182256aca6503ae 0x16143804ad787ba 0x2b6e0eb860a95b3 0x1fa256eca9b1119) (w 0x2b2c54d4adf93f2 0x27e43ca4acb8aa2 0x2afe33a8abe95c3 0xaa4571cae10dd1)) (q (w 0x2b9e26f86cc95cb 0x1bf2574c2f50d99 0x19f435a4aeb8d1e 0x2bb6399885d0dfa) (w 0x1b92577c3c109b9 0xb344404af18cc2 0xf92579c35306be 0x2bbc1fa4af5873e))) (q (q (w 0xa9435e84ac87eb 0x2042577c7930fce 0x1b2a57bc7e710aa 0xcac1884af985aa) (w 0x1ec393874a95f7 0x22923a5c80d0e4f 0x8c549480d8c5e 0x291c44e4a93804e)) (q (w 0x201e4268806948f 0x2b1257ec3dd0809 0xc941884ac58896 0x187c31a8a4695ff) (w 0x22943858898948f 0x8c1408a709603 0x19843734a71804a 0x72e0e581ec9607)))) (q (q (q (w 0x1b32582c17d0221 0x2c2617e8b078a12 0x2a644404b0b9122 0x1b32586c35306be) (w 0x2c4626f8b0f85fa 0x2b62589c2fd0d95 0x223444c8a9b142e 0x1b3458ac5150a36)) (q (w 0x2c3617e80d9161a 0x1fc2585cb111616 0x28742644b1190be 0x2c6642287f4962f) (w 0x2b6458dca450991 0x1c0258ec3c90b0a 0x135c2be8b1f86be 0x1e44399885d1643))) (q (q (w 0xbdc4408281054a 0x21f406c80250046 0x2b92591c5091616 0xb32572c0250046) (w 0x29365258885149a 0x22a44488b23160d 0xcd42a88ae49647 0x940118aee95cb)) (q (w 0x161458f4aef804e 0x19f4305889c964b 0x29f437f81bd0386 0x1e44399885d06be) (w 0x220443c8281054a 0x9401182f705fe 0x1b3453ecb0b10fa 0x16fa594c4df164f))))) (q (q (q (q (w 0x11cc58a858506fe 0x1c1c3cc88a50552 0x1ca4456872f1022 0x2a6c5778ae50fda) (w 0x145428e888d1112 0x940118b29164e 0x1a9a572cb0b10fa 0x1c3445688a515e6)) (q (w 0x29f457288990e12 0x2c2c43e80d91646 0x142436346a79152 0x137c28a8adc94fb) (w 0x1cbc3f686c715bb 0x220414082a50f32 0x1b24012802305ee 0x2c2c43e8a7d1122))) (q (q (w 0x2242353c8a90d4e 0x1b3426f8509161a 0x21f435382d51152 0x2bce52a885095cb) (w 0x16fa565c3351595 0x11cc58a85850702 0x2b2c4568707114a 0x22643f387291022)) (q (w 0x146c56e888d1112 0x1b3426f85150a3a 0x2b2e16a8b071122 0x2b9256ecaf30dc9) (w 0x2b2e35388a91596 0x2b9639987f10991 0x22a43538acb1599 0x2b2e17e86c88d4f)))) (q (q (q (w 0x1fb42fe872f1041 0x291e06c8a469043 0x2c2e43c862b0d4d 0x6f43054b0d85f2) (w 0x2c8e1af86fe962b 0x171444484f31131 0x43c25c84d70082 0x2c9e35380d901a6)) (q (w 0x2ca608885c709ad 0x13c444c88890082 0x364593888d09de 0xfe40214b278d4e) (w 0x34c08784bb09b2 0x364439886d003e 0x2c345938b0a87f3 0x4342e684b8964f))) (q (q (w 0x139444c888d01a6 0x364593889109d2 0x2242593cb0d0d4e 0x29d2590c0d91642) (w 0x2234069810f0082 0x1ccc42e8b211536 0x210439487e7107e 0x3643538b270d8a)) (q (w 0x1ba44564b2b961a 0x6dc159831d0692 0x14ec21f814b00ce 0x2cac02184bb0972) (w 0x2234069810f021a 0x1f9c4298b211536 0x2104399872910ba 0x7c59386c5107e))))))) (q (q (q (q (q (q (w 0x1a9c06c887310da 0x7c41574b21961a 0x36406983f9021e 0x1694232808e87f3) (w 0x290444a84d909ae 0x2234535887310da 0xb3412e86a707f2 0xe221fcc0d9059e)) (q (w 0x434156817d063a 0x1ee454d888d01a6 0x210c394872b0fce 0xfe444886c51082) (w 0x22041668353164e 0x2c3435380d91642 0x2c8652e884087f3 0x2c7c2be85b107e9))) (q (q (w 0x21743f387d10962 0x211c39987290e5a 0x84362883f1082 0x1a9c06c80270046) (w 0x16c6122838c87eb 0x11640b385b300f6 0x1ee425886ff0e02 0x1ca4395885d0fce)) (q (w 0x20fc42088430e66 0x9c011886b0d8a 0x1c7c3a286a710e2 0x38c166875d06a6) (w 0x226444683f51102 0x141c28184fd1112 0x364000886b1122 0x195c450400189be)))) (q (q (q (w 0x75c31a887881c7 0xfd635380d9059e 0x22741fa8b251101 0x144c44c88890c3a) (w 0x1f9c54d888d0a1e 0x2104399872910ba 0x1a9c00086c5107e 0x61fc84df161a)) (q (w 0x1a9a1fac1bd0c21 0x217458f43f9948e 0xa0415287910e66 0x9401182f31102) (w 0x15f4000887d0e3f 0x1f4606c84df09ae 0x43c0a3816f0311 0x13cc44480410222))) (q (q (w 0x1f4435388731132 0x137c26b83f910f2 0x18744444a4781b2 0x182c34d880c961b) (w 0x2224586889d03aa 0x1684088808f0082 0x21e43e88a470b8e 0x136426b846507f2)) (q (w 0x1a9c06c887310da 0x186c55e45c789be 0x22b438588a5163e 0x21743f684af0a8e) (w 0x1e443cc87330e5e 0xbcc4408281054a 0x21f401380250046 0x225424586a70002))))) (q (q (q (q (w 0x1f4658580d91582 0x1f4459480411615 0x13bc27888991112 0x1a9c06c85c7111a) (w 0x185435345c789be 0x74413a81fa8fa3 0xf6c00e8067011e 0x101c202839f0776)) (q (w 0x173c06487d1113a 0x4440878147030a 0x222458580410e3e 0x13ac262888d1132) (w 0x171c44884e509d2 0x21cc436801f09be 0x443e86a701b2 0x187c22b81ca84eb))) (q (q (w 0x13240b2836106fa 0x22642c28ad90dfa 0x1af419a88ad0e16 0x1e4c3bd82a50552) (w 0x1ca439687f110ba 0x210442388a50e66 0x22443628631107e 0x84179887907f2)) (q (w 0x29c444080250046 0x1a9c000887d04ea 0x72e06c8a4c8043 0x136426b846514de) (w 0x29c444080d909fa 0xdf6353800110fa 0x2b6430d8b011159 0x75c1a9889d066a)))) (q (q (q (w 0x1e4c15482cf059a 0x2104399872910ba 0xdf444886c5107e 0x220406c80250046) (w 0x443e827514e2 0x1822010c0210d4e 0x8453a437d8d32 0x29a457740218d4e)) (q (w 0x21f413a8021111a 0x21f2000c6a70002 0xba443c402185ca 0x167c1ec84da84eb) (w 0x222431486a687f3 0x186e16f88808b8f 0x18c635380d915a9 0x186e35380010c36))) (q (q (w 0x8238fc1cf059d 0x9d435380010c36 0x7e2000c6a70002 0x2ad43534021839a) (w 0x73606c850709b2 0x210413ac2df0d89 0x139454d87e70e52 0x224435386311102)) (q (w 0x34c30dc88d039a 0x36402082f9021e 0x18c4289861a8c63 0x1adc12b86ac8c37) (w 0x1dee2748a708c63 0x1e4e2ed84b3080d 0x1e4c3e8c4831555 0x1a9c02080d90216)))))) (q (q (q (q (q (w 0x1a6c13c86b48f27 0x6140478aab0906 0x21cc43683db0f26 0x1e4e3538615113a) (w 0x1e4c3e8c7d10809 0x2a6a3c9c0410d4e 0x14643c9480d89ca 0x1dec44c880d111a)) (q (w 0xa943cc872f0fda 0xb5417988810502 0x1cbe35380250046 0x2204425879b0395) (w 0x13a43bd808b0d8a 0xb9443988990312 0x95c30541cb8d4e 0xf6c04781d503f6))) (q (q (w 0x22743e8887310da 0x44435381850c2a 0x21f40e688910e5e 0x36402080010c36) (w 0x44408781470396 0x21f40e688910e5e 0x10406c80010c36 0x72e17286c48003)) (q (w 0x137c3f387291082 0x4289888d101a 0x21f435381cd1122 0x658585c70c36) (w 0x18220e6c4fd09b1 0x14642ec45c787b6 0x1b542c089bc8c37 0x185c30c892e8e5f)))) (q (q (q (w 0x263431689388ef7 0x18b449e47938ef6 0x18b444547999322 0x1fb631689028fa3) (w 0x164050867b0d6d 0x184c4d5484780ae 0x244c28085d8948f 0x293604e80a11216)) (q (w 0x24ba534c69b0d69 0x1e663cc86250c4e 0x26a2537c43f077d 0x261a53ac5050a2e) (w 0x29d653a898b0a02 0x264a555c3e106f9 0x1a9431289e107ba 0x1a6c0ec860a956b))) (q (q (w 0x2b560eb81fa957b 0x2bbe0cd82c7055d 0x2c061d08435077d 0x474208840d141d) (w 0x824297852d0232 0x202c4164b0b840a 0x2c3603d86930e92 0x1ba2593c6251205)) (q (w 0x188c48f4b29866a 0x2cb635b891e9657 0x1322597c6570dc9 0x1c5c38a4b318792) (w 0x1c5e312891e8e2b 0x13fc599c6291205 0x27ec4214b359216 0x19443298b2c93f7))))) (q (q (q (q (w 0x2cb259bc0a1013e 0x2cb6050809f0c46 0xb4a39ac73500a5 0xc7c1504b3983ae) (w 0x245a59dc2e50506 0xc7c1c44b3d8c2a 0x248c28e8902967f 0xaf25a0c6150c2e)) (q (w 0x184c48f4b438502 0x285650a807a968b 0x182238cc84f0e31 0x2d2637e8b478cfa) (w 0x23fc35886d70cf5 0xaec37f82890cfa 0x1ccc3ce885d06be 0x16402b86c5107e))) (q (q (w 0x23ec26f80a1013e 0x7f4311891f05aa 0x26c0fb81bd03ae 0x2d0448b81a1013e) (w 0xaec52187a09683 0x240c1d889069487 0x7f25a5c50509f6 0x26c5a0892305fe)) (q (w 0x1afa5a0c1a1013e 0x195c3734b4d8512 0x23fc1a28927169f 0x2f4158831d169a) (w 0x246c2ef84df095a 0x1414483890b0912 0x23ec31689030a22 0x2f41574b4d85e2)))) (q (q (q (w 0x1b225a8c489095a 0x14443f64b538e0e 0x2d4626f8b51120e 0x2d4448585050fd9) (w 0x1f9c0d085f9169a 0x6ac47b8853106a 0x283a2fccb4111e6 0x2cca5a6c48d091e)) (q (w 0x18ac4914b518a0e 0x2d0447985f916ab 0x2d0636a85aa8bf3 0x1c525abc3550579) (w 0xb543624b598926 0x18ac47981fd16b7 0x21040d0809f0136 0x2d7626f85f90e52))) (q (q (w 0x27c04d82f503f9 0x27e64fc881c96bf 0x2d8604f809b03f9 0xa045b1c35f0575) (w 0xbd40fb88fb037a 0x27c04d81ab11e6 0x23da5b2c2d50342 0x1ca43cf8b6505fa)) (q (w 0x2d965ae89230bf2 0x2d84479851d0fd9 0x2b7c37547ed8342 0x248c5b287ec96c3) (w 0x29842fe47ed96ba 0x241c24483b114c3 0x137c28b850d1206 0x2d962c286fc96bb)))))))) (q (q (q (q (q (q (q (w 0x1cc43dd4b678cfe 0x23ca3ddc3890e63 0x27c04d862b03fa 0x2dae1ac8a7896d3) (w 0x248a5b6c6231245 0x1c243858b6f9656 0x14045ae890a96e3 0x297e52f84b096bb)) (q (w 0x18325b9cb331245 0x154452f4b7583b6 0x13ec5a589070bfa 0x297e5ae891309be) (w 0x16e25bbc4890955 0xbec3644b798b0a 0xec44108b7696f7 0x244c48589030aa2))) (q (q (w 0x137c5ae8a5f0a3a 0x297e5a8890a9043 0x215c39587e916ee 0x1cae26f85510dca) (w 0x2d4648985191665 0x1cae41089230e56 0x208628a851316e5 0x177c32b872b120e)) (q (w 0x2b6415b86c48e57 0x1fc442e88410996 0x1f943f387330e52 0xf5c20083a5095a) (w 0x23ec2c280c7003a 0x7ec0cd81d70376 0x18545b488f3122e 0x22dc02b88770c56)))) (q (q (q (w 0x137c050809f0136 0x241c24480bd0206 0x2084260851f1042 0x248c52f85ad1246) (w 0x2cda15bc92316a2 0x17f4329891f0e0e 0x12b43f5872d103e 0x242c48184890762)) (q (w 0x241c15b85090a3a 0x2f439589271042 0x1fb448d85df09be 0x2cdc3838926856f) (w 0xd4c38044018cae 0x1cae33f86fc8a3f 0x27c04d82f515a9 0x1fae53d82bc8e5b))) (q (q (w 0x12a240fc57f0b71 0x19f435848218912 0x1c1c37e867b14bf 0x28404f805900ae) (w 0x2cde1d884a894f7 0x2cca5a8c4051205 0x2c4441f4b5d880a 0x2df6203890296d3)) (q (w 0x1fc4399880f0b75 0x2dfe0d582a88fe3 0x1ba25c0cb1716ed 0xb540884b83863a) (w 0x16aa5c2c09d0136 0x2e1e040807d0a6e 0xec42648a1d0951 0x20d250ec4890792))))) (q (q (q (q (w 0x15e25c4c7f310aa 0x16402a857b0b32 0x3bc0884b8b970e 0x2e3e05e84ae971b) (w 0x1c041ac86d711fd 0x29ae53584aa9723 0x2e4e4338a630951 0x218c3d0c8450f41)) (q (w 0xd7c58f82bb172b 0x2e6623985b8972f 0x14143664b9b89da 0xf742828404973b) (w 0x10125cfc0a10136 0x2e86050809b0a0e 0x2e7c5d1c613122d 0x28404d8404974b))) (q (q (w 0x240c5d28b6c974f 0x2e825d2cb870c4a 0x1854481891707ba 0x2d2c2fe4ba18c52) (w 0x18dc20086c70bf2 0x2e8449187070bbe 0x218439987291032 0x1bdc358440190ba)) (q (w 0x17e6050809f0d6a 0x100437bc6fd0cfa 0x185449144019236 0x1a5435b89170e0e) (w 0x19bc050809f0bf2 0x15f45d2891f0802 0x2d2e5c58401970e 0x16ea180c0d30601)))) (q (q (q (w 0x3bc0e64b8b86fe 0x3bc27e8110839b 0x26c16a82df11f6 0xa041504ba1813a) (w 0x2ea60d582a0974b 0x3bc5d5c2f70221 0x20425d6c09d0136 0x16ec3748baf951a)) (q (w 0x14de29b85a69763 0x28404d862916f9 0x14de2e2853696fb 0x1b945d9caf30df9) (w 0x1ad4328867d176b 0x2bcc3744bb78d6e 0x2eee06981129773 0xb5416d88f709fa))) (q (q (w 0x240a5dec09d0136 0x2bc25cfc917173e 0x1cce42e873310a2 0x14de040807d0a6d) (w 0x6ac42d879b0541 0x27c5db4bbf8dd2 0x248c5958bb78142 0x2d2c2be853b1502)) (q (w 0x2e1c29b8401124e 0x1ca442986e48803 0x1ca604f88468a6f 0x2eea423c32b0dd1) (w 0x27404d82fd0a2a 0x2e1e17b86cc9697 0x28a43244bc18a22 0x2f161ee8b3c9787)))))) (q (q (q (q (q (w 0x20525e3c6550dc9 0x187448b4815902e 0x2f2e56885ba9793 0x23ca317c62f123d) (w 0xfc42dc4bcd8c6a 0x1fd440784c907e3 0x218c42e884510be 0x137c248857f0dee)) (q (w 0x144c481862f0a76 0x145449184fd1216 0x16448985750aee 0x15e2317c90f00aa) (w 0x18bc02a80590a1e 0x12a41f784c88def 0x2e421f7c7e90fea 0x12441f7884510c6))) (q (q (w 0x15a448385191206 0x137c487853b0dee 0x1d1403d43ef8c5e 0x243c2c683ee8def) (w 0x1d1658d86fc87df 0x2dca5c8c3590dfd 0xfbc4858a4d09fe 0x100431785ad0b96)) (q (w 0x23cc17c88f687df 0x293638585d88c5f 0x1762590cb210951 0x19f437f4b738e12) (w 0x2f460e8860a979f 0x246c5e9c6db11fd 0x2174380872b06b2 0x1634372885110be)))) (q (q (q (w 0x249c386891f0cc2 0x1ac434a891a97ab 0x28404f86510cae 0x134406c810a97af) (w 0x1b9442b88450fea 0x242c2c6849117ae 0x245c20283c107ba 0x18542598903123e)) (q (w 0x14ec5be86290c46 0x27448789270136 0x2e7a5ecc0a107de 0x247c48586250c26) (w 0x248a5cfc70d17aa 0x243c29d8b9f17b2 0x15402c85770bb2 0x100405083ef013a))) (q (q (w 0x2e662738b98973f 0x17e25eac6f1173d 0x1fc040866f0d46 0x2f66050809f0d6e) (w 0x2f561f78bd50d8d 0x101420383b707cd 0x28404d88b70102 0x2f5459e892297b7)) (q (w 0x13241e08b5c97bb 0x1bf443188450fea 0x28404d85f90cfa 0x243c2bf849107de) (w 0x2e7c2b4891309d2 0x2df22fccbd51246 0x13541ef83dd077a 0x1645ee85f91216))))) (q (q (q (q (w 0x248c1f7840110ee 0x2f544918b2b17aa 0x1c2c5b98b6e8bf3 0x17e42ba85790bb2) (w 0x27402a805907de 0x23ea1f7c4010142 0x280c481457581de 0x1e922bcc4df09e6)) (q (w 0x1b541f745f98f7a 0x215c3d082bc8f4b 0x214c5eb86e49657 0x247c29d884110aa) (w 0x15e62bc86c496bb 0x10042af891316ba 0x2cda5aec62307de 0x1f9c3ce82bd0d7a))) (q (q (w 0x210441f885510be 0xd7c48184f10d8a 0x135c26a80d907ba 0x2d74483857b0b96) (w 0x16429d82df167a 0x23ec493840100aa 0x1b9432886b68f3b 0x1b14420885510a6)) (q (w 0x14ec2bd85d909be 0x27c04e805500b2 0x188c48f84010142 0x246a3f3c79d124e) (w 0x194435986950cae 0x244a5aec0a1013e 0x10043f3855f0af2 0x215c422884307de)))) (q (q (q (w 0x247c3ce8b5d0dca 0x15e6493853b0c46 0x15ec3f3c5030bb1 0x27402a8059177a) (w 0x1e7447d84010142 0x1e742bc8b3c8f3b 0x188c5eb891e8af3 0x210442a88530dca)) (q (w 0x1e764938b3d0a76 0x137c421c0ef09ad 0x1e743624b5d8802 0x210a3cec57916ba) (w 0x2743f384010b96 0x280a3f3c4010142 0x2e842bd4b5d89f2 0x1e942bc879d0fce))) (q (q (w 0x15e6485805500b2 0x1642bd84fb1759 0x242c2bc892300aa 0x1e742808bac8f3b) (w 0x1e7648585791246 0xa0459482d71655 0x19fc36c891a8fcf 0x1ccc37f4b6f923e)) (q (w 0x1c3448f835f16de 0x16429d857b0bb2 0x249c050809d00aa 0x248c1f7879d11f6) (w 0x23fa399c4010af2 0x2d2c4914b6f8dba 0x1f9a399c7330af2 0x2dce36e88ff06ca))))))) (q (q (q (q (q (q (w 0x23da5cfc35f0fcd 0x135c06c873316e6 0x242c1f784010a76 0x1cce3ce88fb124e) (w 0x16427d85010af5 0x15e4491890b00aa 0x185c48145798e66 0xfbc36a85788e67)) (q (w 0x1e7631388f28af3 0x1fdc40b88670df9 0x2ef628b8b2696e7 0x2ef42bd8511164d) (w 0x1643d2891f00aa 0x2076422881c977b 0x1ca63d287291779 0x1ca42e585150af5))) (q (q (w 0x172e3d2805500b2 0x13245cc83c116a1 0x211442f87f5101e 0x161437e886310ba) (w 0x1384383891f0cfe 0x244c48386c70912 0x26c29d85610aca 0x1ca62bc83ef0142)) (q (w 0xd7c47d872d0f39 0x217c33f885d0dfe 0x195429d86e510a2 0x172c3948927123e) (w 0x161453d47f59236 0x23da42ec70d1226 0x214c5948a7b9696 0x15ec42e886110aa)))) (q (q (q (w 0x249c36387f50e1a 0x15402c853b0e52 0x172e2e5891b0af2 0x12a2394c8450fd1) (w 0x19841d886e515be 0x172c36c83ee8feb 0x176428b87328b97 0x245c3868b448e67)) (q (w 0x1642bd87330b96 0x1004050809d00aa 0x240a2bdc5cb122e 0x14ec54b473397b6) (w 0x245c30b873290bb 0x15ec2e585790982 0x2f622bdc57b0a2a 0x15ee2bd87070b96))) (q (q (w 0x15ec48f85cb1745 0x172e14182a08af7 0x37c3a3882b0ebd 0x1c445db473380f6) (w 0x249c4918623123e 0x15e429d85ad0b0a 0x2df25a2c7a50af6 0x1fa425483a50a32)) (q (w 0x2f5c3728857108a 0x188c314891f1206 0x157c483848909ca 0xfbc29d8b451226) (w 0x249c2bd89230af2 0x12f23d2c9170f4a 0x13223f4c02b005e 0x26225a2c6bf1712))))) (q (q (q (q (w 0x106a5a8c9bd0a22 0x21343a0441b8742 0x17742ef89ca8e83 0x2e2630b898496fb) (w 0x256a5dbc4fb0971 0xd325dec2830502 0x122c59b4bd58466 0x25e44bb8b3789da)) (q (w 0x12ea5ecc97312e2 0x2b3a5edc02b005e 0xfac2dc4acf807a 0x20d435f43ed87da) (w 0xa241aa82ba906b 0x12125efc2dd17bb 0xc944be443d887a 0x2f8e270882097c3))) (q (q (w 0xd325f2c17906ed 0x19a5f3c06300ca 0x19a2b6c56d0ade 0x1c022b7c5730ae2) (w 0x2fae1b68be98b2a 0x155c374813b0b75 0xdca5f6c8571026 0x1f4a1b9c3750112)) (q (w 0xb4a1bac17502f2 0xd941884bef83b6 0x75c1654bf18512 0x1f2e42687ca97e7) (w 0x26625fac6151339 0x184c4d04bf78922 0x2fee34386fc97f3 0x14743664bfd8b02)))) (q (q (q (w 0x215442986e697ff 0x84e36d82129803 0x1b92601c041080d 0x14740884c058a82) (w 0xf043044c078082 0x35a605c67d1813 0x1b3a606c0b9028a 0x2f41514c0f8a3a)) (q (w 0x90c12082ba9823 0x1f1e41e87c69827 0x28460298a110f15 0x2f1a38cc7190015) (w 0x266260ac72b15e6 0x19543734c178a82 0x21544298b029833 0x163424884c890a7))) (q (q (w 0x14c405873c9837 0x30762c587008e7b 0x93c15d4c1f86da 0x15540294c2184a2) (w 0x1b9c372833d0676 0x309619e86e89847 0x1d0403d4c278aae 0x19c433980668e83)) (q (w 0x30a624889968ce7 0x2102615c6251309 0x19740294c019802 0x213c39b8c230cbe) (w 0x309c345807b0e86 0x1d0e31489848e6f 0x2662412c8551049 0x188c4d04c238b1a)))))) (q (q (q (q (q (w 0x1e564228794985b 0x184c4ce4c2f8542 0x299c5b24c319342 0x30d602081129867) (w 0x215c61bcab30d89 0x30ee1b586fe9873 0xff2600cc010d89 0x16fa61ec3dd09fe)) (q (w 0x1042024ad195a2 0x31060208110987f 0x106a580c02f1601 0xac606441b886a) (w 0x6e601681b8981b 0xef20ddc02d0375 0xbc1df43bd805e 0x78601e81e0877f))) (q (q (w 0x6220f1c03d03c5 0x27c13f4189813a 0x3de01d80f684ff 0x289a0efc03d03bd) (w 0x27c13e4a27807e 0x35e01580d684fb 0x1212243c0a1090d 0xe402144858142)) (q (w 0xf9601f83e48087 0xf9a1f1c03f07c5 0xbc53743e7807e 0x2bd601f8af494df) (w 0x10f25d6c5091759 0x8c061443d8142 0x11d604c84748187 0xf3a1dac0270769)))) (q (q (q (w 0xdc1e843cf806e 0x72601a81c887a3 0x6ba06fc03301bd 0x8c06241af804a) (w 0x60e04a8182818b 0x382139c09704e5 0x13a40e540e18066 0x29c616d8a708397)) (q (w 0x303a603c2ff180d 0x27bc4e34c4385fe 0x71601a81c493df 0x2a38ec71d0015) (w 0x1c8c00547218e42 0x2e392800a8e47 0x14a392c73b00a5 0x1cfc02947398e72))) (q (q (w 0x1cee3a3807a80a7 0x66203dc74900f5 0x1e1c11441998ede 0x1cfe3e1839c8453) (w 0xe723a3c7c10739 0x1f6c218439d8f7e 0x116e3ee845a8863 0x1afa3a4c8330d7d)) (q (w 0x20e435f476f906e 0x1afe41d86be8f0f 0x116a114c8310451 0x205c3fb445b9062) (w 0x1f0640b88008f7f 0x1eba39fc8170e7d 0x1ef40cc47af8f7a 0x1ef642f87fa8333))))) (q (q (q (q (w 0x1eaa3a4c85f0e91 0x21543fe47ab90aa 0xe7642a839c8f87 0x20d2218c8550861) (w 0x21143a347db90aa 0x1dbe422876e8e8f 0x1dca3acc84d0eb1 0x21343be4773909a)) (q (w 0x1d3e427874e8efb 0x1f523bfc84f0efd 0x20f43a847d5909e 0x1d7641e875c8ea3) (w 0x1e3238ec83d0e39 0x20ac390478d9056 0x1c9641587248e43 0x1d5239dc82b0e75))) (q (q (w 0x202c39147559016 0x1ee405807a8e47 0x2a3abc7b30ead 0x1ecc029400b8f66) (w 0xee01d801c80a7 0x72043c0870039 0xc400e47b390da 0xe601c801c8063)) (q (w 0x7201ec03d0039 0x20c00e403f807e 0x216042801c8107 0x723eec8b50039) (w 0x235c00e47f7916e 0x1ff6463801c8ff7 0x72400c8bb0039 0x22fc00e480b91be)))) (q (q (q (w 0x20ae465801c902f 0x72418c8e30039 0x236c00e483391d6 0x20de477801c906b) (w 0x7241cc8c30039 0x234c00e483b919e 0x76473801c907b 0x23a009c013011d)) (q (w 0x5c0474015802a 0x10e0148042802f 0xc2047c01f0f65 0xa401c403190de) (w 0x1ece43a87dc8073 0x1fea3eec8770fed 0x221c3fe47f7912e 0x1ff643d88008ff7))) (q (q (w 0x205a400c89f1015 0x222c415480b90fe 0x20ae4518830902f 0x20d2418c8ab1065) (w 0x22bc41b48339136 0x20de4418838906b 0x20f241cc88f1075 0x229c00e483b9126)) (q (w 0x20f62718a1c803b 0x21161aa82dd070d 0x213614182e31751 0xabc15682370371) (w 0x24e242ac0cd109f 0x6ac518485f8c26 0x21de17b894290db 0x221e01f803d0c21))))))))) (q (q (q (q (q (q (q (q (w 0x253c4a584e912ad 0x215600c8854912f 0x12d2451c0f30599 0x10a0a7c4bb029e) (w 0x5dc07b40438136 0x21c04185a8915f 0xb401582ae916b 0x22ee04485a8916f)) (q (w 0x274a45fc3650e01 0x256a461c6610cae 0xc945a748c7963e 0x233e1ac87009197) (w 0xec26c48c7918e 0x15dc3f448d3807e 0x25a202fc05f00b6 0x18544d548d78cae))) (q (q (w 0x237e192838691b7 0x119420248e386aa 0xa2415d48e788be 0x23be39789c691d7) (w 0x28762c08585134d 0x28744da858d1351 0x213618f884c943b 0x2ea649482db1255)) (q (w 0x2ea417082e71285 0x20fc52a88ce85c3 0x24a2622c6c51753 0x3114623c2e905ca) (w 0x312624884ca988b 0x312e4fe874f0185 0x24b2626c76313f9 0x2a7c4264c4f8c56)))) (q (q (q (w 0x277c6224a9f86b2 0x255a622cc4f143a 0x311449f8981153e 0x15fc4cb4c45943a) (w 0x24d2628c99b1332 0x17744d54c538c56 0x18ac4994c558fb6 0x105438e87d698af)) (q (w 0x316e315892898b3 0x12a262ec5dd1339 0x31862a78c5f8766 0x2fc19387150e6a) (w 0x172c2f085e30182 0x297456187db054a 0x2a7c49a4c638506 0x2b346314c65943a))) (q (q (w 0xf3c00587ce98c7 0x319e01b844f0017 0xa0c35f879b1099 0xec405f800a98d3) (w 0x177401b84a916ee 0x270a005c5e30bc2 0x2a7a635c5df0da6 0x1f6c4304c6d943a)) (q (w 0x233a638c8bf18df 0x17cc6314c7390c2 0x31cc52e87db0952 0x22e4499853d09c2) (w 0x31b449b88f110f2 0xa0c50e8c650916 0x318e3ae86f68be7 0x28742f98a9f1261))))) (q (q (q (q (w 0x17742f18c668be7 0xa3c30c8c6698cb 0x1c62636cc650fb6 0x114c4fe87db0bc6) (w 0x1c0437e83670616 0x31b426487bf10ce 0xec41d6811b023a 0x1f0c254852f0a5a)) (q (w 0x122c2708c7314ba 0x23d44a6894b0a7a 0x24a44a7887d117a 0x17ce50e85f31292) (w 0x8a2636c2f70d91 0xeb41e74c758cb6 0x14f45ec84a907d2 0x25cc4bb848b12f2))) (q (q (w 0x2b4098811e98ef 0x1a0423a4c7982b2 0x12a463b83e90766 0x14bc3ff872917b2) (w 0x1f3c3f1876718f2 0x56412887270e76 0x16ec38086fd0892 0x218426484cb0b72)) (q (w 0x23f446287f31022 0x13844bb848b0a7a 0x1d92224c97312f2 0x1f6c08f82850e3a) (w 0x13242658c6502be 0x31de626811e98cb 0x16ec0ad845304a2 0x219c40787010dfa)))) (q (q (q (w 0x2fc63287bf1622 0x14b41f483ad0182 0x2f642548b770a5e 0x13842248a5d0f86) (w 0x25dc4ba853d0916 0x221446288fd128a 0x28742f9897912e6 0x208c58586488893)) (q (w 0x112462245f38f7a 0x14b4227800a8893 0x1b4c4dc48238a7a 0x24cc54f894a97b3) (w 0x24dc31589c6988b 0x2a6c244882298f3 0x2a6e31589bc9047 0xa0c3ed4c7b926a))) (q (q (w 0x31fe62b89b098fb 0x1b1a640c62b1345 0x18ac49c4c838a3a 0x321e3158956990b) (w 0x543fb4c899252 0x243e48780170026 0x25fa645c2f7181d 0x31942964c8d8c4e)) (q (w 0x253a632c7c30a5e 0x16fa647c937153e 0x1b1a648c099012a 0x1d4439c4c938a22) (w 0x177c369893a992b 0x32663ed8c72992f 0xa0c54f8941192e 0x4745074c9b8922)))))) (q (q (q (q (q (w 0x327e3698952993b 0x3641664ca18bbe 0x250c43b82cc9947 0x1dbc265828901b2) (w 0xd6456c88631632 0x124464d89591942 0x329617b86ca9937 0x2a7c64b4ca78a2a)) (q (w 0x1f6c4308700992f 0xd4c2488283192e 0x9ac1028c749953 0x251a63ac1a90642) (w 0x327a649c3c51926 0x150c29f873918ea 0x22f4649871d11ea 0x31d420a4c9f90fa))) (q (q (w 0x113c20f81190e72 0x327c29685b90a5e 0xa44649871d0fae 0x1f0c40a84c9051e) (w 0x21944338b190ede 0x2b64650886310c2 0x24a443e88bd11ea 0x107e1a984911952)) (q (w 0x256463aca9f1281 0x323c64d841f1927 0x2a7c4a6441f955a 0x2874622841f126a) (w 0x311650e8c96883f 0x323e14184911931 0x325e1b483671429 0x28746228c8f18f5)))) (q (q (q (w 0x107c6498c7f1912 0x107e1818449143a 0x312224c46707c5 0x218437e4c458e9a) (w 0x179434387db18f7 0x323e16b82a298ff 0x48406287510ec9 0x4c405381571927)) (q (w 0x326e15183110712 0x327e13882e3070d 0x2612650c73110d1 0x262a654c4e109ce) (w 0x32a6654899b09c6 0x20fa655c8150b71 0x2bdc2544ae595ca 0xc9c0d382a0995b))) (q (q (w 0x32be07782cc864f 0x1b12658c271070d 0x5dc2d34cb385ce 0x2d7451f8ad708d2) (w 0x11be23785b8996b 0x1f6a65bc4fd0969 0x32ee2f48cb9892e 0x285265ec4fd1085)) (q (w 0x273a65fc91511ba 0x18643168993196a 0x330620f862b1502 0x18544978cb51271) (w 0x3304540893f0c52 0x126438e4cc1883e 0xbdc15e892a8933 0x1b2c0708cc385aa))))) (q (q (q (q (w 0xe6c38c85090eb6 0x14b408e811b032e 0x1eac3e18311061e 0x218c43087a10ede) (w 0x13041ac831f0e02 0x160445c88790506 0x24d4498853d0916 0x141c077810c998b)) (q (w 0xb54170817d125e 0x16e42dd80bd07e6 0x205425584a90d8a 0x218c43387291566) (w 0x331449f8b6b09de 0x24d4245853d0b02 0x142436543f39262 0x331e3168988998b))) (q (q (w 0x1c52664c54f08dd 0x2a7a665c48d091e 0x29f44de8ccd8b02 0xec439484a894fb) (w 0x334631583f2999f 0x284a193c283064d 0x29f2669c5530a9e 0x330420f83f319a2)) (q (w 0x1e44635874887e7 0x107e49b8283109a 0x272253ec7af10d1 0x266c4da848b083e) (w 0x18221f9ccc107e6 0x111c62c441f8d2a 0x14b42dc83b3023a 0x17842f185df0a5e)))) (q (q (q (w 0x1dbc3e188150952 0x218c43088670e52 0x233c62cc53d0916 0x33462c088bd10fa) (w 0x6a4332826d0451 0x1c543ef873508ea 0xc3408c8307088e 0x16e41d683b30762)) (q (w 0x2054254852f0a5a 0x219443387290f86 0x14f4245886310c2 0x33444678291051e) (w 0x160447a88bd10fa 0x2ab44a4894f129a 0x33041f98929190e 0x8a631389a08353))) (q (q (w 0x1bda136c0a71925 0x4c413380c50ea2 0xc441c38389014e 0x92c55343078546) (w 0xd6418f8c9a87e7 0x1eac43187950506 0x111e434873110c2 0x31d42c28a811365)) (q (w 0x19960d486d5134a 0xa0c1ac831f060d 0x2ab63158930860f 0x48263ac62b13b9) (w 0x1dfc1068315014e 0x31d44a04c878ec6 0xa8c099831098eb 0x5c009803c9937))))))) (q (q (q (q (q (q (w 0x334636a8c749983 0x3132332c1a90cca 0xe1c0538121047e 0xc7c188830f0546) (w 0x218c3ca828306b2 0x21a439888610f56 0x335606082a2989b 0x1dba66bc2830652)) (q (w 0x11c42184cd98912 0x9cc2a7840b0cc6 0x1c743c68725075a 0x63c09087650ece) (w 0x172c1518079014e 0x31341c38311061e 0x1eac1418359063e 0x335c434873110c2))) (q (q (w 0xe2203cc8630f2a 0x132a205c31f02fe 0x1e438044318912 0x2b1c151407986b2) (w 0x12342f4876e8cc7 0x336e2ef89ac8f1b 0x28ce0908a330419 0x23ec66ecbad1215)) (q (w 0x33863c6820c99bf 0x16e2671c4ef0d89 0x210c4b64ce5958a 0x308463180e099cf) (w 0xeac2544c63857a 0x2fc53543ab891a 0x92c50a4ce9891e 0x33b62ef89d499d7)))) (q (q (q (w 0x33be28383dd09b1 0x24ba678c6231279 0x135c2838cf38c52 0x15f42c2893301de) (w 0x33de0778cee99eb 0x2cea67cc6d50351 0x33ee4208ac30356 0x29da67ec4ef0d8a)) (q (w 0xaf43808a7781b2 0x25ba67fc79f10c2 0x142426b8cff01de 0x2b6438089b30afa) (w 0x34063c88ac314aa 0x33f44ee8359109a 0x250417189410506 0x6760ce821099fb))) (q (q (w 0x846246848f0e31 0x19963328cf919f9 0x33e64e2867f1385 0x4c43a087690305) (w 0x58c125845919fb 0xc3c37f87010712 0x1ea452a87b70622 0xd6414187911586)) (q (w 0x340e42682e3063e 0x6a433286d51391 0x34162c284308ccb 0x1c6238dc5e30e35) (w 0x254a1d5c7350756 0x1b544ac4d078bbe 0x6a60d486651a13 0xeae3a083ab13f9))))) (q (q (q (q (w 0xeac332c58919c9 0x339646889090757 0x215c685c79510d9 0x164c58d8aea9a1b) (w 0x344622b84c89a1f 0xeaa550c5931541 0x23a449081a3017e 0x172c66b83270546)) (q (w 0x1e54141832b19c6 0x20544288a551566 0x215c3948a9310b2 0x12aa1d5c551108e) (w 0x842689c48f017e 0x30415384ab0346 0x27f43b18d130242 0xeac17388e91242))) (q (q (w 0x1ca4141832b1526 0x154442388570f2a 0xa8c05f81208757 0x339a68ac28319ae) (w 0x27f43b18d1505b2 0x277c27788e91242 0x148419583ab09be 0x211c42b87950936)) (q (w 0x33d417043ab8aa2 0x2acc1d5893f19c6 0x15f42a8884710ae 0x1c721d5c5890b16) (w 0x135c3c680ef1182 0x1e0c284820d19fe 0x68c3b2876719ca 0x172c66b83271a2a)))) (q (q (q (w 0x2b643ca85210506 0x162c2be86ff0496 0x33963948d130e02 0xa9a673c5091085) (w 0xb8c6724cf58182 0x12ac0c7821099cb 0x1d9c09080c1054e 0x23c445c873b13fa)) (q (w 0x14845498d1319ca 0x215c3ca8729151a 0x92c1888859102a 0xcac14187a9061e) (w 0x1c042c4858b0dfe 0x1544423885114aa 0x345e321820c99cb 0x127c3b3876f0f06))) (q (q (w 0xc9c1518d150346 0x92c3ca82830b96 0x215c290832b15f2 0x2be468a478389be) (w 0x23c445c873b0ece 0xeac67284df0f06 0x1c04125858b0b12 0x2954188830f0dfe)) (q (w 0x215c42887950f52 0xa0c1958551108e 0x345418843ab8a42 0x215c42887950f52) (w 0x293c3c847838506 0x1cd4527c327043a 0x211c37385590ab6 0x1cec3a087670f06)))))) (q (q (q (q (q (w 0x1cd23c1c2830656 0xc442ac8d150ec2 0x1eac66b8327108e 0x218c4308795151a) (w 0xcac3c18aa915f3 0x2fc15347838506 0x1340d3812119cb 0xc3c0cb8643041a)) (q (w 0x1e543b787a90622 0x69e141885710a2 0x236429082e30f05 0x1e0e49b89111132) (w 0xc3c68ccd0b0f59 0x346e141832b0496 0xcac68d8af90dfd 0x2b3448888990506))) (q (q (w 0x31e449b85210f06 0x58c68c83108f07 0x218a566c2830656 0x34663808af99a16) (w 0x24dc3c182e3159a 0xeae0d483590756 0x4823c1c15b0b75 0xa8c39280a70ece)) (q (w 0x23a2566c283064e 0x2b42654d1d8c56 0x18ac4904d1f892a 0x348e077810e9a43) (w 0x34964af8ce7132d 0x26c231ec63d0419 0x349e2be8585197a 0x132a694c687139d)))) (q (q (q (w 0x1b9a695c0a5092a 0x14543684d2d93f2 0x161465e89329a5f 0x15542374d318afa) (w 0x15542c58acc88df 0x211c61383110e02 0x2a3456187ab14aa 0xa0c1958841107e)) (q (w 0x15f422387009a67 0x34d615a85211a4a 0x293a64acc950189 0x2b341884a4f8506) (w 0x218c43087950f56 0x284c4fe8d1b0dfe 0x211c3738555149e 0x16242c582830656))) (q (q (w 0x2be456c8d349a6f 0x2a342848cfe95f3 0xa0c2c28d37132e 0x2334482888d0a42) (w 0x57c2aa8acc9a6b 0x1eac15e88470622 0x21843ca87a1151a 0xcac69a870110c6)) (q (w 0x241444685210506 0x1e543d48c9a959b 0x326e613885710a2 0xcac57c895f159a) (w 0x2be664082e30506 0x34cc69b86c511d1 0x2242640c8470b5e 0x16146408d33997a))))) (q (q (q (q (w 0x14846908d190afa 0x34d63a880c49a33 0x1c04053858b1925 0x1ea452a82a30622) (w 0x324e42b88510f2a 0x1484141832b1a32 0x29c653888809a33 0x211c64085af1152)) (q (w 0x1ce40538d349903 0x1eac52482a30622 0x1c0443188610f2a 0x15545278d211902) (w 0xa0c19588470dce 0xcac68c8c930a42 0x326a640c5210506 0x2342649c2830656))) (q (q (w 0x15f46498d37197a 0x32f44844c9b8b0a 0x16142be8d331936 0x1e7c3d583109937) (w 0x23043b382bd0242 0x34dc39280050066 0x211c2aa8c930506 0x162c19586e7149e)) (q (w 0x29243f58880800b 0x2f450d47eb8d4e 0x242427d8bb719fe 0x326c3f5800511f2) (w 0x1b04141832b0b0a 0x3252002c8470a76 0x29c25c84df1922 0x29241518311017a)))) (q (q (q (w 0x219c3ca87ab102a 0x14380886310c2 0x1b9c29d8555149e 0x324c141832b108e) (w 0x324c6408d0d000b 0x25b23f5caf90a42 0x544184a1b9a4e 0x320605380c495f3)) (q (w 0x33aa3f5c2e30fd5 0x172c18786ff044a 0x20fc56187ab14aa 0x24fa64dc2831082) (w 0x16bc64d86c51502 0xcac42386e70aaa 0x324c45c887911e2 0x161449985890b16))) (q (q (w 0x1bfc05383f29937 0x29541518311061e 0x215c42887950f52 0xcac2c585891936) (w 0x324c45c88f10506 0x2d3c03a820c9937 0x1c943c287670242 0x63c05385550e7a)) (q (w 0x211c188830f0432 0x2a343d585cb0546 0x1c0443188610f2a 0xa0c1958c931936) (w 0xb8264dc87911e2 0x2a1c49f42e19a62 0xb542c2893305c2 0x2a1e2fb82a685c3)))))))) (q (q (q (q (q (q (q (w 0x3145434ceb814e 0x543fe4ceb99d6 0x1ce43a88cea9a33 0xc441878555043a) (w 0x1eac4238c270dce 0x218c4308795151a 0x21e464d82e10e02 0xd643f5893111e2)) (q (w 0x148414181a90656 0x1c9440242e18756 0x1e543d6455d8aba 0xc44402c2a30fd7) (w 0x293c2ae81370282 0xcac42386e7085e 0x1d8c0904c9b8506 0x346c0b18aa699d7))) (q (q (w 0x1c045548133014e 0x295415183110dfe 0x215c42887950f52 0x2364141832b1936) (w 0xd6417189111132 0x14840d482e1126e 0x2b409042e18756 0x2bcc38043ab82be)) (q (w 0x15042c08847154f 0x349e0a581129a37 0x295442d8d370e01 0x243443687910f36) (w 0x324c68d889511aa 0x34ce17081a906b2 0xc443808523108d 0x1e6c3d48a5510b6)))) (q (q (q (w 0x26d41ac886d0f22 0xa0c0d4832b1a66 0xd6468d4d3385c2 0x34cc69bc937126a) (w 0x305a699c2e10352 0xb8c6994c178aa2 0xb8617081a91a6e 0xd9c4fe866b1425)) (q (w 0x23d445e887d06d2 0x1a4456b89509a67 0x18b4509894713fa 0x23d445e887d0cd6) (w 0x1c044a5858b0cfa 0xcbc6998ad90dfe 0x1ba43728665065a 0x21245468a55102a))) (q (q (w 0x338c2778841107e 0x254a699c94f0aa2 0x154454b4d378db2 0x202a69dc94f1a73) (w 0x23dc0098017002a 0x250c1448cfe9a7b 0x15f469fcce70a12 0x295456c87011296)) (q (w 0xd6469d8851151a 0x253c4948d3312ae 0x252c2be8ce69a67 0x2a5a69dcad90e02) (w 0x350e4308d41951a 0x255c2a883591a76 0x351616e89429a77 0x34cc4a789291a76))))) (q (q (q (q (w 0x2dac4a74d3398b6 0x1b9a69dcd43129a 0xa440904d438cda 0x28526a3c30f0626) (w 0x16e4332832d0852 0xd9c1b486e90dca 0xb8464444298e02 0x352e1448b569a93)) (q (w 0x233c2c28a811295 0x34cc4a48d49129e 0x2522540c2e10352 0xeac57f4ca7994e) (w 0x1b4414482d5057a 0x23d443e87350ec2 0x1b461b285570aaa 0xcb4373821d061d))) (q (q (w 0x2bfc28a86d095ff 0x329c4a1828906ca 0x1e8454687ab1a82 0x3524540886310c2) (w 0x34cc4a4894f0a42 0x34ea368c2e10352 0x253c368894d0a82 0x27720d4c1a905c2)) (q (w 0x68c15242e18daa 0x13bc67d8cb28da3 0x329e36a88ec9503 0x284a659c77f0419) (w 0x2a044de4cfb885e 0x2a062c089351332 0x34ce42488151921 0xc3c05f816307e5)))) (q (q (q (w 0xfce14182a30622 0x18ac69dc6d51269 0x27726a4cc750b02 0x1b126a4cd4911de) (w 0x7743054d339a66 0x353e1ef86089a9b 0x233a6a8c0df09a1 0x4642974d499a92)) (q (w 0x35266a48c789aa7 0x1e3a6aac2e3088d 0x9cc06287558eaa 0x87c08c811d047e) (w 0xc4418783870546 0x311c1ac831f1676 0x1eac43187950506 0x355e434873110c2))) (q (q (w 0x355a2d3c4650b4d 0x126c31589350c46 0x354a668cd4919a2 0x2a7c49f4d538a86) (w 0x1cbc4ee4d5799a2 0x1b12397cd5719a2 0x18ac49884ef188e 0xc42668c8631566)) (q (w 0x33441704d578756 0x2a7a6accd490e5e 0x334449f8d591502 0x1cbe63c872f1a92) (w 0x6a439786e10e21 0x2a0667389b28e5f 0x2a0263cc31d0545 0xc1a540c57d0b0a)))))) (q (q (q (q (q (w 0x340450587ab0f6a 0x25bc16c82bd19fe 0x13ec3e980d9197a 0x2aa42be858b1366) (w 0x126c141870115b2 0x1b546aa892511da 0x1cbc24d852106b2 0x121e22e8486860f)) (q (w 0x258a668cb6b1375 0x1e8465e80d9057a 0x160450e87b90fa6 0x9c438083870afa) (w 0x33441ac831f05c6 0x6a439787070506 0x1c5465d820c99a3 0x3526062874d0efa))) (q (q (w 0x60413380a70346 0x172c188830f064e 0xb8c1c483870546 0x23944528359063e) (w 0x35663d582831376 0x327a6adc515170d 0x35641ac8c9f863e 0x218443487950e62)) (q (w 0x6a43838cd110c6 0x2c12668c49b0e5e 0x139c26585bf01b2 0x99c6a44b058922) (w 0xe1c0d18119023a 0xa8c193830f0622 0x1e543d587310b96 0x1c04431886110d2)))) (q (q (q (w 0x16041ac831f05c6 0x334447688ad137e 0xc1e141849b060e 0x2ffa668c5051405) (w 0x14245d54d5985ee 0x33344dd4bab81de 0x243464389fc999b 0x1604342867f11aa)) (q (w 0x2aa409981a302c6 0xc9c18887010dfe 0x1eac52a82a30b96 0x1ee43db87b50f2a) (w 0xc7c1718271070e 0x1c1c36a8ccd06b2 0x12242644c878506 0x33fc3d583f2999b))) (q (q (w 0x335c4b78c4d1412 0x26cc6808a810a12 0x16042c585890b0a 0xd6418f82e3153e) (w 0x321c4768925134a 0x1cbc14181a9060e 0x64c10c8d48860f 0x2e5c2e582a3048e)) (q (w 0x47408c830f05ae 0xc7c1ac87ab0622 0xdd42d34a818506 0x32f465780ef09b2) (w 0x24bc2398b051266 0x24ac17b8bc10086 0x145436a89351502 0x219c3ca8b19102a))))) (q (q (q (q (w 0x21e4380886310c2 0xd64383893d1172 0xc1c0d4872f1282 0x160469d43758936) (w 0xdd6183894106ea 0x1d9406f82d71a29 0x65c38c871d0eb6 0x10c43b7839902be)) (q (w 0x138424484c91a3e 0x2c643ca831f0506 0x217e67b885e8b4f 0x172c205821900f1) (w 0x21a439888630f2a 0x1c0443087ab061e 0x1e6141831f06b2 0x43c08881470311))) (q (q (w 0x3bc42f85a50086 0xb5416b892b19ce 0x169c49980790a12 0x22e443c88f10a42) (w 0x1eac187831110c6 0x1c04141831f10c2 0x330c5ff407986b2 0x1d6c62c84e101c2)) (q (w 0x65c497839b0e32 0x46c3b78b9b0a5a 0x24d4245853d023a 0x2054188830f00f2) (w 0x219c3d087ab0f86 0xa0c380886310c2 0x1c1c49e88b910f2 0x1bfa03cc31f06b2)))) (q (q (q (w 0x17e466b83f310d2 0x33fc15e8ac30f56 0x135c49580d905ae 0x1614499850919ce) (w 0x1e42be85810b12 0xd6418f83751262 0xc1c4a088f11172 0x1e639782830352)) (q (w 0x1b32183c6191399 0xcac58143758a2a 0x211c5d785b88b4f 0x8c01282a690bf) (w 0x2c0e5468cfe9503 0x1c02582c4930991 0x126c1ac8d1b1aaa 0xa8c1368310972f))) (q (q (w 0x215c42887950f52 0xd641718c93000a 0x126c5cb85810b16 0x1e4195872f0506) (w 0x9b657082a2800b 0x2e5e47c8ce71211 0x33d25d7cae1108d 0x123c10881210346)) (q (w 0x27f43c28767034e 0x1e54540807b0e76 0xc3c125831110ae 0x69e14188510f52) (w 0x23441618ce71181 0x3492540c033006a 0x1c0456c8acd0afa 0x266417184471926))))))) (q (q (q (q (q (w 0x21145cb4acd9a36 0x15f454081a7012e 0x2b6455486ff02c6 0x295439883110e02) (w 0x214442d87a10f52 0x2b342a8884710ae 0xa0c00283591a36 0x1603c832b0e5e)) (q (w 0xcac0d3c85310c1 0x111c16a8374908b 0x1ed41c444478936 0xaf43f38a0b0b66) (w 0x364698892b05ae 0x2b642be89330fa6 0xd6468d84470e02 0x1e4195872f0506))) (q (q (w 0x339c4954447800a 0x27f43b18d1505ae 0x58c125857d1266 0x1c0456c8aa90dfe) (w 0xd6468d8311061e 0x21443ca87a914aa 0x24c42a8884710ae 0x1447888b9088e)) (q (w 0x1cbc14180790656 0x27f433f8cb2800b 0x1bfc0d181630496 0x339438d40799552) (w 0x69c38044478356 0x1e5415141a78656 0xc4405e88048e5f 0xa0c29d8523176e)))) (q (q (q (w 0x18f60cb863c900b 0x24dc48888d91a05 0x13f425c4005800a 0x2a0605280e090a7) (w 0x3222566c48b0951 0x189c4944b97800a 0x1c1c626c9551783 0x140d48959172e)) (q (w 0xcb433486e68353 0x2fb423787348cd3 0xcbc3744c599026 0x2d3c69b4c878aae) (w 0x2a5c2a0894d064a 0x253c3808861151a 0x351469f4c8986b2 0x330e07c86cc9927))) (q (q (w 0x252427d8bb70fa6 0x324a3e9c53b0aa2 0x1f4c54b8a8d19ce 0x32242be85851296) (w 0x253c0d48b9706b2 0x280a0d4c0051252 0x18ac4ec47d389fe 0x2e5e18f8cb09407)) (q (w 0x172c1888079061d 0x1e543d58a55064e 0x1e63dc87b70f6a 0x12a2501c6271405) (w 0x1b544dd4c898a8a 0xa0c1948cf49927 0x32c623685da8653 0x1f6a672c0530fc5))))) (q (q (q (q (w 0x15a425c4cf58bca 0x27405085d89a03 0x34562ef87489a07 0x27405084010bb5) (w 0x223c2b484be8803 0x340a68dc02b005e 0x51c2ed44018802 0xd9c34286fe9a07)) (q (w 0x1e603c8b969a63 0x33025cbc5df0edd 0x24fa69bc5a10b3e 0x1b1a678ca0319e2) (w 0x138c2654d3b8a2e 0x351638d87489a7f 0x12e23a5c74b0b2d 0x35144fe4d498abe))) (q (q (w 0x190c0cb8cb29a8b 0x92c135874913fa 0xc4437f83870a52 0x1ea452a87b7061e) (w 0x164442687911586 0xa0c36a89bb0b1e 0xc7c1ac891d11ca 0x1e2135c62705c6)) (q (w 0x276c1ac831f05c6 0x2a7c13588ed124a 0x122449840798506 0x190e38486c684d7) (w 0x298c3c34a9f8a36 0x25026aac4ad1967 0x6a46788079153e 0x47408c80c480f3)))) (q (q (q (w 0x357e3d7885a9abb 0x358642887bd0a59 0x358e2a5854d192d 0x34c26b2c53b108d) (w 0x284c3d789fd10d2 0x148c2a5854d0622 0xcac14188470cd2 0x342a291c5910b1e)) (q (w 0xd64380886305c6 0x163440289ae9a17 0x229419588471936 0x16b468689a1123a) (w 0x92c4fe480585c6 0xc4437f8aa902c6 0x1e443d48a55061e 0x156c5278a1310da))) (q (q (w 0xa0c42386e70ab2 0x1e14670486d8656 0x92c37b807b0e3a 0x2aa40d180bf02c6) (w 0xc9c18783110dfe 0x1ea452a8a310546 0x21b442b88510f2a 0x2014171832b0506)) (q (w 0xd6448e88a511ca 0x1572193c6271a16 0xc443338805826e 0x211c37386690a46) (w 0xcac1418a8d0f56 0xa47 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,188421),(2,1008905283852263477),(5,462800470075123735924257449099875437682692),(9,927837191354343568),(10,927837191689978000),(11,927848737300267152),(14,1080970574069645424),(16,6789190041979644567688),(24,106663500726279),(28,106663500726409),(29,873787398286360708),(30,873790147803627652),(31,896322989347455108),(33,13423149193),(41,15089778950057228369924),(47,1135030266031153285),(60,8855247895680810180661),(61,14942214005766452543494),(65,873787398823231620),(66,873794545850138756),(67,932351786366419076),(71,106663500726277),(97,1243022086335799314),(98,1243039678521843730),(107,954862087519248530),(111,1252030385236402194),(112,1252047977422446610),(113,128651249950725),(123,963870386419851410),(167,118761551593629),(193,1297089471455674396),(196,123156108132508),(204,130869835760325128897200163),(206,837765199746654375),(211,4612194976866488508469),(212,123157383282747),(215,10773132750418941878306),(220,94569275629730),(221,98967590576290),(226,2089281327771555914135819929124868),(228,10847144907794660253730),(229,1693419986855059509),(230,118211795796151),(239,819750800968704162),(240,1035923583082487970),(241,1035927981531652258),(264,14499523693536048365572),(265,842268799374024866),(276,131955623100457),(309,954855485818429480),(310,14056689230934203318292),(313,11216124826914795126824),(314,206716306915383),(318,97318457409704),(319,131953275027628),(347,128657424294033),(368,136354139701368),(384,9150544428997608276117),(387,131956831289385),(403,75264487721544686305189929),(404,11363577187812560371741),(441,12819316918),(442,16711852216),(446,132506654990534),(462,126034132625999394608021571),(469,1270064574820999191),(474,11953868503918762827842),(478,112163609419970),(479,116561924366530),(487,12027736546106405347394),(488,12027736550504854519879),(497,963883583378350274),(498,1035941177416278210),(499,1035945575865442498),(502,106389051217826614434390085),(503,14832844945),(504,106389051217826615441039431),(505,1925044882429983957060518835195988198909772343714011807750),(506,130857387474983),(508,8302007728900203421846),(512,140752589619345),(517,96717644516776249878028319),(525,128656686538949),(527,132506923622598),(532,34897589212001371770251855124657055967998608719876),(536,12617996333166656921622),(542,1067476271016558792),(547,65304572520229736636910210005596160004),(548,1076477972109123778),(557,128452427041132916654030918),(567,106390084249006641569701961),(570,12396716465226540220488),(578,1008921229322191048),(579,1080987069898653895),(588,119989245278008415965200388),(655,25637150814),(657,4649875533854388181259813406374039020319588356),(667,229256563884124),(686,1947341606001797778061369811271684),(694,9335065932720770252932),(695,9335047913924214259844),(698,118207634612278),(700,14832246870),(701,16711917713),(723,1711436585461309493),(728,11806416140821370101792),(739,130857387548873),(741,11363464597822077575204),(761,37726237701609613682603340368872850858710633857028),(764,3547447),(781,9445746397715199762592),(791,101714556780584),(792,1153054011597389999),(798,10994750414719189090347),(801,139104932864216),(817,11843079942089057124372),(818,14094897792715420532815),(820,1711436585461309485),(825,8892398125842777112708),(851,8053252101),(863,237501088940082),(872,93089354384380972715237396),(891,14610172612439680614406),(906,14351864145614343290884),(907,16107315273),(908,14499438098204019703812),(909,1769969080590188548),(910,14647012050793696116740),(911,828762948092846230),(912,14794586003383372529668),(913,14942159955973048942596),(914,14794631044877875544068),(915,15089787958356128956422),(916,3449173),(917,210014305083486),(918,1121523313090568337),(919,15532428756830967447572),(920,3547457),(921,193134968324319695793813585926),(922,14315015698961427202052),(923,517249969158873018266992701427225173475332),(924,14610163604140780027908),(925,14794640053176776130566),(926,14942204997467551956996),(927,129660910084843282132140099),(928,14351918195407746891782),(929,116561655308372),(930,4058707082965424947270),(931,127243058445614023782727747),(932,227055728476210),(933,1947346557762028715567063146561542),(935,3219733),(936,3252501),(938,2498837),(939,3350805),(940,3186967),(942,3252503),(944,3186971),(945,3219739),(951,231453774987314),(953,3186983),(954,100616455241791),(957,13423149159),(958,3186987),(959,3219755),(961,106389051217826615440957471),(963,235302065684530),(966,1896074272699867186),(969,15436677288),(970,3449141),(972,16107765928),(973,3547445),(974,11275477105),(976,3449143),(978,14832246886),(980,3383611),(981,3416379),(983,3547451),(985,106663500726289),(989,1950092727538876448),(990,3383643),(991,3514711),(992,3514715),(993,3416411),(994,2711877),(995,3252549),(997,3187015),(998,3252551),(1000,13422862377),(1001,1040455223880638665),(1002,3219787),(1005,229254751731762),(1006,106663500726417),(1011,4612100383681657872406),(1012,14765695109),(1013,2580789),(1014,128657424261157),(1016,12654903335411828588576),(1018,37783101241497370002866249),(1019,981891382267494490),(1021,873800593164091450),(1022,873790697559441448),(1024,1035934577795940454),(1026,1947341606001797778061369744162820),(1027,3187039),(1029,873797294629208116),(1030,1531290399598616581),(1034,3514721),(1035,900826588974825544),(1037,3416421),(1038,3449189),(1039,106389051208818866430599248),(1040,12544200349672563974212),(1041,471007290016598431900160068959539839950901),(1042,3416427),(1045,1053948976305422442),(1048,1116999371088609400),(1049,1008912980031717472),(1050,1135013769598091388),(1051,873798394140835894),(1052,954869784503271508),(1053,963876983758012502),(1054,3800452668132514504777),(1057,122060287959223),(1058,1724947384343420981),(1059,1711436584052023349),(1062,169328750534697),(1063,828761848514101396),(1065,120960709206164),(1066,959367887847751827),(1070,208922041360443),(1071,309514329740872988889262284853),(1083,1121498024120860724),(1091,8781690617263169880196),(1099,9150593984536293089332),(1105,968378385838825619),(1111,1004420376862843026),(1114,67708074110153092001579140),(1115,12349513861),(1117,1008928926440472751),(1119,210013029621815),(1121,131957099831405),(1123,210019204644958),(1125,208915598762043),(1127,25636356155),(1129,7969961820425911681156),(1131,1053942376752324662),(1133,126458199482454),(1135,11806479191216354689072),(1137,11806479189566885912624),(1139,1004421478052601992),(1141,11437260581316170539046),(1143,1139547060199948383),(1159,981897980142665818),(1263,1117015867253227609),(1264,16644964582),(1265,136355549855864),(1266,100067638714425),(1267,7896107283536841220150),(1268,1008923977697927257),(1269,819747499278802998),(1270,905324691513983140),(1271,113648177637759680863010872),(1272,131956428709984),(1273,127006882062505),(1274,1040449724912951465),(1275,118761685827767),(1276,3121509),(1277,207266331328604),(1278,14462598659850004201478),(1279,1582191371073917402547305542893572),(1280,1008922878186094661),(1281,16644964393),(1282,208915598770229),(1283,208915598811189),(1284,210014103363639),(1285,3383607),(1286,12629004730223369785420599748915675140),(1287,1541626551262151142884897198227460),(1288,11252856182725641633796),(1289,14499483139698522718212),(1290,1582216129875072045039775274549252),(1291,3137877),(1292,131956832206944),(1293,9150544393257775521846),(1294,123159933796447),(1295,3481957),(1296,123158725009504),(1297,12544457057050414456914),(1298,1630363545428901930),(1299,1076469725167599760),(1300,3121515),(1301,563010433742094389),(1302,1630371791967707210),(1303,1630365194897940522),(1304,11363757331797856657444),(1305,17614096474918247351157474233877225490),(1306,127008023060646),(1307,136905372737752),(1308,136905372737751),(1309,1121496924677259414),(1310,116554340130821),(1311,1040449725718405270),(1312,1531273906991308805),(1313,4058562950183015301158),(1314,3137879),(1315,126458199416918),(1316,1387139475112869893),(1317,1387141124581662725),(1318,76473450434700799750308000),(1320,140754200305877),(1321,1711436584387829820),(1322,3383679),(1323,3137913),(1324,25300942910),(1325,136903694655657),(1326,3416405),(1327,1085497266528452719),(1328,267424670415232505818739146772),(1329,3514709),(1330,824258248953872534),(1331,210564597612600),(1332,9445818460257039810735),(1333,36573400640615597048528916),(1334,15436029957),(1335,121510263562434),(1336,819721658540924933),(1337,15503507567),(1338,1121515610670022728),(1339,118761684983831),(1340,210013231210558),(1341,136903493034036),(1342,3137851),(1343,140754200223945),(1344,1252047977422446613),(1345,1040432681274646678),(1346,136903694672053),(1347,11363685274753373192212),(1348,1121523313090568342),(1349,136903627808952),(1350,3416445),(1351,3121529),(1352,1040453574143271062),(1353,12544348973408136634373),(1354,169881123831858),(1355,208915598639163),(1356,1121500773102297238),(1357,136354072313897),(1358,140754199961781),(1359,16980582625),(1360,14094852751771008909391),(1361,4464548963385917030456),(1362,136903493492920),(1363,25569247294),(1364,25636233278),(1365,132506655056079),(1366,116559507824724),(1367,3088705),(1368,2498843),(1369,3449209),(1370,1117010918443516017),(1371,2629943),(1372,990910679573176521),(1373,8523395679932774949014),(1374,132506654728355),(1375,9335137999109827461252),(1376,1013430327178879126),(1377,3416373),(1378,25636249679),(1379,2629941),(1380,1720433887635169342),(1381,17181909173),(1382,12544200351321898524740),(1383,927846537807249552),(1384,14130642861308324216864),(1385,1040432131384615062),(1386,8523224525002375504008),(1387,130857387614409),(1388,210013231177790),(1389,130857387352233),(1390,210564866211932),(1391,3121493),(1392,3121461),(1393,169882935853116),(1394,13909268418326325510214),(1395,16711614553),(1396,136903694672041),(1397,210013633888335),(1398,15238163658893807714398),(1399,6752323574330410852500),(1400,208915598811228),(1401,3137917),(1402,1035941177416278213),(1403,2892117),(1404,614080526323379183558149144696),(1405,94905288805022433649508378),(1406,8523368657784785150088),(1407,114859537981652103437107245),(1408,14228742341),(1409,115158154280041279920726066),(1410,12617996333166656798787),(1411,16711868600),(1412,16711868597),(1413,470968576149796767899684002923542193684484),(1414,2271904730338006148787891343589382),(1415,16711876789),(1416,3383639),(1417,140754200232117),(1418,15973802023),(1419,12581102845019237793862),(1420,3449175),(1421,14130629347210840129606),(1422,31133418919791602369634366),(1423,25636356151),(1424,13909259411126936551492),(1425,25636487223),(1426,210013231177783),(1427,13422960753),(1428,208915598639157),(1429,14056698238133592277014),(1430,140753327235193),(1431,208915598762076),(1432,103366958029716727928602697),(1433,13422960761),(1434,1013429222901751894),(1435,12544222869869992517705),(1436,1040435979809530006),(1437,1387175209643450404),(1438,15436226681),(1439,11806195462790361554976),(1440,1139533315634217118),(1441,11437260579666835972118),(1442,29622150964808873643917362),(1443,15503769711),(1444,210022224674910),(1445,136903493329041),(1446,1724210337328127398455371941068804),(1447,208915598762044),(1448,8043757814362546061384),(1449,139104932995256),(1450,16644186153),(1451,11437247068867953836054),(1452,117571246064808974679588868),(1453,206720602153048),(1454,1040453574143418569),(1455,1121496923871936657),(1456,1535796199658586172),(1457,1396146674501828646),(1458,210014103674967),(1459,1720437187243941975),(1460,3088727),(1461,210013231210555),(1462,16644186225),(1463,14698029114),(1464,141304224555153),(1465,23019241566),(1466,127006882062499),(1467,12544200349672563974164),(1468,12986944727638820446288),(1469,140754199945385),(1470,15705358435),(1471,11363464596172608708628),(1472,232760535926521445027263594516),(1473,208919893876828),(1474,118757323317305),(1475,16711876791),(1476,116561655160916),(1477,106389051217826615440957501),(1478,7969961814929762943112),(1479,12544457057050213105732),(1480,25636487227),(1481,14130620340011451170884),(1482,3137847),(1483,231454378967090),(1484,106389641527148872808980553),(1485,106389641527148872808964169),(1486,136903627710648),(1487,563000534647611414),(1488,968391027604791353),(1489,15436226673),(1490,11363464596172743024676),(1491,118760746303633),(1492,25300811835),(1493,1121514516997472392),(1494,136903627563153),(1495,1391681010508718133),(1496,37782510954696409776357408),(1497,25569378398),(1498,563010433809367132),(1499,1121517267924459668),(1500,210564866080828),(1501,7969952807730373984392),(1502,102266795630643),(1503,37782326334113491792052265),(1504,98967321714740),(1505,14056914439506498437162),(1506,968384434159100025),(1507,1711436585461702748),(1508,126453568970825),(1509,14130642861308592717856),(1510,92368708509769),(1511,25637543998),(1512,130857387237539),(1513,15771770938),(1514,851282596235452572),(1515,1085494513521107053),(1516,139102851514458),(1517,14497259653),(1518,1396148323836420134),(1519,1396148323769196582),(1520,1053944575775555645),(1521,12544222869869724082244),(1522,122608365813934),(1523,112712626946228),(1524,210012559884319),(1525,210012559826975),(1526,15495828025202067570717),(1527,1040435979809480854),(1528,1414163272303042586),(1529,1040435979876753577),(1530,126458065264724),(1531,981901272838471763),(1532,131955623256148),(1533,210013902397534),(1534,1720433888440623195),(1535,16711753912),(1536,4612231013361833705528),(1537,972891882211803305),(1538,1711436585126076507),(1539,1121506819476553878),(1540,15973802055),(1541,15503056967),(1542,116560313409685),(1543,140754200109240),(1544,11363865418738669363250),(1545,11437233557518980358191),(1546,563012083009699932),(1547,981901275388715101),(1548,1711436585461702716),(1549,1540281106246066246),(1550,210013230972959),(1551,210013230915615),(1552,11437481256048577101871),(1553,981901273375367252),(1554,1711436584051974173),(1555,1711436584387518493),(1556,963886874597425235),(1557,116561655242836),(1558,131955623403604),(1559,15532428756830967447588),(1560,131956832108628),(1561,4464607515128942485560),(1562,7969898764534040232084),(1563,231455318540344),(1564,209465085984824),(1565,210014103330863),(1566,8523409190181431484612),(1567,972891882211819689),(1568,7969898764534040232086),(1569,140754200109225),(1570,1747442836787339282),(1571,98967321780281),(1572,12617996334815991488534),(1573,1582156708752669828941468838002694),(1574,131953476304948),(1575,102265856663610),(1576,8265123247402617921620),(1577,119858042708058),(1578,15385620503041577467954),(1579,117659019452502),(1580,69792339663148629916429328440216387588),(1581,98967321780276),(1582,126458065084500),(1583,12544200349672429731917),(1584,12544222867670566584397),(1585,3456766605433942619774236396823993001365864454),(1586,20942507913497427014794476456957844914626953245616487215972356),(1587,252562438029986288850331385860),(1588,441397847418904617),(1589,139103254110304),(1590,17181909175),(1591,210563054059570),(1592,3615985221895981555762),(1593,27918057531),(1594,138555109474428),(1595,1582171564033141253508066162376710),(1596,11364045560524539576340),(1597,27918188638),(1598,1878054926186668085),(1599,481941791286378546),(1600,1243039678521892885),(1601,17181909193),(1602,126455112474726),(1603,1711436584387567645),(1604,102762052371028396944760900),(1605,140754200109239),(1606,131953878057001),(1607,11363464595622852968468),(1608,1585320401457315857),(1609,139104327958618),(1610,207996897813956154959459385348),(1611,1582216135013560243774555336785924),(1612,441404446032224306),(1614,123875410563966681466545386598760192196612),(1615,11806425148020826218537),(1616,3137857),(1617,104465954168855),(1618,140754200232119),(1619,14697857031),(1620,1008922878186037335),(1621,15827743316089871466576),(1622,13023815695588878073924),(1623,118210252177591),(1624,9445746396616224669777),(1625,187473309876274),(1626,8523404688231541416137),(1627,120960709206212),(1628,1878054926790713394),(1629,1878059874593038386),(1630,122060220833975),(1631,4665206772184756009858194104090628),(1632,62266099929281262238433412),(1633,136903694409877),(1634,140754200223928),(1635,119860189937705),(1636,106389051217824416216490057),(1637,14351949740946371952644),(1638,12617996333166656921670),(1639,15532572889613377093705),(1640,1121523315708190921),(1641,118780540864369113610452996),(1642,93090424327065744601137181),(1643,11363577187812761837597),(1644,1896069325031907378),(1645,128657222557782),(1646,136901479768150),(1647,136898929147958),(1649,1693419986855043128),(1650,12433447803443052937220),(1651,136904097587383),(1652,36573400640615595303673875),(1653,14499546182396724600850),(1654,136355146301539),(1655,127008023060630),(1656,16644964520),(1657,109962438058024),(1658,1878059875398467634),(1659,127008023060663),(1660,1080992568462663776),(1661,118780983586204341577580548),(1662,237708063293524588113007083526),(1663,125736255201669285199405106),(1664,1139534415280119956),(1665,77379554481080115716661397),(1666,12618009843965539033110),(1667,128654940856372),(1668,120408603852852),(1671,3800425643785635618886),(1672,103367253177621907281428559),(1673,12544200349672429494291),(1674,227056332455986),(1675,90069069184355891866329122),(1676,510089935508051612032952303656),(1677,1139534415279464532),(1678,16643334151),(1679,12617996333166656446483),(1680,16643334161),(1681,7969961814929762844808),(1682,9187478464378637549622),(1683,8154433759264740901000),(1684,1117019159479050347),(1685,12617996333166656397331),(1686,196271215050812),(1687,140754200207544),(1688,210014304690223),(1689,4464548966684518973457),(1690,1787975233433673746),(1691,557140423225748309131459166340),(1692,1711436584387780667),(1693,140754200305865),(1694,927840490963058740),(1695,103366625956796554162020374),(1696,229256563753019),(1697,208915598377005),(1698,68623058633117540774133881577303752708),(1699,6369374840931900075437192479227932),(1700,1013430327178862740),(1701,1396148323836420118),(1702,130857387352239),(1703,130857387614403),(1704,6937272407523680820169070895939602),(1705,104575662488404121520398365),(1706,29621929590366440528429076),(1707,6369374840931900075437193016082455),(1708,16711753911),(1709,16711852215),(1710,10183012602437211217941),(1711,3121467),(1712,14056842373115293614154),(1713,20771073923561113647448597567545327620),(1714,1711489362824749109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474192,get4 s2474192 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474192 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x280a223c44713f9 0xc9e03c81a9064e 0x1d1634183c70e89 0x8660c782190419) (w 0xa9c05381330189 0x1ec3a987850432 0xc3c18881630e76 0x215c42887950f52)) (q (w 0x1bfc554867f0b4e 0x69c29188611a62 0x23c419582830b5a 0x10c20d3c8b910f2) (w 0x1c6c3b7452389ca 0xca405f81210916 0x1d9c3c28219054e 0x58c39d807b13fa))) (q (q (w 0x1e543d4830f0622 0x19fc2d3885710a2 0x1c0469886ff1552 0xcac14181a7108a) (w 0xd6445c887911e2 0x6a403c8327127a 0x15a42af89be80f3 0xc9e245852e834f)) (q (w 0x12fa194c58f0df9 0x182a2d3c02b005e 0x163c57548458d2a 0x5400b803a90db) (w 0x293e02084029407 0x326e0eb82f503f1 0x338615e824d057d 0x1f6a685c2f10595)))) (q (q (q (w 0x350a686c5e3050a 0x6945064d678676 0x178c142876e941b 0x5400988329ad3) (w 0x10841da48339226 0x35b635d82a09ad7 0xd7c1408b2b1409 0x91c0c9820a9657)) (q (w 0xf9e1cf83e69adf 0x1afa6b8c4830809 0xd2c0334d738bf2 0xf344ff4d758692) (w 0x34c1564d778796 0x35ee27b84b89af3 0x35f633683370dd9 0x6226bfc585118d))) (q (q (w 0x1b543fb4d8182de 0xbfc3e887fc9b07 0x3408581090a3a 0xac0148011001e) (w 0x1f0c41184c88fa3 0x21843948b190ede 0x13842448b2510c6 0x1d2442848238b0a)) (q (w 0x3f408387d09b0b 0xecc1d68a0e81fb 0x100c2438406820f 0x43c0b58188890f) (w 0x163458f47d18226 0x362630988009b0f 0x726c5c51b0d99 0x1ff26c6c70d0c4e))))) (q (q (q (q (w 0x362400e4d8f8c4e 0xac0148d229b13 0x364617f86ca9a47 0x7e40fe825304fd) (w 0x17602e8029005a 0x364e2f085e30e29 0x1824306869b03bd 0x3640be810883bf)) (q (w 0x365e691883a9b2b 0x222a6ccc483080d 0x17bc2544d9b8c52 0x2b5a6ceca5d0fb6) (w 0x18ac3fe4d9f8d2a 0x2a346ce86e49b43 0xa426f810a9b3b 0x368e0be80d90056))) (q (q (w 0x36963628a8f1651 0x14ec2a887e91071 0x1fa6008800f001a 0xdae1b58c210dfd) (w 0x369e0d683310541 0x1d126d4c57f1731 0x7dc43d47458b26 0x50c09f8b769b57)) (q (w 0x4f409c8b769b5b 0xe1a6d6cdad0712 0x307209dc38d0276 0xd5c2054daf86d2) (w 0x102e309801c86af 0x132a6d8c749107d 0x161c3c14db381ba 0x2a3e5478ce28f07)))) (q (q (q (w 0x3002209c3950825 0x14646cd4db58cae 0x20e42878d1a9b37 0x346e0068011001e) (w 0x1b126dbc4df17b5 0x1c943d84db989ca 0x36ee2f682a48f63 0x36f63628b690999)) (q (w 0xdb415e81670e01 0x36fe345874086db 0x1b9a6e0c67f145d 0x14043214dc384da) (w 0x20d436b87fa9b8b 0x3c0068335063e 0xd7c15e4dc78022 0x1fa63f4889a9b93))) (q (q (w 0x1e546e5c8571651 0x2aa43a54dcd8546 0xeb438e4dcf8e02 0x1dbc2f682a09ba3) (w 0xcd459488570f2a 0x37560b580f69ba7 0xa4006810f0226 0xb5c6e94dd78056)) (q (w 0x169c29d88830502 0x169c2af87f70922 0x126c2878d1b106a 0x169e008800f001a) (w 0xbe01780291b31 0x188c31488a7102e 0x20c4008800f001a 0x229e008800f001a)))))) (q (q (q (q (q (w 0xa0416b80d91b91 0x19fc37f4d1b9106 0xb5c1aa8b3e9b33 0x164c1e384c8967f) (w 0x1b1455783889b93 0xb40f48daa955f 0x36ae13281bd0052 0xaf266ac33319a9)) (q (w 0xa0416b835d01ba 0x20c46cd88a686bb 0x229e008800f001a 0xe1a6cdc335070d) (w 0xaec3d087b91b8e 0xb5c1ad82670382 0xbfc3fe88830502 0x229c260851b1bae))) (q (q (w 0x371e008800f001a 0x2ca26e9ca9f114d 0x2a9e2a3858d154e 0xa8415d81e71b35) (w 0x79e3ca87a10e62 0xa0416b886310d2 0x1a4a6ecc33506be 0x1edc3c68a8d140e)) (q (w 0x1c640be83890f72 0xaf468d80db0216 0xb5c0158029003e 0x27f437f83350502) (w 0x2aa45f5807b105a 0x21d4437835f1bb2 0x1ff444181c3037e 0x342608dd705fe)))) (q (q (q (w 0x1f6a3c6c011001e 0x7c3cf8ac3088e 0x111e43a886f066a 0x2fac223878d0575) (w 0x374c41a8dd91552 0x220c14082d706be 0x1ff42d3888f0912 0x130428d8dd705fe)) (q (w 0x44007800d114e 0x13c436244479b8e 0x9140ae8a148b4f 0x2aa4112842f027a) (w 0x366c1c487010dfe 0x218c5028b290542 0x1e845468ac30f72 0x21d4437801f0f3e))) (q (q (w 0x294631478d866a 0xa8c37f8aa906da 0x1ee43da879514aa 0x364085817d0712) (w 0xa41af878d057a 0xb5c43a886f0056 0x20ec28188830502 0x374c41a8335088e)) (q (w 0x111e006800f0022 0x20fc5058dab0575 0x42c28488310d8a 0x3c00680d91b46) (w 0xa0401580290022 0x220c16b8389070e 0x13f45ed478d8e62 0x1f9c3c6885a905b))))) (q (q (q (q (w 0x62419a87e90dd2 0x220c1af844700b6 0x1bfc5548c628f1b 0x20fc52a8a0b183e) (w 0x142441886c519d2 0x44007800d09be 0x1304140887510de 0x1c042c08d828fcf)) (q (w 0x36415e87a110c6 0xb5c01580290216 0x226c02d81890502 0x20d4441835f088e) (w 0x3400780110f1a 0x27f41988cd28f1b 0x2aa42d98c210712 0x1cc460f87010dfe))) (q (q (w 0x20fc4258a551416 0x14243f388310d8a 0x7c006878d09be 0x21d44378011001e) (w 0x111c44d828105ae 0xa8a3c6c88306be 0x27f405f8cd30662 0x21d4437801f18c6)) (q (w 0x2b0c1af84471136 0x282c1408c211082 0x1fa644182d7107e 0x1f9a453c5511651) (w 0x307c37f8aa90fd2 0x111c44d84c105ae 0x20fc52a888306be 0x1e3441688388fcf)))) (q (q (q (w 0x1e36008800f001a 0x1fa60858d8109ad 0x16c015802909fa 0xac01487e8905b) (w 0x111c3c680ed00b6 0xb5c3f386c48fd3 0x1e34076882d111e 0x142441884df088e)) (q (w 0x44007800d0fd2 0x1544423478d9106 0x1fa60ea860e8fcf 0xe1a416c1a50541) (w 0x87e19882a1043e 0x223a5edc51517b5 0x20d402f87f7154e 0x3c00686d70dba))) (q (q (w 0x2954592405f8022 0x1b1468dc83f19d3 0x218c5924d819062 0x36026d1c7a11b07) (w 0x44007800d01fa 0x111c44d888305ae 0x3f626f878d1126 0x226c3c68d1b1125)) (q (w 0x226a68dc883088e 0x220c3c68893164a 0x1b743fd4d81888e 0x36044348731167e) (w 0xaf406c810902fa 0xd7c16b802b0052 0x145444788230fee 0x3f468d81cb1156))))))) (q (q (q (q (q (q (w 0x1e3444984471136 0x4400788830502 0x5f42d84823801a 0x374509810913fa) (w 0x332410f870301b2 0x218c6d684311b92 0x2b0c3df88150f72 0x1e7c3d187a114ba)) (q (w 0x223c44584891046 0x72c45585150a3a 0x7c26f80fd1a36 0x21d4437802b0052) (w 0x220c1af828105ae 0x224c223889b0b0a 0x368c441401f8f1a 0x1e3444984471136))) (q (q (w 0x2cfc02f87fa81fb 0x5f46c088690e62 0x3f415e80d90216 0x1e34449835f003e) (w 0x3416b8281088e 0xac0148011001e 0x151c255401f9106 0x1c1c363405f8916)) (q (w 0x111e2a386e881fb 0xac01682fd055d 0x36822d8c01f10fe 0x3401682af05f2) (w 0x21fc0158011001e 0x342d88831003e 0x12a200fc011001e 0xc7415845b1875a)))) (q (q (q (w 0x170422584748f1b 0xa3424787da8897 0x21be6d088309047 0x9061268241070d) (w 0x1b9c126ca8d0f6d 0x78243fc38710eb 0x140c56041e184ba 0x574380488381de)) (q (w 0x1224266489382b6 0x21ec0eb81f89157 0xb430a889f0c56 0x326a44fc01f0052) (w 0xb600f8029005a 0x326e00f85091a45 0x346e248857f0995 0x3c44fc89f1061))) (q (q (w 0x1c026c0c011001a 0xd8c50a4dab8b1a 0x2f6e5ed8d809b5b 0x16146828d950b75) (w 0x20ea6c0c02b0052 0x2c6440a8d811936 0x1544594885710b2 0x22dc4058bdb111e)) (q (w 0x202e007800d0022 0x1f42445c6251115 0xa602d802b0052 0x74014851d1115) (w 0x202c41a85ad0e0e 0x1b24006800f0022 0xae2fb8a048053 0xa444d851b0d9d))))) (q (q (q (q (w 0x7402e8d8e80b7 0x34008805b0e1a 0x76014889b001e 0x132a014c7090d91) (w 0x7444f405b8b1a 0x76007800d0022 0x16a02ec6870dfd 0x164c575405b8922)) (q (w 0x222e2d284d69017 0xf24248857f0991 0xcc40d682a8911f 0x227e42b8a048663) (w 0x21ba45bc58d0e55 0x3400e82f705e6 0x7600f8011001e 0x20e2437cbaf1461))) (q (q (w 0x3c008801d1b6e 0xbdc00f4baf801a 0x3c0068d8c97b7 0x138c6cb4d818022) (w 0x7c008800f001a 0x36043674d8d89be 0x2f6e00e84df17b6 0x138441d82f71935)) (q (w 0x7c008800f001a 0x205c017840a9937 0xb417a88011b1a 0x326c44d8bdb10f6) (w 0x7c008800f001a 0xb65d7801d09be 0x20ec69182f31b41 0x2ebc00f84df09ca)))) (q (q (q (w 0x340168831003a 0xa92006c011001e 0x132a007c1a5050a 0x2832008c4cd08aa) (w 0x1bb200ec3b3075a 0xb7c61b401f866a 0xbe289810a805b 0x19a205c58d0df9)) (q (w 0x3455f4067801a 0x19ce006867288ab 0x15ba2b6c00d0ad9 0x34443456f801a) (w 0xfe006803e8ddb 0xf2418c00d11a5 0x34043403d801a 0xee006803a810f))) (q (q (w 0x22d2041c00d0105 0x34042487b801a 0x221e0068cc0810b 0x34da44dc00d1405) (w 0x346ba48b5801a 0x234e18e838e801b 0x2852501c3931609 0x154c2dd426f84de)) (q (w 0xb5c15d4a0d8302 0x2bdc5bb4abf8502 0x2c1627080c1141a 0xaec1fac67d07e9) (w 0x35b25d7c3651412 0x76c01f4bdb8be2 0x30de305860907ae 0x2aa4449824513f9)))))) (q (q (q (q (q (w 0x16d41c44c9b8dfe 0x216c55987310d8a 0x16bc5574cc190ae 0x33043748d238b66) (w 0x4c00b88369983 0x182a69bc8fb002a 0x142c2e84d7583aa 0x4dc63b4d818906)) (q (w 0x31de29a852d02c2 0x1c6c08f828f0fb5 0x1bdc4fe87670e3a 0x29c09982510e76) (w 0xc9c380845302c2 0x22d238dc7c30a5a 0x182426a860d0d36 0x9dc5344d8d8036))) (q (q (w 0x5dc2e2859f1a6e 0x15ac51f8b5d00ce 0x30f46c6843f14de 0x23ec1ee84ff0906) (w 0x34dc34d8ad69b1f 0x28fc5ae81770b3e 0x183c12986b09b2b 0x11aa6d0c69b1b2f)) (q (w 0x136a235c6990b3e 0x34dc2d085d302d6 0x2c042208da108d6 0x363c6c68d95077e) (w 0x23ec1ee84ff187a 0x125c24c446b8906 0x110c0a880668933 0x136e27d84b48887)))) (q (q (q (w 0x1cd2580c7c110cd 0x1b943748667065e 0x132422b83ce8ccf 0x19a6c6c5850dfa) (w 0xd0c0334d8f8476 0x5346c743418682 0xb326c7c2af0556 0x1b220f0c2cf03c2)) (q (w 0xc944ad4d9585ea 0x10141f384069b43 0x36de06984b887cf 0x34f40fd82e711e5) (w 0x3dc06987dd03b6 0xb540888113016e 0x26c03f807d0102 0x244a3eec09f013a))) (q (q (w 0x2742be85850ba6 0xd7c47d4dc78142 0x26c08580c9186e 0x1bf4380867d013a) (w 0x295458884cf01b2 0xefc3ee86c5107e 0x101420383c1073e 0x1304050809b00b2)) (q (w 0x18543d28dc7122e 0x2dc07b47dd9666 0x1b42599c1130222 0xcd46e146d1850a) (w 0x2f469e88fb0502 0x44408582f905e6 0x26c03f807d0102 0xbcc0fd4c37813a))))) (q (q (q (q (w 0x371e04f809b03ae 0x371c45780b71a91 0x1c2c4938bd7186e 0x18ac2d5891f11e6) (w 0x1e942e986230d86 0x13a448389130802 0x185448b87dd09ca 0x28404e807d0102)) (q (w 0x1f459946c38982 0x36aa3d2c09d0136 0x2f1a3eec49118de 0x1f8423a48af8a8e) (w 0x2f1e67284748fc3 0x2f5e29686390df9 0x2e12672c223070d 0x242a2bac2df0aea))) (q (q (w 0xfba5c2c5990d86 0x2e142e94dd38ac2 0x2d025c2c0a1013a 0x20459689230a02) (w 0x374c2eb840100fa 0x2062596c0a1013a 0x1fb42ef85fd15da 0x15c02c891b0cf2)) (q (w 0xec432880a1013e 0x19e433787168cf3 0x2746e985d70afa 0x145c4818b2d0142) (w 0x19be200850d120e 0x20403e84c11681 0x28404e8dd30bae 0x19bc4918401166a)))) (q (q (q (w 0x19fc5c8466f96e2 0x1c5e19286e68cf3 0x27f41b086910dfd 0x1fb645980911016) (w 0x2441b0836313f9 0x2954550480b9166 0x11646884aa19622 0x2cb63428c3a95db)) (q (w 0x23cc59ac72d1745 0x2dbe1928b6e9683 0x2a625b8c6dd0b55 0xd4c5e74ba381b2) (w 0x344666788569877 0x9ba6e9cdc711e5 0xb7c160426984d2 0x243c2818b8484df))) (q (q (w 0x16542c8890b0af2 0x375e03f807d0102 0x15d42d38afd1205 0x2bf6050809b0a06) (w 0xba46e9cdd311f5 0x242c27286c504ea 0x2acc59e8afd95fa 0x2a5c5e94b3d90c6)) (q (w 0x2042cc890f0a8e 0x19bc493807f00fa 0x15ec050851b0ba6 0x36469f4bd3813a) (w 0xbf45ff81111206 0x34fe244809d0136 0x44c08880b701ad 0x2de04e809b00aa)))))))) (q (q (q (q (q (q (q (w 0x23ec4798dd9163d 0x34f405b82f705fe 0x376e03f807d0102 0x2f4c48788af1235) (w 0x1fc03e80810b32 0x2842e9866f124e 0x1c3448f809d0af6 0x22be546851b0802)) (q (w 0x2c644578d3f1215 0x376c380886310c2 0x15ec05085d30afa 0x146c33789270936) (w 0x2cf438048af813a 0xd8c45789231bae 0x23fc5d68b70967b 0x22bc1af835911f6))) (q (q (w 0x2042bd851b0ba6 0x22be050809d00fa 0xffc39483a5095d 0x13c458f890310c6) (w 0x3bc2698a6b11f6 0x26c0898111017a 0x242c2ba80a1013a 0x18ba1ffc57d0d86)) (q (w 0x2bf459489170c3e 0x218c4308ab3151a 0x243c2a3848b07fe 0x1f403f8081170a) (w 0x28436185790ba6 0x249c4578923013a 0x6410945758cde 0xd4460680d70636)))) (q (q (q (w 0x3bc17788ff0216 0x1c0447d835306b2 0x122c1ff8575163e 0x174c487857d0a8e) (w 0x1b0c4858579170a 0x1f402b80550102 0x28404e809b00fe 0x248c33789270936)) (q (w 0xbcc5e64055915e 0x15641d784a88427 0x88c398838e86a3 0xcdc6dc8c011096) (w 0xffe6e38916875f 0xb7c47988fb0c3a 0x1cd40c183af05d2 0x16b404888730ed2))) (q (q (w 0x248c59e866f124e 0x140c48584df115e 0xebe02a85191206 0xcdc4208a8d1a85) (w 0x248c57e8bc88aeb 0x15428c8903115e 0xba416f8dd28af3 0x1bfc48b8245071a)) (q (w 0x1db440587ed0306 0x15d43928a130e82 0x22cc0488873075e 0x2a8452a8b3d0b5a) (w 0x249c4578923107e 0x242c26f84890cde 0x212c39880550a06 0x156c37443af8af2))))) (q (q (q (q (w 0xeba317c3390aeb 0x2a343178a5d06a2 0x240c24485791082 0x137c28185191216) (w 0x156337892700aa 0x132a1d7c5370fe5 0xfba29bc70102ca 0xfbe02a89070abe)) (q (w 0x154483850f0801 0x15342a58a128803 0x18d461b88f28af3 0x370c14088fb01de) (w 0x1544838ba109ee 0x34f43378927066a 0x1fc03e808101a6 0x35ec05e8055120e))) (q (q (w 0x1fb61f78055120e 0x1b0e485850f0d85 0x1c3449186570fda 0x1b6c48d867f123e) (w 0x154483866f124e 0xa0415147ed8802 0x3042457c3351017 0x242c66f8bb70502)) (q (w 0x241c5a58d3d07de 0x20403f807d00aa 0x281454288f69167 0x249c36d891b0caa) (w 0x1c3448f850d0cde 0x2bf602a89070802 0x15448380d3176d 0x22bc69e4b3d87de)))) (q (q (q (w 0x2a3457e88fb167a 0x1bf443188610f2a 0x1f40408bb7017a 0x19bc49387ed00fe) (w 0x248c28685d30afa 0x28402a89070c52 0x2045b8809d07de 0x248c28685d300fa)) (q (w 0x28402a89070c52 0x23ea3f6c09d07de 0x34f416b82e31682 0x1c3448f87ed1696) (w 0x1f404086291246 0x100402a890700fe 0x23dc2878bba8fdb 0x27404d82d505ca))) (q (q (w 0x34f257ec055120e 0x23ec1448b4b191e 0x352405e832500fe 0x20403e84c10b56) (w 0x249c38088630f2a 0x14342e9857d0cde 0xfbc0508055120e 0x1fb447f8359013a)) (q (w 0x1c3459a891e967b 0x327c53d4b358802 0x1cc459e8b3511e6 0x1c3448f870110d2) (w 0x241c28685d30afa 0x2741f780a100aa 0x1fb447f840106b2 0x34f259eccdd14f7)))))) (q (q (q (q (q (w 0x1f404080d305ae 0x1e5445988fb00fe 0x2cf447d88bf10c6 0x15f453d890b176e) (w 0x28404e850d0ba6 0xc941f78055120e 0x19bc49387ed11fe 0x153450882729167)) (q (w 0x2bfc60986350a96 0x2a343d587a1152e 0x33fc352890f10c6 0x1c3c2be8599117e) (w 0x21cc04084f70ba6 0x274048807f00fa 0xfbc02a89070142 0x2bf433789270802))) (q (q (w 0xa241aa88b31246 0x23da387c7ed11fe 0x284605e82a301a6 0x1db455781570305) (w 0xc4421781370e4a 0x210454687ab152e 0x13ac60086c50446 0x244439870f1216)) (q (w 0x19bc49383250b5a 0xd54459892315fa 0x2463f688ff0512 0x36426f8a110215) (w 0x1e8455982bd0d8a 0x24447187b90f2a 0x27404d83550512 0x23fc1928055120e)))) (q (q (q (w 0x2bf433789270fda 0x44a048c8b31246 0x26c3ca8a110426 0x1fb447f8325013a) (w 0x248c57e866f124e 0x143c04888fb1166 0x233a048c055120e 0x174c2be809110c6)) (q (w 0x241c050809d0a1e 0x1fb447f83ef00aa 0x84e09e83888123 0x23dc1f780d31af5) (w 0x1fb447f80910506 0x241c3618055120e 0x246459892300aa 0x244481850b174d))) (q (q (w 0x16ac5e28055120e 0x174c040807d170a 0x142c1f7809d0142 0x15448380911206) (w 0x247c59a879c8d87 0x100436189230e1a 0x281c52d88f68e1f 0x21843138a8d11e6)) (q (w 0x247c38788fb163e 0x15f436189230e1a 0x244481850b0ba6 0x15448383ef0802) (w 0x28404e866f124e 0x24617f86cc80ab 0x330c26c43ef8a22 0x13ec5db83bd073e))))) (q (q (q (q (w 0x10062bd805909b6 0x100428a82ff0f49 0x147459343ef87de 0x360a200c2ff0f4a) (w 0x296c05b44db9632 0xfbc20082ff0a12 0xbfc0fd40b796da 0x27c04d8abf037a)) (q (w 0x142452d43ef8f42 0x100647d83ef11ee 0xbec20f82b70211 0x23dc1e080d914b6) (w 0x13841f784c90996 0x244c04e809b0912 0x23fa04ecb1900aa 0x1b7449389071a72))) (q (q (w 0x2dec52d870709f6 0x34f215bc0551226 0x242c48782b707de 0x1f404085850b02) (w 0xd7c02a891300fe 0x2d2c04e8906856f 0x6cc0f184011216 0x23dc17d81fd03f6)) (q (w 0x218454682b707de 0x27c04d807f10c6 0x2dc48f88fb06be 0x27647d835f0dfe) (w 0x242a0f1cb2311f5 0x245c481840507ba 0x185431484df09d2 0x78c4318ab30d8a)))) (q (q (q (w 0x26c04e892305be 0x23ec02a89130142 0x1ac43778710813b 0x154050809f0d6a) (w 0xade2c08b1e83c7 0x27433e86c103c5 0x6ea0f1c0b7123e 0xfbe0fe81fb0336)) (q (w 0x26c0fe819b03f5 0x2b7415b409b813e 0x1b6448744018a82 0x19ec493857b8802) (w 0x1ad435887070ca2 0x27433e81e31246 0x20402c80b7123e 0x27c03f807d00ae))) (q (q (w 0x23ec02a89130142 0x1a5430c8916813b 0x244c328857a816f 0x1f403f808100aa) (w 0x15c02c867b11f6 0x2dc3584059924e 0x28404f8a5e816f 0x2a345b786e683c7)) (q (w 0x247c0f186ff10c2 0x204200890f0c4e 0x1fc03e80551226 0x27447988fb06be) (w 0x246a02ac059124e 0x198432b891f016e 0x27c493805900aa 0x15604e88f30142))))))) (q (q (q (q (q (q (w 0x240c48f851d01f9 0x274479862d0c4e 0x2744798b5500aa 0x1660cd81b880ab) (w 0x296a03ec4e11a09 0x2d7c04d81bb0a3a 0x185c479890305ea 0x15402b89170c32)) (q (w 0x18b46ac890280af 0x15402b872d11e6 0x18541ff88f280af 0x15402b89230c56) (w 0x15e110827280ab 0x12242a883af0991 0x2ee437f407f8b0a 0x26e14082be8103))) (q (q (w 0xe241c7824304e5 0x27e06982b0813b 0x1b22050c7b1067d 0xd7c55f40b785fe) (w 0x78e19586e681fb 0x90e06982f9055d 0x1b9219fc58915d5 0xb3a1d7c551151e)) (q (w 0x2b621ffc0ef05de 0x15042dc457b948a 0xb5c5d2466f8b02 0x2f8a387c3350d87) (w 0x1f44d9472d8aa2 0x54443476d934a 0x1e9602a8ace8f3b 0x1ec649f81d7139d)))) (q (q (q (w 0x1bb23f6c17705a5 0x1540098017002a 0x5c40046ed8b8e 0x200602a80150026) (w 0x1176201845d080d 0x18f20cec2590339 0xe546b5421d843a 0x21ce27b8d008c7b)) (q (w 0x319a443c69b1ae9 0x13b466448b3872e 0x23de44e8cbe91e7 0x1e247dc2d71655) (w 0xdc6bb40798526 0x76012801c91ff 0x12481c49118c9 0x122400540058526))) (q (q (w 0x241e1448bae8017 0x24d2485c6271271 0x1543ce49138c32 0x245e07a84d68f3b) (w 0x7ea48dc25f0f39 0xe94201491f8082 0x249e0ba8a269247 0x28464c686251399)) (q (w 0x100c2028439077d 0x29ee30c89408873 0x5400b80131069 0x184c4ed4a8f80aa) (w 0x2bae30b8994959f 0x6240a38041021d 0x2c8e07684d695fb 0x2632593c26503e9))))) (q (q (q (q (w 0x185c4c84b2b8c4a 0x266c2a389b4966b 0x184c49e4b3d982e 0x242c4e64b418c32) (w 0x244c4db4b419682 0x154009889a9227 0x185c30989909137 0x2d56330897e9697)) (q (w 0x25ea5afc1ab1259 0x1b925b6c97f0c26 0x2dc62448b6f9b0a 0x207a5abc2d716ad) (w 0xa244a1481f89c2 0x114c5864b85928a 0x1c0437e852d04a2 0x233a5d0ca550f7a))) (q (q (w 0x2e9e38b8ba595e6 0x251a03fc4e100fd 0x2ecc5974bad8c4a 0x2ece4308704975f) (w 0x2f161b28bbb8fb6 0x13525e4ca551721 0x7440fc4bcd8a02 0x2e44579871697a7)) (q (w 0x3046115827c981b 0x305e3728af3163d 0x20a61bc1a91289 0x138c3fa4c6581ca) (w 0xa2416147f58912 0x1f6c67f42c386ca 0x19b45e34c678512 0x2de41d9813f079a)))) (q (q (q (w 0x2ddc26486e50dd2 0x2c6454688151042 0x218c43088670e52 0x161441e84e10912) (w 0x1ca44104bc78aa2 0x3c60788082991f 0x254264fc629128d 0x188c4aa4cbf8c2a)) (q (w 0x332633087169987 0x1352661ccc312ad 0x151c3724cdd87b2 0x3416230860899bf) (w 0x106623083a30831 0x1d6a69cc6271269 0x5c3fd4d3f8e9e 0x350e02a80150026))) (q (q (w 0x2cc26b5c6271259 0x15ac0334d7789ce 0x182a6c1c0550ace 0x154167860d124e) (w 0x15400b8d18924f 0x371e2a88b2e9a33 0xd3a126c24d0e2d 0xd020a8c23702a2)) (q (w 0x1c3453f434180aa 0x25940e189c09ba7 0x15400b8af89baf 0x376e11c82b095f3) (w 0x6ea6eec2f3195d 0x13f425d41bb846e 0x2e361798b8c9bbf 0x378634c83db0c1d)))))) (q (q (q (q (q (w 0x36c62448db11b71 0x289a033c05500cd 0x15422a4a2780aa 0x19ce02a867288ab) (w 0x15ba2b6c0550ad9 0x15400b456f80aa 0x4e02a8012802f 0x22d200ac0550029)) (q (w 0x15400648b580aa 0x363e02a8d8e801b 0x321202ac0550885 0x6fc5b144438c2a) (w 0x33920dfc2dd0516 0x2aa45864c85844e 0xba44994b0d8dfe 0x378e31189ae99cb))) (q (q (w 0x177c5a786571785 0xaac18082b09787 0x379631489868603 0x1dba6f3c40d1429) (w 0x83c00a4de98bda 0x27f42bc8666841f 0x1c0455485910e82 0x34c44208a8d0cd2)) (q (w 0x199a2bcc83f14aa 0xda43348d630e82 0x199c34183288ccf 0x2a3452a8d310af2) (w 0x19222bcc841107e 0x2184412876f060a 0x1124306430590c6 0x189c49944498c16)))) (q (q (q (w 0x21342ee8a948ccf 0x34c60ee82ca952b 0x14f41d88cad103d 0xe1c56382a0995b) (w 0x326c09e8cfa958f 0xe245028b290446 0x1ee442b88631b36 0xe042dd4223866a)) (q (w 0x295440a8db915b2 0x215c42888591566 0x2b6267dc5510b0a 0x16141bd83831796) (w 0x2e2e5c58ad886f7 0x20fc4248a55102a 0x33ec374837b1b72 0xdee27485850aa2))) (q (q (w 0x2d125e5c68d1b7d 0x9e43584cfb8912 0x143c6c184b89ac7 0x182c0ee86ec9b7f) (w 0x37b65468c049bd7 0x7ec0fc823104fd 0x4c00a883a84ff 0x4c01f483b802e)) (q (w 0x2fca6f7c3df07c2 0x8d413e4df185da 0x226a11ac6b50d5a 0x226a6f9c6990d36) (w 0x184234ec69f0d3a 0xcd41c4461187be 0x37de1ef803e9beb 0x33726fcc0eb05a1))))) (q (q (q (q (w 0x140c26b4cdd89f2 0x357c1884dfb81de 0x37f619581e31abf 0x183a679c62b19e5) (w 0x46464e4dff87ba 0x377e0698dde993b 0x15bc00681b70565 0x377c06984b9087e)) (q (w 0x13f46db42b389fa 0x380e05e81129c03 0x12442bf84e90991 0x186e241861a9c0b) (w 0x269a5e9c1b317a5 0x381e41084a90916 0x276a0e2c1c50575 0x189c4984e098c46))) (q (q (w 0x276c31189dc9c17 0x26c42c289c69c1b 0x26bc2c289c49c1f 0x27042c289aa9c23) (w 0x26cc2c289c89c27 0x385e53d89d09c2b 0x25ca694cd2913a9 0x24da70cc9750912)) (q (w 0x12244d74dd79bae 0x51c06b4e1b9342 0x2bea06bc10f0222 0x139c4e34afb8506) (w 0x38764f489931362 0x4aa70fc1a91305 0x184c4bf412b828a 0x38860d48b6c828b)))) (q (q (q (w 0x1bfc70886811c25 0x194c4ed4e238e02 0xd3a712c8c313ae 0x267a1a7c06300ca) (w 0x1b9a713c98f09e2 0x2e40954e299186 0xb9416b896c8173 0x38ae27689a88257)) (q (w 0x25fa716c2f90559 0x12e2717c9810c46 0x194c0f140b98172 0x27544ee89d912ae) (w 0x2e429c4e319302 0x38ce5af89448173 0xe8620d83a1010d 0x221271ac6870e09))) (q (q (w 0xc7c1884a4b9496 0xa0c1884e378506 0x25fa71cc98112ae 0x261271dc97b0d02) (w 0x37f271ec4eb09ca 0x37644aa4dfd8506 0xac271fc96b127a 0x13a44d94e418682)) (q (w 0x2ec0414e439392 0x2ed2722c17502e2 0xbbc1574e478b0a 0x267c02e899c9c93) (w 0x269424489b29c97 0x393e5b289749c9b 0x274a728c1751135 0x272a729c9cd0d0e))))))))) (q (q (q (q (q (q (q (q (w 0x394e72986810cfe 0x39563748b2f17c1 0x29ba72bc55f14dd 0xd644be4e598aca) (w 0x39761ac89829cb7 0x44c42a8dd5021d 0x25c427989788227 0x270c72d8ad890ab)) (q (w 0x2ef45c24dd5935a 0x2ef61958314970b 0x256a53eca7d061d 0x6dc1554e5f86be) (w 0x398e30a89d09cc3 0x2002732c1b1033d 0x22fc4b34e678c2a 0x15444e04e6992f6))) (q (q (w 0x25b4311896a9cd7 0x39be144896c9cdb 0x265a738c35512d5 0x2442739c9a90aa2) (w 0x35dc4c24e759922 0x35de4ce89971336 0xc5418882490419 0x25e42c28974841b)) (q (w 0x2e447278978862b 0x39de1ac897a9c9f 0x260c4bc855112e5 0x39a67098e689cf3) (w 0x39ee4bf807912a9 0x25c273ec50f1b6d 0x3e41694e7f86b2 0x3ac44d40f98596)))) (q (q (q (w 0xc9419a89449d03 0xc9459489449d07 0x70c5ef4e858dd2 0x2a5c5798b9097bf) (w 0x2e965d28a969d0f 0x2712735ce6b13a1 0x26ca744c9db0aa2 0x39ac4ce4e8b9ce6)) (q (w 0x261c71589969d1b 0x21344a84ca99952 0x23445d4e2b9272 0x49c2ce85389177) (w 0x2754315893a9d1f 0x3a4e2a8899e9d23 0x259a744ce891341 0xd7c4b54e9586be))) (q (q (w 0x25ac313892a9d2f 0x3a6e1af89689d33 0x21ea74ece530df9 0x2c7c4b4487b9062) (w 0x117c23486b29d3f 0x27ae16f89ea88bf 0x262a598c4891661 0xd7c4b64ea189e2)) (q (w 0x3a7c3958e969d47 0x6ac4984ea58e02 0x13cc4cd4ea79292 0x195c4be4ea9930a) (w 0x3ab62ef89d69d57 0x3abe37e86871d3d 0x2652749ce931385 0x15444af4eb18c4a))))) (q (q (q (q (w 0x18b44a04eb392ca 0x3ac675889da9d6b 0x254a75bc6271281 0x11cc4c24eb99652) (w 0x16144cb4ebb9336 0x3afe19a89569d7b 0x3a82760caa111ed 0x2be2750cea909de)) (q (w 0x2a3460c4af98026 0x2b7656e86fe9833 0x3aa64c285511315 0x2a345024ec3932a) (w 0x3a5c3408e949d8b 0x39f2340c7010dfa 0xa0c1874ec78abe 0x39c01d4ec98656))) (q (q (w 0x25ec343897c81cf 0x21841828c189d97 0x120c27f85d0860b 0x3b3638586f89833) (w 0x15d26d6c62f1b59 0x84c3744575867a 0x1cc44208a8d0672 0xcdc37342139096)) (q (w 0x1f7c23a4ecf8cda 0x3b4e6438c969da3 0xe3276ac0131a31 0x2be276bc095012e) (w 0x36b276cc37106de 0x215c1118dad86c2 0x3b7654b89709db7 0x1b9a76fca9712f5)))) (q (q (q (w 0x2d32196c66d065a 0x2d3625884a90182 0x1554770c66b0dc9 0x3b4e1968ed29dc7) (w 0x2512772c29f0959 0x2542e04ee7919e 0x16144c545c18132 0xa0c4a74ee9930e)) (q (w 0xa0c4a54eeb92f2 0xb941c34eed92ea 0x5c4194eef863e 0x3bc6244895e9067) (w 0x36da779c2830e91 0x123c0614ef58a26 0x3be630989ae9def 0x3bee0a381490559))) (q (q (w 0x3bf64e084e91355 0xbe406781871869 0xb944a84eff8a32 0x122463e8c7a9e03) (w 0x335635e8cd498f7 0x25e200ec0bf0039 0x3a401d4f03952e 0x3c1e54b89749e0b)) (q (w 0x3b72784c9b31d16 0x9ca76ec9951d86 0x3462558c1211562 0x3a4a68cc0130c56) (w 0x232e72a8e791196 0x26ca749ce9313ad 0x3c2e4cb89a91b8e 0x3c364d284e51365)))))) (q (q (q (q (q (w 0x2672787c2890fb5 0x3c3c4b54f118aa2 0x3a345784e1b9c36 0xc945aa4f13939a) (w 0x44278ac6e50dd2 0x174a78bc16d02ea 0xc7c4aa4f19830e 0x8fc0ab8a329e37)) (q (w 0x25a2519c3870712 0x2cec4a9496985be 0x336666c89b09e3b 0xc9438b83551abd) (w 0x15445b84d5f8512 0x76060801c96e3 0x24c278fc4e51341 0x267a790c9850c42))) (q (q (w 0x1a1c4c74f238d0e 0x3c9e34389ac9e4b 0x3032794c6211275 0x25cc4cf8f230cae) (w 0x161441e4f2b934a 0x37543438e4e9e5b 0x9ae13589329e5f 0x25c44bc8e791e59)) (q (w 0x2e92796c97512e6 0x3292798cea91dd2 0x14540894f338a36 0x2f7a089c0d305fa) (w 0x24f44b58e1b0f3e 0x8cc1584f358c26 0x184c73d4f378462 0x3cee30b89709e73)))) (q (q (q (w 0x3cf644d801301ad 0x388c03e83531745 0x24da5d1c9c11356 0x18644964e238c32) (w 0x32ce65984a89e7f 0x25ea7a0c627126d 0x24b430c8f438352 0x3cc0f04f458352)) (q (w 0x3d1e2c28ba483c3 0x25ec4e88e131749 0x26947a389969e93 0x3cc630b8f309e97) (w 0x23e44b08bc71afd 0x3d2c4b94d7f9102 0x3d3617f81a89e97 0xbfc5c28b5f0541))) (q (q (w 0xcd442b879519ce 0xb547a689831d0a 0x3d3e36c88ca96bf 0x3d1e4a58f4712b1) (w 0x35a468988ff0991 0x1a441b187291632 0x3a1437e8ad910ae 0x38642708585178e)) (q (w 0x221447e89751306 0x288c1564d139e96 0x185c7924a238d7a 0x3d4e28480909ea3) (w 0x3cba796cf311e59 0x1b6472a885114aa 0x1af46ab84ce9e63 0x3a2c7618d770792))))) (q (q (q (q (w 0x2c641ac84df0a3a 0x233c43087ab10c6 0x1cd43b08e8b0b0a 0x1b343b0c88d120a) (w 0x16141928ba70cda 0x3a2c2a885570aaa 0x355e2908f311cf2 0x55418982010ded)) (q (w 0x1ce41bb83ab0642 0x1c8438e825d0ece 0xf344b78a991476 0xa4450680d90796) (w 0x1db42648289051e 0x1dbc3d5881518c2 0x218443387291632 0x138424488cf10c6))) (q (q (w 0x26cc70a8e5d0bba 0x22b44768925134a 0xf2e2908d571306 0x3cec2a88f511d0d) (w 0x141436c8aeb1e56 0x26aa1e5c3cb0d9a 0x214452a8ad9160e 0x27447468e771dbe)) (q (w 0x19b43b043cb8796 0x16142ab8555174e 0x25cc4cb8f4b064a 0x28ee28e8f2c8ec3) (w 0x1b326abc6d91e55 0x31f44304a3b9476 0x3cb62448ec3919e 0x26cc70a89590bba)))) (q (q (q (w 0xf2c51d8983134a 0x28ee7468f488797 0x33fa1e5cb070796 0x185c4c54f3185ae) (w 0x3cbc57988ca9e93 0x27244e086d91e5f 0x185c53a4f4b8796 0x29d626089c10d9a)) (q (w 0x2d5a397c72f0445 0x3d2a5abc2230f42 0x30da1e5c3cb14ea 0x154417f81a91a26) (w 0x25ba53ac2fd1aae 0x31f4144895905e2 0x233c43188610ede 0x26cc70a85dd0912))) (q (q (w 0x29d653a8983134a 0x3bac61bc76f0445 0xd6424482fd129e 0x266c4bc89a90bba) (w 0x272444c88d91222 0xb543528a3b14ea 0x352c43b4a758796 0x135c06c8b5f128a)) (q (w 0x215c3d082d50a12 0xbf46ab85511d0a 0x29ea5afca750796 0xbfc70f4a7b85f6) (w 0x29ee1e58b5f14f6 0xbf45c28cff12cd 0x3b7c5468ce70a12 0xb544e88e8d1cee))))))) (q (q (q (q (q (q (w 0x3d3417d8e2296bf 0x29d45af8a7b12f2 0x1b6474e43cb8796 0x1614452891d178e) (w 0xf2c5fc8ef90c26 0x1b342828b4a94eb 0x29d45674a7b8796 0x31ea53ac3cb14f6)) (q (w 0x39a253dc9b31c2a 0x14145954ba39746 0x2cae4e68ba30d9a 0x2dc426486650015) (w 0x26ac70984e10912 0x25ec1418b07113a 0x216440a8b2b12a2 0x1ca458c885114aa))) (q (q (w 0x27343308f1310ae 0xf2c4e8899d1d1a 0x1c4c364400b94ea 0xf2c0058a1894eb) (w 0xbf417f8f388017 0x28645af8a3a9433 0x3cd2005c3cb0016 0x201418843cb8bba)) (q (w 0x1c34364480595fe 0xe7c72b4a198016 0x17440828407080a 0x41638684830c36) (w 0x1e4a30dc6d916f9 0x286428d82ff020a 0x11b41fe4a198016 0x28646184b078782)))) (q (q (q (w 0x291e52389ae9657 0x1b3417a82f11e71 0x2e4436c8e5296bf 0xc94373885114aa) (w 0xf2a5d1c9cd0cc2 0x2c28b8a190122 0xf2e0058517170e 0x259c144861b0edd)) (q (w 0x2e1c330871710ae 0xf2c4e689ab0912 0x2cac50c800b0a2e 0xf2c50c8b4a8797) (w 0x2db450c83cb1422 0xb5c5ab43cb9432 0x2c3c4aa461b8512 0x25ac738861b1423))) (q (q (w 0x184c45288e5123a 0x135c06c8a1916be 0x2e8c1e5800b0a02 0xf2e50c8b6d1432) (w 0x1c3428b81050d9d 0x2c56789d115d6 0x37a005c3cb13a2 0x146c5c341058ebe)) (q (w 0x186e28d8b128797 0x2d623afc51b1b21 0x3bcc3c84a19892a 0x388c4e04aeb8546) (w 0x2d2e31289709657 0x386c4304b5792fe 0x2d7e17e8bfe96b3 0x3a12005c6d50015))))) (q (q (q (q (w 0x29c1064ba39b0a 0x339e2c28bfa98f7 0xe3a689c17f0b75 0x211a6abc095012e) (w 0x386e14185511b0a 0x104a02ac23b00a9 0xb9c368423b8842 0x104e273888e85cf)) (q (w 0x2cc2210c2831779 0x14f440f46d189c6 0x223e2a98b04903f 0x2c721e6c3cd1a1d) (w 0x25c64d4b0589ce 0x2cc62448cac963b 0xfca5dec4e91b19 0x8c38d43f388b2))) (q (q (w 0x10a664884288e37 0xaf406e80db0389 0xace17c82b2838b 0x782648c5ad0009) (w 0x138459840198032 0xc1632a830483c3 0x1c6a39bc68d0e6d 0x386c170471b8916)) (q (w 0x2cc64e389b10912 0x326e06085530955 0x2c4d18b311301 0x2cc600589cf0bba) (w 0x1a442ca83cd13f9 0x19b45098b91119e 0x273c47489211152 0x10bc317876f10c6)))) (q (q (q (w 0x1d2442886e7152e 0x268c4d884890506 0x27740058981063e 0x12945434cad8016) (w 0x1e443738a97195a 0x268c244874910a2 0x277418f82831362 0x30fa543c00b1302)) (q (w 0x2a1a61fc5190906 0x2a1e00589cf0bba 0x32b624185190ba1 0x158438586171326) (w 0x2a1c00589cf13c2 0x1b847974a879662 0x1b847458ba49663 0x2cc636c8b309a1f))) (q (q (w 0x2e226c6c707016d 0x1c1c14981a91886 0x26ca5c4cb31134a 0xa4c0d48d8d1e5a) (w 0x2a1c5c48b310afa 0x2e2436a89829713 0x5441c4b319662 0x5c00a88169073)) (q (w 0x128c15148178026 0x5dc0b78c069713 0x147402088e70b52 0x15f47968a468b53) (w 0x5145438b3117f2 0x5c41c4a479662 0x2b7c37248398026 0x39ac21489d09663)))))) (q (q (q (q (q (w 0x215c5318c9b0daa 0x1dbc3c3881110c2 0x1384244828318fa 0x267444e89ab12f6) (w 0x15f452388dd1382 0x10f43574429950e 0xfac264443d8d6a 0x26343948b190e5a)) (q (w 0x217c42385a910ae 0xa4c73589d11e86 0x13844bd86b90afa 0x17744d5899d1382) (w 0xfae54384290daa 0x218454687ab1009 0xd645d388cf085e 0x22344d2831f174a))) (q (q (w 0x1aba214c283120a 0x120c318480584f2 0x63c38e46318e1a 0x2bfc18782a70e72) (w 0x1eac247848d0946 0x21843ca876f151a 0x15642ad88cf10c6 0x26cc5d28359063e)) (q (w 0x3cb4484889111a2 0xa0c2d685210852 0x217e54383eb0afa 0x217a523c4891931) (w 0xbd479f485f8daa 0x281442b876f170a 0x1c3431886510d9e 0x51428b89830526)))) (q (q (q (w 0x105c1d3839c980f 0x1c9c4fe87d90e32 0xd443808bfb06c6 0xa141438a5d10c6) (w 0x33ec1e687f31632 0x25c41e484e30da2 0x22144628983180e 0x148436a823d11fa)) (q (w 0x25d470c8d4312e6 0x166c2ce857d10be 0x27421a8ca8707d6 0x3cb44bd439d8daa) (w 0x15f41a8899d1356 0x1e1410e4351950e 0x1eac57f8ec90e7a 0x15642ad8861151a))) (q (q (w 0x39dc5d28ba70e02 0x245440089d1047a 0x148421485dd113a 0x166c2ce85ad0afa) (w 0x25ea1d3c6d50d76 0xfac1a883a70bba 0x17747614351950e 0x26c424489cf0afa)) (q (w 0xd4454389811346 0x14843b08b0e874f 0x252436a89a51336 0x15447a343eb874e) (w 0x2e9220bc94f12b2 0x343c52382891d66 0x26542448b048853 0xd6421489b31392))))) (q (q (q (q (w 0xa246bf89648853 0x122446788630ede 0x2e545ef47619a1e 0x1d844b78941119e) (w 0x1a942be84290b52 0x2a3430b8edc8853 0x2ffc65484cb0fe6 0x3641788d0f0912)) (q (w 0x15ec3b645a99532 0x16a44d989c91cba 0x105c2148a9901b2 0x1b5445d8be50afa) (w 0x2e0c51144178016 0x1fcc52e8a8d0fb6 0x184c5ac86808853 0x2c1f584170afa))) (q (q (w 0x2c6403e457b874e 0xd6456c80d910c6 0x184c4aa89c51532 0x105c00588bb17ca) (w 0xfac20b857b1df2 0x2f1c46343eb874e 0x15f435286d51306 0x25e447e88850016)) (q (w 0x105e0a2897512e6 0x2a6406c842900f9 0x260c73c88bb17ca 0x25e42708e190daa) (w 0x105c178897512e6 0x2c1d383eb128a 0x2a64787896687d7 0x218458c807d01b2)))) (q (q (q (w 0x22ec5f288cf10c6 0x26ac4bd89510912 0xe9c1f589c1133a 0xe9e2ee800b0afa) (w 0x2fc21f5c6d51475 0x1cd43b283210756 0xeae2f18d930e3a 0x31c21d3c3a707d5)) (q (w 0x318476943eb8512 0x132220bca5d151a 0x1c0420b87f30c06 0x22a43098bc70dfa) (w 0xf344e388e91242 0x273c17089b10912 0x260470789a313be 0x2c6436842e1874e))) (q (q (w 0x3b9c3188863128e 0x2e9c309865112aa 0x34f44a8857d1a12 0x2c4a4859d0b36) (w 0x18c479043a79296 0x1c3434b8651100a 0x26947958bf9174e 0x16742cd88390afa)) (q (w 0x257220bc6d50016 0x2e9c36886510c62 0x218c69b896f1632 0xd64244870107d6) (w 0x16742be870d153a 0x105e20b800b0b36 0x2a3419286d91c51 0x105c56788cf10c2)))))))) (q (q (q (q (q (q (q (w 0x105e2ee800b0afa 0x2e9c32b86d91359 0x2c2be84171366 0x272a1d3c3a70daa) (w 0x15f45d386570db2 0xe761d3839d0016 0x3cec38685171625 0xe744a2897b028a)) (q (w 0xe9e2ee83ea873b 0x257c5928af31651 0x105e4cb899b134a 0x30da214caf3169d) (w 0x15ee140835f05ae 0x263a2d4c51d0121 0x39405d46039e52 0x12245c040e5818e))) (q (q (w 0x1a067a089c48c63 0x1c7234bc71316f5 0xa2c6e84761851a 0x1ca43b784a9051a) (w 0x1b0436e82e08edb 0xec01e82ce85c3 0x20163d282ce8fb3 0xb3a38fc0ef0e3d)) (q (w 0x20e61b783710f3a 0x257242fc2d71685 0x271245dc96b0c4a 0x3d4c1704a219442) (w 0x1b745878f449447 0xb8617085091446 0x25bc511cb291285 0x3abc74a87009477)))) (q (q (q (w 0x27e64fc85fc950f 0x1ba254ecdc71d71 0x2a3456187db1712 0xcd41af82d719fe) (w 0xb5c5814acf8502 0x254a582c35f0502 0x18b44ca4b138cae 0x1ab412b827c9687)) (q (w 0x154454e4b598d6e 0x2e060d48d42953b 0x7ea5c1c61713a1 0x32ba5c4c27903a6) (w 0x201607782f7100a 0x137601f803b09b9 0x228447089191429 0x2856791899c9143))) (q (q (w 0x25825efc8930711 0x1e443614c079de2 0x31c617e8d8a986f 0x3a6a64cc2330d6d) (w 0x2bcc3734cfb8cae 0xd441ce4d098e02 0xd4617086c10dba 0x19221cec28118dd)) (q (w 0x1b740054c6f8bca 0x2e17083510b32 0x26321a8c70d0ebd 0xbfc48f475f9e4a) (w 0x350e30b88009a1f 0x35fe30584670c19 0x1822231c4631a09 0x2fca682c60d1236))))) (q (q (q (q (w 0x97c3504dc785ea 0x252212fc60d0c12 0x96c3054417882e 0x5426e425984b2) (w 0xfc306425b802e 0x391a70dc03d1ba3 0x270c4d689d71d26 0x25bc26d84c893af)) (q (w 0x136e70a89c91366 0x265c4cd8b2512bd 0x1a8613086a09c3f 0x34143d28a270c15) (w 0x25bc7598a3a944f 0x259455f894e9477 0x272427089b29c8f 0x19fc4c74e53934a))) (q (q (w 0xa7c3b74e579322 0x2f3214fc81d0bfa 0x199c4d74bcd87c2 0x119423486088ccf) (w 0x95c129860a9cd3 0x3a361af896e9ce3 0x1bf226dce5309b5 0x2bdc5cc4bb99772)) (q (w 0x394e55e80149733 0x62274dc7a110bd 0x18cc4964e9d9df6 0x263a757c97112fe) (w 0x3b0e33f89ad0fea 0x75c17a892717e5 0x3bae34f8d749dbb 0x25ea778c5150d8d)))) (q (q (q (w 0x2adc6fa4e2b9c56 0x14546c84ab7857a 0x3bee28a8b0e9df3 0x12e2485c6131215) (w 0x6240a38f138296 0x3c8650c8734828f 0x7c14082d704d9 0x75c13f401f866a)) (q (w 0x9fe0c0838884db 0x3c8e4ea865713b9 0x2592792ce371305 0x2d3c4be4f2997ba) (w 0x180e30189ca9e57 0x9ec0fe82390d61 0x3cbe314898c9e5b 0x3c944ac4f358c2a))) (q (q (w 0x185413a89669e4b 0x9ec0db81fc9e73 0x3d0630b89929e77 0xc427a1c2ef0599) (w 0x28643ed4f458d7a 0x10ac21385b89e8f 0x18f43e2823a884f 0x18f65148a2c8477)) (q (w 0x1f1609589e512ad 0xf9a02ac0551bb5 0x1045c449e58082 0x1040fb4a2985e6) (w 0x144c5274ddb83aa 0x3c0630a8f00949f 0x1040174f4b8d8a 0x3d4613b86ae9e9b)))))) (q (q (q (q (q (w 0x26421c7c265071d 0x3ca44bc4f558c52 0x25e427089749e53 0x3d6631489709eaf) (w 0x26927adc5df1b61 0x36d64d1899f1b6a 0x27026d2c2e51b49 0xcc3994f5d8c2a)) (q (w 0x34f45328ed49ebf 0x3b562ef8b4494cb 0x36ca7b0c3211425 0x188c7aa45878b0e) (w 0x270c32b8d5e9b67 0x3d727b1c9c912ca 0x18944c94f6589de 0x3d8e7b189789ecf))) (q (q (w 0x3d9a7b4c3b11325 0x3d544ec4f678c46 0x188c49f4f6b9ece 0x36c0084f6d8c4e) (w 0x2342008c7410e2a 0x22ae01b80331156 0x36c27a1c0eb1e85 0x36c6704f6f8502)) (q (w 0x1ce439a871d0022 0x3dbe16d8f6e8023 0x3c9212dc01304b5 0x3c9654687ab1196) (w 0x26827b8c7bf0999 0x13946f14c2b9856 0x177c6c24f73985a 0x3dde313893a9eeb)))) (q (q (q (w 0x3de64cf84e51359 0x20aa7bdc1830719 0x20ae00b8013002a 0x33f27bec61512cd) (w 0xa247ac4cfd82ae 0x350629d8d409eff 0x299644d879d14c9 0x36e27c0cf691345)) (q (w 0x192a7c1c8631566 0x56415e464b8416 0x1c2c6c0415982b6 0x36063d0822282b7) (w 0x2ca411181e710b5 0x3a120f3c33506be 0x233a7c2c8c715e6 0x3b412d4a7d94fa))) (q (q (w 0x4fc507425b89ae 0x75c4934a0f8152 0x73c0fc4f8797e6 0xec07b8f898366) (w 0x2cf429e89be81ef 0x3dc1ec84389f17 0x6c0d98021002a 0x3e3653785d281ef)) (q (w 0x3e3e2458489134d 0x3e2e7c78f8b0955 0xf3a5b4cb690a45 0x10c426487330012) (w 0xf3e39387cf0912 0x1cce4b08d5f12e9 0x26841d8853d1c0d 0x137c28e85151322))))) (q (q (q (q (w 0x2bbc4274f918a42 0x12fa577c0fb1a16 0xf0449144bf8776 0x1cbe19a872e9247) (w 0x26fc4e4853d1349 0x66c2244d0b967a 0x3984033419b8036 0x255442f896a9cc3)) (q (w 0x397c37f4f939d2e 0x198c59f4f959722 0x2c7c4a14663863e 0x25942c089629f2f) (w 0xd7c74d88629f33 0x5a40c44f9b963e 0xa0433141498292 0x198e7388a688313))) (q (q (w 0x258a534cf8f17ed 0x18b44ae4bf786be 0x12045ac4f9d9256 0x24d2240c349001a) (w 0xec44ca4f9f998e 0x3e8e02f84ad1f43 0x3e964df86571371 0x260a46bc8d712dd)) (q (w 0xd6472f4f2b9e56 0x3e9e33e8f949cbf 0x29a65348f8f132d 0x33326d0cda112dd) (w 0x1c3430d4fa98b1a 0x2b645228ccc9f57 0x34447844fad8b0a 0x26cc7398997130e)))) (q (q (q (w 0xfac4c14d119952 0x107c7ce88cb1d5a 0x2c6454684c90782 0x161456c886310c2) (w 0x37437b4e739cbe 0x178405281c10e3a 0x3ca40df8d4b1b92 0x1e8458c876f095a)) (q (w 0x244446c88990e52 0x25944bc828905ba 0x2aa41258cfc8383 0xc3c18883891c9e) (w 0x7043d687b910c6 0x25e419282dd0512 0x25944e4899b1402 0x236448889371316))) (q (q (w 0x34446548e5f1ce6 0x7067d582fd16a6 0x16242c587a118c5 0x3a1c5d282dd10ae) (w 0x154448488d11e12 0x386435e8489091e 0x28cc1884dc99c9a 0x195c3368557037e)) (q (w 0x29f43d087ab0e62 0x21844348ba7174a 0xb7424a858510c6 0x37244cb8e1f064a) (w 0x148470c8c070d7a 0x266a519ce4d14d2 0x28cc53ec9a90912 0x397c1358a690daa))))))) (q (q (q (q (q (q (w 0x9ac5af81c084d7 0x2c7c4b041c19f56 0x28ce597899e84d7 0x2f47cf8fa3134a) (w 0xf040be841f0212 0x132c26485bb01b2 0xbf45af8ca90086 0x1ca47d58d0b14d2)) (q (w 0x218454688631632 0x2c94597c867102a 0x316442b8ece9b93 0x113439687410e52) (w 0xec40f0825106c6 0x2cbc4ae8ad916ca 0x25bc4b184e116be 0x230444088f912be))) (q (q (w 0x3eac50e86d71b92 0x218a0f0c1c10dba 0x2c7c6548987199e 0x7844cb896116be) (w 0x3eac6858a69143a 0x7860e086dd0dae 0x137c5008c8f10c5 0x266c5878b5f163e)) (q (w 0x342c0f089a912ca 0x70436e8a1d0dae 0xfaa0e0cb091f56 0x77a0f0c41f1d5a) (w 0x70200dc01b073e 0x1b7405c41df8a2a 0x2e61d0887b0106 0xe864d686570e65)))) (q (q (q (w 0x2c3a226ca55056d 0x3acc4b741df83be 0x21845468f4e8e67 0x342c36e85511c3e) (w 0x2d4c52d85151f56 0x232a43dc1df05f6 0x29f436c8e931eea 0x39e4399828910f6)) (q (w 0xbec5a98d0b0dba 0x77c52d85151f56 0x38541e081e090f7 0x1ccc43d8e4d09b6) (w 0x145468586dd1cf2 0xbec5a98a5b1f56 0x77e0ef8f5303be 0x786749863d1195))) (q (q (w 0x3e8456c8a170959 0x7844e489a51c9a 0xf41d186090cfa 0x39405e86d90812) (w 0x2f941bb884f0a72 0x2a640ee81db06a6 0x137c178853b059e 0x3a2c5af8d0b0dba)) (q (w 0x213a01eca850a12 0x142417882af0336 0xdda072cb5f150a 0x2a6401e81dd02e2) (w 0x2a1407280fb059e 0x3b7468586dd05e2 0x77c1788b531f56 0x26cc2a089a6807b))))) (q (q (q (q (w 0xdd401e40e59352 0x25d201ec1df05e2 0x249c16540fb8dba 0x378444d417183b6) (w 0x35f42128dac8337 0x26d4380852d0dca 0x29543de8aa110ae 0x25e43f287290dba)) (q (w 0x29f45008ba51042 0x226446c89111336 0x29545a441df8982 0x2ddc31887e50782) (w 0xab405e86db1466 0x1ba418e86cd09be 0x2f8a0f0c03d06ea 0x25cc70c83b1162e))) (q (q (w 0xf045d284c112e2 0x77c0f08e55083e 0x1b3426f837516be 0xf3a0f0cfab007a) (w 0x1cb445583ed06be 0xfb63c184c1199a 0x387c54c8bf315dd 0x39d4128835307da)) (q (w 0x20543328b6515b2 0x21643948b1914aa 0x17fc0f0885710a2 0xdd45af81df0982) (w 0x3eac01e86cd09be 0x20441f88ccc83bf 0x2f8c3f28a5d1622 0x27244d289951f42)))) (q (q (q (w 0xf47d58b5f03be 0x2d4c1ba86cd09be 0x78636e89be83bf 0x25d21f6cb091365) (w 0x2d7c4c343f1974a 0xfc436e8e070762 0x77c1f684df1612 0xfb601e86cd16a6)) (q (w 0x215c78586db1359 0xdd40ef8b090e52 0x3c221f8cfab16a6 0x1ca442b83f11612) (w 0x2d4c1ba81df07da 0x2c244cb43ed9f56 0x77e1ba81df07da 0x3eac36e8b091439))) (q (q (w 0x2d7c50043ed83be 0x1ca458489a91042 0x27244cd8f0310ae 0x92c62543f189be) (w 0xc4418784b10266 0x1ca452a87a91722 0xd6419286bd091e 0x34441d8885710a2)) (q (w 0x24244688f0912ea 0x162c2c485851dd2 0xfc426f829316be 0x385401e86cd06ea) (w 0xfb45a98fab03be 0x77c1f683f11d7a 0xf43668b5306ea 0xc8c7b041df9f56)))))) (q (q (w 0x77e58481de87db 0xfc64288a55118d 0x77a204c5811749 0x1842bb442585fa) (w 0x15de2868d4880c3 0x3672318ccab10cd 0x364c3ed463d8152 0x1d4c31e80c3053a)) (w 0x4fc21687350e4a 0x111c37284a9044e 0x89e5468a5d0916 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,188421),(2,123156577083445),(5,136904634491092),(6,139101912670389),(7,1387139475112747028),(8,140706207402770414577313733230421839910680591713272024777334243332),(9,113261375897747),(10,113261375938718),(11,113262785314974),(12,8486470648993630453907),(13,8892371083356909519016),(14,25692219556204164505796614),(15,4612172457768370216980),(16,6789190041979644567688),(20,139104932864184),(21,208915598319653),(22,231455318540343),(23,7859218286896368222344),(24,106663500726279),(28,106663500726409),(29,106663500767378),(30,1121528813870030941),(31,109414427410578),(33,13423149193),(41,15089778950057228369924),(42,1067474619869798548),(43,11216124833512066236456),(44,94569275646117),(45,1540281106246066198),(46,210013902397502),(47,12544348970109601751060),(48,9298167940976811278509),(51,13691617436),(60,131952670105653),(61,14942214005766452543494),(62,1540284404713824278),(63,4612172460519297032262),(64,563010432735363132),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,106663500726277),(72,16711876777),(77,11437233557519181594646),(78,792373507637275007030577659936),(79,117110606307492),(80,2515206976177037316018260806860804),(91,17181909161),(92,38884462681219821200755357478489964690),(97,1243022086335799314),(98,1243039678521843730),(107,65289816507438525834215560),(111,1252030385236402194),(112,1252047977422446610),(113,128651249950725),(114,9298167939327274491990),(115,106664910143639),(120,968380583385489559),(123,294039193638799079681559458095200348553352),(124,104465886920853),(125,120410885242938),(126,170427993727014),(130,1801469539775602706),(131,1724175665335251888982071854546948),(137,75263528436841002149675144),(149,136351656124469),(157,1441185969377509405),(162,131953878425658),(163,1008925078082298014),(164,123157987205275),(167,118761551593629),(168,1135028614817333413),(172,11437233557518980227103),(173,76473450434700800018784457),(184,127005942538403),(193,1297089471455674396),(196,2176968032516986634260),(204,130869835760325128897200163),(205,72846303932862655343345815),(206,102266125508775),(211,1013431426488434778),(212,123157383282747),(215,10773132750418941878306),(220,94569275629730),(221,103915929772194),(223,170427993628707),(224,75264524642102268499763368),(226,421967250557172199599835668075929242042372),(228,10847144907794660253730),(229,1693419986855059509),(230,118211795796151),(239,1121528813870055605),(240,138551015473242),(241,1711436585125765173),(243,20771053554488755553363354739495976964),(262,6369414459848786694579663816376346),(263,1058459173606678686),(264,14499523693536048365572),(265,1697925783156621341),(268,1342130966160039973),(270,1342132618984276011),(271,96725429042773705840017453),(273,1039907414219230883934222991364),(275,69288544809297669871829914305840594948),(276,131955623100457),(282,9445818464105330491560),(285,3320792278522405650501),(288,1441184869865873447),(289,117110136447140),(294,176480005750843),(300,15503581355),(301,999917878962143406),(303,1080992568933204166),(308,2292105426830165765949484571869188),(309,1720492717614284886),(310,72544072401402752723656840),(311,11437526295343385591830),(313,11216124826914795126824),(314,206716306915383),(318,97318457409704),(319,11806353090426855424029),(335,127243427452557489923858453),(345,1139528917520392361),(347,210013231210551),(353,1396148323769171990),(368,1121522766086627540),(371,11363739314099805511700),(384,74961259975859206752632996),(386,948299853193923863182257569851),(387,131956831289385),(394,1008923976758190138),(403,12765570287955625025562),(404,210014103625807),(406,208915598368813),(408,1387139475112828948),(415,210013633912911),(416,112162871140533),(423,138552223965370),(424,136905372737705),(427,11806353088777319522335),(430,1396163716932083743),(437,14094708618988599263279),(438,14094708618988599263263),(441,12819316918),(442,16711852216),(445,563016480385065045),(446,132506654990534),(455,1441249191564607520),(462,1724932538856038453),(464,70730056491688949046755354),(467,463922444169076791),(469,28683073642020578131875751797128059012075118182404),(471,4612231013362437890104),(474,11953868503918762827842),(478,112163609419970),(479,116561924366530),(485,16711950519),(486,463919145969926223),(487,31240734963913968173390586858857147265287748452358),(488,12027736550504854519879),(497,963883583378350274),(498,1035941177416278210),(499,69521204585165703364550792),(501,441404446032224311),(502,14499483149046451929092),(503,6789212563826609037448),(504,209469448831070),(505,234990830374753901008364076009824521238251360695222278),(506,127006881472551),(508,8302007728900203421846),(511,118209782390950),(512,563009333559517239),(516,563003285910020155),(517,210014103625815),(521,12618036870511374032969),(523,623989487541891404519271268436),(524,119860459299015),(525,128656686538949),(527,132506923622598),(528,11585118260682169860122),(530,136905372786869),(531,12986944728738331992133),(532,210564866203708),(536,12617996333166656921622),(540,7969948313477736579208),(542,77380144857959665627627696),(545,15436415097),(547,1711436583985127484),(548,1040449175090118822),(549,58492846981491014125376546817803092000),(550,227055661441079),(554,139104396091548),(557,128452427041132916654030918),(558,972891332455989384),(559,9445818463006825767088),(561,15503843531),(565,72846304040971588737613878),(567,106390084249006641569701961),(570,12396716465226540220488),(576,633901773564598942791458267304),(578,1008921229322191048),(579,72543814291112455550042248),(588,14647124667723489001476),(607,8117540287063462060180),(621,623989487541891404515513090118),(622,999917327796682898),(655,25637150814),(657,12618117933655130808342),(667,115465033769530252841336863),(686,1947341606001797778061369811271684),(694,139103322218668),(695,139103053717676),(698,1711436583582212125),(699,1121520016971964564),(700,933444572722413705096765423620),(701,309514631529439382345565126660),(707,103366736641765695558180895),(723,1693419986049638456),(724,16711753897),(728,12544200349672429731907),(736,1585320401323098129),(739,130857387548873),(741,11363464597822077575204),(761,37726237701609613682603340368872850858710633857028),(764,3547447),(769,1053968770065039466),(776,1071983719337189542),(781,140754200305845),(791,208915598581789),(792,14130642861308592717904),(801,139104932864216),(805,60153611234756722313895573175625154594),(817,1153054011261845679),(818,14094897792715420532815),(819,131955758006358),(820,1711436585461309485),(823,12987070831177367224400),(825,132507057873052),(828,210014305083451),(832,131956429095008),(843,9298280541413258469545),(846,1076489519061254295),(848,1080995317913600191),(851,8053252101),(863,237501088940082),(865,1387141674270367780),(872,12618036868861838139465),(886,1071983718397493406),(891,14610172612439680614406),(903,1387177408398270500),(906,14351864145614343290884),(907,208915598770235),(908,14499438098204019703812),(909,567654460912504313331212611933283467526150),(910,14647012050793696116740),(911,968375087236718755),(912,14794586003383372529668),(913,14942159955973048942596),(914,14794631044877875544068),(915,15089787958356128956422),(916,3449173),(917,210014305083486),(918,12544348973408069525572),(919,2535454721948247244815093119107076),(920,3547457),(922,14315015698961427202052),(923,63140865375838991487669998701407944708),(924,14610163604140780027908),(925,14794640053176776130566),(926,14942204997467551956996),(927,129660910084843282132140099),(928,14351918195407746891782),(929,116561655308372),(930,4169360525259826651209),(931,127243058445614023782727747),(932,227055728476210),(933,1947346557762028715567063146561542),(935,3219733),(936,3252501),(938,2498837),(939,3350805),(940,3186967),(942,3252503),(943,1053968770064572488),(944,119988322814695694584037380),(945,3219739),(950,69958675637457903765516631982135623684),(951,231453774987314),(953,3186983),(954,100616455241791),(957,13423149159),(958,3186987),(959,3219755),(963,235302065684530),(966,99516809379901),(969,15436677288),(970,3449141),(972,16107765928),(973,3547445),(974,113261375971486),(976,3449143),(978,113262516822174),(980,3383611),(981,3416379),(983,3547451),(984,9150409311109021220904),(985,106663500726289),(989,1950092727538876448),(990,3383643),(991,3514711),(992,3514715),(993,3416411),(994,136351657132089),(995,3252549),(997,3187015),(998,3252551),(1000,8265114223706931101832),(1001,1040455223880638665),(1002,3219787),(1004,873799495061880978),(1005,229254751731762),(1006,441402797100351538),(1008,14462751801482010001480),(1011,14020088499304699224117),(1012,1071983718196175017),(1013,2580789),(1014,1004407182790541471),(1016,12654903335411828588576),(1018,4612194975768654815305),(1019,981891382267494490),(1021,873800593164091450),(1022,873790697559441448),(1024,1035941175671111782),(1026,1121514518541164702),(1027,3187039),(1029,11363464596172743024660),(1030,1531290399598616581),(1034,3514721),(1035,927851486079336520),(1037,3416421),(1038,3449189),(1039,12986944727088997507152),(1040,12544200349672563974212),(1041,1878054926387961875),(1042,3416427),(1045,1053955574180593770),(1046,11363464596172608782371),(1048,972895730032459922),(1049,1008919577906888800),(1050,1135013769598091388),(1051,873798394140835894),(1052,7600918848713849757846),(1053,963883581633183830),(1054,3800452668132514504777),(1057,122060287959223),(1058,132506923622566),(1059,1711436584052023349),(1062,169328750534697),(1063,828761848514101396),(1065,120960709206164),(1066,8265042167210055508026),(1070,208922041360443),(1071,1396149973036736534),(1078,210013633863759),(1079,4612100382032457539620),(1081,1139534415213011092),(1082,176480005750844),(1083,1121498024120860724),(1087,4612172441276031369264),(1089,123709756727479),(1091,132506654728361),(1093,986407080079646870),(1095,3579091736499086336029),(1097,25635856415),(1099,9150593984536293089332),(1101,113261375897751),(1103,230905831325749),(1104,579387977797812130688010534940),(1105,968378385838825619),(1107,1711436584387780661),(1109,1540348726211158023),(1111,11363757330148522106900),(1113,30830375736082308503060484),(1114,8302039254095380144290),(1115,1720437187243892823),(1117,131954818596918),(1119,210013029621815),(1121,131957099831405),(1123,210019204644958),(1125,114857251076368393546711165),(1127,25636356155),(1129,1441255788365873184),(1131,1135035761172521014),(1133,126458199482454),(1135,11806479191216354689072),(1137,11806479189566885912624),(1139,1004421478052601992),(1141,11437260581316170539046),(1143,1139547060199948383),(1145,12986944728738130665545),(1147,569483248557709473859642834972),(1149,563009330740633622),(1151,2089303612203088261587729672962052),(1153,2556458485534353883641903864349976313585440539251493093380),(1155,115463853794963155640057911),(1157,15436415089),(1159,981897980142665818),(1161,126458468302938),(1163,999917878961954975),(1165,131405465313438),(1167,905324691983769766),(1169,972888029558005829),(1171,1040436529632567462),(1204,1053942376483864633),(1259,623992510225384346253630734442),(1263,1117015867253227609),(1264,16644964582),(1265,136355549855864),(1266,69521204585165703364550825),(1267,7896107283536841220150),(1268,1008923977697927257),(1269,100066833408057),(1270,905324691513983140),(1271,113648177637759680863010872),(1272,131956428709984),(1273,127006882062505),(1274,1040449724912951465),(1275,118761685827767),(1276,1715930838233284644),(1277,207266331328604),(1278,14462598659850004201478),(1279,1582191371073917402547305542893572),(1281,12617996333166656790595),(1282,208915598770229),(1283,208915598811189),(1284,210014103363639),(1285,3383607),(1286,12986944728738332057629),(1287,12629004750034642023317240070635831300),(1288,1121528263107018804),(1289,14499483139698522718212),(1290,1053968770869878868),(1291,3137877),(1292,14351958748145626693636),(1293,9150544393257775521846),(1294,123159933796447),(1295,3481957),(1296,131956429357152),(1297,14020345250115876519990),(1298,1630363545428901930),(1299,127007418998942),(1300,1085478023397236905),(1301,563010433742094389),(1302,1630371791967707210),(1303,1630365194897940522),(1304,11363757331797856657444),(1306,127008023060646),(1307,136905372737752),(1308,136905372737751),(1309,114857251031325798189924406),(1310,116554340130821),(1311,1040449725718405270),(1312,1531273906991308805),(1313,4058562950183015301158),(1314,3137879),(1315,3615985224646505488434),(1316,1387139475112869893),(1317,1387210943570026501),(1318,76473450434700799750308000),(1319,959377234837668009),(1320,140754200305877),(1321,1711436584387829820),(1322,3383679),(1323,3137913),(1324,25300942910),(1325,136903694655657),(1326,3416405),(1327,1085497266528452719),(1328,267424670415232505818739146772),(1329,3514709),(1330,7600882812768259309608),(1331,210564597612600),(1332,119861130461267),(1333,36573400640615597048528916),(1334,15436029957),(1335,121510263562434),(1336,819721658540924933),(1337,15503507567),(1338,1135044011402985656),(1339,118761684983831),(1340,210013231210558),(1341,5111721881939927434560643732561973),(1342,1008923978503028819),(1343,140754200223945),(1344,1252047977422446613),(1345,1040432681274646678),(1346,136903694672053),(1347,1720503715952509022),(1348,1121523313090568342),(1349,136903627808952),(1350,3416445),(1351,1135020367473262716),(1352,1040453574143271062),(1353,12544348973408136634373),(1354,3800398606792762212393),(1355,208915598639163),(1356,1121500773102297238),(1357,136354072313897),(1358,14020579437296499826773),(1359,16980582625),(1360,1860035030454779983),(1361,4464548963385917030456),(1362,136903493492920),(1363,4612095893827939188789),(1364,25636233278),(1365,132506655056079),(1366,116559507824724),(1367,4464508416693807546400),(1368,18611017479185178991377928238252908562),(1369,3449209),(1370,1117010918443516017),(1371,309503750237832158852378001430),(1372,990910679573176521),(1373,8523395679932774949014),(1374,132506654728355),(1375,1396149973036736550),(1376,1013430327178879126),(1377,3416373),(1378,25636249679),(1379,18740564065546316900859940),(1380,1720433887635169342),(1381,17181909173),(1382,12544200351321898524740),(1383,65289926922145505737105461),(1384,14130642861308324216864),(1385,1040432131384615062),(1386,8523224525002375504008),(1387,130857387614409),(1388,210013231177790),(1389,130857387352233),(1390,563010433809350718),(1391,3121493),(1392,3121461),(1393,169882935853116),(1394,13909268418326325510214),(1395,16711614553),(1396,136903694672041),(1397,242661032893111665791353634836),(1398,12618072894360322195535),(1400,208915598811228),(1401,3137917),(1402,1035941177416278213),(1403,2892117),(1404,1117005968963780728),(1405,11585118262331840045082),(1406,554662427010529426012456075414),(1407,114859537981652103437107245),(1408,3137883),(1409,115158154280041279920726066),(1410,1715990219712815157),(1411,972888033584619591),(1412,16711868597),(1413,470968576149796767899684002923542193684484),(1414,7748157799204035661956604951134214),(1416,3383639),(1417,1053941277240696884),(1418,15973802023),(1420,3449175),(1421,14130629347210840129606),(1422,14463967762934093062150),(1423,25636356151),(1424,13909259411126936551492),(1425,122060287959199),(1426,210013231177783),(1427,828755251310133297),(1428,208915598639157),(1429,126458870956128),(1430,210014304657455),(1432,187475122028636),(1433,65289890294415920855236744),(1434,131954818023527),(1435,12544222869869992517705),(1436,1040435979809530006),(1437,1387175209643450404),(1438,1008926177526521949),(1439,1441184320042999840),(1440,16108011688),(1441,138551887888425),(1442,29622150964808873643917362),(1443,15503769711),(1445,109963645952058),(1446,3791251922284464986053451287997968896386711556),(1447,208915598762044),(1448,8043757814362546061384),(1450,1080966173539803194),(1451,131954818629690),(1452,9445818463005818847400),(1453,206720602153048),(1454,1040453574143418569),(1455,16711753909),(1456,1535796199658586172),(1457,1396146674501828646),(1458,210014103674967),(1459,1720437187243941975),(1460,13909390018814799421462),(1461,210013231210555),(1462,131956831895610),(1463,4612172461069388365874),(1464,37782916801083178608140338),(1465,23019241566),(1466,127006882062499),(1468,12986944727638820446288),(1469,140754199945385),(1470,15705358435),(1471,11363464596172608708628),(1472,67707446794746100534542494),(1473,138553901154377),(1474,102266796671027),(1475,16711876791),(1476,8892159406476499427464),(1477,945892579065248356638372061245),(1478,7969961814379067605128),(1479,12544457057050213105732),(1480,25636487227),(1481,14130620340011451170884),(1482,3137847),(1483,231454378967090),(1484,103065095523208642578538569),(1485,106389641527148872808964169),(1486,136903627710648),(1487,563000534647611414),(1488,562165081495519316631958159016609311752198),(1489,56221692002950627728179250),(1490,68725785722939),(1491,68726725263419),(1492,25300811835),(1493,1121514516997472392),(1494,109963243298868),(1495,563010433742258268),(1496,37782510954696409776357408),(1497,228705801322558),(1498,563010433809367132),(1499,1121517267924459668),(1500,563010432869826620),(1501,4058725100662133604402),(1502,63477574189987661186125746889952919618),(1503,37782326334113491792052265),(1504,98967321714740),(1505,563010433741979690),(1506,33249076024624198285975602),(1507,7768472397062134532826321398136836),(1508,27716862011),(1509,14352066847730554765318),(1510,9187519003931237343439),(1511,25637543998),(1512,130857387237539),(1513,8523224523902394065032),(1514,851282596235452572),(1515,945890766119299340358575153234),(1516,139102851514458),(1517,11363685296194319745077),(1518,1396148323836420134),(1519,14094753658283743445023),(1520,1053944575775555645),(1521,12544222869869724082244),(1522,122608365813934),(1523,112712626946228),(1524,210012559884319),(1525,210012559826975),(1526,15495828025202067570717),(1527,1040435979809480854),(1528,1414163272303042586),(1529,1040435979876753577),(1530,126458065264724),(1531,119858981978175),(1532,131955623256148),(1533,210013902397534),(1534,1720433888440623195),(1535,16711753912),(1536,4612231013361833705528),(1537,972891882211803305),(1538,1711436585126076507),(1539,963886880704323638),(1540,15973802055),(1541,15503056967),(1542,68726859595835),(1543,140754200109240),(1544,97318457401512),(1545,11437233557518980358191),(1546,563012083009699932),(1547,563009333358198839),(1548,77380144799411771899830473),(1549,1540281106246066246),(1550,210013230972959),(1551,210013230915615),(1552,11437481256048577101871),(1553,981901273375367252),(1554,1711436584051974173),(1555,1711436584387518493),(1556,963886874597425235),(1557,131955624050772),(1558,131955623403604),(1559,15532428756830967447588),(1560,131956832108628),(1561,4464607515128942485560),(1562,7969898764534040232084),(1563,1855516035516899364),(1564,209465085984824),(1565,25637544127),(1566,8523409190181431484612),(1567,1085491218744918185),(1568,7969898764534040232086),(1569,140754200109225),(1570,1747442836787339282),(1571,98967321780281),(1572,12617996334815991488534),(1574,131953476304948),(1575,102265856663610),(1576,8265123247402617921620),(1577,119858042708058),(1578,15385620503041577467954),(1579,117659019452502),(1581,98967321780276),(1582,126458065084500),(1583,12544200349672429731917),(1584,12544222867670566584397),(1585,3456766605433942619774236396823993001365864454),(1586,106663500832919),(1587,534855080350019732779898961975),(1588,441397847418904617),(1589,139103254110304),(1590,17181909175),(1591,13355938164705535516714),(1592,16711950517),(1593,27918057531),(1594,138555109474428),(1595,3858156880637391879129872562009310750438457350),(1596,11364045560524539576340),(1597,52178243255081260601996605983754985491),(1598,1878054926186668085),(1599,481941791286378546),(1600,1243039678521892885),(1601,17181909193),(1602,1441211808303480877),(1603,1711436584387567645),(1604,102762052371028396944760900),(1605,140754200109239),(1606,131953878057001),(1608,92365486776373),(1609,139104327958618),(1610,207996897813956154959459385348),(1611,1582216135013560243774555336785924),(1612,9445818463005818986669),(1613,102762273731957281459183645),(1614,15121510078609214046209153087049875460),(1615,109963243364404),(1616,3137857),(1617,104465954168855),(1618,140754200232119),(1619,14697857031),(1620,1008923978503880793),(1622,9445818456959444811977),(1623,118210252177591),(1624,9445746396616224669777),(1625,29622077177831479294066738),(1626,8523404688231541416137),(1627,120960709206212),(1628,1878054926790713394),(1629,1878059874593038386),(1630,122060220833975),(1631,126455917781044),(1632,37783396411924394239557688),(1633,136355549446196),(1634,140754200223928),(1635,119860189937705),(1636,208915598811195),(1637,14351949740946371952644),(1638,12617996333166656921670),(1640,1121523315708190921),(1641,118780540864369113610452996),(1642,11363577201006901370909),(1643,11363577187812761837597),(1644,127248593063336578107744306),(1645,128657222557782),(1646,999917329072120009),(1647,1711436585126027349),(1648,11437233557518980341782),(1649,1693419986855043128),(1650,963862687354896441),(1651,1720433888440623191),(1652,227055661408311),(1653,14499546182396724600850),(1654,136355146301539),(1655,127008023060630),(1656,16644964520),(1657,13423149177),(1658,1878059875398467634),(1659,127008023060663),(1660,1080992568462663776),(1661,1053942376752324671),(1662,29017097570010325495971846),(1663,125736255201669285199405106),(1664,1139534415280119956),(1665,77379554481080115716661397),(1666,127007419056286),(1667,128654940856372),(1668,563009333357953084),(1669,1135030266031145053),(1670,229253677752355),(1671,1121506819946389670),(1673,12986944728738600517663),(1674,227056332455986),(1675,90069069184355891866329122),(1676,927837192025522297),(1677,12618009845614873600022),(1678,16643334151),(1679,12617996333166656446483),(1680,16643334161),(1681,36573585139585928240005176),(1682,9187478464378637549622),(1683,8154433759264740901000),(1684,1117021365884354671),(1685,12617996333166656397331),(1686,196271215050812),(1687,140754200207544),(1688,1040435979876753583),(1689,4464548966684518973457),(1690,1787975233433673746),(1691,927841590474686518),(1692,119858042642522),(1693,140754200305865),(1694,927840490963058740),(1695,2285845),(1696,229263006474299),(1697,1035941175671111753),(1698,68623058633117540774133881577303752708),(1699,6369374840931900075437192479227932),(1701,1396148323836420118),(1702,130857387352239),(1703,130857387614403),(1704,6937272407523680820169070895939602),(1705,104575662488404121520398365),(1706,29621929590366440528429076),(1707,175925887434769),(1708,16711753911),(1709,16711852215),(1710,10183012602437211217941),(1711,563009331009085466),(1712,14056842373115293614154),(1713,8892402629995650212009),(1714,1711489362824749109),(1715,208915598319661),(1716,231452701007907),(1717,102265856598074),(1718,11363640238757300838436),(1719,1342104577746755623),(1720,8892344072204908544136),(1721,170980635459634),(1722,130857387286697),(1723,6937153604574684619672273482842194),(1724,117110606332085),(1725,1013430876867567764),(1726,208915598639149),(1727,15503843494),(1728,770036485655017984006213910532),(1729,123709890928812),(1730,209463542431794),(1731,210012828524599),(1732,1080990367426560146),(1733,16711950520),(1734,139104932995241),(1735,1067465274222354596),(1736,140754200232105),(1738,140754199961769),(1739,72846562344937013135327407),(1740,210014305083454),(1741,11806479191216153337904),(1742,126035128795223068785655858),(1743,1085496718316462281),(1744,1135009372893061174),(1745,170980568391735),(1746,563016480049528885),(1747,1387139475112869933),(1748,106389641527147773230243913),(1749,210012828524606),(1750,63140865311457343957919810942190796804),(1751,210013230948383),(1752,4464553466435654320178),(1753,16107765881),(1754,623996741834678803559212351544),(1755,120960776315061),(1756,1693419986183954488),(1757,11363640236558076231700),(1758,36573253062157757671997462),(1759,123709353722004),(1760,199019188805674),(1761,37782916629923850497703956),(1762,139104932864215),(1763,1121523313560445097),(1765,230905831194677),(1766,37782326334113491792052244),(1767,7748118180286484955518932774682630),(1768,1040438177691877522),(1769,1121528813467656393),(1770,14094366437786567262314),(1771,8486511180289757937703),(1772,1724947380451057705),(1773,8523301082347682996388),(1774,118210252169385),(1775,118211795779765),(1776,1085494517682479270),(1777,131955757621334),(1778,117661166936150),(1779,145655974592827369775372087065332959723524),(1780,231452700983333),(1781,1071983718397567134),(1782,1878069771338784859),(1783,8523364145386782736542),(1784,1040435979809628329),(1785,1085498917339250839),(1786,11806479191216153337888),(1787,1040449724778561682),(1788,855785096552431775),(1789,123709958054071),(1790,4612172441275964235802),(1791,1071983719337238694),(1792,120960709206197),(1793,972878685320314901),(1794,12618117935304666701894),(1795,102766738411480520912969796),(1796,138554572243065),(1797,116559507759188),(1798,138555110064252),(1799,1117015867252473951),(1800,1080987070233444447),(1801,1035951073959657567),(1802,1135030265761988703),(1803,138553901514876),(1804,963886880972759098),(1805,127006613454994),(1806,1117015867253129305),(1808,8855473106452666024104),(1809,123156577443936),(1810,138554573144173),(1811,8634031099576356520025),(1812,1711499815500619836),(1813,11364230279586041364582),(1814,103366241099924),(1815,136355549495354),(1816,940910601334190783687191593080),(1817,837768498012176421),(1818,1720433888440598590),(1819,1414164371814653978),(1820,777501304935034428973220593690),(1821,1080990366889271354),(1822,954873080286224471),(1823,115763502485010223566135408),(1824,918837140468826260),(1825,9298167937122211668057),(1826,873803341943267476),(1827,93700015981232877589741606),(1828,100617461989524),(1829,14094366441084967092286),(1830,1135024768069632083),(1832,113262516879511),(1833,1085494517615059102),(1834,1711496513744511068),(1835,1080992566852051016),(1836,1139532216458059970),(1837,128655343566911),(1838,138550948364351),(1839,12483739711),(1840,7527118359970660556956),(1841,138553901154425),(1842,779216205366214819),(1843,1035941175671111801),(1844,15503974607),(1845,9298194964216057405525),(1846,136355549462582),(1847,1116992771199557683),(1848,15503597743),(1850,1585390220445679633),(1851,126456320278591),(1852,9298167936026860560442),(1853,1080966177231274096),(1854,123709823819957),(1855,109963645616191),(1856,113261980008599),(1857,102266662002749),(1858,1711470125062791260),(1859,68726859464763),(1860,9298240000219713241181),(1861,9298167937128117018710),(1862,138550679928895),(1863,8302025745497400500383),(1864,136355146694762),(1865,9298212978621948969053),(1866,126456051843135),(1867,131953610063935),(1868,131953610522678),(1869,1896049531674861590),(1870,1008907483748769950),(1871,1720503712730660958),(1872,1008922878186299481),(1873,136351656640575),(1874,1720507014755827806),(1875,954862088324022309),(1876,8265096218102433816648),(1877,1053944575775580218),(1878,138554169589859),(1879,1080973874215321658),(1880,138554572865660),(1882,138549740404809),(1883,138549740404849),(1884,14020579437296499900508),(1885,8265096218101628436561),(1886,963886875000168532),(1887,1116991672023973949),(1888,562184687527292841289387631046402339225628),(1889,579420623296167992880735682645),(1890,229256563884085),(1891,123709756711093),(1892,11585118262331840045098),(1893,1053968769125048378),(1894,9335137998564702781628),(1895,25502392365),(1896,14315177848892333588552),(1897,63140865341167904900768945786106986500),(1898,32342234058941789287006258),(1899,175926021652497),(1900,9150512907099087233144),(1901,571695147338808715857160814558268467757060),(1902,136904701305001),(1903,14020561426196525269084),(1904,208915598639181),(1905,208915598680141),(1906,841825826218405933860268695589),(1907,1720477324317278260),(1908,1008923977697714248),(1909,129208119845033),(1910,963872586918969395),(1911,11806461176817845182512),(1912,17181909205),(1913,1860040527677186101),(1914,120960574890165),(1915,10182985580289221427221),(1916,140754200207529),(1917,16711852213),(1918,8486511197878789914713),(1919,1013420429225042077),(1920,126455917781049),(1922,118210520432791),(1923,14020489368602487259222),(1924,114857251031326899714867286),(1926,9298122900026426335321),(1927,1878054926186668087),(1928,8486457105753718923357),(1929,972894628306198676),(1930,1711499812279394396),(1931,972882535221813384),(1932,8302034753247350751389),(1933,1080962874132111419),(1934,93095921997267403016724516),(1935,8855391985029557723223),(1936,1764775156535430739303266443640836),(1937,1135043461243666541),(1938,8458388797232971942110769208344602),(1939,1053959967998795862),(1941,14020660531780699783226),(1942,72846562218810382696652936),(1943,126457259958374),(1944,125736255201669285132279858),(1945,140754200305847),(1946,15436677241),(1947,99517682000020),(1948,1693479915943305304),(1949,8892159405376853581960),(1950,534854177640611173770177265800),(1951,102265856516154),(1952,136352864600167),(1953,104465887043743),(1954,11584929111147557642266),(1955,1032559564415918351057835573252),(1956,123158724927584),(1957,1693479915809087576),(1958,7859218291844841652372),(1960,9445818464107209547949),(1961,16711868585),(1962,131954818097264),(1963,8265105217602691178554),(1964,109963646017594),(1965,4464593998832300654642),(1966,126458870571104),(1967,23576045938027306615455760),(1969,76170960720856717403619354),(1970,1035951067718426709),(1971,16644636785),(1972,1117002666804420677),(1973,16644964552),(1974,16644374641),(1975,4464553466435654311989),(1976,15827702779844263198742),(1977,1080981572541161561),(1979,128654135664746),(1980,8634040113372681027673),(1981,792368671343709745354696278044),(1982,126456051998774),(1983,900822188176105523),(1984,1117009269243183173),(1985,1724945183575547960),(1986,6863008549516570509404),(1987,127005942538409),(1988,6789226077374068842632),(1989,56497301542742076772539275214978719764),(1990,557140121031358052949762261152),(1991,119861129420883),(1992,841874491201744151752515264603),(1993,11438062289678129561622),(1994,210019204644974),(1995,1720475125294022708),(1996,1008926175513010230),(1997,51680737927190),(2000,1135017065582338117),(2002,1135035763588440154),(2003,210022761447606),(2004,12617982822367774810182),(2005,136905372737717),(2006,3579064714901322252350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474192 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7620786890c8d 0x33bc56b80ed1be5 0x93612688e28c7b 0x2eac657816d1d39) (w 0xbc40e0468985fa 0x1c6c37e473383be 0x134c0bb8d048e37 0x3a4729803a8f07)) (q (w 0xb7c671403b81da 0x3a407b803e90f7 0x141c02082f901da 0x280627f8aba81ef) (w 0x242519cb691b71 0xbec0ef4abb8a2a 0x2c3e30a8af895df 0x1f6a26ec4dd1075))) (q (q (w 0x20da2f4c4930bd2 0x9d417482e514ca 0x5c00a80130d8a 0x5400b8dd09077) (w 0x350c58bc0130f3a 0x186455d87fc965f 0xe421c8b171002 0x5400b8013007e)) (q (w 0x2c3c597881709be 0x42a3fecb171002 0x1cba587c0d1030e 0x2d261af82d70502) (w 0x5400982f70fb1 0x1b4c41547d9802e 0x2da628b8d7096a7 0x2942418c4fb1061)))) (q (q (q (w 0x141421c4b778e1a 0x122c5c982b69757 0xfc01c8baa9727 0x205c00a80170026) (w 0x1aac2024bab965e 0x1e7428e8c431a1e 0x5c009803f0072 0x1aae5978817002a)) (q (w 0xe45978439102d 0x5400b8013007e 0x310e59788170a3a 0x20d408986d71701) (w 0xadc43388150cde 0x1aac3ec8d370ffa 0x2da4419840508da 0x205c01c803f0a22))) (q (q (w 0x540098c43165e 0x12cc0174113802e 0x5400980391136 0x1b6405c402f802e) (w 0x44c3fb8147005e 0x2da462185110806 0xfc01c8b2f102e 0xbe00a80170026)) (q (w 0x4c01788311755 0x3622017c017002a 0x4c00a802f1c36 0x16345b9402f802e) (w 0xa0c54a403980b6 0x1bfc6508d9a8173 0x15f42c284dc8227 0x1ff452c883a828f))))) (q (q (q (q (w 0x51a26ec02f15f2 0x51e00b80150026 0xd4c1af82d3106d 0x2be43fe8b5a8d57) (w 0x2a0c73347d9805e 0x5400988370fb2 0xbc57c889b002e 0x20da3fbc2750fb3)) (q (w 0x2c7c38087758eea 0x54009889b0f3a 0x8ac0fb4817802e 0x29540a388169063) (w 0x2be43fe87f7107e 0x1ff43624147805e 0x1f6416f802f15f2 0x183a3ecc02f15f2))) (q (q (w 0x4c01f879d179e 0x20fc52a8015002e 0x1745a9403f8fb2 0xd7c58b87f79002) (w 0x205e3ec883f14aa 0x20fc52a803f0fed 0x1e7400987750fb2 0x205c44d8017002a)) (q (w 0x226c3ce86aa8eeb 0x1fde00b80150026 0x1fdc02e803f1001 0x1fde3ec883f14aa) (w 0xb5417682231a79 0xc444d879d05a2 0x5400987b3011e 0x2a3c3ec8ab3002e)))) (q (q (q (w 0x1b6c41542d18eea 0x33f418847f78fee 0x1fec14483250712 0xb4469b82df0fee) (w 0x5400987b30062 0x21043d58147002e 0x2954554884b0e62 0x200434887d9107e)) (q (w 0x1dd454784dd007e 0x88a01fc02f15f2 0x29941bc414785ca 0x2a3c0a381e5007e) (w 0x2be43ec8ab30eea 0xc404787b3005e 0x1aac00b80150026 0x54009889b0f3a))) (q (q (w 0x109c2544013802e 0x2be40098d18802b 0x19743724013805e 0x198460240178ab2) (w 0x2e6c57b8b36805f 0xfe31289888063 0x24d2047c7dd1295 0x9ec35b42d1909a)) (q (w 0x1bf4128870089bb 0xd404d88c08cbb 0x3b451f46ab8066 0x2e340b78afc8eeb) (w 0x1e76020884301de 0x3c150813f1929 0x3da007c1a5000e 0x2c6c6d540f787aa)))))) (q (q (q (q (q (w 0x291402d47b38b1a 0x122c5b747d99b56 0x1fee2878d008fef 0x198c11a480181a6) (w 0x20ae53b8d4a902f 0x295442087c317ad 0x394c6fb4833907e 0x135426b80e901da)) (q (w 0x6f452140e99556 0x2b5c1ee867d0c1a 0x20de1778cae906b 0x20ee4ba828912c1) (w 0x4a44dca67117d 0x28da34dc69b0d32 0x75c4224a458a36 0x6760ce884494b3))) (q (q (w 0x193a532c1bd1089 0x1ac421986db033a 0x67634a80650ce2 0x4a338c419083d) (w 0x20e0418087010a 0x1eca042c6231375 0x19fc4ec40878922 0x29de0bb8b328f67)) (q (w 0x2a3e02f854716c1 0x266a54ac62513b5 0x39a46824af78b02 0x6e611c81b895f3) (w 0x35606a856b0971 0x1e0e26c878309a9 0xf7c57ec4d50b3e 0x83c34f8262962f)))) (q (q (q (w 0x26020ecc01303b2 0xff2107c9dd1d0e 0x3992131c3d7076e 0x32e234fc1b11062) (w 0x106432745e78bce 0x358460244198db2 0x2b7c02f48318a82 0x2ed2597ccdf1637)) (q (w 0x1b444a54b338b02 0x343438e46d1928e 0x2c641d8890296a7 0x218c43083ad01b6) (w 0xadc5c9888f1f36 0x223e45288e51376 0xc64e680311319 0x2872481c3531b8d))) (q (q (w 0x2341bb4b5b8daa 0x5e400943778116 0xe761ce8b1e96c3 0x23ae1448d7311d5) (w 0x25242c68547182d 0x2da64a689431296 0x1b2436685170e25 0x5ac1694b7385ea)) (q (w 0xbcc6fc4b8182da 0x2e6e1768f86971b 0x4a5d5cf710f0d 0x1c125e7c46502ee) (w 0x32c0414bd78b1a 0x33c17782ac8197 0x2c06580852e9887 0x252a625c0cf1a4d))))) (q (q (q (q (w 0x18c44674c598b0a 0x323e2b48ecc8c63 0x24ea64ac58d119d 0x328c68d493b8cae) (w 0x334423487829947 0x38d23c1c50507ba 0x185c4c44cab86ca 0x20a667c9b71973)) (q (w 0x36ac4a540bb8176 0x34461ac89769a1f 0x341c2ef800512f9 0x16042ef839c9a33) (w 0x349e4bc897712fa 0x256a5c9c53d1725 0x29a40d489451a4e 0xbf428482f71b1a))) (q (q (w 0x1b4c36b86d50a36 0x145438386c70d92 0x2522383c7070d8e 0x25cc498899d0172) (w 0x2bde57b89988173 0x379a693c2830f0d 0x14f459b4d37881e 0x350e0e88a349a7b)) (q (w 0x2ca26a4c3351291 0x79a58dcb3d1636 0x2d5a0f3c28105c6 0x26ba6b0c8bb0512) (w 0x25626b8c9870c4a 0x3ab44d2898314f6 0x182c0f986b494f7 0x362628b8a369ae7)))) (q (q (q (w 0x27144e183051411 0x2dc42448cf912f2 0x358445d8c2b1ae2 0x267c76189d69177) (w 0x22ec2ef89d31d26 0x2b5a45dceb11c4a 0x331445d47838f06 0x22ee36e86d50e26)) (q (w 0x1c4a4ebc2ff1b16 0x1b544eb86c90796 0x232c53d46c985fe 0x275e7ca8861151a) (w 0x222e28480ed1115 0x2bbc34d8edd13ae 0x1b5433e86c906a2 0x3852364c00b0dba))) (q (q (w 0x21844638ad90742 0xe8672f8f631e4a 0x29f43d08abf18b1 0x232c5d18857180e) (w 0x375446385df1c2a 0x3c224ebcb851cbe 0x1e845468e471f5a 0x105c4eb886310c2)) (q (w 0x105e08a85390a76 0xf041f183a30742 0x397c3058609037a 0xfaa045c08b1952) (w 0x28ec75689831c9a 0x231c4308a8d1196 0x22ec577808b0afa 0x1b2417f86dd0daa))))))) (q (q (q (q (q (q (w 0xbfc6c5800b1116 0x222e17f8d8a8117 0xe840de83c1082d 0x35fc30484631952) (w 0x1b5472f86c91556 0x4c44588bb15de 0x2c17f86dd0116 0x22c00580131cd2)) (q (w 0x2c3648d7515b6 0x2aec045c2ff17fe 0x105e5d78eb88743 0x1b264b2858512c1) (w 0x25aa45dc69b0c1d 0x34c3e849d78c4a 0x29ee36c83a09477 0x2fba513c179144d))) (q (q (w 0x2012269cdf709a6 0x27dc1f0884302f2 0x228c26948058a12 0x142442189f7100a) (w 0x1b5c4ed44d385ee 0x88c19a8c2e900b 0x2b8e57182a09147 0x1e0c5b8cf530f31)) (q (w 0xcd41408bbe9747 0x301e05b8798977f 0xa040d58749186d 0x30be0d588a29857) (w 0x27145928a170e59 0xec44d786cf0a36 0x34bc4d08c0f1322 0x324a50bcba312d6)))) (q (q (q (w 0x1b2c28d89c51726 0x138c1d88a1713b6 0x34bc60789a11322 0x1b2e5d1896b135e) (w 0x1b2c17f8c830f31 0xbdc6078c068d97 0x24473d46cb8d96 0x1c4c4dd851b0dba)) (q (w 0xa4c36586e10a8e 0x57c1d58104942f 0x1eac03e87210622 0xf1458c8d690ede) (w 0x3eb443188611322 0x3c6c1ac88cf0b52 0x1b744bf8e7b0506 0x3844630853d1376))) (q (q (w 0x285c4ed8709138a 0x12a42568141017e 0x1b2c48e88e5114a 0x2e8c4d784890526) (w 0x26ec29e888e820b 0x39ec002896b0dba 0x16a44e28e1105ee 0x2e8c4d7870917fe)) (q (w 0xf3a1d5c2930d96 0x215c4288b191542 0x111c1af836306c2 0xcd4244858d154e) (w 0x173c7018b48878b 0x2dcc601804112d6 0x26ec36e8e7b05fe 0xeac4ed8713078a))))) (q (q (q (q (w 0xe941d889910a3a 0x247447288a5020a 0x1b2c5d189af0bfe 0x38fc58f41058526) (w 0x26ec2c683cb12d6 0x26bc37087130dba 0x1b2c1498e7b1746 0x7a455f43ab9576)) (q (w 0x1b0c56387911416 0x7a614082e30356 0x1e5438a8c450549 0x218c2f085e301b6) (w 0x26ec15b87dd1f36 0xd7c0f483330daa 0x26bc47288a50502 0x2aec49e82e30356))) (q (q (w 0x276c3848e11138a 0x2e8c36589a10756 0x39ec1d5880483d3 0xa4c08289a11576) (w 0xcce77d8954820b 0x3a221e2c1051421 0x3e4441089bb0daa 0x2d7c4c889af0762)) (q (w 0x271419989a112aa 0x362c1e28ba3020a 0x416082895505fa 0xcce77d83ab12a9) (w 0xeae365870913b6 0x111c4dd86d91185 0x215c4aa8a05066a 0x2d7c3cc43c59342)))) (q (q (q (w 0x276c1d583c514b6 0x1ca4365851b0e12 0x233c4bf43ab820a 0x1f9452a86d70b9f) (w 0x2e8c1d58e11020a 0x4161d586cb0e26 0x1c021d5cb5f12a9 0x38fc7c986c3898a)) (q (w 0x1c4c2d483cb1d2e 0xf143d086cb0dc2 0x138c4c883ab0526 0x2e8c4d781051342) (w 0x7a44b543338666 0x268455283ab05ee 0x271427384e11322 0x41419989db0e12))) (q (q (w 0x4165d189af0d96 0x30ba0f4c93d060e 0x2afa183c2dd0502 0xb745df43ab9b02) (w 0x7a62d481e8878b 0x2cd2365c5411665 0x41608289cd03d2 0x35a0f4c0d31c91)) (q (w 0xbdc02180190d12 0x16b4708401981de 0x35e27f83f88087 0x13942448b211b71) (w 0x12242728aa087f3 0x13945728db88d13 0x3a0c60047218912 0x1c4c6414805988e)))))) (q (q (q (q (q (w 0x24f638b8e78911f 0x38ea4c8c35f1285 0x344a508c6fd119e 0x5f42e94a178a7a) (w 0x28e0518082957f 0x20a094c1290105 0x32404140c7818e 0x3ce07980828193)) (q (w 0x20a092c1250105 0x33404141238246 0x33657787328107 0xa720adc56902b5) (w 0x2bbc0e0429d8bca 0x62616b81888383 0x2f1a399c023141d 0x1b844654a0f8c26))) (q (q (w 0x2ade1408ab69197 0x24f2563c49b1f15 0xb5c1d5493d8dc2 0x6626980188757) (w 0x271a1f9ccd707e5 0x97c73487d30d96 0x195433f86dd137a 0x27644ee86db13aa)) (q (w 0x3dac36b89e307ba 0xbb475f4ae59302 0x278c7b686e71f0e 0x2a3436b89dd0caa) (w 0x26f44d888b710c2 0x2b9436d89d50dba 0x1c72590c9d91302 0x104439c828d032a)))) (q (q (q (w 0x15342a5821b0ede 0x1b9c2ef8dc1145a 0x2094590896d176a 0x16344318861151a) (w 0x2b944d88491116e 0x27544de867f0caa 0x1b5c36d86dd13ba 0x23a44ec89211302)) (q (w 0xa245cb4ae59152 0x2c8639588630922 0x1dbc10484231e41 0x177c6e08a2d065e) (w 0x19545da86690dce 0x2c844de86d513ba 0x22a447489210512 0x2a34431867f15ca))) (q (q (w 0x27643958861104a 0xd643ee89bc865f 0x255c71882830daa 0x3db42ef8f8705da) (w 0x2b9418189d913c2 0x2a34197896d0c6e 0xbb64ec872b10c2 0x2ad45ae8e6904bd)) (q (w 0x3032197c9d913c2 0x26f436a89dd1c4a 0xcbc4d882ed0b1a 0x2b944ec86370cfe) (w 0xcbe3308ba685db 0x1b4c4ee8ae513b2 0x275436c89bd0b1a 0x48c05d442385da))))) (q (q (q (q (w 0x2b5c0bb869c8247 0x26c44f08a3f16ba 0x3dac17689d50846 0xf7427f8afc85db) (w 0xb0c06c8cee8847 0x6f450488630f42 0x27d451a867d12da 0x337c4ee42c395ae)) (q (w 0x21844ea8a8d0da6 0x1f746d585df0bd6 0x177c18286fe8cab 0x1b544ea89dd0cfe) (w 0xd9432a89bd0db2 0x3e1a182c4890512 0xc144b6865585e6 0x27847b682c31362))) (q (q (w 0x276417689a31ed6 0x1ddc0e442c395ca 0xa1c05f82a485db 0xc16283879c854b) (w 0x18544bd466985e6 0x2974113805e8d3b 0x162c44985ba80bf 0x1b3e38686ce844f)) (q (w 0x2fa23bbc3610dfd 0x2f2c37f49f586c6 0x18bc00b87351b5a 0xfe421686e4802f) (w 0x36e44208a8d0ab2 0x16840768a00885b 0x37ec0e988b4945b 0x9143a048b587fe)))) (q (q (q (w 0x13944ba4a3588b2 0x2b960b68a4c956b 0x2db257ec35116d9 0x1b3c4bc4b218e0e) (w 0x221447e8145141e 0x1b3c59089828d9f 0x2c7c1ce894505fa 0x14742c6848b0bba)) (q (w 0x2c4bb861712e2 0x256a367c97b12e6 0x14743678a0f970e 0x25ec4ba861712e2) (w 0x3d4c38680188d9f 0xbdc0a28ca517fe 0x1b3c284897b12b6 0x25ec57e8f3e828b))) (q (q (w 0xe74584894495fb 0x51457e89790b02 0x122c4bd85dd0d9e 0x516005897312ee) (w 0x25ec0a28abb1e7d 0x15fc3f88412828b 0x231472f83aa8aff 0x1b3e4ad888511fa)) (q (w 0x623f8c0d909a1 0xbfc4f640198a12 0x19f437f8dd9125a 0x228c0de81a10c16) (w 0x397c5c282d70756 0x221447e88c512b6 0x260c1e58945028a 0x87a4f6c5170c86)))))))) (q (q (q (q (q (q (q (w 0xe4400886ff1942 0x182c224835d0cfa 0x6343ca87a11632 0xb5c11188a3037a) (w 0x256c72f8b850d9e 0x260c2ad85590796 0x221447e88c50c86 0x12242608945028a)) (q (w 0x146c4f6897109c6 0x394c76e8eae8023 0x6360a280f301ea 0x397c16b8e9b0445) (w 0x2f3406c818d12b6 0x151c4bb85991582 0x14046e28b171306 0x23144f6801112ea))) (q (q (w 0x25e40a2888511fa 0x3eac7574011928a 0x25da0c6c9790022 0x1c244c1854714f6) (w 0x25e4008818d16f6 0x35aa008c01116be 0x1b544bb418d8b52 0x442d6853d1cf2)) (q (w 0x2aec6b540118936 0x27e21aec01112e6 0x34647958e330cae 0xe944be89831d06) (w 0x15044bb8edd0db2 0xf44bc87071306 0xe460a2835d12fe 0x14ec1c885150969)))) (q (q (q (w 0x2d221c8c01112e6 0x23f446284b9017a 0xf44a2853b110a 0x260c0088973028a) (w 0x256c1ae897f0e0e 0x444b985150722 0x444b98a5106bb 0x24b451b8c8c8723)) (q (w 0xd742868a5b0893 0x24b2367c01112e6 0x25d46d58dd91576 0x2f42bb8d7b12ee) (w 0x397c36789451692 0x256c1c887091306 0x14ec44288fd118a 0xe461ae801112e6))) (q (q (w 0x14341c88ae90891 0x46008897306ba 0x2aec49687071919 0xd741e2898286bb) (w 0x3bec4a2801112b6 0xd766ad8abb125a 0x3a121c8c57d16b9 0x260c0088145084a)) (q (w 0x1cb439488570e0e 0x260c1ae89730762 0x14244ba89790e0e 0x112628e89710a36) (w 0x24449646cf941e 0x1c1c4c18011078a 0x2512224c6cf0892 0x11260a28449084a))))) (q (q (q (q (w 0x2d2a367c81116f1 0x11244bf81450f06 0x38642f6829e828b 0x2b8c42b801d028a) (w 0x3a0c16b8a07003e 0x4447e88c516aa 0x11244bf835d12e6 0x25fa00ec2810526)) (q (w 0x3aba0c6c449031a 0x63436682ff0892 0x208452e86ce831b 0x14744b884730762) (w 0x444ba8f57031a 0x11244bf835d12e6 0x744c18a9f12f2 0x33a4407401d828a))) (q (q (w 0x146c4bc847316f2 0x25d4366897109be 0x251458482fd16be 0x11244bf8011003a) (w 0x35642248b568023 0x1c02008c01112b6 0x36aa00ec59106c6 0xd7c0a3414594ae)) (q (w 0xb6c140836c831b 0x1126275897486bb 0x1352367c50313ed 0x271a442c4f707c2) (w 0x1b1438089bd0b02 0x215c4288ab314aa 0x1b1452b8a7893db 0x77c5ff860293f3)))) (q (q (q (w 0xba41718f231626 0x24ec16a8e250cae 0x20f6685883c8c07 0x25640ef8bff0f25) (w 0x250417482e31e46 0x180e16a8e250c06 0x267a507c657131d 0x195c4d64a518cae)) (q (w 0x14de2ca85369583 0x161457ec6571385 0x195c33688a09643 0x2cd60778a829667) (w 0xee1ef83e10075 0x136426a80ed15f1 0x2cd61798b3487bf 0x22c5a5c1a90021))) (q (q (w 0x2d5e00580cd0dba 0x77a02fc54700bd 0xbd41ba41df85e2 0x15041d08fa496db) (w 0x16b43708b21174a 0x2dcc7a98ac096e7 0x2dee32b89ca96e7 0x1ac25b9cb731921)) (q (w 0x9545c487e907f6 0x2a0c0ba80130d36 0x5d60eb8de117e6 0xfee461865105e6) (w 0x230c5c3c69b0c11 0x394c0734b9381d6 0x2e4c1ed83d701d6 0x1b747d24b939186)))))) (q (q (q (q (q (w 0x2ed63158f22972f 0x1c6458980c505cd 0xb343ad82ef0e9e 0x40b280df0926) (w 0x13241a980330162 0x2b643908bed099e 0x2b0c52a8b111642 0x1b14420883f1566)) (q (w 0xad43708f2309d2 0x180c49d8d5915fa 0x33dc56086e107f6 0x1c3464540019726) (w 0xfec315893a85cf 0x4249c2e71e46 0x637088c30782 0x124e37084931185))) (q (q (w 0x22ea000c001141d 0x10e2162c2c506e2 0x2ec08181010192 0xb4c0ee8013024a) (w 0xb32081cb75058a 0x183a081c1031072 0x3caa162c69b0f4a 0x2b640d48861151a)) (q (w 0xd4c2498e8315fa 0x33dc56083fb0dc2 0xb3417b8bb48873 0x1b841fd893b0872) (w 0x40e4618b930206 0x40c06382ef109d 0x2cca081cb7507f6 0x164c109838704ce)))) (q (q (q (w 0x1b8479588cf06b2 0x212c398883f14aa 0x2a3472a842f0dc6 0xfec301893b1082) (w 0x55467b8ac10dc2 0x124e52b840a8873 0x650780010205 0x98c52884391b71)) (q (w 0xfec30184830a32 0x1b844618cf71582 0x10e62748c328207 0x14ec2a38e8f1f49) (w 0xe9420d8a5107f2 0x146408183fd04c6 0x3c8c21c8afd0906 0x33dc56083fb0c06))) (q (q (w 0xf5c304867d1a0a 0xb32081c6e11186 0x6a4008837105ee 0x341408181df05ce) (w 0xfec461800107ae 0x283a000ca0f1726 0x230c00086990b8e 0x40e316893a8003)) (q (w 0xfe600086291e45 0x365408143fb8dc2 0x230c1fd80010e1a 0x105c2a08b968837) (w 0x2d940088861151a 0x19f457e8b2116e6 0xfec0ef8b130dc2 0x2b020efc41b1186))))) (q (q (q (q (w 0x1b841fc81df09a6 0xfe632e8b3283bf 0x4a1fdc1d70c1d 0x2b6a20bc59f0b42) (w 0x40c00041df83be 0x2384586400183be 0x162c59980450cae 0x1c0433588c30d4a)) (q (w 0x307c1fc41039552 0xdac08143f98cd6 0x17fc362883f1416 0x3aac144836515fa) (w 0x40e370800111ae 0x13cc5608ad7141d 0x19941fc441b89d2 0x2acc52a881517da))) (q (q (w 0x16042a0883f1092 0x2b042d08b2287f3 0x1a6a41cc4df09d6 0x294450787758eea) (w 0x13bc279841b1582 0x2e5a20dc8c309d2 0x235c20d827507f2 0x40a1fcc6e10002)) (q (w 0x20fc52a85ad05be 0x446b841b04ea 0x722081c3f90dc2 0x72639a87730c6a) (w 0xa2c0e487d3141d 0x59c1b68ac104de 0x38c3358b3313ea 0x40c57e82df0bfe)))) (q (q (q (w 0x2c7c2be8cfb1552 0x235c13a883f1416 0x3dea0e4c6e10002 0x1cc40e48075048a) (w 0x1bfc16f82751096 0x1b8400088d719f6 0x40c0718a130ed6 0x221456041c98cd6)) (q (w 0x20e42758e270ffa 0xfe60818afd07d2 0x36ac5288ec71f49 0x283c56b8ac109ca) (w 0x93c1d58b1307f2 0x38c11e80710d1a 0x2c7c2be810315fa 0x1bfc33e86e111ae))) (q (q (w 0x380211ec00119f6 0x283c2788a510abe 0x3e9455b8ad71626 0x164444981671582) (w 0x19ac11e8b3313ea 0x2aa40818afd05be 0x19f437088d7163e 0x59e0008cfb0dfe)) (q (w 0x72442587311909 0x235c16f816704ea 0x59e0008cfb0dc2 0x59c034806b1665) (w 0x467d866b1552 0x726139838c82cf 0x2d7434d816b1f19 0x8f62418ad71402))))))) (q (q (q (q (q (q (w 0x168434d8d970025 0x2c5c1ee8c3d047a 0x18ac139423d8906 0x230c3528183071a) (w 0x284c3c5876b0206 0x1cc476b866b190a 0x235c16f816710d2 0x38c0008cfb0dc2)) (q (w 0x1af42978b9687f3 0x33f40ac8eab0dc6 0xe34471838702ba 0x194424186b104ca) (w 0x1f0c3d0810315fa 0x1cc476b886310c2 0x235c16f816710d2 0x1bc0008cfb0dc2))) (q (q (w 0xfe40aa869b00ee 0x181c48f406f9186 0x1ac449d82f9187e 0x37d413282671626) (w 0x1dac3288183071a 0x3b5c3358c851426 0x1b8400088d705be 0x2bf4461848301c6)) (q (w 0x283c03780750206 0x59c43487310c52 0xdf2037c00119f6 0x1eea03bc23d07ba) (w 0x1bfc0408869027a 0x3b1c58940e38672 0x36ac2628fa510be 0x1ed43d08a55163e)))) (q (q (q (w 0x1ac4132813b0f72 0x139452880e30cfa 0x283c24180771582 0x84c13a862909be) (w 0x230c3288cfb00de 0x1b8400088d705be 0x230a037c10315fa 0x1b840378f23148a)) (q (w 0x2dc1e2893a80ef 0x2b2c589800111ae 0x342c370806f1e46 0x3c8c03b8ef116ae) (w 0x1de37088c300de 0x2a747d2844d10a1 0x235c52880cd16ae 0x1dc3868afd0002))) (q (q (w 0x1b840378f231186 0x4415b8b96816f 0xbf458981a91bb2 0x235c55d83751276) (w 0x1dc3868afd0002 0x1bc79180b71186 0x1b7400840018dc2 0x60008b7a80df)) (q (w 0x1ada03bc54d1849 0x185400040b78906 0x40e064810e81c7 0x209dc6191275) (w 0xbbc6bc41598c2e 0x59e1b18bde82bb 0x337211ec5a1122d 0x39c087437d8b3e))))) (q (q (q (q (w 0x30fc203839f018e 0x1047c484830a32 0x6cc01087fc878b 0x43c08880c7030a) (w 0xf6402084df01ee 0x224c0e4402187aa 0x7261b18c1c81ef 0x1ba1ecc2f91475)) (q (w 0x16a409d406f8352 0x3c8c0008159141e 0x12ea000c6e101c6 0x17f415483a5017a) (w 0x5661308e508277 0xa041af8b031409 0x106e38f88b487f3 0x1ac2303c1d10d3d))) (q (q (w 0x31ea12cc2591822 0xca2371c0c5000e 0xca600e87411796 0x99c1b0868d0225) (w 0x18cc4d0411385c6 0x3aa449881a9019a 0x2cf436e801105c2 0x1b641d08b3c84cf)) (q (w 0xf4037871f967a 0x140427d8b3d05c2 0x15443198936807b 0x3a2438f8ea904ce) (w 0x141428086e1007a 0xd4c3ec403d89f6 0xf0460d426781b2 0x14743128e5685c3)))) (q (q (q (w 0x19fc7bb82ff0d9a 0x95c136467f820a 0x14b212bcadb15aa 0x2242d5426d9166) (w 0x242c082471f811a 0x9f403284188ee7 0x48e07881228f77 0xe942dc8b071999)) (q (w 0x265a3fecbe309c2 0x2bcc66f48399846 0x268460a899e910b 0x230e36c8a1c916b) (w 0x3c5246bc6db118d 0x32425d43f187e2 0x238e281823c91c3 0x242e6988e810599))) (q (q (w 0xb4c0ee88e30025 0x160c50b41dd81de 0x21c42f08b528b07 0x238e14187db1162) (w 0x1e04090821d0841 0x1143d588e30eca 0x2a340f1806b00d2 0xa9a210c2830fb6)) (q (w 0x1f6c21080bf0be2 0x151c54681e31586 0x23e2210c2830656 0x2424151888305b6) (w 0xa0c21084890946 0x15444888ac30656 0xcca210c547121a 0x23c2199c3511992)))))) (q (q (q (q (q (w 0x2b0c5468333109a 0x243421089210016 0x126c2a885471222 0x23da199ca8d108e) (w 0x1b6407144218c2a 0x78a423ca8d03c6 0x35946bd48838be2 0x220c3ed84911212)) (q (w 0xccc48282831462 0x243452989111586 0x211e1958a8d108e 0x211a441c6291201) (w 0x14943ed484785ca 0x83248bc5dd11c7 0x243429284990f02 0x38c2f887db0db2))) (q (q (w 0x2a340f186e9169e 0x69445888710f56 0x211c05e8047054e 0x1e06561832b0506) (w 0x36ac48885771219 0x15de5db890915b2 0x2f40c48b6d11f1 0x295442688f10aee)) (q (w 0x2ca41c5853b0f6a 0x2b0c546832b06b2 0x1e044908097012a 0x4120c4c333120a) (w 0x26d2199ca8d140e 0x1b6456182d106a2 0x2a3419587e7088e 0x3d4c55283e28aef)))) (q (q (q (w 0x9f438681f31a16 0x67421982530d5a 0xe8c20c846300ca 0x211420f864f0db2) (w 0x3d1a0cec6e10d2a 0x2f6c3558735031e 0xdd416a8a491462 0x2bfc0c48ac30656)) (q (w 0x28142178ec90506 0x1eac1ac8afb026e 0x218c3d08a8d1652 0x28740728d5b119e) (w 0x2ddc5468b290dc2 0x38aa072c3331ea6 0xa4c18182d1122e 0x2bec0728ac30506))) (q (q (w 0x7fc1998001033a 0x19443d583591d92 0x1b645468b29140a 0x3965468a050002) (w 0x2c2ee88e31331 0x15dc0ce80e5133a 0x2bec0ff83330002 0xd6459486511d92)) (q (w 0x1eac5468283140a 0x67603a812081cb 0x27fa168ce69144d 0x2c8a199c8e91152) (w 0x86476443a38a06 0x2bec0ce821c87c7 0x1f6c09081611d92 0x1eac14184a3017e))))) (q (q (q (q (w 0x15d419586e903c6 0x1b8c1068547151a 0x1cf43b387530f0a 0xa0c6b38d0d0e4a) (w 0x10bc01181890f56 0xcac374814103c6 0x2b0c19582a7151a 0x2a340f180010c6e)) (q (w 0x359c392419d8506 0x78c21781890ea6 0x314546832b0dd2 0x8c0ce84a30156) (w 0xa9c54686e90282 0x2ae56182830656 0x48403a816107c5 0xa0c5a7820d016a))) (q (q (w 0x1e1439287670f56 0x10bc0c480250e7a 0x78c112832b0dd2 0x1f6c29280ab151a) (w 0x2bec0c781370be2 0x1eac14183591d92 0x78c19586e90156 0xe9425b40ab951a)) (q (w 0x4de0668696816b 0x2ae20a0ca1d0ff9 0x1cf20cec0671b06 0x1ba437283390cd6) (w 0x15342a5873c83c7 0x112c2dd41e383c6 0x8963838d20843b 0x894153c6271239)))) (q (q (q (w 0x193c21a8670844b 0x7b21f1c6950db2 0x6ac04b809305c6 0x7b636d88fc8127) (w 0x6f404987790312 0x23d41128925108a 0x10941534093854e 0x2422049cd210126)) (q (w 0x39d42e08585007a 0x355a01ec4df1222 0x62619a82e310ea 0x23d2112c6dd1219) (w 0x1c1c49284250312 0x247438389250cae 0x1b402288a10c4e 0x11c024806900d6))) (q (q (w 0x12d2049cd210126 0x186447b4189876e 0x1b402280490126 0x24e034806b008e) (w 0x34c12181b71b7d 0x188c1e2891c854f 0x10ce04988f11106 0xb5421982e511e9)) (q (w 0x10cc16f88f88867 0x187418289008867 0x11c1ff81d711ee 0x1ac0348049008a) (w 0xb5404988f100da 0x23d416f88f90866 0x147c6f8430585ca 0x2954210809311e2))))))))) (q (q (q (q (q (q (q (q (w 0x24242c285bf101e 0x11404c8047060a 0x1ac0348049012a 0x23e4219891100da) (w 0xc1617288f505be 0x13cc484879d1201 0x23e418284df09d2 0xb54219891105be)) (q (w 0x34cc182c09311e2 0x2452219c5850843 0x23c417986151f0e 0x17dc15044358126) (w 0x3b5c65086fe8897 0x10d447c830506be 0x118e30a891514e6 0xe32219c4e90865))) (q (q (w 0xc1404b809506be 0x242204bc43511f2 0x3642be84c51402 0x295416086c5163e) (w 0x1ee43da87a11566 0x23e4182809706be 0x240423181bd086a 0x25e30a89150c52)) (q (w 0x24241ee84f907bd 0x245404b89110866 0xc1631489010c2a 0x15f421ac50709a9) (w 0xc1448284ef0842 0x2404219890907ba 0x244430a89150c52 0xbfc4904097812e)))) (q (q (q (w 0xc1604988f1012e 0x2e74210c6251201 0x16145688ad88867 0x2422231c0950132) (w 0x23f41ac84630866 0x1b3448884df0dae 0x1c1c48e83050052 0x23c2014c0971242)) (q (w 0x25c49080931ea6 0x10ce16b8ab6860b 0x295447e8dab0449 0x37d43db87b501ca) (w 0x248404a835f05ae 0x24240148925012e 0x302460d4225860a 0x2444481846289ab))) (q (q (w 0x2ba426f83051212 0x24c478822511f2 0x2ba428d80971242 0x25c490822511f2) (w 0x1082112c09311e2 0x2bbc48e8a5b0a2e 0x24c478822511ea 0x7b2210c0971242)) (q (w 0x1cac47c891906ca 0x203c1a98a551be2 0x244401e858508c6 0x2bbc26f891d0842) (w 0x242411288f514b6 0x24840148925060a 0xf604988f1012e 0x23c20f6c6131239))))) (q (q (q (q (w 0x25c49080931576 0x1cb44918ccc844b 0x1ca458c851d0082 0x207c2bf88131202) (w 0x23c404a809909c2 0x11402488f70126 0x1a4035804700da 0x241401489250a8e)) (q (w 0x894005890d0b1a 0x242404b8921007a 0xd440f64029860a 0x24c47880291222) (w 0xf447b80971242 0x11c03680450092 0x317a014c06900d6 0x393426d403d8ab2))) (q (q (w 0x26ec38389bc808b 0x12662c894e808f 0x38f44c384f1132d 0x197415c8d4480d3) (w 0x36c52a86890e02 0x1ae0148b110a46 0x1b64af84e512c1 0x23a2049c28b0ec1)) (q (w 0x16a445c40958c2a 0x25430b86191192 0x25e2cf8dfa812b 0x296c46088fb1179) (w 0x22e204cc03315d2 0x198404c81ed8c4e 0x140447288ed0133 0x1c4a112c70d0e12)))) (q (q (q (w 0x230215cc2250d4a 0xcc2c08f9b09a6 0x89446c809511ba 0xc163c188c8844b) (w 0x108604a88dd0c5a 0x23542108a7b1171 0x239421288bd044a 0x89604a88dd0572)) (q (w 0x894383862511c9 0x89604a88dd060a 0x14246c8862d1171 0x8961128a7f1192) (w 0x1cb43f28b1100f9 0x1894472870711da 0xec411288d10066 0xd4447242b9919a))) (q (q (w 0x236431686251172 0x2d3c34942b98572 0x359c50983351052 0x2d942128bed117a) (w 0x2a34409886308de 0x161426787f31632 0x1c4019886b006e 0x139c38388ed00e6)) (q (w 0x23744728b7711b2 0x89446882b9012a 0x2322038c6250052 0x22aa039c0711ab2) (w 0xa8c3df855d094a 0x163409e8c85085e 0xb5c19a84330f46 0x3e6c5948a050502)))))) (q (q (q (q (q (w 0xd4019886b01fa 0x23443c887b510a2 0x239209ec02906be 0x22f47d58a5b03da) (w 0x145c32188ed027a 0x1c446482250b5a 0xafa0f6c0731182 0x22f414082d71b46)) (q (w 0x23040f688d916be 0x234401a803300e6 0x1ce03888c9044a 0x230457482e700f1) (w 0x1b7445e88c501fa 0x13442c688d516be 0xcc01b88cd0912 0x1cc5888a0b006a))) (q (q (w 0x234403888c90a2e 0x26447240fd844a 0x190c47680fd16ee 0x26603888c90a2e) (w 0x1af415f8d5b1181 0xcc01b858509a2 0x282c11288d1006a 0x26446c80731622)) (q (w 0x1c44648aa505aa 0xdc03e88cc806f 0x1cc588809911b2 0xde019822511a2) (w 0x23a4038c6291191 0x141c1ef4073806e 0xdc68e409987ba 0x37aa0f6c8b901fb)))) (q (q (q (w 0x139445542258d36 0xae601b88e911a2 0x2b4c5148de11d01 0xb7c45e88c103ae) (w 0x237401b88e905ca 0x2644688db9012a 0x22e4466803711d2 0x1c404a88dd01fa)) (q (w 0x239215fc03711d2 0xdc47482bf0c46 0xae404c8072857f 0x25446e883f1622) (w 0x1a6a039c2bf119a 0x27cc46e42b98b42 0x249c48542bf812a 0x75c15f83db05e6))) (q (q (w 0x77a15fc09511ba 0xafc03841df94b2 0x7b60f6803711d2 0x36ac09e8ca711a9) (w 0x218c50588d10396 0x1aac2fc884b0f42 0xd7c01b88e905be 0x1c209ec1ed1182)) (q (w 0x25446e813d0132 0x22f2038c03711d2 0x1c60398071054e 0x234427980991191) (w 0x25446e8b2504ea 0x17e442587a110c6 0xd4019835f04de 0xdc47481ed1182))))) (q (q (q (q (w 0x3f445c807111b2 0xd623486ac8067 0x345a01bcf1f135d 0x1f6c5f883170436) (w 0x1ec05880ad0f0a 0xdac1b6845918c6 0x282445f83651a96 0xa401987ab0512)) (q (w 0x31c782810c80e3 0x1ee0b9831a80e7 0x26044ba872112e5 0x273c1d3896c812b) (w 0x39bc4c040fd9302 0x360c2858db6827b 0x193c21b841883db 0x9be31489948437))) (q (q (w 0xafe380835f1255 0xb9e26f8db713bd 0x2582182c93d0dc9 0x252c49989b303ce) (w 0xd4601480331122 0x2c2a1d3cf491381 0x1cda210c0330052 0x1cd2217c0290066)) (q (w 0xa450944338052 0x118e0148738886f 0x1c92029c02900a5 0xa439d446f8052) (w 0xa439344cf8066 0xcc3a044d18066 0xa437b44db8052 0xa44fe44f98066)))) (q (q (q (w 0xcc38a451f8066 0x15de019871c8a47 0x1c8a2bfc0330e31 0xa4631459f8066) (w 0xa42ae45c18066 0xa40198c968abb 0xa401983f28bf3 0x190e0148cd287e7)) (q (w 0x842327c0331995 0xa447f42118066 0x1a5e0198b1c8ce3 0x17ca24cc0330931) (w 0x31da2f9c0330052 0x282355c0330052 0xa45d040a18052 0xcc2bc46e38066))) (q (q (w 0xa45e545798052 0xcc11146f78066 0xa464e42238052 0xcc58647098066) (w 0xcc5a647158052 0xa46d647198052 0xcc3a5471d8066 0xa476d47238052)) (q (w 0xcc76947258066 0xa413447278052 0xcc2bd42698066 0xcc3b6457b8052) (w 0x1cb60198a188e57 0x71239ac0291ebd 0xa467e41c58052 0xa439747378066))))))) (q (q (q (q (q (q (w 0xa45a4472f8066 0xa408347398066 0xa41e741078066 0xcc0a343cf8066) (w 0xa438d41478052 0xa4399471b8066 0xa400747338066 0xfb601483ec801f)) (q (w 0x5e0198029002d 0x79e019802903cd 0x1cee01480331145 0xeae01980290755) (w 0xc1e0148033060d 0x1cf601480331469 0x1d0601480331a6d 0xca601980290651))) (q (q (w 0x1d2e01980291b9d 0x17e019802900bd 0x63601980290319 0x78a199c0290665) (w 0xcc03540298052 0xce019809280d7 0x22444d987391295 0x78e26d84328127)) (q (w 0x1ff239cc5230865 0x3c1426b4761902a 0x12642a184628ecf 0x1d023b6c5350a62) (w 0x4f43a447799aa6 0x1e765a789dc8f03 0x1b923d1c7b313a9 0x50c2ae47b38002)))) (q (q (q (w 0x1d7405880e08abb 0x13a427c809b0ede 0x1b141ae86050c02 0x21443d08ab314aa) (w 0xa04347869110ae 0x19fc3d1409b85b6 0x180636b89768163 0x282302c513096d)) (q (w 0x54a050c38d0442 0x3534009415381a2 0x352a110caab0d36 0x2ea348c4d901b2) (w 0x2e545b142c7858e 0x1f5428f47a3856e 0x1f9e04184b88fab 0x1e8a030c06500c1))) (q (q (w 0x1f5420a41c38386 0x1ff679389aa8fab 0x1d023e6c7cd09f1 0x2b5a3a0c207040a) (w 0x319408547758eea 0x18544db480f830a 0x20a619a8dcc903f 0x2e62423c625008d)) (q (w 0x3d4c4d38e07143a 0x16a44c484ed0762 0x222c4da86c1008e 0x21c62d4898890d7) (w 0x2b3c4b146258c4a 0x5060a089a690eb 0x21d2441c5a91971 0x12a428484d30d72))))) (q (q (q (q (w 0x26d427683b11c0e 0x2ca442b87291116 0x220c4db8aef129a 0x21ac4df86251376) (w 0x147404c814090eb 0x2c6440a88751312 0x2ca442b88590e52 0x220c4db8aef129a)) (q (w 0x222c4da86251376 0x26620a0c86b137e 0x342a0a0c1411576 0x211c55d81411116) (w 0x11a0a0c8710d82 0x18644db46259a72 0x1ca458c8760908f 0x24d46ac8cc68ec3))) (q (q (w 0x50469c486b8282 0x21d60a0891290e3 0xfe4dd8b5f007d 0x253401f81c1108d) (w 0x50449a889503ce 0x16b4685886b12c6 0x1b0431289bf0936 0x1a0c28f403f8282)) (q (w 0x26ec21288748383 0x2d4409d462590e2 0x215c316881d0f2a 0x26e47d285df169e) (w 0x6ac17183350db6 0x50449a8625129a 0x11c4df803f1332 0x6a2023c6c110e2)))) (q (q (q (w 0x50402380110c4a 0x36244c440478b5a 0x4ee0a089350c5a 0x9c6330827110fd) (w 0x26d469c813b1375 0x2a6c023c141008e 0x2a6a0a0c9350277 0xb946de46259b12)) (q (w 0x30fc1e283c1129a 0x1394312893505e6 0x36407789a714d2 0x18964cc8d89137a) (w 0x101a341c2f31869 0x7ea23bc3bb08ee 0x40a0fcc1f90462 0xedc0fc81cf01ce))) (q (q (w 0xbcc23b806708ba 0x2ce446d41038082 0xbcc26f8f1701d6 0x1f420e7c9e90082) (w 0x74c0fd825501f2 0x10417981030026 0x344789868283f3 0x1b044f489df09be)) (q (w 0x137c0e781f883f7 0x7ec36089df13d2 0x181c47041cf98ae 0x19c30a89ab07ae) (w 0x53c52784070876 0x53e62b8041096a 0x14ec2b988291365 0x3ea0fcc0d10972)))))) (q (q (q (q (q (w 0x26cc0308dcd0656 0x1012030c53b0502 0x25d207dc3db08f6 0x1e420fdc31f0dae) (w 0x7ec1518255889a 0xedc0308e59134e 0xb6c0fc80671352 0x1861dd89610502)) (q (w 0x18425c86070191 0xedc1dd81f900ce 0x26ac14082db0082 0x2ea030c9610c2a) (w 0x4c632810b02d2 0x7540e8804101f6 0x183a0eac3b71bc6 0x25d20fcc6b107ee))) (q (q (w 0x218c18d87951676 0x42c37f816d02d2 0x19f434d8c6506be 0x8b40d881bb03f2) (w 0x9ec0fb81a10472 0xa4c0ea8623135e 0x42e02083b712c2 0x26cc7a680d9173d)) (q (w 0x42c033856f0296 0x12e429d83bb12c2 0x2f4030410b91b6 0x18662b814f0216) (w 0xbe4085cc4b07b1 0x225c6db8c570082 0x27a426f81cf00c2 0x3bd2030c6c113be)))) (q (q (q (w 0x42e02082f90216 0x27a426f862b126e 0x18427486c113be 0x3440a58c34829f) (w 0x19c21d84068297 0x7f20b4c9e909be 0x19424341bb84f6 0x23841eb8f5c80cb)) (q (w 0x1940dd8a4f0362 0x13a43e884b302d2 0x277c0a5804100c2 0x19626f89e90d82) (w 0xd7c5cf8a550d85 0x225c7218b2910a2 0x18429d86c1029e 0x31ac50e839c8297))) (q (q (w 0x26d4248814f112e 0xbcc4b2814b0aca 0x13a436089df00ca 0xd643ee406580c2) (w 0x1a7c0e88f5c8297 0x12d41db80c9126e 0x24dc03280410972 0x1b044ef806109d2)) (q (w 0x12e20a7c4df13d2 0x13a426f893700ca 0xeec03380d100c2 0x1b044ef814f13d2) (w 0xbcc07382ce82d3 0x101c23f89f08377 0x5a425b80d100ce 0x277c49b80650082))))) (q (q (q (q (w 0x13a426f89e90d82 0x186315814f00c2 0x19629d80bd0169 0x53e2418d0308a9) (w 0x1c7c00980ff11cd 0x137c2ed85d102de 0x97c4f040ff80c2 0x53c07f847907ee)) (q (w 0x1b0436a86d3096a 0x1bbc030856909be 0x177c14187dc81ff 0x274c4aa89bb06b2) (w 0x38bc4008623135e 0x323c36a86d30dae 0x3daa0a7c0610d82 0x53c07f80d108aa))) (q (q (w 0x169457c40ff8d82 0x26320a7cb5d07ba 0xb7c4b5416988e6 0x179c50581c4839f) (w 0x10a0e2c841107e 0x19844e240438cc2 0x26b2021c04303ab 0x28720fcc9c30b0a)) (q (w 0x230c0fc41fb8dba 0x7f62cf82ec83f3 0x7ec00880431819 0x10e0fc86370cfe) (w 0x7ee49b85851265 0x10c31b8ef916ad 0xa4c037422d943a 0x1884774406f845a)))) (q (q (q (w 0x1094709800b0a22 0x10c03780490d8e 0x7e450e822d03f6 0x109477d800a8087) (w 0x10c37087130352 0x10e53d86dd0022 0x1be05f80c10e71 0x147a021c0431439)) (q (w 0x299475641f98efe 0x70c3ee87a313a2 0x256414089c903c2 0x6a44c189411d1a) (w 0xb5475b89db0e1a 0xbf428a896f0d8e 0x1e0c5a141c386ea 0x70c4d9861913a2))) (q (q (w 0x1e920e1cd5b1282 0x119416781e182f2 0x70e55d81c283f7 0x8b656284db1da1) (w 0x2502176c6f70865 0x32ca18dcb430122 0x26941d08ead1a16 0xf0402243a18386)) (q (w 0x256414083a1083e 0x70c726896f019a 0x26947d08995152a 0x146c28481c309be) (w 0x2c41e40458636 0x26cc70a804513a2 0x70c4d2851b0a12 0x22a022c31b132a)))))))) (q (q (q (q (q (q (w 0x11475a408b8db2 0x3b745c14045932a 0x1145a18941132a 0x14bc0568734808b) (w 0x1ef400e865d00b6 0x20843f28a551622 0x197428f40ad8916 0x4cc297431b803a)) (q (w 0x218c39485490956 0x1121d0c8610f86 0xf664ed8eb70b52 0xfde4b78ead0739) (w 0x10ee431876110cd 0x208425583ad0e35 0x1fcc58c8a5d10c6 0x1142d48e16889b))) (q (q (w 0x2c7c57683ce88bb 0x10ec205865d0a6e 0x10ee1f484e1089a 0x1146cf84d307ed) (w 0x70c22e80cd12b2 0x342c21d43f787b2 0x144c186dd008e 0x17fc4d283f71366)) (q (w 0x70c22e80cd12b2 0x11428e89c907b2 0x70c3c18e4c800b 0x38520e1c45d008a) (w 0x1174022857d19a2 0xfdc2d4800487ef 0xf646c480450386 0x81439c4005808a)))) (q (q (q (w 0x12022c411081a 0x2a7c00241c38dae 0x33409b868087b3 0xe9e1d3849b0dc2) (w 0x1fcc576873500b5 0x2fc1b1835f06c2 0x2c6c553805f1772 0x226424d8047167a)) (q (w 0x39463943f7866a 0xfdc36e801101cb 0x32a44d4804314fa 0xfde1d3894f0936) (w 0x2b3c39d85f107f1 0x22641af828105ae 0x621d3c3a7129e 0x14241d3896515d2))) (q (q (w 0x253a1d3c49b07ee 0x1b74066801101ca 0x2592072c49b0086 0x253c553835f1ab2) (w 0xe9c072804716be 0x79c4a740e59352 0x16a44b282fd126e 0xe9c44c8d5917fe)) (q (w 0x126c072800b167a 0x16a441a8dd681cb 0xb5444c82810756 0x3944b2835f173a) (w 0x33459541e7874e 0x79c4a782fb0936 0x79e1d380e5173a 0x3940f382f71739))))) (q (q (q (q (w 0x1b8444740e5874e 0x22ca072c0e5074e 0x2cbc42b80bf1ad2 0x43d9883116d2) (w 0x346c1e086a7083e 0x1b74023844d1f52 0xd447c284e10912 0x126c2a886c1019a)) (q (w 0x22ca0f3c5ff0dc2 0x2cbc6b48023017e 0x215c4188b6900fe 0x29a4270802f0cc2) (w 0x1b741a88105008e 0x10c0f383f116be 0x394370849b0aa2 0x1e0c2ff85a907d2))) (q (q (w 0x1fe36d87b2805f 0x154443080bf951a 0xbde39584f883cf 0x1fe072855100fd) (w 0x13c098822d0b79 0x1dbc3b180b3023e 0x114c0b085dd0a3e 0x1974296852f1d2a)) (q (w 0x1ef440a86fd0e02 0x215c428885914aa 0xfa42a8801100fe 0x2c02385810916) (w 0xbc3b986a50936 0x16045d280e50b52 0x126c017800b008e 0x42017c0e50aa2)))) (q (q (q (w 0x15442c08ba503ce 0x3a0c0668f1480ff 0x126c374800b0dba 0x58403f804682c3) (w 0x79e2a88861151a 0x1c02116c2b712b9 0x215c2dd86e906fe 0x2cdc52e87291022)) (q (w 0x15442c0822d09da 0x1d8c28f422d83ce 0x4cc12581218242 0x123c1928311061e) (w 0x36bc25484b10d7a 0x13b41d886651f2a 0x1b7472f801103ce 0x21443d488570e52))) (q (q (w 0xfc0b08859102a 0x3942a8802f045a 0x24bc09b894685f7 0x142467f82dd05ae) (w 0x1b844ae89870512 0x1b7472f80110016 0x397c5468ad905f6 0x8b401f86dd02c2)) (q (w 0x39424d855103ce 0x2cdc3af402f805e 0x29c099811e807f 0x364226807c82c3) (w 0x8b617a8a7483cf 0xbc370871318d9 0x4404581a885f7 0x126c00586dd019a)))))) (q (q (q (q (q (w 0x1fc37e43a785f6 0x32a40f343f18b02 0x32bc6ac82cd1296 0x122c15a849b10ee) (w 0x15441d380470b02 0x47a0f3c02f01ca 0xa143b1857f0096 0x103c5b7851f050e)) (q (w 0x14b429786410822 0x1b6c3de86e30002 0xd4c0f38b2910a2 0x1fc380865d003a) (w 0xbec35285ff07e2 0x16045d280110916 0x3942a883a7008e 0x1ca46ac803e8097))) (q (q (w 0xcd442b8bb90db6 0x16045d280111652 0x3942a883a7008e 0x251a01fc04b005e) (w 0x215c3948b371ab2 0x1fc347831a83cf 0x3b3c21b858107e2 0x25440f3862f1dc6)) (q (w 0xbc2a8803f10fa 0x12c07283a7008e 0x283405380c2807f 0x1ef440a84ab0a5e) (w 0x215c42888590e52 0x2a4c02f404b8916 0x1fe43188610e52 0x12a05fc551017d)))) (q (q (q (w 0xdfc27c84470ea2 0x2fc40885bb0cca 0x1fc380865d003a 0x2b9c14985810aa2) (w 0x2e94008803f05e2 0x15441d380470b02 0x372a017c02f01ca 0x184c082403f8ede)) (q (w 0x1fe3c18b408097 0x2fe140835f1e61 0xbc6e98f5300fd 0x163431382be80ff) (w 0x214452a86e106a2 0x3564072c54715e2 0x2d7c36e8047020a 0x244017807f1b12))) (q (q (w 0x4203fc02f0a2e 0xafe04881e780f2 0xbc6017851700fe 0x9c4023808b1251) (w 0x1b345d382d50b1a 0x25544a5866106b2 0x1fc0088e8305e2 0x126c017851716be)) (q (w 0x2d7c7a98c4c8117 0x3d4c04542f18116 0x1fc00882f100f2 0xba03cc02f1b12) (w 0x9a41c5407f948a 0x1a142ca87370e62 0x30345d38d5f10b6 0x15640088e830e2e))))) (q (q (w 0x1fd43a286dd0ab6 0x252c5b4848909c6 0x251c43e85ad16e2 0x19844a1899100f2) (w 0xbc24d807f020a 0x1fc28d82be80ff 0x244072407f805e 0x2dc403f86dd008e)) (q (w 0x1e401781050a36 0xbc1e5802f148a 0x614075811080f3 0x22e05282bc80ff) (w 0xbe03c8c71005d 0x261203cc8851b55 0x30c438686171a76 0x48c02f133a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704498285),(2,16913473660),(5,136904634491092),(6,139101912670389),(7,6247190154822971281194417232568324),(8,16711630906),(9,13825851550),(10,7140250009032021575736528674111565),(11,7748821340807674839994561112293380),(12,75263897380746169545056424),(13,8892371083356909519016),(14,25636331551),(15,4612172457768370216980),(16,4564074539119003485916808726519897),(20,14943574136288721600516),(21,208915598319653),(22,231455318540343),(23,16711131221),(24,4868347817744526730097136465829973),(25,1787965339641208836),(26,9445818463006825775311),(27,8855401042257195696217),(28,495445992696111126),(29,1085494518219333783),(30,12544348968460132958285),(31,4612127421773908451378),(33,1121519466879885407),(34,2170443155347414701820859834843140),(35,16711893082),(36,1008923976355536948),(37,16712073319),(41,1842014031989407748),(42,1067474619869798548),(43,11216124833512066236456),(44,94569275646117),(45,1540281106246066198),(46,210013902397502),(47,15385147557460872699908),(48,123159664599129),(50,972894623742074901),(51,13691617436),(52,963886881912594521),(53,8376934776210613824380403431227396),(54,7896161326732369666102),(55,210472778704296257388619669508),(56,1032557456617149014059281473570),(57,65289927232941165468991648),(59,1711436583984865309),(60,4612172457220762148926),(61,8228103644170304176287),(62,1540284404713824278),(63,8302007711856162234504),(64,563010432735363132),(65,959373385405841557),(66,131956026056794),(67,409875950441381950),(69,93694038668630720082255891),(71,64684172618651991707910194),(72,1121522766153678973),(73,9298122882431689613332),(74,614082944839155207476097794104),(75,123709488226487),(76,15503909065),(77,115154648930315456599220277),(78,792373507637275007030577659936),(79,117110606307492),(80,435582034234352552309806669561990050185220),(81,13020446739),(85,229256563482677),(86,1906774311216794944871311725854774),(88,131957099790447),(90,990910679572709445),(91,9445818463006959935664),(92,69521056885096928407879762),(93,873787398487720084),(95,1873616206670782517),(97,1243022086335799314),(98,1243039678521843730),(99,106664775925909),(100,117111008805013),(101,873797844385112213),(102,1121528813870284981),(106,1013428677709832349),(107,1013428127551529110),(111,1252030385236402194),(112,1252047977422446610),(113,128651250049133),(115,106664910143639),(116,1085494518689235159),(120,968380583385489559),(121,968380584794800279),(123,63477127922504297561801359015194984479),(124,104465886920853),(125,8892371093803075444872),(126,74961887156150509528399954),(127,76472454256458927711395929),(129,65289853504521011769712796),(130,16712073328),(131,25692219515670119061798916),(133,8265114239652869873833),(137,563008780850552873),(144,27203708840586732533669906),(145,7932973739093930516628),(146,873801142920011931),(148,986394983572717723),(149,136351656124469),(155,76171514154725018816651433),(157,14630469673),(158,1116994974384062515),(160,14631108698),(162,207264049455166),(163,15495828038394059333636),(164,123157987205275),(165,441402797100326962),(167,1040451924875976905),(168,1135028614817333413),(169,8117526762517664342170),(172,131405465510039),(173,9335137992517187444937),(174,117110606323893),(176,1270046982769172501),(179,1720550983542964255),(180,8486403055961120710737),(184,127005942538403),(186,72846488535426225875116201),(193,1297089471455674396),(196,990910679573143747),(198,15495828038393589571588),(204,130869835760325128897200163),(205,72846303932862655343345815),(206,8302007727800288903324),(211,1013431426488434778),(212,123157383282747),(215,10773132750418941878306),(220,130303403532450),(221,873798944366575778),(223,170427993628707),(224,1765473183785664542),(225,16711639164),(226,62641958614884720797132731964388163588),(228,25636380703),(229,1693419986855059509),(230,118211795796151),(231,1080963974248136761),(234,1080987064260730976),(236,71032915225967506482290846),(238,8523409190181297176759),(239,8892371075658582827117),(240,122609372487847),(241,23576857594774246886965252),(243,1121528261094211637),(244,117110270763172),(246,1013427027637084332),(252,164382223220766),(253,8228144178216016732310),(254,252559716987521837669936152580),(262,6369414459848786694579663816376346),(263,9298276008119837245532),(264,1769961388371099652),(265,1697925783156621341),(268,1342130966160039973),(269,8781713157805254959274),(270,7140240110045289796713630539513888),(271,96725429042773705840017453),(272,1085494518219202718),(273,15495828005958063661060),(274,1085494517279678622),(275,14094897792715420532767),(276,131955623100457),(278,9298280541413258485929),(282,9445818464105330491560),(285,3320792278522405650501),(286,1013428677844066463),(288,1441184869865873447),(289,117110136447140),(294,4612172439626495483952),(298,169881056796727),(299,8855477588061859422344),(300,72846562344937013135106216),(301,999917878962143406),(303,1080992568933204166),(305,8523368656685273522371),(307,860270548063289431),(309,1720492717614284886),(310,470967745382299402327263496606319045132292),(311,138551887888505),(312,4612194959274168221737),(313,11216124826914795126824),(314,206716306915383),(318,97318457409704),(319,11806353090426855424029),(334,13355929156956256428111),(335,127243427452557489923858453),(338,11363577186163292930067),(339,123709353795753),(345,1139528917520392361),(347,210013231210551),(348,8892407130847639757015),(353,16644964472),(354,8892371088304913244318),(355,58639728370867339409965204),(360,15503974591),(368,1540340480075300951),(371,9150593987837110427737),(374,33551639439835496391606276),(379,573051790804008324367333100633084387377156),(384,74961259975859206752632996),(386,14020534418896506036332),(387,4611965271844411744260),(394,1008923976758190138),(397,1765621066959118414),(403,12765570287955625025562),(404,1752110268949422126),(406,208915598368813),(407,68727060807739),(408,1387139475112828948),(409,614054530138126393590352691218),(415,210013633912911),(416,112162871140533),(423,138552223965370),(427,11806353088777319522335),(430,14094708654722727190559),(437,14094708618988599263279),(438,14094708618988599263263),(441,12819316918),(442,16711852216),(443,13893099706),(445,563016480385065045),(446,1013428127954231497),(455,1441249191564607520),(456,1040449725718405215),(462,441404446032191541),(464,115758115625862551181082653),(465,123709958054047),(469,4611965271844411719684),(471,4612231013362437890104),(474,11953868503918762827842),(478,112163609419970),(479,116561924366530),(482,72846082571939269527904425),(485,16711950519),(486,463919145969926223),(487,465523227511554482182720107717173505802270),(488,12027736550504854519879),(492,16711950460),(495,127008090284230),(497,8892393622248183341226),(498,1035941177416278210),(499,69521204585165703364550792),(501,441404446032224311),(502,1769956439092584452),(503,6789212563826609037448),(505,427445830382119131187872109894350653554741),(506,127006881472551),(508,65289926922151001349087285),(509,1071983718196240553),(511,118209782390950),(512,563009333559517239),(516,563003285910020155),(517,210014103625815),(521,12618036870511374032969),(523,123710025162926),(524,8781713157804114108586),(525,8302003208256535044265),(527,132506923622598),(528,7017978670445036409790575547867140),(529,127008694264009),(530,136905372786869),(531,12986944728738331992133),(532,210564866203708),(534,4612231001816760426552),(535,940872212884411088938564042756),(536,12617996333166656921622),(537,1747438439814627332),(538,122060220735686),(539,1769956437951479812),(540,544996034561630264),(542,77380144857959665627627696),(545,15436415097),(547,1711436583985127484),(548,7896044199604805771322),(549,11363685274753574543410),(550,849255280101142597879403814994),(554,139104396091548),(557,128452427041132916654030918),(559,9445818463006825767088),(561,1783467236833591300),(565,72846304040971588737613878),(567,1805985234970443780),(570,12396716465226540220488),(576,633901773564598942791458267304),(578,1008921229322191048),(585,207265324556375),(588,1787979085415464964),(607,8117540287063462060180),(615,220457316237342),(616,224855362748446),(617,136904701567159),(618,12618644930128348119127),(621,213860246470686),(622,9445818463005818855593),(636,217708537167902),(655,215509513912350),(657,1751936541212688388),(667,14094852751771008909343),(686,237712598388891330330898038788),(694,139103322218668),(695,139103053717676),(698,1711436583582212125),(699,1787965338231652356),(700,13909408043658937589764),(701,4612127416274538373124),(703,1769950939722170372),(705,12986944727089064615967),(707,103366736641765695558180895),(723,1693419986049638456),(724,16711753897),(728,12544200349672429731907),(736,51509836397080758508655971241354838034),(739,130857387548873),(741,11363464597822077575204),(743,1720507011534028894),(756,1878059874324602930),(761,562164749229097570219685738814962668101636),(764,23576857671343687828996100),(768,139102851383354),(769,1135035760232996921),(770,990909029500354708),(776,1071983719337189542),(781,140754200305845),(786,596755109056641905164022898778),(791,208915598581789),(792,3579091739248066953275),(798,132506655056073),(801,14499577742232557813764),(805,60153611234756722313895573175625154594),(807,1751946989861617668),(810,15503646889),(814,25636356143),(817,1153054011261845679),(818,14094897792715420532815),(819,131955758006358),(820,1008924527521357993),(823,12987070831177367224400),(824,255041944849009797557095907332),(825,132507057873052),(828,210014305083451),(831,136905305702511),(832,131956429095008),(836,1860053172396662863),(840,93699720981956379061714999),(843,1765621064811290657),(845,132507192058014),(846,126456320434234),(848,1080995317913600191),(851,8053252101),(853,57491017589530227767376192838092308498),(863,237501088940082),(868,1008923976489754678),(869,563010433809391707),(871,123709488152759),(872,846815671782057824739752845364),(881,8376912496917237589239450678476830),(886,1071983718397493406),(891,213862461562910),(899,16980582641),(900,225328059175747842285173432324),(903,1387177408398270500),(906,115456548321307236879417374),(907,208915598770235),(908,56494056020445599944195915579765571588),(910,940872211925049781172272726020),(911,122610177982639),(912,4464535452037144952888),(913,29017724957496355705962526),(914,8518921544236074624317300536606724),(915,940872212367771638941302087684),(916,3449173),(917,8539877397150623018251541990006788),(918,1751948089373245444),(919,37781219511453021240459268),(920,3547457),(921,22972025817643301749407765),(922,2877935295169348952082),(923,432388448268328987),(924,22972025741072761161400324),(925,37781219511453021240590340),(926,1751961284318208030),(927,129660910084843282132140099),(928,264946674236744958718098243588),(929,116561655308372),(931,127243058445614023782727747),(932,227055728476210),(933,115455957953430488042815518),(935,3219733),(936,3252501),(938,2498837),(939,3350805),(940,3186967),(942,3252503),(945,3219739),(947,999917878962045090),(950,57491078444189398967406892503074553860),(951,231453774987314),(954,1085494518219448521),(955,25636487215),(956,3858174576317636185872762697997317640739340292),(957,13423149159),(958,3186987),(959,3219755),(960,124830741298040616528920658),(961,136904701567177),(963,235302065684530),(966,99516809379901),(969,15436677288),(970,3449141),(972,16107765928),(973,3547445),(974,14020660539472852377660),(976,3449143),(978,113262516822174),(980,3383611),(981,3416379),(983,3547451),(984,9150409311109021220904),(985,208922913775708),(989,589330793994064302261084176552),(990,3383643),(991,3514711),(992,3514715),(993,3416411),(994,136351657132089),(995,3252549),(997,3187015),(998,179775386009630),(1001,1040455223880638665),(1002,32039412254177979615526942),(1004,409875950441316374),(1005,229254751731762),(1006,441402797100351538),(1008,14462751801482010001480),(1011,8117540287062723698850),(1012,1071983718196175017),(1013,2580789),(1014,1004407182790541471),(1016,12618253041643951898694),(1019,37782916801080430097506354),(1021,139103322153108),(1022,1053968771004096598),(1024,139103322153141),(1026,56221692196620257058455640),(1027,3187039),(1029,11363464596172743024660),(1030,1531290399598616581),(1031,68010047220550132426768520),(1034,3514721),(1035,9445818464106874273960),(1037,3416421),(1038,3449189),(1039,126458467917914),(1040,12544200349672563974212),(1041,1878054926387961875),(1042,3416427),(1045,93699720981899754212884535),(1046,11363464596172608782371),(1048,37782916796577929981739082),(1049,113945280370823711748218962),(1051,118210252169397),(1052,981902380738797652),(1053,963872587053187123),(1057,122060287959223),(1058,132506923622566),(1062,169328750534697),(1063,828761848514101396),(1065,120960709206164),(1066,8265042167210055508026),(1070,208922041360443),(1071,1396149973036736534),(1078,210013633863759),(1079,4612100382032457539620),(1081,1139534415213011092),(1085,1693419986855043127),(1091,132506654728361),(1093,16711950505),(1097,25635856415),(1099,9150593984536293089332),(1101,4464535452585155821623),(1103,230905831325749),(1107,1711436584387780661),(1111,11363757330148522106900),(1114,72544183207936093340794964),(1115,1720437187243892823),(1117,1085494517078212766),(1119,210013029621815),(1123,210019204644958),(1125,14020579461491594838141),(1127,25636356155),(1129,1441255788365873184),(1131,210022492979294),(1133,126458199482454),(1135,11806479191216354689072),(1139,1004421478052601992),(1141,29621708125842119395303462),(1143,1139547060199948383),(1145,12986944728738130665545),(1149,563009330740633622),(1155,115463853794963155640057911),(1157,1040444776372437175),(1159,981897980142665818),(1165,131405465313438),(1171,1040436529632567462),(1204,1053942376483864633),(1224,100067638239284),(1259,131953609744438),(1263,1117015867253227609),(1264,16644964582),(1265,136355549855864),(1266,69521204585165703364550825),(1267,7896107283536841220150),(1269,100066833408057),(1270,115159334912280158032871480),(1271,113648177637759680863010872),(1274,25636298783),(1275,118761685827767),(1276,4464548965035251580984),(1277,207266331328604),(1281,12617996333166656790595),(1282,208915598770229),(1283,208915598811189),(1284,210014103363639),(1285,3383607),(1288,1720507014487425118),(1290,1053968770869878868),(1293,9150544393257775521846),(1294,123159933796447),(1295,3481957),(1296,131956429357152),(1297,14020345250115876519990),(1298,1630363545428901930),(1300,1085478023397236905),(1301,563010433742094389),(1302,1040455223410761887),(1303,1630365194897940522),(1305,4464535452037144838166),(1307,136905372737752),(1308,136905372737751),(1310,116554340130821),(1311,1040449725718405270),(1312,1531273906991308805),(1313,4058562950183015301158),(1314,16712081633),(1315,3615985224646505488434),(1316,1387139475112869893),(1317,1387210943570026501),(1318,76473450434700799750308000),(1321,1711436584387829820),(1322,3383679),(1324,1085496718316200105),(1325,136903694655657),(1326,3416405),(1327,1085497266528452719),(1328,267424670415232505818739146772),(1329,3514709),(1330,132506923622439),(1331,210564597612600),(1332,119861130461267),(1333,36573400640615597048528916),(1334,15436029957),(1335,121510263562434),(1336,819721658540924933),(1339,552186547411574018525864583304),(1340,210013231210558),(1344,1252047977422446613),(1345,1040432681274646678),(1346,136903694672053),(1347,1720503715952509022),(1348,1121523313090568342),(1349,136903627808952),(1350,3416445),(1351,37782916769553033279799316),(1352,1040453574143271062),(1355,208915598639163),(1356,1121500773102297238),(1360,1860035030454779983),(1361,4464548963385917030456),(1362,136903493492920),(1363,4612095893827939188789),(1364,25636233278),(1365,132506655056079),(1366,116559507824724),(1367,4464508416693807546400),(1368,18611017479185178991377928238252908562),(1369,3449209),(1370,7896044199604805869626),(1373,16711852201),(1374,132506654728355),(1375,8302034753247350751265),(1377,3416373),(1378,25636249679),(1379,6896643254729257418459638221414420),(1380,1720433887635169342),(1382,12544200351321898524740),(1385,1040432131384615062),(1387,130857387614409),(1388,210013231177790),(1389,130857387352233),(1390,563010433809350718),(1391,3121493),(1392,3121461),(1393,37782326334113491792052260),(1394,626470505961068951554523390111),(1396,136903694672041),(1397,242661032893111665791353634836),(1398,12618072894360322195535),(1402,1035941177416278213),(1403,1008926177526276180),(1408,14130629349410131820570),(1410,1715990219712815157),(1412,16711868597),(1415,8302007727797335933064),(1416,3383639),(1418,15973802023),(1419,1040455223477985475),(1420,3449175),(1423,25636356151),(1426,210013231177783),(1427,828755251310133297),(1428,208915598639157),(1429,126458870956128),(1430,210014304657455),(1432,187475122028636),(1434,127008022913193),(1436,1040435979809530006),(1437,1387175209643450404),(1438,1008926177526521949),(1439,1441184320042999840),(1440,16108011688),(1442,29622150964808873643917362),(1443,15503769711),(1445,1121519465001287848),(1447,208915598762044),(1450,1080966173539803194),(1452,9445818463005818847400),(1453,139103255052383),(1454,1040453574143418569),(1455,16711753909),(1456,122609372487854),(1457,1396146674501828646),(1459,1720437187243941975),(1461,210013231210555),(1466,127006882062499),(1467,136905372737749),(1468,12986944727638820446288),(1470,15705358435),(1471,11363464596172608708628),(1472,100616455331999),(1474,102266796671027),(1475,132506654916766),(1476,8892159406476499427464),(1477,945892579065248356638372061245),(1478,855784545857093791),(1479,12544457057050213105732),(1480,25636487227),(1485,127005875413161),(1489,136905305678039),(1490,68725785722939),(1491,68726725263419),(1492,25300811835),(1493,29621929599373639917387798),(1494,109963243298868),(1495,563010433742258268),(1496,37782510954696409776357408),(1497,228705801322558),(1500,563010432869826620),(1501,4058725100662133604402),(1502,63477574189987661186125746889952919618),(1504,98967321714740),(1505,563010433741979690),(1506,33249076024624198285975602),(1508,27716862011),(1511,122608902586519),(1512,130857387237539),(1513,8523224523902394065032),(1514,851282596235452572),(1515,1720435536902676542),(1516,139102851514458),(1518,1396148323836420134),(1520,1053944575775555645),(1522,122608365813934),(1523,112712626946228),(1525,210012559826975),(1526,15495828025202067570717),(1527,1040435979809480854),(1528,1414163272303042586),(1529,1040435979876753577),(1530,126458065264724),(1531,119858981978175),(1532,131955623256148),(1533,210013902397534),(1534,1720433888440623195),(1535,16711753912),(1536,4612231013361833705528),(1537,972891882211803305),(1538,1711436585126076507),(1541,15503056967),(1542,68726859595835),(1545,11437233557518980358191),(1547,563009333358198839),(1548,77380144799411771899830473),(1549,1540281106246066246),(1551,210013230915615),(1552,11437481256048577101871),(1555,1711436584387518493),(1556,963886874597425235),(1557,3615931166605556752425),(1558,131955623403604),(1560,131956832108628),(1564,209465085984824),(1565,25637544127),(1567,1085491218744918185),(1568,7969898764534040232086),(1569,103366375415965),(1570,1747442836787339282),(1571,98967321780281),(1572,12617996334815991488534),(1575,102265856663610),(1576,8265123247402617921620),(1577,119858042708058),(1578,15385620503041577467954),(1579,117659019452502),(1580,963869282814124084),(1581,98967321780276),(1582,126458065084500),(1584,12544222867670566584397),(1586,106663500832919),(1587,534855080350019732779898961975),(1588,441397847418904617),(1591,13355938164705535516714),(1593,27918057531),(1594,138555109474428),(1596,11364045560524539576340),(1598,1878054926186668085),(1599,481941791286378546),(1600,1243039678521892885),(1602,1441211808303480877),(1603,1711436584387567645),(1604,102762052371028396944760900),(1607,9335137998564702724284),(1608,92365486776373),(1610,210012828524603),(1612,9445818463005818986669),(1613,102762273731957281459183645),(1615,109963243364404),(1617,846808417636857834106144882775),(1620,1008923978503880793),(1621,14093794414105383624759),(1622,9445818456959444811977),(1623,118210252177591),(1624,9445746396616224669777),(1626,8523404688231541416137),(1627,120960709206212),(1629,1878059874593038386),(1630,122060220833975),(1631,126455917781044),(1632,37783396411924394239557688),(1633,136355549446196),(1638,12617996333166656921670),(1639,126458468565082),(1642,11363577201006901370909),(1643,11363577187812761837597),(1644,127248593063336578107744306),(1645,128657222557782),(1647,1711436585126027349),(1648,11437233557518980341782),(1649,1693419986855043128),(1650,963862687354896441),(1651,1720433888440623191),(1653,14499546182396724600850),(1654,136355146301539),(1656,16644964520),(1657,13423149177),(1658,1878059875398467634),(1659,127008023060663),(1660,1080992568462663776),(1663,125736255201669285199405106),(1664,1139534415280119956),(1667,128654940856372),(1668,563009333357953084),(1669,1135030266031145053),(1670,229253677752355),(1671,14094276341596508635188),(1672,119859250413631),(1674,227056332455986),(1679,12617996333166656446483),(1681,36573585139585928240005176),(1682,9187478464378637549622),(1683,1927594522087743541),(1684,1117021365884354671),(1685,12617996333166656397331),(1686,196271215050812),(1690,1787975233433673746),(1694,1531277205727518793),(1695,2285845),(1696,229263006474299),(1697,1040449724912836771),(1699,6369374840931900075437192479227932),(1700,954862085438341181),(1701,1396148323836420118),(1702,130857387352239),(1703,130857387614403),(1704,6937272407523680820169070895939602),(1705,104575662488404121520398365),(1706,29621929590366440528429076),(1709,16711852215),(1710,10183012602437211217941),(1713,8892402629995650212009),(1715,208915598319661),(1716,231452701007907),(1718,11363640238757300838436),(1719,1342104577746755623),(1720,131955758268502),(1721,77380144857963514052419753),(1723,6937153604574684619672273482842194),(1724,117110606332085),(1726,208915598639149),(1729,123709890928812),(1730,209463542431794),(1731,210012828524599),(1735,1067465274222354596),(1738,140754199961769),(1740,210014305083454),(1741,11806479191216153337904),(1742,126035128795223068785655858),(1743,1085496718316462281),(1744,1135009372893061174),(1746,563016480049528885),(1747,1387139475112869933),(1748,106389641527147773230243913),(1749,210012828524606),(1751,210013230948383),(1752,4464553466435654320178),(1753,16107765881),(1754,623996741834678803559212351544),(1755,120960776315061),(1756,1693419986183954488),(1757,11363640236558076231700),(1759,123709353722004),(1761,37782916629923850497703956),(1766,37782326334113491792052244),(1770,14094366437786567262314),(1773,8523301082347682996388),(1774,118210252169385),(1775,118211795779765),(1778,117661166936150),(1780,231452700983333),(1782,1878069771338784859),(1783,8523364145386782736542),(1784,1040435979809628329),(1786,11806479191216153337888),(1789,123709958054071),(1790,4612172441275964235802),(1791,1071983719337238694),(1792,120960709206197),(1794,12618117935304666701894),(1796,138554572243065),(1797,116559507759188),(1798,138555110064252),(1799,1117015867252473951),(1800,1080987070233444447),(1801,1035951073959657567),(1802,1135030265761988703),(1806,1117015867253129305),(1808,8855473106452666024104),(1809,123156577443936),(1810,138554573144173),(1811,8634031099576356520025),(1812,1711499815500619836),(1814,103366241099924),(1819,1414164371814653978),(1820,777501304935034428973220593690),(1824,918837140468826260),(1825,9298167937122211668057),(1826,873803341943267476),(1829,14094366441084967092286),(1830,1135024768069632083),(1833,1085494517615059102),(1834,1711496513744511068),(1837,128655343566911),(1838,138550948364351),(1839,12483739711),(1840,7527118359970660556956),(1841,138553901154425),(1845,9298194964216057405525),(1846,136355549462582),(1848,15503597743),(1851,126456320278591),(1853,1080966177231274096),(1854,123709823819957),(1855,109963645616191),(1857,102266662002749),(1861,9298167937128117018710),(1862,138550679928895),(1864,136355146694762),(1866,126456051843135),(1867,131953610063935),(1868,131953610522678),(1869,1896049531674861590),(1871,1720503712730660958),(1872,1008922878186299481),(1873,136351656640575),(1874,1720507014755827806),(1875,954862088324022309),(1878,138554169589859),(1885,8265096218101628436561),(1886,963886875000168532),(1887,1116991672023973949),(1888,562184687527292841289387631046402339225628),(1890,229256563884085),(1893,1053968769125048378),(1895,25502392365),(1898,32342234058941789287006258),(1900,9150512907099087233144),(1902,136904701305001),(1903,14020561426196525269084),(1904,208915598639181),(1905,208915598680141),(1906,841825826218405933860268695589),(1907,1720477324317278260),(1909,129208119845033),(1910,963872586918969395),(1911,11806461176817845182512),(1913,1860040527677186101),(1914,120960574890165),(1915,10182985580289221427221),(1917,16711852213),(1918,8486511197878789914713),(1919,1013420429225042077),(1920,126455917781049),(1922,118210520432791),(1923,14020489368602487259222),(1926,9298122900026426335321),(1927,1878054926186668087),(1928,8486457105753718923357),(1930,1711499812279394396),(1932,8302034753247350751389),(1934,93095921997267403016724516),(1937,1135043461243666541),(1942,72846562218810382696652936),(1943,126457259958374),(1945,140754200305847),(1946,15436677241),(1947,99517682000020),(1948,1693479915943305304),(1949,8892159405376853581960),(1950,534854177640611173770177265800),(1952,136352864600167),(1953,104465887043743),(1954,11584929111147557642266),(1957,1693479915809087576),(1960,9445818464107209547949),(1961,16711868585),(1962,131954818097264),(1964,109963646017594),(1965,4464593998832300654642),(1966,126458870571104),(1970,1035951067718426709),(1971,16644636785),(1972,1117002666804420677),(1973,16644964552),(1975,4464553466435654311989),(1977,1080981572541161561),(1980,8634040113372681027673),(1981,792368671343709745354696278044),(1982,126456051998774),(1983,900822188176105523),(1984,1117009269243183173),(1985,1724945183575547960),(1987,127005942538409),(1991,119861129420883),(1993,11438062289678129561622),(1994,210019204644974),(1995,1720475125294022708),(1996,1008926175513010230),(1997,51680737927190),(2002,1135035763588440154),(2003,210022761447606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474192 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47a072c35f0755 0x14bc0b08dcd050e 0xc6c27c87630932 0x1c041b1865d066a) (w 0x47e59488510f7a 0x1c14280c50545 0x215c3ca8335023e 0x9a618d874f1652)) (q (w 0x1acc37c826511a5 0x176c0be818708aa 0xaf6241870b0a32 0x205441f8a55044d) (w 0x151429642279092 0xa0467042bf881a 0x13cc334898c85e3 0xe2217dc9c11dfa))) (q (q (w 0x2acc39886c50b6e 0x2c7a1a8c86310d2 0xb7c1af83511a46 0x2c5c07984d886c7) (w 0x265a1bfc3dd16ea 0x3dea1c5c949106e 0x10dc37f873d0ed6 0x2104546871d0866)) (q (w 0x212c398883f14aa 0xdfe27f837e874f 0xeae02386291379 0x22544cc8559086d) (w 0x151c446843687e3 0xaea1f8c3f10a96 0x12620e3c1c706b6 0x122c67a42bb947a)))) (q (q (q (w 0x189c4b5435b9346 0x4cc229811e87ef 0xa14297852d1772 0x2b8c43782a90d7a) (w 0x1ef40d5811f866a 0x215c428879514aa 0x25947cc85411446 0xb5417e870d1286)) (q (w 0x258c44083750d8e 0x257c55d892b0a2a 0xdd6383896f005e 0x47e5948ae1023d) (w 0xbf436e81a912b5 0xbfc74c443b85fe 0xdd41fb44538e0e 0xfda1bac2ff1256))) (q (q (w 0x1b1c1ba843b0e1a 0xdd617f892b0a2a 0x257c017845312dd 0x25bc38389d687ef) (w 0x257c0178bff12ba 0xdd436643f787ee 0x25b21bac3f70a2a 0xfde4ae83750c52)) (q (w 0x39b221dc62912b9 0x324407445386ea 0x7dc6ed81d10026 0x1a5435841d18082) (w 0xb26164892683ef 0x11764d28da51345 0x20fc550842d03c5 0x188c4de44738d8a))))) (q (q (q (q (w 0x15647704477808e 0x19a430e898888f3 0x253459a841b136e 0xba41728963126a) (w 0x2acc362827505aa 0x11c4de847910ae 0x187c51689b688f3 0x106c06b89350f4a)) (q (w 0x3bc1ff883705de 0x207a20dc047137a 0x11ee02389bd0132 0x121e02386151379) (w 0x29644db44b3936e 0x26f43158615126a 0x14464b184d9808e 0x262228acba912ed))) (q (q (w 0x1b14279851788f6 0x11c4de82e50a2a 0x269c5d481ca8a3b 0x25dc02389bd0a3a) (w 0x1a5c0538cea8397 0xe1c1c48e370272 0x29543d58d110b2a 0xa8c4258731107e)) (q (w 0xa0c18f88411586 0x11c4de82e512ee 0x15163c482728a3b 0x26f228ac51d0a29) (w 0x72a28ec047010a 0x18a44c441cb8b6a 0x55c0538ab08ae7 0xe1c0f58139047e)))) (q (q (q (w 0xc3c71b8389043e 0x1eac3988b3b0546 0x218c43088690f2a 0x4e618f828305ca) (w 0xc3c71b824b0e6d 0x7ae18f82830f56 0x1e24139804d0305 0xe1c39e82450ed2)) (q (w 0x224c0e581eb0f6e 0x233c5c8831f05ca 0xc0c68881391552 0x4820e5c047137a) (w 0x92c0b180a70266 0x1eac151830f1c6e 0xa0c3dc87b70f2a 0x18ac0e54121863e))) (q (q (w 0x2aa409083890d8a 0x2e4418f82e5119e 0x26f41818d110272 0x6046404163808e) (w 0x165c15183f31c6e 0x210428a8ac30f56 0x1d34267880902c6 0xe1c449873d048a)) (q (w 0x233c55481210712 0xb9468881391722 0xa0c1818047137a 0x1820b1c477063e) (w 0x262402389bd0cd2 0x26d402389bd09e6 0x11c17289bc8397 0x144c08541eb929a)))))) (q (q (q (q (q (w 0x11c16f89bc8217 0x37c41648ad287e7 0x18544db83f312c6 0x7ac16a8047137a) (w 0x7ae02389bd18a6 0x24d2164c3c50ae5 0x11c4de82e9054e 0x11c31a89bc87e7)) (q (w 0x133e335843688ef 0x26da28ac6a50109 0xa041b5459f8c3a 0x125624a87da8b6b) (w 0x1a6a130c26116c1 0x147440f81d70fda 0x1ea2dbc047137a 0x192434d831d03fe))) (q (q (w 0x3e940428b4f0bbe 0x26e425986d7137e 0x1c0c4308825151a 0x19f402389bd17ee) (w 0x207a03dc5b70afa 0x26f403d851d0d2a 0xbe4620407b808e 0x26dc4c4869b02de)) (q (w 0x137c04286150c52 0xb7c6a5889b01b2 0x26f40b1894d0afa 0x37c440f416f808e) (w 0x58c4a6816f12c6 0x1bf443187a112ee 0x11c4de857d00f6 0x11a413081410cfa)))) (q (q (q (w 0x24d41fd89b680f7 0x11c4de862b0c2a 0x243c1bc846502df 0x26220ffc17900f6) (w 0x185431489b71bfe 0x1ec2d58047137a 0x7fc12e808d02f2 0x7fe1d58516811b)) (q (w 0x258c49a8df11299 0x26f416f82e905ca 0x438b4261808e 0x11c36289bc86f3) (w 0x1cc41f982bc8757 0x233c0b18869129a 0x262436b81a712ee 0x15f427284eb1332))) (q (q (w 0x14740ff89a700f6 0x69e4df8047137a 0x20fc52a88cf0c01 0x69c4df857d0756) (w 0x69c130881e834f 0x69e02389bd011a 0x333c6f886351269 0x295458f8963011a)) (q (w 0x262427586c5107e 0x26f40f581ff134e 0x24d2130c57d008e 0x2c7c4b1847703be) (w 0x15f428e883f14aa 0x2a34130894d140a 0x262427586c51082 0x26f40f581ff134e))))) (q (q (q (q (w 0x26242cf81a7008e 0x1f9a0efc047137a 0x18bc23941898312 0x269c44a8f8f09ca) (w 0x9860f58047137a 0xb340b980c9058d 0x2f3c0098bef05a6 0x142c131816f08ca)) (q (w 0x19744b182611332 0x29547678b1f13ea 0x234420883f151a 0x26dc241871f134e) (w 0x14740d381df090e 0x1ee2be807b03fe 0x2fdc36d80e31a11 0x58c19a8b3912ee))) (q (q (w 0xa9c61f894d179e 0x36e43158999126a 0x77c24389b700f6 0x147438f81a703d6) (w 0x15f404681ff134e 0x1cea03dc047137a 0xa9c4a682810056 0x225458f8861151a)) (q (w 0xae02389bd05be 0xa9c4a68e9b0319 0x269c44a86c5098a 0x26f416f807b16ba) (w 0x2532015c02b008e 0xac559818d054e 0x11c4de889517ee 0x56c4df814112c6)))) (q (q (q (w 0x26f4042899900f6 0x19540a0402b808e 0x11c4de881f0056 0xae02389bd0ae6) (w 0x2624272847b134d 0xac02389bd09e2 0x32141f88696811b 0xe2437383870dd2)) (q (w 0x165c03a80f681c7 0x10cc21b88070f16 0x22544d3813b08f2 0xcdc5548b1f0b5a) (w 0x1cc41af862f01c6 0x2a3441f8a551096 0xb7c04686c51082 0x11c4de802b0936))) (q (q (w 0x2fac21683a681ef 0x2aa4071833701ee 0x16b444a862f163e 0x29544208a8d0936) (w 0x1b144258731107e 0x26f416f802b011a 0x1d2a071c35f008e 0xa24346836d1eb6)) (q (w 0x1b4c4bb8f951372 0xd7c07189bf0dae 0x1b1441f8a551416 0x16b415a82df011a) (w 0x23602389bd0056 0x1a1c4db8adb0281 0x1bfc33e86d31372 0x15ca071c08d12c6))))))) (q (q (q (q (q (q (w 0x1745ec40f786fe 0x61406b8f3c82df 0x189420d82f30082 0x5042418a290bb2) (w 0x1b144d3898909be 0x126c03d8db90b4e 0x1c2c02389bd0056 0x1ee04689631376)) (q (w 0x295407186d71a21 0x253203dc07b107e 0xba417289350592 0x2344b189bd05aa) (w 0x26fc03d80471376 0x26241bf881e80f7 0x26f427284f1134e 0x11c04689630056))) (q (q (w 0x121c07b89b681af 0x26f40468963134e 0x13644dc40e3808e 0x3b3c34489f5002e) (w 0x20fc5468a5501c6 0x225406b86c51082 0x2344b189bd0056 0x26ec03d81eb008e)) (q (w 0xae02389bd0a2a 0x26f44d380611545 0x7ac01589b5008e 0x2361f088ba80f7) (w 0x314a06bc6f71411 0x12cc02389bd1736 0x295421786fc81c7 0x3de420883f151a)))) (q (q (q (w 0x3de07b85890a3d 0xed20d3c2870aed 0x34c71641df884e 0x36743998a6a83ff) (w 0x2a34372866b0c9e 0x1cc1ea840284c3 0x1c0618ac70a0e 0x1040be82610316)) (q (w 0xec41d68989043a 0x297437084ef074a 0x1d442198849102a 0x19ac02987e308c6) (w 0xbe419b88950672 0x2a34372813b126a 0xac4da8ce31082 0x7ac02389bd0c46))) (q (q (w 0x3bdc2584073929a 0x118c3a880730952 0x297454686e50cd6 0x338c19b83391082) (w 0x13bc44a81eb167a 0x26f401589b51332 0xd445d24073808e 0x7ac1928cc10e02)) (q (w 0x11c4de802b136a 0x348c467418b86b2 0x15ca0f5c35906a2 0x266430a89b716ba) (w 0xe34122851f0c86 0x212c52a87311722 0x16bc2d986c5107e 0x15f450e858b0b12))))) (q (q (q (q (w 0x7ac1908359112a 0x11c4de802b136a 0x2664700806083d7 0x218c5598ce30d8a) (w 0x25341ac81eb0e02 0x26f401589b502c6 0x17020f5c53b008e 0x2aa41448071000e)) (q (w 0x26f4569881e800f 0x31a038c0ef008e 0x8760ed884f1522 0x1c4177816f136e) (w 0x1c4b180ef07fe 0x58c4a6818b137e 0x282c0f582271082 0x15f41ac8ad91722))) (q (q (w 0x20fc52a88cf143a 0x11c4de89b50d8a 0x85c6a340078056 0x1a5c1c28763086e) (w 0x42c629407186b2 0x13bc27989991312 0x26d40b1894d000e 0x1e02389bd0056)) (q (w 0x5be0068c431cc1 0x26dc4c4845502e9 0x18c30a8629010a 0x26f40b1894d02de) (w 0xba44b18935008e 0x26fc00382d505be 0x1e02389bd0316 0xac68580730dd1)))) (q (q (q (w 0x7fc0a04063937e 0x38046ef843f0682 0x2fdc03d800712ee 0x27b4031407381c6) (w 0x26d4039899909de 0xb7c5fb82930056 0x11c4de80e312c6 0x1af424785c080c7)) (q (w 0x2a0412782c080e7 0x22a03dc75909b6 0x4fc13f40858152 0x1ec3a680850186) (w 0x153c050836280f7 0x1ec53585530b66 0x2c9437f8aa900e6 0x282c39881c9163e))) (q (q (w 0x21ec41f884b14aa 0x26d444a899909de 0x26f416f80070056 0x7fc6294073808e) (w 0x18c370834500e6 0x26f4071896317ee 0x1c4bb8293008e 0x1e003860080c7)) (q (w 0x1ce33882870929 0x258c5fb83630101 0x11c4de802b136a 0x253400389bf066a) (w 0xd8407b407b80c6 0x295411184370392 0x155441f8ab30cbe 0x36943628c010aae)))))) (q (q (q (q (q (w 0x26da040c33505ca 0x2644b1807b0136 0x2ca409d89350396 0x18c4a68007137e) (w 0x26f4279898900c2 0x1ee01589b5008e 0xd8c4b181cb18a5 0x26d444a808100f6)) (q (w 0xcd402389bd0056 0x18c4a68007137e 0x26d41b185108117 0x188c4dd83350056) (w 0x1c4df808b1372 0x11c4de8063129a 0xac03d8da48057 0x18c4a68007137e))) (q (q (w 0x1f82003c047137a 0xb946d3402b886e 0x10442068738808f 0x1ee008898080c7) (w 0x9601180250551 0x3652045c3cb0459 0xe04380409b8e1a 0x1a3c0c08a5504d2)) (q (w 0x2ca45dc8bb110a2 0x16c1c540a1866a 0x1c041a982cd01b2 0x215c4288b1914aa) (w 0x38e436831a80b7 0x3d4c5ff8a691aed 0x10dc07188631632 0x3b8c3748d7d0672)))) (q (q (q (w 0x1b3426f80a100b6 0xbd4181899d15ee 0x1b74685888d000e 0xbc045809b1336) (w 0x16e17a8f87000a 0x16a018c6130061 0x68c2bf405b8dae 0x47c18d81170822)) (q (w 0x1a2c134852f0a5a 0x21445dc8a550f7a 0x22e594833505c6 0x25242128a15175d) (w 0x1c68588b50116 0x29a44cf8931111a 0x22e002802f1072 0x24c4114870d1e65))) (q (q (w 0x1b5c002802f0116 0x22e18186dd00b6 0x26e4d086331309 0x28545428d491771) (w 0xbc00c87830a0a 0x140178d0b15ee 0x26e017809a8033 0x28dc04d87831861)) (q (w 0x1b7404580190a02 0x1b5c002802f1262 0x2f0200cc6db00b6 0x102c4308a8d140a) (w 0x22e5bb8ba280b7 0x30143738335129d 0x666ad80188137 0x21a050cf530f25))))) (q (q (q (q (w 0x2c9c1c340e38782 0xe6c2918c4481ef 0x29e09980a70322 0x227a08bcd3f01c1) (w 0x195c753870f0f2a 0x267c00c83750526 0x8a2099c1e50db6 0x4ce0998949084a)) (q (w 0x1b8452d851b026d 0xfe2099c1331262 0x1004534899b0a02 0xb5c2ef86570af6) (w 0x641ba81331292 0x267c44686dd000e 0x70a099c1c30db6 0x4ce0998137805e))) (q (q (w 0x1b74003413b9576 0x50677d8132827f 0x4ec333805b0209 0x2ddc33f83d90282) (w 0x1b7400386db0266 0x1e6202dc1330116 0x58e3c1808b8276 0x1dbc00f80a70e1d)) (q (w 0x2f0429782811492 0x214441887950f7a 0x26c2a0849110ae 0xdd408286810cce) (w 0x50409d849b0032 0x58c02d80050086 0x4cc0458aa505aa 0x7e36b86dd000e)))) (q (q (q (w 0x6ac16c835f0e75 0x22644a789370502 0x4ec00c83750a82 0x1c1c002805b0282) (w 0xc1c49b408b803e 0xd7c15b8899129e 0x16c09d801906ea 0x22c372885114aa)) (q (w 0x50400f8707000a 0x40e1401f827e 0x100200fc6db003e 0xdd438380050002) (w 0x266c5fc86db0032 0x7c4ce86dd000e 0x2441ec405b826e 0x16e55d801f00b6))) (q (q (w 0x22e02d801f1681 0x2cac048c401027d 0x7c00c83751472 0x1c1c002800100b6) (w 0x254202dc6db0116 0xd7c68483351df6 0x16c00c83751c26 0x272c38380050cae)) (q (w 0x22e5bb86db003e 0x27343138abb1271 0x82a045c01f0116 0x12c04540a783f2) (w 0x388a09dcb770267 0x22c00c83750122 0x1409d86db0002 0x6655d81330e0e)))))))) (q (q (q (q (q (q (q (w 0x20e45d78a451a15 0x267c36e805b142a 0x1b6c0028019003e 0x16e00c801f1862) (w 0x267402d870717f1 0x6609b8019003e 0x79c494835904e1 0x3a0c73d8aa505aa)) (q (w 0xbf41ec80190022 0x16e36c8006803f 0x1e64286801f0d99 0x7e2868a371576) (w 0x186c38682711341 0x64008832506b2 0x24c400f83d9005e 0x22e00f83d9005e))) (q (q (w 0x22c16e83cb06e9 0x7c1ec802f1262 0xb8c753873a8117 0x24c404589490506) (w 0xbc00f8359111a 0x222c00c801107b2 0x22e08d8312803f 0x140178abb1335)) (q (w 0x645a54091803e 0x266c0488efb0267 0x24600f8005005e 0x2443838b5f1441) (w 0x4de00f8133003e 0x4dc2d487071441 0x1a048c091003e 0x4ee24581378daa)))) (q (q (q (w 0x64008832f0009 0x161406686d5020a 0x1822066cefb0122 0x306c1bb83c10d42) (w 0x218c06c8b191532 0x1c33f840b0072 0x2d7c6548019019a 0x1b4c77d801f0982)) (q (w 0x14f475d40398e0e 0x13e20a0c5bf0b76 0x65c2bb87090402 0x58e1448bf1061e) (w 0x58c238853f16f1 0x1b4c12f84450706 0x50430681bd17ba 0x3743d087ab102a))) (q (q (w 0xe641e086a701b6 0x1f64431886110ce 0x397c46783eb010e 0x44360803906ea) (w 0x1c04885850032 0x1c1c08280cd14d2 0x7c2608b5f1952 0x2d7c4c240399df6)) (q (w 0x2a5c42c88151b52 0x342c01784251342 0x3340038039000a 0x7c00c80111df6) (w 0x3bec4cb40398122 0xe4002802f1612 0x37633e8ada819b 0xe406687071ae1))))) (q (q (q (q (w 0x1d04323403996be 0x2c2401c40cd8c92 0x1db429f85308073 0x35dc29e80308283) (w 0x41450888631632 0x7c04885810032 0x58e584800714d2 0x120b7ca5300b5)) (q (w 0x2c0b141758daa 0xbf45ff80391df6 0x104c050899682c7 0x2a5c00388571632) (w 0x2c685899d130a 0x2ffc0028efb005e 0xe417e81630e0e 0x24400f80190022))) (q (q (w 0x28600f81330073 0x282099c0ab18e5 0x142405f41639576 0x2b642be80431a4a) (w 0x2ac1ac8861119e 0xe40488abb1292 0x1401780190022 0x7c0d4801f0e0e)) (q (w 0xbe00c80110072 0x1b420c0c7090281 0x36454489510b52 0x6a44318b1900fa) (w 0x24400c8011119e 0x1244a581631292 0x282024c01f0072 0xbc025407d9dba)))) (q (q (q (w 0x18c42d481688097 0x384c4d584e10352 0x7c00c80110096 0x14f401781050072) (w 0x1f400580070122 0x31745a2404b82c6 0x267404883c909ce 0x26142d480b882d3)) (q (w 0x12c4cb8c5102d2 0xa0c03e800b14d2 0x6400881630092 0x382a024c039003e) (w 0x26844c2850515d2 0x3882025c049005e 0x17fc00c802f003e 0x12c27d8ae90072))) (q (q (w 0xfa43bd404b8092 0x2a2c5fc404b8096 0x12c17a8049005e 0x58c269899c8097) (w 0xc2025c0490096 0x142408288430afa 0x2c003853d005e 0x12c048849b00fa)) (q (w 0x2ba40d4400b8092 0x44024800b0a0a 0x2e01c801f0032 0xe40088f530351) (w 0x2eb2018c019003e 0xbc4aa80a10b52 0x1cc407b402f8072 0x28445f886905fe)))))) (q (q (q (q (q (w 0x1e542e581a106aa 0x2d8c0de8011063e 0xe400c8b850f42 0x2c1ba802f05ae) (w 0x10c5ad80048073 0x16018801f0072 0x16cc3748175000d 0x218c59f8b6b119e)) (q (w 0x24400287b910ae 0xbc00c8011063e 0x542002c00b06ea 0x7fc12182b30682) (w 0x18a005cddf087e 0x26044ea811d0232 0x3832008c0051152 0x13444174019800a))) (q (q (w 0xbe0028c74803f 0x2752018c61505f5 0xe600289dd1786 0x26a021c00519e1) (w 0x147a040498002 0xa040e28c548097 0x12a03ec8410bfe 0x46421940918c2a)) (q (w 0x10428c83e68143 0x2e0058e008173 0x3de559827507ed 0x14ba082c6691d41) (w 0x2bc68f87870f82 0x3872057cc490922 0x14ca0a8c0050216 0x197439a4163882a)))) (q (q (q (w 0x12ac2658d2b163e 0x1ca458c8a551542 0x2ec442b885102fe 0x5a624485510dd2) (w 0x2e940bac6db00f5 0x144d1855102ff 0x62c2c0805a8317 0x62e00289c713ba)) (q (w 0x27820c8c2df1135 0x144e74197800a 0x70e00289568347 0x27ba0e2c0051345) (w 0x144ef41cb800a 0x7ae00289b083cf 0x27720fcc0051325 0x143884201800a))) (q (q (w 0x8a600289d8842f 0x2752116c00512d9 0x144544243800a 0x98600289c684bf) (w 0x23ba134c005127d 0x1444b4271800a 0x9fe0028a1a84eb 0x330a15ec0050f61)) (q (w 0x1470e42c1800a 0xb260028300858f 0x38e216cc0051d21 0x144f142f5800a) (w 0x4ae002812a85f7 0x3a8a17ec0051d7d 0x1466c42ff800a 0xc1e0028ed88603))))) (q (q (q (q (w 0x36d2190c0051e45 0x147b3432f800a 0xce60028f68866f 0x3daa1a0c0051f01) (w 0x141074351800a 0xb0e00282c2841f 0x2521bac00519d9 0x1407e4095800a)) (q (w 0xcce002833281fb 0xb9a09ec0050279 0x143c042e7800a 0xe16002879c8707) (w 0x1f121c5c0051c1d 0x1422e4399800a 0xd6e002835a8737 0xb3a002c0051a51))) (q (q (w 0x8021d3c0ef05e6 0xe9a1d5c95905ca 0x74e6fd841703a6 0x3ac62382d51505) (w 0x3c021e4cf010732 0xf2e623839903ae 0x2a0c12b8b890335 0x251c0208f010337)) (q (w 0xb541e583c90c52 0x1a1e4cc470732 0x7841d343cb8a72 0xb941e441e19bba) (w 0x95e0208256874f 0x66e0eb80410335 0x66a1e4c69b15b5 0x1fe020851900fe)))) (q (q (q (w 0x8b20cdc80d04bd 0x215403d43d593ce 0xfc6713824287b3 0x8021f9c9690485) (w 0x390c10043f79e1a 0x100e61681c487f3 0x8b21d1c5a10745 0x73c114406d80da)) (q (w 0x1036538825e839f 0x11aa0a8c15103cd 0x143c587441386fe 0x106e34c85c6882b) (w 0x7aa16bc2d7115d 0x3c74121442598ae 0x9e0138106884f 0xff2083c2ef0789))) (q (q (w 0x8c03743c58a32 0xafe24582be80df 0x79a0cec50b0339 0x29b412f4105820a) (w 0x10be5fa81c487fb 0x40a21fcf550451 0x53c65a41038a26 0xe8624583a0829f)) (q (w 0x1c9a204c5410811 0xb6c2da445d9dc6 0xe001800e85b7 0x1132007c2f90041) (w 0x163405640218922 0x11362d18006815b 0x1a235c55f000d 0x158c00344718ac2))))))) (q (q (q (q (q (q (w 0x11de2cc800688e7 0x1a23cc59b000d 0x1694003447b8b3a 0x12562b28006890f) (w 0x1a093c127000d 0x148409640078252 0x4b629086de8253 0x42a258c5210b55)) (q (w 0xa1400144b3854e 0x862c680208007 0x3c62265c4171bf5 0x134e28c810308d6) (w 0x13660c384730ba5 0x9761ff825d106d 0x1a6a046c1d70119 0x6c435880c9101e))) (q (q (w 0x98c13d81d10472 0x30fc1ed80410906 0x7461418aea8363 0x3bc4fb81fb1085) (w 0x8b416e826883f7 0x3614223423993d6 0x2644a842dd8916 0x18c29a43db8c2a)) (q (w 0x9d456b894689c3 0x70c2d686c509e6 0x90c329822889cf 0xc9c147870889f7) (w 0x14b2280c7c30fb6 0x14063e185010822 0x4603d828f0021 0x1c22282c61904d1)))) (q (q (q (w 0x38dc2108209092e 0xa0c3d587c3061e 0x14264308b6a8a0f 0x982283c3590a0e) (w 0x2eea286c07b0a12 0xc3c71b863b0a4a 0xa0c283850d0f56 0x177c130825f0386)) (q (w 0x1ec1ac865b0cb2 0xea41e187468a0f 0x46c38484990a3e 0xc4431f82070412) (w 0x118c21b85df061e 0x14d21d4c6590cb6 0xa3c031864d061a 0x177c1d486bd0522))) (q (q (w 0x20943e187ab0cb6 0x354c08c8f448787 0x7e224cc7c30f56 0x12641e185119dea) (w 0xf0e431825f06b2 0x22e31d808b0ded 0x10cc04583c30e05 0x196412f87ab0932)) (q (w 0x147a1e1c3590cb6 0xf0c28445158236 0x98418e86f50a0e 0x1b5c03d813704e2) (w 0x46c08c81e28787 0x1a2c34686390a62 0x82424b818083c7 0xc5a0c0c64d0a5a))))) (q (q (q (q (w 0x70a24bc6bd0a56 0x44187831f02ba 0x125c1f5852f045a 0x20940f181810c7e) (w 0x14ec28687ab0f86 0x1ec1ac83c30df2 0x194436b8271026e 0x19642ef826104be)) (q (w 0xf0e12183210cb6 0xc0c29780111775 0xd643d584970f86 0x18a008c2610b02) (w 0x149c18b8291051e 0x18fc24b8d530022 0x90c32d85df04be 0x1eac1ac82610b02))) (q (q (w 0xea428840118f86 0x50418683090a0e 0x19340c082090a86 0x97c38188630022) (w 0x90c32d86590bbe 0xd6418182610b02 0x1bc441287c30f56 0xc5a008c3c30642)) (q (w 0x147c08d85350d7a 0x18e40f18543086e 0x1604345868d0c76 0x97c00887c30f56) (w 0x984121865b0cb2 0xfb428a401186b2 0x14220a0c30f062e 0x9a2008c2610022)))) (q (q (q (w 0x70c09582e315b6 0x6061a2815c8257 0x44184c6d700f5 0x68a008c321038a) (w 0xe64405430d8c2e 0x4da1d4c1c3045a 0x2f12008c3210022 0x18b413443c3827a)) (q (w 0x14f4280886087db 0x97c1388137119e 0x90c2ef86bd04c2 0xda43bc852c892f) (w 0x1dbc5dd87ff06ce 0xd9e09b848b0a7a 0x177c130825f000a 0x196c1908011092e))) (q (q (w 0xfaa1b4c2430cb2 0x141e2ef822d0276 0x9a4284c62d03f1 0x144659a82688a1b) (w 0x9a43168cf703f1 0x18ec1b34515966a 0x196c2ef826104be 0x326c22785f886cf)) (q (w 0x2eec4138a63144a 0x122476a876f1a4e 0x98412f81eb03ce 0x196428a849b0bbe) (w 0x113e1b385070cb6 0x17e428f815f062d 0x1efc64d8431086e 0x1dbc69387ad14c6)))))) (q (q (q (q (q (w 0x14540f581e70912 0xd9c227868b0d1a 0x19642ef826104be 0x57e283849b0cb6) (w 0x8721b3ca4703d5 0x9741ff80ef17ca 0x4a10ec2ef106e 0x872218c487089a)) (q (w 0x1844079421d8606 0xddc07a81591ca6 0x3ce6f88ad303ae 0x57c0e18367043a) (w 0xc0c2ef83690a0e 0xc8427d8011092e 0x9c412186590cb6 0x18f40fc40118642))) (q (q (w 0x12a0afc26109da 0x18640d1421d8cd2 0x724554851e84e3 0xc221b3c6ff0d1a) (w 0x1bf2008c3210022 0xda635e85811602 0x2ea226c4750b71 0x9240534007800e)) (q (w 0x53464c819c814f 0x15a464784830972 0x142c19084fb0e16 0x7aa124c0110ca2) (w 0x12441cf8a0b0d22 0xea40e883bd0f22 0x8b40e1839917ce 0x2f4069807b063a)))) (q (q (q (w 0xef636b85690972 0x323c2b4850f096a 0xc841ba84fb026e 0x92612480110ca2) (w 0x10cc382858f09b5 0x46c08c863b040e 0x2e3a103c311061e 0x6dc05b82b10682)) (q (w 0x30aa0dbc1c504f6 0x1ec18f822d06ea 0xac613481c50916 0x81e3d68863040d) (w 0x1dbc431863b1411 0x46c06b8432889f 0x113c18b830f026a 0x1ebc32d865904be))) (q (q (w 0x122c3b788630d7e 0x90c1ba813706ca 0x1ec12481c5045a 0x80206bc321027a) (w 0x35e06b80010dae 0xc8201ac47d0069 0x119c1f341358ad2 0x4d40084249880a)) (q (w 0x18b426e826887cf 0xdfc0fc823d0b92 0x4c34d8f50880b 0x10162b6870b080a) (w 0x113e06b8dfb0021 0x2eec233c3590611 0x1dbc3ff852d0c72 0x1d4406184ae892f))))) (q (q (q (q (w 0x12241918463004e 0xc4c04580a08647 0x200c39487af0646 0x1c1431d81e30ffe) (w 0xa0c148828f10c2 0x1b5c03d83590a02 0x196432d858d092e 0x97c190837508e2)) (q (w 0x122429d80110486 0xf9c0e2844f03d6 0x28609f807a8117 0x2eca0f1c201174a) (w 0x1b5c03d83590a02 0x14ec23881e28627 0x1c1433e86ac83c7 0x1ec1ac850110c2))) (q (q (w 0x8541ba86590dae 0x97c32883210ada 0x12242e185c50a76 0x15f40f181c503d6) (w 0x78e12180110116 0x68c2f286590625 0x9dc359867d0d36 0x122c190856d042a)) (q (w 0x78c23b84170b42 0x90c12f8651038a 0x170c2e2857d0a76 0x4409a80110116) (w 0x1f0c15f85008117 0x122c1ac870510c2 0x11f434c86ac826b 0x443858b5883c7)))) (q (q (q (w 0x5b459c42778ca2 0x2ce20b5c5d702d6 0x4c0b5817902ee 0x78c06b827704f2) (w 0x1944008870b0116 0x1944008870b0d6e 0x17fc31682bc82d7 0xb3c179850c82db)) (q (w 0x5b624181f902da 0xbcc5f9815915b5 0x120c0fc816d07da 0x1c2c0f180d702d6) (w 0x7d20acc6510022 0x31a413482bd05e6 0x8cc03d81c306ea 0x5641a382370692))) (q (q (w 0x1c2c37c80d70bfe 0x4ec04586510022 0x13dc11e82208277 0x19643b7820682b3) (w 0xd34141821506ea 0x1fec06980d10386 0xd64121831d04be 0x5640f5849100f6)) (q (w 0x22c38586f90dae 0x4ec0e2813701ae 0x35e19080110ca2 0x2bd40ce84831931) (w 0x21cc25a814d0d9e 0x4ee38586f909ee 0x9a40fc8279016d 0x194438586190c2e))))))))) (q (q (q (q (q (q (q (q (w 0x35c00883210346 0x53624186ac816f 0x1c2c05b86a30096 0x68c32880110642) (w 0x146402540b781ae 0xd423e870b0ba2 0x1944190870b016e 0x35c0d1808b0022)) (q (w 0x22e2c68134806b 0x1f3201ac03509f5 0x197429b8bbd15da 0x2de24884e90816) (w 0x35e0888a770ba9 0x20b5c503162d 0x105c12d416d80b6 0x307c0e086fc82ef))) (q (q (w 0x5ac3b341c1965a 0x16340f5850302d7 0x105c0b541e38afa 0x144c25a416b8a06) (w 0x81e04c819683eb 0x1822110c54100b5 0x1b6c121423d87c2 0x9de2a387f684b7)) (q (w 0x25d2189c209062d 0x1412188ceed0622 0x19dc385848309ba 0x77218bc04b0ada) (w 0xac20eec097060e 0x19dc38586af04f6 0x1a6c0aa80cc8563 0xe6466b82b10cfa)))) (q (q (q (w 0x1ec01a825f0526 0x1d243c8876f104e 0x122c09e863706ea 0x19f45eb42b1838a) (w 0x120c21186ad03d6 0x6dc134862d03f2 0x1f9415881c30692 0xdd43b7874910c6)) (q (w 0x19dc29d870b0c6e 0x15a40e2848b0ada 0x4f418b81a308e2 0x1b5c03d822d06ca) (w 0xac62418508836f 0x101412f808b03d5 0x1c2c356867d0d32 0x15a40e284710a76))) (q (q (w 0x68c2b68677042a 0x6dc36b807b062e 0x12a2045c63706ea 0x138c33e85f30fca) (w 0x9ec0f586af0b1a 0x7e41a08269080a 0x22c241847d0562 0x14ec385803504be)) (q (w 0x714245856d0cee 0xc5c0d184710ad2 0xdd40db86d700f6 0x2094637408b8c6e) (w 0x1c1409a8861040a 0x3064025413586b2 0x32ac2be8c18836f 0xac6045870b0096))))) (q (q (q (q (w 0xc5e11683c300f5 0x97c32380450c91 0x14ba022c637006a 0x312185c6bd0616) (w 0x54411c4321810a 0xd1e16f843a8647 0x2ea1e1c3451af1 0x12f41dc82af0366)) (q (w 0x345f88571022a 0x1eac03d82ad063a 0x8b41c58b1f10c2 0xacc25980d3068e) (w 0xb541e182391002 0xe2c16f86c887c3 0x8e4259834687cf 0xf8606c83e0880b))) (q (q (w 0xf841aa87d9026d 0x101411681eb00f6 0xacc40083c302a2 0x1f620a8c2d50472) (w 0x200416342b388ce 0xace26081370566 0xab411b856f10a5 0x7ac06982d5055e)) (q (w 0x15bc25f42ad8566 0x5742898237001a 0x54415681e901a6 0x5540948136855b) (w 0x1d6405180bb01be 0xbac25e87a70772 0xad414981e50366 0x340c082ad01b2)))) (q (q (q (w 0x7a411b856f0696 0x28e069815102ba 0x28c02cc059059d 0x3640f4815d046e) (w 0x28e0a882d5055a 0x37e0a8800d02b9 0x28a094c3bb0c09 0x15c4069812919e6)) (q (w 0x7c40dd40a381be 0x39c05d81490212 0x28c0d984bd0772 0xb540f480d302ba) (w 0x37c2b8880102a2 0x2ee1ac87d88147 0x3341e083f50619 0x13240fc8b631aa6))) (q (q (w 0x4f403d84910b0e 0x1b5c09b82e71dea 0x1e8458c87c3104a 0xe2c592886310c2) (w 0x97c0518e0103d6 0x90c1ba8035045a 0x68404f40cd84c2 0xd46ef83a50bfa)) (q (w 0x20742b7834906ea 0x125411682b710c6 0x4f206fc261019a 0x37c0f587dd0dae) (w 0xd7c1ba80cd092a 0x3363698801045a 0x2ec06c8ad300b1 0x1ec066830d026e)))))) (q (q (q (q (q (w 0x7ac09481f9058e 0x5744298237001a 0x7a4069818105de 0x9c202cc801019a) (w 0x2ee13485090eea 0x3342b7834902b9 0x34c094405980b2 0x37e314898a819b)) (q (w 0x39e53c8dab1351 0x42602c81ff19e5 0x233c72d88b712fd 0x25d2094c58d1b56) (w 0x26b44d781498cf2 0x18a473f41298252 0x60653380e702a3 0x6864bc8cf91721))) (q (q (w 0x6ce30a8b9b1e5d 0x6ee41f8a5501cd 0x39c09b41f18d8a 0x15a428584b8855b) (w 0x1bf42c089a88567 0x3bd408442e78816 0xd2636b8e5e85d7 0x110a0f8c06103e1)) (q (w 0xd240f88f05147e 0x15bc0da84bb076e 0x7fc04f82eb092a 0x34c0ae85130566) (w 0x42608480590146 0x1b1441f8a550559 0xab61ac897e83ff 0x200416380a303fd)))) (q (q (q (w 0x15c406680591c02 0x4241a28e5f001a 0xace1ac897883ff 0x160465188cf12e9) (w 0x4dc0dd83530566 0x2c4452a82ef068a 0xb1c0ff86c5107e 0x15c40668e011002)) (q (w 0x28c02c8109001a 0x1664c88d0e801b 0x3e9a047cd07011d 0xa8c3c886af14aa) (w 0x1154647831d17aa 0x1c2c1cc80bd01a2 0x28e36b800d170a 0x143c2b4808f0972))) (q (q (w 0x1b5c5c281370da6 0xd4436b8e5f001a 0x214c0518c9e8213 0xd44084800d0ad2) (w 0xf1c658845a8147 0x8140be80630d16 0x90408c87370412 0x2d8c71b830f0712)) (q (w 0x1e843d5873101b6 0x218443288691f36 0x16b46d5858d10c6 0xdd41de4109863e) (w 0x32dc0688455191e 0x1ec08481eb10a6 0x8b40fc81c30486 0x2e1472f80a304be))))) (q (q (q (q (w 0x1b4c38586d7026e 0x341cc856906a2 0x31e407f40a38a1e 0x2acc36284b9017a) (w 0x4dc09488630f2a 0x15a416086d7170a 0x1b4c287800d0732 0x64c30981fc81ff)) (q (w 0x97c3138a2f048e 0x366443085e9104a 0x1e8442f80db0486 0x2c46cc8a4310c6) (w 0x8a417f83990486 0x70c116828103d6 0x81c369800d01fe 0x246c0cf40db8146))) (q (q (w 0x1fec22f86b30192 0x2f541178237076e 0x115464781f5069a 0x120c2ed8187030a) (w 0x36c38586d702b6 0x15a4006850f0146 0xddc350860a8147 0x3240cb81db01f2)) (q (w 0xedc68080a30dae 0xd442b4850b096a 0xbcc12b40db8da6 0x252c2c68ee681f3) (w 0x3bcc294831081ff 0x25d466d831f06b2 0x54438041098b1a 0x1b5c36980ff0212)))) (q (q (q (w 0x20fc52a88410f56 0x52a08cc00d0d8a 0x7ac03d83750506 0x177c0e841298386) (w 0x464275898f12e2 0x1154647831d017a 0x1b4c64f87fb01a2 0x4dc248800d0dae)) (q (w 0x341d38de501b6 0x1b4c36b81370252 0x11a40a64119801a 0x61c0c284550962) (w 0x15a40ad84830bb6 0x46409b850f0e16 0x5641f2411981b6 0x12d44fb8097073e))) (q (q (w 0x28c06d84f70ad2 0x34422a40978232 0x15a41bf837d0276 0x36c08c809710e6) (w 0x95411640978146 0x2c7c4b240a38752 0x4a41d3818081a3 0x1b5c04b82c7001a)) (q (w 0x15fa06dc6d3026e 0x160406f41198822 0x304c3aa82728277 0x38dc77782a31aba) (w 0x25740f28047063e 0x13cc19b8cf3128e 0x1eac39886c507b2 0x21a43ca87a11566))))))) (q (q (q (q (q (q (w 0x397c463886310c2 0xe9c09d80df170a 0x299c59a80308297 0x251c4b88c9116d6) (w 0xe9c06f80db0c52 0x25c36b81370296 0x45a018c49b001a 0x1cc4052832106ae)) (q (w 0x21a47cd87a10932 0x8b4051886310c2 0xd640e1831f118e 0xc32051c58100f6) (w 0x1ec0d480a5966a 0x130404b82610146 0x45e0fc849b001a 0xe6417180a504d1))) (q (q (w 0xc40fc81c3022e 0x1b5c06d800d026e 0x1ce2ee80728063 0x2600483970d55) (w 0x1f0c68681190d55 0x36e5ae8f5c814b 0x34340048073016d 0x25d4702849115da)) (q (w 0x1bec3e188cf003a 0xb9c52582b304a2 0x2c4409b80ff01ce 0x210441f8ac314aa) (w 0xc41f480610d8a 0x3404b83a70dae 0x18546cf895080e7 0x15f42c080da81ff)))) (q (q (q (w 0x19f456b869c81b7 0x4dc06d86fd119e 0x25c01886d700e6 0x185404c897a81b7) (w 0x148c65d8218822f 0x8fc6ae874d0efa 0xa8c187818f023a 0xc7c59d8e371dde)) (q (w 0x292c08b828306b2 0x21a43ca87ab0e62 0x126c06d886310c2 0x1cc09b83db074e) (w 0x1ce00680310dae 0x1b5c09b86d30251 0x28a06dc00d00e6 0x213413486690732))) (q (q (w 0x160438088630f2a 0xd6406d84c1026e 0x1cc0e1807b04c2 0xc404b800d0936) (w 0x9e421e400d8dae 0x1ce07c83508063 0xfea04bc285034d 0x1a4a051c67d0782)) (q (w 0xecc644401f803e 0x2b6c4b540db8916 0x26846d882890233 0x4764bf89af001a) (w 0x4a616a807f039d 0x47441f867d1791 0x177c02181291b72 0x274c4d089af12fe))))) (q (q (q (q (w 0x188c36b8351001a 0x1dbc07c813c823b 0x2e44313886304d2 0xdd40f5807b0912) (w 0x47411481c50162 0x65c36b8351001a 0x1fa420b87d28163 0x81c058411d87ba)) (q (w 0x5146dc40b186a2 0x2c636980b08253 0x15e1c680570711 0x26ac74a8f830dfd) (w 0x26bc2498db8828b 0xdbc265414d9342 0xb7c47541519bba 0x336c4b089750916))) (q (q (w 0x6f41e08087132e 0x218a0acc60b0c12 0x56433e86ff01ee 0x163444d40f780d2) (w 0x259c4d5897b05be 0x1b5c72f80f70c2a 0x3de0068069026e 0x42652a810900b1)) (q (w 0x1ad433a81ef1b1d 0x5666b9860b0d5a 0x61479d856d01ad 0x1b1426f804105f2) (w 0x19f437f88631566 0x1c2c331801302b2 0x29ba06bc41b0906 0xaac08084070036)))) (q (q (q (w 0x1bcc35b82311e6e 0x6142ed856d0dea 0x218c55986c509be 0x35c11a867d0dfe) (w 0x1c2c3318013001a 0x293200dc41b0906 0x61461f8111179e 0xb5411c85190082)) (q (w 0x106c33180130036 0x115200dc4830e16 0x1c2c33e86ad1dfe 0x18540a240d78906) (w 0x30fc03680e28203 0x4043b782df1076 0x1bfc431842f0916 0x2df409b800d01ae))) (q (q (w 0x3dc36b8e5f0036 0x397c00d84430162 0x6e07b80b10dae 0x101c1eb8a6f0bb5) (w 0x137c0208c3f030a 0x42446340d78906 0x210441f87ab14aa 0x1ab433a83be81c7)) (q (w 0x30fc34d840707ae 0x1c2c26f80d70082 0x38c09b40d78906 0xe6400680d70d8a) (w 0x1b5c07b80b10036 0x4262ef899e81ef 0x38c2128db90fba 0x397c5c280f7026e)))))) (q (q (q (q (q (w 0x3400d83990dae 0x3de080842e81c7 0x26ac245835f00f9 0x163c448899712c2) (w 0x295454380590b1a 0x1ff203ec399107e 0x3de21780f71b72 0x38c07b807d026d)) (q (w 0x1b4c006801b0732 0xdac2ef87148037 0x38e443817680fb 0x1f6c15d85290625) (w 0x25cc346828909f2 0x1f6a07bc7ab133e 0x3de07b848b1efe 0x7407b86bb00f9))) (q (q (w 0x282c7ca88c71552 0x17fc420883f14aa 0x2aac071407d85be 0x1f43628cf309be) (w 0x108c21d86a505be 0x47203ec137001a 0x24c44c287d30572 0x25f2071c62b0c52)) (q (w 0x3de2ef85ed084e 0x397c00d807d0161 0x3c3c765407d8dae 0x29547258f950916) (w 0x40672f8841107e 0x137c633811712e1 0x10bc2d386c50916 0x6c00681370202)))) (q (q (q (w 0x1f45be86d71cbe 0x6e03e8f7d05be 0x6a03ec36b0e29 0x46c176401b8da6) (w 0x191421085350a92 0x1a2c3468141040a 0x97c2c68317057e 0x4dc244813d00f6)) (q (w 0x1afc3c387af0f82 0x4a080c13d0912 0x9a455588870746 0x7ac21181f90c5a) (w 0x71405886d70202 0xdd412182ff001a 0x15f465641018036 0x1c2c24483170096))) (q (q (w 0x218415841118116 0x4440f5813706b6 0x1436b807b027a 0x2c41ba81010346) (w 0x90c116800d038a 0x1a200dc6d30036 0x18ac362893101ae 0x265c6d588631566)) (q (w 0x1a24052831a81af 0xa1c420883f14aa 0x21e46d8858d1b72 0x177c1b0848b1266) (w 0x2b92052c2d90c56 0x106c28c82c505a2 0xf0467982cd0906 0x1f6404382d501b2))))) (q (q (q (q (w 0x2ab421284e50252 0x21e00681371736 0x2e6c0438359189d 0x21e058801b0dae) (w 0x25cc1ac83a701ad 0x91439b40d7801a 0x2e445548e370203 0x21843d68eef0712)) (q (w 0xc7c63e876f0f6e 0x252c66d8eed12ea 0xb4a088c48b0252 0x25d42c68a3301b2) (w 0xe9c088835306b2 0x251208bc5ad03ae 0x311c0888359014a 0x1b5c2d680d7022e))) (q (q (w 0x2c400d8087026e 0xdfc59a8cf2810f 0x236a043c01b010e 0x41c79a40a589ca) (w 0x7ea088c44301af 0x2c208bc83705de 0x446043801b0222 0x3d2c4208c7d0d39)) (q (w 0x132a08dc48b16fa 0x5164d581419452 0x3cd408d84e50c2a 0x4445fa8443197e) (w 0x21c00d80b1001a 0x45a043c6d7026e 0x1b4c04341118a06 0x45e1228eee810f)))) (q (q (q (w 0x25ec4a887150dfe 0x3b942fe411b9cee 0x56640d8a5d0fb6 0x205a0adc5df18d1) (w 0x7e402284830cfa 0x1f6c316828f0522 0x5de134848b104a 0x218460d8c0b0e09)) (q (w 0x115409781770fe6 0x7141ac82430e16 0x16345cd8375001a 0x4bc24086f8825f) (w 0x90c045870b03d6 0x2e6c36b813700f6 0x21c058801b0386 0x4bc1bf8508825f))) (q (q (w 0x6c0e18b9b04d2 0x28c134412f810e 0x177c0ad8ed51776 0x7ac2c6828306b2) (w 0x340e2848b0036 0x56c28840a3810e 0x4dc245812f0146 0x90c00681c50036)) (q (w 0x28e04386d700f6 0xa4443088250089 0x2eec3828549051e 0xd6401a825f026a) (w 0x11624582430bca 0x15f42c681b703d5 0x68c0028137008a 0x1c2c36b807b0146)))))))) (q (q (q (q (q (q (w 0x2c4045800d038a 0x1ab2051c0870486 0x6140c3869b08aa 0x138c0fc84830bb6) (w 0x137c0e2870b03d6 0x70c0ad8268825f 0x1ec0978111166a 0x6c09b848b0dae)) (q (w 0x90c045800d038a 0x22e05180870162 0x15f42c68dfb03d5 0x4dc36b807b008a) (w 0x6c04581a3000a 0x1b4c0068087038a 0x11604c8ea08037 0x522043ce110b9d))) (q (q (w 0x6846ea808716ce 0xb7c07c8452810f 0x2acc3628db30086 0x21e030808710c6) (w 0x22e21f83dd0869 0x1b146d98cf7039d 0x1c042be808a8147 0x13bc051883f14aa)) (q (w 0x100c04389c5055a 0x3400d86d70c46 0xbfc37f4087832e 0x1b4c04382c28117) (w 0x28e0cd8890810f 0x326a058c40d10f9 0xec4056411199aa 0x79c0f58021079e)))) (q (q (q (w 0x2b613081c50a7a 0x4be36284df01d1 0xf4209ac2d51f0d 0xeb4208873f0c52) (w 0x210442487db0066 0x1b120a4c48b0bbe 0x226416f8149008a 0x1162ff89a91336)) (q (w 0x37c49b81d71bfd 0x2cd449b41498c56 0x524022896482b7 0x1a3426884f90f9e) (w 0x26a42c8858f0cfa 0x4ba022c5810b1a 0xb7c37f88631566 0x18ac0ad412f86be))) (q (q (w 0x5de36b897882b7 0x114097815b12c9 0x344e1857d010e 0x160400d858d1352) (w 0x4dc2c08f5d026e 0x233c0bb40458036 0x4be00d883f14aa 0x18ac0e58135126d)) (q (w 0x52400d800d025e 0x4d604c81e6825f 0x2acc31486c5130a 0x52616f8b1f10c6) (w 0x233c00686d712e5 0x25920bbc83f14aa 0x1bf458f867d025e 0x4be00d883f14aa))))) (q (q (q (q (w 0x14f42778d3d0899 0x212440a884114ba 0x60409789c08303 0x1a2c3ef8177057e) (w 0x21c3528bfb0652 0x197437e88410f86 0x4be00d883f14aa 0x122c29e86150dc5)) (q (w 0x34097899f1386 0x7402280870d4a 0x20fc52a81370036 0x52432a895e825f) (w 0x5de3158bf51262 0xb7c0e5809901bd 0xb2c13389a88303 0x75c0ad82f3059e))) (q (q (w 0x24dc0c08965020a 0x3409b862b1eba 0xc9a0adc12f0036 0x6063e184ab02c2) (w 0x1d8c40988110e52 0x1a2c1c0831b0b76 0x1bf4380801d119e 0x1f8a0c7c53d0916)) (q (w 0x103c23a80c30eae 0x2a629685b90152 0x1f0c40a84ab01b6 0x219c1d087290ede) (w 0xb940c7886310c2 0x14f42778ce30c52 0x122c35285df02b6 0x21c022813702ee)))) (q (q (q (w 0x56e097801b001a 0x272c16a8f8707e5 0x270c16c861519c6 0x6c006817702b6) (w 0xc22022c12f008a 0x2cd4286412f919e 0xbc20bbc63d02b7 0xd9c07088630f42)) (q (w 0x97c10883330eb6 0x3862478489091a 0x295450585c10115 0x3840d285fd1032) (w 0x16242c5863d0672 0x7ac24786bd04c2 0x8b417f81c50912 0x10cc0d2864e81c3))) (q (q (w 0x7e419c88f30bfa 0x1cc4088821f0c7a 0x20743948795102a 0x1c04431886710d2) (w 0x97c17f839901c2 0x12240f586bd04c2 0x79a070c1c3038a 0x160c0b0411182be)) (q (w 0x20542558765064e 0x219c394872b0f86 0x1c041f5886310c2 0x160412f82ff045a) (w 0x12aa0afc53d0916 0x20546308d3d0152 0xe84394876f0f86 0x4bc431886110ce)))))) (q (w 0x160404386a50526 0x340e2853d0916 0x2b2054c01b04c2 0x72437e865d0d16) (w 0x56c2610b02 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15704498285),(1,93090387505635191219912739),(2,128658296471663),(3,7158178962800133701722),(4,57491017589530227767362684238569095214),(5,118211795656873),(6,2072789),(7,557138005263550230214252765273),(8,128657893818477),(9,13825851550),(10,7140250009032021575736528674111565),(11,7748821340807674839994561112293380),(12,16913399932),(13,2072801),(14,25636331551),(15,33854018603831621241389086),(16,12654880815764155850837),(18,1387141674337476613),(19,3136257265096450080786),(20,14943574136288721600516),(21,277323052425806766473933455364),(22,231455318540343),(23,16912810108),(24,633898146676405580821526077609),(25,1787965339641208836),(26,15704457325),(27,8855401042257195696217),(28,9298212921440498843690),(29,1085494518219333783),(30,12544348968460132958285),(31,4612127421773908451378),(33,1966248),(34,16980459641),(35,1387175209240772653),(36,14020579461489446854747),(37,13422755943),(41,1842014031989407748),(42,1067474619869798548),(43,792373507637284014229966618656),(44,14094276342701993189428),(45,1925210),(46,210013902397502),(47,15385147557460872699908),(48,123159664599129),(49,264946674236677399775751061508),(50,972894623742074901),(51,13691617436),(52,963886881912594521),(53,8376934776210613824380403431227396),(54,963886880704372790),(55,25692477869176789232009237),(56,63477005698197458394547529224875638788),(57,131956898980009),(59,1711436583984865309),(60,4612172457220762148926),(61,12483231802),(62,63476924623037474046548225030481133598),(63,8523409182483239329961),(64,37783396456961491769663492),(65,959373385405841557),(66,11437260579666835709971),(67,2072816),(69,210018935701614),(70,72846303995931193209331870),(71,70730056464617319275331634),(72,1638503),(73,9298122882431689613332),(74,64685353606591126132179000),(75,1787965339506991108),(76,15503909065),(77,14020534401300226211931),(78,792373507637275007030577659936),(79,117110606307492),(80,8053801018),(81,186931338715141),(82,1035945570160287829),(83,23576378033471526839533598),(84,76471236352470763891810392),(85,229256563482677),(86,7748435130417891261671704497971254),(87,846780609022182933502580416531),(88,100067638444037),(90,990910679572709445),(91,63477573682426502496995715356113305666),(92,69521536626559030136479913),(93,1085485721991839864),(95,1873616206670782517),(97,1243022086335799314),(98,1243039678521843730),(99,106664775925909),(100,117111008805013),(101,873797844385112213),(102,990909029768831157),(104,1720498215172440158),(106,1013428677709832349),(107,72846267147465847790182521),(109,1531273906991308877),(110,127005875314799),(111,123158725075040),(112,2687554254552659239173493194893972677061181523),(113,72846304040971589475311700),(114,562980193548156932),(115,1720498217319882814),(116,1085494518689235159),(120,968380583385489559),(121,72846303995919648337338537),(123,1387237340574285923),(124,1080990917652308137),(125,8892371093803075444872),(126,8486340043500696617042),(127,72846451569880484149141556),(128,4095609572811990114331),(129,7859245331036335579292),(130,8265096208759537999961),(131,8892344063957363237033),(132,128657088340052),(133,1008923428009713833),(136,72846304036466334406221909),(137,563008780850552873),(139,96718530181169819146428463),(140,8855509139096834277430),(141,63477127739311541228952320629134901278),(142,8781690634309157331113),(143,63477654821966019381840253306248921092),(144,6510928334176216541603665642192949),(145,7932973739093930516628),(146,873801142920011931),(147,102815008776282),(148,4464521941238262775864),(149,1071983716987764793),(150,138554170097755),(153,68725785452597),(154,1040454673453621337),(155,2072666),(156,115759111844619221639585845),(157,1008916275814719579),(158,102266796179507),(159,1531994),(160,8892344071655152607401),(162,596756620472121290989979353174),(163,15495828038394059333636),(164,69823731178919504483352631),(165,554657590753839644129845010516),(166,594275904210296399000221999160),(167,1040454673655046345),(168,1013428126209204393),(169,8117526762517664342170),(172,1032474637377094946202615054389),(173,1040449724845842552),(174,117110606323893),(175,55010552452449413645402197),(176,1270046982769172501),(177,57495804275337913534358072170318938138),(179,1720550983542964255),(180,37782510954694210686197820),(181,1040455223410540706),(182,8389501018),(183,1711497059406454844),(184,127005942538403),(186,15771566138),(187,1085494518219202680),(191,1058414639962636380),(192,567647485933818484747315522962445302186014),(193,1297089471455674396),(196,8117540287063193460898),(197,1135036313747751032),(198,15495828038393589571588),(200,544987237864398903),(203,1966310),(204,130869835760325128897200163),(206,1013427027637010588),(209,15436021862),(215,10773132750418941878306),(216,596756922703643765136506069161),(217,900820542936129657),(220,130303403532450),(223,170427993628707),(224,14463967790974861295671),(225,12080578612),(226,14228062292),(227,11437445227251558137903),(228,25636380703),(230,118211795796151),(231,131953610063929),(233,123709488029865),(234,1080987064260730976),(236,71032915225967506482290846),(238,8523409190180022050936),(239,7140210394950764425551133496877122),(240,1004420928229531817),(241,8523409161038466900059),(243,123159665344601),(244,117110270763172),(245,14362280022),(246,1013427027637084332),(248,8265105181868697305144),(251,8892393622248183431344),(252,13422755912),(256,16912449656),(259,16107888841),(262,6369414459848786694579663816376346),(263,1135009368732713052),(265,1697925783156621341),(267,17249042656),(269,8781713157805254959274),(270,8265109719558420103271),(271,96725429042773705840017453),(272,129201005666397),(273,15495828005958063661060),(274,1085494517279678622),(275,1697910392007360543),(276,16107110512),(278,12214796342),(284,12215189561),(285,3320792278522405650501),(286,130857387614415),(289,15704457322),(292,72241804197143180798926984),(294,4612172439626495483952),(300,72846562344937013135106216),(301,12550340714),(302,118209782390959),(303,983045),(304,15033368672),(305,8523368656685273522371),(308,11275272232),(309,1720492717614284886),(310,470967745382299402327263496606319045132292),(311,138551887888505),(312,15436021801),(313,11216124826914795126824),(314,1008923976355487796),(315,4612172461069321281586),(318,97318457409704),(319,959332697837920310),(334,13355929156956256428111),(335,127243427452557489923858453),(338,11363577186163292930067),(339,123709353795753),(342,131953878499391),(347,210013231210551),(350,824250549083619368),(352,16107601972),(353,1966200),(356,7859159752197920850084),(363,1387177408398270484),(364,15704850538),(365,14094708654722727190575),(366,4612127421224354021426),(368,1540340480075300951),(371,1720498217320038491),(378,94907539839257717953232922),(379,573051790804008324367333100633084387377156),(381,16108011640),(382,98964436090941),(383,12214796351),(384,15533122346360974778418),(386,14020534418896506036332),(387,927846539149631608),(388,16979525690),(389,104575551798932478733279283),(390,15436021833),(394,1008923976758190138),(401,8265105215409841971257),(404,1752110268949422126),(406,208915598368813),(407,76170960666759639228448824),(408,1387139475112828948),(409,36270652577777240387076114),(415,210013633912911),(416,116561655300165),(419,109963377582137),(423,138552223965370),(424,1966280),(430,14094708654722727190559),(433,544988887467393079),(436,4058720595963598495770),(437,14094708618988599263279),(438,14094708618988599263263),(441,12819316918),(442,15704457315),(443,13893099706),(444,208922913775675),(445,563016480385065045),(449,15237848374478392541266),(450,1711506404919828540),(453,123159664590943),(455,1441249191564607520),(456,1040449725718405215),(460,12215287865),(461,9298113826854057705525),(462,441404446032191541),(464,14130629348860174704669),(467,12080586809),(468,11364014103501365280788),(469,138550545711161),(471,4612231013362437890104),(474,11953868503918762827842),(479,116561924366530),(482,1013424278858154180),(484,1085494516071604382),(485,999920077112557658),(486,463919145969926223),(487,465523227511554482182720107717173505802270),(490,963880283634606134),(492,1008916280176746554),(495,127008090284230),(497,8892393622248183341226),(499,1008923976489754681),(501,441404446032224311),(502,11275272265),(503,6789212563826609037448),(504,1053958874459881561),(505,128655075131449),(507,1135024768069632089),(508,1135030265761988697),(509,1071983718196240553),(510,1884165),(511,118209782390950),(512,563009333559517239),(513,16107864148),(516,68725987041339),(517,210014103625815),(521,8892371098751414640694),(522,1013427024684040328),(523,123710025162926),(524,8781713157804114108586),(525,132506654990537),(527,132506923622598),(529,127008694264009),(530,14362673238),(532,210564866203708),(534,4612231001816760426552),(536,122609976328282),(537,1747438439814627332),(539,1769956437951479812),(540,544996034561630264),(542,77380144857959665627627696),(545,15436415097),(547,1711436583985127484),(548,7896044199604805771322),(549,11363685274753574543410),(553,16107618358),(558,114852564986300248021753860),(561,1783467236833591300),(565,123709890928730),(567,1805985234970443780),(569,123709890469978),(571,123710025162842),(572,123710025097306),(573,123710024704090),(578,1008921229322191048),(579,122609976205402),(601,117111478722729),(615,14499703851815465615364),(617,4564091870582043226599489543675994),(618,12618644930128348119127),(620,8302034751047790207066),(624,470968576149794289298120272882238476140548),(627,113647808734384704648052788),(636,217708537167902),(642,11275272295),(644,13422755881),(646,13423149176),(650,127008022913144),(655,215509513912350),(667,14094852751771008909343),(674,14315177831297999798312),(686,237712598388891330330898038788),(698,1711436583582212125),(700,13909408043658937589764),(701,4612127416274538373124),(705,12986944727089064615967),(728,12544200349672429731907),(736,51509836397080758508655971241354838034),(769,1135035760232996921),(791,208915598581789),(798,132506655056073),(805,60153611234756722313895573175625154594),(807,1751946989861617668),(810,15503646889),(814,25636356143),(818,14094897792715420532815),(820,1008924527521357993),(823,12987070831177367224400),(825,132507057873052),(836,1860053172396662863),(843,1765621064811290657),(845,132507192058014),(846,126456320434234),(869,563010433809391707),(881,8376912496917237589239450678476830),(886,1071983718397493406),(891,213862461562910),(900,225328059175747842285173432324),(903,1387177408398270500),(906,115456548321307236879417374),(907,208915598770235),(908,56494056020445599944195915579765571588),(910,940872211925049781172272726020),(912,4464535452037144952888),(913,29017724957496355705962526),(914,8518921544236074624317300536606724),(916,3449173),(918,1751948089373245444),(919,37781219511453021240459268),(920,3547457),(923,432388448268328987),(925,37781219511453021240590340),(926,1751961284318208030),(929,116561655308372),(932,227055728476210),(933,115455957953430488042815518),(936,3252501),(942,3252503),(945,3219739),(951,231453774987314),(954,1085494518219448521),(955,25636487215),(958,3186987),(959,3219755),(966,99516809379901),(970,3449141),(973,3547445),(976,3449143),(978,113262516822174),(980,3383611),(981,3416379),(985,208922913775708),(989,589330793994064302261084176552),(990,3383643),(993,3416411),(995,3252549),(997,3187015),(1001,1040455223880638665),(1002,32039412254177979615526942),(1005,229254751731762),(1006,441402797100351538),(1013,2580789),(1016,12618253041643951898694),(1026,56221692196620257058455640),(1031,68010047220550132426768520),(1034,3514721),(1037,3416421),(1038,3449189),(1040,12544200349672563974212),(1041,1878054926387961875),(1042,3416427),(1045,93699720981899754212884535),(1046,11363464596172608782371),(1048,37782916796577929981739082),(1049,113945280370823711748218962),(1051,118210252169397),(1057,122060287959223),(1058,132506923622566),(1063,828761848514101396),(1070,208922041360443),(1078,210013633863759),(1091,132506654728361),(1101,4464535452585155821623),(1107,1711436584387780661),(1119,210013029621815),(1123,210019204644958),(1125,14020579461491594838141),(1127,25636356155),(1131,210022492979294),(1133,126458199482454),(1135,11806479191216354689072),(1139,1004421478052601992),(1149,563009330740633622),(1155,115463853794963155640057911),(1157,1040444776372437175),(1224,100067638239284),(1266,69521204585165703364550825),(1269,100066833408057),(1274,25636298783),(1276,4464548965035251580984),(1277,207266331328604),(1281,12617996333166656790595),(1282,208915598770229),(1283,208915598811189),(1285,3383607),(1295,3481957),(1301,563010433742094389),(1305,4464535452037144838166),(1311,1040449725718405270),(1312,1531273906991308805),(1317,1387210943570026501),(1322,3383679),(1324,1085496718316200105),(1326,3416405),(1327,1085497266528452719),(1328,267424670415232505818739146772),(1330,132506923622439),(1331,210564597612600),(1333,36573400640615597048528916),(1335,121510263562434),(1340,210013231210558),(1350,3416445),(1351,37782916769553033279799316),(1352,1040453574143271062),(1355,208915598639163),(1360,1860035030454779983),(1363,4612095893827939188789),(1364,25636233278),(1365,132506655056079),(1366,116559507824724),(1367,4464508416693807546400),(1369,3449209),(1370,7896044199604805869626),(1374,132506654728355),(1375,8302034753247350751265),(1377,3416373),(1378,25636249679),(1380,1720433887635169342),(1382,12544200351321898524740),(1385,1040432131384615062),(1387,130857387614409),(1388,210013231177790),(1389,130857387352233),(1390,563010433809350718),(1391,3121493),(1393,37782326334113491792052260),(1398,12618072894360322195535),(1410,1715990219712815157),(1416,3383639),(1418,15973802023),(1419,1040455223477985475),(1420,3449175),(1423,25636356151),(1428,208915598639157),(1432,187475122028636),(1434,127008022913193),(1443,15503769711),(1447,208915598762044),(1450,1080966173539803194),(1454,1040453574143418569),(1457,1396146674501828646),(1471,11363464596172608708628),(1472,100616455331999),(1474,102266796671027),(1475,132506654916766),(1477,945892579065248356638372061245),(1478,855784545857093791),(1480,25636487227),(1490,68725785722939),(1491,68726725263419),(1493,29621929599373639917387798),(1495,563010433742258268),(1502,63477574189987661186125746889952919618),(1505,563010433741979690),(1511,122608902586519),(1512,130857387237539),(1513,8523224523902394065032),(1520,1053944575775555645),(1522,122608365813934),(1526,15495828025202067570717),(1528,1414163272303042586),(1529,1040435979876753577),(1530,126458065264724),(1533,210013902397534),(1534,1720433888440623195),(1536,4612231013361833705528),(1537,972891882211803305),(1538,1711436585126076507),(1542,68726859595835),(1547,563009333358198839),(1551,210013230915615),(1552,11437481256048577101871),(1555,1711436584387518493),(1556,963886874597425235),(1564,209465085984824),(1565,25637544127),(1567,1085491218744918185),(1579,117659019452502),(1580,963869282814124084),(1581,98967321780276),(1584,12544222867670566584397),(1586,106663500832919),(1591,13355938164705535516714),(1599,481941791286378546),(1603,1711436584387567645),(1610,210012828524603),(1615,109963243364404),(1623,118210252177591),(1630,122060220833975),(1631,126455917781044),(1632,37783396411924394239557688),(1638,12617996333166656921670),(1645,128657222557782),(1647,1711436585126027349),(1650,963862687354896441),(1651,1720433888440623191),(1657,13423149177),(1659,127008023060663),(1663,125736255201669285199405106),(1667,128654940856372),(1668,563009333357953084),(1670,229253677752355),(1674,227056332455986),(1686,196271215050812),(1690,1787975233433673746),(1694,1531277205727518793),(1696,229263006474299),(1697,1040449724912836771),(1701,1396148323836420118),(1702,130857387352239),(1703,130857387614403),(1704,6937272407523680820169070895939602),(1706,29621929590366440528429076),(1713,8892402629995650212009),(1715,208915598319661),(1716,231452701007907),(1718,11363640238757300838436),(1719,1342104577746755623),(1724,117110606332085),(1729,123709890928812),(1730,209463542431794),(1731,210012828524599),(1741,11806479191216153337904),(1743,1085496718316462281),(1744,1135009372893061174),(1746,563016480049528885),(1749,210012828524606),(1751,210013230948383),(1752,4464553466435654320178),(1753,16107765881),(1755,120960776315061),(1756,1693419986183954488),(1757,11363640236558076231700),(1759,123709353722004),(1761,37782916629923850497703956),(1766,37782326334113491792052244),(1770,14094366437786567262314),(1780,231452700983333),(1782,1878069771338784859),(1783,8523364145386782736542),(1786,11806479191216153337888),(1790,4612172441275964235802),(1792,120960709206197),(1794,12618117935304666701894),(1796,138554572243065),(1801,1035951073959657567),(1802,1135030265761988703),(1810,138554573144173),(1812,1711499815500619836),(1814,103366241099924),(1824,918837140468826260),(1826,873803341943267476),(1830,1135024768069632083),(1834,1711496513744511068),(1838,138550948364351),(1839,12483739711),(1841,138553901154425),(1845,9298194964216057405525),(1848,15503597743),(1851,126456320278591),(1854,123709823819957),(1855,109963645616191),(1857,102266662002749),(1861,9298167937128117018710),(1862,138550679928895),(1866,126456051843135),(1867,131953610063935),(1871,1720503712730660958),(1872,1008922878186299481),(1874,1720507014755827806),(1878,138554169589859),(1886,963886875000168532),(1888,562184687527292841289387631046402339225628),(1890,229256563884085),(1895,25502392365),(1903,14020561426196525269084),(1905,208915598680141),(1909,129208119845033),(1911,11806461176817845182512),(1913,1860040527677186101),(1919,1013420429225042077),(1923,14020489368602487259222),(1928,8486457105753718923357),(1930,1711499812279394396),(1932,8302034753247350751389),(1942,72846562218810382696652936),(1946,15436677241),(1947,99517682000020),(1948,1693479915943305304),(1949,8892159405376853581960),(1953,104465887043743),(1964,109963646017594),(1966,126458870571104),(1970,1035951067718426709),(1975,4464553466435654311989),(1977,1080981572541161561),(1980,8634040113372681027673),(1982,126456051998774),(1987,127005942538409),(1993,11438062289678129561622),(1994,210019204644974),(1995,1720475125294022708),(1997,51680737927190),(2003,210022761447606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2474192 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35a43e18d3d04d9 0x2b443188610e52 0x7ac0108ccd015e 0x17fc05481c30a2a) (w 0x14f4245858104be 0x9840e2815f056a 0xcca054c00d0036 0xeb401581950406)) (q (w 0xa7463785830b72 0x209440a8c610952 0x219c1d080b30e52 0x185c1b4886310c2) (w 0x68c0028bfd18fe 0x122c2c0824304be 0x4435280a90a7a 0x4dc1218375010e))) (q (q (w 0x114130800d038a 0xfac18440118036 0x7142458581045a 0xae00d8261001a) (w 0x19a41348cf704e1 0x13b40fc801b0056 0xdd409b801103ce 0x340228261038a)) (q (w 0x31647cb400d8036 0xadc4af4011929e 0x16040c8401b9336 0xae4cd895f12e6) (w 0x1162458a5d0301 0x3200ac54f0029 0x16c4019400d8da6 0x89c37140878d7a)))) (q (q (q (w 0x34424586150a7a 0x1b1441f8a550036 0x21b41ca87d48037 0x54254852d0cba) (w 0x1f0c52a86e3102a 0x20fc424822714ba 0x562c0848b1082 0x58a054c623039d)) (q (w 0x21c3b287d702c2 0x36c3e187db0512 0x12a41d684ab1482 0x36ea043c48b14ba) (w 0x34342f0806f80de 0x2b0c52e80db008e 0x11e35d86c51082 0x252a056c48b1851))) (q (q (w 0x7a057c9490912 0x28cc128845702ca 0x26840a681290e42 0xd42059c9af0b1a) (w 0x307c03540db8846 0x112035c48914aa 0x14f460f81c10ec6 0x20fc52a88410b02)) (q (w 0x142c203404589de 0x4de3448016825f 0xcba0a6c0011409 0x9a0afc9a5066a) (w 0x1b6c01a41618ab6 0x596006826e82c7 0x251c0c0c4770fa5 0x2564000862919be))))) (q (q (q (q (w 0x17c02d418f801a 0x340af41919082 0x64e2a38da482bf 0x1a2429b8ecf002d) (w 0x20fc5468a551622 0x25644a9887d1082 0x1fc1cc4017801a 0x18a416a8929128e)) (q (w 0x5a0cdc6c50c56 0x2a340c7894b015e 0x251a00bc19b1082 0x1394278894b0c7a) (w 0xba00bc017015f 0xbcc03f402f801a 0x347b7896f031f 0x34017826f033f))) (q (q (w 0x3400b89b31d5a 0x419a8c008343 0x6860d08017034f 0x9ba0d4c47709ad) (w 0x6840d3800d0132 0x1d2a0d0c017074e 0xd7416d835f04ee 0x29540c7806d0502)) (q (w 0x281442b88510f42 0x336c32b862b1266 0x16b40348f7907ee 0x6a20d3c00d09ca) (w 0xec14081a984ee 0x24bc59a83df12ba 0xfc400085df0c56 0x13c40d3863d132a)))) (q (q (q (w 0x3400b81a109be 0x5c0c8819a802f 0x2bc006895910fa 0x1a5426a805a815f) (w 0x67c023805a8323 0x5c05783a7005e 0x344d98e4d04de 0x64e0c9805a808f)) (q (w 0x66e21686890e49 0x66c0cfc18d12c1 0x2bc0c980168337 0x2f440b54047808e) (w 0x33cc0b5c6951dd6 0x11e023863d002e 0x129424f8de915c5 0x24c1408335031a))) (q (q (w 0x18ac4998a5900da 0xe9c00b83f71122 0x3402384e5015e 0x5ac315892e8127) (w 0x11c27880930c7a 0x6344af4017802e 0x344d2888d14b2 0x57c3628ab3155a)) (q (w 0x11e00b8949074e 0xd7c2bd84c31a11 0x24c40c7895f066a 0x223408480010c56) (w 0x344cb8069134a 0x257c58a80e48127 0x24c34a8aad14b2 0x5c4a489a5111a)))))) (q (q (q (q (q (w 0x1d0a023c00d008e 0x5e00b80470c7a 0x11e0068ec50401 0x17f415283ad0665) (w 0x20743ca8d691542 0x44c502885710a2 0x6ac24482010a6e 0x11c3f98861001a)) (q (w 0x8b2023c1eb04d2 0x11c0c780938af6 0x7ac244820104be 0x30ec5c64047801a) (w 0x2be0eb83c915b6 0x218428482690126 0x97c023834102b2 0x7ac24481c30402))) (q (q (w 0xdd41218035038a 0x9a2023c00d002e 0x24e16a807f05c6 0x56443080af07d9) (w 0xe6404981f90682 0x70c01a8375008e 0x5c0e281eb0912 0x6442a38020808f)) (q (w 0x714100802180b6 0x34023801703d6 0x17f42538b7e808f 0x1b9c42b881d0f2a) (w 0xd41ba809305fa 0x9a40d581c50402 0x3400b81c3031e 0x111c37188508127)))) (q (q (q (w 0x1634376815505fa 0x1a5402d8d4d0a8e 0x17fc35280930c6e 0x138c0fc84890402) (w 0x5c0e281eb008e 0xdd42bd4047801a 0x24e006820104be 0x24c17f8aa700b5)) (q (w 0x7ac2448047045a 0x5c0e281c30402 0x18f42864047801a 0xd41ba81a88127) (w 0x24c1ef816b0076 0x18f40ad822d0502 0x70c10080470a06 0x5e0068017038a))) (q (q (w 0x347314047997e 0x3400b8e628127 0x5f4398838e815f 0x212c35883350213) (w 0x29bc36284410ba6 0x239c1e984e5077e 0x27944d584070492 0x110c30a8041187e)) (q (w 0x14642418017015e 0x259a057c047074e 0x130449c8145031a 0x17b424f829e8227) (w 0x1b1438782d70bee 0x259c3ca8ab3074a 0x51444e8113080e 0x110c30a862b0082))))) (q (q (q (q (w 0xe9c05784c10126 0x11c00b84830a32 0x5c5fa80171e6a 0xaa42fd86ea808f) (w 0x1fbc394879b10ae 0x44e56f8718815f 0xcf42ad80af0955 0x107458c8724815f)) (q (w 0xf4c06c83bf099a 0xbcc08784070782 0x14640208c3f13ca 0x714100825f017a) (w 0xa0411686bd0906 0x2ca20acc00d03d6 0x1ca442b87250ab2 0x97c0138159095a))) (q (q (w 0x1af413481c50402 0x5660068287050a 0x156c06080af0225 0xa1435e804f0aea) (w 0x7ac1e68158815f 0x71405786bd0346 0x504006825f0402 0x5c0d1861904d2)) (q (w 0x11c0e18281045a 0xe9428c8c02815f 0x359c42b881d0bfa 0x804057866d035a) (w 0x9a424185dd0386 0x11c00b81a30c32 0xf439240af801a 0x12241e687490fca)))) (q (q (q (w 0x177412f81eb0602 0x30600682010346 0x1e4417e844b0dcd 0x70c100874910a2) (w 0x71c3a54113801a 0xbfc3d08a5506da 0x50442b8851045a 0x8042d684a31652)) (q (w 0x566006848b0982 0xd640adc1750069 0xbf40ac872f1b86 0x80412f80c10226) (w 0x9a42ee81c50386 0x5c00681a30c32 0x1baa060c0af008e 0x1d2442b85fd0942))) (q (q (w 0x1e5c3c88795143e 0x19b419d81ad0542 0x70c10080af0182 0x11c0d185dd038a) (w 0x12aa057c00d002e 0x207439485fd02c2 0x156c0138a608183 0x58c06088570dd6)) (q (w 0x340d185dd0402 0x19b454780a08183 0xa6414a807b0182 0xa0c1428287052e) (w 0x340e282010d7a 0x7ac06c8baa8143 0x30fc0a0810f0782 0x30605e85190082))))))) (q (q (q (q (q (q (w 0x3046aa85f51409 0x2144100861904d2 0x70c00685dd0e92 0x3061cc82d5038a) (w 0x7ac27f84771085 0x28406084890916 0x7140e180af0732 0x12c00b80470346)) (q (w 0x28602380170346 0x216a057c28302b5 0x1b9c1f785d30212 0xf4c7968a6f05fa) (w 0x2794203824911ce 0x5440208c3f05e6 0x120c26f8201015e 0xa04116828300f6))) (q (q (w 0x28430c82690386 0x3402380170346 0x129424f803e8183 0x1e4424e8748807f) (w 0xbf401f82a31b9a 0x30400681c30402 0x11c0d185dd038a 0x68c02580170142)) (q (w 0x17f201fc047002e 0x2bc00682011a5a 0x9a40208407074a 0x70c14b829505c6) (w 0x11c00b81a30bba 0x120c01f80a109be 0x1b6c38e82f4815f 0xf2c1218559022a)))) (q (q (q (w 0xe146b38b2914de 0x239c1e9846105ba 0x101c3d68857088a 0x10461f830113ca) (w 0xbf417182690282 0x80412f8483015e 0x68c2ee81c50386 0x28426f8047002e)) (q (w 0x12c006803f0732 0x5e00b80470346 0x41bd80ff1295 0x344ac894f075e) (w 0x340108e8a807f 0xf4037402199ee 0x14dc1e7403d8bc2 0x26cc32e806b0d12))) (q (q (w 0x2c4452a8e151c9a 0x344e486c5107e 0x1ae42f1803c808f 0x22b404c8046807b) (w 0x342ff801707d2 0x12a4010819a808f 0x1af41428287004e 0x15d46b38ab3107e)) (q (w 0x29746cf80a3151a 0x2ca2010c6c51082 0x8401e8db11d16 0x28146b380011b3e) (w 0x2a3452e803f008e 0x5c36288411586 0x229c4e04021801a 0xfc01080930c2a))))) (q (q (q (q (w 0x5c3628841151a 0x13bc31e8f5c8043 0x8600b802103ce 0x25240af82210735) (w 0x844d280171336 0x4d45fa4027801a 0xe9c00b8021004e 0x59445380de8043)) (q (w 0x327c3628841151a 0xe9c00b80211d42 0x9c0108742804f 0xe2c0b481ea8043) (w 0x9e00682610402 0xf60e281110c7a 0x12a4013817701c1 0xf40fc834109da))) (q (q (w 0xdd4121803505fa 0x2ca442b87290316 0x8040e181c50aa2 0x34010801704c2) (w 0x9a433481ea807b 0x1864673808b03f2 0xf40d180050c2e 0x214452a818b0486)) (q (w 0x70c0e285511652 0x8400b82610402 0x861608017801a 0x6201ec00d1c11) (w 0x5c00c403f801a 0xb40c64019801a 0x3e404c896b006e 0x10c1a88623114a)))) (q (q (q (w 0x65c00b80210032 0x5c1614019802e 0x79c01340178032 0x8624182588033) (w 0x215c33e8ab309cd 0x63c4a780490d96 0x344ac8a590002 0x1b1467b8274804f)) (q (w 0xde409f8944805b 0x63c0168841151a 0x24a44a38a59004e 0x25644aa862b0c52) (w 0x1f2013c623001a 0x1a6a016c36506da 0x2e1201bca3f01e2 0x367c4a587dd0db6))) (q (q (w 0x26444ac80010bd6 0x343148947004e 0x1641c88b1e808f 0xcc5b140599286) (w 0x19243238d6f0822 0xa3414584e08067 0x252c04781570922 0x1a3408e859100ae)) (q (w 0x341c019867d0dee 0x10044a781e512a6 0x21f42a584630866 0x1b9400689590a9a) (w 0x1e143c789450db6 0x1cc476780290e2e 0x1e8454687c3104a 0x164431886110d2)))))) (q (q (q (q (q (w 0x26443148947008e 0x250c43e8959002e 0x344aa8c5b004e 0x10544438bce808f) (w 0x101c1dd806709b2 0x120c02081b1187e 0xe4400840578a16 0x9d2008c943163e)) (q (w 0x218c55986c50132 0x18a44a380570022 0x9c00b8955008e 0x4ba008c62318b6) (w 0x1b6c49640278906 0x16642080ab008f 0x3241f1821b096d 0x1b1426f80610042))) (q (q (w 0x107c0ed83d700b2 0x12442bd892b0c16 0x1a5443c8d9f1266 0x10c3158cf30bd6) (w 0x5c328802f0002 0x2b5c03040598022 0x215c33e8ab30d8a 0x1ae49b8c050d96)) (q (w 0x7419486f70eed 0x12442c6852e80df 0x2742a6813109ea 0x1f63c487f90866) (w 0x24cc2c68ba7008d 0x11e03782d91b3e 0x35b405e80b50bf9 0x8540d683311b06)))) (q (q (q (w 0x1f40278182811f 0x1e24047804f813a 0x1cc400e80470ed2 0x20743ca8a550f7a) (w 0x300442b885110b6 0x16b42858335140a 0x18a4679887900d6 0x16401780430c56)) (q (w 0x11e00880170936 0x98c6a180370239 0x2da01bc50b0906 0xf043f840098012) (w 0x3a340eb83fb05a6 0x102c6d5867d06a6 0x2c4452a84910b1a 0x18f44ca4059801a))) (q (q (w 0x20fc02c89b30c52 0x19a02cc00d13b6 0x3e6c1dd80d9082a 0x1040d8896f004e) (w 0xdc4d9858d031e 0xfe2013c00d09be 0x18a44ca80270c7a 0x5c4ed80590d8a)) (q (w 0x9e00680470022 0x2a8429b865d003d 0x2954248858d0816 0x16340cf40599622) (w 0x28140008a5911ae 0xb5c440406b94aa 0x452c806b0046 0x1ae5618a8d140a))))) (q (q (q (q (w 0x37bc20b80f109ad 0x1a5420f8eeb17a2 0x13dc0a6807d962e 0x1ae546801700d6) (w 0x25fc19a86db1c51 0x1bec33780d0813b 0x286173806101ce 0x2843ba86db0295)) (q (w 0x296434a86ad08da 0x85c04d80490ca2 0x295440a809d00d6 0x21245598a8d0156) (w 0x5c24d8841107e 0x3401380470022 0x1ae36d8e5e8093 0x36ac38a82db12c1))) (q (q (w 0x2954505801d00d6 0xa1c69a406b8bfe 0x9415082a908c6 0x1ac428879100ee) (w 0x19b433585f714b2 0x5c24d80010cae 0x9c0088047066a 0x1da43c4804e80ef)) (q (w 0x216c39887bd00de 0xcd442b8795004a 0x28144288a55003a 0x16340c78e9e803b) (w 0x29640354025935a 0x2954047801d004a 0x215c428881d0f2a 0x126c19a8077140a)))) (q (q (q (w 0x11c0f28011002e 0x1b1426f8629004e 0xf52012c5ad0092 0x42f58a590af6) (w 0x1ae1798bf2809f 0x34241a9835f07aa 0x12442c68335009e 0x4401289871112)) (q (w 0x18a43628027008e 0x1e5404740258092 0x281400e8857103a 0x44c78335003b) (w 0x126c012803700fa 0x11c0f28011002e 0x1b1426f8629004e 0xe72012c5ad0092))) (q (q (w 0x3a5c4b58d090bd6 0x26bc248858d01f2 0x941a880db066a 0x9601380470022) (w 0x257201bc14f00c1 0x150459a8b29160a 0x18401b84df1316 0x1243628629004a)) (q (w 0x11c0088017004e 0x1f1c50181de804b 0x10ac2ae84630b0a 0x1cb43ed40278286) (w 0xde0d285ed0536 0x17f435c85e11779 0x3b8c21987cb006e 0x21e44998937004e)))))))) (q (q (q (q (q (q (q (w 0x2c4452a881b0c56 0x359c4248815107e 0x2a3437386e50286 0x18a403086c51082) (w 0xde3ba8cf2804f 0x24b477984c3119d 0x2954315842501ee 0x1b9c42b88510f2a)) (q (w 0x16c09f88051d06 0x11e008802f02da 0x11e023818119e5 0xbc0b68037004d) (w 0x442ff849b008e 0x9e0218017004a 0x14410f87eb00e1 0x1cf43c48273009a))) (q (q (w 0x3bbc0b38389048a 0x2e444678aa90242 0x3974141831f0272 0x4fc00688ad1306) (w 0x44012802703ca 0xdc45c0817a806f 0x11e09380f5090e 0x37d4554868d0e6d)) (q (w 0x39fc4c78dfd1722 0x2954398862912e2 0x4373885110b6 0x13627b807c8093) (w 0x3a0c02b805b0091 0x4fc2d680170022 0x231c52c8dd4809f 0x25e452583150102)))) (q (q (q (w 0x2ac52a813f00c2 0x1b14420883f1586 0x2572028c77500c2 0x2cd473f828319fe) (w 0x18427983d9151a 0x12460086e709be 0x2acc0a340498002 0x10c202bc6c50162)) (q (w 0x137c03080e91dd6 0x12452c8e5f00ae 0x4402780511d06 0xc40094049802e) (w 0x75c023869b011a 0xdc09f80488063 0x3e4a01bc027004a 0x295407c8ea5098a))) (q (q (w 0x300442b88510f42 0xcd40138e251c52 0x344d789db0022 0x27d408b801e808f) (w 0x4e45c88aa90f6e 0x276c4bf82ad0156 0x11c31b813f001a 0x442ff8181135e)) (q (w 0x462012c351004a 0x10e46d2867d06c6 0xcd40a789af00c2 0xd4400689c513b6) (w 0x5c0088037004a 0x1c02008c623004e 0x282c52a83651056 0x12440048e04804b))))) (q (q (q (q (w 0x110a004ca790b02 0x1df432540278022 0x398a01bc43300c6 0x272a023c00d0022) (w 0x2ac5a7897b0db6 0x444a88335151a 0x400e89ca8093 0x137c19a85ad0936)) (q (w 0x18dc36d811a803b 0x9c0f28017003a 0x21840b386c50d4a 0x18a43db8951066a) (w 0x4402380491082 0x3a540be8df4803b 0x279423c84d30ba6 0x13e235848309be))) (q (q (w 0x5f46fa813f1ced 0x11ac02784770ba6 0x3cd426f8483003a 0x1243db88410d8a) (w 0x9c008801712a2 0x440cb8615008e 0x295429b8ec0803b 0xc39640279622)) (q (w 0x359c32e8433004e 0x2b0c52a8bed1dc6 0x210441f8ab3151a 0x384c03089ab0d8a) (w 0x4fa001c89d1382 0x2ac594897b0a82 0x9e00689d1151a 0x259c74a8cc1163d)))) (q (q (q (w 0x3cd401388610cd2 0x254400183350886 0x126c30a89d11382 0x3400e8011002e) (w 0x4633684ce8007 0x250200ec00d1305 0x3433d4027801a 0x12600689b2808f)) (q (w 0x2692027c00d1391 0x341004051801a 0x18e006896e80af 0xd3a037c00d042d) (w 0x3472e4071801a 0x2060068e6a80ef 0x385204dc00d1c49 0x34756409d801a))) (q (q (w 0x2c600683f8815f 0x393205ac00d1b41 0x3410740bd801a 0x3260068e8c8183) (w 0xe1206cc00d0c05 0x3401c40db801a 0x386006818a8073 0x4b2078c00d0755)) (q (w 0x2142e0400d801a 0x1164397827f010b 0x2e441ac88cf0f3e 0x15c12f82830156) (w 0x37411640f78392 0x56a07fcb1f0dfa 0x5d2084c4c101ee 0x70c13084c101ee)))))) (q (q (q (q (q (w 0x6b40d2820a821f 0x8ec28f85fd0efe 0x1745158bc306c2 0x43c121800517fa) (w 0x4245028857103a 0x70c24d84c101ee 0x185c2ee805705fa 0x9840e481a3067e)) (q (w 0x1ec36d80048213 0x4241c588cf0dfa 0xaa414380c48213 0x11bc2fb87530542) (w 0x359c7718c270dce 0x218c4308795151a 0x70c12f849b0212 0x31602b82fd04c2))) (q (q (w 0x21205dc0ff0175 0xbfc1d4808b0502 0x18b41348031045a 0x16042c48b5d03f2) (w 0x1e543d080bb0afa 0x1ec0b18a0510ae 0xbf40e184c101ee 0x9840e4806f00ae)) (q (w 0x25c1c98d508063 0x17f415086bd050e 0x1d7456d82690356 0x90c1ba868b09f2) (w 0x20743ca8b190db6 0x19f40b18a0510ae 0x197437e822d00f6 0xe2c0f58b1f119e)))) (q (q (q (w 0x70c12f81c90062 0x31402b82fd04c2 0x1ea018c0170006 0x2a3405580db04b6) (w 0xbf40e1803110c2 0x3fa018c00300ae 0x5c1a8814f0716 0x2954313826905f6)) (q (w 0xc41148a0710a2 0xc600181c300ae 0x9140d581ad0a89 0x1bfc39d81670e7a) (w 0x1edc43087011b36 0x21614180ab06b2 0x279408188e71e31 0x39204bc4830082))) (q (q (w 0x2ae12f805714ca 0x15c12f832b0109 0x70c0ba80bb8d4a 0x29c142882c818b) (w 0x59c37e805d08a2 0x1e5452a8731011e 0x215c428885b103a 0x1401c8a051456)) (q (w 0xbf406280350486 0x142c0e180570176 0xc0d1861703f2 0x1bf201cc031002e) (w 0x16344288a5501ba 0x4fc01a81eb140a 0x1ec0188a5903ba 0x70c35282fd010a))))) (q (q (q (q (w 0x23e001825f00ae 0x131c0f584f7017d 0x281447d8d09151a 0x88c01a83750ede) (w 0x8b417f82810156 0x47a053c25f00ae 0x1ef42fe8b7f00ca 0x214440e879514aa)) (q (w 0xd41ba8a0510ae 0x142c09f858d0db6 0x9a40d5862d03f2 0x29c0ee808f03d6) (w 0x5c17e808500f6 0xc40e1805704be 0xc601c86a50006 0xe60f3863d1d41))) (q (q (w 0x2afa00cc0190389 0x120c05c40658a76 0x23e61c86e8810b 0xc2053c44912e1) (w 0x78413440ab874e 0x32f40e6846505c6 0x70c0188399002e 0x10a467340b98156)) (q (w 0x4cc03d86db0486 0x9840e1805705fa 0x2ac0d1838b03d6 0x15ac04b40bb8172) (w 0x12c28780850206 0x68c05d8399002e 0xc417182690172 0x1ea00bc0ab0386)))) (q (q (q (w 0xd45c68371181a 0x1a5434d8269057a 0x70c09582e30cfa 0x5c2ff80f10156) (w 0x266a00bc0310732 0xc660286e50a8e 0x83200bc0170585 0xe9c00140858efa)) (q (w 0x10cc38480848007 0x5a042c54b0a9a 0x5e14980038006 0x25e001810b1e69) (w 0x110c00182a70886 0x92c12781988157 0x12a437f86bd0c9e 0x17dc2f5851f08ba))) (q (q (w 0x3b8c21b84330bea 0x15446438daf0cca 0x27044ce832d075e 0x2974425861512f6) (w 0x20fc52a8841151a 0x2e63628849102a 0x18544e08f111dbd 0x4143628841151a)) (q (w 0x2ee04984430156 0x65c22181451e69 0x2ee05d84c10c2a 0xdac554836d0e45) (w 0xa2452a8a0b117e 0x13bc05c40bf86ca 0x2e64ce889d1382 0x1ed476f80650711))))))) (q (q (q (q (q (q (w 0x130423b80bf10a2 0x30fa032c5ad064a 0x151c047800f801e 0x2e427f848300ca) (w 0xc940cb84431e6a 0x1a7430a8967133a 0x2ec0498e5f0156 0x142c0c440658006)) (q (w 0xd6410940ab8006 0x2ee25980028173 0x29543988697070d 0x20fc42580b90022) (w 0x13946dc8aaf1802 0x110c79a80bb133a 0x25ec73b89ab064a 0x24c0328615113a))) (q (q (w 0x22042bc896a80cb 0x28e051888c8173 0xc64208a8d0061 0x7a40ae82371b7d) (w 0x213a05dc00301a6 0x34c17780bf82e2 0x194001810b018b 0x37667b806481b7)) (q (w 0x9f423f822b0831 0x107c6a686af0d5a 0x1944465869514b2 0x1b144208a8d060a) (w 0x19406d80dd00c2 0x1dd403240db80de 0x39618a88c681bb 0x2a34073816d0e2d)))) (q (q (q (w 0x1b1441f8a551082 0x29540728e5f00c2 0x37403086c5107e 0xe436240dd81b6) (w 0x19446588571566 0x3c606e80651b3e 0x1a54357826511bd 0x397c03780651196)) (q (w 0x2954072884b0e62 0x2a341828651107e 0x3c403086c51082 0x1b1206dc0db01ba) (w 0x63c06240318062 0x19f456e40c58006 0xf5c20f86090002 0x4342e980c70a76))) (q (q (w 0x3d0c075835317ca 0x8940b88089030a 0x36c241851905de 0x2ab2044c00300ca) (w 0x3b3c09b40dd8a8e 0x29544b9897513ea 0x28c41f8a8d0e2e 0x2f84362884114ba)) (q (w 0x3c60008c0101cb 0x151c4b98c95132d 0x3cdc02a81f681ef 0x2f4405580831b06) (w 0x120c28582630d2a 0xa9c00140ff8006 0x1a6c6b180128207 0xc15380da8213))))) (q (q (q (q (w 0x142c06a8672821f 0x8c416440d58006 0x3540fb81ed0466 0x39f206ac0030906) (w 0x44e001811188d6 0x360c13e8abd0155 0x45600180d31e6e 0x54c08bc31d1a11)) (q (w 0x174c033857d02e6 0x6142858d83019a 0x45c04f40678006 0x2ac2e981b50afa) (w 0x2b7204fc0030a16 0x614033809f0a76 0x454358867d0d36 0x3408940678906))) (q (q (w 0x36c044810f01aa 0x3dc783409f80ca 0x203a02cca5500b2 0x3ec1eb8109018e) (w 0xbe40208c3f17a6 0x2ae00184830a32 0x19ca066c0db00ca 0xc06680db1dfe)) (q (w 0x101c220804681f7 0x146417c80411e76 0x3ec084c0030906 0x1eea066c0db019a) (w 0x7dc20f80211ce2 0x252010c4830d2a 0x994307824d0782 0x1a6c00986b104a6)))) (q (q (q (w 0x2562be847b08f2 0x93407dcab512e5 0x61434d86b104ca 0x19403680950ba6) (w 0x29546d58424812b 0x37472a810f90a2 0x1ba41928972822f 0x210452e8a8d0952)) (q (w 0x297c56e41198d8a 0x3ec29d824d04ca 0x4078806d012a 0x18f428c81171cbe) (w 0x27c0448e5f0906 0x19406d80cd0042 0x45e5d380fa812b 0x6e408b878d1801))) (q (q (w 0x11e42ed86a903b2 0x1364239857d08f6 0x61c328837300ca 0x33e0018673019e) (w 0x33c06e810f0dc9 0x1092067c6511cbe 0x215c3d08d4b098a 0x1b407d81170e2e)) (q (w 0x1464067865101e2 0x33403280950c7a 0x36c2418089013e 0x25cc5aa8cde80db) (w 0x22448380b88113 0x29544208a8d00ca 0x10a044c83f1416 0x256032806d0caa)))))) (q (q (q (q (q (w 0x10a04fc71701f5 0x2e6001806d0966 0x22436284df07bd 0x25403683dd00b6) (w 0x1b12044c0b900ca 0x3dc02d40959ee6 0x20fc5468a551e2a 0x2e404480951082)) (q (w 0x1b4103408980da 0x38a404f80e4819b 0x2e404a8841151a 0x1b40448001019a) (w 0xb6144802c80db 0x76c3d280c71c89 0x226001883707fe 0x17fc4b9802d12bd))) (q (q (w 0x32c091409f80ca 0x2aac5e88d4f0026 0xc3398695110e 0x32e01689608173) (w 0x20c0f981ef055d 0x2f446a7806f087a 0x1a540268aab108a 0x1940368cf30006)) (q (w 0x3a8409d801a809b 0x1a9402d863700da 0x21a041c06514b2 0x337c08c80b50bde) (w 0x2aa42458547088e 0x2a3452a8a0b013e 0x137c3628841107e 0x4c0aa808300fa)))) (q (q (q (w 0x29644438e5f1556 0x194352805b0c6e 0x4e0368cf3009a 0x282c6d580cb12e9) (w 0x13603285ff14aa 0x137c053885d1b6d 0x134428883f0d8a 0x1b40328a591cbe)) (q (w 0x33cc00186a50c6e 0x136009805b00da 0x210441f8a8d00b1 0x4c02680690d8a) (w 0x1b403285ff0d4a 0x1b41a8805b0c6e 0xe423b80e88027 0x15f4463404d89be))) (q (q (w 0x295426f80e9166a 0xc9438b8c0110a2 0x403680651eb2 0x1660368cf30026) (w 0x1f6001811100c1 0x3004041c3251eb1 0x4036805900fa 0x36009800d0026)) (q (w 0x454680830dcd 0x1bfc0808bf080b3 0x1ea41c383891592 0x13c44288e5f12ba) (w 0x1c5c59a804d0b5a 0xfc40348ea101c6 0x1b146798f590106 0x1643db884110c2))))) (q (q (q (q (w 0x40368065001a 0x3603683510026 0x14f436288330029 0x4e24584ef0b02) (w 0x177c3e1830b0fb5 0x299c00a884114f2 0x13bc2c0853d0d8a 0xba00ac48b009e)) (q (w 0x27444d404d8caa 0x13403187750162 0x3400e80650226 0x19f456b809c80b3) (w 0x20fc52a8b91119e 0x7403280390d8a 0xb201cc059001a 0x13403182891a2a))) (q (q (w 0x36e441f8a551416 0xe40c08049017a 0x1942ff805900a2 0xb600686a5003a) (w 0x18c44d863d0161 0xe6027804d0b02 0x1f7405780ff01a9 0x18c14487750092)) (q (w 0x740328039018a 0xe6016800d00ee 0x2bc3e9857d07d5 0x4a40248d9f0826) (w 0xe4028848b002a 0x1a9400e8065005a 0x340b2800d00ee 0xa006c00d007a)))) (q (q (q (w 0x19a479a400b8016 0x26741bd89aa802b 0x25c00a86151382 0xdec49840158126) (w 0x54221401d926e 0x9e1748026802b 0x5600180d70029 0x110a016c57d09b1)) (q (w 0xb7c7be4015802a 0xb7c0314039801a 0x3e0078002807b 0xa00ac0150071) (w 0x2a44044403981e6 0x9741bb8be501de 0x5400682d5195e 0x18ac00e40498006))) (q (q (w 0x7406980be803b 0x547c3802719ca 0xc024800d05aa 0x19f406c8adc803b) (w 0x14ec1eb8609083e 0xd4c08685d3018e 0x242c0c280eb02f2 0x146420d822502e2)) (q (w 0x33cc00182d50906 0x547c3801d004e 0x2e1a00ec00d05aa 0x432013c0ed0076) (w 0xee00180c718ca 0x232c02d805f0055 0x21843948a8d0146 0xc8c1f388c710c6))))))))) (q (q (q (q (q (q (q (w 0x27ac01e80990216 0x1212015c003001a 0x2e40234049847a 0x12435a86ad04f6) (w 0x11c0388e2c808f 0xc6a78bd1018e 0x540158346808f 0x422015c00d003a)) (q (w 0xc77f80ab0ce6 0x1362be80e88093 0xac4f58049068d 0x56006801d002a) (w 0x7600a8073032e 0x3400e80150151 0x4fc006c0150086 0x9c0638006802b))) (q (q (w 0x32003c0031a9e 0x1854040401d8db6 0x26475e8148804f 0x42c4cd8bf512be) (w 0x2acc79c402b8006 0x9e01387b310ae 0x29202cc1b30005 0x1241538bf5001e)) (q (w 0x140c07440638006 0x1954049406588ee 0x1c6024809280db 0x2bb41288615079d) (w 0x39c173858d0a6e 0x236c3f98861015a 0x19a45fa83fd00be 0xfa415a81050caa)))) (q (q (q (w 0x1ce00180150216 0x160416f86370035 0x3d944e08967004e 0x218458f401b8c2a) (w 0x2594013c05f0b1a 0x9aa03bc8991352 0x1fcc4308411016e 0xc46f6883107e6)) (q (w 0x1dc2c0801d0002 0x185400d809900c2 0xfa4352802b0916 0x5403980030216) (w 0x23a00ec0590037 0xc741a380df0a82 0xbe40058d7900c2 0x4c1d7402b8006))) (q (q (w 0xac1a380df0e86 0x7400d80150d4a 0x29744208f388027 0x2fd40318547159a) (w 0xe940248107054e 0x120c28c8041080e 0x6e00980150006 0x2574000804d182d)) (q (w 0x137c03484f102d6 0x17a00ec003054e 0x1b1453588410046 0xd1c2458547003a) (w 0xa9c79a80590e86 0x54009801b0006 0x32427789f88027 0x42c0368051007a))))) (q (q (q (q (w 0xc009804f002a 0x1c200dc01302ca 0x4c0b2801b0026 0x8941b88f428027) (w 0xc00684430037 0x344004826a803b 0x28437d8251158a 0x2954588881505ce)) (q (w 0x210441f88490f86 0x18f403081f10d8a 0x3418184430bfe 0x5400e89eb07d2) (w 0x260098cf30026 0x110c00dc01b0005 0x315a00ec00d0026 0x2011caad09ca))) (q (q (w 0x672015c6510042 0x7a40ae82370686 0x39f4001403d8006 0x31941a9817a8083) (w 0x17342e28067024a 0x1adc0da80010d36 0x15472080210d62 0x98c0208d830ace)) (q (w 0x120c28c800d022a 0xc06980130012 0x30e2000c0130886 0x37401586e50046) (w 0x44f584430c7a 0x240098015003a 0x4c017801319e6 0x2617c80028003)))) (q (q (q (w 0x30a009c2ef0005 0x5c0d7401d802e 0x8e6bc8002802f 0xa017cad30005) (w 0x5740014041820e 0x13e0858002809b 0x65a001ce010005 0xc6403540518002)) (q (w 0x4021404d809a 0x407c8db280ab 0xd4202cc05500a2 0x18e02a8001009e) (w 0x14404c800106a1 0x25402280b280cf 0x75431b84530152 0x17fc00683030136))) (q (q (w 0x19c201805900a2 0x360008063002a 0x18400680a90061 0x18c02c800100ce) (w 0x40c02a400d802a 0x1fc1a84031801a 0x3400080130086 0x188c059400d80a2)) (q (w 0x404d80a90c6e 0x5402885ff00ce 0x252021c00d0062 0x100c054854713f6) (w 0xc400a80670002 0x401f800d0086 0x364fa86f68003 0x97a00ac00100ad)))))) (q (q (q (q (q (w 0x145d740318002 0xfe00080150486 0x1ec130840900b5 0x3032021c001002a) (w 0x400a8035000a 0x403d8043008b 0x16a028c1030087 0x17740e9813d05ba)) (q (w 0x1ec02283250346 0x5402881c50086 0x10402540458002 0x92c28f40418002) (w 0x18bc1878f950022 0x164c3d688630e2e 0x3f418088510b2a 0x1224020813d0706))) (q (q (w 0x68c2ee804503d6 0x10c03d8359064a 0x540188051038a 0x40d185050002) (w 0x106000821c8023 0x154401a800515b9 0xbfc00581c501c2 0x5413081a30082)) (q (w 0x40d185050002 0x90c430805c8083 0x24400786db00be 0x74c0e282ff027e) (w 0x10400881a30206 0x141400a80310002 0x42007c0010346 0x5c2fe4041827e)))) (q (q (q (w 0x10443e483b50c32 0x191c0298771032a 0xc3476780290c92 0x218440e8a8d104a) (w 0x31fc2a6854b10c6 0xd4002803f17f6 0x177424d86db0486 0x163424880110346)) (q (w 0xc400781eb0082 0x42002c001002a 0x7142a3803f0db6 0x3c0f580410b1a) (w 0x1600a8001000a 0x7ac01c8fa7008d 0x1bc130800515b2 0x3e000807b06b2))) (q (q (w 0x2184546816f06f1 0x98403d8325001e 0x3e0008015009e 0xc741c581631a11) (w 0x134011800b05fe 0x40048005001e 0x5b2004c103002a 0x9fc5d28ba70a82)) (q (w 0x5403d8261056a 0x13f4012400b8002 0x1c5c68488510716 0x1ec1ac832502da) (w 0x240058239045a 0x1ec20480150002 0x2e000801504c2 0x6c284400f827e))))) (q (q (q (q (w 0x2c0048269000a 0x58c60b40118002 0x15042c08011045a 0x4130800b001e) (w 0x3e05d800b802a 0xd640018d4119fd 0x1eac0424003802a 0x17842f188610cda)) (q (w 0x361c5d28ba70bbe 0xc0f5858d0fba 0x3c116813d0472 0x2403d832506b2) (w 0xc4005850f0226 0x1422001c001002a 0x1422007c001007a 0x2413480050c7a))) (q (q (w 0x1b6c00140118002 0xcc03a86f6802f 0xa342318433006e 0x1ecc3ee854d0a96) (w 0x5c121803506ea 0x6fc76780290f0a 0x21843d08a8d104a 0x440f58d8710c6)) (q (w 0x3c11682ff0472 0x2c08980030606 0x54018800904d2 0x195400240038002) (w 0x2f4400380468013 0x22c316867d04d2 0x1431e817703f2 0x1ecc4288a5500de)))) (q (q (q (w 0x3840e282610aa2 0x1e00a80010006 0xe2c00c81e71715 0x714130855103d6) (w 0x1c005c0150002 0x214452a8859102a 0x3840e285510f66 0x5400082610006)) (q (w 0x1c0328004800f 0x30341eb8b46801f 0x89403d81850076 0x1464009801b02e2) (w 0x460008015000a 0x1ec339802d174d 0x1464241813f0042 0x400a80050092))) (q (q (w 0x4f46c283788027 0x400a837500f6 0x4006808a802f 0x1a2c2ca82f6801b) (w 0x2b7460b88570d1a 0x90c0e284890f66 0x400a803106ea 0x4c09f80168033)) (q (w 0x14024802b0022 0x3c0f58489000e 0x540008003038a 0x7e400483ec800f) (w 0x12b2004c001000e 0x21843948823003a 0x10cc3a8800d10c6 0x8b40e2848908c6))))))) (q (q (q (q (w 0x72009c0010062 0x12b4146800d0e9a 0x2144394876f14aa 0x156c0098ecf10ae) (w 0xd41ba80190ab2 0x8b40e284890486 0x16c000801505fe 0x7e41a084e30012)) (q (w 0x71400781eb000e 0xc1a003c0010006 0x1ac01c80f5011a 0xfb40008005005e) (w 0xac284400983f2 0xd452c80e104d2 0x540008003000a 0x3e67b8004801b))) (q (q (w 0x34001801103cd 0xc0054011801e 0x120c17083c48017 0x205441083a50016) (w 0x21643948b1914aa 0x151c372885710a2 0x40f58003038a 0x1c0078011002a)) (q (w 0x4004800b801a 0x138c5988acc8013 0x7e41a0800903d6 0x1c2a3800d0016) (w 0x540008003038a 0x38401a84008013 0x8b4001800704c2 0x2e00a80010012)))) (q (q (q (w 0x540e2854702fd 0x1e84610400d8002 0x30454b801f10ae 0x17fc352807b027a) (w 0x7140038547000a 0x54004822d0006 0x163c2c886db0002 0x195c0b58239001a)) (q (w 0x140058007006a 0x400a80090006 0x9a45e881e2801b 0x305c56e867d0c5a) (w 0x151c31e81f9001a 0x2c11681c5000e 0x2417f8003000a 0xaa006c0150002))) (q (q (w 0x138c03c81f90092 0x71417f800d03d6 0x140058009000e 0x1600080150006) (w 0x714006802703d5 0x2411680070006 0x400a8031000a 0x10586)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  intro h12 h32 h50 h52 h58 h59 h63 h64 h76 h114 h123 h125
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have good : Claims4 f s2474192 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1006,(R Z1848 u116 116),(R u52 Z2595 52)⟩,⟨⟨(R u71 Z303 71),Z3909,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1220 57),Z2051,(R u63 Z2811 63)⟩,⟨⟨(R u76 Z567 76),Z3991,(R u76 Z567 76),(R u76 Z567 76)⟩,(R Z1423 u96 96),Z2255,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u32 Z755 32),Z4087,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1593 32),(R u63 Z2385 63),Z3521⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3782,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1071 6),(R u6 Z1912 6),(R u52 Z2657 52)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3929,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1291 u58 58),Z2122,(R Z2856 u127 127)⟩,⟨⟨(R Z602 u5 5),Z4009,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1483 32),Z2276,Z3323⟩,⟨⟨Z845,Z4119,Z845,Z845⟩,(R u65 Z1673 65),Z2415,Z3575⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3859,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u7 Z1116 7),(R u70 Z1950 70),Z2712⟩,⟨⟨Z440,Z3949,Z440,Z440⟩,(R Z1347 u59 59),Z2170,Z3052⟩,⟨⟨(R u6 Z651 6),Z4046,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1512,Z2332,Z3382⟩,⟨⟨Z903,Z4141,Z903,Z903⟩,Z1746,(R Z2461 u64 64),Z3625⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3882,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),(R u71 Z1997 71),(R u50 Z2764 50)⟩,⟨⟨(R Z496 u12 12),Z3969,(R Z496 u12 12),(R Z496 u12 12)⟩,Z1384,Z2224,Z3158⟩,⟨⟨(R u7 Z700 7),Z4067,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u63 (R u32 Z1543 32) 63),Z2358,Z3441⟩,⟨Z947,Z1789,(R u57 (R u50 Z2496 50) 57),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1022,Z1852,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z311 71),Z3915,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1229 57),(R u57 Z2067 57),Z2818⟩,⟨⟨(R u76 Z574 76),Z3995,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1436,(R u76 Z2259 76),Z3302⟩,⟨⟨(R Z789 u96 96),Z4104,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R u32 Z1610 32) u64 64),(R u63 Z2390 63),Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3820,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1079,(R u6 Z1921 6),(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨(R u1 Z376 1),Z3933,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1295 u58 58),(R Z2138 u58 58),Z2900⟩,⟨⟨Z625,Z4032,Z625,Z625⟩,Z1487,Z2289,Z3331⟩,⟨⟨(R u50 Z858 50),Z4124,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u50 Z1696 50),(R Z2433 u127 127),Z3589⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3863,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1124 7),(R u7 Z1965 7),(R Z2722 u61 61)⟩,⟨⟨(R u76 Z451 76),Z3955,(R u76 Z451 76),(R u76 Z451 76)⟩,Z1365,(R Z2191 u59 59),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u70 Z673 70),Z4052,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1525,Z2336,Z3388⟩,⟨⟨Z921,Z4145,Z921,Z921⟩,Z1754,Z2472,Z3641⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3886,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 Z1172 32),(R u71 Z2004 71),Z2768⟩,⟨⟨(R u76 Z504 76),Z3973,(R u76 Z504 76),(R u76 Z504 76)⟩,(R u32 Z1393 32),Z2229,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4072,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u63 Z1550 63),Z2367,Z3469⟩,⟨(R u52 Z958 52),Z1799,(R u57 Z2505 57),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1051 u69 69),Z1869,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z315,Z3919,Z315,Z315⟩,(R u57 Z1235 57),(R u57 Z2076 57),(R u63 Z2824 63)⟩,⟨⟨(R u76 Z578 76),Z3999,(R u76 Z578 76),(R u76 Z578 76)⟩,(R Z1451 u61 61),Z2263,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R u1 Z802 1),Z4109,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1640,(R u63 Z2398 63),Z3563⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,(R u70 Z1095 70),Z1926,(R u52 Z2665 52)⟩,⟨⟨(R u1 Z383 1),Z3939,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1320 u89 89) u122 122),(R Z2143 u58 58),(R Z2908 u116 116)⟩,⟨⟨(R u6 Z635 6),Z4037,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1492 32),(R Z2300 u61 61),Z3339⟩,⟨⟨Z872,Z4129,Z872,Z872⟩,(R u50 Z1707 50),Z2437,Z3602⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3873,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1130 7),(R u7 Z1973 7),Z2753⟩,⟨⟨(R u76 Z460 76),Z3959,(R u76 Z460 76),(R u76 Z460 76)⟩,(R Z1373 u123 123),(R Z2196 u59 59),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u70 Z679 70),Z4057,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1533 u96 96),Z2341,Z3415⟩,⟨⟨Z928,Z4156,Z928,Z928⟩,Z1771,Z2482,Z3656⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3899,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u32 Z1181 32),Z2025,Z2782⟩,⟨⟨Z513,Z3981,Z513,Z513⟩,Z1405,Z2237,(R u125 Z3187 125)⟩,⟨⟨(R u71 Z726 71),Z4078,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1572,Z2372,Z3495⟩,⟨Z980,(R u52 Z1805 52),(R u50 Z2548 50),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),(R Z1900 u69 69),(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3923,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1272,(R u57 Z2083 57),Z2838⟩,⟨⟨Z590,Z4005,Z590,Z590⟩,(R u125 Z1458 125),(R u76 Z2267 76),Z3319⟩,⟨⟨Z814,Z4114,Z814,Z814⟩,(R u1 Z1656 1),Z2409,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1102 70),(R u70 Z1944 70),Z2703⟩,⟨⟨(R u65 Z399 65),Z3945,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1334,(R (R Z2166 u105 105) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u6 Z644 6),Z4042,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1497 32),(R Z2324 u105 105),Z3375⟩,⟨⟨(R Z894 u114 114),Z4135,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1724,(R Z2456 u64 64),Z3616⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3878,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1148 71),(R u7 Z1978 7),(R u50 Z2759 50)⟩,⟨⟨Z474,Z3963,Z474,Z474⟩,Z1377,(R (R Z2220 u105 105) u123 123),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u7 Z691 7),Z4061,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u63 (R u32 Z1538 32) 63),Z2346,Z3422⟩,⟨⟨Z937,Z4162,Z937,Z937⟩,Z1777,Z2486,Z3670⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3905,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1196,Z2042,(R Z2802 u114 114)⟩,⟨⟨(R u76 Z556 76),Z3985,(R u76 Z556 76),(R u76 Z556 76)⟩,(R u76 Z1415 76),Z2251,(R Z3210 u122 122)⟩,⟨⟨(R u71 Z732 71),Z4082,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1585 u96 96) u127 127),Z2380,Z3509⟩,⟨(R Z1001 u116 116),Z1829,(R u52 (R u50 Z2557 50) 52),Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1008,(R Z1849 u116 116),(R u52 Z2600 52)⟩,⟨⟨(R u71 Z308 71),Z3910,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1223 57),Z2054,(R u63 Z2814 63)⟩,⟨⟨(R u76 Z569 76),Z3992,(R u76 Z569 76),(R u76 Z569 76)⟩,Z1428,(R u76 Z2256 76),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R Z761 u12 12),Z4088,(R Z761 u12 12),(R Z761 u12 12)⟩,(R u32 Z1599 32),Z2386,Z3522⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3801,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1073 6),(R u6 Z1914 6),(R u52 (R u50 Z2658 50) 52)⟩,⟨⟨Z368,Z3930,Z368,Z368⟩,(R Z1292 u58 58),Z2124,(R Z2858 u127 127)⟩,⟨⟨Z607,Z4010,Z607,Z607⟩,(R u32 Z1484 32),Z2280,Z3325⟩,⟨⟨Z847,Z4120,Z847,Z847⟩,(R u65 Z1679 65),Z2419,Z3578⟩⟩,⟨⟨⟨Z190,Z3860,Z190,Z190⟩,(R u7 Z1118 7),(R u70 Z1951 70),Z2713⟩,⟨⟨(R Z442 u12 12),Z3950,(R Z442 u12 12),(R Z442 u12 12)⟩,(R Z1348 u59 59),Z2171,(R u52 Z3072 52)⟩,⟨⟨(R u6 Z653 6),Z4048,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1513,Z2333,Z3384⟩,⟨⟨Z907,Z4142,Z907,Z907⟩,Z1747,Z2463,Z3629⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3883,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,(R u71 Z2000 71),(R u50 Z2765 50)⟩,⟨⟨(R Z498 u12 12),Z3970,(R Z498 u12 12),(R Z498 u12 12)⟩,(R u32 Z1386 32),Z2225,Z3178⟩,⟨⟨(R u7 Z701 7),Z4068,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u63 (R u32 Z1544 32) 63),Z2359,Z3443⟩,⟨Z950,Z1794,(R u57 (R u50 Z2497 50) 57),Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1025 u5 5),Z1853,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z312 71),Z3916,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1231 57),(R u57 Z2070 57),(R u63 Z2820 63)⟩,⟨⟨(R u76 Z575 76),Z3996,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1440,Z2260,Z3304⟩,⟨⟨Z792,Z4105,Z792,Z792⟩,(R (R u32 Z1611 32) u64 64),(R u63 Z2392 63),Z3546⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3823,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1086 70),(R u6 Z1923 6),(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨(R u1 Z377 1),Z3934,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1317 u89 89) u122 122),(R Z2140 u58 58),Z2905⟩,⟨⟨(R Z627 u69 69),Z4033,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1488,Z2294,Z3333⟩,⟨⟨(R u50 Z860 50),Z4126,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1698,(R Z2434 u127 127),Z3591⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3864,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u7 Z1126 7),(R u7 Z1967 7),(R Z2725 u61 61)⟩,⟨⟨Z453,Z3956,Z453,Z453⟩,(R (R Z1370 u89 89) u123 123),(R Z2193 u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u70 Z674 70),Z4053,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1526,Z2337,Z3390⟩,⟨⟨Z924,Z4153,Z924,Z924⟩,Z1760,Z2473,Z3642⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3895,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1174 32),Z2005,(R u50 Z2770 50)⟩,⟨⟨(R u76 Z506 76),Z3974,(R u76 Z506 76),(R u76 Z506 76)⟩,(R Z1399 u12 12),Z2231,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z717 71),Z4073,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u63 Z1552 63),Z2368,Z3470⟩,⟨(R u52 Z964 52),Z1800,(R u52 (R u50 Z2542 50) 52),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1053 u69 69),(R Z1874 u5 5),(R u52 (R u50 Z2648 50) 52)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3920,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1269,(R u57 Z2078 57),Z2829⟩,⟨⟨(R u76 Z579 76),Z4000,(R u76 Z579 76),(R u76 Z579 76)⟩,(R Z1452 u61 61),(R u76 Z2264 76),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R u1 Z804 1),Z4110,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1644 1),(R u63 Z2399 63),Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1097 70),(R u70 Z1935 70),(R u52 Z2666 52)⟩,⟨⟨(R u1 Z385 1),Z3940,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1321 u122 122),Z2161,Z2909⟩,⟨⟨(R u6 Z638 6),Z4038,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1493 32),(R Z2301 u61 61),Z3341⟩,⟨⟨Z873,Z4130,Z873,Z873⟩,(R u50 Z1710 50),Z2439,Z3613⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3874,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1142 71),(R u7 Z1974 7),(R u50 Z2754 50)⟩,⟨⟨(R u76 Z463 76),Z3960,(R u76 Z463 76),(R u76 Z463 76)⟩,(R (R Z1374 u89 89) u123 123),Z2214,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z682,Z4058,Z682,Z682⟩,Z1534,Z2342,Z3417⟩,⟨⟨Z929,Z4158,Z929,Z929⟩,Z1773,Z2483,Z3661⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3900,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1186,Z2028,Z2783⟩,⟨⟨Z516,Z3982,Z516,Z516⟩,(R u76 Z1409 76),Z2240,(R u125 Z3192 125)⟩,⟨⟨(R u71 Z727 71),Z4079,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1582 u96 96) u127 127),Z2374,Z3498⟩,⟨Z982,(R u52 Z1811 52),(R u50 Z2551 50),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1065 6),(R Z1901 u69 69),(R u52 Z2652 52)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3924,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1274,Z2117,Z2839⟩,⟨⟨Z596,Z4006,Z596,Z596⟩,(R Z1475 u89 89),(R u76 Z2268 76),Z3320⟩,⟨⟨(R u65 Z821 65),Z4115,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1659 1),Z2410,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3841,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1103 70),(R u70 Z1946 70),Z2704⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3946,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1344 u59 59),(R (R Z2167 u105 105) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z647 6),Z4043,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1499,Z2329,Z3376⟩,⟨⟨(R Z896 u114 114),Z4136,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1730,(R Z2458 u64 64),Z3619⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3879,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1152 71),Z1979,(R u50 Z2760 50)⟩,⟨⟨Z490,Z3964,Z490,Z490⟩,Z1379,(R Z2221 u123 123),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u7 Z694 7),Z4063,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1539 32),Z2348,Z3424⟩,⟨⟨Z939,Z4163,Z939,Z939⟩,Z1778,Z2487,Z3672⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3906,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1202,Z2043,(R Z2804 u114 114)⟩,⟨⟨(R u76 Z557 76),Z3986,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1416,Z2252,(R u63 Z3231 63)⟩,⟨⟨Z735,Z4084,Z735,Z735⟩,(R u32 Z1588 32),Z2381,Z3512⟩,⟨(R Z1002 u116 116),Z1832,(R u50 Z2560 50),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1013,(R Z1850 u116 116),(R u52 Z2601 52)⟩,⟨⟨(R u71 Z309 71),Z3911,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1225 57),Z2059,(R u63 Z2815 63)⟩,⟨⟨(R u76 Z570 76),Z3993,(R u76 Z570 76),(R u76 Z570 76)⟩,Z1433,Z2257,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u76 Z772 76),Z4102,(R u76 Z772 76),(R u76 Z772 76)⟩,(R u32 Z1601 32),(R u63 Z2388 63),Z3524⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3803,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1076 6),(R u6 Z1915 6),(R u52 (R u50 Z2659 50) 52)⟩,⟨⟨(R u1 Z370 1),Z3931,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1293 u58 58),Z2130,Z2859⟩,⟨⟨Z618,Z4011,Z618,Z618⟩,(R u32 Z1485 32),Z2283,Z3327⟩,⟨⟨(R u50 Z854 50),Z4121,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1693,Z2421,Z3579⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3861,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1120 7),Z1958,Z2716⟩,⟨⟨(R Z443 u12 12),Z3951,(R Z443 u12 12),(R Z443 u12 12)⟩,Z1353,Z2177,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4049,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1514,Z2334,Z3385⟩,⟨⟨Z913,Z4143,Z913,Z913⟩,Z1748,Z2464,Z3632⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3884,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,(R u71 Z2002 71),(R u50 Z2766 50)⟩,⟨⟨(R u76 Z501 76),Z3971,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u32 Z1388 32),Z2226,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4069,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u63 Z1547 63),Z2361,Z3445⟩,⟨Z951,Z1795,(R u57 Z2499 57),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1027 u5 5),Z1860,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z313 71),Z3917,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1232 57),(R u57 Z2072 57),(R u63 Z2821 63)⟩,⟨⟨(R u76 Z576 76),Z3997,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1445,Z2261,Z3307⟩,⟨⟨(R u1 Z795 1),Z4107,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 Z1612 32) u64 64),(R u63 Z2394 63),Z3548⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3824,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1089 70),(R u6 Z1924 6),(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨(R u1 Z379 1),Z3935,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1318 u89 89) u122 122),(R Z2141 u58 58),(R Z2906 u116 116)⟩,⟨⟨(R Z630 u69 69),Z4034,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1490,(R Z2297 u61 61),Z3335⟩,⟨⟨(R u50 Z863 50),Z4127,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u50 Z1701 50),Z2435,Z3593⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3866,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1127 7),(R u7 Z1968 7),(R Z2726 u61 61)⟩,⟨⟨Z457,Z3957,Z457,Z457⟩,(R (R Z1371 u89 89) u123 123),(R Z2194 u59 59),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u70 Z676 70),Z4054,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1528 u96 96),Z2339,Z3412⟩,⟨⟨Z925,Z4154,Z925,Z925⟩,Z1763,Z2477,Z3645⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3896,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1176,Z2011,(R u50 Z2771 50)⟩,⟨⟨(R u76 Z507 76),Z3975,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1403,Z2234,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4074,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u63 Z1553 63),Z2369,Z3472⟩,⟨Z972,Z1801,(R u52 (R u50 Z2545 50) 52),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,(R Z1875 u5 5),(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3921,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1270,(R u57 Z2080 57),Z2833⟩,⟨⟨Z580,Z4003,Z580,Z580⟩,(R Z1453 u61 61),(R u76 Z2265 76),Z3317⟩,⟨⟨(R u1 Z809 1),Z4111,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u1 Z1647 1),(R u63 Z2401 63),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1099 70),(R u70 Z1938 70),(R u52 Z2667 52)⟩,⟨⟨(R u1 Z386 1),Z3941,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1322,(R (R Z2164 u105 105) u122 122),(R Z2910 u116 116)⟩,⟨⟨(R u6 Z641 6),Z4039,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1494 32),(R Z2302 u61 61),Z3372⟩,⟨⟨Z876,Z4132,Z876,Z876⟩,Z1715,Z2442,Z3614⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3875,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1144 71),(R u7 Z1976 7),Z2755⟩,⟨⟨Z466,Z3961,Z466,Z466⟩,Z1375,(R (R Z2217 u105 105) u123 123),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z686,Z4059,Z686,Z686⟩,(R u32 Z1535 32),Z2343,Z3418⟩,⟨⟨Z931,Z4159,Z931,Z931⟩,Z1774,Z2484,Z3663⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3901,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1190,Z2034,Z2793⟩,⟨⟨Z519,Z3983,Z519,Z519⟩,Z1410,(R Z2245 u12 12),(R u125 Z3194 125)⟩,⟨⟨(R u71 Z729 71),Z4080,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1583 u96 96) u127 127),Z2377,Z3501⟩,⟨(R Z999 u116 116),Z1821,(R u52 (R u50 Z2553 50) 52),Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3778,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1067 6),Z1905,(R u52 Z2655 52)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3927,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1275,Z2118,Z2844⟩,⟨⟨Z599,Z4007,Z599,Z599⟩,Z1481,(R u76 Z2269 76),Z3321⟩,⟨⟨(R u65 Z830 65),Z4117,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1661,Z2412,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1110,(R u70 Z1947 70),Z2707⟩,⟨⟨Z421,Z3947,Z421,Z421⟩,(R Z1345 u59 59),(R (R Z2168 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z648 6),Z4044,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1500,Z2330,Z3378⟩,⟨⟨Z898,Z4137,Z898,Z898⟩,(R Z1742 u114 114),(R Z2459 u64 64),Z3620⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3880,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1153 71),(R u71 Z1991 71),Z2761⟩,⟨⟨Z493,Z3967,Z493,Z493⟩,(R u32 Z1380 32),(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u7 Z695 7),Z4065,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1540 32),Z2351,Z3425⟩,⟨⟨Z942,Z4165,Z942,Z942⟩,Z1780,(R u57 (R u50 Z2490 50) 57),Z3684⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3907,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1210 u96 96),Z2045,Z2806⟩,⟨⟨(R u76 Z563 76),Z3987,(R u76 Z563 76),(R u76 Z563 76)⟩,(R u76 Z1417 76),(R u76 Z2253 76),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z739,Z4085,Z739,Z739⟩,(R u32 Z1589 32),Z2382,Z3517⟩,⟨(R Z1003 u116 116),(R Z1846 u116 116),(R (R u50 Z2566 50) u58 58),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3750,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1019,(R Z1851 u116 116),Z2639⟩,⟨⟨(R u71 Z310 71),Z3912,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1226 57),Z2061,(R u63 Z2817 63)⟩,⟨⟨(R u76 Z572 76),Z3994,(R u76 Z572 76),(R u76 Z572 76)⟩,Z1434,(R u76 Z2258 76),Z3301⟩,⟨⟨(R u76 Z778 76),Z4103,(R u76 Z778 76),(R u76 Z778 76)⟩,(R (R u32 Z1609 32) u64 64),Z2389,Z3531⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3805,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1077 6),(R u6 Z1918 6),(R u52 (R u50 Z2660 50) 52)⟩,⟨⟨(R u1 Z373 1),Z3932,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1294 u58 58),Z2132,Z2863⟩,⟨⟨Z622,Z4012,Z622,Z622⟩,Z1486,Z2285,Z3328⟩,⟨⟨Z856,Z4123,Z856,Z856⟩,Z1695,(R Z2432 u127 127),Z3581⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3862,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1122 7),(R u7 Z1962 7),(R Z2721 u61 61)⟩,⟨⟨(R u76 Z450 76),Z3952,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1356,Z2183,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u70 Z670 70),Z4051,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1516,Z2335,Z3386⟩,⟨⟨Z916,Z4144,Z916,Z916⟩,Z1751,Z2471,Z3635⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3885,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u32 Z1168 32),(R u71 Z2003 71),Z2767⟩,⟨⟨(R u76 Z503 76),Z3972,(R u76 Z503 76),(R u76 Z503 76)⟩,Z1390,Z2228,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4071,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u63 Z1549 63),Z2366,Z3446⟩,⟨Z952,Z1798,(R u57 Z2502 57),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1043,Z1866,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3918,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1234 57),(R u57 Z2074 57),(R u63 Z2823 63)⟩,⟨⟨(R u76 Z577 76),Z3998,(R u76 Z577 76),(R u76 Z577 76)⟩,(R Z1450 u61 61),(R u76 Z2262 76),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R u1 Z798 1),Z4108,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 Z1613 32) u64 64),(R u63 Z2396 63),Z3550⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3825,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1091 70),(R u6 Z1925 6),(R u52 Z2664 52)⟩,⟨⟨(R u1 Z382 1),Z3936,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1319 u89 89) u122 122),(R Z2142 u58 58),(R Z2907 u116 116)⟩,⟨⟨Z633,Z4036,Z633,Z633⟩,Z1491,(R Z2299 u61 61),Z3337⟩,⟨⟨Z866,Z4128,Z866,Z866⟩,Z1704,Z2436,Z3596⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3868,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1129 7),(R u7 Z1971 7),(R Z2749 u113 113)⟩,⟨⟨(R u76 Z459 76),Z3958,(R u76 Z459 76),(R u76 Z459 76)⟩,(R (R Z1372 u89 89) u123 123),(R Z2195 u59 59),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u70 Z677 70),Z4055,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1531 u96 96),Z2340,Z3413⟩,⟨⟨Z926,Z4155,Z926,Z926⟩,Z1769,Z2481,Z3651⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3897,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u32 Z1178 32),Z2022,Z2781⟩,⟨⟨(R u76 Z510 76),Z3976,(R u76 Z510 76),(R u76 Z510 76)⟩,(R u76 Z1404 76),Z2235,(R u125 Z3186 125)⟩,⟨⟨(R u71 Z721 71),Z4075,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1571,Z2371,Z3486⟩,⟨Z978,(R u52 Z1802 52),(R u50 Z2547 50),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1060 6),(R Z1876 u5 5),(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3922,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1271,(R u57 Z2081 57),Z2836⟩,⟨⟨Z587,Z4004,Z587,Z587⟩,(R Z1454 u61 61),Z2266,Z3318⟩,⟨⟨(R u1 Z811 1),Z4113,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1653 1),Z2404,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1100 70),(R u70 Z1940 70),Z2700⟩,⟨⟨(R u65 Z396 65),Z3942,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1328,(R Z2165 u105 105),(R Z2911 u116 116)⟩,⟨⟨(R u6 Z642 6),Z4040,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1496 32),(R u125 Z2305 125),Z3373⟩,⟨⟨Z882,Z4134,Z882,Z882⟩,Z1721,Z2448,Z3615⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3876,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1146 71),(R u7 Z1977 7),(R u50 Z2758 50)⟩,⟨⟨Z472,Z3962,Z472,Z472⟩,(R u32 Z1376 32),(R (R Z2219 u105 105) u123 123),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u7 Z688 7),Z4060,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1537 32),Z2345,Z3420⟩,⟨⟨Z933,Z4160,Z933,Z933⟩,Z1775,Z2485,Z3665⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3902,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1193,Z2038,Z2794⟩,⟨⟨Z526,Z3984,Z526,Z526⟩,(R u76 Z1411 76),Z2250,Z3198⟩,⟨⟨(R u71 Z730 71),Z4081,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1584 u96 96) u127 127),Z2379,Z3505⟩,⟨(R Z1000 u116 116),Z1826,(R u52 (R u50 Z2554 50) 52),Z3722⟩⟩⟩,⟨⟨⟨⟨Z35,Z3780,Z35,Z35⟩,(R u6 Z1069 6),(R u6 Z1909 6),(R u52 Z2656 52)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3928,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1277,Z2121,Z2845⟩,⟨⟨(R Z601 u5 5),Z4008,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1482 32),Z2270,Z3322⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4118,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u65 Z1670 65),Z2413,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1113 7),(R u70 Z1949 70),Z2710⟩,⟨⟨Z431,Z3948,Z431,Z431⟩,(R Z1346 u59 59),(R Z2169 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z650 6),Z4045,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1506,Z2331,Z3380⟩,⟨⟨Z900,Z4138,Z900,Z900⟩,(R Z1744 u114 114),(R Z2460 u64 64),Z3623⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3881,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1155 71),(R u71 Z1993 71),Z2762⟩,⟨⟨(R Z495 u12 12),Z3968,(R Z495 u12 12),(R Z495 u12 12)⟩,(R u32 Z1382 32),Z2223,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u7 Z697 7),Z4066,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u63 (R u32 Z1541 32) 63),Z2356,Z3427⟩,⟨Z945,Z1786,(R u57 (R u50 Z2493 50) 57),Z3689⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3908,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1213 u96 96),Z2049,(R u63 Z2808 63)⟩,⟨⟨(R u76 Z564 76),Z3988,(R u76 Z564 76),(R u76 Z564 76)⟩,(R u76 Z1421 76),Z2254,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u32 Z749 32),Z4086,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1590 32),Z2383,Z3519⟩,⟨Z1004,Z1847,Z2594,Z3737⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
