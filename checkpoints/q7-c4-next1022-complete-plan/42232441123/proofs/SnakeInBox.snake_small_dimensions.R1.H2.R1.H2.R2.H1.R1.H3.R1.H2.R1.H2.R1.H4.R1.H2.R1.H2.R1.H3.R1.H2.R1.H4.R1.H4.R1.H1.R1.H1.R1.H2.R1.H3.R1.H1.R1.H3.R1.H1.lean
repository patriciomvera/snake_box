import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2457642 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (lf 12819243183) (lf 8707854109071898132676) (lf 15772442787)) (node (node (lf 118208171532435) (lf 3359103) (lf 118208171532435) (lf 118208171532435)) (lf 101717107957927) (lf 117112149942421) (lf 15906726061)) (node (node (lf 10805829783) (lf 2064508) (lf 10805829783) (lf 10805829783)) (lf 139100905971885) (lf 1008925627905638600) (lf 16443416757)) (node (lf 1035927981531652258) (lf 127007486189767) (lf 53332690001999) (lf 17249050873))) (node (node (node (lf 385055) (lf 3359063) (lf 385055) (lf 385055)) (lf 3959857203) (lf 16040714443) (lf 131407143526599)) (node (node (lf 10404224882845128286226) (lf 128654135607336) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639543) (lf 52232641470487) (lf 16040943791)) (node (node (lf 15033704606) (lf 136353669906516) (lf 15033704606) (lf 15033704606)) (lf 140200551866551) (lf 999920078253867210) (lf 8389615675)) (node (lf 828759099802157192) (lf 114912455614601) (lf 140202833862815) (lf 3547567))) (node (node (node (lf 12013707411) (lf 3391845) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 1008921229322191048) (lf 1925227)) (node (node (lf 1286173) (lf 139650057355316) (lf 1286173) (lf 1286173)) (lf 33539064487979) (lf 999917328870719638) (lf 16040960177)) (node (node (lf 29139809902627) (lf 126458870415456) (lf 29139809902627) (lf 29139809902627)) (lf 13356277955) (lf 68725987057749) (lf 141304224653533)) (node (lf 129205167022243) (lf 120410416455883) (lf 53332690051105) (lf 3375385))) (node (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (lf 134702859493557) (lf 14430134467) (lf 131407411962027)) (node (node (lf 12684861589) (lf 117660227125306) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 5973385289) (lf 811091)) (node (lf 56628540153895) (lf 117111478853827) (lf 123709890928845) (lf 14093884496544365527102)) (node (lf 15906218155) (lf 7315497035) (lf 9445746397715736690848) (lf 3391797)))) (node (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (lf 16040452267) (lf 7449747535) (lf 811045)) (node (node (lf 117658348609682) (lf 3473791) (lf 117658348609682) (lf 117658348609682)) (lf 105015642841239) (lf 119311307415701) (lf 16980484269)) (node (node (lf 12819095707) (lf 119860189937736) (lf 12819095707) (lf 12819095707)) (lf 1135011022429913244) (lf 1794139) (lf 141303956283609)) (node (lf 101716168335525) (lf 127008023044291) (lf 69825498701855) (lf 1157564759124410592))) (node (node (node (lf 1695903) (lf 3359067) (lf 1695903) (lf 1695903)) (lf 3691405347) (lf 8781650092566125297862) (lf 130857387704486)) (node (node (lf 120407194837147) (lf 100067638165556) (lf 120407194837147) (lf 120407194837147)) (lf 8120639529) (lf 12617969311018801217558) (lf 17114718415)) (node (node (lf 2886000675) (lf 123159664394326) (lf 2886000675) (lf 2886000675)) (lf 140200551833759) (lf 999919527894007962) (lf 8255266907)) (node (lf 58827831861283) (lf 119310502109321) (lf 140202699612367) (lf 3195149))) (node (node (node (lf 12013756563) (lf 3359083) (lf 12013756563) (lf 12013756563)) (lf 11363464596172608782372) (lf 5704933443) (lf 109412288176133265261609034)) (node (node (lf 6241361947) (lf 116560447045686) (lf 6241361947) (lf 6241361947)) (lf 94905178115550791936065562) (lf 66526426882133) (lf 17248919761)) (node (node (lf 3020234789) (lf 139653010145376) (lf 3020234789) (lf 3020234789)) (lf 13624729795) (lf 68725718556749) (lf 139104127525053)) (node (lf 1053944578930204834) (lf 129207314784459) (lf 123710025212121) (lf 3195163))) (node (node (node (lf 954862087519248530) (lf 3449251) (lf 954862087519248530) (lf 954862087519248530)) (lf 9002857885867424759972) (lf 8043744303020015894674) (lf 1071986469458690218)) (node (node (lf 1302559) (lf 128655343566906) (lf 1302559) (lf 1302559)) (lf 33539064504365) (lf 8120967257) (lf 2007267)) (node (lf 96218610196643) (lf 116561655931074) (lf 139103322218653) (lf 140203773386943)) (node (lf 12684992677) (lf 7315497029) (lf 876643) (lf 3522869)))) (node (node (node (node (lf 145140367032329) (lf 3178833) (lf 145140367032329) (lf 145140367032329)) (lf 8781505959783715651750) (lf 7449731143) (lf 892997)) (node (node (lf 2214780937) (lf 102265856147496) (lf 2214780937) (lf 2214780937)) (lf 828762948696850582) (lf 134705007206549) (lf 69826438324303)) (node (node (lf 14966841503) (lf 136352864600136) (lf 14966841503) (lf 14966841503)) (lf 69823216705591) (lf 104576584825608357357961242) (lf 140754200461528)) (node (lf 101716705222821) (lf 1035945575462789314) (lf 123710025195735) (lf 3219847))) (node (node (node (lf 1543675923) (lf 3277149) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 1513254010252525640) (lf 991335)) (node (node (lf 102815008776339) (lf 116560312827956) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280873) (lf 122610110881991) (lf 131407411994799)) (node (node (lf 15235063971) (lf 138552827412566) (lf 15235063971) (lf 15235063971)) (lf 1144019321196232862) (lf 68725987057755) (lf 68726792364093)) (node (lf 102816082665643) (lf 972888033719779464) (lf 9371954918371161194702) (lf 3326221))) (node (node (node (lf 3556941843) (lf 3309935) (lf 3556941843) (lf 3556941843)) (lf 103916265447603) (lf 5839151123) (lf 109412288167125515646877738)) (node (node (lf 6241624093) (lf 126456051843126) (lf 6241624093) (lf 6241624093)) (lf 103916399648923) (lf 6510288983) (lf 140753462198448)) (node (node (lf 95119098552483) (lf 139653412798566) (lf 95119098552483) (lf 95119098552483)) (lf 15235375299) (lf 123709890977997) (lf 1153060608667254972)) (node (lf 4094009387) (lf 129207314768067) (lf 141302345490641) (lf 3195173))) (node (node (node (lf 5838659603) (lf 3219847) (lf 5838659603) (lf 5838659603)) (lf 9002857885867424645268) (lf 12544200349672429731908) (lf 1941613)) (node (node (lf 6375612447) (lf 1638472) (lf 6375612447) (lf 6375612447)) (lf 68723570810925) (lf 136903762043093) (lf 1859763)) (node (lf 127005338443943) (lf 56630687899719) (lf 8265136760400524181660) (lf 1153061708313116862)) (node (lf 1433647) (lf 14832738507) (lf 6913024067) (lf 3506487)))) (node (node (node (node (lf 1417373) (lf 3391829) (lf 1417373) (lf 1417373)) (lf 11879686313) (lf 14966989007) (lf 7449927751)) (node (node (lf 1269787) (lf 117659019165736) (lf 1269787) (lf 1269787)) (lf 3825655861) (lf 9002984002601856041108) (lf 13503516619794991923246)) (node (node (lf 6509830173) (lf 119860995244116) (lf 6509830173) (lf 6509830173)) (lf 69823216672799) (lf 122610379350171) (lf 140754200232120)) (node (lf 828759099802173604) (lf 114912455614661) (lf 123710025162959) (lf 3416479))) (node (node (node (lf 3422773267) (lf 3440993) (lf 3422773267) (lf 3422773267)) (lf 12550856883) (lf 15101206735) (lf 6912811049)) (node (node (lf 837756402579759250) (lf 126455917625396) (lf 837756402579759250) (lf 837756402579759250)) (lf 136351858458792) (lf 999917878962176198) (lf 140203773452463)) (node (node (lf 12013887651) (lf 128657491050586) (lf 12013887651) (lf 12013887651)) (lf 5033730115) (lf 51133398294557) (lf 14020088513050138345532)) (node (lf 129205167038635) (lf 58829979623499) (lf 9371954918370892693662) (lf 3260687))) (node (node (node (lf 5704687637) (lf 3424627) (lf 5704687637) (lf 5704687637)) (lf 103915996995733) (lf 14698586323) (lf 130307900334283)) (node (node (lf 14832345243) (lf 139650191573046) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 53332287332425) (lf 140753327751344)) (node (node (lf 94569275629730) (lf 138555109113976) (lf 94569275629730) (lf 94569275629730)) (lf 46734412161093) (lf 139103053766869) (lf 1720444884832075870)) (node (lf 7315365933) (lf 1053962173398212802) (lf 9445746397716005191888) (lf 3260715))) (node (node (node (lf 47832446984211) (lf 3441021) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579666835947542) (lf 12544200349672429617172) (lf 8389501005)) (node (node (lf 4228112407) (lf 1835104) (lf 4228112407) (lf 4228112407)) (lf 103916399665309) (lf 123709622493385) (lf 16712114389)) (node (lf 127005875298467) (lf 113812943986883) (lf 9298167940976408625308) (lf 141304359002337)) (node (lf 7449468967) (lf 15906513101) (lf 15772475619) (lf 3440955))))) (node (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (lf 16040468655) (lf 1695823) (lf 1053968771877191842)) (node (node (lf 118209782145171) (lf 3383707) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091751) (lf 121510599237829) (lf 139104127639757)) (node (node (lf 12819112095) (lf 2080894) (lf 12819112095) (lf 12819112095)) (lf 139100905971869) (lf 1117012018962530504) (lf 1135043461982617780)) (node (lf 1384489) (lf 127008023060679) (lf 69825498701911) (lf 141304224751841))) (node (node (node (lf 647199) (lf 3408215) (lf 647199) (lf 647199)) (lf 3557187619) (lf 14966972615) (lf 131407143526567)) (node (node (lf 10404368998033204142098) (lf 136350717116456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825639465) (lf 47834326425623) (lf 17114718439)) (node (node (lf 15033704604) (lf 138552693194836) (lf 15033704604) (lf 15033704604)) (lf 140200551866543) (lf 999920078253867162) (lf 8523833451)) (node (lf 1400875) (lf 119310502125705) (lf 122610245099727) (lf 3383707))) (node (node (node (lf 10403111059) (lf 3424613) (lf 10403111059) (lf 10403111059)) (lf 6863008549520194945170) (lf 1728595) (lf 59930565173323)) (node (node (lf 2214830107) (lf 102266795671606) (lf 2214830107) (lf 2214830107)) (lf 34638576115739) (lf 1777753) (lf 17248936145)) (node (node (lf 2751766563) (lf 128657893703776) (lf 2751766563) (lf 2751766563)) (lf 13624713411) (lf 53332555767837) (lf 141304224653501)) (node (lf 837765199746654370) (lf 129206509478091) (lf 12986944728738600517712) (lf 3424537))) (node (node (node (lf 117110136348821) (lf 3375481) (lf 117110136348821) (lf 117110136348821)) (lf 101716973625493) (lf 14430134419) (lf 131407411765419)) (node (node (lf 14832345237) (lf 119859250413626) (lf 14832345237) (lf 14832345237)) (lf 846779546229620890) (lf 8120901717) (lf 811059)) (node (lf 56628540137507) (lf 117111747289283) (lf 139103322218709) (lf 141304358887647)) (node (lf 11879686309) (lf 5436448837) (lf 9445746396616225063072) (lf 3424565)))) (node (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (lf 12819226791) (lf 5302214727) (lf 7315677253)) (node (node (lf 117659959222418) (lf 3506559) (lf 117659959222418) (lf 117659959222418)) (lf 105015642742935) (lf 134704738771093) (lf 1135037413930401964)) (node (node (lf 14966579355) (lf 123158724870216) (lf 14966579355) (lf 14966579355)) (lf 1135011022429847708) (lf 52233044189259) (lf 141303956283577)) (node (lf 92919941079177) (lf 127008023109831) (lf 69825364451415) (lf 3162371))) (node (node (node (lf 1695919) (lf 3391835) (lf 1695919) (lf 1695919)) (lf 3691405331) (lf 1712209) (lf 127008761233574)) (node (node (lf 102814874558611) (lf 102266661453876) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974313) (lf 12617996333166656798742) (lf 17114718383)) (node (node (lf 11208532131) (lf 126458199326806) (lf 11208532131) (lf 11208532131)) (lf 860289795624386718) (lf 1810525) (lf 8255266875)) (node (lf 10994520702001000833058) (lf 119311039013001) (lf 140202699612319) (lf 3244301))) (node (node (node (lf 14161240211) (lf 3391851) (lf 14161240211) (lf 14161240211)) (lf 11363464596172608782356) (lf 5704933395) (lf 109412288176133265261609002)) (node (node (lf 4093911069) (lf 117659958689846) (lf 4093911069) (lf 4093911069)) (lf 105016045559979) (lf 5973401685) (lf 17248919729)) (node (node (lf 3557105701) (lf 128658296356966) (lf 3557105701) (lf 3557105701)) (lf 14161600707) (lf 68725718556701) (lf 1153060609204256988)) (node (lf 1053944579064422562) (lf 120410416439491) (lf 141302345490653) (lf 3244315))) (node (node (node (lf 116560313417877) (lf 3506553) (lf 116560313417877) (lf 116560313417877)) (lf 9002857885867424759956) (lf 1744981) (lf 1071986469458493610)) (node (node (lf 2214846491) (lf 136351925076026) (lf 2214846491) (lf 2214846491)) (lf 33539064504349) (lf 8120901705) (lf 2007251)) (node (lf 100616656707747) (lf 116561924366530) (lf 139103053717709) (lf 140754603065566)) (node (lf 15906218149) (lf 7315628109) (lf 811075) (lf 3359031)))) (node (node (node (node (lf 1376393) (lf 3211601) (lf 1376393) (lf 1376393)) (lf 167129056133164) (lf 7449862223) (lf 565285)) (node (node (lf 10330428900450144256008) (lf 1376296) (lf 10330428900450144256008) (lf 10330428900450144256008)) (lf 855785096552431766) (lf 9003002018649834406084) (lf 69826438324271)) (node (node (lf 8191210140627843104918) (lf 138551887888456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705583) (lf 104576584825608357357895706) (lf 140754200461496)) (node (lf 97318121808009) (lf 1035945575865450695) (lf 123710025195727) (lf 3227907))) (node (node (node (lf 1812111379) (lf 3318163) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 114912858317001) (lf 843849)) (node (node (lf 120407194820755) (lf 117659824472116) (lf 120407194820755) (lf 120407194820755)) (lf 101717040857256) (lf 122610110881943) (lf 140203773485263)) (node (node (lf 11476983971) (lf 139652339056726) (lf 11476983971) (lf 11476983971)) (lf 1144019320927797406) (lf 53332555816989) (lf 1711436586065690716)) (node (lf 129204361732267) (lf 972891882211819656) (lf 8265145767599913156766) (lf 3162383))) (node (node (node (lf 46732801122323) (lf 3482023) (lf 46732801122323) (lf 46732801122323)) (lf 101716973740197) (lf 6107586627) (lf 109412288176132714901618730)) (node (node (lf 10805813403) (lf 128655075131446) (lf 10805813403) (lf 10805813403)) (lf 103916399583387) (lf 66526426882121) (lf 130857723101360)) (node (node (lf 99517145063587) (lf 136355146301546) (lf 99517145063587) (lf 99517145063587)) (lf 8338874188302428700867) (lf 139103322218715) (lf 1139544861982818492)) (node (lf 7315234859) (lf 981897982156300482) (lf 123709890961617) (lf 3211559))) (node (node (node (lf 3691241495) (lf 3375485) (lf 3691241495) (lf 3691241495)) (lf 1499191) (lf 12544200349672429731860) (lf 8389501035)) (node (node (lf 2080595991) (lf 1736788) (lf 2080595991) (lf 2080595991)) (lf 68723570810909) (lf 123709622509769) (lf 1728691)) (node (lf 127005875314855) (lf 56630687883331) (lf 9298167940976811344028) (lf 140203706269886)) (node (lf 3154468903) (lf 15906480331) (lf 6913024035) (lf 3522871)))) (node (node (node (node (lf 1679517) (lf 3424597) (lf 1679517) (lf 1679517)) (lf 97318457409704) (lf 16040730831) (lf 61029808365639)) (node (node (lf 50031738724379) (lf 119858042454056) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136309) (lf 9003002017000365523092) (lf 16040943847)) (node (node (lf 1297089471455674396) (lf 123159530176596) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 11732412989545260630046) (lf 121510733439179) (lf 8523849851)) (node (lf 792726454291169416) (lf 119310502125765) (lf 140202833862871) (lf 3449251))) (node (node (node (lf 5570256915) (lf 3490145) (lf 5570256915) (lf 5570256915)) (lf 12282388643) (lf 14027432137) (lf 991305)) (node (node (lf 981871590655615122) (lf 128654940913716) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 999917878962176150) (lf 9372022478413690945710)) (node (node (lf 15235113123) (lf 136354072559706) (lf 15235113123) (lf 15235113123)) (lf 5033746499) (lf 68725718605901) (lf 1711436585126035516)) (node (lf 102816082649251) (lf 58829979639883) (lf 9371950412022486253726) (lf 3293455))) (node (node (node (lf 46732801187861) (lf 3473779) (lf 46732801187861) (lf 46732801187861)) (lf 99517816152213) (lf 14295916739) (lf 130307900334251)) (node (node (lf 10805813397) (lf 1523770) (lf 10805813397) (lf 10805813397)) (lf 102816351084699) (lf 66526963769429) (lf 1007715)) (node (node (lf 98967590576290) (lf 139654620758136) (lf 98967590576290) (lf 98967590576290)) (lf 5704851525) (lf 121510733455517) (lf 1720444884832075838)) (node (lf 11879686315) (lf 5436448843) (lf 8302034753247350751392) (lf 3309867))) (node (node (node (lf 47832447049751) (lf 3473789) (lf 47832447049751) (lf 47832447049751)) (lf 11437233557518980268054) (lf 119311307530389) (lf 8389500973)) (node (node (lf 6375596055) (lf 1884262) (lf 6375596055) (lf 6375596055)) (lf 139100906021045) (lf 136904298930389) (lf 16712114357)) (node (lf 127005875364007) (lf 118210990497987) (lf 1826911) (lf 17249067257)) (node (lf 7449600047) (lf 14832738501) (lf 15504007363) (lf 3522875))))) (node (node (node (node (node (lf 141841429446674) (lf 3178821) (lf 141841429446674) (lf 141841429446674)) (lf 11745452199) (lf 5436465223) (lf 893027)) (node (node (lf 118209782210711) (lf 3408255) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091735) (lf 134705007239381) (lf 139104127639725)) (node (node (lf 14966595743) (lf 116561655005256) (lf 14966595743) (lf 14966595743)) (lf 851282596235411612) (lf 1117015867454570696) (lf 2039929)) (node (lf 89462576903014139050622984) (lf 118211393151171) (lf 53332690001951) (lf 17249050849))) (node (node (node (lf 148439304618014) (lf 3424599) (lf 148439304618014) (lf 148439304618014)) (lf 3557187603) (lf 16040714439) (lf 131407143297191)) (node (node (lf 87421711769747) (lf 138549740404776) (lf 87421711769747) (lf 87421711769747)) (lf 66524279119913) (lf 12617996333166656897094) (lf 16040911055)) (node (node (lf 1335331) (lf 139652204838996) (lf 1335331) (lf 1335331)) (lf 140200551866527) (lf 999920078253801626) (lf 8523833435)) (node (lf 58827831877675) (lf 119311039013061) (lf 140202699612375) (lf 3227913))) (node (node (node (lf 12013723795) (lf 3457381) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 5839167571) (lf 59930565173291)) (node (node (lf 1946378261) (lf 1490998) (lf 1946378261) (lf 1946378261)) (lf 94905178124558541550665770) (lf 53332287348821) (lf 17248936113)) (node (node (lf 3557072931) (lf 136354475212896) (lf 3557072931) (lf 3557072931)) (lf 14161584323) (lf 68725987057741) (lf 141304224522429)) (node (lf 1053937981860438178) (lf 120410282221763) (lf 12986944728738600517664) (lf 3490073))) (node (node (node (lf 98966516703378) (lf 3408249) (lf 98966516703378) (lf 98966516703378)) (lf 103915996881045) (lf 14698569923) (lf 129207851638955)) (node (node (lf 14832607389) (lf 123157785346106) (lf 14832607389) (lf 14832607389)) (lf 855786745484361882) (lf 66526963769417) (lf 679987)) (node (lf 56628540203047) (lf 117111747322053) (lf 123709890928797) (lf 141304358887615)) (node (lf 12685025453) (lf 7315529805) (lf 1859683) (lf 3473717)))) (node (node (node (node (lf 13020446866) (lf 3162443) (lf 13020446866) (lf 13020446866)) (lf 16040452263) (lf 6375989323) (lf 7315677221)) (node (node (lf 117659959279767) (lf 98967321215016) (lf 117659959279767) (lf 117659959279767)) (lf 855785096552530086) (lf 134705007206597) (lf 1957999)) (node (node (lf 12819095703) (lf 126457259802696) (lf 12819095703) (lf 12819095703)) (lf 1135011022027194524) (lf 51133398278171) (lf 136905641107641)) (node (lf 101716705222823) (lf 963883583378350274) (lf 69825364418639) (lf 3187075))) (node (node (node (lf 13825851550) (lf 3440987) (lf 13825851550) (lf 13825851550)) (lf 3959840803) (lf 53331750412361) (lf 130857387475110)) (node (node (lf 120407060603027) (lf 1474612) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297269) (lf 12617996332616565440534) (lf 140203773485287)) (node (node (lf 11476967587) (lf 128657222615126) (lf 11476967587) (lf 11476967587)) (lf 1144019321196298414) (lf 53332555817045) (lf 8255135803)) (node (lf 10994736874783114616866) (lf 972891882211819716) (lf 140202699579599) (lf 3260685))) (node (node (node (lf 7748434236364146507923) (lf 3457387) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363446580124630417428) (lf 6107619411) (lf 109411845445267746617638954)) (node (node (lf 4093878293) (lf 119858981978166) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 53332287348809) (lf 15906513073)) (node (node (lf 3557138469) (lf 136354877866086) (lf 3557138469) (lf 3557138469)) (lf 15235342531) (lf 105180088500219139439820828) (lf 1153060609204256956)) (node (lf 1417261) (lf 129206509461699) (lf 123710025179345) (lf 3277083))) (node (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (lf 9002839869819446395028) (lf 46734814781461) (lf 1062978719843958954)) (node (node (lf 2214846487) (lf 138550948364346) (lf 2214846487) (lf 2214846487)) (lf 68723570860085) (lf 123709622509781) (lf 2007219)) (node (lf 127004935774371) (lf 1630279) (lf 139103053717661) (lf 140754603065534)) (node (lf 15906349229) (lf 14027432139) (lf 811043) (lf 3408183)))) (node (node (node (node (lf 1638537) (lf 3342673) (lf 1638537) (lf 1638537)) (lf 11879702701) (lf 14027448523) (lf 1603340847549022244)) (node (node (lf 10330573028833030750228) (lf 109962437656616) (lf 10330573028833030750228) (lf 10330573028833030750228)) (lf 855784546461073558) (lf 8117540287063797563540) (lf 69826438291535)) (node (node (lf 1318945) (lf 139651399532616) (lf 1318945) (lf 1318945)) (lf 69823216705567) (lf 104576584825607806998102042) (lf 1153058410180837560)) (node (lf 101716705222793) (lf 1035945575865442498) (lf 140202833862875) (lf 3326211))) (node (node (node (lf 1812127763) (lf 3375457) (lf 1812127763) (lf 1812127763)) (lf 12148170915) (lf 14027448525) (lf 843817)) (node (node (lf 120409073901723) (lf 119858847760436) (lf 120409073901723) (lf 120409073901723)) (lf 136351858475188) (lf 122609976631447) (lf 140203773485231)) (node (node (lf 12013854883) (lf 123159932829786) (lf 12013854883) (lf 12013854883)) (lf 1597507) (lf 51133398294605) (lf 1711436586065690684)) (node (lf 102815948431523) (lf 972891882211803272) (lf 9371954918371161194654) (lf 3211535))) (node (node (node (lf 3557007381) (lf 3359091) (lf 3557007381) (lf 3557007381)) (lf 101716973740181) (lf 6107586579) (lf 131407546245323)) (node (node (lf 10537361557) (lf 136351656640566) (lf 10537361557) (lf 10537361557)) (lf 105015911276715) (lf 5973401673) (lf 1153052362329948336)) (node (node (lf 99517413499043) (lf 138554169589866) (lf 99517413499043) (lf 99517413499043)) (lf 1613893) (lf 123709890977949) (lf 2089087)) (node (lf 4094009381) (lf 1053955576194228418) (lf 123709890961569) (lf 3457321))) (node (node (node (lf 5838725143) (lf 3391869) (lf 5838725143) (lf 5838725143)) (lf 34638307680279) (lf 12544182333624451366932) (lf 68726792478797)) (node (node (lf 4228112411) (lf 1753174) (lf 4228112411) (lf 4228112411)) (lf 11658617006051033448476) (lf 136904298930391) (lf 134155586912434)) (node (lf 100617059360931) (lf 56630687948871) (lf 9298167940976811278492) (lf 141304359002361)) (node (lf 4228243499) (lf 14027432133) (lf 7181459523) (lf 3359035)))) (node (node (node (node (lf 1679533) (lf 3490133) (lf 1679533) (lf 1679533)) (lf 1466419) (lf 13893198023) (lf 61029808136231)) (node (node (lf 50031738740763) (lf 123156577386536) (lf 50031738740763) (lf 50031738740763)) (lf 3825655849) (lf 9003002018649834291348) (lf 17114718443)) (node (node (lf 123705863954589) (lf 126458065109076) (lf 123705863954589) (lf 123705863954589)) (lf 105015911309487) (lf 121510733373595) (lf 8389615723)) (node (lf 828755251310133384) (lf 110514274869385) (lf 123710025162911) (lf 3482023))) (node (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 15101206733) (lf 991273)) (node (node (lf 981886983952629915) (lf 136351522422836) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638710399019) (lf 972895731106496662) (lf 17248936173)) (node (node (lf 8338730055520019054755) (lf 138553095848026) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6644359235) (lf 68725718605853) (lf 141304224719085)) (node (lf 129204361715875) (lf 58829979607107) (lf 1843297) (lf 3326223))) (node (node (node (lf 99516339626131) (lf 3506547) (lf 99516339626131) (lf 99516339626131)) (lf 103916265447589) (lf 14295916691) (lf 130307900137643)) (node (node (lf 12684894365) (lf 109963645616186) (lf 12684894365) (lf 12684894365)) (lf 855787295844221098) (lf 6510288981) (lf 1007699)) (node (node (lf 98967590600869) (lf 139654889193596) (lf 98967590600869) (lf 98967590600869)) (lf 5704884293) (lf 139103053766861) (lf 1720444884831944766)) (node (lf 11611234469) (lf 5167996997) (lf 9445746397716005191840) (lf 3309873))) (node (node (node (lf 10256777044239291965458) (lf 3506557) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11437260579666835849238) (lf 121510330785989) (lf 16980484331)) (node (node (lf 6375858207) (lf 1917034) (lf 6375858207) (lf 6375858207)) (lf 139100906021037) (lf 136903762026697) (lf 16980549845)) (node (lf 819750800968704162) (lf 127007083520195) (lf 53332690034775) (lf 141304358969569)) (node (lf 11879702699) (lf 15906480325) (lf 15504007331) (lf 3277117))))) (node (node (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (lf 12819226795) (lf 6376005711) (lf 811077)) (node (node (lf 100066162565266) (lf 3441023) (lf 100066162565266) (lf 100066162565266)) (lf 101717107859607) (lf 121510599237781) (lf 16980484301)) (node (node (lf 10671579287) (lf 117661166649416) (lf 10671579287) (lf 10671579287)) (lf 1135011022429913260) (lf 1117015867454554312) (lf 206716306915384)) (node (lf 97318121824421) (lf 127007486173379) (lf 69825498701903) (lf 17249018081))) (node (node (node (lf 1433759) (lf 3490135) (lf 1433759) (lf 1433759)) (lf 3959873587) (lf 16040845519) (lf 130857387704518)) (node (node (lf 102815008792731) (lf 139649252048936) (lf 102815008792731) (lf 102815008792731)) (lf 8120639541) (lf 12617996333166656897046) (lf 16040911023)) (node (node (lf 2885984291) (lf 119861129461846) (lf 2885984291) (lf 2885984291)) (lf 140200551833775) (lf 990912328639266970) (lf 8523833403)) (node (lf 58827831894059) (lf 114912455598217) (lf 122610245099679) (lf 3178765))) (node (node (node (lf 14161207443) (lf 3424615) (lf 14161207443) (lf 14161207443)) (lf 33538661834789) (lf 6107603027) (lf 61030076801099)) (node (node (lf 4093878299) (lf 109963377180726) (lf 4093878299) (lf 4093878299)) (lf 94905178124558541550665754) (lf 48934106603593) (lf 16040730801)) (node (node (lf 29140078370853) (lf 138553498501216) (lf 29140078370853) (lf 29140078370853)) (lf 15235326147) (lf 68725987057693) (lf 139104664395965)) (node (lf 1053944579064430763) (lf 129206375243971) (lf 12986944728738332016672) (lf 3162395))) (node (node (node (lf 116558702747794) (lf 3424633) (lf 116558702747794) (lf 116558702747794)) (lf 6936804533563976614036) (lf 14698569875) (lf 1071986469458690250)) (node (node (lf 8117414157133615939732) (lf 126456320278586) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 6510288969) (lf 1666398938913718322)) (node (lf 10847144907794660253730) (lf 112163609419970) (lf 139103322218701) (lf 141304358756543)) (node (lf 15906250925) (lf 6241755205) (lf 843875) (lf 3506485)))) (node (node (node (node (lf 4899282953) (lf 3195211) (lf 4899282953) (lf 4899282953)) (lf 16040583343) (lf 7449731147) (lf 6644342821)) (node (node (lf 2214780949) (lf 100066832859176) (lf 2214780949) (lf 2214780949)) (lf 855785096552530070) (lf 121510330671253) (lf 69826438324327)) (node (node (lf 14966579351) (lf 128656283091016) (lf 14966579351) (lf 14966579351)) (lf 1564735) (lf 104576584825608357357961290) (lf 141303956054201)) (node (lf 101716168335497) (lf 1035941177416278210) (lf 69825364418591) (lf 3195139))) (node (node (node (lf 1204243) (lf 3490139) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 53331750395977) (lf 1071983720075411622)) (node (node (lf 120409073885339) (lf 109963242962996) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297257) (lf 119311441748167) (lf 131407411994831)) (node (node (lf 12013838499) (lf 136353804124246) (lf 12013838499) (lf 12013838499)) (lf 1144019321196298398) (lf 53332555817037) (lf 2072701)) (node (lf 96218878664867) (lf 936859236700815496) (lf 140202699579551) (lf 3293453))) (node (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 11363464594523139899412) (lf 5839151171) (lf 109412288176133265261412394)) (node (node (lf 6241361941) (lf 123157516910646) (lf 6241361941) (lf 6241361941)) (lf 103916399648939) (lf 66526963769431) (lf 140753462198480)) (node (node (lf 10773132750418941878306) (lf 138553901154406) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 14161633475) (lf 123709890978005) (lf 1153060609204125884)) (node (lf 3020251173) (lf 129207314800843) (lf 141302345490649) (lf 3211553))) (node (node (node (lf 3691175955) (lf 3187075) (lf 3691175955) (lf 3691175955)) (lf 9002857884217955877012) (lf 51132995510293) (lf 1071985919098699946)) (node (node (lf 4228128799) (lf 139650460008506) (lf 4228128799) (lf 4228128799)) (lf 68723570860077) (lf 119311441764553) (lf 1859795)) (node (lf 100617059377319) (lf 47833655337027) (lf 9298167940976811344076) (lf 140754602934462)) (node (lf 8707709976289488486564) (lf 13758980293) (lf 7181492323) (lf 3424567)))) (node (node (node (node (lf 147339658756124) (lf 3375445) (lf 147339658756124) (lf 147339658756124)) (lf 11879702697) (lf 14027448519) (lf 1892455)) (node (node (lf 10330573028833030750216) (lf 116559507521576) (lf 10330573028833030750216) (lf 10330573028833030750216)) (lf 1515577) (lf 9003002018649834406036) (lf 69826438291503)) (node (node (lf 6509830175) (lf 117661971955796) (lf 6509830175) (lf 6509830175)) (lf 69823216672815) (lf 122610379350219) (lf 136905573990584)) (node (lf 6789194545579406164104) (lf 1646665) (lf 123710025195679) (lf 3350935))) (node (node (node (lf 3422740499) (lf 3408225) (lf 3422740499) (lf 3422740499)) (lf 12148170899) (lf 14027448521) (lf 8121016361)) (node (node (lf 120409073868947) (lf 123157382692916) (lf 120409073868947) (lf 120409073868947)) (lf 136351858475176) (lf 122609976533143) (lf 140203773452495)) (node (node (lf 15235080355) (lf 126458467762266) (lf 15235080355) (lf 15235080355)) (lf 4765294659) (lf 68725718605909) (lf 1711436586065559612)) (node (lf 129204227498147) (lf 1663051) (lf 9371954918371161129118) (lf 3244303))) (node (node (node (lf 5704491029) (lf 3391859) (lf 5704491029) (lf 5704491029)) (lf 103915996995749) (lf 14430150867) (lf 131407546245291)) (node (node (lf 12684861595) (lf 138550679928886) (lf 12684861595) (lf 12684861595)) (lf 105015911276699) (lf 8120901719) (lf 140753461969072)) (node (node (lf 99517413531813) (lf 139653681234026) (lf 99517413531813) (lf 99517413531813)) (lf 5704818755) (lf 121510733455565) (lf 69826438225983)) (node (lf 7315234853) (lf 1053962173398221003) (lf 123709622460577) (lf 3195179))) (node (node (node (lf 5838921751) (lf 3416479) (lf 5838921751) (lf 5838921751)) (lf 11437260579666835947558) (lf 12544200348022960848916) (lf 68726792478765)) (node (node (lf 6375596059) (lf 1785946) (lf 6375596059) (lf 6375596059)) (lf 103916399665325) (lf 136903762043081) (lf 16980582645)) (node (lf 127005338427555) (lf 12027736546106405347394) (lf 9298154428528259072156) (lf 17249067261)) (node (lf 7449468971) (lf 14832771277) (lf 7181459491) (lf 3391803)))) (node (node (node (node (lf 13691617436) (lf 3539285) (lf 13691617436) (lf 13691617436)) (lf 3691421747) (lf 14966972619) (lf 13208364209366475784230)) (node (node (lf 50031738707987) (lf 126455112319016) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136297) (lf 1761367) (lf 16040943823)) (node (node (lf 10805821596) (lf 128657088397396) (lf 10805821596) (lf 10805821596)) (lf 105015911309471) (lf 122610245001371) (lf 8389615707)) (node (lf 828759099802173576) (lf 119311039013063) (lf 140202833862863) (lf 3514795))) (node (node (node (lf 10403094675) (lf 3375461) (lf 10403094675) (lf 10403094675)) (lf 12550824099) (lf 15101206729) (lf 598057)) (node (node (lf 981886983818403986) (lf 138550545711156) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638710399003) (lf 999917878962077846) (lf 16040960209)) (node (node (lf 1351717) (lf 139652607492186) (lf 1351717) (lf 1351717)) (lf 6644392003) (lf 53332555767885) (lf 141304224719069)) (node (lf 129205167055019) (lf 12175256455500821782594) (lf 53332690051161) (lf 3277079))) (node (node (node (lf 117108525670547) (lf 3539315) (lf 117108525670547) (lf 117108525670547)) (lf 103916265447573) (lf 14698602707) (lf 131407411962059)) (node (node (lf 14832378013) (lf 116560715481146) (lf 14832378013) (lf 14832378013)) (lf 855787295844221082) (lf 66526426865737) (lf 1007667)) (node (lf 1368103) (lf 11953868503918762827842) (lf 139103053766813) (lf 1720444884026638398)) (node (lf 12684992683) (lf 6241755211) (lf 9445746397716005126304) (lf 3375413))) (node (node (node (lf 100615985488019) (lf 3539325) (lf 100615985488019) (lf 100615985488019)) (lf 11437260579116744491030) (lf 121510330785941) (lf 15906726093)) (node (node (lf 10805829787) (lf 2031736) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 136904298930377) (lf 16980549813)) (node (lf 1035923583082487970) (lf 118211393167559) (lf 69825498701915) (lf 17249067233)) (node (lf 11879702695) (lf 15906611405) (lf 15772442819) (lf 3277119))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x248449784c51289 0x136c264892892bf 0x245c267891a92c3 0x22b24afc95f12c2) (w 0x242a4b0c8c50536 0x241a269c4cf09a6 0x134e269892909ca 0x18aa4b1c15304d9)) (q (w 0x5b4315496582e6 0xd1c1a1866692cf 0x25ae3cd887892d3 0x1ed24b6c7b50049) (w 0x14012878f10e2 0x58e0b1816512df 0x1dcc39f82d90a45 0x1dba0b2c6eb0ed6))) (q (q (w 0x14a429082d90e7e 0x24d42d481650842 0x1bac39187291292 0x25c61e5835282cb) (w 0x25ce37586e906f2 0x12e24bac35b1215 0xc443ad49778706 0x2596378896492f3)) (q (w 0x14824bdc6fd0ea5 0x7a4bec3cf0b52 0x2042341c6850d06 0x1dd43b6497f90de) (w 0x25fe4bf87b29303 0x7a4c1c7750ed5 0x220c3f549858d12 0x1e2c43787a6930f)))) (q (q (q (w 0x262e0028989802e 0x17fc4c6c6010019 0x17fc1e8866c931f 0x1e2e3c580049323) (w 0x1ea24c9c683128d 0x1ed44cac0170f22 0x1ad4359802c932f 0x1c944cdc9491333)) (q (w 0x3405b80b1126a 0x19b433585ff0c02 0x267e1e4801e933b 0x1c944a3893505fa) (w 0x1ddc3a549a18e36 0x1ad433486e91347 0x251c3928949005a 0x19a24d2c9350e3e))) (q (q (w 0x3430089a78d3a 0xfc41e189a50162 0x35c17e801f078e 0x251c3928949133a) (w 0x1a0a4d2c9350e3e 0x1c944a38935015e 0x10844a4899d0e36 0x424107802d0d66)) (q (w 0x26ae19189489353 0xf3449a802d0e4a 0x1c6c4cd49ad87a2 0xf44341866f128e) (w 0x266e05a80af1322 0x263c0538683134d 0x1c7c4a387251292 0x19f43a949a7926a))))) (q (q (q (q (w 0x26b433749af8dda 0x263c4d782dd1352 0x36449a871f128e 0x19a24d3c9a70176) (w 0x8fc16e89a90cfa 0x1c7c4a389a7001a 0x26aa4d3c98f126a 0xf3c4a3802d0e36)) (q (w 0x26a4334866f0d06 0x266c006823f05ba 0x263c4d380b5015e 0x269e3bb874c9337) (w 0x251c34186690dd2 0x1c9438f89a91292 0x904055893505ba 0x264a4cdc99b016e))) (q (q (w 0x35c49a89a50e3e 0xfcc00f49939336 0x2696334866f03da 0x26844a386831339) (w 0x26944cc89490e36 0x264c05a80b7131e 0x149a4c9c99b01ae 0xbfc2af82e30de6)) (q (w 0x26824cdc66d0d06 0x267638d894705fe 0x8fc4d0c2410019 0xf444ce82e31353) (w 0x1c944a389351336 0x7a4cdc9930e36 0x251c4d5c2ff05fa 0xf1c4d7c9350e3e)))) (q (q (q (w 0xbfc34149b187a2 0x24d42d585289367 0x19b44d989470e3e 0x8fc120800d1362) (w 0xc9417082e50de6 0x26d64cd89491326 0xb419189a905c9 0x251c38f8935079e)) (q (w 0x19a44c989b31362 0x25244da89990cde 0x26b400649b19336 0xb8c170823f0482) (w 0x26d44cc866f1362 0x266e4c9899b1292 0xb41e183cf135d 0x26744a483250646))) (q (q (w 0x266c37882e305ca 0x16a429449ad9326 0x26cc4a3871f126a 0xc8c4cc802d0cd6) (w 0xb8c17286ef064a 0x26b44c9899b0de2 0x26c62ae801e935f 0x24d417f82fd0a4e)) (q (w 0x252438d8725128e 0x1bc417189ad135e 0x264e4c9899b0dde 0x266e23384650019) (w 0x7c4d6c55d0a4e 0x1c944a3893505fe 0xb4c0e081b90e36 0x5344c449af9326)))))) (q (q (q (q (q (w 0x1e8c40b4989800a 0x26de34e876c936b 0x17e437a49b98eee 0x1e643f0824a9377) (w 0x264c16589b8937b 0xb24dfc9af1292 0x14a44e0c5ab0b52 0x251c38f89351336)) (q (w 0xb4c4d78949137e 0xb4e4c981bf0382 0x251c4d6855f003d 0x149c4e089490e36) (w 0x1d343b382de935b 0x26be37486f10cb6 0x1d8c16f86ed0e99 0x199a4dfc6570ed2))) (q (q (w 0x26bc4df89c38cfa 0x1c9438f8949128e 0x7040dc89ad126a 0x26b61698993037e) (w 0x1cf6374873d0ccd 0x1cf43a9865b0de9 0xb5419289990ed6 0x1d4c32b87728e7b)) (q (w 0x1cf639e82df0dda 0x24d4392869d1291 0x26fe4d68529135f 0x252438f89a7128d) (w 0x26b429489350e4a 0x1d043b549c585a6 0x1c7c4a3873d138a 0x14a449a87251292)))) (q (q (q (w 0x26fc4c982d3135a 0x271439f876a938b 0x25244a3873d137e 0x14a449a87250e3e) (w 0xb4e1698993135a 0xb4c4c982d91371 0x1cfe4ba891a8e7b 0x14844bac3ff0ccd)) (q (w 0x27044cc898f003e 0x24d405a80b7015e 0x6e439e89470e3e 0x1cf61698993037e) (w 0x199c2ae84270a41 0xb44c78683003e 0x24d405a80b7015e 0x252438d8725128e))) (q (q (w 0x6fc0dc82d30e7a 0x266c4d742d39326 0x1cf64c981c105a6 0x9da4c7c9b51041) (w 0x1dc13c49ad82c2 0x21163ce8844935f 0x1c7c4a3873d1385 0xb4c377899b126a)) (q (w 0x148a169c9930382 0x2704006873d816e 0x1c7c4a4893507a2 0x264c0df81c10e36) (w 0x44429149b585a6 0x39416f49b985be 0x2dc1208325137f 0x34016801f136a))))) (q (q (q (q (w 0xf441e783c91336 0x1c6c38f8949126a 0x264c0df81c10372 0x1ddc3b649b585a6) (w 0x26d44a38663138b 0x1daa4e3c99305a6 0xb420f89c98eee 0x198c0df89c7064a)) (q (w 0x26d44a3899305a6 0x9042af89b8938f 0x34016801f016e 0xf441e783c91336) (w 0x6e4392899d126a 0xb4c4c981bf0382 0x1bd2169c9b5128e 0x16bc3b9499388ba))) (q (q (w 0x271c4a4499d864a 0x13c23942d385a6 0x1ec03c8162936b 0x272e43b8864938f) (w 0x1ddc4e6c6a90ed5 0x251c3918949139f 0xc8c01689c10e3a 0x24d43918949064a)) (q (w 0x274616989430e52 0x2d40168165134d 0xb7416f81e10362 0xbf4391894913a2) (w 0x24d42ae855f003e 0x250c38e89470e52 0x1ddc3b7416585a6 0xf2c29482d713a3)))) (q (q (q (w 0x251c39189490b52 0x250c39489350e3a 0x8fc00686f305a6 0x25220b2c1650482) (w 0x1c744a387230eee 0xb24e9c2d31286 0x275e19289d58646 0x14644ecc1b105c1)) (q (w 0x274c3b749db9382 0xbf40b289d713b6 0x24d42ae855f003e 0x252438e89470e52) (w 0x59616989430e46 0x252438e89d1128d 0x274e16989430e46 0x276e37982d10a45))) (q (q (w 0x1d3a4eec3f30e95 0x148429286eb059a 0x274c3b289d70842 0x1c744a38729126a) (w 0xb4c4a187231292 0x1bb416e416582ca 0x59435589c093a7 0x1c8c4a48729126a)) (q (w 0x27120b2c2d31286 0x24d40b289c10646 0x251c39189490e52 0x277e16989430e3a) (w 0x25244ef81651391 0x250c38e89470e46 0x1dec3b5416585a6 0x277e107802c85a7))))))) (q (q (q (q (q (q (w 0x212643988831091 0x27862f486730c91 0x19ba4f1c6fb0de9 0x70433749e58d36) (w 0x27a6212802c93cf 0x10944ef49eb8d72 0x2034437880493db 0x115c27884ba900b)) (q (w 0x1e3c2f5800493df 0xfc44ee47918f22 0x884176824893bb 0x1f6642787d893e3) (w 0x1bbc25e49f38f9a 0x27d61c184f70c56 0x13d44fbc7870e21 0x8c4156829093f3))) (q (q (w 0x272e4e587e093f7 0x27f622b84ef0979 0x1edc404c8611011 0x28061c1862a93ff) (w 0x2094501c869110d 0x281e2528761140b 0x1fd2504c38313f9 0x282e16287f58f46)) (q (w 0x1cda506c4fb0e21 0x16942604a0f8a62 0x284e44188809423 0xac438b4a1590c6) (w 0x21dc40c4a178df6 0x286e41e87e69433 0x287e1268a1d903a 0xa423cfc79f1039)))) (q (q (q (w 0x1c1a510c2310556 0x21943834a23942a 0x20643ccc799144b 0x1e863d087e89033) (w 0x14a23f4c54f0a45 0x1e643f04a2787a2 0x1e8c440875a8f33 0x1e663cc82489453)) (q (w 0x18a23f4c4590fd1 0x169c2604a2b8d1a 0x13b42cd84ba945b 0x15ec25d4a2f88ae) (w 0x28ce2bf875c9463 0x1c4251ac9870fbd 0x13c43884a3789ee 0x1c5a51dc6f91473))) (q (q (w 0x1c4251ec6fb055a 0x13c438b4a3f8df2 0x21dc43a4a418df2 0x1db2522c8651487) (w 0x22043ac4a478d46 0xd8c24948818f46 0x168c1e785289493 0x1f7c44188549497)) (q (w 0x1e743ea4a4d8dce 0x8c4156828e8f3b 0x293e22284748fab 0x1c5a528c59f139d) (w 0x1bec3894a5389f6 0xbec16f4a55855a 0x1294208875894af 0x296e27e871694b3))))) (q (q (q (q (w 0x1ed43e4c8710f91 0xb7a52ec0250146 0x104c3ad4a5f8466 0x4441994a618eba) (w 0x299637b871094c7 0x219a3e3c86f0f8d 0xd94249479b8f36 0x299e347861e90cf)) (q (w 0x285a501ca030eb5 0x20f43e24a6989e2 0x210643b88408f8b 0x1f82535c5910975) (w 0x10243ac47e190ee 0xab437d87148813 0x29b629885c48e2b 0x2882537c20b0059))) (q (q (w 0xe0c3134a2182e6 0x29ce35b876a94e3 0x109436b4a758b5a 0x29e637c89f694ef) (w 0xb7a53dc5830eb9 0x18a253ec2390642 0x1be452d4a7f82e6 0x2a0e4b5881a9503)) (q (w 0x26124b5c96b0fc5 0x130c38849858d0e 0x2a1e1578716950b 0xb9234ac6950eb1) (w 0xd041c74a89816e 0x2a3614b87129517 0x19a2535c45f14d5 0xbb41634a8f8de2)))) (q (q (q (w 0x943cb87bc9523 0x101e20384088f2f 0x102603080b70099 0xc6c3dc884f0ffd) (w 0x130c38b431b804a 0x1ffe44188208f7b 0x2092549c98f0949 0x2814252482590d2)) (q (w 0x10fc34d86ce952b 0x2a6634e82d2952f 0x1ccc54dca1310e5 0x1e8c41084a4953b) (w 0x2a862fc8626953f 0x29ea551ca1910c9 0x1a8c3144aa58622 0x2aa611989ba954f))) (q (q (w 0x189a555c169033d 0x80c3674aad8d4a 0x85c36b4aaf8db2 0x2ace1c086269563) (w 0x2ad635484370dad 0x2ade21084150dad 0x22524d8c55f1361 0x227a55cc6330c6a)) (q (w 0x2aee55c890d0c7e 0x2af649984f11249 0xdaa55fc6a70dad 0x13fc4944ac187f6) (w 0x13d44834ac389ee 0x5f2561cac31216 0x2b16313862b0d4e 0x1a2a563c00b0712)))))) (q (q (q (q (q (w 0x2b261ff801f0ad2 0xf4a556c38b1559 0x5dc3144acb93ba 0x67a567c6a7159b) (w 0x1140434ad182e6 0x2b562b6898495a7 0x2b5e37e874f0e9a 0x9b256cc4590a45)) (q (w 0xc1a56dc12b050e 0xdaa183c3090032 0x2032184c34307de 0xee44c5480d90de) (w 0x20cc4284add877a 0x2b7e01286990f76 0x92a525c45f1495 0x19cc3994ae180b2))) (q (q (w 0x2b961b884a495c7 0x11ca3c5c78d0f15 0x2b9e222878d80b2 0x1c1a574c8230951) (w 0x1e9c00b4aeb854e 0x293e02c8a4e8f4f 0x194c32583e1077d 0x2bbe10f827895db)) (q (w 0x12a2578c07704f5 0x265c0124af386da 0x1e3e438878e932f 0x280e13b8a030fdd) (w 0x2bd639582270dcd 0x2bde38e86730e69 0x1e2a57cc7810e25 0x160c3ac4afb889e)))) (q (q (q (w 0x2bfe30186f495fb 0x1d3a580c3d50a51 0x5e43154b038aa6 0x2c1e0bc862e960b) (w 0x11ca584c1170b8d 0xac43894b0b888a 0x2c3e1578290961b 0x1f7a588c4670171)) (q (w 0x11142384b138ffe 0x2c5e34686d2962b 0x92a58cc35b08e1 0x20842534b139626) (w 0x2c6e40b80770f46 0x218a58ec077094d 0x52c1264b1f8ffe 0x1e8c41a85c49643))) (q (q (w 0x2a4c58547a39042 0x2c8e17387369527 0xd6c252898f08e1 0x215a592c44506e2) (w 0x180a593c82310ee 0x1fc2594c0070012 0x199a3f8c827107a 0x20642394b2b8bf2)) (q (w 0x222c3cf84709033 0x211e4348846965b 0x221c3f7c8690fdd 0x2cc602c824c965f) (w 0xeca599c4f70e2d 0x9259ac38309ee 0x198417249ff93fe 0x2ce659486f4966f))))) (q (q (q (q (w 0x20da59dc06104dd 0x2a6c3ac4b3d9486 0x1cda5a0c733167f 0xbb439b4b439536) (w 0x113458e4b458e42 0xdb403684aa968f 0x2d2e2e587109693 0x192a5a6c6710da5)) (q (w 0x2dc58048499092 0x1c745714b4f8012 0x2d4622b897695c7 0x9241dc83d1075) (w 0x271c13b47b78f6e 0x2c23449c784f2 0x286c1254b53800e 0x115c25c481d903a))) (q (q (w 0x2a8e55184709437 0x1bd25aac16d0c51 0x1a8c3b54b578486 0x11e25adc77716b3) (w 0x21c2604b5d86b6 0x2e25afc0090712 0x19941724b618092 0x2d96391875a96c7)) (q (w 0x2c0600480431601 0x9aa3f9c8030fe5 0x13bc5a84b6780c2 0x2da6332852896a3) (w 0x1d623e1c8690f85 0x2dae413883d1116 0x1c42421c8691085 0x1bd25b6c6f70f02)))) (q (q (q (w 0x1ab43b54b6f8472 0x206e434881a96e3 0x1cca5b9c69b0c4d 0x1c6c57e4b758e36) (w 0x2de643c873896ef 0x9225bdc08f1615 0x2c9c2524b7d8442 0x3844c24b7f8dce)) (q (w 0x24ec27e89089703 0x2e161a183d49707 0x1eca5c3c633126d 0x2c9c58e47b390de) (w 0x35c293486f95ea 0x179c2f4894a95eb 0x14941a783d4964f 0x2c5ab434f8a46))) (q (q (w 0x4342604b898012 0x2e3631989069717 0x2e3e19485af0edd 0x2e4622b84f1092d) (w 0x2e4e110821f1185 0x136458cc4471631 0x237447288e3172b 0x1dec3884b9791be)) (q (w 0x85c35586d69733 0x2e7631988fa9737 0x16b44e74b9f91e2 0x1bdc51b8b9e9743) (w 0xc8c3b64ba38ef6 0x18b25d3c6ab174b 0x16bc2588ba994de 0x1a8c5ad87110eda)))))))) (q (q (q (q (q (q (q (w 0x2e8c5d086f70ef6 0x2e8e51b8aba9743 0x110242bc8570dcd 0x3840334bab87f2) (w 0x2c525d6c26d04d2 0x4441984baf898a 0x6c00e83049763 0x159c2b4801e9767)) (q (w 0x15b42b5801e976b 0x1e6636f8798976f 0xe3420b84250da5 0x1dc26a84a89773) (w 0x2c162fe8b049777 0x2ef618c858f0eb9 0x151c39b80cb0b89 0xcb25dfc8791072))) (q (q (w 0x27ba196c32f004e 0x7a197c10d0222 0x7b45e0c0d713ba 0x1d3c56c8bc38a42) (w 0xa525e2c4590ab2 0x25e44624bc782f2 0x2f2e0b9828c9793 0x269259cc04b1671)) (q (w 0x2f3617282dd01ae 0x24625e7c6311239 0x135c48b4bd1889a 0x2f5622f86f497a7) (w 0x12e25ebc5a50ee5 0xdec25e4bd986f6 0x2f760e082dc97b7 0x1d624bfc97f0049)))) (q (q (q (w 0x13dc38c4bdf8d1e 0x21dc43a873497c3 0x2f8e1be862690eb 0x2f9638f85310e65) (w 0x2f9e09a813305b9 0x2fa6215836d0765 0x1a25f5c12d02b5 0x2a82034c03f01aa)) (q (w 0x21844034aa18706 0x2a3e54782dc900f 0x1cd23c7c78f0009 0x290c4114bed8e36) (w 0x9ec3f884aa97df 0x2fc610f80770532 0x2fce36883f90dad 0xb7a5fac5311231))) (q (q (w 0x11342524bf78de6 0x20cc3d74bf98b16 0x33c12547af802e 0x154179824a819f) (w 0x2fee2c4875c80ab 0x7e413b4bfd8632 0x151400b4bff83f6 0x1cd439982f305e2)) (q (w 0x300e17987369803 0x187413b45478a8e 0x301e2cd876e980b 0x92604c1e10389) (w 0x1bfc3a647b38f66 0x30360dc82dc9817 0x303e33f8681003d 0xb7a608c0510129))))) (q (q (q (q (w 0x21d44324c138216 0x19dc33a801690eb 0x1ed443887a91802 0x1c6c2a38691004a) (w 0x1ed631d89048f53 0x1f8a425c8771095 0x21d438347e390d2 0xe0c27983ac90eb)) (q (w 0x2136429884c9803 0x12e2429c299135d 0x17e43174c1588be 0x1b4420d86d8982f) (w 0x109c20c86d68837 0x306e33e874c9833 0xc3260ec38b0c5d 0x3942bc8c1f803a))) (q (q (w 0x54c0ab81c49843 0x1b94579862c9847 0x208413e827902be 0x1c1c43188830fd6) (w 0x2e123f5c4d700ee 0x1be45c8482187de 0x2e160ee8bea95e7 0x259a4f0c71d13c1)) (q (w 0x1c9c4bc4b918bfa 0x27962fc89e492f3 0x2c32567c5fd159d 0x8cc52b4b0d8df6) (w 0x2f1e11d8bc694af 0x2a92533c5ef14cd 0x8ec56d4aa58e4e 0x2d3e2338b4e95b7)))) (q (q (q (w 0x2ce2580c4671601 0xa843f54b398092 0x279e30089e68fd7 0x123c9c7930009) (w 0x1eb400b40058f2a 0x1eae3d580168f2b 0x9200bc7b1002d 0x1eec01247ad8f72)) (q (w 0x1ec642d86e6804b 0x1b9a3dcc8550dcd 0x217437347bb90b2 0x1b9e42f86e690ab) (w 0x20ba413c83d104d 0x200c3fd482f907a 0x200e44188288ff7 0x1fda3dcc8830f71))) (q (q (w 0x21dc41547f790ee 0x20ae43b88569053 0x1f423ddc8690f75 0x21c43eb47d190e2) (w 0x203e438880e8faf 0x1e4a3d2c8610f49 0x213c3ca479390c2 0x1eb642787ac8f2b)) (q (w 0x12012c8330049 0x200400b40059002 0x20062638b24802f 0x2b1a419c46116bd) (w 0x784337483d8bf6 0xf441a9484f8cce 0x9ac0f4815890af 0x216e030885984da)))))) (q (q (q (q (q (w 0x145c2ad884f003d 0x217e0a589f090bb 0x24ba251c4a304f5 0x216a430c94509a2) (w 0x216e3808007046e 0x238a434c1db0cd1 0xa3a438c71f0e42 0x155c42e48778106)) (q (w 0x220e11b899290bb 0x264e24c80e30925 0x2b1e4c985750925 0x2c9627484d71251) (w 0x189a5afc0771199 0x2c944304beb8bf6 0x2514273891090c3 0x13ac274890a984b))) (q (q (w 0x1fc413d4c25984a 0x309e36e86df094e 0x1bd2614c10f0111 0x23ba615c45b0bfe) (w 0x16c2616c7210e36 0x1bd22d8c5b50052 0x16e22dac601046a 0xc443ae4c2f804e)) (q (w 0x30ce08580b89863 0x231261ac67312ad 0xc444624c379862 0x30de61b88da9873) (w 0x30ee4a185311271 0x30f638f871d1271 0x23261fc4230729 0x1c744744c41821e)))) (q (q (q (w 0x213c0e14c438e42 0x303c3334c458cde 0x7046078668988f 0x312e57b89529893) (w 0x229a626c1770c5d 0x14c449f4c4f8c7a 0x1dc2554c519292 0x31561d286d298a7)) (q (w 0x226262bc6311255 0x1c1c31e889d099e 0x316e0e08bcc98b3 0x317620c84230765) (w 0x317e2d685af0059 0x31864a285311275 0x318e24c83410979 0x9da632c1b30cd5))) (q (q (w 0x15f449f4c67844e 0x249a634c9491266 0x24a2635c57f0b06 0x31a463589350b16) (w 0x31ae3938c3698d3 0x31b6393872511c5 0x31be446829b111d 0x31bc14f82a51151)) (q (w 0x224c15288ac98df 0x31ce22684a698e3 0x25b263ac5ed12dd 0x18f44484c778f92) (w 0x31ee174898a98f3 0x24aa63ecc4f12b5 0x250a63fc92d0d5a 0x15f4640c9410d5a))))) (q (q (q (q (w 0x320e2f385e918fe 0x246c48c857d122d 0x22d42be88b2990b 0x179c4954c87916e) (w 0x18f444c4c899056 0x323631a894c9917 0x14fc647c35d08e1 0xba43c587a70a7f)) (q (w 0x17ac2f6805b00a6 0x1f84415824d16fa 0x2a34648c2211432 0xddc002880a9927) (w 0x2b9a405c40b000b 0x2b9a64ac52d1432 0x88464bc8550f3e 0x14c0024c99888e))) (q (q (w 0x179c2388b0b06b6 0x31ea002c5ed0bd6 0x2df404d809f07b6 0x200c3d085110a1e) (w 0x17b40028817103e 0x52c2238c990bd6 0x12942e182a3080a 0x14b464a8823106e)) (q (w 0x14ac6474c95888e 0xba43c9874f0f56 0x2df402d805305ce 0x17b45468221049a) (w 0x28643f0882b0bd6 0x23e2546c6f70442 0x326663488f5192a 0x30c464dc82b1109)))) (q (q (q (w 0x132c26e8928993b 0x326647b88931932 0x23ca64fc63f1015 0x1cb449f4c999932) (w 0x17b44054ca18e4e 0x18d44054ca38bce 0x3296651882b045a 0x32666508c991159)) (q (w 0x3b401a80c30141 0xe5c1ae8430994f 0x20b440d8b9708e2 0x20543e68ca70a22) (w 0x3b40fd87970f5a 0x17143ae8759080a 0x221425284a70b86 0x31b42968823106e))) (q (q (w 0x239426288e3088e 0x1e4c3e5479791be 0x3cc41580a10446 0x1f2e25284a71946) (w 0x7ec63bcc770141 0x1d642e280ef081e 0x1ffc44588350eba 0x16c02987cb104e)) (q (w 0x1444287839706ae 0x20a45cb84711616 0x111c26287971432 0x238c470852d18da) (w 0x239446f88ef1156 0x32663b78c691932 0x251c44e814b1519 0x143c2058004951b))))))) (q (q (q (q (q (q (w 0x20a42528a8d0a5a 0x221440d88250f76 0x161108445110e 0x1d744a48c95114d) (w 0xc46524005800a 0x129c287835b06ae 0x20a42388b0b094a 0x221c442881b104a)) (q (w 0x223445b875d0a5a 0x132c22280051182 0x22141518c90800b 0x22d43ae84c50296) (w 0x1449f89351136 0x324a002cca1088a 0x52c223888509ba 0x22cc494875d0dee))) (q (q (w 0x24cc4988899124e 0x23cc6508c69000a 0x16c02987ca800b 0x1444287839706ae) (w 0x20945cb8baf1616 0x111c4438a191052 0x1314636875d0f2e 0x22ac47188e10a5a)) (q (w 0x31a447288df11de 0x1e5e31e89448817 0x18f449d4a8d913a 0x20aa649c89b172f) (w 0x3294651888d0442 0x322e645892e9947 0xc419d835b1945 0x14b4239850f08e2)))) (q (q (q (w 0x18f449040319052 0x129c0188ca3912e 0x324c645844d094a 0x221440d8825151a) (w 0x257c63e875d110e 0x31a42058ca1000a 0x179c2f48c80800b 0x227c35688a08063)) (q (w 0x325c205c5e70bd2 0x88464a88a51306 0x23e4456852d088a 0x17a463f4c7d91ee) (w 0x1e3440b87b90bce 0x260c22382210a5a 0x24c449388b31252 0x1ab448f4c7d98fa))) (q (q (w 0x31fe2f385e9123a 0x251a63ecc7d11e5 0x320626184c514ca 0x130c6408a651261) (w 0x246c26889169903 0x1daa63ecc7d1902 0x1c1c432882b0062 0x251445b82a50442)) (q (w 0x18f444f4031913a 0x3254205876a992f 0x1ee44318aea8817 0x111464a88a30816) (w 0x3244432440b8442 0x52c1528c918e0e 0x329644d893b192b 0x22f2205c4450816))))) (q (q (q (q (w 0x102c654c88d0c7a 0x3242205c4450062 0x24a4152814b088e 0x24bc44c89271166) (w 0x31fc3b5440b8816 0xa9438388651056 0x22c4490844d0442 0x102c44b8919122e)) (q (w 0x2e5a205cc7d12be 0x1cac44d89391532 0x23da205c40b0e5a 0x1e325cbc8f90afa) (w 0x14b464187b9102e 0x249c4948983088e 0x8846408b971262 0x2a6449c4b97990e))) (q (q (w 0x2e5e5cb872d0e56 0x15f44978c951131 0x3292018c4470062 0xc449a8927088a) (w 0x1cb46494031990e 0x32145cb895f0062 0x1f2c28740318816 0x236a205c8290a22)) (q (w 0x326418780050062 0x10444ff8376800b 0x1c42018c3130eb2 0xc448a87cb89fa) (w 0x17ac2f386f90c7e 0x129465080f9110a 0xc62268823094e 0xafc5cbc2a316f9)))) (q (q (q (w 0x1d3c1738b96857f 0x14ac0a586f918fb 0xafe15f851098ff 0xc43f0882918fe) (w 0x24040a5844d1942 0x1e9c1748b968063 0x1ecc15f85330a5e 0x3e418987590822)) (q (w 0x22142538903057f 0x2dfc3ef8827105e 0xc43dc88551056 0x52c110844d1942) (w 0x221c3f18c7c8063 0x2e5e0a586f914f6 0x255c63ec67d0e95 0x2e5e2f486f9172e))) (q (q (w 0xa8c0388c7b16f9 0x221c3f18825094e 0x17b45cb895d14f6 0x14ac0a5844d0bd6) (w 0x240a297c52f0a66 0x20ac44285338eba 0x884226852f172f 0x143c04f8c9e8a5f)) (q (w 0x209441484a50a22 0x179c2268887110a 0x2e5c29985ed0bd6 0xc42978221089a) (w 0x262a018c8931942 0xc4456452f813e 0x14ce2958c7c8063 0x1be4542803111f1)))))) (q (q (q (q (q (w 0xc663488f511ee 0x1d725cbc5e91055 0x284c25284a7057e 0x218c3f088290ffe) (w 0xa942678c5910ca 0x224c370814b11fe 0x31a4650890311ee 0xa9462c42bf91f2)) (q (w 0x1ee443188ff18f7 0xa3a63fc221089a 0xdb403686270de2 0x2dfc253889f052e) (w 0x223c267863118b2 0xc3c3468c7f1146 0x218c3ae8c310eb2 0x221442a88270f72))) (q (q (w 0x3166110844d1056 0x31644ad8c7b114d 0x88422687b910c6 0x328447c82bf1926) (w 0xc46458ca918d2 0x162d882bb000a 0x1d62018c4250719 0xc4413c42bf910a)) (q (w 0x1314266890498b3 0x246c263890a98f7 0x3942b84c7b98f6 0x2a7e54f88628ae3) (w 0x51e17481470491 0x253444f82a50e0d 0x109c08785b68493 0xa965a88a0914e2)))) (q (q (q (w 0x20aa174c42f0b85 0x31fe2fa842f88a6 0x23fa640c01318b9 0x320e31e86fd1472) (w 0x320c31e8a3b12b1 0x32042db4c83800a 0x13bc5a88a09021e 0x18ec3188895113e)) (q (w 0x229437e8a391146 0x1e4a002c0051906 0x13743c6445588aa 0xc4c2078c748f1b) (w 0x1d6404f809d067e 0x1ee4288850f0eba 0x1e3440b88031426 0x225c29684470442))) (q (q (w 0x242204ec89b0afe 0x112c3c54a398c7e 0x14b43c64c758892 0x287c3c64c81888e) (w 0x320e1518a1f80b2 0x111c2968c878296 0x322e47b822111e6 0x2720a3c221028d)) (q (w 0x2760028ca11916 0x111c4538221190d 0x27449f89250a5a 0x884598409d800a) (w 0x11ca643c14b0546 0x31f42958059150a 0x1ee43cf85e91286 0x88464387df0fce))))) (q (q (q (q (w 0x251c650889d0dee 0x27448d8935088e 0x27444e8797000a 0x2764088430800b) (w 0x22b23cbc35b115d 0xd0c57a4005800a 0x13f41fe8367003e 0x1bdc2ac84970936)) (q (w 0x30ca542c1ed08b2 0x7c4ee8527007e 0x11645e28a8501c2 0x15643a7874b03da) (w 0x107c4104a858dee 0x2a1615d8a8495eb 0x148a5e2c6830e99 0x2f0e3a7874b1786))) (q (q (w 0x23ca52ec1f714b9 0x2a160028901150a 0x2082619c14b16f9 0x149c24d841f0cfa) (w 0xc145e180d701c2 0x1d3c3a581ed08b2 0x321e15d86fd0ab2 0x328a645c63d112d)) (q (w 0x18f44ac4c87990e 0x3141634c91914a 0x321c6484c938496 0x92a542c005150a) (w 0x321e11082eb00b6 0x19a264ac445094d 0x261264cc601036e 0x1d3c3a68c9f8abe)))) (q (q (q (w 0x30ca654c6f7194b 0x221c3f18ca905ce 0x224a619c8930eb2 0x327c3a74ca98296) (w 0x2df41738ca49957 0x329637b88870fc6 0x25408c835d1329 0x1e7c3e2807d08f2)) (q (w 0x320c0e687e70896 0x16429589b1049a 0x117c3df8bc309ba 0x88447a87ad12da) (w 0x1d6c18989790dee 0x25e62f4892c812b 0x160c6548ca50129 0x30cc2bd85890b0e))) (q (q (w 0x10ac36a40959126 0x79441d84dd0b86 0x157c5be83050fce 0x1d343a582e70a56) (w 0x30ce34686f70576 0x1f8c5be82e71955 0xf542588bea9907 0x168c37b867d0e22)) (q (w 0x1bdc22f8bc30a4e 0xdb42f28626994b 0x131422284a50f72 0x18d447d8ca511ea) (w 0x1f7c3ff88930442 0x1bdc3a782e716fa 0x6c2af874f01ae 0x1a3437b8c33130a))))))))) (q (q (q (q (q (q (q (q (w 0x1b42619c8930296 0x1d2c2af830503ca 0xaec34686f70e9a 0x148c22f88f4994b) (w 0x1d3c17382c70132 0x329464187f9193e 0x30cc2bd85830eae 0x2540a586f70442)) (q (w 0x1bdc38940959126 0x1c1a04ac095052e 0x101c2e14c3389b6 0x224c31e88fe9907) (w 0xb1a04ac095193f 0xb2652c2e70132 0x168c0164ca98716 0x117c65484c11957))) (q (q (w 0x225631d8894995b 0x32be11d823d0019 0x240a658c4451265 0x1bdc63e4095812a) (w 0x1e34575852b12b6 0x1f9c3d0879f10da 0x137415180591642 0x1c9c39588a712ae)) (q (w 0x88400280950dba 0x1b45184005950a 0x1fb444282790eba 0x28c609981c2812b) (w 0x1e3a03ec03500f9 0x2402542c4490896 0x1a3c4a14005800a 0x1600288f89643)))) (q (q (q (w 0x1e42659c5831929 0x17a445d47918bda 0x1600288ac996b 0x2b82641c5871905) (w 0x21e43f1822105da 0x32de1518541168a 0x21e465cc7e310bd 0x2a1265ecb451977)) (q (w 0x1643c6824f028a 0x13741108c8312da 0x206c3f18a131076 0x2d1443c887310fa) (w 0xc4c18a82ed0a82 0x163454a8694997f 0x330620884a4952b 0x23e252cc58d14b1))) (q (q (w 0xaec0028c2d197e 0x112c0298472997f 0x11cc0a08a849987 0x330c051805b049e) (w 0x884176896d0f92 0x2d1443c87e31036 0x14c0514cc58a82 0x331e1108c870496)) (q (w 0x331628484dd1989 0x331445182a71865 0x15045a288790f36 0x2a12619c5870b12) (w 0x16c1278473024e 0x1eb44b687cd0146 0x1f8c40d85091986 0xb140fb82c710f2))))) (q (q (q (q (w 0x1d6c17682210fea 0x284c3ae85870b12 0x33162a08b4510e6 0x1f3466382970e31) (w 0x30cc66284c30f5a 0x1d740fb85890b0e 0x284c16382c50eb6 0x21e443987e30fea)) (q (w 0x8841768541168a 0x331c1634c338a12 0x21e443987e30fea 0x282c3ef4cc58442) (w 0x1e9c505c14703a6 0x2d1439a85490a96 0x1eb43d987cd198a 0x1e9a662c22105da))) (q (q (w 0x15246638cc98f8e 0x321c0a38b45058e 0x22143f18a430fee 0x33145308cc7910e) (w 0x1424151822105da 0x32e43fc4cc5913a 0xbb40fb82c51997 0x331c3ad41f78442)) (q (w 0xa8c11082ed03ee 0x331644e8509198a 0xbb407b8ccb058d 0x32e44434cc78442) (w 0xa8c663875d1997 0x32fc619889d198a 0x30ce00282bb185a 0x229a65fc0ef0b89)))) (q (q (q (w 0x146198949196e 0x32de33d89949867 0x1e5401987cd0145 0x331611081470496) (w 0x161c0d687a90eb1 0x1ebc164896d0fb6 0x51c6628141132a 0xc5411082ed16fa)) (q (w 0x2d142a285470626 0x2b620a0c8870ff2 0x26540e982c90132 0xbb42bd858712da) (w 0x51e18983150442 0x28c302803b0f71 0x17e433481a30592 0x25b43e686950492))) (q (q (w 0x142411089950f2a 0x1fe43388313062a 0x19ec44387590d1a 0x51c3ac87a912a6) (w 0xc4c18a87071242 0x2d142a2852b0a8e 0x221c3fc82ed0e6a 0x5043d0886d0fbe)) (q (w 0x2a844a641478a12 0x19ec4ca896d0d2a 0x30943ac868d1896 0x1cd427485bf10c2) (w 0xc4c18a81470a8a 0x221c1768b450a8e 0x5020a3ccbb1972 0x151c65b414190f2)))))) (q (q (q (q (q (w 0x2d142a282ed0e6a 0x28c03e8c108493 0x1efc4ca81d30592 0x17043d6896d0f9a) (w 0xc5411085870b06 0x25b203ec3130622 0x74e18983150492 0x6143c981290591)) (q (w 0x1c4048844f0146 0x28ec47a84ab094a 0x1f1c3ee82130296 0x8843d387af0f56) (w 0xc4c18a82ed0cf6 0x101c20885c711e6 0x15142a3850903a6 0x1ffc1768735168a))) (q (q (w 0x151c284807d0eb2 0x2d142a282ed0e6a 0x1f7c3f3879d0f8a 0x21e444381410fca) (w 0x32e428487f91072 0x130c51f88f280fb 0x30cc151814700fa 0x1f600282bb185a)) (q (w 0x224a048c54505d1 0x884505407d80fa 0x1fdc66282c68283 0x1d6c44388850fc6) (w 0x5044ca896d03ee 0xbb45a287350a8a 0x51e2c385890442 0xb143ad805114b9)))) (q (q (q (w 0x1fd4509824b058e 0x51c43c88730fc6 0x161c2c4822105da 0x151c4b5805480a3) (w 0x884665875d00a2 0x1fd464940518a12 0x151c43c88730fc6 0x1461518050830b)) (q (w 0x171c04b800f0861 0x25e2748aea801f 0x61611082ed0309 0x3ac0074147828e) (w 0x3314409802301e6 0x13c24b84c3132a 0x1fdc41d824b058e 0x221444587c30fc6))) (q (q (w 0x5040a3875d110e 0x2d1439a852b0a8a 0x1be40c2822105da 0xaec6168050801f) (w 0x8e002807d1126 0x1462a687951061 0x8e481802311f1 0xd607980350145)) (q (w 0x2d1403eca9b0eb9 0x23da079c5310afe 0x21fc5a281418a62 0x8c002885f0f42) (w 0x13a4383400591f2 0x1600288928047 0x120a3c54117e9 0x1102002c8930546))))) (q (q (q (q (w 0x19ec39a418587da 0xbbc1f2899683ef 0x1cdc39985c31906 0x84e3ae8313062a) (w 0x3162124c05f01cd 0x1445642e9844e 0xc54189896c800b 0x33e17580ce8a9b)) (q (w 0xb1402980f714b9 0x3de110824b058e 0x224a067c221019d 0x35424d42eb8c7a) (w 0x35401f80648b7f 0x18160bd862e8b83 0x149a3cec17b0c51 0x42c02647bf8216))) (q (q (w 0x1f1631e88a48f87 0x14523e3c38917d5 0x180437a47dd9052 0x26ba409c23b0fcb) (w 0x8f437a48318622 0x1efc290486d88ce 0x282e20e83d48f7f 0x28fe57985c115b1)) (q (w 0x1464f87811201 0x297622e800c800b 0xa040bc86f51856 0x2a862fc86f90c52) (w 0xdda5fac4f712ed 0x1114252433d867a 0x2d1459e85c29823 0x1a5455088fa9867)))) (q (q (q (w 0x21fc3d481d311fa 0x1c9c3ef87a11426 0x1a3461c8313062a 0x217c39387df1102) (w 0x217e22784a483a7 0x13f4440c63f11e1 0xa8c0e986f90e2e 0x23dc22c800e83a7)) (q (w 0x3cc3ae88851486 0x3e39382a303a6 0x28fc151852b1979 0x31a2079c8f711ea) (w 0x3ca0e9c45708b2 0x3c2bd857f0b06 0x92a007c005193e 0xa8c57040f392d6))) (q (q (w 0x15045a288790fc6 0x3c176822111e6 0x1647c8893000a 0x3e22b84ef0925) (w 0x1eaa4b5c44708e1 0x1448147a58f4a 0x312e2e0849a9543 0x31661a183ef06cd)) (q (w 0x209440d8b7b1929 0x2a8655088ac96f7 0x11d24bbc4f312ed 0x2d4447a4c9380b2) (w 0x14d42384c9f91f6 0x32e600b8814996f 0x12e265dc5ef1055 0x115c24b4cbd8dd6))))))) (q (q (q (q (q (q (w 0xb2662c6fd0ac6 0x1c42663c59d0b32 0x326c3ad4ccb89fe 0x33363c887b89937) (w 0x333e22c854f092d 0x1c42666cccd12d9 0x2152668c6f70f06 0x1fec43f4cd38f3e)) (q (w 0x21cc401850e8ff7 0x28a6514887290ff 0x335609381cf0359 0x92a66bc4c91929) (w 0x1d3a4e5caeb1396 0x111c2884cd98f0a 0x13ac26a892e99b7 0x12f42118a8a99bb))) (q (q (w 0x338634d862899bf 0x3112671c365001d 0xabc0ce4c458de2 0xdbc2544ce582e6) (w 0x17f4006436f889e 0x21a674c5fb19cf 0x1adc3b94ceb820e 0x28742394ced8b5a)) (q (w 0x287617685370496 0x20aa677c2ad0519 0x7da678c5ed0446 0x17e45b941f785e2) (w 0x26260a2898896e7 0x33ce2f682230f75 0x14a407283f1003d 0x239267ac6eb0a46)))) (q (q (q (w 0xf741af4cf782ca 0x33ee156886099f3 0x302267ec105023d 0x33fe52f82e3040e) (w 0x340616f81df05c9 0x2b9a4dec9bd0fd9 0x18d44534d038996 0x13442c08c529a0b)) (q (w 0x342622687ba9a0f 0xe52685c43f0bc5 0x10fc1d94d0d8682 0x16440e84749a1f) (w 0x149a688c4450996 0x132c6494d13815e 0x1fcc3734c93888a 0xc04181801e9a2b))) (q (q (w 0xdcc1ba896e9a2f 0xd2c20b83949a33 0x6c00c868a8697 0x3476084832a9a37) (w 0x1e3268fc41f0a4d 0x13142228b1d131e 0x348e3dc88729a43 0x34961ae83571315)) (q (w 0xa043154d2780b6 0x2c72695c6f11a53 0x111426580591626 0x21544138bba9627) (w 0x17ac2f6878a9a5b 0x44408582e09a5f 0x34ce21f83b49a63 0x2864415860b08e1))))) (q (q (q (q (w 0x34d634d8a708c17 0x1cca237c46f0499 0x19a2305ca430c16 0x2ffc3ad4d37837e) (w 0x16543b74d39862e 0x3440668b0a9a77 0x34fe2648b0a9a7b 0x2fee393831517f5)) (q (w 0x28726a0c7b910c5 0x1ff417a4d4380b2 0x1ec25342f58f2a 0x32fe2c28cbe8ffb) (w 0xefa6a1c4471a85 0x19cc43a4d458672 0x2de63dd8b789a8f 0x1c1a6a4c5e716fd))) (q (q (w 0x116424d4d4b8992 0x353e304824c9a9b 0x1e8423a86130499 0x184e42a86e70f3e) (w 0x35463838b1f0951 0x1ce18c807304f1 0xc6413c80fb0eb9 0xc6634887b281f7)) (q (w 0x2c6a6a9c0f30e69 0x111c2658ae70b16 0x2d762708b5c9637 0x164265881d15cd) (w 0x2b9e18682de903b 0xb8a6aac3570f25 0xc8c1724d57838a 0x83c1994d59837e)))) (q (q (q (w 0x35760df866e9ab7 0xb926afc4df0e0d 0x15045a24d61837e 0x35960b8862c9ac7) (w 0x359e223853708e5 0x14dc6b4c71f0e6d 0x35b62658b1c9ad7 0x20aa65dc71d1975)) (q (w 0x1cd26b7c22b0896 0x82c0bf4d718e42 0x3bc078875c9ae7 0x1acc2d4877281df) (w 0x1484213866681e3 0x35de2bd876e9aeb 0x35e61e7869f0ccd 0x129a6bdc5411629))) (q (q (w 0x1d726bec44d0afa 0x1db26bfc7250b16 0x1be45294d818642 0x360e2c584a694a7) (w 0x360a6c2c68f16c9 0x21414a4d83889a 0x362603682949b0f 0xdc4226857d0949)) (q (w 0x1e0c27f8a649b17 0x34ce27f8d3294cb 0x177a6c6c6fd0de9 0x41c0444d8f8d7e) (w 0x7dc17887989b23 0x364e356876c8f33 0x34de2fc86b11a6d 0x36560a282230499)))))) (q (q (q (q (q (w 0x50e0a481431315 0x5261ae83571311 0x5624c4c5830b85 0x365e135826f0562) (w 0x70a6ccc0d90175 0x1e143a54d9b83ba 0x367e0e581ee9b3b 0x2e26d0c68d0c5d)) (q (w 0xfbc1e94da381ae 0x369e1f983d49b4b 0x36a6392858b0eb1 0xb826d5c3fd06cd) (w 0x217a6d6c0e501b2 0x5343cc485f866e 0x1e666148294829b 0xec26d7c0e100c9))) (q (q (w 0x2221a5c3b50696 0x1bcc1468291021a 0x352610f8d489b63 0x2b626d9c0471851) (w 0x3268fc4591a3e 0x18a4313837d02f2 0x9c437682669b6b 0x2824087808684cf)) (q (w 0x32c4cb427196a2 0x2442e185c5085a 0x36de0b88628885b 0x36e621f84f90bb1) (w 0x36ee34183030e9d 0x1d3c3a582ff1309 0x3d40648c769b7b 0x1d32064c5150a1e)))) (q (q (q (w 0x15a45da898505fa 0x8b44154c779b7a 0x1f343c987910142 0x7ec3d687b712da) (w 0x103c07a8033018a 0x1c942878cdb0eba 0x1a9c66340339052 0x11845f584b90143)) (q (w 0xb410a8abe8f27 0x7c08785cb0b32 0x2b042b28a0916a2 0x10fc600879307f6) (w 0x125a3d6c38309e6 0x29c400686e9007a 0x166401686a7159e 0x115c5048b51021e))) (q (q (w 0xe0c27987930f5a 0x18b40ff86d29b7f 0x16642144dc18d4e 0x40425f4dc38d4a) (w 0x370c016859d0bb6 0xdac18483fd1b82 0x30043d687931b7e 0x1e4e21f838309e6)) (q (w 0x7a22ac45308a9 0x124a3d6c3ff01ca 0x300622b86f909e2 0xeba6dfc82f1115) (w 0x18344154dc18026 0x371615880129b87 0x1d64252841106ed 0xbe400f44118b06))))) (q (q (q (q (w 0x8cc1348dc785ee 0x372e0e0866c9b93 0x35ce1488d73051d 0xb72251c6e50945) (w 0x1c4a6e6c2fb0466 0x34341da4dcf855e 0x11437a4d0d8766 0xd1c6d54045808e)) (q (w 0x37461a38366808f 0xdaa6e9c0b70a4d 0x13f40354dd5868e 0x32e665c84309baf) (w 0xb8a6ecc2ed0495 0xd341ca4ddb816e 0x377e1a6838e9bbb 0x3786136803d1759))) (q (q (w 0x34426f1c6f70e95 0xf442904d118546 0x379e033826e9bcb 0x296239ec4670e79) (w 0x330252cc7ff1426 0x119437a4cc18826 0x37ae09982e49bd3 0x37b61db86710ccd)) (q (w 0x11c26f7c09914bd 0x1cda1acc54906b2 0x3e42534df18a96 0x2e26fac75d1be7) (w 0x1fc46294df7800e 0x1fc62c184d1135e 0xe3a6fcc0410de9 0x4ac0ad4dfb8692)))) (q (q (q (w 0x5626fec1a1033e 0x13146594dff8256 0x380622f8b6e9967 0x2dd2677c23119dd) (w 0x11142a084a517de 0x2d0c3ad4bef8b06 0x381600480649c07 0x9ea429c21f10a5)) (q (w 0xdd46834e07843e 0x38260b5828c9a0f 0x19a2508c45f1421 0xbec3a94e0b8382) (w 0x4b40ac4e0d8dfe 0x38462678d7c9c1f 0x28aa709c1350301 0x128c58e4e1582be))) (q (q (w 0x386609a817c9c2f 0x92a70dc2ed0e69 0x354a70ec0590532 0x1bd26a9c72105da) (w 0x1c6b94e1f96a6 0x38861188bad1bc2 0x29ea711c00700c9 0xa32712c4ab140a)) (q (w 0x18aa713c2390642 0x14c42e14e298256 0x115c37a4e2b8afe 0x2ebe2a08bae9c5b) (w 0x1292717c31118cd 0x1bdc46a45818b02 0x10c6c84e3191ae 0x38ce559802c9b23)))))))) (q (q (q (q (q (q (q (w 0x38d61d884170769 0x366a675c04319d5 0x10746fd4d9b825a 0x28c61028a309bf7) (w 0x331219cc33919f1 0x1ab460b4cc589da 0x33e63008dca982f 0x30c2441c7011105)) (q (w 0x17f46264c318e4e 0x372e3538db6989b 0x31fa70dc7211c35 0xcec4054c7f8e52) (w 0x2f263938bc89017 0x318a635c2bb18d5 0xa645894c6388b6 0x365e37d8d969627))) (q (q (w 0x126a1c2211a85 0x132c5bd40058eaa 0x28761108a1c96f7 0x15ca205c44d0815) (w 0x7a2b7c56f0036 0x8f443b457381aa 0x2c4e10f8b1290ef 0x2872002c2450009)) (q (w 0x51c3994a1d888e 0x38e604284ba9c6f 0xb271dc20d0059 0x27b271ec329064e) (w 0x1dac65e8e3f821a 0x1bac27a859b0976 0x390e100819e9c83 0x39063be8e41180d)))) (q (q (q (w 0xec41d983f506d5 0x391e31a88a49c8b 0x1684724c6ab0059 0x1bdc4804e4b8b3e) (w 0x393e31989129c9b 0xeb24dec9bd135d 0x1aa40164e5189fe 0x39561bf8cbc9ca7)) (q (w 0x1daa72bc6b50ed9 0x396e2d68e598d66 0x271a72bc3271cad 0x1b9c1ba83730fe6) (w 0x397622284c516fe 0xabc172813302fd 0x21543cf878c9cbf 0x398e070830c9cc3))) (q (q (w 0x1bb437481bf1799 0x39960b7828c979b 0x148406c83fb0af1 0x24d2184c3090a52) (w 0x51e0a3891b0a6e 0x399e3b78e3f0ed5 0x15e2734c0430171 0x36405c4e6b8032)) (q (w 0x1cca736c5290a42 0x39c62228e6f9a46 0xf52739c3831979 0x89c4544e7587e2) (w 0x89c7374e779156 0x39ee37d88ac9cf3 0xb273ec633115d 0x1a9c0164e7f8d72))))) (q (q (q (q (w 0x7ec2078ade9d03 0x200c3ae87590a1e 0x2d40164e839426 0x189c2118a6e9d0b) (w 0x3a1e08886e90c52 0x2b8a744c3b713c1 0x1d8259fc71d167e 0x12e2745c82b110a)) (q (w 0x5b40ce4e8d89ea 0x3a4627b8dfa9d1f 0x111c45985a51169 0x76c10d48b5888a) (w 0x43c088828e9d27 0x1c6c5a04e958dda 0xc44113827e9683 0x3a6620a81849d2f))) (q (q (w 0x39f445c4e9b8d9e 0x3a7e0ca80129d3b 0x19ec65c4ea19a1a 0x26241ae80cd06ea) (w 0x2c2c2528b750e6e 0x2094521883b162a 0x221c442888b1036 0x200426284450e36)) (q (w 0x132066c5410b06 0x2040064cb9821a 0x3a9631d88ae9d47 0x3a9e08881090a45) (w 0xb8a754c37f0971 0x3ab63768eab815e 0x189a757c53716e9 0x41c7344eb1883a)))) (q (q (q (w 0x3ace35c87729cd3 0x3ad61c680090111 0x148a75bc0830529 0xf2400f85550152) (w 0x2c1e681c49d73 0x10741a483d29d77 0x1bbc08787c29d7b 0x36ec3a547c38de2)) (q (w 0x157c68b8bc49b77 0x81c0e14ebf8aba 0x19ac3b68ec18c02 0xfc4761c69d188e) (w 0xc0407287491a2e 0x3afc15d8ca11836 0x3b0433547499b76 0x3947614c1b8cce))) (q (q (w 0x23bc1808d1707e2 0xbec6dd8ebf18da 0x1d2633e87490e9a 0x3afe38d87251279) (w 0x3afc4ae871f127d 0x3b062ab85269d7f 0x7a761c4cd15c9 0x304a762c5610aca)) (q (w 0xf40434c138222 0x115c23180669d8f 0x39a2764cec70976 0x38fc3144ecb81b2) (w 0x363a71fc2910c56 0x1a0c3344d8f8d7a 0x3b3e2a08ae29d9b 0x99e0f681eb04cd)))))) (q (q (q (q (q (w 0x288a768c0e50615 0x28da769cd7f09ae 0x12dc6204ed58f0e 0xff41ff849a9daf) (w 0xa5276cc6ef0dd2 0xb276dc76d1c76 0x7ac1374edd8b56 0x3b8668b874d1dbf)) (q (w 0x7a771c1e902b5 0x19aa772c55b0aae 0xe045374ee78cfa 0x3ba63518aa70c4e) (w 0x3bae49e8d7f12b9 0x1a94776c3810c59 0x11146a08d4a9ddf 0xb740848d989a83))) (q (q (w 0x76417a4d9985c6 0x325e3188c969de3 0x283e2848871141d 0x3bce34f86a10059) (w 0x42417e81b505b9 0x2b7a77ac0bb003e 0x23d277bc75b14c2 0x108c3174ef988ae)) (q (w 0x3bee37786b70ee6 0x17a457b86731091 0x31de3c28c769093 0x1dca77ec2b704d1) (w 0x36f23ccc3210f32 0xbf45db4eff8eee 0x3c0e1dc89969e03 0x1bcc375806304dd)))) (q (q (q (w 0xb8c08480ba9e0b 0x3c2635c876c9e0f 0x1bac0aa830104dd 0x6f40164f0b8de6) (w 0x18a4018862a837b 0x3c363438d168063 0x9a2787c74f0e96 0x18d44954f1182a6)) (q (w 0x15ac68b4f139132 0x2e6278ac74d0e96 0x3c3478a4f1789fa 0x238a78ccad70dfa) (w 0x176278dc72b0e52 0x231267ec5e319fa 0x13f454342a18542 0xbf46064f1d8df2))) (q (q (w 0x3c7e2788a1a981b 0x28c2790c2af0025 0x3c8e377866f109e 0x267e29080af133d) (w 0x148a792c45915b2 0xff400f499f933e 0x3c9e5798c0101c2 0x1db2794c1730521)) (q (w 0xc62729cba71ca6 0x4bc0cd43198d26 0x85c369412f826a 0x165c75c4f2b8d42) (w 0x3cb619087729d73 0x3cbe62f84610981 0xa3273fc6b71cfd 0xe32798c17b064e))))) (q (q (q (q (w 0x5ec7194417882e 0x290c5f24f338c52 0x19c00c81589e6b 0x17ec0064f37975a) (w 0x8c41558e649e73 0x3cf665484c09e77 0x1adc60e4f3f82f6 0x3d060bc85fd005a)) (q (w 0x3d0e11882ab1795 0x3cbc26084630019 0xca40138bc70c4a 0x86a7a2c5af010a) (w 0x3d1e36b86cf03ce 0x1302740c6a51d01 0x277a7a4c08308c6 0x1b524efc4270222))) (q (q (w 0x20c6744f4b8402 0xe243174f4d9412 0x361e1948d869e9f 0x33a47a8cf4f0019) (w 0x3d4e6c38eb71cfe 0x3273fc0851cfd 0x28744804f558712 0x3bb250ec05911b6)) (q (w 0xe147974eed8d6e 0x172c2494f57805a 0x25961be89649eb3 0x1922e7c5cf1eb1) (w 0xa527acc4991326 0x13bc7544f5b82de 0x271635589c49d53 0x17ec7ab828b0c5d)))) (q (q (q (w 0x1d947a08ca9001a 0x327a0c3270652 0x39fc5e38f551e5e 0x3cbe7a087731d66) (w 0x8f43b986251d6d 0xca46544f419e92 0x3d067a48f41064e 0x3cbe7a08f2f16b1)) (q (w 0x8f4016817b1d6d 0x3d4c25b8c4c9d6f 0x3d42626c17b052a 0x5ec62686f10476) (w 0x31362d785ad1d6e 0x71244ac63d1129 0x8e41728c1303be 0x1ddc78c4f418216))) (q (q (w 0x3d4662f8b509e33 0x18b27abcf550c4d 0x26c2974f5d8706 0x1ba4378826c8137) (w 0x3d7e35687728a5f 0x11342be84cf0949 0x3a3e0a98e8e9ec3 0x2c542388447124d)) (q (w 0x13c26189ca9ec7 0x149a4e5c49b0926 0x116468f8f659042 0x208c3f68e169ecf) (w 0xc043448c0a9c2f 0x37962328de49ed3 0x3dae4a78537126d 0xb927b6c20b0665))))))) (q (q (q (q (q (q (w 0x3aaa7b7c10d020e 0x19fc6078eab9b8e 0x311a7b8c2330cd2 0x23e27b9c01f0792) (w 0x1ccc4798f758a82 0x24a426e89169eef 0x132c268891a9ef3 0x160c4a24f799ef2)) (q (w 0x1c744ab4f7b925e 0x13144994f7d8e36 0x1bd27bfc949124a 0x160c4954f818bfa) (w 0x391c4a74f839282 0x3e1615882689c8f 0x23f2788c2b11e21 0x218c509875d0e46))) (q (q (w 0x3e2638082689f0f 0x3e2e38d872312a9 0x3e36470844511bd 0x3e3e48f85ef1239) (w 0x2a427c8c1350de9 0x13344a24f938442 0x134e2698911125e 0x2e27cacaa111d9)) (q (w 0x4242924f9781aa 0x3e2c4ae4f998222 0x83c10386689f37 0x30b439388ec9f3b) (w 0x3df67be8f9a9f3f 0x3e6e48e8635112d 0x4f27d0c3250059 0x12c41c64fa38376)))) (q (q (q (w 0x6c00e830a9f4b 0x23b439589549f4f 0xfc7cb4c439886 0x23bc39589569f2f) (w 0x1c9c39188e89f53 0x266c2904fa99f52 0x258447f4fab8b52 0x3ebe26c89289f5b)) (q (w 0x243c4a58ec31259 0x1d7436e81650e46 0x2220b2ca130ffe 0xd041c64ec38086) (w 0xe161c2800c9f63 0x9b27d9c4590a41 0xd0c0064fb58462 0x3ee634787609f6f))) (q (q (w 0x13027ddc02b0655 0x8dc59d4fbd99d6 0x13c401e84bc9677 0x119c6e94fbf95e6) (w 0x3f06016841f1ba7 0x3f0e39e8fb70a41 0x3f161078c651835 0x42400684670a45)) (q (w 0x3f266e3826e9f8f 0x3f2e06c81090171 0x1d1e3a38d1716ad 0xa408488210a51) (w 0x3f2e7e585289f9b 0x3f3e4a384cf1261 0x3f462f2862f164d 0x23fa7a5c20f1e95))))) (q (q (q (q (w 0xbb44564fd398e2 0x1fee3fd82c49fab 0x23827ebc23104dd 0xaac7da4fd980ee) (w 0x38c072826e9fb7 0x8d411b800c9fbb 0x3f862aa801e9fbf 0x119400483d11f95)) (q (w 0x3f543fd8b449f97 0x43401647fb8e42 0x3f261198fc89fc7 0x1daa60ac5a51829) (w 0x30562d28c1513da 0xb477983cf0cd5 0x252c31b88a09fcb 0x3f360888fcc8c6f))) (q (q (w 0x160c4a14fe78666 0x6e43364fe9925a 0xc7411c8d569fd7 0x81c10081ee9aaf) (w 0x32ae6558f1e9fdb 0x14827f7cae311f9 0x3fc662c836707f6 0x228a7f9c4ed14d5)) (q (w 0x24827fac9110c7e 0xa527fbc94509ba 0x42c7cb4ff982f6 0x340ba802c9ff7) (w 0x2e4c73b4ffd851a 0x3ffe7cb826e9cef 0x149a800cc990019 0x2632801c5211ff6)))) (q (q (q (w 0x263625e86f50106 0x23d447c8f9f15f9 0xae41464afd9206 0x2cc800801ea00b) (w 0x6dc33650018152 0x6f433450078c02 0xf400650098c02 0xb22806c4bd2017)) (q (w 0x1084410500f85da 0x404e2c88a1aa023 0x148280ac1571f11 0xa5280bc7732022) (w 0x3b0e016816f1d86 0x3280cc631129d 0x6cc334501b8166 0x54409e501d8d6a))) (q (q (w 0x199c104866ca03f 0x408e2a08940a043 0x245a812c2b710b1 0x2dfa813c9290a82) (w 0x2b944685029844e 0x1c84807502b918e 0x1494054801ea01f 0x6b2816c663036e)) (q (w 0x7d616482c703ea 0x24825e9c4e317a5 0x2f4e5e9892f0996 0x65a817cb1d1255) (w 0x23d20cbc015056a 0x23cc48088f91af6 0x8c415582689af7 0x35d61e78d74a063)))))) (q (q (q (q (q (w 0x165c29280ff0bbd 0x32c66588924a067 0x237a7bdcf7b12b5 0x40d647688e50a82) (w 0x32516c45f1459 0x108c1c750378086 0x40e634788fa871f 0x135c483503b91fa)) (q (w 0x3f5446d4cdd99ba 0x30b481fc737207b 0x410e50c8b14a083 0x253a69dc77d1a75) (w 0x409c4985023a046 0x4116811891ca04f 0x31ec4838faf122d 0x1bd4098885898f7))) (q (q (w 0x3ebe11882ad1f6a 0x20847dac0291f2d 0x411e22c90031ece 0x35ca824c887186d) (w 0x5ec146504ba016 0x30be0158c2ea09b 0x14927d1cfa30059 0x2dda827c0b50b2e)) (q (w 0x247a828c68f019a 0x19cc47e50538a82 0x415e0e082e4a0ab 0x4f282cc84b0c95) (w 0x5dc016505b836a 0x417611f85fd1f46 0x417e21184270c5d 0x842830c0b505c9)))) (q (q (q (w 0x8fc82b506382d2 0x2f7611f8bdca0af 0x2d8e378851f16c5 0x2e9a832c2db0cd9) (w 0x408401650678ef6 0x35d623287bf1aea 0x1b5620c84270da9 0x253214fc29f1125)) (q (w 0x2b92834c9110c66 0x137c4854ae5888a 0x41ae0b7821089bf 0x381a836cdc705b9) (w 0x40ec3ac506f80ee 0x41c657888c8a077 0x139648284e51235 0x3ffa839c2b9051d))) (q (q (w 0x17a44aa4fff9b46 0x1d6434788fca0eb 0x243c31f88a0a0ef 0x414e8298942a0f3) (w 0x41ee46785411191 0x41f6489863f1149 0xb283fc2330de9 0x40ca840c5a30b4e)) (q (w 0x6d417250838f0e 0x8c437a5085847e 0x42263478b3ea10f 0x422e44b81611191) (w 0x252a846cc391205 0x2d4294508f95c6 0x424e2329091805a 0x71284ac1e90619))))) (q (q (q (q (w 0x425e52f82e3040e 0x426629483f11b8e 0x137e27284db09bd 0xb2272c01d1cd5) (w 0xf2c0064e6b8796 0x42766808ee4a137 0x1cda84fc5050925 0x1a845e650a185e2)) (q (w 0x428e6fd84c0979b 0x3f82852cf9d1799 0x1bcc1724fe18aa2 0x25ce4b9800ca14f) (w 0x34043768cf505bd 0xfc42bc4cf58dda 0x14a47728fe101ca 0x2dc39e8d0105be))) (q (q (w 0x2bc1e2801ea153 0x42ae23285230a42 0x8cc05b90990e79 0x2a7654e875aa133) (w 0x3a126edc2411bb5 0x42b611f82e50422 0x5947c18d851fd1 0xc7401641659426)) (q (w 0xbf44d84f83863e 0x42be2d489cc9fd3 0x374a7d5d09b1f55 0x58413e509b87aa) (w 0x42ce7728ad8a163 0xb8a85acee51a3d 0x149437990b78cba 0x88416250b9933e)))) (q (q (q (w 0x3b9462550bb85da 0x3642944c4ba166 0x22264268888a17b 0x42fe0148597069d) (w 0x2412860c0611a99 0x32275c4e309d6 0x1482861c08306f6 0x290c571852b1d12)) (q (w 0x153c6dc4e899096 0x431e2e08d4ca18b 0x34e07f80d3023d 0x383a864c7850ea1) (w 0xbcc6f84e0f83ba 0x432e1e484009be3 0x19fc1e485510801 0x433e0dc801ea19b))) (q (q (w 0x33da42bc5ff10ad 0x2bc8674cf78e4e 0x1d4a867c2df05ba 0x1002868c6ff1a2e) (w 0xf2421d83650aae 0x371c86750d38cfe 0x3b9479250cf8466 0x25b42188b089e4b)) (q (w 0x5e00b8995102a 0x316a40ac2412151 0xb2584c601047e 0xb942d38c5b837e) (w 0x2dc12090a91496 0x340485950d588be 0x1bf400750d7816a 0x6e40ab81eea1b3)))))))))) (q (q (q (q (q (q (w 0x433286dc2f70432 0x3aac00f50cd887a 0x2bc2944eab8466 0x42a465c802ca1bb) (w 0x38c00f4cb98482 0x437e1e48cf8a153 0x43862ff83d1109d 0x35e401686a12011)) (q (w 0x7dc3d350098c02 0x436e34090daa1c7 0x2dd2872c21f0129 0xb2873c5450cf2) (w 0x1c0484f50e982de 0x382611d8e08a1d7 0x43b64728221116d 0x43be47082211165))) (q (q (w 0x2f7a878c9ab0ea1 0x1a846324bdf8e46 0x111446450f3981e 0x43de7b38d4ca1eb) (w 0x1d2c4c28b8101ae 0x156437e8ad718fa 0x43ee0d882dca1f3 0x2c462908b110a49)) (q (w 0x1ee287ec8171a05 0x81c16f50ff8442 0x1bb475680af2203 0x441611f82e2a207) (w 0x437a82dc23f20b5 0x1ba485250df8cfe 0x2f665ec8fdea14b 0x2502577c29b15dd)))) (q (q (q (w 0x133c495510789d2 0x213c79251099282 0x44361e489aaa217 0x602887c0b70019) (w 0x22da888c2050266 0x138c48d511389d2 0x17047b3511589d2 0x215e2328856a22f)) (q (w 0x376a88cc5a50ed5 0x2da637780b716d2 0x35d288dc9f11159 0x35c26bac5ff07a2) (w 0x2c240064d719faa 0x3b3c47c511d8646 0x447e7f7905311e6 0x1db2890c3290059))) (q (q (w 0x89c1635123864e 0x22bc22290fea24b 0x2552893c905120e 0x5547725053a0a6) (w 0x1c046a6885904da 0x427628c909ca253 0x1dc2729c3211ca5 0x1cac87f512b861e)) (q (w 0x430638090c0a1ff 0x1daa896c5050931 0x303c6bc512f8d3a 0x44ce3bb912ea263) (w 0x3e7428b86e918f9 0x44d6103867d1dce 0x25f2885c3cf2215 0x42f61e79131217a))))) (q (q (q (q (w 0x3e5a89bc2412139 0x44e656c8d4d0212 0x41c285dc7212175 0x2322838c91d2116) (w 0x422e46f908b18ce 0xc2a89dc3f10a51 0x119c40a513d81ae 0x44fe192800d102b)) (q (w 0x2c428a0c71d0e65 0x1ee2588c01b07fe 0x24c446b8445044e 0x25d28a1c8ed1246) (w 0x83c89049758792 0xf3c42751458ede 0x14a41f88522909f 0x1482580c0431602))) (q (q (w 0x22a275ccfe11d72 0x451e46788c90f1a 0x7a4f9c9f30145 0x14a28a4c1e901ae) (w 0xa400483cb0172 0x3eee0148fba8797 0xf528a5c9af1259 0x2cc4456514d8842)) (q (w 0x1504738514f91e6 0x146c34290069ce3 0x3b2c29450079362 0x273c0164ecb8a42) (w 0x247c3478924a2a3 0x243c3478914a2a7 0x12e46fd8ecaa2ab 0x13d422f8a6b22af)))) (q (q (q (w 0x456e0048086a2b3 0x1bd46b985ff2015 0x1bec2da82311f5e 0x455c25d515d855a) (w 0x160c629515788be 0x4ac006515f86e2 0x458e4138854a2c3 0x2262696c2271a59)) (q (w 0x79413748998c7e 0xd6c48a516583c6 0x402c42c5167924a 0x153c27d8492a2d3) (w 0x2074499516b88b2 0x82c0c0516d924a 0x14846fd8fbca2df 0x23728b8c45f0a46))) (q (q (w 0x54c5d651738c66 0x3c36786874ea2eb 0x1e047b489b11bc6 0x18d444e51778dee) (w 0x45ee31a8890a2f3 0xfcc1fc90331621 0x154c5818de31a2e 0x11c2588c6f70f06)) (q (w 0x2a844734cd399a6 0x245431f88a6a067 0x149420a85dea2fb 0x45fe06b80dd069e) (w 0x24233914d0a51 0x23c28c1cb392303 0xd6c66951858c66 0x33455251878bce)))))) (q (q (q (q (w 0x23cc48088c511ea 0x462e47d91899206 0x2a8446d518d91f2 0x464615682af231f) (w 0x46368c8918d11b5 0xab41578ab92065 0x335464389f2a067 0xb1c456911b0d2e)) (q (w 0x36145fd875b058a 0x1eec50987f50896 0x3f5443c88730fc6 0x240461c8e772082) (w 0x23cc4f9c9031f3e 0xa5c55c82b10bce 0x14248b988f92066 0x14ac389918d146e))) (q (q (w 0x20044894d8591f6 0x446e22288f4a067 0x40fc43c918d8f76 0x179c4808c2d2327) (w 0x14ac46d822111e6 0x2d728cace7b0df6 0x206c8cbc8f100b2 0x30b481f88792333)) (q (w 0x13dc8cdc8f31202 0x39ec37d852b232a 0x179c4f9519591f6 0x23cc14b8aa1055e) (w 0x23e44f9c50911b6 0x465447d87190a56 0xe526c2cd850df6 0x82c1d783310052)))) (q (q (q (w 0x5644fd87d50316 0x2401e83fb07ee 0x38c0338579000e 0x3b44118826b04d2) (w 0x464c480519589ca 0x240c7cf88ad0442 0x462c8ca91938bce 0x236c280852b11e6)) (q (w 0x236a8c5c70f0e12 0x464438b5189a312 0x462e6c2918b2312 0x1bec8c8d19311b5) (w 0x462e29588f32316 0x87437289b504d5 0x462c27b9184936b 0x39f68cd8e7ca327))) (q (w 0x3f746cb81310de9 0xed41fb857901c6 0x2ae45ec837b1582 0x139476882b11b8a) (w 0x464c38b845f0972 0x1c5c29589f32316 0xed1a326 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1008898684031033397),(7,9003002018100078518468),(11,58487999441027179251516035714464972828),(17,206716306989112),(18,222656339492894),(24,8523413693230766112934),(25,567654461237064957555474871973295283519509),(26,1270064574820999191),(34,134155586429075),(35,130307363242181),(40,29017651170518961221894172),(42,11363757330148387864605),(52,116560313409685),(57,11437553313642615029791),(62,1715941285204574270),(72,106390084249006641569701961),(74,69124237313667704336075293944535506994),(75,206716306989109),(77,27505866598602031528951835),(78,1747441190875791432),(80,1076487319635878103),(100,470971068452286386016636526280717447315474),(102,115759333264102050484641877),(103,11363613216609780801565),(105,1319067),(119,1720444884831445023),(120,1148547112294277310),(121,14056689230934203318292),(123,234990830497429778502634409714205390643932748902211612),(125,945879886451073128450752921631),(151,806241101665296520),(160,119855156830301),(161,2804202359321729925138),(163,1008926177526521949),(164,3136257270044453732370),(166,114852565094392136166973485),(177,31132717844420014532444178),(178,8377214591768025176125350966452286),(194,1008921229322182856),(203,614078712491954935340270403748),(222,1058459173606678686),(233,1144037464950333535),(250,52178243294709244542988366859307597850),(251,1711436586065240109),(265,4259959620605676836575634327325539451248533532),(292,66498779238544706291056787),(307,1067454278904684692),(312,8523364153085176234130),(335,92367097372727),(336,12214804537),(338,628943363761993171978040287433),(351,1873567272162672734),(361,140204444598494),(372,11437553315291949621270),(373,1376377),(378,2804179850670448672796),(387,138551150198964),(388,76170591776986187913904325),(396,1751970081485447198),(397,2877975834164675854366),(406,139650796044470),(407,1121514519010992287),(412,1459212463790161989),(414,12027736557651680100423),(421,69521204585167352296407176),(423,70730351792736862132076698),(428,102763306749625409194270793),(439,12617969311018197213206),(450,968387732694122642),(455,1035950523265114306),(485,67103463608385938268831900),(515,1720444884831838287),(516,542282120255365823015448395923),(517,312067686534668463266334283487706191696432802788769810),(520,4259907893365913860194526442610457734355157058),(523,963885232645791938),(525,140753327743152),(534,479138343779741987957084058753565821599774),(535,15385134050510482464818),(554,218259165700130),(567,762599174861357561160967536676),(593,93694961127440391994794022),(617,1117015867253129305),(623,1008922878186299481),(626,1135030266232471725),(629,116561655308377),(663,1022418282630906004),(665,1153060609204248669),(671,12544222867670566584397),(675,14020088513049399828509),(678,1765480878152605755),(695,1135030266232520916),(696,8265136760400524181693),(697,112161730027669),(704,103366736641765695558377542),(728,1144037465621479638),(730,1099007515789009059),(735,73752592523266994365243547),(736,12080865429),(743,77682486934780420736827588),(770,8781690634857772146863),(773,1032479776197290039962644398130),(777,2474696634492708073595776679690260),(795,1053968767917170794),(833,139104127639708),(842,14093884496543895765071),(874,1153051261945897136),(883,1945622115810689074),(906,1153058408301519029),(926,999920078253678739),(927,1008922878186094661),(931,42041419738501363254889424567108124818),(932,9445872510601205817467),(965,213859441066002),(966,12544222869869589839925),(967,216058464321554),(968,26374594578),(969,127008694264009),(970,220457182003228),(971,900818887225417780),(972,631421359017859747929715425426),(973,3449209),(974,1071983720075288751),(975,3514709),(976,3547445),(977,12654903335411828588576),(978,145690391314460),(979,213310356422684),(980,7707630123940640769769795096002590),(981,217708402933788),(982,130306960498860),(983,222656205258780),(984,1909593318791725106),(985,213860246470686),(986,116561655308372),(987,217708537167902),(988,1860053722890649650),(989,1896082519909613618),(990,136905573728345),(991,990912328639266975),(993,1022439721631121555),(994,138549740404857),(995,130857387614403),(996,3219739),(997,1153058410180813001),(1000,3219749),(1002,1121500773102297238),(1003,3219755),(1004,3285291),(1006,126035018123767474849136666),(1008,3416373),(1009,3449141),(1010,1099007515788984483),(1012,1013431976647631002),(1013,8781690577125961613367),(1015,3449143),(1016,314466089639660999469861101618),(1017,3547447),(1018,3383611),(1019,3416379),(1021,445696196469080021303998955562),(1022,103366625961301253300871199),(1023,3383639),(1024,3800452668132514504777),(1025,3383643),(1026,2711877),(1027,3252549),(1028,3252551),(1029,3763473600595984924690),(1030,3187019),(1031,3219787),(1033,1099007515789025443),(1034,9298158932676165722259),(1036,36573400640615597048528916),(1037,3449173),(1038,27808503967444253914079282),(1040,128656686538949),(1042,3449175),(1043,3514711),(1044,3416411),(1045,1878068121400131634),(1047,3514715),(1048,93696436884974090198638642),(1049,8523395679381676802206),(1053,3514721),(1054,1040449724510290088),(1056,3416421),(1057,3449189),(1058,3481957),(1059,3449191),(1060,4612235518062247772202),(1061,3416427),(1062,3481963),(1063,8781708649257691111597),(1065,1396163717401862197),(1066,1927607717301207090),(1067,1058466322244468931),(1068,73751264213560905136619668),(1069,959367887847751827),(1070,71939757254721205549359317),(1071,12617996333166656790595),(1072,136354475982937),(1075,73752592536779443454714057),(1076,8781713157805590323373),(1078,1099002568590680211),(1079,264948790558036187702056411191),(1080,119859250700411),(1082,37783433413506081285963832),(1083,968378385838825619),(1087,115154685747236362636640330),(1088,1638441),(1089,124259109609619),(1092,3137899),(1098,13423149177),(1100,117659019165769),(1114,9408843879270526378036),(1199,1117015867253227609),(1200,100067638714425),(1201,73751264213560905203736724),(1202,8523301092793580413097),(1203,1040455772025462947),(1204,1071986469458452675),(1205,12544200351321898524740),(1206,215509513912350),(1207,2877989338365145890834),(1208,68312389428000567644946627),(1209,74054787057655958673309842),(1210,8781708649257825427661),(1211,8523409194030192017609),(1212,128657222557782),(1213,1139540462862508220),(1214,9408897944465281007823),(1215,185272944148510),(1216,1148557009912447166),(1217,1148557009912447198),(1218,16980484252),(1219,3383607),(1220,106390158035981836896362576),(1221,2804202360970796040210),(1222,4949489840399399017178788863074482),(1223,2810197),(1224,1062978719374139562),(1225,9002984002601856041117),(1226,216059135492124),(1227,2878034374362090684444),(1228,140203773485214),(1229,14698569890),(1230,1148548761293119647),(1231,71032583247640519694049452),(1232,106665178718370),(1233,1148557009576886492),(1234,8781708649255677542556),(1235,1148557009576886460),(1236,13020651699),(1237,139101912670395),(1238,93695551328666912121307177),(1239,11437373172956122243122),(1240,139103053766828),(1241,1139541013624758459),(1242,6896623436807041948625028531265587),(1243,140754603040958),(1244,544759813722670512407171031194),(1245,1099007517198532786),(1246,215420307399721715249061445652),(1247,8154316667325106069658),(1248,140202699612334),(1249,1139541563380875466),(1250,140204712640687),(1251,6287802019077125185725624383627314),(1252,140204713033950),(1253,40545916528978670063829794310695854130),(1254,140754602934479),(1255,140204712902863),(1256,140204712902846),(1257,1103486374928408746),(1258,1148531167496462494),(1259,140201558532283),(1260,7010609527555657932954),(1261,8191345281054270775475),(1262,1153060609204003019),(1263,16040845503),(1264,1630371791967707210),(1265,1121520566123536562),(1266,129208120066218),(1267,1071985917487964323),(1268,131404995608734),(1269,1148549312122773662),(1270,131404995747998),(1271,1121518367436087446),(1272,11363757331797856657444),(1273,2832537686216010615784748958994788135182540892),(1274,9187518998432269516950),(1275,136905574064344),(1276,136905574064343),(1277,1121496924677259414),(1278,968391031363518614),(1279,179775386009630),(1280,1040455773166575782),(1281,314473646274547786197221392422),(1282,3137879),(1283,2576168110282276200281137467670590),(1284,1040449725718405270),(1285,1053954476615459010),(1286,1153058410180911317),(1287,14020363234275937181756),(1288,1148538315932745878),(1289,3383679),(1290,3137913),(1291,136903694655657),(1292,3416405),(1293,999917878962200774),(1294,76169189234393008266739765),(1295,240188176051530728291399254052),(1296,1040432131384615062),(1297,210564597612600),(1298,228706539470904),(1299,8670969634171383210138),(1300,1715941285204705342),(1301,127008760971375),(1302,986406529182982294),(1303,1148541614467752086),(1304,102266125508775),(1305,14093884496543493087294),(1306,2548021),(1307,1153058410180829385),(1308,119860189937705),(1309,140754200223957),(1310,136903694672053),(1311,75263823616291722141278388),(1312,136903627808952),(1313,3416445),(1314,3121529),(1315,140754603008190),(1316,73752592536779443454714051),(1317,1058466323385409690),(1318,1391679361644118066),(1319,12544182334724164321333),(1320,140204712927439),(1321,136904298897592),(1322,140754199961781),(1323,1139515171880214682),(1324,124826276897692723404488783),(1325,1121530461929676984),(1326,117112149917858),(1327,855787295844245658),(1328,1720444884831821886),(1329,1144036913717887150),(1330,139104932864201),(1331,13208440772759499882534),(1332,1121514519010910377),(1333,1013430327178879126),(1334,106390084249006641771118624),(1335,113262516822174),(1336,1071983720075550921),(1337,1153061707843354831),(1338,1153061707843297487),(1339,1153035867709300912),(1340,136904298922197),(1341,14093884496543493054526),(1342,1148521271623344282),(1343,1071983720075288745),(1344,136903493492920),(1345,3121493),(1346,216059739791394),(1347,1121530462130856105),(1348,8080529691030267969683),(1349,1035941177416278213),(1350,136354475606112),(1351,71939794188723605458084010),(1352,777464128104366579399537344538),(1353,232760535926521445027263594516),(1354,314473646016410479799841710150),(1355,9445795944459470119113),(1356,140204444573918),(1357,3137917),(1358,38388007008282538612064318),(1359,13909268418326325510214),(1360,1144037462735388731),(1361,13909259411126936551492),(1362,14093884482798926389303),(1363,140203236540582),(1364,9003069580890380656821),(1365,6789194548878142365832),(1366,127008761372879),(1367,140753327751343),(1368,1153052360450629801),(1369,1071983720075485385),(1370,1153061706232570032),(1371,140751381553328),(1372,13423149159),(1373,15436677288),(1374,9372067505057135509588),(1375,1153048512159940783),(1376,121510263562434),(1377,1121515610670022728),(1378,8523413684433464918178),(1379,5111771402567281864138860839665860),(1380,1067481769648562348),(1381,77380587606835733886230722),(1382,1071983720075223203),(1383,15503581347),(1384,8523224525002375504008),(1385,100067571908759),(1386,139104127525077),(1387,140754468643004),(1388,999920078253891738),(1389,73751227320066710067929236),(1390,32342123319906909152313362),(1391,4095654622004349616158),(1392,11363577188362517651506),(1393,208915598762076),(1394,103366958029716727928627273),(1395,623979210676156382803335020698),(1396,15348087433927814856726),(1397,206716306915381),(1398,60154260306527267293853995468885344298),(1399,11437526295343385714710),(1400,11437373169657520209958),(1401,1121517267924459668),(1402,128657827389637),(1403,208915598762044),(1404,139104933019832),(1405,1751948089373245458),(1406,115461787854216796399157358),(1407,73753109108662251763941538),(1408,70730351788228314701947027),(1409,9445872510600535040188),(1410,127006882062499),(1411,8781690634857772146851),(1412,1071985916682657955),(1413,12544200349672563974164),(1414,140754199945385),(1415,9187302805307043135638),(1416,76473745582605979304280245),(1417,3468379745758248099893),(1418,12544200349672563974212),(1419,129756332163183),(1420,12544200351321898524745),(1421,38386789383549439405645877),(1422,12617996333166656897079),(1423,3088727),(1424,8634085102639039438944),(1425,1711471770639220828),(1426,123159664599129),(1427,15705358435),(1428,128658297348243),(1429,1071986469458731210),(1430,14130620340011451170884),(1431,3137847),(1432,11363577186163293044772),(1433,1121530462063894712),(1434,9187518998432739565704),(1435,72241988714110318246510746),(1436,1099006967375159443),(1437,9002970478057132163219),(1438,3121505),(1439,4686036005155968368732),(1440,4686036005156035477596),(1441,1724947384947671100),(1442,1711436584052023349),(1443,12617996334815991488567),(1444,12618469245762616885335),(1445,9187577550726460317912),(1446,130855843790957),(1447,70730351788226115544768659),(1448,1040453574143418569),(1449,981902380739748003),(1450,1071983720075174051),(1451,604183051228544081255485161618),(1452,140754603008222),(1453,140204712976606),(1454,1531274456545697812),(1455,981884780365406231),(1456,837767947586076827),(1457,71032767728592055201939643),(1458,1720444884026744894),(1459,73752334156245677089636499),(1460,71032767724088454567911571),(1461,1544804499364626526),(1462,16980582616),(1463,1099002567986733239),(1464,1153061708111864030),(1465,15772475590),(1466,1711437685778645084),(1467,14093884498193632993367),(1468,309521886043781438182393348146),(1469,15532581899011789332513),(1470,11363464597822077575204),(1471,302086991736597595949030228018),(1472,139104127262869),(1473,8043757814362546061384),(1474,12080996517),(1475,126458467663945),(1476,73752813870676832989659316),(1477,8191322758108935610527),(1478,117661166788694),(1479,1153061706769293471),(1480,127006881947811),(1481,102266795630643),(1482,12544222869869992517705),(1483,1878068122004111410),(1484,140204444647640),(1485,1153061706299465897),(1486,1884233),(1487,1884360),(1488,140204713124055),(1489,9445854496202361069736),(1490,1153061708312830127),(1491,140754602647727),(1492,8781690623862655934622),(1493,1067476271016558792),(1494,73752297244741481692168338),(1495,12544348973408069525572),(1496,1144036913717919918),(1497,112712626946228),(1498,139103322218668),(1499,139103053717676),(1500,8707827083075684679856),(1501,12617964804669790797879),(1502,14093884496542821703711),(1503,126941823295046977894154269),(1504,77380587606827486407917723),(1505,77380587606837933849141458),(1506,9445872510601205874844),(1507,1040435979809480854),(1508,1720475121737383995),(1509,8523251547150365376681),(1510,1103511114074251439),(1511,126458065264724),(1512,981901272838471763),(1513,136353804877913),(1514,1099002568590942386),(1515,1148548761561784510),(1516,67103352950441143818428595),(1517,7969961829224622350486),(1518,1058450378654703779),(1519,1720444883825385566),(1520,1153058408234557624),(1521,1071983720075436227),(1522,1711436585126076507),(1523,855787295844130979),(1524,972888029558087751),(1525,130857387475139),(1526,1711437685778645052),(1527,314474552895283164455555997766),(1528,28413003779752412666306598),(1529,140753461944496),(1530,9187519002281500098761),(1531,950363987597811866),(1532,12618144953603694714950),(1533,1720444883153936415),(1534,14093884496543492792351),(1535,11437481256048577101871),(1536,1121517267924459716),(1537,14020088513049064284189),(1538,767556375848779145243385061426),(1539,1153061707440644286),(1540,1067481766225600674),(1541,1153060608666992821),(1542,9335110951675620638893),(1543,15906726044),(1544,12617996333166656921670),(1545,1004406083547447455),(1546,77380661281220939132428446),(1547,1148547113099509926),(1548,140752455327920),(1549,71939794188730202729169068),(1550,8781690634858913194150),(1551,1135019818724262044),(1552,9298167940976408502452),(1553,8633891473697612832933),(1554,136354475868249),(1555,304561662667983292341269348374),(1556,122609909031058),(1557,1099007515990450354),(1558,139650460000379),(1559,1144037465621446831),(1560,1720444882952609847),(1561,309514329740872988889262284853),(1562,1144042956669296749),(1563,14094150241908870299742),(1564,100064081469499),(1565,8634085152667758051421),(1566,128657491206267),(1567,1035950524204638402),(1568,122609909285015),(1569,138554170097787),(1570,71939757146614470708412578),(1571,1071985919098699932),(1572,8781708649255543267484),(1573,604181842634887472537258066092),(1574,631421359645211193615417008303),(1575,139649252049017),(1576,9371954915616207380573),(1577,12617996333166656798775),(1578,8781713147908308115632),(1579,126458199482454),(1580,13624737989),(1581,1058459174680486046),(1582,1004421478052601992),(1583,140202699579566),(1584,9150593986731625611357),(1585,73752444958323253143847060),(1586,8781713157803979694253),(1587,11437260581316170539046),(1588,1144037465285902431),(1589,1720475121737252923),(1590,119859250716795),(1591,819754099503210553),(1592,98967321780281),(1593,12617996334815991488534),(1594,213860716535842),(1595,139104597319867),(1596,102265856663610),(1597,1008923978503880793),(1598,1153060609204248796),(1599,1878059874593038386),(1600,1531277205727518773),(1601,945892580172179104599559045199),(1602,8265123247402617921620),(1603,11363577187812761837597),(1604,126039003160936394095476786),(1605,116559507824724),(1606,136354877866025),(1607,12544200349672429731917),(1608,138555109474428),(1609,1531271707766587445),(1610,12617996333166656921622),(1611,15436415097),(1612,1071986469458256035),(1613,38387896273768302011465778),(1614,314473645831970057910187647026),(1615,999916228754325590),(1616,139652607467579),(1617,136353670299732),(1618,94907650407133269037899826),(1619,1270046982970499095),(1620,1040449724778659998),(1621,75263712913305982071062686),(1622,8523382168581385207958),(1623,13020618931),(1624,1144031967324389459),(1625,12618144956902162472982),(1626,128654940856372),(1627,102762052371028396944760900),(1628,41875185104438074080731194292605976723),(1629,15385147566257972330546),(1630,1103503968993730758),(1631,106389051208817217095852063),(1632,12618072894360322195535),(1633,12544200349672429494291),(1634,1139534415213011092),(1635,123710025162926),(1636,155585995964444),(1637,1153058410180911305),(1638,1022575347712839689606684459026),(1639,9003024538297440051348),(1640,139104932864216),(1641,302086991662810618554680377394),(1642,1342130966160039973),(1643,12618117933655130808342),(1644,1139544861244620988),(1645,104576584825608357357985818),(1646,1117010368754819161),(1647,569519823655680271254642270358),(1648,129208120262822),(1649,9003002018100078551241),(1650,9187518980837935972488),(1651,127008828309650),(1652,15504007314),(1653,12215083159),(1654,1148544913002586302),(1655,1121500773102297254),(1656,1878068120326152227),(1657,1896082518835634211),(1658,9039904515644231999642),(1659,123153826144352),(1660,1062978718233223331),(1661,8265105217059244384345),(1662,9445746396616225063068),(1663,586854307718535750471763902618),(1664,855786745484386458),(1665,1531274456680013877),(1666,139649252048999),(1667,12618036870511105531959),(1668,15532708003100159041586),(1669,9445746396616225005728),(1670,69521204585165703364550792),(1671,1013428676904665224),(1672,26297272829388478740840489),(1673,8117553796212875288733),(1674,1400686560898859058),(1675,139101912670389),(1676,31133049908326391303356434),(1677,138554371817629),(1678,860289795624386715),(1679,990912328840634522),(1680,29319919527919615060926517),(1681,1715938534814793778),(1682,3136257265096450080786),(1683,25692219556208013668950034),(1684,8523413684433666367667),(1685,1040440377990373555),(1686,302086991478316149621945491511),(1687,26106159122),(1688,1004406083547381919),(1689,1121520015763865736),(1690,1058472921193439433),(1691,1062978720179380399),(1692,945879886451073128450752921647),(1693,1148554809278423230),(1694,12544182334724164263965),(1695,12544330956260780974100),(1696,36876702051712625482858546),(1697,37782289566742077260628021),(1698,12175256455500821782597),(1699,37783433413505531530149944),(1700,2474709015706600359817204619206709),(1701,1693419986183954488),(1702,9003002020299101733012),(1703,11363640236558076231700),(1704,36573253062157757671997462),(1705,37782916625420250870333460),(1706,1787975785941057554),(1707,579413671530262612657850040474),(1708,9408897926320587399322),(1709,1144045709810909342),(1710,8781708649256550097071),(1711,1693419986049638456),(1712,8670825501388973662362),(1713,14020088499304699224117),(1714,1071983718196175017),(1715,12544348970109601751060),(1716,1711436584052285500),(1717,1711436583985127484),(1718,12617996332616766865463),(1719,15385134050510079713299),(1720,1711466822836781115),(1721,69520023853916902279889046),(1722,1062978719441445059),(1723,140754602672223),(1724,1062978719844098255),(1725,102767992835180607967002692),(1726,12618009845614873600022),(1727,1720444882751512638),(1728,1153061708312830135),(1729,12618144953603694714902),(1730,42540448221153679375823379479739924666),(1731,9408807852129016660127),(1732,855784546461073431),(1733,103366958043229176145305673),(1734,1139534964834582706),(1735,8818611144054810575008),(1736,14362566807),(1737,1153061708111863998),(1738,1387139475112747028),(1739,75262569062031781549850772),(1740,66801195160903945496641682),(1741,102266259726501),(1742,1139544861982859484),(1743,4787228079226556281432398798028962),(1744,1040455772025438319),(1745,851282594758877330),(1746,981897982089142466),(1747,1067481768373346498),(1748,1720444884026613847),(1749,130305551278274),(1750,995399983804268701),(1751,103915929641106),(1752,7896156824236415303826),(1753,122609909522583),(1754,8781690634857973473426),(1755,1071983720075223209),(1756,9445746397716005167305),(1757,9445872510601206137013),(1758,1153060609204125883),(1759,3137883),(1760,936859236700815528),(1761,15385134056557192298533),(1762,136901614280841),(1763,112162871140533),(1764,9002929945110931480740),(1765,127008761045161),(1766,1139515171880214698),(1767,1153058410180567209),(1768,124808261599429),(1769,990912328102273171),(1770,124808798503109),(1771,9187455940339495567509),(1772,93091900062088041737895956),(1773,986391685037899923),(1774,1035952723227951303),(1775,1035952722691031239),(1776,73752297244741481692168343),(1777,1153060609539801308),(1778,1058467972988494019),(1779,604178819176496170611919519890),(1780,1099002568590778546),(1781,7010605019007691284634),(1782,1071985919097937995),(1783,855787295844245531),(1784,14020088513048594522141),(1785,103366625961301253300936735),(1786,7748727257969705503761091743334431),(1787,837759151493054619),(1788,1099002567986421907),(1789,126457461932231),(1790,6789212563826609037448),(1791,94569275646117),(1792,9003029041897000100023),(1793,38388007008282537538076732),(1794,107214464581781),(1795,11437233557519181594646),(1796,855785096552456355),(1797,8781713157805590405283),(1798,1139540462862295221),(1799,11476992165),(1800,12618117935304666701846),(1801,1035927981867253927),(1802,127008760520743),(1803,1029994525689216141678560600102),(1804,819753550150434983),(1805,1711436585125765173),(1806,11363577188362450542642),(1807,73752813906716077113884835),(1808,604184260228141665530066305188),(1809,98966986522773),(1810,2576168106353267286533591844503574),(1811,1148520721666203814),(1812,1040455772025430179),(1813,106390158162085375443140688),(1814,1099002568322490546),(1815,11437553315291949621286),(1816,1103481972586381366),(1817,8781690634857973399710),(1818,972891332455989384),(1819,114855996598637757629038689),(1820,8191327264458147291295),(1821,131405465313438),(1822,140201558532279),(1823,69823804871354847736512678),(1824,1148554810620649687),(1825,7047484994707095077000),(1826,7969948313477736579208),(1827,138553901514876),(1828,140203773247646),(1829,140203773403359),(1830,16712114300),(1831,138551887888487),(1832,9187491972986214858948),(1833,1153061704890245278),(1834,9039904513996642443465),(1835,1153061708111470767),(1836,1153061708111790287),(1837,1153061708111732943),(1838,166074910855780030900442387515433065832498),(1839,41376886793488085464959554867162308762),(1840,302086991847296073690285252658),(1841,1135011022027194517),(1842,7010591510958326538409),(1843,1153061707239186583),(1844,102265051635863),(1845,986399931912011934),(1846,67103463608383188885553298),(1847,37783433354953788840624178),(1848,309521886043781440931508166706),(1849,9039945049691890835657),(1850,1053963822665654466),(1851,102266796671027),(1852,309521886043781438182393339959),(1853,16712114228),(1854,628949710105929210731747401820),(1855,9408915964910835785879),(1856,16040911006),(1857,68623971450505355584214635521765949470),(1858,986401580642582683),(1859,1103512766093451455),(1860,126038708035597594008600683),(1861,314473646274709936676339695666),(1862,9187491980683735875782),(1863,8523224523902394065032),(1864,9187514495933093601479),(1865,97318457401512),(1866,1103504516601798815),(1867,11437553315291882373142),(1868,123159329726664),(1869,9445804952208010731720),(1870,126457260441652),(1871,12416589961),(1872,569517707961677441962400489649),(1873,968380583385489559),(1874,109963243364404),(1875,990912328639176863),(1876,8191322759759008489673),(1877,8080592741425252499626),(1878,9039890987802718191773),(1879,14020097521898660520021),(1880,1071983720075485387),(1881,1148544913472209071),(1882,7896134315035445149847),(1883,69823399110542519071654035),(1884,71032693937112161205977247),(1885,7637866384454172639403),(1886,119860459299015),(1887,139654889947259),(1888,8080633286467893411994),(1889,529900603504439915668638515355),(1890,123709890928812),(1891,100066162565269),(1892,67103352950425747769753749),(1893,8191340772507713486999),(1894,9335124487216131555484),(1895,1711436585058967637),(1896,23204148725484882257634352844539505516367902990433),(1897,4686017980310755983416),(1898,1121530462735098057),(1899,122608902652055),(1900,1067477920552427668),(1901,633902376736029476273035395222),(1902,1148540515224502446),(1903,73753219599959565679304852),(1904,633901773675135267855645646996),(1905,103915929772194),(1906,121510733455532),(1907,1139541563380678826),(1908,9408879933364098293918),(1909,115461787854213491823665214),(1910,1148544912465666214),(1911,127007486189734),(1912,4021732515179359797276),(1913,16040943774),(1914,5131989433243117727418520215707794),(1915,945824577910286286124113838110),(1916,14295916630),(1917,9408879925118163730598),(1918,614092010897340635094344597668),(1919,1148557009576755387),(1920,1139532216055341243),(1921,264946674347497482404600463388),(1922,7859263338287885222045),(1923,539799590273130441112164728978),(1924,1153061707843092655),(1925,9335002860335821774996),(1926,9445872510601340354741),(1927,1153060609204125877),(1928,75264635128894884081377443),(1929,126458199867478),(1930,9445872510601273188533),(1931,1148554810553442505),(1932,140204712829109),(1933,119859250684011),(1934,1121513418693992617),(1935,1121518367436087494),(1936,136901614297225),(1937,8781708641010212880551),(1938,8670969634171584471212),(1939,75264377018611734270156972),(1940,8523224525002509721750),(1941,1062978718635778217),(1942,1148548761762881719),(1943,1148544913472413879),(1944,9408879910273146044591),(1945,8781690634857973473438),(1946,1878069771338784859),(1947,4949432885484930810040414958166162),(1948,127008828047506),(1949,855784546662473897),(1950,69823657405502942164009110),(1951,571995401465880107155968999574),(1952,579423343010606505986220114079),(1953,1040435979809628329),(1954,77077839584549566758051999),(1955,1153052360450621608),(1956,999917328065290387),(1957,1153051260939133103),(1958,8523418197381021769911),(1959,8781690634858913095846),(1960,9408879927317589729454),(1961,631419243434582421274960904354),(1962,1040449724778561682),(1963,8781690634858912825490),(1964,73752444949314404689019026),(1965,7010587004609718722710),(1966,1071983719337238694),(1967,1148547113099706558),(1968,12618117935304666701894),(1969,102766738411480520912969796),(1970,70730278001252019864117402),(1971,8634067138824910708890),(1972,140754468380845),(1973,9298194960917522522197),(1974,1144019320927740062),(1975,842270998262964375),(1976,71939757254719004244091050),(1977,8781708649257690824860),(1978,123153691680853),(1979,14020534418892412371052),(1980,123159665344601),(1981,9372063005311704694879),(1982,139654890078331),(1983,9371954913422955495513),(1984,1099005316765728931),(1985,113262516986039),(1986,75264635128894884081377444),(1987,1697985710902722622),(1988,7859159753297432559780),(1989,138554169614459),(1990,963886880972759098),(1991,1053968770869780564),(1992,1099002567986569379),(1993,94905289075240060961857562),(1994,76776087713450685401202812),(1995,102265185853589),(1996,990912328102305951),(1997,126458065649748),(1998,1062978719843868847),(1999,1144052856300494971),(2000,1148531167496462510),(2001,559611164336586053228418064542),(2002,8228225251256720482498),(2003,138552223965370),(2004,139653681725563),(2005,9408830389920308936850),(2006,136351657132089),(2007,75264635227975175596474516),(2008,963883583378350277),(2009,999920078253891786),(2010,113811936993429),(2011,111613651992722),(2012,115457101795689793734819902),(2013,113812272791734),(2014,8191322758108935536795),(2015,75263749806794130295668883),(2016,67405731997299143102152851),(2017,67103500542408131735937186),(2018,8707921659766834151599),(2019,67103500542399335240056991),(2020,9002929945110730014868),(2021,71032583252144118314819770),(2022,8634062630276407222431),(2023,9298167937122211668057),(2024,1071985367463542883),(2025,136351522816057),(2026,98964435607611),(2027,9002857885317668831380),(2028,963872578731434007),(2029,9002835366219215044756),(2030,9003006503005659103389),(2031,13020602547),(2032,123709890977964),(2033,113262516879511),(2034,8707921669111542005918),(2035,628944270198040403976721449134),(2036,1139532216457994427),(2037,8707921672961711890605),(2038,8707723493685574607012),(2039,208922913775708),(2040,8191340772507579359426),(2041,1013430327111753878),(2042,136352864993400),(2043,1117015867118256217),(2044,8523251546600273993878),(2045,122608030015637),(2046,510089936098419493731738828946),(2047,604170960900400739994484039826),(2048,589330793994154389098380648603),(2049,8117553796212875280533),(2050,74960411403112718263451814),(2051,9335110968720198623395),(2052,1062978719373877406),(2053,106663500767381),(2054,65289927305006456960729237),(2055,94905288791508336031121434),(2056,131407344656581),(2057,8302021240249378316486),(2058,64382236699012567529791657),(2059,631420150387336677060953809086),(2060,138553901154425),(2061,986394981894971547),(2062,9408902456311715061933),(2063,68310876628332994337489059),(2064,1062978719843958959),(2065,9298194964216057405525),(2066,614092010675975200960264028308),(2067,9298167937128117018710),(2068,2474696636306207506014455627997239),(2069,6937153597319948578877451872649270),(2070,4848077794194713902457427101769887),(2071,846820508001493831601179213879),(2072,9002857885317668872356),(2073,623982230666068842732703113301),(2074,9298167936026860560442),(2075,106663500800151),(2076,126452360929387),(2077,14094366441079263150174),(2078,102266662002749),(2079,14020363264514386247772),(2080,14020669512591273336924),(2081,15384998937023834923076),(2082,9298194964223439454301),(2083,70730278001253668527489173),(2084,15496102791510796222558),(2085,569511057762752311693304676501),(2086,8523251547150365376687),(2087,8302025745497400500383),(2088,38388006940724695172571221),(2089,9298212978621948969053),(2090,15704498285),(2091,1058450378587398298),(2092,126035018195834416413818922),(2093,8338770589565932830883),(2094,8523323606392395554974),(2095,1040455773703495846),(2096,8080529691030267969695),(2097,71938096822548198619160739),(2098,71335294344902343807885467),(2099,140204444180655),(2100,136354878521464),(2101,71938096854073946102120617),(2102,7527127368819182813354),(2103,11437373169657520234534),(2104,6288116493629872917420849823678514),(2105,74960411403112718263451798),(2106,138554169589859),(2107,14094366384454078619742),(2108,128656283598954),(2109,8265096208206829166646),(2110,138551888248956),(2111,1099002567986733237),(2112,122610245099694),(2113,75263934296756163928735903),(2114,855786745148760218),(2115,1099002567986700469),(2116,4686036003506432491612),(2117,6288071919930440816244659912687672),(2118,139650191056955),(2119,14020579464784290562140),(2120,67103463608385388982788270),(2121,67103463590368790980288686),(2122,1135011022027137180),(2123,579412764798977389192006615194),(2124,4746633558828370686730265003573395),(2125,579422437386238531228627591315),(2126,67405768890801585246396594),(2127,5030641764152748960412167417954500),(2128,14020088513049064284205),(2129,69521425950599286816833686),(2130,1103511666849964207),(2131,950363987530563738),(2132,121509726486677),(2133,8191345281054673428652),(2134,4827755765672994872631162500858019),(2135,140754602909903),(2136,93695551328666912121233430),(2137,999919528095088794),(2138,986405430275440794),(2139,71637525696215513090637978),(2140,4807512974987410561600737579991194),(2141,11585118262331840045098),(2142,77077691988082829651755215),(2143,70730462473201304254800026),(2144,8117553797861740028051),(2145,7933005284633897877655),(2146,9445746397715938058441),(2147,73752592550290241397096603),(2148,1139540463198109884),(2149,71335294317890093301997764),(2150,1058469622188712132),(2151,8670956115124821647541),(2152,1139540462862434485),(2153,1058466323251175625),(2154,76170997591842810142089363),(2155,67103463621887390765170847),(2156,9335043411426850447556),(2157,1058448728917385385),(2158,8191340772507713495197),(2159,1058466322714157219),(2160,1071985918628880557),(2161,117279824591132077937041436),(2162,69124237313667704336075293944535506997),(2163,1711437685778554957),(2164,927842139895029918),(2165,5030592245342030360152408197726389),(2166,1008908583192756275),(2167,963872586918969395),(2168,9445872506202152861883),(2169,1058456974851940508),(2170,954863182399823926),(2171,73753109063631204567433364),(2172,140754468692181),(2173,7010609527555859275949),(2174,1855533629850689589),(2175,15237492543925791449141),(2176,6936818042713390014618),(2177,9039890987802718232733),(2178,846779545692692634),(2179,1035951067718533209),(2180,8486511197878789914713),(2181,589330491430671611160809824443),(2182,9335110967619613073595),(2183,986394983572717723),(2184,126456052408487),(2185,1008905280698392628),(2186,123159530381401),(2187,70730278001253668527440021),(2188,1153061708313092311),(2189,14361993299),(2190,77077802709064273244840082),(2191,1711496516295360637),(2192,1148531167496429742),(2193,1153061708312797359),(2194,94905178124558541550706714),(2195,8377165068725401975767711399608379),(2196,542282119738843478152698986644),(2197,1153061708313116735),(2198,5030641764152527594978033337401492),(2199,140754603040990),(2200,1058470171944542364),(2201,140204713009374),(2202,633901773453913973652075307183),(2203,67405768890801585246396563),(2204,604181842671807983931708924090),(2205,8191349784655307579546),(2206,1135011022429847707),(2207,631425590553520425547173478559),(2208,1711436585126158428),(2209,8377259152773293323388272207937634),(2210,9445881515050809278647),(2211,841866934382196247512440520758),(2212,112162870960283),(2213,767593554413067105440985702450),(2214,1076488967493869762),(2215,11364149211485891346468),(2216,1148557008099983518),(2217,9371999948312939389012),(2218,9371999941715869622344),(2219,69521425968616984666505402),(2220,616563661100781970774837231802),(2221,107214598815895),(2222,75264303276668684913254568),(2223,846789374066439049239671152695),(2224,106663836426386),(2225,1544801748974714930),(2226,9002826357371229806740),(2227,1144030867007455301),(2228,604173378862733952191225413783),(2229,9187577550726191816900),(2230,5152261941742055863886334543700018),(2231,1035932929870848162),(2232,69521425973122233561317558),(2233,109963645870138),(2234,604178819028922218022578708626),(2235,139104932815029),(2236,123156577443936),(2237,102265856516154),(2238,139651399876734),(2239,5192876282483481885103095474004125),(2240,72241951798120116749811859),(2241,604186981123099724714815881363),(2242,1638503),(2243,302088502820085136841148801074),(2244,628949710179770230222248271969),(2245,2832537686216132322624492562580998335104868449),(2246,15533122347460486406194),(2247,1144037463138140328),(2248,628949710179653133328100065365),(2251,1531333830643458101),(2252,1896125400460468277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457642,get4 s2457642 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457642 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8c30a846d049d 0x3f5473788791086 0x2404236c221207e 0x85c0cc8671027e) (w 0x3ff41988a6f2012 0x12ec0418085001a 0x33542364ffd88be 0x1f3433487d90ce2)) (q (w 0x2a44051868d0d2e 0x1fd42258bfb1792 0x21cc0d187bb1426 0x142481f87fb10f2) (w 0x30e42f382210c82 0x179c7cf8ffd1202 0x236c55088f31206 0xf542bc80c108db))) (q (q (w 0x39541bd8ecb07e2 0x39ec8ab8cbd0976 0x1bb437d87090e16 0x462c22f8ed10dd2) (w 0x23ec47c8d850a56 0xfc06a80668d2f 0x36c48b08bac8e17 0x1f66118846708ca)) (q (w 0x9ac7d781572279 0x148c37a870b0a5e 0x1f643fdc2310df6 0x2a4637d86972312) (w 0x45c25d6c54111e5 0x1c5c27b845f0ff6 0x3e9c8a447fb8df6 0x3616385826b04da)))) (q (q (q (w 0x23ec34b87fb1521 0x23cc2a091908ff7 0x2a4647d89010ff6 0x36c62a084f71cf9) (w 0x6c060846d07a9 0x14847348349083a 0x1ba43768e7b0a46 0x36c425d84b90e2e)) (q (w 0x1fec34b88f30a82 0x23ec4808a9108be 0x1a5e319890a88db 0x23e23fdc6331585) (w 0x18d4449446d88da 0x27ca561c2b11523 0x11b456188f30a82 0x11b647d88f91202))) (q (q (w 0x24b24f9c9e1123d 0x21344f9844513c2 0x2b0e43c887b0f76 0x45341a48a11223e) (w 0x148c73b83b707e2 0x42408683290a52 0x1bac37d8e4d005a 0x310c3bd90af0ede)) (q (w 0x1aac3468a99164e 0x14a26d8c46d05a6 0x1eec08483b70886 0x21e473b832b1586) (w 0x428c2944ac3a242 0x13dc0168109021a 0x2b0c88f4e7d88be 0x1a3454c8b271886))))) (q (q (q (q (w 0x1aac6d88b991cfa 0x1dec3b790af05a6 0x89c4624ac388da 0x11143dc917b1da3) (w 0x21cc3f788f52116 0x2c9c621911f10f2 0x19cc2228e789f5f 0x41144a5892b11a2)) (q (w 0x310c7d788e7123a 0x2b0c15682b1164e 0x1c4c14b830f1532 0x1aac6d88b991cfa) (w 0x1dec3b790af05a6 0x1fcc4d74ac388da 0x235c22282270dce 0x23b449191451262))) (q (q (w 0x2a645938c431586 0x39f43898297061e 0xb4c3558db11732 0x11b43bd876f215e) (w 0x1f7c319912688db 0x2b0e39080590496 0x1e1c69d90af1c79 0x179c1108ac29b63)) (q (w 0x13fc5cf4ac39faa 0x34b27d7c7870e32 0x245449988d906e2 0x3ebc2364d2d9962) (w 0x3ff631988c69f5f 0x179c41587ed135e 0xac455c5045888a 0xc3c55cd0451cee)))) (q (q (q (w 0x2ae2845c2971a76 0x422c55ccd2d1872 0x13fc39085e7052e 0x3ebc47985bd0ff6) (w 0x14ac40e47fb88da 0x3f5473b81030bba 0x1aac37d8e7b0656 0x1e1c69d82d31732)) (q (w 0x1b5c34086ba9873 0xa40138ea10db2 0x176406f8fe1023e 0x34b63c3843f0bc2) (w 0x1c8414b8c391572 0x392255cc8f30bce 0x34ec16990af0206 0x30e621f8d2d0bc2))) (q (q (w 0x241a750cb8d0f0e 0x2ae475048999132 0x23ec2368faf0ff6 0x286452788aa8ff7) (w 0x2eec44888230562 0x132c1ad83710c72 0x237427f8c38949f 0x23844738787149e)) (q (w 0x224431f88dc949f 0x3e3452788c29573 0x11b47d788f30ff6 0x11b427f8aba8ff7) (w 0x293e7d787fb055e 0x39ec6d88d2d1585 0xa5c3c38a4f0e22 0x1fec156846d11e6)))))) (q (q (q (q (q (w 0xd546994a4f9f5e 0x88431f8d11121a 0x293c49588b9113e 0xab423688f31faa) (w 0x3ebc3fd8f21055e 0x13fc6d88d2c913f 0x227c448863f11ba 0x11b47d787fb055e)) (q (w 0x37c080811e8ff7 0x224621f85e10bb2 0x117c27a84bb22b2 0x1fee23687870ff6) (w 0x393438884ff1c9d 0x1fec4a7846d0efa 0x13fc6968718913f 0x253c7278a4f8f0e))) (q (q (w 0x1fee3fd846d113e 0x4564448c7871121 0x1fec22f84f50976 0x40c090446d88da) (w 0x37c08947fb81ce 0x2b0e7dd8772913f 0x30e68108d9b0cd9 0x34463dd85ef11f9)) (q (w 0x26f602c82991379 0x2bb257dc45115f5 0x6a64078a850352 0x43fc189844912da) (w 0x22b446d8a1316ca 0x23f42c485ef0d1e 0x284c41d8c832076 0x21ec439887d109a)))) (q (q (q (w 0x240c62185412082 0x39f2407c8fb11f2 0x1dac3b790af0d56 0x203e40788f295db) (w 0x2c1a88747134d 0x157c8c183d5130a 0x44cc5e185290aba 0x1dc48b4747a15e)) (q (w 0x214c3958d149907 0x23d445688c511fa 0x110c73b8b2711b6 0xc3c19581090e8e) (w 0x1dd44c1876f041e 0x1bdc8bb91331742 0x83c857912108da 0x11b44c187750ede))) (q (q (w 0x221c3f18ae08e8f 0xa5c456916d0eb6 0x1a3435d820d0332 0x1b4420d82e703d2) (w 0x26c44c282190e9a 0xeba4c1c52b0abe 0x2adc20e84151d3e 0xdac292834f0a02)) (q (w 0x119406b87130e22 0x2f0c3a789850d0e 0x2ade3c086f71bc6 0x2adc550898311e5) (w 0x423437b91770f02 0x39dc3a38fa911b6 0x11024c1c46d22ee 0x2614696c6d90836))))) (q (q (q (q (w 0x15742af89b10432 0x28dc3898bc30566 0x45dc3c0898308be 0x25024c1c46d0dee) (w 0x7946964d33a2f2 0x157c4d889850e9a 0x20744554d9b8aba 0x87455088df11c2)) (q (w 0x83c1068089052a 0x106c35d9183004e 0x1d3417381e50da2 0x15742af89b1130a) (w 0x373c8bb8ab70a56 0x1bdc4c18713052e 0x20763a3846d0f02 0x117c51b8d9b1785))) (q (q (w 0x11b43c086f7103a 0x2ecc8bf8984903b 0x154c4c1cb031bc6 0x1bdc8bb8781103a) (w 0x18047c8481d88da 0xeac0cd8181200e 0x1bdc38987110566 0x1b4435086d903d2)) (q (w 0x45dc2a98d9b03ca 0x31f433e874d1362 0x463a55bc6f70f02 0x31f42a98ab71b9e) (w 0x1bdc3c09177103a 0x260a236c74708da 0x1d1e37b85531622 0x13dc25d90c30971)))) (q (q (q (w 0x260e81788d0903b 0x2c4625d8e910981 0x23ea5e1cd23207d 0x160c5ef4db18c62) (w 0x39f631889509c9f 0x15043908d231689 0x7b43d64d238442 0x36961a18da48f5b)) (q (w 0x3e7a25ac4b51b65 0xf746a24db38eaa 0x1d2637f874887bb 0x3c5a6a2c02b1d75) (w 0x108c7d24e918df2 0x33763828cdc9d43 0x45aa75dc2451f59 0x1c0459d4f178df2))) (q (q (w 0x31263008c489677 0x36ea728c43f1ca1 0x11647604dbb8dfe 0x362e2668d8a9d83) (w 0x3e1278ac6ff1e29 0x115c7544f858df6 0x2c1e2fe8b069f1b 0x3c42793c1ed1e4d)) (q (w 0x1c847c94f11846a 0x3e4e7e58de49f23 0x404a7cfcfc10e79 0x8848074fa589da) (w 0x3efe22e8fbe9f5f 0x44727e0c3231389 0x131c5724fcb8d6a 0x2b9600c90f2898f))))))) (q (q (q (q (q (q (w 0x32b25ecc6f317b1 0x8846a94cad82f6 0x28ce3928a329aa7 0x3e8a424c71d1091) (w 0x4447e34fa3847e 0x3f5624790469f8f 0x33fa803c5a92179 0x747704cff8466)) (q (w 0x3d060138f409dc3 0x379a626c6b91899 0x8cc84b4de78df6 0x1f6637587d8a01f) (w 0x2a526cdc5531b35 0x13ec668437586ea 0x334677a80be952b 0x2bf277ac7011df9))) (q (q (w 0x2dc65c4afd8eaa 0x104626784109973 0x3da741c7251d05 0xfcc75e40f78826) (w 0xb4103866f1f3a 0x444209ca6f0c5e 0x16542fc859f0eda 0x3bf6356877d0ed6)) (q (w 0x1e147b48bb51e1d 0x16bc20950138dfe 0x17e46c98a750ed6 0x3c9a209c6ad2232) (w 0x1bec7884f278f5a 0x3b8637f8ee09e23 0x31327a0c1111e81 0x117c3ec4c4d864e)))) (q (q (q (w 0x26f610f89bc8fb3 0x1ea2668c00719a1 0x111c01947a98d26 0x40be23688fe8067) (w 0x2dfa823c05b08e5 0x23e2845c44f06e6 0x23cc47a84451a46 0x21bc47e4d2391b6)) (q (w 0x27141939135118a 0x23d401684450d56 0x16a42bd8f791202 0x348c479877b0b56) (w 0x46344435097a05e 0x2adc7d48903186e 0x2a8437b87811b9e 0x425c11082451202))) (q (q (w 0x40bc4798d230af6 0x1aac3b64d2391b6 0x2c7446c50978ef6 0x1b5c5d586d0a147) (w 0x42f62f388fa9757 0x85c3684d239a46 0x1e1c21f8aaea187 0x35c4016867111e2)) (q (w 0x1ee44138873098e 0x914480872110aa 0x23cc47a84450442 0x348c2c985970af6) (w 0x13fc6854aafa05e 0x209c26388f09a17 0x342c5c6844510aa 0x88433e8fa911e6))))) (q (q (q (q (w 0x378c0f6830501ba 0x1bdc2a9874f048a 0x16542bd8aaf0f06 0x131e46d902f1a46) (w 0x23ea557c35b1925 0x23fc263d0bd098e 0x3cee79d915c9a47 0x150471e8e771785)) (q (w 0xb445f90970e42 0x34425e1c8b7116a 0x21e447a84451da2 0x34464808c43223e) (w 0x1c8443c8ed10f75 0x1c847ba8732a05f 0x43cc88d902ea1e7 0x1dc6138e5ca05f))) (q (q (w 0x229446b822702c2 0x19c48178931128e 0xc3c19582010da2 0xa5c688869d0eda) (w 0x309e3bd8f790e26 0xb4688c327212d 0x39ec5e18b0d184e 0x11b42d585a90af6)) (q (w 0x21bc45d4bc38ef6 0x1aac68891351152 0x22d401684c5212e 0x2f0c8bb88b3116e) (w 0x15ec2d485ab0ef6 0x458c58e48b588da 0x111446288bb844e 0x24047bc872111ea)))) (q (q (q (w 0x61c5a64bc38af6 0x4ac521817f21e6 0x130c2538de11046 0x23d4222806d0e2e) (w 0x1f546778231055a 0xb420c84271202 0x22b45e187d5021e 0x30bc5d8857b1cf6)) (q (w 0x129c8bb88ac894f 0x222253c46d116a 0x5bc149828d047a 0x26d245ac767005a) (w 0x2864521882b1646 0x2d364128cb29647 0x236c69184a711e5 0x23fc47d85e711f6))) (q (q (w 0x268e78689a2894f 0x2f0e3bb8f691362 0x6840ce81ff0301 0x1c9c1138c9c984f) (w 0x240c22288c5193b 0x16542bd878714aa 0x2572691c8f308da 0x348a6f0c7210e4e)) (q (w 0x23ec45688f50bce 0x1c646e28d0c9a47 0x45cc3c384ff087e 0x22ac236859311ce) (w 0x3e843b74d239a46 0x3b743bd90671cbb 0x3c36833877b215e 0x32817c705094e)))))) (q (q (q (q (q (w 0x71288cc3d10382 0x447688c83d50016 0x15e417180e31972 0x14a41f88c2109ca) (w 0x449e01380b50a46 0x3dda899d02f1205 0x2c9c3dc887320aa 0x308488151358e36)) (q (w 0x42943408c0f133e 0x414446951038dd6 0x44d410f88d1119e 0x240447988f5088a) (w 0x39ec899802d2206 0x1bac37686f7224e 0x3412899c705094e 0xb418e8cf51d86))) (q (q (w 0x1bac376912712a2 0x2ddc7448884a26b 0x247448d9153123e 0x414682888fca27b) (w 0x3c4c89e88fb22f2 0x440c67a8ec31c8e 0x44cc89a802d063a 0x1bac38284a7224e)) (q (w 0x3b0e37b902f0dda 0x6c070804d2239 0xb946808527061a 0x42c08781111842) (w 0x3b0c2dc8c2f1826 0x1bb43758705094e 0x39ba761d02f0dee 0x236461a8541043e)))) (q (q (q (w 0x24944a48cb112ba 0x43748984f139efa 0x414447c50dd879e 0x23ec375913d20a3) (w 0x1ba486e89031202 0x3b0c3758705094e 0x447647a86f7205e 0x23ca899ca9b15ed)) (q (w 0x414648088fb20a2 0x44d638d807d1eed 0x308416f830f1202 0x35e405786710a4e) (w 0x1c1425390512262 0x15ec37686eb0dd2 0x44747618903083e 0x3b0e47a86f7205e))) (q (q (w 0x35226f4c5ff1bd1 0x160c22284c50c32 0xc3c3468b08a0a3 0x5fa88ec75d0eb2) (w 0x44c61478295055e 0x2ddc0fd90510635 0x13141ba80cd14f6 0xa521bac4450e36)) (q (w 0x397e11c828f1cbe 0x304c6808e630099 0x2d3441c50518482 0x33453d8cbf01f2) (w 0x13142a0871b06ea 0x279c00640cd91f6 0x3e61e7869f1bd2 0x129c15d80cd11f1))))) (q (q (q (q (w 0x40bc48188f30e0a 0x336456890111ea 0x157c4d589850e99 0xdd63c08dbd0aba) (w 0x1c142538ec3019a 0x2d361e8866e819b 0x1ad40df8fcb0bfe 0x3b0e1e89092997f)) (q (w 0x32fc12080b71ab1 0x1d2c7f4874c997f 0x2ca6594886c9ab3 0x1712587c239161d) (w 0x1dba08cc5430232 0xc943b745438b56 0x34040e24fcb8b56 0x150e2a1802c9fd3))) (q (q (w 0x16ac89f502f93ae 0xf24854826aa27b 0x267c40a85290596 0x42a605b84670466) (w 0x376a8a2c3c91b8d 0x4526707815903d2 0x3dc28a9cde90019 0x454a8abc6a1037e)) (q (w 0x129c06682330df6 0x310465c51598e0a 0x458e05b8467009a 0x9946ed8c132151) (w 0x42a6119802922c6 0x3e7c16f87ad1af1 0x35e605b8333005a 0x2404851871b0e6d)))) (q (q (q (w 0x205c40d87ff10f2 0x2a4a585c4451616 0x119c37a4a93888a 0x129c11986fb22b2) (w 0x1f52851c0cd0e0a 0x33ba8acc31f00fe 0x3f9436982cb030e 0x10647cf8ef30f5a)) (q (w 0xb405b83cf0a52 0x61c4fd4fe5a2b2 0x9ac32d900b0da6 0x8cc37d8fe51bb6) (w 0x106477982b10bfe 0x2dc37783cf0a52 0x1f524fdd159005a 0x1eb4805866b0596))) (q (q (w 0xf3c4fd8f850a5e 0x17fc119802d1f3e 0x27ee8ac8ef30562 0x344fd831d1e75) (w 0x17fc3778705094e 0x3cee58588f293f7 0x432c294852b0af6 0xea4173867f0792)) (q (w 0x309c6e4804f0876 0x42a48b185011f0a 0x130c86d86ef0052 0x454c05b82b10e2e) (w 0x8cc8bb90a313f6 0x1c1425380cd0df6 0x1d6438d89009f0b 0x40ce819894e9fcb)))))))) (q (q (q (q (q (q (q (w 0x1c6c4a888011229 0x325441190331646 0x1341d7806d088a 0x1bbc2f282650326) (w 0x14bc0278b0a8327 0xb9c36988f30326 0x1eb421a857b187e 0x205416f852b1582)) (q (w 0xccc0168f9f219e 0x130c2ff8f851de6 0x454c05b82b10e2e 0x8cc8bb90a313f6) (w 0x1c1425380cd0df6 0x14a41e48eaa8327 0x2dc0c98c2f037e 0x8cc37d90db22a6))) (q (q (w 0x1bbc0668705094e 0x45142944193a146 0x200605b86ef16d2 0x13c6e9852b1e75) (w 0x1f0c7bc82e716c6 0x15ec1198c130222 0x86c36949fb9002 0x340416f84190f5a)) (q (w 0x2dc199802d1f3e 0x454c4fd8ef31002 0x428c377819322ba 0x33437d823322ee) (w 0x20046178705094e 0x8cc37d90a322a6 0x64e0668705094e 0x2d417190df1b8d)))) (q (q (q (w 0x455c7b8869f005a 0x27ee11986010382 0x3344fd8f0d0325 0xb920c9c705094e) (w 0x415448049fb9b22 0x2fbc30c8b769583 0x150459188851206 0x2c9c2628ac11202)) (q (w 0x1bec47c8f7d088a 0x3348bb81930562 0x1dec586461991f6 0x2c2c30c88f29617) (w 0x393c47e4619819a 0x1ccc4398a131a0a 0x3df48bc854120aa 0x45dc0c988fb1c8e))) (q (q (w 0x129c7868619019a 0x33630c8f9b0e0a 0x11c411582291aa9 0x23d20c9c81b0f76) (w 0x308c70740cd819a 0x3ce07987368c33 0xc7c5258a6f0521 0x3443b80b70106)) (q (w 0x38041578de90c02 0x7b41864c238472 0x39548938086992b 0x3416376845f0976) (w 0x117c25c8dfb0a41 0x38060f5815c9aab 0xd24723cceb0a51 0x3aae22f84b90976))))) (q (q (q (q (w 0x22864a586351141 0x399611c831d1cc9 0x3cee1d883471c89 0x2f827b8c1370529) (w 0x2c046824be1855e 0x341622f84bb1caa 0x39d62948e750a45 0x12ec1bf837b19d6)) (q (w 0xb827c2c45f0972 0x2d340064f9b838a 0x8f41988207041e 0xa4414986f10476) (w 0x236a149c4b321d2 0x1b140cf503385d2 0x12ec6fd8e46a147 0x2412723c45f0972))) (q (q (w 0x373a854c4e709ba 0x4202865c6f70f02 0xe1286fc2af1cca 0x14a418f8a6f016e) (w 0x1304588828f02d6 0xabc11c845f161e 0x56c6134385a1be 0x1f9611f87e49623)) (q (w 0x23f2613c6712269 0x3ef429450e99d9e 0x19cc829513588be 0x376a829c73717da) (w 0x9045b48d79040e 0x3aac006808121aa 0x1cf4610845f0976 0x2f6a5b4ceab001a)))) (q (q (q (w 0x1cda5edc00d010e 0xb9c4428a43175a 0xc3c10382e30eba 0x435412080b7005a) (w 0x15ec2d185a717b6 0x23e4480871b16d2 0x308c3f28a370f02 0x2e7c27b8a1708be)) (q (w 0x2140164b69819a 0x437c1c28e651caa 0xb21c2c4f7055e 0x117c8818e55224e) (w 0xc3c6134c238dda 0x24040168bcd214a 0x308c2bd85a30b4e 0x13dc50b8b690dee))) (q (q (w 0x23f25b4c0cd173e 0x23cc2a088fb2112 0x23e42bd8c239202 0x2a1c3c08f851af3) (w 0x3345cf84f7146e 0x285c6824e5596d2 0x23e2682c6f709ee 0x35e46824c239846)) (q (w 0x2da472a86f7070a 0xe1648180cd173e 0x2da6478863f1125 0x1b6436782030435) (w 0x42043508d5c9a0b 0xb8a6aec5ff07a2 0x13412f8d79a202 0x20042d38ed7005a)))))) (q (q (q (q (q (w 0x1bd43f2800d016e 0x23f2400c45f0466 0x21cc50988fb17be 0x3aae54888fa9cab) (w 0x203c4804385870a 0xa4c38b480f8986 0x463c2d385a3055e 0xa4e066838508da)) (q (w 0x3343c090cb1745 0xabc40787169747 0x447c72a8902901f 0xa4c5d1880f1f2a) (w 0xe14236857b0a12 0x4102407cab70527 0x30dc4428a43175a 0x240c4808db311f2))) (q (q (w 0xd441218bd4956f 0x149c1ea80090016 0x1d2c5d9898501ae 0x28dc6cd845f0e9e) (w 0xa4c55b8781101e 0xe1423685a30af6 0x13dc5cf4293819a 0xa4e14980cd142e)) (q (w 0x224a407cb2f186d 0xa4c7554ba382c2 0x85c0b7819e8527 0x24046138f9c97ab) (w 0x309e187802d1206 0xa346138c231205 0x15ec157802d02de 0xe1423685a70b46)))) (q (q (q (w 0x1bdc37686e9019a 0x1bec1c2918f0526 0x1bdc37d8ab70526 0xe14236857b0526) (w 0xe1614c8b308527 0x1c4255bc029224d 0xa4c2d2877b15da 0x30543b74c23819a)) (q (w 0x1bec55b877b15da 0x11b422f86ed0dee 0x308c06682930b4a 0x177c827811e819b) (w 0xbfc4d583f913ba 0x1e0c2a98b031ab2 0x9c0148ec2956f 0x205482b800c95db))) (q (q (w 0xa52581caed016a 0x3f844cf4c159b22 0x308e10f8e1c933f 0x232a613c71b1539) (w 0x42ac0064d59a1ea 0x366e39e81bb0362 0x47c29180dd17ed 0x1b5a5fbc5df01a6)) (q (w 0xfcc3674e1d8402 0x17542eb9083217e 0x22c35d81130e22 0x373c63b88151606) (w 0x175e05a80290f0e 0x22fa72acffd11a1 0x3b5e4988923137a 0x3e5638d904511f5))))) (q (q (q (q (w 0x23d47ca821f1d39 0x3a7672a8ed711e6 0x24cc46c89bd1181 0xb9c4dece9d124a) (w 0x40b437982e31d3b 0x1b642e985231f8e 0xc3c05a87870da2 0x3345768369219a)) (q (w 0x1bcc88c813c86d3 0x1cf48278fc70dde 0x6440c68fe11d72 0x1c4c14b83690432) (w 0x1e1c6e78c770e22 0x3342eb8aed019a 0x1c4c14b89bc86d3 0x1a047f090b905ce))) (q (q (w 0x1e1c6e78c7706d2 0x3342eb830f016a 0x10f42e990be86d3 0x1b5c0f38fe0937b) (w 0x27dc4de85df0d9e 0x175c08183690d76 0x3343c38029016a 0x66c70982dc86d3)) (q (w 0x106c0f081eb192a 0x2fdc2aa8fe10432 0xda4199802d0872 0x1e1c00a8dcf18ee) (w 0x3343c38b0d019a 0x66c057909486d3 0x82471d82e505ba 0x43ea2ebc0270056)))) (q (q (q (w 0x276c17046bb992a 0x1b6410485d70ba6 0x276e10b87872186 0x2fde6cd90a70a45) (w 0x2fdc7f087ad13b1 0x1f7c8a749d993b6 0x23cc4edc4450f72 0x87409f8b2711ea)) (q (w 0x38ec2eb8f7d0336 0x1e1c00a90c30d42 0x85c013802b019a 0x20ac3f68af097ef) (w 0x3df459388f5088a 0x8740af88f31caa 0x174c6cd82dd0422 0x7ac7f04af18dae))) (q (q (w 0x2bc471d8d8f0336 0x34c5fb8c0f192a 0x1c4c14b89d9015e 0x546e78c770e22) (w 0x9c01580cd0f0e 0x42e24ecc369042e 0x7c34580af1d3a 0x67c0f582971fc2)) (q (w 0x3db48618bf30336 0x31dc4ec830f1ab6 0x3343c380151b9e 0x27661b48217004e) (w 0x34578cfe12155 0x3db40b48157102a 0x2764158819f0342 0x31dc1b48027042e))))))) (q (q (q (q (q (q (w 0x3343c380151b9e 0xda60f5815a82d3 0x38ec2eb819b047e 0x1c442e686d70db2) (w 0x165c2c98c770f0e 0x173438849d9842e 0x544ec8d5b0dae 0x164c2cb802d042e)) (q (w 0x3343c38dcf02d2 0x173410686d693b3 0x27641588719033e 0x164c2cb802d042e) (w 0x3343c3801502d2 0x76c0f282dc82d3 0x1c6c701420d8436 0x5a60b48aba93b3))) (q (q (w 0x1c6c3ae8a9b17d9 0x14926cdc2e717ef 0x371c16687ad07e6 0x164c2cb802c9c07) (w 0x5a42638d229c27 0x2a220b4c0cd0e0a 0x11146b64a898482 0x32691c8f5118a)) (q (w 0x39566bc8ddb047e 0x376a74ec3c50801 0x1a8436b4eb983c2 0xcca76bc195005a) (w 0xb7270ecd5b1c3a 0x1b641048d1b192a 0x6560ca802d0dae 0x3340b484ff13ed)))) (q (q (q (w 0xeb20b4c0cd13f2 0xabc7324f95883a 0x3ff68aa890c9ccb 0x1b445f986bb0d15) (w 0x2e7a35dc2170bae 0xb2527c0cd149e 0x411655d902d9cca 0x33452785930b2e)) (q (w 0x1c647908d0ca09f 0x1e1c82784ff087e 0x413e0668a4f0b26 0x24044818d9b1d59) (w 0x6fc1878671181e 0x430a5e6cbcd214a 0x1bb42eb86bb1a36 0x175e10b86fb0dee))) (q (q (w 0x66c86181eb0d15 0x38747b68d5b087a 0xb410b8bcd0bae 0x1e1c0b486f7002a) (w 0x293c2cb85930af6 0x175e55d904f019a 0xacc70e8ed70329 0x13fc21f87191a1a)) (q (w 0x164c2cb904f0bae 0x1bb40668787149e 0x6560b486fb0dee 0x41122ebc3711a91) (w 0x47c3c385e10872 0x2d427a8d550aaa 0x1bac7468dfb0a52 0x5a406681950b22))))) (q (q (q (q (w 0x3342c884f51c8e 0x43467a46bb832a 0x224435d4a4f816a 0x164437584f50976) (w 0x6560b480cd032a 0x654263859108d9 0x33438281691cf6 0x656857802c82d3)) (q (w 0x1df469d83250646 0x3340b4859508da 0x18a4212862a82d3 0x131e2108eb088db) (w 0x1aee1c68b910019 0x22463158e3b0c4d 0x22b446285831625 0x23cc47a88f91206))) (q (q (w 0x4cc830802c9627 0xb25e6c62902ee 0x18a2581cb031a6e 0x278a686c2050412) (w 0xe1c4b84d498466 0xdd637b837492e3 0x2d46a48c2105c1 0x1a9c71d8465038a)) (q (w 0x5a43158627001a 0x289a6aac37509ca 0x303c00680af1336 0x32581c8151606) (w 0x2d44488d9b8692 0x1b4a723c5210a46 0x15e40ff83ff07ee 0x14a435380af0c52)))) (q (q (q (w 0x391c6aa83492126 0x5a4581800d08ca 0x44a581c375102a 0x33bc756c08b0246) (w 0xd3a76bc30d1d63 0x4cc76b801b01ca 0x2d468082df05ca 0x2b3c5e6802d0d36)) (q (w 0x20540b48b03047e 0xd6c4834ed786ea 0x41162a08bef08e2 0x24a44858bbb119d) (w 0x206c41288f3208a 0x31ec480905310f2 0x278c221917d1efa 0x8345dc8671192a))) (q (q (w 0xb9405782e706da 0x5b40bc813317ce 0xe1c006823f1612 0x1a942368e330c4e) (w 0x33a476b80290056 0x3b5e1ba881502d2 0x3e0401680b519e9 0x2ab4581823f159e)) (q (w 0x205476b845f19d2 0x2d92581c16906ea 0x222639186491112 0x38c1208d791971) (w 0xfc41e88579001a 0x352429185291842 0x29bc4f686289973 0x119c65c49ed9122)))))) (q (q (q (q (q (w 0x32e605a8aed001a 0x66a76bcd49224d 0x380469b50458746 0x352476b802d20ba) (w 0x2d3a700c23f02d2 0x6d41714b4fa276 0x108420e8b06a09f 0xf3c35789e6a0bb)) (q (w 0x7140728ddaa0c3 0x32e44f650838af2 0x266c86e4cb982d2 0x41d265cc3751972) (w 0x221422287bb0c16 0x182e3ad88f5110e 0x23044ab85e91e25 0x3c4c7bc860a9e27))) (q (q (w 0x189c516868d11e6 0x904295800d0692 0x3b5c2948523043a 0x32e47be830f1a92) (w 0x27b4086831f016a 0x182e1ba8b0302d2 0x189c2948387221d 0x266c30586a5098e)) (q (w 0x160c47a460b82d2 0x240c4808bf711f2 0x3804173845f1973 0x2bc0b6867105c6) (w 0x312483086290cd2 0x2c0c187869b0382 0x182c11f837502d2 0x307e00d8c1e9c03)))) (q (q (q (w 0x4162830cc21069e 0x240444286730bd2 0x3df4789875b11fa 0x68c09986290d1a) (w 0x3804187906105c6 0x27b476b845f016a 0x3e0c1ba823f02d2 0x240282cc60b1606)) (q (w 0x414e4428a4320a6 0x240c844cf7d0eb6 0x1a3409982e305ce 0x425611f86270c56) (w 0x429600382b122e9 0x379c00d8fdd069d 0x8fc00382e3025a 0x1dc5918ae8869f))) (q (q (w 0x255c4ae85410bd2 0x24cc4a48f7f11b2 0x4f412e9089124a 0xb9c7be86290d1a) (w 0x2ba431286d295d3 0xbdc701843b0436 0x42941a782cb1b8e 0x416484a836d071a)) (q (w 0x3b5c375844308be 0xc3c4f68f83016a 0x8fc00583751606 0x38040b4860b159e) (w 0x11b40bc8332869f 0x182c567834f0052 0x1cf21a7c1691606 0x420a305c0b7169e))))) (q (q (q (q (w 0x14a4272802b0782 0x33a405b873d0c16 0xd3c37785fd0bf2 0x2ada1a7c16906ea) (w 0x3d5474643c18dee 0x1c4427f838c956f 0x6e4340866895d3 0x1bac22f8ae89607)) (q (w 0x2dcc581899f15e2 0x240a4cfc7870d36 0xc3c574c90113b2 0xb438880b519ea) (w 0x1b6434686a70ba6 0xb9c0f287ad0da2 0x3457883c10f0e 0x267c3058e470a56))) (q (q (w 0x2c8e0b4899b069e 0x1d6c4799199110d 0x39ec1878903169f 0x38067be86f505be) (w 0x240c5a78a031151 0x17540458113061e 0x8e43898711052e 0x57c70086ed043a)) (q (w 0x2244315868d016a 0x35247be87870c4e 0x391c2958ab70782 0x266c1a7899f0c16) (w 0x1c425a7cb2302d2 0x27b42e982dd0dda 0x9c10a8abf0362 0x39445a74e018f0e)))) (q (q (q (w 0x380484988210692 0x345788e471646 0x5a44cf899b0c16 0x15446e34af1869e) (w 0xb9408182b30bbe 0x18ac582813305c6 0x13fc4de86bb071a 0x1bac22f87130e22)) (q (w 0x2b3c01680b51cea 0x2bc4003800b047e 0xd3c0b48787133e 0x26f61c58e8c933f) (w 0x24cc460885311b1 0x177c069852490a7 0x1b5c36781e71fc2 0x1e1c3528439098e))) (q (q (w 0x267e1a78169133e 0xccc1418285161d 0x1a9421c88151e8e 0xf04014802b001a) (w 0x182c00643c18f0e 0x17ec37783c115e3 0x1ba438985f90bfa 0x5a41a7899f0f0e)) (q (w 0x108c2138626869f 0x17262e48b4a8783 0x17362e685d10e21 0x267e10181ff0c51) (w 0x19bc54483d10019 0xb92591c6b1037e 0x4448284b4b9fd2 0x3d544484b4f821e))))))))) (q (q (q (q (q (q (q (q (w 0x32544e94e018b72 0x1b4436b8d1b0b9a 0x1a9c686899f0f0e 0x27b4004802d1c02) (w 0x343454449d38782 0x27b44e9800d005a 0x266c6a483c106ea 0x27cc87488f893a7)) (q (w 0x2214521884b1202 0x149c1db8f131fca 0x15ec3138d550d1a 0x35245a785970782) (w 0x169c7a083751336 0xd3c4e980b50222 0x7146984d5582d2 0xd243df84e51842))) (q (q (w 0x2d45a7800d1aaa 0xd3c4e980270b2e 0x5a44cd8d4906ea 0x27b4591802c93a7) (w 0x23e45f788f49647 0x19c448188f31202 0xf441be866718f6 0x165c2d38b4f001a)) (q (w 0xdb47b980af1646 0x274c34d8b731606 0xf041ba899b1a92 0x3f924e9c169069e) (w 0x2572591cf7d20a6 0x1a3459189571092 0x415c5e682e70346 0x2d40888c1305ca)))) (q (q (q (w 0x8fc567802d0b2e 0x5a41ba83c113a6 0xb8a4e9c34f0af6 0x2d0c3ac4b239c1e) (w 0x2b3c0164b438e36 0x341208b4a969f 0x371460f4bcd804e 0x35e457a83d5076a)) (q (w 0x3401680b71ba6 0x13fc38887170f06 0x17e42fe85fb0de2 0x1ba42e685c90b26) (w 0x17260b4834f13a6 0x2d2a5f7c2051511 0x26c46104c7b8666 0x5a467489d29aab))) (q (q (w 0x2a240fe8abe9c03 0x164c70e8e01005a 0x274c37485cd0f0e 0x3cea700c169069e) (w 0x380e1c184f70026 0x308660f8c212135 0x13470ec25f0e2d 0x2fba723c4b70962)) (q (w 0x3084723862d14de 0xac3538c2f1af2 0xd3c67480b718f6 0x17ec37886ef0dd2) (w 0x5a44e985f90bfa 0x18b25f7ce0106ea 0x384c1c686a702f6 0xd3c2c885930b92))))) (q (q (q (q (w 0x2fbc0b489d30bf6 0x38063d686d28b93 0x13940b9821b1aae 0x2dc7cf862d1696) (w 0x342118419084e 0x3ada709c5b9185e 0x168c674802d063a 0x17ec378834f1c26)) (q (w 0x5a44e985f90bfa 0xdd62e48bef06ea 0xdd405a81111799 0x274c2fd85fd0bf2) (w 0x189a1bac169069e 0x3aca2e4c6b7070e 0xdf45f54bef8646 0x652709c6b9001a))) (q (q (w 0x6561ba877b20ce 0x148c83084e51f35 0x44f45a584650466 0xc942d580270052) (w 0xbe47584e47816a 0xb9422f90610266 0x391c11f8f8105be 0x34ec67a8775102a)) (q (w 0xc9405a8fcb1ebe 0xdd40ca80290b56 0x1ac4337419582d2 0x348e69188f299eb) (w 0x224269dcf3710b1 0x1d1a728c4c70692 0x38fc5e547478f06 0x2242758c173055e)))) (q (q (q (w 0x1ac46db4ed7871a 0x36de11b89e28d63 0x1c4a789c5a914e5 0x36bc1704f378566) (w 0x165441085209e77 0x3dce22c854f1e2e 0x1aac84b82011755 0xcaa7b9cf731d22)) (q (w 0x3dfe169876d0b56 0x2d5a7cdce911575 0x39d4004800b06a2 0xcac3b481090a52) (w 0x3dfc7cd8b0b0a86 0x3c347b986f908b2 0x150e89085428ed3 0x1da68578f730ed2))) (q (q (w 0x3c3662c80470cdd 0x3e6c5d582170059 0x1a7454c85ab0b2a 0x1da63b490af1d22) (w 0x215e42b90c10019 0x3c3662c8f0d0cd5 0x285a3e5c6f90f95 0x31642934f7389fa)) (q (w 0x209470b8c529eff 0x125a70bc8791486 0x390a7cdc4592006 0x390e7dd832b14de) (w 0x442c29485ff221d 0x11642d486b3079e 0x41461a08ff09fd3 0x22d62d485ab1169)))))) (q (q (q (q (q (w 0x312a829cf672181 0xc9c3b94c4b88b2 0x1da63bd8768a0b3 0x39b4735905d0019) (w 0x420e11d8f809cd7 0x1be4844c77b0e25 0x426e1938f08a12b 0x3fe2852d18105a5)) (q (w 0x16ac0168ff9864e 0x8f401e90a50b52 0x12647ac85570b82 0x116437c87690926) (w 0x3c4c890876ea14b 0x426c76e87692136 0x1da4852870f1e26 0x374c0064edd855a))) (q (q (w 0x429e6e88557214b 0x1da48418b6f0bf6 0x42ae62c84590df2 0x3fc42fd8d290de9) (w 0x1ae43024d29a0a2 0x426a85ccdd11382 0x155c7cd802d0e1e 0x16a42d58fb12172)) (q (w 0x3b7462c90ab1a52 0x42543b486f908b2 0xf446888c449a53 0x26ec4368b6f001a) (w 0x420c69485f90d5a 0x31163b486f908b2 0x34a619280b51d59 0x23439e84870099)))) (q (q (q (w 0x2412080b7227e 0x8fc7c04ead88b2 0x425635182d29dbb 0x17ec75050ab8ed2) (w 0x419c01650b98c5a 0x42ae85585a90b56 0x22b46b882991c2d 0x236c47a8901118a)) (q (w 0x43362fd838ca187 0x189a561c6b71585 0xd245f550dd871a 0x1dcc0848e750a52) (w 0xbdc0ee82e2a1bf 0xb287ac2331f92 0x42e44f64ba5974a 0x1db42d5832b0416))) (q (q (w 0x1a8c5cc8f130ed6 0x1da437c90ab0ef6 0x17248494c45988a 0x16ac76b4f138bf6) (w 0x270476150938b52 0x32fc1208fe9001a 0x1be422c89bb0fca 0x116476e8af10ed2)) (q (w 0x3c7c1c4838b0df2 0x39a2578c7690b4a 0x3b2c1ea8e750036 0x3d7c19789ec9cd3) (w 0xe245788e690bf2 0x16944f78f1f0716 0x1da63b48459188a 0x1da2578cf670925))))) (q (q (q (q (w 0x116484f47699d22 0x110470082e0988b 0x155c28c81b1042a 0x19cc4ac4e019dca) (w 0x11043694ec392a6 0xb740578c95183e 0x1bb4686899f05ca 0x38048758c450dd2)) (q (w 0x2e9401687770ece 0x16a42d585950d46 0x3eaa5d2c76908b2 0xb2622c4c70bfa) (w 0xc8411c86b721ae 0x1722700cbef1e5a 0x7b475c45c98bf6 0x18b40be82190da6))) (q (q (w 0x2dc2948415083a 0x22547fa4415801a 0x17f4314816d1d73 0xb422c8ee5082a) (w 0x148439e8c449f57 0xb42e48fab213f 0x38043518773064a 0x1da422c8ba517de)) (q (w 0x3fc462c8f12974b 0x2fac8534f1397de 0x2d3c7d886a31122 0x316478985a90b56) (w 0x3bfa5d2c459174a 0x44dc0064eff8dfa 0x25c40164f138646 0x433431649718bf6)))) (q (q (q (w 0x1ae47d5c1710c52 0x42ae3bb90f8a14f 0x240285ccd7118f1 0x435e52190cd9fde) (w 0x400c1a085050929 0x11642fd8e5117d6 0xb48538eb89ca3 0x3ae63b485ab0b52)) (q (w 0x44b2875caf711d1 0x27b2880c70100c2 0x148c89c81090dd2 0x1ba4263510388b2) (w 0x116429091392206 0x44663518772a207 0x11642908c592206 0x429a893ceb9174a))) (q (q (w 0x44b289bc32b1586 0x3e5c89b8a7f0dd2 0x1da422c85290212 0x44b675c8773174a) (w 0x5cc016841d0c59 0x44de3b99137064e 0x44b286fc02921bd 0x3ae486f8ba5226e)) (q (w 0xe34316512d88b2 0x1dcc1958ac30416 0x435c6388a24a277 0x17ec4f64a259fea) (w 0x44ee3b98ac32276 0x44ec1938e6b0059 0x437c8968a252202 0x3ae45d284590ee6))))))) (q (q (q (q (q (q (w 0x1564295876909a6 0x2faa880c6a3224e 0x44048288ff10d46 0x1c1a828ceb908b2) (w 0x1dfc3b751018542 0x153c2908c592206 0x3ae45d2845920a2 0x217472890929d73)) (q (w 0x17e45d287690b56 0x4372728ceb90d5a 0x39447af8f93200e 0x1ab42fc8ba508b2) (w 0x29bc60b4ba59d72 0x37947af8109071a 0x153c2ca87e912fa 0x2e9622c8eb9174a))) (q (q (w 0x2f5a326c6db0c99 0xe244f58e6913ae 0x1fa47d281070716 0x1fa62d284591fe6) (w 0x39d24f5c63b121d 0x1c20a4e518166 0x20cc67580872166 0x2674016838b0982)) (q (w 0x169422c8bef1c02 0x440a700cba50d46 0x169422c852118b2 0x38045d286a317ae) (w 0x12ec2428e2c9d73 0xe2473a8e6916c2 0x156c2d284590c5e 0x39aa5b0cbd714de)))) (q (q (q (w 0xac1c58ac31e92 0x130c5124ac38b4a 0x7b425d8b3b032e 0x33a43698e6903d6) (w 0x2d8419382010bf6 0x2b0c0168a6f0882 0x42ac3f4876908b2 0x3ae42ab8ee50a56)) (q (w 0x169470086a317ae 0x116435190df174a 0xb20cbcba50b4a 0x16945f7910b133a) (w 0x3d7a3f4c6ad0bf2 0x76c369499da206 0x303c220866916c3 0x26742ad8ee50aae))) (q (q (w 0x1fa47c986ad1fe2 0x401c3bf85a51ebe 0x65c20985f908b2 0x1c7443a4197974a) (w 0x22e4176894e8fd3 0x6ec4eb82dc933b 0x24325d2c23f005a 0x38b63188e018c76)) (q (w 0x65c3b49069032e 0x1fdc7c888da832f 0x3ae6319890e9cd7 0x340435586a91d09) (w 0x2c5a7a4c2391e5a 0x55c0d04b178856 0xc847a44f938432 0x3ae675c894a9e93))))) (q (q (q (q (w 0x1b4a7d2c1570335 0x2d843354ff383fa 0x19ac1fa8ff296c3 0x422a7f9cc5906ce) (w 0x431c29150518be2 0x279c7f4506988b2 0x1b4a7f4c6b3079e 0x42cc0c286810432)) (q (w 0x40020c2c4590a52 0x148c1e480a9181e 0x3532845cde50a42 0x33a437a509380ca) (w 0x6c1b29092a18f 0x2d5e3028b56a1bb 0x2b3286fca432171 0xdf41a951038dd2))) (q (q (w 0x449e566800ca217 0x22fa896c5c3128d 0x44ee4aa88ed21fe 0xf8e1f383e30b85) (w 0x1f1289ec349187d 0x1c1c4328a430e66 0x33a45664c6f98de 0x35342e08f3a959b)) (q (w 0x3b948428f129e77 0x8cc84e50858a32 0x2e966e38ba4a27f 0xce619c880507b9) (w 0x193a1eeca891e75 0x2674473464d8c9a 0xaf615e89ae8c9f 0x201619280b51a01)))) (q (q (q (w 0x65c27780071d59 0x3ab619190fa933b 0xb279dc3c50019 0x25cc79d801f0152) (w 0x10741a48e7492e7 0x405c7e6832a9e77 0x454e686866ea28b 0x31028aad1030019)) (q (w 0x122c8aa804d0f3a 0x3764480448b8dda 0x39dc4b088ad11b6 0x45561938f5a9bb3) (w 0x41ba8abc2b50331 0x24c445f88d7054e 0x3b7e3d68edea0df 0x17e435691271381))) (q (q (w 0x125c1cd8626a24f 0x17e44dd885d0082 0xb435a819708b2 0x2cea42ec5a90b56) (w 0x19428acc1ed03d6 0x240447e86730e3a 0x23fc88088651096 0x29f40d182051fa2)) (q (w 0x1da4855832307ba 0xedc24984c30d56 0x41aa1eec4590a4e 0x36c447f4fd1842e) (w 0xd241ee8b5720d7 0x149c1ea800b06a2 0x43746a68daf01aa 0x65c3b484592126)))))) (q (q (q (q (q (w 0x321eec6ab0b52 0x2d5e8858aa702ee 0x252c4a791090fd1 0x19cc4a747e98c62) (w 0x1fa63f486311296 0x1ba455381771c25 0xeac5558b1082ef 0x85c00c8d1b0da6)) (q (w 0x6645c282109297 0xeac3b38b9a9557 0x1aac10b819f1556 0x36be8aa90729623) (w 0xf740bbc17720d5 0x3d621eec769032e 0xd4c3d686d3073e 0x421417086f10dda))) (q (q (w 0x116419181b1213a 0x145c28c86ab032e 0x41ce1ee8ee5042a 0x193a5abcce916ad) (w 0x193e4b087e90c62 0x1b4c37883a106a5 0x7848aa819b001a 0x3f446148b85035e)) (q (w 0x325c327832702de 0x23fc5ab82150d56 0x169477290ab20e6 0x65c1ee85170ed2) (w 0x228a1eec9c108b2 0x1fa664b864f991a 0xa52451ce1715ed 0x323619381750476)))) (q (q (q (w 0x1aac3b48acd20d5 0xf740cb8361001a 0xc9c0ba821087bb 0x41ce88088fe82eb) (w 0x2184842d0d710ca 0xf761ee89c0a127 0x431e11990c720d5 0x231447a82c10579)) (q (w 0x19cc2f48af70ca2 0x261c47e890111b6 0x21944318a431096 0x23fc62191010542) (w 0x32341a8800c857b 0x400c1db82bd210e 0x21848558459218e 0x35342d28c290ed2))) (q (q (w 0x2192160c3dd0e02 0x3fbc89650c7a1ae 0x21944358a431076 0x170c59e8feea1af) (w 0x435c383894512b2 0xa5c00983af0856 0xc9c14791551bba 0x2d5c8428231210e)) (q (w 0x1164160852b0a2e 0x21842d4857b2156 0x169461487010ed2 0x18b2160c3dd032e) (w 0xb044e04b3d8d46 0x9ac0a982b68583 0x30a46468da31ffe 0x1c042d287691ece))))) (q (q (q (q (w 0x345d28fd5046a 0x16ac0cb836506c2 0x5d48494b578b52 0x14ac7728215035e) (w 0x1da4355800d16ae 0xd841ee85a52156 0x5d64e081970582 0xc8c16f8c1f07a9)) (q (w 0x42ac05b8dd30482 0x3fe459441af8012 0x10480183b7057a 0xb48558d4d007a) (w 0x5d443085a90b56 0x1063b485a508b2 0x19c4160c39f0da5 0x41bc02790b9092a))) (q (q (w 0x1f844c3815f1bb2 0x189c4cf8dcb1486 0x36c44328863154e 0x218485586ab2202) (w 0x1043748459032e 0x5d42d5802d035e 0x23fc3b485a50b52 0xc9c6d743dd8ed2)) (q (w 0xebc7e8801296af 0x7421d8c3f0392 0x149c24a83d50916 0xc9c5ab8d912016) (w 0x10437486ed07ba 0x2400385a50ed2 0x6bc22c81970d56 0x16a40ba85ab005a)))) (q (q (q (w 0x12645c290448083 0x2cf480582b90422 0xc9c5ab8f3102f6 0x21848428b29047a) (w 0x42ac0cb876908b2 0x2429586ab0b4a 0x1047728215000e 0x16a42d58175005a)) (q (w 0x122e0bd8aa687bb 0x22f44758c3312b1 0x435c14b8707128a 0x4c215816f1556) (w 0x122c61f83b1075a 0x1344308c41064e 0x1ba437684850922 0x15ec0cb845907ba))) (q (q (w 0x1da485586ab0b4a 0x2478985190a56 0x1047728215000e 0x16a42d58175005a) (w 0x5ec1608b3c8083 0x3b7c10a8c411652 0x3b9428c8499009a 0x1c0411b90c100c2)) (q (w 0x16940cb84590082 0x16ac0ba802d0d56 0x31c438340418b52 0x1f1486f88648583) (w 0x57c86143dda202 0x7843b3821116ae 0xe9462a86d70ce2 0x16942bd8f9b10c2)))))))) (q (q (q (q (q (q (w 0x1da48558af50d56 0x8540218049035e 0xd947b380ad003e 0x5d401681970082) (w 0x430a245c5a90b56 0x57c1cc86d30ce2 0x21843558aa70c4e 0x122c3748b5720d6)) (q (w 0x1243b485a50af6 0x85485581af0086 0xd947b380ad003e 0x5d401681970082) (w 0x1b4a024c5a90b56 0x78436941af8732 0x5ec31682110732 0x65c35583271652))) (q (q (w 0x122e7728215091a 0x14ac2d290ab2125 0x104024848b8916 0x5d42d485ab005a) (w 0x456462a40498ed2 0x3e6c056801f042a 0x1c041b28f671ba6 0x1aac57a80490916)) (q (w 0x16a42d5802d0082 0x1063b4819702ea 0x193c1ee86730c6d 0x246d386d28093) (w 0x252c72180b90756 0x130c48082b50092 0xc8c7748f97092a 0x1ba43b98201064e)))) (q (q (q (w 0x1164290852320d2 0xac3b481972156 0x12602086ab004e 0x5d60cb84ef1f09) (w 0x14ac82c83aba126 0x42ac02086ab0092 0x10dc7ca40498ed2 0x122e192877287bb)) (q (w 0x182c05b83dd0a51 0x261c7f7906e891b 0x440443288631486 0x38cc835449191fe) (w 0x1ba422c8523016a 0x1da4020804920d2 0x10840164519832e 0x148429180b50a32))) (q (q (w 0x1466024804108b2 0x4c1d783810fd1 0x6640af84908c6f 0x18dc10c86d303d6) (w 0x3b94295802d086e 0x1232248c861056a 0x42ac0cb8459133a 0x42ac2458490891b)) (q (w 0x3b947a481750092 0x1da40cb80410a32 0x1aa4694802c8923 0x3d240ba848d0922) (w 0x10428c855b1dca 0x3a2447e448d8092 0x23fc480910110ca 0x42ac68e87730d1a))))) (q (q (q (q (w 0x170424a84c30092 0x1042918769091a 0x18c447f449188b2 0xca4774906a8a33) (w 0x1da483486e90ee6 0x18de2488041032e 0x5ac0c48d9f12e5 0xa3c35e86c50572)) (q (w 0x2cc084876f052a 0x124431b86a9005a 0x170424a84ef1b22 0x148429190690dda) (w 0x1043b4819708b2 0x123485583070092 0x124679d8528891b 0x1da41d5c0410755))) (q (q (w 0x5cc7764637a156 0x23fc1608db1117b 0xb47548861218e 0x65c22c83291297) (w 0x1243b490ab0082 0x126246852b0c6e 0x41aa246c4ef1c71 0x1da402487730d46)) (q (w 0x394401640498082 0x2084622906a92e7 0x1da422c85210e7a 0x10524cec0410092) (w 0x1164719802d0bfa 0xc8c8358f2d032e 0x2674772848b0ee6 0x1241b087690082)))) (q (q (q (w 0x1aa48484415832e 0x116420a90110d56 0x405a20ac0490082 0x148441084151f76) (w 0x122e02084590092 0xb044328e6b1159 0x240447f8db1117a 0x21842459017061e)) (q (w 0x148c41080991d52 0x1da402084590a42 0x12420a90ab032e 0x1dcc7e6894a8917) (w 0x122c295863720b2 0x1da4855804108b2 0xa52245c1970092 0x3431b8caf02d6))) (q (q (w 0xb43f489731f9a 0x1aa42908ecb0a56 0x122c35190110d56 0x1043b48459082a) (w 0x1260cb804906c2 0x148c05a89d50ee5 0x427c835441588b2 0x11643b484150917)) (q (w 0x44e43b944158082 0x1243808041082a 0xd4409b8602882b 0xaf41189087052a) (w 0x1aa47429139076e 0x364420a86a30d56 0x42ac249800f0986 0x148c29087010ed2)))))) (q (q (q (w 0x116402481970082 0xaf42458820857b 0x1da422c80410a42 0x8c41418858882b) (w 0x2c1c5108eed202e 0xac8088701228a 0x20847548d91083a 0x116429181970a42)) (q (w 0x4c4137448b9faa 0x3edc6d18231210e 0x122c80b8b390656 0xa401584151faa) (w 0x148429182bd1042 0x124380804108b2 0x24048a088fc857b 0x19c483988651486))) (q (q (w 0xed400982190da6 0x1056430852b090e 0x3f2476f81e30da5 0x1c040168437082a) (w 0x1aa41198dc71d5a 0x20147568175005a 0x42ac1198dc71e92 0x155c77280410ed2)) (w 0x5d60cb8049057a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1008898684031033397),(7,9003002018100078518468),(11,58487999441027179251516035714464972828),(17,206716306989112),(18,222656339492894),(24,8523413693230766112934),(25,69293757475227655951596053707677515797),(26,1270064574820999191),(32,9408893443064945402069),(34,134155586429075),(35,130307363242181),(36,9408893443064676917428),(40,29017651170518961221894172),(42,11363757330148387864605),(52,116560313409685),(57,11437553313642615029791),(62,1715941285204574270),(72,106390084249006641569701961),(74,69124237313667704336075293944535506994),(75,206716306989109),(77,27505866598602031528951835),(78,1747441190875791432),(80,1076487319635878103),(100,470971068452286386016636526280717447315474),(102,1121522766086627540),(103,11363613216609780801565),(105,1319067),(119,1720444884831445023),(120,1148547112294277310),(121,309521885453314471244692078612),(123,28685404113455783508622364466475782906981529329692),(124,73753145952609153544765586),(125,945879886451073128450752921631),(140,12986944728738332057629),(151,806241101665296520),(160,119855156830301),(161,2804202359321729925138),(163,1008926177526521949),(164,3136257270044453732370),(166,114852565094392136166973485),(177,31132717844420014532444178),(178,8377214591768025176125350966452286),(180,136904634491092),(186,77077655085585833307701435),(187,9408956505003123925138),(194,39549299795522346424910146989930651802),(201,8539877404404399314884249531334711),(202,136903896236219),(203,140202431127752),(212,4382589180651527231932022762985378217418309691),(215,8781713139112080875696),(222,1058459173606678686),(233,1144037464950333535),(250,52178243294709244542988366859307597850),(251,1711436586065240109),(262,7010605019008362463400),(265,4259959620605676836575634327325539451248533532),(292,66498779238544706291056787),(307,1067454278904684692),(312,8523364153085176234130),(329,9372067512210538848468),(335,92367097372727),(336,12214804537),(338,628943363761993171978040287433),(350,9408893443064744075477),(351,1873567272162672734),(352,1693452427213086808),(361,140204444598494),(372,11437553315291949621270),(373,1376377),(378,2804179850670448672796),(387,138551150198964),(388,76170591776986187913904325),(396,1751970081485447198),(397,2877975834164675854366),(406,139650796044470),(407,1121514519010992287),(412,3320792278522405650501),(414,12027736557651680100423),(421,69521204585167352296407176),(423,9372067507812156735675),(428,102763306749625409194270793),(436,130304208838818),(439,12617969311018197213206),(442,1144051209248342203),(450,11363577185613537230884),(455,1035950523265114306),(469,5172638445673010691025330488393820),(480,127008761438415),(485,67103463608385938268831900),(494,972891332590248132),(497,12986944728738331992133),(515,1720444884831838287),(516,542282120255365823015448395923),(517,312067686534668463266334283487706191696432802788769810),(520,4259907893365913860200269024761600356676862018),(521,1153061708111864023),(523,963885232645791938),(525,140753327743152),(534,479138343779741987957084058753565821599774),(535,15385134050510482464818),(554,218259165700130),(566,127008761307302),(567,762599174861357561160967536676),(582,67103316047945797144600735),(584,8634076146023964139674),(593,93694961127440391994794022),(595,69521499755592179791642744),(602,14967005335),(611,127008761307339),(617,1117015867253129305),(623,1008922878186299481),(626,1135030266232471725),(629,116561655308377),(652,2031719),(663,1022418282630906004),(665,1153060609204248669),(671,12544222867670566584397),(673,9445881504054619070638),(675,14020088513049399828509),(678,1765480878152605755),(695,1135030266232520916),(696,8265136760400524181693),(697,112161730027669),(704,103366736641765695558377542),(728,1144037465621479638),(730,1099007515789009059),(735,73752592523266994365243547),(736,12080865429),(740,140203236384963),(742,1121530462735163601),(743,77682486934780420736827588),(747,2474709015706600359817204820533301),(770,8781690634857772146863),(773,70730351788228314702241939),(777,2474696634492708073595776679690260),(780,1053941830285353125),(806,13355938164705535279146),(807,136354878259320),(833,139104127639708),(842,14093884496543895765071),(843,123158724927584),(856,1058472921193111721),(861,69823362217059869948977298),(874,1153051261945897136),(883,1945622115810689074),(901,14228349077),(906,1153058408301519029),(926,999920078253678739),(927,1008922878186094661),(931,76473745623140025419653306),(932,1153060608599826555),(948,140204444442837),(965,213859441066002),(966,12544222869869589839925),(967,216058464321554),(968,26374594578),(969,127008694264009),(970,220457182003228),(971,900818887225417780),(972,631421359017859747929715425426),(973,3449209),(974,1071983720075288751),(975,3514709),(976,3547445),(977,12654903335411828588576),(978,145690391314460),(979,213310356422684),(980,940872817863847750216039440414),(981,217708402933788),(982,15906611389),(983,222656205258780),(984,1909593318791725106),(985,213860246470686),(986,116561655308372),(987,217708537167902),(988,1860053722890649650),(989,1896082519909613618),(990,136905573728345),(991,990912328639266975),(993,1022439721631121555),(994,138549740404857),(995,130857387614403),(996,3219739),(997,140754200207561),(1000,3219749),(1002,1121500773102297238),(1003,3219755),(1004,8080628783416612413621),(1006,126035018123767474849136666),(1008,3416373),(1009,3449141),(1010,1099007515789058211),(1012,16644882600),(1013,8781690577125961613367),(1015,3449143),(1016,314466089639660999469861101618),(1017,3547447),(1018,3383611),(1019,3416379),(1021,67707963326102559444385940),(1022,103366625961301253300871199),(1023,3383639),(1024,332154640629592201927651090644339527172277),(1025,3383643),(1027,3252549),(1028,3252551),(1029,3763473600595984924690),(1030,3187019),(1031,11474712583442113970270),(1033,1099007515789025443),(1034,9298158932676165722259),(1036,36573400640615597048528916),(1037,3449173),(1038,75263823593768775262331042),(1040,128656686538949),(1042,3449175),(1043,3514711),(1044,3416411),(1045,1878068121400131634),(1047,3514715),(1048,93696436884974090198638642),(1049,8523395679381676802206),(1053,3514721),(1054,1040449724510290088),(1056,3416421),(1057,3449189),(1058,3481957),(1059,3449191),(1060,563010433741979690),(1061,3416427),(1062,3481963),(1063,8781708649257691111597),(1065,93701122929993593387991102),(1066,1927607717301207090),(1067,581898317464840813677416718498),(1068,73751264213560905136619668),(1069,959367887847751827),(1070,5172618634703262526225345400053907),(1071,12617996333166656790595),(1072,136354475982937),(1075,73752592536779443454714057),(1076,8781713157805590323373),(1078,1099002568590680211),(1079,264948790558036187702056411191),(1080,119859250700411),(1082,37783433413506081285963832),(1083,968378385838825619),(1087,115154685747236362636640330),(1088,1638441),(1089,124259109609619),(1092,38387453542908282603651134),(1096,1040455772562571422),(1098,13423149177),(1100,117661167321174),(1103,67103537305263849730162838),(1104,128658296864874),(1105,2535566148037869654119149998628902),(1114,636378257441920156760985231529),(1117,302086991736597595949030137911),(1118,9408879922918737764521),(1199,1117015867253227609),(1200,100067638714425),(1201,73751264213560905203736724),(1202,8523301092793580413097),(1203,1040455772025462947),(1204,1071986469458452675),(1205,12544200351321898524740),(1206,215509513912350),(1207,2877989338365145890834),(1208,69823546702512806597869726),(1209,579423041849166354041235947667),(1210,8781708649257825427661),(1211,8523409194030192017609),(1212,128657222557782),(1213,1139540462862508220),(1214,9408897944465281007823),(1215,185272944148510),(1216,1148557009912447166),(1217,846820508001854123969818067026),(1218,16980484252),(1219,3383607),(1220,106390158035981836896362576),(1221,2804202360970796040210),(1222,4949489840399399017178788863074482),(1223,2810197),(1224,1062978719374139562),(1225,9002984002601856041117),(1226,216059135492124),(1227,2878034374362090684444),(1228,140203773485214),(1229,14698569890),(1231,127008761061551),(1232,106665178718370),(1233,9445881522748867182773),(1234,8781708649255677542556),(1235,1148557009576886460),(1236,13020651699),(1237,139101912670395),(1238,93695551328666912121307177),(1239,11437373172956122243122),(1240,139103053766828),(1241,1139541013624758459),(1242,6896623436807041948625028531265587),(1243,140754603040958),(1244,544759813722670512407171031194),(1245,1099007517198532786),(1246,75264155680204696317477071),(1247,8154316667325106069658),(1248,140202699612334),(1249,1139541563380875466),(1250,140204712640687),(1251,6287802019077125185725624383627314),(1252,140204713033950),(1253,40545916528978670063829794310695854130),(1254,140754602934479),(1255,140204712902863),(1256,140204712902846),(1257,9372067510011179991227),(1259,140201558532283),(1260,4686036005154961473596),(1261,4300316531264150318720318441930788),(1262,1153060609204003019),(1263,16040845503),(1264,1630371791967707210),(1265,1121520566123536562),(1266,129208120066218),(1267,1071985917487964323),(1268,131404995608734),(1269,128656283213930),(1270,1040455772562514078),(1271,1121518367436087446),(1272,11363757331797856657444),(1273,109416420706182284243009610),(1274,9187518998432269516950),(1275,136905574064344),(1276,136905574064343),(1277,7896062250293172453527),(1278,968391031363518614),(1279,179775386009630),(1280,1040455773166575782),(1281,314473646274547786197221392422),(1282,3137879),(1283,2576168110282276200281137467670590),(1284,1040449725718405270),(1285,1053954476615459010),(1286,1153058410180911317),(1287,14020363234275937181756),(1288,1148538315932745878),(1289,3383679),(1290,3137913),(1291,136903694655657),(1292,3416405),(1293,999917878962200774),(1294,76169189234393008266739765),(1295,240188176051530728291399254052),(1296,1040432131384615062),(1297,210564597612600),(1298,623996741834624810946856190040),(1299,8670969634171383210138),(1300,1715941285204705342),(1301,127008760971375),(1302,986406529182982294),(1303,1148541614467752086),(1304,102266125508775),(1305,1720444883154198590),(1306,2548021),(1307,1153058410180829385),(1308,119860189937705),(1309,140754200223957),(1310,136903694672053),(1311,75263823616291722141278388),(1312,136903627808952),(1313,3416445),(1314,3121529),(1315,140754603008190),(1316,73752592536779443454714051),(1317,1058466323385409690),(1318,1391679361644118066),(1319,9039904515644030443671),(1320,140204712927439),(1321,136904298897592),(1322,140754199961781),(1323,1139515171880214682),(1324,124826276897692723404488783),(1325,1121530461929676984),(1326,117112149917858),(1327,855787295844245658),(1328,1720444884831821886),(1329,1144036913717887150),(1330,139104932864201),(1331,13208440772759499882534),(1332,1121514519010910377),(1333,1013430327178879126),(1334,106390084249006641771118624),(1335,113262516822174),(1336,1071983720075550921),(1337,1153061707843354831),(1338,1153061707843297487),(1339,1153035867709300912),(1340,136904298922197),(1341,14093884496543493054526),(1342,1148521271623344282),(1343,1071983720075288745),(1344,136903493492920),(1345,3121493),(1346,216059739791394),(1347,1121530462130856105),(1348,986392784549527699),(1349,1035941177416278213),(1350,136354475606112),(1351,71939794188723605458084010),(1352,1376359),(1353,28413151358217949832331284),(1354,139104932864213),(1355,9445795944459470119113),(1356,140204444573918),(1357,3137917),(1358,38388007008282538612064318),(1359,13909268418326325510214),(1360,1144037462735388731),(1361,13909259411126936551492),(1362,14093884482798926389303),(1363,140203236540582),(1364,9003069580890380656821),(1366,127008761372879),(1367,1531271707766628405),(1368,1153052360450629801),(1369,1071983720075485385),(1370,1153061706232570032),(1371,616563963332236872232771797138),(1372,109963646402618),(1373,15436677288),(1374,9372067505057135509588),(1375,1153048512159940783),(1376,16913350765),(1377,631419243582268978700674875550),(1378,8523413684433464918178),(1379,5111771402567281864138860839665860),(1380,1067481769648562348),(1381,77380587606835733886230722),(1382,1071983716652572818),(1383,15503581347),(1384,8523224525002375504008),(1385,100067571908759),(1386,139104127525077),(1387,140754468643004),(1388,999920078253891738),(1389,73751227320066710067929236),(1390,32342123319906909152313362),(1391,4095654622004349616158),(1392,11363577188362517651506),(1393,208915598762076),(1394,129206173687981),(1395,623979210676156382803335020698),(1396,9372080957029863637052),(1397,206716306915381),(1398,8670969634170376511647),(1399,11437526295343385714710),(1400,604185469449266829469641490586),(1401,1121517267924459668),(1402,128657827389637),(1403,208915598762044),(1404,139104933019832),(1405,213860850753570),(1406,115461713941134212556906606),(1407,73753109108662251763941538),(1408,70730351788228314701947027),(1409,1071985919098577069),(1410,127006882062499),(1411,1071983718196240547),(1412,1071985916682657955),(1413,140204444131497),(1414,140754199945385),(1415,9187320822454331687062),(1416,5172566635780339371681717283004582),(1417,76775054650760855178084412),(1418,12544200349672563974212),(1419,129754184147025),(1420,12544200351321898524745),(1421,38386789383549439405645877),(1422,12617996333166656897079),(1423,3088727),(1424,8634085102639039438944),(1425,6936818042712920203418),(1426,123159664599129),(1427,15705358435),(1428,9003065076741601419411),(1429,1071986469458731210),(1430,14130620340011451170884),(1431,3137847),(1432,11363577186163293044772),(1433,1121530462063894712),(1434,9187518998432739565704),(1435,72241988714110318246510746),(1437,959370086870974611),(1438,140203236311206),(1439,4686036005155968368732),(1440,4686036005156035477596),(1441,4686036005155095937084),(1442,1711436584052023349),(1443,12617996334815991488567),(1444,12618469245762616885335),(1445,70729171052474814881349786),(1446,8781708649257691013290),(1447,127007418769566),(1448,1040453574143418569),(1449,981902380739748003),(1450,1071983720075174051),(1452,140754603008222),(1453,140204712976606),(1454,1531274456545697812),(1455,981884780365406231),(1456,8781713157804382568621),(1457,71032767728592055201939643),(1458,1720444884026744894),(1459,73752334156245677089636499),(1460,1638568),(1461,1544804499364626526),(1462,16980582616),(1463,1099002567986733239),(1464,1153061708111864030),(1465,15772475590),(1466,1711437685778645084),(1467,14093884498193632993367),(1468,309521886043781438182393348146),(1469,15532581899011789332513),(1470,11363464597822077575204),(1471,302086991736597595949030228018),(1472,139104127262869),(1473,8043757814362546061384),(1474,12080996517),(1475,126458467663945),(1476,73752813870676832989659316),(1477,8191322758108935610527),(1478,117661166788694),(1479,1153061706769293471),(1480,127006881947811),(1481,102266795630643),(1482,12544222869869992517705),(1483,1878068122004111410),(1484,140204444647640),(1485,1153061706299465897),(1486,1884233),(1487,1884360),(1488,140204713124055),(1489,92365889396775),(1491,140754602647727),(1492,8781690623862655934622),(1493,9445804945609732980912),(1494,116556621946973),(1495,12544348973408069525572),(1496,1144036913717919918),(1497,112712626946228),(1498,139103322218668),(1499,139103053717676),(1500,8707827083075684679856),(1501,12617964804669790797879),(1502,14093884496542821703711),(1503,126941823295046977894154269),(1504,77380587606827486407917723),(1505,1148557009576747189),(1506,9445872510601205874844),(1507,1040435979809480854),(1508,1720475121737383995),(1509,8523251547150365376681),(1510,70729318639943150436868250),(1511,126458065264724),(1512,981901272838471763),(1513,136353804877913),(1514,828762948495548552),(1515,1148548761561784510),(1516,8191327264457543295155),(1517,534855084482626399624106328210),(1518,1058450378654703779),(1519,1720444883825385566),(1520,9445854480257496047785),(1521,1071983720075436227),(1522,1711436585126076507),(1523,855787295844130979),(1524,972888029558087751),(1525,130857387475139),(1526,1711437685778645052),(1527,1148544913472184495),(1528,28413003779752412666306598),(1529,140753461944496),(1530,9187519002281500098761),(1531,4686036004055584063548),(1532,12618144953603694714950),(1533,1720444883153936415),(1534,14093884496543492792351),(1535,11437481256048577101871),(1536,1121517267924459716),(1537,14020088513049064284189),(1538,767556375848779145243385061426),(1539,1153061707440644286),(1540,1067481766225600674),(1541,1153060608666992821),(1542,9335110951675620638893),(1543,15906726044),(1544,12617996333166656921670),(1545,1004406083547447455),(1546,7896062248094149165211),(1547,1148547113099509926),(1548,140752455327920),(1549,71939794188730202729169068),(1550,8781690634858913194150),(1551,138552223965364),(1552,343043510318984712996214584108284365930643),(1553,1387155418501275701),(1554,136354475868249),(1555,4686036005156035461182),(1556,122609909031058),(1557,1099007515990450354),(1558,139650460000379),(1559,1144037465621446831),(1560,1720444882952609847),(1562,1144042956669296749),(1563,14094150241908870299742),(1564,8707921672961711882405),(1565,8634085152667758051421),(1566,128657491206267),(1567,1035950524204638402),(1568,122609909285015),(1569,138554170097787),(1571,1071985919098699932),(1572,1071985916481134748),(1573,73752666337266536235303084),(1574,9408879931715770310831),(1575,139649252049017),(1576,9371954915616207380573),(1577,12617996333166656798775),(1578,8781713147908308115632),(1579,126458199482454),(1580,13624737989),(1581,1058459174680486046),(1582,1004421478052601992),(1583,140202699579566),(1584,9150593986731625611357),(1585,73752444958323253143847060),(1586,8781713157803979694253),(1587,11437260581316170539046),(1588,1144037465285902431),(1589,1720475121737252923),(1590,119859250716795),(1591,5111617884702381363427532117606488),(1592,98967321780281),(1593,12617996334815991488534),(1594,213860716535842),(1595,139104597319867),(1596,102265856663610),(1597,5152311451789907329214400867582106),(1598,1153060609204248796),(1599,1878059874593038386),(1600,1531277205727518773),(1601,963886874127425559),(1602,8265123247402617921620),(1603,11363577187812761837597),(1604,126039003160936394095476786),(1605,116559507824724),(1606,1148518522038804630),(1607,12544200349672429731917),(1608,138555109474428),(1609,1531271707766587445),(1610,1135037410910306460),(1611,15436415097),(1612,1071986469458256035),(1613,38387896273768302011465778),(1614,4685914399168258334775),(1615,999916228754325590),(1616,139652607467579),(1617,136353670299732),(1618,94907650407133269037899826),(1619,1270046982970499095),(1620,1040449724778659998),(1621,75263712913305982071062686),(1622,69823546725023656029962390),(1623,13020618931),(1624,1144031967324389459),(1625,12618144956902162472982),(1626,128654940856372),(1627,102762052371028396944760900),(1628,76776087713466073731285052),(1629,15385147566257972330546),(1630,1103503968993730758),(1631,1148547112294113455),(1632,12618072894360322195535),(1633,12544200349672429494291),(1634,1139534415213011092),(1635,123710025162926),(1636,155585995964444),(1637,1153058410180911305),(1638,1022575347712839689606684459026),(1639,9003024538297440051348),(1640,76472601789873624123146395),(1641,302086991662810618554680377394),(1642,1342130966160039973),(1643,12618117933655130808342),(1644,1139544861244620988),(1645,104576584825608357357985818),(1646,117661166936153),(1647,569519823655680271254642270358),(1648,129208120262822),(1649,9003002018100078551241),(1650,9187518980837935972488),(1651,127008828309650),(1652,15504007314),(1653,12215083159),(1654,1148544913002586302),(1655,1121500773102297254),(1656,1878068120326152227),(1657,1896082518835634211),(1658,8671010170415783207082),(1659,123153826144352),(1660,1062978718233223331),(1661,8265105217059244384345),(1662,9445746396616225063068),(1663,71637488735172821102379162),(1664,855786745484386458),(1665,1531274456680013877),(1666,1153051260938977448),(1667,12618036870511105531959),(1668,15532708003100159041586),(1669,9445854485756329402528),(1670,127008761045163),(1671,1013428676904665224),(1672,140204444147887),(1673,8117553796212875288733),(1674,1400686560898859058),(1675,139101912670389),(1676,31133049908326391303356434),(1677,138554371817629),(1679,990912328840634522),(1680,29319919527919615060926517),(1681,1540348734533451870),(1682,3136257265096450080786),(1683,25692219556208013668950034),(1685,1040440377990373555),(1686,9445795938410344022192),(1687,26106159122),(1688,1004406083547381919),(1689,126458870956128),(1690,1058472921193439433),(1691,1062978720179380399),(1692,945879886451073128450752921647),(1693,604178819028922218022511591570),(1694,12544182334724164263965),(1695,12544330956260780974100),(1696,36876702051712625482858546),(1697,37782289566742077260628021),(1698,932356736383549611),(1699,37783433413505531530149944),(1700,1121520566123585717),(1701,1693419986183954488),(1702,9003002020299101733012),(1703,11363640236558076231700),(1704,36573253062157757671997462),(1705,4612172439626495467540),(1706,67708000345704692717093036),(1707,579413671530262612657850040474),(1708,963886880704323638),(1709,1144045709810909342),(1710,8670974137771346124987),(1711,1693419986049638456),(1712,8670825501388973662362),(1713,14020088499304699224117),(1714,1071983718196175017),(1715,12544348970109601751060),(1716,1711436584052285500),(1717,1711436583985127484),(1718,12617996332616766865463),(1719,15385134050510079713299),(1720,1711466822836781115),(1721,69520023853916902279889046),(1722,1062978719441445059),(1723,140754602672223),(1724,846779546229661850),(1725,102767992835180607967002692),(1726,12618009845614873600022),(1727,1720444882751512638),(1728,1153061708312830135),(1729,12618144953603694714902),(1730,623995532097085408879574401179),(1731,9408807852129016660127),(1732,855784546461073431),(1733,12618036870511374032969),(1734,1139534964834582706),(1735,8818611144054810575008),(1736,14362566807),(1737,1153061708111863998),(1738,1387139475112747028),(1739,75262569062031781549850772),(1740,66801195160903945496641682),(1741,111613786210450),(1742,1139544861982859484),(1744,1040455772025438319),(1746,119860593516741),(1748,1720444884026613847),(1749,130305551278274),(1750,995399983804268701),(1752,1884281),(1753,138550948388987),(1754,8781690634857973473426),(1755,1121520566123536531),(1756,9445746397716005167305),(1757,1153060608600146101),(1758,1153060609204125883),(1759,3137883),(1760,936859236700815528),(1761,15385134056557192298533),(1762,136901614280841),(1763,112162871140533),(1764,9002929945110931480740),(1765,127008761045161),(1766,1139515171880214698),(1767,1153058410180567209),(1768,124808261599429),(1769,990912328102273171),(1770,124808798503109),(1771,9187455940339495567509),(1773,986391685037899923),(1774,1035952723227951303),(1775,1035952722691031239),(1776,139654889168955),(1777,1153060609539801308),(1778,1058467972988494019),(1779,616558219569349973360910762130),(1780,1099007516393103538),(1781,7010605019007691284634),(1782,1071985919097937995),(1783,855787295844245531),(1784,14020088513048594522141),(1785,103366625961301253300936735),(1786,7748727257969705503761091743334431),(1787,837759151493054619),(1788,1099002567986421907),(1789,126457461932231),(1790,6789212563826609037448),(1791,94569275646117),(1792,126457259958374),(1793,75264155689208047080120488),(1794,107214464581781),(1795,11437233557519181594646),(1796,855785096552456355),(1797,8781713157805590405283),(1798,1139540462862295221),(1799,11476992165),(1800,12618117935304666701846),(1801,9408879919618457878674),(1802,127008760520743),(1803,115153652702543886009425958),(1804,819753550150434983),(1805,1711436585125765173),(1806,9187577545776375963797),(1807,73752813906716077113884835),(1808,604184260228141665530066305188),(1809,98966986522773),(1810,2576168106353267286533591844503574),(1811,1148520721666203814),(1812,1040455772025430179),(1813,106390158162085375443140688),(1814,15436677241),(1815,11437553315291949621286),(1816,1103481972586381366),(1817,8781690634857973399710),(1818,972891332455989384),(1819,114855996598637757629038689),(1821,131405465313438),(1822,140201558532279),(1823,69823804871354847736512678),(1824,1148554810620649687),(1826,7969948313477736579208),(1827,5172638441441401364970806013345951),(1828,140203773247646),(1829,140203773403359),(1830,16712114300),(1831,14093884488297558581335),(1832,579423041849166354041235824787),(1833,1153061704890245278),(1834,66195846807381092649484442),(1835,1153061708111470767),(1836,1153061708111790287),(1837,1153061708111732943),(1838,9445881505703886545070),(1839,616563659809352239834249511062),(1840,302086991847296073690285252658),(1841,1135011022027194517),(1842,1121499123834806441),(1843,1153061707239186583),(1844,579423041849166354041236045975),(1846,67103463608383188885553298),(1847,37783433354953788840624178),(1848,309521886043781440931508166706),(1849,9039945049691890835657),(1850,70730351788228314702299290),(1851,102266796671027),(1852,309521886043781438182393339959),(1853,16712114228),(1854,139653412798585),(1855,9408915964910835785879),(1856,16040911006),(1857,8376949635118416150647697652203550),(1859,1103512766093451455),(1861,314473646274709936676339695666),(1862,9187491980683735875782),(1863,8523224523902394065032),(1864,140204444393673),(1865,97318457401512),(1866,1103504516601798815),(1867,11437553315291882373142),(1868,123159329726664),(1869,9445804952208010731720),(1870,71334740911058234872725699),(1871,12416589961),(1872,1004422027338637506),(1873,968380583385489559),(1874,109963243364404),(1875,990912328639176863),(1877,1884328),(1879,14020097521898660520021),(1880,9187519004478375608489),(1881,1148544913472209071),(1882,7896134315035445149847),(1883,69823399110542519071654035),(1884,128658297127018),(1885,136351656124469),(1886,119860459299015),(1887,139654889947259),(1888,986405430141468826),(1889,1135043461243666541),(1890,123709890928812),(1891,100066162565269),(1892,67103352950425747769753749),(1893,8191340772507713486999),(1894,9335124487216131555484),(1895,1711436585058967637),(1896,12214296627),(1897,4686017980310755983416),(1898,1121530462735098057),(1899,69823804974949734934921374),(1900,1067477920552427668),(1901,633902376736029476273035395222),(1902,1099005316765802659),(1903,73753219748578353382531220),(1904,9445872475962764271764),(1905,103915929772194),(1906,121510733455532),(1907,1139541563380678826),(1908,9408879933364098293918),(1909,115461787854213491823665214),(1910,1148544912465666214),(1911,127007486189734),(1912,4021732515179359797276),(1913,16040943774),(1914,614082641722238621718240624804),(1915,945824577910286286124113838110),(1916,14295916630),(1917,9408879925118163730598),(1918,1148554809949610209),(1919,1148557007966085307),(1920,1139532216055341243),(1921,264946674347497482404600463388),(1922,7859263338287885222045),(1923,539799590273130441112164728978),(1924,1153061707843092655),(1925,9335002860335821774996),(1926,1071985917353828522),(1927,1153060609204125877),(1928,1121499673456353443),(1930,1153060608667197621),(1931,1121520016971964612),(1932,140204712829109),(1933,119859250684011),(1934,1121513418693992617),(1935,1121518367436087494),(1936,136901614297225),(1937,8781708641010212880551),(1938,8670969634171584471212),(1939,1121526613773295805),(1940,8523224525002509721750),(1941,1062978718635778217),(1942,1148548761762881719),(1943,1148544913472413879),(1945,8781690634857973473438),(1946,1878069771338784859),(1947,9445854496199139557544),(1948,127008828047506),(1949,70730351788228314501013658),(1950,69823657405502942164009110),(1951,571995401465880107155968999574),(1952,8634080632029593223327),(1953,1040435979809628329),(1954,77077839584549566758051999),(1955,1153052360450621608),(1956,9408839397118221672621),(1957,1153051260939133103),(1958,8523418197381021769911),(1959,8781690634858913095846),(1960,9408879927317589729454),(1961,631419243434582421274960904354),(1962,1040449724778561682),(1963,8781690634858912825490),(1964,73752444949314404689019026),(1965,7010587004609718722710),(1966,1071983719337238694),(1967,1148547113099706558),(1968,12618117935304666701894),(1969,102766738411480520912969796),(1970,70730278001252019864117402),(1971,8634067138824910708890),(1972,140754468380845),(1973,9298194960917522522197),(1974,1144019320927740062),(1975,842270998262964375),(1976,8375677594010597482646),(1977,1121513418693976233),(1978,123153691680853),(1979,14020534418892412371052),(1980,123159665344601),(1981,9372063005311704694879),(1982,139654890078331),(1983,8117553796212741152922),(1984,1099005316765728931),(1985,113262516986039),(1987,1697985710902722622),(1988,7859159753297432559780),(1989,138554169614459),(1990,999917329072120009),(1991,1053968770869780564),(1992,11585118262331840045082),(1993,828761848849703048),(1996,990912328102305951),(1997,73752592550291891805569210),(1998,1062978719843868847),(1999,8117553783566612283539),(2000,1148531167496462510),(2001,68311909709049317496742046),(2002,6678514083336373452936),(2003,138552223965370),(2004,139653681725563),(2005,71939609626716073086017705),(2006,136351657132089),(2007,11585118260682169860122),(2008,963883583378350277),(2009,999920078253891786),(2010,113811936993429),(2011,111613651992722),(2012,115457101795689793734819902),(2013,113812272791734),(2014,8191322758108935536795),(2015,9187469458837174010003),(2016,140204712616111),(2017,67103500542408131735937186),(2018,8707921659766834151599),(2019,8117553787416043864223),(2020,9002929945110730014868),(2021,1153061707037761695),(2022,8634062630276407222431),(2023,9298167937122211668057),(2024,8781505963632006348969),(2025,136351522816057),(2026,8634062631925674623125),(2027,9002857885317668831380),(2028,963872578731434007),(2029,9002835366219215044756),(2030,9003006503005659103389),(2031,13020602547),(2032,123709890977964),(2033,113262516879511),(2034,1720513604644356190),(2035,628944270198040403976721449134),(2036,9408897943915122516155),(2037,8707921672961711890605),(2038,8707723493685574607012),(2039,208922913775708),(2040,8191340772507579359426),(2041,71939794188729103620260015),(2042,136352864993400),(2043,1117015867118256217),(2045,122608030015637),(2046,9371999958214516793416),(2048,589330793994154389098380648603),(2049,8117553796212875280533),(2050,74960411403112718263451814),(2051,9408897947763815891151),(2052,1062978719373877406),(2053,106663500767381),(2054,65289927305006456960729237),(2055,70729097265500169176367258),(2056,131407344656581),(2057,16980385973),(2058,64382236699012567529791657),(2060,138553901154425),(2061,986394981894971547),(2062,9408902456311715061933),(2063,68310876628332994337489059),(2064,1062978719843958959),(2065,9298194964216057405525),(2066,614092010675975200960264028308),(2067,9298167937128117018710),(2068,2474696636306207506014455627997239),(2069,6937153597319948578877451872649270),(2070,9187406393047214530718),(2071,9445881504054619103406),(2072,9002857885317668872356),(2073,11437819065053359824918),(2074,9298167936026860560442),(2075,106663500800151),(2076,126452360929387),(2077,14094366441079263150174),(2078,102266662002749),(2079,14020363264514386247772),(2080,14020669512591273336924),(2081,15384998937023834923076),(2083,102762089264516544363667485),(2084,15496102791510796222558),(2085,569511057762752311693304676501),(2086,8523251547150365376687),(2087,6936818042713255731354),(2088,36876037950912123319640114),(2089,70730278001253667453485203),(2090,15704498285),(2091,1058450378587398298),(2092,1148548761762848943),(2093,8338770589565932830883),(2094,1040445327000658083),(2095,1040455773703495846),(2096,41875428505736345550816881797804490906),(2097,71938096822548198619160739),(2098,71335294344902343807885467),(2099,140204444180655),(2100,73752666341773435538538676),(2101,2031846),(2102,7527127368819182813354),(2104,6288116493629872917420849823678514),(2106,138554169589859),(2107,14094366384454078619742),(2108,128656283598954),(2109,8265096208206829166646),(2110,138551888248956),(2111,1099002567986733237),(2112,122610245099694),(2113,1099005316765769891),(2115,1099002567986700469),(2116,140204444647608),(2117,71939757236705157638144159),(2118,139650191056955),(2119,14020579464784290562140),(2122,140204444541150),(2123,140204444205231),(2124,4746633558828370686730265003573395),(2125,1153061707843035311),(2126,67405768890801585246396594),(2128,14020088513049064284205),(2129,9482702915364063592584),(2130,8117553791814291906722),(2131,77077544360078247078518953),(2132,116561655111769),(2133,140204712878293),(2134,4827755765672994872631162500858019),(2135,140754602909903),(2136,93695551328666912121233430),(2137,999919528095088794),(2138,986405430275440794),(2139,71637525696215513090637978),(2141,11585118262331840045098),(2142,1884259),(2143,70730462473201304254800026),(2144,8117553797861740028051),(2146,9445746397715938058441),(2148,1139540463198109884),(2149,139104932520105),(2150,208924122628188),(2151,8670956115124821647541),(2152,1139540462862434485),(2153,1058466323251175625),(2154,76170997591842810142089363),(2156,9335043411426850447556),(2157,1058448728917385385),(2160,1071985918628880557),(2161,117279824591132077937041436),(2162,69124237313667704336075293944535506997),(2163,1711437685778554957),(2164,1711496509650640981),(2165,14020579440595034406970),(2166,1008908583192756275),(2167,963872586918969395),(2168,9445872506202152861883),(2169,14020534371062515408955),(2170,73752002110347100885827732),(2171,73753109063631204567433364),(2172,140754468692181),(2173,7010609527555859275949),(2174,1855533629850689589),(2175,15237492543925791449141),(2176,206720400826456),(2177,1103512766093058211),(2178,846779545692692634),(2179,1035951067718533209),(2181,69823804956933137469309123),(2182,9335110967619613073595),(2183,986394983572717723),(2184,126456052408487),(2185,1008905280698392628),(2186,123159530381401),(2187,70730278001253668527440021),(2188,140203236507838),(2189,14361993299),(2190,115461086585174478713471070),(2191,1711496516295360637),(2192,1148531167496429742),(2193,1153061708312797359),(2194,94905178124558541550706714),(2195,77077692010601377544290450),(2196,542282119738843478152698986644),(2197,1153061708313116735),(2199,140754603040990),(2200,616563659809334222686961025174),(2201,210564866203708),(2202,8191340775256492654774),(2203,42373970151125263975324852650524352670),(2205,1022614643410273823695812968530),(2206,1035950524204671175),(2207,67405768890801585246396597),(2209,8377259152773293323388272207937634),(2211,841866934382196247512440520758),(2212,8080516169785152913555),(2213,767593554413067105440985702450),(2214,1076488967493869762),(2215,11364149211485891346468),(2216,1148557008099983518),(2217,8781708652006939902127),(2218,9408663734191960432790),(2219,74960116241694540401262756),(2221,107214598815895),(2222,75264303276668684913254568),(2223,846789374066439049239671152695),(2224,106663836426386),(2226,9002826357371229806740),(2227,1144030867007455301),(2228,604173378862733952191225413783),(2231,1035932929870848162),(2235,139104932815029),(2238,139651399876734),(2242,1638503),(2243,302088502820085136841148801074),(2247,1144037463138140328),(2251,1531333830643458101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457642 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42ac15e852b0755 0x3f6c00943ab8ed2 0xf740aa83af090e 0x39b405c800d1e76) (w 0xf2c21b8ee50e02 0x44a205cc55b08b2 0x18477688bd0506 0xca401680b91652)) (q (w 0x1c040cb90590ee6 0x55c7ed40b98462 0xeb41d784870026 0x12346ee43cb8e02) (w 0xca43b786c30796 0x1a8c35586a9005a 0x11641d590870172 0xaf477287010082))) (q (q (w 0x2e60ba81970092 0x3f241358157056d 0x1da41198dc71e92 0x10dc01641758e02) (w 0x41643b986d31f9a 0x3dc21e5c19708b2 0x1aa43018ecb1c7a 0x45941e586a32022)) (q (w 0xeac11890871dbe 0x2e41b0848f02ea 0x116415e8ee50aae 0x1243808041032e) (w 0x12600489728083 0x16a40208cbf0059 0x17c24d40b98b56 0x19a400686e902eb)))) (q (q (q (w 0x7f48048d75003e 0xaf622c86cb042a 0x6f456690630fd1 0x400c02f83d1001a) (w 0x1da434e84590936 0x10405c85ab0b52 0x9260568248837b 0xc1c3b481bd02ee)) (q (w 0xaf43b390ab0172 0x48434e819721a6 0x41aa0bbc5ab0082 0x303c00f901d0bf2) (w 0x104869876902ee 0x16ac2d4802d032e 0xe7c60b87e882ef 0x6f615a84931622))) (q (q (w 0x13c15ecd5311b5 0x19bc75d851f01ce 0x303c0de86e9115a 0x240436b86d10ce2) (w 0x26dc1058201040e 0x1a7422c8e570242 0x16ac3b481970082 0x5dc85580b9060e)) (q (w 0x5de2d585a9005a 0x3b9428b8ae51381 0x36c20bbc04102ee 0x303c00f901d0bf2) (w 0x6f60cb804121a6 0x6f412491271b61 0x48485580b9060e 0x65c020817706c2))))) (q (q (q (q (w 0x1da447f40b98b56 0x19a205cc0b90243 0x2b920bbc6cb03fa 0x2e40decee50a2e) (w 0x44f205cc0411382 0x430442b90031c26 0x32fc2d281970936 0x92638084590b6a)) (q (w 0x303c00f821518a9 0x196479587e88757 0xe941d580ad0a4e 0x184441885d092e) (w 0x16d41248361001a 0x10438090d30d3a 0x116405c81970ed2 0x2b64e08041037a))) (q (q (w 0xac7af85f913d9 0x6f66d880b9804e 0x48609080ad0082 0x235c4548b451185) (w 0x218c521898704f2 0xb2124ce7710ca 0x1a74845812112fa 0xeae22c8041015a)) (q (w 0x1a747f489d70ee5 0x10dc1e78b608797 0x3b942ad8c0f005a 0x65c09083ab0d3a) (w 0x1c8446141218082 0x290c81f88f500ee 0x240488088650492 0xc3c194896110c2)))) (q (q (q (w 0x20425d42498ee6 0x3447f824909de 0x42ac22c83cb0242 0x14ac0568769032e) (w 0x156c6078c9921c2 0xeac77280410d3a 0x13408687728103 0x34800823700c2)) (q (w 0x434c22c80810242 0x326487080ad032e 0x10434e855b181e 0x4312020c3ab1dca) (w 0x65c02085950efe 0x2060f081c88083 0x3fd2056c5e921fd 0x19cc546854118de))) (q (q (w 0x23cc83c907d0e3a 0x5ec802412192be 0xc8c4e281210472 0x23ac31d88dc8243) (w 0x235422288ba832f 0x3f4c2f488991a82 0x15ec73b90790e56 0x328c0cb85a512be)) (q (w 0x41d489d41978082 0x218c2228a43223e 0x2894160902710ca 0x65c19389c51fea) (w 0x16a485381211946 0x48602085a512be 0x9044e28c211af1 0x240208323016e)))))) (q (q (q (q (q (w 0x7ac3b386d0832f 0x1aac5c2815b0422 0x3f4404086d28393 0x66415a83a1064e) (w 0x5c46b281c90336 0x20656786ab042e 0x35020e4cc7911d5 0x23d4638872b0bd2)) (q (w 0x39dc0e488ff11fa 0x8f480241c99946 0x2040e4817b064e 0x4845678e13032e) (w 0x2062d485a50082 0x247c491871d1a8d 0x1bfc5e141219242 0x726522911e832f))) (q (q (w 0x1b4c3d683f31ba5 0x297c0fe8dc70876 0x1aac19180b71512 0x290c88f8900847b) (w 0xdb447a8c111046 0x304447a42499aca 0xbaa1d5c8630ffe 0x23cc47f86ab0492)) (q (w 0x15ec040819712be 0x1e62040c0410b4a 0x38b20b7c23902de 0x40620cbc8ff0102) (w 0x25fa124c0811f82 0xf8c202843101da 0x15045d785c30b8a 0x304466b88f90492)))) (q (q (q (w 0x21ac50c87ff1076 0xe5c0f8886510c6 0x16944af88f3032e 0x394a076c0410af6) (w 0x352c14b8961116a 0x16ac47980ed0582 0x3b602085a512be 0x40643189023211d)) (q (w 0x9265e788651486 0x92464b816f2201 0x257c35580ed047a 0x3f040cb85a50102) (w 0x2042d28c570082 0x43fc45640ed91fe 0x150481f416f91b6 0x8f66d884a6832f))) (q (q (w 0x2042d2804101da 0x2eac1cf8abe8103 0x80474387110c5a 0x5a484b877b0416) (w 0x16a402086ab0102 0x3b602088f28103 0xa7c314817b1189 0x15ec07683ab0e0e)) (q (w 0x17e46e586b50b4a 0x23fc0408b7306da 0x8f402085a512be 0x1042d28081197e) (w 0x9263188940847b 0x17e42d585a913d9 0x1ac214fc04102d2 0xa7c84b43ab8bf2))))) (q (q (q (q (w 0x2064e08081047a 0x8f623283491cd9 0xa7e39585e916fd 0x242fd823d0c5d) (w 0xf2e0408b5a847b 0xf7604086ab1391 0x290c88f90752285 0x1016621886510c6)) (q (w 0x11142f485411cf1 0x254c4ac88d51d86 0x44044a2892111d6 0xc9c05c8c43080a) (w 0x257c0408eb317de 0x2e602083dd093e 0x36c2202c5850ff9 0x34642c044158172))) (q (q (w 0x20940c984050f6e 0x39c443c822b0452 0x11142a08ec31d9e 0x25644a9871d0bde) (w 0x32fc355905911aa 0x25144a684a71242 0x257c1ee80b9082a 0x7c40408041093e)) (q (w 0x24ac3558bd68173 0xc8c0408bef0172 0xe0c283422b8c62 0x39a450883dd8976) (w 0xac22f8027047a 0x23d43558bd70416 0x10404080b90456 0x2040de40b99b62)))) (q (q (q (w 0x136c12440b98172 0x2e605c88fe837b 0x5a435c808105a5 0x11b205cc0410172) (w 0x3502115c5fd02da 0xf2c6d8423d843e 0x1ddc7e59150880b 0x2040208405094e)) (q (w 0x7121e5c3cb0172 0x1fac462440583ba 0x2043b9830f082b 0x122e6d888f50d46) (w 0x123605a832505bd 0x389c253c2ab192d 0x123417290610266 0x1aa40168e47016a))) (q (q (w 0x3cb419082390d46 0x1041e580b90102 0xf2c480448d8916 0x1bbc89b8eca8797) (w 0xca453f88bd1e52 0x147e2e48caf0ee6 0x160637485fd10b1 0xb042c08ee91129)) (q (w 0x1c1c02782970a3e 0x21e440d879b1a7e 0x17246578041223e 0x2043b98329005a) (w 0xf2c7ba80b90d46 0x1234245804112be 0x23fc6d888f501da 0x17a414d823c81db))))))) (q (q (q (q (q (q (w 0xa6e0dc866a847b 0x3b4160c69d0ee5 0x3e21e5c9d70102 0x14a437486f1016e) (w 0xf3c4f3899b200e 0x3b404083cb0d66 0xf2e518862881f3 0x23d2245c13302f9)) (q (w 0x3d7c356830f082a 0x10566d880ed0102 0x3b420a91210581 0xb22160c0810172) (w 0xf2a20ac0a3024e 0xf3c2fc89e5109e 0x3b416086b31b62 0x2842076c8ff01f2))) (q (q (w 0x117c08681090922 0x2e4016911901f3 0xb066d8808101da 0x12ea1e5c16d154d) (w 0x17e40868a710a0e 0xb40208f5f0d5a 0x20405c80ed08be 0x273a160cdb10582)) (q (w 0x376a246c2c10102 0x13940e290991aaa 0x204020800d0e7a 0x17f431344e58172) (w 0xe2c35b897109ca 0xc2416080290172 0x3b422f848d0102 0x21a05ccdb10082)))) (q (q (q (w 0x303c4c84309800e 0x2bc05b82d9001a 0xf3c52580f113ce 0xb0407680b90d66) (w 0x3c63548f2c8173 0x36c4014845f1585 0x2e605c80ed0582 0x361a076c0b51ce9)) (q (w 0x2e447f42c19e8a 0x26bc2f48d148173 0x2e2246c8f511fa 0x3f746f344e58ef6) (w 0x25941be8dc08a3f 0x13945ac4585995e 0x2e402081690102 0x2e61cf862c8103))) (q (q (w 0x202272c6ab2245 0x1ae43b545a58efe 0x16ae355876a8b53 0x172604085950b4a) (w 0x3e6437589dd217d 0x1dbc2a98ea70212 0xb231bc0810b2a 0x18dc2e4808114a2)) (q (w 0x2042ca8b588c6f 0x169431b90190cb3 0xaa615488928c6f 0x1dba358c2a71159) (w 0x1724817471d8642 0x1cae2d290af0b4a 0x234232cc5a50cb1 0xa846a047678c62))))) (q (q (q (q (w 0x23ec46282270bde 0x1cbc62188f311b6 0x22aa2a1c0410a86 0x150c31b47699846) (w 0x1cac32c85c90b4a 0xb22a1c8fd11ea 0x16542a18c0701f2 0x42bc2d285c90102)) (q (w 0x1b4207cc8ff0b4a 0x3e22a1c68110d2 0x16940408595225e 0x169614c827681f3) (w 0x172646282270919 0x1042ca909502d1 0x44a020c08101f2 0x4102040c7630eca))) (q (q (w 0x25ea07ccc371536 0x7a2cacad70d7a 0x9ac6e4806303d6 0x1bdc57c46378466) (w 0x1cae31889588cb3 0x10cc1d74763929e 0x111449344338702 0x2c7c66b4765888e)) (q (w 0x16cc02085b88f33 0x1bc437983528b67 0x1a941fe86d28b73 0x255a219c43b0866) (w 0x43c2d9429f853e 0x1ff626383d48fd7 0x3ac2402c5f91d61 0x3c52427c6ed0dd2)))) (q (q (q (w 0x17dc41548578f5a 0x42a4270890a90bb 0x251c296892290d3 0xd2a44cc147127a) (w 0x115c22e86c31b6a 0xd2e24c83b50dde 0x22d649f8ebf1a11 0x235603b84d11af9)) (q (w 0x244f7838f0979 0x1be424c8f59007a 0x1e0451d438f88ae 0x242b583669297) (w 0x257e7638087092e 0xa40878a8b1e3d 0x115c66f89ee92c3 0x8fc827497189e2))) (q (q (w 0x25f681988c492e7 0xb7a4bfcbc911b5 0x31ea4cec9ab1352 0x258476349af9af2) (w 0x12e4087895e92c3 0x25f24afc457097a 0xbb446d49b78fde 0x270673b88ad0496)) (q (w 0x30dc44387e31202 0x277648189d59b66 0x3004508cf7f11ed 0x2312512c52b0a62) (w 0x169c47b4a89843e 0x85c229802d1517 0x1e2c0cd84230f76 0x57c4f784bd1a5e)))))) (q (q (q (q (q (w 0x9e413b806d00de 0x115c3ae88870fde 0x252c480871b052e 0x114e27886f90e2e) (w 0x10b23c5c4571449 0x1e9c08b8453062e 0x252c48080910b8a 0x32048c8f109ce)) (q (w 0x292c0c290d51aba 0x23da08bc4570fca 0x1eac3dd811708aa 0x19e4306830f0d1a) (w 0x2dd43ae875920aa 0x20dc41a8a431426 0x7543c580911072 0x9341258055027e))) (q (q (w 0x23e438d821f1b2a 0x240c4568901118a 0x13c4ee85c1002a 0x13c437c8717052e) (w 0x10b439b40559296 0x87c07d84e70f16 0x7dc46288f111f2 0x439446283170e36)) (q (w 0x115c456871b118a 0x13c437c8717052e 0x284c3f089030b82 0x1f9c41d87df130e) (w 0x240402a87e310f2 0x6c1b340559296 0xf47ac80650682 0x1542bd8f1f13de)))) (q (q (q (w 0x15627884570df2 0x318c043810f0971 0xfec1b380090682 0x1be402a84970932) (w 0x3e202ac4f108ae 0x275402784970a56 0x1c6c27884570df2 0x21e4db887880cb)) (q (w 0x13c4be8a351381 0x21c820852b15e6 0x1942bd89ef00da 0xf840638ef080cb) (w 0x21e38d8b750e6e 0x14c422685110a1e 0x21e4416871b1862 0x340473182de8123))) (q (q (w 0x45e2cd85d8818f 0x9ac0c2c0610019 0x75638082b11e22 0x1bec388878711f1) (w 0x167427a84ba849b 0x114e015821a87c3 0x319a273c99f157d 0x14dc479478ba11a)) (q (w 0x1d945e8497d9202 0x27063528f46936f 0x275629b850b13e5 0x245c483835b1ec5) (w 0x1d6447b858b13aa 0x21cc40d884d1426 0x41f45f6887910f6 0xc2c4e98f7d22fa))))) (q (q (q (q (w 0x346c6f382e703da 0x19c42fe8235000e 0x223c31f88c68617 0x27e4809830a93a7) (w 0x13ec27f84c3161a 0x1a3437d87870e22 0x38c3a8430b8d46 0x34124eac25f00ce)) (q (w 0xc0468b89dd887a 0x27724eac9d504de 0x27761378fc905ee 0x244a4f9ca391135) (w 0x359c23a8a2586b6 0x24f43398938946b 0x292e61a895c9473 0x8d44fc84691f01))) (q (q (w 0x1e1c38884fb000e 0x36c08944698df6 0x9f2033c70b00ce 0x44a13ecc671fb2) (w 0x14962cb85250baa 0x1fdc89290eb11d9 0x3df413e87ed1486 0x423446d45d5918a)) (q (w 0x149404c85d5151b 0x9bc1738fa70ffa 0x165c1a7832d00ce 0x57c18589d508d2) (w 0x18ac35186a51c76 0x8d42fe808b0c4e 0x2c3452a89f9000e 0x1c4c14b871109f6)))) (q (q (q (w 0x19e5b986fb0f0e 0xc2e4db8765122d 0xd3e47a84450b91 0x23cc234ca8d1f52) (w 0x13ec27f89f91572 0x1bec38982970e22 0x1e1c52a8b0d16e6 0x1684105832a8a4b)) (q (w 0x1a8c169876d0c5a 0x14963c38a550a4a 0x1a8c833817d0c59 0x8145f9906c8bab) (w 0x18b40be81ff0416 0x363c08585ba8ecb 0x34c13789dd0f5a 0x28143ad47fd8e16))) (q (q (w 0x249464189191b06 0x45f24dbc8c9122e 0x28d440b8a130eb6 0x13402789b713e6) (w 0x31ec187810d001a 0x1a9435387fd1696 0x17547be87650d1a 0x404c29281950616)) (q (w 0x19c56286ef0de2 0x2c3452a89f916e6 0x1c4427d84ff0986 0x2702033c6fb0f0e) (w 0x14961c684170056 0x37fc0ff81eb0da1 0x189c31685fd02fa 0xc3c16e8a8c83ff)))))))) (q (q (q (q (q (q (q (w 0xb740848d5a8bab 0x11a455c476585c6 0x14842ea8765136e 0x404c2e685d31efa) (w 0x7ac377914d0db2 0x564562801d22ca 0x2dcc14b84fb0986 0x98c129825d1c1e)) (q (w 0x7fc351868d0e26 0x1c4427f852500ce 0x295458686fb13f2 0x17f471441ff8f0e) (w 0x27e4292806703fe 0x1e1c38884ff161a 0xd3c55c40678df6 0x94e2f488fc83ff))) (q (q (w 0x185212ec63f1135 0x14dc44d8a390286 0x35bc1ac8f630a96 0x50e1ad88411432) (w 0x50c4118bbb11e9 0x41f447988f11f16 0xcd44e984c30616 0x2c2fd8ac506da)) (q (w 0x1c4427f84fb00ce 0x1bec4fc8a55161a 0x2fb20a1c2530f0e 0xa5c0ff42638ce2) (w 0x1d545468f8b0e26 0x6544fc88f309fe 0x13ec52a8b0d0286 0x50e37d87870e22)))) (q (q (q (w 0x7fe65880410615 0x82c27385cd0ee1 0x1e1c351862902fa 0x13fc0a1917c8417) (w 0x2c2fd820b0e22 0x1e1c52a8b0d00ce 0x454c0be41438df6 0xd240a1869b0c52)) (q (w 0x19c00585fb158a 0x19e3c38a55161a 0x19a0a1c58b1821 0x446c4794067a026) (w 0x221c4128d228417 0x36cc2c18a7b066b 0xd6654688f51206 0xd64234c06711f1))) (q (q (w 0x2dcc1b687f086b3 0x240c47a85c9044e 0x2a3446d8ca1118a 0x45dc32c829711f2) (w 0x82e033820b06b2 0x26147ee80d91645 0x1e046de82fb0e9a 0x2421acc2330df6)) (q (w 0x348c048c825110e 0x231448188f511ee 0x31a412284691202 0x82c0ca835900ce) (w 0x139e571891e8417 0x246c39f886908e1 0x1fc65d689008e7f 0x27d444047fd88d2))))) (q (q (q (q (w 0x1e2c13c815f00da 0x23144498227053a 0x32434c7ef151a 0x1bec2fc85b51b6e) (w 0x21a643488da923f 0x247c43488792199 0x20f422f81950ffa 0xe0c44047fd8416)) (q (w 0x284c5fe87b6907b 0x21e443986910326 0x17a47678b3f0d26 0x111c41e8b7311fa) (w 0x23cc47b84dd0afe 0x19c44c88c51126 0x1ff475f89011206 0x94a0c9c20b08d2))) (q (q (w 0xd6c41e8cd316e6 0x23c46368447044e 0x240c47988f711b6 0xd648bb88c51126) (w 0x64c5b684f70986 0x268c44c420b8416 0x14ac37d80410ef6 0x13763c08f0e86b3)) (q (w 0x19c37d83590326 0x1bec26e43598a56 0x37444cf821a89bb 0x1ff668283f51a5a) (w 0x251a41ec1411201 0x233c4a189291146 0x2dcc315815f107a 0x1bbc22d81d30a4a)))) (q (q (q (w 0x14ac26e849b1a9a 0x13f427884c300ce 0x1bec389829706b2 0x748b28d2c8a4b) (w 0xd0456247fd8ffa 0x36ac023800b10d3 0x97c12885250ffa 0x13f403386fb0e26)) (q (w 0x32023c2e706b2 0x8d424d8ac50682 0x946136852f0de6 0x94412c847b0de9) (w 0x1bec023870f10b6 0x216c674852b06b2 0x9461ac80470e1e 0x16046ff800b0061))) (q (q (w 0x99412b81e910b2 0x1bec023870f04a2 0x11e1ac84fd09e2 0x78c0f58bb91589) (w 0x9460188dff0256 0x741b381850935 0x94437785fd02b2 0x96c37a42518a56)) (q (w 0x116c56283410936 0x1bec128800b0bf6 0xd6427884fd0a56 0x278c7c08f3884a3) (w 0xba212bc6fb0466 0x30dc46d88870fde 0x1dc2c1845904ae 0x224c47a88f7053a)))))) (q (q (q (q (q (w 0x2cec278871b118a 0x240447c89030a62 0xd6426e804704a2 0x278a023c0670a56) (w 0x94622c82350bfa 0x3412cc5fb10d1 0x125c249825100c2 0x94637d88f708b2)) (q (w 0x96e31386c30765 0x11c126853104a1 0x1374480852b06b2 0x9745c140478a56) (w 0x23e402087050a62 0x13740238b991202 0x14ac03386fb06b2 0x17ec204800c808f))) (q (q (w 0x16c422c823313c6 0xdb4851862c849b 0x9fc128cc5302be 0x221c11387ef104a) (w 0x9345468c3711b6 0x23cc7b980151d1e 0x23d42a0871b00ee 0x15ec62089011206)) (q (w 0x2c3447c8a170986 0x11c58582b10cb2 0x94474b424d80ce 0x2a9444387ef104a) (w 0x23d446d858300ee 0x3dcc00a82519206 0x130c58682b11616 0x196447c87f1142e)))) (q (q (q (w 0x97603380470562 0x23dc22c873d04ad 0x99629589010a62 0x97413281951131) (w 0xac432c88f9049a 0x9364628067008e 0xc212ed07b11ad 0x1194233800d02da)) (q (w 0x196448042658dde 0x3d521acc0470562 0x1bec6c28fbd046e 0x117c295857b0a46) (w 0x2522204c899032a 0x21cc5098c31175a 0x2dcc1c4891e89bb 0x102426e911f0a4b))) (q (q (w 0x654747903506b2 0x226412e801508be 0x196412684f109ee 0x11c1588b0b142e) (w 0x107c3f5404780ce 0x3ca429185270966 0x45a40048c28849b 0x2ec467787d502f2)) (q (w 0x8c415686fb185e 0x216401e8d3a84bb 0x36143ec852286b3 0x196444c86fb032a) (w 0x14ac02382ad0462 0x32b4148440980ce 0x102412e84b30b4e 0x14ac6c287d9049a))))) (q (q (q (q (w 0x1bec8448231147a 0xab432c8899032a 0x12aa126c067008e 0x9764988eeb140a) (w 0x30ec899875d18a1 0x31a4173836d04ba 0x3df47cf82e30c5a 0x10c19881c51d02)) (q (w 0x4342fc8ce900da 0x2f547c98e8f061e 0x3d0c75881731e52 0x130c118852b00ce) (w 0x13c432c86fb2112 0x9345408015147a 0x249a021c047055a 0x102649489310a62))) (q (q (w 0x23dc47c85311201 0x11c156865900ce 0x12ac22c89e28957 0x934021885b19d2) (w 0x10e02382ad0462 0x24c2023c2351f01 0x24458e424d95c6 0x2462268901118a)) (q (w 0x35fa255ca8116d1 0x24a449a89432266 0x389447a44dd9292 0x31a412e84dd1206) (w 0xb9c1b68ea10922 0x1b1419882e30c5a 0x364408686191efa 0x17e42fd819f00da)))) (q (q (q (w 0x2f54672830f0dde 0x3d0c75881731e52 0x196484480670462 0x1c5c27887130986) (w 0x12ac54080150df6 0xb9c61581d484bb 0x8cc571873711fa 0x20d45218a13186e)) (q (w 0x1c6c02186fb106e 0x17e405b905283ab 0x11647728d4904ae 0x91461b809111ee) (w 0x94415d8ef0816f 0x1ccc06583e5118a 0x2dc4428a430e6e 0x1c6c0ea85c50b86))) (q (q (w 0x542558f93048a 0x13c412e88f51502 0x196438b84c30e26 0x240c02186fb2112) (w 0x1bec32c90891202 0x23d42c18902816f 0x13c484480b70197 0x19c47c86fb0e2e)) (q (w 0x20940ca9048816f 0x348c04888f70e36 0x127c12288f91206 0xd62048c90104e6) (w 0x33bc095c7d50256 0xb9c18782691796 0x1bec38d873714f6 0x284c41b8a430462))))))) (q (q (q (q (q (q (w 0x19e477841d5906a 0x84e5ba87370426 0x4645bd8879110e 0x23cc38d81d50b8a) (w 0x240412288c51206 0x1c5c26180b70122 0x19c02190890cb2 0x24603388f90df6)) (q (w 0x1a6c6248d9b188d 0x65447b411996e6 0x21dc56d8d3a83ab 0x8c43ea8bcb19de) (w 0x1d7418781d5186e 0x11c423c8447009e 0xd6c47841d58df6 0x3fbc7aa8b7284a3))) (q (q (w 0xb9c1358235046e 0x13c4428a430e6e 0x13dc128847903aa 0x2dc480871b0986) (w 0x10c37d87170cb2 0x3522048c09111ea 0x7565b985f9095e 0x20dc43c8bbf0425)) (q (w 0x205c50c881b1426 0x130c122871b0122 0x1bec38b86591202 0x1bec84489030086) (w 0x2b8c541873e8123 0x75449a8943088e 0x2dc38b8043032a 0x23e2109c6fb00ce)))) (q (q (q (w 0x2dc47980670122 0x292c2bf8a388123 0x25742bf893c84a3 0x185409f826c84af) (w 0x2d741ad85e9009e 0x97648c89091272 0x15fc55e916712d5 0x21e4421881b04ba)) (q (w 0x1bec12882570e66 0x246a128cebf0986 0x75412889470426 0x654634849f09ee) (w 0x1c5c02180670466 0x2dc37d86592112 0x32c47c41d58122 0x1bec84480670122))) (q (q (w 0x84e11b8f568197 0x2f2c6778adb06b1 0x1d6c118830f0faa 0x1492128c6fb12fe) (w 0x3a3c109425788be 0x224c346852f04da 0x185431f8251027e 0x2d742f48673009e)) (q (w 0x284c47888fd06b6 0x21e443988431036 0x13dc00a88f31fde 0x10c37d80b70e2e) (w 0x7546d980cb04ae 0x240c32c89010cb2 0x23da05bc6fb2112 0x23e405b89030afe))))) (q (q (q (q (w 0x19c37d90890122 0x231427880948123 0x1d54546871b11ea 0x290c5098a7b1da2) (w 0x1d54546871b10e6 0x247c1a48666816f 0x19c45b985f90d36 0x32e02187331fde)) (q (w 0x2de06580b711b5 0x2da2065d1491675 0x2da0eac0910562 0x3efc53785b7227e) (w 0x10dc361862d021e 0x2d441c18a0904e2 0xa5c0338457166a 0x13f4388871b1b8a))) (q (q (w 0x1cbc3aa819303aa 0x1bec04882b1055a 0x2fa462940b788d2 0x20ec47a84d11312) (w 0x84e43c887d104a 0x94661588830019 0x1a3411985f91612 0x1d6461b88fd061e)) (q (w 0x46447e42578eba 0xdf48b0826f00c6 0x8cc674862904b6 0x96e00c85748233) (w 0x126424b8d9707f6 0x1c030845d0196 0x19c08c82330df6 0x1c440488dc50562)))) (q (q (q (w 0x9f2065c6fb09fa 0x18a40af80cb151a 0x1fbc47e85f90d36 0x2b8c1738257110e) (w 0x10c37d82130e6e 0x13f438d8dc5052e 0xac4397819303aa 0x24415680b708d2)) (q (w 0x24415688c50eaa 0x15ec2c18c9e816f 0x75423480b70c2e 0xac415687550326) (w 0x28e205bc72f0122 0x1ccc5b98a4b0082 0x314c46a86dd06da 0x2094268872f163a))) (q (q (w 0x32e41b8a431072 0x290c367867117c9 0x35f42e188230856 0x1a8c03b80cb11ee) (w 0x240c46280410ef6 0x244156804309a2 0x2c6447940cb816e 0x28dc51d88f711e2)) (q (w 0x10443c881b11ea 0x4665cc84c30ef6 0x143c1db8b2b1fdd 0x93449641938e3e) (w 0x75639784e71476 0x267c109c1110059 0x2a642fc8d930782 0x20a40c9844703aa)))))) (q (q (q (q (q (w 0x1b3c21585c3106e 0x1dec5f286710da2 0x4645cc84c30d46 0x64e37d80430196) (w 0x249c2098ae31271 0x1043bd81190326 0x240c06580430df6 0x7410d40cb816e)) (q (w 0x425448141198882 0x23e405b80cb0af6 0x13ec66740b780ce 0x236402088cc8197) (w 0x125a0c9c5830afa 0x37c08f41d59df2 0x36ca126c5d90bc2 0x95e61b8c6d22ee))) (q (q (w 0x24402182ad0415 0x1c9401987588087 0x224408784bc8067 0x32f437486eb0782) (w 0x82e27b8383146e 0x97625b810f1121 0x4665d581191e8d 0x9c6512896b1279)) (q (w 0xd664c280631989 0x352a1f2c0e50aed 0xfec57944138f32 0x2b4c6bc44698932) (w 0x169c2d18ceb005a 0x242255c4b9097a 0x17d441544af8562 0x37b4287444f889e)))) (q (q (q (w 0x139e50a8e4e89bb 0x2832292c4ff1a1d 0x14dc66946198f0e 0x360c2c58b6a8cb3) (w 0x14b42238a1e8dbb 0x1e6634187528e7f 0x343a3ecc1db0335 0x19d45ba47f189f2)) (q (w 0xc0460547fd8a92 0x20d61568a808603 0x8cc17d8f071b99 0x38c0968d969073) (w 0x7845db801f0a3e 0x1d3c1ff82331b32 0x147e17d8c0b0dee 0x210e00c80e31b2d))) (q (q (w 0x7c67f803f1dc1 0x8cc0038843178a 0x302c37b874f07fe 0x15641ba485985f6) (w 0x1d3c42c851f0082 0x15ca28fc2fb0dee 0x2166249849707fa 0x216e25d84f71bbd)) (q (w 0x147a434c02b0665 0xff4249451f8f02 0x2edc23f8f0a90ef 0x1db4213876e88ff) (w 0x52c4ed48819f76 0x224c441c24511e6 0x15a45e248a391ea 0x308c46245698e9e))))) (q (q (q (q (w 0x1e0c2998b5c9213 0x1e7c02c88f10dee 0x15a417389090fce 0x14ce53286f70f06) (w 0x1c423f3c4d70e0d 0x167c72c49198efa 0x7ec3ae491f805a 0x22f401649278eb2)) (q (w 0x11d245ec3270652 0xcde3c78a85066e 0x240c496c04111ed 0x2626393872d12d7) (w 0x360a4d1c0e50ae9 0x39ba4dbcd7f140a 0x18ec47849c1888e 0x27560048f5893a7))) (q (q (w 0x261c61884a105d1 0x166c3b844a19426 0x1a8c53849db8efe 0x238411388ca93bb) (w 0x27d626b8b4693e7 0x16bc1c18d650059 0xcd461b4a058b5a 0xcd63aa8c6918da)) (q (w 0x1ee2506c5f919c1 0x22ac73b87270942 0x1bac24e44a19152 0x10fc2814495892a) (w 0x283224ec5df0bba 0x28c4506450382e6 0x287e5c2819a942b 0x1b3a51cc63b1229)))) (q (q (q (w 0x149a532c67f087a 0x115c28240a98152 0x2e2a552c4950936 0xf742604aa78222) (w 0x2aae0b6813c87bb 0x2ae64998b431261 0x13ac49084e11221 0x2af65e9838309d7)) (q (w 0x562448c3c11121 0x62c29741eb83d6 0x39143168013031e 0x2401e8e811122) (w 0x13ac25c84bd021e 0xf62618abd17a6 0x22420c5d1151fed 0x12e4087803d19d2))) (q (q (w 0x2f4c55e84c3097a 0x18ac0b68012807b 0x118400686ef1c8a 0x2af4275803d08c6) (w 0x125a01ec4c317a6 0x14be38080630aca 0x244255ec1010bb5 0x2b0e66e892f09aa)) (q (w 0x2b3625e825d0971 0xe242ccc4b90b32 0xd841d64acf8bf6 0x407a572c37d15b7) (w 0x10ba0a8c1510fb2 0x21fc5f2442f8be2 0x70488245f18a62 0x11962328a268fb3))))))))) (q (q (q (q (q (q (q (q (w 0x359a3dec7bd08e5 0x240a513ceaf1506 0x1a4063425784ae 0x379439e800c80d3) (w 0xe1610f83848e7b 0x5a202fc05f0019 0x15fc5a04af98ab6 0x2c6636086289623)) (q (w 0x23dc591c57f11f1 0x2c640cd4b29832a 0x2ca659489029633 0x1dbc107832522a1) (w 0x6542b78b290ed6 0x263c6b64b298af6 0x263e45b89291a06 0xb9c3a6867d04a5))) (q (q (w 0x207c3dc87a11846 0x111c6408725102e 0x23dc4628903043e 0x432c47c86f7115a) (w 0x231240fc8f31742 0x2cd647a88ad1a42 0x147c594881f2196 0x23cc0ca852b0ade)) (q (w 0x2ce44c788ce9673 0x432c40f830b11e6 0x15bc28f852b1652 0x424199498f832a) (w 0x263a594c2e305ba 0x15be0ca856f0f02 0xcc6014802b0661 0x12624c7c31d1ac1)))) (q (q (q (w 0x371c12f849707f6 0x2d7a59cc6ef0dd2 0x12a625284a90afa 0x1dac3b68ba70425) (w 0x118c230800c8427 0x168c8ae8ec888c7 0x1c2c05d845709e2 0x19ba06ac03f01aa)) (q (w 0x12ec25f86ef083a 0x16b43598e5b0e1e 0x2ca40848ceb005a 0x12ea59dc2dd05c6) (w 0xccc2d68e5b0e1e 0x216c5534b418052 0xb7c5a0802d0222 0x17fc006900b007e))) (q (q (w 0x70413784630dea 0x8cc1568b3b1c1e 0x354016485b8df6 0x383c16e82e30212) (w 0x8cc42d826904d6 0x1f9400640d58df6 0xfc38584571856 0x9a61198d790df6)) (q (w 0x200400e83d318c9 0x12f40ac81eb0bfe 0xac11987e50dea 0x19bc1f983d29003) (w 0x118422f885b8cd2 0x6541e94aa78dde 0x17fc278801d18ca 0x1bd4400815903d6))))) (q (q (q (q (w 0x9bc1358aa70fca 0xc741078ceb04d2 0xac0df8d7905ba 0x2cea0acc6fb0466) (w 0x704385826b055a 0x278c22b84630fb2 0x8cc0ac80d50bf2 0x1abc60e40d58df6)) (q (w 0x19a4210866c82b3 0x87c45a42698dde 0x254446c88790bce 0x276439d8ab91182) (w 0x31a447c89010282 0x27020a0c30f065e 0x24fc49285e7043e 0x2764460895111b2))) (q (q (w 0x1d6c73e895a8e77 0x1d8c39a88731426 0x3afc173830f1003 0x24c451d8922916b) (w 0x22fa4e0c44d088e 0x89c10f88ed05f2 0x179c44289c11056 0x253c46b857f0ec2)) (q (w 0x3afc4ae893d128e 0x270617c832c928f 0xc3c0a088990e75 0x1d8442941419d7e) (w 0x21e443987ef1426 0x251c4e081408e77 0x506173830f116a 0xc7c1838a551001)))) (q (q (q (w 0x3e646c78ebf0282 0x19c418782e70f5a 0x40c08886bd0d1a 0x24f42238c9a8283) (w 0x1bac37c85291246 0x18d411088a51b9e 0x25743958a55117e 0x253c4768db30bce)) (q (w 0x18c0a3430792ba 0x14ac0738f991b1e 0x1a34338830f153a 0x30b408181110212) (w 0x2a6c6b84147863e 0xc3c0a388018eb6 0xc7c616868d0ce2 0x42408883071206))) (q (q (w 0xc7c187868d0d7a 0xc1e18f88da828f 0x34546334147828e 0xea42dc48b5844e) (w 0xe8e0cd80150746 0xad438883a98566 0x18c463049238dda 0x1c4c54e852b1b1e)) (q (w 0x14a41b4800d1246 0x1bb437982330482 0xcb43ec82e30302 0x19c4187871b11f6) (w 0x1b0435e86570d1a 0x51c08181110212 0x1a8434f802d0282 0x1a6c33e8c0f0caa)))))) (q (q (q (q (q (w 0x66462749238d3a 0x8cc389836912b6 0x1f6417181810dda 0xe8c3884947865a) (w 0x18d445382b50747 0x8cc1208369001a 0x1f6417181810dda 0x5040a3894712a2)) (q (w 0xb40848c0f0caa 0x1af4360869d0d3e 0x19f435086570d36 0x5040a38923065a) (w 0x1954350869f005a 0x1a7434d867d181e 0x248e11982e2914f 0xe8c3954947865a))) (q (q (w 0x90431a800d114a 0xb8c0c083690dda 0x253c4a3832d0fb2 0x4240a08147114e) (w 0x1b0432a869d005a 0x195c34f869b0d7a 0x506607867d0d42 0x1cca0a3c02910d1)) (q (w 0x40414a424190fe 0x1e0c6f143a38206 0x1a7e37c86188c6b 0x1e0e00585fd0061) (w 0x21a6211810f0059 0x229e1c6841714ed 0x39546bc81391341 0x251e2d0802c8273)))) (q (q (q (w 0x251a4a8c4270b65 0x17400649478b3e 0x378c2b8874c80bb 0x256e08885b28ae3) (w 0x24624d0cb0908c5 0x2e3c01649c189ea 0x278e2b190c893b3 0x2b3253bc9510ed9)) (q (w 0xe0c5fa8a9b884e 0x3e3c45d4a9d89ee 0x22ee46f89171192 0x34142b78b0d0609) (w 0x742b3856b07ee 0x1222b3c78101ca 0x3a043538ce90f86 0x15c4020829316e6))) (q (q (w 0x34b427e8dd7073e 0x1b64368841b0ba6 0x159c00f8d1703ca 0x1d3407286ef0e22) (w 0x2ae63c086f70e96 0x2cee3f7827d1189 0x15ec4818761110e 0x21b42338049151a)) (q (w 0x57c0208fa90dee 0xa0409a82428093 0x2e4458282b2826b 0x12409a86f51336) (w 0xa4c5b986a70c56 0x13f41cf85710082 0x174c3468d2d09ee 0x79436c86d10836))))) (q (q (q (q (w 0xa5c00f8d171356 0x39438987110ace 0x1e0437b874b0e9a 0xac413540499572) (w 0x90e1888fb8826b 0x3f7442181311c3d 0x1eec44382568503 0x31a41858281043a)) (q (w 0x95c27b8aba84af 0x95e0218fa9164e 0x12a41aa836d0b71 0x23e447a90711ec6) (w 0x21543f9879f104e 0x24e220dc21d0dce 0x159e78d88e90e5a 0x106e2b38b270835))) (q (q (w 0x3420d82592215 0x1bc43798235046e 0x7fc280828107ae 0x95c3aa8ba11102) (w 0x1a1c156851f161a 0x2b243d6852b130a 0x1a245db89b10cfa 0x130c38982970092)) (q (w 0x8de3c086f70e22 0x95e36d8a0712f1 0x8dc37b87811e6d 0x106e27b8b688503) (w 0xa0c740813b0c51 0xb7c18f82e31aae 0x2e436b45718472 0x95e12b8e8a8173)))) (q (q (q (w 0x95c477829f1265 0x37046ea862a84af 0x1afc12b829f86da 0xc3c14180b90d1a) (w 0xa1c31542578986 0x3a046e081131baa 0xa1c02645d38d7e 0x18b45f586ef19ce)) (q (w 0xa1e69585d30c4e 0x4f403fc07f0019 0x71c08985850ba7 0x2afc74086210c4a) (w 0xdf41cf839b0dae 0x31a42d88257050e 0x1404185856702ba 0x1616088876c84af))) (q (q (w 0x1a8c5ad8ab5005a 0x140412b86d989ca 0x26c456486870836 0x1c4407180df176e) (w 0x1c4c1408571046e 0x261406c86f70f02 0x12433e86890f5a 0x23bc11088c084af)) (q (w 0x23d414f84a48db7 0x1afc3b08887104a 0xc3c14180b90d1a 0x44a05cc5010986) (w 0x189431081c70ba6 0xe7c36b8abf1d02 0x1b6c05c828706fa 0x140436c8c690b62))))))) (q (q (q (q (q (q (w 0x37c5db8ac90d0e 0x8dc0ae871101c6 0x1c4c14085710ace 0x261406c86f70f02) (w 0x19f434489b10f5a 0x95c372821d0092 0x1e0437b87110836 0x30644e740b99d56)) (q (w 0x95e11088a282bb 0xb42d986ab05a5 0x1db4088876a8503 0x1dbc187848c850f) (w 0x1e7c8a38d230af6 0x2c9c41588551046 0x7fc14082870d46 0x14ac3aa8ba102ba))) (q (q (w 0x1c4c1578e77052e 0x159c11b86f70f02 0x2edc56480b90ade 0x12433e86891362) (w 0xa7e19a890282bb 0xabc0ae8335903e 0x1c4c11b80b90ade 0x19f456487810dee)) (q (w 0x1243448bb71362 0x3adc674899e8173 0xac01382011d56 0x124344821b0566) (w 0x1bdc11b87130172 0x19f4564881f0f02 0x1243448bb71362 0x463a0aec781046e)))) (q (q (q (w 0x86c10081fd1b5a 0x2edc05c89850086 0x12433e86891592 0x373c14f42379d56) (w 0x1bdc0ae82370ade 0x26c433e8ac90f02 0x5760248689176e 0x86c2b78dcf1101)) (q (w 0x1dac14382010b66 0x1b040ae8ba10eda 0x1bdc5648bb70172 0x124344867d0f02) (w 0x5762e488da8173 0x8de461876911bd 0x22a214fc56702b9 0x24242bd88b3163a))) (q (q (w 0x23cc14f830f13a2 0x1b9c42a87a1104e 0xa0414386a3164e 0x159c3c088811cee) (w 0x1d545d081ff0082 0x27144a389d0853f 0x251c2e68b9a8837 0x12346c782d2891b)) (q (w 0x12962b385c8891b 0x126c6d58dd11711 0xdc40c98b7e8adf 0x234446788cb118e) (w 0x23742be85d68327 0x238447388e511c6 0x15ec43745719156 0xc3c4e888fd11ea))))) (q (q (q (q (w 0x110c0c98571094a 0x3a443518b270ade 0x1234140829f050e 0x1045d088810ace) (w 0x2e0417386870cfa 0x1244c2874f01ba 0x3c3c6de8dcf1cee 0x130c38982970172)) (q (w 0xa7e3c086f70e22 0x452c3c182431305 0x1fcc413815f10a6 0x1b9c42a88b5110e) (w 0x8ac76b42438f76 0x64c1218570891b 0x22c089848d164e 0x1bbc22d845d001a))) (q (q (w 0x252c2b78c690b62 0x35c5c0868721f2 0xa5c7878e7701ba 0x3ea438884c30e26) (w 0xa7c546832d0cfa 0x2e43a78dbd1b9e 0x1244c286f70f02 0x18545be87968327)) (q (w 0x11c42968b868487 0x23c442a879f06b6 0x39dc0b488f911e6 0x32040e7814e88bb) (w 0x1f4401a88f30486 0x7cc0b387d30f92 0x9dc16382c50252 0x231447c823704f2)))) (q (q (q (w 0x1e843f9879f108a 0x1b9c42a87b10ff2 0x185c5468e770f76 0x19c40c9825308ba) (w 0x3c3c0c182e70182 0x1c442618713052e 0x373c14f867d1f52 0x1e0405c874f1b7a)) (q (w 0xd602489850dee 0xd427b84fd1625 0xa7c3888f0f05ce 0x1e0405c874f1b9e) (w 0x2a340ae40358dee 0xa5c01a84f51f52 0xa7c33e87110e26 0x1e0405c8dbd1b9e))) (q (q (w 0xb201ac0490dee 0x1734060ce811562 0x1d1c2cb81690b26 0x19f427a84fb0616) (w 0x1c4405c8dbd0092 0x4a601a87810dee 0x107c1ea85fb1711 0x53e14985270a46)) (q (w 0x320b3c7c319d1 0x53c19a404d809a 0x19f434380d70886 0x373c14f8129006a) (w 0x3c3c02489850e9e 0x1bdc3c080b91b7a 0x4a43e5856e8253 0x36f434380350886)))))) (q (q (q (q (q (w 0x2e43a78b811e1e 0x1bdc3c08dcf0092 0xd427e8b68806b 0x4a63c086f70e22) (w 0x32d42f4800511d1 0x53e01a8b68800b 0x294420d84e52241 0x23bc2f482568327)) (q (w 0x73e7d488c112ae 0x23dc110814b0e7d 0x22b444988f311b6 0x19f40e7804111f2) (w 0x13dc09482971b7a 0x124388814f1996 0x1e0405c8f0f0e26 0x220a0a5c0350dee))) (q (q (w 0x224c47a88db0442 0x3ea400281cf915a 0x13dc665814b0eaa 0x1c4414b8129029e) (w 0x36f478780350e26 0x1bdc024867d0172 0x2c3455d40058f02 0x159c415403580ce)) (q (w 0x3b1c24c4049964e 0x12e425e895f021e 0x4a61dd8f028173 0x30b4479819711f1) (w 0x14b45ca414b9202 0x65e0b68a00829f 0x22b20f9c57f17bd 0x43c5ed42378532)))) (q (q (q (w 0xdec15784b9097a 0x2c0048b3309ee 0x2734016424388c2 0x38f41c58b0684af) (w 0x22b450e88f68527 0x1e3447c429f91e6 0x1ca449e433591e6 0x1176438903e8837)) (q (w 0xa7a246c5ad1399 0x129647988f109c2 0xa8e45682a31125 0x15be37986ef1d61) (w 0x461a2b8c59b0ed5 0x106c4aa45ad89b2 0x16a47d0441b987a 0x106a2d4c76f14e6))) (q (q (w 0x1c8c481441b800a 0x147be45c991fa 0x258a20dc41b0082 0xd3c46d45d38562) (w 0x175e2578168869f 0x119c00480291ca1 0x1b66263913488cf 0x1b6236dc5a708cd)) (q (w 0x1b6c0168ca90782 0x1b6e4de8b008db3 0x5ba373c0411205 0x17a447988f5088a) (w 0x240488f887311fa 0x18a40c686d68e7f 0x290c29590408e8f 0x165c48088850bb2))))) (q (q (q (q (w 0x1d1c3468e8112fe 0x1c4438c86e9109e 0x1cfc27f8787087e 0x1b9c0b4804106ea) (w 0xd3a373c0050bae 0x2a3447988c50532 0x78c0ad434f915a 0x339456887830e7f)) (q (w 0x541a782af02e6 0x1041ba841b0dce 0x2b421a7c5d702d2 0x54373cce50e7e) (w 0xabc4278b332106 0x2404514911e8e7f 0x1b1438c84f51206 0x61c2fe86290d1a))) (q (q (w 0x2a34002841b02b6 0x175c1a7845f0e7e 0x864020837502d2 0x21344f088fc830f) (w 0xedc480911f10f6 0x420476584f50d1a 0xb45168acd0c4e 0x1ba436c8aad1eaa)) (q (w 0x5a40208375000a 0x169445646d988be 0x447c43c87ef118a 0x169636c89f91202) (w 0x61c0ce815f02da 0x2a3473b8005042e 0x175c1a7845f0e7e 0x61e020837502d2)))) (q (q (q (w 0x57c0b681710b49 0x1cfc5468e77000a 0x5a42eb834f08be 0x2522d2c04106ea) (w 0x34b44628a430e1e 0x106c4818901223e 0x2a3473b845f000a 0x1d8614b804106ea)) (q (w 0x164453586db156d 0xda400e876109ea 0x1b6e22f816902b6 0xdd43868e690975) (w 0x453a386c45f0082 0x240488f88790fc6 0x2d3c2d3870d13f2 0x4fc36d800b0456))) (q (q (w 0x140cf819b052e 0xd3c22f873f1cee 0x1041ba85d702d2 0x25fa115c0150b4a) (w 0x240488f88731426 0x1a3437689f91206 0x142fe8629027a 0x175c1a7845f0e7e)) (q (w 0x8640e385a502d2 0x64410b804106ea 0x61e1158015030e 0x22b44798541232d) (w 0x447c43c881b11f2 0x61c36c89f91202 0x1cfc002822b042e 0x5a42eb834f08be)))))))) (q (q (q (q (q (w 0x3d742d38e80830f 0x117c2d2818717ea 0x29c20c3c169069e 0x2e2435d41c7953a) (w 0x994014846719d2 0x32d425088b28457 0x410415e88731182 0x3ecc24c852b009e)) (q (w 0x2ee440a86711b56 0xf042638387001a 0x10422c802d1eda 0xd3e7d889d484cb) (w 0x6341328029071a 0x1164314862702da 0x3e44814265852e 0x2d2c7ea84930a56))) (q (q (w 0x119c2bd811102ce 0x285c22c841b0166 0x1be438b82af1202 0x17f437880050082) (w 0x19cc15e40b399d2 0x170406388fd115a 0x3e6a0b3c499009e 0x31641b385571ba6)) (q (w 0x33a4059833302ce 0x240413286f10bf6 0x1450b84590082 0x1be438b82af052e) (w 0x153c51f4265830e 0x285c02080550b22 0xaf637c8717055e 0xaf4132802b1f55)))) (q (q (q (w 0x17047b24265830e 0x1be40658f170a9e 0xe7450f437588b2 0x182c19681670422) (w 0xdd44808c2f042e 0x3d7431486f119d2 0x10401581711aca 0xa5c50b8459000a)) (q (w 0x61c37c8717055e 0x2cc016416784ca 0x84621b83b28167 0xdd61c0862d031e) (w 0x3422c8df90931 0x2a3459d88788943 0x16966b888da898f 0x32546048ddb098e))) (q (q (w 0xe6436986711a36 0x1be400289010942 0x6341be800d0082 0x18a4313815f02da) (w 0x59c1ba80b3038e 0xa5c50b845904ca 0x61c37c8717055e 0x1704808852682cf)) (q (w 0x11640658f170a9e 0x59c0c386f9142e 0xdd622c8af084cb 0x1286546873b2081) (w 0x14ac2508edd1799 0x15ec088810b06ea 0x1a3450b84590836 0x2b9474082af1202))))) (q (q (q (q (w 0x1402087170d86 0x61c0b386f90e22 0x3d641ce812e86eb 0x116437a8467001a) (w 0x3a0450b862b06ea 0x2b9422c8a9d0d8a 0x59c37c87110d86 0x18941d9412f830e)) (q (w 0x1c5c361812f031e 0x59c0c386f90e22 0x63e05a822a825f 0x119c2948fb71eb1) (w 0x63e0b6818f08b2 0x1ccc47e8b3f1495 0x25242688e168457 0x284c7f2893311b2))) (q (q (w 0x14ac578437590e6 0x15ec08583750456 0x10422c815f031e 0x18ac1a78030831f) (w 0x3a0409782bd031e 0x106c13289010d4a 0xa5c50b8459000a 0x61c37c8717055e)) (q (w 0x2ca097c1670d1a 0x59c09786a70d4a 0x87c45640b3830e 0x2ddc5978e06825f) (w 0x240447c88f500ee 0x1427d88ad1206 0x59e46284f10082 0x6743c1821902b5)))) (q (q (q (w 0x8dc462418f833e 0x1fbc4438bbc8457 0x1dc70b8e070f52 0x23f447c88f50b06) (w 0x8ac0b388c51206 0x13ec480841b0986 0x22b4020800509e2 0x2cc0c3815f02e6)) (q (w 0x8de15786e682cf 0xda40ad801d1a59 0xd8c74e42658322 0xaf631480310d8e) (w 0x1b3a1a7c80111b5 0xd3c346862d082e 0x1bc42fd8b290baa 0xd3e60f8041057a))) (w 0xfcc76c85c11d81 0x3b9410b834f1632 0xd3e00a819b0432 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2072825),(7,9003002018100078518468),(11,58487999441027179251516035714464972828),(17,206716306989112),(18,222656339492894),(24,8523413693230766112934),(25,8458710629299623772347559611744277),(26,1153058408905638069),(30,1117019715409453145),(32,2089179),(33,9372067512759489044648),(34,134155586429075),(35,1099005316765753507),(36,126039150806999361078837298),(38,63475763668198435427893396),(40,29017651170518961221894172),(42,5152348601174867364807114489233577),(46,873797844385112213),(47,959373384130732181),(50,345768760524393073637106623182667785412664),(51,136904701649077),(52,76170148910995636475019413),(57,11437553313642615029791),(62,1715941285204574270),(63,873798943896756375),(64,77682892826165798889537686),(67,940872817863762164228316102683),(72,136904701313205),(74,69124237313667704336075293944535506994),(75,206716306989109),(77,27505866598602031528951835),(78,1747441190875791432),(80,1076487319635878103),(84,8117553796212875059357),(86,1860045475479511093),(89,9187532518028453019817),(91,136904701288573),(92,5132053809752971201356658663538870),(96,9445773411616248111262),(99,76169337240741745947525269),(100,470971068452286386016636526280717447315474),(101,9187577550726191816852),(102,1121522766086627540),(103,11363613216609780801565),(105,1319067),(106,75264303209102596143227048),(118,579423041849166354041236054175),(119,1720444884831445023),(120,1148539964663226551),(121,309521885453314471244692078612),(123,28685404113455783508622364466475782906981529329692),(124,5152192608034904641502907529412700),(125,945879886451073128450752921631),(139,77380661308244735987212496),(140,77380034114434932579614888),(144,623996741834678803559212351544),(148,32342123319908009335046172),(149,338961783207467458350067275351978725925029),(151,12080046131),(154,75264635128894884081377428),(156,8080547705979137286298),(160,131407546245311),(161,103367843459921467104993350),(163,139651869827254),(164,3136257270044453732370),(165,114857324944409481677586612),(166,114852565094392136166973485),(167,1531277205727518793),(168,68310876628332444380323976),(172,8671010170416655884454),(174,579420622779915868941484277816),(177,31132717844420014532444178),(178,8377214591768025176125350966452286),(179,75264266387689084722421927),(180,136904634491092),(183,15237848373378008498258),(186,73752592523266994365243539),(187,9482698439805808025775),(194,959373385405841557),(195,1121524964774281385),(197,136354475966553),(199,571992983060721460446888247432),(201,1153061709319774391),(202,136903896236219),(203,8523413693780588830883),(212,4382589180651527231932022762985378217418309691),(215,8781713139112080875696),(222,1035951067718426709),(227,9187519004480523354313),(228,1697985717413249149),(231,529902416745581868723129303096),(233,1144037464950333535),(234,9003002018649833898070),(245,130303403532450),(249,14093884488297558581339),(250,52178243294709244542988366859307597850),(251,1711436586065240109),(255,117661972283475),(261,1153058409308414153),(262,7010605019008362463400),(264,972891332456005768),(265,1153061708312985787),(277,12215287865),(283,75264155491030419136331912),(286,36876702092245022129184821),(288,309521886043763423784488026186),(289,9187577545227425570985),(292,126458870571104),(294,9445746397715736690846),(296,73753145984137649068589218),(297,1917027),(299,1153061707238981790),(300,8523283078395003732130),(301,9298167940976811278509),(302,8523413698179575169175),(305,1711498159052529724),(306,633893007339544014364408586402),(307,1067454278904684692),(308,1062978718837366954),(312,841875397084375512808145223765),(318,93699647064300928037740582),(320,9408960997058751873182),(323,140754603065503),(329,77077802691061419875950755),(333,8781713157803979792557),(335,76170370371003163035238456),(336,12214804537),(337,12080971833),(338,628943363761993171978040287433),(340,11275280441),(350,321264940416113529194403599721418190102694),(351,1873567272162672734),(352,77077839584549566758142111),(361,140204444598494),(372,11437553315291949621270),(373,1376377),(378,2804179850670448672796),(384,1153060608666935469),(387,105015642677306),(388,100066498166935),(389,119861130461267),(396,1751970081485447198),(397,2877975834164675854366),(406,139650796044470),(407,1121514519010992287),(408,139651869827258),(410,12544794892993433321525),(411,973123632819985941526713892882),(412,3320792278522405650501),(414,12027736557651680100423),(421,5213183448167504042025259579375752),(423,862821971737358342651654741769567634075461611447899363155443289374828),(428,9335119978118208200885),(436,130304208838818),(439,12617969311018197213206),(450,1387155418165714980),(455,616563660768709048951132160180),(465,824256599485063327),(468,36059406915258315545822476846159413412),(469,129208119845033),(480,127008761438415),(485,1148544913740472483),(494,614088083216772623535689056406),(496,9187491976835109216406),(497,12986944728738331992133),(498,9298154428528259072189),(514,1053937981793280162),(515,1720444884831838287),(516,9298167939327274491990),(517,312067686534668463266334283487706191696432802788769810),(520,4259907893365913860200269024761600356676862018),(521,4464535452037144838166),(522,3501600854951747152962828382410197281729118226),(523,963885232645791938),(525,16712024187),(534,479138343779741987957084058753565821599774),(535,15385134053259261534258),(537,8523328119890110709896),(551,15385134055458016354354),(553,113811333152936),(554,218259165700130),(558,14020507383004687999068),(561,14430134434),(562,1058467972921188506),(564,616567892009077700153914794132),(566,127008761307302),(567,762599174861357561160967536676),(575,9335047913926831808675),(581,819750801170038951),(582,140754602877135),(584,8634076146023964139674),(586,990910679573102740),(590,633900261816965561004399952032),(593,93694961127440391994794022),(594,76170370371010860020039736),(595,1035929631403188345),(596,846816880043420845699504947270),(597,542283027134301566862374690998),(599,136904701288617),(602,14967005335),(617,1117015867253129305),(622,57493938613083407875084008581625503826),(623,1008922878186299481),(626,140754602614959),(627,13909417047560463065175),(629,136353670561881),(641,129208119910569),(652,2031719),(655,139104932552885),(658,1121520015763882120),(663,8302007727800892956829),(665,76473745627643622361571381),(671,12544222867670566584397),(673,1153052362262986925),(675,14020088513049399828509),(678,1765480878152605755),(691,128657491705979),(692,9445872510601206177980),(695,1121523314969731241),(696,1153061708313141463),(697,112161730027669),(704,69823841733316148160954516),(706,1153061708313125023),(714,1139542112129949884),(716,69823805024494829400899782),(722,1711470125062791276),(724,1153061707843354811),(725,140754602934447),(726,302088503004570591976753799218),(728,1144037465621479638),(729,1008928926440472734),(730,1099007515789009059),(732,909835989534924979),(735,73752592523266994365243547),(736,12080865429),(740,17047568507),(742,1121530462735163601),(743,77682486934780420736827588),(745,75264635097368036818313364),(746,9371792766241902772287),(760,309521886043776935682881765450),(770,8781690634857772146863),(777,2474696634492708073595776679690260),(780,136905574064341),(794,1139547610761928924),(795,604186375885309554020270407861),(806,13355938164705535279146),(807,136354878259320),(812,2535603287448084720123813672026162),(833,139104127639708),(842,14093884496543895765071),(843,123158724927584),(847,16711950549),(856,12080586809),(874,1153051261945897136),(878,38387896273764454123626518),(901,14228349077),(906,1153058408301519029),(910,1153061707239088311),(917,138555109113959),(926,8670969634721742938274),(931,77380034145971125624447145),(932,1153060608599826555),(945,138555109982332),(946,76775607935975732257636522),(947,126456051998774),(961,1040449175089889443),(965,93701122785810777024946214),(967,216058464321554),(968,26374594578),(969,127008694264009),(970,220457182003228),(972,9335151508813493272732),(973,3449209),(974,1071983720075288751),(977,12654903335411828588576),(978,145690391314460),(979,213310356422684),(980,940872817863847750216039440414),(981,217708402933788),(982,15906611389),(983,222656205258780),(985,213860246470686),(986,116561655308372),(987,217708537167902),(988,1860053722890649650),(989,1896082519909613618),(990,841874491349169418482467094548),(991,990912328639266975),(994,138549740404857),(995,130857387614403),(1002,1121500773102297238),(1003,3219755),(1004,1058449279075770522),(1006,126035018123767474849136666),(1008,3416373),(1009,3449141),(1010,1099007515789058211),(1011,206716306907192),(1012,16644882600),(1013,1008928926440472727),(1015,3449143),(1016,1013427027637223560),(1018,3383611),(1019,3416379),(1021,67707963326102559444385940),(1022,14020097521898593361997),(1023,3383639),(1025,3383643),(1026,9187537021625664159913),(1027,3252549),(1028,3252551),(1029,3763473600595984924690),(1030,3187019),(1031,11474712583442113970270),(1033,1099007515789025443),(1036,36573400640615597048528916),(1037,3449173),(1038,75263823593768775262331042),(1040,128656686538949),(1042,3449175),(1043,3514711),(1044,3416411),(1045,1878068121400131634),(1047,3514715),(1048,93696436884974090198638642),(1049,8523395679381676802206),(1050,1121513418693992629),(1052,76472601713314080195051666),(1053,3514721),(1054,138553095626845),(1056,3416421),(1059,3449191),(1060,563010433741979690),(1061,3416427),(1062,3481963),(1063,1121531012893302953),(1065,93701122929993593387991102),(1066,1927607717301207090),(1067,9445872497955345768629),(1068,604186376143618027993171329179),(1069,71939757254718455763452074),(1070,15385134055457680670755),(1071,12617996333166656790595),(1072,136354475982937),(1075,73752592536779443454714057),(1076,122608902586519),(1078,1099002568590680211),(1079,264948790558036187702056411191),(1080,119859250700411),(1082,37783433413506081285963832),(1083,73753219744093997557760205),(1087,115154685747236362636640330),(1088,1153061706232447158),(1092,38387453542908282603651134),(1096,1040455773703422110),(1098,13423149177),(1100,1135030266031145053),(1103,67103537305263849730162838),(1104,128658296864874),(1107,9445696846024066744496),(1117,318542515083837816112944865384311502307410),(1118,9408879919619531792553),(1130,1540284404982276151),(1164,1148554810553540824),(1167,9445881512851987087518),(1169,846779546430947482),(1171,1720444884831944751),(1174,2089050),(1187,140202833862830),(1189,139104932782293),(1192,1076483471210889374),(1197,1008928926440472767),(1200,5050889508714959228579277161291925),(1202,8523301092793580413097),(1203,1040455772025462947),(1204,1071986469458452675),(1205,1032282),(1206,215509513912350),(1207,2877989338365145890834),(1208,75264118741675603815604374),(1209,846779545894019226),(1210,8781708649257825427661),(1211,8523409194030192017609),(1213,1139540462862508220),(1214,138552692940891),(1215,1720477324451766382),(1216,1148557009912447166),(1218,16980484252),(1219,3383607),(1220,1007675),(1221,2804202360970796040210),(1222,4949489840399399017178788863074482),(1223,8670811988391068295322),(1224,1062978719374139562),(1225,9002984002601856041117),(1226,216059135492124),(1227,2878034374362090684444),(1228,140203773485214),(1229,14698569890),(1230,9334971342286396809370),(1232,8781708643209840148667),(1233,9298167940976811278525),(1234,8781708649255677542556),(1235,1148557009576886460),(1236,13020651699),(1237,139101912670395),(1238,93695551328666912121307177),(1239,5152311452092323269575392789512346),(1241,1139541013624758459),(1242,6896623436807041948625028531265587),(1243,4685882870672667426838),(1244,544759813722670512407171031194),(1245,1099007517198532786),(1247,8154316667325106069658),(1248,1148554810553540823),(1249,1139541563380875466),(1251,6287802019077125185725624383627314),(1252,140204713033950),(1253,40545916528978670063829794310695854130),(1254,140754602934479),(1255,140204712902863),(1256,140204712902846),(1257,1638521),(1259,140201558532283),(1260,9445881501855595815086),(1261,1148548761964437694),(1262,1148544913740849353),(1263,16040845503),(1265,1139540463198052540),(1266,129208120066218),(1267,1071985917487964323),(1268,131404995608734),(1269,128656283213930),(1270,1040455772562514078),(1271,1121518367436087446),(1272,11363757331797856657444),(1273,963872587053187123),(1274,12618117933655399260215),(1275,136905574064344),(1276,136905574064343),(1277,7896062250293172453527),(1278,968391031363518614),(1279,179775386009630),(1281,314473646274547786197221392422),(1282,77077802691065819533222057),(1284,1040449725718405270),(1285,1053954476615459010),(1286,15772475558),(1287,14020363234275937181756),(1288,8117513258318335000666),(1289,3383679),(1290,1058472918508732587),(1291,136903694655657),(1292,3416405),(1293,999917878962200774),(1296,1040432131384615062),(1297,210564597612600),(1298,1135017065582338117),(1299,38388006945221697126178836),(1301,127008760971375),(1303,1148541614467752086),(1304,102266125508775),(1305,1720444883154198590),(1306,841875396419801814003538870292),(1307,1153058410180829385),(1308,139651399532665),(1309,140754200223957),(1310,136903694672053),(1311,75263823616291722141278388),(1312,136903627808952),(1313,3416445),(1314,3121529),(1315,140754603008190),(1316,73752592536779443454714051),(1318,1391679361644118066),(1319,9039904515644030443671),(1321,136904298897592),(1322,140754199961781),(1323,1139515171880214682),(1324,124826276897692723404488783),(1325,1121530461929676984),(1326,117112149917858),(1327,855787295844245658),(1328,1720444884831821886),(1329,1144036913717887150),(1330,1153052362262978765),(1331,13208440772759499882534),(1332,1121514519010910377),(1334,106390084249006641771118624),(1335,113262516822174),(1336,1071983720075550921),(1337,1153061707843354831),(1338,1153061707843297487),(1339,77380661303742785492861086),(1340,136904298922197),(1341,14093884496543493054526),(1342,1148521271623344282),(1343,1071983720075288745),(1344,136903493492920),(1345,3121493),(1346,216059739791394),(1347,1121530462130856105),(1348,12214247475),(1349,122609976205402),(1350,139650460467263),(1351,71939794188723605458084010),(1352,1376359),(1353,28413151358217949832331284),(1354,139104932864213),(1355,9445795944459470119113),(1356,140204444573918),(1357,591805162583427259031927537862),(1359,13909268418326325510214),(1360,1144037462735388731),(1361,13909259411126936551492),(1362,614092012225677362780935061652),(1363,8781708643209840279722),(1364,9003069580890380656821),(1365,69823804812800355059663011),(1366,127008761372879),(1367,1531271707766628405),(1369,1071983720075485385),(1373,15436677288),(1374,68010268698602297355395223),(1375,1153048512159940783),(1376,16913350765),(1377,136353804779609),(1378,8523413684433464918178),(1379,5111771402567281864138860839665860),(1380,1067481769648562348),(1381,77380587606835733886230722),(1383,8523409190731657134275),(1385,100067571908759),(1386,139104127525077),(1387,140754468643004),(1388,999920078253891738),(1389,7969952820925856006339),(1390,32342123319906909152313362),(1391,4095654622004349616158),(1392,11363577188362517651506),(1393,208915598762076),(1394,8523368656685273522371),(1395,623979210676156382803335020698),(1396,9372080957029863637052),(1397,206716306915381),(1398,8670969634170376511647),(1399,11437526295343385714710),(1401,1121517267924459668),(1402,128657827389637),(1403,208915598762044),(1404,1121522765885300893),(1405,213860850753570),(1406,115461713941134212556906606),(1407,73753109108662251763941538),(1409,1071985919098577069),(1410,127006882062499),(1411,1071983718196240547),(1412,1071985916682657955),(1413,140204444131497),(1415,9187320822454331687062),(1416,38388006954238242833793115),(1418,12544200349672563974212),(1419,129754184147025),(1421,38386789383549439405645877),(1422,12617996333166656897079),(1423,3088727),(1424,8634085102639039438944),(1425,123153825914971),(1426,123159664599129),(1427,15705358435),(1428,76773726363573865208463530),(1429,1071986469458731210),(1430,14130620340011451170884),(1431,3137847),(1432,11363577186163293044772),(1433,1121530462063894712),(1434,64684246774926756673192021),(1435,72241988714110318246510746),(1436,68614510215940685220487349),(1438,140203236311206),(1441,4686036005155095937084),(1442,1711436584052023349),(1444,12618469245762616885335),(1445,70729171052474814881349786),(1446,8781708649257691013290),(1447,127007418769566),(1448,1040453574143418569),(1449,981902380739748003),(1450,1071983720075174051),(1453,140204712976606),(1457,71032767728592055201939643),(1458,1720444884026744894),(1459,73752334156245677089636499),(1460,1638568),(1463,1099002567986733239),(1464,1153061708111864030),(1465,15772475590),(1466,1711437685778645084),(1468,309521886043781438182393348146),(1470,11363464597822077575204),(1478,117661166788694),(1481,102266795630643),(1482,12544222869869992517705),(1483,1878068122004111410),(1484,140204444647640),(1485,1153061706299465897),(1486,1884233),(1487,1884360),(1489,92365889396775),(1491,140754602647727),(1492,8781690623862655934622),(1493,9445804945609732980912),(1497,112712626946228),(1498,139103322218668),(1499,139103053717676),(1501,12617964804669790797879),(1502,14093884496542821703711),(1503,126941823295046977894154269),(1504,77380587606827486407917723),(1506,9445872510601205874844),(1507,1040435979809480854),(1508,1720475121737383995),(1509,8523251547150365376681),(1510,70729318639943150436868250),(1511,126458065264724),(1513,136353804877913),(1514,828762948495548552),(1516,8191327264457543295155),(1518,1058450378654703779),(1519,1720444883825385566),(1520,9445854480257496047785),(1521,1071983720075436227),(1522,1711436585126076507),(1523,855787295844130979),(1525,130857387475139),(1527,1148544913472184495),(1528,28413003779752412666306598),(1531,4686036004055584063548),(1532,12618144953603694714950),(1533,1720444883153936415),(1534,14093884496543492792351),(1535,11437481256048577101871),(1536,1121517267924459716),(1537,14020088513049064284189),(1538,767556375848779145243385061426),(1539,1153061707440644286),(1540,1067481766225600674),(1541,1153060608666992821),(1542,9335110951675620638893),(1543,15906726044),(1544,12617996333166656921670),(1545,1004406083547447455),(1546,7896062248094149165211),(1547,1148547113099509926),(1548,140752455327920),(1549,71939794188730202729169068),(1551,138552223965364),(1553,1387155418501275701),(1554,136354475868249),(1555,4686036005156035461182),(1557,1099007515990450354),(1558,139650460000379),(1560,1720444882952609847),(1563,14094150241908870299742),(1564,8707921672961711882405),(1567,1035950524204638402),(1571,1071985919098699932),(1572,1071985916481134748),(1573,73752666337266536235303084),(1574,9408879931715770310831),(1575,139649252049017),(1577,12617996333166656798775),(1579,126458199482454),(1580,13624737989),(1581,1058459174680486046),(1582,1004421478052601992),(1583,140202699579566),(1584,9150593986731625611357),(1586,8781713157803979694253),(1588,1144037465285902431),(1589,1720475121737252923),(1590,119859250716795),(1593,12617996334815991488534),(1594,213860716535842),(1595,139104597319867),(1597,5152311451789907329214400867582106),(1598,1153060609204248796),(1599,1878059874593038386),(1600,1531277205727518773),(1602,8265123247402617921620),(1603,11363577187812761837597),(1604,126039003160936394095476786),(1605,116559507824724),(1606,1148518522038804630),(1607,12544200349672429731917),(1608,138555109474428),(1609,1531271707766587445),(1610,1135037410910306460),(1611,15436415097),(1614,4685914399168258334775),(1618,94907650407133269037899826),(1619,1270046982970499095),(1620,1040449724778659998),(1621,75263712913305982071062686),(1623,13020618931),(1625,12618144956902162472982),(1627,102762052371028396944760900),(1628,76776087713466073731285052),(1629,15385147566257972330546),(1632,12618072894360322195535),(1633,12544200349672429494291),(1635,123710025162926),(1636,155585995964444),(1637,1153058410180911305),(1638,1022575347712839689606684459026),(1640,76472601789873624123146395),(1641,302086991662810618554680377394),(1642,1342130966160039973),(1643,12618117933655130808342),(1644,1139544861244620988),(1645,104576584825608357357985818),(1649,9003002018100078551241),(1652,15504007314),(1653,12215083159),(1654,1148544913002586302),(1655,1121500773102297254),(1656,1878068120326152227),(1657,1896082518835634211),(1658,8671010170415783207082),(1659,123153826144352),(1660,1062978718233223331),(1661,8265105217059244384345),(1662,9445746396616225063068),(1663,71637488735172821102379162),(1664,855786745484386458),(1666,1153051260938977448),(1667,12618036870511105531959),(1669,9445854485756329402528),(1670,127008761045163),(1672,140204444147887),(1673,8117553796212875288733),(1675,139101912670389),(1676,31133049908326391303356434),(1677,138554371817629),(1679,990912328840634522),(1681,1540348734533451870),(1682,3136257265096450080786),(1683,25692219556208013668950034),(1686,9445795938410344022192),(1688,1004406083547381919),(1689,126458870956128),(1690,1058472921193439433),(1691,1062978720179380399),(1692,945879886451073128450752921647),(1694,12544182334724164263965),(1695,12544330956260780974100),(1696,36876702051712625482858546),(1697,37782289566742077260628021),(1698,932356736383549611),(1701,1693419986183954488),(1703,11363640236558076231700),(1704,36573253062157757671997462),(1705,4612172439626495467540),(1708,963886880704323638),(1709,1144045709810909342),(1711,1693419986049638456),(1713,14020088499304699224117),(1714,1071983718196175017),(1715,12544348970109601751060),(1716,1711436584052285500),(1717,1711436583985127484),(1719,15385134050510079713299),(1721,69520023853916902279889046),(1722,1062978719441445059),(1723,140754602672223),(1724,846779546229661850),(1725,102767992835180607967002692),(1726,12618009845614873600022),(1727,1720444882751512638),(1728,1153061708312830135),(1729,12618144953603694714902),(1732,855784546461073431),(1733,12618036870511374032969),(1734,1139534964834582706),(1736,14362566807),(1737,1153061708111863998),(1738,1387139475112747028),(1739,75262569062031781549850772),(1742,1139544861982859484),(1744,1040455772025438319),(1746,119860593516741),(1748,1720444884026613847),(1749,130305551278274),(1750,995399983804268701),(1752,1884281),(1756,9445746397716005167305),(1757,1153060608600146101),(1759,3137883),(1760,936859236700815528),(1761,15385134056557192298533),(1763,112162871140533),(1765,127008761045161),(1766,1139515171880214698),(1767,1153058410180567209),(1768,124808261599429),(1775,1035952722691031239),(1776,139654889168955),(1778,1058467972988494019),(1780,1099007516393103538),(1781,7010605019007691284634),(1783,855787295844245531),(1784,14020088513048594522141),(1785,103366625961301253300936735),(1786,7748727257969705503761091743334431),(1787,837759151493054619),(1789,126457461932231),(1790,6789212563826609037448),(1791,94569275646117),(1792,126457259958374),(1793,75264155689208047080120488),(1794,107214464581781),(1795,11437233557519181594646),(1796,855785096552456355),(1797,8781713157805590405283),(1798,1139540462862295221),(1799,11476992165),(1800,12618117935304666701846),(1802,127008760520743),(1804,819753550150434983),(1805,1711436585125765173),(1806,9187577545776375963797),(1808,604184260228141665530066305188),(1809,98966986522773),(1811,1148520721666203814),(1813,106390158162085375443140688),(1815,11437553315291949621286),(1816,1103481972586381366),(1817,8781690634857973399710),(1818,972891332455989384),(1819,114855996598637757629038689),(1822,140201558532279),(1823,69823804871354847736512678),(1824,1148554810620649687),(1828,140203773247646),(1829,140203773403359),(1830,16712114300),(1833,1153061704890245278),(1835,1153061708111470767),(1838,9445881505703886545070),(1839,616563659809352239834249511062),(1840,302086991847296073690285252658),(1841,1135011022027194517),(1842,1121499123834806441),(1843,1153061707239186583),(1847,37783433354953788840624178),(1849,9039945049691890835657),(1850,70730351788228314702299290),(1851,102266796671027),(1853,16712114228),(1854,139653412798585),(1855,9408915964910835785879),(1856,16040911006),(1857,8376949635118416150647697652203550),(1859,1103512766093451455),(1862,9187491980683735875782),(1864,140204444393673),(1865,97318457401512),(1866,1103504516601798815),(1867,11437553315291882373142),(1868,123159329726664),(1869,9445804952208010731720),(1871,12416589961),(1872,1004422027338637506),(1873,968380583385489559),(1874,109963243364404),(1877,1884328),(1879,14020097521898660520021),(1880,9187519004478375608489),(1881,1148544913472209071),(1882,7896134315035445149847),(1884,128658297127018),(1886,119860459299015),(1887,139654889947259),(1888,986405430141468826),(1890,123709890928812),(1891,100066162565269),(1894,9335124487216131555484),(1897,4686017980310755983416),(1898,1121530462735098057),(1900,1067477920552427668),(1901,633902376736029476273035395222),(1902,1099005316765802659),(1903,73753219748578353382531220),(1905,103915929772194),(1906,121510733455532),(1907,1139541563380678826),(1911,127007486189734),(1912,4021732515179359797276),(1913,16040943774),(1914,614082641722238621718240624804),(1915,945824577910286286124113838110),(1916,14295916630),(1917,9408879925118163730598),(1918,1148554809949610209),(1919,1148557007966085307),(1920,1139532216055341243),(1922,7859263338287885222045),(1924,1153061707843092655),(1926,1071985917353828522),(1927,1153060609204125877),(1928,1121499673456353443),(1931,1121520016971964612),(1932,140204712829109),(1934,1121513418693992617),(1935,1121518367436087494),(1936,136901614297225),(1937,8781708641010212880551),(1938,8670969634171584471212),(1939,1121526613773295805),(1940,8523224525002509721750),(1941,1062978718635778217),(1942,1148548761762881719),(1943,1148544913472413879),(1945,8781690634857973473438),(1946,1878069771338784859),(1950,69823657405502942164009110),(1951,571995401465880107155968999574),(1952,8634080632029593223327),(1953,1040435979809628329),(1955,1153052360450621608),(1957,1153051260939133103),(1958,8523418197381021769911),(1959,8781690634858913095846),(1960,9408879927317589729454),(1961,631419243434582421274960904354),(1965,7010587004609718722710),(1966,1071983719337238694),(1967,1148547113099706558),(1968,12618117935304666701894),(1969,102766738411480520912969796),(1971,8634067138824910708890),(1972,140754468380845),(1973,9298194960917522522197),(1975,842270998262964375),(1977,1121513418693976233),(1979,14020534418892412371052),(1980,123159665344601),(1981,9372063005311704694879),(1982,139654890078331),(1985,113262516986039),(1987,1697985710902722622),(1988,7859159753297432559780),(1990,999917329072120009),(1992,11585118262331840045082),(1998,1062978719843868847),(2001,68311909709049317496742046),(2002,6678514083336373452936),(2003,138552223965370),(2004,139653681725563),(2006,136351657132089),(2007,11585118260682169860122),(2010,113811936993429),(2013,113812272791734),(2014,8191322758108935536795),(2017,67103500542408131735937186),(2018,8707921659766834151599),(2019,8117553787416043864223),(2020,9002929945110730014868),(2023,9298167937122211668057),(2027,9002857885317668831380),(2030,9003006503005659103389),(2031,13020602547),(2032,123709890977964),(2033,113262516879511),(2034,1720513604644356190),(2035,628944270198040403976721449134),(2037,8707921672961711890605),(2038,8707723493685574607012),(2039,208922913775708),(2040,8191340772507579359426),(2041,71939794188729103620260015),(2045,122608030015637),(2046,9371999958214516793416),(2053,106663500767381),(2054,65289927305006456960729237),(2055,70729097265500169176367258),(2057,16980385973),(2058,64382236699012567529791657),(2061,986394981894971547),(2064,1062978719843958959),(2066,614092010675975200960264028308),(2068,2474696636306207506014455627997239),(2069,6937153597319948578877451872649270),(2070,9187406393047214530718),(2072,9002857885317668872356),(2074,9298167936026860560442),(2075,106663500800151),(2076,126452360929387),(2077,14094366441079263150174),(2078,102266662002749),(2081,15384998937023834923076),(2083,102762089264516544363667485),(2085,569511057762752311693304676501),(2086,8523251547150365376687),(2088,36876037950912123319640114),(2090,15704498285),(2091,1058450378587398298),(2093,8338770589565932830883),(2094,1040445327000658083),(2095,1040455773703495846),(2098,71335294344902343807885467),(2099,140204444180655),(2100,73752666341773435538538676),(2106,138554169589859),(2107,14094366384454078619742),(2111,1099002567986733237),(2112,122610245099694),(2113,1099005316765769891),(2115,1099002567986700469),(2116,140204444647608),(2117,71939757236705157638144159),(2118,139650191056955),(2122,140204444541150),(2125,1153061707843035311),(2126,67405768890801585246396594),(2128,14020088513049064284205),(2130,8117553791814291906722),(2134,4827755765672994872631162500858019),(2136,93695551328666912121233430),(2137,999919528095088794),(2138,986405430275440794),(2139,71637525696215513090637978),(2141,11585118262331840045098),(2142,1884259),(2146,9445746397715938058441),(2151,8670956115124821647541),(2152,1139540462862434485),(2156,9335043411426850447556),(2157,1058448728917385385),(2160,1071985918628880557),(2161,117279824591132077937041436),(2163,1711437685778554957),(2164,1711496509650640981),(2166,1008908583192756275),(2167,963872586918969395),(2168,9445872506202152861883),(2169,14020534371062515408955),(2170,73752002110347100885827732),(2171,73753109063631204567433364),(2173,7010609527555859275949),(2174,1855533629850689589),(2175,15237492543925791449141),(2176,206720400826456),(2177,1103512766093058211),(2179,1035951067718533209),(2181,69823804956933137469309123),(2182,9335110967619613073595),(2183,986394983572717723),(2184,126456052408487),(2185,1008905280698392628),(2186,123159530381401),(2187,70730278001253668527440021),(2190,115461086585174478713471070),(2191,1711496516295360637),(2193,1153061708312797359),(2197,1153061708313116735),(2200,616563659809334222686961025174),(2211,841866934382196247512440520758),(2215,11364149211485891346468),(2218,9408663734191960432790),(2219,74960116241694540401262756),(2221,107214598815895),(2222,75264303276668684913254568),(2223,846789374066439049239671152695),(2226,9002826357371229806740),(2228,604173378862733952191225413783),(2231,1035932929870848162),(2242,1638503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457642 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5d66748dd102e9 0x18ac74083490f7d 0x7c0ba86290062 0x3b9422c834f0063) (w 0x5d600a819b0432 0xc677284590061 0x3a841a7ce810c59 0xdd62fd85210f7e)) (q (w 0x1cc43f1824b1159 0x13c61b80f9110e 0x3164625849b0af6 0x1bc45948e7706ea) (w 0x19c40188c1f057a 0x2404115845902ea 0x8640e28ee50082 0x540cd82170f06))) (q (q (w 0x63c38782651206 0x106c0b38783046e 0x13c437c80050082 0x2cc27e801509f6) (w 0x2d9c6744031830e 0x12bc01841678de2 0x25220bad0390063 0x15ca0c7c9411642)) (q (w 0x124c24b8f6706ca 0x27b2125c4591dca 0x15b45e242658222 0x2cbc4d642bd8e9e) (w 0xfce2988b1086eb 0x156403081dd1071 0x38ca030c0e3176e 0x352a233c02d0d5e)))) (q (q (q (w 0x128626484451546 0x1046bc87d91fcd 0x11142648a58898f 0x132454f8d4a8ae7) (w 0x30b447645d7888a 0x25c4a0460b9bc2 0x21b4409800c8c4b 0x40d487988f28d4f)) (q (w 0x1b0e7b5891c8d77 0x1cca363c58b11e9 0x1ad44a346d990e2 0x1ad63be876f0eda) (w 0xa76449829d1189 0x1b6e72b8329123d 0x22a373cb1d2055 0x317c72e4045808a))) (q (q (w 0x1cc654183348e1b 0x1cee47b844711e5 0x225a39fc97d11ed 0x2223b0c89b0a6e) (w 0x1c05d4089800e 0x22e004808a800f 0x2fa05dc0090175 0xbc00640098012)) (q (w 0xfe01f800c805f 0x32025c04b0019 0x2c400640838106 0x296052800c8163) (w 0x2972006c0ab0019 0x259465740ab88b6 0x1da60878a4e817f 0x263a3c0c6ad1655))))) (q (q (q (q (w 0x118c40e47838472 0x10e25780428f1b 0x174a3cbc461159d 0x266c7e14235846a) (w 0x1e7e231900c8ba7 0x5da3d0c0b11799 0x89c41841778406 0x1ec67ef91688407)) (q (w 0x1e2a12cc00b04b1 0x32bc4c6478b84e6 0x1f263508ff28f87 0x1aea255c45f0955) (w 0x30b407c46bb8e5e 0x73e15181ce81f3 0x1bd207bcc8701ed 0x13cc2cc42a38156))) (q (q (w 0x17ec2fe900a8b33 0x18b421f84168f97 0x9945378b9b0bf6 0x2204143859b128e) (w 0x1f465ad86a3148e 0x1dba3e9ce411381 0x1b6c72b87f3928e 0x239a3fcc7790db7)) (q (w 0x1047d448018c62 0x162407785c4902b 0x12dc6d0875881df 0xfa45ba481d8af6) (w 0x219452185490942 0x15c40c43e99a96 0x2fc14a40578a96 0x19f454b44a182e6)))) (q (q (q (w 0x18ec47388dd0f0a 0x14cc46f454b8c62 0x22ac2a588eb152a 0x21c447687f90e92) (w 0x152c47545338082 0x19f463685530c6a 0x23bc3bc85328a97 0x10443845338a96)) (q (w 0x159a2a5c8ed0c16 0x152c2998567902a 0x152e10f8e608a67 0x1450b822b00c9) (w 0x215c6dd406589e2 0x1e8c6c54635857a 0x1dec6e747498afa 0x1fe604189708f47))) (q (q (w 0xe0c22f85910971 0x201605f8804902b 0x61240cc45f038d 0x434044481f8b6a) (w 0x24615680909063 0x256a353c5f90d4d 0x5411b4839883e 0x3ac4402823b0462)) (q (w 0x210e26b8874900b 0x2116313836d1ec1 0x34fc2388cc31a4d 0x11be307846e90af) (w 0xe0c37586e90b31 0x1bac54d8e728b33 0x183e3748a710706 0x1ba450685431461)))))) (q (q (q (q (q (w 0x38fc146486d8d36 0x226e1fd83669107 0x228e81b81070175 0x228e4518107000d) (w 0x1dc2454c4370d9d 0x163c6fa4771928e 0x1bbc4b384629157 0x2172467c4bd116b)) (q (w 0x106401642298452 0x425452386cf0652 0x21763bd909b0d46 0x2f546b283a10da5) (w 0x4340168e810402 0x3bbc05f8bcb1e52 0x116473a40bf82e6 0x3a045d448d9832a))) (q (q (w 0x238e0b9862c91bf 0x20c14585fb0c5d 0x14dc549462f960e 0x108c20e852091d7) (w 0x2e9c4a3876a91df 0x84a48fc77f1213 0x16a63bd85a90832 0x24e610f8a4d1845)) (q (w 0x36e249ec53d1805 0x2c2c55d49579d8a 0x156534805492bf 0x6c21e83fb19f9) (w 0x1c36246870c92c7 0x37424b2c77b20ce 0xdec56d496787f6 0x17c43238e6e92f3)))) (q (q (q (w 0x20a4c1c531089a 0x3dbc5e3498d8bf6 0x70482e8f83005a 0x2dbc69b80ab19f2) (w 0x263e2fc86f90472 0x1fca4cfce7b1231 0x26f63be89b19e12 0x27063be90670fe5)) (q (w 0x241c4de86331255 0x231a4e2c4f509fe 0x35dc37346398c72 0x89c413c855104e) (w 0x236c3aa81ff0c72 0x209a31cc5ef0c2e 0x2c2c44748278c2e 0x209c46d8e77044e))) (q (q (w 0x1d540ff84c30c72 0xab414f46398bde 0x8c40954827852e 0x39ec4468e2119de) (w 0x4ac87f90fc8257 0x1445288970ec2 0x4ac5ea87f28257 0x130c3be8041104e)) (q (w 0x1d5427a84fb03fe 0x236c4e284ff002a 0x29540e7412b800a 0x60c27a84fb0efa) (w 0x1ad420d86390256 0x1df427a84fb09fe 0x4ae30b89c50bde 0x3ae409589bd11f5))))) (q (q (q (q (w 0x4ae35a84ff137a 0x73e11c89fb1db5 0x4aa31cc04b15fd 0x251c12b412b9382) (w 0x4ac3be8323064a 0x1b0c6dd88b884af 0x1247b18c930a56 0x1b9a024c91d1432)) (q (w 0x2c9c4118a990af6 0xd6c1138cd30092 0x247446886c30e5a 0x7fc020890d126e) (w 0x461400288db0eaa 0x13ec27f82570efa 0x2732024c4c309ea 0xca401689470efa))) (q (q (w 0x1260958049064e 0x12449584ff1719 0x7fc0ae404989ea 0x12920aec30f0eaa) (w 0x95c27d84ff0082 0x12968448297000a 0x38c41ad85e90cb1 0x232446388cd11a6)) (q (w 0x1d540ff80410e0a 0xa640ae435b8836 0x39dc2528e7b06b6 0x13fc27d84f50986) (w 0x3bf420d82570256 0x29cc016415d8092 0x5741938329128e 0x19c024812b0efa)))) (q (q (q (w 0x8240e740498092 0x301c2d089470b3e 0x1df4190871d0eda 0x4ae3be876c80cf) (w 0x1daa0aec0491231 0x1df40ae81cf9d0e 0x73c3b6412b8256 0x1dac8918946839f)) (q (w 0x236c110899e84af 0x242473b804900ce 0x3f1482a40678efa 0x143c39c83b70ce2) (w 0x21e447988f70a6e 0x1d540ff87bb105a 0x10443888db05da 0x1dac2bd8947217a))) (q (q (w 0x39ec7208e4d0eda 0x4ac033815d0df2 0x2462033c77d1212 0x19c024812b8df6) (w 0xd6e1078fe280cf 0x39dc81e852b16f1 0x40c19483250bba 0xb420d8b2720aa)) (q (w 0x1243be86a91532 0x1df43b78067041e 0x57437c81ff1c9a 0x19c72587550fa6) (w 0x12409580670d46 0x19e07082e08093 0x3b1c8ad83670931 0x3814711879e8257))))))) (q (q (q (q (q (q (w 0x5460b6815082bb 0x317a107c9471cb9 0xca63b5876d0646 0x1b4a252c5312141) (w 0x80a2cfcd0d1d26 0x35d488745a1852e 0xf2433f85570a4e 0x1d7488e830f219e)) (q (w 0x196622c903b186e 0x42c235ac3652309 0x224c14e85d500ee 0x371c00f8f11036a) (w 0xb7a2eac23304e6 0x371c2ea80af098e 0x9cc22c80410d6a 0x457c47844c78466))) (q (q (w 0x32c26184fd11f2 0x1bec031855b092e 0x175622c80411206 0x1ad61b884d518a5) (w 0xa740af81e50331 0x16841018e971f12 0x614263815511b6 0xd8400f84971fbe)) (q (w 0x1ad4478836509fa 0x10448186fb00ee 0x17543f7827308b2 0x1e1c8624203904a) (w 0x9fc3ab861e898f 0x1b84372845102c6 0xdc426a836f1776 0x163c47c84c711e2)))) (q (q (q (w 0x1dc2bd85830b1a 0x10448181690406 0x211c41287ef11f6 0x23ec35a88f08407) (w 0xb9c09a8a9084ff 0x19644428a430e6e 0x1c6c13f83611fbe 0x156447c89010b06)) (q (w 0x80c295848f0a9e 0x10448186fb02d2 0x80e412827311f6 0x224c14e81610945) (w 0x314c58e8f7304e6 0x23e42c1827f09a2 0x1fbc41282031e2e 0x104481816911f6))) (q (q (w 0x240438d86588407 0x14020890302d2 0x299c06a88fc84ff 0x1c5c59c84ab06da) (w 0x1e2c46d82330dea 0x3dcc14e889302c2 0x1fbc423820311ea 0x1164139827f110e)) (q (w 0x13f447d80411206 0x231206ac6fb02d2 0x5a427e80d5147a 0x116437c86f481ab) (w 0x160c4b54161832a 0x170406342038afa 0x1bb4379849284ff 0xdc605a89b886df))))) (q (q (q (q (w 0x148c293841f0059 0x1321b8c3711af2 0x422c016405d80ba 0xeac34d8aad2102) (w 0x456a251c45f0bf2 0x118474684bd0b3a 0x3f1c5b1446189ea 0x1e0c2938d1f005a)) (q (w 0x2dbc409873d221e 0x8e46f486f908b2 0x17f40c244ab8df2 0x28145a844c78bf6) (w 0x163644d849889ab 0x1be457989670931 0x16022cec45709e2 0x1bc42fe85fb030a))) (q (q (w 0x304482188228b03 0x175645e8f428b43 0xac01385b317dd 0x1d4038896e8c3f) (w 0x258c34f836a80eb 0x4c29283b50682 0xdae21f878709fe 0x23da292cf8305b9)) (q (w 0x307c29246598b16 0x19b421083d28d87 0x26943ec44218cd2 0x1b9611982510382) (w 0x1b0a382c56119f9 0x2ac0e0842104d2 0x1b0e5b782391856 0x1c12396c68d17d5)))) (q (q (q (w 0x43c0954705887a 0x13c437c8f1f097a 0xbb4079412b88ae 0x71a079c8db0c16) (w 0x26a437a473d88ae 0xec61b683b08ec3 0x31c3c1831f0059 0xd2c1da85c1086e)) (q (w 0x1b1c47b434b8472 0x3afc0ca860a8d8f 0x1b1e36387588efb 0x196647a86591a45) (w 0x443c293910d06e1 0x38400f478b9336 0x180421041e983d2 0x165c56c44218016))) (q (q (w 0x1323e9c54f016a 0x39407080a907a2 0x26cc3a740a99336 0x3c0415e47f38e96) (w 0x8b43dc42bd8fe6 0x1bfc31a47f38bda 0x1efc2d985208c6b 0x28240878308904f)) (q (w 0x2bd4293430996a2 0xb8a2e9c99b0ba6 0x381424c4847a21e 0x27ba438c36110ab) (w 0x3b9484e8d0119d6 0x7400c8576911b 0x20162fc88048aef 0x23d2447c8991689)))))) (q (q (q (q (q (w 0x13fc27a88f1155e 0x1c6414b8ae09137 0x52c47987871136 0x1cbc11082450576) (w 0x1f845218a1905da 0x84051414b8eaa 0x327485d803b19aa 0x6b485d43118622)) (q (w 0xbc0518021062a 0x15ec18888c51026 0x1f340fa80990a46 0x18343d787950fb6) (w 0x1be43fb8221028a 0xfac2a382bb141e 0x52c22c81f70c82 0xbb439b852b1aea))) (q (q (w 0x290c70d86710e42 0x37dc0e18f0c805f 0x209c76087bf084e 0x1f247f8801b003a) (w 0x125c27e836718b2 0x93c027849b15e6 0xaec22c8d75005e 0x52c37c87e10442)) (q (w 0xbb439b852b0ce2 0x290c70d90550e42 0xbb415d8a0f11ee 0x52a017c8f91486) (w 0x992017c02f0d3e 0xbc481414b8782 0x223a0e1c041035b 0x70c521872f0092)))) (q (q (q (w 0x24fc6b58924849f 0xbc52182ed049e 0x3004140402f8386 0x68c3358f0d083e) (w 0x1db418781112176 0x1dec7488a990d3a 0xbb439b852b0092 0x1fdc01786710e42)) (q (w 0x6b45218e1b20aa 0xaec50788f8835b 0xb220e1ca4305da 0x20f439b409b8136) (w 0xbb439781c3126a 0x70e0208a430e42 0x143422a81271f5d 0x31fc322809a849f))) (q (q (w 0x399c25c409b8fee 0x9962cd84ed145e 0x276c21c81011c91 0x28bc18781170bba) (w 0x23d4163859b09da 0x1cfc47b844d0a1a 0x1043fb872f0442 0x1cdc29581c30efe)) (q (w 0x406521872105da 0x1a8c47e8cbb11f5 0x191447e41178d3a 0x19c418790bb1f3a) (w 0x19dc04d42c78bca 0x1db204dc7210bee 0x45c4158947058e 0x1dfc5218e1b0202))))) (q (q (q (q (w 0x88439087f70386 0xb1c89582c4858f 0x26c47e86690346 0x23dc41585e5022e) (w 0x1dfc02087f70442 0x386c1f586710386 0x290c39082ed0e6e 0x335485d409b8202)) (q (w 0x8841278dc28203 0xbb439b8e1b0fee 0x23fa08bca430e42 0xbb45be81ad054e) (w 0x40dc26041c38fc2 0x14f408b87aa849f 0x1c84176873707d6 0x70c5218e1b03ae))) (q (q (w 0x8407a8100822f 0x2bdc0fa803b0146 0x1e543e687f70442 0x1cdc1f587af0fb6) (w 0x386c0eb872105da 0x1434010c1c31486 0x28e0d688fe8077 0x42ec7c881270075)) (q (w 0xbb439b81c30fee 0x105201dca430e42 0xc5408b80210002 0x18343e6882b0076) (w 0x75c3fb82210f2a 0xbb439b83eb0386 0x65218e1b0e42 0x1f8400082a7019d)))) (q (q (q (w 0x290c39082ed0e6e 0x604d89030146 0x26a2010c4f31029 0x445c24b403b87a2) (w 0x7c76288668137 0x33e0dc82e28147 0x2ed2080c5f91a69 0x7f410d411783be)) (q (w 0x49e33486d10a86 0x70e2fc869b0cfa 0xdba0ebc3610925 0x1d720faccaf06c2) (w 0x3400f41fd8e46 0x2e9c354820e858b 0x3012107c77f123e 0xb1e3ae875f0dbe))) (q (q (w 0x42164c6a3039d 0x152464740118f4a 0xa8e37c82a285db 0x2fc2188cc5f2129) (w 0x22b21b7c57d09a2 0x23e447a836f095e 0x57c313836d0092 0x1ab41d586290622)) (q (w 0x17e453f88c50bf2 0xc4602088f70d5a 0xdbe3bd81cf2111 0x13c0348b9301e5) (w 0x1bac743810b009a 0x1bec73d86f70dda 0x1cec19a40698df2 0x19c47bb88791036)))))))) (q (q (q (q (q (q (q (w 0x1ac00d84410d9e 0x303c74d406b809a 0x1c2403580a5188e 0x226448080690976) (w 0x1be43be8e7b0dda 0x17e40e386fb0456 0x1bac75183e10d36 0x227c2bc40698dee)) (q (w 0x128c80d832d12ea 0xf8403481950b4e 0x1a6c506816d1d46 0x1bdc37583110bf2) (w 0xeac016884f0df2 0x2312034c3890716 0x24040d687ed1c5e 0x162c475406b91b6))) (q (q (w 0x232446680590996 0x1cfc58d40a59196 0x29447a88f311ee 0x57c03581611202) (w 0xdb41158069141a 0x39ec37689030bf2 0xc4437c884f0df6 0x2ca2034cb730dee)) (q (w 0x1ae01380290a4a 0x2c405383c7003d 0x9aa052c1c10372 0xaac5108e3f0f96) (w 0x3ce11881731e86 0x1d7449382751999 0x335c03c8a130ae6 0x80452340798ffe)))) (q (q (q (w 0x139462f4161957e 0x1dac7ce8c5e835b 0x22d44bb41c78eda 0x3a0479942018706) (w 0x132469e8ef084eb 0xfae45184bc87c3 0x10562fd85fd1d45 0x216a213c9a120fd)) (q (w 0x254222ac66f083e 0x128e3b682e50216 0x132614888310519 0x132e67c83f10841) (w 0x1cca272c63b1225 0xd9420044ed8d76 0x14f634b89408a1b 0x15ce47c820311e9))) (q (q (w 0xac452940d581aa 0x143c61880868af3 0x20b443c88870a22 0x177664088b2810f) (w 0x13446be8825010d 0xdc2043c44d00ee 0x10449d437188b2 0x25144978f7b0afa)) (q (w 0xf144d58e628bef 0x7143df849b1a62 0x2c01384591dca 0x415c054801e8c1b) (w 0x2d416f8d010792 0x1a5e09d86f48c8b 0x44405a82e50f42 0x11644d4802901da))))) (q (q (q (q (w 0xf5437e8c1e8d77 0x304c35d87010052 0x3b4088909d0f7e 0x3b622c89a90052) (w 0x43c84e86450f7d 0x3b44d484590222 0x1aee2b9875c8c8b 0x1c6c39b88731426)) (q (w 0x14ac481832f1202 0x1ac17387d3061e 0x26a468080ed0372 0x2b642ac90b30082) (w 0x1b4237bc0b50c8a 0x116429486f50cbe 0x6e403581e50f5a 0x10437b878901da))) (q (q (w 0x15643e989a92166 0x197e05a864515b2 0x1ba4334868d15d1 0x1ac17387ad0cbe) (w 0x156468081b9061e 0x191456c90b30a56 0x2d402089a901da 0x440453d892e81db)) (q (w 0x1e6c509885311f2 0x1ccc43c88730fde 0x3df4430890120aa 0x44456c84650a56) (w 0x1f4c38080b5061e 0x3b437c80410dfa 0x2d2c054830c8c8b 0x2d40138d0105be)))) (q (q (q (w 0xc7c25c86448153 0x121422c84650922 0x1da4054811115b2 0x2c37687010dfa) (w 0x1cca054c0b501da 0x1196480830da0aa 0x126c30680191c09 0x134c29581d6890b)) (q (w 0x290c383830d0986 0x191644388850f36 0x23e232fc6f117c5 0x1c1c4328a430f52) (w 0x1a34456865f09a6 0x3df47f2903b11fa 0x3df432289031f5a 0x15cc48088ff1f5a))) (q (q (w 0x2a407680e908b2 0x1c1a074c0410fa6 0xc3443c879b10c2 0x44456c852b1202) (w 0x3eb447f80e91696 0x3b400580b5004e 0x3a60208f7d0fa6 0x3a411c831f1695)) (q (w 0x3b400580b5004e 0x3fac0f68d3081d3 0x17fc3df8ee50372 0x3b422c8aed07a2) (w 0x2194521846489a7 0x286c26188ff2202 0x9c84080411efa 0x1244295835116de)))))) (q (q (q (q (q (w 0x3a48408ad90a52 0x3b405a802708b2 0x3c7a074c4d30152 0x191622c90810922) (w 0x240c81d80b31589 0x21cc50985730082 0x2ce0208f7d061a 0xc3c613872d02c9)) (q (w 0x2cc27e81230226 0x240482a830d10e6 0x156c1a88b6f0116 0x2b6429484910a56) (w 0x2a4076800b08b2 0x1044818f7d0fa6 0x2d426980e90c8a 0x208424240b3804e))) (q (q (w 0x3b401484590a2e 0x28aa242c4d30152 0xc47f2817d82fa 0xd4c43983931426) (w 0x1efc2958483061a 0x116427e8901090a 0x15ec4818f7d0052 0x10407486451e82)) (q (w 0x2cc0888b4b0de2 0x2c26980b5004e 0x5d40be448581da 0x3df447e903b1fca) (w 0x11920bac0411206 0x124a0becf7d0a56 0x2214521817d0ba6 0x2d2c378848502ea)))) (q (q (q (w 0x2cc2bd81111e82 0x9c22c804101d2 0x2a4076800b016a 0x1a244bd40b389a6) (w 0x174c1e2860d1356 0x2cc2ac87bf15b2 0x3b400580b508b2 0x1bd2059c4d30152)) (q (w 0x2d2c088852906a2 0x2a426980b30466 0x9c05a80ed0016 0x34402840a988b2) (w 0x2ce7d2889480a3 0x4362074cdc71af1 0x43c56940ed86ca 0x34b4229844082eb))) (q (q (w 0x17ec885417d9a0a 0x16cc2d5802c86a3 0x11967f690fa88a7 0x8de11b8f1d0029) (w 0xac37a8e1908d9 0x25ec0f78bb688db 0x12460c28496890b 0x134e11882ab2029)) (q (w 0x16ae1908c1514f9 0x2aa12dc01d04b5 0x13bc4bc447f88fe 0x183665782948ba7) (w 0x1b9a32fcd310b6d 0x20343d346f789a2 0x8cc0e082a28e13 0x46420c8f468e5b))))) (q (q (q (q (w 0x132208cc77b05a6 0x25844b8423b8476 0x69c0d281288993 0x69634387508253) (w 0x9721acc35913c5 0x29c45a88a090d4a 0xac01385b284bb 0x1da62dc89a88e7f)) (q (w 0x199a3cac14b1b25 0x2dc23d2c76d1072 0x42c72f47958f2a 0x3444729810f0f53) (w 0x264c2ba47af8642 0x1be422b84f11802 0x15bc84182368f7f 0x132457942378df2))) (q (q (w 0x3bc439b44c99802 0x9c18f87a88adf 0xdfc3c680830b6e 0x115c08087c31026) (w 0x13f437c82391856 0x1a8c0b08f468f1b 0x6740f1819e8f53 0x78e1c08210833b)) (q (w 0x84637486ef092d 0x2edc2ac81b70841 0x33444b947c98ad6 0x15ac5db85591356) (w 0xe0c2d388908f9b 0xec1b845a796a2 0x15643cc80af1a26 0x271a01dc6fd08b2)))) (q (q (q (w 0x2194431842f130e 0xc94354845286e3 0x262a217c76f0ed6 0x228a02dc05300b6) (w 0xc945a5445381ae 0x1dec52347d3804e 0x16bc25888de8fb7 0x1c443ed82d3091a)) (q (w 0x12c63bd86a3039e 0x1a8c84a873f0231 0x81424541198092 0x189c1c0837d10b6) (w 0x1042fc86ad0c52 0x8601081688703 0x27620387b30139 0xb2203c3190f4d))) (q (q (w 0x443c3358783079e 0x61a245cc0f0372 0x14422d7c169100a 0x206c29c8473018a) (w 0x3164428829110e 0xca402c0b105bd 0x221c58a847306ae 0xce41188251432)) (q (w 0x2e5a239c0051201 0x48a406c21f088e 0x73c5cc481581b6 0xe02413c77b0d46) (w 0x15cc59a43118622 0xe0612288f90a82 0x13dc462808711e9 0x11ac3be8541142e))))))) (q (q (q (q (q (q (w 0x240c47b857f0e5e 0x22b2043c8ad11f2 0x11ac04381690086 0x30c46ac9146810f) (w 0x221412285410ae6 0x21e440d846b005e 0x23e404389031ac6 0x20c661b890289ef)) (q (w 0x5a401885f91031 0x13dc418857f11ee 0x1df446d802f110a 0x23e4481872f08d6) (w 0x1cc487444f7810e 0x21c47c85410202 0x13dc0ca88f7088e 0x152c462473188d6))) (q (q (w 0x23ec2f384470a82 0x21c397846b0efa 0x11ac27b819511ee 0x21a27bc73111f2) (w 0x202a043c4f70702 0x289c43c805319e6 0x415418685f1115a 0xcc0a1836d16e6)) (q (w 0x1314222819511ee 0x150402188f501f2 0x240c397846b0efa 0xe5c47c85730c2e) (w 0x1a3482a83f28067 0x20645388b7311ee 0x11ac0198e030706 0xce04388f91206)))) (q (q (q (w 0xcc47d80871521 0x206c5ca88f08067 0x40f2029c541110e 0x1cdc0b481950086) (w 0x21e397846b0efa 0x290c043805311ed 0x10b2029c541110a 0x1cdc07581d9124e)) (q (w 0x21e428885c516ea 0x286440d8803106e 0x23c426c8b95102e 0x1df42a084470afe) (w 0x14c481872f08d6 0x22b414c80f681f3 0x5a44628043207a 0x1fd443c87e311b6))) (q (q (w 0x25fc2a0808710e6 0x1cbc3be80530eba 0x3e447b8195151a 0x23e4481846b0066) (w 0x2a842d788f68067 0x14e37d846b088e 0x19042bf85e71d05 0x213c2d78b2711ee)) (q (w 0x240c5508bfb0f72 0x39ec11086fb0efa 0x358c442887300a6 0x1504235872f005e) (w 0x14e73d803311f2 0x144407a840f0635 0xcd2043c9270a1e 0x21c3ac40f5902e))))) (q (q (q (q (w 0x21e50988030eba 0x23dc223857f01ea 0x39ec02988db032a 0x1cbc235877d0a82) (w 0xcc13988f91206 0x205c223833480a7 0x3d647c854108d6 0xab4135804f0f79)) (q (w 0xb9c07a88ad01ef 0x8e440b88730e6e 0x1df42a088db010e 0xcc139872f08d6) (w 0x240c2bf844700a6 0x8c407b40f591f2 0x21cc39b845d05ce 0x11ac3be8541102e))) (q (q (w 0x14c01988f90e5e 0x3a0c2f9878e80a7 0x25b43dc8647067e 0x1444207809f0586) (w 0x1d644938bfb0a1e 0x14c50988030eba 0x111c2bf80f50576 0x11ac3be85410a12)) (q (w 0x14e47c89030e5e 0x10c46d85af1541 0x14c47b8169032a 0x1c72019c03308d6) (w 0x2762021c77b0f5e 0x1dec0198d11091a 0x3de414f40538066 0x11ac3978719052e)))) (q (q (q (w 0x1dec38a80530082 0x29da04fc0330086 0x23da07ac76f1d2a 0x1c4a07bc0411ad2) (w 0x14e019805301ea 0x3da07ad0bd0f75 0x40f411080f510f2 0x236c38986fb1cf6)) (q (w 0x23e42a080530642 0x10447b871f088e 0x10c14f40538066 0x11ac26180410e5e) (w 0xab404f82970066 0x14e019877b00a6 0x1a8c0e787a30f51 0x10ac02980330ef6))) (q (q (w 0x15cc43e883b0b86 0x23e42a0846b1ef2 0x1ccc338885c813f 0x27c02088f70e3e) (w 0x14c01988f90a82 0x118c31784c0813f 0x27a07ac2930716 0x3de01980531e5e)) (q (w 0x3dc07ccc4d18bd 0x14e0298033013e 0x2cd204fc4b10065 0x15cc02988f90a82) (w 0x50e257809f01ef 0xcc2358501104d 0x12a42ee41d9813e 0xd542158dc106da)))))) (q (q (q (q (q (w 0x209441d84710b86 0x38dc43c887d1036 0x1c7c22388f90a82 0x3de42b9804111ee) (w 0x2dc0a1846b013e 0x14c019831120aa 0x16b4457409f83b2 0x1dec4b28a371cee)) (q (w 0x23e42a08e7b1172 0x10447b871f088e 0x3dc04f80530066 0x23e42a08e608287) (w 0x10447b871f088e 0xedc43f41d98066 0x40f4338866f0e72 0xca40e3876d040e))) (q (q (w 0x2a6434e857b18be 0x23dc38f85e5164e 0x2e4a149c77b0082 0x2e9c386429992ca) (w 0xa4c14c81d8853f 0x23dc22388f90a82 0x27c02980330082 0x257c07bc14301ee)) (q (w 0x3d1a0a1c09f0066 0x10bc1408951086e 0x23ea0ecc77b174e 0x231447e886f0bde) (w 0x1614140429391ea 0x2a6434e877b1102 0x23dc22388db0526 0x3de404f80530082)))) (q (q (q (w 0x50c51b857308d6 0x3dc37d80330ef6 0x2c61f83ae80a7 0x341434e81c507fa) (w 0xbdc3b684a30876 0x76460981111b8e 0x14c119842f174e 0x2c2c0a18a370026)) (q (w 0x1bec04f80330ef6 0xedc67c403381ee 0x27e37d8ed480a7 0x3de3c38be106d5) (w 0x1bc3e7811b0125 0xd740a489950022 0x1fb423b914f00e6 0xbcc40b87df0f82))) (q (q (w 0x24e43dc882b05e2 0x231410f85e700b2 0x16f41b5818311f6 0x111c1cb877d1206) (w 0x1cbc235809f0a6e 0x1c6414b8ed51cf6 0x82c02480f709fe 0x4647b80330f0e)) (q (w 0x3172037c46b032a 0xa41268c191d3e 0xf946854093887e 0x16ec6098105183e) (w 0x1bec37681950092 0x1e1c38c80931996 0x40c573409389fe 0x9342bb80d301be))))) (q (q (q (q (w 0x1bec04985d90bc2 0x10fc3c38ccb0dda 0x1cbc037819509fe 0x42037c03308d6) (w 0x4623580330042 0x860b48069030d 0xdac15780110cb2 0x1c6473d802f1046)) (q (w 0x1bc46d87871996 0x13fc024890308d6 0x2c6c46240118066 0xbe456853711ea) (w 0x1c4a037c9f90065 0x23dc0c382b30f0e 0x124481806f005e 0x105a037c46b0066))) (q (q (w 0x1d1c7f085cd1bca 0x1a6c5b982b30a86 0x23dc0b485f90e26 0x1e1c38884f5005e) (w 0xcc024890300de 0x2da2017c01108d6 0x1e1c6e7806f8022 0x39ea017c02f0066)) (q (w 0x2e7a049c02f00b2 0xbc82a80690022 0x138400888f080d3 0xcc0248903144e) (w 0x11ac017802111ee 0x86037809300d2 0x8401987870069 0x8647980118022)))) (q (q (q (w 0x307c210402f8d3e 0x3b92019c1c117ba 0x12ac6158af90916 0x116437c87e51de6) (w 0x314a01ac2390152 0x1fb44118e070c3a 0x439c871406980ee 0x1ecc0348a430a8e)) (q (w 0x1a54493875917fa 0x134446282030e36 0x341c228816280d3 0x20940398e07163a) (w 0x414403488870fde 0x80c38d84d100ee 0x2a0414b88c5043e 0x3a4447d890311f2))) (q (q (w 0xbc00888f3173e 0x1be5438a9080d3 0x23ec27e86f900d2 0x1a600888f3173e) (w 0x14ac41e809b001d 0x1be4037407388ae 0x1be00888f309fa 0x15ec47b888d147d)) (q (w 0x2545ef81f3061e 0x240c4398a431426 0x91447e830d08ae 0x240c38d801111e6) (w 0x26fa049c8c5043e 0x26e1fd857501b2 0x9fc24b8499111a 0x12ea04fc4570df2))))))))) (q (q (q (q (q (q (q (q (w 0x211c6bc865f206e 0x6fc39b82e701ef 0xcbc04a802d1486 0x1f9404f830f028e) (w 0x90c03289a90126 0x1c6c37c88f90566 0x3a4454082971206 0x231410f84570e5e)) (q (w 0x4447984fd00de 0x303c7954093848a 0x1e7c02f90810732 0x3c24b8a3f0fca) (w 0x24c295883d00e6 0x1bc755824300ca 0x240c03488f508ae 0x1be45cf84fd1d22))) (q (q (w 0x1cbc47c88f311f6 0x3e01782450022 0xe841d3879f0931 0x3b8c793819b0da6) (w 0x3bcc10b81bf01ee 0x45bc0a3832f005a 0x26a454387e5013e 0x26c24c40698486)) (q (w 0x3ba037c27f092e 0x21ac41d88631426 0xee429a850e80e7 0x26e3cd80968127) (w 0xbc239409f90f2 0x118c04184bc805f 0x13cc1c18b050f2e 0x3de1c18b3c81df)))) (q (q (q (w 0x291c47184231c79 0x1daa082cb5b0d46 0x46e33e869d0f4a 0x50e7a08deb0529) (w 0x1ba433582cb0e99 0x19f44e7811b083e 0xc8c01686a9053e 0x3c0477f411b864a)) (q (w 0x5a636a89ce82c7 0x290c41484dd0db1 0x26ea0c1c6e10bca 0x1d0c6ba41878462) (w 0x1e5201dc5590076 0x18ec46341958bf2 0x58e0b18ad68337 0x156401d89a90f15))) (q (q (w 0x316a01dc6fd057a 0x26a488782e51a3e 0x12420ecc0a91aea 0x7a0f9c0ab0e02) (w 0x124c24b836500be 0x43c55e42038156 0x93634d86d28417 0x38fa140c6fd0f31)) (q (w 0x312c63442938516 0x7a417142998af6 0x1d7442941e98b82 0x21e443987ef1426) (w 0x29641f489968623 0xc8e38388630e36 0x1ec13c80fd0825 0x1fac085814284f3))))) (q (q (q (q (w 0xc8411c86a912a2 0x27444e78e3c8287 0xcd622982dc8653 0x7ca128c70104a1) (w 0xcfe38080ab1492 0xf7c2068709077d 0xd56325864d0bea 0xb41e18d450589)) (q (w 0x2960df81b9014a 0xb92162c4511055 0x8e4292836b88a6 0x1b442e886d28703) (w 0x1c040eb81f28743 0x61415c43a78156 0x10fc3bf87a8875f 0x2ac0eb82028773))) (q (q (w 0x7040ac852483af 0x17e4554846302f2 0x1a8c79641598462 0xefe3bb8a468407) (w 0x1a1efc10b0fa5 0x415c08583e581ae 0x15b43e643e997ba 0x10361c5834e87fb)) (q (w 0x103e29584931131 0x107c20e824f1245 0x93e30085ff0cca 0x17e4357838b0c4d) (w 0x1ddc08d876c882f 0x6e45db411b8d3a 0x1bf415e8741151e 0x58e3bb8162883b)))) (q (q (q (w 0xf2a1afc3e306bd 0x3cfc14a43cb8bfa 0x17f42fd87a10106 0xf8e11c8b6f1376) (w 0xb1668c82250589 0x7ba216c6011c15 0x2edc0eb41ef8432 0x11465198902885f)) (q (w 0xd1c229ce050935 0x1176005845b0546 0x240223bc01108e5 0x122e00280218042) (w 0x10e19087db0085 0x122c338898f20a9 0xa0c206802c8923 0x122c520831f063a))) (q (q (w 0x8e422b84f100de 0x23e2141c48b0df2 0x1134043440d97ca 0x21e392853111ea) (w 0xaec141857311f2 0x1cbc206887304e6 0x240c01784910122 0x360c47a409191ee)) (q (w 0x23d2141c879104a 0x124644388251afa 0x9a47c183810fa9 0x1be411c86f50e5a) (w 0xb3402642698916 0x10a2251c2390faa 0x3bcc1e18435886a 0x371c251807f205a)))))) (q (q (q (q (q (w 0x167409a85b10722 0x1bbc300881f22ba 0x8e46158091005e 0x18da09ac48b0df2) (w 0x4d4134867f1b8e 0x122c37c82ad1502 0xc3c32d82e4826b 0x44743ae82a3001a)) (q (w 0x8e461589030ae6 0x1efa134c48b0df2 0x284c134878d1b56 0x19fc607840d10e6) (w 0x240c47b87250ce2 0x8e4615872f005e 0x1efa134c48b0df2 0xbc397878d0ff2))) (q (q (w 0x1be411c8c2b0122 0xa6c10d43c38916 0x10dc1d986d31d7a 0xc7c18e8ef3005a) (w 0x3c7427e8f2100de 0x30ac01783671502 0x9a436186ef0472 0x122c37c81350e5e)) (q (w 0x3c841a587108537 0x122c37c8a8109fa 0xb8c01f849a8697 0x5f40f2825b0372) (w 0x30ac157870f1a5a 0x122c37c8ac70472 0x8640f481a082fb 0x402c00f8d730372)))) (q (q (q (w 0x1be411c8c2b00be 0x124449441a18916 0x1b418789b70eba 0x364072804d05be) (w 0x540d0849b0aea 0xd2c56384c302fa 0x1c941e185730536 0xbc481809111ee)) (q (w 0x180437782391856 0x4d439782690d86 0xb20bec48b0df2 0x1e0c0d0cef30852) (w 0x19aa0f4cd9100fe 0x373c6fe82d90d8a 0x1be411c8d73051e 0x1c3c682425b8916))) (q (q (w 0x7a4026825b055e 0x30ac1fb83f1090e 0x13c400e86f90472 0x198421a41e98916) (w 0xb8c18f802d0cca 0x126c2e0827f0f06 0x16c41c8801503d2 0x8e4615809109e2)) (q (w 0x9a436186010dde 0x5f460f848b0df2 0x1cbc01781350696 0x16c41c881a083d3) (w 0xfdc1f8831f063a 0x7a4249806f071e 0x30ac048802f0696 0x9a436186ef0472))))) (q (q (q (q (w 0x122c37c81350e5e 0xc740d0406f82fa 0x40dc89841a1863e 0x68416e82df037e) (w 0xfd43fc85b10722 0x307c037836518b2 0x9a4361860102fa 0x1be411c8c2b026a)) (q (w 0x244017872f0916 0x1d64043818e80df 0x9cc20688731426 0x15cc82a89030e4a) (w 0x2f7c47d408791ee 0x240c57188731426 0x15fc47e88f70a62 0x21c2788a871a66))) (q (q (w 0x122c37c82bb00de 0xbc481809111ee 0x329c1ed8cc880df 0x1b742e285c30186) (w 0x20bc28785111076 0x11343928da91116 0x1bc23940878afe 0x4cc1b58be680df)) (q (w 0x10e021806e8123 0x3642019cc950065 0x2d2c887834d1956 0x1bd40548e09051e) (w 0x8e424586f908b2 0x1be73282af0086 0xa2c6c8819d2169 0x222419c8614826b)))) (q (q (q (w 0x4fc5ce8ffd121e 0xb3422e90552062 0x11ac68f80af221e 0x240420185e50a12) (w 0x1bd45878137000a 0x3ca40b2883f08b2 0x2a48168015026a 0x13ec02089030472)) (q (w 0x10c52086f90e2e 0xc3c2458f1d055e 0x14ac7f7413f80de 0x3ca40b28873027e) (w 0x290400a84fb026a 0x40b4037830f0e2e 0x1be411c8f1d055e 0x104481848b0152))) (q (q (w 0x1be02180051202 0x41345a541359576 0x1f4186413f8472 0x347c0b2c52b00fb) (w 0x4fc187831d005a 0x4d42fe85fb221e 0x1bd402089030152 0x8e424586f908b2)) (q (w 0x1448085730836 0x29042458a530086 0x122c37c8a5b0916 0x347c2478e34826b) (w 0xc74142802d009a 0x8e4054910f1a02 0x92c00c88711e42 0x13f402184590df2))))))) (q (q (q (q (q (q (w 0x4fe09a82ad0916 0xa1462e84bb0d75 0x3c84481830f1f06 0x14ac18688731426) (w 0x8e422c86f50422 0x4fc71180cb0836 0xab427e824b0032 0x10409a848b0df2)) (q (w 0x5f602180051202 0x1f5c0d5864b1141 0x2d0c2c4858712da 0x42b4016868d03e2) (w 0xb9c0f28f8d1a66 0x427414a82dd1b22 0x240c05482bb05ca 0x41540e6806f0bca))) (q (q (w 0x4ec09b8edd024a 0x14ac186887b109a 0x8e422c86f50422 0x4fc71180cb0836) (w 0xab427e824b0032 0x10409a848b0df2 0x5f402180051202 0x153c2b9807c827f)) (q (w 0x240c3228d1f0a56 0x14480841b0082 0x443c5828aba80fb 0x15cc0b2845d11de) (w 0x2bc2e080cb0b3a 0xc3c18e802d00fa 0x1bd402089030152 0x8e424586f908b2)))) (q (q (q (w 0x240409f806f0836 0x4d41568043000a 0x443c2fd8aba80fb 0x1bc6c88295026e) (w 0xab403e827f0b3a 0x116437a813f026a 0x1411c848b0df2 0x3b9487b406f8086)) (q (w 0x1f413f806f1a02 0x8e40028135055a 0x1be021848b0df2 0x1bc61586a70069) (w 0x122c37c804308b2 0xacc54040358472 0x12e46fd804380d2 0x284c3ae857309e2))) (q (q (w 0x1cdc63288730a2e 0x4e42fc82e70f5a 0x153c77290e10ec2 0x240438d80350a56) (w 0x1be422c87e50076 0x10a034c0411206 0xd42d984c909e2 0x1f9401d80a90082)) (q (w 0x17e430c86f908b2 0x2b6429383d10ec2 0x51c1998d5b00d2 0x2a4020830f006a) (w 0x3b0201dc6f908b2 0x81c4918dc70792 0x10405483330076 0xfbc24d403b806a))))) (q (q (q (q (w 0x19944918dc707e2 0x1a64cc8d5a8087 0x248c3358ed91b8d 0x6e41658d9680df) (w 0x434021806900de 0x1f9483f881f009a 0x1be41198c2b006a 0x1be13189008087)) (q (w 0xeb203ec4fb0bb5 0x2dc1ca853d09fa 0x1f42b9850f0a62 0x33e41db83ef07da) (w 0x290c414806f0996 0xc94481875b110a 0x277c03480290206 0x371c17c86e50d1a))) (q (q (w 0x115c39687d905ce 0x10c37784430156 0x8cc615830f006a 0x147c480871f0df2) (w 0x11a2021c03b11ee 0x23403ec6f909e2 0x3c456408d8156 0x17e402189010197)) (q (w 0x4d637c80ab0ec2 0x4e637c87750579 0x21a09ac0050269 0x22b434688f5094a) (w 0x19c447c86690a62 0x13ec2b98311081a 0x240438f82bb0986 0x2b1a043c0351206)))) (q (q (q (w 0xf344eb80870d3e 0x23dc18783c70686 0x17fc05580430076 0x1be409a8c2b05aa) (w 0x19bc0a0866c810f 0x30ac16a85ff010e 0x21e00286f9026a 0xd244c9815d0931)) (q (w 0xcbc034866f0686 0x17fc16a808709e2 0xd405581351856 0x132a043c0430df2) (w 0x216a09ac1c10f5a 0xd402481470282 0xec0e086010016 0x115454c4049810e))) (q (q (w 0x12465c89d70d66 0x1804005803b061e 0x1be43f284570382 0x1f644d9867105ce) (w 0x1460f4049810e 0x7043ec80490842 0xee01d8043010e 0x216c22a8a99028d)) (q (w 0x1804084803500d2 0x1f9422c82d71856 0x10e01d82d90df2 0x1260a3841f05a5) (w 0xf4c6d283f10935 0x1be4607866b0092 0xfc006810900d2 0x30ac02180ab221e)))))) (q (q (q (q (q (w 0xec16c86f905ae 0x13f4786403b806a 0x1be410880438936 0x1a634f85748093) (w 0x2ac3788c0d0092 0x2c0c01d801f1612 0x10c24b4049803e 0xec58480ab0df2)) (q (w 0x10c6d680488087 0xfc433540498076 0x10e021804907fe 0x26a470285c100cd) (w 0x126021803b0466 0x19e615803f05c9 0x2c2437c80430092 0x443c17240438076))) (q (q (w 0x2d344d440499856 0x1be402180490de2 0x37a2021c03b1612 0x107c68f90a505b6) (w 0x2a47928ee5005a 0x1db2043c1bf0372 0x10a42d881098ef6 0x13f41fa813f8722)) (q (w 0x21c108849b09f6 0x6fc058802d0cca 0x6e4006801f00fa 0x1be4615803f0086) (w 0x2c2415185f90156 0x13f409f41418076 0x3b141fd83f70932 0x7c016807d0282)))) (q (q (q (w 0x6e4006803f0162 0x2ac6158087037e 0xa8c2fc86650df2 0x4fe021803b1612) (w 0x506055808d0099 0x504063c81f018d 0x2ac61580350052 0x4fc16f80e5003e)) (q (w 0x2c2402181b9176e 0x31a0a0c6f90076 0x2edc09f80ab1856 0x1be401d8b090372) (w 0xa0c39b40c78086 0x1fac26187731206 0x13403e849900da 0xfec38f8141018e))) (q (q (w 0x2edc762801f1202 0x23dc0dc852b01ca 0x2ac6158043010e 0xb7c1738b090df2) (w 0x2e7a063c03b027e 0x2c2415185f909fa 0x44c01641418076 0x26042d881230852)) (q (w 0x199404381bf152a 0x124c6e883f5027e 0x2ac24b900b00be 0x5040eb84c90722) (w 0x1be461580430372 0xa8c2fc8035018e 0x374460f803b1612 0x5040f9849303ae))))) (q (q (q (q (w 0xa8c09f82df018e 0x10c0dc80ab1856 0x31e37c803b1612 0x2b1c1ff83f10ccd) (w 0x38ac47c413f8926 0x1c4441d84c30283 0x103421586c910fa 0x19c437c85b10852)) (q (w 0x1a7c084890311ee 0xec584808708e6 0x576021865d0df2 0x5741bc8387173d) (w 0x23e20aec0c71352 0x21f40b2c83b14da 0x15cc0738115081a 0x5f626184fb0912))) (q (q (w 0x36c0cec5b10225 0x1c444fb84970ef6 0x23dc37c804502fa 0x44c3bd85b082fb) (w 0x120c06f80450e22 0x14480817d1d8a 0xd42dc8363003e 0x2c2404381b90156)) (q (w 0x26a437886f90076 0x19c406382db059e 0x6fc0ae802d0cba 0x1f6c2d8417d8086) (w 0xe4c02281a18226 0x4fc00f84fd01be 0x2ac01a8ec507fe 0xec58480870372)))) (q (q (q (w 0xb416d86f10df2 0xd0402181bf02ba 0x4fe06389a902fa 0xe4c02288150341) (w 0x126c24984fb09fa 0x21c0558035027e 0x1bc437c803b1612 0x6fc0ae802d05b6)) (q (w 0x26a40be83410086 0x114089413f818e 0x1a0c2d8849b01b6 0x4fc54a8981083a) (w 0x574016817d0682 0x21c0df80ab006a 0x1bc437c803b1612 0x31c16d82cf1352))) (q (q (w 0x36c24d413f8086 0x4242d8811301be 0xb44c984fb008a 0x25a41e383cd003e) (w 0x2ac01a813f0cce 0x2c2404381bf0372 0x26a437886f90076 0x42602180c705b6)) (q (w 0x25a41e38993003d 0xffc43b413f8cce 0xd841a0812a82bb 0x57400f89930257) (w 0x26a408484f1027e 0x10c0dc80c70de2 0x1be401a8b090156 0x36b442c40438076)))))))) (q (q (q (q (q (q (w 0x3c9c1708c0f0032 0x13c4021803b0cae 0xfaa063c6f908ae 0x26a47f589910692) (w 0x6e416e82e10de2 0xb4402480688213 0x6e400e86f90fca 0x13c4063810905fa)) (q (w 0x15d2024c03b08ae 0x3fac4c8834908c2 0x12468086f11352 0xbf40dc801d006a) (w 0x115c27880c70212 0xd0c7f540498076 0x19c034c6f11352 0x6e4024849315e6))) (q (q (w 0x115c3f284f10076 0x4192024c0c70df2 0xfc61585ff078e 0x30ac1198e04807f) (w 0x12400f807d00cf 0x1d82084c6f908ae 0x42409fc9a9166e 0x12400f807d007e)) (q (w 0x115c3f280430076 0x4aa01fc0c70df2 0x115c27889930036 0x3409f40498df2) (w 0x115c3f2803f0092 0x10c01d86f9006a 0x3401a808a801b 0x26640408710807f)))) (q (q (q (w 0x16c40898ef28093 0xfc024c04900fb 0x3424b8ec501be 0x17fc33680870032) (w 0x1f9401d8043027e 0x44c4f4403f8df2 0x20624180df0ed2 0x4547f281651115)) (q (w 0x2044bd80e71202 0x1a3448185b118d2 0x23dc61582cf2042 0x130c3f2866d010e) (w 0x17fc01f804509f6 0x1be401d8043027e 0x10c34e800d006a 0x198c6d6849a807f))) (q (q (w 0x10c09f803f0686 0x67201fc6f90076 0x13f41c9802d0d5a 0x1da44c9842509f6) (w 0x10c09f8c2b001a 0x23d2040c6f90076 0x37e13d80c780ee 0x2042448a790091)) (q (w 0x76402281bf0cc6 0x38407180db05c2 0x1f940068035007e 0xec021813f0bfe) (w 0x6e4170403f8df2 0x2642024c745176e 0xfc0334081810e 0x1be401d8043027e))))) (q (q (q (q (w 0x2fe42e2892880cf 0x221c44588251076 0x240c03e81150eb2 0xdb421283930d5a) (w 0x120c2ba83c70ed2 0x10c346803b0a56 0xd42ff80451856 0x240438f800d0ae6)) (q (w 0x130c37c808111ee 0x1a400f404589fa 0x12415e406986c6 0x12427d80448093) (w 0x19c03484990936 0x4fc61587e5007e 0xfe37c803b0086 0x1be424d80e11c09))) (q (q (w 0x6041d48712808b 0x1a8435e86c1092e 0x7c0ad80e113ca 0x7b43d6804506c6) (w 0xfc32b865505c2 0xd409f8c2b0466 0x1be43f280430076 0xfc0538ef2807f)) (q (w 0x2152022cc0f0086 0x19b41a1823309f6 0x30ac16d85ff008a 0x1d62024c03f0df2) (w 0x31a439285131b7e 0x14ac2ba81391206 0x23dc00680430d1a 0x8cc04c804908a6)))) (q (q (q (w 0xf1c1db87e50102 0x17fc022866d0686 0xfc37c8c2b05b6 0x1246d685be8093) (w 0xb6c022866d0686 0xec37c8c2b0bfe 0x2c47794045807e 0x1be43f2803f008a)) (q (w 0x35c019403f8086 0x33e2019d05717ba 0xcc6e383f907da 0xfa427d8a950bb6) (w 0x35c00380ff026a 0x2ac82b845917ba 0x1252022c03b007e 0x369409a86f91c3a))) (q (q (w 0x2f7406b80070052 0x2ac82b845919f2 0x23d2024c03b007e 0x9b46ff862b0dce) (w 0x11ec387838d046a 0x209402484c309fa 0x33e41db8515105a 0x110c37786f9006a)) (q (w 0xa404c845b0de6 0x1c7c82b80d7000e 0x24042b9845911ee 0x2f7417b8045001a) (w 0x303c01d803f0156 0x2ac5ee905701ae 0x1452024c03b007e 0x290c414806f00a6)))))) (q (w 0x1dbc4818fe5110a 0x110c021868d0092 0x2f7404c82e707d2 0x1c7c01d80ab20ae) (w 0x15cc01f845911ee 0xcc022800d1202 0xec01f80ab08b2 0x67)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229256563482677),(2,2072825),(3,981874339568910491),(4,981891933634003099),(6,1121525514261668027),(7,136904633720885),(8,16711131221),(11,58487999441027179251516035714464972828),(16,16913473748),(17,206716306989112),(18,222656339492894),(23,2040033),(24,1121524965579645097),(25,1135044011067351227),(26,16711639223),(29,1121525514127270075),(30,1117019715409453145),(31,1121525514127425723),(32,2089179),(33,1121527164871286971),(34,1121525514932756667),(35,1099005316765753507),(37,116011497177243),(38,63475763668198435427893396),(40,29017651170518961222033452),(42,628948803854353926368055967913),(43,37783396371386501377228829),(45,25692477869176789232009237),(46,519993456080634109460114260118),(47,959373384130732181),(48,76472712510875412037148821),(50,5152348598454710362090817591435389),(53,9371792768990681841823),(57,113945944521166008970051615),(58,3210084785883367882775),(60,68623971450509888760858756155531780126),(63,873798943896756375),(65,968380584794800279),(68,117658684211351),(69,117660831891607),(70,616558522427998670327460847764),(72,65893467774016297712771223),(73,856691383371008016592323362893),(74,69124237313667704336075293944535506994),(75,206716306989109),(77,231455318614069),(78,945824577910173681840449503262),(79,209465086058549),(80,1076487319635878103),(81,604182749218571719067217264796),(82,8670884048183659610267),(84,120410818961567),(85,14295916706),(86,1860045475479511093),(88,873801142920011931),(89,60452969494814794907189369),(91,136904701288573),(92,5132053809752971201356658663538870),(93,981891931754954907),(95,8707903644818099069097),(96,9445773411616248111262),(98,948298945798497298570260660253),(99,14361747479),(100,470971068452286386016636526280717447315474),(101,136904634171517),(102,1121522766086627540),(103,8670816494189718904986),(105,1319067),(106,75264118782211299936379061),(111,11437945126810196262950),(116,7527113854721564467354),(118,9335043411426850480329),(119,1040455223410761911),(120,1148539964663226551),(121,9003051542850559189161),(122,631421359645206690016930554039),(123,1148544913002537126),(124,1148544913539522743),(125,945879886451073128450752921631),(128,129208120172745),(130,9445881522747994464425),(139,1139534415615467691),(140,9408961000907042521256),(141,1148557008972808379),(144,623996741834678803559212351544),(147,9445804952208749117608),(148,32342123319915156093517852),(151,12080046131),(156,9408979025202566045883),(160,106393736839458267513684048),(161,631421661987351069714252521655),(163,139651869827254),(164,3136257270044453732370),(165,127008761438399),(166,114852565094392136166973485),(167,1531277205727518793),(168,69823804812802004327096456),(172,604185772086532072955127980213),(176,1153061707843240111),(177,140204712829115),(179,73752998414688659489358005),(180,9445881522748330205360),(183,15237848373378008498258),(186,122607761776791),(187,1157554312018534575),(193,567630537323906013239061556475963472838747),(194,959373385405841557),(195,9003069580890380624053),(197,136354475966553),(199,9371999958216127406176),(201,1153061709319774391),(202,140754603040999),(203,8523413693780588830883),(205,109963377582134),(210,1153060607593390268),(212,4382589180651527231932022762985378217418309691),(214,1153061707306426551),(215,8781713139112080875696),(222,1035951067718426709),(225,1153060608600236200),(227,77380661366800328511209687),(228,1697985717413249149),(231,1153061708783010023),(233,1144037464950333535),(234,9003002018649833898070),(235,73752592536779442850463906),(241,1040450275071565960),(245,130303403532450),(247,8707709974640019710116),(249,8117540287062723698850),(250,8117540287063193477299),(251,1711436586065240109),(254,1720444883825311806),(255,117661972283475),(256,8523409194030191943849),(257,1148544913472184503),(261,8302025743848535482519),(262,7010605019008362463400),(263,17114603707),(264,1022438076189417620),(265,1153061708312985787),(276,15385134055457680711715),(277,12215287865),(283,9187518997331550044329),(285,963871487609323683),(286,36876702092245022129184821),(288,309521886043763423784488026186),(289,9187577545227425570985),(292,126458870571104),(294,1062978720179552432),(295,4766928346623489481426420320657589),(296,8670987645269411512482),(297,1917027),(299,1153061708313141431),(300,1040439828905640104),(302,1040455773166674121),(306,9445881507353758179538),(307,1067454278904684692),(312,841875397084375512808145223765),(314,1040455772226904222),(316,767559397573095418553797328927),(318,93699647064300928037740582),(320,9335110968170039967900),(323,140754603065503),(329,69823804871354847736512663),(332,5152336221774437617514018921349215),(334,12215189561),(335,140754602877115),(336,12214804537),(338,628943363761993171978040287433),(340,11275280441),(351,1873567272162672734),(352,77077839584549566758142111),(354,69288483989305655364324813164920455198),(355,7748648029806490263139349709652023),(356,140754603122919),(372,11437553315291949621270),(373,1376377),(374,12544348968460132958285),(378,2804179850670448672796),(384,1153060608666935469),(387,105015642677306),(388,8523364153085176234147),(389,119861130461267),(390,1711496509650845788),(396,1751970081485447198),(397,2877975834164675854366),(401,1416267481396513542438483257125509646218674204),(404,140204712902839),(406,139650796044470),(408,139651869827258),(410,65893467774016297914032279),(411,973123632819985941526713892882),(414,12027736557651680100423),(415,8117540287063461896354),(423,127006881923230),(424,8523341629039725543619),(426,492749140259787098854468578342027057774620),(428,9335065929424987193525),(429,131405465510039),(431,7140210394950764425551133496877122),(436,130304208838818),(439,1148554810150936760),(440,62642344010378960379652982408328175666),(442,115758447536633894559694889),(448,65894058083342404176658583),(450,1387155418165714980),(464,1071986468787577008),(465,824256599485063327),(467,8117540287063193460898),(469,129208119845033),(471,74961260002882452911833237),(472,972888033585070151),(476,1148544913673625768),(479,140204712976574),(480,127008761438415),(485,140203236073635),(494,614088083216772623535689056406),(495,77077655081064639145197727),(496,6896318879677513706983815360495668),(497,604184562828671077094010609847),(498,981888633555632283),(505,4686036005156035502171),(510,9335047913925221171363),(514,1053937981793280162),(515,38387490431875784340914204),(516,9298167939327274491990),(517,312067686534668463266334283487706191696432802788769810),(518,1711491012092592219),(519,623995532539951399430811844701),(520,4259907893365913860200269024761600356676862018),(521,4464535452037144838166),(522,1040456322922045591),(523,129208120172751),(525,16712024187),(526,626469599635634616806730596539),(531,604186678928520290956194832565),(534,1071986469458370723),(535,76473561074627896552030370),(537,8523328119890110709896),(551,15385134055458016354354),(552,1720514702142562366),(561,14430134434),(562,71333560175305834697695396),(563,8671010170415716090014),(566,73752998410183411869597864),(567,762600988545306953025147281458),(569,2039932),(571,2039893),(575,1139532216055521461),(578,76473265913198172744007844),(581,2040020),(582,140754602877135),(586,990910679573102740),(590,633900261816965561004399952032),(592,8523301090044801261718),(595,1035929631403188345),(599,136904701288617),(600,140204444541143),(602,14967005335),(611,1040456322788008085),(617,7859159752747676704937),(618,77077802691061421352493225),(623,1008922878186299481),(626,138551887888505),(627,13909417047560463065175),(629,136353670561881),(630,114856217959600177449746540),(641,129208119910569),(646,71334740884036637108551881),(652,2031719),(655,139104932552885),(658,7600905337914900496554),(663,8302007727800892956829),(665,123707541381178),(670,126458871218272),(671,12544222867670566584397),(678,1765480878152605755),(691,15704998011),(692,9445872510601206177980),(695,7707625171273715408995889833213980),(696,1153061708313141463),(697,15034138719),(700,1121520016569049257),(704,8523418196279563821224),(710,604181540292752104437975629972),(714,1139542112129949884),(716,1103508917400035529),(719,71939794170728999499948200),(720,28413151358217949832331332),(722,1711470125062791276),(723,8523413695980551971017),(724,9408961004756474142907),(725,77076917053675704140841126),(728,1144037465621479638),(729,1008928926440472734),(730,1099007515789009059),(736,12080865429),(740,17047568507),(743,77682486934780420736827588),(745,968391031833305283),(746,9408879919618994905257),(747,4464535452037144952888),(763,1117015867252473951),(770,8781690634857772146863),(773,139654889685115),(774,873802793596797078),(775,1103508916796055753),(777,2474696634492708073595776679690260),(783,9408879932265459048623),(786,13872987494497301348405),(794,1153060608600088757),(796,73753109108653454597046427),(807,136354878259320),(833,139104127639708),(843,1098993769746096291),(847,16711950549),(856,12080586809),(858,12618036868861838041143),(867,14094294374689132200046),(877,1153061708111814839),(891,846820507485345287157171544146),(898,9445746394417000456348),(901,14228349077),(910,1153061707239088311),(917,138555109113959),(925,14631469139),(926,9187519004480523378889),(927,123160269340847),(932,255044967938524776899705118752),(945,138555109982332),(946,76775607935975732257636522),(947,126456051998774),(952,9445881514501254660270),(960,1148547663124029642),(961,1058448729051619482),(967,216058464321554),(968,26374594578),(969,127008694264009),(973,3449209),(974,1071983720075288751),(976,8633950029289935356063),(977,1148554810553196713),(978,5192928279894657361214093966172374),(979,213310356422684),(980,1153061707843240104),(981,217708402933788),(984,73751633161954827477205143),(986,116561655308372),(987,217708537167902),(988,1860053722890649650),(989,1896082519909613618),(993,604185771533129762839207624887),(994,138549740404857),(995,130857387614403),(996,9335115480016541622435),(997,127008827957397),(1000,633902378470208089876736688297),(1004,1058449279075770522),(1006,126035018123767474849136666),(1008,3416373),(1009,3449141),(1011,206716306907192),(1012,16644882600),(1013,1008928926440472727),(1015,3449143),(1016,1013427027637223560),(1017,1860053721816719395),(1019,3416379),(1021,67707963326102559444385940),(1022,14020097521898593361997),(1023,3383639),(1024,126456320434234),(1026,58639912860837070832418975),(1027,3252549),(1028,3252551),(1029,3763473600595984924690),(1030,126035018182314270206124085),(1031,11474712583442113970270),(1033,1099007515789025443),(1034,15033704597),(1037,3449173),(1038,7748452465205624972083465701810298),(1039,73753145925589205517770901),(1040,128656686538949),(1042,3449175),(1044,3416411),(1045,1878068121400131634),(1047,3514715),(1049,8523395679381676802206),(1050,1121513418693992629),(1053,3514721),(1054,138553095626845),(1056,3416421),(1057,37783433413506081218854968),(1058,846822926480880820563458351191),(1060,563010433741979690),(1061,3416427),(1062,3481963),(1067,56494644220228533257190909979924987938),(1069,71939757254718455763452074),(1071,12617996333166656790595),(1072,136354475982937),(1076,122608902586519),(1078,9445836476856116134059),(1080,604180029024783605962229842076),(1082,37783433413506081285963832),(1088,1153061706232447158),(1089,8523413676736950714534),(1098,13423149177),(1100,1135030266031145053),(1105,119857237680279),(1107,9445696846024066744496),(1108,1153052362329940169),(1109,945889557857630063078484361247),(1114,1040449725584162985),(1117,318542515083837816112944865384311502307410),(1118,9408879919619531792553),(1127,8523368657784113799318),(1130,1540284404982276151),(1132,616564869915907603014637543578),(1135,1040444776909365406),(1137,1071983718196240553),(1156,1153061708313141435),(1169,846779546430947482),(1171,1720444884831944751),(1174,2089050),(1182,14020088513048997175325),(1187,140202833862830),(1189,139104932782293),(1195,9445746397715535306924),(1197,1008928926440472767),(1206,215509513912350),(1209,846779545894019226),(1211,8523409194030192017609),(1213,1139540462862508220),(1214,138552692940891),(1215,1720477324451766382),(1217,20771662162966289684437855517713031218),(1218,16980484252),(1219,3383607),(1220,1007675),(1222,8523418197379008184471),(1225,9002984002601856041117),(1229,14698569890),(1230,9334971342286396809370),(1233,9298167940976811278525),(1235,1148557009576886460),(1236,13020651699),(1237,139101912670395),(1238,93695551328666912121307177),(1239,5152311452092323269575392789512346),(1240,1153061707843379390),(1242,6896623436807041948625028531265587),(1245,1099007517198532786),(1249,1139541563380875466),(1252,140204713033950),(1253,40545916528978670063829794310695854130),(1257,1638521),(1259,140201558532283),(1262,1148544913740849353),(1267,1071985917487964323),(1269,128656283213930),(1272,11363757331797856657444),(1273,963872587053187123),(1274,12618117933655399260215),(1278,968391031363518614),(1279,179775386009630),(1281,314473646274547786197221392422),(1282,77077802691065819533222057),(1284,1040449725718405270),(1285,1053954476615459010),(1286,15772475558),(1288,8117513258318335000666),(1289,3383679),(1290,1058472918508732587),(1291,136903694655657),(1292,3416405),(1293,999917878962200774),(1296,1040432131384615062),(1297,210564597612600),(1298,1135017065582338117),(1305,1720444883154198590),(1306,841875396419801814003538870292),(1308,139651399532665),(1309,140754200223957),(1310,136903694672053),(1312,136903627808952),(1313,3416445),(1314,3121529),(1315,140754603008190),(1323,1139515171880214682),(1324,124826276897692723404488783),(1327,855787295844245658),(1328,1720444884831821886),(1329,1144036913717887150),(1330,1153052362262978765),(1335,113262516822174),(1336,1071983720075550921),(1338,1153061707843297487),(1341,14093884496543493054526),(1342,1148521271623344282),(1343,1071983720075288745),(1344,136903493492920),(1346,216059739791394),(1348,12214247475),(1349,122609976205402),(1350,139650460467263),(1352,1376359),(1360,1144037462735388731),(1362,614092012225677362780935061652),(1363,8781708643209840279722),(1365,69823804812800355059663011),(1369,1071983720075485385),(1373,15436677288),(1375,1153048512159940783),(1376,16913350765),(1377,136353804779609),(1380,1067481769648562348),(1381,77380587606835733886230722),(1386,139104127525077),(1387,140754468643004),(1390,32342123319906909152313362),(1391,4095654622004349616158),(1394,8523368656685273522371),(1397,206716306915381),(1399,11437526295343385714710),(1401,1121517267924459668),(1402,128657827389637),(1405,213860850753570),(1406,115461713941134212556906606),(1407,73753109108662251763941538),(1409,1071985919098577069),(1419,129754184147025),(1423,3088727),(1425,123153825914971),(1426,123159664599129),(1427,15705358435),(1428,76773726363573865208463530),(1430,14130620340011451170884),(1432,11363577186163293044772),(1433,1121530462063894712),(1438,140203236311206),(1441,4686036005155095937084),(1444,12618469245762616885335),(1445,70729171052474814881349786),(1447,127007418769566),(1448,1040453574143418569),(1449,981902380739748003),(1450,1071983720075174051),(1453,140204712976606),(1458,1720444884026744894),(1463,1099002567986733239),(1464,1153061708111864030),(1465,15772475590),(1487,1884360),(1489,92365889396775),(1493,9445804945609732980912),(1497,112712626946228),(1498,139103322218668),(1499,139103053717676),(1502,14093884496542821703711),(1503,126941823295046977894154269),(1504,77380587606827486407917723),(1507,1040435979809480854),(1508,1720475121737383995),(1509,8523251547150365376681),(1511,126458065264724),(1513,136353804877913),(1516,8191327264457543295155),(1518,1058450378654703779),(1521,1071983720075436227),(1522,1711436585126076507),(1525,130857387475139),(1531,4686036004055584063548),(1532,12618144953603694714950),(1534,14093884496543492792351),(1535,11437481256048577101871),(1540,1067481766225600674),(1541,1153060608666992821),(1542,9335110951675620638893),(1543,15906726044),(1544,12617996333166656921670),(1545,1004406083547447455),(1546,7896062248094149165211),(1547,1148547113099509926),(1549,71939794188730202729169068),(1554,136354475868249),(1557,1099007515990450354),(1563,14094150241908870299742),(1564,8707921672961711882405),(1571,1071985919098699932),(1572,1071985916481134748),(1575,139649252049017),(1577,12617996333166656798775),(1579,126458199482454),(1580,13624737989),(1583,140202699579566),(1584,9150593986731625611357),(1589,1720475121737252923),(1593,12617996334815991488534),(1594,213860716535842),(1595,139104597319867),(1597,5152311451789907329214400867582106),(1598,1153060609204248796),(1602,8265123247402617921620),(1604,126039003160936394095476786),(1605,116559507824724),(1606,1148518522038804630),(1608,138555109474428),(1609,1531271707766587445),(1610,1135037410910306460),(1611,15436415097),(1614,4685914399168258334775),(1618,94907650407133269037899826),(1620,1040449724778659998),(1623,13020618931),(1625,12618144956902162472982),(1627,102762052371028396944760900),(1632,12618072894360322195535),(1635,123710025162926),(1644,1139544861244620988),(1645,104576584825608357357985818),(1649,9003002018100078551241),(1653,12215083159),(1654,1148544913002586302),(1656,1878068120326152227),(1657,1896082518835634211),(1658,8671010170415783207082),(1659,123153826144352),(1660,1062978718233223331),(1661,8265105217059244384345),(1662,9445746396616225063068),(1663,71637488735172821102379162),(1664,855786745484386458),(1675,139101912670389),(1677,138554371817629),(1682,3136257265096450080786),(1690,1058472921193439433),(1691,1062978720179380399),(1692,945879886451073128450752921647),(1696,36876702051712625482858546),(1697,37782289566742077260628021),(1703,11363640236558076231700),(1704,36573253062157757671997462),(1705,4612172439626495467540),(1711,1693419986049638456),(1714,1071983718196175017),(1715,12544348970109601751060),(1719,15385134050510079713299),(1724,846779546229661850),(1725,102767992835180607967002692),(1726,12618009845614873600022),(1727,1720444882751512638),(1728,1153061708312830135),(1732,855784546461073431),(1733,12618036870511374032969),(1734,1139534964834582706),(1738,1387139475112747028),(1742,1139544861982859484),(1748,1720444884026613847),(1749,130305551278274),(1752,1884281),(1756,9445746397716005167305),(1757,1153060608600146101),(1763,112162871140533),(1765,127008761045161),(1766,1139515171880214698),(1768,124808261599429),(1775,1035952722691031239),(1780,1099007516393103538),(1783,855787295844245531),(1784,14020088513048594522141),(1785,103366625961301253300936735),(1791,94569275646117),(1792,126457259958374),(1795,11437233557519181594646),(1796,855785096552456355),(1798,1139540462862295221),(1799,11476992165),(1800,12618117935304666701846),(1802,127008760520743),(1809,98966986522773),(1811,1148520721666203814),(1822,140201558532279),(1841,1135011022027194517),(1851,102266796671027),(1854,139653412798585),(1855,9408915964910835785879),(1856,16040911006),(1857,8376949635118416150647697652203550),(1864,140204444393673),(1865,97318457401512),(1868,123159329726664),(1873,968380583385489559),(1874,109963243364404),(1879,14020097521898660520021),(1881,1148544913472209071),(1882,7896134315035445149847),(1890,123709890928812),(1891,100066162565269),(1894,9335124487216131555484),(1897,4686017980310755983416),(1900,1067477920552427668),(1902,1099005316765802659),(1903,73753219748578353382531220),(1906,121510733455532),(1907,1139541563380678826),(1911,127007486189734),(1913,16040943774),(1914,614082641722238621718240624804),(1915,945824577910286286124113838110),(1916,14295916630),(1917,9408879925118163730598),(1922,7859263338287885222045),(1927,1153060609204125877),(1932,140204712829109),(1935,1121518367436087494),(1937,8781708641010212880551),(1940,8523224525002509721750),(1941,1062978718635778217),(1942,1148548761762881719),(1946,1878069771338784859),(1950,69823657405502942164009110),(1952,8634080632029593223327),(1953,1040435979809628329),(1955,1153052360450621608),(1957,1153051260939133103),(1958,8523418197381021769911),(1959,8781690634858913095846),(1960,9408879927317589729454),(1961,631419243434582421274960904354),(1965,7010587004609718722710),(1966,1071983719337238694),(1967,1148547113099706558),(1968,12618117935304666701894),(1972,140754468380845),(1975,842270998262964375),(1977,1121513418693976233),(1979,14020534418892412371052),(1980,123159665344601),(1987,1697985710902722622),(1988,7859159753297432559780),(2001,68311909709049317496742046),(2003,138552223965370),(2010,113811936993429),(2013,113812272791734),(2014,8191322758108935536795),(2020,9002929945110730014868),(2023,9298167937122211668057),(2027,9002857885317668831380),(2030,9003006503005659103389),(2031,13020602547),(2037,8707921672961711890605),(2039,208922913775708),(2045,122608030015637),(2053,106663500767381),(2055,70729097265500169176367258),(2057,16980385973),(2061,986394981894971547),(2066,614092010675975200960264028308),(2068,2474696636306207506014455627997239),(2075,106663500800151),(2077,14094366441079263150174),(2078,102266662002749),(2083,102762089264516544363667485),(2085,569511057762752311693304676501),(2090,15704498285),(2091,1058450378587398298),(2093,8338770589565932830883),(2095,1040455773703495846),(2099,140204444180655),(2100,73752666341773435538538676),(2106,138554169589859),(2107,14094366384454078619742),(2111,1099002567986733237),(2115,1099002567986700469),(2118,139650191056955),(2122,140204444541150),(2139,71637525696215513090637978),(2152,1139540462862434485),(2156,9335043411426850447556),(2157,1058448728917385385),(2163,1711437685778554957),(2166,1008908583192756275),(2167,963872586918969395),(2168,9445872506202152861883),(2170,73752002110347100885827732),(2175,15237492543925791449141),(2176,206720400826456),(2177,1103512766093058211),(2179,1035951067718533209),(2183,986394983572717723),(2184,126456052408487),(2185,1008905280698392628),(2186,123159530381401),(2190,115461086585174478713471070),(2191,1711496516295360637),(2215,11364149211485891346468),(2218,9408663734191960432790),(2219,74960116241694540401262756),(2226,9002826357371229806740),(2242,1638503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457642 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1c1db87dd1109 0x240c0e98cf90e4a 0x11401981390d06 0x2f7482b80d70132) (w 0x110c22c88f70156 0x10c346800d007e 0x14b447c400d8076 0x34479403391e6)) (q (w 0x3600289010022 0xee33883b70481 0x1b5c211818d0c59 0x84c2d48f4706de) (w 0x1a8c84a877b20ce 0x231409780de807f 0x21e43f780350456 0x23d441288d48087))) (q (q (w 0x24a2024c8f7008b 0x381c024c04900ee 0x21e411588ad0fde 0x240447b9055081a) (w 0x14e0068035118a 0x18ac1b680490959 0x23d422687bb0bca 0x21e44128573043e)) (q (w 0x4154206805302be 0x2404006841b11ee 0x12601a88c5000a 0x12445b88d51165) (w 0x41542068879104a 0x14480800d11ee 0x340188035118a 0xd402a4049805e)))) (q (q (q (w 0x14e245869f0916 0x2bcc6bc85cb1345 0x1f2c81b808d18f6 0x90c37884150062) (w 0x1cf41848b511412 0x12451d803f00a6 0x1be40068035000a 0x23d2018c4af0916)) (q (w 0x2dc480404991aa 0xafa02ac51f00a7 0x23d2033c57f1e6a 0x23f4520821f1306) (w 0x3420d82b3115a 0xfcc2bf80310916 0x231402a80051202 0x240c01788f9006a))) (q (q (w 0x443c63d4069807e 0xac23686f10bf6 0xc402a82b280df 0x10c399407d806a) (w 0x18a4834815f0a56 0x15420d85fb04b2 0x16cc00289011d02 0x3b74037807d1482)) (q (w 0x3437c803108b2 0x1a447b80a9005e 0x10e2458035007e 0x16cc021910f11b1) (w 0x3b74037807d1482 0x1a447b84590152 0xc424586f9001a 0xc601a803f005e))))) (q (q (q (q (w 0x34018905508e5 0x252c480800f0063 0x285c456403f8916 0xfe01f848b09e2) (w 0x10e548803111f5 0x4b4202403f807e 0x1a3c82a806680ab 0x23f420d8e911206)) (q (w 0x23e401888fb001a 0x14480801111e6 0x19d4061856e80cf 0x290c4148f350a22) (w 0x362c26687491046 0x20f4226806711e2 0x15cc20d82bb11ee 0xfc47a80051202))) (q (q (w 0xc447d800d11fa 0x209435a406791f2 0x240c4789077110e 0x22b4033804101aa) (w 0xd446288f511f6 0x15cc018800d0836 0x15e4456400d807e 0x34239801111e6)) (q (w 0x3c480400d8086 0x360068031000a 0x236c46280c705d1 0xbc47c400f801a) (w 0xd600088848063 0xfe74884b11575 0x1922021c00500a5 0x3a029c64b0252)))) (q (q (q (w 0x240c006829d101e 0x19e0218b9e801f 0x2f641bd817513f9 0x20d403340699fbe) (w 0x30dc1ba889280df 0xc447b857f11f6 0x236c4628227053a 0x34546860b1206)) (q (w 0x89c4d6889280fb 0x1a340d78f1e8103 0x236c61b8bc90af6 0x20447d4087801a) (w 0x459404388870fde 0x207c77284990d02 0x1f46f485b503e6 0xfc481860b151a))) (q (q (w 0x231414e8069000a 0x3446d845700de 0x13f47b980430df6 0x1c84007406f80ce) (w 0xbc2b9800d11b6 0x14007c9011d22 0x28f40338f7300de 0x1be245806709fa)) (q (w 0x84007803f00f9 0x3e2848043000a 0x130c1858c851175 0xac47b98a171666) (w 0x1bec017800d001e 0x1424037841b0086 0x3c41a848a801f 0x1a3c5d18a02801f)))))) (q (q (q (q (q (w 0x2314546822711fa 0x3dcc5408297055a 0x236c02080cd1206 0x106c021802f001a) (w 0x11dc007402180de 0x10c47d802111ee 0xd4635400f80ce 0x3446d8573115a)) (q (w 0x32a010c00f005e 0xd60028901001e 0x1448080650041 0x3c11b8903001a) (w 0x240400888f3006a 0x3c0178aa1000a 0x21e2008c00d11b6 0x231482a8739008a))) (q (q (w 0x3481e88db0e42 0x10447b8531001e 0x1dec51d81950062 0x1448080350022) (w 0x143d18118800b 0x1a8c0e78e911476 0x122c01a80110ef6 0xbdc0d88922800b)) (q (w 0x3e3518256801b 0x464a780050e55 0x240a010c7250a29 0xbe02089010e36) (w 0xbc47b871f1201 0xc60028c90805f 0xd633480a50ccd 0xb9201fc9a91009)))) (q (q (q (w 0x2b72021c2dd07ca 0x190c4158bbf0072 0x3cd4288850f0cee 0x31cc41188251052) (w 0x31842fb8945089a 0x10447b8953125e 0x41c0164039800a 0x1cdc1738a7d0d52)) (q (w 0x17bc3518940808b 0x250c022850b0ca6 0x10447b8c731afa 0x112032c68d00da) (w 0x212c3ff80650812 0x1c1c43288631486 0x494036802f0072 0xc840488e27052e))) (q (q (w 0x10a01cc2390082 0x6445140459ede 0x80a032cb4b038a 0x64033c0bb07be) (w 0xc845e382390082 0xb7406b806680df 0x2d2c025806f038a 0x8e41908041178e)) (q (w 0x19e00287e90097 0xb420c820d0da5 0x17ec31187a11e5a 0x19c37a813702fe) (w 0x19e11c8321052a 0x206c43e873504e1 0x484288882d105e 0x3b6421981ff1132))))) (q (q (q (q (w 0x97c6e38cfb0026 0x15ec7a08c5f0b66 0x3cb43658c9505ce 0x1a8c52382dd0dea) (w 0x5fc60480990096 0x23dc3aa802f1696 0xa3c14b82950082 0x346c33882390642)) (q (w 0x12e0028067041e 0x42c79686bd0e39 0x12c099804305ca 0xc8414a804100ce) (w 0x1447f40438472 0x1c1c31891068097 0x21e43cd804b00cf 0x23dc0089055081a))) (q (q (w 0xa540b982970082 0x83c11c8321051e 0xcd2021c0430023 0x3e8a032cb4b00ca) (w 0x4b4083806f8d52 0x10404880450276 0xc8425a8f2d0472 0x2564424895280fb)) (q (w 0x41544214081800a 0x20477c8901010f 0xb9c037808516a6 0x4ec0d1812d005e) (w 0x8e40208091008a 0x12d4796868d052e 0x29f2037c3211c12 0x3cb2037c06f00fa)))) (q (q (q (w 0x41c7d186a9096a 0x11409d86f5025a 0xc8402180650122 0x325a03ec2390082) (w 0x21c3e2408d9df6 0xb40428b531df2 0x1bd4037802f011a 0xb9c14b80450276)) (q (w 0x244713807d05be 0x104190804300ca 0x417c32740878472 0x3cb44a38c5f0fd6) (w 0x24404380810d1a 0x4ec37a806f0346 0x10c0208065008a 0xc8403e82df05ce))) (q (q (w 0x1cfa021c0050472 0xe041048f2d041e 0x10c020802b0642 0x21e43cd806680df) (w 0x12c2078901061a 0x2dbc259859b068e 0x1bc0418f5308c6 0x6ec7138f2d052e)) (q (w 0xbc1c082050412 0xac19082390082 0x35c05d406f8086 0x5ec16e82e50c72) (w 0x1bc14a8c8d040a 0x8e40208043004e 0x98415c40438642 0x10c8aa820505ba))))))) (q (q (q (q (q (q (w 0x8e4190828f052a 0x440bf406f800a 0x1bc11c8321052a 0x440b587e88023) (w 0x1411c8321052a 0x1be82a840c8023 0x3cb47a083c10059 0x445e3817b0d46)) (q (w 0x1ba41908239052a 0x24482f40118086 0x3e439f85b300ca 0x1043518f2d021e) (w 0x1f610783210472 0x10c37480110ec6 0xd841a94081800a 0x194431983b71222))) (q (q (w 0x21340338953129a 0x20c25b82970f36 0x1cfc713887910f6 0x68c10281bb00de) (w 0xac35583811e5a 0x83c190804111ee 0x1482a807d164e 0x43c62f808880cf)) (q (w 0x20403380651e5a 0x10c37486eb0e06 0x1041908011005e 0xe2043c0050472) (w 0x1aa4016808510c2 0x19402281a3010e 0xbc381808100ce 0x1bac19082390082)))) (q (q (q (w 0x10c3748011041e 0x3c40164039800a 0x29f42d5810718be 0x1940488e2704c2) (w 0x11619082390082 0x81471384a711fd 0xe4022802b0702 0x1ba4190804100fa)) (q (w 0x4600280110086 0x1b6a01cc0050571 0xdc464440438efe 0x1164328617043e) (w 0x19600282a111fd 0x216a033c0050a31 0x81c60b8cf50692 0x2dc4088894714de))) (q (q (w 0x3eec47d80410bf2 0x19c3bf80430d3a 0x291c6d84043841e 0x10e025877f0086) (w 0x3d8481481831045 0x2c942b988f5089a 0xdb40b98101118a 0x189c506889311e2)) (q (w 0x1a7447b863d0c76 0x20f446d8901005e 0x23ec2fc804111f2 0x23e2033c0430c62) (w 0x34d44e9407d8086 0x10b2043c5f90103 0x211201dc9e70076 0x23d44808f351046))))) (q (q (q (q (w 0x21f41f087368113 0x143c416882f1036 0x19c433c8781076e 0xec12888f30112) (w 0x21c2b988f5089a 0x8cc31888fb0bf2 0xbc34e88f7115a 0x10c48080670576)) (q (w 0x236020807d107a 0x20b440d8cf310ad 0x19ec3c083b70a1e 0x23dc47a80890ce2) (w 0x20f4480802f0d3a 0x136c020873b011a 0x23c4080807d11e6 0x4042b985f90c76))) (q (q (w 0x18ec478863111f6 0x398c02640898086 0x2c4087803f1352 0x275c016837d0ee6) (w 0x97455986270c3e 0x23dc01d89d30156 0x20f40218901005e 0x234122804100fa)) (q (w 0x19c2fc8b030112 0x20447a403b8d3a 0x10447b803b089a 0x105c4eb403b8bf2) (w 0xec2bd85731ebe 0xee6d8804300ce 0x345c3b683f11835 0x1a747b48c0b1b76)))) (q (q (q (w 0x19f43bb80430236 0x27240e387a4807f 0x1ddc021869d0dd2 0x2b2c77340678cfa) (w 0x77c0b48ecd0bfe 0x104072830503ca 0x19f4021811b0d3a 0x1ddc0338c7d007e)) (q (w 0xfe33e8067134e 0x1401f803b11fd 0xfe00288608077 0x7ca020c0050315) (w 0x2ac0c287010b1a 0x19e2fc8dde8087 0x141a03ec0051241 0x142824081800a))) (q (q (w 0x23600289588113 0x1e22048c0050e05 0x1415a4099800a 0x29e00282b6814b) (w 0x3bd2054c0051849 0x145e940b1800a 0x2ee0029156816f 0xf2061c00509d5)) (q (w 0x14561403d800a 0x32e002849c818f 0x4092066c00507b9 0x1455240d5800a) (w 0x1600283ae81af 0x1c1c31886252225 0x37e041829481b7 0x37a072c7270eb9)))))) (q (q (q (q (q (w 0x1bc42fe817b0bf6 0x39e29488f681bf 0x240a046cfcf0119 0x1ddc0c940f18076) (w 0x41e2fe819681ff 0x3b2084c23f07f9 0x1bfc78740ed8ad6 0x4563528ab28223)) (q (w 0x22a208cc6e902cd 0x8e4292411b8d4a 0x4a62fd8f4e8243 0x43d2095c6fd085d) (w 0x17e4233401d803a 0x4be1448292825b 0x28a049c4470125 0x3de46bd40a389f2))) (q (q (w 0x1f65e7807c8267 0x1c1202bc4e300ad 0x116c438401b8036 0x4de2d382a4826b) (w 0x5a209cc701103d 0x111c062413f8eee 0x56e2b3903a818b 0x14a0aec77f0fa1)) (q (w 0x1bf405c40538e52 0x57e22c88f68173 0x23da0b2c45f11ed 0xf2447b41679336) (w 0x5d61e888f682d3 0x23da0bec5a311ed 0x153c47b417f879e 0x60e2a888f68303)))) (q (q (q (w 0x23da0c5c55311ed 0x164447b418d8aaa 0x6562c988f68327 0x23da0cbc59711ed) (w 0xf1447b419d8aba 0x68e2ac88f68343 0x23da0d5c51b11ed 0x2bc47b40b5816a)) (q (w 0x6be28e88f6815f 0x23da0d8c55f11ed 0x155c47b41bb8ab6 0x71628b88f6837f) (w 0x23da0e3d10f11ed 0x148c47b41cda036 0x76629088f6839f 0x16c20efc52711ed))) (q (q (w 0x142405e41e58a12 0x7a628483d8817b 0xf5a0f8c50907a5 0x142400341f38a12) (w 0x262848008800f 0x15d2101c5090b6d 0x14242dd42058a12 0x4be142812e840f)) (q (w 0x412049c7290125 0x10b401a41058eee 0x1a62778068806b 0x572104c4471469) (w 0x1b8c23740ff81fe 0x2e622b80b882bb 0x331c106c171069d 0x13a425c810f11f2))))) (q (q (q (q (w 0x12c1c188b5119e 0x135c02542138986 0xc0c079422791ea 0x99c374801f0d16) (w 0x3d0c28180bf025e 0x5e444142358556 0x1a1c7d342378bfa 0x9ac18e80bf046a)) (q (w 0x17ec3e5802d0f62 0x3bbc097810d0dd2 0x8c411b8291051a 0x1ddc0d68328817f) (w 0x3acc160802c835b 0x8d607c8ced0ee6 0xefc11bc03b1581 0x9063bc89b0847f))) (q (q (w 0x1ddc09f83010435 0x3e407a413f820a 0x4fa07ace3d0d6e 0x8dc11f8e3d064e) (w 0x1dc209fc671115a 0xd5c2d0421b8efe 0x1cfc0e7423786e6 0x3ed40e7423f9696)) (q (w 0x77a121caf51042 0x2f2125c1d91ff6 0x20c06642578216 0x5f401642598bf6) (w 0x4a4041417d9516 0xcc4042835b169e 0x96e7a18a2102e6 0xc740bd80390519)))) (q (q (q (w 0x332130c2391b96 0x7400687cb02fa 0x6742fd801f038e 0x8cc02386f50362) (w 0x360b286ff1c1a 0x9ac13782ab1c1d 0xbec6e68a570e16 0x35e402a42638dfe)) (q (w 0x50c6c040559246 0x7620a1c7770652 0x3d411a426782ce 0x32bc002904a846b) (w 0x9a665281ce800b 0x2ca2136c3491415 0x177a0edc1db042a 0x7a10ac439032a))) (q (q (w 0xd4a0c1c183031a 0x2c2fd838908c6 0xb47408604831b 0x9ee3758d9c84e3) (w 0x73a13fc43f0d9d 0x62c1334283838e 0x235c00888ec84cf 0x104466089fe850b)) (q (w 0x133c6d489271156 0x77a144c44d0e4a 0x6540ec428b815e 0x5fc333428d82fe) (w 0x1d6458b85c28523 0xa6e0b4801e8527 0x199a14ec6671606 0x15ec0ec429b8536)))))))) (q (q (q (q (q (q (q (w 0x17e435782908543 0xa8e0cb81d88523 0x199a152c5fd16a9 0x71a156c1750bfe) (w 0xabe05782ad1892 0x73a158c1690cd9 0x1d3c0f681d91782 0xd841a841ed8e96)) (q (w 0x3d4435c8a048567 0x3f46f942b596a2 0xade4e9804a81fb 0x25ec15cc0631309) (w 0x2ac0b5823a857b 0xd9468b423b88ae 0xafe37e826b0936 0x18c00f81570551))) (q (q (w 0x1bf468b826b1f12 0x12c0328231052e 0xafc04484968583 0x131c09742bf8dfa) (w 0x36c41188bcb1e52 0xb042b5823b057e 0x12c15482312026 0x3b9a097c29700ca)) (q (w 0x3b44e9423b9de6 0x4be02582c1025e 0x436c058806101a9 0x1d145db86fd0466) (w 0xafe33e87c90c6a 0x4e6615813904dd 0xb061358153014d 0xd146d542cb84de)))) (q (q (q (w 0x261403180d7092e 0x7a06bc08912f6 0xae424d42cd867e 0x40ea15cc6fd08ae) (w 0xa2c2bf87251446 0x56c51982a0859f 0x2a3438388631426 0x1f1c1248e7d059e)) (q (w 0x1a1c35e8c5906ce 0x1d3c4bd82b9130a 0x2a422b812f0dfa 0x63c4bf42a18096) (w 0x284c51c8a8d1466 0x63e054870710c6 0xa8215cc63b1215 0x35e37e80d706b2))) (q (q (w 0xa865198d7f1251 0x380206bd01301ad 0x1bf444a863101e6 0x35e78c80d70096) (w 0x35c079c67d12f5 0x131c23f8d8c81af 0xa8451c42cf8466 0x2a3438388631426)) (q (w 0x15fc49942d18152 0x113437b42d38afa 0x1ffc29e82d311ea 0xb56054870710c6) (w 0x1bf424c82cf05a1 0x68c16a808908fe 0x4bc02580d70ac6 0xb5e0ab80d485a3))))) (q (q (q (q (w 0x9ba16cc2331f92 0x3a045f542d785ae 0xcb4004811305b7 0x2c045834105b2) (w 0xb54168848f06ce 0x12c09786fd03ca 0x48c2b58bb70346 0x2e06b85630ada)) (q (w 0xb3c24291110165 0x2edc11981db00c2 0x35c0258ad5002a 0x5540a880b08167) (w 0x2e41c48fdf030a 0x2cc0c78015098e 0x68c0058bb7090e 0x4bc02580d70ac6))) (q (q (w 0x1bf408482d8802b 0x20ca058c56b176e 0x6340f98029083e 0x9bc0aa82d68167) (w 0x3f7c059818e82a3 0x1bf400a80b102a2 0x2edc0d1804b025e 0x2c06b85630ad6)) (q (w 0xd9c1a080b8802b 0x15ac00580150906 0x134c44a400b81ae 0x35c5db804b0016) (w 0x6cc016400b9e32 0x3bcc6238ecd079a 0x2408940158bfe 0x48c15f808b065a)))) (q (q (q (w 0x7945db856d002a 0x23e2004c5630346 0x1c1c4318a1308a2 0x12c09782bf151a) (w 0x2c2b180a90346 0x17fc843801581ae 0x1f2423f86fd030a 0x2c06b8bb70d0a)) (q (w 0x3fac61c8fd68117 0x10c6e88c590012 0x158c37e80890932 0x1a143e4847f0ad6) (w 0x93c11d4043976e 0x226118806b0242 0x2f4260802900cd 0x20c026808904ae))) (q (q (w 0x9bc1288c2b03ba 0x22c02180150462 0x11fc2b681a30dfa 0x35c5db86850f92) (w 0x124a005cf190016 0x57c00ac24b0486 0xb4c2e140298dfa 0xfc435883b11f2)) (q (w 0x19e4c2897a8087 0xd341d6842b0085 0x8cc08481850dea 0x11fc295800b0dfa) (w 0xaf40d18487091e 0xa844814043a026 0x68c0218a8d0113 0x404c4318a13057a)))))) (q (q (q (q (q (w 0x404c01f804b2202 0xc3c6f785108087 0x113439282a10b16 0x20a450988f50117) (w 0x2fe2059c86510c6 0x218c3ff88f50762 0x4c6278707007e 0x2edc247848709a6)) (q (w 0xfc02182bd0346 0x2c025812f2026 0x25cc03580068087 0xd640214007836a) (w 0xb46098a1a80d7 0x6141bd85d3086e 0x8cc084806108ca 0x18c076801f09de))) (q (q (w 0x131c12e406195aa 0x3b1c10184be8173 0x72c1bd802b004e 0x95434b84ef030a) (w 0x8640f791110332 0x7c22b8c9702ae 0x1bf403080b900c6 0x68c56a80ed0096)) (q (w 0x2c0358043057a 0x134c05c8c96804f 0x10c076801f004e 0x9e025800b00c6) (w 0xae0ef8af5039d 0x1bcc05582c11e09 0x6243168afe8087 0x9bc13580a702a6)))) (q (q (q (w 0x126c1b0839b1fbe 0x325a021c043092e 0x7ac6ff81310c52 0x8c4137826b0556) (w 0x19c2ca86890086 0x9c02586fd12f6 0x15fc49440438016 0x222030cda90eb2)) (q (w 0x1c1c54688631426 0x68c025812f0162 0xb0c472406b807e 0x113414985110f72) (w 0xa8403088f50eae 0x21ac4148a131076 0x1c9401f886510c6 0x1c1c05988fd0bd2))) (q (q (w 0x134c76f9165189e 0x1bf401f806b0462 0x9c809804b025e 0x10c5db81a30a56) (w 0xdfc085820280d7 0x20c4fe84bb009a 0x3f7c137815102aa 0x1ac277849906c2)) (q (w 0x10c0d18bb708fe 0x2c37e80272026 0x1bcc16580aa804f 0x9e78c80268087) (w 0x2e46d8406b81e6 0x614005804b0012 0x1ac31a87410f92 0x22044cf19004e))))) (q (q (q (q (w 0x5447ef80691e32 0x2edc00586fd0112 0x325a004c02700d6 0x1bf44dd8bb709a6) (w 0x9c004823108fe 0x125a004c04b00d6 0x2e37e815f0052 0x122013c4c70de9)) (q (w 0x231447c8707163e 0x139c3834029807e 0x23f447c88f511f6 0x6840c280471206) (w 0x57c24d824b02d2 0xbec025812f0dfa 0x3b401f83650ad6 0x404c0048d17056e))) (q (q (w 0x1ee416180208093 0x1c403a87910676 0x1ffc4b68f611c22 0x218c3f98a591052) (w 0xc54189844d10ca 0x23d42b987071da6 0x240c47c88db1312 0xadc076803f0092)) (q (w 0xbec025812f2026 0x2678c80091a2e 0x126a010c5c1039d 0x1704015403f8056) (w 0x1f6400c812a8093 0x388c095406b8502 0x170403580e105fa 0x2ac2c5911c80d7)))) (q (q (q (w 0x1bf4035849703aa 0x37466c406b8e4a 0x1c621f8cfd0bc6 0x64c0a383d503b1) (w 0x26ac0da800705ba 0x992003c01f1352 0x284424d407588ae 0x1bf427c80708113)) (q (w 0x1c615b87850ac6 0x3bca015c02b0925 0x77c058c2af016a 0x87c3b340b382d2) (w 0xc7c0418f3c817b 0x2dbc1f185fb063a 0xa62041cb6f0bfa 0x19c17e89ab06ca))) (q (q (w 0x1bf42bd81cf015e 0x26aa06bc1a30012 0x1c447c40e18166 0x42600488ac81e7) (w 0x1bf433e80e10ea5 0xddc62940e18346 0x2ef422787b71012 0x1a4447a88c5043e)) (q (w 0x249c3ac907711fa 0x284c43282b7072e 0x1ac438388630ffe 0x17240388b250012) (w 0x19c05782de8217 0x388c11f40678346 0xbfc1b2849b0b82 0x2437e80671356))))))) (q (q (q (q (q (q (w 0x3e1a033c0e10346 0x42c11c8067061e 0x2c9406b87070212 0xadc07080090d62) (w 0x12424b406780e2 0x38403384ef21b2 0xadc00486fd0346 0x19e1de80c88093)) (q (w 0x19a06bc5e70589 0x1c9422682890006 0x19e392907711fa 0x19c32080d70d31) (w 0x33c452c802510a2 0x23d42268bf901fa 0xaec15b8397115a 0x1d5c3ff88651052))) (q (q (w 0xa84392806103f6 0x2c9438388631426 0x9603880090d62 0xe001833b0191) (w 0x124038802511f1 0x19e5a88248804b 0x28242fd8ceb1339 0x326076903b04ba)) (q (w 0x180a06bc98d1411 0x4ac00c80d7026a 0x8e45b782dd0276 0x13bc00486fd0192) (w 0x1aa00cc0ed1356 0xc3c3468019083a 0x1c940048a330eb2 0x9407689ab09de)))) (q (q (q (w 0x124079857f056e 0x43c67589ae8033 0x28245a885fd0de2 0x1ac406d4049826e) (w 0x122035c00900e2 0x4dc2fe80d70bf2 0x64443879b00d6 0x1c401280ed1356)) (q (w 0x66481804b056e 0xdc1bb861b1055 0x1edc001878f1012 0x22ac5fc8c7312da) (w 0x2964493875d0eb2 0x218c4148a130ffe 0x3be4592870710ca 0x49422b84430d62))) (q (q (w 0xe0af87250156 0xadc1cb80090096 0x6403881d30576 0x2d2425040199206) (w 0x236c47a8aa111c6 0x56c61b830f0d1a 0x159c2b9875d0eb2 0xaca012c0710012)) (q (w 0x26ec657803782ea 0x30dc6d880498dfa 0x15cc15b87ff004a 0x1c1c00c88631426) (w 0x2403886b1164a 0x9439388da804b 0x202419e40258032 0x330441587b70bce))))) (q (q (q (q (w 0x88418a8f61089a 0x23e40fd88db11ea 0x1c9445682a100c2 0x218c50987ff004a) (w 0xe5c592870710ca 0x1c43588019056e 0x2401040258012 0x68c27786fd092e)) (q (w 0x12010c2b7004a 0x12440984b71eb6 0x30dc18787c303ea 0x1bf424b800b0eba) (w 0x68c86c836109de 0x23e2002c17d0af6 0x221c3cd88ad012e 0x240388019000a))) (q (q (w 0x1601082b7004a 0x1439381011001 0x13bc00c81a30016 0x19a002c2b7004a) (w 0x189a005c57b0afe 0x1a346d883831e9a 0x863928759186e 0x23e4010809b110d)) (q (w 0x94002800b115a 0x6415b800900e2 0x5ac6c440058096 0x1d7461b8c73061e) (w 0x2a844318a130ffe 0x3be459280030e0e 0x74c05586f30d62 0x12c22b815f0e4a)))) (q (q (q (w 0xe5c0048071000a 0xe4818019056e 0x22044ad400582c6 0x2e3bb8a4716b6) (w 0x660018071000a 0x291c71e84190f51 0xc3bb8329020a 0x39fc26040198032)) (q (w 0x3d465787730712 0x3d2a010c23501f2 0xd9c22089cb15aa 0x2ecc53780f70252) (w 0x29d4143832b05ce 0x1ddc52386a315ae 0x1c435888ad0dfa 0xc22b80211cee))) (q (q (w 0x36c400c80050012 0x281410b8baa8007 0x1a8c0058a7518be 0x12a002c77716b6) (w 0x1adc48440038006 0x10dc3d4400993ae 0xefc00588bd1c7a 0x660b382828017)) (q (w 0x64c0c5816503b1 0x9e45ff8ade8043 0x1264f38266804b 0x7c00c80af0fb1) (w 0x1240b481751356 0x1a0c14d40498316 0x163c03d841280c3 0x27cc39380fa80cf)))))) (q (q (q (q (q (w 0x32da035c06711c2 0x14ca038c44706ba 0x704553407b8e4e 0x41fc2138463028e) (w 0x111403c40978dfe 0x1bfc17d815880f3 0x118c0e087648137 0xbec04d907f012e)) (q (w 0x25e2fc86ff0466 0xe0c6b28cc70401 0x3260b289768137 0x23d4462823d1159) (w 0x404c47985c911fa 0x65c0e740d78006 0x3860c580db816a 0x8542ef81970181))) (q (q (w 0x1d3c3a5898501ba 0x73a060c7850316 0x29944d540dd81a6 0x1e145818bb50ea2) (w 0x3b62fc869b0cfa 0x23cc47a80251189 0x284c4c3897f14c2 0x9673b822b10c6)) (q (w 0x92079c0b70e0d 0x2a34079890300f6 0x1904001861701da 0x3d606b90130456) (w 0x2c0c0248d7f18ad 0x1d743ad857b0d1a 0x35c63b86e901ea 0x1a346d488f48093)))) (q (q (q (w 0x26ac059918504fe 0x23ec6068bb50ea2 0x218c5098049061e 0x404c11580f501e6) (w 0x1bb437580030f0a 0x12606b867d18ee 0x1e140c580b321e1 0x3e663b86eb0cfa)) (q (w 0x35c07c87250091 0x9a446d40499206 0x1e140c5827b0ea2 0x111c02240f98cfa) (w 0x35fc48b88cb1256 0x1d742bd80f9115a 0x284c3fb807b14c2 0x8ac73b8a8d10c6))) (q (q (w 0x240c80988650006 0xc07a80f30092 0x11606b90130456 0x1c21e811f0bbd) (w 0x73c41980af038e 0x1e140c5819301c2 0x30a003cc770dd6 0x12638384c30c1e)) (q (w 0x22b203dc7930335 0x1ec47988fd101a 0x1c94115804910ca 0x31dc0228003000e) (w 0x2452003cdb12026 0x31dc022863b0b32 0x1e0038e7d000e 0x3ef2024cbb30349))))) (q (q (q (q (w 0x840e7804904da 0x404c0c581650326 0x111c05640d78f0a 0x3bdc47988db115a) (w 0x284c4c380fb1a72 0x8ac30b856710c6 0x28404d40ad9cee 0x18ec44b89050402)) (q (w 0x1bbc70a40a18c7a 0x221404a827712fe 0x25673b822b0fda 0x28422382531055) (w 0x1c1c26180950ace 0x39dc1158567015a 0x35c001901300f6 0x1c54680451206))) (q (q (w 0x45c2b440079b62 0x19a4436878518fa 0x1e1434d85f901da 0x12c6d880070cfa) (w 0x34045da80ca800f 0xa5460a83a310d2 0x5cc6e58e810c56 0x1ba411c878514fe)) (q (w 0xc7c740404598ee 0x31dc3748a7f008a 0x274a022c00305d6 0x116022807b81de) (w 0x29fc31685fb114d 0x30421f86bf0d9a 0x5cc0c587850e96 0x3a0413682a2812b)))) (q (q (q (w 0x1ba43758a7f0c56 0xbac0c58173012a 0x114809818b0092 0x21413840958f0a) (w 0x34c37484c1042a 0x840f681cf04da 0x12404a81650326 0x1143c290130316)) (q (w 0x12602c86128043 0x111c2f480958442 0x22b446d86b1016e 0xc80988f311fa) (w 0x1c01080450ace 0x866d8800700f6 0x1162238539208d 0x843c285030385))) (q (q (w 0x1e0258db1000e 0x23e2010c2fb1815 0x1c2b9407b800e 0x26140578cfe8143) (w 0x1bfc023800d05f6 0x96437a400d82ca 0x2fa056c0470462 0x1b406640c182e6)) (q (w 0x218c4c382e900db 0xe2c04084b881a7 0x214740802d14e2 0x20c37480cd04c2) (w 0x1c1a041c8db0103 0x236c462806501a6 0xc37f800d015a 0x2bba042c165000e))))))))) (q (q (q (q (q (q (q (q (w 0x5148a7406d80da 0x5bc11080cd950a 0x1b446280810106 0x15ec3ab869312da) (w 0x23f42f485890b0e 0x261c43287e1115a 0x136c358870710c6 0x5141c2406d91e6)) (q (w 0x87c4b6882b150a 0x35e3f085e9062e 0x5bc2a684490351 0x35c46280810106) (w 0x212c509806d16ca 0x22b4383886510c6 0x136c2f480850d62 0xc47985c911fa))) (q (q (w 0x16242c3857b000e 0x36c4050816500f6 0x1b42bf807a80db 0xa5c06086b080db) (w 0x1bd406f817c80f7 0x59437f8231015a 0x4a440e860c8103 0x20c0be817b01be)) (q (w 0x1d64187868d0102 0x1c001872303fa 0x20aa041c16500da 0x1ac4456821f019a) (w 0x1e44b688f5001a 0x249c61b8bfd0d22 0x218c3f08a130eb2 0x23e400188f310ca)))) (q (q (q (w 0x23f42f485c9000e 0x136c0369101118a 0x1c47c800311e6 0x27404785c6801b) (w 0x8bc116863b066e 0x20ac29f896d0636 0x11144558cb31822 0x249c3ff8a1909b6)) (q (w 0x3d7447840799426 0x20455081730c76 0x1a4403c88f50106 0x7f43ac830f0d1a) (w 0x218c4358a131076 0xc479806d10ca 0x17a42e4800711f2 0x1e6006827311fa))) (q (q (w 0x18f4383807b1125 0x136c0068079056e 0x1c00188f311f2 0x1cc04e400d9b62) (w 0x24c26d814f0b86 0x23cc47c88fd0066 0x20a4509883b124e 0x2194431886b1432)) (q (w 0x1c9403680070006 0x3d0c8804079801a 0xc64029407b861e 0x10c407588db1022) (w 0x171430882fb0776 0x26d466d850f0b86 0x212c41d847100e2 0x31440d87bb1052))))) (q (q (q (q (w 0x28cc44388851116 0xa5c35886ff00f6 0x18f447d87071126 0x18c426d863b0bd2) (w 0x23e447e8033088e 0x34392807911e6 0x240c003800300da 0xb1c56f400d8096)) (q (w 0x175c36f8cc117fe 0x160c53d80670ebe 0x14b45964033888a 0x44a029c4471466) (w 0x9bc016900b102a 0x6dc0ee81b3065a 0x7140d78061053a 0x3f7c68b90d10362))) (q (q (w 0x270c156866902d2 0x1c34d85f90522 0x36c437f800d0cfa 0x298c0d8801880c3) (w 0xa744d489ab05be 0xab40588d37085a 0x1a6c2fc866702d2 0x237200cc00d0cfa)) (q (w 0xcc31d88e10202 0x190467b87271186 0x231406988da8067 0x30dc012857b02ca) (w 0x644798a8d0066 0x284c00686410c2e 0x1c1c43187ff130e 0xc00380610d62)))) (q (q (q (w 0x1f200cc9031b62 0x6426f8f790202 0x6f4003800d0006 0x6426f8f790202) (w 0x6600680070006 0x7c0bf81b10515 0x59c18f81b9005a 0x26ac3ec82df05c6)) (q (w 0x59a012c7830472 0x6740b480b319f2 0x9633e80b1004a 0x1bfc0c381ab21a1) (w 0x140c3338aa102d2 0x36c433e869b0bf2 0x1c00c802511b6 0x22a00cc04b001a))) (q (q (w 0x288c43288f51052 0x36c2012cf790e0e 0x1c0018025012e 0x383429582fb0032) (w 0x240c032800d0cfa 0x3a0a012c04b11b6 0x111c318852d00e6 0x1c1c43188f311f2)) (q (w 0x190459191150e4a 0xce02589030456 0x15fc02986071939 0x23cc22388f9118a) (w 0x12c8468903222a 0x1c0018033004a 0x224a003c019001a 0x18c431e88fb0a06)))))) (q (q (q (q (q (w 0x1e0258007001a 0x152006c00311e5 0x844c28fdd01b2 0x44437f82fb0466) (w 0x224c0028db08033 0x6480980070c7a 0x98a00cc0070eee 0x8c400380030642)) (q (w 0x23c40058db08043 0x1c3bb81ad0c76 0x6680980190042 0x12c00c803b000d) (w 0x402c00e900e8033 0x1ddc14f402199d6 0x1de40048240804b 0xce1dc88948013))) (q (q (w 0x36c4003800901fe 0x2a2441540098096 0x1ac4456870710ca 0x1c3aa81ff0032) (w 0x52c5ad40538006 0x1c02985e5077e 0x15639488fc80a7 0x14e003892d00a6)) (q (w 0xa1c53780f71129 0x1a8c0128005091a 0x14c0048777077e 0x942b34005800e) (w 0xc020800480a7 0x2f441540058012 0x1ac43838865164e 0x39da02ac1ff00aa)))) (q (q (q (w 0x2194593882b004a 0x3422386b10e0e 0x64456800500aa 0x1c49680030eaa) (w 0x1d54001805500a6 0x6400388ad125a 0xc0049115000a 0x3602d8d4e800b)) (q (w 0x16003803b0009 0x4146c0800b1129 0x243bb81ad0d46 0x2f3c005c007000a) (w 0x8dc20540258006 0x43bc473852d029e 0x20ac11090ed044a 0x2c9c0a1857b0ace))) (q (q (w 0x111c01d81ad0652 0x22b450c892d008a 0x219400280070032 0x2c38388630ffe) (w 0x9400480190d62 0x12c00480030082 0x163e582108007 0xda003cbe31351)) (q (w 0x14ac0e7400982be 0x6622b80268017 0x122012c4f90769 0xc017402789c6) (w 0x88c1128d24805f 0xde017802700ae 0xda022c0031201 0x23f464984450bd2))))) (q (q (q (q (w 0x2864022814d11ea 0x1ac438388651486 0x12645688f3016e 0x32bc03f8307051d) (w 0x1e741be8179025a 0x1a6c2fc8627141a 0x1140008039112a 0x1ac438388650a06)) (q (w 0x12c02488ad016e 0x11d40ae80368073 0x286402c8d9518ea 0x1e9c38388650fc2) (w 0x290c1868549006f 0x1c1c17882f310ca 0x18246a0404990ea 0x231410f838511ea))) (q (q (w 0x2dc38388650fc2 0xbc45680390456 0x3a9201cc04b11e6 0x1392029c03901de) (w 0xdc18640558006 0xbcc52189eb0ffa 0x2bac43a886505e2 0x1540179055054e)) (q (w 0x225201bc0ef1206 0x1ed407780370a06 0xe407780c300a6 0x14e0c980c8806f) (w 0x415431d8eaf115e 0x3a9202ac003117e 0x219452180550202 0x230445884e30e0e)))) (q (q (q (w 0x15601b822b0072 0x111c0c9897709c9 0x41d410f80270886 0x15e017800311ae) (w 0x8ac02b90550091 0xdc01c84e3005e 0x734005404980aa 0x118c10484791952)) (q (w 0x28645b987c7198e 0x229443283ab054a 0x244c02c863f1abe 0xc080869b144a) (w 0x1e9c2a484788017 0x9c2258c750292 0x1bd410e8b310c12 0x7dc6f88d9502ca))) (q (q (w 0x286452187e11ace 0x164115870710ca 0x24400585f9005e 0x30c02a80370456) (w 0xc01c80490202 0x252005c04b11e6 0xbc83a88ed054e 0x17a401340378006)) (q (w 0xbc2238d4311d2 0xdc007822b1cee 0x1dfc107803b115a 0x2da013c92d088e) (w 0xde3bf86a30ae2 0x2c01b802711e5 0xc018400b8096 0x2e0058db0804f))))))) (q (q (q (q (q (q (w 0xc60578c0f0161 0x32005c00b0095 0x1b842f685eb05da 0x8946928132801b) (w 0x290c6f8814d0446 0x1c1c4328a190202 0x23d201bc02f0006 0x40401b800d1a82)) (q (w 0x1147bb814d20aa 0x1f845218a19115a 0xbc005870710ca 0x23cc00580411b62) (w 0x2e02589d30d62 0x3a02006c43f0b3d 0x9201bca091d46 0x343344025887e))) (q (q (w 0x28242778004801b 0xdc04d400584ba 0x13e421f8ae5020e 0x22ac4938ade806f) (w 0x11342c58da914b2 0xe601787ff1426 0xc343e5852b03a9 0x9742778a090c1e)) (q (w 0x126017849f0202 0x185c47a82270071 0x101a02ac6730073 0x11346d48d7f01fa) (w 0x23d4113853b0072 0x1ffc50980550e66 0x290c01781f7127a 0xe401b89d28073)))) (q (q (q (w 0x2c940a040398016 0x12474c866680ab 0x1a6c367842b00aa 0x103403786710bf2) (w 0x290c41d80390132 0x2c432886310d6 0xc02282eb115a 0x81468d86d28073)) (q (w 0x3a0410183fb086e 0x10543e582110932 0x4dc5a88a090c1e 0x15600184570202) (w 0xe402bc2270e0d 0x16401b88f080b3 0x16631d82eb0016 0x16405482131649))) (q (q (w 0xe617580390e0e 0x25240118a4517c9 0x240a011c00312ba 0x13bc02a40398072) (w 0x201c42f835e80ab 0xf9c02887ab0b06 0x2bec415405181a2 0xbc0a28609048e)) (q (w 0x1054106817c80b3 0x9745a883831412 0x1b4c0bb8e9280b7 0x1a6c334843f04fe) (w 0x71c01540618bf2 0x3a0453f82a50dd2 0x2b940af818101b6 0xae28184f9087e))))) (q (q (q (q (w 0x19e0cb83a30bb5 0x29fc37480150421 0x140c65780671d02 0x2b940c0815f02e6) (w 0x176a00ac4f9087e 0x19e0c0815f01ba 0xb43388f2b20a9 0x15ec0cb819517ee)) (q (w 0x10fc00a8a8d00ce 0x2c81e89d309f2 0xe7488185ce802b 0x29405d819f06d2) (w 0x35943698abf0056 0x6540168171042e 0x3a0427c843f00ce 0x2c0af818101b6))) (q (q (w 0x1e9a00ac01513a6 0x439c2f4861500b2 0x23d447c88fd00a2 0x4154186887505e6) (w 0x20ec43187ff1082 0x219452181f710d6 0xae0178b250e0e 0x73c02f87eb0099)) (q (w 0xa7401a842d0376 0x1a6c2fc815f0236 0xb9c85b40098012 0x21d40dd828b015e) (w 0x1c0048671181e 0x236c01585f90d36 0x2c9438388650002 0x57c235839700b6)))) (q (q (q (w 0x26400589d3005e 0xe44568045002a 0x6481800305d6 0x24c2003c58b13e9) (w 0x26001877f00ea 0x113487f88630fcd 0x24b410788ed0012 0xc01d895520ea)) (q (w 0x43fc10f82848013 0x1c1c43288631056 0x1354498808d089a 0x9c004863b1226) (w 0x1a8c01d907512aa 0x4456892d0016 0x2004c02f0006 0xec03740158066))) (q (q (w 0x27c44e4027925a 0x22b400a863d004e 0x241a00ac0090002 0x1b5c21f8dab0f8e) (w 0x3b1422682190da2 0x182424b84990f76 0x1f8c6a989f1009e 0x864345402b805e)) (q (w 0x10fc13f801b0dae 0x1c1c261802b11ba 0x39dc2d288790f36 0x415400782c90156) (w 0xec107877f0796 0x54456892d0d46 0x2c00080090c76 0x1354054400f8006)))))) (q (q (q (q (q (w 0x21e43cd8707164a 0x400586a3004e 0x23ec0048015001e 0x19fc05940018c62) (w 0xbc39a4009837e 0x3e01787328017 0x194200ac0030131 0xbc5de4027805e)) (q (w 0xce0178c368057 0x35ba01ac02f10e9 0xbc77b4039805e 0x1460018afc809f) (w 0x249a02cc00312f9 0xbc276405f805e 0x1be017835480db 0x42017c02f0451))) (q (q (w 0x15402d40038006 0x15628181268023 0x7a000c0010095 0x12a038c1bb037e) (w 0x392000c0010d62 0xb2039c58f062a 0x246a016c0db051a 0x1d65f2800f0a6e)) (q (w 0x338a03cc2450001 0x1ee0008701037e 0x55c0a98ec50599 0x13e41d3407d8002) (w 0x290c03a40818002 0x3d3412e407590ca 0xe7c1cc84988107 0xdf47a380ab030a)))) (q (q (q (w 0x28345b9879d02f2 0x1c042fc869b0a06 0x1a4400b40858002 0x15cc028854500be) (w 0x236c177890311f2 0x415400588fd01a2 0x284c41d80851fde 0x2194431886b1486)) (q (w 0xe5c0418b250e0e 0x1c1a005c0151b62 0x40400bc03d0392 0x146000800b1b62) (w 0x447c2fc869b00a9 0x2194521806d0ce2 0x2c0288b250e0e 0x8a005c0151b62))) (q (q (w 0x354509805b0066 0xc242bd905510e6 0x40405c804900d2 0x36c4380800b16a2) (w 0x15cc01940238002 0x2c9438388631426 0x2c01180339206 0x400b8db08047)) (q (w 0xcc0118db10202 0x20c020400b8016 0x21e43cd8707164a 0x2c496813f081a) (w 0x1c1a00bc0791b62 0x29c2c0402380ea 0x1c1c59289dd056a 0x415420688790f36))))) (q (q (q (q (w 0x2c01d892d1b62 0x8a00bc001002e 0xec496803d20aa 0x36c400580170002) (w 0x5cc15580be8017 0x47410340178002 0x10fc6dc8cfd0bc6 0x52c5e3403389f2)) (q (w 0x2d3c1d1820b0bb6 0x10fc04085fd02f2 0x10600084f90462 0x3b7c37a86210da5) (w 0x3b1423e848f22ca 0x943f881e30082 0x10fc38084f90026 0x10600080170462))) (q (q (w 0x73c02680e3181d 0x59c0cb81cd00c2 0xdf403f80170462 0x5e42fc827516e6) (w 0x322a024c001141a 0x19c4006404d8a6e 0x1a6c024804d001e 0x3602080170bf2)) (q (w 0x17c34981a700dd 0x23cc03984450646 0x212c46d82ef11ea 0x1c1c43288631426) (w 0x126481803501a2 0x41547f7804d11fa 0x290c00b80ef001a 0x10401e870710ca)))) (q (q (q (w 0x360008db10016 0x3b148b28edf0499 0x1a6c1528081030a 0x13e45728fdf0e02) (w 0xe82020c001087e 0x3a0409e821903c2 0x131c03e80a302da 0x125c2978081032e)) (q (w 0x1c040af818100ce 0x10fc27c8ae51fbe 0x1e6c02b404d8002 0x25fc4814051910e) (w 0x15e152808080ab 0x3b7c2638aab0309 0x55c10c86d303c2 0x15434680571d8a))) (q (q (w 0x1c04006803700a2 0x10fc27c8ae51fbe 0x1560008db10016 0x57c2978c0f00c1) (w 0x3c8a02dc00109f2 0x14bc506811503e2 0x13e4572867f181e 0x434d85f9087e)) (q (w 0xd202dc05b00c2 0x120402182e709ae 0x942c086f51df2 0x3f7c3808013014e) (w 0x415421f84f915ca 0x2c006805500b6 0x19a2009c0011b62 0x86434d85f9142a)))))))) (q (q (q (q (q (w 0x2c21f8db1049a 0x2c0298048804b 0x46d88013007a 0x23f45218fef00b2) (w 0x10e01e870710ca 0x4c6d8802520aa 0x1ac48b40258002 0x9f40fc804f0056)) (q (w 0x25fc43188c5130e 0x3c401e80510e0e 0x36c430b86410202 0x4009800d151a) (w 0x94006c6710086 0x9600080131b62 0x23f45218049001d 0x14c82a870710ca))) (q (q (w 0xf4012800b00c2 0x3e0008db10026 0x3c52180591fdd 0x18401e870710ca) (w 0x36c401280130016 0x36c4009800d0002 0x2b24065400d8002 0x79c4ab832b0206)) (q (w 0x1b5c2ea89470436 0xee40b0809b04fe 0x3401d86a30efe 0x46d8800b087e) (w 0x421c000400b93a6 0x2e0058044801b 0x2e401b830901a9 0x10fc5728fdf0e02)))) (q (q (q (w 0x2007c00109f2 0x36c400582a904b6 0x43475a88de8027 0x5c7a18a210662) (w 0x2c6d882a90002 0x17400040138026 0x4c032800a804b 0xaa42ea8db08027)) (q (w 0x4005801300ca 0x15ec5a1400b93a6 0x1b3c073852b0d1a 0xc433f81690166) (w 0xb9c6e3843b0016 0xac2009c0010016 0x1f643008dc70cfe 0x9414e402b8382))) (q (q (w 0x198c33281750cba 0x298c19980e7021a 0x4c4918d7914be 0x2c018823302ce) (w 0x2c018802b0002 0xc401540138002 0x29147f7402b8002 0x5a407440378e0e)) (q (w 0xb60b381df005a 0x436c018802b0306 0xb2021c0010466 0x411980310056) (w 0x1c04000402b8306 0x1261558000805b 0x2027c1530001 0xbdc000405185f2))))) (q (q (q (q (w 0x156119800080a7 0x202dc26b0001 0x97c000405d84de 0x186031800080bf) (w 0x2031ca5f0001 0x3f2400040679b8e 0x1ae86d800080d3 0x2036c07905e9)) (q (w 0x248c000401d803a 0xf601e800080df 0x2039c1190001 0x11c0004075830a) (w 0x1e62638000808f 0x203fc3a70001 0x4e4000408584a2 0x6600c80008117))) (q (q (w 0x1bd2000c0210001 0x86016805502be 0x1c40af802d0111 0x1fea00ec02d003a) (w 0x7c16f80610376 0x1ac004803100ce 0x57c00580550086 0x1bc707808a8087)) (q (w 0x57c004803100ce 0x212004c02d00aa 0x17e40168457008e 0x17ec0e3801c80d7) (w 0x1540108019008e 0x2200cc457005a 0x1002004c00b0086 0x184051801f0902)))) (q (q (q (w 0x7a402e905b0d7a 0x1c47a401d8066 0xfa003c903118a 0x11c03c85fb038e) (w 0x360af802d001a 0x1ec2fd80670001 0x11c01080831412 0x57c005802d0032)) (q (w 0x1cc0df80668003 0xb4024800d16de 0x33c015400d82be 0xac02980550062) (w 0xae03080688033 0x10ec24c85d300e9 0x13bc22b802d06ca 0xccc08680248063))) (q (q (w 0x264c6bc806306c2 0xc4033801f01b2 0xb4005805503ae 0xa2012c4ef08ae) (w 0x298c0e7403180ca 0xfe02a8d7900c6 0x36c400580790041 0xe940c886d68043)) (q (w 0x125c02d805d0936 0xfc05a8e810042 0x54592803505ce 0x36c40058055009a) (w 0x274c032815f005a 0x3482a80010a56 0x860058db10012 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,8634116676221787906138),(1,140203437547703),(2,1040452474631790793),(3,12618716978382644387931),(4,129206911443034),(5,1523833),(6,70730683802587397782577242),(7,8523409190181767028918),(8,628943363688165660536836849833),(9,5192925803106592914912199897456730),(10,17249059040),(11,127007083389097),(12,129207717290074),(13,1153045214162231501),(14,57450468680033978961776707294011000237663947082679686548174667096858566090843),(16,76774648619681417486114906),(17,554661215280520951863102341176),(18,628938527578995764959368200313),(19,13355929156955920744490),(20,8265105215405815455800),(21,9002970486853627838621),(22,2007253),(23,1878059873988960291),(24,1008923976489967707),(25,5192925800084979486312900435976283),(26,4612231013361833705528),(27,8633639242976119685176),(28,1878054926387961875),(29,2089195),(30,15503884377),(31,628940038625531274757873549402),(32,8671010169866765803689),(34,124),(37,120),(38,8523409189081449832538),(39,11342749859),(40,12685107357),(41,12685107373),(42,1532083),(43,71939609676263366441115817),(44,14227841115),(45,1098981675520901268),(46,1098981675118133396),(47,12685090965),(50,1491001),(51,13691756731),(53,1058472920455225522),(54,342307110677479452),(58,117111008805013),(60,127008828465301),(62,8302007727798141362332),(63,990910679573143714),(64,1013430876733251746),(67,129208120172665),(84,15034024025),(85,14295916706),(90,102815008776282),(99,14362935385),(120,1925246),(131,1040449724912836771),(178,14430134362),(227,873801142919979098),(235,73752592536779442850463906),(244,1053955576127045723),(263,17114603707),(346,9408879927317589729449),(348,123158725075040),(365,127006882160798),(373,1376377),(388,8523364153085176234147),(485,140203236073635),(586,990910679573102740),(641,129208119910569),(646,71334740884036637108551881),(1023,3383639),(1029,3763473600595984924690),(1061,3416427),(1174,2089050),(1257,1638521),(1394,8523368656685273522371),(1426,123159664599129),(1438,140203236311206),(1704,36573253062157757671997462),(1752,1884281),(1890,123709890928812),(2090,15704498285),(2093,8338770589565932830883),(2176,206720400826456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2457642 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xdc592804d018d 0x400680650042 0x66d8800b0012 0x5c03280410051) (w 0xac00f40099b62 0x416c01986bd0a1a 0x13c0b686a503d2 0x20402b8ae50bfa)) (q (w 0x2401884f9087e 0x36c40058005002e 0x44e9852b005a 0x1540358008800b) (w 0x92004cdb10016 0x2c9400883090432 0x662006cdb1002e 0x15c02f816d0d8a))) (q (q (w 0x158403e849503ae 0x14c02883650036 0xb46d8800b00ce 0x5b4352801c8023) (w 0x1fc02b85fd009e 0x2b94016800b00aa 0x6e0088db1087e 0x1e403a816d20b5)) (q (w 0x1594762807d00ba 0x10fc57280110036 0xdc261800d001e 0x15400b80650012) (w 0x40168db10016 0x4a000c9d3000a 0x6428189d3002a 0x166d8800b01e2)))) (q (q (q (w 0xfc05a82db038d 0x2c0b281070706 0x9a004cdb1002e 0xbc6a880391016) (w 0x1dc22285e903a2 0x231447a88fd00da 0x36c430b800b0576 0x212c82a803501a2)) (q (w 0xdc2a4910110ca 0xb9c00488f300ca 0x19401b80350a56 0x401e8397002e) (w 0x274c00290551b62 0x218c3ff8006800b 0x21c6d8803d2202 0x146d880010a06))) (q (q (w 0x19402c8036800f 0x274a004cdb1007a 0x140038009002e 0x2cf2000cdb10002) (w 0x16c02e839b0312 0x14ac173807f0936 0x2c9403c8037006a 0xb405582b50dea)) (q (w 0x415410783cb00aa 0x401d800300ca 0x8a002c00b1b62 0xda003cdb1007a) (w 0x1415c80a90a62 0x41540018065000e 0x4496820f0076 0x12c02282eb0016))))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h50 h52 h58 h59 h64 h76 h96 h114 h120 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u12 := (R (R (R Z4019 u32 32) u76 76) u96 96)
  have good : Claims4 f s2457642 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1144 71),Z1952,(R u121 Z2532 121)⟩,⟨⟨Z513,Z3880,Z513,Z513⟩,Z1350,Z2152,(R u120 Z2783 120)⟩,⟨⟨(R u71 Z717 71),(R (R Z4100 u32 32) u96 96),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1525,(R Z2271 u76 76),(R u121 Z2982 121)⟩,⟨(R Z950 u67 67),Z1778,Z2387,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3716,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1223 57),(R u71 Z2000 71),Z2632⟩,⟨⟨(R Z601 u5 5),Z4043,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u12 Z1385 12),Z2183,(R u120 Z2836 120)⟩,⟨⟨(R (R (R Z790 u72 72) u76 76) u96 96),Z4120,(R (R (R Z790 u72 72) u76 76) u96 96),(R (R (R Z790 u72 72) u76 76) u96 96)⟩,Z1573,(R Z2323 u125 125),(R u57 Z3112 57)⟩,⟨(R Z1003 u116 116),Z1832,Z2418,Z3339⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3776,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1261 121),(R Z2059 u72 72),Z2700⟩,⟨⟨Z633,Z4062,Z633,Z633⟩,Z1433,(R Z2222 u123 123),(R u120 Z2889 120)⟩,⟨⟨Z847,Z4141,Z847,Z847⟩,(R u65 Z1670 65),Z2341,Z3198⟩,⟨Z1048,Z1880,Z2439,Z3432⟩⟩,⟨⟨⟨Z457,Z3854,Z457,Z457⟩,Z1308,(R u121 Z2104 121),Z2739⟩,⟨⟨(R u70 Z676 70),Z4080,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),(R u12 Z2238 12),(R u57 Z2926 57)⟩,⟨Z907,Z1721,Z2366,(R Z3237 u59 59)⟩,⟨(R u70 Z1093 70),(R u6 Z1915 6),Z2486,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1152 71),(R u7 Z1968 7),(R u52 (R u50 Z2545 50) 52)⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z3884,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,Z1360,Z2158,(R u120 Z2794 120)⟩,⟨⟨(R u71 Z726 71),Z4104,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1530 u96 96),Z2276,Z3090⟩,⟨Z979,Z1786,Z2392,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3733,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1231 57),Z2005,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z610,Z4048,Z610,Z610⟩,(R u12 Z1395 12),(R Z2194 u59 59),(R u120 Z2840 120)⟩,⟨⟨(R u1 Z804 1),Z4124,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1579,(R Z2328 u125 125),(R u57 Z3122 57)⟩,⟨Z1022,Z1840,Z2422,Z3373⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3801,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1291 u58 58),(R u57 Z2072 57),Z2721⟩,⟨⟨(R u6 Z642 6),Z4066,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1453,Z2226,(R u120 Z2899 120)⟩,⟨⟨(R u50 Z858 50),Z4146,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u65 Z1679 65),Z2346,Z3204⟩,⟨(R Z1055 u69 69),Z1886,Z2462,Z3443⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3861,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1317,Z2112,(R Z2748 u125 125)⟩,⟨⟨Z686,Z4085,Z686,Z686⟩,Z1486,(R u12 Z2242 12),(R u121 Z2932 121)⟩,⟨Z925,(R (R Z1743 u66 66) u114 114),Z2371,Z3257⟩,⟨(R u70 Z1100 70),(R u6 Z1924 6),(R u57 (R u50 Z2493 50) 57),Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3689,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1158,(R u7 Z1977 7),(R u52 (R u50 Z2553 50) 52)⟩,⟨⟨(R u12 Z532 12),Z4034,(R u12 Z532 12),(R u12 Z532 12)⟩,(R Z1372 u123 123),Z2162,Z2820⟩,⟨⟨(R u71 Z732 71),Z4110,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1547,Z2299,(R (R Z3099 u116 116) u123 123)⟩,⟨Z988,(R Z1796 u67 67),Z2409,Z3320⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3746,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1246 121),(R (R Z2034 u8 8) u56 56),(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨Z618,Z4052,Z618,Z618⟩,Z1416,Z2201,Z2845⟩,⟨⟨(R u65 Z828 65),Z4130,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1584 u96 96),Z2332,Z3178⟩,⟨Z1032,(R Z1849 u116 116),Z2429,Z3380⟩⟩,⟨⟨⟨(R u12 Z424 12),Z3824,(R u12 Z424 12),(R u12 Z424 12)⟩,Z1296,(R u57 Z2080 57),Z2725⟩,⟨⟨(R u6 Z653 6),Z4071,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1460,(R u12 Z2230 12),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z872,Z4157,Z872,Z872⟩,(R u65 Z1685 65),Z2357,(R Z3208 u125 125)⟩,⟨(R u6 Z1065 6),Z1895,Z2469,Z3489⟩⟩,⟨⟨⟨(R u12 Z478 12),Z3868,(R u12 Z478 12),(R u12 Z478 12)⟩,Z1321,(R Z2138 u58 58),Z2753⟩,⟨⟨(R u7 Z695 7),(R (R Z4090 u32 32) u96 96),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1499,Z2252,(R u121 Z2943 121)⟩,⟨Z931,Z1754,Z2377,(R Z3262 u123 123)⟩,⟨Z1110,(R u70 Z1940 70),(R u57 Z2502 57),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3708,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u120 Z1202 120),(R u71 Z1993 71),(R u52 Z2600 52)⟩,⟨⟨Z580,Z4038,Z580,Z580⟩,(R u12 Z1378 12),Z2167,(R Z2829 u56 56)⟩,⟨⟨(R u12 Z752 12),Z4114,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1553,Z2306,(R (R Z3103 u116 116) u123 123)⟩,⟨(R Z999 u116 116),Z1826,Z2413,Z3331⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3760,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u121 Z1255 121),(R u120 Z2045 120),(R u52 Z2657 52)⟩,⟨⟨(R Z627 u69 69),Z4057,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1427 u76 76) u96 96),(R Z2217 u123 123),Z2850⟩,⟨⟨(R u65 Z835 65),Z4135,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1647 1),Z2336,(R Z3183 u58 58)⟩,⟨Z1039,Z1860,Z2433,Z3386⟩⟩,⟨⟨⟨(R u12 Z437 12),Z3837,(R u12 Z437 12),(R u12 Z437 12)⟩,Z1301,(R u121 Z2096 121),Z2732⟩,⟨⟨(R u70 Z668 70),Z4076,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,Z2234,(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4165,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1704,Z2361,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u6 Z1077 6),(R Z1904 u69 69),Z2482,Z3522⟩⟩,⟨⟨⟨Z490,Z3876,Z490,Z490⟩,(R Z1345 u59 59),(R Z2143 u58 58),(R u50 Z2770 50)⟩,⟨⟨(R u7 Z703 7),(R (R Z4094 u32 32) u96 96),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1513,Z2260,(R u121 Z2975 121)⟩,⟨Z939,Z1773,Z2381,Z3293⟩,⟨(R u7 Z1129 7),(R u70 Z1947 70),(R u121 Z2525 121),Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1146 71),Z1958,(R Z2537 u114 114)⟩,⟨⟨Z516,Z3881,Z516,Z516⟩,Z1353,Z2154,Z2787⟩,⟨⟨(R u71 Z720 71),(R (R Z4101 u32 32) u96 96),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1526,(R Z2273 u76 76),(R Z2998 u114 114)⟩,⟨Z951,Z1780,Z2388,Z3302⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3718,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1225 57),(R u71 Z2002 71),Z2633⟩,⟨⟨(R Z602 u5 5),Z4045,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u12 Z1389 12),Z2185,(R u120 Z2837 120)⟩,⟨⟨(R (R (R Z791 u72 72) u76 76) u96 96),Z4121,(R (R (R Z791 u72 72) u76 76) u96 96),(R (R (R Z791 u72 72) u76 76) u96 96)⟩,Z1575,(R Z2325 u125 125),(R u57 Z3116 57)⟩,⟨Z1004,Z1834,Z2419,Z3341⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3778,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1263,Z2064,Z2706⟩,⟨⟨(R u6 Z635 6),Z4063,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1440,Z2223,(R u120 Z2893 120)⟩,⟨⟨(R u50 Z849 50),Z4142,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u65 Z1673 65),Z2342,Z3199⟩,⟨(R Z1051 u69 69),Z1881,(R Z2456 u64 64),Z3434⟩⟩,⟨⟨⟨Z466,Z3858,Z466,Z466⟩,Z1309,(R u121 Z2106 121),Z2742⟩,⟨⟨(R u70 Z677 70),Z4081,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1479 u125 125),(R u12 Z2239 12),(R u57 Z2927 57)⟩,⟨Z913,Z1724,Z2367,Z3245⟩,⟨(R u70 Z1095 70),(R u6 Z1918 6),Z2487,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1153 71),(R u7 Z1971 7),(R u50 Z2547 50)⟩,⟨⟨(R (R Z524 u67 67) u76 76),Z3885,(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,Z1365,Z2159,(R Z2804 u114 114)⟩,⟨⟨(R u71 Z727 71),Z4105,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1531 u96 96),Z2278,Z3091⟩,⟨Z980,Z1789,Z2394,Z3317⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3735,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1232 57),Z2011,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z612,Z4049,Z612,Z612⟩,Z1403,(R Z2195 u59 59),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z821 65),Z4126,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1581 u96 96),Z2329,(R u57 Z3123 57)⟩,⟨(R Z1025 u5 5),Z1843,Z2424,Z3375⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3803,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1292 u58 58),(R u57 Z2074 57),Z2722⟩,⟨⟨(R u6 Z647 6),Z4067,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1456,(R u12 Z2227 12),(R u120 Z2900 120)⟩,⟨⟨(R u50 Z860 50),Z4153,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u65 Z1681 65),Z2348,(R Z3205 u125 125)⟩,⟨(R Z1056 u69 69),Z1889,Z2464,Z3445⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3863,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,Z1318,Z2117,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z688 7),Z4087,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1487,(R u12 Z2243 12),(R u121 Z2933 121)⟩,⟨Z926,(R (R Z1744 u66 66) u114 114),Z2372,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u70 Z1102 70),(R u6 Z1925 6),(R u57 (R u50 Z2496 50) 57),Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3690,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u7 Z1978 7),(R u52 (R u50 Z2557 50) 52)⟩,⟨⟨(R u12 Z548 12),(R (R Z4035 u32 32) u96 96),(R u12 Z548 12),(R u12 Z548 12)⟩,(R Z1373 u123 123),Z2164,Z2821⟩,⟨⟨Z735,Z4111,Z735,Z735⟩,Z1549,Z2300,(R (R Z3100 u116 116) u123 123)⟩,⟨Z989,(R Z1797 u67 67),Z2410,Z3321⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3756,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1249 121),Z2038,(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨Z619,Z4053,Z619,Z619⟩,(R (R Z1422 u76 76) u96 96),Z2203,Z2846⟩,⟨⟨(R u65 Z830 65),Z4131,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1585 u96 96),Z2333,(R (R Z3179 u58 58) u64 64)⟩,⟨Z1034,(R Z1850 u116 116),Z2430,Z3382⟩⟩,⟨⟨⟨Z431,Z3830,Z431,Z431⟩,Z1297,(R u57 Z2081 57),Z2726⟩,⟨⟨(R u70 Z661 70),Z4072,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1462,Z2231,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z873,Z4159,Z873,Z873⟩,Z1687,Z2358,(R Z3209 u125 125)⟩,⟨(R u6 Z1067 6),(R Z1900 u69 69),Z2472,Z3500⟩⟩,⟨⟨⟨(R u12 Z480 12),Z3873,(R u12 Z480 12),(R u12 Z480 12)⟩,Z1322,(R Z2140 u58 58),(R u50 Z2758 50)⟩,⟨⟨(R u7 Z697 7),(R (R Z4091 u32 32) u96 96),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1500,Z2254,(R u121 Z2944 121)⟩,⟨Z933,Z1760,Z2378,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z1122 7),(R u70 Z1941 70),(R u57 Z2503 57),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3710,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1210 u72 72) u96 96),(R u71 Z1994 71),Z2606⟩,⟨⟨Z590,Z4039,Z590,Z590⟩,Z1379,Z2168,(R u120 Z2833 120)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4115,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,(R Z1555 u32 32),Z2307,(R u57 Z3106 57)⟩,⟨(R Z1000 u116 116),Z1827,Z2414,Z3333⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3762,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1257 121),(R u120 Z2049 120),(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨(R Z628 u69 69),Z4058,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,(R Z2219 u123 123),Z2858⟩,⟨⟨(R u65 Z837 65),Z4137,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1653 1),Z2337,(R (R Z3184 u58 58) u64 64)⟩,⟨Z1041,Z1866,Z2434,Z3388⟩⟩,⟨⟨⟨Z440,Z3839,Z440,Z440⟩,Z1303,(R u121 Z2098 121),Z2733⟩,⟨⟨(R u70 Z670 70),(R (R Z4077 u32 32) u96 96),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1471,Z2235,(R u57 Z2923 57)⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4166,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,(R u50 Z1707 50),Z2362,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u70 Z1086 70),(R u6 Z1909 6),Z2483,Z3524⟩⟩,⟨⟨⟨Z493,Z3877,Z493,Z493⟩,(R Z1346 u59 59),Z2147,(R u50 Z2771 50)⟩,⟨⟨(R u7 Z704 7),(R (R Z4096 u32 32) u96 96),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1514,Z2261,(R u121 Z2976 121)⟩,⟨Z942,Z1774,Z2382,(R u120 Z3295 120)⟩,⟨(R u7 Z1130 7),(R u70 Z1949 70),(R u121 Z2528 121),Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3632,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1148 71),(R u7 Z1965 7),(R u52 (R u50 Z2542 50) 52)⟩,⟨⟨Z519,Z3882,Z519,Z519⟩,Z1354,Z2155,Z2788⟩,⟨⟨(R u71 Z721 71),Z4102,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1528 u96 96),(R Z2274 u76 76),Z3052⟩,⟨Z972,Z1783,Z2389,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3719,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1226 57),(R u71 Z2003 71),Z2639⟩,⟨⟨Z607,Z4046,Z607,Z607⟩,Z1390,(R Z2191 u59 59),(R u120 Z2838 120)⟩,⟨⟨Z792,Z4122,Z792,Z792⟩,Z1576,(R Z2326 u125 125),(R u57 Z3117 57)⟩,⟨Z1013,Z1836,Z2420,Z3353⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3780,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1269,(R u57 Z2067 57),Z2707⟩,⟨⟨(R u6 Z638 6),(R (R Z4064 u32 32) u96 96),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1450,Z2224,(R u120 Z2894 120)⟩,⟨⟨(R u50 Z854 50),Z4144,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u65 Z1675 65),Z2343,Z3200⟩,⟨(R Z1053 u69 69),Z1883,(R Z2458 u64 64),Z3437⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3859,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1312,(R u121 Z2107 121),Z2745⟩,⟨⟨(R u70 Z679 70),Z4082,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1480 u125 125),Z2240,(R u57 Z2928 57)⟩,⟨Z916,Z1730,Z2368,Z3246⟩,⟨(R u70 Z1097 70),(R u6 Z1921 6),Z2488,Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3661,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1155 71),(R u7 Z1973 7),(R u50 Z2548 50)⟩,⟨⟨(R (R Z525 u67 67) u76 76),Z4032,(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,(R Z1370 u123 123),Z2160,Z2806⟩,⟨⟨(R u71 Z729 71),Z4107,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1533 u96 96),Z2283,Z3094⟩,⟨Z982,(R Z1794 u67 67),Z2399,Z3318⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3737,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1234 57),Z2016,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z613,(R (R Z4050 u32 32) u96 96),Z613,Z613⟩,Z1405,(R Z2196 u59 59),Z2843⟩,⟨⟨(R u65 Z824 65),Z4127,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1582 u96 96),Z2330,(R u57 Z3124 57)⟩,⟨(R Z1027 u5 5),(R Z1846 u116 116),Z2425,Z3376⟩⟩,⟨⟨⟨Z417,Z3806,Z417,Z417⟩,(R Z1293 u58 58),(R u57 Z2076 57),Z2723⟩,⟨⟨(R u6 Z650 6),Z4068,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,Z2228,(R u120 Z2901 120)⟩,⟨⟨(R u50 Z863 50),Z4155,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u65 Z1682 65),Z2351,(R Z3206 u125 125)⟩,⟨Z1057,Z1890,Z2466,Z3446⟩⟩,⟨⟨⟨Z474,Z3864,Z474,Z474⟩,Z1319,Z2126,(R Z2751 u125 125)⟩,⟨⟨(R u7 Z691 7),Z4088,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1488,Z2250,(R u121 Z2934 121)⟩,⟨Z928,Z1746,Z2374,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u70 Z1103 70),(R u70 Z1935 70),(R u57 (R u50 Z2497 50) 57),Z3574⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3696,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R u120 Z1193 120),(R u71 Z1988 71),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u12 Z550 12),Z4036,(R u12 Z550 12),(R u12 Z550 12)⟩,(R Z1374 u123 123),Z2165,Z2823⟩,⟨⟨Z739,Z4112,Z739,Z739⟩,Z1550,Z2302,(R Z3101 u123 123)⟩,⟨Z994,(R Z1798 u67 67),Z2411,Z3327⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3758,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1251 121),(R u120 Z2040 120),(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨Z622,Z4054,Z622,Z622⟩,(R (R Z1424 u76 76) u96 96),Z2209,Z2847⟩,⟨⟨(R u65 Z832 65),Z4132,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1640,Z2334,(R (R Z3180 u58 58) u64 64)⟩,⟨Z1035,(R Z1851 u116 116),Z2431,Z3384⟩⟩,⟨⟨⟨(R u12 Z433 12),Z3833,(R u12 Z433 12),(R u12 Z433 12)⟩,Z1298,(R u57 Z2083 57),Z2729⟩,⟨⟨(R u70 Z664 70),Z4074,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1465,(R u12 Z2232 12),(R u120 Z2909 120)⟩,⟨⟨Z876,Z4160,Z876,Z876⟩,Z1693,Z2359,Z3211⟩,⟨(R u6 Z1074 6),(R Z1901 u69 69),Z2474,Z3512⟩⟩,⟨⟨⟨(R u12 Z481 12),Z3874,(R u12 Z481 12),(R u12 Z481 12)⟩,Z1334,(R Z2141 u58 58),Z2761⟩,⟨⟨(R u7 Z700 7),(R (R Z4092 u32 32) u96 96),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1502 u32 32),Z2255,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨Z935,Z1763,Z2379,Z3291⟩,⟨(R u7 Z1124 7),(R u70 Z1944 70),(R u57 Z2505 57),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3713,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1216,(R u71 Z1997 71),Z2613⟩,⟨⟨Z596,Z4040,Z596,Z596⟩,(R u12 Z1383 12),Z2169,(R u120 Z2834 120)⟩,⟨⟨Z769,Z4117,Z769,Z769⟩,Z1571,Z2311,(R u57 Z3110 57)⟩,⟨(R Z1001 u116 116),Z1829,Z2415,Z3335⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3763,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1258 121),(R u120 Z2051 120),(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨(R Z630 u69 69),Z4060,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1430,(R Z2220 u123 123),(R u120 Z2887 120)⟩,⟨⟨Z840,Z4138,Z840,Z840⟩,(R u1 Z1656 1),Z2339,Z3195⟩,⟨Z1043,Z1869,Z2435,Z3390⟩⟩,⟨⟨⟨Z453,Z3840,Z453,Z453⟩,Z1306,(R u121 Z2100 121),Z2736⟩,⟨⟨(R u70 Z673 70),Z4078,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1476 u125 125),(R u12 Z2236 12),(R u57 Z2924 57)⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4167,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,(R u50 Z1710 50),Z2363,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u70 Z1089 70),(R u6 Z1912 6),Z2484,Z3550⟩⟩,⟨⟨⟨(R Z500 u3 3),Z3878,(R Z500 u3 3),(R Z500 u3 3)⟩,(R Z1347 u59 59),Z2148,(R u120 Z2781 120)⟩,⟨⟨(R u7 Z706 7),(R (R Z4097 u32 32) u96 96),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1516,Z2263,(R u121 Z2978 121)⟩,⟨(R Z945 u67 67),Z1775,Z2383,Z3296⟩,⟨(R u71 Z1139 71),(R u70 Z1950 70),(R u121 Z2529 121),Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1150 71),(R u7 Z1967 7),(R u52 (R u50 Z2544 50) 52)⟩,⟨⟨(R (R Z521 u67 67) u76 76),Z3883,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,Z1356,Z2156,(R u120 Z2793 120)⟩,⟨⟨(R u71 Z723 71),Z4103,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1529 u96 96),(R Z2275 u76 76),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨Z978,Z1784,Z2390,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3722,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1229 57),(R u71 Z2004 71),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z609,Z4047,Z609,Z609⟩,(R u12 Z1391 12),(R Z2193 u59 59),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z798 1),Z4123,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1578,(R Z2327 u125 125),(R u57 Z3118 57)⟩,⟨Z1019,Z1838,Z2421,Z3372⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3787,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1274,(R u57 Z2070 57),Z2712⟩,⟨⟨(R u6 Z641 6),Z4065,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1451,Z2225,(R u120 Z2895 120)⟩,⟨⟨Z856,Z4145,Z856,Z856⟩,(R u65 Z1676 65),Z2345,Z3203⟩,⟨(R Z1054 u69 69),Z1884,(R Z2460 u64 64),Z3441⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3860,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,Z1316,(R u121 Z2109 121),(R Z2747 u125 125)⟩,⟨⟨Z682,Z4084,Z682,Z682⟩,Z1481,(R u12 Z2241 12),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R Z921 u3 3),(R (R Z1742 u66 66) u114 114),Z2369,Z3247⟩,⟨(R u70 Z1099 70),(R u6 Z1923 6),(R u57 (R u50 Z2490 50) 57),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z3663,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u71 Z1156 71),(R u7 Z1974 7),(R u50 Z2551 50)⟩,⟨⟨(R u12 Z528 12),Z4033,(R u12 Z528 12),(R u12 Z528 12)⟩,(R Z1371 u123 123),Z2161,Z2817⟩,⟨⟨(R u71 Z730 71),Z4108,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1534,Z2297,Z3097⟩,⟨Z985,(R Z1795 u67 67),Z2401,Z3319⟩⟩,⟨⟨⟨Z368,Z3739,Z368,Z368⟩,(R u57 Z1235 57),Z2022,(R Z2646 u123 123)⟩,⟨⟨Z616,Z4051,Z616,Z616⟩,Z1410,Z2198,Z2844⟩,⟨⟨(R u65 Z826 65),Z4129,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1583 u96 96),Z2331,Z3158⟩,⟨Z1031,(R Z1848 u116 116),Z2427,Z3378⟩⟩,⟨⟨⟨Z421,Z3823,Z421,Z421⟩,(R Z1294 u58 58),(R u57 Z2078 57),Z2724⟩,⟨⟨(R u6 Z651 6),Z4069,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1459,Z2229,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R Z866 u2 2),Z4156,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u65 Z1684 65),Z2356,(R Z3207 u125 125)⟩,⟨(R u6 Z1063 6),Z1892,Z2467,Z3470⟩⟩,⟨⟨⟨(R u12 Z477 12),Z3866,(R u12 Z477 12),(R u12 Z477 12)⟩,Z1320,Z2135,(R Z2752 u125 125)⟩,⟨⟨(R u7 Z694 7),Z4089,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1490,Z2251,(R u121 Z2942 121)⟩,⟨Z929,Z1748,Z2376,(R (R Z3260 u123 123) u125 125)⟩,⟨Z1105,(R u70 Z1938 70),(R u57 Z2499 57),Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3707,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u120 Z1196 120),(R u71 Z1991 71),Z2594⟩,⟨⟨(R u12 Z552 12),Z4037,(R u12 Z552 12),(R u12 Z552 12)⟩,Z1375,Z2166,Z2824⟩,⟨⟨(R u12 Z746 12),Z4113,(R u12 Z746 12),(R u12 Z746 12)⟩,Z1552,Z2304,(R (R Z3102 u116 116) u123 123)⟩,⟨Z998,Z1799,Z2412,Z3328⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3759,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u121 Z1252 121),(R u120 Z2043 120),(R u52 Z2656 52)⟩,⟨⟨Z625,Z4055,Z625,Z625⟩,(R (R Z1426 u76 76) u96 96),Z2214,Z2849⟩,⟨⟨(R u65 Z834 65),Z4134,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u1 Z1644 1),Z2335,(R (R Z3181 u58 58) u64 64)⟩,⟨Z1037,Z1852,Z2432,Z3385⟩⟩,⟨⟨⟨(R u12 Z434 12),Z3835,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1300,(R u121 Z2093 121),Z2730⟩,⟨⟨(R u70 Z667 70),Z4075,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1466,(R u12 Z2233 12),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z882,Z4161,Z882,Z882⟩,(R u50 Z1701 50),Z2360,Z3231⟩,⟨(R u6 Z1076 6),(R Z1902 u69 69),Z2479,Z3519⟩⟩,⟨⟨⟨(R u12 Z484 12),Z3875,(R u12 Z484 12),(R u12 Z484 12)⟩,(R Z1344 u59 59),(R Z2142 u58 58),Z2762⟩,⟨⟨(R u7 Z701 7),(R (R Z4093 u32 32) u96 96),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1512,Z2257,(R u121 Z2973 121)⟩,⟨Z937,(R Z1769 u3 3),Z2380,(R u120 Z3292 120)⟩,⟨(R u7 Z1126 7),(R u70 Z1946 70),(R u57 Z2506 57),Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3715,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1220 57),(R u71 Z1999 71),(R Z2620 u59 59)⟩,⟨⟨Z599,Z4042,Z599,Z599⟩,Z1384,Z2170,(R u120 Z2835 120)⟩,⟨⟨(R (R (R Z786 u72 72) u76 76) u96 96),Z4118,(R (R (R Z786 u72 72) u76 76) u96 96),(R (R (R Z786 u72 72) u76 76) u96 96)⟩,Z1572,Z2317,(R u57 Z3111 57)⟩,⟨(R Z1002 u116 116),Z1830,Z2416,Z3337⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3775,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1260 121),(R u120 Z2054 120),(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨(R Z631 u69 69),Z4061,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1431,(R Z2221 u123 123),(R u120 Z2888 120)⟩,⟨⟨Z845,Z4139,Z845,Z845⟩,(R u1 Z1659 1),Z2340,Z3196⟩,⟨Z1045,(R Z1874 u5 5),Z2436,Z3427⟩⟩,⟨⟨⟨Z454,Z3841,Z454,Z454⟩,Z1307,(R u121 Z2102 121),Z2738⟩,⟨⟨(R u70 Z674 70),Z4079,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1477 u125 125),Z2237,(R u57 Z2925 57)⟩,⟨Z898,(R Z1715 u2 2),Z2365,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u70 Z1091 70),(R u6 Z1914 6),Z2485,Z3563⟩⟩,⟨⟨⟨Z512,Z3879,Z512,Z512⟩,(R Z1348 u59 59),Z2150,(R u120 Z2782 120)⟩,⟨⟨(R u71 Z714 71),(R (R Z4099 u32 32) u96 96),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1517,Z2266,(R u121 Z2979 121)⟩,⟨(R Z947 u67 67),Z1777,Z2385,(R u120 Z3298 120)⟩,⟨(R u71 Z1142 71),(R u70 Z1951 70),(R u121 Z2531 121),Z3610⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
