import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2443133 : Store4 := (node (node (node (node (node (lf 286739) (lf 66524279136297) (lf 794697) (lf 3211569)) (node (lf 6241624093) (lf 35738356211759) (lf 1153045214564941984) (lf 3359091)) (node (lf 100617059360931) (lf 116561924366530) (lf 139104396091627) (lf 128655343566906)) (node (lf 12819226795) (lf 8781650092566125297862) (lf 1925307) (lf 12819226795))) (node (node (lf 148439304618014) (lf 136902151184567) (lf 53332555816989) (lf 3162431)) (node (lf 12819095707) (lf 1581121) (lf 1603340847549022244) (lf 3416479)) (node (lf 128105521160359) (lf 1035941177416278210) (lf 13503516619794991923246) (lf 126457259802696)) (node (lf 132504104607913) (lf 1008921229322191048) (lf 141304224686273) (lf 132504104607913))) (node (node (lf 46732801122323) (lf 35738222026805) (lf 123709890928797) (lf 3162443)) (node (lf 3422855203) (lf 106115288670369) (lf 132506789404873) (lf 128654135607336)) (node (lf 129204227498147) (lf 58829979639883) (lf 1657386792527724592) (lf 128657222615126)) (node (lf 11363464596172608782356) (lf 120960574849172) (lf 3416479) (lf 11363464596172608782356))) (node (node (lf 118209782210711) (lf 106115557187741) (lf 122610245099727) (lf 3539301)) (node (lf 99517413531813) (lf 111063963566275) (lf 13355938164705535475754) (lf 138550545711156)) (node (lf 15906250925) (lf 14832771277) (lf 811091) (lf 1884262)) (node (lf 11437260579666835849238) (lf 5839167561) (lf 3277083) (lf 11437260579666835849238)))) (node (node (node (lf 1597587) (lf 66524816023605) (lf 51133398278219) (lf 3424565)) (node (lf 10805813397) (lf 11732417495893935505438) (lf 843875) (lf 3539315)) (node (lf 819750800968704162) (lf 12027664488512367419458) (lf 139104396091565) (lf 1523770)) (node (lf 16040583343) (lf 62128917192781) (lf 208915598770268) (lf 16040583343))) (node (node (lf 13825851550) (lf 136901614280873) (lf 68725987057749) (lf 3375425)) (node (lf 8191210140627843104918) (lf 11806208974138999439392) (lf 1612349146651181094) (lf 3539325)) (node (lf 8560081976655523119240) (lf 5436416069) (lf 132507192058063) (lf 1638472)) (node (lf 3691421747) (lf 5839167571) (lf 141303956119745) (lf 3691421747))) (node (node (lf 117110136283283) (lf 68723570860085) (lf 9298167940976811278492) (lf 3178833)) (node (lf 93469629776035) (lf 9445602264933595545760) (lf 128108608430249) (lf 1376296)) (node (lf 1053944579064422562) (lf 981897982156300482) (lf 141303419363505) (lf 1753174)) (node (lf 103916265447573) (lf 120960574849172) (lf 3383707) (lf 103916265447573))) (node (node (lf 32437673631771) (lf 106115557138589) (lf 1843297) (lf 3457383)) (node (lf 98967590600869) (lf 5704818755) (lf 1941613) (lf 116560447045686)) (node (lf 8707709976289488486564) (lf 8707854109071898132676) (lf 2039929) (lf 1917034)) (node (lf 101167352037526) (lf 8120967255) (lf 3227941) (lf 101167352037526)))) (node (node (node (lf 1376393) (lf 4362543145) (lf 14967087323) (lf 3408183)) (node (lf 4228112411) (lf 106115691372719) (lf 7181492323) (lf 3424633)) (node (lf 1384489) (lf 118211393167559) (lf 1135037413930401964) (lf 126456722931776)) (node (lf 62125695672361) (lf 132505178595533) (lf 17249050845) (lf 62125695672361))) (node (node (lf 5570256915) (lf 1116998273120780456) (lf 123709890978005) (lf 3522881)) (node (lf 6510092321) (lf 106115691389105) (lf 128108608413863) (lf 102265856147496)) (node (lf 1400875) (lf 110514274869385) (lf 1080995317913796814) (lf 128657088397396)) (node (lf 3959873587) (lf 6107619411) (lf 1157563659344150720) (lf 3959873587))) (node (node (lf 954862087519248530) (lf 68723839311925) (lf 53332690034719) (lf 3277149)) (node (lf 29140078370853) (lf 1597507) (lf 136904835670185) (lf 109963242962996)) (node (lf 3288703013) (lf 6241787981) (lf 141303419314385) (lf 126458870415456)) (node (lf 103366442524820) (lf 12617996332616565440534) (lf 3260685) (lf 103366442524820))) (node (node (lf 87421711769747) (lf 139100905971885) (lf 123710025212065) (lf 3457387)) (node (lf 56628540203047) (lf 11953868503918762827842) (lf 7315742797) (lf 136351656640566)) (node (lf 7449485359) (lf 14027448519) (lf 140754200363192) (lf 2031736)) (node (lf 35737953558581) (lf 991319) (lf 3408169) (lf 35737953558581)))) (node (node (node (lf 1679517) (lf 106115288719541) (lf 999920078253801626) (lf 3359035)) (node (lf 10805829783) (lf 864796144299327662) (lf 7315677221) (lf 3187075)) (node (lf 10920724719606218145800) (lf 127007486173379) (lf 62129856929871) (lf 116561655005256)) (node (lf 11216124835161333678124) (lf 123709085556937) (lf 141304224751857) (lf 11216124835161333678124))) (node (node (lf 84672462880915) (lf 11584834534455803985946) (lf 139103053766869) (lf 3195205)) (node (lf 123156108132508) (lf 141300197744801) (lf 127558852591782) (lf 117659019165736)) (node (lf 10994520702001000833058) (lf 936859236700815496) (lf 1974385) (lf 1736788)) (node (lf 3959840787) (lf 1744981) (lf 3195139) (lf 3959840787))) (node (node (lf 47832447049751) (lf 68723570810909) (lf 123710025195727) (lf 3375461)) (node (lf 10773132750418941878306) (lf 97322144410151951708749891) (lf 1117020816129196200) (lf 126455917625396)) (node (lf 11611234469) (lf 14027432139) (lf 8892402629997261095088) (lf 138553498501216)) (node (lf 1499191) (lf 14430027926) (lf 3211535) (lf 1499191))) (node (node (lf 981871590655615122) (lf 9298023808193998979228) (lf 141302345474257) (lf 3408241)) (node (lf 127004935774371) (lf 117111747322053) (lf 7584194637) (lf 116560715481146)) (node (lf 11879702699) (lf 16040714443) (lf 2072811) (lf 11879702699)) (node (lf 35737953558569) (lf 8120868937) (lf 3162411) (lf 35737953558569))))) (node (node (node (node (lf 548899) (lf 8120639543) (lf 991329) (lf 3244337)) (node (lf 85837127663781805736280084) (lf 35738356211743) (lf 9445746397716005126304) (lf 3391859)) (node (lf 127005338427555) (lf 116561924391109) (lf 132507057873101) (lf 131953878499386)) (node (lf 16040452267) (lf 1712209) (lf 1794235) (lf 16040452267))) (node (node (lf 1433759) (lf 136901614297257) (lf 68725718605909) (lf 3277119)) (node (lf 12819095703) (lf 11806208975238779568176) (lf 195720318058532) (lf 3441021)) (node (lf 128104984289445) (lf 1035945575865442498) (lf 132507192090855) (lf 128656283091016)) (node (lf 1080961229026328744) (lf 1080978823360118984) (lf 141304224555201) (lf 1080961229026328744))) (node (node (lf 3557007381) (lf 68723839311931) (lf 139103322218653) (lf 3195211)) (node (lf 11208532131) (lf 141300197695649) (lf 132506789404841) (lf 131952670539816)) (node (lf 102816082649251) (lf 58829979607107) (lf 132507192107217) (lf 131955757547606)) (node (lf 11363446580124630417428) (lf 14765695124) (lf 3449251) (lf 11363446580124630417428))) (node (node (lf 100066162565266) (lf 103916399665325) (lf 122610245099679) (lf 3359079)) (node (lf 94569275629730) (lf 1613893) (lf 13355929156955920744490) (lf 1474612)) (node (lf 12684992677) (lf 14832738501) (lf 811059) (lf 131957099724906)) (node (lf 105015777091751) (lf 8120885333) (lf 3490077) (lf 105015777091751)))) (node (node (node (lf 1597603) (lf 3825639465) (lf 51133398278171) (lf 3473717)) (node (lf 12684894365) (lf 106115691405495) (lf 876643) (lf 3252619)) (node (lf 1035923583082487970) (lf 113812943986883) (lf 1135039063399416012) (lf 109964048269376)) (node (lf 8781505959783715651750) (lf 62128917192777) (lf 208915598770236) (lf 8781505959783715651750))) (node (node (lf 3422740499) (lf 136902151184553) (lf 68725987057741) (lf 3408193)) (node (lf 4362346527) (lf 106115691421881) (lf 1612345298024710182) (lf 3383707)) (node (lf 8560118005452542083208) (lf 44535120437257) (lf 132507192058031) (lf 117661971955796)) (node (lf 3959857203) (lf 6107603027) (lf 141303419248833) (lf 3959857203))) (node (node (lf 117110136348821) (lf 68723570860061) (lf 9298154428528259072156) (lf 3211601)) (node (lf 1351717) (lf 9445602264933595480224) (lf 136905372803273) (lf 100067638165556)) (node (lf 1417261) (lf 1053955576194228418) (lf 132507191877809) (lf 123159932829786)) (node (lf 101716973625493) (lf 1761367) (lf 3178765) (lf 101716973625493))) (node (node (lf 50031738724379) (lf 139101174472885) (lf 53332689952801) (lf 3539303)) (node (lf 1368103) (lf 5167980613) (lf 7584194667) (lf 119858981978166)) (node (lf 3288719403) (lf 7449747535) (lf 25233924152) (lf 138554572243056)) (node (lf 855785096552431766) (lf 794711) (lf 3211559) (lf 855785096552431766)))) (node (node (node (lf 1638537) (lf 66524816023593) (lf 14832853195) (lf 3424567)) (node (lf 4228112407) (lf 106115691372703) (lf 6913024067) (lf 3449251)) (node (lf 26940786663461) (lf 127007486189767) (lf 1135039063399170220) (lf 136352327729216)) (node (lf 62126769446953) (lf 123709085573321) (lf 17249050813) (lf 62126769446953))) (node (node (lf 10134659219) (lf 1531963) (lf 123709890977997) (lf 3547567)) (node (lf 123708011454623) (lf 106115691389089) (lf 131407143297191) (lf 105564391079976)) (node (lf 58827831877675) (lf 128107132035271) (lf 1080995317913796782) (lf 131955623329876)) (node (lf 3691405347) (lf 5839151123) (lf 1157563658807279808) (lf 3691405347))) (node (node (lf 1237015) (lf 68723839311917) (lf 52232909938767) (lf 3318163)) (node (lf 3020234789) (lf 4765294659) (lf 1117024664621465800) (lf 116560312827956)) (node (lf 4094009381) (lf 6241755205) (lf 132506789224625) (lf 128657893703776)) (node (lf 101167217803412) (lf 122609976533143) (lf 3293453) (lf 101167217803412))) (node (node (lf 120407194837147) (lf 139100905971869) (lf 141302345490641) (lf 3285391)) (node (lf 10847144907794660253730) (lf 112713432342723) (lf 7315742765) (lf 1490998)) (node (lf 4228243499) (lf 14966989007) (lf 17181909176) (lf 2064508)) (node (lf 31339772813353) (lf 6510256201) (lf 3424553) (lf 31339772813353)))) (node (node (node (lf 1679533) (lf 101717107974313) (lf 1810525) (lf 3391803)) (node (lf 12819112095) (lf 864796144299327646) (lf 195720318304324) (lf 3219847)) (node (lf 10920724719606218129416) (lf 127008023044291) (lf 62129856929839) (lf 117661166649416)) (node (lf 106114751783085) (lf 132505178579145) (lf 141304224751841) (lf 106114751783085))) (node (node (lf 1220629) (lf 11584825526706189451290) (lf 121510733455517) (lf 3342661)) (node (lf 123158188531868) (lf 106115557171361) (lf 1071984270166769830) (lf 119858042454056)) (node (lf 10994736874783114616866) (lf 1044945627757707400) (lf 62129856716849) (lf 119861129461846)) (node (lf 1482805) (lf 51132995624981) (lf 3219847) (lf 1482805))) (node (node (lf 100615985488019) (lf 95507501207548606221221916) (lf 123710025195679) (lf 3391845)) (node (lf 95119098552483) (lf 13356277955) (lf 1117024664621220008) (lf 128654940913716)) (node (lf 12684992683) (lf 13758980293) (lf 9445818464107209818288) (lf 1835104)) (node (lf 11437260579666835947558) (lf 122060220711062) (lf 3244303) (lf 11437260579666835947558))) (node (node (lf 981886983952629915) (lf 1564735) (lf 123709890896033) (lf 3441009)) (node (lf 100617059377319) (lf 954875284611965122) (lf 68727060930605) (lf 117660227125306)) (node (lf 12819243183) (lf 14966972615) (lf 2072795) (lf 12819243183)) (node (lf 4362543159) (lf 696393) (lf 3195179) (lf 4362543159))))) (node (node (node (node (lf 141841429446674) (lf 35737953542185) (lf 991305) (lf 3375413)) (node (lf 10805813403) (lf 34638576148511) (lf 1153045214564843680) (lf 3424627)) (node (lf 127005875298467) (lf 1630279) (lf 132507057873069) (lf 136351925076026)) (node (lf 12819226791) (lf 53331750412365) (lf 138554170359994) (lf 12819226791))) (node (node (lf 1695903) (lf 106115288703145) (lf 68725718605901) (lf 3326271)) (node (lf 14966579351) (lf 11806208975238779568160) (lf 1892455) (lf 3473789)) (node (lf 6789194545579406164104) (lf 1646665) (lf 132507192090831) (lf 136352864600136)) (node (lf 1080969475564880044) (lf 1080987069898670284) (lf 141303956250849) (lf 1080969475564880044))) (node (node (lf 5704687637) (lf 33539064504365) (lf 139103053717709) (lf 3342667)) (node (lf 11476967587) (lf 7121298999747529801888) (lf 136904835915977) (lf 136350717116456)) (node (lf 129204361715875) (lf 12175256455500821782594) (lf 141303419363561) (lf 136353804124246)) (node (lf 11363464594523139899412) (lf 14295793812) (lf 3482023) (lf 11363464594523139899412))) (node (node (lf 117658348609682) (lf 103916399665309) (lf 1008928926708908190) (lf 3408231)) (node (lf 98967322140834) (lf 4899512387) (lf 131407411765419) (lf 102266795671606)) (node (lf 15906218149) (lf 15906480325) (lf 679987) (lf 136355146301546)) (node (lf 104465954168998) (lf 712789) (lf 3490079) (lf 104465954168998)))) (node (node (node (lf 13020446866) (lf 66524279119913) (lf 12765570287955625001034) (lf 3522869)) (node (lf 12684861589) (lf 106115691405487) (lf 811075) (lf 3375481)) (node (lf 1035927981128999074) (lf 118210990497987) (lf 1135039063399415980) (lf 116561118134336)) (node (lf 1450033) (lf 12396644407632502292552) (lf 208915598639164) (lf 1450033))) (node (node (lf 5570224147) (lf 864792845495992488) (lf 68725987057693) (lf 3440961)) (node (lf 6509830175) (lf 106115691421857) (lf 131407277777095) (lf 98967321215016)) (node (lf 8560118009301034123400) (lf 114912455614661) (lf 131407411994831) (lf 123159530176596)) (node (lf 3557187619) (lf 5704933443) (lf 1157563659344281824) (lf 3557187619))) (node (node (lf 98966516703378) (lf 35738221977645) (lf 1826911) (lf 3424599)) (node (lf 2751766563) (lf 9445602264933327044768) (lf 136905372803241) (lf 102266661453876)) (node (lf 3288703019) (lf 5167996997) (lf 132507057856721) (lf 126458467762266)) (node (lf 103915996881045) (lf 5839151175) (lf 3195149) (lf 103915996881045))) (node (node (lf 50031738707987) (lf 139101174472877) (lf 12986944728738600452128) (lf 3359083)) (node (lf 56628540153895) (lf 5704851525) (lf 68727060930667) (lf 126456051843126)) (node (lf 3288719399) (lf 7449731143) (lf 141303956185273) (lf 1966192)) (node (lf 104465886920854) (lf 8120885321) (lf 3227943) (lf 104465886920854)))) (node (node (node (lf 147339658756124) (lf 8120705081) (lf 14967070923) (lf 3473719)) (node (lf 86441664369572614550798358) (lf 105015911309487) (lf 7181459523) (lf 3473785)) (node (lf 10920724719606218145828) (lf 127008023060679) (lf 1957999) (lf 138551351017536)) (node (lf 11215908654132681343016) (lf 132505178595529) (lf 16980484285) (lf 11215908654132681343016))) (node (node (lf 10403094675) (lf 11584834534455804051498) (lf 123709890977949) (lf 3424579)) (node (lf 123708011454621) (lf 141300197744825) (lf 130857454854342) (lf 109962437656616)) (node (lf 58827831894059) (lf 128107132035269) (lf 1080995317913600174) (lf 136353669906516)) (node (lf 3691405331) (lf 6107586627) (lf 3162371) (lf 3691405331))) (node (node (lf 5838921751) (lf 68723839311901) (lf 52232909938719) (lf 3408225)) (node (lf 3557105701) (lf 5033730115) (lf 1117024664621465768) (lf 117659824472116)) (node (lf 7315234853) (lf 7315628109) (lf 9445818464107210014928) (lf 131956428636256)) (node (lf 103366241058964) (lf 14899929286) (lf 3326221) (lf 103366241058964))) (node (node (lf 120407194820755) (lf 7084401006900703232156) (lf 123710025113761) (lf 3309935)) (node (lf 96218610196643) (lf 117111478853827) (lf 68726792478797) (lf 105565599039546)) (node (lf 7449468967) (lf 16040730831) (lf 16712007864) (lf 7449468967)) (node (lf 3825655861) (lf 8120967253) (lf 3457321) (lf 3825655861)))) (node (node (node (lf 13691617436) (lf 136901614297269) (lf 53332555817045) (lf 3440955)) (node (lf 14966595743) (lf 864796144299262110) (lf 195720318304292) (lf 3375485)) (node (lf 101716705222823) (lf 127008023109831) (lf 62129856897103) (lf 119860189937736)) (node (lf 132504104607919) (lf 132506252353741) (lf 141304224751809) (lf 132504104607919))) (node (node (lf 3556941843) (lf 855787295844155546) (lf 123709890928845) (lf 3211591)) (node (lf 2617548835) (lf 141300197728441) (lf 130857387475110) (lf 123156577386536)) (node (lf 129204361732267) (lf 1044949476249747592) (lf 1657386792662171728) (lf 123159664394326)) (node (lf 33538661834789) (lf 121510330671253) (lf 3227907) (lf 33538661834789))) (node (node (lf 118208171532435) (lf 106115557187765) (lf 123710025162959) (lf 3424613)) (node (lf 99517145063587) (lf 13624713411) (lf 1925227) (lf 131953475846196)) (node (lf 11879686309) (lf 14832738507) (lf 9445818464106941382832) (lf 128658296356966)) (node (lf 11437260579666835947542) (lf 122060220711062) (lf 3260687) (lf 11437260579666835947542))) (node (node (lf 4093878293) (lf 35738356244535) (lf 1153045214564942032) (lf 3457393)) (node (lf 127005338443943) (lf 112163609419970) (lf 8389501005) (lf 123157785346106)) (node (lf 16040468655) (lf 16040714439) (lf 2072763) (lf 16040468655)) (node (lf 66524816023607) (lf 991317) (lf 3309867) (lf 66524816023607))))) (node (node (node (node (lf 1335443) (lf 4362543157) (lf 1794139) (lf 3391797)) (node (lf 10537361557) (lf 11732417495893935570990) (lf 1153045214430625952) (lf 3473779)) (node (lf 127005875364007) (lf 56630687899719) (lf 139104396091597) (lf 138550948364346)) (node (lf 16040452263) (lf 62128917192783) (lf 2072701) (lf 16040452263))) (node (node (lf 1695919) (lf 136902151184565) (lf 68725718605853) (lf 3350935)) (node (lf 14966841503) (lf 11806208975238511067168) (lf 1612349146651181126) (lf 3506557)) (node (lf 8560118009301034123428) (lf 40136939708425) (lf 132507192090799) (lf 138551887888456)) (node (lf 1080969475564863656) (lf 1080987069898653896) (lf 141303956250817) (lf 1080969475564863656))) (node (node (lf 46732801187861) (lf 33539064504349) (lf 139103053717661) (lf 3490125)) (node (lf 11476983971) (lf 9445602264933595545776) (lf 136904835915945) (lf 138549740404776)) (node (lf 1053937981860438178) (lf 120410416455883) (lf 141303419363537) (lf 138552827412566)) (node (lf 11363464596172608667668) (lf 120960574849172) (lf 3547567) (lf 11363464596172608667668))) (node (node (lf 466965) (lf 106115557138605) (lf 1008928926440472734) (lf 3424615)) (node (lf 98967590576290) (lf 5167947843) (lf 1071986469458493610) (lf 105565330604086)) (node (lf 15906349229) (lf 15906611405) (lf 203416228479026) (lf 138554169589866)) (node (lf 104465954168982) (lf 6510272585) (lf 3178789) (lf 104465954168982)))) (node (node (node (lf 4899282953) (lf 8120639541) (lf 12765570287955625000986) (lf 3359031)) (node (lf 14832345237) (lf 106115691405471) (lf 811043) (lf 3408249)) (node (lf 1035927981531652258) (lf 127007083520195) (lf 1080994218401956012) (lf 117660629778496)) (node (lf 62126769446959) (lf 123709085573325) (lf 1711436585126035516) (lf 62126769446959))) (node (node (lf 3422773267) (lf 1116994424628740264) (lf 105180088500219139439820828) (lf 3473729)) (node (lf 4362346525) (lf 141300197744829) (lf 131407277777063) (lf 100066832859176)) (node (lf 8560118009301034107016) (lf 128106595147973) (lf 131407411994799) (lf 126458065109076)) (node (lf 3557187603) (lf 5704933395) (lf 1157563659344281792) (lf 3557187603))) (node (node (lf 116558702747794) (lf 35738221977629) (lf 53332690034775) (lf 3359067)) (node (lf 3557072931) (lf 9445602263833815416992) (lf 132506789159081) (lf 105565196386356)) (node (lf 3020251173) (lf 5436448837) (lf 132507057660081) (lf 1785946)) (node (lf 103366442524836) (lf 47834326425623) (lf 3244301) (lf 103366442524836))) (node (node (lf 10404368998033204142098) (lf 139101174472861) (lf 141302345490653) (lf 3391851)) (node (lf 56628540137507) (lf 5704884293) (lf 8389501035) (lf 131953610063926)) (node (lf 4228259887) (lf 14027448523) (lf 17181909224) (lf 138555109113976)) (node (lf 1515577) (lf 712777) (lf 3375401) (lf 1515577)))) (node (node (node (lf 1417373) (lf 8120639529) (lf 14967070875) (lf 3522871)) (node (lf 10805829787) (lf 105015911309471) (lf 7181459491) (lf 3539321)) (node (lf 10920724715757726105608) (lf 118211393151171) (lf 62129856929895) (lf 1572928)) (node (lf 11216124826914795126824) (lf 132506252353743) (lf 1153060608667254972) (lf 11216124826914795126824))) (node (node (lf 10403111059) (lf 11584834534455804051482) (lf 121510733455565) (lf 3178821)) (node (lf 105563922088092) (lf 141300197744817) (lf 130857454854310) (lf 116559507521576)) (node (lf 58827831861283) (lf 1044949476249747652) (lf 1080995317645164718) (lf 138552693194836)) (node (lf 3959840803) (lf 6107586579) (lf 3187075) (lf 3959840803))) (node (node (lf 47832446984211) (lf 68723570810925) (lf 123710025195735) (lf 3514795)) (node (lf 3557138469) (lf 5570617411) (lf 1080992019110232232) (lf 123157382692916)) (node (lf 11879686315) (lf 100344827939109294114947140) (lf 9445818464107210014896) (lf 136354475212896)) (node (lf 846777897163456660) (lf 14899929238) (lf 3162383) (lf 846777897163456660))) (node (node (lf 837756402579759250) (lf 9298023808194401632412) (lf 141302345490593) (lf 3375473)) (node (lf 100616656707747) (lf 117111747289283) (lf 8389533805) (lf 109963645616186)) (node (lf 7449600047) (lf 13893198023) (lf 140754200363192) (lf 7449600047)) (node (lf 66524279136309) (lf 794709) (lf 3522857) (lf 66524279136309)))) (node (node (node (lf 385055) (lf 106115288719529) (lf 68725987057755) (lf 3277117)) (node (lf 10671579287) (lf 860289795624386718) (lf 195719646969892) (lf 3391869)) (node (lf 101716168335497) (lf 963883583378350274) (lf 62129856897071) (lf 123158724870216)) (node (lf 132504104607917) (lf 132506252353737) (lf 141304224686305) (lf 132504104607917))) (node (node (lf 46731190509587) (lf 1548349) (lf 139103322218709) (lf 3342663)) (node (lf 2885984291) (lf 141300197728417) (lf 136905372803303) (lf 126455112319016)) (node (lf 102815948431523) (lf 58829979623499) (lf 1657386792662171696) (lf 126458199326806)) (node (lf 11363464596172608782372) (lf 14765695172) (lf 3350935) (lf 11363464596172608782372))) (node (node (lf 118209782145171) (lf 106115557187757) (lf 123710025162911) (lf 3457381)) (node (lf 99517413499043) (lf 13624729795) (lf 13355938164705535475786) (lf 136351522422836)) (node (lf 12685025453) (lf 14027432133) (lf 9445818463007429755056) (lf 138553901154406)) (node (lf 11437233557518980268054) (lf 6510272597) (lf 3326223) (lf 11437233557518980268054))) (node (node (lf 6241361941) (lf 35738356244511) (lf 1013431976714698912) (lf 3482023)) (node (lf 127005875314855) (lf 116561655931074) (lf 8389500973) (lf 126456320278586)) (node (lf 11745452199) (lf 16040845519) (lf 1925339) (lf 11745452199)) (node (lf 3825655849) (lf 8120967241) (lf 3178801) (lf 3825655849))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cd43a283df0ead 0xfd41f1873c8eeb 0x1cac1f4872c8eef 0x1c7a3bac7750eee) (w 0x1c6a1f4c3e907da 0xfa61f4873d07fe 0x1a8a3bbc3050955 0x1dee2c487798b86)) (q (w 0xf523bec5d90041 0x9442c5477f862a 0x183a3c1c4f70f03 0x1a642e547858d56) (w 0x1e1e00280150b6a 0x12a22dac5b50009 0x16ec2e647898a2e 0x17643c5c0150b9b))) (q (q (w 0x1042dc80048bb3 0x181c0e0478d8b76 0xf543ba478f8b82 0x1e4e07681da8f23) (w 0x197a3cac05503b9 0xec0e1465f8b8a 0x19a633f86688f2f 0x1a8434747998c2a)) (q (w 0x17ba3cec65b0f37 0x62401445ef8d56 0x19b6355866c8f3f 0x1e8624584ef09bd) (w 0x1e8e24584eb09c1 0x18da3d2c37d0f3d 0x4e2320c6410d32 0x1234002413982d6)))) (q (q (q (w 0x722ddc5bb0b72 0x1241e147a784ce 0x1eae244849c8f53 0x198a3d6c2ed093d) (w 0x12ac30287af8d56 0x6a40f980ed0386 0x6ac12481be8f63 0x1ed62d2856e8f67)) (q (w 0x181a3dbc21d03d1 0xc5425c479b8f36 0x1eee22f84848f73 0x1ef611385a70ae1) (w 0x15ca3dfc31507b1 0x172430c47c18442 0x1f0e11085708c33 0x127a2f6c68b0bd9))) (q (q (w 0x107c2c647c58912 0x1f263d7868c8f8f 0x127c3e5c65f0c15 0x1f3e24481c30f9b) (w 0x15ca3e8c2290ae9 0x181c0e147d38b3a 0x723eac68f0d42 0x171c30647d784da)) (q (w 0x1f660d082ce8c1b 0x79a3edc46307b9 0x170433247dd8432 0x1f8622f83d68fbf) (w 0x1a7a3f1c5a90add 0x3140a347e58d42 0x131c11585708fcf 0x1fa617b83be8ae3))))) (q (q (q (q (w 0x159c30286ab0d01 0x17162e285f48fd7 0x79a2fac2430b19 0x13dc3d547ed843a) (w 0x1fc626887d08fdf 0x1fce2e186910ad5 0x18a22e1c5c30d21 0xefa307c60f0d56)) (q (w 0xc541ed462985f2 0x1fd6265856e87b7 0x196a3fbc5090039 0x115c1eb47f98d42) (w 0x1ff635086068ff7 0x15ca3eac7d50ad5 0x1ff431547ff844e 0x200e10e85729003))) (q (q (w 0xa2402c4bf0add 0xc5425a4807830a 0x17c63fc85f09013 0x129a405c28b03cd) (w 0x1de4304480d8912 0x1fde28387f6901f 0x17ca408c80f0b19 0x171c2fb45f38d26)) (q (w 0x204e16d83208bef 0x177a40ac249046d 0xb122dfc0210b7e 0x73a2efc2250342) (w 0x8943ec481784ba 0x206627b858a8fb3 0xc1c253481b8486 0x188a40fc491103b)))) (q (q (q (w 0x19622eec5dd0ce6 0x64c08d46238f5e 0x208e07681169043 0x15ca326c6930c99) (w 0x1a3c2b5482583de 0x3ac25b48278b82 0x181e41386069053 0x1552413c5290969)) (q (w 0x11f2415c55f02fa 0xc4c25a482d88ba 0x20c60d486f2905f 0x422419c3630601) (w 0xc6c25a84b90a56 0xd8c17d48358016 0x1ce039841885f7 0xd9c00e84430a21))) (q (q (w 0x209e18e88268a23 0x110e05a84430901 0x12da41bc21f03c9 0x1f5a41cc52b0206) (w 0x3fc09647d784de 0xb741ad8300825b 0x20f63e5849c9077 0x1b41a1833f0f0d)) (q (w 0x4dc207840d00d6 0x1dec32e440d8266 0xbb4420c49b107f 0x211602281c09087) (w 0x1622423c2510b19 0x16dc2da484989de 0x16de176849a8b6b 0x52348c77b0d21)))))) (q (q (q (q (q (w 0x132425a45cb8b96 0x212e12082a48ef7 0x21360a981510551 0x16e22ecc5d90041) (w 0x13ac24d45b98d36 0x13bc2c5484f8916 0x13c4177849a90a3 0x3b425544f18916)) (q (w 0x215613e81dc90a7 0x106c1e3485780aa 0x216e18384aa90b3 0x73a42ec38b0a79) (w 0x1de432e485f843a 0x1272430c8510ef3 0x171c31848638cb2 0x18c6245849c8b8f))) (q (q (w 0x1a3c2e0865b0939 0x219608284bc8cb7 0x462433c1930a7d 0x3543e248698326) (w 0x1724340856690d7 0x1eb2436c1a90b93 0x1eb606a81bf0f96 0x184a437c6930ccd)) (q (w 0x1f7c34146138d26 0x1f7e07685670952 0x70a438c0ed0951 0x131419e4873808a) (w 0x13a424d4875862a 0x21e606a87aa90ef 0xec43dc2e30789 0x145c24884a690fb)))) (q (q (q (w 0x220606a81be90ff 0x16343f9c7f30d45 0x2216348856a9107 0x6fa33bc6ab0ced) (w 0x1a72443c6a90c1a 0x122442948898f5e 0x15ac27b86909117 0x45c2f786808d23)) (q (w 0x1a7c2c445ef8ace 0x9242c645c18b82 0x204640881be8d03 0x82446c4ed0b11) (w 0x13ac31845db8bb6 0x2036183880c911f 0x12da33ec67f0cf9 0x19f4317489181f2))) (q (q (w 0x122427b85b68c5f 0x224e27b853c8b6f 0x1ffa30bc6330c2d 0x1a4c32e46338b4e) (w 0x14f42e086788cbb 0x22560c985408b83 0x6fa44bc0cb0f55 0x188c24d48998356)) (q (w 0xb741a54623894e 0x22763e581be9137 0x45a2ebc6990bad 0x122c3ae45f18be2) (w 0x227443c489f8912 0x6a4372489d81aa 0x1a0c2b348a18356 0x6c413e81da8d07))))) (q (q (q (q (w 0x160c38448a383f2 0x73c046804e914b 0x13b429e48a783a6 0x792454c38b0a2e) (w 0x72455c2bd055e 0x1562223c447088a 0xdf618f837106fa 0xa6614d80230531)) (q (w 0xa6e05180a707ad 0x143e00c80170a1d 0x12a2456c10503d9 0x792333c6930cce) (w 0x123417848af81fe 0x1432458c49d0946 0x19e2285c50b0036 0x143629f858b0fca))) (q (q (w 0x1572459c4890951 0xf5245ac5ab073e 0x13442bb48b788ba 0x198e33b86629173) (w 0x2e233bc4f70a19 0x15d245dc097010a 0x8fc16348bd89a2 0x842ee8288917f)) (q (w 0x162a2eec51d0a3e 0x162234fc6a10d3e 0xdac2a048c1883e 0x230e06280e686d7) (w 0x70231cc69b0c71 0x5b40ed48c58076 0x1734300416f82de 0x122e6c195002a)))) (q (q (q (w 0x13342bb45b98b72 0x23261f38718918f 0x174a465c4ed0b15 0x7022e9c0150ca6) (w 0x5d40ed407f80fe 0x9642c6417582ee 0x862eb802082ef 0x175e28185050039)) (q (w 0x1822329c6a10cdd 0x19fc33846098d26 0x19c60fa87948cdf 0xa9213cc01b04f1) (w 0x69233fc0b1040e 0x22943a748cd82ae 0x226e1ad889a919f 0x205a09cc14d0271))) (q (q (w 0x564461414d844e 0x110e2d184429187 0x188a40fc517103d 0x16f400246238912) (w 0x16f62e88014800b 0x522e7c5cf0029 0x178c04140158baa 0x2562f280948107)) (q (w 0xd5a16cc63505b1 0x1a1c2b343578c8e 0x175634285668ba3 0x20a2b3c6890acd) (w 0x195c04a40838cae 0xd5e32b8356812b 0x186a2f1c6ab0c9d 0x1a8434145e58d42))))))) (q (q (q (q (q (q (w 0xb6634982d88c37 0x17e22eac6930ba9 0x1a6431045f98d32 0x17ee34d85fa8c43) (w 0x17a231ac69b0c85 0x1a2c00245e98d16 0x16f633985bc800b 0x52312c6270c49)) (q (w 0x5e446640158c4e 0x190e06987aa8c4f 0x3b40ed860f0545 0x191e0d8827d03f2) (w 0x193e05882110551 0x195e13e81f90545 0x19ce0d582051101 0x38a341c4c50ae9))) (q (q (w 0x1a160e981d102c6 0x3543d946878092 0xf3e1e781de8d13 0x162a345c01900ed) (w 0x13dc3448693901e 0xfac3a246998492 0x1c343469b8eae 0x1a8602f81e68d0f)) (q (w 0x1aae1e2808f077d 0x220620183f10e79 0xbd419c469b8d36 0x234617c8338919b) (w 0x234e3ab84010e49 0x234c20284030e3d 0x2356052806491a7 0x1b243b0888b0de5)))) (q (q (q (w 0x235e20087289117 0x13bc3b148d98eb6 0x122c24d476389ee 0x1c5c121885091b7) (w 0x13bc24d48dd8ed2 0x236c3b448df913e 0x238e277876891c3 0xdec19148e191c2)) (q (w 0x239608184bc8647 0x239e0c181870191 0x1d3a474c09d0171 0x1aba475c75b083e) (w 0x742476c203042e 0x1762477c04b04d2 0xa8a1c4c389070e 0xcf2478c27d0486))) (q (q (w 0x76a479c37306f6 0x113c3a748f58362 0x19ca227c75b0e92 0x7dc35746738482) (w 0x83436546af8d5a 0x1cf2357c6af0402 0x46247bc3e507ee 0xfac395411981d6)) (q (w 0x138247bc8f70e5a 0x10362f1866d081a 0x15ba270c1930c8d 0x15e43b44647898a) (w 0x23ee036878691f3 0x1d2447ec3eb0eb5 0xf7e1ef88c891ff 0xf7c39683e10e3d))))) (q (q (q (q (w 0x91406881be87bf 0x9160c982a281a3 0x20241bf80a508c9 0x186a464c77f0f7e) (w 0x21ec24f4901876a 0x70c47c803b0916 0x15ac34787f90ffa 0x6ac36480d5041a)) (q (w 0x127c43e81c29207 0x1bca482c7f90ffa 0x12a438b80ed0442 0x1d84275851710ce) (w 0x1ca426584c50eda 0x241433286790802 0x15bc0d580d50916 0x1dc447c857303de))) (q (q (w 0x1b8c3b986c91206 0x241606a89049207 0x1d6a483c3b70009 0x1f2c0e149039206) (w 0x8340d580d09213 0x242e1fb873881a3 0x6ac439490d9206 0x1c7a412c0d5104a)) (q (w 0x12243a883fb0c8e 0x6ac41286050b92 0x1cb43a583ab0d7a 0x12d2412c903121a) (w 0x1d5418a84c10a46 0x128c1fc84f90e3e 0x1d4c2da85cb05de 0x122c02380410ea2)))) (q (q (q (w 0x70c246848f0912 0x1fe43fe861b01a2 0x6ac06a856b0d1e 0x20943ab820d0756) (w 0x243439686bd0e96 0x1b4a023c90311fe 0x240c02386d707ee 0x3462008726808f)) (q (w 0x11c177c57b0ee5 0x70401d83c2808f 0x1c7e06a84a289f3 0x181e06a86071131) (w 0x702396c09d0595 0x11433f874b9002 0xeb424a85d48cff 0x1d5624587648ea7))) (q (q (w 0x218a3b2c31d0051 0x9f437948258b92 0xea43a448638e2e 0x19fe120867e9207) (w 0xeb61d683af0b71 0x12f21d7c48f0b75 0x130440445bb862a 0x1a8c3048688921b)) (q (w 0x24462148681121f 0x2442489c20d0c0d 0x11c3ad86c90416 0x24560cf855e9223) (w 0x181a48bc7790b15 0x16f432846078492 0x6ac27c442f885e 0x21ac3b044f98836)))))) (q (q (q (q (q (w 0x235c1df82e30c8e 0x182c32f87390836 0x1dc4124868109f2 0x243c39c86c90c0e) (w 0x2444364875b008e 0xa92023c6c90416 0x162a27cc2430162 0x13fc321460789fe)) (q (w 0x11e02386e28ca3 0x1fa33fc1ab0cfd 0x13203fc1ab048e 0x792123c087006a) (w 0x41c25e486b8202 0x2446035840e921f 0x244248cc2470785 0xddc1a544218842))) (q (q (w 0x106400c857f0697 0xefc123804d05b6 0xcbc17e49118786 0x81c33f491b85b6) (w 0x247620d83c28cff 0x244240cc2491031 0x24461eb83c30066 0x6460c884fb0a7d)) (q (w 0x1a0248fc80f0381 0x12243b0480f901e 0x248e201875a9243 0xec1e349258ee2) (w 0x1ff4315864e924f 0x1db40c982410ce6 0x1b242ce87170b32 0x1d6c0238773124a)))) (q (q (q (w 0x244e12489128c9f 0x1a0446e857f11d5 0x1db430685a70d52 0x244c3b886990d12) (w 0x1b24327820b0d92 0x34c4584047808e 0xbf231cc6390f16 0xa9a327c2dd06b6)) (q (w 0x162a458c2110162 0x92c2c644fb89f6 0x12fc2ba4929885a 0x244648883d49257) (w 0x912023c0470dc5 0x5b40cc42458482 0xf0a08bc11b022e 0x1014391411b887e))) (q (q (w 0x24be0448486925b 0x1742498c2ed109d 0x35444749338cbe 0xf0a49ac65d111f) (w 0xf8439349378862 0x24e616d82fc8e4f 0xf0c1e2843d1235 0x211610388449277)) (q (w 0x1d4e3a984970f19 0x4ea3c6c5a90f81 0x70249ec0bf029e 0x67c2ad479b8f36) (w 0x2506019804c927f 0x121a207c3ab081d 0x15342434943873a 0x251e17183be928b))))) (q (q (q (q (w 0x252620283ef0e89 0x252e1ec837b1025 0x12da416c3971059 0x12443c4494d8a46) (w 0x253e47787a68f13 0x181a4a8c21d03c9 0x24cc24d460784ae 0xbc61a682f092a7)) (q (w 0x6fa04ec09d016d 0x182424e89558ac6 0x2bc15449578cba 0x18e432540af84aa) (w 0x24cc4474255871a 0x1fe433c46398916 0x255a4acc8671267 0x256e128820501aa))) (q (q (w 0x1772270c24309c1 0x12a40ef81db0126 0x196412887af0f0a 0x122443c889d01da) (w 0x35436444a98352 0x257638b822b0bbb 0x18423c7c78f0c21 0xec42ea495f8c36)) (q (w 0x9c4139801c92c3 0x18c606b863092c7 0x1ffa4b2c5c90d39 0x64c32b49678b52) (w 0x1a4e34981c08caf 0x25a6246848f0f0d 0x16d24b5c1930229 0x362246c48d091e)))) (q (q (q (w 0x196c2b545e78bce 0xa440f5465b81aa 0x12443ef41eb81f6 0x187c12d47df8a2e) (w 0x185c0ef425b8b7a 0x187e16a83448c2f 0x162227dc25709f5 0x13f627e871f06a6)) (q (w 0x15da4b6c1090979 0x211a4b7c5a70996 0x10a40e086090d46 0x15d24b8c251008a) (w 0x9f44254973898e 0x1640ee484b83e2 0x1660d481f10506 0x20120eec1510545))) (q (q (w 0x166440242a38b4a 0x25de211858c92eb 0x16222f6c5ed0c05 0x1f9431549798836) (w 0x25f60c2810a92f7 0x4944bfc17b0349 0x1924c0c0ff115e 0x6ac44e49838526)) (q (w 0x35c0e349858482 0x203c3d940d7849a 0x1ece26687b4849b 0x70a3dac06103cd) (w 0x22ba0d6c0cf035a 0x1e1a407c21f0516 0x261e0698787819a 0x190e3d586430f0d)))))))) (q (q (q (q (q (q (q (w 0x7440ea822901c5 0x262604481d08f0f 0xb2a4c5c0e3039d 0xacc4c4498d8112) (w 0x57c0d2498984d6 0x26461b282fc931f 0x132254c1f30951 0x1e744274993811a)) (q (w 0x16ac24349958ad6 0x6842af4997873e 0x29403149998b42 0xb1a4cdc77f0f7e) (w 0x12da4cec5a7033e 0xe7c23e499f81fa 0x25c04280769343 0x241a4d1c4190b06))) (q (q (w 0x9429a43b5876a 0x186a483c189053e 0x8a400849a58932 0x26a626387d0934f) (w 0x724d5c1670039 0x26aa4d6c26304ca 0x26ae0e981cf011a 0x23c17d8009009d)) (q (w 0x7a44be81e685f7 0xf3e2b283ce935f 0x19ca26fc4eb09bd 0x155a41ec0d5107a) (w 0x8640e849b18342 0x5e43f381ce9367 0x22411e82c50b02 0x86400b89b3010e)))) (q (q (q (w 0x7cc44e41798516 0x1f9e2148842858b 0x10a433c87e51119 0x25ec15248439152) (w 0x13bc41f88de854b 0x26d627b8840907f 0x79a4dbc4ef0939 0x229a090c1ed0242)) (q (w 0x162a4dcc1d30066 0x84441049bb8486 0x256c3514821801e 0x7f40f0495b8f02) (w 0x9440d481c083c3 0x26fe26687d0937b 0x15aa333c0ed0ccd 0x30c07142138426))) (q (q (w 0x8fc06581ce8187 0x13bc2458851093a 0x270e03289ae9383 0x1324e2c5a70fe9) (w 0x1ffc02649c78012 0x19c60d486709393 0x26d24e5c7f90935 0x273e17689cd8852)) (q (w 0xefa4e8c1a903bd 0x2c18049d385ea 0x12244a3849a93ab 0x12a627b84a893af) (w 0x38a4ecc0f703c9 0x1f2c44c40c5818a 0x276e0f980d50e3e 0x90c4dd897b0cad))))) (q (q (q (q (w 0x1f9e24487e693bb 0x162a30bc6170cd5 0x90c32b466b8492 0x1140fa81c08caf) (w 0x2786124869293bf 0x229c4dc8007135d 0x278e003804c9373 0xbc2417c82f0051)) (q (w 0x87c0f542f185aa 0x25c6103897083d7 0x137a4c2c2051309 0x83432d44df8916) (w 0x14c401385328cb7 0x13ce27986308a63 0xf5a299c4dd11bd 0x61c014463180c2))) (q (q (w 0x1e9605187a491bf 0x9123c7c78f0f29 0x792122c6731002 0xd641d2479581f6) (w 0x122424d435986de 0x7ec13e84f89003 0x9f636786cb0d9a 0x1ac24f2c03700ed)) (q (w 0x25942c449e781aa 0x21560f8885492cb 0x27a636681b10d95 0x1084125846b0105) (w 0x4e41a2806d007e 0x17ec31a83ad0b72 0xe1c0b583890efa 0x14fc17480bf029e)))) (q (q (q (w 0x26d4278849d0a7a 0x197435384ef0916 0x1a742f1867d0d46 0x1a9433787a30f42) (w 0x188a01fc4291092 0x3ec41b406d85da 0x2d42eb855a8107 0x174006416b88ea)) (q (w 0x92e267855e80bb 0x1174174c31107a9 0xeb604480b68713 0x192235c09f13c9) (w 0x17c0f644f18012 0x18d626487b88bf7 0xd223dcc4c7096d 0x231a4f2c37705be))) (q (q (w 0x72463c22b0b4e 0x1f124f5c43d0882 0xcc03145f18be2 0x12da4f7c3d713db) (w 0x1e960f484b90f4a 0x26ea4f8c4291091 0x16943fa497b92f6 0x12141b083a28feb)) (q (w 0x158c0ef49f38902 0x27d63d7878510a6 0x27de1bd837f10c9 0x1d3a4dbc48b136d) (w 0x10dc00e49f98af6 0x74c357443b8876 0x54c0ee46af83de 0x27ee11881ce83bb)))))) (q (q (q (q (q (w 0x722ecc33f0bb1 0x120212fc26104be 0x51401442618aa2 0x15462d48572828b) (w 0x1fae33984890fd5 0x22c24fec0dd039d 0x11042eb48b18326 0x280608381e493ff)) (q (w 0x1f2e44787cb0d11 0x11f2501c0f70019 0x1b9a04ec487013a 0x15d2502c2150406) (w 0x1e9a503c4d10446 0x3fc0f4426984d2 0x266626189988f4f 0x20ba0d1c15d0345))) (q (q (w 0x38a417c4b7020e 0x13e453804f002e 0x1e9a453c21b0f29 0x22c05b47a78436) (w 0x14360c9850c8117 0x173a504c21b115d 0x14b401445e98bd2 0xa44014452d8a5e)) (q (w 0xdcc4664a0b8526 0xc6c00648cd8efe 0x283e23783be941b 0x28461e286ab0099) (w 0x2562509c2491195 0x23ea4acc88f09d6 0x1fcc3c1406b80d6 0xd7c1d147f38412)))) (q (q (q (w 0xd7c1b1848691f7 0x250e2d58942942b 0xf8c3ad84570e91 0x1f242b543f587ea) (w 0x122c4a947c99166 0x11643ba4a1789d6 0x122c32d4a1988c2 0x28761f787289437)) (q (w 0x12a43794a1f8e92 0x12a636487610dc6 0x1d8447089331151 0x1db43ad87290ed2) (w 0x196c37148a98ee6 0x1dcc3b886c911c6 0x1e763ce88e09267 0xac615a82b10ab5))) (q (q (w 0x1ca43a483e70eb5 0x1b6c06a86c09443 0x288e44f849f0a66 0x1540ff89f50cb1) (w 0x1bcc183853301da 0x1da43b987490ec2 0x10624fac7290d92 0xc0400c80771432)) (q (w 0x9441d80070016 0x118447b4a258b06 0x289e3e084190b52 0x1dc14f829d144a) (w 0x1c180883b0032 0x160c01380250016 0x28a619783d4944b 0x9a4515c219039d))))) (q (q (q (q (w 0x11f415c847e945b 0x28be00582fc8573 0x20524edc24913b5 0x11c38448158356) (w 0x1d8442d87289463 0x169c2b9485b8e92 0x27dc34d88a90562 0x15ec230845906fe)) (q (w 0xd7c03b84190afe 0xb8c17e801906b6 0xa7c14e800b000e 0xac60128583004e) (w 0x1c943a283e70ead 0x11c383435b87d2 0x21e043807687d3 0x21944fb83790831))) (q (q (w 0x12c06f801c8e4b 0x16ac4d04757945a 0x1940f449f78d36 0x28ce00380f7043e) (w 0x28c24fbc9f709a9 0xf5451989f70f1a 0x28c24fbc3c30eae 0x27dc23084591466)) (q (w 0xf0c04387250eae 0xa7c14e8025000e 0xcbc17c8025004e 0xac62c18a250562) (w 0xa440381810191 0x29c05084188e4b 0xbfa392c72513ef 0x15ac3b84a258016)))) (q (q (q (w 0x1dca519c65f0d2a 0x197c35288a511ba 0x227c24f88dd8af6 0x62447280cb0522) (w 0x1dc41fa8738946b 0x28de2d5855a87eb 0x1ce43b489f10eb5 0x127c32f86a50ee6)) (q (w 0x134407487ff0b52 0x227c51a829907ea 0x624065857b11ca 0x90c33b4a358052) (w 0x1c5c3b681930a2e 0x1dcc3b087090ed2 0x15fc51a4a398d92 0x6c00380770832))) (q (q (w 0x20ec4fb80190e4a 0xcbc00582e30602 0x1c5a4fbc2b1144a 0x1e22109c6c90426) (w 0x238407686590f5e 0x1d843b4876d0de6 0x84a512c6c90ee6 0x15aa3cec7730f3a)) (q (w 0x13ac3b54a35940a 0x27da51dc7630ece 0x50c06449f78b06 0x28f6200875a8287) (w 0x239418f845711b1 0xbf400c80770832 0x624011800b000e 0x239251fc2b11136))))))) (q (q (q (q (q (q (w 0x28fe0c48a3f065e 0x37403183d913e9 0x19ac38b86e30522 0x13bc32f86a51376) (w 0x22943b48773136e 0x32c2bd8023000e 0x2c17183210e4a 0x1c9651f82b11136)) (q (w 0x290620c80870785 0x290e3b884571245 0x290c522c3f10e91 0x7dc4ca4a438ee2) (w 0x7de3b4876d0de6 0xac444d8a431481 0x27de4fb8023000e 0x290651c82911449))) (q (q (w 0x27dc26884cb0af6 0x15fc1718a3f0e4a 0x10642bf889a8e4b 0xa24fbc0a70142) (w 0xac615889f70e4a 0xac2392c0df02d1 0xb6c17f42b18b06 0x6c13b4a3f865e)) (q (w 0x268c23f4a478032 0xabc1af855a9493 0x292e0bd818904d2 0x293619a835f0605) (w 0xbfc18180090d15 0x293e47087728d17 0x29462bd88dd91ba 0xfd41ea82b90ee9)))) (q (q (q (w 0x28fc52682e314a2 0x238c3f3875a94a7 0x1ce439487730ec2 0x1be41fb86fc8fcf) (w 0x291c07181cf008e 0x169c2d2856d0036 0x132c266855b0606 0x6240bd8a4d0562)) (q (w 0x26ea52aca530af6 0x1d8c2c54a578ef2 0x296e1718a5094b3 0x134411585510fcd) (w 0x121a2a8c2e3144a 0xa442a84a5d8566 0x12f45298a5514b6 0x6140c48a3f0af6))) (q (q (w 0x294e01b80648aa3 0x21a3efc3a90fbd 0xad452e4087806a 0x1dc40fb86e294ab) (w 0x1da4427876c83ef 0x1d241f18770909f 0x29c50c802894bb 0x1d6c24589ce94bf)) (q (w 0x1da439487730eda 0x289c01449cf8e72 0x29c14f829d14be 0x289e2a8883b0832) (w 0x1a6a52fc2190d09 0xa41c0854508fa 0x29543ba454587aa 0x298452981e894c3))))) (q (q (q (q (w 0xa7c2a28531095e 0x105c1ea80a1053a 0x132c26285308a8b 0x1a2c01483810a8a) (w 0x20ec51380a1082e 0x105e2a88a4d147e 0x207a2a2ca33149d 0x1d8439486590f5e)) (q (w 0x1da43b68a4f0e92 0x1e2607687888aa3 0x25b2513c3f30e79 0x3940b4496d898e) (w 0x28ce230877481cb 0xe8220bc583082d 0x1c0a1d0c33506be 0x294e3808705132a))) (q (q (w 0x1ac436684ef1435 0x11c38087070e0a 0x286e16d831e8e0b 0x298620c80870785) (w 0x105c01380231136 0x27de01289f694c7 0x1b8c471883d0d91 0x1512532c8a50e2e)) (q (w 0x88c2b94a6783de 0x29ae1978a1a94d3 0x2372536c087126d 0xc5c00648dd85c6) (w 0xf5c1ea802900be 0x27dc34d829114df 0x29ce2d387c094e3 0x11840144a7194e2)))) (q (q (q (w 0x29d4539869a94eb 0x27dc158829114e2 0x1243824a7191ba 0xf0c25e82db001a) (w 0x27b41ec47058986 0x32539c0271026 0x29e61ec8a778066 0x29cc53dc32f05ea)) (q (w 0x6140c487050786 0x27dc14f802708ce 0x298c1d0855b0b4e 0xa7c013818902f6) (w 0x105c4fb82b114e2 0x29b420c470591ba 0x16ac4fb89a10c9e 0x29b620b88dd0e0a))) (q (q (w 0x29b4538c4590051 0x1c1446e89f70522 0x29ce53584bc94db 0x7bc1678a4b1325) (w 0xbf400482e30a8a 0x5ec0c4855b06be 0x156c19a8475126e 0x1c140bd88dd0b56)) (q (w 0x29b414f818914c6 0x27d223ac41713ee 0xcd45398475099a 0x5ec531855b08ae) (w 0xa7c0138189030a 0xb8c38285ab14da 0x29ba23ac8dd13ee 0x2982382c29113ee)))))) (q (q (q (q (q (w 0x1c1434d84c50c9e 0xcc4d7470593ee 0x193c525c00d09a2 0x88453083c305ba) (w 0x27dc3828a6f0d36 0xdbc15c47058522 0x1c144fb8a611136 0x1c161488a748573)) (q (w 0x28824f3c9e70d99 0xbd45254a21898a 0x8841e18a211152 0x27dc38282e30d36) (w 0xa4415c8a710572 0x29ec46c42b993ee 0xa7c01384670786 0x1dc2233c9f70572))) (q (q (w 0xfb63a4872907da 0xbd400687a903ed 0x135a382c2e307da 0x15cc1158a55066a) (w 0x29ac38285a9097a 0x614531846708ae 0xae414f8907004e 0x27dc15888dd08ea)) (q (w 0xa7e2c1857b082e 0xac639483e10e91 0x1da43b68a130dc5 0xac615887388573) (w 0xae638482b90ee5 0x1d2437981ab0fbd 0x1db436486e30ec2 0x105e38487690e72)))) (q (q (q (w 0x1db43b088430eb5 0x1da43b987390e52 0x15ac0d5879a88cf 0xa7a23ac7090dc6) (w 0x12a43b6429f8afe 0x1d1c1f1876e8953 0x227c42047058e6e 0x1e6e3b98a3b0edf)) (q (w 0x13bc39883e30e81 0xf8e26087710ede 0x1624351865d149d 0x106c38283e31476) (w 0x13143cd43e387aa 0x106c1f187058996 0xa7c1b18a3f0606 0xa4447643e385c6))) (q (q (w 0x1d8c267855b0b62 0x12f43b787710a8a 0x6140c4841b08ae 0x297439c454582f6) (w 0x15163b985450b63 0x132c26884c51481 0x1c1450c45458a8a 0xf8c05385450052)) (q (w 0x293451f841b05c6 0xf8e14f83630606 0xf8a2a2c59d0f81 0xa4451c43e38af6) (w 0x37c343800c8e0b 0xabc15a81691462 0x5a614c817b0302 0x5a40c0c7ff1461))))) (q (q (q (q (w 0x134426287050532 0x10e417e869b0996 0xd8c48d83d50876 0x5a614f83e30862) (w 0x13342ad856d1385 0x135c2d98a68856b 0x24fa15ac299056a 0xd6c15a879b0b4e)) (q (w 0x2400582f5097a 0x6140bd83a102d2 0xb8c01380230312 0x10e421d84310836) (w 0xd8c48d83e307aa 0x10c434d4169853e 0xa7c1b1891b07aa 0x29943b9418587c6))) (q (q (w 0x1c0441f8706856b 0x28c3db83a1808e 0x392380c29d0532 0x169c2b987ff0556) (w 0x12fc4be8701033e 0x135a155c149099a 0x14d40f18223097a 0xa642d980250ae6)) (q (w 0xabc07241e3853a 0x3963e08a5f056e 0x131c072890712d9 0xaac0f1879b0292) (w 0x106c17182fd0016 0x10e421d83bd0862 0xa7c1b1891b07c6 0x200a072c18502d2)))) (q (q (q (w 0x7420a4c2990b66 0xe840a4822704d2 0x39426584d1098a 0xd8c20d82e3030a) (w 0xf8c21c83bd0862 0x39614f8411053e 0x52612482430d9d 0x28401cc0390019)) (q (w 0x15fc07240a18146 0x5a610d81d281cb 0x1d6a0c2c4350039 0xf9c37d41e39216) (w 0xa214fc6fd0dee 0x132c17e42ab8146 0xade53a83d4855f 0x1b5a072c58301c9))) (q (q (w 0x10c4419427d84fa 0xf8e06a86e08743 0xf9e20c846b07ad 0x106423f809714c1) (w 0xbf417f835f086b 0x28a43ba44398c9e 0x11ac1eb835a8daf 0x193c17e84190032)) (q (w 0x1c16514869a8e03 0xcd423e47018e02 0x1c042d584390edf 0xf5434d443994b6) (w 0x10e41b183a11236 0x293c3bc88488873 0x2942380c7690ee6 0x115c1f64779906e))))))))) (q (q (q (q (q (q (q (q (w 0x1e6e21c892507db 0x8642d5819d117d 0x1dc4499879d10a2 0x197c35287730ed2) (w 0x116444f8029149e 0x12aa3cec2e308b6 0x254c3d78785079e 0x6c432c80ed0402)) (q (w 0x238c3b086c90de6 0x1dc43a48773149e 0x133c3ce889f0e12 0x249422b879b0982) (w 0x15ec07282e30872 0x3408080288403 0x22844f4410183ca 0x10e6124823a879f))) (q (q (w 0x9a400e87250019 0x265a392c04b0092 0x15fc100479b8166 0xa451984188403) (w 0x3403b88e50f3b 0xb8c533868480ef 0x1dd42318a288f53 0x1ea400380770fbf)) (q (w 0xc0400c883b1066 0x1de26a84db065e 0x23943ef80870f39 0xcbc41d8833001a) (w 0x1c53c87748f3b 0xcbc26a80770f3a 0xaec243407789b6 0x74c0ea8a47057a)))) (q (q (q (w 0x1dd622d8a70857b 0x1e7600688e51492 0x1e740038a790b61 0x20cc19a8077057a) (w 0xcbc25e80c31076 0xc0400d84d509b6 0x11c3578a5280ef 0x3402881050ee2)) (q (w 0xf6402f81f680a3 0x6417180510d36 0x136c19784bd0186 0x146180801b09aa) (w 0xaf626d8a290b61 0xaf4357c4570b61 0x136a028c07700a2 0x1a1203bc3f50dae))) (q (q (w 0x16bc1618007006a 0x1dbc20c847f1492 0x136c03b86af066a 0x7da03bc83b1066) (w 0xa4473800d0bf6 0xb8c514846308c2 0x16c426a84af09b6 0x6c028807701d2)) (q (w 0x219400640518602 0xaf638284da80ef 0x239a2fdc99b0d35 0x79429a800d0396) (w 0x17ec03b84af06fe 0xaf420883c30092 0x14426d832f09aa 0xb0c15f81ce80ef))))) (q (q (q (q (w 0x10543b7847f0b5e 0xcbc006879d01be 0xde444d42bd866a 0x3406f80c8882b) (w 0x10d422c85350306 0x7415e84af082a 0xe8449b804b0092 0xbe419a84d500ee)) (q (w 0x13203bc4db00a2 0x239447380e9002e 0xa41e1803314f2 0xf6423184610822) (w 0xcbc26a869b1452 0x3a603b805109b6 0x1c01981e70211 0x2d41618027009a))) (q (q (w 0x1dbc23f889b0b5e 0x7da084c335086a 0x116c22c8029020e 0x135426d82e30212) (w 0x7b401988d48213 0x105421a845703ee 0xe8449b8109097a 0x1354171807701d2)) (q (w 0x14426d8335065e 0x1e42028c20101ca 0x7440fb407787ea 0xa4235803503d6) (w 0x16bc05982c3057e 0x11fc1c084191492 0x20ec52682e30ede 0x1abc2648531147e)))) (q (q (q (w 0xc0400c8a3f00ee 0xcc501403585fe 0x27b203bc121106e 0x29e401480f50ef2) (w 0xf541ec846308c2 0x234c19783c30d36 0x10d2074c03505c6 0xbf41af864f07da)) (q (w 0x1dbc22b88d481eb 0x48403b80330b5e 0x42622b83d480ef 0x188a090c0e1039d) (w 0x6c428b8a17079a 0x1da43b087490de6 0x42451d87090eda 0xcbc26483c300ee))) (q (q (w 0xd417180e901ea 0x1de20d8700806b 0x3941718051006a 0x36c06440358402) (w 0x15ec2bf803480a3 0x3662f480d8806b 0x2632074c6130c39 0xcd423f40f5811a)) (q (w 0x7ae12886f48213 0x8ec11b81730275 0x7de048806e82e7 0x1c5a100c21b039d) (w 0x1ce2104c6e30412 0x27c20c42379206 0x1c5c3b189ba857b 0xaf2161c7090ee6)))))) (q (q (q (q (q (w 0x19a442d42bd814a 0xe064318708865f 0x120201bc0370019 0x115c51443cd875a) (w 0x12be276853e88d7 0x1c6a26ac37b0641 0x17422f4c94907e2 0x6c40768491065e)) (q (w 0x1d8436486f3046e 0x1bd2197c7090ed2 0x16340a486cd108e 0x17ee07688a28923) (w 0xf7c38d8a270e55 0x18763e6867287bf 0x2772311c4f71309 0x13dc4ed467389ee))) (q (q (w 0x1c5c27086f28d5f 0x1c243b0876d0d92 0x941b98a6089c3 0xc841ec46cd8746) (w 0x1bd6231846113da 0x106423e836f1135 0x10d622b843486df 0x1bd612386f50831)) (q (w 0x259c0618a47039d 0x30e00d821d12a2 0x30c382c57f1449 0x132c07282e30602) (w 0xd417f84c509a2 0x1d6c24489cc8187 0x1dcc3b0876d0e72 0x132c06182e30603)))) (q (q (q (w 0x30e01a82ff098a 0x28e2395c57f14a1 0x1344265876f8afe 0x1de601a82ff098a) (w 0xb8c3bc878d0e09 0xbfc26284d10996 0x13440618a31006a 0x1dba061c03505fe)) (q (w 0x259c17fc03509a2 0x188c38b4705806a 0x1bca311c6c90dc6 0x1db436486e30d5e) (w 0x1e343b7c7090ee6 0x134438282ff0ef3 0x1542382c03505c6 0xbf41af84350afe))) (q (q (w 0xe8417187050c9e 0x1e344fa47058186 0xd7c21a857f013a 0xabc2d2864f0032) (w 0xb8c38284cb099a 0xe8601a80c30742 0x236a21ac9670e55 0x1de439547058cba)) (q (w 0x12fc2638435886a 0xe8601a82e30742 0x1c923bcc4e10ee5 0x740e7815902ba) (w 0xd411383c30096 0xbfc06182f904d2 0x75c06f800c8e4b 0x1a1c39283bd0876))))) (q (q (q (q (w 0xd4268822704d2 0x28c417f80c305f2 0xbfe1d0803509a2 0xb8c17f857f1151) (w 0xb8c39542ff8742 0xad23c8c6330e4b 0xa7a3cec57f113e 0x169c3e086f5008e)) (q (w 0xd8c3c883c30f3a 0x132c26682af0c9e 0xe8401a80c305fe 0xa7e15e80648187) (w 0x30c157c4c511b1 0xd62bd80350742 0x1432061c1430051 0x1c5c3b487630a2e))) (q (q (w 0x1dcc3b0876d0d92 0xbfe43085328287 0xd21d0c7e514b1 0x94446540358b06) (w 0xf8e1f186c68deb 0x3223c8c3ef0e91 0xff439c479d827e 0x1da417f87728f53)) (q (w 0x1b4c06a86b685ff 0x5fc0c184bc8f9b 0xbfc12187168fbf 0xfd217fc7090ee6) (w 0x249401a83ed05ea 0x268c130847e87db 0xd400482dd07da 0x21c1e1868a84c3)))) (q (q (q (w 0xaf43ed835a87eb 0x160c16d841907ea 0xbd436b483385ba 0xfb413088330daf) (w 0x23ec23f4261806a 0x244d183f5004a 0x42416e84190b06 0x42600482dd1346)) (q (w 0x42416d83d506b5 0xfb413081090dae 0x29342434109806a 0x1cac07a89c884c3) (w 0xb8c1e184870aa6 0x3d62d282610b4a 0xf0c04489c9016d 0x1f0419742618012))) (q (q (w 0x9841818019016e 0x1334265800901ea 0x12fc22b85a508b6 0x15fc07281090b06) (w 0x169c0c040f5806a 0xb8c17f4181899a 0x3d42c18181097e 0x262a07ac1090afe)) (q (w 0x6061348227133a 0x126a07ac57b01e9 0x25b45124303913e 0xd6e16d800b05c6) (w 0xf7a1f6c4c71151 0xfdc3ac43f589a2 0x1b5e1bf85348aa7 0x79a15bc463056d))))))) (q (q (q (q (q (q (w 0x135c4b68221053e 0x1cac1f682b70dae 0x2c00482e305ea 0xa7e3ba82db05ba) (w 0xade23084630051 0x131408589511461 0xfd4005835b07be 0x1dd436b829f056e)) (q (w 0x9861308486853f 0xb8c13085a90e55 0xbd417b83a30046 0xbd446c829f004e) (w 0xac4268843484c3 0xa7e13082e308ae 0xac64e784c50601 0x3941718261053e))) (q (q (w 0x3d401a857f0212 0x60448c40f58b06 0xb8c17b872b099a 0x60616e800b0832) (w 0x42c3ed81ed065d 0x6043458023057a 0xb6c26584cd097e 0xb7400585830832)) (q (w 0x606366847e8217 0x25b40f382210e55 0x9401182bd0a6a 0x6041f684d714c2) (w 0xb6c17182f505ee 0x2c2c180091346 0x11fa0c0c10b05ba 0x60415889a3149a)))) (q (q (q (w 0x15fc2bd80f50216 0xd400482dd0212 0x93201ac0e505c6 0x1c0c36e80d50416) (w 0x17ea072c6c30ed6 0x1bcc38487890f32 0x1d8436487690e2e 0x1adc07686e881eb)) (q (w 0xb8c2bf80768213 0x66201ac57b006a 0xefa03bc0210bfe 0x10cc0c2410b8862) (w 0x11f415f847e8303 0x6060c08480830b 0x66612481ab0469 0x26da126c2430a19))) (q (q (w 0x10c44d0426181aa 0x25c04280b6853f 0x25e2cf8596810b 0x2702158c21903c9) (w 0x31215bc7f90fca 0x21dc01a40c582b2 0x2d40c0415985c6 0xd5424d4181803a)) (q (w 0x282c3508100857b 0x40610c8311061a 0x75a15fc0470df9 0x16ac3ec408f811e) (w 0x98e131812083af 0x19740ac810b11a5 0x2764350800c85bb 0xb2a197c21f0603))))) (q (q (q (q (w 0x165a1adc25f051a 0x5aa136c50904da 0x17220b5c19d0a4e 0x29c39643df8356) (w 0xb741fc8738814f 0x170c10984cf0e52 0x84e3b084890ee2 0x1c244dd857f11c5)) (q (w 0x1a8c3b987170b06 0x1ca2109c57b0426 0xff43b842dd880a 0xa7c16e43ed8e72) (w 0xfb410987710b56 0x21644234213924a 0x84e5218212853f 0xfd6219839908f9))) (q (q (w 0x1d2439c846b0215 0x134c3b883f107fa 0x84e3b889230426 0xfe60b1815f0249) (w 0x31e0bf80c7021d 0x10ce384824108e9 0x120a0a4c1490b15 0x8343444435816a)) (q (w 0x6c412482c488d7 0x17ec3cc8852858b 0x120627280c888eb 0xaf2100c0e10401) (w 0x147c33b42bd86a6 0x7fc0ef418f831e 0x253c090448380aa 0x1cbc1f0872089cb)))) (q (q (q (w 0x170e39387368a1b 0x1b4233bc3e10e71 0x196443c868b92ce 0x1a2a366c4ef0b92) (w 0x1bdc1d486cd0356 0x19dc35a87230e32 0x143628685c3113e 0x259c1df824706dd)) (q (w 0x14321b7c4310786 0x84c1b784cd0996 0x170e00480628a1b 0x1adc36984ef0589) (w 0x19de37c87310dd2 0x1a2e32c87af1115 0x1a2c39482ed1445 0xf5418287730cee))) (q (q (w 0x1334265874912ce 0x1f04286821306de 0x276c376450d8426 0x259c17687c10db2) (w 0x1cbc390875f09de 0x143437f86bf0eba 0x84c26684cb06de 0x13be345853286df)) (q (w 0x1ca439c82ed05fd 0xbfe109836f0996 0x11f41df854d0069 0x1d6a17fc2ff0862) (w 0xbfc1b7c73907e6 0x143610984cb0e52 0x26e2299c4cb0fcd 0x9ec4a8454d8196)))))) (q (q (q (q (q (w 0x11d4379467781d6 0x1a2e31988030e2e 0x1b8c3e082c50de5 0x1a2c47186c9056a) (w 0x1b2444f83d5060a 0x260c4a842b58e12 0x199442d80eb0f6e 0x190a345c227056e)) (q (w 0x1fe43f283b31252 0x19a417582e50ba2 0x222c27781b10cca 0xb9618386c90de6) (w 0x216c108867709f1 0x1a2c31586650e2e 0xb9410e8687056e 0x1c2439486c91462))) (q (q (w 0x238c15a87490eb6 0x227c26684cb0ed2 0x1dcc28682ff0426 0x132c46c42b58ec2) (w 0xad410985a505cb 0xbfe10587ac856b 0x1ca21d9c60f0bf5 0x15fc15a436f86de)) (q (w 0x1c5c52b85b6856b 0x13be27b87390e52 0x84c286c9671471 0x16de15a857f11ee) (w 0x1ce439482ed0aa1 0x84c2db84d10aa3 0x7522dbc57f056a 0x28e22e8c15d02be)))) (q (q (q (w 0xf541eb80610202 0x18ae15a857f09ae 0x1da4445888913e1 0xc14315875b0e72) (w 0x14342db857f07aa 0x143615a82130afe 0xbb639c82ed0e51 0x119c4b384ef0ed9)) (q (w 0x1c2428684d10afe 0x119e3b982b50426 0x1fba286c5170ed1 0x143425386650ff2) (w 0x3417083050eda 0x104c0e780cb01be 0x28e4134843b113e 0x28e41138773086e))) (q (q (w 0xd41df83c50092 0x84c15a857f0a16 0x13942d9441388ce 0xefc2b984370876) (w 0x15fc28580350216 0x104c1148467056a 0x119e51884138426 0x1ec2162c4f70589)) (q (w 0x1bbc36e80d5008a 0x1c22272c7330d86 0x16de3b687730c46 0x16dc109878d08cd) (w 0x1a62311c2b50826 0x18ae37986e303e6 0x15fc20b46438d92 0x105e3118413056a))))) (q (q (q (q (w 0x279c36d86890d81 0x194c3d587a307c6 0x129c33287f90ffa 0x62c27281310a1a) (w 0xacc44f8a3b0a62 0xc142b9857f03de 0x60418880290336 0x18c003810d07ea)) (q (w 0xf5419984850166 0x1fec20985b70b52 0x84c20b82b509ae 0x1c22086c62308ce) (w 0x15fc2a841818c86 0x84c08684d1056a 0x1ce403687288567 0xc1451d876d0a1a))) (q (q (w 0xad415983d50afe 0x1b6109810d09a2 0x14343a4880d0e51 0x19ac351886f0eda) (w 0x1c242bf8a3b0dc6 0x4363b98413056a 0x42c01a857f0a15 0xad408684d11462)) (q (w 0x436109806d0826 0xd41e280331421 0x104c15a857f0a16 0x1d84036810d07ae) (w 0x4362cd880280db 0x26ba036c57b00d9 0x1b42b7421380be 0xad60d589708567)))) (q (q (q (w 0x2152199c21d0ae9 0x8ac51843e38c26 0xad436c43f5844e 0x1bfc39787510e22) (w 0x105e1d988b08827 0xaca233c2ff0d71 0x2da159c1e30b4a 0x13dc3b640b78132)) (q (w 0x17543518149094f 0x1de2272c3a9079e 0xacc03684e50fa2 0x13963a484890e72) (w 0x15d4111821d0b6d 0xacc03684e50a63 0x6c40fd885689cb 0x1c2427287608aa3))) (q (q (w 0x183434486c289cb 0x8dc37185670302 0x7bc113822b079e 0x16a4159806d0aee) (w 0x1f0c24481e309ca 0x78c27285a900da 0x1b8a0c0c8a50ec2 0x1f440d886a307c6)) (q (w 0x138437987171376 0x1b4298876d09ee 0x6041eb80530566 0x1b43f188a50ec2) (w 0x1e3a036c77303c6 0x1d6a0c0c04503ea 0x1b8c3b98709056a 0x13e2159c7390e2e)))))))) (q (q (q (q (q (q (q (w 0xe0437986c90766 0x15ba15ac7170eb6 0x19fc38b43b38b32 0x257c2a843e38dc6) (w 0x1c5c11b86f30362 0x15ba270c7490e12 0x15ec03644e58b36 0xbee1de82fa80db)) (q (w 0x17a227cc34d0c3d 0xa4404145318ad2 0x9b62d0826c8107 0x10e22b3c1070ec9) (w 0x6a442a44398356 0x17a60d589e08ad3 0x5aa30fc3111199 0x9940bc416b88ee))) (q (q (w 0x84e003821282f3 0x16c20c0c1a90301 0xb042af447780da 0x188e26683b28583) (w 0x1694265839f1055 0x13a439484a70c87 0x1a741f081490052 0x6ac0dd87730b92)) (q (w 0x7bc44e46778752 0x1ce433b87488cff 0x265c160896e8cef 0x13a439485a9073e) (w 0x1a74340866b0836 0x6ac1d483e10b92 0x13a433f86b88583 0xea632188c712de)))) (q (q (q (w 0xea438d88c708cd 0x9240d582c10052 0x1ae417f871a8583 0xb0426684cb07ca) (w 0x19dc39c82490356 0x1a74253866a8583 0xb040d582370b92 0x23dc3b9845b08b2)) (q (w 0x1be2160c57b08ee 0xb0616086fb07ca 0xb0439783e50e7d 0xbfe11588b88583) (w 0x1382160c9210581 0x50a1d4c5a51006 0x90c27787f10afe 0xea438b87730eda))) (q (q (w 0x1d84371857b0912 0x18bc15441438e12 0x15c4e843a98a7e 0x1e24331886680af) (w 0x1bcc36487630a1a 0x1c5c3b9876d0ed2 0xf96266857487c3 0x16321f0c3e10ec1)) (q (w 0xa543ca4459923e 0x11de1fb875a88cf 0x1b1a253c2231171 0x1b8438a876b12b2) (w 0x201c3f644e18ece 0x15fc4e7462f8f6e 0x129e2bd85b3094e 0x200c1f485b70825))))) (q (q (q (q (w 0x160c2bd85b3094e 0x1db4277877287d3 0x160c2bd87090ec2 0x1ce41f1875a8827) (w 0x1fc41f1c7090702 0x104e1f485830826 0xcf419d835f0749 0x1bcc20b86c8874b)) (q (w 0xe043b087170eda 0xfa4209875b0e12 0xfdc38c43e98b06 0x88c1f243f78802) (w 0x105e03080288827 0xaca15fc3f7057d 0x15d2159c5830af6 0x15ec10e857f0a66))) (q (q (w 0xaca1fbc3e90566 0x1c22159c3e9137e 0x1ce42a982b5856a 0x129e3b0857503de) (w 0xacc25384cb06dd 0x160c1f4857b07ee 0x1a8c28686668567 0x16243b086c90de6)) (q (w 0xdbe3b687730852 0xafe4638633057d 0xafc2bf857b139d 0xb8215fc5830566) (w 0x34186833906b2 0x84c148801110d6 0x22f42ba803506de 0x1d6c51d850b07ea)))) (q (q (q (w 0x227c2bd87390052 0xacc2bf82bf138a 0x160c036846308c2 0x7c422c421391ee) (w 0x6a44ef42b38352 0x66e0cd835a857f 0xb040a189670dc5 0x1b20a1c2130b06)) (q (w 0x84c0a184570b06 0xde41bb84b480db 0x12e446f84b48287 0xb061fd87288427) (w 0xc741ea43598e72 0xdbe0c4853486b7 0x1b2213cc01904f1 0x1bca1bbc76d10ce))) (q (q (w 0xde63a486e30ce2 0x5fe0bf8183096d 0x60e1bd837f0969 0x1bba1bdc8390051) (w 0x1a121f4c70311ea 0x1e94457404f809e 0xfde07f822307eb 0x214a22cc52f133d)) (q (w 0x3b40ff80550c2e 0x13442b741ff860e 0x118612881be860f 0x98a253c1b103fd) (w 0x118413e44ef8452 0x1a8c35486090b8e 0x1a7c308427d879e 0xfac3a344618486)))))) (q (q (q (q (q (w 0x14d632e87ee8a67 0x1b822a9c2510565 0x1c543638707048a 0x16de07e84ba848b) (w 0x145e1c585170a79 0x1d020fbc1f70475 0x190427c461789c6 0x81c2f444f985e2)) (q (w 0x16de26485b68c83 0x190e01082530b95 0x1a3a22cc4c708b1 0x1aca1d0c56b0742) (w 0x17b40ca4663842e 0x2f40b6815101e6 0x5460b2801c817b 0x15a402987fb07c5))) (q (q (w 0x90442286050f0a 0x1c5c39c85830e12 0x59637186f30352 0x1dcc12884230565) (w 0x1d3c485875b09ca 0x1bcc022822b0e2e 0x8a437187390446 0x6040b2874882db)) (q (w 0x1bcc39c87090482 0xe0438b82290dc6 0x88c115816d0b06 0x5944b9806c82cb) (w 0x6061d5874e82db 0x186c2e783b5085d 0x214415e81bd04b2 0x13cc3f2848b1092)))) (q (q (q (w 0xace3fc89b7019e 0xf8e45780ff0f49 0x13ce06e80f70255 0xfda185c30b0671) (w 0xbe41e443f7898e 0x93c2e543c992c6 0x23e43b9424f8b6a 0x15a606a888f0fde)) (q (w 0x1bcc0e38a070bb9 0x81c39c82bf008a 0x3543f742bf8c12 0x255a2eec4c50ec2) (w 0x18d22f6c0d509ee 0xfec39c466781fe 0x19de2bc87728ce3 0x1d8233fc9610e9d))) (q (q (w 0x1ca4402800f1046 0x25a2340c9c50b4e 0x1ca438f849d05d6 0x1dcc323825709ee) (w 0x3542b488f90ec2 0x21ec38f4257911e 0x95c2ce877309ee 0xf403e86810eda)) (q (w 0x6fc0e187390076 0x8b411780d510e6 0x18242f9865d0d92 0x7d40d481d90376) (w 0x1db4275870480fb 0xf5c26a83d8837f 0xf1450880330012 0x2422282fc845f))))) (q (q (q (q (w 0x95e4f680630786 0x94052881307a9 0x252c1eb42eb84ae 0xbae11782eb09ab) (w 0x15cc26382290446 0x23622b4c3070ade 0x1a0626885690b36 0x212a343c1210039)) (q (w 0x39a345c2410e96 0x6400d804d000e 0xf540528256809b 0x6fc316425787b2) (w 0x1da438480b11096 0x1c5c3ad86e30de6 0xefc171857d0af2 0x166c3e8859d0c46))) (q (q (w 0x1a042b485750446 0x1dca0dfc5690b22 0x1c5c37186f3137a 0x17a40f586928ad3) (w 0x16460d4868a83d7 0x1354409802513d9 0x1a0643188f48c47 0x1d6a345c8e30ee5)) (q (w 0x1a7e48586998546 0x12c1e38a2f0f0d 0x165c28487f70a0e 0x118c1f346bf8b32) (w 0x209c1bd874f0b06 0x12c006899b0c9e 0x20d41e183bf0092 0x1a7c34c841f097e)))) (q (q (q (w 0xfac39d43e78836 0x1ef439283be8d87 0x1b0e34c86c3097e 0x1b0a363c3eb0e91) (w 0x1a7c34c841f07ce 0x266c06843e78836 0xf9c29983c30092 0x106c34f89750d32)) (q (w 0x13a068c4bf0fa2 0x1dca019c6850066 0xccc068404f91d6 0x21d439440d1897e) (w 0xe0e23684010706 0x212438485810ed1 0xe0c32a87e50bea 0xfac38b87490162))) (q (q (w 0x269c06884bf0f7a 0x1dfc46b40d19256 0xfac068844d0e92 0x98a068c2a30eb6) (w 0x16a417f4263844a 0x46c4c9859685ff 0x25ec4784383887e 0xf4c052821287cf)) (q (w 0x1ce4214877287d7 0xe941ba833c8853 0x1fdc025811a889b 0x230c313812488db) (w 0x19561b183c28a67 0x2342342c39f0671 0x6ac3f546998732 0x68426788b48d3f))))))) (q (q (q (q (q (q (w 0x1b3628a84e68d87 0x6920abc1570251 0x13dc46041a582c2 0xe9647983a48daf) (w 0x1b6e18a84c50efe 0xf0a36ec21d0de5 0x3d43b646e1888e 0x1bb611387d28dd3)) (q (w 0x89c2bbc5a90aed 0x7260e486be8ddf 0xefc01d82e30f9d 0x1afe06a843f0236) (w 0xe2e1c5841f0b81 0x284220fc92f0139 0x12c00e45c18012 0x1bf61df83c305f2))) (q (q (w 0x14ae29585290051 0x1bfe07f84c31299 0x97e12f828f0595 0x1dc42ae839f05b9) (w 0x1a02381c4c30a46 0x1dcc38488f10c1e 0x1c5c37985790b02 0x1bcc38b81fd01d6)) (q (w 0x6843b8818d0c1f 0x130c25b86ff0e06 0x1bfc30747038a46 0x148c26184b7031a) (w 0x3a411a460f8b56 0x4c40d882430d02 0x160427387090702 0x1dcc38b86f313ca)))) (q (q (q (w 0x25340758523096a 0x3a62cf85ab0afe 0x1c22098c4610d01 0x13a409882358b02) (w 0x130c4a680eb01d2 0x1c5c2cf877303fa 0x3a637f86f30b56 0x1c0a098c90d0e51)) (q (w 0x1562074c77101d2 0x183c0748503073a 0x130c29187710e06 0xffc098869a81d3) (w 0x3a4291875b0ee2 0x23bc134868681d3 0xd9c1df4131844a 0xd9e09881fd86ca))) (q (q (w 0x1bca1ffca0b1411 0x48c16742038406 0xa3e14780288247 0xf0a0c1c1830425) (w 0x11fa109c04b0882 0x26622f83d70132 0xfac1ea44618052 0x26b411e450387b2)) (q (w 0x140a09fc01b027e 0xc6c307c3d508ba 0x40c47384b68d0f 0x514297818a8d37) (w 0x1d0a081c0290206 0xbd419b414587e2 0x55c028418b861e 0xab4045405181b6))))) (q (q (q (q (w 0x36e24989008117 0x1c220abc5ab0869 0x1c5c37986c90bf6 0x59445e42ad8ec2) (w 0x23fa17ac3b909a2 0x1ce426881bf09ca 0x10743a742f585ea 0x4422684b4886b)) (q (w 0x1ca417a84c5062a 0xfce29c846907e6 0x95419580eb10d1 0x15042118425096e) (w 0x236c42485150a32 0x956276819310ce 0xcae351861306f1 0xb9e2dc82e70f15))) (q (q (w 0x3ce244848f01e5 0x113629285270051 0x15d42b984cb0b65 0x14962a887168927) (w 0x16a43b688210e2d 0x130c1fa45278b4a 0x226c20c43f581fe 0xe941ea45fb877e)) (q (w 0x165a37fc011074b 0x1c1613587038b46 0x71a04bc43f012d 0x35e0d680d7049e) (w 0x246a0d6c20f0d59 0xdfc281424f942a 0x140e26283150efe 0x320c0c1810e71)))) (q (q (q (w 0x6ac371405b80b6 0x1a7c38647078e12 0x1be435b872f0da6 0x1c2c34f87208e1b) (w 0x1ad636886f70d6a 0x1c3c35c869f0e7d 0x287a34fc6fb0daa 0x1d3a368c3b30996)) (q (w 0x1c7237bc7490762 0x1bda37dc3b107de 0x132c25f81bb05d6 0x1d32385c57b0766) (w 0x1c7435d86eb03fe 0x7fe2b285610762 0x132c25f863305d5 0x1ffc36a45618766))) (q (q (w 0x166438581ff0ac2 0xecc26584bf099a 0x27b41e246bb8af6 0xf541ec8257014a) (w 0x1854334888a84af 0x72408d46eb855a 0x7261d984cb087e 0x1bae12b83050dd5)) (q (w 0x1aec2bd81ff0e92 0x132c25f84cd0afa 0x100439e41ff8766 0x1ae439f86d50d7e) (w 0x7bc37d85650e36 0x132c25f84cd0ae6 0x200c2cc857b0766 0xeca35dc59903fe)))))) (q (q (q (q (q (w 0xeb44a242e585ca 0xe0e21f811b0706 0x135402f806105ca 0x12fc35d8803045e) (w 0x16640ff83b30996 0x6042cc81ff0f82 0x132c16041ff8af6 0x3c2f742e58766)) (q (w 0xbae17586d08bdf 0x1aee1d984bf0996 0x17ba35cc3ef0d71 0x1b4c3e681090416) (w 0x122435d87190d6e 0x7fc1d984cb099a 0x1cba084c3cf05ca 0x132c25f810905d6))) (q (q (w 0x4262be82e50766 0x1baa175c2e50e71 0x15f426584cd0ac2 0xbae1d984bf05d6) (w 0x1ae43a484a70e11 0x15e426682eb113e 0x1ca42be83b3097e 0xbae37983b30996)) (q (w 0x15cc0e484010ea1 0xb9439784cb0e42 0xecc25f85990212 0x200c35a410985d6) (w 0x132c25f84cd0b32 0x72608481ff0766 0xbae2cc88030211 0x72417583ef0d3d)))) (q (q (q (w 0xecc26684bf03fe 0x187438441c98afa 0x1b8a175c7170dc6 0x1ac2175c2eb01aa) (w 0xe0c44f82eb008e 0x135402f80610af2 0x1334386822f05c6 0x7fc1d984cb097e)) (q (w 0x166408481c905ca 0x4242cc88030afa 0x11e2cc81090f82 0x18d2084c3410bb1) (w 0x7d436741c981f2 0x10d439c41ff83f6 0x1b3c10886ac85cb 0x82c10386b285d7))) (q (q (w 0x9143b542eb85d6 0x2cc22f89f2848b 0x17b43514341804a 0xe0e102878304a2) (w 0x2340b181cd04e9 0x1db431c86c884eb 0x15ba1d9c7690dc6 0x131c0b643ef8b3a)) (q (w 0x81c443440180da 0x202221ac78104a2 0x3f43dc44a78a06 0x193c3ba8418897f) (w 0x24dc0858431048e 0xec0f586e28a07 0x13a44c883cf078a 0xa418c837d0b06))))) (q (q (q (q (w 0xc7c50d85c08633 0x12d408e8319004a 0x1dcc2d981ef096e 0x8ac2bd89a90a06) (w 0x131c2b789730446 0x10c448843198802 0xc7e4d488d908ae 0x100418f84bf0631)) (q (w 0xe4c1ca85b28633 0xc4c25d811f067a 0x104414c80a886fb 0x1aac53b80bb0b06) (w 0x3403a83bf078a 0x2ee1c0832a8153 0x160c05d81490e11 0x2a4196855909d2))) (q (q (w 0x15bc2bd87730b66 0x10c422d85fa8177 0xc3c00680750176 0x12dc25a80f9023a) (w 0x12fc1be8029094e 0x26a4263856f0632 0x25cc111822b0af6 0xcac15c40758802)) (q (w 0x10642c184570702 0x10c42d28247082a 0x15ec4d489370216 0x15bc4b982230456) (w 0x2ee03a8401098e 0x1c5c371868b0869 0x160c09483cf0196 0x104408ec3bf0662)))) (q (q (q (w 0x152411187731352 0x15ec4b9822b0b66 0x131c20080750ade 0x10ec039801c8293) (w 0x105417c833100a2 0x1c5a039c0071422 0x106c065849104fa 0x2a4198811d0252)) (q (w 0x12e40a4858300e6 0x88c3b981ef1352 0x151c0c585490a56 0x25cc11580bb0b66) (w 0x100403a856f0af6 0x12cc19e4073898e 0x16cc2a38073023e 0x15ec4b9822b0176))) (q (q (w 0x1ce03a84c70ade 0x1c5c371868b0f01 0x1cc18f88fe80eb 0x1b9a039c4010176) (w 0x2a60ff86cb040e 0x16ca05dc9170945 0x4762b785750456 0x160c0f5411f8af6)) (q (w 0x47c49b803b0ee6 0x88c37186f30352 0x15d40f782290456 0x47e2bd84011476) (w 0x1db43b085170e51 0x1624352867d0ed2 0x28ec17783bf0836 0xd42bd810b0eb6)))))))))) (q (q (w 0x15ec285811f09a2 0x1b22039c0730802 0x13443b686e30bba 0x11441db8420823f) (w 0x842da80150272 0x52631b863b0bf2 0x129a08ec1bf0239 0xf4c45641eb898a)) (q (w 0x20920ffc6a1141a 0x241213ec1a901aa 0x7ce0d4848903e6 0x1d6a0d1c17b0345) (w 0x3198852 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,218257487577106),(10,224855228514332),(16,213860246470686),(25,7822248249101363986583),(26,129758010237125),(27,106663500800151),(28,873787398487720084),(31,37783101322572609461329950),(35,16980582641),(38,112712022794389),(39,138553499271261),(40,8560068465856640999560),(43,93694961005834405761302547),(44,11437373174605322559519),(45,873798943896756375),(46,968380583385489559),(53,27505866598602031528951835),(54,136904634491092),(57,1121528264315855017),(58,14020660531781103419517),(59,33852800929542432855785502),(62,1896117159223287861),(63,11363613216609780801565),(65,106115154436265),(66,12886220955),(67,102265185853589),(69,105016045346974),(71,8154307658476785270941),(74,129660762420795607546544150),(75,9335137998564702724284),(76,1013430876867526815),(78,9445746396615688061084),(80,873803341943267476),(83,9445737374571684036767),(84,105565331554361),(87,11806479192865420738589),(91,105563922071703),(93,563009331613106212),(94,3763424048353619796005),(97,7600900822769125843102),(98,11476992165),(99,126456052408487),(104,1121528813870030973),(107,6247170344760360220979220294303762),(108,22971509232241996432949276),(109,1878057675569782834),(114,76171181910645516603883612),(116,1117025214511505577),(121,1324112719359836199),(122,70730646814523108365762673),(128,64987179291726390381420702),(129,71032915225967506482290846),(132,32342123319908009335046172),(133,123709756711108),(134,1139547610023387317),(139,6166585413865649138679527527186440),(140,10921224623563372568584),(141,139103322153108),(142,75264487753124319992651945),(143,107603585505242721069465725),(144,846777897163530409),(145,633895727164397243246023319712),(150,70126220762173494508462216),(152,959378883769442473),(156,1342104578082299938),(159,7010605020657361379482),(161,127558852665547),(162,131955757621360),(164,3858471302541530364795837063407987886681055266),(166,1121502422638174372),(168,130305819451548),(171,72846082666534654589804701),(172,1603409575146987618),(178,1121523864792670377),(180,824258248953856148),(181,72846451614928575923609761),(182,1121523865262653609),(183,11437233557518980358191),(185,6369414459848786694579663816376346),(186,11437481256048577101871),(187,1711436584051974173),(188,869297544702107805),(191,127558852403371),(192,14631469139),(193,1044962122109862046),(194,8302034753246813757629),(197,8560329698827103183043),(199,4612194981814492168239),(200,13577366650333440614441),(204,11585118262331840045098),(205,77378779596215884843425952),(209,1080968925809016997),(210,1080994215583162542),(214,810740300024061992),(223,1139547609352544425),(228,1040449724912836771),(235,72846082535912671397879968),(238,11806208975238511042597),(240,93696215424967663082061846),(241,1835220),(245,136904701567177),(249,15385543880822936215593),(251,52177918696914427649436388845980712978),(254,15906545869),(255,69823694298985043343114423),(256,846777347407716521),(257,12214804537),(260,105565196853305),(265,123709353795741),(279,8486470664937690136756),(282,1925178),(283,14363033683),(290,5111761489374380270404579468230712),(291,12080865429),(293,77380144848943669944123561),(294,37783101322573157069447209),(295,9445782428160882155680),(298,2329668624930362660831316705597036632010455580619219214364),(299,9335020892328329527478),(301,22971952030670855738851356),(303,77378779596215884910428319),(304,1603350194001715241),(305,869297544567824553),(308,112163139592373),(310,1139543211641413805),(314,864795044787560597),(316,1135019818925662388),(318,3984938117768413618217),(327,927847638929727662),(332,105565935583414),(333,14429970591),(335,114855812059152071080288309),(337,136905372786913),(338,14056711752231344865312),(341,113262516879511),(342,11438017259179817222312),(343,136904835916000),(344,869299193969549478),(345,15385147566257502584885),(346,554655172902200408274694365240),(347,1878102211830980715),(348,14020660535082456924340),(350,195719647174733),(351,127248629947862054278234165),(352,1638485),(353,14020660535082456973498),(354,37783101291021020971835433),(364,127243058445614023782727747),(366,1638521),(370,119860995301469),(371,14499451614501533876242),(372,122060220784841),(373,105565197238329),(374,14228717637),(375,1794172),(376,1459212463790161989),(378,139104932667561),(381,121509458256021),(383,1121520015763841193),(384,7932973754488771240105),(385,1603410125640269892),(387,140754200109225),(389,7674777890300112691336),(396,138553499222109),(401,1035950524204638402),(407,7932973756138441334953),(409,136904768413877),(416,77380107905919774847672479),(421,1053954476615459010),(427,129661279064764051601571908),(428,1736904),(429,127008492937423),(435,1067470222628659369),(437,13577312606038266601520),(439,1080995317913600191),(443,13577884594527158501441),(444,1396233544444313662),(445,8892375605648972603550),(448,105565600006207),(449,563012080190791721),(452,123709488226505),(453,37783101322573159217193033),(464,8855491066420986871864),(466,72544109475052479235801224),(468,279807698323324831315656048672),(470,105563922088085),(471,26374594578),(473,8855491096660710932530),(474,218259165700130),(484,76472675617394961736442004),(486,77379554490089512920924309),(487,102266796671027),(493,1040453574143320214),(495,1860040527677186101),(496,76171182126845788119548072),(497,1044962119492493481),(498,136905372401833),(499,37782916652443498103365680),(500,767595366769121160316886384678),(501,8560329704325131124887),(502,2031828),(503,139104932921537),(505,76473745609623721663537237),(506,1085494516138827945),(507,136904701305001),(508,6973698017312745242760),(511,8523323609692205654185),(512,136903896236201),(518,68623626614880074489707731788935872571),(519,12765570287955625025562),(521,136905372393641),(523,968387181864665239),(527,9445746396615688061077),(535,29017651170518961221894172),(537,56221691984918084860682260),(540,11585118260682169860122),(545,1139534415682609309),(547,139103053717676),(550,132507192090782),(551,123159933796447),(556,1121525515335098537),(560,8302025743298780053678),(563,842274297670394025),(565,11363757365882918445097),(566,9335137999114458538165),(570,31133455732202860324511785),(571,1835093),(576,8818602124757169373347),(577,11437373169107428778022),(582,26106159122),(585,9298280532615622033592),(596,72544035498905756379357242),(599,13577366650333441122352),(618,1035946125218586774),(623,1630365194897940554),(624,623994323982949552891488075886),(626,139104932921569),(631,1121499123700572329),(632,117660831694999),(633,70124486763725866201800840),(636,3320792278522405650501),(637,1711436585461260333),(638,14021128846211247677481),(645,138554573168874),(646,128650444660839),(647,131957302050973),(648,1067481769648562348),(658,1396221443440074807),(659,89469993399456452810448932),(661,132507192058014),(662,131407411994782),(664,14362935417),(665,594269254085536595229594140808),(666,1896084170183860260),(674,139104932602039),(678,69521056876091379293683749),(680,1396163717603221559),(681,4612100385330925314068),(691,8523364145387386757278),(692,93096586134130792159707156),(696,1153058409308233897),(699,1121523865665151160),(712,19647221536770241075609620),(728,16644751572),(730,213859441066002),(731,8781690621113876734121),(732,216058464321554),(733,1071983719337238694),(734,220457182003228),(735,224855362748446),(737,107214598815895),(738,3481897),(739,3547457),(740,227055728476210),(741,213310356422684),(742,22971951976621062603735068),(743,217708402933788),(744,99517682000020),(745,222656205258780),(746,231453774987314),(747,132507057873052),(749,217708537167902),(750,881488572200549796995114901545),(751,72844901930781155104465056),(753,3383643),(754,3416379),(755,14314907612571175788578),(756,4612172439626495467540),(760,31132348864494847419252744),(761,3449129),(762,1711436584052072507),(763,3547433),(764,3186987),(771,208915598319661),(772,3449141),(774,3547445),(775,1044962122244219078),(777,3449143),(779,896339318498755681022972084266),(780,3383611),(781,229254751731762),(783,69823399142077063520346248),(784,3187007),(785,69521167628622212755800213),(786,3350847),(787,131954281685163),(788,120960574922953),(789,6715425559490263998505),(791,9187406390848056967318),(792,122060220588191),(793,136905372475573),(800,4612172442925231677460),(801,309508586679025420711510655004),(803,140754200355017),(806,3449175),(807,13624737989),(808,1603350193733214249),(809,3416427),(810,117111747289236),(811,96718677764131257345040425),(813,544994935116832809),(814,3449189),(815,3481957),(817,864783495552565305),(819,1040449724912951465),(820,3481959),(821,1711436585125765173),(822,3383659),(823,3481963),(824,1736777),(825,4612194960923368546345),(827,1925244),(830,3481969),(831,1896135296467787826),(832,93698835389545637040545830),(833,136904701452472),(834,8892344063958369992840),(835,1044962122244219075),(836,11363757331797856657449),(837,16913350765),(840,563016481458847800),(841,37782916629923850497703956),(844,8301994212603360493704),(845,1044962118888358051),(853,14295793821),(855,37783101133395034013868073),(865,8892402623947866644649),(867,1753185),(870,1062978718233084015),(875,1711436585461620827),(877,75264487748620720365183112),(878,136901614280758),(880,139102516510868),(884,72544183289037726447747240),(886,139104932602037),(887,1121523865665151157),(890,14020088508102268690485),(891,14631485523),(894,990909029500231852),(895,72544109475052479235801256),(896,138554169327684),(897,9335115474518916210876),(898,9335115474518916210869),(899,12483723315),(911,1603340845535633449),(937,1042464293988116463651232563221),(938,136355146301539),(939,64382827035356422594650261),(945,131957099831405),(946,1040449724778659998),(951,76171181910646616921276484),(955,1612398074918617126),(956,76171182108810498486485160),(957,1071983718397690025),(958,215509513912350),(959,127008492937417),(960,1711436585125814325),(962,3383607),(964,13208377722364716572713),(965,216059135492124),(966,136904298733751),(968,1753161),(969,93695551328666912121307177),(971,11363865416539444756516),(973,8892344074403931758751),(974,842268249215500451),(975,131405465510046),(976,1630371791967707210),(977,1630365194897940522),(978,8560329686730864517286),(979,1040432131384615062),(980,1736825),(983,3383655),(985,136905372737705),(986,968378385838825631),(989,9445746393866908729503),(991,127008023060630),(994,195719982514212),(995,1711436584387829820),(996,544996034964029478),(997,37783101309035419548426281),(1000,136904768397481),(1002,4464364296557258113044),(1003,139101912703165),(1004,77380144655277889508679840),(1006,869299193969549462),(1007,127006881996971),(1008,123709487833238),(1009,136904768757953),(1010,3416445),(1012,120960574922947),(1015,1603350194404778020),(1016,136902688022697),(1017,563016481458626613),(1018,136905372737737),(1019,139104396091548),(1020,3416421),(1022,3416373),(1023,140754200043701),(1024,195720318345284),(1025,140754199961781),(1028,1071984270166909129),(1029,869297544769233046),(1031,1040437629345521833),(1032,37782326334113491792052260),(1033,1035941177416278213),(1034,11585118262331840045082),(1035,869297544769216676),(1036,1711436585461309493),(1037,1711436585461358651),(1038,13208364209366475923529),(1039,13208377722364716834889),(1044,130857454854183),(1046,9445818456959310553295),(1047,8781695141206379913374),(1048,12214247475),(1052,1085495069048692899),(1054,3984938108422833217577),(1059,1711436584052072501),(1060,208915598762076),(1062,11806208971939237896224),(1063,195729177788484),(1064,208915598762044),(1070,13577312605488510935113),(1071,1121499673590669476),(1074,1071983718196240547),(1075,13577312605488510672937),(1077,855785096552505507),(1078,1860040527677153333),(1079,3449191),(1080,13208364209366475661353),(1081,11363577186163293044772),(1082,9187518998432739565704),(1084,1603340847884443689),(1085,14295400517),(1086,14294753301),(1087,1612350796187099206),(1088,15034138745),(1089,563016480049299512),(1090,563016481123303480),(1093,1612415122651021382),(1094,1711436585461702748),(1095,1603343596931948585),(1096,1071984270166532259),(1097,1657393389933281360),(1098,13577312604387119996969),(1099,195724143591527),(1100,11363464597822077575204),(1101,128656686538949),(1103,15705358435),(1106,1794106),(1107,855784546662473897),(1109,1157531219791372454),(1112,11806425167262682431529),(1113,196819964190758),(1114,72846562326919315621159088),(1115,123709488226502),(1117,15033704603),(1118,136902688047273),(1122,11363865418738669363250),(1123,136905372475561),(1124,8560329704875088339145),(1125,1711436585461702716),(1127,737338),(1128,7859249836836194402440),(1131,1638497),(1132,1835208),(1133,195720318378052),(1136,195728774242372),(1137,15704498285),(1140,123160268906652),(1142,100066833408057),(1143,959372835851509917),(1148,2072682),(1150,1835095),(1151,1835222),(1156,13171227499348166475796),(1157,1736801),(1158,1085498367583903945),(1159,1071983718196240559),(1161,563016477834649641),(1162,77380144848956864553558189),(1165,128106796474565),(1166,14295400541),(1169,1835129),(1170,2031840),(1171,120960574849045),(1174,128656283213930),(1176,1603343596932210761),(1178,1896077572711030825),(1179,123709756711060),(1180,112163609436357),(1181,1049462422531268756),(1182,1342130966160039973),(1183,77380144857966262831554733),(1184,98966516719765),(1185,8892344074404200194208),(1187,14765695045),(1190,1085496718383702182),(1194,11363640238757300838436),(1196,4169459615445604016169),(1197,563009331411722281),(1198,1121498016336224293),(1201,139101912670389),(1202,4612172461069388365874),(1203,136904298733749),(1205,89464679908407982143356964),(1206,616566079247609626062098907298),(1209,136904701313193),(1211,1711436583985127484),(1212,208922041360492),(1215,1080969476504428716),(1216,4868350291209779315008970356457608),(1219,2804202359321729925138),(1220,9334921801040624099485),(1223,1080969476370210990),(1224,130305551278274),(1226,544997684500004920),(1227,8892344074403931758752),(1228,76473450484245342916714665),(1232,9445818456959444811977),(1234,1878060973500547109),(1235,136901614280841),(1236,136904701288617),(1237,1067465274222354596),(1239,8486331036854419472534),(1240,77380144857966264442167465),(1241,869298094457921684),(1242,563012082405703748),(1243,195721459228708),(1245,1711436585125814331),(1247,136905372377257),(1250,136905372541121),(1251,107214464581781),(1253,229255422951492),(1255,9298240005718077505736),(1256,11437233557519181594646),(1257,120960574890179),(1258,116561924366499),(1259,1603402427918024807),(1265,98966986522773),(1266,119860459299015),(1269,123709890928812),(1270,100066162565269),(1271,999917326991343765),(1273,77380107905923623541080224),(1276,2072666),(1277,74960485212608110951465124),(1278,846777897163497635),(1279,8892398125847408255189),(1280,1040435979876753583),(1282,105565331071033),(1283,136902688039081),(1284,1040435979809628329),(1285,113262651236535),(1287,1157548814259364036),(1290,1153045213423902880),(1294,1638487),(1295,1753288),(1301,869298094457921700),(1302,918840439138066596),(1304,123157786034344),(1306,206721072414841),(1307,72846562344933714600403120),(1309,138554573144173),(1310,1835081),(1314,1753209),(1315,1135019818925662394),(1327,7121267470700773654676),(1335,8191322743263917785246),(1339,106663500767381),(1340,968382784556253333)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2443133,get4 s2443133 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2443133 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68e16781a30591 0x18a032c00700c9 0x1c03c4063800e 0x260048078800f) (w 0x3202fc05f0019 0x124006407180e2 0x1260ec8680801b 0x66a03cc1f10b21)) (q (w 0x10f44f5846f08e2 0xe8c1b888b68337 0xcae10f83e2863f 0x16e02d80710071) (w 0x70a038c3150c1d 0xb2a020c1af0082 0x2d41bf80a70f3e 0x14243fb851102ae))) (q (q (w 0x133c361855f0a02 0xf520abc1a1073e 0x131418a83a508e6 0x1fc4008864710ea) (w 0x941b983cc835f 0x21f40e3432d8746 0xdc620d89468663 0x84c04e835f063d)) (q (w 0x1921b9c967077e 0x50406440658146 0x42c4f5858501be 0x2c32a82fc8193) (w 0x58c34189a901c6 0xdf610e81d303a2 0x2ae14180ab054d 0xe94008822b12e5)))) (q (q (q (w 0xa9e32383150b52 0x191a110c2210aed 0x6f42c5437f8b36 0x1fe43f2861b0fde) (w 0x1e940f241bd8912 0xe961b182fc8727 0xf3601b809f0011 0x27e1e6809f000d)) (q (w 0xb1c05a819f0039 0xb262d582690592 0xf0a1e6c52b0ab1 0xe5419e43e3887a) (w 0x117422f8028867b 0x104649f89ea872b 0x92a0bbc42702ed 0x92e2d581a1073e))) (q (q (w 0x163220ac0350215 0x117c31842a5854a 0x126c1b885888843 0xaaa1b8c7f90fca) (w 0xd7c1df41898312 0xaae00e89eb08fa 0x1b221c1c3830d91 0x1dcc38b86f30ce6)) (q (w 0xf5c05b847e8853 0x161205bc21312ce 0x1b22081c2990206 0x19842fb87290a4e) (w 0x30c51d80cb0946 0x12c40d381030b02 0xf4c190862f098e 0x3405b845d08be))))) (q (q (q (q (w 0xd7c1b283c3082a 0x246c16d801b087a 0x2de2cd896705c6 0x12c4006813f0191) (w 0x30e4f5859b0636 0x1dcc38b81fb07cd 0x139a081c6f31476 0x40c29b81a50c4e)) (q (w 0x1c240878125031a 0xc8427780e10016 0x8c14d80c309ae 0x259c00989ef004a) (w 0x27c4f5859b0ada 0x10f44f2821307ae 0x3dc53740238216 0x9609083f901f6))) (q (q (w 0x30c00682950191 0xd6c18d84b10052 0x8c210802509ae 0xefc1eb89eb013e) (w 0x2dc50783c50216 0x166c10980130ada 0x96214876c8047 0x27bc14d813f0e12)) (q (w 0xbf404f83c5001a 0x11bc21e89eb07ae 0x166c10989670862 0x27e34387d10666) (w 0x341af869b08c1 0xefc1e182fd0396 0x15d4343831d013e 0x259c1f0409f8046)))) (q (q (q (w 0x1604199859b0fa2 0xccc3e8809f0ef2 0x8e2cd89670046 0x37400e82f700bd) (w 0x229c0bd812501c2 0x62425e409f81f6 0x27c26b81071402 0xf0c4f6821d0666)) (q (w 0x117c2378a0f0052 0x8c1ea83d908ba 0xf12011c2130026 0x117c4f685c305fa) (w 0x32204fc3d507b2 0xf1400681cb0f3a 0x27c48d831b0962 0x10f44f5843f09ae))) (q (q (w 0x15cc1b988030452 0x1b8a011c0230ade 0x30e3b980b78bd2 0x161409e84e709d2) (w 0xf5c014819b0e12 0x8b41a48a770682 0x10f44f5843f13c6 0x131c18e84ad0636)) (q (w 0x8bc08583bf0d56 0x15cc0f7856f0046 0x1abc3b640c98076 0x40e3b986f30dc6) (w 0x20c447080d51211 0x16043b986e30d92 0x27415d85970ede 0x6450a835f098e)))))) (q (q (q (q (q (w 0xbec48d86231322 0xec06482e305b6 0x15cc0f7856f0046 0x39427b80b68193) (w 0x39620d843f048a 0x1c24072824f077d 0xf4c0f6827b052a 0xc7425889f30052)) (q (w 0x88c21084d7075a 0x24ec01d80c90f1a 0x15cc0f7856f0046 0x121c50a831e8193) (w 0x3961df83c3075a 0x41e4e389e314f1 0xb8c487852f0e01 0x110421f8107078a))) (q (q (w 0x88c26b80e50836 0x15bc2b980230f1a 0xf5422f845d0052 0x27b41f140e58192) (w 0xf6422f80e5013e 0x1c22064c0c907aa 0x8f42708a3b016e 0x1f7c28a852f06de)) (q (w 0xec17584d7121e 0x190438b40b7848e 0x5f42738a3b0ee6 0x49437187090a66) (w 0x15b405b846701f6 0x1db205bc03b0026 0x3963b987170706 0x15d4111810f8dc6)))) (q (q (q (w 0xbf400580e7016e 0x23401489ed0a26 0x117422f8019002e 0x16a41ea83d9020e) (w 0xefc32780c90b36 0x43a046c0230786 0x8c064859b0b52 0x8f40618708816f)) (q (w 0x28ec094897f0c4e 0xfdc22c80fd0152 0x1f843b280b7098e 0x9e44f18a7709aa) (w 0xbf400c801b009a 0xec123808d05b6 0x16a400983bf0786 0x13601180c90b36))) (q (q (w 0xf544a089390789 0x11bc21e844107ae 0x13601180c9009a 0x12f2046c13d09cd) (w 0x2a628a853b0232 0x2de22984550bb5 0x1c2408189670049 0x15ec2c182ed139e)) (q (w 0xb0a061c0730d92 0x197c3a786a50b06 0x13439c89310846 0x1dcc3b4876d0f1a) (w 0x14343b040c98e52 0x19f4194889481cf 0x122c4da88490d4a 0x40e026879081fb))))) (q (q (q (q (w 0x1ffc37b827d0dc5 0x4662d486f3009a 0x4863b682af01cd 0x1314081c1030e51) (w 0x4841ac876d01ce 0x4863b680e7098a 0x15f4371883d0e11 0x166c3c687171006)) (q (w 0x4fe1138574827b 0x2362073c0e70ed9 0x484073880909ca 0x191c46c417d8a2a) (w 0x30c3a741898b66 0x1c5c07e84230192 0x1ca439c87730ec6 0x5f40c481650d92))) (q (q (w 0x1db409080e70ed2 0x48407385151012 0x30c404804c8187 0x39c09085150312) (w 0xe941e240c382fa 0x48406185748193 0x3f609087e28187 0x30c15388d90186)) (q (w 0xeca061c0e70242 0x120c379417d8352 0x190c2c541898e92 0x66e31686a30156) (w 0x1dca0d2c0c311fd 0x69e0d2812109ca 0x1bcc2c383f701c9 0x72c19986e28397)))) (q (q (q (w 0x1bcc0d380e70242 0x69409086f30442 0x3f607e81a48397 0x8dc39c87530ba9) (w 0x16e4075805683db 0x19fc24a8497096e 0x1643be81ed126e 0x1a8c34986130076)) (q (w 0x1bd412881a903e2 0x62202bc74909da 0x1f4436486131052 0x1fe42e2825480b3) (w 0x3ac0c486110c2a 0x195c05788cf096e 0x164316867b0d46 0x64c0f781d908d2))) (q (q (w 0x1b8c2ba87d10d92 0x72c07e871700ae 0x1da428d8519034e 0x4843b680e70186) (w 0xf4202cc1a50a2a 0x1e2c326877d08aa 0x109c21282530336 0x154276888d0b16)) (q (w 0xb9c0a7896a8313 0x141a182d909c6 0x2ac05780b70efa 0x193433785c707a2) (w 0x1a8c35286a90be6 0x12dc18280eb0312 0x64c0f784ed096a 0x15d402a87d10d92))))))) (q (q (q (q (q (q (w 0x6d42b285630e92 0x1640d888cf0366 0x3f438b80570dc6 0x146c28c81a70396) (w 0x4843b680c30ed2 0x15e07381a50a2a 0x160c16189670571 0x161c2c484230e9e)) (q (w 0x1663b4876d09da 0x1b8c379822b02f9 0x166c4b3878d0ae6 0x6c436e87068157) (w 0x43407a40af8e12 0xfec39484c509a2 0xcfc06b40b78afa 0x11426f80410686))) (q (q (w 0x1964330866d0c1a 0x1b2443c820501aa 0x1c5c26284d10ec2 0x2dc371876909d6) (w 0xb0402b876d0156 0x1dcc3a7818109ca 0x1061dc805905de 0x19ec32e854d0939)) (q (w 0x1db4275871710ce 0x16610e86c90916 0x1ba2020c04108ed 0x256437140ab8afa) (w 0x235a05bc6c90e2e 0x15d405b89a70db6 0x2de3ad876d11fe 0x1d6c05b811d0d8d)))) (q (q (q (w 0x2de3b4805707de 0x1d6c05b84c511ad 0x26c4c480b8816f 0x89c13582c7059e) (w 0x2dc39c40b98b3a 0x1e240f98664816f 0x1d8439c85450de6 0x1c5c05c80c38dc6)) (q (w 0x2dc3b4876d0326 0x6fc50f40b9831a 0x225c42f40d785ea 0xea433d823f0cba) (w 0x84405884eb0a7e 0x15f4376871701ea 0x1b243ad876900ae 0x1c5a073c7610eda))) (q (q (w 0x39c37180c312b2 0x1da406b86c90172 0x1ce405b80570eda 0x8cc09f82b8816f) (w 0x19141a280030272 0x541c387170bfa 0x12bc29e88670ba6 0x19e43d087a30322)) (q (w 0x236c32c87f90cda 0x1b241df82e3006a 0x106c216842b00e6 0x142c36b88490e9e) (w 0x13b43ad873900ae 0x1db402080b70ee6 0x259c37440038ed2 0xdd4005896c802b))))) (q (q (q (q (w 0xe8c48d82fd004e 0xefc1bf809d06be 0x15cc11480f50426 0x15f421f876d09ca) (w 0xc2cd880312ce 0x2572013c0410e72 0x18340e081c30482 0xec17188db0cc2)) (q (w 0x2bc384811b077e 0x10fc2b9857d03de 0x9c37180358b36 0x13ac02087390006) (w 0x12a2013c7690eda 0x1b243e581190c8e 0x10540fa85730456 0x1e342d486f30ade))) (q (q (w 0xc37186f50e2e 0x1db427580410e72 0x142c3b987690916 0x6d42ea40af804e) (w 0xd0c20486f30b6a 0x87406685cb085e 0xadc4db82bd0f42 0x19ec33c865d0ca6)) (q (w 0x10402b86c906ee 0x2bc245800308d2 0x94c27585890102 0x1c5c3b687691196) (w 0x207205cc0270ee6 0xadc3b087490cca 0x8a44d487290046 0x15c4b380b90fe2)))) (q (q (q (w 0x122c02087390006 0x2bc01387730ed2 0x207c3f887288007 0x21bc4d487490ec2) (w 0x1da4001876d0d46 0x1dcc1c5875a8047 0x24c439c81bf009a 0x1d3c01188bd0e52)) (q (w 0x1db402b807309d6 0xc351865d0ed2 0x219c38b40238452 0x21743ad40278eda) (w 0x16405540418eda 0x103c22786ed07e6 0x1d6c05b841d0772 0x1ac011869d0bc6))) (q (q (w 0x137c1a1833f026e 0x1e8c099857b0e9e 0xc352866f0eda 0x15f438480570ed2) (w 0x4341bf801480b3 0x5602c857d0046 0x259c3a485250de5 0x24c439c804d027a)) (q (w 0x1c2402c80150e52 0x1a8c309865d0afa 0x13ac01186c90006 0x563b4848b0eda) (w 0x1d3c0c084510819 0xfc2ba84c500da 0x122c27587390632 0xbc201fc75b0ee6)))))) (q (q (q (q (q (w 0xfc1dc84f90292 0x12bc29e8729070e 0x4d44b3875b0082 0xb541a6814d0e12) (w 0x89c06580cd01a6 0x1dcc01389b711c2 0x13ac3d184df002a 0x1db402b80230d92)) (q (w 0x19f4351865d0ed2 0x1a742f186a50cde 0x24d435140158006 0x1b8c3b4876d0006) (w 0x1bdc2e44023802a 0x1bcc03981a90916 0x13440f1811d140e 0x1a743b480230d92))) (q (q (w 0x8e00a86e30006 0x15c01180410e51 0x13b400186a50cfa 0x8e3b4876d0ee6) (w 0xbfc38b8251057d 0x1b8c32e888f0d92 0x19c4394876d0ee6 0x1da400a80030d46)) (q (w 0x20043b0403f8046 0x11bc171877f0083 0x15a401d83c3078a 0x81c0728a07060e) (w 0x1b8c3b984ed0e2e 0x47c3f140598eda 0xfc026877300b2 0xc35186090cba)))) (q (q (q (w 0x1360118769002a 0x1cc02cc48b0cfd 0x1b241fb86f30352 0x1a9433e8057004e) (w 0x54371877309da 0x1a8c437881f0ec2 0x1d243b687690006 0x1f43794027809a)) (q (w 0x16a43c685730ae2 0x1db440f8761004e 0xc351886f0ed2 0x1343a480150dc6) (w 0x17742b740278046 0x15e17f85a90d92 0x1ce3b9876d01ca 0x1a4c01d893700b1))) (q (q (w 0x281c37981a903e2 0x15c38b825100e6 0x1a8c32e80270e52 0x1da43b684ed0006) (w 0x8c00a86e30ee6 0x1b22011c04d0e92 0x8c01f4027911e 0x24c401a80b68047)) (q (w 0x1da43b6867109d6 0x1b8c00186a30cba 0x9a01ac023002a 0x8c01a872905ea) (w 0x1a8c32e80150dc6 0xe3b687690006 0x8e001857901c9 0x9e02385790005))))) (q (q (q (q (w 0xd63b981bb0951 0x1bbc19984290469 0x131427280030dc6 0x39201fc7f50eda) (w 0x1fd426284e50fc6 0xb1401a403f807e 0xfc3b086c90ee6 0x15e43c686f30eda)) (q (w 0x8c2b784cb0006 0x1de201ac56f0996 0x200c01f858112ce 0x15bc26580030af2) (w 0x27201ac0350dc6 0x1a411c404d887a 0x843c5813b04fe 0xe34324864b0bf2))) (q (q (w 0x126c2a080cd069e 0x19f430c87ef0ca2 0x1a9434e851d0cba 0x26ec126818f0d46) (w 0x13dc24487090486 0xc26e85810326 0xc943b987170eda 0x166c2d486c908d2)) (q (w 0xfc3b080350b4a 0x14e42c08002806b 0x259c3c6862a807f 0x15e01f87090d92) (w 0x2a44f2815b09cd 0x27ac21e81cf1356 0xefc0658211001e 0x17cc33e8527112a)))) (q (q (q (w 0x1a8c352851509ae 0x1b8c199821d1006 0x39401289bb049a 0x161c00180570e2e) (w 0x14e439486c909ee 0x42c01f8709006a 0x56c4d584e680b3 0x73c0258a4704ee)) (q (w 0x145426b80cb06fa 0x1b8c199821d0176 0x3940128243049a 0xb8c32780570e2e) (w 0x13dc2c3800300b2 0x1c2401a85390d92 0xd41ac4025807e 0xc33b8025007f))) (q (q (w 0x21b437940258a72 0xec48e858e80af 0x9442c081c711c6 0x1e3434487170e12) (w 0x197c379860d0d4a 0x17c43e280ed0cc2 0x7bc117800f05c6 0x169401a87290ae6)) (q (w 0x11c3b982a30ec2 0x943b6803f01aa 0x1ca43c886c90dc6 0xe74026400f806a) (w 0x16044718370809b 0x222c23a86650e12 0x1224026809f060a 0x1e4431987170426)))))))) (q (q (q (q (q (q (q (w 0x1d8400788030de6 0x16943b9803f0546 0x1ca4012876d008e 0x28f4007c6c9006a) (w 0x15fc00140258e52 0xfe01289c5006b 0x1663a4800f11f9 0xa1c05684510129)) (q (w 0x6e4017802b036a 0x3342dc86250b7e 0xc243f7863d0c7e 0x1a8c35382d30cba) (w 0x1d3c02786d7136a 0x15fc3b984890eb6 0x12ac459836d0a3e 0xae1e584890d92))) (q (q (w 0x32c017c5350d45 0x22ac3a7885f0dae 0x3ac07686f3007e 0x1d84007875b0d92) (w 0x1dcc4e2876d0ffe 0xb9201fc0250dda 0x1f941b8858900da 0xc9401f802b0cca)) (q (w 0xc15087610912 0x27143b6877309ee 0x1d6c01280590dda 0xd84468402b801e) (w 0x1aac2558449060a 0xb8c0c0886f077e 0x1b5c4da89650d46 0x12243ad874f009e)))) (q (q (q (w 0x1d842bf877309ee 0x2714008876d0006 0xac00780250dda 0x9c249402b807e) (w 0x8740158025001e 0xfe00781e2804f 0xb8c33287770675 0x238c38084cb06e2)) (q (w 0x563b98489002a 0x160400a8583009d 0x1b2407680110afa 0x943b080270de6) (w 0x1db200ac03f001e 0x1dcc31680471162 0xab415a83810c26 0x9c37981f9002a))) (q (q (w 0x1d84007875b0d92 0x1dca00ac02b0e2e 0x1640d7804701a2 0x1bfa00ac025002a) (w 0x16432383150b4e 0x9e01284c5001e 0x15e40138015021d 0x1604518402b8006)) (q (w 0x1660078015007f 0x197430483310941 0x1a2c03a848b0d46 0x81406a80590ed2) (w 0x11c3b982510d92 0x1b8c01387170056 0x3c3ad890b002a 0xae01786d6804f))))) (q (q (q (q (w 0xac017c57f0e9d 0x1b2406a800f0eb6 0xc3b680270ec2 0x9400a86e3138a) (w 0x944e280030cee 0x5401186e28007 0x1a2c4ad40238006 0x8c023803f0ee6)) (q (w 0x5437180030e2e 0x1dca001c00f0d92 0x1722007c04f0b1a 0x18a00ac48f036e) (w 0x8e3bf87bf014a 0xc364820d0ee1 0x9e1218882804b 0xae00184130069))) (q (q (w 0xa9201fc3e50005 0x2c412885830702 0xfc0f782290dc6 0xc20d88c70e2e) (w 0x1d6c02387730056 0xc266816d0862 0x106c442402b806a 0xfe3f28818806b)) (q (w 0x15d41e181ef1189 0x12241df815900b3 0x9240d5876100da 0x18e01587fd0ff2) (w 0x1ff412481ab00b1 0xc03184c70056 0xc03184c702da 0x13dc3d9876c80b3)))) (q (q (q (w 0x161c001866b001e 0x16602c87e50492 0x102c1da80bf0871 0x1a649e819880c7) (w 0x17940d580631349 0x1f94124858d0cd6 0x714033889880c7 0x19e3fe81ab0492)) (q (w 0xd5421380630b9d 0x19ac0aa82490b1a 0xeec21780670fca 0x55423487fd0382) (w 0x19ac1aa84990c36 0x19c3f282490b1a 0x24403440638356 0x5cc018806f003e))) (q (q (w 0x17842f281ab10a2 0xd542e985fd0b7a 0x19ac0aa82490b1a 0x102c00fc0670fca) (w 0x17940cc8815017e 0x1f94124858d00ce 0x1634107807e8063 0x1dc43fe87e50492)) (q (w 0x14ac020406980b2 0x1ce41e0879b05c6 0x13a42c7841b008a 0xb7401d824b0d86) (w 0x7043fc87e50ee2 0xfc3b687fd0492 0x1dc410781ab00b2 0x2fc0fb403f80b2)))))) (q (q (q (q (q (w 0x186c018801f0002 0xd542de84990bc2 0x1f1c335858d02aa 0x1f9412481ab0eb6) (w 0x603480670bca 0x401f820900c5 0x1643b881bb00d2 0x423586c88003)) (q (w 0x63fe80590ee2 0xc20980790de5 0xc64df8002803f 0x1b8c20985530de5) (w 0x231c38b87730062 0xfe023804f0006 0xed402b40418076 0x17fc30180cf091a))) (q (q (w 0x2044154884d032e 0x1aa414081a90b8e 0x211c15286f30d3a 0xf4103841304a2) (w 0xc401f80b10dc6 0x4442bf874f009e 0x11c3b985390eb6 0x11600188c70e2e)) (q (w 0x1e2c1c284f506ad 0xb8c2ff86010042 0x21341e281970212 0xa0414185c70552) (w 0x204402186a70d52 0x10401f800f054a 0x14e4088874f009e 0x1d6c05880450ed2)))) (q (q (q (w 0x231c38b8251040e 0x1bcc0d480470ee6 0x2292007c0030826 0xac1e1803b003e) (w 0x1c5c05886e3001e 0xc43ad8003118e 0x13340b28574801f 0x235a007c00f0006)) (q (w 0xc0f1811d09a2 0x3e47f800f0eb6 0x7e00787b30005 0x861ac800f0206) (w 0xc01087f10dc5 0xec43d88008057 0x6a40f882510d26 0x1a8c32e8a070de6))) (q (q (w 0x7c3b684f70f02 0xbfc38b82f50ee6 0xac001800f0042 0xebc2f580f28063) (w 0x15433f828103be 0x1d840f5874906f2 0xf430989370062 0x1e0434986a30076)) (q (w 0x1bcc0d481f109ee 0x44400f8a070eda 0x1dcc01582510376 0x8417f871705ea) (w 0x1a8a00fc003001e 0x10043a78977057e 0x1dcc01582510e72 0xc17f871705ea))))) (q (q (q (q (w 0xe0078021003e 0x3e00e89eb0c51 0x28da00fc225102d 0x86059847b089a) (w 0x14b2015c00d0785 0x9ac515403180c2 0x55c28387d6807b 0x10f44a1403f8496)) (q (w 0x10e295882e8083 0x236a022c3670e09 0x11741ad4047928e 0x1560538484809f) (w 0x1bf202bc9d501c5 0x1940f2405993d6 0x1f243b0406383d2 0x238c2c440658ee2))) (q (q (w 0x1a6040842e80cf 0x5a2036c0dd003d 0x17c4d7406f81ba 0x1d6236809680e7) (w 0x1efc260852907d5 0x1c0a03cc90d0efe 0x5bc2e6407d8fae 0x24611988ce80ff)) (q (w 0xec24f82e3053d 0x25612881c712aa 0xcf204bc0d50fa9 0x83404b409f8626) (w 0x26541f88740812f 0x26543b640a7828a 0xb8c05340a98ed2 0x118c0c140a7877e)))) (q (q (q (w 0x46a055c77f062a 0xcb2056c60d0f2e 0xb22057c41f06be 0x8641ce83971416) (w 0x2de2c0875c8163 0x14aa05cc2150cc5 0xb1c3ec89b10136 0x148c2ac40bb8342)) (q (w 0x34614882ca8187 0x34e11e817f028d 0xaa06bc1cd0785 0x117c4f640e38fd2) (w 0x3963bf87bf0786 0x26ea073c28d051d 0x274c01540f391c6 0x3f6001877081eb))) (q (q (w 0x2f2081c1230345 0x16bc05740bd8226 0xb8c4e541098006 0x1bc40fd87128217) (w 0x179a086c003140a 0x36c3c983b70b6a 0x324015410f8c36 0xc26c402b801a)) (q (w 0x44e00184da8193 0x1b7a08cc00309a5 0xc39a411d8006 0x4860018744823f) (w 0x1c4a091c0030b59 0xc36241338006 0x4de00185ae826b 0x27ea09cc0030461))))))) (q (q (q (q (q (q (w 0xc2d8413b8006 0x4fe0018924827b 0x3a20a2c00307d9 0xc3aa40e98006) (w 0xe0018064828f 0x4d2032c4190e9d 0x26c0454149835a 0x26e10480fc8117)) (q (w 0xfa0a6c4450c51 0x86c279403f8b46 0x556264832a829f 0xe9a04fc4c1013d) (w 0x640264157863e 0x2ae05588c8809b 0x2ea057c2fb015d 0xd1c3a740bb844a))) (q (q (w 0x56e218874e82b3 0x1d3a0b2c4570e9d 0x10dc3a7416d88b6 0x1ee203807a82df) (w 0x220bec4070691 0x101c0034009880e 0x606203844a800f 0x16120c1c40708c9)) (q (w 0x130c05d4189880e 0xe5417480288177 0x63e0828392831b 0x43a0c8c4c10725) (w 0x43e0ed80ef03ba 0x173a0c9c07911b1 0x15f43844197876a 0x66e16f834a8333)))) (q (q (q (w 0x156a004c009006d 0x60201bc19d030e 0x79a00bc01b002e 0x3620c3ca01082e) (w 0x126c251848f02a6 0x6964fe800c8347 0x49409384cf0025 0x8f40038090824f)) (q (w 0x3c496400784ba 0x13a403e80190036 0x18a0d3c43f01fa 0x1e043b941ad820a) (w 0x58c37041af8d16 0x58e0f781d303a2 0x494051817b0539 0x38c18080f703d2))) (q (q (w 0x258c13a83bf05ee 0x58c108813503de 0x72051c133021a 0x80406e812581c6) (w 0x12c0f780a3039e 0x4340b18211026a 0x9c410040a38266 0x111c2be80a282c7)) (q (w 0x4c108813502c6 0x2874090810d0266 0x18e07b80628147 0x7207bc3c903a1) (w 0x111c07b804b029a 0x7bc08680a302c6 0x28c10881348147 0x46409740a38266))))) (q (q (q (q (w 0x37407140f78026 0x1362cf804c8243 0x7442cb804b0fed 0x7bc2cf804d12c6) (w 0x38405c412f887e 0x7440e7804b003a 0x4ce05181ef12c6 0x7bc0e781210171)) (q (w 0x48621f81330146 0x3dc09580fb131d 0x4bc4c080130232 0x2e400780130242) (w 0x6c0f7810d0146 0x10fc06b81330032 0x28403d40a38242 0xbdc02f83010072))) (q (q (w 0x6600c806f078e 0x4cc051814d11b1 0xefc17180a88073 0x1ee1af815680df) (w 0xe407e843f00dd 0xe62bc813f00ea 0x46c1df8593015d 0x1be01c8963088a)) (q (w 0x2861398271001d 0x28e38485510e91 0x258c050804d00dd 0x258c0a688d90072) (w 0x28c37940398072 0x26c219404d8e2e 0x3f401c86e30e2e 0xe608d857d0076)))) (q (q (q (w 0x60c02f80110c3d 0xc5403088650ef6 0x4fa02fc7bf0efe 0x150c25a40398072) (w 0x2244c8848705b6 0x1fdc21f811b077e 0x2262c086f880df 0x16dc04dc3950efd)) (q (w 0x243c04d40a1862a 0xc41ed409b862a 0x14bc1ca40318136 0xf52018c09b0062) (w 0xe43d4409b82ca 0xc6c12b403981fa 0x7f41df80e505fa 0x28e21f80390e0a))) (q (q (w 0xf402581fd02a1 0x46c21f80390e0a 0x10fc0228038807b 0x2a60078a1e808b) (w 0xe52057c2170291 0x1d8206bc0390106 0x1ebc3df830510fe 0x143c32c8941020e)) (q (w 0x534171807d109e 0xf0c39483bf008a 0x1db41f884050e92 0xe447c843f0af2) (w 0x28c4a087be808b 0x19643d787890ec2 0xb8c03e884f0a1e 0xf0c39483bf029a)))))) (q (q (q (q (q (w 0x1db41f884050e92 0xe447c843f0af2 0x28e37980450d92 0x223c06a80ad0cc1) (w 0xf43718707004a 0x15f402286c90146 0x963d4876d11f2 0x1b4a01ec4c90155)) (q (w 0x282c0c34045841e 0x9601289228147 0x4c09640ad81fa 0xfc1ac40f7843e) (w 0x1f207dc0ad0072 0x10fc0378999073a 0xe42d0803f01f6 0x2b40c980ad0986))) (q (q (w 0x2cc14982cc80df 0x4ae31182568243 0x4ac06b84430555 0x10fc08d826d077e) (w 0x2b42d0803f01f6 0x1be09f806f0072 0x1bc47f40d7943e 0xe4135807480df)) (q (w 0x1bc01f80d680eb 0x45201fc0ad0072 0x1814439406f819a 0x66406a81ab07be) (w 0x82c1d5803f026a 0x47c08e803f026a 0x15e43d4814713f2 0x11740ff8812815b)))) (q (q (q (w 0xaac08382bb0116 0x1f4137814d0082 0xf0c13685a30b2e 0x10621f8039077e) (w 0x168c2cb826f0151 0x1f601c843f04da 0x1fdc05a8997143d 0xe409f843f00fa)) (q (w 0xe542a780d080fb 0x165405a8443090e 0x10fc2d180410fee 0x1f401240418072) (w 0x122c0d3407d815a 0x182c32f871f093e 0xe42bc80d50386 0xefc1e782e30d92))) (q (q (w 0x1f41e180410076 0x2bc21f857d0dc6 0xfc056813f004a 0x1d43d4403981fa) (w 0x3f409f8039004a 0x40448730804b 0xe62b5868f0566 0x2684243816b0729)) (q (w 0x11a401c403b873e 0x1b4c02280250e6e 0xe60f180fd07fa 0xa201fc0250ee5) (w 0x27c45a8041833a 0x13043cd80110a56 0x1efc02e852a808b 0xe7c48a89ea80bb))))) (q (q (q (q (w 0x1d62d584c1008a 0x9843b489130469 0x1b242b5868f0ff2 0x1c5a03ec0250ee6) (w 0x249c04b4089812a 0x1f4371408b85c6 0x72402e80a080fb 0x176261839f0316)) (q (w 0x11a42b582b30d1d 0x1dcc01c83b9012b 0x9437180e90ed2 0x1f603e876d1246) (w 0xefa045c5630115 0x19401781431136 0x2160ad847f010a 0x220203cc0791101))) (q (q (w 0x22c32d403d807a 0xdac290408b8e3e 0x174c33a81750b9a 0x25c03f853e812f) (w 0x1b2440786f30352 0x1c5c27b84a50116 0xacc348841b0fe6 0x1fe41dc813f08d2)) (q (w 0x1a343c286950cfa 0x438487e509f6 0x943b9856b0d1e 0x1884049828880ff) (w 0x1bcc2ff81db13a2 0x5c405e880f032a 0x150425186c90ac6 0xd4c27e82bd1126)))) (q (q (q (w 0x1c2412c807f06a2 0x19f43c284fb0b16 0x1a343fc87e50002 0x15ac38b868f0d2a) (w 0x1dcc3f984f70d22 0x129401c86e300fa 0x2cc02a407d804a 0x59c0b0855d0a56)) (q (w 0xe7c022807513d6 0x104401d40458982 0x97c2264055873e 0x14140cf80550042) (w 0x1d601d89eb087a 0x196c34782b30d81 0x1b8c471889f0ad6 0x1f423480390772))) (q (q (w 0xe5c020407f807e 0x16ac22685550aae 0xc9c210888a8083 0x45c06487290082) (w 0x1e2c3a4860100ea 0x16ac048817707e2 0x1a5433485c50542 0x13f400087090c0e)) (q (w 0x21e427487c50fca 0x1b2406a87ef0eda 0x15ac34787f90ec2 0x1ff436480d50112) (w 0x15ac34787f90fca 0x1fc01f807d0072 0x27fc12540758dc6 0x1d7201dc5ab0076))))))))) (q (q (q (q (q (q (q (w 0xe41dc86d9012a 0x275a03fc03f00fa 0x15ac20d868f0ff2 0x238c01c807f110a) (w 0x54c24e407f807e 0xb72044c4ff0b16 0xe41f887490076 0x6ba01dc07f00ea)) (q (w 0x1b8c38b8001046a 0xec2b5868f0fca 0x1c2201dc025007e 0x1a3c1598001016e) (w 0x61dc84690ad6 0x33c040819700d1 0x6f43f7858b057a 0x181c3fc84f70d22))) (q (q (w 0x12242b5868f0fca 0xec37180010eda 0x1f401c83b9007e 0x3c4001400188d2) (w 0x4491400382ea 0xe6012850a8003 0x4da01dc0250245 0x941614069804a)) (q (w 0x1f6012810880eb 0x62203fc0250301 0x9400b4081804a 0x600080fc802f) (w 0x2cc2d5839f0f75 0x22e14b87b4804b 0xcba000c20f0001 0x24e18683111416)))) (q (q (q (w 0x607e80010dc5 0x172c03585f902e5 0x2035c425084e 0x5bc31440958376) (w 0x226c0ac819a812f 0x26c0438065005e 0xc0a032c1650842 0xefc171802f11c6)) (q (w 0x15ac34787f902b6 0x1b343e44087827e 0x49c32780eb018e 0x13a447180cb0496) (w 0x12241718801093e 0x1a3c3fc81a1044a 0x75a050c0010ad6 0x19c13384e90042))) (q (q (w 0xefc20d89eb110a 0x6140d240218142 0x641ea838f062e 0x4c41ca8029087a) (w 0x410d84210106 0x2fc205823a8033 0x127c06c81b7002a 0x109c21283bf05c6)) (q (w 0x1c5c12185f50836 0x17943b084890112 0x1a3c34687f90fca 0x6404a81110ad6) (w 0x5609f8709010e 0x1a3c3f281a10041 0x275a00cc0010ad6 0x8634884f70836))))) (q (q (q (q (w 0x90c2fa89b700d5 0x12438b810f01de 0x843b680190702 0x6c424480db0112) (w 0x1e142e387610de6 0x1a5c3fc87e50bca 0x21c2b5868f0d1a 0x25400a813f0e12)) (q (w 0x3744f58124802b 0xfa00cc00101c2 0x1941df4015802a 0x322024c15b0786) (w 0x175c226804100aa 0x8642d582b70ed2 0x10600084210426 0xe240a0817d09cd))) (q (q (w 0x1014394800f05f2 0x6e44c382d1001a 0x1f1406683b50c36 0xf0c1df85cf05c6) (w 0x109c21284e9089a 0x9c4dd80f30836 0x19443b680410e2e 0x1c2436480210912)) (q (w 0x84c21080490ec2 0x1a3c3fc87e5027e 0x9e00080150ad6 0x1dc2ed806f0009) (w 0xa141b682d7005a 0xc0ef88710c36 0x122407686510f26 0x222c01082a10362)))) (q (q (q (w 0xab437987090d92 0x19a43c280270ec2 0x1a5434687f90b8a 0xe00a856b0d1e) (w 0x7f415580370729 0x84c15882c90036 0x1600080b10432 0xaac21e80df1459)) (q (w 0xa4422e882d14de 0x84c21080051416 0xfa002c5ab0002 0x40404d40038006) (w 0x1ea200ac0010842 0x2001ca450006 0x86c031402181ea 0x1e400140278002))) (q (q (w 0xde1b3824a805b 0x514020c001008a 0x116001802d0b56 0x27ac2eb85d10185) (w 0x414010800d00b6 0x13040c5894d0086 0x642021c001073e 0x15600080ff0436)) (q (w 0x214010816d06f5 0x2041cf84c102b6 0x1540218011013e 0x114001802d028a) (w 0xb402e8a448087 0x84c2eb405b8006 0x57409d405d8002 0x174061805902be)))))) (q (q (q (q (q (w 0x166000839f0982 0x26ac0b6815f0799 0x4e404282f90276 0x841df800f01be) (w 0xe7c260815b0426 0x16c02c80810002 0xc01680450086 0x14b402f402d828a)) (q (w 0xc63df803100c2 0x341de830f0675 0x8640c7802114be 0x11ec08140438002) (w 0x28b4187833908f2 0x10f400683bd04ce 0x6b40108a5f13d6 0xbc01888810086))) (q (q (w 0x5540088219005a 0x514021c0010006 0xf601e8002808b 0xda407c84811121) (w 0xbe41cc80e30032 0x89409888ef087a 0xc01e80010992 0x5f4297808c807b)) (q (w 0x117c109800f0b86 0x1efc1c48699072a 0x291400083150efe 0xc01e8011027e) (w 0xf60a2802f008a 0x23a413481031459 0x1dfc04b80ab0076 0x410c88ef0092)))) (q (q (q (w 0x221420d80208077 0xb410c803b035a 0x401e800311c6 0x8c01a80f48077) (w 0x56c05340238002 0xb401d80231102 0x20401e800311c6 0xe2011c145007a)) (q (w 0xd6011802d005e 0x221421180430e71 0x8c01c803509d2 0x3945224035805a) (w 0xc09f88850836 0x51401a802309d2 0x1f9401780748047 0xb4011856b0d1e))) (q (q (w 0xbc0188a44805f 0x51401780810006 0xfa440d86e4805f 0x3ac3f2878503c2) (w 0x15ac2dd868f0d1a 0x14c05287170a5a 0xe04016877f0f7e 0xe0018023005e)) (q (w 0x28d434687850099 0xe0018023005e 0x28d434787e500e9 0xb4011802f0006) (w 0x1f41df400385ba 0xa4c2b340238786 0x8640f487dd07ba 0x102016c0330002))))) (q (q (q (q (w 0xc01f402f8b56 0xe6c17c83368007 0x133c04981e30262 0x100c35e40318002) (w 0x23640188003042e 0xce10180028063 0xd62018c8810062 0x140908083031a)) (q (w 0xc42d5800303de 0xd600182030342 0x56002801506b1 0x1ca01cc2170d91) (w 0x282c43582c905e6 0x16ac4d0882d072a 0x9408080110d0a 0x15c047403b8002))) (q (q (w 0x5c1b1826900fe 0x9408086850076 0xd640008011000a 0xc0f78005002a) (w 0xd447680350062 0xdc00040158006 0x9600a8530802f 0xc401280170279)) (q (w 0x1d5c4d94017802a 0x2c191869904d2 0x42d589a10042 0xef4185800c8017) (w 0x28b44d98a0b01be 0x27ac21e82670592 0x4f400080b10016 0x4400a803103de)))) (q (q (q (w 0x5450f8003002e 0x2e001801711da 0x2c008c2150e2d 0x68407b400b8006) (w 0x2a00ac4c30cce 0xb200bc8810326 0x14a418e845d10ca 0x400280150146)) (q (w 0x540178a1e802b 0x2c00181ef002e 0xfd405c4015828a 0xc00a81ef0016) (w 0x14a41c885588017 0x5e0988000802b 0x38a005c00b0065 0x3c08c8013029e))) (q (q (w 0x23bc098801b087a 0xc005892303de 0x2e01987a90002 0x23bc098801b0151) (w 0x248c00181ef009e 0x514000800b07fe 0xa005c0030406 0xc008800b0072)) (q (w 0x2005c0910007 0x894000401b8436 0xb606e8000804b 0x2018c25d0001) (w 0x744000403384ca 0xde0ea8000806b 0x201dc04b0001 0x177c000403d8432))))))) (q (q (q (q (q (w 0x10e47780008083 0x2022c1790001 0x1e9c00040499412 0x1360b480008097) (w 0x362029c09504b5 0x98c0004057812a 0x16e1b3800080b3 0x202ec2130001)) (q (w 0x28ac000400d801a 0x7e00f800080bf 0x2030c06d0001 0x38c00040638176) (w 0xae015800080cb 0x68a000c0070001 0x16040014007812a 0x102035c8e300cf))) (q (q (w 0x1a944bc40419176 0x227c24e865f00ca 0x5c00f80cb00ce 0x7e035800300c2) (w 0xefa003c947000d 0x15ac20d868f0216 0x227c008806d910a 0x46035801f00ce)) (q (w 0x185a00fc00f0a61 0x2fc2e483b10812 0x127404480570182 0x1ea202bc427084a) (w 0xe403640118022 0x19c44f88e30022 0x64c44040118f52 0x16ac02080d28073)))) (q (q (q (w 0x16c00a806301ce 0x18400b80590342 0x5600180310986 0x24b201cc0390021) (w 0x1a3c20d87f9008e 0x14476856b110a 0x44017801511c6 0x19c01c802f143e)) (q (w 0x3a002c1450022 0x8fc01b879d0076 0x842c5802d01f2 0x2214347841b0fca) (w 0xc02a810d146a 0x15242a5847c801f 0x144094839513d6 0x6407c88911072))) (q (q (w 0x130c343805d0056 0xe400780130a62 0x19c47180050022 0xefc17188e0801f) (w 0x15ac34787f90836 0x1400780b9110a 0x160a2806711c6 0x22c014804f027d)) (q (w 0x44001801b08ce 0xb841ae8064801f 0xd400682f70636 0xc40128061002e) (w 0x10943fc80068027 0xe84347841b084e 0x4c0868a35110a 0x140088003001e))))) (q (q (q (w 0x444005806711c6 0xcc00c8880800f 0x13c4006804d006a 0x12c0248027052e) (w 0x2202006c0030036 0x164021801f000e 0x3e0038003004a 0x194c3b4848b00ad)) (q (w 0x1a3c34687f90fca 0x3c0868a35110a 0x440888007001a 0x1e005806711c6) (w 0x31411e80010011 0x17c145880b0116 0x260188045007a 0x17404e833500e1))) (q (q (w 0x106c09f8023077e 0x4403480b9110a 0x1c03388e3000a 0xa40bf8000801b) (w 0x1ec00e809900ca 0xefc02e80e70226 0x52c09f804f01ca 0x106c213842500a6)) (q (w 0x2447688850742 0xc119800d0542 0x19c47180050022 0x51452280070016) (w 0xfd007e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h61 h63 h64 h76 h114 h123 h125 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u12 := (R (R (R Z4031 u63 63) u76 76) u127 127)
  have good : Claims4 f s2443133 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1384,(R u44 (R u12 Z2241 12) 44),Z3546⟩,⟨(R u6 Z653 6),Z1539,(R Z2484 u108 108),Z3833⟩,⟨Z935,(R (R Z1744 u66 66) u114 114),Z2781,Z4085⟩,⟨(R u71 Z1150 71),Z2005,(R u125 (R u121 Z3149 121) 125),(R u71 Z1150 71)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1408,Z2333,Z3606⟩,⟨(R u71 Z726 71),Z1587,(R (R u50 Z2566 50) u58 58),Z3875⟩,⟨Z986,(R Z1795 u67 67),(R Z2832 u63 63),Z4107⟩,⟨Z1207,(R Z2059 u72 72),Z3305,Z1207⟩⟩,⟨⟨Z431,Z1482,Z2368,Z3661⟩,⟨(R u1 Z800 1),Z1630,Z2679,Z4043⟩,⟨Z1037,Z1866,(R (R Z2885 u52 52) u64 64),Z4127⟩,⟨(R Z1292 u58 58),(R (R Z2165 u105 105) u108 108),Z3331,(R Z1292 u58 58)⟩⟩,⟨⟨Z519,Z1510,Z2419,Z3783⟩,⟨Z882,(R (R Z1687 u105 105) u113 113),(R Z2722 u61 61),Z4061⟩,⟨(R u70 Z1099 70),(R u70 Z1946 70),(R u57 Z2926 57),(R (R Z4157 u63 63) u127 127)⟩,⟨(R Z1347 u59 59),(R u44 Z2225 44),Z3446,(R Z1347 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1388,Z2281,Z3566⟩,⟨(R u70 Z670 70),(R Z1558 u63 63),(R u57 (R u50 Z2490 50) 57),Z3841⟩,⟨(R Z945 u67 67),(R Z1768 u3 3),Z2794,(R (R Z4089 u63 63) u127 127)⟩,⟨(R u71 Z1156 71),Z2025,(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z1156 71)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1416,Z2341,Z3614⟩,⟨Z735,(R Z1613 u64 64),(R (R Z2616 u52 52) u59 59),Z3879⟩,⟨Z1000,(R u44 Z1810 44),Z2838,(R (R Z4112 u63 63) u127 127)⟩,⟨(R u57 Z1220 57),(R u57 Z2067 57),Z3309,(R u57 Z1220 57)⟩⟩,⟨⟨Z457,Z1488,Z2379,Z3689⟩,⟨(R (R Z840 u89 89) u113 113),Z1636,Z2683,(R (R Z4047 u63 63) u127 127)⟩,⟨(R Z1056 u69 69),(R Z1900 u69 69),Z2894,(R (R Z4131 u63 63) u127 127)⟩,⟨Z1307,(R (R Z2169 u108 108) u122 122),Z3341,Z1307⟩⟩,⟨⟨Z583,Z1519,Z2435,Z3789⟩,⟨(R (R Z897 u66 66) u114 114),(R u50 Z1701 50),Z2753,Z4066⟩,⟨Z1105,Z1952,Z3052,(R (R Z4161 u63 63) u127 127)⟩,⟨(R (R Z1372 u89 89) u123 123),(R u44 Z2229 44),Z3491,(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R u12 Z1392 12),(R u125 Z2305 125),Z3574⟩,⟨(R u7 Z700 7),Z1565,(R u57 Z2499 57),Z3860⟩,⟨Z951,Z1777,(R Z2804 u114 114),Z4096⟩,⟨Z1176,Z2040,(R u125 Z3187 125),Z1176⟩⟩,⟨⟨(R u1 Z386 1),(R Z1426 u76 76),Z2356,Z3619⟩,⟨(R u12 Z758 12),Z1618,Z2630,Z4034⟩,⟨Z1004,Z1829,(R Z2853 u127 127),Z4118⟩,⟨(R u57 Z1229 57),(R u57 Z2076 57),(R Z3313 u127 127),(R u57 Z1229 57)⟩⟩,⟨⟨(R Z472 u66 66),Z1494,Z2386,Z3746⟩,⟨Z856,Z1640,Z2693,Z4051⟩,⟨(R u6 Z1069 6),(R u6 Z1920 6),Z2902,Z4141⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z2196 u59 59),Z3376,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z607,Z1525,Z2465,Z3806⟩,⟨Z916,(R Z1715 u2 2),(R u50 Z2759 50),Z4074⟩,⟨(R u7 Z1120 7),(R u71 Z1991 71),(R (R Z3100 u122 122) u123 123),(R (R Z4166 u63 63) u127 127)⟩,⟨Z1376,(R u44 (R u12 Z2233 12) 44),Z3509,Z1376⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1402,(R Z2324 u105 105),Z3589⟩,⟨(R u71 Z717 71),(R Z1582 u127 127),(R u50 Z2548 50),Z3866⟩,⟨(R Z976 u52 52),Z1784,Z2809,Z4102⟩,⟨(R Z1187 u8 8),Z2048,Z3301,(R Z1187 u8 8)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z1452 u61 61),Z2361,Z3633⟩,⟨(R (R Z787 u72 72) u76 76),Z1623,(R (R Z2644 u113 113) u123 123),Z4038⟩,⟨(R Z1025 u5 5),(R Z1847 u108 108),Z2859,(R (R Z4122 u63 63) u127 127)⟩,⟨(R u57 Z1235 57),Z2117,Z3319,(R u57 Z1235 57)⟩⟩,⟨⟨Z493,Z1500,Z2410,Z3775⟩,⟨(R Z866 u2 2),Z1661,(R Z2697 u114 114),Z4057⟩,⟨(R u70 Z1089 70),(R u70 Z1935 70),Z2908,Z4145⟩,⟨Z1322,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3384,Z1322⟩⟩,⟨⟨(R Z628 u69 69),Z1533,Z2475,Z3827⟩,⟨Z928,Z1730,(R u50 Z2765 50),Z4079⟩,⟨(R u71 Z1139 71),(R u71 Z2000 71),(R u125 (R u121 Z3136 121) 125),(R u71 Z1139 71)⟩,⟨Z1380,(R u44 Z2237 44),Z3517,Z1380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u12 Z1385 12),(R u44 (R u12 Z2242 12) 44),Z3547⟩,⟨Z656,Z1540,Z2485,Z3835⟩,⟨Z937,(R (R Z1745 u66 66) u114 114),Z2782,Z4086⟩,⟨(R u71 Z1152 71),Z2011,(R u125 (R u121 Z3150 121) 125),(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z311 71),Z1410,Z2335,Z3610⟩,⟨(R u71 Z729 71),(R Z1609 u64 64),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3876⟩,⟨Z990,(R Z1798 u67 67),Z2833,Z4108⟩,⟨(R Z1212 u72 72),(R Z2060 u72 72),Z3306,(R Z1212 u72 72)⟩⟩,⟨⟨(R u12 Z433 12),Z1485,Z2371,Z3663⟩,⟨(R u65 Z821 65),Z1632,Z2680,Z4044⟩,⟨Z1041,Z1869,Z2888,Z4128⟩,⟨(R Z1293 u58 58),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3333,(R Z1293 u58 58)⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),Z1512,Z2421,Z3784⟩,⟨(R (R Z894 u66 66) u114 114),Z1693,(R Z2725 u61 61),(R (R Z4062 u63 63) u127 127)⟩,⟨(R u70 Z1100 70),(R u70 Z1949 70),(R u57 Z2927 57),Z4158⟩,⟨Z1353,(R u44 Z2226 44),Z3456,Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u12 Z1389 12),Z2283,Z3568⟩,⟨(R u70 Z673 70),Z1561,(R u57 (R u50 Z2493 50) 57),Z3854⟩,⟨(R Z947 u67 67),Z1773,(R Z2800 u114 114),Z4090⟩,⟨Z1158,Z2028,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1158⟩⟩,⟨⟨(R u1 Z382 1),Z1419,Z2343,Z3615⟩,⟨(R u12 Z745 12),Z1614,(R (R Z2618 u52 52) u59 59),Z3881⟩,⟨Z1001,Z1812,Z2839,Z4113⟩,⟨(R u57 Z1223 57),(R u57 Z2070 57),Z3310,(R u57 Z1223 57)⟩⟩,⟨⟨Z466,Z1491,Z2380,Z3690⟩,⟨Z845,Z1637,Z2690,Z4048⟩,⟨Z1057,(R Z1901 u69 69),Z2895,Z4132⟩,⟨Z1309,Z2170,Z3372,Z1309⟩⟩,⟨⟨Z590,Z1520,Z2444,Z3792⟩,⟨Z898,(R u50 Z1705 50),(R u50 Z2754 50),Z4068⟩,⟨(R u7 Z1113 7),(R u7 Z1968 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4163⟩,⟨(R Z1373 u123 123),(R u44 (R u12 Z2230 12) 44),Z3500,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z1393,(R u125 Z2310 125),Z3575⟩,⟨(R u7 Z703 7),Z1566,(R u57 Z2502 57),Z3861⟩,⟨Z952,Z1778,(R Z2805 u114 114),Z4099⟩,⟨Z1181,Z2042,(R u125 Z3188 125),Z1181⟩⟩,⟨⟨(R u65 Z396 65),Z1428,Z2357,Z3620⟩,⟨Z775,Z1619,Z2639,Z4035⟩,⟨Z1013,Z1831,(R Z2854 u127 127),Z4119⟩,⟨(R u57 Z1231 57),(R u57 Z2080 57),(R Z3314 u127 127),(R u57 Z1231 57)⟩⟩,⟨⟨Z474,Z1496,Z2393,Z3756⟩,⟨(R u50 Z858 50),(R u1 Z1644 1),(R Z2694 u114 114),Z4052⟩,⟨(R u6 Z1074 6),(R u6 Z1923 6),Z2904,Z4142⟩,⟨(R (R Z1319 u89 89) u122 122),Z2214,Z3378,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z610,Z1526,Z2469,Z3823⟩,⟨(R Z921 u3 3),Z1720,(R u50 Z2760 50),(R (R Z4076 u63 63) u127 127)⟩,⟨(R u7 Z1124 7),(R u71 Z1993 71),(R (R (R Z3101 u108 108) u122 122) u123 123),(R (R Z4167 u63 63) u127 127)⟩,⟨Z1377,(R u44 Z2234 44),Z3510,Z1377⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1403,Z2329,Z3591⟩,⟨(R u71 Z720 71),(R Z1583 u127 127),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3868⟩,⟨(R Z977 u52 52),Z1786,Z2810,Z4103⟩,⟨Z1191,Z2049,Z3302,Z1191⟩⟩,⟨⟨Z421,(R Z1453 u61 61),Z2362,Z3641⟩,⟨(R (R Z791 u72 72) u76 76),Z1625,(R Z2645 u123 123),Z4039⟩,⟨(R Z1027 u5 5),(R Z1849 u108 108),Z2869,Z4123⟩,⟨Z1269,Z2124,Z3320,Z1269⟩⟩,⟨⟨Z512,Z1502,Z2412,Z3776⟩,⟨Z872,(R u65 Z1670 65),(R Z2699 u114 114),Z4058⟩,⟨(R u70 Z1091 70),(R u70 Z1938 70),Z2909,(R (R Z4146 u63 63) u127 127)⟩,⟨(R Z1344 u59 59),(R (R Z2221 u108 108) u123 123),Z3385,(R Z1344 u59 59)⟩⟩,⟨⟨(R Z630 u69 69),Z1534,Z2476,Z3828⟩,⟨Z929,(R Z1741 u66 66),Z2768,Z4080⟩,⟨(R u71 Z1144 71),(R u71 Z2002 71),(R u125 (R u121 Z3137 121) 125),(R u71 Z1144 71)⟩,⟨(R u12 Z1381 12),(R u44 (R u12 Z2238 12) 44),Z3519,(R u12 Z1381 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1386,(R u44 (R u12 Z2243 12) 44),Z3563⟩,⟨(R u70 Z661 70),Z1546,(R Z2486 u108 108),Z3837⟩,⟨Z939,Z1746,Z2783,Z4087⟩,⟨(R u71 Z1153 71),Z2013,(R (R u125 Z3155 125) u127 127),(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z312 71),Z1412,Z2337,Z3612⟩,⟨(R u71 Z730 71),(R Z1610 u64 64),Z2594,Z3877⟩,⟨Z998,Z1799,Z2835,Z4110⟩,⟨(R Z1213 u72 72),(R Z2061 u72 72),Z3307,(R Z1213 u72 72)⟩⟩,⟨⟨(R u12 Z437 12),Z1486,Z2372,Z3670⟩,⟨(R u65 Z824 65),Z1634,Z2681,Z4045⟩,⟨Z1043,(R Z1874 u5 5),Z2890,Z4129⟩,⟨(R Z1294 u58 58),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3335,(R Z1294 u58 58)⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z1513,(R Z2432 u127 127),Z3786⟩,⟨(R (R Z895 u66 66) u114 114),(R u50 Z1696 50),Z2742,Z4063⟩,⟨(R u70 Z1102 70),(R u70 Z1950 70),(R u57 Z2928 57),Z4159⟩,⟨(R (R Z1370 u89 89) u123 123),(R u44 (R u12 Z2227 12) 44),Z3465,(R (R Z1370 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1390,(R Z2297 u61 61),Z3570⟩,⟨(R u70 Z676 70),Z1562,(R u57 (R u50 Z2496 50) 57),Z3858⟩,⟨(R Z948 u67 67),Z1774,(R Z2801 u114 114),Z4091⟩,⟨Z1163,(R Z2033 u8 8),(R (R (R Z3181 u58 58) u61 61) u64 64),Z1163⟩⟩,⟨⟨(R u1 Z383 1),(R Z1422 u76 76),Z2345,Z3616⟩,⟨(R u12 Z746 12),Z1616,Z2626,Z4032⟩,⟨Z1002,Z1826,Z2844,Z4115⟩,⟨(R u57 Z1225 57),(R u57 Z2072 57),(R Z3311 u127 127),(R u57 Z1225 57)⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),Z1492,Z2382,Z3719⟩,⟨(R u50 Z849 50),Z1638,Z2691,Z4049⟩,⟨(R u6 Z1060 6),(R u6 Z1912 6),Z2897,Z4134⟩,⟨Z1312,(R u44 Z2172 44),Z3373,Z1312⟩⟩,⟨⟨Z599,Z1522,(R Z2459 u64 64),Z3801⟩,⟨Z907,(R u50 Z1707 50),Z2755,Z4071⟩,⟨(R u7 Z1116 7),(R u7 Z1977 7),Z3096,(R (R Z4164 u63 63) u127 127)⟩,⟨(R (R Z1374 u89 89) u123 123),(R u44 Z2231 44),Z3501,(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u12 Z1394 12),(R u125 Z2316 125),Z3577⟩,⟨Z709,Z1571,(R u57 Z2505 57),Z3862⟩,⟨(R Z973 u52 52),Z1780,Z2806,Z4100⟩,⟨(R Z1184 u8 8),Z2043,(R u125 Z3193 125),(R Z1184 u8 8)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1450 u61 61),Z2359,Z3625⟩,⟨Z781,Z1620,(R (R Z2641 u113 113) u123 123),Z4036⟩,⟨Z1019,Z1837,(R Z2856 u127 127),Z4120⟩,⟨(R u57 Z1232 57),(R u57 Z2081 57),Z3317,(R u57 Z1232 57)⟩⟩,⟨⟨(R u12 Z484 12),Z1497,Z2395,Z3759⟩,⟨(R u50 Z860 50),(R u1 Z1647 1),(R Z2695 u114 114),Z4053⟩,⟨(R u6 Z1076 6),(R u6 Z1925 6),Z2906,Z4143⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3380,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z619,Z1528,Z2470,Z3824⟩,⟨Z925,Z1721,Z2761,Z4077⟩,⟨(R u7 Z1129 7),(R u71 Z1994 71),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u7 Z1129 7)⟩,⟨(R u12 Z1378 12),(R u44 Z2235 44),Z3512,(R u12 Z1378 12)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1405,Z2330,Z3593⟩,⟨(R u71 Z721 71),(R Z1584 u127 127),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3873⟩,⟨Z982,Z1789,Z2812,Z4104⟩,⟨Z1198,Z2051,Z3303,Z1198⟩⟩,⟨⟨(R u12 Z424 12),(R Z1475 u89 89),Z2366,Z3644⟩,⟨(R u1 Z795 1),Z1626,(R (R Z2646 u113 113) u123 123),Z4040⟩,⟨Z1034,(R Z1850 u108 108),(R (R Z2880 u52 52) u64 64),Z4124⟩,⟨Z1274,Z2161,Z3321,Z1274⟩⟩,⟨⟨Z513,Z1508,Z2413,Z3778⟩,⟨Z873,(R u65 Z1673 65),Z2700,Z4059⟩,⟨(R u70 Z1095 70),(R u70 Z1940 70),Z2910,Z4153⟩,⟨(R Z1345 u59 59),(R (R Z2222 u105 105) u123 123),Z3386,(R Z1345 u59 59)⟩⟩,⟨⟨(R u6 Z650 6),Z1535,(R Z2482 u108 108),Z3829⟩,⟨Z931,(R (R Z1742 u66 66) u114 114),(R u50 Z2770 50),Z4082⟩,⟨(R u71 Z1146 71),(R u71 Z2003 71),(R u125 (R u121 Z3138 121) 125),(R u71 Z1146 71)⟩,⟨Z1382,(R u44 (R u12 Z2239 12) 44),Z3524,Z1382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u12 Z1387 12),Z2276,Z3564⟩,⟨(R u70 Z664 70),(R Z1556 u63 63),(R Z2487 u108 108),Z3839⟩,⟨Z942,Z1754,Z2793,Z4088⟩,⟨(R u71 Z1155 71),Z2019,Z3158,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z313 71),Z1414,Z2339,Z3613⟩,⟨(R u71 Z732 71),(R Z1612 u64 64),(R (R Z2615 u52 52) u59 59),Z3878⟩,⟨Z999,Z1803,Z2836,Z4111⟩,⟨(R Z1215 u72 72),(R Z2063 u72 72),Z3308,(R Z1215 u72 72)⟩⟩,⟨⟨Z440,Z1487,Z2374,Z3677⟩,⟨(R u65 Z830 65),Z1635,Z2682,Z4046⟩,⟨(R Z1053 u69 69),Z1880,Z2893,Z4130⟩,⟨(R Z1295 u58 58),(R (R Z2168 u105 105) u122 122),Z3339,(R Z1295 u58 58)⟩⟩,⟨⟨(R u44 (R u12 Z543 12) 44),Z1518,(R Z2433 u127 127),Z3787⟩,⟨(R (R Z896 u66 66) u114 114),(R u50 Z1699 50),(R Z2749 u113 113),Z4064⟩,⟨(R u70 Z1103 70),(R u70 Z1951 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4160⟩,⟨(R (R Z1371 u89 89) u123 123),(R u44 Z2228 44),Z3488,(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R u12 Z1391 12),(R Z2299 u61 61),Z3572⟩,⟨(R u70 Z677 70),Z1563,(R u57 (R u50 Z2497 50) 57),Z3859⟩,⟨(R Z950 u67 67),Z1775,(R Z2802 u114 114),Z4092⟩,⟨Z1172,Z2039,(R (R Z3183 u58 58) u61 61),Z1172⟩⟩,⟨⟨(R u1 Z385 1),(R Z1425 u76 76),Z2351,Z3617⟩,⟨(R u12 Z751 12),Z1617,Z2627,Z4033⟩,⟨Z1003,Z1828,Z2845,Z4117⟩,⟨(R u57 Z1226 57),(R u57 Z2074 57),(R Z3312 u127 127),(R u57 Z1226 57)⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),Z1493,Z2383,Z3733⟩,⟨(R u50 Z854 50),Z1639,Z2692,Z4050⟩,⟨(R u6 Z1063 6),(R u6 Z1918 6),Z2901,(R (R Z4139 u63 63) u127 127)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2185,Z3375,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R Z602 u5 5),Z1523,Z2464,Z3803⟩,⟨Z913,(R u50 Z1710 50),(R u50 Z2758 50),Z4073⟩,⟨(R u7 Z1118 7),(R u71 Z1988 71),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4165⟩,⟨Z1375,(R u44 (R u12 Z2232 12) 44),Z3508,Z1375⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u12 Z1395 12),(R u125 Z2318 125),Z3579⟩,⟨(R u71 Z714 71),Z1572,(R u57 Z2506 57),Z3864⟩,⟨(R Z975 u52 52),Z1783,Z2807,(R (R Z4101 u63 63) u127 127)⟩,⟨(R Z1186 u8 8),Z2045,(R Z3210 u122 122),(R Z1186 u8 8)⟩⟩,⟨⟨(R u65 Z405 65),(R Z1451 u61 61),Z2360,Z3632⟩,⟨(R (R Z786 u72 72) u76 76),Z1622,(R (R Z2642 u113 113) u123 123),Z4037⟩,⟨Z1022,(R Z1846 u108 108),(R Z2857 u127 127),Z4121⟩,⟨(R u57 Z1234 57),(R u57 Z2083 57),Z3318,(R u57 Z1234 57)⟩⟩,⟨⟨Z490,Z1499,Z2409,Z3763⟩,⟨(R u50 Z863 50),(R u1 Z1655 1),(R Z2696 u114 114),Z4055⟩,⟨(R u70 Z1086 70),Z1926,Z2907,Z4144⟩,⟨(R Z1321 u122 122),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3382,(R Z1321 u122 122)⟩⟩,⟨⟨(R Z627 u69 69),Z1531,Z2471,Z3826⟩,⟨Z926,Z1724,(R u50 Z2764 50),Z4078⟩,⟨(R u7 Z1130 7),(R u71 Z1997 71),(R (R Z3103 u108 108) u123 123),(R u7 Z1130 7)⟩,⟨Z1379,(R u44 (R u12 Z2236 12) 44),Z3515,Z1379⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),Z1406,Z2332,Z3602⟩,⟨(R u71 Z723 71),(R Z1586 u127 127),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3874⟩,⟨Z985,(R Z1794 u67 67),Z2813,Z4105⟩,⟨Z1204,Z2054,Z3304,Z1204⟩⟩,⟨⟨Z428,Z1481,Z2367,Z3651⟩,⟨(R u1 Z798 1),Z1629,Z2678,Z4042⟩,⟨Z1035,Z1860,(R (R Z2881 u52 52) u64 64),Z4126⟩,⟨(R Z1291 u58 58),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3328,(R Z1291 u58 58)⟩⟩,⟨⟨Z516,Z1509,Z2415,Z3780⟩,⟨Z876,(R u65 Z1679 65),(R Z2721 u61 61),Z4060⟩,⟨(R u70 Z1097 70),(R u70 Z1944 70),Z2911,Z4156⟩,⟨(R Z1346 u59 59),(R u44 Z2224 44),Z3390,(R Z1346 u59 59)⟩⟩,⟨⟨(R u6 Z651 6),Z1537,(R Z2483 u108 108),Z3830⟩,⟨Z933,(R (R Z1743 u66 66) u114 114),(R u50 Z2771 50),Z4084⟩,⟨(R u71 Z1148 71),(R u71 Z2004 71),(R u125 (R u121 Z3148 121) 125),(R u71 Z1148 71)⟩,⟨(R u12 Z1383 12),(R u44 Z2240 44),Z3545,(R u12 Z1383 12)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
