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
private def s2475975 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 100067638165556) (lf 548899) (lf 548899)) (lf 7084346957107568115856) (lf 14765695124) (lf 3408153)) (node (node (lf 663569) (lf 123159664394326) (lf 663569) (lf 663569)) (lf 101717107974313) (lf 123710025162911) (lf 3342667)) (node (lf 6375612447) (lf 106115691389089) (lf 13355938164705535475754) (lf 1106053)) (node (lf 1384489) (lf 58829979607107) (lf 140754200363192) (lf 16644104312))) (node (node (node (lf 1122437) (lf 116560447045686) (lf 1122437) (lf 1122437)) (lf 33538930286629) (lf 8120967255) (lf 3408169)) (node (node (lf 29139004497941) (lf 15033401440) (lf 29139004497941) (lf 29139004497941)) (lf 35738222026805) (lf 1153045214564843680) (lf 3375461)) (node (lf 53330676293661) (lf 13356277955) (lf 8389500973) (lf 13422862408)) (node (lf 10994520702001000833058) (lf 15906480325) (lf 1958111) (lf 13422960712))) (node (node (node (lf 900799099506311300) (lf 868410) (lf 900799099506311300) (lf 900799099506311300)) (lf 11437233557518980268054) (lf 52232909905995) (lf 3473717)) (node (lf 100615985488019) (lf 95509714830349899919622172) (lf 1892455) (lf 3342703)) (node (lf 2751766563) (lf 56630151028807) (lf 132507192058031) (lf 16644087928)) (node (lf 15906218149) (lf 62128917192783) (lf 3187075) (lf 16644186232))) (node (node (node (lf 385041) (lf 13422510152) (lf 385041) (lf 385041)) (lf 35737953558553) (lf 68725718605853) (lf 3408193)) (node (lf 1286173) (lf 106115691372719) (lf 132506789404873) (lf 3424633)) (node (lf 56628540137507) (lf 1646665) (lf 132507192074417) (lf 13422362631)) (node (lf 8781505959783715651750) (lf 8855446076609772716176) (lf 3260685) (lf 16643981336)))) (node (node (node (node (lf 1597573) (lf 116560312827956) (lf 1597573) (lf 1597573)) (lf 3691421747) (lf 12617996332616565440534) (lf 3490077)) (node (node (lf 1712273) (lf 136353804124246) (lf 1712273) (lf 1712273)) (lf 136901614297257) (lf 14967038111) (lf 3342673)) (node (lf 10805829783) (lf 141300197728441) (lf 68727060930667) (lf 1089560)) (node (lf 10920724719606218145800) (lf 1679437) (lf 68726792364093) (lf 1187864))) (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 11363464596172608667668) (lf 8120885273) (lf 3162411)) (node (node (lf 117110136348821) (lf 15436054630) (lf 117110136348821) (lf 117110136348821)) (lf 33539064504349) (lf 811075) (lf 3539301)) (node (lf 123708011454621) (lf 5167947843) (lf 15906472108) (lf 14362386518)) (node (lf 1417261) (lf 7449747535) (lf 140753462083774) (lf 14362484822))) (node (node (node (lf 9887797121271134814212) (lf 109964048269376) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 105015642742935) (lf 12765570287955625000986) (lf 3408183)) (node (lf 819742003734659206) (lf 105565801316508) (lf 1612349146650951718) (lf 3457393)) (node (lf 3557105701) (lf 98530627489893313900199942) (lf 16040911023) (lf 196615)) (node (lf 3288719403) (lf 101553310987325458780586000) (lf 3260675) (lf 12080021528))) (node (node (node (lf 1433745) (lf 131954818023496) (lf 1433745) (lf 1433745)) (lf 66524279136281) (lf 123709890928797) (lf 3547567)) (node (lf 4093878293) (lf 12953575583) (lf 128108608430249) (lf 3539321)) (node (lf 127004935774371) (lf 114912455614661) (lf 9445818464107210014896) (lf 14362402902)) (node (lf 35737416605737) (lf 5704933395) (lf 3211535) (lf 11274764328)))) (node (node (node (node (lf 1335443) (lf 126455917625396) (lf 1335443) (lf 1335443)) (lf 3959873587) (lf 14430027926) (lf 3211553)) (node (node (lf 5570207763) (lf 868442) (lf 5570207763) (lf 5570207763)) (lf 136902151184553) (lf 141302345490653) (lf 3359067)) (node (lf 12819095703) (lf 9445602264933595545776) (lf 7315742797) (lf 12080685108)) (node (lf 8560118009301034123428) (lf 6241755205) (lf 1711436585126035516) (lf 12080783412))) (node (node (node (lf 581639) (lf 12214829110) (lf 581639) (lf 581639)) (lf 103366442524820) (lf 8120868937) (lf 3457325)) (node (node (lf 30238247673875) (lf 136355548954736) (lf 30238247673875) (lf 30238247673875)) (lf 35738221977645) (lf 6913024035) (lf 3457383)) (node (lf 2885984291) (lf 5704884293) (lf 62129856929839) (lf 15033475168)) (node (lf 7315267629) (lf 14027448519) (lf 17248952545) (lf 15033573472))) (node (node (node (lf 1286277) (lf 123158187999296) (lf 1286277) (lf 1286277)) (lf 855785096552431766) (lf 1810525) (lf 3359035)) (node (lf 2214797335) (lf 35738356244535) (lf 128108608413863) (lf 3391859)) (node (lf 99517413531813) (lf 127007486189767) (lf 1657386792662171696) (lf 12080021511)) (node (lf 4228243499) (lf 132506252353743) (lf 3416479) (lf 13422362648))) (node (node (node (lf 1695879) (lf 14227816532) (lf 1695879) (lf 1695879)) (lf 31339638497305) (lf 1826911) (lf 3293509)) (node (lf 12684894365) (lf 1581121) (lf 136904835670185) (lf 3391869)) (node (lf 100617059360931) (lf 936859236700815496) (lf 811091) (lf 15033491552)) (node (lf 91882494582086001678942224) (lf 6107586627) (lf 3326223) (lf 117659019165736)))) (node (node (node (node (lf 1089541) (lf 12080611380) (lf 1089541) (lf 1089541)) (lf 3959840787) (lf 5839167561) (lf 3227941)) (node (node (lf 84672462880915) (lf 126458870415456) (lf 84672462880915) (lf 84672462880915)) (lf 11584834534455804051482) (lf 1153045214564942032) (lf 3277149)) (node (lf 35736342749209) (lf 9445602263833815416992) (lf 7584194605) (lf 1089594)) (node (lf 1400875) (lf 14027432133) (lf 2105567) (lf 1187898))) (node (node (node (lf 1630343) (lf 14362001466) (lf 1630343) (lf 1630343)) (lf 34638307581975) (lf 6510157849) (lf 3309873)) (node (lf 47832447000599) (lf 68723839311901) (lf 195720318304292) (lf 3441003)) (node (lf 11476983971) (lf 117111747322053) (lf 61030076833839) (lf 1089642)) (node (lf 11879686309) (lf 14966972615) (lf 141303956250817) (lf 1187946))) (node (node (node (lf 1679517) (lf 136352327729216) (lf 1679517) (lf 1679517)) (lf 31339772813353) (lf 53332555816989) (lf 3277117)) (node (lf 50031738724379) (lf 35738356211743) (lf 127558852591782) (lf 3539315)) (node (lf 56627600613411) (lf 127008023044291) (lf 1657386792527724592) (lf 475143)) (node (lf 16040468655) (lf 132506252353737) (lf 3383707) (lf 15033171992))) (node (node (node (lf 927837191354318982) (lf 131955623329876) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524816023593) (lf 52232909938767) (lf 3227975)) (node (lf 14832607389) (lf 11806208974138999439392) (lf 1117020816129196200) (lf 3506557)) (node (lf 6715398561535624495238) (lf 1044949476249731208) (lf 2039929) (lf 1106026)) (node (lf 106114751766697) (lf 5704818709) (lf 3227925) (lf 11275157544))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080070708) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8855234388183685070992) (lf 14295793812) (lf 3424537)) (node (node (lf 1187977) (lf 126458199326806) (lf 1187977) (lf 1187977)) (lf 136901614297269) (lf 15101321423) (lf 3178833)) (node (lf 2080595991) (lf 141300197744825) (lf 13355929156955920744490) (lf 1089553)) (node (lf 26940786647049) (lf 12175256455500821782594) (lf 17181909176) (lf 1015815))) (node (node (node (lf 1220741) (lf 117659958689846) (lf 1220741) (lf 1220741)) (lf 11363464596172608782372) (lf 6510272537) (lf 3424553)) (node (node (lf 46732801155093) (lf 15435907174) (lf 46732801155093) (lf 46732801155093)) (lf 35738222026797) (lf 1153045214430625952) (lf 3391845)) (node (lf 53330676293657) (lf 111063963566275) (lf 110016824881924623630434348) (lf 14227767301)) (node (lf 10994736874783114616866) (lf 15906611405) (lf 1958079) (lf 14227767313))) (node (node (node (lf 237585) (lf 16107044922) (lf 237585) (lf 237585)) (lf 105015777091751) (lf 52232909840411) (lf 3506485)) (node (lf 118208171532435) (lf 106115557138605) (lf 1612349146651181126) (lf 3375473)) (node (lf 3557072931) (lf 56630687899719) (lf 16175194319) (lf 1015813)) (node (lf 15906349229) (lf 62127843418185) (lf 3195139) (lf 1015825))) (node (node (node (lf 647185) (lf 123158724870216) (lf 647185) (lf 647185)) (lf 66524816023607) (lf 68725987057749) (lf 3440961)) (node (lf 2214830101) (lf 106115691372703) (lf 132506789404841) (lf 3449251)) (node (lf 56628540203047) (lf 44535120453701) (lf 132507191877809) (lf 13422878792)) (node (lf 1450033) (lf 5839167571) (lf 3293453) (lf 1015832)))) (node (node (node (node (lf 1204359) (lf 117659824472116) (lf 1204359) (lf 1204359)) (lf 3959857203) (lf 122609976533143) (lf 3522845)) (node (node (lf 1543675923) (lf 14362312790) (lf 1543675923) (lf 1543675923)) (lf 106115288703145) (lf 1843297) (lf 3391829)) (node (lf 12819112095) (lf 106115557105825) (lf 62129722712141) (lf 11274616837)) (node (lf 10920724719606218129416) (lf 5167996997) (lf 208915598770268) (lf 11274616849))) (node (node (node (lf 73735) (lf 12214681654) (lf 73735) (lf 73735)) (lf 103916265447573) (lf 6510256201) (lf 3195179)) (node (node (lf 810733704834072708) (lf 16107044970) (lf 810733704834072708) (lf 810733704834072708)) (lf 68723570860085) (lf 811043) (lf 3359079)) (node (lf 864779649745649808) (lf 5704818755) (lf 1957999) (lf 737285)) (node (lf 3288703019) (lf 6375989323) (lf 17249018097) (lf 737297))) (node (node (node (lf 1286289) (lf 116561118134336) (lf 1286289) (lf 1286289)) (lf 104465954168998) (lf 12765570287955624935450) (lf 3424567)) (node (lf 963857191810515078) (lf 105565801250972) (lf 13208364209366475784230) (lf 3482023)) (node (lf 3557138469) (lf 118210990497987) (lf 1080995317645164718) (lf 1105944)) (node (lf 3288719399) (lf 123709085573325) (lf 3293443) (lf 12214255640))) (node (node (node (lf 1695889) (lf 136352864600136) (lf 1695889) (lf 1695889)) (lf 35737953542185) (lf 123160135041180) (lf 3178821)) (node (lf 6241624093) (lf 12819292335) (lf 136905372803273) (lf 3187075)) (node (lf 100617059377319) (lf 128106595147973) (lf 9445818464107209818288) (lf 737287)) (node (lf 62126769446957) (lf 6107619411) (lf 3244303) (lf 105564391079976)))) (node (node (node (node (lf 1597587) (lf 12080463924) (lf 1597587) (lf 1597587)) (lf 3691405347) (lf 122060220711062) (lf 3359011)) (node (node (lf 1812127763) (lf 16107044954) (lf 1812127763) (lf 1812127763)) (lf 864792845495992488) (lf 123710025212065) (lf 3391835)) (node (lf 14966579351) (lf 9445602264933595545760) (lf 7315742765) (lf 12214255621)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 1711436585126035516) (lf 12214255633))) (node (node (node (lf 1122439) (lf 12885426234) (lf 1122439) (lf 1122439)) (lf 101167217803412) (lf 5704851481) (lf 3178801)) (node (node (lf 47830433718291) (lf 16107143280) (lf 47830433718291) (lf 47830433718291)) (lf 35738221977629) (lf 7181459523) (lf 3539303)) (node (lf 3422855203) (lf 97926090784102505085681668) (lf 62129856897103) (lf 15435874309)) (node (lf 4094009381) (lf 14966989007) (lf 17248952513) (lf 15435874321))) (node (node (node (lf 1417349) (lf 126456722931776) (lf 1417349) (lf 1417349)) (lf 104465886920854) (lf 53332555817045) (lf 3391803)) (node (lf 2214797333) (lf 35738356244527) (lf 131407143297191) (lf 3424627)) (node (lf 774711505958748292) (lf 127008023060679) (lf 13577312605488510795824) (lf 12080701492)) (node (lf 4228243495) (lf 123709085556937) (lf 3449251) (lf 14227767320))) (node (node (node (lf 1433759) (lf 123159530176596) (lf 1433759) (lf 1433759)) (lf 66524279119913) (lf 53332690034775) (lf 3342661)) (node (lf 14832378013) (lf 11806208975238779568176) (lf 1117024664621465800) (lf 3416479)) (node (lf 127005338427555) (lf 8560226109437932765320) (lf 811059) (lf 15435874311)) (node (lf 91882494649641645491191824) (lf 6107586579) (lf 3391763) (lf 11275026472)))) (node (node (node (node (lf 172037) (lf 12214288438) (lf 172037) (lf 172037)) (lf 1482805) (lf 8120885333) (lf 3309861)) (node (node (lf 1220629) (lf 15033253984) (lf 1220629) (lf 1220629)) (lf 11584834534455803985946) (lf 1013431976714698912) (lf 3318163)) (node (lf 53328528793625) (lf 1597507) (lf 68727060930637) (lf 12885426181)) (node (lf 58827831877675) (lf 14832771277) (lf 2105535) (lf 12885426193))) (node (node (node (lf 1122313) (lf 737338) (lf 1122313) (lf 1122313)) (lf 93694038668630720082395158) (lf 8120967193) (lf 3375413)) (node (lf 47832447049751) (lf 68723570810925) (lf 195719646969892) (lf 3457387)) (node (lf 93469629776035) (lf 918844288368394372) (lf 13503516619794991923246) (lf 16107044869)) (node (lf 12685025453) (lf 16040714439) (lf 141303956119745) (lf 16107044881))) (node (node (node (lf 1679533) (lf 12885917760) (lf 1679533) (lf 1679533)) (lf 31339772813337) (lf 68725718605909) (lf 3277119)) (node (lf 50031738740763) (lf 34638576148527) (lf 1071984270166769830) (lf 3252619)) (node (lf 30239724216359) (lf 127008023109831) (lf 132507192107241) (lf 1105978)) (node (lf 12819226791) (lf 8265082710607389065360) (lf 3178765) (lf 15435874328))) (node (node (node (lf 139273) (lf 136353669906516) (lf 139273) (lf 139273)) (lf 66524816023577) (lf 52232909938719) (lf 3342663)) (node (lf 1302559) (lf 106115691421881) (lf 61030211084331) (lf 3539325)) (node (lf 8486285992611741450374) (lf 1663051) (lf 25233924152) (lf 16107044871)) (node (lf 132503030833321) (lf 12544200348022960848916) (lf 3277077) (lf 131952670539816))))) (node (node (node (node (node (lf 1204357) (lf 105565196386356) (lf 1204357) (lf 1204357)) (lf 8855301943827497320592) (lf 120960574849172) (lf 3490073)) (node (node (lf 1319057) (lf 14362165334) (lf 1319057) (lf 1319057)) (lf 106115288719529) (lf 15101321375) (lf 3211601)) (node (lf 4228112407) (lf 106115691323553) (lf 1941613) (lf 1187973)) (node (lf 10920724719606218145828) (lf 12175328513094859710530) (lf 16712007864) (lf 1106044))) (node (node (node (lf 1351813) (lf 12214550582) (lf 1351813) (lf 1351813)) (lf 11363464596172608782356) (lf 8120885321) (lf 3457321)) (node (node (lf 83418980732527781374738436) (lf 131956831289446) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 68723839311931) (lf 843875) (lf 3424613)) (node (lf 87046200935750735069642768) (lf 1613893) (lf 16108069068) (lf 14228168788)) (node (lf 96218878664867) (lf 5436465223) (lf 1827007) (lf 14228267092))) (node (node (node (lf 368657) (lf 16643981370) (lf 368657) (lf 368657)) (lf 105015777091735) (lf 50033349713947) (lf 3522869)) (node (lf 118209782145171) (lf 106115557138589) (lf 1612349146651181094) (lf 3408241)) (node (lf 29140078370853) (lf 56630687883331) (lf 16175194287) (lf 1089660)) (node (lf 8707709976289488486564) (lf 62128917192781) (lf 3219847) (lf 1187964))) (node (node (node (lf 9961593105864873607174) (lf 126457259802696) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 31339772715033) (lf 105180088500219139439820828) (lf 3473729)) (node (lf 4093911069) (lf 12953575607) (lf 136904835915977) (lf 3473785)) (node (lf 88858040197222780681601030) (lf 5436416071) (lf 132507057856721) (lf 14228185172)) (node (lf 35737416622121) (lf 6107603027) (lf 3326221) (lf 98967321215016)))) (node (node (node (node (lf 1335431) (lf 12080332852) (lf 1335431) (lf 1335431)) (lf 3557187619) (lf 14899929286) (lf 3440927)) (node (node (lf 1812111379) (lf 15033172058) (lf 1812111379) (lf 1812111379)) (lf 136902151184565) (lf 53332689952801) (lf 3359063)) (node (lf 14966595743) (lf 141300197728417) (lf 62129722712109) (lf 11275378728)) (node (lf 97318121824421) (lf 5436448837) (lf 208915598770236) (lf 11275477032))) (node (node (node (lf 188423) (lf 131953610063926) (lf 188423) (lf 188423)) (lf 103915996881045) (lf 8120967253) (lf 3244331)) (node (node (lf 954848892909928580) (lf 16643981418) (lf 954848892909928580) (lf 954848892909928580)) (lf 68723570860077) (lf 7181492323) (lf 3408231)) (node (lf 1008894837821505680) (lf 5167980613) (lf 62129856929895) (lf 1089626)) (node (lf 3020251173) (lf 7449731143) (lf 17249018081) (lf 1187930))) (node (node (node (lf 1417361) (lf 117660629778496) (lf 1417361) (lf 1417361)) (lf 104465954168982) (lf 12765561280206010400794) (lf 3473719)) (node (lf 18143619768341) (lf 103915929829532) (lf 131407277777095) (lf 3539313)) (node (lf 88253503491431971867082756) (lf 127007083520195) (lf 1974385) (lf 11274616839)) (node (lf 4228259887) (lf 123709085573321) (lf 3326211) (lf 475160))) (node (node (node (lf 1302663) (lf 13422788680) (lf 1302663) (lf 1302663)) (lf 35737953542169) (lf 121510263619740) (lf 3195205)) (node (lf 85837127663781805736280084) (lf 12819292319) (lf 136905372803241) (lf 3219847)) (node (lf 127005338443943) (lf 110514274869385) (lf 9445818464106941382832) (lf 1106010)) (node (lf 62126769446953) (lf 5839151171) (lf 3260687) (lf 109962437656616)))) (node (node (node (node (lf 1597603) (lf 131953475846196) (lf 1597603) (lf 1597603)) (lf 3691405331) (lf 122060220711062) (lf 3522851)) (node (node (lf 82814444134824463330082835) (lf 16643981402) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 34638710399019) (lf 141302345490641) (lf 3440987)) (node (lf 14966841503) (lf 9445602264933595480224) (lf 8389533805) (lf 12214902838)) (node (lf 8560118005452542083208) (lf 7315628109) (lf 1711436585126035516) (lf 12215001142))) (node (node (node (lf 1237127) (lf 13422362682) (lf 1237127) (lf 1237127)) (lf 103366241058964) (lf 8120868889) (lf 3211569)) (node (node (lf 30238650343447) (lf 16644014200) (lf 30238650343447) (lf 30238650343447)) (lf 68723839311925) (lf 7181459491) (lf 3359083)) (node (lf 87650737709102135901454371) (lf 117111478853827) (lf 62129856897071) (lf 15436128358)) (node (lf 7315365933) (lf 16040730831) (lf 17248821441) (lf 15436226662))) (node (node (node (lf 1679493) (lf 12885770304) (lf 1679493) (lf 1679493)) (lf 1515577) (lf 53332555817037) (lf 3440955)) (node (lf 84626873552489231146975240) (lf 35738356244511) (lf 130857454854342) (lf 3473779)) (node (lf 810742502000967812) (lf 118211393151171) (lf 13577312605488510795824) (lf 12214255623)) (node (lf 7449468967) (lf 132505178579145) (lf 3482023) (lf 14362001432))) (node (node (node (lf 1695903) (lf 126458065109076) (lf 1695903) (lf 1695903)) (lf 66524279119897) (lf 53332690034767) (lf 3162439)) (node (lf 12684861589) (lf 11806208975238779568160) (lf 1117024664621465768) (lf 3441021)) (node (lf 127005875298467) (lf 1044945627757707400) (lf 679987) (lf 15436144742)) (node (lf 132503030849705) (lf 1744981) (lf 3490067) (lf 123156577386536)))) (node (node (node (node (lf 303109) (lf 105565330604086) (lf 303109) (lf 303109)) (lf 31339638579237) (lf 5839167513) (lf 3227943)) (node (node (lf 29138736029715) (lf 131956428636256) (lf 29138736029715) (lf 29138736029715)) (lf 11584825526706189451290) (lf 1153045214564941984) (lf 3490145)) (node (lf 53330676293663) (lf 4765294659) (lf 68727060930605) (lf 12885991488)) (node (lf 58827831894059) (lf 15906513101) (lf 17248936159) (lf 12886089792))) (node (node (node (lf 40134926082057) (lf 15033172026) (lf 40134926082057) (lf 40134926082057)) (lf 11437260579666835947558) (lf 8120770585) (lf 3391797)) (node (lf 84023517438318590189256710) (lf 68723570810909) (lf 1603340847549022244) (lf 3342701)) (node (lf 1351717) (lf 1630279) (lf 16175194343) (lf 16107217008)) (node (lf 15906250925) (lf 16040845519) (lf 141303419248833) (lf 16107315312))) (node (node (node (lf 918828892453732484) (lf 116561655005256) (lf 918828892453732484) (lf 918828892453732484)) (lf 66524279136309) (lf 51133398294557) (lf 3350935)) (node (lf 50031738707987) (lf 34638576148511) (lf 130857387475110) (lf 3375481)) (node (lf 56628003282983) (lf 7896134315035445444742) (lf 132507192107217) (lf 12885426183)) (node (lf 16040452263) (lf 8855378520966094717072) (lf 3195149) (lf 868376))) (node (node (node (lf 270353) (lf 14228095060) (lf 270353) (lf 270353)) (lf 66524279021593) (lf 123710025162959) (lf 3162443)) (node (lf 2214846487) (lf 106115691421857) (lf 61030076801099) (lf 3383707)) (node (lf 8486322021408760414342) (lf 58829979623499) (lf 141303956185273) (lf 16107233392)) (node (lf 132504104607917) (lf 14765695172) (lf 3211543) (lf 136350717116456))))) (node (node (node (node (node (lf 1335429) (lf 109963242962996) (lf 1335429) (lf 1335429)) (lf 8855301943827497287824) (lf 1761367) (lf 3440925)) (node (node (lf 1450129) (lf 131955757547606) (lf 1450129) (lf 1450129)) (lf 136902151184567) (lf 14967038159) (lf 3244369)) (node (lf 86441664369572614550798358) (lf 106115557171377) (lf 7584194667) (lf 196613)) (node (lf 10920724715757726105608) (lf 13826097355) (lf 140754200363192) (lf 196625))) (node (node (node (lf 1613957) (lf 123157516910646) (lf 1613957) (lf 1613957)) (lf 11363446580124630417428) (lf 5839069209) (lf 3522857)) (node (node (lf 117110136283283) (lf 136354877866086) (lf 117110136283283) (lf 117110136283283)) (lf 33539064504365) (lf 876643) (lf 3457381)) (node (lf 123708011454623) (lf 4899512387) (lf 16108069036) (lf 14362001413)) (node (lf 11544125602) (lf 6376005711) (lf 16040845503) (lf 14362001425))) (node (node (node (lf 630801) (lf 1015866) (lf 630801) (lf 630801)) (lf 101717107859607) (lf 12765570287955625001034) (lf 3359031)) (node (lf 118209782210711) (lf 105565801316524) (lf 1612345298024710182) (lf 3441009)) (node (lf 3020234789) (lf 56630687948871) (lf 16040911055) (lf 1105937)) (node (lf 1433647) (lf 62128917192777) (lf 3227907) (lf 11274616856))) (node (node (node (lf 1302673) (lf 13422641224) (lf 1302673) (lf 1302673)) (lf 66524279136297) (lf 123709890928845) (lf 3522881)) (node (lf 6241394717) (lf 12953575599) (lf 136904835915945) (lf 3506553)) (node (lf 100616656707747) (lf 5436416069) (lf 9445818464107210014928) (lf 14362001415)) (node (lf 62126769446959) (lf 5704933443) (lf 3162383) (lf 100066832859176)))) (node (node (node (node (lf 1597575) (lf 123157382692916) (lf 1597575) (lf 1597575)) (lf 3557187603) (lf 14899929238) (lf 3522847)) (node (node (lf 3422724115) (lf 15435874394) (lf 3422724115) (lf 3422724115)) (lf 136901614280873) (lf 12986944728738600452128) (lf 3473751)) (node (lf 12819095707) (lf 7121298999747529801888) (lf 8389501035) (lf 12080021509)) (node (lf 6789194545579406164104) (lf 6241787981) (lf 208915598639164) (lf 12080021521))) (node (node (node (lf 319495) (lf 136351656640566) (lf 319495) (lf 319495)) (lf 103366442524836) (lf 6510256153) (lf 3309867)) (node (node (lf 1237015) (lf 1015914) (lf 1237015) (lf 1237015)) (lf 68723570860061) (lf 6913024067) (lf 3424615)) (node (lf 1335331) (lf 5704851525) (lf 62129856929871) (lf 15033171973)) (node (lf 3288703013) (lf 7449862223) (lf 17249018049) (lf 15033171985))) (node (node (node (lf 1679505) (lf 12885639232) (lf 1679505) (lf 1679505)) (lf 101167352037526) (lf 12765570287405265141786) (lf 3522871)) (node (lf 13745439023113) (lf 1564735) (lf 131407277777063) (lf 3359091)) (node (lf 99517145063587) (lf 118211393167559) (lf 1657386792662171728) (lf 11275395112)) (node (lf 7449485359) (lf 132505178595529) (lf 3350935) (lf 12885426200))) (node (node (node (lf 1433735) (lf 117661971955796) (lf 1433735) (lf 1433735)) (lf 66524816023605) (lf 1008927826794610844) (lf 3227973)) (node (lf 10805813397) (lf 864796144030826654) (lf 132506789159081) (lf 3375485)) (node (lf 127005875314855) (lf 128107132035271) (lf 9445818463007429755056) (lf 15033171975)) (node (lf 91880723694654925561987088) (lf 5839151123) (lf 3293455) (lf 116559507521576)))) (node (node (node (node (lf 873787397950718084) (lf 136351522422836) (lf 873787397950718084) (lf 873787397950718084)) (lf 3959840803) (lf 6510272597) (lf 3178789)) (node (node (lf 10134659219) (lf 1015898) (lf 10134659219) (lf 10134659219)) (lf 11584834534455804051498) (lf 123710025113761) (lf 3490139)) (node (lf 35736342749213) (lf 9445602264933327044768) (lf 7584194637) (lf 475141)) (node (lf 8560118009301034107016) (lf 14832738507) (lf 2105583) (lf 475153))) (node (node (node (lf 1368199) (lf 14227767354) (lf 1368199) (lf 1368199)) (lf 1499191) (lf 8120967241) (lf 3244337)) (node (lf 47830836387863) (lf 68723839311917) (lf 195720318304324) (lf 3391851)) (node (lf 11208532131) (lf 117111747289283) (lf 61030076833871) (lf 868357)) (node (lf 90673421238059478307651620) (lf 16040714443) (lf 141303956250849) (lf 868369))) (node (node (node (lf 1417373) (lf 131954281152576) (lf 1417373) (lf 1417373)) (lf 35737953558581) (lf 68725987057755) (lf 3522875)) (node (lf 50029859676187) (lf 35738356211759) (lf 130857454854310) (lf 3506547)) (node (lf 1368103) (lf 127007486173379) (lf 1657386792661942320) (lf 12214919222)) (node (lf 11879702695) (lf 132506252353741) (lf 3547567) (lf 737304))) (node (node (node (lf 1695919) (lf 14227947604) (lf 1695919) (lf 1695919)) (lf 35737953443865) (lf 53332690034719) (lf 3211591)) (node (lf 14832345237) (lf 11806208975238511067168) (lf 1080992019110232232) (lf 3473789)) (node (lf 127005875364007) (lf 1044949476249747592) (lf 203416228479026) (lf 868359)) (node (lf 132504104607919) (lf 6241820741) (lf 3195157) (lf 126455112319016)))) (node (node (node (node (lf 565253) (lf 109963377180726) (lf 565253) (lf 565253)) (lf 33538661834789) (lf 6510272585) (lf 3375401)) (node (node (lf 46731190509587) (lf 136354475212896) (lf 46731190509587) (lf 46731190509587)) (lf 1548349) (lf 9445746397716005126304) (lf 3514795)) (node (lf 35736342732825) (lf 5033730115) (lf 8389501005) (lf 13422362629)) (node (lf 58827831861283) (lf 14832738501) (lf 17248805055) (lf 13422362641))) (node (node (node (lf 756683911430455428) (lf 15435874362) (lf 756683911430455428) (lf 756683911430455428)) (lf 11437260579666835947542) (lf 52233044189259) (lf 3424565)) (node (lf 84023517546408279781031942) (lf 95507501207548606221221916) (lf 195720318058532) (lf 3285391)) (node (lf 29139809902627) (lf 56629748359235) (lf 132507192058063) (lf 16643981317)) (node (lf 12684992677) (lf 1712209) (lf 3162371) (lf 16643981329))) (node (node (node (lf 253969) (lf 117661166649416) (lf 253969) (lf 253969)) (lf 35737953558569) (lf 68725718605901) (lf 3375425)) (node (lf 10604478619) (lf 11732417495893935505438) (lf 136905372803303) (lf 3408249)) (node (lf 56628540153895) (lf 8486430125394151096454) (lf 132507192074449) (lf 12886007872)) (node (lf 16040583343) (lf 8855446076609906966672) (lf 3244301) (lf 16107044888))) (node (node (node (lf 401425) (lf 14362034262) (lf 401425) (lf 401425)) (lf 106115288719541) (lf 15101321431) (lf 3195211)) (node (lf 4228128799) (lf 106115691389105) (lf 13355938164705535475786) (lf 1089543)) (node (lf 8486322024707295297670) (lf 58829979639883) (lf 17181909224) (lf 16643981319)) (node (lf 132504104607913) (lf 120960574849172) (lf 3227927) (lf 11275305000))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ec36786fd0db9 0x174c37a48b78aee 0x19245dc58b1173 0x1bb42f448bd8bd2) (w 0x22fe00180650b86 0x1032460c16102c6 0xad42c648c386a6 0x191a463c515118b)) (q (w 0x1bac2ed48c98dfa 0x232e00180490b7e 0x13122dfc5bf0005 0x17142ee48cd8a5a) (w 0x17a4467c0490bbb 0x23460af823c8bd3 0x1a9a469c0b9047d 0x235625b86a78baa))) (q (q (w 0x1934358c6cb0d61 0x236611e84c511af 0x236e3ec80a3101d 0x1a8c46ec6f30dbd) (w 0x2386296889891bf 0x1ad2471c1df00f1 0x239e37788e58dfa 0x23a6253850f09fd)) (q (w 0x23ae25385070a01 0x23b62a483bb00f1 0x682471c3bb11c5 0x12a400148ef8392) (w 0x15da2e2c5c50b86 0x29c20048f187ca 0x23d62d6858291e7 0x12ea47bc4a50971)))) (q (q (q (w 0x1bf435548f9865e 0x131c47ec63b11f7 0x82412c815f044e 0x82c155822291ff) (w 0xd4c27284d89203 0x24162db857e9207 0x18f2483c283049d 0x1b6c33c48dd91ba)) (q (w 0x242624084a08cf3 0x1042485c33d0821 0xa1c2c1490d86a6 0x19462ec8650921f) (w 0x1872488c2870b01 0x1b2c372461d8db6 0x245625284ba9227 0x163a48bc3410985))) (q (q (w 0x1b8c363491988ae 0x1a9c320491b8dc2 0x161248fc4bb123b 0x1bcc3454921851e) (w 0x248e140824e8d17 0x1b7c379863d044d 0x19162eb8644924b 0x1892493c1ff0631)) (q (w 0x11fc20749139226 0x24ae13f824c9253 0x61a496c5d10d59 0x24be32385d90c3e) (w 0x163a498c481081d 0x115c499c5d10de2 0x24de37986f0926b 0xa442c049398dbe))))) (q (q (q (q (w 0xff249ec4e71277 0x1bf4367493f866e 0x18924a0c5770c76 0xa942c749438baa) (w 0x251e141824c928b 0x23da4a4c1ff062d 0x13c4490494b8a2a 0x174c370857a929b)) (q (w 0x15ea4a8c663129f 0x174c37049538dba 0x191c37e865e92ab 0x255e19c83fc8cbf) (w 0x13ac2bf495988ce 0x181634f860492b7 0x18f24aec6f30d45 0x24942bd495f8de6))) (q (q (w 0x25861468582924b 0x160a4b1c95f0cc1 0x137c2bf49658506 0x25a60ed807892cf) (w 0x15b24b5c35309a9 0x2574310496d8776 0x25c60b784d692df 0xd0c4b9c4a5098d)) (q (w 0x25de25284c292eb 0x24aa4bcc8b90c7d 0x7448a497b85ca 0x25e42c7497d803e) (w 0x188e371862292ff 0x25ca313c5d70c4d 0x254e4a985d90d56 0xd7a4c0c5150b15)))) (q (q (q (w 0x25f439949838642 0xfac2398448930b 0x26261558298930f 0x173e03285cf0be1) (w 0x25222f8c28b124d 0x14542c649278516 0xd0c2614949854a 0x17b435f865a9317)) (q (w 0x196e47d86a08bdb 0x160a4c6c2550b09 0x1b7c2bd498f84aa 0x1cda4c9c5d11323) (w 0x264c31e49958a1e 0x104e1a784128c7b 0x18942ea86e50af5 0x189627084d68bab))) (q (q (w 0x13524c9c47d0931 0xd4426a49978a7a 0x13fc22085769333 0x1bbc2ec86b50d9e) (w 0x82c40d44418b26 0x14a42b746b58412 0x266e026804f0112 0x14a24cec5410ad9)) (q (w 0xa14125499f8746 0x15040b984d69343 0xb2402b82c69347 0xb26375867c858f) (w 0x232a33ec91d0971 0x36406e838106fa 0x66c0cf8449088e 0x12dc45d86a4934b)))))) (q (q (q (q (q (w 0x26a60518224934f 0xc5a4d5c2b50b1d 0x143c2c549ad85ca 0x1b7c2e886f1135f) (w 0x16fe2e085be9363 0x1b822e0c32f096d 0x176c02446e19176 0x82c15082228bb7)) (q (w 0xa8417a48bb84de 0x26d605082249367 0x47608e82d905ed 0x1924dbc209047d) (w 0x48c17c45e98bd2 0x170e37685c29373 0x129c4ddc507096d 0x26fe287858c937b))) (q (q (w 0x129c2888331096d 0x270e0af84c69383 0x271611a829f137d 0x2e44e3c2d1047d) (w 0x272e19684b69393 0x153a4e6c3c70ab1 0xa0c11749cf878e 0x22e645c86a493a3)) (q (w 0x1e224e9c211047d 0x22e44df49d58172 0x174c35284b893af 0x12e24edc6f513b3) (w 0x175c33349dd8d42 0x199e25384b88baf 0x1b7c2e886a30971 0x277e0ba84d88d47)))) (q (q (q (w 0x1ed24f0c17509b9 0x15ac26f852b1316 0x129c04480871336 0x13c02685290f72) (w 0x2796147858093c7 0x1e824f3c52b0985 0x15424f1c4eb13c6 0xcf41b849e983da)) (q (w 0x7b40c449eb864a 0x27be13d878893db 0x27c62ec86cf0aed 0x13124f9c2a10531) (w 0x23e24fac4a502c2 0x23e60a48223123a 0x192a357c6e30d5d 0x24b4368464b8dc6))) (q (q (w 0x57c2bb84c5125b 0x27e60af84c493ef 0x27ee1a984e506ed 0x23da4fec0890106) (w 0xc9420149ff8292 0x13c23f846a9403 0x10e43d04a038096 0x280604d8a00940b)) (q (w 0x88a4f3c33d13cd 0x12b42614a078412 0x5241114a098a5a 0x1ed428289fe9417) (w 0x21c2bf84df0ad6 0x253c37a4a0d8112 0x15ea507c58f129f 0x1bf43614a118dc2))))) (q (q (q (q (w 0x1bec32282228d87 0x1bba50ac1491427 0x14543704a1791f6 0x12943da46e18af6) (w 0x162a50dc4e11433 0x1e8250ec5d10de2 0x21c2b68a1b084a 0x14f450c4a1b8112)) (q (w 0x1e6250dca1b1433 0x286c36785770422 0x10a43c446cf87d6 0xa1c50fc7c11437) (w 0x21c04282e5062e 0x176436787ac9443 0xb3418a46cf8dde 0x21c042804d0096))) (q (q (w 0xa44506878c9447 0x1b3c2e987c10d4a 0xaac18c85930dea 0x15ac3cc82cd0a0a) (w 0x12c3c88a230b4e 0x2240438085009a 0x13651087950f8a 0x1e32367c28d143d)) (q (w 0x99c506c7a109de 0x25d250fc57b084a 0x1ed43c687a102be 0x1f0426f84ed09d6) (w 0x174435586df143e 0x164437786f10bb2 0xa7c2b6856b0a0a 0x1b3c18b83190b4e)))) (q (q (q (w 0x2145108795009a 0x1363e28089010e 0x169e2ec86ef0b15 0x12941a184c70d56) (w 0x1ed43c687a102be 0x137c27684eb0a0a 0x224043856d0ad6 0x143c2d346cf8f8a)) (q (w 0x169e0af84c50d56 0x169c3c684ed0afd 0x14f450c87b50f72 0x169e3e286cf0a56) (w 0x287a367c0871335 0x1f143dc86cf1362 0x280c3d485a70f82 0x9e450645a788a2))) (q (q (w 0x266c4d8857b084a 0x1b3e3e280870f72 0x1f1415a89650f21 0x176435589e292eb) (w 0x15fc4ba858f0dde 0x169c3ca86cf0f82 0x1ea4228804d0f3a 0x1f02026c7c51406)) (q (w 0x12442d587b10842 0x13650187a9009a 0x163a2d3c26f0af5 0x167c18c46cf8556) (w 0xc3e0438085061e 0xc665018a1b0f51 0x2141728287062d 0x16522cfc5af010e))))))) (q (q (q (q (q (q (w 0x1f1422889758a2a 0x285414f804d0f7a 0xa7c3c8878d0412 0xc5412a828d0522) (w 0x16bc0438085062e 0xc643e0859f0f2a 0x9544ea823e9337 0x1bbc2ec86470b06)) (q (w 0xa7c146830e8c8f 0x191c367858f0f22 0x266c16787990422 0x1f1450187a908a2) (w 0x1f042cf87950b5e 0x27ac25b430f8632 0x174c34686a50812 0x162c37786f50bb2))) (q (q (w 0x1eb428a84a507d6 0x109c3d084e50f6a 0x114404480830172 0x1343de87c508e2) (w 0x280c3d483190f82 0xc643e0857f0f12 0x167e4bf82228107 0x1ec42ecc4230f11)) (q (w 0x280c3d480830922 0x7b406982f88107 0xa2411287890f1a 0x1ec4248858304aa) (w 0x174c330863f0bb2 0x82c37886f50ba2 0x280c3d48451128a 0xc643e0804d0f7a)))) (q (q (q (w 0x1e7415a80830f2a 0x1e443cc87c5061e 0xc644b287c0809b 0x1360418795009a) (w 0x13424884230f61 0x13650187a90f12 0x100a041c8e70a01 0x14242c5430f8136)) (q (w 0x124634f869c8633 0x199a2e8c5eb00c9 0x1b2c36445d38a0e 0x1e744a287988bb3) (w 0x1ef437985bd0de2 0x12842bd86e10dbe 0x1f142288089010a 0x134025804f08d6))) (q (q (w 0x191e2d687c08bd7 0x13c23584a10bd6 0x13404480850096 0x27bc2da879c8bd7) (w 0x13c23584a10bd6 0x13404480850096 0x13c23584a10c8e 0x13404480850096)) (q (w 0x13e19e840c8097 0x17022f5c43b0f61 0x193a2e0c4a50a2a 0x192c11f46478cd2) (w 0x14ac4bb464f8dea 0x26ac12b864e8d1b 0x16e44b0464f8412 0x1b262dc89668d3b))))) (q (q (q (q (w 0x180a378c5af0b05 0x1b8c35246038dc6 0x1e364ed858a8d4b 0x1e662a78a1d0d89) (w 0x1e7604480850941 0x88a3d0c1ed0ab1 0x7ac2ac47bd8416 0x8c013840492ff)) (q (w 0x130c32d84b69337 0x26c648e82228cb7 0x179a46ac8d50da9 0x24b426145e78dd6) (w 0x228a496c3430aee 0x27fa4eac4a5094e 0x15aa4d8c1491362 0x235447849e38736))) (q (q (w 0x9c20148d5865e 0x15142b648f18046 0xdc4b441f583ea 0x27ae2d5896692d3) (w 0x15da46cc4ad11b1 0x13b44f246d18da2 0x844168823c93cb 0xe741ed49ef84be)) (q (w 0x21041528854873b 0x8bc07a80ac9407 0x14242a74a0d8466 0x15fa50ac3c70a5a) (w 0x23741114a198b56 0x286e0b7824a91bb 0x12e425f84a90665 0x19d63758674943b)))) (q (q (q (w 0x1496292805b0a4d 0x1634293c9370d89 0x12942624a1f8aa2 0x16f41ec856c9443) (w 0x28961f588709447 0x1f4a513c47d0819 0x161a514c86f0852 0x28b62dd8a2b89e2)) (q (w 0x287a355c6c30d55 0x13c42c246c38a2a 0x28c621d8872945f 0xb7a519c50910ed) (w 0x14cc29a80650bda 0x17b622b858a85bf 0x19ba336c6ed0cd9 0x177431a466f8db6))) (q (q (w 0x19c22eec1ef0092 0x170c00146718d36 0x28c651887d28b87 0x21c251ac4ed0b0d) (w 0x10dc4394a3788ae 0x14242c64a3990ba 0x217421e87d29477 0x28fe212886e947b)) (q (w 0x178e024869b0bc5 0x892520c2690fa5 0x16a2521c0a1057a 0x179c0324a458906) (w 0x1ade37986b68bcf 0x1aea31fc6e30c7d 0x96c46946bb8d96 0x28fe51f885c948f)))))) (q (q (q (q (q (w 0x29261de83b30ad9 0x1372520ca411041 0x9b417a4a4b86b6 0x53425c4a4d8246) (w 0x54a527c5730426 0x940aa4153804a 0xcee013833a82ab 0x5fa0bdc03702f5)) (q (w 0xdc0be417f806e 0x816043820482fb 0x32a0bcc03702f1 0xd406440cb806a) (w 0x238e01c88e28193 0x23ba096c0850259 0xcc02048ef8356 0xfe019803e8083))) (q (q (w 0x81a095c0850255 0x21c1004207810e 0x21e04382028403 0x2aa056c0230159) (w 0x2241ee40ab8046 0xf7604483de8407 0xf821edc08907b5 0xe41af43df8112)) (q (w 0xd7601c835c86bf 0xe721f0c0391305 0x2041e4439d8112 0xcce00f83328793) (w 0x5921a4c0310691 0xb405f4165805e 0x53600e814c817f 0x2920f7c07f03dd)))) (q (q (q (w 0x1f409240a58036 0x7c603f81f0824b 0x2f20f9c07f03e5 0xe447640bd805a) (w 0x230601788c091db 0x1e3232dc4a50cb5 0x129c46a478d8a2a 0x171e2e3800291ab)) (q (w 0xa2e4c5c90005 0x173400145cb8b96 0x17362f080488007 0x1222efc5df0091) (w 0x17bc03240498bca 0x17862fa809480cb 0x3b204ac5f30129 0x182407645e58c0e))) (q (q (w 0x3b630580ec8bdf 0x41a2f9c60d020d 0x184c09a41078c1e 0x4d630a81348beb) (w 0x15da0dbc631036d 0x1b4c2bb46078daa 0x182e36b85768c13 0x6da2bbc6d90aed)) (q (w 0x1a7c34b41b78d96 0x178634f85e08c1b 0x195a2f7c69f0bdd 0x19a4076460f8cd2) (w 0x41e334810681db 0x1a4209ac6690269 0x1bf42fa46138dfa 0x185637986528beb))))) (q (q (q (q (w 0x252318c6f30d25 0x1bcc36840958de6 0x182637186088ca7 0x17da314c6eb0c51) (w 0x1bb431545f78dda 0x195e376867e8c57 0x17fa2fcc6db0bf1 0x1b6c30c45ff8db6)) (q (w 0x171e36d85c68c33 0x17322e4c6bf0b91 0x1a6c2e545cd8d7e 0x19634d80648b97) (w 0x122001c65d0005 0xd400b40498cba 0x1c60388016806b 0x5a014c029002d))) (q (q (w 0xdc00b40338066 0xe601c8016806f 0x5a036c06d002d 0x1d1c00b406f80de) (w 0x19a63b680168cbb 0x5a33fc75b002d 0x1dd400b46918e9e 0x1a5e3a580168d27)) (q (w 0x5a34dc753002d 0x1de400b469f8ec6 0x1b2e3c080168d7f 0x5a368c771002d) (w 0x1d5c00b46d38f0a 0x1b5e3af80168dab 0x5a36cc765002d 0x1df400b46db8ed2)))) (q (q (q (w 0x2e0058078802f 0x1e2006c00d00f1 0x1c0403c400f801e 0x106010804080f3) (w 0xa201fc021007d 0x8401940298dfe 0x1976381865c8067 0x19a203cc70500f1)) (q (w 0x1c6433f46698e5a 0x1a4638686908cff 0x1a5a349c7350d25 0x1c4434d46978e12) (w 0x1a7e390869e8d37 0x1b2a35fc7390d7d 0x1cc436846cb8e82 0x1b4e3a286d28da3))) (q (q (w 0x1b5a36ac7150da9 0x1c9436c46d78e3a 0x1b6e39486da8db3 0x293a00bc73d002d) (w 0x197c17946e38412 0xb4412f815f047a 0x9dc17c46eb8422 0x97c17946ed8246)) (q (w 0x9ac50546f385a2 0x13942c246fd8416 0x8c40df81528e03 0x52448047058466) (w 0xe401b84dc8e5b 0x1d1e4bc858c8e8b 0x1d2e15585150e5a 0x227c44484230fc1)))))))) (q (q (q (q (q (q (q (w 0x108421d87d48e9f 0x1d5e062824c8ea7 0x1d6e20180f707f9 0x1d7e3ad846b07f9) (w 0x1d4c44084290fb1 0x9dc12f87ca8ec7 0x1f9c13087c68ecb 0x238444d47658eca)) (q (w 0x1d3e3b1874e8ed3 0x227c3f0843910d5 0x218c21d87d08edb 0x10dc21e87d88ee3) (w 0x8ca3b6c76d0ee2 0x22aa3b8c0250046 0x12da3bac5150a1e 0x143c25b4779894e))) (q (q (w 0x14b427f477d93aa 0x226c22b88908f03 0x2386091848e8f0b 0x1f7c3ed8a150fa1) (w 0xe401a84109307 0x144235899a9417 0x5cc26e4a4f80aa 0x2946086812c82e7)) (q (w 0x1f1a529c50f1055 0x1f2a133c26904ce 0x99e13387e704fa 0x295605482c50461) (w 0x140249cc939137d 0x221444388830a5a 0xf141e085e894af 0xb4415282f294b3)))) (q (q (q (w 0xecc1dc837694b7 0x121c244800e94bb 0x227c22b889494bf 0x100c190841094c3) (w 0x2996108823c94c7 0x201237ec2a10df9 0x1f92533c7eb04e6 0x299e533827904de)) (q (w 0x29a640684731015 0x1f62535c4a513ed 0x1f5220bc41d082e 0x105e20b8881085e) (w 0x21cc43784230fa5 0x144c0db4a6d882e 0x23944d28500836f 0x7b437549a58c26))) (q (q (w 0x2c006866894df 0x15fa3d6c7ad001e 0x3744654a7189ca 0x7a40cd81b694e7) (w 0x1f3a0dbc1470546 0x1f2253ac583050e 0x137c2c04a778846 0x2942e485fa94f3)) (q (w 0x29ee0f689cc8b93 0x29f645583c710cd 0xfcc1f880db117d 0x2a060f686ec94ff) (w 0x88a33ac6750cd5 0x194a0a2c2a7028a 0x12ce25982a787e2 0x257c25d8a01044d))))) (q (q (q (q (w 0x2a0e0a48a0192ba 0x2a163d987730bd1 0x1f8a533ca670af5 0x2a264368a878872) (w 0x148e29180490d79 0x1f2235ec3f30b8d 0x10e442e4a8b84fa 0xfa42df4a8d8fa6)) (q (w 0x10bc3f04a8f87ce 0x51610581449523 0x12fa549c42f0f91 0x18f43de4a958292) (w 0xf142a7463d8292 0x2c01b4a978a2e 0x43418a4a99801e 0x2a7621787089537))) (q (q (w 0x62a54fc4a71159 0x2a62550c07b00fe 0x2772551c17506b6 0x24c05f49dd93e2) (w 0xf9c1f485c2817f 0xfa621787e287cf 0x25aa2e2c4ab0b89 0x129c4094aa589c2)) (q (w 0x2aa625288f8954f 0x2a42555c6b10c0d 0x9cc31e4a91885a 0x2ab613887d88c7b) (w 0x1632557c1fd0add 0x2ac628a88f71172 0x1a42559c00d0d95 0x9d43e34ab5801a)))) (q (q (q (w 0x11942e68698956f 0x1a662318a3688cb 0x2c007800d0d35 0x48c17a47918f22) (w 0x14842c64a37854a 0x203c21d87c89573 0x2af635884c89577 0x26d610582a91369)) (q (w 0x61a55fc1710495 0xae015802f0292 0x1f8a560c17709b9 0x3642244ac38876) (w 0x9cc3e34ac588b2 0x2a4444f4ac784ea 0xdac19d4a9190f6 0x19dc1a44ac98642))) (q (q (w 0x2b2e272896a8cef 0x2962566c4510801 0x25e41124a598102 0x25e64bc86ce959f) (w 0x1012568c9370c91 0xaac31e4ad38136 0x233c0a38a1c95ab 0x5642624ad78cda)) (q (w 0x57c5324ad98962 0x9dc09182f695b7 0x61c0d781f295bb 0x14742c64adf8312) (w 0x137c2c242ad855a 0x2b8621e87e28a3b 0x1a261e480490d11 0x7ca571c4ad0ca5)))))) (q (q (q (q (q (w 0x62e0c581870396 0x214044804d0945 0x106443d404d8f3a 0x1e760a48aa083e7) (w 0x155a572c32f1379 0x153a2abc08100fe 0x1a9c3034ae78bb2 0x120423e8a9895d3)) (q (w 0x174e0a485d295d7 0x9b44d44aed8d4a 0x183e30786fa9353 0x2bbe3778613088d) (w 0x1bda578c5bb121d 0x25c0554ae795ce 0x2bd61f2844895e7 0x222257bc32507f9))) (q (q (w 0xf8257cc43d084e 0x264a57dc4110772 0x3c01a499387a2 0x12b44664afd801a) (w 0x2bfe19388ca919b 0x12e425d851f0a42 0x28404e8573041a 0x18fc35282290446)) (q (w 0x892580c2b504da 0x153a581c09d041e 0xa0c125436586ca 0x2ae615d8ab8960b) (w 0x1ec4006800b0da1 0x2ba657484b68da3 0x4aa1c5c38b0665 0x15cc111410d821a)))) (q (q (q (w 0x2c1e352863f0972 0xae415b838f0d11 0xbe21c7c58d0b16 0x1a12344c2b9023e) (w 0x1b12342c3c915ae 0x2c264f48ad792ba 0xad41358149160d 0x2c3648d857a9617)) (q (w 0xa945374b0f8a9e 0x8f408282de9623 0x23ec46484c50482 0x26c40af86a1056a) (w 0x41610484a513fe 0x165216fc6530c91 0x1a9425b4b1388a2 0xf641bb4b158dea))) (q (q (w 0xb4416f823e962f 0xd141a388be9633 0x199e0a58666868f 0x1bba58dc42f0e49) (w 0x145400b4b1d93e2 0xcc419588ca963f 0x1a4455487209643 0x137c27684eb0d26)) (q (w 0x2aa60048007000a 0x1bca591c5bb12c1 0x1d1c11246f383da 0x2c962e086928e8f) (w 0x8120c2c1ed0309 0x940ca819703ae 0x16fa029c0530042 0x1b2a102c4a90956))))) (q (q (q (q (w 0x23c436c4b278876 0x1a8e351857a9653 0xf641bc4b2b8292 0x2cbe2bd86ca965b) (w 0x1b62068c0d10e11 0x9a43844b319336 0xbdc07282f29667 0x34606882f481cb)) (q (w 0x2cd629684ad13ed 0x15ec0f18255031d 0x1b1c36e870d0aa2 0x9430489f1166a) (w 0x2cde28384ad0042 0x19a41f5840d0db5 0x2ce60048007000a 0x2ce438c8211166d))) (q (q (w 0x5fc1dd83bd0a56 0x5c2a386930e2a 0x2400380050a86 0x154a59dc0790e72) (w 0x63c39081e306c6 0x24ec14884c309e2 0x2ba438686c70d5a 0x84459a86090ca6)) (q (w 0x12b401080250e32 0x2ce41b1c5af0a0e 0x14ac38a8b3b0e82 0x150c00b83bb077a) (w 0x5fc00480050d26 0x1e439c80070a8e 0x5fe3b8871080f3 0x241b18b370d95)))) (q (q (q (w 0x1c641088005000e 0xd8c1f28b2886c7 0x5c0ee852b0cd2 0x152434987390a8a) (w 0x1e40048005000e 0x23c423640798e2a 0x1e402a8127093a 0x1e602885a10b2e)) (q (w 0xd8e5278a9d0e49 0x1e603c85978e62 0x9411983090469 0x196415f43098046) (w 0xbec2d442bf8b9a 0x9411982350612 0x11444cd42fb8046 0x1421686cf0db2))) (q (q (w 0x19fc3988009000e 0x2ccc2bd86df126e 0x16d42d786d30d96 0x1400482fb0d36) (w 0x122c1b142fb800e 0x11b4180849c8613 0x8c02a84030b06 0x1c92028c051004e)) (q (w 0x1b2c38488f1086a 0x14004805100ab 0x1cc417d85a9000e 0x14603c87150612) (w 0x1ca434b841d1651 0x1c004859708fe 0x902028c051000a 0x2459440798c8e))))))) (q (q (q (q (q (q (w 0x196217dc007000a 0x2cb2160c2c10b9a 0x163a184c0270042 0x1c221b1c29f08a2) (w 0x5243c6446d8866 0x5c59287208b2f 0xa4c55484f109ce 0x1c00285830afe)) (q (w 0x82412b821b0012 0x14438e82b50e2a 0x1cf427583088cb3 0x14219869f12ea) (w 0x5a184c009000e 0x1b4c32c85b7118e 0x190431f86a70dea 0x1c740048007000a))) (q (q (w 0x1966478872500a2 0x1c00282b50da5 0x196411246698012 0x14438e82570cd2) (w 0x1c9405187150412 0x13b4149465991e2 0x1cc44788b1a8db3 0x1459386598cb2)) (q (w 0x1b6a38cc009000e 0x193c05780b91252 0x14028871d0da6 0x1cc438a8009000e) (w 0xb4433f464f8e32 0x1400480070e33 0x193c028871d0e2a 0x114421a8b308c9f)))) (q (q (q (w 0x1432c86cb0c9e 0x1612327c009000e 0x193c384465989ce 0x842778b2c8c9f) (w 0xb444d94729804e 0x2ec11f473984ae 0x2ee104825705b2 0x232a49dc4e309ad)) (q (w 0x16dc4b34975835a 0x7b439a873d1337 0xa7c34882f302be 0x941198235051e) (w 0x8c0048007000a 0x1c44028871d0e2a 0xa7c06849b38c9e 0x1c740118025046a))) (q (q (w 0x8fc327871100a2 0x116c2c740d18e2a 0x1c842198724949f 0x1cd436d890311e2) (w 0x1a4434b815f0172 0x140128233051e 0x1c440118009000e 0x8f40ab823f0c9e)) (q (w 0x198c4aa8b2f0e2a 0x24003800501a2 0xf9c06983fa81a3 0x245425b8141072a) (w 0xeb445e88cf0662 0x1bfc00c84c7098a 0x1a4c2528b290e06 0x1cc44d985b712ce))))) (q (q (q (q (w 0x464091811f0e7a 0xbcc0f281ed03d2 0xa7c348869705ea 0x1d041198235051e) (w 0x1ac433186e90af6 0x192c323895d0d16 0x9406886490c9a 0x8c0048007000a)) (q (w 0x193c38880510e3a 0x1c4412a87708047 0x1c72011c0230c9e 0x9638a80510e32) (w 0x8a028c4510931 0x240038005004a 0x8c108867e8047 0x1400480070e2a))) (q (q (w 0x74c0e582f28047 0x34649b8660804b 0xad450f40d38b1a 0x76c0bd41d383da) (w 0x193e09584a087f7 0x159a345c2e51435 0x8342df471587a2 0x1bfe37f8019041e)) (q (w 0x1c6619384a90975 0x176a390c0c704a5 0x641c9832b0dfe 0x82c4d840198e06) (w 0xacc00c43938542 0x36c16a81068033 0xac40a58228820f 0x8a400c82268563)))) (q (q (q (w 0xdd200cc2b111ee 0x1394013802106a6 0x9e27189708043 0x8a2158c9791201) (w 0x1bfe35486450cd2 0x1bd433483090da5 0x24541fb80190c7e 0x1b6c01086930dfe)) (q (w 0x10cc20e80a30d3e 0x1414386970e3a 0xbec0118009000e 0x161a00cc8f50292) (w 0x13c402980218b5e 0xa24236869f0e52 0x2a7439880190e1a 0x8c0048007000a))) (q (q (w 0x10d4384401985f6 0x1417d80190d96 0x1c2200cc009000e 0x28b436b405384ea) (w 0x9b434f87310e1a 0x1a5c2368a9d04e2 0x1c00288f10e4a 0x14c3a082550012)) (q (w 0x14e0bf80198032 0x1c44029828300a9 0x2400380050032 0xa2451a40058046) (w 0x26063824c800f 0x232a00cc28504a1 0x1652011c1470282 0x23742bd4053856a)))))) (q (q (q (q (q (w 0x41202ac25d0412 0x1402e410584b2 0x5fe0028a0c80bb 0xe2128c0050e89) (w 0x145054039800a 0xde002803685f7 0xd2038c00500e1 0x140364035800a)) (q (w 0x1be002806e80db 0x2a8a184c0051531 0x1457e43f7800a 0x160028aea88db) (w 0x20e22c3c1eb0bd1 0x1f6a334c88315b6 0x8f411f815f0172 0x14b440946698cd2))) (q (q (w 0x82412b823c8d97 0x3c0058696847b 0x26f237fc789001a 0x12fa381c57b11be) (w 0x128a384c01f003a 0x1b52386c3d90b7a 0x1e54006800b001e 0x1c462d7893c8dab)) (q (w 0x126238ec51f1395 0xfc435e472587b2 0xe8c07c805c8d7b 0x1cc6147803e8e53) (w 0x1b0239ac4e71241 0x70c02e46c18b9e 0x1cf6119822f01ea 0xfee12783fb0499)))) (q (q (q (w 0x13fa3a0c5d705e5 0xa242c047458a0e 0x52433e86fc8ee3 0x1e560ff85688cfb) (w 0x89a465c2a51035 0x234a46ec4bb0ae6 0x26c246fc6530c92 0x143c3dc48f184b2)) (q (w 0x245606882f49207 0x269a49ec6af0985 0x143c25c49718a2a 0x6c60d882f292f3) (w 0x269e119809702fd 0x153a4d9c1ed05f1 0xbca1d3c3a7075e 0xa942c643af856e))) (q (q (w 0x28361428a1a9417 0x1562516c0a30451 0x2c2c37a4a998792 0x2bc4a34a9d918a) (w 0x2aa623f849a9547 0x8922c3c1e70b0d 0x13fa56dc2b50412 0x39c17a4aeb887e)) (q (w 0x2242cc849a81cf 0x13602680850096 0x1e94026842f0f61 0x2262768920810b) (w 0x54a3d2c2790af5 0x115c4d74afd826e 0x2c6e2dc895a9617 0x291a592c0130155))))) (q (q (q (q (w 0x24bc1204a478412 0x12944ae84b6925f 0x14f43124b278dbe 0x17ae02685ea8c4b) (w 0x1f044fe84230f51 0x17ae02687b10bd6 0x28123d4c2e51341 0x17ae02687b10bd6)) (q (w 0x90229dc6c10a75 0xcd41fe46c18412 0x4409b817e8f83 0x2816147858293fb) (w 0x2ca62528af7096d 0x143c04285eb0f6a 0x12e02587c50f72 0xbd417c81cd03e1))) (q (q (w 0x41628a8104810b 0x1ac2c584570f59 0x1a9c37b806900ce 0x240c02687b10096) (w 0xb444e9404b8f8a 0x19e0b3824a809b 0x1bd2034c0d10de5 0x1e22035c149160e)) (q (w 0x16bc2bf404b8096 0x1e603c86b28bd7 0x1bca3c4c2ab0b19 0xaac3a346f3854a) (w 0x269c00883fa8f5b 0x4405543fb82fe 0x1ed612b8a068f63 0xb9412547b9856a)))) (q (q (q (w 0x84412047c584fe 0xc2600683089207 0x9424b4c04b12d1 0x12c005800f001a) (w 0x1b5a4ccc99904a3 0x12c006800b001e 0x2c007869293a7 0x2fa349c04b001a)) (q (w 0xc7c1c540bf8206 0xe4e13583928717 0x2a123a2c4a70e89 0x9cc5954a078e66) (w 0xd1e0188346950b 0x1a12011c01d0045 0x144c33346858102 0x2cae34c858a8ccf))) (q (q (w 0x103a184c04b0611 0x7741844b2f818e 0x2cc608888e283bb 0x34007800b0da5) (w 0x5ac12546d38096 0x2aae5558a089667 0x1a64439845b1119 0x205436588108d33)) (q (w 0x2cde25284b68d97 0x11b6025800b08d9 0x2ce613082d1146d 0x201440087c91006) (w 0x2cf628a88429677 0x1fa259fc5151029 0x1d640824b418292 0x1fa441f87971036))))))))) (q (q (q (q (q (q (q (q (w 0x2c742c54b439086 0x271e12b89c6968b 0x2d1e40182111001 0x196e19783430cb5) (w 0x17ba20cc419100d 0x27c56282af091a 0x170c477838301ba 0x22f4315865707ce)) (q (w 0x6b41e081c914b2 0x153c2a8832b0262 0x129c4b889c10972 0x1bd435286f90a1e) (w 0x23a437786130bb2 0x26bc37b86bb11d6 0x5dc26b409f88c6 0xf9e0b589a08707))) (q (q (w 0x1b2246c2030931 0x10d43e440c38186 0x18ae277856e8bdf 0xbca32bc6290bb5) (w 0x1e424d0c2b703d6 0x15ea4e0c2ed05d6 0x253c50549399272 0x2d2e13488009693)) (q (w 0x11f45a6c34f0819 0x203c4058807169f 0x2d4621d8429087a 0x32a5a9c0ef0255) (w 0x1dc1ae8b558026 0x3141294b5780e6 0xa442dc8a3496b3 0x17de2fb85fc946b)))) (q (q (q (w 0x12c233846900b9 0x2d6e04b80c88bfb 0x2cc426b4b5d881e 0x2cc6025824f09b2) (w 0x2ad6025800f1569 0xb2a5afc0d11415 0x8fa07cc1bf01f2 0x80a5b0ca0911ae)) (q (w 0x2d8e24e84a10736 0x23244e185730481 0x3c5594b6591f6 0x9b45814ab38096) (w 0x25e6253897896cf 0x2da6105826f116d 0x189426a835112d1 0xd4426d4b6b8a7a))) (q (q (w 0x23dc0da822296db 0x12c02e4b6f8296 0x238e02588e280bb 0xfa020c04b0081) (w 0x12c476403f8096 0x297e0258a5e91db 0x2a007c04b001d 0x12c006400b8096)) (q (w 0xfde02583f6801b 0x1cf2002c04b0009 0x12c398473d8096 0x12e02587288e63) (w 0x20a0d8c1b50361 0x1ca625389bf0a1e 0x160a5b8c37d0bd1 0x12944a04b738b76))))) (q (q (q (q (w 0x53c11749418dfa 0x2dde0f68adc96eb 0x92a5bcc11d14b1 0x2df61758b7b82ee) (w 0x2dfe2e9891d0e59 0x28625c0c16f0f51 0x43424c4b8389d6 0x9ec42a410d8946)) (q (w 0x9a440e4b858fba 0x98c3e54b8784f6 0x1cf25c3cb870f9e 0xa242c2473d8502) (w 0xb0c02e4b8989e2 0x75c0434b8b858a 0x151c2a4846c971b 0x2e462fe8400971f))) (q (q (w 0x136a5c9c3b106b9 0x6e40434b9589d2 0x2e5e49b85ec8373 0x5fc056805702a5) (w 0x5fe1408b32815b 0xa9451b89350cc1 0xb16162812c926b 0x1052599c54303b9)) (q (w 0x29125ccc17707ee 0xc260bb83090a8e 0x291620a835b04a1 0x3c005800d0db5) (w 0x2e6e078812a8db7 0x5d400685471495 0xd6c00580389497 0x7b450f4b9d86b2)))) (q (q (q (w 0x2e861408a1a973f 0x2e8e29e85b30b51 0x122406384d30829 0x2e9630c85de89a7) (w 0x15b42b381bd0401 0xb84236824e974f 0x2ea6171896904fe 0xa142718b311419)) (q (w 0x11f41014a0d82de 0xd6426e4bab8946 0x2ebe1768720975b 0x2ec621a84310fa1) (w 0x2d645c78bad0069 0x2e3a5accbaf04a6 0x14f449d4b8f818e 0x2db62a38b6c9277))) (q (q (w 0xbac2d18b9d09b9 0x2aa2d1cbaf16b2 0xa62055c4030eb6 0x102c0b9460f8c1e) (w 0x5ce0bb825316b2 0x9425acc03d0665 0x121c2d285a102e6 0x134c5cc41738912)) (q (w 0x9462d48b8f04a6 0x16962e985071611 0x2434244848708d9 0x76c0bc4b8f9186) (w 0x2e561a98b949733 0x27c2539c0d914e5 0x10a44114b9d8432 0x253c4634bb38f96)))))) (q (q (q (q (q (w 0xb8418b494f84de 0x2aae2568aaa976b 0x5745dbc5390989 0xb6c16e88bc9773) (w 0x16402d82cc9777 0x265e26f8996859b 0x8ba4c1c9830fb9 0xdac2064bbd851e)) (q (w 0x2f0613f822e977f 0x12b443a4bc39716 0x12b42624bc590ee 0x26f64de88ae898b) (w 0x22ca4c4c20b1311 0xbac00649bd937a 0x16f42b54bc785da 0x14b415286c29793))) (q (q (w 0x2e1c2bd4bcb83da 0x222420e87e0979b 0x22bc28388b2979f 0x109c3f04bd18eea) (w 0x1f9a5e9c86b1112 0x207440d882b1796 0x2f5621387e29797 0xb2a5ebc86d1116)) (q (w 0x1f325ecc05900b6 0x1dd42c64bdb885e 0x22bc4dd88b297bb 0x106c218885e9377) (w 0x2f860af88cc97bf 0x1f725f1c00b002d 0x2f96433889b0872 0x2052544ca891141)))) (q (q (q (w 0xe25f3c8430f5a 0x103423680c506aa 0x243a5f5c40f17d3 0x2d044014bed8b72) (w 0x2fbe03b82ee9683 0x1f324f9c20b13e5 0x8d25f8c8390852 0x98c2bd4bf39716)) (q (w 0x2fde5c5823097eb 0x2fe615582a51009 0x444087809900d9 0x2f3e5e7887a821f) (w 0x1f525fdc2111669 0x128220dc4350836 0x1f32181c3010606 0x2ff611f88390172))) (q (q (w 0x12825ffc2810465 0xc644094c0185fa 0x30163678c03902a 0x30166028b3d0b15) (w 0x2582603c4390fa5 0x14b40e94c098b5e 0x162c45041d38a12 0x303659d880e9817)) (q (w 0x303e2c789af1405 0x2062608c1f70ad5 0x10943e84c138292 0x305e1348c158faa) (w 0x92c01a817108d9 0x1ad45a34171849a 0x104404b82fa968f 0x1c36093870c9833))))) (q (q (q (q (w 0x4ea60dc789101d 0x544117413b834a 0x15240b684dc834b 0x210c3678814983b) (w 0x2b0e56188a0983f 0x308612e82750f95 0x202c611c4290f91 0x309e168884a984b)) (q (w 0x20ba614c0970069 0x309c4104c2b8422 0x215c168882c984f 0x2e965d2814c985b) (w 0x67c38d875d117d 0xa7416882db05ba 0xad44194c2f8532 0xa640e881a29863))) (q (q (w 0x26cc3fb41d1853a 0x106c51449b390a6 0x2a04425441b979e 0x1f7a514c7d30fde) (w 0x262c4314bcf884e 0xa04117498b9132 0xd401b80189867 0xde24b83148033)) (q (w 0x211c41e8463106d 0x8cc1838234986b 0x30de2848550860f 0x217a1dcc3b906bd) (w 0x2be660a8af90852 0x1424421894510ad 0x30562c7858b1406 0x30c65fc8c311005)))) (q (q (q (w 0x2fe440189ab1065 0x57c4f74c398b1e 0x30ee0f686c293df 0x12940a4891f0df9) (w 0x214c1688828923f 0x220421387d8987b 0x214c37e8810987f 0x2d0c4014c418fee)) (q (w 0x310e21187e29687 0x20ac4518a6f0ff1 0x2f3c4434c4590aa 0x275c3be4bcf90d2) (w 0x311e49b8bdc93af 0x2152624c52d13d1 0xad451d4c4b8a1e 0x304e60987fe989b))) (q (q (w 0x20e28480831475 0x24ba627c2091669 0x314612c803d0172 0x30462a285b31821) (w 0x314e216843110c5 0x315640481490fdd 0x210251ccc531471 0x129c4574c538a1e)) (q (w 0x316620e87d098af 0x2a563bc8a950ff1 0x2a5654a87791025 0xfa643e83e91141) (w 0x219440f89ef1091 0xac262dc8350fda 0x20543ef814904e2 0xac63fd88b31086))))))) (q (q (q (q (q (q (w 0x131a62ec8d713dd 0x18fc3dc4c5f895a 0x1fbc0af88208f73 0x318e0af84c498c3) (w 0x205a632c10916c5 0x17d2633c859056a 0x4fe09f820d02b2 0x126a2fac00b1565)) (q (w 0x22ca186c499061a 0x2822559c8af1412 0x150c2d44c69867a 0x15ae2a1856a98d7) (w 0x17a2636c6b11199 0x9cc5454c6f823e 0x31c625784c29517 0x23025cfc2a5173d))) (q (q (w 0x27cc4e381030126 0x29f42a740938422 0x1f1a081c8ab1136 0x28f213cc27904f6) (w 0xd9450449f39762 0x1bd437b86af0bb2 0x5244bc43658a5a 0xcc428f84b6947b)) (q (w 0x7a60f483ae94fb 0x131a1d7c4350f9d 0x163a5d8c031005e 0x1b7c49b82b901ce) (w 0x1f8a073c6e90bae 0xe5425b4c73886a 0x2ea43ab8170872b 0x5c613f834f0696)))) (q (q (q (w 0x130a1b1c363093d 0x2c55a43a5874a 0x1f403f82f6956b 0x31de21d878698eb) (w 0x28fa1fcc3f9044d 0x2b844364a3f97be 0x199c45c8ab895c3 0x16f45c583109173)) (q (w 0x1f6a5efc1ff0516 0x203a63cc865087a 0x6263dc83d0416 0x6614280670eae) (w 0x31f61458151031d 0x27c2368c00f0da1 0x45454d4c7f8416 0x2a3c5ce85be9537))) (q (q (w 0x24604880a4951f 0x2e7607780f10461 0x1f8a640c4350fbd 0x10a43ed4c8384ea) (w 0xa7c1174c859106 0x32263c4883a990f 0x63a640cc8110f1 0x1f320ddc1bf0376)) (q (w 0x1f620dfc80304ea 0x10b65188435085a 0x492518c27b0af5 0x72c2a8412581fa) (w 0x1ac42ec85351442 0x150c17785a89917 0x23c2646c07500ee 0x1bd2478c2110556))))) (q (q (q (q (w 0x235c4e1493d927a 0x32461a18c8f93de 0x1514649c2e70b51 0x21f420e888a992b) (w 0x210c5058856992f 0xb9c17486d29933 0x2fde1458bf69937 0x2c7e005800d163d)) (q (w 0x152a3c0c4ad0f01 0x1c22a5c07500e6 0xede1dd83b70646 0x327642b82a11029) (w 0x2fba1c8c3910729 0x14b4443439580ea 0x234c3ee4bef9106 0x27bc3fc4c9f910a))) (q (q (w 0x328645188551056 0x215c41689ef0ff5 0x20ca652c8a51947 0x329e42187e913d2) (w 0x32a60f385350d85 0xa9450582d10c1d 0xba42fa460f8422 0x149c2c84cab85ce)) (q (w 0x1e2656c2a513d2 0x32444184caf8422 0x211c43687ff10b6 0x32c600980c89923) (w 0x32d61af8cb38222 0x23e610582a111f1 0x202462a8c510fa5 0x31463f7882118c2)))) (q (q (q (w 0x212a62ac65f13dd 0x27e2630c7ef173e 0x27e2355c9e90d56 0x30a43824c5d98ba) (w 0x2f8e0068be2996f 0x1f8a47fc0a311fd 0x1bbc2c94c97992e 0x24e16880929973)) (q (w 0x1f2a519ca3318c1 0x2d8a630c25904e2 0x141c4094cbb8216 0x1fc42d28884997b) (w 0x210265fc80b109a 0x1fa440188330b4a 0xe8c1cd856e9983 0x331614185849987))) (q (q (w 0x202443c874b0fdd 0x1cb447e89f8998f 0x205441687fb094a 0x96c3e748fd914a) (w 0x10743e64cc984ae 0x33362d6857e9997 0x272610882611391 0x25d2667c2830b01)) (q (w 0xb443078297011a 0x282c3778651054a 0x197e32f89c8811b 0x25d63e782d10f95) (w 0x1f22668cc7f0ddd 0x1322669ccc904c2 0x31fc31d4cd591ae 0x27244104cd7844a)))))) (q (q (q (q (q (w 0x3366437884b0fa6 0x131261ccb1d1871 0x22f266dc53902c6 0x1fc17c4cdd8a66) (w 0x70c0254cdf80fa 0x15e62bc8af88097 0x32521f3c2e107cd 0xbc46694af98b66)) (q (w 0xfde0bb83f6992b 0x31f209fc4b1027d 0x8244e341f983f2 0x1eb610587ac8963) (w 0x2ee24e3c4e116d5 0x3c58f4b6b895a 0x2d960af8b64963f 0x2872371c7090dc5))) (q (q (w 0x2041c74a1d8e12 0x2ee61088c2e871f 0x232342c7090d09 0x15241c1408d8422) (w 0x23600e808c985f 0x146628c814b11ed 0x21da63ec6bb0c0d 0x50c2e44cd38a5a)) (q (w 0x172612b87b5044a 0x1a7a3dac26d0f95 0x1a7e005800f001a 0xe762b6839d0ad1) (w 0x332e41c8ccb106d 0x222a515c2911455 0x13ac2c24c919922 0x338e324824099c3)))) (q (q (q (w 0x1742672cb1d0b19 0xd1c2e384c30a66 0x2ec30483ed07de 0x2ee357864b0412) (w 0x15421f6c2091639 0x2c244ff43ef83ce 0x339e10486089613 0x2a021a2c34518e1)) (q (w 0xf542b74c71856a 0x15be10a85c687ab 0x1aaa674c0d10dd9 0x22bc41887ff0a5a) (w 0x2b3c2c74ceb90b6 0xc44078812c99db 0x95c4db4cef862e 0x32f665e8814936f))) (q (q (w 0x216c45985a50ffd 0x1f322d2c8af1032 0x20f4678c8350872 0x33d64b4894699e7) (w 0x241a67bc4f70b09 0x26dc4044cf599ea 0x2b9444d49b79096 0x210a67cc89d10c6)) (q (w 0xe641ee4ca5994a 0x301a1bac37706ea 0x10bc3e84c078856 0x11b267dcc0710ba) (w 0x143c4094cfd818e 0x340667d886299ff 0x340467d84330fb1 0x1ffc4f788309a03))))) (q (q (q (q (w 0x1fd2681c84710b6 0x20f4428882713de 0x1ddc3db85e89a0b 0xe8c4f145e98e6e) (w 0x7dc1708cee8e6f 0x82412b8cec8eef 0x278e27b857e8f6f 0x21220aac1c102a9)) (q (w 0x212c429884d0cb6 0x21b421987e299db 0x12b42804cef90fa 0x34261d884a09a0f) (w 0x16523dacc950f69 0x16565e889d513b6 0x136626c81dd09a9 0x10324edc2891435))) (q (q (w 0x238c26b4d0b86b6 0x135a471c4d912d2 0x320ecc1d903ae 0xd5c26a49a39346) (w 0x28a443c43578a8e 0x149c3d04a2990e6 0x2b605687049a1b 0x5bc1448b311435)) (q (w 0x2e403c89c29a1f 0x34461a1815f04ca 0x15fa689c2910de1 0xad41114d1589e2) (w 0x346621c88649a2f 0x310441f4d1b8fb6 0x324664888a89883 0x21243f58d111039)))) (q (q (q (w 0x347642987cf109a 0x286268fc6b112e5 0x9dc3a54d2189da 0x175c68b8c0c9a47) (w 0x2d1c37a86fb0c7e 0x1b6c21186d0981b 0x197e32f8b389a2f 0x20b444e88871086)) (q (w 0x109c4114d258fbe 0x34a620f87d09a4f 0x1d1a695c4231045 0x109c431430f861e) (w 0x34be21187ce9a5b 0x2192698c42710cd 0x34ce3ed8883084e 0x34d63e8842310bd))) (q (q (w 0x34663ed8d191131 0x1f5269bc439103d 0x14a69cc439083e 0x108c3f84acf959e) (w 0x1a944a54d3b8f8e 0x227421188869a7b 0xad43db4d3f8fbe 0x350613587c68f6f)) (q (w 0x1a6c33f8d230dad 0x5e00b86910d2e 0x203c3e48439100d 0x1a463a587ea8cff) (w 0x2b3a2cbc4a70b2d 0x215a34bc209056a 0xbd234dc8b31a4a 0x1a5c40746d78242)))))))) (q (q (q (q (q (q (q (w 0x5b426d4acf904e 0x136e697884c82db 0x348e456850f1169 0x1ffa60dcc1b1079) (w 0x22a2542c819150a 0x303a692c8110556 0x5440cb4d4388a2 0x10dc4364d4583f6)) (q (w 0xab406889a09a8f 0x94c0ab89729343 0x13d401f83729a93 0x352e1a6832286e7) (w 0x341a0c9c36d0325 0x349441f436d8d6e 0x205415588429a4b 0x239c5ee4d4d9166))) (q (q (w 0x2d2c3e448e789fe 0x285c4b94b4b9842 0x129449e858a942f 0x26e4419493d8a2a) (w 0x2f324dcc83d0f9a 0x1e743c54b27964e 0x5bc5b64bcd8f1e 0x308667c887297bb)) (q (w 0x226c40785d30fe9 0x5b6274816c99f3 0x27326a7cc7f0db9 0xa8431e4ad795ae) (w 0x354e50588369aa3 0xbca034c2a500d1 0x31d42c388cf0546 0x209c16888508547)))) (q (q (q (w 0xcbc4354587907a 0x140e0d085029aab 0x355e42082d11055 0x1542072c0e50545) (w 0x2302151c1eb0a1a 0x341444c4345868a 0x39607288bc8a1b 0x208249dc1691275)) (q (w 0x27a43f449b7936e 0x28ce519887c9a0b 0xa9437980d10b21 0x1ee63dc86f49ab3) (w 0x2fd2663ccc7106d 0x2fe44014d5b92aa 0x15ec62386de97f3 0xe3e1c787a0988f))) (q (q (w 0x35763f5827d0f9d 0x3c005800d0d7d 0x357e1df87a08d7f 0x1f825f1c00f17c5) (w 0x28cc43c4d6184c2 0x1fb43528ae49467 0x282c5cf86f50ff2 0x35566aa887a9ac7)) (q (w 0x3f607f80fd047d 0x3fe19e81570995 0x132e41d87891019 0x35961da83bd0941) (w 0x194c2ef86bd08c9 0x26fc1c8821f057a 0x199c49b84a7135e 0x359e4ae89790286))))) (q (q (q (q (w 0xb4e0f282d315b9 0x286e50d816f1661 0x6560a781670329 0xf8e1f283e310fd) (w 0x17256ec4870819 0x233445641f983f2 0x2b72598c8b1114e 0x139c6874add869e)) (q (w 0x2284229887c9a1f 0x2ca2229c699112e 0xc741a44d698d4a 0x61c06782269ad7) (w 0x232431386450d82 0x35b610486a10d52 0x35be0a48515160d 0xee620783b90821))) (q (q (w 0x100c05580970026 0x2bee57d840e8157 0x1726b8c4391069 0x44c5ad4d73834a) (w 0x35de21c88269aeb 0x298c06481130819 0xe7c19d80130642 0x22ba009c4010806)) (q (w 0x1d45ad4a638a5a 0x12626bccafb07c2 0xa942c84d7b88fe 0x7660ec899c9afb) (w 0x267642d845b1095 0x21b2512c3e31449 0x143c4484d7f865e 0x294c4184d81912e)))) (q (q (q (w 0x28941f1886e94a7 0x2074465883087c7 0x232e56889be90df 0x21f2512cd0110e5) (w 0x108c3eb4ad1885e 0x1c1404b80ac9b07 0x222c22b887e815b 0x272441e4d859102)) (q (w 0x361e42888270fb2 0x21826c4c19d052d 0x15c2354d8b8872 0xf6c02d820080af) (w 0xf6e23988248403 0x36361bf853709fd 0x12846c7c0f30255 0x2d7c52d4d918932))) (q (q (w 0x102c08984d896bf 0xe741008ba68817 0xe641cf849e8403 0x44c47980ca89b3) (w 0x100c1cf840091e7 0x10a417d86da9b27 0x34007800b0dfe 0x13ac58b45f58bea)) (q (w 0x23d42088d16962f 0x3c005803908da 0x345e37f85f5001a 0x3c006800b002d) (w 0x1aac29686be802f 0x274c00b8cf50daa 0x1a4c2528d15156a 0x17d45388b1f08da)))))) (q (q (q (q (q (w 0x41200bc6d30a9a 0xa1c3c886d511e2 0x2c32e80291812 0x5c2fa800f001a) (w 0x2ad434986d3163e 0x345c2fa8d1514e2 0x16b41ba40178a9a 0xcc68b80170afa)) (q (w 0x34007800b0072 0x1bfa00bc54d0bea 0x2c17d86db084e 0x5c34f800f001a) (w 0x1a7c58b86d0802f 0xe401984270846 0x3c2fa82fb0db6 0x5c5f1800b001a))) (q (q (w 0x82c4a0400b8dfe 0x2c0c2f08642801b 0xfac06e80b3013a 0x13bc511400f8416) (w 0x47c042401783fe 0x3a40da82c08053 0x17b2019c2270446 0x29741ba40398a2a)) (q (w 0x1394074c8c30167 0x1b4005410586a6 0x21e2036c07100de 0x10cc41a406f99a6) (w 0x6d6176800a80e3 0xb063fc82891055 0x16a217dc3eb1259 0x133427382930602)))) (q (q (q (w 0x10342bf858316c6 0x11fc10d85ad1a16 0xf1c22b87988603 0xbc360875488db) (w 0x121c00544cd805a 0x2f7400545e18912 0x2d122fac2eb05da 0x2bc671464387ca)) (q (w 0x1284084800a8cbb 0x11fc6468693881e 0x1cc6c7469f87b2 0x11fc34f8d7b0942) (w 0x1afe6c784988d3f 0x16a234fc3d90d3d 0x16c423f840d13ce 0x16c423f85a88da3))) (q (q (w 0x1b5629e8aa48da7 0x100419c80a900b9 0x31c327433987fa 0x35ec494847f08d2) (w 0xd4c0b6800a8c9f 0x31c236dc4870912 0x1fc4068c9ab01a2 0x222c6c287d51016)) (q (w 0x1e462d789108dff 0x214c41489c90fb5 0x129c3ee4911907e 0x132c22b8c1a925b) (w 0x2e3a265cbd1180a 0x2a4a0c353183a 0x35ca29fc5410a7e 0x15061458a551716))))) (q (q (q (q (w 0xe861d083a307f9 0x9a43ef49d38a82 0x10cc43549e7905a 0x27ce4f987e110f6) (w 0x54a52ec41b06a6 0x10b454841538382 0x2a4623f840c885b 0x2976216841b14ba)) (q (w 0x2ad605484690801 0x2f4a24dc1090935 0x102c20645798af2 0x103423e840b8822) (w 0x1f7c2148886962f 0xbf617e8b9a963f 0x2e6e17482e70015 0x17b2153c4af054d))) (q (q (w 0x4b2257c45715de 0x28bc4304aef973a 0x28b615a8a2c973b 0x6125e9c95b1a01) (w 0x29920c2c94b12de 0x26c24b7c21105be 0xca44674a658556 0xe942a74bdd8b86)) (q (w 0x42412943a58a66 0x2e4c4b64be38216 0x1214005435d86ba 0xec1b8496d8906) (w 0x307622884489727 0x1032622cc451081 0x142c07240b38166 0x176433189cd023a)))) (q (q (q (w 0x396168864d0c96 0x1f92285c1f71769 0x143c3fc4ab7956e 0x23cc0a989a6976b) (w 0x11fc24b84931822 0x25ec57c850b157e 0x119c24f415385ca 0xc5c5e183fb0ac6)) (q (w 0x7740bd8127026e 0x25b42d48ba30a86 0x54e172824b02a6 0xe8e1d181c10a51) (w 0x123224bc0730eed 0x3ce5b1805901e6 0x2022246c9d90d8d 0x102a285c80715ca))) (q (q (w 0x13941a988c3077a 0xd60608034877b 0x2132060c2e90629 0x14a640587f10726) (w 0x202204cc09900d9 0x21922b1c80d07ca 0x20d43f68849001a 0x347c3474777900e)) (q (w 0x218421387d68d1f 0xfac41248f387d6 0x344444749a79046 0x21843f987d7104a) (w 0x15c62ba857107d6 0x20e24ecc4390fb5 0xb444b74abf884e 0x20fc13588f895cb))))))) (q (q (q (q (q (q (w 0x23e640888530fee 0x1f2a5e1cd111015 0x31c640f8823084e 0x1f1c53a800d0f91) (w 0x1f3c37e87c894eb 0x109c4054cd38f8e 0x2dc61bf8b7099c7 0x325664a8cc91009)) (q (w 0x20525d5cbab0939 0x33ec512450b8a16 0x2b4656888a0944b 0x1fd444d8c4f1139) (w 0x14242364c4f904e 0x15fc36c858299eb 0x21d447c88648db3 0xec403a8d9091f3))) (q (q (w 0x3cc0954d0186be 0x9dc3f24d1196c6 0x9b43f54d17900a 0x1f2268bcd1704e2) (w 0x345e68b87cf1a82 0x20545fc8c3b0fc9 0x30ee65d8d1097f3 0xed66b283b50d7d)) (q (w 0x1d4093848116c5 0x32ee03887cc8d7f 0x35bc37a4d11906e 0x347e13588c7056a) (w 0x35063f28b351025 0x7b42838ad70ba5 0x35961ac84d495af 0x231415a87b51425)))) (q (q (q (w 0xef61de896a8f6b 0xf6e41383db1045 0x1f2c400826d1039 0x108c3ed4a13992a) (w 0x11dc1f98ac4992b 0x179c2df804911de 0x12633586730c52 0x2c121dec4e50779)) (q (w 0xd6420548ef89a2 0x8240a489dc8817 0x242e4858972958b 0x82425282591505) (w 0x1b0605786c0960b 0x6e26b9c4731125 0xc440eb822f031a 0x25c11941b98496))) (q (q (w 0x13642a581dd076e 0x2e84033818d0b52 0xc2c0eb8b8d12da 0x2e2c161824b12f6) (w 0x19c03640978372 0x33c120418d8eae 0x192c3118265030e 0x1f7c5cf87c6819f)) (q (w 0x2c4442641b98f9a 0x222c44188390fe2 0xede0f68b5e8617 0x224a185c30b1045) (w 0x1f7c42b8c2d126a 0x1366459889d1086 0x1f3c3f582651039 0xb4449a47578eca))))) (q (q (q (q (w 0x2c4618588868ecb 0x2e364e789e91091 0x27326c2c5af121d 0x297c2064d8f8a4e) (w 0x1f9c53d881e94bf 0x213c3dc805294f7 0x14e4068897104a 0x11a420080ef1755)) (q (w 0x98405186968f73 0x1a5e4ce884e8147 0x28ca5d5c509173d 0x1be43a883700de) (w 0x322065c0110195 0x31403640118022 0x1b6053806c818b 0x28b2053c4ad1b19))) (q (q (w 0xfd45e940c984da 0x2f4e26089d6945b 0xe92355c4a50d55 0x9946b643a5894a) (w 0x2c461788b109adb 0x3032675c4a519d5 0x86c3da4c0d9426 0x80c1d88a268f6b)) (q (w 0x286e1428a1a944f 0x30e03a840b0185 0x2c5a205cb5704a5 0x2eec6c44b1786a6) (w 0x8442e385c30ba2 0x12dc0a18bdc96af 0xc422e2c5c50972 0xb126c4c2e5050a)))) (q (q (q (w 0x25ec6c489270212 0xb160ff85b305ca 0xd4c05984950819 0xfc53889fb09ca) (w 0x4245ad4495929a 0x2efc1b784030942 0x24a423f85ad081a 0x1a245bc4bbf999a)) (q (w 0x1bec2ec85d70f42 0x2efc41e80390dee 0x7b438b87590f9a 0x2de641d881b04be) (w 0x1f326c6c52d1081 0x36344214d95887a 0x2c2459e88469b2f 0x27444224b099086))) (q (q (w 0x25544a587a5027a 0x287c363829f0d4a 0x200c4238b3d1a0a 0x6040f68d971612) (w 0x107441c47a59086 0x1f340558abe9613 0x86c41a85c1106e 0x1bd43528b37064a)) (q (w 0x211c59e8843118e 0x16b468a45c1907e 0xe942e288bc9a0b 0x206c5a382d91486) (w 0x9b45268b031712 0x1c5c3cb87590f9a 0x20f428c82b50436 0x17642eb85c11a0a)))))) (q (q (q (q (q (w 0x1fa4352863f0d5e 0x32a437a86f70df6 0x2cf415a88c71a3e 0x170641f8843108e) (w 0x330435582831035 0x210429685070fd2 0x2e0c2e046ab9066 0x20da581c8331006)) (q (w 0x1aac4214bdb97b6 0x16b42bf895b09e2 0x344441f8bdb107a 0x25346c68ca69983) (w 0x2cf460a86f70bb2 0x2c0c2c185ab1086 0x116c688883f1982 0x2c0e41d8837108e))) (q (q (w 0x36145158b1b1685 0x2c0c5a1c5af12c2 0x33ca581cd11108e 0x278a660c48b1706) (w 0x278e66085af06c2 0x278c41a8b43108d 0x108c5bc883893c7 0x61437b81471916)) (q (w 0x206c01c8b3d02be 0x2c0c13b87a5108e 0x20cc41f87e91076 0x33cc3e6884313c6) (w 0x2bda0c2ccc10916 0x1bbc6a147a588a2 0xcf41f08b6507fa 0x24a42068c8d015e)))) (q (q (q (w 0x206c213883908fe 0x2e0c40188350506 0x1aac2878843153a 0x20fc3f482f11082) (w 0x1f3447a82550b5a 0x2c0c0c2883d108e 0x35b451e88408d57 0x206c4018b4102be)) (q (w 0x1aac4198af11646 0x61441e87cd108e 0x344c0c2c83f0fd2 0x160c14788028d57) (w 0x1aac41981850b82 0x200c4a68d7093c7 0x278c2d6883d0b82 0x1aac41981850f9a))) (q (q (w 0x16ac04486d88b83 0x17060c286ab0b82 0x2e24355c8f519e5 0x6160c285c10512) (w 0x20f2064cb410191 0x139465d45c1999a 0x30d22e0c1850b82 0x17061fa85c10916)) (q (w 0x211a4f1c70119e5 0x2c0e41e883b08ae 0x190435385d31081 0x2d04200809b044e) (w 0x210c2288803168e 0x1fa42c182551336 0x20dc581857f09ce 0x289a320c1850b82))))) (q (q (q (q (w 0x2ad40868b438732 0x1f3455f8b2307fa 0x114453888350c82 0x170441b8b031336) (w 0x170658185ad030a 0x210c4018d1f108d 0x1fa457888331336 0x61458185c11a1e)) (q (w 0x19042d689648c83 0x32a2e0cb030b82 0x166c12540cb8222 0x2afe4b282830c83) (w 0x2bc4419827713d9 0x1344191839708d6 0xf44218abf02ae 0x1c0441a87350fd2))) (q (q (w 0x1bd4311875b0f9a 0x170428e8b3d0b16 0xa0c1fe8cc5108e 0x5d43204323830a) (w 0x2594201832300da 0x2102191c1850506 0xc944238971094e 0xa0c28e88430646)) (q (w 0x1aaa191c5c1030a 0x33ca1cbc1850e02 0x15342118839020a 0x13463e6883d030a) (w 0x61426889eb1085 0xbda268c3970e62 0x20d217bc2d90232 0x14ec538877906ce)))) (q (q (q (w 0x1e5c3ac82d70b5a 0x20cc40d81850982 0x15cc5fe42d78752 0xe3441a897113f6) (w 0xefc2e081850786 0x22f40ad89ec8a3b 0x147434288cf007a 0xea417b82d703d2)) (q (w 0x175c65387a10d12 0x1a94311864b0bb2 0x305437a86f70df6 0x1c5c3cb8759167a) (w 0x1f3440d83f50b82 0x20cc42181ed0916 0x95419188470fd2 0xe5c146828f0e62))) (q (q (w 0x56e0c284d11336 0x6141438af113c5 0x14ac27284d683d3 0xe341968799106a) (w 0x33c10281570bb6 0x12fc25c8227013a 0xaec15e86a50c7e 0x1d642c5859f0dea)) (q (w 0x17040c287170f2e 0x200c13888470a2a 0x206c5a387cd02b6 0x56c3f48b4103d2) (w 0x210a067c1850e22 0x33e0c280cf0d92 0x2104287806b0b25 0x9b42e088471862)))))))))) (q (q (q (q (q (q (w 0x200c3e680cf1066 0x230a035c7e902b6 0x296441c88e108e2 0x52c5c188430846) (w 0x2d1c60682d91486 0x7346788b891036 0x12442eb89b9149a 0x1bd437c86fb0c7e)) (q (w 0x1c5c3ac883d1356 0x20cc13685c1030a 0x30c403588030f9a 0x3334067815b108e) (w 0x1ae0c2806b09ce 0x20f4035842f106d 0x33e3e681851336 0x1c20adc06b1995))) (q (q (w 0x2cf40518803092a 0x1ac41b85c1030a 0x211c0ad87cd019e 0x1c441b40a39066) (w 0xfa038c7cd00d6 0xd4c2dd80b30e22 0x33c0c2807114e2 0x20dc3e68b090146)) (q (w 0x139403840a380d6 0x24a2051c0a3030a 0x11fc47a8251048a 0x1ac5ed415b8b5a) (w 0x32440141e9907a 0x16ec5c48cc51066 0x1f34272883714e2 0x614051881b00e2)))) (q (q (q (w 0x2cf42c586f50c7e 0x1ac42385c1019e 0xad4527406b83d2 0x252c10f858c80e3) (w 0x12944ae89370ca6 0x326099814c8147 0x18aa0c2c39f0675 0x30444b641e983f6)) (q (w 0x30609380c0843f 0x16a215dc5b51359 0x143c3ee42d792da 0xc8e5da826505ef) (w 0xc8c3ff82650fc5 0x348c2dc89648647 0x9dc13e881910b6 0x2f443ff87e304e2))) (q (q (w 0x2f421cbc32314a6 0x2ed413e8d2317da 0xc8c529839705ee 0x2ed417b82771896) (w 0xb8c0054323872e 0x143c43342e185c2 0xea62878876872f 0x226a25fc50f1109)) (q (w 0x268c06244d18a1e 0x14761ac835b018e 0x14fc00581f70ad1 0x14fc6b280c48a77) (w 0x15ce1748ba28ad3 0x16f429f87150a75 0x167e58d87748a77 0xbda2ddcb830ee9))))) (q (q (q (q (w 0x16ee2dd83970872 0x11ba320c50f1145 0x3de2a08bf701ee 0x15a2237c5b30ad5) (w 0xd4c4ef890d018e 0xdda2b4c77509c2 0x108c26843cf879e 0x10a4691899b097e)) (q (w 0x15a425f877505ee 0x15ae4cd8d228ad3 0x10942b4c569072d 0x1a163ba899b1a46) (w 0x1a142b4841f09a1 0x1aae29e87748d0b 0x137c38ac43d1a45 0x104406282f71aca))) (q (q (w 0x1aac4f085690eea 0x1cc621e82f68e2f 0x1d6623e84810015 0x2cba401c24909b9) (w 0xd6c175800b022a 0x1c5417b41158e2e 0x94c28e84df0e2b 0x1c5c2b4877507ee)) (q (w 0x10e42684115822a 0x15a4498825385ee 0x12fa08ac115018e 0xe5a08ac1150d0a) (w 0x1dd4270851d8e62 0x12fc55283968ad3 0x10863ba8421086e 0x14142b4853b09a2)))) (q (q (q (w 0x15ca29dc7750a7e 0x10842688569890a 0x1086355853b0eea 0x134429dc43b05ed) (w 0x98c0738bf48ae7 0x2e449484be81cf 0x13417a80af024a 0x24dc4648c0f0b12)) (q (w 0x18442bd86df0dba 0x147c63a81b1119e 0x39c6298263132a 0x198a073cc4b09a2) (w 0x45452980e71ab6 0xb442108c4b0a76 0x294c2108c4b18a6 0x1dd42b580e7822a))) (q (q (w 0x39c2dd8d22822b 0xea2073c11509a2 0x49c59941158866 0xf9c15d82d70496) (w 0x49614581ff05ca 0xe5a0d8c3d108dd 0x39c3204263887a 0x10ce1ec862a8843)) (q (w 0xea2237c5fd0e49 0x14ee237851f886a 0x15ae2de81ff0865 0x2c09383630181) (w 0xd8e57c85bd0362 0x24dc1b181fd0a75 0x15ac191857b0dbe 0x1dd42de850507b2)))))) (q (q (q (q (q (w 0x98e17b826305ee 0x98c28e83d9043d 0x87e2b987750a0a 0x1b3a131c69d0155) (w 0x1dd467f80cf19a2 0x36041f2845b13aa 0xea410f8d2301ce 0xd8e10f8d231646)) (q (w 0xea43ba85b91459 0xd8e1b1821f1a46 0x348a1d4c42705ed 0x14763ba821f0d3a) (w 0x14ee10f859f1a45 0x15ce29d83a9072d 0x2bec0578149125d 0x12fc17b80ab007a))) (q (q (w 0x294c0af82090ae6 0x28d44878bb50646 0x1dd42dc842101ce 0x33fc10f8d2306c6) (w 0xc8e29d83970a3a 0x94a1b1c2830155 0x94e3ba89650b6e 0x39c17b80ab0229)) (q (w 0x94c1d484bf06c2 0x10341908d00822b 0x13442db847f04a7 0x39c3ba82f70872) (w 0xea425f8361022a 0x8c0c341158646 0xcf454884d08047 0x33c1688c8f126a)))) (q (q (q (w 0x12fc21089d50eea 0x312c1308d810752 0x39c08a8a530646 0x10321d4c2f7176a) (w 0xff46bc8afb1aea 0x24542c7451d8802 0x1dd404483a88a77 0xea42d586d88753)) (q (w 0x4561918775022a 0x75626381d50985 0x2cba08ac1150e29 0x193c34f43a98902) (w 0x134425f83d90b62 0xc8c3ba843b0852 0x147c17b8115072e 0x256c1cb42f785ee))) (q (q (w 0xbdc6918775022a 0xbdc5c18d228903 0x45608a83970eea 0x1fb44248a9d100d) (w 0xe5e213881e85ef 0x207c2c185b71aed 0x140a25fc7cb19c2 0x16fc2e2831f136a)) (q (w 0x18cc31a81cd0c52 0x50c526808505f2 0x1aec2eb84b716ce 0x1bec352863f160e) (w 0x22e446286f50dee 0x73615a84a70246 0x20040e68905104d 0x4540c084ed051e))))) (q (q (q (w 0x1c4c3c9882b0a9a 0x95440e87cb0eaa 0x1e942c541cd897e 0xc7e4ae8937096e) (w 0x5740f281890c42 0x29c637415d903a 0x1aec0db80fb01aa 0x1bdc658832d0136)) (q (w 0x282c1af89d70806 0x21bc057840d04a6 0x11fc41280cf191a 0x57418f86011252) (w 0x13ac40f803d1a4e 0x1d543898793120a 0x95440e84a70f96 0x1f9c4cd88290b6e))) (q (w 0x35dc5c1881e81f7 0x45425f81cd01f6 0x299207dc82b0f96 0x33c5a3880104aa) (w 0x20a42dc869d0b06 0x19f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(2,8302039254095380144290),(3,1153058409979240617),(4,968378385838825631),(5,13825851550),(6,3800398610091699773481),(7,225331383500390860229234073619),(8,100066498166935),(9,968391031296278676),(11,8892402623947866644649),(12,7932973756138441334953),(16,136904768495800),(17,402906951439128792959730061647830723919878),(18,11806208974138999431207),(19,1085498367583641769),(20,53175285961234361082316596293316878361),(21,1333096279584350215),(25,3434483558739981813447591262246866852419600388),(26,873798943896756375),(27,633893310419657238951633584304),(28,1711436585461620827),(31,1376393),(32,1638537),(36,2121217031292210508619400947748094243642788652831612125188),(37,15906611389),(38,11437274092115052650518),(39,14899929159),(40,1153045214564843613),(41,58035154767052343392026660),(42,544968543952085028),(43,123160135041197),(46,13691617436),(50,14942214005766452543494),(51,855785096552456355),(52,115154796513254352259309609),(53,2039866),(54,959373385405841557),(55,8855473099855998812244),(56,14020088496006164389941),(60,13245014476742516326422),(65,37783101322572609528234026),(66,6491123774564741343056225133461536),(67,1080961229026328744),(68,136905372377257),(70,11419185885345206695549166919289505499485137141766),(72,10182981076687983411221),(73,3501638963419682434023411454451053763412230148),(74,126033542186047456325828627),(75,5192891137762883263382887425548465),(76,873787398487720084),(79,20771479618803674140389415926234136580),(81,126035128889809657284673589),(82,10182981046451145187346),(83,13355929156956256428111),(85,8486470664937690136756),(86,7822248249101363986583),(89,72544109475052479235801224),(93,38457021964585719994547550442771019561886493491204),(94,10256777031044749778962),(95,1252047979033092119),(96,9445746381770938777759),(97,8560329699923527458967),(98,968380584794800279),(100,10773132754267501035557),(101,117660563300503),(103,5050916747928557379632855286988841),(104,309519165554831899202022613017),(105,176480005750844),(114,1906509019250769048489790298171229105716672659246318403588),(115,15503171693),(116,594281345077924867025046913160),(118,130869614444426742494085140),(121,77380107905923623541080221),(123,8265136752702667530409),(124,121508921319589),(125,75264524561026480090357814),(126,11437233557518980227103),(127,13208765064918489423970),(129,111230030850617539734372458),(130,75264487748620720365183112),(131,1072084487135500449676905406486),(134,9445746396615688061084),(135,873803341943267476),(138,1024109),(142,96717644530285399425548319),(146,77380144799395826497921193),(149,105563922088092),(150,123156108132508),(154,130869835760325128897200163),(157,788225053687054499),(159,15237474504785585840163),(162,11363460092572981370921),(166,10773132750418941878306),(169,633898146196650611220860543144),(170,130304208838818),(173,1121523315909517495),(178,10846928735012546469922),(182,8781690621113876734121),(184,64987179291726390381420702),(185,127008560046263),(188,819750800968704162),(189,1035923583082487970),(190,1035927981128999074),(191,855784546662473897),(194,121509458256066),(197,6166585413865649138679527527186440),(198,7932973754488771240105),(201,574464934093543529900582158500),(202,70124486763725866201800840),(210,846777897163530409),(216,8892393616749014556848),(218,113262516953262),(219,15680214383551335211049),(220,72541747845896950700843032),(221,6973698017312745242760),(223,98964167147577),(232,6369414459848786694579663816376346),(233,37783101309059609408217129),(234,1612345298024710191),(236,9445818460808339390639),(238,131405465313438),(244,77380144848943669944098985),(247,11215908654132681343016),(248,11216124826914795126824),(249,1117009263874203721),(250,9445818460806795616425),(252,61662338058802992224895112),(256,42540184515161372647941853069813596328),(257,1080978823360118984),(258,1751954682080706564),(259,1080969475564880040),(271,106111261679725),(286,11437274093764252966950),(296,9445773419313433657527),(305,616566985831221823245230047425),(307,100066833408057),(316,92367097438265),(337,13577312605488443564077),(339,1878057675569782834),(342,1711436585461309485),(344,1080962877890625628),(349,8301904129064732852384),(351,1541621604640814286542195166150660),(352,1121498019154804776),(354,8892339555959689355433),(355,12886450356),(356,3187019),(358,13758865588),(361,96717644530287048156061721),(363,1153052361591603374),(367,170980635459634),(368,113262651236535),(379,60453375341196063496044616),(381,33249260510084283572494386),(382,105016045346974),(384,616566683636705444831140692021),(385,8302034746648737341625),(387,869294245764432020),(388,77379775864512703039332510),(389,69521130699095920522174550),(390,8302034753246813757629),(391,527421698712905554112838803506),(396,1711436585461702748),(399,1878118150991347810),(401,12953034861),(409,11953868503918762827842),(412,990909029500231852),(413,112163609419970),(418,487302628405029536591845375014026571022340),(419,2089303612203088261587729672962052),(420,12027664488512367419458),(427,127558852665539),(430,633898146454999612642135916720),(433,616563660731806546457364209847),(434,14056927950305380589641),(438,15385080012813586194474),(441,614090803521164627243542544552),(442,72544109475047531433476232),(449,1071984270166646959),(453,1459212463790161989),(455,517290344743213578144359533134091856977924),(456,195719647174733),(457,3984960626420970070057),(458,113812339941558),(459,900819986871140377),(462,633898146676441619514552549552),(464,15906545869),(465,15906611365),(466,13578415989046484197455),(467,1657386792527847503),(468,123709488029855),(471,105561237135424),(474,77380071012435476189020318),(475,309519165960538668335360303145),(476,1035946125218562198),(478,136904701567177),(484,12396644407632502292552),(487,8892375592454497812616),(490,77380144848956864352297136),(493,1008923976489754678),(494,1080987069898670284),(495,1080987069898653896),(496,1035941177416278213),(497,14363033683),(499,106115154436265),(500,15034122364),(502,1715925339601297461),(503,13577312605488510672943),(507,8523364145387386757278),(508,93090424367598141247471652),(509,69521056876091379293683876),(517,64684910943332936401150118),(521,999917328669417622),(523,15034138709),(524,900818887359766580),(525,16644751572),(528,8389501030),(534,16644833492),(537,77380144848953015792959657),(544,20771418766623103065175181218470658098),(553,15034122333),(562,1947341606001797778061369811271684),(566,37783101322573159217193033),(567,77380144799411771429953708),(576,17180893293),(582,202867143884836),(584,3514721),(586,9187559539625948684469),(587,77380144794892226937675951),(589,8302034753246813479063),(599,37782916796577929981739082),(600,11437274092114985525270),(601,1878059874593038386),(610,1612349146919657510),(613,1711499814829981821),(614,1396215943801511943),(617,8818584116956870533279),(620,8855446067262446764088),(621,117660629868608),(645,107603253337730461379420212),(646,93700237531319549295919200),(652,1603343596663513133),(654,8486493184036211065014),(657,2515296122368746694291070814126084),(658,1966317),(659,3121521),(660,529896371895068790510588706875),(669,37782326356634788933599264),(671,132507192058014),(672,959378883769442473),(677,131957436235935),(683,202317723713553),(689,116560312819764),(692,1085494518890373279),(693,8892393616748611903657),(695,119988322814695694584037380),(696,8486403093898700972115),(699,237501088940082),(700,16644751560),(707,1008911881861857343),(714,8855473052020531232804),(715,4612194984015327305769),(721,1040449723704852642),(722,8855301945476361715822),(723,206716306726965),(735,14351864145614343290884),(736,16710869050),(737,14499438098204019703812),(739,14647012050793696116740),(740,28134843239763565523267149969287666836177953013764),(741,14942159955973048942596),(742,14794631044877875544068),(743,15089787958356128956422),(744,14610172612439680614406),(745,1603343596931948585),(746,19932323896),(747,3547457),(748,3481969),(749,14315015698961427202052),(750,1541621601013594069809542570573828),(751,14610163604140780027908),(752,14967038126),(753,14942204997467551956996),(754,126940605530679197676290068),(755,14351918195407746891782),(756,32039412254162035220398108),(757,16712007873),(758,1711436585126076507),(759,98964167368756),(760,77380144655277889508679840),(761,126940679326662691903455254),(762,8560329692228892418217),(763,2285845),(764,3252501),(766,123709890928812),(767,3252503),(769,3449113),(770,3514649),(771,233103042428978),(772,231453774987314),(773,235302065684530),(774,3514715),(775,4612172442925231693850),(777,3383643),(778,3416379),(780,3252517),(782,3252519),(785,3449129),(786,132506654941350),(787,3547433),(792,3416411),(798,544968544220520489),(799,3449141),(801,37782916801080430097506354),(802,3547445),(803,3547447),(805,3449143),(807,77379554458560468312654007),(808,3383611),(809,229254751731762),(811,11031495253841127014404),(812,136904701313193),(813,4058770141606545367113),(814,15348371143660096864294),(815,37782510923156367031590937),(819,195720250826797),(820,767592345487049329129604661289),(822,3219781),(823,3252549),(824,3318085),(826,2679109),(827,14462634706242028232770),(828,3252551),(830,3984938108422833217577),(831,123158725558324),(836,96718677547953526690521113),(837,1040437629144195241),(838,196828621234246),(839,188573156950054),(840,475419754582204800360214102069),(841,77379554490086765215989934),(843,116561118208064),(844,123159530414173),(845,8855446079357746331760),(846,136905372475573),(847,77380144799407922333876406),(849,544994935116857380),(850,3449189),(851,3481957),(855,3449191),(856,3481959),(858,12214247475),(859,3416427),(861,3481963),(862,14647124667723489001476),(863,77380107905919774847672479),(864,11437661400033671946278),(865,563012083210747952),(868,136905372786881),(869,1080990366486618164),(871,1711436584052023349),(872,108207753199580965549957218),(873,1085498367181250750),(874,132506655056073),(875,96717644530288698296041501),(876,9445854494550543220916),(877,8781690633209645703337),(880,563016481458847800),(881,107605171330660042675683368),(885,31132238202054700417024041),(886,96717644530287597978984473),(888,16711688376),(889,96718677764131257345040425),(894,1387144423317872681),(895,554661821772784279217408491585),(896,136904701452472),(897,544997684500004920),(898,828761848514101396),(900,23891640325),(902,8892344074403931758751),(904,136904701386921),(908,195717969240100),(910,1603350193397932105),(912,968378385771577503),(914,9445818456959444811977),(916,563010433741979690),(918,11363757331797856657449),(922,136904701288617),(923,9445818464106203160752),(924,11806208973589176557600),(926,8744675525879773077668),(928,15975173135897138233392),(930,1630365194897940554),(931,37782916629923850497703956),(933,4612194957624632320041),(935,16644833494),(937,14362288225),(939,105565331456057),(940,123710025162926),(941,14295793821),(943,123159598170308),(945,15034138745),(946,309514329630070911312536723481),(948,1035951067181736032),(950,16644833480),(952,1153058409375260841),(955,69520614190260757142847560),(956,195720318378052),(958,1603407919570575428),(960,13355951675504417628234),(962,123153691787357),(964,1711436585125765173),(966,563012082405703716),(968,136904768495799),(970,77380144857966264442167465),(972,4612194985665668808784),(974,1333096279584350225),(976,13577312604387119996969),(980,106115154387110),(982,4612172439626495467540),(984,98966986522773),(986,55010736964908552278130724),(987,4612100385330925314068),(988,633897843965294802699697062045),(990,11363464597822077575204),(992,120960574890179),(994,106115154485414),(1025,8781690619464139595927),(1079,105565330579510),(1115,544989436484976690),(1116,68726657818669),(1117,11363739320698083385380),(1118,14462598659850004201478),(1119,1582191371073917402547305542893572),(1120,2089281327771555914135819929124868),(1121,127008492937417),(1122,1711436585125814325),(1123,1711436585461358645),(1124,3383607),(1125,170982447603772),(1126,1612350796187099174),(1127,14499483139698522718212),(1128,93695551328666912121307177),(1129,93694961032856553415655449),(1130,3984978655114875707442),(1131,2941239),(1132,272379151208766884959312298022),(1133,1008905279020638229),(1134,107605761446326966176481300),(1135,242662544862056434120058617881),(1136,106389051217826614904102937),(1137,1044962120968954014),(1138,3383659),(1139,594249001847615632919595925564),(1140,1630371791967707210),(1141,1630365194897940522),(1142,131407143297182),(1143,75264229494189942858244277),(1144,37782916823580283876319273),(1145,13422485587),(1147,195720318345252),(1148,569516498519276921379453976674),(1149,3383655),(1150,39881505278420898231741818352213385272),(1151,2089330851116078446908755725811737),(1152,11363757331797856657444),(1153,11437247068867953737750),(1155,1121496924677259414),(1156,9445746393866908729503),(1157,1612406874165796902),(1158,127008023060630),(1159,140754200043703),(1160,11438017259179548131415),(1161,3088681),(1163,13208364209366475857993),(1164,1711436584387829820),(1165,3088753),(1166,2924853),(1167,3800335559696916586537),(1168,136904768397481),(1169,824258248953872534),(1170,4464364296557258113044),(1171,77380144655278989020307616),(1172,15101255830),(1173,869299193969549462),(1174,811032),(1177,229256563753020),(1178,309514329630070912962005499929),(1179,3416445),(1180,563016481055932472),(1181,132506654679203),(1182,4612194985665333264454),(1183,120960574922947),(1184,127008023060649),(1185,3481897),(1186,1711436584052072507),(1187,1121500773102297238),(1188,1711436585461358651),(1189,1603350194404778020),(1190,136902688022697),(1191,563016481458626613),(1192,21542936632),(1193,544992184458739750),(1194,3449209),(1195,120960574922953),(1196,123709353992393),(1197,140754200436937),(1198,3416421),(1199,3416373),(1200,140754200043701),(1201,2629941),(1202,140754199961781),(1203,140754200436967),(1204,113262516822174),(1205,1071984270166909129),(1206,15101321390),(1207,29621708125842119395303462),(1208,563012082405703748),(1209,196819494158374),(1210,864791188241604632),(1211,196819964190790),(1212,195721459228708),(1213,106115154485398),(1214,23891599365),(1215,13577312604387119996973),(1216,208915598811228),(1217,111230030877639138505138200),(1218,23892639749),(1219,12765583798754507153434),(1220,11585118262331840045082),(1221,886434589628002243432388755543),(1222,16712007737),(1223,17181909049),(1224,27918278712),(1225,9445818456959310553295),(1227,136905372786886),(1228,8781695141206379839646),(1229,136905372786913),(1230,954868680360681536),(1231,15906611372),(1232,37783101119885884667658285),(1234,37726237701609613682603340368872850858710633857028),(1235,117659958665270),(1236,93090424349585941761245209),(1237,1711436584052072501),(1239,208915598762076),(1240,32644797429120939409686569),(1241,6490940583621243767063377816780832),(1242,11363460092572981239833),(1243,767586904509744824182049849366),(1245,1603413417061531716),(1246,195729176887364),(1247,208915598762044),(1248,927846538881171508),(1249,13208332681418425950249),(1250,14020340737721699901547),(1251,1085494517279744158),(1252,11437373174605591011353),(1253,1603340847549096009),(1254,13577312604388260913200),(1255,13577312605488510935113),(1256,1121499673590669476),(1257,1067470222628659369),(1258,1884259),(1259,1035896640953155644),(1260,126450683093065),(1261,1121523313560445097),(1262,486442641329111076),(1266,1153058409979224233),(1267,1080963974248136761),(1268,13577312605488510672937),(1269,16712081639),(1271,11437445232199628939305),(1272,227055728476210),(1273,16644735176),(1274,1612349146650828835),(1275,33249260510079333622497321),(1276,13208364209366475661353),(1278,954864288220373155),(1279,1603340847884443689),(1280,126038375449184045097173028),(1281,105561505742909),(1282,140754199945385),(1283,569483248557709473859642834972),(1284,1612350796187099206),(1285,1711436585125814331),(1286,1085494516742807721),(1287,563016480049299512),(1288,563016481123303480),(1289,105565331554361),(1290,111225787599529900138831945),(1291,209463877877798),(1292,16712081640),(1293,1044962120096473257),(1294,107606351922296704683540516),(1295,4612194985665668546608),(1296,196819964190758),(1297,72846562326919315621159088),(1298,15034122440),(1299,8855450583508270547144),(1300,792354168956916467393194786876),(1301,1153058407294967977),(1303,136902688047273),(1304,206716306726937),(1305,72543371461148498146787387),(1306,136905372475561),(1307,792319407653467451461401509913),(1308,123159531028601),(1309,1711436585461702716),(1310,1603350194001715241),(1311,117661972889721),(1312,954863184681533497),(1313,93091900048575593386844185),(1314,71939609662749816162336918),(1315,11437373172956055117849),(1316,9445818460807802511536),(1317,8523364136590689722526),(1318,96717644530288698296016921),(1320,123160268906652),(1321,12214706230),(1322,959372835851509917),(1323,896341132478258300384304611370),(1324,2292152470062705267505270049783812),(1325,96718677547955176495046704),(1326,16644890836),(1327,118210789138606),(1328,1117015861279785053),(1329,68177305133159),(1331,1693459025088544889),(1332,963869282814124084),(1333,4058747612061388652585),(1334,15034138836),(1335,34155954726159423440871465),(1336,140754200355017),(1337,15121510078609214046209153087049875460),(1338,5192913407989389579804584024956952),(1339,98962556772404),(1340,1153058409979633848),(1341,7464421965171852275563080012275766),(1342,1603350193397997645),(1343,15121652085187000624538223610226065412),(1344,96718234970215894344867865),(1345,126038375449184045097173033),(1346,6641584539450678804578),(1347,8322293833),(1348,15034024060),(1349,98964167139369),(1350,116561655111764),(1351,8377598313280522735265044985069572),(1352,15101255878),(1353,98962556756020),(1354,1603380434665570372),(1355,1657386792662081613),(1356,7464758664006353824778966415245360),(1357,9445737374571684036767),(1358,563009331411722281),(1359,16643981411),(1360,1333096278779002897),(1361,1121500773102297111),(1363,12080406580),(1364,1013430876867526816),(1365,4169446102448839639090),(1366,1008859096914763817),(1367,77380144848956864553558189),(1368,563012082740985892),(1369,1612420616316313670),(1370,123709353795741),(1371,810740300024061992),(1372,208915598319661),(1373,123157382897716),(1374,1914090321684774950),(1376,1071983718196240559),(1377,15033401465),(1378,3984938117768413618217),(1379,92367097372725),(1380,128106796474565),(1381,1121527164602867913),(1382,14295400541),(1383,37222075726221706104852728280366120980),(1384,123159530405913),(1385,120960574849045),(1386,563016477834649641),(1387,34156102444234348421357609),(1388,1612349146650714147),(1389,93091900089109639636361236),(1390,14430101705),(1391,6166585413865649138680627038830600),(1392,13422788729),(1393,1878059875398467634),(1394,29621708139352918277414950),(1395,1715933587817988176),(1396,486442641329258546),(1397,896301837887633380293108015195),(1398,1896077572711030825),(1399,1008907483748769950),(1401,98966516719765),(1402,12765570287955625025562),(1403,14765695045),(1404,132506050896047),(1405,1035946125218586774),(1406,94569275646117),(1407,12629146746706792224430061777502388228),(1408,69953158760140547006117112957791944708),(1410,15385543880822936215593),(1411,15532644931812305838116),(1413,1711436585058967643),(1414,24764162104),(1415,4464621033075992297528),(1416,72544035643022043966521409),(1417,1711489362825150524),(1418,209464213651524),(1419,1044962122244219081),(1420,242661033077579106528583368726),(1421,136905372541121),(1422,209463542431794),(1423,131955757621360),(1424,1724175665335251888982071854546948),(1425,136904298733749),(1426,107214464581781),(1427,7084369445964351332420),(1428,1603402427918024807),(1429,1711484415022825569),(1430,8892375602350102446216),(1431,122060220588191),(1432,13208985781440458194982),(1434,34156102471260893316792361),(1435,195720318345284),(1436,96718677692073663307112473),(1437,96721149938648735061647412),(1438,131949784834106),(1439,1080962875004919860),(1441,8855450583508270514373),(1442,4612172461069388365874),(1443,12215287859),(1444,4612231013360290193464),(1445,100067638714425),(1446,122060220784841),(1447,123709488226505),(1448,932344087032791065),(1449,105563922088085),(1450,117660831694999),(1451,28683162828666156985474082927229408600369316020228),(1452,802210535703354209212077121545),(1453,100066162565269),(1454,999917326991343765),(1455,37782916652443498103365680),(1456,2292177235513468507785855307759638),(1457,77380107905923623541080224),(1459,11363487116369768685587),(1460,4464553463685533098037),(1461,1612347497383321641),(1462,1044962121036144806),(1463,107605761603952953134563373),(1464,17780270328602092265278209970992627716),(1465,136904298733752),(1466,846777897163497635),(1467,96718234970215894479085593),(1469,1040435979876753583),(1470,127005942538415),(1471,37783101309035419548426281),(1472,127006546518185),(1473,16712081609),(1474,105561237307449),(1475,105565331071033),(1476,136902688039081),(1477,112163139592373),(1478,911184322289079305327239503913),(1479,127008023060654),(1480,123709353722004),(1481,936859236700815369),(1482,8781690628810659405990),(1483,1878069771338784859),(1484,860287595661549730),(1485,13826007231),(1486,1121497473627144264),(1487,37783101322573157069447209),(1488,1040435979809628329),(1489,1085494518689046718),(1490,1541591888941272553707278082113540),(1491,633898146676441610717519790248),(1492,927847638929694901),(1493,37783101322572607313633321),(1494,1071983719337189542),(1495,118209782268063),(1496,196819494387719),(1497,117659958976566),(1499,13208350698567593484326),(1500,427426556495008514277295351661830611288080),(1501,118477608298068373619736582),(1502,1121499673456353444),(1503,9187491976835310887094),(1504,869298094457921700),(1505,35560499976020426369694405743488606233),(1506,126458065084500),(1507,113262516953251),(1508,72846562344933714600403120),(1509,58035154713018495121809462),(1510,1333164457022914577),(1511,131955758268528),(1512,1966189),(1513,563008784206168124),(1514,8322211913),(1515,14362935420),(1516,13758890173),(1518,7971157823259966379557825250639876),(1519,72846082585455016682102953),(1520,13208377722364716572713),(1521,100616455331999),(1522,15034024042),(1523,594265625131055671227481210900),(1524,67103315912818014496735383),(1525,8191322743263917785246),(1526,136905372475575),(1527,8855473100950074122326),(1528,14362288186),(1529,918840439003709588),(1532,594269253937908574151661592628),(1533,34156102471260893585268777),(1535,824258248953856148),(1536,77379554490082915918536893),(1537,14020606458894264008756),(1538,1711499811876741212),(1539,14227873865),(1540,16711688373),(1541,1711491010951643228),(1544,1085497266528592047),(1545,98967321804837),(1546,1711499812682047580),(1547,963880279540703287),(1548,968382784556253333),(1549,14020534401300226211936),(1550,12766142246207812681754),(1551,14020606458894264172636),(1552,13135162767551300698208),(1553,98964167385140),(1554,117659824758836),(1555,7822284278442500808763),(1556,106663500767381),(1557,1116992771199557683),(1558,8855301946572114747451),(1559,127558852468911),(1560,105565196886077),(1561,846777347407683748),(1563,13577366650333441122352),(1564,58035080732372571490238514),(1565,633897843965326324048529457343),(1566,8486367065097252626491),(1567,123159664394313),(1568,11364230282884576247910),(1569,8322293847),(1570,69520318997312980755759164),(1571,1080932638166319160),(1572,111225344855154132972478505),(1574,14020088508102268690485),(1575,594278925418252455384330158133),(1576,4300321500556314460882555837685810),(1578,11843273601821239074857),(1579,1015907),(1580,109957001945160),(1581,93700237423233158239027272),(1582,33249260510069988042137641),(1583,1612347497383510054),(1584,100059383767081),(1585,13208364211565834461225),(1586,633897843965326324048529186967),(1587,9150449850652828827709),(1588,1612398075589779559),(1589,1153054010657857726),(1590,1914091971220922406),(1592,117661167435830),(1593,8322490453),(1594,1441187619047669777),(1595,8120967185),(1596,126457259958374),(1597,123157382692915),(1598,199567937781810),(1599,1860040527677186101),(1600,131955623403632),(1601,68177841561653),(1602,126458199482470),(1603,101167217803325),(1604,1711436585126019125),(1605,1914091971288031279),(1606,9445818455309170507958),(1607,31133455732202860324511785),(1608,569517102982186729793553137762),(1609,1153052361390301359),(1610,126450683093079),(1611,14363033724),(1612,14020606465491333939308),(1613,113262651236476),(1614,8855301945472603103291),(1615,93699646704012957848100914),(1616,93700237387198862721892411),(1617,767595366990482119991082410043),(1618,93700606493222621251174512),(1620,4612194981814492168239),(1621,1117005970239119480),(1622,309519166034519317556721311785),(1623,13245027988091489796118),(1624,107214598815895),(1625,107215202992279),(1626,69520835587228885581217943),(1627,7158165462447820128407),(1628,1855551773201891388),(1630,131953475821620),(1631,64684615709847264802226262),(1633,9445818460807668277424),(1634,136904768413877),(1635,72543371407105303624974392),(1636,105556941922357),(1638,16712007905),(1639,1153058409375260853),(1641,11364059139500860203032),(1642,1400679964164538406),(1643,242661032893111665791353634836),(1644,93699647181465995061133371),(1645,1612347497383387183),(1646,970579147049783329211019296774),(1647,1441187618913452049),(1649,963869281203159065),(1650,4612172461068717097010),(1651,1896069324696117301),(1652,115153763279410692893253657),(1653,58035154713017945366036583),(1654,569517103424944621853267034176),(1655,14228717692),(1658,37783101322572609461379145),(1659,9187559539075186098344),(1660,13135090685765053456480),(1661,14228717665),(1662,968387181864665239),(1664,633894821650777284176990716096),(1665,11437846116895210569831),(1666,136904298799273),(1667,13355938164705535516714),(1668,9445746397715132637344),(1669,127008492937423),(1670,14056927950303568338985),(1671,136904701305001),(1672,14228717626),(1673,16711688361),(1674,140754200109225),(1675,105565197238329),(1676,126458871218278),(1677,126457259802721),(1678,4665484107630073690468785559437362),(1679,563012080190791721),(1680,16712081577),(1681,16643981421),(1682,126455917625405),(1684,109957673050136),(1685,963870382325415961),(1686,1008916274136932377),(1687,105559626539072),(1688,109958277029913),(1689,126458200129638),(1690,117661166739528),(1691,900819987542229017),(1692,14362091593),(1693,117659019255848),(1694,1896084170183860260),(1695,131956429471856),(1696,445709193196588789892668358706),(1698,72846340749793457857699976),(1699,109959485268065),(1700,13208724541320620466246),(1701,1040442578087477443),(1702,131953475846205),(1703,1697910941091848245),(1704,544971292999589929),(1705,14020480327866986954817),(1706,1117009269243183173),(1707,100062672199743),(1708,309519165960660268824035516457),(1710,864783495552565305),(1711,13577744952702005682217),(1712,1116958682648092727),(1713,4056897906366635295134974774616123),(1714,1071984270166909123),(1715,8458074322074875739739718055673860),(1716,1896136403697107047),(1717,12027664488512367419461),(1719,127244054709397895025958953),(1721,1080925489730412631),(1725,1153045214430683344),(1726,14020088505352482988091),(1727,109959484973125),(1728,893018),(1729,6510297175),(1730,16711688375),(1731,11437990237581783859287),(1732,9445602263833748308137),(1733,109957673074713),(1735,14056927950304709255216),(1736,9445746397715199688862),(1737,14295867540),(1738,8120770618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475975,get4 s2475975 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475975 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x259c0678a350fcd 0x33e08a80fb0b72 0x13f45a240fb97da 0x57622b83eb095e) (w 0xbac40283b71001 0x2b020e6c81505ce 0x30720bbc1770816 0x51c0a083fd14e6)) (q (w 0xcb419389790a16 0x2ba434a86a1064a 0x5dc5a3860913e2 0x202c2a483eb039a) (w 0x1c3c238847f12da 0x204c406878f0ea2 0x9540358a71100e 0x1f945538cbd0b06))) (q (q (w 0x5de2d68ccd09ce 0x3cc5b182910255 0x16b42c18ccd09ee 0xfac5df880a83cb) (w 0x7942788d410ac6 0x20340398077199a 0x151440a8801168e 0x16b42d485491022)) (q (w 0x94e0af8ae480ef 0x21a1afc4191011 0x49c18983170586 0x1f241328800810f) (w 0x82c17d431398c2 0x21744388bc51012 0x84446942fb90ea 0x68c28d86568817)))) (q (q (q (w 0xa5c462822501c6 0x195437a863b0e72 0x27c40b181610cc2 0x26844b786530c12) (w 0xc0c378416384ae 0xba4005896d07a2 0x49c00541a385ce 0x12fe2538d308833)) (q (w 0x2062268cbd1158a 0x2dfc448417782ee 0x215227ec8971126 0x24b456245039a3e) (w 0x13f45e883eb09a2 0x2dfc44244d180d6 0x1344285c88b110e 0x266c538825502ee))) (q (q (w 0x16b42d4847f0b06 0x232464f44d180d6 0x315c253872d0c76 0x2f4427e83eb158a) (w 0xb3c203806b1336 0x237c3e4451f89a2 0x147c4068aa707d6 0x8dc18984d1059e)) (q (w 0x20640e6800a8a3f 0x11fc65e81111a16 0x1ac405899b1252 0x29c44cd8300839b) (w 0x266c28583018b5a 0x147c4c781cd00d6 0x73611b85ad09a2 0xff2268c8df0f8d))))) (q (q (q (q (w 0xb3c2d48471183a 0x199c0a18a7309a2 0xc94193832d0972 0x2ba43f786a10c1a) (w 0xfac46a89f10c16 0x8dc03583010fe2 0x1c2c2d68a710fda 0x141c3f9874d0f16)) (q (w 0x1fe4253899b0ff6 0x1f9412a8ccd09ce 0x734666858309ce 0x50c57f41cd8b5a) (w 0x2c1c0508a950e3a 0x1bd43a388b90d4a 0x1c2c00787ff1416 0x129c3f9874d0f16))) (q (q (w 0x1f9415087c70a0e 0x56c3f8430180d6 0x1f9c48787eb0602 0x95416087fb0fda) (w 0x160c4cd8a7109ce 0x20c20adc5ad199a 0xc06415882d16fe 0x266c0ad806b1002)) (q (w 0x16b40e6858304aa 0x1bec167874089a3 0x7b46188a0b0b52 0x16b440a881902ee) (w 0x1ac33e817780d6 0x2dfc42d451f894e 0x2f4428f880510ae 0x9544cd815b00d6)))) (q (q (q (w 0x16b4268890f0b06 0x140c455451f839a 0x243c28f8813115e 0x7340ad899b09a2) (w 0x2f440bb415b8b5a 0x266c4028d170fca 0x82c5a3890f1a1e 0x56e2d6806b02b6)) (q (w 0x5de40286cb17f1 0x12841af84690255 0x103c1e885290932 0xb5c17682451382) (w 0x204c40c850f12da 0x1b4c2138528839b 0x256c3bb81cd05d6 0x143c14487c902ee))) (q (q (w 0x204c40c8583121e 0x16b4035820b1022 0x7365a3857502b6 0x36441e883cd09ed) (w 0x25b416b82ed0016 0x202c2138806848b 0x109c3bb435f8f92 0xf36487806b14ea)) (q (w 0x214c3fb84810cf9 0x275403583cd1152 0x19f43f943cd921e 0xf32234c84f1b02) (w 0x143c29443cd87d6 0x134644188851116 0x27541af83cd08d1 0x1ac487828909a2)))))) (q (q (q (q (q (w 0x1fec00688a486bf 0x231c3f5400d90ae 0x1bbc25c89ff1826 0x1fda1e6c9f10d42) (w 0xf3445188a916fe 0x13f43f9400d801a 0x3600683eb079b 0x340bbc1771031)) (q (w 0xd7c2758bd1001b 0xbac2d4847f09a2 0x243c12a8289048a 0x1ac4ea8ccd0b06) (w 0x9160e6815b0b5a 0x365e889d50019 0x200440a83eb1a81 0xd121afc811101a))) (q (q (w 0x2334053800f05ba 0x1fe415588df0a5a 0x1fdc3e387e70ff6 0x12e45e681491826) (w 0x187c35c86b1003e 0x18243038ae90d42 0x2f444ea83eb13e2 0x954035835f079a)) (q (w 0x333427585ad0b06 0x2d84418400f9a0a 0xcf46928d4d115e 0x10341118901015e) (w 0x16a432282cf081e 0x142c25c847f0d52 0xcf45b043458292 0x16a405782cf081a)))) (q (q (q (w 0x1fe43f8847f081e 0xd7e3fb87e70ff6 0x202c6a08bbf0ac5 0xd144088801102a) (w 0x27545e8800f06be 0x9140e6815b00d6 0x13ac2d6858304aa 0xa4a1a2cd05199a)) (q (w 0xd7e2d68583048a 0xf362d483951875 0x21243e784271099 0x1bd446387e288d3) (w 0x13f6168860911be 0x1c9c55581631115 0x160c12a84fd0f4e 0xb4415084a50b5a))) (q (q (w 0x1954324809282c7 0x1c9c304865315ca 0xd041a1833f0f4e 0x16b42c1825502c6) (w 0x237c3e84093894a 0x954168809310be 0x129423485ad0b06 0x24e0358bcf18e2)) (q (w 0x2840a1871d0119 0x1bd43a387b50d4a 0xfc41508515118e 0x217c3d387671116) (w 0x21fc44387d5109a 0x11fc04989a711e6 0x1ac1af84ed079a 0x9546668245039a))))) (q (q (q (q (w 0x12941a285ad0b06 0xf3423f8ce2811b 0x201c12285ad0f92 0x2a444054093868a) (w 0x1f94647833d0686 0x201c402809309da 0x914035808d1002 0x2362528345199a)) (q (w 0x201c3e48bc30fc9 0x270c3e340939002 0x21b2050c343084e 0x18ec05087ed0e5a) (w 0x15c430389f10d62 0xc8c47840a1894a 0x28605087f11116 0x294c07d88d518a1))) (q (q (w 0x209441188311056 0x1b4c04980a1103e 0x23414884f70346 0x7340ad806b094a) (w 0x160c12a8ccd048a 0x2b12046c3450b5a 0x12044ea88830ae2 0x1fdc0d188a90da6)) (q (w 0x16b42c1829109ee 0x9144148811199a 0x24e0ad808d068a 0xd1443284270fb5) (w 0x1fda0b1c15b011a 0x10844ea84ed0cfa 0x4441ca88a903ca 0x220c23f89290b52)))) (q (q (q (w 0x2044049885302c6 0x1ac6668345011a 0x236122815b0b5a 0x7b43f3840b0f8d) (w 0x192c2eb8ca505e6 0x24e15286f50df6 0x22941f584a504a5 0x2524449882d0ff6)) (q (w 0x25ba049cb110126 0x21340af83eb094a 0x1fac4278853103a 0xfac5fd40938126) (w 0x213c40e884d10aa 0xb445e5415b8fd6 0x24c61e8c2d02b6 0x4446c8409380d6))) (q (q (w 0x16a4206840f06de 0x19320adc5ad08fe 0x340c0af88af18da 0x22a43ff88b31062) (w 0x68e1f588de82c7 0x7363f987c70fe2 0x56c12a809302c5 0x160c147895b09ca)) (q (w 0x2345918965199a 0x364011415b8b5a 0xa641f883f3007a 0x1e9c3b387d50e3a) (w 0x18544a1887f10be 0x1924326857112ba 0x8440af866904a6 0xa9416884a50982))))))) (q (q (q (q (q (q (w 0x34741688c91039a 0x1ac10884c1094a 0x84425f88de8047 0x1984379416385a2) (w 0x24b43e387df0ca6 0x221a0b1c21102c6 0x1fca0e6c7f1076e 0x58c1f58893076e)) (q (w 0x266c03580e7039a 0xa3c12a80231a66 0x25940ad8b230b06 0x21b2073c5ad011a) (w 0x222c073815b17aa 0x234591846901ce 0x56c1cb40e782b6 0x259407388230f96))) (q (q (w 0x32d2073c5ad011a 0xf34646840f1336 0x39c23f85a9081a 0x234591896502b6) (w 0x157c349408d8b5a 0x39e23f85450a86 0x10341dd854b03c9 0x23466680e708fe)) (q (w 0x3194005415b8b5a 0x56c2a485471252 0x23466680e708fe 0xc043f3415b8b5a) (w 0x35bc4bb87f682c7 0x23f42c986f50d5e 0x23fc43e42458556 0x304c45487ff0fc6)))) (q (q (q (w 0x2efc03b8163048a 0x11446c88b231b0a 0x1ac19e836f0932 0x77c4ea8bd1081a) (w 0x11fc295854b0016 0x234073858304aa 0x341466684e50b5a 0x11fc0ad8b4d02b6)) (q (w 0x34105817680ef 0x31743ff400d89a2 0x24c42d88311152 0x9544ea800d12ca) (w 0x256c5388d0500d6 0x23429585ad0b06 0x142c3f8400d80ee 0x9545a3800f1016))) (q (q (w 0x160c4ad8a711b0a 0x345918a2b00d6 0x1f22006c0770b5a 0x49c149400f884e) (w 0x139c5b1800b17c6 0x14f42a48547099e 0x333404685a1001a 0x792049c5ad0b06)) (q (w 0x13dc2a58291076a 0x333404685a1001a 0x39e04985ad0b06 0xbec08a865b18b1) (w 0x7142fe8cef11f2 0x2f8c0bd8139026e 0x49c36c82c709a2 0x158400584990942))))) (q (q (q (q (w 0x150c276855b0abe 0x24c4ea80e70a8a 0x16b42d08ccd00d6 0x3403b808d0a56) (w 0x316c1978cd88127 0x1bd4352864b096e 0x39e67682a50b26 0x39c06780231a65)) (q (w 0x11440358c91022a 0x157c4b689d50932 0x23429584f70a8a 0x2594591800d00ee) (w 0x160c1478255199a 0x327a011c0930b5a 0x66428088551aae 0xc94201822b038a))) (q (q (w 0x1aec25c84b7027a 0x1bd437b86a50c96 0xa9423440cf84aa 0x33e10880cf0b26) (w 0x20744168cad0fcd 0x12641cc83fc81cf 0x39a09bc05d0bfa 0x1dc5eb40cf819e)) (q (w 0x80c0284139801a 0x3cc09b805b019e 0x116c6b1889280a3 0x33e5198bd10d2e) (w 0x1ac0dc841d0399 0x212446a884e81e7 0x1ac10880f310aa 0x1ac51980cf01ce)))) (q (q (q (w 0x2e7c42a40cf97a2 0x14425388ab0ff2 0x2f442928139019e 0x151c035820712da) (w 0xa3c011899b0a92 0x2c8c4b2858304aa 0x14ac03b800d0126 0x3372006c5ad011a)) (q (w 0x34245b140238a6a 0x25c2028c47f081a 0xcec201407788b6 0x3062046cb5b1962) (w 0x1f7a049cb250f62 0x235c46840cf885e 0x134057892881cf 0x11e423d85d081e7))) (q (q (w 0x56e239884e8273 0x15640d781cf0bb9 0xa2415841638a9e 0x95444984d908ae) (w 0x5de006889d0436 0x1de20bdc9370071 0x298c4594199865e 0x1bb43ed41b99152)) (q (w 0xa7c604885303da 0x175c27887f713a2 0x139444780390df6 0x48415c89b2838b) (w 0x7b43d0811d14b2 0x1dcc399885304be 0x7144148c090fee 0x25e4365813d028e)))))) (q (q (q (q (q (w 0x1a942ec85d7147a 0xe437a86f70df6 0x1fdc006888f0ed2 0x6e4278852d0a62) (w 0x2e4a08ecbd109ca 0x1e840f68189077e 0xcf4604885504be 0xc94415815f098e)) (q (w 0x343c289d512e2 0x1bdc2ec86af0c46 0x1bd435289ff1026 0x13c43fc88910072) (w 0x1f720e2c4e51146 0x1fe442a81ed0dda 0x36144e8829f09e2 0x27fc09e8813038a))) (q (q (w 0x1bec35285d70972 0x22443b480390dea 0x47445187f9001a 0x13940dc89d509e2) (w 0x2a8c06a411d97a2 0x1bb417a8183059e 0x8cc117809b053e 0x175c1418979027a)) (q (w 0x1bec40a86a50c06 0x2a7409182770dea 0x2f446c288570b16 0x13c43fd88ab0fbe) (w 0x22740dc889308ae 0x71608e84e5001a 0xefc2e78477091d 0xc741a483710cf6)))) (q (q (q (w 0x108c4b98325067a 0x1a943578491096e 0x162c09186f50df2 0x1eec3bd836110ae) (w 0x73644e84570fbe 0x1ac4788c091029 0x714416815f039a 0x14e429b800d1126)) (q (w 0x22ac3fd88a5007e 0x27540dc8bd1023a 0x205208ec4e509e2 0x11aa0bbc1770506) (w 0x1d6c09e89d117b2 0x22720e2c0ab07fa 0x73e00681cd8872 0x77e08e87df10d2))) (q (q (w 0x796432852d10cd 0x80e00684390ed1 0x1f72103c1e50fb6 0x79410182070a5a) (w 0x34320efc11d03be 0x1f44103c039078e 0xb6453d42458fae 0x51c14f8a5913a2)) (q (w 0x2ddc3768689027a 0x17642eb89790f42 0x1bd437b86fb0d4a 0x1d84430871f0072) (w 0x7b412282770872 0x94e21c87ce848b 0x1f5a122c2451092 0x914544425f8872))))) (q (q (q (q (w 0x10e43e342b997a2 0xae417dc7ed058f 0xc061b387a08573 0x25c44d786f70bb2) (w 0xc0425b4323894e 0x1bd437b86a50bb2 0x25242e04301894e 0x139c3fa83230602)) (q (w 0xae4450886310a2 0x2f4408e84e70a62 0x734434430183be 0x363c18c41cd8fbe) (w 0x2b5c40c432385ee 0x7b4191832f90da 0x216c2cb88048647 0x115c42d43238646))) (q (q (w 0x2b5c4064341909e 0xd0419782f708ae 0x203a17bc2fb0646 0x22843fa88511a3e) (w 0x4740e6830105ee 0x7360ef8bd109ce 0x224442a82071135 0x22ac45788670ff2)) (q (w 0x2f44273811d039a 0x2dfa0e6c00d03be 0x3024407820784e2 0x1ac0e7800d0872) (w 0x52460487c8839f 0x1f643eb84570f1a 0x73400681cf0fbe 0x174c6048806839f)))) (q (q (q (w 0x218c01c86f50d4a 0x4740e7886910c2 0x73625381cd001a 0x7343f682c70fe9) (w 0x77c273811d001a 0x3454388a0839b 0x4740e681cf90da 0x10e4006889a839b)) (q (w 0x4740e687dd10ce 0x2de05b8106823b 0x214a083c1e510d1 0x73642b88550a5a) (w 0x13620efc11d0b09 0x796416885704c2 0x792010c28d0041 0x47400687df0bd6))) (q (q (w 0x1e440bb858483cb 0x79608e88b303ca 0x1e12163c6db1185 0x223a17dc9ab189a) (w 0x1da43c284570a5a 0x2e2461e89348603 0x1b2c68c826d00d6 0x794447800d0ed2)) (q (w 0x41a191c7db039a 0x7941478a2f0406 0x79429687db0646 0x175c379883e820f) (w 0xe441481e50df6 0x34436581df0506 0xc043ed81070fee 0x14b4447800d0ed2)))))))) (q (q (q (q (q (q (q (w 0x41e45181cd03ca 0x355a0efc11d0bd5 0x34449a87f91712 0x10e4433889104da) (w 0x341808769039a 0x14b43ee81df00d6 0x331462240d183ca 0x280c06886cb129a)) (q (w 0x77c21c8867023a 0x14b43ee800d0ed2 0x17ac08340d183ca 0x3460dc811d01a2) (w 0x474295896b17c9 0x100a083c00d01a2 0x2b2c2008185830a 0x34408e852b1aca))) (q (q (w 0x7b4072823a8373 0x1f2c3e389750422 0x1f3c38387490fa2 0x2282072c7d90f0e) (w 0x192c3318a5b16ee 0x7b416882110476 0x73469b8826839b 0x1fb421c87f4839b)) (q (w 0x142412241cd839a 0x73442d88510fd6 0x30a40b4829301ca 0x95405782470372) (w 0x794083852f0a62 0x135c0ab8acb001a 0x4742958d6500d6 0x166420740e581a2)))) (q (q (q (w 0x39608e857f01ca 0x34424a82b91841 0x340f281070a62 0x302a0b4c28f01ca) (w 0x5a435382b90dee 0x3441478bd1092a 0x114c0f281070a62 0xfa20b4c00d01ca)) (q (w 0x114c35386f70b16 0xbdc1a980e88373 0x79408e803f19f2 0x2f440dc810701a2) (w 0x3a600680e502d2 0x14ac07482c71449 0x161400680e501a2 0x39608e85eb023a))) (q (q (w 0x3a60728c3f1a72 0x3940748d3510c5 0x41e62188a081d3 0x334a0b4c5f51741) (w 0x18fc2eb8cf91502 0x132c37a86fb0d4a 0x5d401a82a5128e 0xe0c4cc806b069a)) (q (w 0x79417884d509ae 0x3a4295811d020e 0x90c380403581a2 0xbac176800b16da) (w 0x3a4068811d006a 0x2a0452d87ca806b 0x1bec32585d71b0e 0x1ac60a82a50dea))))) (q (q (q (q (w 0x1f2a0dcc1ed05e2 0x6e408341cd8846 0x115c6c141b983ca 0x209c5af806a83bf) (w 0xd43ab81e503da 0x80e0838bd105e2 0x1d5c10181df0371 0xd601a82f1020e)) (q (w 0x1f1a0aec20902b9 0xd601a87f50846 0x34ba0dcc5af14e1 0x3a40688a710b5e) (w 0x1bdc2f641df806a 0x6e442842038d4e 0x3a4068803503be 0xbec25383ec806b))) (q (q (w 0x77e44683eb1136 0x209c0ef894d101d 0x276a0efc71110a2 0x4740ef823b8bea) (w 0x41c07480d103ca 0x1c0407441df806a 0x11cc0ae424381a2 0x1f743eb87c90a12)) (q (w 0xa3c0f281df0846 0x73408380350486 0x3a4068811d0476 0x1aa01ac1df006a) (w 0x202c15a853b05a2 0x2204091887f08ae 0x21343ea894d04c2 0x576072803501d2)))) (q (q (q (w 0x5743f88d5900d5 0x7944428509109a 0xd4440887f08ae 0x331437f415d81ca) (w 0x21340ae88230476 0x3440f2811d0372 0xd4072888101d2 0x3407280351116)) (q (w 0x34658286ac806b 0x432072cc4f1131 0x232074c3d708ce 0x23620684110226) (w 0x2b20aec6c904c5 0x34f437a40ad93fa 0x272444341cd8072 0x77e3ef8857105a))) (q (q (w 0x27c20f2c3a90015 0xcca121c4ab042e 0x246c2ac42458cea 0x24340898010848f) (w 0xa9450742639186 0xbde2288a108573 0x163a09fc19f027d 0x138c3ca4301959a)) (q (w 0x74631681d08647 0xc4c3f3825b0f8d 0x57c66a43138436 0x4543c4432f91a2) (w 0x17f424f4345926e 0x6c41e881fd060a 0xc162d885a91736 0xd363bf873f117d)))))) (q (q (q (q (q (w 0xf442b288e307c1 0x35ec20683fd0222 0x11fc36989290e4a 0x15746bd435f8b62) (w 0x1f3a1afc5b106be 0x2f4a137c27504de 0x11dc2254367864a 0xb242f3838501ae)) (q (w 0x6bc0b181ef0c66 0x4f414f8bbc81af 0x1a8437784b90b1a 0x1742fe895682c7) (w 0x25cc1d6834886df 0x10020accad902b2 0x10a43c3434980da 0xe5621e87868707))) (q (q (w 0xe0c3d343978f3e 0x1ebc21c8786875b 0xede13e8786876b 0x1efc13985d50f39) (w 0x15ec4898aa08777 0xf8663b87ae879b 0x27121f4c1151421 0x17a42bd86df126e)) (q (w 0x11c030804300be 0xfb63e1804500c6 0x1e1c06a80af1219 0x1e7c2bd86e70c0a) (w 0x26c1c187a7072a 0xedc03d807d07da 0x20428385548707 0x17a42a6803500fe)))) (q (q (q (w 0x11c030804300be 0x6221cac04500c6 0xa7c4e887930472 0x9dc06a8cdf18ea) (w 0x1fc03d807d0f36 0x175c36386230c06 0x27ac3dd83950d9a 0xed4272879e8473)) (q (w 0x8e41468b230b0a 0xe0c3df809b0f0e 0x27ac1ca87ba8473 0x1e6c66f86650bb2) (w 0x8d412a828d053e 0xe0c3df82390466 0x9ac0698cde8473 0x2bb436340d3856a))) (q (q (w 0x2043dd80350aaa 0x10c02f85e900fe 0x114031804700c2 0x143c069879b0d92) (w 0x184021805f0bd2 0x1e3c0228063008e 0x1e3c1dd87c30472 0x12342a940d38472)) (q (w 0x137c3dd80350a0e 0x4f403f8081131a 0x17c2f484a701a6 0x18c02380610086) (w 0x25e43e14239808a 0x17a4550862112ba 0x11c030804300be 0x4f411c804500c6))))) (q (q (q (q (w 0xedc1e6423981a6 0x8e43df80d3027a 0x8e62dc8a7881a7 0x337c33186231799) (w 0x60410d826b056a 0x26c06a87868707 0xa0c4838233015e 0x4f40ab815f0f26)) (q (w 0x1ec03e8aa10312 0x11c0698a0700fe 0x18402280630086 0x188c301878f00be) (w 0x1e5a1c1c3830cc6 0xe0c1caccdf054a 0xe0c13b87868707 0xe0c34e879a8707))) (q (q (w 0xeee2138786876b 0x2bc1dd890b0f4d 0x187c47d88c90482 0x1fc03d879f0312) (w 0x57c3c7820904b2 0x34c5038bed0f26 0x1140318043008e 0xed458d805f00c2)) (q (w 0x337a12cc3830f36 0x5ec3624383856a 0x1fc04085150ab2 0x9643dd87af0f56) (w 0x1e5a0bdc7c3001a 0x9660bd87bf15aa 0x1e4c3e283950f35 0x1ec0c4815702be)))) (q (q (q (w 0x11c0698a0700fe 0x18402280630086 0x175c372894300be 0xedc12c878f0dd2) (w 0x15ea069c17b0f7e 0x5ec3df80d3076e 0x54e13f815281a7 0x155a069c0d30f85)) (q (w 0x25642a0417b961a 0x9d421a878f0f46 0xe5c3c380d30f16 0x1e6c13d878684b3) (w 0xf9c16b425984b2 0xf821cac5b505ca 0x3e4118425984b2 0x35404d84010466))) (q (q (w 0x2bc63a86630c06 0xb3c17089230f36 0x2d3c005817f02d6 0x1e8c3cf87a70752) (w 0x10d421e84290f5e 0x1ec03e87870876 0x34c3c5828104b2 0x15ec28a824680f7)) (q (w 0x1f612c807f0102 0x160b5800517d5 0x9341258067018e 0xb941d680d30f16) (w 0x1e2c1428c770f5e 0x9642bd408181a6 0x175c1c187c281f3 0x1e3c12c80f90dd2))))))) (q (q (q (q (q (q (w 0x1ee040879b00f6 0x64409e821f11ed 0x25741a2878f0516 0x34c3c581ff0dbe) (w 0x1f43dd84ef01f2 0x1e5c069878b0f86 0x1fc52d879680fb 0x254403d879304b2)) (q (w 0x1f43cd87c304b2 0x304025849e80fb 0x7fc2a1800b024e 0x7d44b680170ad6) (w 0xeb2025c4ef07b2 0x1e2c03e87b3172a 0x18943d9408181a6 0x9640bd407d80fa))) (q (q (w 0x1f43dd80810a56 0x1462da805080fb 0x2a03ec07d072d 0x292424c408187a2) (w 0x14b458740f987a2 0x1ebc58587c282f7 0x2bc1f587a71252 0x84412086530f56)) (q (w 0x1ec3c982590f2e 0x129c49b807d02ae 0x18403180430bd2 0x2324022804700be) (w 0x9642bd86df0dba 0x34c689878a8087 0x1efa022c0430f7e 0x17b2023c043001a)))) (q (q (q (w 0x14543d589cd0a4e 0x13b43e1879f0f76 0x11c3d78585145e 0x1efc069878b00fe) (w 0xc043d140478086 0x24dc11289a90136 0xe0c33186610c7e 0x954022879b056a)) (q (w 0xa243c982090f0e 0x1efc023828f0f1e 0x1f0c069878b0086 0xe741d8856c8087) (w 0x11e534880e808b 0x76202fc0e5101d 0x84c2b7406189c2 0x1ee214874880c7))) (q (q (w 0x1d3401582710e91 0x1dbc21187488057 0x11cc006876e80fb 0x1fc347840880ff) (w 0xb4018807b0efe 0x1ee3b583eb005e 0x1dbc3bd8a170071 0x342d5876b0f06)) (q (w 0x254a03fc02f0062 0x1d22069c02f0062 0x3963ae877f04f6 0x254a0ecc43d0e91) (w 0x1dfc017803101ca 0x1e426340e580fe 0x1dbc21d874880f3 0x7d42da80e483eb))))) (q (q (q (q (w 0x1dba03fc07f0efe 0xd5421d840d08fa 0x19c063800b018a 0x1ec3b3824d02fe) (w 0x9ec3ae40e58502 0x1d845a78ba912a6 0xc421d843d0ede 0x39403d8767005e)) (q (w 0x1d4413a80d280f7 0x254a03dc74900f6 0x1d2403d874d04fa 0x34a018c02f0062) (w 0xc43aa874904d2 0x1ee2438c6a8063 0x792018c0310efd 0x34e03d86d30a8a))) (q (q (w 0x994120821100d5 0x1d24323802f005a 0x25943aa402d8062 0x1acc03f874d005a) (w 0x281401887511762 0xb6018807f0ea2 0xbe018807f0b05 0xbc12a82890999)) (q (w 0x2ec435986470062 0x189c016802b005a 0xae2528bb10d66 0x1d2400684390edd) (w 0xb41de8760805b 0x1f2016c02b0ee6 0xb60168767001a 0x1dfa017c47f1185)))) (q (q (q (w 0xc63b3802d0852 0x1dfc01781d90ec1 0x7d40158773005a 0x1d24018802d0efe) (w 0xb657b87788057 0x1282018c47d1a15 0x25e442a407d9536 0x3965e3824a80ff)) (q (w 0xce20eccc2b1089 0x32c12541e58bfa 0x138458b40cb849e 0x87e2a286d283eb) (w 0x21f462b8d7f0975 0x56c426423192f2 0x10c460415b90a2 0x93e02185da848f))) (q (q (w 0x177a12cc043119d 0x10c2f143018086 0xe5e02185cc8707 0x196015804300c9) (w 0xeb6021802b0bcd 0xec601580430ba1 0xed601580431179 0x171a1dbc02b0b7d)) (q (w 0x10c53f43bb8056 0xac2e143cd8056 0xe015800287c3 0x29621f6c02b0b95) (w 0x10c23244098056 0xd1e02183468817 0x107601580431601 0x2692210c02b0d79)))))) (q (q (q (q (q (w 0x27a232c02b0086 0x81204fc0430056 0x10c53942058056 0xac5dd44698056) (w 0x10c5dc44818086 0xafe02182be890f 0x2ea246c02b151d 0x148a05dc02b0086)) (q (w 0xac2e4448f8086 0x12ae0218ba48933 0x359a019c0430065 0x2c8225fc0430056) (w 0x2f72265c02b0086 0x2dc2266c0430056 0x2d5a267c0430056 0x122268c02b0086))) (q (q (w 0x8a024c02b0086 0x4e2011c02b0086 0xd3209cc02b0086 0x10c06b434d8086) (w 0xac03140438056 0xc0404e83ba8057 0x2761db824e80c7 0x226206bc2b30dad)) (q (w 0x244444144fd894a 0x1f5421c885e8a07 0x108422c83008a17 0x2252287c44f0896) (w 0x147e44f888908e6 0x16a2291c1d913e1 0xfba292c5b305ca 0x4542c543ef8a6a)))) (q (q (q (w 0x204c12e882a8a4f 0x3ac2054529915a 0x4e22a7c1b30817 0xbac0da45538776) (w 0x15562fc8300836b 0x221a2abca771015 0x53c5ff455d9ae6 0x15e02d80568ac3)) (q (w 0x232073c0e717c1 0x34a2046c39f1592 0x42412645638846 0x15be5a9810b0acb) (w 0x217c431865f1091 0x1f622b8c81f0fa2 0x133a2b9c7d708e6 0x36406d819d0336))) (q (q (w 0x4ae0958aa8899f 0x5961d8861d02c9 0x22322c4c9811125 0x1f5c217858f801a) (w 0x3412f888c8b2f 0x19212fc94d10c2 0x102431788e10756 0xb640a181a11486)) (q (w 0x20c47482091672 0xd44128053094e 0x79c0f58b891122 0x10e452682f910c2) (w 0xbc415a826d0246 0x1f5c44985150e56 0x1bdc35d86f50c7e 0x1bec2eb86f90922))))) (q (q (q (q (w 0x14e12f880d0b12 0x213c14884391739 0x225c2c787d700a6 0x34546c540538b56) (w 0x163c02987d700cb 0x1bd417d889280a7 0x213c56d863f0b56 0x196441282550522)) (q (w 0x231c42741a19a1e 0x2cdc35385af0dee 0x16ac44941e78a2a 0x26c0d0888f03ce) (w 0xff42008897064a 0x163c245805308a2 0x2e7421c858e80a7 0x194029880d051e))) (q (q (w 0x21c2029c7d70b1e 0x2ce2029c0530b2e 0x1fcc3eb806598aa 0x225c006888d00a6) (w 0x68603589eb111e 0x213c0d089651049 0x28f20d0c69d0b56 0x22440f3c72d123a)) (q (w 0x1f5c13888971076 0x68440680530fe6 0x1a9c37b8c888343 0x145402987f30ba6) (w 0x97e0d088911126 0x97e12f8c091019 0x1b1449b831f1655 0x129c12f884f13d2)))) (q (q (q (w 0x14c3f98891006a 0x224c28a800d111a 0x33a42c640538342 0x14e02988968343) (w 0x138429e8061174d 0x1544024838a84bf 0x14b43c08d07152e 0xe2c00186728093)) (q (w 0xeae0a48924863f 0x102618084210ca5 0x21fa1a8c351079d 0xf3e44588870072) (w 0xeaa248c7031139 0x10a43ee43ab84e6 0xc9458f8703110a 0x273c3f6455187fa))) (q (q (w 0x11426a4589971a 0xd72022c1ff09c6 0x271c11c835705fe 0xba400584df132e) (w 0x15ca11ccba305ce 0x22042758863084e 0x1fd44a6898a85d3 0x14b437a8b9f0d5e)) (q (w 0x13041528a3b0a12 0x2274440815b1136 0xd436142ff85d2 0x139c44e87f503da) (w 0x1bbc17d435789be 0x203c63d8d3f13e2 0x226427e82ff05d2 0x220402983eb06ae))))))))) (q (q (q (q (q (q (q (q (w 0xba60ad806b054a 0x1fc428a811d173d 0x35f208ec06b09e2 0xd428a82ff95ce) (w 0x157408e885f078e 0x1ac029845708e6 0x142a08ec15b05d2 0x14c239811d09d6)) (q (w 0x11cc029411d85d2 0xd5e28a855c85d3 0xd5e1ab85151139 0xd7644d82e91109) (w 0x129c307844311cd 0x13561ed8443854a 0x1a9467c82e9197d 0x1bd46878ccf02ee))) (q (q (w 0x16042218a0b07b6 0xd5c08e815b00a6 0x110e1ae803500d6 0x137e3fa82e90fe1) (w 0x13f644c82e91105 0x56c69f81d3008d 0xf6c537869a83a7 0xa9408e81d3199e)) (q (w 0x13f41ae815b00d6 0x13540ad41d38886 0x14c01a806b06ae 0x74c26f877106ba) (w 0x24d43ea41d3823a 0xd14324435785d2 0xd5c440880f1b0e 0x56c168858104aa)))) (q (q (q (w 0xf6c02989e5023a 0x1e03581d3000e 0x2a721abc4510a4d 0x56c6678047022a) (w 0x110e00384df023a 0x14f427e88cb13dd 0xf6c0ad82a509be 0x78c5c1839c89ab)) (q (w 0xe7603582a50dd6 0x135c0ed8a710401 0x13542d4839d09fa 0x110c1ed806b191a) (w 0x56c238800709be 0x1e1ae81d3023a 0x14c21f84a70881 0xd7400385ab006a))) (q (q (w 0x1bdc35d82090e8a 0x11c28482b505f6 0x16ac01a815b1a7e 0x1c68783db06ba) (w 0xadc0d68728823b 0x248408e41ad829a 0x27d40d6411d89ce 0x7340c0835d17de)) (q (w 0xec430c86f50d5e 0xf3c37b85d907de 0x145408e84fd02b6 0x11dc00385ab110e) (w 0x6b6029888108ea 0x295a0e9c1a90595 0x3d40e9814d0262 0x6b41ed89d117fe))))) (q (q (q (q (w 0x1aec1f783b10c32 0x14540e686f70bb2 0x221c23b8475079e 0x1c2d5815b1102) (w 0x13f4252818100a6 0x3220d6c21b023a 0x1a9430c894b03a6 0x163465486f50762)) (q (w 0x58c14f80f513e2 0x12940c089d117fe 0x2a62064c5150436 0x1b8c1938329035e) (w 0xac3418b371296 0x1a9430485d90c32 0x1bd437b83b1075a 0x1454252858d1952))) (q (q (w 0x227406483db190e 0xfac23d84790e5e 0x16ac0ad81ad08e6 0x13f40c08053000e) (w 0x1aa064c28f023a 0x7344434163854a 0x2ac444e41ad9102 0x4f40b181ad08e6)) (q (w 0x1c2d5815b0192 0x32608e84fd00a6 0x5941078347098d 0xfac23d80bb0c12) (w 0x83c4f840bb8d5e 0x131a0d6c31d07c2 0x6b467384fd02ca 0x11dc1d883b50842)))) (q (q (q (w 0xe9c0a180bb1102 0x176459b894b12fa 0x1bbc65486a50d5e 0x231c15a86f50dee) (w 0x32469f80470a2a 0x1c2d5815b094a 0x47427e818100a6 0x3262ae889c8177)) (q (w 0x24dc35b8aeb0b15 0x14244f484a70d8a 0x14c0ad803506ba 0x16ac06480bb09be) (w 0xd44f44007800e 0x13f418980a08177 0x3ec11c8a35046e 0x16bc035820b1636))) (q (q (w 0x286023800708e2 0xd4473843f0881 0xd7408a84a70142 0x1ac10582ab00a6) (w 0x302400340a1808e 0x1a7402340a18142 0x149c37a86a5147a 0xd7451a84df0d32)) (q (w 0x11a07dc0a1000e 0xc6437783e318fe 0x32425380a10d32 0x258407d806b06ba) (w 0x2b42003c0070b5e 0xa4427b4047801a 0x41a050c5830afe 0x1692064c88b001a)))))) (q (q (q (q (q (w 0x2a043f140fb806a 0x12e409e89d1053e 0x1b1c36686a50bae 0x22bc5e880fb1892) (w 0x13c43ff800d1142 0x139445484a51166 0x36140e784eb10b6 0x20646048cea81f7)) (q (w 0x2f84356895d0ba6 0x22cc07d8831115e 0x139445484f10ffe 0x3ee0e784eb17a2) (w 0xfa08eca71039d 0x2e3c082859d02da 0xd4c2d5800d081a 0x4740e780c9020b))) (q (q (w 0x16946628cea8193 0x2f4401a88b31152 0x3ec2bf85af1432 0xa8c024411d8192) (w 0xc7430689f5074a 0x1ab436286bb1916 0x181c555860b15d2 0x19da0adc4a50ca6)) (q (w 0x25dc4fa83a507c2 0xc7a0b6c6ad0d8a 0x26ec3c088eb0262 0x5b44ae86b71402) (w 0x22bc2528743080e 0xfd410488b317a2 0x6b41f5888a835b 0xfd40ad83f107e6)))) (q (q (q (w 0x206441880470412 0x216c08e828f0512 0xd45e885af04aa 0x28642bf85851166) (w 0x3445080530e86 0x22a407d81cf06c2 0x11e3f188af0192 0x32625280d113f1)) (q (w 0x15fa068c1071115 0x3ee2dc815d011a 0x214c3f5821101cd 0x39e42a8857103a) (w 0xff41f5832515d1 0xdf40cd809c820f 0xfd4512411d8702 0x2b3a0d6cb8302bb))) (q (q (w 0x1fd411d828f11b6 0x95437b85d913d2 0x16142c58851006a 0x14540ae8a710b5e) (w 0xfd434c81ad113a 0x27fc5c487f4835f 0x1aa0e7c80f0d4a 0x73c37a85930556)) (q (w 0x227428a815d101e 0x1a6466281cf835a 0x7ac37141d387ea 0x185c1e487a10ab2) (w 0x17641db8687074a 0x85401586a50d5e 0x1bdc19583310426 0x162c4b88b450dea))))) (q (q (q (q (w 0x5741b0872f10a2 0x6b444e84a50a2a 0x2b1451587f48057 0xac01085af101e) (w 0x12941f281d3104e 0x6bc44c80530d32 0x227428a815d07ea 0x2b144134021835a)) (q (w 0x227428a880f039e 0x1a640d684f10fea 0x14c1f28899094a 0xfd40ae802109ca) (w 0x1a64604802a835f 0x139402983e51132 0x6bc1fa815d0042 0x25ec05687c48057))) (q (q (w 0x1da436140ad8506 0x2b4428816303da 0x1fd40d7802b104e 0xfd401084f109ca) (w 0x860d6889d02ba 0xfd467d402b9526 0x26ac59f40ad8042 0x35bc3e3415d8bda)) (q (w 0x2a4c15a842f035f 0x118c0ae86f5019e 0x57668b80530042 0x20143f581490399) (w 0x840ae885710a6 0x734429415d80a6 0x58c2ca41cf90ae 0xa0c1fd813d039e)))) (q (q (q (w 0xfd40568b8902ba 0x3614029802108c6 0x4f40e7415d835a 0xa7c029816313a2) (w 0xd6c401841482c7 0x2eba0edc1b503a7 0x151c2a4800b09a6 0x7ac5658cfa83d7)) (q (w 0xfd40ae84170042 0x80628a858882bb 0x29c41a985ab0165 0x2b601f80ad09ca) (w 0x2ce4248cf510a9 0xd4c206859d0db5 0x2b467d821394e2 0xfd453683f50042))) (q (q (w 0x11dc1c284ae815b 0x5b434083b50a5a 0xcc400183e1074a 0x176464582150656) (w 0x2d144b881330d5e 0x73437a86f7126e 0x118c01c842b0a2a 0x1b3c035421587ca)) (q (w 0x8423186090dea 0x275435a805307ca 0xae01580ad02ba 0x187c57188c91941) (w 0x1faa056c2110c42 0x1f1a11cc7c70eca 0x1f2c3e7894d1ab2 0x57423183f519f6))))))) (q (q (q (q (q (q (w 0x3024010842f00d6 0x852015c5150056 0xac067415d894a 0x860068021035a) (w 0x2132015c1af0fbd 0x33e40587f11a3e 0x6b6005847d1b21 0x6be30482110f95)) (q (w 0x93a045c08b047d 0x50c1db86330052 0x107438e83270296 0x129437d85d7096e) (w 0x2d9c13686a513fe 0xa615a86f50c7e 0x10843af83890601 0x1f3c1048a43168a))) (q (q (w 0x2e24517881d04aa 0xd04010884b0e36 0x10a10ac05310a2 0xc9c50a85350a66) (w 0xf1c23689cd065a 0x176430982151092 0x1bbc19287eb0c7e 0x50c0a486f50dee)) (q (w 0x129428a89710296 0x14c1a081cf0072 0x1c6c006885110ae 0x94c428404390a6) (w 0x2e0c0e7c849001a 0x10e43e542158086 0x49c0d8800a8477 0x25b423784a103fa)))) (q (q (q (w 0x54a0d8c3d91822 0x25a40fc4125824a 0x2e2c2f8810b0252 0xf441eb85bd17be) (w 0x7e613c8d5c82a7 0x94e43d83e515c5 0xdfc30484b509a1 0x111c06d80dd0702)) (q (w 0x1bbc32886130892 0x2ec40e42798dea 0xe437b85d90a2a 0x344138b83105a) (w 0xe0402440bb904a 0x20ac024c781014e 0x2534400814b0286 0x73459b80bb0fce))) (q (q (w 0x2074389882907de 0x1bd4352851506c2 0x184c37b86bb0bb2 0x2e0c41680390dde) (w 0x209400688270042 0x29c40828d2a8177 0x1f2c00688270176 0x41611d881e8177)) (q (w 0x12ba11dc03508d9 0x2ec40f42b586f6 0x20c405dc7cb0872 0xa445178d36856f) (w 0x209a15bc7cb056e 0xade15b82fb801a 0x3441880bb104d 0x6e408282fa8177))))) (q (q (q (q (w 0x3ec28e41058176 0x20b45c18d3685f7 0x30244008149039a 0xadc3f387cb0176) (w 0x209c41281051052 0x59205dc831001a 0x416252897303aa 0x1ee20b2c1130935)) (q (w 0x9ec3eb41d580b2 0xc4e21a87d6856f 0x1f5a18cc053112a 0x14c44a831f8876) (w 0x8842c64329911a 0x9d43eb42218972 0xd060298895101a 0x9f63f9827d0fad))) (q (q (w 0xade02982b71129 0xd22116c22d0801 0x59c3e24347927e 0x213c2a08467068e) (w 0xca418c8871056e 0x9a43eb42b78682 0x14c44a82b7104a 0x9f6029889504fa)) (q (w 0x123215bc42910fd 0xadc3eb4319842e 0xca60298895056f 0xc421a0c43d0fad) (w 0xda1aec1ff0516 0x2e2c57c82e703ee 0x16f41e883d70016 0xd061a08860806f)))) (q (q (q (w 0x282a194c47f0651 0x1f041a4437b822a 0xca446182b686ff 0x97a15bc053112a) (w 0x153a12fc3d90b62 0x149c4bc89bf0722 0x24dc4ae872b1122 0x225413e857b0dbe)) (q (w 0xadc44784a500a6 0x22541a0848b112e 0x14c44a831300a6 0xade1ec8d9084fb) (w 0x2232189c13d0d45 0x14c44a827d063e 0x9f624b85e080a7 0xeea071c0e30449))) (q (q (w 0xd3c005420f841e 0x22e047808a863f 0x23e1c0837d0139 0x8a2194c06b1089) (w 0x1002114c01b003a 0xb6429d40ef81de 0x17dc05e40fd81fa 0x35c0458a4d014a)) (q (w 0x212c4048257136e 0x108c49686088117 0x11b442b40a587d6 0x2e5a05ec84910a2) (w 0x325444142d9822a 0x85610a80468683 0x36c120864b0be5 0x84408d80b505ba)))))) (q (q (q (q (q (w 0x1784027832e8237 0x8440e3853905b6 0x45405e404f80d6 0x30240f08545038f) (w 0x54055817d034e 0x103c1dc8afb0bc2 0x23440f180af059e 0x189c32381890482)) (q (w 0x1ac10884c50d66 0x15c0af818100a6 0x5600682370a3a 0x2574210814100fd) (w 0x1c6c56f8621015a 0xeb41d880fb0c66 0x5401a852d0a6e 0x57c0c0805300d6))) (q (q (w 0x13e02782370a3a 0x201c57d83450cb9 0x8444248c090156 0x1924360405780d6) (w 0x204c055834515f6 0xf402788551812 0x994032811b00ae 0x13e0af805300d6)) (q (w 0x14c4f782d90c91 0x17ac05e405780d6 0x34029803509ee 0xbec3e74065822a) (w 0x60411b805700ca 0xd2027c50b009e 0x8dc428801505f6 0x218c01e82651136)))) (q (q (q (w 0x24cc3244015801a 0x114400a89ef054a 0x1f6403582370a3a 0x11c006804f1102) (w 0x1e0038046802b 0x16ac4c789d500f1 0x13e0af806b0422 0x143462d8a151941)) (q (w 0x1abc32386c71946 0x13c01a84c90d66 0x103402380af067a 0x8dc0358007081e) (w 0x11c40af8181001a 0xd455e4057802a 0xcf4120804f0c9a 0x103c206898f015e))) (q (q (w 0x1c0af806b0422 0x5423880570b5e 0x11b40234007801a 0x220444280530a0e) (w 0x564438035001a 0x202c66487650fa9 0x28d40448047109a 0x217c44087f1002a)) (q (w 0x1c006805300d6 0x95411c87f4802b 0x11c2c182fb09da 0x3411b85ab1432) (w 0x1f7a027c06b00a6 0x17642eb89cf1672 0x1ac6be86f70df6 0x15e023803517a2))))) (q (q (q (q (w 0xd400681c700a5 0x11c22b805680cb 0xa6419f846880af 0x19444fa8a090546) (w 0x1bdc37786af0bb2 0xbfc6be83c30dea 0x142415282d10422 0x11441b383fc80f3)) (q (w 0x226c397889d00f2 0x11c03282a500ae 0xd4006805300d6 0x16bc0504057809e) (w 0x2aa02bc04f00ae 0xa3c03cc51d011a 0xa6203fc5830afe 0x19443c08d07099e))) (q (q (w 0x35f437b86ef0d76 0x16bc42482d1054a 0x11c22b850900fe 0x219c38f886310d2) (w 0x13c01a80570fda 0x341088237002a 0x1e003806b00a6 0x5644c891f0fe9)) (q (w 0x1ac4eb891f0581 0x346c11b80471862 0x341b18325002a 0x13e149806b039e) (w 0x13c02bc5ab0b05 0x2ea027c00d0cfe 0x13c2038283000e 0x13e0068d1900ae)))) (q (q (q (w 0x340278a8d10e5 0x2262027c0470042 0x15e432800d13b2 0x1fe141804f19ed) (w 0x1b1401a82010029 0xc94027800d068a 0x5603580470156 0x19fa046c00d1449)) (q (w 0x56006808d002a 0x2522050c5630a15 0x1f62055c4a5163a 0x1cd460d40ad801a) (w 0x343c6c38649126e 0x226c440889d0a12 0x139c50c800d008e 0x220425281a2817b))) (q (q (w 0x98410885871132 0x3442880ad0176 0x2f605e806b00a6 0x2b42138b8910c5) (w 0x2f600680bd1102 0x1ce43d680cd0961 0x2b4428889d0a2a 0x192414480bb04aa)) (q (w 0xa3c40783450cc2 0x11c690800d00d6 0x252c19281c4819b 0x2ec37a86a5096e) (w 0x227400384a50b1a 0x1964276889917a2 0xa944398585145e 0x214403580470042)))))))) (q (q (q (q (q (w 0x33400680bd080e 0x226c01a8baa817b 0x34b2066c89d00d6 0x3405688811706) (w 0x2e0c4f5804e815b 0x2b605e80ad01f7 0x11a0bec021008d 0x2f43fa8851019a)) (q (w 0x1b1a056c00d015a 0x141c01a89e9014a 0x29603582110a9a 0x142422b82790b21) (w 0x2ea05ec211054a 0x1c043ef8283014a 0x1f743e387d113d6 0x108c20f87350f9e))) (q (q (w 0x29b2052c053015a 0x1d9402940cd801a 0x95414180bb0313 0x1ac42687d50e02) (w 0x69e02380a5015a 0x69e0d389eb0929 0x136411c80691289 0x1d5c05d800d00d6)) (q (w 0x1a602380ad08ae 0x215c05680350165 0x69c023805300d2 0x331449080b393d6) (w 0x71427380b2838b 0x10342cd88ee8167 0x2cc14181730b06 0x2b40d3850b038a)))) (q (q (q (w 0x115422540a5814a 0x27bc3e740b38a1e 0x192c2818d3b0846 0x69e05d80ad00d6) (w 0xc2c0d386f51829 0x14c5c184570d36 0x69e056800d008e 0x28bc2c284eb1451)) (q (w 0xa944a286fb0bae 0x11c22980211096 0x1faa0e2c00d00d6 0x251407341c794d6) (w 0x11c0d3845701f6 0x2b44688649126e 0x1ac05d8211014a 0xa5424340e78eae))) (q (q (w 0x1d1447580a7088a 0xfc41f986150d6e 0x28840e385070d5a 0x21545c18035185a) (w 0x1ac10880e705a2 0x1d12073c0bb02be 0x257435b84b70716 0xfcc001816d0ce6)) (q (w 0x5840d1815b07e2 0xd43fd850711b2 0x1f1c3fc82d11706 0x1d5c07387eb0e16) (w 0x2944ea8361015a 0x253403580bb0422 0x39e14181c48007 0xc944e88bd90ebd))))) (q (q (q (q (w 0x1a9425c84b7027a 0x115c0b185910dea 0x3314275804717a2 0x2b4006800301ce) (w 0x14c0be80a513aa 0x7b45c188a48007 0x11c08a82a50342 0x214c056806b0fee)) (q (w 0xc3ed894d014a 0x39e0468003814a 0x1c203841f0ae1 0x2b4006806b0176) (w 0xc2b140fb808e 0x1fc285415b815a 0x2b400180a502b6 0xc03780fb00ff))) (q (q (w 0x15c02380a50042 0x1a02bc003014a 0x1fc05d80cd0ac6 0x2940018057009e) (w 0x15c0278341015a 0x15e00180a5015a 0x15a037c0a10159 0x12459b40578112)) (q (w 0x67421c886510d2 0x40c280819b033e 0x1aec30987091306 0x1bdc37786a50bb2) (w 0x19422b8d7d0dea 0x39c1fa804717a2 0x15c01a89d500a6 0x2b4006806b0006)))) (q (q (q (w 0x13c0374003814a 0x27ac5c18a1909da 0x2b4211802a809f 0x13c60286f51a2e) (w 0x1f22015c0031862 0x2b401587e51502 0x301437d85d71862 0x2012015c04f0006)) (q (w 0x115c067802b0d22 0x14c68b80471a7e 0xc056800d00d6 0x854402402b809e) (w 0xac5c4806e80af 0x13c66380468057 0x202442587ef04d6 0x19642e8b890006))) (q (q (w 0xc424801510d1 0x352200ac02b009e 0x100c0498af3067a 0x12944b883250eb6) (w 0x5456e81b50562 0x115c48c86f50d5e 0x13c01580ad00a6 0xc26080471862)) (w 0x2b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16711680181),(2,68010010277526237934272670),(3,75264118732661251224813623),(4,968378385838825631),(5,13825851550),(6,2040033),(7,98961885569076),(8,100066498166935),(9,968391031296278676),(10,75263491448777811438657608),(11,8892402623947866644649),(12,7932973756138441334953),(16,16711131221),(17,1765473183786131486),(18,11806208974138999431207),(19,1085498367583641769),(20,63307018877788288503259658912033611780),(21,136903560528055),(22,1603402427918024811),(23,127008694264009),(24,127008694264015),(25,419248481291501686211864167754744488820740),(26,16712073327),(27,8892344068356080836766),(28,1711436585461620827),(31,1376393),(32,1638537),(33,75264487744099522510848053),(34,633898146676437115914522468521),(35,2039932),(36,18482006821439823091943128905371548684303678125333748434354180),(37,9445818456958035304617),(38,11437274092115052650518),(39,16712081600),(40,8855450583507666477216),(41,90),(42,544968543952085028),(43,1121522763938824256),(46,13691617436),(47,594280740356571472250507362386),(48,9445818460257040015535),(49,1541626553982603198926382958813188),(50,9187433417393757126728),(51,855785096552456355),(52,75264487572957241998532673),(53,2039866),(54,959373385405841557),(56,14020088496006164389941),(59,4612194979067458134084),(60,70428415463217087116656820),(61,1153054010188095678),(62,633893309866182856396590284959),(64,1085491219281592478),(65,37783101322572609528234026),(66,6491123774564741343056225133461536),(67,42540164200553539693632612690111561887),(69,239480747218658778508161231150451731578837272591843349),(70,16711844040),(71,264946674236677399775751061508),(72,10182981076687983411221),(73,968382783616680085),(74,126033542186047456325828627),(75,5192891137762883263382887425548465),(76,873787398487720084),(78,22972025741072761161400324),(79,309519166034514816707214950404),(81,126035128889809657284673589),(83,13355929156956256428111),(85,37783101291033666026692658),(86,16711680096),(89,7017953911644213732114844082192388),(91,8782516118614831367528893548584985),(93,16711598134),(94,170159960976367710039856606822405159444484),(95,1252047979033092119),(96,9445746381770938777759),(97,8560329699923527458967),(98,968380584794800279),(100,7858808427987819995177),(101,963871487609323683),(104,15034138748),(105,9445818456958974804151),(107,96717644530288698027581469),(113,93089501971846011145166877),(114,927842690590359715),(116,77380144799406823090684060),(118,130869614444426742494085140),(119,120960574562461),(121,93700053023276588310396983),(123,8265136752702667530409),(124,77380144830938618558800048),(126,6287856489949531374605193598877727),(127,13208765064918489423970),(130,886396200846194710691126198302),(131,66498778878222646811222066),(134,9445746396615688061084),(135,873803341943267476),(138,1024109),(141,1967626491786837046879894114656281),(142,2170443155347414701820859834843140),(146,9445818456957498351797),(149,68010194889103605260075164),(150,123156108132508),(154,130869835760325128897200163),(155,9445746397715535069340),(156,1783477685348655150),(157,788225053687054499),(159,124825538942345436901744675),(162,11363460092572981370921),(166,10773132750418941878306),(169,72846082607973014214877320),(170,130304208838818),(172,886463599383047497444481114147),(174,2535581006038756232237385309937668),(178,1013430876397363351),(180,8560329692228355530921),(182,566248636133214547722942521167604653113348),(184,64987179291726390381420702),(185,127008560046263),(187,75264487572958892272885872),(188,819750800968704162),(189,36574175493950781434495032),(190,2039893),(191,855784546662473897),(194,995412629060599956),(196,37782510824073876493230105),(197,6166585413865649138679527527186440),(198,7932973754488771240105),(201,574464934093543529900582158500),(202,70124486763725866201800840),(204,1603340848153141321),(209,242663753972343489486328840217),(210,846777897163530409),(214,77379554458557718459695262),(215,15532978219077197062168),(216,77380144848953016598470849),(218,13825990839),(219,15680214383551335211049),(220,136904701452481),(221,6973698017312745242760),(223,98964167147577),(230,4612194981816639905828),(231,136902621003840),(232,8032611661429480801512135193804826),(233,71939609662749818377199799),(234,77380107905919775720145053),(236,136351656640563),(237,8781690632659889807543),(238,131405465313438),(239,93700606421165027212787771),(242,1013427027637084332),(243,4612167936026868097065),(244,77380144848943669944098985),(245,131407143428279),(247,11215908654132681343016),(248,11216124826914795126824),(249,1117009263874203721),(250,1085494518890553545),(252,105564391546937),(257,1607853793696555099),(258,213861655527428),(259,37783101309035419347001369),(263,14647012061241271402500),(265,1121523315238314153),(271,1085491219684376751),(272,114861087508179586424184885),(276,1387141674337476613),(278,990909028694925477),(280,1603398028999090212),(285,616566679725491239215665209417),(286,11437274093764252966950),(289,227054654545955),(290,12064548968361020137538),(291,255039224581488759049782706180),(295,1747438439814627332),(296,9445773419313433657527),(297,1032516953986783234313620774962),(300,1769956437951479812),(303,8892371098750475042984),(305,1040449724912943267),(307,100066833408057),(311,105561236906037),(318,633898146159892248105363898551),(339,1878057675569782834),(342,1711436585461309485),(344,1080962877890625628),(346,61357597517902950383181906),(347,77380144799411770624573598),(348,4612231004564197171256),(349,8301904129064732852384),(351,188186231035255650212670308356),(354,8892339555959689355433),(355,1071983719337238697),(356,3187019),(358,13758865588),(361,96717644530287048156061721),(363,1153052361591603374),(367,170980635459634),(368,113262651236535),(372,136895707996247),(379,995364245246672952),(382,105016045346974),(384,1783467236833591300),(385,8302034746648737341625),(386,72846562344933715540091073),(387,869294245764432020),(388,77379775864512703039332510),(390,8302034753246813757629),(391,527421698712905554112838803506),(393,743160466218172472),(396,1022656044101626310457158950916),(399,968384434159337630),(401,77380144857966264375058601),(404,983098),(409,11953868503918762827842),(412,990909029500231852),(413,112163609419970),(418,229256563482677),(419,990909029768667298),(420,990909029030469794),(422,614054530138126393590352691218),(424,8892375605649040023688),(427,25503178877),(430,77380144655278989490167977),(431,8892398120349514522837),(434,14056927950305380589641),(438,15385080012813586194474),(439,1013427027637010588),(441,614090803521164627243542544552),(442,72544109475047531433476232),(445,208915598417979),(447,990909029500231842),(449,1823999633479925764),(453,1459212463790161989),(455,517290344743213578144359533134091856977924),(456,195719647174733),(457,3984960626420970070057),(458,1071980419325812905),(459,1805985234970443780),(464,15906545869),(465,15906611365),(466,13578415989046484197455),(468,123709488029855),(469,544964695325745172),(470,213860246470686),(471,105561237135424),(472,217708537167902),(474,215509513912350),(475,1751936541212688388),(477,1787965338231652356),(478,136904701567177),(484,12396644407632502292552),(486,225330175238654026754770034692),(490,77380144848956864352297136),(494,1080987069898670284),(495,1080987069898653896),(496,1769950939722170372),(499,106115154436265),(500,68727597662264),(502,1823994135250616324),(507,8523364145387386757278),(508,93090424367598141247471652),(516,8458007468476313027856074497294340),(517,237712598388891330330898038788),(521,999917328669417622),(524,1013423178809458849),(525,16644751572),(528,1787979085415464964),(534,16644833492),(537,77380144848953015792959657),(562,562164749229097570219685738814962668101636),(564,225328059175747842285173432324),(566,37783101322573159217193033),(576,1765453939111059511),(583,307042983687591149205452980228),(584,72543813863217157588418616),(588,3434429106416450869539447017735310893088129028),(597,188182603630526434778720468996),(600,11437274092114985525270),(601,1878059874593038386),(607,126035128862781461175377924),(610,1612349146919657510),(613,25692219515670119061798916),(614,118779507625996565514174468),(621,117660629868608),(652,1603343596663513133),(655,1117015867252473951),(657,15238127597655289512018),(658,1085498366979743927),(659,25502392412),(660,1116992775226474553),(671,132507192058014),(672,959378883769442473),(677,131957436235935),(680,8855428064960645636152),(681,235236113736649216736475889668),(682,1247538881176502276),(683,117659824562228),(688,824258248953847956),(689,13422567511),(690,855785096552390815),(692,1085494518890373279),(693,8892393616748611903657),(695,864792295807131797),(699,237501088940082),(700,16644751560),(721,1040449723704852642),(723,206716306726965),(745,1603343596931948585),(747,3547457),(748,3481969),(752,14967038126),(754,126940605530679197676290068),(757,16712007873),(758,1711436585126076507),(759,98964167368756),(766,123709890928812),(767,3252503),(769,3449113),(772,231453774987314),(775,4612172442925231693850),(777,3383643),(778,3416379),(787,3547433),(792,3416411),(798,544968544220520489),(799,3449141),(801,37782916801080430097506354),(802,3547445),(803,3547447),(805,3449143),(807,77379554458560468312654007),(808,3383611),(809,229254751731762),(819,195720250826797),(822,3219781),(823,3252549),(824,3318085),(828,3252551),(836,96718677547953526690521113),(837,1040437629144195241),(838,196828621234246),(843,116561118208064),(847,77380144799407922333876406),(849,544994935116857380),(850,3449189),(851,3481957),(855,3449191),(856,3481959),(858,12214247475),(859,3416427),(861,3481963),(863,77380107905919774847672479),(868,136905372786881),(869,1080990366486618164),(872,108207753199580965549957218),(873,1085498367181250750),(874,132506655056073),(880,563016481458847800),(886,96717644530287597978984473),(888,16711688376),(894,1387144423317872681),(898,828761848514101396),(902,8892344074403931758751),(904,136904701386921),(908,195717969240100),(910,1603350193397932105),(912,968378385771577503),(923,9445818464106203160752),(926,8744675525879773077668),(930,1630365194897940554),(933,4612194957624632320041),(935,16644833494),(937,14362288225),(940,123710025162926),(941,14295793821),(945,15034138745),(946,309514329630070911312536723481),(950,16644833480),(956,195720318378052),(958,1603407919570575428),(960,13355951675504417628234),(964,1711436585125765173),(972,4612194985665668808784),(976,13577312604387119996969),(980,106115154387110),(982,4612172439626495467540),(987,4612100385330925314068),(990,11363464597822077575204),(994,106115154485414),(1079,105565330579510),(1115,544989436484976690),(1117,11363739320698083385380),(1121,127008492937417),(1123,1711436585461358645),(1124,3383607),(1126,1612350796187099174),(1130,3984978655114875707442),(1131,2941239),(1132,272379151208766884959312298022),(1134,107605761446326966176481300),(1137,1044962120968954014),(1138,3383659),(1141,1630365194897940522),(1142,131407143297182),(1147,195720318345252),(1149,3383655),(1152,11363757331797856657444),(1153,11437247068867953737750),(1156,9445746393866908729503),(1163,13208364209366475857993),(1164,1711436584387829820),(1171,77380144655278989020307616),(1172,15101255830),(1173,869299193969549462),(1179,3416445),(1180,563016481055932472),(1181,132506654679203),(1182,4612194985665333264454),(1184,127008023060649),(1185,3481897),(1188,1711436585461358651),(1189,1603350194404778020),(1191,563016481458626613),(1194,3449209),(1196,123709353992393),(1198,3416421),(1199,3416373),(1200,140754200043701),(1201,2629941),(1203,140754200436967),(1206,15101321390),(1208,563012082405703748),(1209,196819494158374),(1211,196819964190790),(1212,195721459228708),(1213,106115154485398),(1215,13577312604387119996973),(1216,208915598811228),(1218,23892639749),(1219,12765583798754507153434),(1220,11585118262331840045082),(1224,27918278712),(1225,9445818456959310553295),(1230,954868680360681536),(1231,15906611372),(1239,208915598762076),(1240,32644797429120939409686569),(1241,6490940583621243767063377816780832),(1242,11363460092572981239833),(1246,195729176887364),(1253,1603340847549096009),(1254,13577312604388260913200),(1257,1067470222628659369),(1258,1884259),(1262,486442641329111076),(1267,1080963974248136761),(1269,16712081639),(1272,227055728476210),(1273,16644735176),(1274,1612349146650828835),(1275,33249260510079333622497321),(1276,13208364209366475661353),(1279,1603340847884443689),(1280,126038375449184045097173028),(1281,105561505742909),(1285,1711436585125814331),(1286,1085494516742807721),(1288,563016481123303480),(1289,105565331554361),(1293,1044962120096473257),(1294,107606351922296704683540516),(1295,4612194985665668546608),(1297,72846562326919315621159088),(1298,15034122440),(1299,8855450583508270547144),(1301,1153058407294967977),(1303,136902688047273),(1304,206716306726937),(1307,792319407653467451461401509913),(1308,123159531028601),(1309,1711436585461702716),(1311,117661972889721),(1312,954863184681533497),(1314,71939609662749816162336918),(1315,11437373172956055117849),(1317,8523364136590689722526),(1318,96717644530288698296016921),(1320,123160268906652),(1322,959372835851509917),(1325,96718677547955176495046704),(1326,16644890836),(1327,118210789138606),(1328,1117015861279785053),(1329,68177305133159),(1331,1693459025088544889),(1336,140754200355017),(1342,1603350193397997645),(1345,126038375449184045097173033),(1346,6641584539450678804578),(1349,98964167139369),(1352,15101255878),(1359,16643981411),(1363,12080406580),(1366,1008859096914763817),(1367,77380144848956864553558189),(1369,1612420616316313670),(1370,123709353795741),(1371,810740300024061992),(1372,208915598319661),(1373,123157382897716),(1377,15033401465),(1379,92367097372725),(1385,120960574849045),(1388,1612349146650714147),(1390,14430101705),(1392,13422788729),(1393,1878059875398467634),(1396,486442641329258546),(1399,1008907483748769950),(1402,12765570287955625025562),(1403,14765695045),(1404,132506050896047),(1406,94569275646117),(1415,4464621033075992297528),(1417,1711489362825150524),(1418,209464213651524),(1420,242661033077579106528583368726),(1421,136905372541121),(1422,209463542431794),(1423,131955757621360),(1426,107214464581781),(1427,7084369445964351332420),(1428,1603402427918024807),(1430,8892375602350102446216),(1431,122060220588191),(1432,13208985781440458194982),(1434,34156102471260893316792361),(1435,195720318345284),(1437,96721149938648735061647412),(1438,131949784834106),(1439,1080962875004919860),(1441,8855450583508270514373),(1442,4612172461069388365874),(1443,12215287859),(1444,4612231013360290193464),(1445,100067638714425),(1446,122060220784841),(1447,123709488226505),(1448,932344087032791065),(1450,117660831694999),(1452,802210535703354209212077121545),(1453,100066162565269),(1454,999917326991343765),(1460,4464553463685533098037),(1461,1612347497383321641),(1463,107605761603952953134563373),(1465,136904298733752),(1466,846777897163497635),(1469,1040435979876753583),(1470,127005942538415),(1471,37783101309035419548426281),(1472,127006546518185),(1474,105561237307449),(1475,105565331071033),(1476,136902688039081),(1477,112163139592373),(1479,127008023060654),(1480,123709353722004),(1484,860287595661549730),(1485,13826007231),(1487,37783101322573157069447209),(1489,1085494518689046718),(1494,1071983719337189542),(1495,118209782268063),(1497,117659958976566),(1499,13208350698567593484326),(1504,869298094457921700),(1508,72846562344933714600403120),(1512,1966189),(1519,72846082585455016682102953),(1523,594265625131055671227481210900),(1524,67103315912818014496735383),(1525,8191322743263917785246),(1528,14362288186),(1529,918840439003709588),(1533,34156102471260893585268777),(1535,824258248953856148),(1536,77379554490082915918536893),(1537,14020606458894264008756),(1538,1711499811876741212),(1539,14227873865),(1540,16711688373),(1545,98967321804837),(1546,1711499812682047580),(1547,963880279540703287),(1549,14020534401300226211936),(1551,14020606458894264172636),(1553,98964167385140),(1554,117659824758836),(1555,7822284278442500808763),(1559,127558852468911),(1560,105565196886077),(1561,846777347407683748),(1563,13577366650333441122352),(1564,58035080732372571490238514),(1567,123159664394313),(1568,11364230282884576247910),(1571,1080932638166319160),(1579,1015907),(1583,1612347497383510054),(1585,13208364211565834461225),(1587,9150449850652828827709),(1588,1612398075589779559),(1593,8322490453),(1596,126457259958374),(1598,199567937781810),(1599,1860040527677186101),(1600,131955623403632),(1601,68177841561653),(1602,126458199482470),(1605,1914091971288031279),(1609,1153052361390301359),(1611,14363033724),(1612,14020606465491333939308),(1613,113262651236476),(1614,8855301945472603103291),(1620,4612194981814492168239),(1621,1117005970239119480),(1623,13245027988091489796118),(1624,107214598815895),(1625,107215202992279),(1627,7158165462447820128407),(1628,1855551773201891388),(1633,9445818460807668277424),(1635,72543371407105303624974392),(1643,242661032893111665791353634836),(1645,1612347497383387183),(1650,4612172461068717097010),(1658,37783101322572609461379145),(1662,968387181864665239),(1664,633894821650777284176990716096),(1672,14228717626),(1681,16643981421),(1692,14362091593),(1695,131956429471856),(1698,72846340749793457857699976),(1699,109959485268065),(1701,1040442578087477443),(1703,1697910941091848245),(1704,544971292999589929),(1705,14020480327866986954817),(1706,1117009269243183173),(1711,13577744952702005682217),(1712,1116958682648092727),(1716,1896136403697107047),(1717,12027664488512367419461),(1725,1153045214430683344),(1730,16711688375),(1732,9445602263833748308137),(1737,14295867540),(1738,8120770618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475975 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184c1e6804903a1 0xe9421086bb0ca2 0x1bbc4b881430296 0x30e435686c50dee) (w 0x32a40e6851508ae 0x82c1a288c7094a 0x2124434871f00a6 0x30c400a8b89100e)) (q (w 0x2b40358065008e 0x8ea00ac04f0006 0x13c056804717a2 0x1be00a806580a6) (w 0x11c5e880291231 0x1f7c40a8c9d0e76 0x54029806f10ae 0x13c00180ad00d6))) (q (q (w 0x2c0bb8b7c802b 0x103c1ad80c7008e 0xac0278173081a 0xa600a804f114a) (w 0x1be4d989631881 0x1bc5c4806510c9 0xa843ed812304da 0x2b4035881110a6)) (q (w 0x5601480150006 0xfdc072857d185d 0xd6406380c51496 0x103c0ed85a906b6) (w 0x540b981eb081a 0x104200ac17d0056 0x2bc0f184030326 0x12c452d809b02ae)))) (q (q (q (w 0x89409e82d1047a 0x95459d89010086 0x2d1c05d806b145e 0x18fc2788213002a) (w 0x1bec2eb86f50c96 0x11c61880531232 0xa6056804f0006 0x95c11280fd0115)) (q (w 0xa461388091096 0x1bec31f864b0bae 0x30c422b89190dea 0x2ec05680470042) (w 0x101c0018015168e 0x15a014c06b00a6 0x13c034402b8006 0x541de802b00a6))) (q (q (w 0xc6c24c40298052 0x100c4c4833b01ba 0x26c31f86511b26 0x1edc37a86ef0036) (w 0x35c02984571232 0x11c1a28661146e 0xfd40148003168e 0x95c03582a105a2)) (q (w 0xae05680150176 0x11c50981890f91 0xc056806b0056 0xa40e780150176) (w 0xac014808c8057 0xae1a280468053 0x1d2c02340438cc2 0xa42ab80ac80af))))) (q (q (q (q (w 0x246402340038006 0x14c00182a10dea 0x11a032c0ad00d6 0x3469f87dd017a) (w 0x18fc114804f0052 0x291c05682e90542 0x194325805307d6 0x2ec168800304ae)) (q (w 0x2932027c06b002a 0x2ec16887d50086 0x1ac00a80030542 0x136c02780ad0052) (w 0x6e4001c0ad0052 0x108c25287da802b 0x115c60286f50c12 0x540298c0907d6))) (q (q (w 0x2ec0358211008e 0x562b180031636 0x5600a8d850005 0x17a014c6f10005) (w 0xa34029800d07d6 0x2c6c01482870522 0xa600181b90006 0x54014800d10c5)) (q (w 0x1ac10380468053 0x1f446048869100e 0x1bc414887ed10ce 0x1c43240438006) (w 0x16bc05d804312ce 0x10e01480031b0a 0xe041be819f00c5 0x23ac0a28227136a)))) (q (q (q (w 0x1aa447286450e8a 0x228c0a485d30d42 0x22943ed88110fee 0x13e01a806b0e66) (w 0xff42288981008d 0x904057841106d6 0x1ab435989370c8e 0xd42bf89f902be)) (q (w 0x1bc412a804f13aa 0x2d1c2d78a2b14e2 0x2ec58d80531812 0x1ab202fc0031b0a) (w 0x24c19e89770056 0xd4035875b0806 0x29c43788255009e 0x361458d8053168e))) (q (q (w 0x16bc5158c090fca 0xb74123402b8006 0x232411f84c5014e 0xfc405788fb11ca) (w 0x2ba420886a107e6 0xac192836b166e 0x17c38587f90a0e 0x275401a857f00d6)) (q (w 0x29c43788255009e 0x30245a385af1456 0x361405d8b1b00a6 0x32440a402b8006) (w 0xd4027802b0ff6 0x2d1c05d80531636 0x29c45158c091b0a 0xc2d786f104aa)))))) (q (q (q (q (q (w 0x221c02b87f08057 0x28ac12a802b1016 0x1ac2d78c090de2 0xa402180031636) (w 0x860108cc68053 0x11a015c5eb0005 0x258427882550042 0xac27580030b5e)) (q (w 0x8600186f10052 0x8601080290119 0x82014c3611449 0x2ea015c00d187e) (w 0x21cc44c80071b0a 0xc0158407001a 0x1e0be802106c2 0x16bc6c280790afd))) (q (q (w 0xae01083610006 0x1c021cd390041 0x301c010402b8056 0x203a003c0070056) (w 0x1ac3d68be708da 0x2d1c12a809b0042 0x1bc40098115006a 0x1b2400680531b0a)) (q (w 0x841b08003000e 0x3c0104013808e 0x11c3a580131016 0x543fa400f80d6) (w 0x3c00680130fe2 0x4e0098042801f 0x4c4078aad0fe9 0x3c12a8b73001e)))) (q (q (q (w 0x115c158400f8006 0x3444e8053008e 0x1c4400389eb001e 0x82003c0070006) (w 0x1e00680070052 0xe0038c090005 0x592003c2111631 0x10041fe8b5b1686)) (q (w 0x10a43e7400d9252 0x4e29e8026801f 0xaec57c807b0831 0x11fc14281ff05ca) (w 0x1ec2a2800a802b 0x16c424f40218da6 0xa61dd8636804f 0x147c45a8a61088d))) (q (q (w 0xc029888907d6 0x22240f9886a8057 0xc2bc40358006 0x20bc6b088588087) (w 0x10b2023c003170e 0xfac5a2404f8006 0x20f41a2880e80af 0x24dc0298c311232)) (q (w 0x1ffc37e881880bf 0x257c178805f108e 0x211c6a887fe80bf 0x1262031c003116a) (w 0x18dc04281210246 0x82402a81430842 0xd2202ac3f307ca 0x1d3a032c06d030a))))) (q (q (q (q (w 0xc27c40698006 0x1be00184f480d7 0x229a03cc00309e5 0xc3f0407f8006) (w 0x22e00188168113 0x2222046c00310f5 0xc43540938006 0x29600188b48143)) (q (w 0x20ba056c0031161 0xc45640bb8006 0x3260018858817b 0x227a066c0030e7d) (w 0xc3fe40cf8006 0x396001876c81af 0x319a073c0030835 0xc65540fb8006))) (q (q (w 0x40e0018d2281fb 0x35520a2c00306e5 0xc598414b8006 0x58e00189f282b7) (w 0x2a7a0bbc00314b9 0xc1a6417d8006 0x62600181d8830b 0x147a0c9c0030a45)) (q (w 0xc29441a18006 0xe0018252834f 0x6e6402827b0f91 0x2adc06b41c584de) (w 0x73e08582fc838f 0x22a0e8cb850179 0x6fc19441d99576 0x76e64080ac837f)))) (q (q (q (w 0x2920f0cc8500fd 0x2d4404541eb9586 0x656140819483e7 0x492060c5b50181) (w 0x16cc02541258b62 0x8062748a1a8097 0xd420b4c4e902d1 0x74255420789c2)) (q (w 0x85600f84ca8427 0xb12114c01f0999 0x5cc1284239824a 0x8f62f08a448477) (w 0xf7a123ca850149 0x1640744251944e 0x2de23d80b681d3 0x21a129c2610ec9))) (q (q (w 0x16c434f407380e6 0x60008158810f 0x5662968cf500a5 0x25a05bc119016d) (w 0x2d34005409784fe 0x82c66b41198eb2 0x7bc389802884af 0x67c3d483f107e6)) (q (w 0x55c0e586090336 0x233450f86f50106 0x142451d84ad0a5a 0x71435682ab00a6) (w 0x206c13981c70b4e 0x1b7c2bd81a704ba 0x97441886b50436 0x1f72014c6df0af6))))))) (q (q (q (q (q (q (w 0xa43d48157119a 0x7141398275038e 0x86c35686df0af6 0x6fc1a287e28053) (w 0x2fa2041c21b04ea 0x1f220d3c5e1018e 0x2a9c4f841bf83e6 0x14c1f586dd168e)) (q (w 0x2d6c1b481648397 0x24a4006840d07fa 0x114422d88090802 0x72c405847f1806) (w 0x24dc2a680531032 0x308c045400d8dbe 0x32bc62f41659016 0x15ec04541cb82be))) (q (q (w 0x22c21e87c883df 0x15ea0f9c04b100e 0x3640a808b001a 0x194c1f589291015) (w 0x14c11f80af154e 0x14ac6318810847f 0x204c23f86d31746 0xfac553865284bb)) (q (w 0x8fc167825d1016 0x23245a380530fca 0x1b7c37286dd0d62 0x3440081f303de) (w 0xc5a006c08b1696 0xa140ff83e70832 0x22c0108c2483df 0x7ce2da800d05ca)))) (q (q (q (w 0x7cc2428b2f02c9 0xefc6bd41f3801a 0x9545088b0f08a2 0x22c0df81dd0496) (w 0x16a42a586cb102a 0x206459f85b505ca 0x6fe0b2800d03e6 0x6fe0df847f02c9)) (q (w 0xb940df823b02c9 0x1052006c5b5001a 0x14ac063872101fe 0xb9457c85250016) (w 0x3600681d881ff 0x5962568537122d 0x962568025176d 0x20640dc8c311271))) (q (q (w 0x113a0dcc8130116 0x86408b8101011e 0xbd40d5819f0aea 0x36c14d829905e6) (w 0x340dc410185aa 0x24dc618858c822f 0x2b20d5c57b0dbe 0x74a0dcc0bd0a12)) (q (w 0x5ce0da854702e6 0x7aa0dfc5b105ad 0x1b4c07241d38da6 0x764124840e83b3) (w 0x6d4124841283b3 0x7aa0e9c1d903a6 0x74e08a81d308fe 0x9fc2d9812504f9))))) (q (q (q (q (w 0x4540f541d98a4a 0xbac1e881ac83e7 0x7cc2d886d3036a 0x45c0ec81d3175e) (w 0x1684597800a83a7 0x74e0e985450a86 0x21e413d845b0571 0x2f420f9c7df10ae)) (q (w 0x1b5407241d383a6 0x8fe21083008477 0x222124c1350d65 0x58409a424b84e2) (w 0x4d6253819f0286 0x1744b681290939 0x16f40fe81f70bfa 0x96e12d80888253))) (q (q (w 0x16a212ec4270141 0x6d410f42618b62 0x1bbc18c8608843f 0xf44013426b8dea) (w 0x9320e7c1b5039e 0xf72137cb7b19fa 0xfc1b8839b0766 0x9c61fe83531186)) (q (w 0x882139cb4b0175 0x22a110c95d126e 0x96e1398b4b04b6 0x190a02bc0570125) (w 0x2dd4036427388b6 0x644277804084f3 0xcd46a5418f831e 0x13fc08e85008323)))) (q (q (q (w 0x61208ec103019a 0xdb4356427d95b2 0x40c0c2827d033e 0xa0e248889a84fb) (w 0x32a143c4770769 0xd1c02e428982ea 0x32e0b380ca80bb 0x65e0208079032d)) (q (w 0x63404c810f01bd 0x15842028337018a 0x9ec424405980b2 0xe6412840998fa2) (w 0xfcc1f883ec818b 0x186c338838b088e 0x37e25c84b7029a 0xf6408680ef0945))) (q (q (w 0x43e136808881df 0x122128c5171395 0x83410740498286 0x82c15480e2841b) (w 0x83e08780c881c7 0x282136c4a710ed 0x353c2bd428d91aa 0xa461d7884a851f)) (q (w 0x11a422e813915e9 0x4e619582150776 0x6c00e88dd0e1d 0x51c25c401b803e) (w 0x5fa10ac4a70a26 0xa4e241896d036a 0x1402143c475050d 0xdbc021429598fa)))))) (q (q (q (q (q (w 0xa8e10080428537 0x1012158ca8b038d 0x202215cc335164a 0x9ba15dc7d304ea) (w 0xaa4047426f85c2 0x120414380b30532 0xfcc66d83e1079a 0x1ac409a8b6f014e)) (q (w 0x18c435b86530966 0x1ba44ae895f0c2a 0x129410486df0dca 0x49c17183168413) (w 0x4d4288809c8533 0x257433386e90412 0x10e4044409d8dbe 0x23c14380b2826b))) (q (q (w 0xfc41f983e1079a 0xaa42aa8090811f 0x12ec3de8227065a 0x129c4ae895f042a) (w 0x31fc19440b38292 0x39c0fa81628413 0x1b7c25f887683eb 0x31fc65c42278af6)) (q (w 0xfe425e42c18556 0xb164f886a10c76 0x10d4160c2c10f99 0x7d44ea83e5022e) (w 0x31cc08a805308b6 0x1c8c2458226859f 0x89e40482bb10fa 0x82c19442bb859e)))) (q (q (q (w 0x7743ac8b4c859f 0xa1414c818f02d6 0x5e0ff80170b7a 0xf9425281490589) (w 0x5ae167810300a6 0x129402580fb19c9 0x23402983e500fe 0x22c1678103014a)) (q (w 0xb3c0b580d7051a 0x22c0298103017a 0x7d415d807f011a 0x5ae12580d681f7) (w 0x19c4cf80f905c1 0x39c00b81550382 0x954277856b03fe 0x5ac2de80fb04b6))) (q (q (w 0x83c07d82bb0116 0x58c07d82bb0116 0x115c1f44017809e 0x14f42d9804481f3) (w 0x116c37081da808b 0x5c21a80530fc6 0x96c1008ac681f7 0x5560b185ef01f6)) (q (w 0x95412d868b158d 0x3ec641811683eb 0x80422d82c08403 0x3ec13a89d517a2) (w 0xf9408b801702aa 0x1c402940fb80a6 0x1a5c370415590ae 0x1b7c49b8155129e))))) (q (q (q (q (w 0x21b20aac1c50af6 0x5542188c97005e 0x55607d8017022e 0x216c2528b69108d) (w 0x80602983e51152 0x116c03886e110ad 0x15ec36f89370402 0x5540298117038a)) (q (w 0x13c113801701f6 0xf940be820880e3 0x14c22d858b0dde 0x5c0568515011a) (w 0x5e03880a50116 0x22a038c16b0115 0x13842b340fb841e 0x7dc005415587b2))) (q (q (w 0xfc29f82071446 0x2cb20b5c4e10e1a 0x2cc4f841f789c2 0x1c6401e820d0066) (w 0xc9401d81f710da 0x129c31c84bb0316 0xfd424783830602 0xee459895f12ba)) (q (w 0x5ac1ec8aaf0bf9 0x1d8a059c5bd09c2 0x117c50841f78daa 0xaa401d42018a36) (w 0x1d0c42380630c7a 0x1b7c45785130a22 0x15ec37289430dba 0x2d64048403b8ffe)))) (q (q (q (w 0x82c63f83ab0966 0xfd402f88470316 0x250c36e8053002e 0x1b7c4ae84bb0dca) (w 0x45c60987ff0af6 0xe5c2fd83830c72 0x144428983010cde 0x1d0c4578c57048e)) (q (w 0x211c154863c80bf 0x304c123803b00be 0x315c08b80170ffe 0x24a406188e28077) (w 0x14f444586d30062 0x18c1f5828e80c7 0x18e62b8053108e 0x24629e85b30645))) (q (q (w 0x222c418816f0b45 0xa8425983eb00aa 0x1d0c029820b18fe 0x22bc289893b0302) (w 0x22cc282809110b6 0x175c36f895f0dba 0x2284423857b0dd2 0xc04071808480ab)) (q (w 0x21b442d832d0542 0x222c31b82c7008a 0x14c63f83eb0842 0x604459853d0e86) (w 0x12e43338143108e 0x25744af85d7096e 0x15ec36f86dd0dd2 0x211a022c055115e)))))))) (q (q (q (q (q (q (q (w 0x11202ac6dd18fe 0xec49d84e300c6 0xee08b88b318ae 0x14c08a85ed1835) (w 0x18e25f8840808b 0x25744af83450036 0x45c1fa857b0dbe 0x21601d80170916)) (q (w 0x112061c4570a4d 0xec2bd86df126e 0x174c457403b810a 0x1f8a022c1170ffe) (w 0x9441808847136a 0x1084445802f10da 0x199c0a1805507d6 0x14c62b88af0972))) (q (q (w 0x2f4436f895f12ba 0x257c00d854d022e 0xec2bd86df12ba 0x1b7c4ae8044810b) (w 0x351a022c03b0af6 0x228402280d11282 0xe40314045810a 0x257c00d8045068a)) (q (w 0x15ec36f895d126e 0x14c00b83f50076 0x49c03e401b822e 0x70c0de856d0a7e) (w 0xf640b580b30bfa 0x79c442403b89c2 0x18da022c7f11072 0x10a43f140638842)))) (q (q (q (w 0x1b7c4ae8b2880fb 0x216508857b08a2 0x14842c681b30971 0x3466ca88348167) (w 0x50c075823f0815 0x28c4a5858d0722 0x2ae44ae85150dc2 0x12942bd86df126e)) (q (w 0x1b7c25f88a28147 0xfd445487330af6 0x4fc11f40eb8916 0x15d411180330552) (w 0x1d0c02986dd00aa 0x199c288857b115e 0x12944ae895f13fe 0x1ffc45782f101d6))) (q (q (w 0x6c08b8c131322 0x12c5704033802e 0x1fa2019c03302d7 0x62e4ae834513fe) (w 0x82c15589b10f8d 0x11602284290f9a 0x2d34094806b0ad9 0xc145cd83a107a2)) (q (w 0xcf44bb852b04c2 0x1ab4022847f081a 0x4542d880eb0316 0x1ae0258042808b) (w 0xaf42c94129808a 0xedc1fe824f08a2 0x50c1f983250e3a 0x261459b8b6f106a))))) (q (q (q (q (w 0xd1450082a70ca6 0x12944ae893712be 0xe8c181818e8317 0xc145cd835f07a2) (w 0x25dc0ab852b04c2 0xcf40c586ad12e6 0x11fc00a840d0d6a 0x11402581ff0252)) (q (w 0x3ac0298033022a 0x16c400b801b022e 0x45c02a8a66802b 0x13ec14e4033894a) (w 0x25dc328813f08d2 0x1ab431d85110a26 0x2a0c37e82a10726 0x11fc2068847067a))) (q (q (w 0x15d41f583f11116 0x45c02987ff0066 0x216c4578743094a 0x11603e888a8067) (w 0x1de419d85050865 0x119c192832103f6 0x26c20084031722 0x1f64ae895f044a)) (q (w 0x20c41d482b715c1 0xa8403e8649009a 0x103405788470416 0xcc022847f1252) (w 0x45c07588af10b6 0x542d880170036 0x6d41e8864e8067 0xcc08a81aa80fb)))) (q (q (q (w 0x28c4214015802a 0xce4ae8345130a 0x14c44583eb00a9 0x2aca094c57b094a) (w 0x4a423f840d067a 0x542bd86e50d62 0x5c00d811701d6 0x542bd86df0066)) (q (w 0xfd4245811701d6 0x112a00ac01b002e 0xce1f88457070a 0x4542f684bf1135) (w 0x178407f40eb926e 0x20c417283e700f6 0x1ac42a6805f013a 0x15d445788a10dca))) (q (q (w 0x211c2d983f107e6 0x129402a83eb1116 0x6c4ae898501d6 0x14c08b857b0dbe) (w 0x17e00b83f5002a 0x100c200839f08d5 0x38c06c85e50136 0x17c07084590552)) (q (w 0x22844af8955108e 0x6c4ae898501d6 0x14c08b857b0dbe 0x17e00b83f5002a) (w 0x108405385110601 0x22ec0128143011e 0x18c44af88470542 0x175c37286b10d6e)))))) (q (q (q (q (q (w 0x257445786670dd2 0x15ec25280550dbe 0x18c0f8409d80a6 0x88c17c81490286) (w 0x2741598121004a 0x199c2ba805f10b6 0x3ac45088af00aa 0x257c35885d7130a)) (q (w 0x1b7c37286e912ba 0x6c00b83f50af6 0x129408b8053002a 0xe460f40258a9a) (w 0x15ec36f893708ae 0x28c44e405580a6 0x45c00b83f500aa 0x15ec36f895d130a))) (q (q (w 0x15600d8015004a 0x322c35184370091 0x12945e889bd115e 0x1b942ec86b70c62) (w 0x25744598519130a 0x154450857b0dbe 0x6c00b83f5004a 0x9608b8053002a)) (q (w 0x9445480f91131 0x5600d801500a6 0x6e19482ab061d 0xc94052808b059e) (w 0x1bd43528103096e 0x115c00b817d0a4e 0x5406780a500a6 0xc9400d80a4804b)))) (q (q (q (w 0x6b200dc08b096e 0x150c1ca40498102 0x1562d882e503de 0xb3c00b86a50035) (w 0x54045810302fa 0x1bd43c483288037 0x40c04580a50036 0x2c4c1ff401b802a)) (q (w 0x242202fc3250136 0xc7c09385bd07b2 0x11fc57c8163081a 0x2061d482b680c7) (w 0xb8400c409d82c6 0x1d4a051c34b069e 0x9d415c87d90032 0xc5c078846b002e))) (q (q (w 0x3624166825505ca 0x45c56385b303fe 0x66072801b04b6 0xc5c07885650259) (w 0x27fc06b81ff1b12 0xaac2c986f50d4a 0x33c081832908ae 0xb9400c80a500fe)) (q (w 0x45c02982550b66 0x83a00cc01b04b6 0x6c00c80e1838a 0x2b1c1254019822e) (w 0x6c12d8055038e 0x45c0708019022e 0x283415840198036 0x15600d801904b6))))) (q (q (q (q (w 0x1c2070c24b0115 0x6c00c825b141a 0x71407d401980aa 0x38200cc01b0032) (w 0xf9c52f40559516 0x2d401140718146 0x8e0b089f50482 0x205400a82750fbd)) (q (w 0x20c01440a38032 0xa608b80a3002a 0xa440882750fb5 0x4240084029802a) (w 0x28e018826e8107 0x1afc00588ed1925 0x16d423f8031081a 0x340fa80148063))) (q (q (w 0x31a405e400d8052 0x2b4a014c47f081a 0x19142c9822508a2 0x2ba42bb86f5064a) (w 0xa404983eb0c12 0x82c1a282ab0d5a 0x29428a84a500a6 0x22c00b80250652)) (q (w 0x3403f8019015a 0x2d60f189cc8053 0x17a070c9410061 0x182412b8ae90dea) (w 0x35c070809307d6 0x2b400b817d16fe 0x2f400c81b900a6 0x9419482ab059e)))) (q (q (q (w 0x34052808b0052 0x954038818c802f 0x9600b825b05ca 0x9405080b5032d) (w 0x4f428a801704aa 0x1fc0e6814901ae 0x640568053014a 0x27c2012c00d0116)) (q (w 0x1b14012809307d6 0x73411086ef043a 0x22c25285150072 0x1fc00c8017015a) (w 0x3406780a500a6 0x1545c080d6804b 0x9400b825b001a 0x23340ab87a8804b))) (q (q (w 0x1ab405e80ad00fe 0x2940458329068a 0x3400c805501ae 0x2faa00cc01704b6) (w 0x28a014c47f0752 0x96c00c802504aa 0xa8c06b4025802e 0x6400b825b00aa)) (q (w 0x52006c00d004a 0x6a00ac00d038a 0x5404580c9021e 0x5610d800d801a) (w 0xf2c1aa830d04f1 0x2c2338059081a 0xea41f385410eb2 0x2ca200bc00d0502))))))) (q (q (q (q (q (q (w 0x66370851508a2 0x264c5e481dd031d 0x119c1d0822d024e 0x2f7c1ae892707ae) (w 0x6e00681ff0516 0x5440a785fd00b9 0x10f44364025801a 0x16614f8bc080ab)) (q (w 0xafa02ec37f0019 0x21202fc0150166 0x13bc1ea4071822a 0x16cc2a080e50742) (w 0x8ba042c00d03fe 0x6c23f81531802 0x2ad40218041004a 0xa2c2d980850096))) (q (q (w 0xabc2c9401b801a 0x31c03d81dc810b 0xb943e2897b03b2 0x1c1203dc00d0b66) (w 0x845ae80110606 0xb0c0fe80c1006e 0x16cc23f8929026e 0x860068ab5024a)) (q (w 0xde4249855b04c1 0x6f418a83d907fa 0xdbc16185b30362 0x8ba01bc00d156a) (w 0xdc173896d0606 0x16cc0d881c107b2 0x3455a836f0586 0x226422b8a10806f)))) (q (q (q (w 0x22c01081e08117 0x1c408a80530036 0x20d2045c04f00e3 0x39a051c8370332) (w 0x1c6038808b00c6 0x24dc428837b1079 0x15ec50886df08ae 0x2d6029808b822a)) (q (w 0x122007c00f1099 0x4441aa8cb1043e 0x24a420686d11a02 0x432024c5b108fe) (w 0x16c41ec8ab505ee 0x12402140c1801a 0x2d44ea81150182 0x15ec37286b100e2))) (q (q (w 0x16c423f809c8183 0x38c043816281c7 0x2d406080e381ce 0x2d2442940b580e2) (w 0x1c408a80b5107e 0x16c4040808680e3 0x1f4069408188fe 0x11dc08d407d8b62)) (q (w 0x2d603881ea810f 0x10a4445802100c5 0x1c405a816b0fc6 0x34e214888a8183) (w 0x30402a87e30102 0x1c603887e3016a 0x2d649b80c300a5 0x2d444c80191139))))) (q (q (q (q (w 0x1c42bd86df12ba 0x311a05ac1eb009e 0xb9404b8311053e 0x30600685b504fe) (w 0x2e6c19e868d0b51 0x221c23f8b4f081a 0x16d445287df0852 0x2d403886e50d62)) (q (w 0x1634230805e8187 0x20fc59e84a50dc2 0x1b7c4ae8985126e 0x1c402982010af6) (w 0x1b7c4ae801880bf 0x3ae2bd80c30033 0x11a4058809b0129 0x4f42548205046a))) (q (q (w 0x19bc2108a1d116e 0x1741278301025e 0x16342288461053e 0x20a428a86e10422) (w 0x17c15680eb0fb6 0x14c1b080c30402 0x2d406082f107ea 0x1b7c4ae8985126e)) (q (w 0x17e00680710af6 0x1afc0418cb100c9 0x1094443892900a2 0x14600685b510d2) (w 0x144041c0190af5 0x2d402f80710182 0x2c7a028c05f18f2 0x210c42b8a0b03a6)))) (q (q (q (w 0xe3c109405f802a 0x12941d2894b0166 0x261441f8833167a 0xa040654095802a) (w 0x25243e740b1801a 0x30e4a488528183 0x122c02f80950106 0x257437286b10bb2)) (q (w 0xd84029846108be 0x3054228805d025e 0x1442bd86df126e 0x20b2041c0b500e2) (w 0x210c42b81df01e6 0x129410888b681d7 0xc04429881d0842 0x3ac04a82ad1292))) (q (q (w 0xd8402e812f0106 0x1ac42ec80b50916 0x261436e88c90dca 0x118422f845112ba) (w 0x15ec36f8937182a 0x20e029807100a2 0x15ec36f893700bd 0x64061405f80e2)) (q (w 0x1b7c49b805f01a2 0x6604180510af6 0x17e41f8af7164d 0x8c2528421116d) (w 0x84412c830110a6 0x17c15680c11292 0x3ac28a858d10de 0x114422f84610032)))))) (q (q (q (q (q (w 0x1ac44648985182a 0x1b9436e895d126e 0x2d4029857b0dbe 0x4aa00cc07100a2) (w 0x31c1fe8ab5018a 0x76a011c00d1252 0x5ea028c0710032 0x35ec43a8877077e)) (q (w 0x2f44293845108b6 0x1b7c49b85b500a6 0x2d402880e70af6 0x21e2028c0710032) (w 0x116c4ce88371292 0x15ec36f8937182a 0x64038805300a2 0x1460f988428033))) (q (q (w 0x1ffc418815f1205 0x1acc2a081710c8e 0x16a4559805b0a96 0x2bc64d833d03ca) (w 0x22a44948add081a 0x17e00685b508fe 0x17e02f843510f9 0x1b943588a630985)) (q (w 0x103419e8a31094a 0x17c42d847f1166 0x1c442388a9016a 0x1f8c02a80190fc6) (w 0x643f180d30032 0x15aa02ac1f70033 0xee006803b13a6 0x6402a85bd02ee)))) (q (q (q (w 0x267422d8d5280bf 0x42c4cf849c80e3 0x25b40df81bd05de 0x1840aa856d02d2) (w 0x17c29e85b104be 0x64270805507b2 0x1646234055801a 0x1d41c3805b15fa)) (q (w 0x2e3c65b819116aa 0x5d413f8b7d12f6 0x5dc00681690f8a 0x17e02d854080b3) (w 0x34131835706fd 0x149c228855080c3 0x15ec36f893700c2 0x5dc00c805500b2))) (q (q (w 0x145458f40598032 0x22c0178bf080c3 0x1d602c801900a6 0x282c06084291099) (w 0x64045802f00ea 0x1b7c49b8c9900a6 0x15402c81150af6 0x21240cc884a80ab)) (q (w 0x163450180a3054a 0x264408a895d126e 0x344e9809080b3 0x10c01080e480eb) (w 0x20e02a801900ea 0xa0a042c4610109 0x2844228845715ee 0x22e0418053022a))))) (q (q (q (q (w 0x22c048c0310085 0x20e02a80830032 0xb943e280730611 0x504204408b84fe) (w 0x208411880b30422 0x9b443b87230fde 0x116c22f895d126e 0x284468886df08c2)) (q (w 0x15402981150af6 0x18e0318a3e812b 0x441ad8b9909b9 0x1b4c57c823d0016) (w 0x15a4092853d08fe 0x18c51c400b801a 0xc4a051c08300aa 0xa7c22d822f04da))) (q (q (w 0x3408a8c471422 0x34029828b0167 0x25413f80b2816b 0x20c05180b500a6) (w 0x15402c4083801a 0x114401640558106 0x1634501895d1422 0x4542bd86df126e)) (q (w 0x5cc369402d8106 0xb402a40598a7a 0x342da808a805b 0x3455a876280ab) (w 0x1c6038858a8107 0x7aa01dc5bd0075 0x645708045005e 0x2e0402a4019805a)))) (q (q (q (w 0x209c13487d8805b 0x1f34134881a808b 0x1f6c13488288117 0x216c13d87e2812b) (w 0x63c0b380048147 0x9411782cb03f6 0x1600683a9156a 0x53c1b781fb031d)) (q (w 0x341bf8ab502ce 0x1f6c13d88528167 0xee01d8042816b 0x30e41882690fc5) (w 0x62062c5410019 0x69c4bd408b8116 0x954172806707ce 0x1d8a068c00d0032))) (q (q (w 0x342a0805b0536 0x34e00c825514aa 0x39a075c00d01a2 0x4da068c0eb01a2) (w 0x305c00c40eb88fe 0xa1c06d803281e7 0x19b429682c9075a 0xfc4199816d0cd6)) (q (w 0x8441c489f107e6 0x184c3e583a501ee 0x1abc6b485d91916 0x1bbc49b801d0876) (w 0x10dc4b886f50dee 0x11422b8039039a 0x129404583f500a6 0x6406880c30a2a))))))))) (q (q (q (q (q (q (q (w 0x4da00ec00d080e 0x16d423f8ab500be 0x84a00ec00d003a 0x117c156805d025e) (w 0x2d14377845108c2 0x1f541f589f113ba 0x14c00c82690422 0x2ecc07980150a2a)) (q (w 0x22c4f384a5003a 0x6400d80950186 0x39200dc0d10302 0x6c03a894101c2) (w 0x13c00dc00d01a6 0x6c0258062803b 0x27540d7401d803a 0x162c0bb84350dea))) (q (q (w 0x22c00e89e70a2a 0x6c520845b07ca 0x14c00c80d10186 0x7603d87628037) (w 0x2b74137806f06e9 0x743b180c702e2 0x99c4bd803f04aa 0x7600680190036)) (q (w 0xf4c073817106ed 0x3c45c582c306de 0x25c03783170622 0x16d4092802d00e6) (w 0xb9401f8255003a 0x3400d801904ce 0x10a019c0e5003b 0x3c4161816301d6)))) (q (q (q (w 0x49404b83170622 0x95400e80330b6a 0x6c00c826705ca 0xf244bf401b801a) (w 0x7630b8683029a 0x19c0bf81a70499 0xce0068add036a 0x941b7873d03d1)) (q (w 0x20c2d883d901d2 0x7e412a80330ec6 0x3400c801b008e 0x3940028042808b) (w 0x11c0fc8255008a 0x13a002c0190036 0x6c002804581c6 0x6c0518018800b))) (q (q (w 0x3e00d800e80bf 0x90c10c855301bd 0x9ec3ea83eb168a 0x1a946458613001e) (w 0x1bdc377801f0636 0x30544b8806d0dea 0xdbc2288bff0352 0x2c7c252837f004a)) (q (w 0x1d8c0418bf100c2 0x5a401980b50196 0x140c0805306c2 0x7e412a83f500be) (w 0x5400c801b008e 0x5bc05a400f801a 0x17f41b2822f0376 0x1f7c060802503a2))))) (q (q (q (q (w 0x2ad40e980230f9a 0x2640728043087a 0x17c002800f0082 0x6c02381f904aa) (w 0x3e00a800d0032 0xcac121826b0039 0x252c59b83a507ca 0x1f343e984a514fa)) (q (w 0x1a9435785d90e0e 0x122c1b0827b016a 0x5dc37a86f70dde 0x1c402781630522) (w 0x1400780510a2a 0x6c0fc818100a6 0x1600a805f0032 0x32007c2810019))) (q (q (w 0x54400640198516 0x76161800c8037 0x3200fc2330019 0x8ac0064023846a) (w 0x146054800c809f 0x3202fc27f0019 0x25ec00640619256 0x19e0bf800c80c7)) (q (w 0x32038c73d0019 0x2ffc006407397e6 0x22e619800c8107 0x3204ac3070019) (w 0x5c40064099834a 0x2a665b800c8147 0x3205acd450019 0x5410940c1924e)))) (q (q (q (w 0x30e19c800c802b 0x32065cab50019 0x8e400640d195de 0x25e04b800c81a7) (w 0x32036c06d0019 0x49400640df832a 0x38e3e2800c81c3 0x32074c1690019)) (q (w 0x764006406580ca 0x36149800c81d7 0x332052c0050149 0x2c5450540cd800a) (w 0xa7c01140f1814a 0x6406880c08047 0xe2c34a84468183 0x922068cae90c12))) (q (q (w 0x10840a08001033e 0xec4337867901a2 0x35c0af8265010e 0x16a423884890182) (w 0x40c29585370a72 0x16cc03f80bd095a 0x62405d8329080e 0x115c04483f500f6)) (q (w 0x3f41b08053019e 0x29400280cd15ba 0x16c66180c28003 0x3060ff84ef018a) (w 0xb6c35b80a704f9 0x1ab404383f307e2 0x27e413289f711b2 0x406080d702be)))))) (q (q (q (q (q (w 0x2f4256810300a6 0x2ec19485b300fe 0x33c044807b0312 0x4da000c0e5000a) (w 0x11fc06280cb00b6 0x62d980010042 0x62400082730119 0x12b4081805300f6)) (q (w 0x294002807f017a 0x1ac010c0690003 0x624574405b8002 0x109c0508037064a) (w 0x40c044805b007e 0xfac03f80bd095a 0x38402980010126 0x240a01bc0050042))) (q (q (w 0x2ec194818905be 0x2e40af8265000a 0xd4025808901ae 0x8407080bb006e) (w 0x14c000809307d6 0x1403f80bd095a 0x8600780328003 0x2fc06a403381ca)) (q (w 0x100c1c5809b089a 0x17fc33784210872 0xc9408083b10306 0x9dc09182d30dda) (w 0x25e4044877d0282 0x1a94203803301ae 0x184c32886f50c06 0x29c37d85d70dde)))) (q (q (q (w 0x115c2c586f70d76 0x14c03f80bd019e 0xa9411b83f50206 0x33400080c90652) (w 0x612019c005014a 0x90c06d80dd0a72 0xfac4c384650702 0xcc04981a10056)) (q (w 0x1bbc30984ad0652 0x162c37b86bb014e 0x1fc05e80cf08ae 0x334002810300a6) (w 0x674047402b814a 0xa5c06c819b033e 0x64c15282d10c1e 0x194425683290312))) (q (q (w 0x1aec05386ef0c26 0x1fc22b858b0dee 0x1405280cd0176 0x32400280cf00a6) (w 0x401580bd0206 0xae0008045000a 0x11c02488d70099 0x2bc040807d0176)) (q (w 0x1fc05e84ad1252 0xac19480010192 0x2740c94033800a 0x2342c683e50dde) (w 0x12b408180530066 0xa9423f807f017a 0x32401585b10652 0xce05280050002))))) (q (q (q (q (w 0x23ec05b81650209 0x277435086a9042e 0xd0c1f584ad12f2 0x157c05a4035814a) (w 0x15bc1658261004e 0x22c04180f5039e 0x2840208035027a 0x604007800d0166)) (q (w 0x40c05e805300fe 0x24c01580010192 0xca411b80890066 0x4077400d800a) (w 0x114412e802b0b62 0x1404480330126 0x2841a18104804f 0x6c0fd80710866))) (q (q (w 0x60400685fd08ce 0x1abc11b802b0b62 0xfac37782430dea 0xcc04986fb016e) (w 0x1bdc35d80a70112 0xca415280270b26 0x1fc05e80010192 0x294002810300a6)) (q (w 0x36408f80ec801b 0xed420182290136 0x6dc3bc8b6b064a 0x864053800d01ae) (w 0x182435d8243016e 0x1bbc37d86a50d5e 0x9c2c986f50dee 0x12b40818329054a)))) (q (q (q (w 0x4064807f017a 0x14c019809307d6 0x3605280050112 0x11c05c80070651) (w 0x12b4044800d0176 0x4064807f017a 0x14c019809307d6 0x601980e7000a)) (q (w 0x2a2003c0690476 0x17c089817516aa 0x1494075806301c6 0x36000853d01a6) (w 0x6e00080590475 0x1a4009825f0085 0x3600d800d0002 0x1cc04a87370809))) (q (q (w 0x12e43bc813d064a 0x16cc08180bd0a7a 0x4e002817d0002 0x33c081806d0406) (w 0x6e052800500a6 0x294418b804f0629 0x4f4011402780a2 0x189c37b81870b26)) (q (w 0x9c00986a90d4e 0x2e640bc81d71746 0xf400d8bad02ae 0x115c03486d50142) (w 0x40c29e8053019e 0x1d406b82650b66 0x22400680bb0002 0xea009c005014a))))))) (q (q (q (q (q (q (w 0x1d4009800b8016 0x94c19440138002 0x14c044801b819e 0x3400980c90176) (w 0x192011c0a5000a 0xbc49486d31966 0x62416881a30126 0x32402380230652)) (q (w 0x14f402980890026 0x3405d817d0002 0x2c0034013800a 0x1e00080131276) (w 0x14064801b00a5 0x444008400b814a 0x68c04989290da6 0x2c194818905a2))) (q (q (w 0x35c13280070192 0x3405d80131276 0x224029853d02fa 0xdea003c0050002) (w 0x5f41948189163a 0x2005c005014a 0x2b2000c00702ee 0x15a003c001000a)) (q (w 0x14c06784570312 0x1c05280050a2a 0x35ac18e8244801b 0x24f44b883c1078a) (w 0x33c22b815d0f32 0x1406680a5000e 0x4e4ac80c48023 0x66c19880850029)))) (q (q (q (w 0x277457489f50dde 0xf943568193052a 0x624009808d0006 0x8405d80110652) (w 0x12b40dc805306c2 0x101c03f80bd0a5a 0x400280a50302 0x2d7400f4003800e)) (q (w 0x5c0ea80250d7e 0x33c2da847f02c6 0x6400180a108da 0x2f429681b900a6) (w 0x1c002800100fe 0xc940a24003814a 0x115c3cc8971077e 0x12b40dc8053019e))) (q (q (w 0x403f80bd0a5a 0x2a440028007014a 0xc03180c70146 0x5041f9811c8023) (w 0xca44bc808517f6 0x1ab44ae89370d6e 0x14c00880bb13f2 0x2f429684ad0372)) (q (w 0x1400180d700fe 0x4600080a5000e 0x17c17280970621 0x72a009c0010b6a) (w 0x7400980bb04ca 0x10340578137067a 0x2240b1892903aa 0x33c2da847f0652))))) (q (q (q (q (w 0x35c00880a108da 0x14b40dc80530006 0x4002807f017a 0x472001c0a5000e) (w 0x2b8c0428219042e 0x56c35689370d6e 0x6e4071832902ae 0x1fc05e852d095a)) (q (w 0x14c001809307d6 0x1c00080a5000a 0x1e041be80148023 0x1ae40cf819b010a) (w 0x182414a89dd0dde 0x6e419481890326 0x1fc05e852d095a 0x14c001809307d6))) (q (q (w 0x1405280070022 0x2cd2009c1810002 0x1c00280bb0312 0x5400980d6802b) (w 0xc04983eb0022 0x1403f80bd00a6 0x4601080688007 0x22009c2eb00cd)) (q (w 0x4c007811905da 0x17641d281848013 0x32a405b831b0d5e 0x1bdc37d8219042e) (w 0xa7c194806d0dea 0x264041858b168a 0x1741b7802508a2 0x145400180c90196)))) (q (q (q (w 0xfac007807f094a 0x2c404480530126 0x1400380110012 0x4400480e7014a) (w 0x3e29680bc8013 0xc942ec8d5f06f1 0x3244a480f10dee 0x1405280070a2a)) (q (w 0x1bc03f84a50652 0x2406b8003007e 0x2f2004c001000a 0x28403f80cf02b2) (w 0x29400380050012 0x37c01480428023 0x4400480790082 0x1da004c0010026))) (q (q (w 0x294003808d0296 0x3c5cf4011800a 0x35c28a80c90652 0x14001807f0012) (w 0xf32004c0a5000e 0x23dc1d282970262 0x1a9435785d90ca2 0x1bd437b86ef1952)) (q (w 0xa94168860f0156 0x1fc19481891292 0x2405d80030192 0x1c06680530a2a) (w 0x292001c005014a 0xa004c0070a2a 0x1405e400f82ee 0xbc08380928027)))))) (q (q (q (q (q (w 0x14029800902fa 0x404840158006 0xb40c480150006 0xe44d780cf08a2) (w 0x29402980130006 0x5e0008005000e 0x401782c704e1 0xb403440198006)) (q (w 0x18240c480010006 0x140be809307d6 0xc4072401b80a6 0x1de4192801b0032) (w 0x5c37a86a50a56 0xc00080130012 0x33c22b8970802f 0x5f400c802f064a))) (q (q (w 0x1400380a500a6 0x252419440198006 0x1405280170192 0xe3412c401b800e) (w 0x7b43d083b50d12 0x35c13b80b7042a 0xca400580e90112 0x5c06485310a5e)) (q (w 0x1bdc2ec809307d6 0x1a943bc86fb0bae 0x14ac00c801b0dea 0x2400380a5019a) (w 0xc00280530026 0x7600281348037 0xea452581750275 0x6a4234860f0176)))) (q (q (q (w 0x4bc4bc85fd027a 0xc9c03286a507fa 0xd6437a8325065a 0xca4206894901e2) (w 0x5f400e80cf08fe 0x29400280030142 0x4c02980cd0012 0x6c021801d800e)) (q (w 0x3c00280170192 0x4e40a380d6801f 0xca40c4821901d2 0x33402980050266) (w 0x152400c40178006 0x27a00cc003171e 0x334003805308ee 0x33a00dc013014a))) (q (q (w 0xca4232801b005e 0x3c0be86ef07ca 0x64046845b0a4e 0x4c00180cd000a) (w 0x6605280530012 0x33c018801d0191 0x64050846d0022 0xc000800f02fa)) (q (w 0x294003800500a6 0xad46a540118012 0x2a406781a1066a 0x18402f80550512) (w 0x24c1f580e905ca 0x2405280530022 0x600080050006 0x345a284510029))))) (q (q (q (w 0xfac0be80010312 0x29400480110126 0x2a000c053000a 0x3245cf80d701d2) (w 0xfac00783290002 0x1400180110126 0x14c0048007014a 0x24c00b82728003)) (q (w 0x25c43cc838d0022 0x724377861302fa 0x25e42ec8c3711d6 0x1bdc35d86f50d4a) (w 0x4046845b0a4e 0x240528053001e 0x600380050026 0x80110085))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475975 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4048,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1210,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3433⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4124,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1403,Z2415,Z3670⟩,⟨(R u7 Z695 7),Z1619,(R Z2722 u61 61),Z3898⟩,⟨Z951,Z1869,(R (R Z3100 u122 122) u123 123),Z3974⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4066,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1280,(R u44 Z2229 44),Z3509⟩,⟨⟨Z433,(R Z4145 u126 126),Z433,Z433⟩,Z1482,(R Z2486 u108 108),Z3775⟩,⟨Z755,(R u65 Z1670 65),(R u50 Z2771 50),Z3916⟩,⟨(R Z1025 u5 5),(R u70 Z1950 70),(R u127 (R u125 Z3251 125) 127),Z3992⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4085 u93 93) u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,(R Z1346 u59 59),Z2287,Z3568⟩,⟨Z512,Z1505,Z2594,Z3825⟩,⟨(R u50 Z849 50),Z1752,Z2839,Z3934⟩,⟨(R u70 Z1102 70),Z2019,Z3318,Z4010⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4104 u109 109),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1381,Z2339,Z3615⟩,⟨Z633,Z1565,Z2679,Z3860⟩,⟨Z913,Z1799,Z2892,Z3955⟩,⟨Z1158,Z2063,Z3376,(R Z4029 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4052,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1220 57),(R Z2196 u59 59),Z3456⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4129,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1410,(R u127 Z2427 127),Z3696⟩,⟨(R u71 Z717 71),Z1626,Z2755,(R Z3904 u76 76)⟩,⟨(R Z976 u52 52),Z1905,Z3178,(R Z3980 u76 76)⟩⟩,⟨⟨⟨Z88,Z4071,Z88,Z88⟩,(R Z1295 u58 58),(R u44 Z2233 44),Z3517⟩,⟨⟨Z466,(R Z4156 u126 126),Z466,Z466⟩,Z1487,(R u57 (R u50 Z2496 50) 57),Z3783⟩,⟨Z781,(R u50 Z1699 50),(R (R (R Z2804 u114 114) u117 117) u126 126),Z3920⟩,⟨Z1057,(R u7 Z1968 7),(R u127 (R Z3262 u123 123) 127),Z3996⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4090,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1365,(R Z2299 u61 61),Z3574⟩,⟨(R Z521 u76 76),(R (R Z1530 u93 93) u126 126),(R (R Z2619 u52 52) u59 59),Z3829⟩,⟨(R u50 Z860 50),Z1768,(R u127 Z2850 127),(R Z3943 u76 76)⟩,⟨(R u7 Z1113 7),Z2033,Z3323,(R Z4016 u76 76)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4109,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1385,Z2368,Z3620⟩,⟨(R u6 Z650 6),(R u127 Z1570 127),Z2683,Z3864⟩,⟨Z928,Z1826,Z2907,Z3960⟩,⟨Z1174,(R u57 Z2074 57),Z3384,(R Z4034 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1229 57),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3470⟩,⟨⟨(R u1 Z377 1),(R (R Z4135 u109 109) u117 117),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1419,Z2464,Z3733⟩,⟨(R u71 Z729 71),Z1635,(R u50 Z2759 50),Z3908⟩,⟨Z999,(R u6 Z1923 6),(R (R Z3182 u61 61) u64 64),Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4075 u126 126),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1318 u89 89) u122 122),(R u44 Z2237 44),Z3531⟩,⟨⟨Z477,Z4162,Z477,Z477⟩,Z1492,(R u57 Z2503 57),Z3789⟩,⟨(R u1 Z798 1),(R u50 Z1710 50),Z2810,Z3924⟩,⟨(R u6 Z1073 6),(R u71 Z1991 71),(R u127 Z3298 127),Z4000⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4094,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1373 u123 123),Z2329,Z3589⟩,⟨(R u44 Z534 44),Z1535,Z2630,Z3835⟩,⟨Z882,Z1778,(R (R Z2881 u52 52) u64 64),Z3947⟩,⟨(R u7 Z1124 7),Z2045,Z3331,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4114 u109 109),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1389,Z2382,Z3639⟩,⟨(R u70 Z673 70),Z1587,Z2693,Z3874⟩,⟨Z935,(R Z1847 u108 108),(R u57 Z2926 57),Z3964⟩,⟨Z1186,(R u57 Z2081 57),Z3390,Z4038⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4061 u126 126),Z35,Z35⟩,(R u57 Z1235 57),(R u44 Z2225 44),Z3491⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4141,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1451 u61 61),(R Z2482 u108 108),Z3746⟩,⟨Z745,Z1639,(R u50 Z2766 50),(R Z3912 u93 93)⟩,⟨Z1004,(R u70 Z1944 70),(R u127 (R u125 Z3240 125) 127),(R Z3988 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4080 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1339,(R u44 Z2241 44),Z3550⟩,⟨Z484,Z1497,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3805⟩,⟨(R u65 Z830 65),Z1730,Z2819,(R Z3930 u117 117)⟩,⟨(R u70 Z1095 70),(R u71 Z2002 71),Z3308,(R Z4006 u117 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4099,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1377,Z2333,Z3602⟩,⟨Z590,Z1540,(R (R Z2644 u113 113) u123 123),Z3841⟩,⟨Z902,Z1786,(R (R Z2885 u52 52) u64 64),(R Z3951 u93 93)⟩,⟨(R u71 Z1146 71),Z2054,Z3341,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4119,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1393,Z2393,Z3645⟩,⟨(R u70 Z679 70),(R Z1613 u64 64),(R Z2697 u114 114),Z3878⟩,⟨Z945,(R Z1851 u108 108),Z3052,(R Z3970 u117 117)⟩,⟨Z1200,(R u44 Z2132 44),Z3415,(R Z4043 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4049 u93 93),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1212,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3434⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4126,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1405,(R u127 Z2416 127),Z3689⟩,⟨(R u7 Z697 7),Z1620,(R Z2725 u61 61),Z3901⟩,⟨Z963,(R Z1874 u5 5),(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z3975 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4067,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1291 u58 58),(R u44 Z2230 44),Z3510⟩,⟨⟨Z437,(R Z4153 u117 117),Z437,Z437⟩,Z1483,(R Z2487 u108 108),Z3776⟩,⟨Z758,(R (R Z1687 u105 105) u113 113),Z2777,Z3917⟩,⟨(R Z1027 u5 5),(R u70 Z1951 70),(R u127 (R u125 Z3252 125) 127),Z3993⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4086 u93 93),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1353,Z2291,Z3569⟩,⟨Z513,Z1518,(R (R Z2615 u52 52) u59 59),Z3826⟩,⟨(R u50 Z854 50),Z1754,(R u127 Z2840 127),(R Z3935 u126 126)⟩,⟨(R u70 Z1103 70),Z2023,Z3319,(R Z4011 u126 126)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4105,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1382,Z2341,Z3616⟩,⟨(R u6 Z644 6),Z1566,Z2680,Z3861⟩,⟨Z916,Z1800,Z2895,Z3956⟩,⟨Z1163,(R u57 Z2067 57),Z3378,(R (R Z4030 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4053,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1223 57),Z2214,Z3458⟩,⟨⟨(R u1 Z370 1),(R Z4130 u126 126),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1412,Z2435,Z3708⟩,⟨(R u71 Z720 71),Z1627,Z2756,Z3905⟩,⟨(R Z977 u52 52),(R u6 Z1912 6),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3981⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4072 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1307,(R u44 Z2234 44),Z3519⟩,⟨⟨(R Z468 u76 76),(R Z4158 u117 117),(R Z468 u76 76),(R Z468 u76 76)⟩,Z1488,(R u57 (R u50 Z2497 50) 57),Z3784⟩,⟨(R Z786 u76 76),(R u50 Z1701 50),Z2806,(R Z3921 u109 109)⟩,⟨(R u6 Z1060 6),(R u7 Z1973 7),(R u127 Z3295 127),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4091,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1370 u89 89) u123 123),(R Z2300 u61 61),Z3575⟩,⟨(R Z522 u76 76),(R (R Z1531 u93 93) u126 126),(R Z2620 u59 59),Z3830⟩,⟨(R u50 Z863 50),Z1774,(R Z2855 u117 117),(R Z3944 u76 76)⟩,⟨(R u7 Z1116 7),Z2039,Z3325,(R Z4017 u76 76)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4110,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1386,(R (R Z2379 u109 109) u126 126),Z3632⟩,⟨(R u6 Z653 6),(R u127 Z1578 127),Z2690,Z3866⟩,⟨Z929,Z1828,Z2909,(R Z3961 u109 109)⟩,⟨Z1178,(R u57 Z2076 57),Z3385,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4058 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1231 57),(R (R Z2221 u108 108) u123 123),Z3477⟩,⟨⟨(R u1 Z379 1),(R Z4136 u109 109),(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1422 u76 76),Z2465,Z3735⟩,⟨(R u71 Z730 71),Z1636,(R u50 Z2760 50),Z3909⟩,⟨Z1000,(R u6 Z1924 6),(R (R Z3183 u58 58) u61 61),Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4077 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1319 u89 89) u122 122),(R u44 Z2238 44),Z3545⟩,⟨⟨Z478,(R Z4163 u126 126),Z478,Z478⟩,Z1493,(R u57 Z2505 57),Z3792⟩,⟨(R u1 Z800 1),Z1715,Z2812,Z3927⟩,⟨(R u6 Z1074 6),(R u71 Z1993 71),(R u127 Z3299 127),Z4003⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4096,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1374 u89 89) u123 123),Z2330,Z3591⟩,⟨(R u44 Z540 44),Z1536,Z2639,Z3837⟩,⟨(R Z894 u114 114),Z1780,(R Z2882 u52 52),Z3948⟩,⟨(R u7 Z1127 7),Z2048,Z3333,(R Z4021 u76 76)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4115,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1390,Z2383,Z3641⟩,⟨(R u70 Z674 70),(R Z1609 u64 64),(R Z2694 u114 114),Z3875⟩,⟨Z937,Z1848,(R u57 Z2927 57),Z3967⟩,⟨Z1187,(R u57 Z2083 57),Z3403,(R Z4039 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4063 u93 93),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1269,(R u44 Z2226 44),Z3495⟩,⟨⟨Z421,(R Z4142 u117 117),Z421,Z421⟩,(R Z1452 u61 61),(R Z2483 u108 108),Z3756⟩,⟨Z746,Z1640,Z2767,Z3913⟩,⟨Z1013,(R u70 Z1946 70),(R u127 (R u125 Z3241 125) 127),Z3989⟩⟩,⟨⟨⟨Z141,(R (R Z4081 u93 93) u109 109),Z141,Z141⟩,Z1343,(R u44 Z2242 44),Z3563⟩,⟨Z493,Z1499,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3806⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1742 u114 114),(R Z2832 u63 63),Z3931⟩,⟨(R u70 Z1097 70),(R u71 Z2003 71),Z3309,Z4007⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4100 u126 126),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1378,Z2335,Z3610⟩,⟨Z596,Z1545,(R Z2645 u123 123),Z3854⟩,⟨Z903,Z1789,Z2886,(R Z3952 u93 93)⟩,⟨(R u71 Z1153 71),Z2059,Z3372,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4120,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1394,Z2395,Z3651⟩,⟨Z686,Z1614,Z2704,Z3879⟩,⟨Z947,Z1852,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3971⟩,⟨Z1202,(R Z2142 u58 58),Z3417,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4050,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1213,(R (R Z2168 u105 105) u122 122),Z3437⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4127 u117 117),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1406,(R u127 Z2418 127),Z3690⟩,⟨(R u7 Z703 7),Z1621,Z2753,Z3902⟩,⟨(R Z973 u52 52),(R Z1875 u5 5),(R (R (R Z3102 u108 108) u122 122) u123 123),(R Z3976 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4068 u109 109),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1292 u58 58),(R u44 Z2231 44),Z3512⟩,⟨⟨Z443,Z4154,Z443,Z443⟩,Z1485,(R u57 (R u50 Z2490 50) 57),Z3778⟩,⟨Z761,Z1693,(R (R (R Z2800 u114 114) u117 117) u126 126),Z3918⟩,⟨Z1031,(R u7 Z1965 7),(R u127 (R u125 Z3253 125) 127),Z3994⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4087 u93 93),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1354,Z2294,Z3570⟩,⟨Z516,Z1519,(R (R Z2616 u52 52) u59 59),Z3827⟩,⟨Z856,Z1760,(R u127 Z2841 127),(R Z3936 u126 126)⟩,⟨Z1105,Z2025,Z3320,(R Z4012 u126 126)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4107,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1383,Z2351,Z3617⟩,⟨(R u6 Z647 6),(R u127 Z1567 127),Z2681,Z3862⟩,⟨Z919,(R u44 Z1804 44),Z2897,Z3958⟩,⟨Z1168,(R u57 Z2070 57),Z3380,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4054 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1225 57),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3463⟩,⟨⟨(R u1 Z373 1),(R Z4132 u109 109),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1414,Z2444,Z3716⟩,⟨(R u71 Z721 71),Z1629,Z2757,Z3906⟩,⟨Z978,(R u6 Z1918 6),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4073,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1312,(R u44 Z2235 44),Z3521⟩,⟨⟨(R Z469 u76 76),(R Z4159 u117 117),(R Z469 u76 76),(R Z469 u76 76)⟩,Z1490,(R u57 Z2499 57),Z3786⟩,⟨(R Z787 u76 76),(R u50 Z1705 50),Z2807,(R Z3922 u109 109)⟩,⟨(R u6 Z1063 6),(R u7 Z1977 7),(R u127 Z3296 127),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4092,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1371 u89 89) u123 123),(R Z2301 u61 61),Z3577⟩,⟨Z528,(R (R Z1532 u93 93) u126 126),Z2626,Z3832⟩,⟨Z866,Z1775,Z2859,Z3945⟩,⟨(R u7 Z1118 7),Z2042,Z3327,(R (R Z4018 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4111 u126 126),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1387,(R (R Z2380 u109 109) u126 126),Z3633⟩,⟨Z656,(R u127 Z1579 127),Z2691,Z3868⟩,⟨Z931,Z1829,Z2910,(R Z3962 u109 109)⟩,⟨Z1181,(R u57 Z2078 57),Z3386,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4059,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1232 57),(R (R Z2222 u105 105) u123 123),Z3486⟩,⟨⟨Z391,(R Z4137 u109 109),Z391,Z391⟩,Z1430,Z2469,Z3737⟩,⟨(R u71 Z732 71),Z1637,(R u50 Z2764 50),Z3910⟩,⟨Z1001,(R u6 Z1925 6),(R (R Z3184 u58 58) u64 64),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4078 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1320 u89 89) u122 122),(R u44 Z2239 44),Z3546⟩,⟨⟨Z480,(R Z4165 u126 126),Z480,Z480⟩,Z1494,(R u57 Z2506 57),Z3801⟩,⟨Z814,Z1721,Z2813,Z3928⟩,⟨(R u6 Z1077 6),(R u71 Z1994 71),(R u127 Z3300 127),Z4004⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4097 u117 117),(R u70 Z276 70),(R u70 Z276 70)⟩,Z1375,Z2331,Z3593⟩,⟨Z548,Z1537,(R (R Z2641 u113 113) u123 123),Z3839⟩,⟨(R Z896 u114 114),Z1783,(R Z2883 u64 64),Z3949⟩,⟨(R u7 Z1129 7),Z2049,Z3335,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4117,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1391,Z2384,Z3642⟩,⟨(R u70 Z676 70),(R Z1610 u64 64),(R Z2695 u114 114),Z3876⟩,⟨Z939,(R Z1849 u108 108),(R u57 Z2928 57),Z3968⟩,⟨Z1196,Z2117,Z3408,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4064,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1271,(R u44 Z2227 44),Z3501⟩,⟨⟨Z424,Z4143,Z424,Z424⟩,(R Z1453 u61 61),(R Z2484 u108 108),Z3762⟩,⟨Z749,(R u1 Z1644 1),Z2768,Z3914⟩,⟨Z1019,(R u70 Z1947 70),(R u127 Z3245 127),Z3990⟩⟩,⟨⟨⟨Z161,(R Z4082 u93 93),Z161,Z161⟩,(R Z1344 u59 59),(R u44 Z2243 44),Z3564⟩,⟨Z496,Z1500,(R (R u50 Z2566 50) u58 58),Z3817⟩,⟨Z845,Z1746,(R u127 Z2837 127),Z3932⟩,⟨(R u70 Z1099 70),(R u71 Z2004 71),Z3310,Z4008⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4102,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1379,Z2336,Z3613⟩,⟨Z599,Z1546,(R (R Z2646 u113 113) u123 123),Z3858⟩,⟨Z905,Z1794,Z2888,Z3953⟩,⟨(R u71 Z1155 71),Z2060,Z3373,(R (R Z4027 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4121 u126 126),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1395,Z2413,Z3661⟩,⟨(R u7 Z691 7),Z1616,Z2712,Z3881⟩,⟨Z948,Z1860,Z3096,Z3972⟩,⟨Z1204,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3424,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4051,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1214,Z2170,Z3454⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4128,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1408,(R u127 Z2425 127),Z3691⟩,⟨Z709,Z1624,(R u50 Z2754 50),(R Z3903 u76 76)⟩,⟨(R Z975 u52 52),(R (R (R Z1902 u69 69) u109 109) u117 117),(R (R Z3103 u108 108) u123 123),(R Z3979 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4069,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1293 u58 58),(R u44 Z2232 44),Z3515⟩,⟨⟨Z457,Z4155,Z457,Z457⟩,Z1486,(R u57 (R u50 Z2493 50) 57),Z3780⟩,⟨Z775,(R u50 Z1696 50),(R (R (R Z2801 u114 114) u117 117) u126 126),Z3919⟩,⟨(R (R (R Z1055 u69 69) u93 93) u117 117),(R u7 Z1967 7),(R u127 Z3257 127),Z3995⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z4088 u93 93) u126 126),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1356,(R Z2297 u61 61),Z3572⟩,⟨Z519,(R (R Z1529 u93 93) u126 126),(R (R Z2618 u52 52) u59 59),Z3828⟩,⟨(R u50 Z858 50),Z1763,(R u127 Z2849 127),Z3941⟩,⟨Z1110,Z2028,Z3321,(R Z4015 u76 76)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4108 u117 117),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1384,Z2366,Z3619⟩,⟨(R u6 Z648 6),(R u127 Z1569 127),Z2682,Z3863⟩,⟨Z926,(R u44 Z1810 44),Z2906,Z3959⟩,⟨Z1172,(R u57 Z2072 57),Z3382,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1226 57),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3467⟩,⟨⟨(R u1 Z376 1),(R Z4134 u109 109),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1416,(R Z2459 u64 64),Z3721⟩,⟨(R u71 Z726 71),Z1634,(R u50 Z2758 50),Z3907⟩,⟨Z998,(R u6 Z1920 6),(R (R (R Z3181 u58 58) u61 61) u64 64),Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4074,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1317 u89 89) u122 122),(R u44 Z2236 44),Z3524⟩,⟨⟨Z474,(R (R Z4160 u117 117) u126 126),Z474,Z474⟩,Z1491,(R u57 Z2502 57),Z3787⟩,⟨Z792,(R u50 Z1707 50),Z2809,Z3923⟩,⟨(R u6 Z1069 6),(R u7 Z1978 7),(R u127 Z3297 127),Z3999⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4093 u109 109),(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1372 u89 89) u123 123),(R Z2302 u61 61),Z3579⟩,⟨Z529,Z1534,Z2627,Z3833⟩,⟨Z873,Z1777,(R (R Z2880 u52 52) u64 64),Z3946⟩,⟨(R u7 Z1120 7),Z2043,Z3328,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4113,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1388,(R Z2381 u126 126),Z3635⟩,⟨(R u70 Z670 70),(R Z1581 u93 93),Z2692,Z3873⟩,⟨Z933,Z1831,Z2911,Z3963⟩,⟨Z1184,(R u57 Z2080 57),Z3388,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4060,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1234 57),(R u44 Z2224 44),Z3488⟩,⟨⟨(R u65 Z396 65),(R (R Z4138 u109 109) u126 126),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1450 u61 61),Z2470,Z3739⟩,⟨Z742,Z1638,(R u50 Z2765 50),(R Z3911 u93 93)⟩,⟨Z1003,(R u70 Z1940 70),(R u127 (R u125 Z3239 125) 127),(R Z3987 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4079 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1322,(R u44 Z2240 44),Z3547⟩,⟨Z481,Z1496,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3803⟩,⟨(R u65 Z821 65),Z1724,Z2818,(R Z3929 u117 117)⟩,⟨Z1079,(R u71 Z2000 71),Z3307,(R Z4005 u117 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4098,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1376,Z2332,Z3596⟩,⟨Z584,Z1539,(R (R Z2642 u113 113) u123 123),Z3840⟩,⟨Z898,Z1784,(R (R Z2884 u52 52) u64 64),Z3950⟩,⟨(R u71 Z1142 71),Z2051,Z3339,(R (R Z4023 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4118 u117 117),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1392,Z2386,Z3644⟩,⟨(R u70 Z677 70),(R Z1612 u64 64),(R Z2696 u114 114),Z3877⟩,⟨Z942,(R Z1850 u108 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z3969 u117 117)⟩,⟨Z1198,(R u44 Z2128 44),Z3413,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4065,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1274,(R u44 Z2228 44),Z3508⟩,⟨⟨Z428,Z4144,Z428,Z428⟩,Z1481,Z2485,Z3763⟩,⟨Z751,(R u1 Z1647 1),(R u50 Z2770 50),Z3915⟩,⟨Z1022,(R u70 Z1949 70),(R u127 Z3247 127),Z3991⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4084 u93 93),(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1345 u59 59),Z2278,Z3566⟩,⟨Z500,Z1502,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3823⟩,⟨Z847,Z1749,Z2838,Z3933⟩,⟨(R u70 Z1100 70),Z2011,Z3317,Z4009⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4103,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1380,Z2337,Z3614⟩,⟨(R (R (R Z630 u69 69) u93 93) u109 109),(R Z1558 u63 63),Z2678,Z3859⟩,⟨Z907,Z1795,Z2891,Z3954⟩,⟨(R u71 Z1156 71),Z2061,Z3375,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4123 u109 109),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1402,(R u127 Z2414 127),Z3663⟩,⟨(R u7 Z694 7),Z1618,(R Z2721 u61 61),Z3897⟩,⟨Z950,Z1866,(R (R (R Z3099 u108 108) u122 122) u123 123),Z3973⟩,⟨Z1207,(R (R Z2165 u105 105) u108 108),Z3425,(R Z4046 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
