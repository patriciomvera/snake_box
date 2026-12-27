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
private def s2456925 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13422362641) (lf 155653) (lf 155653)) (lf 3020251173) (lf 7449862223) (lf 8120901689)) (node (node (lf 1433735) (lf 126456051843126) (lf 1433735) (lf 1433735)) (lf 103915996995749) (lf 999917878962176198) (lf 3244321)) (node (lf 48930482233367) (lf 12685107357) (lf 53332690001999) (lf 3359067)) (node (lf 88521290514576) (lf 118210990497987) (lf 991273) (lf 12214255621))) (node (node (node (lf 1597603) (lf 1187964) (lf 1597603) (lf 1597603)) (lf 3154468903) (lf 14027448525) (lf 1711436586065559612)) (node (node (lf 1812127763) (lf 119860189937736) (lf 1812127763) (lf 1812127763)) (lf 11437260579116744491030) (lf 53332287332377) (lf 3522869)) (node (lf 120407194820755) (lf 12819325087) (lf 53332690051105) (lf 3178857)) (node (lf 29140078370853) (lf 972891882211819716) (lf 1071986469458690250) (lf 15704342533))) (node (node (node (lf 1237127) (lf 1032216) (lf 1237127) (lf 1237127)) (lf 11879686313) (lf 14698586323) (lf 3514795)) (node (node (lf 46732801155093) (lf 14362083414) (lf 46732801155093) (lf 46732801155093)) (lf 66524279021593) (lf 104576584825608357357895706) (lf 3547567)) (node (lf 14832345243) (lf 5033730115) (lf 15772475619) (lf 3424633)) (node (lf 127005875314855) (lf 129207314800843) (lf 69826438324303) (lf 12482723847))) (node (node (node (lf 1679493) (lf 109963242962996) (lf 1679493) (lf 1679493)) (lf 12550856883) (lf 134705007239381) (lf 3326223)) (node (node (lf 47832446984211) (lf 1032288) (lf 47832446984211) (lf 47832446984211)) (lf 855787295844221082) (lf 68725718605853) (lf 3211601)) (node (lf 6375596055) (lf 5704851525) (lf 7449927719) (lf 3408255)) (node (lf 1400875) (lf 13758980293) (lf 130857723101360) (lf 983047)))) (node (node (node (node (lf 286739) (lf 14362001425) (lf 286739) (lf 286739)) (lf 7315234853) (lf 13893198023) (lf 8389615707)) (node (node (lf 1695919) (lf 12214845494) (lf 1695919) (lf 1695919)) (lf 103915996881045) (lf 999917328870719638) (lf 3522851)) (node (lf 84628054252196339615170568) (lf 12685058205) (lf 69825498701855) (lf 3277149)) (node (lf 6644129827) (lf 127008023060679) (lf 1925227) (lf 13422362629))) (node (node (node (lf 172037) (lf 12080021528) (lf 172037) (lf 172037)) (lf 7449468967) (lf 1728595) (lf 1720444884831944766)) (node (node (lf 10134659219) (lf 13422755912) (lf 10134659219) (lf 10134659219)) (lf 828762948696850582) (lf 66526963769417) (lf 3506487)) (node (lf 981871590655615122) (lf 105015911309471) (lf 12986944728738600452128) (lf 3211631)) (node (lf 99517413531813) (lf 972891882211803272) (lf 1071985919098699946) (lf 1015813))) (node (node (node (lf 79791760605864921497911300) (lf 109962437656616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3959857203) (lf 14430134467) (lf 3227913)) (node (node (lf 117108525670547) (lf 14362312790) (lf 117108525670547) (lf 117108525670547)) (lf 12416639145) (lf 120410684874907) (lf 3342661)) (node (lf 14832345237) (lf 6644359235) (lf 15772442787) (lf 3539321)) (node (lf 127005875364007) (lf 1679437) (lf 13503516619794991923246) (lf 14227767303))) (node (node (node (lf 918828892453732484) (lf 12080382004) (lf 918828892453732484) (lf 918828892453732484)) (lf 12550824083) (lf 9003002018649834406036) (lf 3162391)) (node (node (lf 84023517546408279781031942) (lf 15436071014) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1548349) (lf 68725987057741) (lf 3227987)) (node (lf 14966595743) (lf 117111478853827) (lf 130857387704518) (lf 57349)) (node (lf 10994736881380318609451) (lf 14832771277) (lf 811059) (lf 1032199)))) (node (node (node (node (lf 1204357) (lf 786449) (lf 1204357) (lf 1204357)) (lf 15906218155) (lf 16040714439) (lf 8523833403)) (node (node (lf 663569) (lf 119859250413626) (lf 663569) (lf 663569)) (lf 9002839869819446395028) (lf 66526426882133) (lf 3162411)) (node (lf 50031738724379) (lf 69823216705583) (lf 69825364418591) (lf 3440993)) (node (lf 11476983971) (lf 7896134315035445444742) (lf 61030076801067) (lf 14362001413))) (node (node (node (lf 1220741) (lf 14227767320) (lf 1220741) (lf 1220741)) (lf 12819226795) (lf 5704933395) (lf 3195139)) (node (node (lf 10403111059) (lf 119860995244116) (lf 10403111059) (lf 10403111059)) (lf 31339772813337) (lf 119311441764553) (lf 3391803)) (node (lf 6241361947) (lf 1564849) (lf 843875) (lf 3359091)) (node (lf 30239321546787) (lf 12175328513094859710530) (lf 68726792478765) (lf 196615))) (node (node (node (lf 368657) (lf 11275075624) (lf 368657) (lf 368657)) (lf 3691405347) (lf 1744981) (lf 3260685)) (node (node (lf 954848892909928580) (lf 128657491050586) (lf 954848892909928580) (lf 954848892909928580)) (lf 34638710399019) (lf 990912328639266970) (lf 3342663)) (node (lf 2214846491) (lf 15235326147) (lf 7315677221) (lf 3391869)) (node (lf 97318121824421) (lf 7315497035) (lf 16040911055) (lf 14630469639))) (node (node (node (lf 385055) (lf 12080611380) (lf 385055) (lf 385055)) (lf 33538930286629) (lf 1761367) (lf 3408153)) (node (node (lf 118209782210711) (lf 1015928) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860077) (lf 105180088500219139439820828) (lf 3391829)) (node (lf 14966579351) (lf 954875284410613892) (lf 130857387475110) (lf 1089553)) (node (lf 102816082649251) (lf 8707854109071898132676) (lf 2007251) (lf 11274616849)))) (node (node (node (node (lf 1335431) (lf 15704342545) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 53331750412361) (lf 68727732019261)) (node (node (lf 1712273) (lf 12483231802) (lf 1712273) (lf 1712273)) (lf 34638307680279) (lf 53332287348761) (lf 3375413)) (node (lf 120407194837147) (lf 11732412989545260630046) (lf 122610177982622) (lf 3424613)) (node (lf 1351717) (lf 5973286981) (lf 109412288176132714901618730) (lf 786437))) (node (node (node (lf 188423) (lf 15435874328) (lf 188423) (lf 188423)) (lf 16040583343) (lf 6107586627) (lf 3350935)) (node (node (lf 29138736029715) (lf 14228062292) (lf 29138736029715) (lf 29138736029715)) (lf 66524279136281) (lf 1794139) (lf 3211583)) (node (lf 6241624093) (lf 1515681) (lf 7181492323) (lf 3539315)) (node (lf 100616656707747) (lf 129206375243971) (lf 15906726061) (lf 12080021511))) (node (node (node (lf 9887797121271134814212) (lf 11275305000) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12282405043) (lf 12544200349672429731860) (lf 3211535)) (node (node (lf 47830433718291) (lf 15435874400) (lf 47830433718291) (lf 47830433718291)) (lf 94905178124558541550665770) (lf 53332555817037) (lf 3244363)) (node (lf 2080595991) (lf 1613893) (lf 7315431461) (lf 3506557)) (node (lf 792726454291169416) (lf 7315497029) (lf 1958125) (lf 15435874311))) (node (node (node (lf 1302673) (lf 116560447045686) (lf 1302673) (lf 1302673)) (lf 11363464596172608782356) (lf 12617969311018801217558) (lf 3195163)) (node (lf 963870386419851398) (lf 11658617006051033448476) (lf 121510263619740) (lf 3359063)) (node (lf 53328528793625) (lf 56630687883331) (lf 843817) (lf 11274616837)) (node (lf 837765199746654370) (lf 7449747535) (lf 1728691) (lf 12214255633))))) (node (node (node (node (node (lf 286725) (lf 13422960712) (lf 286725) (lf 286725)) (lf 4094009387) (lf 14027448523) (lf 206716306915384)) (node (node (lf 1695879) (lf 128655075131446) (lf 1695879) (lf 1695879)) (lf 99517816152213) (lf 999917878962176150) (lf 3277089)) (node (lf 48932092846103) (lf 103916399665325) (lf 69825498701911) (lf 3391835)) (node (lf 1335331) (lf 127007083520195) (lf 598057) (lf 12214902838))) (node (node (node (lf 873787397950718084) (lf 1032209) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243499) (lf 14027448521) (lf 69826438225983)) (node (node (lf 3422740499) (lf 13422559304) (lf 3422740499) (lf 3422740499)) (lf 105015642742935) (lf 66526426865737) (lf 3359031)) (node (lf 120409073901723) (lf 12819292335) (lf 53332689952801) (lf 3359083)) (node (lf 3557105701) (lf 936859236700815496) (lf 1071986469458690218) (lf 15704563818))) (node (node (node (lf 1368199) (lf 98967321215016) (lf 1368199) (lf 1368199)) (lf 1450153) (lf 14295916739) (lf 3547567)) (node (node (lf 46732801187861) (lf 126458199326806) (lf 46732801187861) (lf 46732801187861)) (lf 11511308765289616048152) (lf 104576584825607806998102042) (lf 3178821)) (node (lf 10805813397) (lf 5570601027) (lf 15504007363) (lf 3449251)) (node (lf 100617059360931) (lf 129207314768067) (lf 69826438324271) (lf 12483354682))) (node (node (node (lf 1417373) (lf 116560312827956) (lf 1417373) (lf 1417373)) (lf 12282388643) (lf 119311307415701) (lf 3178773)) (node (node (lf 47832447049751) (lf 128658296356966) (lf 47832447049751) (lf 47832447049751)) (lf 855787295844155546) (lf 53332555767885) (lf 3244369)) (node (lf 6375858207) (lf 5704884293) (lf 13208364209366475784230) (lf 3441023)) (node (lf 58827831861283) (lf 14832738507) (lf 1007699) (lf 1106040)))) (node (node (node (node (lf 548883) (lf 14362484822) (lf 548883) (lf 548883)) (lf 7315365933) (lf 14966972619) (lf 8389615675)) (node (node (lf 927837191354318982) (lf 109963645616186) (lf 927837191354318982) (lf 927837191354318982)) (lf 6936804533563976614036) (lf 1777753) (lf 3211559)) (node (lf 84628054252200188107210760) (lf 1564735) (lf 69825364451415) (lf 3318163)) (node (lf 87650737709102135901454371) (lf 127007486173379) (lf 61030211084331) (lf 13422862408))) (node (node (node (lf 303109) (lf 12214255640) (lf 303109) (lf 303109)) (lf 7449600047) (lf 5839167571) (lf 14093884496544365527102)) (node (node (lf 10403094675) (lf 13422788680) (lf 10403094675) (lf 10403094675)) (lf 855785096552431766) (lf 53332287234073) (lf 3211577)) (node (lf 981886983952629915) (lf 860289795624386718) (lf 12986944728738332016672) (lf 3285391)) (node (lf 774711505958748292) (lf 1663051) (lf 1941613) (lf 1089660))) (node (node (node (lf 756683911430455428) (lf 116559507521576) (lf 756683911430455428) (lf 756683911430455428)) (lf 3557187619) (lf 14430134419) (lf 3178765)) (node (node (lf 117110136283283) (lf 14362329174) (lf 117110136283283) (lf 117110136283283)) (lf 12416622761) (lf 999920078253867210) (lf 3162439)) (node (lf 14832607389) (lf 5570650179) (lf 893027) (lf 3187075)) (node (lf 6715398561535624495238) (lf 5436448843) (lf 16040943847) (lf 14228185172))) (node (node (node (lf 253969) (lf 126455917625396) (lf 253969) (lf 253969)) (lf 1482805) (lf 9002984002601856041108) (lf 3211543)) (node (node (lf 100615985488019) (lf 15704457322) (lf 100615985488019) (lf 100615985488019)) (lf 33539064504365) (lf 68725987057693) (lf 3277139)) (node (lf 10671579287) (lf 117111747289283) (lf 130857387704486) (lf 1105925)) (node (lf 102816082665643) (lf 14832738501) (lf 679987) (lf 1106046)))) (node (node (node (node (lf 1335429) (lf 1187936) (lf 1335429) (lf 1335429)) (lf 11879686309) (lf 16040845519) (lf 8255266907)) (node (node (lf 1187977) (lf 12483035194) (lf 1187977) (lf 1187977)) (lf 9002857884217955877012) (lf 48934106603545) (lf 3195179)) (node (lf 10404224882845128286226) (lf 69823216705567) (lf 122610245099727) (lf 3490145)) (node (lf 12013854883) (lf 1646665) (lf 109412288176133265261609034) (lf 14362386518))) (node (node (node (lf 1351813) (lf 14362001432) (lf 1351813) (lf 1351813)) (lf 16040452267) (lf 6107619411) (lf 3219847)) (node (node (lf 12013723795) (lf 14227865684) (lf 12013723795) (lf 12013723795)) (lf 66524279136309) (lf 14564376788) (lf 3440955)) (node (lf 4093911069) (lf 1548473) (lf 876643) (lf 3391859)) (node (lf 56628540137507) (lf 120410416455883) (lf 8389501005) (lf 1105944))) (node (node (node (lf 630801) (lf 126455112319016) (lf 630801) (lf 630801)) (lf 3691405331) (lf 51132995624981) (lf 3293453)) (node (node (lf 954862087049461892) (lf 14630715482) (lf 954862087049461892) (lf 954862087049461892)) (lf 33539064487963) (lf 999919527894007962) (lf 3457353)) (node (lf 2214846487) (lf 13624729795) (lf 892997) (lf 3416479)) (node (lf 92919941079177) (lf 5436448837) (lf 16040911023) (lf 14630838362))) (node (node (node (lf 647199) (lf 12080627764) (lf 647199) (lf 647199)) (lf 33538930286613) (lf 47834326425623) (lf 3424537)) (node (node (lf 819742003734659206) (lf 1032312) (lf 819742003734659206) (lf 819742003734659206)) (lf 68723570860061) (lf 121510733455565) (lf 3424597)) (node (lf 14966841503) (lf 954875284611965060) (lf 1071983720075411622) (lf 1187973)) (node (lf 129204361715875) (lf 1695823) (lf 2007219) (lf 11275477032)))) (node (node (node (node (lf 1597575) (lf 15704662122) (lf 1597575) (lf 1597575)) (lf 8707709976289488486564) (lf 53331750395977) (lf 68726792364093)) (node (node (lf 1204243) (lf 12483264570) (lf 1204243) (lf 1204243)) (lf 11437260579666835947558) (lf 66526426882073) (lf 3391797)) (node (lf 102814874558611) (lf 11732696719070832476190) (lf 122610177917086) (lf 3359079)) (node (lf 29139809902627) (lf 99135164195684672269221896) (lf 131407546245323) (lf 1089632))) (node (node (node (lf 319495) (lf 15704342552) (lf 319495) (lf 319495)) (lf 11879702697) (lf 6107586579) (lf 3416479)) (node (node (lf 46730922074131) (lf 14228095060) (lf 46730922074131) (lf 46730922074131)) (lf 31339638497305) (lf 51133398278171) (lf 3277119)) (node (lf 10805813403) (lf 855787295642878112) (lf 6913024067) (lf 3252619)) (node (lf 127004935774371) (lf 129207314784459) (lf 130307833036972) (lf 12080701492))) (node (node (node (lf 1417361) (lf 11275321384) (lf 1417361) (lf 1417361)) (lf 12550840499) (lf 12544182333624451366932) (lf 3244303)) (node (node (lf 30238650343447) (lf 15704342624) (lf 30238650343447) (lf 30238650343447)) (lf 94905178124558541550665754) (lf 68725987057755) (lf 3342667)) (node (lf 4228112411) (lf 46734412128323) (lf 1603340847549022244) (lf 3539325)) (node (lf 828755251310133384) (lf 7315628109) (lf 1958097) (lf 15436144742))) (node (node (node (lf 1433745) (lf 117659958689846) (lf 1433745) (lf 1433745)) (lf 11363446580124630417428) (lf 12617996333166656798742) (lf 3244315)) (node (lf 18143619768341) (lf 11658900734477227884572) (lf 1826911) (lf 3408215)) (node (lf 53328528777241) (lf 56630687948871) (lf 8121016393) (lf 11275378728)) (node (lf 1053937981860438178) (lf 5302214727) (lf 134155586912434) (lf 12215001142))))) (node (node (node (node (node (lf 286727) (lf 14227767313) (lf 286727) (lf 286727)) (lf 7315234859) (lf 14027448519) (lf 8523849851)) (node (node (lf 1433759) (lf 12214796342) (lf 1433759) (lf 1433759)) (lf 103916265447589) (lf 972895731106496662) (lf 3391779)) (node (lf 31338296188949) (lf 103916399665309) (lf 53332690001951) (lf 3440987)) (node (lf 2885984291) (lf 118211393167559) (lf 8120770601) (lf 12482723845))) (node (node (node (lf 1089541) (lf 1187966) (lf 1089541) (lf 1089541)) (lf 7449468971) (lf 14027432137) (lf 1720444884832075870)) (node (node (lf 5570224147) (lf 126457259802696) (lf 5570224147) (lf 5570224147)) (lf 855785096552530086) (lf 48933972287513) (lf 3408183)) (node (lf 120409073868947) (lf 12819292319) (lf 12986944728738600517712) (lf 3391851)) (node (lf 3557138469) (lf 972888033719779464) (lf 1071986469458493610) (lf 983045))) (node (node (node (lf 1630343) (lf 100066832859176) (lf 1630343) (lf 1630343)) (lf 1466419) (lf 14295916691) (lf 3383707)) (node (node (lf 83418980732527781374738436) (lf 128657222615126) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12416639157) (lf 122610379350219) (lf 3195205)) (node (lf 12684894365) (lf 6644342851) (lf 15504007331) (lf 3473785)) (node (lf 127005338427555) (lf 981897982156300482) (lf 69826438291535) (lf 13422362631))) (node (node (node (lf 1679517) (lf 117659824472116) (lf 1679517) (lf 1679517)) (lf 12282388627) (lf 9003002018649834406084) (lf 3227925)) (node (node (lf 84022336846697872777953286) (lf 15436021862) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 846779546229620890) (lf 68725987057749) (lf 3342673)) (node (lf 10805829787) (lf 97926090784102505085681668) (lf 131407143526567) (lf 3473791)) (node (lf 10994520702001000833058) (lf 15906480331) (lf 1007667) (lf 1015815)))) (node (node (node (node (lf 548899) (lf 14630469649) (lf 548899) (lf 548899)) (lf 11611234469) (lf 16040714443) (lf 8523833451)) (node (node (lf 139273) (lf 116560715481146) (lf 139273) (lf 139273)) (lf 9002857885867424759972) (lf 53332287348821) (lf 3227943)) (node (lf 84628054252200188107194376) (lf 34638576148511) (lf 69825364451407) (lf 3375457)) (node (lf 11208532131) (lf 127008023044291) (lf 59930565173291) (lf 14227767301))) (node (node (node (lf 565253) (lf 12482723864) (lf 565253) (lf 565253)) (lf 12819243183) (lf 6107603027) (lf 3162371)) (node (node (lf 12013707411) (lf 13422805064) (lf 12013707411) (lf 12013707411)) (lf 855784546461073558) (lf 66526963769369) (lf 3309881)) (node (lf 1946378261) (lf 1564861) (lf 12986944727638820388896) (lf 3309935)) (node (lf 810742502000967812) (lf 58829979607107) (lf 8389501035) (lf 1032197))) (node (node (node (lf 900799099506311300) (lf 117659019165736) (lf 900799099506311300) (lf 900799099506311300)) (lf 3557187603) (lf 14698569923) (lf 3195149)) (node (node (lf 117110136348821) (lf 14630518874) (lf 117110136348821) (lf 117110136348821)) (lf 1531963) (lf 999920078253867162) (lf 3211591)) (node (lf 8117414157133615939732) (lf 6644392003) (lf 811045) (lf 3219847)) (node (lf 1384489) (lf 5167996997) (lf 16040943823) (lf 14362001415))) (node (node (node (lf 385041) (lf 128654940913716) (lf 385041) (lf 385041)) (lf 33538930286643) (lf 9003002017000365523092) (lf 3227927)) (node (node (lf 118208171532435) (lf 15704490090) (lf 118208171532435) (lf 118208171532435)) (lf 33539064504349) (lf 68725718556749) (lf 3342675)) (node (lf 14966579355) (lf 117111747322053) (lf 1071983720075411622) (lf 1089543)) (node (lf 129204227498147) (lf 15906480325) (lf 1666398938913718322) (lf 196625)))) (node (node (node (node (lf 1597573) (lf 15435874321) (lf 1597573) (lf 1597573)) (lf 12684992677) (lf 8781650092566125297862) (lf 8255266875)) (node (node (lf 1319057) (lf 126456320278586) (lf 1319057) (lf 1319057)) (lf 9002857885867424645268) (lf 53332287348809) (lf 3260715)) (node (lf 10404368998033204142098) (lf 69823216672815) (lf 122610245099679) (lf 3514795)) (node (lf 12013887651) (lf 4899528773) (lf 109412288176133265261609002) (lf 14630469637))) (node (node (node (lf 1613957) (lf 14630469656) (lf 1613957) (lf 1613957)) (lf 12819226791) (lf 5839151171) (lf 3227907)) (node (node (lf 7748434236364146507923) (lf 126458065109076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772715033) (lf 14564376776) (lf 3277117)) (node (lf 4093878293) (lf 1548465) (lf 811075) (lf 3424627)) (node (lf 56628540203047) (lf 129206509478091) (lf 8389500973) (lf 11274616839))) (node (node (node (lf 237573) (lf 128654135607336) (lf 237573) (lf 237573)) (lf 3959840803) (lf 46734814781461) (lf 3326221)) (node (node (lf 1237015) (lf 14630748250) (lf 1237015) (lf 1237015)) (lf 34638576115755) (lf 1810525) (lf 3162443)) (node (lf 4228128799) (lf 15235342531) (lf 892965) (lf 3441021)) (node (lf 101716168335497) (lf 7315529805) (lf 131407411994831) (lf 786439))) (node (node (node (lf 647215) (lf 102266795671606) (lf 647215) (lf 647215)) (lf 31339638464533) (lf 12617996333166656897094) (lf 3490073)) (node (node (lf 963857191810515078) (lf 1032316) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723570810925) (lf 121510733455517) (lf 3490133)) (node (lf 8191210140627843104918) (lf 1630279) (lf 991335) (lf 196613)) (node (lf 129205167055019) (lf 5436465223) (lf 1859795) (lf 12080021521)))) (node (node (node (node (lf 1335443) (lf 983057) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 12396576851988690042896) (lf 1711436586065690716)) (node (node (lf 1812111379) (lf 12483280954) (lf 1812111379) (lf 1812111379)) (lf 11437260579666835947542) (lf 53332287332425) (lf 3424565)) (node (lf 120409073885339) (lf 12819325111) (lf 122609909481630) (lf 3408231)) (node (lf 2751766563) (lf 114912455614601) (lf 130307900137643) (lf 15435874309))) (node (node (node (lf 581639) (lf 983064) (lf 581639) (lf 581639)) (lf 1450159) (lf 102157552558725185994768402) (lf 3449251)) (node (node (lf 46732801122323) (lf 14228111444) (lf 46732801122323) (lf 46732801122323)) (lf 66524279119913) (lf 104576584825608357357961290) (lf 3309887)) (node (lf 10537361557) (lf 1597507) (lf 7181459523) (lf 3375481)) (node (lf 100617059377319) (lf 120410416439491) (lf 1957999) (lf 12214255623))) (node (node (node (lf 1679505) (lf 100067638165556) (lf 1679505) (lf 1679505)) (lf 12148170915) (lf 12544200348022960848916) (lf 3260687)) (node (node (lf 47830836387863) (lf 983136) (lf 47830836387863) (lf 47830836387863)) (lf 94905178115550791936065562) (lf 53332555816989) (lf 3490125)) (node (lf 6375596059) (lf 5704818755) (lf 1892455) (lf 3359103)) (node (lf 828759099802173576) (lf 100344827939109294114947140) (lf 1941713) (lf 15704342535))) (node (node (node (lf 1695889) (lf 119858981978166) (lf 1695889) (lf 1695889)) (lf 11363464594523139899412) (lf 119311441649815) (lf 3277083)) (node (lf 31337759301653) (lf 12685107381) (lf 53332690034775) (lf 3424599)) (node (lf 10625473221738958618640) (lf 98530627489893313900199942) (lf 8121016361) (lf 12080021509)) (node (lf 1053944579064422562) (lf 7449731147) (lf 16443416757) (lf 12482723857))))) (node (node (node (node (node (lf 548871) (lf 14228267092) (lf 548871) (lf 548871)) (lf 4094009381) (lf 14966989007) (lf 8389615723)) (node (node (lf 1695903) (lf 12214829110) (lf 1695903) (lf 1695903)) (lf 134702859493557) (lf 999917878962077846) (lf 3424547)) (node (lf 84628054252200188107210772) (lf 12685058221) (lf 69825498701903) (lf 3490139)) (node (lf 2886000675) (lf 127007486189767) (lf 1621361843396739112) (lf 12483338298))) (node (node (node (lf 73733) (lf 11274616856) (lf 73733) (lf 73733)) (lf 4228243495) (lf 941365585509941392) (lf 1720444884832075838)) (node (node (lf 5570256915) (lf 128656283091016) (lf 5570256915) (lf 5570256915)) (lf 855785096552530070) (lf 66526426865689) (lf 3424567)) (node (lf 837756402579759250) (lf 105015911309487) (lf 12986944728738600517664) (lf 3457387)) (node (lf 99517145063587) (lf 972891882211819656) (lf 1062978719843958954) (lf 1089656))) (node (node (node (lf 40134926082057) (lf 102265856147496) (lf 40134926082057) (lf 40134926082057)) (lf 3691421747) (lf 14698602707) (lf 3211529)) (node (node (lf 99516339626131) (lf 14362280022) (lf 99516339626131) (lf 99516339626131)) (lf 101717107974313) (lf 121510733373595) (lf 3227973)) (node (lf 12684861589) (lf 5033746499) (lf 15772442819) (lf 3506553)) (node (lf 127005875298467) (lf 1053955576194228418) (lf 69826438291503) (lf 13422878792))) (node (node (node (lf 1679533) (lf 119858847760436) (lf 1679533) (lf 1679533)) (lf 12550824099) (lf 8117540287063797563540) (lf 3277077)) (node (node (lf 84023517438318590189256710) (lf 15436054630) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 855786745484361882) (lf 53332555767837) (lf 3162451)) (node (lf 10805829783) (lf 112713432342723) (lf 131407143297191) (lf 3506559)) (node (lf 10994736874783114616866) (lf 14027432133) (lf 811091) (lf 1106044)))) (node (node (node (node (lf 9518817198302440767492) (lf 14630920282) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992683) (lf 14966972615) (lf 8523833435)) (node (node (lf 270353) (lf 117660227125306) (lf 270353) (lf 270353)) (lf 9002857885867424759956) (lf 48934106603593) (lf 3457321)) (node (lf 1269787) (lf 69823216705591) (lf 69825364418639) (lf 3408225)) (node (lf 11476967587) (lf 127008023109831) (lf 61030076801099) (lf 14228168788))) (node (node (node (lf 1122437) (lf 13422362648) (lf 1122437) (lf 1122437)) (lf 11745452199) (lf 5704933443) (lf 3187075)) (node (node (lf 14161191059) (lf 117661971955796) (lf 14161191059) (lf 14161191059)) (lf 1515577) (lf 66526426767385) (lf 3359035)) (node (lf 4093878299) (lf 1564857) (lf 1859683) (lf 3482023)) (node (lf 1368103) (lf 12175256455500821782594) (lf 68726792478797) (lf 1089662))) (node (node (node (lf 237585) (lf 119858042454056) (lf 237585) (lf 237585)) (lf 3959873587) (lf 14698569875) (lf 3244301)) (node (node (lf 810733704834072708) (lf 126458467762266) (lf 810733704834072708) (lf 810733704834072708)) (lf 34638710399027) (lf 999920078253801626) (lf 3227975)) (node (lf 1302559) (lf 13624713411) (lf 7315677253) (lf 3375485)) (node (lf 89462576903014139050622984) (lf 6241755211) (lf 16040943791) (lf 14362402902))) (node (node (node (lf 647185) (lf 12080578612) (lf 647185) (lf 647185)) (lf 33538661834789) (lf 9003002018649834291348) (lf 3277079)) (node (node (lf 118209782145171) (lf 15704506474) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860085) (lf 68725718556701) (lf 3375445)) (node (lf 12819095703) (lf 918844288368394372) (lf 127008761233574) (lf 139269)) (node (lf 129205167038635) (lf 15906611405) (lf 2007267) (lf 1187864)))) (node (node (node (node (lf 1204359) (lf 15436226662) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 1712209) (lf 8255135803)) (node (node (lf 1450129) (lf 128655343566906) (lf 1450129) (lf 1450129)) (lf 1499191) (lf 66526963769431) (lf 3309867)) (node (lf 102815008792731) (lf 69823216672799) (lf 122610177982670) (lf 3391845)) (node (lf 8338730055520019054755) (lf 44535120453641) (lf 109412288167125515646877738) (lf 14630821978))) (node (node (node (lf 73735) (lf 786456) (lf 73735) (lf 73735)) (lf 16040452263) (lf 5839151123) (lf 3326211)) (node (node (lf 1220629) (lf 128657088397396) (lf 1220629) (lf 1220629)) (lf 66524279136297) (lf 14564360392) (lf 3162431)) (node (lf 6241361941) (lf 1548449) (lf 811043) (lf 3506547)) (node (lf 88859811084653856798556166) (lf 120410282221763) (lf 15906726093) (lf 11275395112))) (node (node (node (lf 630813) (lf 11275272232) (lf 630813) (lf 630813)) (lf 3959840787) (lf 12544200349672429731908) (lf 3162383)) (node (node (lf 30238247673875) (lf 14630764634) (lf 30238247673875) (lf 30238247673875)) (lf 34638576115739) (lf 53332555817045) (lf 3195211)) (node (lf 6375612447) (lf 8338874188302428700867) (lf 565285) (lf 3473789)) (node (lf 828759099802173604) (lf 6241755205) (lf 131407411994799) (lf 1106016))) (node (node (node (lf 9961593105864873607174) (lf 109963377180726) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11363464596172608782372) (lf 12617996333166656897046) (lf 3162395)) (node (lf 963870385950048390) (lf 68723570810909) (lf 121510666272924) (lf 3539285)) (node (lf 1318945) (lf 56630687899719) (lf 843849) (lf 1089560)) (node (lf 129205167022243) (lf 6376005711) (lf 1859763) (lf 12080783412)))) (node (node (node (node (lf 1597587) (lf 1187960) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 114912858317001) (lf 1711436586065690684)) (node (node (lf 5570207763) (lf 116561655005256) (lf 5570207763) (lf 5570207763)) (lf 11437233557518980268054) (lf 66526963769429) (lf 3506485)) (node (lf 102815008776339) (lf 12819325103) (lf 53332690051161) (lf 3424615)) (node (lf 3557072931) (lf 119311039013061) (lf 131407411765419) (lf 15436128358))) (node (node (node (lf 1122439) (lf 1015832) (lf 1122439) (lf 1122439)) (lf 11879686313) (lf 14430150867) (lf 3482023)) (node (node (lf 29139004497941) (lf 119861129461846) (lf 29139004497941) (lf 29139004497941)) (lf 66524279119897) (lf 104576584825608357357961242) (lf 3350935)) (node (lf 12684861595) (lf 4765294659) (lf 7181459491) (lf 3408249)) (node (lf 127005338443943) (lf 129206509461699) (lf 69826438324327) (lf 12214919222))) (node (node (node (lf 1286277) (lf 102266661453876) (lf 1286277) (lf 1286277)) (lf 12148170899) (lf 12544200349672429617172) (lf 3293455)) (node (node (lf 47832447000599) (lf 1015904) (lf 47832447000599) (lf 47832447000599)) (lf 855787295844221098) (lf 68725718605909) (lf 3178833)) (node (lf 4228112407) (lf 5167980613) (lf 7449927751) (lf 3383707)) (node (lf 828759099802157192) (lf 14027432139) (lf 1941681) (lf 15704580202))) (node (node (node (lf 1302663) (lf 12214599734) (lf 1302663) (lf 1302663)) (lf 11363464596172608667668) (lf 122609976533143) (lf 3178785)) (node (lf 31338296188951) (lf 12685107373) (lf 69825498701915) (lf 3490135)) (node (lf 10625756950164884652048) (lf 98531217785703672605851654) (lf 991305) (lf 12080685108)) (node (lf 1417261) (lf 7449731143) (lf 16443408564) (lf 12483436602))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22e4463848d11b9 0x127c24888c091ef 0x22bc24b88b291f3 0x15ba47bc8f711f2) (w 0x23ee1c488f98382 0x168247ec1bb0add 0x1d5247fc351069e 0x196403b49018c7a)) (q (w 0x18c43a686589207 0x6d4482c00f00ee 0xe2424041b58366 0x24261878626920f) (w 0xb8247cc5f711f1 0x1a8a485c25b05fa 0x243e39e890d8ebe 0x164316874b0c95))) (q (q (w 0x8a489c00f1223 0x3a48ac5470a92 0x18cc326462d8c5a 0x246632c891780b2) (w 0x16a410c83e500d1 0x9a4011491b8b46 0x694488491d84ce 0x19143774911801e)) (q (w 0x24862a085fa923f 0xa7248fc91f0df1 0x494266492381be 0xb840b984cc924b) (w 0x24a622285fa924f 0x24ae41b80c110d1 0x22a496c7530e7d 0x1d7c391492f8472)))) (q (q (q (w 0x14cc2d685928e47 0x24ce2e585a89263 0x16a249ac5d10115 0x1044497493783ee) (w 0x1b543a586c2925f 0x18c429a800e9273 0x1d7c38d46338c66 0x92417782768e37)) (q (w 0x1a5639586949277 0x1212496c92d0d35 0x1b3a49ec43f0962 0xe242b746cf8e76) (w 0x1bf43a18762927f 0x250e1c4893c9283 0xa413d49458f12 0x252612489478056))) (q (q (w 0xb64357c6450d5d 0x1a3639d868c9297 0x1d724a6c4db0c41 0x254639e894f8ebe) (w 0x1bc24a9c6110f59 0x1c5434f49558ea6 0x190437a49578dea 0x96416382a88deb)) (q (w 0x256e4a8860292b3 0x257631d873f0c05 0x15d43ce495f8de2 0x258e12181dc92c3) (w 0x1da321c6430d41 0xf0c26946a18b8e 0x259e4ae869a92cb 0x259c13b496984f6))))) (q (q (q (q (w 0x189c20086a092cf 0x1cf4322875d0c52 0x1a863b787690c06 0x1de24b5c5810ef1) (w 0xb14153496d8afa 0x13ec241496f84b2 0x25ce27f862892e3 0x1cfc4bac7530ea1)) (q (w 0x25e6272845e92ef 0x134a4bdc36b08c9 0x116a4bec5130782 0x25fe01680290856) (w 0x1de24c0c261054d 0xffc31241cf839e 0x2544314498388ea 0x261e28189858c06))) (q (q (w 0x196433cc74d0cf1 0xb824c4c077022a 0x1004313498b84b6 0x1d2c33b498d8c52) (w 0x18f631e87408cef 0x1e2449e838912c1 0x263e25384af0f1a 0x19d24c8c5bf0ac5)) (q (w 0x1d4c38b49938e2a 0x26563a9869a8e2f 0x14ac1fcc3f90c49 0x8d404549978a0e) (w 0x9fc4ca86709333 0xac0148027021a 0x266e4a7870c8ce3 0x25824cec1c112b1)))) (q (q (q (w 0x1df44ac899f8382 0x256616082bf0ef2 0x1e224d0c3890ad1 0x126c3d2439b8736) (w 0x268e28186288f13 0x26024d2c1c10ad5 0x24043794981863a 0x26a6480869c934f)) (q (w 0x171431249ab8c42 0x1e4406a898e935b 0x116a3c4c7890f4a 0x17dc2d1498f8bd6) (w 0x10cc27e84be935f 0x26ce17782da9363 0x18e603b86390cc1 0x122425883750735))) (q (q (w 0x1e543c684470906 0x148c29084ff08be 0xb4014802709f6 0xb2c121833a8737) (w 0x1e1417e896b0a47 0xe6c314830b061e 0x1cf4322875d01aa 0x1b4c39f863b0de2)) (q (w 0x4340bb87450c7e 0x180c3a386410cea 0xa43d282b90f12 0x19863be8799004e) (w 0x26d612d82fd0519 0x25e6016802912f1 0x1e72330c6610f59 0x19843c84945928a)))))) (q (q (q (q (q (w 0xa9c163896c8cc3 0x1a8612c86a10616 0x25121fcc3f707f1 0x19fa4a2c57d0b0a) (w 0x3a40bf86690e96 0x18a408681610736 0x1d7437886d30cea 0x191431d863f0c82)) (q (w 0x1cf439f87450e8e 0x9c00087690c06 0x1e2402a876f0052 0x1e444b787ad0616) (w 0x19843c080d50efa 0x267c3bc40018f4a 0xb1415480010582 0x1e0406a877d04b2))) (q (q (w 0x25a2000c7a50cc2 0xe6e0158029048e 0x19863d282bf0f12 0xb243c689450ef1) (w 0x1e142f5898108b6 0x1a6c378894904f6 0x2574016802b0052 0x43308781057e)) (q (w 0x3543c487a50f22 0x32c09280b48003 0x1e8412d85fb122a 0x183c30687850f2a) (w 0x17f43b580250c22 0x1df43c6843f0f5a 0x1a6c378827b08b6 0xac014873f0c76)))) (q (q (q (w 0x1e442f285e3005a 0x3543c487a50c06 0x254c3c246618002 0xabc15c87811302) (w 0x1e9406a80010cc2 0x87c0e081ce8003 0x195c35080770f3a 0x143c0bf867f0c5e)) (q (w 0x18a431389a3035e 0x25bc162830b0552 0xac013876904b2 0x19143ae80550ede) (w 0x1d1431f868f0e7a 0xb244b540558c06 0x1df44a487851302 0x1a6c33a810d00aa))) (q (q (w 0x1cfc3a3863b0c82 0x1eb401480270c06 0x1e9406e878901aa 0x15600080df0f02) (w 0xc6432e872b0d75 0x18143d4410d80ee 0x1e044ac80550f5a 0x3543d2800101be)) (q (w 0x1563af86f88003 0x11d20bfc7430df9 0x253c3a741cf9282 0x11d231fc61d043f) (w 0x15a2320c6450df2 0x6bc2b546618a82 0x255439f46698a5e 0x19fe18789a28ceb))))) (q (q (q (q (w 0x2482347c3750ae5 0x17442b4469b84b6 0x1aee11f81de8d43 0x24d2369c49112fd) (w 0xe1c2b446f18ba6 0x1d1627f88d28dfb 0x15a42b785d30395 0x22a3b4c021071a)) (q (w 0x12242e985d101e2 0x11241c687690ad2 0x1a861c786a08ed7 0x15aa3b7c2c90549) (w 0x7723c4c5d3038a 0x24d616489158382 0x2422059c0b301e5 0x18843a786450eba))) (q (q (w 0x172c47549418c0a 0x2516298853311ca 0xdc24a4c4410999 0x1b524a9c34f07c2) (w 0x1c2c39646d58e96 0x256603b85c90cbe 0x18724aec44712f9 0xddc23a49698b5a)) (q (w 0x18b6317862c92d7 0x1fea317c0c108b1 0x180a4b6c1dd0382 0x192c02c497d857e) (w 0x25fe16587f68c97 0xeba4cfc575103d 0x16662cc859507a2 0xe8a48cc91900ed)))) (q (q (q (w 0x26de04c80930712 0x25fa318c74d0c61 0x25fe157829f048e 0xd4431285bd0ad1) (w 0x26dc244837109f6 0x15fc40184b10712 0x37c2f6880b0852 0xb2c3fb87ef048e)) (q (w 0x1ccc299805d0ee6 0x1cf4322875d0c1a 0x35424582af0c06 0x1cf432286a312fe) (w 0xabc3fd848b0c06 0x7040ef881b104a 0x25c04981d9035e 0x207c4cf88170332))) (q (q (w 0x1a8e2d6861e86a3 0x160440f475d8c0e 0x18b21a8c3510fe6 0xabc3014773886a) (w 0x24c2c087f303be 0x18ec39f8199012e 0x1c621a8c48b06a2 0x93c14e463b9202)) (q (w 0xd461a8881e9203 0x1fca4cfc5030c49 0x25c049858103be 0x26e60e3856e936f) (w 0x25b24ddc1c70ae5 0x25c04982af0572 0x26f60bc852a92db 0x1a624dfc42b08b1))))))) (q (q (q (q (q (q (w 0x10ac22b49c180aa 0x27162de85e09387 0x9e24e3c36108ad 0x37c23b49c19382) (w 0x272e02a873c9393 0x1be4322870d0a4d 0x11d448f84568c8b 0x1be6215837706c2)) (q (w 0x273637d87530e65 0x1aa637f87150d51 0x11624e7c5410b41 0x1d0c38f495f92be) (w 0x1a9e3a186a68e3f 0x30413d49d18ec6 0x275613082de93a7 0x149c31089750e1d))) (q (q (w 0x204c25687ee93af 0x276e10f862493b3 0x87c31049dd8c3a 0x27862c087f293bf) (w 0x205a4f1c0550e19 0xbbc31049e5926a 0x27943f949e78c16 0x27a621989c893cb)) (q (w 0x25a24f5c5ab0bc1 0x10fc48349698c0e 0x1c4e38a8712920f 0x25b6160896d0fe5) (w 0x1da4f6c99b0a4d 0x1aa414e465b8cb6 0x27c621f848093df 0x15aa33ac67508ad)))) (q (q (q (w 0x172c40d49f38376 0x25c2d585ad0bc2 0xd8422f49f58132 0x27e6306862693ef) (w 0x241a4fdc0cb051d 0x1d0c33949078962 0x1c663a187188ce7 0x1bca4fec2610bf5)) (q (w 0x172c2b446f38e86 0x2806302861c93ff 0x26fa4cfc605133d 0x92413b4a0381f6) (w 0x1974395866e940b 0x11b2072c07701ca 0x11d2503c031006a 0x195a4e6c5ed139a))) (q (q (w 0x14cc47146578e96 0x5bc2444a098a62 0x92412388749417 0x127421689c6941b) (w 0x26660218998938f 0x342399c7330bd9 0x51e148828d028e 0x259a507c48d1385)) (q (w 0x15144dc49678bca 0xc5c28886289373 0x188409985269423 0x284e3aa871109d6) (w 0xb6a50ac1c70559 0xa9250bc24f061e 0x1d2c3654a198382 0x218c17e833a8d97))))) (q (q (q (q (w 0x246a50dc2af0566 0x4fe17382df027e 0x70448dc5751169 0x28761648261054a) (w 0x1a42d584250bc1 0xc0417f88bb0c3e 0x201c3c7833b05d2 0x287650e88b8943f)) (q (w 0x5960b2813b0301 0x1202510c91b1171 0x12b40854a238702 0xb840b2833a944b) (w 0x28a60fb82de944f 0x22a515c5bf0c49 0x1a8424481bf02d2 0x289c2fb85f90ade))) (q (q (w 0xa7a516c3890676 0x1d4430f4a2f835e 0xe0c2b44a318ea6 0x187251ac91d1467) (w 0x15a251bc60909b6 0xb7a51cc5bd06ea 0x6b20c9c1930322 0x1a3c23d4a3b831e)) (q (w 0x1b12347c5bd0c46 0xe2433046c58e9a 0x1b1e39d86c68cc3 0x3a4d7c9af05bd) (w 0x181430f46318c62 0xa7c354847a947b 0x1aa612380df0562 0x8a51fc4db1161)))) (q (q (q (w 0x10cc23a4a41823e 0x194a522c50b1487 0xb82329c0590e16 0x2476045891d1482) (w 0x9e2520c5eb053d 0xbdc13c4a47826e 0x14243144a49817e 0xa6a526c3171497)) (q (w 0x162527c22b0452 0x187417b82f509d2 0xbdc3104a518c3e 0x8440fd4a5389d6) (w 0x195e32b807694ab 0x295e2db85b900d1 0x1cfa083c0b9020d 0xe0c48e4a319462))) (q (q (w 0x15ac2b48193070e 0x29662ba88b8923b 0x26bc52dc1f51239 0x296c17149af8a82) (w 0x296e2a0833b0276 0xb840a6826901a5 0x135426d88b1023a 0x1cfc3a987510c3a)) (q (w 0xce441884ad0c06 0x295c52d82af0596 0x296445a89af0b56 0x16f43e588070f1e) (w 0x181445c88b30486 0x772069c8bd1176 0x24740df856d073a 0x5342fb8a26829b)))))) (q (q (q (q (q (w 0x19342d68a50829b 0x293403b86590e9a 0x1d4c3a187510ec6 0x12b4301873f0e82) (w 0xabc165883110c6 0x1814402878d0f92 0x536121814c8673 0x1d4651385f70ad5)) (q (w 0x295416f85f71239 0x17843a88193037e 0x170445a8339029a 0x34c45b85bf0b86) (w 0x21e43e588070f1e 0x22f412185bd143a 0x227c45988bb1172 0x16c42d7805881a7))) (q (q (w 0x19643a6864d14a2 0x181452985c100ee 0x22e42bf80d28c9b 0x19661c483a081a7) (w 0x16fc24588f7116a 0xfb43a088b70c06 0x1d542f0874314ae 0x201c3c78a1f084a)) (q (w 0x227a4d7c8b90b7a 0x1a44d78a278afe 0xccc19b82ff1436 0x22ec30280d30602) (w 0x1e3c12188bd1172 0x34e50e8879100e 0x1aa24d7c5f71469 0x1d4c39246a98a06)))) (q (q (q (w 0x15ac0df891c8e4b 0x178452b8a54923b 0x53409d81bf0376 0xb7c170833b0ea2) (w 0x150448e413b935e 0xc542838339116e 0x1d0c3b186270c4a 0x218c256897d0e82)) (q (w 0x1e3c09d82cb1062 0x21e406987cb100e 0x22ec30288b3143a 0x4ee45e88b91442) (w 0x180c245865911ed 0x1d541f687430e82 0x22e42128a1f0bc2 0x19663a1869c829b))) (q (q (w 0x1a4302814d1235 0xcdc17f88bb1436 0x22f409d83010666 0x21e445c88070f1e) (w 0x90c45c8a27143a 0x5364ad899e8277 0x22cc45c88af11ee 0x1a762bf88b88667)) (q (w 0x12b43aa863d0c05 0x28b415c83328ea3 0x34c19d81671062 0x1bc41218a1d10f2) (w 0x201c3e58a210276 0x141c19c43339172 0x1d8c3138625062a 0x12b430187410e86))))) (q (q (q (q (w 0x181419982af1062 0x22f445d88b3116e 0x287443c88b90b96 0x34e510813b01a6) (w 0x181435187511061 0x172c45e88b3116e 0x22ec45c8a1b1172 0x34c1748337066a)) (q (w 0x288409d8a1d10f2 0x4ee518860281a7 0x227a199c72f0e4d 0x248a069c0d30d3a) (w 0x25444be43378562 0x218c4188629095a 0x2ac458828f09fe 0x178452a82e5024a))) (q (q (w 0xc84045830b0846 0x22f43e58807063e 0x150c0118a2701a6 0x17bc2fb85410a8a) (w 0x1f2c19086f10f1e 0x34c45e8605100e 0x15a41c38a268673 0xcc418f808b0672)) (q (w 0x1bc419788b9065a 0x288440387cb0642 0x34e06988bb1166 0x2722196c2611431) (w 0xd44a9432f8936 0x59604a81648673 0x6b20d5c0330355 0xd41b941ad8066)))) (q (q (q (w 0xdbe01a836e86e7 0x72a1b8c03506e1 0x10407b41cb8086 0x3e602080f881ef) (w 0x3ca07ac04101e9 0x11449740f38082 0x60604a81808d3b 0x12a026c03f0099)) (q (w 0xc4068404b807e 0x33e01880ce81a3 0xe42213c099084d 0x1040594391808a) (w 0x1a8e1068a3a8167 0x189a378c6071261 0x9c02447278c0a 0x1076048841c8093))) (q (q (w 0xdfa1b2c02d06c9 0xf41be437f807a 0x6de01d81b686fb 0x2422074c03901d1) (w 0xa4062472f8c22 0x5f6047817c818b 0x39a3a0c5411265 0xacc1cd40e78072)) (q (w 0x1d462a287888737 0x26423c4c2631429 0x184433f49098a72 0x6d601d81b48cff) (w 0x1daa3b4c01b0ed1 0x152449b476b8036 0x18d631a800e923b 0x162007c637001d)))))))) (q (q (q (q (q (q (q (w 0x193c02c46378ca2 0x16632a80588c9f 0x1da328c65d00ed 0x1a240c540778cbe) (w 0x1976343818a8cab 0xf720c5c6850315 0x1ba421e43dd8dba 0x1a16376843c8cbf)) (q (w 0x10f2343c6e70879 0x1cc42f6443d8dd6 0x1b7639a85ec8d13 0x17b2373c7370bd9) (w 0x1c5437f45ed8e72 0x1bae38a87068dd3 0x19521eec71507b9 0x1d7c38046558d82))) (q (q (w 0x1a263af86888d83 0x1c0a358c7530d61 0x1d4c0c546ed8ea6 0x1bfe3a987328317) (w 0x1b7232ec7430cb9 0x1d2c34846dd8e86 0x1ade3a586b68d23 0x1a4a343c74b0d0d)) (q (w 0x1d3436b46938e9a 0x192639d86488daf 0x19b2332c73b0cc9 0x1cec31a466d8e76) (w 0x197e39d865e8c6b 0x194231bc72b0c6d 0x1c2c03b46518e56 0x3e35f800e80ef)))) (q (q (q (w 0x8a02cc6bf00b1 0x20c01140418082 0xfe01f80228107 0x8a021c0430045) (w 0x1fc0114045808a 0x206040802280ff 0x8a35fc7d30045 0x1edc01147018f86)) (q (w 0x1c1e3ed80228e07 0x8a385c7b30045 0x1f1c01147158f76 0x1cc63ef80228e57) (w 0x8a399c7eb0045 0x1f5c01147358fc6 0x1ce63f380228e6f 0x8a39dc7bf0045))) (q (q (w 0x1f3c01147438f96 0x5e00b808a8047 0x22a00cc0190115 0xdc024401b8036) (w 0xbc0264049811a 0x12e017804a809b 0xfa045c0330d45 0x1e5c35f403f805e)) (q (w 0x1afe3c387008d47 0x1c1a380c77b0e05 0x1ddc38547038f3e 0x1c2e3bf87148e0f) (w 0x1cc238ac78b0e55 0x1ebc399472b8f46 0x1cce3d387348e63 0x1ce239ac79b0e6d))))) (q (q (q (q (w 0x1e0c39d47378f56 0x1cee3c787428e73 0x1be2011c7930045 0x150c3b446f9891e) (w 0x1d2e2a1876a8e87 0x8462d082110b51 0x6aa3a6c3c306ad 0x856148828f042a)) (q (w 0xa7a3a9c1a31275 0x10c2b9447388e6 0xc414a475f808a 0x125c43747698066) (w 0x119a3b5c86910ca 0x20f23c9c031006a 0x1e5e46e88c70932 0x1e7e35184db0e69))) (q (q (w 0x1e8e39a84970045 0x1eae24b84ad1065 0x1ece304860b1121 0x24a23dbc0ef054d) (w 0x52423247bb84be 0x126c41b47bf88d6 0x21f23d5c7ab1182 0x15a23e1c83501be)) (q (w 0x1eac3cb47c78a86 0x20f425588a88f2f 0x12b441744ab91ba 0x12bc41b47cb9146) (w 0x12ae25587cb0952 0x12be22185470bf5 0x1f2e30586051139 0x145e28c80870a2d)))) (q (q (q (w 0x14662a4825d0bf5 0x23ba3e7c30f0c51 0x181c46847d38b5a 0x5c407c47d78c12) (w 0x11402084848fb7 0x16a410881f88fbf 0x1f9e044840b0fc7 0x168a3f5ca570b41)) (q (w 0x23aa494c1f714ae 0x160442d492f8eba 0x24ce2d688829263 0x24de15c82b7104d) (w 0x24dc42282c11055 0x254606f847a926f 0x17f40668309051d 0xe7e1cf85e092a7))) (q (q (w 0x4fa4c8c5751185 0xd5424249af83ee 0x136c46943558fbe 0x93c14d4a1591ba) (w 0x232c27e88d69437 0x140c45f4a1d91c2 0x142c4604a1f89fe 0x287650e8a1f119a)) (q (w 0x240a50fc43308ed 0x16044234a218cf2 0x28c649888f2945b 0x213251ac581109d) (w 0x16044214a3b8b02 0x29561b1845694a3 0x3c3684a5989c6 0x296e01e83fb06fe)))))) (q (q (q (q (q (w 0x29760be86370d05 0x297e3e786ff0ec1 0x234a510ca210225 0x160445c4a618b02) (w 0x29962c0885294c7 0x299e421858110dd 0x6c00b80190d45 0x160444c480f901e)) (q (w 0x244047852a94d3 0x29b6332864e94d7 0x29be18983111231 0xe42538c405084d) (w 0xc3c14e44118822 0x1906320873c94e7 0x68617581a104ed 0x214c175c2bd0c05))) (q (q (w 0x106c292485391ca 0x20543ec891894eb 0x29e621d863494ef 0x18b2317c4a10c5d) (w 0x68253dc42f0862 0x138c48b41a18492 0x1b7c20e4a7d89ce 0x2626112898894ff)) (q (w 0x23c2540c5811095 0x1722541c8590b02 0x4b416d4a858e5a 0x5c0214a8784f2) (w 0x30c13c4a898036 0x11da545c24905da 0x7b42d14a8d8856 0x127c30141ed8a92)))) (q (q (q (w 0x2a461fc8524951f 0x115a549c5811079 0x117a1adc42f06b6 0x240c3258a7d06c6) (w 0xd1437f4a7d8cae 0x2a561128918868b 0x23aa54bc4a11079 0xe3c5444a998a66)) (q (w 0xe242424a9b838e 0x2a7e15d883c953b 0x209a424c57f1091 0x9943984aa1857e) (w 0x10ac4654aa384c6 0x18a406a8970954b 0x25c63528761053a 0x3a2553c19103f1))) (q (q (w 0x10c43184aa98142 0x140c5464aab885e 0x18ce29b8632955b 0xd6e325835b0c61) (w 0x240a557c53310d9 0x2a421adc65706b6 0xd6e1ad8a918a0e 0x9e40608a8f1079)) (q (w 0x18f432c824905de 0x2ac627289e70eaa 0x1d54559c6590ea5 0x26b255bc9e7156b) (w 0x11d20e7c50f039e 0x143c4c14ab987fe 0x66c05e835a8a1f 0x68413c87e1103a))))) (q (q (q (q (w 0xbbc5478a051516 0x253c31e86590492 0x25e43ac87130e9e 0x13944f387550de6) (w 0x10c405e845886b7 0x11640cd8aaa9307 0x260c08a80c304fa 0x1f8440e89030cf2)) (q (w 0xbbc4bc835b057a 0x1d5432c86f30492 0x2a5a4c1c4e513ce 0x260e25c8983093e) (w 0x260c42b8aa1151d 0x13944f387550c7a 0x1a624c1c5070a12 0x252e0d082051296))) (q (q (w 0x1aca545c5b50c95 0xbbc11282d91566 0x2acc3b14a978492 0x5542934abb8c52) (w 0x24006843c957b 0x27433e8114957f 0x9240d082790c6e 0x2b0e2c087e09583)) (q (w 0x2b1621b80a108ed 0x141c0f3864d0c49 0x194c16e89030d2e 0x684560819b122e) (w 0xc4c12482ef140a 0x279c2748a530622 0x2522563c7630d66 0x245c10282dd021e)))) (q (q (q (w 0xbbc27d85071206 0x2b2618883130492 0x4542a580a70d11 0x15042d181e105ba) (w 0x240c33e89ad10a6 0x12e412489170c6e 0x1acc2d583110626 0x16d43b186250b7a)) (q (w 0x2b24312864d11d6 0xc4418986031172 0x279c27484d514a6 0x1d8c35982ef0c3e) (w 0x2b1c32187490d32 0x198447246998972 0x16d448b8903135a 0x12ac31285bd125e))) (q (q (w 0x187c256851f0f2e 0xc44189869909d2 0x1d8c17789e714a6 0x162c0f346619526) (w 0xb7429086970c4a 0x684560810b0ca6 0x1cfc3a389951326 0xdc3f084ad0c06)) (q (w 0x9243308039000a 0x294c18883130972 0x279c27482ef0c3e 0x1654987630d66) (w 0xde34f89930211 0x1e940008947095a 0x2a4c0028029004e 0x160440e40058492))))))) (q (q (q (q (q (q (w 0x162c55980048b17 0x2aa40834005956a 0x245c10282dd022a 0x240c338867d0cde) (w 0x141c28185210ca2 0xc4418783130492 0x9c0008108820f 0x16340f346618052)) (q (w 0x13a452e852a8b1b 0x19be2838a9107f2 0x240a34cc5bf11c9 0x79a337c9170cde) (w 0x193408a82dd033e 0x192c312867d0d22 0x82405c81070c6e 0x187c502827909d2))) (q (q (w 0x253c4c989e714a6 0x1d1c4ba89950d62 0x12b4301873f0e7a 0xc4c12482ef104e) (w 0x1ed43bc87f10622 0x1a7e2748a74820f 0x18a427485091581 0x253c4f38a5305b6)) (q (w 0x1cf44ba89950d62 0x1ace12482ef0e7e 0x252a429ca6d0189 0x2b0416d492f8492) (w 0x1d8c3b086590d62 0x245c4818a970c4e 0x279c30f84e9125e 0x141c284824905de)))) (q (q (q (w 0x189c05c89889297 0x253c13c82db05b2 0x1d543a786590d5e 0x142412482ef1296) (w 0x1abc54349898a0e 0x294c3aa874f0cb2 0x252c30187e094db 0x1ace4f3851f0d66)) (q (w 0x148435986710ee9 0x14864f382ef0a3e 0x14ac08580470839 0x162c2908aba808f) (w 0x289440e45218972 0x1c4c4808f011a 0x79c2c886dd0cbe 0x19b434a80c501d2))) (q (q (w 0x45433d867d0cca 0x66c04e82250a12 0xb644d186270c52 0x28140d0827905b6) (w 0x1964357894f128e 0x14843aa874f0ce6 0x12e412482ef052e 0x1e941cd878081d3)) (q (w 0x279c359851f0a43 0x221425680468a3f 0x5640a880c5053a 0x2b04370866500e6) (w 0xb6c48b864f013a 0x1ac4389894704f2 0x1d9c33986590d4e 0x147c31487630ec2))))) (q (q (q (q (w 0x187c274892f0b16 0x12e412482ef13ce 0x546256897c808f 0x197c0038989103a) (w 0x3140f385910dba 0x19ec33e86650d2a 0x2741128509022a 0x268c31386290336)) (q (w 0x68413c82db05b2 0x1abc4a78947140a 0x1d543a786590c7a 0x92417780e9008e) (w 0xbbc53640078972 0x6439940478492 0x189c1048a9481d3 0x1ac44a78a0505b2))) (q (q (w 0x92439f873d132a 0x147e00c87008343 0x13c627886370e11 0x16460af81550215) (w 0x2860ac80a10229 0x2f41fe834d1209 0x189425e86dd0336 0x13fc2168a0504f2)) (q (w 0x207432c86c1129e 0x1d3c46987a50fc2 0xd6c4f3849f0eaa 0xc4c12482ef09ca) (w 0x18a20acca630622 0x18f44a78a8f0e8a 0x13944f387550e9e 0x279c10f86288337)))) (q (q (q (w 0x209a1a6c4db09fe 0x2144301835b895a 0x19962728a3e8cbf 0x1722336c4971195) (w 0x245c39685af0afa 0x1c2a2bec90300ee 0x1fdc00b801b0032 0x19ce1ef84268ce3)) (q (w 0x246233dc5b50c3d 0x149454882f107aa 0xc4418986210c3a 0x93c53946958c52) (w 0xc4c18889028d67 0x187c10282d88e13 0xbb4523474585e2 0x1d1c3898a6a85db))) (q (q (w 0x1fde2c088508f03 0x180a176c24905d9 0x2ac06747818f02 0x1944341492f827a) (w 0x7242b5468382fa 0x26260b684d09297 0x2162512c16d0169 0xe343e34a3f8b02)) (q (w 0x44608884be948f 0x298e13185490bf5 0x442536c30f1245 0x9942fd411189ba) (w 0x140034a73889e 0x1402384510c22 0x12003c4510c22 0x1630881591562)))))) (q (q (q (q (q (w 0x279c30f84e90341 0x11c177873f12ea 0x54441340478c22 0x2634284804702b3) (w 0x184425c81070c52 0x11e3da87790fe2 0x279c3aa863d0cbd 0x1604023884f09b6)) (q (w 0x155430f40479506 0x1d8432c89751276 0xbbc30880470ec6 0x8944c140479506) (w 0x68615e8aa0820f 0x2ada023c7f7008e 0x237442b8007142a 0x189c0838628800f))) (q (q (w 0x1abc4a782db05b2 0x66c27289e70e9e 0x92400380051172 0x237442b82ef0c22) (w 0x11c42b8a83153e 0x1e4c484ca800b 0x1c32023c409078d 0x10ac23a41078d82)) (q (w 0x187c2748a8a8337 0x197e17789e714a6 0x2872413c43508e9 0x9e24c1c43f0882) (w 0x6242c649899352 0x10fc25884648313 0x26a621684568b1b 0x28c2324c6490c9d)))) (q (q (q (w 0xdba533ca67000a 0x2a321f0c34f07c2 0x280e0bf86f31406 0x29d627582f30c41) (w 0x11e2543c0590dc9 0x1202545c03d0072 0x14cc36e4a938be2 0x18cc3444a958ec6)) (q (w 0x1bd43734a979206 0x1d3c36084bc9553 0x2ace29d86dc9563 0x8060c2820103cd) (w 0x9e255ac4911519 0x129c060897d125a 0x2ade21684be925b 0x26b255dc5cb0ad5))) (q (q (w 0x6c020450d8a1a 0xdb42c64ac18032 0x1f8e2fb87e28b1b 0x2b1e05c824d04f1) (w 0x2b2652985e51491 0x2b2e14e8227053d 0x1bfa566c16b01e5 0x19ea567c5370496)) (q (w 0x15044ff467b85ea 0x24460cf891093ff 0x204c00c80170e69 0x2b461e683648e6b) (w 0x2b4e110818703c9 0x2b56170820f05cd 0x140624c850112a1 0x2b5e21684d70c5d))))) (q (q (q (q (w 0x2b6603280630b75 0x18ba56dc40b09a1 0x123421589c9123e 0x2b76344874e923f) (w 0x244e1b1835d1225 0x124c06089c11391 0xdc13d49c18856 0x2b7e12181de806f)) (q (w 0x2b8629a85370c59 0xb8a3bdcadf0ef5 0x1dea56fc17302da 0x1dee01780330b02) (w 0x5400980110e66 0x1e2e2bf878a95c7 0x1cca572c1551231 0x5400980110c06))) (q (q (w 0x9ec2ac845e95cf 0x1bfc2a7845695d3 0x172c4d0454f92aa 0x2bb62c0870095d7) (w 0x153e4ba854f0c39 0x13542728a070e75 0x281e00a80130022 0x168a577c5f90be6)) (q (w 0x11ac39d4af183ea 0xd4018848b093e 0x4439985f90be6 0x149a579c0150026) (w 0x188c1158a1315ca 0x18143b8876d004a 0x181454886250c52 0xc54527862695cb)))) (q (q (q (w 0x2bde48b890315eb 0x1c2c3c182b314a6 0x1db4012825b04c2 0x4439982450ee2) (w 0x2a4448680150026 0x82c2d98ae50a12 0x1cfc4ba861d0c42 0x253c3a387130c0a)) (q (w 0x2bbc579863d0e7a 0xabc5274af98f5e 0x9643b486270f06 0x1dfc48b8a6f1206) (w 0x2be43c382ef14ea 0x16cc5488ae50a12 0x188430e82e90416 0x25d44a7890d0e26))) (q (q (w 0x1cfc39e87470c7a 0x17cc3b8876d004a 0x2bbc3d78605048a 0xabc571424595e6) (w 0x1e6c579824515ce 0x1da60d28276848b 0x4c00882450e6d 0xc8c1554245802a)) (q (w 0xbbc09d4ae5837a 0x4e409a89be95cf 0x2bce24889be95df 0x292a57cc2bf1259) (w 0xb7a525c6110626 0x1a2439e4afb85fa 0x18dc35a82f895fb 0x2bfe486829e85f3))))))))) (q (q (q (q (q (q (q (q (w 0x2af2071c0e308ed 0xacc3994abd8a0a 0x2c0e4bb8a8e9603 0x195a582c341075d) (w 0xa6c274864b0442 0x1d1416c8a4d131a 0x253c486862114ea 0x1cfc39e89750d62)) (q (w 0xba438384ad0c06 0xa441498733055e 0x4c01280110066 0x1dc43b68031002a) (w 0x1844187824f048a 0x1ccc143877a8443 0xa1e00a80130022 0x189c4c68a4f0af9))) (q (q (w 0x187453a8745149a 0x25d4358894f121a 0x2a3c380873f0e7a 0xa1c14582af0596) (w 0x17f4399878f09ca 0x9400880330442 0x1db401880150026 0xc3c12782450ee2)) (q (w 0x1ebc3c386110f06 0x118458089708443 0x13ec08784cd09f2 0x268c3e782db0046) (w 0x1d3c4ba894f0d5e 0x5400980610022 0x1844187824f00be 0x80202fc5f10f36)))) (q (q (q (w 0x9dc16c8627149e 0x2654358894f121a 0x180c348873f0e7a 0x122c159875d0cbe) (w 0x139439d87930e66 0x17c402f89e709aa 0xbbc1278771004a 0x1e6c308834d0d46)) (q (w 0x4400a8013061e 0x281c220873a80bf 0x54009801109ca 0xa7409680a080c3) (w 0xac43bb428784f2 0x8944818679050e 0x29344c682db05b2 0x1964353894f0d5e))) (q (q (w 0x279c4a087550e9e 0xbbc351805f00c2 0x1e6c110870b069a 0x1db400a80130022) (w 0x1e0c187824f0ee2 0x17e3d787870c22 0x1cda030c2cb15d9 0x88600a80130022)) (q (w 0x882143c4910c05 0x18dc35a405f80be 0x43c170457d85f6 0x183c31484bf0616) (w 0x153413d465f89fe 0x1c2e0a8879a8d5f 0x2a4417a85b315ed 0x188430e8a53149a))))) (q (q (q (q (w 0x25d44a7890d0e26 0x180c39f873d0e8e 0x91c3b8876d004a 0x1dda012c6050566) (w 0x1e0c3cd8025095a 0x119a012c2210f5e 0x1394223873b0962 0x37c011879b0f3e)) (q (w 0x1c2c39e890d053e 0x90c0ec81af0e0e 0x5400980110066 0x91c01a8031005e) (w 0x1a3a017c4d50566 0x11e201ac29f035e 0xa72385c6031396 0x1e2a06dc31701b6))) (q (q (w 0x941108783005e 0xa740b08628804b 0x170432b402f862e 0x440128aec82c3) (w 0xa2a012c0150026 0x943bf82fd00c2 0x5400980110066 0x9602f82450062)) (q (w 0x1e9a018c9890c3d 0x12944fb4025804a 0x17e27e832e8067 0x15c2030c4e513cd) (w 0x137c22c4221837e 0x18243104245885a 0x124c4e4474589be 0x14b41fb841c8edb)))) (q (q (q (w 0x94c21886fe87ef 0x1dde57687328ee3 0x5560aa81570c51 0x55e26584130b41) (w 0x16823bdc42b08f1 0x11da3bfc3c10b9a 0xa9a3c1c43309fa 0x142c31447878616)) (q (w 0x3543c3478b8c1e 0x1e3e28584768f0f 0x1e3a3c9c5bf13f1 0x2fc13f478f8866) (w 0x13f423a427f85ee 0x1dda1bbc3770866 0x5400980110592 0x3d2008cae3004a))) (q (q (w 0xbd44b3401382d6 0x175c57840158cf6 0xb2415540258a82 0x67c125827a8557) (w 0xb2418e832c8eef 0x15042e5856c865b 0x10c02285750e06 0xd74488456d8022)) (q (w 0x140c292479b86c6 0xcae12d832a8f3f 0x15ca3d3c20d03f1 0x142c31247af8b7a) (w 0x50417149118c1e 0x4403449418296 0x51e008814680d3 0x4fa4b3c01114ad)))))) (q (q (q (q (q (w 0x441aa413f8022 0x1d7e008875e86ab 0x1f7a022c0110089 0x4402147df8022) (w 0x20e00880828087 0x1fa020c0110081 0x443f5407f8022 0x20600880808fd7)) (q (w 0x24a24d7c011135d 0x4454449298022 0x27de0088a9a9397 0x209a008c0111581) (w 0x69400a4827867e 0xa440578146802b 0xaa40b780f4815f 0x1c1a503c5f9054a))) (q (q (w 0x1fbc00c801b002e 0x110456d89488e0f 0x1dc4128863494af 0xa542f9828a9513) (w 0x1f8c1a985688517 0x150412e875f04b6 0x6c39c429584be 0x1f8e3fd8019002e)) (q (w 0x149c20c81331231 0x192a20cc69f0a4a 0xbbc17a83190d6e 0x2a6e0df856a8d3f) (w 0x12f40ad81311441 0x95437f41318986 0x19f431a86330226 0x8ac328865b1206)))) (q (q (q (w 0xff40ad809d025a 0x183c25e8ab70c52 0x10e453c412d8dda 0xfbc0a580688987) (w 0x19462a886fe8c67 0x189423a83ff06fd 0xc140344a218a06 0x7c06843058606)) (q (w 0x11ce2f5847294f3 0x72a560c96d0fdd 0x1b8420e41938326 0x2a1e543841c8dc3) (w 0x16c02e85410b75 0x76416581ac80bb 0x1742f0856503ba 0x160440b87f30a8a))) (q (q (w 0x25c049805b0aea 0xb9202ec81f0132 0x5e42934adb824a 0x24b4060898e95c7) (w 0x26943f9492d857e 0x26961e184ca931f 0x24924fac9f5102d 0x253c2874925889e)) (q (w 0x100455c450f80aa 0x2ae61648a188803 0x2bb606e851108ed 0x11da578c4ef0c41) (w 0x2bde314815f82be 0x200a556c48d1559 0x15fc3f9881711f6 0x207c02e85810aea))))) (q (q (q (q (w 0x1742c0898e9603 0x2c1e2728a00931f 0x33a580cb011015 0x91c19b40cf803e) (w 0x1e412c832a866f 0x268440b432b80f6 0x202c2bf85751006 0x1cbc33f8b098b7a)) (q (w 0x204c40f87ff00ba 0x15d44c788169617 0x267c580498f903e 0x2c2c3fd898f0b7a) (w 0x2c224c7c8211026 0x17418587271346 0x2c0640f88130c0a 0xbf4580852313c1))) (q (q (w 0x207c4108095131e 0x15d44fa8a00931f 0x13944c7876112ea 0x263e410881f1026) (w 0x280440f857513e9 0x17ea4f0c9751042 0x15d440b85cb052a 0x11042fe881f00ba)) (q (w 0x204c4f084db101e 0x1e403d807d1042 0x17ea4fac98f100e 0x16043f985230656) (w 0x27d440d875d05d2 0x17f440f805d012a 0x136c407844112ea 0x1f4410881313c2)))) (q (q (q (w 0x263c403807900f6 0x16042ba89e4812b 0xcae40f80970126 0x180c2ba8ac1102d) (w 0x207c4ec80950e7e 0x204c0a887ee812b 0x1e404a8671103e 0xe9a409c07d00f6)) (q (w 0x26841c485cb06a2 0x6bc4bf80df1016 0x24c0cc89b703b2 0x243402e8099012e) (w 0x16043f988130e7a 0x15fc4018575102e 0x1fbc19587fb103e 0x37c4a1880a80bb))) (q (q (w 0x99c16f409981aa 0x1ffc0ec81ad0116 0xa7c185830f035e 0xba44038099053a) (w 0x91c02e827713a6 0x200c3fd87ef12da 0x15fc19587f3102e 0x265448685810aea)) (q (w 0x19c4409873f0e7a 0x16c03e881f012a 0x25c049807b00f2 0x176123829e80b7) (w 0xa9202dc05b1049 0x7dc2d140798372 0x1f60c781aa80f7 0x187a045c4731391))))))) (q (q (q (q (q (q (w 0x141c4d6409385de 0x3041588278812b 0x182c1778030812f 0x13945818a008063) (w 0x13fc26d85248133 0xcae2728a0e853b 0x25ba1a8c30f1435 0x23223f7c6290616)) (q (w 0x1fce45d88f5155a 0x26623fdc0191395 0x643af47ff80b6 0x1d7e02d80170036) (w 0x1d7a009c0b10025 0x6c381475f8dfa 0x1c0e02d8019002e 0x1e9a401c0b11599))) (q (q (w 0x8bc55347a7831e 0x6261028188900f 0x2b92102c34115a1 0x184450b480b8592) (w 0x1eee2fe87ba9027 0x14323e7c6110f9d 0x174c54d450d8c1e 0x24e3058092902f)) (q (w 0x1f9a1aac5f506a9 0xd1c52d47e78826 0x44630b81109037 0x29da40fc60b14e9) (w 0x23c34148218f3a 0x209615889c08d07 0x280a1a6c60b0699 0xac3cd496d8926)))) (q (q (q (w 0x25fe3058ae68f37 0x1a7a496c4a71259 0x17a4544469f85ee 0x19be302866e8bd3) (w 0x20923dbc2650f6d 0x16c3fd4825848e 0x1a7211bc2370ff7 0xf9c1b8498f82de)) (q (w 0x4fa1d2c3a5074e 0x16c2f985ef03ea 0x22cc26f88cc9333 0x5c00846658cca) (w 0x2c4093401180b6 0x270603184f8936f 0x10ac4e5cadd0c39 0x27861c48a9293b3))) (q (q (w 0x21724f2c3e3078d 0x25624fac85f049e 0x189425e822b07fa 0x280e4a786c10c52) (w 0x1bc250bc40f0ffd 0x276c4b44a5b8756 0x25b429349db8c0e 0x29de0de876e94eb)) (q (w 0x17cc0b88173054d 0x2a4e533885e9513 0xa824eec60513b9 0x27ba553c30f049e) (w 0x1cba4f7c30f049e 0x100c3394ac18ec2 0xdec2da8a868807 0x18843cf8363026a))))) (q (q (q (q (w 0x270c4df84751402 0x1bcc0bf89750e26 0x18143b187610ece 0x140c37c848d0856) (w 0x3b403f467389ca 0x1be62bf886081db 0x20a23cfc57510d5 0xae442e4a87895a)) (q (w 0x2b461c28480959b 0x15a2572c4df1401 0x5ac4db4ae78812 0x841df81fa936f) (w 0x10241a983c4877f 0x17d40b88a249603 0x6c35f4a258bee 0x2c0e02d8019002e))) (q (q (w 0x169c2d0823303f1 0x181430788d49613 0x23d430488d69617 0x12544b54b0b9616) (w 0x17a62f285e892d7 0x26da586c0a901e5 0x263c2b54b0f8282 0x263e02d82a90ade)) (q (w 0x147e02d801b0a3d 0xc12588c4e512d1 0xfbc236430580b6 0x6c0744b1387da) (w 0x13cc03440e980b6 0x15c258ac05b09ea 0x5c00d8019008a 0x15c258bc05b0ff6)))) (q (q (q (w 0x6d258cc5d1070e 0xa1a0dac42f0862 0xbe257ec42b15fa 0x16c0344b1b8416) (w 0x1a7602d869c80d3 0x12a026c05b0099 0x16c3a5404b80b6 0x259e02d89668e97)) (q (w 0x6a09fc05b027d 0x16c00b401b80b6 0x6602d8018802f 0x26ba3f5c05b0fd5) (w 0x16c49449af80b6 0x27de02d89f69253 0x299202dc05b0c65 0x1ecc4a646338aea))) (q (q (w 0x26344ac47b38972 0xae4419494d8c4e 0xabc0c689b492b3 0x110c01185f1140e) (w 0x281e157843f088a 0x21340dc831d0549 0x17e45038865057a 0x10fc22284430046)) (q (w 0x256443d4a07855e 0x1e5a4acc43f140e 0x25664ac8603087e 0x110c01181bb1475) (w 0x10fc2ba88c3088a 0x184c4c18624940f 0x7dc4628441117e 0x10fc22284430046)))))) (q (q (q (q (q (w 0x16fc2b588c29477 0x253c2fa8a3b0b7a 0x23140c889590e7a 0x1114221802303ee) (w 0x28ee21f88cb087e 0x16ac2d185cb1321 0x183c3ae861f118a 0xc2c4c1862894cb)) (q (w 0x232453282e905be 0x1cfc4ba85f90bea 0x28ec4ac873d129e 0x232c22088bf0c1e) (w 0xbfc0344959887e 0x7cc00c43018602 0x93c54a872e83e7 0x256444786170852))) (q (q (w 0x16f44658441117e 0x281c2b585cb118a 0x10fc2ba88c30bea 0x2134192876e8c2f) (w 0x174400c85f90b02 0x1d442fa8a070ad6 0x110c01185751186 0x10fc30b887b088a)) (q (w 0x15ac208856e8c2f 0x25660d3828c8823 0xc1e184830700d1 0xaa2503c4a712f9) (w 0x170c0b04a3b8382 0x138c0d2857c82c3 0x274c41284e509ce 0x10141c8457d923e)))) (q (q (q (w 0x15ac0e4875e8723 0x20964ba8a36880b 0x51c06880630355 0x15142a18040828f) (w 0x7244fb848894cb 0x5c00c8022952b 0x5c02240238036 0x286258ec38d071e)) (q (w 0x4258fc259058e 0x42590c5d10ba6 0x2c72591c5d70baa 0x441544b258032) (w 0x1ffc12c82c50646 0x112c2444b27864a 0x8e400c4b2981de 0x1cc2595c41302e6))) (q (q (w 0x2ae2398c0170036 0x3bc5324b2d931e 0xb245964b2f9286 0xc741704b318382) (w 0x2cd61648a3a9667 0xe3c19283231649 0x129c251882e964b 0x2cde1c680448947)) (q (w 0x2b4259cc38311f1 0x19dc0894ad18962 0x21262c088489677 0x15c211ac2350395) (w 0x6a41454b3d8712 0x97c12e8b36967f 0x17bc2fb82909683 0xe8c1ef83569687))))) (q (q (q (q (w 0x1a940454b4586ce 0x64398408b8df6 0x269622689a48e63 0x5ae0b7816b05cd) (w 0x19b6470866d11e5 0x2d1e463850311b9 0x2d26302860711dd 0x230a5a5c5450bf5)) (q (w 0x237a5a6c8d90a06 0x2d3e47a88c90a06 0xa3234cc69911d5 0x18344764b518bfa) (w 0x10ac4464b538c0a 0x9244d94b55911e 0x49e09e81269367 0x168a5abcb5311e9))) (q (q (w 0x2d5a5acc2390462 0x7c40cb4b579692 0x2d76256884096b7 0x23ba093c0ab024d) (w 0x225a30ac89d0c2a 0x185630a86110c1a 0x2d7e226844f0105 0xb6a3bac6610ee9)) (q (w 0x2d8644c886f0492 0xa4a5b1c3070525 0xb141474305860a 0x2d9e183828e96cb) (w 0x2da644780df1059 0x2dae12e825f0fbd 0x2db645d842b1191 0x2dbe44c89e710dd)))) (q (q (q (w 0x1f7a182c25b0609 0x1f7e2fd826904ce 0x22e25b8c1ef0b4d 0x128646e883d0942) (w 0x49a5b9c1c90559 0x70c008412782da 0x70e15382a50082 0x1fa4faca0d13e9)) (q (w 0x464090806903da 0x15240f985a283db 0x283617782dc83e7 0x2dca5bac1a916a1) (w 0x15d44734b738be6 0x486090807e96ef 0x2de615982bf1055 0x2dee2d082330b4d))) (q (q (w 0x2362148c2cb0521 0x2a40204b7d89ca 0x2e06127888496ff 0x22be46084e5115d) (w 0x28324a3c9470ef9 0x4640344a0d8c16 0xb6c11181e69707 0x56c08a41e785ba)) (q (w 0x224c281888e970b 0x10402182aa970f 0x55e1e081569713 0x23ca552caa51179) (w 0x13944464b47968e 0x1025c5c89b1126 0x1f2c31040b18162 0x239e5be88e6971b)))))))) (q (q (q (q (q (q (q (w 0xa925bec8af1191 0x2d6c00c4b8f8392 0x2e4627288b696b7 0x625c9c1f705cd) (w 0x99c2a28b5b038a 0x103c2098572838b 0x2e56486805c96b7 0x28a25c9c2671725)) (q (w 0x2dec00d4a2984ce 0x2e5e226800702ae 0x1725ccc5ff0bf5 0x12a44594b9b81be) (w 0x16b444b489f913e 0x90c164833a973b 0x2e8629988ec973f 0x123e2478493105d))) (q (q (w 0x21e25c8cb9111b5 0x17ea5d1c87f09ca 0xc041714ba584b2 0x83e10785a6974f) (w 0x7ea5d4c50f1041 0x2eae4c582e50462 0x2702251c4a3113d 0xef400d489f80ce)) (q (w 0x2eb625a84649383 0x3a24ccc5cf1331 0xedc03440e9802e 0x113426684cb023a) (w 0x18fe31f8626975f 0x252256dc26915b5 0x9845994949962a 0x20a25d8c3011667)))) (q (q (q (w 0xb625d9c2bd0582 0x1d925dac2ef0492 0x16fc44b47658666 0x2c9c1534bb7912a) (w 0x135452d84ca9773 0x296e392897512d2 0x2bc203ec20d00f9 0x7bc0344af185ee)) (q (w 0x1d362a3874c9777 0xb8416f811d1775 0x2ef640f8a6e9777 0x26f25dfc4ad0fd9) (w 0x245c3728903083a 0x99c4d749bd80b2 0x6a410d49af8a92 0x2f06181824103de))) (q (q (w 0x2f0e1dd814900d1 0x2f162a383c30421 0x1dfc00c85cf03e5 0x19ec32541f38a92) (w 0x16d41788a3c978f 0x6a412d828c9793 0x2f02146c5fd0606 0x16cc5004bc18b72)) (q (w 0x2f245de4bcb89d2 0x2eee1808bba977b 0x1e25d6c5fd1759 0x23c296407984c6) (w 0x1edc5c44bcd8122 0x1ede164807980f2 0x342515c60d1455 0x6c39a4bcf803a))))) (q (q (q (q (w 0x8c611882e08e6b 0x3125e8c26705c9 0x288c5b54bd3813e 0x50c0a2828e9447) (w 0x5160fb81968287 0x65e46f84ad107d 0x117a543ca8710d1 0x129c4594b6b89c6)) (q (w 0x11343a64bd5895a 0x151c1e18b968e9b 0x5c2c0851e972f 0x2f5e5c888ec8a3f) (w 0x2f6645d84911191 0x2ed215ec2bd0ea5 0x8fc19d4bb58c16 0x2d9e1658b6697b7))) (q (q (w 0x2762108c3c10421 0x2c3c26949d989ca 0x16fc45e4b0f8996 0x2c9c0e14bdd916e) (w 0x93c43b41c384b2 0x1224594804097bf 0x2f8618583369653 0x115a5f1caad1099)) (q (w 0x4f40684be59552 0x105c1d040ab8156 0x10dc3b940d186ea 0x1dce04e81e6827b) (w 0x22625f3c5031455 0x15d44744be98aea 0x182c56e89e697d7 0x16a56ec24909ca)))) (q (q (q (w 0xf34582405b8432 0xefe04483be879b 0x27da494c5491251 0x12541bb49f78392) (w 0x2b4621f8ad086ef 0x26ca4ddc5451375 0x92450649b38c16 0x288e2fc8a22941b)) (q (w 0x25ca018c2490061 0x96c5d549738c1e 0x70e16281c2960b 0x28820e7c37b039d) (w 0x29ac20c4a21892e 0x280e3078a028833 0x26f22bec2b10af9 0xa409649bd94d6))) (q (q (w 0x1a565358694825b 0x4b2326c5c30c99 0x139c22c412d885a 0xde44e64bab8186) (w 0x6438a49cd886a 0x222238ac0170036 0x18725f6c8411392 0x93c52f4bef934e)) (q (w 0x184447a4a5f8c22 0x14c452f4bf18c16 0xc2c2de89ae97e7 0x149a5fac6290c4a) (w 0x2b540fd417b82f6 0x2fe6102855a97ef 0x13425fdc1990ab5 0x15f25afc3c116be)))))) (q (q (q (q (q (w 0x10ac3b686fb132a 0x2aa4317457d848e 0x26264c4862097fb 0x13321b9c3ed06e5) (w 0x156a4f2c4d313ca 0x8ec0ee463b8c76 0x28f42d68bd697ff 0x3c40084c018c42)) (q (w 0x30162d6886c9807 0x772118c23105c9 0x274a0eec23b037a 0x221c41f89d38562) (w 0x21c4443824710e2 0x266618f8998980f 0x302602280410911 0x1e843ee88191231))) (q (q (w 0x20665ee88b48f43 0x25a48cc0c104f9 0x181431f4097848e 0x2f7602681de8c7f) (w 0x7c40f58baf0101 0x85c0d641f1924a 0x2ebe215876c924b 0x8c456d82670101)) (q (w 0x14e629c859495b7 0x2b9a605c5770e05 0x8dc2b44ae7881a 0x8cc2b542378ade) (w 0x646044c0d845e 0x1142b74c0f8036 0x1d944fc40438086 0x15aa2c9c60d0b26)))) (q (q (q (w 0x1a7611b87ff0d3a 0x1d9620684091375 0x16e60f785b90b45 0x2102247c48f1385) (w 0x232c4398889066e 0x103c2098568866f 0x27e65fb82e68fff 0x277e30289df0c49)) (q (w 0x27e23a8c7510031 0x2fde042807f04d2 0x2d5443a876d1059 0x8523b6c88f111a) (w 0xd4c11b4147828e 0x175c54d4b5595ce 0x5fc04589509537 0x17ea045c75512ea))) (q (q (w 0x8341724c118a86 0xc0e12d83050606 0xf1c4f28065136d 0x16b447849e5961e) (w 0x151403f4b0f91d6 0x85c2f04c138a86 0x1c5260ac24103be 0x22922bdc7030af6)) (q (w 0x762452c5750afe 0x105c4e241d9809a 0x9040d481de938b 0x305e2bb88a88353) (w 0x273216ecb8505b9 0x259c0f6453b8a76 0x132c26683bb0232 0xe0c1ab4119934a))))) (q (q (q (q (w 0xf5c1e9852483db 0x81449c83cc87a7 0x2de456688289273 0x221c15f8b9a934b) (w 0x2736464883f10e2 0x21124a4cb831291 0x42c3f648458b02 0x2b362bf888a8217)) (q (w 0x2e0e0a980fb0d05 0x23625c2c3590e99 0xfd45c14b9b8aea 0x2ad454585250a4e) (w 0x1c4c50989bf0336 0x1d1c31e895500aa 0x1394215873f0e7a 0x26fe2a08a9a87eb))) (q (q (w 0x38a545c03901c9 0x93c2a740e38a0a 0xe2425b45058c16 0x127c5cd4b838906) (w 0x306e1b088a89833 0xf401c877b0f99 0x83610681fa8ef7 0x30762f785450429)) (q (w 0x303a0c8c1910395 0x127c41b4c0f802e 0x3ca5eacbd51062 0x19a414d40f3803a) (w 0x6439546698dfe 0x2202395c01b002e 0x306c45c4c1f8aea 0x28442f180e29837)))) (q (q (q (w 0x308615c860281c7 0x21ba611c1af0ae1 0x17a018c8990062 0x2cfc034405f8866) (w 0x107c1d14b3f860e 0x6fc5ff4c25870e 0xc1c5ed806897ff 0x17dc2fc835697b7)) (q (w 0x17441f685e0984f 0xdfa612c425184a 0x2a3423a80e50016 0x2e31c86d10856) (w 0xf1a072c1710a39 0x1aa441643c795ce 0x223c43a889310be 0x14fc37f46a9913a))) (q (q (w 0x237c26b88ba8a7f 0x5ea332c66511aa 0x15fc479417b89ba 0x37c24c878289bb) (w 0x2a365ba80688f07 0x18841e8812f1635 0x22aa097c6051402 0xd86122845b06c2)) (q (w 0x23421e8c7c3117d 0x23d23e1c8d50b5a 0x24cc44347d38fa6 0x230421588b29267) (w 0x1d8c35386b295cf 0x30a65d1888696eb 0x51e10a80a9028d 0x2d2a10ac38b0f8d))))))) (q (q (q (q (q (q (w 0x140c444438b84ba 0xa36165828c9697 0xfac1a7820f00d1 0x83e02d814b0a8e) (w 0x9e21a7c61708d1 0x189230bc5eb057e 0x8da096c60f025a 0x23d2615c47f02e2)) (q (w 0x15b2616c8bd09ca 0x15b600c801b002e 0x3022380c9630e01 0x13ec01186a3088e) (w 0x5c31489a312e6 0x1bfa604c01b0032 0x15c229ec4350a7a 0x5c3d14c2f8b7a))) (q (q (w 0x1ce23d1c0190036 0xbac15b86710386 0x1c0400d8019002e 0x6400b803f0ff6) (w 0x15ba0e1c2af0036 0x11424587a306aa 0x1fec00c80110036 0x6c00b8733002e)) (q (w 0x1c1a15bcc0b0032 0x24f439a80230932 0x4415b8715074a 0x6c00b8045007e) (w 0x3a215bc48b0032 0x12c42bd43558ada 0x1cec0118487162e 0x1140088ad700be)))) (q (q (q (w 0x255400c801b002e 0x18942de80550e7e 0x1cf44a7860f09fe 0x4607482b70c06) (w 0x2a4402fc6830a4d 0x1f8c0088706890f 0x25cc28d830b1712 0x6c00c80170972)) (q (w 0xadc301873d129e 0x4639a80e90e62 0xfe01f87fb12c5 0xc2c35f86111811) (w 0x6400b8b89063a 0x15b639a87310036 0x1cac2df85710e05 0x1143fd85bd06aa))) (q (q (w 0x1cc400c801b002e 0x8c2238c0e808b 0x1cc439a84fb0a06 0x189430287368047) (w 0x6c00c80170046 0x180c39e894f0e62 0x1a8c02280e9056e 0x5c00c86710022)) (q (w 0x253c2b640118036 0x70c159873d0e72 0x6400b86710022 0x4607482b70036) (w 0x6400882cb007d 0x299a008c0170036 0xf4c22b401792de 0x3a4008851e8033))))) (q (q (q (q (w 0xfe2d78a008047 0xbd451e404589da 0x1b0432f40e98b62 0x126c30141c3929e) (w 0xd5624b8526856f 0x8ae312822b0c51 0xe401d805d0f79 0x2aac19f845a8077)) (q (w 0x4d4429433f8c62 0x67c004877704ee 0x15b621689ca8a3f 0x4c20c6c18d0395) (w 0x9441298635075a 0x15ee06680688263 0x16be447824f10f5 0x27a22dfc95b0f9d))) (q (q (w 0x884011465f8936 0x1a8e2a087ea8ce3 0x11ba35fc5411575 0x263a233c4670be2) (w 0x17cc2f78b1f058e 0x1744011446f8382 0x70435f45d38ba6 0x1c0e2bf88ac8e03)) (q (w 0x1a8a383c1af0d7d 0x1942db85e107be 0x17ac57f43df8b96 0x37c15b870b0e7a) (w 0x21043cb88cb0572 0x1c0444488f31342 0x15a41ba86bf035e 0x23cc38185cb0a82)))) (q (q (q (w 0x222415c88408d47 0x2d9c2e582948e17 0xa440d380428e2b 0x17f42fc84450886) (w 0x2a6c58987148e57 0x1c562a085fd0e56 0x7b42b3804d03b5 0x17e41f2829506ae)) (q (w 0x1aea14ac5411536 0xfb41b48069009a 0x166e2cd85688acf 0x77c026838303da) (w 0x159c14a8069047e 0x32c2a082cb0086 0xa0c12e85f9019a 0x204011423f8e2a))) (q (q (w 0x17642b440818106 0x1a40d4804d0706 0x9742fb80430596 0x20e11f8ad904be) (w 0x7b4236828317b9 0x90c04183e507de 0x10c2fc85fd0596 0x20e12f825d0bee)) (q (w 0x2b6459f82830acd 0x10c11f808307da 0xb2c2fb825d04be 0x254c1838a8c8087) (w 0x110c60840838596 0x20211fc0430bfa 0x20611f807f80fe 0x11b211fcb27163d)))))) (q (q (q (q (q (w 0xa562fe80cb088a 0x6ec0d3824303ad 0xa5416580810acf 0x10c04183ed07de) (w 0x2060b98a0a8087 0x1fa14acb830911 0x8a1f6c44f089a 0xc8416f444f8642)) (q (w 0xf94580859a8bb3 0x47c4c5459b8a82 0xe3c01182fd0642 0x129445446bb966e) (w 0x1296251883d1172 0x2ba38ac8f70712 0x8da057c5f10bf2 0x85c0d5472b8ffe))) (q (q (w 0x7540e98b42842f 0x1cac1d285710096 0x5c400f80a90ba6 0x23dc2528481090a) (w 0x1282054c48b0e2a 0x299439541d597aa 0x121424081710152 0x2a647b87150916)) (q (w 0xe942b781bb0095 0x112c224807f0bea 0x23dc38a84a50152 0x30ac24040a98916) (w 0xda41d043a5890a 0x136c5588a368943 0x1c560fb8bd0894b 0x602398c44d12c9)))) (q (q (q (w 0x269c12241438286 0x91c4e9418195ca 0x1cd618082e08e67 0x2772064c0c900fd) (w 0x23e451d473789fe 0x1cee16489808e73 0x1126225844900fd 0x168c2d483e50789)) (q (w 0x1e8e12d82e48897 0x8a3f1cab10c39 0x10422e7c5cd0b9e 0x22b2208c0210a8a) (w 0x150c2b7838309ba 0xe1c02644dd8382 0x2c842b88963047e 0xb1c4ce8b1f02de))) (q (q (w 0x24942f047fb8382 0x8ec0ee81d7073a 0x7042b88b190046 0x30540d681da8477) (w 0x3bc11d8391009a 0x2c8453285450ae2 0x286451d816f131e 0x1fec16481ad8382)) (q (w 0x1fa0edc4dd1546 0x8c40ca823b84d2 0x104c28e426995b6 0x31e063807e8723) (w 0x97612e825f00fd 0x37c15a89ef1391 0x2194281887284bf 0x214e550884289bb))))) (q (q (q (q (w 0x178242ac5ad10a9 0x104c1d24335866a 0x106075804091f3 0x2504170819503f5) (w 0xdd461140eb8282 0x24965128c12832b 0x2d5205ac0b500fd 0x135c4e349418a86)) (q (w 0x2b5c2168aa892cb 0x184e30988d49303 0x23b21a6c30f0699 0x1fa309c7d70c26) (w 0xe9a476c5430a8a 0x1264045498b8846 0x21fc5a5887a938f 0x27762e9857093a7))) (q (q (w 0x23b62fb89fb11d9 0xcea4f4c1730d39 0xa8c54a49ef8612 0x2c94192856f0e56) (w 0x1cae1c683a48547 0x17a4d5c9ab04ed 0x1c3c5098a110456 0x2554379894f0a1e)) (q (w 0x172202fc5030dde 0x1cda4fdc07100e6 0x4e41aa473789b6 0x18443f741338266) (w 0xfd44a7822a8fdf 0x11621fac4970e7a 0x8ea505c5eb093e 0x19d4143423b84ce)))) (q (q (q (w 0x143a33ac4910856 0x2472512c42b0922 0xa1a532cb931656 0x190621584910c82) (w 0x2a365f887cb1135 0x2a6e46c81511071 0x1fa550c4e50c5d 0x2382531ca7314c6)) (q (w 0x12bc03f4a73985a 0xb2c4f747bb8f76 0x7600e80f493df 0x4a207ac01f01ed) (w 0x26c03f401f803e 0x3de132807e8137 0x1fa094c44500fd 0x49403f40ad815a))) (q (q (w 0x3be077807e824b 0x1fa08fc11f00fd 0x32c03f411b8236 0x32e13180f680ff) (w 0x32a07bc4430251 0x47c5fb41299672 0x11161278a6c84cb 0x1a52536cb531801)) (q (w 0x179409846958c0a 0x5740b18b608263 0x150c2a28b7e82bb 0x2aa62ba88949547) (w 0x17fa558ca011139 0x28b4554845108de 0x1424571446f90ea 0x3c423084829577)))))))))) (q (q (q (q (q (w 0x140c2e5888f0232 0x8ac581889509f6 0x2aec481821d0aea 0x22443bf889d1522) (w 0x21d42f885ef0f82 0x1d1c389873d129e 0x2b2448b85ab112e 0x542d98785132a)) (q (w 0x2e3430c87fd057e 0x1cfc4ba8ab112d2 0x17f442f84ad12fa 0x226c449846f111a) (w 0x2aec115869e8233 0x1cf44a7897309fe 0x12b44be87470e26 0x2e3430c8119113a))) (q (q (w 0x1cfc4ba8ab10b66 0x1e143fe84ad12fa 0x17f442f889b1126 0x149a08cc46f111a) (w 0x5f2230c50902aa 0x464416417d82aa 0x1e241c681208233 0x120e2f880f10912)) (q (w 0x17c41c787651651 0x133424189c11606 0x2c0a241c5f10996 0x120e24185130a2a) (w 0x13ec23f87af0c49 0x175c52d889688ff 0x119c23e85730b7a 0x132c26683e1125e)))) (q (q (q (w 0x2dcc0e4847f120e 0x17c42f78aa90906 0x253c39f87cb113a 0x224c256897d0e7a) (w 0x225a0e4c5fd10be 0x132c3268b030782 0x13ec2848323064a 0x1f0418587270c52)) (q (w 0x22742f887850ffa 0x1ae418c44678f96 0x1242bc837e88fb 0x14ac23d8435072e) (w 0x5e406e859115da 0x268c115847d00e6 0x119c0e4888f0a06 0x19ec48b86470d9a))) (q (q (w 0x253c02a89930e26 0x1cfc39e874712ea 0x20b425682bf12fa 0x13ac448889d0f96) (w 0x46426a84db09d2 0x11bc44685fd10be 0x224c43a87850ffa 0x2d208cc8991136)) (q (w 0xae441641c9816e 0x4d41398b1a86ff 0xe5e283889c84e7 0x119e0e081290559) (w 0x38e02a894f01c5 0xdda237c57f1131 0xdde26d84fd0c8a 0x15ac1ba81af0d51))))) (q (q (q (w 0x146403f447d8ad2 0x120e0b7801c88ff 0x2cc22b5c54114c5 0x211a2ebc5f30bde) (w 0x186643a85d714d2 0xdfe44c837f0c05 0x267c2fe85bd08f9 0x226c54683f5111a)) (q (w 0x253c28182970bde 0x125c44e837f0e7a 0x1864449888f1132 0xa7c19e85e886ff) (w 0xa5444880d513ca 0x13ec1cb84ff0cb6 0x24343138625062a 0x223439f873d129e))) (q (q (w 0x12b415c84b10c06 0x20b444e83a5029e 0x2bac35085d30c2a 0x22643c287fd0f82) (w 0x6bc4d085bd0be2 0x46444983890ade 0x278208cc5ef06fe 0x26841c485f111f2)) (w 0x2fa444a437f8bde 0x100c2f041198232 0x91c01743978486 0x3a58566)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(2,92367500042293),(3,990912328639266975),(5,255924100824383227276415687547757750397237235858669574),(7,15089733908562725355524),(8,113261375987870),(9,14362566807),(10,114852565094392136166973485),(11,855784545789853755),(12,7140250009032021575736528674111565),(13,113262785314974),(14,117658684211351),(15,981891931754954907),(17,13825851550),(18,1062978720179380399),(23,945879886451073128450752921631),(24,56221692002962723429613588),(25,12544200348022356516884),(26,31243054427912282425159634401272026868148097925142),(27,1784990710425858906342686292344840),(29,1396215943801511943),(31,14020097521898593419341),(32,873798943896756375),(33,1067480119575486633),(34,14020097521898593361997),(35,1053954476615459010),(36,145140367032329),(37,1376393),(38,1638537),(42,3383639),(44,15089778950057228369924),(45,15906611389),(46,11437233557519181594646),(47,3802449940563529210670411539934552882136940550),(48,14020088499304699224117),(52,13691617436),(59,14942214005766452543494),(60,7932973754488771240105),(61,8781713157805590405283),(62,11476992165),(63,959373385405841557),(64,968389381894693023),(65,959378882964111529),(69,943338722939239514189217447961),(73,1711436585125765173),(74,14093884496543895789647),(75,11363577188362450542617),(76,38388007003777838734811192),(77,13020446739),(80,1270064574820999191),(84,127007821570137),(85,14228349077),(86,106664641708181),(87,954879131828789412),(88,106663500800151),(89,100067571908759),(90,63475763668198435427893396),(98,10182981046451145187346),(99,873797844385112213),(100,959373384130732181),(101,13020618931),(103,107214464581781),(104,972888033584619591),(105,116560783286356),(109,93696436745360302324047897),(113,124826276785102732720005151),(114,122609909481623),(115,10256777031044749778962),(116,14020097521898593099821),(117,579422738547701204470283468957),(118,968380583385489559),(119,968380584794800279),(121,100066498166935),(122,117660831891607),(123,14295916706),(124,117659959279767),(131,2892123),(133,84628054252200187905843208),(134,193137688850243785514731831302),(136,104575662488404121520398365),(140,134703664807994),(141,873801142919995547),(143,873801142920011931),(144,986394981894971547),(146,986394983572717723),(147,122608030015637),(148,1040442027123564713),(150,567654461237022866989639338716439488102406),(151,63140905975315985607543730283963613188),(152,2433861836607928409737972631427313985704641059885557006340),(153,106389936675054051826049053),(157,37783433413506081285963832),(158,14351958748145626693636),(159,71939757254703061325463722),(161,9002839869819446370462),(162,71032730672951778725888163),(163,604178819028922218022511591575),(166,314474553374957062115029606456),(168,1693419986854780953),(170,1720444884831445023),(171,71335294344912241560273103),(172,13872708214693944533032),(174,777482566363208264560325132319),(175,103366625961301253300936735),(176,117572721930475793989894150),(178,1319067),(181,842270998262964375),(189,106389051217826065684865049),(190,115463041669807767986339864),(191,3449175),(192,38388006945221697126178836),(196,1342132618984276011),(197,126034132481866612198375459),(198,819750800968704165),(200,819750801170038951),(201,57430913249739798144680103),(202,130857386434599),(203,8322490457),(205,12617996333166656921670),(208,92367097372725),(212,828761848849703048),(213,94569275629730),(214,69822624248208382976475305),(218,2089298664070889265111775794298884),(219,10847144907794660253730),(225,8377100688286760867958216534483026),(226,8523323606392395554974),(228,63475763668198435427893269),(229,819750800968704162),(231,38387896242237607397441615),(234,1736793),(236,900816693840101540),(237,127005875314814),(238,828762948495548552),(243,52178243294709244542988366859307597850),(246,69823804956933137469309123),(248,8191345281054136459435),(249,1062978719373877406),(256,1342130966160039973),(258,1459212463790161989),(262,1053937981793280162),(263,1058467421688979645),(264,8781708649257691111597),(266,130857387548867),(267,130303403532450),(271,3137917),(272,1071983718196175017),(277,1720444884831944751),(280,846779546229661850),(282,860287595661549730),(283,1040455772562571422),(285,13020651699),(287,1040444775902650537),(290,12544348970109601751060),(302,13020602547),(303,2576098778990725929651257982918681),(306,8633950029289935356063),(308,8080547705979137286298),(313,269893900405549594990772092932),(319,93091900048575592447320089),(323,1693419986183954488),(325,846777897163456660),(326,959369537115234473),(328,9002826357370692862100),(330,8523395679382817882262),(334,106390158162085375443140688),(337,8523413693781192990903),(341,855784545857093782),(347,1693419986183716889),(350,11363757365882918445097),(366,427441510614226948289889060263345527160850),(373,1693419986250801193),(374,11363613216609780801565),(380,188185324230183448801647394820),(384,13691756731),(385,73752002110347100885827732),(386,9002929945110730014868),(387,13691756725),(405,12544348973408069525572),(406,127006143865001),(407,103367622112502831380881433),(409,3481963),(410,130857723101373),(411,11437945196087818043454),(412,14228742341),(415,65305221530102373031828195004328755204),(418,15385134041712913047602),(422,38388006895682099278700597),(423,73752592536779439293276246),(424,11437553315291949621286),(426,106389936675054052161806368),(429,756671264362012712),(432,102766073774748913977933844),(434,11953868503918762827842),(439,112163609419970),(440,116561924366530),(441,130306356609221),(443,309516143240278371676124160032),(446,12027664488512367419458),(447,1103508916796055753),(453,1099005316765753507),(456,131406606549150),(459,1071986467310993577),(461,544983937114873861),(463,8781713147908308115632),(466,945879886451073164184880848927),(479,932356736383549611),(483,8634116682268498550978),(486,1486237360290619461),(488,981902378725490711),(489,12986944728738331992133),(494,129661279064764051601571908),(495,129208120090800),(496,13624737989),(502,14698569890),(506,7646782895130091649917972487266389),(507,7140240105511744186182476296159264),(508,1720444884831838287),(512,12618072894360322195535),(513,14027415752),(514,8781690634857973473438),(520,1040449175089889443),(524,32154429949899951024901591935461058236787495845892),(526,1513254010252525640),(531,114912791199944),(542,120895902762751938202714130),(546,93696436884974090198638617),(548,14430134434),(549,71939757254718455763452074),(551,113262516986030),(560,945892580172179104599559045151),(563,8523301090044801261718),(567,12482846778),(569,93694961127440391994794022),(575,73753145925589205517770901),(577,117660563300503),(579,34897276695313963652184837164111694729003690819590),(583,12544686740631343243332),(592,7969952820925856006339),(593,116561655308377),(594,309521886043776935682881765450),(597,1638489),(599,1099007515990450354),(609,14647124667723489001476),(622,963869282814124084),(632,1947341606001797778061369811271684),(640,103366736637257697078992921),(642,1032479775090467379492092862519),(646,1720444883556851791),(647,124826276897692723404488783),(651,14967062742),(652,1099007515789009059),(655,419241834482153723785581903619685368332292),(656,100061464141829),(657,855787295441494176),(668,109412288176133265261649962),(669,36876037950912123319640114),(670,15385134055458016354354),(671,15385134055457680670755),(679,1032479776197290039962644398130),(691,1040432681140428963),(693,73753146006658947686613175),(694,309521886043781438182997532722),(701,959378882964062357),(702,16118796210822106865371530018479538180),(709,335889),(710,9003002018100078551241),(712,84628054283738580041015304),(713,38387453542908282603651134),(716,60154260306527267293853995468885344298),(717,1067482319807004875),(727,963872587053187123),(732,1071985919098577069),(735,38387859308217061452742711),(743,16040943774),(745,16040911006),(747,134705678049449),(748,846779546229620895),(758,1945622115810689074),(777,15705260155),(778,15704998011),(779,93091752596224042141425684),(790,14351864145614343290884),(791,102762273749971679968665625),(792,14499438098204019703812),(793,15436415097),(794,14647012050793696116740),(795,14794631044877875544068),(796,15089787958356128956422),(797,1715930838233284644),(798,3449209),(799,4686036005156035461182),(800,4464535452037144952888),(801,3547445),(804,9777116656828877504516),(805,14315015698961427202052),(806,517250301749835605491336490396707723460612),(807,14610163604140780027908),(808,15385134056557192298533),(809,14942204997467551956996),(810,130869835760325128897200163),(811,14351918195407746891782),(812,3449141),(813,14610172612439680614406),(814,127243058301481241373081635),(815,103367622112505030739681305),(816,1261056277933662213),(818,14631469149),(820,69292297416595150560241005595028021298),(822,14362329177),(823,2341916595716227675152216090423849792861348126395499331588),(824,8781690623862655754398),(825,7768477352751300588094965812428804),(826,4464526444837890195512),(827,3186971),(828,3219739),(829,1711436586065240109),(831,14093884482798926389303),(833,23575750731575332442406918),(834,123313754401981196552126482),(835,117571356758811707972272146),(836,1860053722890649650),(838,3252519),(839,56829182616022669966984517672401100822),(840,3186987),(841,3219755),(842,34897589212001704645165698500718380453272802607108),(844,1053968765165699183),(845,9003069580890380656821),(846,1040455772562514078),(847,20770729053268071102268319071845089284),(848,127008761372879),(849,129208119795838),(851,3449143),(855,11363640236558076231700),(856,3416379),(857,11437553315291949621270),(859,3187007),(861,69823399079015672278532258),(863,15772475558),(864,3383643),(866,3219781),(867,3252549),(869,3187015),(871,3252551),(873,1531290399598616581),(874,3187019),(875,3219787),(878,1896082519909613618),(880,1765455589385273416),(883,1927607717301207090),(884,3514711),(885,3514715),(886,3416411),(888,1630371791967707210),(889,3449173),(890,3514709),(892,109963243364404),(894,1071983720075485385),(895,1878068121400131634),(896,129208119910569),(897,13422805113),(899,15772475431),(900,118479416146543790858043398),(901,100064014835769),(905,3514721),(906,1058449279075770522),(907,3416421),(908,3449189),(909,3383655),(911,3449191),(913,3383659),(914,3416427),(915,1720444885033402430),(917,69823804983961882663174339),(919,1720444884026351671),(920,1058467972921188506),(921,11363577185613537116185),(922,918838790139035802),(923,4686036005156035502171),(924,8523287575947384266902),(925,102816619503766),(928,129208120066218),(929,1040449724510290088),(930,1711436583985127484),(933,1040453574143271080),(934,1058466322244468931),(936,127007418769566),(937,11363757331797856657449),(942,208915598762044),(943,8781690634857973399710),(946,1040445327000658083),(948,11363464596172608782381),(949,117659824496692),(950,103371053738379729923981370),(951,855784546461098150),(952,15385134050510079713299),(953,427444169070258131296160701311447841546259),(954,153937533927429),(955,1387139475112747028),(957,1540348726211158023),(960,4464548966684518973457),(961,12618009845614806229017),(963,828762948696006679),(964,1040435979809480854),(965,1720444882751512638),(967,12618144953603694714902),(969,1720444883825385534),(971,1753177),(973,210470662604424519479910858758),(975,126455917781044),(976,579387977797812130688010534940),(977,846779546430947482),(979,102266259726501),(981,14362288217),(985,14020363234275937181756),(987,968380585264734377),(989,73753145984137649068589218),(991,9002984002601856041117),(993,128657491075162),(995,130857387475139),(999,1720444882952609847),(1001,15704506477),(1003,128657491206267),(1005,122609909285015),(1007,73752813897709427480871099),(1009,309521886043763423784488026186),(1011,8670987650768714547362),(1013,1071985919098699932),(1015,115459168096762068330070075),(1017,12618536833294145429526),(1019,11275280480),(1021,127005875413161),(1023,127008761438415),(1025,12215083159),(1027,102266125508775),(1029,100617059377302),(1031,981897980142665818),(1033,11585127268431583174682),(1035,127008761045161),(1036,1053968770869878868),(1037,30830375736082308503060484),(1039,1711436584387567645),(1040,569483248557709473859642834972),(1042,1878069771338784859),(1043,12617996333166656790595),(1058,100066833408054),(1060,13423149177),(1065,810740300024061992),(1066,1053934680170930216),(1103,14832795821),(1106,15436677241),(1111,963886876879200342),(1139,126450683060309),(1142,73752998414688659489358005),(1147,14363033689),(1149,8523413693780588945577),(1150,1040455772025462947),(1151,1071986469458452675),(1152,11437260581316170539030),(1153,14462598659850004201478),(1154,1582191371073917402547305542893572),(1155,1040453574143418569),(1156,13208440772759499882534),(1157,104466155479194),(1158,3383607),(1159,3088695),(1160,1720444884026613847),(1161,1724175665335251888982071854546948),(1162,8523224525002375504008),(1163,14499483139698522718212),(1164,93090424327064095132254233),(1165,126458065264724),(1166,1071985917487964323),(1167,240188780772717486579110027289),(1168,1099007517198532786),(1169,93694961032856553415655449),(1170,1040456323458916500),(1171,544759813722670512407171031194),(1172,1071985916481134748),(1173,98962489647125),(1174,102763159162152673310318617),(1176,11275321465),(1177,128655075156022),(1178,1040432131049070728),(1179,100066833408057),(1180,3320792278522405650501),(1181,11363757331797856657444),(1182,968391031363518614),(1183,1040455773166575782),(1184,127007217705118),(1185,1040449725718405270),(1186,16040001635),(1187,1387207645035118597),(1188,8191340774157115031711),(1189,1071983720075288751),(1190,63473212966838806576568242682242138118),(1191,3383679),(1192,103366625961301252495564825),(1193,959367887847833757),(1194,3416405),(1195,2793781),(1196,73751411801025943633731747),(1197,210564597612600),(1198,1058466323385409690),(1199,36573400640615597048528916),(1200,15436029957),(1201,101166412513416),(1202,1531277205727518793),(1203,15906726044),(1204,208915598762076),(1205,103366958043230825345597513),(1206,127242910916704578211946521),(1207,104465887043734),(1208,69124237313667704336075293944535506994),(1209,1720444883154198590),(1210,3416445),(1211,3121529),(1212,12544348973408136634373),(1213,73752592536779443454714051),(1214,1693419986250801177),(1215,37783396461460141648576565),(1216,302086991847291570088711700505),(1217,14295916639),(1218,38387896323305699291938872),(1219,314473646680533799400123121720),(1220,309521885453314471244692078612),(1221,972891332456005768),(1222,1720444884831821886),(1223,69823804871354847736512678),(1224,126458199482454),(1225,3514649),(1226,3416373),(1227,945892580172179104599290535968),(1228,134705946517679),(1229,3137889),(1230,1040432131384615062),(1231,14093884498193632993367),(1232,1071983720075550921),(1233,14093884496543493054526),(1234,100067638714425),(1235,3121493),(1236,12544200351321898524740),(1237,309521885453314471244692078628),(1238,14093884496543895765071),(1239,1071985916682657955),(1240,104576584839119156240113690),(1241,11585118262331840045082),(1242,1098981125765111972),(1243,102265051635863),(1244,127006882062499),(1245,1071983718196240547),(1246,32154117735382785988146064872088966711526622806020),(1247,129208119845033),(1249,12544200349672563974212),(1250,129754184147025),(1251,943339629854965154045613096985),(1252,103366625961301253300871193),(1253,37783433354953788840624178),(1254,93699647046351405278240806),(1255,1071986469458731210),(1256,3137847),(1257,117659958763574),(1258,855787295844262058),(1259,309521885637935054162676383776),(1260,309521886043781440931508166706),(1261,4686036005155968368732),(1262,127006881923230),(1263,4686036005155095937084),(1265,2892119),(1267,1711436584052023349),(1268,1040455773703487679),(1269,130855843790957),(1270,14130642861308592717856),(1271,7010577996310549627037),(1272,999917878962200774),(1273,1071983720075174051),(1274,102266796671027),(1275,8523364145387386757278),(1276,70729171052474814881349786),(1277,1648378493627318303),(1278,1099002567986733239),(1279,15772475590),(1280,1711437685778645084),(1281,562167573798011413349219853654847337398278),(1282,11363464597822077575204),(1283,1693419986049474585),(1284,15705358435),(1285,102763159216209064656003092),(1286,11585118260682169860122),(1287,12544222869869724082244),(1288,14093884496542821703711),(1289,126941823295046977894154269),(1290,119855157018717),(1291,1004412131129745566),(1292,8523251547150365376681),(1293,11437260581316170539046),(1294,14631485535),(1295,12617996334815991488534),(1296,4259907893365913860200269024761600356676862018),(1297,8191327264457543295155),(1298,124826276897710865346371663),(1299,116561655308372),(1300,1058450378654703779),(1301,1720444883825385566),(1302,102265856663610),(1303,11437733457627709849622),(1304,1376382),(1305,1071983720075436227),(1306,119858042708058),(1307,1711436585126076507),(1308,127008760520775),(1309,8523224525002509721750),(1310,1711437685778645052),(1311,11275305081),(1312,11437355155259010629654),(1313,12617996334815991488582),(1314,12618144953603694714950),(1315,130857387614403),(1316,93091900048575593386844185),(1317,1720444883153936415),(1318,14093884496543492792351),(1319,11437481256048577101871),(1320,98967321780276),(1321,14020088513049399828509),(1322,12544200349672429731917),(1323,990912328840634522),(1324,12544222867670566584397),(1326,188180185373013794954013704196),(1327,4685914399168258334775),(1328,14630469673),(1330,8670974128423617978522),(1331,12080971835),(1333,1585320401457315857),(1334,14020579454888820318268),(1335,21103076649220553042591711637287256068),(1336,114912656949447),(1337,14228111453),(1338,8539765982244929684115486726070297),(1339,855784546461147305),(1340,116561320050837),(1341,14351949740946371952644),(1342,31057991499217333532818073915550196949525066727428),(1343,1747441190875791432),(1344,116559507824724),(1345,1376380),(1346,14905469169396917846062),(1347,98964167401524),(1348,1103504516601798815),(1349,193134968324319696343904960528),(1350,1523835),(1351,1693419986855043128),(1352,945892580172179104599559045199),(1353,102266662354996),(1354,571995401465880107155968999574),(1355,562166742543676782867392109377040691544068),(1356,15704457315),(1357,1693479911849508917),(1358,8523368657784919367830),(1359,65974523306025),(1360,102763306790157805840408601),(1361,127008827957397),(1362,117661972283475),(1363,11437553315291882373142),(1364,126456320434234),(1365,14499523693536048365572),(1366,12618144956902162472982),(1367,128654940856372),(1369,15532708005848333967410),(1370,12618117933655130808342),(1371,104576584825608357357985818),(1372,1040435979809603753),(1373,106390158035981836895903769),(1374,106389051208817217095852063),(1375,14757800630218742456355),(1376,1873567271356948535),(1377,335879),(1378,12617996333166656446483),(1379,11363464596172608577555),(1381,11437233557518980341782),(1382,109963646017594),(1383,1878068120326152227),(1384,999917329072120009),(1385,1342104577746755623),(1386,855786745484386458),(1388,15906717853),(1390,37782547861691507384213557),(1391,1004406083547381919),(1392,1751954682080706564),(1394,14020097521898660520021),(1395,117661972037715),(1396,56498437072915586417976205945428394004),(1397,1058472921193439433),(1399,12544182334724164263965),(1400,14020088513048594522141),(1401,12544330956260780974100),(1402,945879886451073128450752921647),(1403,7748727257969705503761091743334431),(1404,4464494904794943995929),(1405,855786745685754026),(1406,36876702051712625482858546),(1410,70729097265500169176367258),(1411,14020097521898660569173),(1412,71335294344902343740719266),(1413,1785979),(1414,100066162565269),(1415,15704457325),(1416,1711436585058967637),(1418,121510733455532),(1420,127007486189734),(1421,269893900405549592242462785540),(1422,8523364145386782736542),(1423,1040435979809628329),(1425,1076489519061254295),(1426,1040449724778799287),(1430,69823804839829100253487270),(1431,8523418197381021769911),(1433,103366643867802),(1434,1040432131183288470),(1437,14351828114618972332050),(1438,1071983719337238694),(1439,7527100343922078220436),(1440,1040449724778717363),(1441,1022418282630906004),(1442,68312057364085944201273480),(1443,14362280031),(1444,15704498299),(1446,1035945570563047519),(1447,14362312799),(1448,7859159753297432559780),(1449,15704514683),(1451,1917051),(1452,1062978719843868847),(1453,1040455773703495846),(1454,69277353517145),(1455,8670960626971926872218),(1457,9002929941811993804948),(1458,9002857885317668946068),(1459,9002929941811993845908),(1460,963872578731434007),(1461,102762273731957281123762196),(1462,117661972267091),(1463,14020363264514386231388),(1464,8707921672961711890605),(1466,14130777950053544157206),(1467,15436054649),(1468,100063678767157),(1469,1062978719843958959),(1470,117661972013142),(1471,106663500767381),(1472,100063611674675),(1474,1058466322244460613),(1475,963872583362273338),(1477,116560715554874),(1479,8523251547150365376687),(1480,1053958869426716765),(1482,15237262836703349227542),(1483,1062978719441445059),(1484,1017930078112612530),(1485,15436030048),(1486,1053944575775580218),(1487,855787295575711904),(1488,15704490083),(1489,954863184950042678),(1490,1099002567986700469),(1491,918838790138970266),(1492,37727575772185477789590034075093288755587667181596),(1493,102762273731957281459183645),(1494,66498816244650335071142069),(1495,12617996332616766644249),(1496,112162736890010),(1497,98964167139369),(1498,11585118262331840045098),(1499,8634112156673470488634),(1500,7600887321317233541270),(1501,8670956115124821647538),(1502,517250301749800934404749589343792422502404),(1503,66526963769361),(1504,1058448728917385385),(1505,8670965130571285889173),(1506,1071985918628880557),(1507,7870515798430138224314314291019780),(1508,1711437685778243629),(1509,1711437685778554957),(1510,1585320401323098129),(1511,116559172567189),(1513,10182981076687983411221),(1515,128657088397405),(1516,963886876812320857),(1517,61662227391855946120822940),(1519,900819985864548403),(1520,11437841561061196996633),(1521,846815670601227509942951673878),(1522,302086991662810618554680377394),(1523,14093884488297558581335),(1525,15436071033),(1526,103369872759398860715647058),(1527,1535796200598241372),(1529,4685936917166395187255),(1530,115461086585174478713471070),(1532,881511234947517659560595226660),(1533,1603372184301748292),(1534,2474696637213049435670816789774361),(1535,1040432680737775752),(1537,968387181864665239),(1538,1053941277240696884),(1539,11364014103501633921060),(1542,127008761045163),(1547,13422755943),(1548,126451958095957),(1549,116561655300165),(1550,69823841733316148160954516),(1551,126456051998774),(1552,1693419986250817561),(1553,130857387474983),(1554,8523328119890110709896),(1555,909835989534924979),(1556,116560447119414),(1557,8523413698179575169175),(1558,116556689055837),(1559,127006881923183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456925,get4 s2456925 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456925 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46608c846f1115 0xdba237c98f0549 0x13fc46e436f87d6 0x253c301862911a6) (w 0x11f63aa874f0c7a 0x2c3a2f4c5ad1075 0x216441f86198582 0x17a430c88548c8b)) (q (w 0x9645dc46198c8a 0xc8c19280228c8b 0x1aa62d688a68c8f 0x23123bfc5ad116d) (w 0x144457b47858b5a 0x1f061b6846a8f5f 0x140c3e5c5ad11b5 0x16b42da87a09077))) (q (q (w 0x22de12185e08f43 0x23e62fa88fd0891 0x94429f4485890a 0x11144e8867e8a7f) (w 0x24be2d688e291fb 0x8a4e0c57f0d51 0x13e24e8c5150a26 0x5260418b670292)) (q (w 0x17824f0c24313d5 0x8b40ee8221073a 0x28ec0b780230ba6 0x70458c81291432) (w 0x8b62d582c903bb 0x279621183310bc1 0x9924f5c58110a9 0x125c0a64a198652)))) (q (q (q (w 0x8b44f58b0e829b 0x15fc587422d8d52 0x161442a422d845a 0x215611587a08b0b) (w 0x26124f5c1c10ae1 0x102426549858952 0x1f744a64409881e 0x14243d0804f0b5a)) (q (w 0x18544c686290b66 0x16cc52688548c2b 0x28ee091890a90ab 0x4942a286a10ea1) (w 0x1a252dc5d3148e 0x7ac0f885e107d2 0x7c6011851d047a 0x2c6421188b70325))) (q (q (w 0x7c4044857f0d52 0x242c16f811d14b6 0x174c116825b05fa 0x16d433741f18b56) (w 0x29ac3d083ff12a2 0x1c4c509822b0076 0x253c486805501c6 0x180c39e87470c7a)) (q (w 0x20ec24b814d0736 0x2d243e987cb0b66 0x134201dc9330566 0xcd4212840307d2) (w 0x296c11d82e10602 0xec3c28447148e 0x174c11681f1180a 0x279435440e38b56))))) (q (q (q (q (w 0x38c18f80230afe 0x17a2071c5ab0ba6 0x125c2df81f18572 0x1f4c3e589331076) (w 0x178421180228737 0x100e2e982430442 0x87435387630c29 0x100c30c81cb1436)) (q (w 0x26842b88545035e 0x1f2c2e9855d0712 0x1e1449987d3061e 0x16ac0718b9d0736) (w 0x2bd430a40e3845a 0x1574301873d121a 0x2e74127830f0f96 0x270210ec22d1266))) (q (q (w 0x10a454e40e381c6 0x19a4354848b01aa 0x7c44c285bf0d66 0x1e143b187610d4e) (w 0x13fc187839b0f9e 0x38c3e186130ba6 0x8b4499824f0f96 0x17a625685e88807)) (q (w 0x18f430ac1f10c05 0x19a620b829d0e22 0x8b4499823d0bc2 0x17a43e980e30f86) (w 0x8f62e985ab0f96 0x15140e5866913c1 0x24cc1c786a10ae2 0x1f4c07187c3045a)))) (q (q (q (w 0x8c2e987cb0bd2 0xcc40c940e3847a 0x108c58c85e113c2 0x15fc60286a905fa) (w 0x8c07187850076 0x1f4c2018b9d047a 0x38e11685ab0ba6 0x1c4c5098a9110a9)) (q (w 0x1cf43a3863d129e 0x64e27f84db0c0a 0x17a411689330c2a 0x8b40f88932847b) (w 0xec523878483e3 0x28ec1708c050476 0x87417483210246 0x1cf44ba894f0c42))) (q (q (w 0x8b40f886030e7e 0x1f0c30285e901c6 0xec3c241f1847a 0x28ec2668c0513a2) (w 0xee04283210246 0x1aa42c28397000d 0xe6c3c28515120e 0x1dfc220803b173a)) (q (w 0x1f0c0f884d509ca 0x38c11685ab047a 0x301201dc7cb0fa6 0xc5451d87a114a6) (w 0x1c9c5ce85070616 0x253c3e1872f0c4a 0x1cfc39e819312ea 0x24cc30a814f0b66)))))) (q (q (q (q (q (w 0x2d242de80e3045a 0x17a43e5803b0fa6 0x15d44978b0f0f96 0x192c1698b3a8077) (w 0x1bfc25f81530146 0x11dc0998355179a 0x82c37684970866 0x25d402a87130c42)) (q (w 0x136c39f873d0e8e 0xec58740e389fa 0x54e1c084a08267 0x10cc252858f1395) (w 0x2934326419389b6 0x3ba0f8c7550ec6 0x15043ef421d8a86 0x3140048772845b))) (q (q (w 0x17cc2fc8464847b 0xcc6091892685a7 0x1334268840b0045 0x23a2198c3310462) (w 0xe6e49885750d46 0x168a201c0c70169 0xdd452244778b96 0x150c2a2807e8943)) (q (w 0xdbe1b7846a8b0b 0x15142a1807f1839 0x364482458f8bee 0x91c51740dd81ba) (w 0xca419380228bd3 0x8ec2fd432785be 0x1494068819a8653 0x346507848d06b2)))) (q (q (q (w 0x122210fc21f15c9 0xa9c4e886470812 0x2d42204c2c91016 0x3ca246c259058a) (w 0x3ce483894302e2 0x11aa2fcc4af00fd 0xd12067c369019e 0x139440843438686)) (q (w 0x24ea1a2c97513ce 0x15d441046158aaa 0x14415987f90ad6 0x1b40358053009e) (w 0x2e5c30a844100de 0x24c310803b09aa 0x26544ba860b05de 0x2042027c345100a))) (q (q (w 0x25d4027880d0f66 0x2002027c2cd05de 0xafc3f640518afe 0x13c2d5809280a7) (w 0x10243fc404f92ea 0x18c08789b71026 0xb344e88949099a 0x25f43f6406b810a)) (q (w 0x125c29587110c7a 0xeec03588090a06 0x23c04882ef000e 0xc3c3fc40079022) (w 0x78411782d90ede 0x442e78b590b46 0x20344118157000e 0x1fc4358881109b6))))) (q (q (q (q (w 0x17c42f78995057a 0x135401d85ab0be6 0x201404982ef0c42 0x25d4124860b068a) (w 0x11da003c81d009e 0x1c408a404f8a82 0xac45ba87ce80d7 0x1be3ff89e880db)) (q (w 0x12ec26181851419 0x1f843d289048123 0x8061008bb482af 0x1ac412480910ca1) (w 0x182c17786210126 0x1ac0c4409192ea 0x4540ad8bb51366 0x92422980bd0dfe))) (q (q (w 0xbbc31080930d62 0x137c4ba860b15e2 0x199c34b823d03ce 0x2b3c31b86530cfa) (w 0x1c35882490cf6 0x4dc04983db0052 0x25d430582ef0c42 0x16244ca82ef04fa)) (q (w 0x9244ba80930266 0x1f845708bc680d7 0x1bfc03582bf0172 0xf6c0148a05000e) (w 0x182c31081370126 0x924177827d12ea 0x19ec31b406b932a 0x24c1ed80070cce)))) (q (q (q (w 0x25d430582ef0c42 0x44077880a8313 0x133452b81f30a3a 0x454469814f172e) (w 0x10a426a810f0976 0x4631b867d1172 0xdec3b1871f0ac5 0x179c2788687012a)) (q (w 0x2852087c5c50c96 0x340c3810f0972 0xb6c50681e714de 0x194c47286970022) (w 0x221442b867b0e02 0xac415d87e111e6 0x27c0c480c5057e 0x4cc2c4806b08a6))) (q (q (w 0xa450280070d62 0x4dc04983db0b56 0x9f44ba860b0c42 0x364ca824905de) (w 0x193a035c0410045 0xac00384e10122 0x182c177862107b6 0x344ba80930412)) (q (w 0x2840ae806c8123 0xb3440980a7022a 0x18dc33e86b104d6 0x18841ed8209000e) (w 0x25d4049860b05de 0x42036c00d0056 0x1d745cb81e70136 0x75c0dc8b0f033e))))))) (q (q (q (q (q (q (w 0x1bfc03688850592 0x68c42b85510486 0x18452986530d2e 0x20f450a88dd0972) (w 0x66400386b10492 0x3410485ab0056 0xbbc31083db09aa 0x464ba80930c16)) (q (w 0x1cf408a894f1495 0x1a5c0a8819f03ce 0x18dc32984f10cfa 0x265412482bf1492) (w 0x82401580070d62 0xbbc31083db001a 0x1864ba80930c16 0x10d441980ef0811))) (q (q (w 0x154432786350dfe 0x1ec441b8a53033e 0x75c0dc809b00c2 0x1c12482c90196) (w 0x34104802b0332 0x1425c824307b6 0x4cc5cb85890022 0x182c177862109aa)) (q (w 0x11444ba80930b56 0x27c03040058882 0x199c34b86ff047a 0xbb431b86530aa2) (w 0x11440028b7904f2 0x1c35889950492 0xf6c00682090056 0x4430582ef0c42)))) (q (q (q (w 0x24c09985890972 0x2b1c030400592ea 0x26541778831057e 0x1394496883680db) (w 0x1624002855900da 0x24c00689550266 0x25d430582ef0c42 0x182002c4b90022)) (q (w 0x20d415f8ac70eba 0x18843328451132a 0x1864ba860b05de 0x1843d987d50121) (w 0xbbc1668011000a 0x56c100400592ea 0x79c053811500e2 0x19f435882490eba))) (q (q (w 0xac32986970c6e 0xbbc31083db000e 0x25d404982090c16 0x61425d8011801a) (w 0x343588bb51366 0x25d430582ef0c42 0xbb415f884080c3 0x25d430582ef0c42)) (q (w 0x1b600288f3132a 0x44004818505b9 0x154433e86ff00c2 0x188410483db0c6e) (w 0xb3447087b30126 0x25d430582ef0492 0x3401580070d62 0x23ca003c06d000a))))) (q (q (q (q (w 0x96c5a840098736 0x149a006c2cb05fa 0x1504575401187ee 0x18612e80828057) (w 0x1192036c25916c9 0xda4169407186d2 0x2c6402640918196 0x20540e0823f122a)) (q (w 0x1fb415c87f90aea 0x162c3f88243055e 0x28402987f48143 0x286306862880a7) (w 0x191a053c5031045 0x20040e08ab91632 0x1fc42ba857f102a 0x4a440a40c58b16))) (q (q (w 0x1fc42bf85751002 0x42a062c0c50b16 0x14c3c040ef81aa 0x1a2053c0a70217) (w 0x125c053410f8236 0x75427d85be814f 0x9944a184890ffa 0x174c04080ed1046)) (q (w 0x17d42a085450a86 0x202449f8b3d0712 0x15d440a8811014e 0x14406287f900a6) (w 0x13ec5df810a80a3 0x20440538809120e 0x15fc4008575102a 0x264c0778488818b)))) (q (q (q (w 0x180c085874709f6 0xe240628805093e 0x23c05388090892 0x15fc4008053011a) (w 0x1fc42ba88150376 0x14640880510b16 0x2072029c49506ed 0x1924024405180a2)) (q (w 0x2952013c051004e 0x196448c404989da 0x2364f382ef0eaa 0x23e39789d30c49) (w 0x47c08b83b900d1 0x21a2053c1f703de 0x2a8c14740c589ba 0x2c7c163899d131e))) (q (q (w 0x2a5a077c2590382 0x2894314822b0532 0x15455a80e1129e 0x12643d840e180a2) (w 0x4562ba87e08217 0xf423d85030fd1 0x1f8201cc10b0072 0xafc3d8403d8afe)) (q (w 0xae43d8410b8f72 0x1f842bf87c48237 0x5762c087b4826f 0x1dea0c2c5d30809) (w 0x61e3f087cd0922 0xac3ee8b110fc9 0x15401e81870f8a 0x1f2439f873d12ea)))))) (q (q (q (q (q (w 0xf608a87d90faa 0x61e0e08b19047d 0x1ee415c87c50f7a 0xf450386030afe) (w 0x2b0c3da81150fb2 0x1f243f087b1094e 0x1ce44dc821c807b 0x6261c482c911f6)) (q (w 0x1f8430184ad0f61 0x15401c41e78faa 0xe63ea81e70e7a 0x18942de822102b9) (w 0x1f444e887e90c0a 0x253c39f8975146e 0x1f943ea81e70e7a 0x241c27d83890fc2))) (q (q (w 0x1f6409b80390f9a 0xea0aec03d022a 0x1f8408a87d90056 0x57409b87cd0fca) (w 0x42c3f040398072 0x10c0ee403b8072 0x1f643d882c10f6a 0xabc09b87e1022a)) (q (w 0xee01e803b0072 0xe401d811b0f79 0x2a8c60e40398fc2 0xf630283f48077) (w 0x10b426b849f12bd 0x1b4c5778b1a8217 0x121a08ac0510922 0x46e01c822b1426)))) (q (q (q (w 0x3b201dc5f70075 0x112a09bc5430a8a 0x22120aec5a90816 0x23cc44c88e517e6) (w 0x7ce5c0889883cf 0x80615484830549 0x2af2104c57f1155 0x1faa10ec7af13c6)) (q (w 0xe432642218b9e 0x144325423d80a2 0x9e6028891684cb 0x16214cc0510c9d) (w 0x144329405980a2 0xb1e0288636857b 0x1de01c805100ed 0xb4e01c80510c71))) (q (q (w 0xb6602880390cad 0xb6e01c80510cb5 0xb7601c80511205 0x18d2176c0390c59) (w 0xe431843458072 0x3e01c800e86ef 0x1a0a1bdc0390d29 0x144337439b8072)) (q (w 0x14427843db8072 0x14401c8a6e87eb 0xe4028870887ef 0x14401c8a7c880b) (w 0x102e01c8a7a8813 0x1e6a225c0391555 0x1062232c03900a2 0x14434f44198072))))) (q (q (q (q (w 0x120e01c84c288ef 0x121e01c80511405 0x2c6a0dac0510369 0x144339449180a2) (w 0xe40288160892b 0x125e01c8ae082c3 0x129e02880391299 0xbe225dc0391379)) (q (w 0xe45de42f980a2 0xe409e44c380a2 0x13760288a8a827b 0x4ba270c0510af9) (w 0x144489412f80a2 0x14400544f18072 0x144096400b8072 0x14428f412d8072))) (q (q (w 0x14401c81308a3f 0xcfe01c833e8263 0x43202fc03900bd 0x9ca086c03900a2) (w 0x1440f8427380a2 0x14406e41f18072 0x14452e40dd8072 0x14602881568aa3)) (q (w 0x99201cc03901c1 0x1f3c09740e185da 0x1d543b184bf097a 0xd1416d412f8e0a) (w 0x46e388811a82af 0x15661f6812509a1 0x18722b5c75d11e1 0x7bc5d3457d8266)))) (q (q (q (w 0x17c62fb8a328b17 0x230a1fac13907e9 0x3224dc8390936 0x24c445460b834e) (w 0x15242d3460d90c2 0x18b60b880b28c2b 0x1a842e9894b0045 0x3dc0dd84108c63)) (q (w 0x18d636b82dc8823 0x16a20f6c54303d9 0x11a22eac5410baa 0x12c40a9463780fe) (w 0x18d631a83b082a7 0x285a100c2630401 0x1744615463982e6 0x19264d089071286))) (q (q (w 0x41e088810702f5 0x44604480850a39 0x8ea28ec25b15f5 0x2a241c8464b984e) (w 0x1936530884e8723 0x2e52327c3871315 0x17d4234465181aa 0x70459646538bde)) (q (w 0x3820e0c2c90252 0xb7205ec0bd0186 0x8bc0c846578d26 0xfe416c8a7e8323) (w 0x196e08f82e0845f 0x270c22c835d0259 0x1bec0bf89550ec6 0x124c12f84e0825b)))))))) (q (q (q (q (q (q (q (w 0x13fc4f687ce84bf 0x12fc0ad810c8927 0x1b04314822b012a 0x1cca270c4ff129e) (w 0x19e408946698346 0x19ce10f878a8cdf 0x238a01fc4e9007d 0xcea33cc0950b82)) (q (w 0x253c23045df8bbe 0x11863a387130e7a 0x20fa33ec2471595 0x1a0e47888871842) (w 0x18841bd83d50921 0x1d8c50985250c3a 0xdee30287110eaa 0x93406c80b9006d))) (q (q (w 0x3662fe869a806f 0xf562fe825d0f75 0x182248c57f10ed 0x172c1ef80830be2) (w 0x118408d46958486 0x2a44086411b8c7a 0x1a6e3a3871308c2 0x18de07b85fd0c6d)) (q (w 0x7ea34fc5cb0bc1 0x1222354c2e3181a 0x512358c3890892 0x15d4469414584ce) (w 0x233a384c8cf04cf 0x16042ba884f0e02 0x91c468887d11a6 0x228239cc2770eba)))) (q (q (q (w 0x12b441a47738afe 0xbe23bdc8cd11a6 0x17f43dd477f826a 0x1e163b988d28f03) (w 0x234c43382bf1069 0x1e860b28b9e8f37 0x1ec646982b91069 0x233c3d8818710f9)) (q (w 0x234c2bf85751142 0x61e4698a350f36 0x17f407b897b0c6d 0x50c0b386448f37) (w 0xb1412c86470676 0x2334332837a8f63 0x61c301863d0f2a 0x16cc13c47b391a6))) (q (q (w 0xf44520832e8f6b 0x22fc43e88d3106a 0x113e18f844e8f73 0xed41df810f1761) (w 0x53c1d2802310fa 0x1ef60fa81ef11a6 0x8c1da83bf021d 0x29e0fa81ef014e)) (q (w 0x8a087c24715e9 0x8e41dfc1730826 0x213c4f588ce8f87 0x1f1646985810aea) (w 0x15fc4678b3d1141 0x18da3e4c8d30aea 0x1c607b85fd00e2 0x2c8a3e5c0f10911))))) (q (q (q (q (w 0x2c7c326416b82d6 0x5c44a187728f9b 0x6ec0c847d191a6 0x103c5ad815d1376) (w 0x843e8851b0826 0x129a0aec5170a92 0x253c48687d195ea 0x16fc30185090e7a)) (q (w 0xc3c0c388d3119a 0x241c45047d3849e 0x233446984a90f56 0x1c16288668953) (w 0xabc46986030e7e 0x26bc0fb816a8fab 0xa9446a87d51122 0x12a41318789038e))) (q (q (w 0x172c4d7416b82ba 0x162430287d31122 0x5ac43e88d50aba 0x57646b815d0952) (w 0x293a037c06f0951 0xc7416e887d048e 0x294c5e5889104f2 0x17f443380050cf6)) (q (w 0x5ae0c388cd0f2a 0x1f4c43e8b251375 0x260c0b583291122 0x26342de8a1d0a12) (w 0x253c48687270c52 0x180c23e873f0e7a 0x2354585818700de 0x234c46b815d0616)))) (q (q (q (w 0x15242c48021119a 0x261a037c7090aba 0x233446988bf0f56 0x964152415d830e) (w 0x23b4324416b858a 0x1d7433282e90bfa 0x25d430982cb0afa 0x61c3bd86030e7e)) (q (w 0x162438488d511a6 0x98e4698a350f0a 0xa962d882f10275 0x53434781af0f71) (w 0x23b446b8a1d1346 0x213c17485fd0596 0x15f42c0875d0cca 0x162430988bf119a))) (q (q (w 0x24344a7873f12ea 0x61c301873d00aa 0xf4446987ab11aa 0x1f321e8c2630e12) (w 0xf4446b89a30616 0x61c301873d129e 0x22fc2c488cd0c26 0x1c2446982630f56)) (q (w 0x2344380864c84c7 0x15ca1e8c70904c6 0x7dc1cb81cb0d76 0x150401285a30b42) (w 0x1eea0e5c02b0b96 0x280433285fd00de 0x1cfc4ba81cb0b56 0x150446981870c06)))))) (q (q (q (q (q (w 0x2c2c3e9889104b6 0x235446b855d0ef6 0x98c46883d110fa 0x33410b83048397) (w 0x1fac2d0852300ca 0x147448580a702ca 0x1ecc5fa830b0bfa 0xbf40e58a1d02ba)) (q (w 0x235c58587d31122 0x1cf44a7887d04d6 0x61c1e8877b0c06 0x15042ae88d511a6) (w 0x57613188d10b96 0xa4c14782cb0355 0x1c220e5c2fd04b6 0x7d4407415d82ba))) (q (q (w 0x8ec17082df023e 0xcb451a411f9452 0x12a4458421790fa 0x98e46688d3093e) (w 0x1cf2182c02b0ee5 0x22c40a8893d0ca2 0x21f40998099106a 0x1f140d789ff1142)) (q (w 0xe3c20987c90afe 0x234c28b88d70a36 0x233c0ae8867119a 0xf4646a818704ce) (w 0x189401581f111a1 0x253c46b8b0b0a2e 0x20d40a8873d0c7a 0x213c450846710fa)))) (q (q (q (w 0x234c3ca85810afe 0x233c0ae8867119a 0x5cc27d88d504ce 0x18920f8c3d102e2) (w 0x1cf44ba894f047a 0x2f2c46643d18e7e 0x180c39f88d712ea 0x2354469818704c6)) (q (w 0x119e13388cf03e2 0x29c599810f10f9 0x168c13c81f705ba 0x16ac10582e90b42) (w 0x118430e86211522 0x1cf4486894f0f2a 0x235c2a087470e26 0x23344ba8b0b14a6))) (q (q (w 0x1cfc00388910b96 0x234c0c382630c06 0x7c40ae886711aa 0x82e2338267119e) (w 0x253c11583051439 0x180c58588d70e7a 0x99c46781f104c6 0x172182c8d3030e)) (q (w 0x68c0cf80d5036e 0x203c0bb873902ea 0xfcc4cb830b0632 0x1af418282dd094e) (w 0xa6415e82790d1a 0x1d1c38989950f2a 0x119c4ba8a530b12 0x29c012861b119a))))) (q (q (q (q (w 0x199403785a30f7a 0x1cf44a7890d0416 0x15042e585ab0b42 0x1c4488b0b11ae) (w 0x7c413186030e7e 0x234c0c38267119e 0x19ec0ae886711aa 0x180c39f8b0b12ea)) (q (w 0x99c46781f104c6 0x219c46a88d3030e 0x17a42b9447d82ba 0x5dc0ba835301aa) (w 0x265c185880f023e 0x2bd416e84a707e6 0x1ef4599887d048e 0x942d085a3014e))) (q (q (w 0x1c4c39e890d129e 0x172c2a085890e8e 0xba4105866500de 0x11f451e82f504f2) (w 0x22445858a5311ae 0x25d40ae8867000e 0x7c413186030e7e 0x234c0c38267119e)) (q (w 0x1e5423388cd11aa 0x14244fd862480df 0x233c2cd806e8417 0x291c07a44a984ce) (w 0x8c0bb811702ea 0x265c1858297023e 0xb74253847707e6 0x12a43a081f5060a)))) (q (q (q (w 0x1cb403789670416 0xba417a82bd04f2 0x172c233847d147a 0x162446b8b0b14a6) (w 0x253c4ba88cd0f2a 0x22443a387130e7a 0x98c301873f000e 0x61c13388cf03e2)) (q (w 0x57443388d511a6 0xf4428382dc80df 0x3d4526821681eb 0x1c448873d129e) (w 0x234401f80e904f2 0x1bc3eb8a530f2a 0x1cfc4ba815d10ce 0x233c0f882630c06))) (q (q (w 0x2354469818704ce 0x43c10b403f919a 0x1cf4486894f007e 0x180c39f80071122) (w 0x99c46781f104c6 0x57443388d3030e 0x235c46a806f0fae 0x1be1268344807f)) (q (w 0x1a12074c3d306c9 0x152403d400f801e 0x45e13c86e080f7 0x180a08fc2410435) (w 0x15240a2415d96ba 0x5d649c855a828b 0x1f0c17285f70421 0x2c54269830103de))))))) (q (q (q (q (q (q (w 0x113c5af83c109e6 0x1efc03441878882 0x7c62d088ff0772 0x6460c8823505c5) (w 0x792108c8250ec1 0x63c10642178cae 0x8362a38b08831f 0x24f210dc2830bf1)) (q (w 0x97451183810c5a 0x23c43808b76846b 0x23c44ff8b768483 0xfb41e084d3081e) (w 0x98e47a8b531616 0xdd43a6864b0169 0xfb427d84c508ea 0xc1611d80b484cf))) (q (q (w 0xf0c11d83010661 0xfb454684d10776 0x214c12088868773 0x23c443882eb0566) (w 0x1a0c18e890a8483 0x2a342f1895f0482 0x2bcc4aa873f17b2 0x22ec47888c9016e)) (q (w 0x1d1c120864085d7 0x99c1ab86e906ea 0x113c170890b041e 0xf0c39884fb04c6) (w 0x178c47880b50a8e 0xfb446488bb151a 0xdd45c2420f8772 0xacc27d86410cea)))) (q (q (q (w 0x8ec43888870e62 0x99e478825b04c2 0x83c17381f513a1 0x2a34131844f0e62) (w 0x2dec1f78ba6841f 0x99c46443d383ea 0x113c10783d313a2 0x151c1e1873104c6)) (q (w 0xee426a88bb151a 0x83e1f68a8d060a 0x113c39f890b0481 0x11644af895d12aa) (w 0x178c47888bb05d6 0x90605b84d5151a 0x2c540c384f30b15 0x61c120820e830f))) (q (q (w 0x6a107ca8d0772 0x98c0b8844f07a6 0x2a342a383c30e62 0xba457c883e82e3) (w 0x23c448582e110e2 0x906546823b0bca 0xc74190895d01f1 0x2a340b88241089e)) (q (w 0x8ec5dd40f99176 0x134422783bb0786 0x3e20b8c3ed16be 0x2a341078171030e) (w 0x474091822081f3 0x5c401080f882e3 0x5c654685470786 0x8c438a82630045))))) (q (q (q (q (w 0x61e546814b0282 0x61c494812501f1 0x61e54681710476 0x2a3409185cf1239) (w 0x48c2e7420f898e 0x151c3f58a8d0443 0x474263820f024a 0x8e400d420f951a)) (q (w 0x2dc410c82e315be 0x6e209854703de 0x2c5446f849f1175 0x6c5e2424191e2) (w 0x1cc426881710482 0x6e54683c3089a 0x169c2fa83bf09a5 0x2b5417282390432))) (q (q (w 0x1814004417183de 0x39405a82eb0433 0x1f0c17381f513a2 0xfb42ac84d5162a) (w 0x8ec0b8841314ca 0x16c38a4171951a 0x133c1f681f70c2a 0x16e546817109a6)) (q (w 0xf042cf844f05cd 0x16e546823b00b6 0x24742ac824101f1 0x2a3417f83010776) (w 0x2d207cc21900b6 0x5cc0b784d31786 0x8640c3417187da 0x5c4011895d11ee)))) (q (q (q (w 0x7bc1f68331162a 0x9a417082e50e2a 0x2a3411d805b01f2 0x16c10c801a80b7) (w 0x83c4b38b968037 0x16e546801b023a 0x3e654682210035 0x16a409f83c1089d)) (q (w 0x4940fb854901f2 0x2a3400d805b0476 0x29c2d0401b9616 0x8ec32d405b8b46) (w 0x6e00d8b56814f 0x3e61f3839f084d 0x239209fc575182d 0x1c645fd41718936))) (q (q (w 0x3240638b9882e7 0x15d441c40ad815a 0x17f41b786368193 0x12fa0c3c0f700fe) (w 0x28c56286e70dd6 0x1492051ca1f0866 0x2094252870f0796 0x136c434420f8b66)) (q (w 0xc8c00b421990e2 0x143b040179016 0xae441c40058f9e 0x8862ba8603183e) (w 0x180c2ba8a9b150d 0x90630886288473 0x1e92131c4d3007d 0x214c42b42678da6)))))) (q (q (q (q (q (w 0xb8e543886e84d3 0x2cfa0cbc19711e1 0x174437e42e58596 0xbfe2f788ec85d7) (w 0xc9a182c2c50c89 0x10fc208432184c2 0xc8e1918a76864f 0x13c2181c0670605)) (q (w 0xb2c5ed402d805a 0x9ce01482728663 0x2f2000c00101b9 0x25843d240298052) (w 0x3764e688f0817b 0x3aa0d6c0cb0359 0x110c06740eb8296 0x236124808c819f))) (q (q (w 0x11fa0a5c6070549 0x2f2c26142a58bfa 0xe7e30484a486df 0x43a1dcc6090fc5) (w 0xc28f410f8566 0x7c622181f08007 0x97a071c60901c5 0x10cc096425f8a06)) (q (w 0x83e274820e825b 0x1882098c5eb0261 0x6c52942b38036 0xf4e220803e877f) (w 0xfa1f7c447007d 0xeec01f43ed87da 0xf0e1e1803e8777 0xfa1d9c3b3007d)))) (q (q (q (w 0xf0401f440f8a26 0x104628a803e8783 0xfa1dbc3b7007d 0x48c01f44138992) (w 0x47608e803e8247 0xfa213c4f5007d 0xef401f444189e6 0x496092803e877b)) (q (w 0xfa090c121007d 0x132c01f4443899a 0xfe268803e888f 0xf12095c4b90255) (w 0x12e400f43c58972 0x113625c851a803f 0x307222cc4b909ed 0x1ec02d44678bee))) (q (q (w 0x18e03180ea80b7 0xd82075c4b10469 0x18440474235885a 0xf6281803c811f) (w 0x7c2001c24b0005 0x10ac12f41f18a8e 0x4b6285812c84bf 0x2772098c24f0261)) (q (w 0x71c2374361837e 0xb8c301446f8a8a 0x7f611981fc88eb 0x232447886411175) (w 0x2ee05d802c8467 0x239223ec57910ad 0x444221447f8aee 0x15142a1812513f2))))) (q (q (q (q (w 0x231c5f388e513fa 0x44613088dd11d6 0x49e2238127007d 0x22a224dc58310ad) (w 0x12a642b84a58b06 0x12e6208840f0045 0x130e042818f0bb1 0x63a22ec55308b9)) (q (w 0xa520c7c7a30462 0x13fc1bd44c589f6 0xb9e09282e6898f 0x85a264c31d173d) (w 0x90c0ec42178446 0x1d2c208863083b3 0x303417344cb8e86 0x133611d80230ea2))) (q (q (w 0x98c22183e3078d 0x11e1a98046878f 0xb62158c2b11079 0x4942214353862a) (w 0x2e3c60182a6899f 0x13461a286e2854f 0xfa269c44f05c1 0x269444244f1823a)) (q (w 0x13d626a844689e7 0x253c27f84db0235 0xd942ad411b8e7a 0x10d402c82710d92) (w 0x19ec30f8bcb077e 0x276438b89750dfe 0x2694158886e84e3 0x9d42ad42b189e6)))) (q (q (q (w 0x1bcc22b845f0bce 0x139458387550e32 0xc5418b83da84eb 0x18944e28524862f) (w 0x29e18080a689e7 0xf0c1dd844f0046 0x150403d85a10782 0x2acc1a24025804a)) (q (w 0xb1c35a407b8906 0xbee27384e305f6 0x2b0227bc3c1089d 0x15144f94513800e) (w 0xf7c538869e8a2b 0x151c2d0451793fe 0x17c195451b8786 0x147e1cb85a08657))) (q (q (w 0x4922a4c397139d 0x146e08e851b1252 0x291c21283e91759 0xdae1b582430bc2) (w 0x1fa2acc4df0ad9 0x15b62fe825d12b2 0x165c2ca85c1075d 0x137c5f78234875f)) (q (w 0x247403283c4846b 0xab2032c0211252 0x8ec18e81c7003a 0xf04223401d8042) (w 0xab61b481ec8043 0xb5e2f582d7097d 0x57a1e2c1c70401 0x4ac05a415f82c6))))))))) (q (q (q (q (q (q (q (q (w 0x58e1db807e8257 0x3dc100c1b90401 0xa941494573887e 0x15fc45142a5895e) (w 0x25cc3c588c0895f 0x13f427f88ca8b17 0x19222cdc52509fb 0x13fc460459f8b0a)) (q (w 0x165a2d3c9110c4a 0x1d942ea45b1840a 0x178e2c285fa8bb3 0xf8623683e1007d) (w 0x146e28d81230b9d 0x8b22e7c3bb007e 0x2a12116c5cb148e 0x17a61ff85e580ee))) (q (q (w 0x21aa2fac11d05c1 0x1ba2fcc5750056 0xfb4267406f8496 0x18162158038899f) (w 0x15a43af83831431 0x99c3c846079296 0x1486290877c84cf 0x243435980d50529)) (q (w 0x3ec29546098e7a 0x15fc26e833f045e 0xb74086825704aa 0x2ab40cd86ff14b2) (w 0x255424f842b0f5e 0x66e4a7822b00aa 0xcfe5528bed1195 0x18d200cc4e30031)))) (q (q (q (w 0x12f4115850d0682 0x121c389801908ae 0x11844aa86ed129e 0x183c39f873d0e8e) (w 0x135c1a0c4ff085a 0x2dfc1818b0489bb 0xa4357450d9006 0x6cc0f4818a8053)) (q (w 0x184e55186528c23 0x18aa30acbb304d1 0x18ae285878f0f0e 0x30ba316ca330475) (w 0x1504324463186ea 0x18de07580828c6b 0x16fc5b48035111d 0x180c39e8055121a))) (q (q (w 0x16fc27d8608806b 0x19065c3876c8c13 0x8422181230045 0x20dc32f88c08043) (w 0x293401c464590fe 0x178a01cc42b129e 0x135c0e145e3887e 0x12e4010464b885a)) (q (w 0xfbc240464d87de 0x169a328c4fb09fe 0x191c15346578c1e 0x8bc02b839a8cb7) (w 0x15e54885250a4e 0xd421cdc11d174d 0x6640ec465f820a 0x190c1a88733035e))))) (q (q (q (q (w 0x199637786f7121a 0x119401380d70211 0x139c22d8733034a 0x1bd44c9864309c6) (w 0x91c37385ed17fa 0x2dac13241098182 0x1ddc10385570816 0x25544ca809704f6)) (q (w 0x225a04bc2470182 0x1242232c8830b7e 0x4841e344e386a2 0x8dc26589b90822) (w 0x55a1e3c2eb0712 0x118429f809d075a 0x42c34d8ab7097a 0x1cfc37684d7085a))) (q (q (w 0x18942e0822b12e6 0x183c301873d129e 0x140c01c409d89fe 0x22a2085c8c51106) (w 0x15e42c188e50c92 0x139e121893482af 0x1c44680d31501 0x20ba2f6c6030e7e)) (q (w 0x10bc070460f8afe 0x1dc437f80450eee 0x6c1238975132a 0x22a4380849a808b) (w 0x32c1f6892081c3 0x15a435f8383038e 0x15a2321c5cb0a82 0x172c2a086430942)))) (q (q (q (w 0x4744b3851a8943 0xba428d8b328ceb 0x30c4c4451b8b56 0x30e00d82f709de) (w 0x2192342c31d1131 0x21cc099803d0bf2 0x21cc04c8a8f10e2 0x21322fcc87110d2)) (q (w 0x16045188851007a 0x2142346c6031506 0x2a0c2c081330132 0x1a36346802b1262) (w 0x1a3e44d832d110d 0x115c22d84e51255 0x1a3c00a8af1005a 0x91c125824d0d1a))) (q (q (w 0x25542fc85eb0492 0x6c301873f12ea 0x14d4024802888b7 0xd24000800a8053) (w 0x1bfc01c8a250f5e 0x1fcc119822b159e 0x1cfc5a78b6d1192 0x180c39e8055129e)) (q (w 0x2e00d88df11ea 0x182416e82fb1521 0x36c0cf81a50896 0x301c37f8af9021e) (w 0x2e8447c883f110e 0x2c01583890312 0x17e41c988f511be 0x1cf4486894f0aba)))))) (q (q (q (q (q (w 0x26544a387470e26 0x116c34686030e7e 0x172c012400b8036 0x15f4024c5ab0073) (w 0x232c447842d1402 0x25d457e86ff16fa 0x14dc01442338036 0x114c02240298bce)) (q (w 0x15f45d18a7317ae 0x1bfc119802b0312 0x30c00380150052 0x116c4a3868d0016) (w 0x1cfc4aa8975132a 0x75400d85f90c06 0x15d447384568017 0x17ac125824d005a))) (q (q (w 0x25d4578801512aa 0xa600d86030e7e 0x45c06085510a59 0x2f2c2308a9115d2) (w 0x236447388e90132 0x2bc401489470aea 0x253c3898b77002a 0x1d1c4aa8975132a)) (q (w 0x6c301873f0e7a 0x17e41c9800b1832 0x22ec2f688628017 0x2cd2005c1d50016) (w 0x1604556884301aa 0x314432837b02fe 0x21c4272877d0562 0x185200ac869093e)))) (q (q (q (w 0x2a4a014c2b10312 0xa400a82610252 0x563cf88730562 0xa60e085430359) (w 0x68415f82af0192 0x5600580150562 0x218c0d080291235 0x2c15782b1002a)) (q (w 0x2d3c30288c88017 0x23d44a78a4d0f52 0x82200ac01b11be 0xd04024402d8016) (w 0x22b4445857d0c3a 0x12bc2bf84e51622 0x25d437c802d000e 0x2c25186030e7e))) (q (q (w 0xb600588a50036 0x2294022c04d09cd 0xac400586f90342 0x2c513402d805a) (w 0x4b4250400b805a 0xb60158643118e 0x1a04371817d0021 0x17ac037862f1756)) (q (w 0x11544e540498036 0x6c272804904f6 0x1c4c2ad835d06c6 0x1c643798659129e) (w 0x15f43aa874f0eb2 0x1e940168b0f1532 0xe4c47888dd09ca 0x18a2016c01b11e6))))) (q (q (q (q (w 0x29643878761062e 0x10ac12f805f0a9e 0x13943d28b47118e 0x91c47988f111ba) (w 0x19a441e40498036 0xac2be87550cb2 0x30c4d582f50092 0x68c0168885048e)) (q (w 0x6c47888dd09ca 0xa61648028805b 0x13945a3891f118d 0xbb2024c8f111ba) (w 0x10bc32c87210eee 0x272c3aa85870862 0xac5878a990afa 0x91c41e80c10092))) (q (q (w 0xb442b8029110a 0x2374272886f0f4a 0x6c2ae839311e2 0xc742a38078805b) (w 0x187202fc89913fa 0x1d542be86210a36 0xa5c37786f309c2 0x2a8441e41298036)) (q (w 0x17ac12488990252 0x4a647884e510de 0x5f618e87a11665 0x262417482ef1132) (w 0x23c446e84e50182 0x215c094883d0036 0xb447288f30af2 0x1dda0d0c86f11ba)))) (q (q (q (w 0xc54028840912ae 0x36c54881b50536 0x25c352870f0ec2 0x2624218842f05ea) (w 0x13943d280c10212 0x30c479853111ba 0x20f400d88f1048e 0x21bc2bc81a1110a)) (q (w 0x75401688e50726 0xb600585ff1172 0x25e45480450935 0x231c024842b0655) (w 0x6c47888dd09ca 0x2dbc22483288093 0x25143aa8515148e 0x115c5f286f30a5e))) (q (q (w 0x15f2061c01b11e2 0x19943aa8899045a 0x12dc06080330de6 0x22e446e84e5107a) (w 0x6c47988a911e2 0x12a402480c30852 0x17fc04b8885048e 0x306c47884e510de)) (q (w 0x22e401688a9093a 0x11fc00588f311ba 0xb6005802d1152 0x21bc0148a9f10ad) (w 0x25c01682b10016 0xce01682b10016 0x18a4115821d0219 0x10ac24a81cf15ba))))))) (q (q (q (q (q (q (w 0x13943d28b47118e 0x6c29888f111ba 0x88c046810c8093 0x142428385950aae) (w 0x1d5c4ed863f0666 0x23ac2be869904ea 0x23cc47884e5161e 0x30600d88e50a62)) (q (w 0x171c061c37d0ac5 0x112c02881af0d9a 0x67c55d8a9103ae 0x1c3c38e87610332) (w 0x13943d28007011a 0x10c441e853111e2 0x30402f801b085e 0x4a44c08bfd07de))) (q (q (w 0x20f415d88570486 0xabc47884e510de 0x14c447982b1052e 0x6c238839311ca) (w 0x21bc2ff81d50092 0xac414b88dd1172 0x2c47288f3005a 0xcc4728c170066)) (q (w 0xa4022400b8016 0x1f42016ca510053 0x217c4fa830f005e 0x4cc2d685cb004a) (w 0x2174438855d0b56 0xce00d890d129e 0x2194024c0e30c05 0x152c43086350ed6)))) (q (q (q (w 0x4cc2d988690afe 0x17e3be88710016 0x28043aa863d08e9 0x21c402f8219011b) (w 0x16745d3405f90e6 0xcc39e84748183 0x165410182f88067 0x156a06dc01b0e5e)) (q (w 0x99410382030b62 0x2abc06d81610d86 0x1df4005845110da 0x8ac2f440db8036) (w 0x21940628951029a 0x293406d85890056 0x1c5c392894f00aa 0x180c09d873f0e7a))) (q (q (w 0x21a417184e909d6 0x218441488710aba 0x15fc019808d0036 0x21cc02f885d10e2) (w 0x124428402d805a 0x1de401587ab109a 0x21242a581330b66 0x562019ca830b02)) (q (w 0x214451b87550c7a 0xb40198a830b02 0x250c25886128067 0x232426a80498c92) (w 0x20fc0cb87830a4a 0x237c01488870016 0x130404d866e80bf 0x291c07984d905ba))))) (q (q (q (q (w 0x16f411783f90796 0x5ec312805f1192 0x65c27f87830b7e 0x15fc455883f11be) (w 0x15438983a5021e 0x1d1c376894f121a 0xb4005873f0e7a 0x6c0198029110e)) (q (w 0x17c0cb860280bf 0x1ebc11585e480bf 0x10cc28589110a1e 0x23600d8055129e) (w 0x28dc26d85ab09e5 0x1cf44a7873f12ea 0x26e00d87470e26 0x3162d585170265))) (q (q (w 0x162c311809b0c89 0x1544a785a70f56 0x6c12180290e7a 0x2a8c26a834e81b7) (w 0x12c44a1837f0afa 0x6c238802b0c92 0x12bc0628a3681c7 0x2c12180db01c6)) (q (w 0x17c019873f12ea 0x116456c85e080bf 0x174c22683eb0846 0x4dc551865308d6) (w 0x1924483894306fe 0x12ac06dc43f0056 0x2c3d5848b0486 0x17e02f86030066)))) (q (q (q (w 0x23840ae8977146d 0x23d4351813311ea 0x36a019c03300be 0x94516405f8962) (w 0x962d581330b96 0x140c363882701d1 0x4e41eb83f50532 0x9bc09e86fe81b7)) (q (w 0x42600d819f0a9a 0x156c2f385351441 0x2f2c13286cb0212 0x1de4426885101b6) (w 0x1544a787170b02 0x19ec3a387130e7a 0x25d430f8a010272 0x6c3d586030e7e))) (q (q (w 0x114454180250afe 0xcc016855d0016 0x7d41cd402594ce 0x19342db8967063e) (w 0x38c42440db8072 0x2c301873f12ea 0x16041ad88508253 0x960128a830252)) (q (w 0x4a62d580390265 0x170409cc19f042d 0x14cc378855b0b2e 0x6544a841598036) (w 0x2324443883f01ba 0x243402a86250b7a 0x2d3c301873d129e 0x37600d80290f56)))))) (q (q (q (q (q (w 0x250c09b83610971 0x5ee32489070712 0x9400580dd0412 0xd44d140dd8066) (w 0x2e1c4fa8875133e 0x4a42a08893111e 0x1cf44a780290266 0xd600d87ab0c06)) (q (w 0x56414f870711b5 0x91c41b892301be 0xf3c1eb802910fe 0x21fc46083f5074a) (w 0xa4290800b08a2 0x24344a787250e2e 0x187c500867b0e7a 0x1cfc4ba8007006a))) (q (q (w 0x56600d87ab0c06 0x18a4115859108ed 0x65600d89d31056 0xe44b3862d0be9) (w 0x140444788c50a82 0x189418585bd07fe 0xb6407a8507131a 0x654526810f07b6)) (q (w 0x253c0e68393004e 0x264c39e8055121a 0x99417487470e26 0xbdc014852104f2) (w 0x25d400380350c3e 0x6c3d586030e7e 0x13c408e80c0832b 0x231401c85b712ce)))) (q (q (q (w 0xc2c1ff8501111e 0x3d4283898d0c4a 0x293408783db05b2 0x99413c81950922) (w 0x135417b81591796 0x19ec01a8a010c3e 0x253c48680550e26 0x1cf43a38975000e)) (q (w 0x1eac30185210e7e 0x6c014800b07a6 0x183406d88a6806b 0x251c13c80f50afe) (w 0x12441238a4d021e 0x28045e583bf09aa 0x26544a7890d0cf6 0xa439f873d12ea))) (q (q (w 0x30600d800b02f6 0x12bc06084ab0c05 0x90c01a817b018a 0xcc01680dd0016) (w 0xd64988025804a 0xc6c11382230315 0x1adc17681090b22 0x9c1328841066e)) (q (w 0x1bfc4b4843709d2 0x264c17a82f70a7a 0x14cc1238975121a 0x1cf43a3897f0276) (w 0x2224465866d0e7e 0x5ec0ae813311de 0xd40e686a303b6 0xcc016800b0726))))) (q (q (q (q (w 0x9447087ad11ea 0x29402e402d8036 0xb43814033835e 0x6bc0ec4025804a) (w 0xd60128b76805b 0x1544a787af1751 0x186c2ad405d8036 0x15fc25d83651522)) (q (w 0x4f40cf800304ee 0x1742f385eb086a 0x8ac14c82650d8e 0x1c4c5098bcb0cf6) (w 0x1c5c4ba8995129e 0x1cfc39e87470c7a 0x2d343d588c30c06 0x17600d879d11b2))) (q (q (w 0xcf4164831d00f1 0x1e74123806f1102 0x19344cc834e80df 0x28dc13d84d5016e) (w 0x28242a5854d0c3a 0x225414c806f0dfe 0x1c5e583bf0cf6 0x11c43ce8975132a)) (q (w 0x6c45284b10c66 0x30639f823880df 0x21ac02e88d900de 0x1be0058451004a) (w 0xc0a884ad0135 0x185a001c4ff0906 0x8ec07d82e105d2 0x10f4256833d132e)))) (q (q (q (w 0x19d414f80a501ce 0x2084471830b0632 0xb1c2f580f5094e 0x1e7413c86b90cd6) (w 0x1c4c39e890d112a 0xeba04dc01b0e8e 0x179c2d685970696 0x26c11c40a58036)) (q (w 0x6dc0f280a50416 0x9e4394868b0e4a 0x160413286d50d22 0x90c0018abf000e) (w 0x1bc4ca82990c66 0x23645e583bf058e 0x11c44ba867b0f3a 0x1144012886b00ba))) (q (q (w 0x1e2001c01b0016 0xb2418e86510702 0x2bd448782388137 0xc115809b1102) (w 0x18cc00388950bd6 0x236403788a50962 0x1144012886b00ba 0x8e2001c01b0016)) (q (w 0x9400187630c7a 0xd401288e90182 0x961e082628007 0xb84118844f0972) (w 0x136c27040358cea 0x16dc2e7405d8036 0xec4260406f8882 0x29600d843909b6)))))))) (q (q (q (q (q (q (w 0x1842001c5750005 0xaf42418697033e 0x30612385310532 0x36e03786751761) (w 0x1a41e18427007d 0x2e9c17081ef0476 0x37603786750602 0x19d406e84f7007d)) (q (w 0x2fc4c440e787a6 0x6c177824909d6 0x3ee2da87b481eb 0x19d4227840f0049) (w 0x1382012c43f01ba 0xb74526815b014a 0x136c02c80fb0db6 0x18a436085b30b6a))) (q (q (w 0x29600d84ff129e 0x1652087c01b0c3d 0x6c30e411d8036 0x54600d8628827b) (w 0x165a0acc01b0979 0x6c25f415d8036 0x65600d86268317 0x26b20d0c01b0c49)) (q (w 0x6c4d141ad8036 0x6de00d8a10836b 0x284a0e0c01b1499 0x6c37f41db8036) (w 0x7be00d868883cb 0x2a42103c01b0db9 0x6c4b8420b8036 0x86600d898c842f)))) (q (q (q (w 0x153a0e7c01b039d 0x6c09d421d8036 0x88e00d867a8277 0xba0aac01b02a9) (w 0x6c3b8402f8036 0x8b600d89ca844f 0x2762117c01b0b31 0x6c5fa42338036)) (q (w 0x92e00d85388473 0x14f2126c01b0a75 0x6c115425f8036 0x9be00d8a248457) (w 0x64a13ac01b1355 0x6c04a41938036 0xb8e00d8af4812b 0x15f217dc01b0685))) (q (q (w 0x6c4eb43178036 0x4be00d812e8633 0x138218dc01b0a7d 0x6c23043298036) (w 0xcde00d86788657 0x28a1a1c01b07a1 0x6c10740a38036 0xd2600d89b0841f)) (q (w 0x13ca08dc01b0235 0x6c138434f8036 0x1ee00d807a84e3 0x156211ac01b0469) (w 0x6c16b435b8036 0x66e00d819a85af 0x15a1b0c01b0c55 0x6c08540578036))))) (q (q (q (q (w 0x42e12180c48037 0x1b04243815b0315 0xdfe4b383968317 0x111c26781231281) (w 0x6fc0dd84b90886 0x68c42b817b03b2 0x7620ddc43f0332 0x11440bd800f0066)) (q (w 0x171c0ca403388e2 0x25452583f705ba 0x1c07a876101f6 0x14a207ac5b30b6a) (w 0x45c16e81bf82aa 0x1c443b180950456 0xb7438681be83b3 0x2541158117014a))) (q (q (w 0x13fc26d85b30b6a 0x45c29440a581f6 0x2212039c07302f2 0x5dc080867d0992) (w 0x45c16e829d0a52 0x23c426d84ff00e6 0xc8c60141018f4a 0x81a08bc2610e76)) (q (w 0x45c44282470182 0x1c4c08083f300ea 0x1a9c05287610ece 0xacc07d82e903b2) (w 0x16cc2da8531077e 0x136c3d280f51132 0x29203ac4ff11e2 0x1d3c32c894f04fe)))) (q (q (q (w 0x226401280750eaa 0x23c43d2855501ea 0x16242bc88570aee 0xc2c3db888480eb) (w 0x1c3b08241000a 0x2b4432340c191e2 0x15841a840f58f6e 0x40600386a50a26)) (q (w 0x3c25c833d01e9 0x142007c47108a2 0x3c27f84390456 0x221416481d7037a) (w 0x24ec0cc819f0202 0x2545258659040e 0x24c05c87610eaa 0x22640188249000e))) (q (q (w 0x14c443788f10f4a 0x215c12185771152 0x54a007c83d0af2 0xc608b87b70846) (w 0x197413b820303d1 0x35c03d8693033e 0xbc14f82db05ba 0xc2c0188885048e)) (q (w 0x1a943b0865902a2 0x1d542e285c70ac2 0x13fc51b8737104a 0x1d400782cd004a) (w 0x21bc47887a50b12 0x215c2bb88a90a62 0x2212018c83d0af2 0x142404d82dd062a)))))) (q (q (q (q (q (w 0x1d604a8a2b0f26 0x24241fd834706f9 0x1c9412586f115a6 0x1d43b187610e3e) (w 0x16413c86970da2 0x88c5e583bf057a 0x22a423888f10f4a 0x69409c4075859a)) (q (w 0x1e4c49c85090ab6 0x92c37880951456 0x1d3c38c8333129e 0xb3403a87550eae) (w 0x23ac34c800f0e6e 0x215c2588031161e 0x14c42bb85791152 0x21bc47884510aba))) (q (q (w 0x215a007c8f311ba 0x150401581570216 0xb2018c8f1161e 0x22141a6835102f6) (w 0x1d4c0cc88570052 0x24c3aa86591276 0x23c400580070d4a 0x2c72016c00310de)) (q (w 0x90c4df83df014e 0x291c227806510ae 0x27fc01286a102ae 0x5ea012c5410b96) (w 0x141c1a9405f80be 0x70411e81a1032a 0x27c17d868680cb 0x1964103855b04f6)))) (q (q (q (w 0x1943b187610e32 0xefc26a82650376 0x11441118bcb12d2 0x91c23888f10f4a) (w 0x4941e4873480cb 0x291c28a82650476 0x68418585bd02c2 0xc540ca40758142)) (q (w 0xca03dc16105b2 0xf740cc819f0696 0x13a41af841b0ab6 0x994283807a8067) (w 0x292441e407580ea 0xbd43b4409391e2 0xbc019809300ea 0x19643538207129e))) (q (q (w 0x1d543a787590e32 0x91c47887a500ca 0xe6420c40339152 0x67c13b855b05ea) (w 0x1c6432c802f00a2 0x10e4352870f0ec2 0x1d542e185c10876 0x28dc39b822d104a)) (q (w 0x22a401984db09fe 0xa4442824700be 0x21bc47887a50486 0x22640128a9911d6) (w 0x23744798031005a 0xc005800f11ca 0x6441748274804b 0x2c44ee84d5048e))))) (q (w 0xe24024888501da 0x15142a18b2f1286 0x68c2c181571152 0xb444c802510ae) (w 0x2c00788e50062 0x23cc46e886f11e2 0xf8006 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26297014565956549695709207),(1,12080586808),(2,4686035996356653801525),(3,229256563482677),(4,1925246),(5,1736884),(6,959369537115201700),(7,14429880376),(8,871611341004838072228642357280),(9,14362566807),(10,15237974443382188711991),(11,100617059221563),(12,871612549930666694057675866189),(13,68626141896136884054491454985812484100),(14,8523359635190689587358),(15,878288799226093659),(16,71032583247635570348114010),(17,13825851550),(19,2804229382568962916361),(20,127005875404969),(21,129208120172745),(26,71032324948170447512813658),(27,217903743117077593395403317256),(28,1062978720179380314),(29,8523418180336443785367),(30,113945944534690002327232597),(31,990907380299677786),(32,873798943896756375),(33,1067480119575486633),(34,127007016280233),(35,128656552321223),(36,1040452474631790793),(37,1376393),(38,1638537),(39,129758144553130),(40,36270652577777240387076114),(41,37782732329135543350272032),(42,3383639),(43,520009945263114716914979033490726383239192),(44,1842014031989407748),(45,8781713157805590405275),(46,8376949640860850700815582173282358),(47,8523364153085176185001),(48,959378883836551337),(49,8634071626479874457757),(52,13691617436),(53,7600932357313037353111),(54,1098981675453816980),(55,8670929096826598940762),(56,8117540287063193460898),(57,479133691420904555344123037746155009286148),(59,222656339492894),(60,7932973754488771240105),(61,117582129842010983120691230),(62,11476992165),(63,959373385405841557),(64,968389381894693023),(65,959378882964111529),(69,943338722939239514189217447961),(70,124826276825642826216439895),(71,14094276342698436575291),(72,8117540287063193477299),(74,1720444883556900943),(75,127007016280184),(76,38388007003777838734811192),(78,21103948869596069550370053200739237892),(80,1720444883825311806),(81,846780609022182933502580416531),(82,4259615217133143336033291878008520385082130436),(84,127007821570137),(85,14228349077),(86,8338874183901965951125),(87,954879131828789412),(89,100067571908759),(90,63475763668198435427893396),(93,25692219515670119061856277),(94,1884165),(96,532372856030536347765107548213),(97,59489565149283717855591500831332515878),(98,1040441476897546349),(99,873797844385112213),(100,15436029976),(101,13020618931),(103,73752444949309456819585180),(104,58492969240485263403398295997429506133),(105,116560783286356),(108,8671010163269494595765),(109,8670929096825390948442),(110,8670929096825592307802),(112,1058472919448346744),(113,114856476227542856772853881),(114,122609909481623),(115,1058466873006841946),(116,7140210394950764425551133496877122),(117,7933059328928870998195),(118,968380583385489559),(119,9003051542850559189161),(121,8523364153085176234147),(123,14295916706),(124,71939794107669258733920432),(125,1769983380348436484),(131,240188780735828500382319091737),(132,126044868653561143737229316),(133,1040441476427784301),(134,2877975834164675854366),(135,208915598770236),(136,4259774487393845392697067523899862804182532186),(138,6896318879677513706983815360495668),(140,16443195450),(141,113945944534676807785054232),(142,13355938164705535475754),(143,8707709974640019710116),(144,873787398823305306),(145,102815008776282),(146,873801142919979098),(147,8117513259417108389978),(148,1040434326649282650),(149,34896170137384647878378228754850938971),(150,103670074919330373360607317),(151,69787045954241170062310506688334430212),(152,540425889951718565415396725176370899304452),(153,15704498285),(155,1040456322922045591),(157,4612231013361833705528),(158,208915598770268),(159,1638503),(161,9002839869819446370462),(162,1058448727910678691),(163,604178819028922218022511591575),(164,9003006515650244264105),(165,37783396456956542021206061),(166,38388007003778938246455352),(168,210015244501054),(169,968391031833305283),(170,210015244001311),(172,12765570287955625001034),(174,13355929156955920744490),(175,12617969311018801160223),(176,1751970081485447198),(177,64382863973879465500647514),(178,1319067),(181,104465887043750),(184,126458199326809),(185,1896106160080830532),(186,7220805243570483685901536854605860),(190,103366643867817),(191,3449175),(192,38388006945221697126178836),(194,1040455772226904222),(195,7969952816527339593890),(196,1040449724912951465),(197,8376949635118416150647697652203583),(198,819750800968704165),(199,70729097265500169579045018),(200,56826413423918640950165658),(201,2535576055790125327142042586505266),(202,210015244632126),(203,1015897),(205,312074174512814739070082521365518618783415466090479620),(208,210015244632158),(212,828761848849703048),(213,94569275629730),(214,1720444883556876367),(218,1720444883154165822),(219,1720444882482815007),(224,1720444883153903647),(225,8377100688286760867958216534483026),(226,8523323606392395554974),(228,63475763668198435427893269),(229,9002853380617925836948),(231,4685936913868196036687),(234,1736793),(236,4683690075546346652696707785710152413289349124),(237,15495828025202067570717),(238,8707903644818099069097),(242,229254751731762),(243,8486340043500696617042),(246,8523341629039725543619),(247,227055728476210),(248,604186678965454312051559653548),(249,102266796179507),(254,1076488966285648034),(256,963871487609348259),(258,1459212463790161989),(259,231453774987314),(260,13422788729),(261,115465402853035462873514063),(262,71335294236812104393130146),(263,37782510954695860020723789),(264,1724947384008187995),(266,130857387548867),(267,8438017250203577189429330403844146),(268,210015244378174),(269,73753145925573260652855445),(270,126035128795223068785655858),(271,14130777986340917829717),(272,1693479915943305304),(273,208915598319661),(275,1878054926387961875),(277,210015244501039),(278,4612172461069388365874),(279,7343049350197241128486661276581930),(280,846779546229661850),(281,37782916801083178608140338),(282,60450903153188679564566548),(283,1040455772562571422),(284,14094370921041806483550),(285,13020651699),(286,7707630123940640769769795095871492),(287,1040444775902650537),(288,1720444882952634427),(290,12544348970109601751060),(293,13355938164705535516714),(294,3800452665933491101746),(302,13020602547),(303,1878059874324602930),(305,999914579554418778),(306,1747438439814627332),(307,186931338715141),(308,98967321255976),(311,15237582628563058335823),(312,4649878258107408938791708909793478308253810692),(313,4021732515179359838229),(314,37782326334113491792052260),(316,1769956437951479812),(323,1693419986183954488),(325,846777897163456660),(326,959369537115234473),(328,9002826357370692862100),(330,8523395679382817882262),(332,1783467236833591300),(337,8523413693781192990903),(338,604185771422426768303044575396),(339,69823399110542519138967730),(341,855784545857093782),(342,8523355144236721316035),(344,12215287865),(345,208915598639164),(347,1693419986183716889),(350,1823999633479925764),(355,1805985234970443780),(361,224855362748446),(363,104575551798932478733279283),(364,213860246470686),(365,217708537167902),(366,215509513912350),(369,115463853326510728799469615),(370,918833841128571028),(371,58639912856328522865852506),(373,127008761307337),(374,1751936541212688388),(380,22971841336692315527544836),(383,8523418196279832281269),(384,13691756731),(385,9002853380617992880276),(386,113261980065942),(387,13691756725),(395,208922913775708),(396,37782510954696409776357408),(397,1878059873988960291),(400,927844889882189994),(401,100617260753065),(403,1040448626072551593),(404,8376949634211537309488239060926518),(405,13909417042062166655007),(406,127006143865001),(407,103367622112502831380881433),(408,7527127365519842476188),(409,3481963),(410,130857723101373),(411,115461049885321322988052559),(412,14228742341),(415,103371053738377527142629464),(416,933445176927096135124158971989),(417,7646782895129538139507718124453892),(418,1787965338231652356),(420,12765583798754507153434),(423,7748752049715712192848931343532120),(424,11437553315291949621286),(426,106389936675054052161806368),(429,4612172461069321281586),(432,63477573838431431183321995408470376535),(434,11953868503918762827842),(437,4827797863190965601978068078338217),(439,940872817863784683876055998468),(440,116561924366530),(441,130306356609221),(443,1769950939722170372),(445,8518926508086191019344079693971460),(446,12027664488512367419458),(447,8781708636612032012444),(453,1099005316765753507),(456,9039981079038531141815),(463,37782916796577929981739082),(473,113813212455002),(475,112713566543962),(476,37782916783066031587999818),(477,129206375243866),(478,113813078171738),(479,1711436584387518493),(480,129206509461594),(481,129206240960602),(482,1040449174016286883),(483,4746655843864882578935338623107162),(486,1486237360290619461),(489,14295916634),(490,8670987645270283952290),(495,129208120090800),(496,604181237950603220038897008730),(502,14161297498),(503,14430134362),(507,314460346836157933512206548996),(512,12618072894360322195535),(513,519993456080634109460114260118),(514,1765480878152605755),(517,1751946989861617668),(519,122609976598618),(520,122609976205402),(521,116012101099610),(526,1513254010252525640),(531,121510330343514),(544,121510330736730),(545,999920077649428570),(546,93696436884974090198638617),(547,999920077649821786),(548,14430134434),(549,1769961388371099652),(550,122609372217435),(551,13825990843),(558,12544276913065118285844),(562,4746544415959915851120104287436856),(563,8523418180336443785364),(567,1040432681274720419),(569,93694961127440391994794022),(574,11275272295),(577,1787979085415464964),(578,8523368657784113799318),(582,959370087005331620),(583,12544686740631343243332),(584,109963377582134),(585,314466089824223030092983885856),(586,948300458099523997570186256388),(587,213861655527428),(589,11275272265),(594,13422755881),(597,1638489),(599,13422764128),(604,122609976328282),(605,3925063200119968992693611434581172694278152196),(609,8633923006042299736223),(610,8523364152536024137823),(611,8518926508086191010336330683416580),(613,8523413693780186169434),(614,571996610059586274713966723162),(616,1517749360589422596),(617,927844889882149018),(622,113945944449108414865014869),(625,767583277363103368403558531110),(627,127005875314824),(634,999914579553919066),(638,117654254510171),(642,1032479775090467379492092862519),(646,4949487357869232210766209893023895),(650,130857387237539),(652,1099007515789009059),(654,104466155479210),(655,8781713157805590511785),(657,855787295441494176),(676,8781713157805926056105),(691,1040432681140428963),(693,208915263217724),(694,64382458077957500022628501),(697,959382731456176297),(701,959378882964062357),(706,1040456322788008085),(709,1720492713923272766),(710,9003002018100078551241),(711,8523418196279563821224),(713,38387453542908282603651134),(717,106393367769450662559678544),(719,8523364153085176225941),(727,963872587053187123),(732,1071985919098577069),(735,38387859308217061452742711),(745,16040911006),(746,1058472919918264490),(747,134705678049449),(748,8671010159969147633827),(751,1067457577909420192),(753,73752998360645463491100821),(754,4095654622004349616158),(760,1071983718397665459),(771,589330189383702152741771468962),(772,513184195136396507183656695567879594508343),(773,959369537115201699),(775,13422764056),(778,98967321780281),(780,128654135631929),(792,127004733988935),(793,15436415097),(795,64987622036106555526914217),(796,122608902725799),(797,1715930838233284644),(798,3449209),(799,4686036005156035461182),(800,103371053738379729924251706),(802,103371053603236001203601499),(803,13825990839),(804,1040455773166674121),(805,1022595298863129988764430721109),(807,1040450275071565960),(810,130869835760325128897200163),(811,1720492713923428443),(812,3449141),(813,8523364149235744694450),(815,767561209928672054483922133013),(816,1261056277933662213),(824,8781690623862655754398),(825,38388006945221697059070014),(826,129205166891098),(827,3186971),(831,14093884482798926389303),(833,206720400851032),(834,105015642357818),(839,1040424430977105974),(842,8671010163268890566825),(844,1053968765165699183),(846,1040455772562514078),(848,127008761372879),(849,129208119795838),(851,3449143),(852,4746655843863960142644764023734426),(856,8523395679382079291542),(857,11437553315291949621270),(863,15772475558),(864,3383643),(866,3219781),(871,3252551),(875,3219787),(885,3514715),(886,3416411),(888,1630371791967707210),(889,3449173),(897,13422805113),(901,100064014835769),(905,3514721),(906,1058449279075770522),(908,3449189),(909,3383655),(911,3449191),(913,3383659),(914,3416427),(915,1720444885033402430),(917,69823804983961882663174339),(923,4686036005156035502171),(929,1040449724510290088),(930,1711436583985127484),(951,855784546461098150),(954,153937533927429),(955,1387139475112747028),(959,22971841336692315527487492),(960,8670987645269411512482),(961,12618009845614806229017),(967,12618144953603694714902),(969,1720444883825385534),(971,1753177),(973,8117540287063461896354),(975,126455917781044),(977,846779546430947482),(979,102266259726501),(981,14362288217),(984,9002938952859874926768),(987,968380585264734377),(992,73752444949314405293170836),(995,130857387475139),(997,8191322758108935544991),(999,1720444882952609847),(1005,122609909285015),(1011,8670987650768714547362),(1015,115459168096762068330070075),(1019,11275280480),(1021,127005875413161),(1027,102266125508775),(1035,127008761045161),(1036,1053968770869878868),(1037,30830375736082308503060484),(1039,1711436584387567645),(1040,569483248557709473859642834972),(1042,1878069771338784859),(1058,100066833408054),(1060,13423149177),(1103,14832795821),(1106,15436677241),(1111,963886876879200342),(1139,126450683060309),(1147,14363033689),(1148,1040449725584162985),(1150,38386973832960382882734105),(1152,11437260581316170539030),(1155,1040453574143418569),(1157,104466155479194),(1158,3383607),(1159,3088695),(1165,126458065264724),(1169,93694961032856553415655449),(1170,1040456323458916500),(1179,100066833408057),(1180,3320792278522405650501),(1181,11363757331797856657444),(1182,968391031363518614),(1183,1040455773166575782),(1185,1040449725718405270),(1191,3383679),(1192,103366625961301252495564825),(1193,959367887847833757),(1194,3416405),(1197,210564597612600),(1201,101166412513416),(1202,1531277205727518793),(1203,15906726044),(1204,208915598762076),(1205,103366958043230825345597513),(1206,127242910916704578211946521),(1207,104465887043734),(1209,1720444883154198590),(1210,3416445),(1211,3121529),(1212,12544348973408136634373),(1224,126458199482454),(1225,3514649),(1229,3137889),(1231,14093884498193632993367),(1232,1071983720075550921),(1235,3121493),(1236,12544200351321898524740),(1242,1098981125765111972),(1244,127006882062499),(1249,12544200349672563974212),(1251,943339629854965154045613096985),(1252,103366625961301253300871193),(1257,117659958763574),(1258,855787295844262058),(1261,4686036005155968368732),(1263,4686036005155095937084),(1271,7010577996310549627037),(1272,999917878962200774),(1275,8523364145387386757278),(1279,15772475590),(1280,1711437685778645084),(1284,15705358435),(1285,102763159216209064656003092),(1293,11437260581316170539046),(1300,1058450378654703779),(1304,1376382),(1307,1711436585126076507),(1308,127008760520775),(1311,11275305081),(1313,12617996334815991488582),(1314,12618144953603694714950),(1315,130857387614403),(1317,1720444883153936415),(1324,12544222867670566584397),(1327,4685914399168258334775),(1331,12080971835),(1334,14020579454888820318268),(1336,114912656949447),(1337,14228111453),(1338,8539765982244929684115486726070297),(1340,116561320050837),(1344,116559507824724),(1345,1376380),(1354,571995401465880107155968999574),(1356,15704457315),(1359,65974523306025),(1362,117661972283475),(1363,11437553315291882373142),(1364,126456320434234),(1381,11437233557518980341782),(1382,109963646017594),(1385,1342104577746755623),(1388,15906717853),(1394,14020097521898660520021),(1395,117661972037715),(1410,70729097265500169176367258),(1411,14020097521898660569173),(1414,100066162565269),(1415,15704457325),(1416,1711436585058967637),(1420,127007486189734),(1422,8523364145386782736542),(1431,8523418197381021769911),(1433,103366643867802),(1440,1040449724778717363),(1441,1022418282630906004),(1442,68312057364085944201273480),(1443,14362280031),(1446,1035945570563047519),(1447,14362312799),(1457,9002929941811993804948),(1459,9002929941811993845908),(1467,15436054649),(1471,106663500767381),(1475,963872583362273338),(1477,116560715554874),(1480,1053958869426716765),(1485,15436030048),(1488,15704490083),(1489,954863184950042678),(1490,1099002567986700469),(1494,66498816244650335071142069),(1495,12617996332616766644249),(1499,8634112156673470488634),(1504,1058448728917385385),(1508,1711437685778243629),(1509,1711437685778554957),(1511,116559172567189),(1513,10182981076687983411221),(1515,128657088397405),(1519,900819985864548403),(1520,11437841561061196996633),(1521,846815670601227509942951673878),(1523,14093884488297558581335),(1525,15436071033),(1532,881511234947517659560595226660),(1535,1040432680737775752),(1537,968387181864665239),(1547,13422755943),(1549,116561655300165),(1551,126456051998774),(1553,130857387474983),(1554,8523328119890110709896),(1556,116560447119414),(1558,116556689055837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456925 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55406e80530149 0x8ac11c82d901ee 0x9942d682cd012a 0x36a012c5b30b6a) (w 0x1354073402d87a6 0xca2017ca01146e 0x10cc1168031848e 0xc2c07b80dd09b6)) (q (w 0x1d3c4a781510472 0x2212019c2cd005e 0x23c40028a670052 0x7c2002c8f310de) (w 0x17cc11d84010916 0xba439482e10b92 0xefc159830b01f6 0x1d640a8822b0342))) (q (q (w 0x1bb4375817f0ec2 0x16841d581590e0a 0x136c21985b900b6 0x16b409485410b96) (w 0x23c43d285ab161e 0x10cc0c540538aba 0xc2c07b80dd09b6 0x1d3c4a781510472)) (q (w 0x24ea017c589005e 0x93432c8001033e 0x20f43cb875508f6 0x8ac0d0836f0abe) (w 0x1bec3b0809502a2 0x23c43d28249000e 0x231c5a388f311ba 0x1d3c01882748003)))) (q (q (q (w 0xefc17b84eb0866 0xc2c07b802501ba 0xd22012c1510472 0x136c03980370226) (w 0x23c4016883d0f2e 0x22644638b4711ba 0xc63d282650cee 0x10cc5e98be101b9)) (q (w 0x91c0f2827b0852 0x9c3338031110a 0x1bb438983bf058e 0x1d9c32c86a712ea) (w 0x155401287630ec2 0x114401985b50b66 0x23cc46e88f10f4a 0x15dc29888c7168e))) (q (q (w 0x600088990af2 0x16408486c917f1 0x15ac11186f104ca 0x13ac38c89750e4a) (w 0x276c3b1876109d2 0x2c3c475869917ce 0x239429885770002 0x237447887a508a2)) (q (w 0x64638b4711e6 0x17bc2c186071151 0xa4088801d10ae 0xf4c0a781b7110a) (w 0x25a451b823d09aa 0x23ac050830b0f4a 0x22644378053005e 0x2374463855d000a))))) (q (q (q (q (w 0x6842de800b11e2 0xb9a012c8f3168e 0x181c0ae854303c2 0xd22013c2611272) (w 0x156c454802709b6 0x56c0d18583003a 0xa40868857029e 0x23c40058451052e)) (q (w 0x23ac44c88c710de 0x271a00ec30b1532 0xbdc0ae8bd315a6 0x156c13b83cd05ea) (w 0x1a5c1a2819f0eee 0x10d421b86630db6 0x1ec16d82d300ee 0x91c0db82070326))) (q (q (w 0xccc360801d110a 0x1d5c3a787190cb2 0x16f42e080250eaa 0x1144050822b0342) (w 0xbc54c88eb0f4a 0x1574002889900a6 0x2d1c463886f0002 0x23c446e88f3001e)) (q (w 0x57200ec0030016 0xb7c2c181e1040a 0xa418e826110ae 0x2542012c00b08a2) (w 0x2f4c1b28499072a 0x91c0f2825f04f6 0x4242ad8025110a 0xb1c13286c90cce)))) (q (q (q (w 0x2f2c1df82e900b2 0x25d4392856b0446 0x1d8438c865902fe 0x23ac54c801d0ec6) (w 0x1444c8053005e 0x2c22880010aba 0x237443788f10f4a 0x3c4638b4711e6)) (q (w 0xefc13c40018006 0x2752001c2231796 0x11040344005863a 0x8ec269400f884e) (w 0x19d413183c30782 0x18c1f184f8803b 0x8c09182630886 0x9635083ef089e))) (q (q (w 0x19842f2834306f5 0x684115832b0416 0x253c31e84ff0236 0x1d1c38989930e7a) (w 0x1044012402789b6 0x132c22784cd010a 0x12e401240318d42 0x87c0d04025902e)) (q (w 0x14e26d88b2806f 0x1e7c00082bf0191 0x18e078844c80b7 0xe041c286470f6d) (w 0x24421380ce80cb 0x12e419185f30196 0x305c03284b113e2 0x20f415d88570562)))))) (q (q (q (q (q (w 0x1a12039c86f0002 0x18a03ac7b70182 0x54c49e89f10846 0x1d460b80650962) (w 0xaec42b807309fe 0x4158800b107a 0x237447288f310de 0x9b4103406380b6)) (q (w 0xefc00182b303b2 0x1742d985b50e9e 0xb401984db0866 0x3ea001c531052e) (w 0x67c2ad827d017e 0x1964103843706ee 0x1b143aa80e90e32 0x5440d6840506de))) (q (q (w 0xbbc126870f0ec2 0x1e2988249000e 0x25d4138826d0ad5 0x23ac5878be70ec2) (w 0x23c400388990006 0x15dc29884510f4a 0x447282b10016 0x2d1c41e879710de)) (q (w 0x16c47988dd118e 0xa430a400380c6 0x1e00080030562 0xa41348a9f10dd) (w 0x1c00080030562 0x144418982408003 0x1e06a84c48007 0x2e43d803d10f1)))) (q (q (q (w 0x22ca014c9790f19 0xb651b813d09be 0x27c2019c26b0001 0x96419180650972) (w 0xe8202dc0010962 0x27c4078844d080e 0x19402d836d127a 0x425882590106)) (q (w 0x12b4013405d914a 0x18e2ba88d91072 0x18ca039c4db098d 0x11042c6405d80ba) (w 0x18dc03ac0010bfa 0x1de000805d114a 0x20e403184ad0441 0x1dc2ba88e911b2))) (q (q (w 0x1765bb863300ba 0x1952031c3c10829 0x17ac20582250452 0xb741b78457032a) (w 0x9942a985550a96 0x292c1058bcb04f2 0x2f2404c84e5103e 0x15d444a88d9116a)) (q (w 0x1cfc4ba89550e92 0x1d1c389873d129e 0x264c3ba805d0c06 0x7545f586030e8e) (w 0x1dfc122405d80ba 0x2dda03bc0330e8a 0xbcc159405d80ba 0x16dc19b408589de))))) (q (q (q (q (w 0xc11585e11042 0x25d44a785bd1792 0x1cf431e814d03b6 0xadc46c8b4d0e7e) (w 0x10941e4883902e2 0x18cc45282430106 0xe00082591186 0x22d4143803d11b1)) (q (w 0x15d447488c30006 0x1112001c05d1552 0x20e401ec2b7121e 0x15d444a88811186) (w 0x2ddc5f5800300ba 0x17601980728007 0x1ce1f8816308d9 0x1922048c2670f19))) (q (q (w 0x84c3d84093965e 0xbfc24682eb0356 0xb1423785fd01de 0xcd204dc00104b2) (w 0x10942d581330b96 0x26c17483070276 0x27e00080930f56 0x1d541ac817316c5)) (q (w 0x14bc099846b07d6 0x167c02480e301d6 0x1924015843f0962 0x11ca024c0010bfa) (w 0x25442de83751846 0x21d444781a11392 0x28644e882d170e 0x20dc415867f1065)))) (q (q (q (w 0x86416e40a59082 0x207c18782e304f2 0x16bc5e48a4b1796 0x25d446588c110f6) (w 0x1cf4486894f0e7e 0x2112053c7ab0c06 0x12ec2e084650d2a 0x23c5e5881f0456)) (q (w 0x222443f89d31792 0x1c4c39f89750726 0x243402a80a1014a 0x264c3ba873d129e) (w 0x1243d586030e8e 0x23e0008003013e 0x4740ae83fd05b9 0x14cc0a582d104f2))) (q (q (w 0x4cc47784e9021e 0xc3440f8009062e 0xf44918acb11c2 0x29c04780df049e) (w 0x264c3ba80a1014a 0x1c944a7890d00aa 0x1cfc39e874712ea 0x27c02487ab0c06)) (q (w 0x17bc1e340098006 0x103c182408f8056 0xb404781470d62 0xac0c484490266) (w 0x412c82c508de 0xe0c0208304813f 0x15044ff82eb030a 0x412c82c508de))))))) (q (q (q (q (q (q (w 0x42eb80ee8083 0x4c07284428163 0x2c4025864f060a 0xb408783ed05d2) (w 0x11bc18b813309aa 0x27c2598259058a 0x25d404fc0010082 0x405486030e7e)) (q (w 0x2e61f786088163 0x29cc5c58ba3005a 0x25d400183170266 0x75401586030e7e) (w 0x2fe00480030162 0x2e01e800b10fd 0x22f46168aa50a09 0x29c00588e11112))) (q (q (w 0x28405286030e7e 0x1544c98775017e 0x1cf43a3894f121a 0x2405881d50c06) (w 0x69c05740098006 0xfc2005c00107da 0xecc1b6841f0882 0x412c823f0106)) (q (w 0x146452383d4807b 0xfbc2e585410bfa 0x2b41bf40a18002 0x3b409080b504c6) (w 0x291c25c8b1d04ba 0x150440b851513fe 0x29e00083ef0b96 0x172c2a080430a3d)))) (q (q (q (w 0x172c2a440ad8002 0x14e26f8052815f 0x1c0c00484e31599 0x12ac301873d121a) (w 0xb2c2738963035e 0x4004804d0006 0x652004c0091092 0x2e9400040b182c2)) (q (w 0x122419289f6816b 0xb1412c82a912de 0xa8c15340bf8002 0x416282590d42) (w 0xc2c0a8833e8183 0x33e2c780b48197 0xf4c2fe82c5007a 0x241c5a7403d8002))) (q (q (w 0x221c0cb85bf09f6 0x2d201ec8f5007a 0x7742c783c501ee 0x42fe82c50126) (w 0x221c0cb85be81b7 0x237c01e84ff01b6 0x2447a889b0006 0x17f416280ce807b)) (q (w 0x10c51f40cf8002 0x40048003007a 0x5c25c80be807b 0x9941fb80b0802f) (w 0x2401e82088163 0x62401d8016807b 0xb1423783ed0182 0x66a00bc00104b2))))) (q (q (q (q (w 0x23245a781b504de 0xa5c0208ba1002e 0x253c46f88f50f52 0x221c05c80148077) (w 0x1cf43a387130076 0x23d40ea86030e7e 0xb5c0f2403b9176 0x1cfc4b985330dda)) (q (w 0x135c301895b0682 0x10b446f849f09fe 0x23d444d80030076 0x824004803d1176) (w 0x10443e540038012 0xe82004c38907de 0xee041842506da 0x201ec6010005))) (q (q (w 0x173403140b981d6 0x292c3c680b080c7 0x13945c884e905e2 0x207c18b810f185a) (w 0x134400840b18266 0x296422b810506ba 0x17ac12b82551416 0xb945e78b7e817f)) (q (w 0x105456c83e5077a 0x403182430bc2 0x78c22581ee81b7 0x238c45a822f05aa) (w 0x6bc367837d0ac6 0x5ac16d86d7067a 0xc2c188840500f2 0x253c2388a4b0e4e)))) (q (q (q (w 0xa400087230e36 0x2c43aa86f317d6 0xa65cd894f1412 0xa43a784f5062d) (w 0x18c06d85bd081a 0x3c401183f30846 0xfbc02d84b90912 0xe4c12c8323055e)) (q (w 0xea014c00100ca 0x177a01dc0010962 0x13fc185852702ee 0x1d643898beb12e6) (w 0x16ac4b38a370612 0x17342f0405b8002 0x300c18240b18846 0x84402d40db8002))) (q (q (w 0x206202dc0b10b56 0x1cdc27f82d706b6 0x253c3608beb12e6 0x282409983170e9e) (w 0xec0298b9b00b6 0x90c15780650052 0x412c832301b6 0xf45548003114a)) (q (w 0x214416088368053 0xa601486328077 0xf606482b9183d 0x14e43f82b9106d) (w 0xa401ec03d0005 0x16e1db81268053 0x11041b6846d0ada 0x15cc2fe82590106)))))) (q (q (q (q (q (w 0x16c03f40dd8002 0x37414481d70372 0x17f4121836d08da 0x96404184410ae6) (w 0x8043cd405b8002 0x20c220805b096a 0x22ba06ec00104b2 0x5dc295852d0a06)) (q (w 0x17bc1c885a881c7 0x5040a481f904c6 0x964191889f09f2 0x1f9c18240e58002) (w 0x111c03680130bde 0x8040728127007e 0x1b600083070016 0xc8c100806b0609))) (q (q (w 0xf04035c00104b2 0x1b606e806d0786 0x111c00984fb0fdd 0xfe0058001007e) (w 0x3960998b071235 0x16ec13184fb069d 0x135444f84f90282 0x3740058243007e)) (q (w 0x191c071833a807f 0xce41d084170846 0x253c389803f008e 0x1b4072874f0eb2) (w 0x12cc12187ab060e 0xc15780dd1552 0x1aa01fc0010052 0x75a023c201041a)))) (q (q (q (w 0x2c4023406b900e 0x11e03382430b6e 0x267c40c84e501a1 0x1bcc0bf894f0e26) (w 0x3943aa874f0eb2 0xeec023406d8a06 0x12cc01f899100da 0xa400182af01ba)) (q (w 0x18cc5cd8beb114a 0x148c0bb8354807f 0x277c3b382e90e26 0x191c2f085bd0cae) (w 0x136c12189670162 0xb5c2c540478002 0x1d3c5db87610d82 0xc5c1168737104a))) (q (q (w 0x10940238a090266 0x136c4c888a50866 0x254c014803f09fa 0x9640418003055e) (w 0x91448d40478002 0x1bcc0bf878f01fa 0x2f41bd89910192 0x2e6c27e84db008e)) (q (w 0xa401f87ab0006 0xf43198beb0066 0x21e415c88308053 0x216c1608840807b) (w 0xa60148b76807f 0x11e42c82c1107d 0x10fc022858f0181 0x1b600082af0126))))) (q (q (q (q (w 0x5a022c1890089 0x211c42580b70302 0x1124060858108ce 0xe2401589b90c32) (w 0x114157806d0152 0x212400080030052 0x196a00bc029008a 0x11a036c00104b2)) (q (w 0xa40018045002e 0x5e01480451462 0x33a023c7fb0001 0xabc049c3c501ee) (w 0xa400b8003008e 0x16045f1884a8163 0x1d54182817f01aa 0x4023809f0c9e))) (q (q (w 0xec259804b1092 0xa400b80470006 0xa40238a3f0162 0xa40018047007e) (w 0xee2b38000802f 0x60456c80b70255 0x108c2078a470bc2 0x4cc22480870ba2)) (q (w 0x174c338403f8056 0x16f449289a08163 0x10440c08037016e 0xe24099803f0162) (w 0x20fa01fc4fb0056 0xa5205ec8870572 0x309201fc449007e 0x17bc5a18b6703a6)))) (q (q (q (w 0x21c1758b19161a 0x220a043c0010486 0xccc3788119154e 0x1d5c1d582910d4e) (w 0x29b40f681d30eaa 0xba40d78367168a 0x24fc2de833114f2 0x4dc52389ef0a46)) (q (w 0x2c40b780ed02ce 0x90c01f80d5010e 0x2f4157803b0892 0xc01e802b0712) (w 0xdc25c403f8002 0x1cdc46d403789f6 0xeac1db83330de2 0xd9c53681ed0eae))) (q (q (w 0x27bc291833105d2 0x20401b829502ce 0x268435082370b7a 0xfc2fb825d102e) (w 0x17c09981d5007a 0x112412183890056 0xa438582af0076 0x40018017017a)) (q (w 0x174421085e0806f 0xfa407c846c807f 0x291c2f0807f030e 0x401f85fd0892) (w 0x17c2b285fa80bf 0x17f422482430106 0x148a043c0010086 0x8c244808102d2)))))))) (q (q (q (q (q (q (q (w 0x97414086a1071a 0x422480870bee 0x5bc0b385228103 0x20404382810166) (w 0x5b40e440818002 0x12e41c68b1d046a 0x12ac2248295090a 0x2f7c4454087896e)) (q (w 0x14bc25c857f06b6 0x2c61c786a10902 0x112407681370e55 0x12145a080868167) (w 0xf405880230166 0x2ffc0ef8081096e 0xdc02680c512c6 0xabc01d84490486))) (q (q (w 0xc00b80bd0052 0xc00b89370002 0x1cdc2208072806f 0x10941b685e10b7a) (w 0x1ce00080f70bfa 0x74c08f857b0515 0x176c2b783a303fa 0xbfc1c185f106d2)) (q (w 0x1cc183808300c2 0x90c02186950266 0x2030c0010076 0x177402740738806) (w 0x17741d4404f874e 0x13c1c185a306e2 0x15044b181a9100e 0x13e000824307be)))) (q (q (q (w 0x178414580c712cd 0x15a435f839d03a6 0xf7c18385410076 0x27fa043c0010486) (w 0x13e02780870706 0xae405f823310f5 0x190400d80a50a66 0x5fc4a787130122)) (q (w 0x1d543a787590de6 0x1c2c3d58133062e 0x14c05e803d09ca 0x13a00dc003002e) (w 0x184259801b0b96 0xe4c38580bd00a6 0xdc00b8003055e 0xf9c5d6401b8052))) (q (q (w 0x1f1a027c00107d2 0x90c2f0836b14e2 0x21e00083270086 0x1a4141842708d1) (w 0x24600085fd0106 0x1cdc04884410f35 0x61c09980870b7a 0x21e0008327015a)) (q (w 0x15fc05282b910ed 0x1d3c0bf894f0c82 0x246001870b0eaa 0xc5c50085ab015d) (w 0x21c01e84e50122 0x13425a81a903be 0x6c104870b00a6 0xec1218037002e))))) (q (q (q (q (w 0x40148003055e 0x5c49b80028037 0x13ec0a840038036 0x16143e08082802f) (w 0x17f425880b90c92 0x6e000838911f2 0xfbc17e825b0069 0x2ccc44340298002)) (q (w 0xbf40148675002a 0x2b9201ac0010006 0x2bc0e185ab0e9e 0xc17e825b0d46) (w 0x239a01bc001085a 0x25dc18b403d8aea 0x17f400040918c06 0x2c61658000814b))) (q (q (w 0x2059c2850001 0x96c00040bd85fa 0x3061478000817f 0x2062c28b0001) (w 0xcc16140c78526 0x33e12c80008193 0x2068c90b0001 0xb1400040cd819a)) (q (w 0x3764b7800081ab 0x2071c5230001 0x254c00040e5936a 0x3a6582800081cf) (w 0xbe2075cbc10001 0x6a400040ed8066 0x3c6181800081df 0x207ac4670001)))) (q (q (q (w 0xa3400040f9828e 0x20e04180008203 0x2021c0430001 0x2a400041058f46) (w 0x42617f80008153 0x203fc07f0001 0x1234000410d8b1e 0x360068000821f)) (q (w 0x2088c0330229 0xe2c00041138a3a 0x45e2c28000822b 0x4ba08cc60b0001) (w 0xcc1bd411b8066 0x47e0e580008067 0x2038c0710001 0x1e6c00041218d2a))) (q (q (w 0x4ae0a18000824f 0x2097c21b0001 0x1e0400040d981b2 0x4e62b68000826f) (w 0x20a0c2a50001 0x178c0004143831e 0x62868000828f 0x29405f83d30bf5)) (q (w 0xf4c05283e08293 0x3e05280f1001e 0xc05f806f0105 0x594071414b87a6) (w 0x294080811e829b 0x7440b2833a829f 0xc7459980130556 0xc058800d017a)))))) (q (q (q (q (q (w 0xc7c0fa811282ab 0x34427d80ca82af 0x2c33a801d1666 0xc47b80b1017a) (w 0x1403e810e8197 0x142c470410f817a 0x5020acc6451182 0x19d4180810500fa)) (q (w 0x29405f83d300de 0x2b609080ac8283 0x4863d580490955 0x29421f8115026d) (w 0x534354415b8a82 0x10c084803f089e 0x46404181010486 0xc05e80bf0162))) (q (q (w 0x150c092800e807f 0x2fc0a48147022a 0x31a007c43f014a 0xe1c0c683a308c6) (w 0x29458c864f0846 0x32e01480ca818f 0x426001814b0281 0x17640a280b30641)) (q (w 0x4dc0fb81c7078a 0xc05f815b0a82 0xfc4156804e8167 0x49c09c8463076e) (w 0x464041814f0882 0xf4c05f80bd0162 0x30a41978836809f 0x8457384fb115e)))) (q (q (q (w 0x16ac09e84d509ca 0x8600181570072 0x28a420985d5089d 0x2f41f681f70e2a) (w 0x2ac03e80c48073 0xc599800501aa 0x34097811e800b 0x31605280eb0232)) (q (w 0xc2c0da40eb8006 0x3940928142824f 0x9401d85ef0a86 0x9605e80bf0162) (w 0x4be22083b7088d 0x4bc5f5830b002d 0x130c0b2801f01c6 0x253c00680bd01d2))) (q (q (w 0x1eac0aa82210e7a 0x109408f807f02a6 0x40408c80f70106 0x229405f80b101ce) (w 0x18cc0758003014a 0x26a42a9802c802f 0x88439f895512ea 0xf405e802902fa)) (q (w 0xc31981d51236 0x37200fcb77002e 0x2f418e8b330026 0xf6408840138006) (w 0x25d44e182b3027a 0x4c110873f12aa 0xf40ea801f1322 0x5c48d8003059a))))) (q (q (q (q (w 0x25dc110401f96ee 0x246c01e81d5062e 0x5f200bcb77002e 0x7c00b8003017a) (w 0x2b401f40178c66 0xa4010401f802e 0x1cfc4ba80170006 0x206a010c73d00aa)) (q (w 0x37c18d8479044e 0x2304573853302ba 0x80c010802517ae 0x1cf4076872500aa) (w 0x1e64301813b0e7e 0x13bc5d1883700a6 0x157416684e509da 0x4a419680d30152))) (q (q (w 0x2c400580170006 0xfe0658002807b 0x39406080ab0285 0x2ae00180bd017e) (w 0x113c011812301a1 0x2ac2f782eb102e 0x1d3c0bf894f007e 0x4a401e813d0eaa)) (q (w 0x5c1c980b1003e 0x1540ac403d8006 0x157430180270e7a 0x9cc5004027802e) (w 0x1c3400c82450e8a 0x192c27f86ef0e9e 0x1a8c015802700a6 0x5c00180bf059a)))) (q (q (q (w 0x14a00cc4df085a 0x2443a7870b0c96 0xf426f8019062e 0x34c05e80a9017e) (w 0xc00b832d003e 0x18e41ab80728033 0x259c1b9859d0fb6 0x2bc00e80d1020a)) (q (w 0x2fc2a080290cea 0x258c01d832d017a 0x2c0018017009a 0x85434e400b8162) (w 0x49408985ef0ba6 0x3a40fd80ab0986 0xc05e80bf0016 0x3bc00b8bff0076))) (q (q (w 0x90c058804d03be 0x5c01b84ae8017 0xae4248401d89be 0x137c00e80910c1e) (w 0x34c19680190016 0x5c00f80a90006 0x24dc3d580268017 0xac51880b30212)) (q (w 0x660058849002e 0x180c01380390041 0xc5188013126e 0x5c05488490056) (w 0x4e00580191502 0x44c09181eb0045 0xef4034844f01a2 0x1fc0f68383168a))))))) (q (q (q (q (q (q (w 0x5c08b80cd08c6 0x49200cc3d30006 0x47c23680f106d2 0xc05280710032) (w 0x31c227401987a6 0x12c05f80d10462 0x2f442480170136 0x1f4089401d8006)) (q (w 0x5c001844f038a 0x8404480c68043 0x135400c801d0246 0x1240908091004e) (w 0x2fc05e809b126e 0x212402580170006 0x66009800b1462 0x1600180bd0009))) (q (q (w 0x1449b80990fed 0x2a0400981331462 0x92002c00b0032 0x1a0c39e8015006a) (w 0xcb400f88bb0152 0x141668a830d1e 0x1372005c003002e 0x2a446f8683013a)) (q (w 0xcb400f82b91176 0x1ea41668a830d1e 0xc00b88f5107e 0x23c4001c00b000a) (w 0x2e00187a4800b 0xc60b80d500b5 0x4e00188e508fa 0xcf40d786d10185)))) (q (q (q (w 0x1c7c03c876f05a6 0x1d54284830b0622 0x1a6418b89db0c7e 0x108c03188eb161e) (w 0xc8c25c80db07e6 0x14c4479847100ca 0x35406788dd11ca 0x5600180050726)) (q (w 0x9044b682cf0631 0x10ac24a8033040e 0x20f400a88c7168e 0x239429888f303aa) (w 0x1446e88b909ca 0x239460b80030016 0x11f400180131132 0x20a009c00311ca))) (q (q (w 0x239460b80b900ea 0x37c06440158006 0x1ab40d98351154e 0x207c13282bd05da) (w 0x1a9c4ba8bcb1792 0x79c3b18761086e 0x1e5c5a3867f049a 0x23940e68015118e)) (q (w 0x221444c88dd11e6 0x2c001801303e6 0xc472847d000a 0x2145e48264802b) (w 0x145e580050016 0x117c1b18010802f 0xd4455380fd01fe 0x1d6437986a70e26))))) (q (q (q (q (w 0xb6437280170eaa 0x6542e3856105a6 0x13941878a4b012a 0x197c0084019800a) (w 0x102c372845f0366 0x2f2400b80590aa6 0x1c4c0428b071796 0x1bcc353820712ea)) (q (w 0x643b187610ece 0x14c41c9883d03aa 0x2c46e88b909ca 0x5409f8003000a) (w 0x2264009888503e6 0x4600188e511e6 0xc74599814d021d 0x15dc0ba4013817a))) (q (q (w 0x164c1f987630e32 0x13ec185844f02a2 0x130c095812f01c6 0x4e44758b0f0d32) (w 0x20c060819900de 0x14c447980b1001a 0x114405e80bf11ca 0xc00883d3014a)) (q (w 0x3600188e508fa 0xccc16f81e10495 0xc5c3c987570616 0x23944758b0f0d32) (w 0x560018005017e 0xa40688127118d 0xc05e80150cea 0x231c0148316802b)))) (q (q (q (w 0x543b0849512ea 0x4400688b909ca 0x1447988e511ba 0x1aa006c00b0006) (w 0x17341da85a50f4e 0x2c4121832301b6 0x33c04185b700ce 0x6d44cd859a8023)) (q (w 0xddc36f8405083a 0x25ac12a837905da 0x5fc1038a430146 0x1e5c219805d039e) (w 0x13fc26d8531118e 0x1400588f311ba 0x1a644ed40158006 0xc00288f311d6))) (q (q (w 0x20c1e48014802f 0xc44c80cf0022 0x3fc08184928023 0x6cc50d82a10192) (w 0x3ec13286ab05da 0x20945e5881f1792 0x1d8c3b086a712ea 0xc3c3e7843b0872)) (q (w 0x4444281f303ce 0x13fc00b88e5039a 0x3446e84db11e6 0x1400580031132) (w 0x4600188e508fa 0x259424e86f300b9 0xec200cc0050016 0x1b6406d839f07e6)))))) (q (q (q (q (q (w 0x2ec1a283230b6a 0x26a412b825506ba 0x81c00a8107048a 0x174107883d0de6) (w 0x13fc26d853103aa 0x237445c80cf085a 0xc005800511e6 0x22e421681e708fa)) (q (w 0x162447288990022 0x136c47984ff002e 0xc002800d11ba 0x1e0c0bf805c8023) (w 0xc062847c802b 0x3b409a845c803b 0x2c1c5e587450b6a 0x10b432586ef0e9e))) (q (q (w 0x2fc05e801d1172 0x13fc00b8011059a 0x23cc47288dd09b6 0x140058003001a) (w 0xb7c0f0811c801b 0x18fc3ab830b0666 0x2fc45c84e5160e 0x21a008c003000a)) (q (w 0x3bc0ef8081096a 0x1840268bff12c6 0x2c412180470076 0x1400688dd11e6) (w 0x10fc05a40178006 0x3406a810d014a 0x5c00680d50126 0x13544ba8316803b)))) (q (q (q (w 0x12c40798071042e 0xc002843f110a 0x7cc00680a1094a 0x221415a8899061e) (w 0x7e001883d10ae 0xa64241849714bd 0x207c0d880d704ca 0xa6c4808bcb1792)) (q (w 0x1d8c3b086a712ea 0xad418784ff0f9e 0x231a010c0050016 0xad4010801f11fa) (w 0x20f400e888503e6 0x215c46e889911e6 0x4c00bc003002e 0x250c2a180008027))) (q (q (w 0x2940078149022a 0x17a000c43f01b2 0x20c12180430036 0x120c0c185bd017e) (w 0x1d3c3608131040e 0x2a6451b875502a2 0x20943b081c105b6 0x1cdc2e085c309fe)) (q (w 0x23cc587888511ba 0x421f80d911d6 0x3400b8013017a 0x3e00280030016) (w 0x6c432a81e10225 0x120c0078857033a 0xb6c1858131040e 0x1d8436081c102a2))))) (q (q (q (q (w 0x1d3c3ad85c10b86 0x28dc39b88250eaa 0x2c3c54c800109fe 0x3421f80d911d6) (w 0x4c44288dd11e6 0x140018017017a 0x10c02740018016 0x45408b811e801f)) (q (w 0x7fc1e980a50292 0x28042b584eb01da 0xbc47582cd1796 0x2d1c46e88f30252) (w 0x5c000855d118e 0xc002800b001a 0x11ec318899e8037 0x22c0bf894f035e))) (q (q (w 0x23cc00d87550e9e 0x37c3cb8b4711ba 0x3c42b82b5118e 0x221400680170002) (w 0xc002883d0026 0x44638797002a 0x221446e88f3107a 0xc002800b0026)) (q (w 0x103c07c8a948003 0x1b4004808f1632 0x11bc1f68001008a 0x2606a80cf001a) (w 0x244638b4714e9 0x1d6441e81d50e26 0x1394006809f0eaa 0xc00088b911ba)))) (q (q (q (w 0xc0068097000a 0x19fc10e87608013 0x1394442889903e6 0x3e00180050856) (w 0xe4c2ae81cd0b0d 0x1c4c105807b0e42 0x70447581d50eb2 0xc5c3a7894f110a)) (q (w 0x2374272800d0056 0x2447980011172 0x1aca009c0050006 0x400687cf000e) (w 0x4940c88570800f 0xc400885450b7a 0xad40038899017a 0x253c00988570e86))) (q (q (w 0xc5c3aa874f0d4e 0xac4758b0f1532 0x221447983ef0712 0x445c88dd09ca) (w 0xc004883d001a 0x5fc0194007800a 0x1c4638b47175e 0x2214479883d03aa)) (q (w 0x22e446e84e50012 0xc002800b0002 0x2a640cc863a800f 0x42c05381df160e) (w 0x22e400680b10486 0x460d88dd11e6 0x140018007009a 0xc00388a90936))))))))) (q (q (q (q (w 0x123c37980328013 0x127400488c7168e 0x139400388a91836 0x23cc00088b911ba) (w 0x1e00180050016 0x34587804101c1 0x3d417540098006 0x354006804500da)) (q (w 0xd8407a8a388023 0x444638047148a 0x33c0548181016e 0x1d540bf80d5001a) (w 0x137c09e874f129e 0x1400180011172 0x22e44b288dc8023 0xc37980070002))) (q (q (w 0x22a400888f28027 0x137c09e87550026 0x2400088b9000e 0x2592004c0050006) (w 0x1da008c02d134e 0x3c04682cd0e9e 0x1bcc01588c711ee 0x13fc00c811b1152)) (q (w 0x10b4006855d11ba 0x445c800709be 0x16cc2da85ad110a 0x2c0048b0f11e6) (w 0x142005c003000a 0x17044a783ad0382 0x94c12883b90b86 0xd6c27f87370e9e)))) (q (q (w 0x23ac54c88f31622 0x137c216800d0056 0x221400088b9000e 0xc46e800b0012) (w 0x44454400d800a 0x445c88dd001a 0x14001800b000e 0x1c3c3b08056801b)) (q (w 0x20940af8315175e 0x23cc3398019025a 0x22e400384df085a 0x24463800b110a) (w 0x447b8b4711ba 0x18005001a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  intro h32 h50 h52 h58 h59 h64 h76 h96 h114 h120 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2456925 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3991,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u6 Z1063 6),(R u7 Z1978 7),(R u52 Z3072 52)⟩,⟨⟨(R u71 Z309 71),Z4071,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1300,(R Z2217 u123 123),Z3471⟩,⟨Z534,(R u96 Z1510 96),Z2387,Z3733⟩,⟨(R (R Z787 u76 76) u112 112),Z1774,(R u52 (R u50 Z2662 50) 52),Z3909⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4012 u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1122 7),(R u120 Z2040 120),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u1 Z379 1),Z4104,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1348 u59 59),Z2236,Z3570⟩,⟨Z619,(R u96 Z1563 96),Z2439,Z3793⟩,⟨Z856,(R Z1846 u116 116),(R Z2747 u125 125),Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4031 u76 76) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u120 Z1202 120),(R u121 Z2096 121),Z3337⟩,⟨⟨Z437,(R Z4124 u112 112),Z437,Z437⟩,Z1395,Z2300,Z3620⟩,⟨(R u70 Z668 70),(R u1 Z1647 1),(R u121 Z2525 121),Z3860⟩,⟨Z933,Z1892,Z2820,Z3951⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4051,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 Z1255 121),Z2155,Z3390⟩,⟨⟨Z490,(R (R Z4146 u112 112) u127 127),Z490,Z490⟩,(R Z1477 u125 125),Z2339,Z3690⟩,⟨(R u7 Z704 7),(R u50 Z1707 50),(R u52 Z2601 52),Z3882⟩,⟨Z1004,(R u70 Z1938 70),(R u120 (R Z2908 u116 116) 120),(R Z3973 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3995,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1076 6),(R u71 Z1997 71),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z313 71),(R Z4076 u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1312,(R Z2222 u123 123),Z3486⟩,⟨Z551,(R u96 Z1519 96),Z2392,Z3746⟩,⟨(R u1 Z811 1),Z1780,Z2700,Z3915⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4016 u76 76),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1129 7),Z2064,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u65 Z396 65),(R Z4110 u124 124),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1372 u123 123),Z2240,Z3578⟩,⟨(R Z628 u69 69),Z1572,(R Z2459 u64 64),Z3820⟩,⟨Z882,(R Z1851 u116 116),(R Z2752 u125 125),(R Z3935 u126 126)⟩⟩,⟨⟨⟨Z164,Z4036,Z164,Z164⟩,(R u57 Z1223 57),(R u121 Z2104 121),Z3353⟩,⟨⟨Z454,(R Z4130 u126 126),Z454,Z454⟩,(R u96 Z1406 96),Z2320,Z3641⟩,⟨(R u70 Z677 70),(R u1 Z1656 1),(R u121 Z2532 121),Z3864⟩,⟨Z942,Z1905,(R Z2829 u56 56),Z3957⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4055 u112 112),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 Z1261 121),Z2166,Z3422⟩,⟨⟨Z500,(R Z4157 u127 127),Z500,Z500⟩,Z1481,Z2343,Z3701⟩,⟨(R u71 Z721 71),Z1721,(R (R Z2641 u116 116) u123 123),Z3895⟩,⟨(R Z1028 u5 5),(R u70 Z1946 70),(R u57 Z2927 57),(R Z3977 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3999 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1093 70),(R u71 Z2003 71),(R u57 Z3118 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4081,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1319,Z2226,Z3517⟩,⟨Z590,Z1549,Z2401,Z3760⟩,⟨(R u65 Z830 65),Z1794,Z2713,Z3919⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4021 u76 76),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1150 71),(R u57 Z2074 57),Z3319⟩,⟨⟨(R u65 Z405 65),Z4114,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1378,Z2251,Z3591⟩,⟨(R u6 Z642 6),(R u128 (R u96 Z1622 96) 128),(R u57 (R u50 Z2490 50) 57),Z3833⟩,⟨Z900,(R Z1875 u5 5),Z2762,(R Z3943 u76 76)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4040 u112 112),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1231 57),Z2117,Z3376⟩,⟨⟨(R Z469 u76 76),Z4135,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1430,(R Z2327 u125 125),Z3651⟩,⟨(R u7 Z688 7),(R u65 Z1676 65),(R u50 Z2548 50),Z3874⟩,⟨Z978,(R u6 Z1915 6),(R u120 Z2838 120),Z3961⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4061 u126 126),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1280,Z2170,Z3433⟩,⟨⟨Z519,(R (R Z4165 u124 124) u126 126),Z519,Z519⟩,Z1490,Z2351,Z3708⟩,⟨(R u71 Z730 71),(R Z1744 u114 114),(R (R Z2645 u116 116) u123 123),Z3901⟩,⟨Z1041,Z1952,(R u121 Z2933 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4005,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1103 70),Z2016,Z3167⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4087 u124 124),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1334,Z2230,Z3563⟩,⟨Z610,(R Z1555 u32 32),(R (R Z2431 u112 112) u127 127),Z3778⟩,⟨Z845,(R u52 Z1813 52),Z2726,(R Z3923 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1156 71),(R u57 Z2081 57),Z3328⟩,⟨⟨Z424,(R Z4120 u124 124),Z424,Z424⟩,Z1385,Z2276,Z3608⟩,⟨(R u6 Z653 6),(R u128 (R u96 Z1632 96) 128),(R u57 Z2499 57),Z3841⟩,⟨Z926,Z1884,(R u120 Z2783 120),Z3947⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4046 u126 126),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1246 121),(R Z2140 u58 58),Z3384⟩,⟨⟨Z478,(R Z4141 u112 112),Z478,Z478⟩,Z1450,Z2331,Z3665⟩,⟨(R u7 Z697 7),Z1693,(R u50 Z2560 50),Z3878⟩,⟨(R Z1000 u116 116),(R u6 Z1924 6),(R u128 (R u120 Z2887 120) 128),Z3967⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4066,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1292 u58 58),(R Z2194 u59 59),Z3443⟩,⟨(R Z525 u76 76),(R Z1502 u32 32),(R (R Z2381 u112 112) u126 126),Z3716⟩,⟨Z746,Z1760,(R u52 (R u50 Z2651 50) 52),Z3905⟩,⟨(R Z1051 u69 69),(R u7 Z1968 7),(R u121 Z2944 121),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3992,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u6 Z1065 6),(R u71 Z1988 71),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z310 71),Z4072,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1303,(R Z2219 u123 123),Z3472⟩,⟨Z537,Z1512,Z2388,Z3735⟩,⟨Z792,Z1775,(R u52 (R u50 Z2663 50) 52),Z3910⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4013 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1124 7),(R u120 Z2043 120),Z3231⟩,⟨⟨(R u1 Z382 1),(R Z4105 u112 112),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1365,Z2237,Z3572⟩,⟨Z622,(R u96 Z1565 96),Z2444,Z3801⟩,⟨(R u50 Z860 50),(R Z1848 u116 116),(R Z2748 u125 125),Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4032,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u120 (R u96 Z1207 96) 120),(R u121 Z2098 121),Z3339⟩,⟨⟨Z440,Z4126,Z440,Z440⟩,(R Z1401 u32 32),Z2302,Z3632⟩,⟨(R u70 Z670 70),(R u1 Z1649 1),(R u121 Z2528 121),Z3861⟩,⟨Z935,Z1895,Z2821,Z3952⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4052,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1257 121),Z2158,Z3412⟩,⟨⟨Z493,Z4153,Z493,Z493⟩,(R Z1478 u125 125),Z2340,Z3691⟩,⟨(R u7 Z706 7),(R u50 Z1710 50),(R Z2620 u59 59),Z3883⟩,⟨Z1022,(R u70 Z1940 70),(R u57 Z2924 57),(R Z3974 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3996,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1077 6),(R u71 Z1999 71),(R u57 Z3112 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4078,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1316,Z2223,Z3500⟩,⟨Z552,Z1534,Z2394,Z3756⟩,⟨Z814,Z1784,Z2704,Z3916⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4017 u76 76),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1130 7),(R u57 Z2067 57),(R Z3237 u59 59)⟩,⟨⟨(R u65 Z399 65),(R Z4111 u126 126),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1373 u123 123),Z2241,Z3582⟩,⟨(R Z630 u69 69),(R Z1586 u127 127),(R Z2460 u64 64),Z3823⟩,⟨(R Z894 u114 114),Z1852,Z2753,(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4037,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u57 Z1225 57),(R u121 Z2106 121),Z3372⟩,⟨⟨Z457,(R Z4131 u127 127),Z457,Z457⟩,(R u96 Z1412 96),(R Z2323 u125 125),Z3642⟩,⟨(R u70 Z679 70),(R u1 Z1658 1),(R u52 (R u50 Z2542 50) 52),Z3866⟩,⟨Z945,(R u6 Z1909 6),(R u120 Z2833 120),Z3958⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4057,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1269,Z2167,Z3424⟩,⟨⟨Z512,(R Z4159 u124 124),Z512,Z512⟩,Z1486,Z2345,Z3703⟩,⟨(R u71 Z723 71),Z1724,(R (R Z2642 u116 116) u123 123),Z3896⟩,⟨Z1032,(R u70 Z1949 70),(R u57 Z2928 57),(R Z3978 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4000 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1095 70),(R u71 Z2004 71),(R u57 Z3122 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4082 u112 112),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1320,Z2227,Z3519⟩,⟨(R Z601 u5 5),Z1550,Z2419,Z3762⟩,⟨(R u65 Z832 65),Z1799,Z2721,Z3920⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4022 u76 76),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1152 71),(R u57 Z2076 57),Z3320⟩,⟨⟨(R u65 Z408 65),(R Z4115 u112 112),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1379,(R (R (R Z2272 u76 76) u112 112) u124 124),Z3593⟩,⟨(R u6 Z647 6),(R u128 (R u96 Z1626 96) 128),(R u57 (R u50 Z2493 50) 57),Z3835⟩,⟨Z913,Z1880,(R u50 Z2770 50),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4042,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1232 57),Z2124,Z3378⟩,⟨⟨(R Z471 u76 76),(R Z4137 u124 124),(R Z471 u76 76),(R Z471 u76 76)⟩,Z1434,(R Z2328 u125 125),Z3656⟩,⟨(R u7 Z691 7),(R u65 Z1679 65),(R u52 (R u50 Z2553 50) 52),Z3875⟩,⟨Z980,(R u6 Z1918 6),(R u120 Z2839 120),Z3962⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4062 u127 127),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1281,Z2185,Z3434⟩,⟨⟨(R Z521 u76 76),(R (R Z4166 u124 124) u127 127),(R Z521 u76 76),(R Z521 u76 76)⟩,Z1491,Z2360,Z3710⟩,⟨(R u71 Z732 71),(R Z1745 u114 114),(R Z2646 u123 123),Z3902⟩,⟨Z1043,Z1958,(R u121 Z2934 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1105,Z2022,Z3178⟩,⟨⟨Z368,(R Z4088 u126 126),Z368,Z368⟩,(R Z1344 u59 59),Z2233,Z3564⟩,⟨Z612,(R Z1558 u32 32),(R (R Z2432 u112 112) u127 127),Z3784⟩,⟨Z847,Z1821,Z2729,(R Z3924 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4027 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u120 Z1196 120),(R u57 Z2083 57),Z3331⟩,⟨⟨Z425,(R Z4121 u126 126),Z425,Z425⟩,Z1389,Z2283,Z3610⟩,⟨(R u70 Z661 70),(R u96 Z1634 96),(R u57 Z2502 57),Z3854⟩,⟨Z928,Z1886,(R (R Z2804 u114 114) u126 126),Z3948⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4047 u127 127),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1249 121),(R Z2141 u58 58),Z3385⟩,⟨⟨Z480,(R Z4142 u112 112),Z480,Z480⟩,Z1451,Z2332,Z3670⟩,⟨(R u7 Z700 7),Z1698,(R (R u50 Z2566 50) u58 58),Z3879⟩,⟨(R Z1001 u116 116),(R u6 Z1925 6),(R u128 (R u120 Z2893 120) 128),Z3968⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4067,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1293 u58 58),(R Z2195 u59 59),Z3445⟩,⟨Z528,(R Z1505 u32 32),Z2382,Z3718⟩,⟨Z752,Z1763,(R u52 Z2655 52),Z3906⟩,⟨(R Z1053 u69 69),(R u7 Z1971 7),(R (R (R u121 Z2945 121) u123 123) u125 125),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3993,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u6 Z1067 6),(R u71 Z1991 71),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z311 71),(R Z4074 u124 124),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1306,(R Z2220 u123 123),Z3479⟩,⟨Z539,Z1513,Z2389,Z3737⟩,⟨(R u1 Z798 1),Z1777,(R u52 Z2667 52),Z3911⟩⟩,⟨⟨⟨Z35,(R Z4014 u127 127),Z35,Z35⟩,(R u7 Z1126 7),(R u120 Z2049 120),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u1 Z383 1),Z4107,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1370 u123 123),Z2238,Z3574⟩,⟨Z625,(R u96 Z1566 96),(R Z2456 u64 64),Z3803⟩,⟨(R u50 Z863 50),(R Z1849 u116 116),(R Z2750 u125 125),(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4033,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1216,(R u121 Z2100 121),Z3341⟩,⟨⟨Z443,Z4127,Z443,Z443⟩,(R u96 Z1402 96),Z2304,Z3633⟩,⟨(R u70 Z673 70),(R u1 Z1650 1),(R u121 Z2529 121),Z3862⟩,⟨Z937,(R Z1900 u69 69),Z2823,Z3955⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4053,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1258 121),Z2164,Z3415⟩,⟨⟨Z495,(R Z4155 u124 124),Z495,Z495⟩,(R Z1479 u125 125),Z2341,Z3696⟩,⟨(R u71 Z714 71),Z1715,Z2633,Z3884⟩,⟨(R Z1025 u5 5),(R u70 Z1941 70),(R u57 Z2925 57),(R Z3975 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3997,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1089 70),(R u71 Z2000 71),(R u57 Z3116 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4079,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1317,Z2224,Z3501⟩,⟨Z553,Z1546,Z2396,Z3758⟩,⟨(R u65 Z821 65),Z1786,Z2707,Z3917⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4018 u76 76),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1144 71),(R u57 Z2070 57),Z3317⟩,⟨⟨(R u65 Z402 65),(R Z4112 u127 127),(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1374 u123 123),Z2242,Z3586⟩,⟨(R u6 Z638 6),(R u128 (R u96 Z1617 96) 128),(R Z2461 u64 64),Z3824⟩,⟨(R Z896 u114 114),Z1869,(R u50 Z2758 50),(R Z3937 u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4038,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u57 Z1226 57),(R u121 Z2107 121),Z3373⟩,⟨⟨Z466,(R Z4132 u112 112),Z466,Z466⟩,Z1428,(R Z2325 u125 125),Z3644⟩,⟨Z682,(R u1 Z1659 1),(R u52 (R u50 Z2545 50) 52),Z3868⟩,⟨Z951,(R u6 Z1912 6),(R u120 Z2835 120),Z3959⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4058,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1270,Z2168,Z3425⟩,⟨⟨Z513,(R Z4160 u126 126),Z513,Z513⟩,Z1487,Z2346,Z3706⟩,⟨(R u71 Z727 71),Z1730,(R Z2643 u116 116),Z3897⟩,⟨Z1037,(R u70 Z1950 70),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3979 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4003,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1100 70),Z2005,(R u57 Z3123 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4084,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1321,Z2228,Z3522⟩,⟨(R Z602 u5 5),Z1552,Z2421,Z3763⟩,⟨(R u65 Z835 65),(R u52 Z1802 52),Z2722,Z3921⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4023 u76 76),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1153 71),(R u57 Z2078 57),Z3321⟩,⟨⟨Z417,Z4117,Z417,Z417⟩,Z1383,(R (R (R Z2274 u76 76) u112 112) u124 124),Z3602⟩,⟨(R u6 Z650 6),(R u128 (R u96 Z1628 96) 128),(R u57 (R u50 Z2496 50) 57),Z3837⟩,⟨Z916,Z1881,(R u50 Z2771 50),Z3945⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4043,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u57 Z1234 57),Z2126,Z3380⟩,⟨⟨Z474,(R Z4138 u126 126),Z474,Z474⟩,Z1439,Z2329,Z3661⟩,⟨(R u7 Z694 7),(R u65 Z1682 65),(R u52 (R u50 Z2554 50) 52),Z3876⟩,⟨Z985,(R u6 Z1921 6),Z2844,(R Z3963 u112 112)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4063,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1283,(R Z2191 u59 59),Z3437⟩,⟨⟨(R Z522 u76 76),(R (R Z4167 u126 126) u127 127),(R Z522 u76 76),(R Z522 u76 76)⟩,Z1499,Z2362,Z3713⟩,⟨Z735,Z1746,(R u52 (R u50 Z2649 50) 52),(R Z3903 u76 76)⟩,⟨Z1045,(R u7 Z1965 7),(R u121 Z2942 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4009 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1110,(R Z2034 u56 56),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z373 1),(R Z4089 u127 127),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1345 u59 59),Z2234,Z3566⟩,⟨Z616,(R u96 Z1561 96),(R (R Z2433 u112 112) u127 127),Z3786⟩,⟨(R u50 Z849 50),Z1832,Z2736,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4029 u76 76) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u120 (R u96 Z1198 96) 120),Z2086,Z3333⟩,⟨⟨Z431,(R Z4122 u127 127),Z431,Z431⟩,Z1390,Z2297,Z3611⟩,⟨(R u70 Z664 70),Z1640,(R u57 Z2505 57),Z3858⟩,⟨Z929,Z1889,Z2806,Z3949⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4048,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1251 121),(R Z2142 u58 58),Z3386⟩,⟨⟨Z481,(R (R Z4144 u112 112) u124 124),Z481,Z481⟩,Z1453,Z2333,Z3677⟩,⟨(R u7 Z701 7),(R u50 Z1701 50),Z2594,Z3880⟩,⟨(R Z1002 u116 116),Z1926,(R u128 (R u120 Z2899 120) 128),Z3969⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4068,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1294 u58 58),Z2205,Z3446⟩,⟨Z530,(R u96 Z1508 96),Z2383,Z3719⟩,⟨(R Z760 u32 32),Z1768,(R u52 Z2656 52),Z3907⟩,⟨(R Z1056 u69 69),(R u7 Z1974 7),(R u121 Z2982 121),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3994,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u6 Z1074 6),(R u71 Z1993 71),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z312 71),(R Z4075 u126 126),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1308,(R Z2221 u123 123),Z3481⟩,⟨Z550,(R u96 Z1518 96),Z2390,Z3739⟩,⟨(R u1 Z804 1),Z1778,(R (R u52 Z2672 52) u56 56),Z3912⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4015 u76 76),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1127 7),(R Z2059 u112 112),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u1 Z386 1),Z4108,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1371 u123 123),Z2239,Z3575⟩,⟨(R Z627 u69 69),Z1571,(R Z2458 u64 64),Z3806⟩,⟨Z873,(R Z1850 u116 116),(R Z2751 u125 125),(R Z3934 u124 124)⟩⟩,⟨⟨⟨Z161,Z4034,Z161,Z161⟩,(R u57 Z1220 57),(R u121 Z2102 121),Z3352⟩,⟨⟨Z453,(R Z4129 u124 124),Z453,Z453⟩,Z1403,Z2311,Z3635⟩,⟨(R u70 Z676 70),(R u1 Z1653 1),(R u121 Z2531 121),Z3863⟩,⟨Z939,(R Z1901 u69 69),Z2824,Z3956⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4054,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1260 121),Z2165,Z3417⟩,⟨⟨Z496,(R Z4156 u126 126),Z496,Z496⟩,(R Z1480 u125 125),Z2342,Z3697⟩,⟨(R u71 Z717 71),Z1720,Z2639,Z3885⟩,⟨(R Z1027 u5 5),(R u70 Z1944 70),(R u57 Z2926 57),(R Z3976 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3998,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1091 70),(R u71 Z2002 71),(R u57 Z3117 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4080,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1318,Z2225,Z3512⟩,⟨Z580,Z1547,Z2399,Z3759⟩,⟨(R u65 Z824 65),Z1789,Z2712,Z3918⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4020 u76 76),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1148 71),(R u57 Z2072 57),Z3318⟩,⟨⟨(R u65 Z403 65),Z4113,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1375,Z2243,Z3589⟩,⟨(R u6 Z641 6),(R u128 (R u96 Z1620 96) 128),Z2488,Z3830⟩,⟨Z898,(R Z1874 u5 5),Z2761,(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4039,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1229 57),(R u121 Z2109 121),Z3375⟩,⟨⟨(R Z468 u76 76),Z4134,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1429,(R Z2326 u125 125),Z3645⟩,⟨Z686,(R u65 Z1673 65),(R u50 Z2547 50),Z3873⟩,⟨Z972,(R u6 Z1914 6),(R u120 Z2836 120),Z3960⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4060 u124 124),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1274,Z2169,Z3427⟩,⟨⟨Z516,(R Z4161 u127 127),Z516,Z516⟩,Z1488,Z2348,Z3707⟩,⟨(R u71 Z729 71),(R Z1742 u114 114),(R (R Z2644 u116 116) u123 123),Z3899⟩,⟨Z1039,(R u70 Z1951 70),(R u121 Z2932 121),(R Z3980 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1102 70),Z2011,(R u57 Z3124 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4085,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1322,Z2229,Z3524⟩,⟨Z609,Z1553,(R (R Z2429 u112 112) u127 127),Z3776⟩,⟨Z840,Z1806,Z2725,Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4024 u76 76) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1155 71),(R u57 Z2080 57),Z3327⟩,⟨⟨Z421,Z4118,Z421,Z421⟩,Z1384,(R (R (R Z2275 u76 76) u112 112) u124 124),Z3606⟩,⟨(R u6 Z651 6),(R u128 (R u96 Z1629 96) 128),(R u57 (R u50 Z2497 50) 57),Z3840⟩,⟨Z921,Z1883,(R u120 Z2782 120),Z3946⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4045 u124 124),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1235 57),(R Z2138 u58 58),Z3382⟩,⟨⟨Z477,(R Z4139 u127 127),Z477,Z477⟩,Z1440,Z2330,Z3663⟩,⟨(R u7 Z695 7),Z1687,(R u52 (R u50 Z2557 50) 52),Z3877⟩,⟨(R Z999 u116 116),(R u6 Z1923 6),Z2845,(R Z3964 u112 112)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4065,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1291 u58 58),(R Z2193 u59 59),Z3441⟩,⟨(R Z524 u76 76),Z1500,(R (R Z2379 u112 112) u126 126),Z3715⟩,⟨Z739,Z1754,(R u52 (R u50 Z2650 50) 52),(R Z3904 u76 76)⟩,⟨Z1048,(R u7 Z1967 7),(R u121 Z2943 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4010 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1120 7),Z2038,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u1 Z377 1),Z4102,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1346 u59 59),Z2235,Z3569⟩,⟨Z618,(R u96 Z1562 96),Z2436,Z3787⟩,⟨(R u50 Z854 50),Z1836,Z2742,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4030 u76 76) u126 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u96 Z1200 96),(R u121 Z2093 121),Z3335⟩,⟨⟨Z433,Z4123,Z433,Z433⟩,Z1391,Z2299,Z3613⟩,⟨(R u70 Z667 70),(R u1 Z1644 1),(R u57 Z2506 57),Z3859⟩,⟨Z931,Z1890,Z2817,Z3950⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4049,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 Z1252 121),(R Z2143 u58 58),Z3388⟩,⟨⟨Z484,(R (R Z4145 u112 112) u126 126),Z484,Z484⟩,(R Z1476 u125 125),Z2335,Z3689⟩,⟨(R u7 Z703 7),(R u50 Z1705 50),(R u52 Z2600 52),Z3881⟩,⟨(R Z1003 u116 116),(R u70 Z1935 70),(R u128 (R u120 Z2900 120) 128),Z3970⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4069 u112 112),(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1295 u58 58),Z2214,Z3469⟩,⟨Z533,(R u96 Z1509 96),Z2385,Z3722⟩,⟨(R Z763 u32 32),Z1769,(R u52 (R u50 Z2661 50) 52),Z3908⟩,⟨Z1057,(R u7 Z1977 7),(R (R (R Z2998 u114 114) u124 124) u126 126),Z3988⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
