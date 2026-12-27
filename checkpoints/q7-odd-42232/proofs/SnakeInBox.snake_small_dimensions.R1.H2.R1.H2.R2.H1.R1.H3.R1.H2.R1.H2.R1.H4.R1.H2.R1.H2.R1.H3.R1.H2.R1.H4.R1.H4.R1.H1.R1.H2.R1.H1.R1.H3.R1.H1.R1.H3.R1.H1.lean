import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2476098 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522869) (lf 155653) (lf 155653)) (node (lf 89464347826477860678565896) (lf 16912449608) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7121298999747529801888) (lf 140202833862863)) (node (node (lf 1433759) (lf 3408241) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 981897982156300482) (lf 62129453998121)) (node (node (lf 119309428007063) (lf 1105937) (lf 119309428007063) (lf 119309428007063)) (lf 66524279119913) (lf 1744981) (lf 140203907735727)) (node (node (lf 53328528777241) (lf 105563317338136) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810909) (lf 122610245066955) (lf 140203706269886))) (node (node (node (lf 172037) (lf 3227975) (lf 172037) (lf 172037)) (node (lf 10994520702001000833058) (lf 17046683734) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235342531) (lf 106389051217826615441096736)) (node (node (lf 1234000593027235859) (lf 3391869) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 132504104607917) (lf 14027432133) (lf 1071986469458690218)) (node (node (lf 120407194837147) (lf 1106006) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703145) (lf 990910679573102740) (lf 13577312604388730732592)) (node (node (lf 2886000675) (lf 11274993704) (lf 2886000675) (lf 2886000675)) (lf 139100905971885) (lf 51133398294557) (lf 3244301))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 4094009381) (lf 136355548954736) (lf 4094009381) (lf 4094009381)) (lf 116561924366468) (lf 1925347)) (node (node (lf 46731190542357) (lf 1187973) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608667668) (lf 14027448523) (lf 8389501005)) (node (node (lf 10805813403) (lf 10201735192) (lf 10805813403) (lf 10805813403)) (lf 1414164371881811994) (lf 66526426882073) (lf 2039929)) (node (node (lf 3020234789) (lf 131953475846196) (lf 3020234789) (lf 3020234789)) (lf 106115691405487) (lf 121510733455517) (lf 3473689))) (node (node (node (lf 1679493) (lf 3514795) (lf 1679493) (lf 1679493)) (lf 4228259887) (lf 1663051) (lf 16040878279)) (node (node (lf 47830836387863) (lf 1089622) (lf 47830836387863) (lf 47830836387863)) (lf 12819308711) (lf 62128917192781) (lf 62129856929871)) (node (node (lf 86441664369572614550798358) (lf 14630920282) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1548349) (lf 1117015867454554264) (lf 1711436585126035516)) (node (node (lf 11342766243) (lf 116561118134336) (lf 11342766243) (lf 11342766243)) (lf 1581121) (lf 53332690034775) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 128105521160357) (lf 123159530176596) (lf 128105521160357) (lf 128105521160357)) (lf 869299194036617376) (lf 1144037465621479630)) (node (node (lf 1187857) (lf 3506545) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 6241755211) (lf 16712016041)) (node (node (lf 7969822190145161576596) (lf 11275395112) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023577) (lf 1531272257522401300) (lf 140203773485263)) (node (node (lf 106113677910169) (lf 119856968712216) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187741) (lf 999920078253867210) (lf 3219847))) (node (node (node (lf 1220741) (lf 3490121) (lf 1220741) (lf 1220741)) (node (lf 102815948431523) (lf 136354072559706) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 12986944727638820388896)) (node (node (lf 10403111059) (lf 3506557) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497320592) (lf 15906480325) (lf 1941613)) (node (node (lf 120409073901723) (lf 15033491552) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280873) (lf 5839052823) (lf 1085498367919587504)) (node (node (lf 15235063971) (lf 131952670539816) (lf 15235063971) (lf 15235063971)) (lf 9298023808194401697948) (lf 68725987057749) (lf 3211535))) (node (node (node (lf 756683911430455428) (lf 3539287) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11611234469) (lf 139654620758136) (lf 11611234469) (lf 11611234469)) (lf 12027664488512300269574) (lf 15772442787)) (node (node (lf 83418980840616371454885892) (lf 11275378728) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1387141674136010772) (lf 13893198023) (lf 132507057873069)) (node (node (lf 10805813397) (lf 12080783412) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 66526426865737) (lf 16712007864)) (node (node (lf 99517413499043) (lf 105565599039546) (lf 99517413499043) (lf 99517413499043)) (lf 12953575583) (lf 139103322218709) (lf 3244315))) (node (node (node (lf 918828892453732484) (lf 3424613) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243495) (lf 58829979607107) (lf 127558517047462)) (node (node (lf 10671546515) (lf 15033475168) (lf 10671546515) (lf 10671546515)) (lf 12013854871) (lf 123709085573325) (lf 69826438324303)) (node (node (lf 14966595743) (lf 15704662122) (lf 14966595743) (lf 14966595743)) (lf 68723839311931) (lf 51133398212635) (lf 16980345020)) (node (node (lf 11745419427) (lf 128655746220096) (lf 11745419427) (lf 11745419427)) (lf 96716463925156082222497824) (lf 53332690001999) (lf 3506473)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 8560118005452542083208) (lf 138552693194836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033730115) (lf 1144036915530023070)) (node (node (lf 663569) (lf 3424633) (lf 663569) (lf 663569)) (lf 62126769446953) (lf 6241755205) (lf 1630363545496281162)) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (lf 12416622745) (lf 117112149942421) (lf 9372026984762365821102)) (node (node (lf 123708011454617) (lf 136349643374616) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021045) (lf 999919527894007962) (lf 3449251))) (node (node (node (lf 73735) (lf 3178833) (lf 73735) (lf 73735)) (node (lf 129204361715875) (lf 131956428636256) (lf 129204361715875) (lf 129204361715875)) (lf 5704818755) (lf 123709890961617)) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 5436465227) (lf 62129722712109)) (node (node (lf 981886983818403986) (lf 16107233392) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184537) (lf 48934106603593) (lf 1085497268139327664)) (node (node (lf 12013887651) (lf 102266661453876) (lf 12013887651) (lf 12013887651)) (lf 35738356244527) (lf 68725718556749) (lf 3178773))) (node (node (node (lf 237573) (lf 3473755) (lf 237573) (lf 237573)) (lf 12685025453) (lf 48933703852101) (lf 195720049623076)) (node (node (lf 117108525703317) (lf 12483338298) (lf 117108525703317) (lf 117108525703317)) (lf 103915996881045) (lf 16040714439) (lf 139104396091565)) (node (node (lf 14832345237) (lf 12886089792) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 66526963769369) (lf 136904768684216)) (node (node (lf 810742502000967812) (lf 119859250413626) (lf 810742502000967812) (lf 810742502000967812)) (lf 12819325103) (lf 139103053717709) (lf 3178785))) (node (node (node (lf 385055) (lf 3359083) (lf 385055) (lf 385055)) (lf 11879702695) (lf 129206509478091) (lf 8121098345)) (node (node (lf 48930482233367) (lf 16107217008) (lf 48930482233367) (lf 48930482233367)) (lf 101167016493206) (lf 1080987069898670224) (lf 16175194347)) (node (node (lf 12819095703) (lf 16644186232) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 12765570287955624935450) (lf 8523735135)) (node (node (lf 57727649128487) (lf 139650862661696) (lf 57727649128487) (lf 57727649128487)) (lf 11806208974138999439392) (lf 69825498701855) (lf 3457325)))) (node (node (node (node (lf 1597603) (lf 3506497) (lf 1597603) (lf 1597603)) (node (lf 58826892337187) (lf 15704342614) (lf 58826892337187) (lf 58826892337187)) (lf 14161584323) (lf 53332690051105)) (node (node (lf 1712273) (lf 3539321) (lf 1712273) (lf 1712273)) (lf 132503030849709) (lf 14027432139) (lf 131407546245323)) (node (node (lf 50031738707987) (lf 1105992) (lf 50031738707987) (lf 50031738707987)) (lf 16711688377) (lf 990910679573217476) (lf 13577312605488510992432)) (node (node (lf 8265006124671490523280) (lf 102265856147496) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557138589) (lf 68725987057755) (lf 3383707))) (node (node (node (lf 1122439) (lf 3424597) (lf 1122439) (lf 1122439)) (node (lf 1053937981860438178) (lf 131957099724906) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 1013431976714764448)) (node (node (lf 46730922074131) (lf 1106053) (lf 46730922074131) (lf 46730922074131)) (lf 12550824099) (lf 7449731147) (lf 68726792478797)) (node (node (lf 4093878293) (lf 16912539772) (lf 4093878293) (lf 4093878293)) (lf 34638710399003) (lf 66526963769431) (lf 15168323762)) (node (node (lf 24741763391523) (lf 12080300084) (lf 24741763391523) (lf 24741763391523)) (lf 69823216705567) (lf 139103322218715) (lf 3277079))) (node (node (node (lf 1417361) (lf 3408225) (lf 1417361) (lf 1417361)) (lf 15906349229) (lf 99135754527527676485877828) (lf 15638225063)) (node (node (lf 7822122132367603810436) (lf 1089608) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846776247694688404) (lf 53331750412361) (lf 1135037413930401964)) (node (node (lf 2080595991) (lf 14228267092) (lf 2080595991) (lf 2080595991)) (lf 855787295844221082) (lf 136903762026649) (lf 208915598770236)) (node (node (lf 10846892702916925472774) (lf 136351925076026) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 140200551866527) (lf 9298167940976811344028) (lf 3162407))) (node (node (node (lf 1695889) (lf 3211631) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 120410416439491) (lf 8121032745)) (node (node (lf 84628054252200188107194376) (lf 16912523388) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953542185) (lf 14295916691) (lf 17114734831)) (node (node (lf 35736342749209) (lf 17046839422) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311925) (lf 122610379350219) (lf 17114710238)) (node (node (lf 89464347826477860678582308) (lf 15033172040) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691323553) (lf 69825364451359) (lf 3391797))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 286725) (lf 286725)) (node (lf 97318121824421) (lf 17046683720) (lf 97318121824421) (lf 97318121824421)) (lf 869299194305118384) (lf 140202833862815)) (node (node (lf 1695903) (lf 3441009) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 1053955576194228418) (lf 66527500509225)) (node (node (lf 101715631349909) (lf 1187975) (lf 101715631349909) (lf 101715631349909)) (lf 66524279119897) (lf 1531274456747122756) (lf 17114718443)) (node (node (lf 53330676293661) (lf 10201137176) (lf 53330676293661) (lf 53330676293661)) (lf 95509714830349899919622172) (lf 122610245066907) (lf 3162371))) (node (node (node (lf 303109) (lf 3408201) (lf 303109) (lf 303109)) (node (lf 10994736874783114616866) (lf 123159932829786) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14161633475) (lf 12986944728738600517664)) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 14832771277) (lf 1071986469458493610)) (node (node (lf 102814874558611) (lf 14630469639) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703129) (lf 5973401623) (lf 132507192107241)) (node (node (lf 1306066984232058915) (lf 119858042454056) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 139100905971869) (lf 68725718605901) (lf 3260685))) (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315365933) (lf 138554572243056) (lf 7315365933) (lf 7315365933)) (lf 1630279) (lf 1859779)) (node (node (lf 46732801155093) (lf 10200743941) (lf 46732801155093) (lf 46732801155093)) (lf 1387141674337476644) (lf 14027448519) (lf 8389500973)) (node (node (lf 10537361557) (lf 11274616849) (lf 10537361557) (lf 10537361557)) (lf 1414163272302936090) (lf 53332287332425) (lf 1693419987324829752)) (node (node (lf 3557105701) (lf 136351522422836) (lf 3557105701) (lf 3557105701)) (lf 106115691405471) (lf 139103053766861) (lf 3490073))) (node (node (node (lf 1417373) (lf 3539297) (lf 1417373) (lf 1417373)) (lf 7449485359) (lf 50033081294923) (lf 16040878247)) (node (node (lf 10256777031044682629126) (lf 14630469637) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12819308695) (lf 62128917192777) (lf 62129856929839)) (node (node (lf 10805829787) (lf 15033171985) (lf 10805829787) (lf 10805829787)) (lf 35738222026805) (lf 1794139) (lf 139104127525053)) (node (node (lf 11342766243) (lf 12885606464) (lf 11342766243) (lf 11342766243)) (lf 35738356162593) (lf 53332690034767) (lf 3408169)))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 1335429) (lf 1335429)) (node (lf 6789194545579406164104) (lf 128657088397396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869298094524989600) (lf 1008928926708908190)) (node (node (lf 139273) (lf 3539313) (lf 139273) (lf 139273)) (lf 35737416605737) (lf 5436448837) (lf 136905372803241)) (node (node (lf 7969822186296669536392) (lf 12080021511) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279021593) (lf 1531274456545656852) (lf 140203773485231)) (node (node (lf 123705863954585) (lf 123155503644696) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472891) (lf 999920078253867162) (lf 3227907))) (node (node (node (lf 1351813) (lf 3539273) (lf 1351813) (lf 1351813)) (node (lf 129204227498147) (lf 138553095848026) (lf 129204227498147) (lf 129204227498147)) (lf 4899512387) (lf 123710025212121)) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (lf 1482931) (lf 15906611405) (lf 7584194667)) (node (node (lf 120409073868947) (lf 15704342535) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280857) (lf 12617996333166656798742) (lf 8892402629997261095088)) (node (node (lf 11476983971) (lf 136350717116456) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401632412) (lf 53332555767837) (lf 3244303))) (node (node (node (lf 237585) (lf 3359067) (lf 237585) (lf 237585)) (node (lf 12684992683) (lf 139654889193596) (lf 12684992683) (lf 12684992683)) (lf 13893165251) (lf 7315431461)) (node (node (lf 99516071190675) (lf 12080021509) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608667668) (lf 14966972619) (lf 139104127639757)) (node (node (lf 12684894365) (lf 12482723857) (lf 12684894365) (lf 12684894365)) (lf 103916399648923) (lf 48933972287513) (lf 16711876792)) (node (node (lf 99517413531813) (lf 12482838586) (lf 99517413531813) (lf 99517413531813)) (lf 17114341567) (lf 123709890928797) (lf 3277083))) (node (node (node (lf 253969) (lf 3457381) (lf 253969) (lf 253969)) (lf 7449468967) (lf 12175256455500821782594) (lf 130857454583974)) (node (node (lf 711652314142883974) (lf 15704342533) (lf 711652314142883974) (lf 711652314142883974)) (lf 12819161239) (lf 132506252353743) (lf 69826438324271)) (node (node (lf 10671579287) (lf 16107044881) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 52232909840411) (lf 139104060407996)) (node (node (lf 1368227) (lf 131954281152576) (lf 1368227) (lf 1368227)) (lf 11806208975238779568176) (lf 69825498701911) (lf 3522857)))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123400) (lf 139652204838996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1450199766641705027) (lf 1843297)) (node (node (lf 1187977) (lf 3449251) (lf 1187977) (lf 1187977)) (lf 91880723694654925561987088) (lf 7315497029) (lf 1630363545496281130)) (node (node (lf 50029859676187) (lf 12885426183) (lf 50029859676187) (lf 50029859676187)) (lf 16711622837) (lf 121510599237829) (lf 1974385)) (node (node (lf 7084274890716363292816) (lf 138548666662936) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021037) (lf 1810525) (lf 3482023))) (node (node (node (lf 188423) (lf 3211601) (lf 188423) (lf 188423)) (node (lf 129205167055019) (lf 136354475212896) (lf 129205167055019) (lf 129205167055019)) (lf 5167980613) (lf 123709890961569)) (node (node (lf 1220629) (lf 57349) (lf 1220629) (lf 1220629)) (lf 1532083) (lf 5436465223) (lf 8389501035)) (node (node (lf 4093878299) (lf 16643981319) (lf 4093878299) (lf 4093878299)) (lf 136901614182553) (lf 66526426882133) (lf 1859795)) (node (node (lf 15235113123) (lf 105565196386356) (lf 15235113123) (lf 15235113123)) (lf 35738356244511) (lf 105180088500219139439820828) (lf 3227925))) (node (node (node (lf 368645) (lf 3277149) (lf 368645) (lf 368645)) (lf 15906250925) (lf 44535120437257) (lf 195720318058532)) (node (node (lf 117110136316053) (lf 12885426181) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163571364) (lf 16040845519) (lf 1135039063399416012)) (node (node (lf 14832607389) (lf 589841) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 66526426767385) (lf 2072701)) (node (node (lf 810742502202318980) (lf 123157785346106) (lf 810742502202318980) (lf 810742502202318980)) (lf 12819325087) (lf 139103053717661) (lf 3211553))) (node (node (node (lf 9961593105864873607174) (lf 3391851) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 120410282221763) (lf 7584161865)) (node (node (lf 84628054252200188107210772) (lf 16643981317) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 104465954029718) (lf 1080987069898653840) (lf 140203907735787)) (node (node (lf 14966579351) (lf 16912449553) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 1558296054712582170) (lf 8523604031)) (node (node (lf 31339370061861) (lf 14227767368) (lf 31339370061861) (lf 31339370061861)) (lf 106115691421881) (lf 52232909938767) (lf 3178801)))) (node (node (node (node (lf 873787397950718084) (lf 3522881) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831877675) (lf 16107044950) (lf 58827831877675) (lf 58827831877675)) (lf 15235326147) (lf 53332690018337)) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 13758980293) (lf 131407546245291)) (node (node (lf 10404224882845128286226) (lf 14227767303) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416524441) (lf 990910679573217428) (lf 111225344864161882050265136)) (node (node (lf 1335331) (lf 105564391079976) (lf 1335331) (lf 1335331)) (lf 139101174472885) (lf 53332555816989) (lf 3227913))) (node (node (node (lf 1237127) (lf 3473749) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 136355146301546) (lf 1417261) (lf 1417261)) (lf 112163408068740) (lf 1013431976714698912)) (node (node (lf 29139004465171) (lf 139269) (lf 29139004465171) (lf 29139004465171)) (lf 12550824083) (lf 6375989319) (lf 68726792478765)) (node (node (lf 6241361941) (lf 17046683655) (lf 6241361941) (lf 6241361941)) (lf 33539064422427) (lf 53332287348761) (lf 1040505)) (node (node (lf 2751766563) (lf 119858847760436) (lf 2751766563) (lf 2751766563)) (lf 11732696719620923834398) (lf 123709890977949) (lf 3375385))) (node (node (node (lf 1679505) (lf 3440993) (lf 1679505) (lf 1679505)) (lf 8707709976289488486564) (lf 99135754527523827993837576) (lf 16040927431)) (node (node (lf 7822230220957683957892) (lf 14227767301) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 846777897163456660) (lf 62128917192783) (lf 1135039063399170220)) (node (node (lf 4228112411) (lf 704529) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 136904298930329) (lf 208915598639164)) (node (node (lf 1324080283297005574) (lf 138550948364346) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 17114325167) (lf 9298167940976811278492) (lf 3211559))) (node (node (node (lf 1302663) (lf 3285391) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 129206509461699) (lf 7047028777)) (node (node (lf 119307280507029) (lf 17046683653) (lf 119307280507029) (lf 119307280507029)) (lf 35737953542169) (lf 14698569923) (lf 16175194319)) (node (node (lf 53328528793625) (lf 92369177608216) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311917) (lf 122610379350171) (lf 17114710206)) (node (node (lf 89464347790445215167578120) (lf 15704342600) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557171377) (lf 123710025195727) (lf 3424565))))) (node (node (node (node (node (lf 286739) (lf 3391803) (lf 286739) (lf 286739)) (node (lf 128104984289447) (lf 14227783764) (lf 128104984289447) (lf 128104984289447)) (lf 869299194305118368) (lf 140202699612367)) (node (node (lf 1695919) (lf 3457393) (lf 1695919) (lf 1695919)) (lf 35737416622121) (lf 5436448843) (lf 16712081641)) (node (node (lf 6789122479188201341064) (lf 10200743943) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953443865) (lf 12544200349672429617172) (lf 16040943823)) (node (node (lf 53330676293657) (lf 116558433779736) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187765) (lf 122610245001371) (lf 3187075))) (node (node (node (lf 565253) (lf 3424585) (lf 565253) (lf 565253)) (node (lf 102816082665643) (lf 128657491050586) (lf 102816082665643) (lf 102816082665643)) (lf 15235375299) (lf 12986944728738600452128)) (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (lf 7084346957107568115856) (lf 15906513101) (lf 1062978719843958954)) (node (node (lf 120409073885339) (lf 14630838362) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184565) (lf 52232641372183) (lf 132507192107217)) (node (node (lf 11208532131) (lf 123156577386536) (lf 11208532131) (lf 11208532131)) (lf 7084401006900703232156) (lf 68725718605853) (lf 3293453))) (node (node (node (lf 79790579942186610048679940) (lf 3424599) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90673421238059478307651620) (lf 139654083887216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 47833655337027) (lf 1859747)) (node (node (lf 46732801187861) (lf 10201636888) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674337476628) (lf 14966989007) (lf 139104396091627)) (node (node (lf 12684861595) (lf 11275477032) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 66526963769429) (lf 136904835801273)) (node (node (lf 3557138469) (lf 138550545711156) (lf 3557138469) (lf 3557138469)) (lf 140200686117051) (lf 139103053766813) (lf 3522841))) (node (node (node (lf 1679517) (lf 3375461) (lf 1679517) (lf 1679517)) (lf 3154468903) (lf 58829979623499) (lf 130857454813382)) (node (node (lf 10268893331) (lf 14630821978) (lf 10268893331) (lf 10268893331)) (lf 12416508055) (lf 101553310987325458780586000) (lf 69826572574799)) (node (node (lf 10805829783) (lf 15033573472) (lf 10805829783) (lf 10805829783)) (lf 35738222026797) (lf 52233044189259) (lf 16980476124)) (node (node (lf 11745435815) (lf 119859653066816) (lf 11745435815) (lf 11745435815)) (lf 35738221944865) (lf 69825498701915) (lf 3424553)))) (node (node (node (node (lf 1597573) (lf 3244351) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123428) (lf 131955623329876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1597507) (lf 1144037465621479582)) (node (node (lf 270353) (lf 3252619) (lf 270353) (lf 270353)) (lf 62125695672361) (lf 6241787981) (lf 136355549880488)) (node (node (lf 7969822190145161576584) (lf 12080701492) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953526453) (lf 12544200349672429617172) (lf 17114718415)) (node (node (lf 123708011454623) (lf 128653061865496) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665325) (lf 999920078253801626) (lf 3285391))) (node (node (node (lf 1613957) (lf 3162443) (lf 1613957) (lf 1613957)) (node (lf 129205167038635) (lf 139652607492186) (lf 129205167038635) (lf 129205167038635)) (lf 46734412128323) (lf 123710025179345)) (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 8707854109071898132676) (lf 68727060930667)) (node (node (lf 837756402579759250) (lf 15704580202) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288604825) (lf 1777753) (lf 1085498367919390896)) (node (node (lf 12013854883) (lf 138549740404776) (lf 12013854883) (lf 12013854883)) (lf 9298023808193998979228) (lf 68725987057741) (lf 3293455))) (node (node (node (lf 368657) (lf 3391835) (lf 368657) (lf 368657)) (lf 15906218155) (lf 113263053914246) (lf 195720318353476)) (node (node (lf 117110136283283) (lf 12080685108) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447603) (lf 16040714443) (lf 139104127639725)) (node (node (lf 14832378013) (lf 12483436602) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 66526963769417) (lf 136904768684216)) (node (node (lf 774711505958748292) (lf 116560715481146) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200686117039) (lf 139103322218701) (lf 3522845))) (node (node (node (lf 385041) (lf 3506533) (lf 385041) (lf 385041)) (lf 7449600047) (lf 12175328513094859710530) (lf 130857051930790)) (node (node (lf 1253401) (lf 15704563818) (lf 1253401) (lf 1253401)) (lf 104465954128038) (lf 1008921229322190992) (lf 13503584177088541343790)) (node (node (lf 12819095707) (lf 16107315312) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 1558297154291458122) (lf 139104060407996)) (node (node (lf 1433767) (lf 136352327729216) (lf 1433767) (lf 1433767)) (lf 11806208975238779568160) (lf 53332690001951) (lf 3260715)))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034107016) (lf 14630469718) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 53332690051161)) (node (node (lf 1319057) (lf 3473785) (lf 1319057) (lf 1319057)) (lf 91882494582086001678942224) (lf 7315628109) (lf 1630362445917274154)) (node (node (lf 50031738724379) (lf 12886007872) (lf 50031738724379) (lf 50031738724379)) (lf 12953526441) (lf 121510599237781) (lf 62129722499121)) (node (node (lf 8264866511433774596240) (lf 139648178307096) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100906021021) (lf 53332555817045) (lf 3514795))) (node (node (node (lf 319495) (lf 3375445) (lf 319495) (lf 319495)) (node (lf 129205167022243) (lf 138553498501216) (lf 129205167022243) (lf 129205167022243)) (lf 5704851525) (lf 123709622460577)) (node (node (lf 15944596496403) (lf 1105925) (lf 15944596496403) (lf 15944596496403)) (lf 1466531) (lf 6376005711) (lf 7315742797)) (node (node (lf 2214830101) (lf 16644104312) (lf 2214830101) (lf 2214830101)) (lf 9150449853405299277976) (lf 48934106603545) (lf 1859763)) (node (node (lf 8338730055520019054755) (lf 12080185396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956091) (lf 123709890978005) (lf 3277077))) (node (node (node (lf 9887797121271134814212) (lf 3318163) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992677) (lf 57730333810761) (lf 1603340847951675428)) (node (node (lf 117110136348821) (lf 12885991488) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163571348) (lf 8781650092566125297862) (lf 1135039063399415980)) (node (node (lf 1302559) (lf 1187912) (lf 1302559) (lf 1302559)) (lf 102816351084699) (lf 136904298930389) (lf 68726792364093)) (node (node (lf 1368103) (lf 128655343566906) (lf 1368103) (lf 1368103)) (lf 17114325179) (lf 9298167940976811344076) (lf 3359011))) (node (node (node (lf 1302673) (lf 3441003) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 129206375243971) (lf 7584161833)) (node (node (lf 84628054252196339615170568) (lf 16644087928) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 104465551376534) (lf 14698586323) (lf 132507192090831)) (node (node (lf 14966841503) (lf 16912621692) (lf 14966841503) (lf 14966841503)) (lf 35738221977645) (lf 1558297154224209946) (lf 1720444884026638398)) (node (node (lf 26940786647049) (lf 704584) (lf 26940786647049) (lf 26940786647049)) (lf 106115691421873) (lf 69825364451415) (lf 3211569)))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 16643981398) (lf 58827831894059) (lf 58827831894059)) (lf 13624729795) (lf 53332555735073)) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (lf 106114751766697) (lf 14832738507) (lf 131407411962027)) (node (node (lf 10404368998033204142098) (lf 14228185172) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622825) (lf 972894631594852500) (lf 13577312605488510795824)) (node (node (lf 2617548835) (lf 11274879016) (lf 2617548835) (lf 2617548835)) (lf 139101174472877) (lf 51133398294605) (lf 3178765))) (node (node (node (lf 1368199) (lf 3490133) (lf 1368199) (lf 1368199)) (node (lf 3288703013) (lf 138554169589866) (lf 3288703013) (lf 3288703013)) (lf 116561454579844) (lf 1013431976446263456)) (node (node (lf 46732801122323) (lf 1187845) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 7449731143) (lf 8389533805)) (node (node (lf 6241624093) (lf 17046757502) (lf 6241624093) (lf 6241624093)) (lf 34638576050203) (lf 66526426882121) (lf 991319)) (node (node (lf 3557072931) (lf 123157382692916) (lf 3557072931) (lf 3557072931)) (lf 11732696719070832476190) (lf 121510733455565) (lf 3408153))) (node (node (node (lf 1286277) (lf 3473761) (lf 1286277) (lf 1286277)) (lf 3288719403) (lf 99135754527527676485877768) (lf 16040927399)) (node (node (lf 1237015) (lf 14228168788) (lf 1237015) (lf 1237015)) (lf 12819308723) (lf 53331750395977) (lf 1957999)) (node (node (lf 4228112407) (lf 1187926) (lf 4228112407) (lf 4228112407)) (lf 846779546229620890) (lf 123159866671256) (lf 1711436585126035516)) (node (node (lf 1324083581899038726) (lf 139650460008506) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 17114325151) (lf 9298167940976408625308) (lf 3227943))) (node (node (node (lf 1433735) (lf 3309935) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 129207314800843) (lf 66528037642313)) (node (node (lf 119307817394327) (lf 17046741118) (lf 119307817394327) (lf 119307817394327)) (lf 66524816023605) (lf 14698569875) (lf 16175194287)) (node (node (lf 53330676293663) (lf 98966247473176) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311901) (lf 121510733439131) (lf 17114579134)) (node (node (lf 89464347826474012186542088) (lf 16107044936) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557171361) (lf 140202833862875) (lf 3473717))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3440955) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104984289445) (lf 119860995244116) (lf 128104984289445) (lf 128104984289445)) (lf 869299194305052832) (lf 140202699612319)) (node (node (lf 927837191354318982) (lf 3482023) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695688745) (lf 5167996997) (lf 16175145129)) (node (node (lf 7969714099905612644488) (lf 10201653272) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023593) (lf 1531274456747122708) (lf 16040943791)) (node (node (lf 87045020344130017658339344) (lf 10201251864) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187757) (lf 120410684874907) (lf 3195139))) (node (node (node (lf 1122437) (lf 3457353) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 131956025983066) (lf 129204361732267) (lf 129204361732267)) (lf 8338874188302428700867) (lf 12986944728738332016672)) (node (node (lf 14161191059) (lf 3473789) (lf 14161191059) (lf 14161191059)) (lf 8855234388183685070992) (lf 14832738501) (lf 1071985919098699946)) (node (node (lf 102815008776339) (lf 15033171975) (lf 102815008776339) (lf 102815008776339)) (lf 101716973658265) (lf 6376054807) (lf 1085498367919587536)) (node (node (lf 11476967587) (lf 128654135607336) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401697964) (lf 53332555767885) (lf 3162383))) (node (node (node (lf 684626317392527492) (lf 3473751) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879686315) (lf 138555109113976) (lf 11879686315) (lf 11879686315)) (lf 47834058006599) (lf 15772442819)) (node (node (lf 83418980732527781374738436) (lf 11274616837) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387139475112755220) (lf 16040730831) (lf 132507057873101)) (node (node (lf 14832345243) (lf 12080021521) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 53332287332377) (lf 16712007896)) (node (node (lf 99517145063587) (lf 139650057355316) (lf 99517145063587) (lf 99517145063587)) (lf 12953575599) (lf 123709890928845) (lf 3195163))) (node (node (node (lf 1679533) (lf 3391845) (lf 1679533) (lf 1679533)) (lf 4228243499) (lf 58829979639883) (lf 130857454813350)) (node (node (lf 10671562903) (lf 15033171973) (lf 10671562903) (lf 10671562903)) (lf 12819259559) (lf 101553901350691461298487312) (lf 69826572574767)) (node (node (lf 12819112095) (lf 15704342545) (lf 12819112095) (lf 12819112095)) (lf 35738222026781) (lf 52233044189211) (lf 16980476092)) (node (node (lf 1384615) (lf 123158187999296) (lf 1384615) (lf 1384615)) (lf 35737953509409) (lf 53332690034719) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3309887) (lf 1204359) (lf 1204359)) (node (lf 8560081976655523119240) (lf 136353669906516) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4765294659) (lf 1144037465621381278)) (node (node (lf 401425) (lf 3408249) (lf 401425) (lf 401425)) (lf 62126769446957) (lf 7315529805) (lf 1925227)) (node (node (lf 7969822190145161560200) (lf 12482723847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416622761) (lf 121510599237843) (lf 17114718383)) (node (node (lf 123708011454621) (lf 131951596797976) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665309) (lf 990912328639266970) (lf 3416479))) (node (node (node (lf 1105927) (lf 3457357) (lf 1105927) (lf 1105927)) (node (lf 102816082649251) (lf 128657893703776) (lf 102816082649251) (lf 102816082649251)) (lf 5167947843) (lf 123710025179297)) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (lf 12148170915) (lf 1695823) (lf 62129722712141)) (node (node (lf 981871590655615122) (lf 16107044871) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184553) (lf 53332287348821) (lf 1085498367650955440)) (node (node (lf 15235080355) (lf 139649252048936) (lf 15235080355) (lf 15235080355)) (lf 1564735) (lf 68725987057693) (lf 3473683))) (node (node (node (lf 630801) (lf 3440987) (lf 630801) (lf 630801)) (lf 11879686309) (lf 57730333745223) (lf 195720318353444)) (node (node (lf 99516339658901) (lf 12482723845) (lf 99516339658901) (lf 99516339658901)) (lf 103916265447573) (lf 14966972615) (lf 139104396091597)) (node (node (lf 12684861589) (lf 12885426193) (lf 12684861589) (lf 12684861589)) (lf 105015911276715) (lf 53332287234073) (lf 136904768684216)) (node (node (lf 810740302977712260) (lf 12482953274) (lf 810740302977712260) (lf 810740302977712260)) (lf 140200686117023) (lf 139103322218653) (lf 3522847))) (node (node (node (lf 647185) (lf 3539301) (lf 647185) (lf 647185)) (lf 11879702699) (lf 120410416455883) (lf 1908841)) (node (node (lf 31338296188951) (lf 16107044869) (lf 31338296188951) (lf 31338296188951)) (lf 104465954128022) (lf 1080978823360118928) (lf 13503584176538449985582)) (node (node (lf 14966579355) (lf 16643981329) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 1558297154291458074) (lf 2089087)) (node (node (lf 1384489) (lf 138551351017536) (lf 1384489) (lf 1384489)) (lf 11806208975238511067168) (lf 69825498701903) (lf 3309867)))) (node (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 15033172054) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 53332690051153)) (node (node (lf 1450129) (lf 3506553) (lf 1450129) (lf 1450129)) (lf 106114751783085) (lf 100344827939109294114947140) (lf 131407546245347)) (node (node (lf 50031738740763) (lf 589831) (lf 50031738740763) (lf 50031738740763)) (lf 12953526425) (lf 121510330671253) (lf 13577312605488510992464)) (node (node (lf 8265006124671624773776) (lf 98967321215016) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138605) (lf 53332555817037) (lf 3547567))) (node (node (node (lf 581639) (lf 3391829) (lf 581639) (lf 581639)) (node (lf 837765199746654370) (lf 139653010145376) (lf 837765199746654370) (lf 837765199746654370)) (lf 5704884293) (lf 1013431976714764496)) (node (node (lf 29138736029715) (lf 1089543) (lf 29138736029715) (lf 29138736029715)) (lf 1466515) (lf 6375989323) (lf 7315742765)) (node (node (lf 6241394717) (lf 16912449543) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 53332287348809) (lf 1728691)) (node (node (lf 1351717) (lf 116560312827956) (lf 1351717) (lf 1351717)) (lf 69823350956063) (lf 123709890977997) (lf 3227927))) (node (node (node (lf 1286289) (lf 3375457) (lf 1286289) (lf 1286289)) (lf 15906218149) (lf 48933703852041) (lf 16040927459)) (node (node (lf 6641530511650192507012) (lf 589829) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 828761849185206420) (lf 1712209) (lf 1080994218401956012)) (node (node (lf 4228128799) (lf 14227767313) (lf 4228128799) (lf 4228128799)) (lf 855787295844221098) (lf 123709622493337) (lf 208915598770268)) (node (node (lf 25841275035683) (lf 131953878499386) (lf 25841275035683) (lf 25841275035683)) (lf 140200551866543) (lf 8265136760400524181660) (lf 3506467))) (node (node (node (lf 1433745) (lf 3457387) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 129207314784459) (lf 8121032777)) (node (node (lf 84628054252200188107210760) (lf 16912449541) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1515577) (lf 14295916739) (lf 132507192090799)) (node (node (lf 1318945) (lf 17046683665) (lf 1318945) (lf 1318945)) (lf 35738221977629) (lf 122610379350227) (lf 140203773386943)) (node (node (lf 89462576903014139050622984) (lf 14630469704) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691389105) (lf 52232909938719) (lf 3375413)))) (node (node (node (node (lf 73733) (lf 3457347) (lf 73733) (lf 73733)) (node (lf 58827831861283) (lf 16912449622) (lf 58827831861283) (lf 58827831861283)) (lf 14161600707) (lf 12986944728738600517712)) (node (node (lf 1812111379) (lf 3375485) (lf 1812111379) (lf 1812111379)) (lf 132503030833321) (lf 15906480331) (lf 1071986469458690250)) (node (node (lf 102815008792731) (lf 704519) (lf 102815008792731) (lf 102815008792731)) (lf 16711622809) (lf 990909030104334484) (lf 13577312605488242360368)) (node (node (lf 2885984291) (lf 116559507521576) (lf 2885984291) (lf 2885984291)) (lf 139101174472861) (lf 68725718605909) (lf 3195149))) (node (node (node (lf 1630343) (lf 3539285) (lf 1630343) (lf 1630343)) (node (lf 4094042157) (lf 139653681234026) (lf 4094042157) (lf 4094042157)) (lf 954875284410613892) (lf 1013430876934635680)) (node (node (lf 29139004497941) (lf 1089553) (lf 29139004497941) (lf 29139004497941)) (lf 33538661720085) (lf 7449862223) (lf 7584194637)) (node (node (lf 85837127663781805736280084) (lf 10200743953) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414164371881812010) (lf 48934106505241) (lf 1040471)) (node (node (lf 29140078370853) (lf 128654940913716) (lf 29140078370853) (lf 29140078370853)) (lf 12953575611) (lf 139103053766869) (lf 3424537))) (node (node (node (lf 1417349) (lf 3490145) (lf 1417349) (lf 1417349)) (lf 3288719399) (lf 99135754527527676485861384) (lf 15637995687)) (node (node (lf 47830433718291) (lf 704517) (lf 47830433718291) (lf 47830433718291)) (lf 12416606375) (lf 62127843418185) (lf 69826572574827)) (node (node (lf 6375858207) (lf 14630469649) (lf 6375858207) (lf 6375858207)) (lf 855786745484361882) (lf 136354476007576) (lf 1711436585126035516)) (node (node (lf 1324083581831888902) (lf 12885491776) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 9371810785588751483038) (lf 1826911) (lf 3260711))) (node (node (node (lf 1695879) (lf 3375473) (lf 1695879) (lf 1695879)) (lf 16040452263) (lf 129207314768067) (lf 66528037642281)) (node (node (lf 119307280507017) (lf 1187847) (lf 119307280507017) (lf 119307280507017)) (lf 31339638497305) (lf 981901281160872082) (lf 140203907735759)) (node (node (lf 35736342732825) (lf 102264782405656) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810925) (lf 121510733373595) (lf 140203706269886)) (node (node (lf 89464347826477860678582280) (lf 16643981384) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115288670369) (lf 123710025195679) (lf 3506485))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x283c50e852f1465 0x15142998a16949b 0x281429c8a088a8b 0x27e2526ca4d0a8a) (w 0x27d2527c5390a7a 0x15365278a170a9a 0x19a2527c1c705ad 0x105c34f4a5183ce)) (q (w 0x1e444524a538836 0x1ca52bc75714ab 0x22743d44a598f52 0x296e00380730f0e) (w 0x27e252ec479084d 0xde43ac4a5f886a 0x2942531c6bd14c3 0xe141ac4a518e6a))) (q (q (w 0x1b2c0344385855a 0x226c3ce4a658d9a 0x1c533c0550f06 0x191c23f86a494d3) (w 0x1e0e3c1800694d7 0x1543cfc7890f3d 0x1a23d4c7a914db 0x1a843538259093e)) (q (w 0x29c61ca8a6494df 0x299a539c5c300d1 0x1ce2533c007038a 0x1a743bd4a758c82) (w 0x29e63c9886a94ef 0xb1a53dc12b0b15 0x30c4de4a7d8166 0x228c4474a7f9316)))) (q (q (q (w 0x1de2541c8671503 0xd2c2c54a858dfe 0x127c3b24a878e6e 0x2a2e117835e9513) (w 0x21a546c6450035 0x22bc4384a8f8502 0x1a44548c89f10e3 0x1a42549c6b314c2)) (q (w 0x1bc43534a958d66 0x78c3448668952f 0x2a6e35586929533 0x21a54ec2350d4d) (w 0x2a3a54fc70f09a2 0x12745444a8f89a2 0x2a861cb80689513 0x1a92551c55b0e95))) (q (q (w 0x54c2ed849d0956 0x2a9e21a8650954b 0x1fb2554c36f0585 0x46c11087cb10f6) (w 0x14c02880030002 0x116c259845e80a7 0x1fb634287468443 0x2aae155831305e1)) (q (w 0x2ab6555874311e5 0x886012801f0441 0x1fe2282c50511b5 0x1be43974a819502) (w 0x940118650955f 0x1ff43c9886b1563 0x2aac4658ab38582 0x8c010873d11e6))))) (q (q (q (q (w 0x2ab44654ab583aa 0x2ad446f4aad8582 0xcec07780dd03e2 0x7c60ac826500a6) (w 0x20863d5888d1041 0x2ab255ac3250e91 0x1e3c3c987f9112a 0x7c10087e30fce)) (q (w 0x239a556c0230042 0xc642aa88d3030a 0x142446d87490e8e 0xb043ff8795107a) (w 0x19e44798aab1196 0x8c0108aad0cde 0x3c407780dd004a 0x994029833b03aa))) (q (q (w 0x20a2029c1f102b2 0xb1c46541f18f2a 0x234c18c840a84cb 0xa0c0bb836107ca) (w 0xbcc18c88d28583 0x1d2a556c3af07c6 0x841634ab78632 0x1cf446f4ab98046)) (q (w 0x2af63cc88029577 0x1f1c08d82c1067d 0x1f6c3cc87891006 0x22cc16381df0fee) (w 0x8c01080030002 0x97c55588cb00a2 0x232a028c1d5155a 0x23ea08dcaab1572)))) (q (q (q (w 0x1fe408d47898e7e 0x14410087e30f1e 0x8c00f8abb11e6 0x754077815901ba) (w 0xc643a4405180a6 0x1f1e44687dc80a7 0x22cc03981df0f56 0x6a0efc8bb0006)) (q (w 0x236a3eec2b7056a 0x843a385550a12 0x234c0c288e7004a 0x1ffc3ca883d00a6) (w 0x19e447981d50236 0x3bc06e80510cde 0x16643ad405181e2 0x22b645788ac8237))) (q (q (w 0x1d3245dca790ff9 0x228c41b4aad8652 0x2b0643087fe957f 0x20ea561c2c7107a) (w 0x1424562c86b110e 0x2b263ca883c958f 0x2b2e155830f05e1 0x1ee43c687df03b5)) (q (w 0xc00088b301c6 0x1a2000c05102b2 0x1e5c4004003873a 0x173c2e9855c82b3) (w 0x102c255829d00d2 0x234c3a587670ed2 0xd841b7836311ee 0x235a0edc8bd003a)))))) (q (q (q (q (q (w 0x1a24528844308b6 0x164214ec025003e 0x208c14e478d88fe 0x76c16587f90f1e) (w 0xbc446582b3119e 0x1cf4479831d1556 0x5dc07680230042 0x20edc8c703aa)) (q (w 0xc743a4429d8e7a 0x231c14e88f30f73 0x14400081db0cde 0x606e80ef01e2) (w 0x199a028c73d11e5 0xf2c17940f18dba 0xbba14ec31503b7 0xe123efc2ab061a))) (q (q (w 0x842844801878a 0x228c45048b3804a 0x2b3e37c877a959b 0x2b46344832f0e91) (w 0x21a569c4390a31 0x1dec30086030e1e 0x2b5645e88b50efa 0x1d6a56bc7930fcd)) (q (w 0xc4c1774ad986d2 0x2b543c44adb8556 0x2b5646f818511ce 0x180456ec70d0ef1) (w 0xf6c1ee808715bf 0x231a570c8bd116a 0x1f8c571c1fd03ce 0x236c28488370f1e)))) (q (q (q (w 0x1d2c3a485550cde 0x2b86570878895cb 0x7c555831315c9 0x2b9601280230042) (w 0x6144738ae111bd 0xacc1774ad595aa 0x2b9e1c8835895c3 0x10220fbc1f7118d)) (q (w 0xc342024ae98546 0xf2c3c44aeb8736 0x7de10281f68f13 0x1f8c20487490506) (w 0x232c16387f90f1e 0x23cc18c8adb05e6 0x8c010801f0e7a 0x2b44463420591a6))) (q (q (w 0x1d2433781fd15db 0x812577c023003e 0x81646981770f12 0x2bc6159838b06b1) (w 0x446f8ad50409 0xd62000c0dd01de 0x224c40a40ef855a 0x1e4444842059122)) (q (w 0x1f0e43087c295ab 0x219a579c6d100d1 0x2bde4118af59146 0x1d2a57cc8a30ff1) (w 0x2be44094afb864a 0x2bfe189874a95fb 0x21a580c79110b5 0x2be43de4b0384fa))))) (q (q (q (q (w 0x8400f80f90596 0x79c5654b058046 0x2c261b7811a960f 0x1944585caf50fc5) (w 0x2aac0ea8ae4961b 0xacc1ea835895cb 0xb5428a855c961f 0xc4c57f8ae50ed2)) (q (w 0xd8c47b88cb0556 0xd8458788cf06d2 0x19bc5714b118222 0x2aac18981d50e92) (w 0x199a571c023003e 0xefc5704b1383ce 0x7540fb874895c3 0xf2c20182f30506))) (q (q (w 0x23ec58888d30632 0x232c58283610e7e 0x1f043c987e715c6 0x8c010801f01f2) (w 0x22cc46d41f781da 0x232c17f8aec9623 0x2c5639f88de95db 0x2aaa58bca551071)) (q (w 0xc1446588c703ce 0x1a244634b1985f6 0x2b6c46582ff0e92 0x23ec58c88d30796) (w 0x3740fb82f7162a 0x646f80010a46 0x1f7a0fbca550ff5 0x1b3c5794b158796)))) (q (q (q (w 0x237c000805095e7 0x1465638aa68003 0x1f9258dc1f70eb5 0x1e5c3f547e59126) (w 0x2c761cd87688fd7 0x237a58fc12b06bd 0xc4c3a645238a46 0x2c8e1558a749643)) (q (w 0x2c9641b88a310b1 0x2c12593caf708bd 0xa140ef4b2986f2 0x231c11081fd0402) (w 0x1d1c18e866f11ae 0x209c3f380230e96 0x8407c87c10f26 0x2adc46941df803e))) (q (q (w 0x2aca0efc1df0443 0x19bc011802107ca 0x164c2e48504850b 0xde426b88f70c7e) (w 0x20dc41482cb08be 0x1fa43c787950ff2 0x231c14282010fc6 0x1d1c18e866f11ae)) (q (w 0x8c010801f0e96 0x5dc57f88cb004a 0x77c110818511ce 0x238c2f0856e83bf) (w 0x236c2aa85bf11ce 0x23dc3b485930a1a 0x232c5828b2906c2 0x212c41b87e715c6))))))) (q (q (q (q (q (q (w 0x1f043cc878f0f26 0x7c07c87bb0f7a 0x22ca110c0250042 0x236c57288cb1586) (w 0x8840c288e70aaa 0x992110c0230042 0x1e4c3fc87e715c6 0x843de87c10f1e)) (q (w 0x1e243ef42658046 0x3840ef822111a6 0x237c06e80010a46 0xebc1608340850b) (w 0x75446382f30402 0x200c3f18aef15a2 0x1fdc3fc87990f1e 0x8c010801f058e))) (q (q (w 0x2b8446787490cde 0x3e414288cb0632 0x77c11088d304ca 0x37446f800101c2) (w 0x600f80210a46 0xd020efc4e30c4d 0x1e2456d422186de 0x237c0008b1911a6)) (q (w 0x2c644698aed01ba 0x2ba2000c0dd0002 0x1be43bc42658642 0x455d88f2850b) (w 0xb0627484ac8003 0x8021f2c66f1561 0xcac3a545058522 0x1e2645788408a47)))) (q (q (q (w 0xf923ccc8931089 0x1de21f2c79310d6 0x156458847bb8de6 0xf9441d47c18a5a) (w 0xc7c3a4874b0f82 0x647980011186 0x1d221f2c1e705e1 0xcac3a447c185ee)) (q (w 0x1d0c55f888e8fcf 0x200e221866c8ff3 0xb52413c887104d 0xf2c3be48298736) (w 0x21162e28a729083 0x22ce4fe867b1351 0x233e17f804301f1 0x1d943b3839d1089))) (q (q (w 0x2ac61cf876894e7 0x280a559c67b11b1 0x1b643984abb8cf6 0x2b8e02c805b0132) (w 0x2672572c6fd0e5d 0x22ce45986730cea 0x1b62574c4a7087d 0x2bb625580690b9e)) (q (w 0xbb2577ca890901 0x7a43334b05862a 0xe7c0014b198dfa 0x2ca60f382128007) (w 0x174c5794b2b862a 0x162a596c7690ece 0xb9416b4b2f89ea 0x18c1d342e5834a))))) (q (q (q (q (w 0x126c21f43a78752 0x226c41643a9882e 0x70c17f82c6905b 0xed43ba4b318186) (w 0x2cd645d864e9667 0x29a259bc1c31662 0x45408c846908ca 0x86c10f856f0ada)) (q (w 0x2cee56285029673 0x2cfe21a8b3d8c9a 0x193452bca5710d1 0x2d0e06182c49683) (w 0x10225a2c3790eb5 0x1cc44b64b478796 0x2d2e39e895c9693 0x1e0a5a6c6b30ead))) (q (q (w 0x2b1c32647838f0a 0x2d461d78356969f 0x19325a9c73d12e1 0x2d5e33b8b55886a) (w 0x141a5acc73b12f1 0x79c5824b5b8186 0x101a5afc3cb16bb 0xf2c3bd4b61878a)) (q (w 0x2d963ce805496c7 0x2aba5b3c5950a05 0xb0a557c099012e 0xfb25b4c2fd06c6) (w 0x30c2844b6b86c6 0x2dbe05f82c496db 0x1de43b285bf0c15 0x90411e83f096e3)))) (q (q (q (w 0x2dce3ac89748483 0x1b843d4c7a900e5 0x1e1e44e878696eb 0x3ca44ec0070fb6) (w 0x19325bbc17f017e 0x83a5bcc6ab0ce2 0x2d2c4b8868903ce 0x2dee0db80970126)) (q (w 0x14541b0876516e5 0xc4c15582d705a6 0x16c02c87130dae 0x70c4a488a1036e) (w 0x251421a89590c96 0x16bc3ab4b7396f6 0x2dfe3428aae96fb 0x25b45c0c73f12f2))) (q (q (w 0x2dce4ae8b731707 0x22405c80c114d1 0xb5a060c8ff117a 0x2dcc4aa4b858626) (w 0x2e1e359875896e7 0x2d22557caaf12d9 0x26404b86a90d56 0x2e263558b829693)) (q (w 0x1d225c5c9690c9a 0x19ec5c54b8d8d0a 0x219c5b9895d12aa 0x19325b9cb7b128a) (w 0x142235ac6b5086e 0x10a428f4b7b8166 0x197417a4b8b8b26 0x2e462d48756971f)))))) (q (q (q (q (q (w 0x1116215844508b5 0x25c25c9c4330c99 0x2dce5b98b959696 0x2abe3378671155d) (w 0x25145cbc31d0429 0x19bc04b80930cea 0x2e6e5c0895c9733 0x6dc5cc8b9d92da)) (q (w 0x2e5a5cccb4b12e2 0x25c25cbc0970126 0x1c825cdcb4b1736 0xc1407a4b9f89c6) (w 0x111429484df0182 0x10d4021845b08be 0x156c4ae89591282 0x14b45cf89650aaa))) (q (q (w 0x3060e081bb0522 0x25125d0c4e30e2d 0x1aac4aa80c10d12 0xc4c15582d29747) (w 0x25525d3c361174b 0x2e8c5cb89450182 0x25a45cd896d0d56 0x220441187bd036e)) (q (w 0x2d2c4b88b730f1e 0x2d1c4bc40c19732 0x2dce04b80950e7e 0x257252aca5510d1) (w 0x8525b9c32516e6 0x70c4a2832f0d12 0x3044a88b731292 0x25c40db80970126)))) (q (q (q (w 0x2b1c32940c19696 0x15544aa8959086a 0x19cc5c14b738a5a 0x1e44434864f172f) (w 0x1acc4aa8b87114a 0x2e66060896912ea 0x25525d1c73f12f1 0x2e0e5c18ba98ce6)) (q (w 0xbdc16782cb1291 0x1ff43a483610166 0x2e0c327886b0f26 0x1b5c3b24b838182) (w 0x157428a86851757 0x2e6402d80591706 0x2e0e076861306c2 0x25923cbc7971035))) (q (q (w 0x2cc0608b8316e6 0x25b434287309037 0x25c40d86a90d56 0x2e544ae89690132) (w 0x1acc3b389749037 0x2e0e40d86a912d2 0x25c25ccc4830b21 0x14542eb4bad8e76)) (q (w 0x77e0c281de975f 0x25e40598b731759 0x2ec62dc8768975b 0x294241860f0b21) (w 0x145406c8017014e 0x16c02b88c10ed2 0x2e0c5d6807900ea 0x2ece06080ed1036))))) (q (q (q (q (w 0x2ebe02d8057175d 0x19a25dac73f12b9 0x7ac3364bb783d6 0x2ecc5d787689773) (w 0x3045c1881b175a 0x1d9c5bf86d6975b 0x15825d7c05b00b2 0x145437c87790c56)) (q (w 0x1643b387690dae 0x206c5d68baf00b6 0x2a0c327456181da 0x1002541c6710e86) (w 0xbdc18489510796 0x219c3c7888f0e86 0x2abc04b80950c9e 0x24c17b8b28955f))) (q (q (w 0x2abc5ac4bad812e 0x2d660bd8626955f 0x1de43d385df00e6 0x1544bc879d0f0a) (w 0x8fc36e86e10dbe 0x138c5cf871704c6 0x22f40448b8112da 0x25743c2c96911fe)) (q (w 0x1d5c09e85ad12aa 0x216444088a5170e 0x219c434878f0f22 0x25944ba852d0c9e) (w 0x1e764b480c116e6 0x25b25b9c3290e91 0x1e7433787311752 0x158436c8aaf12e2)))) (q (q (q (w 0x16c02c881b1706 0x3042968099012e 0x15645ca45618166 0x206e1b0876c8db3) (w 0x194c553866f1691 0x142441d879310d6 0x25644aa8aaf886a 0x2cc2b089410db2)) (q (w 0x158606089690a5a 0x2dc25a4c31d05e1 0x1d43ce87170dba 0x15542ac894100f2) (w 0x22045d189690d56 0x138c32788670f1e 0x2e044b686d70d56 0x259402d8059172e))) (q (q (w 0x30455789590aaa 0x1e764aa89690a5a 0x2ca2557c4fd0259 0x2dc604b8093063a) (w 0x25525c1c76512e9 0x20ec2968503086a 0x2e5e2c9886b0f26 0x138c5d7c5e10c3d)) (q (w 0x25642df895512c2 0x1e3c42c852d172e 0x1d942c9896d10ce 0x2e5e02c805b0dae) (w 0x25645d9c4350a05 0x2e5c4b2855512aa 0x16436b87650b26 0x1e4c41d852d00b6)))))))) (q (q (q (q (q (q (q (w 0x193a5cbcb8110d6 0x3044b48b971712 0x1d5c2d687849713 0x25044b28b7d170e) (w 0x216429685590aaa 0x2294433878f1102 0x1acc32788690f22 0x1e164b480c112ea)) (q (w 0x25843c8c5fd0c75 0x164c2d4859f12ca 0x1e144ac84350a06 0x20ec2968099012a) (w 0x1acc327886b0f26 0x25a40608b8912ea 0x1c623c2cba312aa 0x29c06d4b7d8522))) (q (q (w 0x2d4a5c4c0571182 0xc7c5a94b978a46 0x240c05580ea9777 0x1d2c5a94bbd80ea) (w 0x15c057812e977f 0xc4c4b84bc180ea 0x2f164a48bc38e7a 0x2f1e5e18b5b1291)) (q (w 0xb144a883631299 0x25c44a4831907aa 0x1ffc17b873d1786 0x1d1a5e4c83d0f2a) (w 0x1dec39e8971171e 0x2f240618bc4971f 0x256439b8bbf171e 0x2e3e4ac8bbf178e)))) (q (q (q (w 0x25040838bc31711 0x2efc04a8093171e 0x41c2918b88971f 0x14cc29a89711282) (w 0x256404a8093171e 0x2e245dd810e820f 0x2ef45cb80950126 0x18442eb862b020e)) (q (w 0x1d402d80570aee 0x41e4ae859300f2 0x7fa5c4c1850c45 0x70c3284b8f8522) (w 0x10c0e18504972f 0x1a144aa896d1777 0x2cc44a24bbd8cde 0x20f43ca87ff063a))) (q (q (w 0x252429a80c30a0e 0xc7c4a04b319786 0x25744ac85931662 0x2c044484b318e96) (w 0x2c065988b529123 0x18ac5804b3192ba 0x190c5464b0192ba 0x1e12546c9031182)) (q (w 0xc4c4a447858cde 0x4044a08bbf8186 0x1e7405887850e92 0x25c453a8a8d0ac2) (w 0x1ce44ae89591696 0x30c19889408203 0x2cc2546c79d0e92 0x2c04305857b0202))))) (q (q (q (q (w 0x406083807500f2 0x41e5cf87951111 0x8da3cac31f0ab9 0x1643bd86a7069e) (w 0x1e14381873500ee 0x1e5415a874912ba 0x2574598810116a6 0x1e4580860b0af2)) (q (w 0x4064ae8ba300ea 0x140a3cac6410d3d 0x20ec100872108ae 0x1e3c3c987e31102) (w 0x10d432a886710d6 0xb0c45d8aa688af 0x138c30f47938386 0x2e22580c54310cf))) (q (q (w 0x20840394b318a8e 0x2f0e0e1864e9043 0x1c645e2c6dd0ef5 0x41c42f4bc7875e) (w 0x25c04a8b46820f 0x2f265668858968f 0x2f2e1bc86230eb6 0x18425e6c0d3021d)) (q (w 0x1e403a860f0b6a 0x172430546118202 0x40403c80750b7e 0x1e3c4508756979f) (w 0x25a4379872c97a3 0x2b8e04b8ae297a7 0x10225eac36f0eb5 0x2541e58bd78632)))) (q (q (q (w 0x1af43b04bd9812e 0x2d2c5ec897097b7 0x15645e64bdd8c22 0x2f7e04a80930656) (w 0x25525f0c53712a9 0x2f865f0861f09c6 0xc744a08bbd1289 0x1d1c3a582f7063e)) (q (w 0x21645f089650aaa 0x2b64450878f0fc6 0x25b44ae85df0b26 0x2d2c4b881011736) (w 0x2f3c4ba8bdd12a2 0xd5c53b8238977b 0x5403b80590e72 0xf542bd812f1782))) (q (q (w 0x2ef44a68b0f0566 0x16402b8949075a 0x2f743088bcf00ea 0xd7c34e823894ef) (w 0x1ce41ea877b0352 0xb5416b857b0756 0x155428a850f0c16 0x1d402c805715fe)) (q (w 0x4045e7807900ee 0x25c41898bdd0c22 0x40653b82ab1696 0x2f6a287c6bd0c99) (w 0x1642308c78f1142 0x1cdc23f8a6b06aa 0x1e3e54886928d3b 0xb1253bc6ab0c9d)))))) (q (q (q (q (q (w 0x4ac5cc4a918ff6 0x1ab43ab4bbd802e 0x2f3e430885e9783 0x2eb61858bad1289) (w 0x61431188910e85 0x25345b589489123 0x21841ea83131032 0x14b40c2862110be)) (q (w 0xbdc4aa84e3075e 0x217c5ec895090bf 0x1d24381878490bf 0x1df437c896d10be) (w 0x17845d1895d0ef2 0x25045a5897112ba 0x1b644b281010b26 0x258402b805b0bae))) (q (q (w 0x1eae3d580728db3 0x217e00a801909fd 0x25a4060867314ed 0x218637c870312da) (w 0x221c4358ba30ef2 0x255421a85031076 0x1cf44b8855512b2 0x1b6429681010b26)) (q (w 0x20f456082c48db3 0x21ae4478742907b 0x25723fcc7f90a0d 0x138c22c46d98db2) (w 0x2d2e44388849583 0x176a5b5c5530e85 0x25402b805b0c7a 0x2f7608080990db2)))) (q (q (q (w 0x2512433c53710cd 0x61414889410666 0x2f8617b83ed07d6 0x1a4a5f1c7ed12d9) (w 0x2d2c40b4be59672 0xfcc4a88be10e2e 0x138c355876706c2 0x1c0c4aa89690dae)) (q (w 0x19bc1d7805900b6 0x1d2c3a3896d0dba 0x1de437c87790efa 0x1b640808bb512f2) (w 0x2e545ee85c912ca 0x2f7431e85d697bb 0x25402b805b0db2 0xd6236cc1010132))) (q (q (w 0x10d42864bdd8152 0x2f8638187788a1b 0x1f7646089030fb9 0x25a2056c0ad0259) (w 0xb52481c6df0c82 0x224c4124be7819a 0x22944498a9097d3 0x2fae44987be9523)) (q (w 0x2514459829108ad 0x25044a8833312aa 0xc4c4a480c3151a 0x25a4060879d0d56) (w 0x164c3a482f712da 0x1b642df89590f0a 0x115e4ae8b8112ba 0x21a23cecba312b9))))) (q (q (q (q (w 0x29544304a8d9126 0x25d42c989551782 0x2b8c4b6879d0ef2 0x115e22b89690202) (w 0x115a571ca550c9d 0x1d5a22bc95d0f0a 0x1ce23c2c67315c6 0x115c3a34b818566)) (q (w 0x3d4292845c97db 0x2e7c059804303e6 0x250429b84e310ce 0x13d45ef89650a3a) (w 0x70c4ac89490b6a 0x19343278429086a 0x1efc412888510b2 0x224c44388a310d2))) (q (q (w 0x1d5c45288a71142 0x19bc4ae86d90b26 0x2cfa3dfc6ab12ea 0x16fc4b289590a6e) (w 0x255435587bf0b72 0x1a24342894512da 0x25a422b8bed0cde 0x115e4ae86d90b26)) (q (w 0x1efe38b8bd11101 0x140a412c8931071 0x10d441cc757162e 0x4045f048698d7a) (w 0x115e4ae8ba308ae 0xbd2450c2910e41 0x2b143284b3f87aa 0xbdc5a34ba38a06)))) (q (q (q (w 0x2f4622b8b94968f 0x2fb6014802d0a3d 0x2fbe014814f15e5 0xb0a5f8c4170905) (w 0x226c3d34bf39176 0x2fd60a2858e8f4f 0x162c2c684230905 0x2fe649a808697ef)) (q (w 0x2e8a5fdc3dd0ef9 0x2ffe0e18bfd886a 0x1472600c5431765 0x1dea601c029005a) (w 0x301e3808c0587ae 0x140a581c03d1605 0x2cf241bc8a3106e 0x12942764b3d8a86))) (q (q (w 0x27541b489e89813 0xf2407382ee9817 0xb4c0a780d8981b 0x14bc2814c0f85ae) (w 0x304e0ba83de9823 0x305603280670749 0x305e2e685cf00d1 0x30662e985d100d1)) (q (w 0x1caa60dc27b0471 0x307622684c309a2 0x1a25dbc645176d 0x162412c81451512) (w 0x13d42df8769165e 0x19403186d6983f 0x308e0f582f49843 0xbb2612c67516f9))))))) (q (q (q (q (q (q (w 0x19c36a4c2783ce 0x51453746d38da6 0x220236ac35f06ae 0x30ae3ac8c29959a) (w 0xacc6134c2d8e32 0x30c635e8c2c985f 0x30ce0b181410329 0xd5a5eec2bb17b9)) (q (w 0x9241ab4c35846a 0x30e62cc8756986f 0x6b60d681ab06ad 0x282a61dc1a703a1) (w 0xe2c3b34c3d8d56 0x1543cf87f4987f 0x1e1c003479f8526 0x1fd661587168f0f))) (q (q (w 0x2216442888710b9 0x281a31ac6350e61 0x1ab43ac4c2b8b32 0x15442a87a49883) (w 0x16bc1c0875a8f4b 0x311612682389887 0xd5a3d3c7a700e5 0x1b240344c47845a)) (q (w 0x5bc1ac4c498d8e 0x31360a383589897 0x21ca627c1410809 0x224c3fd48739146) (w 0x21de44388768ff7 0x11f432087050d3d 0x1ca426387309127 0x134c262872e98a3)))) (q (q (q (w 0x315603383ac98a7 0xfb262bc1530bba 0xea262cc18505f6 0x126c5f843a9805a) (w 0x30ce04a8c3297e3 0x7320e7c02b039d 0xac0e841cd8056 0x1106016844083a3)) (q (w 0x10fa21dc02d0875 0x2540cb443f805a 0x74e01581d2832f 0x3aa154c0970551) (w 0xfc54740eb8076 0x65604a8194951f 0x662023c039008d 0x2540c94199812a))) (q (q (w 0xa9604b82a48327 0x36a153c097054d 0xa406c40db8052 0x35e01480d681b3) (w 0x13b2277c09909dd 0x26427944ed8132 0x12601c804889e7 0x113221ec02d0879)) (q (w 0x264278444d807e 0x2ba60168ae889e3 0x30225b8c68916e1 0x92461d4c098132) (w 0x139e04884e69877 0x2a62022c01f0089 0x2442724a998c8a 0x112601b844889cb))))) (q (q (q (q (w 0x7620eec03503b9 0xcc0714035806a 0x766047829281c7 0x31a064c0210191) (w 0x2340c340c78042 0xa4e0478294830f 0x2a7a14ac641152d 0x191458c4a97807e)) (q (w 0x2b9e1568ae6953f 0x308a58cc3171819 0xad41724c0d856a 0x2dde17d8b7685cb) (w 0x30725dec4fd1779 0x1af43c24c1d807e 0x1e4e33d87928f0b 0x1a54ec6491539))) (q (q (w 0x1e8c02a40078f16 0x1563d080548f17 0x282039c7ad00e5 0x1f3409f40a18f5e) (w 0x5863e78160827f 0x68a3d0c7d50345 0x1fc412241a38fae 0x104e40f8412848b)) (q (w 0x91224bc82f092d 0x221c2094245910e 0x125e44384968827 0x20223d1c81d0f89) (w 0x207409f47ad903a 0x58640e8160827f 0x1e823d7c8af1095 0x228c40247a1915e)))) (q (q (q (w 0x1f36451884c8f8b 0x1e6a3e7c89b0fb1 0x22343d9479b911a 0x1ede44687b68f67) (w 0x1e2a003c88d000d 0x2154039478b90f6 0xee01d801a80e7 0x6a03fc07f0035)) (q (w 0xbc00d47d5916a 0xe601c801a805f 0x6a01ec03d0035 0x1ec00d403f807e) (w 0x1f603e801a80f7 0x6a3ebc9010035 0x244400d47d9924a 0x2016484801a8fe3))) (q (q (w 0x6a404c9070035 0x246400d481d921a 0x20be496801a903f 0x6a425c93d0035) (w 0x24a400d484d926a 0x21ee49c801a90ab 0x6a443c9150035 0x248400d488d923a)) (q (w 0x6e498801a9137 0x21a007c00f010d 0x4c04340118022 0x21e45c80868027) (w 0x11604580310089 0x122023c027008d 0xac61d4049804e 0x1f5600e87d49147)))))) (q (q (q (q (q (w 0xe2017c8b7005d 0x22fc3eb4039804e 0x21e46080868faf 0x1f62457c3bf15e1) (w 0x23443f847d991ca 0x201646488048fe3 0x2072404c8c51011 0x236440f481d919a)) (q (w 0x20be476882e903f 0x2132425c8fd1095 0x23a442a484d91ea 0x21ee47c887a90ab) (w 0x2232443c8d5110d 0x238444d488d91ba 0x6e478801a9137 0xfc245ac1c10c9d))) (q (q (w 0x1a9a45cc185060a 0x109a460c69f049a 0x70c16148e588fe 0x732480c2f911f3) (w 0xb5c16a890784aa 0x24360e18aa89213 0x244634f88c10db5 0x245601f803d0cd9)) (q (w 0x1d6248cc0650259 0x1af4486891d83ee 0x14ec4c8492186de 0x1d5a492ca33143a) (w 0x10e448849298d7a 0x166442a492d882e 0x14e444d49318fb2 0x15444c3493590aa)))) (q (q (q (w 0x91c35045398a72 0xac427c87389273 0x14740a88518927b 0x191c324801a95e3) (w 0x285c2a0898a9847 0x24c02445398a72 0xb6c15781cc8093 0x190c3324c3b85aa)) (q (w 0x14e629c892498b7 0x1ce2492c17301d5 0x183a62ec4f70c8e 0x182262fc07f00f6) (w 0x1ce2304c60d0106 0xa416b460d855e 0x2043074c618056 0x138c021845c98c7))) (q (q (w 0x1af43598a3898cb 0x31a60b7812c98cf 0x1934635c6b3147d 0x28bc2cc8a2498db) (w 0x31c626284f098df 0x8da639c6791121 0x132c63ac6a71182 0x312434f4c77810a)) (q (w 0x31ee0f4866c98f3 0x31f613d827f0369 0x31fe51b85991459 0x320606a839905a9) (w 0x136e27084db0f51 0x27aa641c2350da9 0x28a2642c99b0cea 0x1a8a643ca330b32))))) (q (q (q (q (w 0x17845164227844e 0x2852644ca371442 0x285a645c5e50bd6 0x32246458a230bea) (w 0x322e1b189009913 0x2812646c7031431 0x323e5048a070bc2 0x32464dd85e11371)) (q (w 0x324e2d384370a05 0x1d943b4839f14c9 0x325e18f8748992b 0x281264cc6b70489) (w 0x32765098c9b8e7e 0x2f9264fc73f1371 0x1d2a5f2c7af10e2 0x443ec4ca18662))) (q (q (w 0x25864b08013001e 0x174453280030ecd 0x189a651cc950ba6 0x1172652c091011a) (w 0x1ecc02a4ca789c6 0x32862ac8ca08f67 0x1d2a654c11914d1 0x32b62ac8cab863e)) (q (w 0xd94145821b1931 0xc7c4c04c998382 0x28ea657c74b0632 0x32c647a89711946) (w 0x2e7a659c2870e3d 0x25546514cb58522 0x113265bc9fb11b2 0xcc43a84cb989a2)))) (q (q (q (w 0xa4417c83ea8ea3 0x32f62ca85069977 0x32fe297853713e5 0x32fc504853113f1) (w 0x33060a985d6997f 0x201c4278b39067d 0x330e59285029673 0x331651c84e313f5)) (q (w 0xb0a663c2911171 0x187a0dfc36b037e 0x33262cb84dd89ba 0x332e27186df0e2d) (w 0x2992666c40f0891 0x27a43b387690ba6 0x15c2667c8d512a2 0x25ea19dc6950676))) (q (q (w 0x151c5ad4cd18186 0x138c2a7861e99a7 0x335e33d8aa699ab 0x334e0618ac319a5) (w 0x19920dfc301037d 0x105c5fa4cd98de2 0x147c254843b00d2 0x96427a85bf17da)) (q (w 0x163c0528c6897eb 0x2fd40a780691512 0x96427a8bed183e 0x2fd62df87690eca) (w 0x1d9a60fc4cb17e1 0x70c32a4c6994ca 0x3376021845e99b7 0x337e009800f0079))))))))) (q (q (q (q (q (q (q (q (w 0xfb2670c169080d 0xb12671c36302fa 0x33960618c5915fa 0x1c6438b828709b5) (w 0x2ac62e28ab099cf 0x33a64f486df13d5 0x286c675c6df1431 0x33be21a865499db)) (q (w 0x7e2216c42d0a05 0x802135c26304d6 0x141a678c08b011e 0xd8c6724cf3907a) (w 0x2ac45328a7299eb 0x33e60d5823699ef 0x2ecc467861d08bd 0x30c2a38043086a))) (q (q (w 0x1f0c56487fd104e 0x1b7c517461d8ffe 0x10b43c34cfb9462 0x1b7c4e0442d96ca) (w 0x10b452c4cfd937e 0x314164442d8f4e 0x1ffc3e180f499ff 0x340e2ac89869a03)) (q (w 0x1d62682c4d90c4d 0x16b426e4d0794aa 0x3426008884c89bb 0x214a685c0111009) (w 0x3da2d9c5b30f16 0x32ba0abc15d02ae 0x16a4615415d8a5a 0x4c008881c90a7)))) (q (q (q (w 0xfb2615c949001e 0x13b2657c369030a 0xed465744998932 0x1364223845c9a1b) (w 0x2dbe1b68b6e888f 0xdc0188ca7122d 0x1174666845e994f 0x29406b4ccd8086)) (q (w 0x7b43364d0f8286 0x189c24686229a23 0x34560b7858e9a27 0x1ce268bc1150add) (w 0x346e15a8d198c92 0x1abe26f86af0e2d 0x138c43381370c4d 0xd8c62c41378a6e))) (q (q (w 0x345a68fc3b51a3b 0xadc39c4d178b36 0x34542c44d2189fa 0x348e20a843a9a2b) (w 0x3324692c17b0f51 0xd8c65d4d278c4e 0x215a694c3b51977 0xbec67a48578f5e)) (q (w 0x136e04884da99eb 0x2f54695cbc90c3d 0x34be27a8c889a5b 0x2f52698c2ff1685) (w 0x16fc28d4d3383ee 0x124c38b4d3589ea 0x1e5c431449389c2 0x1e6e3cd805489c3))))) (q (q (q (q (w 0x10ea69bcd0f0a3d 0x34ee20b8d398936 0x34f6182818507dd 0x349269fc28d0e41) (w 0x335426e86270b5e 0x3332692c4e30a9e 0xc146864ccd8a9e 0x350e342874c9a83)) (q (w 0x27b26a2c6a90ed9 0x33fa6a3c30105f2 0x26431e4cff86da 0xe7460b463d812a) (w 0x18fa6a4cc9518d2 0x40604a80990202 0xb446e85c90a41 0x40431e4d4b8052))) (q (q (w 0x18f6546864e8203 0x1c7a6a6c1c319e1 0x1c5a6a7c091011e 0x173c6a44d519696) (w 0x70c53b4d49992a 0x1074264844c9aa7 0x355e1b082c29aab 0x146a6a9c6751aa5)) (q (w 0xe926acc4f50b6a 0x12842774d5b84b2 0x148431f8639098a 0xbec5a144ef8b92) (w 0x2d0e14483ea8c73 0x15b23d6c7ad1155 0x1c5a6aec89f0f5e 0x9441534d5f8d7a)))) (q (q (q (w 0x358e35e87209ac3 0x455c8d011185 0x254a000c021003e 0x7e048808b08be) (w 0x1482461c555156d 0x199a55cc029005a 0x6440874d018de2 0x44009803a9acb)) (q (w 0x31d639a8c749acf 0xb0a550cc811541 0x35a61bc82fb0ff6 0x8426b5c0b70589) (w 0x29626b6c1e7063a 0x20ba6b7c4bb02be 0x35ba6b8c6430c8a 0xbb26b7c03714da))) (q (q (w 0x1b0c3ac4d738626 0x190466c437f86fe 0x299e0de8a6699b3 0x2594008800f10a9) (w 0x35de1ea83569aeb 0x13be0a5814f09dd 0xff46bcc1690325 0x1a425286370c7e)) (q (w 0x1d943b4825909de 0x5fc1f843fd8b92 0x2bd444044ef86fa 0x19346becc251af7) (w 0x18f26bfc6750dbe 0x9e46224d818386 0xd7a6c1c0ef06ba 0x26ba6c2c3590496)))))) (q (q (q (q (q (w 0x14d45ad4d878386 0x30c41e85089b13 0x14d45b64d8b8a6a 0xe5425480689b1b) (w 0x16fc3b487650726 0x12a43b24d8f97ea 0xe4c1ca8c1900d2 0xe841d180689b23)) (q (w 0x365606982d49b27 0x65a6cbc1c50c9d 0x59c3be416982d2 0x6660cc81930c5e) (w 0x41413f8189010d 0x3666014802705e6 0x3f404382750811 0x134c2ae8d9901ce))) (q (q (w 0xc641e58ab70ef6 0xaac15983a51082 0x2fb402f805d0ed2 0x39c0824d998e6e) (w 0x366e01480270312 0x23f26cec4cb0b1d 0x23846cc8d9f8e7e 0x368639f88e09b33)) (q (w 0x1a2c402879311b1 0x368e006800b0012 0x140c6d2c435103d 0x16a456c88a5104a) (w 0x2c004800d11ba 0x23626d3c2b311a2 0x24345801b10d2 0x36a62d4800d0016)))) (q (q (q (w 0x23626d5c6bd0035 0x36a440281c317fa 0x16a429780530cde 0x2400682ab103a) (w 0x21ec6d388870016 0x2fb446e852f1b32 0x1cdc006800b0012 0x1df25fec8e911c2)) (q (w 0x1b743bc4d99878a 0x1c341ee80869b4f 0x36a63bc877d0502 0x9f46d6c44d0cd9) (w 0x9f639a800d010e 0x133c173c2e70cd9 0x1ddc0ba873504fa 0x1d14334427d9b52))) (q (q (w 0xbca6d7c73505be 0x11346d787490cba 0x181c0b985d71806 0x1dec269870f010e) (w 0x1cdc02e806104fa 0x9f65fe800d1b52 0x188a5fec1c31009 0x14bc0c28b5b164a)) (q (w 0x238413e8d9e964b 0x42c0b2819684fb 0x1c541004da9821e 0x337417f81c319b6) (w 0x201400d881d0086 0x2434486850556 0x29e4337800d0016 0x140c41d882715ae))))) (q (q (q (q (w 0x1d2c2968749086a 0x1d2c2ad880911b2 0x24006800b0b26 0x36be13e85c911ba) (w 0x70c3b382cd1199 0x29e43268ba30d52 0x1a2440285031076 0x24006800b086a)) (q (w 0x9f42e488dd0a62 0x36bc337859311c2 0x23f416e877c9b63 0x36c43a3862b0e7e) (w 0x207c13e88e11b5e 0xb76006800b0012 0x17415983190749 0xfaa166c2cd00be))) (q (q (w 0x19d4148863d102a 0xb343b4462b8386 0x10d45a742cd85ba 0x20746d8c0c31b5f) (w 0x156c40488d90556 0x1d243a5866f0a5a 0x1d9446e86a9059a 0x2c00482dd17da)) (q (w 0xb3613e8737001a 0xbfc4438ad11191 0x24005800d05f6 0xbe434488c885bb) (w 0x43c3a6819111aa 0x9c16e88c50ab6 0xb7617b827d0052 0xb7616e82ab1199)))) (q (q (q (w 0x300e39b85551805 0x36ce18f8aa304f9 0x20741b782b30fe1 0x2c166887b0556) (w 0x336a6dac009001a 0x22943ac4db794f2 0x247648e82c49b73 0x21ec16e86bd1b6a)) (q (w 0x36cc40480c3059a 0x207413e8c0311ba 0x2c004800d0556 0xcbc5fe82c69b6b) (w 0xde441f888702b2 0x236421a8d8b0a12 0x36d447886850e92 0x36cc40485350186))) (q (q (w 0x300c46e82ab103a 0x9f4166887b05ba 0x34005800911c2 0xb36199874a84fb) (w 0xb760e1861d058d 0x187638086ff010d 0x23825fec2a30429 0x1cf44264c038e7a)) (q (w 0x36d63008a849b67 0x36ee0ba816f06b5 0x21326dec3cb159d 0x2c13e8dbf9806) (w 0x23f213ec009001a 0x6043144dc18e76 0x213439e889a9b87 0x16a45f6888c9b8b))))))) (q (q (q (q (q (q (w 0x3400580090b26 0x371e11986a097db 0xb0a6e4c47d010d 0x17844334dcb86ea) (w 0x373e2fe877c9b9b 0x338a6e8c349046d 0x9d41534ce38766 0x1c3c38680869ba7)) (q (w 0x375e301877c9bab 0x11aa6ecc3311545 0x13d4446446b8822 0x2c00485a917da) (w 0x9c6b24bed801a 0x15546a54d658052 0x340058009111a 0x362e21a8d8a9a97))) (q (q (w 0x147a6edc3311ac9 0xa42df8ddd89ea 0xcb46b24ddf805a 0x10cc2468458865b) (w 0x335e0e18cd6891b 0x1e126b2c55b1bb5 0x30c16e4ddb8386 0x14362a5850c85bb)) (q (w 0x30c29a883d16b5 0x17a62f48d04907b 0x2c0048bed1261 0x33ca498c8e9001a) (w 0xde406185a90a8e 0x2fb6344874c96b7 0x322a679c23906b9 0x199a59ccb390ff6)))) (q (q (q (w 0x16a45ea4d058d0e 0x1d9434d82389bc3 0x181c0b785d706be 0x17400580610102) (w 0x1df46ea827d00be 0x138c38f4de38ef6 0x167c2834de58522 0x37a62cf875a9bcf)) (q (w 0x1de26f5c39105b1 0x12cc2734ded8c02 0x139e12f83ea8967 0x139a0cec19d0585) (w 0xcb446244e784d2 0x2447089350a82 0xcb6296800d0016 0x21c0c28db511d1))) (q (q (w 0xebc1ed83dd07da 0x204a6f7c36111aa 0x37ce3ac8df1959a 0xde46164df587d6) (w 0x352c4744df78522 0x3d407b80c3030a 0x37e4021881e9bf3 0x3400580090a5a)) (q (w 0x37ee04080ea9bf3 0x1a7a6fec2730551 0x37026ffc58909a6 0xf2c6134dc18796) (w 0x232413e873b11fa 0x35b63448d6c9c03 0x3182701c0270056 0x177c3be4c6184fa))))) (q (q (q (q (w 0x381e6ea877a9c0b 0x232413e82f7184d 0x318440e880905fe 0xf2c0058009001a) (w 0x366c7034e0985ee 0x366e17b83cb1c12 0xbe4703ce031191 0x318440e8d9b11aa)) (q (w 0x3417b8c0311ea 0x226a6cdc00b0012 0x368447e4e098e7e 0x367a6cdcd9b1c17) (w 0x2d1443d4d9f8796 0x65c0b382ee9c1b 0x3f613e805d01fa 0x34004800b1b7d))) (q (q (w 0x383e2aa874a832f 0x316431183af1c09 0x22a44558bcf0f2e 0xf543bd4e11830a) (w 0x20bc70ac6f31c27 0x2f545c388f10fe2 0xde44988e1117b6 0x23a4006800b0012)) (q (w 0x20145dd801a9263 0x1f94708ce030d0a 0x19bc006800b0012 0x37bc391877a9c2f) (w 0x138c3b2876911e2 0x216c31186270b26 0x178446c8e17102a 0x21ec6ef87490fb2)))) (q (q (q (w 0x383c47481851262 0x318440e88d51b36 0x65c656880911c2 0x382c00680090016) (w 0xa40138da8832f 0x33d4468472380ba 0x1df2498c3af07aa 0x3b449882ef124a)) (q (w 0x65c46e88d504fa 0x240068c61103a 0x24c66d088fd0016 0x1de26f1c3d51bc5) (w 0x175c53a8dd50aee 0x1d9c3b48da30dae 0x378c46883a506c6 0x17c02e80610e92))) (q (q (w 0x318440e88d504fa 0x23740058009001a 0x1fc430e8e129b47 0x22945ed8bd511e2) (w 0xde42d48c11104a 0x10d40738da310f6 0x3f447088d9020a 0x23f449888c50e46)) (q (w 0xa401386131b42 0x65c46e88d51b36 0x240068c61103a 0x2b5c70840fd8016) (w 0x30c21a85091076 0x156c337880911b2 0x3f4474874b0e92 0x2c0048c61103a)))))) (q (q (q (q (q (w 0x237446a8d9b001a 0x2c0048db3032e 0x2c004889b001a 0x2f0c40e40fd801a) (w 0x1d0c4478af518c2 0x2c00486771b36 0xd843b34197801a 0x3443d881d0586)) (q (w 0x1aa435e80090016 0x318440e81c3032e 0x3400580090036 0x19dc3a1888f15f2) (w 0x59404341979b36 0x7e41418c510812 0xbbc17681d503da 0x19dc13e86a91b82))) (q (q (w 0x70c32781c311b2 0x2b5c4478af501fa 0x366c33b8743112a 0x2332043c8d9032e) (w 0x3804043819798c2 0x16a4434408781fa 0x21c3a488f48c3b 0x237466b8e06810f)) (q (w 0x2c630881d1186 0x30c563800d0012 0x202446188dd086a 0x318440e88d91aca) (w 0x23f60058009001a 0x21ec498cd570ed1 0x56428185930b52 0x335c436886f1592)))) (q (q (q (w 0x10d470188050386 0x240068c61103a 0x3aa5edc8e90016 0x2417682f10792) (w 0x1a141534c6184fa 0xbac04081650812 0x355e02f800901d6 0x31846ab8d9f05dd)) (q (w 0x223465688e11c06 0x2c00488fd17b6 0x3f46cd827d001a 0x246df808711b2) (w 0xb2a043c00d0016 0x58207ec381017e 0x2d120b0c1170766 0x35a44524381914a))) (q (q (w 0x172470648fd968a 0x3400580090b26 0x21c18e8dc497b7 0x2324006800b0012) (w 0x2c0048da498c3 0x2b1c66b4d57801a 0x355c2844d65886a 0x31840e18ac30186)) (q (w 0x3722561c0c31b36 0x11842b987d90252 0x190408882330d3e 0x20bc1ac83570de2) (w 0x1d5435e86b311e2 0x1fc41b0827d0d52 0x24006800b121a 0x24343f883bf0c9e))))) (q (q (q (q (w 0x1f3457c8af50386 0x201433c8743111e 0x21c18c884d062a 0x366c006800b0012) (w 0x2f0c35487668eab 0x223c57a875510f6 0xc5440286790e86 0x21c4438319109a)) (q (w 0x366c006800b0012 0x223c57c82c306c2 0x201433c81c30e86 0x221c18c8315109a) (w 0x3400580871b36 0xa9460e47558012 0x1a1466c866703da 0x1bc402f800d066a))) (q (q (w 0x1a1c5894c1d8c82 0x20bc3788641183a 0x1aa435e86b311e2 0x3076006800b0012) (w 0x3602630c6710e85 0x2acc6c04d578cea 0x247018d69900a 0x246e2800d0016)) (q (w 0xf8460e800d0016 0x29826cfc087057a 0x21c60e8d9f114a 0x18ea60ec3e1057a) (w 0x249433387650e4a 0xbd45ed851f0e66 0x5dc0c283af11d2 0x83c14183f107d6)))) (q (q (q (w 0xac19a81e70d0e 0x9f40168029004e 0xf8415e80871b36 0x22340768c1d10f6) (w 0x24006800b1586 0x1e9a014c8a5102a 0x21b45b287c302ae 0x10c2f4864f0b36)) (q (w 0x2acc1308cc90c46 0x316445c85e111b2 0x238447481c3030a 0xa47018d4b100a) (w 0x366c45f88b7003a 0x307443d8ddf0fb2 0x2b0c44680ed0eaa 0x2054004800d0016))) (q (q (w 0x331c474402d90b6 0x247018d4b100a 0x36fc0abc00d0016 0x307443d802d0036) (w 0x2c56180ed0eaa 0xb640a8009001a 0x2d42392cbdb0ed1 0xa0c14d83ef0472)) (q (w 0x2c0158687041e 0x366c13e805f004e 0x1b5c3b3402783ce 0x1c944748185004e) (w 0x21c02f8061066a 0x229440a83e1057a 0x2b0c4468c1d10f6 0x24005800d01da)))))))) (q (q (q (q (q (q (q (w 0x188c2c98768804f 0xae47485e1030a 0x1fc40138d4b11c2 0x1f64016836106c6) (w 0x1d5460e887b1bbe 0x2c561888d01da 0xb642d8009001a 0x377c3ec8d4b0055)) (q (w 0x34005888d11c2 0x5ac075402b8012 0xd840158db28537 0x307443d88e110b6) (w 0x340058ac301da 0x1bc434f402b8012 0x23d40ab88f10d8a 0x3ac04184810e7a))) (q (q (w 0x19044708ddf00c2 0x22340768c1d10f6 0x24006800b1586 0x1bc4342872880c3) (w 0xa940ab88f10d8a 0x17c0f381ed066a 0x21ec1f082bd010e 0x340768ac3183a)) (q (w 0x36ca02fc0090016 0xebc62c88e91a96 0xac030805f05ea 0x307443d827d11c2) (w 0x340058ac301da 0x1fc2015c8150012 0xa41b08363004e 0xac006800b0012)))) (q (q (q (w 0x188c2c98764804f 0x238447481850bc2 0x1aa447880271a96 0xac476802d0d56) (w 0x21ec6ef87d910b6 0x22340768755183a 0x24006800b1586 0x10cc12f87a88053)) (q (w 0x111c0fe8201017e 0x38402188cf172e 0x1fb46fc88d91566 0x238445f88b7003a) (w 0x2470188050386 0x760c2800d0016 0x6c33a8bbb103d 0x352c40288e9003a))) (q (q (w 0x24006800b1c06 0x2fac3f28be91b8a 0x307443d8029151a 0x2b0c0768d9b0eaa) (w 0x76004800d0016 0x740e28d9b1b95 0x19e43a140298ff6 0xc6418a884d100a)) (q (w 0x2456a8029110e 0x21c6cd800d0016 0x7e414184068053 0x5ac0b182f503aa) (w 0x377c1c588af025e 0xefc13e805d0012 0xb41bf887a805b 0x2be456b81bf0fe2))))) (q (q (q (q (w 0x19e43a1888f112a 0xc6418a884d100a 0x366c006800b0012 0x22e2016c1c5010e) (w 0x352c40288e90516 0x3400580091c06 0x9c541801a80bb 0x23b435b805d109a)) (q (w 0x30741ba802b10f6 0x2054452802d11aa 0x223400e81c50052 0x3400580091586) (w 0x1d6200ec0ed1b36 0x36fa013c6c306f6 0x21c00e88cd0626 0x76006800b0012))) (q (q (w 0x36fa014c7030ef5 0x21c00e88c5063e 0x76004800d0016 0xae32087071b8d) (w 0x14ec47a8cab1189 0x172447488e1126a 0x2c00486b310f6 0xb62968ab9001a)) (q (w 0x14ec462831f0e45 0x23d202ec52d11d2 0x2c0048935156e 0x2aa202fc52d001a) (w 0x23c470a88d11a66 0x23d2030c5930d7a 0x24d4470805f00ba 0x3400580090b92)))) (q (q (q (w 0x382a02ec52d1572 0x20bc2968ab900c2 0x223402e887b005a 0x24005800d003a) (w 0x17e3458746805b 0x17c426853d1135 0xb40e188c911b2 0x21ec29686bd11e2)) (q (w 0x34005888d00ba 0x35a2016c01d0012 0x300c47a874b063a 0x21ec0168757114a) (w 0x223455c859300ba 0x14b4006800b0012 0x14d444d402d803a 0x2c004831f1012))) (q (q (w 0x176016801d001a 0x2c00485311135 0x1743a5405f801a 0x226a02ec01d0a5a) (w 0xb402e884d0a66 0x74006800b0012 0x221c19688c8805b 0x2c00482fd0602)) (q (w 0x230c474405d801a 0x14d429d8887111a 0x34005800905f6 0x186470805d11ea) (w 0x32b446e805f103d 0x17447a8061118a 0x340058009005a 0x1760cb802d803a)))))) (q (q (q (q (q (w 0x213440485411135 0x233402e83130622 0x2c004801d005a 0x1a2c3a74009801a) (w 0x360618d648017 0x7618a83bf185d 0xb60e081bb14d1 0x17621b843114cd)) (q (w 0x352202fc3790ec1 0xf455540618012 0x732043c0090076 0x55e16a82d90652) (w 0x212a0cbc6dd1229 0x19b212fc84d0e76 0x4ba13ec6410e06 0x5340ca432d828e))) (q (q (w 0xe6c0a6876886eb 0x65e00481968a67 0x1d9229ec249046d 0x382442545418b92) (w 0x1c960a2812c8e47 0x37423aac00918bd 0x12a421d47618496 0x54c0a3835a909b)) (q (w 0x26404a8790915f 0x22de0048a708f23 0x29ba45fc00914c9 0x2403448c58012) (w 0x2116004884480d3 0x2bca001c0090005 0x2457648c98012 0x233e0048b2c919b)))) (q (q (q (w 0x3122468c009181d 0x2436a48d58012 0x23660048c168dab 0x245246ec0091831) (w 0x2401f48e18012 0xf6004803c807f 0xea03fc00900fd 0x2403d403b8012)) (q (w 0x23a60048c7880f7 0x320a03ec00900f9 0x2464a48ed8012 0x23d60048cde91e3) (w 0x33da48ac00914e5 0x241fe49358012 0x29960048ca287fb 0x359a533c00918d1))) (q (q (w 0x246c94a6f8012 0x29ce0048aa094e3 0x363a541c0091b21 0xa3c3d440098012) (w 0x206e40d83ec9543 0x61463088990f2e 0x2ace5e885510612 0x2ae616b80a711a1)) (q (w 0x15c1e583d50749 0x53c06b4ac380b2 0xbc40b880ea95db 0x2022579c73705da) (w 0x25040088013001e 0x13d46ce8b2e965b 0x94011865496a3 0x1c3c1e6877a972f))))) (q (q (q (q (w 0x2f6e1e7877c9777 0x1da2360c6c11725 0x2322601c8bf0746 0x303e3b48765072a) (w 0x236446483930ecd 0x1a260bcc0f0b9e 0x2d5260cc4ab02a6 0x1a245564b558d56)) (q (w 0xe341c78068955b 0x312611a86a4983b 0x34e262cc01701b1 0x1aac3484c5f94a6) (w 0xe44156835698d3 0x320e34587b898f3 0x19ec0e18b351915 0x32561518728966b))) (q (q (w 0x5040e682030801 0xbb41ab83590356 0x18c1df830d05b6 0x80c0a183848407) (w 0x34c28d4203877e 0x337e3b489749947 0x213267bc51912b1 0x339467b4d338836)) (q (w 0x251419989411a66 0x1d403c8c2b0c56 0x259417b873300ee 0xebc35483610202) (w 0x1a5c3bd83f312a2 0x164389805b0dae 0x115c3b4874b0eca 0x204a34bc74b0626)))) (q (q (q (w 0x256469e85a90c22 0x25144a0851b0522 0xeb4194832b059e 0x15c1d783f312a2) (w 0x1d2c22b873300b2 0xd844ba810112ca 0xfce32b877a859f 0xb3e34b8747059e)) (q (w 0x184604b809516c1 0x229c3088a6112a1 0x70c4a6864f14f2 0x10ea308c6bd1242) (w 0x256428c8b618836 0xccc4a8894116b6 0x16c3088945065e 0x1d1c33784570e66))) (q (q (w 0x4044b2874b05ee 0x1846167869712ea 0x55c5f580b301f1 0x10c5cf86451106) (w 0x1cd402c89550a9e 0x6144a286bd0cde 0x25444a289410522 0x252419283290656)) (q (w 0x1d2c17b87470c22 0x1a5c4ba810112ca 0x1acc5e942cf859e 0x184604c80970d52) (w 0x2d52167c2cf17c5 0x138c4ac87171af6 0x25a421d89550a32 0x16c35e86410c86))))))) (q (q (q (q (q (q (w 0x1d1c33784570e66 0x25b4481810112ca 0xb3e16789790fda 0x10d438b8d7b0c99) (w 0x190436b469789c6 0x25d43b2805900b6 0xb3e3f68457059e 0x2d52481c12b0b1d)) (q (w 0x106c21f4b558ce6 0x2f8e6f883ec97a7 0x339616786410ac1 0x33de3998b610a3d) (w 0x21b4564852d16d9 0x339467b8959086a 0x34e602d8457059e 0x16a44ba86411755))) (q (q (w 0x25042ad89650a06 0x14b402c84351a72 0x25644368ac90e26 0x115c1678ce519ee) (w 0x29da5d5c95500b6 0x190453bc9690182 0x2e0a5d5c2cf1756 0x29dc53c88a7170e)) (q (w 0x1b5c2b0815706c2 0x16c320864512d2 0xb3c22b873500b2 0x2ea45d589490e26) (w 0x167c3ab42cf973a 0x29de35688388ac3 0x25825a0c6bd1681 0x16a42cf89650bfa)))) (q (q (q (w 0x2e7603b807500f2 0x2e525d4c6bd12d9 0x1acc32742cf859e 0x3396095835c9757) (w 0x2e7a67bc17b0c45 0x16e436c43e787ce 0x142269cc7650db3 0x2efe4368ac9177e)) (q (w 0x30c21a8673169d 0x1dc03a80791856 0x35264ac89550d52 0x1ce4059885f1211) (w 0x2b245b882ab0a12 0x19cc326886d177e 0x256435482cf086a 0x25b46a48b7f12da))) (q (q (w 0x1e743c8895516fe 0x14b42aa855b1282 0x1b6669c86d90202 0xfaa3cec29107e1) (w 0x1b645ca4bbf978e 0x2f1e23f85888db3 0x34e625a84bf0e2d 0x1d626a4c37b07d5)) (q (w 0xc142824d4b86d2 0x29ea282c6810086 0x30c1654a7b89fa 0x359627d87388597) (w 0x25326b3c5351765 0x2b640888361161e 0x1ebc452856f1bd2 0x25846b38835104a))))) (q (q (q (q (w 0x25544a885df173a 0x115c5ec863b0f22 0x2ed44bc873d12e2 0x25403b807500f2) (w 0x250436c89750132 0x156c5a9409992ba 0x26604c810112ba 0x1d3236cc2891541)) (q (w 0x28c06d4791863e 0x24c02b810f021a 0x15545ca495d812a 0x26604c89590202) (w 0x1d92080c0150259 0x6dc1694aa18d8a 0x1acc5c3864f06c2 0x2e761558d7296a7))) (q (q (w 0x6d25adc2fb16b5 0x16545d94d6783a6 0x35ce09e8a6c9ad3 0x2e7a6a1c5591a85) (w 0x2d2c1008cdd0c96 0x216c42e87e517d2 0x61414884e30c4e 0x192e33d8043060a)) (q (w 0x10ea6c7c01701ad 0x3646290851b09ee 0x309a630c55118c1 0x25444a483cb0556) (w 0xc2c1848303128a 0xd8416a494985ee 0x1e5c07983ed0166 0x61444b88990f86)))) (q (q (q (w 0xf2c4b6895118c2 0x84c1768687075e 0x24c565830f01ba 0x25542a781d5012e) (w 0x25e44a4809912ca 0x34744a640f3976a 0x2644b283af07aa 0x2f765ee80ea9597)) (q (w 0x34741f6894d06c2 0x25940c280ed00ea 0x2ed44bc8acb0132 0x1540e286509b27) (w 0x22f43138d1308a6 0x19dc04c89650112 0xa4c2498a6c80ab 0x12d41f8824108b2))) (q (q (w 0xd8c5b484bf0976 0x1540af83bd00e6 0x1f3c3e387f3101a 0x9a40ee87db0fc2) (w 0x37407b8b771b26 0x2f3c3cb8acb05ea 0x2be45a588270f86 0x225444b889915ea)) (q (w 0x22f40c28b6b111e 0x153c0ea88ff0112 0x255433b809912ca 0x30ac5da89791292) (w 0x1dc03a894501e6 0xf2c582405580f2 0x25e402a895101e7 0x1564a281d5176a)))))) (q (q (q (q (w 0x674273889d0069 0x226457c87971ad6 0x25b41b18c61111e 0x83c18a868712a2) (w 0x10344a681d10416 0x1f7415982b51856 0x1e44a280550556 0x1dc03a8059117a)) (q (w 0x259447f80970126 0x25e44a481d50132 0x322c4a64035976a 0x1e415582b31856) (w 0x337a02ac07700ea 0xfb44a6836106d2 0x15417a83af07aa 0x1f0c3cb80f701ba))) (q (q (w 0x223c44b889915f2 0x7545e8818516d6 0x19dc04c89650a9e 0x10c5da89791292) (w 0x1da20cec955006a 0x2434161897506c2 0x1d45ee41dd8386 0x2ed44bc83cb05ea)) (q (w 0x25d45d4864e841f 0x2534107838b159e 0x3b457a8af903ba 0x25244aa867717a2) (w 0xbb41868c2b0386 0x7545da89790796 0x1dc03a819d12a2 0x153c435803500f2)))) (q (q (w 0x252433b809912ca 0x6765da897912aa 0x29e443084150cd9 0x25643fe851b0a3e) (w 0x253406b82dd03ba 0x1f7415982b71856 0xd40ce87370556 0x15c03c86771292)) (w 0x2594167807700ea 0x2ed44bc80ed0132 0xd64aa81d517a2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5608350678745258303493),(1,1139522868864327824),(3,14647012050793696116740),(4,1139531116543778960),(5,1121528812863422633),(6,3247009803076939096089),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,1080970574069645424),(14,12953542825),(15,1477237858288304145),(19,208915598417965),(20,17114685630),(21,129758144192687),(22,1541626550355567458638367574507524),(23,106663500726279),(26,79722713505817),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(34,145138219417609),(35,10201727113),(36,1376393),(40,31435318319783436488048660),(41,16712007873),(42,1387207101252116521),(46,1724175668055445663579429754945540),(47,14020088505352482988085),(48,1139539913442074768),(52,112161730035856),(57,14942214005766452543494),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,1121502971991179410),(76,1843345),(80,1909540537132810259),(86,837767947586076827),(96,128657424261157),(99,10182981046451145187346),(100,10182981059645553156114),(107,810733705035423890),(108,954848893111279762),(109,954862087519248530),(113,1252047977422446610),(117,86871620378770),(119,855787295844245658),(120,127558516785263),(121,1148524019798319270),(126,93091900048575592447320089),(128,837759151493054619),(131,106691873031597623897301040),(141,1711436584387829820),(155,106389641527148872473321501),(159,130869614444426742494085140),(171,75262569062031781549850772),(172,3547445),(174,136895170871320),(176,1072084487135500449676905406486),(180,1008928924963709084),(195,10625612834976808796184),(201,864779649745649816),(202,1008894837821505688),(203,1017920179286458479),(204,9408816864274932793496),(209,1927563732809187363),(214,855787295844130979),(223,11363739317399145783337),(230,94569275629730),(231,98967322140834),(232,98967590576290),(233,98967590600869),(236,11215908654132681343016),(237,1148524020200947862),(239,871543943390403563851205845017),(248,3514697),(251,3121461),(257,7121289991998317936797),(258,3088705),(272,11585118262331840045082),(275,8781713157803979694253),(288,11806208971939237896224),(290,128452353101016640017219620),(303,1144050657814397074),(306,8892199942721839112352),(309,89464606297072073175277604),(318,140203504746662),(322,17114734814),(330,132506923385002),(333,85222352937106),(334,1148524019194314902),(338,864788446912544936),(339,1080961229026328744),(340,1080969475564880044),(352,71334925383002021839847620),(357,93090424327065744601022489),(358,136903694557337),(359,1859729),(370,815243352714961044),(371,1071980969417236659),(406,995415375020777618),(413,60154584790417697446583052991124185147),(442,1008927823371681944),(447,208915598319661),(448,1891580569146892341),(450,869299194237984922),(467,1135012671898730676),(468,14228742341),(498,101167016517782),(499,7464206541237527701206335371026465),(505,140203370766526),(510,626470203729587024648654225552),(521,1914070528260866115),(534,254426609642326730393683722865885989214686525366779908),(541,13691822274),(542,14228693186),(543,116561924366530),(544,14228750533),(546,99135754527531524776550408),(547,812120101421584155593287475208),(548,1468220762757849154),(550,13826056386),(555,16711917713),(565,12175256455500821782597),(582,99135754550050072937701446),(587,128452353245149422426865732),(588,123159329751243),(601,12396716473473078755399),(621,2292152470062705267505270049783812),(622,106390084249006641569701961),(624,2892097),(626,12396644407632502292552),(630,123159329751244),(631,96718677547953526690521113),(632,131956429430990),(633,131956429430988),(642,89464679944441726964629529),(646,12544200348022356516884),(647,1603350194404786244),(657,136903694655641),(665,1139516820744839325),(668,136354475475033),(670,837765199679496354),(672,139104060448981),(674,123153423212629),(678,15033376857),(688,1711436585126027349),(729,1947341606001797778061369811271684),(756,106389051190802268293767200),(772,139653010940122),(774,124258908283043),(776,1148550405862432877),(782,4612194978517500993609),(789,279807092273981522863165186089),(794,72846488539943021856555169),(796,11363577191111565156377),(798,231454446256164),(805,279803768798005839645829832729),(843,34156213174255431157719113),(846,71335294326897291684176051),(855,111225344864161332294426697),(858,1603340298196000845),(864,1603350193800585289),(873,138554573168874),(874,589330491430527478378198810768),(876,18776927656597554358921924727409786884),(913,139650997174418),(914,851282594758877330),(936,1121523865061171353),(938,9371954918369550155922),(944,851278747542053026),(961,14351864145614343290884),(962,563012082002894884),(963,14499438098204019703812),(964,3383639),(965,14794631044877875544068),(966,8670969634171383210138),(967,1715931938416320554),(968,136904768684185),(969,3136275288292529184809),(970,130857723322570),(971,3547457),(972,3449175),(973,9777116656828877504516),(974,96718234826097957221507104),(975,1541621601013594069809542570573828),(976,1860009738398629923),(977,3547417),(978,14942204997467551956996),(979,14351918195407746891782),(980,1582216129875072045039775274549252),(981,14610172612439680614406),(982,3121467),(983,3383643),(985,10219838514597906743300),(987,3252503),(988,16712007849),(989,140203907703006),(991,37783101322573159686963280),(992,16712007737),(993,3514649),(994,3416379),(998,3416411),(1002,106663500726277),(1003,106663500726289),(1004,981891382267494490),(1007,106115624247446),(1010,3449129),(1011,136904768397465),(1013,3547433),(1014,16712081624),(1016,873800593164091450),(1018,37783101322573159686864956),(1020,36573843380489414056017940),(1021,3449141),(1024,1148524020402397338),(1025,130857051668551),(1026,873790697559441448),(1028,873787398353469464),(1037,792358098408588031677958651936),(1038,873797294629208116),(1039,106663500726344),(1040,12064521930267762491398),(1042,3449173),(1043,3481929),(1044,9334921797192333541524),(1046,3187019),(1047,1053948976305422442),(1051,1878051628054650948),(1052,4612172457770585071684),(1054,27808503967444253914079257),(1056,17114579137),(1058,1139532216457855120),(1061,1144020968852832382),(1062,15906414786),(1065,981901275388715101),(1066,1008912980031717472),(1067,2892123),(1071,119860996235427),(1075,106389641527148872808980553),(1076,4612194975768721924169),(1080,3383659),(1081,3416427),(1083,3481963),(1085,1135013769598091388),(1090,3023201),(1091,873803891698974784),(1094,954869784503271508),(1096,2454429082889943008314959898017817),(1097,129758144454863),(1101,106663500726358),(1104,111225344855152482161532969),(1105,12080996517),(1110,3383679),(1111,995399983804268701),(1113,16107503721),(1114,1603340847951487017),(1115,9335119983614021296272),(1116,96717644530287597978984473),(1117,2924853),(1119,1139541013624488080),(1120,1071985919098699949),(1121,136904298897601),(1122,71939757254702510428618896),(1124,1139543212781961360),(1126,8744810656961022754960),(1127,1139543211171610768),(1128,64079857656643871470452882),(1130,1085497818096042128),(1132,1139534415615328400),(1134,1139532216055201936),(1136,1071980969148563602),(1138,71032730817084561135534275),(1140,72846562340430664325890192),(1142,589330491430527478378198753424),(1144,1139539913106530448),(1146,7600842276523591581840),(1148,1387141674337476649),(1150,4612100385330790957081),(1152,1387144423384981545),(1153,8117553796212875288723),(1155,103915124465826),(1156,6789217068525479542932),(1158,11363757331797856657449),(1160,76171182144862937689981130),(1162,1139540462795235472),(1164,923340188796805266),(1166,4612172440176251281428),(1168,4612194957624632320041),(1170,122605748281490),(1172,208915598811228),(1174,623994324130717185556929355971),(1176,11364333881060846116900),(1178,1139539913039421584),(1180,8781713157805590323373),(1182,124259109609619),(1198,7969948304130679447697),(1200,981897980142665818),(1318,136354475966553),(1319,6789217068525546659988),(1320,127556637843625),(1321,1071986469458452675),(1322,3121509),(1323,196271215050844),(1324,14462598659850004201478),(1325,1582191371073917402547305542893572),(1326,68312389428000567644946627),(1327,123151745458245),(1328,1711436585125814325),(1329,1711436585461358645),(1330,1139539912636768400),(1331,1139539910958743696),(1332,1541626551262151142884897198227460),(1333,1062978719374139562),(1334,14499483139698522718212),(1335,7600842271575050961040),(1336,1139522868595826832),(1337,527424119073666837143614800016),(1338,15772303538),(1339,37783101309053563638030404),(1340,3481957),(1341,999920078253678739),(1342,1387190602604912676),(1343,8264952076524132671509),(1344,3088693),(1345,9335011876332243476624),(1346,140203907596495),(1347,8191345281054270775475),(1348,16980222155),(1349,7010605019008228155546),(1350,3449189),(1351,1076469725167599760),(1352,1715904447135522836),(1353,4612181473215237333045),(1354,1630371791967707210),(1355,1148549309974954128),(1356,136902486597795),(1357,1630365194897940522),(1358,1071985917487964323),(1359,132506721837219),(1360,139104396075228),(1361,136904298659993),(1362,623992812530671267157087068330),(1363,1603338647653392420),(1364,11363757331797856657444),(1365,136901345722518),(1366,136903694655657),(1367,8080624266071344644251),(1368,139102919336093),(1369,5132033981250440898804640825983001),(1370,136904768495797),(1371,16711876801),(1372,64080853794336300875415704),(1373,139646433304617),(1374,3383611),(1375,3416405),(1376,812122821762973238486863757380),(1377,1148522921024979089),(1378,2924885),(1379,1607833451187699732),(1380,3514709),(1382,3416445),(1383,17114734782),(1384,16711688361),(1385,8117540287063797637315),(1386,3449209),(1387,3481897),(1388,1711436584052072507),(1389,136901949825174),(1390,17114579151),(1391,17114603727),(1392,106115422945430),(1393,209464213700644),(1394,1085495067505197231),(1395,1139515171880214682),(1396,121510263562434),(1397,1139516821348982944),(1398,851279295821291666),(1399,1139530566318252226),(1400,972894631594852509),(1401,950360687586246802),(1402,3416421),(1403,2924873),(1404,3416373),(1405,136903694753973),(1406,2629941),(1407,16711876789),(1408,106389641527148872808964169),(1409,927846537807249552),(1411,12148088982),(1412,14020088499305101877301),(1413,2924841),(1414,163284456603684),(1415,140200350539930),(1416,186931204521989),(1417,130857454813353),(1418,140200686035094),(1419,3121493),(1420,106114818760857),(1421,169882935853116),(1422,139102986444981),(1423,8080529691030267969683),(1424,136904768684213),(1425,15772303541),(1426,240188780772717486579781115929),(1427,107900466719733738002481160),(1428,1044936280432255112),(1429,1044941228234580104),(1430,927837191354384408),(1431,999920078253891738),(1432,106389051217826615239647257),(1433,14093884489946221781051),(1434,3984825518432148955177),(1435,3984965141015310966809),(1436,9774840459913776518642349408419306951256706170884),(1437,1607835650412421188),(1438,32644834489262066398470212),(1439,1148520721263411350),(1440,563012082808356932),(1441,96718234826099057001693231),(1442,1711436584052072501),(1443,140200685740089),(1444,1121494175092883606),(1445,3481969),(1446,208915598762076),(1447,3984965142666726113300),(1448,990912328840634522),(1449,940942031044051779442476671080),(1450,1603343596932210761),(1451,1603347995045830729),(1452,106389051217824415880568857),(1453,4612122914324849532953),(1454,106115624222889),(1455,140200686010537),(1456,15235383493),(1457,17114710209),(1458,14315015698961427202052),(1459,12544222869320035377220),(1461,13872496536163998695449),(1462,12544182333623511719961),(1463,11363460092572981239833),(1464,16711491729),(1465,136904768397481),(1466,153826075057111709574152350216366183202820),(1468,1603347995381555268),(1469,1531305792828514372),(1470,111225344864161882050142249),(1471,140204444622993),(1472,15168323771),(1473,129757137215612),(1474,1121495824964288660),(1475,208915598762044),(1476,106389051217826615440973849),(1477,959382179283705925),(1478,16712081592),(1479,732894659248564768110910160904),(1480,1711436585126076501),(1481,1603340847951749193),(1482,2031761),(1483,195720318353413),(1484,579423041849166354041907200154),(1485,1974417),(1486,136901949825190),(1487,111225344855152483302449200),(1488,111225344864161882050404425),(1489,3837337146881521254436),(1490,136901815607460),(1491,136901345706045),(1493,1603350194002133028),(1494,1044914836263608345),(1495,106389051208818866430599248),(1496,139103322202300),(1497,1531274456747122761),(1498,1187967),(1499,15570878627),(1500,130857051930787),(1501,17114341551),(1502,70730351788226115544768659),(1503,61150978808562874863023971386710753328),(1504,1711436585461702748),(1505,1603340847951552553),(1506,17114316911),(1507,8670969634721743126723),(1508,3121505),(1509,309514329740872988888255602720),(1510,65289853400927223680278664),(1511,3514721),(1512,1810577),(1513,124808798503109),(1514,1711436584052023349),(1515,1121502422839460000),(1516,140204444229777),(1517,140202632290463),(1518,7010609527554516910231),(1519,1121513417351569553),(1520,17114685662),(1521,14056711752231344865312),(1522,562164749229097569010686127702842412154884),(1523,7859159753297432559763),(1524,3449161),(1525,3449113),(1526,136903694680233),(1527,9335137999112042094736),(1528,128656686538949),(1529,1607818056078630948),(1530,1139531116543688848),(1531,70730351792736862132076698),(1532,9150512897751291920504),(1533,17114579103),(1534,72846340790327503502999688),(1535,31435465907253422452023337),(1536,1531277205794627657),(1537,9335119983616101621904),(1538,140203705983151),(1539,140203907309743),(1540,130307161989326),(1541,8633941019887496151101),(1542,12752019606),(1543,1139543211641364624),(1544,12544222869869724082244),(1545,9371950397727291424942),(1546,923343489412317364),(1547,1139543211976908944),(1548,1067474620406661264),(1549,1076488965346123938),(1550,918838240383246480),(1551,128657827389637),(1552,131957302050973),(1553,1080993118420090992),(1554,13577312605488510672937),(1555,104465954128041),(1556,3121521),(1557,927840490963058740),(1558,37783101322573159686701104),(1559,104466155503785),(1560,4612194985665400111152),(1561,123156108107928),(1562,8670825501939333480611),(1563,7010609527555859259557),(1564,1711436585126076507),(1565,6936804533563573993620),(1566,1053958868621434964),(1567,139104060186811),(1568,1711436585461702716),(1569,1711436584387518493),(1570,1067481766225600674),(1571,8670825501939333480621),(1572,8707921672961711890595),(1573,8228103644170304241823),(1574,8154316667875466035357),(1575,7121298999747529646235),(1576,1085497268139319472),(1577,1085495068512084144),(1578,9298082356639026282652),(1579,76170591772478738653487284),(1580,954870333856481429),(1581,130857454584003),(1582,129206912049330),(1583,1071986469458501829),(1585,1144037465621381295),(1586,6652910155882276769684387900235801),(1587,131957099831405),(1588,1630365194897940554),(1589,1144042956669296749),(1590,107603769945603031427776580),(1591,8634085152667758051421),(1592,131956429545681),(1593,2454411750822624843276801093738521),(1594,71939757146614470708412578),(1595,71939757254721204609564834),(1596,1139515171880214698),(1597,1071980969417105571),(1598,8818561578617231671459),(1599,9371954915616207380573),(1600,7859182271295569412253),(1601,16712081577),(1602,1080969474960334912),(1603,9150593986731625611357),(1604,139653010899039),(1605,1387144423317872681),(1606,140203772428374),(1607,1008926177526276180),(1608,981883681323606068),(1609,1531277205526192205),(1610,8892402629997260972201),(1611,16712007833),(1612,15680214383551335211049),(1613,14228119636),(1614,17047388244),(1615,12080635956),(1616,136903493427353),(1617,8117540287063797440665),(1618,1585320401457315857),(1619,12101573076292473651207),(1620,123875410563966681466545386598760192196612),(1621,16711876761),(1622,16711852185),(1623,792319407653467451461401509913),(1624,9335169511115562352746),(1625,111225344864159681416126505),(1626,911158025053409143213663985705),(1627,1139527816665972808),(1628,16040648898),(1629,96718234826099056934559785),(1630,12544222869320035377172),(1631,123159530119255),(1632,8265136760400524181693),(1633,1589821251902939204),(1634,1080992560543703121),(1635,96718234970215894344867865),(1636,106389051217826065685258313),(1637,911162256478263255051019231305),(1638,54504960150233189029299359746003116057),(1639,9335011873583396634688),(1640,6198790602642570936341),(1641,29319845709401078253256729),(1642,106389641527148872808865817),(1643,1603328201487458345),(1644,132506923630790),(1645,13134568226420125245481),(1646,812120101089506725772176728089),(1648,8228117156068765073567),(1649,96717644530287048760139807),(1650,8080520683831013228691),(1651,33615797800456672231659040655817814511996060614660),(1652,8855491103255029473344),(1653,1053912139377270870),(1654,1080992561953103958),(1655,13134568226421266260004),(1656,10920940896786378424337),(1657,579412764798963876194101248154),(1658,29319587364915352709799961),(1659,106389051217826615440695321),(1660,837765199746654375),(1661,8855491120847215517792),(1662,8855491096657959706676),(1663,11363577187812560371741),(1664,1085496718383661222),(1665,1121515618521759768),(1666,1085498367247982758),(1667,196271215050812),(1668,614080526323379183558149144696),(1669,510089935508051612032952303656),(1670,792320013149539043741067051033),(1671,98966449619093),(1672,130857051930799),(1674,990912328639266975),(1675,12765583799854018551837),(1676,129206710583459),(1677,15772303523),(1678,96717644530288698228908057),(1679,96718751479049958145302553),(1680,15168397459),(1681,13691838661),(1682,32154429971678521008880133346533593942607945318404),(1683,2157826314143824837549357088167646152077864753058023522308),(1684,96718751551107552183230505),(1685,14056855885013754511440),(1686,309514329740872988889262284853),(1687,1144037464950333535),(1688,11363577188362316226585),(1689,15906660549),(1690,1139531116745236628),(1691,66498779337643690846019736),(1692,13577312604388730855503),(1693,1663173),(1694,96717644530288697490612249),(1695,111225344855152482161369129),(1696,792320013149539043741066928153),(1697,1121528812662096025),(1698,139102986403949),(1699,1116998264529788969),(1700,96718677547956825762431021),(1701,1711436585125814331),(1702,10920940896787183771665),(1703,1657386792662138897),(1704,15680241429891399876688),(1705,1603343596931948585),(1706,1663175),(1707,1896077572778139689),(1708,1013430327178862740),(1709,8744621485983115149468),(1710,1715923141249425482),(1711,13577366650333441097808),(1712,1080967826297438376),(1713,13577366650333038247984),(1714,124259512377522),(1715,559603305986690145413538037923),(1716,12544222869320035377225),(1717,11363464596172608577555),(1718,136900540399752),(1719,1927017100693637863179502787624964),(1720,128658095358058),(1721,118780393213842136129208324),(1722,8265069193209423577184),(1723,1148521271623303338),(1724,1004408280825692312),(1725,3023205),(1726,13171484235866900537385),(1727,38387564223372722847621161),(1728,1896074823730634793),(1729,586854307718535750471763902618),(1730,855786745484386458),(1731,1144006672784990245),(1732,12544200349122673680409),(1733,26297272851906477079044121),(1734,12544177830023884349465),(1735,878300893853974677),(1736,990910679573168276),(1738,7859159753297432559769),(1739,1603340847951552557),(1740,140202632290491),(1747,17114579055),(1748,554662426678488025538321612936),(1749,8855310942778535420013),(1750,1071980969954132134),(1751,3984965142666726154260),(1752,32644834448725820655968281),(1754,140203907621071),(1755,15680218908592043368489),(1756,230905831325756),(1757,1004406083547381919),(1758,17114734785),(1761,106389051208817216625811481),(1762,136352462291090),(1766,106389641527147773230243913),(1767,140202833830078),(1769,1080995314088116392),(1771,140202833592479),(1772,136904298733721),(1773,4612194975767715029033),(1774,990912328840544404),(1776,14020088499304699224117),(1778,911158025127196119508502192169),(1779,12544348970109601751060),(1780,1711436583985127484),(1781,9334894773945100435604),(1782,140203706294479),(1784,3121473),(1785,176480005750844),(1786,37782916652445147639250992),(1787,309519166034519324153791029289),(1789,96217469214866),(1790,1080969476504428716),(1791,584378731273521082861757259978),(1794,17114316895),(1799,136904298897592),(1801,17114710203)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476098,get4 s2476098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192c0cec5df0ef1 0xb3c333868512da 0x2644b2854f03aa 0x2ed44bc8bd912a2) (w 0xd44b88b71128a 0x3046c841dd92aa 0x3e410089590166 0x2a345f587e516aa)) (q (w 0x138c148871f1106 0x1be4381896d12d2 0xc1402181dd0dba 0x25444a281850cf6) (w 0xd44b88bd916e2 0x2f445da897900b6 0x2644b289550a9e 0x3061e58028806b))) (q (q (w 0xebc43c8d7307d9 0x177c69c87810dde 0x61414786270c52 0x2644b28089117a) (w 0x77639089790d1e 0x19cc4b88b7f12d9 0x83e5da89790cee 0x11740218b131289)) (q (w 0x1c5c36e86650886 0x2dac44a8b4b104e 0x83c2a782cf175a 0x1af404c896509c6) (w 0x9a65cd896d12ea 0x82c15582b503a1 0x79c1e5831516ba 0x25e404b809300b2)))) (q (q (q (w 0x2e6c134868d176a 0x1b740ce42698e82 0x2d2c5e787170c4e 0xc245b58895112e) (w 0x1af41348951030a 0x153c5da897912ea 0x2e6c4b684e3041e 0x1b5a0cec09912ca)) (q (w 0x110c559848d03ba 0x16402d81e70cda 0x22643cb8827059e 0xa2445089450c52) (w 0x1b743c083af0e42 0x67444a8b4b0e2e 0x189c2ef8bb512f2 0xc245b58897179e))) (q (q (w 0x138c0c2854f041e 0x2644b28b9b12da 0x1e041d7881a83bb 0x1aa435589690e06) (w 0x1e5c31385df03ba 0x2dac44b8899179e 0x153c5e881850612 0x2e6c4b684e3041e)) (q (w 0x25e40ce809912ca 0x3044b4419d976a 0x7765da89790d56 0x77438b86dd16c5) (w 0x2d1c5b588951696 0x2ed44bc819d12a2 0x2e6c4b684e3041e 0x25e20cec09912ca))))) (q (q (q (q (w 0x6744b88bb517b2 0x90c1368d6e83bb 0x1c8438f81390866 0x337422e88b91a7a) (w 0x7c440b888301f2 0x1fa456b87e50f86 0x10c148864b03fe 0x153c04488bd060a)) (q (w 0x2644b2818509c6 0x90c5b889448487 0x2e6c4b681dd12a2 0x6744b88035041e) (w 0x67620e844c806b 0x77621a85a91681 0x2552107c3130e91 0x1a243a44035806a))) (q (q (w 0x9a61e2877a8487 0x25e435e861112d9 0x7841764293976a 0xde46c08db8859f) (w 0xef611a86a085bb 0x36a229c1a70399 0x15c08681050ab2 0xd44a080950126)) (q (w 0x37844ba4095972a 0x2294656876912b2 0x82c4a280550ff6 0xe940e8809505d2) (w 0xadc4a88c2b129a 0xc7c15582b3056a 0x16402b807917b2 0x25c049807700ea)))) (q (q (q (w 0x2ed44bc809912ca 0x2e5422b80351282 0x15e20e8c7480ab 0x115c35482931705) (w 0x2d2c4504093972a 0x90c41d8945012b 0xcac04980b30a12 0x254429687e70cde)) (q (w 0x256421a8457163a 0x148c4aa84e317be 0x25945ca80351282 0xa3c3cd40978132) (w 0x2e7c2d385ab008a 0x2204281845f1142 0x21b457a8ac903e2 0x25c16b81b719de))) (q (q (w 0x25444aa843509c6 0x2c744ac866f0a5a 0xcac5ef87e70a46 0x2644b28089117a) (w 0x24c22b80351282 0x90a022c055172a 0x2b0c01440558666 0x1d9402d86d70ed2)) (q (w 0x2ed44bc8b9508ae 0x2dfc4b6804500b2 0x1165ca8bb512f2 0x138c67781f508bd) (w 0x25b44a28a79173e 0x1a2441188811076 0x10d441b850316fe 0x19bc29685a912aa)))))) (q (q (q (q (q (w 0x2f7c3f3852312b2 0xd44a0809912ca 0x24c5da8979172a 0x255202cc04512ea) (w 0x14b42ac89590c3a 0xd44a0809912ca 0x19d4571405b972a 0x25444a2805f0386)) (q (w 0x25742d483310666 0x250404c896512b2 0x1646158093006a 0x16c03c807700ea) (w 0x1144ba896d172a 0x2e5401a8941195a 0x2e545da897916fe 0x1160ea80f0806b))) (q (q (w 0xb5a02cc36f0eb1 0x247202dc0d3064e 0x217c39c407586de 0x1e63408cca80ef) (w 0x22615983d505d9 0x24e02183050401 0xbb204bc5a91821 0x1da204cc30d0796)) (q (w 0x1e8c41f40f18716 0x2be440988b883eb 0x1cfc50f42938522 0x4447a43279496) (w 0x115e01a8b028717 0xc6c4d0873d1355 0x79c4d5448d863e 0x4c00888e08927)))) (q (q (q (w 0x2f7225ac035001e 0xf541ac82f502d6 0xa6e054829a8977 0x440078013110d) (w 0xbe43c944bf806a 0x169e3208d7089cf 0x1d8229ec1a70a79 0x9dc67c41b18362)) (q (w 0x18461598d768b57 0x31ea377c6491891 0x134c63b47618c8a 0x111e29b84468f37) (w 0x22422f4c5370bd1 0x106c49647c78612 0x1f6e2a88c728f9f 0xb202ec02300b9))) (q (q (w 0x19cc0ee402d8046 0x18ae17c862a83bb 0x176234bc6730d2d 0x1a22eac5d500ca) (w 0x365a2ecc0350286 0x15443e347dd8d6e 0x1f6e18387da8f8f 0x1d5a3f0c6ab1afd)) (q (w 0xd41c5480d90a6 0x2a3a13fc27f0717 0x1a7c633481b82e2 0x3c43d48618d52) (w 0x21ae01a80110026 0xf6c43cc70b0ef5 0x22760b9827e9123 0xbb245ec14f0759))))) (q (q (q (q (w 0x129c2ee41e583ca 0xea42c88589028e 0x23fe117835691eb 0x214c504859f1445) (w 0xd40078a6e90a7 0x10d42a18ac0923b 0x2a4096492d8ce6 0x1d606180749283)) (q (w 0x17724a2c6bd13ad 0x51c096494980c6 0x26624a6c5910b12 0x14bc5d749518386) (w 0x256624e848292ab 0x257623e847f0899 0x2d024b2c2170d25 0x330c58049698ce6))) (q (q (w 0xa924b6c4350a86 0x14c44344971848e 0x1266260849892eb 0xfaa4bcc1710161) (w 0x2502559c37b051e 0x1c3c3c0494182d6 0x2b0e00b80ea9583 0x8e2565c6890ccd)) (q (w 0x1202580c01908f6 0x2a581c4c9083a 0x300c3b2400b865e 0x29c45334b05806a) (w 0x2d1e01a85c30b8a 0x1a8c3248279046d 0x4c3f84b698d3e 0x2dc601a8011001e)))) (q (q (q (w 0x1a9434f827b046d 0x2dfe2de858e96ef 0x2aac18980a31211 0x1a25c1c2b7002a) (w 0x172e01a85c70b96 0x1c5a5cac1751895 0x206c3334b9b9852 0x206e01a82f10cd2)) (q (w 0x2ea601a80131a15 0x2eb601a88bf0d41 0x30ea5d7c5a91699 0x352a191c0cf0646) (w 0xeaa5dacd0d1be2 0xb5c539825502a6 0x3072539c0351b2a 0x9fc17a4bd1806a))) (q (q (w 0x181c5fc4bd98ef6 0x34225eec0350c0a 0xb625efc0350026 0xd4538876704ae) (w 0x307617d8d6a97f3 0x29ca61dc25503a1 0x146a539c31101a6 0x52c0a68d950e6e)) (q (w 0x16f40344c4981a6 0x1a8a2e0c0350b82 0xfc3354c4b8d8a 0xe2c00780130022) (w 0x5b41964c61806a 0x22da196c35d06ae 0xd445f48b7806a 0x231601a88c4917f))))))) (q (q (q (q (q (q (w 0x2a3a034c03500d1 0xd40234a8f806a 0x2a5e01a8a96808f 0xa422c0351089) (w 0xd44644003806a 0x233601a88cc9193 0x2fba467c035119d 0xd446a4bef806a)) (q (w 0x1b5601a86d491ab 0x237246cc03511b1 0xd400948dd806a 0x3e01a800e8027) (w 0x23a2008c0350021 0xd447648e9806a 0x23c601a88f091db 0x24d248ac0351229))) (q (q (w 0xd45fa4935806a 0xff601a83fc97eb 0x299a532c03514c9 0xd45374a67806a) (w 0x29c601a8a7094df 0x22541c0351505 0xd40304009806a 0x303e01a8c0e80c3)) (q (w 0x300a60bc035182d 0xd460c4c03806a 0x30661148356806b 0x4bc034816d0726) (w 0x31de1df82ec98e7 0x1c343c084cf0cd9 0x1cec5104c7b8e66 0x2e1c359878e9997)))) (q (q (q (w 0x337e21485208f1f 0x303c467839311b9 0x342623287a899f3 0x342e1ca839300d1) (w 0x34361c4838700d1 0x344e1ae816d025d 0x6d26b5c70f0ef5 0x95c3b34d7183d6)) (q (w 0x35de12687669ae7 0x426bfc2310021 0x1de414083dd0e1a 0xf6c0084d918efa) (w 0x365e0088d6b1b27 0x366e6c886010c06 0x1c046cec3db0ef5 0x13dc6cd889a9b3f))) (q (q (w 0x5d46064d9b89f2 0x133c5dc4da182e6 0x36446d0860b0e1a 0x226c27a87331b36) (w 0x1d626c8c4f909ee 0x375a6cdc3690d7a 0x36446654da3879e 0x199c65c86689997)) (q (w 0x1b3e3678a709973 0xb4a6c8c7690eca 0xa4469e4da5838e 0x36e6566811a9b67) (w 0x226a6dfc3db1581 0xad425a866d0896 0x352a6e0c735056e 0x24326e3cb9f1852))))) (q (q (q (q (w 0x25526e4cd531176 0x330e2ca84351986 0x1d946e5c5d114e1 0x1b3e46786cf0ece) (w 0x35e631f8d790c6d 0x311a6e8c5c90ed1 0x2bf41614c478726 0x11dc0344dd587d6)) (q (w 0x2cbc6ebc589024a 0x375c2c54ddf89ea 0xe641cb80689baf 0xa9c36282389bc7) (w 0x22bc1ac826f0572 0x12ac1298069028e 0xaec2dc812e915f 0xd6c1ab8c3302c6))) (q (q (w 0x5341988069049a 0x12ac45784070806 0x37be13882a6915f 0x1dea6f8c3d50f01) (w 0x37e60f6838b0e1a 0xf5404482ef01ce 0x1cf451083110556 0x1cf45104e018e76)) (q (w 0xaac4844e038e76 0xc4417881e7002a 0x381e06580e50556 0x1ce2102c2050e85) (w 0x7ac01e8e098c86 0xc4415582f11c0e 0x29342ca87f89c17 0x1cf45028741142e)))) (q (q (q (w 0x13ec50a8ded0ff3 0x19bc05980d31c16 0xc1c321870d0cca 0x112c4f183e51342) (w 0xf417783dd08ae 0xaac1788e0703d6 0x380c58a873d0622 0xbc41f281eb1212)) (q (w 0x2422705c3110556 0x383615583110032 0x3846386870f1239 0x384433681e71c19) (w 0x190c7018e0b01ce 0x38561ed82ec9c1b 0x6e40d14e1783da 0x1e0c536846d0432))) (q (q (w 0x61c3e887d3105a 0x188c08b8119090a 0x15bc68b856d0c3e 0x2afc56487af10b2) (w 0x28542ca8507106a 0x18043028a17149a 0x256c46f87410bbe 0x1cf450284af123e)) (q (w 0x28520c3c3e10f02 0x1e0430086050ff2 0x26840c389e3060e 0x19bc0ea82eb03ce) (w 0x316c33680b301a6 0x1034321844b1c1a 0x1cf470089cf01da 0x380c70b8a6f1c22)))))) (q (q (q (q (q (w 0x39c70382ab0622 0x332c39c41879c16 0x133c3bc41a3940a 0x7ac322866d0373) (w 0x385c537818700fe 0x381c70580e71c22 0x61e15583111c06 0x113210cce110ef1)) (q (w 0xf2c3c044858986 0x1f4e12782a68fa3 0x5dc16d84011b7a 0x2f3c3ad862306c2) (w 0x1d0c4478897159a 0x14e450b8a150b32 0xc2c48e86010c0a 0x20a44d08e17143e))) (q (q (w 0x1d041e58b5d061a 0x28c39e89870556 0x8642ef818701d6 0x147c53a8bf08803) (w 0x285450286050b1e 0x1f1c2c985990b52 0x38443bd47f98bbe 0x1d94426851e94df)) (q (w 0x164c2ca8a1f140a 0x285c50a87c70ff2 0xf6c48e86010c0a 0xaac20089e314de) (w 0x28c00b873d130e 0x61c07580ab0152 0x27d210cc2190bbe 0x86639e82190cee)))) (q (q (q (w 0x732200cacd1871 0x234406c87f980c6 0x1914321803a96bb 0x84412782a898b7) (w 0x12cc22f42a98426 0x36e440944b388b6 0x36ca6dcc369195e 0x8162a8867f040a)) (q (w 0x38a700c3990329 0x1a0c4fa40e3813a 0x189c12084da8d07 0x2b5c5e7879703f2) (w 0x225444b88990b36 0x8646fc82f48483 0x19bc6304df98556 0x285456a86050e86))) (q (q (w 0x273c6578db9102a 0x4444d4ad58612 0x1f6a657c013001e 0x32bc3028a150b2a) (w 0x2b5450f86cf140a 0x286c37c87790bbe 0xc2458389a1040a 0x261c4f18539142e)) (q (w 0x2c540c3873d0e82 0xf6c1ea83af0432 0xa4461642199bf2 0x86456f8cae8613) (w 0x86639e8df907b6 0x1f6e155830f184d 0x2b5610c83dd0f01 0x273c439896506ad))))) (q (q (q (q (w 0x1c641b083691102 0x19fc3568291185a 0x1b7437c8c8d1436 0xd8407749658e7a) (w 0x2b3456c875b139e 0x6142cc862310b2 0x181c29c8a17142a 0x2b542ef816f0c06)) (q (w 0x261c155874112ca 0xf743ed89a1030e 0x2dda4b2c73d0432 0x37bc2044ad588fe) (w 0x2b7c37c877e95bf 0x5941768405072e 0x278c3ef830d02e6 0x1cf43ed82ab12ca))) (q (q (w 0x21024b2c21907ba 0xf743ef8adf82e6 0xf740b9877c9bdf 0x1d0c1d882409bf3) (w 0x19fc14882050f8e 0x286a102c1850616 0x28544e78205159e 0x181c5738539142e)) (q (w 0x1df42ef816f0c06 0x278c6fc82f503aa 0x26844b28a1f1bde 0x261c46f891f0fb6) (w 0x61c155873d0e82 0x61e10c83dd02aa 0x1cbc39382530549 0x1bec37e891c840b)))) (q (q (q (w 0x1c1c382891c8433 0xf1c48e82f08483 0xf2422b82ab061a 0x3c009884a8f8f) (w 0x10a4230842692cb 0x1cf40c38a2095cf 0xefc1ac41878e76 0x37e613f86689bdf)) (q (w 0xfb2540ca810e85 0x2b7c7084e0786f2 0x380c1e5829d0ef6 0x1be46824adf83ce) (w 0x382e07382f29a0b 0x29bc1794e0d87ba 0x1c340094e1983ce 0x383470c83db1b82))) (q (q (w 0xb1406189870636 0x19f43a1888f15f2 0x273c1b18d051436 0xadc15a82b31136) (w 0x15240f38e030e6a 0x370639e8adf13c6 0x193422c871507d5 0x10d457a88270f2e)) (q (w 0x1d0c44788951132 0x199c50d84430cde 0x152439e8d050cda 0x164c3b28a1e88b3) (w 0x2d5c2818b870d52 0x223c57a8abf159a 0x286433b84350e86 0xd8c38684590c82)))))))) (q (q (q (q (q (q (q (w 0xf541ed89cf195e 0x15240f38e03075e 0x116639e8adf13c6 0x19ac22684cf0f01) (w 0x2c3c4e747158d0e 0x2be4162836106c6 0x286c33e8743111e 0x5c054871516af)) (q (w 0x12344c380eb0186 0x116417a82ed1c22 0x15240f381ef1c06 0x27d46e08adf13c6) (w 0x34145ab44598e7a 0x3a44c38c5b0186 0xf7417a816b01ce 0x2b7c4f18dc108b2))) (q (q (w 0x380c39e89f50a92 0x3a417a445983ce 0x367465740e987ba 0xa747068a6e8e2b) (w 0x79c4f189870796 0x116417b82fd0606 0x1cf44dc8e030e7a 0x1cf44dc429d830e)) (q (w 0x191439c4459830e 0x1cf45028ccb15bf 0x1cf40d14b57853a 0x29bc17a41a3853a) (w 0x82a074ce0301d2 0x2c417180e5008e 0x6dc05981110506 0xb0c162834107d6)))) (q (q (q (w 0x226457c87c50f2e 0xebc17e8ccb111e 0x3a41ea89cf06c6 0x68c5ab86431136) (w 0x79c07989e3140a 0x1164701829d0e7a 0xc6c07283e481d3 0x19dc3a18553130e)) (q (w 0x190c44d80e913ea 0x3cc4f182fd0346 0x380c22c81e716ae 0xf6c6b540e98e7a) (w 0x68e18d8e0c81e7 0x21cc5bc8ae70d21 0xc0c5b5888f15ea 0x1aac65781a3130e))) (q (q (w 0x286436e870d0e1e 0x2814665827d0cda 0xadc44d89f50cfa 0x1cd46828a1b056a) (w 0x116439e81e701d2 0x1ea217ece03053a 0x1f7438b821d0962 0x1abc3558a9b18d2)) (q (w 0x256c46f86dd191a 0x154e33e873d123e 0x157c66a85930a31 0x1e042ef8603142e) (w 0x2d2c5e78b6f0aa6 0x225c57a8af910e6 0xc0c5b5888f112a 0x5541ee81a3130e))))) (q (q (q (q (w 0x273c5028ccb0e82 0x286c4fa867d0566 0x10540f387351a0a 0x1cf415b889b05fa) (w 0xad4701829d08b2 0x3ec28c41a381d2 0x2a5c6ce429d8a3e 0xbf422581a3195e)) (q (w 0x3a415b82b51136 0x4a074ce030e7a 0x1dea0d1c3db07ba 0x44458742fd8e02) (w 0x1643d683408607 0x2a04645445986de 0x290c6328a348aa7 0x339a33bc9ad1326))) (q (q (w 0x5644408d17037e 0x21944378af50f5e 0x273c33f8d530d56 0x2e541258238837f) (w 0x19f60b782b306be 0x285450b8c0d037e 0x177c303860302e6 0x26e448f895b11be)) (q (w 0x1b7407489a1030e 0xf740aa8703191a 0x1cf4387870d195e 0x1aac6be41bf9c06) (w 0x1ab46fb46af9aa6 0xf740df877c912b 0x380c386870f195e 0x1e020dfc73d1436)))) (q (q (q (w 0x1c5244bc3dd0c06 0x380c44b87790c02 0x380a38ac1bf0e7a 0x32ba44bc1bf1b3a) (w 0x28541598b950c0a 0x1d6461c89cf06c2 0x36044dc489980b2 0x268450d867f030e)) (q (w 0x1e9a44dc73d01d2 0x1e2c673846304d6 0x273c3d887b5022e 0x44404f8b0f018e) (w 0x23742b6856f0476 0x34d428d8a150b26 0x380c48f895b11be 0x151444d8883109e))) (q (q (w 0x2cc3f58a170aa2 0xb0c1b082c70272 0x19fc327886f02b2 0x332c0e183011436) (w 0x14b438a8741149a 0x61c4dc80e91342 0x225c44c41118e7a 0x285c70181871372)) (q (w 0x226c452873d0e2a 0x9ae57a8bc28273 0x287c0888743111e 0x61c4dc83010272) (w 0x3a44d08a1b0cfe 0x1dea088c5df0e7a 0x6fc701813987ba 0xbb4072833488c7)))))) (q (q (q (q (q (w 0x8c403e82b705ea 0x11fc0f683db1776 0x132c231860b195e 0x286432086a10d3e) (w 0x1d0408886a90d56 0x286c0748e03030e 0x44638a81bf0e7a 0xd8c14881c31ba9)) (q (w 0xebc1e589cf13c6 0x6fc08887811be2 0x61c4dc83011436 0x1cf470180e91342) (w 0x6fe70182850223 0x1804341854d0aa5 0xf6c1ee89cf195e 0x6fc3bd830107aa))) (q (q (w 0x2d8c4f180e91342 0x26e470181110df2 0x1832074c73d030e 0x45465441118c8a) (w 0x6fe32086a0830f 0x8c6039880f0775 0x163a19ac7030f01 0xeee27a8b5117e2)) (q (w 0x1d9a231c2ad1bd5 0x25922a2c3a10da2 0x13ec5e345518022 0x5c40b5835e8aa7) (w 0x1a423b88e88c1b 0x4f411f85b28cff 0x1c5c3ac875709be 0x1cec5ef413d8e32)))) (q (q (q (w 0x65c36f85a6847f 0x137e1ca8068832f 0x16242d9c4f50879 0x1c5607489c28d07) (w 0x2b7239dc0e9148d 0x13d439c473d8c0a 0x1ec62d48a768e87 0x285c5028a1b1432)) (q (w 0x28142a38986901f 0x14d44c54547942e 0x14ec504488f8a5e 0x151e2a3888f130a) (w 0x223e32282b91ae1 0x191444781a50cd9 0x225e39f8a1a911f 0x10f244cc73f1489))) (q (q (w 0x134c447489b8032 0xd4c27a8589099e 0x28ca474c89b16a2 0x223a4b2ca1d0bd6) (w 0xd4c47484c9099a 0x28ca447c89b16a2 0x290451d8a0f0f62 0x286c2f58a308f63)) (q (w 0xca46d248e9948a 0x29de0748a4894df 0xb4a341c6050d05 0x2a5e6f18a81861a) (w 0x10ec032812d16a1 0x223c44d8019002a 0x14dc519488f8106 0x15362a689ff143a))))) (q (q (q (q (w 0x364a573c1430259 0x5b42c64b5787ba 0x9e43504b6b82ea 0x1aac5214b6f8502) (w 0xf640084b79947a 0x8bc0da4bc787ae 0x32363248b6e98cb 0x2de2593c54f164d)) (q (w 0x4b41dd4b7998ce 0x6400a843b00ca 0x323664680811136 0x32a60ba816d165d) (w 0x226c6548c8d0021 0xae456f488f911e 0x223c44d84f5191b 0x19403383aa911f))) (q (q (w 0x110400b89189137 0x31b45254ccb887a 0x34d6633875899cf 0x35c627d84fd00f9) (w 0x291a6bec0811995 0x106c33647b18f62 0x369639f8a1c9b27 0x2b9a6becd7d0b1d)) (q (w 0x36945244ae7814a 0x77451b4da581d2 0x284c5018a4b148a 0x203e39f880e9b83) (w 0x10fa6f5c30d1211 0x2466009800f1232 0x380e27d84fd00fd 0xea42c784fb0879)))) (q (q (q (w 0x332e1d48b6b1996 0x2f7a414c2ab1051 0x8fa70cc00f01d2 0x285a11fc551001e) (w 0x106c39c4e1b8a86 0x3876159843d09f6 0x332a70fc00f0035 0x34ec2c44ccb9c3a)) (q (w 0x38866658e1d89ea 0x10ea315c3790c55 0x4c007812d00ca 0x5b4710860507b6) (w 0x1132710cccb0776 0x2fc42c44e23882a 0x389666584f5010a 0x3692713cae70775))) (q (q (w 0x183a714c6851c42 0x389c28d4e2b810a 0x38ac6d285551c4f 0x32a427a83df1c4a) (w 0x3372712ce211996 0x339c271853715ee 0x280c4ca8a45135e 0x2c9a57bca21146e)) (q (w 0x10c633864d09c6 0x287c50d8a17130e 0x2bdc39f89f51342 0x2c9e4a889b095ef) (w 0x389e65484f51c4d 0x2bda715c2ab05ad 0x3694716c5590d12 0x389e214866f1c4e))))))) (q (q (q (q (q (q (w 0x389c46185fb047d 0x38a465483c71c3a 0x1d946658e211c4a 0x2fc420b807e847f) (w 0x1ce420d87549c43 0x1cfc6574e2589ea 0x17ec714c5511c4f 0x32a41e883d51c4a)) (q (w 0x4ac710858906a2 0x13d411f888f0776 0x3a43d8423f9996 0x332e1b183408f63) (w 0x389651f86ad1489 0x288233bc6771401 0x2762717ca030a62 0x33f44e34e318682))) (q (q (w 0x38ce7178a1299fb 0x135271ac7110969 0x389402c4e3789e6 0x38e64ee8a4b138e) (w 0x132c481c4fd1205 0x38842c44e3b801e 0x89c5b44e2194f6 0x19c5bb42278502)) (q (w 0x4c2c7843f0e66 0x2da248cc3a91232 0x134c5e98e3d80ce 0x246470185890f36) (w 0x24661d48b6b044e 0x2f4e11f864116dd 0x317e62f8e3d0875 0x1940318b6116ed)))) (q (q (q (w 0x38f669d858f025a 0x38f271fce271095 0x8fc48c8ca909ea 0x134c62f4e3d911e) (w 0x387471e8017001e 0x223c11f89191952 0xd4c352491997a6 0x2f4e2c4858d0e66)) (q (w 0x317e1408a5300f9 0x1a8c39983530b1d 0x4c21e4ca98d3e 0x2f4c62f8ca909a6) (w 0x223c1d48b6b1206 0x1a92447c919047e 0x34ec2c783530c82 0x223c48c823f09ea))) (q (q (w 0x223e5e882d8847f 0x24660a3816d0259 0x2f4e11f84a70881 0x317e5238b411481) (w 0x1642654c2810ef1 0x38f6041816d17e2 0x3c48cc9190b21 0x32a456e8e3d17e2)) (q (w 0x32a65e984f5047e 0x10ea71ec0e917b9 0x181471184571b26 0x129c65481750eee) (w 0x5c48c4777847e 0x2f4c27a8d3b0876 0x317a654c23f094e 0x378c16d4c5f81d2))))) (q (q (q (q (w 0x39066f182d49b27 0x134c5b082e70e71 0x1ddc65481750c1e 0x348c5e984f50b6a) (w 0x26ca3bbc23f094e 0xcfa5e9c36f06d2 0x37aa721cbd50f5a 0x129c21d4deb8556)) (q (w 0x134c0094e45847e 0x15e41138e4514a6 0x8fc3bb8ca902ea 0x8fe1888e2a844f) (w 0x29044e1889513d9 0xaac54b45799356 0x5440a982d88eef 0x16ee2dd8068912b))) (q (q (w 0x13ec00b847f1231 0x294e5e98e429233 0x24643cd81750025 0xab44474a978032) (w 0x32a611686a4911f 0x33ce1e882b319e5 0x2e02721c32505a9 0x3914723c4fb0836)) (q (w 0x39165678227844e 0x4b2724c5b515d1 0x16fc5744e4b801e 0x393e0e189c49c9b) (w 0x34ec21d84a70b11 0x339c52a8b4c9ca3 0x3692673ca3f1496 0x196417a4e459c8a)))) (q (q (q (w 0x5bc5734e538e72 0x395639f8a1895cf 0x395e2c48ae70b1d 0x1ec272cc36f0685) (w 0x164c62f47b1949a 0x2fc62668bf0949b 0x38741dd8ae70a35 0x317e0e582d295cf)) (q (w 0x1944a080ad1ca5 0x38741dd816f0876 0x10a43378a4d087a 0x1622526ce45044e) (w 0x34425f8c78117e2 0x303403d4e1d8e1e 0x396e2c68941025a 0x396c3d885fd1b49))) (q (q (w 0xea403284fd09ea 0x293427a8ae9087e 0xea672282270852 0x89c526c0291b49) (w 0x1af402c43a98752 0x275c5ea89c095d3 0x1a7c13d86a49c8b 0x393672687649cb7)) (q (w 0x28c01d43a98752 0x12d43b088e09cbb 0x285c2d48a049cbf 0x329665289629cc3) (w 0x31f639b8c7d1ae1 0x2722627c145189d 0x99c1114e6386f2 0xbca133c3430682)))))) (q (q (q (q (q (w 0xc3c1694e6584fe 0xa5c12d4e678556 0x37fe23e8dfe852f 0x18ea734c1410159) (w 0x39ae2ff858d02c6 0x352a736c16b0b19 0x277452589f11c4a 0x25964b28a489c4b)) (q (w 0x2732736c1731cd9 0x39be4ed89d30b52 0xbca054c0a90075 0x328a738c38b123a) (w 0x2b644f54e738aae 0x1d5c60586ad13ae 0x39c48e4c0b8eb6 0x2f4c73189b09ceb))) (q (q (w 0x26c45a289c89cc7 0x2b273bc75b17a6 0x2b639b858f1a2a 0xb64169832b01b1) (w 0x290c2d48a309cf3 0x39f67308a1e9cf7 0x32fc4fa8e1b1409 0x386e2978ba2997f)) (q (w 0x38ac39c81a91211 0x19320d4c2ab0626 0xfcc39c4e7f94aa 0x19425384f5015a) (w 0x89c69d843b087a 0x3a062ad8afa87e7 0xbb2741c31f1af1 0x34ec72b4e8583da)))) (q (q (q (w 0x13d472485551ab2 0x146a724c3a9087a 0x318a743c4f51cae 0x39b40754c63810a) (w 0x16ac3508af69d13 0x19bc17686590cba 0x2b403382270852 0x1d1469d8065094e)) (q (w 0x10ec2538e870ab2 0x392434286891a76 0x39341f983a9087a 0xfce63280108753) (w 0x1632632cd710471 0xd7a724c1290bfe 0x16a45054e4d8b06 0x13d41568ade9d0f))) (q (q (w 0x3a2c01d8e529d17 0xab41138d3b1206 0x394e1d4843d09ea 0x17045e88c37111d) (w 0x10f472984a70a2e 0x30de1d48227055a 0x269a729c23506bd 0x1e7651c89e90f3a)) (q (w 0x2832620c3791881 0x1b7c5254e7b9cf6 0x1ec71a4e8b9486 0x26b2746c07d00fe) (w 0xae47464e4f9c9e 0x3a4611481b49d1f 0x19141f981e90021 0x397a74ac2b91d27))))) (q (q (q (q (w 0x371432280110e1e 0x2fc65f886051c46 0x3a5e26784d30cd9 0x3a5c7498209185d) (w 0x39440f186450572 0x4ac5f8825f0d1a 0x89c21e83bb0252 0x1f2104c5b30752)) (q (w 0x1be47118e3d0ec2 0x369469d89030d06 0x16cc1d482091ca2 0x97e15d87388413) (w 0xea432085b31b8a 0x4a41af46838412 0xae411a801117e3 0x824449802b0d06))) (q (q (w 0x1a2104c3a9044e 0x16242c5849b024a 0x1a0e15c8e528937 0x30d26e2c34d0d49) (w 0xd5439c4c358572 0x34ec2c786410d4a 0x4f21aac3a90b66 0x1404453888100f2)) (q (w 0x29e457a881f100a 0x1ab43268689087a 0x21ec00d884b0dbe 0x158c41787d50fae) (w 0x307c48184290cde 0x6cc74b8010827b 0xae40d68357045e 0x307c68a8685027a)))) (q (q (q (w 0x146c3a28404827b 0x221c65080d71866 0x16a4453888d14c2 0x1ab43268b4114f2) (w 0x21ec42a86850036 0x35e337882f103a 0x35c15c88ff0021 0x49409e8dcf0c0a)) (q (w 0x307c481858f1a2a 0xae460c40d78852 0x1db406b8e210936 0x16cc1d48c37044e) (w 0x39fa06bc3550412 0x1a1400d8d350d5a 0x10a4337882f10f6 0x82456f8c1f1206))) (q (q (w 0x307c2c7834b06c2 0xea406b85b306aa 0x2a1c56f413d8eca 0xd5406b813d1c42) (w 0x4a06bc5b30752 0x13ec68a8dff1cb6 0x1314269872c827b 0xe1c11282968413)) (q (w 0xd565e88356852f 0xe1e4db81c3133d 0x126e13b827b0cd9 0x1aac2d9c6df0d2d) (w 0x181470e801291ff 0x106c68a84151b4a 0x162406b841709f6 0x306606b841709f6))))))))) (q (q (q (q (q (q (q (q (w 0x14d629885351305 0x14d44fa854b130d 0x307e3428c188a6b 0xc9c6e08cbf101d) (w 0x3a1c517480f8852 0x28442d98a349867 0x4a2d9ca3d1402 0x391c06b4c379ad6)) (q (w 0x17ec2ff80129c43 0x19bc7168ae69c8f 0x134c3884e2d8852 0x391c27d8e2c9ca7) (w 0x2b9a407ce47101e 0x13ec71684fb0aaa 0x2de42d98a4295cf 0x203c5738d7c8b67))) (q (q (w 0x106c09e8c1909f6 0x388460f80d7082e 0x18143038c36901f 0x35c113880f15cf) (w 0x1ce41a58724901f 0x1c963b6858f1a2a 0x3a2260cc5591945 0x203c2c44c1f863e)) (q (w 0x13ec20b841b0e4a 0x1d5206bc0d7002e 0xd7a20bc07d1c7a 0x105a392c2b90452) (w 0x16d43928d850576 0x129c21f857b0b82 0x105e06b82270752 0x296221fcd811149)))) (q (q (q (w 0x38745ee480f82fa 0x105420d80e91b4a 0x105e3428415882e 0x1c946c282bb0ea9) (w 0x16d422043a98752 0xea2392c0d7094e 0xea606b857b044e 0x286c50f896913e9)) (q (w 0x24844ee4c378e7e 0x291452589c7135e 0xbdc57f8c37986e 0x10a4535822d0e96) (w 0x1a2428984170b26 0x35c2e083a9082a 0x42c57b4ca38e4a 0x394c33682e905be))) (q (q (w 0x1a2439c80491946 0x145c2e083a90836 0x15dc214866f0a26 0x129c6918417082a) (w 0x11043928c6301ae 0x1102085c0d7094e 0x35c253810b0b7e 0x129c573843a8217)) (q (w 0x42e085822701ae 0x282c4f086af136d 0x34341ad42df933e 0xab4124835485d3) (w 0x138c4f94355911e 0x15f46c243a99412 0x17ac50244158e6e 0xde44e144179412))))) (q (q (q (q (w 0x4a42c8457793da 0x3692392c4fb0026 0x223e08582270efa 0x110427a8b611701) (w 0x30da573c0d7094e 0x10a43a582f70352 0x144c2df86850b26 0x110427a8ae70a2e)) (q (w 0x223c34480d7094e 0x35e08582270efa 0x2522085c2550759 0x11e4009422780ce) (w 0x144e6c285c0894f 0xd7a28bc5b70b75 0x13f403d45bb8e6e 0x3c5ef488f89f6))) (q (q (w 0x54c24e85dc9293 0xd642c885c10a2e 0x2b9e0958a7b1b0a 0x2bde2c984610b11) (w 0x1624092847300d1 0x147a5efc4fb0b16 0xaec6724c378b82 0xf4c1e880109947)) (q (w 0x348e1c9884499cb 0xd461a884790b21 0x2cba6bec6051509 0x17045a84b2f8b82) (w 0x37be1598dee9c43 0xbd417683171d11 0x35462718d509c5b 0x30da71ec36f067d)))) (q (q (q (w 0x34da61bc4f501aa 0xea69bcb2f0b82 0xda41844e8781ca 0x28bc66287168613) (w 0x1f1c1774cc59472 0x2d3457b8a949d27 0x2eaa74cc873159a 0x5040c94e9b8386)) (q (w 0x2b345a9414182c6 0x1cdc74c4b5395ea 0x9242294e9d96a6 0x114e1458d488493) (w 0x375a6a4c4770959 0x16dc2564e9f908a 0x3a8e11680689d43 0x2392752c4950c99))) (q (q (w 0x49475148e58c8e 0x1db2751c35906ae 0x311c26f4ea794e2 0x3c5d444df9d46) (w 0x23404783ee9753 0x377e2e08dde988f 0x23b2754c2bb15cd 0x3a476c6490572)) (q (w 0x25e615d8ae712f2 0x2b9e44685a910a9 0x3aae323847f1181 0x2b5600c864715a9) (w 0x39be3ab80591cdd 0x3ab63ee8a5506fd 0x18a2167c2b5059d 0x27e2757c091011a)))))) (q (q (q (q (q (w 0x7a758c9f50bd6 0x1462759c957086a 0x5406c4eb589ea 0x35d60098d749d6f) (w 0xd5a1ddc3bb1bb9 0x2abc2c64eb9844a 0x9e41ac4aaf8b12 0x33860ba8ce09d77)) (q (w 0x3a4275ec2b906b9 0x52c16a4e918572 0x2d1c5824ebf8292 0x3b06095807e968f) (w 0x1da2761c22d1945 0x22fc2e28ec5916e 0x127c72b8ddc9d8f 0x1d941c88a710952))) (q (q (w 0x3b262df84f50ed2 0x239202ec0bd00b9 0x18c61b48e589f6 0x191c23f813c986f) (w 0x2f4e5e98758827b 0x2e62765c3dd10d5 0x28f25ccce4b0026 0x15ec2894c339866)) (q (w 0x15ee1558a728a27 0x3aa2539c49d0b21 0x12ac5574ea989fa 0xf3c4354ecd80ca) (w 0xc847204ecf879a 0x3c0088daa9c83 0x231412583aa9b57 0x3b4623e89108757)))) (q (q (q (w 0x3b2e3be82811d95 0x1fa769c47d1181 0x3b5626884cd084e 0x3b5e4f583631381) (w 0x3a920e5c1cb1ccd 0x11dc34f44918922 0x1642752cea71ccf 0x20c00b8479025a)) (q (w 0x3b661ed878088f3 0x3b6e51781851319 0x3b761e683cf1291 0x17276fc87110fd) (w 0x1cfc4d0405d818a 0x3b8e0d2803c9dc3 0xb4c05981b700a1 0x2dea028c43505aa))) (q (q (w 0x156c6554b7b957e 0x3b9e0598e2a9dcb 0x24745554ee9836e 0x280a775c3dd04fe) (w 0x39744844eed886a 0x16d42aa85189cbb 0x20f44c745b589ea 0x1b6a777ca1b141a)) (q (w 0x35ec3274ef18956 0x3bd65b58aae9de7 0x3b326a4cd491d4d 0x29c424f84a51cd6) (w 0x3b362dc8bb10eca 0x271c5018bff135d 0x12947358aae9def 0x16e455880031512))))) (q (q (q (q (w 0x130431d4e6b9762 0x5140a58bf70b1a 0x3be635589be8983 0x278c4d086af1431) (w 0xbe47774efb9372 0x275c4e089eb1dae 0x33d44c34eef9352 0x273c5028a1713c6)) (q (w 0x12ac251873099eb 0x3bfe199874c9dfb 0x3c06052814301b1 0x13ec5798ee311a1) (w 0x1a2468c2ab09fa 0x17b452c4af384aa 0x102c12b86349dc7 0x8540d28c3b03a2))) (q (q (w 0x352a31ac2a30426 0x156c3a84c3b9cfe 0xcce19987489e07 0x396e72d853d0d49) (w 0x3bfa782c55b0f21 0x33d44dc4eff8ab6 0x1cc462884ec99eb 0x1a5e355869698a3)) (q (w 0x39ac60a84c10749 0x3b345d8876504b2 0x1a5c4ef44c18b72 0x1b5a735c9e713d2) (w 0x3c042c54f07893e 0x33d61da8cf49e13 0x2e62785c09f04cd 0xf745b84b9987ba)))) (q (q (q (w 0x17b40be86229e1b 0x23404783f08bdb 0xd612c80349e1f 0x11aa0b1c1631cd1) (w 0x214580446b890e 0x20a618688289603 0x3ad263ec73318f9 0xaac1014e698b7e)) (q (w 0x2dfe27a8b7e8407 0x29ba5dcc6451771 0x24642a94a6f855e 0x38ee71d8a7a9233) (w 0x324aac59512a9 0xae41f94eb58a96 0x2a5e3238a9687e7 0x3baa1aac06706a9))) (q (q (w 0x4c6d54eeb8502 0x360e1568d829b57 0x2fe2191c0630645 0x1d8c4574bf980ce) (w 0x19f6040867c8ec7 0xff2457c7351d1d 0x31cc09843fd8aaa 0x31ce18c8e828263)) (q (w 0x39fa4bcc12b12f1 0x127c5814e839166 0x12d413c86a716de 0x1dec0ba84570cda) (w 0x1de42fe86410c02 0xe3c1014e8f8e06 0xc8e1cc83228407 0x19f21c7c763187d))))))) (q (q (q (q (q (q (w 0xaec457467d82ea 0x192e2a7864a8ec7 0x31ca098c0150261 0xaf452948af8e8a) (w 0x30fe2978cc294a7 0xcca639c3b31995 0x94439643338d16 0x330e57e8c8a8e5b)) (q (w 0x207a788c0111119 0x3c4e00780130022 0x3c4600780131e21 0x21e278ac3cb1ce1) (w 0x30243944879879a 0x18e44ca4c098e5e 0x18d40054f1793e2 0xadc0754635865e))) (q (q (w 0x3c6e05989089e33 0x2c26b2c6471ac9 0xaec5ca8d85117a 0x3c761138ef0972b) (w 0x1d9a78fc47f0e49 0x1c62691c7651a46 0xacc5a442898512 0x29b440786269e43)) (q (w 0x6060c08622901f 0x2d2c02f86170e39 0xfc44098817159a 0xf643be405f86f2) (w 0xacc17646178c0e 0x3c966c282389e47 0xe2c48e82b3167d 0x15fe2bf835a967f)))) (q (q (q (w 0x21e6908d65010d 0x1e72167c3d5059d 0x15723cec9e91db6 0x2a443ad4d658662) (w 0x100c0a581949523 0x15fe2bf8ca88297 0xee01d803d05e1 0xeb2763cec71a45)) (q (w 0x95c0e94edb84b2 0x3ca612a81d29e4f 0x27aa77ccef91381 0x12b46854e6b9cd6) (w 0xf440f24f2b8eda 0x192c4d341e58566 0x28bc51c89fb131a 0xb7e16f8a0c9e5b))) (q (q (w 0x162426a85c309e5 0x290c35789ac89ab 0x13ce51e89c513de 0x25662c889590b15) (w 0xaa2797cbcf0ffd 0x115c56d4f318716 0x2d545174f339556 0x18e279aca3113f2)) (q (w 0x279c4c589bd06c6 0x346231cc9d31412 0x1acc6194d198572 0x2322619c75b0eb2) (w 0x3cde6918c0f0b8a 0x1cc439382750549 0x3aee75d835c9e73 0x1d221c7c38f01e1))))) (q (q (q (q (w 0x1ea279dc32f0d16 0x23ae475892b12ce 0x3912495c0c30591 0x156c0c949299252) (w 0x2a2431d86371c92 0x3c41ca8d0b094a 0x64e2dc8bb11a46 0xe5604080831e3d)) (q (w 0x4a4754868300f5 0x145c6eb4967872a 0x6442ad81089763 0x11c10a41098662) (w 0x3c8422b82ee8323 0x39c2722c2b3063a 0x18bc2048f2304e2 0x392655b83bf0632))) (q (q (w 0x8bc1128bdf00f9 0x16ec2c5422594f6 0x2a4c50f45bb844a 0x2a4e50c89e31372) (w 0x30aa5efc51717bd 0x2ea47898f111d6a 0x92473c4f1f965a 0x3bc1ab81250256)) (q (w 0x3bfc0234f3d855a 0x3c7a31ac68b0c6a 0x1d2279fc5fb0bfe 0xa8428b863b07fe) (w 0xd34632858e87ff 0x145c31d4c65845e 0x17ec39782a107f2 0xaec58f42a189d6)))) (q (q (q (w 0x145c2418c6487f3 0x31962ff8966963f 0x375e03385b71bad 0x3bfa0f2c31d03c9) (w 0x24747224eff8d16 0xf5c59f41e583ca 0xcac5514e4587b2 0x113401e86689547)) (q (w 0x199c26886689e83 0x211420a8b809e87 0x133426486649e8b 0x113454c8f409e8f) (w 0x9fc3324f418d12 0x39ac4f04f498cd2 0x223447f881e9e97 0x169c425801b10aa))) (q (q (w 0x30ba7a6c6450c86 0x1b343b64c2f863a 0x2a1e39c8e9f150e 0x11dc3b68dc50b19) (w 0x2a1c39b84df0d96 0x22fc116857e89bf 0x170c68588450b8a 0x1c4418f8dfa8aff)) (q (w 0x7ac5dc8c0d05da 0x397c0d58bf0950f 0x31e47934dc58cda 0x89463e85871e56) (w 0x3a346e287110b76 0x1cdc27d844d087a 0x29ec61784f11702 0x2fc463044df89be)))))) (q (q (q (q (q (w 0x7a633381e90356 0x282a5f8ccfb146d 0x3d1426f4cfb8dbe 0x37ee53d8f4c89bf) (w 0x37ec2e18bbd1e99 0x137e26f8e9f8c82 0x35d4435861d0035 0x1c1c0088f111e26)) (q (w 0x187665f844d1cbe 0x426fccdf91cbd 0x1872793c8ed0e0e 0x3cae75489670aa6) (w 0x161c1ab84ad15e5 0x16ec1128c7d024a 0x10f439c8dc50e22 0x2e02112c7631d1a))) (q (q (w 0x3aa411285bb89f6 0x13c426f8f2b0da6 0x107427d8588844b 0x1872112c225089a) (w 0x3aa44b3802b0026 0x15f4545871095e7 0x1d8c74687391b8a 0x16ec2264a8b8b76)) (q (w 0x3c747548af31516 0x37e22ddc4df044a 0xac0098011007e 0x16ea545cea912ce) (w 0x137e26f8ea91e9a 0x1c142a988ed00fd 0x133460f4af394f6 0x7ac5dc8c0d05da)))) (q (q (q (w 0x26bc75a8994983f 0x31f65098a03138e 0x2bcc3b18c1f00fd 0x359a6fcc4df14f6) (w 0x3d0a1a6c393069a 0xd343b44f2b83d6 0xd3679586890cbe 0xe44537ca6f1e79)) (q (w 0x37e4264858d069a 0x2bcc53d876300fe 0x129c2c4434d89be 0x37e6042808309f6) (w 0x3a4279eccef13f5 0xd5c0858e9183d6 0x163409280690452 0x307c24284c9095a))) (q (q (w 0x10f453d807f0ec6 0x137c57986d31bf2 0x12b45e88a6e8217 0x42c60f84850992) (w 0x1fc21e834d0da6 0x29ec5798df90ec6 0x15fc78e410b89be 0x129c26a434d9126)) (q (w 0xaec3b18ed50896 0x110420a87390572 0x21404185c3108a 0x1e3c66244d5869a) (w 0x85c0d5866d0dba 0x22cc1ac835f06c2 0x1fc39c8a990afa 0x23d4213457f8ec6))))) (q (q (q (q (w 0x20c2bf84fb094e 0x229c5a58ea9010a 0x16cc5bc85930eae 0x129e26a834d1b82) (w 0xd7c62b81ab1739 0x1d8c56f857d06b2 0x3aa4253844b007e 0x137c085834d09aa)) (q (w 0x29ec6c288448217 0x191403f812b1d52 0x137c08587350c86 0x129e27d861c8217) (w 0x135626684c91771 0x12b426384c30cc9 0x137e7a181ad1a1a 0x326a2bfc73f13e9))) (q (q (w 0x30cc741857f086a 0x29be2d98b7906c2 0x12b426384c30cd9 0x6b41ab822900d2) (w 0x10f426f868914de 0x3c436987631b82 0x3a3426a858d024a 0x37ec1128af31bf2)) (q (w 0xe3a078c10b14f6 0xab439c422595a2 0x131e2258a5c871f 0x3d347018e8d11ea) (w 0x1d8e5378dc089bf 0x23d611281ad03c6 0x1d8c1ac857d0e71 0xae447a8f430d12)))) (q (q (q (w 0x3c42dd834d09be 0x42c1128ea91e9a 0xe3c62b835a81e3 0x9fc27d82390252) (w 0x19a4332803d0dfa 0x42e79b82270d0a 0x23840928d710f19 0x2a2c37888d5096a)) (q (w 0xfa1a6cea912ce 0x162c0948f49083a 0xfc334435b8b12 0x128c39544df807a) (w 0x199c2ee82710956 0x1c942c886fd024a 0x13ec1ad810b083a 0x3aa4342834d09be))) (q (q (w 0x2e741d6410b9e6e 0x1940a98bf6869b 0xd641af81ab069a 0x4437881291b0a) (w 0x42c15c8a9f03d2 0x1a140298f370d0a 0x190c32287228217 0x112c0f5807e869b)) (q (w 0x42c37d8f430cca 0x3cdc7548685069a 0x13f412f40f181e2 0x13ec7638e8c8217) (w 0x1c422ddc10b1702 0x33942dd48f58502 0x199a52ece9f01e2 0x2a667a48457151e)))))))) (q (q (q (q (q (q (q (w 0x2bce27d84fd09bd 0x5444bc807b0c39 0x11fc78e85dd16de 0x3c42c8858b093a) (w 0x3c74535497994ba 0x4ac1a9861d0aa6 0x297407889790252 0x13f403d84a68c3b)) (q (w 0x129e52e861d09f6 0x162c1138c5719e5 0xe3c07884a714ba 0x4a41e88e348b17) (w 0x162e25380f10b16 0x187627d84fd1d19 0x38d22c5c4a70b16 0x162c1e183c1094e))) (q (q (w 0x129e0788ce501e2 0x4ac2c5ca731779 0x1ccc3208f4d1bf6 0xd4403f44a7894e) (w 0x129c701810b0e72 0x8a41ae435181e2 0x170c4228d0b12f3 0x1da22e1c58d0572)) (q (w 0x13542e183470afa 0xd4415c8739094e 0x1c1454e434781e2 0x140c21a857e8b87) (w 0x1d5c52ec8a5104a 0x29ac39f8e7c94d7 0x2de46e08c9d0b66 0x129c26a8cbf0b86)))) (q (q (q (w 0x170a1a3c34706a2 0x33ac77d435188fa 0x348a2d9c73f1436 0x2146858ca3188a) (w 0x164453d849d0c82 0x1914321807f0256 0x170e25383470e66 0x177411c81531945)) (q (w 0x12742e182270bbb 0x1fc0958a7b0b22 0x1ccc32186450c82 0xd1e2538085068e) (w 0x3c434283d31531 0x112c76040f1868e 0x1bec7a386650b22 0xd1c3428af301e2))) (q (q (w 0x170e0328c54894f 0x1a142538f2b01e1 0x162c53d40f1868e 0x11bc2ee44a78256) (w 0x129c2c88227010a 0x19041a6812b14f6 0x3cdc07887330c8a 0xf4c63240f1868e)) (q (w 0x2a2c76d8ea2868f 0x18c15983471532 0x2bcc6eb838f1762 0x24421a3c0f10326) (w 0x137c23f80130e0e 0xd1a2c5ca991d52 0x375c2c58c650786 0xd1e078819315e6))))) (q (q (q (q (w 0x97e1ca825f00f5 0x162e470847f1221 0x2ea46d58df70035 0x30ac43584bf0026) (w 0x17762c586dd0e0e 0x3b0c00780350055 0x42478f4a6b94f6 0x162c2ee87070482)) (q (w 0x18c12f8a6b01b6 0x64c6eb8bb1071e 0xd1c344866f01e2 0x13ec27e87228213) (w 0x259c79341098212 0x3c4084819319ca 0x42430e8b808213 0xd1e5d58f3c84bf))) (q (q (w 0x69433688f5150d 0x113408482b9002a 0x2ee22c5c25f0032 0x162c74a80810e22) (w 0x97c00c844d0212 0xf0c3888dc48213 0xae400c80150102 0x8b436486a084bf)) (q (w 0x162c5ef844c8b17 0x177634286f119b2 0x1cc430ec6310e8d 0x137c5ef8251006a) (w 0x3c42ee84a706b6 0x1c8e084868515e6 0x4a415983d306b1 0x1c8c08486851e92)))) (q (q (q (w 0xa6430e8ae48e47 0x107439142998d0a 0x2f7c1ad82990e4a 0x177457984a709be) (w 0xa6607881090d0a 0xa6400c844d176d 0x1622084c1090d0a 0x1c147698e030a2e)) (q (w 0x26ba14cc35108fa 0x2e021adca45184a 0x2a4a23ec1091c06 0xd6c4f845dd8e7e) (w 0x1cfc67645dd8bba 0x1c8e67d8a0c8c3b 0x263c4d48eb513f9 0x29ae646847c92cf))) (q (q (w 0x29ce23e8f2b0211 0x8a41ae82551d21 0x15f615c85170afa 0x4942c382c100d1) (w 0xae41ab83590452 0x307c26188ae8453 0x7ac15c80151e46 0x161e77d8a1a8987)) (q (w 0x27c44e38df7135d 0x13cc5bc873f148a 0x2b8c53048af8b0e 0x22bc67e8b7919d2) (w 0x27c431589ae950f 0x33f45bc8a87148a 0x6dc315c327115e 0x130c1d78353036a)))))) (q (q (q (q (q (w 0x7ac26a858d024a 0x19bc15c82990326 0x29ac2be8a730d12 0xd4e078810908fa) (w 0x1762160c46f0581 0x163416982d50392 0xb045e884d50626 0x10f4369857d06a6)) (q (w 0x3c408482990326 0x29ac23e82b90032 0xd4e20a85168393 0xd4c1608d0d0451) (w 0x72421e86d3077e 0x64c23e801914d6 0x72607881090532 0x16342ad83ff0281))) (q (q (w 0x94c28b863b0c6e 0x13ac7a3872f0e4e 0x4240e486850df6 0xb843a4410981e2) (w 0x17720e4c66b0283 0x8a64538b4b16f2 0x18ac67e861d1b0d 0x8a43ab8e4e8533)) (q (w 0x19645c1862b0532 0x13240e4866f0d12 0xebc2c98461099a 0x4ac7548a7b0b22) (w 0x1914321873300fe 0x64c084864116f2 0x2df45d441c981e2 0x3a6433786891102)))) (q (q (q (w 0x221c388819718c2 0x1ec00d887b1096 0x72425385a700fa 0x2de432286430e66) (w 0x42432080f10326 0x1fc1df8ea8832f 0x1ec71f41c98326 0x724114c4a700fa)) (q (w 0x19143218733032e 0x65e07881090c82 0x81417082e31e41 0x1fc37d84eb1d52) (w 0x8a43428193010a 0x190432286430e66 0x3aa20e4c6850e92 0x8a603f86fb0542))) (q (q (w 0x129c03e807b1e3d 0x72479d8ab50452 0x65c34287470ab6 0x1ccc32186450c82) (w 0x3c607881930212 0x3a5c5c081eb1c05 0x9ec333410981e2 0x18b43a3419384ee)) (q (w 0x9d41388666832f 0xfe423f803e8393 0x8a638382330d4e 0x2e52138cf2506bd) (w 0xd6214cc17302ea 0x11fc68a8c570566 0xa660ba829909be 0x6c36e8dab1bed))))) (q (q (q (q (w 0x30ac25a886b1752 0x17fc723800f097e 0x3a343378689010e 0x3c46b88af30eaa) (w 0x13f427d87370212 0x11343b040879702 0x44117835f0502 0x6ac3888dac845f)) (q (w 0x2040ba835f0d06 0x13ec2c18087045e 0x4240788b810e6e 0xa862548440810f) (w 0xb0652286731405 0x3712043c5bb010d 0x5d43418711089a 0x2b7c2c1822f0102))) (q (q (w 0x42c04380190572 0x1992043c0f10212 0x1cba084c4cf09a6 0x183c37e81c9032e) (w 0x42e34281090026 0x137c007819307f1 0x1a140848a990216 0x42e07880870cfa)) (q (w 0x65e54c822918c1 0x4940cb85ff0531 0x1bc466c858b0cfe 0x3cdc579838f0216) (w 0x3c404386850212 0x2a7c6d080108217 0x21c34281090216 0xd2c39c408781e2)))) (q (q (q (w 0x21c68685b70b1e 0x101c31787468217 0xfc307841d0216 0xfe40e48f49010e) (w 0x42454c8e350326 0x3d04794410b81e2 0x6415c8e9506ae 0x64c1fc838f0216)) (q (w 0x3c40848a991c6a 0x42c39b8e4c8217 0x42471a8a990326 0x11cc174410b81e2) (w 0xf0424d84270b0a 0x38d41e08e2c832f 0xacc04380f10bf6 0x5c0cb865f083a))) (q (q (w 0x38d408586d301ae 0x145c04380f10bf6 0x113424d83f8832f 0xf0414b81971d1a) (w 0x21c07885fb1c6a 0x1a241c781cf0da6 0x131c30741978216 0x37045378dee8393)) (q (w 0x65c0e48e8d0256 0x35c344808701e2 0x65e646810b0da6 0x17ec0d5876306b9) (w 0x160c746822f1d2e 0x65c39b84fb09fa 0x42e078810b0d12 0x42c0cbc3bf0449))))))) (q (q (q (q (q (w 0x17ec724410b810e 0x1d541a8860e8393 0x2e0427d84fd0392 0x42e04380f10216) (w 0x97a0e4c0f10cfa 0x7240418019089a 0x2e020e4c10b010e 0x5d40e48683111e)) (q (w 0x42e078810b0252 0x20403d82bb04e1 0x73e34280528393 0x1f2043c0870216) (w 0x42e729827b07f2 0x19ac03e827707f1 0x19aa085c10b18c2 0x42e085845711ea))) (q (q (w 0x190c07885fb089a 0x89604386410c8a 0x19ac095814104e1 0x42c04284d300fe) (w 0x1914321873501e2 0x183a085c0870c82 0x3c4112810b099e 0x50654489028217)) (q (w 0x2c7a112c5b91a16 0xf442e183f91b0a 0x4ac0078b83044a 0xd34095800f1d76) (w 0x190c39a80f10bf6 0x42c32c86890c82 0x16cc77b4225810e 0x32fc71d8593193a)))) (q (q (q (w 0x19bc32080f118c6 0x3d3434486591706 0x42e043810b044a 0x3a1401d812b04e1) (w 0x1cd408583bf0632 0x21c32086450c86 0x1bf40f6866a8077 0x7941078f3f089a)) (q (w 0x190c07885fb1e0a 0x42e01d8685010e 0xa9467980350e55 0x19ac138822703ce) (w 0x1314269812b1c76 0x183c6318755099e 0x1914321873501e2 0x3cdc34280870c82))) (q (q (w 0x1a14029810b0076 0x5d40e4403b8076 0x1914320803b0252 0xee07880870c86) (w 0x373c2fe8add1c89 0x112c33240878076 0x2b0400940f18e1a 0x3c626f80f11532)) (q (w 0x19ac36e8697103d 0x215401f803d111a 0x3c432185a70036 0xea01ec0870076) (w 0xf400880f195ba 0x42e61488a0807b 0x3a112c3d71581 0x8a601d822515ba))))) (q (q (q (w 0x1b743818697105d 0x12d47888f130036 0x89407880131aea 0x3c604382290076) (w 0xec07886570ef1 0x8be44088a081e3 0xf40788add0021 0xf601d82250452)) (q (w 0x137c36e86970b4d 0x3c446308f130036 0x3012078c0131aea 0x181407882298e1e) (w 0x3c6043803b007a 0x445e3870f03d1 0x3a0f4c6450572 0x7a4078825f8452))) (q (q (w 0x3c601d803d0c0a 0x1aac5aa8d7b1141 0x138c13e882f03d3 0x3c4c5d4801b007e) (w 0x35d41c58f11097e 0x192c4c2427b8026 0xa5e4f0899f13e6 0x1814043822904f5)) (q (w 0xf407886890cde 0x192c4c940878076 0x27bc4d68a01146a 0x9ee79689e881e3) (w 0x18146cb825f010d 0x1ec03b007a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5608350678745258303493),(1,139101912703165),(3,14647012050793696116740),(4,139102919499973),(5,1121528812863496361),(6,3247009803076939096089),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,12953542825),(15,1477237858288304145),(19,208915598417965),(20,17114685630),(21,129758144192687),(22,188186834760201105790816354310),(23,106663500726279),(26,15906611389),(28,106663500726409),(29,1144051209248342203),(30,75264487694570926223351966),(31,109414427410578),(34,127558516334631),(35,1245321),(36,1376393),(40,465521072037528308901147746377),(41,16712007873),(42,16711491737),(43,589330490434425815846331203746),(44,1711436585125765173),(45,7859128224800700661913),(46,25692219556204164505796614),(47,170159961037242174438517758557714381144096),(48,139103993340097),(52,13691617436),(57,14942214005766452543494),(58,37782916742515490650759193),(59,1017933376781697187),(60,911162256478263255050549272617),(61,106663500832914),(62,106664373272722),(63,113812473921682),(68,140200283406502),(73,732891938021772498227228344345),(74,128452537784660947901095977),(75,12544348973408069525572),(76,1148524019999719590),(80,1909540537132810259),(84,106663500800151),(86,8117553791813754970268),(96,17114685633),(99,10182981046451145187346),(100,10182981059645553156114),(107,129758010237125),(108,954848893111279762),(109,954862087519248530),(113,1252047977422446613),(116,121),(117,86871620378770),(119,855787295844245658),(120,623989486730036490396014354526),(121,2089135),(126,93091900048575592447320089),(128,837759151493054619),(131,106691873031597623897301040),(132,127558517252303),(133,115154353768900026979328041),(136,14094344355),(141,1711436584387829820),(152,76472601789873624123146395),(155,106389641527148872473321501),(156,17114710175),(158,1062978719441445059),(159,130869614444426742494085140),(160,9335043413625336717459),(165,554655475281238276121382076568),(171,75262569062031781549850772),(172,3547445),(174,136895170871320),(176,1072084487135500449676905406486),(177,102266595188891),(180,1008928924963709084),(192,106389051217826615440678937),(195,15121510078609214046209153087049875460),(200,8560118009301034107032),(201,127558516859051),(202,1008894837821505688),(203,139104932602043),(204,9408816864274932793496),(206,13826089159),(209,140201558565055),(212,1121511768084250772),(214,855787295844130979),(216,103915862737067),(220,140203706147015),(223,130857723322538),(228,70729318639943150436868250),(229,103366241132713),(230,94569275629730),(231,16712081601),(232,98967590576290),(233,98967590600869),(236,11215908654132681343016),(237,1148524020200947862),(238,563012082338537545),(239,871543943390403563851205845017),(242,1121509569463656606),(244,279806791481476250742903283753),(248,3514697),(250,2793753),(251,3121461),(257,106115422920861),(258,72846562326909969168187560),(260,1085497267535339696),(263,16712007861),(268,132507191459991),(272,11585118262331840045082),(274,140202632241327),(275,1135030266232471725),(276,17114292399),(279,125732454690528032258007081),(280,311984466314865308045613858822),(287,99516809420948),(288,131407411396759),(289,16711614633),(290,128452353101016640017219620),(292,11476992165),(306,8892199942721839112352),(307,777516413555760094552778883098),(308,140203706032315),(309,1878060425221152809),(312,70729171052474814881349786),(317,594281949282436116277812346974),(318,140203504746662),(319,131405465313438),(322,17114734814),(324,111225344864161882050142255),(329,93393688966275664114425881),(330,132506923385002),(331,524944611295133356796301525076),(333,10403119255),(334,8117526774614708134039),(336,15906537669),(338,864788446912544936),(339,1080961229026328744),(340,594281343638898662748470952072),(352,139654083887209),(357,93090424327065744601022489),(358,136903694557337),(359,1148520721666089123),(366,4612172464366111072297),(367,594281948839714265106926649428),(370,815243352714961044),(371,1071980969417236659),(382,140203907334319),(385,140200350539803),(388,309519166034519324153791078441),(401,869294245160394905),(403,17047715964),(406,66801195160903945496641682),(409,136905372278937),(410,140203504943294),(413,60154584790417697446583052991124185147),(419,107603031584937826648236068),(426,855786745685713044),(429,911200644558779240672947699777),(442,1008927823371681944),(447,208915598319661),(448,1891580569146892341),(450,869299194237984922),(451,954862088324022309),(453,113261375971486),(455,124258908332213),(458,8670969634170376511647),(467,1135012671898730676),(468,1008922872347525201),(469,623993719557086362710129983644),(477,8634067138824910356628),(478,8781713157805590405283),(498,101167016517782),(499,7464206541237527701206335371026465),(505,68311909709049317496742046),(510,76473745650161622579617944),(512,1878069771338784859),(521,1914070528260866115),(523,1008922873287139412),(534,254426609642326730393683722865885989214686525366779908),(541,13691822274),(542,14228693186),(543,1715930838635814953),(546,99135754527531524776550408),(547,99135754568063921825587208),(548,1468220762757849154),(550,13826056386),(553,96718677547956825762406441),(556,4612172441275964235802),(561,1139513522209980564),(565,1486237360290619461),(572,67103463608385938268831900),(578,14027382978),(582,12416393256),(584,195720049827917),(585,136350650007592),(587,128452353245149422426865732),(588,15034097867),(601,55834228730646468823265333871926345736),(605,9408686257138100912280),(607,927847088032825408),(608,9335106467319795900602),(618,13893197987),(621,2292152470062705267505270049783812),(622,106390084249006641569701961),(624,2892097),(626,12396644407632502292552),(627,3136275291041576689705),(630,123159329751244),(631,96718677547953526690521113),(632,131956429430990),(633,623994323982949552891488075886),(642,89464679944441726964629529),(646,12544200348022356516884),(647,1603350194404786244),(649,67405768890801585246396594),(651,123709890977964),(657,136903694655641),(665,1139516820744839325),(666,10201276501),(668,136354475475033),(670,102266259726501),(672,139104060448981),(674,139104395632813),(675,123159530635353),(678,16644833369),(680,1144027566728003710),(681,1058467972988494019),(688,1711436585126027349),(699,9150449850652828827709),(700,41210936123060651407057474781035978856),(701,76170481055981100927983769),(703,1040456),(707,72544183117894342329352278),(725,102266125508775),(730,1121520016971964612),(736,121510733455532),(737,1135019818925662388),(741,123709890928812),(746,1135030266232520916),(756,12986944724889437282336),(758,106389051208817217095868447),(772,139653010940122),(774,842270998262964375),(776,140200350539946),(779,140202430914719),(782,131957099847791),(794,9187564039925564604585),(796,762638771867976949219611312224),(798,231454446256164),(805,34155733495842075348115481),(827,54503459588680595911674499450652000326),(830,1053964920901877919),(833,1058450378587398298),(843,4169459615447751761993),(846,71335294326897291684176051),(855,4169459615445604016169),(858,1603340298196000845),(864,1603350193800585289),(871,139104395894965),(873,138554573168874),(874,71939757254703061325463722),(876,18776927656597554358921924727409786884),(887,1062978718233223331),(906,16644472884),(913,8855491114250145751124),(914,67103463590368790980288686),(918,8892402629995650326701),(925,16913465468),(926,17114554575),(929,124259512524978),(936,1121523865061171353),(955,112163139526820),(961,14351864145614343290884),(962,563012082002894884),(963,14499438098204019703812),(964,3383639),(965,14794631044877875544068),(966,8670969634171383210138),(967,563010433741979690),(968,136904768684185),(969,3136275288292529184809),(970,130857723322570),(971,3547457),(972,3449175),(973,8670987650768714547362),(974,53173988189125156632816830249959915576),(975,1541621601013594069809542570573828),(976,1860009738398629923),(977,3547417),(978,14942204997467551956996),(979,14351918195407746891782),(980,1582216129875072045039775274549252),(981,14610172612439680614406),(982,3121467),(983,3383643),(984,76171477301774766407581764),(985,10219838514597906743300),(987,3252503),(988,16712007849),(989,140203907703006),(991,37783101322573159686963280),(992,16712007737),(993,3514649),(994,3416379),(995,113262651236533),(998,3416411),(999,76171182144862936817508547),(1000,140203706269889),(1001,1080961229026295973),(1002,106663500726277),(1003,106663500726289),(1004,981891382267494490),(1005,12752167081),(1006,1603340298195738669),(1007,106115624247446),(1008,4685981960308554997801),(1010,3449129),(1011,136904768397465),(1013,3547433),(1014,16712081624),(1016,873800593164091450),(1018,37783101322573159686864956),(1020,92370051023005),(1021,3449141),(1024,1148524020402397338),(1025,130857051668551),(1026,873790697559441448),(1028,873787398353469464),(1030,14020507397294648033377),(1031,263406532488255783147240137106851872652872980187103236),(1037,8560307168732727623846),(1038,873797294629208116),(1040,12064521930267762491398),(1042,3449173),(1043,3481929),(1044,139101174407316),(1046,3187019),(1047,1053948976305422442),(1051,1878051628054650948),(1052,4612172457770585071684),(1054,27808503967444253914079257),(1056,17114579137),(1058,139103053766828),(1062,15906414786),(1065,1008926177526521949),(1067,2892123),(1071,119860996235427),(1072,8855509136350269907053),(1075,106389641527148872808980553),(1076,4612194975768721924169),(1077,1135020367473262716),(1080,3383659),(1081,3416427),(1083,3481963),(1084,140203504705711),(1090,3023201),(1091,873803891698974784),(1094,954869784503271508),(1096,17114685615),(1097,129758144454863),(1098,995395035397914781),(1099,16107167856),(1100,139654083772503),(1101,1135019818925662394),(1102,1076482920313839767),(1104,111225344855152482161532969),(1105,12080996517),(1110,3383679),(1113,16107503721),(1114,1603340847951487017),(1115,1139541013624758459),(1116,96717644530287597978984473),(1117,2924853),(1118,9298023808193998979221),(1119,139104127639708),(1120,1071985919098699949),(1121,136904298897601),(1122,8781708649255677542556),(1124,139104396091548),(1126,1067481769648562348),(1127,139104395894972),(1128,8080628783416612397208),(1130,132507057873052),(1132,139103322218668),(1134,139103053717676),(1136,1071980969148563602),(1138,1058466322244468931),(1140,1144046261780742239),(1141,579387977797812130688010534940),(1142,1071985916682657955),(1144,139103993299137),(1146,9372026984762365821119),(1148,1387141674337476649),(1150,4612100385330790957081),(1151,4685981960310501318729),(1152,1387144423384981545),(1153,990912328102273171),(1155,103915124465826),(1156,6789217068525479542932),(1158,11363757331797856657449),(1160,76171182144862937689981130),(1162,139104060399809),(1164,8670969634170376544442),(1166,113261375897751),(1168,4612194957624632320041),(1170,122605748281490),(1172,14020606462196490149980),(1173,11363577188362316185625),(1174,12101573072443377524806),(1176,11364333881060846116900),(1178,139103993290945),(1180,8781713157805590323373),(1182,124259109609619),(1184,102265051635863),(1186,1080966173539803194),(1188,1117005968963780728),(1190,67103463608383188885553298),(1192,837761893560393765),(1194,12986944727088997507152),(1196,70730351788228314702299290),(1198,129207314768071),(1200,981897980142665818),(1202,1144050659827318879),(1203,8855193843688383619125),(1204,563012082002894916),(1206,4169401061505434820681),(1208,864788446912536744),(1210,4612194975768654815305),(1212,6936818042713255731354),(1318,16644923582),(1319,6789217068525546659988),(1320,127556637843625),(1321,58033051441885882312204330),(1322,3121509),(1323,196271215050844),(1324,14462598659850004201478),(1325,1582191371073917402547305542893572),(1326,1715941283191259221),(1327,123151745458245),(1328,1711436585125814325),(1329,1711436585461358645),(1330,139103993241793),(1331,139103993036956),(1332,1541626551262151142884897198227460),(1334,14499483139698522718212),(1336,139101912670389),(1338,15772303538),(1339,17047683198),(1340,3481957),(1342,1387190602604912676),(1343,8264952076524132671509),(1344,869298094323679396),(1345,1139527816935088315),(1346,140203907596495),(1348,16980222155),(1350,3449189),(1351,131404995747998),(1352,4612100382582213353492),(1354,1630371791967707210),(1355,71032546349635577232965806),(1356,1044959372189884574),(1357,1630365194897940522),(1358,1071985917487964323),(1360,139104396075228),(1361,136904298635417),(1362,623992812530671267157087068330),(1363,1603338647653392420),(1364,11363757331797856657444),(1365,136901345722518),(1366,136903694655657),(1367,67103500542403732950991004),(1368,139102919336093),(1369,96718677764131257546375213),(1370,136904768495797),(1371,16711876801),(1372,64080853794336300875415704),(1373,139646433304617),(1374,3383611),(1375,3416405),(1377,107212988154007),(1378,2924885),(1379,1607833451187699732),(1380,3514709),(1381,1121527164266946726),(1382,3416445),(1383,17114734782),(1384,16711688361),(1385,8117540287063797637315),(1386,8707921669112951423148),(1387,3481897),(1388,1711436584052072507),(1389,136901949825174),(1390,17114579151),(1391,14094319779),(1392,106115422945430),(1395,67707668191693884584075357),(1396,1711436585461309493),(1397,1139516821348982944),(1398,851279295821291666),(1399,1139530566318252226),(1400,972894631594852509),(1402,3416421),(1403,999919527893114955),(1404,3416373),(1405,136903694753973),(1406,2629941),(1407,16711876789),(1408,932356736383549611),(1409,119860459299015),(1410,139103993299125),(1411,12148088982),(1412,14020088499305101877301),(1413,2924841),(1414,163284456603684),(1415,140200350539930),(1416,186931204521989),(1417,130857454813353),(1418,140200686035094),(1419,3121493),(1420,106114818760857),(1421,169882935853116),(1422,139102986444981),(1424,136904768684213),(1425,15772303541),(1426,240188780772717486579781115929),(1427,837768498012176421),(1428,1044936280432255112),(1429,1044941228234580104),(1430,927837191354384408),(1431,999919528095088794),(1432,106389051217826615239647257),(1433,14093884489946221781051),(1434,3984825518432148955177),(1435,3984965141015310966809),(1436,9774840459913776518642349408419306951256706170884),(1437,1607835650412421188),(1438,32644834489262066398470212),(1439,1148531167227920542),(1440,563012082808356932),(1441,96718234826099057001693231),(1442,1711436584052072501),(1443,139103993290933),(1444,1121494175092883606),(1445,3481969),(1446,208915598762076),(1447,3984965142666726113300),(1448,990912328840634522),(1449,126037305911893614056530024),(1450,1603343596932210761),(1451,140201558532259),(1452,106389051217824415880568857),(1453,4612122914324849532953),(1454,4300326452619072284963998948040850),(1455,140200686010537),(1456,15235383493),(1457,17114710209),(1458,14315015698961427202052),(1459,12544222869320035377220),(1460,71939794188730202729169068),(1461,990912328102305951),(1462,12544182333623511719961),(1464,927843789497942074),(1465,136904768397481),(1466,153826075057111709574152350216366183202820),(1467,71335294344902343740719266),(1468,138554573144173),(1469,1878082964136042564),(1470,111225344864161882050142249),(1471,986405430141468826),(1472,15168323771),(1474,1121495824964288660),(1475,208915598762044),(1476,106389051217826615440973849),(1477,959382179283705925),(1478,16712081592),(1479,732894659248564768110910160904),(1480,1711436585126076501),(1481,1603340847951749193),(1483,195720318353413),(1484,347126898681471154746008873779352212717724),(1485,14056927951404959334480),(1486,136901949825190),(1487,111225344855152483302449200),(1488,111225344864161882050404425),(1489,3837337146881521254436),(1490,136901815607460),(1491,136901345706045),(1492,927837192025522216),(1493,1603350194002133028),(1494,9335124487216131555484),(1495,1711436585058967637),(1497,1531274456747122761),(1498,314474552895283151809292992537),(1499,15570878627),(1500,15973531811),(1501,17114341551),(1503,61150978808562874863023971386710753328),(1504,1711436585461702748),(1505,1603340847951552553),(1506,17114316911),(1508,3121505),(1509,309514329740872988888255602720),(1510,65289853400927223680278664),(1511,3514721),(1512,112162871140533),(1513,14020390286112150356027),(1514,1711436584052023349),(1515,1121502422839460000),(1516,9408767323580660957334),(1517,140202632290463),(1518,9408956492909703970936),(1520,17114685662),(1521,14056711752231344865312),(1522,562164749229097569010686127702842412154884),(1523,7859159753297432559763),(1524,3449161),(1525,3449113),(1526,136903694680233),(1527,1139543212782231701),(1528,9372026982012914884704),(1529,1607818056078630948),(1530,139102919499962),(1532,1139510223473844372),(1533,17114579103),(1534,72846340790327503502999688),(1535,31435465907253422452023337),(1536,1531277205794627657),(1537,1139541013625012405),(1539,140203907309743),(1540,8892402627797700952240),(1541,114856808354493030586097756),(1542,12752019606),(1543,139104395952315),(1544,12544222869869724082244),(1545,9371950397727291424942),(1546,923343489412317364),(1547,139104395993275),(1548,9187469457737460916377),(1549,1076488965346123938),(1550,11363487116369768685587),(1552,131957302050973),(1553,1080993118420090992),(1554,13577312605488510672937),(1555,104465954128041),(1556,3121521),(1557,927840490963058740),(1558,37783101322573159686701104),(1559,136901949874345),(1560,4612194985665400111152),(1561,114857251076368393546211388),(1562,1058450378654703779),(1563,986405429537317021),(1564,1711436585126076507),(1565,4612172464366312497211),(1566,1053958868621434964),(1567,3579078225700204445769),(1568,14020088508102268690485),(1569,1711436584387518493),(1571,1441187619047669777),(1572,65289853400927223747420313),(1573,9335137999664885350570),(1574,8154316667875466035357),(1575,869299194036461723),(1576,8892393620598446194864),(1577,1085495068512084144),(1580,954870333856481429),(1581,15234949266),(1582,129206912049330),(1583,6936804533563976687785),(1584,1071984268488851614),(1585,139653010940079),(1587,131957099831405),(1588,1630365194897940554),(1589,1144042956669296749),(1590,107603769945603031427776580),(1591,8634085152667758051421),(1592,131956429545681),(1593,11584848044704527540250),(1594,71939757146614470708412578),(1595,869297544769192102),(1596,1139515171880214698),(1597,1148533917349298342),(1598,9371900851532776800382),(1599,9371954915616207380573),(1600,7859182271295569412253),(1601,16712081577),(1602,1080969474960334912),(1603,9150593986731625611357),(1604,139653010899039),(1605,1387144423317872681),(1606,14094393507),(1607,1008926177526276180),(1608,981883681323606068),(1609,1531277205526192205),(1610,8892402629997260972201),(1611,16712007833),(1612,15680214383551335211049),(1613,14228119636),(1614,17047388244),(1615,12080635956),(1616,136903493427353),(1618,1585390220445679633),(1619,12101573076292473651207),(1620,8707921672961711890605),(1621,16711876761),(1622,16711852185),(1623,113261375897686),(1624,9335169511115562352746),(1625,111225344864159681416126505),(1626,911158025053409143213663985705),(1627,1139527816665972808),(1628,127558517014694),(1629,96718234826099056934559785),(1630,12544222869320035377172),(1631,15034122329),(1632,8265136760400524181693),(1633,1445691218473689129),(1634,911196413097301853369227100264),(1635,96718234970215894344867865),(1636,106389051217826065685258313),(1637,11584848046354197815322),(1638,54504960150233189029299359746003116057),(1639,9335011873583396634688),(1640,6198790602642570936341),(1641,29319845709401078253256729),(1642,106389641527148872808865817),(1643,1603328201487458345),(1644,132506923630790),(1645,13134568226420125245481),(1646,812120101089506725772176728089),(1647,990910679572709445),(1648,1004408832393609375),(1649,96717644530287048760139807),(1650,113262516986019),(1651,76776087758453691225178180),(1655,13134568226421266260004),(1656,10920940896786378424337),(1658,37222684228238815373147063826568978491),(1659,106389051217826615440695321),(1660,139104395894971),(1662,9372026982009962094644),(1663,11363577187812560371741),(1664,1085496718383661222),(1665,1121515618521759768),(1666,1148550411298611366),(1667,196271215050812),(1668,145655974592827369775372087065332959723524),(1669,139101912670395),(1670,112163139592379),(1671,98966449619093),(1672,130857051930799),(1673,539799590273130441112164728978),(1674,990912328639266975),(1675,12765583799854018551837),(1676,129206710657187),(1677,15772303523),(1678,96717644530288698228908057),(1679,96718751479049958145302553),(1680,15168397459),(1682,32154429971678521008880133346533593942607945318404),(1683,2157826314143824837549357088167646152077864753058023522308),(1684,96718751551107552183230505),(1685,14056855885013754511440),(1686,309514329740872988889262284853),(1687,1144037464950333535),(1688,11363577188362316226585),(1689,15906660549),(1690,1711499815500619836),(1691,549711573990591582088763637912),(1692,13577312604388730855503),(1693,1663173),(1694,96717644530288697490612249),(1695,111225344855152482161369129),(1696,792320013149539043741066928153),(1697,1121528812662096025),(1698,139102986403949),(1699,1116998264529788969),(1700,626468995172720309192258781365),(1701,1711436585125814331),(1702,10920940896787183771665),(1703,1657386792662138897),(1704,128452537793670347789967433),(1705,1603343596931948585),(1706,1663175),(1707,1896077572778139689),(1708,1013430327178862740),(1709,8744621485983115149468),(1710,1715923141249425482),(1711,13577366650333441097808),(1712,1080967826297438376),(1713,13577366650333038247984),(1714,9187487474335127969977),(1715,559603305986690145413538037923),(1716,12544222869320035377225),(1717,17114316975),(1718,136900540399752),(1719,1927017100693637863179502787624964),(1721,139100838797477),(1722,1008919577906888800),(1723,139100838797483),(1724,68010194893607204887429272),(1725,3023205),(1726,140203907571919),(1727,1058459173606678686),(1728,1896074823730634793),(1729,71637488735172821102379162),(1730,855786745484386458),(1732,12544200349122673680409),(1733,26297272851906477079044121),(1734,12544177830023884349465),(1735,878300893853974677),(1736,139104395952309),(1737,7527140877968797368468),(1738,7859159753297432559769),(1740,140202632290491),(1741,1711436585461358651),(1742,17114710191),(1743,17114734767),(1745,140202833617055),(1746,2081016),(1747,17114579055),(1748,554662426678488025538321612936),(1751,3984965142666726154260),(1752,32644834448725820655968281),(1753,96718234970215894479085593),(1754,140203907621071),(1755,15680218908592043368489),(1756,309514329630070912962005499929),(1757,1004406083547381919),(1758,17114734785),(1759,17114579119),(1760,9372081028506979041406),(1761,106389051208817216625811481),(1763,2535581007550171788187153308540976),(1764,37783101309035419548426281),(1765,1139532216055341237),(1766,106389641527147773230243913),(1767,140202833830078),(1768,139103322153148),(1769,1080995314088116392),(1770,19647332235249631598346276),(1772,136904298733721),(1773,4612194975767715029033),(1774,990912328840544404),(1775,8670969634171584471212),(1776,14020088499304699224117),(1777,112163139592373),(1778,911158025127196119508502192169),(1779,12544348970109601751060),(1780,1711436583985127484),(1781,869294245160435860),(1782,140203706294479),(1783,106115490078874),(1784,140203706269883),(1785,176480005750844),(1786,37782916652445147639250992),(1787,309519166034519324153791029289),(1790,1080969476504428716),(1791,71335294344912241560273103),(1792,67706967192911531851628696),(1794,17114316895),(1795,96718677547956825762471968),(1796,14094459058),(1797,855785095411523737),(1798,1148519071190605977),(1799,136904298897592),(1800,140203772854423),(1801,17114710203),(1802,1148519071996043430),(1803,140200082030767),(1804,136353267695774),(1805,31435650392709658374078500),(1806,140202900766895),(1807,72543150109230114912059504),(1808,986405430275440794),(1809,13826056389),(1810,940911205944674543591858061438),(1811,113261375897727),(1812,139651802579102),(1813,101167217803412),(1815,139646433173589),(1816,94909827262544455701856282),(1817,139652204839001),(1819,594283158208390860339775357126),(1820,940911205944674543591455359102),(1822,11585118262331840045098),(1824,7527140876319328641172),(1825,9187347846801680384148),(1829,7600896323567142273179),(1831,1135006073419169829),(1832,999919527893967042),(1834,15704514666),(1835,8117553796212875280533),(1836,11585118260682169860122),(1837,8707921672961711882405),(1838,58639691468378040452792471),(1839,71939425123242140522234002),(1840,1008922873152905302),(1841,864793395117137981),(1842,8818471513222357958806),(1843,8781713157805590667469),(1844,1139531116745236676),(1845,72544183262016123582455872),(1846,990912328102043799),(1847,940910600448620940967193444405),(1848,927845989192417438),(1849,8302025742199402438809),(1850,113261375856791),(1851,14020390289414376366172),(1852,616558219569349973360910762130),(1853,9298240000219713241181),(1855,209464213700676),(1856,1121520015226871961),(1858,104465954128047),(1859,106663500783767),(1860,8117553791811473039506),(1861,9372081028500267327595),(1863,17114685665),(1865,7600927854263635689622),(1867,124259780911270),(1869,13134644789265473904681),(1870,8458314516295667116568390841229416),(1872,71334925378498971968291012),(1874,626469599672591162497771987125),(1875,1139540462862434485),(1877,1071985918628880557),(1878,563008784273154093),(1879,1585320401323098129),(1880,123153825914952),(1881,12102018932654979227665),(1882,382846104058011673),(1883,954852741670437013),(1884,7010609527555859275949),(1886,846779545692692634),(1887,828761849185181853),(1890,1139541013625012411),(1892,139102919499957),(1893,9408974516104508063868),(1894,9335065933273680527541),(1895,9408974497960619925628),(1896,623994324130717185557332091084),(1899,8855301945472603103291),(1900,140203706269871),(1901,9298226471827102138524),(1902,9408956483562110443640),(1903,3023211),(1904,11275329576),(1905,970574310756137020334836678662),(1906,16711950489),(1907,101167217803285),(1908,101167216762901),(1909,9408961005304552087733),(1910,139646433140805),(1911,4868303249488360244021819981299804),(1912,1135039063399309484),(1913,202867143933988),(1914,67103500542403733286764700),(1916,1080992565509857332),(1917,70729244807920410675757142),(1918,1085495068377850032),(1919,1121528813467279513),(1920,116558635663509),(1921,1121523865665151129),(1922,136904768757913),(1923,1080994218401947820),(1924,67103500542409232119693461),(1925,6369414459848786694576364610297875),(1926,9408767324130953773114),(1927,1441187618913452049),(1928,954876382378442836),(1929,113261375897672),(1930,9408767325230331183262),(1931,762647838073574119013219794997),(1932,98416895131799),(1933,6789217068525479542805),(1934,9298240007367345021140),(1935,64080669308877316308582552),(1940,103915929796773),(1943,2892085),(1944,4868352771321393406830600757952648),(1945,1121509569060913302),(1946,13135162773049663291477),(1947,139104395944123),(1948,72846488539933674329964712),(1957,72544183262027124201865280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36646b58605167d 0xf601e803b078a 0x35f4043c6f918c1 0xec01e8685180e) (w 0x11e201ec03b0c2e 0x97e2c88589028e 0x242214cc7070d4d 0xa8406b42e396ba)) (q (w 0xba634487b88543 0x272c4eb86811331 0x28644ba89fa8697 0x206c613434d8dbe) (w 0x3b421a8c1e7063a 0x181c5ed43538e0a 0x21e34280868783 0x138c6a98d7b0e2d))) (q (q (w 0x1dec4928e6487f3 0xf0442083cb0632 0x2eec1e08ca1001e 0x2bb428f43c18e7a) (w 0x16fc76487690012 0x2473443ff89ea 0x105669980d68013 0x1a9a213c5590599)) (q (w 0x34ec3518d3b1a66 0x112e33a8b408883 0x4a0cdc19b14d1 0x34da22bc6050c0e) (w 0xbe44bd447989ea 0x221c182892088fb 0x2014404881d0fe2 0xa6c138449b8036)))) (q (q (q (w 0x19141778e17094f 0x12d61ea8b810566 0x126a261c65905e1 0xf747758ecb001e) (w 0x2fd43bc81a316ae 0x1a24342873d0efa 0x79c154449b8782 0x137e15a8ade898f)) (q (w 0x126e6df849b0e91 0x3c275c64b0035 0x12fc6ba8ba91e26 0x1a140798457165a) (w 0x181c30285df0d12 0x137c1e0849b0e92 0x13d465684b51c1e 0x185c0798b3e8937))) (q (q (w 0x18c5cc44b58e7a 0x13d423c877d00ce 0x13aa23cc0f30e7a 0x35d45d48f13010e) (w 0x115c0078b2d097e 0x3cc23c85df0c0e 0xf042da84b50e7a 0xc7418f84f509be)) (q (w 0x1f459f43c18626 0x16f430286071206 0x2e043218b611ca2 0x11e669d84f509be) (w 0x394412f81a30ef9 0x387422b425f9a76 0x392a25ac43b16c2 0x12d40328b7f01e6))))) (q (q (q (q (w 0x97c30286071c46 0x13d41e08d3b08f2 0x224463a425f8936 0x34845c088e108fe) (w 0x97c320870314ea 0x1d1a12fc4f509be 0x60c1f643c18d12 0x322c45d8d5287db)) (q (w 0x126e0748a4088f3 0x12d651d86b3148d 0x3a44ff86731481 0x15f6541876889d7) (w 0x1caa2c1cc211ab5 0x85614f821504ae 0x1caa14fc31105dd 0x10ec35184a104de))) (q (q (w 0x5ec26d426f9a76 0x3a40798bdc8943 0x3ae22c5c25f0b0b 0x1ec096458d87ae) (w 0x2522096c06508e6 0x36fc3bc870d17f6 0x97e12f80e90b16 0x250a239c6791351)) (q (w 0x28222c5c9471a9a 0x160c3b245a79e6a 0xea450645838ed2 0xc4c1558e168b67) (w 0x7a627181e88b6f 0x39da2ddcd7b173d 0xc7c08245d98b52 0x2c940b480db165a)))) (q (q (q (w 0x3c442ef85930b8a 0x30ac1f08d75001e 0x160c48e838b1556 0x247465783e11556) (w 0x9f4043803d0072 0x3c01f825f0716 0x181c079801108ae 0x3c5206dc5850c0a)) (q (w 0x161406d84bf0632 0x36e303860501e6 0x21ac57389751e25 0x1614043801b01b6) (w 0x115c657800f0022 0x181430380f31e22 0xd9453640db84be 0xd965aa89ca82d3))) (q (q (w 0x6a22bc0db1b7d 0x44789882f0d2e 0x16167888d750026 0x27fa2e2ca5f1411) (w 0x19cc4ff45dd886a 0x19c44d546058ce2 0x11cc52046178cea 0x6144c144738c2e)) (q (w 0xa7e073829e8c2f 0x1ad2315c6e31965 0xa7a316cc93158a 0x3b7c54d429f8556) (w 0x1aac371821d16fa 0x2d5c0d18e1e8c6f 0xf7478841a387ba 0x242232fcadd0efa)))))) (q (q (q (q (q (w 0x4741a146678c8a 0x2d943e4821b06d6 0x2b52338c783000e 0x2562113c2271de2) (w 0x3c2c246798252 0x1b7456e828508ae 0x97c06d87790e06 0x36e06d877d07ba)) (q (w 0x2534007812d0905 0x39e2096c00f12b2 0x1a245b94457912a 0x16163038bfa8907) (w 0x181e06d85fd1b7d 0x4c0078011105d 0x1ad61ea877c8cff 0x17f44208585097d))) (q (q (w 0x44096471181b6 0x4b606d85fd0026 0x3a430385851291 0x1c2c76c46078e7a) (w 0x1b2449c87288e5f 0xeae0a783aa8e53 0x26743aaca8d16a9 0x352c18488a5134e)) (q (w 0x19a4174866f0ec3 0x2dc454786ad0e66 0x197c33f812d04fe 0x161476587110346) (w 0xf474784c11b9e 0x97c39e8dbf050a 0x36c2fe87790dba 0x177450740db8c0e)))) (q (q (q (w 0x68e7768a12825b 0x97e1f082bd1ced 0x152c52485231329 0x280c509852d0a92) (w 0x13062e68a7084ff 0x1d9a2a4c7670eca 0x312408745858736 0x35606a832b0ab2)) (q (w 0x43e3b284a50c7d 0x284c0d18e2f169d 0x309c0f3881a8b9b 0x36c305877e8bbb) (w 0x175e25585d68bfb 0x181e30580db0c1d 0x3ba4284460b82e6 0x2bd455f8cef0c1f))) (q (q (w 0x35a4506463f886a 0x197e296855913fa 0x2832388c0dd07c9 0x20945d9865f179a) (w 0x30e431188a502ee 0x27f429b85990bc2 0xaa239ec31f0092 0x79c1f2868901fe)) (q (w 0x16dc39e8ad117da 0xaac18f8b791486 0x1cfc52288590d1e 0x26a40dd81868ec7) (w 0x1a244eb84690d6e 0xe442b6856f0c9a 0x1443d78a791c36 0x20ec2ca84350c5a))))) (q (q (q (q (w 0x27f43378a0d106a 0x1f9c656852d0cbe 0x24bc4b587631956 0xaac18f85e111de) (w 0x2afc32f85228c5b 0x1a241a8462d8c5a 0xaac3e4c6410ec7 0x22623f3c62d1472)) (q (w 0x22fc211869f0e06 0x242406580cf09fe 0x1564320873910be 0x28e4155831f0ac6) (w 0x13fe29187e70c5a 0x291438188610e79 0x21642b684610e7e 0x141c41a8abf0f5e))) (q (q (w 0x32c5068c230a5e 0x178448480b301a6 0x18b451c82ab063e 0x13fe27f8a430b32) (w 0x1924155856300ed 0x18b451c84ff195a 0x190434485dc80ef 0xaac3168a3900ee)) (q (w 0xe4c46c4077863e 0x284227fc7670eca 0x214c5158a350b2a 0x6062cd81808a5f) (w 0x70c33a86bd0c79 0x18b62aa87468bbb 0xa443fe8ad70125 0x305c4ee40938d02)))) (q (q (q (w 0x1cf61bc83631496 0x2a9a3f3c7fb1e2d 0x3bfc4d781c31576 0x284c1f08a8d0fce) (w 0x150c5b3473d8e7a 0x1cf479b8a37145a 0x292c0d18a13104a 0x1cf61b189dd06f2)) (q (w 0xafc2c98d4519dd 0x209454685090a06 0x1b3446c42bf86c2 0x28dc27f88098ed2) (w 0x2d5451f82bf0a86 0x277439e8a450582 0xd841bc83631496 0x3a452481a3151a))) (q (q (w 0x3b943f342bf9426 0x28fc03089f1057e 0xafe5468a1316aa 0x6dc0e18d6d135d) (w 0x138c22f8aa70082 0x1065468a1317d2 0x28dc15f850f1495 0x2a3452282c10082)) (q (w 0x2652020ce330346 0x26bc28480c30666 0x2a345538abb057f 0x284c0d18e330082) (w 0x70c15f4333904a 0x209471980410666 0x10653b81a31426 0x25e215fcc5f00d1))))))) (q (q (q (q (q (q (w 0x17242be43338572 0x361445e83588a1f 0x1cf61b4875c8afb 0x261c50b8b8913c5) (w 0x2076342820e8fcf 0x142440fc4351401 0x1acc512482f9bce 0x31ac525484b9456)) (q (w 0x218639f8a1690ab 0x7ac72e80171249 0x318c6098b9d15b6 0xb8a435c2ab0626) (w 0x292a051c9090146 0xd9c0b442e398fe 0x21ee03185da82d3 0x13b627680670549))) (q (q (w 0x336a443c5551ab1 0xfc2447c75714aa 0x25da099c1830266 0x2d8a448c95f01b6) (w 0x27945138a250de6 0x7ac051489581b6 0xaac1928b9d0fbe 0x1ac63588d3e8147)) (q (w 0x16143efcc210bad 0x13b41024899963a 0x207c28144ed9812 0x284c2d48a4a915f) (w 0x18c1168bac917b 0x172412c876491c3 0x3b9459649039ba2 0x32bc29b853f1aea)))) (q (q (q (w 0x1542492cf131c32 0x32bc04389398e7e 0x25363428cd89293 0x24e24acc31903b5) (w 0x32bc61f87d901b6 0x4c4a4801b09c6 0x3cca3ecc011001e 0x11e43f84979923a)) (q (w 0x328433f84bf167e 0x252400d838b04fa 0x3c01f89791856 0x2cb471480110026) (w 0x4c00787d9111a 0x2c5461547d98022 0x6c48e8a8d1aa6 0x4400780131292))) (q (q (w 0x18ac0bd8b74911b 0x189c66487170d62 0x213c42d88831a2e 0x12fc6cc87f1111a) (w 0x19fc2f086ab0c96 0x154406d827d12c2 0xbc1c587d91c4e 0x32bc49287d70faa)) (q (w 0x19cc27186130c0e 0x4c4a4801b007e 0x3cc2017c011001e 0x20143448ad1063a) (w 0x4c4a48039005e 0xbe7898011001e 0x24741c589591c51 0x1fc423c8c2a8073))))) (q (q (q (q (w 0x6c48e8b3f1556 0xe2c13e867f1292 0x4c008800f007e 0x201200dc039097e) (w 0x44007801b0782 0x3ccc615400f8026 0xba478f4013923a 0x15542ad8013057a)) (q (w 0x24e40178d75001e 0x22dc404400f995e 0x6e0078e188027 0x399a017c59519a5) (w 0x4c27f40398d96 0xfe35589fa8027 0x18a21c5c3a10ecd 0x30e225fc1850a9e))) (q (q (w 0x107c33445518d7a 0x1cfc4f146299972 0x31e2334c9f10c57 0x138c61f467f9a26) (w 0xab41c8867e8fab 0x5440d381568cff 0x93446e806908ae 0x1da425582ad065a)) (q (w 0x55a126c3910ece 0x2fe2196c06302a2 0x299c0348d83014a 0x12ac1568015065a) (w 0xcb61c887670ed2 0x36c22bc5bf0075 0xe443b4832d049a 0xcb618982d4849b)))) (q (q (q (w 0x268a3ebc4351305 0x299a3ecc9e51916 0x6a2e7c7690b9e 0x10d45b647f187ba) (w 0x16643df48058a96 0x1ebc44f480989c6 0x22362d586a6909f 0x24764f880db13c9)) (q (w 0x181c6ff84a906a5 0xd4e69d85891a2a 0x6a123c247054d 0x2f2a492cd9d0272) (w 0x14ec2f081850b32 0x27044c78a311486 0x281249cca271436 0x261c4d089f51d6a))) (q (q (w 0x25863208d009293 0x1bf637e86fb0035 0x1d224bcc59f1459 0x297e3428a558662) (w 0x29a60f3868712c1 0xf0e68683c3080d 0x147a090c1210b1d 0xb5472080350952)) (q (w 0x1a643324a6b8642 0x1fc03e801a8d33 0x32046f182be80fb 0x29d4369407f8642) (w 0x1ee03d807c857f 0x1ec32184f70e71 0xb5416980cd038e 0x1f6a03ec2ab0642)))))) (q (q (q (q (q (w 0x1a1c5fe47c78f8e 0x34c1688047057e 0xc8403d84f714d6 0x147a15fc07d0556) (w 0x832168c0cd09f2 0x2932106c6870546 0x2b2c023820b07ea 0x6d410686d30d36)) (q (w 0x78c0e3864500b6 0xb44190807d057e 0xaac03f84a90956 0xaac03f84ab163a) (w 0x13f427d807a80fb 0x82e41288ae80ff 0x1c72106c0e90259 0x2c0c34c42bf910a))) (q (q (w 0x9f2168c641093e 0xc863208703111a 0x261a1fac7371571 0x1a6e4ca86998e7e) (w 0x6a12bc2570399 0x30e2446c3cf079a 0x3af2526c5991aba 0x13ec3c64a6b846a)) (q (w 0x29be75f81948f1b 0x1584539cb171bcd 0x29ee5e78cd494ef 0x6a25fc4e3097d) (w 0x217c56f4a838e1a 0x2c0a545c2b9150f 0x30044fe4a8f893a 0x28fc35585cc9527)))) (q (q (q (w 0x29441f245cd948a 0x2a7e2ca8a2c94a3 0x2a9e041808507bd 0x9340d4886b1e11) (w 0x27c2435c31311a2 0x19d40fc4ab99bca 0xde416541f98522 0x301c0ba801a8597)) (q (w 0x280a560c7790ef6 0x10bc5364acb8082 0x1bdc00d442f8f0e 0x27406446f58dea) (w 0x373204ec0f701f2 0xb8c064cc391792 0xb8e5258a37145a 0x2b5600c86451971))) (q (q (w 0x84218dc31b1c15 0x1214023821503a2 0x316c322866b01ca 0xf940b8881b0432) (w 0x8560f38687184e 0x6a10cc2bb00f5 0x108c5bb42bb8c06 0x9cc15344858032)) (q (w 0x52456fc4050816 0x6142b286268293 0x134c3034ae3897e 0x2b9e3408de495cb) (w 0x37342f0859b101d 0x184c2718a05197e 0x281c46d89571236 0xaea407c9f301b6))))) (q (q (q (q (w 0xac403d42bb8c02 0x33043b342b1855e 0x185c4ef48db8eca 0x17ac06d89c68c2f) (w 0x173a576c9b91922 0x6a260cb050982 0x175c3b346018c02 0xe6c3b545d78ed2)) (q (w 0x188c250861e8ed7 0x37344428ae68943 0x41e08384be95e7 0x18023ebc7d71309) (w 0x1dea300c8411b46 0x367c3004b1795ca 0x2bac0b28a6e8c03 0x327a575c2ab05de))) (q (q (w 0x50c33f4b1f8d5e 0xe44231835d014a 0x2c7c50f89cf055a 0x22044398a9b042e) (w 0x2a3432781b70e7e 0x1aac33a8b7d1106 0x5a60b48a588723 0x5a2231c96f1266)) (q (w 0x118c5d289471216 0xe4410e834106c2 0x17e42b2856b169a 0x1f1456686af0ac6) (w 0x12dc54d80e9172e 0x121c43f88ad0eea 0x22044398c690fc2 0x220c546864f036e)))) (q (q (q (w 0x5a6355867516fa 0x128c1fd82e91e71 0xe463a480671dfa 0x944398863118a1) (w 0x54c3a3839100d2 0x15721c8c7650ece 0x325c3a388dd119a 0xfee1c886c50da2)) (q (w 0x26044cd8eb513bd 0x128e6298a8488c7 0x6c30387010ef1 0x17e615d877c896f) (w 0x2c403d42fd85fa 0x18c63fd88f88163 0x273c4f18b3513e9 0x19fe7708c9f0e7e))) (q (q (w 0xa14399810909d9 0x280c28f8d9f0df2 0x70c3298b350852 0x1da41b082c31176) (w 0x1be427647018386 0x128e6cf82a50946 0x19ec327473193ba 0x1c043fe89df14f2)) (q (w 0x303c0e187310586 0x271a380c76906c2 0x1c066c887010946 0x1aa438084a3135d) (w 0x155417b8bef0da2 0x23243b4839f0e8e 0x320c1fd87490722 0x364460786a90cfe)))))))) (q (q (q (q (q (q (q (w 0x23241fd8769073e 0x2782251cc830722 0x19fe4c089b31d6a 0x267c4d08d8b132d) (w 0x2cd44e646d192f6 0x1b4433f8c9f0f26 0x303c35482f70afe 0xe4425188c9073e)) (q (w 0x1da41b08d911906 0x1d2418f874907f6 0xbf46cf87f08723 0x157463e82fd9b6a) (w 0xfec6c88391063e 0x128c3a387491906 0xfee0e1802e8723 0x27344cc800d1395))) (q (q (w 0x25244dc400d9362 0x347a368c73f0947 0xe42380cc8b15fa 0x305446d43918d0a) (w 0x20144bd47318ece 0x15541fe874a8fc3 0x133c5dc43fd8722 0x2f840ba86070f36)) (q (w 0x1e6e32080290e06 0x9e4688819d0531 0x119c684419d8c82 0x27842ec89e684f3) (w 0x2a7c50945d993de 0x160c3ef8730900b 0x1c24385801a8e63 0x28d425f8a008e17)))) (q (q (q (w 0x1f7e52189ef1326 0x22ee68e8cbb12f5 0x23364d98305132d 0x233417f82fb1335) (w 0x260423e897c919b 0x1ccc3b1447d919a 0x3ca46b947638e6e 0x3ad44cc41d383a6)) (q (w 0x23e64e6897f1396 0x2d1254fceb51349 0x31f2539c85314e6 0x1af44474afd95a2) (w 0x298c2ee88a4911f 0x1a0421a888e8bbb 0xe447728a30911f 0x2cb62a18868964b))) (q (q (w 0x2cfe5228a4b1406 0xa4435585bb1aa5 0xf6400d45bb8d02 0x342c0a083fe96af) (w 0xf400487690ab2 0x2912004c0db08ae 0x395451f4141912e 0x2fd222bc0db07ff)) (q (w 0x1b4463e40098012 0x1b5c12c876896bb 0x127e3b28391093e 0x2aba194c329149d) (w 0x13c62788c710106 0x21ae00480db10d5 0x3b342fd85ff1e65 0x36c01d8e8910d6))))) (q (q (q (q (w 0x3822435c009093e 0x3a9a527c07b09f6 0x293a5b3c0651842 0x364056886b0652) (w 0x2406d803b16ce 0x1ea06cc49f0722 0x160a194c6430c8a 0x2406d803b01b2)) (q (w 0x2c745ae40d98722 0x2406d80d915a2 0xc64261805281b3 0x163c05689410e72) (w 0x30843b480031512 0x2406d803b122a 0x127e06c84fd0722 0x9647838e570351))) (q (q (w 0x120c27e87650ed2 0x36424f803b0b06 0x3661c8800901b6 0x280a24fc73f139d) (w 0x27c451b89af196a 0xe7c54480ac8987 0xec3b485830006 0xe44004873901b6)) (q (w 0xbc432c8748873f 0xc7c39a832901ca 0x1ce4155839e81cb 0x397a072c0d901ca) (w 0x3bd21cfc44d11ea 0x13545538e971562 0xbc417680e7073e 0x13ec27e807b03d6)))) (q (q (q (w 0x36c01d87330e6e 0x2406c831f0722 0x2b145d9403b81ca 0x28fc5228a0316aa) (w 0x23fc50d40d99426 0x1cfc4fa8a1701cb 0x327472a8cbf01b2 0x2406d8cbf01b2)) (q (w 0xec2dc85930722 0x285c0728a188013 0x59c1ba403b93ea 0x74206cc40b0806) (w 0x3966b68b29049e 0x27c44e3885514c1 0x1a2418e80e483a3 0x1cd45f3832881cb))) (q (q (w 0xdd668386548653 0xab42c984610159 0x1acc5a98b4d0d22 0x189a1cfc873159a) (w 0x34c6d444fb8306 0x163e0db8d6c89fb 0x165421a867b1679 0x2d140fb89008b73)) (q (w 0x21ae2cc81f786f2 0xb0a47fc1751531 0x209454949159636 0xe044e04941914a) (w 0x28345498077104a 0x289c2cc8a1b195a 0x2d321c0ca3101b6 0xf2c0148a391282)))))) (q (q (q (q (q (w 0xe044f58ca1141a 0x36c5138a310b32 0x36dc4e043819dca 0x197c03b84351076) (w 0x32b46558b25141a 0x26a406d8a271436 0x290c02a88b313fa 0x19743bd465f8702)) (q (w 0x1dc60a808907aa 0x3b9464b8b2511b6 0x289c50d831f195a 0xe04521876701b6) (w 0x39c203bc65f0d52 0x1dec32e870d1c1a 0xe065dd87490796 0x1de0a080770662))) (q (q (w 0x197e3b485d314cd 0xe4c45b88dd0ec9 0x213434f49418cbe 0x8fa3e7cd3b0f9e) (w 0x36c5134a4f81a6 0x9ce13987d294cf 0xc8632088c10641 0x184c2f08a6711d1)) (q (w 0x53412980688fa7 0x230625584050806 0xa6210cc2b90431 0x1d2008c0111afe) (w 0x26544d789c705fe 0x1ea03ac9dd1426 0x28da15ccd211a36 0x54408248bd917a)))) (q (q (q (w 0x102c1398404820b 0x24f462e807a84e7 0x26946fb89e6927b 0x24e649c89ea94cf) (w 0x2a665d08b7d13bd 0x3a558cc29173d 0x1de43be8709079e 0xb8c510470990f2)) (q (w 0x2b1603b898e90f3 0x287a49cc0771271 0x2c6e5158a350bc2 0x21404086070e5d) (w 0x3ae00a80ea8e5f 0x4ba00ac015025d 0x26c03d4017802e 0x2ae055807a8137))) (q (q (w 0x1ea097c2b700f5 0x13e403d40a5814a 0x29e053807a856f 0x1ea057c0af00f5) (w 0x32c03d412b8256 0x49e093807a8197 0x1ea091c12300f5 0xad4097407b819a)) (q (w 0x4be27b82b6819b 0x1e5215bc9350011 0x1a7410c44f98e06 0x1e5627a88d08d3b) (w 0xb2a0e4c1270391 0x1c0c19042cb85f6 0x23461588e5c8643 0x5a231bc6750c6d))))) (q (q (q (q (w 0x1bdc13741698dbe 0x28d42718a4284df 0x24d609787388def 0x181a32cc65903d6) (w 0x1eb471e4b259c1e 0x6f421747ad80b2 0x3632217c64f0c9a 0x17c467b4b3d886a)) (q (w 0xf2c18a840296bb 0x9940b28e0096cf 0xa8c1e58b1516ce 0x19423b84f082cb) (w 0x2cea132cea71a92 0xd9421a84f18a62 0x3c343be43659396 0x2cee07982bb15ba))) (q (q (w 0x2d9e32f8dcb1609 0x36c24fc49f13b9 0x2dbe2cf8b6d93a2 0x325b8c73f13b9) (w 0x14c42808749063a 0x1d1c2ad897f1396 0x23e2006c9d3139e 0x26c400686891dca)) (q (w 0x3d2006c9d30a02 0x2e40fac50903ea 0x2c140044b7381be 0x16c42ce89db13a2) (w 0xac45c2459d8b26 0x243c0db802d081a 0x2c34282440d9296 0x7d4059813b081a)))) (q (q (q (w 0xc145b9881d13ae 0x274c551897f0086 0x16744e78531086a 0x2dec3f1413b801a) (w 0x7540f581ff1212 0x37418982ab1556 0x25fc02183050276 0xa444e785311546)) (q (w 0x3440e89d71332 0x200a09dc43513a6 0x7d60ff845b03aa 0x20741a5813b1391) (w 0x3424189cb001a 0x2dbc58e89da8277 0x3600685930276 0x36006859516d9))) (q (q (w 0x192c2c1852312fd 0x266455b89c90f36 0x178438987470d12 0x276c4e58593139e) (w 0x274c06d89d10b32 0x103634088a08277 0x2d2c20682e91331 0x138c0c2862710ba)) (q (w 0x2fcc6a9445b8a6e 0x275417f89510b3b 0x2b4453289b11332 0x25fc22d89c9163a) (w 0x17844e5813b0ab2 0x1da43548361139e 0x27442cc89db0eca 0x344e6859301b6))))))) (q (q (q (q (q (q (w 0x363a09dc49f13a6 0x16645b6445b8ab2 0x275c4e9839113b6 0x17744ed413b8276) (w 0x16c6772813a893f 0x344e683fd0275 0x275c4d8849f0b62 0x266446189c90fda)) (q (w 0x273409d85550782 0x27342aa8aff001a 0x3aa006c13b001a 0xbb4555813b82e2) (w 0x14640978659093f 0x16c659083130556 0x137c39c864300f5 0xc145c748038556))) (q (q (w 0x2b344a2875c92a3 0x276c2f0861f10b2 0x9542e088dd13a2 0x145416a8e2b06c2) (w 0x273c29682ab001a 0x275c2aa89d309c6 0x145618989cb171a 0xc4c15581eb093d)) (q (w 0x2aac0b88ac2893f 0x1d7618982ab05da 0x127c09788030a3d 0x14566568aff0a2a) (w 0x38ac24f8483120d 0xc4c65682ab05aa 0xb54288880285ab 0xd8432f42d58a2a)))) (q (q (q (w 0x3421f87568a23 0xb544d889db0d7a 0x10fe56889990cea 0x10fe21f81cf13ad) (w 0x256430584d30ef5 0x1e44ee88410796 0x7f40ea88c313a6 0x21bc57a87eb1102)) (q (w 0xbfc59386ab1aa6 0x272c1a589990086 0x29944eb8ad113aa 0xb544d8843f0722) (w 0x272a1a5ccad12fe 0x27241c889d70a0a 0x1fac656897f0696 0x276c73182c2887f))) (q (q (w 0x272417d8159087e 0x26c4656897f0696 0x97c4ed443f85aa 0x272416a89b1001a) (w 0x12fc4e5425f8696 0x32b44bf800d13a6 0xe444eb834b1392 0x22ac431825f07fa)) (q (w 0x2c9c4cc8cad087e 0x190415c425f85aa 0xc74121825e8573 0x15543f6425f84be) (w 0x20745ad89b085ab 0xe444ed825f139a 0x2094286434b93a6 0x2ad44d880c3001a))))) (q (q (q (q (w 0x10fe12f89cd0d0a 0x97c4e6800d0a19 0x325466b89988a1b 0x29e45d789d50de2) (w 0x39bc354850d1076 0x30c4e9839113b6 0x27343428ab51362 0x272421f88a504be)) (q (w 0xd2e4bf89cb0696 0x18d44e4858f0595 0x362441f815911f2 0xd2c40e89b1139e) (w 0x2734006897f008e 0xb2e1c889db04be 0x276c006881d1ced 0x20944528a550722))) (q (q (w 0x97c4e68435012e 0x274c1c889db0d0a 0x272c165855b139e 0xc7459388fc8597) (w 0x3440e89b10e9e 0xb2c1c889db0d0a 0x1e421a5c1cf1392 0xd2c4bf82cb0d0a)) (q (w 0xd2e02380e48597 0xd4478282b50556 0xd944e743518d12 0x2734006879b13aa) (w 0x2cec16589d704be 0x16aa12fc9cf16e2 0x154a165c9610e52 0x206c17643658bbe)))) (q (q (q (w 0x2a40b58016887f 0x14340b580148a1b 0xefc57083850a1b 0x9a2101c203061a) (w 0x3a425a43858df2 0x163e1558e928a2b 0xf1e1e383c90035 0x215232fc6b31431)) (q (w 0x131404347918e7e 0xa14567872707ba 0x21e34280f30df2 0x197c35483910f22) (w 0xe443c88a1e81e7 0x3ce07986a9010e 0x319a32fc5590e8d 0x3ce3a9851501e6))) (q (q (w 0x19aa173c73505cd 0x162228ac68703ce 0x3252264c4cf0992 0xaec3bc47918d0e) (w 0x1fb242acc071037 0x35c2da48f98ab2 0x241e5f1875a91fb 0x26d24a2c3111b29)) (q (w 0x25664ce89df05ba 0x1df24bfc67b05b9 0x1834606499996ae 0x8d426a8ce50036) (w 0x2e04015812f0dde 0x16aa015c6410566 0x13565ce8ba50496 0x2682377c6891625)))))) (q (q (q (q (q (w 0x16439f88a51aae 0x1dbc1938c9f0d7a 0xaea4d8c89704be 0x17e24e4c6b50452) (w 0xe5c15349cb9ad6 0x27360c684050812 0x26d41b182fb1079 0x6a41ec98313be)) (q (w 0xf6c1ee82bb15ba 0xabc54349cf9396 0x29c3fc8c58855f 0x29e39c890907ea) (w 0x277a081c103021d 0x37b4492410f8cfe 0x1fe62ee89ae8cff 0x2d020a1c1430a19))) (q (q (w 0x68c51689258b3e 0x1fe452249d19496 0x26623fcca4b13e2 0xaac19649998576) (w 0x64c4b8872a865b 0x1d0e3a1803c8e57 0x1f0c22e852901e9 0xb1c3fe87ff104e)) (q (w 0x11b42b642c78a7e 0x1fdc53c87af1aa6 0x45c3d345298ffa 0x1e843d781d70ade) (w 0x333c6a9821f10ca 0x14a416183610706 0x1e2c41687831016 0x27bc46e823b16ca)))) (q (q (q (w 0x10cc28f85930f0a 0x337422284470852 0x14fc48988d3129e 0x2fc05b80b30bc2) (w 0x10c4f584e3058e 0x7bc46681c3190a 0x14444f741d79366 0x354c2a882c313d2)) (q (w 0x70c57a8acd15f2 0x10cc0cd812e8707 0x337422281d7051a 0xe0c3f188230402) (w 0x138c16380b7017e 0x36c4e789e513ce 0x10c4f186690a7e 0x234c4a789df021e))) (q (q (w 0x70c4c088cd1226 0x7bc64289eb1366 0x2fc0bd8278816f 0x1eaa05fc0f501ee) (w 0x3c2a087c5f30bee 0x2472002c0c7000a 0x1e7a063c5e10bd6 0x1c5c390823d04c6)) (q (w 0x66e687857c82f7 0x17e20ebc0db0281 0x9cc16942c79776 0x1b7c63443838736) (w 0x14a637886a08a23 0x5022bec3610659 0x17e642d85e519aa 0x6a23cfc6ad00f1))))) (q (q (q (q (w 0x295c5d541a99006 0x1e865bc8a391486 0x2d2c67e87770985 0x1e1445381b70386) (w 0x19bc47e85bd169a 0x28fc4d780091496 0x164c06d8a451406 0x1ddc0d18ce68eef)) (q (w 0x19bc5bc86d305d2 0x1dde2c980db0012 0x1ac45368ee31a49 0x21b457a8bcf1102) (w 0x202e2d685af09c6 0x202c74d81a919f9 0x292c4bb88fb1276 0x1b8417489af0012))) (q (q (w 0x36c5228a3f0dc6 0x149407a480b89ea 0x11745cf886703e6 0x2fac5f48b4b179e) (w 0x1e1445288a71152 0x2654021880b169a 0x2cc296855909c6 0x377428c8bf11442)) (q (w 0x19bc5bc84f511fa 0x2452586d301ae 0x280c51f82e9135e 0x14963bb80db148a) (w 0x127c715812f1005 0x6dc67e8313149e 0x68c546864f1d36 0x19bc5a68ce7114a)))) (q (q (q (w 0x1a244d78a4b0d5a 0x7d23bbca3f148a 0x10e45b087e31046 0x2d4c484807b0852) (w 0xaac189849f0b62 0x1fe4148830519fa 0x1b74461855513e2 0x10c5228a4b147e)) (q (w 0x280c510853f135e 0x127c78d41f5932a 0x173415583130873 0x34d20fac1f518fa) (w 0x14453c8361114e 0x29145098e3316aa 0x7d229fca3f1406 0x19bc3bb85931dca))) (q (q (w 0x149443c41f58d12 0x280c52586ad1b82 0x7d60fa8a3f148a 0xcac2ac80d509f9) (w 0x13f6059823e81ab 0x2eac0db8cbf105e 0x22845cf83a913ee 0x229c54688251696)) (q (w 0x12406a880d114a 0x30a420643a98522 0x26244c1855109c6 0x16c60db8ba68a4b) (w 0x2a343cb8bab1172 0x27dc2a888a51156 0xa441d48525020e 0x14962f388208753))))))))) (q (q (q (q (q (q (q (q (w 0x26046e68cd5199a 0x22a406a8be9179e 0x154427189e1114a 0x277c4a789130b72) (w 0xea602483a913ca 0x2b3401387b30139 0x153c441888117d6 0x103418281850086)) (q (w 0x27944fb898909c6 0x16a406a895f11c6 0x214c2cc85af0b5a 0x9e15e80490752) (w 0x166c2cb8d6f0ced 0x1f7c6d986150382 0x1e5c07889930a0a 0x3543f28be9179e))) (q (q (w 0x284444188891116 0x27bc2dc84e3081a 0x23dc4b98a2b1402 0x9e5bc8049004e) (w 0x3545e784bf12f5 0x7742a8899f1152 0x268c4ce899b0b32 0x9e0248027135a)) (q (w 0x1ed452c81790139 0x704228878b14da 0x2eac45084ef0753 0x2a345f58b4b0f2e) (w 0x10d445288a71156 0xa442258b4d0866 0x2282206c043060a 0x2d2c5d5864d0752)))) (q (q (q (w 0x22944538a8d17d6 0x2721d4c043060a 0x2a345f5864d08a2 0xebc32c8b9c813b) (w 0x1a244d2830507de 0x27404a43ef82f2 0x5e41f78815102e 0x1e2c53687b514b2)) (q (w 0x2e1c006837b055a 0x16942d183a91b36 0x10c20688530b3e 0x258c15e866f060a) (w 0xa44511892711ce 0x112a006c689134a 0x262c06a852f0b8a 0x26944fc89e7001a))) (q (q (w 0x1b843718027146a 0x2de434480490cde 0x9e3e98a1a801b 0x16644548bcf0c46) (w 0x28c40c2854f1872 0x290c4fe8a2713d6 0x2ac45e04095958a 0x16ec4e2409d92b2)) (q (w 0xa4404e837b9402 0x277c6ed89b2813b 0x27ba04ec09d13de 0x26ea1d4c9e50b32) (w 0xdec4ac85990b76 0x268204ec09d0752 0x30e44548bcf1b9a 0x26b44d1899d0b32))))) (q (q (q (q (w 0x17744de409d813a 0x27451a89a513ce 0x1a243378095001a 0x138c085400d96f2) (w 0x28944f48a2f0aa2 0x28e451e89fb134e 0x2de4344866f001a 0x2564e783fe801b)) (q (w 0x273c04a86df03e9 0x344e78141001a 0x2562aa8afa801b 0x1b045ae81810f51) (w 0x22a454681c1179e 0x17942a785f90f42 0x2de45f885991872 0x2764b588ef125e))) (q (q (w 0x10d457d85551419 0x42e74d864d1382 0x1d5c2cf88c31419 0x2740858a79114e) (w 0x2b144fe89a9144e 0x7d436f86eb0dd2 0x345bc86890cde 0x16643d7856e813b)) (q (w 0x45c4e78a310bce 0x42e36e826904be 0x1d7c0e083730f49 0x219444f8bab0d82) (w 0x1bb443e80730216 0x1b74134825f0ede 0x16644b588ef125e 0x1d7a039c9cf1462)))) (q (q (q (w 0x2b343e688730676 0x119c25e845d1046 0x42e2cc84d90bc6 0xcee0b98ac311a1) (w 0xf2c58a849f0efe 0xea6076837b864a 0x3a6c71e8abd10c9 0x87413683a91382)) (q (w 0x28c42a7810b00e6 0x9a412f89cf144e 0x1122039c0430dba 0x3354757840f0a4a) (w 0x117466e8ca71b9a 0x22944548be9179e 0x10c27185991782 0x9b617f8dc88217))) (q (q (w 0x3b458a849f0675 0x1de413689bd064a 0x273c344866f0216 0x26f2085c26904be) (w 0x14b42a78afb04da 0x9a412f810b139e 0x9b41bd89ba8217 0x1cc37086e30216)) (q (w 0x97c344866f01da 0x281a039c6dd04d2 0x288c4c481dd1942 0x2bec4be410b939e) (w 0x37345028ca11a06 0x1e1445481c3179e 0x42c2cc85510b72 0x140c296874a8217)))))) (q (q (q (q (q (w 0x17142d3886d1592 0x3284198852f1412 0x1cc562810b1316 0x3404e89cf16f2) (w 0x17840c3856e80e7 0x27cc4fa84370862 0x254c46b89171942 0x7041bd89cf13f2)) (q (w 0x354c5d589b50376 0x229444f8a8d0f5e 0x27e42cc85511682 0x19bc03989fd13ee) (w 0x9a412f89cf0d12 0x1ce36e800d013a 0x25ec0bd854f1b85 0x2d2c5e78ca10866))) (q (q (w 0x22a44cf87851682 0x7742718599114e 0x268c4ce89a50aa2 0x1cc46389431352) (w 0x1a24337809d139e 0x1ce00683e116f2 0x2a346a9837b1389 0x349a04ecca1135a)) (q (w 0x42e2a785e1026e 0x24dc47b86b1143e 0x32844c989ad12e6 0x216c44189cf146a) (w 0x1bdc2dc8a11013a 0x1b8437189cf146a 0x290c4d68a011d16 0x19bc36e80731456)))) (q (q (q (w 0x1ce0068b790d12 0x22a45e78dcd1431 0x31bc51781378eae 0x22a2136ca25139e) (w 0x16643ab85e514f6 0x1c8c2cf834c8677 0xcec5178afb0aaa 0x28944fd826d147e)) (q (w 0x9a41ff426d9472 0x26fc17f892104be 0x9b651c86dd04da 0x1c8c4df859f111d) (w 0x269c4fd8ca11d02 0x31bc09b433b9472 0x27ec51f833b17e2 0x282a09bca39144a))) (q (q (w 0x32846378a2f165a 0x9b44c68137139e 0x28e451e89fb134e 0x2de4344800d00e6) (w 0x32039c457001b 0x7d403986df03ae 0x29ba006c00d01b6 0xaac57583830792)) (q (w 0x804146810a80e7 0x21b44378bcf0fd6 0x271c6a981c305fe 0x192c4f8831900e6) (w 0x23ec49d80ed0086 0x26bc37186e112ee 0x271a09bca4509c6 0x2adc4f880d50b76))))) (q (q (q (q (w 0x178409b41f58ab2 0x284c0fa89951442 0x28b43378bf10b72 0x26bc024800d0012) (w 0x29143558a030d12 0x3b941fe4137947e 0xaac21c8b4e83eb 0x68c63e854b0626)) (q (w 0x3b944ca81f51426 0x1a2450186ab026e 0x343378a45147e 0x157457f8730826f) (w 0x26f2136c9cf0012 0x25f4148810708f2 0x270205bc0b708f2 0x2de05b89eb166a))) (q (q (w 0x265c25f84e11175 0x26a44cd89a512f6 0x27ac76b8b38820f 0x24bc477896b144e) (w 0x41c05b86ab1df2 0x11e44da40b784f6 0x2dc4fe899d13be 0x6a42c1859304f6)) (q (w 0x19bc5dc826d025e 0xebc2ef89cf0012 0x1dec1ea825f0796 0x4e46ce801b099e) (w 0x2de00686dd0ef2 0x2da083c0e102c1 0x70440740b78d12 0x2a345e7864f1992)))) (q (q (q (w 0x228437188831112 0x30f4505899f13c2 0x138c4e78cbf187e 0x1b743bc85df0cde) (w 0x3c6c4de41618d12 0x17143558479169e 0x269451789e71412 0x15b42f682788383)) (q (w 0x1ebc64c88591a2e 0x141c41a883b157e 0x16544da89090166 0x277c4f986e308f2) (w 0x235c4a989fb133a 0x1de42ef8161122e 0x32fc34481c10dba 0x281a0b0c66f139e))) (q (q (w 0x27dc4d189e503d2 0x1aac2dc41e9944a 0x27d450c89a1140a 0xb9c0e081e902c2) (w 0x32b465f86891772 0x133c05b8077063e 0xf5400d825f095e 0x243378d9d0796)) (q (w 0x4e43bd8779139e 0x3636e8137001a 0x237401a825301b1 0x3662ca8a92816f) (w 0x2bd455f860f0ca1 0x14840818d0a826f 0x17242878dd107fa 0x32081c5550e96))))))) (q (q (q (q (q (q (w 0x1b7c72a4161912e 0x1ea006c00d02c2 0x3bba0b0c6430c8a 0x19aa0e0ca0d0b2a) (w 0x273c30384cf05c2 0x1dec3bc87490272 0x291436e800d0273 0x8643a1426d8c3a)) (q (w 0xb9e006805285c3 0x1914321807b0ccd 0x18746e0433b8e6a 0xdee61f8a2c869b) (w 0x138c509834d0012 0x280c5f88a2104da 0x93c6fe434d8c3a 0xc74594873505da))) (q (q (w 0xe0e6b686ef03ce 0x3436e8427008e 0x33f21a6c34d05ce 0x280c4d78a3f0b76) (w 0xd34107826d0c3a 0x187400689f117e2 0x2cc5c5426d85ce 0x2f3c07c8cdd097e)) (q (w 0x153c27187c303e2 0xc140218681030a 0x3409c826c869b 0xcec49a426d8dba) (w 0xea618982ab093e 0x3fc5a443ef937a 0x79c1c1855d0e6a 0x278a1ffc3c10dde)))) (q (q (q (w 0x77e4fa898703be 0x27d450f88691409 0x1de447f877a881b 0x36c0048a4a881f) (w 0x20430382248863 0x2ad457e4225810a 0x83c1c18c7c8873 0x3c1431680470872)) (q (w 0x9b44e7800d0dba 0x83c4e3400d8c3a 0x19bc155853e8873 0x389471c8ab5064a) (w 0x1d5c2cf8a2d007a 0x291435687530a02 0x30c21c4449947e 0xb042e68f05132a))) (q (q (w 0x2a8c4ca42c18a02 0x16845b287830172 0x86c10f848908d2 0x2b2454d8c690a06) (w 0x21944368b4f10e2 0x24ec5aa843504fe 0x1aac280897711f6 0x28fc501824d04be)) (q (w 0x152c6d840b98cde 0x10e6772899484ff 0x2e44e38a0304fe 0x28fc522800d0d56) (w 0x292c51682c10cde 0x280a05cc4490862 0x29140068a370d2e 0x271a05cc0b9147e))))) (q (q (q (q (w 0xd3444442c18d5e 0x27c43408ab90863 0x197c4ca8a030893 0x4bc24f82c08897) (w 0x29144d7865f0896 0x131a160c9f1146e 0xc741c18b2904ea 0x14c1608427008e)) (q (w 0x288213aca3f001a 0x86c10e84670216 0x2a6c634825f132a 0x21cc5e7824d01aa) (w 0x16ec4408889138e 0x28fc00689f11572 0x28b44bb88fb1276 0x1244d7866f0012))) (q (q (w 0x9d450184e30d12 0x1ca160ca37148a 0x2a346a989c7064a 0x284c65089af148a) (w 0x59c29981948707 0xc941cd84030816 0x38406f8a5a82cf 0x7f40d08a2101bf)) (q (w 0x21bc3e187eb017e 0xbfc6a981c310da 0xa1c1468167138e 0x1c6c23484670506) (w 0x21d44418a9b18d2 0x26542a780430706 0x138c35582c11942 0x19bc34489af1406)))) (q (q (q (w 0x28fc522800d04ea 0x284c4bb88fb1276 0x2fe0048a2d146e 0x14640e880d70ea1) (w 0x28b42c984f51832 0x28dc3698551169a 0x28fc52280bf1496 0x65605c8a130ab2)) (q (w 0x10a41928c37073d 0x2a346a9864d138e 0x11245d088831102 0x280c33a84f50d5a) (w 0x154451682e9135e 0x292c51b8a13001a 0x28fc52280b9017e 0xff40cac195132a))) (q (q (w 0x155429180b91426 0x6860ca80b91426 0xb344f88479135d 0x40c1fe825f1942) (w 0x6542aa81a1138e 0x28fc52280b91426 0x310446189f08343 0x2e45098195138e)) (q (w 0x6845258a3f148a 0x9d61898b5283a3 0x26bc1ad86751102 0x74471282ad001a) (w 0x27c45228a3f0d56 0x2bec55681a11496 0x2e450981950aaa 0x2df44f840b983a2)))))) (q (q (q (q (q (w 0x2e8451b4195948a 0x32242b741a1948a 0x1ebc51b80bf0b2a 0x25dc10f8187113e) (w 0x31a4234893b08ca 0x2a6c10d8009145a 0x2e44538877148a 0x93412f800d147e)) (q (w 0x7d450940bf91f6 0x2a3405f8a0316aa 0x28fc52280b9114a 0x25604a81a2817f) (w 0x31b404a81a11405 0x19d405f8a4b032a 0x3424189af0d56 0x22945468a3f148a))) (q (q (w 0x25605c88a71696 0x229405fca8d1aa5 0x271c51f8a450172 0xba44d74095812a) (w 0xf4400d4095812a 0x120205cc35707a6 0x65635086a5099a 0x24f411a88c514d5)) (q (w 0x5b400a41a1855a 0xab449e88ed0342 0x8cc383844082db 0x1fe40c683c28343) (w 0x94c27b838f138e 0x6c42684a90db6 0x110432087050d4a 0x74604a81a11a76)))) (q (q (q (w 0x6c3fc818d080d 0x1c144e3834f0692 0x19043e7838f0e72 0x25411a812f048e) (w 0x2543a981a103a2 0xf44e8418d8e26 0x1a043a9818d1426 0x1fe20c6ca03135e)) (q (w 0x15543a981a1956e 0x30c41b080b883a3 0x24f44f882350522 0x7444e382ad15f6) (w 0x280c4d786810aaa 0x74636e8713012a 0x284c01e897912e9 0x1c1451081d103eb))) (q (q (w 0x1c4c50180950c82 0x1d4c0d089c683a3 0x1b6c0ca41a18aaa 0x31740328063046a) (w 0x684156816d127a 0x74404a87530b6a 0x6343208a2103ea 0x5b63898a03012a)) (q (w 0x230c3fc8aff138d 0x6362aa87130ea6 0x6dc5d283ab047d 0xc244e383750dba) (w 0x37644f887f906d2 0x25432081a304be 0x1a0435e816d031a 0x1c4c3a98a03135e))))) (q (q (q (q (w 0xaac24f80a68343 0x68403a80a78626 0x2540b6818d0c82 0x10e203ac7130d7a) (w 0x322c3fe8ad70a0a 0x97c4f889c70386 0x292c00980610982 0x25450189af00ea)) (q (w 0x207463e40758e26 0x1fb42ad8075148a 0x291416a8075148a 0xc1407b407580ea) (w 0xdbc548416d830a 0x6861928b8c831b 0x271a0c6c18d04bd 0x22943ad41d19596))) (q (q (w 0x20744e3837903a2 0x1d41c88a4b117a 0x1af441b822e83a3 0x27c450985a90346) (w 0x280c52284e30d02 0x2a5c06541f5946e 0xaac12484d51212 0x1a845dc8d111d4a)) (q (w 0x1aa436e8443138e 0x130c573892d1916 0x2d2c413815904be 0x28b441d883f007a) (w 0x284c0d18c3f1822 0x190452284e30d02 0x14dc18f81f51496 0x1d451b8a031442)))) (q (q (q (w 0x27c40e88095135e 0x139c4e341a3995a 0x26bc3b6826506c2 0x271a117ca131406) (w 0x220c44080410c7e 0x1063408a131142 0x1aa409e843d045d 0x164c402803d0082)) (q (w 0x26bc0fa8a4b0346 0x25418f8a210a6e 0x27c40e88a4509c6 0x1d451b8a03195a) (w 0x68e15b837a8083 0x138c0d188bd167d 0x28845018a37148a 0x10452f81a39426))) (q (q (w 0xd32020c075195a 0x141432587e91a5e 0xe445328a4513e2 0x10c426141d1946e) (w 0x280c51b89af13e2 0x70c436864e83eb 0x2394170422f8d7a 0x117421484430c82)) (q (w 0x97c11781f108be 0x138c35e892105c6 0x10c51b8537148a 0x2532117ca4b05fe) (w 0x9ac3f1423f8886 0x1a144b081d503fa 0x265417f8a030086 0x8bc4d781c30082)))))))) (q (q (q (q (q (q (w 0x288403a81c303a2 0x26bc55d8041132a 0x1cac35042479406 0x190434286f100a6) (w 0x117426b82470d52 0x10c51b853703e2 0x70c0e8822f047e 0x1d402089951576)) (q (w 0x8fe5018a21135e 0x7f40ea868512c1 0x744117823f0fd2 0x288403a8abb0386) (w 0x265417f8a030086 0x13720e8c9af0082 0xa2c3d38b650a4e 0x381c45c80e104c2))) (q (q (w 0x2f3c3cb816d0bd2 0x229445488ab17d6 0x27c40c2837914c2 0x14dc4bb88fb1276) (w 0x26bc17f8043146e 0x56407e81cf1496 0x3cc0e18e9b10de 0x28fc1c88a4b1576)) (q (w 0x1d451081d1012a 0x1044ca82ff1406 0x10415e8c7d135e 0x1aa469d826481c3) (w 0x34bc2df81f50b12 0x27c432585df0d02 0x280c4d78a37148a 0x3f432080a681fb)))) (q (q (q (w 0x291404a864b1912 0x280c4d78391049a 0x1044ca8075146e 0x3f64f880e1138e) (w 0x284c45e881d167d 0x34bc0fa41d1946e 0x2074522864b0d7a 0x28dc4d78abb03a2)) (q (w 0x271c02089951406 0x3f452589f101c2 0x1b74488404180ea 0x3f62c985bd0f7e) (w 0x3f41a98c370159 0x1ce41c782b108fe 0x292c35e82e309ea 0x29142718a2114ca))) (q (q (w 0x2543208a371406 0x2e340d18325171a 0x1d40208abb064a 0x10607089c7135e) (w 0x1ce203ac2190e71 0xf1c051409580fe 0x6432481948147 0x3a1473a82ee81c3)) (q (w 0x48423f80b081fb 0x2c603f8153029e 0x1622090cec50ec9 0x29d20a7cd150c0e) (w 0x656155830d0f2a 0x1020d1c12b06b9 0x36c49141d185d2 0x8be320835083eb))))) (q (q (q (q (w 0x3c0c03b86bd17a5 0x256a11fc6891dfe 0x15640c842478e7e 0x2c345832f0546) (w 0x273c58489628017 0x2b3412389771122 0x1dbc35e81408323 0x9865668a61048f)) (q (w 0x98407986410a51 0xed43548e3d042e 0x9863e28acd14c2 0xaf44868cd1070d) (w 0x9961b782c51552 0x277c4f18b3d1301 0x8fc4c0426b8ab6 0xb1448680c31336))) (q (q (w 0x1a14135874f05ee 0x17644f08ae913d6 0xdbc3a982bd066e 0x98457c8acd157e) (w 0xcbc1988264847f 0x34c44d4426b85ee 0xa2e3428689158a 0x2be4135836f0e92)) (q (w 0x9ae11f8acd15d2 0x261413282ff133d 0x1a1478186350583 0x2b3415e8ae9141a) (w 0x8fe135823f15f2 0x1a14135c2cb0d41 0x30cc50686410de2 0xcdc02c86a915d2)))) (q (q (q (w 0x8fc566836f0ea6 0x1aa4378826a857b 0x1d4c19b80591866 0x2ba4145823f06de) (w 0xdbc57c82bd159a 0x1d4c73d8bd484d7 0x9ac3208c328517 0x2ba4145836f0ea6)) (q (w 0x289a11fcacd047e 0x2ba4518811b03ae 0x38f20ebcacd06de 0x47403883b90446) (w 0x1f2c1338d1b0136 0x6f43d2878b0fde 0x46c0c887c50046 0xdfc34784951886))) (q (q (w 0x164c09e823f09ea 0x164354836f0eb6 0x8dc220409b959a 0x2dfc68a84d30202) (w 0x39440328067029e 0x35c21d8d3b04de 0x26c16480b30a3e 0x2be419b84f5027a)) (q (w 0x164c35481d7047e 0x164079836f0eb6 0x320c4d14065959a 0xb0c164800505fe) (w 0x14043e28af906de 0x70c00589a2800b 0x1fbc3da8005036e 0x238c4f287a50f16)))))) (q (q (q (q (w 0x9840c8837f00ca 0x310c08d81d7047e 0x1a3c1b7875b092a 0x16566805901e6) (w 0x6dc0e1800b1349 0x196656898a8017 0x320c4d2409b85fe 0x279c00582c30136)) (q (w 0x2be41b781d7000a 0x8fa002c23f04c2 0x27aa005c00505aa 0x2c1308acd15d2) (w 0x2c461823e8017 0x2042fe4005800a 0xa9c6e9800b810a 0x2c24513409b880e))) (q (q (w 0x42447f40d79462 0x10664180408203 0x2b340208ae91489 0x10606d8005800a) (w 0x85c35184cb096d 0x1dec1d781751c7a 0x4264e787bb0de6 0x1aa408486bd01ad)) (q (w 0x3cc02089cf0f8a 0x160028acd00b2 0xdbc3ad80e9190d 0x10606d8005159a) (w 0x28a206bc21f0d29 0xf3440d411b81d2 0x23cc52d411d8ef6 0x1bcc33f413d9266)))) (q (q (q (w 0x1640798041029f 0x1c3476e4041959a 0x29020ebc2c7023a 0x10400280590d7a) (w 0x2ba2020c0e9159a 0x146d24059959a 0x179c2b840418082 0x20b43d3846d0226)) (q (w 0x8f40bd81d90fe6 0x6c23d869e8227 0x19740f581ed0196 0x904178417b8c82) (w 0x2ada0ecc6410cda 0xfa449f894f01f6 0x20ac3d1879701ee 0x3740ec844308ba))) (q (q (w 0xd841d7817105ae 0x2e945ce83131556 0x22c04680910556 0x2446b140dd811e) (w 0x6dc06e40fb811e 0x25bc4a9866f19e2 0x1b746a740dd81d2 0x220c22e84430cda)) (w 0x3743f487e503e2 0x19bc320808b0122 0x25bc4a9868512d6 0xdd81d2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5608350678745258303493),(1,139101912703165),(2,1878137942200246325),(3,14647012050793696116740),(4,139104932937947),(5,1148548761897124015),(6,136905305702511),(7,136903023509662),(8,8670987641422529978526),(9,139103993340091),(10,981874339568910491),(11,981891931754954907),(13,13825851550),(14,12953542825),(15,1477237858288304145),(19,131948912320607),(20,17114685630),(21,129758144405691),(22,188186834760201105790816354310),(23,29319808815912930834153497),(26,15906611389),(28,9335124487216131956941),(29,8855491120847215312981),(30,136903896236219),(31,128650444644424),(32,229256563482677),(34,127558516334631),(35,1245321),(36,1376393),(40,465521072037528308901147746377),(41,16712007873),(42,16711491737),(43,589330490434425815846331203746),(44,1878069771674017845),(45,7859128224800700661913),(46,25692219556204164505796614),(47,170159961037242174438517758557714381144096),(48,139103993340097),(50,1121519466812538904),(52,13691617436),(57,626470203692589937766618693784),(58,124258908389563),(59,136905305038960),(60,911162256478263255050549272617),(61,959373385405841557),(62,1067470222628659369),(63,14698569890),(67,140204444623084),(68,140200283406502),(73,93393688858189271782424601),(74,124259512238242),(75,12544348973408069525572),(76,1148524019999719590),(77,5172608727857000138057481165537440),(78,573077880149009802864502163309682737684587),(80,1909540537132810259),(81,75263454618345557233827992),(82,106663500800149),(83,9187496478783523061912),(84,106663500800151),(85,116011497177239),(86,8117553791813754970268),(87,116011497177243),(88,4766908531723662293540040319647894),(91,626469296998351343528028078232),(92,927844889882149034),(95,1896077572711030825),(96,17114685633),(99,864744461145137216),(100,309519165960682801667727089737),(101,873797844385079445),(102,1589427),(106,75263897371727973898723464),(107,13355929156954310008867),(108,12544866895612225478741),(109,2089179),(110,581902245071590281955286261777),(111,14456936645532034035208933836733857796),(112,8707921668563799457955),(113,1252047977422446613),(114,1121495274604478600),(116,121),(117,89620802109591),(119,855787295844245658),(120,623989486730036490396014354526),(121,15704498285),(125,1657393389933232145),(126,927845989192450201),(128,127558517252287),(129,1139547610023633083),(130,66799940656189649328455816),(131,8782516118614831367528893548584985),(132,777503422584612867487606202421),(133,263407994023348316399472392850736427752582140523495428),(135,119687161433097691044380678),(136,14094344355),(137,681862074672076015379609822701527536042777823686778189909584451021152671131287556),(141,16644784218),(142,140203706294465),(144,139103993299131),(145,873801142919995547),(147,873801142920011931),(149,986394983572717723),(150,136353669906501),(151,14295916706),(152,76472601789873624123146395),(153,96717644530285398955630619),(155,126037305911852929643094084),(156,140204444598504),(157,105014300442775),(158,5030334710891531416292169246457872),(159,130869614444426742494085140),(160,17047617648),(161,119857170538645),(164,594269556464583466424762343573),(165,554655475281238276121382076568),(167,140203907703009),(171,75262569062031781549850772),(172,3547445),(174,136895170871320),(176,124808865423509),(177,102266595188891),(178,77077913339988569442558104),(179,76473745578086434208088216),(180,38387564218860326925877289),(182,693275741697858322191322628104),(189,584378731531599830917431107733),(192,106389051217826065684865049),(195,15121510078609214046209153087049875460),(198,75262495022806620793380884),(200,1878069768050090001),(201,127558516859051),(202,1058466321908801688),(203,139104932602043),(204,9408816864274932793496),(205,623979815249778180857485525141),(206,1071985917756432559),(208,136905372475573),(209,66195846807381092850811042),(212,1121513419297956008),(214,855787295844130979),(216,103915862737067),(220,140203706147015),(223,130857723322538),(224,39881140219808647119026749286808035419),(228,8633950029289935356063),(229,103366241132713),(230,94569275629730),(231,16712081601),(232,17047691390),(233,139100301885605),(235,1148554259522396280),(236,8670861528536725110942),(237,1148524020200947862),(238,563012082338537545),(239,871567821704568374227588808790),(242,1121509569463656606),(244,4746623653191772050970030331666522),(248,3514697),(250,17113497607),(251,563000535318700073),(252,89464679908407982143356964),(257,119859720970421),(258,72846562326909969168187560),(260,1085497267535339696),(261,15533293485345435484245),(262,16644735045),(263,16712007861),(266,8892204443022864564393),(268,13020651699),(272,11585118262331840045082),(274,140202766459055),(275,5111761502371734968487073197613242),(276,17114292399),(279,136904970084521),(280,311984466314865308045613858822),(288,131407411396759),(289,16711614633),(290,128452353101016640017219620),(291,131949919182957),(292,11476992165),(294,139104932552885),(299,130303403532450),(303,16711630906),(306,762635143467024449317326225461),(308,140203706032315),(310,1121528264315895919),(312,70729171052474814881349786),(313,72542670466868098660343968),(314,126039703988623196298240104),(316,17780270328602092265278209970992627716),(317,594281949282436116277812346974),(318,140203504746662),(319,3984965141016653242393),(322,17114734814),(324,111225344864161882050142255),(329,93393688966275664114425881),(330,132506923385002),(331,524944611295133356796301525076),(332,1058470170803429546),(333,10403119255),(334,8117526774614708134039),(335,104465752645785),(336,128107803214021),(338,864788446912544936),(340,594281343638898662748470952072),(343,119860995989667),(344,13020602547),(347,139104932815041),(348,129207314825410),(349,140202833862830),(351,13023910283277224247344),(352,762635143467024449319003971637),(355,140202833617086),(359,1148520721666089123),(360,1067482319874113739),(362,136905372737749),(366,4612172464366111072297),(367,594281948839714265106926649428),(370,815243352714961044),(371,1121528264315641967),(372,2039977),(382,17114734817),(385,140200350539803),(388,309519166034519324153791078441),(397,855776849074315417),(400,1148547111153352890),(401,869294245160394905),(403,17047715964),(404,1022434226019434677),(406,136901815607444),(409,846779545894019226),(410,140203504943294),(413,1022434225750974632),(419,107603031584937826648236068),(421,1121495274604478616),(426,855786745685713044),(434,1058466873409560671),(442,4612172464366312456228),(448,1148554807130652825),(450,140203907358907),(451,954862088324022309),(453,139104060088493),(455,124258908332213),(456,16980582641),(458,8670969634170376511647),(467,1135012671898730676),(468,1121513417351692440),(477,8634067138824910356628),(478,8781713157805590405283),(480,16711876777),(498,101167016517782),(499,7464206541237527701206335371026465),(502,96717644530288698296041501),(503,75263897371714777812566068),(505,68311909709049317496742046),(506,7822369847941442863256),(508,2292184664666226742820971223621673),(509,29319808815912930834194457),(510,1139547610023633048),(511,616566683894991392009073721513),(512,1878069771338784859),(518,9298113838399198265430),(519,1148548762434289870),(521,1914070528260866115),(522,128108340142277),(523,1008922873287139412),(531,136903493230745),(534,254426609642326730393683722865885989214686525366779908),(535,534983033636285438063211416663413510684676),(536,7484736569676976889251633173962777),(541,13691822274),(543,1044959370713383078),(546,99135754527531524776550408),(547,99135754568063921825587208),(550,13826056386),(553,96718677547956825762406441),(556,4612172441275964235802),(557,75263639117312591165358229),(561,7084306412610454552629),(565,1486237360290619461),(569,136355549347945),(572,4169446081556575068201),(574,864790095777169465),(577,16711590057),(578,71335294344907292147138732),(582,12416393256),(584,195720049827917),(585,136350650007592),(587,128452353245149422426865732),(588,15034097867),(589,16644964464),(591,136901345697944),(592,3925084978690034160298185371127303414810198020),(593,954862088324579414),(595,579413369261873683508017430679),(601,55834228730646468823265333871926345736),(602,1135043461243666541),(605,9408686257138100912280),(608,139103993340085),(612,990912328639307975),(621,2292152470062705267505270049783812),(623,1720483),(626,12396644407632502292552),(629,16644964457),(630,596759038582118532717619822760),(631,96718677547953526690521113),(632,13171389647628798599236),(633,623994323982949552891488075886),(636,140203572158666),(637,106389051217824415880847389),(638,99516809420821),(639,139104060448955),(646,119857237680279),(648,1630372891680661578),(649,67405768890801585246396594),(650,132507124678825),(651,123709890977964),(663,1135030266031145053),(666,10201276501),(668,136354475475033),(670,102266259726501),(672,139104060448981),(674,139104395632813),(675,123159530635353),(676,139104060448949),(678,16644833369),(680,1711436585461620827),(681,1058467972988494019),(688,1711436585126027349),(699,9150449850652828827709),(700,41210936123060651407057474781035978856),(701,76170481055981100927983769),(702,136901345574973),(703,1040456),(705,76473413581743947855118516),(706,139104060186805),(707,72544183117894342329352278),(709,10921283231934937759761),(710,9408686257138100986029),(711,927847638459916438),(718,34156102277591815554408484),(723,13135162773049664241760),(725,102266125508775),(728,136901344862245),(729,1080987070098997329),(731,140204444131503),(733,34156102444234348421357609),(736,121510733455532),(737,1135019818925662388),(738,123159530176581),(741,123709890928812),(743,139103993340092),(746,1135030266232520916),(747,9335061427474560155804),(750,563012080190791721),(768,140203907621057),(770,16643924073),(771,123160269275294),(772,139653010940122),(773,123160269275287),(774,842270998262964375),(776,140200350539946),(779,864774697848995873),(782,131957099847791),(788,127558517153958),(789,12885942336),(792,1896048432230342697),(794,9187564039925564604585),(795,4169446081556575019049),(796,762638771867976949219611312224),(798,231454446256164),(805,34155733495842075348115481),(812,128107400282279),(815,136904768659609),(819,8375650571313321672852),(820,17047224384),(824,234972470026251241507785255614542907455784168672247812),(828,579423041849166354041236054175),(830,1053964920901877919),(831,17114710241),(833,1058450378587398298),(843,4169459615447751761993),(844,10201587736),(845,17046896664),(846,8707921670763829485747),(855,4169459615445604016169),(858,17114579131),(864,1603350193800585289),(871,139104395894965),(872,954862088324579455),(873,138554573168874),(874,71939757254703061325463722),(876,18776927656597554358921924727409786884),(890,132507192090782),(891,9298240000213807407177),(894,16175194270),(896,38386973733881190879141913),(900,1148554809949536449),(901,140203773485214),(904,101167016517655),(906,16644472884),(914,67103463590368790980288686),(916,8892402629447505428653),(918,8892402629995650326701),(919,140203504959663),(925,16913465468),(926,14020088505352482988091),(929,1121520566727565490),(938,1896077572711293001),(942,1121503521747026072),(944,38883326631041368797586903806549434427),(945,16711835817),(949,1139540462862344373),(961,14351864145614343290884),(963,14499438098204019703812),(964,3383639),(966,1058467972921188506),(967,563010433741979690),(968,1085498367919268009),(969,3136275288292529184809),(970,986404329220382872),(971,3547457),(972,3449175),(973,140203504959674),(974,53173988189125156632816830249959915576),(975,911162256921007630817715363881),(977,3547417),(979,14351918195407746891782),(981,14610172612439680614406),(982,4612172441275964235818),(983,3383643),(984,76171477301774766407581764),(987,3252503),(988,16712007849),(989,140203907703006),(991,37783101322573159686963280),(992,16712007737),(994,3416379),(995,113262651154601),(996,136904969699497),(998,3416411),(999,76171182144862937690054853),(1000,140203706269889),(1002,4169401059855831834697),(1003,116558433656856),(1004,93095331755526077289029685),(1005,12752167081),(1006,1603340298195738669),(1007,871585958838989502427423539292),(1008,102764893457846123763245096),(1010,3449129),(1011,871577494587040455893816377430),(1014,16712081624),(1016,140201558532270),(1018,37783101322573159686864956),(1021,3449141),(1024,1148524020402397338),(1028,309519166034519324155938824265),(1038,16712081589),(1039,138546787295301),(1042,3449173),(1043,3481929),(1044,139101174407316),(1046,3187019),(1052,4612172457770585071684),(1054,475423382355693261282007908411),(1056,17114579137),(1058,139103053766828),(1061,1135035763588440154),(1063,3121499),(1065,1008926177526521949),(1066,1148550412104376507),(1067,2892123),(1071,119860996235427),(1072,15033426016),(1076,4612194975768721924169),(1077,4612122917623384416297),(1080,3383659),(1081,3416427),(1083,3481963),(1085,9298167940976811278509),(1090,3023201),(1091,1121520016971964564),(1094,140201558548671),(1095,37783101241495719929880617),(1097,129758144454863),(1098,1148479484744908864),(1099,16107167856),(1100,626470204061664449523036463285),(1101,1135019818925662394),(1102,1076482920313839767),(1104,111225344855152482161532969),(1105,12080996517),(1110,3383679),(1111,12544920945404488122453),(1113,16107503721),(1114,1603340847951487017),(1115,1139541013624758459),(1119,139104127639708),(1120,8744752092571600650424),(1121,136904298897601),(1122,8781708649255677542556),(1124,139104396091548),(1127,139104395894972),(1128,7158165462447820128407),(1130,132507057873052),(1132,139103322218668),(1133,9335115473969026334924),(1134,139103053717676),(1136,9335124487216131694765),(1140,1144046261780742239),(1141,579387977797812130688010534940),(1142,1071985916682657955),(1144,139103993299137),(1146,9372026984762365821119),(1148,136905372639385),(1152,1387144423384981545),(1153,139103322153133),(1155,37782326356634788933599264),(1156,6789217068525479542932),(1158,11363757331797856657449),(1160,76171182144862937689981130),(1162,4612100382582213353508),(1164,8670969634170376544442),(1168,4612194957624632320041),(1170,4612194982365993017412),(1172,14020606462196490149980),(1173,11363577188362316185625),(1174,12101573072443377524806),(1176,11364333881060846116900),(1178,124259109585058),(1180,623997044287548750772053639280),(1182,8670987645269411512482),(1184,139103993241787),(1186,959370086871089305),(1188,954855490180530229),(1192,732894659248564759864371519496),(1194,12986944727088997507152),(1196,58035080926042199948066888),(1198,129207314768071),(1200,132506923630758),(1202,1144050659827318879),(1203,8855193843688383619125),(1204,563012082002894916),(1206,4169401061505434820681),(1210,4612194975768654815305),(1215,4612172447323680841769),(1228,1148541613863559342),(1240,76171514195236522594467967),(1252,17114603707),(1253,17114603710),(1254,4868335436231760710786761140535455),(1255,2089185),(1318,4612172460519766843466),(1319,117110136406169),(1320,1044943977550520470),(1321,58033051441885882312204330),(1324,14462598659850004201478),(1326,1715941283191259221),(1327,136905372475545),(1329,1711436585461358645),(1330,139103993241793),(1331,37222278520607181863238341085889298485),(1332,16175161513),(1334,14499483139698522718212),(1336,139101912670389),(1337,37222805972195599452026996823521927188),(1338,15772303538),(1339,4612172457220829257748),(1340,3481957),(1342,1387190602604912676),(1343,8264952076524132671509),(1344,869298094323679396),(1345,140203772985502),(1346,140203907596495),(1348,16980222155),(1349,119860996038819),(1350,3449189),(1351,121510666264775),(1352,4612100382582213353492),(1354,1630371791967707210),(1356,911181901522841000524118761513),(1357,1630365194897940522),(1358,1071985917487964323),(1359,67706044436820298564018201),(1360,139104396075228),(1362,623992812530671267157087068330),(1363,1144028117692047546),(1364,11363757331797856657444),(1365,136901345722518),(1366,136903694655657),(1367,67103500542403732950991004),(1369,96718677764131257546375213),(1370,136904768495797),(1371,16711876801),(1374,3383611),(1375,3416405),(1376,1148550412104220859),(1377,107212988154007),(1378,136905304703000),(1379,1607833451187699732),(1380,3514709),(1382,3416445),(1383,17114734782),(1384,16711688361),(1385,8117540287063797637315),(1386,15570616483),(1387,3481897),(1388,1711436584052072507),(1389,136901949825174),(1390,17114579151),(1391,72542670466868098928804000),(1392,106115422945430),(1393,58488323967009384977272709015541391385),(1394,131406673731742),(1395,111225344864155832655814697),(1398,98962556837940),(1399,1139530566318252226),(1400,972894631594852509),(1401,2292184661341127278006236992774185),(1402,3416421),(1403,999919527893114955),(1404,3416373),(1405,136903694753973),(1408,932356736383549611),(1409,119860459299015),(1410,139103993299125),(1411,12148088982),(1413,2924841),(1415,140200350539930),(1416,186931204521989),(1417,130857454813353),(1418,140200686035094),(1419,1148541065248620702),(1420,106114818760857),(1421,1135030266030424159),(1422,139102986444981),(1423,54406347864620273301463081),(1424,136904768684213),(1425,15772303541),(1426,9187482968536074616990),(1429,1044941228234580104),(1431,999919528095088794),(1432,106389051217826615239647257),(1433,14093884489946221781051),(1434,3984825518432148955177),(1435,3984965141015310966809),(1440,563012082808356932),(1441,96718234826099057001693231),(1442,1711436584052072501),(1443,139103993290933),(1445,3481969),(1448,990912328840634522),(1450,1603343596932210761),(1452,106389051217824415880568857),(1455,140200686010537),(1456,15235383493),(1457,17114710209),(1458,14315015698961427202052),(1459,139103993241781),(1460,71939794188730202729169068),(1461,990912328102305951),(1468,138554573144173),(1470,111225344864161882050142249),(1472,15168323771),(1475,208915598762044),(1476,106389051217826615440973849),(1478,16712081592),(1479,732894659248564768110910160904),(1480,1711436585126076501),(1481,1603340847951749193),(1483,195720318353413),(1485,14056927951404959334480),(1486,136901949825190),(1487,111225344855152483302449200),(1488,111225344864161882050404425),(1489,3837337146881521254436),(1490,136901815607460),(1491,136901345706045),(1493,1603350194002133028),(1494,9335124487216131555484),(1497,1531274456747122761),(1498,314474552895283151809292992537),(1499,15570878627),(1501,17114341551),(1503,61150978808562874863023971386710753328),(1504,1711436585461702748),(1505,1603340847951552553),(1506,17114316911),(1511,3514721),(1512,112162871140533),(1513,14020390286112150356027),(1514,1711436584052023349),(1515,1121502422839460000),(1516,9408767323580660957334),(1520,17114685662),(1522,562164749229097569010686127702842412154884),(1524,3449161),(1525,3449113),(1535,31435465907253422452023337),(1536,1531277205794627657),(1537,1139541013625012405),(1539,140203907309743),(1541,114856808354493030586097756),(1542,12752019606),(1549,1076488965346123938),(1550,11363487116369768685587),(1552,131957302050973),(1554,13577312605488510672937),(1558,37783101322573159686701104),(1559,136901949874345),(1560,4612194985665400111152),(1561,114857251076368393546211388),(1562,1058450378654703779),(1564,1711436585126076507),(1565,4612172464366312497211),(1566,1053958868621434964),(1567,3579078225700204445769),(1571,1441187619047669777),(1573,9335137999664885350570),(1574,8154316667875466035357),(1575,869299194036461723),(1577,1085495068512084144),(1580,954870333856481429),(1582,129206912049330),(1588,1630365194897940554),(1593,11584848044704527540250),(1595,869297544769192102),(1597,1148533917349298342),(1601,16712081577),(1603,9150593986731625611357),(1604,139653010899039),(1605,1387144423317872681),(1606,14094393507),(1607,1008926177526276180),(1611,16712007833),(1612,15680214383551335211049),(1613,14228119636),(1614,17047388244),(1615,12080635956),(1616,136903493427353),(1618,1585390220445679633),(1619,12101573076292473651207),(1620,8707921672961711890605),(1622,16711852185),(1624,9335169511115562352746),(1627,1139527816665972808),(1629,96718234826099056934559785),(1630,12544222869320035377172),(1631,15034122329),(1633,1445691218473689129),(1634,911196413097301853369227100264),(1635,96718234970215894344867865),(1636,106389051217826065685258313),(1637,11584848046354197815322),(1644,132506923630790),(1646,812120101089506725772176728089),(1647,990910679572709445),(1648,1004408832393609375),(1649,96717644530287048760139807),(1655,13134568226421266260004),(1656,10920940896786378424337),(1658,37222684228238815373147063826568978491),(1660,139104395894971),(1663,11363577187812560371741),(1665,1121515618521759768),(1666,1148550411298611366),(1669,139101912670395),(1671,98966449619093),(1674,990912328639266975),(1675,12765583799854018551837),(1676,129206710657187),(1677,15772303523),(1684,96718751551107552183230505),(1685,14056855885013754511440),(1686,309514329740872988889262284853),(1690,1711499815500619836),(1692,13577312604388730855503),(1694,96717644530288697490612249),(1696,792320013149539043741066928153),(1697,1121528812662096025),(1699,1116998264529788969),(1701,1711436585125814331),(1702,10920940896787183771665),(1703,1657386792662138897),(1704,128452537793670347789967433),(1705,1603343596931948585),(1706,1663175),(1711,13577366650333441097808),(1712,1080967826297438376),(1713,13577366650333038247984),(1714,9187487474335127969977),(1715,559603305986690145413538037923),(1723,139100838797483),(1724,68010194893607204887429272),(1727,1058459173606678686),(1728,1896074823730634793),(1730,855786745484386458),(1732,12544200349122673680409),(1737,7527140877968797368468),(1740,140202632290491),(1741,1711436585461358651),(1745,140202833617055),(1746,2081016),(1747,17114579055),(1751,3984965142666726154260),(1753,96718234970215894479085593),(1756,309514329630070912962005499929),(1757,1004406083547381919),(1758,17114734785),(1759,17114579119),(1763,2535581007550171788187153308540976),(1766,106389641527147773230243913),(1768,139103322153148),(1770,19647332235249631598346276),(1775,8670969634171584471212),(1776,14020088499304699224117),(1777,112163139592373),(1779,12544348970109601751060),(1780,1711436583985127484),(1781,869294245160435860),(1783,106115490078874),(1784,140203706269883),(1785,176480005750844),(1786,37782916652445147639250992),(1794,17114316895),(1795,96718677547956825762471968),(1798,1148519071190605977),(1799,136904298897592),(1800,140203772854423),(1801,17114710203),(1802,1148519071996043430),(1805,31435650392709658374078500),(1808,986405430275440794),(1816,94909827262544455701856282),(1819,594283158208390860339775357126),(1825,9187347846801680384148),(1831,1135006073419169829),(1836,11585118260682169860122),(1837,8707921672961711882405),(1840,1008922873152905302),(1841,864793395117137981),(1845,72544183262016123582455872),(1846,990912328102043799),(1849,8302025742199402438809),(1855,209464213700676),(1856,1121520015226871961),(1858,104465954128047),(1859,106663500783767),(1863,17114685665),(1867,124259780911270),(1869,13134644789265473904681),(1870,8458314516295667116568390841229416),(1872,71334925378498971968291012),(1877,1071985918628880557),(1878,563008784273154093),(1880,123153825914952),(1881,12102018932654979227665),(1882,382846104058011673),(1883,954852741670437013),(1895,9408974497960619925628),(1901,9298226471827102138524),(1902,9408956483562110443640),(1904,11275329576),(1906,16711950489),(1907,101167217803285),(1908,101167216762901),(1913,202867143933988),(1916,1080992565509857332),(1917,70729244807920410675757142),(1920,116558635663509),(1921,1121523865665151129),(1922,136904768757913),(1927,1441187618913452049),(1932,98416895131799),(1934,9298240007367345021140),(1943,2892085),(1957,72544183262027124201865280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476098 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x255c5b38d6312e5 0x7c4441801f086a 0x7540ff87e90fca 0x23c045809101ba) (w 0x254c342896b0cde 0x252a06ec0e912de 0x29944a78c8b1282 0x10d44ab80fb12e6)) (q (w 0x2be40f88883003e 0x162c3f187e90fca 0x19bc0f780dd128e 0x25bc4a9868512d6) (w 0x14dc4ad401f81d2 0x92c46c40dd92c6 0x1b7435486a10eca 0x23c0488d4f0e42))) (q (q (w 0x3ec4b980dd0b9e 0x19042c587e51106 0x254c342896b0cde 0x7c0f780e912de) (w 0x255c06a893e81f7 0x13044b185430a9e 0x1d620f8c52d15f6 0x1f945668cf10b62)) (q (w 0x1af439088831102 0x7c07d81f112e6 0x1a144b589530092 0x23c04880e912de) (w 0x3aca00fc66f03de 0x1d2c4a9852d0aaa 0x1af4390888317d2 0x23c048868512d6)))) (q (q (q (w 0x3ee00f82f70cde 0x3ec0f8c0e912dd 0xd9465240fb92e6 0x252a06ec0dd0562) (w 0x3744a380050566 0x255c2c984f50e72 0x15444af8b910eae 0x22044448acd179e)) (q (w 0x25ac4a986bd173e 0x258c074896f0d0a 0x1904047897301f6 0x30fc4af40dd8cde) (w 0x299415b895b12ae 0x7c04882f9129e 0x3ee4a9896301ba 0x20a42eb81511805))) (q (q (w 0x88e1cd8a650b0a 0x3544ab8c3f12b5 0x88c4a78305127e 0x2d1c4b1809112be) (w 0x254c02480fb128e 0x3ee06e801f03de 0x5ec0ec865b1759 0xb4c45f8b190492)) (q (w 0xe6c41483230556 0xc044a7893f128e 0x19040f783070616 0x5ee06e801f05ee) (w 0x1842608ee508f9 0x3740bd896f01f6 0x258200fc1ef003e 0xe440f840dd83aa))))) (q (q (q (q (w 0x353c02281fe81f7 0x251c1fd893e808b 0xcc44ab896312be 0x18415b8ab505ee) (w 0x2a3a030c74914ca 0x1db4332869f108a 0xd8435486dd11c2 0x3c3c3908d4f1296)) (q (w 0x2be440b88831916 0x162c3f18ad70fca 0x7bc0478091128e 0x3ec4b586750c82) (w 0x3a44b78061129e 0x6dc5d2417b803e 0x1c8444187e519e2 0x23c04887670d52))) (q (q (w 0x1f945a5804483ff 0x23c0458815102e 0x7fa022c01f0c82 0x5ec0228f0f06c2) (w 0x253c07d896b0cea 0x7c074896f00c2 0x7c074896f0f82 0x3ee6c0888280c3)) (q (w 0x254a0bdc01f12c1 0x22c0fd81ff8cf6 0xb420fdc1c3011e 0xa5435088d5024a) (w 0x1f8c0c8894b06ba 0x19040bd81d503f6 0x1bc44a3806112e6 0x1043f1417b803e)))) (q (q (q (w 0x75410c81fb1296 0x33644b08295083a 0x88e00f806112e6 0xe244a782f907d1) (w 0x252c36a88c5075e 0x1f8c56b8191102e 0x8de1b0808f011a 0x5ec11b80dd03f5)) (q (w 0x25cc00f86410446 0x376378894700c2 0x37a4354802b12ad 0x25bc3a1895f0eb2) (w 0x1f8c566864101d2 0xd844b081d503f6 0x16ac00f806112e6 0x5ee125801f12c2))) (q (q (w 0x19040bd81930361 0x37606e8947003e 0x2b5c40b82f91e1d 0x64e627850c82f7) (w 0x25bc3a1831915c2 0x19041df8def01d2 0x1f8c0c8894b0566 0x7c4b081d503f6)) (q (w 0x5ea0c8c06112e6 0x7ec0c8894f06f2 0x25cc00f896103aa 0x37606e894700c2) (w 0x25ac33a86bd01f5 0x1844b9894701ba 0x25ac35e86750e42 0x25cc047809101ba)))))) (q (q (q (q (q (w 0x3c0407740dd80c2 0xaac49e832d1e0a 0xda41d7894b186a 0x1147878c4706c2) (w 0x7c03089730c82 0x37440e896b129e 0x1d342ad893e808b 0x112077c2f7060a)) (q (w 0x20744b580ef0cea 0x11606e894f003e 0x2074077c67512d5 0xab43a140fb81ba) (w 0x366c2a8894b12be 0x1af43908881159a 0x258c40e896b01f6 0x19040478091008a))) (q (q (w 0x253c03080dd12e6 0x2ad40f8404583e2 0x7e00f80dd008a 0x1a0438f87551105) (w 0x254c4ab896b001a 0x24419580d3171a 0x12c03588eb011e 0x134037804f00da)) (q (w 0x11600f80e912de 0x23c04886ab0e39 0xe6c5c3897280c3 0xc14169894f06c2) (w 0x2fac56680f905ee 0x22c04688831102 0x12c035801f11d6 0x134037804f00da)))) (q (q (q (w 0x22e022893f0166 0x23ac389800d00c1 0x13c036804b00d6 0x25aa030c04d00de) (w 0x22c046c061103a 0x22e074896f003e 0x253c1828ba71e1d 0x25ac030888b0f2e)) (q (w 0x14b457d801f103a 0x25bc022893f0116 0x2d2c046404581d2 0xd844a78f0f102e) (w 0xb5c16c82f7064a 0x7c074896f008a 0xbe46f98f0e808b 0x2fc441408b86f2))) (q (q (w 0x25ac006871d011b 0x253c0478091039e 0x1ac47586b30116 0x1bc027806d0096) (w 0x22e00f8947009a 0x23403040bf808a 0x1b4025806b11d6 0x251c026806f009e)) (q (w 0xe444b5801f008a 0x1c6a022c0bf12e6 0x23c048866f011a 0x12c035801f11d6) (w 0x134037804f00da 0x35345858d5280c3 0x1140f8408d92d6 0x1aac779871a808b))))) (q (q (q (q (w 0x19bc342896b001a 0x6dc04780910f82 0x1ac00f88eb008a 0x1bc027806d0096) (w 0x1aac38d40bf809a 0x25cc1c8896b001a 0x1f9457a88831756 0x23c0488cf10fc6)) (q (w 0x1b4025806b11d6 0x7fc026806f009e 0x7c02281b7017e 0xaac4a3404583e2) (w 0x182048c301011f 0x2e344b5800d0d56 0x1ac00f88eb0e92 0x1bc027806d0096))) (q (q (w 0x2444b782f7009a 0x186022808f008a 0x25ca022c2ab0089 0x22e02283910116) (w 0x22c046408f81de 0x1ac00f88eb011e 0x1bc027806d0096 0x1144a38061009a)) (q (w 0xaac04c401f83e2 0xaac1cd8a80808b 0x1361598c768097 0x13e02d81c7025d) (w 0x1f1a02bc0570199 0x190c743405b8df6 0x2c1c3438d0515aa 0x48c034406183ce)))) (q (q (q (w 0x301c37f899880d7 0x1ccc314406d90aa 0x3a4174896e80df 0x9fa00fc01f1286) (w 0xacc3e4408b8d56 0x19940dc840e811b 0x1a24047c6410e06 0x26658189108123)) (q (w 0x49c08f847500d1 0x26f205fc235045a 0xa040ce40cd95da 0x285a06ecaa707be) (w 0x24ca077ca050b2a 0x273c49340fb81d2 0x47e2fa85e103a2 0x273c091c73f1275))) (q (q (w 0x5ee42c861e824f 0x25540c8c1f51275 0x24b4413885d0e7e 0x6420cec03709c6) (w 0x1e24295873f023e 0xe4449b8097106a 0xcc01b819d125e 0x246c21a891f0a62)) (q (w 0x25c0938926812f 0x1cfc48f4097923e 0x242c002890e824f 0x6144898325070a) (w 0x210c42487a301ee 0xbdc08f89050a56 0x36c5c6892311f2 0x249c29b81271276))))))) (q (q (q (q (q (q (w 0x24bc1c882d5126e 0x247c0188033006e 0x19cc6534031812e 0x14dc2958847104e) (w 0x273c4918927023e 0x247c019803701b6 0x245c48f81230062 0x32f44d1403181f6)) (q (w 0x94c56f4033933e 0xe6c56f838b0816 0x25e06d8898806f 0x2aac5ce83dd01d5) (w 0x3de0b78ae481d7 0x3ee178813b05d9 0x47e508881f0ca1 0x47a091c0f30ead))) (q (q (w 0x31c4f1411f9756 0x7c5b240c793ce 0x4ee00f8a6c824f 0x64600f80310f4d) (w 0x676018801f0f55 0x6c6018801f14b1 0x1a0dcc0310f05 0xc43c340078062)) (q (w 0x7c601884da838f 0x7d6018801f0859 0xb6018801f0059 0x7ee018801f17c9) (w 0x61e018801f030d 0x7fe00f80310461 0x17600f803100b9 0x88e018801f0db1)))) (q (q (q (w 0x8c600f80310ce1 0x10ba11bc0310941 0x9e211ec01f0062 0x42a11fc01f0062) (w 0x37a085c031003e 0x43a06fc031003e 0x4f2087c031003e 0x7c089413d803e)) (q (w 0x644093401f8062 0x44e0dc81268063 0x28a20dcc37707d9 0x28744b285e101b6) (w 0x1ae409342619466 0x2c403442678d76 0xd646c284770d06 0x6cc39c40b18252))) (q (q (w 0x19e40ba835f0392 0x864094808309ea 0x144c0588d1484d7 0x86427a817502e6) (w 0xf4c6c240b184d6 0x4a40588b2f0432 0x32a412c8dba8163 0x191c68a85c1045a)) (q (w 0x2c427a839508fe 0x16442128b808433 0x19f409480b109ea 0x2c605880190432) (w 0xa094c17d0445 0x8663b287670ba2 0x28c212cc3db0fe1 0x9ae4fc89a50d02))))) (q (q (q (q (w 0x9be4fa86811435 0x9e609781eb00dd 0x189a027c737009d 0x36fc00d4281857e) (w 0x1c14353428b8c0e 0xaf603d851a854f 0x237215fc2ab1289 0xb2e0b38b1d04a6)) (q (w 0x2b8a033c06710f5 0xecc11f42cd89c6 0xb2e65082ca85a3 0x27e216bc1fb10fd) (w 0x81216cc9f70bc2 0xb863bc84ed098a 0x1ca07dc2b501f5 0xc4c0258167040e))) (q (q (w 0x17844c540738722 0x86c11f41679312 0x3e215ac21d040f 0x614182816d01c6) (w 0x345c42b818081c7 0x132c267832081f3 0xa41e28edd02db 0x3b743be418197c2)) (q (w 0x2b945b142e395ba 0x94c67081d705c6 0x1da43b384ab0dae 0x26a0c0c2e30302) (w 0x26e1e588c1062a 0x21604280810c0d 0xd8c4d182930fb1 0x1aac1fc41d793ca)))) (q (q (q (w 0x1ab45d042538d02 0x288c513800d0d02 0x1cfc0e84293944a 0xd2a180ca1505c7) (w 0x392183c76309be 0x175a072c76309be 0xe6c01b8b05029a 0x359a185c391064a)) (q (w 0x24d436681eb046a 0xacc12686410056 0x1af41488df48647 0xefc0c98dee865f) (w 0x27da0c9c31915c2 0xcc617489a30cf6 0xcc45118e1b1429 0x268c40e89bb0386))) (q (q (w 0x273c1c8852f05d2 0xc046508a07086a 0xe1412f434993ee 0x3a6c43781591552) (w 0xe4451583010662 0xd244c482ff0386 0x20744dd82e91346 0xc0438983e1112a)) (q (w 0x1aa455e81088693 0xbe448682dd0fee 0x131434282048213 0x42412f8c071582) (w 0xc0419886f30f76 0xd244f283911456 0xba44d1881d1376 0x42442582dc8213)))))) (q (q (q (q (q (w 0x20744dd834913ca 0xba44d183911456 0x94c4fb41098662 0x273c51182e91346) (w 0x345128a270602 0x3dc13442058212 0x3de4e788011b32 0x111c348882d08d5)) (q (w 0x2fa443981270c9a 0xdcc1b885ad151a 0x1fd43df88831102 0x138c1498043142a) (w 0x238c65089f71312 0xcc451182e91346 0x3451386bd139e 0x3dc12f8a250212))) (q (q (w 0xa4e18082051376 0xa4c503869713ed 0x289c18089cf1446 0xa4e084800d144a) (w 0x97c44082ad04e9 0xa4c4f2830916fa 0x289400682051376 0x1af419882e91346)) (q (w 0x55a102c109144e 0x30d40528157845a 0x34f41d7835906ae 0xd84156879718ba) (w 0x2df4616825f1116 0x55a052c2910612 0x23b41ab8c5d00f6 0x97c1b083af055a)))) (q (q (q (w 0x1e5c6cd87591a7a 0x1af4440888b159a 0x2e7c4fb407b8522 0x262405286dd00f6) (w 0x1af44e783311446 0x26ec1488301040a 0x268c0848a270bba 0x12406a407b85d2)) (q (w 0xc044e7807b014b 0x42451385dd1376 0x1ee17489a313ca 0x1ec50381dd13ed) (w 0x273c5118109144e 0x132c190407b8602 0xf3c0b68b2482af 0x1c2419280f70052))) (q (q (w 0x97c381826882db 0x5b44dd82ff1242 0xba44d18ca11312 0xc0403d8109144e) (w 0x25d44fb407b840a 0x281c50a8109144e 0x273c3a9807b0a5e 0xc2c04b407b8602)) (q (w 0x25e4e785850596 0x24ac17b83811311 0x21bc0ac81c30586 0x26ec4d18a251aa6) (w 0xc0403d8a2b012e 0x8160848a2705d2 0x9d63b38c210bad 0x273c503820506c2))))) (q (q (q (q (w 0xc0403d8a2b0212 0x1da418c80b6840b 0xbfc16183610ece 0x5641028ca11312) (w 0x289c5128d5310de 0x25c4dd81c3139e 0xc04084807b1456 0x26a04bc2e91346)) (q (w 0x1d9c2eb86cd029a 0x23c45328109139e 0xc0404b807b1456 0x2de54484f88137) (w 0x23c404d80350006 0xc0403d8a2b012e 0x28ac05b88da806b 0x25e18089cf00f6))) (q (q (w 0x18f440a8883177d 0x26ec0e182f90137 0x25c35486cb14e2 0x1ec515833106c2) (w 0xd44f282910602 0x42451382e91346 0xd8c587825e812f 0x1aa40e182f90136)) (q (w 0xba44d182910ece 0x27941988109144e 0x273c2eb8147006a 0x28ac18080970ed2) (w 0xcb44dd409b80f6 0x1da42eb81510136 0x273c03d8a2b012e 0x32b44c440978602)))) (q (q (q (w 0x25044dd825f03ae 0x1ec515809716ce 0xd418089cf1446 0x1ee0848a2705d2) (w 0x26ec04bccad0751 0xd44f2800d0d5e 0x42451382e91346 0x1ec0f4807b144a)) (q (w 0xcc40848a27006a 0xba418089cf1446 0x84a03dc11b006b 0x67204dc211049e) (w 0x4c419940b78f6e 0x174446e85bf1a16 0x46e2e988c88213 0x2672098c0b319bd))) (q (q (w 0x22320a8ca991742 0x6763be87790dfe 0x26941488da71861 0x177c34286891462) (w 0x31c12f83690cde 0x14720ebca1705c6 0x10540b0833b0e8a 0x1a2401e874309ea)) (q (w 0x1ad46444161855a 0x17744de816103d3 0x28c42ef8689134a 0x68c24c872c840b) (w 0x8b4755869d0d46 0x377c68c86f50d92 0x8120d1c0b109ea 0x75e06381d70d0a)))))))) (q (q (q (q (q (q (q (w 0x1cf2102c5df0d69 0x138c6d386bd1736 0x19bc2ef802713ea 0x36c01a85990bc2) (w 0x31c0eb820504be 0x2de05b80e2840b 0x3bea071c6850409 0x17ac30e82e902c2)) (q (w 0x586644802703a2 0x13d4102c6411701 0x5866448161007a 0x26844fa82911b8d) (w 0x31c0b0825f0d12 0x9c0e885eb0cde 0x38c34280270d7a 0x36c01a40e383ae))) (q (q (w 0x5862f585e103a2 0x28c20ebc6bd004d 0x28620ebc1d70d7a 0x7a2108ca2f02c2) (w 0x21840e841e98bbe 0x7a4127c0db0427 0x2684148805e8527 0x614107831d1372)) (q (w 0x1b7c14981611a06 0x1d1c3a482f711d2 0x7a406d81d1007a 0x17c102821080bf) (w 0x31c0f4803d09ea 0x74202fc1d701c6 0x7a62ef886117c2 0xcbc4c380551341)))) (q (q (q (w 0xda43a482f7176a 0x31c06d81d1076a 0x17c12f81d701c6 0x8440f48161004e) (w 0x17c5f08c8880bf 0x96202fc5df0422 0x177c3be81d795ba 0x1cfc1078efa83d3)) (q (w 0x1a3c00680e305d2 0x17e47481d100be 0xa4e4d281611341 0x261a02fc1e900bd) (w 0x32220f4c1611b72 0x320c02f42ad850a 0x87c41281f48597 0x4d405e861b043a))) (q (q (w 0x294c452881308a6 0x1417c818d120e 0x39846f085f10bde 0x327446f8a171372) (w 0x97c73183b50e7e 0x31c06d803d03a2 0x17c2ef82ad0526 0x636071820f0596)) (q (w 0x27d41d88043016d 0x179c2f181e91a06 0xa4a05bc52d02c2 0x64413341e98386) (w 0x22941a08d4b0762 0x1fec2b385a5157a 0x7a416189150fee 0x2dc50b85f70be6))))) (q (q (q (q (w 0x1d0400280010f7a 0x32b423e8293018e 0x6343a3852d0596 0x1ad4731825f006a) (w 0x38c10785df1912 0x3ac4079897e816f 0x33405b80db03a2 0x1a3c07180c7041e)) (q (w 0x7da05bc2cb0526 0x1cfc7038a170c32 0x204c534829305f2 0xed410780cd000a) (w 0x31c2ef87bb03a2 0x2dc108805f01c6 0x97c0d1803c800b 0x8443dd8c89000a))) (q (q (w 0x162ef805f016e 0x44a02fc6430255 0xcfa05bc0bd018a 0x50c56d40c7875e) (w 0x97c071c3d5161e 0x50e1b08369065a 0x1432071c0e30659 0x9c518418d828a)) (q (w 0x1d5c2b28a94804f 0x220456688730347 0xd42ef8da70e32 0x1e340b1840483d3) (w 0x154a0b1c2b11232 0x69403741f5844e 0xac41698739012a 0xf4192864103ea)))) (q (q (q (w 0x1e4430406f903a 0x22cc7588e9d1102 0x844174800d0526 0x9c00283250bbe) (w 0x33ba0d2c0db03a2 0x6dc20b8435158e 0xb4c7588cbf0166 0x1bc158866f1c86)) (q (w 0x177c01e81a503ea 0x74400283250ea6 0x1e4758406f81b6 0xc644d88e9d1102) (w 0x1d4c2ef873f142e 0x3410886bd000a 0x322417482930cea 0x1e619b80270ede))) (q (q (w 0x696192833b071d 0x229c2888af70ead 0x354c4328a7910e2 0xf427a81a5019a) (w 0xba4149807904be 0x322400285df0422 0x1e601386bd0ede 0x11fc15382990e49)) (q (w 0x13d4116864100ea 0x32242ef803d1bbe 0x109c18340758ede 0x73c3a989b1034b) (w 0x1ce4155800500ea 0x1dbc64484f50c82 0x83e01e81f480eb 0x1a941fa8b191afd)))))) (q (q (q (q (q (w 0xf478e88931cb6 0x190404a8739064a 0x1af40378de308ee 0x1d4c10782b1004e) (w 0x177c00287091912 0x20c736858e841f 0x378c23b820f155e 0xc9435e806f0732)) (q (w 0x143848c89007a 0xae2037c0270bbe 0x1d4c0fa89b10ec6 0x744644803d00de) (w 0x1be00285df0e12 0x1ca42d5895d0529 0x20e3788cd912c2 0xf4320806f0d0a))) (q (q (w 0x177c00287091912 0x177c38481d100ea 0x1e7c013406f800a 0x285c18c8b8d1d62) (w 0x1402088810e7e 0x744066806f0422 0x3a1c25340758526 0x2b841598e850c86)) (q (w 0x323418c83bf1702 0x97c002806f09ea 0x1d617480db00ea 0x1de41e7870d0515) (w 0x177c03a8c890efa 0x20244fa4075800a 0x2d407a41f5942e 0x7cc09380df000e)))) (q (q (q (w 0x2eac36084450376 0x10c5468beb17d2 0x21d445281a2800f 0x43c4738191000e) (w 0x17dc2f9816705b2 0x7d414682870bc2 0x19bc568829303d2 0x2ad465080350a5a)) (q (w 0x1d400280db15f6 0x84401386ad001a 0x1bc03c400780de 0x2e3400381d100f3) (w 0x1e0028075064a 0x74400285df0339 0x121c208823080eb 0xb242f8809f043e))) (q (q (w 0x1eb43488cff0ca6 0x2af446f8a1708b2 0x70c54687fb10ee 0x1cfc3b98771193a) (w 0x2294453889f0526 0xdbc61980f305d2 0xf440e825f019a 0x1d43b78c890ac6)) (q (w 0x1c03782110ea6 0x8840af81fe80eb 0x227c55e83e1019a 0xd4348856b08ce) (w 0x229c43b8693043a 0x36c00388531782 0x84401386ad001a 0x7446cc825f00de))))) (q (q (q (q (w 0x142ef807500f2 0x6dc2568d92813f 0x193c21480b309ae 0x19bc2818de70f7e) (w 0xc9457d8ab50a5a 0x21dc3488461013e 0x22944538a8d104a 0x214c2ea8c8f1782)) (q (w 0x1e40e880db006a 0x1c00287530da6 0x1d401386ad001a 0x9c2003c06f0422) (w 0x299a013c08107b2 0x16602c888102a2 0x1644cb83091365 0x1be105885a80b3))) (q (q (w 0xd40378dcd143d 0x150c06d852f1486 0x28044e78a351422 0x164c53e852080df) (w 0x2c6c50f85370c3e 0x220c44487fb179e 0x1d651a82f90dee 0x1a433684710899)) (q (w 0x13dc06881ab0456 0x190428c8521025e 0x19b40d5812e80d3 0x12742ed809915e2) (w 0x1c0c32089cf01b6 0x1aa427c86a100d2 0x1c0c3e780751142 0x393c2dd8a3d0c82)))) (q (q (q (w 0x12433980d5138a 0x1bc2138559135a 0xf8450086f701b6 0x1a64e78a351486) (w 0xa413481571d9d 0x28f422187090e06 0x29e44138b55125a 0x28442a188af1076)) (q (w 0x1a44f78ca10a5e 0x28044e78a3501b6 0xbfc0fe40699486 0x1d64d689c51c9e) (w 0x1d40b6895113dd 0x1174221827d03aa 0x153c37b8ad7104e 0x290c33989cf146a))) (q (q (w 0x1d604889ad0086 0x21743ef82690f35 0x28044e7870300ea 0x1d603780691326) (w 0x11a40c38b1b0add 0x31a410f821b08ca 0x27412f88751536 0x36c01a88f704d2)) (q (w 0x101203ccad1139e 0xc645eb80999ac2 0x3b3c58d862102ee 0x2b4403c870d0e1e) (w 0x36c428885d0fbe 0x264c2a786f71486 0x273c51a8a0100d2 0x1d40068a3d00de))))))) (q (q (q (q (q (q (w 0x1d40068b791aa2 0x280433989cf146a 0x19cc6a840759486 0x1e635589cf146a) (w 0x87406f8ee70141 0x3dc192825f143e 0x27140db819f005a 0x1aac47b8d530c9e)) (q (w 0xc640a58bd6805b 0x97411f81550796 0x220438d8283051a 0x119c2b4802d15ea) (w 0x19cc4c988f708d2 0x36c01a85970b36 0x1e435589cf146a 0x5542238030805b))) (q (q (w 0x287c146825d00f3 0x1c34387871b0036 0x21cc5f4809d1102 0x23dc0168c6910ea) (w 0xd42cb859b0ce6 0x10c4e78a3501b6 0x1aac4c98ad1135a 0xa341438078805b)) (q (w 0x1c3c38d801b143e 0x2fa404e88810e1a 0xb454d887510e6 0x23dc34786ab001a) (w 0x166c52186730dee 0x28d406d80350b2e 0x2b444d68043139e 0x30451e402d9326)))) (q (q (q (w 0x2c6c078402d805a 0x290c4e780db0122 0xb34634407980d2 0x22044448873179e) (w 0x28f40068b790e2e 0xd401689ef00f2 0x264c2a786f701b6 0x1a433989cf146a)) (q (w 0x1d40378a431402 0xb82034c685005b 0x273c37c8285010a 0x1d6034802d00df) (w 0x2e3476783f718a5 0xb403a8285159e 0xb60168c8300d2 0x29d2034c3d511d9))) (q (q (w 0xb41934075825e 0x1e63ae88d0805b 0x24636f8b1f1365 0x19a204ec9cf0281) (w 0x86c089409f939e 0x1b42050c46908ca 0x2b444e781d11dca 0x3364e78c9c8183)) (q (w 0x2812060c8c30181 0x1daa028c9f500a2 0xdc24f863304ae 0x3b941c8804b0d12) (w 0x30455a8afb064a 0x22ca01bc02d013e 0xe44025c66f0f72 0x74413f8698813f))))) (q (q (q (q (w 0x3b944e784ff0d52 0x74204fc02d013e 0x3064e781031936 0x26fc04882e9132d) (w 0x15fc060809f1382 0xdc1f081d10722 0x273c0168013049a 0x273c1c881408027)) (q (w 0x1f844ce4091805a 0x8bc39f8948813f 0x3064e781d11dca 0x28644fa808b130d) (w 0x281477289f50ce6 0x3044e781d10e7e 0xb4772809107fa 0x3064e782e28117))) (q (q (w 0x28640b484831341 0xc040e883b50e7e 0x97c2608009139e 0x17fc2c0801081a3) (w 0x4603f86410bf6 0x273c0e880d1193d 0xdc009808b0122 0x1e6c2c14013805a)) (q (w 0x31640318148806f 0x14042e2896880ff 0x39fa045c59f13f2 0x17143398a630d7a) (w 0x279c4fc8501137a 0x1fb4195855c8123 0xd40458a31171a 0x346280821301b6)))) (q (q (q (w 0x2445188685192d 0x29cc01a409181a2 0x171428440d58a02 0xf431c87ff1592) (w 0x2442a38a7f01aa 0x14044f380d1137a 0x2a7c2ae83c08123 0x3464c589f90a02)) (q (w 0x13457084d31139 0x35613483190d6a 0x24406881a11379 0x37c0458a3081bf) (w 0x2cc2be875881e3 0x169c53c8daf114e 0x140406889bd0a8e 0x28c435e89f90ce6))) (q (q (w 0x26f4048819501be 0x297c078803501a2 0x36c17140918122 0x93c045803481a3) (w 0x260a045c0911462 0x1032048c9b50186 0x16a40a08cbf0e7e 0x14043a9808b03a2)) (q (w 0x37e39f87e68187 0x30a01dc73f0075 0x7dc4d040f1903a 0x3d639f86691372) (w 0x22c2d481d1039e 0x30e06182e901e2 0x3c64f581dd13bd 0x3de5628b3113d5)))))) (q (q (q (q (q (w 0x187c31184e30c2d 0x14042a380070207 0x22c2d488a9179e 0x1a142ae8746821f) (w 0x22a45e7810f01ee 0x22c2d48501000e 0x5262ae8ab6821f 0x21a087c501021e)) (q (w 0x24e2043c7570d52 0x36c01a87530aa2 0x14040a4810f010e 0x52e04585a90186) (w 0x14f46058703037d 0x52c2db8ba501c6 0x1d5c1b086a9010e 0x14040a4810f1bd2))) (q (q (w 0x36c01a808b0b52 0x1e0406140878186 0x3c63b080f081c7 0x38e06181d701c5) (w 0x38c38682590ef9 0x197470640e38186 0x43e18f8ae5192e 0x1dea0a4c1fb113d)) (q (w 0x30c04380e3021e 0x22cc00680f081c7 0x3cc5c6824300ee 0xf541e5825f0f36) (w 0x22c043831f01c6 0x12e43df40878186 0x84285408b8962 0x17744f14025804a)))) (q (q (q (w 0x30404340c39342 0x1cfc06189b88183 0x38e4d881d08187 0x21a041c6410105) (w 0x52e18380f19dca 0x5562cf88691381 0x3c40aa886912cd 0x55601a859f0296)) (q (w 0x25f44bd888f1589 0x52c07881550a96 0x2ada0aac0350b3e 0x1af44ac8a770a5a) (w 0xd40aa89fd0122 0x2460a588b301e2 0x52c048803d1361 0x273c0e885010ea6))) (q (q (w 0x14041324091810e 0x10d433d864c8297 0x52c4cb89b502ab 0x2f4c4528a8d0ff6) (w 0x14c17b808301e6 0xf43428b8d04be 0x24464180f10a02 0x97c0c989b28107)) (q (w 0x20cc09d837306fa 0x123c36183610966 0x229466e85611bd2 0x140c41d8825104e) (w 0x10d433d854b0086 0x232c4da897d132e 0x320c38980f10c26 0xd42cf8091010e))))) (q (q (q (q (w 0x64c231414b8106 0x2d146f4825f06c2 0x55e01a859f17aa 0x3ad45d981f702b9) (w 0x260c6c484a282bb 0x2294412809f02ba 0x320c078850102ae 0x20c01a859f0122)) (q (w 0x39c08640838296 0x207404140918316 0x26042a589de813f 0x2540f58b9c81e3) (w 0x24206ec2ab01ba 0x273c06e80a70ab6 0x1d82048c0490626 0x24445980f30c3a))) (q (q (w 0x140401e82e904be 0x20c04389cf03a2 0x3ba42854091813e 0x2294546882519de) (w 0x10d401a85610b3e 0x27d404886bd0ce6 0xc4c0608a1b13c6 0x25a2048c09f0106)) (q (w 0x263a053c4350b3e 0x10d405385030a96 0x2aca053c59f013e 0x20cc0c8813b076e) (w 0x249421b84e51062 0x228427786e70dca 0x1af41488305184a 0x29c4c189fd133a)))) (q (q (q (w 0x2ab445980250c26 0x21c4e781d10b3e 0x21a2012c09f0106 0x944ef89eb01e2) (w 0x142012c59f013e 0xd8419282ab0e7e 0x273c0e888a51a6a 0x19bc7408535013e)) (q (w 0x14040418087156a 0xb4c03f82b080a3 0x13a4750407f85b6 0x1fc6f180a308de) (w 0x1445468347036e 0x27c3a980f30da6 0xa843378e81064a 0x20c0438ad1156a))) (q (q (w 0x2dac4e640518a02 0x1ce40088aaf0102 0xe6428b8477015a 0x252008c3971bc6) (w 0x18bc0b18e431d6e 0x4403f8273031e 0xf457d8e81064a 0x21c280805115a2)) (q (w 0x46048809f0106 0x167c52e82470ac1 0x744008803500ff 0x3a0429a809f139e) (w 0x4604380830122 0x1fa025c09f0095 0x21c4e781d1013e 0x14b457d802480ff))))))))) (q (q (q (q (q (q (q (q (w 0x20945a5879700fe 0x158445288a71156 0x4432080f30106 0x22946a58668804b) (w 0x27f43b089de80ff 0x1fc546864d086a 0x27c30e80f300a2 0xba402589cf03a2)) (q (w 0x140401e825f0c82 0x21c0088025006a 0x190c0658666804b 0x1cd417480358c8a) (w 0x20c012832b0022 0x30d42e180e08023 0x133c12c4025846a 0xa1437c8acf0a2a))) (q (q (w 0x1a8c1a287668097 0x1bfc3628a850996 0x1461ec83d70036 0x96403fc2091509) (w 0x2b3c46e82510236 0x21e58b88408107 0x2460e3842b0c99 0x331a04ac55d15f5)) (q (w 0xaf204fcdb30672 0x36c03d40a3825e 0x2b60c68356814f 0x3060978ad30145) (w 0x4745dd8da31505 0x11c4580806a81bb 0x8cc11680bf0036 0x2fe0c6835e80d7)))) (q (q (q (w 0x113205cc2b30172 0x13dc0f1866d1d2e 0x352a070c733025e 0x30841d240f181e6) (w 0x76c0b98086821b 0x5bc013411b8796 0x560a28014804f 0xb12084c5d30211)) (q (w 0x1443bd411d826a 0x19241de40518de6 0x13ec2488126826b 0x1b8c144414b8c3e) (w 0x11a4232811282af 0x5760e88a488227 0xc8a0afc25f13b1 0x116c28f4163811a))) (q (q (w 0x13dc49a841b0a32 0x4c01d40198032 0xee008802d0722 0x26f451786af1349) (w 0x161a0b3ca3113ce 0xec50241698e7e 0x79c04481d10e7e 0x38da046c31d011a)) (q (w 0xbac34f80fd0d96 0x1b4407381d90482 0xacc055841f0846 0xf5417140ab8c82) (w 0x22dc544869e81cf 0x31342eb40fd9a16 0x39c01482e282db 0x39e126808d0946))))) (q (q (q (q (w 0xbb40b6865d01f9 0x5b609086410566 0x3f42eb814d0209 0x74430487050156) (w 0xf4c1e883d50036 0x484073831f02da 0x29d4320885f0092 0x9341c8808d0566)) (q (w 0x12601e87530026 0x2814077896d13e9 0x1cfc055ca1b142e 0x1ec3b780e79912) (w 0x1d4c009803d0722 0x126024808f03a2 0x74207ec03d1515 0x9c572403b8076))) (q (q (w 0xec1ea877b0d6a 0x1d4c00982b301fa 0x93404682df0092 0x1d4c009826d032e) (w 0x2b3a01dc0490722 0x37344f9404987aa 0x1ec046c8a9179e 0x1245068a090a5e)) (q (w 0x273c0088a05007a 0x26da07ec03b005a 0x445a2875b0286 0x4406a89e101fa) (w 0xec01689cf0a5e 0xb40088c9d007a 0x172c66f403b8076 0xd841c681b706ea)))) (q (q (q (w 0x19bc4a28a4f01a6 0xacc0618b210752 0x1af401d88c30aaa 0xec2aa83c103a2) (w 0x1aa401580f2807b 0xb540a0402b8076 0x286a01ec03b007a 0x278c4d089f50c96)) (q (w 0x1434d873f142e 0x20741018cad0906 0x1601e81d10076 0xc1c0e880c31271) (w 0x143a9803d195a 0x21ac4d040c38076 0x1cfc50b89e31372 0x30c342865f060e))) (q (q (w 0x74401e80050076 0x354c4ce40c380f6 0x2d2c4048cc5136a 0x22944538141151a) (w 0xb9c43088b31872 0x2e340f5812f040a 0x30c00e8319009a 0x74401d802b000a)) (q (w 0x286a002c03d00f6 0xae4d089f515ce 0x340e8819702d1 0x9340d2839102c6) (w 0x16002802d0076 0x2b943058c0d0cf9 0x1dec35a89410e1a 0xf61ea89cf0076)))))) (q (q (q (q (q (w 0x204c43b8a9b0f39 0x59c69a8401114e 0x12ec10b836101e6 0x24e417b831f0172) (w 0x32340448b9d18f6 0xf541598c0d03d6 0x9b403d802d01aa 0x1260028049139e)) (q (w 0x1360d580bf0359 0x2e6002803d0091 0x1ad43bd81c915c9 0xc7c0cd851f0836) (w 0x3544e78adb05de 0x24d4097803d07aa 0x2fe002803b0566 0x36141388c1b0015))) (q (q (w 0x106c14e400b86be 0x4bc00580a90536 0xacc05c8935017e 0x141ea89cf0076) (w 0xec15980750017 0x2b6c76d802480eb 0x8d438581450c1a 0x1d40348c350d06)) (q (w 0x354159803d0016 0x2a92005c00507aa 0x9661a8649046a 0x12201ec1530759) (w 0xec1598109004a 0x2c00283d5139e 0x9dc53a8238804b 0x2c3c0a3850d05ea)))) (q (q (q (w 0x1261ea82b30c22 0xd7c13b8a7504e1 0xf45ce8adb0a1a 0xacc033804902a6) (w 0x141ea80d5139e 0xec012812f0016 0xe4c2c6800e807b 0x23744a084d3004e)) (q (w 0x9401e877b0d6a 0xf5401d82b30016 0x141ea8c2f000a 0xa6c04d8e20800b) (w 0x197c02383e505d6 0x1a2415980b103ca 0x30bc01d831d000a 0xacc74282708017))) (q (q (w 0x2d442c980f4804b 0x941e883bf001e 0x191432181a90256 0x1ce406d81d10162) (w 0x2c159803b09ea 0x3e0028009005a 0x26e44fa867b1b01 0x48c4528ee10e7e)) (q (w 0x36c0e88b510b26 0x96004802d01e6 0x14745e7852d01bd 0x16f40918b611152) (w 0x4aa01ec4f50b26 0x642648745176e 0x221c003803d0a36 0x6c01281251a1e))))) (q (q (q (q (w 0x36c0e880b107a2 0xacc01d84f50e72 0xb418f83190016 0x3c18980050012) (w 0xbd40d7805e8017 0x3c18f800b0536 0xacc01d84f50e72 0x17041dd4019800a)) (q (w 0x2c0cd80191b0a 0x3c1898319063e 0x1401d82b30012 0x2c62e82b88017) (w 0xacc01d800509ea 0x26d45738996800b 0x327c0e8400b9366 0x660de8112801f))) (q (q (w 0x964cd8d5313d1 0x7441828cad0d31 0x273c0e88ee1139e 0x268201dc9cf0cd2) (w 0xed41b4873f065e 0x97c00989cf03a2 0x19a404e803b000a 0x1554556403b939e)) (q (w 0xee16a803b034a 0xf600980110199 0x126052803b8076 0xb400884271411) (w 0x2b1202fc03b1316 0xbe418f8d431242 0x17c4d28049137a 0x97c01680111412)))) (q (q (q (w 0xec4c589e7000a 0x17e01d80648093 0xe846d781cd09f9 0x32fc15782750d56) (w 0x1406d879b145e 0x27e402f8a09158a 0x1241c8898b04d6 0x12601d82130076)) (q (w 0x17c504879313f1 0xbe4002825f06c6 0x26944f38049137a 0xec4c580550076) (w 0x2aac07580788093 0x3b42ae874a80bf 0x24a032c03b0092 0x17c4de8c8b0386))) (q (q (w 0x3b44f3800504be 0x28c417489a50092 0x17e01d89f9171a 0x1412f8c8b07dd) (w 0x2e3c3f18af9134a 0x27e4021805f03aa 0x3b45c68a3104d6 0x279c17489a5060a)) (q (w 0x84c03280490076 0x1a14037405f8076 0x285c171806585d2 0xebc01440678076) (w 0x70c23c8dd5145e 0x97c4de83630522 0x28c44d28305000a 0x279c174804900ce))))))) (q (q (q (q (q (q (w 0xec50b82e30076 0x6a2024c05f0626 0x32b424f812f05d2 0x1e54591800880bf) (w 0x396c1d08ba48013 0x32c45f8423090a 0xcac0028909019e 0x19e3b187330556)) (q (w 0x1a62838af313e5 0x2a6c6348637040d 0xcc03485951416 0x5f40c18cbf00f6) (w 0x2afc5888873157e 0x1cd401a4033997e 0x235c16b8b7c806b 0x1f5401f89fb133a))) (q (q (w 0xcc44040698b2a 0x30f41488ae70502 0x1a44cf89f30b66 0x19bc00680b31e96) (w 0x1543cd82af1212 0x1cfc0ae82ab192e 0x1d041958077197e 0x58401d800504be)) (q (w 0x17c068807b0092 0x27c4ef40338722 0x15bc3eb8435133a 0x20943e687970a06) (w 0x40c42d885910c6 0x157455682970b2a 0x34403d804902c2 0xcc2a3800504be)))) (q (q (q (w 0x362019c05f0076 0x165407b885b104a 0x1240b08033141a 0x17c1c880d100f6) (w 0x28340468ad88067 0x14bc008881d13c2 0x34403d8033005a 0xec002825f00be)) (q (w 0x2b346cd40338092 0x286c2a781df10b2 0x1c656881d130e 0x444fa8a0513c6) (w 0xec002825f005a 0x29c202fc0330092 0x19c5d282af0072 0x19043508b230492))) (q (q (w 0x2e7c36e800d0d52 0x32b450d82910056 0xe444d0826f13ea 0xc4c21a81368057) (w 0xe444d0826f13ea 0xec6568cbf140a 0x278c241802b1102 0xae024803300be)) (q (w 0x24d450280ef1661 0x2f3c599800d0c82 0x32244088819115a 0x127c0048db300f6) (w 0xc4c155802b130e 0x1412f876f076a 0x17c1c88a1b0076 0x120c4d089e30092))))) (q (q (q (q (w 0xad434840098066 0x1a5c4fa402b8d26 0x28640248a1b140a 0x143cd800d0066) (w 0x1d04004815d0076 0x120c04b805f0722 0x544355827a8013 0x221408140339166)) (q (w 0x60c09440338066 0x17e29d89828073 0x27f2033c54f13e9 0x694502403f807e) (w 0xb400880090e7e 0x3502037c1d10722 0x26844c380411026 0x197c39f86691372))) (q (q (w 0x24024800504be 0x1bc3428391005a 0xb40088c9d03a2 0xca032c0650722) (w 0xb449c80070b32 0x1ec00480490076 0x1be032800d01b6 0x25f44e084310015)) (q (w 0x188a005c997136a 0x26a40c28c8b1e5e 0x12401d8033158a 0x1412f8065001a) (w 0x3400480490016 0xcc4f5400b80ca 0x38142c185930016 0x1bc09c870d04b2)))) (q (q (q (w 0x23c3a3800d0a5a 0x194024803b000a 0xce004865f04f2 0x16202fc53700bd) (w 0xec016893916f2 0x1412f80db0012 0x261a02cc065001a 0x286a02fc05f00ce)) (q (w 0x278c4d08a190b76 0x2192033c9b913ea 0x27a4355802503f6 0x2c46989b313d6) (w 0xdc2c9806702c2 0x1412f800d00b2 0x1ec03280090076 0x12402f866f01b6))) (q (q (w 0xcc01d80050f36 0x6d41258d768017 0x16401b81d311ba 0x1cdc09786590f36) (w 0xec002800b0e66 0xcc33780650012 0x1c044d0400b995a 0xb8c4dc898713c6)) (q (w 0x240e8804904be 0x330c6944025800a 0x1cfc4dc89e31342 0x2401280770067) (w 0x97c00581d100ca 0x240d2400b800a 0x1a24528400b8016 0x240074025863a)))))) (q (q (q (q (q (w 0x3457989b4801f 0x165417489970f36 0x270400780db00f6 0x144d989b71372) (w 0x19400480490076 0x1cfc67a400f8016 0x1412f81d10c56 0x20f201bc0090076)) (q (w 0x16540e080670faa 0xdc06d807b0f36 0x24024800504be 0x15741e0803b00ca) (w 0x1a201bc00b0076 0x19c3378e6b02c2 0x1e6c3a48055001a 0x1412f80db00f6))) (q (q (w 0x1dc00480490076 0xcc12f405980ca 0xce0e88009000a 0x23d448c80e700f5) (w 0x1984268844d0202 0x39407f802505e6 0x1a240f383c107fe 0x1dc02c81d10066)) (q (w 0x240028037063e 0x26005803b00ca 0x282a012c00b193a 0x1544cf85bb0f36) (w 0x28340078005004a 0x27cc4f080650076 0x3e024800b0012 0x3c2ae83c1052d)))) (q (q (q (w 0x245068a0502c2 0x2c03280490076 0x3cc0a485508013 0x16645e2802913f6) (w 0x97c06d807b0796 0x27f446b8161000a 0xb8c0048319171a 0x164c498400b805a)) (q (w 0x219443781fb02b2 0xfc17f8d530386 0x27f446b8ad1133a 0x2415b807b0722) (w 0x1cc002825f136a 0x32dc029826d1306 0x2c1c88a651942 0x2e00481610c26))) (q (q (w 0x2400588c313f1 0x4464e400b93ea 0x4c2ae400f805a 0x2c4f98011156e) (w 0x21043bd810f0012 0x4400480130796 0x9d2005c00b13e6 0x15fc0e840138616)) (q (w 0x2adc004400b8016 0x36c2cc807a804b 0x97c01680e31a5a 0x2d640154029800a) (w 0x22044448873179e 0x269c35580f91742 0xadc532807b001a 0xa4c4bd84e30052))))) (q (q (q (q (w 0x97c4638997134a 0x2c4598009000a 0xa62ac85550a5a 0x80422382870215) (w 0x22243f28be9179e 0xce02184e31106 0x220c019836b0c61 0x263410c86a91742)) (q (w 0x97c0e182531432 0x1ec532800b000a 0x1d040008009056e 0x1dec32e811a8003) (w 0xce02983cb1082 0xee17180378632 0x26e201fc009142e 0x22cc01f80010076))) (q (q (w 0xa42ac85550a5a 0x24532800d004a 0xee49089bc8003 0x166401fcd2b1251) (w 0x36c03d803b09c6 0xb44d8800702ba 0x14b42aa80290002 0x1412f8741004a)) (q (w 0x17c01f40018016 0x36c03d8ca10b32 0xb44d8800702ba 0x1e00480050e82) (w 0x340a012c0330011 0x2e8439f8ef905fe 0x34005885d1696 0xee04c84088067)))) (q (q (q (w 0x2e8477c82ff0d35 0x343ba88b11696 0x246508a6503a2 0x3c64179400d8016) (w 0xec04081ed1d0a 0x189c0bb800d075e 0x940e88c890066 0x32843a5805f0052)) (q (w 0x138c00382b714ca 0xbdc00588b30012 0x32844c540078002 0x1c4de89a505fe) (w 0xbdc70780010012 0x273c01b40018002 0x1d04000889702ba 0x73c00440018012))) (q (q (w 0x60048ad10002 0x282a003c6350011 0x75453c8961023e 0xb0433d81fd0ffa) (w 0x97c02087e3070e 0x10c4db82ff000a 0x26140058007133e 0x4400486851e06)) (q (w 0x160008391005a 0x245c68d650fd9 0x22002c0050002 0x40074007806e) (w 0xb8c055400d800e 0x1c644807b000a 0x240068001056e 0x22000c001007a)))))))) (q (q (q (q (q (w 0x1601e8001012a 0x1e01680111935 0x36c03d852f0191 0x1af4502800702ba) (w 0x1d0401680111412 0x1403b803d0016 0xadc01e8012800b 0x2400080050736)) (q (w 0x240008ab50d12 0x240008325171a 0x245688001012e 0x46408a81128003) (w 0x447989d91476 0x1e000873a800b 0x26350806b0d3d 0x18341ab801506bd))) (q (q (w 0x8e4031850c8017 0x15e451d400d84e2 0x423980e90002 0xc4462c8354801f) (w 0x3c279401180c6 0xb1c10687b0801f 0x1b7437c8011001e 0x18c00b80271be2)) (q (w 0x303415982ef01b6 0x1ad2007c00107aa 0xd5c0a28017004e 0x4bc057800f0472) (w 0xf5406d8c0d04e2 0x198c3bd400f8566 0xf5417a800f0e72 0xacc17a81e70566)))) (q (q (q (w 0x34056400f87aa 0x1e3c51d400d84e2 0xfca008c001148e 0x1ce40d3816b18f6) (w 0x34026800b0366 0xacc06d83d5001e 0xaec74b860a8027 0x3a400886dd1be2)) (q (w 0x2c0d98217009a 0xd8400780db001a 0xacc1ea801306b2 0x321c2b6400b8452) (w 0x36c03d8261148e 0x12745b4400d8002 0x2c14538800f8ef6 0x14437985450ece))) (q (q (w 0x2bbc62540138d8a 0x92c03f8bad0c8e 0x36c0a983a504a2 0x4c36280510de6) (w 0x3c00140139542 0x2a843b38013073a 0xe37980510d8a 0x1bcc0748b6313d9)) (q (w 0xc0c2b7400f8002 0x406d807b04c2 0x26ac48089c28027 0x4c534836117a2) (w 0x22943fd8c870d8e 0x28cc61c889f0f5e 0x1ec354814f001e 0x40018a4701b6))))) (w 0x30e44e9401381d2 0x159a96 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,249),(1,140204713058539),(2,579412157863798495400436187163),(3,2064508),(4,71939794188743396600070299),(5,140204645892283),(6,12766295455465487663178),(7,140203907702848),(8,9298212921440498843690),(9,1148550412037349563),(10,114856217842473050892361793),(12,2170443155347193345397224215035908),(13,13825851550),(14,12953542825),(15,10160536686659991970354464988433234930675891394716176240288979575353155588),(21,7342504655975492619816148031209476),(23,29319808815912930834153497),(24,23576857594774246886965252),(26,1022418282630938777),(28,279803768207655981692475416580),(29,72542670475875298317762720),(34,140200686035110),(35,1245321),(37,17114734761),(39,959382731254735001),(43,71939757133103671826301090),(45,1085498914789302441),(46,382843905034723349),(48,1148550408278712473),(54,140203907621051),(61,1785946),(62,1067470222628659369),(63,1148550411970011312),(65,9408979020803580010685),(66,15034212527),(67,1148541063235354782),(68,140200283406502),(69,37783101313563760603553867),(72,973128469261219732484226433028),(80,2170443155347414701820859834843140),(81,8117540287062723698850),(83,2089050),(84,106663500800151),(91,210472778704296257388619669508),(96,8117540287063461896354),(99,1414235290381803562),(107,13355929156954310008867),(109,2089179),(110,17114603713),(112,1071979321156591785),(116,121),(120,1711496509650378811),(121,15704498285),(124,29319919523416563444326425),(125,101166211162264),(131,8782516118614831367528893548584985),(134,594282856345735720271038808236),(136,14094344355),(137,264946674236677399775751061508),(141,9408848406516902330534),(142,11363464596172608643101),(145,208922913775708),(147,1747438439814627332),(150,136353669906501),(151,14295916706),(152,990910679572062229),(153,96717644530285398955630619),(154,1071986469458370723),(157,1769956437951479812),(158,614054530138126393590352691218),(159,130869614444426742494085140),(165,528177391246774625384980468376265128509444),(167,140203907703009),(170,1603340846676647977),(171,111225344855154133039587375),(174,17046683768),(175,12483231802),(178,77077913339988569442558104),(189,15348127970173423124560),(192,77078356169958568857403512),(195,225328059175747842285173432324),(200,213860246470686),(204,9408816864274932793496),(216,215509513912350),(220,96717644530288698027581469),(229,103366241132713),(230,94569275629730),(238,563012082338537545),(248,279803768318201326599764410372),(252,89464679908407982143356964),(258,15772303547),(266,8892204443022864564393),(273,279798025736176287515788148740),(274,140202766459055),(283,479136349937748310583274581436438405128196),(286,7971868420187911958444288621297668),(287,264946674236686412472698241028),(290,128452353101016640017219620),(300,17114448063),(304,136354475212895),(312,70729171052474814881349786),(316,15571001555),(318,140203504746662),(322,17114734814),(335,104465752645785),(338,864788446912544936),(340,594281343638898662748470952072),(351,117110606307481),(358,7139687984254075314605736073895961),(359,1148520721666089123),(360,17780270328607835364028268547213066244),(370,815243352714961044),(382,17114734817),(388,309519166034519324153791078441),(397,855776849074315417),(404,1022434226019434677),(410,140203504943294),(453,139104060088493),(467,1135012671898730676),(498,101167016517782),(499,7464206541237527701206335371026465),(512,1878069771338784859),(521,1914070528260866115),(541,13691822274),(543,1044959370713383078),(550,13826056386),(582,12416393256),(585,136350650007592),(587,128452353245149422426865732),(589,16644964464),(602,1135043461243666541),(629,16644964457),(632,13171389647628798599236),(636,140203572158666),(650,132507124678825),(668,136354475475033),(672,139104060448981),(676,139104060448949),(678,16644833369),(680,1711436585461620827),(699,9150449850652828827709),(701,76170481055981100927983769),(718,34156102277591815554408484),(733,34156102444234348421357609),(741,123709890928812),(768,140203907621057),(770,16643924073),(773,123160269275287),(805,34155733495842075348115481),(831,17114710241),(864,1603350193800585289),(871,139104395894965),(873,138554573168874),(894,16175194270),(901,140203773485214),(904,101167016517655),(906,16644472884),(919,140203504959663),(968,1085498367919268009),(971,3547457),(972,3449175),(973,140203504959674),(983,3383643),(994,3416379),(998,3416411),(1000,140203706269889),(1005,12752167081),(1006,1603340298195738669),(1021,3449141),(1042,3449173),(1052,4612172457770585071684),(1056,17114579137),(1063,3121499),(1067,2892123),(1081,3416427),(1083,3481963),(1101,1135019818925662394),(1105,12080996517),(1113,16107503721),(1114,1603340847951487017),(1127,139104395894972),(1128,7158165462447820128407),(1134,139103053717676),(1153,139103322153133),(1156,6789217068525479542932),(1162,4612100382582213353508),(1170,4612194982365993017412),(1252,17114603707),(1253,17114603710),(1255,2089185),(1318,4612172460519766843466),(1319,117110136406169),(1329,1711436585461358645),(1336,139101912670389),(1340,3481957),(1350,3449189),(1352,4612100382582213353492),(1358,1071985917487964323),(1364,11363757331797856657444),(1374,3383611),(1375,3416405),(1377,107212988154007),(1383,17114734782),(1388,1711436584052072507),(1402,3416421),(1404,3416373),(1415,140200350539930),(1417,130857454813353),(1418,140200686035094),(1429,1044941228234580104),(1434,3984825518432148955177),(1435,3984965141015310966809),(1440,563012082808356932),(1441,96718234826099057001693231),(1442,1711436584052072501),(1445,3481969),(1450,1603343596932210761),(1455,140200686010537),(1459,139103993241781),(1472,15168323771),(1476,106389051217826615440973849),(1481,1603340847951749193),(1483,195720318353413),(1487,111225344855152483302449200),(1488,111225344864161882050404425),(1489,3837337146881521254436),(1493,1603350194002133028),(1501,17114341551),(1505,1603340847951552553),(1511,3514721),(1516,9408767323580660957334),(1535,31435465907253422452023337),(1536,1531277205794627657),(1550,11363487116369768685587),(1560,4612194985665400111152),(1564,1711436585126076507),(1565,4612172464366312497211),(1588,1630365194897940554),(1593,11584848044704527540250),(1603,9150593986731625611357),(1605,1387144423317872681),(1612,15680214383551335211049),(1624,9335169511115562352746),(1629,96718234826099056934559785),(1631,15034122329),(1636,106389051217826065685258313),(1637,11584848046354197815322),(1649,96717644530287048760139807),(1660,139104395894971),(1675,12765583799854018551837),(1677,15772303523),(1692,13577312604388730855503),(1699,1116998264529788969),(1706,1663175),(1711,13577366650333441097808),(1724,68010194893607204887429272),(1741,1711436585461358651),(1746,2081016),(1753,96718234970215894479085593),(1758,17114734785),(1766,106389641527147773230243913),(1768,139103322153148),(1781,869294245160435860),(1800,140203772854423),(1801,17114710203),(1802,1148519071996043430),(1816,94909827262544455701856282),(1836,11585118260682169860122),(1849,8302025742199402438809),(1855,209464213700676),(1859,106663500783767),(1863,17114685665),(1867,124259780911270),(1878,563008784273154093)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2476098 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x4e0a780130f35 0x321c006884f15b1 0x406d8a4713b2 0xc0a7800f01d2) (w 0x3e00984f908c2 0x321c006884f0eb5 0x2c3c1b080e9148e 0x1184001814f01b6)) (q (w 0x4d4320800909f2 0x400986f3001e 0x260008da50007 0x2642007c0010d19) (w 0x44e140138002 0x960008a0e802f 0x157a013c0011439 0x44ff40298002))) (q (q (w 0xce0008a46805b 0x28ea01bc0011481 0x44f6403d8002 0x10600088f2807f) (w 0x26aa021c0011465 0x465840498002 0x1460008538809b 0x124a029c0011a8d)) (q (w 0x438a40558002 0x17e000854c80b3 0x3692031c0011c61 0x42bb40658002) (w 0x1a600084b480cf 0x1812035c0010935 0x4096406f8002 0x1d600084ea80e7)))) (q (q (q (w 0x60203bc0010279 0x413040798002 0x108439a82148003 0x20634385151626) (w 0x3a4020408d8dfa 0x24e2ca8c00811f 0x2da04ac60102c9 0x9645ec40218042)) (q (w 0x2662fb8106812f 0x8f2043c3cb010d 0x19ec5ff409b972e 0x27e2a782cc813b) (w 0x1ea00fc023003d 0x5e404c40238b7e 0x7e00f872080f7 0x26632281eb087d))) (q (q (w 0x138c3138cc90071 0x165c2cd82228073 0x3a3c709879a814b 0x3cc00340ab8e06) (w 0x3a1c1f28034815b 0x191432182ab0622 0x2b605580ac806b 0x2be01e86ab006d)) (q (w 0x2c60558acf01d2 0x12c03f838b0549 0xf2c12c83db015e 0x2b405880e90d52) (w 0x12203fc0590156 0xb4393809d0d0e 0x2140ba801b098a 0x16541428acf0df2))))) (q (q (q (q (w 0x1aa403f8043014e 0x6e2808cbf015e 0x9446780830ec9 0x2bc03486a90036) (w 0x57439f80268037 0x6c408b857480d3 0x6e00d806880ff 0xbdc02980810091)) (q (w 0x87c03b4053802e 0x15b442b86228103 0x142c20980208107 0x21617e80648043) (w 0x5ea00dc0af0036 0x17c27185990802 0xb401b80430002 0x2ec093409d8066))) (q (q (w 0x1de020819100ee 0xac00283670681 0xf400d86910082 0x13c40aa40ad82be) (w 0x6c016802500e6 0x2c63b78064815f 0x10434880a10d25 0x72a050c68f0036)) (q (w 0x2640e640b78742 0x4c52782bf04aa 0xbdc0f78305001e 0x2e6367803f0556) (w 0x13c05dc1e101f5 0x19fc014404f825e 0xaa456186570146 0xbc41768e1502e2)))) (q (q (q (w 0x1ce405b88dd0d9e 0x2ec02382ab009e 0x2e4024805505ee 0x13c39c803500d2) (w 0xaac17b80b90092 0xaac02787388147 0x28e07480a2816f 0x21cc5e7809f18d1)) (q (w 0x27e5d088811112 0x1241878329016d 0x10c01f80010c96 0xb436780370026) (w 0x444187804e8173 0xa432580c10092 0xb405c8a710002 0xdc0098043007e))) (q (q (w 0x3c13c40298d9e 0x1b3c01a8739016e 0xa615580290622 0x134c3018e11012d) (w 0x12946bc81990c76 0xaac03285410cfe 0xa46e883a314e2 0x14842548548806b)) (q (w 0x34c15f855714e2 0x8fa014c029006a 0x55c6d9815b0266 0x1f345a587970ade) (w 0x20c42c885d10c6 0xa4400080510c46 0x61436780371166 0x72c15f80490026)))))) (q (q (q (q (q (w 0x2374021823b0742 0xa42c985c90046 0x104051803d0036 0x8e0748b67007e) (w 0x240c3b28e8f0219 0x19417e8dd11392 0x1ce2014c0230b92 0x2e4a01acd1b00ae)) (q (w 0x15417a404f8d7e 0x190c2dd82710152 0x2e041ea803d0c8a 0x10c11282b3040a) (w 0x22202bccf9006e 0x16417b82f900aa 0xfc02b802c8107 0x8c02c802901d2))) (q (q (w 0x3843c0405780ca 0x29c04f86dd07aa 0x4c24682ce8113 0xf42dd80490112) (w 0x10c01b802d0036 0x8c02c80e9007e 0x19467c8075025e 0x1992044c02900ae)) (q (w 0x9f438181e3001e 0x3c6aa8a9c801f 0x19467c80890e06 0x3e02b812f0e66) (w 0x44c04d86e100fd 0xf400d80410142 0x332c168857480af 0x345c02080570232)))) (q (q (q (w 0x1b8c0154057807a 0x1bc02b402b80e2 0x10400d803d0056 0x468b8037007e) (w 0x31a038c0a70086 0x3840da8335042e 0x9f401a8737025e 0x1fe38186410e5e)) (q (w 0x6f402a804b00e2 0xb0c02481b7038a 0x1f143e688731916 0xd8c0148af515f2) (w 0x3a401f800f02be 0x226011806500b2 0xb402f86e10071 0xfac0dc81f10e2e))) (q (q (w 0xdc021803f0082 0xe601e801b0002 0xf8c37080a50c49 0xb204bc7210e2e) (w 0xe204dc03709c6 0x10c01f8041012e 0xf400d8001006e 0x10c671809b00de)) (q (w 0xd8c16181c5006e 0xec45a14039807e 0x52c257819080df 0x2a3420f805f089a) (w 0x2c4c40380350cde 0x190403f872f04fa 0x71404d80390e06 0xb0c0248055036e))))) (q (q (q (q (w 0x338c02080a71916 0xdc03780010086 0xe601f815f06c6 0x104038823f01ad) (w 0x29c00080431a2e 0x912038c03d0036 0x1c40e2828f0436 0xfc1b1801b007a)) (q (w 0x1c643b8a79006e 0x70c024805500fd 0x1a9a04bc15f036e 0x1fc13e88a31aaa) (w 0x1fe320870303ce 0x182c01a873705e9 0x75419a827d1d2e 0x12465d81f9075e))) (q (q (w 0x1904397809700fe 0x2af43d780710e06 0x1bc01c87fd0fee 0x21643f18363006e) (w 0x2244098ce31102 0x16401f800f02be 0x3a4021802300ca 0x2cd401640398052)) (q (w 0xc00d804b0092 0xfc007815f0072 0x194011805901d2 0xac0de80568073) (w 0x21cc32787dd1a2e 0x10457a87c50f9a 0x189a015c03d0036 0xac42c888107ce)))) (q (q (q (w 0x1c42015c4e30036 0xd43cc852b0e6e 0x1fc13e88070886 0xac38186410e5e) (w 0xdc03a802d00be 0x15401380010096 0xe417b82f90092 0xd8c0148043014e)) (q (w 0x3a401f800f02be 0x3e011806500b2 0x472011c11718e5 0x3a401e402986da) (w 0x19bc58988b28057 0xe635b88b4806b 0x12202ac9cf00c9 0x24c0164057815e))) (q (q (w 0x1660538043157e 0x16540138dcd0059 0x16442c8043006e 0x9a02cc0a7004a) (w 0x164001804b00ae 0x10c00780250b2a 0x194053805501d2 0x21040f3811a801f)) (q (w 0x1e2025c00f062a 0x156074800f0736 0x3c03280dd0095 0x1946de800e8097) (w 0x166747806480af 0xbc02fc0a700c9 0x12c02482ff0086 0x6c02c80e9002e))))))) (q (q (q (q (q (q (w 0x70c02b88b3166e 0x3a400b804b0092 0x1341b0859c805f 0x15c01b800f00f2) (w 0x12c07480490386 0x12c02482ff00ca 0x3a40178025002e 0x21c0c4803a805f)) (q (w 0x3745dd83170796 0x15c025800f00ca 0x3e074802f0026 0x3c02b805500c9) (w 0xa8c3438b2a801f 0x44c24b8020805f 0x115422780c5017a 0x142c28181bd038a))) (q (q (w 0x2a3441286530c9a 0xdbc3af88a5114e 0xf40af802d00e6 0xc036859f0036) (w 0x5c0128065014e 0x3c07480410066 0x2341e4831a8043 0xc54017804703ce)) (q (w 0x70c33d8ba2805f 0x16a400b802f0092 0x10c01685430066 0x3a40128073001e) (w 0x32fc281402f8042 0x2094548891500ba 0xfc0338b45114a 0x10c2d48017005e)))) (q (q (q (w 0x3a401980250042 0x1be40294021801e 0x84017803b80ca 0x1cc73f402181d2) (w 0x1af400b803f14c6 0x3a40198021006e 0x374032402f801e 0x8403a802f008f)) (q (w 0x10c0ee802c805f 0x8401b802f004a 0x8600780e90066 0xe9a017c00f0da5) (w 0x3c019404b801e 0x136007889a8067 0x1a029c00f0af5 0x3c0084007801e))) (q (q (w 0x2e007800a8023 0x272006c00f0019 0x10ac00f400f801e 0x293200fc4e3009e) (w 0x13e2cc8d390116 0x2e845cf8263003d 0x229c5a585991682 0x2a34327889f0f5e)) (q (w 0xb435e8551114a 0x2a345a58bc3009e 0x1af42a888a5114e 0x5c3478003006e) (w 0x7e1f08033014e 0x342b7801d0009 0x193c02481bd0002 0x227c54687af1786))))) (q (q (q (q (w 0xf40918ead114a 0x166400b801f0036 0x10c0198065014e 0x1af4007401d81d2) (w 0x29c0198003006e 0x15bc0058004803f 0x1ebc00f8001001a 0x245444f81c5037a)) (q (w 0x7401f8067168a 0x1940538599002e 0x7607480430066 0xc32087030069) (w 0x4640e28018803f 0x2c0af8aa9022a 0x104000800d0ade 0x10c01980a70b32))) (q (q (w 0x227c3fd87af007a 0x7400f8123114a 0x1940538599002e 0x3607480430066) (w 0x4c0168c1d0121 0x3200cc0410aae 0x36f4032401d810a 0x7c074803a803f)) (q (w 0x4c432a401d803a 0x8ec0e285cb0592 0xd62348076803f 0x1af4032800f014d) (w 0x3a400e80370066 0x122c018403b808e 0xfc439086e10052 0x1fec35e80411862)))) (q (q (q (w 0x8c4538b4b114a 0x2af4058815d014e 0x22ac3cb806f113e 0x7401b801714c6) (w 0xcc01d8067007e 0x119c01a402981d2 0x2d2c6af8c690916 0xcc53188a710ee)) (q (w 0xfc00e8037002e 0x3962018c03b01d2 0x96c10b8695000a 0x6c400c85210b96) (w 0xa414180310dc2 0x34010803d005e 0x2cc45388770ff6 0x2a3435e864d0852))) (q (q (w 0x29c011804b114a 0x227c55e80b102ba 0x22ac3cb815f00de 0x7401b801714c6) (w 0xcc01d8067007e 0x6f40db8e8f01d2 0x1fec16282c3038a 0x2c40ae800d00ce)) (q (w 0x5c0198a63114a 0x3a401f801d006e 0x2c40ae89c90076 0x7403a80e9001a) (w 0x18c1d789ca800b 0x1b040de842b030e 0x2af400f864f0c9a 0x227c2ab8a8d0ff6)))))) (q (q (q (q (q (w 0x1af4531800f114a 0x194053802100ea 0xcc033804102be 0x4c00e802d006e) (w 0x5c002803f05f6 0x192006c0e90076 0xfc002800d0106 0x37aa002c03b01d2)) (q (w 0x2c5400280d305ca 0x106421d400d808a 0xafc7398521009a 0x5e002855701a6) (w 0x5600a8c3913cd 0x1f4002805b0f21 0x340024019800a 0x760308004801b))) (q (q (w 0x1200fc3110009 0x34c00240218556 0xa618680048047 0x12017cb150009) (w 0x1f6c00240319212 0xd646880048067 0x1201bc0530009 0x254002403b853e)) (q (w 0x12e52780048083 0x1dea002c0450009 0x2c1ea803b0e16 0x1161d780328077) (w 0x1a52026cc3b000d 0x202027c573067a 0x45409f8343016a 0x3a40278469047e)))) (q (q (q (w 0x1445c4404f811e 0x3a400080430026 0x64006806880a7 0x74032400d81d2) (w 0x2643378baa8033 0x12c00f8031036e 0x6400380230042 0x3400a88a5151a)) (q (w 0xc00d803d014e 0xbf400380e900ca 0x194001800b00ca 0x7ac5618034801b) (w 0xbc002802902e6 0x1637c80410fa2 0x1c021859900a5 0x22a45e782fd01d2))) (q (q (w 0xc005815f01e2 0x29c0068005007e 0xe074800700ca 0x1607480090035) (w 0x1cc01385311071 0x17c2cf8005005a 0x1c0748003004a 0x2492002c06b0007)) (q (w 0x1c002802500e6 0x171c01b400981d2 0x1a006c03b002e 0x19200ac0050d7a) (w 0x6601580178156 0x17c2a880470085 0x6e0748005000e 0x8da00ec00300e9))))) (q (q (q (q (w 0x4c07c80390b32 0x124021800100a2 0x2d7c06e804b02be 0x2eac0db80210016) (w 0x1c02f8005011e 0x5c03280e90032 0x22a45468bcf003a 0x14371801b114a)) (q (w 0x13c1a040018032 0x4ec2d2811502fe 0x1b8437181b106d2 0x1c02f80150032) (w 0xcfa00dc005011e 0x326410d8049008a 0x2af43d7807b0036 0x227c455843310ee))) (q (q (w 0x366c1b4804d114e 0x2c006815f0026 0xfc0168027001e 0x17c00c80e90002) (w 0x1940028007002a 0xc03a8003002e 0x2a345aa802c8003 0x942cf8123114a)) (q (w 0x1c074805f0002 0x600b80050032 0x2af403d83af0159 0xcc10d821f10ee) (w 0x44453889f1156 0xda46cd80130092 0x37401f800d0612 0x2400780270002)))) (q (w 0x17c00b815f00ea 0x1c00a801901d2 0x2c0018065000a 0x65002e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h50 h58 h59 h64 h91 h100 h107 h114 h115 h122 h125 h128
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476098 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z977,(R Z4111 u100 100),Z977,Z977⟩,Z1634,Z2416⟩,⟨⟨(R u71 Z311 71),Z3827,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R Z1900 u69 69),Z2666⟩,⟨⟨Z563,Z3941,Z563,Z563⟩,Z1390,Z2117,Z2841⟩,⟨⟨Z752,Z4019,Z752,Z752⟩,Z1500,Z2313,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3645,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1025 u5 5),(R Z4131 u107 107),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1682 65),Z2457⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3874,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1204,(R u70 Z1944 70),(R Z2748 u125 125)⟩,⟨⟨Z610,(R Z3960 u107 107),Z610,Z610⟩,Z1412,(R Z2169 u122 122),(R Z2885 u64 64)⟩,⟨⟨(R u1 Z804 1),(R Z4038 u107 107),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1525,Z2336,Z3375⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨(R u6 Z1074 6),Z4162,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1745 u100 100) u114 114),(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z434,Z3902,Z434,Z434⟩,(R Z1290 u25 25),(R u71 Z1988 71),(R u50 Z2770 50)⟩,⟨⟨(R u70 Z661 70),Z3980,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1451 u25 25) u61 61),Z2233,Z3052⟩,⟨⟨(R u50 Z858 50),Z4059,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1562,Z2362,Z3436⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3763,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1118 7),Z1852,(R u115 Z2632 115)⟩,⟨⟨Z481,(R Z3920 u107 107),Z481,Z481⟩,(R u91 Z1353 91),Z2025,Z2809⟩,⟨⟨Z709,Z3998,Z709,Z709⟩,Z1481,(R Z2275 u100 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u91 Z926 91),Z4091,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1587,Z2383,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z4115,Z992,Z992⟩,(R Z1638 u128 128),(R Z2429 u107 107)⟩,⟨⟨Z315,Z3831,Z315,Z315⟩,Z1172,(R u6 Z1914 6),(R u115 Z2682 115)⟩,⟨⟨Z576,Z3946,Z576,Z576⟩,Z1394,(R (R Z2141 u41 41) u58 58),Z2846⟩,⟨⟨Z771,Z4023,Z771,Z771⟩,Z1510,(R Z2323 u125 125),Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3658,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1035,Z4137,Z1035,Z1035⟩,Z1693,(R Z2461 u64 64)⟩,⟨⟨(R u65 Z405 65),Z3878,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1213,(R u70 Z1950 70),Z2753⟩,⟨⟨Z622,Z3964,Z622,Z622⟩,Z1416,(R u59 Z2190 59),(R Z2907 u128 128)⟩,⟨⟨(R u65 Z828 65),Z4044,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1530,Z2341,Z3384⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3724,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u70 Z1089 70),Z4166,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1772 u51 51),(R u121 Z2532 121)⟩,⟨⟨Z446,Z3906,Z446,Z446⟩,(R (R Z1294 u25 25) u58 58),(R u71 Z1997 71),Z2783⟩,⟨⟨(R u70 Z670 70),Z3984,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,Z2237,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z876,Z4077,Z876,Z876⟩,(R u91 Z1566 91),Z2367,Z3445⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3778,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1127 7),Z1869,(R (R u115 Z2644 115) u123 123)⟩,⟨⟨(R u91 Z512 91),Z3924,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 Z1362 91),Z2039,Z2820⟩,⟨⟨(R u71 Z721 71),Z4006,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1485,Z2285,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u115 Z937 115),Z4097,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1608,Z2387,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,Z4121,Z1001,Z1001⟩,(R u1 Z1647 1),(R Z2434 u107 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3860,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1181,(R u6 Z1923 6),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z580,Z3952,Z580,Z580⟩,(R u91 Z1404 91),Z2152,Z2856⟩,⟨⟨Z784,Z4029,Z784,Z784⟩,Z1514,(R Z2328 u125 125),Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3689,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1043,Z4143,Z1043,Z1043⟩,(R u50 Z1701 50),Z2472⟩,⟨⟨Z417,Z3884,Z417,Z417⟩,(R u121 Z1252 121),(R u7 Z1962 7),Z2757⟩,⟨⟨(R Z631 u69 69),Z3972,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1420,Z2225,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z835 65),Z4049,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1536,Z2346,Z3412⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3738,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1097 70),Z1810,(R (R u50 (R Z2565 u49 49) 50) u58 58)⟩,⟨⟨Z460,Z3912,Z460,Z460⟩,Z1312,(R u71 Z2003 71),Z2794⟩,⟨⟨(R u70 Z677 70),Z3990,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,Z2242,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R Z896 u114 114),Z4081,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u91 Z1571 91),Z2372,Z3469⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3801,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1142 71),Z1881,(R u50 Z2658 50)⟩,⟨⟨Z534,Z3932,Z534,Z534⟩,(R (R u91 Z1372 91) u123 123),(R Z2062 u100 100),(R u115 Z2833 115)⟩,⟨⟨(R u71 Z729 71),Z4010,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,(R Z2300 u61 61),(R u59 Z3228 59)⟩,⟨⟨Z958,Z4101,Z958,Z958⟩,(R Z1613 u64 64),Z2392,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3618,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1011,(R Z4127 u107 107),Z1011,Z1011⟩,(R u65 Z1675 65),Z2439⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3864,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1193,(R u70 Z1935 70),Z2729⟩,⟨⟨Z599,(R Z3956 u100 100),Z599,Z599⟩,(R u91 Z1408 91),(R Z2164 u122 122),(R Z2881 u64 64)⟩,⟨⟨Z791,Z4034,Z791,Z791⟩,Z1519,Z2332,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3710,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1053 u69 69),Z4158,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,(R Z2484 u128 128)⟩,⟨⟨Z425,Z3898,Z425,Z425⟩,(R u121 Z1260 121),(R u7 Z1974 7),Z2761⟩,⟨⟨(R u6 Z650 6),Z3976,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1431,Z2229,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z846,(R Z4053 u107 107),Z846,Z846⟩,Z1550,Z2358,Z3427⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3759,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1103 70),Z1820,(R u115 Z2624 115)⟩,⟨⟨Z469,(R Z3916 u100 100),Z469,Z469⟩,(R Z1320 u122 122),Z2016,(R Z2804 u114 114)⟩,⟨⟨(R u7 Z697 7),Z3994,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1477 u125 125),Z2265,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z919 u27 27),Z4087,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1576,Z2378,Z3498⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3820,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1150 71),Z1889,(R u50 Z2662 50)⟩,⟨⟨Z553,Z3936,Z553,Z553⟩,Z1386,(R u121 Z2100 121),(R u115 Z2837 115)⟩,⟨⟨Z745,Z4014,Z745,Z745⟩,Z1494,Z2304,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z973,(R Z4105 u100 100),Z973,Z973⟩,Z1621,Z2398,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z978,(R Z4112 u100 100),Z978,Z978⟩,(R Z1635 u128 128),Z2418⟩,⟨⟨(R u71 Z312 71),Z3828,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1163,(R Z1901 u69 69),Z2667⟩,⟨⟨Z565,Z3942,Z565,Z565⟩,Z1391,(R (R Z2138 u41 41) u58 58),(R u115 Z2843 115)⟩,⟨⟨Z755,(R Z4020 u100 100),Z755,Z755⟩,Z1505,Z2315,Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3653,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1027 u5 5),Z4132,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1684 65),(R Z2458 u64 64)⟩,⟨⟨(R u65 Z396 65),Z3875,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1207,(R u70 Z1946 70),(R Z2750 u125 125)⟩,⟨⟨Z612,Z3961,Z612,Z612⟩,Z1413,(R u59 Z2180 59),Z2886⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4039,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1526,Z2337,Z3376⟩⟩,⟨⟨⟨Z161,Z3718,Z161,Z161⟩,⟨(R u6 Z1077 6),Z4163,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1746,(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨Z437,Z3903,Z437,Z437⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z1991 71),(R u50 Z2771 50)⟩,⟨⟨(R u70 Z664 70),Z3981,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1453 u25 25) u61 61),Z2234,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u50 Z860 50),Z4060,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1563,Z2363,Z3437⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3764,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1120 7),Z1854,(R u115 Z2633 115)⟩,⟨⟨(R Z500 u27 27),Z3921,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u91 Z1354 91),Z2028,Z2810⟩,⟨⟨(R u71 Z714 71),Z3999,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1482,Z2276,Z3204⟩,⟨⟨(R u115 Z928 115),(R Z4092 u107 107),(R u115 Z928 115),(R u115 Z928 115)⟩,Z1595,Z2384,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,Z4118,Z998,Z998⟩,(R Z1639 u128 128),(R Z2430 u107 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3832,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1174,(R u6 Z1918 6),Z2691⟩,⟨⟨Z577,Z3947,Z577,Z577⟩,Z1395,(R (R Z2142 u41 41) u58 58),Z2847⟩,⟨⟨Z772,Z4024,Z772,Z772⟩,Z1511,(R Z2325 u125 125),Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3660,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1037,Z4138,Z1037,Z1037⟩,(R u50 Z1696 50),Z2462⟩,⟨⟨(R u65 Z409 65),Z3879,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1951 70),(R u50 Z2754 50)⟩,⟨⟨Z625,Z3969,Z625,Z625⟩,Z1417,(R Z2192 u41 41),Z2908⟩,⟨⟨(R u65 Z830 65),Z4045,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1531,Z2342,Z3385⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3733,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1091 70),Z4167,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u115 Z1784 115),(R u50 Z2560 50)⟩,⟨⟨Z450,Z3907,Z450,Z450⟩,(R Z1295 u58 58),(R u71 Z1999 71),Z2787⟩,⟨⟨(R u70 Z673 70),Z3987,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1460,Z2238,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z882,(R Z4078 u100 100),Z882,Z882⟩,(R u91 Z1567 91),Z2368,Z3446⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3780,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1129 7),(R Z1874 u5 5),(R (R u115 Z2645 115) u123 123)⟩,⟨⟨(R Z522 u107 107),Z3929,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u91 Z1365 91),Z2045,Z2821⟩,⟨⟨(R u71 Z723 71),Z4007,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,Z2291,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u115 (R u91 Z939 91) 115),Z4098,(R u115 (R u91 Z939 91) 115),(R u115 (R u91 Z939 91) 115)⟩,(R Z1609 u64 64),Z2388,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1002,Z4122,Z1002,Z1002⟩,(R (R Z1661 u41 41) u49 49),Z2435⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3861,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1184,(R u6 Z1924 6),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z584,Z3953,Z584,Z584⟩,(R u91 Z1405 91),Z2154,Z2859⟩,⟨⟨Z786,Z4030,Z786,Z786⟩,Z1516,Z2329,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3690,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1045,Z4144,Z1045,Z1045⟩,(R u50 Z1705 50),Z2474⟩,⟨⟨Z421,Z3895,Z421,Z421⟩,(R u121 (R u91 Z1255 91) 121),(R u7 Z1965 7),(R u50 Z2758 50)⟩,⟨⟨(R u6 Z641 6),Z3973,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1421,Z2226,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z837 65),Z4050,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1537,Z2351,Z3415⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3746,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1099 70),Z1812,(R (R u50 (R Z2566 u49 49) 50) u58 58)⟩,⟨⟨Z463,Z3913,Z463,Z463⟩,(R Z1317 u122 122),(R u71 Z2004 71),(R Z2800 u114 114)⟩,⟨⟨(R u70 Z679 70),(R Z3991 u100 100),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,Z2243,Z3158⟩,⟨⟨(R Z897 u114 114),Z4082,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u91 Z1572 91),Z2374,Z3470⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3803,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1144 71),Z1883,(R u50 Z2659 50)⟩,⟨⟨Z550,Z3933,Z550,Z550⟩,(R (R u91 Z1373 91) u123 123),(R Z2063 u100 100),Z2834⟩,⟨⟨(R u71 Z730 71),Z4011,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1491,(R (R Z2301 u41 41) u61 61),(R u59 Z3230 59)⟩,⟨⟨Z962,(R Z4102 u100 100),Z962,Z962⟩,Z1614,Z2393,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3619,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1013,(R Z4128 u107 107),Z1013,Z1013⟩,(R u65 Z1676 65),Z2442⟩,⟨⟨Z368,Z3866,Z368,Z368⟩,Z1196,(R u70 Z1938 70),Z2730⟩,⟨⟨(R Z601 u5 5),Z3957,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1409 91),(R Z2166 u122 122),Z2882⟩,⟨⟨Z792,Z4035,Z792,Z792⟩,Z1520,Z2333,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3712,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1057,Z4159,Z1057,Z1057⟩,(R (R Z1742 u100 100) u114 114),(R Z2485 u128 128)⟩,⟨⟨Z427,Z3899,Z427,Z427⟩,(R u121 Z1261 121),(R u7 Z1976 7),Z2762⟩,⟨⟨(R u6 Z651 6),Z3977,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1436,Z2230,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u50 Z849 50),Z4054,(R u50 Z849 50),(R u50 Z849 50)⟩,(R Z1559 u27 27),Z2359,Z3432⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3760,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1105,Z1823,(R u115 Z2626 115)⟩,⟨⟨Z472,Z3917,Z472,Z472⟩,(R Z1321 u122 122),Z2019,(R Z2805 u114 114)⟩,⟨⟨(R u7 Z700 7),(R Z3995 u107 107),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),Z2268,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z922 u27 27) u51 51),Z4088,(R (R Z922 u27 27) u51 51),(R (R Z922 u27 27) u51 51)⟩,(R u91 Z1578 91),Z2379,Z3500⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3823,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1152 71),Z1890,(R u50 Z2663 50)⟩,⟨⟨Z557,Z3937,Z557,Z557⟩,Z1387,(R u121 Z2107 121),(R u115 Z2838 115)⟩,⟨⟨Z746,Z4015,Z746,Z746⟩,Z1496,Z2306,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z974,(R Z4108 u100 100),Z974,Z974⟩,Z1624,Z2410,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z984,(R Z4113 u107 107),Z984,Z984⟩,(R Z1636 u128 128),Z2422⟩,⟨⟨(R u71 Z313 71),Z3829,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1168,(R u6 Z1909 6),(R u115 Z2678 115)⟩,⟨⟨Z574,Z3943,Z574,Z574⟩,Z1392,(R Z2139 u41 41),(R u115 Z2844 115)⟩,⟨⟨Z758,Z4021,Z758,Z758⟩,Z1508,Z2317,Z3318⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3654,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1032,Z4135,Z1032,Z1032⟩,(R u65 Z1685 65),(R Z2459 u64 64)⟩,⟨⟨(R u65 Z399 65),Z3876,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1210,(R u70 Z1947 70),(R Z2751 u125 125)⟩,⟨⟨Z616,Z3962,Z616,Z616⟩,Z1414,Z2188,Z2888⟩,⟨⟨(R u65 Z821 65),Z4040,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1528,Z2339,Z3378⟩⟩,⟨⟨⟨Z162,Z3719,Z162,Z162⟩,⟨Z1079,Z4164,Z1079,Z1079⟩,Z1748,(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z440,Z3904,Z440,Z440⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z1993 71),Z2781⟩,⟨⟨(R u70 Z667 70),Z3982,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,Z2235,Z3098⟩,⟨⟨(R u50 Z863 50),Z4061,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1564,Z2365,Z3439⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3775,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1122 7),Z1860,(R (R u115 Z2641 115) u123 123)⟩,⟨⟨(R u91 Z503 91),Z3922,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u91 Z1356 91),Z2033,Z2814⟩,⟨⟨(R u71 Z717 71),Z4000,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1483,Z2278,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u91 Z929 91),Z4093,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1601,Z2385,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3609,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,Z4119,Z999,Z999⟩,Z1640,(R Z2431 u107 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3854,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1176,(R u6 Z1920 6),(R (R Z2699 u100 100) u114 114)⟩,⟨⟨Z578,Z3948,Z578,Z578⟩,(R u91 Z1402 91),(R Z2143 u58 58),(R u115 Z2849 115)⟩,⟨⟨Z775,Z4027,Z775,Z775⟩,Z1512,(R Z2326 u125 125),Z3324⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3661,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1039,Z4139,Z1039,Z1039⟩,Z1698,Z2466⟩,⟨⟨(R u65 Z411 65),Z3880,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1249 121),Z1952,Z2755⟩,⟨⟨(R Z627 u69 69),Z3970,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1418,Z2223,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z832 65),Z4046,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1533,Z2343,Z3388⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3735,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),(R (R Z1794 u100 100) u107 107),(R (R u50 (R Z2562 u49 49) 50) u58 58)⟩,⟨⟨Z457,Z3908,Z457,Z457⟩,Z1296,(R u71 Z2000 71),Z2788⟩,⟨⟨(R u70 Z674 70),Z3988,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,Z2240,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z894 u114 114),Z4079,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1569,Z2369,Z3458⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3782,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1130 7),(R Z1875 u5 5),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z527,Z3930,Z527,Z527⟩,(R (R u91 Z1370 91) u123 123),(R Z2059 u100 100),(R Z2831 u51 51)⟩,⟨⟨(R u71 Z726 71),Z4008,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,(R (R Z2297 u41 41) u61 61),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u115 (R u91 Z942 91) 115),Z4099,(R u115 (R u91 Z942 91) 115),(R u115 (R u91 Z942 91) 115)⟩,(R Z1610 u64 64),Z2389,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,(R Z4123 u107 107),Z1003,Z1003⟩,(R u65 Z1670 65),Z2436⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3862,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1186,(R u6 Z1925 6),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z590,Z3954,Z590,Z590⟩,(R u91 Z1406 91),Z2156,Z2875⟩,⟨⟨Z787,Z4031,Z787,Z787⟩,Z1517,Z2330,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3707,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1048,Z4145,Z1048,Z1048⟩,(R u50 Z1707 50),Z2479⟩,⟨⟨Z422,Z3896,Z422,Z422⟩,(R u121 (R u91 Z1257 91) 121),(R u7 Z1967 7),(R u50 Z2759 50)⟩,⟨⟨(R u6 Z644 6),Z3974,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1427,Z2227,(R u121 Z2943 121)⟩,⟨⟨Z840,(R Z4051 u100 100),Z840,Z840⟩,Z1538,Z2356,Z3417⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3756,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1100 70),Z1816,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z466,Z3914,Z466,Z466⟩,(R Z1318 u122 122),Z2005,(R Z2801 u114 114)⟩,⟨⟨Z686,(R Z3992 u100 100),Z686,Z686⟩,Z1471,Z2261,Z3178⟩,⟨⟨Z898,Z4085,Z898,Z898⟩,(R u91 Z1573 91),Z2376,Z3477⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3805,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1146 71),Z1884,(R u50 Z2660 50)⟩,⟨⟨Z551,Z3934,Z551,Z551⟩,(R (R u91 Z1374 91) u123 123),(R u121 Z2096 121),Z2835⟩,⟨⟨(R u71 Z732 71),Z4012,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1492,(R (R Z2302 u41 41) u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z963,(R (R Z4103 u100 100) u107 107),Z963,Z963⟩,Z1615,Z2394,Z3546⟩⟩⟩,⟨⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z1019,(R Z4129 u107 107),Z1019,Z1019⟩,(R u65 Z1679 65),Z2450⟩,⟨⟨(R u1 Z370 1),Z3868,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1200,(R u70 Z1940 70),Z2739⟩,⟨⟨(R Z602 u5 5),Z3958,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1410 91),(R Z2167 u122 122),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z795 1),(R Z4036 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1522,Z2334,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3713,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1069 6),Z4160,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1743 u100 100) u114 114),(R Z2486 u128 128)⟩,⟨⟨Z431,Z3900,Z431,Z431⟩,Z1269,(R u7 Z1977 7),(R u50 Z2764 50)⟩,⟨⟨(R u6 Z653 6),Z3978,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1442,Z2231,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u50 Z854 50),Z4055,(R u50 Z854 50),(R u50 Z854 50)⟩,(R Z1560 u27 27),Z2360,Z3433⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3761,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1113 7),Z1824,(R u115 Z2627 115)⟩,⟨⟨Z474,Z3918,Z474,Z474⟩,(R u91 Z1349 91),Z2022,Z2806⟩,⟨⟨(R u7 Z703 7),(R Z3996 u107 107),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1479 u125 125),(R (R Z2271 u100 100) u107 107),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R (R Z923 u27 27) u51 51),Z4089,(R (R Z923 u27 27) u51 51),(R (R Z923 u27 27) u51 51)⟩,(R u91 Z1579 91),Z2381,Z3501⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3824,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1153 71),Z1892,Z2664⟩,⟨⟨Z560,Z3938,Z560,Z560⟩,Z1388,(R u121 Z2109 121),(R u115 Z2839 115)⟩,⟨⟨Z749,Z4016,Z749,Z749⟩,Z1497,Z2309,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z975,(R Z4109 u100 100),Z975,Z975⟩,Z1625,Z2411,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3593,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z990,Z4114,Z990,Z990⟩,(R Z1637 u128 128),Z2424⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3830,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1170,(R u6 Z1912 6),(R u115 Z2680 115)⟩,⟨⟨Z575,Z3944,Z575,Z575⟩,Z1393,(R (R Z2140 u41 41) u58 58),(R u115 Z2845 115)⟩,⟨⟨Z760,(R Z4022 u107 107),Z760,Z760⟩,Z1509,Z2320,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3656,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1034,Z4136,Z1034,Z1034⟩,Z1687,(R Z2460 u64 64)⟩,⟨⟨(R u65 Z403 65),Z3877,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1212,(R u70 Z1949 70),(R Z2752 u125 125)⟩,⟨⟨Z618,Z3963,Z618,Z618⟩,Z1415,(R u59 Z2189 59),(R Z2906 u128 128)⟩,⟨⟨(R u65 Z824 65),Z4043,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1529,Z2340,Z3382⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3721,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u70 Z1086 70),Z4165,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1751,(R u121 Z2531 121)⟩,⟨⟨Z443,Z3905,Z443,Z443⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z1994 71),Z2782⟩,⟨⟨(R u70 Z668 70),Z3983,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,Z2236,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z873,Z4062,Z873,Z873⟩,(R u91 Z1565 91),Z2366,Z3443⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3776,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1124 7),Z1866,(R (R u115 Z2642 115) u123 123)⟩,⟨⟨(R u91 Z506 91),Z3923,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 Z1359 91),Z2035,Z2815⟩,⟨⟨(R u71 Z720 71),Z4005,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1484,Z2280,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u115 (R u91 Z933 91) 115),Z4094,(R u115 (R u91 Z933 91) 115),(R u115 (R u91 Z933 91) 115)⟩,Z1604,Z2386,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3611,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1000,Z4120,Z1000,Z1000⟩,(R u1 Z1644 1),(R Z2433 u107 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3859,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1178,(R u6 Z1921 6),Z2700⟩,⟨⟨Z579,Z3951,Z579,Z579⟩,(R u91 Z1403 91),Z2144,(R u115 Z2850 115)⟩,⟨⟨Z781,Z4028,Z781,Z781⟩,Z1513,(R Z2327 u125 125),Z3331⟩⟩,⟨⟨⟨Z88,Z3675,Z88,Z88⟩,⟨Z1041,Z4142,Z1041,Z1041⟩,(R u50 Z1699 50),Z2468⟩,⟨⟨(R u65 Z412 65),Z3881,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1251 121),Z1958,Z2756⟩,⟨⟨(R Z628 u69 69),Z3971,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1419,Z2224,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z834 65),Z4047,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1534,Z2345,Z3407⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3737,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1095 70),Z1807,(R (R u50 (R Z2563 u49 49) 50) u58 58)⟩,⟨⟨Z459,Z3911,Z459,Z459⟩,Z1307,(R u71 Z2002 71),Z2793⟩,⟨⟨(R u70 Z676 70),Z3989,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1465,Z2241,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R Z895 u114 114),(R Z4080 u107 107),(R Z895 u114 114),(R Z895 u114 114)⟩,Z1570,Z2371,Z3467⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3783,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1139 71),Z1880,Z2647⟩,⟨⟨Z533,Z3931,Z533,Z533⟩,(R (R u91 Z1371 91) u123 123),(R Z2060 u100 100),(R Z2832 u51 51)⟩,⟨⟨(R u71 Z727 71),Z4009,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,(R (R Z2299 u41 41) u61 61),Z3211⟩,⟨⟨Z951,Z4100,Z951,Z951⟩,(R Z1612 u64 64),Z2390,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,(R Z4124 u107 107),Z1004,Z1004⟩,(R u65 Z1673 65),Z2437⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3863,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1191,Z1926,Z2727⟩,⟨⟨Z596,(R Z3955 u100 100),Z596,Z596⟩,(R u91 Z1407 91),Z2161,(R Z2880 u64 64)⟩,⟨⟨Z789,Z4032,Z789,Z789⟩,Z1518,Z2331,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3708,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1051 u69 69),Z4146,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u50 Z1710 50),(R Z2482 u128 128)⟩,⟨⟨Z424,Z3897,Z424,Z424⟩,(R u121 (R u91 Z1258 91) 121),(R u7 Z1973 7),(R u50 Z2760 50)⟩,⟨⟨(R u6 Z648 6),Z3975,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,Z2228,(R u121 Z2944 121)⟩,⟨⟨Z845,Z4052,Z845,Z845⟩,Z1544,Z2357,Z3425⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3758,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1102 70),Z1817,(R u115 Z2621 115)⟩,⟨⟨Z468,(R Z3915 u100 100),Z468,Z468⟩,(R Z1319 u122 122),Z2011,(R Z2802 u114 114)⟩,⟨⟨(R u7 Z694 7),Z3993,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1476 u125 125),Z2262,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z899,Z4086,Z899,Z899⟩,Z1575,Z2377,Z3485⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3806,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1148 71),Z1886,(R u50 Z2661 50)⟩,⟨⟨Z552,Z3935,Z552,Z552⟩,Z1375,(R u121 Z2098 121),Z2836⟩,⟨⟨Z739,Z4013,Z739,Z739⟩,Z1493,Z2303,Z3257⟩,⟨⟨Z972,(R Z4104 u100 100),Z972,Z972⟩,Z1618,Z2395,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3627,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1022,(R Z4130 u107 107),Z1022,Z1022⟩,(R u65 Z1681 65),(R Z2456 u64 64)⟩,⟨⟨(R u1 Z373 1),Z3873,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1202,(R u70 Z1941 70),(R Z2747 u125 125)⟩,⟨⟨Z609,(R Z3959 u107 107),Z609,Z609⟩,(R u91 Z1411 91),(R Z2168 u122 122),(R Z2884 u64 64)⟩,⟨⟨(R u1 Z798 1),Z4037,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1523,Z2335,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3715,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1071 6),Z4161,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1744 u114 114),(R Z2487 u128 128)⟩,⟨⟨Z433,Z3901,Z433,Z433⟩,Z1286,(R u7 Z1978 7),(R u50 Z2765 50)⟩,⟨⟨Z656,Z3979,Z656,Z656⟩,(R (R Z1450 u25 25) u61 61),Z2232,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z856,Z4058,Z856,Z856⟩,(R u91 Z1561 91),Z2361,Z3434⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3762,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1116 7),Z1825,(R u115 Z2630 115)⟩,⟨⟨Z478,(R Z3919 u107 107),Z478,Z478⟩,(R u91 Z1350 91),Z2023,Z2808⟩,⟨⟨(R u7 Z706 7),Z3997,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1480 u125 125),(R (R Z2274 u100 100) u107 107),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R (R Z924 u27 27) u51 51),(R Z4090 u100 100),(R (R Z924 u27 27) u51 51),(R (R Z924 u27 27) u51 51)⟩,Z1584,Z2382,Z3503⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3826,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1155 71),Z1895,Z2665⟩,⟨⟨Z562,Z3940,Z562,Z562⟩,Z1389,(R Z2112 u107 107),Z2840⟩,⟨⟨Z751,Z4018,Z751,Z751⟩,Z1499,Z2311,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z976,(R Z4110 u100 100),Z976,Z976⟩,Z1630,Z2412,Z3569⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
