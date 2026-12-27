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
private def s2475908 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11274616849) (lf 155653) (lf 155653)) (lf 129205167038635) (lf 129206509461699) (lf 16040943823)) (node (node (lf 1187857) (lf 12482953274) (lf 1187857) (lf 1187857)) (lf 11363464596172608667668) (lf 12617996333166656798742) (lf 3227907)) (node (lf 1269787) (lf 103916399648923) (lf 123709890928797) (lf 3309887)) (node (lf 8265006124671624773776) (lf 17114325151) (lf 130857454813382) (lf 3359103))) (node (node (node (lf 172037) (lf 15704342545) (lf 172037) (lf 172037)) (lf 15906218155) (lf 15906513101) (lf 132507192107185)) (node (node (lf 14161207443) (lf 14227783764) (lf 14161207443) (lf 14161207443)) (lf 12416508055) (lf 14564368537) (lf 3211535)) (node (lf 981871590655615122) (lf 68723570860061) (lf 53332690001951) (lf 3424597)) (node (lf 3557072931) (lf 869299194036617376) (lf 16712081641) (lf 12885991488))) (node (node (node (lf 6198790635083801870468) (lf 119856968712216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702699) (lf 14966972615) (lf 16712007896)) (node (node (lf 117110136316053) (lf 128657491050586) (lf 117110136316053) (lf 117110136316053)) (lf 35737953443865) (lf 121510733439131) (lf 3490077)) (node (lf 14832345237) (lf 106115557138605) (lf 53332690051153) (lf 3375461)) (node (lf 11745435815) (lf 11953868503918561476612) (lf 7584194667) (lf 16912523388))) (node (node (node (lf 918828892453732484) (lf 136350717116456) (lf 918828892453732484) (lf 918828892453732484)) (lf 106114751783085) (lf 1744981) (lf 16980345020)) (node (node (lf 18143619768341) (lf 139654083887216) (lf 18143619768341) (lf 18143619768341)) (lf 136901614280873) (lf 51133398294557) (lf 3162411)) (node (lf 14966579351) (lf 69823216705567) (lf 1925347) (lf 3252619)) (node (lf 89464347826477860678565896) (lf 1044953874094915720) (lf 1135039063399415980) (lf 704519)))) (node (node (node (node (lf 1204357) (lf 12482723857) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 1053955576194228418) (lf 17114718415)) (node (node (lf 663569) (lf 131953878499386) (lf 663569) (lf 663569)) (lf 1387141674136010772) (lf 48934106603545) (lf 3482023)) (node (lf 50031738707987) (lf 855787295844221082) (lf 139103053717661) (lf 3440961)) (node (lf 11208532131) (lf 35738221944865) (lf 130857051930790) (lf 1106053))) (node (node (node (lf 1220741) (lf 16643981329) (lf 1220741) (lf 1220741)) (lf 12684992677) (lf 8707854109071898132676) (lf 1085498367919390896)) (node (node (lf 1220629) (lf 131955623329876) (lf 1220629) (lf 1220629)) (lf 104465954128038) (lf 136904298930329) (lf 3178773)) (node (lf 4093878299) (lf 68723839311901) (lf 52232909938719) (lf 3424599)) (node (lf 3557138469) (lf 13356277955) (lf 1925227) (lf 1089622))) (node (node (node (lf 237573) (lf 136349643374616) (lf 237573) (lf 237573)) (lf 11745452199) (lf 62128917192783) (lf 136904768684216)) (node (node (lf 7822230220957683957892) (lf 139652607492186) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953526453) (lf 120410684874907) (lf 3211553)) (node (lf 4228112411) (lf 139101174472861) (lf 12986944728738600517712) (lf 3506533)) (node (lf 1368227) (lf 1630279) (lf 7315742797) (lf 1187975))) (node (node (node (lf 385055) (lf 105565196386356) (lf 385055) (lf 385055)) (lf 8855234388183685070992) (lf 1531274456545656852) (lf 8523604031)) (node (lf 84628054252196339615170568) (lf 136902151184537) (lf 68725987057693) (lf 3440941)) (node (lf 53328528793625) (lf 140200686117051) (lf 15772442787) (lf 3473785)) (node (lf 8560118005452542083208) (lf 50033081294923) (lf 1957999) (lf 15033171975)))) (node (node (node (node (lf 1335431) (lf 14227767313) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 6241755205) (lf 62129856913489)) (node (node (lf 1712273) (lf 12885606464) (lf 1712273) (lf 1712273)) (lf 846777897163571364) (lf 66526963769429) (lf 3178761)) (node (lf 120407194837147) (lf 1548349) (lf 9298167940976811278492) (lf 3178821)) (node (lf 12013854883) (lf 11806208975238511067168) (lf 8121032745) (lf 10201636888))) (node (node (node (lf 188423) (lf 17046683665) (lf 188423) (lf 188423)) (lf 3288719403) (lf 7449731147) (lf 1859763)) (node (node (lf 29139004497941) (lf 14630469718) (lf 29139004497941) (lf 29139004497941)) (lf 104465551376534) (lf 52232909840411) (lf 3375385)) (node (lf 85837127663781805736280084) (lf 106115557187757) (lf 140202833862863) (lf 3318163)) (node (lf 774711505958748292) (lf 13624729795) (lf 131407546245323) (lf 15033475168))) (node (node (node (lf 1417361) (lf 102265856147496) (lf 1417361) (lf 1417361)) (lf 16040452263) (lf 16175079633) (lf 208915598770268)) (node (node (lf 47830836387863) (lf 138553498501216) (lf 47830836387863) (lf 47830836387863)) (lf 12953526441) (lf 990912328639266970) (lf 3211559)) (node (lf 10805829787) (lf 9298023808194401697964) (lf 123710025212121) (lf 3457387)) (node (lf 57727112241161) (lf 1695943) (lf 139104396091627) (lf 11275395112))) (node (node (node (lf 1695889) (lf 123157382692916) (lf 1695889) (lf 1695889)) (lf 12148170915) (lf 121510330671253) (lf 17114710206)) (node (lf 119307817394327) (lf 34638710399003) (lf 123709890977949) (lf 3424565)) (node (lf 53330676293661) (lf 140200686117039) (lf 195720049623076) (lf 3219847)) (node (lf 58826892337187) (lf 12175256455500821782594) (lf 16175194347) (lf 16107233392)))) (node (node (node (node (lf 1597603) (lf 14630469649) (lf 1597603) (lf 1597603)) (lf 90673421238059478307651620) (lf 14832738507) (lf 13577312605488510795824)) (node (node (lf 10134659219) (lf 131954281152576) (lf 10134659219) (lf 10134659219)) (lf 846777897163456660) (lf 15101272277) (lf 3260685)) (node (lf 120407194820755) (lf 68723839311931) (lf 53332690034767) (lf 3195211)) (node (lf 1351717) (lf 7121298999747529801888) (lf 16175145129) (lf 12080685108))) (node (node (node (lf 1368199) (lf 102264782405656) (lf 1368199) (lf 1368199)) (lf 4228243499) (lf 16040730831) (lf 991319)) (node (node (lf 83418980732527781374738436) (lf 16643981398) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 66524816023605) (lf 122610379350227) (lf 3490073)) (node (lf 14832345243) (lf 103916399665309) (lf 1008928926708908190) (lf 3473761)) (node (lf 1368103) (lf 1613893) (lf 1071986469458493610) (lf 16107217008))) (node (node (node (lf 1679493) (lf 119858042454056) (lf 1679493) (lf 1679493)) (lf 62126769446959) (lf 14295916691) (lf 1711436585126035516)) (node (node (lf 10671562903) (lf 138554169589866) (lf 10671562903) (lf 10671562903)) (lf 16711622825) (lf 68725987057755) (lf 3424553)) (node (lf 10671579287) (lf 1564735) (lf 1013431976714764496) (lf 3441009)) (node (lf 89462576903014139050622984) (lf 14027382921) (lf 139104127639725) (lf 12885426183))) (node (node (node (lf 1433759) (lf 138550545711156) (lf 1433759) (lf 1433759)) (lf 1466515) (lf 990909030104334484) (lf 3162371)) (node (lf 7969714099905612644488) (lf 1414164371881811994) (lf 139103053766861) (lf 3359035)) (node (lf 123708011454623) (lf 17114325179) (lf 16040927399) (lf 3441021)) (node (lf 10994520702001000833058) (lf 120410282221763) (lf 16175194287) (lf 17046683655))))) (node (node (node (node (node (lf 286725) (lf 11275477032) (lf 286725) (lf 286725)) (lf 102816082649251) (lf 129207314800843) (lf 16040943791)) (node (node (lf 139273) (lf 119859250413626) (lf 139273) (lf 139273)) (lf 1387141674337476644) (lf 1777753) (lf 3285391)) (node (lf 32437539397651) (lf 103916399583387) (lf 139103322218701) (lf 3350935)) (node (lf 8265006124671490523280) (lf 9371810785588751483038) (lf 130857454813350) (lf 3383707))) (node (node (node (lf 303109) (lf 15704662122) (lf 303109) (lf 303109)) (lf 11879686309) (lf 14832738501) (lf 1085498367919587536)) (node (node (lf 12013756563) (lf 119860995244116) (lf 12013756563) (lf 12013756563)) (lf 12819259559) (lf 136903762026649) (lf 3260687)) (node (lf 981886983818403986) (lf 35738221977645) (lf 69825498701903) (lf 3473749)) (node (lf 29140078370853) (lf 869298094524989600) (lf 136905372803241) (lf 14227767301))) (node (node (node (lf 237585) (lf 123155503644696) (lf 237585) (lf 237585)) (lf 11879702695) (lf 16040714439) (lf 16712007864)) (node (node (lf 117110136348821) (lf 131956025983066) (lf 117110136348821) (lf 117110136348821)) (lf 66524816023593) (lf 121510733373595) (lf 3359007)) (node (lf 14832607389) (lf 106115557138589) (lf 53332690051105) (lf 3391845)) (node (lf 11745435815) (lf 14295802051) (lf 68727060930667) (lf 17046683653))) (node (node (node (lf 253969) (lf 138549740404776) (lf 253969) (lf 253969)) (lf 132503030849705) (lf 1531274456747122756) (lf 139104060407996)) (node (node (lf 31338296188951) (lf 138555109113976) (lf 31338296188951) (lf 31338296188951)) (lf 136901614280857) (lf 53332555767885) (lf 3195179)) (node (lf 14966841503) (lf 11732696719620923834398) (lf 1859779) (lf 3408249)) (node (lf 128104984289447) (lf 1044953874766020744) (lf 1080994218401956012) (lf 1106006)))) (node (node (node (node (lf 1335429) (lf 12483436602) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 5436448843) (lf 17114718383)) (node (node (lf 1187977) (lf 136351925076026) (lf 1187977) (lf 1187977)) (lf 11363464596172608667668) (lf 66526963769431) (lf 3514795)) (node (lf 10404224882845128286226) (lf 855787295844155546) (lf 9298167940976811344076) (lf 3473729)) (node (lf 11476967587) (lf 96716463925156082222497824) (lf 1908841) (lf 1187845))) (node (node (node (lf 1351813) (lf 16644186232) (lf 1351813) (lf 1351813)) (lf 15906218149) (lf 1695823) (lf 1085498367650955440)) (node (node (lf 46730922074131) (lf 136353669906516) (lf 46730922074131) (lf 46730922074131)) (lf 104465954128022) (lf 16711884953) (lf 3277077)) (node (lf 2214830101) (lf 68723570810925) (lf 123710025195727) (lf 3359067)) (node (lf 99517145063587) (lf 13624713411) (lf 1630363545496281162) (lf 14630469637))) (node (node (node (lf 368645) (lf 138548666662936) (lf 368645) (lf 368645)) (lf 12819226795) (lf 62128917192781) (lf 136904768684216)) (node (node (lf 7822230220957885309060) (lf 128657893703776) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12416622761) (lf 999920078253867210) (lf 3277089)) (node (lf 6375596055) (lf 139100905971885) (lf 12986944728738600517664) (lf 3539301)) (node (lf 1433767) (lf 1468216364241534982) (lf 7315742765) (lf 10200743943))) (node (node (node (lf 9961593105864873607174) (lf 116560312827956) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8855301943827497320592) (lf 12544200349672429617172) (lf 1720444884026638398)) (node (lf 84628054252200188107210760) (lf 136901614182553) (lf 123709890978005) (lf 3457325)) (node (lf 53330676293663) (lf 12953575599) (lf 7046996005) (lf 3506553)) (node (lf 8560118009301034123400) (lf 58829979623499) (lf 69826572574827) (lf 15033491552)))) (node (node (node (node (lf 1597575) (lf 14228267092) (lf 1597575) (lf 1597575)) (lf 3020251173) (lf 7315628109) (lf 13577312605488510992464)) (node (node (lf 1204243) (lf 119859653066816) (lf 1204243) (lf 1204243)) (lf 846777897163571348) (lf 53332287332377) (lf 3211529)) (node (lf 102814874558611) (lf 35738222026805) (lf 9298167940976408625308) (lf 3342661)) (node (lf 12013887651) (lf 11806208974138999439392) (lf 66528037642281) (lf 11274616837))) (node (node (node (lf 581639) (lf 17046839422) (lf 581639) (lf 581639)) (lf 3288719399) (lf 14027448523) (lf 1728691)) (node (node (lf 46731190542357) (lf 15033172054) (lf 46731190542357) (lf 46731190542357)) (lf 1515577) (lf 1558297154291458122) (lf 3408153)) (node (lf 10805813403) (lf 106115557187741) (lf 140202833862815) (lf 3375457)) (node (lf 810740302977712260) (lf 14161633475) (lf 131407411962027) (lf 15704342533))) (node (node (node (lf 1679505) (lf 105564391079976) (lf 1679505) (lf 1679505)) (lf 16040583343) (lf 8855446076609906966672) (lf 208915598770236)) (node (node (lf 10256524826167014998022) (lf 139653010145376) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12953526425) (lf 999919527894007962) (lf 3260711)) (node (lf 10805829783) (lf 9298023808194401697948) (lf 123710025179345) (lf 3285391)) (node (lf 31339370061861) (lf 13893165251) (lf 132507057873101) (lf 12080021511))) (node (node (node (lf 1302663) (lf 128654940913716) (lf 1302663) (lf 1302663)) (lf 12148170899) (lf 990910679573217476) (lf 17114579134)) (node (lf 119309428007063) (lf 33539064422427) (lf 121510733455565) (lf 3473717)) (node (lf 53330676293657) (lf 140200686117023) (lf 195720318058532) (lf 3375485)) (node (lf 58827831877675) (lf 12175328513094859710530) (lf 140203907735787) (lf 16643981319)))) (node (node (node (node (lf 873787397950718084) (lf 14630920282) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686315) (lf 15906480331) (lf 13577312605488242360368)) (node (node (lf 10403094675) (lf 136352327729216) (lf 10403094675) (lf 10403094675)) (lf 12416606375) (lf 136904298930389) (lf 3293453)) (node (lf 120409073901723) (lf 33539064504365) (lf 69825498701915) (lf 3211601)) (node (lf 24741763391523) (lf 869299194305118384) (lf 2040041) (lf 12482723845))) (node (node (node (lf 1630343) (lf 105563317338136) (lf 1630343) (lf 1630343)) (lf 4228243495) (lf 13893198023) (lf 1040471)) (node (node (lf 99516071190675) (lf 16912449622) (lf 99516071190675) (lf 99516071190675)) (lf 31339638497305) (lf 122610379350219) (lf 3195163)) (node (lf 12684894365) (lf 139100906021045) (lf 1144037465621381278) (lf 3490145)) (node (lf 1324080283297005574) (lf 46734412128323) (lf 1062978719843958954) (lf 16643981317))) (node (node (node (lf 1417373) (lf 123156577386536) (lf 1417373) (lf 1417373)) (lf 35737416605737) (lf 14698569923) (lf 139104127525053)) (node (node (lf 10671546515) (lf 139653681234026) (lf 10671546515) (lf 10671546515)) (lf 16711622809) (lf 53332555816989) (lf 3457321)) (node (lf 12819095707) (lf 35738356244527) (lf 1013431976714698912) (lf 3457393)) (node (lf 89464347826477860678582308) (lf 15637979273) (lf 139104396091597) (lf 12886007872))) (node (node (node (lf 1695903) (lf 139650057355316) (lf 1695903) (lf 1695903)) (lf 12550824099) (lf 990910679573102740) (lf 3187075)) (node (lf 7969822186296669536392) (lf 1414163272302936090) (lf 139103053766813) (lf 3391803)) (node (lf 123708011454617) (lf 140200551866543) (lf 16040878247) (lf 3473789)) (node (lf 10994736874783114616866) (lf 129206375243971) (lf 140203907735759) (lf 17046757502))))) (node (node (node (node (node (lf 286739) (lf 12080021521) (lf 286739) (lf 286739)) (lf 129204361715875) (lf 129207314768067) (lf 140203773485263)) (node (node (lf 270353) (lf 123157785346106) (lf 270353) (lf 270353)) (lf 1387141674337476628) (lf 53332287348821) (lf 3416479)) (node (lf 50031738724379) (lf 105015911276699) (lf 139103322218653) (lf 3375425)) (node (lf 2885984291) (lf 1581121) (lf 127558517047462) (lf 57349))) (node (node (node (lf 565253) (lf 16107044881) (lf 565253) (lf 565253)) (lf 12685025453) (lf 15906480325) (lf 1085498367919587504)) (node (node (lf 14161240211) (lf 123159530176596) (lf 14161240211) (lf 14161240211)) (lf 12819259543) (lf 16711950553) (lf 3293455)) (node (lf 1286173) (lf 68723839311925) (lf 69825498701855) (lf 3490133)) (node (lf 3020234789) (lf 1597507) (lf 16175145129) (lf 14228168788))) (node (node (node (lf 368657) (lf 128653061865496) (lf 368657) (lf 368657)) (lf 12819243183) (lf 16040845519) (lf 16711876792)) (node (node (lf 6641530511650192507012) (lf 136354072559706) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524816023577) (lf 122610245066907) (lf 3408159)) (node (lf 1302559) (lf 139101174472885) (lf 53332690018337) (lf 3424613)) (node (lf 1384615) (lf 14295867589) (lf 62129722712109) (lf 17046741118))) (node (node (node (lf 385041) (lf 139649252048936) (lf 385041) (lf 385041)) (lf 132504104607913) (lf 1531274456747122708) (lf 2089087)) (node (node (lf 48930482233367) (lf 139654620758136) (lf 48930482233367) (lf 48930482233367)) (lf 106115288604825) (lf 68725987057749) (lf 3260715)) (node (lf 1318945) (lf 12953575611) (lf 1859747) (lf 3424633)) (node (lf 8560118009301034123428) (lf 1044953874766004360) (lf 1135037413930401964) (lf 14630469639)))) (node (node (node (node (lf 1597573) (lf 12885426193) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 5167996997) (lf 9372026984762365821102)) (node (node (lf 1319057) (lf 139650460008506) (lf 1319057) (lf 1319057)) (lf 103916265447589) (lf 53332287348761) (lf 3547567)) (node (lf 10404368998033204142098) (lf 846779546229620890) (lf 8265136760400524181660) (lf 3522881)) (node (lf 15235063971) (lf 11806208975238779568176) (lf 8121098345) (lf 1187973))) (node (node (node (lf 1613957) (lf 16912449553) (lf 1613957) (lf 1613957)) (lf 15906349229) (lf 5436465227) (lf 1085497268139327664)) (node (node (lf 46731190509587) (lf 138552693194836) (lf 46731190509587) (lf 46731190509587)) (lf 101167016493206) (lf 1117015867454554264) (lf 3211543)) (node (lf 4093878293) (lf 68723570810909) (lf 140202833862875) (lf 3391835)) (node (lf 99517413499043) (lf 14161584323) (lf 1630363545496281130) (lf 14630821978))) (node (node (node (lf 9887797121271134814212) (lf 139648178307096) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452267) (lf 12396644407632502292496) (lf 2072701)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (lf 12416622745) (lf 999920078253867162) (lf 3359011)) (node (lf 6375858207) (lf 139100905971869) (lf 12986944728738332016672) (lf 3359083)) (node (lf 1384489) (lf 13893165251) (lf 8389533805) (lf 10201653272))) (node (node (node (lf 1302673) (lf 12080300084) (lf 1302673) (lf 1302673)) (lf 1482931) (lf 121510599237843) (lf 140203773386943)) (node (lf 84628054252200188107194376) (lf 9150449853405299277976) (lf 123709890977997) (lf 3375413)) (node (lf 35736342732825) (lf 12953575583) (lf 195720318353476) (lf 3539321)) (node (lf 8560118009301034107016) (lf 58829979639883) (lf 62129856929871) (lf 15704342535)))) (node (node (node (node (lf 1335443) (lf 704529) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 14027432139) (lf 13577312605488510992432)) (node (node (lf 1812111379) (lf 123158187999296) (lf 1812111379) (lf 1812111379)) (lf 828761849185206420) (lf 66526426865689) (lf 3178765)) (node (lf 120409073885339) (lf 35738222026797) (lf 1826911) (lf 3211591)) (node (lf 15235113123) (lf 106115691389105) (lf 16712081641) (lf 11275378728))) (node (node (node (lf 1122439) (lf 92369177608216) (lf 1122439) (lf 1122439)) (lf 7449485359) (lf 14027448519) (lf 15168323762)) (node (node (lf 46732801155093) (lf 15704342614) (lf 46732801155093) (lf 46732801155093)) (lf 35737953542185) (lf 1558297154291458074) (lf 3424537)) (node (lf 10537361557) (lf 139101174472891) (lf 140202699612367) (lf 3408225)) (node (lf 810742502000967812) (lf 15235375299) (lf 1071986469458690250) (lf 15704563818))) (node (node (node (lf 1286277) (lf 116559507521576) (lf 1286277) (lf 1286277)) (lf 1450033) (lf 14698586323) (lf 208915598639164)) (node (node (lf 10256777031044682629126) (lf 131957099724906) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16711688377) (lf 1810525) (lf 3375401)) (node (lf 12819112095) (lf 9298023808194401632412) (lf 123710025179297) (lf 3375473)) (node (lf 26940786647049) (lf 13356277897) (lf 132507057873069) (lf 12080701492))) (node (node (node (lf 1433735) (lf 131953475846196) (lf 1433735) (lf 1433735)) (lf 1532083) (lf 990910679573217428) (lf 140203706269886)) (node (lf 119309428007061) (lf 34638576050203) (lf 139103053766869) (lf 3506485)) (node (lf 87045020344130017658339344) (lf 12819325103) (lf 1603340847951675428) (lf 3391869)) (node (lf 58827831894059) (lf 120410416455883) (lf 17114734831) (lf 16644104312)))) (node (node (node (node (lf 1089541) (lf 15033171985) (lf 1089541) (lf 1089541)) (lf 11611234469) (lf 14027432133) (lf 13577312604388730732592)) (node (node (lf 14161191059) (lf 138551351017536) (lf 14161191059) (lf 14161191059)) (lf 12819308711) (lf 123709622493337) (lf 3326221)) (node (lf 120409073868947) (lf 33539064504349) (lf 53332690034719) (lf 3375445)) (node (lf 29139809902627) (lf 869299194305118368) (lf 16712016041) (lf 12483338298))) (node (node (node (lf 9739988966106397196292) (lf 116558433779736) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449468967) (lf 14966972619) (lf 2039929)) (node (node (lf 117110136283283) (lf 17046683734) (lf 117110136283283) (lf 117110136283283)) (lf 66524279119913) (lf 122610379350171) (lf 3244315)) (node (lf 14832378013) (lf 139100906021037) (lf 1144036915530023070) (lf 3514795)) (node (lf 1324083581831888902) (lf 5704818755) (lf 1071985919098699946) (lf 16644087928))) (node (node (node (lf 1679517) (lf 128654135607336) (lf 1679517) (lf 1679517)) (lf 62126769446957) (lf 14698569875) (lf 16980476124)) (node (node (lf 711652314142883974) (lf 136355548954736) (lf 711652314142883974) (lf 711652314142883974)) (lf 106115288703145) (lf 51133398294605) (lf 3506473)) (node (lf 14966579355) (lf 35738356244511) (lf 1013431976446263456) (lf 3482023)) (node (lf 89464347826474012186542088) (lf 1044953874766020804) (lf 139104396091565) (lf 14227767303))) (node (node (node (lf 1695919) (lf 105565599039546) (lf 1695919) (lf 1695919)) (lf 12550824083) (lf 5973401623) (lf 3195139)) (node (lf 7969822190145161576584) (lf 105016045559979) (lf 123709890928845) (lf 3440955)) (node (lf 7084274890716363292816) (lf 140200551866527) (lf 15235342503) (lf 3506557)) (node (lf 102816082665643) (lf 129207314784459) (lf 140203907735727) (lf 10200743953))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080783412) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167055019) (lf 981897982156300482) (lf 140203773485231)) (node (node (lf 401425) (lf 128655343566906) (lf 401425) (lf 401425)) (lf 1387139475112755220) (lf 66526426882133) (lf 3449251)) (node (lf 50031738740763) (lf 855787295844221098) (lf 139103053717709) (lf 3408193)) (node (lf 1306066984232058915) (lf 35738356162593) (lf 130857454583974) (lf 1105925))) (node (node (node (lf 1122437) (lf 16107315312) (lf 1122437) (lf 1122437)) (lf 15906250925) (lf 15906611405) (lf 8892402629997261095088)) (node (node (lf 7748434236364146507923) (lf 128657088397396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819161239) (lf 15101272217) (lf 3522835)) (node (lf 1946378261) (lf 68723839311917) (lf 69825364451415) (lf 3359063)) (node (lf 3557105701) (lf 5033730115) (lf 16712016041) (lf 704517))) (node (node (node (lf 630801) (lf 131951596797976) (lf 630801) (lf 630801)) (lf 16040468655) (lf 1712209) (lf 136904768684216)) (node (node (lf 7822122132367603810436) (lf 138553095848026) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524279021593) (lf 122610245001371) (lf 3178785)) (node (lf 2080595991) (lf 139101174472877) (lf 53332689952801) (lf 3457381)) (node (lf 11745419427) (lf 954875284410613892) (lf 8389501035) (lf 1187847))) (node (node (node (lf 647185) (lf 102266661453876) (lf 647185) (lf 647185)) (lf 7084346957107568115856) (lf 1531272257522401300) (lf 8523735135)) (node (node (lf 84628054252200188107210772) (lf 139654889193596) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136902151184553) (lf 53332555767837) (lf 3309867)) (node (lf 35736342749209) (lf 106115691405471) (lf 15772442819) (lf 3449251)) (node (lf 8560081976655523119240) (lf 1663051) (lf 1135039063399170220) (lf 14630838362)))) (node (node (node (node (lf 1204359) (lf 12886089792) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 5436448837) (lf 1974385)) (node (node (lf 1450129) (lf 116561118134336) (lf 1450129) (lf 1450129)) (lf 103916265447573) (lf 66526426882073) (lf 3383707)) (node (lf 102815008792731) (lf 855786745484361882) (lf 9298167940976811344028) (lf 3547567)) (node (lf 11476983971) (lf 11806208975238779568160) (lf 7584161833) (lf 10200743941))) (node (node (node (lf 73735) (lf 16912621692) (lf 73735) (lf 73735)) (lf 8707709976289488486564) (lf 6376005711) (lf 1859795)) (node (node (lf 46732801122323) (lf 139652204838996) (lf 46732801122323) (lf 46732801122323)) (lf 104465954029718) (lf 1794139) (lf 3277079)) (node (lf 6241361941) (lf 106115557187765) (lf 123710025195679) (lf 3440987)) (node (lf 99517413531813) (lf 15235326147) (lf 1630362445917274154) (lf 15033171973))) (node (node (node (lf 1286289) (lf 98967321215016) (lf 1286289) (lf 1286289)) (lf 12819226791) (lf 16174948559) (lf 68726792364093)) (node (node (lf 47830433718291) (lf 136354475212896) (lf 47830433718291) (lf 47830433718291)) (lf 16711622837) (lf 999920078253801626) (lf 3506467)) (node (lf 86441664369572614550798358) (lf 7084401006900703232156) (lf 12986944727638820388896) (lf 3391851)) (node (lf 57727649128487) (lf 1630403) (lf 8389500973) (lf 11274616839))) (node (node (node (lf 1433745) (lf 119858847760436) (lf 1433745) (lf 1433745)) (lf 12550840499) (lf 121510599237781) (lf 17114710238)) (node (lf 119307280507029) (lf 1531963) (lf 139103322218715) (lf 3391797)) (node (lf 53328528777241) (lf 17114341567) (lf 195720318353444) (lf 3187075)) (node (lf 1400875) (lf 58829979607107) (lf 62129856929839) (lf 15704580202)))) (node (node (node (node (lf 1597587) (lf 1187926) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 13758980293) (lf 111225344864161882050265136)) (node (node (lf 1234000593027235859) (lf 128655746220096) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 846776247694688404) (lf 66526963769369) (lf 3195149)) (node (lf 102815008776339) (lf 35738222026781) (lf 53332690034775) (lf 3162443)) (node (lf 8338730055520019054755) (lf 106115557171377) (lf 1974505) (lf 12080021509))) (node (node (node (lf 1237127) (lf 98966247473176) (lf 1237127) (lf 1237127)) (lf 3154468903) (lf 14966989007) (lf 1040505)) (node (node (lf 46732801187861) (lf 16107044950) (lf 46732801187861) (lf 46732801187861)) (lf 35737953542169) (lf 1558296054712582170) (lf 3473689)) (node (lf 12684861595) (lf 103916399665325) (lf 140202699612319) (lf 3440993)) (node (lf 810742502202318980) (lf 8338874188302428700867) (lf 1071986469458690218) (lf 16107044869))) (node (node (node (lf 1417349) (lf 11274993704) (lf 1417349) (lf 1417349)) (lf 62125695688745) (lf 14295916739) (lf 1711436585126035516)) (node (node (lf 10268893331) (lf 136355146301546) (lf 10268893331) (lf 10268893331)) (lf 12416524441) (lf 53332555817045) (lf 3408169)) (node (lf 14966595743) (lf 9298023808193998979228) (lf 123709890961617) (lf 3408241)) (node (lf 57727649128457) (lf 14564335815) (lf 139104127639757) (lf 12483354682))) (node (node (node (lf 1695879) (lf 136351522422836) (lf 1695879) (lf 1695879)) (lf 1466531) (lf 972894631594852500) (lf 140203706269886)) (node (lf 6789122479188201341064) (lf 1414164371881812010) (lf 121510733455517) (lf 3522869)) (node (lf 106113677910169) (lf 12819325087) (lf 15638225063) (lf 3416479)) (node (lf 58827831861283) (lf 129206509478091) (lf 16175194319) (lf 16912539772)))) (node (node (node (node (lf 73733) (lf 15033573472) (lf 73733) (lf 73733)) (lf 12684992683) (lf 14832771277) (lf 132507192107241)) (node (node (lf 10403111059) (lf 139650862661696) (lf 10403111059) (lf 10403111059)) (lf 12819308695) (lf 16711885013) (lf 3162383)) (node (lf 837756402579759250) (lf 68723570860085) (lf 69825498701911) (lf 3391829)) (node (lf 2751766563) (lf 869299194305052832) (lf 1908905) (lf 12885426181))) (node (node (node (lf 11342651529) (lf 10201251864) (lf 11342651529) (lf 11342651529)) (lf 7449600047) (lf 16040714443) (lf 1693419987324829752)) (node (node (lf 99516339658901) (lf 123159932829786) (lf 99516339658901) (lf 99516339658901)) (lf 66524279119897) (lf 121510733439179) (lf 3277083)) (node (lf 12684861589) (lf 139100906021021) (lf 1843297) (lf 3539297)) (node (lf 11342766243) (lf 5704884293) (lf 1941613) (lf 16912449541))) (node (node (node (lf 1679533) (lf 131952670539816) (lf 1679533) (lf 1679533)) (lf 62126769446953) (lf 981901281160872082) (lf 16980476092)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 136902151184565) (lf 68725718605909) (lf 3522857)) (node (lf 12819095703) (lf 69823350956091) (lf 1013430876934635680) (lf 3539313)) (node (lf 89464347826477860678582280) (lf 1044949476048404616) (lf 1135039063399416012) (lf 14228185172))) (node (node (node (lf 927837191354318982) (lf 116560715481146) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482805) (lf 6376054807) (lf 3219847)) (node (lf 7969822190145161560200) (lf 103916399648939) (lf 139103322218709) (lf 3522875)) (node (lf 8264866511433774596240) (lf 17114325167) (lf 16040648871) (lf 3539325)) (node (lf 102815948431523) (lf 120410416439491) (lf 17114718443) (lf 10201735192))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ac45c8485119d 0x124424388b291d3 0x228424588a48923 0xa52474c8e90922) (w 0x7142c241ab8356 0x23b6343877891d7 0x1a8403548ef8ca2 0xf341ff83b691e3)) (q (w 0x23ce1928652879b 0x18c447548f58b9a 0x9bc197830891d7 0x17642eb806091ef) (w 0x19e43b7869491f3 0x23f600388fb809a 0x1a5a47fc679000d 0x1a8434bc04d0cfe))) (q (q (w 0x8b420d80608d43 0x23e2480c5b70b7a 0x13e40304903867e 0x1c0d488fa920b) (w 0x241e2b0863491f7 0x1d1a484c5b30ce1 0x474266490b8d12 0x243e2fd866e921b)) (q (w 0x244631983010999 0x6a489c41b0cb9 0x94c03f49158aca 0x1d363c1874c922f) (w 0x171c2d549198ee6 0x24762f885bc9237 0x247e0df859d0b09 0x16f2490c5c10b59)))) (q (q (q (w 0x110c03f49238412 0x110c48b49258c16 0x1c5c3b78710922f 0x24a611881f8924f) (w 0x11d2489c4191225 0x109c2dd492b817a 0x24b60a185110832 0x1b92497c31f0505)) (q (w 0x42c0fc86bf0ea6 0x12c02480030002 0x7e62cb85868097 0xab2372c5950c81) (w 0x1eea498c26d059e 0x18aa499c9310c7e 0x8c2b849358bea 0x1a243a38937804a))) (q (q (w 0x24c43cb82810de6 0x8c01086390f76 0x24cc3cb49398372 0x24e43d349338502) (w 0xbcc07180cd039e 0x73e0a382370096 0x24ca49cc2df0c85 0x1a1434486ef0ed2)) (q (w 0x7c0f086d70db6 0x1eba499c0230042 0xb5424d879f02e6 0x119c3d186430c82) (w 0xa0437a868b0e4a 0x16443dd89310f2e 0x8c01089330b16 0x39407180cd004a))))) (q (q (q (q (w 0x8dc02582f30372 0x18fa025c1cf028e 0xa1c3cb41cf8ed2 0x1e7c16a83a2846f) (w 0x9540b283110712 0xabc16a879e8503 0x1912179c359070e 0x84143438785aa)) (q (w 0x18e43d343898046 0x24ee34786f89267 0x1aec085828105ed 0x1b44347867f0df2) (w 0x1e1414381bd0dda 0x8c01080030002 0x8cc49887970092 0x1e5a024c1b905e6))) (q (q (w 0x1f0a085c9310712 0x1bbc08541bd8c76 0x1240f086d70d0a 0x8c00f89330f76) (w 0x6e40718147019a 0xb5432140498096 0x9e413b801a8097 0x763c3801d05e7)) (q (w 0x190424d84670f45 0x5cc3d780250042 0x1a2c392804b0f3e 0x1eec0dc810b0dea) (w 0x334024858b0b22 0x1952024c0e501c6 0x1e0c3c040e589b2 0x19fe48586f28217)))) (q (q (q (w 0x1bd235dc7770e3d 0xa1c39286d18e7a 0x1d1c3ae87228f03 0x24fe3458724927b) (w 0x250613682cb0559 0x250e3bb86ef050d 0x1abc34186d30375 0xc000878501aa)) (q (w 0x182000c049028e 0x1a3437b4003868e 0x51e1e788ea81ab 0x134a00ec01d0b3a) (w 0x7415641bb880a 0x6e431c87bb05b2 0xb64321401d8f26 0x12400e80008d07))) (q (q (w 0x18e43dd4001819a 0x1262f48582803b 0xb44357c36f055d 0x9b416482aa8da7) (w 0x1e161b488f68def 0x23de012802108cd 0x19c24a2c7770ee9 0xb9c32149478bea)) (q (w 0x182c03f49498b3a 0x19cc33885310a66 0x1b6a4a5c78b0f0e 0xc6432a494d8d12) (w 0x9b416782aa929f 0x1ebc4a581bc92a3 0x19ba4a5c7a702e6 0x255629889538c12)))))) (q (q (q (q (q (w 0x1e1c1bf838100fe 0x7143c947878f16 0x1c7c34286d703ba 0x126c2c587a308ce) (w 0x6f24abc6450c86 0xb3c4ab47878f0e 0x8c010801f1262 0x7743c94957804a)) (q (w 0x1ebc3c387a692b3 0xaaa3c3c94b02e6 0xcec184494b84ea 0x25760ec879292b7) (w 0x6f24afc2650741 0x78c4ae41bd86de 0xe84321825503c7 0xa1c37786850dae))) (q (q (w 0xb544a882af0f2e 0x8400f86390f76 0x1e4a4aec79f0046 0x162c0ee89619292) (w 0x776011801f0c86 0x1e7c0b281bd12b9 0x38c00087a70f0e 0x9bc1844001819a)) (q (w 0x1d943b3870881c7 0x1e1e343876482cb 0x18235cc73d0d71 0x1ddc3a1495d8bba) (w 0x25963bb86ee92c7 0x25624b3c2df0c89 0x8c00f858b0b4e 0x25a64b2870692b3)))) (q (q (q (w 0x1cda4b5c2cf0c89 0x93c03f496d8d0e 0x25c64b286b292df 0x8400f80ed0516) (w 0x7144a049738046 0x25d618f80e49283 0x15c44bbc9630dad 0x1e7c3db825f03c2)) (q (w 0xb542c585a10f26 0x7c322864105b2 0x255a3dbc0250046 0xc224abc9310372) (w 0x190a4bcc27506f2 0x24c416781b912b2 0x1e6c189879712b3 0x25ee080831112f2))) (q (q (w 0x252a4bec1c50b05 0x78c321494b86ca 0xe6c15782550372 0x25ec3cf82d506de) (w 0x25cc188863b0f86 0x1a2436d89590f2e 0x8400f80ed0d6e 0x23dc3d141e38046)) (q (w 0x1e5c15d896092f7 0x25fe31d87a692c3 0x24c24c0c8ed0e41 0xb043cb8793038a) (w 0x16743c94983856e 0x25443cb82bb0c86 0x1f0c4c1879f06de 0x3340f182b312fe))))) (q (q (q (q (w 0x63d3800108fa 0x1bda0f1c8ed0de1 0x176c4ae497f86de 0x1e9c000801c92bb) (w 0x760f186548003 0x1b7a36cc7670db1 0xd1433046df8d1a 0x261e08e830e930b)) (q (w 0x191a23ec47d0f4d 0x166c3204989859e 0x1c7c3bb87349317 0x263e1928972931b) (w 0x1ebc3d585170969 0x11ac3d1849b09ea 0xc443df866109aa 0x25643cb8973131e))) (q (q (w 0x1a24395871f0db6 0x1acc35b868f0d0a 0x8400f80ed0d62 0x1e0447b446b804a) (w 0x126c3d189570f2e 0x8423581730f5e 0x256411b446b8046 0x1a1434486ef0db6)) (q (w 0x8c01086b30d6e 0x1e7c0de86f6846f 0x423e87b708d6 0xbe235bc7a7019a) (w 0xabc0f083590502 0x7744a481b90f26 0x1a3c34286f90dae 0x7c14386ed0dde)))) (q (q (q (w 0x190c2c580230042 0x1e5c16a894b0f36 0x1e7c11b80ed0d6e 0x1e9c00087b708d6) (w 0x7c010847d019a 0x77618f82f88003 0x260c3cf81bd12a1 0x258406687a70002)) (q (w 0x33400089830f3e 0x9bc19782908003 0x8de16e895e837b 0x1eea140c5f50cdd) (w 0x24da000c0011266 0xb8c32242dd8b16 0x11f63c1872688d7 0xb72347c7670e51))) (q (q (w 0x191a16ec6890e8e 0x17cc33746b78b36 0x120c251897a8db7 0x1bbc16e87228ddf) (w 0x1e3c16d86430c8a 0xab2000c7bb0002 0xacc32142dd838a 0x18fc35d87628ddf)) (q (w 0x1c9e2cb85828df3 0x19ca394c3d10b01 0x113c315479386de 0x13ec482479b8bf6) (w 0x197432f83470f3f 0x1ede1a486608f5f 0xf1a3dfc5f90c55 0x129445948f78846))))))) (q (q (q (q (q (q (w 0x18428285e4920b 0x244c2034933884e 0x255e16882a8926f 0x25662fc81c70b05) (w 0x7aa001c3490005 0x2586168895f838a 0x198432f850912b9 0x25ee22a84cc92e7)) (q (w 0xa860c482a10529 0xd461a9805b06a1 0xd4e1d58417078d 0xa1a38bc76f0e2d) (w 0x260e05a81a70576 0x15ba335c35f0cd5 0x263e0d389830cfe 0x4241f783eb11f9))) (q (q (w 0x7dc25a84b3020a 0x12fc32e499183e6 0x12fe31a83b3126e 0x23be2b688ef0e89) (w 0x19524c9c0b50509 0xdbc1d04995864a 0x26663168826932f 0x19424cdc639102d)) (q (w 0x19ec47f499d8b8e 0x267e31c882a91ff 0x11924d0c6371065 0x12ac3ff89a3816a) (w 0x7144ab49a58906 0xdbc33849a786de 0x26ae34a804c9353 0x24d6048808f1269)))) (q (q (q (w 0xe4a058c0b10509 0x1aa10bc217042a 0x1dc433e46a18d42 0x16740e281e68cfb) (w 0x23c045899b1056 0x165449a41e78332 0x26be31d8833135b 0x20405580b311f9)) (q (w 0xa52059c7c70f16 0x24c063826d059e 0x1a5433d8679000e 0x2cc23284e7009a) (w 0x207c3ff83bf077a 0x127c25284ab1026 0x1e2c040804f0f1a 0x1c7c0cc84830f8e))) (q (q (w 0x69c403819f034a 0x194a040c1e71006 0x24d441340b38b8e 0x16fc2e089988cf3) (w 0xa5233dc091011e 0x1a5613684670152 0x204a3c5c5950c85 0x120c34a87c7893e)) (q (w 0x1c7c0cc8081059e 0x79c40181a7100e 0x17241df856c8103 0x17262bc82b083cf) (w 0x20434ac99b1055 0x162c2c686788103 0x1c7e16c81ec8cf3 0x209c4ccc9af102d))))) (q (q (q (q (w 0x23c045871e9363 0x266c4cc882a8e3f 0xb3c13682909333 0xe4c4dac3111367) (w 0x207c3ff81730582 0x97c40384a50956 0x166c38f8803034e 0x1c1c0cc8999104e)) (q (w 0x266c41580810d0a 0x18ec4cb88328103 0x1d1238fc08f011a 0x1c7c40b48ed91da) (w 0x16740f6471f85be 0x201c0d3880305ce 0x22c040880f0e3e 0x266c4158199011e))) (q (q (w 0x1c7e31d88328103 0x127c065828f0c85 0x265e2c5804f0f1a 0xacc147828b100d) (w 0x1bcc32183110152 0x265c2b787470d12 0x265e06f859b0102 0x18b2346c68d0e19)) (q (w 0x16fc2e088270b2a 0x208c048808f132e 0x197c417470d8d2a 0x1c342df88230b8e) (w 0x266620484d2932f 0x14324dbc6371055 0x12944db49b988de 0x13bc33049b79066)))) (q (q (q (w 0x102429d84d29377 0x31c00b809d0136 0x13c3c6866108de 0x26dc038806d00a6) (w 0x26e24dec0df0e1a 0x205a4dcc053009e 0x7242c249bf8c76 0x270e0e485889383)) (q (w 0x26dc4de89b90cc1 0x165c49a49b78e1a 0x14c028865f0bc6 0xe6249ac70d136e) (w 0xacc162880f06de 0x1d0c34287630c7e 0x19e4047808d0ade 0x13943e343999342))) (q (q (w 0x1d1434387790ca2 0x129440f882f0ade 0xb8432146798102 0x200c24f80cb0e87) (w 0x162c31688270b1e 0x17941cc882b0cf2 0x37c3868997126a 0x14c028804f0f1a)) (q (w 0x2042418091011e 0x1ffc25586948733 0x117408f43998732 0x1c3616c895e8cf3) (w 0x26bc413858f1006 0x1f1e2c5808f0116 0x1c36047808b0e19 0x20bc32e89af0bc5)))))) (q (q (q (q (q (w 0x1c8c23284d509ca 0x19ec2b787470d12 0x208c241805300a2 0x204c252881f0102) (w 0x20ba33dc7c7093e 0x135427289358cba 0x1d1c344872308ca 0x209c2f185c10ade)) (q (w 0x207c3e3867b0b42 0x14424f84a51026 0x204411848300a6 0x1a2628b85488cf7) (w 0x101a3a3c25f0c29 0x16e42db84bb076a 0x16d225dc07100a6 0x82c0c98195097e))) (q (q (w 0x197c32e84bb05fa 0x1bc02886710cde 0x27406444bb80e2 0x267a25fc04f0f1a) (w 0xb6c4cf47c788d6 0x1f2405080dc932f 0x19144cf49a180da 0x13c0528120935f)) (q (w 0xb3c41549b780da 0x26f640389b98c72 0x27164dc89a3100d 0x271e40783131015) (w 0x201c16a8379050a 0xacc31c89b91056 0x2726392868b0dea 0x18e441585c90c81)))) (q (q (q (w 0x2d44de45c98ce2 0x18cc4d785c91392 0x204c4d789c51026 0x3e44dc84be8b93) (w 0x23404585c90ffe 0x11ac25f45c9935e 0x122441587ff01f2 0x23404585c9090e)) (q (w 0x265c07f40f99026 0x1f1c046808b097e 0x14342a880f91342 0x14c02784b90a7a) (w 0x205c26a807100da 0x12e60b9854a81f3 0x1bd416c89831005 0x2d423287250d16))) (q (q (w 0x12fe4dc88070912 0x135425f82db0ffd 0x12fe32288171026 0x267a2e4c96d0ec9) (w 0x1d9640b84bf897e 0x12fe40b8551097d 0x1f243c685631229 0x2d416788068aa3)) (q (w 0x166c32180f30ffe 0x15441cc867b014e 0x204c4cd882b120e 0x29a2a8c635102e) (w 0x1d92079c0f501e6 0x12fc29c84bd0aa2 0x3d607c806d00e2 0xa1416a8275138d))))) (q (q (q (q (w 0x2d4392868b0dea 0x1ffc4de82b3134a 0x3e616d8813102e 0x3e425fc59b0c85) (w 0x1d9407a899f09aa 0x15842da40f5902e 0x154605a828681f3 0x15ba345c4930971)) (q (w 0xee423b4765834e 0x18542f486708f8f 0x2a43e3491586b2 0x25b64a287348f8f) (w 0x265e192854b0caa 0x1b429d84eb0a79 0x14e2275c0f500e2 0x1c403684f509fe))) (q (q (w 0x1dd4328453d81ea 0x17cc314499f8d0a 0xc7c32a49a19046 0xdbc16a83a0934b) (w 0x20ac4d7c08f011a 0xa124dcc4eb1336 0x169c0548803056a 0x26f616d864701fe)) (q (w 0x22c241848d0ffe 0x127c4de49c5811a 0x27142a581730ffe 0x262a4dec08d0116) (w 0x1bc44de881f0936 0x1de434286870e6a 0x145426a894f0eea 0x266c41580f5102e)))) (q (q (q (w 0x20bc4dc880f064a 0x242410646858a7a 0x1bc0288635060e 0x12f409089b7002a) (w 0x202c4bc827506f2 0x13c40383570d0a 0x13ac29e806d00a2 0x16cc10646859372)) (q (w 0xde4338818d061e 0xa5425e83550c6a 0x11bc23685390526 0x144027896b0936) (w 0x14f4038806f00da 0xb3c4dc84eb01ea 0x1a14136899b1056 0x11b648c85ac81eb))) (q (q (w 0xa12237c5c10add 0x4744cc44eb8de2 0x170c328453d802e 0x1a1639e873a8b67) (w 0x5cc2a585c90c7d 0x266c24f882a8b93 0x1a1e02780530a1a 0x117e00a801908bd)) (q (w 0x1a1c31c84a51055 0x1c9436882848d0f 0x1be637c84648da3 0x1d6a343c687102d) (w 0x17c441147258eba 0x23c2df85c70c4e 0x26442d6473b8122 0x1a54343898a8eeb)))))))) (q (q (q (q (q (q (q (w 0x202e04f83088d0f 0xbca484c5ff0cdd 0x47a179c78d0f92 0x9b431a40a38146) (w 0x1de43b384ea9233 0x1ad63b386b489d7 0x2d44b5c4ab0ffd 0x190c33d82cf100e)) (q (w 0x1a1c27a88130b36 0x1d9c3a24687902e 0x127c25285128e8b 0x1a1e343804f00a6) (w 0x18d24cdc8ed0add 0x1a1c32049b784ea 0x267c3ab46878b36 0x1d9c390499f8c26))) (q (q (w 0x19444c084628e43 0x1a1c07a89089373 0x1872343c8170e3e 0xde4158471f84be) (w 0x27163438694937b 0x271e014802d08f1 0x10224e4c49f1189 0x19fc14149cb8756)) (q (w 0x1a7e3b7869e939b 0x133426783b30811 0x273e3fa807e8767 0x11da4e8c3810ce5) (w 0x19c24e9c029005a 0x275e2fe89d586f6 0x225a4b7c03912dd 0x31a4ecc8870632)))) (q (q (q (w 0x276e14a8291027e 0xe0a4eec48508c5 0x17c1a749df82c6 0x141403049e180ba) (w 0x141c03049e38a06 0x93410649e58a12 0x27062b289c093cf 0x8b409b891300c1)) (q (w 0x13d4330897b0996 0x16c2f149e988aa 0x72415849eb80ba 0x27be2c7874693db) (w 0x17824f8c1c50551 0x24022efc5df00be 0x17861878307026e 0x185432989450ead))) (q (q (w 0x27d62d3864893e7 0x27ca4fbc27513e1 0x4cc0bf49f98b9a 0x9f440549fb82a2) (w 0x27f610483069017 0x19424ffc5e90ced 0x63c1834a0189b2 0x12ac32441918322)) (q (w 0xcd432f4a038b4e 0x19f633e8006940b 0x1d6e3ad875d0e71 0x194a503c4d91145) (w 0x1cc434d4a098b86 0xcb432a469b809a 0x884106432d89d2 0x1a7e34f806a89d3))))) (q (q (q (q (w 0x182505c201060d 0xc22506c5d30baa 0x4cc1ce4a0f82ba 0x1d3e3bb874e8267) (w 0x1d42378c7670de1 0x18042da47518eba 0x18b23b3c4030ac2 0xd5a508c6250872)) (q (w 0x50c2898a1380be 0x5cc15b838e942b 0xd4e0168352942f 0x27ea20bc4171395) (w 0xac0d949cb811a 0x6c601581b08367 0xf1a0dac02b0369 0x2340c043c7805a))) (q (q (w 0x6de01581b68303 0x32a135c08f04d5 0xdc06e40cb8052 0x245e01d891681bb) (w 0x24a20bfc08d02fd 0x2340c142118422 0x10601a80408307 0x99a0bec08d02f9)) (q (w 0x23c1344267811e 0x32601480c884d3 0x312063c029018d 0x24422940c58052) (w 0x23de01688f688a7 0x6f2386c59d0e19 0x7c01e41bd85be 0x247e2b2891e807b)))) (q (q (q (w 0xf02226c0890899 0xcc1e543c1804a 0x34e01880d28797 0x5d205cc0210171) (w 0x158448e4175810a 0x249601d8924923b 0x256a494c56512b1 0x9dc4f6495984de)) (q (w 0x27b61758a0292b7 0x14f2150c2770541 0x15a4491453d88ba 0x1e34080069247) (w 0x132340c6990099 0x1a8c035404d8d3a 0x1ae352806a8d33 0x4c204bc6a7012d))) (q (q (w 0x1b140a741318d82 0x53e361814e8d3b 0x61a351c6cd030d 0x1ba410c41878d9e) (w 0x1d7437582188d4b 0x4c639e81308433 0x25a353c70f0dfd 0x1e0c39540978e1e)) (q (w 0x53e3c1814e8d83 0x1bea351c7830d45 0x1ddc39646c38eee 0x1b363b786e08d8b) (w 0x1c62367c7710dc5 0x1d8400346e18ee2 0x1a063a98680800f 0x1aa34cc7530d31)))))) (q (q (q (q (q (w 0x1c0c026406b8e62 0xde01b801a809b 0x6a03bc0770035 0xe400d4035806a) (w 0xee01d801a8073 0x6a039c0730035 0x1f2400d407580ea 0x1ba63f3801a8dc7)) (q (w 0x6a375c7d70035 0x1f3400d46fb8fa2 0x1c0e3ea801a8dff 0x6a387c7ef0035) (w 0x1fd400d47198ff6 0x1cb63f5801a8e57 0x6a398c7f70035 0x1f7c00d473d8fb6))) (q (q (w 0x1d763f1801a8ea7 0x1fa00dc7f10035 0x4403f400f801e 0x4e009807e8023) (w 0xf203fc78900fd 0x10201ec083005e 0x9c01a4041804e 0x1b8e3c686e2806b)) (q (w 0x1ba203fc78d00fd 0x1e7437546e98f5a 0x1bee3ca86fa8dd7 0x1c0a37fc7910dfd) (w 0x1ed438747038f32 0x1c663e287188e1f 0x1cb2395c7bd0e55 0x1f04398472d8f62)))) (q (q (q (w 0x1cf63d0873c8e63 0x1d723a9c7a50ea5 0x1ee400d475d8f52 0x1d860d2856e8037) (w 0x1dbe0b982c10725 0x1dc62da82210b79 0x1dde15a81a70505 0x6c23c1c49f0d6d)) (q (w 0x1e2614a82930452 0x16223c6c1a7125d 0x194a3d6c03b0072 0x17343c687b583c6) (w 0x123442447c1863e 0x19423e4c8cf1172 0x136439647cd8b9a 0x122c3ae47d18dd2))) (q (q (w 0x125c41f47d58e5a 0x86c2db448b8916 0x9cc22c86348437 0x22cc24788428faf) (w 0x158c2c0448b8916 0x122e24587c88fb7 0x18d23e4c16101b9 0x14ea3efc4570ace)) (q (w 0xa523f1c07700e6 0x14ea3f3c02b0052 0x171c46a47eb80f2 0x57408f47ef8b9a) (w 0x1fd62e388da8fe3 0x16442e447f78ada 0x27ee2cb85808ff7 0x28662de87710415))))) (q (q (q (q (w 0x16d250dc07d087a 0x71c2c44a1d941a 0x9341288196943f 0x288e0ab817e9443) (w 0x289646984d91191 0x289e22584490d41 0x2312514c2090bc1 0x2322515c8cf09b2)) (q (w 0x28b646988bd0a2e 0x28be28d851f1161 0x28bc45f85271165 0xc4c3bb4a2d945a) (w 0x28c62ff88b4945f 0x229445185171141 0x21bc28b886c9467 0x138c1df8462946b))) (q (q (w 0x19841a488f889c7 0xb6c3214a378cba 0x8662e582189473 0x22bc51dc63b1141) (w 0x28fe31d886c947b 0x1dd6360874d0ee9 0x1ba2520c2e90c89 0x206c009800f0022)) (q (w 0x23e4001865e9037 0x290e51b85090a0e 0x23f2520c4a31481 0x3341554a458212) (w 0x291e16d8644819b 0x7cc10c4a498946 0x8660d2831504b6 0x1ef44158a4311ad)))) (q (q (q (w 0x293631882aa9497 0xe32325c2e90c95 0x1432527c25f056a 0x26342314a518286) (w 0x295612f876e94a7 0xc6c52bc1a30505 0x296e223854894b3 0x25942b887c7050d)) (q (w 0x2d441a457192c6 0x297624989a28f8f 0xaec52fc0b50f02 0x296615e8a5894c3) (w 0x11d2531c5f10b01 0x115427a8a65893e 0x134404d87f094cf 0x299c09f80611226))) (q (q (w 0x8b422a89c713d2 0x1fc627a86610cba 0x15d24f4c8f90cbd 0x3c01c4a67834e) (w 0x55c1cf4a698026 0xc4c0b5838e94d7 0x285c4b4828494db 0x95c5134a6f816a)) (q (w 0x262a12bc6150c26 0x13ec3db4a718956 0x22dc2f588b48f6f 0xeee1dd846294e7) (w 0x8d611a823d03b5 0x8f6041808703c1 0x29ba53ac6d108c9 0x23e43d74a6f8626))))))) (q (q (q (q (q (q (w 0x63c10547b78f6e 0x23342f588ca94ef 0x26ac1dd867c94f3 0x21cc2f588748777) (w 0x1a7c1dd88f094f7 0x29f605784648777 0x160a53fc0b70511 0x1ae40744a818ac2)) (q (w 0x128c41f40e98dea 0x2a1647686529507 0x1bea543c0110e55 0x13945034a898022) (w 0x4c0088702940f 0xe3a545c807001e 0x2a3e18c8a8d82e6 0xc740584a9186be))) (q (q (w 0x2a4e36187068163 0x2a5609a809b0189 0x29a54bc15d09a1 0x41425a4a9982ba) (w 0x9dc2b486349537 0x285e1898a16953b 0x136c54d4a9f86be 0x117413c86349537)) (q (w 0x2a5e54b84ca9543 0x293a551c43508a5 0x1b043994a4f8626 0x2a9e25586b6954b) (w 0x289a537c2b714dd 0xaec4c94a278112 0x2aae0f189a49553 0x2ab622a84f508e9)))) (q (q (q (w 0x4be0b8812f0a95 0x1a5a546c35f1519 0x5cc1c84aaf8ec2 0x25b43284ab18582) (w 0x2ace1608a9092db 0x226a55ac5950c8d 0x118a55bc2bd056a 0xc7453f44dd89ba)) (q (w 0x234048855c94ff 0x27a41a389e28abb 0x3d42af49e3946e 0x11ea07ac08d0122) (w 0xa401687a509fe 0x3d607a855c9573 0x8f22aec7450add 0x21c30d4abb834e))) (q (q (w 0x14144f14abd8112 0x69c2374505946e 0xd3a55fc58f13c7 0xadc4c94ac1845a) (w 0x2b0e12c838c9327 0x12ca353c6a70efd 0x9a2562c7730d82 0x3a43c74ac7844a)) (q (w 0x8400f80010712 0x8624d83868003 0x3a6014802d08f5 0x3fa1c4c5f10b05) (w 0x4c01b417b82f6 0x18c450c478f8022 0x71416c81e89433 0x2b2e0a688f09593))))) (q (q (q (q (w 0x29d2566c6090ced 0xaa2567c31f09be 0x173c3294ad1859e 0x1584531432b8656) (w 0x23ee0d088fa8b9f 0x207c008800f0e59 0xf0620683c094c7 0x5f2569c379060d)) (q (w 0x5b41c94ad582ae 0x2abc38d416d8652 0x258c3ab4329889a 0x157238dc9ef089b) (w 0x92c27449ef834e 0xc3a557c0e3061a 0x268a56bc309043e 0x1b442334ad98912))) (q (q (w 0x2972233c489016a 0x10940304adb89ae 0x198432e833d067e 0x18256ec7f109ea) (w 0xa4a56fc34b069a 0x2b8e1718ae18182 0x602572c1a90add 0x554339415782ae)) (q (w 0x5f60c1817d0aaa 0xe842d3825104d1 0x243e48a23055e 0x60e16a805700aa) (w 0x3dc128817700fd 0x288e0148027055e 0x3c403f82470741 0x11140c18a2301b2)))) (q (q (q (w 0x12c1c386710c3e 0xd3c3c982d506de 0x1974330826d04ea 0x3da0c1c05700aa) (w 0xa4013817701b2 0x288e21e84d08c3f 0x60c573c63b0f89 0x18ec3d441838f52)) (q (w 0x28bc501879495d3 0x1bc452e879105b6 0x13944a787790e42 0x3413687030f4a) (w 0x9d43ce800b0012 0x2bae2e6801a9407 0x69c5308aa70f21 0x139402585a70df6))) (q (q (w 0x24006826d0e06 0x280c39e82d50016 0x271c3d281830e62 0x18cc006800b0012) (w 0xda433941838f62 0x18241c0807e9407 0x2986337867304a6 0x93c576c59b0b05)) (q (w 0x1622127c63100fe 0x18c412784410546 0x93e530866d02c6 0x14dc286849f13a5) (w 0x19c4222860b00fe 0x18cc02a8059049e 0x152a0c1c18314c2 0x93e0b989a3131a)))))) (q (q (q (q (q (w 0x2a8c1f242a3890a 0x9c02c866d87c2 0x60c57349d3805a 0x54c0c041838f52) (w 0x262a07dc0ff01f6 0x60e0c18181894a 0x194a530c4a50c89 0x1ed41424aa38ef2)) (q (w 0x2b9e25286408f6b 0x166c4e94aef8b2a 0x7b4121826a93a7 0x15c013802b03d2) (w 0x17f42fd807e83db 0x2bce31c87a895e3 0x243a57ac6390e55 0x5741854af78a62))) (q (q (w 0x11441f24af982c6 0x2bf61b7894695f7 0x60c57fcaf30e55 0x60e004800d0016) (w 0x2c0639586390eb9 0x135427289c70ea5 0x271e006800b0012 0x1fa581c2070b6d)) (q (w 0x14b43394b058806 0xbfe17f820a960f 0x9a2536c35d14d9 0x182403f4b09848e) (w 0x2d4567407f8c16 0x2c2e2998672959f 0x1d4a586c3a707e1 0x2427289c708aa)))) (q (q (q (w 0x5ea4e3c00d0016 0x2ae20bdc029004e 0x2c00487530936 0x162c57d4ab9801a) (w 0x11e2587c02d004e 0xb940bd4b1188aa 0x3a422a851085cb 0xb4014805908ee)) (q (w 0x1b444d1405980aa 0xc3a368c0b50912 0x271c3e84b13849a 0x1ec4006800b0012) (w 0x13942498a748fa3 0x2bea4e3c325016a 0x169601680270b4a 0x269257dc20d0619))) (q (q (w 0xc8c52b4b1589ca 0x2c5e26f846494af 0x19ba58cc4df0ca9 0x8cc1c64b1b8a62) (w 0xb943c842338476 0x243d487d5091e 0x8ee241800d0016 0x194c172c9450e0d)) (q (w 0x27ca58fc38d163b 0x372590c25f064a 0x9141354b2380f2 0x132c22285b484d7) (w 0x1f141b789f0964b 0xac2ce8ac8964f 0x60c3f3402b804e 0x1fe03f86708fcf))))) (q (q (q (q (w 0x2b260c182b313e1 0x19c41d08af11611 0xaac02b864901e2 0x3c630f818306de) (w 0x1bfc15d8ac90f29 0x2400687e70e06 0x2b26159836f0016 0xdbc564861f00fd)) (q (w 0xac3ca407f8566 0x1c0c03f87a1056a 0xacc57987bd0fce 0x1fe0058009001a) (w 0x1f1230fc63b0eb9 0x1fe03f8ac995d2 0x34004800b15fd 0x2ca624d864495e3))) (q (q (w 0x17cc595c3790ce1 0x2bc63c18af0965b 0x3ea597c59b07bd 0xa602a8029004e) (w 0xd641bc8a6f0f39 0x2cc63e4867280ab 0x60c06f80550556 0x1c0c57887a50f42)) (q (w 0x2c004800d0fce 0xa202acae90f8a 0x14fc02a87910956 0x15453087b080ab) (w 0x39e0b980e680ab 0x2c004805515e9 0x2c004875d001a 0x2ba45934055801a)))) (q (q (q (w 0x2cc2381c18300aa 0xdbc155800901e2 0x1c0c57f859b0306 0x1f14006800b0012) (w 0x2c0202ac05515d2 0x2c004805505b2 0x2a02078c795001a 0x76c38785e90372)) (q (w 0x97c2c789e30c36 0x1fc006800b0012 0x1b943dc461b834e 0x9c1f284470c36) (w 0x250c3ab86d7005a 0x166c14386f31216 0x9fc06f81cd05da 0x3c40d3838500aa))) (q (q (w 0x15ba013c0b500fe 0xc442df839303ae 0x1cc407686610cba 0x12943d887d102e6) (w 0x242c4d184d5004e 0x2c00482870de6 0x37c0e682ed001a 0x1acc1c2805504fe)) (q (w 0x3c40d389430e0e 0x69c3c0807f016a 0x9e05a807f01e2 0x18fc3b189651305) (w 0xb4439586fb0b22 0x24013873d05aa 0x15403f800d0016 0x1ba408d8b04804f))))))))) (q (q (q (q (q (q (q (q (w 0x81c2da83e7096e 0xc1c2f885610202 0x171c3dc870f0612 0x60c2df864f0b9a) (w 0x2c3c686eb0622 0xd942b78009001a 0x258c0d3878d0dd6 0x18fc3b186c512ca)) (q (w 0x1cac16886fb0b22 0x2c004805505aa 0x197a016c07f001a 0xb439887650b7e) (w 0x164431f876312c6 0xb5439582d10df6 0x2c00480550e7a 0xa0c188807f001a))) (q (q (w 0x69c31f876312ca 0xb4439586fb0b22 0x15403f873d05aa 0xb6004800d0016) (w 0x189c1eb845100b1 0x173c2c181cb04ce 0x17c402b82ed0b2a 0x16644be40578ac2)) (q (w 0x1c3c2f8856100ae 0x16fc2e685c70f72 0x1934006800b0012 0x3c62c6863e80af) (w 0x1bec0c1c58f13dd 0x2407887bd0056 0x1e1c03f800d0016 0x127c587805880ff)))) (q (q (q (w 0x2401586fb13de 0x2c04326800d0016 0x2c004807f0f72 0x9fc1c28057001a) (w 0x1de4479402b80aa 0x9fc02a80570056 0x127c372402b870a 0x1fe0ac80dc80af)) (q (w 0x2ae402b849f13a5 0x24006800b0ea6 0xb401587311602 0x2c013875301be) (w 0x2bfa013c009001a 0x1540138799059e 0x9e006800b0012 0x2bfa015c5ff0ce1))) (q (q (w 0x154013879105b6 0x9e004800d0016 0xb62b086031605 0x12343de8a470f21) (w 0x13fc3d887a90faa 0x2c00485c70e62 0x75e24180e9001a 0x12343c882db0051)) (q (w 0x1ef2014c4830f62 0x2c00487d5070e 0x24ba25bc483001a 0x1ee4596879d1556) (w 0x1ef230dc4d50b9a 0x1f543d484b70052 0x34005800909fe 0x162014c48301d2))))) (q (q (q (q (w 0x2b2202cc0290906 0x1c3c24180e90c36 0x1d4c014873103ae 0x24005800d004e) (w 0x69c2d2879483af 0x120c2e687b903ae 0x1d4c02c80290e62 0x9c004800d0016)) (q (w 0x163c58787b883af 0x191416c86fb13de 0x19443bc8af30f7a 0xa4398805903ae) (w 0x243a980e909aa 0x9c241800d0016 0x1bfc244875c8053 0x34005800905b6))) (q (q (w 0x120c3228029004e 0x12143ae4059804e 0x3a6006800b0012 0x16439584870eb9) (w 0x3400580090052 0x8ec3ca4029804e 0x2415c82bd0e7a 0x1ec202cc00d0016)) (q (w 0x123439e87530042 0x2c00482b70912 0x1ea402c87bd001a 0x16942d381ec83af) (w 0x5ec3d082b50f2a 0x29243d280e90f62 0x1643de81d70f22 0x9c24180290566)))) (q (q (q (w 0x1bfc247875c8053 0x15416782cd0e56 0x2401380290f32 0x1922004c00d0016) (w 0xd944fb400b8b46 0x67c47e400d85a2 0xef447d4027834a 0xc9432c4029877e)) (q (w 0x166004850480ab 0x2401b80391261 0xa5c17081b081d3 0x17fc2c4417b8526) (w 0x10bc56541d78ac2 0x8ee09c812083db 0x198215cc13d02fd 0x82a217c345027a))) (q (q (w 0x13fc32e44b7843a 0x169630f87188a0b 0xbfa30dc0090fc5 0x127c4c542ff843e) (w 0x19163ae8af50c3f 0x193e0a181390615 0x23e232cc0091205 0x2448046b38012)) (q (w 0x18600480608dd3 0xa381c0090f3d 0x244ae40038012 0x1e4600489328e57) (w 0x276a3cac00912e5 0x2450647998012 0x178600485e08f3b 0x1eb23cfc00913c9)))))) (q (q (q (q (q (w 0x2401d47a18012 0xe600480388077 0xda03bc00900ed 0x2403940378012) (w 0x1e960048a1c80e7 0x28a203ac00900e9 0x2451b47a98012 0x1ec60048a688f5b)) (q (w 0x1eda3d7c0090f5d 0x2452147b78012 0x1ef600489e88f73 0x2b7a3c7c0090f1d) (w 0x2456e47c58012 0x97612e86a08013 0x1f4614a809d0f31 0x13c1b78379069d))) (q (q (w 0x4fc06247d580a2 0xab40af80dc8fc7 0x152a3f3c6330552 0x1bfa47cc17109ce) (w 0x1ffc0088013001e 0x28605087c88dff 0x23e447dc98d08c9 0x25ea47cc485016e)) (q (w 0xea47ec4551446 0x160c2c083cf0392 0x9401185749203 0x182c1b88670804b) (w 0x24ce1e785849207 0x19824a1c1c30b05 0x1caa4aec6b3069a 0x25ce330865d067e)))) (q (q (q (w 0x2636213814300c1 0xce619b833900c1 0xbda4d1c2090b75 0x5c06349d39526) (w 0x27962e085aa93b7 0x27a619d826f060d 0x2682506c5a30d05 0x24404785bf0b8e)) (q (w 0x287608e84d09343 0x16ca511c3af078d 0xb941c74a2989ca 0x12ac24f80ca946f) (w 0x2d42b0867a8197 0x204c25588170ffe 0x11ba521c98b093e 0x24d2040c8230102))) (q (q (w 0x204485877b0166 0x178c1cc817b0622 0x14c2b085651046 0x262c343863100a2) (w 0x20652188070c1e 0x2d40f582e1100d 0x288c1ef867b0afa 0x127c40b87ff1026)) (q (w 0x163c40185610956 0x22c02980810b16 0x26c44c58091011e 0x11be26f86508103) (w 0x23ba4d8c5c31371 0x20434a48ef8b9a 0x26e62e3856e8103 0x119a511c11d0619))))) (q (q (q (q (w 0x129407a44678576 0x290e12f839281eb 0x1a5248ac9150719 0x101426540f581ea) (w 0x2986193838c948f 0x2432534c3190ca5 0x2d4145490d88ba 0x2a0622d86348517)) (q (w 0x191a12ec25904b9 0x2640644a9385b6 0x22c02780ff01fa 0x174432e408d811a) (w 0xc440cc829081fb 0x2aae2e380b30ade 0x173441385950e75 0x2ae61368ad08e77))) (q (q (w 0x65a4e3c2b7138d 0xea41e34ac9836e 0x5c06243a987c6 0x1c9e2fa87269597) (w 0x2a2a078c49701e1 0xd6415482cf13c6 0x1d7c3a2868d1562 0xbcc2e086150eb2)) (q (w 0x17a42ff83cf1046 0x160c2c2825f0b1e 0x1c342cd880f1006 0x1bc0368071135e) (w 0x1c9c41380f5103e 0x1a5404089bf1066 0xdbc13689f0935f 0xafc401880f100e)))) (q (q (q (w 0x2b4615982c7058a 0x20ba405c80b01b9 0x20cc2df873b0976 0x242c0e744bb937e) (w 0x1c363868802839f 0xe66239839908f1 0x241c22a85390cdd 0x3d4036807105e6)) (q (w 0xbce4df88330bfe 0x1f7c23c826d0189 0xbcc00b84570786 0x13e4e280df009e) (w 0x31622b83c30731 0x20406287d70dc5 0x17d42cb8626818b 0x278c2b788270b7e))) (q (q (w 0x26fc4198091011e 0x31454581cf034e 0x7240e288030b22 0x13c41189af15a2) (w 0x1c430f882b092e 0x3d440f806f00da 0x13e4e289bf1066 0x205c33d83a907c9)) (q (w 0x24404580530b36 0x13c40980b50d2a 0x12b41e383e4811f 0x22c0298581079e) (w 0x20607a80810122 0x3c43b189650aa1 0x165c4018827034e 0x18f415f80810b3e))))))) (q (q (q (q (q (q (w 0x204c07a881f01be 0x20cc04785ff009e 0x163c4c74081937e 0x209c25d804f1026) (w 0x17fc040882b135a 0x1c344df8833011e 0x190a027c0811056 0x22e2cd8081859e)) (q (w 0x13e34a804f100e 0x209a047c3690ce1 0x26fc41985cd1342 0xc944f78aa28123) (w 0x3c610485b6818b 0x28620e7c18b0361 0x24449a42bf8762 0x24634a86870b7e))) (q (q (w 0x1ffc179c4ab08d5 0xaa1ccc695009e 0x14c2f186610faa 0x20cc34a86870cba) (w 0x26b41cc8051137e 0x14634a89bf1066 0x14e34a804f12d5 0x1540d3858f1335)) (q (w 0xba4175880f1006 0x207c409808d09ca 0x24402787ff01ea 0x1bc03683991516) (w 0x209c34a805300e2 0x1ffc5248051105e 0x20cc4d68695009e 0x122027c695137e)))) (q (q (q (w 0xc7c32940498372 0x14e18f87b480a3 0x1b613a83790551 0xaa2037c4e513b9) (w 0x1982038c2c906de 0x1c1c3b7408d866a 0x22ea048c25f12ca 0x1ec207ac8e70c76)) (q (w 0x13c4b742eb8022 0xe660e28860866b 0x3c00980110f41 0x56440543a9809e) (w 0xde41e3c3090562 0x1fe04f807e88d7 0x1cf225dc7290751 0x13c008800f0026))) (q (q (w 0xf8421a83e48aa3 0x10d60c584b687cb 0x29da0c9c19305fd 0x9d456942ff8492) (w 0xf061d383c0896f 0x287a33dc5691345 0x2240f646878aca 0x1a562228a1a83db)) (q (w 0x1722371c2b514ad 0x125c3fd45c9858a 0xa601180288e1b 0xca2013c023004d) (w 0x17428743298112 0x4d4030450b8a16 0x172c572450f809e 0x172624b85c88e53))))) (q (q (q (q (w 0x1942386c2c30e19 0x13c175473b940e 0x297a39ec25105d7 0x57c48b47b1834e) (w 0x4c00787308fab 0x19c2398c04f0022 0x58439e47fb8c0e 0x200e09f83568fff)) (q (w 0x39e05a82b701cd 0x144a127c493049d 0x134c26581390846 0x1054229480786a6) (w 0x107c28944158866 0x105426984cb0272 0xf541ec84288867 0x229426f88be87ab))) (q (q (w 0x3c3c7480b940e 0x1f54337480f809e 0x47a409c04f0ce6 0x2d40294817813e) (w 0x207e02d851280a7 0x134c2658139023d 0x209e0d388509047 0x1022344c4850d11)) (q (w 0x151c098482b8832 0x4240568a9b0642 0x1b8433e821107e2 0x8c451388f10d9e) (w 0xef40c282130892 0x79c2b786130c2a 0x1d143be85c711de 0x1dcc36087250ef2)))) (q (q (q (w 0x1dec3a889211236 0x16b2098c4e5133a 0x2604328421383de 0xfc60af80a68643) (w 0x19da2a3c159102d 0x5c06e46cf8c16 0x2b408180968dc3 0x83204bc6970cfa)) (q (w 0x101a056c0190802 0x2a62081c43b0762 0x1006318862f02c2 0x1972005c2e70015) (w 0x82a33ec04f12ba 0x16d42dc85690496 0x16d4126820a902f 0x2643c4420b8b76))) (q (q (w 0x9e400a8931059e 0x13f42808060905f 0x58c50744fd809e 0x16143ea85828a03) (w 0x2a223eac04f055a 0x16da419c04f0026 0x10248dc04f0d66 0x166c1ef83dd0956)) (q (w 0xb9453443dd809e 0x8ac14c49359522 0x13c19c495d845a 0x19c439e82b08673) (w 0x25be371869692d7 0x13c29a8537139d 0x13c0098a869337 0x197c1158296933b)))))) (q (q (q (q (q (w 0x11d24d0c04f0f8a 0x4ec09e8ae10c66 0x13cc030413b8182 0x16e2279c04f09ee) (w 0xf4419a44f78ba2 0x1c9e2fa87270b02 0x4c008803b0b0d 0x268e02782eb001e)) (q (w 0x17dc4d6c3d10b0d 0x56c11d49af8b2e 0x196211dc30d060e 0x13c3594659809e) (w 0x1ba602786e88d67 0x245a030c04f00c1 0x13c0204917809e 0x249602789248083))) (q (q (w 0xa381c04f0e05 0x13c3954003809e 0x1e4602787908e57 0x1e723cac04f0f29) (w 0x13c2f0479d809e 0x1e7e027879e8bc3 0x3a009c04f0025 0x13c008400f809e)) (q (w 0x1e9602787a48023 0x1eb23d4c04f0f51 0x13c3d747ad809e 0x1ede02787b68f5f) (w 0x1ee23f8c04f0fe1 0x13c3de47b9809e 0x1e3e027878e8f7b 0x223e2c04f0f89)))) (q (q (q (w 0x13c02c4009809e 0x25ce027897280b3 0xc1a027c04f1319 0x1840ad833d03fe) (w 0xd94154498d8242 0x27162988acc937f 0x182433b84410b11 0x18dc45e49cf8c5e)) (q (w 0x2cc2e3846c93bb 0x278e1dc847a88db 0x25cc3ca833d0f3d 0x283e1f586a0940f) (w 0x286619f833d00c1 0x286e199833100c1 0x4250fc60b0ce1 0x19bc12983810c12))) (q (q (w 0xdfc0084a578ce6 0x14c42998011143e 0xdfc3384a7794ae 0x1d72544c5fd150f) (w 0x29de22c845714ee 0x2a460b0816312b5 0x14e430484411385 0x18bc53b8a571522)) (q (w 0x116422b875d08aa 0xc642e6865294af 0x2a661b98b0a94ef 0x1f124eeca5713b9) (w 0x198432e8a578bb6 0x2b3612f8ab09547 0x1b3a568c94501c9 0x24944be4ad386fe))))) (q (q (q (q (w 0x255c06c863111d6 0x1b4e0e2836f0da6 0x19744abc5070f89 0x1e563ca8a570cbe) (w 0x157e2af8ad50ab1 0x169c24f82d90c8d 0x2b5627f866094af 0x102505c33d1415)) (q (w 0xa0a56ec2db05b2 0x1821c6c38d12d2 0x2b7e265811507fa 0x1332572c45512f6) (w 0xd040304adf95be 0xb4c4a54ae98686 0x9a42e8820c95e3 0x193c184824104f6))) (q (q (w 0x109c11380610272 0x9f4277812095e7 0xc2c18389cb02a2 0x4f417480610442) (w 0x109c579839f0736 0x2bce12182689397 0x19c257ac3790ced 0x2bfe0e582eb0c12)) (q (w 0xde403682ab01b2 0x18e445e82cd04da 0x18e445e4b018c6e 0x9b43c44b038c6e) (w 0xb3415681c5002a 0x2c1605d80d704da 0x18d20b2c1650c7d 0x72401c8b0b8ac6)))) (q (q (q (w 0xb3413682ad160a 0x23a426b86f8961f 0x18e4450863d1166 0x116c4588b1b0df3) (w 0x162c05480c1161e 0xb0c2b186090b02 0xf4c44882dd10ae 0xe41558381066a)) (q (w 0x9b41568b050392 0x2c0c4bf8639059a 0xab416e81c90f12 0x1e22587c2cd04da) (w 0x2c9e13682cd0032 0x2cb6304860b101d 0x2cb42c481c5164d 0x158c5818b0f01b2))) (q (q (w 0x72c1bf82a8964f 0x7c40cd81869663 0x1c5c47f869707e6 0x102c0ba86c70d92) (w 0x15242a581070212 0x1cd425a8a9b0966 0x1c7435d893f0d82 0x23a445884d708ca)) (q (w 0x145429885351166 0x1f8440a87a70c7a 0x19dc31c88a10856 0x1be44584187870a) (w 0xb0c33b85310a6a 0x71442b81871122 0x3042c581b9054e 0x2c9c3ed85890152)))))))) (q (q (q (q (q (q (q (w 0x37c1d2856307a6 0x2cb431c8b011102 0xb345818b310f1e 0x2c3c06c8b0504da) (w 0x1624220866e830f 0x61c03b81c90aca 0x3645968b310f1e 0xb345818b05161e)) (q (w 0x2cb4337418784da 0x7c61b786768337 0x1e22161cb2d0ce1 0x203c22085870b3e) (w 0xb0c1bf829f054e 0x26400a8b2d04da 0x66e0cd818701ba 0x6c2161c9451401))) (q (q (w 0x1e6406381b180b6 0x15942b18036874b 0x10ae0a080c68817 0xc645478ad10e0d) (w 0x164c0b28acc8d8f 0xd0c0bf4165892e 0xc5e18b8a268687 0x76c2a68217144d)) (q (w 0x136c4a686850d1a 0x85e3b4876b0eda 0x9b40cd8aff0561 0x72c4e282ea8d93) (w 0x18fc2c589a28df3 0x1c2445887870a6a 0xb144408a8f0d8e 0x3c008875c8d8f)))) (q (q (q (w 0x135c38647178026 0x228438b85351162 0x145436388bb0f2a 0x59445b85f50cde) (w 0x22cc162894110ae 0x18f441f88910916 0x66c4bf81870c72 0x1b241bf837906b2)) (q (w 0xb1612f89f28337 0xdfc0cd89550e2d 0x27c20cdc6390d92 0x19da363c26d0596) (w 0xc1a364c19b0702 0x1d5c440874f0426 0x27cc30a83110632 0x22dc2c985c304be))) (q (q (w 0x18e42f485f51462 0x220418880e28427 0x1cd44a2894f0caa 0x22c40b984d90a96) (w 0x14cc29b848b1166 0x84c364851502ba 0x61c41f826d0c7a 0x66c1c086c710ae)) (q (w 0x101410542138c72 0x1b2657983a08417 0xd0436485f50ce9 0x5840a982a9073a) (w 0x84c44886f70592 0xe0431c86c704da 0x5843c942138336 0x19ca364c3810dee))))) (q (q (q (q (w 0x85a386c38102c2 0x5942e4863f06b6 0x5cc163859304be 0x5944a388b682cb) (w 0x122c45988b11102 0x574299853712b2 0xac40dc86730a2a 0x22ec36488910e1a)) (q (w 0x1f8436388570426 0x18e431e883f0f4e 0xe040a2818704da 0x89c13341658336) (w 0x203a0c3c62b0c46 0xab20cdc5f70bf2 0x9b4164836b101e 0x1c62109c36d066a))) (q (q (w 0x22f210bc00f0026 0x59631b863902ca 0x1612163c3650611 0xc941c745c98e7a) (w 0xe0406c82ae871f 0x1b2630489ac8c6f 0x1c361c080db0561 0x1c3438cca870e2d)) (q (w 0xf3c31885650eba 0x1b2431c85870b06 0x1da658181c50b3e 0x36c20588130b09) (w 0x1da4305871702c2 0x18e40e2859f0d92 0xf3c3ae440b9606 0xac44ad827911d6)))) (q (q (q (w 0x182c38b83810816 0x7142cf86c90ed2 0x18d2205cb030c72 0x167c0f2475d8aca) (w 0x1da62cf86c883cb 0x51a3b5c37f143d 0x3bc23941478b3e 0x17f433840ef88f2)) (q (w 0x1e1e08089788edb 0xc7c02886a705f1 0x2a6c52c82568f1f 0x258c36080d50eae) (w 0x2afc2e087410e96 0x832409c8810b26 0x9d41878501043e 0x256c40988eb82ba))) (q (q (w 0x14cc0b088b11166 0x20543d385150a6e 0x215c0b2886d0fc2 0x17fc51885e90816) (w 0x182438b8381028a 0x51658186390c16 0x1c6e55f85c10e35 0x19ca409c5c31641)) (q (w 0x182c38b8381028a 0x18e445b8b030c12 0xe042998676828b 0x19bc298871892ab) (w 0x51431c8b0312aa 0x5145438b028e33 0x140429a871692ab 0x220418888b104ea)))))) (q (q (q (q (q (w 0x26b602886531402 0x164c0b289ef10d9 0x18e42058857116e 0xfa411a869e938b) (w 0x1aac083868104ae 0x25e405c88810d52 0x12d41078101012a 0x22c426a879f0966)) (q (w 0x20543d38aad08ea 0x1d643978b030fc2 0x22cc24b8491138a 0xa1c09680a90dbe) (w 0x1d2c06a82830622 0xaf445b85930ade 0x18f447489dd034e 0x102c42b84830e32))) (q (q (w 0x4b631c816510da 0x59443689551359 0x18e438c88b31606 0x191211ac9c50ef2) (w 0x1d9212bc27904ee 0x4b431f876312c6 0x21b415e82351176 0x215c45b859302ca)) (q (w 0x4b628a86390816 0x2c0c11ac3810ce1 0x35c1764287828a 0x1d413c82b10552) (w 0x72c1bf8903040a 0xa1c29c8717080a 0x15842db85b5087a 0x4b42df85c1116a)))) (q (q (q (w 0x102c58181650c7a 0x1c640a28639116e 0x97c0d3838c825b 0xdbc44088910626) (w 0x4b433b8af506b2 0x21b415e88b7028a 0x2c0c205885702ca 0x2c0c140812d8c72)) (q (w 0x95421b8628828b 0xdfc1c0838d0e2e 0x197c338831106b2 0x8162df85c71176) (w 0x19c451783791101 0x8142b7874b01aa 0x2c0c09685f5057a 0x16442b088b5028a))) (q (q (w 0x21b42058857034e 0x27ea0b2c63902ca 0xdfc1c087170882 0x5140b286710bea) (w 0x4b42fa89a91122 0xf7a096c6391606 0x414522414586a6 0x8162b085b682cb)) (q (w 0x1ae035870106c5 0x1342143c5ff0ced 0xd4e22a88fd082e 0xd8e1a585dd0cbd) (w 0x3aa10bc011042d 0x52e0b4854b0296 0xc3a1f4c45b148d 0x1e92205c15f02b2))))) (q (q (q (q (w 0x182248c06107fa 0x4b443b433f867e 0x164e09688e2892f 0x18d231cc53512a5) (w 0x124c41f463f88aa 0x210a322c8b31142 0x2292354c4850912 0x1914354883d091a)) (q (w 0x1aa631d88b68c8b 0x1c0645c851f119d 0x234c45784851179 0x22dc28f88cc8e33) (w 0xb84148476391c2 0x255609a811e8f4b 0x26b6129824b0b6d 0x271646c85c111bd))) (q (q (w 0x27761bd837d0021 0x27120cbc203032d 0x9ec3ae49c58fde 0xd52522c4551463) (w 0x194a1aac05d00be 0x117403a4a478fde 0x18ec45c4a5988b6 0x255604d8954951f)) (q (w 0x2a3e0968a8f11c9 0x1da556c2c90f11 0x2672568c45b08ba 0x219a579c00f025a) (w 0x9b414a4827904e 0x105c1d5807695ff 0x85c31d87168757 0x2c0618982f8882f)))) (q (q (q (w 0xea253dca7b10f5 0x117450e4b038c1a 0x2c16007843d143b 0xeae48683ab0995) (w 0xa62587c339052d 0xc644344ae995d2 0x1a9c17b4b27863e 0x9b45564b33934a)) (q (w 0x2cd61668afe955b 0x237443b88131135 0x121c41f481390c2 0x16cc4434487892a) (w 0x5040a18296892b 0x21d42d98872910f 0x13c40304b37934a 0x227c127884c89e3))) (q (q (w 0x2ce646988af10f6 0x2c3a599cb271665 0x9ec0d94b0f84de 0x2cee10085ba8367) (w 0x2bee1ba827515f5 0x47a0d9c26f0365 0x13d447b4b3d801e 0x13440ae8954967f)) (q (w 0xc7c17d49558996 0x2d0e02888709683 0x21d25a2c5cd00a1 0x16ea5a3c889134a) (w 0xda5a4c5b5049a 0x1a1c3d04b4b8132 0x139445046878752 0x288452c4b4d9166))))))) (q (q (q (q (q (q (w 0x4dc0994a218c66 0x2d3e192887c8267 0xbec17c823903f5 0x2284247883c8473) (w 0x12244244487890e 0x121e24388b91156 0x20f442a8a55111d 0x9b416582908913)) (q (w 0x986130822e891f 0x156a592c4031649 0x54629784cf02a2 0x23925a8c159099d) (w 0x5845a847018e02 0x27e04f803696a3 0xaba5a9c5c30c29 0x18d2157c2eb101e))) (q (q (w 0x253c44c425784ae 0x19444ec85c31112 0x36440749d98caa 0x2c9c5a7886681b3) (w 0x219c4ca887c969f 0x28a43ec655164e 0x28e31984d1152e 0xa5c14882e3018d)) (q (w 0x237c27288cc964f 0x18d40c6878896ab 0x2bfe13682cf15fe 0xaa25abc8ed0ad9) (w 0x1f43f541cb8396 0x2d465a880dc8fd7 0xc3a0cbc1970021 0x13944534b59898a)))) (q (q (q (w 0x2d76104830e96b7 0x235444b8a4310b9 0x23565aa88a890bb 0x1d403b80731605) (w 0x425aac27b1487 0x9ec2b28197038e 0x1104222858896bf 0x2d8e13e863496c3)) (q (w 0x2d725b2c11b061d 0xc0c2dd4b5d84f6 0x27f613d89fc8607 0x2a5c5928b490025) (w 0x11143144b2588b6 0x7f41304629886e 0xce418342618662 0x21ac0d388549693))) (q (q (w 0x2d6e5ad88ca96cf 0x2da6295852f0025 0x2d425b5c4450c19 0x1c6c4354b6d85b6) (w 0x2dbe42a88a7111e 0x2c3c137821d1691 0x18cc2608ad6961f 0x226c19288769693)) (q (w 0x4c08d84d296e3 0xb7c3c44b7388b6 0x2dde114835696eb 0x4a40fc05f103d) (w 0x2b5c2794b7987fe 0x13c627684f096f7 0x1ca5bec633061d 0x26725bfc45b08ba))))) (q (q (q (q (w 0xf3403b499d801e 0x50c20c85129703 0xc2426984f309e2 0x13c608e890d15ae) (w 0x132c08a83f900c1 0x288a5c1c45b099a 0xdd40084a2384fa 0xcf43814b8586ee)) (q (w 0xc141ff84d2970f 0xffe29a890e860b 0xb1a4bdc4f312f5 0xc7c17b42c784ea) (w 0x35e06b803685ef 0x26e2162c3190589 0x25145554b89834e 0x8740e74aab92c6))) (q (q (w 0x87612d8a60839f 0x18212dc70315bd 0xc2418381150402 0x2e2e3e2866294c3) (w 0xcfe5308a0b067d 0xe42419c00f1065 0x2b921c8c085010e 0x9f42784a0b89e6)) (q (w 0x15a413d87a894c3 0x13c41f8800e8f53 0x139439643f184fa 0x159c10544f18ea6) (w 0x23b4195420b8032 0x2142a747298e52 0x1154239472d8112 0x298e0098a6291db)))) (q (q (q (w 0x133a572c1fd060d 0xc2233cc4cb0cf2 0x58c5354b8d8496 0x2e3e13d830c94d7) (w 0x11d25c8c11d00ed 0x19643304b93952a 0x2c425cac6b309f6 0x1f14212841b12aa)) (q (w 0x1154330865d0676 0x2bc0144b1189ea 0x159c2028b24972f 0x2cf40098998964b) (w 0x2cf65ad88d89333 0x134a5adc4bd16f5 0x11745304b7b8832 0x174213867894c3))) (q (q (w 0x3c0088aea8cf3 0x2cdc24a8b4695d7 0x22641898874892b 0x123e0d7848e966f) (w 0x21125a3c37f0ced 0x26725ccc8cb02e6 0x1d525cdc37106e6 0x2dc5cb47558e9a)) (q (w 0x6260c48038972f 0x211a5cecb4b0f11 0x2e7e45b88a90da2 0x22bc45e86d11099) (w 0x179e21385e69743 0x19e2226c44d0add 0x1f1420d842102a2 0x54627789bb0cba)))))) (q (q (q (q (q (w 0x122233cc35f14dd 0x1c6c45a49bb8d1a 0x29be436889110ae 0x226459b82b5173d) (w 0x222642f888910ea 0x2cde213841f0c59 0x271e46989c71099 0x2e7e04d8135018d)) (q (w 0x116c3f381890f31 0x29a20c4c26d08ba 0x12a4325479996ae 0x1f9e2548a928c97) (w 0x2a4e4d2898115b1 0x227c43d89c711cd 0x2e8443d49c7915e 0x2e8620d85e296af))) (q (q (w 0x8e25d1cb9f0999 0x5ac2a54ba5812a 0x2140438392974f 0x13e116804e9753) (w 0x2b2586c40d1619 0x18bc51040ad80fa 0x23b627a88ec9443 0x24324e1c5651385)) (q (w 0x165c3934b05960a 0x1a2626b86888e4f 0x65a073c49301cd 0x17c587419784f6) (w 0x2e065688b80961f 0x2aba575c01315d5 0x139c47c4aaf84de 0x23e602f89a089cf)))) (q (q (q (w 0x23aa32dc65b1395 0x18c45aa48eb80f2 0x48e4c681229343 0xca21f8c11d07e1) (w 0x106c0814025804a 0xea412585bd135a 0x19c40b183350b12 0x19bc29685610a62)) (q (w 0x9e4386424b8bfe 0x162632d8a048653 0x268232dc16311d5 0x54091470d84fa) (w 0x23ae13f8b328247 0x2c0205bc0b708c9 0x168451c498d86ba 0x264c51788349343))) (q (q (w 0x169c34149ad8626 0x4c00887528b4f 0xdbc1574683801e 0xba42558ab49397) (w 0x1fee1b887fa940b 0x2132190c32115b1 0x27d255ac89f1326 0x82403949f585ce)) (q (w 0x641064b33880a 0x5041f88b330812 0x285440f8513061a 0x46c26684d30832) (w 0x159c5404b3380f2 0x2b5c40180a69503 0x179a280c27d0a02 0x10145b94b55903e))))) (q (q (q (q (w 0x19745c3865e9757 0x96612c8614970f 0x18620b7c16f0a95 0x251439280550a82) (w 0xc941c987070e16 0x14dc1be867280ab 0xf40d181e08a83 0xaa2348c6911356)) (q (w 0x2b5c1064bad84ea 0x203c13a89bc975f 0x130c18549bd85d6 0x2a8454080e88987) (w 0x225c5cc885c81d3 0xb96172876e90bb 0x2a0643287b11099 0x2cea275c4eb0ca9))) (q (q (w 0x2e545c344c38986 0x2e661168356972b 0x39a5d8c229036d 0x2dbc454497192e2) (w 0x237c38d886296df 0x218e46c8879113a 0x20ae269882b0999 0x2366498833512a1)) (q (w 0xf8c1f0841d08a5 0x194c2e38b3c87c3 0x13ec39543e38caa 0x99a20ecb8712e6) (w 0x2cf63168623048e 0x7aa5c6cb8d0619 0x2320e0c2630382 0x168c32145898b12)))) (q (q (q (w 0x208435045a385ce 0xa22350c7b30fda 0x1ec59947b3816a 0x1e403d8baa8fdb) (w 0x29845ae80729043 0xaba599c8210236 0x15541d08bad0486 0x2eae1c3836505aa)) (q (w 0x80c0fe8b8300e9 0x2df426641fd921a 0x8ac0da4b7d83fa 0x8ae13e8986836b) (w 0x261e1be837b1379 0x110e2c184430b09 0x2d263818b49136d 0x2eb621f843b0b01))) (q (q (w 0x2ece2c2873d0b01 0x27da5dac3b10236 0x176433149f785b2 0x96e31a825b1222) (w 0xff43318303099d 0x96c319833f0bae 0x13345da870c84b7 0x130a181c6350996)) (q (w 0x1c0c27d86b30402 0xf7a19fc4f91432 0xeac01d8035082a 0x2c8a261c90d0996) (w 0x256c154860d05b6 0x133e2cd89010392 0x71c0c78b651345 0x27a40db46b38b06)))))))))) (q (q (q (q (q (w 0x7f45108307067a 0x116c52186b30c1a 0x96c2cd83030c66 0x234a12dc9f7121a) (w 0x2d2412d430394f2 0xec20a83dc84b7 0x18bc48684cb0756 0xeae2b085650ac6)) (q (w 0x114c29e803b07b9 0x15841d584f9167e 0x27dc12d85630aca 0x17262e4868684b7) (w 0x1a1e3d486030021 0xfa42cd85c90076 0x1612480ca611666 0x1832488c59d0386))) (q (q (w 0x9462c2858104a2 0x454183828d16ed 0x18345108b7d03fa 0x1c3452186350d66) (w 0x166c3218251079e 0xa3612d8a611202 0x4c008803b0b91 0x17265308b33005a)) (q (w 0x1acc2608b130c19 0xf3c3868a430c6a 0x2d542cd85c904a2 0xa3612d8a61051a) (w 0x10cc01d8035165d 0x18bc2b18565100e 0x96c530828d0867 0xfa43d4807684b7)))) (q (q (q (w 0x2db2146c90d0c02 0x270c4ad82a9087e 0x1c3403b84c18392 0x29e60e484429203) (w 0x1ec22d8b790995 0xcfc5aa4b1380fa 0x2c4c480433f8ece 0x12ec30083d1121a)) (q (w 0x96c03e807b0b36 0x2e02480cb490ecf 0xf72591cad1100e 0x2c8c00c891f11ee) (w 0x10e43b3890114c2 0x1ec2cd83d10976 0x1c0a21cc25b00fa 0x474530890d15ae))) (q (q (w 0x18c42b1856500ee 0x161212dc25b0872 0xe401d84398b36 0x2b7c19889fd0ecf) (w 0x240612d890d07d2 0xc1c0d985df04c1 0x2e0c1d883311222 0x18d20d9c1fd011a)) (q (w 0x240458181b30e1a 0x96c26584cd0236 0x1a1c22d87668367 0x96c046890d1666) (w 0xb9c0f541fd8366 0x286c19883d5036e 0x2df418384c9065e 0x18341238a21049a))))) (w 0x166c12886b30afe 0x116c0fe8a430bbe 0x23448681b30c66 0x8d84b6)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5608350678745258303493),(1,139101912703165),(3,14647012050793696116740),(4,1139547609620979909),(5,1121528812863496361),(6,12953542825),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,169882935853116),(16,136904298897601),(18,7220805245384093762741566316027932),(19,188186834760201105790816354310),(20,210470662604424519479910858758),(21,17114685630),(22,129758144192687),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(30,17716936713),(32,11275534473),(36,127558516334631),(37,16712007873),(38,15089778950057228369924),(39,15906611389),(40,1711436585125765173),(41,37782916742515490650759193),(42,170159961037242174438517758557714381144096),(43,16712081621),(44,139103993340097),(48,13691617436),(53,311984466314865308045613858822),(54,140200283406502),(55,12544348973408069525572),(56,1148524019999719590),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,10403119255),(64,16712007861),(69,2039989),(70,2832533601332266646466788306758140226258321595),(71,140203706032315),(72,93393688966275664114425881),(75,4828646273487268707177574572442548048733716484),(79,106663500800151),(80,122609707712663),(81,8117553791813754970268),(86,932356736383549611),(88,11363460092572981239833),(89,208915598762044),(91,12544200349672429494301),(92,10182981046451145187346),(98,4612172464366111072297),(99,954848893111279762),(100,954862087519248530),(101,1121515616307740821),(102,104465954127895),(105,1252017190694215698),(106,3547445),(107,106663500783767),(108,113261375856791),(110,86871620378770),(113,855787295844245658),(114,1711436584387829820),(115,84628386424216047893815318),(116,75264303258659234071855266),(119,8117526774614708134039),(120,8781713157805590405283),(121,65591974179868388673921171),(122,17047715964),(124,130857723322570),(125,554662426678488025538321612936),(126,139104396075228),(129,119860459299015),(133,3383679),(145,76472601789873624123146395),(150,121),(151,106389051217824414873919509),(152,170159961037239700674133249156756889714692),(153,869299194036461723),(157,65289853400927223747420313),(162,8560244127685068505224),(163,13087695017),(165,7140101456227233525095251621126152),(167,124825059142337090847719446),(168,9335065933273680527541),(171,1008928924963709084),(178,15121510078609214046209153087049875460),(182,96718677547953526690521113),(183,106389051217826615440678937),(186,10625612834976808796184),(189,75262569062031781549850772),(190,9408816864274932793496),(191,1008894837821505688),(192,2040033),(193,1896077572778139689),(195,72846562326909969168187560),(196,8080628783416612397208),(200,855787295844130979),(201,103915862737067),(203,68311909709049317496742046),(205,132507191459991),(213,6789217068525546659988),(216,92370051023005),(218,130304208838818),(221,8670969634171383210138),(222,1121502422638174372),(224,8892375579808369025160),(229,104465954128047),(231,11476992165),(235,140203504746662),(238,11585118262331840045082),(241,3121461),(242,828759099802173604),(243,1603340298196000845),(246,14462675240287337824262),(248,140203706269889),(252,132507124678822),(258,130857723322538),(261,8707921669112951423148),(264,1342104578082299938),(265,113262651236533),(267,1144027566728003710),(268,15680214383551335211049),(269,8781713157805590323373),(270,96718677547956825762406441),(277,986392784549527699),(281,11806208974138999431207),(282,17114710175),(283,8892199942721839112352),(284,777516413555760094552778883098),(285,66801195160903945496641682),(286,10920940896786378424337),(293,17114685665),(295,29319919527918514207105049),(296,76775645036654204500426950),(299,124259109847234),(300,111225344864161882050142255),(301,42208039780441315124853161821388390587),(302,18776927656597554358921924727409786884),(307,864788446912544936),(308,1080961229026328744),(309,1080969476504428716),(320,17114734814),(323,140203504943294),(325,93090424327065744601022489),(326,71032583247640519492747451),(336,815243352714961044),(337,240188780772717486579781115929),(343,927845989192417438),(348,1008927823371681944),(351,589330490434425815846331203746),(353,1878069771338784859),(354,309519166034519324153791078441),(355,106115490078874),(366,101167016517782),(370,115153763279410692893253657),(373,113261375971486),(377,16711590041),(379,11585118262331840045098),(383,102266125508775),(385,9372026982012914884704),(386,549711573879897606298606723251),(395,153823748380749206129592357108796140601348),(400,37782916774056083151298585),(404,140198873915539),(405,208915598319661),(406,1711436584387518493),(410,113262516822174),(412,112162871140533),(415,39881606799420940087001428360791834811),(417,67706967192911531851628696),(424,1135012671898730676),(425,8634067138824910708890),(426,1135019818925662394),(433,139104395632813),(451,16711876801),(452,1085496718383661222),(454,19647332235249631598346276),(455,96718677547956825762471968),(456,1441187619047669777),(460,136350650007592),(466,4300326452619072284963998948040850),(468,1071980969953968286),(469,5050914271142928322490122947223720),(473,70730351792736862132076698),(477,254426609642326730393683722865885989214686525366779908),(480,178126521458757),(483,7010609527555859202200),(485,179225630400578),(486,8338914725097725526211),(490,8707854107422429339785),(494,1121510669713703080),(496,72544109475053029327159432),(497,114857251076368393546211388),(498,1044953874698895496),(500,1058467972988494019),(504,5111716931694100839933007115747475),(511,140203907571919),(512,1022439721631121555),(517,842270998262964375),(522,131956429430987),(523,139651802579102),(526,139104395944123),(533,995412076083191954),(535,1139516820744839325),(537,5111783786803710073827198726996114),(538,102266259726501),(540,136904365883558),(545,127558517121190),(550,202867143933988),(553,1080987069898670284),(559,119860996235427),(563,26297272829388478740766745),(565,9408686257138100912280),(566,563010433741979690),(567,1711436585126027349),(574,3383639),(579,136353670168665),(580,6490896017779829669019916712968252),(581,136354475475033),(583,103366241132713),(584,72846562340430665466871964),(586,114856808354489731648561244),(587,16644472884),(603,140200350539946),(604,106389051217826615440973849),(605,1071984269831028894),(607,2039992),(608,5050864751122877970648476025118866),(609,326709956869051326002409990618059323695266),(615,42208039780444337586917592093278101650),(622,12544195846072802320452),(625,1531277205526192205),(627,29319919505400516070252573),(628,1067481766225600674),(629,4612100382582213353492),(632,67707668191693884584075357),(633,121510733455532),(635,9335137999664885350570),(638,123709890928812),(640,343041682346469918873851497681319313457299),(642,139104060448981),(645,1135030266232520916),(647,112161730027669),(670,70730351788226115544768659),(672,140202430914719),(675,102265051635863),(680,927847088032825408),(686,231454446256164),(687,68010194893607204887429272),(696,1032507282617525127741683703844),(708,9335174003719872667816),(713,16913465468),(721,136905372475561),(722,139650997174418),(723,2039977),(729,1711436585461702748),(740,41875469097793256291284592489198502075),(743,132506923630790),(751,138554573168874),(752,71939757254703061325463722),(755,1135039063399309484),(781,9371954918369550155922),(783,2040021),(788,1085497267535339696),(795,1148519071190605977),(796,17114554575),(799,124259512524978),(802,123159530635353),(805,1121523865665151129),(807,995399983804268701),(812,1139541013624758459),(813,1053964920901877919),(821,14093884489946221781051),(822,72544109475053029192925320),(828,38386973823956482364186649),(829,1062978718233223331),(830,139103993299125),(831,2924853),(832,14794631044877875544068),(833,954876382378442836),(834,3514721),(836,12986944727088997507152),(837,106389051217826615239647257),(838,3547457),(839,3449175),(840,4326747480118880827597758293275271801344229380),(842,8670987650768714547362),(843,14499483139698522718212),(844,14794640053176776130566),(845,14942204997467551956996),(846,125731753507048062728749078),(847,14351918195407746891782),(848,579387977797812130688010534940),(849,1860009738398629923),(850,126941195826498353548836900),(851,3121467),(852,16107167856),(855,1148524020200947862),(857,4827787958159715387323821547995299),(858,3449113),(859,16711876792),(860,3514649),(861,3416405),(864,3383643),(865,3416379),(866,3416411),(867,12752167081),(868,140203303493798),(870,3186987),(871,140202632265903),(872,27808503967444253914079257),(873,1148545461281693849),(876,3449129),(877,140203907703006),(879,3547433),(880,107212988154007),(881,1387144422915153961),(882,16712081624),(884,8781708649255677542556),(885,873800593164091450),(887,16712007737),(888,3449141),(891,106115624247446),(892,1148541612789653662),(893,873790697559441448),(895,927837191354384408),(896,1144050659827318879),(897,139103053766828),(902,9372026982010902241459),(903,1053948976305422442),(907,113261375897686),(908,1144037464882528345),(909,4169459615445604016169),(911,111225344855152482161532969),(912,3449173),(914,3481969),(915,1148550411298791582),(916,563008784273154093),(917,139104396091548),(918,1585320401323098129),(920,1135020367473262716),(925,14020507397294648033377),(926,131405465313438),(929,136904768397481),(930,3449189),(931,111225344864161882050142249),(934,3383659),(935,3416427),(936,3481963),(937,954869784503271508),(938,3023211),(941,3023201),(942,14094319779),(944,1603340847951487017),(945,1144046261780742239),(946,1603340847951552553),(948,140201625460902),(949,2089135),(950,140203907334319),(951,96717644530287597978984473),(952,1071985919098699949),(954,562164749229097569010686127702842412154884),(955,1387144423384981545),(960,1535758262815981588),(961,16711852216),(962,1148524020402397338),(963,140200350539803),(964,6789217068525479542932),(965,16712081592),(966,11363757331797856657449),(967,4612172441275964235802),(968,1067481769648562348),(969,17114579137),(970,139104395894965),(972,4612172464366312497211),(973,1148550411701575856),(974,132507057873052),(975,139103053717676),(976,1071980969148563602),(978,9187325324955051434148),(980,1071985916682657955),(982,139103993299137),(983,139104060399809),(984,29319845709401078253297689),(985,11363577188362316185625),(986,4612172440176251281428),(987,139103993290945),(988,139103993241793),(990,139103993036956),(991,1085495067505197231),(992,4612194957624632320041),(994,139101912670389),(995,6198790602642570936341),(996,122605748281490),(998,208915598811228),(1000,64080853794336300875415704),(1002,8560307168732727623846),(1003,124259109609619),(1005,130857454584003),(1007,129206912049330),(1009,851279295821291666),(1011,136904768757913),(1013,139653010940079),(1014,343041848743425162644217678445854953193631),(1015,131957099831405),(1016,1139547609620979898),(1018,1144042956669296749),(1019,107603769945603031427776580),(1021,140203504705711),(1023,1076482920313839767),(1025,9298023808193998979221),(1027,76170591776986187913904325),(1029,1008926177526521949),(1031,113261375897751),(1033,41210936123060651407057474781035978856),(1035,71939794188730202729169068),(1037,981897980142665818),(1039,1135030266232471725),(1040,8670969634170376511647),(1041,67103463608383188885553298),(1043,837768498012176421),(1045,70730351788228314702299290),(1047,1121495824293216403),(1049,927837192025522216),(1070,53173988189125156632816830249959915576),(1073,623994323982949552891488075886),(1086,14020390289414376366172),(1091,995395035397914781),(1092,4868303249488360244021819981299804),(1130,9298240000219713241181),(1132,1121509569060913302),(1140,136354475966553),(1141,58033051441885882312204330),(1142,1139531116745236676),(1143,563012082808356932),(1144,14462598659850004201478),(1145,1711436585125814325),(1146,1711436585461358645),(1147,121510263562434),(1148,1139510223473844372),(1149,1589821251902939156),(1150,990912328840634522),(1151,14351864145614343290884),(1153,17114341551),(1154,136903761068118),(1155,15772303538),(1156,17114685662),(1157,3481957),(1158,999920078253678739),(1159,140203907596495),(1161,16980222155),(1162,61150978808562874863023971386710753328),(1163,131404995747998),(1164,15168323765),(1165,9335124487216131555484),(1166,132506923385002),(1168,1630365194897940522),(1169,1071985917487964323),(1170,140203773190302),(1171,2711877),(1172,132506721837219),(1173,8117540287063797440659),(1174,623992812530671267157087068330),(1175,11363757331797856657444),(1176,136901345722518),(1177,127558517022886),(1178,314474552895283151809292992537),(1179,1139530566318252226),(1180,136904768495797),(1181,3383611),(1182,2924885),(1183,3514709),(1184,12148088982),(1185,1071984269831037097),(1186,3416445),(1187,17114734782),(1188,16711688361),(1189,106115422945430),(1190,3481897),(1191,1711436584052072507),(1192,136901949825174),(1193,17114579151),(1194,8117553796212875280533),(1195,1139532216055341237),(1196,1139515171880214682),(1197,12752019606),(1198,1067454278904684692),(1199,1044936280432255112),(1200,1044941228234580104),(1201,3416421),(1202,3416373),(1203,136903694753973),(1204,2629941),(1205,9408767323580660957334),(1206,194072191795292),(1207,7971749568271295158981466295238660),(1208,93393098616422109410435094),(1209,139104395952315),(1210,14020088499305101877301),(1211,2924841),(1212,140200350539930),(1213,999919528095088794),(1214,130857454813353),(1215,140200686035094),(1216,3121493),(1217,1387155418031398937),(1218,139102986444981),(1219,140201558532283),(1220,136904768684213),(1221,2040024),(1222,11584848044704527540250),(1223,3984965141015310966809),(1224,57491281268285738268900803298793144324),(1225,11363577191111565156377),(1226,1711436584052072501),(1227,309514329740872988888255602720),(1228,38884422113922013366774196199052525724),(1229,9408956492909703970936),(1230,1117005968963780728),(1231,37783101322573159686963280),(1232,16712081561),(1233,1071984268488851614),(1234,1711436584052023349),(1235,140200686010537),(1236,17114710209),(1237,14315015698961427202052),(1238,93093486900929089828773941),(1239,16174932134),(1240,37783101309053563638030404),(1241,136901815607460),(1242,136901345706045),(1243,15168323771),(1244,1603350194002133028),(1245,8782808302992468426925956108288060),(1246,1148531167227920542),(1247,869297544769192102),(1248,15570878627),(1249,15973531811),(1250,138554573144173),(1251,628949710548705114994840371326),(1252,981904030073552986),(1253,9408767325230331183262),(1254,1607818056078630948),(1255,1148533917349298342),(1256,17114579103),(1257,1445689569273405482),(1258,140203705983151),(1259,140203907309743),(1260,114856808354493030586097756),(1261,954870333856481429),(1262,1148531167496462499),(1263,9371950397727291424942),(1264,923343489412317364),(1265,990910679572709445),(1266,1630365194897940554),(1267,1076488965346123938),(1268,1139515171880214698),(1269,131957302050973),(1270,16711491737),(1271,1896074823730634793),(1272,104465954128041),(1273,37783101322573159686701104),(1274,136903694753961),(1275,136901949874345),(1276,4612194985665400111152),(1277,132507124908230),(1278,1058450378654703779),(1279,140202632265839),(1280,1711436585126076507),(1281,140202632290491),(1282,136905372475545),(1283,139104395894971),(1284,1711436585461702716),(1285,8670969634171584471212),(1286,16712081577),(1287,145655974592827369775372087065332959723524),(1288,1085497268139319472),(1289,9298082356639026282652),(1290,76170591772478738653487284),(1291,96717644530288698228908057),(1292,139101912670395),(1293,112163139592379),(1294,990912328102273171),(1295,17114316975),(1297,986391685037899923),(1298,9371954915616207380573),(1299,2292152470062705267505270049783812),(1300,14020088508102268952661),(1301,9150593986731625611357),(1302,139653010899039),(1303,1387144423317872681),(1304,14094393507),(1305,1008926177526276180),(1306,981883681323606068),(1307,14056711752231344865312),(1308,16712007833),(1309,14228119636),(1310,17047388244),(1311,12080635956),(1312,136903493427353),(1313,76775645036650903817699474),(1314,120410818961571),(1315,1711499815500619836),(1316,16711852185),(1317,9335169511115562352746),(1318,124807321944214),(1319,96718234826099056934559785),(1320,8265136760400524181693),(1321,1589821251902939204),(1322,96718234970215894344867865),(1323,16711852201),(1324,120410684645538),(1325,12987449133546267705432),(1326,12544222869869589602329),(1327,29319845709401078253256729),(1328,9298158932676165722259),(1329,1008919577906888800),(1330,1121517267790217364),(1331,13134568226420125245481),(1332,1711436585125814331),(1333,1004408832393609375),(1334,96717644530287048760139807),(1335,70729244807920410675757142),(1336,2039961),(1337,1080992561953103958),(1338,27808540860932401333182484),(1339,1711436585461358651),(1340,127558517121187),(1341,9372026982009962094644),(1342,12544200349672429494291),(1343,11363577187812560371741),(1344,5152148033124554337217198472757301),(1345,1121515618521759768),(1346,196271215050812),(1347,17114710191),(1348,17114734767),(1349,927840490963058740),(1350,792320012116377257676477235225),(1351,2081016),(1352,14966612127),(1353,37782326455726625052336153),(1354,98966449619093),(1355,990912328639266975),(1356,140202833617055),(1357,12765583799854018551837),(1358,15772303523),(1359,96718751479049958145302553),(1360,15168397459),(1361,139104395952309),(1362,2892123),(1363,16711614617),(1364,11363577188362316226585),(1365,126037305911893614056530024),(1366,869294245160435860),(1367,71637488735172821102379162),(1368,96717644530288697490612249),(1369,792320013149539043741066928153),(1370,762647838073574119013219794997),(1371,1116998264529788969),(1372,136901949825190),(1373,10920940896787183771665),(1374,1657386792662138897),(1375,1603343596931948585),(1376,8744621485983115149468),(1377,96718234826099057001693231),(1378,1715923141249425482),(1379,1080967826297438376),(1380,559603305986690145413538037923),(1381,878300893853974677),(1382,96718234970215894479085593),(1383,309512516130751096919064748057),(1384,120410684907682),(1385,17114579119),(1386,139103322153148),(1387,855786745484386458),(1388,12544200349122673680409),(1389,12544222869319833788441),(1390,16711622793),(1392,7859159753297432559769),(1393,9187437918794227794073),(1394,7010609527555859275949),(1395,16712007905),(1396,7527140877968797368468),(1397,8855364992571938938989),(1398,136905171419302),(1399,16712081633),(1400,106115422691478),(1401,136353267695774),(1402,140203706269883),(1403,140203907621071),(1404,1004406083547381919),(1405,70729207950471509595930778),(1406,17114734785),(1407,1121511768084250772),(1408,11584848046354197815322),(1409,76775645036650904623104158),(1410,8117553783566612283539),(1411,140202833830078),(1412,1080995314088116392),(1413,14094459058),(1414,1486237360290619461),(1415,855786745685713044),(1416,139102919499957),(1417,999920078253842627),(1418,14020088499304699224117),(1419,12544348970109601751060),(1420,1711436583985127484),(1421,140203706294479),(1422,176480005750844),(1423,37782916652445147639250992),(1424,309519166034519324153791029289),(1426,1062978719441445059),(1427,616558219569349973360910762130),(1428,136904298897592),(1429,17114710203),(1430,140203772854423),(1432,140200082030767),(1433,76170997605355808047456415),(1434,99516809420948),(1435,1085495068377850032),(1436,5152286700545276938076911628435548),(1437,8707921672961711890605),(1438,72846488539933674329964712),(1440,11585118260682169860122),(1441,114856217815451453128179771),(1442,1711436585461309493),(1443,140203706269871),(1445,106663500767381),(1446,1008922873152905302),(1447,864793395117137981),(1448,8117553791811473039506),(1449,111225787599531549674766384),(1450,9298240007367345021140),(1451,628937619666925237949220487224),(1452,67405695067783848804106410),(1453,67405768890801585246396594),(1454,1058450378587398298),(1455,927844338582708382),(1456,124259780911270),(1457,124258908332179),(1459,954862088324022309),(1460,1013432526403297454),(1461,9372026984762365960366),(1463,594281948839714265106926649428),(1464,9150449850652828827709),(1465,67103463590368790980288686),(1466,75262753529472518376931476),(1469,8191349784655307579546),(1471,120410684539039),(1474,113262516986019),(1475,139104060399803),(1476,13134644789265473904681),(1477,1139540462862434485),(1478,846779546229661850),(1479,846779545692692634),(1480,8080606256072827879579),(1481,66498890031626628566835352),(1482,139103993290939),(1483,25692219556204164505796614),(1484,9298226471827102138524),(1485,9408956483562110443640),(1486,58639691468378040452792471),(1487,116558635663509),(1488,1080994218401947820),(1489,67103500542409232119693461),(1490,6369414459848786694576364610297875),(1491,106389051217826615440973855),(1492,1441187618913452049),(1493,75263934310259814978511006),(1494,127558517121227),(1495,579413369261873683508621492378),(1496,103915929796773),(1497,1044959372189941918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475908,get4 s2475908 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475908 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15841d5859d0985 0x6ce31785630aca 0x6de21f843b1385 0x290c38683d10981) (w 0x6cc046828d1626 0x25242c4408d921a 0x2d542cd85c883fb 0x986046825b03fa)) (q (w 0x942146c26f0c69 0x2984521859b079e 0xcbe130825b03fa 0x984197827b099d) (w 0x98612d81fd14c2 0x2b4452188070799 0xf441ee432f8866 0x6fc50d841f0663))) (q (q (w 0xeae00c88f70322 0xeac1e6c59b0885 0x234130833f065e 0x96c0fe8a610866) (w 0xa3450a830a811b 0x1cf422d820d0236 0x16142c080390bf2 0x96e20e881f0b2a)) (q (w 0x1e8408a8a590375 0x17242f8879d0752 0xea0ddca611666 0x133408d8bb30762) (w 0xec2c242618996 0x107c31340398072 0x160c2898243084e 0x2dcc26985f9022a)))) (q (q (q (w 0x116c130825b0762 0x29842ca81bb0072 0x2ae41ab41bb883a 0x1740a183b284b7) (w 0xc24187818f04b6 0x442f8811b15ae 0x6ec13d89290d66 0x1654025841d0b2a)) (q (w 0x158c2b285a48377 0xf4c0e4807684b7 0x6ec2fb84430b02 0x1074530859504b6) (w 0x11745b1408d811a 0x116c5ca8a428377 0x1832130c1bb136e 0x2e14130425384a6))) (q (q (w 0xec1ef432f811a 0x23dc229853d006a 0x15942b181b309f2 0xcbe2cd832f0ac2) (w 0x50413e8b8d07e1 0x106420285130072 0xa3426684d3142a 0xcd448b8582867f)) (q (w 0x117419f43ab9766 0xcfe08d882100e6 0x1fb426983b10e19 0xe21d9c11b051a) (w 0xecc1f8c45b08ba 0x2341d5833f04a2 0xeaa128c59b065e 0x9441b3833f8b36))))) (q (q (q (q (w 0x9460468b85011a 0x4741b3cb7b0a79 0x18bc2b084330366 0x1da0d9c32f04a2) (w 0x2b440dd8635060a 0xc320ddc08d0366 0x180449141ff83fe 0x6cc0e483cc84a3)) (q (w 0x100c12841bb8376 0xc161748aa684a3 0x286451184e9170d 0x243420c856100fa) (w 0x158c03b811d09a6 0x6cc0dd862f0aca 0x8340a18a22865f 0xcbc40f83b38a26))) (q (q (w 0x47448684d30832 0x158c2b2856100ee 0x6cc03e81bb0c5e 0x16541bb83aa8367) (w 0x2e42046c1b3011a 0x2eb42c084d307a6 0x16541f8808d0bee 0x17450941bb8366)) (q (w 0x6ec53c808c865f 0x2432046c1b30b2a 0xeca0ddc11d06ce 0x134c40f807d07ea) (w 0x96c08e890d0376 0x23431785650ac2 0x2360c081b3083a 0x6ce10085d50b6d)))) (q (q (q (w 0x22da0ddc63b14e5 0xa74321425b94de 0x26dc0e48ad086cf 0x160a1d9c08d16c2) (w 0x19021e6c249049a 0x90c2c143f58aa6 0x101401d4243848e 0x180c10385bd0456)) (q (w 0x100e5d7830e848f 0x10ce0b081630a01 0x2a5c50a82750611 0x58c2198039080a) (w 0x17a45758b208867 0xea439888330036 0x2da400785511516 0x162c2ce80e90a5e))) (q (q (w 0x29641f8861b1486 0x116c31983b3011a 0xc3a074c9b708ba 0x80e0088203067e) (w 0x2d740c7860d15d9 0x80c03c8163061e 0x26dc31984c501d2 0x3a613083b3011a)) (q (w 0x1834130c59b0d65 0x80c03c816316ba 0x3a413d875d098a 0x1602074c08d0766) (w 0x18aa101c441088a 0x14ec2fc824307ea 0xcfe2ca82030026 0xe400783cd0455)))))) (q (q (q (q (q (w 0x165410183ab067e 0xcfe04680e90cb6 0x91e1d582471345 0x454123852f0865) (w 0x17c42e781b30922 0x10741f8828d067e 0x23407485950406 0x24a454880108367)) (q (w 0x3a42ca82030366 0xc0431a40e9811a 0x3a450d84ed09a2 0xe7c2aa86408367) (w 0xec29d83b10366 0x8ac1218bb301d2 0x80c1d58b03079a 0xf540f541b3811a))) (q (q (w 0x286c2ef8bb105ce 0xc3c18384bd098e 0x6cc13d8b5f038e 0x90c5d980e9051a) (w 0x80c1d58b03079a 0x18cc5ac41b3811a 0x2c0c1d583cd0366 0x6ce2cd808d0406)) (q (w 0x6cc0e3c36503f9 0x14ac5d541b381d2 0x186c128853a83fb 0x26dc22d845d03fa) (w 0x6ce074808d0366 0x9820fec08d0cb6 0x1e403d860d04f6 0x2340d9816303fa)))) (q (q (q (w 0x2d745bf89b683fb 0x6cc08d816303fa 0x9f420141b3811a 0x12a0fec07900e6) (w 0x3a40d982038b2a 0x934115807481d3 0x92411541b396d6 0x6cc4d1858700ea)) (q (w 0xcd412985868367 0xd9c20141b38366 0x111403b8587023a 0x18c404681b300fa) (w 0x3a42b085650ac6 0x6cc220853a8367 0x28720d9c08d15ce 0x166c0d9422b9226))) (q (q (w 0x189a123caef0367 0x7141338afb009e 0x2c142c38403103e 0x110421b8445023a) (w 0x23429d87eb0c36 0x15842b285630c62 0x6cc20e859501d2 0x6cc2ca804b048e)) (q (w 0x46c0b181fc8367 0x158c2b285610366 0x261a046c08d01d2 0x234583852d12a6) (w 0x18241e9858081d3 0xeac36780128367 0x114a01cc0390366 0x130c47b83df083e))))) (q (q (q (q (w 0x158401d803500ee 0x23401c862f0ac6 0x254c046403981d2 0x22a201cc0390022) (w 0x1b3a074c8a50912 0x254c00741b386f6 0xe2123c08d0366 0x2340d982470b36)) (q (w 0x1d41e787da8073 0xe429a89bd0c16 0x182c4ea4247811a 0x277430586b2849b) (w 0x9462b2827b0022 0x944123824d001d 0x166c04680390a6a 0x91e2fa89a28073))) (q (q (w 0xe42ca89d707fe 0xe60468541011a 0x1e22128c6030b79 0x1f544f84253874a) (w 0xa360e282d904c3 0x91a180c6031285 0x1f8c23c42478b2a 0x13d458886610012)) (q (w 0x24476433588aa 0x3c00980348013 0x14d429b8012867f 0xea615a8834874b) (w 0x1d721d5c5770559 0x167432043b384ee 0x70e0e1858687a7 0xf56517867f157d)))) (q (q (q (w 0x238a1fac12d11b9 0x22121ffc8d70b8e 0x1594039441d9686 0x46441544338ac6) (w 0x10ee4f58ac08233 0x114e2b1856500e9 0x2c321dbc3cf076d 0x289a248c3c1124e)) (q (w 0x1dac4cd416982d2 0x130630f84bd825a 0x47a261c37b15c9 0x47e02e83f900e6) (w 0x19bc30489d11339 0x4b42608ad307f3 0x164442f44c18c3e 0x201455d8800898b))) (q (q (w 0x7e62fa81f8898f 0x2662264c1c50d91 0x197208cc0170232 0x70a21dc6610876) (w 0x9b459841c38b3e 0x260403744cb859e 0x133e1e4848080df 0x1202274c4e510f9)) (q (w 0x9c4dc43cb8796 0xf7a276c3bd0b1e 0xb6c07b43df94b6 0xa8c0ab80c90dfe) (w 0x1a0c28a84d509f6 0x2a2c1c28a63001e 0x10ec40782eb1262 0x203c38b83851262))))))) (q (q (q (q (q (q (w 0x75c1238039006a 0x3c01d84c105d6 0x14dc3b58011074a 0x272a064c4bd0a6a) (w 0x12f4064855105aa 0x32629b85350ed6 0xee4342859b07bd 0x13c42d989b10efa)) (q (w 0x6c38780c90e62 0x121425e824703ae 0x298c00880350076 0xe9438b82eb001e) (w 0x14d429b876b0d06 0x512064c4c10a2a 0x32456940f7882a 0x163c2c68860828b))) (q (q (w 0x55c26288dc82af 0xf7e0e28768874b 0x1056271893d03cd 0x7d43a387551241) (w 0x293a25ec5c10bde 0xc4c1ad81f513a6 0x138e2b28788898b 0x3240a2812d07f1)) (q (w 0xc6c08682fa87f3 0x1c4d586bd03e6 0x179c105400791fe 0x46c415420b903e) (w 0x13c63618b0085f7 0x19cc33783811249 0x18bc41144fb8192 0xcfc2cd80f70b0a)))) (q (q (q (w 0x51400782eb0022 0x3244a982810072 0xe0427d84c107f2 0x1022064c0c90ce6) (w 0x20ac411800f023e 0x221c593411f801e 0xcfe2ce8742828b 0x27421fcc4831315)) (q (w 0x14b456944098a6e 0x4438744fb8192 0x19ca280c013001e 0x4408f451386f2) (w 0x47e064852d0026 0x4b427d84091339 0x79c276856c89f7 0x18e427d44ed8b86))) (q (q (w 0x14d63038b4689f7 0x86e2ea821b0c49 0x1cf448b862f0871 0x92c5838409023e) (w 0x130431c8ad30072 0x13ec064852d0cde 0x220c028886e8193 0x21344b88ab4823f)) (q (w 0x140c3e24409913e 0x197a21cc65f0cba 0x4ec07f44c1868a 0x3fe06182e30946) (w 0x4ee06485390ce9 0x14ea27dc4270a19 0x2582281c5390192 0x140a286c03f04ca))))) (q (q (q (q (w 0x1674146452d82c2 0x11ea29bc561051b 0x135c4564539878a 0x14ee40588c711a2) (w 0x22ba0b7c4db02dd 0x157229ec6f11326 0x15060d3858f0b9a 0xc220ffc27b03fd)) (q (w 0x22422a9cad71006 0x155641f88b30972 0x23022bfc5950101 0x239a2c4c8c70b8e) (w 0x18ec459458d8fea 0x1f222e4c8d30b4b 0x25440e48b9d002e 0xb3c3f589df1572))) (q (q (w 0x26412945d584da 0x1dc4d140998f12 0x114e2b2843308a6 0x179e0b98a530a95) (w 0xe4a288c05b0a21 0x20c2094c1710252 0x26a2301c8190192 0x224c46188c10be6)) (q (w 0x12944fa460b8192 0x13044f584fa8c1b 0x1394473461b930a 0x2844954639915e) (w 0x246a050c16101ba 0x197233ac05b0402 0x19fe56a84ff045a 0x91c10bc63b042d)))) (q (q (q (w 0xb5435746838e2e 0x93c4988a8a8d0f 0x1c5c28b880f05d6 0x1d4c26b84ab0dfe) (w 0x44009800f093e 0x1ace20b80c91036 0xf8435987930aa1 0x14fc28184170b36)) (q (w 0x4c007803b006a 0x105a01ac6830022 0xf8640782eb0d0e 0x24c437583d51515) (w 0x1a0c00d880f137a 0xec17581d70a02 0x15440098011001e 0x13c434e401b87c2))) (q (q (w 0x59c1ae852901a2 0xf4c37d403b820e 0x4c008800f0036 0x85c01a8a63094a) (w 0x46579800f8e2e 0x197a009c4d714bd 0x1734500401b8696 0x59e31d8890806b)) (q (w 0x62c0bd4217913e 0x1e7c03081450282 0x109c137823b0442 0x88619d865f0cc2) (w 0x8ee02d814102f5 0x184557809b11f1 0x9bc00a823b0f7a 0xcec32f8661084e)))))) (q (q (q (q (q (w 0xbae27a808c8477 0x198411d82210192 0xb3c14942218676 0x224c51788588477) (w 0xa0c4d68b6687c3 0x4220bc27f0626 0x1b043b944f18702 0x154617f85bc8a03)) (q (w 0xdfc1c084c90021 0x227c06488928993 0x16441ef885e8d07 0x440e283288d0f) (w 0x23742c8868710be 0xf7c19480108b23 0x55e2c88157038a 0xca654382350021))) (q (q (w 0xca436483670ce1 0x158c229815706cf 0x265a0abca870b16 0x123428b817309b2) (w 0x21d442388cd11be 0x21622c8c8c3116e 0x163c41a46878b1e 0x2a1c11a84ba8d3b)) (q (w 0x55e2c581570d67 0x27ea1c4c5610711 0x136420e46bd87a2 0x47e4e28495023e) (w 0x10762fc85f70021 0x12560e285990711 0x239a088c11109a1 0x16c42c046c98ca2)))) (q (q (q (w 0x1dc03a80108b63 0x84c363407380e6 0x1de2f588dc80eb 0x84e22e845b00e5) (w 0x16c2367c75b0c31 0x16c62b0841b0206 0x15842ff855103ad 0x1bae31987d08aa3)) (q (w 0x1bee426863b107d 0x1bfe1b983710021 0x1c3626c8ac51401 0x2c5a387c209171d) (w 0x11be23787179302 0x197a398c6090021 0x117c3ae473d93d6 0x1064081474384f6))) (q (q (w 0x1d4e26b88c88207 0x12d43b782f11599 0x1cd439f86c50d1a 0x14fc4648a2d0a96) (w 0x227c12f81730926 0x1ec03e838285e3 0x2645cf882b12a2 0x2bfc2b185610baa)) (q (w 0xbc40c486350eba 0x118429f82cf04da 0x21ec110888d109a 0x17545d1409990ca) (w 0xb3c0c4822115fe 0x97c2c781da8313 0x11d4211847685e3 0xa3e3178339051e))))) (q (q (q (q (w 0x42145c3250515 0x19bc33889d702c6 0xf640da86268707 0x4413181c103ca) (w 0x7142cc8587135e 0x57c3ea819b0aca 0x7142cc89f105ba 0x11040b080108337)) (q (w 0x79613e8072836b 0x9a2131c5330021 0x9f61ce83a3048a 0x98a211c4450a05) (w 0xb3414942638a62 0x9cc03940bf817e 0x294432f427184e2 0xb7c25f44938cba))) (q (q (w 0x147c064887a8eab 0x423aec86d146a 0xd3439e45318a62 0x198427d865e8e7b) (w 0x152c0b4854889f7 0xd7418a831682d3 0x2a64298431586b6 0x108c33843178f26)) (q (w 0xc5e54483168a63 0x107c1cb85a71679 0xe5e321805f166e 0x17e421984010231) (w 0xf5c24985cf083a 0x28442ab849f0196 0x2864112862d0c4a 0x19041cb80610f8a)))) (q (q (q (w 0x197432f81430c5e 0x18d44e083f08197 0xf5c24985850536 0x8943168557093e) (w 0x190c320839700c2 0x32c32e865f0286 0x20d433c88548197 0x466429884f10a2)) (q (w 0xa7420e81950b05 0xc241bb830d15f6 0x2a0443d439784ea 0x21b43d8883e87e3) (w 0x28f41f881190c76 0x36c01b41198b92 0x36e1598118806f 0x1e6c00881630ce1))) (q (q (w 0xfc654485f50502 0x1e7c3c884d501b6 0xe5c51c804b0102 0x13c39581390c86) (w 0x36e06585d10bba 0x4428185fd0cdd 0x190c16c80da872f 0x114c079811881b7)) (q (w 0x193c31786310ac6 0x99c12282410486 0x1b942bf82b305aa 0x1cac09c84d50f16) (w 0x1e443cf80db0c42 0x283406585d10bba 0x914506826681e7 0x3cc3388643072a)))))))) (q (q (q (q (q (q (q (w 0x32c2ee80db0c42 0x3ce131867281b7 0x29c03942418eda 0x90e24f8640814f) (w 0x2bdc1208a8909e1 0x3b40e886a28483 0x1c35c898f03ee 0x33c06883bd0dfa)) (q (w 0x104426b86ed0dea 0x119c29e80b502e6 0x2d5c55a81a70812 0x213444f8865115e) (w 0x234c45e88db111a 0x1f0c3fc883110f6 0x7460d38012819f 0x33c544826707e1))) (q (q (w 0x4942ee85d10b7e 0x120c159831112e6 0x19042558aef0486 0x32c39586610692) (w 0x283406d8aa30c86 0x20fc33c8890819f 0x18ec43688811166 0x12ac0678665147a)) (q (w 0xd24320824315de 0x36c4b98aa30cc2 0x2a7a065c0cb0e56 0x32a067ca2f12d2) (w 0x278424940cb8b2a 0x11044e140db8cbe 0x24240b185030d2a 0x4962b0802b0bfe)))) (q (q (q (w 0x22521a4c3ed141d 0xe5644e888f09d2 0x21fc41c8adb10cd 0x1d4c45743f19106) (w 0x181430380108803 0x225452e883a8813 0x293c41a4411911e 0xb04427441f942e)) (q (w 0xadc429443390d2 0x20da219c4330576 0xea6219883b0752 0xa36319862f0519) (w 0x2132219c5010969 0x234c45788c90026 0x23d42a0877888a7 0x13a61be801088cf))) (q (q (w 0x128c50c822b0669 0xbac01c80090cc2 0x1aa447040098192 0x2600487f08457) (w 0x106c2f1822d0cc1 0x6aa175c65d0196 0x3240c441ab85c2 0x14bc46c41898012)) (q (w 0x2d440c481510a56 0x2417580c9011a 0x1cc22d8b0a82a3 0x1744f58b8a8313) (w 0x5440d5818880bb 0x23402e80c70146 0xbac06580090192 0x158c2b2807280bb))))) (q (q (q (q (w 0x23402e843a818f 0x12c06580090192 0xeac025405d8b36 0x28c2a3863505aa) (w 0x1984001891309a2 0x32404687af13d6 0x17422e80cb0012 0x2e844aa8afe8147)) (q (w 0x117432e8661045a 0x28c046843b067e 0x32c00480c900ba 0x28e31d888080bb) (w 0x1ca02eca7100b9 0x116c22e8145035a 0x55415c41458c66 0xb540a8c3a30736))) (q (q (w 0x1c0c3d78003044e 0x29c402e84f909de 0x13541d481188313 0x29c40648009011a) (w 0x169c0c4805d09de 0x6ae04c88d28233 0x2e7c2be80f709a5 0x31c57f85d5105e)) (q (w 0x324046826d0c6a 0x5140c484ef0196 0x17438181190696 0x23653880410012) (w 0x94c31a8577105d 0x234167826d0766 0x4641a5814514e2 0x236004805d0e06)))) (q (q (q (w 0x1e9414c82730855 0xd2c04681af05c2 0x1743818a710232 0x2a142ba40098012) (w 0x23606080fa80bb 0x11d41a983c50a1d 0x31e22a84f308e6 0x134108851d1535)) (q (w 0x1c4438986cd0d3e 0x26540f18776809b 0x3ee26c80f7864a 0xaba00ec01d0505) (w 0x19c42bc86090c6e 0x466481864306de 0x51633085090f79 0xcf432c879f0cb9))) (q (q (w 0x30459a4189828a 0x6be06488c2835b 0x78e2b087710aa1 0x14fc28b81af0ec5) (w 0x4f41138060835f 0x846213839d0736 0x94e00886010975 0x94a0f2c27b03c9)) (q (w 0xaec02942538602 0x22bc426886510f6 0x2a740394053911a 0x18e446942739542) (w 0x1f5c3ef807284f7 0xabe2c888988533 0x19cc3028373001d 0x280215cc7fb0cde)))))) (q (q (q (q (q (w 0x1be44e889100de 0xaba170ca71108d 0x145c45d42af94e2 0x11ba175c8c711a2) (w 0x21b4458883f016a 0x1e428185348603 0x135c5d3433580fa 0x20d4527883886a7)) (q (w 0x3721d5c8471076 0x5409040dd802a 0x5e00b8120802b 0x1ca049c09300e5) (w 0x26c039412184f2 0x9e622c80728137 0x1ca04ec09d00e5 0x47403940a5814a))) (q (q (w 0x2ee05d8072823b 0x1ca08bc11700e5 0x2f403941138226 0x2f613b812080e7) (w 0x22090c45704f1 0x51c05e42798f6e 0x3e62ff80f8828f 0x7f205fc26d017d)) (q (w 0xfe447441fd822e 0xa2e15b828a87f3 0x2e720f1c5ff03c5 0x163c25e441b84e2) (w 0x10ee09086348857 0xbda22bcb290a05 0x2d2a22cc0510d4e 0xda22dc5630aca)))) (q (q (q (w 0xb441cd40378392 0x54c1a1445d86de 0xdbc4bf845d046e 0x51c158415384ca) (w 0x128c3234237838a 0x5144ab867c84cb 0x324051888c828b 0x51c29b40a39106)) (q (w 0x11764e68abe8687 0x24c406ec15f01b9 0x158c039446f8552 0xece13683b30c6a) (w 0x11ba239c2cf0f05 0x11be167826d0392 0x1b92139c56104e5 0xb5432444758936))) (q (q (w 0xfc405a87808977 0xb3c16c8867104e 0x29c441c84af0566 0x2214321861f10fe) (w 0x28e0c080a30b36 0x86e1c4821b05fd 0x5a1f8c7d50551 0x5225ec09f02b2)) (q (w 0x23a25ec4bd02b2 0x113c31144d18bea 0x4b41ff44ef8b2e 0xdac1b6801087ff) (w 0xdb62e388b486d7 0x91a27cc63b0b19 0x251c3118381086e 0x16543b585f50502))))) (q (q (q (q (w 0x16fc06584f9048f 0x13e445d436d86da 0xdb42df82470196 0x13e6251864086db) (w 0x189a1b6c36d0fdd 0x9140e081c307b2 0xb740af8011083a 0x26bc0a3859713e2)) (q (w 0xdb41ff41c1838a 0x7142c341c38c9a 0x98c337436d8b32 0x19521ffc9d707b3) (w 0xb34570441d946e 0x13a627486728a1f 0x2e14008840b12b5 0x48433d8209036e))) (q (q (w 0x158413a89b7005a 0x1de40c18856805b 0x28fc2e680510c76 0x1aa4051866501ea) (w 0x144c12682628307 0x14ae50f80f2836f 0xe741d0834104d1 0x254c008417982f2)) (q (w 0x14ac1bf838104c6 0x2740d889da8683 0x27631a87890dd6 0x28a0d8cb1b0651) (w 0xca6188831f060e 0x12f21c0c46710c9 0xe044704135826a 0xe0643d88e7113e)))) (q (q (q (w 0x8ea274c26309d1 0x18fc01c423b84da 0x14be2728a5e8a57 0x1605c80051749) (w 0x2e628b851f0d05 0x8aa29aca950aa5 0x240c079453f8192 0x151e2cf895e81e7)) (q (w 0xfca2a8c5f10b6d 0xecc57f43f3924e 0x128c07f808c8767 0x6bc45b408d85c6) (w 0x224c26c889c81ff 0x13c1138150835f 0x135c44441518f3e 0x166c1b345539152))) (q (q (w 0x6ec47085578bd2 0x158c03984e28aeb 0x11bc21d86310aca 0x239a2bbc2cf04da) (w 0xf1a2bec0c90012 0x2b340dc831106b2 0x1a3413a82f10ede 0xf543a580a30dbe)) (q (w 0xb3c53d8abf034e 0x97c18188db0f06 0x29c442682c10aea 0x12c44f85a710ca) (w 0x2621e3c1bb0b36 0xf1c45784010546 0x12c538889f109a 0xc0c4738a2d0b4e))))))) (q (q (q (q (q (q (w 0x6ec2be85750b36 0xf1e26486c68133 0x166c2f483670131 0x2042558b388133) (w 0x28b4512861f0c82 0xe140dd859b0aae 0x12ac4e345578132 0x32430f86410102)) (q (w 0x19340dd859b0aae 0x6ca2abc3850132 0x6ce03e80790a06 0x17a443289a910a5) (w 0x228c54988408b0b 0x187c538886f1016 0x224c04789390146 0x133c1ee45879192))) (q (q (w 0x1a242a5844701c2 0x1a3c34283b908ca 0x20ec322806f0e42 0x2e444787790efa) (w 0x161c0d7873b14e2 0x1be32680c91352 0x184404a812709d9 0x161c5168689096a)) (q (w 0x6be41887f90bd2 0xdac24080bd0199 0xf7419883c9079e 0x33616a8549088e) (w 0xaa415580370021 0xf3c1b580bd0396 0xde16a83dd0662 0x14c136846f16e9)))) (q (q (q (w 0x153c095817501be 0x1a643658037088e 0x6bc01c80cd0a42 0x1a141dc84650152) (w 0x1d14390868f0d82 0x1de43b9877d1362 0x9ec36488af0e32 0x1bc3fc8831113e)) (q (w 0x17a42f785ed0c3e 0x26a444b40378c9a 0x16142f4803711b6 0x6ec2ba80990aae) (w 0x26a444a40378b36 0x155c3f780370606 0x27c201bc0990bd2 0x14e26482d9028e))) (q (q (w 0x22f201bc5a7006d 0x166c2f4803706ce 0x1be0c080378376 0x236c4708a290af9) (w 0x239a04cc18111a6 0x33646988e11452 0x9fc49c82f30355 0x297442640df8b4e)) (q (w 0x1d2444f893f060a 0x37c43d8abf0e36 0x1bc46985a710ca 0x234c20088db11c2) (w 0x166c04c80cd08c2 0x21ea04cc8db0302 0x227c24f89890e36 0x12c2d388e110ca))))) (q (q (q (q (w 0x5fa066c8db00de 0xe6c1d18155085e 0x33206fc2df068a 0x264066c8af0b36) (w 0x5561678aaa8133 0x5d64708747113d 0x33426b8a2d0969 0x5943b986c111a6)) (q (w 0x1fe41f5883103ee 0x2446489e507de 0x1d44470892103e6 0x1bc46d80990ef6) (w 0x6043e182210146 0x5fe2528966819b 0x120c255814b1099 0x22bc13d81310d6e))) (q (q (w 0x239c41887c30ff2 0x1341e041ab91a6 0x11240d584610922 0x2d4c30981d503a6) (w 0x28c0fa817f11a6 0x67c0d2840d037a 0x26e43fb82df0332 0x163c06688e702ea)) (q (w 0x21942e0892113ca 0x236c470806f067e 0x1d1441887c30ff2 0x1d4439287790d6a) (w 0x1a143b986c10ef6 0x2afa026c0990efa 0x2643bc80cd8e8a 0x13443d88db11c2)))) (q (q (q (w 0x1342d38864809b 0xddc1ba8010809b 0x17345904099860e 0x5d6463889310b2) (w 0x16dc2dd843f080d 0x824374870e82ff 0xa5a0d2c26f0532 0x9bc2b4828f00e6)) (q (w 0x56e0ad80148357 0xb3c136846f0139 0x5cc16080ea813b 0x28c18f84ea81d7) (w 0x1342b0809c835f 0xbcc167857f0f06 0x163c4c788ae813b 0x21ec473861f0b9a))) (q (q (w 0x6ee4708865013a 0x6ec3dc827908a5 0xaec0d38181009a 0x219404e887b109a) (w 0x239c29788ae8377 0xaec0dd80cb00ae 0x69c0c088d3109a 0xc14432809d10f6)) (q (w 0x6ec04e83808377 0x28b42008b38837b 0x1c2452a428f91a6 0xe405183130a7a) (w 0x21ec469884d051e 0x219453888e1113e 0xa3e0dd8181013a 0x82401686590131)))))) (q (q (q (q (q (w 0xc4c0488a2e8607 0x213422183030146 0x18cc0908a710392 0x27443d88d310ca) (w 0x604470889f0b36 0x6f402685610376 0xa6c49941bd851e 0x1e0c0de863504ae)) (q (w 0x166c0268561051e 0x6f60f28634809b 0x239c30f827b01ed 0x6ec44f804d0196) (w 0x219404e887b0302 0x642b4817e809b 0x72c06c82aa813b 0x44420280a681b3))) (q (q (w 0x4461098143027e 0x152209fc51d06a5 0x1320bfc4490a32 0x2b2c23b41bb8b4e) (w 0x3243f242138786 0x9ee31d881484af 0x2072005c49f0015 0x20c4301834112ea)) (q (w 0x8aa13dc94504f6 0x251447986650b9a 0x70c2b08550851f 0x16fc17b81ef051e) (w 0x1b0c4a288f306be 0x1e343e38b66851f 0xc7c142892f04fe 0x2d4538883a8537)))) (q (q (q (w 0x129432482b3050a 0x223c5a288990b2a 0x193413f82ef072a 0xa3c4b28945063e) (w 0xb9c174829a8607 0x2aa442f42e78566 0xcc62ca859d05c2 0x2594173831f0c86)) (q (w 0xb9e1818945168a 0x20f414d82bb10a9 0x1654325860d0537 0x25944a28b451152) (w 0x16da173c2e70606 0x17c42ca821b8436 0x2d141f188a90ac2 0x193417780510b7e))) (q (q (w 0xc0e1738945063e 0xf8c2df85f10435 0xc7c32682ef00a2 0x2d1419882e70437) (w 0xc7c4b28303128a 0x193446a89a485df 0xbbc2b083e28607 0x2d14181831f0c9a)) (q (w 0x230a173c94505ce 0x2d1446680e50a7e 0xbda177c945063e 0x434034836103f6) (w 0x1afc11c8a9d0126 0x68434d86810dce 0x39413d86c30046 0xcac2d48413065a))))) (q (q (q (q (w 0x135459282e708aa 0x1442df831f0caa 0x2a45324069928a 0x259422a80690512) (w 0xc7c32a84d505ce 0x1a64a280510386 0x1415d8a0d10b1 0x259418f82830512)) (q (w 0x2162002c4610d86 0x1aac00281a70016 0x224c34d86810dce 0x9ec19580690f56) (w 0x39417782e7051e 0xc7c32a8413065a 0x251402881c30b52 0x69c005885a800b))) (q (q (w 0xaec52488428017 0x1a4506885a80d3 0x1444a800b0506 0xa3c4b2831f05de) (w 0x11d4173400585ce 0x2d1444c400b800a 0x2e005828f128a 0x14005802105cd)) (q (w 0x1f403c813a800b 0xe7c1348b090017 0x23344ba88c280d3 0x136506804c8127) (w 0x25140268b4511c1 0x1360648005800a 0x7bc2dc843d072d 0x19c41ac816305ee)))) (q (q (q (w 0x3961a086db0be6 0x16fc07285cd0125 0x70c02683410d86 0x16002894500a2) (w 0xc7c32a812d1455 0x1360648005128a 0xf62049c12d1189 0x6c2086c67106e2)) (q (w 0x70c026813b8be6 0x2e6a026c94500a2 0x7ee079810d0c12 0x1402885cd11b9) (w 0x1360968945009a 0x1360268005151d 0x20a2028c3c308ed 0x20a211cc12d0b36))) (q (q (w 0x6e41c44269825a 0xb9e0658268851f 0x12655e804903bd 0x206440281d10ff9) (w 0xacc1748811103a 0x1ee402c82791272 0x1c0c08140598c86 0x19d433185810b6a)) (q (w 0x202418885bf0bd2 0x28bc5d4861d157a 0x1b644b2870b0eb2 0x201426386d7129a) (w 0x15840e680870112 0x203417388250b1e 0x8e4096882900b2 0x8f40cc89b28207))))))))) (q (q (q (q (q (q (q (q (w 0x16fc30e87590db2 0x73604380890cbe 0x1c2c36c87250091 0x158404380830e12) (w 0xc440e640498472 0x163c08180491752 0x16440682e7104a 0x1bbc11c812d1052)) (q (w 0x16611c812d1052 0xe22081c9ef0eb1 0x28143fe41cd8472 0xaf415d880d1052) (w 0x21c04181d9056a 0x4542d841d1834e 0xc3448e85b70f3a 0x74436b827b1012))) (q (q (w 0x20b42b081cd0372 0x8e42f8880500b2 0x202402686d6822b 0xec40dc81e503a2) (w 0x20b42e78389123a 0xe2a0e6c23900b2 0xd64199880d056a 0x1c2c40485e10dd2)) (q (w 0x21436b894d04f6 0x7420ecc311010e 0x73408a81d9051e 0x16441682390ac2) (w 0x204208ac5f1100a 0x194c58c85bf005a 0x4b4414852b1032 0x74436b89450ac2)))) (q (q (q (w 0x20b418883890372 0xe2417f823900b2 0x64a0e6c21f0472 0x8e42b081cd079a) (w 0x2ea208ac115100a 0x64e4a6870b056a 0xb544a581330979 0xb1c09688290a56)) (q (w 0x202413a856106ca 0x6e40e886d704f6 0x16441682390712 0x203419281928267) (w 0xe240dc81d10266 0x201402c882d0472 0x17340814115822a 0x201408a88250b1e))) (q (q (w 0x163c30e8059105a 0x22408a88250b9a 0x40e02c882d010e 0x8ec3f38b9f01c5) (w 0x20244fe826d0532 0xe44188831906b2 0x20b42b080491752 0x2094406823900b2)) (q (w 0x1ff2024c1030afe 0xacc16086470952 0x38c2c7804881c7 0x203411c857f104a) (w 0x163c41240498206 0x456081857f01c7 0x202440c826f0a55 0x1d5c4a28a77006a))))) (q (q (q (q (w 0x209408a85cd0c3a 0x224024881d0afe 0x40c4168561010e 0x126134880d00b2) (w 0x40c024893904d1 0xbcc41440498472 0x170430c4059825a 0x20b2081c0870112)) (q (w 0x203418883450166 0x3b415982c10522 0x1d643ab86b5128a 0x1243508083010a) (w 0x11c032804300c6 0x1ff4054804500ce 0x1bc081408380b2 0x10c03186a10c1e))) (q (q (w 0x114033804700ca 0x2142bf8824810b 0x20a402480830167 0x26d45d44083825a) (w 0x1d7c346880d0582 0x1242bf8825010a 0x1ff4041848312ce 0x166096882900b2)) (q (w 0x2ea438587250165 0xacc16f8311101a 0x20a402c8295052e 0x2ea202cc049025a) (w 0x20e19282b5163a 0x1214272896d0e59 0x33606687588167 0x80c412806f0c32)))) (q (q (q (w 0x20c40680870112 0x10c03186a10b8e 0x114033804700ca 0x164041c049100a) (w 0x1a84066808481db 0x11c032804300c6 0x164402804500ce 0x20b406588250092)) (q (w 0x33430b405981da 0x1a8404380890b16 0x19402180630092 0x2160228067008e) (w 0x209455d8977157d 0x16602c8268819b 0x1bc2e0844d0c2d 0x1bbc2c58595104a))) (q (q (w 0x1640cc80870112 0x10c03180490d42 0x114033804700ca 0x1bc2e0861681db) (w 0x26e441680cb104a 0x1b5c36c89630eb2 0x1a840438089047a 0x11c032804300c6)) (q (w 0x2042043c04500ce 0x171c30f88150166 0x2bbc065881d105a 0x3b4043858f104a) (w 0x10c02c81990d42 0x11c031806500ce 0x1661348049008a 0xaf4043c26d1009)))))) (q (q (q (q (q (w 0x1bc2e080848113 0x1a84321878b104a 0x19402180630092 0xacc0228067008e) (w 0x21c02c80891052 0x9b402c408580b2 0x32c041882c80b3 0x21e071808380b2)) (q (w 0x1a8404380830199 0x19402180630092 0x2140228067008e 0x10e1348059100a) (w 0x26fa022c26d00e1 0xafc05e404784ea 0x1660a382608093 0x13a2031c11300c1))) (q (q (w 0x1961ff89d70bf6 0x200409685a71051 0x9d429b40438086 0x15842ff86b280cf) (w 0x230c06588c480e3 0x43c1fd80608107 0x2161048201022e 0xa4a043c75d10e1)) (q (w 0xb2c4a087d508b6 0x22613681c50d8e 0x2ce45084d71165 0x165c3df8245128d) (w 0x33609687f2817b 0x145c0dd83410fd1 0x18ec3fc40e38a4e 0x38c12b87f881db)))) (q (q (q (w 0x1f82081c4810c76 0x1234075410f8c76 0x1f3c3e581810fd2 0xbc0188a5709f2) (w 0x44e358859b0fc2 0xc40738a710f95 0x39e08987dd0d62 0x1f2c075833f0f9d)) (q (w 0x121407387d305e6 0x1f8401780310fd2 0x2b9c08987dd0d62 0x3b43f0402f8b36) (w 0x2b6c18287ca81cf 0x1f943e9861f0fba 0x1fa407380c91272 0xbc3ec871d0b36))) (q (q (w 0x39c25284ba81cf 0xbe2cd802f0fb2 0x120424684f90f95 0x1fe406487e501c6) (w 0x1f840188033021e 0x1fa4017847d0b36 0x121408140e38302 0x6043f480e30fba)) (q (w 0xcc3f0802f08fa 0x142017c0cd0062 0xc613886330182 0x6c1d1822704f9) (w 0x94a019c34504fa 0x186a028c59f0ac2 0x57421140cd8192 0xab406e82a881c7))))) (q (q (q (q (w 0x39e0e1865081bb 0x2e644a80b91121 0x3ae01780431321 0x1a5a076c0431355) (w 0xbc34f41038086 0x10c478410f8086 0xbc47f4113805e 0x45e0178a26822b)) (q (w 0x4ce01780430775 0xa20c9c02f03d9 0x9a014c02f0086 0x1dd2013c02f0086) (w 0x25ba0e6c02f0086 0x10c04b41d18086 0xbc0984097805e 0x10c0b241318086))) (q (q (w 0xbc0354165805e 0xbc5cb406b8086 0x10c12e41d98086 0x10c34841df805e) (w 0x10c017800683db 0x5a60178168800f 0xd2211cc02f0629 0x3b2017c043005e)) (q (w 0x4540764043821e 0x145c06488c481db 0x45646788b90e02 0xff45ae811100c1) (w 0x44608d830915ae 0x18d203bc07711ad 0x58c18781fd032a 0x46c03d845505f6)))) (q (q (q (w 0x44454b407b83ca 0x11540b1816116b6 0x2b5a03dc07b03ca 0x1ec4bd81e506ee) (w 0x8b457c407b8236 0x2a5c27982011676 0x115441084050ace 0xed44db411180f6)) (q (w 0x46c03d845509a6 0x1ec00c81110cb6 0x1de03780768033 0x77a03dc4a108f5) (w 0xdfc278411182d6 0x77e2b183b68237 0x28c1af8a9f0755 0x8b6367854c83cb))) (q (q (w 0x143a11ec6010b79 0x89c3cf424584da 0x144206fc0df130a 0x290406f425380be) (w 0x37613b80dc81bf 0x7ce0fa81f3005d 0x5be54d8aa502dd 0x78e21e844103c5)) (q (w 0x242401583691736 0x254c5cd867284af 0x97421189a884bb 0x178c1138a6b03f6) (w 0x95c330865f084e 0xb4403441fb84ba 0x140a034c36f0422 0xf8203ec07d00f2))))))) (q (q (q (q (q (q (w 0x224c18988590122 0x84631d81ba8123 0x4f427d42579162 0xb7c1a280330cfa) (w 0x82456440338196 0xb421d85d90392 0xb613a82210ac2 0x2c7a12ec57f10dd)) (q (w 0x22fa130c5cd04be 0x20c29d88a30f62 0xacc02b83410c7a 0x21644d088410f16) (w 0x169c34388c304ae 0x169c34388c304ba 0x24bc26880a28107 0x20c5c4874b01aa))) (q (q (w 0x69c06588c704ae 0x216450288410576 0x182c2bf886f0b4e 0x97612b860f070a) (w 0x1bb42df893b01c9 0x39615a878d018a 0xe0c21b8595030d 0x1b6c07280a313ae)) (q (w 0x231c12b80830be6 0x21bc12e88930196 0x3962d388590afe 0x224c07285890189) (w 0x231c2bf886f04ba 0x20c2d388590196 0xc2c3198b92818b 0xca424f8a4109aa)))) (q (q (q (w 0x39c0f783690622 0x248408f8a090e76 0x1d04485874d0ef6 0x216413f8abf02ea) (w 0x193404188bf0b4e 0x230c2e682570682 0x396062806f1182 0x1e1450180e3011d)) (q (w 0x18f44e440e38682 0x47e072886f12ce 0x21040e981d50295 0x1a1425589b916a6) (w 0x1df43a286b50e4a 0x1cec09887790ef6 0x120c08f88a30a76 0x169c42c87ab12ce))) (q (q (w 0xd043268083117e 0x230446185cd04ae 0x39443780c500de 0x1d5c1378154823f) (w 0x224c16287470146 0x1bc072886f023e 0x20c2d388591182 0x39606288c30b9a)) (q (w 0x27f404d820102f5 0x2ac41ac8309060e 0xc44137868d0fbe 0x1d1c4f980a30ebe) (w 0x27f204dc25f058a 0x30c03981a502b6 0x66414882970356 0x9bc3ef83110ade))))) (q (q (q (q (w 0x30e172865280e7 0x135433b80a112a1 0x1dec558865106b2 0x1cc3a5890b0d1a) (w 0x272406183190146 0x18f4420809b0bd2 0x17341a08083117e 0x21bc12f825701ca)) (q (w 0x216406288c308ce 0x63449640738b4e 0xa543c4847b039e 0x99401883db15c6) (w 0x23406082e30946 0x394326834100e6 0x230c233886f04ae 0x169c42c8893018a))) (q (q (w 0x119c179886e8063 0x230c2d388591126 0x8fc0c94073818a 0x5b455883270206) (w 0x236160868b0186 0x112c04680731081 0x1a1434687470e3e 0x1dec3be877f0e4a)) (q (w 0xc4451853b0e76 0x193404188bf0f56 0x97c2e682570682 0x230c2d388591126) (w 0x78c22b4031818a 0xb7c071802b06e6 0x17fc04740738572 0xaec3e080a3011b)))) (q (q (q (w 0x2904420807310de 0x31446185a710b2 0x1ce07282570062 0x39412b808d0061) (w 0x2a4c1828840811b 0xc4458808d0146 0x1934039853b1146 0x21ba039c2570682)) (q (w 0xc601880730eaa 0x130406f80330199 0x46442040338682 0x69c14187b30566) (w 0x230455f874b01aa 0x231c019886f10b2 0x230c2d382570062 0x27ac27d4073818a))) (q (q (w 0x228c03983110cbe 0xc446380c50682 0xb540a8407384ae 0xa0c188865f0cc2) (w 0x1cc52088410576 0x230455f874b01aa 0x21bc0d383411186 0x31401888c70066)) (q (w 0xce2d3885904ae 0x13ec2ec813d00d1 0x1ee406283410cbe 0xcc01888c70f5a) (w 0x244c07c406984ae 0x1a4027800300e7 0xc446380330f5a 0x1cc249403384ae)))))) (q (q (q (q (q (w 0x95c1a08031118e 0x1c243ac8914809f 0x69c15a80698aba 0x16fc2eb87c510de) (w 0x231c0418311009e 0x224c12f82570062 0x230c2d388590066 0x25e4051404f818a)) (q (w 0x69c15a80690626 0x216412f865f0b7e 0x20c06288c30b4e 0x13ec09c80331126) (w 0x95c02786610682 0x21ba034c031118e 0x13ec0a080690476 0xc4463804f0cc2))) (q (q (w 0x2102027c2570682 0x21bc05180911492 0x231c02781450312 0x95c1a088bf0062) (w 0x31446185a70066 0x21bc5248576809f 0xcc449806f0e36 0x31446185a710b2)) (q (w 0x2102034c04f1182 0x13ec188876f05e6 0x1d7c39e868d00d2 0x170438d861510de) (w 0x97c02788c100de 0xc446380331126 0x22fc04180c51186 0x169c42c82570682)))) (q (q (q (w 0x61a019c0930063 0x13e2cb85f5017a 0x1a60f4822303d5 0x13d450c812303fd) (w 0x1bfa039c5070f3e 0x20e339866f0bf6 0x26da046c5131459 0x32401840918ac2)) (q (w 0x24e28f85170376 0x233204dc5cd01fd 0x22d204dc09b0b9a 0x232050c8cb0126) (w 0x16940dd408d8a2a 0x152061c08d0192 0xb64436885704be 0x24c54181730102))) (q (q (w 0xacc3b185eb0186 0x6ec01c86410c86 0x28202ac08d0192 0xe422a80550122) (w 0x26c2cd80b9011a 0x169448481ba80ab 0x27b442b408d8a2a 0xacc49a8261107e)) (q (w 0x6ec1af83190c86 0x26c2cd80b90192 0x24c07f80550146 0x28b202ac0a1011a) (w 0x145405080551212 0x19cc4a9811a80ab 0x204537408d8a2a 0x1bc2cd85a70c76))))) (q (q (q (q (w 0x1d8c0dd80550b52 0x216c049885680ab 0x15604680548137 0x152046c2811459) (w 0x1c8409940c3941a 0x2bc2a281f503ee 0x1de4383821d0256 0xad40d7841d11d6)) (q (w 0x2c542928523000a 0x1e9c459886d169a 0x2d3c1af863b147a 0x32401c81bb0146) (w 0x1454046809b0172 0x166c04080c300aa 0x3da046c59b0486 0x18ec1c788b30a86))) (q (q (w 0x1c1c24a809b056a 0xd7c0408087000a 0x2e428a86db0376 0x23405080550b36) (w 0x28c1218038800b 0x28436d8a2d000a 0x14542cd8055011a 0x25e409a8950800b)) (q (w 0x8ec051805586f2 0x8ea046c3110632 0x4dc25e405580aa 0x2e607f88cc815f) (w 0x12061c20b07d1 0x1e0c51e40c58eaa 0x22cc16a85250262 0x284002863b0f4e)))) (q (q (q (w 0x169c04d858f00de 0x2dca066c0b90cca 0x6f4202823d04a2 0x282c22a82010ac2) (w 0x199451685150072 0x193452b818281ab 0x9b400280d50406 0x28b422a85610c6a)) (q (w 0xa3413940d58cca 0x31432680c30306 0xae40dd8a2d0072 0x20fa061c0050a2a) (w 0x26c14d863b1306 0x1de43788a050b46 0x15fc2ca80870436 0xe42b080a30186))) (q (q (w 0x1415c8a2d0376 0xae40dd80d50a2a 0x1e0a061c0050a2a 0x35600280c585aa) (w 0x20a066c0c30199 0x20e0dd80050a2a 0x7dc20683a7000d 0x15cc1448525012a)) (q (w 0x1e3c22c85ab14fe 0x1d4449d87a71166 0x28f40d387450de2 0x26c31d86690cce) (w 0x169c3bc877b0ee6 0x21c18f83e30386 0x12bc01c857f0146 0x19340418665145a)))))))) (q (q (q (q (q (q (w 0x1e06a80c30142 0x21c0ee814d00d5 0xfb43b9893b070a 0x7d401885ab0962) (w 0x16cc3bd87510b5a 0x1bc06480d51016 0x30c05080b90b86 0x3340dd8a030146)) (q (w 0x20e0028515000e 0x111c0cc842915d1 0x267c2b783b90152 0x120c2c58463162e) (w 0x20c16f89671272 0x1c843a885ab07ce 0x16cc3bc877b0e8a 0xc4405850b1466))) (q (q (w 0x177c06681bb0192 0x1bc06a80050c9a 0x28400380b90b86 0xdf420140058186) (w 0x2b1c1ce400780f2 0x26e1bc87a88107 0x21e4151804b1139 0x22ec538884b0102)) (q (w 0x187c29d88ad05d6 0x166c1a088d10192 0x28609089068097 0x60a025c04b01e9) (w 0x2e601c85a70116 0x11c4a584450ffd 0x11e04782d50a26 0x23e4598afd0421)))) (q (q (q (w 0x1e2c0fc829d0ce1 0x14c02740c38bea 0x234c37280c307ae 0x23e2d0808f0b4a) (w 0x3240dd84610171 0x2252061c08f0c9a 0x21c442d84670976 0x23c466898900a6)) (q (w 0x21c2066c8b30422 0x12ac42180810642 0x30c40580cd120a 0x23c46685cd08c2) (w 0x173418040818b36 0xc1405c863b116e 0x22c16a86470906 0x30e32684610376))) (q (q (w 0x1df4342863b0aa9 0xfe405c82af0f9a 0x22c32680c31472 0x20427281bb000a) (w 0x15fc05cc59b08c2 0x21b407b88568187 0x80c066c63b042e 0x30c04084e50376)) (q (w 0x226205cc0b90b4e 0xf72061c2e10d16 0x3561e4859b00a6 0x1a7441a80270add) (w 0x37e2e6859b00a6 0x37c07080d50901 0xee404a868f0e8a 0x12cc23183a7081a))))) (q (q (q (q (w 0x1dcc36084b5024e 0xc43bc872108ca 0x111c2a580b90192 0x191400285550a92) (w 0x13943be868508c2 0x283402740958102 0x111c05c80950186 0x143be86850a92)) (q (w 0x20427284610c8a 0x30e16a84be812b 0x16fc1234095812a 0xd415740d58ca2) (w 0x35406480310c9a 0x139405c80c3012a 0x17fc10240df8102 0x26cc02a843513b2))) (q (q (w 0x16fc06a80df0996 0x25458c86510622 0xc404084e50186 0x15653880b90192) (w 0x2062168431133d 0x25617085411069 0x2b6414581a710ad 0x1de439086f1012a)) (q (w 0x119c4484095932a 0x2e631d886d10ae 0x35602a83410376 0x35443a80951131) (w 0xe401884df14e2 0x1542308aef0116 0xc602a84a507a6 0x15401884a5070d)))) (q (q (q (w 0xf4c0c181ba8063 0xd04252808b0062 0x154577864d00aa 0x158c05d84e28063) (w 0xcbc04e40558aca 0x78204ac20913fa 0x46a00fc01f0046 0x17d44a3836d0882)) (q (w 0xbf432f40238502 0x1744487843d0b72 0xdf41bd80110bf6 0x2ee314890e813b) (w 0x1c3206ac5310f25 0x45c2a640df87ce 0x38e15387d481c3 0x382072c0c90065))) (q (q (w 0x2bc18340e1825e 0x240c54c873081eb 0x2b403140f7821a 0x804042801107ee) (w 0x2bc1874063840e 0x26613a8099010b 0x4840df859f0b05 0x70c53440ad8c5e)) (q (w 0x3fe4f5834e815f 0x352086c451009d 0x4661b786af02c2 0x52003c15d000d) (w 0x14240394015826e 0x47e095828480e7 0x2762f9809d0ce1 0x2fc4bc84bd0555)))))) (q (q (q (q (q (w 0x2fe13782cd06f2 0x962078c56901e1 0xfac07641238bde 0x6ec47240ed87de) (w 0x4ae051888a824f 0x216a016c0670059 0x225443888cb0e36 0x18ec12d4067919a)) (q (w 0x21b4059824e825f 0x1bec45988910263 0x11845388a2d0c76 0x71c11081810066) (w 0x2284099c0310096 0x71403681bb0c76 0x228209ac2d90072 0x1bec45988910262))) (q (q (w 0x6ec5168a710c76 0x71c110803300e2 0x4c62cd80390302 0x6ea09ec0390e85) (w 0x1c21141338266 0x4cc1bc86710a26 0x60401c8275027a 0x88409a8b6f0262)) (q (w 0x32c0c08037038e 0xde44a341318262 0x29c418880e88267 0x1a3425a810112f2) (w 0x4d43b9877f0d82 0x4cc023853b0066 0xd0400280310072 0x21aa074c1310096)))) (q (q (q (w 0xc44ca8655011a 0xc4023888f01d2 0x4c402583410a76 0x12c0188a3d0072) (w 0x13f44f140398262 0xc4419b819900ba 0x162c28781ad0182 0x9d405c89890aee)) (q (w 0x173401c80210936 0xe424d83d30376 0x8423a822a8043 0x11cc01c40218072) (w 0x21b407d885680bb 0x295c31d88b31122 0x6ec010805d0072 0x8601c80c50066))) (q (q (w 0x1bc0dd81c7025d 0x88452b80cb005a 0x86010804b0072 0x108c296895b0cb5) (w 0x19c428981890c12 0xb61bc83410072 0x1c1c3a8892110b9 0x19c52382c30ef6)) (q (w 0x11ac0f783110386 0xabc15982db0132 0x28c40368ab9139e 0xde413a895b0392) (w 0xdc019804b008e 0xde01081330682 0x1760c780850321 0x19e010802d006d))))) (q (q (q (w 0x144c33881fd0845 0xb6c29a8479075e 0x11c1a089510556 0x10ec090802d06f2) (w 0x216010803904ea 0x2b5c20189e70015 0xebc077400b861e 0x484005809f00fe)) (q (w 0x9d4033843b010a 0x841bc83410072 0xe413a80a10017 0x25445cc809480cf) (w 0x82420481370816 0x19c04d89fd16ba 0x11c13a802d0016 0x24b2005c02106f2))) (q (w 0xb64fe85690412 0xda033c14306ad 0xe413a8073005a 0x2c01083790682) (w 0x924483820c805b 0x25e409c84bd0562 0xde1bc8275096e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5608350678745258303493),(1,139101912703165),(2,136904231067743),(3,77077655081064639145197727),(4,139104932937947),(5,1121517268125573288),(6,12953542825),(7,136903023509662),(8,13825851550),(9,29319808815912930834153497),(10,981888633555632283),(11,981891931754954907),(12,120410818961567),(13,139104060088493),(14,4612100382582213353508),(15,10920940896786848227333),(16,139654688620731),(17,17114734761),(18,7220805245384093762741566316027932),(19,2804202359321729925138),(20,3136257270044453732370),(21,17114685630),(22,1121516166533415075),(23,264946674236686412472698241028),(24,16711131221),(25,1785946),(26,1711436585461620827),(27,631416221230803923886211956898),(28,16711844027),(29,27506272422468054115672089),(30,17716936713),(32,11275534473),(33,23576857594774246886965252),(34,140200686035110),(35,140204444229819),(36,71939757133103671826301090),(37,16913473660),(38,229256563482677),(39,1148550410090840232),(40,15771967646),(41,140204444549289),(42,8375650571313321672857),(43,16712081621),(44,1044959370713309350),(46,65893467774016297712771223),(48,13691617436),(49,8670884048183659610267),(50,140203907621051),(51,9298154414233064210604),(52,8560118007651766681736),(53,4648930822534342230046),(54,140200283406502),(55,136905305702511),(56,17114685672),(58,113262651154601),(59,1080992561953177711),(61,990909029164458132),(62,15034212527),(64,37783101313563760603553867),(65,594269556538370445468782362784),(67,123157382684724),(68,127555966771369),(69,2039989),(71,136905372729440),(72,15772303547),(73,136895707996247),(75,71952436469305585431718447393812955140),(77,1148548762635296931),(78,1148557009375551675),(79,106663500800151),(81,16711630906),(82,116011497177243),(83,63475763668198435427893396),(86,130856179622057),(87,1711496509650378811),(88,11363460092572981239833),(89,1008922871005405270),(91,12544200349672429494301),(93,1148550411970011312),(94,140203907481775),(95,9408821365677281943705),(97,2040001),(99,1053962723825197228),(100,2089179),(101,16980582641),(102,76773873905993557488935004),(103,38386973733881190879141913),(105,1252017190694215698),(106,1148541063235354782),(107,106663500783767),(108,927845989192450201),(109,626468994766882928522029383860),(110,101166211162264),(111,7489941103259637497947),(112,3925084978690034150387713733381479297221566468),(113,8560307168732727623831),(114,2089050),(115,208922913775708),(117,856686849419560108615469981700),(118,264946674236677399775751061508),(120,1071986469458370723),(121,140202833617086),(122,65893467774016297914032279),(123,17114603713),(124,140203572158666),(125,4612122917623384416297),(126,139104396075228),(127,594282856345735720271038808236),(129,1769956437951479812),(133,3383679),(134,1148550411231690920),(135,213860246470686),(136,2292152469157117802024758612819972),(137,215509513912350),(138,136354475212895),(139,279803768318201326599764410372),(140,9408848406516902330534),(141,17114448063),(142,986394983572717723),(143,11363464596172608643101),(144,14295916706),(145,111225344855154133039587375),(146,140203504959674),(147,17046683768),(148,96717644530285398955630619),(149,12483231802),(150,121),(157,140203907703009),(159,106389051204313617334280223),(162,139103993241781),(163,1466537),(167,124825059142337090847719446),(169,77077913339988569442558104),(171,140203840618601),(178,225328059175747842285173432324),(179,12885942336),(180,479136349937748310583274581436438405128196),(182,96718677547953526690521113),(183,29319919523416563444326425),(188,4868335436231760710786761140535455),(190,9408816864274932793496),(191,106389641527147773230252111),(192,2040033),(196,139103993241787),(203,68311909709049317496742046),(205,1085468677347098793),(214,117110136406169),(216,17114710241),(217,140202766459055),(218,122608902586519),(219,17114603707),(221,17047691390),(224,132506990346409),(225,15704498285),(229,104465954128047),(230,8376907545761727824966402764660740),(231,11476992165),(232,973113960970617084836604772356),(235,140203504746662),(236,382843905034723349),(239,115462278512835),(242,435602806748423768812399518986308000686133),(243,1603340298196000845),(246,528167417006699319775116979159579077312516),(248,140203706269889),(249,264946674236744958718098243588),(253,77078356169958568857403512),(264,17047691351),(265,65289853518028511915507864),(267,17047224384),(268,15680214383551335211049),(278,2292184664665857762898553426280480),(281,11806208974138999431207),(282,17114710175),(283,12752068758),(284,279803768318286905440125542404),(288,17114734817),(290,117110606307481),(293,17114685665),(294,17114292399),(295,29319919527918514207105049),(297,1135030266232520877),(305,140202833862830),(307,864788446912544936),(309,1080969476504428716),(313,129207314825410),(320,17114734814),(323,140203504943294),(325,93091900179186579851739161),(336,815243352714961044),(337,240188780772717486579781115929),(354,309519166034519324153791078441),(366,101167016517782),(376,89464679908407982143356964),(379,11585118262331840045098),(395,140203907621057),(410,140203504959663),(412,112162871140533),(416,2089185),(417,16712032425),(424,1135012671898730676),(426,1135019818925662394),(433,139104395632813),(454,19647332235249631598346276),(460,136350650007592),(466,136355549347945),(468,864790095777169465),(473,1121513419297956008),(480,178126521458757),(483,140203303280809),(485,846849517793882950767334670358),(490,4169446081556575068201),(495,17114456233),(498,1044953874698895496),(504,1044959370713383078),(505,11990861072357764194370),(506,16644964464),(508,15034122329),(513,70729171052474814881349786),(517,842270998262964375),(520,841866934382241268115551289397),(522,3948071659467310800973),(523,762635143467024416331977392181),(525,7158165462447820128407),(527,6490787066965084969836955658838069),(533,4169446081556575019049),(537,1715923141249425434),(540,139104060448949),(557,15234949269),(558,34156102277591815554408484),(559,119860996235427),(563,563012080190791721),(566,563010433741979690),(574,3383639),(579,136353670168665),(580,6490896017779829669019916712968252),(581,136354475475033),(583,103366241132713),(586,16175161513),(587,16644472884),(604,106389051217826615440973849),(606,119857237680279),(607,2039992),(609,9408686257138100986029),(610,34156102300111462958751785),(612,140203303362729),(616,140203907358907),(622,12544195846072802320452),(627,29319919505400516070252573),(629,4612100382582213353492),(631,132507124990159),(635,9335137999664885350570),(636,136904768659609),(638,123709890928812),(640,3121499),(641,123160269275294),(642,139104060448981),(646,1085495066498506905),(649,17114579131),(662,123160269275287),(668,990910679573176468),(669,1135030266031145053),(675,101166882300040),(681,39881140219808647119026749286808035419),(686,231454446256164),(687,68010194893607204887429272),(696,1032507282617525127741683703844),(713,16913465468),(723,2039977),(751,138554573168874),(755,240188780772721990179609911321),(783,2040021),(802,123159530635353),(821,14093884489946221781051),(822,72544109475053029192925320),(830,139103993299125),(831,139103322153133),(834,3514721),(836,12986944727088997507152),(837,106389051217826615239647257),(838,3547457),(850,126941195826498353548836900),(861,3416405),(862,132507124908239),(864,3383643),(865,3416379),(866,3416411),(872,27808503967444253914079257),(873,1148545461281693849),(880,107212988154007),(881,1387144422915153961),(888,3449141),(891,106115624247446),(892,1148541612789653662),(907,14056981984153784983572),(909,4169459615445604016169),(911,111225344855152482161532969),(912,3449173),(914,3481969),(915,1148550411298791582),(916,563008784273154093),(930,3449189),(935,3416427),(936,3481963),(941,3023201),(944,1603340847951487017),(946,1603340847951552553),(955,1387144423384981545),(963,140200350539803),(964,6789217068525479542932),(965,16712081592),(966,11363757331797856657449),(968,1067481769648562348),(969,17114579137),(970,139104395894965),(972,4612172464366312497211),(975,139103053717676),(986,4612172440176251281428),(994,139101912670389),(1007,129206912049330),(1033,41210936123060651407057474781035978856),(1035,71939794188730202729169068),(1073,623994323982949552891488075886),(1143,563012082808356932),(1146,1711436585461358645),(1149,1589821251902939156),(1150,990912328840634522),(1153,17114341551),(1155,15772303538),(1164,15168323765),(1165,9335124487216131555484),(1168,1630365194897940522),(1175,11363757331797856657444),(1179,1139530566318252226),(1181,3383611),(1187,17114734782),(1191,1711436584052072507),(1192,136901949825174),(1196,1139515171880214682),(1197,12752019606),(1198,1067454278904684692),(1202,3416373),(1205,9408767323580660957334),(1212,140200350539930),(1214,130857454813353),(1215,140200686035094),(1219,140201558532283),(1222,11584848044704527540250),(1223,3984965141015310966809),(1226,1711436584052072501),(1231,37783101322573159686963280),(1235,140200686010537),(1236,17114710209),(1239,16174932134),(1243,15168323771),(1244,1603350194002133028),(1245,8782808302992468426925956108288060),(1248,15570878627),(1249,15973531811),(1255,1148533917349298342),(1261,954870333856481429),(1266,1630365194897940554),(1268,1139515171880214698),(1271,1896074823730634793),(1272,104465954128041),(1275,136901949874345),(1276,4612194985665400111152),(1279,140202632265839),(1280,1711436585126076507),(1283,139104395894971),(1301,9150593986731625611357),(1303,1387144423317872681),(1305,1008926177526276180),(1309,14228119636),(1310,17047388244),(1311,12080635956),(1314,120410818961571),(1317,9335169511115562352746),(1318,124807321944214),(1319,96718234826099056934559785),(1322,96718234970215894344867865),(1323,16711852201),(1331,13134568226420125245481),(1332,1711436585125814331),(1334,96717644530287048760139807),(1336,2039961),(1338,27808540860932401333182484),(1339,1711436585461358651),(1342,12544200349672429494291),(1350,792320012116377257676477235225),(1351,2081016),(1357,12765583799854018551837),(1358,15772303523),(1362,2892123),(1366,869294245160435860),(1369,792320013149539043741066928153),(1371,1116998264529788969),(1372,136901949825190),(1375,1603343596931948585),(1377,96718234826099057001693231),(1382,96718234970215894479085593),(1383,309512516130751096919064748057),(1386,139103322153148),(1387,855786745484386458),(1389,12544222869319833788441),(1390,16711622793),(1400,106115422691478),(1402,140203706269883),(1406,17114734785),(1415,855786745685713044),(1429,17114710203),(1430,140203772854423),(1440,11585118260682169860122),(1449,111225787599531549674766384),(1456,124259780911270),(1464,9150449850652828827709),(1487,116558635663509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475908 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xc3c12489070805 0x19c55c8951097a 0x9d412980370286 0x841bc80470682) (w 0xe401681210016 0xcf4261800e806f 0x1e7c0c48445000e 0xb401b86710a26)) (q (w 0xde401c82750016 0x841bc89f70042 0x8652b80388017 0xb613a81cb0805) (w 0x3c47e84d50199 0x474016837506ca 0x642b285630766 0x115431a80c90376))) (q (q (w 0x12c01082750072 0xf92010c00b0012 0x3c05388fd08e2 0x166c56b8375053e) (w 0x2b7413a8019023a 0x1154063805b0426 0xb6c01c849f0016 0xe45228021059e)) (q (w 0x1f7c139400f8016 0xe40058455001e 0x28fc0dd400b84ea 0x223c26b8894801f) (w 0x860d080ec8033 0xb60c0800b01b5 0xde0c08a711085 0xaa01cc181011d)))) (q (q (q (w 0xf541c688cb06b2 0x21c4189825f034e 0x216c160800b0146 0x169c01b8039119a) (w 0x22cc1088181112a 0xde25f82cf0302 0x16aa01cc63100a9 0x442023c5ad03e6)) (q (w 0x142a5405582e2 0xdc41e81730c8a 0x223c4a7877d0d0a 0x604018800b0146) (w 0x1a2c0e68732800b 0x18ec52b88a080cf 0x6ec065804b0062 0x1343838ab280e7))) (q (q (w 0x85c4368857107e 0x2c05184f90c76 0x32c025808b006e 0x28f40dd80730b2a) (w 0x136065804b0062 0xcc26c82db0009 0x32c02580370192 0x1602b804d0f16)) (q (w 0x20fc44880cf10ad 0xdc051821110da 0x136005808b0376 0x20da007c08b001d) (w 0x1bc4398a7100ce 0x135c01685bf024a 0x12c00780c90066 0x1e5c43580870062))))) (q (q (q (q (w 0x60400580a310d2 0x187c002808b006e 0xb63788416801f 0x21142e281a30d49) (w 0xd6c17a8071022e 0x29b425a8689024e 0x1cbc39b81e5083e 0x20d412f802d0e12)) (q (w 0x14189824f09ce 0x18f404583a90002 0xdc049800b0146 0x225c08480ec805b) (w 0x1b0403884b50966 0x1c74093831b033a 0x59c0b786d10026 0xb441d88530822))) (q (q (w 0xdc00285530126 0x18f404583a90002 0x2c05181810c8a 0x2d41898a748003) (w 0xea4000883f1122 0x166c007808b0b4e 0x604322800b0146 0x26ea000ca710c3e)) (q (w 0x152c093873f00a6 0x20f418981730c76 0x22a444788a11466 0x2c051863d0002) (w 0x166c0078005006e 0x6045388645095e 0x1b8c08b40018c3e 0x1c2411684c50de2)))) (q (q (q (w 0x1bc45385bf04be 0x1c432e88550912 0xec31d812700a6 0x28cc41e831302e6) (w 0x2cc26d88a90f46 0x135426b853b0032 0x18f453886450002 0x187c00280370302)) (q (w 0x166c00580a3001e 0xd0c0264001895e 0x28ec018804b0012 0x401980c90376) (w 0x6061861f14e2 0x3b2002c0830741 0x222c46b8109020a 0x164a004c0010f76))) (q (q (w 0x18c2da400b8002 0x54187400f8b6e 0x12f200ac40b060e 0x66201820d00b6) (w 0x4b4000881311ad 0x2c3a016c001074a 0xc602d82cd13b6 0x19b2016c02d10c5)) (q (w 0x3cc57884ad0082 0x17d42bc8031005a 0x5c0038af50bd2 0xac4064805f00b6) (w 0xde44ad82750556 0x1c289402d8002 0x8341838137002e 0x48405283ad005a)))))) (q (q (q (q (q (w 0xde4064895b0806 0x15ec338400784ea 0xde415880070c6a 0x9d415881c504ea) (w 0x6407a400786f2 0x11b446b40178806 0x65a00cc00111c6 0x18d40c58159139e)) (q (w 0x5c02e8015032a 0x9d40648379000e 0x98c5b0852c805b 0x4b400c85e915ea) (w 0x540ca81ef00ba 0xc4400380c9002e 0x9d41bc802d0612 0x28ac2594007849a))) (q (q (w 0x324019811511c6 0x106440b40158002 0x19f43e280178ce2 0x2742f983630cbe) (w 0x24dc27b40198ba2 0x87c05d891b0ace 0x3240a1834f044a 0x642e8809d0be6)) (q (w 0x5c001401981fa 0x3f432f8019068e 0xe2f9809d0ba2 0x17cc09689a91135) (w 0x1e1c25a40178002 0x40648033022a 0x21843bb88768033 0x6424a83110672)))) (q (q (q (w 0x1de43788a2b0ba6 0x233c50087730d82 0xcc2df813b002e 0x400188e30192) (w 0x28044424019825a 0x64092402d94d2 0x14044a740198276 0x238c4458a2b002a)) (q (w 0x5c09680010192 0x3e41f380030276 0x140432a40318032 0x4b44718a2b002a) (w 0x4ec06489790622 0x3c07c83e70006 0x17cc01880f10ac2 0x2a3c001c0010032))) (q (q (w 0x4424400f8002 0xc600088768033 0x22e201bc0011155 0x447140418002) (w 0x13600088dc8097 0x226a029c00111ad 0x43dd40578002 0x17600088ce80b7)) (q (w 0xbb202fc00110c1 0x452540638002 0x1be000848a80cf 0xe62038c001156d) (w 0x424b40738002 0x20e000848680ff 0x2dc2042c001151d 0x41fa40878002))))) (q (q (q (q (w 0x23600081fa8117 0xe92047c0010229 0x18c40cd40018002 0x27c2049c59912fa) (w 0x51c2a3806904d6 0x5c0034069838a 0xfc2cf8068802f 0x1a6096805a807f)) (q (w 0x1af204ac59f0991 0x17dc27740998bee 0x2862cf83c6813b 0x54a051c59f0a19) (w 0xa9407140a5862e 0x2e606480be8167 0x35205fc11b12d5 0x1e40bc40c386de))) (q (q (w 0x7e00f81ec80f3 0xca062c4550065 0x133401940c789ea 0x326257845e8067) (w 0x222059c29f0165 0x257403085e5069a 0x18616584950382 0x2262b281c907e1)) (q (w 0x70403085db06a9 0x4420d829306ea 0x2cc0af856308b6 0x22415682a9135e) (w 0x492030c59704da 0x2ce2ff824b1656 0xe2065c1c30015 0x9b416680d705ba)))) (q (q (q (w 0x32a01cc5650ac6 0x170402640cb8166 0x251c09680cd80a6 0x6c13340cf8166) (w 0xdfc06680230176 0x4b42df836f0236 0x1fc05980cb019e 0x58c04e80108037)) (q (w 0x16fc140894700fa 0x18ec0204011819a 0x46008807d824e 0xacc038809300bd) (w 0x5ac02140938062 0x23ec345409d82e2 0xb2c0e740bb89ae 0x25645cf8293052e))) (q (q (w 0x152a065c33b13d2 0x212067c4b3154a 0x33400880d58482 0x40417c88808023) (w 0xc4428a851f0066 0x212019c0c7018a 0x72406e40c58cca 0x36e31d8126819b)) (q (w 0x14e206ec0a100f9 0x128411487c50f3e 0x640d680c1048a 0x15c06e805f0582) (w 0x1ee1e2807a81bb 0xca06ec12d01b9 0x1b0c085866b0a36 0xd7c54687070e0a))))))) (q (q (q (q (q (q (w 0xce095831100ee 0x1de2a6875b0e3d 0x45c52a82190e15 0x49a071c35d0472) (w 0x198419d80330142 0x15c02e80190f2a 0x3440a740e981ba 0x38c10c8117020e)) (q (w 0x295403b870b0e0a 0x3a402f80010856 0x23c03780e502de 0x4ac01981270082) (w 0x13433083110676 0x37400c81730f2a 0x44029805700b6 0x1ec3e2403380ba))) (q (q (w 0xce01980c1048a 0x11142998b2d017d 0x10842af817d0ab6 0x9b404285050362) (w 0xcc56a834d0f8a 0x11ec212843880ef 0x304122849d0f8a 0xba019c03300ee)) (q (w 0x48c56681490252 0x1b14392868d096a 0x33c39a87390e7e 0x97c047806f0a96) (w 0x5cc3ca804d0002 0x123c122805f0032 0x1e7c02e820f0696 0xcc26a84ff018e)))) (q (q (q (w 0x16c06e80530022 0xbe096814500ae 0xfa019c0a10001 0x92c07f403f85ae) (w 0x2b540db867f0cba 0xbc27f80850482 0x2a74024863480ef 0xad4039806c8093)) (q (w 0x272036c07f0566 0x152c2a4817f0896 0x15c436b82f080f7 0x18c00081a70942) (w 0x293411b81b900e6 0x158c201809f0562 0x9d44db83790aca 0xbc03f81b30122))) (q (q (w 0x214503804d00ae 0x15c0368077025a 0x18e0178085025a 0x17a42cf871b00bd) (w 0x144a036c9c31382 0xf444c3895b036a 0x484017807f00da 0x14c503804d00ae)) (q (w 0x1dc04281b3025a 0x17fc04d406d80c6 0x214031812100da 0x14b44ff804680c7) (w 0xf7c00c82370076 0x44029803f012a 0x23c54d805700b6 0x1b6072804100ba))))) (q (q (q (q (w 0xcd40eb80ad0091 0x1b4048c5ff0ac2 0x28bc02f80730046 0x1dc4b286c50e9e) (w 0x4b402b80630256 0x26e017808500fe 0x38204ec03f0031 0xfc00c806f02e6)) (q (w 0x13402e8a6d00b6 0x28bc02f8285011e 0x15c18982830352 0x2b61ad8ac2813f) (w 0x4ac189804d013e 0x1b402f409f80ae 0x15c026805307aa 0x1cc048406d8ea2))) (q (q (w 0x242039c1a700be 0x18cc1584091838a 0x75c5b0852d0092 0xbc41ac81b9050e) (w 0x1cc048805f149e 0x1b42ff8561066a 0x27c37986ed0d82 0x1c1c39a86d7009a)) (q (w 0x15c031812b0136 0x4b4017808500fe 0x10dc027404980ee 0x17d411a85030046) (w 0x21403b80490502 0x64011803e8093 0x18e15a82b700be 0x1fc09680570092)))) (q (q (q (w 0x2632017c02f010a 0xc7408f4049820e 0x46c227804e80db 0x14a039c947012a) (w 0xefc26e4077825a 0x25601f805e8123 0x15c15b80710032 0x167c0e2805880e3)) (q (w 0x138405b40598ac2 0x162c4be80008137 0x2de2e58760813f 0xcec1bc80b90195) (w 0x2e61368085005e 0x2fe05c81250109 0x1cda063c3410109 0x1a2c05580270aba))) (q (q (w 0xef426b80bb02de 0x1ea013c4d70bce 0x1c8c35d82190e6a 0x3243c480a908ca) (w 0x6416680391232 0x42158415004e 0x135c136805b009a 0x9fc00d80e5006e)) (q (w 0x14c050807300be 0x1740478057017e 0x4ac042802f018e 0xfe200dc12d0172) (w 0x6c042802f0682 0x5fc06983ca8037 0x1b7423e8685027e 0x10404781e10daa)))))) (q (q (q (q (q (w 0x1a4c3568715007a 0x17c000825f03a2 0x6401483bd007e 0x24456d8a7d08c6) (w 0x16c35d89650136 0x39402e84d700ae 0xc8c0814027809a 0xf408782330d26)) (q (w 0x69c0f0801f03b6 0x112c02a803f00be 0xa8c344854b0032 0x4fc02d8041011e) (w 0x13426b817f00ae 0xfc000401f80ba 0x139c151801f0032 0x1c1c39a8041011e))) (q (q (w 0x135c02b80270dae 0x7e072805d006e 0x15942b180d7014d 0x404393862f0c62) (w 0x1b1423284b50152 0x145402e84d70d76 0x8c027402781ca 0x9c39a8549088e)) (q (w 0x8d428a824f0032 0x7c4a385f50502 0x135c02b801b00fe 0x4b402e802f006e) (w 0x18c04280e5018e 0x4b402b801b00fe 0xbc06383f9010a 0x7e16880588037)))) (q (q (q (w 0xb443c981c50231 0xd1404640278036 0x9a014c12d0036 0x9e00d808501ee) (w 0xbe0428afd0035 0x21201ec24b0109 0x174009804f81ca 0xc4013805f0576)) (q (w 0x263c008803d025a 0x17c0d3802f0002 0x4e0968031004e 0x234033831108b9) (w 0x69c017804d0036 0x214013812d00be 0xc4013805f0576 0x4e0968013006e))) (q (q (w 0xdbc06181770009 0x21407b890305a6 0x6401780270036 0x212002c12d0026) (w 0x16002802f0052 0x2d418f87170cad 0x64008812b09be 0x20c096804b006e)) (q (w 0x39403f800300ca 0x1562009c005010a 0x188c13182270f22 0x129c22880bd0c56) (w 0x2142fa80030b2e 0x1e3402f40138026 0x643bc80a30de2 0x4ac18f8acf0cae))))) (q (q (q (q (w 0x39400184d10022 0x1742728031010a 0x4c1fc80050096 0x118a00dc12d006e) (w 0x13ac00e81d907f2 0x21c4ca87790e42 0x1394018801b00ae 0x12c01b801300ba)) (q (w 0x1aa00dc005025a 0x10c417b8107047e 0x5407581cd096a 0x1dcc49d86c1011e) (w 0x14c095831f0cae 0x39400180170022 0x16c1c280850cca 0x4c02e84e50062))) (q (q (w 0x14096804b006e 0x2142fa80928027 0x4b400d8013002f 0xa2c2b584688027) (w 0x21a00dc4df016a 0x15bc0ec87b501ee 0x1de43a2803111de 0x21407284df0ca2)) (q (w 0x4c02685cd006e 0x9e002812d0096 0x3dc02b801b0139 0x1c8437880270002) (w 0x39426f86510ef2 0x173401b8031010a 0x4b40258013009a 0x1c4018401b800a)))) (q (q (q (w 0x212013c12d0026 0x6c013802981ee 0x9e2cf86d28037 0x9c02f800113dd) (w 0x2140728adb0032 0x19443bc87210062 0x4c02685cd09ca 0x6c02e80370096)) (q (w 0x252013c005025a 0x64013805708ce 0xc404280e515b6 0x139432887790e42) (w 0x173400d803700ba 0x4b40258013009a 0xdf40154013800a 0x142ef401b80a2))) (q (q (w 0xae0028350804f 0x2a017c0050095 0x14003400b800a 0x160028014800f) (w 0x10341d383f30781 0x1d9400f805e802b 0x173401a87790e8a 0x3940188003009a)) (q (w 0x34004401f805e 0x6840478005096a 0x1b043b2856f00be 0x1ca43bc87730e8a) (w 0x7c008805301ce 0x21407284d90062 0x36096805d005e 0x2200dc01b0249)))))))) (q (q (q (q (q (q (w 0x23c00284b5000e 0x6a40d086c10036 0x3ec00e877300be 0x3402b8087132a) (w 0x21407284d90062 0x36096805d005e 0xc2b085ff013d 0x4240d480208037)) (q (w 0x1c095892f020a 0x16c0478005096a 0x17401780e509b2 0x1dcc37886c100a6) (w 0x3400d80e70ef2 0x21407284d90062 0x36096805d005e 0x2bf4042401d81aa))) (q (q (w 0x7c0968016803f 0x10cc3284017803a 0x20400a401d89be 0x17c0008abf14ce) (w 0x173400984610062 0x60178017009a 0x140008147134d 0x1de43b987450d82)) (q (w 0x21407284d9006a 0x17400b804d005e 0x10a000c029025a 0x18742f6806d081e) (w 0x173402d89f90726 0x1dec39287790de2 0x31409380e50092 0x1a3405687731276)))) (q (q (q (w 0x13401888f50efe 0x40438057002e 0x2d02002c12d005e 0x8bc0f785af0012) (w 0x95424c847b09fa 0x4c0298027000a 0x2a43bd8751001a 0x1d142e6856d0772)) (q (w 0x49c072802b0ef2 0x4ac3b9893b018a 0x5c026803111ea 0x4b4017800100ae) (w 0x6a40d081990496 0x21c37882850506 0x1de40628127001a 0x134018802f11ea))) (q (q (w 0x40968057002e 0x340628127036e 0x17a40ab4005825a 0x4ac01d80b1008e) (w 0xfc02980070032 0x1d4402080050036 0x17c3bc877b0de2 0x16c2e6846711ea)) (q (w 0xbc00080570062 0x49c0728017009a 0x1c2002c12d018a 0x40188005002e) (w 0xa845564001825a 0x1144bf80010182 0xb45008894800b 0x71416580608013))))) (q (q (q (q (w 0x1e437c400d8002 0x4164836f008a 0x7144d780748027 0x1400040158002) (w 0x26408d80d8800b 0x200bc00104da 0x9b4000401b859a 0x9e06080008043)) (q (w 0x2015c2c90001 0x25fc000402d8dee 0xc63c48000805f 0x201dc41b0001) (w 0x6b4000403d814a 0x10e0228000807f 0x2022c0a10001 0xcc00040398072))) (q (q (w 0xce3cc800a8003 0x17400c806f0971 0x1f2023c12d011e 0x560968015000a) (w 0x26e2011c0230109 0xc40cc80890b16 0x9c010803f0036 0x1d1401180278016)) (q (w 0x39400a80090ef2 0x214001801100a6 0x214120800b025a 0x260428003000e) (w 0x5840e486e10075 0x7c401780430056 0x11a00ac5f5007a 0x4b4005805d09b2)))) (q (q (q (w 0x2bc3be86850482 0x15c00180070256 0x2140728009002a 0x42001c12d0016) (w 0x5a004c12d001e 0x11c042801b0072 0x3c08680da801f 0x137c328877d0d0a)) (q (w 0x3402b8003006e 0x13c005812d0082 0x22c001c009003e 0x242e6800a8013) (w 0x3e0598084801b 0xa402e401180ee 0x24005804f006a 0x40424015825a))) (q (q (w 0x13640b440178006 0x1bc00c816f016e 0x4ac02f805d011e 0x1c4d380f7007e) (w 0x1a44dc81990042 0x44005804f0012 0x5c0078085025a 0x1de43be87450d0a)) (q (w 0x4400485ef002a 0xb040b68024802b 0x1c7c00c840f14aa 0x1d14392868d004e) (w 0x97c3bc877b0efe 0x17c53b83190066 0x17b400380450256 0x2c006801500ae)))))) (q (q (q (q (w 0x214008812d0012 0xc0428001001e 0x14a404b8112802b 0x59400e801788fe) (w 0x4ac02f80b7033e 0xef40208007008a 0x17b40f388ef1372 0x1de43a2877f0bde)) (q (w 0x5401b84df01ce 0x34005804f00d2 0x3c042812d0022 0xc04280010012) (w 0xf0c06f81de802b 0xec02e808f0242 0xac0098005019a 0x13c022836f005a))) (q (q (w 0x214096800d0016 0x11402f40058006 0x4ac0028057058a 0x2c0968085002a) (w 0x214003800d0012 0x5c0e64005801e 0x103c3bf80410256 0x1dcc47783bd133e)) (q (w 0x8544908231030a 0x1d144dc872516a6 0x1d444f283ed0ef2 0xdc26f80e70ef6) (w 0x13c0348015000a 0x4b4008800d0016 0x214003800f0012 0xc0428001001e)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1799 100)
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
  have good : Claims4 f s2475908 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3981,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1039,Z1890,(R u115 Z2844 115)⟩,⟨⟨Z315,(R Z4080 u107 107),Z315,Z315⟩,(R Z1290 u25 25),(R Z2192 u41 41),Z3321⟩,⟨Z580,Z1460,Z2368,Z3611⟩,⟨Z789,(R u91 Z1579 91),(R (R u115 Z2641 115) u123 123),Z3880⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4005,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1093 70),(R u70 Z1947 70),Z2889⟩,⟨⟨(R u65 Z409 65),(R Z4113 u107 107),(R u65 Z409 65),(R u65 Z409 65)⟩,(R u91 Z1356 91),(R u100 Z2264 100),Z3384⟩,⟨(R Z628 u69 69),Z1491,Z2389,Z3710⟩,⟨(R u50 Z854 50),(R Z1638 u128 128),(R u100 Z2690 100),Z3914⟩⟩,⟨⟨⟨Z188,Z4023,Z188,Z188⟩,(R u71 Z1139 71),(R u71 Z2002 71),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z463,Z4135,Z463,Z463⟩,Z1392,Z2309,Z3456⟩,⟨(R u70 Z677 70),Z1518,Z2437,Z3775⟩,⟨(R u91 Z929 91),(R Z1715 u36 36),(R u50 Z2754 50),Z3936⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4045,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1191,Z2117,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z528,Z4164,Z528,Z528⟩,Z1416,Z2336,Z3517⟩,⟨(R u71 Z730 71),Z1550,(R u121 (R u115 Z2525 115) 121),Z3854⟩,⟨Z977,(R u100 Z1849 100),(R Z2801 u114 114),(R Z3959 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3987,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1048,(R Z1901 u69 69),(R u115 Z2849 115)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4086,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1294 u25 25) u58 58),Z2227,Z3335⟩,⟨Z599,(R Z1477 u125 125),Z2374,Z3616⟩,⟨(R u65 Z821 65),Z1601,(R (R u115 Z2646 115) u123 123),Z3898⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4009,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1100 70),Z1952,(R Z2909 u128 128)⟩,⟨⟨Z421,Z4119,Z421,Z421⟩,(R (R u91 Z1370 91) u123 123),Z2268,Z3412⟩,⟨(R u6 Z641 6),Z1497,Z2395,Z3719⟩,⟨(R u50 Z863 50),(R u65 Z1670 65),Z2700,(R Z3920 u107 107)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4029,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u71 Z1148 71),Z2019,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z472,Z4139,Z472,Z472⟩,(R u91 Z1402 91),Z2320,Z3470⟩,⟨(R u7 Z700 7),Z1523,(R Z2456 u64 64),Z3782⟩,⟨(R u115 (R u91 Z939 91) 115),Z1746,(R u50 Z2759 50),Z3942⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4050,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1212,(R (R Z2142 u41 41) u58 58),(R u59 Z3230 59)⟩,⟨Z551,Z1420,Z2345,Z3530⟩,⟨Z746,Z1564,(R u121 Z2532 121),Z3862⟩,⟨Z1001,Z1854,Z2806,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3993,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1060 6),(R u6 Z1923 6),Z2865⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4092 u107 107),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1317 u122 122),Z2235,Z3351⟩,⟨Z610,Z1481,Z2379,Z3632⟩,⟨(R u65 Z832 65),(R Z1612 u64 64),(R u50 Z2662 50),Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4013,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1113 7),(R u7 Z1974 7),(R u121 Z2943 121)⟩,⟨⟨Z433,(R Z4123 u107 107),Z433,Z433⟩,(R (R u91 Z1374 91) u123 123),Z2291,Z3432⟩,⟨Z656,Z1509,Z2416,Z3756⟩,⟨(R Z894 u114 114),(R u65 Z1679 65),Z2729,Z3924⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4034,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1155 71),(R u100 Z2054 100),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z481,Z4145,Z481,Z481⟩,(R u91 Z1406 91),(R Z2327 u125 125),Z3500⟩,⟨(R u71 Z714 71),Z1529,Z2462,Z3806⟩,⟨Z961,(R u115 (R u100 Z1778 100) 115),Z2781,Z3946⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4055,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1251 121),Z2161,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z560,Z1431,Z2359,Z3566⟩,⟨Z755,Z1569,(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3868⟩,⟨Z1011,(R Z1874 u5 5),(R u115 Z2833 115),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3997,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1079,(R u70 Z1940 70),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z396 65),Z4098,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1321 u122 122),(R u100 Z2260 100),Z3376⟩,⟨Z619,Z1485,Z2384,Z3663⟩,⟨Z845,Z1634,(R u115 Z2680 115),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4018,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1124 7),(R u71 Z1994 71),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z443,(R Z4129 u107 107),Z443,Z443⟩,Z1388,Z2303,Z3437⟩,⟨(R u70 Z668 70),Z1513,(R Z2430 u107 107),Z3761⟩,⟨Z898,Z1693,(R Z2750 u125 125),Z3932⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4039,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1172,(R u121 Z2100 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u91 Z506 91),Z4160,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 Z1410 91),Z2332,Z3510⟩,⟨(R u71 Z723 71),Z1534,(R Z2482 u128 128),Z3828⟩,⟨Z972,(R u100 Z1832 100),Z2788,Z3953⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4061,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u91 Z1258 91) 121),(R Z2168 u122 122),Z3317⟩,⟨Z575,(R (R Z1451 u25 25) u61 61),Z2363,Z3589⟩,⟨Z775,(R u91 Z1573 91),(R u115 Z2627 115),Z3876⟩,⟨(R Z1025 u5 5),Z1883,(R u115 Z2839 115),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3982,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1041,Z1892,(R u115 Z2845 115)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4081,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1291 u25 25) u58 58),Z2223,Z3324⟩,⟨Z586,Z1462,Z2369,Z3613⟩,⟨Z791,Z1584,(R (R u115 Z2642 115) u123 123),Z3881⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4006,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1095 70),(R u70 Z1949 70),(R Z2906 u128 128)⟩,⟨⟨(R u65 Z411 65),Z4114,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u91 Z1359 91),Z2265,Z3386⟩,⟨(R Z631 u69 69),Z1492,Z2390,Z3712⟩,⟨Z856,(R Z1639 u128 128),Z2691,Z3917⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4024,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1142 71),(R u71 Z2003 71),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z466,Z4136,Z466,Z466⟩,Z1393,Z2311,Z3460⟩,⟨(R u70 Z679 70),Z1519,Z2439,Z3776⟩,⟨(R u115 Z931 115),(R u100 Z1721 100),Z2755,Z3937⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4046,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1196,(R (R Z2138 u41 41) u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z533,Z4165,Z533,Z533⟩,Z1417,Z2340,Z3519⟩,⟨(R u71 Z732 71),(R Z1559 u27 27),(R u121 (R u115 Z2528 115) 121),Z3859⟩,⟨Z984,(R u100 Z1850 100),(R Z2802 u114 114),(R Z3960 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3988,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1051 u69 69),(R u6 Z1909 6),(R u115 Z2850 115)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4087,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1295 u58 58),Z2229,Z3337⟩,⟨(R Z601 u5 5),(R Z1478 u125 125),Z2376,Z3617⟩,⟨(R u65 Z824 65),Z1608,Z2647,Z3900⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4010,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1102 70),Z1958,(R Z2910 u128 128)⟩,⟨⟨Z425,Z4120,Z425,Z425⟩,(R (R u91 Z1371 91) u123 123),(R u100 Z2269 100),Z3417⟩,⟨(R u6 Z644 6),Z1499,Z2410,Z3733⟩,⟨Z873,(R u65 Z1673 65),(R (R Z2721 u49 49) u61 61),Z3921⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4030,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1150 71),Z2025,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z473,Z4142,Z473,Z473⟩,(R u91 Z1403 91),(R Z2323 u125 125),Z3472⟩,⟨(R u7 Z704 7),Z1525,(R Z2458 u64 64),Z3783⟩,⟨(R u115 (R u91 Z942 91) 115),(R (R Z1769 u36 36) u51 51),(R u50 Z2760 50),Z3943⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4052,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1213,(R Z2143 u58 58),(R (R Z3235 u61 61) u64 64)⟩,⟨Z552,Z1421,Z2356,Z3531⟩,⟨Z749,(R u91 Z1565 91),(R u50 Z2557 50),Z3863⟩,⟨Z1002,Z1860,Z2808,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3994,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1063 6),(R u6 Z1925 6),(R Z2880 u64 64)⟩,⟨⟨Z368,Z4093,Z368,Z368⟩,(R Z1318 u122 122),Z2236,Z3352⟩,⟨Z612,Z1482,Z2381,Z3641⟩,⟨(R u65 Z835 65),(R Z1613 u64 64),Z2665,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4014,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1116 7),(R u71 Z1988 71),(R u121 Z2944 121)⟩,⟨⟨Z434,(R Z4124 u107 107),Z434,Z434⟩,Z1375,(R (R Z2297 u41 41) u61 61),Z3433⟩,⟨(R u70 Z661 70),Z1510,Z2418,Z3758⟩,⟨(R Z895 u114 114),(R u65 Z1684 65),Z2739,Z3929⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4035,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1156 71),Z2061,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z495 u27 27),Z4146,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u91 Z1407 91),(R Z2328 u125 125),Z3503⟩,⟨(R u71 Z717 71),Z1530,Z2466,Z3823⟩,⟨Z962,(R u115 Z1784 115),Z2782,Z3947⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4058,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1252 121),(R Z2164 u122 122),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z563,Z1436,Z2360,Z3568⟩,⟨Z758,Z1570,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3873⟩,⟨Z1013,(R Z1875 u5 5),Z2834,Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3998,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1086 70),(R u70 Z1941 70),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z399 65),Z4099,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 Z1350 91),Z2261,Z3378⟩,⟨Z622,Z1486,Z2385,Z3690⟩,⟨Z846,(R Z1635 u128 128),(R u115 (R u100 Z2681 100) 115),Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4019,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1127 7),(R u71 Z1997 71),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z450,(R Z4130 u107 107),Z450,Z450⟩,Z1389,Z2304,Z3443⟩,⟨(R u70 Z673 70),Z1514,(R Z2433 u107 107),Z3762⟩,⟨(R (R Z922 u27 27) u51 51),Z1698,(R Z2751 u125 125),Z3933⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4040,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1174,(R u121 Z2107 121),Z3204⟩,⟨⟨(R u91 Z512 91),Z4161,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 Z1411 91),Z2333,Z3512⟩,⟨(R u71 Z726 71),Z1536,(R Z2485 u128 128),Z3829⟩,⟨Z973,(R u100 Z1841 100),Z2793,Z3954⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4062,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1260 121),(R Z2169 u122 122),Z3318⟩,⟨Z577,(R (R Z1453 u25 25) u61 61),Z2365,Z3591⟩,⟨Z784,Z1575,(R u115 Z2633 115),Z3877⟩,⟨(R Z1027 u5 5),Z1884,Z2840,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3983,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1043,Z1895,Z2846⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4082,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1292 u25 25) u58 58),Z2224,Z3331⟩,⟨Z590,Z1466,Z2371,Z3614⟩,⟨(R u1 Z798 1),Z1587,(R (R u115 Z2644 115) u123 123),Z3895⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4007,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1097 70),(R u70 Z1950 70),(R Z2907 u128 128)⟩,⟨⟨(R u65 Z412 65),Z4115,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u91 Z1360 91),(R u100 Z2266 100),Z3388⟩,⟨Z633,Z1494,Z2392,Z3713⟩,⟨(R u50 Z858 50),Z1640,(R u100 Z2692 100),Z3918⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4027,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1144 71),(R u71 Z2004 71),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z468,Z4137,Z468,Z468⟩,Z1394,Z2315,Z3462⟩,⟨Z686,Z1520,Z2442,Z3778⟩,⟨(R u115 (R u91 Z933 91) 115),(R u100 Z1730 100),Z2757,Z3938⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4047,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1207,(R (R Z2140 u41 41) u58 58),Z3211⟩,⟨⟨Z534,Z4166,Z534,Z534⟩,Z1418,Z2341,Z3522⟩,⟨Z739,(R u91 Z1561 91),(R u121 (R u115 Z2529 115) 121),Z3860⟩,⟨Z999,(R u100 Z1851 100),(R Z2804 u114 114),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3989,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1053 u69 69),(R u6 Z1912 6),Z2856⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4089,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1306,Z2230,Z3339⟩,⟨(R Z602 u5 5),(R Z1479 u125 125),Z2377,Z3619⟩,⟨(R u65 Z828 65),(R Z1609 u64 64),(R u50 Z2658 50),Z3902⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4011,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1103 70),(R u7 Z1962 7),(R Z2911 u128 128)⟩,⟨⟨Z428,Z4121,Z428,Z428⟩,(R (R u91 Z1372 91) u123 123),(R Z2272 u107 107),Z3424⟩,⟨(R u6 Z650 6),Z1500,Z2411,Z3735⟩,⟨Z876,(R u65 Z1675 65),(R (R Z2722 u49 49) u61 61),Z3922⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4031,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1152 71),(R Z2033 u36 36),Z3158⟩,⟨⟨Z474,Z4143,Z474,Z474⟩,(R u91 Z1404 91),(R Z2325 u125 125),Z3477⟩,⟨(R u7 Z706 7),Z1526,(R Z2460 u64 64),Z3801⟩,⟨Z951,(R u100 Z1773 100),(R u50 Z2764 50),Z3944⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4053 u107 107),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 (R u91 Z1246 91) 121),Z2144,Z3257⟩,⟨Z553,Z1427,Z2357,Z3563⟩,⟨Z751,(R u91 Z1566 91),(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3864⟩,⟨Z1003,Z1866,Z2809,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3995 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1069 6),(R u70 Z1935 70),(R Z2881 u64 64)⟩,⟨⟨(R u1 Z373 1),Z4094,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1319 u122 122),Z2239,Z3372⟩,⟨Z616,Z1483,Z2382,Z3644⟩,⟨(R u65 Z837 65),Z1618,(R u115 Z2678 115),Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4015,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1120 7),(R u71 Z1991 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z437,(R Z4127 u107 107),Z437,Z437⟩,Z1386,(R (R Z2299 u41 41) u61 61),Z3434⟩,⟨(R u70 Z664 70),Z1511,Z2422,Z3759⟩,⟨(R Z896 u114 114),(R u65 Z1685 65),(R Z2747 u125 125),Z3930⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4037,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1163,(R u121 Z2096 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z500 u27 27),Z4158,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u91 Z1408 91),Z2329,Z3508⟩,⟨(R u71 Z720 71),Z1531,Z2468,Z3826⟩,⟨Z963,(R u100 Z1829 100),Z2783,Z3948⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4059,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 (R u91 Z1255 91) 121),(R Z2166 u122 122),(R (R Z3262 u123 123) u128 128)⟩,⟨Z569,Z1442,Z2361,Z3569⟩,⟨Z760,(R u91 Z1571 91),(R (R u50 Z2567 50) u58 58),Z3874⟩,⟨Z1019,Z1880,(R u115 Z2837 115),Z3974⟩⟩⟩,⟨⟨⟨⟨Z35,Z3999,Z35,Z35⟩,(R u70 Z1089 70),(R u70 Z1944 70),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z403 65),Z4100,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u91 Z1353 91),Z2262,Z3380⟩,⟨Z625,Z1487,Z2386,Z3707⟩,⟨Z847,(R Z1636 u128 128),(R u115 Z2682 115),Z3912⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4021,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u7 Z1129 7),(R u71 Z1999 71),Z3052⟩,⟨⟨Z457,(R Z4131 u107 107),Z457,Z457⟩,Z1390,Z2306,Z3445⟩,⟨(R u70 Z674 70),Z1516,(R Z2434 u107 107),Z3763⟩,⟨(R (R Z924 u27 27) u51 51),(R u50 Z1701 50),(R Z2752 u125 125),Z3934⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4043,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1178,(R u121 Z2109 121),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z522 u107 107),Z4162,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1412,Z2334,Z3514⟩,⟨(R u71 Z727 71),Z1537,(R Z2486 u128 128),Z3830⟩,⟨Z975,(R u100 Z1846 100),Z2794,Z3957⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4077,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1261 121),(R u59 Z2180 59),Z3319⟩,⟨Z578,Z1456,Z2366,Z3593⟩,⟨Z786,Z1576,(R u115 Z2636 115),Z3878⟩,⟨Z1032,Z1886,Z2841,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3984,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1045,(R Z1900 u69 69),Z2847⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4085,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1293 u25 25) u58 58),Z2226,Z3333⟩,⟨Z596,(R Z1476 u125 125),Z2372,Z3615⟩,⟨(R (R Z814 u25 25) u49 49),Z1595,(R (R u115 Z2645 115) u123 123),Z3896⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4008,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1099 70),(R u70 Z1951 70),Z2908⟩,⟨⟨Z417,Z4118,Z417,Z417⟩,(R u91 Z1365 91),(R u100 Z2267 100),Z3410⟩,⟨(R u6 Z638 6),Z1496,Z2394,Z3716⟩,⟨(R u50 Z860 50),(R u1 Z1647 1),(R u100 Z2693 100),(R Z3919 u107 107)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4028,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1146 71),Z2011,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z469,Z4138,Z469,Z469⟩,Z1395,Z2317,Z3469⟩,⟨(R u7 Z697 7),Z1522,Z2444,Z3780⟩,⟨(R u115 Z937 115),(R Z1744 u114 114),(R u50 Z2758 50),Z3940⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4049,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1210,(R (R Z2141 u41 41) u58 58),(R u59 Z3228 59)⟩,⟨⟨Z550,Z4167,Z550,Z550⟩,Z1419,Z2342,Z3524⟩,⟨Z745,Z1563,(R u121 Z2531 121),Z3861⟩,⟨Z1000,Z1852,(R Z2805 u114 114),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,(R u6 Z1918 6),Z2859⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4091,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1307,Z2233,Z3341⟩,⟨Z609,(R Z1480 u125 125),Z2378,Z3620⟩,⟨(R u65 Z830 65),(R Z1610 u64 64),(R u50 Z2660 50),Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4012,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1105,(R u7 Z1967 7),(R u121 Z2942 121)⟩,⟨⟨Z431,Z4122,Z431,Z431⟩,(R (R u91 Z1373 91) u123 123),Z2276,Z3427⟩,⟨(R u6 Z651 6),Z1508,Z2412,Z3737⟩,⟨Z882,(R u65 Z1676 65),(R (R Z2725 u49 49) u61 61),Z3923⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4032,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1153 71),(R u100 Z2043 100),Z3178⟩,⟨⟨Z478,Z4144,Z478,Z478⟩,(R u91 Z1405 91),(R Z2326 u125 125),Z3485⟩,⟨Z709,Z1528,(R Z2461 u64 64),Z3803⟩,⟨Z958,(R u115 (R u100 Z1775 100) 115),(R u50 Z2771 50),Z3945⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4054,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1249 121),Z2156,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z557,Z1428,Z2358,Z3564⟩,⟨Z752,(R u91 Z1567 91),(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3866⟩,⟨Z1004,Z1869,Z2810,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3996 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1074 6),(R u70 Z1938 70),Z2882⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4097,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R Z1320 u122 122),Z2242,Z3373⟩,⟨Z618,Z1484,Z2383,Z3661⟩,⟨Z840,Z1624,(R u115 (R u100 Z2679 100) 115),Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4016,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1122 7),(R u71 Z1993 71),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z440,(R Z4128 u107 107),Z440,Z440⟩,Z1387,(R (R Z2301 u41 41) u61 61),Z3436⟩,⟨(R u70 Z667 70),Z1512,Z2424,Z3760⟩,⟨(R Z897 u114 114),Z1687,(R Z2748 u125 125),Z3931⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4038 u107 107),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1170,(R u121 Z2098 121),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u91 Z503 91),Z4159,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u91 Z1409 91),Z2330,Z3509⟩,⟨(R u71 Z721 71),Z1533,Z2472,Z3827⟩,⟨Z970,(R u100 Z1830 100),Z2787,Z3952⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4060,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 (R u91 Z1257 91) 121),(R Z2167 u122 122),(R (R Z3263 u123 123) u125 125)⟩,⟨Z574,(R (R Z1450 u25 25) u61 61),Z2362,Z3570⟩,⟨Z771,(R u91 Z1572 91),(R u115 Z2624 115),Z3875⟩,⟨Z1022,Z1881,(R u115 Z2838 115),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4000,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1091 70),(R u70 Z1946 70),Z2886⟩,⟨⟨(R u65 Z405 65),Z4101,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u91 Z1354 91),(R u100 Z2263 100),Z3382⟩,⟨(R Z627 u69 69),Z1488,Z2388,Z3708⟩,⟨(R u50 Z849 50),(R Z1637 u128 128),(R u115 (R u100 Z2683 100) 115),Z3913⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4022 u107 107),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1130 7),(R u71 Z2000 71),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z459,Z4132,Z459,Z459⟩,Z1391,Z2307,Z3446⟩,⟨(R u70 Z676 70),Z1517,Z2435,Z3764⟩,⟨(R u115 Z928 115),(R u50 Z1710 50),Z2753,Z3935⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4044,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1181,(R Z2112 u107 107),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z527,Z4163,Z527,Z527⟩,Z1414,Z2335,Z3515⟩,⟨(R u71 Z729 71),Z1538,(R Z2487 u128 128),Z3832⟩,⟨Z976,(R u100 Z1848 100),(R Z2800 u114 114),Z3958⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4079,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1269,(R u59 Z2189 59),Z3320⟩,⟨Z579,Z1459,Z2367,Z3596⟩,⟨Z787,(R u91 Z1578 91),(R u115 Z2639 115),Z3879⟩,⟨Z1035,Z1889,(R u115 Z2843 115),Z3980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
