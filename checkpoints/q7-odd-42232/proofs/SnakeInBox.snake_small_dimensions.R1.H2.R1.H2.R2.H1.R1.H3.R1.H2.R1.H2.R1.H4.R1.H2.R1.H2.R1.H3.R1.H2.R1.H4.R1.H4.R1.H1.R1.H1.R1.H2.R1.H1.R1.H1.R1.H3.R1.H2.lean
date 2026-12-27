import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2466517 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304359002353) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 15435874311) (lf 56628540137507) (lf 56628540137507)) (lf 9298010295745849426076) (lf 1558297154224209946)) (node (node (lf 1450129) (lf 3440925) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 119858847760436) (lf 11879686315) (lf 11879686315)) (lf 9445602264933327044768) (lf 15101272225)) (node (node (lf 119307817394327) (lf 3195205) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691405331) (lf 16913186940) (lf 3691405331) (lf 3691405331)) (lf 119311039013001) (lf 68726792478765)) (node (node (lf 14966595743) (lf 3359091) (lf 14966595743) (lf 14966595743)) (lf 136901614280857) (lf 53331750412361) (lf 141303419363537))) (node (node (node (lf 303109) (lf 9482770504547611443392) (lf 303109) (lf 303109)) (node (lf 10920724719606218145828) (lf 12483436602) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 96114251527134608856825886) (lf 16980386005)) (node (node (lf 29138736029715) (lf 3227943) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 128655075131446) (lf 3154468903) (lf 3154468903)) (lf 4899512387) (lf 195719646969892)) (node (node (lf 50031738724379) (lf 3457357) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464594523139899412) (lf 138553901154406) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206509478091) (lf 1135039063399416012)) (node (node (lf 87045020344130017658339344) (lf 3539325) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11584834534455804051482) (lf 8265082710607389065360) (lf 811091))) (node (node (node (lf 79791760533807327459983364) (lf 3178761) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123400) (lf 98966247473176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7084410014100092207262) (lf 69825498701855)) (node (node (lf 117110136316053) (lf 3227955) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715651750) (lf 116561118134336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 954875284611965060) (lf 128108608430249)) (node (node (lf 981886983952629915) (lf 3318163) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819308727) (lf 14027432139) (lf 69826438324271)) (node (node (lf 3422871587) (lf 12483338298) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 14564368581) (lf 17249018073))) (node (node (node (lf 253959) (lf 3195157) (lf 253959) (lf 253959)) (node (lf 102816082649251) (lf 109962437656616) (lf 102816082649251) (lf 102816082649251)) (lf 11806208974138999439392) (lf 9371954918370892693662)) (node (node (lf 118209782161559) (lf 3440955) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783081) (lf 16644636744) (lf 106114751783081) (lf 106114751783081)) (lf 8486466157489772093574) (lf 13355938164155175485482)) (node (node (lf 1286293) (lf 3457383) (lf 1286293) (lf 1286293)) (lf 31339638497305) (lf 6375989323) (lf 9372026984762366017710)) (node (node (lf 88253503491431971867082756) (lf 139271) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187741) (lf 136903762043033) (lf 16980484285)))) (node (node (node (node (lf 1204357) (lf 141304224751841) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 16107044871) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356244511) (lf 14698504347)) (node (node (lf 1812111379) (lf 3211553) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 131953475846196) (lf 11879686309) (lf 11879686309)) (lf 5033730115) (lf 843875)) (node (node (lf 119309428007061) (lf 3211591) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482805) (lf 131956025983066) (lf 1482805) (lf 1482805)) (lf 8560262138234951729288) (lf 68727060930637)) (node (node (lf 12819095703) (lf 3506547) (lf 12819095703) (lf 12819095703)) (lf 136901614182553) (lf 62127843418185) (lf 141303419347153))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218129416) (lf 1753233) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 140200686117051) (lf 16980287693)) (node (node (lf 29139004497941) (lf 3424553) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 139650191573046) (lf 7449468967) (lf 7449468967)) (lf 46734412161093) (lf 61029808365607)) (node (node (lf 10404368998033204142098) (lf 3342673) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103366442524820) (lf 138554169589866) (lf 103366442524820) (lf 103366442524820)) (lf 129207314800843) (lf 1135039063399170220)) (node (node (lf 106113677893785) (lf 3441023) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559963) (lf 5704933443) (lf 2089209))) (node (node (node (lf 7379382255801213173892) (lf 3195149) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 32438613270563) (lf 109961363914776) (lf 32438613270563) (lf 32438613270563)) (lf 9371810785588483047582) (lf 123710025195735)) (node (node (lf 7822230220957683957892) (lf 3473717) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446959) (lf 126456722931776) (lf 62126769446959) (lf 62126769446959)) (lf 56630151012419) (lf 136904835670185)) (node (node (lf 4093878299) (lf 3440993) (lf 4093878299) (lf 4093878299)) (lf 12819292311) (lf 14027432133) (lf 132507192090855)) (node (node (lf 11208532131) (lf 1753221) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 14564384919) (lf 16711884985))) (node (node (node (lf 1433735) (lf 3211543) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 126455112319016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744825) (lf 193520556818512)) (node (node (lf 6715326495144419672198) (lf 3178813) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030833321) (lf 123159530176596) (lf 132503030833321) (lf 132503030833321)) (lf 40136939708425) (lf 130857723322538)) (node (node (lf 2214846487) (lf 3441003) (lf 2214846487) (lf 2214846487)) (lf 101717107974313) (lf 7449862223) (lf 62129856946257)) (node (node (lf 99517413531813) (lf 12080701492) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021045) (lf 136903762026649) (lf 210015244632158)))) (node (node (node (node (lf 1335431) (lf 141304224555201) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 16912449543) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956079) (lf 16980386011)) (node (node (lf 5570224147) (lf 3391779) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 102266795671606) (lf 15906218149) (lf 15906218149)) (lf 6644392003) (lf 7181492323)) (node (node (lf 7969822190145161576596) (lf 3424585) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661834773) (lf 128657893703776) (lf 33538661834773) (lf 33538661834773)) (lf 58829040083011) (lf 110016824881924623630434348)) (node (node (lf 1318945) (lf 3187075) (lf 1318945) (lf 1318945)) (lf 9150418326558640242840) (lf 101553901350691461298487312) (lf 132506789224625))) (node (node (node (lf 319495) (lf 3326211) (lf 319495) (lf 319495)) (node (lf 101716168335497) (lf 15435874321) (lf 101716168335497) (lf 101716168335497)) (lf 140200686117023) (lf 1135030266031145116)) (node (node (lf 83417800140907063963435012) (lf 3195179) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 123157785346106) (lf 12819243183) (lf 12819243183)) (lf 97926090784102505085681668) (lf 1612345298024710182)) (node (node (lf 120407060603027) (lf 3424597) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499191) (lf 139654083887216) (lf 1499191) (lf 1499191)) (lf 1053962173398221003) (lf 69826572574823)) (node (node (lf 7084274890716363292816) (lf 1089543) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 855787295844155546) (lf 12470404363979179180050) (lf 2089191))) (node (node (node (lf 630813) (lf 3326221) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 126454038577176) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738356228129) (lf 123710025162959)) (node (node (lf 30238650343447) (lf 3408183) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446953) (lf 138551351017536) (lf 62126769446953) (lf 62126769446953)) (lf 118210990497987) (lf 1117020816129196200)) (node (node (lf 10478020867438799962132) (lf 3391845) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 35737953558581) (lf 15906480325) (lf 132507192058063)) (node (node (lf 1351717) (lf 15704563818) (lf 1351717) (lf 1351717)) (lf 68723839311917) (lf 119311441764553) (lf 2072701))) (node (node (node (lf 1695919) (lf 3424537) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 138549740404776) (lf 3020251173) (lf 3020251173)) (lf 141300197728433) (lf 193520556703776)) (node (node (lf 7896026205551422750854) (lf 3350935) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855234388183685070992) (lf 138552693194836) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1477224663142154248) (lf 1941613)) (node (node (lf 4228112411) (lf 3285391) (lf 4228112411) (lf 4228112411)) (lf 106115288719513) (lf 13893198023) (lf 1657386792661942320)) (node (node (lf 810742502202318980) (lf 12885426183) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115557138589) (lf 136903761928345) (lf 1720444884026638398)))) (node (node (node (node (lf 1597603) (lf 141303419248833) (lf 1597603) (lf 1597603)) (node (lf 8486322024707362447494) (lf 10201735192) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705567) (lf 14698586269)) (node (node (lf 10403094675) (lf 3178789) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 14362787894) (lf 3288719403) (lf 3288719403)) (lf 13624729795) (lf 7315677253)) (node (node (lf 1269787) (lf 3195211) (lf 1269787) (lf 1269787)) (node (lf 33538661720085) (lf 139653010145376) (lf 33538661720085) (lf 33538661720085)) (lf 58829979607107) (lf 139104127639757)) (node (node (lf 35736342732825) (lf 3416479) (lf 35736342732825) (lf 35736342732825)) (lf 34638576115755) (lf 132506252353743) (lf 8892402629997261095088))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 2031761) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866543) (lf 1826911)) (node (node (lf 99516339626131) (lf 3178801) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 16644522042) (lf 16040452267) (lf 16040452267)) (lf 117111747322053) (lf 136905372803303)) (node (node (lf 120409073901723) (lf 3359067) (lf 120409073901723) (lf 120409073901723)) (lf 11437233557518980268054) (lf 7315497035) (lf 69826572574767)) (node (node (lf 1335331) (lf 11275378728) (lf 1335331) (lf 1335331)) (lf 35738222026805) (lf 186922681647124) (lf 1892535))) (node (node (node (lf 1679517) (lf 3260687) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 98967321215016) (lf 129204361732267) (lf 129204361732267)) (lf 11806208975238779568176) (lf 122610245099679)) (node (node (lf 100615582834835) (lf 3522871) (lf 100615582834835) (lf 100615582834835)) (node (lf 91882494649641645356941328) (lf 119860189937736) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 127008023060679) (lf 59930564976683)) (node (node (lf 1286299) (lf 3539301) (lf 1286299) (lf 1286299)) (lf 35737953558553) (lf 5436465223) (lf 131407411994831)) (node (node (lf 29140078370853) (lf 2031749) (lf 29140078370853) (lf 29140078370853)) (lf 95507501207548606221221916) (lf 136904298930391) (lf 208915598770236))) (node (node (node (lf 401425) (lf 3195163) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 105565196386356) (lf 7315267629) (lf 7315267629)) (lf 7121298999747529801888) (lf 123710025179345)) (node (node (lf 10330428900450345598996) (lf 3522881) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3557187619) (lf 15436791910) (lf 3557187619) (lf 3557187619)) (lf 128107132035269) (lf 8389501035)) (node (node (lf 6375858207) (lf 3441009) (lf 6375858207) (lf 6375858207)) (lf 106115288703129) (lf 16040714439) (lf 132507192107185)) (node (node (lf 30239724216359) (lf 1753223) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971885) (lf 52232909905947) (lf 17114587327))))) (node (node (node (node (node (lf 286739) (lf 141304359002305) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 15436144742) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808193998979228) (lf 1558295504352788506)) (node (node (lf 1712273) (lf 3490077) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 123157382692916) (lf 11611234469) (lf 11611234469)) (lf 9445602263833815416992) (lf 15101206689)) (node (node (lf 101715094462601) (lf 3227973) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840803) (lf 17047404670) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443769540) (lf 8389533805)) (node (node (lf 10671579287) (lf 3391859) (lf 10671579287) (lf 10671579287)) (lf 106115288604825) (lf 62127843434569) (lf 141303419347177))) (node (node (node (lf 565253) (lf 3162371) (lf 565253) (lf 565253)) (node (lf 10920688686960707141640) (lf 12885426193) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691405495) (lf 15101239453)) (node (node (lf 29139004465171) (lf 3309863) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243499) (lf 131953610063926) (lf 4228243499) (lf 4228243499)) (lf 46734412128323) (lf 1603340847549022244)) (node (node (lf 50031738740763) (lf 3178833) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608667668) (lf 139653412798566) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206375243971) (lf 1135039063399415980)) (node (node (lf 106113677910169) (lf 3359103) (lf 106113677910169) (lf 106113677910169)) (lf 11584834534455803985946) (lf 8855378520966094717072) (lf 811059))) (node (node (node (lf 79791760605864921497911300) (lf 3211529) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034107016) (lf 100065759117336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751548590) (lf 69825364451407)) (node (node (lf 117110136348821) (lf 3375413) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 14362869824) (lf 1450033) (lf 1450033)) (lf 1630279) (lf 136905372803273)) (node (node (lf 1286173) (lf 3342687) (lf 1286173) (lf 1286173)) (lf 12416639143) (lf 13758980293) (lf 69826438291535)) (node (node (lf 3422904355) (lf 12885426181) (lf 3422904355) (lf 3422904355)) (lf 33539064504349) (lf 14564368533) (lf 17249018041))) (node (node (node (lf 385055) (lf 3227925) (lf 385055) (lf 385055)) (node (lf 129205167055019) (lf 116559507521576) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744829) (lf 9371950412022486253726)) (node (node (lf 100615985488019) (lf 3473723) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849705) (lf 138551887888456) (lf 132503030849705) (lf 132503030849705)) (lf 8486466157489704943750) (lf 131407546245291)) (node (node (lf 1548445) (lf 3506535) (lf 1548445) (lf 1548445)) (lf 35737953443865) (lf 7449731147) (lf 9372026984762097385646)) (node (node (lf 95119098552483) (lf 1187975) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472891) (lf 136904298930389) (lf 140754468831420)))) (node (node (node (node (lf 1335429) (lf 141304224751809) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 16107233392) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956091) (lf 122060489179290)) (node (node (lf 3422724115) (lf 3244321) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 16644472884) (lf 12685025453) (lf 12685025453)) (lf 6644342851) (lf 876643)) (node (node (lf 101715631349897) (lf 3227975) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339638579237) (lf 16644784218) (lf 31339638579237) (lf 31339638579237)) (lf 8560262142083443769480) (lf 68727060930605)) (node (node (lf 14966579351) (lf 3539315) (lf 14966579351) (lf 14966579351)) (lf 7084382990303170461848) (lf 62128917192781) (lf 132507057660081))) (node (node (node (lf 1613957) (lf 3227907) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 14630469649) (lf 97318121824421) (lf 97318121824421)) (lf 106115691372719) (lf 16980287645)) (node (node (lf 46731190542357) (lf 3457321) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 105565599039546) (lf 7449600047) (lf 7449600047)) (lf 5167980613) (lf 56631493189671)) (node (node (lf 10404369013426501148690) (lf 3277139) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 101167217803412) (lf 139653681234026) (lf 101167217803412) (lf 101167217803412)) (lf 129207314768067) (lf 1957999)) (node (node (lf 123705863938201) (lf 3473791) (lf 123705863938201) (lf 123705863938201)) (lf 105015911211163) (lf 5704933395) (lf 2040039))) (node (node (node (lf 7379454313395251101828) (lf 3244301) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831877675) (lf 116558433779736) (lf 58827831877675) (lf 58827831877675)) (lf 9371806279240076607646) (lf 123710025195727)) (node (node (lf 7822230220957885309060) (lf 3506485) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416605737) (lf 128655746220096) (lf 35737416605737) (lf 35737416605737)) (lf 12027628456416746422278) (lf 1117024664621465800)) (node (node (lf 2214830101) (lf 3490145) (lf 2214830101) (lf 2214830101)) (lf 12282290327) (lf 1712333) (lf 140203907735787)) (node (node (lf 11476967587) (lf 15033475168) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 14430036119) (lf 141303956185273))) (node (node (node (lf 1695879) (lf 3227927) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 128654135607336) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197744801) (lf 193520556818464)) (node (node (lf 7895918115861830975622) (lf 3277117) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 126458065109076) (lf 132504104607917) (lf 132504104607917)) (lf 44535120437257) (lf 1071986469458493610)) (node (node (lf 4228128799) (lf 3457387) (lf 4228128799) (lf 4228128799)) (lf 101717107974297) (lf 14027448523) (lf 62129722499121)) (node (node (lf 774711505958748292) (lf 12214255623) (lf 774711505958748292) (lf 774711505958748292)) (lf 139100906021037) (lf 136904298930377) (lf 210015244632126)))) (node (node (node (node (lf 1597575) (lf 141303956250849) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 16912539772) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956063) (lf 15101288605)) (node (node (lf 3422773267) (lf 3424547) (lf 3422773267) (lf 3422773267)) (node (lf 15906349229) (lf 105565330604086) (lf 15906349229) (lf 15906349229)) (lf 97322144410151951708749891) (lf 6913024067)) (node (node (lf 7969822186296669536392) (lf 3457353) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 29140480991253) (lf 131956428636256) (lf 29140480991253) (lf 29140480991253)) (lf 58829979623499) (lf 139104396091627)) (node (node (lf 53328528793629) (lf 3219847) (lf 53328528793629) (lf 53328528793629)) (lf 9150449853405433495704) (lf 114912858317001) (lf 141303419117745))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 97318121808009) (lf 15704342545) (lf 97318121808009) (lf 97318121808009)) (lf 105015911309487) (lf 1135030266031079580)) (node (node (lf 83418980732527781374738436) (lf 3244331) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 126456320278586) (lf 16040468655) (lf 16040468655)) (lf 112713432342723) (lf 1612349146650951718)) (node (node (lf 120409073885339) (lf 3473749) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638441930791) (lf 16913465468) (lf 34638441930791) (lf 34638441930791)) (lf 1679437) (lf 62129856897103)) (node (node (lf 8264866511433774596240) (lf 1089553) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103366643761306) (lf 1744981) (lf 2089175))) (node (node (node (lf 630829) (lf 3162383) (lf 630829) (lf 630829)) (node (lf 10994736874783114616866) (lf 128653061865496) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356162593) (lf 123710025162911)) (node (node (lf 10256524826167014998022) (lf 3424567) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 91880723694654925561987088) (lf 139650862661696) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127007083520195) (lf 1925227)) (node (node (lf 10805813403) (lf 3424613) (lf 10805813403) (lf 10805813403)) (lf 31339772813353) (lf 1941709) (lf 132507192058031)) (node (node (lf 29139809902627) (lf 16107044869) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311901) (lf 136903762043093) (lf 25502392428))) (node (node (node (lf 927837191354318982) (lf 3490073) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009387) (lf 139649252048936) (lf 4094009387) (lf 4094009387)) (lf 141300197728417) (lf 15101321425)) (node (node (lf 1253401) (lf 3375425) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320592) (lf 139652204838996) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1477224663142137864) (lf 7584194667)) (node (node (lf 6375596059) (lf 3309935) (lf 6375596059) (lf 6375596059)) (lf 136902151184567) (lf 14966972619) (lf 1657386792527724592)) (node (node (lf 1368103) (lf 12886007872) (lf 1368103) (lf 1368103)) (lf 139101174472885) (lf 8265118743802991411352) (lf 17249067199)))) (node (node (node (node (lf 873787397950718084) (lf 9482770506747171700960) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707295297670) (lf 12080783412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216672815) (lf 16980336845)) (node (node (lf 10403111059) (lf 3195173) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 119858981978166) (lf 3288719399) (lf 3288719399)) (lf 111063963566275) (lf 7315431461)) (node (node (lf 32437673631771) (lf 3244363) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464596172608782372) (lf 128658296356966) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12175256455500821782594) (lf 139104127639725)) (node (node (lf 53328528777241) (lf 3441021) (lf 53328528777241) (lf 53328528777241)) (lf 34638576115739) (lf 132505178579145) (lf 9445818464107209818288))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123428) (lf 16912449553) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866527) (lf 69825498701915)) (node (node (lf 117110136283283) (lf 3211569) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 138550948364346) (lf 12819226791) (lf 12819226791)) (lf 918844288368394372) (lf 132506789404873)) (node (node (lf 120409073868947) (lf 3391835) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579666835849238) (lf 7315529805) (lf 69826438324327)) (node (node (lf 2617548835) (lf 12080685108) (lf 2617548835) (lf 2617548835)) (lf 35738222026797) (lf 1531270608053633044) (lf 1761463))) (node (node (node (lf 1679533) (lf 3293455) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 100066832859176) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238779568160) (lf 140202699612367)) (node (node (lf 118207768879251) (lf 3211577) (lf 118207768879251) (lf 118207768879251)) (node (lf 97318524526761) (lf 123158724870216) (lf 97318524526761) (lf 97318524526761)) (lf 118211393151171) (lf 61030076801067)) (node (node (lf 10805813397) (lf 3359079) (lf 10805813397) (lf 10805813397)) (lf 31339772715033) (lf 6376005711) (lf 131407411994799)) (node (node (lf 3020234789) (lf 16912523388) (lf 3020234789) (lf 3020234789)) (lf 95509714830349899919622172) (lf 123709622509721) (lf 208915598770236))) (node (node (node (lf 663569) (lf 3244315) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 109963242962996) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595545776) (lf 123710025113761)) (node (node (lf 10330428900450345582600) (lf 3547567) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3557187603) (lf 15705227370) (lf 3557187603) (lf 3557187603)) (lf 114912455598217) (lf 7315742797)) (node (node (lf 10805829787) (lf 3457393) (lf 10805829787) (lf 10805829787)) (lf 136902151184565) (lf 16040845519) (lf 141303419363561)) (node (node (lf 56628003282983) (lf 14630469639) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971869) (lf 50033349713947) (lf 140203773386943))))) (node (node (node (node (node (lf 548899) (lf 141304358904001) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 15704342535) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1564735) (lf 14967070923)) (node (node (lf 1204243) (lf 3522845) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 126455917625396) (lf 12684992683) (lf 12684992683)) (lf 1597507) (lf 123709622460577)) (node (node (lf 101715631349909) (lf 3342661) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959840787) (lf 126458467762266) (lf 3959840787) (lf 3959840787)) (lf 7969930299079227113608) (lf 7584194637)) (node (node (lf 12819095707) (lf 3424627) (lf 12819095707) (lf 12819095707)) (lf 136902151184553) (lf 62128917192783) (lf 132507057856721))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 10920724715757726105608) (lf 14227767313) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691405487) (lf 16980385997)) (node (node (lf 46731190509587) (lf 3375401) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449468971) (lf 16644489270) (lf 7449468971) (lf 7449468971)) (lf 5167947843) (lf 195720318058532)) (node (node (lf 50031738707987) (lf 3211601) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716973625493) (lf 131957099724906) (lf 101716973625493) (lf 101716973625493)) (lf 129207314784459) (lf 1080994218401956012)) (node (node (lf 123705863954585) (lf 3383707) (lf 123705863954585) (lf 123705863954585)) (lf 11584825526706189451290) (lf 8855446076609906966672) (lf 679987))) (node (node (node (lf 110512261243017) (lf 3227913) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 102264782405656) (lf 1400875) (lf 1400875)) (lf 9371810785588751548574) (lf 69825364451359)) (node (node (lf 6641530511650192507012) (lf 3391797) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622121) (lf 119859653066816) (lf 35737416622121) (lf 35737416622121)) (lf 56629748359235) (lf 136905372803241)) (node (node (lf 2214830107) (lf 3375457) (lf 2214830107) (lf 2214830107)) (lf 105015642742935) (lf 1679563) (lf 69826438291503)) (node (node (lf 6644129827) (lf 12885991488) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 14295802005) (lf 16712016089))) (node (node (node (lf 9961593105864873607174) (lf 3277077) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167022243) (lf 14362673192) (lf 129205167022243) (lf 129205167022243)) (lf 106115691389105) (lf 1843297)) (node (node (lf 118208171532435) (lf 3506491) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607919) (lf 139651399532616) (lf 132504104607919) (lf 132504104607919)) (lf 1646665) (lf 131407411765419)) (node (node (lf 1302559) (lf 3359083) (lf 1302559) (lf 1302559)) (lf 11511056563710483300376) (lf 6375989319) (lf 9372022478413690945710)) (node (node (lf 99517145063587) (lf 10201653272) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665325) (lf 136903762026697) (lf 2089087)))) (node (node (node (node (lf 1597573) (lf 141304224686305) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 2031623) (lf 100616656707747) (lf 100616656707747)) (lf 35738356211759) (lf 15101288661)) (node (node (lf 5570207763) (lf 3277089) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 138550545711156) (lf 15906250925) (lf 15906250925)) (lf 5033746499) (lf 811075)) (node (node (lf 6789122479188201341064) (lf 3342663) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339638579221) (lf 138553095848026) (lf 31339638579221) (lf 31339638579221)) (lf 8560262142083443753096) (lf 8389501005)) (node (node (lf 14966841503) (lf 3252619) (lf 14966841503) (lf 14966841503)) (lf 9150449853405433594024) (lf 62128917192777) (lf 141303419314385))) (node (node (node (lf 73735) (lf 3260675) (lf 73735) (lf 73735)) (node (lf 101716168335525) (lf 15033171985) (lf 101716168335525) (lf 101716168335525)) (lf 106115691372703) (lf 1135030266031145164)) (node (node (lf 46732801155093) (lf 3522857) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 116560715481146) (lf 11879702699) (lf 11879702699)) (lf 5704851525) (lf 1612349146651181126)) (node (node (lf 102815008792731) (lf 3375445) (lf 102815008792731) (lf 102815008792731)) (node (lf 103366241058964) (lf 16644964464) (lf 103366241058964) (lf 103366241058964)) (lf 981897982156300482) (lf 62129856929895)) (node (node (lf 123708011454621) (lf 3506559) (lf 123708011454621) (lf 123708011454621)) (lf 104466222637226) (lf 6107586627) (lf 2040023))) (node (node (node (lf 368645) (lf 3260685) (lf 368645) (lf 368645)) (node (lf 58827831894059) (lf 14362542104) (lf 58827831894059) (lf 58827831894059)) (lf 1581121) (lf 140202833862875)) (node (node (lf 1237015) (lf 3522869) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 131954281152576) (lf 62125695672361) (lf 62125695672361)) (lf 12027736546106338197510) (lf 1117024664621465768)) (node (node (lf 4093911069) (lf 3514795) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 15906513101) (lf 132507192090831)) (node (node (lf 11476983971) (lf 15435874309) (lf 11476983971) (lf 11476983971)) (lf 35738221977629) (lf 999917878962077846) (lf 136904835801273))) (node (node (node (lf 1433759) (lf 3277079) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 131952670539816) (lf 1417261) (lf 1417261)) (lf 141300197728441) (lf 1585320401457250336)) (node (node (lf 7896026202252887867526) (lf 3277119) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607913) (lf 131955623329876) (lf 132504104607913) (lf 132504104607913)) (lf 1477224663142154308) (lf 129758144315562)) (node (node (lf 6375612447) (lf 3539307) (lf 6375612447) (lf 6375612447)) (lf 136901614297269) (lf 14966989007) (lf 1657386792662171728)) (node (node (lf 810740302977712260) (lf 12214919222) (lf 810740302977712260) (lf 810740302977712260)) (lf 139100906021021) (lf 123709622395033) (lf 210015244501054)))) (node (node (node (node (lf 1335443) (lf 141303956250817) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 17046683655) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705591) (lf 14698586317)) (node (node (lf 5570256915) (lf 3457315) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 109963377180726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13356277955) (lf 6913024035)) (node (node (lf 7969822190145161576584) (lf 3490121) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286629) (lf 16644833376) (lf 33538930286629) (lf 33538930286629)) (lf 58829174300739) (lf 132507057873101)) (node (node (lf 53328528793625) (lf 3375485) (lf 53328528793625) (lf 53328528793625)) (lf 1531963) (lf 123709085573321) (lf 9445818464107210014928))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 128104984289445) (lf 16107044881) (lf 128104984289445) (lf 128104984289445)) (lf 105015911309471) (lf 1135026967093543068)) (node (node (lf 99516071190675) (lf 3260715) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 128655343566906) (lf 11745452199) (lf 11745452199)) (lf 117111478853827) (lf 16040927463)) (node (node (lf 102815008776339) (lf 3490133) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835947558) (lf 17047683198) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436448843) (lf 62129856897071)) (node (node (lf 8265006124671624773776) (lf 1187973) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 104466155389082) (lf 46734814781461) (lf 2089143))) (node (node (node (lf 9887797121271134814212) (lf 3211535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736881380318609451) (lf 16644243480) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 35738222010401) (lf 122610245099727)) (node (node (lf 10256632915856606773254) (lf 3473719) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 91882494582086001678942224) (lf 116561655005256) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 118211393167559) (lf 61030211084363)) (node (node (lf 10537361557) (lf 3457381) (lf 10537361557) (lf 10537361557)) (lf 31339772813337) (lf 1695823) (lf 140203907735759)) (node (node (lf 2751766563) (lf 16107217008) (lf 2751766563) (lf 2751766563)) (lf 68723570810925) (lf 119311441764505) (lf 208915598770236))) (node (node (node (lf 139273) (lf 3522841) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 100067638165556) (lf 3288703013) (lf 3288703013)) (lf 106115288670369) (lf 17248821471)) (node (node (lf 18143619768341) (lf 3408193) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691421747) (lf 14631485530) (lf 3691421747) (lf 3691421747)) (lf 128106595147973) (lf 68727060930667)) (node (node (lf 4228112407) (lf 3375473) (lf 4228112407) (lf 4228112407)) (lf 136901614297241) (lf 16040714443) (lf 132507192107241)) (node (node (lf 30239321546787) (lf 14227767303) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472877) (lf 1794139) (lf 141304358756543)))) (node (node (node (node (lf 73733) (lf 9482770506747171569856) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 12214255633) (lf 1384489) (lf 1384489)) (lf 69823216672799) (lf 16980336797)) (node (node (lf 84672462880915) (lf 3227941) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228259887) (lf 123157516910646) (lf 4228259887) (lf 4228259887)) (lf 1613893) (lf 195720318304324)) (node (node (lf 50029859676187) (lf 3293515) (lf 50029859676187) (lf 50029859676187)) (node (lf 11363464596172608782356) (lf 131956831289446) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12175328513094859710530) (lf 139104396091597)) (node (node (lf 53330676293661) (lf 3473789) (lf 53330676293661) (lf 53330676293661)) (lf 94902964506261946789871642) (lf 132506252353741) (lf 9445818464106941382832))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 17046683665) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551833775) (lf 53332690034719)) (node (node (lf 99516339658901) (lf 3244337) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 139650460008506) (lf 16040452263) (lf 16040452263)) (lf 954873085387358340) (lf 132506789404841)) (node (node (lf 837756402579759250) (lf 3440987) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579116744491030) (lf 7315497029) (lf 61030076833871)) (node (node (lf 2885984291) (lf 12214255621) (lf 2885984291) (lf 2885984291)) (lf 35738222026781) (lf 1531270608053633044) (lf 1144050660230742198))) (node (node (node (lf 918828892453732484) (lf 3326223) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 102265856147496) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238779502624) (lf 140202699612319)) (node (node (lf 100615985504407) (lf 3359035) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751783085) (lf 126457259802696) (lf 106114751783085) (lf 106114751783085)) (lf 8486430125394151096454) (lf 13355938164705535475786)) (node (node (lf 1319069) (lf 3408231) (lf 1319069) (lf 1319069)) (lf 35737953542185) (lf 7449747535) (lf 140203773485263)) (node (node (lf 3557105701) (lf 17046683653) (lf 3557105701) (lf 3557105701)) (lf 106115557187765) (lf 136903762043081) (lf 17249050861))) (node (node (node (lf 1187977) (lf 3277083) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 116560312827956) (lf 7315234853) (lf 7315234853)) (lf 9445602264933595545760) (lf 141302345490593)) (node (node (lf 88520954929301) (lf 3391811) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959873587) (lf 16107880560) (lf 3959873587) (lf 3959873587)) (lf 128107668906181) (lf 7315742765)) (node (node (lf 10805829783) (lf 3482023) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 8781650092566125297862) (lf 132507192074449)) (node (node (lf 56628540153895) (lf 15033171975) (lf 56628540153895) (lf 56628540153895)) (lf 7084401006900703232156) (lf 1558297154224275530) (lf 1153061708313116862))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304224751857) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 15704580202) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356244535) (lf 14967070875)) (node (node (lf 1543675923) (lf 3178785) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 128654940913716) (lf 15906218155) (lf 15906218155)) (lf 4765294659) (lf 9445746397715736690848)) (node (node (lf 101715094446217) (lf 3162439) (lf 101715094446217) (lf 101715094446217)) (node (lf 92484965266054652776169490) (lf 128657491050586) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 8560226109437932765320) (lf 7584194605)) (node (node (lf 14966579355) (lf 3473779) (lf 14966579355) (lf 14966579355)) (lf 136902151184537) (lf 53331750395977) (lf 132507057856689))) (node (node (node (lf 1220741) (lf 3195139) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218145800) (lf 1753105) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691405471) (lf 16980385949)) (node (node (lf 46732801122323) (lf 3408169) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 138550679928886) (lf 4228243495) (lf 4228243495)) (lf 5704818755) (lf 1892455)) (node (node (lf 10404224882845128286226) (lf 3244369) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103366442524836) (lf 16644915306) (lf 103366442524836) (lf 103366442524836)) (lf 129206509461699) (lf 1135037413930401964)) (node (node (lf 123708011454623) (lf 3408255) (lf 123708011454623) (lf 123708011454623)) (lf 11584834533905444192282) (lf 6107603027) (lf 203416228479026))) (node (node (node (lf 6198790635083801870468) (lf 3178765) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827026571307) (lf 105563317338136) (lf 58827026571307) (lf 58827026571307)) (lf 9371810785588751483038) (lf 12913153249393756454942)) (node (node (lf 7822122132367603810436) (lf 3424565) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695688745) (lf 123158187999296) (lf 62125695688745) (lf 62125695688745)) (lf 56630151028807) (lf 132506789159081)) (node (node (lf 1946378261) (lf 3408225) (lf 1946378261) (lf 1946378261)) (lf 12819292327) (lf 15906480331) (lf 110620845065368920025317422)) (node (node (lf 87650737709102135901454371) (lf 1753093) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860077) (lf 118761551593620) (lf 16712016057))) (node (node (node (lf 1302663) (lf 3326229) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 123156577386536) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691389089) (lf 53332689952801)) (node (node (lf 118209782145171) (lf 3522875) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751766697) (lf 14363033684) (lf 106114751766697) (lf 106114751766697)) (lf 44535120453701) (lf 130857723322570)) (node (node (lf 2214846491) (lf 3391851) (lf 2214846491) (lf 2214846491)) (lf 106115288719541) (lf 7449731143) (lf 1974385)) (node (node (lf 99517413499043) (lf 11275395112) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665309) (lf 119311307448473) (lf 69826438225983)))) (node (node (node (node (lf 1204359) (lf 141304224686273) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 2031751) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956087) (lf 15101288653)) (node (node (lf 1812127763) (lf 3359011) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 139650057355316) (lf 12684992677) (lf 12684992677)) (lf 5570617411) (lf 811043)) (node (node (lf 7969714099905612644488) (lf 3408201) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834789) (lf 126458870415456) (lf 33538661834789) (lf 33538661834789)) (lf 1663051) (lf 8389500973)) (node (node (lf 8191210140627843104918) (lf 3449251) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405433594008) (lf 101553901283135817486237712) (lf 141303419314353))) (node (node (node (lf 188423) (lf 3293443) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 15033573472) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117039) (lf 1008926177527169180)) (node (node (lf 46732801187861) (lf 3162411) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 14362820666) (lf 11879702695) (lf 11879702695)) (lf 5704884293) (lf 1612349146651181094)) (node (node (lf 102814874558611) (lf 3391829) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163456660) (lf 138554572243056) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053955576194228418) (lf 69826572574827)) (node (node (lf 123708011454617) (lf 3539327) (lf 123708011454617) (lf 123708011454617)) (lf 104466222637210) (lf 6107586579) (lf 2039991))) (node (node (node (lf 368669) (lf 3293453) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 119856968712216) (lf 58827831861283) (lf 58827831861283)) (lf 35738356260913) (lf 123710025195679)) (node (node (lf 30238247673875) (lf 3359031) (lf 30238247673875) (lf 30238247673875)) (node (lf 62126769446957) (lf 16644571200) (lf 62126769446957) (lf 62126769446957)) (lf 113812943986883) (lf 1080992019110232232)) (node (node (lf 4093878293) (lf 3375461) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 1679557) (lf 132507192090799)) (node (node (lf 93469629776035) (lf 15436128358) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311925) (lf 123709622509781) (lf 1153058409375531192))) (node (node (node (lf 1695903) (lf 3408153) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 16644374568) (lf 3288703019) (lf 3288703019)) (lf 106115557105825) (lf 1585320401457250336)) (node (node (lf 7896026205551489900678) (lf 3309887) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7084346957107568115856) (lf 16644735060) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1477220814650114056) (lf 130857655943338)) (node (node (lf 2080595991) (lf 3342701) (lf 2080595991) (lf 2080595991)) (lf 106115288719529) (lf 16040730831) (lf 1657386792662171696)) (node (node (lf 810742502000967812) (lf 12483354682) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115557138605) (lf 136904298930329) (lf 1720444884026638398)))) (node (node (node (node (lf 1597587) (lf 141303956119745) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 17046757502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705583) (lf 16980336853)) (node (node (lf 10134659219) (lf 3522851) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (lf 13624713411) (lf 7181459523)) (node (node (lf 7969822190145161560200) (lf 3162443) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339638464533) (lf 138553498501216) (lf 31339638464533) (lf 31339638464533)) (lf 58829979639883) (lf 132507057873069)) (node (node (lf 53330676293663) (lf 3391869) (lf 53330676293663) (lf 53330676293663)) (lf 34638710399003) (lf 132505178595529) (lf 9445818464107210014896))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 101716705222793) (lf 2031633) (lf 101716705222793) (lf 101716705222793)) (lf 140200551866551) (lf 1135030265628426396)) (node (node (lf 117108257235091) (lf 3309867) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 131953878499386) (lf 12819226795) (lf 12819226795)) (lf 117111747289283) (lf 15503777959)) (node (node (lf 120407194820755) (lf 3539285) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579666835947542) (lf 139654889193596) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5167996997) (lf 69826572574799)) (node (node (lf 8265006124671490523280) (lf 10201636888) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1548349) (lf 186922681647172) (lf 1892567))) (node (node (node (lf 1417373) (lf 3244303) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 138548666662936) (lf 102816082665643) (lf 102816082665643)) (lf 35738221944865) (lf 140202699612375)) (node (node (lf 87421443301523) (lf 3506487) (lf 87421443301523) (lf 87421443301523)) (node (lf 91882494649641645491191824) (lf 14362935368) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127007486189767) (lf 61030211084331)) (node (node (lf 12684861595) (lf 3506533) (lf 12684861595) (lf 12684861595)) (lf 35737953558569) (lf 5436465227) (lf 140203907735727)) (node (node (lf 3557072931) (lf 2031621) (lf 3557072931) (lf 3557072931)) (lf 68723570810909) (lf 123709622509769) (lf 25502392380))) (node (node (node (lf 270353) (lf 3162395) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 102266661453876) (lf 4094042157) (lf 4094042157)) (lf 141300197630113) (lf 15101321377)) (node (node (lf 31338296188951) (lf 3440961) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959857203) (lf 15034138720) (lf 3959857203) (lf 3959857203)) (lf 119311039013061) (lf 62129722712109)) (node (node (lf 6375596055) (lf 3408241) (lf 6375596055) (lf 6375596055)) (lf 106115288703145) (lf 14966972615) (lf 141303419363565)) (node (node (lf 56627600613411) (lf 1753095) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472861) (lf 52232909905995) (lf 17114718399)))) (node (node (node (node (lf 172037) (lf 9482770506746634698944) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 12215001142) (lf 26940786663461) (lf 26940786663461)) (lf 96111964126363120197550110) (lf 15101239501)) (node (node (lf 1220629) (lf 3211559) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (lf 46734143692867) (lf 195720318304292)) (node (node (lf 32437539397651) (lf 3342667) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363446580124630417428) (lf 16644882534) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12175328519692063703115) (lf 139104396091565)) (node (node (lf 53330676293657) (lf 3506557) (lf 53330676293657) (lf 53330676293657)) (lf 11584834534455804051498) (lf 132506252353737) (lf 9445818463007429755056))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 92369177608216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833759) (lf 69825498701903)) (node (node (lf 117108525703317) (lf 3309873) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040583343) (lf 109964048269376) (lf 16040583343) (lf 16040583343)) (lf 954875284410613892) (lf 136904835915977)) (node (node (lf 981871590655615122) (lf 3490139) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091735) (lf 12249124497688531386436) (lf 69826438324303)) (node (node (lf 2886000675) (lf 12214902838) (lf 2886000675) (lf 2886000675)) (lf 68723839311931) (lf 186922681532436) (lf 17249018089))) (node (node (node (lf 253969) (lf 3178773) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 105564391079976) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238511067168) (lf 9371954918371161129118)) (node (node (lf 118208171548823) (lf 3391803) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849709) (lf 128656283091016) (lf 132503030849709) (lf 132503030849709)) (lf 8486466154191170060422) (lf 13355938164705535475754)) (node (node (lf 12684861589) (lf 3424615) (lf 12684861589) (lf 12684861589)) (lf 35737953542169) (lf 5302214727) (lf 9372026984762366017742)) (node (node (lf 3557138469) (lf 17046741118) (lf 3557138469) (lf 3557138469)) (lf 106115557187757) (lf 119311441666201) (lf 17249050813))) (node (node (node (lf 1319057) (lf 3391773) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 14362771508) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595480224) (lf 15101272273)) (node (node (lf 84122774184073) (lf 3178821) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691405347) (lf 2031830) (lf 3691405347) (lf 3691405347)) (lf 128106595131529) (lf 68726792478797)) (node (node (lf 12819112095) (lf 3506545) (lf 12819112095) (lf 12819112095)) (lf 136901614280873) (lf 1712209) (lf 132507192074417)) (node (node (lf 56628003266595) (lf 15033491552) (lf 56628003266595) (lf 56628003266595)) (lf 9298023808194401632412) (lf 1558297154224275482) (lf 141304359002361))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b9a59cc0c10b8d 0x20dc4cd4b3b892e 0x19259fc7d3167b 0x264c42a4b4190aa) (w 0x2d0e0038065104e 0x1f525a2c2010406 0x2d263818b47879e 0xeba5a5c4150fd5)) (q (w 0x1c6402e4b4d87ba 0x269446747198e36 0x208c4c88846969f 0x2d4e0038b5180aa) (w 0x14ac3764b55815e 0x208e411800696af 0x21225acc72d0d5d 0x2d7602a8b5b9052))) (q (q (w 0x151c02e4b5f90aa 0x2d8637486ef0526 0x2d425b1c61b00b9 0x16e25a8c00703be) (w 0xcd25b2c835125e 0x20e44aa4b6783fa 0x16e25b5c69d16d3 0x25f44b04b6d813e)) (q (w 0x1abc5b8c8d516df 0x26944524b73866a 0x151c143805c96eb 0x2dde34586e08a8f) (w 0x26545bcc9a512c9 0x1be45a386dd16f7 0x1be436e4b7d8d16 0x1bcc36f4b7f8d16)))) (q (q (q (w 0xa641284b818d16 0x209c34680069707 0x169c3d348299052 0x2e1e1f7805c970b) (w 0x1a825c4c6890d3d 0x153c02e4b8b895a 0x2e3e4d2895a971b 0x2e4617b83c50635)) (q (w 0x21f445ac9711169 0x2e561f987e29727 0x242a5cbc5a70b75 0x263c4d4490b931a) (w 0x245641d89149733 0x2e6e010801f063d 0xe7c46ec83f11b9 0x22864c688a0973b))) (q (q (w 0x1ab25cfc6890d41 0x26944d14ba1898e 0x2e965b488c89747 0x232a5d3c999125d) (w 0x2eae49a8ba9929a 0x25f44994bad863e 0x2ec62dd8baf92aa 0x20ec49a4bb38d42)) (q (w 0x2ed61fa805c9077 0x2ede1c282ed0481 0x182a466c83d1199 0xbb42414bb98a56) (w 0x2ef631d87ec9777 0x230a5dfc83512b9 0x7c5cb4bc1969e 0x26644cb4b978046))))) (q (q (q (q (w 0x21e44c988689787 0x1954294860a978b 0x230c4d28980978f 0x20e44554bc98f4e) (w 0x2f2e1df87d69157 0x268c41f89750edd 0x2f3e1f483ae979b 0x1fb25e8c2ed0901)) (q (w 0xeba5e9c83f1346 0x2f4c4614bd587c6 0x21e64c9887897af 0x2f66032812910aa) (w 0x2f6e3f685690fd5 0x23ca43bc99110ed 0x1faa5eec8cf134a 0x2e643f54bdf8e62))) (q (q (w 0x21ce4a6887297c3 0x25425f1c71f00b9 0x266446249519332 0xf6e47483da918b) (w 0x23d22aec55d0fd1 0x130c35648e9918a 0x2f9e15d807297cb 0x1fa45f4cba31289)) (q (w 0x1a2439886ae97d7 0x2fbe34486b097db 0x1cc45f8c6890d59 0x2fd659e893097e7) (w 0x2f8a5fbcb3d118d 0x1c743cf4be38e3a 0x8c0108b9e97f3 0x2ff65d88b8a97f7)))) (q (q (q (w 0x268c41f894f0d41 0x2fdc3eb4bff8fd6 0x300e5d1894e9803 0x1fa2454c98f1151) (w 0x20f44564c058e86 0x301e38187d2915b 0x251a604c7ad138d 0x26f2497c92f1332)) (q (w 0x2fec4e649bd8f5e 0x302e1e283a0939b 0x20ce032883310b9 0x21761bb82ed08f1) (w 0x16fa606c3dd064d 0x2eea607c023003e 0x156c2ae4bbb86ee 0x304638187d48abb))) (q (q (w 0x23b642c897111d9 0x275a609c065083e 0x20e44d54c099812 0x273260ac9550fd6) (w 0x2e3c4a749cd8d72 0x3066147832a982f 0x253a60dc40f0fd9 0x2e8c4ca4c1d934a)) (q (w 0x1fc2610c7d3183f 0x253c398883f1346 0x20e44aa86a09847 0x103c3f548399266) (w 0x244e4be891292ab 0x1e52612c20b047d 0x902613c79f0566 0xbb423d4c29857a)))))) (q (q (q (q (q (w 0x30b60ae8be29857 0xca2617c7a11715 0x17b43434c3187e6 0xe0c0d781149867) (w 0x1b742fb87a6986b 0x17de41f89651302 0x11fa4b2c61d16c5 0x2c2a5b1c17d0312)) (q (w 0xfd44b24c378c76 0x1c7c4b24c398fc6 0x153c25f4c3b9872 0x17742f58af6987b) (w 0x2b6c2ec8ad68bbb 0x189c39345dd8bba 0x2ed256dc55300ba 0x268c5a54bb587ee))) (q (q (w 0x30fe3eb8995107e 0x1a2c58f8749164d 0x18ac5f14c418d12 0x18a45da4c438fc6) (w 0x12fa622c80f1886 0x245a623c4970a86 0x144c5a949179322 0x17f409081250a32)) (q (w 0x3126125824f0bfe 0x1d1c42d894112e5 0x2ebc2db474780ca 0x254a4b9c4ad0d3a) (w 0x312e34e8b3f967e 0x2b418e4c4d895a 0x31461e787d6989f 0x11fa629c6f90fa5)))) (q (q (q (w 0x20944114c55876e 0x20965d8869c9047 0x16e262bc4ad0d39 0x211c02a4c59815a) (w 0x316e054831c908f 0x1b8436f85390a35 0x317617a83368a73 0x6745afcb5f00c9)) (q (w 0x209e4c9882698bf 0x1a2c630c6f30d39 0xcd45f088d298c7 0x1f52633c40f18cb) (w 0x12bc34e4c698df2 0x2d4a635c68b0df6 0x1ac2636c5a90b56 0x12ac34e4c6f83fa))) (q (q (w 0x31ce060832c98e3 0x1aba63ac3670905 0xf8c5104c778e76 0x2886202841508fe) (w 0x1db263cc58d0ee5 0x2cf44a94c7b8b1a 0x1a7a63ecc69167b 0x266c63fc83712a6)) (q (w 0x320e39d86ac9903 0x20fc642c94f0d3d 0x20f447c4c879346 0x28a247cc45b107b) (w 0x12b45d84c898f5a 0x20043f14c5798ae 0x2ef62058bbc9917 0x1a7a646c52f0c15))))) (q (q (q (q (w 0x321c3f44c8f8d16 0xdcc50f4c918e5e 0x1a2c3798c909927 0x325639787e89923) (w 0x16da64bc72b0d59 0xb443b74c99895a 0x32760cf866a9937 0x1e9a64fc3b70fad)) (q (w 0xe82650c83f1302 0x8043574ca38772 0x2e945c54ca58d12 0x257a653c1dd0636) (w 0x32ae4d48ca9931e 0x26a4469c98f11a5 0x103c60d8335195b 0x1abc5df8982995f))) (q (q (w 0xbd45dfc1fd0f4e 0x28a43d68a389963 0x32d62c686689967 0xc7a65bc1fd0d5d) (w 0x1bc434e4cb9815a 0x32f637886e69977 0x257c41b89a90fd1 0x32fe39887e8906f)) (q (w 0x2e22467cc1d119d 0x12742e34c1d83ba 0xe3406083929983 0x330e05d832c871b) (w 0x325a660c09f1981 0xbd418d4c978986 0x1cb434886ac998b 0x33260ee831a998f)))) (q (q (q (w 0x1f407083750229 0x2f0c4a34ccb80fe 0x333e33587d7199b 0x1f4c668cc1f0fd1) (w 0x335660f87d699a7 0x268c66bc9a512e9 0x260266cc76d1347 0x26063d3822516ea)) (q (w 0x20d641a89970fa5 0x256c41f89950fa5 0x2dd664f83ae907f 0xc6a66dc3c50fad) (w 0x2dec36f4c019802 0x171c24e869c96f7 0x5c09d8c8c99bb 0x252e4a6894a991b))) (q (q (w 0x1e6a5f4cbe90cd5 0x25843564cdf8e56 0x215c032496192fa 0x33863798c8e90af) (w 0xc72671c40b0fd5 0x1bb25d4c9351752 0x25f44bd4ce58a5a 0x2fcc65587ec92f7)) (q (w 0x1fa45cc898499cf 0x1a243988b998f4e 0x20403f8a2099d3 0x288464984809443) (w 0x2886040807f080a 0x324e2c6819f0ce1 0x13b2675c4050fd5 0x11e2276c58d095a))))))) (q (q (q (q (q (q (w 0x12b42df4ced8706 0x33c639586e899df 0x2362679c7030ed9 0x234c19b48d991f6) (w 0x244267bc99b19eb 0x20fc5f94911931e 0xd4467b483f8e06 0x33de20782f518a2)) (q (w 0x21c24b0c9611355 0x263c4a94871931e 0x33e641a897692a7 0x263c4984cfb8eda) (w 0x33f60e88b889263 0xc6a41cc8390b6d 0x305c34e4cff85ee 0x125c2974d018d5a))) (q (q (w 0x34165d2831a9a07 0x214a5b5cb6b130d 0x1a2c58d48539322 0x1ecc57f4d078d12) (w 0x1ca685c7a91a13 0x341460e4d0d941e 0x2dac5c24d0583ba 0xbd45484b6b895a)) (q (w 0x12b441c4d0f85ee 0x32662d38c989a23 0x24d45c2894d1311 0x2e1601c8be6926b) (w 0x2dca5f3c1fd16e5 0x139c3344b738d22 0x260e4c187a69a27 0x345617e84070669)))) (q (q (q (w 0x1a244b94d1786ae 0x34662a685a092e7 0x346e55a83bf1595 0xcac193815f018d) (w 0x1cb437a876c9a3b 0x16c1fe46f58b1a 0x189c02e4d1f80b2 0x18a402e4d218c4a)) (q (w 0x102c22c4d238c56 0x2c4c58c8ab105a2 0x2f844af4d2594ce 0x349e66c8b4a97c3) (w 0x110e222806d0885 0x111602c80570e49 0x1fac694c40b1525 0x10541d04d2b9696))) (q (q (w 0x257c3574d2d85fa 0x1a34258495f931e 0x241a697c69f0d4a 0x16c39149079322) (w 0x214c42047218e42 0x55c5b0472380ca 0x25da698c3b5075a 0x34ce3b787d51786)) (q (w 0x1e7269ac6890d5d 0x126a69bc8190b3e 0x335c4ad4d398a4e 0x335e3818d3292b7) (w 0x63a699c57f0a09 0x6ca69dc1a70272 0x34ca69ec17b02a6 0x1eb45734d338986))))) (q (q (q (q (w 0xeb26a0caef1a7f 0x1cec3f44d4384ca 0x10826a3c63b1a8b 0x1ccc39a806511da) (w 0x23b614183ac8843 0x352602285f10229 0x3226a5c1cb03dd 0x1f3a6a6c09902aa)) (q (w 0x1f8a6a7c6c90be2 0x264c4804d5187c6 0x354e13183ac9203 0x22ea481c98d1205) (w 0x2d6e169805516b6 0x1e72413c827000d 0x1e7a2a6c7970a9a 0x265c6084d558d0a))) (q (q (w 0x1e8434e49979332 0x1544a0884e9aaf 0x31e63818c78909f 0x356605483d70639) (w 0x10746adc6410fd9 0xaac15483349abb 0x35861eb87d69abf 0x1b9a6b1c28704d1)) (q (w 0x214c0324d658a42 0x359e12f83ac90a7 0x1726b4c7190fc5 0x1f8a6b5c7150e2e) (w 0x61c1d74c2d985a 0x1c0437f80549adb 0x21544c988490fa6 0x1c066b0873f00ca)))) (q (q (q (w 0x259a0a9c15308f9 0x263c46348499332 0x45a463c31b10ab 0x25f44b54967808a) (w 0x35be12f86ec92d7 0x1b9a6b8c5290af9 0x1e7a6b9c5290eb2 0x1e726bac7970ade)) (q (w 0x120a6bbc57b0ada 0x1c4c3f14d798352 0x35f632886869af7 0x120a6bfc9a30fd5) (w 0x14126c0c3e3185a 0x14a43764d838b26 0x361e02281149b0b 0x116a6c0c80f1b01))) (q (q (w 0xbca6c4c19f06be 0x7a413442f38502 0xac6234d8b83ca 0x340e2a18d02988f) (w 0x34f26a6c0271a99 0xa40f64d3d80fe 0x7ae01481ea83db 0x13020f7c02903dd)) (q (w 0xac25d44c18056 0x12fe01584be8977 0x86a10bc039042d 0x1fc0da421b8072) (w 0x7c601481f0836b 0x3c2065c0270195 0xe410c40f1806e 0x3b601b80ec8433)))))) (q (q (q (q (q (w 0x3aa077c03701dd 0xdc07440eb806e 0x6ce03f81b281d3 0x1225c1c26f1705) (w 0x1fc0db4049806a 0x11e01a8046836f 0xbba0d8c07f0361 0x20417842ef8102)) (q (w 0x32601380c885e3 0x312063c027018d 0x20c2d14027804e 0x168e04185a4818b) (w 0x12a2d0c0830b41 0xac25e404b806a 0x137601d84dc897b 0x137a270c03b09c1))) (q (q (w 0xec27144df8076 0xae0158c3c89c7 0x34622d2c5e11995 0x20417940838106) (w 0xbce1bd8c0c8103 0x352a2f0c80b1aa1 0x7c0584c3d8506 0x10e00e80428163)) (q (w 0x16422c7c07b0b1d 0x7401f459180f6 0x10600e8040807f 0x1332258c0230961) (w 0xcc26544cd8066 0x82601882088997 0x81a102c0310409 0xbc06a42078062)))) (q (q (q (w 0x78601081e081ab 0x2ca169c07905a5 0x1dc0d040b3803e 0xb6603c82d88343) (w 0xb5a16ac07905a9 0xbc06942d780f2 0x332e1c48d4881a7 0x30ea68cc3891a9d)) (q (w 0x1fc6164c3b901e 0x2d160188b4480ff 0x1082616c6891a01 0x1a2c5b544218e62) (w 0x20ae41580069a03 0x1a416c82d000d 0x20c4003482f905e 0x20c64268054800f))) (q (q (w 0x152425c84b00a9 0x2164032405590a2 0x19642d8064909b 0x542428c88102a1) (w 0x22140a848599106 0x54643f815090b7 0x71a43fc88f038d 0x224c0e34881912e)) (q (w 0x221644881c69107 0xc1a0e3c895038d 0x23f424943079182 0x14fe490853e8927) (w 0x1e9a2d8c92b0b61 0x26143d3488f930e 0x224e4c487a69123 0x71a3d3c98b0f4d))))) (q (q (q (q (w 0x25f429f41c792fa 0x22564a6893e8a7f 0x21d242cc94d10b1 0x23ec473487591f6) (w 0x216e47d885a912f 0x24e2440c8fb1101 0x269443f48c1934a 0x237e4cc88de90ff)) (q (w 0x542473c9991275 0x266444241519332 0x124e4cc8492910b 0x220a47dc9991305) (w 0x263c4484883931e 0x22be4c888ae9123 0x226a430c99310c1 0x264c458489b9326))) (q (q (w 0x23f64c989189163 0x218a422c98d1089 0x26344354863931a 0x22764c6889c90d7) (w 0xc1a415c98d1055 0x25c44164307931a 0x20c64b88830905b 0x2472426c9711099)) (q (w 0x250441749199282 0x1964a08064905f 0x1a433c8f110cd 0x23c402a400791e2) (w 0xde01b801a80ab 0x6a035c06b0035 0xe400d4035806a 0xee01d801a8073)))) (q (q (q (w 0x6a033c0670035 0x278c00d406980d2 0x24764f7801a91e3 0x6a490c9e70035) (w 0x279400d492b9406 0x24ee4f4801a9273 0x6a49fca070035 0x283c00d4941942e)) (q (w 0x25c64ff801a929b 0x6a4beca130035 0x27cc00d498393da 0x261e4fc801a930b) (w 0x1ca00dca0b0035 0x44039400f801e 0x4e00980728023 0xfa021c02d0085))) (q (q (w 0xb4020403f805a 0x10e03a80428083 0x10201fc075007d 0x94024404180ea) (w 0x11e01280468093 0x202025c0250095 0xa461e4073855a 0x9601280348053)) (q (w 0x2f5201ac9b511e1 0x270448e40818846 0x24764dc892091e3 0x24e2490c9cf1255) (w 0x26ec49d492b936e 0x24ee4e8893e9273 0x253249fc9df1281 0x272c4b8494193b2)))))))) (q (q (q (q (q (q (q (w 0x25c64ed897c929b 0x26124bec9bf1305 0x27244c34983938a 0x6e4ea801a930b) (w 0x1bba4c3c1db1711 0x126a4c4c6e7050e 0xd5c22c498b8a56 0xd74664498d880e)) (q (w 0xa3c0f5498f85ee 0x2ec4c8c32b0652 0x18644c4805c9327 0x7745c849998c0a) (w 0x26d65fb87d4934b 0x26de1e28703134a 0x1ba24c9c0151325 0x18544cc49b98502))) (q (q (w 0x5842e349999966 0x2ae44db8a8a9377 0xd5c52149c194de 0xd6451f49cb86c6) (w 0x23524e5c9cb14b6 0x1f402549d1838e 0x1f625a85048097 0x1b9a075c18b01d5)) (q (w 0x19824eac77b0f06 0x19824edc06b00ce 0x15ec3b189df80da 0x279620a87ec93c7) (w 0x279e38186f91649 0x2a424f4c68b0d39 0x1a724f6caab1836 0x27ce68389ef8df2)))) (q (q (q (w 0x1b724fcc9e91655 0x1be459549ff8e5a 0x279469449f993f2 0x10545494a038fda) (w 0x280c4f64a078816 0x282e3488c7693db 0x99a507c19f0cd9 0x1c42b986ef1312)) (q (w 0x284e6b586e68ae7 0x285e1328d6b0dd1 0x2a9455c89e51669 0x30f637c8aa097ab) (w 0x31de06183f10651 0x34a62c5858516bd 0x11626a4c2651a61 0x142a6a5c407077e))) (q (q (w 0xcd26a7c56d0aee 0x18ec57a4d8d85fa 0x263a6c7cb0315ee 0xe5c2ff498f8772) (w 0x364e47e851c9b23 0x263a6cac68f1685 0x14725ebc40b17ae 0x32842fe868d0d16)) (q (w 0x33fc29988c31182 0x11f447e83b7176a 0x19ac2ae81911682 0x105c20c82f70cd2) (w 0x364467f4d978fda 0x25244a3885511ce 0x24f26c8c7ed1b2e 0x52c2ff85b91262))))) (q (q (q (q (w 0x213444681a1028a 0x169c334866b0aba 0x366644381a09b2f 0x2be26cac68d1b29) (w 0x1a245df4d9b8d12 0x367e25785b69b3b 0x29c1e08823108e 0x33fc346868f015e)) (q (w 0x2e9c46288fb063e 0x1eac57c4da185ee 0x23ec6d2c6891b47 0xd846c84da785ee) (w 0x106420b83731b2e 0x269c4f287ed1532 0x2f5c5618da7128e 0x28a451389f715ee))) (q (q (w 0x169c4e48b031602 0x1c4864d9183ba 0x684418888c9b53 0x36b63d78a9c9b57) (w 0x269a6c8cd8f1b21 0x36c64f28daf91f6 0x269c4f287af14b5 0x36d63d58a689b67)) (q (w 0x29cc6d988fb0d12 0x363c57a85a71b22 0x21ac42b4d9185ee 0x36de3d78a969b67) (w 0x364653f8d9115cd 0x5a40478145024d 0x1ea46c88aae9b73 0x369c4d34d9195fe)))) (q (q (q (w 0x2bd453f87ed0b4e 0x369e5738d8f1606 0x2bfa6ddc2f711f5 0x2bfa6d3caaf1b4e) (w 0x36442028da70f52 0x1c645da87e29b23 0x36f631586291b4f 0x36fe03d80770cdd)) (q (w 0x2d4a6e0c8631095 0x1ebc2214dc3824a 0x371e3d78a989b8b 0x3d43354dc993ca) (w 0xf0c411885f0166 0xcdc67f831f03ea 0x2a6420a8353066a 0x252c2d785ad0f5e))) (q (q (w 0x26b442a88d31122 0x2bec3458dc91352 0x77417b8ac31b7a 0x2bd453f8af717ae) (w 0x29944e38a2913ee 0x363c4e48b031602 0x36f45934dc98b66 0x2d7a6e5c9d91472)) (q (w 0x2bfa6e6c419082e 0x36461ca8d911b92 0x2e626e4c9a70fd1 0xcda5ccc6910e76) (w 0x218c43d4dcf882a 0x374e09480b31ba3 0x11626eac3870f9d 0x36326ebc2d106ba)))))) (q (q (q (q (q (w 0x10541a981fd195a 0x20f44d74dd993ca 0x37760b1862e9bb7 0x377e3988beb1969) (w 0x282a6f0c94b0cd1 0x76418d4de383fa 0x2b3a6f3c3c11bcb 0xb4422c4de99b96)) (q (w 0x29bc6eb8b2c9bd7 0x37be2c386689bdb 0x23ea6f8c1a10ce1 0x37d634b8df38b5a) (w 0x23143508cc1063d 0x1eb459a4cc192a2 0x33026fccd911bef 0x31145964dfb83ba))) (q (q (w 0x1eb44ec8a39159e 0x32460ee8c9117ae 0x37f631d87ad1615 0x1eb45994c919922) (w 0x37e46c88c911bff 0x38063d68a6e9923 0x3642648cd911922 0x1eb46f44e039c02)) (q (w 0x37a66fe8dff17ae 0x37fe388805512dd 0x36446488de91c05 0x16bc4154c919bf2) (w 0x37e63d68a8a9bd3 0x2c52648cd911922 0x32466c88c910f5a 0x208a701c0e10221)))) (q (q (q (w 0x1472702c5a90b56 0x68433685350aae 0x209c0038889123e 0x12445eb868b0d1e) (w 0x17f409081250246 0x2244248cc590bfe 0x283458585a70c76 0xbdc3d68aef13ae)) (q (w 0x269c47389a91262 0x3162444c9ad1296 0xd845d6c0ad175a 0x17fc1cb831c9c0f) (w 0x24b449b88c1119a 0xbdc1b080ad18b2 0x1eec5ea43978b4e 0xc7a704c3950f5a))) (q (q (w 0x130c5f94e0b974a 0x383e5e0898e9c1b 0x3822708c7311695 0x1242444c8891bfa) (w 0x24c444888e71296 0x12464d489a7135a 0x16d63d085b50d41 0xbdc6f34dfd863e)) (q (w 0x36444448e009bcf 0x7746d048899922 0x36444448df69923 0x37de44b89ae9113) (w 0x3642704c72f1695 0x37e44448b150f5a 0x18746d348899b22 0x2246e94d918c36))))) (q (q (q (q (w 0x2f661528bd89b4f 0x2a9a6e9c6171a7d 0x1eb45804df98f5e 0x374e4448dd31c27) (w 0x1a9270ac1dd19fd 0x6843364e1783ba 0x1c142c5876c9c33 0x387630b8aee9c37)) (q (w 0x4a270fc03d09e5 0x22c412983a50112 0x51c1d04e2190f2 0x3c01c4e23863a) (w 0x38745994e258026 0xc726e9c8891ba6 0xbdc1e18e1d815e 0x38a63d68a649c4f))) (q (q (w 0x38ae1dc819708b5 0xc72716c25d0dd1 0x23a60568d8911d2 0x38be2d486971121) (w 0x2b2c34581dd0d3d 0x1bc430e89c50e32 0x1db41638d289c63 0x36ac33542c78ede)) (q (w 0x254c35284af1b7e 0x1bc44d6894b1352 0x1f8c0ee831f015a 0x215471382f71736) (w 0x38a43f489a917ae 0x38cc1db8e149c67 0x38a43f489a910aa 0x38ce0b783369c2b)))) (q (q (q (w 0x368634f87a11b41 0x33fc1db87e30de2 0x385402f806103ba 0x254c42a8b9b1bce) (w 0xbdc3f489a9134e 0x1eb44e4405f9c52 0xfd4659896500c3 0x77471449c98fc6)) (q (w 0x281451982c69c2b 0x1bc461d8719164a 0x26c44d98da0858f 0x269c34f868b058e) (w 0x389c5cd89ab12f6 0x38c430e82f71bce 0x1bc41dc8cb312a6 0x215467f83b70fc6))) (q (q (w 0x1ebc69542c79352 0xe1c1b98a429363 0x28163d789be9367 0x11ec1468a3392ca) (w 0xc7c1db80ad1366 0x3526d0c2f719fe 0x3e442685ab10da 0x27ac50e80ad1c0e)) (q (w 0x11fc1b989b30322 0x1f844b2828d08f6 0x26ce3458afa81ab 0x21cc50280d51391) (w 0xbdc4e48da11196 0x101420b89b11442 0x385416387eb1696 0x38a402f86410c7e))))))) (q (q (q (q (q (q (w 0x2b2c3978acc80bf 0xb1e3d68afc81ab 0x21ce0948b9304a5 0x230c5d187af13d9) (w 0xe543f183b719fe 0x33fc1dc8e309363 0x352510c95310aa 0x3564e28be30e32)) (q (w 0x2b225c9c4ad0d49 0x187406a4da18f56 0x28844d487ed0816 0x32cc71481dd1362) (w 0x16842b5860a9363 0x381e3cb879b0d86 0x385622c82d1058d 0x2b3439786e91595))) (q (q (w 0x464703872b1c2a 0xa1446e88f50742 0xff446188c50516 0xedc68f861d19fe) (w 0xe5439582f70fc6 0x2f8c3d589ce9a3f 0x3541dc8d051c2a 0x23dc37882f70c3a)) (q (w 0x18e43f38d1f1442 0x17c0ee8cb31362 0x1eb457d40d59c52 0x1c64163872f1363) (w 0x18430e8c3b1443 0x17c06a89c91912 0x3563d78a9280bf 0x1f8c1fa8cb31465)))) (q (q (q (w 0x1c643d78aa09393 0x187434f868b140a 0x16945144a058de2 0x11ea2d2ca1f1432) (w 0x1843f08965051a 0x253c5d187eb080a 0x27242d281dd140a 0x27261b08353069e)) (q (w 0x18461d8a211871 0x35430e89c90b4a 0x17c1a9835d06c2 0x38bc129405f9c52) (w 0x21ec43e882b116a 0x29c0948a0d01ab 0x33fc18e82c5037a 0x38ac22c83a1073e))) (q (q (w 0x269c46f840b0772 0xbdc5cd89af107a 0x26a442a8de71c4e 0x157433445a5959e) (w 0x28162058ace9393 0x28862fa85a50fda 0x237c1d08bd9073d 0x357c6d980d29453)) (q (w 0x28a44684a33866e 0x29c5068a371466 0x28a617b8e27063a 0xcdc519808f0741) (w 0x28a44618b4f11ba 0x28a617b8a0d146e 0x28a4644c7bb1549 0x288431f864115fe))))) (q (q (q (q (w 0x17c53785a50fd6 0x102c1dc88e90bea 0x128c2db45a585ee 0x169456744a38b52) (w 0x12bc2df45a580be 0x3242510c853108e 0x269c4a988551bfa 0x28344eb82f71352)) (q (w 0x16d46484d1f946e 0x28dc50689d712a2 0xa7c15482209923 0x23445198c888553) (w 0xc7c05380ad1922 0x2bfc51b8a0d05ee 0x12b461785b69923 0x28e44ec8c38985f))) (q (q (w 0x30743db8b1e9b67 0x2da457f8db30de2 0x18fc3208c911192 0x77468f87ed0fd6) (w 0x347e3dd8afe9923 0x1a2c5934db3954a 0x385620a8db29c0f 0x17c2d28a6f1922)) (q (w 0x32463dc8b1e8b4b 0x17c718c3531b65 0x17e02f8a6f0b4a 0x32122d2c1290741) (w 0x1ebc5544c859942 0x38de3d68b029c6b 0x101c5544e39966a 0xee44744e3b95a6)))) (q (q (q (w 0x222402f8e3891d3 0x384c599405f9ba6 0x374e3d78b329113 0x20ec4648b69185d) (w 0x16ac4134e3d9196 0x390662c8e3f8b52 0x2bda02fc05f1111 0x191a721cb150f5a)) (q (w 0x390a323c8331286 0x1a3c414405f80be 0x211c25188269053 0x391605580fa9287) (w 0x2a2c723c7ad14fd 0x2d0202fc05f1c93 0x27224a1c8531286 0x1eb46e349c98c7e))) (q (q (w 0x393642a89a49c97 0x38fa727ccdb1336 0x1a246534e5183ae 0x39565b7888e9ca7) (w 0x395e2d580a70b71 0x389c18e80a70251 0x1eb44fb4e5985ee 0x397605783209cb7)) (q (w 0x2e744614e5f83ba 0x398643b8846973b 0x4a4731c0a70641 0x1b6c129804f03b2) (w 0x23741d0839f038a 0x266c4ca88551122 0xd4c6d64e6585ee 0x399e20a8c889b5b)))))) (q (q (q (q (q (w 0x2d4a734c87d0251 0x39ae67f8de703a6 0x22444886db0749 0x219471080b3011a) (w 0x27aa736c84d1682 0x1eac54f4e6f8f5e 0x17a45264e718f5e 0x1a5c36e45d38ba6)) (q (w 0x2d7471085110dfe 0x1f9c42b8b411056 0x106417b83c50c7e 0x1ebc50e4511882e) (w 0x7660ec83208d2f 0x2ca37fc73b163d 0x213473688650006 0x39ce0ee83209cdb))) (q (q (w 0x39d65ae89c91681 0x39de52d87af14dd 0x2f626e0cdc10165 0xe841cf87eb0142) (w 0x215446e8ba3063a 0xf1466d899b132a 0x39e631f864105ee 0x35666b08bf71ab1)) (q (w 0x265442a88dd1c45 0xbdc1e28d611336 0x39ee3d68a269c47 0x250273ece4b1b65) (w 0xd4c73e4e7f8022 0x38045324e819c9e 0x2476008891c9c03 0x17e02f8e811c01)))) (q (q (q (w 0x5be0b7808f0251 0x2aa4740c7af1669 0x27840034e8386a6 0x278628e891f00aa) (w 0x336c742cc1f0fd9 0x3662744c63b1d0f 0x272433588530296 0x268466d4d999b7e)) (q (w 0x105473b4e8b919a 0x3a0c7278a729cef 0x4c00889389d07 0x116a49cca1b001e) (w 0x3a361df8a1b833e 0x2242747c5410b41 0x4941cd85631b2a 0x265446085ff0bfa))) (q (q (w 0x1c3c3ea439b9336 0x2d7a748c3c71b2b 0x19a44e483c70a76 0x105c20c87d70fa6) (w 0x17c5454e938fda 0x3a5e2058e8c9d2b 0x261a6e7c2fd1b9d 0x391c74a49878e1e)) (q (w 0x105c5a0405f80be 0x1d0c6524e958832 0x37c66948df09d33 0x1ba2500c7b91401) (w 0x1cc46484e9b848a 0x3246567880f165a 0x252274ec26d12c9 0x1d433880fb10e2))))) (q (q (q (q (w 0x288203ac07b00ee 0x77418f88cb1076 0x2b403a89d705ee 0xe7a465ca0d06c2) (w 0x50c1e187191d36 0xbdc3978b271196 0x190431f8e9d0e56 0x232e4ec8a3911c2)) (q (w 0x250a474c2f711d1 0x379c713831f03a6 0x232c49888551cae 0x2b3c4078b2d0e72) (w 0xf0c62d48cb91d2 0x395c5194c5b85ee 0x19c44a4893111a6 0x214c69488870342))) (q (q (w 0x2b3c4078b2d0e72 0x28a41dc83c30782 0x2a9420a83531696 0xbdc59989d7141a) (w 0x28dc31f86410bea 0x232c5a5488795de 0x275c5068aa5082a 0xbdc05680751666)) (q (w 0x2bbc1b0863f0c82 0x347c5ea8a6f110e 0x289a443c05f072a 0x22c412948cb8f76) (w 0x122c29b851c9453 0x224447385b70bfa 0x365c4a489471262 0x3a546cbc8fd0b4e)))) (q (q (q (w 0x203c5968c950e6e 0x2c2c5068a37159e 0x10643f482f71666 0x2bbc3f6840b082e) (w 0x1fb41cb8b0a9d37 0x30dc5378e9b15de 0x2f62443c05f110e 0xe841cf80a702e6)) (q (w 0x2c525ecc2f7063a 0x1eec57e4887910e 0x1eec5614c379546 0x27aa74eca931d37) (w 0x1eec5034e9f8f76 0x9e41694ea19586 0x23d2751c76d0ee2 0xee46c483a111be))) (q (q (w 0x185c5854ea585ee 0x3aa631d8b331d4f 0x2640134887910e 0x143c3734eab82aa) (w 0x3abe0ee82249d5b 0x3ac60d0884d1119 0x2f5270ccd291c31 0x1fa42058b331922)) (q (w 0x17c1ca88870fda 0x2f5609085fe910f 0x2bfa443c8871629 0x376458f8c918f6e) (w 0x3ace5378d1f154a 0x362620583b91b11 0x3ad64d6894b1969 0x250a754cea91d65))))))))) (q (q (q (q (q (q (q (q (w 0xcd40fa81f91cae 0x234c49882f7082a 0x190442a8e271bce 0x28344eb8c890c7e) (w 0x26a47598aff146e 0x221c7548a6f15de 0x7e658a8a6f1c62 0x1fb2443ce4f14dd)) (q (w 0x38c444349439c2a 0x12ea0fcc1f914de 0x2b2227ac49509ea 0x281a443c7310f72) (w 0xf040ec4e158f5e 0x185c70941d985ee 0x28409443c183f2 0x215443e8c5b063a))) (q (q (w 0x3a9439c88f7109a 0x2b1458483b91b12 0x18ec32089fb1456 0xbdc3f687eb17b6) (w 0xd84403880b1c2a 0x36243db8ac29d4b 0x3302754c9af107a 0x3aa456481dd0d12)) (q (w 0x36244d3836105ee 0x3aa62f289af107a 0x2b347548eb5157d 0x20f46c48ac50c76) (w 0x201c4058ea5135e 0x1fb2752c05f03f2 0x3a6c4f64ea98816 0x202c1ca8ac50c76)))) (q (q (q (w 0x363a74dc05f03f2 0x102c3f68eb38f5a 0x94a74dc1f91d36 0x217c45788231bea) (w 0xb1404481d30166 0xe841cf8de7033a 0x116c22c831d19fe 0x2b3420583b906ba)) (q (w 0xbdc5848a0913a6 0x1a244484df591be 0x2a4c6ec8da09d6b 0x202c562863b0f5e) (w 0x102c1dc8dd69b43 0x20f46fa8da11baf 0x26a44d389af10aa 0x202c4038ea51d36))) (q (q (w 0x36862d981f900be 0x1eac5908dd91bf1 0x3684586863b1beb 0x2be21e0c1f90782) (w 0x102c4434b0d8f5a 0xe543f687e913da 0x36863d68ac2910f 0x2240a381d310e5)) (q (w 0xc7467f83a1073e 0x23d442a88df1bce 0x116439c872f11ee 0xee41ae82d10fd6) (w 0x221c3208da10816 0x221e2fa82f7058e 0x2240e980d51cb1 0xe841cf8de7058a))))) (q (q (q (q (w 0x38ac22c831d19fe 0x2b3420583b906ba 0xbdc5768a0913a6 0x242426540d590aa) (w 0x3546eb8da0858b 0x269c4d788df107a 0x3562fa88871352 0x2c24566863b17ad)) (q (w 0x1cdc6cb8b40910f 0x325420c8417072e 0x288c17b87ed0fd2 0x169c248863b13e2) (w 0x2b144e189f10c76 0x2d021cbc2f71582 0x1cbc4fd8a2b1c42 0x74c0b9863b0e72))) (q (q (w 0x1fb43f58bdb028e 0xc7467f8de70742 0x23cc42a88df1746 0xb4422c88f711ea) (w 0xe5c20583b906ba 0x202c40380d5110e 0x17c1e08e1305ee 0x3560fc8e2903f2)) (q (w 0x2a8a1cbc35f11d1 0x12464f283c18f5e 0x17c40a8361136e 0x336a443c1f901aa) (w 0x270e4d388e99786 0x3042443c0d5110e 0x3ac433549d3878a 0xe940e9825293f7)))) (q (q (q (w 0xbdc0a581450642 0x27ec3358a2b809e 0x10641e28e951162 0x1ee45184c11882e) (w 0x23744a58c11143a 0x266c4ca899f10aa 0x325439b873113a6 0x1fa440a844d0922)) (q (w 0x279473789e50fda 0x28c603d8d288923 0x35444389c30921 0x301a248c1f900be) (w 0x270e4d388879786 0x1442603ce9f13ed 0x26da288c0a103a6 0x304640a82c706c2))) (q (q (w 0xc82465c8cb1439 0x2be2694c01f0042 0x2a7a6cbc7ab183a 0x365c3dd87ab183a) (w 0x336c4cd89530e06 0x94a61bc415186e 0x365e001808903b2 0x51c12981d30641)) (q (w 0x21f46cb8129009e 0x1cbc032884d116e 0xe841cf87eb0e72 0x265442a88dd1746) (w 0x232c6038cdb1336 0x190431d83c505ee 0x2f140b748cb8c7e 0xcdc1d0808901a6)))))) (q (q (q (q (q (w 0x215446988dd063a 0x336c711899b132a 0x30dc16388cb06a6 0x20541e282f71822) (w 0x17c24886410c76 0x3a1a248c1f901aa 0x258460248cb9c2a 0x3a824b0c743098e)) (q (w 0x27c473c4bc58816 0x268441e8e8d1446 0xbdc1b08d590c76 0xd4c74e4c0799b6) (w 0x369c1d04c1186ba 0x265442a88dd063a 0x30447118cdb1336 0x18ec3208bc5180e))) (q (q (w 0xbdc2d984911196 0x124606a83c503f2 0x34ba465c3611c9d 0x28ac336876903ba) (w 0x223470c8cb500a2 0x3a5442688b11202 0x10645768c950e6e 0xbdc694840b082e)) (q (w 0x27244fd47698fd2 0x397c20584170832 0x215446e89530ed2 0x2e8c17b83c51336) (w 0x267c4a58dbf132a 0x36640ec476999b6 0x102c20b84190ed2 0x26545d1899b10aa)))) (q (q (q (w 0x76666d899f1296 0x28244f58bf31401 0x32a420a81d90066 0x7664658cdb1336) (w 0x2e4418e8de70a21 0x21544b588dd1a52 0x336c4cd899d132a 0xd846ac863b078a)) (q (w 0x2b403a451185ee 0x2fdc18e4075944a 0x27d40568cdb0ed3 0xbdc1b080750a22) (w 0x102c6f84075878a 0x2154694899f1296 0x105c426888d1336 0xf1420c80af0c7e))) (q (q (w 0x16da288c2f719b6 0x38fc41588910916 0x4a41d285110492 0x21e473980a7015e) (w 0x105c20c8e9510ae 0x265446e89310c7e 0x336c4cd88551a52 0x18ec1e082f7078a)) (q (w 0x36dc34b8e6f082a 0x105440a81d900ea 0x7661b08c4e80eb 0x397203ac0751c29) (w 0x16ac71f812903a6 0x2d0445b887d1cca 0x21546948065109a 0xe7c15283a11336))))) (q (q (q (q (w 0x92617b899511ba 0xbc018833d1cdd 0xbc73d8248805f 0x26544698ba30fd6) (w 0x18fc69f8cdb1336 0xf1417b8e870c82 0x17c24880751d12 0x269a017c0d503f2)) (q (w 0x2f0c4684075932e 0xbc71481f881ab 0x2d043978a28805f 0x1fac0e98173054a) (w 0xe7c3f681d397b6 0x2e8c6f38cff0742 0x23d4479885511be 0xee41ae8d2511ee))) (q (q (w 0x201c5638b130816 0x27f417b83951016 0x20a2124ca67145a 0x1fb2248c1dd1cc6) (w 0x36b44db407580ea 0x92458b8a671626 0x1446017805f03f2 0x336c4cd8855131d)) (q (w 0x2c5c2888815158e 0x7e40178a670492 0x674335402f80be 0x9262d385b683f3) (w 0x14462c5853d0ed9 0x38d234bc02f1669 0x263c46288f5131a 0x201c59882d10772)))) (q (q (q (w 0x1a5c539880b15a6 0x17e017805f166e 0x17a34bcccd0cd9 0xbe0178a731d06) (w 0x12ea02fc40b1435 0x1aba465c4970a86 0x36324c6c69503ee 0xbc545499783fa)) (q (w 0xd8c0cf845e93d7 0x26a46548bf293f7 0xbc72389ea9403 0x27ae66687d2805f) (w 0x1c2c3ea4a1b8cd2 0x28ae1e487d6944b 0x2cca533c3631d2d 0xee46f64b139022))) (q (q (w 0x263c5624bc5959e 0x2fde4c78ac0958b 0xe7a603c3b91bd5 0x379c67f83a103a6) (w 0x23cc42a88df1746 0x2b3a0e9c8f711ea 0x23d45e248f3931e 0x23ce50288f3118a)) (q (w 0x1fb2502c02f1626 0x2c4e2058c071bb6 0x2f1625787051c2d 0x304617b83c31cb9) (w 0x23ea627c0551251 0xa6c16b4ccd8d22 0x1faa692c229044a 0xfd46904d2f8e5e))))))) (q (q (q (q (q (q (w 0x1bcc6424d599ad2 0x169c6ac8b270d16 0x1844585862115de 0x28e4599862703ba) (w 0xbdc0178b2d13b2 0x318a479c8f3140a 0x1ce43f54a05895a 0x1dc26cbc4171473)) (q (w 0x223a6ccc07b00f2 0x2f144148da796d2 0x389c18f8b5d014e 0x36b60ee82f71bce) (w 0x32520e9c1d3180d 0x375e6318db79806 0x29ba6acc6271ab1 0x1cc458d48f391e6))) (q (q (w 0x26fa6f3c7e9192a 0x2a824e7c9cf1bb2 0x1a7c3798b1b1bb2 0x379c68389a912a6) (w 0x1ebc0ee89cf1ab2 0x273e40b87ab1966 0x33826eccbab0b75 0x273c6fa4ce183ba)) (q (w 0x273e479802f058e 0x2c4a6f5cbd71599 0x189c6b44b1386ba 0x338467f8acb076e) (w 0x26a41a9895310aa 0x7743d789ed1526 0x271440483951966 0x2b424e2cdeb1626)))) (q (q (q (w 0x273c4e28b2f1626 0x2a6a4e2c8f3005e 0x17dc4a749cf8c22 0x1cbc34586f319c2) (w 0x26fc4e78d591542 0x1846ac45f79966 0x18640b8cb31362 0x1ebc2fb8b4b0e5e)) (q (w 0x1822fbc2f7102e 0x17dc4d4895319c2 0x28a2030ce13058e 0x32845a086db038a) (w 0x11642fc82a50596 0x23d41cf83a10fd6 0x230c46288dd1746 0x2c243218645131e))) (q (q (w 0x28d450482f70c22 0x2b341ae83b90816 0x26a467a8a928597 0x29c0698d970f5e) (w 0x21a45a08e95015a 0x27c40ee8dad063e 0x263c17b8b9b1446 0x19143108bf70b4e)) (q (w 0x392a2fbcac50c86 0x102c60346db86a6 0x17dc46288f51b42 0xb2e16586110db6) (w 0x102c1dc835d03a5 0x284451d8b2f15a2 0xbc4e280610596 0x224a030c8f305ee))))) (q (q (q (q (w 0x18471441d39076 0xdc4701406191e6 0x17de1ca89c08597 0x17f236dc8971341) (w 0x2cb2479c9951182 0x17de0308e310bee 0xf024d8c4150781 0x26a472683c186a6)) (q (w 0x88a4d8c9b10fda 0xb34258877309d6 0x28c1048e6d00a6 0x215c48088291142) (w 0xc8469488a91682 0x1a3c70b885505ee 0x254c0ee869f0d1a 0x23744ce897b0736))) (q (q (w 0x215417b8d29132a 0x254c0ee869f0f42 0x1e43b942099336 0x1c0c737820900f6) (w 0x105c20a8419078a 0x26744bd89b706c2 0x2e8c3f487370e62 0x124434f4209932a)) (q (w 0x10645a081dd0e06 0x21546948953082e 0x1cdc17b83c51336 0x8244ca8ba30fd2) (w 0x8264d88e5b13a6 0x1ec03c87030ee5 0x274c4ce897b0412 0xf144d880751362)))) (q (q (q (w 0x8261e08e4e80eb 0x3662111c12110b1 0x2d0a1cdc7311afe 0x71434681730112) (w 0x1a7c190839f0742 0x26544a9885511ba 0x77438187d51336 0x23a44d38d9717b6)) (q (w 0x71673783c505ee 0x26f40e2839b1ce1 0x82461b89b706a6 0x1d603085f700ea) (w 0x7160de827104a5 0x269c3f587311b69 0x29b473b8a6f11d2 0x1e6a030c06100ea))) (q (q (w 0x169c2ff420985d6 0xe6e3218c0484e3 0xf060088013006d 0x2e1a20bc69116b1) (w 0x5e45a0449198ee 0x60c07444eb8aca 0x17de1bc8c0c81d3 0x1dce18e8bab0b71)) (q (w 0xa745f6895b0edd 0x21663988703054e 0x1c0c3b684e71895 0x33e2273c7310d12) (w 0x28da273c4e70e06 0x132a480ca270f5a 0x312c2b2895b890e 0x1c0c6cc8833121a)))))) (q (q (q (q (q (w 0x1fac42c81790d12 0x1fa42b284e70066 0x1c0c67c87311386 0xbe447d44e7907e) (w 0xf546ca483f8d1e 0x26c60eb8b5090b3 0x28bc008800f1299 0x26de6d3869c929b)) (q (w 0xc6a4dec5370961 0x215434f89bf8f46 0x25444bb49c192a6 0x1a744e2cc9b1387) (w 0x27024e7c68b0e5e 0x274e1e7835d03ba 0xebc1d982b71ac5 0xa840df825093e3))) (q (q (w 0xcd40ba84209413 0x2e3c5a786af0672 0x34140fe894f079e 0x108617a8689183a) (w 0x288e1d782850769 0x1a72514c8fb11a1 0x138a517c99b12a6 0x167c2854a35892a)) (q (w 0x2b162d38c589537 0x2c4e2038a29066d 0x1f8c1fc83fb1719 0xfe41fd805c96a3) (w 0x2e1e361850c96b3 0x1c9a5c6c3b70659 0xca25cdc05900ae 0x2fde1c08bab8182)))) (q (q (q (w 0x2652603c1df191d 0x129c5a94c379942 0x24bc3354c8f895e 0x33d638986e6925f) (w 0xc7267cc99b0fa9 0x1a3c5a949b5936a 0x2ea42df4d298d1a 0xc7c3d08dd89753)) (q (w 0x35fe0ee84ad1716 0x36560ee8e3d063d 0x365e346868f1045 0x1bc4161857f19bd) (w 0x1a7411384f30d5e 0x2544455891316de 0x7f46c688d111aa 0x22640f04cdf8d12))) (q (q (w 0x61c1d84da79c0a 0x1a6c2df4dad831a 0x1a642db4db5863e 0x2f0c3e98ba711f6) (w 0x376620783348d33 0xd326f5c2630dd1 0x356a6f6c2110856 0x10247154d5b8832)) (q (w 0x37c61ee83ac8813 0xf626fac3e30759 0x146a1ecc83111d6 0x1eb44ec48eb8912) (w 0x340058009130a 0x2e3d689848013 0xeba006c80f1855 0x1fb42ff84050232))))) (q (q (q (q (w 0x34419b49d98c76 0xf545124c2b883a 0xcdc0bb87ec944b 0x1cfc4294df9883a) (w 0x205436187ce9c07 0x36560568d949c2b 0x215470cc99b18a1 0x2b4711c31d1c43)) (q (w 0x13aa718c3cf1c57 0x129c4154e35904e 0x5f60be80f09c7b 0xeca70ec3cd1c39) (w 0xf3c22c4e4784d2 0x1122727c21f1c9b 0x1eb44a04e59857e 0x15943564e5d930a))) (q (q (w 0x398e2ea85c69cbf 0xf2c18d827508b1 0xf2e1e58de49ccb 0x16e26f2c58d0ee1) (w 0xfa41964e6d8b4e 0x1dae3b584609cdf 0x39ce338855b0b1d 0x23ea2c8c5590b21)) (q (w 0x23d273bc3010b56 0x5b43f64e799786 0x1d34373416d82d6 0x104c5af4e7b8a52) (w 0x38c43d28c589d07 0x3a1e26284ee9c63 0x1a8207cc19f01f1 0x1faa346c4a10d1a)))) (q (q (q (w 0x1e8c5c54e9b8e76 0x206a6bfc1dd1afe 0x3a7623e84790f1e 0xc8a74fc4e70035) (w 0x3a1a750c3d70152 0x2ec46bf4e87807a 0xf443ea4bb1895a 0x16442774d7f8e1e)) (q (w 0x2e422c8c03d1c3e 0x1b143e74b919d16 0x3a2e2f58e149c3f 0xc7a752c0ad1761) (w 0x2d4a75bc1d705f2 0x35620edc1db03aa 0xaa43574d599022 0xa9c71a42a983f6))) (q (q (w 0x12bc25389b09c6b 0x35660048d589363 0xcb275cc1610651 0xdfc75dc1eb02c2) (w 0xfec38d8eb907f6 0x3af600480350e32 0xca4196837f03d5 0x2502760c1611d7f)) (q (w 0x3ae45f14ebd9d7a 0x203c1f987e30012 0x56409f4ec3806a 0x3b1e0ae81b29d8b) (w 0xfcc3f18ebb17c5 0x3b0c1bb8035101e 0x56c23f4ebb8012 0x3b2638f87e29d87)))))))) (q (q (q (q (q (q (q (w 0x3aee1f9880f1d76 0x120c765c37b1281 0xc9a766c3f302ba 0x154c3928ecf8522) (w 0x35a475d8ed18fc6 0xfcc76580351d9a 0x154c39240358012 0xfcc3f18ebd051a)) (q (w 0xcb201ac0351d76 0xa0c13347258506 0x17142e185049d77 0x25022e1c1610c5e) (w 0x14b201ac0351016 0x179c08745438a86 0x10861a984209d7b 0x3ec72088430085))) (q (q (w 0x3906056819f1d6e 0x2d8238cc0090e31 0x2402e4b618012 0x151e004854680bb) (w 0x30ea4b2c00912c9 0x245da4c3b8012 0x31160048c44976b 0x2b6a5f1c00917c5)) (q (w 0x246214adb8012 0x34760048d1c9887 0x34c26b5c0091ad5 0x246904d318012) (w 0x348e0048d229a43 0x1fa6c0c0091b01 0x2401d407f8012 0xe600480388077)))) (q (q (q (w 0xda035c00900d5 0x2403340378012 0x2666004899880cf 0x276a509c0091425) (w 0x2403449db8012 0x35260048d4880d3 0x389250bc009142d 0x2461c4e258012)) (q (w 0x36460048d909873 0x35a26dec0091b79 0x241e04d698012 0x2d660048b588783) (w 0x2d42248c0090921 0xb3c5af40098012 0x3b2e27e84bc96a3 0x3b3657c8997155d))) (q (q (w 0x3b4e17a83510669 0x44009800f1255 0xbfc415492b9432 0x843524a199cee) (w 0xbb43cf4ed58046 0x4c4be4ed7901e 0x25f650f8011001e 0x19ac2c0814d16bd)) (q (w 0x31c22c0cdef0cd2 0x26fc3504a1f8e1a 0x1f8a4dfc95310aa 0x34845f18c7187d6) (w 0x16b46f44ed98c4e 0x154c0b1805c9bd3 0x225644a89ac9db7 0xe040234edd84e2))))) (q (q (q (q (w 0xa1402e4edf86fe 0x3b861d783b502c6 0x17214ec29d1471 0x1bb21f3c3e507ce) (w 0x5c0634a3984ca 0x2ad225ec161097a 0x3b8e5488abd1bc6 0xeb2772c6f30db9)) (q (w 0xfdc38c4ee787d2 0x3bae17687969dd3 0x1432776c3670651 0xc7a777c50b146a) (w 0x3c2778c6a10f46 0x3bce08b8115012e 0x1a7277ac3531a09 0x1634256876d1386))) (q (q (w 0x3be673c845a9def 0x3bee37c8b3f13e5 0x163a77ec7031895 0x313c2c74eff924a) (w 0x3c0638687d2989f 0xeca781c6f90d3d 0x6543354f058276 0xcac04b8d1c9e0f)) (q (w 0x156c2b4876c9e13 0x3c2e1df87d48ab7 0x1faa786c7450fd5 0x266a787c7390836) (w 0x32f24e9cb4713a6 0x32f62fe87d30a1e 0x1f5a5a8c2c916a1 0xbd418e4f1187a6)))) (q (q (q (w 0x3c5610d82389e27 0x7ba78bc63b1835 0x3c6612182410392 0x1aba4afc1fd12bd) (w 0x103c34481fd17c2 0x3c7638388469e37 0x1a7c1db81d1064d 0x3c7e37c868b18d2)) (q (w 0x1fb2718c35f1c61 0x3c8e3208f218826 0x19c2792c27705a9 0x28d42854f278a76) (w 0x33543f54f29970e 0x355e6ab85b69e57 0x2eaa013c017004d 0xa9c69a4f2d86f2))) (q (q (w 0x3cc63a28f2f8fd6 0x1a3e34781bb0d3d 0x1432799c2f50671 0x1c0c2104f358d92) (w 0x179c06089668843 0x25446ab4f3786fa 0x9943744d57974e 0x2f965f285049e73)) (q (w 0x313279dc1cb03d5 0x20546ea4c4d8d12 0x3cfe2078ed29e7b 0xcaa7a0c3c50fa9) (w 0x30127a1c0c106fa 0xd5418e4f458c7e 0xf144da4f47815a 0x3d2631d8668936b)))))) (q (q (q (q (q (w 0x331262fc19718bd 0x10546c64cc586a2 0x21d643a89369e97 0x2e12712c0111c49) (w 0x4c4c14b859966 0x260e6598011001e 0x4400780131241 0x26c07449219966)) (q (w 0x3aee0e58eba81d3 0x26f27a6c7a91c6d 0xdbc6f649bd8912 0x13ae01984ea9bdb) (w 0x15ca641c6911905 0xd741e545738af6 0x3b963458ee48797 0x18203bc0771d61))) (q (q (w 0x844d840618612 0x76e01081da9363 0x286203ac7e500e9 0x1643184a198f46) (w 0x1c43b0462d8c5a 0x1bf460346318ebe 0x1d8636989f28ebf 0x273a030c7e500c1)) (q (w 0xd846ca49cf8de6 0x1d610e807493e7 0xaf4603ccb31c49 0x389602282409b2b) (w 0x295a758c0450485 0x152425f4a57872e 0x138c7a7c5090a16 0x4c00789709ea3)))) (q (q (q (w 0x3e24b8ccb30022 0x316207cc0ad06be 0x331a497c19f125e 0x153c31b4e559caa) (w 0x3d4e623860b02b2 0x3d562b585410b45 0x2d562d481d716a9 0x3d5e06d80c9022d)) (q (w 0x1a727acc6891df9 0x3c1e04f5b8d12 0x26c09e43c19966 0x3d7e02b86369ebb) (w 0x1f4a7b0c1890881 0x15142974f63986e 0x29dc17e8a749ecb 0x1b0c2f585029ecf))) (q (q (w 0x3dae24a802a9ed3 0xe140238b870a16 0x167c2f58e15070e 0x27ba7b6ccb30d86) (w 0x158c3a34f6f8d16 0x1fb43f485fd0556 0x3c6a3a3cba31182 0x307c7544f718e76)) (q (w 0x314a7bacf0b1ee7 0x269c3f84cd199a2 0x3de620a8f7791f6 0x312a7bdc20f047d) (w 0x3c2a7bec6f90d16 0x1b7a7bfcce3183e 0x1bc44b94f81848a 0x3e1604981269f07))))) (q (q (q (q (w 0x19ec0d68d6b0f35 0xa04177467b9966 0x139c5444f878f2e 0x1f4c60f8c1a9f13) (w 0x105417e833c9f17 0x3e3e4d38b4a9f1b 0x259a747c56b1d1d 0x8dc0234f918712)) (q (w 0x3ca67948f939966 0x1e5c2bf86f11435 0x3940334a1b8f3a 0x1e5c1758d209f2b) (w 0xbac2414f979966 0x3e6e16f879a9f33 0x1a1a7cec6c70f3d 0x1b1c7124f9f835e))) (q (q (w 0x3e8e39d8a869f43 0xa527d2c1330765 0x60c7ae4fa783a2 0x3960728a7e9ebb) (w 0x3ea600c852704d1 0x3eae2b884990a59 0x387e1c288151c3d 0x3eb6659880b1b21)) (q (w 0x186c30e8b591ad1 0xadc1334faf9966 0x218643088689f63 0x23c27d9c7f70dcd) (w 0x32cc008800f0026 0x1b9c15c82669f6b 0x32ac69a42678dda 0x1727dcc7ef1f6f)))) (q (q (q (w 0x3eee659861f0c46 0xf6a7dec05b03dd 0x9dc227814f10a6 0xc6c18f856702ea) (w 0xcd419c82a90442 0x22b44668d350d62 0x253c4ac8b8f169e 0x7f434481dd0d42)) (q (w 0x6346b6427786a6 0xf6e0ac8f5c863f 0x113e65980131239 0x1ba2456ccb312c9) (w 0x313a48eccb30e32 0xca24b2c66903f2 0xffa5a7c0bd06f2 0x35b61478c4f82c6))) (q (q (w 0x32cc5d5832b0922 0xf9e65983e68923 0x316343854b0189 0x3efe598840f1599) (w 0x32cc32d865d1a19 0x32cc0098e7e9a1b 0x3f06148832c9cff 0x3f0e6598b590fc6)) (q (w 0x3c0a7e2c28f03dd 0x46c42b4f038d16 0x3042484fc79096 0x185402e449186d6) (w 0x1baa7e4ccb30c32 0x16ac5a24fcb8e26 0x6147624fcd8b52 0xf62762c3b3075a))))))) (q (q (q (q (q (q (w 0x32cc38c4fcf84fe 0x2d866598b608e33 0x12202eccb300b9 0x32cc02340499966) (w 0x151e6598546808f 0x2ed261dccb31875 0x32cc6224bb59966 0x2f8e6598be2988b)) (q (w 0x310a56dccb315b5 0x32cc6b54c439966 0x34c66598d309ad7 0x348a690ccb31a41) (w 0x32cc6c04d239966 0x4e65980129b03 0x42007ccb3001d 0x32cc50940119966))) (q (q (w 0x35266598d489427 0x30e250bccb3142d 0x32cc6c84c399966 0x36f66598dbc9b23) (w 0x2d626b4ccb31ad1 0x32cc0044b599966 0x35666598d588013 0x3b8276cccb31db1)) (q (w 0x32cc76f4ee19966 0x3b6e6598eda9dbf 0x3a659ccb31dd1 0x3052774c74d0e9e) (w 0x1be45bd4fd18e5e 0x3b625bdc68b18d2 0xe341964c69901a 0x144c5af438d864e)))) (q (q (q (w 0xfb41f5805c9db3 0xf841ef805c9fa7 0xecc0c2813e9fab 0x263c3448bc89faf) (w 0x3f6e38e8b589fb3 0x27ea7eec1e5064d 0x188c6b54fdf85a2 0x3f8e4058dbc9fc3)) (q (w 0x20de39d88371415 0x2d4a768c3f31da1 0xc0c18283c9078e 0x26921e3c3a70746) (w 0x2f0c62849a5974a 0x2e963f58b53934e 0x1f8c7f2c62916b1 0x3f6e6218fdb1fcf))) (q (q (w 0x2e926b3c3eb1acd 0x172354c40f0d52 0xa521f7c3f107de 0xca23c7c78f0f06) (w 0x1d047014ba5817a 0xb9c0ae805c9c07 0x3fa61c2847b08fa 0xa3402e8159075d)) (q (w 0xa1c1d64feb8aa6 0x11fc0ae805d1fdb 0x3fae2a9880b1fd6 0x17327f7cbeb0cd9) (w 0xa241784ff189aa 0x214c42080429fe7 0x3c00889849feb 0x14ac1334ff78026))))) (q (q (q (q (w 0x3fee44e884a9ff3 0x1e743ca828d05dd 0x39160cc8e449ffb 0x24fe0078013127d) (w 0xeba7ffc2b10f35 0xf3c22d50018846 0x401629586e6a007 0xe82803c2e10471)) (q (w 0x1bcc4e250098db6 0x20047ed49c599c2 0x40360608e62a017 0xcba6e1c1211b85) (w 0x348c5ac900f83d2 0x404680680c10a9e 0x30ca809c3051941 0x153c1f74c338b3e))) (q (q (w 0x3dee0f28f7aa02b 0x405e02e83ef1749 0x12cc28385410935 0x406e2d38af4a033) (w 0xfe4764501d8b6e 0x11fc1b881b29d93 0x204211813908f6 0x22b41fa861d0c22)) (q (w 0x16fc5aa85b6a03f 0x9025aacb8b1cae 0x3952810c2ed0d7a 0x4449f4e558d22) (w 0x408e1bb832e927f 0x8927cfc8191f3d 0x1002812c1dd06ba 0x26da200c05900b6)))) (q (q (q (w 0x3c2813c6f30d16 0x112204dc1830136 0xf9c7d250298576 0x1ba438a8d6b1f4b) (w 0x40b62a986e6a057 0x25621f6c3ed00b9 0x31a4accfdf107a 0x3f7e193832d06fa)) (q (w 0x1fb4817cc030d39 0x40ce1738294a063 0x2c8c54784211551 0x108651e8a1514e6) (w 0x108481ac4e715f1 0x9da81bcafd1602 0x2a9c546827785ea 0x284451d8b2114e2))) (q (q (w 0x27e44e186f49423 0x2c645728b2b1646 0x28ee1bf83268deb 0x2bf437a902f1bcd) (w 0x3f72817cd0713ce 0x40bc5804fdd86fe 0x73c1a387bca05f 0xbbc40e879a868f)) (q (w 0x1bfe37f8b26a073 0x1d825ffcd0717fe 0x2c7c5998e9b1806 0x40f659a903b964e) (w 0x119623484650f35 0x3dbe5938f6f1665 0x1d8454381dd14d5 0x254c81fcd070d42)))))) (q (q (q (q (q (w 0x410e1b38326a083 0x2ca2822c6910d5d 0x279c34e4c6398c6 0x411c6318b2ea08f) (w 0x411e0178aba98c7 0x2ada824c1550279 0xbc55e8ab309ce 0x2cd2826d0472097)) (q (w 0x413e4a78ba30fda 0x20643cd50518d42 0x1cb41df8cd6a0a7 0x2cac5698b3105a2) (w 0x29cc59b8b23157a 0x1d603a8a8a99af 0xafc82ac2b70dd1 0x41663988af8a0af))) (q (q (w 0x105a82dc7eb15fa 0x27e40fe894f171e 0x2c8c5958b311552 0x2b2282eca73166e) (w 0x29a458e8b1b139e 0x417e6558de2939f 0x279c59486f3165d 0x26a44a98c6293cf)) (q (w 0x341c82e87ed18c7 0x9840e750618c72 0x418e6ed8a6684c3 0x335e66b842b20b9) (w 0x1302832c1e70529 0x2cda833c4f90a92 0x139c59649f993f2 0x2ca46308b2ea0d3)))) (q (q (q (w 0x2abc4ce8f0aa0d7 0x1e9a836c69d16d2 0x40f2605cc0b112e 0x264824506f8f6e) (w 0x41c63dd8660a093 0x254c5938c611659 0x318659a87ed1352 0x203c3cd50739a0e)) (q (w 0x2c9c6298b32a0eb 0x2cd43f689a71786 0xd9c4c850778c72 0x2ad48138ab6a0f3) (w 0x318401787a10f46 0x1b048394c61880a 0x3dba630c40518c2 0x272c5674f6fa09e))) (q (q (w 0x2a941a88acea04f 0x41ce0fe8416a09f 0x1fb273fc00f1cfd 0x7b414a507b934e) (w 0x13e42a485a0a0fb 0x42061be8328a0ff 0x420e594873b1641 0x2b3a842c02f1571)) (q (w 0x3aa2843c99d1e16 0x1c48385063a0c6 0x41460e89050a0e3 0x24ec34586f92061) (w 0x3e8c542503192e2 0x42261b390849f47 0x341c59a8c6320b5 0x12742028f6e98c7))))) (q (q (q (q (w 0x2cc2846c6392117 0x423237acb370dea 0x4c818508d8f5e 0x10dc8465031927e) (w 0x20743cd86caa11b 0x424639d87f0a11f 0x40c631c86552061 0x1eac3df8209205d)) (q (w 0x15b425a84b700ba 0x127433089db0af6 0xbdc65144b78c72 0x2a2c17b83a09947) (w 0xfbc19650939572 0x2a647668a64a12b 0x2cd403a8a6ea12f 0x3b8c52e40759572))) (q (q (w 0x1845574ee39566 0x378c538509994fe 0x426e5948aa71642 0x3a6a661c3ef1985) (w 0xafc373509d9956 0x2ccc8348b1ea13f 0x3c4a05069966a 0x10862108b30a143)) (q (w 0x1d8a851c3e70659 0x61409e50a58d6a 0x1f4c83550a782b2 0x182a854c9511786) (w 0x42ae00b90a70ff2 0x279c856cd071895 0x42c6853860aa15f 0x311c01590b3802e)))) (q (q (q (w 0x41be202906ea16b 0x279c3e98e851669 0x41bc33086750f36 0x1c40c68639080a) (w 0x3a1659982b1057e 0x2cbc8358c231641 0x1afc66b8d07215e 0x101474286c30d92)) (q (w 0x42bc5804c238c72 0x195436186bf19af 0x634611801320ee 0x101424e90ab216a) (w 0x13040159067188e 0x6348384c238a9e 0x2ed482882949d0b 0xadc2028e850886))) (q (q (w 0x19843db8d070562 0x22b431c818d00e2 0xbac83a4e858c22 0x31c1a48114a0a3) (w 0x1f8c1b3832908d6 0x15ec5da905118c2 0x3a1400984470896 0x187430888ad002e)) (q (w 0xd263fc818d0c72 0x198403887af0895 0x1fe41a487ad18c3 0x308c308860b031a) (w 0x5c27e84ff214e 0x311c833802b0982 0x2cb21a4c54f093a 0x341c611cb331dfa)))))))))) (q (q (q (q (q (q (w 0x1ec43d4879b1d0b 0x127415f82b10fe6 0x1fce1a484f90c2e 0x1bc0c28d030c15) (w 0x340c00790b09dfb 0x1ed4220506b9dfa 0x20143aa8208a0df 0x429e4f390a8a0e3)) (q (w 0x41c461187b11a0d 0x1fcc83587a920de 0x153c24e84bb09f2 0xd2477e8fc90c2e) (w 0x5c24b90b08fe7 0x182a3f9c7f90fe6 0x112a3fcc5cd1eba 0x340c0c4906b80e2))) (q (q (w 0x41be3fc87bb0b9a 0x4f44c9904b1601 0x1b2435f87c70c16 0x185c25d8aff0d86) (w 0x18642e087f320de 0x340c036854f09ea 0x412e1a4860d00e2 0x412a838c8150411)) (q (w 0x412e0388d032166 0x2c9c5998c4113dd 0x1cac3f589a912a6 0xba4196908493df) (w 0x27bc3cd82890516 0x232c85984ba93df 0x20744f750a98a9e 0x3bb24f7cb35080a)))) (q (q (q (w 0x112a776c54f07de 0x421477690ab9dfa 0x3f242e286c713de 0x127430b860d2096) (w 0xd2485484f90fe6 0x3bb677e844693df 0xfbc85590890651 0x2abc360802f1dda)) (q (w 0x127485489ef18c6 0x185c2e2860d080a 0x18642e087f320de 0x412c2a784f50692) (w 0x2ad477d8aba93df 0xfbc1944c63805e 0x318c6e2837b1ddb 0x27bc85486c90d7e))) (q (q (w 0x1714306854f093a 0x27be3f983490c2e 0x2074631c2bf1ffd 0x185c8454dc5888e) (w 0x27bc31c87f30692 0x3bec63087ad1df7 0x18343f989ef031a 0x17043fc43498692)) (q (w 0x153c26088cb0c32 0x27be82b844a8fe7 0x13f43dd85cd0312 0xd242a784f50fe6) (w 0x427c3dd844a8fe7 0xd243f9818d0c0a 0x10f473f47f38f66 0x265c552443d887e))))) (q (q (q (q (w 0x234c55c8a6f163e 0x2ae45e58ace887f 0x19a21fc43f1336 0x31860c28997813a) (w 0x10f482b84411ec2 0x20141044efb8f52 0x35c47168efb1fff 0x2cec25f85c51f92)) (q (w 0x13e42a784f50e96 0x6a77dc3492152 0x25c400789211eb2 0x412e6b88e2d1eb3) (w 0x18242208f61132d 0x265e7168fb320ae 0x3d861e283bf14f1 0x1ed47e487f7132d))) (q (q (w 0x35c471690a0932f 0x1d7400890a09f67 0x447ac506f9f66 0x41bc35f904b0eba) (w 0x3bec4cb8431085e 0x13e42a784f5093a 0x12d47e486170b8a 0x10c61a490a9216a)) (q (w 0xba4cbc18918c1 0x11947da84630652 0x265c6e2842b0412 0x4212231cd711c5a) (w 0x265c12e834703ce 0x41e401743479b8a 0xd1c2168fb50022 0x1ef4231874f0e9a)))) (q (q (q (w 0x183436186bb0d8e 0x3eca1a3cfc90c2e 0x36140084463a0ae 0xa14376446584ba) (w 0x3d740898d3d0906 0x1b3430582e706de 0x25040078d730a52 0x118c15f844708ca)) (q (w 0x429471644639036 0x265e037806d132e 0x118e4cb87af08c5 0x318658f86891845) (w 0x118c7e4899713dd 0x3f2425a8431068e 0x183430c85c50c2e 0x13f427f84f9216a))) (q (q (w 0xd242a784f52152 0x15cc00943478fe6 0x1102218c02b0032 0x1fec32d8209087a) (w 0x198221ec18d0fea 0x1194361843d0ae6 0x1fec4cc443d831a 0x330c11c904c8883)) (q (w 0x3aec140833f068a 0x35cc2bd86eb013a 0x1984225844713b6 0x13fc27c843d0882) (w 0x181c3f9854f0976 0x119430b85c50c1a 0x427c0c684311f92 0xcfe1a483470c0a)))))) (q (q (q (q (w 0x2cec218c57b0025 0x634302909f067e 0x41aa19fc349068e 0x58c196434780de) (w 0x1fac59a434982c2 0x17221ec9951746 0xbc55e44418c26 0x2ae466d8a8a888f)) (q (w 0x1fce2e08eca88c7 0x1814373857b0ec5 0x1fee0c483c08feb 0x1d8a4cbc3ab0c15) (w 0x14a43b149ef80d6 0x415c12f86e90dda 0x196c3ae8d709ae7 0x361609d89408ebb))) (q (q (w 0x6342e64dc58766 0x3b2e3dd84490312 0x11943748ee91281 0x101421a903d04be) (w 0x20746318ecb0f7a 0x18343f9833f093a 0x34240158fc90c2e 0x12ec35d84f909ea)) (q (w 0x3a42e64efb8a9e 0x3cb414183b30c0e 0x3d667e483df2146 0x40f412f846520f9) (w 0x3ecc7ac87bc9f67 0x109c21183df05d6 0x12ec35d8efb084a 0x153c202849d09ea)))) (q (q (w 0x3f242e287f3067e 0x3bee01586171a12 0x3d66038907f18c5 0x1ba24d9c9b31845) (w 0x1edc4d9825f0d6a 0x185c77d849d0d9a 0x26ce19f802b1f92 0x308a77dc18d1df9)) (q (w 0x1b1c25d4c239c0e 0x10146b9903c9dfb 0x12ec36086171f92 0x26cc77e833f093a) (w 0x26ce0158d090a9e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,1153060608667066549),(5,136902218104978),(6,76473450290568017609162921),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(18,106663500726409),(19,878300893853974677),(20,12080996517),(21,14228693186),(23,1144037462735388731),(26,9334926305739763105938),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,145138219417609),(32,145140366901257),(33,145140367032329),(35,11275534473),(36,13423018121),(37,13423149193),(42,15089778950057228369924),(46,13691617436),(47,792320012116377257676477235225),(48,1080956278068961333),(50,14942214005766452543494),(51,106663500832914),(52,106664373272722),(53,113812473921682),(57,131954281685163),(58,9372063014105919160488),(59,193137990638882247014594314246),(62,65289853509024612403929224),(63,1153060609002537121),(64,1139516821147672730),(65,1067476271016558792),(77,117659959255191),(88,10182836931263069331474),(89,10182981046451145187346),(98,633897843965326329546490314912),(99,954848893111279762),(100,954862087519248530),(101,954862087519273109),(105,1252017190694215698),(106,3121463),(114,810735354235740212),(116,100065961246871),(117,1004420374849577106),(118,963870386017198226),(119,963870386419859607),(120,963870386419851410),(124,84628386424216047893815318),(168,15384854791045540691988),(169,77378373754336014710841499),(182,210015244001311),(183,1270064574820999191),(190,963870386621178002),(208,10625612834976808796184),(216,864779649745649816),(217,1008894837821505688),(218,1008911880453079196),(219,1008911880453062808),(226,1342130966160039973),(227,128451984121095870547787811),(233,187473309876274),(236,93090424327064095132295193),(237,188186834760201105790816354310),(240,10773132750418941878306),(245,94569275629730),(246,98967322140834),(247,98967590576290),(248,98967590600869),(252,1585320401457127453),(258,10846928735012546469922),(259,10847144907794660253730),(260,77380144857966262831554733),(267,1035923583082487970),(268,1035927981531660455),(269,1035927981531652258),(273,129660651731338809508601876),(292,186923084324932),(304,842269348727128227),(307,8707921659766498492578),(312,1558297154224300058),(315,2515273827054778924394453972156422),(334,1720444884227596335),(340,886454532439454422123831173156),(354,1765453939715137602),(355,16712073328),(357,65289927228437014676447380),(361,11215908654132681343016),(362,11216124826914795126824),(363,11216124835161333678124),(364,11216124835161333661736),(375,864788446912544936),(376,1080961229026328744),(377,1121502422638174372),(387,119988027662287466500734994),(399,122608164495519),(415,8707912661913830940858),(419,1144028117624897718),(420,12148048029),(454,614082641869839596455638401188),(459,29319587364915352709799961),(461,1720444883556851791),(480,113261375897751),(483,427415423581759406123752360328824545656836),(485,11363487112521276825641),(492,1541621604640814286542195166150660),(493,12483518615),(499,112162871140533),(502,1139522868595876012),(503,112163139592373),(512,1135019818724311220),(516,96717644530287048760139807),(523,1612350796187099174),(528,5152326320066331323638861588832314),(536,1076482919575699614),(542,1716011112648785982),(543,5030607092158987890110491802452024),(544,123709756637356),(545,1144019871287689398),(546,131957302050973),(547,9371954898027645567102),(551,7600842277073078861864),(561,1711504210326356093),(562,71335294313361752313847966),(584,76170185867533629122846873),(585,126034132625999394608021571),(593,186922681606211),(600,11953868503918762827842),(603,12756615668156408626780699992716833403398178505429662374789266),(605,112163609419970),(606,954873085387014293),(607,116561924366530),(608,116561924391109),(613,1468216364308684866),(614,1468229558850871362),(622,1035941177416278210),(623,1035945575462789314),(624,1035945575865450695),(625,1035945575865442498),(627,69827377897575),(629,14462675234789779685392),(630,12101573072443377524806),(634,128106796474565),(648,13577312605487772573765),(668,7343049350197241128486661276581930),(671,15680218895398507987012),(673,981897982089142466),(675,130305752391836),(678,9445818464106941358256),(685,1657386792527847503),(686,210015244394575),(697,1058468521871622306),(704,479133691420857509088199139048465979457540),(711,12396716465226540220488),(712,6815701749346197538292087801585689),(720,1008921229322191048),(721,1080987069898670284),(722,52177918696914125417981485187881730066),(728,14757800629119163580434),(730,1603328202158407701),(737,554663031731783739946193559688),(745,136903762026520),(750,136903761068104),(752,1139547610761666747),(763,869297544567750809),(790,138553499271380),(792,1144046262788374758),(803,237713202851774099552966148102),(829,5192893617573520432040601749684385),(838,195717969240100),(839,195720317820963),(843,1715924790650994720),(844,1878069769795158066),(852,314474552710824718271183757351),(877,3121467),(890,5152356033651507408396470558113860),(895,1117021365884412015),(896,517250301749835605489713145393023891324932),(908,139104127639708),(912,138554573168874),(913,9777125665127778091014),(914,846776247359201428),(931,562167573919715776909369585446283225726982),(942,9408897943914786971846),(943,195720250826797),(944,1603407919570575428),(948,14056689230934203318292),(949,792315781318802524586279108640),(953,25692699203085725853958164),(967,77682376290325531360313508),(979,237501088940082),(1017,128107668873410),(1018,628946084214071732561382170798),(1020,549711574101294567828900757660),(1021,113262516879511),(1041,14351864145614343290884),(1042,3984938119419493122068),(1043,14499438098204019703812),(1044,1769969080590188548),(1045,14647012050793696116740),(1046,14794586003383372529668),(1047,14942159955973048942596),(1048,14794631044877875544068),(1049,15089787958356128956422),(1050,27985420396),(1051,572015983461122086),(1052,441399498229973028),(1053,3514709),(1054,3547457),(1055,229253677752355),(1058,3252489),(1059,14315015698961427202052),(1060,3416427),(1061,14610163604140780027908),(1062,14794640053176776130566),(1063,14942204997467551956996),(1064,15495535255487798001684),(1065,14351918195407746891782),(1066,3449141),(1067,14610172612439680614406),(1068,208915598319661),(1069,15975150601404246343700),(1070,72844901930781155104465056),(1072,2285845),(1073,3252501),(1075,3350805),(1077,3252503),(1080,3449113),(1081,17614096474918247351157474233877225490),(1082,2793753),(1083,3186971),(1084,3219739),(1087,124825206662251983023669283),(1088,130869835760325128897200163),(1089,127243058301481241373081635),(1090,126034132481866612198375459),(1091,27985420401),(1092,2064508),(1095,233103042428978),(1096,231453774987314),(1097,235302065684530),(1098,3137883),(1099,3547451),(1101,3219749),(1102,3252517),(1104,3252519),(1108,3449129),(1109,3481897),(1110,16980336812),(1111,3186987),(1112,3219755),(1114,3285291),(1120,3383643),(1122,3416373),(1123,15532428756830967447588),(1125,13624737989),(1126,3547445),(1127,2924855),(1129,3449143),(1132,3547447),(1134,3383611),(1135,3416379),(1139,3416411),(1140,229256563482677),(1141,12175256455500821782597),(1142,855787295844180133),(1144,873800593164091450),(1145,1715923141182242890),(1148,15975173135897138233376),(1149,229254751731762),(1150,3219787),(1152,17),(1153,3252549),(1155,3187015),(1157,3252551),(1160,3449161),(1161,3481929),(1162,3514697),(1163,3187019),(1164,3318091),(1166,1139541563380416668),(1168,1035941175671111782),(1173,927837191354384408),(1175,29319919496391667548069913),(1176,3449173),(1178,1535781355110703154),(1180,927840490963058740),(1181,1053948976305422442),(1183,1144027566728003710),(1184,136352462291090),(1185,1720511405620969531),(1189,3514721),(1190,8265069193209423577184),(1192,3416421),(1193,3449189),(1194,1720444884026400823),(1196,107900798801651214345117721),(1197,1468216364308684869),(1199,15532653962653879164969),(1200,4685936919366223913033),(1202,479136183784248833237107495056720986767364),(1203,65289410679062857581273236),(1205,3481963),(1208,1135020367473262716),(1209,486445390309769289),(1213,3481969),(1214,927841590474686518),(1216,242661032745497172557686931464),(1217,927847088032825408),(1218,117660764618898),(1219,1603350193733214249),(1220,130857655943341),(1221,1058466322244468931),(1222,1612349146650714147),(1223,1387144423317872681),(1224,828761848514101396),(1225,959367887847751827),(1227,8191340768108928786603),(1228,1071985918897512661),(1233,3137905),(1234,13171538251021392715817),(1240,210470662604424519479910858758),(1241,74962108728768922662748351),(1242,37782916625420250870333460),(1243,486442641329258546),(1244,1071986469458288813),(1245,118761551593629),(1246,1459212463790161989),(1247,15532464787827211018276),(1248,15532644931812305838116),(1249,3023205),(1250,4169459615445604016169),(1252,1720568580225638479),(1253,819747501359243321),(1254,1603418372716699653),(1255,594281949503797045160649211972),(1256,93997598262078939068661795),(1257,563009331411722281),(1258,1157557611157856458),(1260,945890769034245210117151350866),(1261,76775054691294352141205650),(1263,9371954918370892693679),(1264,17613853160288775911932482322849480708),(1265,76775645059171102991573206),(1266,1720444882952609847),(1267,138554573144173),(1268,195720318378052),(1269,23690453100),(1270,14094177265709348806750),(1271,628946084324729659211004526738),(1272,8744810636617775857818),(1273,3136275284443835736089),(1276,13135225833340722462788),(1277,96717644530288697490612249),(1279,109411956125732189210689610),(1280,1724948483855409222),(1281,14094177263506634293307),(1282,1603343596932210761),(1283,864791192536604731),(1284,1342104577746755623),(1285,1612358492768493606),(1287,12986944728737795022873),(1288,623991299749885082857206480954),(1289,1085498367852232860),(1291,8892402629444485013660),(1292,1032561981787847661557481783300),(1293,633898146676441593120836821086),(1295,1603350193397932105),(1296,462798143642073377909074563627525817286660),(1297,104466155413658),(1298,1711436585461260333),(1300,170980635459634),(1301,208915598368797),(1303,209464213651524),(1304,2292152470062705267505270049783812),(1305,3456766604104390090580079209756419800803966982),(1306,1035945575865442501),(1308,1062978718233223331),(1309,1121499673456353444),(1323,5111543591372443161683787342372917),(1331,792320013149539043741066928153),(1357,72846340934460285912662152),(1378,1531273906789720089),(1389,130307833209004),(1414,16711991398),(1417,242661033077579106528583368726),(1436,972894630655205529),(1437,1071986469458452675),(1438,3121509),(1439,23958888556),(1440,14462598659850004201478),(1441,1582191371073917402547305542893572),(1442,2089281327771555914135819929124868),(1443,1711436585125814325),(1444,1711436585461358645),(1445,1720444884026351671),(1446,869299194237984922),(1447,869298094323507353),(1448,18776927656597554358921924727409786884),(1449,210564865859637),(1450,3969995445642230536874149253636865319810154500),(1451,1062978719374139562),(1452,139101912670389),(1453,1541621601013594069809542570573828),(1454,14499483139698522718212),(1455,1582216129875072045039775274549252),(1456,1071985916615409820),(1457,9445602263833278406807),(1458,229253879316500),(1459,93695551328666912121307177),(1460,3481957),(1461,3984938122718229372978),(1462,186926976639058),(1463,3481959),(1464,2941239),(1465,272379151208766884959312298022),(1466,1711472324556046461),(1467,1630363545428901930),(1468,3383659),(1469,563010433741979690),(1470,4612181473215237333045),(1471,1630371791967707210),(1472,1630365194897940522),(1473,1342104578082299938),(1474,113262516822174),(1475,75264524574546076341141640),(1476,195720318345252),(1477,1603335349118509092),(1478,99516809379901),(1479,3383655),(1480,562982392772861988),(1481,1603340846676647972),(1482,1153060608667033781),(1483,186923084324869),(1484,4685954936513512489010),(1485,138554371817629),(1486,11400367093718708535338),(1487,195719982514212),(1488,13208364209366475857993),(1489,3383679),(1490,846777897163399321),(1491,3416405),(1492,25692182694251661986512916),(1493,959370087072440473),(1494,25692699185069677875593241),(1495,2924885),(1496,25692699261632521009700884),(1497,3615944689499939045396),(1498,139101912703165),(1499,75264524646595421894131848),(1500,1058467972921188506),(1501,77380144655277889508679840),(1502,14093884482799194873915),(1503,33249260510079333622497321),(1504,2548021),(1505,3416445),(1506,13134590733973505613865),(1507,1058466323385409690),(1508,169881123831858),(1509,208915598417979),(1510,1724940787072729136),(1511,1139515171880214682),(1512,77380144655278989221634208),(1513,227057674731582),(1514,12765570287405265018909),(1515,4685896368825286697001),(1516,1925044882429983957060518835195988198909772343714011807750),(1517,210015244378174),(1518,2629943),(1519,1720444884228038718),(1520,197370860912702),(1521,139104396091548),(1522,7261637491075828389910521844654178),(1523,272377942098479829593042075689),(1524,210562987048992),(1525,194072326029406),(1526,1612358493171146790),(1527,196819494158374),(1528,196819964190790),(1529,1612358493171146822),(1530,3121493),(1531,1121513417821560985),(1532,77380587593332631719747760),(1533,23891599365),(1534,29621818896386251586568212),(1535,74962034928231242749427748),(1536,4611956265194912890916),(1537,3137893),(1538,1720444883556876367),(1539,113261375971486),(1540,5),(1541,309514631529470910843974991898),(1542,869297544769216676),(1543,22817710085),(1544,11363577187812560371741),(1545,1582186424452580546205703156662278),(1546,196271349284926),(1547,2941285),(1548,851281496790900884),(1549,1720444882952658999),(1550,1603340847884443689),(1551,3137917),(1552,25703719020),(1553,1135043461647253572),(1554,70124486727690471777525896),(1555,9445818463007429755055),(1556,72241877839983394625495176),(1557,93696436745360302324047897),(1558,495455339551440964),(1559,1603468390025469988),(1560,1139516820946329748),(1561,77380144799411770624311449),(1562,68010047216050380687458440),(1563,209463542431794),(1564,1153060608667246785),(1565,139104395944129),(1566,1053942376752324662),(1567,4686036005152813965367),(1568,136355617038435),(1569,1153060609002741948),(1570,139104395894977),(1571,14228742341),(1572,57491281268285435705404506314727538692),(1573,68726725296196),(1574,563009333962121289),(1575,1135012671898730668),(1576,208915598417973),(1577,25502392427),(1578,9445602264932790042685),(1579,3984938119419493163028),(1580,1531270608053510169),(1581,11363460092572981239833),(1582,11437260579666835972118),(1583,16118471665027722502496899308154044420),(1584,1135043461647220804),(1585,9445818463005819003055),(1586,38387453335714659312222246),(1587,38387453349225458194333734),(1588,139104395993275),(1589,195720251088973),(1590,1724210337328127398455371941068804),(1591,13208332681418425950249),(1592,1153060608666984621),(1593,959370086870974617),(1594,77378373745326066475860128),(1595,959372835851509917),(1596,13577366650332568428592),(1597,13577312605488510935113),(1598,196271215042620),(1599,231454446207012),(1600,209464213651492),(1601,1612358492768493638),(1602,486442641329111076),(1603,210563725279268),(1604,16644759606),(1605,1148557009375559868),(1606,70730351788226115544768659),(1607,1724175665335251888982071854546948),(1608,2031847),(1609,12987016787980630630425),(1610,1720444884228071518),(1611,1612420071593664610),(1612,186923084324937),(1613,13577312605488510672937),(1614,1585320401457127449),(1615,25502916733),(1616,227055728476210),(1617,11584848046354197815322),(1618,1612349146650828835),(1619,242661940067096226279310377001),(1620,3449191),(1621,3137895),(1622,3137847),(1623,38386863053415099488682022),(1624,33249260510079333622521897),(1625,1139541013624791229),(1626,1585329197751713865),(1627,13208364209366475661353),(1628,93090424309049696622772249),(1629,195728975347780),(1630,940939010721994268070910845010),(1631,1720444884228038750),(1632,1032507282617020698194937790500),(1633,7859231815839272698003),(1634,11363487116369903132708),(1635,1612350796187099206),(1636,11363464596172608782377),(1637,9187383865151929393302),(1638,1878059875398467634),(1639,563003286043983904),(1640,572025879535640670),(1641,572025879535648862),(1642,25703718972),(1643,9298240005718480175172),(1644,1724940787072729168),(1645,208915598368821),(1646,13135054675108634132578),(1647,348489188809682956153051139841527734673416),(1648,1603343596931948585),(1649,1720444884026400827),(1650,71335294308875746953150634),(1651,4685981958111276613694),(1652,4685981958111276711986),(1653,210019539738734),(1654,58337681405927365620793497),(1655,186922681573396),(1656,129758144053359),(1657,1657393389933281360),(1658,1139543212849717450),(1659,4686035980413466746902),(1660,230905831325756),(1661,563012083211141200),(1662,195724143591527),(1663,11363464597822077575204),(1664,3984978655114875707442),(1665,128656686538949),(1666,32644797429120939409686569),(1667,15705358435),(1668,2089208),(1669,255),(1670,1148554259388391598),(1671,102266795630643),(1672,441399498230013988),(1673,12986944728737325310021),(1674,11437274092115052650534),(1675,11437274092114985426982),(1676,1153058407294771353),(1677,8633941019887496151101),(1678,7822248249101095469202),(1679,2031799),(1680,16980385964),(1681,16980287660),(1682,6166585413865649138679527527186440),(1683,38387564232380472663433271),(1684,245135098992517561557031370756),(1685,14094177263506634424379),(1686,11585127268431583174682),(1687,1720444884228071486),(1688,1071985916682657962),(1689,7969898771128894758983),(1690,196819964190758),(1691,72846562326919315621159088),(1692,1058459725174702275),(1693,557140121141952939102823506070),(1694,123156108107928),(1695,16711843924),(1696,1736788),(1697,1058450378654703779),(1698,1720444883825385566),(1699,14093884488297558581339),(1700,1071985916682657955),(1701,96718677547955176495046704),(1702,116560313409685),(1703,8560293671679284551816),(1704,1153060608667033787),(1705,1058450378654703791),(1706,633898146602654643770208157857),(1707,229255422844996),(1708,139103993340097),(1709,1720444883153936415),(1710,1720444883153903647),(1711,11437481256048577101871),(1712,208915598319645),(1713,1067481766225600674),(1714,1071986469458534605),(1715,1139539911093215405),(1716,1153060608599883932),(1717,132507057873052),(1718,1135012671898730661),(1719,1062978718233223341),(1720,71939757236704607144108230),(1721,5152326321881675633140641840980141),(1722,9445818463007429746864),(1723,9445818460807802511536),(1724,77378373745326615895974041),(1725,1153060609002922172),(1726,77379554463065167451775136),(1727,208915598417965),(1728,9335137974922652352688),(1729,65289632134584929007206536),(1730,9150571455543510319259),(1731,65289410679062857581273238),(1732,96718751479049958145302553),(1733,8633891473697612832933),(1734,11437260581316170539046),(1735,1144037465285902431),(1736,1153060608600137921),(1737,14499618266382263214146),(1738,131405465313438),(1739,1751954682080706564),(1740,202317723713553),(1741,15436791907),(1742,4058747612061388652585),(1743,186922681647181),(1744,16711680064),(1745,16711860326),(1746,16711860323),(1747,1724210330074572507794143667339268),(1748,12064467880474358890500),(1749,1541621599501957116888347532460036),(1750,1004406083547381919),(1751,210563054059570),(1752,38387010757986372278476850),(1753,2031670),(1754,841892318023941958204748349460),(1755,1607854893543809118),(1756,1270046982970499095),(1757,1878054926186668085),(1758,1153060608600088769),(1759,193520556818449),(1760,1703910586891928834940339568640004),(1761,15121510078609214046209153087049875460),(1762,74961481363812987969028258),(1763,16711860278),(1764,228706942304350),(1765,9445872512798752776298),(1766,21103076649220553042591711637287256068),(1767,11437553315291949621270),(1768,2318613),(1769,16912932988),(1770,9445854489604351598745),(1771,572019282264440900),(1772,93696436785893249061896230),(1773,3137857),(1774,1008926177527169213),(1775,4685981958111478136905),(1776,235851754487888),(1777,13208440772759499759657),(1778,13577312605487772540976),(1779,14094366441079263076446),(1780,14647124667723489001476),(1781,1071986469458370735),(1782,869295345141883030),(1783,1585320401457225801),(1784,869299194237984938),(1785,1878054926790713394),(1786,1139516821349032106),(1787,3137851),(1788,115463853326510728799469599),(1789,1032507282617020698194937790505),(1790,881506398395621404264207106084),(1791,2515296122368746694291070814126084),(1792,1376296),(1793,117572721930475793989894150),(1794,14351949740946371952644),(1795,16644915299),(1796,14093884491596361588791),(1797,13171227499348166475796),(1798,1612398076529352807),(1799,1400655222199984169),(1800,14093884491596093153335),(1801,16913473660),(1802,9187564034978299257016),(1803,1603340845535633449),(1804,230905830973493),(1805,1657386792662081613),(1806,93090424349583742737989661),(1807,1121528812863496361),(1808,169882935631925),(1809,37781330209933511476264980),(1810,70125113957525223174881433),(1811,11363577187812761837597),(1812,16711483432),(1813,309510701893358855944510259225),(1814,1071986469458256035),(1815,1896074272699867186),(1816,12544348966809523101721),(1817,93694038668630720082337819),(1818,15786022664454862465661105825210482692),(1819,17047691390),(1820,2080894),(1821,9371810780636921716795),(1822,119989023854011543407607812),(1823,14499523693536048365572),(1824,31060344489174630292875169702933444581400336449540),(1825,1835104),(1826,84627943612281336904228872),(1827,70729097265496320885670042),(1828,1474612),(1829,2039862),(1830,96718677547956825762471984),(1831,6490680577825688097965428208623653),(1832,118780098097457755651620868),(1833,255041340459950029028301619241),(1834,4169446102448839639090),(1835,186922681409555),(1836,9372022455321329320094),(1837,2039815),(1838,13020446866),(1839,13208364209366475989071),(1840,10441199443482421362692),(1841,968391031027605652),(1842,792374714829109685930913316909),(1843,1117010913611210811),(1844,14757800599428658323474),(1845,28134754036781940612997284530088870303296359809028),(1846,186923084324884),(1847,1139513522209980564),(1848,16710942774),(1849,871611341558262916286356455456),(1850,4259921471595435716387762557654132832283443204),(1851,1878054926387961875),(1852,3121473),(1853,1085497268340744399),(1854,54),(1855,136353267695774),(1856,17047150718),(1857,172876403910419723494068121908872589918212),(1858,9298276037814302588996),(1859,99135717566478937183559705),(1860,38388006895682099480059957),(1861,9187564039926101582008),(1862,792319407653467451461401509913),(1863,123159329726664),(1864,208915598368813),(1865,4259959620605676836568078430114822400486981636),(1866,118479416146543790858043398),(1867,792320013149539043741067051033),(1868,13208440770558865891363),(1869,1720444883825385534),(1870,42208100647479886865194521586801508512),(1871,72542707243241762295095399),(1872,93091900048575592447320089),(1873,911215751445790194745162973224),(1874,25692699261632521009700889),(1875,139104865656922),(1876,1720444882952659003),(1877,98966449619093),(1878,130857723322443),(1879,10920724722354997215240),(1880,70125113957525223174865049),(1881,1144051209583935583),(1882,231454110531634),(1883,1387139475112747028),(1884,103366442524829),(1885,102266259726501),(1886,64382716206256697879199880),(1887,9187325324954648723604),(1888,9187325324954648723613),(1889,77378373754336014173970581),(1890,981888085410529426),(1891,123156108132504),(1892,1153060609002479789),(1893,76774759507351579542413486),(1894,767592345487607778782000635945),(1895,1067456478129332397),(1896,77380587588830130597200053),(1897,11437274093764252966950),(1898,23891640325),(1899,76473450484245892672528553),(1900,145655974592827369775372087065332959723524),(1901,15906349228),(1902,1724930340437008410),(1903,136901614280841),(1904,112162938249370),(1905,886441843551989962457528729658),(1906,1630365194897940554),(1907,1139515171880214698),(1908,1085498917607686291),(1909,77380144857966264442167465),(1910,918840439205175444),(1911,574473699433001613256558190728),(1912,107605761446326966176481300),(1913,534854781291855223646099546248),(1914,32644797429120389653872681),(1915,34156213174252132622835785),(1916,14056711752231344865312),(1917,1053962722549948575),(1918,8892380094404589273257),(1919,14462751801482010001480),(1920,25502392397),(1921,195721459228708),(1922,986391685037899923),(1923,1585320401456848921),(1924,7822248249101095469207),(1925,1711436585125814331),(1926,1720444883556614191),(1927,1720444884227645487),(1928,208915598417949),(1929,11363464596172743024660),(1930,4665409825786960047547858786992264),(1931,14093884482799194873911),(1932,70124486750212318741995656),(1933,4685968447310448222249),(1934,117269973957713831009583108),(1935,14021128878653820608619),(1936,1720444882952658975),(1937,1720444883153985567),(1938,11216124833512066236456),(1939,1585326998728319008),(1940,2776770847971051732626157993881245964991602840),(1941,572025879535271996),(1942,959372836119945369),(1943,14094924830807067254831),(1944,1720571878760570927),(1945,11437233557519181594646),(1946,75263602201309745218134152),(1947,7859218298442515480729),(1948,1071986469458370723),(1949,94569476980901),(1950,9187564043775398912153),(1951,11437553318590417379366),(1952,1711436585125765173),(1953,959366237774971033),(1954,1720444883556900943),(1955,93090424327065194845323289),(1956,1585336894333083728),(1957,11437553315291949621286),(1958,2039934),(1959,70125667485961969869537416),(1960,4706088545755149233812123208401032),(1961,9298167941526634266821),(1962,131956429430987),(1963,35893517129199707563795977033854673032),(1964,633898146602659146818737660079),(1965,195720318345284),(1966,102265051635863),(1967,1135030265628426413),(1968,864790092890742843),(1969,563009333626552370),(1970,128656686538946),(1971,837769598329061427),(1972,75264524615078472987492548),(1973,14228709573),(1974,9187564039926839845057),(1975,76776087821563458964979774),(1976,4685954936511566110761),(1977,1715941283325288507),(1978,4686036004055584088123),(1979,38387453497865138430525490),(1980,314470019054511214022663528498),(1981,70126220762172394527023240),(1982,8389484612),(1983,4686036005156035239995),(1984,13356212885382383886434),(1985,1067409742240563273),(1986,10404224894390134603803),(1987,5192893617573557357036902855041192),(1988,8855247873140889280564),(1989,4686036004055584088119),(1990,11437553315291882373142),(1991,1873567271356948535),(1992,75263602169766953224446100),(1993,101716705083529),(1994,968380583385489559),(1995,633901773564607956040913002689),(1996,77380144655277889710039200),(1997,77380144857966262831407277),(1998,77380144848943669944123561),(1999,72846082666532455566549145),(2000,72845197051658138817970329),(2001,8634112153374935605300),(2002,8080592741425252483229),(2003,8707709976289488486437),(2004,7637866384454172639403),(2005,119860459299015),(2006,1139547610694770881),(2007,1153060608600137909),(2008,860289794953273506),(2011,210563859537958),(2012,4685968447312394436646),(2013,15101239468),(2014,112712022794402),(2015,9372026958915654115383),(2016,1067456477927940244),(2017,9445872488607349317780),(2018,103915929772194),(2019,65798368007487139863547262943834980356),(2020,14698586284),(2021,9335137999664885350570),(2022,2089298664070889265111775794298884),(2023,2210970833029067331860461986643972),(2024,1607854893543809086),(2025,139101912670395),(2026,112163139592379),(2027,65893504672012992762839186),(2028,31132865413871204544430121),(2029,1153060609002741941),(2030,1121499673456353443),(2031,64080005230591513344573586),(2032,1085497818096607445),(2033,1139547610694721729),(2034,139102516650165),(2035,1153060608667197621),(2036,77380439852725414145786025),(2037,76473745636633229967982779),(2038,1067457577909444781),(2039,4685968444013859700768),(2040,8191327264457946112150),(2041,1080961229026295973),(2042,193140408490553001469529890822),(2043,117661570023582),(2044,71335294313373298058428578),(2045,10810134324956612395012),(2046,633898146676441610717519790248),(2047,77077913403062605537878189),(2048,869298094726373530),(2049,96718677547956825762471968),(2050,1071986469458632899),(2051,58337459986447837458366600),(2052,14056698240332883968026),(2053,1148557009375371445),(2054,968391031027835033),(2055,6936804533563641110676),(2056,76472491149944878255120537),(2057,1860040527677186067),(2058,108314848895157),(2059,7527140877968797434009),(2060,8560212598639050645640),(2061,119861129420883),(2062,1531343734435389508),(2063,77380587494231998031388848),(2064,72846303896839356083912840),(2065,7121289988698977632404),(2066,10920765254751643549704),(2067,9150449851755226398777),(2068,9371810785588482990238),(2069,72846562340426815028764842),(2070,130857655967946),(2071,42208100627673148689583894513616404548),(2072,2832537683723687841279334297168984269585416254),(2073,71333744647247422305935524),(2074,1035945570563235953),(2075,5152356033651359762363195757756474),(2076,2832537686050201964323873003097296572324872360),(2077,76171477274750963109363774),(2078,76776087821563468091785278),(2079,107603032057855374236033092),(2080,127248076626593098325008452),(2081,869298094457921700),(2082,1612349146919657510),(2083,76776087713450685401202812),(2084,102265185853589),(2086,628949711139082007739427618984),(2087,1116998272918429749),(2088,76473450493255290950525101),(2089,72846562344933714600403120),(2090,1071986469458403503),(2091,129758144225455),(2092,1035945570563137647),(2093,14094393462682865885246),(2094,5152356033651507408373378666446916),(2095,14130777976444977340457),(2096,42208100627673148689579373319655292990),(2097,314474552489441271388800622617),(2098,71333560148283137287602339),(2099,128107333427397),(2100,1144052860462170342),(2102,64684394101187414426419265),(2104,75264524673640661775818925),(2105,13208377722364716572713),(2106,76473450493255290950525104),(2107,9372081032905696731198),(2109,228706942173246),(2111,1049461872507076805),(2112,846776247090618516),(2113,9298212981914779746415),(2114,9372063005309826138280),(2115,15643955972774793412667),(2118,76170960716359165694927031),(2119,2832537686050141112142395418012787935484051632),(2120,14093884488297558556734),(2121,94909827262577441050689562),(2122,918840439003709588),(2123,767592345487607844760214552632),(2124,8855401027967504416895),(2125,886441239089080152942978261116),(2126,1616862092395864126),(2127,1062978718233256111),(2129,918837140468826260),(2131,15385719596536963022916),(2134,1053968765031383108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2466517,get4 s2466517 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2466517 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c32d87550af9 0x41da7d9c4390876 0x1d340094fb5880a 0x6347da90571676) (w 0x125c24a90671f66 0x4a825c33f1366 0x318c3bf906b8afa 0x40f2837c78f052a)) (q (w 0x412c30583ab16ae 0x419c7d98405093a 0xcfc4d98497092a 0x412e2a784c10d76) (w 0x2c7c5528f71159d 0x10cc59a8b2714de 0x41dc7658afea0ef 0x125424b8c3b1f66))) (q (q (w 0x1aec27e90671366 0xcfc2a784c10d8e 0x412c4568d6f2096 0x3b2e4d98497067e) (w 0x3ece40e8f590891 0x2ffc1d583a91f4d 0x3ecc8468b350c16 0x185c77d8d09080a)) (q (w 0x127419f84970c1a 0x12d464886d105d2 0x3e9e7658fc91366 0xa540e88bff1669) (w 0x185c818860b0756 0x3f241ef8425080a 0xba47d384230f7a 0x3bec6848c910da2)))) (q (q (q (w 0x6400b833f093a 0x3b2c25a8fc9092e 0x3b2c7e48d6f1366 0x3b2e4d98497067e) (w 0x3ed421c865b0025 0x2cbc6298b249f4f 0x25444ce89770ede 0x15f27d9c69d16d2)) (q (w 0x1fde21c80130fee 0x2cbc59b89a717bd 0x341c85690a71642 0x279c7d387f71922) (w 0x125424b8405093a 0x26cc77d90671d96 0x20843f147f7867e 0x2f7e45683eb0c22))) (q (q (w 0x109400986550af9 0x34243188aff17be 0xcfc77d87f71922 0x3b2c4d98495092e) (w 0x63421847f7a0ce 0x415c59d83ab0c16 0x308a218c4970dda 0x127476587f70c2e)) (q (w 0x1fde19f89b30862 0x41ba4d9c4331c8d 0xeac1d482950f22 0x1b0c25d43a98c16) (w 0x2f7e8568a108757 0x1eec82d90ad166d 0x101485389a717be 0x391e68389e7072a))))) (q (q (q (q (w 0x3b2e1f387c70651 0x3b2c723843717bd 0x185c36486bf13ce 0x127425f84bb0b8a) (w 0x1fdc1d5833f072a 0x256449544378a9e 0x3af438186890d3a 0x25c44c1844f0036)) (q (w 0x2484007894d0782 0x10ec3ae81b508ca 0x35cc20284390852 0x13fc27c86c90d7e) (w 0x18642e286171f92 0x13d425f84bb0c1a 0x1fdc1d5833f093a 0x418200dc4370a9e))) (q (q (w 0x4cc0b1860b1366 0x10de20288ad00ba 0x10e61f587bf0fc5 0x42b4853895d2135) (w 0x10ee82e89e71a0e 0x10ea232c64b0af9 0x1ea421b87af0872 0x1b0c36486bf0032)) (q (w 0x1fdc2a7849d0982 0xcfc00d8431092e 0x10ee3df8f58886f 0x6400b84b70751) (w 0x11243d686170c32 0x12543d4860d0876 0x1ebc2188efb092e 0x3f2419f87f70036)))) (q (q (q (w 0xdec19443a9886e 0x11241ef83a903da 0x6436287a90876 0x171430684311df6) (w 0x6c21b87af1f92 0x384a1d4c33f0fee 0xea44f387ab215a 0x1fdc24e84370c2e)) (q (w 0x6e19f801b0862 0xcfe58e873b1649 0xcfc398872f1635 0x1f5c6298d1a867f) (w 0x10c62a784ba8753 0x1d845b490871571 0x2ccc24e8b270df2 0x183401544378f62))) (q (q (w 0x3cb469e847e8877 0x3c09e44b787de 0x120475e83908fef 0x26c25b87f702f6) (w 0x340c30c85c50c16 0x12e43ab87550efe 0x1b1c27f8f530ffa 0x1e6a04dc8050f66)) (q (w 0x26c686875705ca 0x1ed400d8437100a 0x26e21884f90876 0x26c1c8c6170055) (w 0x10de0ee8a8c8137 0x2ae455284152079 0x2ad42058aca896f 0x2b3c205903c89ff)))))) (q (q (q (q (q (w 0x102c56847f79572 0x1fdc59a492b9576 0x10c435d809b093a 0x2a8461e89e8929b) (w 0x2a9c39d8b4a92b3 0x26ce55d8b211652 0xfbc1b385c50651 0x10c47a984b9210a)) (q (w 0x27e459e8c529577 0x44a4fccb2b166e 0x5f608b899302fa 0x2aec5efc4b713f1) (w 0x1aec363843b093a 0x253604d894d0862 0x2ae455284151edd 0x1ee43684abb966a))) (q (q (w 0x1eec25b4c3d9576 0x2cd461e86bd15fe 0xcaa25bc639093a 0x3ac1a681c90b8a) (w 0x1eec842899313b6 0x1fdc1b3802e81d7 0x124484249939572 0x12e459a899301d6)) (q (w 0x1b1c5ef849d0056 0x6c24e84b70d76 0x27a204dc94d0136 0x2a9437c89e51806) (w 0x3ae55c8b271666 0x2a5a04dc43b0135 0xe4404d4491882a 0x12de6878f668137)))) (q (q (q (w 0x2ae45528407159d 0x27406b9027087e 0x182412c8e7f00ce 0x17143fe89d50dd2) (w 0xac7e48e2d1dfa 0x1d7400d87b10e96 0x153c27a84bb09f2 0x1ed459989990136)) (q (w 0x3ffc04d874b0056 0xac7e484bb09f2 0x10fe04d874b0a9e 0x25f23aec5cd0f79) (w 0x26e43cd494d9e36 0x266600889409327 0x264c3a78ee90e9a 0x20744c949db903a))) (q (q (w 0x300e12e86ec9327 0x4dc305818b0139 0x86209bcc0300ce 0x79c0e7832b0686) (w 0x38c06b83928687 0xd0c033809d1322 0x4dc30486e5210a 0x1aec4ed806d1326)) (q (w 0x10ec25d8efd09f2 0x153c01585c51f92 0xe92071c43f0136 0x37dc1cf4137878a) (w 0x1ba414190948687 0x153c0158fc90b8a 0x11ec1bc8ec69327 0x6c4c9877b08fe))))) (q (q (q (q (w 0x3f24175843b0136 0x264e2a783ef0056 0x19c66182830dd1 0x1d724edd0851c5a) (w 0x2d8c23d818106ce 0x264c4ed877b08fe 0xbac35d908507de 0x10ec27a84bb1dfa)) (q (w 0x153c3f9802b1f92 0x26c00d843f01c6 0x2aac2078a908137 0x280c6fb83a281c7) (w 0xe4404d443f940e 0x26c24e8c228137 0x1d768278a8a8977 0x2b2456884e71599))) (q (q (w 0x264e0f483268fe7 0x1ad437482850e49 0x3f243d886cd00ea 0x26c366802b0b8a) (w 0x1b0421844bb8976 0x1c9624e8c608d6b 0x26e04d84bb0d6a 0x24840088e9f127d)) (q (w 0x2a7a25dc00f12e2 0x2ada35acab313ca 0x1ad43988aa313ca 0x1b9c15c86ec8d6b) (w 0xe4e1c9899092e3 0x26a04bc097006d 0xbf4552409b8722 0x2d8e7fd81e093b7)))) (q (q (q (w 0x11ec23f83831a79 0x31866df8a2c987b 0x425a681c15f1d85 0x2abc54c8ac3080e) (w 0x54e0ab81529a1b 0x94a0abccdb155d 0xe961d283a10546 0x9e63b882790ed9)) (q (w 0xe3e024838f0471 0xa5268dc369064d 0x391e12c8df785ba 0x3a7e5618ce3155d) (w 0x26663a78ee91331 0x2b22761c40f1555 0x2af2765cab30816 0x1845434e3b9c76))) (q (q (w 0x1845444efb956a 0xddc1934061956e 0x1cec7654a8987de 0x120227fc7ed09fe) (w 0x299c52947918f22 0x2ca45888acb14d6 0x32ac5a54b29956a 0x426c65589b29d97)) (q (w 0x29dc6288aaa9367 0x345a7acc7d71ec2 0x307c6714d1783fa 0x3dcc5e54f619796) (w 0xc9c1c080c69ecf 0x3545e54f6f865a 0x2b244c78a8481ab 0x1ea404d4f7394d2))))))) (q (q (q (q (q (q (w 0x3ed63e3832a9f4f 0x2e8c4ac8b4b1dc5 0x266c4ca89531952 0x20f43b08b2892b3) (w 0x26cc4d489af12a6 0x3ed414783289653 0x1cc478d4ee38f8e 0x29c45688aa71ff7)) (q (w 0x3f227ffcb21165e 0xac2e290279dc6 0x3e9c21d904d0136 0x12ea7d3c09b0d92) (w 0x40c6034806b00ce 0x40d6580903515f9 0x3e9c21846f58dea 0x3e9e39d8af88863))) (q (q (w 0x2ca474f903d95f6 0x277e03889de9653 0xeaa825c02f155d 0x10c604d84310a9e) (w 0x29dc555872f1389 0xbc77d806114ba 0x26c3d5843080c3 0x25c43b1409b8722)) (q (w 0x98400844318dce 0x40ec2078aa484c3 0x3dc454c49c5959e 0x2be45328ac315f6) (w 0x31f663e876094ef 0x4261968109064d 0x2cd277dc40f159d 0xf7479649c5938a)))) (q (q (q (w 0xf9c47690a29ee3 0x153c2e28fc911db 0x40ee04d801b0056 0x2a7a826c2650769) (w 0x2a8a82dcac9081e 0x10dc5384fbf9f7e 0x8be11782c0886f 0x2f3664a872f1799)) (q (w 0x4186550840f1595 0x41be5938c7d1665 0x41de5088c7d164d 0x41ba83cc33f0fd1) (w 0x31f459b507d876e 0x1cec57d50879656 0x2b2c60d8aa0a113 0x423683e83aca117))) (q (q (w 0xa5284ac2570759 0x2a92117c257045e 0x95c6fb4efb9df6 0x2cb46db89e89bef) (w 0x2c9c59686f3164e 0x29f40ee8a629b6f 0x13fe27f87e8a137 0xbb423c836f1575)) (q (w 0xb9400950a18da2 0x429640c864b08fe 0xd9c4f489a51515 0x2c9c53780eb0df2) (w 0x1af459a8ab91666 0x3ae74e834f2142 0x1b1c842836717bd 0x429474e80eb0d76))))) (q (q (q (q (w 0xefc56940eb8c72 0x269655e8b37210e 0x12745efcdb71669 0x1cec8454db78c72) (w 0x3f541d64e9d8fd2 0x421e69e847ca10b 0x13fa55acc7d1569 0x269458090411352)) (q (w 0x31f6172847e89ff 0x37de7ea8df700b9 0xdec1d682ad08f5 0x341c34e508b87ba) (w 0x41e44d4895313ce 0x1eac82e849d2143 0x37da82ec7af093a 0x640f686cf0966))) (q (q (w 0x192c32780128d9f 0x195432c80129bef 0x42ae1bd8326a153 0x26a856c0c71321) (w 0x153c00d86071dc2 0x42c63038ee0a15f 0x18144b890a915fd 0x6c77050a9a15e)) (q (w 0x41ba859c6070a9e 0x2a2c5998ab9078a 0x42de59e8f02a16b 0x18e424e87bb1575) (w 0x185c8548aff0f66 0x6c5114abba166 0x153c309805d0c0e 0x1f5c1db90a4a167)))) (q (q (q (w 0x1fa44d38bc30752 0x193c31c8b3313f2 0x1e6c39590b30c9a 0x42a400d849d05be) (w 0x19cc33a90af1bee 0x153c309805d0cee 0x19ce854849d1846 0x1aec1d780eb0fed)) (q (w 0x195c32c84c113f2 0x181c00d849d15fe 0x58c0ae90a9215e 0x153c55d86730c6e) (w 0x2bfc32b8bde81d7 0x42a431c849d01d6 0x19ce13b8aa481d7 0x41fc00987571f35))) (q (q (w 0x42bc32d865d1002 0x196e0758611115a 0x2b3c39d8f1b1911 0x2c9c59a8b1f14de) (w 0x130435d86c71876 0x3ac57f8abb0a9e 0x195c6db90a90cb6 0x2b1a075d0a915fe)) (q (w 0x195e58b8ab11ece 0x97c1418fb52095 0x171436283ab16ae 0x1b0c260860d1f92) (w 0x2ad232dc0eb0a9e 0xbac14a9047076e 0x3b8c27f81ed005e 0x277c32d8ee104d6)))))) (q (q (q (q (q (w 0x181c31c801b093a 0xeac00c86c50d72 0x183430b8fc90b8a 0x3ac2a786c30982) (w 0x7b607587a90f5a 0x27e2135ca230135 0x13044b886bf2142 0x127421d860d1bee)) (q (w 0x3ac30286390a9e 0x97c04d44ff83da 0x196e3028b3b0dd6 0x9ae303801b04d5) (w 0x12744f1865b205d 0x9ac25a81ed0c72 0x11e2135c4ff1f92 0x9aa32dc47f0f96))) (q (q (w 0x4172135c0eb0f56 0x130436486bf0fea 0x153c27f89df04d6 0x9ae0f680eb0c72) (w 0x111a27fc80b1871 0x1efc004406180c2 0x288c27f865d80c2 0x130436486bf0fea)) (q (w 0x22b4308861713be 0x181c2a7801b04d6 0x3ac3d481ed01d6 0x9ae7ea83b083db) (w 0x2af48398b711a2d 0x29cc5958ad31552 0x153c26046079646 0x3ac3d681ec8ceb)))) (q (q (q (w 0x7b636184c081d7 0x19de1758fd50529 0x3f2437686091445 0x423235fcfc904be) (w 0x288c09d894104b6 0x6c24e809b0d7e 0x17323fac6171f92 0x41da3fbc03b006e)) (q (w 0x35bc12d83ad076e 0x3b8409d86090fee 0x26c81d8efd072a 0x185c7e4801b093a) (w 0x3ac2e0854f0f76 0x95c835480195fe 0xeb43c6877b13bf 0x27141748fd5187a))) (q (q (w 0x1fe46b786d10272 0x200424b84b50c16 0x127457f84f50f76 0x1704075854f0036) (w 0x183430b8fc90c32 0x26c35f8e849003 0x127440086cb096a 0x3b82400c6170036)) (q (w 0x278e7e48d6f0c12 0x1d543fe878d0af9 0x1d5c83e822e8eab 0x12746b781390026) (w 0x1b44174860b0c2e 0x125c3aa8fc9096a 0x20042a784f50fea 0x2cea3aac01b01d6))))) (q (q (q (q (w 0x127485a47578e96 0x7a483e832c8f1b 0x1b443aa87570f1a 0x171424e87f5096a) (w 0x1d5640086171f92 0x12d404d89e31d09 0x6c24e87550d96 0x3a7a3aac6170a9e)) (q (w 0x411c2238f59183e 0x4c0bd865b065a 0x1d343bf82850506 0x2d5c4b88d6f0e56) (w 0x3f242e2801b1676 0x1b141d5860d0c2e 0x3ac305854f0f5a 0x111e3aa86c31196))) (q (q (w 0x11fc23d83871a79 0x196e40a82eb1faa 0x196c3abca771605 0x1ebc594465b8f5e) (w 0x1d940879071134a 0x1bc036817b20fe 0x111c32d8f5d027a 0x170400d849d0c16)) (q (w 0x185c7e485c50c32 0x1b1402588cb0c1a 0x1eb41d580170d86 0xeae3aa80eb0a9e) (w 0xeb410a828b0581 0x15f412d84bb206e 0x4ec30481392062 0x288c27c84b50d92)))) (q (q (q (w 0x23b435f86310dea 0x171400d849d072a 0x18341d586171f92 0x3ac2a784f50f5a) (w 0x10c466b42158eaa 0x125c305813d00de 0x127410a809b002e 0x1eb41d586170c32)) (q (w 0x1d543d4875501d6 0x8562cc84648137 0xeae5438c511595 0x111e53181fd152d) (w 0x3dba232c68308fd 0x163456a44f987ce 0x7f4822465b95d2 0x299457c8afb1532))) (q (q (w 0x4265ac81088d7f 0x31237aca071c75 0x2712062c7c50f7e 0x41a430580e91f3e) (w 0x13d424e87bb0b9a 0x35bc26084fd20ce 0x3ac7a9861300ba 0x3a62a7809b188e)) (q (w 0x1d5656783cf1515 0x2bfa3c6cb3320de 0x1fe457f40e981d2 0x13f427a80e90feb) (w 0x3d4c3098c470982 0x34242a7809b01d6 0xb041618fb281d3 0x273c4ae86af03e6)))))))) (q (q (q (q (q (q (q (w 0x341c4fc90a7067e 0x1b3a3fcc63113ce 0x95c3fc88172116 0x35bc318857d0026) (w 0x182c309813900ba 0x3ac00d849d1ea6 0x12fc8338c4709ea 0x130407486c903da)) (q (w 0xea2367c09b0a9e 0xd344d9833f12b2 0x1a1c3e5881713f2 0x1b40bd8431042e) (w 0x184c7ae813d00de 0x6c24e8f530c16 0x13f48338c4701d6 0x7b425f8019002e))) (q (q (w 0x153c26080e90d92 0x3a43d486cf0136 0x1dec4ef83ac81d3 0x2c7c3398a6e842f) (w 0x1f8a1a6ca0d146e 0x419c27a801b042e 0x182c09c88ad07d6 0x153c25f80eb01d2)) (q (w 0x8ba10bc09b188e 0x18c42be801305b6 0x35bc09c82170d9a 0x419c27a801b07d6) (w 0x3ac074860b115a 0x26c623854f097e 0x130427e87f48037 0x3a430e801b09ea)))) (q (q (q (w 0x26c623854f01d6 0x10e4456401b9a12 0x197210bc01b01d2 0x85c09e806f0862) (w 0x182c308861d002e 0x12fc36481ed188e 0x3ac04d854f0982 0x1ea4074801b09fe)) (q (w 0x26e648801b8036 0x3a600981390c15 0x26e00d87ab0135 0x2c9a075c37b1321) (w 0x2d320f6cb1f1906 0xa3c20142178276 0xea602d8f5e845f 0xb5a21cc28f1f91))) (q (q (w 0x214a16bc8531172 0x109463e44f58e8a 0x15f62ed8f9e89fb 0x354a220c60f0881) (w 0x1d3c6f54631a0ae 0x58c2a286368cbb 0xebc3058fc90882 0x126a339c13b1446)) (q (w 0x32a40f646cf89a2 0x1fe661087ea8feb 0x126c37385790861 0x2dc46ec47fd8a56) (w 0x20060fe8de305ea 0x3fb24accefb1669 0xcfc3f5499187be 0x3efc398905a934b))))) (q (q (q (q (w 0x3a524d9c7ed0fd2 0x105484b49c591fa 0xbdc1cf49cf9532 0x2d5c4a049df878a) (w 0x25e46548c8293c7 0x2ce24fcc55b0aca 0x25ac4d54ab58bce 0x2adc5a58aa29577)) (q (w 0x2ca6268803a956f 0xeb259ccbc318a5 0x8242204bdf8846 0xc8a611c8190b3e) (w 0x116a61cc0af079a 0x6bc6194c7d879a 0x123c2654cd79032 0x2f0c78f4d098aca))) (q (q (w 0xe643704d5392a2 0x3424265888f091a 0x215c477890b083e 0x1594019817900ca) (w 0x23be2b088ea883f 0x1a726dbc19d0ce1 0x3a0a6f5c4af0e1a 0xa0c79d4df79e22)) (q (w 0x127465d801a9d07 0xcc01886b08037 0x32ee12f805c8063 0x1104742c7170411) (w 0x34d274fc59f1032 0x2d720fdc1fb0e8a 0x18fc3208b411e22 0xeb40998cba9df7)))) (q (q (q (w 0x3c7e1f38efd875e 0xb94212867b08fd 0xab43754f5d8e9e 0x163a7afd0390f36) (w 0x28ac6e64f9b9246 0x3bf46b383ec9f67 0x12bc29d869c87db 0x5b442989230b1e)) (q (w 0xeca491c66b0cd2 0x15643564fb58c12 0x113e007844e9f7f 0x3f2412f8fb50dd5) (w 0x97c3744fb587ce 0x40c67ea8efca05f 0x419281bc52b0d9d 0x182451c503984ba))) (q (q (w 0x2d5c78283b31282 0x40ee1f3844104be 0x411e4698d171b65 0x2ae41df87d71336) (w 0x261c59e8d7ea0bb 0x411e82389a89aff 0x37aa82ed03b20b9 0x18da835c70d167e)) (q (w 0x41be5a08b5d0286 0x28dc50689d70e8a 0x2f0c0fd8efaa0e7 0x35fc4d489a71952) (w 0x3c7c8398ceaa0ef 0x234c68b8c8899d7 0x33ac55c8bcb1336 0x18fc320906b20ee)))))) (q (q (q (q (q (w 0x275c82e8b1515fe 0x2bbc3448a37141a 0x361282ecb331afe 0x9141d14d859472) (w 0x265439588dd0dd6 0x102c1df8bcb1ec2 0x182c08c8d851572 0x41742928aff206e)) (q (w 0x4176599809b0c72 0x19b281dc60f2075 0x41ce5a0858f032e 0x2a9421a84331cfd) (w 0x41cc2aa87431e36 0x3c4402a8b5d1252 0x32a45e1894b03f6 0x1fb44d489a7135a))) (q (q (w 0x28dc50689d7080a 0x3d7e40e8f5ea0e7 0x269c09c8bc316e9 0x1d343a787e91cfe) (w 0x14942cd8f5f0e56 0x41ac8398f1f00b6 0x13943b3903b162a 0x2ccc5678d7f0d12)) (q (w 0x411c7544b7594de 0x2b3c82e8b751572 0x32da5bacaef14de 0x69c63a8aa51d96) (w 0x1cac3a6874f1cfe 0x20642208e9f05d6 0x40ec55c860f07de 0x165c26a8d7098eb)))) (q (q (q (w 0x109c73f4d718e9a 0x14946c24e9f884a 0x35c474f8f1f169a 0x3b2e31c8aff206e) (w 0x4a74fce7b1d3d 0x361409c82631cf6 0x3c7c5a683ad0a4a 0x2cfa7afc3dd1d3e)) (q (w 0x7ea59fc9870e1e 0x40ee837874517c2 0x411e84f81851cfd 0x1dfc61f817b18a9) (w 0x275455289990e56 0x182c82387bb0dce 0x35c4733903b0a4a 0x2bfc31f8641206e))) (q (q (w 0x28dc50689d70c72 0x26c7af8ab920d6 0x2dd463a8b15167e 0x2ccc57786d10d12) (w 0x19a23bfcb1f14de 0x32224cccb150b1e 0x252c49149d5996e 0x3ecc4cd899f12a6)) (q (w 0x275c3f487ed0e8a 0x2c548358a37141a 0x24a44cc49238d12 0x2f0c4a58a2b00aa) (w 0x275c49189a7135a 0x2cfc344906b146e 0x26a465489d49247 0x1d9c4918743180a))))) (q (q (q (q (w 0x248e57f868909ca 0x248a494c9e51911 0x31d47af8ab90efe 0x29bc3688aef16ea) (w 0x1dfe5998b1f0d12 0x3c6c73f84351549 0x1cac3a6874f159e 0x185478f8fb51d96)) (q (w 0x97c83289409247 0x40dc2e38fc90176 0x27ec1618aff0ba2 0x183458a8ab514aa) (w 0x266474f8ace9333 0x248c3f689af107a 0x18541f38f1f080a 0x1d3c3dd82189247))) (q (q (w 0x9740f38e2d039e 0x171c7e480bb0fee 0x18e457f85d1206e 0xbac81c89409333) (w 0x40dc2e38fc90176 0x2bfc30a83ef0ba2 0x2ae44cc9063159e 0x183452a8b151246)) (q (w 0x29bc368877f156a 0x1dfe599809b163e 0x2b3c5528e211989 0x26662088df69247) (w 0x2ccc3aa8d1f1245 0x3f52491ca8b03ba 0x275651c8d430a4a 0x39fa491c92314dd)))) (q (q (q (w 0x35c4343874f034e 0x167c32485d71846 0x1b444918aff1032 0x5b433649fb8efe) (w 0x3a2c7cb410b1e 0x2f1c1da865904c6 0x250455ac13b0ce6 0x3a7c4ea8aff206e)) (q (w 0x248c4fd802f1572 0x1dfe3bf809b0da2 0x14a43a689970dd5 0x248e21a84331cfe) (w 0x265e6a490051281 0x4e44eaca231f91 0x265c3a6874f1cfe 0x36ca4fdc9230ce6))) (q (q (w 0x2c9c39d8b759e36 0x2ce44ae4c23963e 0x2c7c5938db31bc6 0x334262acb3314de) (w 0x2c7c5938c758e76 0x2dd65ba8ace9a3f 0x39623bfc77f18a9 0x38b449183b30272)) (q (w 0x97c78289411a86 0x132a6b8c8ad07d6 0x215c2d48bef1216 0x23543a288fb16de) (w 0x345c78d82fd11a2 0x2ae4644868903fa 0x28342728acf1ae2 0x190431f8a6f146e))))))) (q (q (q (q (q (q (w 0x2bfc04d9037162a 0x2bbc61d86390c22 0x2d5c6e24d718c2e 0x22b43bd825f1c5a) (w 0x25926e2cb590fc6 0x235c462894b0796 0x3b4c257874311a2 0xd340fe82f51e36)) (q (w 0x28dc4eb8aa512b2 0x29bc5678aef163e 0xd3449183ec869b 0x13943b38611162a) (w 0xe5458f8d710fa2 0x1b4430d8dc51516 0x39ec73f48d78efe 0xd341f6818d0866))) (q (q (w 0x2a2c46b8c69162a 0x13943b383951b8a 0x1dfc6b8861b0fa2 0x278a1a6c6d1163e) (w 0xca419380b50506 0x327452a43ed86d6 0x345c7168aa507da 0x252c58a88ad0ef6)) (q (w 0x18445ac87e311a6 0x3aa454589a9135a 0x2b3c1a68ab917ae 0x1dfc6b8861b14de) (w 0x1dfc61d86d1163e 0x29ba1a6c77f0c2e 0xd34593873b16ea 0xd363bf8c3b163e)))) (q (q (q (w 0x29bc6118c3b159d 0x32a40fd8b4087db 0x41ac59f899b16ba 0x2c5431f86410fa6) (w 0x275c7e48aef0882 0x1bc43448a37141a 0x5ac336477b8286 0x7ec602858e82d7)) (q (w 0x32a45d1894b124a 0x266c4ca899f16ba 0x2c543e9906b167e 0x275c2728aef0882) (w 0x1bc43448a37141a 0x29bc599877b0286 0x35ac7e486d1163e 0x31541a687670e2e))) (q (q (w 0xd3438983ec8b1f 0x7a414a434d8b1e 0xfb61f282e904be 0x3e9402e458f8882) (w 0x1dec29286ec8ef7 0x235e099860a8eff 0x14ac73d865d01d1 0x14940b0805c8cbb)) (q (w 0x25962928a389247 0x2f2c11c83771305 0x19c03580250072 0x14ac4c4403991e2) (w 0xe0c0d7848280d7 0x1a0c774905291e3 0xfc27949e3834e 0x78c12e829496eb))))) (q (q (q (q (w 0x78c034803883c7 0x284a01cc1e9193e 0x2f5e295849b192e 0x23c419789e3018d) (w 0x278e1bb88191776 0x3fe2611c8191775 0x5247344c558032 0x1d141d3839f109a)) (q (w 0x6ec0de8d350fce 0x325e3d285ab1b4e 0x264a6b8c1e91fbd 0x278c5674dc587ca) (w 0x182a4f1cc9f1796 0x190467585251b0a 0x19742c78b150c7e 0x78c4a0458f8c72))) (q (q (w 0x1faa675c25f1e0a 0x28ac7d9884709ea 0xfb227ac63f0c82 0x27c5c643ed8e2e) (w 0x2e2c2df87d703a2 0x269c4a989311786 0x3134387858f1352 0x2ccc58f868920d6)) (q (w 0x1b1c5708aef095a 0x1bc4626458f869a 0x1b1c5708b1f0b1e 0x163e5778b33069a) (w 0x16fc2db80af18d9 0x24c450f8b54971b 0x2b3c628899b12a6 0x9b41748ceb07be)))) (q (q (q (w 0x1a2451b8a0d13ae 0x1b1c57084ad163e 0x361632e8a8b069a 0x12b44a88ba716a9) (w 0x25744d38f2e9cd3 0x211c42987451cd2 0x3a7e34488591ac2 0x2d564a9893116a9)) (q (w 0x313474f870f1336 0x1a2431f864120d6 0x36142204e9f895a 0x3b2e38b84409b0b) (w 0x2a2c74f8b151b0a 0x28344eb86390b1e 0x1b1c5708b1f146e 0x163e5778b33069a))) (q (q (w 0xba402b89e31571 0x5cc64b49e383d2 0x34d43f38569078e 0x369c2d481bb037a) (w 0x287c1e3cb8b0b6e 0x254c4988ca911ba 0x17d44f1899b132a 0x28dc50689d7043a)) (q (w 0x2bbc2568b1f0d12 0x2ae41a686c715c2 0x2ccc1d4826d0612 0x237c1e349e38b1e) (w 0x269c4a989311952 0x361625686891352 0x24c465488dd078d 0x13d44cd899512a6)))))) (q (q (q (q (q (w 0x41ac626870f1b0a 0x11021e3c4ad0d12 0xc241e38b1513c6 0x2ccc577858f1572) (w 0x28dc58f86c715c2 0xd3410e89d7141a 0xf1c58a8ecb0bea 0x275c10e85f50612)) (q (w 0x2b8458f8a37141a 0x2bbc599834d0d8e 0x2ae21e3c58f1572 0x2bc67749e399b6) (w 0x16a40eb882b1096 0x224450f8b8b0b56 0x278c4cd89531262 0x28dc55c82f70d12))) (q (q (w 0x28ba4f1c9d7141a 0x2a2c4f188590e1e 0x2bbc256858f078e 0x1a241a686c715c2) (w 0x3f221e3cb33163e 0xda4552458f87da 0x34d40f982030472 0x26a44298ca90e8a)) (q (w 0x28344eb84f5108e 0x28ac320863f146e 0x1d1421e49e39e02 0x28be4238dcd10a6) (w 0x38b48478cc31281 0x399c21e4d8580b6 0x1cac2bf8d849b9b 0x28bc0cd8dcd0ce2)))) (q (q (q (w 0x32a44a58a1f17ae 0x278c4cd899f12a6 0x1904806804914aa 0x26c58a8aff0c7e) (w 0x1c5c174860d03d2 0x28344eb826d00ae 0x1a243638ae1146e 0x163c55c8b33163e)) (q (w 0xf1c7e4834d078e 0x7cc731838e8337 0xc747698aff013e 0x413c70c885511a6) (w 0xa3c17a8acf12b2 0x33ac55283b707be 0xba404d89fb0cba 0x18e43638fc90e2e))) (q (q (w 0x7121c7ca8b1666 0x51c0328321116e 0x30fc69689df0e8a 0x36cc17b83c5082a) (w 0x28dc50689d7145e 0x18fc13686d3163e 0x266c42a8b150c82 0x254c50f899511ba)) (q (w 0x2b8430684631336 0x2c7c344834d0d8e 0xe3c7e48ab91516 0x2ccc1a683c70336) (w 0x2ccc37c8c4c8337 0x25621c7cb1f164e 0xf940f48a891a36 0x269c3f58fc900b6))))) (q (q (q (q (w 0x2c7c39d8b331672 0x269c5a58db2878f 0x3dfc56783771aa6 0x2ccc37c83c71572) (w 0x287a1e3cb1f0e76 0xf5c4b4884712a6 0x1be45048b7b0dbe 0x1d7c59e885887bf)) (q (w 0x214c45b83de8b1f 0x1594153817900ca 0x269c0f68a0b0fd6 0x275c1ca8b3912ba) (w 0x1a245708a37141a 0x2c9c2c78b1f0e76 0x15944e2851a87bf 0x2e8c0f686dd0fd6))) (q (q (w 0x26744ca8ca912d6 0x3d0425584a11336 0x2a2c1ef8ab9216a 0x1cec1c78aef078e) (w 0x1a240cd8b270df2 0x28dc58f8ae11666 0xd3436385f5141a 0x20641f7847a8337)) (q (w 0x16ea1c7c2ed06ee 0x75c1d243c78626 0x265c10b8ace87bf 0x1cac3a284051bee) (w 0x28344eb87e90fda 0xdf452a4217946e 0x27c7e7832f033e 0x19ac2df83b7029a)))) (q (q (q (w 0x252c2208b150fae 0x9f43788217135a 0x2e2c6f5869d03a2 0x275c4a88ba71786) (w 0x1a244b084ad146e 0xe5418486c715c2 0x2ad457f414d87da 0x3c7c38a8217932e)) (q (w 0x1fa43f6872b080a 0x536599814d134e 0x2b3c1db809f2045 0x7447b387d70b7e) (w 0x25445d38bc31716 0x2ae43638ae1095a 0x250a197caef0d12 0x53455c832f134e))) (q (q (w 0x124a0a6cb3315de 0x23ec17d882b098a 0x212c48b8e050a3e 0x21646b081d7108e) (w 0x25445e18b8b1bd6 0x85a197c4ad0d12 0x2ccc5708c4d0de2 0x16fa10bc40515de)) (q (w 0x266c5178931015e 0x41ac6268cdb0e1e 0x1cac10b8ab90832 0xcbc4d387e90fda) (w 0x12b44b0814d1516 0x2b845998aef0d12 0x275c5068a37163e 0x66c1a686c70bea))))))))) (q (q (q (q (q (q (q (q (w 0x18645eb414d8da6 0x265c38b8fc8842f 0xcbc09d89d4865f 0x1fa43f6872b080a) (w 0x33aa197c14d0336 0x1f5c38b82e9076e 0x254c00d82171f92 0x2c7c34489a91952)) (q (w 0x2ccc19789a71786 0xe210bc34d029a 0x2f5c23181e91986 0x26a44d38ca91786) (w 0xba4567809b1252 0x185430c8f670e2e 0x1a240a68ab91f92 0xd340cd8b33163e))) (q (q (w 0x2bea01ccaff042e 0x347c599414d98ea 0x3201cc19b0072 0x34220cdcbb506de) (w 0xbdc5414217921a 0xfac675432f9562 0x106617487130cba 0x39fc295808500cd)) (q (w 0xef45e3860b0252 0xbf41d3839f0232 0x2b3c552824504b2 0x7a461d8d1b0f1e) (w 0x2ae42fa8b591d92 0x394435044938832 0x4a2250c95111f6 0xee4651845d033a)))) (q (q (q (w 0xe7c47a82530006 0x2a2c17b83b90942 0x275c36985f50926 0x185c57784ad141a) (w 0x2ae413686c715c2 0x67c05844938832 0x14479381d70943 0x16dc388808d1c7e)) (q (w 0x252c350869d0b7e 0x238447289531262 0xb5461d8acf0926 0x21944b788b7117e) (w 0x20cc0328b4110fa 0x1f9c3a28e2d109a 0x1f4410e87670e56 0x28344eb87130da6))) (q (q (w 0x186c34484ad146e 0x2c54320863f04da 0x2bbc3638ae10c22 0x124e31c88ad0c2e) (w 0xc64057887d0b49 0x16a464b81bb105a 0x16dc69a808d0f4a 0x32a446f86a10b7e)) (q (w 0x26a44d389531262 0x2a9218cc6890fd6 0x102c20a8acf0336 0x2ae42498319080a) (w 0x2c5431f86410832 0x186c456861104da 0x28344eb821d0bea 0x185c57784ad146e))))) (q (q (q (q (w 0xd343638ae10c72 0x66e57f8b1f0072 0xc6645686051add 0x37fa20cc4191159) (w 0x16fc6f7866b0296 0x26b44988d571296 0x2bfc49489a9134e 0x22b4308826d162a)) (q (w 0x275c36987d10ece 0x2ae4249c4ad146e 0xe430b8aef0832 0xd343638ae10336) (w 0xc6638983188833 0x2ae430b849315dd 0x66c57084190632 0x66e01c834d0d8e))) (q (q (w 0x256218cca090a71 0x369a20cc7bb1876 0x16dc5058e690376 0x254c4988ca918d6) (w 0x3a6c5ff89a9134e 0x2bfa249c4ad1a0e 0x22b413684930832 0x28dc50689d7043a)) (q (w 0x2bbc5938ae1163e 0x66c1a686c70072 0x8e201cc0390c2e 0x31a0cdc37703d2) (w 0x37f447d434d802a 0x11fa20cc951118a 0x253a249cfd5084a 0x1d3c33d451f96f2)))) (q (q (q (w 0xa145b045a585ca 0x1c4617b8ca08cf7 0x25723c7c2b7075d 0xd4c6f188e58832) (w 0x24a617a868903ba 0x1dfa01cc0391669 0x25923bfc1eb0396 0x404c41149438e2a)) (q (w 0x2ca4b2c8471c0a 0x139c580496f811a 0xa411c499795fa 0x27561059006938b) (w 0x278e80690151e59 0x41a24fdc99300b9 0x7a402e4a2f8072 0x2f40d589669507))) (q (q (w 0x22b2544c5ed06fa 0x2ad61bb83f31326 0x28bc7d786111041 0x246c4754bd78072) (w 0x121c415876d0ab2 0x31ac0f68ca50dba 0x21246ab8e7712f6 0x269c4d589531952)) (q (w 0x2a944ac8e9b1352 0x2bbc5ac81e91a36 0x17d430b861b115a 0x1cc43448a0d13ae) (w 0x2f5c59386f3163e 0xe45968a2f0d9a 0x2ae45a58aa4890f 0x1b3455a848697af)))))) (q (q (q (q (q (w 0x1d8a243ca2f0072 0xb6c48e86ed0aea 0x1db216dc71b00e6 0x2e3c4bb86ad1a66) (w 0x1cc45c4894f12a2 0x25545484bff8d12 0x2f924aacd2b1556 0x15fc34487310036)) (q (w 0x254c654897b0eda 0x28ba00dc9a91356 0x1f8c5174be58c22 0x325e30e871898eb) (w 0x28bc5f2882118ea 0x186c7e94ca38072 0x8140e28cc49987 0xa8441788a3116e))) (q (q (w 0x424c1cf8095037e 0x237c5f68bf3091e 0x269c42a8ca91122 0x102c17b8ce31352) (w 0x2a2c50689d71572 0x330c04ac7310d12 0x2cb45678ca3076e 0x1b3410e86d3163e)) (q (w 0x123e2438a2f0072 0x3a6c57f87bb12b1 0x1b2c36680450036 0x2c9c3798b1f067e) (w 0x123e01c8b2d091e 0x123c417c5df15fd 0x2d2a247c0390d96 0x141455284c31402)))) (q (q (q (w 0x2f1c00785a31bda 0x44c08a8d4d0346 0x33ac4a08ab901b6 0x22b45da82e703c6) (w 0xe0c02286170c36 0x40dc2ef8b2d0e62 0x123c30884870136 0x1b2c58f86cd145e)) (q (w 0x3e5178c970072 0x33aa451cdbb1b91 0xf8c45682e70ffa 0x28064d487ee8ffb) (w 0x86a007c00f15fd 0x1eec0e6c2b5039a 0x2ffc0e882950472 0x26c37980450bbe))) (q (q (w 0x254c67e8238856b 0xb9c15a8afe9947 0xe0c30d88ad176a 0x1b343658a2f091e) (w 0x2cb40078b27163e 0xb0c65142b58072 0x20dc5e689a903e6 0x11ea651c6f320f2)) (q (w 0x330e45687dd05ce 0x2d2c2028ab907c6 0x1eec00d8aa51d36 0x1bcc57f85df056a) (w 0x2cb4398800f164e 0x1142478383163e 0x28bc01c86cb0d9a 0x186c7e987e2801f))))) (q (q (q (q (w 0xad612f8f048037 0x3d542d1856f0dcd 0x33ae3138718891f 0x31d400d83b70129) (w 0x1b3410e8821159e 0x2cb458f8487145e 0x6e5f286d30072 0x26a449888551b69)) (q (w 0xbdc05683551696 0x6c3fe8ab91b66 0x121c5458a2f0d9a 0x2c7c01c8b2d0e62) (w 0x3c52a8aef0136 0x355c62d89b0812b 0x26a44d388550832 0x2a9404283551696))) (q (q (w 0x283481b87bb1282 0x78c57f82f7146e 0x1ff45da82e71572 0x1b3430d88ad012a) (w 0x121c5458a2f0d96 0xe459687310d12 0x2bbc00d809b163e 0x28bc30b800f14aa)) (q (w 0x387200dca2f192e 0x316472b89b10f4a 0x2e9c4628d571712 0x1c8a04ac35f12a2) (w 0x27240bb80430536 0x3ec3358bed0ede 0x25744bb89a701f2 0x2b404a886f128e)))) (q (q (q (w 0x28dc506861715de 0x1c8e0cf835f0e62 0x2c7c52a84e5159e 0x184458a8b270de6) (w 0x2cb42438a8b0036 0x1b3410e8a2f001e 0x38d23fec0390d96 0x7b45f682f905f6)) (q (w 0x2e8c5c78ca10fd6 0x20942dc84a7125a 0x1a2451b8a0d13ae 0x2c9c3798b1f0e62) (w 0x132c3fa8968904b 0x38fc12289091702 0x275c0e881d7052a 0x2c9c58f8731141a))) (q (q (w 0xa9c20f47f58b52 0x1fac0f68bed1f9a 0x2da45d18b8f16f2 0x20943fa869f129e) (w 0x28dc4eb863f0c82 0x1bcc58f87310d12 0x381462c42a7964e 0x254c49888b90d1e)) (q (w 0x2f344d4829b05a6 0x107e37988371a8a 0x9b417380ad054e 0x186c4568aef176a) (w 0x28344eb821d0c2e 0x1ff42268b27163e 0x13943668611162a 0x121c5458a2f0d96))))))) (q (q (q (q (q (q (w 0x2cb400d800f14aa 0xec45eb42a78072 0x10146618c3d06de 0xa343ee87e10fd6) (w 0x132a1d8c8ad050e 0x7b40eb87f59b52 0x26a44a98ca91712 0x20942d485ab0762)) (q (w 0x2b3c056841f0c7e 0x22b43918aef04da 0x28344eb821d0c2e 0x2c9c3798b1f0e62) (w 0x6c1538be5162a 0x3c5968a8b14aa 0x1b2c27286cd090e 0x1dba007ca2f0072))) (q (q (w 0x25ec39a8d350536 0x3c59a401b96de 0x2b1c5e58ab0801f 0x7b606d80368073) (w 0xa6e57f87b3001d 0x2592153cd171549 0xe841cf8147037a 0x16fc38787a50b52)) (q (w 0x12b45c58c4d0b6e 0x37ac4ca88dd1262 0x1a243eb899b12a6 0x107e6b58e7a8763) (w 0x121e17e83c51de9 0x1b36456871f18e1 0x1c8e68b8b7118dd 0x11e2153c2a7163d)))) (q (q (q (w 0x149481647fd85ce 0x25961bb8eec904b 0x28be0bf81890229 0xffe5b0828507fd) (w 0x27fa51bc5291311 0x55c53f49ff8d22 0x2f5e0f48d1a96c3 0x2a5c53a8c591485)) (q (w 0xa640b3887297cb 0x2bf20b3c45908b6 0x2bf47728af90e5a 0x2a8c68b8a6c90e7) (w 0x15d42974acd959a 0x3c2c2039008987b 0xe8262dc2fd077e 0xf6c3054c7191c2))) (q (q (w 0x31d61a98a8a87b7 0x325e56f873b15c9 0x2c0a67ecfa3151d 0x12445564d1ba112) (w 0x347e256903e8923 0xf420a835b19bd 0x353627a8e9299bf 0x13bc03d84ad13ea)) (q (w 0x1ee5158e9109e2 0x1ab450e874316bd 0xa6a277c03118de 0x27dc27a44f18f5a) (w 0x20c444681a10cd6 0x252c4d58a271ab6 0x13d6515896316de 0x13bc2638a2716bd))))) (q (q (q (q (w 0x13be344803103f6 0x3e32446cd5b14ca 0x19ac0b48a9903fa 0x26a446984ef0c82) (w 0x5a644689ad1296 0x29945158e9109ea 0x1b144a889cd143e 0x271c44644ef8d12)) (q (w 0x28ac74887d30e1a 0x13bc4ae84f5934e 0xf241d844ef8d8a 0x7ec4c384151cea) (w 0x356c5328ae71532 0x273450f8a270062 0x254c6548ba31296 0x13bc4cd8995133e))) (q (q (w 0x3532277c6890d8a 0x28ac748807b0066 0x287c5328a27007a 0x24544a589ab139a) (w 0x258c5b789511786 0x1b143448af712ba 0x287c0b48a648067 0x28ac7488951139a)) (q (w 0x13d4362868915ee 0x273a03dc6c515ee 0x234c5328a9906b6 0x13bc019807b1336) (w 0x1b0c56b86c515ee 0x2abc22687af0067 0x2b9a03dc29b09e2 0x271c51389f70762)))) (q (q (q (w 0x2b5c56183bf0816 0x13c4557807b02d3 0x2ff203dc29b0d86 0xca4193809f03a2) (w 0x62423e44ef895a 0x6bc2f781151de6 0x258e2568cde89eb 0x29945738a99149a)) (q (w 0x1ebc27a8ad7139f 0x204c025837b07de 0x36430980c893eb 0x6bc2f78115022e) (w 0xdcc36186c50096 0x2ff61b08ca6943b 0x293453f82f7078a 0x1b1450e8a6515ce))) (q (q (w 0x6243c84a1d8d12 0x17bc08a86871de6 0x1b140258387035e 0x273c3c8c8130d86) (w 0x2b5c40986c5143a 0x1eb430786c513ea 0x1eb4557829b0d86 0x3c440ed49cf8536)) (q (w 0x25445e18e771716 0x41b426288d10e1a 0x2a6425687231a2e 0x289c4fb8ae71586) (w 0x273c56b868914ca 0x1ec36187ad0f5e 0x1eb4557829b0d8a 0xbdc653407b8536)))))) (q (q (q (q (q (w 0x29945618a7f06ba 0x273e06090268e47 0x26a44c38a2b1119 0x234c4a88bc316de) (w 0x12ac84b88d111aa 0x293420a8cdf06b6 0x2bdc53289c71532 0x1b1401787af139e)) (q (w 0x205403d860d0f52 0xcea446caaf0536 0x223456b433b995a 0x223614d86c30f5a) (w 0x3041c085e902f9 0x299c5ee8d1682fb 0x29945618a99149a 0x1ebc0be89cf95ee))) (q (q (w 0x1b0c557804b005e 0x18343d6888d0d8a 0x1ee14d87a900f6 0x38dc03d8e130535) (w 0xa6a03dc29b0f52 0x265c03d888d961a 0x27d63d48b0280f7 0x33ea03dc29b00f6)) (q (w 0x139c5814a1d8e06 0x1ebc14d4a6795fa 0xa6c3d6807a97bb 0x3be077809c80f7) (w 0x29b4551905f156d 0x1cb45954a6d964a 0x265c5814aa3867e 0x2cdc21b8bfe956f)))) (q (q (q (w 0x1ca62a98728886f 0xa412c80731e29 0x1ce15d821a8053 0x2c963d690991605) (w 0x425a595c1d702cd 0x22325b8c6bf16e2 0x3b24456407b80f6 0x3fec54c4bff900e)) (q (w 0x32b65618a651606 0x13c47d68afd0f5e 0x353614d807b17fe 0x29b264dc6f31935) (w 0x354e5988a6d867e 0x2ffc405837b1da1 0x36143d68cac9b0b 0x2ffc6a68bdd1aa6))) (q (q (w 0x2bf2656c29b00f6 0x369c4484d4d97fe 0x1a7413e81bb05fa 0x254c2568b8b1532) (w 0x2b9c3578bfb15ae 0x26a44a98ca90062 0x2abc39886891a56 0xc247d681bb9606)) (q (w 0x13c46a64bfb9a9a 0x22326a6c29b00f6 0x2ad40dd488d995a 0x2be40ddc21d0612) (w 0x353444686c909e2 0x13c603d829b17ba 0x74c2db488da096 0x2b5c77b8af6956b))))) (q (q (q (q (w 0x2a8c5eecae70d12 0x13fc4058d910de2 0x39a44d34cad8ece 0x271c51389f719c6) (w 0x2b5c3838705155e 0x2b0c5738a7f17ba 0x3bda5eec6890e62 0x36443788d07067e)) (q (w 0x35363b384ff1016 0x2c0a6a9cddb1b11 0x2bf4656ccad17ba 0x1b243628d8995f2) (w 0x13c403d829b111a 0xd1c0bf8b8489e3 0x1eb4278488d8906 0x13c603d86110536))) (q (q (w 0x22b45ac82910fc5 0x1ea42784d918c36 0x12b455a44f18536 0x2b0c1cb8a4c9b53) (w 0xe5e5578ae715ee 0x1ee03d861709e1 0x2ab45798c3f152d 0xec456b44f195e2)) (q (w 0x2c044e38a2713ee 0x105454c4aad955e 0x13c45568aaf1606 0x2c8c61f8a9e89e3) (w 0xedc2788ab31642 0x1cac00a8f3b1ede 0x151441282670dda 0x17cc80b80590e2a)))) (q (q (q (w 0x99e3d6837b0752 0x141a278c3f11d71 0x107c62a859b09c6 0x11c2788d6b0c6e) (w 0x1f3c7a982670be2 0x1ebc1d4837b0f5a 0x329a133d04b00f6 0x1eb41334507878a)) (q (w 0x2ab62a5879e84cf 0x120a61fcd6b0c6e 0x30fc62ac16302ba 0x1ec13382ed070a) (w 0x4f400a80ea84cf 0xacc3b2806f2092 0x152c30587950f3e 0x13c431b85530a8a))) (q (q (w 0x1eb4825807b04ce 0x4f62a98aac81d7 0x99e09e8c550c6d 0x3ae03d80eb05da) (w 0xdec1c287ad2095 0xefc1d840eb81d6 0x28f45698e3b15ca 0x2b9c0b489dd142a)) (q (w 0x2c0a0b4caaf1602 0x2abc4e7cb01139e 0x5a657c81690be2 0x271c51389f70761) (w 0x2c0456b8ac3077e 0x277657c8ae7140e 0x2c0a50ac6891b51 0xd6474649dd93ba)))))))) (q (q (q (q (q (q (w 0x2f2c4d08a4d107a 0x2c045038a991586 0x2c0c4ee8d19140f 0x5a45578a3d95ee) (w 0x5a63e787af0f5a 0x2c0c4ee85f1140d 0xbc1c089ce955b 0x1ebc5578af9147a)) (q (w 0x1ec07581690f5a 0x2b444958a5681d7 0x1ebc5564169966e 0x8cc177492b955e) (w 0x45437687650f32 0x1bc036817b1d76 0x152c1ed860b2092 0x58431b85530a8a))) (q (q (w 0x313c03d8329064e 0x640f742338752 0x165c3c984e30486 0x27740228b870a12) (w 0x1ebc7a98233005e 0x3ac40a83a900f6 0xe041c4802e8467 0x20544958aaf0466)) (q (w 0x281c581423381d6 0x205411987af155e 0x2db4194423381d6 0x1eb411943db8f4a) (w 0xe840b986468467 0x2a741b683da9257 0x2374495832f05fa 0x266c4ca87451262)))) (q (q (q (w 0xefc2058f610ad2 0x2c6456386570072 0x27f45168ae91562 0x17d45868233162e) (w 0xea40758815189e 0x2640aa80c68073 0x8ce1af8e2a81d7 0x2ada197c8911c31)) (q (w 0x1ea458687ad0072 0xd441aa8a468073 0x1e741618d4a8caf 0x3d844d0872b107a) (w 0x2b0a495cac31796 0x293454c892b06b2 0x17643d4867f1606 0x1ec40987cf0bde))) (q (q (w 0x1202495c7af0072 0xaf415d879d0d0a 0x90412181c90436 0x258c532468585da) (w 0x29342eec5dd1532 0x1ea43328b0315ce 0x17ac02486850bb2 0xe440987cf0bde)) (q (w 0x1f3c2ec8af900f6 0x258e01c807b1026 0x7bc24182911aa9 0x90412181c91f8a) (w 0x2ff453249cf85da 0x24ac3d7896293bb 0x258e1b08ea49257 0x1f3c2ec892b155d))))) (q (q (q (q (w 0x176601c881300f6 0x1774119837f14fd 0xefc17e87a91606 0x17bc5268ac31532) (w 0x176469f88130cca 0x1c5c3b245dd8072 0x3ca4495c79f0f3a 0x11040d8806f00da)) (q (w 0x204c2cf868702ba 0x142c24a843a93fb 0x167c619810b170e 0x1ea44fe443b9026) (w 0x29fc1bf8a64892b 0x1ea4581823319be 0x293424a8ad7095a 0x2b0c1df881300f6))) (q (q (w 0x2b5a24aca9905fa 0xe041c4843b0e46 0x177456183bf092a 0x176469f807b0d12) (w 0x1ea459144958072 0x2abc24a8af88bbb 0x299224ac7ad0f5e 0x1a2456b8a7f0a0e)) (q (w 0x1eb425b8af9155e 0xdcc7b6837b070a 0x17641a78d3f092a 0x265c4fa40398072) (w 0x375201ccaf90072 0xe21b9c8170bde 0x10ec4fe40398f5a 0x10ee40985eb0f9e)))) (q (q (q (w 0xe63d680391601 0x12564b88ebb0dd9 0x141e32b83591481 0x1f3a2ecc3890f9d) (w 0x1762391c5ef0702 0x17c47c845d98bde 0x2f2c73c8e9693fb 0x28b643b8128940f)) (q (w 0x28f618e87111185 0x29321cbc39714fd 0x26a442a831d015a 0x29fc520cb030fd6) (w 0x1d9415e823b069e 0x35d41db828f0e56 0x2f8c17487e30f2e 0x295e573861d115a))) (q (q (w 0x1bd45ff8807005e 0x1ea461d807b155e 0x2a7601c8bff096e 0x2ab63cf8d750b41) (w 0xba54ec7ad1539 0xa2c5564ab19a32 0x18744568be30fc6 0x2ac45574ac78c36)) (q (w 0x1ec54e8ac70f5a 0xe45ff88070f52 0x2a7601c86110f5e 0x2ac63e785010485) (w 0x2745738a4101c9 0x8c40e780251dd2 0x2ac41a787c90a12 0x1e5c395879f16ae)))))) (q (q (w 0x1bd43768609005e 0x187461d80cb155e 0x35d4271828f076e 0x184456387ad0516) (w 0x2d5c1c88bff096e 0x1c4c3f188ad050a 0x27401240cb900e 0x41c37681cf0c12)) (q (w 0x8643e785090206 0xe440658d190be2 0x138c3cb874f051e 0x2b1c3d6828b1aea) (w 0x22b41428b570c22 0x9638988070fc6 0xe403d8a9d0f5e 0xcb8f52))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089733908562725355524),(4,1153060608667066549),(5,136902218104978),(6,76473450290568017609162921),(7,1144050660432199899),(8,113261375938718),(9,113262785314974),(13,1914091971288031279),(18,345768926677956926284422900462315109826742),(19,878300893853974677),(20,2676409327467780016217121454974130179030663304),(21,14228693186),(23,1144037462735388731),(24,196819494387719),(25,186345937206804360590266516907048083602758360543789115),(26,9334926305739763105938),(27,106663500767378),(28,76171514150220320147669178),(29,109414427410578),(31,145138219417609),(32,145140366901257),(33,145140367032329),(35,11275534473),(36,13423018121),(37,13423149193),(42,15089778950057228369924),(46,13691617436),(47,792320012116377257676477235225),(48,628946084140235195777438613672),(50,14942214005766452543494),(51,106663500832914),(52,106664373272722),(53,1071985918628880557),(57,1035932929870848162),(58,9372063014105919160488),(59,193137990638882247014594314246),(61,1049465171914481850),(62,65289853509024612403929224),(63,1153060609002537121),(64,1139516821147672730),(65,1067476271016558792),(74,8458032230904208303257728384630790),(75,106663500767381),(77,129758010237125),(88,10182836931263069331474),(89,10182981046451145187346),(98,616566683710492424974672396448),(99,954848893111279762),(100,954862087519248530),(101,75264524637604168913813690),(105,1252017190694215698),(106,170982447259707),(113,7084387493899240202298),(116,67103463590368790980288686),(117,116558635663509),(118,963870386017198226),(119,64684246675878904845205651),(120,963870386419851410),(124,84628386424216047893815318),(132,9335029894578506596505),(155,94905288791508336031121434),(158,1153054011328929968),(166,8634040066643705258078),(168,15384854791045540691988),(169,9445602264933326889115),(171,1711485518628233269),(179,29231214808626033813761762493379106538569716686866),(180,42208100508816394930209512782628872245),(181,12986944728737795006495),(182,210015244001311),(183,1270064574820999191),(190,616558824954601489610138919048),(205,58337349310489194053025928),(208,10625612834976808796184),(216,864779649745649816),(217,1008894837821505688),(218,1008911880453079196),(219,1008911880453062808),(221,2832539042360670473914344444932023932882395239),(226,1342130966160039973),(227,128451984121095870547787811),(230,126456052408487),(233,187473309876274),(236,93090424327064095132295193),(237,188186834760201105790816354310),(240,10773132750418941878306),(241,71335294173751263377039523),(245,94569275629730),(246,968380583385440407),(247,98967590576290),(248,98967590600869),(252,1585320401457127453),(253,1612358492499599401),(258,10846928735012546469922),(259,10847144907794660253730),(260,77380144857966262831554733),(266,72846562295390820097409222),(267,1837520880340107335),(268,1035927981531660455),(269,1035927981531652258),(273,129660651731338809508601876),(279,9298023808193998921884),(281,37782068102216657018437657),(292,186923084324932),(304,7600900822769125843102),(307,5192920853160968390143532212879536),(309,7527140881267734954138),(312,1558297154224300058),(315,2515273827054778924394453972156422),(316,1657386792661942317),(333,136355080093915),(334,1720444884227596335),(339,93700901641122295193231401),(340,886454532439454422123831173156),(346,8670956106328527184019),(354,1765453939715137602),(355,16712073328),(357,65289927228437014676447380),(361,11215908654132681343016),(362,11216124826914795126824),(363,2271823013599736708748040867020806),(364,11216124835161333661736),(365,42208120910083054572565086587309072540),(375,864788446912544936),(376,1080961229026328744),(377,1121502422638174372),(387,119988027662287466500734994),(396,4036884103174352600383045021661798129329340455),(399,122608164495519),(407,4612127416275209461810),(413,14130485214428430385174),(415,1080992568865448047),(417,14130485216627722174506),(419,1144028117624897718),(420,12148048029),(422,954852741670437013),(441,1121523865665151129),(454,614082641869839596455638401188),(455,72846082585455016682102953),(457,614076294640320205283031974036),(459,554661822953484026463621677118),(461,1720444883556851791),(466,6369414459848786694579663816376346),(468,138553499222189),(469,14020579443897260810346),(472,20771276732800358498564779153345789956),(480,113261375897751),(483,102761830983068566870712357),(485,11363487112521276825641),(492,1541621604640814286542195166150660),(493,12544632748019657908275),(495,52178243255081260602010120081843200026),(499,112162871140533),(502,8892389092256921264297),(503,112163139592373),(511,76171108344352201986490524),(512,1135019818724311220),(516,96717644530287048760139807),(523,1612350796187099174),(524,126034132639500296744484900),(527,1085496717511090332),(528,5152326320066331323638861588832314),(536,76775645045663053291045066),(539,2832537680732478580796173116858929725049765991),(540,120410818977957),(541,345768261901677472565150383358143488401600),(542,1716011112648785982),(543,475423985896274857265220370458),(544,15101288620),(545,1144019871287689398),(546,131957302050973),(547,7822239234750920949799),(551,927837192025522216),(561,1711504210326356093),(562,77379554431527874224160944),(579,37782916823580283876319273),(583,8855500134100294574284),(584,7822257256847622438975),(585,77378779596215884910551200),(586,1062978718233215141),(592,683372220534966501408489250834),(593,186922681606211),(600,11953868503918762827842),(603,102266796671027),(605,628949711139081997844359790750),(606,954873085387014293),(607,116561924366530),(608,116561924391109),(613,1468216364308684866),(614,1468229558850871362),(622,1035941177416278210),(623,1035945575462789314),(624,1035945575865450695),(625,1035945575865442498),(627,69827377897575),(629,14462675234789779685392),(630,12101573072443377524806),(631,56826302738912110654931017),(632,106115221594269),(634,42540346742246319529917885509111324808),(636,616558220159672806966648078482),(638,77380144655277889911382176),(639,1139547610761879745),(643,7084360455804640763959),(648,13577312605487772573765),(655,2974053),(668,7343049350197241128486661276581930),(671,15680218895398507987012),(673,981897982089142466),(675,130305752391836),(678,9445818464106941358256),(685,1657386792527847503),(686,210015244394575),(697,1058468521871622306),(702,72846082666531905810735257),(704,479133691420857509088199139048465979457540),(711,68726657818669),(712,6815701749346197538292087801585689),(720,1008921229322191048),(721,1080987069898670284),(722,633898146565729629324275212449),(728,14757800629119163580434),(730,1603328202158407701),(737,554663031731783739946193559688),(745,136903762026520),(748,9445854489604955381913),(750,136904633729126),(752,1139547610761666747),(763,869297544567750809),(771,5152311464786228860986334154571889),(790,138553499271380),(792,1062978717293699247),(803,237713202851774099552966148102),(811,864774695164502069),(813,8265096218101628436561),(814,72846488553452171605598395),(825,9298158932676165722259),(826,14228717765),(827,596758433086051435240213528740),(829,1071985916615434396),(834,348489191426502555652509748026813879492744),(838,195717969240100),(839,195720317820963),(843,1715924790650994720),(844,1878069769795158066),(852,314474552710824718271183757351),(858,945858734049547451274579796062),(863,108207494967681381460934766),(870,1153060609002791099),(871,968384984049549507),(877,3121467),(890,9371810782839703068731),(895,1117021365884412015),(896,517250301749835605489713145393023891324932),(904,1860040527677186101),(908,139104127639708),(912,138554573168874),(913,9445854489604955480217),(914,1135043461647220933),(916,138554573168812),(931,562167573919715776909369585446283225726982),(938,1116998272784769085),(939,76775423657701023589777576),(942,1116998272919437369),(943,195720250826797),(944,1603407919570575428),(948,14056689230934203318292),(949,792315781318802524586279108640),(953,25692699203085725853958164),(957,8080592741425252499626),(959,584378731015118026148848926885),(966,76171477274750967472357444),(967,846779546028302490),(968,5050916748836432516157463646879897),(979,237501088940082),(1017,9298240003516906070080),(1018,193140409413007300944476553220),(1019,8191327264457073377426),(1020,572025879535648830),(1021,113262516879511),(1022,58337681405931763935813792),(1024,314469112544483325104764657705),(1041,14351864145614343290884),(1042,130857656082637),(1043,14499438098204019703812),(1044,1769969080590188548),(1045,14647012050793696116740),(1046,14794586003383372529668),(1047,136354006114457),(1048,14794631044877875544068),(1049,15089787958356128956422),(1050,27985420396),(1051,572015983461122086),(1052,441399498229973028),(1053,3514709),(1054,3547457),(1055,229253677752355),(1058,3252489),(1059,14315015698961427202052),(1060,3416427),(1061,14610163604140780027908),(1062,14794640053176776130566),(1063,14942204997467551956996),(1064,15495535255487798001684),(1065,14351918195407746891782),(1066,3449141),(1067,14610172612439680614406),(1068,208915598319661),(1069,15975150601404246343700),(1070,72844901930781155104465056),(1072,2285845),(1073,3252501),(1075,3350805),(1077,3252503),(1080,3449113),(1081,13356523699734483656778),(1082,2793753),(1083,3186971),(1084,3219739),(1087,124825206662251983023669283),(1088,130869835760325128897200163),(1089,127243058301481241373081635),(1090,126034132481866612198375459),(1091,27985420401),(1092,2064508),(1094,42540448075059223766066435597719175335),(1095,233103042428978),(1096,231453774987314),(1097,235302065684530),(1098,3137883),(1099,3547451),(1101,3219749),(1102,3252517),(1104,3252519),(1105,38387453497865138430500917),(1108,3449129),(1109,3481897),(1110,16980336812),(1111,3186987),(1112,3219755),(1114,3285291),(1120,3383643),(1122,3416373),(1123,15532428756830967447588),(1125,13624737989),(1126,3547445),(1127,2924855),(1129,3449143),(1131,999919527357014173),(1132,3547447),(1134,3383611),(1135,3416379),(1138,108504708255088173711245348),(1139,3416411),(1140,229256563482677),(1141,12175256455500821782597),(1142,7527127368819182772372),(1143,12175278980096028401733),(1144,77379554359467530467483801),(1145,1715923141182242890),(1148,15975173135897138233376),(1149,229254751731762),(1150,3219787),(1152,17),(1153,3252549),(1155,3187015),(1157,3252551),(1160,3449161),(1161,3481929),(1162,3514697),(1163,3187019),(1164,3318091),(1166,1139541563380416668),(1168,1035941175671111782),(1169,1058466322579816597),(1172,38387342839913744695730217),(1173,42540448193913860576739585414705561773),(1175,29319919496391667548069913),(1176,3449173),(1178,1535781355110703154),(1180,927840490963058740),(1181,1053948976305422442),(1183,1144027566728003710),(1184,136352462291090),(1185,8892389109850718036131),(1189,3514721),(1190,4178627041120646882134491092492329),(1192,3416421),(1193,3449189),(1194,14094177265709348806766),(1196,1144050657680343103),(1197,1468216364308684869),(1199,15532653962653879164969),(1200,4685936919366223913033),(1201,3136315827835799674905),(1202,918840439003750548),(1203,65289410679062857581273236),(1205,3481963),(1207,10182981076687983411221),(1208,129758144315567),(1209,486445390309769289),(1213,3481969),(1214,927841590474686518),(1216,242661032745497172557686931464),(1217,927847088032825408),(1218,117660764618898),(1219,1603350193733214249),(1220,130857655943341),(1221,1058466322244468931),(1222,1612349146650714147),(1223,1387144423317872681),(1224,1067459227311104173),(1225,846777897163530409),(1227,1135039061855035495),(1228,517250301749753892078388006708163721084932),(1233,3137905),(1234,14094393464882962882622),(1240,210470662604424519479910858758),(1241,945862965659049147835735859294),(1242,37782916625420250870333460),(1243,486442641329258546),(1244,1071986469458288813),(1245,118761551593629),(1246,1459212463790161989),(1247,15532464787827211018276),(1248,15532644931812305838116),(1249,3023205),(1250,55617229322867031479206024),(1252,1720568580225638479),(1253,819747501359243321),(1254,1603418372716699653),(1255,42540184500303976298019991545980461192),(1256,93997598262078939068661795),(1257,563009331411722281),(1258,58337459986447837324140680),(1260,945890769034245210117151350866),(1261,136351656140851),(1262,4340851632656476214343784989081625),(1263,11585118262331840045098),(1264,17613853160288775911932482322849480708),(1265,968391030826508441),(1266,1720444882952609847),(1267,138554573144173),(1268,195720318378052),(1269,23690453100),(1270,14094177265709348806750),(1271,628946084324729659211004526738),(1272,8744810636617775857818),(1273,3136275284443835736089),(1274,16711860350),(1276,38387564223372725196677199),(1277,7527118359970660556956),(1278,9187383865151929393300),(1279,13355951675504417628234),(1280,1891581669866717246),(1281,14094177263506634293307),(1282,1603343596932210761),(1283,38388006895667805627547673),(1284,1342104577746755623),(1285,1612358492768493606),(1287,12986944728737795022873),(1288,623991299749885082857206480954),(1289,1085498367852232860),(1290,463917496366866482),(1291,8892402629444485013660),(1292,1032561981787847661557481783300),(1293,633898146676441593120836821086),(1294,68727060938832),(1295,1603350193397932105),(1296,462798143642073377909074563627525817286660),(1297,104466155413658),(1298,1711436585461260333),(1300,170980635459634),(1301,208915598368797),(1302,14351972229807048187922),(1303,7969853728537095381128),(1304,2292152470062705267505270049783812),(1305,3456766604104390090580079209756419800803966982),(1306,1035945575865442501),(1307,1071985918628978861),(1308,1062978718233223331),(1309,1121499673456353444),(1310,242661032893111665791353634836),(1323,1569465522324283998855826958164018787055425091624606613554),(1331,1144046261109760103),(1334,4868357730334884096100090279493735),(1339,70730646913605598702796927),(1345,918833841128644764),(1348,8301940156211544694937),(1357,72846340934460285912662152),(1361,76775645036653097404719207),(1366,633898146602654643219580125360),(1370,441399498229973042),(1371,1144052859925086311),(1373,3137899),(1378,1531273906789720089),(1379,77380587593332632793604296),(1382,767595366990482119991082410043),(1389,130307833209004),(1417,242661033077579106528583368726),(1426,9372067517705546530984),(1428,968384434159239314),(1429,239462111712264469002336358348481760792121526676840466),(1436,27985420395),(1437,1071986469458452675),(1438,3121509),(1439,68726389317673),(1440,14462598659850004201478),(1441,1582191371073917402547305542893572),(1442,2089281327771555914135819929124868),(1443,1711436585125814325),(1444,1711436585461358645),(1445,1720444884026351671),(1446,869299194237984922),(1447,869298094323507353),(1448,18776927656597554358921924727409786884),(1449,210564865859637),(1450,573051790662001742953534478264864646152196),(1451,1062978719374139562),(1452,139101912670389),(1453,1541621601013594069809542570573828),(1454,14499483139698522718212),(1455,1582216129875072045039775274549252),(1456,1711485518628683901),(1457,1541591888941272553707278082113540),(1458,229253879316500),(1459,93695551328666912121307177),(1460,3481957),(1461,3984938122718229372978),(1462,186926976639058),(1463,3481959),(1464,4746653364356956512055689738698808),(1465,272379151208766884959312298022),(1466,99141657449598617896943640),(1467,1630363545428901930),(1468,3383659),(1469,563010433741979690),(1470,4612181473215237333045),(1471,1630371791967707210),(1472,1630365194897940522),(1473,1342104578082299938),(1474,113262516822174),(1475,75264524574546076341141640),(1476,195720318345252),(1477,1603335349118509092),(1478,56493914013862674656262134948499079172),(1479,3383655),(1480,562982392772861988),(1481,1603340846676647972),(1482,1153060608667033781),(1483,186923084324869),(1484,4685954936513512489010),(1485,138554371817629),(1486,11400367093718708535338),(1487,195719982514212),(1488,13208364209366475857993),(1489,3383679),(1490,846777897163399321),(1491,3416405),(1492,25692182694251661986512916),(1493,959370087072440473),(1494,25692699185069677875593241),(1495,2924885),(1496,25692699261632521009700884),(1497,3615944689499939045396),(1498,139101912703165),(1499,75264524646595421894131848),(1500,1058467972921188506),(1501,77380144655277889508679840),(1502,14093884482799194873915),(1503,33249260510079333622497321),(1504,2548021),(1505,3416445),(1506,13134590733973505613865),(1507,1058466323385409690),(1508,169881123831858),(1509,208915598417979),(1510,4685981960860928294960),(1511,1139515171880214682),(1512,77380144655278989221634208),(1513,227057674731582),(1514,12765570287405265018909),(1515,846777347407716521),(1516,1925044882429983957060518835195988198909772343714011807750),(1517,210015244378174),(1518,37222724842579855931146783215317819495),(1519,869298094726373546),(1520,197370860912702),(1521,139104396091548),(1522,102766516906484831129059382),(1523,272377942098479829593042075689),(1524,210562987048992),(1525,194072326029406),(1526,1612358493171146790),(1527,196819494158374),(1528,196819964190790),(1529,1612358493171146822),(1530,3121493),(1531,1121513417821560985),(1532,77380587593332631719747760),(1533,23204159875855985918319398117998081865738642841640),(1534,242661940067096224629841535001),(1535,1139547611097424053),(1536,4611956265194912890916),(1537,1062978718233108643),(1538,1720444883556876367),(1539,113261375971486),(1540,5),(1541,309514631529470910843974991898),(1542,869297544769216676),(1543,22817710085),(1544,11363577187812560371741),(1545,1582186424452580546205703156662278),(1546,196271349284926),(1547,2941285),(1548,851281496790900884),(1549,1720444882952658999),(1550,1603340847884443689),(1551,3137917),(1552,25703719020),(1553,72846082535912671397879968),(1554,70124486727690471777525896),(1555,9445818463007429755055),(1556,72241877839983394625495176),(1557,93696436745360302324047897),(1558,495455339551440964),(1559,1603468390025469988),(1560,1139516820946329748),(1562,68010047216050380687458440),(1563,209463542431794),(1564,93090424349583742737874973),(1565,139104395944129),(1566,1076488967493869762),(1568,136355617038435),(1569,1153060609002741948),(1570,139104395894977),(1571,14228742341),(1572,57491281268285435705404506314727538692),(1573,68726725296196),(1574,563009333962121289),(1576,208915598417973),(1577,25502392427),(1579,3984938119419493163028),(1580,1531270608053510169),(1581,4612172442925231693850),(1582,11437260579666835972118),(1583,16118471665027722502496899308154044420),(1584,193529079644177),(1585,9445818463005819003055),(1586,38387453335714659312222246),(1587,38387453349225458194333734),(1588,139104395993275),(1589,195720251088973),(1590,1724210337328127398455371941068804),(1591,13208332681418425950249),(1592,15495544278082228994074),(1593,959370086870974617),(1594,1116991667460038697),(1595,959372835851509917),(1596,13577366650332568428592),(1597,13577312605488510935113),(1598,96716463925153882997784605),(1599,231454446207012),(1600,209464213651492),(1601,1612358492768493638),(1602,486442641329111076),(1603,210563725279268),(1604,16644759606),(1605,1148557009375559868),(1606,70730351788226115544768659),(1607,1724175665335251888982071854546948),(1608,2031847),(1609,12987016787980630630425),(1610,1720444884228071518),(1611,9371999941715869622344),(1612,186923084324937),(1613,13577312605488443564073),(1614,1585320401457127449),(1615,25502916733),(1616,227055728476210),(1617,326709956828387455570597242065455250464862),(1618,1612349146650828835),(1620,3449191),(1621,3137895),(1622,23204159875855155252246460569134417626488571306087),(1623,38386863053415099488682022),(1624,33249260510079333622521897),(1625,1139541013624791229),(1626,1585329197751713865),(1627,13208364209366475661353),(1628,93090424309049696622772249),(1629,1058458075168858268),(1630,940939010721994268070910845010),(1631,1720444884228038750),(1632,1032507282617020698194937790500),(1633,626469296813757789356646924457),(1634,11363487116369903132708),(1635,1612350796187099206),(1636,11363464596172608782377),(1637,9187383865151929393302),(1638,1878059875398467634),(1639,563003286043983904),(1640,572025879535640670),(1641,572025879535648862),(1642,25703718972),(1643,8892344075503443386521),(1644,1724940787072729168),(1645,208915598368821),(1646,13135054675108634132578),(1647,42540184240299690497366575717697265689),(1648,1603343596931948585),(1649,1720444884026400827),(1650,71335294308875746953150634),(1651,4685981958111276613694),(1652,4685981958111276711986),(1653,139104127639777),(1654,58337681405927365620793497),(1655,186922681573396),(1656,129758144053359),(1657,1657393389933281360),(1658,1139543212849717450),(1659,4686035980413466746902),(1660,230905831325756),(1661,563012083211141200),(1662,9371999958213174616116),(1663,11363464597822077575204),(1664,3984978655114875707442),(1665,9445602264932790018197),(1666,32644797429120939409686569),(1667,15705358435),(1668,1468225710895726663),(1669,255),(1670,767592345487634868557942423608),(1671,102266795630643),(1672,441399498230013988),(1673,12986944728737325310021),(1674,11437274092115052650534),(1675,11437445232199628939305),(1676,1153058407294771353),(1677,1144042962574762087),(1678,7822248249101095469202),(1679,881484038617951225741583229001),(1680,16980385964),(1681,16980287660),(1682,6166585413865649138679527527186440),(1683,38387564232380472663433271),(1684,245135098992517561557031370756),(1685,14094177263506634424379),(1686,11585127268431583174682),(1687,1720444884228071486),(1688,1071985916682657962),(1689,7969898771128894758983),(1690,196819964190758),(1691,72846562326919315621159088),(1692,1058459725174702275),(1693,557140121141952939102823506070),(1694,123156108107928),(1695,16711843924),(1696,1736788),(1697,1058450378654703779),(1698,1720444883825385566),(1699,14093884488297558581339),(1700,1071985916682657955),(1701,96718677547955176495046704),(1702,42041886256207887627432520281328623689),(1703,8560293671679284551816),(1704,1153060608667033787),(1705,115759333137980367646924825),(1707,229255422844996),(1708,139103993340097),(1709,1720444883153936415),(1710,1720444883153903647),(1711,11437481256048577101871),(1712,208915598319645),(1713,1067481766225600674),(1714,1071986469458534605),(1715,1139539911093215405),(1716,1153060608599883932),(1717,132507057873052),(1718,1135012671898730661),(1719,1062978718233223341),(1720,64080005230593712703373458),(1721,5152326321881675633140641840980141),(1722,9445818463007429746864),(1723,9445818460807802511536),(1724,77378373745326615895974041),(1725,1153060609002922172),(1726,77379554463065167451775136),(1727,563006582632587305),(1728,9335137974922652352688),(1729,65289632134584929007206536),(1730,9335174026261807243445),(1731,65289410679062857581273238),(1732,2832539047345802845330570098572941806301298868),(1733,8633891473697612832933),(1734,11437260581316170539046),(1735,1144037465285902431),(1736,1153060607526084773),(1737,14499618266382263214146),(1738,131405465313438),(1739,1751954682080706564),(1740,202317723713553),(1741,15436791907),(1742,4058747612061388652585),(1743,186922681647181),(1744,16711680064),(1745,16711860326),(1746,16711860323),(1747,1724210330074572507794143667339268),(1749,1541621599501957116888347532460036),(1750,1004406083547381919),(1751,210563054059570),(1752,38387010757986372278476850),(1755,1585320400517603357),(1756,1270046982970499095),(1757,1878054926186668085),(1758,1153060608600088769),(1759,193520556818449),(1760,1703910586891928834940339568640004),(1761,15121510078609214046209153087049875460),(1762,842274297536159913),(1763,16711860278),(1765,9445872512798752776298),(1767,11437553315291949621270),(1768,2318613),(1769,16912932988),(1771,572019282264440900),(1772,93696436785893249061896230),(1774,1008926177527169213),(1775,4685981958111478136905),(1776,235851754487888),(1777,13208440772759499759657),(1778,13577312605487772540976),(1779,14094366441079263076446),(1780,14647124667723489001476),(1781,1603350193397997645),(1782,869295345141883030),(1783,1585320401457225801),(1784,869299194237984938),(1785,1878054926790713394),(1786,1139516821349032106),(1788,115463853326510728799469599),(1789,1032507282617020698194937790505),(1792,1376296),(1793,117572721930475793989894150),(1794,14351949740946371952644),(1795,16644915299),(1796,14093884491596361588791),(1797,13171227499348166475796),(1798,1612398076529352807),(1799,1400655222199984169),(1800,14093884491596093153335),(1801,16913473660),(1802,9187564034978299257016),(1803,1603340845535633449),(1804,230905830973493),(1805,1657386792662081613),(1806,93090424349583742737989661),(1807,1121528812863496361),(1808,169882935631925),(1809,37781330209933511476264980),(1810,70125113957525223174881433),(1811,11363577187812761837597),(1812,16711483432),(1815,1896074272699867186),(1816,12544348966809523101721),(1817,93694038668630720082337819),(1819,17047691390),(1820,2080894),(1821,9371810782839703584831),(1822,119989023854011543407607812),(1823,14499523693536048365572),(1824,31060344489174630292875169702933444581400336449540),(1825,1835104),(1826,84627943612281336904228872),(1827,71335294196275858717909156),(1828,1474612),(1829,2039862),(1830,96718677547956825762471984),(1831,6490680577825688097965428208623653),(1833,255041340459950029028301619241),(1834,4169446102448839639090),(1835,186922681409555),(1836,9372022455321329320094),(1837,2039815),(1838,13020446866),(1839,13208364209366475989071),(1840,10441199443482421362692),(1841,968391031027605652),(1842,792374714829109685930913316909),(1845,28134754036781940612997284530088870303296359809028),(1846,186923084324884),(1847,1139513522209980564),(1848,16710942774),(1849,871611341558262916286356455456),(1850,4259921471595435716387762557654132832283443204),(1851,1878054926387961875),(1854,54),(1855,136353267695774),(1856,17047150718),(1857,11476992165),(1858,77380144857965713075740845),(1859,99135717566478937183559705),(1860,38388006895682099480059957),(1861,9187564039926101582008),(1863,123159329726664),(1864,208915598368813),(1866,118479416146543790858043398),(1868,13208440770558865891363),(1869,1720444883825385534),(1870,115461049714214774791528542),(1872,93091900048575592447320089),(1873,911215751445790194745162973224),(1875,139104865656922),(1876,1720444882952659003),(1877,98966449619093),(1878,130857723322443),(1879,10920724722354997215240),(1880,70125113957525223174865049),(1881,1144051209583935583),(1882,231454110531634),(1883,1387139475112747028),(1886,64382716206256697879199880),(1887,9187325324954648723604),(1888,9187325324954648723613),(1889,7084387463658375430199),(1890,981888085410529426),(1891,123156108132504),(1892,1153060609002479789),(1893,1085497818096607451),(1894,767592345487607778782000635945),(1895,1067456478129332397),(1896,77380587588830130597200053),(1897,11437274093764252966950),(1898,23891640325),(1899,76473450484245892672528553),(1900,145655974592827369775372087065332959723524),(1901,15906349228),(1902,1724930340437008410),(1903,136901614280841),(1904,112162938249370),(1905,1121524412468011156),(1906,1630365194897940554),(1907,1139515171880214698),(1909,77380144857966264442167465),(1911,574473699433001613256558190728),(1912,107605761446326966176481300),(1913,534854781291855223646099546248),(1915,34156213174252132622835785),(1916,14056711752231344865312),(1917,4237314471934369296733670045335721765226201092),(1918,8670956115124821655739),(1919,14462751801482010001480),(1920,25502392397),(1921,195721459228708),(1922,986391685037899923),(1923,1585320401456848921),(1924,7822248249101095469207),(1925,1711436585125814331),(1926,1720444883556614191),(1927,1720444884227645487),(1928,208915598417949),(1929,11363464596172743024660),(1931,14093884482799194873911),(1932,70124486750212318741995656),(1933,4685968447310448222249),(1934,117269973957713831009583108),(1935,8670956115124821647541),(1936,1720444882952658975),(1937,1720444883153985567),(1938,11216124833512066236456),(1939,1585326998728319008),(1941,572025879535271996),(1942,959372836119945369),(1944,1720571878760570927),(1945,11437233557519181594646),(1946,75263602201309745218134152),(1947,7859218298442515480729),(1948,1071986469458370723),(1950,9187564043775398912153),(1951,11437553318590417379366),(1952,1711436585125765173),(1953,959366237774971033),(1954,1720444883556900943),(1955,93090424327065194845323289),(1956,1585336894333083728),(1957,11437553315291949621286),(1958,2039934),(1959,70125667485961969869537416),(1960,4706088545755149233812123208401032),(1963,35893517129199707563795977033854673032),(1964,1711473424000778365),(1965,195720318345284),(1966,5192893616666457123424463413010607),(1968,572025879535296571),(1969,563009333626552370),(1970,128656686538946),(1971,572025878461554747),(1972,75264524615078472987492548),(1973,14228709573),(1974,9187564039926839845057),(1975,75263454537274165730443410),(1976,959372836052836505),(1977,93095774477390448622878779),(1978,4686036004055584088123),(1979,38387453497865138430525490),(1980,314470019054511214022663528498),(1981,70126220762172394527023240),(1982,8389484612),(1983,4686036005156035239995),(1984,13356212885382383886434),(1985,1067409742240563273),(1986,10404224894390134603803),(1987,5192893617573557357036902855041192),(1988,8855247873140889280564),(1989,4686036004055584088119),(1990,11437553315291882373142),(1991,1873567271356948535),(1993,101716705083529),(1994,968380583385489559),(1995,633901773564607956040913002689),(1996,77380144655277889710039200),(1997,14315177848892333588552),(1998,77380144848943669944123561),(1999,72846082666532455566549145),(2000,72845197051658138817970329),(2003,1035945570563121259),(2004,7637866384454172639403),(2005,119860459299015),(2006,1139547610694770881),(2007,1153060608600137909),(2008,860289794953273506),(2011,210563859537958),(2012,4685968447312394436646),(2013,15101239468),(2014,112712022794402),(2015,13208364209366475874383),(2016,1067456477927940244),(2017,9445872488607349317780),(2018,103915929772194),(2019,65798368007487139863547262943834980356),(2020,14698586284),(2021,9335137999664885350570),(2022,2089298664070889265111775794298884),(2024,1607854893543809086),(2025,139101912670395),(2026,112163139592379),(2027,65893504672012992762839186),(2028,31132865413871204544430121),(2029,1153060609002741941),(2030,1121499673456353443),(2031,64080005230591513344573586),(2032,1085497818096607445),(2033,1139547610694721729),(2034,139102516650165),(2035,1153060608667197621),(2036,77380439852725414145786025),(2037,76473745636633229967982779),(2038,1067457577909444781),(2039,4685968444013859700768),(2040,8191327264457946112150),(2041,1080961229026295973),(2042,193140408490553001469529890822),(2043,117661570023582),(2045,4685981958109330333737),(2046,633898146676441610717519790248),(2047,623994323835375601401323315324),(2048,869298094726373530),(2049,96718677547956825762471968),(2053,1148557009375371445),(2054,968391031027835033),(2055,6936804533563641110676),(2056,76472491149944878255120537),(2060,8560212598639050645640),(2061,119861129420883),(2062,1531343734435389508),(2063,77380587494231998031388848),(2064,72846303896839356083912840),(2066,10920765254751643549704),(2068,9371810785588482990238),(2069,72846562340426815028764842),(2071,1071986469458370733),(2072,8670956115125022998715),(2073,71333744647247422305935524),(2074,1135039062929490047),(2075,8670956121172873871555),(2078,1053968771004227695),(2080,127248076626593098325008452),(2081,869298094457921700),(2082,1612349146919657510),(2085,9371954913421211107496),(2086,1058450378587398298),(2087,1116998272918429749),(2088,76473450493255290950525101),(2089,72846562344933714600403120),(2090,1071986469458403503),(2091,129758144225455),(2092,1035945570563137647),(2093,8486367065098930667583),(2096,8633941017688607113279),(2099,128107333427397),(2100,1144052860462170342),(2101,68726054101069),(2104,75264524673640661775818925),(2106,76473450493255290950525104),(2109,228706942173246),(2112,846776247090618516),(2113,9298212981914779746415),(2114,918840439607877802),(2115,633893007081312119729664778392),(2117,77380439803184168775884975),(2120,14093884488297558556734),(2121,94909827262577441050689562),(2122,855787295844196525),(2123,767592345487607844760214552632),(2125,954862088324022309),(2126,1616862092395864126),(2129,918837140468826260),(2133,1121502422705283236),(2134,524942193923181557990433161362),(2136,1004423127118627003),(2139,209465354575908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2466517 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39655786f5072d 0x392081c6f31ded 0x8ea118c7a90f5a 0x2ed41c28cc3111a) (w 0x13fc14682910c36 0x8c41c8cb25115a 0x1ea4065803900f6 0x2bf45518b70911b)) (q (w 0x272c5614a418dea 0x290657c8aaf1482 0x29b65988a6d1639 0x28ec6c287ad1481) (w 0x1ea44468d9116b2 0x223601c861b0196 0x3622520ccad15f1 0xe440308d190f5a))) (q (q (w 0x364408487ce8723 0x1ec44683910702 0xe430d80cb0f52 0x42601c86110f5e) (w 0x424404880b0461 0x15847e642318072 0x34d465183510812 0x2b0c57b8a9910e6)) (q (w 0x271c5138afb14fe 0x26a46548ae715f2 0x20f44d38afd1092 0xe4619f8d2b135e) (w 0x2bf41c880451481 0x12dc69589a91122 0xcfc03083891a0e 0x8c43d68b03155e)))) (q (q (q (w 0x202440580cb0f52 0xe5a030c0390212 0x2f7457c42318816 0x1863d780608723) (w 0x355c2af84891685 0xcdc06880cf0406 0x3b9417e83590402 0x293469a8bf30de6)) (q (w 0x27dc57d8ac31532 0x212457c89c7144e 0x26a44d388d31952 0x2bf457386f51a56) (w 0x2c0c3d78aaf067e 0x32c3d487ad1016 0x181a1cbc1090072 0x2cc43d7832703d2))) (q (q (w 0x24c41ed44898702 0x7a453b488d9352 0x1eb41c08489064e 0x1f7c03083970f5e) (w 0x202c06587a9115a 0x392030c0390212 0xd6402f40e58f5e 0x2b0c57b8a99149a)) (q (w 0x42668388fa80bf 0xa42868c470dd9 0x1f7416d81e3091e 0x186c30e88ad0fbe) (w 0x1ebc0228d191f5a 0x2b0a014c3890be2 0x3eb407242318462 0x3963d4803900c2))))) (q (q (q (q (w 0x1ec07280292095 0x1ea401c80610196 0xef4636889080f7 0x329470d86890776) (w 0x2bdc54c805f05fa 0x271c51389f71586 0x32a44bd883d15ce 0x34ac4d489ab135e)) (q (w 0x2abc02fcaf90e62 0x3eb40658afd0f5e 0x39601c806113ea 0x2d5c374806913dd) (w 0xc9c05a828303ce 0x22b43ef87dd0652 0x1ec7d780e50702 0x18406587a90072))) (q (q (w 0x3961c88afc80f7 0x2fec3448cb71531 0x1cc469589a91952 0x1ebc7d68afd155e) (w 0x1ea44fa807b01ca 0x32c01c80611f5a 0xe430887ad15f2 0x1172030caff0073)) (q (w 0x1d143f7407b85aa 0x1ccc5a040cb8822 0x1cd40ff86ae81cb 0xb6e0cb866a83ff) (w 0x3b6a1cbc3831d61 0x125c2a144898526 0x12f62e284bc8a87 0x3ea2475c53711d5)))) (q (q (q (w 0x14dc47749ef80e2 0x141e226850691df 0x3da237ac3950de9 0xbdc09b49f58b3e) (w 0x290638f9050826f 0x66a54ec6a71545 0xbdc4da419b85ce 0x2a8e40c8f96936b)) (q (w 0x19da476c05b11d9 0x1094845467780b6 0x169633e85a49563 0x3f0a0ffc69503fd) (w 0x1f847f5467d80b6 0x12ee00984ba8d2b 0x20023f0c0211b4d 0x1e416b480186ba))) (q (q (w 0xb5e3c8837280f3 0x273a3c8c611158d 0x36fc2c049cf9032 0x2b1e2b48bd88b03) (w 0x3482568c35f1c81 0x2a72574c80d1d92 0xdf48084a9d8ece 0xfc61f88b4e961b)) (q (w 0x1c0234ac6950bc1 0xf3c11947018e82 0x1c1c0ef8b888467 0x2c9605785b89633) (w 0x143259bc59b17f1 0x223a5a7c50b1ed6 0x1b143cb4b7192d6 0x2c0c7b38ac297b3)))))) (q (q (q (q (q (w 0x2f7655786390f52 0x295a0b4c169162d 0x1ebc37a86c5004a 0xc240b4802f100e) (w 0x34643c8402585ee 0x1b140128b01100e 0x2f7418487a9005e 0x96557806115ce)) (q (w 0x5a618482311605 0x19840c581811995 0x17c402286c91a9e 0x2bf41c88b028463) (w 0x1ea401781690462 0x9603080250612 0x5a64c78bc11a2d 0x2792012c025155d))) (q (q (w 0x2a640ab8391983e 0x1ea43d78b031602 0x38520abcc3b0c72 0x2aba3c8c3870be2) (w 0x15643fa415782ae 0x2fb45f9876d0d1e 0x2c0427f86f11a9a 0x32a45e1897b16c2)) (q (w 0x26ac2d585a912a6 0x1fa445189a9134e 0x2b9c57b8afd0e62 0x2abc58189c713ee) (w 0xc2401281570f52 0x2b72012c0610c72 0x9457c41579a32 0x1e740418796804b)))) (q (q (q (w 0x966cd80248107 0x309a3fac2e317b1 0x228e40986c30b3e 0x2c024c7c34f1a09) (w 0x295e5818ac31ece 0x273e1c289cf1c3d 0x3854378898f14c9 0x263e2f588a31c3e)) (q (w 0x2b5c02489cf13b9 0xc247fb8a4d131e 0x2b5a4c7c3c505ee 0x1b0c5268a6517fa) (w 0xf1417b898f0d8a 0xb942158d02931f 0x45406c83c10192 0x1b140258ef3022e))) (q (q (w 0x6bc1c385ef0f22 0x3bba06cc81706e6 0x3644c74117808e 0x299c1848a5715ce) (w 0x193c325864d0c72 0x18603080251602 0x3663e787af0715 0x2abc012861100c1)) (q (w 0x1aa46ec402595f2 0xe1436487ce80c3 0x966cd80248857 0x18e452b46a995fe) (w 0x263c5ff8a7e931f 0xf6a4eec0390f52 0x2e9c5e188fb193e 0x1ea44c7803894af))))) (q (q (q (q (w 0x17c11881ba931f 0x26a44698d1714ca 0x2b0c57e8a991366 0x18e44c78a7f1606) (w 0x1aa44ee87a90072 0x17e57c8aaf0f5e 0x16e20ddcfad1b09 0xe443eb42319262)) (q (w 0xedc5818b011532 0x6340c087af08fa 0x6ec1bd80390c72 0x1f4a0c0c8150f52) (w 0x269c3ca8bc30de2 0x2c0454c89e50066 0x6ec22686391606 0x19842bd856d102a))) (q (q (w 0x1ebc01c87a90302 0x6ec55b4033955e 0x29fc3d480330303 0x2bfc02f86a915f2) (w 0x8fc157821a8067 0xbf46d8405f8486 0x299468b8a988723 0x234c3a787f50f5e)) (q (w 0x1be44d4881315f6 0x3dd475489970de2 0x2c0c5618b011fee 0x1934325864f0c72) (w 0x2abc57c86110072 0x263e2f78ef28d53 0x1694241860f07dd 0x2c047fb814d05ca)))) (q (q (q (w 0x205c32786391606 0x192c0dd864d06f6 0xe420a6caf90072 0x60457c45a58d12) (w 0xe601c864d029a 0x53629488d7083d 0x35220c0c2f5065d 0x1fb43f484050e56)) (q (w 0x2f6c0488a328c9b 0x6046ae83370fd6 0x371c17a840f06a2 0x24c44698ba31c62) (w 0x3144344899b132a 0x2b9c57c8af71586 0x1ea45818a2713ee 0x1b32048ca7f1602))) (q (q (w 0x2460198091100e 0x3a2366d0351605 0x1ea436640e98a56 0x2b424eec09111af) (w 0x21c6498887110aa 0x3e407d81771fe9 0x2b404a866b10de 0x1b240144095833e)) (q (w 0x1dbc16480948053 0x114c3b8409586be 0x21c452640f98fde 0x5de57b89f7138e) (w 0x8fc12082891159 0x1b240bb80450712 0x2fb40f98ad7043a 0x2be45818afd1952))))))) (q (q (q (q (q (q (w 0x10417d8cb882ef 0x2d7442388431046 0x2e7c11484a71872 0x7741688bc5131a) (w 0x2c640bb8a6506ba 0x254c45488551952 0x1cc44fb8a27138e 0x5de57e8af91606)) (q (w 0x2bf457c8cbf1605 0x29341af845e8593 0x2bec51880290822 0x1dbc33386f30e0e) (w 0x289c4e38b510ee2 0x2be43988e1b13ee 0x2c0c31f864115fa 0x17c45a7402995ee))) (q (q (w 0x252168c6c9008a 0xb44526835f0ed6 0x6741e686710afe 0x1cc44fb8a270052) (w 0x252447b8afd15f2 0xb2431f821d12f2 0x2c0c56b81771352 0x3c6c6e3402995ee)) (q (w 0x2b9c4ee802914ca 0x2be43d48b030e62 0x2d52014c09115fa 0x19ba04ac4ad0d12) (w 0x26a44bc894901f2 0x18fc6db8b5081f3 0x25e43b880f90c82 0x1c1438380951292)))) (q (q (q (w 0x1cc4014858d1dee 0x2bdc5818afd0d12 0x271c51389f715f2 0x2b0c57380910f52) (w 0xbd46ec402994fe 0x298c1ae8a97088e 0x25617a88908123 0xbd41a880610301)) (q (w 0x3e609983b480c3 0x359a0bbc1e91159 0x5dc0f582911ae6 0xb263e1832682ef) (w 0x5de1f48faf02ee 0x1dfa168c82500b9 0x4cc38c8f6f1ae6 0xfa47738fdd0766))) (q (q (w 0x3c12333c265002a 0x19be74181eb051e 0x1dae3a782632055 0x4e41d9894307cd) (w 0x1dac815874d0022 0xcfc3f7477f84ca 0x21c65d189a4904b 0x199a4a1c3011055)) (q (w 0x5de5ff817717fe 0x20f40ce83d300f5 0x1944d08b5d117e 0x306c3a28efb1682) (w 0x103c3f58bdb1aba 0x95403180d280f7 0xcf46ec888306b2 0x1e942d4882b0402))))) (q (q (q (q (w 0x199e43588d3081e 0x16f444884a71431 0x22bc04f81d10cce 0x212c4238ebf064e) (w 0x39dc3eb8f11076e 0x26a44d389311786 0x1a24386870f00f6 0xbfc71e407b89ce)) (q (w 0x24c444885b70602 0x37641ac80d28ccf 0x1e942d58fcd067a 0x215c4358667081e) (w 0x234c5d187eb0e8a 0x266c4ca86410c7e 0xfb403d87d31f16 0x271c1ca821d06fe))) (q (q (w 0x1b4c57b89f7144e 0x103c57c868915ce 0xf4c47c407b9532 0x3bec5ae89a1033a) (w 0x103c6ae8c1b1682 0x1e94333884a91f3 0x234c5e18dd91e22 0x1d1447c89a9134e)) (q (w 0xd5c0fe906b0e86 0x1ec5328d7f1e36 0x1a243bf87af1532 0xcc0bb8b01132e) (w 0x27dc51389c70052 0x2b0c57b8af915ce 0x914773407b9606 0x2de44388b81080a)))) (q (q (q (w 0xc9c0e8869f129e 0x1bcc1f4869106da 0x3a6c0e88c8682ef 0x2a6453b840f1476) (w 0xfa457e86f302ee 0x2b0c019802917fe 0x2bec3488d1b1606 0x371a014caf900f6)) (q (w 0x26545d187eb081e 0x346c0148b0118a6 0x2be4581807b15f6 0x99a014c7a91586) (w 0x205417686c5070a 0xbd4738407b9876 0x99e6c58e8282ef 0x31621b6ce830759))) (q (q (w 0x1da43eb41d383a6 0x120c2138ec68ed3 0x29941c28fe91a32 0xa3480f8a991252) (w 0x29fc30d88ad15ae 0x6ec1f18d4d15f6 0x265c4058fad09fe 0x2b9c014803315fa)) (q (w 0x6ee5818af715f2 0x7ec6ae874300f1 0x25744d382211a6a 0xd4c0fe8419114e) (w 0x1ec53281dd167e 0x11343d78a9905ea 0x2be43448ae713ee 0x6ec61d8b010ece)))))) (q (q (q (q (q (w 0x13fe57b8b030052 0x3a0c0f5871716ad 0x1dfc03d866f130a 0x1e4456b407b85e6) (w 0x1be41d98c4d01d6 0xca403d8afb04ce 0xbcc1ee837b1562 0x30ec58084ff14fe)) (q (w 0xa401981bb102a 0xa63d48af915ce 0x100a019c5510981 0x3514830407b8526) (w 0x6ee412905b104a 0x2b2a133c35118b9 0x2b2453c8a5f1252 0xd441ab8a5889ff))) (q (q (w 0x2c7464d8a688cdf 0x25ec5f88ac91636 0x6ec4d489ab1952 0x3d9430541bb867e) (w 0x280c07187ee904b 0x373c76146b58d6a 0x3c6c5484871866e 0x168a47ccaab14ba)) (q (w 0x261628585090a92 0x1fac74d83ab2105 0x8ce17a8232932f 0x269674e905b0fd9) (w 0xeae3e986f90755 0x28424eecc171415 0x28665788ae3095a 0x394a518c7a512c5)))) (q (q (q (w 0x3c6c54a4a3385ea 0x28ee56e8c9714c2 0x1e7c3ca82b305dd 0x1e3e3c783b28567) (w 0xa252cc2110481 0x86c12040298f5a 0x2a3c7c48a8c94bb 0x1bc0744a67950a)) (q (w 0x413403340e980da 0x2aae07481390ce6 0x3d1a55bc16d08b5 0x18443664ad185ea) (w 0x230c6624ae38052 0x205c1c384f495e3 0x2c5e0ad848289eb 0x263e1c381af131d))) (q (q (w 0x29fa16ec2dd0925 0x9601286a90072 0x293201cc2b10f39 0x2b9c5618a7f0466) (w 0x1ebc6348a991602 0x2b8c40986c50bb2 0xba449542338052 0x124e03784410cfe)) (q (w 0x3474354c1e90881 0x1f3c24984490ce6 0x1ebc634823306fe 0x2b8c40986c50bb2) (w 0x4cc11744938052 0x36541da83ad047a 0x8be03680710572 0x4cc02e807b2129))))) (q (q (q (q (w 0x8bc3fa854d1dc2 0x12463482e30d8a 0xa440986c50bb2 0x1102117cae30926) (w 0x40a43fa823d0522 0x1243d7822f1cb2 0xa440986c50bb2 0x2b8c24982e300da)) (q (w 0xdfc3548242845f 0x12424982e3045e 0x2b8c40986c50bb2 0xaf43ce422f8052) (w 0xdfc3e782410cf2 0x193c7fb82e30466 0x1764024822f0c96 0x2b8c01488130d8a))) (q (q (w 0x35ac400893a845f 0x248449f897d1272 0x113c4c180130022 0x166477081390266) (w 0x8ce7fe854d0f2e 0xb8e0378aab0ec9 0x113c4c1894d1241 0x11042448fec889f)) (q (w 0x113c49f44939aea 0x8cc39582e30926 0xa2c1d646798ce6 0x19e4354c2ef0502) (w 0x1cac7958f4c8cf3 0x35ac1db828b0f2e 0x11040648c8d056a 0x624087860f0c26)))) (q (q (q (w 0x1014224806f034a 0x17bc3d78a190cf2 0xa463483951026 0x696117804b15c6) (w 0x1cac1718493089d 0x8ce33986a90466 0x1d94372828b0765 0x110433f8ffd1256)) (q (w 0x112403781390c16 0x3643d78b030466 0xa46348813034a 0x3dba0d2c22f15c6) (w 0x3c7c3938b9b0522 0x8ce2a6879707ce 0x2e6c22080c711d9 0xb8c7fb8d750e9a))) (q (q (w 0x31a433986a90466 0x204c0d28723045e 0x1102119c02915c6 0xf9c1d98f87050e) (w 0xad2249cffd0b3a 0x19c307844107ce 0x124c3b280e90efe 0x8cc224806f0272)) (q (w 0xa440981a50f5e 0x3fda0d2c22f15c6 0x2afa119c64b0c9e 0x183c77044939476) (w 0x1fd601486798272 0x6400884df0429 0xeb410acd630a8e 0x1e6c7658b9b00f6)))))))) (q (q (q (q (q (q (q (w 0x3fda03dc0291026 0x1ee014807b0b32 0x29cc1e7866f1465 0x2b945698aa9151e) (w 0x1ea26fcb2315e6 0x31a411787f50d52 0x1afa03dc02915c6 0x151e68f894f171e)) (q (w 0x113c3a6849315ce 0xb8c3d78a1909be 0x8cc1ca807b0e56 0xa45718c69045e) (w 0x2b9c6268af880f7 0x1e6c3788ecb0926 0x113e26f80291026 0x2be44cd89a9132d))) (q (q (w 0x124c57384ad2082 0x10143c28441205e 0x1ebc50c84df00f6 0xa46348233034a) (w 0x1fd61ca822f15c6 0x110414582810765 0x112409c87f5089e 0x8bc1ca87af1432)) (q (w 0x1ec0148ae318d2 0x5fc3e28686889f 0x113c3be87af0892 0x8cc0d2881300f6) (w 0x19a03dc02915c6 0x197422482ef056a 0x3b2c1f38f1f0f36 0x42b2227c77f0c1e)))) (q (q (q (w 0x1f3464684f903ce 0x183c30984410bde 0x1bc33c817f0d0e 0xa4427c465d9026) (w 0x1e6c30786130882 0x197422486730d52 0x113e6348813089e 0x3a0c12f8c8d1edd)) (q (w 0x4e41d986130882 0x16742cc8ff707ce 0x1ebc11981a5089e 0xa4571822f00f6) (w 0x19c15a8440889f 0x1dfc307898b07ce 0x26c03784e10eca 0xdb427c409b8eea))) (q (q (w 0x19cc307861307ce 0x1ebc227809b0892 0x31a411981a500f6 0x1ee1178ae30052) (w 0x204c3ce82df0881 0x35244c580688137 0x32408780d8834b 0x3c430986830cfe)) (q (w 0x1b463488130ce6 0x26e014809b0f5e 0x1c5c03481f104c1 0x1a603680711316) (w 0x266c5a38cfd0fd5 0x12b482084ff1352 0x3b2c2498ae70193 0x1e5c06cc6f11532))))) (q (q (q (q (w 0x137c04d84050562 0xe5440987af1432 0x12c571802918d2 0xeb204dc07b045e) (w 0x95c16f879b0912 0x347a0f8c8130882 0x24a4549425792a6 0x2b2452f8a791596)) (q (w 0x95c4cd83aa84c3 0x286426f849315ce 0x419c0d282b58f5e 0x31a41ca867303e2) (w 0x13841178ae30052 0x69604d807b00e2 0x137c20280d918c5 0x386454340d98866))) (q (q (w 0x95c06482610df2 0x2a64374849315ce 0x286426f80d90f0a 0x6942028433056e) (w 0x31a41ca88130136 0x1ec1178ae30052 0x1ba407c8d6a8137 0x95c4d440c984c6)) (q (w 0x137c2498ae7134a 0xe5406487af1432 0x8bc571802918d2 0x36604d863900f6) (w 0x1a207cc2631a61 0x2b9a034c60f0982 0x3c1403484931a3e 0x138437887d5076e)))) (q (q (q (w 0x29f2034c4df00e2 0x2465758ac10122 0x24437482570925 0x254c4698bc300d2) (w 0x137c3f689a9134e 0x10cc15d82b71432 0x26c31c80d9080a 0x2b8c0148c69072a)) (q (w 0xad2034c07b045e 0x31a41ca80690e9e 0x1ec1178ae30052 0x1ec3b5875680d3) (w 0x2b8c11780690f5e 0xe143428e1e80d3 0x1764024407b9026 0x24640986c5139e))) (q (q (w 0x263a04dc60f2061 0x110206cc2d70c9e 0x29820d2c59920e2 0x2b7454a8adf1252) (w 0x854307908483e3 0x34ec7fb81a51736 0x364119867301da 0x24402587af0136)) (q (w 0x2b8c0148c6900d2 0x3660f88a7a8137 0x1be436f40ed84ae 0x3b668380ed12d2) (w 0xeb41228ae71606 0x1d343078fd515f6 0x286411982e31fee 0x26c39580910f5e)))))) (q (q (q (q (q (w 0xa46348069072a 0x277468f409b95c6 0x7c606c8afb15f2 0x7cc10ac2450581) (w 0x2bec7d381f101da 0x2c0417280c91606 0x24463487af15ce 0x2b8c034809b0052)) (q (w 0x3662a380d88193 0x324395874f1606 0x24458087af15ce 0xa463480690136) (w 0x40f406c409b95c6 0x3b2c0d240c99606 0x3fdc57380c90e9a 0x108c21280911432))) (q (q (w 0x31a41ca809b084e 0x26e0348ae30052 0x2d3423e81af01d5 0x1b1402540c987ba) (w 0x1ea06cc37309ea 0x3ac1d98e830d8a 0x32421180d90092 0xbcc1ee837b0652)) (q (w 0x2b8c40980690136 0x1a601480250052 0x36ba03dd0350841 0x3ac194409b85ea) (w 0x36634886de8193 0x1b0c21d860f2161 0x3b6014806915c6 0x193c72c80390891)))) (q (q (q (w 0x1ebc2cf80ed0876 0x1a457186c31026 0x127421b40398052 0x1ec5908b2f1422) (w 0x1a54366407b808e 0xdcc08b40ed8072 0x45e40b85eb0856 0x1ec3788d7313cd)) (q (w 0x16543438441035e 0x109c21284bb0c96 0x1ebc215839501da 0x205c30880690bd6) (w 0xeca03dc0290072 0xca474181af01d6 0xdec5588ff30906 0x10ac03d82f307ba))) (q (q (w 0xe440b80690bd6 0x1a401c8f6d0052 0x9601480250052 0x1b142ec40398f5a) (w 0xe2471240699026 0x1ea401c407b8d92 0x1b7455d87ea8073 0x1cbc379868b01db)) (q (w 0x7c612d83b2834b 0x8be12f87170dd1 0xe2119c4ad15ad 0x3a0c1d942578f56) (w 0xad666a87e884c3 0x40a160c8d304cd 0x270c3b641038d16 0x2aca16fc58d19c2))))) (q (q (q (q (w 0xdfc6e242e39ee6 0xeae0ae81b486db 0x3bca210ca351309 0xa0c1d943ab8756) (w 0x116a21bd0a307ca 0x1be4599443b833a 0x68c6764441964e 0x11e41168294889f)) (q (w 0xa443cc422d85ce 0x8f2249c2e90486 0x7a412144bb8092 0x1e941d044c185d2) (w 0x13d64018dbc89bf 0x3f2227cc58d19e5 0xd4c55244ff845e 0x11b42398ef28a8f))) (q (q (w 0x16561c18d8688db 0x15c62b884991049 0x140a2ecc21b0475 0x12247e0464b89c6) (w 0x197635d829a8c9f 0x11fa2b8c5710c15 0x41423d46739d8e 0x196c576410588fe)) (q (w 0x19e648384ca8cb7 0xe7210ac2c30429 0xe761dd845904de 0x34d21ddc4ad15c1) (w 0x1bdc3b746858406 0xa0c13442cf859e 0x1bde0e4821a8d2b 0x1cd43424757872e)))) (q (q (q (w 0x1dae6e880b08d0b 0x33123bac3491edd 0x246c18c478590aa 0x1c243e943199166) (w 0x1fd612280d88f9b 0x200638b89b90f2d 0x2bba1acc35914a9 0x1cbc77249218776)) (q (w 0x24ee07f85cc9273 0x24fe55c89b51515 0x37624a6c8d31c31 0x234c41e831b1c9e) (w 0x314470c89a110aa 0x34a24bec3cf081e 0x20e45d880a7015e 0x18945ac498383ba))) (q (q (w 0x26d640487e3132f 0x26e61f9880b0fc5 0x15be2b7857b0d0d 0x4344b385c915fd) (w 0x11c42378d19021b 0x27f40864471808a 0x3c2086c383008a 0x26142e584e3002e)) (q (w 0x86c03882bd0a9a 0x164c285434b8696 0xd2c10986b7180e 0x2bfa080c0450202) (w 0x40408985df1a32 0x6bc0d1832908e6 0x259419581e50456 0x40608680450706))))))) (q (q (q (q (q (q (w 0x11408084710481 0x8fa080c3830652 0xdc07881e5041a 0xfbc807805c821b) (w 0x142c28481a90a92 0x8361c1804512ce 0xb841208b8508f1 0x86a115c07100da)) (q (w 0x8ac1208479068a 0x8fe2f8882e8457 0x84e10982e10481 0x15241f787fd00b9) (w 0x134c05e850b0a12 0x6240d1806712ce 0x1147bd823f01ae 0x3c2033c6c10706))) (q (q (w 0x83405a87b90f6e 0x84c03383c109ae 0x8fc1c180450d82 0x174173822a80cf) (w 0x35e04b84b307de 0x4408684d51e9d 0x43600c81e5184a 0xf0407882e114b1)) (q (w 0x35c28484cf09a2 0x2f407e810d012e 0xe0c02280c1016a 0x35e0808067047e) (w 0x172080c8d715fd 0x3bbc02f81e90a96 0x19c06e804500de 0x68c4b380bd01be)))) (q (q (q (w 0x37611f838301ae 0x3cdc06e80191ea1 0x35c03780df0346 0x35e033823f008a) (w 0x3760f283f31fbd 0x2bfa106d01b0b71 0xd1606b822b8d92 0x19c36387b320d1)) (q (w 0xd2e1a280d70d92 0x2cb458f8417164d 0x15042b5853088e3 0x259a239d0670936) (w 0xe0c05e849b8352 0xdc2598d828a63 0xecc12f826500ba 0xf0422584d507ba))) (q (q (w 0x12cc29186ce8783 0x66c0f2805d006e 0xf0417082bb0472 0x3841c180450f66) (w 0xa6c11f8531027e 0x36c03380d70d92 0x1412070c34501be 0x11e425980e108e6)) (q (w 0x3f40f4823500ba 0xdc2688c31064e 0x14c41a583f301ba 0xa6c1a289e301b6) (w 0x8fc03380d70d92 0x141201bc383008a 0x172033c4b30a96 0xd41f980671ae2))))) (q (q (q (q (w 0x2d4060853101ba 0x1141c180370226 0x200c40587bc80cf 0x134426983f3020a) (w 0x133c0098ded05c2 0x14c406e80350346 0xe0c08980b50182 0x35e01b8595008a)) (q (w 0x2cd45968ce7163d 0x10bc5c28d8f00f6 0x130c61a80d7080a 0x4c17084d109a6) (w 0xd42ca81a3099e 0x2d4060853101ba 0xdc02283830226 0x3c0f4805e80f7))) (q (q (w 0x35e6858029115a 0x1ec7d082bb0019 0x4c1708ded01ae 0x30d403384d3099e) (w 0xd41f985950346 0x2d4060853101ba 0x1141c180370226 0xd66858660801b)) (q (w 0x3c02f90191505 0x1edc3d987ad0cbe 0xd400c80131bda 0x3d3c3648940801f) (w 0xdc08980b50182 0x42033c0450706 0x19a008c1e513aa 0x4461a8531001e)))) (q (q (q (w 0xe0c01b85950346 0xd40088b29008a 0xe0c08980b5186a 0xdc2ca81a3008a) (w 0x1b243928504801f 0x15dc2b686c70d82 0x34022800f1a9e 0x11dc7ee8a5c801f)) (q (w 0x1b243d78d1908da 0x68c1c1804515fe 0xd603880370b2a 0x1740f482e7072d) (w 0x1b0426b850b0b26 0x3fc401a8531008a 0x1fda01ac00f006e 0x402033c5cd09a2))) (q (q (w 0x17c0f4805d0b36 0x134c0098ded1dde 0x68c00880670076 0x14c4006800f006a) (w 0x1141c18113016a 0x19c11580370b2a 0x16540d180350022 0xe0c08980b5001e)) (q (w 0x172006c037008a 0x14244c285490982 0x3d3a02fc22b1dde 0x30436082130026) (w 0x68c02283830226 0x3401a80370b2a 0x44033800d00be 0x2d40d1800f006a)))))) (q (q (q (q (q (w 0x44c61a85310b2a 0x8fc01b8383008a 0x1143ab8240801b 0x83c0f7400f8706) (w 0xbb41c19021072e 0x18da008c045001a 0x28bc40788190bce 0xa0c147822d0906)) (q (w 0x3ef400880570522 0xe5c1078c070346 0x84c00682ed2042 0x3f9a008c0450706) (w 0xd65d580138912 0x348201bc3cf1c45 0x3fc202fc7e307d6 0x87c5b140678ca2))) (q (q (w 0x2e243b7868f04ea 0x13142638b4280f7 0x77438189c081af 0x3863828f1c81bb) (w 0x306c20782c11351 0x7be43a80fa820b 0x2b0a107c6f51b19 0x84e5268af7193a)) (q (w 0x38e71d86f501c5 0x38a115d01b15cd 0x3962116c405075a 0x8d61d983ad030a) (w 0x3c5a11fc15904c1 0x2e8c78b427597d2 0xb064e08cf88577 0x452170c54f0c65)))) (q (q (q (w 0x37844d6418b8316 0xd2e0458698868b 0x2c41888d9711f5 0x211c41888650696) (w 0x16dc13f814f0a7a 0x2e9c2d387d70fa6 0x17ac215434b9786 0x1cf436e43c1902e)) (q (w 0x15e428543eb8a2e 0x1a1c0ae81b08857 0x6c6777806f1a9e 0xb5c4c7806f0189) (w 0x1eb43d78373035e 0xb5e05585b8818b 0x37c06d810d0075 0xee2ef804506fa))) (q (q (w 0x90a06dc1630c69 0x1e4c7d0810d8dee 0xeac037806d1dde 0x17a40228d190712) (w 0xe264078d7a86e7 0xeae02b825f1239 0x2a6a217c59f0a09 0xbd401b446d8d86)) (q (w 0x17ac236403786a2 0x11ce3d68ff688db 0x3f6223bc6c5176d 0x1e8c4af44b385ee) (w 0x11cc73f44c79352 0xbb43638d3688e7 0x167c363850a89a7 0x17e675805e89af))))) (q (q (q (q (w 0x30143a185650d65 0xfe61fc87e28a17 0x2762298ce83064d 0x3b9a29ecba31182) (w 0x11479a45499fae 0x15b62dc865a8acb 0x19a42b685f10ac9 0xa0c02e854f0a96)) (q (w 0x17fc08c83b31d06 0x27c19388071012 0xfa41c08329017a 0x269c47389a91262) (w 0x159657a89ad1296 0x15222b6c7ff1605 0x1eb42b6454987d2 0x1e3c22483ae8adb))) (q (q (w 0x363c2b2457b827e 0x1ffc40487ad0456 0xfa41c08bab04ae 0x1fa440487ad15ee) (w 0x1c6429186e70e56 0x363c2bd806d04d2 0x1ffc3d7856d0f5a 0xa0c02e88091016)) (q (w 0x2f42a481cb0016 0x2d41938bab04ae 0x15961f483810652 0x1742b285530fc5) (w 0x2f405a85490506 0x2eac193832904ae 0x3afa2b2c3e90702 0x1743ba81610396)))) (q (q (q (w 0x154c76282871a46 0x3b02143c3e90fc6 0x26433e456d80ae 0x15b46b4805d13e2) (w 0xfa43f18553002a 0x164e30b82568af7 0x3afa143c57b050e 0x72c141856d018e)) (q (w 0xa0c16440c78eea 0x164c76280c71a46 0x31e143856507d2 0x2f3c04c88ed1d7d) (w 0x31e063801507d2 0x363c1098bd31289 0x1eb46d142c99606 0xb263d682c88af7))) (q (q (w 0xb222e4c4ad1491 0x1ffc40588090aca 0x31c20282870b26 0xa1e0388448818f) (w 0x1084037814101dd 0x19f40f387cb0016 0x3b7c691862b096a 0xca419686170b8e)) (q (w 0x2552077cbf7018e 0x29b454e860719b2 0x15fc3f18d690de2 0x3b7c284807d0f96) (w 0x1a9c063837b06fe 0x1efc284407d896a 0x264c14880470fc6 0x133c691807d064e))))))))) (q (q (q (q (q (q (q (q (w 0x3bc0618bf7096a 0x1db4566407d8d4e 0x26ac47c88d312f6 0x1a9c35a833f1352) (w 0x10863038b308593 0x10840dd8d330591 0x6ee35386f10e36 0x363c0dd87c30fc5)) (q (w 0xc9c1bd86170b8a 0x2c7ee804703ce 0x2ec5fb80c700fa 0x2e35380ef1a46) (w 0x168c76f87c71ddd 0x1f63538d2300b6 0x11c3f187bf1ddd 0x1f419389930522))) (q (q (w 0x348c02d8bf70b46 0x2e3d4800b0d4e 0x35a203ec7ad0455 0x3b8c7dd40ef8c4e) (w 0x1f3a0ddc7230182 0x2f42164c37b102e 0xaac3f644218706 0x53c6e042ab8fd2)) (q (w 0x75c0018eb70636 0xee268803a899f 0x135e2f6804509ad 0x159655782fd1531) (w 0xad659982b51669 0x299456b896315cd 0x369444845a3949a 0x363c68789ed1352)))) (q (q (q (w 0x11ca2e5c22b0fca 0x9022f8c7530ea2 0x17a43d78049021a 0x109c23f410d8d8a) (w 0xfbc4fd42419faa 0x3242303c37718ee 0x1cbc59646378f56 0x198621384728cb7)) (q (w 0x11ca15bcfb1056e 0xeb233ec7590eb6 0x1484239468f884e 0x2b3c7b08ab88d33) (w 0x37ca35acb33166a 0x23cc3e946b78d26 0x24c41068ae68d9f 0x29cc68b8abc841b))) (q (q (w 0x27b45918ad31552 0x1bde7ea83ae8deb 0xebc4c8815900b9 0x1c6e30c80388e0b) (w 0x2942392c63b19a5 0x252c5628cb502ae 0x1fb44d489ad1262 0x2a145918b1d0c76)) (q (w 0x2520abcb0f160a 0x2a643448a7f0b4e 0x1fb45814095818e 0x1eb46c780951352) (w 0x57424182ed02ae 0x10a421183850c5e 0x154c1f18fe9080a 0x31c40587ab0bc2))))) (q (q (q (q (w 0x2566a082570c5a 0x2540abc7ad15e9 0x95c759409584ae 0x11143f1473d8f52) (w 0x39947308db8888b 0xbd41a88105172e 0x19ac29a8a7f081e 0x17f463081f90cd2)) (q (w 0x239c4a5883d04e2 0x26b44d7893110aa 0x2bd478b89a9134e 0x1ea45618a991606) (w 0x1eb411587af072a 0x18b406380950e7a 0x1eb457b8d3f04ae 0xeb40c28448812b))) (q (q (w 0x1c1c03d45358766 0x31245c1407b9632 0x14743798bcd1702 0x157c41588b31236) (w 0x9c42fe8d990126 0x26ac473884912f6 0xc43f481c1134e 0x2fb43988bf31122)) (q (w 0x12bc0118ca90b4e 0x3f4a018c689094e 0x26c60d462d8c52 0x1ba42ba86ec8e0f) (w 0x1bc420287f88e7b 0x374c74087538e56 0x1d6e1d984428eaf 0x1dd617e8a291b19)))) (q (q (q (w 0xeca3c9c4830eb5 0x11cc0c287bd8912 0x1f1e3a786e30e9a 0x29cc1c2843d1e81) (w 0x2c8c2028a8f090e 0x10f655e84431552 0x10f45dd8be714e5 0x1f1c2218abd05fa)) (q (w 0x2aa43448793069e 0x1bc420287531646 0x1de43bb86e30e56 0x12243ab817f030a) (w 0x1c4c3a7874d08e6 0x2cca21ec74b0e92 0xecc221848306f6 0x30744678b66890f))) (q (q (w 0xe14599475385ea 0x120c1a7875314e2 0x2a9c590817f080a 0x10f4243875b151a) (w 0x6140bf84890eae 0x1ddc3bc874b08e6 0x1d3c371874d0e92 0x2d720bfc7130de2)) (q (w 0x1d4a0c2c827094a 0x2aa4539843d86a6 0x1bc14344879646 0x1ccc7df876c850f) (w 0x1d343a784728dc7 0x13c61bd84f08e67 0x11f424182b105e1 0x1d2e1c08ba485e3)))))) (q (q (q (q (q (w 0xca205cc0b91cb9 0x1d5e05e875386d6 0xca23adcddd0fc5 0xfcc5f18787162e) (w 0x1e4e44a85fe8edb 0x3aa23e3ccab196d 0x12244da4345868a 0x13c46b447cb81de)) (q (w 0x1112278c80b07e6 0x1cbc693444587f6 0x17262e48a4a8fef 0x3e623ffc3170b75) (w 0x1c12417cd2107ea 0x1c9a382c5530912 0x1c9e2a982911ad6 0x21d60d788190905))) (q (q (w 0x23ba44acc7f12f1 0x22dc48c80650c8a 0x15222b0c56104a2 0x39bc1d9809902aa) (w 0xabc3cb415587d2 0x185c01442af857a 0x332452d40298f56 0xc7453f48cf94ea)) (q (w 0x27c3f889a910aa 0x1f3c2e3834f1e9a 0xa43178d8f0bca 0x1ea407187ad155a) (w 0x1e5c39587af096e 0x646724029900e 0xabe157821b0eca 0xb8a18ec0690975)))) (q (q (q (w 0x12ee25b88551d6a 0x1a243d388d91a19 0xd3c157831d15f2 0x19fc2cf822b0f9e) (w 0x35d401486210c22 0xa2c25b879f0f2e 0x2ed47e98285051e 0x58c1db805d16b2)) (q (w 0x1eac3d488070fc6 0xff2014c7ad0f5e 0xc760b182b3012a 0xd4c7138e571cd5) (w 0x29945138aaf1532 0x27dc01184a714fe 0x269c3f88491156a 0x328447d883b1186))) (q (q (w 0x12dc3d686891126 0x1eb43d58af90f5e 0xc742f082ed1606 0x8ac3d48d8f076e) (w 0x201c3ca872b0f5a 0x8ac2b28eb4863b 0x1cac3f889a90c52 0x18946c789b901c6)) (q (w 0x1eac57c80c70c36 0x3d343d787a90f5a 0x18a42a58795063a 0x14cc09e86250c36) (w 0x201c3f1802900b6 0x942cf862e8053 0x21c209ec54f0cea 0x234c75e88cf019a))))) (q (q (q (q (w 0x26a41c581b510aa 0x1d943f8823d00da 0x1bb41a78f4d09f6 0x150c15787cf155a) (w 0x170431085c51b1e 0x35d4395813d0c2e 0x12dc071879f0f2e 0x3f4c142828f0516)) (q (w 0x242a7805d176a 0x1eac3d787ad0052 0x1f8c1db81630f52 0x1cec1714009900e) (w 0x26a446187f115f6 0x12dc07184bb1942 0x43c07881891dc2 0x2b9a014cd070716))) (q (q (w 0xadc1d984b7156a 0x172c53f40f188fe 0x3d340788029012a 0x5c00c87cf0ada) (w 0xac27b859709f6 0x564244849d0066 0x341c3d7816102ba 0x2b6c3d48d8f0f56)) (q (w 0xca2014c7ad0456 0x424457d403386fe 0x2f945578af9082a 0x224444989a91076) (w 0x34647a68033096e 0x105484840f1812a 0x2be457d8b03021f 0x1bd209ecbe5155e)))) (q (q (q (w 0x20ec46c813d0f22 0x224444987a71352 0x2c1a09ecd07096e 0x2a845658b111e2e) (w 0x2c3c78b8b04836b 0x6d439d8ac91ce2 0x363c3d787ab0fe2 0x2a120dac7a90f5a)) (q (w 0x1b7a0bbc7ab02ee 0x296a11eca8719fa 0x5dc11e82f5183a 0x269c4a988911092) (w 0x1ebc3d481b51352 0x2a3a0bbc7ab1a0e 0x11cc2138177090e 0xecc3c78405048a))) (q (q (w 0x1ebc3d5813d075e 0x1eb411587a91b1e 0x1f24271850882ef 0x1d2c1948019008e) (w 0x165c07881770ada 0x56424486f1100e 0x341c3d78be302c2 0x2b6c3d48d8f0f56)) (q (w 0x22b43d6822b0e26 0x3c6004871f1a46 0x2b9c57c897315ad 0xabe3d685a2847b) (w 0x38c15bcdaf0369 0xa1c77084b705c7 0x1ebc7a682af070e 0x29fc11587a91a0e))))))) (q (q (q (q (q (q (w 0x2c0a157c7ab0f5a 0xa1c77084b705c6 0x1ebc3d482af0906 0x1eb411587ab1a0e) (w 0xa4078823c855f 0x2f8c38e86f1100e 0x1eb411587130f56 0x2438f8d23115a)) (q (w 0x3c620a8aae8053 0x3d344d487f11532 0x341c04a84b71122 0x2c0a171c22b1b1e) (w 0x11fc11684b7056e 0x1d9415f82b90f1e 0x341c3d787a9055e 0x8b63d6822b0f56))) (q (q (w 0x643e484bf0a05 0xecc14382690906 0x4f40388579075e 0x1bc4171822d02ee) (w 0x5740ac84890e3a 0x363c3d787ab17c6 0x8ac3898adb0f52 0x1c7c69188ad0f5a)) (q (w 0xa43ce872b0012 0x12fc5c3413d900e 0x8f400c80470f92 0x15b43a583290066) (w 0x1eb41158029027a 0x122438e86f10f56 0x58438f8d23115a 0x2922014c00917c6)))) (q (q (q (w 0x2eb45278a531a02 0x1a2c0e9413d83ba 0x4f609e8a6b147e 0x2a1c5408d0114f5) (w 0x2da434f909b027a 0x2bea09ecd07111e 0x299457c8a991252 0x5765818a7f15ce)) (q (w 0xbbc0388eef0479 0xca476f837b0f92 0x1bc43d587af02ba 0x1e2c5f181610912) (w 0x1eb4691822b0052 0x24389871f115a 0x26a40da8f4c82bb 0xcc68384b71122))) (q (q (w 0x254071822b0f56 0x1eb40ae82ed0f5e 0x22b43898adb0912 0x2f8c0b0871f1a46) (w 0x263d480290012 0x1d92014c09d1cb9 0x310a019c06f00da 0x2a5204ac8070c5a)) (q (w 0x296c54b8a4312c6 0x185c01c409d94ea 0x2be20aec0090d72 0x29fc5618a650966) (w 0x12cc5914177955e 0x2a3c55e8ad314e6 0x5741158176836b 0x5de00486c50d72))))) (q (q (q (q (w 0x1bc44c185330eb5 0xbd470b83cb0cde 0x201c5428ac914d2 0x12b40ae86b90d8a) (w 0x2992116c009139a 0x289c1168a7f04ee 0x2da446689f71532 0x12b480e8933126e)) (q (w 0x57411586c50fa2 0x5dc0048c69072a 0x2b9c00486c315ae 0x29940b48af882ef) (w 0x2abc53f8ac31532 0x25400486b90d8a 0x13a45cf416982ee 0x7f463781dd204a))) (q (q (w 0x22ac46889510d12 0x5a20bbc8d516de 0x122c73541698f5a 0x367c2db8dbb06a6) (w 0x299472b89f7164a 0x2b9c1db8a27155e 0x5a436281090712 0x23145d386b905ea)) (q (w 0x244688951139a 0x30742568adc8213 0x2b9c3788a650b6e 0x25445d381090bc2) (w 0x1b0c35c86c511a2 0x4f2084c1690012 0x1e1c6c0834f070e 0x1b142f086f10e26)))) (q (q (q (w 0x57400486c30d72 0x68c3999074827b 0xd4c84b422d88de 0x3c4581423d94ca) (w 0x424362823c81e3 0x1ea40b4813d01e2 0x311400486b905ea 0x3f6c53f40f182d2)) (q (w 0x2be45578d1702ee 0x2b0c56b8a9914ca 0x1b1404a8c450f5a 0x201c00486c30d72) (w 0x2be441b8afa8213 0x1f43d78108827b 0x1db43f1407d82ba 0x5a2084c37b07e6))) (q (q (w 0x258c52841778f5e 0x2aba11eca8514d2 0x32644968ba3177a 0x2b0c5748b0315ee) (w 0x55c0bb80c70f5a 0x1eb456b415782ba 0x55e00486c302ae 0x55a0bbc4070ee9)) (q (w 0x1fc24141578f52 0x9a638e8787176a 0x172456c8ac514f5 0x2ad441d85b3095a) (w 0x18945da42779126 0x8f611e8adc855f 0x240ab88070211 0x4240ae82768213)))))) (q (q (q (q (q (w 0x1a2400486c300fa 0x1b0c03e8109047a 0x57600486c50d72 0xbd42f08f8314f5) (w 0x8f404e815d096e 0x2436186b90d8a 0x1ebc0ab85b300fa 0x285453d409d8212)) (q (w 0x12dc54c80f1150a 0x1eb41c382690bc2 0x1f43618807013a 0x2435c87af02ae) (w 0xf44c0409d8212 0x2b0a0abc1fd0213 0x29140aec4b3188a 0x1f40ee835302ae))) (q (q (w 0x29fc3d68689096e 0x1b0c3d68ad70f5a 0x1eb43628a650012 0x57453a41578012) (w 0x1eb40ab8a5b1522 0x55e03e80090d8a 0x426c22383610211 0x2b545318a4b14fa)) (q (w 0x1b0c362868902ae 0x12dc04e807d0012 0x2a7c3d680f08213 0x2435c8109150a) (w 0xbd44c040f180fa 0x111c3448361007a 0x2a5c5258a7d2136 0x25456a8a6315d6)))) (q (q (q (w 0x1b0c35c86c501e2 0x1f604e807d0012 0x3f6c04ac09d1a7d 0x5a203ec07d100e) (w 0x311457340f182fa 0x3c204ec09d0f5a 0x1b0c025807d0f5a 0x27404a80090d8a)) (q (w 0x145c76c40098f5e 0x141c32b8a7880fb 0x27649a8ac4812b 0x2922078c12d0769) (w 0x21ba084ca4f16d6 0x3a220abce4516ca 0x3744cd415d882a 0x3761ae8b49079e))) (q (q (w 0x5a617a835d12f9 0x2a4a11ec73118cd 0x2545218a7506be 0x9a62c98e12812b) (w 0x9de3d587ad0d99 0x40215bc5931a16 0x10e419541018f56 0xb8e1bf80c12102)) (q (w 0x179408680710105 0xe1470f881505da 0x183412b40838d8a 0x342c3d68d1a863b) (w 0x18f42d78bd486bb 0x214c41180551706 0xd8647f8905115e 0xe2e70c83cf118d))))) (q (q (q (q (w 0xf2e17a81dd1909 0xbd40ee8ca115e1 0x10e60ee838a87fb 0x35a21fdc3fb0651) (w 0x11be31684478c56 0x10e2243c7a91661 0x3b4a21cc35705ea 0x13c4768448b929a)) (q (w 0x7f41a98eae8923 0x7ec28580788967 0x25744d382211bf2 0x1e60fe88a711a2) (w 0xbd434483531bf5 0x12c3d6817c8443 0x263c0c580c489c7 0x3163d68387035e))) (q (q (w 0x3fca0c5c2c71659 0xa0c2a442b18562 0x58469186170176 0x19e2eb806689d3) (w 0x11f2098c1311cb9 0x2b0a158c4830562 0xd6c54944f1881e 0x13de4e58a4714be)) (q (w 0x4fa27dc9a318f5 0x5c09f4015802a 0x2160428e5c802f 0x397204cc0991cb9) (w 0x2d472e413b8276 0x2de05b8e5c816b 0x3972073c0e71cb9 0x4bc72e4135826a)))) (q (q (q (w 0x2ee05d8e5c825f 0xfaa012cd0b0049 0xcc4107413f8d22 0xcc634486e2841f) (w 0x55a1f5c7e51365 0x2424841578156 0xdce3c883728923 0x2b1a03dc05300f5)) (q (w 0x7bc2dc45079c4e 0x142636d89de83df 0x1a7c34e81d70309 0x1e9420c41859052) (w 0xd2c736450b8f42 0x1904783434b974e 0x1ce420887ea8a87 0x1c4c38f8ada8a93))) (q (q (w 0xbb42cf86c70f3e 0x15a414f88528a97 0x75c285883e853f 0x1e8c35583388a17) (w 0x15a63d68aae8673 0x387c3c8804b0189 0x4c223456d8bc6 0x111e2f48f3c8027)) (q (w 0x71a2e0c63b1bbd 0x206421045c984aa 0x19147904421835e 0x17863a18ba08b97) (w 0x2ae22f4c1d70d41 0x1d0c72f462d8ad2 0x77c3524657980a 0x317a337c84701c2)))))))) (q (q (q (q (q (q (w 0x19d6334866b0a76 0x2bea33fc2e91f39 0x17c43cc46a58df2 0x1ae61758fba8d57) (w 0x1d9236dc7ad0d49 0x11ca371c7971aea 0x20a37ac6590caa 0x11ca12bc257063a)) (q (w 0xeba18ec6510ca6 0x2b42328c4270272 0x3eea38ec2f51792 0x167c7ce42098412) (w 0x11023a5c81905da 0x1e236dc7d10db6 0x1d6e17a81dd0442 0x1ebc22386c509c5))) (q (q (w 0x1db6110895c89c7 0x24cc41189131d0d 0x2ad42db82ff0602 0x1e2e0ed82248f0f) (w 0x2ada3e8cef90fad 0xb0c3cd48078826 0x3e4c0d8482988c2 0x17ac3cf87cf10e3)) (q (w 0x26f2456c6c30b3e 0x178c3e748c791fe 0x357438048cf9026 0x336a380c99b1352) (w 0x7f40bb45098a12 0x23ce0d3847291af 0x16bc01e81210f15 0x293450f83a10b5a)))) (q (q (q (w 0x2bd456b8a2713ee 0x23544a888df1156 0x7f476688d711a2 0x101c34486a705fa) (w 0xafc3fd478b877e 0x39639a80e48ff7 0x37627380dd14d1 0xac61f982b1064d)) (q (w 0x121a39ac4ad13d1 0x1ea454e4487867e 0x235c19f85dc91af 0x2ef2243c7ab090e) (w 0x1aa43cf45dd9aa6 0x228e2cf88131146 0x11c3d587ad0361 0x167c40986c30bd6))) (q (q (w 0x1c42bc8ffc8363 0xa0437648d7946a 0x14b449587650ef2 0x198a3bccffd0ade) (w 0x1a1c3bc807100da 0x11b4085860d1f76 0x1ea425a84b911ae 0x6c42f587cf0b3e)) (q (w 0x204c36187ad0f56 0x171c0838b868973 0x204c3e7859f0972 0x41e0d885eb0d86) (w 0x38e07184bb1401 0x38c45187151dc1 0x61c7fe872b0eca 0x8ac331806d031a))))) (q (q (q (q (w 0x1eac3d680391e9a 0x41c1ba87230f52 0x42c34385770c72 0x1b0c3e781b1170e) (w 0x27d4409859f0bd6 0x6d439580e28217 0x198c036831f1ffa 0x1aa2071c6390456)) (q (w 0x15cc0388d77050e 0x12fc5cd80e30032 0x6ac34380570566 0x1eb401c80db0c6a) (w 0x167c00487a90f56 0x1f3c0d883750e46 0x41c2f586c31026 0x154415940db8216))) (q (q (w 0x167c08580db00b6 0x3bba06dc6c31026 0x38e2f587ab0f5a 0x41e21a843308e5) (w 0x374163410b875a 0x1bb42ba852c81bb 0x69c12041878dd2 0x6c631887628357)) (q (w 0x2eaa0daca3113e5 0xe47e480c11832 0x202c24840398702 0x1eac36642b386f6) (w 0x1f42159c7ad0566 0x2f8218fc19907a6 0xdd60fd87450822 0x57e147815f00b9)))) (q (q (q (w 0xb6a147c019030d 0x136414d42db8c7a 0xa6e2ef85050a1a 0x13021d2c3c30749) (w 0xb8e36282e30092 0x9e25a80270b8d 0x21d4240848918c5 0x10ce1728819035e)) (q (w 0x3baa21ac8111b79 0x275c5a144918d7a 0x58c17044b9941a 0xddc60642e18b8e) (w 0x12fe1bc88748977 0x69c341873320a5 0x1366739866a8983 0x7dc5f785670995))) (q (q (w 0x391c2ec41f7931a 0xa7416941e383c6 0x159e1428d208aa3 0xbbc2b9cbb50711) (w 0x1e5440082ad0a82 0x1c4c37486e70f2e 0xfcc85542ad8e92 0x15061f9904285df)) (q (w 0x17667a181e91f75 0x17231ec1e10d41 0x1c143f1412f825e 0xe0c7d0466387c6) (w 0x1664239468385da 0x740168b5e8d53 0x24585401d9202 0x3bac156402d9612)))))) (q (q (q (q (q (w 0x2c7c59386bb0e26 0x2462086890d16 0x1b1c77542ad901e 0x177c11682ca8d77) (w 0x7641908a55013e 0x203c6de8aef0e26 0xf8c55c82f7076e 0x151c5da859b0012)) (q (w 0x2bfc65088c30636 0xf8c55c82f7076e 0x1d9c61d802d0b4e 0x244078dbd15de) (w 0x3b5a0ecc1dd055a 0x166c0ec8a6f0d8e 0x7665da87130012 0x12b458f86891569))) (q (q (w 0x1c4c5ca8a8b05ee 0x203c6de8aef0b4e 0x2ae43b38c3b005a 0x2b843f1800907c6) (w 0xb60048713101e 0x1c4c37385451769 0x1c4c40787e30e92 0xb40ec87e2845b)) (q (w 0x203c5ca8a8b045a 0x14d2016c7130012 0x766036806f0216 0x4d4096852300b9) (w 0xa2096c26504be 0x314c28e41318262 0x8b617f8942826b 0xab63e788710f39)))) (q (q (q (w 0x229a165ce5b1419 0x10cc18e45479982 0xbc22cdc59f1f3e 0x5ba178c483051a) (w 0x1c161cf83a70292 0x1c8e0d180df0221 0x3ee22cdc5df0b35 0x2a9439881fd082a)) (q (w 0x2cb458f8a6f166a 0x2c7c2d28aa48ec7 0x2ae22d2cb351572 0x5a454c477993b6) (w 0x29fc5328ac31602 0x2006306802482d3 0x21c6034879101b5 0x432451c22f1f75))) (q (q (w 0xe14176874f0bca 0x1cca041c0831c3e 0x1bbc6b5817f01e2 0x179400540f18dda) (w 0x124614400b9fca 0xe141768447021a 0x13c43628e1f04ae 0x25744d386bf0fd6)) (q (w 0x2bec5808d1b1672 0x1ea471b87af15f2 0x1eb43d580251c96 0x92086c2b70b26) (w 0x5fe3d687ab09fe 0xa043cd87bf0f31 0x1c5c4c486e91d1e 0x1eb43d580251f92))))) (q (q (q (w 0x9212bc10d056e 0xe163d687ab1f92 0xa241458327005d 0x1f143e4879f05d2) (w 0xb8a144c7a90f82 0x79c0e7821906fe 0x1eac01287af0176 0x3d6458041cf8f5a)) (q (w 0x171c0e7802f0106 0x2d2c4d38bc30512 0x392c3d48e370ad2 0x164c3d687ab004a) (w 0x168438b874f0e56 0xadc3a6838500b6 0x95c37288cb0a56 0x3cac58041cf821a))) (q (w 0xecc20283b70433 0x1b940e78139076a 0x164c3d48e370f5a 0x43412b87330e56) (w 0x1cf856e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,15089733908562725355524),(4,16980582641),(5,42041886280968200345565253113751183463),(6,905329640121639065),(7,4706088541220902511881684694409369),(8,596757225156414555084433989785),(9,1153060608600088757),(10,981874339568910491),(11,981891931754954907),(13,1914091971288031279),(14,23576857594774246886965257),(18,1121522765751042260),(19,65289853477496115269173400),(20,873787398487720084),(21,14228693186),(22,139104396075201),(23,1144037462735388731),(24,1042383900642491039044491452485),(25,1144045712696983711),(26,9445872493555353034905),(27,562985691240636436),(28,1121522765750771865),(29,4706051406344565178882789412642967),(31,145138219417609),(32,145140366901257),(33,145140367032329),(35,11275534473),(36,13423018121),(37,13423149193),(42,15089778950057228369924),(46,13691617436),(47,1153060608600187067),(48,767561212363858469187100270645),(50,14942214005766452543494),(51,1013428127551529110),(52,1121528813467279513),(53,1071985918628880557),(57,1035932929870848162),(58,9372063014105919160488),(59,193137990638882247014594314246),(60,4638727883348046637830119157088732219263188998),(61,61151708623732728287013357033615392772),(62,17780270328602092265278209970992627716),(63,1153060609002537121),(64,1139516821147672730),(65,616566986015756824024922464425),(66,13020446739),(72,75264524615074074403963049),(74,864791196094103609),(75,106663500767381),(76,106663500800149),(77,1724932538856038453),(78,3615971712745964191769),(88,10182836931263069331474),(89,10182981046451145187346),(90,873797844385079445),(91,959373384130699413),(92,873797844385112213),(93,959373385405841557),(98,616562149611366965673928630408),(99,139104932552885),(100,7822266265150013268120),(101,14093884486097931083823),(105,1252017190694215698),(106,170982447259707),(107,17115291237433247915540746219387142148),(108,13355938164705535516714),(109,9187564039926101573800),(110,616566683599555203121415725109),(112,14315182367881767813124),(113,75264192573685146551132296),(114,118478899786350502980222982),(115,968380584794800279),(116,8670969634170376511647),(117,116558635663509),(118,38387453542908282603651134),(119,1153060608600187068),(120,1085496716370075818),(124,1071985916682657967),(128,138555177173206),(129,4169459615447751761993),(130,4685896368825018261526),(131,113262516986039),(132,539802309027703172363987599384),(133,927844889882189994),(134,136904902926536),(135,115457101728133599696740407),(139,5050894465009030978569448900337857),(150,8670884048183659585691),(151,7527145383217088184475),(152,8080547691683472654484),(154,114860128277471259376836674),(155,11585118260682169860122),(157,986394983572717723),(158,8634112172066633138214),(159,13355929156956256428111),(166,8892389111500925165755),(168,15384854791045540691988),(169,9445602264933326889115),(170,9335034388832285180068),(171,25692699225603722379993096),(174,38388006895682099278700597),(175,112162870960277),(179,29231214808626033813761762493379106538569716686866),(180,76170222706976381788815487),(181,12986944728737795006495),(182,210015244001311),(183,1270064574820999191),(187,29621708139352918277414950),(190,616558824954601489610138919048),(191,9187564047075209076923),(192,4612127416275209478197),(194,65305546098163960627262069445190795268),(195,8707921668563799654570),(197,1966192),(205,7121258459103539544200),(208,10625612834976808796184),(210,572019282264277054),(213,77379554409009875885883551),(216,5152326322788406913863807598559419),(217,1008894837821505688),(218,382846104058011673),(219,1008911880453062808),(221,9445854485755859476633),(226,1342130966160039973),(227,128451984121095870547787811),(230,126456052408487),(231,1121519467216068808),(233,3615944689498932527129),(236,9371810783939551117471),(237,188186834760201105790816354310),(240,10773132750418941878306),(241,2631807837403796522729951993611649843954262180),(245,94569275629730),(246,968380583385440407),(247,25692699185058131325648904),(248,846779545894019226),(251,108210888596555718231138339),(252,1585320401457127453),(253,1612358492499599401),(255,1612350795918204963),(258,10846928735012546469922),(259,10847144907794660253730),(260,633898146676459634463287673025),(262,1896135304253440020),(263,93701122830846773298651174),(265,12987516751868685647966),(266,8781505959233354866731),(267,1837520880340107335),(268,9298122853296242147388),(269,1035927981531652258),(272,126038486647588283159584809),(273,129660651731338809508601876),(277,119861130461267),(278,14647012062340782800900),(279,1085498367852109997),(280,231452902572052),(281,117661166641221),(282,76775607953990680858509482),(286,314470925933212747048526692390),(287,846779545558491293),(288,77378779596215884910428319),(292,186923084324932),(299,1121527164133138632),(304,846779545558491290),(307,11437274093764252966934),(308,16711901308),(309,7527140881267734954138),(312,1558297154224300058),(314,38386973864503173064351776),(315,139654890201328),(316,1657386792661942317),(323,1144028117692047542),(327,8707921668563799457955),(333,614084456107209328228954218632),(334,1720444884227596335),(335,117572131562575955409108998),(339,93700901641122295193231401),(340,886454532439454422123831173156),(341,210015244501039),(342,23386802968143414704587907021603606789402767392920),(343,139103321989309),(344,633901773527511777319536885920),(345,1144051210657472693),(346,9372081032897374175292),(347,16712073435),(349,15237582615369187074103),(352,4612172440176251281444),(354,1765453939715137602),(355,16712073328),(356,9187523507530461880501),(357,7),(359,13577312605488443564077),(360,1071985918628692124),(361,11215908654132681343016),(362,11216124826914795126824),(363,1531270608053313561),(364,11216124835161333661736),(365,1585320401255800863),(366,77378779596215884843425952),(367,279807698323514002842111615017),(368,76170591758970140203917460),(375,1139547607875887268),(376,633897844407917567531686363296),(377,1121502422638174372),(387,119988027662287466500734994),(396,539067419000905798761328439263165797466151),(398,123710025162926),(399,4611978786491785781273),(407,4612127416275209461810),(408,13578415989046484197455),(412,93695551495308344738373654),(413,14130485214428430385174),(415,1080992568865448047),(417,14130485216627722174506),(418,4685909895568496795707),(419,1144028117624897718),(420,12148048029),(421,1032479775053560347006257381380),(422,954852741670437013),(428,1116976274834137143),(430,136904902041703),(432,2121217031292210508619400947748094243642788652831612125188),(438,1121499123700572329),(441,338961285152716278373193213731963214831769),(442,572013781887344681),(450,16711901356),(452,1139543212648046780),(453,4611978783193049743396),(454,614082641869839596455638401188),(455,72846082585455016682102953),(456,4685914399168258334775),(457,614076294640320205283031974036),(459,70125113998057619821199513),(461,1720444883556851791),(462,6491148519160537985221788831162394),(466,52178243255080958149180773441946755098),(468,138553499222189),(469,1139541563380555949),(472,20771276732800358498564779153345789956),(477,136352864313413),(480,1121520015763841193),(483,102761830983068566870712357),(485,3984938117768413618217),(492,1541621604640814286542195166150660),(493,12544632748019657908275),(495,52178243255081260602010120081843200026),(499,112162871140533),(501,115461271246285946395549790),(502,8892389092256921264297),(503,112163139592373),(504,106115020071065),(508,1153060608666935469),(509,1139511872942481556),(510,29621708139353467966103593),(511,76171108344352201986490524),(512,1135019818724311220),(516,96717644530287048760139807),(523,1612350796187099174),(524,126034132639500296744484900),(527,1085496717511090332),(528,8892344059559786389657),(533,72241877984116177035141256),(535,72846082639502610794053768),(536,76775645045663053291045066),(537,72846082603469414788882585),(538,1139539913442238657),(539,7527113854721228750996),(540,562985691240636457),(541,96717644530288698296041501),(542,3984960624771434192937),(543,475423985896274857265220370458),(544,138555110015085),(545,1144019871287689398),(546,9445872508402115453085),(551,58337681405927365620785305),(561,1711504210326356093),(562,77379554431527874224160944),(566,9187564039926101622920),(567,1153060608600088763),(568,13208985781440727531558),(569,13825851550),(571,9187564022331767832712),(579,136905305702511),(580,1941693),(581,4611978786491718869030),(583,8855500134100294574284),(584,77380144857966264375058601),(585,596759038582046463027678879880),(586,1062978718233215141),(589,534850852614991881575043637396),(592,683372220534966501408489250834),(593,186922681606211),(600,11953868503918762827842),(601,10920936392637800587272),(603,102266796671027),(604,614041835974208503625103327248),(605,869297544567791780),(606,109964384469141),(607,72846082535912671397937305),(608,72846488553453819128053921),(611,14130701413049067528233),(613,1468216364308684866),(614,1468229558850871362),(615,419241834482153723785581903619685368332292),(617,8892402623947866644649),(619,8892344063958369771673),(620,106397868842561389873135648),(622,1035941177416278210),(623,11584929111147557642266),(624,1035945575865450695),(625,75264524561030878875525273),(627,69827377897575),(628,9335011870834148286613),(629,14462675234789779685392),(630,12101573072443377524806),(631,56826302738912110654931017),(632,963875881896894519),(634,1148557008972718273),(635,864791195288797241),(636,13577366650333441040457),(637,14130714927699797483593),(638,77380144655277889911382176),(643,28685404098480700806685067872293032377716230455302),(644,562984042241630250),(645,1878047777616207907),(648,13577312605487772573765),(655,2974053),(664,846777897163514024),(666,76773873942032803559751850),(668,7343049350197241128486661276581930),(670,124828527693225132896772178),(671,15680218895398507987012),(672,1139516820879220900),(673,1585336894332592153),(675,735401673188529432219147976740),(676,1720444884227727407),(677,77380587593328782959190185),(678,9445818464106941358256),(680,945878073062303178507988336680),(685,1657386792527847503),(686,210015244394575),(688,172879228499638258845803380607088704225286),(690,117660227911731),(691,139103321956523),(692,16711630906),(694,75264524615081221229559961),(695,9445809449759787311264),(696,1053964373293850778),(697,1139543212648136897),(701,2039910),(702,72846082666531905810735257),(704,58487999441022645152368058965877112836),(711,68726657818669),(712,6815701749346197538292087801585689),(713,16980582619),(714,65289410719595254227607702),(717,72846082634999010831040665),(720,1008921229322191048),(721,64685353669682208348717109),(722,76775940166519693622624338),(728,14757800629119163580434),(730,1603328202158407701),(736,4685981958111478112329),(737,554663031731783739946193559688),(740,578529539658616447770048764928558920663075),(741,1720444882751332383),(745,136903762026520),(748,1013427026294808729),(750,38386973850978080128409625),(752,13208440770560141156425),(756,1603335347977494563),(760,132507192058014),(763,869297544567750809),(771,959378883769442473),(790,1523770),(792,1062978717293699247),(795,231),(798,881501563171890735469918748706),(803,237713202851774099552966148102),(805,4706088545755149215797724698935490),(806,14094370921041806483550),(807,130304276013204),(808,986394433884217503),(811,14094924830806597451855),(813,1117024657506951275),(814,1117025214377189577),(816,927847638929727662),(817,1153060605781328059),(819,1042465502581831632909718568964),(823,7870456373679777930733653311225860),(825,633893007081312119729127932056),(826,479135685323750413893249210654314708647940),(827,72846488364281742715338916),(828,1751943140833026114),(829,1071985916615434396),(830,131407411994782),(831,77380144848943669944098985),(833,8892235973167320187033),(834,1612350795918270511),(838,195717969240100),(839,869298094726267039),(842,1053937981793280162),(843,1715924790650994720),(844,1058458625998438558),(850,128657222770797),(852,1085491219281592478),(853,72846488539946319787458718),(858,9372081032902877855854),(859,1878057675569782834),(860,1085491219550183601),(861,77380144857966262361792681),(863,108207494967681381460934766),(870,1144052859925217494),(871,4612172458870298001482),(877,15704498285),(881,5192925804921273150664215358734510),(890,122610245099694),(891,918840439607877786),(895,1117021365884412015),(896,571695480457185759645476436605634275753988),(898,777511577262194832877031866391),(899,38387010757986372681130037),(904,1860040527677186101),(908,139104127639708),(909,136904634491037),(910,29621818896379103888711705),(912,138554573168874),(913,65289927228437564365152404),(914,4686036005156035502171),(915,1135039613154664604),(916,138554573168812),(921,132507192090782),(922,1603340848153141321),(926,129758144356522),(931,562167573919715776909369585446283225726982),(933,8892393616748611903657),(937,846777347407552660),(938,1116998272784769085),(939,846777347407585433),(941,2408770423121690256852869810232208154257858566),(942,1116998272919437369),(943,195720250826797),(944,1603407919570575428),(945,628948502213262370019300065339),(948,4611956265194912890900),(949,10441091348295003054098),(950,108509062263176160126345257),(953,25692699203085725853958164),(954,29621708125842119395303462),(956,136351925583923),(957,8080592741425252499626),(959,8892389109849510027427),(962,15532451277028261797924),(963,4337635153734144783901405797441286817775140868),(965,2431072541580395044932848648617270023830298665),(966,76171477274750967472357444),(967,103366643802266),(968,1121528811856863385),(969,1724930340436983834),(979,237501088940082),(990,130304678641818),(995,14130701413051953242153),(997,9445872513349985247413),(998,208915598811213),(1000,4611978786492054437920),(1008,210474893807931214330339803142),(1017,9298240003516906070080),(1018,13356212885382383886439),(1019,38387564223372723652878391),(1020,572025879535648830),(1021,131405465510039),(1022,58337681405931763935813792),(1023,102761830983068567139164197),(1024,1121522766153736406),(1027,115464222261397151128420383),(1041,14351864145614343290884),(1042,8634076146023695663258),(1043,14499438098204019703812),(1044,53174312725014208473401163096372215840),(1045,14647012050793696116740),(1046,14794586003383372529668),(1047,77380587593328782422245536),(1048,14794631044877875544068),(1049,15089787958356128956422),(1050,27985420396),(1051,572015983461122086),(1052,441399498229973028),(1053,3514709),(1054,3547457),(1055,229253677752355),(1058,3252489),(1059,14315015698961427202052),(1060,3416427),(1061,14610163604140780027908),(1062,14794640053176776130566),(1063,14942204997467551956996),(1064,15495535255487798001684),(1065,14351918195407746891782),(1066,3449141),(1067,14610172612439680614406),(1068,208915598319661),(1069,15975150601404246343700),(1070,72844901930781155104465056),(1072,2285845),(1073,3252501),(1075,3350805),(1077,3252503),(1080,1121528813467541657),(1081,13356523699734483656778),(1082,72846082535912671599263897),(1083,3186971),(1084,3219739),(1087,124825206662251983023669283),(1088,130869835760325128897200163),(1089,127243058301481241373081635),(1090,126034132481866612198375459),(1091,27985420401),(1092,2064508),(1094,14131052738358679347251),(1095,233103042428978),(1096,231453774987314),(1097,235302065684530),(1098,202867143884836),(1099,3547451),(1101,3219749),(1102,3252517),(1104,3252519),(1105,8892402629447035560123),(1108,3449129),(1109,3481897),(1110,42540346781867051244283645901013516440),(1111,3186987),(1112,3219755),(1114,3285291),(1120,3383643),(1122,3416373),(1123,1747442839941873733),(1126,3547445),(1127,9187564043776003055800),(1129,3449143),(1132,3547447),(1134,3383611),(1135,3416379),(1138,108504708255088173711245348),(1139,3416411),(1140,229256563482677),(1141,1486237360290619461),(1142,855786745685713044),(1143,1486240109874995269),(1144,77379554359467530467483801),(1145,1013423178809458849),(1149,229254751731762),(1150,3219787),(1152,17),(1153,3252549),(1155,3187015),(1157,3252551),(1160,3449161),(1161,3481929),(1162,3514697),(1163,3187019),(1166,1139541563380416668),(1168,136353670561861),(1169,1058466322579816597),(1172,38387342839913744695730217),(1175,29319919496391667548069913),(1176,3449173),(1180,1630372891680661578),(1181,67103352950434543527174281),(1183,74960263815619088436625428),(1189,3514721),(1192,3416421),(1193,3449189),(1194,14094177265709348806766),(1196,1144050657680343103),(1197,1468216364308684869),(1200,4685936919366223913033),(1203,65289410679062857581273236),(1205,3481963),(1207,10182981076687983411221),(1208,129758144315567),(1209,486445390309769289),(1213,3481969),(1219,1603350193733214249),(1221,1058466322244468931),(1222,1612349146650714147),(1224,1067459227311104173),(1225,846777897163530409),(1227,139103321956533),(1228,517250301749753892078388006708163721084932),(1234,115461049885357061880930398),(1240,210470662604424519479910858758),(1243,486442641329258546),(1245,118761551593629),(1246,1459212463790161989),(1247,15532464787827211018276),(1248,15532644931812305838116),(1250,55617229322867031479206024),(1252,1720568580225638479),(1256,93997598262078939068661795),(1257,563009331411722281),(1263,11585118262331840045098),(1264,17613853160288775911932482322849480708),(1265,968391030826508441),(1266,1720444882952609847),(1268,195720318378052),(1269,23690453100),(1270,14094177265709348806750),(1271,932356736383549611),(1272,8744810636617775857818),(1276,38387564223372725196677199),(1277,7527118359970660556956),(1279,13355951675504417628234),(1281,14094177263506634293307),(1282,1603343596932210761),(1283,38388006895667805627547673),(1284,1342104577746755623),(1285,1612358492768493606),(1287,12986944728737795022873),(1289,1085498367852232860),(1290,463917496366866482),(1291,8892402629444485013660),(1293,633898146676441593120836821086),(1294,68727060938832),(1295,1603350193397932105),(1296,462798143642073377909074563627525817286660),(1297,104466155413658),(1298,1711436585461260333),(1301,208915598368797),(1302,14351972229807048187922),(1303,7969853728537095381128),(1307,1071985918628978861),(1308,1062978718233223331),(1310,242661032893111665791353634836),(1312,9335137999663073337517),(1323,126037305911864475186274386),(1331,9372081028507381432372),(1339,70730646913605598702796927),(1345,918833841128644764),(1348,8301940156211544694937),(1361,76473450493255292561400001),(1365,76170997605355808047456415),(1370,441399498229973042),(1373,3137899),(1378,1531273906789720089),(1384,11363577188362450542617),(1396,139104395993269),(1414,9335020892327054221465),(1417,242661033077579106528583368726),(1420,1603343596663513133),(1426,1531270608053510173),(1429,239462111712264469002336358348481760792121526676840466),(1435,77380587593332631518388400),(1436,27985420395),(1437,1071986469458452675),(1438,3121509),(1439,68726389317673),(1440,14462598659850004201478),(1442,2089281327771555914135819929124868),(1443,1711436585125814325),(1444,1711436585461358645),(1445,1720444884026351671),(1446,869299194237984922),(1448,18776927656597554358921924727409786884),(1449,210564865859637),(1451,1062978719374139562),(1452,139101912670389),(1453,1541621601013594069809542570573828),(1454,14499483139698522718212),(1457,1541591888941272553707278082113540),(1459,93695551328666912121307177),(1460,3481957),(1462,186926976639058),(1463,3481959),(1464,199567937781810),(1465,272379151208766884959312298022),(1466,99141657449598617896943640),(1467,1630363545428901930),(1468,3383659),(1469,563010433741979690),(1470,4612181473215237333045),(1471,1630371791967707210),(1472,1630365194897940522),(1476,195720318345252),(1477,1603335349118509092),(1478,56493914013862674656262134948499079172),(1479,3383655),(1480,562982392772861988),(1481,1603340846676647972),(1482,1153060608667033781),(1484,4685954936513512489010),(1486,11400367093718708535338),(1489,3383679),(1491,3416405),(1492,25692182694251661986512916),(1495,2924885),(1496,25692699261632521009700884),(1497,3615944689499939045396),(1498,139101912703165),(1500,1058467972921188506),(1501,77380144655277889508679840),(1502,14093884482799194873915),(1503,33249260510079333622497321),(1505,3416445),(1507,1058466323385409690),(1509,208915598417979),(1510,4685981960860928294960),(1511,1139515171880214682),(1514,12765570287405265018909),(1515,846777347407716521),(1517,210015244378174),(1519,869298094726373546),(1521,139104396091548),(1524,210562987048992),(1525,194072326029406),(1526,1612358493171146790),(1527,196819494158374),(1528,196819964190790),(1529,1612358493171146822),(1530,3121493),(1531,1121513417821560985),(1536,4611956265194912890916),(1537,1062978718233108643),(1538,1720444883556876367),(1540,5),(1541,309514631529470910843974991898),(1542,869297544769216676),(1543,22817710085),(1544,11363577187812560371741),(1545,1582186424452580546205703156662278),(1546,196271349284926),(1549,1720444882952658999),(1550,1603340847884443689),(1552,25703719020),(1553,72846082535912671397879968),(1557,93696436745360302324047897),(1558,495455339551440964),(1559,1603468390025469988),(1560,1139516820946329748),(1563,209463542431794),(1566,1076488967493869762),(1568,136355617038435),(1570,139104395894977),(1571,14228742341),(1572,57491281268285435705404506314727538692),(1573,68726725296196),(1574,563009333962121289),(1576,208915598417973),(1577,25502392427),(1579,3984938119419493163028),(1580,1531270608053510169),(1581,4612172442925231693850),(1585,9445818463005819003055),(1586,38387453335714659312222246),(1588,139104395993275),(1589,195720251088973),(1592,15495544278082228994074),(1593,959370086870974617),(1594,1116991667460038697),(1596,13577366650332568428592),(1597,13577312605488510935113),(1598,96716463925153882997784605),(1600,209464213651492),(1601,1612358492768493638),(1603,210563725279268),(1604,16644759606),(1605,1148557009375559868),(1607,1724175665335251888982071854546948),(1609,12987016787980630630425),(1610,1720444884228071518),(1612,186923084324937),(1613,13577312605488443564073),(1614,1585320401457127449),(1616,227055728476210),(1618,1612349146650828835),(1620,3449191),(1623,38386863053415099488682022),(1624,33249260510079333622521897),(1625,1139541013624791229),(1626,1585329197751713865),(1627,13208364209366475661353),(1628,93090424309049696622772249),(1629,1058458075168858268),(1630,940939010721994268070910845010),(1632,1032507282617020698194937790500),(1634,11363487116369903132708),(1635,1612350796187099206),(1638,1878059875398467634),(1639,563003286043983904),(1640,572025879535640670),(1643,8892344075503443386521),(1646,13135054675108634132578),(1647,42540184240299690497366575717697265689),(1648,1603343596931948585),(1649,1720444884026400827),(1652,4685981958111276711986),(1653,139104127639777),(1655,186922681573396),(1656,129758144053359),(1657,1657393389933281360),(1658,1139543212849717450),(1659,4686035980413466746902),(1661,563012083211141200),(1663,11363464597822077575204),(1666,32644797429120939409686569),(1667,15705358435),(1668,1468225710895726663),(1669,255),(1672,441399498230013988),(1673,12986944728737325310021),(1674,11437274092115052650534),(1680,16980385964),(1681,16980287660),(1682,6166585413865649138679527527186440),(1686,11585127268431583174682),(1687,1720444884228071486),(1688,1071985916682657962),(1691,72846562326919315621159088),(1692,1058459725174702275),(1694,123156108107928),(1695,16711843924),(1696,1736788),(1697,1058450378654703779),(1698,1720444883825385566),(1699,14093884488297558581339),(1701,96718677547955176495046704),(1704,1153060608667033787),(1708,139103993340097),(1709,1720444883153936415),(1710,1720444883153903647),(1711,11437481256048577101871),(1712,208915598319645),(1713,1067481766225600674),(1714,1071986469458534605),(1715,1139539911093215405),(1716,1153060608599883932),(1717,132507057873052),(1718,1135012671898730661),(1719,1062978718233223341),(1722,9445818463007429746864),(1724,77378373745326615895974041),(1726,77379554463065167451775136),(1727,563006582632587305),(1728,9335137974922652352688),(1734,11437260581316170539046),(1735,1144037465285902431),(1737,14499618266382263214146),(1739,1751954682080706564),(1741,15436791907),(1742,4058747612061388652585),(1743,186922681647181),(1744,16711680064),(1746,16711860323),(1749,1541621599501957116888347532460036),(1750,1004406083547381919),(1751,210563054059570),(1757,1878054926186668085),(1758,1153060608600088769),(1761,15121510078609214046209153087049875460),(1765,9445872512798752776298),(1767,11437553315291949621270),(1771,572019282264440900),(1775,4685981958111478136905),(1777,13208440772759499759657),(1778,13577312605487772540976),(1779,14094366441079263076446),(1780,14647124667723489001476),(1781,1603350193397997645),(1783,1585320401457225801),(1784,869299194237984938),(1786,1139516821349032106),(1788,115463853326510728799469599),(1789,1032507282617020698194937790505),(1792,1376296),(1793,117572721930475793989894150),(1794,14351949740946371952644),(1795,16644915299),(1796,14093884491596361588791),(1797,13171227499348166475796),(1798,1612398076529352807),(1799,1400655222199984169),(1800,14093884491596093153335),(1802,9187564034978299257016),(1804,230905830973493),(1805,1657386792662081613),(1806,93090424349583742737989661),(1807,1121528812863496361),(1808,169882935631925),(1811,11363577187812761837597),(1812,16711483432),(1815,1896074272699867186),(1817,93694038668630720082337819),(1819,17047691390),(1820,2080894),(1823,14499523693536048365572),(1825,1835104),(1828,1474612),(1829,2039862),(1830,96718677547956825762471984),(1834,4169446102448839639090),(1835,186922681409555),(1841,968391031027605652),(1842,792374714829109685930913316909),(1846,186923084324884),(1847,1139513522209980564),(1850,4259921471595435716387762557654132832283443204),(1851,1878054926387961875),(1854,54),(1857,11476992165),(1858,77380144857965713075740845),(1859,99135717566478937183559705),(1861,9187564039926101582008),(1864,208915598368813),(1866,118479416146543790858043398),(1868,13208440770558865891363),(1869,1720444883825385534),(1872,93091900048575592447320089),(1873,911215751445790194745162973224),(1875,139104865656922),(1877,98966449619093),(1878,130857723322443),(1882,231454110531634),(1883,1387139475112747028),(1895,1067456478129332397),(1897,11437274093764252966950),(1898,23891640325),(1902,1724930340437008410),(1907,1139515171880214698),(1912,107605761446326966176481300),(1913,534854781291855223646099546248),(1915,34156213174252132622835785),(1917,4237314471934369296733670045335721765226201092),(1918,8670956115124821655739),(1919,14462751801482010001480),(1920,25502392397),(1921,195721459228708),(1924,7822248249101095469207),(1925,1711436585125814331),(1926,1720444883556614191),(1927,1720444884227645487),(1928,208915598417949),(1929,11363464596172743024660),(1931,14093884482799194873911),(1932,70124486750212318741995656),(1933,4685968447310448222249),(1935,8670956115124821647541),(1937,1720444883153985567),(1938,11216124833512066236456),(1939,1585326998728319008),(1941,572025879535271996),(1942,959372836119945369),(1944,1720571878760570927),(1945,11437233557519181594646),(1948,1071986469458370723),(1951,11437553318590417379366),(1953,959366237774971033),(1954,1720444883556900943),(1956,1585336894333083728),(1957,11437553315291949621286),(1963,35893517129199707563795977033854673032),(1965,195720318345284),(1966,5192893616666457123424463413010607),(1969,563009333626552370),(1971,572025878461554747),(1976,959372836052836505),(1979,38387453497865138430525490),(1980,314470019054511214022663528498),(1982,8389484612),(1983,4686036005156035239995),(1984,13356212885382383886434),(1986,10404224894390134603803),(1989,4686036004055584088119),(1990,11437553315291882373142),(1991,1873567271356948535),(1994,968380583385489559),(1997,14315177848892333588552),(2005,119860459299015),(2011,210563859537958),(2012,4685968447312394436646),(2013,15101239468),(2018,103915929772194),(2019,65798368007487139863547262943834980356),(2020,14698586284),(2021,9335137999664885350570),(2022,2089298664070889265111775794298884),(2024,1607854893543809086),(2025,139101912670395),(2026,112163139592379),(2032,1085497818096607445),(2033,1139547610694721729),(2039,4685968444013859700768),(2045,4685981958109330333737),(2047,623994323835375601401323315324),(2048,869298094726373530),(2049,96718677547956825762471968),(2053,1148557009375371445),(2054,968391031027835033),(2055,6936804533563641110676),(2061,119861129420883),(2062,1531343734435389508),(2073,71333744647247422305935524),(2075,8670956121172873871555),(2081,869298094457921700),(2082,1612349146919657510),(2087,1116998272918429749),(2089,72846562344933714600403120),(2090,1071986469458403503),(2091,129758144225455),(2092,1035945570563137647),(2100,1144052860462170342),(2101,68726054101069),(2109,228706942173246),(2112,846776247090618516),(2115,633893007081312119729664778392),(2121,94909827262577441050689562),(2126,1616862092395864126),(2129,918837140468826260),(2139,209465354575908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2466517 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b143cf87c30475 0x12f44c580ba8513 0x12c017817d065a 0x73414282810512) (w 0x1bb46018569092a 0x1c5c2d081cf1ade 0x1d34270838500b6 0x1ebc15b810d04ae)) (q (w 0x1eb43d580250f52 0x4361bd8e148177 0x15c42e2856b0a05 0x9c755860b104a) (w 0x18e466e8fc900ae 0x26544a98ba3134a 0x38dc3d787d31336 0x1b0c68385e50f52))) (q (q (w 0x2ec13486db056e 0x9e3d687ab004a 0x11cc2cb842b0f39 0x3f5432881b305ba) (w 0x387c023802f0ad2 0x1ea401382eb102a 0x17947e4805700b6 0x1b0c3d687ab004a)) (q (w 0x5a2013c0bb056e 0x1ebc01383730f22 0x1b0c2c987a91c6e 0x1eac01280bb056e) (w 0xd7457c40278f5a 0x1f644ca8ba312aa 0xdfc1b68993076e 0x1ea471b87af14ee)))) (q (q (q (w 0x9413486db1f92 0x4343d580270f5a 0x2ec2f282b7004e 0x9e3d687ab004a) (w 0x17941bd8e150d99 0x1eac3d680250176 0x1b32086c7a90b26 0x9401387a90106)) (q (w 0x5f62c987ad0f56 0x1fe4590843d14e1 0x35bc533872b0de2 0x1c6c7e4841f146e) (w 0x14a42028e4b1c6e 0x194477e842508e6 0x5f401785691faa 0x185408685930f52))) (q (q (w 0x9c3d687ab004a 0x2aac2028218821b 0x1ccc11a8605076e 0x1ebc11780f10e56) (w 0x15a412f810d1c6e 0x9c3d48617005e 0x1eb43d580251f92 0x1fcc06e8a6681e3)) (q (w 0x1ebc30b80f11ffe 0x1eac01287a91c6e 0x1f4206ec10d0f5a 0x103c3d68a4d033e) (w 0xf3c72587a91c6e 0x25456187ad15ee 0x29fc36483731602 0x9405d810d01ba))))) (q (q (q (q (w 0x1b343d587af0f5a 0x185c3d687ab0f52 0x2563d687ab004a 0x1e045ab85c50c95) (w 0x7a41ff82850656 0x107c6b5836d1326 0x1f3c40f871b1f92 0x4343d486c906fe)) (q (w 0x179401380950c2e 0x1eb43d580250176 0x1cac0bf85688177 0x29345328a071e36) (w 0x13dc5808af715f2 0x185c36687af0176 0x392c0128039004e 0x2546d087a91c6e))) (q (q (w 0x20043d587ad021a 0x2d12012c7ad0f56 0x240462440279202 0x240442340398596) (w 0x2ee4808b5c812b 0x15206ec9011095 0x240442740559202 0x436480883081e3)) (q (w 0x196165890100c9 0x5f616589011099 0x5fe16589011065 0x6ce48082cb10a5) (w 0x73e165890110ad 0x86616589011681 0x20aa12bc2cb1045 0xb2c41342698596)))) (q (q (q (w 0xa16165882c8503 0x1da003c2cb000d 0x240473a40778596 0x240474a42898596) (w 0xb2c510428b8596 0xb2c28342b79202 0xb2c70242dd9202 0xcae1658e3e85c7)) (q (w 0x26c21aec90109d5 0x76a1b6c2cb1202 0x16020edc2cb1202 0xb2c6f443738596) (w 0xb2c4808746870b 0xffe4808fcc876b 0x107e48082cb1f8d 0x10ae16589011c05))) (q (q (w 0x370a21ec2cb1b2d 0x2e32223c2cb1202 0x3bea25ec9010596 0x2662270c9010596) (w 0x191a275c2cb1202 0x1f8227fc9010596 0xb2c1d845038596 0x24041ec43b19202)) (q (w 0xb2c4808b5087b3 0x15c616586668a0f 0x2d8a2c0c90116b5 0x240464745939202) (w 0x240406b45a18596 0x240426740d78596 0x38648080e0899f 0x158203dc90100f5)))))) (q (q (q (q (q (w 0xd2a2b0c2cb1202 0x304a1a5c2cb1202 0x1e22e3c2cb1202 0xb2c14f40798596) (w 0xb2c0c2429f9202 0xb2c03e41859202 0x24041b0407d9202 0x240438043618596)) (q (w 0x240407246478596 0xb2c3c340e58596 0x1946165875a8c97 0x199e16589010ce9) (w 0x36aa337c9010cdd 0x240425c46759202 0x8b6165822c8973 0xce420d80cf01ad))) (q (q (w 0x29341ad8c651856 0x1acc3d189c715ae 0x234c65486af194a 0xb2e0fe87e91352) (w 0x1eb43d586210d99 0xdc53f43398f52 0x194453246b39602 0x1d9c71b844d1c3e)) (q (w 0x392c1aa87ad0f52 0xf3c07a87d08ca3 0x2b0c20786b319ee 0x29fc52683550ca2) (w 0x392c71b87ad1602 0x38a07ac0090f52 0x167c2368d370af2 0x178c07a40e38d86)))) (q (q (q (w 0x2be47dd826d0672 0x5a2328c7ad0f56 0x1ebc32880690ada 0xce40048e370f5a) (w 0x1e2c2b441698f52 0x3c6c53b872b1146 0x38dc3d68b011586 0x240128e4b0f52)) (q (w 0x204c0b481bb09ee 0x1eac19c80db0f5e 0x233a2b6c7ad14ca 0x38a4328c6c506fe) (w 0xfba359c33902d2 0x33c457d46c58c3e 0x2e3c78186af0e4e 0x89445388a512a2))) (q (q (w 0x2934344803d06b6 0x188c00487ad1602 0x1acc0fe88130376 0xc9c74181d11c96) (w 0x19442b6837b0d8a 0x1b0c56b833902d2 0x178c3d6856d0592 0x2be419c81690ca2)) (q (w 0x1faa0b4c7ad0f56 0x7f41ab823d098e 0x103c0ddc73114ca 0x8f61638af91586) (w 0x252164cf1b14c9 0x3c442e583398366 0x25745b78bc31356 0x22444cd8f10898f))))) (q (q (q (q (w 0x73c10c822d0176 0x2e2c78881da8adb 0x269c4a98bc31cee 0x13142b685cb1352) (w 0x35fc83584c717de 0x2bd45738ad70d12 0xb243a28743138e 0x9453281fd0456)) (q (w 0x392c3d687a91c6e 0x1eb40048b011586 0x1eb43d5823d15f2 0x5a472587a91c6e) (w 0x224402f8564847b 0x2024502868915f6 0x1fac4d489530d9a 0x2b9c5618ad7081e))) (q (q (w 0x1a4163857b0e62 0x38dc3d787ab047a 0x5a41158e4b0f52 0x4072034c7ad004a) (w 0x1cc43f589a91262 0x2b0c2078ae715fa 0x266c7888592847b 0x20e4387893105fe)) (q (w 0x31342db906b142a 0x8f40048b010302 0x271c11584ad0d12 0x38dc56b8ac315ce) (w 0x940b48e4b0f52 0x2520c0c21d0f5a 0x12b46bf864b20d6 0x2bf40048b010d12)))) (q (q (q (w 0xf420781570376 0x38dc4e38a4d1586 0x2b9c3d784f70f52 0x9411580690302) (w 0x2b5c3d68e4b02d2 0x2be43d681811c52 0x2bea034c7ad0f56 0x22444d48afd1c12)) (q (w 0x1f2c2b48d0705fa 0x8ac72587ab018e 0x38dc3d6802502d2 0x55e40480090f52) (w 0x22440c0c2f514fd 0x1fac4d4822b1a0e 0x12dc75a41bb8e62 0x1fac4d481bb00be))) (q (q (w 0x392c3d787ab0e62 0x1eb401281690456 0x20243d48e370af6 0x1eb40048afd02ae) (w 0x55e12b809480bf 0x299c40988711159 0x1fe479586f1079e 0x21c415641bb9c6e)) (q (w 0xb1c40986c30b3e 0x1eac0dd872b0e62 0x17ac3d48e370f5a 0x2c0402f857b00d2) (w 0x1f3a0ddc05f0f5a 0x204c36180db06fe 0x139c16340db8bd6 0x17c0dd80db1602))))))) (q (q (q (q (q (q (w 0x38dc2bd80690f5a 0x13c43d68ac30f52 0x392c3d48e370f5a 0x3864469806080bf) (w 0xdec745827680c3 0x3162f780c480d3 0x153206dc1691a7d 0x1cc10d838f057a)) (q (w 0xbb423b82430392 0x124366837b102e 0x1ebc3d587c50bde 0x1ea402f80690f5a) (w 0x6ec70f86cc8377 0x1ea402f87ad0f56 0x17c3d780c48377 0xbcc2b28a14818b))) (q (q (w 0x940b4822b0f5e 0x30ba0e4c05f0f5a 0x8944538951174e 0xf40fe81c903a2) (w 0x2b5c5268a6506b6 0x1eb472587ab15f2 0x6ec02580c501b6 0x1a63d4805f00d2)) (q (w 0x1eac53280910d99 0x1a402f87a90f5a 0x2441e08a648123 0x1a1a048c05f0f5a) (w 0x38c08b857708ea 0x1b0c2cf8e8b08da 0x11c36685eb102e 0x17c3d487ad0f56)))) (q (q (q (w 0x1b3206dc091043a 0x1eb43d580db0f22 0x168a06dc7a900be 0x8743d680250456) (w 0x87402580c502d2 0x1a453f809101b6 0x23c417840698f5a 0x24640b8387035e)) (q (w 0x42411980ad0b79 0x224c41d8ae70122 0xa341778a7f05ea 0xfd43f186f10522) (w 0x5a41158e4b1a42 0x2440b87ad004a 0x17c0348d591a0e 0x1eb40c040918f56))) (q (q (w 0x17c3d482b31c96 0x1afa062c0690012 0xf04062888f16de 0x35642438d070122) (w 0x8ac02f80690012 0x1eb43d787ab02d2 0x1eb46d2405f804a 0x363c71b8f7700d3)) (q (w 0x1ea43d6802500be 0x105433185688123 0x392c3d48e37080a 0x416416340c59016) (w 0x38dc3d687ab0122 0x24606280090f52 0x21cc12b8c7b118d 0x16bc6528dd70de6))))) (q (q (q (q (w 0x2bd457c8afb0d6e 0x25ec16389c715ee 0x269c4d58ca91092 0x3f8c24387f11352) (w 0x314048901b0456 0x363c7258e370f56 0x1ea43d6802500be 0xf3421d40918012)) (q (w 0x283c0cb80d2818b 0x31404a858b1fde 0x399412b828510da 0x99c1a887310402) (w 0x1adc2d7840f1e7e 0x2bd457c8ac315fa 0x269c53f89c715ee 0x252c4d488d310aa))) (q (q (w 0xfac4d7883d135a 0x38e142887c81b7 0x392c06d8d9b1121 0x38dc3d583eb1352) (w 0x1eb4012805f1b1e 0x1ebc00480910f52 0x1eb43d7800a81b7 0xd2005c00900be)) (q (w 0xd61c08bf70fbe 0x26b44a58c931499 0xd457e800b15ae 0x2bdc6d080090f5a) (w 0x1eac1f580db15f2 0x9402f8d8f1c6e 0x2404887a90f5a 0x1a4448400b8f5e)))) (q (q (q (w 0xfac4d4800b0456 0x38dc3d787ab0122 0x1eb4012805f1b1e 0x29fa004c0090f52) (w 0xbd417e8569018e 0x263d68e4b0012 0x106c6af820318c9 0x30ac42c87d706e6)) (q (w 0x26b44698bc31296 0xd5417a89a9134e 0x77444283848017 0x89c6cd88a711f6) (w 0x299416181fd007a 0x1f142f980831436 0x73c1aa82f50f82 0x2bf46ae82ab180a))) (q (q (w 0x2bec69882451bbe 0x1cac3f684051a8a 0x293456b800b0fd2 0x363c4e387ab15f2) (w 0x2c04725815d0ad2 0x2bd402f8af70012 0x1ea471b87ad004a 0x12cc2a38ae68017)) (q (w 0xf46cd81b503ba 0x2bf40058e1f14ca 0x2be46c78ad71bbe 0x29341aa82f50f56) (w 0x9402f8af71c96 0x2e3d48e370f5a 0x77460083d500f1 0x392c17a844d14ca)))))) (q (q (q (q (q (w 0x363c4d387e90e62 0x940048b0100be 0x1eac57c87a91c6e 0x14043ce40358f5a) (w 0xd470f847705da 0x2bf410d88150d86 0x1cac398864d01f2 0x35143f4840515f6)) (q (w 0x363c3d789a70fda 0x5742b487ab15f2 0x2bdc0048b011c96 0x1eb40128af500be) (w 0x1b3201ac7a91c6e 0x216457385e501ea 0xd45d38bc3158a 0x392c18483550016))) (q (q (w 0x943d58af915ea 0x29340048b010f52 0x14c4374400b8f5a 0x1f4c3eb86f1076e) (w 0x7f4165813d0e56 0x392c70f8e1514ca 0x943d58af91b1e 0x2c043d48e3700be)) (q (w 0x2c53f837b0012 0x33c416540358f5a 0x20c1938a651d06 0x1f5c37886a5076e) (w 0x363c72585f30fa6 0x17c01287ab15f2 0x2458087a91c6e 0x1eb40058a7f06f6)))) (q (q (q (w 0x366c52b4069806a 0x1a42f2822b15ce 0x2c0401287ab006a 0x2c53f837b0012) (w 0x40201acbc30f5a 0xeba034c7ad0012 0x15a420283dd210e 0xd44d389e50fda)) (q (w 0x29fc1bd8069102a 0x946c78e4b0016 0x1eb43d48e3700be 0x284c34c805c8017) (w 0xebc23e81530346 0xd6698825f01f2 0x3f541f085451425 0x1cc41638815006a))) (q (q (w 0x15a42028afb0e56 0x27943f68d450fd2 0x2be46c78e4b134e 0x38dc02f80250f56) (w 0x2c1c387ad0f52 0x387c1108a64806b 0x1eb457c8e4b0ba6 0xd400580f30f56)) (q (w 0x271c1a58ae680d3 0x138c0348a7e80f3 0x9457a879100f2 0x3cc3d680091602) (w 0x1eac36680350016 0x2e3d480090f5a 0xedc194809f0419 0x29fc1c089a90fae))))) (q (q (q (q (w 0x306c4d38bc318a2 0x17c6c78e371c96 0x1ea4012800b1586 0xd63d680091602) (w 0x174c5fb80c105c1 0x314453f80f3006a 0x392c60d89a71786 0x2b0c02f8d8f1c6e)) (q (w 0x2c043d480250016 0x252c10987ad0012 0x38dc5618c1b135a 0x943d68d8f1c96) (w 0x2602f87a90016 0x2e40184290cc5 0x252012c07f1775 0x6740cb8035945a))) (q (q (w 0x29bc63a8aa480bf 0x1e63bc8ca080d3 0x1f4a03fc65b164d 0x79425d40838db6) (w 0x1fe243807e8123 0x2124356855f13fd 0x1fa44d489a71952 0x31e348873113f2)) (q (w 0x2ed206dc1970a0d 0x3a9a07ac7e30c52 0x403a07ccb150c76 0x30469187df06fa) (w 0x42627d8d468203 0x25208bcdad0cbd 0x6410d413d922e 0x54e037806d09ba)))) (q (q (q (w 0x1f20b4c90b039d 0x40ca03ec24d0496 0xd6c5b34181976a 0x73c4508204836b) (w 0x7264cb8d688377 0xb7a0b0c16107f5 0x136c21841e58de6 0x3edc3f542058932)) (q (w 0x84e39b8218841b 0x16642ce81ab08e5 0xd844de41aba0a6 0x27fc06c8e1b0ede) (w 0x5a4265421b8e5a 0x5ec0c181148443 0x8961c1849a8307 0x348c30b825d051d))) (q (q (w 0x18ac5f1422b8c52 0x8f61418d228467 0xba05fc0bf0449 0x170a017c4f5086a) (w 0x7b2112c0b709a2 0x8947318113096a 0x1c64314822b091e 0xbc1c18045017e)) (q (w 0xa2017c617086a 0x73411d422583da 0x1bb424a87b70d96 0x50411284970f76) (w 0xb9c1c18e630e46 0x89626d8d388283 0x6342e687b70409 0x1732102c0df089e)))))))) (q (q (q (q (q (q (q (w 0x25c43fe8fab01fa 0x814239865f20ae 0x5042e280b7044a 0x18a411587df05ce) (w 0x36f47f1862b1a46 0xe0c30b84f5086a 0xbc7f18ab881fb 0x24ec282402f8baa)) (q (w 0x894731848f022e 0x45e2ea84b509a2 0xeb423584690221 0x97c08b80b703da) (w 0x348c31486170456 0x13d421a802f07c6 0xbe6de85d50fba 0x61c29387b70361))) (q (q (w 0x44612f8d6f0756 0x1f7c08880fd00e9 0xbc69186290c2e 0x13d47f185d50fba) (w 0x170458f402f9b7a 0x2cd203acae11616 0x2cb207ec4f51fc6 0x311430b8b1500ea)) (q (w 0x1d607e8fe3086a 0x55423484e91861 0x185c691825f1ace 0x1d8c55c40fd9b7a) (w 0x266c2fc88908223 0x55a08bcf0b18b6 0x862053c0a7015e 0x169c4b941419162)))) (q (q (q (w 0xcc414082c482ab 0x25744bb8bf1194a 0x1a243b68cb6830f 0x15740d98f9a8363) (w 0x8962158094840b 0x24c42dc81470bfd 0x8ae4d388e71352 0x86213bc2691165)) (q (w 0xe6414087f10c8a 0x19147bb4285860a 0x2ea145c28b0432 0x3284496828b05ae) (w 0x934127824b050a 0x1b7c28b85190a26 0x56c0db428b8dba 0x18ec5f489e482b7))) (q (q (w 0x19ac0cf834a836f 0xa3e43c8218851b 0x49e0448147024d 0x24c44a58c0f0519) (w 0xa364d489a7135a 0x246a156c087066d 0xe6c0d942b384d2 0x103c24542c58b96)) (q (w 0xb260ce8cce858f 0x3482165c2ed11e1 0x203c5ca42d79482 0xb861c18d7885bf) (w 0x22fa177c5130bf9 0x2458f42f180ca 0x80c206833485e7 0x2bbc2d38ccc8663))))) (q (q (q (q (w 0xdce70782a686a3 0xdee5e188e71979 0x27fc09f85190435 0xdfe0048aa48437) (w 0xf621c0c8b905a9 0xbb443a414f829e 0x1a7c18a87d4870f 0x187c1f78f2c862b)) (q (w 0xeae38680ba8733 0xf06176837708f5 0x19821e7c7090671 0x27bc09743d9884a) (w 0x97c09684730a42 0x9a096c6e704c6 0x33e6e78c2b019e 0x34ba097c65709fd))) (q (q (w 0x7cc10a43e1880a 0xefc68a8d4b073e 0xa04421421585fa 0xfcc1c443eb807e) (w 0x203c1f980248713 0xfd62158b4a804b 0xcb4194837703d5 0x106c78643fb87ba)) (q (w 0xeb412f8d22881b 0x10c6159851a8853 0x8a221ac0c12101 0x30bc26c804108ae) (w 0x9ec13f86a28453 0x16ac0588865021a 0x25442db85bf0f42 0x1d5c4fd427b974e)))) (q (q (q (w 0x22c156427f96b2 0xab60048b0a8117 0x3bfa21dc70d0129 0x67404a444f8176) (w 0xedc7e984610a66 0x118670d809488af 0x42a236c2e90529 0x1bb437485350aea)) (q (w 0x144c0ab410b8c62 0x224463841578a32 0x17223ac2f70246 0x58c20144779aca) (w 0x148c4dd805c82c7 0x34a201c6e71676 0x329410d448790c2 0x5060a082508437))) (q (q (w 0x2582245c1cb0d29 0x1f436e448f8c7e 0x67406d407d8dbe 0x1256223860081b7) (w 0x2c4a24bc89518f5 0xf9c6b6449985fa 0x153c21a8f43161a 0x4840ab4435a01a)) (q (w 0x275c55c8b27024a 0x1bd40a6449b8012 0x182c4918028829b 0xb42256c18d0312) (w 0x4b4374406b80d6 0xb46004878c825b 0x2b3a259c00915fd 0xd660048aa506b2)))))) (q (q (q (q (q (w 0xb2225ac50f0c01 0x5cc7c242c987a6 0x6ca25dc5fd0c06 0x259a263cf230556) (w 0x29bc3cf80b5046e 0x197481b85df0536 0x1a6c24e89210452 0x2ec13d8843124a)) (q (w 0x11542bf853b0efe 0x1bc41e88a550322 0x327433586691516 0xab462887d30fae) (w 0x24c44548bc31296 0x269c4d6828d12a6 0xb244eb87671352 0x342c71c8f670c5a))) (q (q (w 0x3222114c00915de 0x8a411bc0091836 0x12b2114cd0b1c72 0x11cc555813901d2) (w 0x3c042708297029a 0x18b41e8877f0752 0x31445e587d71516 0x18e42598b3313ae)) (q (w 0x342c71c863b055a 0x11ca074c009162a 0x2f1c3c78bb9095a 0x4cc035813a829b) (w 0x3c7c1f3814c80d7 0xea4035860b0a4a 0x58c0a6427b8efe 0x1ef20a6c06b0752)))) (q (q (q (w 0x3ce450b82650266 0xea40b183ae84cb 0x9ec132806b029a 0xb743dd875c80d7) (w 0x2c5431d844d1516 0xefc6858e390816 0x5360048b331572 0x2a941ac84430429)) (q (w 0x3e540f680e708e6 0xea402e80b90262 0x2f1c3058bb90a4a 0x2ae42058b33089a) (w 0x12e205cc0091c72 0xc0c15285b7094e 0xe841d187a5060a 0x16e2073c0091572))) (q (q (w 0x21e419581290112 0xe7c3dd87788263 0x50c0988219054a 0x14941d481b900ba) (w 0x39c08c860b0172 0x1ad420583bf029a 0x237441e806b1572 0x2684498885511a6)) (q (w 0x275c074899b132a 0xab4320863f0c72 0x12cc1148e390c76 0x207458a8b3315de) (w 0x1ae0048d0b089a 0x1b941d4877b0ea9 0x10143058f2b0a4a 0x1ccc35a8aab0272))))) (q (q (q (q (w 0x18ec156806b0e56 0x113440e82290c72 0x2c545998d0b1c72 0x1b42035c0090966) (w 0x2436540b98012 0x3a60048a5481cf 0x2072098c00915c1 0x2440d414d8012)) (q (w 0x6e60048b2682c7 0x2b3a10ac0091041 0x2462042298012 0x9ee0048dca84cb) (w 0x118a146c0090719 0x24849429b8012 0xb7600490688593 0x1d52182c009209d))) (q (q (w 0x244ac438d8012 0xa9e00482a68747 0xeea1d4c0090881 0x2449043bb8012) (w 0x1106004893e87a3 0xad222ac00908e1 0x2435a42b58012 0x11c60048e0688c7)) (q (w 0x12e2256c0090b49 0x243bc44b98012 0x446004811089b7 0x1e21c9c0090725) (w 0x2407c40798012 0x1a6004806881f3 0xd4226ec0090eb9 0x241b943518012)))) (q (q (q (w 0x2600486fe86e7 0x59a1a1c3b90685 0x1164047826f037e 0x20f4164839f018a) (w 0x32bc4d389af11be 0xdfc50183b9020a 0x18b47218e490452 0x3a8a047c4b709ba)) (q (w 0x22ec48484cb0ab2 0x12b465a85a90656 0xbcc3988c091a82 0x2aec5c041679c72) (w 0x62c17981b91a8a 0x182c156433f867e 0x13865f18726896f 0x2fa271c8110a95))) (q (q (w 0xdac13f40bf8bce 0x10de02d843684ff 0x1682010c0210b25 0x1b0400840238046) (w 0x139e408882e8023 0x29a0ecc68f03b1 0x16c0c0401f803e 0x6062d382ee814f)) (q (w 0x8aa177c2931d9d 0x3b540c2422b8b4e 0x600084ce830b 0x4220fbc00503ed) (w 0x13403d41098e5a 0x1ee1378360809b 0xab21b0c5250559 0x195415644cf8a56))))))) (q (q (q (q (q (q (w 0x13c629482ac89d3 0xab227ac60d0559 0x184415644f78c1e 0x140630982ac89f7) (w 0xab2283c6490559 0x186c156451b8cb2 0x148e30b82ac8a43 0xab209cc1390559)) (q (w 0x182415641338266 0x149e30e82ac8a4b 0xab2294c6190559 0x1814156452b8c2a) (w 0x4ee09d82ac8a63 0x5a156c5f50a59 0x17d400a40178bea 0x14b62fa862e802b))) (q (q (w 0x18ca29dc5f50c69 0x200c07a45458bea 0x4b679c812c81eb 0x225dc7a50975) (w 0x13c026400185f2 0xb662a882d8809b 0x28f203dc29900f5 0xd5c700454785ee)) (q (w 0x30dc3eb435786fe 0x6f403d454b8b4e 0x386c3b78519137a 0x1a7c36e8b81027e) (w 0x2544473884912f2 0x331c616895d1952 0xdee2d3837a80f7 0x243414081ff02fd)))) (q (q (q (w 0x62a0ffc4cb1212 0x111a2a6c1b90de6 0x239c47d82710606 0x154428c85fc8aa3) (w 0xc0c24d455191ce 0x269c5de43038c5a 0x2f5409084de8937 0xb5226fc8e711be)) (q (w 0xce222ec45d049a 0x1b5430081230242 0x12522acc73f0e82 0x1b842fe824f0b5a) (w 0x1e942fd83a6892b 0x17fc1818f768acb 0x239c31d85588607 0x239c34584948ab3))) (q (q (w 0x1bec37e85591092 0x390c31d8c090372 0xc0a24acd0b1c72 0x156424a86d90aca) (w 0x1a2c60488df11ce 0x18ec0dc86fd0df6 0x8a420583951c86 0x8a424d8d0b1c72)) (q (w 0xc0e7218d0b1c72 0xc1672487b90609 0x1fb44d6894b0ccd 0x38e431d82291812) (w 0x1ee41d144959c86 0x2439f86fd092a 0x6e46858e390e82 0x30245f58666892b))))) (q (q (q (q (w 0x18ec11481b90dfa 0x126e7218d0b1c72 0x15660ce81970671 0xeca24dc4950935) (w 0x46412286291fa6 0x239c42486010dc2 0x145c31d87e9134e 0x1a2c24d862d0372)) (q (w 0x390c6858e390372 0x12541d48d410606 0x8a464e8e428937 0x15961c280dc8a2f) (w 0x13743838001018a 0x18ec1148c091c92 0x8f4773456986fe 0xa1c2b483e918e6))) (q (q (w 0x8f60748d411c72 0x8f4143c7bb0965 0x2154316868b0a2e 0x20f44d6894b1352) (w 0x8a420887ef135e 0x8f67218e390c76 0x31cc691828303b1 0x3a4143856907d2)) (q (w 0x215431681b90d16 0x35044d7883d1352 0x18ec11484110fde 0x327414b84731c72) (w 0x1fbc4d6894b047a 0xc0c24a849b0822 0x1bf437d8e430c76 0xea40dc8d0b1c72)))) (q (q (q (w 0x1ee4179423d8452 0xdfc26e8f128607 0x8f429144959c92 0x3de211ec3a91a82) (w 0x225c1d3449b89b6 0x3504622823c8adb 0x136a11ec54d0752 0x22022bac395050e)) (q (w 0x93c0eb85778402 0x1a0c24a457b8d16 0x2fc40f980d70262 0x46c074824d1f72) (w 0xf0c6968ad1073e 0x15ec171801f012a 0x302472489291c02 0x3ddc4d786fd0df6))) (q (q (w 0x38bc6548855082a 0x269c73b88df1352 0x15ee1bf868b021e 0x15da2c9cca50a05) (w 0x11741cf4577849e 0x22ec04a83bd033a 0x164c2bb832b05c6 0xc2416f82291e36)) (q (w 0x32a446f883d0af6 0x26a44d389af1eee 0xa1c1bf810f082a 0x390c60482f30012) (w 0x8f42ba8e390d16 0x1bf41d4854d1a16 0x1bc40dc86f30df6 0x252c0fc822888bb)))))) (q (q (q (q (q (w 0xb8c4d682df012a 0x390c6048f770fe2 0x8a41de843e8aef 0x9a404a82df083e) (w 0x30242d585a905c6 0x1cfc3a086d70722 0xdfc20a86f10aee 0xe9c02f866a883f)) (q (w 0x269c4d688df1296 0x169c16f89e50452 0xc20a8e431812 0x1bc420f824f0722) (w 0xdfc37e86fb0d16 0x304401a83a680bf 0x26a44d3885511be 0x1cac2f887f102ca))) (q (q (w 0x7d44e88d8c806b 0x107e1bf8e0100d2 0x26a221fc80f0921 0x8a44f683b90f0a) (w 0x169c01a841f087e 0xc12781d70722 0x10541ca868b1812 0x27b2001ce4906fe)) (q (w 0x10541ca82290686 0xf0c04a403586fe 0x237c73b8257073e 0xd0e4d489a71c5e) (w 0x238446c8e33074d 0x86417188910f4e 0x304220fc0bb012a 0x77420f83c3173a)))) (q (q (q (w 0x1d0421f8e0100d2 0xd0c3f8872b0e7e 0x10543458c09006a 0xd0e0018e4906fe) (w 0x46c10380d30679 0x389c6968ad106a6 0x215446988df0786 0x269c434889f012a)) (q (w 0x16ac19582e31352 0x93436b8f770fe2 0x17c72480030686 0x3024378837f082a) (w 0x38e437e86fb0d16 0x1a6c60840038d4e 0x2bc49888550b7a 0x1f8c2908bb480bf))) (q (q (w 0x8a4103c80f0237 0x13a423943438816 0x1ee400143538a36 0x342c11e857508ba) (w 0xe0dc83a90a9a 0xe7c29c83bd0279 0x93412784b8827b 0x21242d5813d083f)) (q (w 0x269c4488e2f11be 0xbcc0048e9b1352 0xb7c114840b0c6e 0x15d40dc868b1812) (w 0x390c31f86410c76 0x107c1cf413d9c72 0x224471788df0b56 0x102c1dc89a9134e))))) (q (q (q (q (w 0x304216fc22919c6 0x86425c80bb03ae 0x143c25b441f9812 0x10fe1d386e10232) (w 0x1a2c004820705bd 0x18ec31f86410372 0xb7e7248e431c72 0x15ac52083050ee5)) (q (w 0x121402e852f187a 0x47c25b84b90a42 0x2bc1e182c90232 0x86419580bb0286) (w 0x6e4604824d049e 0x89208fce49072a 0x47c1cf843f0786 0x6e460488e112d2))) (q (q (w 0x16ac20f411f9c92 0x1a2c3a088911c5e 0x75c195422590aa 0x215405d805f1822) (w 0x25ac48f853880bf 0xe7c0eb88e3000e 0x16ac34583c31822 0x15b44b643c38b52)) (q (w 0x247c43e85390252 0x16a41e18055021a 0x934448868b0b56 0x2154112805f0432) (w 0x392416f8343023e 0x18ec320863f027a 0x1bc42ba80030c72 0x1bec3458e431812)))) (q (q (q (w 0x38e42a683a90dfa 0xe11e81b91a16 0x156791842b0fd5 0x156404a830518f9) (w 0x1fac5ed80550e82 0x17e1148e491812 0x390c31d85a71731 0x4f64078662823f)) (q (w 0x2ddc29c848d1905 0x89610c88fd0d16 0x89412881bf1415 0x8a420882191162) (w 0x25a408f8405027a 0x1a2c47d895d1122 0x245cc863f0c82 0x390c0dc862d05e6))) (q (q (w 0x22444d48e9b1c72 0x6e42a686fd0d16 0xbcc1d48003047a 0x4f66858e390c6e) (w 0x30241ff909d1415 0x390c3208fb8837f 0x8041348318844b 0x1fc44d38849044a)) (q (w 0x390c60481bf0c82 0x16ac345811f0dfa 0x157c64141bf8b52 0x9a44598a0916ee) (w 0xbcc0dc8c090402 0x38e42d485ab0012 0x269c65488491f72 0x6fc31f87f11352))))))))) (q (q (q (q (q (q (q (q (w 0xc0dc86fd1c86 0x38e431b800905e6 0x39f411e813d1a16 0x6fe3dd83a2827b) (w 0x47c259813d040e 0x1534378863705e6 0x8f40dc8d0b1c72 0xda4741411f8752)) (q (w 0x2f3c0758329065a 0x216a09ec3e91dce 0x18fc49b801d079a 0x10444978c5903de) (w 0x2b41af819f0826 0x18fc147812a803b 0x1044497801d0c76 0x4f472482fb0826))) (q (q (w 0x1e943168e4301d2 0x7611484050b66 0x95c128851516ed 0x2c940788095116e) (w 0x26a44d389311092 0x7be39f863f0fd2 0x251c095863b03f1 0xf345d3893110a2)) (q (w 0x25443e8b25015e 0x7bc2ac81b302fa 0xbe417d84130822 0x8a43d28e431812) (w 0x26400b852083df 0x122c0e5827f00da 0x56419383291d06 0xfa41b58ee7179e)))) (q (q (q (w 0xe8c00e81ef1c92 0x18b471c81b9080a 0x1b424581d8803b 0x2e8c74d83028133) (w 0x72e1f483db125a 0x7be7918bdb0431 0xa5c2428281111a 0xa0c0f38535016a)) (q (w 0x8a471c8e431812 0xc0417f8329064e 0x1e3c245420786fe 0x5405a42258766) (w 0x81c02e8521002e 0x26411280eb0396 0x38e4193832902c2 0x8f408f801d0b66))) (q (q (w 0x6e437d86fd1a16 0xc31683a907d2 0x252c5c584d882c3 0x6744d489ad12a6) (w 0xa0449380dd03de 0x14b409d8485045a 0x390c60481eb00b6 0xbfc0ac81d10b66)) (q (w 0x1720e5c37f0602 0x540f382078a42 0xa5c0e5427f82b2 0x38e447681e90892) (w 0x3b7478b41cb8452 0x72c02e85210c76 0x8a471c8e4306fe 0x72e13f81590232))))) (q (q (q (q (w 0x72c1b583410279 0x1a2c1928099044a 0x39241f485b30372 0x1d040f740998c5a) (w 0x18dc179413d8fd6 0x8c44d48e9b0397 0x58404c8e6f013e 0x18b471c86f31c92)) (q (w 0xc08f801d0f4a 0x1bf41d48d0b047a 0x23d204cc1b90df6 0x2bc1e6812b02a2) (w 0x18ec04a887900be 0x4f417987410ab2 0x3c8c5ed87ed00aa 0x8a46048e9b0fd6))) (q (q (w 0x8c4df40558612 0xc44189830d015e 0x1544d489310b72 0x7404c82f905f6) (w 0xea437e86fb1c86 0x8f40dc8d0b1c72 0x7608f87a50006 0x18b400e880f1aa1)) (q (w 0x1bc41d4854d0006 0x18ec3c987e88007 0x3ac112401d8f4a 0x17e293820680ab) (w 0x37c204cc2a30281 0xd5c632411f848a 0xe8c0fe837f0452 0x4ae70087e506fe)))) (q (q (q (w 0x4f600186210751 0x2543f886430365 0x48c09086d7049a 0x15320a0c3a1073e) (w 0x54600183a915d2 0xee41bf847107f9 0x35042d3862d0452 0x1bec0a041619c02)) (q (w 0x230c4708cc504fa 0x36ec3888891134e 0x30243d88e3908e2 0xdfc20384db0372) (w 0x8a40a88e490772 0x4f46a085a70c5a 0x1ab426481b28283 0x1b5c37d801f012a))) (q (q (w 0x804662839f04fa 0x230c05788e10406 0x151c448877512ba 0x1a441a8807908ea) (w 0x30242d3814105e6 0x136c09e8d410372 0xee426e837f080e 0x18b411481511c92)) (q (w 0x1e61d4800309f6 0x22444d486d71695 0x5466858e388283 0xfd471c41418282) (w 0x48c1db80951916 0x5041d3839f0292 0x1bf437d8c090de2 0x22444d487a7112e)))))) (q (q (q (q (q (w 0x38e41578c8a8283 0x169c0a04149882a 0x11c408d86f10292 0x35041bf81b90de2) (w 0x206426d862d027a 0x1e603c80030a9a 0x15f209ec35501d1 0xea20a0c3ef0b3a)) (q (w 0x31a4001407980f2 0x153403c86db1112 0x52614b825080f3 0x35d43cf83d908c9) (w 0xd6c11341ef9032 0xa1c03c403d807a 0x13dc280805c80f3 0x16c02b853a844f))) (q (q (w 0x18b408c83b280af 0x3024473855104e2 0xeb431642318b4e 0x9f61348926847b) (w 0x342c2828e0d1c71 0x3a13fc5bf093a 0xbb403885970d56 0x1d44008428f8d8e)) (q (w 0x1b1c17682bd001e 0x146c0c742a38d06 0x37c0d18a2f0306 0x38612b80e08307) (w 0x9e414e82f105b1 0x190431f87e70ee2 0xb7e27886e6857b 0x105423c8fd50c59)))) (q (q (q (w 0xfdc17042f1880a 0xb9c14988f08607 0xc162ef85948527 0xa4e40882931a41) (w 0x28bc24487fd0e51 0x1140d785ed1de6 0x2f0c18a43198f6e 0x18dc16e431592a2)) (q (w 0x18ec67481ca864b 0x390c17a83418b4e 0x1c6405f8d410a4e 0x38e4192818b1c92) (w 0xd0e26e806906fe 0xa741aac1d70ac1 0x1a7c3af86df1272 0x25ac3b78c951696))) (q (q (w 0x26dc4bb89a7129e 0xbd447d8ca1111e 0x75c15988ea853b 0x21247ad869f1272) (w 0xbcc063818712a2 0x16ac2d484b30f6e 0x35020c3c4e51812 0xace37881870a46)) (q (w 0x25ec00d826f0435 0xcfc65488e71092 0x26a44d389ab05e6 0x375c64a8bcd0f6e) (w 0xacc2d3863b0966 0x6e403f8471053a 0xdfc72183250686 0x62c7248c090de2))))) (q (q (q (q (w 0x1c8200dce3909ca 0xc6416e421b8526 0xd3c00d821b1ab2 0xbca00dc06909ba) (w 0x342c00d42938d12 0x23c465981b88037 0xb0c14c88111702 0x25ec63d876f1c86)) (q (w 0x3c3c4d389ab1092 0x2e4a14cc6f10e72 0xace4a88ba70ffe 0x33ac18cc7b705b9) (w 0xf44159433f8436 0x23ec238802f1a82 0xdfc72482f50de2 0x1374259801b0262))) (q (q (w 0x21041e88b748567 0x1cdc03f81b3005e 0x25dc4d38c7b1aba 0x87414c82b3121e) (w 0x390c2c680f30de2 0x342c71c84b3067e 0x62c26e806906fe 0x342c18c801b0262)) (q (w 0x342c18c42b38966 0x33ac10d43198966 0x24e42b08c948437 0x21245d1869d0dbe) (w 0x25d40eb81df12a6 0x31ec24b897912ee 0x1bc40dc807f0fee 0xa6415987a11c92)))) (q (q (q (w 0x16341bf8d0b1c72 0x1a418c821b1c86 0x6c098818b09ba 0xfc48388408533) (w 0x245427684f3099a 0x1a74398873712ae 0x35041e885a91dee 0x390c2c68299005e)) (q (w 0xacc3d083190436 0x1bc4034821d09ba 0x6c098818b01e6 0x6e2598d0b1c72) (w 0xfe1bf813d1c91 0x320c09ec7b705e5 0x1bc471c831512ba 0x222423881b91c92))) (q (q (w 0x86e01f801b0466 0x1b1c78c82910485 0x203c1814233808a 0x269a121c2ed17c6) (w 0x1edc1798e9b062a 0x35ac0dc84710966 0x1bc423d82e1080a 0x392417682431112)) (q (w 0x1374034803f0036 0xa4671c8489069e 0x90c44486f113d5 0x1a401f801b09ba) (w 0x17407f84928533 0x17344dd85531cc6 0x14a46b540ff8baa 0x18ec07f84c30436))))))) (q (q (q (q (q (q (w 0x38e4721849d0c72 0xa443c187890eee 0xbb411983d10966 0x1a401f801b09ba) (w 0x30843f640ff869e 0x1640d482f10523 0x35ac689821a80b3 0x12cc14c80ff00b2)) (q (w 0x90c44486f11c72 0x8cc1e88e430262 0xfc00d837f05da 0x342c1a784dd00d2) (w 0x3fe244887480b3 0x6c26e82ed00b2 0x1661a78069007e 0x1a400d82ed01fd))) (q (q (w 0x3fe01f834f09ba 0x16fc3d083170d45 0x266c4a989310b6e 0x1074144421b8fa6) (w 0x3c046b087eb0836 0x252c4ce864710b2 0x255c5b489531746 0xdfc0dc89e9129e)) (q (w 0x22247248c090de2 0x3fc71c8e4300b2 0x1a401f801b0486 0x18ec294423389ba) (w 0x35ac0d482f10522 0x1bc41bf82330e2a 0x390c444834f05da 0x6c12180ff1c72)))) (q (q (q (w 0x3fe26e8069007e 0x1bc407f821b1a81 0x6c12188891c92 0x16426e8069007e) (w 0xa8c35d401b9a16 0x3fe1b0805c80b3 0x1faa0d4c6e7045e 0x348210dd0450666)) (q (w 0x8ce40888f105ce 0x46008806f051d 0xb7a037c0ff0dcd 0xb4c63c40ff8eb2) (w 0x2ec33a88bb00c6 0x1cdc03b42899bde 0xa3e7878d5d0fd2 0x3024079821d0511))) (q (q (w 0x252c0c581311c86 0x26b45e1897b144a 0x113414789a71356 0x390c444818b01e6) (w 0x1c2438586748513 0x1dc39c841b0ff2 0x113414486410c7e 0x22240c58c0901e6)) (q (w 0xb6463c40779c86 0x4c431f8065117e 0xa260c58ba31e1e 0x3f54287860106c1) (w 0x1fc202847d0dce 0xa2415a87ed0e56 0x23744608d2d0c5a 0x26744ca897b1746))))) (q (q (q (q (w 0xf5c6b08193028a 0x11340c88077009e 0x58c7218889043a 0x51634b8d6080ef) (w 0x28943e98d5d079d 0x1ce439b8bc31746 0x19b47f78947128a 0x84c3f44163828a)) (q (w 0x84a0c9cf0f1aba 0x30240b142138e72 0x4c4721858d1112 0xf6437b41638316) (w 0x914284862d025a 0x1b9c37484f106c2 0x18ec395807f0fce 0x25ec5d182bc8513))) (q (q (w 0x3584795899d132a 0x1c2438580bb07ae 0x1634604821d19f6 0x58c144818b0262) (w 0xfc226834f00ee 0x38e4721806906fe 0x137400d8e491112 0x62c27c8130851f)) (q (w 0x86478789ab12f6 0x190431f8289051e 0xd3c721807702c6 0x6c01f84dd00d2) (w 0x22240c5837f1c92 0x28740c540779c72 0x3eec1e841639112 0xb4c027826d0cde)))) (q (q (q (w 0x1940d9876f117e 0x106c20e895312f6 0x1f4c3fc899b133a 0x58c2c185890e06) (w 0x1a410e84dd089a 0x62c1bf8e491812 0x1dc71c88890262 0x58e39881ca80ef)) (q (w 0x342c0c58e3900ee 0x1a4c26286ac80ef 0x3740728ca504d2 0x48c09081250176) (w 0x1ab410180d681cb 0x9a206bcca50d5e 0x48665280d70d26 0xa2600d87e300ed))) (q (q (w 0x34b413c80e50235 0x26ac65488df12f6 0x163470889a9134e 0x62c3988c091c86) (w 0xf8c31682af0a66 0x137414483b7176a 0x1dc098837f0036 0x3961798d0b1c72)) (q (w 0x35a144c6850b01 0x1e846ef828f8c82 0x24c43988e570b72 0x42429142919952) (w 0x1d40dc80790213 0xa6609882f309ba 0x1904090888b0341 0x395c0578cb50ce2)))))) (q (q (q (q (q (w 0x24c465482911296 0x1634398897912fe 0x128c1f584f28243 0x329405782890a22) (w 0x244465482911cae 0x48413c8de51262 0x1faa0d0c7310b1a 0x25244d48cb5057a)) (q (w 0x137422681210342 0x3cc1bf8069043a 0x1cc47248c09007e 0x390c14c8d410b1a) (w 0x137417980e51022 0x38e403b81310316 0x158c6c940779a16 0x1fa40c984a9093e))) (q (q (w 0x2e8c2db85fd192a 0x251c4a2893111ce 0x18ec2d38cb51292 0xf64292826a81cb) (w 0x1da090c25f1ade 0xabc11940778c6e 0x6863d98e388327 0x2c71c863b19d1)) (q (w 0x62c1bf8e4905ea 0x1a401f81931c86 0x18ec256400b89ba 0xfc0c98e431c72) (w 0x2c68584dd00d2 0x350429085a705e6 0xc12005c6370c52 0x8ce2ef80451eae)))) (q (q (q (w 0x3252135c1cd1389 0xbd40dc84711b5e 0x390a13cc37f1c92 0x1c409042898682) (w 0x482148c52700ba 0x1cf423941218e7a 0x1f9413c84ad0522 0x9fa13cc01b09ba)) (q (w 0x254c4988ca90b6a 0x1fa47f789a90afe 0x60c0c98e4304f2 0xbcc0c587310bbe) (w 0x1edc13580a703a2 0x1dc02282e70966 0x6c26e834f007e 0x1a4005852700ba))) (q (q (w 0x22441ff8bec8307 0x18b45a589a91952 0x18fc3f1846b1bea 0x1cc434481830c82) (w 0x8cc179826b0322 0x17417384b30f6e 0x30241a782890a4e 0x62c1bf8e4905ea)) (q (w 0x1dc0c98e43008a 0x2ed4034803f0036 0x38e46a084dd0016 0x11c434f41839a16) (w 0x26a4017895300f2 0x16540c487ed1de6 0x2ed402287fd05e2 0x18ec69182e70bce))))) (q (q (q (q (w 0x379a0c4ce430a46 0x1edc0178079190e 0x148c31d84b30316 0x390c0c180f51c72) (w 0x1a401f801b0326 0x19f4179402f89ba 0xbc3448471123a 0x29c0e881890346)) (q (w 0x2fc005837f069e 0x60c07a8e391a46 0xfc00d80770326 0xe5a005c4dd00d2) (w 0x2c141826b0d82 0xd3c0c18d2305ce 0x1a403b804509ba 0x169c674400b807e))) (q (q (w 0x2c3f28324805f 0x23a47c7400b82a2 0x1ba4004823d00ef 0x203c71c88891f8a) (w 0x7341058073100a 0x1a0c35d800f072e 0xdfc00886c70546 0xbb4724801b007e)) (q (w 0x4603484dd0016 0xc544ae89a70435 0x6e4724837f0d22 0x38e400482f300f2) (w 0x2fc6c08888817f 0x137403482ed069e 0xa3c08740bf8016 0x16ac4a78ba3171e)))) (q (q (q (w 0x35041e889b713d2 0x392417a8c09188a 0x2403c813106fe 0x6e417986911c72) (w 0x390c00584dd1112 0x137444481930c5a 0x18b403b803f00d2 0xdfc7248009017e)) (q (w 0x2fe3db8e390022 0xad207ac6390569 0x3d40c781390c76 0x18b41ec8479076e) (w 0x1d3403b81a301be 0x390c444872b0e66 0x32942b240df805a 0x32a4344870d1122))) (q (q (w 0x18ec39287e91352 0x3c0459e8a1e81eb 0x75c1008882821f 0x22dc1c2874504aa) (w 0x57407880dd01ea 0x3d617a86891122 0x3d438781df0d3d 0x3d6344810f12a6)) (q (w 0x21646ae82ab0671 0x123c07a899b1352 0x3d631d8689021e 0x75c43f88b104a9) (w 0x357425c8219004e 0x22445d185af0b5a 0xad44cd89950e8a 0x3d402783d71ac2)))))))) (q (q (q (q (q (w 0xbd4604863b02ba 0x13e344848f1112 0x6a431684150a11 0x3d645886d3038a) (w 0xc845c580a30b61 0x8640be80f50d1a 0x254c1eb8143091e 0x1a244cd889110aa)) (q (w 0x26545d18d5d05ea 0x26545d1840d1ac2 0x80c10640a39ac2 0x1b9a07ac41b0e8a) (w 0xf442df4143899e 0xa404f80b71a82 0x18b479c81ed0276 0x26a44d3893111d2))) (q (q (w 0x22240088e49007e 0x50c26e800b005a 0x77c64040298036 0x86405d88590e1e) (w 0x28c07a80291aba 0x1a24247810f009e 0x30241bf8e4301be 0x38e409882ed1c92)) (q (w 0xbcc01688890da6 0x2c00880bf0f6e 0x1374034803f0036 0x1df411d4029869e) (w 0x15f4200815f02a6 0x194c21387230b9a 0xbb4399874d0ff6 0x28e2ed8421070e)))) (q (q (q (w 0x2de2d781251815 0x21ac01380d31f19 0x1d1415681cf090a 0x48c12280d70dd6) (w 0x234460482c913be 0x18b4474895d0bc2 0x21ac06940df9c92 0x54e01381cf1f1a)) (q (w 0x54c0b2905508e5 0x35a0a9c5ad01e6 0x22440a980630e8a 0x3cc05b80df11c2) (w 0x234420282f51812 0x18b4474895d0bc2 0x18e09886891c92 0x18c11385010cf5))) (q (q (w 0x414c2ce85991faa 0xe1c21083b70146 0x22243db82f30052 0xd3c71c80bf005a) (w 0xbb41bf801b007e 0x4403484dd0016 0x4ea005c4b30f66 0x460998143142e)) (q (w 0x12200dc12d1699 0xa611c823b0d8e 0x120a01fc2650dd1 0xfbc17587170982) (w 0x1f4a031c4f7044e 0x1a636d81b9216e 0x1904150848d0441 0x320c32b86dd01b2))))) (q (q (q (q (w 0x246a28691208a 0x1e40dc8e3905e6 0xca41bb82608147 0x392205bc3dd065a) (w 0xdc41bc837f1962 0x6bc27d84e70b4e 0x380439d8c451a82 0x1a443128bb50596)) (q (w 0x175c25940bf901a 0x11fc63184730ade 0x20431640d78b3e 0x263406c837f050a) (w 0x2e3c5bc81fb1bc6 0x121400b894f1746 0x127401589e9136e 0x30242aa85790a0a))) (q (q (w 0x1cec36980790d22 0x18b2015cd410b4e 0x4fc24682851bea 0x320c4c686dd01b2) (w 0x2e8c5c78b791942 0xa540e88b89129e 0x1d9414b82bf0572 0x169c06b86810056)) (q (w 0x3504175871f0066 0x348415782d70c4e 0x1a4460484fb0c42 0x1cec3f286d300f2) (w 0x11c700859f101a 0xae17980bf09c6 0x13ec31081551a81 0x1b4c03c802b0262)))) (q (w 0x1e44b9402b85e6 0x18846a085a70da6 0x3922040c13109f6 0x32844a78ae9183a) (w 0x35042d386d300f2 0x380434884fb0c42 0x1c7c406859f0cfe 0x5fc0811a42))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,15705309293),(3,1842008533760098308),(4,128658296529007),(5,12215287865),(6,905329640121639065),(7,4706088541220902511881684694409369),(8,72846562344939210748944474),(9,1153060608600088757),(10,734173611150237787),(11,878288799226093659),(13,71939794188725254859743413),(14,4685968444013658136602),(15,25692477869176789232009237),(16,22971509232241996432949276),(17,3136257265096450080786),(18,1139543209829376169),(19,255039224581488759049782706180),(20,72844569826326987182211224),(21,76473450457220445610434667),(22,139104396075201),(23,38387564200847579428855858),(24,1042383900642491039044491452485),(25,1144045712696983711),(26,475423985896274856715061968938),(27,562985691240636436),(28,856686849419555600068040286212),(29,4706051406344565178882789412642967),(30,89463204123841691059011609),(31,1085497268340342883),(32,145140366901257),(33,145140367032329),(35,11275534473),(36,13423018121),(37,13423149193),(38,111234309995293603218694183),(39,42208100347860009498815264749433315381),(42,70729982713722604927254677),(43,138552693596251),(44,633898146602515014587224760473),(46,13691617436),(47,16979951706),(48,38388006922698749643251765),(49,633898146565729612830996865114),(50,222656339492894),(51,1013428127551529110),(52,15704498212),(53,9298244509867460689985),(55,8781713157801966272602),(57,1035932929870848162),(58,9335110973667598205121),(59,4686036005152746823733),(60,1917037),(61,1260141845905173836389917334615779166837587972),(62,60149798141751235799932432834730622980),(63,131957099847791),(64,1139534414205509735),(65,25503285373),(66,13020446739),(69,11437260579666835709971),(71,37222278565190252942381805418559782974),(72,869297544567791779),(74,1747438439814627332),(75,106663500767381),(76,23576378033471526839533598),(77,1724932538856038453),(78,3615971712745964191769),(81,945895611009718453702929162312),(83,76473265823117933456728228),(88,10182836931263069331474),(89,10182981046451145187346),(90,873797844385079445),(91,869297544567668884),(92,128108541313192),(93,1769956437951479812),(95,9335137992509469024306),(98,96717644530288698027581469),(99,4685981960860928368719),(100,7822266265150013268120),(101,14093884486097931083823),(103,3456788386330035060783271328283228950782746628),(105,1252017190694215698),(106,170982447259707),(108,13355938164705535516714),(109,279803768207655981692475416580),(110,1783467236833591300),(112,34156176091577611851022340),(113,1274554980711415812),(114,38387564173824331994439735),(115,131957033582792),(116,1245208),(117,116558635663509),(118,38387453542908282603651134),(119,1153060608600187068),(120,1823999633479925764),(122,69825901027375),(124,1139533865322274911),(126,9335110964320407085237),(127,1062978720179544154),(128,9482765981702570713241),(129,4169459615447751761993),(130,4685896368825018261526),(131,113262516986039),(132,5131977030568172412628486798975049),(133,76775497467183221668536490),(134,1805985234970443780),(135,68726054035529),(136,76775645018614514270404702),(139,2535568625127132316928508395184178),(141,1153060608667033690),(143,869299194237984811),(144,584378730461742728833928609882),(147,1270046982769172501),(149,58035154713019594432110642),(151,63477898215835743663504463014115262494),(152,1638472),(153,102814874558554),(154,114860128277471259376836674),(155,11585118260682169860122),(156,102815008776282),(158,1761382),(159,13355929156956256428111),(160,596755109204229364154937811097),(161,1071986469458436186),(162,37782510954689810357551133),(164,10995047629754472947746),(166,1157564759124213952),(167,188186231035255650212670251012),(168,126),(170,486445390712447049),(171,264946674236677399775751061508),(173,1008911880453030037),(176,579420018538385037901041459253),(177,8523751535),(179,2256096857029578091067287404541487849038693005445787090978),(180,179775386009630),(181,12986944728737795006495),(182,210015244001311),(183,1270064574820999191),(187,29621708139352918277414950),(191,224855362748446),(192,12765628835850292469837),(194,118790096345335697382801426),(195,2241397774672300235409508336498684450688131125),(197,1966192),(201,1139534413736255641),(205,7121258459103539544200),(208,1761406),(210,572019282264277054),(212,72846562344939210748952666),(213,5192893617573557325512256091717806),(216,65289853067617963254128681),(217,213860246470686),(218,93695551328666362029875225),(219,4685909893917819985952),(220,1917034),(221,23576045938032805247467550),(223,139652406706239),(226,1342130966160039973),(227,128451984121095870547787811),(228,9445872505652732403868),(229,102),(231,217708537167902),(233,3615944689498932527129),(236,1144017671995867295),(237,2804202359321729925138),(240,10773132750418941878306),(241,2631807837403796522729951993611649843954262180),(242,34156213169747981628776489),(245,94569275629730),(247,596758434119213221855565930672),(248,846779545894019226),(251,13209336986884242743331),(252,1585320401457127453),(253,1612358492499599401),(255,59485244978699422754125032358682968068),(258,945824577541238800366258470942),(259,139099764916314),(260,633898146676459634463287673025),(263,93701122830846773298651174),(265,1765480880501809182),(266,1157564758318907584),(267,1837520880340107335),(268,215509513912350),(273,129660651731338809508601876),(274,1053945679448416410),(275,15100903514),(276,1572928),(277,1724930340437008413),(278,1787965339641208836),(279,1085498367852109997),(280,69289822794226182127839856742009241644),(282,76775607953990680858509482),(283,1720493263679111233),(286,104466222497850),(287,846779545558491293),(288,77378779596215884910428319),(289,9335137999112310694041),(292,186923084324932),(299,1751936541212688388),(306,16175194211),(307,11437274093764252966934),(308,1787965338231652356),(309,569508035374402786927337349256),(312,1558297154224300058),(314,38386973864503173064351776),(315,1346612574749343748),(317,1153060607123529834),(318,1517749360589422596),(320,1769950939722170372),(323,183),(325,34897388199037962686445561363583082366148811104260),(326,64382384290980105672786084),(329,1884259),(333,208919693000829),(334,2576145827362085657844693384749109),(335,1751961284318208030),(339,11438017253674137903145),(340,886454532439454422123831173156),(341,210015244501039),(344,633901773527511777319536885920),(347,6896229738623997239903726631813124),(349,15237582615369187074103),(352,4612172440176251281444),(354,117582129842008784969932846),(355,4686035980413466746918),(356,11585393046780497068058),(357,77380144799395826833367193),(359,13577312605488443564077),(360,9298212981919142281284),(362,11216124826914795126824),(365,1585320401255800863),(366,139654890127590),(369,1751946989861617668),(375,130304477405357),(377,1884262),(387,119988027662287466500734994),(398,123710025162926),(399,4611978786491785781273),(405,1769961388371099652),(407,4612127416275209461810),(408,93695551342177711003418671),(412,23576857594774246886965252),(413,14130485214428430385174),(418,4685909895568496795707),(419,1144028117624897718),(420,12148048029),(421,15385147557460670873604),(422,954852741670437013),(424,15385539379425553637426),(425,122609976328282),(426,21103421447709748394294634281234161701),(427,100066832949305),(428,105565331324985),(430,1765463285496799278),(432,129206375243866),(438,3136257270044453732370),(441,8486321964776662933545),(442,572013781887344681),(445,126039298403418815427469397),(447,1490998),(448,14315177831297999798312),(450,1787979085415464964),(451,72846082535912671599206553),(452,1139543212648046773),(453,4611978783193049743396),(454,105565196886077),(455,72846082585455016682102953),(456,4685914399168258334775),(457,58035154771588933066358932),(459,70125113998057619821199513),(460,1013427027100213401),(461,1720444883556851791),(462,6491148519160537985221788831162394),(465,139650863120447),(466,52178243255080958149180773441946755098),(469,14499703851815465615364),(472,309516142797475434818339037188),(474,8376949636931952490052127621267486),(477,13422469189),(480,77380144655278989490167977),(483,102761830983068566870712357),(485,3984938117768413618217),(488,14228717637),(492,113262651236539),(495,52178243255081260602010120081843200026),(496,1720480069539733611),(499,112162871140533),(502,8892389092256921264297),(503,112163139592373),(504,106115020071065),(508,1153060608666935469),(509,7121285485099551572116),(511,255041340828965974745089818628),(513,71939794188737900787032236),(516,96717644530287048760139807),(523,1612350796187099174),(524,126034132639500296744484900),(527,419242000676267537638281768333775263219730),(528,8892344059559786389657),(532,9335110964320205766843),(535,72846082639502610794053768),(536,222852783929093840212819329028),(537,72846082603469414788882585),(538,7933059323981001466009),(539,842272647731691668),(540,562985691240636457),(541,14315236411078370099204),(542,213861655527428),(544,6862999512079604842516),(545,1144019871287689398),(546,9445872508402115453085),(547,225328059175747842285173432324),(551,277323052425806766473933455364),(554,1612420623699329062),(555,528171407713045519509657062118060819054596),(560,960752695830319249152429752324),(561,1144052856703631470),(566,72846488341756047795757220),(567,1153060608600088763),(568,1917027),(569,13825851550),(570,242663753787876050948525039647),(571,8781713157804315213980),(579,1247513591066845202),(583,4685936919366425239625),(586,11364059140601177145364),(588,29621708139352918277414934),(589,3772978834840964075139390450917431),(592,683372220534966501408489250834),(598,9371981919625543401554),(600,11953868503918762827842),(601,214),(602,1558357077809389594),(603,122059347935322),(604,2877989338365145890834),(605,104582487770191247712870428),(606,841824919191936770919891222532),(607,72846082535912671397937305),(608,72846488553453819128053921),(611,117582129842005486636482625),(613,1468216364308684866),(615,129206240960602),(617,8892402623947866644649),(619,8892344063958369771673),(620,106397868842561389873135648),(621,12483739699),(623,126033985092572603837014045),(624,132507057299612),(628,122609976598618),(629,7707630123939423145031750302138372),(631,56826302738912110654931017),(632,129206509461594),(634,15101239386),(635,15101173850),(637,16980385882),(638,77380144655277889911382176),(639,3542202753600092225566),(641,25692736060538478311809058),(643,123710025162842),(645,1878047777616207907),(651,1585390227022397465),(655,2974053),(656,16980222042),(657,16980287578),(658,13624369242),(659,16979828826),(660,14295474266),(661,14295867482),(662,1008922878455021659),(664,14966939738),(670,124828527693225132896772178),(671,15680218895398507987012),(672,1139516820879220900),(673,1585336894332592153),(674,1135030265091162203),(676,1720444884227727407),(677,4612127421224354021426),(684,240183944479044117070688296964),(685,1657386792527847503),(686,210015244394575),(688,2576101250941131395784070798860322),(691,139103321956523),(692,239480564307933048531931422559934300502463760751231000),(696,127254089670633744251674628),(697,1139543212648136897),(702,72846082666531905810735257),(711,68726657818669),(712,6815701749346197538292087801585689),(717,72846082634999010831040665),(739,23576414949485369715179550),(740,578529539658616447770048764928558920663075),(741,1720444882751332383),(748,1013427026294808729),(750,38386973850978080128409625),(756,1603335347977494563),(760,132507192058014),(763,869297544567750809),(771,959378883769442473),(790,1523770),(795,231),(798,881501563171890735469918748706),(806,14094370921041806483550),(807,130304276013204),(811,14094924830806597451855),(825,633893007081312119729127932056),(827,72846488364281742715338916),(828,1751943140833026114),(831,77380144848943669944098985),(833,8892235973167320187033),(834,1612350795918270511),(852,1085491219281592478),(859,1878057675569782834),(860,1085491219550183601),(861,77380144857966262361792681),(871,4612172458870298001482),(881,5192925804921273150664215358734510),(891,918840439607877786),(898,777511577262194832877031866391),(899,38387010757986372681130037),(904,1860040527677186101),(908,139104127639708),(910,29621818896379103888711705),(914,4686036005156035502171),(921,132507192090782),(922,1603340848153141321),(933,8892393616748611903657),(937,846777347407552660),(944,1603407919570575428),(948,4611956265194912890900),(949,10441091348295003054098),(954,29621708125842119395303462),(967,103366643802266),(979,237501088940082),(995,14130701413051953242153),(998,208915598811213),(1000,4611978786492054437920),(1018,13356212885382383886439),(1019,38387564223372723652878391),(1020,572025879535648830),(1027,115464222261397151128420383),(1044,53174312725014208473401163096372215840),(1050,27985420396),(1051,572015983461122086),(1052,441399498229973028),(1053,3514709),(1054,3547457),(1055,229253677752355),(1058,3252489),(1060,3416427),(1066,3449141),(1068,208915598319661),(1069,15975150601404246343700),(1070,72844901930781155104465056),(1073,3252501),(1075,3350805),(1083,3186971),(1084,3219739),(1090,126034132481866612198375459),(1091,27985420401),(1092,2064508),(1094,14131052738358679347251),(1095,233103042428978),(1096,231453774987314),(1101,3219749),(1102,3252517),(1105,8892402629447035560123),(1109,3481897),(1111,3186987),(1112,3219755),(1114,3285291),(1120,3383643),(1122,3416373),(1126,3547445),(1129,3449143),(1132,3547447),(1134,3383611),(1135,3416379),(1138,108504708255088173711245348),(1139,3416411),(1140,229256563482677),(1141,1486237360290619461),(1143,1486240109874995269),(1145,1013423178809458849),(1149,229254751731762),(1150,3219787),(1153,3252549),(1157,3252551),(1161,3481929),(1163,3187019),(1166,1139541563380416668),(1172,38387342839913744695730217),(1176,3449173),(1189,3514721),(1192,3416421),(1193,3449189),(1197,1468216364308684869),(1200,4685936919366223913033),(1205,3481963),(1207,10182981076687983411221),(1209,486445390309769289),(1213,3481969),(1219,1603350193733214249),(1224,1067459227311104173),(1243,486442641329258546),(1246,1459212463790161989),(1248,15532644931812305838116),(1252,1720568580225638479),(1257,563009331411722281),(1264,17613853160288775911932482322849480708),(1265,968391030826508441),(1266,1720444882952609847),(1268,195720318378052),(1270,14094177265709348806750),(1272,8744810636617775857818),(1277,7527118359970660556956),(1279,13355951675504417628234),(1283,38388006895667805627547673),(1284,1342104577746755623),(1285,1612358492768493606),(1290,463917496366866482),(1297,104466155413658),(1301,208915598368797),(1308,1062978718233223331),(1345,918833841128644764),(1348,8301940156211544694937),(1361,76473450493255292561400001),(1370,441399498229973042),(1396,139104395993269),(1420,1603343596663513133),(1429,239462111712264469002336358348481760792121526676840466),(1435,77380587593332631518388400),(1436,27985420395),(1439,68726389317673),(1443,1711436585125814325),(1444,1711436585461358645),(1445,1720444884026351671),(1446,869299194237984922),(1449,210564865859637),(1452,139101912670389),(1460,3481957),(1462,186926976639058),(1463,3481959),(1464,199567937781810),(1465,272379151208766884959312298022),(1468,3383659),(1469,563010433741979690),(1470,4612181473215237333045),(1471,1630371791967707210),(1472,1630365194897940522),(1476,195720318345252),(1477,1603335349118509092),(1479,3383655),(1480,562982392772861988),(1484,4685954936513512489010),(1489,3383679),(1491,3416405),(1492,25692182694251661986512916),(1495,2924885),(1496,25692699261632521009700884),(1497,3615944689499939045396),(1498,139101912703165),(1501,77380144655277889508679840),(1502,14093884482799194873915),(1503,33249260510079333622497321),(1505,3416445),(1509,208915598417979),(1510,4685981960860928294960),(1511,1139515171880214682),(1514,12765570287405265018909),(1515,846777347407716521),(1519,869298094726373546),(1521,139104396091548),(1526,1612358493171146790),(1527,196819494158374),(1529,1612358493171146822),(1530,3121493),(1536,4611956265194912890916),(1540,5),(1542,869297544769216676),(1546,196271349284926),(1549,1720444882952658999),(1550,1603340847884443689),(1552,25703719020),(1553,72846082535912671397879968),(1557,93696436745360302324047897),(1560,1139516820946329748),(1570,139104395894977),(1571,14228742341),(1573,68726725296196),(1574,563009333962121289),(1576,208915598417973),(1577,25502392427),(1579,3984938119419493163028),(1586,38387453335714659312222246),(1588,139104395993275),(1589,195720251088973),(1601,1612358492768493638),(1603,210563725279268),(1610,1720444884228071518),(1612,186923084324937),(1613,13577312605488443564073),(1614,1585320401457127449),(1616,227055728476210),(1618,1612349146650828835),(1620,3449191),(1627,13208364209366475661353),(1628,93090424309049696622772249),(1629,1058458075168858268),(1632,1032507282617020698194937790500),(1634,11363487116369903132708),(1635,1612350796187099206),(1640,572025879535640670),(1643,8892344075503443386521),(1647,42540184240299690497366575717697265689),(1648,1603343596931948585),(1649,1720444884026400827),(1652,4685981958111276711986),(1655,186922681573396),(1657,1657393389933281360),(1658,1139543212849717450),(1663,11363464597822077575204),(1666,32644797429120939409686569),(1667,15705358435),(1668,1468225710895726663),(1669,255),(1672,441399498230013988),(1680,16980385964),(1681,16980287660),(1682,6166585413865649138679527527186440),(1686,11585127268431583174682),(1687,1720444884228071486),(1694,123156108107928),(1696,1736788),(1697,1058450378654703779),(1698,1720444883825385566),(1699,14093884488297558581339),(1708,139103993340097),(1709,1720444883153936415),(1710,1720444883153903647),(1712,208915598319645),(1713,1067481766225600674),(1715,1139539911093215405),(1716,1153060608599883932),(1717,132507057873052),(1726,77379554463065167451775136),(1727,563006582632587305),(1734,11437260581316170539046),(1742,4058747612061388652585),(1743,186922681647181),(1767,11437553315291949621270),(1771,572019282264440900),(1777,13208440772759499759657),(1781,1603350193397997645),(1783,1585320401457225801),(1784,869299194237984938),(1786,1139516821349032106),(1788,115463853326510728799469599),(1789,1032507282617020698194937790505),(1792,1376296),(1796,14093884491596361588791),(1797,13171227499348166475796),(1800,14093884491596093153335),(1804,230905830973493),(1805,1657386792662081613),(1806,93090424349583742737989661),(1808,169882935631925),(1811,11363577187812761837597),(1815,1896074272699867186),(1820,2080894),(1825,1835104),(1828,1474612),(1830,96718677547956825762471984),(1834,4169446102448839639090),(1835,186922681409555),(1842,792374714829109685930913316909),(1846,186923084324884),(1851,1878054926387961875),(1857,11476992165),(1858,77380144857965713075740845),(1859,99135717566478937183559705),(1864,208915598368813),(1868,13208440770558865891363),(1869,1720444883825385534),(1872,93091900048575592447320089),(1878,130857723322443),(1883,1387139475112747028),(1897,11437274093764252966950),(1907,1139515171880214698),(1912,107605761446326966176481300),(1915,34156213174252132622835785),(1920,25502392397),(1921,195721459228708),(1924,7822248249101095469207),(1927,1720444884227645487),(1928,208915598417949),(1931,14093884482799194873911),(1933,4685968447310448222249),(1937,1720444883153985567),(1938,11216124833512066236456),(1939,1585326998728319008),(1944,1720571878760570927),(1945,11437233557519181594646),(1948,1071986469458370723),(1951,11437553318590417379366),(1954,1720444883556900943),(1956,1585336894333083728),(1957,11437553315291949621286),(1965,195720318345284),(1966,5192893616666457123424463413010607),(1969,563009333626552370),(1971,572025878461554747),(1976,959372836052836505),(1979,38387453497865138430525490),(1982,8389484612),(1983,4686036005156035239995),(1984,13356212885382383886434),(1989,4686036004055584088119),(1990,11437553315291882373142),(2013,15101239468),(2018,103915929772194),(2021,9335137999664885350570),(2024,1607854893543809086),(2025,139101912670395),(2026,112163139592379),(2032,1085497818096607445),(2045,4685981958109330333737),(2048,869298094726373530),(2049,96718677547956825762471968),(2053,1148557009375371445),(2054,968391031027835033),(2081,869298094457921700),(2089,72846562344933714600403120),(2101,68726054101069),(2109,228706942173246),(2112,846776247090618516),(2129,918837140468826260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2466517 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x364128848d04ed 0x2de40fd8c830dba 0xbec60e894f171e 0xe545748e4905f2) (w 0x1a4436980791812 0xfe472440d78e76 0x35c31682f701bf 0x167c33f8e01017e)) (q (w 0x1c7c136880d0102 0xf2c70040819a42 0xba40b040bf8d7a 0x1c7c40687971546) (w 0x17c40b2807c81af 0x2c71380d70e56 0x1e46048309017e 0x22444b4837f0c5a))) (q (q (w 0x1b4c2388ca11186 0x37c6a085a709b6 0x1884690871f101a 0x31a404082f309f6) (w 0x25cc0984081850e 0x126c31640bf9a82 0x1cb403d40d786fe 0x390c0dc807905e6)) (q (w 0x2ca03dcd071812 0xd5c11440b38116 0x4b624e89e881bf 0x252c31d8c9d01d1) (w 0x390c2918f17135a 0x403209dc37f0452 0x1e40dc813b025a 0x8a478b89a912a6)))) (q (q (q (w 0x12cc721852306fe 0x4b625981a10c42 0x402c71c86210275 0x46425a8fca8277) (w 0x54e12f8437046a 0x1d2448e82830519 0x239c0a9862d054e 0x38044d489a711a6)) (q (w 0x1f7c0808f170c76 0x3042918d230c56 0x402c7218e390276 0x4c1bf82290c42) (w 0x342c10a4101825a 0x1884080812d0026 0x358c0ec4013850e 0x644f8801700da))) (q (q (w 0xcb40f48392802f 0x5200cc32d03ce 0x5612d81f103b2 0x1cca036c0991701) (w 0x230a008c0110272 0x8a424a837f0576 0x4b613a837e8203 0x1eec114819f0c76)) (q (w 0x390c259813981d2 0x14fa09dc5230c42 0x15a425585130b0e 0x26bc42a883d1cca) (w 0x3c5c17a89a91356 0x8a4005837f0746 0x4ec07987bb1c92 0x1e40dc84711c86))))) (q (q (q (q (w 0x4c31085b30262 0x390a09dc5230966 0x21209cc6210272 0x10f41178f390806) (w 0x16cc2b4809504ca 0x26a442a8e651812 0x26bc41e80c505ea 0x8a4724837f1e2e)) (q (w 0x74423640858016 0x54e6fd8cc11c02 0x3f4c691825f007e 0xbd44d380850a66) (w 0x2c1bf83a31e2e 0x8a423782150e26 0x3cc3108e431c92 0x148c09d81390baa))) (q (q (w 0x12cc3dd84b30026 0x102424340859c72 0x137c41e80870166 0x269c4d7810511a6) (w 0xdfc08085dd1352 0x102c72483b913da 0x1eec31d82290c5a 0x16cc00986211c86)) (q (w 0x2ce3dd800a810f 0x12cc0098523010e 0x21671c8085010f 0x3b2080c7bb06fd) (w 0xbcc004820102ae 0x1c1c73285af0f6e 0xdfc06282f51e7e 0x8a4604800b0746)))) (q (q (q (w 0x18ec0dc80791c92 0x2154469883d0f76 0x18ec11b89a9135e 0x4c11484710a46) (w 0x31625986211c86 0x3b63f684050851 0x2c1bf82f502a5 0x1eec34485d11c92)) (q (w 0x348c12f80ed134e 0x18ec3db871305e6 0x3142378523042a 0x390c25986291fa6) (w 0x38e404280130c42 0x4e6858e39010e 0x111c45983a501b9 0x27c2042c2f7070a))) (q (q (w 0x1b2043c34d01d6 0x34bc397855b02f2 0xf84773406d992a 0x2de45c082451746) (w 0x35041dd89e9129e 0x38e403f80790026 0x1b2062c1b90316 0x2de45d189b705f2)) (q (w 0x27a44a88977129e 0x31472484fb0b4e 0x27a44a88977059e 0x8a41ca83bb08e2) (w 0x35040c581b900f2 0x1b671c807f0026 0xeec2058fd113d1 0x1e471c862d1a82)))))) (q (q (q (q (q (w 0x1b4009818b0452 0x3161a884fa80db 0x1ba036c06d0371 0x169c6cf406f8e32) (w 0x4161e38b8a81db 0x1cc43788c151eb5 0x348412f810a8273 0x136a09cc3e90272)) (q (w 0x13ec2d388910f76 0x1b409c87eb1352 0x12cc0098d410776 0x1a240c58e390e62) (w 0x224209cc63705e6 0x26a44a98931020a 0x1a2439885a70fd6 0xbcc09c8e4909f6))) (q (q (w 0x62c71c81310c6e 0x4160098d410776 0x102c3168d671a41 0x8a40368105080a) (w 0x2d4043406d9c72 0x13ec3278015002e 0x1faa00ac3e91a42 0x1ee40054017837e)) (q (w 0x117c792845a820b 0x190c2af85fc8273 0x38e4398813c8277 0x2264253863c82a7) (w 0x55e34481b303fe 0x123408e80e10d39 0x19142fe82710062 0x13417a813b02ae)))) (q (q (q (w 0x2fb465288911cee 0x1a247fd80f517e6 0x239c4bd863705e6 0x269c4d589531952) (w 0x169c0a987eb1352 0x1b425984e509f6 0x62c71c82291812 0xdfc1d180131a82)) (q (w 0x3ba036c4b30f76 0x1b2070c80d0ace 0x3be0dc8e390102 0x1c4c3a480e10dd1) (w 0x71445a886c81c3 0xe7c67f812501a6 0x238446682030592 0x5dc24c871d08ea))) (q (q (w 0x13ec2d388910f4e 0x1a24634862d0772 0x350411480e105e6 0xbd400586d30026) (w 0x3bc1bf8ae91c92 0x4c2036c06d0746 0xa1c03640e182aa 0x3be1f487e280db)) (q (w 0x5a08ec3a30fd5 0x5e71c84b300fe 0x23ac05783cd0445 0x23f405d81e11412) (w 0x36c484889b1162 0x1dbc16781bd12b6 0x105c06c89ff1936 0x27a4635869f198e))))) (q (q (q (q (w 0x254c654884912f6 0x26a44d389ab135a 0x302408180c7002e 0x35040c58e430452) (w 0x38e403f80790026 0x18dc179869100da 0x2d646b440178372 0x38e206dc5270a42)) (q (w 0x107a0a9c18b02c6 0x2fb41cf8e1b0542 0x25ec2d485ab1632 0x254c42a8ca911be) (w 0x26a44d389ab1122 0x102c67182f70772 0x8546b441558d12 0x149c7e9801700da))) (q (q (w 0x55431681578a42 0x18fc32080db1c92 0x5c10a8e390c76 0x62c0368e430452) (w 0xbcc0a980131a82 0x1eec04741558c6e 0x36c0ab862d0816 0x5c36982151c72)) (q (w 0x554259806d0452 0x51c24689e0811f 0x386c02681c10276 0x2fb45f985bd0bfa) (w 0x32a401888e712f6 0x7404989531262 0x33a44d489a71356 0x55404785a70fd2)))) (q (q (q (w 0x302400b86d31c72 0x35040c5806d1c86 0x18dc17981530026 0x156445f8138802f) (w 0x49c138403180ca 0x2a0a026c8e70b72 0x420419380bd0a42 0x81a047c3e906fa)) (q (w 0xecc09980eb0032 0x3641f4808f048a 0x3804448884909b6 0x47478d89a9134e) (w 0x38e4114801306fe 0xbcc00484b30f76 0xc0dc84710c6e 0x47200cc06d1c72))) (q (q (w 0x1eec71c837f0136 0x11c425980191c92 0x6671c86370012 0x4e4100832b1175) (w 0xd640cf8c650662 0x1e941148c0901d2 0x140c5c4409b86fe 0x23c316824b049e)) (q (w 0x65c09c408f8612 0xcac43488bb01a6 0x99c76983310402 0x3cc0478e490016) (w 0x212441e80d90136 0x269c4d7895311a6 0x4740958f1b1352 0x5c3b383a306fe))))))) (q (q (q (q (q (q (w 0x1b472182291812 0x35042d587a51c72 0x6425987bb0026 0xc31b800905e6) (w 0x6671c81b900da 0x21ec13882db024d 0x15c4473894b0b72 0x26a44d389ad1262)) (q (w 0xe8c1bf87ed0722 0x38e431d82291812 0x390c6a087b90b4e 0x12e2047c01300da) (w 0x129c22781c3048e 0x4fc06c82db0cd2 0x21244a58d9f0b6e 0x26b411580931262))) (q (q (w 0x25cc00e89a9134e 0xbcc0048d471732 0x169c31d81b91812 0xc1148767011e) (w 0x6471c8471002e 0x1b472180131a82 0x169c5d3804c8007 0x764a582da8033)) (q (w 0x2d404b815b031d 0x964221832d08e6 0x1bc0d4825d0506 0x2d6429385310a4a) (w 0x33d40a186e906c2 0x1c4c036874901fe 0x32ea026c0170006 0x1be1d985270a42)))) (q (q (q (w 0x23e389801107d2 0xc631f86410061 0x25e0ce83bd08b5 0x234c44883ff041d) (w 0xadc2508f268137 0x7144a88ba70d46 0x4a47a583a711a2 0x12bc55a85ab07fe)) (q (w 0x217c43c88b1012a 0x2f634481b30432 0x25c05e874519c5 0x238447b89491352) (w 0x149c02e826d0136 0x1b4c31f86410a42 0x1b472182291812 0xdfc1d180131a82))) (q (q (w 0xbcc34484db0612 0xc047862d009a 0x94a04bce39002e 0x22cc382816f073a) (w 0x7e4100826910f6 0x20f41078dcf0662 0x16ac46988df1296 0x269c4d689af0b52)) (q (w 0x25c3f683911352 0x390c1148c090da6 0xe8c0098d4100da 0xbcc34484db06fe) (w 0xc047862d009a 0x27ea026ce39002e 0x37c2908b590a4e 0x1ba026c04d069e))))) (q (q (q (q (w 0x1be38980111fa6 0xa94137829f0701 0x26a41cf845919c6 0xee404d88e111ee) (w 0x1a24037862d06e6 0x190429087b705e6 0x5c3b384b30c7e 0x390c1148c090006)) (q (w 0x4c6a08e3900da 0x392417a800b0746 0x5a047c37f009a 0x1be290800300de) (w 0x39946968e771655 0x20f401f8cc51c3a 0x26bc122885511be 0x1fb401a89a9134e))) (q (q (w 0x23c037862d0772 0x134724800b05ea 0x1c4c36983a306fe 0x38e411480170006) (w 0xd614380131a82 0x16e400c808b0ed5 0x24c44d385a70456 0xca201fc9a911a6)) (q (w 0x16e401f809f069e 0x2f3c3c7844902ca 0x252c2ff85170232 0x269c4d6893111ce) (w 0x169c78b83e91352 0xe8c1bf862d0c76 0x8a47218e391a82 0xd403680130612)))) (q (q (q (w 0x99475685fc807f 0x269c383804d91ce 0x392478b863b0b4e 0x390c71c8d4106fe) (w 0x1344d3406f8452 0x18ec5de85a70722 0x390c71c8d4106fe 0x4c037803f0452)) (q (w 0x5c001871300da 0x1d4c074403f806a 0x25142dc8517013e 0xfc1f4853d125a) (w 0x1b47218e390c76 0xd40098d410b4e 0x2c4433891e809b 0x129c04485570a3a))) (q (q (w 0x367c13885fd0a2e 0x239c4a585b90b6e 0x269c4d6822b1262 0x18b45de83451352) (w 0xc2400186d3009a 0x1b4721863b0452 0x4c6a085a71c72 0x38c00c404d806a)) (q (w 0x169c2db84a7107e 0x77c5c54019974e 0x37bc1da85590d12 0x172c15589c90cd6) (w 0x2e9c5d18b69128e 0x18ec64c892d1266 0x395c00c406f8b4e 0x114422b4019974e)))))) (q (q (q (q (q (w 0x14c076892d0a7a 0x19a42638453040a 0x23d44a389c90cd6 0x172c15587ed0032) (w 0x14e1ca85a70c76 0x269c4d6801d0031 0x6631d839500a6 0x1ee44d3829311f5)) (q (w 0x643168bbd05ee 0x3024369876700de 0x169c71c8e491c86 0xfc02682291a82) (w 0x1b400b8003006a 0x189c0e440038026 0xd240ac82248027 0x5e1f480ef17c6))) (q (q (w 0x2212001cd0b0005 0x1b7a00cc20104aa 0x54077401d96e2 0x189c0018d591022) (w 0xd66ac8002802b 0x181a01fc1930005 0x482026c0030c52 0x148438c805d04be)) (q (w 0x30c2029c0030a4e 0xc1f98c0d00aa 0x1b63db807480ab 0x2d346b380eb07f5) (w 0x11a4064406f8006 0x17412f8d670766 0xf8c06d85270a42 0x350c03740898006)))) (q (q (q (w 0x2e02037c00307c6 0x34bc3978405023e 0x25e2d3853c811f 0x26e00184231be9) (w 0x16c376852d099d 0x16e74180b503d6 0x18b2036c06d0005 0x386c053808504be)) (q (w 0x33044bd8ca503a2 0x26ac2d68ca911be 0x1fa467489a9134e 0x1f74691863b04da) (w 0x1cc434485d10a46 0xbd43db82f300ea 0x9ec3dd800b06fe 0x39240c58c090006))) (q (q (w 0x1d63698e391c86 0x1182017c63b005d 0x25ec58c8e2705c6 0x8044a988551122) (w 0x384463289a91356 0xbc029862d082a 0xbd47218c090d12 0x62c71c82f30e62)) (q (w 0x3924005837f0f6e 0x1d63dd80751a82 0x1edc17987310361 0x39240c5806d0ba2) (w 0x2fb2036c37f1c02 0xbcc0fe868911ca 0xbd40368d410f6e 0x38e40c5800b06fe))))) (q (q (q (q (w 0x392403a8e0103ba 0x424098406d8f76 0xa0203ace430316 0x132c41b89090402) (w 0x1ec31d85af0b5a 0xbcc0638e431812 0x139429180790372 0x1edc179829d00ea)) (q (w 0x1e4724818b06fe 0x11c471c81b900fe 0x1d63dd85b300da 0xbcc01781870539) (w 0x39241bf82f50f6e 0x40c098847100f2 0x6e472180751a82 0x62c71c806d00fe))) (q (q (w 0x188403ac7b30f76 0x158404c8f7680f7 0x9cc09f89ff019e 0x26dc38e8969094e) (w 0x13ec2d3801d1122 0x329401f80e91856 0x23444ae868517da 0x2c1bf82f5018a)) (q (w 0x1e4724818b1812 0x38e40dc847100fe 0x350417980750f66 0x35643db87bb00f6) (w 0x350201fc0750006 0x9340b4407581c2 0x3954321864512b6 0x136c06b89b7003a)))) (q (q (q (w 0x18b403a84e50f76 0x62c6a080150b4e 0x13ec03f81b900f2 0x11c41798d0b1c72) (w 0x18dc00188110026 0x78a03ac621007e 0x39402f82e703d2 0xc1f9837706fe)) (q (w 0x13bc2d3805e80f7 0x3bdc378807b17ae 0x1cc41bb813101ce 0xc1f98d0b1c72) (w 0x1ee17986890316 0x18ec017888d0fd1 0x85c0b3402f8e62 0x2fcc65285a9000e))) (q (q (w 0x224473b897b1296 0x269c4d589ad1952 0x136c5a580f51352 0x1cc46a08c0906fe) (w 0x38e431682f30d12 0xbc02980998f76 0x1edc179807b09ca 0x62c10e844d1a82)) (q (w 0x1d47218e3906ee 0xc01f83f31a16 0x262017c03f009a 0x4c400680550f6e) (w 0x8742268d411dee 0x1d472183770316 0x342c71c807f00f2 0xbc2388003007e)))))))) (q (q (q (q (q (q (q (w 0x17a017c03f009a 0x74a01fc11b0e3e 0xbd404e404d85ea 0x3504238837f01d2) (w 0x10b424040539c92 0xac0dc4055834e 0x1edc01780350006 0xb4001402b8342)) (q (w 0x20ec6774035805e 0x3a44f480ad12ae 0x35041e880790372 0x1d601a8e490262) (w 0x1b1c4078b370ae5 0x14a03dc00305da 0xbc03a807b0f76 0xcc15f867280a7))) (q (q (w 0x2cdc5da86bb0dc6 0xc17686c7101e 0x1c7c029805e8067 0xac03a807b0066) (w 0xae01787b30f6e 0x255c41d8c990235 0x203c09883d113d2 0x3504001802f0486)) (q (w 0x14e3dd80588067 0x14c03c80330371 0xc017880f0486 0xc62280350056) (w 0x94001402b805e 0x96259802f0056 0xfa015cc450005 0x72a017c003101e)))) (q (q (q (w 0x39240128e011252 0xa1c0dc837f1a82 0x1b425940339c72 0xc0198035805a) (w 0x1edc05140339a16 0x253c5c78b790966 0x1fc67081e5190e 0x6e4238802b0316)) (q (w 0x38e40198e4300f2 0x39240128e0103ba 0xae6858003006a 0xc1c4880f002d) (w 0x76c0fa81c6802f 0x146409281230972 0x2f5401c85fd0bfe 0x1d0439f893d0302))) (q (q (w 0x18b406b8891111e 0x5c2d3863b09b6 0xdfc604802b005e 0x390c0128e01050e) (w 0x3e0411840179a82 0x269c16684af1092 0x18ec64a8bcd1bae 0x3804001802b07e6)) (q (w 0x62c6a08e43004a 0x147c0474033802e 0x3ba01acc870d3e 0x2f3c2348445010e) (w 0x17dc193832d01d6 0xc1f9803503a2 0x39dc0ea8430806b 0x26a44d38c871c5e))))) (q (q (q (q (w 0x38240d285850b16 0x136c31684150fee 0x62c03f8033006a 0x30240158e39002e) (w 0x94700828706fe 0x6e403c8d411c86 0x41ea00bcd0b08e2 0x9c403788e7080a)) (q (w 0x2dc618811906f2 0x342c71c863b1a82 0x25c4968b6d0006 0x38e46a08e430b4e) (w 0xc00b83f31a16 0x16c61840338056 0x149c1bc85f703ce 0x36c04487dd00be))) (q (q (w 0xac01280030066 0x1f1c7084033802e 0x12cc3db82f30e62 0x62c700837f0f42) (w 0xb46858e39004a 0x18dc08840358006 0x1cc46ce4039804a 0x136c31680350396)) (q (w 0x62c6858e390066 0xdfc0018017005a 0x5e0128e01050e 0x1152016c003188a) (w 0x321c654821f0c6e 0x62c64a8bcd1352 0x380471c863b005a 0x11c403c8e43004a)))) (q (q (q (w 0x5c68585230372 0x3f41438038805b 0x342c001802d188a 0x38e407c802b002e) (w 0x166a00bc0171a16 0x69c23e402b86e2 0xdfa016c3d908e6 0x9470087b50796)) (q (w 0xcc0408e388067 0x350472480170b4e 0x11c401781b900f2 0xbe00180171ab2) (w 0x1c441bf809b0c59 0x3804670894f0796 0x169c27d4033804a 0x1fc5c082450066))) (q (q (w 0x253c5bc8079002e 0x9470081b919c2 0x392423881510316 0x5c6ac802f1a82) (w 0xbe00b86210006 0xa2a019c01715d2 0x6bc4a780e916f2 0x744158869f190e)) (q (w 0x1e4604854106ce 0x1fc01284710372 0xc40880131c72 0xcc68580150c5a) (w 0xbc27d8d410b4e 0x2942dc4025802e 0x93c126807d0972 0x190c4968969094e)))))) (q (q (q (q (q (w 0x22444db801d0c8a 0x9426d80d71942 0x546a0862d0b4e 0x6e423880791812) (w 0x342c71c807f09f6 0x5c408802f0026 0x5c31080330006 0x222421c82288007)) (q (w 0x2e2a009c00306fe 0x1aa482940159c16 0x15401487330422 0x5e40c82ed06de) (w 0x460998d6b0021 0x266c191869b0fb5 0x9649b8931119a 0x402014cbf50979))) (q (q (w 0xbe2598e4905ea 0xce1ea81df0581 0x942dc40358e1e 0x774021402587ae) (w 0x3a40568cb901f6 0x5b46fc837f0056 0x37ac05d88430432 0x253c46186571e62)) (q (w 0x21bc468895d134e 0x222460488fb1942 0xae00184e50d12 0x257407d81f70085) (w 0x2424134850b10de 0x2b405d80dd1086 0x1a1c074819120d6 0x16ac2d4850719ae)))) (q (q (q (w 0x2224604802b0b4e 0x175c2cf84e50d12 0x1da2015c0031032 0xcba01cc3d7015e) (w 0x388418d403f8d12 0x16a406e826903ae 0x8a41c6803f0b56 0x392401c8c090056)) (q (w 0xc444868920d6 0xc7248889006a 0x16fc5d78dea8057 0x16ac1718023012a) (w 0x12cc017802a806b 0xa2015ce3905e6 0x1446b080af004a 0x3502012c2f90f4a))) (q (q (w 0x2a014c6370056 0x342c014800b850e 0x35041898d108053 0x5a015c7a50d12) (w 0x386411484230842 0x1bc403c893103a2 0x315c2dd8bb31c02 0x18b4444802b1762)) (q (w 0x1e9417a837f05ee 0x5e00186891a82 0x1e94185830d1765 0x5e3448d41002e) (w 0x3ccc19a817501a5 0x21a4285820111a2 0x1c3c38680bb003e 0x313400fc0ad015e))))) (q (q (q (q (w 0x16a42d587bb06fe 0x30244448a150966 0xf5c5d4402b8006 0xbc0ef8034805f) (w 0x2854015801503ae 0xbcc34488891812 0xf4400b800b0006 0x350472480290262)) (q (w 0xdb200ac63705e6 0x1a47be8f630b56 0x222403c81b908e2 0x8c41c40178006) (w 0x1e9417c82fb004a 0x8640ca8040804b 0xaa44e48d2509b2 0x269c42288bb124a))) (q (q (w 0x2ec453894712ba 0x9401c841901ba 0x1a2459f81dd20d6 0x22bc2e488c8804b) (w 0x1b4c0eb8eb70402 0x3d400b8035012a 0x38e43448c0920d6 0x1da41ea83c50072)) (q (w 0x5e001888905ea 0xa634480ad009a 0x7447e28b910479 0xe5c135820b00e6) (w 0x1143418383001e 0xa1c1bf802901d2 0x9470086c705da 0x392460487671c72)))) (q (q (q (w 0x139422688891c86 0x342c001863705e6 0x5a007cd41002a 0x28542d585a9003e) (w 0x12cc3dd837f05ea 0x302431b82f3189a 0x3c09888891c92 0x3e68580031a82)) (q (w 0x18dc00482870239 0x26545d1806b1c72 0x544448e4918a2 0x3c68580030452) (w 0x75c25c400b8016 0x2c443818a801f 0x33ca00ac0031112 0x5e10c82130aba))) (q (q (w 0x7e42c87cd0175 0x961ea81df1381 0x2ec0c285ab1b3d 0x266c4a98931004a) (w 0x3c3c01c8017003e 0x1ee41bf82f51bf2 0x22243818e491812 0x25dc4d380031c72)) (q (w 0x2c0c5801511a2 0x201c00b40159a82 0x1ec400a40178a92 0x342c16e4015820a) (w 0x2e001800b002a 0xc7200ac2e508e5 0x82200fc8191eba 0xa67f080258b3e))))))) (q (q (q (q (q (q (w 0x9426082410e65 0x3eec30f871705d6 0xa640c8028804b 0x1e543cb85990029) (w 0x5605c88190e66 0x2064165861f1fa9 0xbe2d680848057 0xd4c01ac4f1096d)) (q (w 0x441d7878f07b2 0x4429586f68073 0x22dc0eb8018807f 0x1a2406e80f1070a) (w 0x2a43b4401985ea 0xeaa020c3c505ee 0x254c0c240438e1e 0xb044cd80a103be))) (q (q (w 0x10402187d50882 0x392431683c51812 0xf7a020c0031112 0x1da460088dd028e) (w 0x1c3c0218d61132a 0x25ba026c3c505ee 0x224446e8137028e 0xb044cd8995038a)) (q (w 0x10402687d50882 0x19410c8863116e 0x195c7988d5b039e 0x23a41e2895d134e) (w 0x2224604862d05ee 0x10600186891c92 0x441ec84e90069 0x26f47784035807e)))) (q (q (q (w 0x254425d8311061e 0xe1201fc8e7118a 0x1adc47d84b10bd2 0x240c3448951007e) (w 0x113c0b58218807f 0x269c32b8f310fda 0x1a2401f894712ba 0x43443e80dd0c76)) (q (w 0xfc0278100807f 0x30246b087d70086 0xe543698e390ece 0x2224386870f1c86) (w 0x3574080403f8006 0x13c1028f48809b 0x1fb4026c04d0b8e 0x2e8c4a586571e62))) (q (q (w 0x266c4ca899f1952 0x1134444870d007e 0xe5436986890ece 0xc7218e390c76) (w 0x16bc0b884b8807f 0x14dc25286cf0c02 0x22243e989951182 0x1a740eb804d0006)) (q (w 0x1d143f689530d3e 0x251c4d3899b0e86 0xfc41a87d30e4a 0x1041ca80350c76) (w 0x392444485b30da6 0x1a243b3844d1c86 0x6ea01ac0031c72 0x282c7988d5b03ae))))) (q (q (q (q (w 0x25744d382c10cae 0x23a41e280771a0a 0x1fa201fc68905ee 0x2dfc06c8f3106aa) (w 0x25ac5d187610d3e 0x26744ca89531952 0x163c01f8c531336 0xd403c81b90012)) (q (w 0x392444486a70d12 0xd60018e391c86 0x532026c0031111 0xc16e404f8006) (w 0x14e001846280a3 0x1aa02ac00305a1 0xc2a240598006 0xe001805680b7))) (q (q (w 0xd600580350279 0xd601a87b700a1 0x10437c873b007d 0xfe724804d0c5a) (w 0x2ea01ac0350965 0x10642c8f011ac2 0x26842bf883d1051 0x1cac04a8041028a)) (q (w 0x1fa426385590432 0x1bc47918f450196 0xc2020c70d0e1e 0x10140838f310026) (w 0x26845118ca9107a 0x13c4628805d1336 0x14ac00884b70a52 0x1c3402086390c76)))) (q (q (q (w 0x38e40268c090e1e 0x3932018c7670452 0x6cc45c82d5037e 0x77c654883d1e62) (w 0x2d1c160899b1342 0x3d14791803113a6 0x1d9c1148e39009a 0xe341148e4916a6)) (q (w 0x15846a24031809a 0x75c6548ba31e62 0x2df45bd899b132a 0x1545a382c10b1e) (w 0xc403c81b90012 0x16cc179803f072a 0x8a471c8e490016 0x13c3db804d071a))) (q (q (w 0xc62598e43006a 0x342c018863700a1 0x30ac32b81b28063 0x23645b78035934e) (w 0xfe3d3888f11f6 0x75c44888dd005d 0xbdc5c8899b132a 0x134604862d0536)) (q (w 0x257401a402f9c92 0x1a2401f801911a2 0x6604a80f505ea 0x3eec05c82eb03dd) (w 0xedc00c80e90056 0x1346048d610fae 0x941ca82f30da6 0x663dd837f1032)))))) (q (q (q (q (q (w 0x2540eb8ea10001 0x16b46fc81b30972 0x22445d186570b5e 0x265442a88d31952) (w 0xbd407a80191336 0x1a2401787bb06fe 0x392460485b305e6 0x1c3438786f10da6)) (q (w 0x134381818b09ea 0x63db800b0062 0x1a7c6fc8657001d 0x254c4698ca91746) (w 0x266c4ca85af0b5a 0xbd407a87d31ec6 0xbcc3dd868906fe 0x392427a87b7009a))) (q (q (w 0x38e4000800b0062 0x28241c2801c8003 0xdfc17a8415194a 0xd740e788b10f76) (w 0x320c7988d450c8a 0x2474d8a0b0cae 0x257403c82f309ea 0x1340dc8b39134e)) (q (w 0x11c43db8e491812 0xc402680790066 0x38e4000800b1c92 0x1d340d540018966) (w 0x358421d400f80e2 0x393447a8bc30faa 0xe1412b88bd05aa 0x2340ef84f50b5a)))) (q (q (q (w 0xdc030838b0402 0x4c17a80f5058e 0x134604837f0746 0x2c3dd82291c72) (w 0x41c687670062 0x2e179804d1c92 0x12ca009c22f08ed 0x612005c6370016)) (q (w 0x125404590030296 0x5c3dc837f0746 0x234c4bd8ba3107a 0x26544d0895310aa) (w 0x2d24019899b133a 0x2c0c580510e06 0x1340008229071a 0x66858e391c92))) (q (q (w 0x1a1a005c52900b9 0x20642cf86530bae 0x13f418e4017834e 0x6640c8cd7035e) (w 0x206430f86b90481 0x2cc000401d834e 0x97c11340018966 0xbe18480008057)) (q (w 0x440c837900c5 0x3a1c13e85908063 0x53c736403383aa 0x45201ac02f0fae) (w 0x40d783790bb6 0xcdc0688026806f 0x181a013c2fd1b1a 0xe1a01fc0010a56))))) (q (q (q (q (w 0x10ca020c0010282 0x63422583ef0b3a 0x421083870082 0x430f86068083) (w 0xd1c15f88f2809f 0x41f7838f1846 0xfbc17584be80ab 0x15e00084f7044e)) (q (w 0x202fc4350001 0xf7401c40618bb2 0xac1d940398002 0xde4000402b8022) (w 0x1a61be800080cb 0x2035c3770001 0xf94000406d87ba 0x1c601780b080df))) (q (q (w 0x782039c3290001 0xbc1b24075805e 0x1ee193800080ef 0x203ecb4d0001) (w 0x30c000407f8182 0x2161b380008103 0x2043cbbb0001 0xbc183408990ba)) (q (w 0x23678480008117 0x2047c3f10001 0x4034000409987ce 0x27685180008137) (w 0x204fcf710001 0xfb400040a19846 0x2960cd80008147 0x2053c9e30001)))) (q (q (q (w 0x193c00040a99512 0x860178020815b 0x2017c03b0001 0x34000403b85de) (w 0x2be05a8000801b 0x2058d0430001 0x24400040b39be2 0x2d61cc80008123)) (q (w 0x205bc3fb0001 0x6c00040bd8782 0x603180008037 0x222031ca39015d) (w 0x98c05940af9a7a 0x35ac00740c1884a 0x21c176802d035a 0x2f7c74180b0801f))) (q (q (w 0x2064012408780da 0x567f0801d002a 0x2641d9825f0015 0x4a005c52b0022) (w 0x3ce41ec80b70102 0x1ca008c22f0036 0x2046b5401381d6 0x6e1178011016e)) (q (w 0x304036806b001d 0x1bc015400f9032 0x243fc401d844e 0x356c19c402580f2) (w 0x26a44c38f011456 0x234c3a189511786 0xd6c0da8c6511a2 0x302407a81fd082a))))))))) (q (q (q (q (q (q (q (w 0x29c259402b809a 0xfc700802b01d2 0x18b47218e3905e6 0xfe14384db06fe) (w 0x30245158e910129 0x34245f74073809a 0x266c654889107fe 0x6cc0bf890d00e6)) (q (w 0x10546ad8f450fda 0x3024344906b01ea 0x3a640d940a7809a 0x252c039854305c6) (w 0x26b465488911786 0x41ac05389a9134e 0x134604868901ea 0x13478080728163))) (q (q (w 0x3405880e880e7 0x367218d4109ca 0x252c2df854300e1 0x35744d489ad1262) (w 0x2ec06e821910c6 0x3d438785ab0792 0x123c0878a150762 0x1a2409883d1189a)) (q (w 0x1346048d41082a 0x1cc3a1867880e3 0x2f0c65b86b10b52 0x26a44d38ca91122) (w 0x3470081fd014e 0xfc6a0807109ca 0x18b4143837f09b6 0x390c17986891c72)))) (q (q (q (w 0x40040578086801b 0xfe04f806d0846 0x10144b587f50759 0x240418e9b133a) (w 0x13417981b900f2 0x1c401c84b280e3 0xe4041407180da 0x1c44d38bc30966)) (q (w 0x360268e39001a 0x1ac000403989ea 0x152000c00d1032 0x89a038c4d309ee) (w 0x2e3c50581f3014a 0xf440248761129e 0xbcc02080710093 0x1ac1438039001a))) (q (q (w 0x13471c80010372 0x3a1411340018966 0x337a020c8190b3e 0x1cac020813107a2) (w 0x6d446a8b6f196e 0x2064344803101d2 0x166c0984031882a 0xd6c4a880e90e6a)) (q (w 0x378c5b9895d069e 0xc40dc80790012 0xbcc0fe84151a82 0x136c0008e010966) (w 0x38e4316828706fe 0x4a000c039001a 0x1b4042900100ae 0x1d2c01d82268027))))) (q (q (q (q (w 0x134179804900d6 0x6e403688190596 0x23bc3f84031803a 0x1c059891f080a) (w 0x1b7c0ea84a7048a 0x26ac78187610dba 0x2dbc4a888491cee 0xc47008de312ba)) (q (w 0x1e4004801306fe 0x3504000801d0372 0x1a2471c800d0072 0x60268c0905e6) (w 0x38e40dc800919a1 0x3dc0db4007809a 0x8046c6833d00ee 0x10c04a88db04ae))) (q (q (w 0x20d47808a2b1d22 0x26a44d388d31786 0x10544f285af0b5a 0xa1c1bf84db095a) (w 0x18ec22682f3043a 0x18b40008e431c72 0x16a006c04d1812 0x12cc04d808f0a9e)) (q (w 0xdfc26d802b01d2 0xbcc0068e01050e 0x18b471c80011c86 0x169c14384ac801b) (w 0x38e431d800d1a82 0x222006c0011c86 0x1ccc213807d02f6 0x4e03680910036)))) (q (q (q (w 0x2044d3864d016d 0x1bc46b58717106a 0x1fa200dc04d0c76 0x6c008402b8f8e) (w 0x4c700802b0e56 0x18ec344803f06fe 0x1c3c01a40119c86 0x24b44ca87d31e02)) (q (w 0x1b40088d41012e 0x18ec003800d072a 0x113471c82f31c86 0x360268c090002) (w 0x2e401e82c30f2d 0x1cac6b580290262 0x2dbc6f18cb70372 0x7f40da88d51156))) (q (q (w 0x188c20a804f1c02 0x38e43dd837f09b6 0x18b440c82f30d12 0x12cc00680b501d2) (w 0x350450a81308023 0x1d2c2a980548027 0x1eec26d801309a6 0xbcc2598d410b4e)) (q (w 0x6e0008011001a 0xda014c9130065 0x3a4066859b0096 0x23441a7835b1f1a) (w 0x10540fe88fb0eea 0x38e43dd837f09b6 0x18b400682f30d12 0x40088d410b4e)))))) (q (q (q (q (q (w 0x46259801b1c02 0x1d2c03384e10119 0x169c05f84b300d6 0x6b41ec804f1a82) (w 0x28416580bd00f2 0x1b440c82f3001e 0x119c2cc8d7c801f 0x3eec33b899107b2)) (q (w 0x1b7c0e8824500f6 0x25744a888491e06 0x1e4004837f1bc6 0x543dd85cf0372) (w 0x380403688190d12 0x38e4259804d05e6 0x40068011001e 0x1742a7842e802b))) (q (q (w 0x1a1c00184d5035a 0x2064060801f08e6 0x175c00b859f00da 0x22cc0a484728007) (w 0x129c282822d09aa 0x261c3b086df093a 0x257417f89511092 0x1eec1bf8de3177e)) (q (w 0xc0dc80790012 0x5c00c85d7008e 0x1b41ca86890b3e 0x35042d382f31c02) (w 0xb2001c04d1812 0x2064032857d0b32 0x5e036801f0182 0x1c3418080291265)))) (q (q (q (w 0x2fc0098d110492 0x1eec1bf801701d2 0x380433286890ece 0x4c46a085a705e6) (w 0x4e0268c0907a2 0xc0098079017d 0x34008800f1c72 0x546a085a705e6)) (q (w 0x12ca000c4b30002 0xd64503400380be 0x13407482290c5a 0x38e47218003050e) (w 0x1e40048f7e8007 0xa9a006c04d1c72 0x3804007c7bb01aa 0xc31684b3009a))) (q (q (w 0x8a4316800d00b2 0x4627a80038002 0xba43cc872b00a5 0x4e2cf86c71f76) (w 0x16bc2d688d3004d 0x27b425689611352 0x8a4316840b0d12 0x3024179837f1c72)) (q (w 0x10c0cc87d0802b 0x45c32286430432 0x4c09880f5002a 0x1eec1bf84db06b2) (w 0xbcc34486231ad6 0x3a471c840b077e 0x18b4006800300c2 0x13400880010452))))) (q (q (q (q (w 0x18b2006c4b31812 0x4602682291ece 0x13fc46e81731a59 0x14c5e58743132a) (w 0x136c2a580f50022 0x1a2471c87bb06fe 0x8a431683bf05e6 0x350400186650002)) (q (w 0xe259804d001a 0x4114800f0c59 0x12cc02680031c02 0x17c02c80248007) (w 0x8a471c87bb0746 0x3c6a006c04d0002 0x1eec005837f0012 0x402007ce0105e6))) (q (q (w 0x3c02c80091e36 0x38e4179800d1c02 0x3600180010452 0x26402d823f0139) (w 0x1fc04d805f0a9e 0x3431d800700b2 0x41148e391c86 0x308474d40078006)) (q (w 0xbcc00e81b900f2 0x8c350400d809a 0x39dc17f8f110042 0x1c344a988911786) (w 0x3e2c4d489a70e1e 0xdfc10e86891836 0x1346a085a70f76 0x311c0318112801f)))) (q (q (q (w 0x143401784d11ad6 0x1b1c26b80450152 0x1a403085db0b3e 0xbfc03a8b8a8023) (w 0xf4c4cd854b12a6 0x13438780431e22 0x86444e8c4b1812 0x4c41e880f5039e)) (q (w 0x4e0268d410d12 0xd2c0dc89a71d35 0x191432180130022 0xdfc1d1800d001e) (w 0x87403087bb1a82 0x411482f31c72 0x302400380f30006 0x42c004400f809a))) (q (q (w 0x2b404e8f1b1d06 0x3eec30f837f00de 0x38e4179807f0f76 0x32008ce010452) (w 0x471c87bb0746 0x269a009c0070006 0x560268c1b06f6 0x3c4400bc5711335)) (q (w 0x19140e782190176 0x169c344906b002a 0x243a1804d1812 0x1eec1bf8f1b0e56) (w 0xdd40088d410026 0x1c0078e011afe 0x411482f31c72 0x38e2003c04d0006))))))) (q (q (q (q (w 0x162007c04d004a 0x1eec1d1800f0016 0x2e00082290006 0x2c31d87bb0259) (w 0x3a4721819f1c72 0x2e0008229000e 0x25744d3812f1a89 0x1e42098411106a)) (q (w 0x38e400e800d0372 0x411482f30d12 0x13400586650006 0x3c440118248801b) (w 0x22445e18e7705fe 0x26a44d3870f1262 0x1342d38c1b1f16 0x4618f804c801f))) (q (q (w 0x86402180170fa5 0x302400885a7039e 0x191432180f5009a 0xdfc1ac83a3001e) (w 0x1a2471c8d410f76 0x3eea007c0e90452 0x1eec1d180250146 0x41798e39001e)) (q (w 0x3400580070006 0x228c004400f809a 0x1eec1bf8f1b0e56 0x3c700800b0006) (w 0x38e4000822905e6 0x239c09d86ac8013 0x1d0c4d489a71952 0x7dc045400b8736)))) (q (q (q (w 0x2ac42d8cef0126 0x32a444883d30332 0x268405d890b1262 0x13ac10c81cf1336) (w 0x1346bf86890826 0x1409a40139812 0x9c425d80930116 0x269c4488bc311ce)) (q (w 0x245c16286451352 0x25406e821910ee 0x35fc00980110176 0x2c835836306ea) (w 0x302402686890b4e 0xb14068833a800b 0x4405d80950432 0x2c002840f03fa))) (q (w 0x246a085a720d6 0x38046bf837506c6 0x1c074800d001e 0x8a417986891c72) (w 0x302400183950002 0x12cc3d984b3009a 0x18dc68580510c6e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h43 h44 h50 h52 h58 h59 h61 h64 h110 h114 h123 h125 h188
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466517 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3292,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,Z3967,Z913,Z913⟩,Z1532,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3454,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4054,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1638,(R u110 Z2474 110)⟩,⟨⟨Z560,Z3633,Z560,Z560⟩,⟨(R u57 Z1232 57),(R Z4130 u43 43),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1843,Z2762⟩,⟨⟨(R u71 Z721 71),Z3833,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1417,Z2016,Z2893⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3315,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z973 u52 52),Z3988,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1558,(R u110 Z2367 110)⟩,⟨⟨Z424,Z3501,Z424,Z424⟩,⟨(R u7 Z1122 7),Z4072,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u50 Z1696 50),(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z590,Z3675,Z590,Z590⟩,⟨(R Z1294 u58 58),Z4156,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1881,(R Z2800 u114 114)⟩,⟨⟨Z760,Z3879,Z760,Z760⟩,(R Z1451 u61 61),Z2059,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z163,Z3351,Z163,Z163⟩,⟨Z1002,Z4016,Z1002,Z1002⟩,Z1581,Z2392⟩,⟨⟨Z463,Z3557,Z463,Z463⟩,⟨Z1158,Z4091,Z1158,Z1158⟩,(R Z1745 u114 114),Z2683⟩,⟨⟨(R Z630 u69 69),Z3756,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u123 Z1355 123),(R u70 Z1935 70),Z2821⟩,⟨⟨(R u1 Z806 1),Z3912,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,(R u110 Z2154 110),(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3413,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1041,Z4036,Z1041,Z1041⟩,(R Z1613 u64 64),Z2433⟩,⟨⟨Z510,Z3593,Z510,Z510⟩,⟨Z1194,(R Z4110 u60 60),Z1194,Z1194⟩,Z1797,(R Z2726 u61 61)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3789,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1389,(R u7 Z1973 7),Z2854⟩,⟨⟨Z866,Z3939,Z866,Z866⟩,Z1510,Z2259,(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3302,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z3971,Z924,Z924⟩,Z1537,(R u110 Z2311 110)⟩,⟨⟨(R u1 Z373 1),Z3470,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4059,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1647 1),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z569,Z3644,Z569,Z569⟩,⟨Z1269,Z4136,Z1269,Z1269⟩,Z1849,Z2767⟩,⟨⟨(R u71 Z729 71),Z3840,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1421,Z2023,Z2899⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3320,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z977 u52 52),(R Z3996 u43 43),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1564,(R u110 Z2372 110)⟩,⟨⟨Z433,Z3510,Z433,Z433⟩,⟨(R u7 Z1129 7),Z4076,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1704,Z2607⟩,⟨⟨(R Z602 u5 5),Z3696,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4160,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1892,(R Z2805 u114 114)⟩,⟨⟨Z777,Z3883,Z777,Z777⟩,Z1457,(R u57 Z2072 57),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨Z189,Z3373,Z189,Z189⟩,⟨Z1009,Z4020,Z1009,Z1009⟩,Z1585,Z2409⟩,⟨⟨Z472,Z3568,Z472,Z472⟩,⟨Z1172,Z4096,Z1172,Z1172⟩,Z1758,Z2693⟩,⟨⟨(R u6 Z641 6),Z3760,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u123 Z1367 123),(R u70 Z1944 70),Z2833⟩,⟨⟨(R u65 Z821 65),(R Z3920 u43 43),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,(R u123 Z2206 123),(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3424,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),Z4042,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1620,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z521,Z3598,Z521,Z521⟩,⟨Z1202,Z4115,Z1202,Z1202⟩,Z1803,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z691 7),Z3805,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1403,(R u7 Z1978 7),Z2862⟩,⟨⟨Z882,Z3948,Z882,Z882⟩,Z1514,Z2265,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3306,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z3975,Z929,Z929⟩,Z1543,(R u110 Z2358 110)⟩,⟨⟨(R u1 Z383 1),Z3479,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),Z4063,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1659 1),(R u57 Z2499 57)⟩,⟨⟨Z576,Z3654,Z576,Z576⟩,⟨Z1275,Z4142,Z1275,Z1275⟩,Z1858,Z2777⟩,⟨⟨Z739,Z3866,Z739,Z739⟩,Z1425,Z2035,Z2904⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3327,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z985,Z4003,Z985,Z985⟩,Z1570,(R u110 Z2378 110)⟩,⟨⟨Z442,Z3519,Z442,Z442⟩,⟨(R u71 Z1144 71),Z4082,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1715,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z613,Z3710,Z613,Z613⟩,⟨Z1322,Z4164,Z1322,Z1322⟩,(R Z1902 u69 69),Z2811⟩,⟨⟨Z786,Z3897,Z786,Z786⟩,(R Z1478 u125 125),(R Z2086 u43 43),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3380,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z4026,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1593,Z2413⟩,⟨⟨Z480,Z3574,Z480,Z480⟩,⟨Z1181,Z4100,Z1181,Z1181⟩,Z1774,(R Z2697 u114 114)⟩,⟨⟨(R Z656 u46 46),Z3776,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1376,(R u70 Z1950 70),Z2838⟩,⟨⟨Z845,Z3930,Z845,Z845⟩,Z1496,Z2251,Z3158⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3434,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z4046,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1628,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z526,Z3613,Z526,Z526⟩,⟨Z1212,Z4121,Z1212,Z1212⟩,(R (R Z1824 u44 44) u52 52),Z2753⟩,⟨⟨(R u7 Z700 7),Z3823,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1407,(R u71 Z1997 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z897 u114 114),Z3953,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1519,Z2269,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3310,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z949,Z3980,Z949,Z949⟩,Z1550,(R u110 Z2362 110)⟩,⟨⟨(R u65 Z399 65),Z3488,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),(R Z4067 u43 43),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1679 65),(R u50 Z2547 50)⟩,⟨⟨Z580,Z3663,Z580,Z580⟩,⟨Z1286,Z4146,Z1286,Z1286⟩,Z1869,Z2787⟩,⟨⟨Z751,Z3875,Z751,Z751⟩,Z1439,Z2045,Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3335,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z998,(R Z4010 u60 60),Z998,Z998⟩,Z1575,Z2382⟩,⟨⟨Z453,Z3545,Z453,Z453⟩,⟨(R u71 Z1152 71),(R Z4087 u60 60),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1730,Z2678⟩,⟨⟨Z622,Z3733,Z622,Z622⟩,(R Z1346 u59 59),(R u6 Z1915 6),Z2815⟩,⟨⟨Z792,Z3906,Z792,Z792⟩,Z1482,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3386,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z4032,Z1034,Z1034⟩,(R Z1609 u64 64),Z2421⟩,⟨⟨Z503,Z3579,Z503,Z503⟩,⟨Z1189,Z4104,Z1189,Z1189⟩,Z1780,Z2710⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3783,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1381,(R u7 Z1965 7),Z2844⟩,⟨⟨Z856,(R Z3934 u60 60),Z856,Z856⟩,Z1502,Z2255,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3443,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),Z4050,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1634,Z2466⟩,⟨⟨(R Z550 u44 44),Z3619,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1225 57),(R Z4126 u43 43),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1837,(R u50 Z2758 50)⟩,⟨⟨(R u7 Z706 7),Z3828,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1413,(R u71 Z2003 71),Z2889⟩,⟨⟨Z903,(R Z3960 u43 43),Z903,Z903⟩,Z1525,Z2289,(R u123 Z3256 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3294,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z3968,Z916,Z916⟩,Z1533,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3456,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4055,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1639,(R u110 Z2476 110)⟩,⟨⟨Z561,Z3635,Z561,Z561⟩,⟨(R u57 Z1234 57),(R Z4131 u43 43),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1846,(R u50 Z2764 50)⟩,⟨⟨(R u71 Z723 71),Z3835,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1418,Z2017,Z2896⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3317,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z974 u52 52),Z3989,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1561,(R u110 Z2368 110)⟩,⟨⟨Z427,Z3505,Z427,Z427⟩,⟨(R u7 Z1124 7),Z4073,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1698,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z596,Z3689,Z596,Z596⟩,⟨(R Z1295 u58 58),Z4157,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1884,(R Z2801 u114 114)⟩,⟨⟨Z771,Z3880,Z771,Z771⟩,(R Z1452 u61 61),Z2060,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z164,Z3352,Z164,Z164⟩,⟨Z1003,Z4017,Z1003,Z1003⟩,Z1582,Z2396⟩,⟨⟨Z466,Z3563,Z466,Z466⟩,⟨Z1163,(R Z4092 u43 43),Z1163,Z1163⟩,Z1746,Z2690⟩,⟨⟨Z633,Z3757,Z633,Z633⟩,(R u123 Z1357 123),(R u70 Z1938 70),Z2823⟩,⟨⟨(R u1 Z809 1),Z3913,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1487,(R u110 Z2156 110),(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3415,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1045,Z4037,Z1045,Z1045⟩,Z1617,Z2434⟩,⟨⟨Z512,Z3594,Z512,Z512⟩,⟨Z1196,Z4111,Z1196,Z1196⟩,Z1798,Z2730⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3791,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1392,(R u7 Z1974 7),Z2857⟩,⟨⟨Z872,Z3942,Z872,Z872⟩,Z1511,Z2261,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3303,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z3972,Z925,Z925⟩,Z1538,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z376 1),Z3471,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),(R Z4060 u60 60),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1650 1),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z570,Z3645,Z570,Z570⟩,⟨Z1271,(R Z4137 u60 60),Z1271,Z1271⟩,Z1850,Z2768⟩,⟨⟨(R u71 Z730 71),Z3841,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1422,Z2025,Z2901⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3321,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,Z3997,Z978,Z978⟩,Z1565,(R u110 Z2374 110)⟩,⟨⟨Z434,Z3512,Z434,Z434⟩,⟨(R u7 Z1130 7),Z4077,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u50 Z1705 50),Z2610⟩,⟨⟨(R Z606 u5 5),Z3703,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4161,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1895,Z2806⟩,⟨⟨Z778,Z3884,Z778,Z778⟩,Z1468,(R u57 Z2074 57),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨Z190,Z3375,Z190,Z190⟩,⟨Z1013,Z4021,Z1013,Z1013⟩,Z1586,Z2410⟩,⟨⟨Z473,Z3569,Z473,Z473⟩,⟨Z1174,Z4097,Z1174,Z1174⟩,(R Z1768 u43 43),(R Z2694 u114 114)⟩,⟨⟨(R u6 Z644 6),Z3762,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u123 Z1368 123),(R u110 (R u70 Z1946 70) 110),Z2834⟩,⟨⟨(R u65 Z824 65),Z3924,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,(R u123 Z2216 123),Z3096⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3425,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),Z4043,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1623,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z522,Z3602,Z522,Z522⟩,⟨Z1204,Z4117,Z1204,Z1204⟩,Z1812,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3806,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1404,(R u71 Z1988 71),Z2875⟩,⟨⟨(R Z894 u114 114),Z3949,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1516,Z2266,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3307,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,Z3976,Z931,Z931⟩,Z1544,(R u110 Z2359 110)⟩,⟨⟨(R u1 Z385 1),Z3481,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1103 70),Z4064,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1661,(R u57 Z2502 57)⟩,⟨⟨Z577,Z3656,Z577,Z577⟩,⟨Z1277,Z4143,Z1277,Z1277⟩,Z1860,Z2781⟩,⟨⟨Z743,Z3868,Z743,Z743⟩,Z1426,Z2038,Z2905⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3328,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,Z4005,Z989,Z989⟩,Z1571,(R u110 Z2379 110)⟩,⟨⟨Z443,Z3521,Z443,Z443⟩,⟨(R u71 Z1146 71),Z4084,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1720,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z616,Z3712,Z616,Z616⟩,⟨Z1327,(R Z4165 u60 60),Z1327,Z1327⟩,Z1905,Z2812⟩,⟨⟨Z787,Z3901,Z787,Z787⟩,(R (R Z1479 u89 89) u125 125),Z2117,(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3382,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1027 u5 5),Z4027,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1595,Z2415⟩,⟨⟨(R Z496 u43 43),Z3575,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1184,Z4101,Z1184,Z1184⟩,Z1775,Z2700⟩,⟨⟨(R u70 Z661 70),Z3778,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1377,(R u110 (R u70 Z1951 70) 110),Z2839⟩,⟨⟨Z847,Z3931,Z847,Z847⟩,Z1497,Z2252,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3437,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1065 6),Z4047,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1629,(R u110 Z2463 110)⟩,⟨⟨Z527,Z3614,Z527,Z527⟩,⟨Z1213,Z4122,Z1213,Z1213⟩,(R (R Z1825 u44 44) u52 52),(R u50 Z2754 50)⟩,⟨⟨(R u7 Z701 7),Z3824,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1408,(R u71 Z1999 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z898,Z3954,Z898,Z898⟩,Z1520,Z2271,(R u123 Z3244 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3311,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z950,Z3984,Z950,Z950⟩,Z1552,(R u110 Z2363 110)⟩,⟨⟨(R u65 Z405 65),Z3489,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z4068,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1687 u105 105) u113 113),(R u50 Z2560 50)⟩,⟨⟨Z583,Z3665,Z583,Z583⟩,⟨(R Z1291 u58 58),Z4153,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1874 u5 5),Z2788⟩,⟨⟨Z752,Z3876,Z752,Z752⟩,Z1440,Z2049,Z2909⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3337,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z999,Z4011,Z999,Z999⟩,Z1576,Z2385⟩,⟨⟨Z457,Z3546,Z457,Z457⟩,⟨(R u71 Z1153 71),Z4088,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1742 u114 114),Z2679⟩,⟨⟨Z625,Z3735,Z625,Z625⟩,(R Z1347 u59 59),(R u6 Z1921 6),Z2817⟩,⟨⟨(R u1 Z795 1),Z3908,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1483,(R (R Z2141 u44 44) u58 58),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3388,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z4033,Z1035,Z1035⟩,(R Z1610 u64 64),Z2422⟩,⟨⟨Z504,Z3582,Z504,Z504⟩,⟨Z1190,Z4105,Z1190,Z1190⟩,Z1783,Z2713⟩,⟨⟨(R u70 Z670 70),Z3784,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1383,(R u7 Z1967 7),Z2845⟩,⟨⟨(R u50 Z858 50),Z3936,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1505,Z2256,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3445,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z4051,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1635,Z2470⟩,⟨⟨(R Z553 u44 44),Z3620,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1226 57),(R Z4127 u43 43),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1838,(R u50 Z2759 50)⟩,⟨⟨(R u71 Z714 71),Z3829,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1414,(R u71 Z2004 71),Z2890⟩,⟨⟨Z905,Z3961,Z905,Z905⟩,Z1526,Z2294,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3299,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,Z3969,Z919,Z919⟩,Z1534,(R u110 Z2304 110)⟩,⟨⟨Z368,Z3458,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4057,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1640,Z2479⟩,⟨⟨Z565,Z3641,Z565,Z565⟩,⟨(R u57 Z1235 57),Z4134,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1847,(R u50 Z2765 50)⟩,⟨⟨(R u71 Z726 71),Z3837,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1419,Z2019,Z2897⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3318,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z975 u52 52),Z3993,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1562,(R u110 Z2369 110)⟩,⟨⟨Z428,Z3508,Z428,Z428⟩,⟨(R u7 Z1126 7),(R Z4074 u60 60),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u50 Z1699 50),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z599,Z3690,Z599,Z599⟩,⟨Z1309,Z4158,Z1309,Z1309⟩,Z1886,(R Z2802 u114 114)⟩,⟨⟨Z772,Z3881,Z772,Z772⟩,(R Z1453 u61 61),Z2061,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z187,Z3353,Z187,Z187⟩,⟨Z1004,Z4018,Z1004,Z1004⟩,Z1583,Z2398⟩,⟨⟨Z468,Z3564,Z468,Z468⟩,⟨Z1168,Z4093,Z1168,Z1168⟩,Z1749,Z2691⟩,⟨⟨(R u6 Z635 6),Z3758,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1365,(R u110 (R u70 Z1940 70) 110),Z2824⟩,⟨⟨(R u1 Z811 1),Z3914,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,(R u110 Z2161 110),(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3417,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1048,(R Z4038 u43 43),Z1048,Z1048⟩,Z1618,Z2435⟩,⟨⟨Z513,Z3595,Z513,Z513⟩,⟨Z1198,Z4112,Z1198,Z1198⟩,Z1799,Z2742⟩,⟨⟨Z686,Z3801,Z686,Z686⟩,(R Z1401 u60 60),(R u7 Z1976 7),Z2858⟩,⟨⟨Z873,Z3944,Z873,Z873⟩,Z1512,Z2263,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3304,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R Z3973 u60 60),Z926,Z926⟩,Z1539,(R u110 Z2356 110)⟩,⟨⟨(R u1 Z377 1),Z3472,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4061,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1653 1),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z574,Z3651,Z574,Z574⟩,⟨Z1272,Z4138,Z1272,Z1272⟩,Z1851,(R u50 Z2770 50)⟩,⟨⟨(R u71 Z732 71),Z3854,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1423,Z2028,Z2902⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3323,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z979,Z3999,Z979,Z979⟩,Z1566,(R u110 Z2376 110)⟩,⟨⟨Z437,Z3515,Z437,Z437⟩,⟨(R u71 Z1139 71),Z4079,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u50 Z1707 50),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z609,Z3707,Z609,Z609⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4162 u60 60),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1900 u69 69),Z2807⟩,⟨⟨Z781,Z3885,Z781,Z781⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2081 57),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3376,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1019,(R Z4022 u43 43),Z1019,Z1019⟩,Z1587,Z2411⟩,⟨⟨Z474,Z3570,Z474,Z474⟩,⟨Z1176,Z4098,Z1176,Z1176⟩,(R Z1772 u43 43),(R Z2695 u114 114)⟩,⟨⟨(R u6 Z647 6),Z3763,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1369 u89 89),(R u70 Z1947 70),Z2835⟩,⟨⟨(R u65 Z830 65),Z3927,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1493,(R Z2218 u105 105),Z3098⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3427,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4044,Z1057,Z1057⟩,Z1626,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z524,Z3610,Z524,Z524⟩,⟨Z1207,Z4119,Z1207,Z1207⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z695 7),Z3809,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1405,(R u71 Z1993 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z895 u114 114),Z3950,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1517,Z2267,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z3977,Z935,Z935⟩,Z1547,(R u110 Z2360 110)⟩,⟨⟨(R u1 Z386 1),Z3483,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1105,Z4065,Z1105,Z1105⟩,(R u65 Z1670 65),(R u57 Z2503 57)⟩,⟨⟨Z578,Z3658,Z578,Z578⟩,⟨Z1280,(R Z4144 u60 60),Z1280,Z1280⟩,Z1864,Z2782⟩,⟨⟨Z746,Z3873,Z746,Z746⟩,Z1428,Z2042,Z2906⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3331,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z990,Z4007,Z990,Z990⟩,Z1572,(R u110 Z2380 110)⟩,⟨⟨Z450,Z3522,Z450,Z450⟩,⟨(R u71 Z1148 71),Z4085,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1721,(R u123 Z2625 123)⟩,⟨⟨Z618,Z3713,Z618,Z618⟩,⟨(R Z1344 u59 59),(R Z4166 u60 60),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1909 6),Z2813⟩,⟨⟨Z789,Z3902,Z789,Z789⟩,(R (R Z1480 u89 89) u125 125),Z2126,(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3384,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1028 u5 5),(R Z4029 u60 60),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1599,Z2419⟩,⟨⟨(R Z500 u43 43),Z3577,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨Z1186,Z4102,Z1186,Z1186⟩,Z1777,Z2703⟩,⟨⟨(R u70 Z664 70),Z3780,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1378,Z1958,Z2840⟩,⟨⟨(R u50 Z849 50),Z3932,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1499,Z2253,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3439,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4048,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1630,(R u110 Z2464 110)⟩,⟨⟨Z528,Z3615,Z528,Z528⟩,⟨(R u57 Z1220 57),(R Z4123 u43 43),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1828,Z2755⟩,⟨⟨(R u7 Z703 7),Z3826,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1411,(R u71 Z2000 71),Z2886⟩,⟨⟨Z900,Z3957,Z900,Z900⟩,Z1522,Z2276,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3313,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z3985,Z951,Z951⟩,Z1553,(R u110 Z2365 110)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3491,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1118 7),Z4069,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1693,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z584,Z3668,Z584,Z584⟩,⟨(R Z1292 u58 58),Z4154,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1875 u5 5),Z2793⟩,⟨⟨Z755,Z3877,Z755,Z755⟩,Z1449,Z2051,Z2910⟩⟩,⟨⟨⟨Z161,Z3339,Z161,Z161⟩,⟨Z1000,Z4013,Z1000,Z1000⟩,Z1578,Z2386⟩,⟨⟨Z459,Z3547,Z459,Z459⟩,⟨(R u71 Z1155 71),Z4089,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1743 u114 114),Z2680⟩,⟨⟨(R Z627 u69 69),Z3737,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1348 u59 59),(R u6 Z1924 6),Z2818⟩,⟨⟨(R u1 Z798 1),Z3909,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1484,(R (R Z2142 u46 46) u58 58),(R u123 Z3050 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3390,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z4034,Z1037,Z1037⟩,(R Z1611 u64 64),Z2424⟩,⟨⟨Z506,Z3589,Z506,Z506⟩,⟨Z1191,Z4107,Z1191,Z1191⟩,Z1795,(R Z2721 u61 61)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3786,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1386,(R u7 Z1968 7),Z2846⟩,⟨⟨(R u50 Z860 50),Z3937,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1508,Z2257,(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3446,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),Z4052,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1636,Z2471⟩,⟨⟨Z554,Z3623,Z554,Z554⟩,⟨(R u57 Z1229 57),(R Z4128 u43 43),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1839,(R u50 Z2760 50)⟩,⟨⟨(R u71 Z717 71),Z3830,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,Z2005,Z2891⟩,⟨⟨Z907,Z3963,Z907,Z907⟩,Z1528,(R (R Z2297 u46 46) u61 61),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3301,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z3970,Z921,Z921⟩,Z1535,(R u110 Z2306 110)⟩,⟨⟨(R u1 Z370 1),Z3469,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z4058,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1644 1),Z2486⟩,⟨⟨Z567,Z3642,Z567,Z567⟩,⟨Z1237,Z4135,Z1237,Z1237⟩,Z1848,(R u50 Z2766 50)⟩,⟨⟨(R u71 Z727 71),Z3839,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1420,Z2022,Z2898⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3319,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z976 u52 52),(R Z3995 u43 43),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1563,(R u110 Z2371 110)⟩,⟨⟨Z431,Z3509,Z431,Z431⟩,⟨(R u7 Z1127 7),Z4075,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u50 Z1701 50),Z2594⟩,⟨⟨(R Z601 u5 5),Z3691,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4159 u60 60),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1890,(R Z2804 u114 114)⟩,⟨⟨Z775,Z3882,Z775,Z775⟩,(R Z1454 u61 61),(R u57 Z2070 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z188,Z3372,Z188,Z188⟩,⟨Z1008,Z4019,Z1008,Z1008⟩,Z1584,(R Z2404 u43 43)⟩,⟨⟨Z469,Z3566,Z469,Z469⟩,⟨Z1170,Z4094,Z1170,Z1170⟩,Z1752,Z2692⟩,⟨⟨(R u6 Z638 6),Z3759,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u123 Z1366 123),(R u70 Z1941 70),Z2829⟩,⟨⟨Z814,(R Z3919 u43 43),Z814,Z814⟩,Z1490,(R (R Z2167 u105 105) u122 122),(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3420,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z4040,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1619,Z2444⟩,⟨⟨Z516,Z3596,Z516,Z516⟩,⟨Z1200,(R Z4113 u43 43),Z1200,Z1200⟩,Z1800,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z688 7),Z3803,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1402,(R u7 Z1977 7),Z2859⟩,⟨⟨Z876,Z3946,Z876,Z876⟩,Z1513,Z2264,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3305,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R Z3974 u60 60),Z928,Z928⟩,Z1541,(R u110 Z2357 110)⟩,⟨⟨(R u1 Z379 1),Z3477,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4062,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1655 1),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z575,Z3653,Z575,Z575⟩,⟨Z1274,Z4141,Z1274,Z1274⟩,Z1852,(R u50 Z2771 50)⟩,⟨⟨Z735,Z3861,Z735,Z735⟩,Z1424,Z2034,Z2903⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3325,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,Z4000,Z981,Z981⟩,Z1569,(R u110 Z2377 110)⟩,⟨⟨Z440,Z3517,Z440,Z440⟩,⟨(R u71 Z1142 71),(R Z4080 u43 43),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u50 Z1710 50),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z612,Z3708,Z612,Z612⟩,⟨(R Z1321 u122 122),Z4163,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1901 u69 69),Z2808⟩,⟨⟨Z784,Z3886,Z784,Z784⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2083 57),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3378,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z4023,Z1022,Z1022⟩,Z1589,Z2412⟩,⟨⟨Z477,Z3572,Z477,Z477⟩,⟨Z1178,(R Z4099 u60 60),Z1178,Z1178⟩,Z1773,(R Z2696 u114 114)⟩,⟨⟨(R u6 Z650 6),Z3775,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R u110 (R u70 Z1949 70) 110),Z2836⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3928,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1494,Z2250,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3433,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),(R Z4045 u60 60),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1627,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z525,Z3611,Z525,Z525⟩,⟨Z1210,(R Z4120 u60 60),Z1210,Z1210⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3817,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1406,(R u71 Z1994 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z896 u114 114),Z3952,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1518,Z2268,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3309,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z947,Z3978,Z947,Z947⟩,Z1549,(R u110 Z2361 110)⟩,⟨⟨(R u65 Z396 65),Z3486,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4066,Z1110,Z1110⟩,(R u65 Z1673 65),(R u57 Z2505 57)⟩,⟨⟨Z579,Z3661,Z579,Z579⟩,⟨Z1283,Z4145,Z1283,Z1283⟩,Z1866,Z2783⟩,⟨⟨Z749,Z3874,Z749,Z749⟩,Z1431,Z2043,Z2907⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3333,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z994,(R Z4009 u60 60),Z994,Z994⟩,Z1573,(R u110 Z2381 110)⟩,⟨⟨Z451,Z3524,Z451,Z451⟩,⟨(R u71 Z1150 71),Z4086,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1724,(R u123 Z2640 123)⟩,⟨⟨Z619,Z3715,Z619,Z619⟩,⟨(R Z1345 u59 59),Z4167,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1912 6),Z2814⟩,⟨⟨Z791,Z3904,Z791,Z791⟩,Z1481,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3385,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z4030,Z1032,Z1032⟩,Z1601,Z2420⟩,⟨⟨Z501,Z3578,Z501,Z501⟩,⟨Z1187,(R Z4103 u43 43),Z1187,Z1187⟩,Z1778,Z2704⟩,⟨⟨(R u70 Z667 70),Z3782,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1380,(R u7 Z1962 7),Z2841⟩,⟨⟨(R u50 Z854 50),(R Z3933 u60 60),(R u50 Z854 50),(R u50 Z854 50)⟩,Z1500,Z2254,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3441,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z4049,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1633,(R u110 Z2465 110)⟩,⟨⟨Z533,Z3616,Z533,Z533⟩,⟨(R u57 Z1223 57),(R Z4124 u43 43),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1836,Z2757⟩,⟨⟨(R u7 Z704 7),Z3827,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1412,(R u71 Z2002 71),Z2887⟩,⟨⟨Z902,(R Z3959 u43 43),Z902,Z902⟩,Z1523,Z2287,(R u123 Z3255 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3314,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z3986,Z952,Z952⟩,Z1555,(R u110 Z2366 110)⟩,⟨⟨Z421,Z3500,Z421,Z421⟩,⟨(R u7 Z1120 7),Z4071,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1695,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z586,Z3670,Z586,Z586⟩,⟨(R Z1293 u58 58),(R Z4155 u60 60),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1876 u5 5),Z2794⟩,⟨⟨Z758,Z3878,Z758,Z758⟩,(R Z1450 u61 61),Z2054,Z2911⟩⟩,⟨⟨⟨Z162,Z3341,Z162,Z162⟩,⟨Z1001,Z4015,Z1001,Z1001⟩,Z1579,Z2390⟩,⟨⟨Z460,Z3550,Z460,Z460⟩,⟨(R u71 Z1156 71),Z4090,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1744 u114 114),Z2681⟩,⟨⟨(R Z628 u69 69),Z3739,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1354,(R Z1926 u46 46),Z2820⟩,⟨⟨(R u1 Z804 1),Z3910,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1485,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3412,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,Z4035,Z1039,Z1039⟩,(R Z1612 u64 64),Z2432⟩,⟨⟨Z507,Z3591,Z507,Z507⟩,⟨Z1193,Z4108,Z1193,Z1193⟩,Z1796,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3787,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1387,(R u7 Z1971 7),Z2853⟩,⟨⟨(R u50 Z863 50),Z3938,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1509,Z2258,(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3452,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),(R Z4053 u43 43),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1637,(R u110 Z2472 110)⟩,⟨⟨Z555,Z3632,Z555,Z555⟩,⟨(R u57 Z1231 57),(R (R Z4129 u43 43) u60 60),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1841,Z2761⟩,⟨⟨(R u71 Z720 71),Z3831,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1416,Z2011,Z2892⟩,⟨⟨Z911,Z3964,Z911,Z911⟩,Z1531,(R (R Z2299 u46 46) u61 61),Z3291⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
