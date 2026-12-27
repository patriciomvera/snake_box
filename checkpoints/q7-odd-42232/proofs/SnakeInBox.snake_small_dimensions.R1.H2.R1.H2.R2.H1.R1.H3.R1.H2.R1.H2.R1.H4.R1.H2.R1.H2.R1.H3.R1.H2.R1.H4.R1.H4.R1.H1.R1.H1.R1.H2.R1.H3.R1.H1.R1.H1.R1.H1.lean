import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s1822003 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 5704818755) (lf 2072701) (lf 141841429446674)) (node (lf 2214830107) (lf 14698586323) (lf 3359063) (lf 2214830107)) (node (lf 15906218155) (lf 53332555817045) (lf 123159530176596) (lf 15906218155)) (node (lf 1515701) (lf 16040648871) (lf 1515701) (lf 1515701))) (node (node (lf 1812111379) (lf 118761216065732) (lf 14093884496544365527102) (lf 1812111379)) (node (lf 12819095707) (lf 990909030104334484) (lf 3482023) (lf 12819095707)) (node (lf 11879694508) (lf 139103053717709) (lf 11879694508) (lf 11879694508)) (node (lf 855787295844155546) (lf 1071986469458690218) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 117108525670547) (lf 5436448843) (lf 3326211) (lf 117108525670547)) (node (lf 15235113123) (lf 53332287348821) (lf 3383707) (lf 15235113123)) (node (lf 12550824099) (lf 123710025162959) (lf 12550824099) (lf 12550824099)) (node (lf 851282596235411612) (lf 8523735147) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 117659959279767) (lf 16040714443) (lf 3375413) (lf 117659959279767)) (node (lf 12416491657) (lf 104576584825608357357961242) (lf 116560715481146) (lf 12416491657)) (node (lf 11437260579666835947542) (lf 123710025212121) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 140200551833759) (lf 1728691) (lf 140200551833759) (lf 140200551833759)))) (node (node (node (lf 13020446866) (lf 116561924366530) (lf 14020088513050138345532) (lf 13020446866)) (node (lf 14832345243) (lf 14430134467) (lf 3539287) (lf 14832345243)) (node (lf 8707709976289488486564) (lf 53332555767885) (lf 123159664394326) (lf 8707709976289488486564)) (node (lf 105016045559987) (lf 15973531814) (lf 105016045559987) (lf 105016045559987))) (node (node (lf 12013707411) (lf 118761216049288) (lf 140203773386943) (lf 12013707411)) (node (lf 14966841503) (lf 12617969311018801217558) (lf 3506547) (lf 14966841503)) (node (lf 3557187619) (lf 9298167940976811344028) (lf 3557187619) (lf 3557187619)) (node (lf 33539064504365) (lf 1941613) (lf 33539064504365) (lf 33539064504365))) (node (node (lf 116560313360530) (lf 15906480331) (lf 3227913) (lf 116560313360530)) (node (lf 3557138469) (lf 123709622509781) (lf 3506559) (lf 3557138469)) (node (lf 11363464596172608782372) (lf 122610245099679) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1135011022027194524) (lf 16040943791) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 10404224882845128286226) (lf 1712209) (lf 3424567) (lf 10404224882845128286226)) (node (lf 58827831861283) (lf 122610379350171) (lf 128655343566906) (lf 58827831861283)) (node (lf 105015777091751) (lf 8302034753247350751392) (lf 105015777091751) (lf 105015777091751)) (node (lf 1597507) (lf 2097336) (lf 1597507) (lf 1597507)))) (node (node (node (lf 1679517) (lf 14430036163) (lf 140754468831452) (lf 1679517)) (node (lf 14832607389) (lf 8043744303020015894674) (lf 3490139) (lf 14832607389)) (node (lf 12819243183) (lf 123709890977997) (lf 138553095848026) (lf 12819243183)) (node (lf 103916399648923) (lf 109412288176133265261609002) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 14161207443) (lf 129206375243971) (lf 140203706269886) (lf 14161207443)) (node (lf 10805821596) (lf 122610110881943) (lf 3187075) (lf 10805821596)) (node (lf 3959840803) (lf 53332690034775) (lf 3959840803) (lf 3959840803)) (node (lf 11658900734477227884572) (lf 1024109) (lf 11658900734477227884572) (lf 11658900734477227884572))) (node (node (lf 5838921751) (lf 15906480325) (lf 3260685) (lf 5838921751)) (node (lf 1368227) (lf 15101272279) (lf 117659824472116) (lf 1368227)) (node (lf 103916265447573) (lf 140202699579551) (lf 103916265447573) (lf 103916265447573)) (node (lf 69823216705591) (lf 17114718383) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 120409073885339) (lf 123159329751244) (lf 3277117) (lf 120409073885339)) (node (lf 102816082649251) (lf 122610245066907) (lf 1753174) (lf 102816082649251)) (node (lf 828762948696850582) (lf 811075) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 13356277955) (lf 8389615707) (lf 13356277955) (lf 13356277955)))) (node (node (node (lf 1433759) (lf 13893165251) (lf 2089087) (lf 1433759)) (node (lf 4228112411) (lf 121510330671253) (lf 3514795) (lf 4228112411)) (node (lf 16040452267) (lf 139103053766869) (lf 138554169589866) (lf 16040452267)) (node (lf 105015911211163) (lf 130307900137643) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 1220629) (lf 129207314800843) (lf 141304291885280) (lf 1220629)) (node (lf 11476967587) (lf 972895731106496662) (lf 3416479) (lf 11476967587)) (node (lf 12148170899) (lf 69825364451415) (lf 12148170899) (lf 12148170899)) (node (lf 139100906021037) (lf 138554371817644) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 118209782210711) (lf 14966989007) (lf 3522841) (lf 118209782210711)) (node (lf 11745419427) (lf 1777877) (lf 102266795671606) (lf 11745419427)) (node (lf 846776247694688404) (lf 9371954918371161129118) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 140200551866551) (lf 679987) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 120409073868947) (lf 6107619411) (lf 3375445) (lf 120409073868947)) (node (lf 1053937981860438178) (lf 999920078253801626) (lf 2064508) (lf 1053937981860438178)) (node (lf 3825655861) (lf 1859747) (lf 3825655861) (lf 3825655861)) (node (lf 14161633475) (lf 8523833403) (lf 14161633475) (lf 14161633475))))) (node (node (node (node (lf 1335443) (lf 14295802051) (lf 1711436586065690716) (lf 1335443)) (node (lf 1946378261) (lf 14295916739) (lf 3408215) (lf 1946378261)) (node (lf 12684992677) (lf 53332555817037) (lf 128657088397396) (lf 12684992677)) (node (lf 1531963) (lf 15973761222) (lf 1531963) (lf 1531963))) (node (node (lf 1812127763) (lf 114362498449544) (lf 141304358887647) (lf 1812127763)) (node (lf 14966579355) (lf 1761367) (lf 3359091) (lf 14966579355)) (node (lf 1466419) (lf 139103053717661) (lf 1466419) (lf 1466419)) (node (lf 846779546229620890) (lf 1071986469458493610) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 117110136283283) (lf 14027432139) (lf 3449251) (lf 117110136283283)) (node (lf 8338730055520019054755) (lf 5973401685) (lf 3408255) (lf 8338730055520019054755)) (node (lf 12550824083) (lf 123710025162911) (lf 12550824083) (lf 12550824083)) (node (lf 1135011022429913260) (lf 8523735119) (lf 1135011022429913260) (lf 1135011022429913260))) (node (node (lf 2214780949) (lf 14966972615) (lf 3391797) (lf 2214780949)) (node (lf 96768164659336) (lf 104576584825608357357895706) (lf 117660227125306) (lf 96768164659336)) (node (lf 11437233557518980268054) (lf 141302345490653) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 860289795624386718) (lf 15168323762) (lf 860289795624386718) (lf 860289795624386718)))) (node (node (node (lf 2162697) (lf 1630279) (lf 141304224653533) (lf 2162697)) (node (lf 10805813397) (lf 14430134419) (lf 3359067) (lf 10805813397)) (node (lf 1433647) (lf 68725987057749) (lf 128657222615126) (lf 1433647)) (node (lf 105016045559979) (lf 130857051930790) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 14161191059) (lf 1663051) (lf 140754603065566) (lf 14161191059)) (node (lf 8191210140627843104918) (lf 12617996333166656798742) (lf 3539315) (lf 8191210140627843104918)) (node (lf 3959873587) (lf 9298167940976811278492) (lf 3959873587) (lf 3959873587)) (node (lf 33539064504349) (lf 893035) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 116560313417877) (lf 14027432133) (lf 3178765) (lf 116560313417877)) (node (lf 12148056227) (lf 14564384981) (lf 100067638165556) (lf 12148056227)) (node (lf 11363464596172608782356) (lf 140202699612367) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1564735) (lf 140203773485263) (lf 1564735) (lf 1564735))) (node (node (lf 102815008792731) (lf 6510223439) (lf 3522871) (lf 102815008792731)) (node (lf 102816082665643) (lf 121510733439179) (lf 138550948364346) (lf 102816082665643)) (node (lf 105015642742935) (lf 9445746397716005126304) (lf 105015642742935) (lf 105015642742935)) (node (lf 4765294659) (lf 1769656) (lf 4765294659) (lf 4765294659)))) (node (node (node (lf 1679533) (lf 1630403) (lf 140754468831420) (lf 1679533)) (node (lf 8117414157133615939732) (lf 1744981) (lf 3375457) (lf 8117414157133615939732)) (node (lf 16040468655) (lf 139103322218715) (lf 139652607492186) (lf 16040468655)) (node (lf 103916399583387) (lf 131407546245347) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 12013756563) (lf 129207314784459) (lf 17249067261) (lf 12013756563)) (node (lf 15033704606) (lf 122609976533143) (lf 3219847) (lf 15033704606)) (node (lf 12282405043) (lf 69825498701915) (lf 12282405043) (lf 12282405043)) (node (lf 103916399665325) (lf 139104127639757) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 47832446984211) (lf 15906611405) (lf 3211535) (lf 47832446984211)) (node (lf 12282355879) (lf 1777879) (lf 123157382692916) (lf 12282355879)) (node (lf 846777897163571364) (lf 9371954918371161194702) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69823216672799) (lf 1144045712696787118) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 102815008776339) (lf 1728595) (lf 3350935) (lf 102815008776339)) (node (lf 129205167055019) (lf 122610245001371) (lf 1785946) (lf 129205167055019)) (node (lf 855785096552431766) (lf 811043) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 13624713411) (lf 8389615675) (lf 13624713411) (lf 13624713411)))) (node (node (node (lf 1695903) (lf 14430036163) (lf 1720444884832075870) (lf 1695903)) (node (lf 10805829787) (lf 990910679573217476) (lf 3391851) (lf 10805829787)) (node (lf 12819226791) (lf 121510733455517) (lf 139653681234026) (lf 12819226791)) (node (lf 102816351084699) (lf 131407411962027) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 3556941843) (lf 129207314768067) (lf 3195139) (lf 3556941843)) (node (lf 11476983971) (lf 999917878962077846) (lf 3441021) (lf 11476983971)) (node (lf 12550856883) (lf 123710025195727) (lf 12550856883) (lf 12550856883)) (node (lf 139100906021021) (lf 130307833036972) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 100066162565266) (lf 16040730831) (lf 3162395) (lf 100066162565266)) (node (lf 12282290339) (lf 1843417) (lf 1490998) (lf 12282290339)) (node (lf 846777897163456660) (lf 9371954918370892693662) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 140200551866543) (lf 1666398938913718322) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 837756402579759250) (lf 5839151171) (lf 3391829) (lf 837756402579759250)) (node (lf 1417261) (lf 990912328639266970) (lf 2080894) (lf 1417261)) (node (lf 12416639157) (lf 15772442819) (lf 12416639157) (lf 12416639157)) (node (lf 15235375299) (lf 8255266907) (lf 15235375299) (lf 15235375299))))) (node (node (node (node (lf 1597587) (lf 117111747289283) (lf 1711436586065690684) (lf 1597587)) (node (lf 10537361557) (lf 14295916691) (lf 3424599) (lf 10537361557)) (node (lf 15906218149) (lf 68725987057755) (lf 139652204838996) (lf 15906218149)) (node (lf 94905178124558541550665754) (lf 15973761190) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 10134659219) (lf 118760544960648) (lf 141304358887615) (lf 10134659219)) (node (lf 12819095703) (lf 12617996333166656897094) (lf 3391859) (lf 12819095703)) (node (lf 3691421747) (lf 9298167940976811344076) (lf 3691421747) (lf 3691421747)) (node (lf 855786745484361882) (lf 1062978719843958954) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 98966516703378) (lf 13758980293) (lf 3514795) (lf 98966516703378)) (node (lf 1351717) (lf 6510288983) (lf 3441023) (lf 1351717)) (node (lf 6863008549520194945170) (lf 122610245099727) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1135011022429913244) (lf 17114718443) (lf 1135011022429913244) (lf 1135011022429913244))) (node (node (lf 10330573028832359645192) (lf 16040714439) (lf 3424565) (lf 10330573028832359645192)) (node (lf 101166882275464) (lf 104576584825607806998102042) (lf 119859250413626) (lf 101166882275464)) (node (lf 11437260579666835849238) (lf 141302345490641) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1144019321196232862) (lf 17248755897) (lf 1144019321196232862) (lf 1144019321196232862)))) (node (node (node (lf 147339658756124) (lf 179225630400578) (lf 141304224653501) (lf 147339658756124)) (node (lf 12684861589) (lf 14698569923) (lf 3391835) (lf 12684861589)) (node (lf 7449600047) (lf 53332555767837) (lf 139652339056726) (lf 7449600047)) (node (lf 105016045559963) (lf 61030076801099) (lf 105016045559963) (lf 105016045559963))) (node (node (lf 10403111059) (lf 120410416455883) (lf 140754603065534) (lf 10403111059)) (node (lf 6509830175) (lf 12617996332616565440534) (lf 3252619) (lf 6509830175)) (node (lf 3691405347) (lf 9298167940976408625308) (lf 3691405347) (lf 3691405347)) (node (lf 68723570860085) (lf 8389501035) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 1237015) (lf 15906513101) (lf 3195149) (lf 1237015)) (node (lf 12148121765) (lf 14564384981) (lf 102266661453876) (lf 12148121765)) (node (lf 11363446580124630417428) (lf 140202699612319) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 34638576148527) (lf 140203773485231) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 102814874558611) (lf 6510223437) (lf 3359035) (lf 102814874558611)) (node (lf 129204227498147) (lf 121510733439131) (lf 139650460008506) (lf 129204227498147)) (node (lf 855785096552530086) (lf 1859683) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 5033746499) (lf 8523849851) (lf 5033746499) (lf 5033746499)))) (node (node (node (lf 13691617436) (lf 1695943) (lf 140754468700348) (lf 13691617436)) (node (lf 2214846487) (lf 12544200349672429731908) (lf 3440993) (lf 2214846487)) (node (lf 11745452199) (lf 123709890977949) (lf 128657893703776) (lf 11745452199)) (node (lf 105015911276715) (lf 131407546245291) (lf 105015911276715) (lf 105015911276715))) (node (node (lf 14161240211) (lf 120410416439491) (lf 17249067233) (lf 14161240211)) (node (lf 15033704604) (lf 999917878962176198) (lf 3375485) (lf 15033704604)) (node (lf 12550840499) (lf 53332690001999) (lf 12550840499) (lf 12550840499)) (node (lf 103916399665309) (lf 139104127639725) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 118208171532435) (lf 5302214727) (lf 3244303) (lf 118208171532435)) (node (lf 1433767) (lf 15101272277) (lf 128654940913716) (lf 1433767)) (node (lf 846777897163571348) (lf 8265145767599913156766) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 105015911309487) (lf 7449976913) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 120407194820755) (lf 5839167571) (lf 3547567) (lf 120407194820755)) (node (lf 129205167022243) (lf 999920078253867210) (lf 1835104) (lf 129205167022243)) (node (lf 855784546461073558) (lf 1925347) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15235326147) (lf 8523833451) (lf 15235326147) (lf 15235326147)))) (node (node (node (lf 1695919) (lf 14430101703) (lf 1720444884832075838) (lf 1695919)) (node (lf 12819112095) (lf 990910679573217428) (lf 3457387) (lf 12819112095)) (node (lf 16040452263) (lf 139103053766861) (lf 139654889193596) (lf 16040452263)) (node (lf 855787295844221098) (lf 129207851638955) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 5704687637) (lf 981897982156300482) (lf 3219847) (lf 5704687637)) (node (lf 12013854883) (lf 999917328870719638) (lf 3506557) (lf 12013854883)) (node (lf 12282388643) (lf 140202833862875) (lf 12282388643) (lf 12282388643)) (node (lf 139100905971885) (lf 138554371571884) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 117658348609682) (lf 13893198023) (lf 3244315) (lf 117658348609682)) (node (lf 12282355879) (lf 1794139) (lf 139650191573046) (lf 12282355879)) (node (lf 1499191) (lf 12986944728738600517712) (lf 1499191) (lf 1499191)) (node (lf 140200551866527) (lf 1859795) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 981871590655615122) (lf 5839151123) (lf 3424597) (lf 981871590655615122)) (node (lf 4094009381) (lf 999919527894007962) (lf 117661971955796) (lf 4094009381)) (node (lf 12416639157) (lf 15772442787) (lf 12416639157) (lf 12416639157)) (node (lf 8338874188302428700867) (lf 8255266875) (lf 8338874188302428700867) (lf 8338874188302428700867))))) (node (node (node (node (lf 1597603) (lf 14295867589) (lf 1711436586065559612) (lf 1597603)) (node (lf 12684861595) (lf 14698602707) (lf 3490135) (lf 12684861595)) (node (lf 15906349229) (lf 68725718605909) (lf 119861129461846) (lf 15906349229)) (node (lf 94905178115550791936065562) (lf 15168225446) (lf 94905178115550791936065562) (lf 94905178115550791936065562))) (node (node (lf 10403094675) (lf 118761216065672) (lf 141304358756543) (lf 10403094675)) (node (lf 14966579351) (lf 12617996333166656897046) (lf 3424627) (lf 14966579351)) (node (lf 3959857203) (lf 8265136760400524181660) (lf 3959857203) (lf 3959857203)) (node (lf 1548349) (lf 1071985919098699946) (lf 1548349) (lf 1548349))) (node (node (lf 116558702747794) (lf 14832738507) (lf 3383707) (lf 116558702747794)) (node (lf 3557072931) (lf 6510288981) (lf 3473791) (lf 3557072931)) (node (lf 1482805) (lf 140202699612375) (lf 1482805) (lf 1482805)) (node (lf 1135011022429847708) (lf 16040943823) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 1269787) (lf 16040845519) (lf 3408183) (lf 1269787)) (node (lf 1400875) (lf 122610379350219) (lf 123157785346106) (lf 1400875)) (node (lf 101717107957927) (lf 141302345474265) (lf 101717107957927) (lf 101717107957927)) (node (lf 1144019320927797406) (lf 2097368) (lf 1144019320927797406) (lf 1144019320927797406)))) (node (node (node (lf 1417373) (lf 13893165251) (lf 141304224522429) (lf 1417373)) (node (lf 14832345237) (lf 14698569875) (lf 3440987) (lf 14832345237)) (node (lf 11879702699) (lf 123709890978005) (lf 123159932829786) (lf 11879702699)) (node (lf 103916399648939) (lf 109412288176133265261609034) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 12013723795) (lf 120410282221763) (lf 140754602934462) (lf 12013723795)) (node (lf 6509830173) (lf 122610110881991) (lf 3449251) (lf 6509830173)) (node (lf 3691405331) (lf 1826911) (lf 3691405331) (lf 3691405331)) (node (lf 68723570810925) (lf 8389501035) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 3691175955) (lf 14832738501) (lf 3244301) (lf 3691175955)) (node (lf 1368103) (lf 15101272279) (lf 1474612) (lf 1368103)) (node (lf 103916265447589) (lf 140202699579599) (lf 103916265447589) (lf 103916265447589)) (node (lf 34638576148511) (lf 17114718415) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 120407060603027) (lf 15101206735) (lf 3391803) (lf 120407060603027)) (node (lf 129205167038635) (lf 121510733373595) (lf 1736788) (lf 129205167038635)) (node (lf 855785096552530070) (lf 876643) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 6644392003) (lf 8389615723) (lf 6644392003) (lf 6644392003)))) (node (node (node (lf 148439304618014) (lf 1761479) (lf 139104060407996) (lf 148439304618014)) (node (lf 2080595991) (lf 12544200349672429731860) (lf 3490145) (lf 2080595991)) (node (lf 12819226795) (lf 121510733455565) (lf 139653010145376) (lf 12819226795)) (node (lf 105015911276699) (lf 130307900334251) (lf 105015911276699) (lf 105015911276699))) (node (node (lf 7748434236364146507923) (lf 129206509461699) (lf 17249050849) (lf 7748434236364146507923)) (node (lf 11208532131) (lf 999917878962176150) (lf 3391869) (lf 11208532131)) (node (lf 12148170915) (lf 69825498701911) (lf 12148170915) (lf 12148170915)) (node (lf 139100906021045) (lf 138554371817676) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 118209782145171) (lf 7449731147) (lf 3260687) (lf 118209782145171)) (node (lf 1499303) (lf 15101272277) (lf 139650057355316) (lf 1499303)) (node (lf 828761849185206420) (lf 9371954918371161194654) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 105015911309471) (lf 1007699) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 120409073901723) (lf 6107603027) (lf 3342663) (lf 120409073901723)) (node (lf 837765199746654370) (lf 999920078253867162) (lf 1917034) (lf 837765199746654370)) (node (lf 1515577) (lf 1859779) (lf 1515577) (lf 1515577)) (node (lf 13624729795) (lf 8523833435) (lf 13624729795) (lf 13624729795)))) (node (node (node (lf 13825851550) (lf 14564253833) (lf 1720444884831944766) (lf 13825851550)) (node (lf 10671579287) (lf 972894631594852500) (lf 3285391) (lf 10671579287)) (node (lf 16040583343) (lf 139103053766813) (lf 16040583343) (lf 16040583343)) (node (lf 855787295844221082) (lf 1071986469458690250) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 46732801187861) (lf 1053955576194228418) (lf 3227907) (lf 46732801187861)) (node (lf 12013887651) (lf 1777753) (lf 3359103) (lf 12013887651)) (node (lf 12282388627) (lf 123710025195679) (lf 12282388627) (lf 12282388627)) (node (lf 139100905971869) (lf 1957999) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 117659959222418) (lf 14966972619) (lf 3277083) (lf 117659959222418)) (node (lf 12416508041) (lf 104576584825608357357961290) (lf 1523770) (lf 12416508041)) (node (lf 11437260579666835947558) (lf 12986944728738600517664) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 140200551833775) (lf 1859763) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 1286173) (lf 14430150867) (lf 3490133) (lf 1286173)) (node (lf 12684992683) (lf 1810525) (lf 119860995244116) (lf 12684992683)) (node (lf 1515703) (lf 7315677253) (lf 1515703) (lf 1515703)) (node (lf 1613893) (lf 8255135803) (lf 1613893) (lf 1613893))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1a28fc0cb02ad 0x3441c3452181ae 0x7d40f9839e8a47 0x110e22184ba8a4b) (w 0x114a293c453002d 0x400b843b0966 0x83c11a81fc8967 0x14ae10b82b48a53)) (q (w 0x1482296c1d10839 0xecc00a452187be 0x10cc216452f876a 0x14ce219842a8a63) (w 0x14d61bd823b0749 0x114c006843d0899 0xf341e5801e889b 0x14de119801488a7))) (q (q (w 0x5229cc0710a5d 0xe841d381070492 0x14f60a180088a77 0x6e400a453f8282) (w 0x6ec29745418376 0x151618e80148a87 0xa3c2a3c28d0011 0x152e22384788a93)) (q (w 0x7a2a6c37507c5 0x12022a7c34d0696 0x1440b0454b8a96 0x154e03c82f68aa3) (w 0x15560cf80a905ed 0x10aa2abc28507c5 0x76c00f4559879e 0x3ac0d0455b83ba)))) (q (q (q (w 0xf840c882f68abb 0x158612484108abf 0x7a2b1c24905f5 0x3d41d34565823e) (w 0xf44132801e8acf 0x15ae13285648ad3 0x15b613f82cd056d 0x10f421d83710001)) (q (w 0x10ee123856086e3 0x52609381ad0291 0xb4c1c383dd0571 0x5f40b8443d842e) (w 0xb2c15c45618266 0x12bc262456f84fe 0x15ba2b9c4850ae3 0x111c236456f842e))) (q (q (w 0x15d61a382bc88db 0xfaa25fc4c1097d 0x12e423d45778302 0x1116222847e88f7) (w 0xf9a23fc32f056d 0xb341f3457985a6 0x12de25c84b68af7 0x15f61a2823905f9)) (q (w 0x15fe099817d02dd 0x67a2c0c17d07d1 0x8ec17d4583836e 0x161e16c83ea8b0b) (w 0xf9a2c4c135033d 0x12c422d458b857e 0xaee10b82ba88b7 0x118a258c5710839))))) (q (q (q (q (w 0x46c00f44638972 0x163606b85608ae3 0x107a2c7c2170705 0x110c2324591866e) (w 0x164e0bf83ea8887 0x6922cac11b03c9 0xec4201459780f2 0x166e1ef83a08b33)) (q (w 0xa922cec4c10901 0x12bc242459f8a96 0x168625f84b4890b 0xdd41c145a38806) (w 0x16460e885908b4b 0x15122d3c2150705 0x93c1044545863e 0x16ae14082f68b53))) (q (q (w 0x70e0e2800f0385 0x7160f982450411 0x100a2bec2870af9 0xf414b45ad875e) (w 0x322d8c2750b5f 0x144154444b8896 0xaa610582a88b67 0x11a2226c44d002d)) (q (w 0xf6a0afc15f0962 0x1012258c3fd0256 0x10222dac3ef075e 0x8fc17e43af875e) (w 0xa9410582228813 0x16e618984148b6f 0xe2a2ddc0db070d 0x9d414b45bd81b6)))) (q (q (q (w 0x17060c083e88b7f 0x106a2e1c28f00f5 0x167423045c58782 0x1676198835c88c3) (w 0x52a2e3c2750529 0x1204153446188c2 0x111e23c8051088e 0x16fa240c051054d)) (q (w 0xd8c1f3459f8b3e 0x120c25c84a48b93 0x11a625784688b97 0xf40a645cd898a) (w 0x174616983ea8b9f 0x6922e2c3f50b89 0x168420d439b8736 0x63c1d245d38806))) (q (q (w 0x14d40cd82fc8bab 0x10222ebc3e10476 0x16b22ecc00500f2 0x9fc29545ad87de) (w 0x125e24c84968bb7 0x5a2eec5cd02c1 0x1c148445588aa 0x9fc15a42918006)) (q (w 0x178606883848bbf 0x1ea0a2c14507c5 0xfd420e45e38066 0x1401684088bcb) (w 0x11ae23a846a8813 0xf9a165c2cb0bb5 0x132420d45db8866 0xf8a2f3c4870932)))))) (q (q (q (q (q (w 0xf1421545e98276 0x11f6257847c8857 0x16fa2f5c3ed0805 0x172c152406380c6) (w 0x7cc11f45bf87b6 0x12c42e584808bdb 0xbe40fc823e8963 0xb3414e45cb85ee)) (q (w 0x49426c45ef84fe 0x12941ed45f1824e 0x54c0468046894b 0xb042e345f382ae) (w 0x17de05481e48beb 0x17e600880130381 0x52114c0e10451 0x16ea2fdc3230642))) (q (q (w 0x2a42b645bb86f2 0x10ec00a456d814a 0x16ac17a8107010e 0x17f61408319082a) (w 0xeee008800f0775 0x136a2ffc0db02e9 0x7440c2452d8a5a 0x35c0b646018256)) (q (w 0xedc00983b88c07 0x674043853a876f 0x9e427f43b9834a 0x181614383e289ff) (w 0x672303c2110571 0xc14201460981ea 0x672306c3f10c17 0xfb4202459b8b36)))) (q (q (q (w 0x184608080f88c1f 0x67a309c0ef0339 0x12e424d46158146 0x119625784648937) (w 0x185e10b82cf0441 0x154224ec4a10939 0xf1c1cf44a182f2 0x72230cc23906ea)) (q (w 0x244196861b8026 0x187e09d86028c3b 0x33c1ec82a90711 0x17b20b2c16502c2) (w 0xde429142a9848a 0x160e09a85828bdb 0x16422ffc13d0bfd 0xa3c2ec459187f2))) (q (q (w 0x102614784088bb3 0x22b3c37d0acd 0x1104000443f887e 0x1106228800c8003) (w 0x5a006c44f0019 0x128c1ed401788ae 0x114625383da889f 0xf6a22bc4a907b5)) (q (w 0x126424343db8956 0x124624c8490890f 0x122a22cc47508b1 0x130422744758982) (w 0x11be25c846e889f 0x1292245c4b90919 0x12bc228448d8972 0x1126256844888a3))))) (q (q (q (q (w 0x110221fc4ad087d 0x127c00b4441893e 0x62398000802f 0x11ce1cf8101074d) (w 0x5224cc23b03f9 0xb9e173831b08e6 0x127e1cf84730779 0xb9a251c1f3040a)) (q (w 0x4e42ab42e7862e 0xa7c047829a894b 0x12a61bb8382894f 0x12ae141837b07c5) (w 0x12b61f983ed09d9 0xd4e1ab801b06a5 0xd5e1be813707c5 0x107a257c01906b5))) (q (q (w 0x28c03d44b983a2 0x155e25c84da8983 0x137a310c1d109b5 0x29c03045578aae) (w 0xfcc1f784e88c47 0xe9c23980f68c4b 0xe2a313c01d04be 0x474061462981b2)) (q (w 0x144155462b8232 0x9b4135844c8557 0x9b607a83b884d7 0xee612c8263044d) (w 0x11361a78351003d 0x145c28683310a25 0xccc19b85068c5b 0x143c19c85088c5f)))) (q (q (q (w 0x155a287c62d0c5e 0xfdc272455787f2 0x423b44e587f2 0x1042000c255041a) (w 0x10ec0fe8251049e 0x95624684c2841b 0xdcc00044778972 0x8c04080688c5b)) (q (w 0x10fc22e4095812a 0x25c24680690252 0x25e15282a70c5a 0x58222ec2d907cd) (w 0xb1c2d741d183a2 0x18be16c829c8b5f 0x1302318c2810632 0x5421d82fb004e))) (q (q (w 0xa042fe8631011a 0xc6420a8411020e 0x17f629784128983 0x13da319c275054d) (w 0x87400f46358782 0xaf41a2801e8c6f 0x11fa31bc2870c6e 0x130c0b0841f009a)) (q (w 0x2ec07b446788ce 0x11fe19b863281ef 0xa9a1b8c37306e1 0x742011c27d0046) (w 0x21415041d18256 0x214013804484fb 0x18e606e838486e7 0xda31dc0a305f5))))))) (q (q (q (q (q (q (w 0x122c172463d8146 0x19061be83e28c7f 0x13ca31dc63b05e9 0xb4c29546438666) (w 0x191e13a82a48c8b 0x143a324c27b0549 0x52a325c27f0502 0xc6414e44438886)) (q (w 0x1124006464d8502 0x11f403186328893 0xb3c295464f890a 0x14ae13f829c859f) (w 0xa72328c2db07cd 0x702329c281061e 0x10dc1f341c1820e 0x115e22284568cab))) (q (q (w 0x195e25a847505bd 0xb8222cc4590911 0x27c02d448984ee 0x196e0be816c8cb3) (w 0x16240d181170c21 0x67c07f81a48b13 0xb1419a82aa81ff 0xcd603882fa8557)) (q (w 0x1042308c2510029 0x11ac1ed465d84a2 0x6f40df801487b7 0xb26164852a88d7) (w 0x16ba295c25f05f5 0xb0413a84810a96 0x113e22784b48a97 0x120232fc11b0709)))) (q (q (q (w 0x9d4161803d08c2 0x19622c806488c3 0x116605480a30341 0x11ec246837f0529) (w 0xe821bfc4b70806 0xcf4217466181e6 0x6c422084708cc7 0x72c033819e8363)) (q (w 0xccc1fb841f05c2 0x11c614082a08883 0x110c20246658632 0x16c419c84468887) (w 0x692223c2770586 0xf042f245b18232 0x3cc0ed81a48ccf 0x19ae08f81e68cd3))) (q (q (w 0x1202336c0d50711 0x12140b244818586 0xfcc202416588d2 0x48608881208cdf) (w 0x19c617a8267073d 0x19ce13c8331054d 0x19d61fb8339083d 0xa9e13c8339054d)) (q (w 0x194233bc05902e9 0xf142164679886e 0xdd41e486608cf7 0x31c094814c8cc3) (w 0x4a60c08154818f 0x106a33ec08900f9 0x68233fc3f70672 0x1922340c0910112))))) (q (q (q (q (w 0x29402e41eb83d6 0x19261f0816d02e2 0x14ae140852b0b55 0xb2c2b780a700b5) (w 0x1a1606a83848d07 0x6fe29781bf0829 0xdc403481310919 0x1154293845f087e)) (q (w 0x84041810d002e 0x122420f82570132 0x5e24583f705be 0x8612980910029) (w 0x1a613f82cd0535 0x52041c4910991 0xe9204cc1b3036a 0xeac1c7413181ea))) (q (q (w 0x95e0bf83e88367 0xbe018802f07c5 0xc613c82550ce9 0xbea12ac623006d) (w 0x7d4104445580f2 0x1a1e03c81a288bf 0x1a260ab80250be5 0xbd22dbc2750b6d)) (q (w 0xa3c2a9468b8476 0x1a3614683e28aa7 0x11fa347c04d0afd 0x4cc32d447f8582) (w 0x5be1f2816e8cb7 0x12821f2c0050089 0x4940b144a1824a 0x15d6143857482c7)))) (q (q (q (w 0x1012348c0f50741 0x6b42214405835a 0xc022469387e6 0x4ec0ec816c808b) (w 0x1a5e19b85c48d2b 0x7a34cc30b0be9 0xb432c45a78b4e 0x3de08a80f68cb3)) (q (w 0x1802098c37d0261 0xfe425c460187f2 0x18a61bc86288973 0x189a202c3f30809) (w 0x7bc316462784ce 0x60f6800083df 0x14b20d9c36f0365 0x60c2ab41ed87f2))) (q (q (w 0x7d60fa84a28a5b 0x193a230c17908c1 0x8c04b44a38586 0xc9400883288047) (w 0xc960928460812f 0x15aa194c11d003d 0x2340e44461814a 0x224127832c8aaf)) (q (w 0x7160e282fd05ea 0xcb2316c02d00f5 0x113c201464f801e 0x167234dc275089f) (w 0x91c11f459d8582 0x133409584ca8d3b 0x1a7e16882b48997 0x222e9c3ed0ba5)))))) (q (q (q (q (q (w 0xda350c0750bfe 0x15400446a3814a 0x1a9e18385ea8d4b 0x18b2354c25d0705) (w 0xf44218462d813e 0x1ab602b81748d57 0x14420dfc1bf0821 0x144a288c3ed07ee)) (q (w 0x1446288851d07e2 0x18b2289c0a90c29 0x11841c246158112 0xbe2230c171070e) (w 0x63400a85450466 0xe820c6c1bb0372 0xc2c2d646af8a5e 0x94412982a08d63))) (q (q (w 0x4140ac46b387ba 0x52082c46b0826 0xe220acc31b062e 0x28433e431b842a) (w 0x17ea33ec1a3033a 0x9241de46b58372 0x159c1d08543020e 0xf44216456787ba)) (q (w 0x17ae1d885ea8d6f 0x11aa35cc27f09e1 0xc8620984110642 0x184a35dc2d90b25) (w 0xb342ef46138372 0xbd403885368bbf 0x16ae14085ab0a6f 0x184229bc53705ed)))) (q (q (q (w 0x18462f78069011a 0x16fa0b8c0d702e1 0x3240d845bf84ea 0xc94185830d0612) (w 0x10c2064c54b0b9e 0xa2415e41b183b2 0xf4400f41d9889a 0x77c0b645cf879e)) (q (w 0xddc00446bd81ba 0x11a360c3790d7f 0x5ec30146c3811e 0xa2c004417b8266) (w 0x17fc1c081d9057a 0xd4402c81e10032 0x99c054856483b3 0x159610d838a8703))) (q (q (w 0x2233bc1e10ced 0x173c36085658aca 0x173a362c6770d5a 0x86c004405980b2) (w 0xc6e1e7831a8b9f 0x22290c2130a41 0x37435646c7827a 0x18a2356c13f003e)) (q (w 0x3740ba86c50566 0xf7c09e856482eb 0xd3c35680dd02ea 0x1134165417586a2) (w 0x18a610b83888acb 0xbea356c3c50861 0x1b16140852b0552 0xdca345c28d0d15))))) (q (q (q (q (w 0x6ec00a46c9826a 0x142416384fc8d97 0xb0c16285008d9b 0x1a6428245018d9a) (w 0xfbc28d45058a2e 0x141428643ef87da 0x145e1bc83e28a0b 0x14620a9c18102a5)) (q (w 0x138234cc3ed07ea 0x1ea366c4e304ea 0x77c00f46cf810a 0x28417c46d183c2) (w 0x1a6428e46d38152 0xeac28c43ef87de 0x3c406146998762 0x4400981c68dab))) (q (q (w 0x13ac1fe8518838f 0x9c36746d78c4a 0x13b41fe851a8d9f 0xfe41fa84e889db) (w 0x740f144e989da 0x146e32c82bc89db 0xbda22ac28f08a9 0x1b660508009051e)) (q (w 0xbf404480a100f5 0x6b60d684ce80f7 0x1ea18ac3150029 0x1ee14680050476) (w 0x2236dc0a5003d 0x14fc1f146dd8282 0x1b8607783a48dbf 0x42608b81110211)))) (q (q (q (w 0x1b3a088c5ad09ed 0x17c426545ad8146 0xbd42d682fa8997 0xdf407683a48b5b) (w 0x17c6012800881db 0xec420246e38572 0x1b1e09f86c6880b 0x1b961cf81190749)) (q (w 0x1b9e1f0862b0a91 0x7340e780e90965 0x13c2074c185030e 0x3a61eb80e904f6) (w 0x19c20c2c0870bc5 0xb400441878472 0x73e0d684de839b 0x178a13dc4350cc5))) (q (q (w 0xf5e1f082fb0c76 0x1b14154801b0d9d 0x12ba154c2810b5a 0x1b5400f44af803a) (w 0x1dc19f82f88967 0x140e18585028bc7 0x32c259c0d10965 0x692065c13506f2)) (q (w 0xde4259466381ea 0x1dc0d244b38282 0x198e0a086628ce3 0x18220c9c1930749) (w 0x66c1d246098282 0x61c372801e8d9f 0x13da0c3c28d0c76 0x140c28a46d58b8a)))))))) (q (q (q (q (q (q (q (w 0x145609a83e28a07 0x1572372c26707a5 0x4541c5455d8372 0xbb407f46e98232) (w 0x188427d46eb87c2 0x7c03b82fc8c43 0x40c0e446ed851a 0x193e009864e8ddf)) (q (w 0x562378c235003d 0x6bc20346f381fe 0x1bd6187829a835f 0x69218ac3110629) (w 0x14a400446f787c2 0x244123832c8a53 0x67c17e8159062a 0x1be603c855301fe))) (q (q (w 0xbd4038822f0029 0x107237dc28d05ee 0x50c34345a38b46 0x75c0ea801e8d0f) (w 0x75e0dc854483ab 0x8d60cb823505f9 0x13e237ec23f08a9 0x127426346ff87da)) (q (w 0xa0416a86f4893b 0x131e2a2853685ab 0x126237ac0ef0029 0x1c437a449986f6) (w 0x105a37ac19f033a 0x184c365446b88d6 0x5642d546138dea 0x1b2e0a186f88b57)))) (q (q (q (w 0x9b61be814104d9 0x6941a480f3003d 0x1e40a186f90afa 0x1a8c00f457d850e) (w 0x11ca351c1430df2 0xa6a37ac37b0476 0x50c1f146f98502 0xbd42e182f88e03)) (q (w 0x45e08b819e8b87 0x30a381c1410345 0x11cc2d540c381ea 0x130c24d81b288e7) (w 0x8cc2a041b38456 0x1c1e03c80088e0b 0x1be4384c3730d89 0x150c20a46f9853a))) (q (q (w 0x1c361a686d88e17 0x133a24cc28d0931 0x8ec0c341498292 0x6b4337418786f6) (w 0x76c13680088cdf 0x13bc35884f48e1f 0x1462088c1110a06 0xba437945038a06)) (q (w 0x11ce11c84728a33 0x1b2a358c24705f9 0x77400486cb851e 0x4412985c28de7) (w 0x1c4e11c849e8e23 0x102417e824705ed 0x21c00a4409805a 0x6c27641038206))))) (q (q (q (q (w 0x1c56130823e89db 0x3b234dc30b0d35 0x3b62a282eb076a 0xbae17a861505f9) (w 0x2230ac00500b5 0x94c1de4717816e 0x1a3e0e5868e8e33 0x13c214ac4570529)) (q (w 0x214023471b84ea 0x1c5c2f9471d804e 0x4cc147828d0c92 0x55c0e381028be7) (w 0xeba081c71d02aa 0x55e26f84f7035a 0x10c20e3c09d0165 0x1c6c14a43af89da))) (q (q (w 0x860838020852b 0x1b9a0c2c1910309 0xde42de464987ba 0x184608386108b7b) (w 0x1c3a03dc07b0d15 0x37431b46e7879a 0x18de093869281bb 0x1b622cec3010b39)) (q (w 0xa6415446938152 0x14a62a485288553 0x4122c4c1350b11 0x3d42b341058026) (w 0x5d61e881748acf 0x1a8a36cc2d70ca9 0xf6407446a380f2 0x3260bc80c881d3)))) (q (q (q (w 0x5d21ecc0210c21 0xa1c2f9417583be 0xc61fb80308be7 0x5a0abc62502ad) (w 0xc3414b401784ee 0x4fc02e403f807e 0x7c069817302da 0x34e12b817f084e)) (q (w 0x4fe1fc812b08ed 0x5ce1f983f90a39 0x11de11d80f50011 0x11dc11f800701f1) (w 0xcb40d1808f0d46 0xbf4123861d0c9e 0x11de00c807705ee 0x9b2308c37b0d19))) (q (q (w 0x107c20d81cb077e 0x3fc2ab80368c4b 0x1c62289c1430a26 0x8ec1d3468d8c9e) (w 0x3cc373837b0e1f 0x8ec37646e7879a 0x50c03c86688e2f 0x75c20946698dce)) (q (w 0x2bc1af41d78822 0x77421740af861a 0x1c40d2430d869a 0x1c6e07f80f88dcf) (w 0x1bca38ec2ef0341 0x1c642b146f3869a 0x9d42cf4563877a 0x1bfe37f841a8b3f)))))) (q (q (q (q (q (w 0x32238fc4390b81 0x9d4240848308c6 0x115c2d740c9824a 0x118e38e86e088af) (w 0x7222b1c1070ac5 0x5041f141c9820e 0x1c86046804a8e3b 0x1a7617e869d05ed)) (q (w 0x9c2391c0f90341 0x92e11382250496 0x181a320c1410c81 0x68a303c00900b6) (w 0x3c1de4117822e 0x6c23b47258022 0xdac2f180b08e4f 0x6ec2a0824d0876))) (q (q (w 0x10dc18985b903ae 0x6400d87168163 0x1b2c33180088377 0x68a0ebc1bb00ee) (w 0xc5429b436b8ace 0x10ee1f685a2862b 0x3c407586fb0011 0x1c437740eb8aa6)) (q (w 0xca40d2819d01c6 0x38e00c801d0232 0x159e07586f705ed 0x165a2d1c6e70ddd) (w 0x9d424045978286 0x1b72240c4f109b6 0x14da2f1c1170d0e 0xe1a188c0130622)))) (q (q (q (w 0x1aa2132c38504ca 0xca41c1453784c2 0x7dc03b8329870e 0x175e29785d68d53) (w 0xbbc1c1855d07a5 0x187a177c54503ee 0xed420b455d82fe 0xed61f184c70abe)) (q (w 0x8cc20b819305f1 0xed41f086130766 0xbdc354853e8327 0x3921d9c3e305ea) (w 0xc92072c3eb043e 0x13ec26784db066e 0xed627784f109ea 0x3ac065819d034e))) (q (q (w 0x3441c283d30032 0xecc1f0828d0012 0x32e2ae85530326 0xc7c29780ef08c5) (w 0x64e18e85410a8a 0xbbc1c380d50dd9 0xf8c0c9853f0426 0x32e06585450dd6)) (q (w 0x22177c5530011 0xdd4177831d0bb2 0x32c1d9c37706f2 0x2ec338801e8197) (w 0x7a06cc38501b2 0x24231c26d0792 0x131e36581d70d16 0xe1c1c1811d07a5))))) (q (q (q (q (w 0x6740a786ee823b 0x19242b380eb00e2 0x241f180d907a6 0xfa408e82130a7e) (w 0x32c3658439098e 0x75c330801e81d7 0xbb42d883d2829f 0x14fc00483e301b2)) (q (w 0x1a340a7811d0426 0x3ae06586cb01d6 0x3aa176c3790011 0x32e06586cb0d82) (w 0xe12075c1f70239 0xbd2263c1150232 0x7400d828d0de2 0x159e2f680088abf))) (q (q (w 0x32c10a85530abe 0xdbc14a84ee8abf 0x13ec28084f707ea 0x48c0a1852903fe) (w 0x151437585ed07c6 0x6c2d383c7042a 0x157c17f80cb003a 0x15240e28528852b)) (q (w 0x85414a86cb0bda 0x3fc2a240cb8196 0x2403c86cb0aa6 0x32c1ef837706f2) (w 0x5042e7851a8197 0x47214ac3e30bd2 0x1b0414a45298b9e 0xa56143855305ee)))) (q (q (q (w 0x18142ec81410a51 0x1b02294c31d0326 0xc7429483750bb2 0x87416982b48a53) (w 0x32c14a82870a52 0x1a0437480f88a53 0x173c0fe8247065a 0x1c742afc64f0012)) (q (w 0x71414a868d029e 0xa1c29486cb0d82 0x16ec02d414f8196 0x87430c82bd0abe) (w 0x714360814f0036 0xa5429486cb0d1a 0xbba065c0cb050e 0x145a0a7c37706f2))) (q (q (w 0x7dc00441c58282 0xbd417b80770652 0x17c05a80aa852b 0x175c07540b58cb6) (w 0xa540cb831f05fa 0x3ae004828d07c6 0x3ac14ac28f0e01 0x105c29c81a281d7)) (q (w 0x5040c680ed01ea 0xe3c24e85e481db 0xfd41d5836f031b 0x63218fc4f70782) (w 0xc7c27d418d87ea 0x150418e82f90456 0x3b40e580bb0346 0x32c07581410a2e))))))) (q (q (q (q (q (q (w 0xc7e08f83d2863b 0xe142b880770639 0x50428b80ed063e 0x3ae1d980cb01d6) (w 0x23c0a181170d45 0x91c11d832d0012 0x145417b82fd0c3a 0x15c42b5838481db)) (q (w 0xa3c076431d8652 0x3b603b81bb0012 0x1c9c17e81f70a7d 0x4742a480770a2a) (w 0x3ac065831d01da 0xe3e28a847681db 0xa1c11980990769 0x841d24233834e))) (q (q (w 0x3d40d182330da6 0xc7403b81d50282 0x75418f85e083ab 0x504075831d071e) (w 0x1762075c0cb01da 0x53c03c80ed8d62 0x3ac1ee83750d82 0xf8c11a800881d7)) (q (w 0x32c0758549052a 0x79c06d8264829f 0x53c075801d0036 0x35c1c4414f8196) (w 0x6c06581d583ce 0xbf412e8261003a 0xde41bb800900f2 0x32e075814f07ba)))) (q (q (q (w 0xcb407c80910d0d 0x4430d40eb8c9e 0x53e30e85cb01f3 0x3b603c80ed0aa5) (w 0x8ec00f83c9093d 0x8ce18e86cb0012 0x6ec004804b0d45 0x145400782330032)) (q (w 0x2c42a48311062a 0x8ce0e2804b8196 0xdaa0ebc1d708c5 0x2c40eb831d00ee) (w 0x183a11ac0f50282 0x107426184b70762 0x13e427d83ed0623 0x69c11a83bf0396))) (q (q (w 0x8cc18e80770346 0x12c0eb80f50282 0x22025c0cb0162 0x47407681d78426) (w 0x38a119c04b0a92 0x44c315831f01c2 0x504068838507a6 0xb6c1f580b10302)) (q (w 0x12e06582330096 0x2e41c2831f0339 0xfaa05bc141016e 0x2e616d822701be) (w 0x2410c838304b6 0x99429b82fd00f2 0x386065804b0a92 0x12c071c0d104c9))))) (q (q (q (q (w 0x128426e404b81c2 0xfaa070c50d09ae 0xe240b483e906ce 0xbf40f3826104ba) (w 0x2403c86cb0aa6 0xddc1ee801b003a 0x32c058804b06f2 0x2c407680088163)) (q (w 0xdd41bc837707ba 0x99c1c1404b8096 0x1722058c04b04c6 0x165c0eb40cb86c2) (w 0xc74194801f098e 0x44e058804b067e 0x14fc0ebc71b0349 0x1dc0548213044f))) (q (q (w 0x8ce058804b003e 0x131c18e85970b9d 0x4741198019095e 0x8ce08980b10096) (w 0x11f425f86ff0a09 0x13ea11ac4bb096a 0x13e411a859907da 0x126431d81ff05fe)) (q (w 0x8d61a4832f0476 0x96e05380a90a25 0xe7c1df82130469 0x2411d863b0d1a) (w 0x1454025807704b6 0x173a11ac2330226 0xd6c194831d0afa 0x2c40258233046a)))) (q (q (q (w 0x173c19441138226 0x158c2f1423586b6 0x3cc1d382f30476 0x2da12dc6610792) (w 0x12cc078825b0b46 0x2de0a0831d003e 0x2a433183d301b1 0x2dc00c807704b7)) (q (w 0x12c28a81130282 0x44e2a480b78162 0x7c078831d0349 0xc561e9838485e7) (w 0x2a40d286630176 0xbc408982f30032 0x2c402580b707c2 0x16e40c282fa816f))) (q (q (w 0xca421b831303ee 0xa540258009046a 0x64c2c2411387c6 0x1dc05480090466) (w 0xa54058804b0226 0x2de14a8547016e 0xbc4179801904b5 0x2c405b81410a2e)) (q (w 0x6411340b18096 0x8fc0c080f8816f 0x7c03c8455022e 0xf9c1f584370012) (w 0xde41bb83df05b6 0x2c4065833b06ea 0x165c00440cb8096 0x165a089c6e50232)))))) (q (q (q (q (q (w 0x7c1c48009022a 0xc7c1c441138226 0x75a089c1130ae2 0x99c004807903aa) (w 0xf7c0258113003a 0x2c41ba837906ee 0xfac0a887208227 0xacc1578117006e)) (q (w 0x2400f835b00f2 0x12c065811304c6 0xde41bb83df07ba 0x79c0eb40cb8162) (w 0x3e430e86fc8227 0x1dc05480b68233 0xddc1bc83750196 0x156a025c04b0162))) (q (q (w 0x9ec19e84350ab2 0x8641c140b18096 0x1aac00f40cb879e 0x1afc00480cb063a) (w 0xde407141518096 0x5460a8801f01c7 0x3aa0c2c1db0d55 0xf3c11c822d0a66)) (q (w 0x1e42a9801f05fa 0x12c0c28003051e 0x2c4025818502a2 0x2410984a881d7) (w 0xd2c00f815187a2 0x3620c9c04b01d6 0x50400f855b07a2 0x60407240d986f2)))) (q (q (q (w 0x142c281859e83ab 0x7560ea83888433 0x10cc08781150232 0x76c33486b70b2e) (w 0x1e400f811707a2 0x3640c980050286 0x12c075834b0162 0x53c32787228163)) (q (w 0x75c146813505ee 0xd3400c801b0de6 0x2d206cc07703ba 0xa1c0a780bb036a) (w 0x50428b819f034a 0x9ec21986cb01b2 0x77403b830d0d5a 0x12c058801b069a))) (q (q (w 0x2d61e483a68163 0x63205dc48109dd 0x36627b863506de 0x3ae29b81f70651) (w 0x99410a826f0171 0x5fc23086028173 0xf1c389410f81ae 0x4661e48684822b)) (q (w 0x5120a7c4bb02ad 0x1a74002800703f6 0x78c21480a105fa 0x137c31b84ce828b) (w 0x64e16c8576831b 0x11cc17e837b0e0d 0xa041a583cb0472 0x4f609e851683f7))))) (q (q (q (q (w 0xeba113c37707c5 0x7dc254422d879e 0x28434e82fd0467 0x153c38b42358862) (w 0x19a40a181fb0012 0x7ee140854d0c82 0x8fc34e80110c59 0x1b1414d425b85d6)) (q (w 0x5440a180790a32 0xd2c1a68427003e 0xa040e282d907ce 0x84c110414383f6) (w 0xa6c18b800904e2 0x80c00442218502 0xa0407682218442 0x89414c803681db))) (q (q (w 0x2406f807900c2 0x6c425483df05de 0xf3c10a831b0b4e 0x50c0c280ed0036) (w 0x161c14081c503f6 0x1e616c83e7086a 0xe40c0818d09f1 0x5dc16c8281053e)) (q (w 0x50e342801e81db 0x1aec0a183df04a9 0x3b4154829d05d2 0xb6414085870d32) (w 0x145c05e83848287 0x80c0a1800906f2 0xd2c1a6842301da 0x10cc34c80790b0e)))) (q (q (q (w 0x50e14082d907ce 0x121423682ab01d1 0xdbc01d84b5089e 0x55c0d6818d029e) (w 0x13e426d84f7099e 0x82c26f84f509e2 0x2f40918137070e 0x8841bc8517027a)) (q (w 0x1a7403386d702ee 0xaa414e82ff0406 0xa042c3869901da 0x52426f403b85b2) (w 0x4240a780c508ca 0x64c1db81c309f2 0xec03a801f0d56 0x1a7414e82ff02b2))) (q (q (w 0x5dc07682030552 0x1a6403c84350b0e 0xa0416c83e70866 0x5a4218403b8286) (w 0xec1e7822d0636 0xee03c85870286 0xb1402881650975 0x13d427884db0cde)) (q (w 0x72c27c83b109be 0x129414e82e70d5a 0x59c05e80090052 0x15341c183850426) (w 0x1e401d8375078a 0x10d4140858702ee 0xa616c83e70866 0xa601483470595))))))))) (q (q (q (q (q (q (q (q (w 0x8d201dc3770195 0xeec0e040758036 0x2f62fc841680f3 0xe12062c36d07c5) (w 0x32e06a815106f2 0x3a612e81f70d39 0xbf2076c3fd09ed 0x35c18d40e981d2)) (q (w 0x1ab41ba831c8213 0x104209ec019003a 0x1af203cc41500f2 0x13620a1c17d0266) (w 0x138c19780d30192 0x132c2df84f08193 0xe14105836d01a6 0xf4419780d50cda))) (q (q (w 0x139c16084e281a7 0x5261b784b081ab 0x32627380c90999 0x3241fe850101a5) (w 0x12c2064c4f709de 0x86427884db04ea 0x40c06280370072 0x10cc14781390416)) (q (w 0x6042e080cb0cda 0x13bc26f862307a2 0xd3406485010286 0xcbc05883470696) (w 0xd2c18e40c58052 0x462064c375069a 0xa427740cb86ea 0x19ec21984f881a7)))) (q (q (q (w 0x120a064c0c50192 0xca4105864706fe 0x13d426d830b0256 0x34c26f83f304ea) (w 0xd34062866906ea 0x13c4064832f0696 0xf3431c40c9868e 0xb04278410386ea)) (q (w 0x34c08180c909ea 0xd2c00f8347018a 0x12142d940c5869a 0x136406a81110976) (w 0x138436684e309d6 0x4ac34d84f08193 0x13bc069c4f909b6 0xdb410584f50192))) (q (q (w 0x1b5c0ef831d0712 0x6405885330d32 0xf4406286ab0236 0x31409e801d0052) (w 0x35614386448193 0x1522064c0c50192 0x1d603a83dd0bc2 0x40e35681e1003d)) (q (w 0x29405080e90ae9 0xc02d4111850e 0x46e03b869c80b7 0x13dc2a8836f07b5) (w 0x4ac1f4817709e2 0x72c26f84db01da 0x78405080e904e6 0x14cc1e285690222))))) (q (q (q (q (w 0x2c40628433085e 0x32400f40e98052 0x3b606284330ab2 0x2c406485c10289) (w 0xa429983c50ab2 0x10cc21780ed03c2 0xa3c2b340ed818a 0x3a607480ed051a)) (q (w 0x31421883cf003d 0x42400f40ed8192 0x2c406481e30213 0x34a076c0ed0052) (w 0x13d427b84df06de 0x31403a40d38dae 0x34c277407581da 0x44629086c681a7))) (q (q (w 0x1a72095c377021d 0x444095825b0d42 0x2c406280d30036 0x3a434c80ed0052) (w 0x34a03ac075084a 0x3a434c80290162 0x1d41ee83e1021e 0x78434c80d280eb)) (q (w 0x2c40628075085e 0x35407680e90052 0x1c4408a4075818a 0x40c0f082390c32) (w 0xe82069c3750d5a 0x356327868d01ee 0xe1406a80d10e19 0x34c0f1807b06ea)))) (q (q (q (w 0x1d435683c501d2 0xa405880c9018a 0x1d621a86508053 0x85c08e40298052) (w 0x141a03dc029068a 0xd6a062c27704ea 0x7f2064c3550052 0x322069c3df07c2)) (q (w 0x14dc11f40d5814e 0x3b61ba810e81d3 0x18a2081c0210641 0xd641dc826701be) (w 0xb2c01280550c9a 0x19ca012c6830ade 0x137a08ac051058a 0x5fc012412b83da))) (q (q (w 0x15ec219843707d6 0x10e42bd4025859a 0x67a0a1c025027b 0xada0a2c0ff0aae) (w 0x15614580550c7a 0x137a0a7c0c509fd 0x31427e41518c42 0x28433540c5829e)) (q (w 0x183a0a7c1a3033a 0x145c35f41578752 0x7420b2c13507c6 0x3520b3c4c508d2) (w 0xbdc17d82b104be 0x4dc28b418582e2 0x6b616b8652831b 0x5e1fb80170835)))))) (q (q (q (q (q (w 0x6c615980a70651 0x70614f824f0bdd 0x70e15383390bcd 0x18320e2c52f082d) (w 0xe409441e38762 0x11d422041ed852e 0x9dc0f68479097e 0x13bc2798301058e)) (q (w 0x13da0f6c1350162 0x13c20fdc5c506ea 0x5f42c341fd804a 0x1314242811509b6) (w 0xd41418008842b 0x72c1f186250b06 0x171420f81fb09ee 0xd621984fb026a))) (q (q (w 0xfdc01a821503f9 0x10cc27d81ed0666 0xd60db843709ea 0x6040aa804302c9) (w 0x13ec0f681350502 0x6dc21b84f50866 0x55401a84f282ab 0x23e0478128806b)) (q (w 0x4d433e8101002a 0x6dc209841504a6 0x162401381048203 0xc04785fd002a) (w 0x104c20a8253026a 0xc64025408f836e 0x23c0808029020b 0xd601a81b7082a)))) (q (q (q (w 0xa6a047c01d03cd 0x99c217410184a2 0x107a0aac4ed085a 0xa9a086c41b021a) (w 0xd7c222848700c6 0x13c419b84ef0602 0xd407b83a680c7 0x16bc16f84cf0456)) (q (w 0x191c241847b0916 0xe141c184f90416 0xf5413586a701f6 0x4340fd83bf0c6a) (w 0x18c25e84c90836 0x1674057835f015a 0xfdc2788275066e 0x133a031c4ef0602))) (q (q (w 0xa9c05d841f0d1e 0x11f424284bf0b5e 0xc0403184950926 0x13bc13a833707ee) (w 0x17bc058406389e2 0x13e432a840f06b2 0x7408b81a70b6a 0x12dc0e884df0226)) (q (w 0x106c26284c308d2 0x13402b802d09b6 0x1b8c15c817700aa 0x1914169832f07d6) (w 0xf7c1ee84190af2 0xfd41bc83770012 0x15610b837509ee 0x2b60ef81e10211))))) (q (q (q (q (w 0x2be27d802909e5 0xa9a048c0910655 0x57a07bc6750ae6 0x85c1df8387019e) (w 0x1b2417d40fb8b1e 0x19b400f41098b5a 0x4361a78351042e 0x4de09b81390011)) (q (w 0xf4a0afc4e50835 0xad20b2c38504ca 0xd040d8c2b90362 0x6de1bb821b056a) (w 0x78618286570c19 0x18ca0f6c0f50e05 0x22032c2c300ca 0xccc27a40418082))) (q (q (w 0x134c223850883fb 0x2c427d84f300c6 0x19ec05485a680c7 0xf1421580cb06ea) (w 0x37c2d482228197 0x156413182590076 0x7740ed801f0636 0x15041dd841283b7)) (q (w 0x84c1f0820d064e 0x25c05b81d706ee 0x504148851683af 0xf3c06480a303ae) (w 0x76c216842f0d6e 0xafc2bc80630196 0xd417f83e907ce 0x18e27780b1012e)))) (q (q (q (w 0x18e031825709b5 0x13c4267854b09b5 0x67405081e68197 0x157426d41d78346) (w 0x76c0ae80ca83b7 0x8a0aec6750396 0x17d424482df03d6 0x11f4242848b007e)) (q (w 0x60c0ae84c50986 0x13cc27a84f107ee 0x13ec26784ef0a1e 0xd417f80c50a02) (w 0x2c404b80630866 0x7ec1df858e8047 0x16bc23c84bf0836 0x13ec321827707ee))) (q (q (w 0x18c01184ef0866 0x13cc05882ff012e 0xd426784f50162 0x752011c0b1012e) (w 0x3340f28121023e 0x5ec06b8689014a 0x79201fc1330b1a 0x2204bc01b003a)) (q (w 0x8f20aec28b0512 0x5ee1d083a70492 0xf741d082610749 0x10742d0866e83ab) (w 0x79609a81a283b7 0x10e2047c01b011d 0xfa41f581eb85b6 0x195c20141fb82fe))))))) (q (q (q (q (q (q (w 0x45c05f853c841b 0x99c0d840bf8bc6 0x6c616982170c8a 0x52201bc0370011) (w 0x5e4267414984f2 0x8660bf85d0842b 0xad415c80a70c0d 0x1744169821102fe)) (q (w 0x8461448007000a 0x886368821d0b79 0x8961f083dd021d 0x8b627983fb09ed) (w 0x2c411ac2810df1 0xfbc2748105006a 0x2c416c822d0052 0x416116802909d2))) (q (q (w 0xb6418c80350469 0x16b40d98696845b 0x414034866509e2 0x13d427b83190502) (w 0xa427d8635086e 0x18c2034c22d0982 0x1a611680690552 0x1c5400c86c101d5)) (q (w 0x3a2075c26107a6 0x3a6075823305da 0x147a075c0290492 0x2409b81b38302) (w 0x4411785f9008e 0x12c075841701d2 0x170a074c0690052 0x660148019095e)))) (q (q (q (w 0x3ae004828d044d 0x89e00883bb08d5 0x11c1eb81b301d5 0x1a4014804b044e) (w 0x34418a404781d2 0xf8c00c854901c6 0xa402583d70c0a 0x10dc36080e900d2)) (q (w 0x1a4025804700f2 0x1b942f040e38052 0xa1c14684af0012 0x105c04382f905f6) (w 0x1e421b80e30776 0x3a4014804b008e 0x1e2023c0690d82 0x1a4014804b0b82))) (q (q (w 0x2f612480bc80f3 0x38e03480290769 0x105c1d480d909f5 0x35c0a880e3034e) (w 0xbdc01682bd0712 0x1c5411f825f04ba 0xa3c002822b017a 0xa4034804b008e)) (q (w 0x13ba05ec079086e 0x1b54262845104ea 0x36626584fb09e2 0x10f416980df0495) (w 0x3641a285d1042e 0x1a4014804b020a 0x10f206cc36d065e 0x5bc2c940dd81ba))))) (q (q (q (q (w 0xa406e80190bee 0xb403783e301b2 0xbec31d82f50066 0x1a4014804b017a) (w 0x1e421b8047051e 0x158434985948033 0x15da019c0290afe 0x5f4019802d030a)) (q (w 0x1400180290096 0x199c27b402d851e 0x137c30084da8067 0x1be01984c308de) (w 0x121417b832f0175 0x17441478033098a 0xb40a884fb0302 0x11c00c8005026e))) (q (q (w 0x1a40258079086e 0x69c09440338052 0xcc033802700de 0x4dc016815109f6) (w 0x1403c84370032 0x1a4014804b008e 0x13c413a84568033 0x15403d8644805b)) (q (w 0x18d41b7802d050e 0x13dc27784f5099e 0x6418982ff020a 0xa427d402d80d2) (w 0x25c06a84088067 0x1b0430181710432 0x132c087817f044a 0x12c019802d0246)))) (q (q (q (w 0x6418980690052 0x56c09c86c2805b 0x6f4066818102a6 0x1a400c8545005a) (w 0x170401481eb0033 0xb6c2bb402d8aee 0x5440ed84de808f 0x1a621c857880ab)) (q (w 0x1a6427c863500a9 0x6408281fb09f6 0xb601680290096 0x1c22025c1b10b1d) (w 0x10e40d682d5061e 0xf9c00c85770052 0x85426d4055805a 0x15616c805480df))) (q (q (w 0x2a418e4079805a 0x105419185fc80f7 0x7c1e385a6812f 0x5cc25684ea817b) (w 0x2f608c80bc819b 0x13c205ac6e90169 0x12ac00440d58672 0xbc02f40d9894a)) (q (w 0x13cc13b84ee805f 0x37604e809280bf 0x1f202ec00300b9 0x1403e40038006) (w 0x16002804880fb 0x22013c0270011 0xac0044049850a 0x15e02b80088057)))))) (q (q (q (q (q (w 0x22039c0730011 0x10c004406d80da 0x10e14180488013 0x6da024c2810be5) (w 0x57437140e38512 0x1ce03980b681d3 0xfa05bc3e10211 0x10c1f1403f8d76)) (q (w 0xddc1bc85f081d7 0x46616985768213 0x40e04b8103037d 0x2209cc11101d9) (w 0x29402e400986ae 0x4cc06d816d0ac2 0x27c03e405d82fa 0x27c001407d839a))) (q (q (w 0x86c363407d80fa 0xf74291815c813f 0x16420a9c2b901b7 0xddc1c5415b8b9a) (w 0x15e2de805702d6 0x113a0b5c373053d 0xc1413c81e1071a 0x47e08f86da82db)) (q (w 0x1b7a0b7c08d0341 0x114074417386ea 0xc140d7404587ca 0xcc419b80ae81d3) (w 0x6161f0829a815f 0x7a0d7c0770aa9 0x45c17b82fb04be 0xd0c30a41af835e)))) (q (q (q (w 0xb44144869f0572 0x6ce31a84fa8363 0xb2c08483630591 0x19120dbc58f0ade) (w 0x6f60d983bf021a 0xefc0de83dd0b1d 0x6fe1318532837b 0xe220edc3ad0c15)) (q (w 0xfa400f816904c6 0x14c421981df0152 0x9e427841698a66 0x121400082a483bf) (w 0x78425d812f025a 0x6198860d02da 0x1ee299807b0a61 0x88c031865d0411))) (q (q (w 0xec12c80df02aa 0xfa406482630636 0x14c421982d90152 0x13e40d985330bb6) (w 0x13e201dc3bf037a 0xefc01d81b302d2 0x613c80008077 0x2b40bf81110c05)) (q (w 0x13cc00084f680c7 0x13d408282c50762 0x18c26d803b0052 0x6f4278863509f6) (w 0x1d433c851c8003 0x6ca01dc6350002 0x75a000c00100ea 0x18e0ce814f0cbe))))) (q (q (q (q (w 0x8f2056c33909e5 0x3261d083a504c2 0x36407a853b03d9 0x28400140df826a) (w 0x12e13f804a825b 0x33206ac0d509e5 0x106a066c5110162 0x2b405d412f81aa)) (q (w 0x1c140d740ad89e2 0x5562a4870705f6 0x5a6003837d0191 0x25a0b6c70b0821) (w 0x16a04bc16d0d6a 0x16e165856f014e 0x191a053c3e5053d 0x10120d9c2df03de))) (q (q (w 0x59c25c41bd896e 0x8ec29f416782f2 0x75e19f82f682f3 0x2a0f0c2030535) (w 0x4ec076400b8892 0xe0c0df807a81db 0x4bc058812a80f7 0x85c06d82ce8257)) (q (w 0x1f603e82b8837f 0x7ae1bb83790d49 0x5a205ec3750179 0x13c20f7c131048e) (w 0x6ba0fdc4f5015e 0x1c1c17d41af8502 0x3041f142098a92 0x46c05481a500e6)))) (q (q (q (w 0x14fc03b801b0502 0x1cc140854c80e7 0x41c22c40738a7e 0x18ec0ac80ef0dc2) (w 0xa040dd823b06f6 0xd6202ac05500e6 0xf7414e407388b2 0xcd40bc81ae80ef)) (q (w 0xa0418c81c500e2 0x1594211866c80e3 0x5ea054c2170bbe 0x56c0e840c1811e) (w 0xb609c802c8237 0x4e61df85a50075 0x171c14b8201002d 0x120c242847b098a))) (q (q (w 0x56e33c84f8802f 0xcbc02685dd0841 0x1d427d869f0572 0x7ec065417985a2) (w 0x51e0a384f50616 0x6be200871f099d 0x6bc0a3840100d1 0x128c27841478432)) (q (w 0x12ec25e849706be 0x100421c858b0bd6 0xc2c27d814703f6 0x128c25d414789ea) (w 0x14040fd84f106be 0xc2c25e84970526 0x78c27941af89ea 0x13d40a381af0052)))))))) (q (q (q (q (q (q (q (w 0x57402b82bc835f 0x15e3688221043a 0x57433b809f0579 0x1b4400f85ff03b2) (w 0x1661e783d100b2 0x6bc02c80570861 0x5d42264057828e 0x15e0a381af00ae)) (q (w 0x36c15a84230219 0x1662bc82d3042e 0x121405d409f828e 0x13d418585990976) (w 0x15c01484f307e2 0x51c149809f03f6 0x13c413485b680af 0x27e149850106ba))) (q (q (w 0x45a086c22b0261 0x185c00f845f01f2 0xd041a1853f07c6 0x38c06d865906ca) (w 0x85c0a981bf0b26 0x15c02382db0af2 0x722023c4010526 0x164c05640e38e4a)) (q (w 0x15c03a84fb0526 0x13ec2f584bb090a 0x11c05884f3060e 0xa4c02b807505b6) (w 0xec40378442808f 0x100414980cd0b26 0x49c01e805700ea 0x15dc02381cf09be)))) (q (q (q (w 0x15dc267805705b6 0x682023c05705b6 0x5a202bc31d098e 0x2b607a860901f2) (w 0x7a066c1330a99 0x11c431381f1016a 0x2d611d83750d16 0xc64038840d030d)) (q (w 0x2d605b80b480e3 0xc64038853f02a9 0x10400a4071812e 0x10c14d829d040e) (w 0x12fc20f80e08083 0x2de25d84b508d2 0x102061c1410185 0xa020c04303c2))) (q (q (w 0x182433180a3010e 0x166c07785fa8147 0x1a42070c0970816 0x17ec02040f986fa) (w 0xc609280308083 0x27a0a0c3e50541 0x121424b85c703fe 0x19fc26284c908fa)) (q (w 0x27e18082930a02 0x5c402681c309e1 0xfdc10c850102fe 0x4ec0ad84f30526) (w 0x3dc27e80470076 0x1a540e5804d09f6 0x35c2ae8171057e 0x4ec07682190b26))))) (q (q (q (q (w 0xee0bf80b109e6 0xdec1cb806d0345 0x3b6105813881af 0x1ee1ba83c500f5) (w 0x13d204fc09f09e1 0xdf406140f78c1a 0x90422d844a8187 0xd7c1ae8081012a)) (q (w 0xb7c17084970386 0xfdc33f84c90922 0xea040c33304f2 0x724056403b8d76) (w 0x107c09e81fa812b 0x69c20384b5097e 0xc3c0ac86f5017e 0x1c427c83ed05fe))) (q (q (w 0xa427d82810c82 0xbec11d817280e3 0xec0f3866b00e2 0xa0402a80290396) (w 0x91c12282a080e3 0x2b61ce81e50132 0x26205fc4530cd5 0x4ee0f283a30d66)) (q (w 0x2fc09d818b0251 0x2401b80a5015a 0x12ac01d86410a2a 0x55c27c4009826a) (w 0x77418884fa806f 0x6d406f83bf017e 0xf7402181ed034e 0xfc40e5803b0012)))) (q (q (q (w 0x1c4279803509f2 0x29616681c08013 0x5ca030c04300c2 0x10cc04b40ad8086) (w 0x13c4074808081bf 0xe8418284cf077e 0x2dc07b83a909ea 0x60c15f82d703f6)) (q (w 0xec27d84f907e2 0x9e419c820c816f 0x8ac1f884f10762 0x2dc0c282ff09e6) (w 0x7cc11b855b09f6 0x2403884f30396 0x2b4255819506f6 0xbfc0f040e989f2))) (q (q (w 0x77427d80b70876 0xe941df80bf0752 0xec27c80e9074e 0x2403884f30396) (w 0x12ac0ca837b0086 0x13c21f40b7815a 0x31c0a680fd001a 0x58426783030296)) (q (w 0x24c01c806f09ea 0x77c16f400d80fe 0x204278404f8456 0x1fc15f804080ff) (w 0x3f402783a7077e 0x34267814b029a 0x24c01c806f09ea 0x136c0c181c5001e)))))) (q (q (q (q (q (w 0x12ac091837b03d2 0x122c262846908ca 0xec1fb841f0986 0x3636c80df09f6) (w 0xbfc205804f0749 0x130c24581c7001a 0x143c27d83f7083e 0x2dc36c809701be)) (q (w 0x2403884f30396 0x12ac0ca818906f6 0x11414f400d815a 0xe9c0f981f7094e) (w 0x34166856d017e 0x2b4255837b032a 0x36004803b0086 0x3e07a802103dd))) (q (q (w 0x7b42a1800901c5 0xb641144009801a 0x17b406880e50186 0x4c12282430242) (w 0x3d400481690262 0x1c92004c071001a 0x2fc0bd808f01be 0x4406480a10076)) (q (w 0x65c255837d025a 0x240cc86410502 0xe61ba80ea801b 0x260048197001a) (w 0xa8414f82d70655 0xdd436f86af03ea 0x36004826d0086 0x2413680430c5d)))) (q (q (q (w 0x104340800c8083 0x91c1d1400d8012 0x36020800d04a6 0x14fc1f2837302dd) (w 0x1060068009026a 0x11625580270349 0x24136800d0082 0x12ac38381a4801b)) (q (w 0xf7c387853e8083 0x24136800d0082 0x8240cd8610801b 0x56400f825f0a56) (w 0x3cc07780550b56 0x2413680388083 0x13e10180d28073 0xe6401c853f041e))) (q (q (w 0x13c29f4055801a 0x13e00683990072 0x1c600680ef0e31 0xa841f280110779) (w 0x9b4077804300e2 0x7c400681350012 0x4601c853f009e 0xa84045802f0155)) (q (w 0x14c4070852f06a6 0x13c0f880110db2 0x10c01d8055003e 0x24136804101e6) (w 0x66c0c7853f07be 0xe7a008c00d0072 0x14fc1ef80110466 0x129c00a40118072))))) (q (q (q (q (w 0xbe1cf85250462 0x129a027c2530201 0x13c00a80558406 0x14fc00882cd005e) (w 0x34077803907be 0x36004826d0086 0x1b7c0d0820302d5 0xe4c1ca83d90a2a)) (q (w 0x9fc166800d0012 0x14d40fb807c8023 0x6841ef853f0dc2 0x5ca017c0ef033a) (w 0x4401781910956 0xe6004827f059a 0x14d40fb81b10655 0x3fc1ef853f0dc2))) (q (q (w 0x3bc009803b0072 0xb34008802f0372 0x1b82009c00904fe 0xbe1ef853f03e6) (w 0x4c14d85ef008a 0x1904166800901de 0x1b3a009c01104fe 0x9c255837b0462)) (q (w 0xe609a83e4804f 0x5405280458956 0x1b7a027c27f0026 0x13c038c53f0736) (w 0x4c00a80a5004e 0x9fc320800d0012 0xb3402a40118022 0x1b4038401384fe)))) (q (q (q (w 0x9fc32080110026 0x1c2008c00d0012 0xb64004800d00aa 0x9e02085348027) (w 0x3403880130089 0xbc00a40418012 0xb6414f4015840a 0x12ac0098041002a)) (q (w 0x4e004800d00e2 0x56150808d07c9 0x150c00a82050779 0xe540d081070042) (w 0x1c425581350026 0xf92009c00d0012 0x4c10182a1010a 0xca00ac4ab026a))) (q (q (w 0xbfc0fd832b0ba6 0x1a0401c402189f2 0x4c255819b002a 0x3542e9402f8012) (w 0x8403a81ad09f6 0x14bc01784f905fe 0xea400a868104a6 0x4400683bf0012)) (q (w 0x5600984ab0336 0x7cc09a82d7014d 0x66c1bd8015074a 0x106a010c0130956) (w 0x143c1fb82e30106 0xbfc19580df09f6 0x13cc008800d077e 0x4d403380210282))))))) (q (q (q (q (q (q (w 0x8c41158641004e 0xdec00a83a503e6 0x8600984ab0336 0x7cc010868104f9) (w 0xdec0cd8015074a 0x5cc00980090956 0x182404380948027 0x90c09840158cc6)) (q (w 0xda400a8099049a 0x3c05182d70db2 0x182404380030136 0x4c02186630502) (w 0xf1421c40038012 0xb92007c003001a 0x12dc2458037021a 0x10bc27d86ff0986))) (q (q (w 0x9cc00683bf001e 0x182403381a70146 0xfc400480430cc6 0x7ec009828109e6) (w 0x3e001801109f2 0x4bc115863f0985 0x13ec325813107ee 0xc00780df0a5e)) (q (w 0x1824331808700ce 0x9cc14084f30086 0x341df80110026 0xb4c15d40038012) (w 0x19c3318381023e 0x1894261848b05ca 0x75407c829104e6 0xfdc098822b0c82)))) (q (q (q (w 0x7bc208843309f6 0xc05884f301ea 0x104421984fb03fa 0x2c407a84f303de) (w 0x2fc06040098006 0x224035816d0866 0x150c297860903da 0x1c1be80f50012)) (q (w 0x1e00180b10076 0x2cc002c0050125 0x1604e80048013 0xdc2004c1970012) (w 0x13d4293847f00a6 0xf0c0e984ef09e2 0x1144261812b083e 0xb94247848b090a))) (q (q (w 0x7c062850f0216 0x684033806b0a36 0x7dc1f181230012 0x1cc1d3822b03f2) (w 0x14bc2a1803502f6 0xfdc01d84db0816 0x2c4279843309f6 0x84c1c140098006)) (q (w 0x67c01580dc801b 0x1ac006853f0dbe 0x1c00480f3003e 0x26205852f0a86) (w 0x67a007c3df01ad 0x24047800d00da 0x14bc00784330076 0x53a004c0070a86))))) (q (q (q (q (w 0x150c01d8009072a 0x140d040098866 0x14bc1e4801f00d6 0xf1c1ca840b0a86) (w 0xc01a80090a7e 0x3c004853f001a 0x1600385430a5e 0x5b2004c3cb0ab5)) (q (w 0x1600180050046 0x14cc2198009085d 0xc058832f0a1e 0x13bc06584f48013) (w 0x2400180350076 0x13bc18084f48013 0x2c400484f3001b 0x17541f140098006))) (q (q (w 0x5cc2a0837b0462 0x24003815d000a 0x1c0118416800f 0x13ba002c003000a) (w 0x13e4001c0470006 0x11c2774005800a 0xc0ad400789f2 0xdbc22b4003800a)) (q (w 0x13dc27a800d024a 0x13cc13b8105099e 0xc01a815b0162 0x11c27c803b09b6) (w 0x2622e800589de 0x1214279811509e1 0x4bc26284f5001f 0xc0008019020a)))) (q (q (q (w 0xec26d843309f6 0x1436c80250012 0x3c02885088013 0x133c2348163001f) (w 0xec407b84bb00de 0xec26d84f909e6 0x82c00782ac8023 0x9e4228836d070e)) (q (w 0x12140fd812509e2 0x3dc00880cf0976 0xc08284f30762 0xec26d800909f2) (w 0x134c08a84d0801f 0x3dc25d8485001e 0x2427c84f30762 0xc03c803b09b6))) (q (q (w 0x460018078801f 0x15a009c0b9003d 0xab2009c013003a 0x6c08e820b00a2) (w 0x13c413c83390026 0xb5c26d829d06e6 0xbfc262848509e6 0xec430781a70b32)) (q (w 0x130c25b800909f2 0x40828011025e 0x1d427d8003000a 0x592009c03b001e) (w 0x10c03180d101e2 0x183c0d3801307c2 0x12dc00484f90762 0x414008812f0986)))))) (q (q (q (q (w 0x13ec00180050002 0x4e01d800f00ea 0x39c018839109a9 0x51427881a30396) (w 0xdb41ef807706e6 0x183c17f81a70026 0x13e426d83b10b32 0x12dc27982d70012)) (q (w 0x4409784c30936 0xc0028001020a 0xec007807509f6 0x3c054857a801f) (w 0xd8c0484011800a 0x18408985ef022e 0x7ac03c8109039a 0xb2c2b7821107be))) (q (q (w 0x15ec008804b00b6 0xc01d8009001e 0xe0028193000a 0x19d426284690aa1) (w 0x75c05e400589e6 0x194c187807906e6 0x5dc00282d70502 0xfac26d81510996)) (q (w 0x1d427d80030d76 0x1616b857705ae 0x5e2004c2d70aed 0x13c410b81b7077e) (w 0x132c0bb83e70d72 0x1aec1f584db02a2 0x137c0ad83f300ea 0x1400482d70006)))) (q (q (q (w 0x160ad804709de 0x52427b400989ea 0x76c27c400f89b6 0x13dc33f84fb0866) (w 0x12dc26285c10002 0x243398483090a 0xc26f84f307fe 0x402884da8003)) (q (w 0xb14000804d0b1a 0x17406c40018012 0x41ba82a30266 0x4e24281148023) (w 0x13e418285990976 0x137c27983ff0012 0x5600884db0006 0x137c2c880130989))) (w 0x4426d80090006 0x40c21984fb09e6 0x2d2000c001002a 0x4611d82810c76)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,119861063098455),(1,187),(2,225),(3,2064596),(4,96),(5,41784394874889),(6,123159530152027),(7,70728875485687035655282747),(8,581898317464840812027478171810),(11,6957180959235652813733030173253714),(12,16980459739),(20,2089179),(22,14698578103),(31,1144016572283019445),(36,986404329220399285),(44,2089175),(47,14631469139),(50,28412966877249367196205064),(52,139654889996503),(55,12215287865),(60,1917147),(61,17114833131),(79,4543789630662952153063246913036373),(87,6510338135),(93,1540348734533451870),(98,119861130461267),(102,129206710624437),(109,14430134470),(118,8322408519),(125,559613882205818638537928925234),(135,15168102578),(136,1499315),(140,1761461),(141,38386973832960382882734102),(155,13020602547),(156,13288570991),(159,4685914399168258334775),(161,139653010874581),(168,139650460467263),(175,14094294359295969312862),(179,4685896365526483378198),(198,14094344355),(217,3858494445896480774334961771992575815461781522),(222,229256563482677),(253,15034138719),(268,1761463),(339,12618144953603694714902),(402,3468379745758248099893),(555,302086991847296073690285252658),(558,2097365),(563,69124237313667704336075293944535506994),(578,3449175),(581,3416411),(582,1878068121400131634),(613,102266796671027),(640,123159665344601),(662,1720475121737252923),(677,29319919527919615060926517),(704,17181368501),(749,17114833112),(825,12618009845614873600022),(861,1745079),(911,139654889996469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1822003,get4 s1822003 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1822003 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x4418c843908b9 0xdd40c683e3026e 0x14140800300f2 0x46a000c0010052) (w 0x5dc0be84db00a2 0x13ec004800309be 0x2405780ba8023 0x131424282a30002)) (q (w 0x5606680188027 0x5200dc0050e3d 0x4c29640158092 0xc26f801b002a) (w 0x4427d8009015e 0x176c00840138052 0x3b4152401187d6 0xa8c0028017013e))) (q (q (w 0x241808401015e 0x1ec2c0800e802b 0x2bc00a84fb0866 0x140400184df018a) (w 0x241518001000a 0x6ca007c01309e6 0x14c261813f0916 0x5c153815f09b6)) (q (w 0x4e421984fb007e 0x3c0c0821f07d2 0x31400480af0602 0x137c00984f307fe) (w 0x1428084010006 0x13bc00080110546 0x13c400080070002 0x1e26780018232)))) (q (q (q (w 0x44422b836d021d 0xffc00381270012 0xb74062800309be 0x3435d84ef0d76) (w 0x13ca003c6bb000a 0x86435d8007005a 0x17c00c8068800f 0xdb41ba8467091a)) (q (w 0x132c07d821701b6 0x1bc1fc815105a6 0xc26f84db09f6 0x360038001000a) (w 0x16400680050285 0x6ac0058064801b 0x152c01e83090352 0x120a005c051064a))) (q (w 0x10cc33984f9037a 0x59c27d802909e6 0xb1400584ef08ba 0x13c40fd806f00a2) (w 0x1c26d800d099e 0x137c00280090002 0x6 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h50 h52 h58 h59 h64 h76 h96 h114 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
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
  have u56 := (R (R (R Z4098 u32 32) u96 96) u120 120)
  have u51 := (R u56 (R u52 (R u50 Z2648 50) 52) 56)
  have u60 := (R u56 (R u52 (R u50 Z2658 50) 52) 56)
  have u36 := (R u56 (R u52 (R u50 Z2659 50) 52) 56)
  have u20 := (R u56 (R u52 (R u50 Z2660 50) 52) 56)
  have u84 := (R (R (R Z4035 u20 20) u32 32) u96 96)
  have u100 := (R (R (R Z4090 u32 32) u36 36) u96 96)
  have u115 := (R (R (R Z4096 u32 32) u51 51) u96 96)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have good : Claims4 f s1822003 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u50 Z1701 50),Z3158,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z635 6),(R u121 Z2096 121),Z3716,(R u6 Z635 6)⟩,⟨(R u70 Z1093 70),Z2330,Z4115,(R u70 Z1093 70)⟩,⟨(R u124 (R u84 Z1416 84) 124),(R u115 Z2639 115),(R u124 (R u84 Z1416 84) 124),(R u124 (R u84 Z1416 84) 124)⟩⟩,⟨⟨(R u1 Z373 1),(R (R u100 Z1846 100) u116 116),(R Z3237 u59 59),(R u1 Z373 1)⟩,⟨(R u71 Z726 71),(R Z2168 u122 122),Z3830,(R u71 Z726 71)⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),Z2372,(R (R (R Z1213 u72 72) u96 96) u120 120),(R (R (R Z1213 u72 72) u96 96) u120 120)⟩,⟨(R Z1478 u125 125),(R Z2748 u125 125),(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨Z454,(R u6 Z1909 6),Z3327,Z454⟩,⟨(R u65 Z837 65),Z2224,Z3881,(R u65 Z837 65)⟩,⟨(R u121 Z1260 121),Z2413,(R u121 Z1260 121),(R u121 Z1260 121)⟩,⟨(R Z1528 u96 96),(R u56 Z2808 56),(R Z1528 u96 96),(R Z1528 u96 96)⟩⟩,⟨⟨(R (R Z525 u67 67) u76 76),(R u71 Z2000 71),Z3563,(R (R Z525 u67 67) u76 76)⟩,⟨(R u84 Z991 84),Z2299,Z4079,(R u84 Z991 84)⟩,⟨(R Z1345 u59 59),Z2462,(R Z1345 u59 59),(R Z1345 u59 59)⟩,⟨Z1579,(R u121 Z2944 121),Z1579,Z1579⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1744 u66 66) u114 114),(R Z3183 u58 58),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z668 70),(R u121 Z2104 121),Z3724,(R u70 Z668 70)⟩,⟨Z1105,Z2340,Z4124,Z1105⟩,⟨Z1455,(R (R (R u115 Z2645 115) u116 116) u123 123),Z1455,Z1455⟩⟩,⟨⟨(R u65 Z402 65),(R (R u100 Z1851 100) u116 116),Z3257,(R u65 Z402 65)⟩,⟨(R u71 Z732 71),(R Z2194 u59 59),Z3840,(R u71 Z732 71)⟩,⟨(R u57 Z1225 57),Z2378,(R u57 Z1225 57),(R u57 Z1225 57)⟩,⟨Z1486,Z2753,Z1486,Z1486⟩⟩,⟨⟨(R (R Z471 u66 66) u76 76),(R u70 Z1941 70),Z3353,(R (R Z471 u66 66) u76 76)⟩,⟨(R u50 Z863 50),Z2250,Z3885,(R u50 Z863 50)⟩,⟨(R Z1291 u58 58),Z2421,(R Z1291 u58 58),(R Z1291 u58 58)⟩,⟨(R Z1533 u96 96),(R u115 Z2845 115),(R Z1533 u96 96),(R Z1533 u96 96)⟩⟩,⟨⟨(R Z601 u5 5),Z2011,Z3575,(R Z601 u5 5)⟩,⟨Z1022,Z2306,Z4085,Z1022⟩,⟨Z1353,Z2483,Z1353,Z1353⟩,⟨Z1640,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z1640,Z1640⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u100 Z1774 100),(R (R Z3205 u122 122) u125 125),(R u70 Z278 70)⟩,⟨(R u70 Z679 70),Z2112,Z3739,(R u70 Z679 70)⟩,⟨(R u71 Z1144 71),Z2357,Z4138,(R u71 Z1144 71)⟩,⟨Z1460,Z2722,Z1460,Z1460⟩⟩,⟨⟨(R u65 Z409 65),Z1884,(R (R Z3263 u123 123) u125 125),(R u65 Z409 65)⟩,⟨(R (R (R Z786 u72 72) u76 76) u96 96),Z2203,Z3866,(R (R (R Z786 u72 72) u76 76) u96 96)⟩,⟨(R u57 Z1234 57),Z2383,(R u57 Z1234 57),(R u57 Z1234 57)⟩,⟨(R Z1505 u32 32),(R u56 (R u50 Z2764 50) 56),(R Z1505 u32 32),(R Z1505 u32 32)⟩⟩,⟨⟨(R u12 Z484 12),(R u70 Z1950 70),Z3376,(R u12 Z484 12)⟩,⟨(R u115 (R u84 Z928 84) 115),(R u124 Z2255 124),Z4053,(R u115 (R u84 Z928 84) 115)⟩,⟨Z1307,Z2427,Z1307,Z1307⟩,⟨Z1547,(R u115 Z2850 115),Z1547,Z1547⟩⟩,⟨⟨Z616,(R (R Z2061 u72 72) u120 120),Z3602,Z616⟩,⟨Z1041,Z2315,(R (R Z4092 u32 32) u96 96),Z1041⟩,⟨(R Z1372 u123 123),(R u57 (R u50 Z2496 50) 57),(R Z1372 u123 123),(R Z1372 u123 123)⟩,⟨(R u65 Z1670 65),(R u57 Z3111 57),(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u115 Z1784 115),Z3211,(R u71 Z311 71)⟩,⟨(R u7 Z700 7),Z2161,Z3763,(R u7 Z700 7)⟩,⟨(R u71 Z1152 71),Z2361,Z4160,(R u71 Z1152 71)⟩,⟨Z1468,Z2736,Z1468,Z1468⟩⟩,⟨⟨Z421,Z1892,(R (R Z3314 u96 96) u120 120),Z421⟩,⟨(R u65 Z824 65),(R Z2220 u123 123),Z3875,(R u65 Z824 65)⟩,⟨(R u121 Z1252 121),Z2394,(R u121 Z1252 121),(R u121 Z1252 121)⟩,⟨Z1516,(R (R Z2801 u114 114) u120 120),Z1516,Z1516⟩⟩,⟨⟨Z519,(R u71 Z1993 71),Z3439,Z519⟩,⟨(R u115 Z937 115),(R u124 (R u100 Z2263 100) 124),Z4063,(R u115 Z937 115)⟩,⟨(R Z1320 u122 122),Z2432,(R Z1320 u122 122),(R Z1320 u122 122)⟩,⟨Z1573,(R u57 Z2928 57),Z1573,Z1573⟩⟩,⟨⟨Z625,(R u57 Z2076 57),Z3707,Z625⟩,⟨(R Z1053 u69 69),(R Z2326 u125 125),(R (R Z4100 u32 32) u96 96),(R Z1053 u69 69)⟩,⟨(R u12 Z1378 12),(R u121 (R u115 Z2529 115) 121),(R u12 Z1378 12),(R u12 Z1378 12)⟩,⟨(R u65 Z1684 65),(R u57 Z3118 57),(R u65 Z1684 65),(R u65 Z1684 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u100 Z1721 100),(R (R Z3179 u58 58) u64 64),(R u65 Z31 65)⟩,⟨(R u6 Z638 6),(R u121 Z2098 121),Z3718,(R u6 Z638 6)⟩,⟨(R u70 Z1100 70),Z2331,Z4118,(R u70 Z1100 70)⟩,⟨Z1428,(R (R (R u115 Z2641 115) u116 116) u123 123),Z1428,Z1428⟩⟩,⟨⟨(R u1 Z379 1),(R (R u100 Z1848 100) u116 116),Z3245,(R u1 Z379 1)⟩,⟨(R u71 Z727 71),Z2170,Z3833,(R u71 Z727 71)⟩,⟨Z1216,Z2374,Z1216,Z1216⟩,⟨(R Z1479 u125 125),(R Z2750 u125 125),(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨Z457,(R u70 Z1935 70),Z3333,Z457⟩,⟨Z840,(R u12 Z2227 12),Z3882,Z840⟩,⟨(R u121 Z1261 121),Z2415,(R u121 Z1261 121),(R u121 Z1261 121)⟩,⟨(R Z1529 u96 96),(R u56 Z2814 56),(R Z1529 u96 96),(R Z1529 u96 96)⟩⟩,⟨⟨(R u12 Z528 12),(R u71 Z2002 71),Z3564,(R u12 Z528 12)⟩,⟨(R (R u84 Z1000 84) u116 116),Z2300,Z4080,(R (R u84 Z1000 84) u116 116)⟩,⟨(R Z1346 u59 59),Z2464,(R Z1346 u59 59),(R Z1346 u59 59)⟩,⟨(R Z1581 u96 96),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z1581 u96 96),(R Z1581 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20) u36 36),Z1746,Z3198,(R (R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20) u36 36)⟩,⟨(R u70 Z670 70),(R u121 Z2106 121),Z3733,(R u70 Z670 70)⟩,⟨Z1110,Z2341,Z4127,Z1110⟩,⟨Z1456,(R (R u115 Z2646 115) u123 123),Z1456,Z1456⟩⟩,⟨⟨(R u65 Z403 65),Z1852,(R (R Z3258 u123 123) u125 125),(R u65 Z403 65)⟩,⟨Z735,(R Z2195 u59 59),Z3841,Z735⟩,⟨(R u57 Z1229 57),Z2379,(R u57 Z1229 57),(R u57 Z1229 57)⟩,⟨Z1487,(R u56 (R u50 Z2754 50) 56),Z1487,Z1487⟩⟩,⟨⟨(R (R Z473 u66 66) u76 76),(R u70 Z1944 70),Z3372,(R (R Z473 u66 66) u76 76)⟩,⟨(R u84 Z873 84),(R u100 Z2251 100),Z4048,(R u84 Z873 84)⟩,⟨(R Z1292 u58 58),Z2422,(R Z1292 u58 58),(R Z1292 u58 58)⟩,⟨Z1534,Z2846,Z1534,Z1534⟩⟩,⟨⟨Z609,(R u56 Z2019 56),Z3579,Z609⟩,⟨Z1032,Z2307,Z4088,Z1032⟩,⟨Z1365,Z2485,Z1365,Z1365⟩,⟨(R u1 Z1644 1),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),(R u1 Z1644 1),(R u1 Z1644 1)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u115 (R u100 Z1775 100) 115),(R (R Z3206 u122 122) u125 125),(R u70 Z279 70)⟩,⟨Z682,Z2117,Z3758,Z682⟩,⟨(R u71 Z1146 71),Z2358,Z4139,(R u71 Z1146 71)⟩,⟨Z1462,Z2727,Z1462,Z1462⟩⟩,⟨⟨(R u65 Z411 65),Z1886,(R u124 Z3291 124),(R u65 Z411 65)⟩,⟨(R (R (R Z790 u72 72) u76 76) u96 96),Z2214,Z3868,(R (R (R Z790 u72 72) u76 76) u96 96)⟩,⟨(R u121 Z1246 121),Z2385,(R u121 Z1246 121),(R u121 Z1246 121)⟩,⟨Z1512,Z2787,Z1512,Z1512⟩⟩,⟨⟨Z490,(R u70 Z1951 70),Z3384,Z490⟩,⟨(R u84 Z929 84),(R u124 (R u100 Z2257 100) 124),Z4055,(R u84 Z929 84)⟩,⟨(R Z1317 u122 122),Z2429,(R Z1317 u122 122),(R Z1317 u122 122)⟩,⟨Z1553,(R Z2856 u120 120),Z1553,Z1553⟩⟩,⟨⟨Z618,Z2064,Z3613,Z618⟩,⟨Z1045,Z2317,(R (R Z4093 u32 32) u96 96),Z1045⟩,⟨(R Z1373 u123 123),(R u57 (R u50 Z2497 50) 57),(R Z1373 u123 123),(R Z1373 u123 123)⟩,⟨(R u65 Z1673 65),(R u57 Z3112 57),(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u115 Z1786 115),(R (R Z3232 u59 59) u64 64),(R u71 Z312 71)⟩,⟨(R u71 Z714 71),(R Z2164 u122 122),Z3803,(R u71 Z714 71)⟩,⟨(R u71 Z1153 71),Z2362,Z4161,(R u71 Z1153 71)⟩,⟨Z1471,Z2739,Z1471,Z1471⟩⟩,⟨⟨(R u12 Z424 12),Z1895,Z3319,(R u12 Z424 12)⟩,⟨(R u65 Z830 65),(R Z2221 u123 123),Z3876,(R u65 Z830 65)⟩,⟨(R u121 Z1255 121),Z2410,(R u121 Z1255 121),(R u121 Z1255 121)⟩,⟨Z1517,(R (R Z2802 u114 114) u120 120),Z1517,Z1517⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),(R u71 Z1994 71),Z3441,(R (R Z521 u67 67) u76 76)⟩,⟨(R u115 Z939 115),(R u124 (R u100 Z2266 100) 124),(R (R Z4064 u32 32) u96 96),(R u115 Z939 115)⟩,⟨(R Z1321 u122 122),Z2433,(R Z1321 u122 122),(R Z1321 u122 122)⟩,⟨Z1575,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1575,Z1575⟩⟩,⟨⟨(R Z627 u69 69),(R u57 Z2078 57),Z3708,(R Z627 u69 69)⟩,⟨Z1057,(R Z2327 u125 125),(R (R Z4101 u32 32) u96 96),Z1057⟩,⟨(R u84 Z1403 84),(R u121 Z2531 121),(R u84 Z1403 84),(R u84 Z1403 84)⟩,⟨(R u65 Z1685 65),(R u57 Z3122 57),(R u65 Z1685 65),(R u65 Z1685 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1724,(R (R Z3180 u58 58) u64 64),(R u65 Z32 65)⟩,⟨(R u70 Z664 70),(R u121 Z2100 121),Z3719,(R u70 Z664 70)⟩,⟨(R u70 Z1102 70),Z2332,Z4122,(R u70 Z1102 70)⟩,⟨Z1451,(R (R (R u115 Z2642 115) u116 116) u123 123),Z1451,Z1451⟩⟩,⟨⟨(R u65 Z396 65),(R (R u100 Z1849 100) u116 116),Z3246,(R u65 Z396 65)⟩,⟨(R u71 Z729 71),(R Z2191 u59 59),Z3835,(R u71 Z729 71)⟩,⟨(R u57 Z1220 57),Z2376,(R u57 Z1220 57),(R u57 Z1220 57)⟩,⟨(R Z1480 u125 125),(R Z2751 u125 125),(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),(R u70 Z1938 70),Z3337,(R (R Z468 u66 66) u76 76)⟩,⟨Z845,(R u12 Z2230 12),Z3883,Z845⟩,⟨Z1263,Z2419,Z1263,Z1263⟩,⟨(R Z1530 u96 96),(R u115 Z2843 115),(R Z1530 u96 96),(R Z1530 u96 96)⟩⟩,⟨⟨(R u12 Z551 12),(R u71 Z2003 71),Z3566,(R u12 Z551 12)⟩,⟨(R (R u84 Z1002 84) u116 116),Z2302,Z4081,(R (R u84 Z1002 84) u116 116)⟩,⟨(R Z1347 u59 59),Z2469,(R Z1347 u59 59),(R Z1347 u59 59)⟩,⟨(R Z1584 u96 96),(R u124 Z3097 124),(R Z1584 u96 96),(R Z1584 u96 96)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R Z1769 u3 3) u36 36) u51 51),Z3199,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z676 70),(R u121 Z2107 121),Z3735,(R u70 Z676 70)⟩,⟨(R u7 Z1130 7),Z2342,Z4131,(R u7 Z1130 7)⟩,⟨Z1457,Z2712,Z1457,Z1457⟩⟩,⟨⟨(R u65 Z405 65),Z1880,(R (R Z3259 u123 123) u125 125),(R u65 Z405 65)⟩,⟨(R u12 Z746 12),(R Z2196 u59 59),Z3854,(R u12 Z746 12)⟩,⟨(R u57 Z1231 57),Z2381,(R u57 Z1231 57),(R u57 Z1231 57)⟩,⟨Z1488,(R u56 Z2755 56),Z1488,Z1488⟩⟩,⟨⟨Z474,(R u70 Z1947 70),Z3373,Z474⟩,⟨(R u84 Z882 84),(R u124 Z2252 124),Z4049,(R u84 Z882 84)⟩,⟨(R Z1293 u58 58),Z2424,(R Z1293 u58 58),(R Z1293 u58 58)⟩,⟨Z1545,Z2847,Z1545,Z1545⟩⟩,⟨⟨Z612,(R u56 Z2025 56),Z3589,Z612⟩,⟨Z1037,Z2309,Z4089,Z1037⟩,⟨(R Z1370 u123 123),Z2488,(R Z1370 u123 123),(R Z1370 u123 123)⟩,⟨(R u1 Z1653 1),(R u57 Z3106 57),(R u1 Z1653 1),(R u1 Z1653 1)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u115 (R u100 Z1778 100) 115),(R (R Z3207 u122 122) u125 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z691 7),(R Z2138 u58 58),Z3760,(R u7 Z691 7)⟩,⟨(R u71 Z1148 71),Z2359,Z4142,(R u71 Z1148 71)⟩,⟨Z1465,Z2730,Z1465,Z1465⟩⟩,⟨⟨(R u65 Z412 65),Z1889,(R u124 Z3296 124),(R u65 Z412 65)⟩,⟨(R (R (R Z791 u72 72) u76 76) u96 96),(R Z2217 u123 123),Z3873,(R (R (R Z791 u72 72) u76 76) u96 96)⟩,⟨(R u121 Z1249 121),Z2387,(R u121 Z1249 121),(R u121 Z1249 121)⟩,⟨Z1513,Z2788,Z1513,Z1513⟩⟩,⟨⟨Z513,(R u7 Z1971 7),Z3385,Z513⟩,⟨(R u115 (R u84 Z931 84) 115),(R u100 Z2260 100),Z4058,(R u115 (R u84 Z931 84) 115)⟩,⟨(R Z1318 u122 122),Z2430,(R Z1318 u122 122),(R Z1318 u122 122)⟩,⟨Z1571,(R u56 Z2862 56),Z1571,Z1571⟩⟩,⟨⟨Z619,(R u57 Z2067 57),Z3620,Z619⟩,⟨Z1048,(R Z2323 u125 125),(R (R Z4094 u32 32) u96 96),Z1048⟩,⟨(R Z1374 u123 123),(R u121 (R u115 Z2525 115) 121),(R Z1374 u123 123),(R Z1374 u123 123)⟩,⟨(R u65 Z1676 65),(R u57 Z3116 57),(R u65 Z1676 65),(R u65 Z1676 65)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u115 Z1789 115),(R (R Z3233 u59 59) u64 64),(R u71 Z313 71)⟩,⟨(R u71 Z720 71),(R Z2166 u122 122),Z3806,(R u71 Z720 71)⟩,⟨(R u71 Z1155 71),Z2363,Z4167,(R u71 Z1155 71)⟩,⟨(R Z1476 u125 125),Z2745,(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩,⟨⟨(R u12 Z437 12),(R Z1900 u69 69),Z3320,(R u12 Z437 12)⟩,⟨(R u65 Z832 65),(R Z2222 u123 123),Z3878,(R u65 Z832 65)⟩,⟨(R u121 Z1257 121),Z2411,(R u121 Z1257 121),(R u121 Z1257 121)⟩,⟨Z1525,(R (R Z2805 u114 114) u120 120),Z1525,Z1525⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),(R u71 Z1997 71),Z3445,(R (R Z522 u67 67) u76 76)⟩,⟨(R u115 Z942 115),Z2276,Z4076,(R u115 Z942 115)⟩,⟨Z1322,(R Z2456 u64 64),Z1322,Z1322⟩,⟨Z1576,(R u121 Z2942 121),Z1576,Z1576⟩⟩,⟨⟨(R Z628 u69 69),(R u57 Z2080 57),Z3710,(R Z628 u69 69)⟩,⟨(R u6 Z1074 6),(R Z2328 u125 125),Z4113,(R u6 Z1074 6)⟩,⟨(R u124 Z1405 124),(R u121 Z2532 121),(R u124 Z1405 124),(R u124 Z1405 124)⟩,⟨Z1687,(R u57 Z3123 57),Z1687,Z1687⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u100 Z1730 100),(R (R Z3181 u58 58) u64 64),(R u65 Z33 65)⟩,⟨(R u70 Z667 70),(R u121 Z2102 121),Z3722,(R u70 Z667 70)⟩,⟨(R u70 Z1103 70),Z2335,Z4123,(R u70 Z1103 70)⟩,⟨Z1453,(R (R (R u115 Z2644 115) u116 116) u123 123),Z1453,Z1453⟩⟩,⟨⟨(R u65 Z399 65),(R (R u100 Z1850 100) u116 116),Z3247,(R u65 Z399 65)⟩,⟨(R u71 Z730 71),(R Z2193 u59 59),Z3837,(R u71 Z730 71)⟩,⟨(R u57 Z1223 57),Z2377,(R u57 Z1223 57),(R u57 Z1223 57)⟩,⟨Z1481,(R Z2752 u125 125),Z1481,Z1481⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),(R u70 Z1940 70),Z3341,(R (R Z469 u66 66) u76 76)⟩,⟨(R u50 Z854 50),(R u12 Z2236 12),Z3884,(R u50 Z854 50)⟩,⟨Z1269,Z2420,Z1269,Z1269⟩,⟨(R Z1531 u96 96),(R u115 Z2844 115),(R Z1531 u96 96),(R Z1531 u96 96)⟩⟩,⟨⟨Z580,(R u71 Z2004 71),Z3574,Z580⟩,⟨Z1004,Z2304,Z4082,Z1004⟩,⟨Z1350,Z2473,Z1350,Z1350⟩,⟨(R Z1585 u96 96),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R Z1585 u96 96),(R Z1585 u96 96)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u100 Z1773 100),Z3200,(R u70 Z277 70)⟩,⟨(R u70 Z677 70),(R u121 Z2109 121),Z3737,(R u70 Z677 70)⟩,⟨(R u71 Z1139 71),Z2356,Z4132,(R u71 Z1139 71)⟩,⟨Z1459,Z2721,Z1459,Z1459⟩⟩,⟨⟨(R u65 Z408 65),Z1883,(R (R Z3260 u123 123) u125 125),(R u65 Z408 65)⟩,⟨(R u12 Z752 12),Z2201,Z3861,(R u12 Z752 12)⟩,⟨(R u57 Z1232 57),Z2382,(R u57 Z1232 57),(R u57 Z1232 57)⟩,⟨Z1499,(R u50 Z2758 50),Z1499,Z1499⟩⟩,⟨⟨(R u12 Z477 12),(R u70 Z1949 70),Z3375,(R u12 Z477 12)⟩,⟨Z898,(R u100 Z2254 100),(R (R Z4050 u32 32) u96 96),Z898⟩,⟨Z1306,Z2425,Z1306,Z1306⟩,⟨Z1546,(R u115 Z2849 115),Z1546,Z1546⟩⟩,⟨⟨Z613,(R u100 Z2042 100),Z3591,Z613⟩,⟨Z1039,Z2311,(R (R Z4091 u32 32) u96 96),Z1039⟩,⟨(R Z1371 u123 123),(R u57 (R u50 Z2493 50) 57),(R Z1371 u123 123),(R Z1371 u123 123)⟩,⟨(R u1 Z1659 1),(R u57 Z3110 57),(R u1 Z1659 1),(R u1 Z1659 1)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u115 (R u100 Z1780 100) 115),(R (R Z3209 u122 122) u125 125),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z697 7),(R Z2140 u58 58),Z3762,(R u7 Z697 7)⟩,⟨(R u71 Z1150 71),Z2360,Z4146,(R u71 Z1150 71)⟩,⟨Z1466,Z2733,Z1466,Z1466⟩⟩,⟨⟨Z417,Z1890,(R u124 Z3302 124),Z417⟩,⟨(R u65 Z821 65),(R Z2219 u123 123),Z3874,(R u65 Z821 65)⟩,⟨(R u121 Z1251 121),Z2388,(R u121 Z1251 121),(R u121 Z1251 121)⟩,⟨Z1514,(R (R Z2800 u114 114) u120 120),Z1514,Z1514⟩⟩,⟨⟨Z516,(R u7 Z1974 7),Z3386,Z516⟩,⟨(R u115 (R u84 Z933 84) 115),(R u124 Z2261 124),Z4062,(R u115 (R u84 Z933 84) 115)⟩,⟨(R Z1319 u122 122),Z2431,(R Z1319 u122 122),(R Z1319 u122 122)⟩,⟨Z1572,(R u57 Z2924 57),Z1572,Z1572⟩⟩,⟨⟨Z622,(R u57 Z2070 57),Z3651,Z622⟩,⟨(R Z1051 u69 69),(R Z2325 u125 125),(R (R Z4097 u32 32) u96 96),(R Z1051 u69 69)⟩,⟨Z1375,(R u121 (R u115 Z2528 115) 121),Z1375,Z1375⟩,⟨(R u65 Z1679 65),(R u57 Z3117 57),(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u100 Z1834 100),(R (R Z3234 u59 59) u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z723 71),(R Z2167 u122 122),Z3823,(R u71 Z723 71)⟩,⟨(R u71 Z1156 71),Z2365,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R Z1477 u125 125),(R Z2747 u125 125),(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩,⟨⟨Z440,(R Z1901 u69 69),Z3321,Z440⟩,⟨(R u65 Z835 65),Z2223,Z3880,(R u65 Z835 65)⟩,⟨(R u121 Z1258 121),Z2412,(R u121 Z1258 121),(R u121 Z1258 121)⟩,⟨Z1526,Z2806,Z1526,Z1526⟩⟩,⟨⟨(R (R Z524 u67 67) u76 76),(R u71 Z1999 71),Z3446,(R (R Z524 u67 67) u76 76)⟩,⟨(R u84 Z985 84),Z2297,(R (R Z4077 u32 32) u96 96),(R u84 Z985 84)⟩,⟨(R Z1344 u59 59),(R Z2458 u64 64),(R Z1344 u59 59),(R Z1344 u59 59)⟩,⟨Z1578,(R u121 Z2943 121),Z1578,Z1578⟩⟩,⟨⟨Z633,(R u121 Z2093 121),Z3713,Z633⟩,⟨(R u70 Z1091 70),Z2329,Z4114,(R u70 Z1091 70)⟩,⟨(R u124 (R u84 Z1410 84) 124),(R u50 Z2547 50),(R u124 (R u84 Z1410 84) 124),(R u124 (R u84 Z1410 84) 124)⟩,⟨Z1693,(R u57 Z3124 57),Z1693,Z1693⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
