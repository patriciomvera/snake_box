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
private def s2476082 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309867) (lf 155653) (lf 155653)) (node (lf 92919941079177) (lf 138550948364346) (lf 92919941079177) (lf 92919941079177)) (lf 14161633475) (lf 140202699579551)) (node (node (lf 1695889) (lf 3457387) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 1053955576194228418) (lf 991273)) (node (node (lf 48930482233367) (lf 15704563818) (lf 48930482233367) (lf 48930482233367)) (lf 855785096552530086) (lf 12544200349672429731908) (lf 1076488969238724782)) (node (node (lf 2214830105) (lf 16643981329) (lf 2214830105) (lf 2214830105)) (lf 68723570860061) (lf 122610379350171) (lf 17249050873))) (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 136353669906516) (lf 102816082665643) (lf 102816082665643)) (lf 954875284410613892) (lf 1153042465383121056)) (node (node (lf 1712273) (lf 3449251) (lf 1712273) (lf 1712273)) (lf 3959873587) (lf 15906611405) (lf 129207851638955)) (node (node (lf 120409073901723) (lf 12080701492) (lf 120409073901723) (lf 120409073901723)) (lf 3825639449) (lf 52232641470487) (lf 2039929)) (node (node (lf 12013854883) (lf 917528) (lf 12013854883) (lf 12013854883)) (lf 851282596235411612) (lf 68725718605901) (lf 3547567))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (node (lf 7315234853) (lf 128658296356966) (lf 7315234853) (lf 7315234853)) (lf 127008023109831) (lf 1053968771877191842)) (node (node (lf 46730922074131) (lf 3473791) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 16040845519) (lf 8389501005)) (node (node (lf 14832345243) (lf 917511) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 48934106603593) (lf 8255266875)) (node (node (lf 774711505958748292) (lf 139649252048936) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823216672815) (lf 16980353237) (lf 3490067))) (node (node (node (lf 1679505) (lf 3391835) (lf 1679505) (lf 1679505)) (lf 4228259887) (lf 972891882211819656) (lf 127008761233574)) (node (node (lf 30238650343447) (lf 12080685108) (lf 30238650343447) (lf 30238650343447)) (lf 828761849185206420) (lf 6107586627) (lf 69826438324327)) (node (node (lf 6375596055) (lf 12482723857) (lf 6375596055) (lf 6375596055)) (lf 105015911276699) (lf 14564368585) (lf 1720444884832075838)) (node (node (lf 127005338443943) (lf 117659958689846) (lf 127005338443943) (lf 127005338443943)) (lf 4228259873) (lf 12913288357382577569822) (lf 3522847)))) (node (node (node (node (lf 548899) (lf 3244337) (lf 548899) (lf 548899)) (node (lf 6789194545579406164104) (lf 119860189937736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734143692867) (lf 14967054545)) (node (node (lf 1433759) (lf 3457393) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 6241755205) (lf 7583899689)) (node (node (lf 84628054252200188107210760) (lf 16644087928) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 855784546461073558) (lf 121510330785941) (lf 7584210993)) (node (node (lf 1335331) (lf 17046683665) (lf 1335331) (lf 1335331)) (lf 8389107757) (lf 122610245066907) (lf 3195139))) (node (node (node (lf 565253) (lf 3178813) (lf 565253) (lf 565253)) (node (lf 129204361715875) (lf 126458199326806) (lf 129204361715875) (lf 129204361715875)) (lf 56630687883331) (lf 811075)) (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840787) (lf 7449731147) (lf 1062978719843958954)) (node (node (lf 2214830107) (lf 12483354682) (lf 2214830107) (lf 2214830107)) (lf 3825541145) (lf 12617996332616565440534) (lf 17181909176)) (node (node (lf 8338730055520019054755) (lf 98967321215016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022027194524) (lf 12839352759550854397980) (lf 3178765))) (node (node (node (lf 756683911430455428) (lf 3375445) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11611234469) (lf 139653412798566) (lf 11611234469) (lf 11611234469)) (lf 8486466157489772093574) (lf 892997)) (node (node (lf 46732801155093) (lf 1105925) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608782372) (lf 14027448525) (lf 138554371817676)) (node (node (lf 12684861589) (lf 16912449543) (lf 12684861589) (lf 12684861589)) (lf 34638576115739) (lf 48934106505241) (lf 1711436586065690684)) (node (node (lf 1368103) (lf 116560312827956) (lf 1368103) (lf 1368103)) (lf 140200551866551) (lf 139103053717709) (lf 3211543))) (node (node (node (lf 1417373) (lf 3277149) (lf 1417373) (lf 1417373)) (lf 7449468971) (lf 58829979639883) (lf 991335)) (node (node (lf 47832446984211) (lf 12483338298) (lf 47832446984211) (lf 47832446984211)) (lf 30239992635415) (lf 14295916739) (lf 69826438291535)) (node (node (lf 10805829783) (lf 14227767313) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 1117012018962530504) (lf 14093884496544365527102)) (node (node (lf 127005875298467) (lf 12214730806) (lf 127005875298467) (lf 127005875298467)) (lf 1441185969377509408) (lf 14967070879) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 828759099802157192) (lf 136352864600136) (lf 828759099802157192) (lf 828759099802157192)) (lf 5704851525) (lf 17248788689)) (node (node (lf 1187857) (lf 3424627) (lf 1187857) (lf 1187857)) (lf 7583703081) (lf 13758980293) (lf 109412288176133265261609034)) (node (node (lf 50031738740763) (lf 17046741118) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136309) (lf 8117540287063797563540) (lf 1007667)) (node (node (lf 3422871587) (lf 12214255640) (lf 3422871587) (lf 3422871587)) (lf 95509714816837451367415836) (lf 999920078253867162) (lf 3285391))) (node (node (node (lf 1613957) (lf 3440961) (lf 1613957) (lf 1613957)) (node (lf 1053937981860438178) (lf 138552827412566) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118210990497987) (lf 6913024035)) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (lf 12148170915) (lf 14027448523) (lf 68727060930667)) (node (node (lf 4093911069) (lf 14362001415) (lf 4093911069) (lf 4093911069)) (lf 101717107974313) (lf 122609976631447) (lf 8523849851)) (node (node (lf 29140078370853) (lf 116559507521576) (lf 29140078370853) (lf 29140078370853)) (lf 4228309039) (lf 16980353243) (lf 3293453))) (node (node (node (lf 630801) (lf 3490133) (lf 630801) (lf 630801)) (node (lf 12685025453) (lf 139653681234026) (lf 12685025453) (lf 12685025453)) (lf 40136939708425) (lf 1892455)) (node (node (lf 117108525670547) (lf 1187845) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608667668) (lf 1728595) (lf 1957999)) (node (node (lf 2214846491) (lf 196625) (lf 2214846491) (lf 2214846491)) (lf 94905178124558541550665754) (lf 66526426865689) (lf 141304224653501)) (node (node (lf 56628540137507) (lf 128654940913716) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833759) (lf 52232909938767) (lf 3408153))) (node (node (node (lf 253969) (lf 3514795) (lf 253969) (lf 253969)) (lf 91277957943850287122169894) (lf 120410282221763) (lf 7584145481)) (node (node (lf 118209782145171) (lf 14228168788) (lf 118209782145171) (lf 118209782145171)) (lf 11437233557518980268054) (lf 14430134419) (lf 131407411994831)) (node (node (lf 12819095707) (lf 14630469649) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 51133398212635) (lf 140203773386943)) (node (node (lf 8486322024707362447494) (lf 109963645616186) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 5033746499) (lf 17114587343) (lf 3309863)))) (node (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 58827831861283) (lf 119860995244116) (lf 58827831861283) (lf 58827831861283)) (lf 117111747289283) (lf 999920078052524192)) (node (node (lf 663569) (lf 3252619) (lf 663569) (lf 663569)) (lf 3691421747) (lf 14832771277) (lf 131407546245291)) (node (node (lf 102814874558611) (lf 1105944) (lf 102814874558611) (lf 102814874558611)) (lf 31339772715033) (lf 990910679573102740) (lf 1859795)) (node (node (lf 11208532131) (lf 14362001432) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 1810525) (lf 3416479))) (node (node (node (lf 319495) (lf 3342661) (lf 319495) (lf 319495)) (node (lf 3020251173) (lf 14630649946) (lf 3020251173) (lf 3020251173)) (lf 127008023060679) (lf 15504007363)) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (lf 12282388627) (lf 14966972619) (lf 8389533805)) (node (node (lf 6241624093) (lf 15435874311) (lf 6241624093) (lf 6241624093)) (lf 101717040857256) (lf 972895731106496662) (lf 8523833451)) (node (node (lf 95119098552483) (lf 128654135607336) (lf 95119098552483) (lf 95119098552483)) (lf 8523341855) (lf 121510733455517) (lf 3244303))) (node (node (node (lf 630829) (lf 3424599) (lf 630829) (lf 630829)) (node (lf 8707709976289488486564) (lf 138555109113976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119310502125705) (lf 127008828350631)) (node (node (lf 954848892909928580) (lf 1089560) (lf 954848892909928580) (lf 954848892909928580)) (lf 103916265447573) (lf 5704933395) (lf 62129856929839)) (node (node (lf 2080595991) (lf 12080021521) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 136903762043093) (lf 139104060407996)) (node (node (lf 88859811120685952352403462) (lf 139650057355316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1144019321196232862) (lf 69825364451359) (lf 3522841))) (node (node (node (lf 647215) (lf 3457381) (lf 647215) (lf 647215)) (lf 16040468655) (lf 129206509461699) (lf 991345)) (node (node (lf 963870385950048390) (lf 14630821978) (lf 963870385950048390) (lf 963870385950048390)) (lf 105015777091751) (lf 1744981) (lf 140203773452495)) (node (node (lf 14966841503) (lf 15704342545) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 104576584825608357357961242) (lf 140203706269886)) (node (node (lf 3288670247) (lf 126456320278586) (lf 3288670247) (lf 3288670247)) (lf 15235326147) (lf 122610245099679) (lf 3162411))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 286725) (lf 286725)) (node (lf 101716705222823) (lf 139650460008506) (lf 101716705222823) (lf 101716705222823)) (lf 15235375299) (lf 9371950412022486253726)) (node (node (lf 1302663) (lf 3285391) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 1053962173398212802) (lf 598057)) (node (node (lf 48932092846103) (lf 917509) (lf 48932092846103) (lf 48932092846103)) (lf 855785096552530070) (lf 12544200349672429731860) (lf 1144045712696787118)) (node (node (lf 10625473221738958618640) (lf 16644186232) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4094074925) (lf 121510733439179) (lf 141304291885304))) (node (node (node (lf 73733) (lf 3391803) (lf 73733) (lf 73733)) (node (lf 102815948431523) (lf 138552693194836) (lf 102815948431523) (lf 102815948431523)) (lf 954875284611965060) (lf 1859683)) (node (node (lf 1543675923) (lf 3473785) (lf 1543675923) (lf 1543675923)) (lf 3691405347) (lf 8707854109071898132676) (lf 1071986469458690250)) (node (node (lf 120409073868947) (lf 12214255623) (lf 120409073868947) (lf 120409073868947)) (lf 8120639541) (lf 12617996333166656897094) (lf 206716306915384)) (node (node (lf 15235080355) (lf 16643981336) (lf 15235080355) (lf 15235080355)) (lf 1135011022429913260) (lf 68725718605853) (lf 3383707))) (node (node (node (lf 1630343) (lf 3195211) (lf 1630343) (lf 1630343)) (node (lf 7315365933) (lf 15435956326) (lf 7315365933) (lf 7315365933)) (lf 7896134315035445444742) (lf 811045)) (node (node (lf 46732801122323) (lf 3506559) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834789) (lf 8781650092566125297862) (lf 8389500973)) (node (node (lf 10805813397) (lf 1106032) (lf 10805813397) (lf 10805813397)) (lf 34638710399003) (lf 66526426882133) (lf 8255135803)) (node (node (lf 810740302977712260) (lf 100067638165556) (lf 810740302977712260) (lf 810740302977712260)) (lf 69823216672799) (lf 14832803997) (lf 3227925))) (node (node (node (lf 1286277) (lf 3440987) (lf 1286277) (lf 1286277)) (lf 7449485359) (lf 972891882211803272) (lf 130857387475110)) (node (node (lf 47830836387863) (lf 12214255621) (lf 47830836387863) (lf 47830836387863)) (lf 846776247694688404) (lf 6107586579) (lf 61030076833871)) (node (node (lf 6375858207) (lf 12483436602) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 16711885013) (lf 1720444884831944766)) (node (node (lf 127005875314855) (lf 119858981978166) (lf 127005875314855) (lf 127005875314855)) (lf 4094042145) (lf 14967070935) (lf 3178785)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309875) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 792726454291169416) (lf 126457259802696) (lf 792726454291169416) (lf 792726454291169416)) (lf 5167947843) (lf 17248805081)) (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (lf 7583703087) (lf 7315497029) (lf 1925227)) (node (node (lf 84628054252200188107194376) (lf 16912449541) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1515577) (lf 119311307415701) (lf 13577312605488510795824)) (node (node (lf 2617548835) (lf 17046839422) (lf 2617548835) (lf 2617548835)) (lf 8389107741) (lf 122610245001371) (lf 3219847))) (node (node (node (lf 1122437) (lf 3350935) (lf 1122437) (lf 1122437)) (node (lf 129205167055019) (lf 128657222615126) (lf 129205167055019) (lf 129205167055019)) (lf 56630687948871) (lf 811043)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (lf 92484965266054652776169490) (lf 6375989319) (lf 1071985919098699946)) (node (node (lf 1946378261) (lf 13422362631) (lf 1946378261) (lf 1946378261)) (lf 8120639529) (lf 119311441748167) (lf 140754200232120)) (node (node (lf 1351717) (lf 100066832859176) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 12839492372788972978204) (lf 3195149))) (node (node (node (lf 900799099506311300) (lf 3391829) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12684992683) (lf 15704391786) (lf 12684992683) (lf 12684992683)) (lf 8486466157489704943750) (lf 892965)) (node (node (lf 46732801187861) (lf 1089543) (lf 46732801187861) (lf 46732801187861)) (lf 11363464596172608782356) (lf 14027448521) (lf 138554371817644)) (node (node (lf 14832345237) (lf 16912539772) (lf 14832345237) (lf 14832345237)) (lf 32439015923739) (lf 66526426882073) (lf 1711436586065559612)) (node (node (lf 30239321546787) (lf 117659824472116) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866543) (lf 139103053717661) (lf 3227927))) (node (node (node (lf 1679517) (lf 3342685) (lf 1679517) (lf 1679517)) (lf 4228243495) (lf 58829979607107) (lf 843849)) (node (node (lf 47832447049751) (lf 13422362629) (lf 47832447049751) (lf 47832447049751)) (lf 34638307581975) (lf 14295916691) (lf 69826438291503)) (node (node (lf 12819112095) (lf 14228267092) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 1794139) (lf 141304358887647)) (node (node (lf 127005875364007) (lf 136351656640566) (lf 127005875364007) (lf 127005875364007)) (lf 1441184869865881632) (lf 14967038159) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 138551887888456) (lf 1400875) (lf 1400875)) (lf 5704884293) (lf 17248788641)) (node (node (lf 139273) (lf 3473779) (lf 139273) (lf 139273)) (lf 91882494582086001678942224) (lf 14832738507) (lf 109412288176133265261609002)) (node (node (lf 50031738707987) (lf 1187847) (lf 50031738707987) (lf 50031738707987)) (lf 3825655849) (lf 990910679573217428) (lf 811059)) (node (node (lf 6644097059) (lf 12482723864) (lf 6644097059) (lf 6644097059)) (lf 103916399665325) (lf 999920078253801626) (lf 3293443))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 1053944579064422562) (lf 139652339056726) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007083520195) (lf 7181459523)) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 14027448519) (lf 8389501035)) (node (node (lf 6241394717) (lf 14362402902) (lf 6241394717) (lf 6241394717)) (lf 136901614297269) (lf 122609976533143) (lf 8389615723)) (node (node (lf 3557105701) (lf 117659019165736) (lf 3557105701) (lf 3557105701)) (lf 4228309023) (lf 14832853149) (lf 3326221))) (node (node (node (lf 237573) (lf 3539285) (lf 237573) (lf 237573)) (node (lf 12684992677) (lf 16643981424) (lf 12684992677) (lf 12684992677)) (lf 114912455614661) (lf 61029808365607)) (node (node (lf 117110136283283) (lf 1089553) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447603) (lf 5839167571) (lf 62129856929895)) (node (node (lf 2214846487) (lf 1187864) (lf 2214846487) (lf 2214846487)) (lf 94905178124558541550600218) (lf 66526426767385) (lf 140754468831452)) (node (node (lf 56628540203047) (lf 12080513076) (lf 56628540203047) (lf 56628540203047)) (lf 860289795624386718) (lf 69825364451415) (lf 3424537))) (node (node (node (lf 385041) (lf 3375461) (lf 385041) (lf 385041)) (lf 11879702699) (lf 129206375243971) (lf 7584145449)) (node (node (lf 118209782210711) (lf 14362001413) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579666835849238) (lf 14698569923) (lf 131407411994799)) (node (node (lf 14966579355) (lf 14630920282) (lf 14966579355) (lf 14966579355)) (lf 4094124085) (lf 52232909905947) (lf 140754603065566)) (node (node (lf 1384489) (lf 116560715481146) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 17114587295) (lf 3375401)))) (node (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 10994520702001000833058) (lf 126458065109076) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111747322053) (lf 1153043565163249824)) (node (node (lf 1187977) (lf 3375481) (lf 1187977) (lf 1187977)) (lf 3959857203) (lf 15906513101) (lf 130307900137643)) (node (node (lf 120409073885339) (lf 11274616839) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136297) (lf 1761367) (lf 1859763)) (node (node (lf 11476967587) (lf 14630469656) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 51133398294605) (lf 3449251))) (node (node (node (lf 581639) (lf 3162439) (lf 581639) (lf 581639)) (node (lf 7315234859) (lf 136354072559706) (lf 7315234859) (lf 7315234859)) (lf 118211393151171) (lf 15504007331)) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824099) (lf 16040714443) (lf 7584194605)) (node (node (lf 10805813403) (lf 15436144742) (lf 10805813403) (lf 10805813403)) (lf 136351858475188) (lf 999917878962077846) (lf 8523833435)) (node (node (lf 99517145063587) (lf 11275206696) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705591) (lf 139103053766861) (lf 3260687))) (node (node (node (lf 9887797121271134814212) (lf 3490135) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1433647) (lf 139654620758136) (lf 1433647) (lf 1433647)) (lf 972891882211819716) (lf 131407143297191)) (node (node (lf 954862087519248516) (lf 11274616837) (lf 954862087519248516) (lf 954862087519248516)) (lf 103915996881045) (lf 6107619411) (lf 69826572574823)) (node (node (lf 4228112411) (lf 12080783412) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 14564384969) (lf 2089087)) (node (node (lf 100616656707747) (lf 102266795671606) (lf 100616656707747) (lf 100616656707747)) (lf 1144019320927797406) (lf 69825364418639) (lf 3162395))) (node (node (node (lf 9961593105864873607174) (lf 3457383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 129207314800843) (lf 925769)) (node (node (lf 18143619768341) (lf 15435874309) (lf 18143619768341) (lf 18143619768341)) (lf 105015777091735) (lf 51132995625029) (lf 140203773452463)) (node (node (lf 8191210140627843104918) (lf 15704662122) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 104576584816600607743361050) (lf 141304359002361)) (node (node (lf 3288670245) (lf 128655343566906) (lf 3288670245) (lf 3288670245)) (lf 13624729795) (lf 140202699612367) (lf 3195179))))) (node (node (node (node (node (lf 286739) (lf 3457327) (lf 286739) (lf 286739)) (node (lf 101716168335497) (lf 116561655005256) (lf 101716168335497) (lf 101716168335497)) (lf 8338874188302428700867) (lf 14967087321)) (node (node (lf 1433735) (lf 3309935) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 5167996997) (lf 8121098313)) (node (node (lf 84628054252200188107210772) (lf 1089648) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 828762948696850582) (lf 12544182333624451366932) (lf 1144045712428351662)) (node (node (lf 10805829789) (lf 16912449553) (lf 10805829789) (lf 10805829789)) (lf 4094074909) (lf 121510733439131) (lf 3162371))) (node (node (node (lf 172037) (lf 3440955) (lf 172037) (lf 172037)) (node (lf 129205167038635) (lf 139652204838996) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 843875)) (node (node (lf 1812111379) (lf 3506553) (lf 1812111379) (lf 1812111379)) (lf 3691405331) (lf 1695823) (lf 1071986469458690218)) (node (node (lf 837756402579759250) (lf 12214919222) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339638497305) (lf 12617996333166656897046) (lf 141303956054201)) (node (node (lf 12013887651) (lf 16912449560) (lf 12013887651) (lf 12013887651)) (lf 1135011022429913244) (lf 68725718556749) (lf 3178761))) (node (node (node (lf 40134926082057) (lf 3178833) (lf 40134926082057) (lf 40134926082057)) (node (lf 90673421238059478307651620) (lf 136354877866086) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8486430125394151096454) (lf 7315677253)) (node (node (lf 29139004497941) (lf 3539327) (lf 29139004497941) (lf 29139004497941)) (lf 29140480991253) (lf 1712209) (lf 139104127639757)) (node (node (lf 12684894365) (lf 16643981319) (lf 12684894365) (lf 12684894365)) (lf 33539064422427) (lf 48934106603545) (lf 2072701)) (node (node (lf 810742502000967812) (lf 102266661453876) (lf 810742502000967812) (lf 810742502000967812)) (lf 105015911309487) (lf 16980353229) (lf 3277077))) (node (node (node (lf 1417349) (lf 3490139) (lf 1417349) (lf 1417349)) (lf 3154468903) (lf 1663051) (lf 1071983720075411622)) (node (node (lf 47832447000599) (lf 12214902838) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163456660) (lf 14430150867) (lf 69826438324303)) (node (node (lf 86441664369572614550798358) (lf 13422362641) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 102816351084699) (lf 136903762026697) (lf 14093884496544365527102)) (node (node (lf 100617059360931) (lf 126456051843126) (lf 100617059360931) (lf 100617059360931)) (lf 1441185969646010416) (lf 14967070927) (lf 3211553)))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 1204357) (lf 1204357)) (node (lf 828755251310133384) (lf 128656283091016) (lf 828755251310133384) (lf 828755251310133384)) (lf 5704818755) (lf 17248805073)) (node (node (lf 1695919) (lf 3359091) (lf 1695919) (lf 1695919)) (lf 3288703017) (lf 7315628109) (lf 59930565173291)) (node (node (lf 1269787) (lf 16912523388) (lf 1269787) (lf 1269787)) (lf 3825655861) (lf 121510330671253) (lf 1007715)) (node (node (lf 2885984291) (lf 11274616856) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 120410684874907) (lf 3227907))) (node (node (node (lf 1220741) (lf 3375425) (lf 1220741) (lf 1220741)) (node (lf 129205167022243) (lf 14362214486) (lf 129205167022243) (lf 129205167022243)) (lf 98531217785703672605851654) (lf 7181492323)) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (lf 12282405043) (lf 7449731143) (lf 1941613)) (node (node (lf 6241361947) (lf 13422878792) (lf 6241361947) (lf 6241361947)) (lf 8120639513) (lf 119311441748119) (lf 16711876792)) (node (node (lf 29139809902627) (lf 102265856147496) (lf 29139809902627) (lf 29139809902627)) (lf 4228341815) (lf 14832853205) (lf 3244301))) (node (node (node (lf 237585) (lf 3424597) (lf 237585) (lf 237585)) (node (lf 15906218155) (lf 136355146301546) (lf 15906218155) (lf 15906218155)) (lf 1646665) (lf 565285)) (node (node (lf 83417800140907063963435012) (lf 1106053) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363446580124630417428) (lf 14027432137) (lf 130307833036972)) (node (node (lf 14832607389) (lf 17046683655) (lf 14832607389) (lf 14832607389)) (lf 67623924883483) (lf 66526426865737) (lf 14020088513050138345532)) (node (node (lf 30239724216359) (lf 119858847760436) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866527) (lf 9298154428528259072156) (lf 3277079))) (node (node (node (lf 1679533) (lf 3318163) (lf 1679533) (lf 1679533)) (lf 7449468967) (lf 12175328513094859710530) (lf 843817)) (node (node (lf 84023517546408279781031942) (lf 13422862408) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11437260579666835947558) (lf 14698602707) (lf 110620845065368920025317422)) (node (node (lf 14966595743) (lf 14362001425) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 52233044189211) (lf 141304358887615)) (node (node (lf 6715398561535624495238) (lf 138550679928886) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4765294659) (lf 17114587351) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 139651399532616) (lf 58827831877675) (lf 58827831877675)) (lf 97926090784102505085681668) (lf 17248690337)) (node (node (lf 270353) (lf 3506547) (lf 270353) (lf 270353)) (lf 97318457409680) (lf 15906480331) (lf 131407546245347)) (node (node (lf 10404224882845128286226) (lf 1105937) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825655833) (lf 972894631594852500) (lf 679987)) (node (node (lf 3422904355) (lf 13422362648) (lf 3422904355) (lf 3422904355)) (lf 103916399665309) (lf 990912328639266970) (lf 3326211))) (node (node (node (lf 73735) (lf 3547567) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 126458467762266) (lf 1417261) (lf 1417261)) (lf 118211393167559) (lf 7181459491)) (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 16040730831) (lf 68726792478797)) (node (node (lf 4093878293) (lf 14630469639) (lf 4093878293) (lf 4093878293)) (lf 136901614297257) (lf 999917878962176198) (lf 8389615707)) (node (node (lf 3557138469) (lf 119858042454056) (lf 3557138469) (lf 3557138469)) (lf 8523341879) (lf 121510733455565) (lf 3162383))) (node (node (node (lf 368645) (lf 3359063) (lf 368645) (lf 368645)) (node (lf 15906218149) (lf 16912449648) (lf 15906218149) (lf 15906218149)) (lf 110514274869385) (lf 13208364209366475784230)) (node (node (lf 117110136348821) (lf 1187973) (lf 117110136348821) (lf 117110136348821)) (lf 101716973740181) (lf 6107603027) (lf 69826572574827)) (node (node (lf 4228128799) (lf 11274616849) (lf 4228128799) (lf 4228128799)) (lf 94905178115550791936065562) (lf 14564384981) (lf 140754468831420)) (node (node (lf 88858040197222780681601030) (lf 136351522422836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1144019321196298414) (lf 52232909938719) (lf 3473689))) (node (node (node (lf 647185) (lf 3391845) (lf 647185) (lf 647185)) (lf 11879702695) (lf 129207314784459) (lf 8121016361)) (node (node (lf 819742003734659206) (lf 14362386518) (lf 819742003734659206) (lf 819742003734659206)) (lf 105015777091763) (lf 14698569875) (lf 140203773485263)) (node (node (lf 12819095703) (lf 15435874321) (lf 12819095703) (lf 12819095703)) (lf 4094124077) (lf 50033349713947) (lf 140754603065534)) (node (node (lf 26940786663461) (lf 117660227125306) (lf 26940786663461) (lf 26940786663461)) (lf 13624713411) (lf 122610245099727) (lf 3408169)))) (node (node (node (node (lf 1597603) (lf 3506487) (lf 1597603) (lf 1597603)) (node (lf 10994736874783114616866) (lf 128657088397396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 918844288368394372) (lf 1153043565163184288)) (node (node (lf 1319057) (lf 3408249) (lf 1319057) (lf 1319057)) (lf 3557187619) (lf 14832738501) (lf 131407411962027)) (node (node (lf 102815008776339) (lf 11275395112) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136281) (lf 52232775721043) (lf 1728691)) (node (node (lf 15235063971) (lf 15435874328) (lf 15235063971) (lf 15235063971)) (lf 139100905971885) (lf 68725718605909) (lf 3482023))) (node (node (node (lf 1122439) (lf 3211591) (lf 1122439) (lf 1122439)) (node (lf 3288703013) (lf 138553095848026) (lf 3288703013) (lf 3288703013)) (lf 127007486173379) (lf 15772442819)) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 14966972615) (lf 68727060930637)) (node (node (lf 10537361557) (lf 15704342535) (lf 10537361557) (lf 10537361557)) (lf 136351858475176) (lf 999917328870719638) (lf 8523833403)) (node (node (lf 99517413499043) (lf 136350717116456) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 139103053766813) (lf 3293455))) (node (node (node (lf 1286289) (lf 3539287) (lf 1286289) (lf 1286289)) (node (lf 3288719403) (lf 139654889193596) (lf 3288719403) (lf 3288719403)) (lf 7969930299079227113608) (lf 130857387704518)) (node (node (lf 1237015) (lf 11275378728) (lf 1237015) (lf 1237015)) (lf 846777897163571364) (lf 5839151171) (lf 69826572574799)) (node (node (lf 6375596059) (lf 12214255633) (lf 6375596059) (lf 6375596059)) (lf 103916399648923) (lf 16711885015) (lf 69827243532351)) (node (node (lf 127004935774371) (lf 109963377180726) (lf 127004935774371) (lf 127004935774371)) (lf 4228358193) (lf 69825364418591) (lf 3195163))) (node (node (node (lf 1302673) (lf 3359083) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 129207314768067) (lf 925737)) (node (node (lf 31337759301653) (lf 15436128358) (lf 31337759301653) (lf 31337759301653)) (lf 105015642841239) (lf 51132995624981) (lf 1144045712696983758)) (node (node (lf 1318945) (lf 917521) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 104576584825607806998102042) (lf 17249067261)) (node (node (lf 89462576903014139050622984) (lf 12483166266) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14161600707) (lf 140202699612319) (lf 3244331))))) (node (node (node (node (node (lf 548883) (lf 3178801) (lf 548883) (lf 548883)) (node (lf 101716168319113) (lf 117661166649416) (lf 101716168319113) (lf 101716168319113)) (lf 1613893) (lf 17248805085)) (node (node (lf 1695879) (lf 3342703) (lf 1695879) (lf 1695879)) (lf 8781505959783715651750) (lf 6241755211) (lf 8121098281)) (node (node (lf 84628054252196339615170568) (lf 16643981317) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 855785096552431766) (lf 12544200348022960848916) (lf 62129856946225)) (node (node (lf 88521290514576) (lf 16912621692) (lf 88521290514576) (lf 88521290514576)) (lf 8389107765) (lf 122610245066955) (lf 3187075))) (node (node (node (lf 303109) (lf 3522875) (lf 303109) (lf 303109)) (node (lf 102816082649251) (lf 119861129461846) (lf 102816082649251) (lf 102816082649251)) (lf 56630687899719) (lf 876643)) (node (node (lf 1812127763) (lf 3539321) (lf 1812127763) (lf 1812127763)) (lf 3959840803) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 981871590655615122) (lf 12482723847) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119897) (lf 12617969311018801217558) (lf 17181909208)) (node (node (lf 15235113123) (lf 17046683672) (lf 15235113123) (lf 15235113123)) (lf 1135011022429847708) (lf 68725718556701) (lf 3227913))) (node (node (node (lf 79791760605864921497911300) (lf 3244369) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879686315) (lf 138553901154406) (lf 11879686315) (lf 11879686315)) (lf 8486466154191170060422) (lf 7315677221)) (node (node (lf 46731190542357) (lf 57349) (lf 46731190542357) (lf 46731190542357)) (lf 93089501971846011145191444) (lf 12396576851988690042896) (lf 139104127639725)) (node (node (lf 14832378013) (lf 16644104312) (lf 14832378013) (lf 14832378013)) (lf 67624059232283) (lf 66526426882121) (lf 1711436586065690716)) (node (node (lf 810742502202318980) (lf 109963242962996) (lf 810742502202318980) (lf 810742502202318980)) (lf 105015911309471) (lf 16980353181) (lf 3162391))) (node (node (node (lf 1679493) (lf 3178845) (lf 1679493) (lf 1679493)) (lf 4228243499) (lf 58829979623499) (lf 925799)) (node (node (lf 30238650327059) (lf 12482723845) (lf 30238650327059) (lf 30238650327059)) (lf 1499191) (lf 14698586323) (lf 69826438324271)) (node (node (lf 10805829787) (lf 13422960712) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 16711885001) (lf 1720444884026638398)) (node (node (lf 127005338427555) (lf 128655075131446) (lf 127005338427555) (lf 127005338427555)) (lf 1441185969646010400) (lf 17114587355) (lf 3277089)))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1335429) (lf 1335429)) (node (lf 828759099802173576) (lf 13422690376) (lf 828759099802173576) (lf 828759099802173576)) (lf 46734412161093) (lf 17248788697)) (node (node (lf 927837191354318982) (lf 3391859) (lf 927837191354318982) (lf 927837191354318982)) (lf 7583703085) (lf 14027432139) (lf 61030076801067)) (node (node (lf 50031738724379) (lf 17046683653) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813337) (lf 990910679573217476) (lf 1007699)) (node (node (lf 2886000675) (lf 12080021528) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 999920078253867210) (lf 3252619))) (node (node (node (lf 1351813) (lf 3408193) (lf 1351813) (lf 1351813)) (node (lf 837765199746654370) (lf 136353804124246) (lf 837765199746654370) (lf 837765199746654370)) (lf 113812943986883) (lf 6913024067)) (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (lf 12550840499) (lf 7449862223) (lf 7584194667)) (node (node (lf 2214830101) (lf 14228185172) (lf 2214830101) (lf 2214830101)) (lf 66524279021593) (lf 122609976631495) (lf 140754200232120)) (node (node (lf 3557072931) (lf 109962437656616) (lf 3557072931) (lf 3557072931)) (lf 8523341883) (lf 14832853197) (lf 3260685))) (node (node (node (lf 368657) (lf 3473749) (lf 368657) (lf 368657)) (node (lf 11879686309) (lf 138554169589866) (lf 11879686309) (lf 11879686309)) (lf 4899528773) (lf 1603340847549022244)) (node (node (lf 83418980732527781374738436) (lf 139269) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363464594523139899412) (lf 941365585509941392) (lf 138554371571884)) (node (node (lf 8117414157133615939732) (lf 17046757502) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178124558541550665770) (lf 48933972287513) (lf 1711436585126035516)) (node (node (lf 56628540153895) (lf 126455917625396) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 1826911) (lf 3375385))) (node (node (node (lf 918828892453732484) (lf 3342687) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449600047) (lf 120410416455883) (lf 8121098343)) (node (node (lf 118208171532435) (lf 14227767301) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579666835947542) (lf 14430134467) (lf 140203773485287)) (node (node (lf 10671579287) (lf 14362484822) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 51133398278171) (lf 141304358756543)) (node (node (lf 8486285992611741450374) (lf 139650191573046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5033730115) (lf 14967038111) (lf 3260711)))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 117661971955796) (lf 58827831894059) (lf 58827831894059)) (lf 117111478853827) (lf 1153043565163249872)) (node (node (lf 401425) (lf 3539315) (lf 401425) (lf 401425)) (lf 1466419) (lf 14027432133) (lf 131407546245323)) (node (node (lf 10404368998033204142098) (lf 1187975) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639543) (lf 990909030104334484) (lf 1666398938913718322)) (node (node (lf 6644129827) (lf 14227767320) (lf 6644129827) (lf 6644129827)) (lf 139100906021045) (lf 999919527894007962) (lf 3350935))) (node (node (node (lf 188423) (lf 3195205) (lf 188423) (lf 188423)) (node (lf 3288703019) (lf 128657491050586) (lf 3288703019) (lf 3288703019)) (lf 127007486189767) (lf 15772475619)) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (lf 12282388643) (lf 13893198023) (lf 68726792478765)) (node (node (lf 6241361941) (lf 14630838362) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 999917878962176150) (lf 8389615675)) (node (node (lf 88253503491431971867082756) (lf 126455112319016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341871) (lf 139103053766869) (lf 3211535))) (node (node (node (lf 630789) (lf 3408215) (lf 630789) (lf 630789)) (node (lf 15906349229) (lf 17046683760) (lf 15906349229) (lf 15906349229)) (lf 114912455614601) (lf 131407143526599)) (node (node (lf 810733704834072708) (lf 196613) (lf 810733704834072708) (lf 810733704834072708)) (lf 103916265447589) (lf 5704933443) (lf 62129856929871)) (node (node (lf 6375612447) (lf 11275477032) (lf 6375612447) (lf 6375612447)) (lf 105016045559987) (lf 119311441764553) (lf 140754468700348)) (node (node (lf 88859811084653856798556166) (lf 138550545711156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1144019321196298398) (lf 69825364451407) (lf 3490073))) (node (node (node (lf 647199) (lf 3424613) (lf 647199) (lf 647199)) (lf 12819243183) (lf 120410416439491) (lf 6912811049)) (node (node (lf 963857191810515078) (lf 14630469637) (lf 963857191810515078) (lf 963857191810515078)) (lf 101717107957927) (lf 8043744303020015894674) (lf 140203773485231)) (node (node (lf 14966579351) (lf 15436226662) (lf 14966579351) (lf 14966579351)) (lf 8389107771) (lf 104576584825608357357961290) (lf 140754602934462)) (node (node (lf 26940786663433) (lf 119859250413626) (lf 26940786663433) (lf 26940786663433)) (lf 14161584323) (lf 140202699612375) (lf 3457321)))) (node (node (node (node (lf 873787397950718084) (lf 3522871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10994736881380318601250) (lf 14227996756) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 954873085387358340) (lf 1153043564894748832)) (node (node (lf 1450129) (lf 3424633) (lf 1450129) (lf 1450129)) (lf 3557187603) (lf 15906480325) (lf 131407411765419)) (node (node (lf 120407194820755) (lf 12080021511) (lf 120407194820755) (lf 120407194820755)) (lf 3825639465) (lf 52232775720983) (lf 15168323762)) (node (node (lf 11476983971) (lf 15704342552) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 51133398294557) (lf 3514795))) (node (node (node (lf 1237127) (lf 3227975) (lf 1237127) (lf 1237127)) (node (lf 7315267629) (lf 139652607492186) (lf 7315267629) (lf 7315267629)) (lf 127008023044291) (lf 15772442787)) (node (node (lf 29138736029715) (lf 3441023) (lf 29138736029715) (lf 29138736029715)) (lf 6863008549520194945170) (lf 16040714439) (lf 68727060930605)) (node (node (lf 12684861595) (lf 15704580202) (lf 12684861595) (lf 12684861595)) (lf 136351858458792) (lf 1777753) (lf 8255266907)) (node (node (lf 99517413531813) (lf 138549740404776) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 14832804045) (lf 3326223))) (node (node (node (lf 1417361) (lf 3359067) (lf 1417361) (lf 1417361)) (lf 3288719399) (lf 972888033719779464) (lf 130857387704486)) (node (node (lf 47830433718291) (lf 12080021509) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163571348) (lf 5839151123) (lf 69826572574767)) (node (node (lf 4228112407) (lf 12215001142) (lf 4228112407) (lf 4228112407)) (lf 105015911276715) (lf 136903762043081) (lf 1720444884832075870)) (node (node (lf 100617059377319) (lf 116560447045686) (lf 100617059377319) (lf 100617059377319)) (lf 4228358177) (lf 12913148743045081579550) (lf 3277083))) (node (node (node (lf 1433745) (lf 3391851) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 981897982156300482) (lf 991305)) (node (node (lf 31338296188951) (lf 15704342533) (lf 31338296188951) (lf 31338296188951)) (lf 105015642742935) (lf 51133264076821) (lf 1144045712696983726)) (node (node (lf 2214846489) (lf 1187952) (lf 2214846489) (lf 2214846489)) (lf 68723570860077) (lf 122610379350219) (lf 17249067257)) (node (node (lf 101716168335525) (lf 136351925076026) (lf 101716168335525) (lf 101716168335525)) (lf 15235342531) (lf 140202699579599) (lf 3260715))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x297e33486791485 0x2986522866714a5 0xc8c4e14a6394be 0x299618582dd062e) (w 0x299e50d866f143d 0x2792534c32b1355 0x78c3304a6b8cde 0x1982537c43914db)) (q (w 0x13c400f4a7183ba 0xc5c3914a7389de 0xfe41fa86a294eb 0x29e63cd88b294ef) (w 0x1edc03d4a7b8e8e 0x1eda53fc78b14fb 0x2c03d87891156 0x2a0e0e881d31503))) (q (q (w 0x14d2542c4770809 0xe1c3a44a878872 0x1d82545c6b91513 0x1c6c5364a8d8776) (w 0x11ec2fd858e94db 0x1b1c362806e951f 0x2a4e3bd87749523 0x205a54ac77b0ee5)) (q (w 0x2a6644d8a979176 0x16c3c288a90f51 0x7a54ec00b1537 0x1aa254fc63d0c7e) (w 0x2a550c63d08fa 0x1e2c3d547858f0a 0x2a8e3db87ab80b6 0x2a9637b86f5011d)))) (q (q (q (w 0x1aac12b849500dd 0xaf400f4aa78d4a 0xe6c5484aa98576 0x16ee2dd806e9557) (w 0x2a6e00581b51535 0x140a556c7a31091 0x1e240054aaf8a7e 0x1c7a558c78b0186)) (q (w 0x203c1654ab38c6e 0x12843514ab58f32 0x2ae65568854956f 0x164255dc0e505dd) (w 0x5e42c84abd8246 0x13ac38f4abf86d2 0xf3430087789583 0x2b1605e85029587))) (q (q (w 0x2a0a43dc88b10f5 0x2272541c0eb01d2 0xf2c0474ac79162 0xd742c84ac9879a) (w 0x12543a94acb8e3a 0x2b3e24a8594959b 0x7a568c24d00dd 0x2b562018ad38c76)) (q (w 0x21f256bc285011d 0x1a4243ec8ad1176 0x1a4a56cc6270d66 0x1aaa56dc6270d5e) (w 0x12fc0474add845a 0x12fc56b4adf8df6 0x2b8612e821a95af 0xb2c1f380fb05dd))))) (q (q (q (q (w 0x1e6c406882d1036 0xa6445c88bf0f46 0x13942ac853695c7 0x1e24314800a95cb) (w 0x124c5664ae78f16 0x2ba60698512959b 0x2bae14d837d0591 0x1ffe3ef88830ffd)) (q (w 0xc00081150436 0x14e2576c05500a6 0x10e42af86610e32 0x2bc6148890295df) (w 0x2bce15683330609 0x14e2563cac7101d 0x141257ac4e50aae 0x188c38b4af789aa))) (q (q (w 0x2be629184250cc2 0x136c2e8842b0a45 0x20fe44c883e95f7 0x23aa57ec4390cc1) (w 0x241c57fcaef0d06 0x37407288f30d02 0x22fa580c8fb0392 0x2c1642c8b039142)) (q (w 0x1e8c42a888d15f1 0x2bcc46f82c7101a 0x174426d8681120e 0x1f3408b807b01da) (w 0x1e3c3c887dd0f72 0x1fac3f687ef0f16 0x23ec58088e303b2 0x940018001118e)))) (q (q (q (w 0x37402988cf004e 0xd2c0e4810101fe 0x994576834d068a 0x2bd2163c66d02b2) (w 0x9416643458872 0x23a1a5c29b004e 0x234446483c7078a 0x2bb615a8309069b)) (q (w 0xd3c57cc7a31041 0x4543a181169603 0x2c2614d82cc960f 0x2c2e579834b11bd) (w 0x3740e78aff11f5 0x2bfe0e48681120e 0x231c03c866d03b1 0xdcc1a740798006))) (q (q (w 0x1e403d826b03b3 0x1d0c40687a31042 0x45408b829b0696 0x1e443ee87b90fde) (w 0x1f3446f878b0f1e 0x3b457987c90f96 0x1a044838aff11c6 0x233c00088c711e6)) (q (w 0x3fc0ac80dd00a6 0x1fb203cc2c70392 0xadc00f4aff9132 0x2c3646480210572) (w 0x23dc47784db0a09 0x1ddc39385e70ac6 0xeac1d7890f0efe 0x1c9a587c029004a)))))) (q (q (q (q (q (w 0x2c3c1f24b118ac6 0x1e643cf882f10a2 0xdcc585880f1026 0x2bcc46f8aed11ce) (w 0xdcc587834e9627 0x1e8c3cf882110a2 0x2c2c14d880d1026 0x2b42587caf311be)) (q (w 0xdb43aa85c70942 0x242c3c08ad18eae 0x20341688371070e 0x9b43b088b90f46) (w 0xf243db890f00f6 0x1f74184878b0756 0x2c3c4738115056a 0x940108001118e))) (q (q (w 0x234402988cf004e 0x72457988df021a 0x1cdc4854b0f894a 0x1cc44854b1591ce) (w 0x2c5e3bf8781121e 0x23bc2b18b198e4e 0x204c3cf88510a0a 0x2c3c3878711059a)) (q (w 0x241c57988df1626 0x1e407288e30d02 0x9c01282c703f2 0x3fc0ac80dd0052) (w 0x14f203cc1c90202 0x22ec45c42c78bee 0x23a589c89b161f 0xdbc0bd877904fe)))) (q (q (q (w 0x234446485ed1592 0x243c39d88f69637 0x155429b85ed0bc6 0x2b8c3b04b1d89ca) (w 0x240c48783870db6 0x1e043bf88df1216 0x15743968727066e 0x2c8619b872c963f)) (q (w 0x204a591c8b11095 0xb344288b2590e2 0x2c8447788df0a0a 0x9c012855d163a) (w 0x2142593c70f0052 0x2cae2828b298f3e 0x2cb615683310609 0x1c8a597c763121d))) (q (q (w 0x19e44814b319626 0x1e6444e87229667 0x240a59bc84b166b 0x23ea59cc8eb0d0a) (w 0x19c44754b3b8cd2 0x23ac33d8902967b 0x2c7c47d8aef167f 0x2ccc4838b270392)) (q (w 0x3fc06e82e905d6 0x23cc03c88db0202 0x1e8c41081d8963f 0x9ac132834b101a) (w 0x45c0ea829b0e86 0x237c3ee87ef022a 0x1f34596878b0f22 0x2c7c47180ed0f92))))) (q (q (q (q (w 0x14c0018001118e 0x72407f815901ba 0x20520ecc07911b6 0x16b42c847918f42) (w 0x173c2e988f70f9b 0x2bec03d47ef8ec6 0x1e3c3ee87b9022e 0x7543f587ed0f16)) (q (w 0x208442a834f04ca 0x231c168880d0f46 0x9c01280030002 0x203a3f6c053119e) (w 0x237c1668815966a 0x9457dcb2d1043 0x72406e8b1f804e 0x76407288e311b6))) (q (q (w 0x2c9e07f810100f2 0x9b43d188b90ec1 0x1edc391807b1136 0x1f74252890f0f16) (w 0x239c08a8aed0792 0x2cb418488df0536 0x14c4678001118e 0x236c59382970392)) (q (w 0x1e40ec80e511c6 0x3740ac80ff0202 0x1db43b0890e964f 0x1e8c32f88b90da2) (w 0xb443f6880d11f6 0xad439488e706e6 0xc1446f82970e36 0x241c19a8af3060e)))) (q (q (q (w 0x7240138025164e 0x76407288e311b6 0x56407f810100f2 0x2054164476d81ba) (w 0x241c0138b2d11be 0xd241a18307066a 0x1fac3c587dd022a 0x231c1d5826b03aa)) (q (w 0x72402980030002 0x1f32001c8e311b6 0x72458f41d589ce 0xd2638888e311b6) (w 0x1cf4485877d121d 0xad439488e70e6e 0xd244838335060a 0x39447180030eda))) (q (q (w 0x72403c88db03b2 0x40407f815901ba 0x1e6368865e8007 0x7662ff8601011d) (w 0x205c3d1889b0e45 0x17b4597434985da 0x13942aa85370b9e 0x22e4425850511de)) (q (w 0x226c44e87a30f32 0x1c8c3b6c029004a 0x1fb657a88ea8f9b 0xd261a487150f99) (w 0x240a3e6c68111b5 0x78c57d4b1f8cde 0x14da57dc027004a 0x2c9e27285550bda))))))) (q (q (q (q (q (q (w 0x2cb446f829b15f5 0x14da57dc7cd03c6 0x1d8c2aa8b2f8b9e 0x2bec47d4b3589ca) (w 0x1e2c3ee8115163e 0xd2447180ed0f92 0x3740298001118e 0xc08080ff02b2)) (q (w 0x1dfc393434991e6 0x2c8258fc55d15f7 0x2a5c4064b418aba 0x9414c82cd05da) (w 0x2d0446f4b43804e 0x157c3934b459686 0x2d263398902968f 0x8c5a5caf103f9))) (q (q (w 0x2c9c4774b4d804e 0xbb438a8505169f 0x1e8c3cc88171096 0x945a687f30fea) (w 0x1c244814b4d8052 0x22fc0fe8b518ec2 0x206c3d1879b0fe6 0x2d4e0138023102e)) (q (w 0x23bc57285cf0ec5 0x1e6445c884b0a0a 0x7f43f987f50f46 0x9c012802315e2) (w 0x2d4c17687150052 0x2d1446d8b4d121e 0x2d162ac872695e3 0xf6453985ef0a6d)))) (q (q (q (w 0xc0c0ef81db169b 0x232401082ad15e6 0x240a5a9c55d066a 0x22e45aac7610db6) (w 0x237c584880d0f46 0x9c0128b531613 0x2d5e58f890f0682 0x2d66014802515ed)) (q (w 0xc14586843f14d9 0x2d5c47d8b0d83c6 0xccc3964b57866a 0x942ae8b0916b7) (w 0x2c2658f890f004e 0xc0c0f581e91699 0x841568af30666 0x2d2a5a6c55d1192))) (q (q (w 0xb3440787990fea 0x2c7c5a688df0536 0xd0401380250046 0x2d5c46d8b0911f6) (w 0x2c3619a8b0c9613 0x1e2c3ee8b090229 0x2bc447180ed0f92 0x3740298001118e)) (q (w 0xc08080ff02b2 0xd264798349120e 0x29fa578cb0f1019 0xabc58d87dd094a) (w 0xec448788e7022a 0x446383b5075a 0x29fe0868053119e 0xab4584c3310605))))) (q (q (q (q (w 0x237c46d8a7f11c6 0x203c3fb82d103fa 0x227445187990f3a 0x8c1f083df0e46) (w 0xeac0be8027004a 0x2c6e45888ae94ff 0x2a942404b4b913a 0x1de41fd8493096e)) (q (w 0x16442cb853d02f6 0x234446484ed0bee 0x2d5e3348906969b 0x3fc0ac80dd14fd) (w 0x23cc48380030202 0x22ac3e44b5d8692 0xed408a80ed0fba 0x14c00088c7075e))) (q (q (w 0x2c7c4874b5f82b2 0x240a5b0c8f316be 0x2d2446d4b638cce 0x1d7c36e89029693) (w 0xd245b08b5c96cb 0x2d7620c850e8693 0x1ddc39a877d1215 0x2d365a685ed11ee)) (q (w 0x13b42d885e30b21 0x1cc439d890b11ee 0x1d0c3ee811696cf 0xf243e488e70f16) (w 0x205c17688e301da 0x23bc28288490f46 0x2d9c4878b27169a 0xa40128001118e)))) (q (q (q (w 0x56408680dd00a6 0x2d36388870f11e6 0x2da62fa847b0b2d 0x40407f817d1699) (w 0x241a1a4c3490006 0x56406e8a7f16c2 0x23cc001810101fe 0x2c2446d43498692)) (q (w 0x237c1488a7f855a 0x9c1bb8aeb07ca 0xa4419888da9613 0xdc416883e511be) (w 0x239c15a830306d2 0x1e6c40788311612 0x242c44e889f0f32 0x943be87231206))) (q (q (w 0x1bec59d4b09804e 0x1dd42f885f3011e 0x2c2446888c90eee 0x203445d888c9613) (w 0x239c5858b4d8e2e 0xc24576862d052e 0x1bec14188ff11f6 0x23dc0478aa509b6)) (q (w 0x1dd42f385f10be6 0x1dfc46888c90eee 0x236a552cb09120e 0xc1c48183350ce6) (w 0x23c37d828311f6 0x1ddc3ba85f10be6 0x19ce3bf88d11192 0x1fba584c3770e95)))))) (q (q (q (q (q (w 0x141447b88ef09ce 0x212c3b185210ba6 0x22743d187991172 0xa401287231136) (w 0xd2408080ff021a 0xab419983028fdf 0x158c28288ee9617 0x943b187270a42)) (q (w 0x1e8c45c87810052 0x204c3cf8851101a 0x2dae269850496c3 0xdcc14b836911cd) (w 0x2d8416882cd06e2 0x2a944878027004a 0x2db606e8b0b11be 0x16a43da88a910cd))) (q (q (w 0x174c131850500f6 0xf943a585210bb6 0x22cc42887610ec6 0x1e6c3cf88b9105e) (w 0x204440987a30f32 0xe1c168880d101e 0x2c2c46f8b6d1216 0x9446387ef120e)) (q (w 0x14c4678029004e 0x2a94487815900ae 0x3fc08080e511c6 0x15e1a480dd021a) (w 0x1be4290c66f11f5 0x17c43be87731206 0x1d2435c890290cf 0x1c8c44e8799115e)))) (q (q (q (w 0x23c433890b06ee 0xf241e783d111ce 0x234446487ef121e 0x394471810101fe) (w 0x2cf23f7c0570692 0x12d447d861f0ace 0x17c43b989030df2 0x23241e783d1011e)) (q (w 0x1ca2552c78111a2 0x2db63c08b3d8666 0x239c468802115a1 0xb4414b829b06e2) (w 0x2d845b688df059a 0x943c08aa5121e 0x1d22568c17d004e 0x22cc3b083e50e0e))) (q (q (w 0x1e643cd88b9105e 0x212c4268b618f46 0x945b54b6d9092 0x158c3964b6f8052) (w 0x2db45b788ef16e3 0x2dce3bf890f1206 0x9c4460888b1009 0x1edc03d86df0ec2)) (q (w 0x1f7425282130f16 0x239c08a834d06da 0x2dcc1b8837707c6 0x446382ad0666) (w 0x240c0868053119e 0x20425bac77f121e 0xb44406880f16c2 0x2d860138025070e))))) (q (q (q (q (w 0x243c5b08b7511bd 0x23ba5bac77f1206 0x1e7c4288b6f1622 0xe1c1684b779026) (w 0x2dd459e88df16ee 0x1fbc4838ad11216 0x5640868027004a 0x238c001810101fe)) (q (w 0x15e02b834901ca 0xb440fe8a7f11bd 0x1e643ce880f0fee 0x94011889d1146) (w 0xc0a3f7c3ab004e 0x236c4738335056a 0x1fd448781fd075e 0x203c5bb87990efe))) (q (q (w 0x241c58588df05a2 0x9401187ef0e46 0xda23f7c3ab004e 0x7f446d4a7f872e) (w 0xf841ef87ee95a3 0x40407f80dd00ae 0xd2407288e30006 0xc0c19887cc8007)) (q (w 0x944108057855a 0x164a3e6c711004e 0xd342d885e508f6 0x1ce447388f711fe) (w 0x23a1a6c73d0e76 0x243c1e783d110ce 0x1fbe46888c9069a 0x1cc447383c9121d)))) (q (q (q (w 0x2dd648588678e6e 0x1e045bb47ef8fde 0x237c39882cd1216 0x943398b0b121e) (w 0x243a339c711004e 0x19cc5ba8aa5069a 0x241c3f787cc869b 0x43406e8003069a)) (q (w 0x238c08080ff02fa 0x1d8a001c34901ca 0x1d7a07fc7a31172 0x12b43af43498dba) (w 0x3fc406434d8a46 0x78c33388fa81ff 0x1f362b2872c8ce7 0x1fbe0298001160d))) (q (q (w 0x2a963bd8723120d 0x2c1e1f48b51121e 0x1f725bac5ed0eed 0x45c3db8b799156) (w 0x15743934b7b80f6 0x2c1c391890716fb 0x20c43e787a31172 0x1e7c45287d30f36)) (q (w 0xabc1b44b078fae 0xddc46f88e716ff 0xf9c5c0c371070e 0x1e6c4188b83821a) (w 0xbac583890b0fa6 0xed45a883e8970b 0x239a552caa5121e 0xa6415088df14fe)))))))) (q (q (q (q (q (q (q (w 0x243c1da82ed052e 0x2a960868aa516ea 0x1c8c5a8c77f120d 0x141457288ee970f) (w 0x173c38a89071713 0xed43b182ed0e46 0x945c38b8b921e 0x7625c3c0dd0052)) (q (w 0x1dd43bb836f04fe 0xf9c1d688e7055e 0x945c082d111be 0x203c46888c9004e) (w 0x1e6c41887d10f32 0x242c5c38b8b0fa6 0xa40128b85154a 0x22e440b810d01ba))) (q (q (w 0x1e6442587cf0f46 0x1f4c3cd88310fa2 0x7663eb879f114a 0x2a963b184af0ec1) (w 0x1ec2528ac9121e 0x4543ee878b0f6e 0xfa41bb825f11ce 0x233c00088c707ce)) (q (w 0xeac46888c900a6 0x22e40ac8b071216 0x1e6c41887cf0f46 0x2b92583c3ab0fa6) (w 0x239c4778ac90bfe 0x5e41ed4ac98a0a 0x1c541508ac8970b 0x23444648029004a)))) (q (q (q (w 0x2e22564c3ab05da 0x1d8c17685cf0e2a 0x1c8c4838ac9121e 0x22940ec83ab160e) (w 0x1e7c40b88b91096 0x1f443eb87a30f32 0x94011810b0f9e 0xc5400180dd0052)) (q (w 0x15445a741d991c6 0x2c1e59088da9593 0x1d8a5a7cac916a1 0x20b43d188b9165e) (w 0x141c2ce88f696a3 0x14dc47784d109da 0x212c3b185cf15ca 0x20bc3d187991172))) (q (q (w 0x242c5c18b87905a 0x243c59989070f02 0xc540148025169e 0x14fc3934b898a7e) (w 0x2e3639389069717 0x2e4629f8b8f9592 0x17bc3108143030d 0x139457a853708a6)) (q (w 0x13942e0850f0a26 0x15442a988ef11d6 0x2e34229c53f11a2 0x2d445c14b938a7e) (w 0x2e56450883096a3 0x23bc425859d0a0d 0x13b4272879911ee 0x2e0c5a8882f09a2))))) (q (q (q (q (w 0x2e444878b931216 0xc5401480251712 0x1e044834b518a7e 0x201c1494b339666) (w 0x20b43ed83e90f0e 0x22e41a087a3022a 0x1d8c1eb81cf03a6 0x10e42e7817911f6)) (q (w 0x233c0008af50a6e 0x243c471805500a6 0x22a43ed4b8389ca 0x1e0a5c8c8071713) (w 0x2e4e5a78b330e42 0x5e41ed827d06d9 0x23cc48388ef15ca 0x2e661488b06972f))) (q (q (w 0xfa41c388df1206 0x14fc471831507ce 0x2e4c4838b331216 0x2e4c4838b8711e6) (w 0x2ccc4858b4f121e 0x14fc4798029004a 0x2e0c21c8520970f 0x1e6c44f452195ea)) (q (w 0x23bc29088ea9707 0xc542a885531592 0x2e1c5c6853f11c6 0x56406e82eb16a2) (w 0x76429f88e30006 0x10e459d42eb91e6 0x22ec416452195ea 0xbb41f38817902e)))) (q (q (q (w 0x143a5a8c2a106ee 0x14844754b878836 0x14862a8855311de 0xbb41b8829706d1) (w 0x1e6c416881b07ce 0x1d8c45c88bf0f46 0x2d444738ae50b9e 0x148448387811216)) (q (w 0x2e4e5a7890f062a 0x20b41f3837106d1 0x2e7621c853a9737 0x2d543b188fb0b9e) (w 0x22e43d18b9a973f 0x23ac46f82af173e 0x2e4c477854f1686 0x2d444738b4f121e))) (q (q (w 0x148448387811216 0x2e4e29f8315021a 0xbb41b88297172d 0x1e6c416881b07ce) (w 0x1d8c45c88bf0f46 0x238c4778ae50b9e 0x2e5e4798907121e 0x1e8c4168b9907d1)) (q (w 0x237c5cf89031172 0x2e5c2a78b4311d6 0x2d3c487853f120e 0x2ccc4858b5111ce) (w 0x1484471831511e6 0x238c479810d1726 0x19bc33a82929667 0x96c3d1882d07d2)))))) (q (q (q (q (q (w 0x23ec3b1808f1172 0x12f421c85cf0bde 0x1544678af50a6e 0x2bd627288d11192) (w 0x4543ed8787100e 0x114c475890b16a2 0x439389070aa6 0x114e29f831500a6)) (q (w 0x114c47785511719 0x2e3c48744538a7e 0x2e72229c53f08a6 0x23bc2a788eb0bda) (w 0x23cc59984529687 0x2d3c5ba445391c6 0x114c1d58b5f121e 0x56406e81d905d6))) (q (q (w 0x1d820ecc8f30006 0x21c43eb42eb9606 0x1c8c08588a508a7 0x14fc5938b429607) (w 0x2d0e2f185369667 0x14145ac84d111ee 0x2d66458880e96a3 0x237a5c6c66d11f5)) (q (w 0x2e3e29f834b16b6 0xfa42eb826300f5 0x22e441787610ec6 0x203440787a30f32) (w 0x2e3e5c788cf118e 0x243a5c9cb59105d 0xf9a5c7cb4f171e 0xd2c1b98811172a)))) (q (q (q (w 0xccc3954b9591be 0x2e6641783e6972f 0x23cc5c78b971729 0x374081853f120e) (w 0x1f2c3c787b90006 0x1e2c3ee8117022a 0x76417380ed0f92 0x14c0ac8001118e)) (q (w 0x2e563c0890a971f 0x2e5a5cdc3e706ee 0xd2c46f8b9b0aba 0x1e643cd880f1062) (w 0x8c08587d10fa6 0x2ab445c434b804a 0x2d4e3ad8b52955b 0x2d4c5cdc77f121d))) (q (q (w 0xc8419488df11b6 0x1ca25a9c34b0682 0xa040474ba18616 0xc2c5a987289747) (w 0xc06e8b8f0696 0x1e2c3ee811511e6 0x76417380ed0f92 0x14c0ac8001118e)) (q (w 0x2d7c5cd434b920e 0x2e325a9c34b120e 0x236c5af890f1666 0x14fc5a9872b066a) (w 0x764483834b11e6 0x2d643e84b5381ba 0x94011810b05a2 0x2d4c1908b8d804e))))) (q (q (q (q (w 0xeac1a18b0b11be 0xc06e89070696 0x1f243c587dd022a 0x231c0ec82e701da) (w 0xd2e02981590002 0x1544477853f15e9 0x2b24487855311d6 0x40c564890f16be)) (q (w 0x201c479800301ba 0xb9c07687c70f0e 0x40ac88c703b2 0x78c59647c78696) (w 0x1a1e34388db100f 0x2bd601280231605 0x237c59681e31675 0x2cb6197832711b6))) (q (q (w 0x10e432e4af595ea 0xc06e8af49677 0x7663e3834b03b2 0x17fc1a5c6f90ee5) (w 0xa4458388de8f8f 0x20b41f383e9070e 0x243c3b188b90f46 0x1e043bf890b1206)) (q (w 0xa4441783ea960f 0xcd440788db0f32 0xad41c3830305a2 0xebc58588e711be) (w 0x242c481890f0756 0x1c9c3c0877f160e 0x152c28f8103120e 0x37401380250a7e)))) (q (q (q (w 0x2dea583c0e511c6 0x1d842ed85d304c6 0x233c00088c70ec6 0xf244734b5380a6) (w 0x1dec4858b8106ee 0xf9c1f48b53121e 0xf241b44b7b821a 0x2cf446f4b81856a)) (q (w 0xdc45c088e706e6 0x78c32f4b8f821a 0x23fc46d8637174b 0x1bac37381fd11f6) (w 0x1e2c3db807b04da 0x174c36881170fba 0x1d8c5a987610bb6 0x9c0118001118e))) (q (q (w 0x1e8c45c8053119e 0x1f543ce87f70f9e 0x1bae01180250216 0x2e343758b8f121d) (w 0x20c45bd8b3d11be 0x1f4c3d1879b1172 0x94011810b0f9e 0x158c5b788ee8dd7)) (q (w 0x78c5b188fa8f6f 0xca446f88db15e6 0x238c58386eb0642 0x56400181d901ca) (w 0x29e442646eb81ba 0x239c15a83688f9f 0xc845c683710686 0x20421a1c3ab021a))))))) (q (q (q (q (q (q (w 0xd0c46f47d594f2 0x37437583ab1616 0x76458380e511c6 0xcb458143438006) (w 0xd0c57a89068dd7 0x76407288e3160e 0x23ba0ecc00301ba 0x1fde2a78343963a)) (q (w 0x23da53ccb211691 0x14e439d8af589da 0x14fc5998439121e 0x29e2581c7f711d6) (w 0x23cc58188fb0a7e 0x2d1a53cc0dd03b2 0xf9c1c3890b0f02 0x1e6441787f711d6))) (q (q (w 0x9c01282cd101e 0x2d3c39347f78e22 0x1fdc29f8b5f121e 0x23cc0818a7911be) (w 0x1fde0ec80dd0006 0x241c5648b67121d 0x76408680dd0fee 0x14141a147f791e6)) (q (w 0x42c3e887991096 0x1c3c01480250046 0x23cc00180dd062a 0x1f24463800101da) (w 0x7643f787dd0f16 0x243a3c5c7f702b2 0x2c6448347c98e62 0x76429f87dd8a96)))) (q (q (q (w 0x2e043e447f78f16 0xdc41a388e70722 0x237c58583ab07ce 0x1e6c4078831059a) (w 0x42c3e887d30f32 0x14c01380250046 0x14e086871100aa 0x2c5202ac7311729)) (q (w 0x15448783c90ef6 0xc845d088df1616 0x1f6c3c3882900a6 0x1bac48340538fde) (w 0x39447187f700a6 0x56400181d90f16 0xe06e80250046 0x23aa029c53f1641))) (q (q (w 0x1e8c45c8b9f0d12 0x240c14883e9105a 0x15629f805311b6 0x1e044858b611205) (w 0x15602a81d991be 0xe1c1f38b9305a1 0x19b446d8b2111be 0x2ccc3be88fb1216)) (q (w 0x9c0128055121e 0x1f543a540558a7e 0x1541da8b9a868f 0x23cc081810101ba) (w 0x14fc39640559716 0xcd439643918666 0x1e2e14083d88dd7 0x243a0ecc39103b1))))) (q (q (q (q (w 0xb420ecc1d9169e 0x1fcc40681fd07ba 0xe4601380250046 0x173c2eb8af50a6d) (w 0x1e8c45c8b6507bb 0x72419a88db0722 0x129415a8aed0606 0xedc1d7807b11ce)) (q (w 0x237c29f88cf118e 0x1ee45cd83ab1616 0x57c07687cb0f1e 0x37400088c703b2) (w 0x15447188f30206 0x40e374875e80ab 0x148202ac0551715 0x15448388f301ba))) (q (q (w 0x766091836e80ab 0x148602a853f1631 0x148448385510685 0x15606e88f300aa) (w 0x40402a87dd160d 0x1ae432740558a7e 0x1e0448589030c4a 0x1d8c45c87a310e6)) (q (w 0xa4013843911f6 0x2b9429c8b3f0b9e 0x40647980dd09ca 0xd0e014802516a1) (w 0x2b742ce84650af5 0x1c642768a7311ee 0x239c29b88ff09a2 0xddc2e786d10daa)))) (q (q (q (w 0x845b687630ec2 0x1e8c45c885f1192 0x242c48183431092 0x37408088ef0f02) (w 0x2e6c47980550006 0x1d1a001c8f30aba 0x196438f41018d72 0x23ec0f48a730a72)) (q (w 0x1e8c1ee88b90206 0x236c3dc839100f6 0x237c19a878f0392 0x2c2c18187cb0612) (w 0x239c47180ed056a 0x231c1d783b5076e 0x232446780210002 0x57c1d588f301ba))) (q (q (w 0x23cc2ae8b9b0006 0xe1f984448003 0x23cc2ae80010e4d 0x3b6185872c8003) (w 0x2c3447d86711205 0xc5419488e311b6 0x40e076855f11d6 0x21c8c30b0e55)) (q (w 0x647980dd0206 0x2df2081c4ed1685 0x157407643dd962e 0x23cc1ee80008a43) (w 0xf761c38b8c8003 0xf7446f87b716b5 0x42c3e887991096 0x1e0448580250046)))))) (q (q (q (q (q (w 0xcd40e48ad087bb 0x1fd415a83030612 0xebc1f0879911ce 0xb445b0880f0756) (w 0x9c0128023070e 0x7f433988da87c3 0xf8c42587990fea 0x158c4778b7316de)) (q (w 0xccc5ad83ab0392 0xf8446f8b0b15e6 0x242c481890f07ba 0x9c01187810efe) (w 0x1ab432741fd91c6 0xa4013875507bb 0xe1c389890b07c3 0x204c16882cd06e2))) (q (q (w 0x21443ce879f10f2 0x2cf446f8b6f109e 0x9c012856311de 0x37402a81fd0e4e) (w 0x7f600080e511c6 0x23bc5aa8aad16dd 0x23ec3bf8563121e 0xeac19488db03c6)) (q (w 0x3b60768b0b15e6 0x3b6076832111bd 0x1ca2339c37d06a1 0x7f4185805501da) (w 0x37400080e511c6 0x7f658b8b3c81db 0x9c0128b770599 0x7f446f8b170e22)))) (q (q (q (w 0x3b458b8ba111c6 0x602a800101ca 0x3b61a18b3511dd 0x7f6593834311dd) (w 0x7f448783b501d9 0x226c3d188b911e6 0x1c8c44e87991096 0x1efa076c907063a)) (q (w 0x21bc0fec07b0f2e 0x3b42ad8b388687 0x15406e890711e6 0x1a1447540ed8002) (w 0x240c34287ed0872 0x23bc33488f311f6 0x19bc34388fa8dd3 0x238c46f80dd1206))) (q (q (w 0x3b6000890701da 0x42c1ef87150ed9 0x203c3eb82d1059a 0x227445287990f3e) (w 0x9c01280230e46 0x241c47980ed064e 0x3b606e80550002 0x1e6442585050dd1)) (q (w 0x1c3c0148025113a 0x15400089070e46 0x241c19680ed01ba 0x45ab40ed8002) (w 0x144c2b088ea8d0f 0x163c56a80d30cfe 0x23dc27385ad0e3e 0xeac3b185cf0ba6))))) (q (q (q (q (w 0xab434388fb00ae 0x374464802111be 0x1e8c45c80e511c6 0x212c5b788ef1136) (w 0x3b4391889d0f32 0x1a1e02a8001120e 0x1c7c47d863711fd 0x240c27386db0daa)) (q (w 0x1d8c3b085d311ee 0xb34168829707be 0x2dbc08588ef0d0e 0x22e4407884b0fae) (w 0x22943d187990f3e 0x8c391889b113a 0x3b402a8027004a 0x1d22343c001120e))) (q (q (w 0x240c1bb86e98d72 0x242a3b6c77d1216 0x18742cc85c11612 0x17c43b68773096a) (w 0xf241e788e7011e 0x1db646888c907a2 0xe1c485877d07c1 0xb34168871306e2)) (q (w 0x5f43b6805711be 0x1f5c5b7810b11de 0x203c4258875115e 0x227445287990f3e) (w 0x9c01280230e46 0x15406e8687121e 0x3944718001120e 0xf743ac410b81da)))) (q (q (q (w 0x21d45b788ef0b6e 0x1c8c44e87991096 0x20840148027072e 0x1cec473890b11ee) (w 0x9c012873d0e62 0x23fa1eec7110e1a 0x17c43a087730dea 0x242c04788e70efa)) (q (w 0x219c1e883c9079e 0x243c46888c900ae 0x42c388882107ba 0x15406e8027004a) (w 0x3944718001120e 0x3944718b2d01da 0x374000890701da 0x15645d88548003))) (q (q (w 0x148a02bc8a110b1 0xed43b140ed960a 0xf7658788ac8217 0x18dc32e43e18e8e) (w 0x1db600088d68d0f 0x22723c7c3b50ec1 0x109433247979646 0x1e760e486648f37)) (q (w 0x14ea3cfc2af1565 0x42a3dbc5eb086a 0x150c5b747bf8e76 0x1f2e21b865c8f93) (w 0x26ba2ddc5bd0b75 0x26da3e9c66b0cda 0x1f4c3ebca0b0d06 0x283c34189ba8fa7))))))))) (q (q (q (q (q (q (q (q (w 0x1f7634188ec8fb7 0x187a3f6c6671451 0x274050896f0aba 0x1fce33e89ae8fdf) (w 0x281a3fac7db0cf6 0x83a3fbc5670aba 0x139c2c8480f83c6 0xe9403483a29043)) (q (w 0xfd424884208747 0x1d961d78764874b 0x44c23584671539 0x8642bc8577021e) (w 0x21b44424829842a 0x213e03d86ed0f7a 0x259a42cc4ed16d1 0x159c4bf88678cf6))) (q (q (w 0x21d606482ca90e7 0x25fa43cc3870e95 0x231e4c188858cf2 0x148a467c6b30e8d) (w 0x1e1c3c248df884e 0x1e1e33d897e8f0b 0x29ce44288731305 0x29e62ad867f12cd)) (q (w 0x2ab626980c90a05 0x2b2610781e312bd 0x1c8a44fca7b113d 0x173c30e4a7b864e) (w 0x1ea63d4805a95a3 0xc8c14d83730591 0x2bb6334897695ab 0xbba57ac0c916d5)))) (q (q (q (w 0x199c4bf4b038532 0x2c362128526960f 0x1e22551caa300f5 0x31408247899156) (w 0x11440834b158302 0xbac40d44518a4e 0x31c54e42eb85da 0x244c46880910182)) (q (w 0x1ccc3598748962f 0x2c761d682ee9633 0x13743c24b2781ca 0x2cce15082ee965b) (w 0x20ca59ac55d12dd 0x190438f47a18f42 0x205640a82d09067 0x1c8a59cc4810b2d))) (q (q (w 0x1b343ac4b3f865a 0x2d2633c89829687 0x1d5a5a7c781118d 0x7a43304b518b62) (w 0x2d560f4866496a7 0x26c185831d1591 0x134c2814ac9813e 0x2d7e19b872896af)) (q (w 0x1d7a5b0c4f50249 0x1544064b638daa 0x2d9e19a880e96cb 0x14025b4c09f0136) (w 0x179c30e4b6b89a6 0x374585895e96db 0x2dde208850096e7 0x3da5b2cb650595))))) (q (q (q (q (w 0x2dee03e8917016a 0x49a5c5c0e50a49 0x15444d4b8d8172 0x2e562318966971f) (w 0x2e6e050809b08c5 0xb425cfc41112cd 0x181c3934ba18366 0x2ea61b8874a974f)) (q (w 0xcbc4ab8ac915d9 0x2eae196895295db 0x1094203845d173d 0x215442585230a02) (w 0x226c44e87a30f32 0x260c2a18bab0e46 0x28404d8605174e 0x25bc26985cf0b32))) (q (q (w 0x18e4569445d92d6 0x140242ac91711aa 0x104455cc5231572 0x223a569c4d3084e) (w 0x19025cfc8571162 0x20725d5c0190036 0x3625d6c85b10e2 0x2ebe02e88d501e2)) (q (w 0x1a8a59fc551167d 0x25dc4bd8bb18c6e 0x2cde59b85029767 0x2ed64618b290a01) (w 0x22fc40dc8a11035 0xed408582ed176f 0x2eee2af872c9773 0x2ef621c855f08c1)))) (q (q (q (w 0x25da5dfc0a10136 0x199c4bb4bc18cde 0x2dda5e2cbbf1787 0x2d8a3ccc7991096) (w 0x2f145a4484b8e72 0x117622e867b12ce 0x25fa34ec69d06dd 0x2eac38f445d88ba)) (q (w 0x2d8e14c82c89693 0x1d7a5bbc1b30591 0x2f1e3a38bc587ba 0x259a5e4c3dd0e95) (w 0x4025e5c977177e 0x40645c87a3115a 0x1e8e45b87910591 0x2c2244fc6b9113d))) (q (q (w 0xdf43a54b098e6e 0x1ae43a74bcd8e6e 0x2f4626d8b8a979f 0x22144c18b1108b9) (w 0x1dfc463445d8c0e 0x2a841b2859697a7 0x2f025eac71d08fa 0x21f43494bd78dde)) (q (w 0x6c0918b3890fb 0x233e39988ce97b3 0x2f6e39986b10e8d 0x255a5eec4e5150d) (w 0xbba197c32f1592 0x1a0c4ab4ac9976e 0x1ee403d4bdf96d2 0xbbc54182ec8f73)))))) (q (q (q (q (q (w 0x2f8654b88489507 0x13de00c801d09ed 0xed45f1cbad05dd 0x2f9607283151716) (w 0x1b6c21380ed0ebd 0x2f9e583897681db 0xb2a5f4c3af0ec1 0x14d2428c851164a)) (q (w 0x1e5c2804b2589ca 0x2aa6554822e8f2f 0x22225f5c7810c3d 0x77432f48899116) (w 0x1b4436d8bb297db 0x15dc3af884b08ca 0x22b445d885f1172 0x262c35c85d30e8e))) (q (q (w 0x1843bf897f0d9e 0x136c4c3873500be 0x19ec3338bca9767 0x231c5d9897f12de) (w 0x27430f89730b32 0x170422e80a114e6 0x2f2e15f871e9767 0x2ecc2e68beb118d)) (q (w 0x27402e806114e6 0x14f22e6c45d0142 0x29ce00d843f01ea 0x25ea5d9c0b70249) (w 0x1b6c36a89770c6e 0x2fbe350836e97d7 0x2ce25f8c7390ec1 0x2aa259cc01b0162)))) (q (q (q (w 0x1a8c352847d034a 0x20d440f41a58e3e 0x2aa606982de903f 0x2fce459881b05dd) (w 0x2e525eec55717b9 0x140c283854f080e 0x213440882cb0e2a 0xc8443c88b31142)) (q (w 0x28404d83870192 0x6743204b958e62 0x1c7c42a8a9f07fe 0x256c19982ad05c2) (w 0x261c46a8917172a 0x3c45d789531316 0x25ac29b85350efe 0x16642d6855d0fde))) (q (q (w 0x260c2e684ed08ba 0x2fca3f7c96f110a 0x2a7e14c8879061a 0x2fac4bd86cf0349) (w 0x245c03086d10daa 0x13b403f805f11aa 0x4043b041a592fe 0x262c39883b5034a)) (q (w 0x166430f877f12fe 0x257c4c380a1013a 0x22144c185cd0fde 0x165a080c45d12de) (w 0xed454f41a58d42 0x221459a89828fdf 0x1c9c4c141018202 0x16c40804b35910a))))) (q (q (q (q (w 0x19f44ab41018b9a 0x2ebe2d885cc972b 0x216c43888c30ebd 0x21de450887697d7) (w 0x257c5b4cb691729 0x1b5445c8761076a 0x1dfc456898b1176 0x1ac439985990e8e)) (q (w 0x25ec5d7898712fe 0x2ebe15a871e9173 0x22e643988b90e4d 0x1dfc5fac6ef0ee5) (w 0x2136450884c97ef 0x2fe63a387cf0a01 0x25fc5fdc6b90822 0x134c2cc854117fb))) (q (q (w 0x261c39885ad12d6 0x17345fb898b0b62 0x1176080845d1172 0x118423184330841) (w 0x16b422e89670ace 0x28404d88d500c2 0x1cc43a3445d8b9a 0x25fc22e8bc29173)) (q (w 0x2f0e1e4830888bb 0xb225fbc0dd0a4d 0x11744634bff8536 0xb401885169803) (w 0x1c5c5cf85229807 0x30161fa8480973f 0x16523dac8a90f69 0x189c5204c07827e)))) (q (q (q (w 0x10042404c098c4a 0x281a200c5910b26 0x251c0474c0b8cd6 0x13942ac8512981b) (w 0xa6c14c89da981f 0x304e1e887769823 0x305601680310a29 0x305e502866b1435)) (q (w 0x1c5a5d1c0411745 0xeb4176488f911e 0x306e18982a11833 0x36260ec37713f5) (w 0x307e17082dd0292 0x3086035806d0741 0x308e2e285c700dd 0x30962e585c900dd))) (q (q (w 0xd9c1b683c71719 0x149a5c6c2b50e3e 0x2d4a613c0e50a92 0x17743b14b538c76) (w 0xf52615c3c31853 0x2b921eac3d70112 0x1ba1ebc17502f2 0x163c12b813f159a)) (q (w 0x16dc3ab8821185b 0x1a43664c2f89ce 0x7a41844c3180d6 0x30d60f183009867) (w 0x2b6a41dc8a91075 0x2e45a44c378e66 0x1b2403686ca9693 0xd9c09f8aa68d93))))))) (q (q (q (q (q (q (w 0x136c50c46cb86de 0x30ee3338a1e9873 0x1cc43744c3d9436 0x285c2a58996987f) (w 0x310e2fb87789883 0x1d7a622c22d06cd 0x133430c4c478dc2 0x19840e482f09893)) (q (w 0x22c445787489897 0x313e0728996989b 0x6860d0819f06cd 0x20da628c19b0389) (w 0x1c545c548379156 0x315605e82ca98a7 0x2a62bc4390d0d 0x1cc43a447898f12))) (q (q (w 0x316e58d885698b3 0x1ccc62ec6b10e91 0x22c445786e898bf 0x174c26d8522915f) (w 0x16c43687b098c3 0x3141c782ca8f63 0x9bc13682ec98c7 0x31961c7874a84db)) (q (w 0x1ea633c24d0461 0x8941b347b58f6a 0x31ae0b9836898d3 0x2272636c67b1409) (w 0x22c443f4c4d989a 0x31be2e98a1890ff 0x2042638c679143d 0x313439148119142)))) (q (q (q (w 0x10e42ad845a989b 0x2206445888098e7 0x14d263ac30f1575 0x18dc3324c7789da) (w 0x18dc37886a298f3 0x11043324c7b88f6 0x31fe3388a0498fb 0x30d2640c06d0751)) (q (w 0x91c14a4c83856a 0x1c545868662990b 0x2c3617982ef0392 0x30121d2c0310749) (w 0xbc0e14c058922 0x70601781c08387 0x108a0e2c02f0389 0xc420e44238062))) (q (q (w 0x10860188420883b 0x71a0f7c04103dd 0x27c14a41c7805e 0x36e01680da852b) (w 0x7c20f6c04103d9 0xfc07c41f18082 0x3de01f80f681f3 0x2b5a07ac03f01e9)) (q (w 0x8dc5704ad78086 0x12e01e804a95c3 0x61a024c03d0091 0xb406c4187813a) (w 0x35e01680d681b3 0x107a267c0a1099d 0x10c222441f8062 0x11260218448888b))))) (q (q (q (q (w 0x110a223c043088d 0x10c22544438086 0xe02180028897 0x3142642c09f1909) (w 0x1ccc56c4c518492 0x321e398876095b3 0x332644c7311511 0x8c02340cd804a)) (q (w 0x322e31d8a70808f 0x105204cc099098d 0xec21644158052 0x75e01c81d6885b) (w 0x2a320dbc027036d 0x9406744c78e7a 0x60e04a8182819f 0x2b7a149c0970525))) (q (q (w 0xabc53f4a8d8086 0x2b7e15b8c3294ff 0x2c523b2c73d0ec9 0x13d45ec4b158642) (w 0x29ce00b8a7297b3 0x2d2259cc4f51671 0xc3c57140b7816e 0x20a63a0882895c7)) (q (w 0x2a56ec63f15b9 0x1e4c005478d8f1a 0x2e3ca800a8f27 0x16a3cac7af00b5) (w 0x1ecc02d47ad8f5a 0x1ebe3dd807a80b7 0x2a203dc7bd00f5 0x1f840b240a98f82)))) (q (q (q (w 0x916401824482cb 0xaaa138c80504e1 0x224c38b42ab9016 0x1eee44687168f67) (w 0x1c5a3dec8910e2d 0x225c38b47c1912a 0x9c644582708e2f 0x21923f0c87110b5)) (q (w 0x21c4054480390e2 0x1f6641a87d88153 0x592402c835104d 0x20d41224165906a) (w 0x202e45d885e848b 0x208a3ddc8bb0f75 0x22c443048239162 0x20d6458888e904f))) (q (q (w 0x1fe23dec8a10f79 0x22ac3fd47f99152 0x210e45588428ff7 0x1f0a3d3c8990f4d) (w 0x22643f447c39132 0x1e3644c878c8fd3 0x1eba3cac8830f29 0x21b43c947af9106)) (q (w 0x1ee436807a8f27 0x16a005c82b0015 0xfc00f405b9056 0x21e043801e807f) (w 0x7a415c8c9003d 0xf400f40338066 0x106020801e807b 0x7a021c043003d)))))) (q (q (q (q (q (w 0x21400f40838106 0x216e48a801e810b 0x7a42fc917003d 0x24a400f4861926e) (w 0x21b648e801e90cb 0x7a438c93b003d 0x248400f48839232 0x2236496801e9117)) (q (w 0x7a447c93f003d 0x251c00f4891929e 0x22564a5801e9127 0x7a44bc925003d) (w 0x24cc00f4899925e 0x7e4a1801e9143 0x23a009c013011d 0x5c0474015802a))) (q (q (w 0x23e466808e802f 0xd60498035008d 0x122023c02b0095 0x9cc64240498056) (w 0x24e0178c508097 0xca010c0211055 0xac01e40339196 0x9ce469885a807b)) (q (w 0x23a415c8d510bd 0x23e4430408f91aa 0x217e474886490b7 0x21c2430c8dd10d9) (w 0x2364441486591fa 0x21c6470888a90db 0x223a441c8ed1119 0x2444448488b9202)))) (q (q (q (w 0x223e4848892911b 0x225a448c90d1129 0x23c444c489391ca 0x225e47a88a0912b) (w 0x2b4a00fc905003d 0x13bc53948998a82 0x22a640b83e49143 0xeb418981cf05da)) (q (w 0x93435548ab8542 0x11f420248b18d46 0xeb418983e49177 0xa6c18f8b769193) (w 0x15fc20e850e9197 0x15fe273847d08ea 0xb8416f82530381 0x234e33389b6919b))) (q (q (w 0x1b3a46ac1b315d5 0x199247cc6a31162 0xb92480c0430082 0x492172c02f005a) (w 0x106447c490d80d6 0x1cdc4fb491587ea 0xacc56049178e6a 0x14540a5850e9233)) (q (w 0x266c07289e2923b 0xca418989909243 0x26ac18a898c924b 0x67416e4925924a) (w 0x1972494c2b10e3e 0x5dc07b492d8c72 0x24ce31e871e925f 0x1cc4501493789d2))))) (q (q (q (q (w 0xac438f493b8e6e 0xb4170493f8c7e 0xeec3b14943805e 0x1ae43598a4a928f) (w 0x253e08589da9297 0x1a42539c1730249 0x1acc5284ac18da6 0x2d261d7876295a7)) (q (w 0x1ccc51b494f929e 0x12e42414b778e6a 0x264c4a389909867 0x2674338899498a3) (w 0xfc29c4c859342 0x1ccc4fd4c8d8086 0x79c3324c8f8e6e 0x9fc14181a89923))) (q (q (w 0x32560b981269927 0x29a418e831b1319 0x29a611686ca8637 0x325e2ff8601002d) (w 0x27da64cc2a105d9 0x232a64dc73d0e76 0x19e44dd48cb86e6 0x2de453e4c9d8d02)) (q (w 0xebc07f88ca993f 0x10b4005884081ff 0x232a005c03b094e 0x210614d87170f22) (w 0x251c650c8351179 0x327e64f81149947 0x2632652c29b1069 0x5442d4ca78192)))) (q (q (q (w 0x25ce4b980170026 0x32a64d6867d13f9 0x274a655c5650e4d 0x44c54e4cad8cfa) (w 0x32b665689a8995f 0x2a8a658c6271069 0x110a659c3bf077a 0x22f43af4cb5897e)) (q (w 0x32e61dd82ee996f 0x32ee148831f07c9 0x20944318829069d 0x32fe0d882c8997b) (w 0xa441f2437986f2 0x330e1b982ca9983 0x33164ba89391545 0x1e32663c67d14a5))) (q (q (w 0x37457244e389c6 0x21342804cc98b9e 0x199c51c4ccb8822 0x333e36d84c6999b) (w 0x23121bcc29b06f1 0xfd46034cd1900a 0x159424f841d00de 0x16dc60185130a2e)) (q (w 0x29ca603c25709ce 0x1bc5668595015a 0x300c6178c070292 0x1d5c3a9825709ce) (w 0x12e46024a738b6e 0x30be5488754980f 0x1642669c67d143d 0x30b63ab8753185a)))))))) (q (q (q (q (q (q (q (w 0x10266accd31361 0xb2a66bc0170026 0x134c2924cd98196 0x135c31987bc99b7) (w 0x337e06488d899bb 0x1ffe08b87ff0439 0x1642670ccdd0439 0x189c5264ce3821a)) (q (w 0x331e3408cc699cb 0x295a673c4110a09 0x27ba674c9c10cfa 0x134c5194ceb875a) (w 0x1d8c06e8b2e99db 0x2cbe40c88bd05de 0x1e22677c19f045d 0x1412678c4d709b2))) (q (q (w 0x151426f8b570912 0x60c08b85df0192 0x1f8c3d48b7910de 0xa343da8a7d03fa) (w 0x57413484af0252 0x1d843b183e707ca 0x2ca44178351069e 0x204c5ac8af9161e)) (q (w 0xebc39e829b101a 0x2b9a437c31f06e6 0x1b544e94ae78c56 0x189c4e84cf393a2) (w 0x33de40888d499eb 0x329c1654cf99166 0x12b42914ca78536 0xd362ed834c99f7)))) (q (q (q (w 0x203267ec0cb059d 0x2c061bc823b1602 0x41a5c4cb890f51 0x601280230002) (w 0x303a011c68d0439 0xa6c580468d817a 0x33fe00a888e9603 0x21a2680c01510c1)) (q (w 0x20922d4c5a90f2a 0xd44434c2cb1022 0x2c042d4812d026e 0xdf45e68749091a) (w 0x29c08b4d038536 0xf743b14d0582b2 0x5c00a88709a0f 0x1d22684c95b0026))) (q (q (w 0xaa408b4d0b8d86 0x32e21a9c34f06a6 0x8ec1a74cb98542 0x1a92686c37f0e92) (w 0x34461a78d0f8426 0x1eaa689c7fb0439 0x4f428b4d15891a 0x4f405680d69a2f)) (q (w 0x346e0f283009a33 0x1f9a68ec1eb0cc9 0x7ac32f47e78f5e 0x34860b985949a3f) (w 0x1e6a691c43f1259 0x18fc38f479b8392 0x26f2693c2b71a4b 0x34ae5298d298cfa))))) (q (q (q (q (w 0x2842696c3bb1575 0x1fe410e4d2f8d12 0x327664e8d2a8ff3 0x34ae27a82b90e3d) (w 0x32ea690cd210b1d 0x2a1a65dc3af06e6 0x1cf45a44d318abe 0x34ce58d8b2e9693)) (q (w 0x21d269ac7d50595 0x1f545e64d37864a 0x34ee45788bc9a73 0x2c6c40c4d3d86fa) (w 0x29f436a8d129a7f 0x1d840d6815d04d2 0x1cf43744d41954a 0x34ec3b14d4386fa))) (q (q (w 0xb2a69dc37d0e7a 0x2f44344d459022 0x16642b68c0f06a2 0x65c01148698536) (w 0x1f9e3f381828047 0x351e27285570a1d 0x145a6a4c4d50a01 0x124420e4d4b9a32)) (q (w 0x19f44d44d4d87ea 0x354633389ce9a9f 0xdfc6a9c6bf0e91 0x346e15b8d1a86ff) (w 0x1412543c55b150d 0x1a045294d558192 0x33061b98cc08d03 0x2ffc1a88d41069d)))) (q (q (q (w 0x20444118b0f06f2 0x3506418882f105a 0x33f26abc59b0a01 0x2a721bdc29b06f6) (w 0x15dc089810f0b36 0x18b441a4cfd8afa 0xec01b85269ab3 0x357627285129ab7)) (q (w 0x170428c4d5f8b82 0x3586016803111e2 0x1cf41de86df0ec1 0x33066a08cc0877b) (w 0x335a6a0c6270f79 0x1c9a6b1c5ef0bd6 0x1cf407f4d658ace 0x359e25b844281ff))) (q (q (w 0x144a2efc3430bbd 0x10726b4c4e70b5a 0x95c1d04d6b87e6 0x1d4c3ab81451adb) (w 0x344a6b7c5b10c36 0x1eec53e868f032e 0xf942b98269051a 0x20bc1a783510ec2)) (q (w 0x20345ac8af9161e 0x28e42eb85d91196 0x1cf414d83411ade 0x25f44a087810b9e) (w 0xa3618f8373075e 0x28b469b85d310dd 0x158c2ae89a1143e 0x240c4be8373051a)))))) (q (q (q (q (q (w 0x35a146c29b1282 0x2b9430d80ab0286 0x1a3e3c085c11abe 0x133a146c67d0519) (w 0x5142c9861d0962 0x308412b83a1027e 0x21be2d887530eae 0xebc1b9831f1981)) (q (w 0xa344a4898514aa 0x327439e829b01fe 0xa363c0872681ff 0x26c443ac32110e9) (w 0x20441468563131a 0xebc1b98763117e 0x329a660c73d0536 0xa3c6894ca786e6))) (q (q (w 0x65c1f28a7d0daa 0x20bc1a783bd0ec2 0x2d6457c8b0f0f76 0x26c426a8ca7101a) (w 0x17642e989b30d1e 0xdcc1c889b50bae 0xa6c1a08d6f075e 0x1e0448d89550e7a)) (q (w 0x2ca43e041978b9e 0x21bc4da43918a0a 0x15742b389b30ba6 0x1e0466085cf032e) (w 0x327407f89bf1376 0x201445b40ff8682 0x22b44058576832f 0x16842d18cb28d1f)))) (q (q (q (w 0x337431a8ab090df 0x29f446283bc9563 0x168c1a887ab100a 0x2f341bf856d0b42) (w 0x175c1be873d0536 0xc944d04ca78bb2 0x1d8c45f8cf71967 0x330633e873d075e)) (q (w 0x28b266ec7d910b9 0x2f3468185d310d2 0x25f4481837d0e7a 0x21a66598cf9143e) (w 0x2a940ae826914f9 0x2c3c1a783510ec2 0x1eac46a880d15f2 0x1d242d285a71602))) (q (q (w 0xdf439e829b179a 0x1e344008ce091ab 0x57413487b900f6 0x1d8455281ad0186) (w 0xb2c1bc834f06a2 0x204457c8b0f15d6 0xa6c46a88b3115a 0x21a4659837d0e7a)) (q (w 0xebc4be89031282 0x16a20d6c67d1982 0xd4435e8269825a 0x2f343a4837f194e) (w 0x1cf414d8b1b1046 0x6b4663437986fa 0x8e410e41ad81fe 0xc840674239831a))))) (q (q (q (q (w 0x2bac16780a50256 0x1ec3e288010472 0xd3c1a8815d0f5e 0x22cc456881115f2) (w 0x1d8455286d51a86 0x34ec1bc88bd077a 0x25541be873d0536 0x336a1bcc91b11b6)) (q (w 0x2b1c16548698a86 0x23562a880c914f6 0x45c26a8ae70f79 0x8e4167837b0186) (w 0x1ec53e87df1002 0xd3c1a8815d0f5e 0x22cc456881115f2 0x1d8455286d51a86))) (q (q (w 0xde469e8763077a 0x25541be873d0536 0x26ec1d7891b11b6 0x28f207fc0ff035a) (w 0x35a1bcc5c10b5a 0x13542bc437b8156 0x2b1e2eb875e94f7 0x2c064098b2919cd)) (q (w 0x2f362a98549145d 0xe29c84bd0005 0x329e00a8017007d 0xb2a659c41b1a8d) (w 0x832660c0bf053e 0xbc2663c1e3066a 0x29f2670c2ef04d6 0x222a673c4ab02c6)))) (q (q (q (w 0x3d267bc6390c76 0x1be43bc4cf982de 0x1eac6734d038bfe 0xccc1804ce78076) (w 0x18ac14e88349a27 0x342e1c68d0a9a6f 0x1ef254dc1af1535 0x105269dc62b053a)) (q (w 0xf241b34485890a 0x350e0b681869a7b 0x34642c8857f0b29 0x15fe2738d690b5a) (w 0xbbc67083b30f69 0xe2c0c083ea9adf 0xa645f98c889ae3 0x9f46334d73876a))) (q (q (w 0x2fca633cb7f06da 0x199c5244bf381ca 0xda4125836e9aeb 0x35de0d989c08497) (w 0xbbc55acab51031 0x35ee126836c9af3 0x27026bec5451559 0x295a6bfca490cda)) (q (w 0x136c3de4d818cce 0x32442885049b07 0x16526c2c4d30a8a 0x15146aa4d878236) (w 0x127c0374d5589a6 0x1d5c3a983990736 0x1d4a6c4ca730b6e 0x362e612806f093e))))))) (q (q (q (q (q (w 0x362a6c6c81f0e2d 0x4126c5c3990736 0x2a5c3ec82ef07be 0x1ba6c7c84910a6) (w 0x2a026c8c39d073e 0x35726c9c4290856 0x156460a4d5d8aaa 0x5c41e94d958e3a)) (q (w 0x366615a83a09b2f 0x22b26cdc4b90b29 0x1ae400f4d9d8f76 0xabc43883870e9e) (w 0x3c0068b0910be 0x103454e4d9f8022 0x19ec00f4da18826 0x1d5437a86cc9b47))) (q (q (w 0x19c1e68357011e 0x1ddc54a828500ca 0xa0432f40678ef6 0x1c6c17b866086af) (w 0x148c44988fd084a 0x3c0068b8b11be 0x361217bc53f0022 0x1e043944a9586e6)) (q (w 0xbd455d88e49b4b 0x174c48887770756 0x1c9c302886d05ee 0x14044248a9700aa) (w 0x166414b85410822 0x216c6d2830b09a6 0x34008800f0b62 0x170447888f50f02)))) (q (q (q (w 0xbd46b2888285eb 0x1e04008800f001a 0xbde2e98be485eb 0x21b403385451222) (w 0x3419a88e5057e 0x134c14b8011001e 0x1efe2e987be97cb 0x239415f80671222)) (q (w 0x6cc164880d161e 0x23c447a8be510c2 0xa5c1b8871d1806 0xbd43ab82d310e2) (w 0x3c00680110f02 0x18c6cc40678616 0x216a5f2c2d300ca 0xafc00880671596))) (q (q (w 0xbd43ab82d317ca 0x19e006800f0f02 0x15140648b651715 0x173c46c82bf89a6) (w 0x21c45f288e500ce 0x3c006830b05a6 0x23c447a82970022 0x1d5c1b8871d1806)) (q (w 0x1e04394878105ea 0xb4e333886480cf 0xb9217ac32111b1 0xbd447082af074e) (w 0x19c03280630616 0x198437981ec85eb 0x189c47e888b0cba 0x1c6c2b388ed0cee))))) (q (q (q (q (w 0x44007800d10c2 0x1c5c29384250e4e 0x224439b84d30a8a 0x3c006833700ce) (w 0x20743f0881f0022 0x23a439483ad05de 0x239407282f5055e 0x19de14b88f5055a)) (q (w 0x2b2e38e85631829 0x20c45b2c2911191 0xbbc19b881b10c2 0x7c1dd837705ca) (w 0x19dc3bf8911074e 0xa5c032806301ca 0x3c00880671122 0x2b2c47882f5001a))) (q (q (w 0xab447282af11d2 0x7a33bc8d911ea 0xe1c4384be58cfa 0x4403388910cee) (w 0x2442601c00d001e 0x1c9c3bf87490e62 0x204444188b30ace 0x300c6c282cb0822)) (q (w 0xbd447a82970d72 0x21b406480671122 0x19dc4388acb11e2 0x19e007800d0022) (w 0x241217accdd020d 0x346d1406780ce 0x19de4768011001e 0x178c2c88cf90205)))) (q (q (w 0x367c2cc859d10b6 0xe1c16588111166 0x44007800d066a 0x365447882970e3a) (w 0x19b4430487180ce 0x44007800d10e2 0x1cb421c886519be 0x3433b855f08be)) (w 0xc40158011001e 0x21c60338d9511e2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1261056277933662213),(1,569519823655680271254642270358),(5,252562438029986288850331385860),(9,927837191354343568),(10,927837191689978000),(11,927848737300267152),(15,106663500726384),(16,106663500726277),(17,10994750414719189090347),(25,106663500726279),(26,145140367032329),(30,106663500726409),(31,873787398286360708),(32,873790147803627652),(33,896322989347455108),(35,13422952585),(36,11275468937),(37,1450155),(41,136901345747033),(42,3383639),(43,3449175),(45,15089778950057228369924),(51,136903560421509),(60,127008760971375),(61,14942214005766452543494),(65,873787398823231620),(66,873794545850138756),(67,932351786366419076),(71,113261375897733),(73,12080996517),(76,1513254010252525640),(84,129660319644891343849947155),(91,128658296758419),(102,10182836931263069331474),(103,10182981046451145187346),(107,98966516703378),(108,116558702747794),(109,116560313417877),(118,2576168111189302633407583976308809),(122,100066162565266),(123,117658348609682),(124,117659959222418),(127,810740300426731573),(128,14832246870),(129,120411020517526),(133,1720444884831944759),(178,130869688240410236721250326),(193,1297054836638056472),(195,10805821596),(203,3121467),(208,855787295844130979),(210,71032767724088456044175514),(214,6641584541095785046057),(219,10773132750418941878306),(224,94569275629730),(225,98967322140834),(226,98967590576290),(227,98967590600869),(234,122060489269402),(235,10847144907794660253730),(236,8080529691030267969683),(246,819750800968704162),(247,1035923583082487970),(248,1035927981531660455),(254,15089787958356128956422),(284,1342130966160039973),(290,130870204740245898366631972),(293,855786745484386458),(308,230284051237417362433620705284),(310,11437481256048577101871),(312,128452426897000134244384806),(313,106663500726289),(326,16980582616),(329,11216124826914795126824),(330,11879694508),(341,122103647846613067556470802),(351,1906761930001980204350408436891673),(355,9408825884121859932310),(361,1035934577795940465),(370,103366442524805),(373,314473646274547786197221392422),(378,103668635911126749116792840),(379,314464276287901637862232571929),(397,100066833408057),(407,1040411236636237849),(417,12949965645805820968966),(418,1040449725718405270),(419,1391681012522254396),(420,14093884496544566853711),(421,1153061707843354831),(422,945889557857630063078484361295),(425,52177918776150750486774610028721848348),(427,1071983720075354287),(444,121510330073178),(445,98966516719765),(447,14020088513050473619501),(456,302086991515223153515914739732),(465,138551150198964),(466,14228742341),(478,1720444884227678255),(490,139650796044470),(491,1121514519010992287),(494,3137917),(496,1724947384947802204),(512,70730351792736862132076698),(522,11953868503918762827842),(526,112163609419970),(527,116561655931074),(528,116561924366530),(529,116561924391109),(534,12027736546106405347394),(545,963883583378350274),(546,1035941177416278210),(547,1035945575462789314),(548,1035945575865450695),(549,1035945575865442498),(552,465552802712763761547303587202781254172692),(553,3514649),(558,16711917713),(578,11953868503369007013954),(611,1720444884026351671),(615,114912791199944),(625,119989245278008415965200388),(635,981902380739748003),(656,16711868473),(703,8670956121723435024564),(724,230284051237417362433687814148),(733,9335047917222749143172),(742,14832844945),(751,235235811468354868127023104006),(825,777464128104366579399537344538),(827,1638533),(832,16643915817),(835,130857656180934),(838,1121517267924459541),(839,115154685747236362636640330),(846,72241988714110318246510746),(868,16913375466),(869,4827795385798881102874204657811588),(884,1711436586065731644),(885,136903694672041),(907,1945622115810689074),(946,1720444884026638395),(950,188421),(962,14351864145614343290884),(963,1187913),(964,14499438098204019703812),(965,1144019321196175518),(966,14647012050793696116740),(967,1720444884832075831),(968,3547445),(969,14942159955973048942596),(970,14794631044877875544068),(971,13909259411126936551492),(972,15384998937023700680777),(973,1071983720074371111),(974,1071983720075411495),(975,1058472920119468213),(976,3547457),(977,14056689230934203318308),(979,3252489),(980,14315015698961427202052),(981,14499483139698522718212),(982,14610163604140780027908),(983,14794640053176776130566),(984,14942204997467551956996),(985,1909593318791725106),(986,14351918195407746891782),(987,972895730905194646),(988,14610172612439680614406),(989,1860053722890649650),(990,1896082519909613618),(991,1720444882751512631),(992,1927607717301207090),(993,3252501),(995,1153061707843297487),(996,1531290399598616581),(997,1071983720075485385),(998,136903493492920),(999,3121493),(1001,15436677288),(1002,3121461),(1003,126457260343398),(1004,3547417),(1005,13423149168),(1006,13422862377),(1008,3514711),(1011,193132549993065123368197554182),(1012,3252517),(1014,126458199416918),(1015,38388007008272639450325014),(1017,109962437992520),(1018,1638568),(1019,136903760986184),(1020,14352044296198253010978),(1021,3219755),(1023,17614096474918247351157474233877225490),(1025,3514715),(1026,3547451),(1027,1040432131384615062),(1029,3383643),(1031,8523224525002375504008),(1032,3449141),(1034,36573252940546272940818452),(1035,2629943),(1037,3449143),(1039,3547447),(1040,999920078253891738),(1041,3416379),(1043,3416411),(1044,470968576149796767899684002923542193684484),(1045,106663500726417),(1049,8634112169872106864802),(1050,1878068121400131634),(1051,3219781),(1053,3187015),(1055,3252551),(1056,4501446951832549498921),(1057,3219787),(1061,1720444884228071518),(1062,3449173),(1063,2271904730338006148787891343589382),(1064,12580949705037439189012),(1066,127008827916433),(1068,1058466323385409690),(1069,981891382267494490),(1071,873800593164091450),(1072,873790697559441448),(1074,1035934577795940454),(1075,13422960753),(1076,12618117933655130808342),(1078,106663500726296),(1079,172884213469760300553041749172905796747268),(1080,9187284766166568337461),(1081,16711884945),(1082,11363577188362316300313),(1083,3449189),(1084,1711436586065559605),(1085,3481959),(1086,115154685819302753841463338),(1087,3416427),(1088,3481963),(1089,900826588974825544),(1090,1187961),(1092,3481969),(1093,1053948976305422442),(1094,1144020968852832382),(1095,1116999371088609400),(1096,1135013769598091388),(1097,873798394140835894),(1098,954869784503271508),(1099,963876983758012502),(1100,3800452668132514504777),(1103,1697925787183620188),(1104,8523395679381676802206),(1108,1400653572999675952),(1109,3800299527601094262825),(1111,1878069772278439996),(1112,1071985919098699949),(1116,1711437685778645084),(1117,71032730817084561135534275),(1123,2031761),(1124,11806186455591039664169),(1125,169328750534697),(1126,6789217068525479542932),(1127,208915598762076),(1129,126455112409128),(1130,36573142260081830683623449),(1135,103366958029716727928602697),(1148,9298230999068712730826),(1152,71939609680752668994322564),(1158,923340188796805266),(1162,76171108344370895294865603),(1163,119859250700411),(1164,124259109609619),(1166,972894631594852509),(1168,981884780365406231),(1170,12215189561),(1172,945859288190328995),(1174,130857387475139),(1175,122609909031058),(1177,129206710722738),(1179,129206912049330),(1181,139650460000379),(1183,129206710608035),(1185,101167217918085),(1187,14093884496543291498551),(1189,15704498285),(1191,14094150241908870299742),(1209,981897980142665818),(1327,1884281),(1328,16644882552),(1329,2031846),(1330,6936795524714514554937),(1331,126458065264724),(1332,4827795385798881102874204188049540),(1333,1035927977974439990),(1334,1040440377856123049),(1335,8523413693780588945577),(1336,1040455772025462947),(1337,77380587629354282248519824),(1338,206716306915383),(1339,1071986469458452675),(1340,119311441207417),(1341,104576584825608357357985818),(1342,14462598659850004201478),(1343,1139515171880214682),(1344,1582191371073917402547305542893572),(1345,3456755716564354659121853792878012350811127812),(1346,68312389428000567644946627),(1347,1040453574143393993),(1348,1711436586065690677),(1349,1711436586065731637),(1350,9408915964909761839248),(1351,9408897944465281007823),(1352,9335119983611806351492),(1353,1148557009912447166),(1354,215427259018345915894806757401),(1355,3383607),(1356,3088695),(1357,1541626553982344917482255098626052),(1358,1541626551262151142884897198227460),(1359,37783433282876401110130710),(1360,1062978719374139562),(1361,1582216129875072045039775274549252),(1362,1720444884831821886),(1363,589330491430522965431245996164),(1364,7859159753297432559763),(1365,76473302905766062459060356),(1366,102762089264517644076621849),(1367,12544763301824874299412),(1368,573100806694872227202540322210199157915652),(1369,129208120131762),(1370,11474145060614866092052),(1371,8781708649257825312970),(1372,232760535926521445027263594564),(1373,93694961032856553415655449),(1374,8191345281055680061587),(1375,544759813722670512407171031194),(1376,896305464849564173465694257226),(1377,1148548761293119647),(1378,12544457057050414456914),(1379,14093884496544365502543),(1380,14130485214428430483478),(1382,140754468577483),(1383,8744747603266966757530),(1384,1153042464845856863),(1385,1144042956669296749),(1386,1387175209643450404),(1387,1076469725167599760),(1388,1630371791967707210),(1389,13355992210650044391466),(1390,1071985917487964323),(1391,1040435979809480854),(1392,1342104578082299938),(1393,14130485216627453763609),(1394,1121518367436087446),(1395,1769969080590188548),(1396,8117540287063797440659),(1397,11363757331797856657444),(1398,79722713653273),(1399,9187518998432269516950),(1400,3137845),(1401,1121496924677259414),(1402,102761941686060354120359961),(1403,12544195846072802246676),(1404,3383611),(1405,17114800344),(1406,1040455773166575782),(1407,3252519),(1408,11400484201054459207700),(1409,11437260579666835972118),(1410,3137879),(1411,1187943),(1412,208915598639163),(1413,1121500773102297238),(1414,56830784956111562997411735390787133462),(1415,3383679),(1416,17181909205),(1417,3137913),(1418,10330573027183562006550),(1419,359028303870629451561504546837),(1420,208915598762044),(1421,3416445),(1422,11437247068867953836054),(1423,17114800343),(1424,136903694655657),(1425,3416405),(1426,999917878962200774),(1427,93694961019345754533543961),(1428,3514709),(1429,15827702778744751554580),(1430,117571246064808974679588868),(1431,69124237313667704336075293944535506994),(1432,210564597612600),(1433,11437260581316170539030),(1434,17181638801),(1435,36573400640615597048528916),(1436,70730351788226115544473747),(1437,1071983720075550921),(1438,140754199961781),(1439,206716306890777),(1440,136903627546793),(1441,9335106464569808617644),(1442,140754200223957),(1443,140754200223945),(1444,210015244501051),(1445,3121529),(1446,1391679361644118066),(1447,17249050769),(1448,140754468692156),(1449,127006882062499),(1450,8781690634857772146851),(1451,12544200349672563974164),(1452,3416373),(1453,136903694672053),(1454,8117540287063797637315),(1455,140754199945385),(1456,8080624266071344644251),(1457,11363464596172743024676),(1458,11806425146921314607145),(1459,9187518980838405775496),(1460,1121523313090371697),(1461,12544200349672563974212),(1462,9445881504605247504544),(1463,1531272257656758277),(1464,16711852216),(1465,9187334332152090640407),(1466,140754602877118),(1467,128657491206267),(1468,3219739),(1469,117661905379473),(1470,17181909207),(1471,855787295844245658),(1472,1148521271623344282),(1473,3449209),(1474,1144036913717887150),(1475,8117540287063797637321),(1476,10441199443482421362692),(1477,103366625961301253300871193),(1478,68312352435422232300568732),(1479,3088727),(1480,2498843),(1481,2629941),(1482,11275477105),(1483,1153058408301519029),(1484,1873531533873578016),(1485,118760746287249),(1486,8523395679932774949014),(1487,302086991736597595949030228018),(1488,11363464596172608708628),(1489,927846537807249552),(1490,1071983720075288745),(1491,136904164745432),(1492,1711471770639220828),(1493,128658297348243),(1494,2810167),(1495,124258908332215),(1496,1071986469458731210),(1497,837767947586076827),(1498,14130620340011451170884),(1499,3137847),(1500,38387896201687616417316902),(1501,136903627710648),(1502,9187518998432739565704),(1503,1121523315238314129),(1504,126453568970865),(1505,9408681751339450286230),(1506,1715941285204705374),(1507,38388007008282538612080732),(1508,1724947384947671100),(1509,68312057278507104712540306),(1510,1117010361305341977),(1511,1711436585461579836),(1512,103366625974812602274340889),(1513,17249067153),(1514,71335294326897291684176051),(1515,9408915967105160913009),(1516,70730351788226115544768659),(1517,1711436585461702748),(1518,1040453574143418569),(1519,1121523313090371657),(1520,2793783),(1521,12654745688531666354198),(1522,106663500726313),(1523,1884305),(1524,1720444884832075835),(1525,1544804499364626526),(1526,1071983720075174051),(1527,71032767638504118662086810),(1528,1720444884026744894),(1529,115153394331016221266690073),(1530,1153061708111864030),(1531,12618253038345417015366),(1532,309521886043754414385807376452),(1533,309521886228221855122902892617),(1534,359040394826043170417520820297),(1535,11363464597822077575204),(1536,1810577),(1538,128656686538949),(1539,128657827389637),(1540,15705358435),(1541,117661166788694),(1542,9150512897751291920504),(1543,1121517267924459668),(1544,102266795630643),(1545,1153061707239055519),(1546,118761551708293),(1547,126458065911892),(1548,11437247068867953836070),(1549,1396148323769196582),(1550,1053944575775555645),(1551,64079857656643871470403716),(1552,112712626946228),(1553,1139532213303509124),(1554,9335047913924214259844),(1555,103366367679854926216224793),(1556,14093884496542821761055),(1557,14093884496542821703711),(1558,633901772863550607099331477636),(1559,77380587566286841209553028),(1560,15906717853),(1561,1053964922982588610),(1562,8523251547150365376681),(1563,13356005721448926502954),(1564,981901272838471763),(1565,14227923028),(1566,15436775508),(1567,1711437685778686012),(1568,963886876610732116),(1569,1148548761561784510),(1570,8670825501939333480611),(1571,14093884496544164274270),(1572,8191345279406077190304),(1573,767592648161838580105249964054),(1574,37783433413506081285963832),(1575,954810955395948567),(1576,115459278781717465495486488),(1577,103366625961301251488899097),(1578,11363865418738669363250),(1579,1071985919434350793),(1580,1711437685778645052),(1581,3121495),(1582,14020088513050474012732),(1583,1711436585461702716),(1584,12618144953603694714950),(1585,93091900048575593386844185),(1586,14020088513049064284189),(1587,586854307718535750471763902618),(1588,8670825501939333480621),(1589,8228103644170304241823),(1590,116561655242836),(1591,8043735249083731468372),(1592,14228070484),(1593,1040449725382860996),(1594,93694961032856003525623833),(1595,999919528296767686),(1596,1071985919434211494),(1597,1062978720179642575),(1598,8781690634858913194150),(1599,954873079749468244),(1600,1135019818724262044),(1601,8523251548799699968169),(1602,15436677144),(1603,1720444885033402430),(1604,1711437685778645045),(1605,127006881947811),(1606,65289927305004255789858948),(1607,128655343722619),(1608,8781690634857772081315),(1609,8818561578617231671459),(1610,1004422574141300882),(1611,9408843898519362584720),(1612,11437260581316170539046),(1613,119859250716795),(1614,2031784),(1615,1582171564033141253508066162376710),(1616,1724945734069534770),(1617,314473645831970057910187647026),(1618,15385134050509878419509),(1619,62266099888742817472839812),(1620,12483625018),(1621,140754200207561),(1622,12080971828),(1623,123875410563966681466545386598760192196612),(1624,1878068122004111410),(1625,990910129817362633),(1626,1076477972109123778),(1627,1873567272162672734),(1628,11437553315291949621270),(1629,11806488226453155913769),(1630,314292457234839841244590154299953965927699236725506052),(1631,93089501971846011145265193),(1632,11363464596172608577555),(1633,11363460092572981411860),(1634,4665206772184756009858194104090628),(1635,9187518980837935972488),(1636,1121514519010205719),(1637,15532572889613377093705),(1638,14630576218),(1639,14093884491596093153335),(1640,3137851),(1641,14227767337),(1642,14228455508),(1643,62266099929281262238433412),(1644,93090424327065744601137181),(1645,12617996333166656921622),(1648,11437233557518980341782),(1649,999920078253867035),(1650,136355146301539),(1651,1927017100693637863179502787624964),(1652,17047027838),(1653,1144014369366466619),(1654,1144031961552691283),(1655,837765199746654375),(1656,14499523693536048365572),(1657,1053941277374930996),(1658,128654940856372),(1659,1053969321632612458),(1660,100065961238674),(1661,103367253177621907281428559),(1662,258919083054687663137579783872389712079304323388981252),(1663,614080526323379183558149144696),(1664,510089935508051612032952303656),(1665,1148544913002586302),(1666,1270064574820999191),(1667,1715941285204574270),(1668,927840490963058740),(1669,1711436586065240109),(1670,940929335145964248984296243245),(1671,1071986469458690091),(1672,52177026632422348382114970338354225202),(1673,9187334333254019203238),(1674,118780983586204341577580548),(1675,8117526774614708166811),(1676,12080865429),(1677,855785096552505507),(1678,8781690634857772146863),(1679,1071983720075288751),(1680,990912328639266975),(1681,130857387614403),(1682,129206710583459),(1683,129206710624419),(1684,136350717116529),(1685,124259512279187),(1686,767561210961707746907247755289),(1687,1117002666804650025),(1688,9187519002281500098761),(1689,63308864832108697392121138055808999474),(1690,14056689230934203318292),(1691,1878068120326152227),(1692,1391681010508718133),(1693,1896082518835634211),(1694,9408686257138436554922),(1695,3121463),(1696,1896082520513593394),(1697,14966595740),(1698,15532428756830967447572),(1699,990910129817329860),(1700,12544200351321898524740),(1701,8117526774614708355227),(1702,13624737989),(1703,98967321714740),(1704,126455917715508),(1705,14020088513050473627693),(1706,12544177830023884349465),(1707,102762052371028396944760900),(1708,15385134055459090219058),(1709,1540279456911474695),(1710,120960709206164),(1711,1139529467410686100),(1712,139102717517908),(1713,67405547327185426853265540),(1714,17181909193),(1715,963881934110908610),(1716,120411020501140),(1717,112163609436357),(1718,1067457028019355804),(1719,7890624882220976496232911356428294),(1720,11806479187917081387033),(1721,38388006945202453457838102),(1722,139653412798577),(1723,1144006672784990245),(1724,153522700824964436900500914196),(1725,8744603470484557111450),(1726,12544200349122673680409),(1727,139653413142654),(1728,17046683751),(1729,15532708003100159041586),(1730,215427259018350419494434127897),(1731,8117553796212875288733),(1732,633901773859670280180612595844),(1733,633901772531405614486912106628),(1734,1400686560898859058),(1735,6916519570730318873679214292418580),(1736,9334971339537013407876),(1737,17115575191167699038926681480905146372),(1739,860289795624386715),(1741,8228238769203099328666),(1742,1715938534814793778),(1744,1724175665335251888982071854546948),(1745,106663500726345),(1746,16980582584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476082,get4 s2476082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c2565c55d0e59 0x7a290c0670a42 0x157c33b42d385a6 0x22443c080670e4e) (w 0x44007800d0a42 0x84413a82948a43 0x194015802f041a 0x18a431587848cef)) (q (w 0x3c0068be490e3 0xcdc4308c038022 0x2384008800f001a 0x22bc4174cdd8a42) (w 0x36562af87dc99bf 0x3743eecaef0fb9 0x206c64c82ef0392 0xf94455883111fa))) (q (q (w 0x19c14b83130522 0xabc47483ad06e2 0xab44728cdd05ca 0x2372033c52111c2) (w 0x3400f80670cee 0x19e66e8011001e 0x21e2172c17306d5 0x191428045218e62)) (q (w 0x2c6c3a38b23106a 0x22ae39e8be88c8b 0x1a92474c3b505d9 0x9b43b04aef8456) (w 0x19e444743c18782 0x3400f806717d3 0x1dda033c011001e 0x82c46e4cdd8bce)))) (q (q (q (w 0x4e409a8b569b33 0x4cc0978b56826b 0x1dca09ac13507ce 0x4c41f24b578efa) (w 0x176c3b3413187d2 0x13542814d9f8dba 0x342cc85b110b6 0x23526d3c011001e)) (q (w 0x199c00f48d5864e 0x36ae3dd889a9b53 0x223c6d6c6791209 0x36c633c801e9b5f) (w 0x1acc6264db3911e 0x36de2d287469b6b 0x3444a85631ac1 0x30526b0c011001e))) (q (q (w 0x150c3914c1589ca 0x36ee27385169b73 0x36f63918b8f0a4d 0x1d8a1c6c38d1aa5) (w 0xf0e1e182ef02c2 0x30da6a9c6e50f69 0x34d43a44dbf8daa 0x370e2ae828c9b83)) (q (w 0x20444598bcf1209 0xa6418680c90596 0x370c448838711ca 0x3716006800f0022) (w 0x7c48886b91911 0xa3444887270efe 0x3c00688111166 0x1d5a6e3c55d0022))))) (q (q (q (q (w 0xdc41c388910f02 0x3726008800f001a 0xc346e48dc70595 0x166406488e50532) (w 0x157460a88f11b8a 0x24443bf861a9b8b 0xbbc08283b502fa 0x20344098a9708a6)) (q (w 0x151415f82cb0b9e 0xb428c88f10192 0x39414c830d0062 0xe1c4728dc511ea) (w 0x15144288aac8063 0x32543bb48518192 0x217c48883690efe 0x2a7c1d583ad076a))) (q (q (w 0x22546b4885b0e6a 0xb4018859910a2 0x39414c830d00ce 0xea44728dc511ea) (w 0xe1c03280630582 0x3400780111122 0x15422984508063 0x3614165880d1026)) (q (w 0x23b406484d300cb 0x14fc2b1856711e2 0x3444883870062 0xa641868011001e) (w 0x23946e288f501ca 0x151406480648063 0x363c6d3406589a6 0x39414c830d1b92)))) (q (q (q (w 0x35842a280c911ca 0x11466e288f50062 0x159c082817d0c35 0x1664409888308a6) (w 0x214416580650b9e 0x3242a28451057e 0x39401887811ac2 0x3c0068dc511ea)) (q (w 0x239414c830d0022 0x23c13f836e8063 0xa44482408f992a 0x1cfc31687c088a3) (w 0x23c6337801e91db 0x23d63b18aa50bbd 0x4400780311b65 0x1b545f84031801a))) (q (q (w 0xbc0fc8d98992b 0xae14481c90056 0xbba0fcc38519b1 0xa6418683b301d6) (w 0xc601888d899b3 0x2ee26b0c38707c9 0x14826c7c73b0ba6 0x1cc42ce85d31a0e)) (q (w 0x7d60fa8d609a0f 0x206c3d082c905da 0xc3445f88c51022 0x36661c383b50532) (w 0x369e11583cb06dd 0x17c42f985e7011d 0xeb43bb877510be 0x44007800d0756)))))) (q (q (q (q (q (w 0x18e472806700c6 0x1a92047c28507b5 0x8ac1b74dc584f6 0xae01583e49b8f) (w 0xf926e4c1e10cc5 0x8f61c182c9047a 0xf9265fc383197d 0xcdc1b8886108a2)) (q (w 0xbc228c2e105c6 0xb4008800f001a 0x372e01888e100ce 0x373626a859d0a05) (w 0xbc17183710055 0xc44708067005a 0x1d2a015c8e505da 0x225a6e7c59d0e6a))) (q (q (w 0x73c07288fd0fba 0xb8419b886110da 0x44007800d005e 0xc44708067005a) (w 0xbb40e482ef01ba 0x305444a47dd91ca 0x340728b3f112e 0x23644728011001e)) (q (w 0x20c45c187dd111e 0x3c00682ef0056 0x2422015c8e50022 0x206c4188dad08a2) (w 0x3c006802f0056 0x2384033802d0022 0xc2c4a1402b8062 0x114601888e100ce)))) (q (q (q (w 0xaa3eec5451715 0x1dfc031402b88a2 0x18e47283b51222 0x2fa246cc7331ab1) (w 0x44007800d00c6 0x34008800f003e 0x18c6e5402b8056 0x22dc3d08dad1212)) (q (w 0xe5c17148fd88a2 0x19c016802f1213 0xb401782e29223 0x250e01888e100ce) (w 0x250c1b887110dd1 0x217c488889111fa 0xc447088e50542 0xac006800f0022))) (q (q (w 0x15c586402b920a 0x5f456846e99036 0x224466f83e491fb 0x1c44150885f1222) (w 0xb8c1b8845111ca 0xcdc430801f0522 0x19c016802f05c2 0x3c006803111c2)) (q (w 0x22a417749058022 0x114447280e5120a 0xa4443682e306e2 0xb8419b8861003e) (w 0x2384033802d005e 0x44007800d0062 0x11446ca889688a3 0xb8419b88610056))))) (q (q (q (q (w 0x2384033802d005e 0x44007800d0062 0x3c0068db300c6 0x102454e402b8022) (w 0xbe0518a9c805b 0xc615284d91069 0xb22031c25f07c9 0x18a033c1910316)) (q (w 0x2c6c417406384d6 0x97e1f287490147 0xa52135c28103dd 0x55c3b1445184ee) (w 0x17ec3bc415582aa 0x130435141578dea 0x134c29348a98b1e 0x1cec2e9876291c3))) (q (q (w 0x24161dc8aa291cb 0x1492488c3c90ee9 0x37124a1c4db0ba6 0x218254ec1ef0506) (w 0x44007800d17ca 0x31416846778cee 0x3cc184438f871e 0x2b46307859090c3)) (q (w 0x42608481f707d1 0x7de1c181b505a1 0x3446e83351b5d 0x19dc0158011001e) (w 0x3e3c08d64801b 0x212a006cc030019 0x5bc07b40118ba6 0x19de37787748057)))) (q (q (q (w 0x237631b86f315dd 0x412577cd3915d5 0xa741664b0d81ca 0x23f40824be9835e) (w 0x12ac29241058a4a 0x133425144ab8a4e 0x104c2068a9a91fb 0x1d3e1c3874e9537)) (q (w 0x1d9a601c77d0ea5 0x70260ac5dd0772 0x337e16f82e3066e 0x1b4436d890110c9) (w 0x36560a081269a73 0x49269cc00d1a71 0x94414a4dad827e 0x36ce248847e9b5f))) (q (q (w 0x371639d85d30ebd 0x220a6e5c49f0839 0x374e4328dd18cd6 0x37560a6814106d5) (w 0x2db6050809d16d9 0x2a42555c00d1555 0x345534a91801a 0x1be006806e954f)) (q (w 0x307a2ddc00d0b75 0x343654c1f801a 0x308e0068c228d97 0x2402612c00d1849) (w 0x340214901801a 0x32360068c8c8087 0x21a020c00d0081 0x3401f4087801a))))))) (q (q (q (q (q (q (w 0x20e0068082807f 0x29a2042c00d0109 0x3466b4a69801a 0x30b60068c2c99af) (w 0x329a617c00d185d 0x346b14ca7801a 0x36460068d909ac7 0x36226c5c00d1b15)) (q (w 0xa3c551400d801a 0x271c33889d29b13 0x37660a480d69baf 0xc04182817501ed) (w 0xc341764ddb8e3a 0x4c4364ddd8532 0x21b64a98015002e 0x2082497c0b5125d))) (q (q (w 0x1e726cdc4e71b36 0xeec26382ed0da2 0xc4151878c8f3b 0x10cc0f480429bbf) (w 0x29f26f0c65f0cba 0x1d84552815504c6 0x4c00b889282ab 0x197a6f1c95f002a)) (q (w 0xe7c3ab4de583c2 0x4b464f4de79522 0x327e2be857702b6 0x2b9c08a82a71069) (w 0x1ee453e87df0f1a 0x294095826f0f5e 0x29ec3b184a902b6 0x56e413873b0aee)))) (q (q (q (w 0x1ba270c4e109c5 0x143a271c4a1029a 0x199c4f247af8ab2 0x13943d747df8c6e) (w 0x30ce2018c328f5f 0x20d2461c8031185 0xcdc0244de98c8e 0x1af41c087a89bd7)) (q (w 0x224a1c0c7470e96 0x1ba449c2bb057a 0x1aa26f6c393072a 0x9ac1814def845a) (w 0x1d742f0426b860a 0x1d7635786908bc3 0x37c61cb82af06cd 0x276a6f9c3350e51))) (q (q (w 0x173c30c4df586ee 0x19826fbc0a1013a 0x2cc38f4df98392 0x328447240b3816a) (w 0x206455d4dfb89b6 0x157459a4dfd906a 0x38061fc8dca9bff 0x1652701c3f90839)) (q (w 0xfe42104e058246 0x18427c8b9b1c0f 0x2e52433c97f10ce 0x11840e286590416) (w 0x2f9c31d885501a6 0x144c1fc897f083a 0x184433896b0a1e 0x28404f809b00be))))) (q (q (q (q (w 0x17e439845d0e32 0x25ca030c6b117f1 0x1f4040859d0bce 0x2c244b1409f80fe) (w 0x17e02f88c68cb3 0x1d5a42ac12306d9 0xffc22548678efa 0x2e6e1ff8444972b)) (q (w 0x2f9e17080ab183d 0x21ce46388731669 0x2aea463c47d0b1d 0x2d3c4394bf9876a) (w 0x382636a88aa969f 0x13c4705c0d905c5 0xddc3a44e0d8e3a 0x1862708c7371c1f))) (q (q (w 0x25cc2f18a7994f2 0x1fc03e80810e6a 0x2d3c4c380a1013a 0x29e2709c10112de) (w 0x4044b780a1013a 0x1d7c206815a94f3 0x226c5918b0f0a02 0x1c8c0adcb37113a)) (q (w 0x262c4b9859d09aa 0x29e42e785ed0bc6 0x1f446880811c26 0x261c489809100fe) (w 0x2bb42a8896f169e 0x153c5fd4a7992a6 0x199c4bb8bbf12ce 0x1dfc4c5873112fe)))) (q (q (q (w 0x13545a789871bfe 0x18642f189730b3a 0x40453c89830aba 0x1fc03e808112de) (w 0x2d3c4c380a1013a 0xcb40ad410192a6 0x244c04888d1167e 0x159c5fe896682b7)) (q (w 0x254c2a2815b1306 0x2d3c4c3873509a6 0x1d6c30186190ba6 0x40428d808100fa) (w 0x2742b585cd0142 0x56c5e9898a82b7 0x2d3c44f898682b7 0x2d3c5fd8986913f))) (q (q (w 0x40426989530a8a 0x1c8c1978bc092df 0x101c2128ab8865f 0x159c6fb846308c2) (w 0x26c197898308ba 0x134c4a985450142 0x227c4b789670202 0x227e59f89828137)) (q (w 0x257a04dc09b12fd 0x25be1d583c91576 0x260c4bf8bd70ef1 0x58c1a185e094f3) (w 0x2e2c6708abb0956 0x25bc53c416381ca 0xcb459f889b152e 0x25ec2f3877f1306)))))) (q (q (q (q (q (w 0x1cdc399898b12c6 0x26c1a1c7110e62 0x1f4040815b12e6 0x254c5a7898700fe) (w 0x2440b1409b8202 0x254a0adc7111226 0x16744b981010686 0x2045a789870136)) (q (w 0x2af20b1c07d00fe 0x2c3c1a6434389ea 0x12bc67d434d80aa 0x38c2ee8524895f) (w 0x178606482d081c7 0xbcc0bf810903ad 0x1fc43d58ce714fa 0x1ea46b782a30f62))) (q (q (w 0x426048891311a2 0x25fc5838b6912ed 0x2fe24b7c8851306 0x3241c38299156a) (w 0x1b6c084497b862a 0x12ac3b08063051e 0xbcc1f28b8b0a4e 0x20644178857117a)) (q (w 0xed418a80e50fa2 0x13cc38f4109915e 0xb8c0cd882b0fa3 0xda41b3812301b2) (w 0xdc41bb8963055e 0xf6c4bd895b0212 0x262c4bf896f12be 0x58c44289830efe)))) (q (q (q (w 0x169c2ce85a512e6 0x1f402e80810136 0x261c27c805f00fe 0x134c4a98545169e) (w 0x2bcc1ed409b8202 0x1f40cd819906de 0xdba084c2af00fe 0xccc33083db033e)) (q (w 0x20ac221810905c2 0x13cc5bd858901b2 0x174157871f09ea 0x1f4301805f00fe) (w 0x2dcc292405d8102 0x1d8c45f80571716 0x1744b183d9075e 0x146c4a9807f00fa))) (q (q (w 0x257a02ec5cf0eb6 0x174684897b17be 0x20403e84f900fe 0x259c2e780ed12ee) (w 0x254c2a284d30e62 0x27422e85670c3a 0x40404d8b350142 0x187202ecb4f130e)) (q (w 0x1d7a02fc5cf1802 0x187453e85cf0dbe 0x16642d385a50f56 0x2444688aad071a) (w 0x26c48980a1013a 0x2c3c44e8b1b1646 0x1540718731069a 0x1744c1832f1136))))) (q (q (q (q (w 0x15142698b4f130e 0x20d2084c9530202 0x10b400486290556 0x37c3dc807b107e) (w 0x148c1d783b70db6 0x1d8c3af8b8b0a4a 0x38c22689130122 0x1541a6810900be)) (q (w 0xcbc44e889b161e 0x27402e89830ad2 0x151428d84f90142 0x26c59a84d312a6) (w 0x2d3c4c387310202 0x2e0432c405d92fe 0x29ec6e7810d06e2 0x179c04f89730e6a))) (q (q (w 0x261c03f807d0102 0x2c6c02e898b169e 0xf2432c405f904e 0x18742cc80918eee) (w 0x2745c5895f00be 0x15145a789870142 0x26c08084d312a6 0x227458d805d1316)) (q (w 0x257a02fc89b00aa 0x1912084c0e50122 0x122c1218b170546 0xc740ad874b0e8e) (w 0x140c2b58a971306 0x154084852707da 0x254c2a285011136 0x257c08084d31646)))) (q (q (q (w 0x18742cc85cd0122 0x17c2e780a1013a 0x1744c5889d1636 0x11745a789870136) (w 0x27402f85cf0c3a 0x1e6202fc09b0142 0x2c2a048c4d30a8a 0x2c244ad89630792)) (q (w 0x332c459410990f2 0x14944af80dd0212 0x1cd404888571716 0x259c2e7809f12e6) (w 0x11742b3861d16da 0x27403f807d0102 0x15145a789870142 0x2cd408084d312a6))) (q (q (w 0x227c02e898b0136 0x362202ec95300be 0x103c280405f8516 0x169c3a5407d8b4a) (w 0x57c292407f8716 0x16843d540818ec6 0xa6416540918b46 0x4cc1f3409b870e)) (q (w 0x2a2c590895a813f 0x22f433e8b1b12ae 0x1cc44b7895f0216 0x260c3bf898b12fe) (w 0x158430c85cf110a 0x3004439878712ce 0x2d3c4c3805d12d6 0x111202ec0a1013a)))))))) (q (q (q (q (q (q (q (w 0x13b45d7409d87f6 0x4061568d128143 0x35a084cbc90ec1 0xa6463a415b8036) (w 0x58e14c82f082bf 0xf9c1f582610525 0x9861d68b328487 0xb1a155c1db0601)) (q (w 0x8b435242c789da 0xcbe1cb8758863b 0x1e2207c19b0381 0xdf43a440798392) (w 0x15a62218a7088bb 0xb2a2e6c37716c9 0x3702322c0c9061e 0x9aa32cc73706fa))) (q (q (w 0xab460f8be70032 0x1e6600c80d68f0f 0x20ae15a83c90601 0x1c7a439c52b0e4d) (w 0xc345b1488589ca 0x3262457c387113f 0x1f6442948d18776 0x254e00a8cd69227)) (q (w 0x29124abc05d1745 0x24024adc9bd03c6 0x1740098017002a 0xae058802a9203) (w 0x27723e5c7cb1201 0x5c432495f97f6 0x258e02e80150026 0x259e22f84b308c5)))) (q (q (q (w 0x33e24b5c63719ed 0x12dc04e496f8162 0x25ce13d8cee813b 0x34f2011c23b0045) (w 0xfbc242423b856a 0x12162aa8d5e87df 0x37ba4bbc6ef18f1 0x1cf44a3497f8c7e)) (q (w 0x260e31d8c90928f 0x2a22ec73708b9 0x1cdc1bf400b87e2 0x261e18f8cbe86ff) (w 0x33123aec6270eb9 0xfe448a498b91f6 0xafe18782be922b 0x343253cc30d1ae5))) (q (q (w 0xb0407f4aad8e6e 0x2ae601d8d9281ff 0x18254dc0271535 0x1c4c6ef40618e66) (w 0x2bb626a8cfc957b 0x1bf637e808d0dfd 0x1bfe02e813d00dd 0x2fe215fc299057d)) (q (w 0x13947064b07862a 0x6b60f981ac962f 0x2bb23cec2a10f39 0x19f44db4aed8e86) (w 0x254e02e89529667 0x254a59ac0f30a6d 0x5d456b4b4f8506 0x282c33d8a4296c7))))) (q (q (q (q (w 0x118424b842096cb 0x19b44df442188be 0x5c009889096d3 0x29525b6c05d002a) (w 0x2dee5238b738cce 0x41255acab51575 0x114c3f085030b32 0x2aec40c881d1646)) (q (w 0x3940648545061e 0x1c02082c29909a6 0x57c4d24ba3850a 0x2f0637b8774977f) (w 0x17fc5e9c6f50ee5 0x2f061e78bc097af 0xcd41b7819f03dd 0x2fe60a483a897bf))) (q (q (w 0x282a5fec1df0601 0x31d63338c018cf6 0x290c63cc66b141d 0x128a63acc751923) (w 0x26ea22bc45508ae 0x290a65fc66d0cce 0x332e65f8cc59666 0x335e02e8013194d)) (q (w 0x271a673cd5113a5 0x274c677c9cf0ce2 0x19ac3338a0e99ef 0x1ddc5b1877299f3) (w 0x2c40924cfb80ba 0x343635c89fc99fb 0x492689c6b913a5 0x34f62cb858f0282)))) (q (q (q (w 0x26aa6a8c17507a5 0x26b26afc30d063e 0x199c4fc4d738366 0x36743a34d8993fa) (w 0x377e1868b1c9b27 0x270a6f7c4930901 0x213a6fbc9c50542 0x1d7c2bb826f0952)) (q (w 0x37fe587880b0ec6 0x3844706c3dd1691 0x33ce67989d89c27 0x271a70ac46515b1) (w 0x2f144674e178cf6 0x22f43b44e198e66 0x2c3c4554e1b906a 0x387e2ae85349c3b))) (q (q (w 0x3842710c1dd0419 0x38964558e2387ba 0xf740854e27938a 0x2f1a714c7311172) (w 0x15045fd4bc78e62 0xa845f14e2b89a6 0x5d405d4be38776 0x22cc4268b6a9c5b)) (q (w 0x3be07780829c5f 0x1ea4031818f0ff1 0xd3c246812d0d62 0x38441bf8c9906a2) (w 0x1cdc1bb82a11612 0x2a5c44e88231636 0x18e45387a11136 0xf923fcc67913a5)))))) (q (q (q (q (q (w 0x3842718c389051e 0x38d658d8e338d72 0x275271bc2a11961 0x10d429a4e398ff2) (w 0x38f62ce88b89c77 0x61a71fc4b70cb9 0x5bc67e4e418286 0x18742ad84ce99fb)) (q (w 0x1bec3bc4e438c36 0x110c00d80f69c8b 0xc22723c089011a 0xfec23f4e4981e2) (w 0x379c3a94e4b896e 0x1d0c51c4de780ba 0x19f44da4e4d93fa 0x8be13e822e9c9f))) (q (q (w 0x54009801710bd 0xe746114e5180ba 0x394e02e8de70eaa 0x379c72985c71521) (w 0x1cc452b4e5380ba 0x1cec51e4e5594aa 0x1cd451f4e578e62 0x1d9a72bce5714ba)) (q (w 0x16d42ca4e59876a 0x2af63888abc9cb7 0x1742df85c300dd 0x24b414181ec9cbb) (w 0x31aa72fc71b0cc2 0x2ac07a4c6b82f2 0x398e0a08cfc9cc3 0x13b42cb82c70b1e)))) (q (q (q (w 0x197a733c4bb1ccb 0x174182866116c6 0x17400b8d0096c7 0x17454886a49a03) (w 0x18e1d680629cd3 0x5341d34e6b94ea 0x1746f64e6d84a6 0x23942a58b309bdb)) (q (w 0x14ec27880f49cdf 0x1dcc1e68ad70a6a 0x39c602e85ed16ea 0x186c30f8499099d) (w 0x39ce1da8a568933 0x1c6424f84a10a2d 0x1dd45a783089ceb 0x1eac14e89869cef))) (q (q (w 0x17f460649878f12 0x33fa606c05d0bf6 0xb8a67fc05d002e 0x36443aa8e7984aa) (w 0xc846604e7b80ba 0x39fe12981c49cfb 0x1742dc85b500dd 0x5402186629d03)) (q (w 0x1744a98013002e 0x28f44728a5c9d07 0x3a1e21b86629d0b 0x36ae2698dab1b71) (w 0xdb41b381711b29 0x2aae02e8aaa9b2b 0x2a9a548c05d1521 0x1740374aa780ba))))) (q (q (q (q (w 0x2b5e02e8ad680df 0x122023c05d008d 0x174546404980ba 0x16ee02e85ba951b) (w 0x308a365c05d0d95 0x1746124c2380ba 0x325e02e8c96984b 0x4a00bc05d002d)) (q (w 0x17400a401380ba 0x29a602e8a68802b 0x30b2539c05d14e5 0x1746174c2d80ba) (w 0x329e02e8ca6985f 0x36426b1c05d1ac5 0x1746c54d9180ba 0x3602e800c9b17))) (q (q (w 0x138a6f5c05d1bd5 0xd8c117405d80ba 0xa8c0e588e8845f 0x2a9442741cb8626) (w 0x19e451644e38ec2 0x2c64359887c909f 0xe6461246b38c4e 0x95c24a86ce9d13)) (q (w 0x1c6456e86a51556 0x3a362338aa29d17 0x3a3e1cd839900dd 0x3a4638e80d505c5) (w 0xb8a749c6fb0ee9 0x3a5638e81bd073a 0x5274bc5c11805 0x19bc51442298452)))) (q (q (q (w 0x16842d18aa29d33 0x1d8c1bf874b0bb2 0x201445e88b7077a 0xe02402c7431046) (w 0x17643da8a7d0122 0xdfc3a18763154a 0x2c3c1de889d1636 0x1ed41c040919136)) (q (w 0xefc1bf874310de 0xe0436e8ac68703 0x2c6c58783bd0122 0x2463a1889d1136) (w 0x19821c0c4e5109d 0x26ca437c65f196a 0x1ae445c4cb58cfa 0xe043938a2e9d37))) (q (q (w 0x28bc3c0856309ca 0xb7274ec4e50702 0x1ae45164e9f8376 0x22f458d8e0e9d43) (w 0x28c451387431d42 0x383e27384e51d3a 0x7a43e68d670cc9 0x1b6c5158a290d46)) (q (w 0x272c1998a2d0daa 0x1c64150829b13c2 0x28bc27584e9112e 0x359e36884e50702) (w 0x1b544028d111455 0x1d0c4b6893111e6 0x1d845528a2d0da2 0x28c41bb8d670e86))))))) (q (q (q (q (q (q (w 0x383c3b087191d3a 0x13942738a270e86 0x1ef40898ae69a23 0x1d2440288b306a2) (w 0x24c447983bd14fa 0x1d8c2ec8aa512da 0x20163568a270e86 0x272c0f483331bb5)) (q (w 0x28a4150829b13c2 0x344451686db100a 0x28c41bb8e0f0ec2 0x13a444b84d11d3a) (w 0x1d0c1c08a2f09d6 0xebc27284e7144e 0x4dc246802e900b 0x2a2411e82cb00ce))) (q (q (w 0x1e8417682ef10f2 0x2314408881b1636 0xa643b088bf117a 0x3642017c387061a) (w 0x34463aa87530b92 0x359e3a0873f13ed 0x350e3108d430c2d 0x383e19683171321)) (q (w 0x2dd274ec5650dd5 0x17044334ea18efa 0x31a61cc8c6890cf 0x122751c5591649) (w 0x2e4c1644ea5866a 0x13d44324b9387ca 0x22c44b94ea789e6 0x34524b9c7190d56)))) (q (q (q (w 0x21e411f81550266 0x22fc6b083e71912 0xe1c39888311166 0x194c317802e847f) (w 0x1ba017c731076a 0x194e2c7811b08ea 0x164268ac4e71042 0x127c03746538ca6)) (q (w 0x3aa660787af0292 0xc122bdc59d0af5 0x1b9c6a94eab83c6 0x3ab61e487789aa7) (w 0x325e64b84ef0a79 0x3abe37c86fb19ad 0x307c06c80690381 0x18ec31c803e8383))) (q (q (w 0x53426786189d63 0xcc45fe4eb3828a 0x93c14a4eb5855a 0x338a75bc20f041a) (w 0x338e58483510b32 0x5c0098015112d 0x3ae61b882de912f 0x10a75dc145030d)) (q (w 0x3af621f84410026 0x3afe15683311869 0x325c29e84f10105 0xf440448adf0cb6) (w 0x1eb264bc60101e6 0x1bc466b47e98fd2 0x13c429e4ec18de6 0xa1400a4ec381e2))))) (q (q (q (q (w 0x2232762c4c102f2 0x3ac2446c013002e 0x3b261a28ec781e2 0xf9a765c43f0cc9) (w 0x10245764ecd870e 0x21861e888608813 0x15362a8854d1329 0x3abc7588ecb007d)) (q (w 0x2bb643083091c92 0x3a1a767c43f0085 0x17c45ab4e878df2 0x3b4e303850e9da3) (w 0x3b4a536c43314d9 0xf4400b4ed38c16 0x155c71d4ed5879e 0x65e0cb83509c77))) (q (q (w 0x392276bc37d08ba 0x3b6615c801303d6 0xc2457685331305 0x3b3c332498383d6) (w 0x7ac4c1871b056e 0x260e30085ff1db2 0x2bb61e885f30ef1 0x254a76cc0c91321)) (q (w 0x17fc66b4edb8bfe 0x3b765ee83450c02 0x198a76dc6011db5 0x43c6574edf8872) (w 0x18dc3778b3a821f 0x3b863778778995f 0x289a710c1bb1c41 0x3b8e5b5850109aa)))) (q (q (q (w 0x139c6cd8c050b29 0x242615789089dcb 0x231a446c0151119 0x167451a48c789e6) (w 0x5bc1b74ee7948e 0x25ac4324ee982ea 0x25ae69c86db0daa 0x26c269cc67914a9)) (q (w 0x19e452c4eeb8cfa 0x1a044dd4eed94aa 0x1cc43998a508d03 0x7c60f881a89ddf) (w 0x285452b86711491 0x290c2138a0e9de3 0x3bd63388a469de7 0x291a77bc63b0e3d))) (q (q (w 0x3bd452a4b6996d2 0xcdc74f4ef59426 0x1cc439c8a4e9df3 0x3bf62fd85929df7) (w 0x3bfe4fa84d313e5 0x3c0650f84d31459 0x492339c29b0ce5 0x199c4fe4f03827a)) (q (w 0xf441e780149e0b 0x5e40b885929e0f 0x3c2e77d8a5c9e13 0x1a92786c1ad13a9) (w 0x3c2a787c28504fa 0x19e452b4eef9dde 0x293c3578a549e17 0xf3400a4f119296)))))) (q (q (q (q (q (w 0x89c0d44f138796 0x1ac03683a69e2b 0x108c00d890c874f 0x252c3a4441f883e) (w 0x13cc27a8084921b 0x28043a08a4e9e2f 0x2b47814f19991e 0x3c6e7858a5a9e07)) (q (w 0x3c76501874114a1 0x3c7439e873913f5 0x3c7e33d8a569e3b 0x13d40434f21942a) (w 0x17ec2c78f2389e6 0x3c9e009801e9e4b 0x27fc794c67913f9 0x3cb605880f69e57))) (q (q (w 0x1caa797c6d51839 0x35cc4e24f31866a 0x3cce15682e09ae7 0x3cd660283f5010d) (w 0xd4279bc08d07a5 0x235a79cc29b06e6 0x150451940018002 0x6b44eb48d7942a)) (q (w 0x3cee5008a5d137e 0x3cf64fc86db13f9 0x26f279fc8d71449 0x3c364ff8a5b1e1a) (w 0x14f27a0c7031201 0xa6c76b4f4392de 0x381627a8e049daf 0x163a7a2c0130972)))) (q (q (q (w 0x164279ac3431e6a 0x3d1e0b8808309ea 0x274a7a4cd7514ad 0x36664f489bb1b32) (w 0x4927a5cded05c5 0x3d362cb814102e2 0x3d3e2a885431331 0x264a7a8c2850ee5)) (q (w 0x3cca7a9c9f501ca 0x5341714f558662 0x2f6c4e84f578296 0x3fc4e44f5993a6) (w 0x28c27adc9f3144a 0x1ba7aeca2309a6 0x11f47a64f5f8b66 0x335a7a6c4f30036))) (q (q (w 0x11ec3824f6182ea 0x3d2a7b1c6a50d52 0x17dc63b4f4b855e 0x275c5df89ec98ef) (w 0xaec6464bbf9462 0x1aa27b2c71f057a 0x9dc12c4f67844a 0x17942614f6984fa)) (q (w 0x290c3708a4a8987 0x1b6c36a8a408dc3 0x4c09246e18dc2 0x3db60d989d69ed7) (w 0x163a7b7c3af13f5 0x3dc66a6841d093a 0x27b27b9c5550205 0xc227baca010776))))) (q (q (q (q (w 0x329e0098ca712a6 0x151e4cc85471329 0x37da7bbc1731e05 0x3ddc2ca4df79822) (w 0x8a43524f798b1e 0x2ac6464f7b8c7e 0xdf41aa4c8d8a72 0x3dfe1da89da9efb)) (q (w 0x2c927c0c66713d1 0x3cb41844f838bc6 0x329e65381df83be 0x164c30c81670249) (w 0x3e163348a469e5b 0x1c127c3c6b908b9 0x6e40d44f898112 0x275c57a89a49f17))) (q (q (w 0x258a57aca311446 0x3dec0424f8d8cd2 0x258c00a8da89f1f 0x9fc3544da98026) (w 0x17a47964f918d46 0x3e4e33c89e89e5b 0xcf44664f9593d6 0x3e66055803e9f2f)) (q (w 0x277a7cdc2a113d5 0xeb44f44f9d875a 0x6de3f481b69f3f 0x1fa638e81e50611) (w 0x3e864ee88df13c9 0x8727bec7371ef9 0x8761aa835104ce 0x268a133cf4f1881)))) (q (q (q (w 0x99c5178a210a8a 0x27a47798c2686ab 0x102620ca0f1342 0x1c7418489530fd2) (w 0x28a45c5899c8fd3 0x11ec2f2858e9e9f 0x2ece09f8bb29f47 0x3e96156833105b9)) (q (w 0x1872454c47b1151 0x3e9e2f4859302ce 0x164a676cced1449 0x2b4c7084fa982de) (w 0x3ea2569ca0314ba 0xebc4fc4fa982ee 0x33ae6758a029f57 0x274a7d6c0b1007d))) (q (q (w 0x1fa27d7c9fd01fe 0x390430d4fb189ea 0x254c66b83069f67 0x2f342a58a069f6b) (w 0x178c2c745478a8e 0xe1c4e24fb789da 0x73c60d4fb986ee 0x280c29089c4839f)) (q (w 0x306e49d874b06ee 0x14ea7ddc6db1155 0x38345844fbd888a 0x33763bf8cdc9c1b) (w 0x3ccc38f819d1199 0x273a799c2ad0666 0x3c0a7dfc9b71196 0x3b946028fc18116))))))))) (q (q (q (q (q (q (q (q (w 0x3da7e1c4e71ef2 0x3e443824fa99f52 0x25fc0438fc58d46 0x3c5678a80149f8f) (w 0x3f2609085e90b25 0x31727e5c22d06dd 0x1ccc5218fcd870e 0x3f461da89e49f9f)) (q (w 0x3d027e9ce7313d1 0x3f5604280870106 0x31727b6cf6d137d 0x21f639986b110fa) (w 0x27a462ec67d1355 0x3f6611181a89faf 0x18ec78a81e70029 0x4841b74fdb8576))) (q (q (w 0x3f7e1da89e69fbb 0x3f2a7f0c6e10ebd 0xaec6224fcb8576 0x1c6c2c58bee988b) (w 0x3f8e1b286a897df 0x5a0f8cbaf03e1 0x13cc69088a91f22 0x3e4608589e69153)) (q (w 0x3f96508866b1489 0x27aa7f3c4d311bd 0x212c7e94fe9876a 0xd9a425c7631f22) (w 0x6cc4d84feb9bda 0xed44e14fed9392 0x3fc63138a4e9fdf 0x3fce2a085451329)))) (q (q (q (w 0x3fcc503854f1331 0x283434189b89feb 0x3fe63338fd29fef 0x26fa7fdc67b1425) (w 0x1c7a7feca130d06 0x17a400b4fff855e 0x130438150018bca 0x3fee7fd8a54a007)) (q (w 0xdba802c67d137d 0x1c7a803c2bb0446 0x12742115009855a 0xabc1248feaa017) (w 0x14844e84feb9e96 0xabc705500d94a2 0x1614125500f9bda 0xebc67550118e3a))) (q (q (w 0x40561c389d4a027 0x13cc00b81210b2d 0x884021843b202f 0x13b42cb81230446) (w 0x406612983a88877 0x2dfc1b6827d0461 0x407623b8016a037 0x143a23bc477010d)) (q (w 0x16bc7af501f8b5a 0x224e15a88929ebf 0x3d7a67fc01319fd 0x408609183430496) (w 0x163c08d847100dd 0x1d82811c4f30b22 0xaf442a43e187c2 0xa1c090801490ab))))) (q (q (q (q (w 0x52143c2bb06de 0x16ea812c3c7078a 0x11dc79245bb8732 0x3c9608d83a888ef) (w 0x296a813c733153d 0x1b843b04fe99fd2 0x3f4c36d8fd0a053 0x3962815c7630ebe)) (q (w 0x1cc452389ed0db6 0xd3a72cd02b1caa 0x2a72816c37d0536 0x7947b1502f833e) (w 0x230254eca9d205e 0x17a42004f639102 0x131c4f4502f8116 0xcb44c6503193fa))) (q (q (w 0x154c50250338656 0x10a2a6c54d132e 0x163a2a9c0f10862 0x2c6c46785991c2a) (w 0x4ec0c348cf90fe 0x241281bc167206b 0x924207490580fe 0x139c2b0901e881f)) (q (w 0xe2c04f874aa03f 0x229c3d0889d1636 0x40e6112806e813f 0x316245dc63d1175) (w 0x40e2361c6c30712 0x40ee1b483670236 0x340281ecd910eb1 0x25c1f44d018026)))) (q (q (q (w 0x3a0468a503f812a 0xf1c1e28cfe9a2b 0x24161db8904a083 0x29a2821c2bd2041) (w 0x4a534c63f0576 0x21641b785f90456 0x216609182bd2042 0xaf48108e2d0025)) (q (w 0x408623a897e9c5b 0x22c2822c15d0bbd 0x1202823c63d08fa 0xabc16e5049810e) (w 0xaaa825c393037e 0xa6c4e542ab856e 0xc8c1f2504d93ea 0x1ce4623504f86e6))) (q (q (w 0x4146273850e988f 0x2eac829c2bd0e3d 0x415e00c80d8a0ab 0x164a82ccee51b75) (w 0x1eea5b0c58f16c2 0x9f41b4505b8536 0x417e15d836ca0bb 0x28b27ecc2bb1fb1)) (q (w 0x3eec50050618cce 0x8b40d44fbb94aa 0xc461888b02a0c7 0x16ae02d886b0b55) (w 0x112a435c8b11a29 0x3a3a225c46f08e2 0x1cf46524d1588ea 0x41960918086994b)))))) (q (q (q (q (q (w 0x32de39e8ca5196d 0x2a0a833cd191dc9 0x1d5a541c3170766 0x2a442de90699556) (w 0x12547bc8dba8b7b 0x1d4c1cb8d91093e 0x41ae2db84e70eae 0x165a0a9c1530305)) (q (w 0x2252117c76f045e 0xf3478980170026 0x22ee27988ba8edf 0x1c6409181a510a9) (w 0x18f423e88a8834b 0x45c5c882929153 0xf2c5348084822f 0x2e461e787748527))) (q (q (w 0x20d2836c2a106a1 0x1d0482d506f8542 0x416e1e78cfe8e83 0x38441a786ad1a1d) (w 0xddc39b8b1b1046 0x21ae23d886a9a1f 0x41c64108f031b75 0x20846dd81711e05)) (q (w 0x40b639b902c9b77 0x1ba839c4930b2d 0xddc836507588de 0x3daa836c9f913ca) (w 0x20a09dc1670276 0x275a7b5c3cd2086 0x41de5118a311afa 0x41e603584a116c1)))) (q (q (q (w 0x144276bc7371dad 0x38444fe45119e06 0x2ade23a8ab69e07 0x41be780906f13d1) (w 0x1d1c3a583771a19 0x41f623d88f8a0f7 0x2b02458c47b1161 0x10d463b4ac18c5a)) (q (w 0x165c2498590a0ff 0x399a59cc0b11672 0x2243804e67897e 0x101404350818116) (w 0x274a841c4bf0976 0x6fc7d2508586e6 0x9740a887fea10f 0x34123ffc3e507ce))) (q (q (w 0x1a5c6014b899712 0x94c09f806e9a0b 0x3cde0458f36a113 0x1dda845c31713cd) (w 0x42362c784bb1746 0x4232847c4bb0b25 0x42365ab85b10efa 0x1ddc6d6908f1745)) (q (w 0x420484684f516a2 0x42363be85b116ae 0x1de2847c4bb0901 0x65a576caed20b6) (w 0x1cdc1bb8e11075a 0x2adc47c41978542 0x1ef22c1c7190b06 0xd42576caed1f36))))) (q (q (q (q (w 0x30c6bc4825904a 0x398c2cb4d7981d2 0x16dc6164e638b1e 0x5c6e8505b89ce) (w 0x42464b180150026 0x424e29a809d1cc5 0x3e6284ac01b01e9 0x3ccc38f826b0c7a)) (q (w 0x9ae199893f055a 0x424e27690930a6d 0x376c84bc1990081 0x15042a48996a133) (w 0x13cc84c8786a137 0x1f02135c26b09ea 0x1a0c4d950998fc2 0x41bc40c81cea13b))) (q (q (w 0x73e33389bb13d2 0x133a84fcf991199 0x5479350a1891e 0x16b42b1850ea147) (w 0x1b4c52850a589ce 0x21444d350a78dc2 0x1b3a428ca251466 0x41dc4d250a98942)) (q (w 0x3e260458f88a0ef 0x42ae52a86db14b9 0x42b63338faf14ad 0x2102857c67b1429) (w 0x3c044dd89d30e6e 0x1ffa420c62513fa 0xa445c950b1835e 0x126c7d390789727)))) (q (q (q (w 0x2d443a98d91092a 0x27027d3c7810b62 0xdcc57150b38cfa 0x164c258861ca16b) (w 0x42de09f81450802 0x6c27a908f0b2d 0x2b1416f50b9816e 0x362562c2970e2a)) (q (w 0x307a06cc0ad027a 0x13d42798ddb212e 0xe9c844413d855a 0xb8606c82df05c2) (w 0x2d241d3cca51179 0x2cba652c4d3183f 0x20645834ddb861a 0x8fa844c2a1106a))) (q (q (w 0xc840648d459a8a 0x8fc40d8ddea12f 0x42f63de823ea177 0xd4285fc67b1329) (w 0x281a134caad04d2 0x1a0c4f8509da13a 0x25ec4e949ad935a 0x1ae452b89a113d2)) (q (w 0x37dc3de88b31c22 0x73a860c4d30e6e 0x1c9c3bf90c11642 0x18942b38737187a) (w 0x1fb63f68a2c839f 0x199c42041cf839e 0x21063978b97066a 0x1cb419a83332159))))))) (q (q (q (q (q (q (w 0x73c420877f215b 0xc5459341cf8ace 0xcd47df48418542 0x425a397c72f172e) (w 0x9aa593c3770536 0x2c9c4e783331642 0x29247d588ab0dc2 0x21044f2872f0efe)) (q (w 0x22b4408881b161e 0x1ae41bb87491166 0x25d45218a29133a 0x30f40e788fb1272) (w 0x33e40e7c5670e6e 0x73e6c481cf16ca 0x73a135c56719f1 0x19b44dd472f96fa))) (q (q (w 0x2c9c4e98b2116cb 0x3efe4be89411206 0x42ee150830d2175 0x295c7cf8fbf1341) (w 0x1dfc61d90ad0cce 0x1cbe0e7855d0e5e 0x41b41de8aa52089 0x25d449c87371cb2)) (q (w 0x3efe5248fab1486 0x2c9c370893f139d 0x25d449c88fb1c4a 0x3efc078899d10ca) (w 0x2df43bf8a491f56 0x38444568b0f15f2 0x1cbc5218a1b0d72 0x387c28d856b0862)))) (q (q (q (w 0x73c276855d0a6e 0x1dfc67d41cf98ea 0x13b42ae85371c3e 0x2dec0e78d888e5f) (w 0x24e679b8778839f 0x31d61868315131d 0x164a593c3af164d 0x2fc27dfc61d206a)) (q (w 0xc3c55a5045917a 0x12242d54ab58192 0x137e26f8b2c8913 0x27c22d5cc4f142d) (w 0x1d044064b2d8822 0x19ec4f84c4f8596 0x42b62af87f4a0db 0xe82428c85113b1))) (q (q (w 0x1d4c12b8c21216e 0x73c2d88fa716a2 0x430683689fca16f 0x42de0e78781216d) (w 0x157c29b85530a69 0x430e24a86cc8aa7 0x285c4cb884113bd 0x3d3e7a789e4a18b)) (q (w 0x22f2863c4030c81 0x302441a50c9a0de 0x22ac6688f38a197 0x19ec5034cd1875e) (w 0x159c23d84cea19b 0x51439385930c3a 0x1d4c6108a91027e 0x1e042d88fa716a2))))) (q (q (q (q (w 0x8720e7c1cf216e 0x73c531421d814a 0x25404b83ea9843 0x17612b805c9f4f) (w 0x24ba6d9c3f51b65 0xd745d945318a62 0x151e3908546925f 0x2d5a5d9c5b720a1)) (q (w 0x178c3974b578bce 0x404e1a090128e5f 0x38ea72dc4e71cb5 0x18ec5aa4e3b89ca) (w 0x3aa612b8ea896ab 0x19ca77cc2b11df1 0x3d3446346738e6e 0x3d167a283429e9b))) (q (q (w 0x3df27c1c5551f05 0x19448534f7d8536 0xa4e37b8292a0a3 0x377a7f3c5411fcd) (w 0xa6c32c4ddf8532 0x39962fb8e648cb3 0x15ea72fc01d1cbd 0x1ccc359457b8e6a)) (q (w 0x3c5615d8f148d67 0x3d1a7d8c4f31f61 0x14347e14f4782f2 0x3fae0368fea9f87) (w 0x319a0d6c2c10359 0x1b473d4c67855e 0x3a2e1168e8a9cf7 0x36a24c1c6fb1305)))) (q (q (q (w 0x2240ef4da9802e 0x406e157901a83bf 0x33427e6c7331f99 0x158c1464cd18e7a) (w 0x39ae18b8e6aa14f 0xba0aac09702a9 0x3f24796402f8072 0x38b60918e2c8073)) (q (w 0x42ea425c75b1095 0x3bdc0f84f2d876a 0x32f639f8cbc83e3 0x37fa482c7311209) (w 0x12547254dff8e76 0x240413e86ab1e1e 0x1dd40bc89570cca 0x1dcc2f386370be2))) (q (q (w 0x392285bc6ef0efe 0x1747544e498572 0x15ee26a857a9d53 0x4f24c1c3cf1305) (w 0xa6455a413d89da 0x37ee39d8dfa956b 0x7c2844c73d2111 0xe1c84b41f18576)) (q (w 0x42ee0658502a12f 0x263265bc6db196d 0xdcc14d88751196 0x203402a8fe69197) (w 0x28c46528a5ca19f 0x225600a8894a1a3 0x220a869c3211321 0x220e0098017002a)))))) (q (q (q (q (q (w 0x225600980171129 0x2de2ca80b71b59 0x22f458d882304d1 0xebc7098b49091a) (w 0x288c1b9873d1c1a 0xa6c4b488ef144a 0x307c35c8a5684d3 0x1cdc3dd88ad1c22)) (q (w 0x307e269829b21a2 0x1e32868c875134d 0xd3c16787ad031a 0x136426b84fd155a) (w 0x20443de8b1b1046 0x169c5a488bf117a 0x38341d783730b4a 0x23cc4988a310e7a))) (q (q (w 0x9a460f896d1466 0x285226bc29b0ad6 0x2e7c2138ef3196e 0x283a5cfc29b09a6) (w 0x2e7c2a08f3f196e 0x173c26b4b9f89a6 0x431226bcc210bce 0x1e8465d89b11be6)) (q (w 0x1da445f88c51036 0x287c39e83af0db6 0x2bc43b24c1f944a 0x28b44cc86db10ea) (w 0x43423b2c29b1466 0x2e7c39e8a15219e 0xa6c60f800f0eca 0x1e042d8875706e2)))) (q (q (q (w 0x30842f385cf09ae 0x10446aa44d79e0a 0x27e46528a488ecb 0x173c26b8a1b1452) (w 0x23a226bcc210bce 0x2c147f3402f805e 0x1ec44008022973f 0x2c6c4118aad205a)) (q (w 0x1d8c2d285a7117a 0x96c7d58e0d1c26 0x25d44b18a49148e 0x15ac134862511f6) (w 0x179c2f285e90b9e 0x2672011c7130e1a 0x9a645f881110ea 0x189450d8a491692))) (q (q (w 0x8c3c08b5106e2 0x8e38985e70b9e 0x135c011862513f1 0x2ea456240239842) (w 0x135e5918b1b106a 0x1c365c58bad1081 0x295c39e90c92055 0x3c5c4994ac58cce)) (q (w 0xab41818d1b213e 0xa8465149339d6a 0x179c6c04ba98e7a 0x14c66d4bad839e) (w 0x2bcc7bd80dd213e 0x24cc4548281050a 0x384c48685990d5a 0xccc6d483771c1a))))) (q (q (q (q (w 0x2c6c45f8057055a 0x2eb45b98b49117a 0x17942f485cf158a 0x14e61d81cf0bce) (w 0xa0639b873d14b9 0x179c140862500a5 0x41ba029d061039e 0x404c3b488bd0cce)) (q (w 0xccc09e80b69267 0x2b346f381cf0bd2 0x1e042d887571b22 0x36043708933016f) (w 0x1e046f38c091e3a 0x179c2e780530b62 0x290a029cce7039e 0x29242e78e130d72))) (q (q (w 0x2ea2499c1cf0bce 0x2dc6f389e51812 0x24cc52385b10f02 0x286c5148a4909a6) (w 0x73c2f385cf00a6 0x20a029cd8919ce 0x28a205bc47d045a 0x233c45e49339816)) (q (w 0x2b1614c8d92919f 0x42f23e8c63d0fa1 0x1cc414c83b5061a 0xeac3688a68975b) (w 0xc22605c7630ebe 0x2f7e15a830317be 0x1dba60fc6671341 0x11f4355476f8796)))) (q (q (q (w 0x1bdc11582930c7a 0x308623e90168527 0x3f2c04485fd1ed6 0x48c6d34c3b8242) (w 0x30ea149c293057a 0x16ec3aa4ca3879a 0x2eac69545bb8ea6 0x17f41e687769757)) (q (w 0xc340178bac994b 0x46c1b7402f8532 0x58e0748162996f 0xfa265dc2b50601) (w 0x8c268dc3b10516 0x3c8c1174da78496 0x224c5e1422f8d56 0x254c00b8cd71bc6))) (q (q (w 0x1b3c8548ace9127 0x2f0e23a8dec959f 0xa4c00a8f131875 0x6945e185969877) (w 0x1d9a5e1c1230e32 0xb6c1b64e0d8dc2 0x3cfe8028a549e2f 0xdba67cccf91415)) (q (w 0xa943c64f6b8056 0x2d965b28a429ef7 0x1d2a7d5c84d1af9 0x1041824fe79a6a) (w 0x16f42dd502b807e 0x2b3e12b8ace8b7b 0x83a830c2570751 0x2f2472c506f84f2)))))))) (q (q (q (q (q (q (q (w 0x163a84fc7450e62 0x42f62768535013a 0x1c12864c255038d 0x1a9465d847b050a) (w 0x2a761168a9d12fe 0x36a265dc253038d 0x3f7a867c3c5078e 0x38347e88e0d188e)) (q (w 0x383614c898e988f 0x2772581c30d1605 0x43564f490d18cf6 0x19b6520866d1371) (w 0x2ff615a83c517f9 0xfe622f83f90841 0x37be2cb8def0b21 0x277a86bc9531d6d))) (q (q (w 0xbba86cc997062a 0xa6484b50db876a 0x349615d8d24a1bb 0x3d0e2768f430b2d) (w 0x3ccc20780d91e2d 0x13b415783330f0e 0x100c1ff8f428f0f 0x3d0e82e836c9e2f)) (q (w 0xd3a7dac3d91f69 0x2ffc11e8f392162 0x71e0e38c92a0bb 0x42c6021803f0a79) (w 0x23fc49e89791545 0x1ac03486ce9547 0xc3e18782eaa1bf 0x287451190271391)))) (q (q (q (w 0x18747e48186a04f 0xe6c747849b159a 0x1e042d88b510b76 0x40403583a88b77) (w 0x20c05b819f205e 0xda47af90231f52 0x2f7c1b7824b2086 0x48404482b5078e)) (q (w 0x2240458c209f53 0x410c7e580829843 0x3952811cc210242 0x140a5e7c74b179e) (w 0x235e387873111ae 0x395614c830d1fcd 0x39527c0cf8113c9 0x22cc4268cf711ae))) (q (q (w 0xdb246bcc3d179e 0x2dc38e8bcf9d16 0xd0c78485911e8e 0x36a05bcc210242) (w 0xb4c42a8e2d1bda 0x16cc7af8d25044a 0x408c05b85830b5e 0x22438285bb1842)) (q (w 0x1b843c740b78116 0x1c164568b0f0b07 0x22fc3de829919ed 0x66c1d58e0b0ec2) (w 0x1ac041836906da 0x40bc23884d10e3a 0x16641a18fc90b22 0x1c1448688b906e2))))) (q (q (q (q (w 0x3bbc6048ef10dc2 0x3e0477a80b71296 0x2de2dd8fa90242 0xfe7e5803f0fd1) (w 0xfc3c7d0251ba5 0x374e01587e8807f 0x37462798dd11d4d 0x3bd4753cc8919ed)) (q (w 0x1b843b088bd1636 0x165c23d90cea1c3 0x349416981232086 0x4f2871c2b50fa2) (w 0x3f1c830813d8666 0x3f2c622811b0b1a 0x439627a82d30e32 0x22f458d8a8919ed))) (q (q (w 0x4f4873c7310ec2 0x1aac35686d11de2 0xeac867847b1f8e 0x13d4169822d21ca) (w 0x3bd43e890e30e32 0xc0a872c2b50b76 0x165c3e983350056 0xac18450e98806)) (q (w 0x69c0d1836f21d7 0x415415a90e905a6 0x1902874cbaf21ca 0x1664494858f203a) (w 0x2c6c486874706e2 0x43843b08333117a 0x2ebc87483ab078a 0x3c447778ef5016e)))) (q (q (q (w 0x43942dd8ef10dc2 0x3f640ed87d29253 0x1bc111836704a6 0x46c6e984c30992) (w 0x13d438c82b50b26 0x2f7a129c4f3088e 0xad41b7822701ee 0x16342c28252888f)) (q (w 0x4382129c4f5088e 0xb4c12983ab027a 0x3bc449484f309ea 0x439477786fd1e22) (w 0x112209ec5bb016e 0x108c47c88bb2106 0x18f423e88c70b5e 0x2c0c67b425385a6))) (q (q (w 0x1cc43a588b31036 0x2f405d80dd1de2 0x6945e1837111ae 0xd0c38f83ab0b32) (w 0x94c15e81232086 0x3f420d2cef51a4a 0x2c3c3b082539ff2 0x3bc43988c59115a)) (q (w 0x1b441b88fc70d5a 0x3f2c5348c450b1a 0x111e27a84f30e32 0x1aac745858d1e85) (w 0x8b4223808f07b6 0x1c7427984f505a6 0x3e0477a81a50e32 0x1c7c0ce90c6834b)))))) (q (q (q (q (q (w 0x16442c7811b1c16 0x1f4a0cec2af0686 0x43840ce8dd11df2 0xdc42cc834304a6) (w 0x3bc4382890d0e8e 0x3e040d28eef1e22 0x2dc2dd8ef5027a 0x3d7c02e8f66816f)) (q (w 0x194a09ec47d118e 0x307c4ce419d9ebe 0x111e14c8644834b 0xfa1f0c73107c1) (w 0x2ebc69587d10b12 0x2dc2f485e5056a 0x14c43c78fb0807f 0x3a9a224c4f309ea))) (q (q (w 0x13267f088bd1636 0xb4a2c2c7810b79 0xfc5f7863f1c0a 0x2dc2f287d1219e) (w 0x329c3e9403f856a 0x1794224859506b6 0x3a3c24a82b50bd2 0x2dc3c087570ea6)) (q (w 0x132475a87d28893 0x433c7778f111dea 0xfc77884491b52 0x2dc2f485e50b9e) (w 0x18945458a42807f 0x2c6c67b82990f7a 0x1cc445f88bd09a6 0x3e0461e8e590fda)))) (q (q (q (w 0x15c3ee81a48893 0x3e0472c84c9917e 0x30f477887ed09a6 0x2dc2e7803f0b0a) (w 0x311c26984c88c8b 0x3bc461e8f810fda 0x2dc2e7803f0c8a 0xad4867824a807f)) (q (w 0xdc41578f428993 0x3bc4264909f0892 0x16c47af8da91dea 0x173c01f85990b02) (w 0xfe05b85e90bca 0xfc011c02300a5 0x14e2988fb0807f 0x27bc4ec82bf134d))) (q (q (w 0x269205bca251466 0x288c4eb8449956a 0x46c80c44c99462 0x2d3c1b783670416) (w 0x1606044808d04fe 0x4182084c7310211 0xf7462c46458236 0x164a382c7310ec6)) (q (w 0x37b41ad805d092a 0x22ee65b90188f1f 0x408a0ecc2bd03b1 0x112c22d48d78bd2) (w 0x273c7e78a408897 0x307e26987dc9253 0x32244e189cb131e 0x27641c380b6988f))))) (q (q (q (q (w 0x329e2f48fa8816f 0x2eba65bc4cb0c31 0x400402980150c82 0x16ec2de85e50bd2) (w 0x40440f840538f02 0x67c1d486190346 0x40dc0f781a10332 0x3dc5ef83090236)) (q (w 0x36a42f284cb2086 0x1bac15a8053194e 0x13346a140538ace 0x16c43ab839b1d1e) (w 0x2120f7c5670f02 0xdbc0918dd31a4a 0x23415a822b0fa2 0x2e541fc41f18112))) (q (q (w 0x2342b38fb1175e 0x2eac07b45bd8112 0x22402481f10b7a 0xfc2b386eb00a6) (w 0x94c5f988b880a7 0x7c67c087ed034a 0x7c44ec838710a1 0x1ab4396830b16f6)) (q (w 0x3d7c81d8f67052e 0x231c09e85990b5e 0x7bc02985670c7a 0x4f623d85e5007e) (w 0x31147e5864512fd 0x11ec821813d05a6 0x7bc46b8da90bca 0x3014225413d807e)))) (q (q (q (w 0x184c30a8593205e 0x410c07c817b0e4e 0x159c04585e90242 0x10bc80e84c28897) (w 0xed4264442f8996 0x130c12981088987 0x2762264cf810dc2 0x13246768a5d158a)) (q (w 0xdc475d86190b32 0x3bbc7888c091f02 0x88c7af86188993 0x13241b48367206e) (w 0x410c21782d30576 0x112c6d485e50996 0x14c2b3813d0dfa 0x339a09ec03f03de))) (q (q (w 0x30f40d28253156a 0x2c1a217c7ed1f02 0x269483b844b97c2 0x1664356830b03e2) (w 0xa5c4638bd50e5a 0xdc4622836705a6 0x3e042b387ed085e 0x410c09e822b00a6)) (q (w 0x26920f8c03f03de 0x2c6c35687dd188e 0x22fc45e8aa100ae 0x311442a8e5905a6) (w 0x4f411581f10b9e 0x10bc1b887ed09a6 0x7bc61e8f811e92 0x32820f8c053007e))))))) (q (q (q (q (q (q (w 0x3bec4eb85830532 0x29f421487888993 0x356c151892912b2 0x57c07184ab0a4e) (w 0x1ef458d803116de 0x22f4426881b00ae 0x3942a29029117e 0x302426481a504a6)) (q (w 0x1fb426981f11df6 0x30f409e825b1e92 0x14c01f81ef1f02 0x31641c38cac80a7) (w 0x1cc43b088bd1636 0x1ab45b48d7f027b 0x3c8c56e8a9d0da2 0x7c6871847b0e32))) (q (q (w 0x3c44370813d16d1 0x8b486481a8827b 0x13d479182f91f8e 0x438c23d81f10e32) (w 0x36a415a83ab0fa2 0x3d220f8c3c7078a 0x36a42f281f1027a 0xf1c1e286eb03de)) (q (w 0x14c1d5803f0ace 0x41dc2448af4827b 0xe141c188191646 0x2694261815f0a8a) (w 0x29744c289ed13ae 0x7c65188a231216 0x3d0c42a82bb0109 0x2c6c43c8f588913)))) (q (q (q (w 0x2ad2264d029117a 0x27644d385bd870e 0x184e5128a3313de 0x184c217838719cd) (w 0xfc2b581ef03e2 0x14e09e80530756 0xfc09ec5671641 0x8e0118ccb00a6)) (q (w 0x3bd4778825321cd 0x2a8435586ad0da2 0x349487182d31e2e 0x42f47af843b0b76) (w 0x2742cb81230aba 0x178c0e784ed1c3e 0xffc815403f8046 0xad405083350556))) (q (q (w 0x3bc412984c880a7 0x1f4a050ceef1dea 0x2742cb812300a6 0x42f42cc803f0142) (w 0x16ec2768e1f0aba 0x14e01185e3039e 0xeac77a84c91de1 0x166401f8eef00a6)) (q (w 0x73c2dd855d217a 0x69201fc0230bc6 0x20645ac8053888e 0xeac7a182ef06e2) (w 0x48c716830d0532 0x3e647c08859057a 0x13b469290e305a6 0x94479240a181ba))))) (q (q (q (q (w 0xaec143836706de 0x7bc1e280f483df 0x69c0d18ee919ae 0x415402182bb0e3e) (w 0x10d421880a10dfa 0x387c61e8ce7007e 0x16ec276855d0a6e 0xfe01185e3039e)) (q (w 0x1c7c49f8bc305a5 0x233c33640a1855e 0x3bbc6bf86e10b06 0x1e1c7c08b690142) (w 0xabc38f83ff1642 0x157470f85bb007e 0x8c2f181cf09da 0x1b42d786528047))) (q (q (w 0x28619a8bfc807f 0x2db444b85bd10d9 0xeac684876f1126 0xb420f7c3cd0796) (w 0x9640d5889f1db2 0x434a128c3e50512 0x16ac813428798ea 0xd6c12843ff93be)) (q (w 0x3212128c3ab06c6 0x165c26885030192 0x1e8414383ff04a2 0x22cc45b884d1022) (w 0xe1c30f874f0a7e 0x16cc7af8cf7030e 0x1b247df8ef50b32 0x1bd425d84b51e22)))) (q (q (q (w 0x1dcc1e683ab03de 0x4242128c3c90bce 0x1f4a1ffc3cd0796 0x3d7c85c900f037e) (w 0x12d47df85af0b66 0x9441ff86f50976 0x1dcc66e83cd0e5e 0x179c0e785bb0efe)) (q (w 0x8c3bf8d650046 0x110c02086608047 0x197c25f8660839f 0xffe25d8e3e84a3) (w 0x13cc00e88c71e69 0x110c64581ce885f 0x19845a7865c839f 0x10ee19a8c828863))) (q (q (w 0x79c0cf8fdd1d05 0x1b5450e44c98cbe 0x16f62198e5e8b07 0x190653486f30029) (w 0x1c0a322c1e10cc1 0x194e330865d0506 0x19b613d827f0cbd 0x3f6a37ece1713a5)) (q (w 0x54858476fa032 0x10c3304787802e 0x10f454247dd8082 0x10c41fd804290ab) (w 0x21662c785910242 0x414a449c411140d 0x3d8c5f848cf89ea 0x1ce435786270d22)))))) (q (q (q (q (q (w 0xa1438148d78daa 0x255c56b865e9253 0x13d43ee4a858862 0x41cc5ec4a9d89e6) (w 0x12ec25b8b54958b 0x11ec3788adc95eb 0x2db60358c8096d3 0x2b160918ac50685)) (q (w 0x11f400b86f311f1 0x2dbe54290430fba 0x308404180db1c59 0x3ffc0348b6f0112) (w 0x8c54e803f033a 0x3bdc011403f8b76 0x190206dc03f0576 0x4845e74641a046))) (q (q (w 0x8b415d8641150a 0x366458d8c3e96df 0x2e563988761117a 0x8c0e78ffd0c26) (w 0x1ae44f44bab8756 0x316468982c90532 0x22fc45e88111636 0x6ac30987310ec2)) (q (w 0x184e0ee81a903e2 0x275c7b682991725 0x2f0e52a89ed137e 0x2f0c5cacb9519d1) (w 0x159c396830b0c26 0x7400c856b1756 0x37b2309c0230756 0x1b44309878f2042)))) (q (q (q (w 0x4841b6837116de 0x36c2768a85078e 0xfc320822d0576 0x1fca01fc0230b76) (w 0x2e547e98cb51c56 0x36e7778cd51e7e 0x184e50786d51419 0x1602320c1e10fe9)) (q (w 0xc223c7c279008e 0x24bc3c780db1c8e 0x1b440448fff06e2 0x27b206dc0230cbe) (w 0xb247f744c38986 0x1d2c08488b31022 0x7c2084c8510986 0x7c652e89ed076a))) (q (q (w 0x4240f883870df9 0x70c023820f0616 0x96414b82b50356 0x3bbc2b580db06ce) (w 0x8842cc8a9d1ffe 0x197c13c86d11ebe 0x19042dd86c90046 0x405c2cb8089150a)) (q (w 0x10c42c83fb0866 0x2a743298ac51d9e 0x1dba06dc03f0046 0x163c2cb85b30242) (w 0xd9c00e8b6d0902 0xaec7ff85bb150a 0x37bc0908015044e 0x36c01f8023003a))))) (q (q (q (w 0x24a410385808213 0x197c38182791926 0x3f5a103c2bb03ba 0x33cc459881b1bba) (w 0x7245e18b950e92 0x132432f8de10756 0x32ec7ed80890e06 0xaec00c8eef040e)) (q (w 0xc2c00e86530886 0x118a103cf1106e2 0x13347ed8039180a 0xe5416b8deb0b5e) (w 0x642dd82071bda 0x194c22185670e5a 0x13b406d801d007e 0xd9a01cc1090046))) (q (q (w 0x6640cd865f1252 0x67c32f41098576 0x224090870306da 0x8c01c81091fb6) (w 0xe606d82bb007e 0x21dc32782c50f79 0x1184102872c807f 0x66621180db8ace)) (q (w 0x12d40cc8baf03d9 0x21c21e84050cba 0x163c2cb85af0246 0x3c8c046825107fe) (w 0xccc0230072 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,153937533927429),(1,569519823655680271254642270358),(5,30830375736082308503060484),(6,9445872513348911407301),(7,16980582601),(8,14093884491596361850967),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,106663500726384),(16,106663500726277),(17,136904634491092),(21,14362566807),(22,115708633899865784369771796588578694283268),(23,51510161012201296523880265518810185732),(24,15385134050510079713299),(25,106663500726279),(26,145140367032329),(28,628948803928172431159626154171),(30,106663500726409),(31,1042382389300726555424177168405),(32,106663836401810),(33,109414427410578),(35,1638537),(36,1376393),(37,1450155),(41,11364230224052650172469),(42,3383639),(43,3449175),(45,15089778950057228369924),(46,15906611389),(47,2292105426830165765949484571869188),(48,309519165923766793322745184324),(49,933444572722269588262039453700),(50,1764780107389483911016690844114966),(51,11363464596172608692259),(55,13691617436),(60,127008760520743),(61,14942214005766452543494),(62,102763306749625409194270793),(63,1711436586065502237),(64,7748727257969705503761091743334431),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,1144045709810909342),(72,7646782895129759473395760938139652),(73,12080996517),(76,1513254010252525640),(77,11363757330148522106900),(78,126457461932231),(79,13909408048604793733149),(80,1121499123834806441),(81,3121473),(84,129660319644891343849947155),(89,15167840403),(91,628938225310561803659136442462),(102,10182836931263069331474),(103,10182981046451145187346),(107,98966516703378),(108,14228349077),(109,9187415407944057299111),(113,103367843446410118131081241),(118,2576168111189302633407583976308809),(119,968380583385489559),(122,100066162565266),(123,117658348609682),(124,117659959222418),(127,92367500042293),(128,1121500773102297254),(129,120411020517526),(130,633888167466850970347776679961),(132,5152311465089714784562296055439523),(133,1720444884831944759),(135,15121510078609214046209153087049875460),(139,18611017479185178991377928238252908562),(152,1441185969377509405),(154,841895944026646574139248672797),(157,927843789497966747),(158,136902688022697),(169,1297054836503805975),(170,970660447901533800572012208134),(171,1148547112294277310),(173,107214464581781),(175,11437373172956055117849),(177,93694961005834405761302547),(178,130869688240410236721250326),(193,1297054836638056472),(195,10805821596),(203,563009331009085466),(204,628948803928172431159625998498),(206,8670969634171383144620),(208,855787295844130979),(210,1884184),(214,69822948220969),(219,1541591888941272553707278082113540),(224,524942193923226597285644378258),(225,98967322140834),(226,98967590576290),(227,591803649728849601438074339491),(229,1396185707164540963),(231,571996610354788228586875986066),(234,122060489269402),(235,10847144907794660253730),(236,986392784549527699),(239,64684541936387270565503131),(246,819750800968704162),(247,631425590258341001767767466164),(248,628949710179770228023090970714),(250,792319406362154828956076138533),(251,1387139475112828948),(252,11363577186163293044765),(254,15089787958356128956422),(270,427444169070258131296160701311447841546259),(276,1058459173606678686),(279,349852647164885770433749009405572065624226),(284,1342130966160039973),(285,1148521271623344298),(286,96725429042773705840017453),(287,8518926508084899576100688876322820),(289,792373507637275007030577659936),(290,130870204740245898366631972),(293,855786745484386458),(296,127008761307302),(297,1144040761404153919),(303,37783433354933995483627568),(304,1396148323836420118),(307,117661972242521),(308,115763133189788545134796850),(309,16711884903),(310,11437481256048577101871),(312,128452426897000134244384806),(313,106663500726289),(320,139654889168955),(323,100067638190133),(326,16980582616),(329,1148547112294113455),(330,11879694508),(341,855785096552456355),(351,28412966877251568434323481),(355,1148538315932745878),(361,126456857641106),(368,76170148892979588765204635),(370,8228103644170304176287),(373,314473646274547786197221392422),(378,103668635911126749116792840),(379,314464276287901637862232571929),(391,2576168110281095460022938507722777),(392,11437526295343385714710),(397,100066833408057),(398,8781713157805590405283),(407,1139540462862295221),(417,999920078253678739),(418,1040449725718405270),(419,1391681012522254396),(420,14093884496544566853711),(421,1153061707843354831),(422,124826276897692723404488783),(425,52177918776150750486774610028721848348),(426,136353804877913),(427,1071983720075354287),(444,121510330073178),(445,98966516719765),(447,1711436585461309485),(448,117112149319766),(454,14020088513050473570349),(455,93091900048575592447320089),(456,302086991515223153515914739732),(465,138551150198964),(466,14228742341),(467,14130777971495765762101),(478,1720444884227678255),(480,945879886451073128450752921647),(481,945879886451073128450752921631),(490,139650796044470),(491,1121514519010992287),(494,3137917),(496,4686036005156035461182),(503,1459212463790161989),(508,8375794703545371508872),(511,127008761307339),(512,70730351792736862132076698),(516,31606021166182012653198222890172974050588663791620),(519,11476992165),(522,11953868503918762827842),(526,112163609419970),(527,7822320315492702863515),(528,7969948313477736579208),(534,12027736546106405347394),(535,8191345281054807711931),(536,1040455772562571422),(541,9187518984687434784937),(545,963883583378350274),(546,1035941177416278210),(547,11363577188362450542617),(548,623959259710356020936250417205),(549,12581251463255037460505),(552,12819243180),(553,3514649),(555,71334740848004541286244489),(558,1711436585125765173),(571,9408830389920308936850),(578,139102651064468),(580,66195846807381092649484442),(588,9445732883617648541856),(597,12617969311018801291286),(599,12618072894360322195535),(611,1720444884026351671),(612,4827785482279636816563271749746851),(615,114912791199944),(619,69289741691827889437086523318596182098),(623,14351958748145626693636),(624,14647124667723489001476),(625,519972560624358359966120099823143394344966),(635,981902380739748003),(648,544758907139085350017688649883),(656,1711437685778513973),(664,14967005335),(675,117661166936153),(678,116561655308377),(681,75263823593768775262331042),(692,571996610354788228586875986083),(701,12765709898993914953754),(703,8670956121723435024564),(705,8634031059443645276244),(706,1139547610694770875),(724,230284051237417362433687814148),(725,963886874127425559),(733,1139547609822355643),(734,8523301092793513304232),(742,11806479219253901189161),(751,235235811468354868127023104006),(752,93090424327065744601022489),(777,1053952272491208776),(800,127007016214695),(802,1040455772025512105),(809,9371999958766018216134),(812,4612172439626495467540),(822,127008761045163),(825,11585118262331840045082),(827,1153061708111863998),(832,16644374640),(835,130857656180934),(838,1121517267924459541),(839,115154685747236362636640330),(846,72241988714110318246510746),(857,563010433741979690),(865,208915733127213),(868,16913375466),(869,71939757254703061325463722),(880,128658296529007),(884,8539483772414766191041708695150614),(885,136903694672041),(894,13423247412),(895,112161730027669),(898,4686036004055584063548),(902,28413003779759010004525081),(907,1945622115810689074),(919,140204444442839),(928,15237492543925791449141),(935,1711436585126035509),(942,13355992210650044391498),(946,12544177830024219893785),(950,188421),(962,14351864145614343290884),(963,67103316034432797427089554),(964,14499438098204019703812),(965,1144019321196175518),(966,14647012050793696116740),(968,3547445),(969,14942159955973048942596),(970,14794631044877875544068),(971,13909259411126936551492),(972,98966986522773),(973,1071983720074371111),(974,7748648061243099940566988172492855),(975,1058472920119468213),(976,3547457),(977,14056689230934203318308),(979,3252489),(980,14315015698961427202052),(981,14499483139698522718212),(982,14610163604140780027908),(983,1121517267924459716),(984,14942204997467551956996),(985,1909593318791725106),(986,14351918195407746891782),(987,972895730905194646),(988,14610172612439680614406),(989,1860053722890649650),(990,1896082519909613618),(991,1720444882751512631),(992,1927607717301207090),(993,3252501),(995,1153061707843297487),(996,1531290399598616581),(997,8781690634857973399710),(998,136903493492920),(999,3121493),(1000,129207314702514),(1001,15436677288),(1002,3121461),(1003,126457260343398),(1004,3547417),(1005,13423149168),(1006,1040455771756970130),(1007,1058470719216558134),(1008,3514711),(1011,193132549993065123368197554182),(1012,522472963416333114554352582802),(1014,15436791894),(1015,38388007008272639450325014),(1017,109962437992520),(1018,1638568),(1019,136903760986184),(1020,12080586804),(1021,3219755),(1023,3568263526443546791099684667418792828747341842),(1025,3514715),(1026,959382727630176315),(1027,1040432131384615062),(1029,3383643),(1031,8523224525002375504008),(1032,3449141),(1034,36573252940546272940818452),(1035,2629943),(1037,3449143),(1039,3547447),(1040,999920078253891738),(1041,3416379),(1042,126941712344346214680379418),(1043,3416411),(1044,470968576149796767899684002923542193684484),(1045,1148520721666203814),(1049,8634112169872106864802),(1050,1878068121400131634),(1051,3219781),(1053,3187015),(1055,3252551),(1056,1396163717200535577),(1057,3219787),(1061,14094366414690984083550),(1062,3449173),(1063,14362288214),(1066,69823804997469932564807875),(1069,981891382267494490),(1071,873800593164091450),(1072,9408807852129016660127),(1074,1035934577795940454),(1075,140204712829116),(1076,12618117933655130808342),(1077,589330491430671611160809824443),(1078,113261375897624),(1079,8523413693230766112934),(1080,1751954682080706564),(1081,1153058408234639559),(1082,11363577188362316300313),(1083,3449189),(1084,1711436586065559605),(1085,3481959),(1086,37783101322572609528234026),(1087,3416427),(1088,3481963),(1089,927851486079336520),(1090,124259244089522),(1092,3481969),(1093,1053948976305422442),(1094,1144027566728003710),(1095,1116999371088609400),(1096,1135013769598091388),(1097,963880277192122437),(1098,954876382378442836),(1099,963883581633183830),(1100,3800452668132514504777),(1103,1387141674270367780),(1104,8523395679381676802206),(1108,1062978719441445059),(1109,210015244632123),(1111,1387177408398270500),(1112,8781708649257691111597),(1116,1711437685778645084),(1117,5111709495288378086621959461093541),(1121,3137883),(1123,1058467972988494019),(1124,11806186455591039664169),(1125,1387201049911582773),(1126,6789217068525479542932),(1127,124259512311955),(1128,11437553315291949621286),(1129,126455112409128),(1130,4464494904794943995929),(1131,572019282264277054),(1132,15385147566257972330546),(1134,1062978720179380399),(1135,103366958029716727928602697),(1136,12617969311019002544150),(1138,1720444882751512638),(1140,11437553313642615029798),(1142,15790894868886461235250),(1144,873787397950611559),(1146,63473212966833970282993973806837661702),(1148,9298230999068712730826),(1150,8707854107422429356228),(1152,8781690634858308944030),(1154,517250301749771223843806740208948506312708),(1156,1139513522209980564),(1158,1711496509650845756),(1160,1153061708312830135),(1161,2793753),(1162,9298230999067840258243),(1163,119859250700411),(1164,124259109609619),(1166,972894631594852509),(1168,981884780365406231),(1170,12215189561),(1172,1144045712696787135),(1174,130857387475139),(1175,103915862605979),(1177,126458200129622),(1179,129206912049330),(1180,9408911456362869244086),(1181,139650460000379),(1183,129206710608035),(1185,12618144953603694714902),(1187,1720444882952609847),(1189,15704498285),(1191,14094150241908870299742),(1193,113261375971486),(1195,113262516822174),(1197,9150409311109021220904),(1199,33234391602692647654834190029645561910),(1201,1035941175671111782),(1203,972891332455989384),(1205,7158066364011812626543),(1207,12215083159),(1209,8781708641010212880551),(1211,1148547113099509926),(1213,38388006850642804201660441),(1215,1062978718233223331),(1217,9408879931715770310831),(1219,534975057619179537808024170889405196713988),(1221,569483248557709473859642834972),(1238,109963646402618),(1327,1884281),(1328,16644882552),(1329,2031846),(1330,6936795524714514554937),(1331,126458065264724),(1332,1071985916682657955),(1333,1035927977974439990),(1334,8523301092793580413097),(1335,8523413693780588945577),(1336,1040455772025462947),(1337,9445872513348911407290),(1338,206716306915383),(1339,1071986469458452675),(1340,4686036004052966744086),(1341,104576584825608357357985818),(1342,14462598659850004201478),(1343,1139515171880214682),(1344,1582191371073917402547305542893572),(1345,3456780219553411529659257598443901719781883908),(1346,1040455772562514078),(1347,1040453574143393993),(1348,1711436586065690677),(1349,1711436586065731637),(1350,1148549312122773662),(1351,9408897944465281007823),(1352,139104127639708),(1353,1148557009912447166),(1354,215427259018345915894806757401),(1355,3383607),(1356,3088695),(1357,210470662604424519479910858758),(1358,1040455773435093154),(1359,37783433282876401110130710),(1360,1062978719374139562),(1361,579387977797812130688010534940),(1362,1720444884831821886),(1363,8781708649255677542556),(1364,7859159753297432559763),(1365,1139541013624758459),(1366,114859537981652103437107245),(1367,12544763301824874299412),(1368,573100806694872227202540322210199157915652),(1369,129208120131762),(1370,26297272802366881110859801),(1371,8781708649257825427661),(1372,2089303612203088261587729672962052),(1373,93694961032856553415655449),(1374,1032561981787847661557481783300),(1375,544759813722670512407171031194),(1376,109412288189644064143761482),(1377,1148548761293119647),(1378,70730351788228314702241939),(1379,14093884496544365502543),(1380,14130485214428430483478),(1381,16711868600),(1382,140754468577483),(1383,9298226486671918473370),(1384,9482626373415073366170),(1385,14020669548878781431934),(1386,1387175209643450404),(1387,131404995747998),(1388,1630371791967707210),(1389,13355992210650044391466),(1390,1071985917487964323),(1391,1040435979809480854),(1392,1342104578082299938),(1393,14130485216627453763609),(1394,1121518367436087446),(1395,1769969080590188548),(1396,8117540287063797440659),(1397,11363757331797856657444),(1398,573077880067852924933069350590333751803963),(1399,4612100382032457539620),(1400,3137845),(1401,1121496924677259414),(1402,1040445327000658083),(1403,12544195846072802246676),(1404,3383611),(1405,17114800344),(1406,1040455773166575782),(1407,3252519),(1408,11400484201054459207700),(1409,1396149973036736534),(1410,3137879),(1411,11437553330685045260313),(1412,208915598639163),(1413,1121500773102297238),(1414,693273021577830176428665282580),(1415,3383679),(1416,17181909205),(1417,3137913),(1418,10330573027183562006550),(1419,7933050314582723428508),(1420,208915598762044),(1421,3416445),(1422,11437247068867953836054),(1423,17114800343),(1424,136903694655657),(1425,3416405),(1426,999917878962200774),(1427,2576175530365434110226118603751428),(1428,3514709),(1429,15827702778744751554580),(1430,900822185760301114),(1431,69124237313667704336075293944535506994),(1432,210564597612600),(1433,126455112409190),(1434,8191327264458147291295),(1435,36573400640615597048528916),(1436,70730351788228314701947027),(1437,1071983720075550921),(1438,140754199961781),(1439,206716306890777),(1440,136903627546793),(1441,9335106464569808617644),(1442,140754200223957),(1443,140754200223945),(1444,210015244501051),(1445,3121529),(1446,1391679361644118066),(1447,131405465313438),(1448,140754468692156),(1449,127006882062499),(1450,1071983718196240547),(1451,140204713033947),(1452,3416373),(1453,136903694672053),(1454,8117540287063797637315),(1455,140754199945385),(1456,67103500542403732950991004),(1457,69823804871354847736512678),(1458,15436415088),(1459,9187518980838405775496),(1460,8671010166567828152483),(1461,12544200349672563974212),(1462,138552223965364),(1464,16711852216),(1465,16912449639),(1466,140754602877118),(1467,128657491206267),(1468,3219739),(1469,16913318012),(1470,17181909207),(1471,855787295844245658),(1472,1148521271623344282),(1473,3449209),(1474,1144036913717887150),(1475,8117540287063797637321),(1476,222852178285380721557119303684),(1477,103366625961301253300871193),(1478,68312352435422232300568732),(1479,3088727),(1480,1153061708312797359),(1481,279793189442561488444102877220),(1483,1153058408301519029),(1484,1873531533873578016),(1485,1035952722691031239),(1486,8523395679932774949014),(1487,14130669882906021371977),(1488,11363464596172608708628),(1489,1076488969238724799),(1490,1071983720075288745),(1491,136904164745432),(1492,4685914399168258334775),(1494,2576175534295291583223646478450692),(1495,124258908332215),(1496,1071986469458731210),(1497,1139531116745236676),(1498,14130620340011451170884),(1499,3137847),(1500,38387896201687616417316902),(1501,136903627710648),(1502,9187518998432739565704),(1503,93701049143017298549768254),(1504,1153061708111470767),(1506,1715941285204705374),(1507,4686036005156035477596),(1508,1724947384947671100),(1509,68312057278507104712540306),(1510,1117010361305341977),(1512,103366625974812602274340889),(1513,1153061708111790287),(1515,1153061708111732943),(1517,1711436585461702748),(1518,1040453574143418569),(1521,12655038424156780027926),(1522,106663500726313),(1523,7822248249102035091607),(1524,1387139475112747028),(1525,1544804499364626526),(1526,1071983720075174051),(1527,71032767728592055201939643),(1528,1720444884026744894),(1530,1153061708111864030),(1531,12618253038345417015366),(1532,1135011022027194517),(1533,309521886228221855122902892617),(1534,842274297670394025),(1535,11363464597822077575204),(1536,126457259892838),(1537,140204713017564),(1538,128656686538949),(1539,128657827389637),(1541,115461086585174478713471070),(1542,9408956492909703970936),(1543,1121517267924459668),(1544,102266795630643),(1545,1153061707239055519),(1546,1720444884026581023),(1547,126458065911892),(1548,11437247068867953836070),(1549,14020669512591273336924),(1550,1053944575775555645),(1551,12617996332616766644249),(1553,16980353196),(1554,139103053717676),(1555,103366367679854926216224793),(1556,14093884496542821761055),(1557,14093884496542821703711),(1558,9445872498505571590354),(1559,1153060608599883932),(1560,15906717853),(1561,1053967122341511371),(1562,8523251547150365376681),(1563,13356005721448926502954),(1564,981901272838471763),(1565,9408897943914652590243),(1566,15436775508),(1568,103371643980144689380253778),(1569,1148548761561784510),(1570,1058450378654703779),(1571,63145266913761302414550941022370381909),(1572,8191345279406077190304),(1573,767592648161838580105249964054),(1574,37783433413506081285963832),(1575,2170460488623621847028147241238548),(1576,115459278781717465495486488),(1577,103366625961301251488899097),(1578,11363865418738669363250),(1579,1071985919434350793),(1580,1711437685778645052),(1581,3121495),(1582,100066833342518),(1583,1711436585461702716),(1584,12618144953603694714950),(1585,93091900048575593386844185),(1586,14020088513049064284189),(1587,71637488735172821102379162),(1588,9335110951675620638893),(1589,1004406083547447455),(1590,116561655242836),(1591,8043735249083731468372),(1592,14228070484),(1593,1040449725382860996),(1594,12080062519),(1595,1148538315999994054),(1596,13422690407),(1597,1062978720179642575),(1598,8781690634858913194150),(1599,954873079749468244),(1601,8523251548799699968169),(1603,1720444885033402430),(1604,1711437685778645045),(1605,127006881947811),(1606,65289927305006456960729237),(1607,128655343722619),(1608,15436677232),(1609,8818561578617231671459),(1610,1720444884228071486),(1611,77077839584549566758051999),(1612,11437260581316170539046),(1613,119859250716795),(1614,2031784),(1615,31606333380699177568241962379605092994321309892614),(1616,1724945734069534770),(1617,9408897943914652590239),(1618,1153061707037761695),(1620,12483625018),(1621,140754200207561),(1622,12080971828),(1623,1148547113099649225),(1624,1878068122004111410),(1625,990910129817362633),(1626,117659019386966),(1627,8191345279406211408032),(1628,11437553315291949621270),(1630,38365611197765780921311502653806152128594427559940),(1631,1376359),(1632,11363464596172608577555),(1633,11363460092572981411860),(1634,15436415078),(1635,9187518980837935972488),(1636,1121514519010205719),(1637,1884328),(1638,14630576218),(1639,14093884491596093153335),(1640,572017629775437850),(1641,14227767337),(1642,14228455508),(1643,113261375897751),(1644,1396163716932083743),(1645,12617996333166656921622),(1646,140204444442814),(1647,75262569062031781549850772),(1648,11437233557518980341782),(1649,517281374421898235633436473659801773498418),(1650,136355146301539),(1651,15436513332),(1652,17047027838),(1653,1144016572148334655),(1654,1144031967324389459),(1655,1035937877538512948),(1656,14499523693536048365572),(1657,1144042960293060660),(1658,128654940856372),(1659,126457260441652),(1660,15436677192),(1661,1153061707239186583),(1662,102265051635863),(1663,1117005968963780728),(1664,927837192025522216),(1665,1148544913002586302),(1666,9408979019705007964363),(1667,38388006868658304236109877),(1668,927840490963058740),(1669,1711436586065240109),(1670,102262970884154),(1671,1032513932521261816584677580850),(1672,1153060608667197621),(1674,9335110967619613073595),(1675,8117526774614708166811),(1676,12080865429),(1677,11806425144722022850592),(1678,8781690634857772146863),(1679,1071983720075288751),(1680,990912328639266975),(1681,130857387614403),(1682,129206710657187),(1683,129206710624419),(1684,136350717116529),(1685,124259512279187),(1686,767561210961707746907247755289),(1687,1117002666804650025),(1688,9187519002281500098761),(1689,63308864832108697392121138055808999474),(1690,14056689230934203318292),(1691,1878068120326152227),(1692,16912449657),(1693,1896082518835634211),(1694,67103463608383188885553298),(1695,3121463),(1696,1896082520513593394),(1697,1153042465383121052),(1698,172884212840928843907943289145971823394820),(1699,990910129817329860),(1700,12544200351321898524740),(1701,8117526774614708355227),(1702,13624737989),(1703,98967321714740),(1704,860289795624386711),(1705,117572721930475793989894150),(1706,12544177830023884349465),(1707,102762052371028396944760900),(1708,15385134055459090219058),(1709,1540279456911474695),(1710,120960709206164),(1711,100066832883765),(1712,11806479191216153337904),(1713,1004420926081917090),(1714,17181909193),(1715,119859250684011),(1716,120411020501140),(1717,112163609436357),(1718,1067457028019355804),(1719,7890624882220976496232911356428294),(1720,11806479187917081387033),(1721,837768498012176421),(1722,139653412798577),(1723,1144006672784990245),(1724,1764780104064937907077560326832147),(1725,8744603470484557111450),(1726,12544200349122673680409),(1728,17046683751),(1729,15532708003100159041586),(1730,215427259018350419494434127897),(1731,8117553796212875288733),(1732,15436562490),(1733,9445872493556225515707),(1734,1400686560898859058),(1735,38386752472029849033523238),(1736,139101912670389),(1737,37783433354953788840624178),(1738,66801195160903945496641682),(1739,860289795624386715),(1741,990912328840634522),(1742,1715938534814793778),(1743,14093884491595019575358),(1744,1724175665335251888982071854546948),(1745,106663500726345),(1746,16980582584),(1747,579413369261873683508621492378),(1748,126457663045790),(1749,36876702051712625482858546),(1750,851282594758877330),(1751,12685025454),(1752,106663500726393),(1753,119860593516741),(1754,37783433413505531530149944),(1755,14020088513050138288205),(1756,1693419986183954488),(1757,67103500542409780936302778),(1758,36573253062157757671997462),(1759,13356014735245452337194),(1760,309521886043610281603397730324),(1761,16980582615),(1762,1720444884026613847),(1763,8670825501388973662362),(1764,1071983718196175017),(1765,130305551278274),(1766,12544348970109601751060),(1767,1711436583985127484),(1770,995399983804268701),(1771,109963243216948),(1772,103915929641106),(1773,69124237313667704336075293944468381746),(1774,1396149973036736550),(1775,1396148323769294870),(1777,927841590474686518),(1778,1071983720075223209),(1779,1153060608600146101),(1780,15385134056557192298533),(1781,136901614280841),(1782,112162871140533),(1783,70730351788228314702299290),(1784,1139515171880214698),(1785,140754199961769),(1786,837769594638147638),(1787,102266796671027),(1788,127008761233447),(1789,4685914397519326462002),(1790,2474696634190365848155684715511833),(1791,4605276765550311644441555680910001317462802438),(1792,130307363242181),(1793,124808261599429),(1794,990912328102273171),(1795,124808798503109),(1796,1720444884228071483),(1797,64080005230596461146898578),(1798,98959737905176),(1799,12214804537),(1800,208915598770235),(1801,572025879401316411),(1802,1630414673927848043),(1803,109963243298868),(1804,4686036005155968368732),(1805,314473646274709936676339695666),(1806,227057674862651),(1807,1121518367436062918),(1808,8523224523902394065032),(1809,210564866211899),(1810,572025879535648827),(1811,56221692011972671598067764),(1812,4686036004055584309303),(1813,37783433377468488107073609),(1815,14056833363716747206724),(1816,11806479219254102523949),(1817,208915598811195),(1818,229256563925051),(1819,15385134055457680744503),(1820,16644472884),(1821,999917329072120009),(1822,14020097521898660520021),(1824,10805821589),(1825,77379443800615123569705120),(1826,1148544913472209071),(1827,963880284776161431),(1828,968378385771577491),(1829,119860459299015),(1830,119859250684016),(1831,119858042642522),(1832,927843789497942074),(1833,140754468823221),(1834,37783433282875301598502932),(1835,139654889947259),(1837,986405430141468826),(1838,14832804012),(1840,100066162565269),(1841,8191340772507713486999),(1842,9408825884121323061434),(1843,77077839544019371282784442),(1844,9335124487216131555484),(1845,309521583996748921122167324676),(1846,1135028614817333413),(1847,38387859294705713016143897),(1848,9445881502405955641526),(1849,139645493436471),(1850,1067477920552427668),(1851,633902376736029476273035395222),(1852,8744603467186022228116),(1853,9445872475962764271764),(1854,1387141674135920659),(1855,103915929772194),(1856,121510733455532),(1857,1071983718733037726),(1858,115461787854213491823665214),(1859,1148544912465666214),(1860,1139532216055341243),(1862,145655974592827369775372087065332959723524),(1863,139101912670395),(1864,7859263338287885222045),(1865,1153061707843092655),(1866,9335002860335821774996),(1867,140204713017557),(1868,1035945570160484438),(1869,1711437685778686044),(1870,1121513418693992617),(1871,6936804533563976655011),(1872,140204712845502),(1873,1121518367436087494),(1874,136901614297225),(1876,1121526613773295805),(1877,8523224525002509721750),(1878,1148548761762881719),(1879,1148549312122437783),(1880,127008827957394),(1881,67103352909905448570167453),(1883,828758000290545800),(1884,828761849185075261),(1885,12684894366),(1886,8523364145386782736542),(1887,1040435979809628329),(1888,1076489519061254295),(1889,999917328065290387),(1890,131406606360739),(1891,1040456322922242199),(1892,8523418197381021769911),(1893,8781690634858913095846),(1894,11806479191216153337888),(1895,1040449724778561682),(1896,140204713033935),(1897,1157547714076623044),(1898,1148531167764930743),(1899,4612172441275964235802),(1901,1148540514955804839),(1902,9408879927317589729454),(1903,1071983719337238694),(1904,1148547113099706558),(1905,102766738411480520912969796),(1906,8634067138824910708890),(1907,9298194960917522522197),(1908,842270998262964375),(1909,116559507759188),(1910,16913465468),(1911,139654890078331),(1913,1035937872974897223),(1914,138553901777020),(1915,127007687327907),(1918,9408830389920309264538),(1919,963886880972759098),(1920,117661972168787),(1921,1711470121371697260),(1922,12483092538),(1923,1148531167496429731),(1924,990912328102305951),(1925,17046683769),(1926,9372062984418702459000),(1927,1062978719843868847),(1928,16913350765),(1929,1148531167496462499),(1930,68311909709049317496742046),(1932,138554170097787),(1933,17047683198),(1934,139653681725563),(1935,17046683721),(1936,17047289982),(1937,120410684907682),(1939,7600932352364429688944),(1940,12483239994),(1941,16644522042),(1942,2576175522507268708776790024306692),(1943,70729023208277106410512445),(1944,1153058408301519017),(1945,9187424405246566531220),(1947,113812272791734),(1948,11585104751532957933594),(1949,9372080998817211940988),(1950,1035930177400332346),(1951,16912810108),(1952,76775423662211221226373278),(1953,846779546229661850),(1954,8117553783566612283539),(1955,8117553787416043864223),(1956,17047535742),(1957,918837140468826260),(1958,8670969634170376544442),(1959,846820508001854123969818067026),(1960,1153061707239121071),(1961,963872578731434007),(1962,824258248953856148),(1963,995395035397914781),(1965,9371900854832117121108),(1966,1135024768069632083),(1967,14832853164),(1968,113262516879511),(1970,8338901217047823794363),(1971,8707921672961711890605),(1972,8707723493685574607012),(1973,7896062250293172453527),(1975,1053944575909773375),(1976,8191340772507579359426),(1977,120410953392278),(1978,9297996782744386895935),(1979,122608030015637),(1980,8117553796212875280533),(1981,119988322814695694584037380),(1982,11585118260682169860122),(1983,837769594772381754),(1984,15436529718),(1985,120410953392326),(1986,138553901154425),(1987,1711436585461309493),(1988,139654017630367),(1989,68310876628332994337489059),(1990,1035941175671111801),(1991,589330793994095836804391616658),(1992,115461049669148541612539998),(1993,12214804534),(1994,16644489270),(1995,74960116246199239473119380),(1996,106663500767381),(1997,1116992771199557683),(1998,954863182198333499),(1999,100063074836539),(2000,6937153597319948578877451872649270),(2001,1058466873409683663),(2002,846777347407683748),(2003,175925887434769),(2005,15532572889063621042201),(2006,106663500800151),(2007,837768498012741744),(2009,9445732885817342541973),(2010,76774390441858018972123294),(2011,120960977658058),(2012,102266662002749),(2013,14094447481683300024423),(2014,569519521424225365398325313686),(2016,113811936993429),(2017,8634062631925674623125),(2018,76775497467204114939756746),(2020,990912328102273183),(2021,1058450378587398298),(2022,1711436585461702709),(2025,139650191458367),(2026,76775423662211220420968594),(2028,8338770589565932830883),(2029,8523323606392395554974),(2031,1053942376886517823),(2032,14094366441079263150174),(2033,71335294344902343807885467),(2034,136354878521464),(2035,309521885453314471244692078612),(2036,1144050657008746559),(2037,855786745685713044),(2038,954862088324022309),(2040,138554169589859),(2041,109957136179285),(2042,117661166674005),(2043,128656283598954),(2045,16913072252),(2047,124258908332213),(2048,122610244935854),(2049,1144045712696926382),(2050,138549740404849),(2051,855786745148760218),(2052,124258908299445),(2053,121510263587013),(2054,114857324863320493289979996),(2056,8154447284909244899501),(2057,139650191056955),(2058,1116991672023973949),(2060,1135011022027137180),(2061,70729097265500169176367258),(2062,986399931912011934),(2063,120410819076292),(2066,927846539149631651),(2068,14094366441079263150142),(2069,7158165463548002844818),(2070,11585118262331840045098),(2071,8634067138824306417818),(2072,14094150241908870217838),(2073,11275280441),(2074,10805821595),(2075,1319067),(2076,1058458075168858268),(2078,1139540462862434485),(2079,175926021652497),(2080,9150512907099087233144),(2081,999919526551707795),(2082,1873567271357341758),(2083,1071985918628880557),(2084,8633995072433504403602),(2085,842274297536159913),(2086,963872586918969395),(2087,11806461176817845182512),(2088,1144042955796766823),(2091,116559172567189),(2092,8634067138824910356628),(2093,1153060607727722709),(2094,239481113664408589071131366610913509753966854041468946),(2095,846779545692692634),(2096,1135037410910306460),(2097,71032730672951778725888163),(2098,8080606256072827879579),(2099,70730278001253668527440021),(2100,9445872506752915439803),(2101,1153060607526346933),(2102,109963645952058),(2103,8818372425783212032136),(2104,67103500542409780936261790),(2106,986402131472122012),(2108,71637046152936537535758494),(2109,1711470121371779164),(2110,76171108344370895697600716),(2111,9408825884671951364297),(2112,131407344877727),(2114,98963563192379),(2115,846777347407716521),(2116,38387010726461174886883353),(2117,1053942376483864633),(2118,77078356106902678462488762),(2119,1076488967493869762),(2121,69521425968616984666505402),(2122,107214598815895),(2123,21104029944754542925449669512970420228),(2124,1544801748974714930),(2125,116554205945929),(2126,117661167321174),(2128,114912791191752),(2129,927848187544453232),(2130,136903896244420),(2131,16980582613),(2132,138554371711148),(2133,1144052852139614311),(2134,136903762043048),(2135,139651399532657),(2137,139649252049009),(2138,14130485216077697949721),(2139,140204444573927),(2141,102762089264516544363667485),(2143,13422698520),(2144,13423296570),(2145,130307833028780),(2146,11437945212580626333755),(2149,15385638526238595891250),(2150,117661166870614),(2152,109963377516598),(2154,13423263798),(2155,7600887316368625746056),(2156,116560447045689),(2157,11437553313642615029782),(2158,21104029944754542999250156606690738180),(2159,16913375389),(2165,7896062248094149165211)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x287a103c4411c3d 0x12421042218b06 0x7743fa8567086e 0x74011803904a2) (w 0x32d451640398332 0xb168088f5e8333 0x27644f7815f134d 0x183c39642d79466)) (q (w 0x12dc33182f90e52 0xd0c2cb83db0976 0x23404381232086 0x18ec31c87190116) (w 0x3a0a17cc0230072 0x2b1404280830e06 0x18ec31c871905f2 0xe601180390c6e))) (q (q (w 0xbe625e84c10cb9 0x2e9a211c0390046 0x32244e444bd8c0a 0x22f402b8b1b188e) (w 0x7c405b884b117e 0x3bbc7ff85cf0ad6 0x2de01c85e31e22 0x22b4587884b1e41)) (q (w 0x1824306872683e3 0x9e413a865e8987 0x3d0405080b684eb 0x8c01c85e90846) (w 0x1bc26184a2816f 0xdc42ca82590236 0x3cfc3a3890d0b32 0x3bbc01c85cf03e2)))) (q (q (q (w 0x70c5d786c91e22 0x10cc1fd8275016e 0x19b40ec804307e6 0x2a142188fff1e82) (w 0x8c21180390bd2 0x400400987dc816f 0x11f402141c38bd2 0x1bcc11586ab03b2)) (q (w 0x10c454281c3016e 0x8c21180390bd2 0x70e6d3836e816f 0x162c23e8acf0911) (w 0x2374379822b0d56 0x7c445d810883e3 0x2a1400a8fdb044e 0x1c0c26441098576))) (q (q (w 0x4840f8c1791f96 0x2dc15d81090112 0x108c01c80231ffe 0x2dc54e8022816f) (w 0x89c542836e8213 0x1c0c32f4275802a 0x5e41b78fcb033e 0x162408482750112)) (q (w 0xe401180b70e3a 0x24bc2ca40b78846 0x1e042d883fb16a2 0x1c7c46787dd0862) (w 0xe421185e90046 0x16147ea4109816e 0x2dc467810909e6 0x2240f840b78046))))) (q (q (q (q (w 0xaec77b858904ea 0xe40118423016e 0x4261da89ec816f 0x7c63988bc90ebd) (w 0x22404182bd0385 0xf41d28e0484eb 0x2db2211c46108b6 0x301c24084631bd6)) (q (w 0x3a0c0918e051e86 0x1e0421186570086 0x1c6c2b387270e5a 0x179431b863b0c72) (w 0xe405b84c3097a 0x76404244238046 0x762230d00304fe 0x3a0c331808504f6))) (q (q (w 0x24a433141d988c2 0x108c22181d912ae 0x18e401c85e30bca 0x8c05b86370c76) (w 0x108e5668e0483b3 0xfe2230c81b1605 0x122621c855f0092 0x764090817904e9)) (q (w 0x2dc31c863b0c6e 0x340201cc0230072 0x1ca40f783370cfa 0xd2c1e585bb0e5e) (w 0x337401185e70efe 0x5c009801f0072 0x33741a583cb1e26 0xe4011877f0bce)))) (q (q (q (w 0x1be421e865c816f 0x7be1e58e4483b3 0x197a13acda31105 0xf2c749443d8c82) (w 0x2dc1e68cdc8993 0x18dc38140b78072 0x10404287dd0cc6 0x1bcc35540418086)) (q (w 0x1cb430587288b03 0x7060e088cc8b07 0xfec18385831cc5 0x1f7454e866115ae) (w 0xc1e0f183350cbe 0x16261ff83fb0861 0x1b545158e2b1419 0x276c4bd89928b17))) (q (q (w 0x36a2ddc9c513e6 0x36e12884370996 0xcd421bcb631869 0x110c218460983c6) (w 0x1dbe378907c8caf 0x165a3c7c6f31bc9 0x2f92428c2f907fe 0x34040098015002e)) (q (w 0x22ee2fd834a90b3 0x145a467c3390e51 0x41ac3ab800d1bb2 0x1f4a497c4e70b6e) (w 0x345d94a9d866a 0x742018bca801b 0x5c42cb8def0036 0x3b32201c3d30ee2)))))) (q (q (q (q (q (w 0x1aaa3b8c2ef102e 0x35343538d4d1c02 0x2b162f38772902f 0x2c42567c5651641) (w 0x2d3c8374b6f8efe 0x199c5994b95a1ae 0x4c00b801e9667 0x2eae69a874e974f)) (q (w 0x5a5d9c3871ca9 0x26325e1c5fb0bfa 0x34ac4324bc9863e 0x1de2432c6230c5a) (w 0x2bd48244bcb879e 0x78c75b4bcfa03a 0x2f3e5e78d3c97ab 0x2eaa5ecc2b71ded))) (q (q (w 0x24e25d5c299070e 0xfec49649398df2 0xe4c124836c97bf 0x195a5f0c2af1e96) (w 0x33f232bc5fb0bfa 0x398c2408def00d6 0x303433f888297cb 0x220c33f8cfe97e7)) (q (w 0xffc31d84769107 0xd0c09088831813 0x139c2d681d50b1e 0x220e2f381ef16de) (w 0x30220ecc63903b1 0x10f2604c58f0686 0x195c2188bc3151a 0x198a21ec5fd0bf6)))) (q (q (q (w 0x2fca320c6fb0c82 0x19042fe85fb16de 0x17ec21e86390886 0x17ee3be905a887b) (w 0x190652a875d149d 0x19044868ad91839 0x195e78c8b1b10fe 0x2f0e31c863b0105)) (q (w 0x15a65e185690105 0x27aa5f9ce0f0e45 0x2fcc52c89ff032e 0x15a41fd866103c6) (w 0x1862606c7f51786 0x47c606853f2142 0x195c838813b113a 0x1de436886f91e22))) (q (q (w 0x11946a68dbb1c8a 0x7542fd858f021a 0x220c5b784e70b5a 0x255c4bb413b887a) (w 0x231c77081710886 0x16b42f381d5151e 0x310a09dc4e70276 0x2a340218be51e26)) (q (w 0x2c40b78441087e 0x139c7b981d51f06 0x2f3a21ec13b0bee 0x23422089391d86) (w 0x2b0c74148838bee 0x18dc2fb81ef10d6 0x5d4288486b8dde 0x16b47b981d50aaa))))) (q (q (q (q (w 0x21ac7a684e71ee2 0x10f409d85f71dc2 0x10f66188d6c8277 0x14464e7837d148d) (w 0x23ec4ba8e6b148d 0x19a433f8a0a8bef 0x4ec5b78fe50276 0x21ae3358a108277)) (q (w 0x38c249ccf111899 0x27921bfc37f0146 0x25d652389f9032e 0x290c4fc85f713c9) (w 0x137e26f88348bef 0x212546cca319fd 0x36c25e7c6390c76 0x10cc2024c0d802a))) (q (q (w 0x144628889f89843 0x92a61fc6791495 0x492623c3cd0242 0x320603584710106) (w 0x321684081710ef1 0x329e25b83fb1bdd 0x4ea22ac4550cc1 0x40d430c4cbba03e)) (q (w 0x32ec602808b0996 0x179c2b081d50b1e 0x32ee09d84e70b5a 0x3e3a689c66f12c5) (w 0x1a447c86cf08fa 0xa4c0924d2b80d6 0x5c6d841258112 0x17473c4d35802a)))) (q (q (q (w 0x21431f8d2a9adb 0x49604486f7024a 0x298a606cc0d19fd 0x2dbc60681711dc2) (w 0x16b454788c7024a 0x179c0ea85fb09ce 0x2b46b441259976 0x4ec0ea8561024a)) (q (w 0xc8432c41258bce 0x17ee42089a28277 0xf3c0f282b70611 0x2a3e1e6877883cb) (w 0x165a5b7c2310475 0x78c7434c0d994e 0x32ee0ed8308994f 0x2a12695c2290d55))) (q (q (w 0x2240468ee10c6e 0x19d633a8d009aff 0x10f63ab843d0ea5 0x1d0233fc67f141d) (w 0x4946384d018c4e 0x288c3998db49b33 0x29026d1ca21143a 0x19bc5234da78cde)) (q (w 0x36d633789f89b63 0xf926ddc6370f1d 0x40fc02f87ab06ea 0x374615090ca86eb) (w 0x368c44e86371a1d 0xddc18b8a750542 0x374e51189f313be 0x19fa6ecc1ef14c5))))))) (q (q (q (q (q (q (w 0x2e241774de18cf2 0x2a5c35a86b706a2 0x226c04f8c4d1046 0x29d41508317113a) (w 0x27cc50e89df06ee 0x3c6447789691446 0x2e261bb8ce285df 0x2e22671cb1b1046)) (q (w 0x19ec5084b898542 0x38067228a629bcb 0x9d600b801504e9 0x294a702c6791bc9) (w 0x942702ce050cfe 0x2e9a716c63b03ba 0x12aa5d3c3cd1e26 0x38fe3da878501d2))) (q (q (w 0xec01b88e11261 0x23866538de48077 0xf447838ed51e4d 0xbb42148abc9cb3) (w 0x92411846558caa 0x397e1e888948493 0x41d2731ce2d08ed 0xf341b44e798236)) (q (w 0x3e741774e8b8242 0x397c3bb42ef93e6 0x19e472c4e5f8696 0x3ad618a89a29d4f) (w 0x1e3471f80e919c1 0x8ba670c7ad0f52 0x240423d8b691162 0x1bbc31b83cd0ee6)))) (q (q (q (w 0x23c44b1422f9dc2 0x18dc1e889009163 0x7b2478cee10dde 0x4c3c34901833e) (w 0x5c460682c68f0f 0x310a5b4c4ed02ea 0x3d271fce671e6e 0x11bc7324ec38032)) (q (w 0x22c27684411106 0x218664b886088df 0x1202441c7e10a4d 0x37bc69e80131902) (w 0xfec2214c818026 0x382e7ab8e0a992f 0x11ec63d90790edd 0x18dc77088f107a2))) (q (q (w 0x436457789c88edf 0x17f46094c7b93e6 0x304e1bb8f288bfb 0x31344598d412115) (w 0x3ca2609cc13121a 0x3c6469c8c130542 0x304e2698f931e22 0x28b45188e6b13c1)) (q (w 0x304c479896d13ea 0x36726e9c2671ba6 0xa847088e658c4e 0x27ac4ff8a5909a6) (w 0x374c5108a4d145e 0x3c645e583ab1e22 0x179c0f786fb1c8a 0x2a0a6e9c1250efa))))) (q (q (q (q (w 0x18bc3188ce100ee 0x1de26985431b56 0xb1a317cdd314c5 0x179c6ec463181ea) (w 0x2a1c3428a129507 0x29546d884ed0bce 0x374e1bb89c499c3 0x2c6c62f837720d9)) (q (w 0x27f45c489e89bb3 0x18c4f34b898bce 0x2e246ec897913f6 0x2c6c41184530002) (w 0x383c5f9889d114a 0xeac5f281030a7e 0x179c5438e451142 0x3c642768089011a))) (q (q (w 0x303463b406399c2 0x17dc4ba853f021a 0x1ac433784ed0bce 0x2c6c4118b888bef) (w 0x40a337c9fd1f3e 0x2c7453a80dd0a7e 0xc5c3378819113a 0x13b44fe89e90542)) (q (w 0x19bc2fb8da68cdf 0x2a0c78c8ce100c6 0x3802031c62f0efa 0x18e03185e7079e) (w 0x14d22fbc6571139 0x179c2c88c0d0c1e 0x119469e465789da 0xa0c5228e491582)))) (q (q (q (w 0x22041e78bcb1c8a 0x38440cb88b513d6 0x195c0868a8313fe 0x296452987330d62) (w 0x18bc2768063149a 0x18e04485e70efa 0x18c2f383cb0eed 0x2d5c37d908c8c5f)) (q (w 0x1bec3b949758bce 0x25d47c28a589507 0x179c0318a830c5e 0x18c5418a5e92eb) (w 0x3d445ba4ac18bce 0x2f2e1e787769713 0x22b452986b11c21 0x134c31682a10f76))) (q (q (w 0x28bc52289eb13fe 0x323c5608a21149a 0x2e2409289750c5e 0x179c0318bcb1506) (w 0x2d5c142877680c7 0x1df469c462f8bce 0x18c33c8ba692eb 0x2b062f388bb0eee)) (q (w 0x5c47848acd205d 0x2e9e2f387770b62 0x36b42c98acd0801 0x22ec560801316a2) (w 0x2e9c2d880630bce 0x3bf41ad8b508803 0x1ddc2d88b570976 0x2e9c0318f8d0bce)))))) (q (q (q (q (q (w 0x179c200908d0802 0x163c73c85908803 0x100469c4ac19ebe 0x84c61b440192ea) (w 0x2f2e0098d3492eb 0x1664745871d0b21 0x179c62f8bdb06e2 0x38547e44be58242)) (q (w 0x311c15789d298bf 0x317c2cc8f5f10f2 0x227458d887f17ca 0x1b447c9873314ea) (w 0x30fc1e685e70ef2 0x311e20080631796 0x292c62fc67d1371 0xc2c75f8c4d0e66))) (q (q (w 0x40bc4158b6d1e22 0x70c1b882c5033e 0xad45c08baf06de 0x410c5e18121188e) (w 0x2f2c3a285e7079a 0x31c2162c0630802 0x99c1624c478a86 0x2a3c7c642c5824a)) (q (w 0x18c2f382c50e02 0x36f43cd82f2858b 0x33420685048f37 0x16943d687c30f1a) (w 0x24343a38a890712 0x3a44be87451e22 0x27a43cd809f01ca 0x1543e4803b0cf2)))) (q (q (q (w 0x226c5918b1b152e 0xeac7568723113a 0x1ccc37c85e70ef2 0x6242008d9909a6) (w 0x22c7a284770c76 0x398a01dc063058a 0xc6c031808b1e8a 0xb1437c8ead0076)) (q (w 0x3c443a3403b8bce 0x1d14391889d1636 0xec2cc8e0f0e66 0xb142f386f91d5a) (w 0xee61f884f0802 0xec4278125188d 0x1af46db403b94be 0x1d1478c8938819b))) (q (q (w 0x287c2a189fd06ee 0x3a1c33f42c5824a 0x298c75f81e31cb2 0xcac4e989e91376) (w 0x19e41628323062e 0x213c200803b00c6 0x4c00a888a8077 0xf2431842c5802e)) (q (w 0x48c53184411a06 0x13b432b81210f0e 0xc6e01d85e700c6 0x2b7c23285f717e5) (w 0x14fc3078ecf1f6e 0x310c08182c70da2 0x1e1c5b4816f023e 0x13b43a285e708de))))) (q (q (q (q (w 0x41fc849432b8cae 0x3adc3e9446f8bce 0x12dc16382fb05fe 0x156c30780471f6e) (w 0x399c71f8c4308de 0x179c1958c850f0e 0x18c18d865709da 0x2f2a01dc03b0802)) (q (w 0x3a6218dcca51176 0xf243bb432b9b72 0x10a41748dbc88df 0x150c2698abd0caa) (w 0x1ad435b87ac85d3 0xe242d287ac8853 0x1fc2148c4d0e8e 0xc6c53144778e66))) (q (q (w 0x2b0218dc0630076 0x99c17745f78bce 0x4942b58e5f05df 0x304a318c5e70e8a) (w 0x1ddc75385430e8a 0xec18d86310bce 0x18c642780630802 0x27e232ac66913c9)) (q (w 0x19a63a28f191ba2 0x19a431682e911b1 0x1f246ad903f08ee 0x21ec54b80550f42) (w 0x226c4538b231636 0xc5c53a889d1146 0xeac32a854309a6 0x15ac1778ac50da2)))) (q (q (q (w 0x179c3bb81250e8a 0xbbe2f38ce285d3 0x11de44e8b3f1331 0x11dc46c84d105dd) (w 0x28a44f082a1075a 0x3c641748a1713ea 0x19d2174c1250e8a 0x36ac14d8d090662)) (q (w 0x219438e83050616 0x5444b89631902 0x225400b895319ae 0x18c417485fd1ca2) (w 0xec09280630bce 0x10043a2831b1e32 0x5c00a8c8085d3 0x39ac52544778bce))) (q (q (w 0x28742a1897911fe 0x27ec2fe89e7024a 0x18c1748a2b058a 0xba6200831b0076) (w 0x13b45ba8b690f0d 0xec03185e705d2 0xc6e45d8a6285d3 0xdba01dc03b05d2)) (q (w 0x30dc3de8213052e 0x1ccc3bc86d10c4e 0x22cc2f383cd0242 0x29345f288b51102) (w 0x29640318cff14a6 0x28bc269803b0efa 0xba6092803b1442 0x1ccc4f582a11a81)))))))) (q (q (q (q (q (q (q (w 0x22cc5108a2f09a6 0x294c35881251c22 0xec3be8a59149a 0x275414d88748803) (w 0x34a41e88ebf1346 0x28840318cff0802 0x3844459881106ee 0x1ac409282e913fe)) (q (w 0x1df452c8a4d14a6 0x18b457644018076 0x22cc2008a450e02 0x134c17489ff1c22) (w 0x288403185e7145e 0x1ccc52986b1024a 0xec526877d14b2 0x65c56f89ea85d3))) (q (q (w 0x48416389ff1d9e 0x434642816f023e 0x1ac4174865716d2 0x179c3be8a5314b2) (w 0x18c01d8cff149a 0x1ac47328748823f 0x29645268a5306ee 0x27ac1508ba71e32)) (q (w 0x47c2fe8ca513fe 0x28bc269806319fe 0xba6092803b1442 0x47c1748b6916e9) (w 0xec03185e719fe 0x381c22d8de4823f 0x183c3088c0d10a2 0x17dc604812300da)))) (q (q (q (w 0x4945298f23111e 0x1be43bc8f370076 0x76608f81d90bce 0x38b43e58d2f1379) (w 0x22c03181d90c76 0x47c37c803b14a6 0x54409487e680c7 0x18c4708d288253)) (q (w 0x298c01d8a53023e 0x22c201dc11f0636 0x30ec65180170026 0x18e2f38293045e) (w 0x343c516889d1b71 0x1cdc15083170cde 0x27f452a8a1f13d2 0x1bbc31b83ab0cf2))) (q (q (w 0x49403185e71dc2 0x1ffa08fc03b0efa 0xd3c1a8818f014e 0xdfc60c8b1d013e) (w 0x36d439b8377075a 0x226c54b889d1046 0xc5c19588a70f42 0xa846da40a794ce)) (q (w 0x1a2c6d88a6b014e 0x183c4638444814f 0x179c08182c70ab6 0x7660318db4831f) (w 0xeb458e82ef1031 0x36c40ec87370542 0x63c06e84ed062e 0x4943be8063014e))))) (q (q (q (q (w 0x1da0c7ca6b0ad6 0x1545848aad0b4a 0x27c58d8823152e 0x36e403bc89d1136) (w 0xa8418b866f145a 0x290c4f48f9f0e6e 0x287c4be89411206 0x47c0c789fd14aa)) (q (w 0x4943be803b00c6 0x3b841e788f0813f 0x63e00b90a2823f 0x27c08fc11f14c5) (w 0x419204fc03b0bce 0x3c8c0ce8597208e 0x11ec37a85e715ba 0x2342f3876e833b))) (q (q (w 0x1c6468741d9833a 0x298a117c73705de 0x6740ab83d303b2 0x1df404f808b011a) (w 0x3414784409f8076 0x344c0abc5b116ae 0x2d5c31786ef0eee 0x1ddc0ab818f0bce)) (q (w 0x2720abc5e70c5e 0x40c16385970ab6 0x2f042fe8d12813b 0x2fd4092856b014e) (w 0x29e0ab80630bce 0x1e1c0ba81710139 0x179c2768b751712 0x179c5fa80a7013b)))) (q (q (q (w 0x3e12053c03b013e 0xec04f8bf502ae 0x1dc53a41578bce 0x150c39b82a1062e) (w 0x290c4fe89e91f3e 0x25f44a08903145a 0x18c04e8125143e 0x63a031c5e717ea)) (q (w 0x55a03bcbc10bfa 0x27c053807700c6 0x179c04f8bd30076 0xa4c54640638076) (w 0x35fa03bc0630076 0x276531803b0bce 0x8bc40c85fb145d 0xec15083ad0dde))) (q (q (w 0x1dc4ff8a5913d6 0x40a031c0630efa 0x354403184ed15a2 0xec2f38ee11b2e) (w 0x47c531809d00ee 0x298a031c03b0bce 0x18c2f3803b17ea 0x22c3b783d280c7)) (q (w 0x2d5c2f3808d0ef2 0xec031819d0dea 0x159c836403b94c6 0x1de4fe80638e4e) (w 0x19840f68b5f0805 0x37bc606801d0c72 0x2a0c6cb87731176 0x8c85b8cdd0efe)))))) (q (q (q (q (q (w 0x49401d80b70bce 0x159c2b487f4813b 0x27427984f50e4e 0x2a0c1e988bb0e5e) (w 0x2dc2f3877f0046 0x27601d8cdd024a 0x2d3c56b87190cc1 0x337404e85fd08ee)) (q (w 0x22ec54180b7216e 0x1dfc3b981250046 0x198a01dc03b0bce 0x1b543ae409d8392) (w 0x206c11f409f8e72 0xc841da8b07014f 0xb240fa88e8823f 0x22dc408881b0f42))) (q (q (w 0xe1c1da8521047e 0x253c1ee8c1a824b 0x377c06e810282af 0xdcc43a880d152e) (w 0x269c51280391406 0x63e4ec89ef0532 0x395c1c3859d1ca9 0x32451f828d14ba)) (q (w 0x289419a89ef134e 0x28ca0cec33713b2 0x280c1b98ab5031e 0x27644f78a25134e) (w 0x67401c8ceb066e 0x676396818f866a 0x1d4c0ecc5c51b21 0x18820fac7810eaa)))) (q (q (q (w 0x289a117c7530936 0x21a2149c4d509a6 0x1c7420242c7971e 0xffc24042e98e36) (w 0x27840cb89f485df 0xc6e31b8608862f 0x3512195c05d1a21 0x18d441a4351870e)) (q (w 0x1d4c1cc8c2286ff 0x159c37544018eaa 0x27bc1688d770807 0xc8451284470192) (w 0x1b1c61144059022 0x395c6c144458eae 0xc572445b947e 0x28da001c55909ca))) (q (q (w 0x27a223bc7390e76 0x12067e989d31606 0x15a64558f7f0ec1 0x1b406b80190389) (w 0x332486d40d780d6 0x2c3c418881b129e 0x26c52e45c5905a 0x22fa04dc9d913de)) (q (w 0x179e08583b508c2 0x17de1258bf906d1 0x27c22fdc3871b81 0x14da2fec9c70cb2) (w 0x3262308c5ef0aba 0xc5c5184621a026 0x18be1498c38862f 0x284a318c3b513c5))))) (q (q (q (q (w 0x19566e685050822 0x3dfa32bc921144d 0x285a334cceb2026 0x19a2317c62f0526) (w 0x23a337c3ab06ce 0x19d61b6836702e2 0x316233fcdf513d9 0xec317472f8d5a)) (q (w 0x122459d473399da 0x1e1e6298b068edf 0x13d43ee81dd10dd 0x7023cdc71909e6) (w 0x3a0a055c8cd0156 0x18ec5e18bcf010e 0x1f261588ef68383 0x35a23eec1e90cbd))) (q (q (w 0xec4f147e78ac6 0x20d23ffc73513de 0x1b8c348485190e2 0xe0428946e388d2) (w 0xbcc0e681b690cb 0x35bc1d882990546 0x51c0c341b78f52 0x1c320a3c6170c3e)) (q (w 0x3b1c30441cd8a8a 0x28e230fc2ad100e 0x21ee50488698cf6 0xbe421881770a71) (w 0x14cc0bb84309117 0x2a1c1418d628a67 0x741fb892d0cc2 0xfde21c842107f2)))) (q (q (q (w 0x8221fcc5bf1891 0x2e7244ac0930096 0xb1c6dc48a38ab6 0x3dc2988ae8858f) (w 0x127460748b182ee 0x89473448bb8a2a 0x1dfc02048cd80d2 0x5c00980150e4e)) (q (w 0x5c0098bcb111e 0x223e6d4853f002a 0x300a46cc5c10a25 0x238643385c104ae) (w 0xed4186829906a1 0x40ac15a8fb486a3 0x23c600b80150026 0xb4a49cc299023d))) (q (q (w 0x5c00980150082 0x10c66b853b0bda 0x10600a80170026 0x157c021c01304e9) (w 0x174c07640418082 0x159c02140ed8e76 0x3b626d80ec8087 0x9d64a185d317d5)) (q (w 0x2fc66080a91025 0xa6c26d811301be 0x10e0218afa8153 0xb4e021833511e1) (w 0x216c162858510bd 0x22fc4a18bf1098e 0x207440d88910fc2 0xcc072815f023e))))))) (q (q (q (q (q (q (w 0x5400982730042 0x10444b888f002e 0xa64021888d076a 0x5c00f896b10da) (w 0x10c44680150026 0x8642c82d31bc6 0x4c01e833721ad 0x846848017002a)) (q (w 0x2aac222402190b2 0x8433c8cfe8067 0x5c00a8013003e 0x5654887588027) (w 0x90a00bc2470415 0xfc4236401f8302 0x136c2e98c9f0a46 0xce0198400807b))) (q (q (w 0x1d52020c73f1ab1 0x10e3be8c0303b2 0x2e2208fc0cd0f55 0x7344ee41818bda) (w 0x27c45038995140a 0x52c0cd8cde839b 0x934612806f1c16 0x1d5c25082af1b2a)) (q (w 0x337a0ecc3970eaa 0x39ea121c0690296 0x30bc0378c67015a 0x128415780190486) (w 0x90e1cb87550eae 0xec123c5b70071 0xe5c3ab824303b2 0x144c24f86fe83b3)))) (q (q (q (w 0x1b6c51c42438a1e 0xccc16f42738e76 0x1d9c1398762858b 0xb4e208899484e7) (w 0xf6a1f8c67b1411 0x1e040ec4401811a 0x1dd4260877683b3 0x232c7f644459e6e)) (q (w 0x11b616083730592 0x16163ab85c7185d 0x28d22e3c3d10025 0x370c78047678cce) (w 0x10442a785050cf6 0x1fdc146485989f2 0x21644f889dd1082 0x2ca44068a970192))) (q (q (w 0xcc60888751026 0x3c3c0858506e2 0xfae38383ea8fef 0x21664dc833513cd) (w 0x30442b48af10591 0x217e2a5872290b7 0x21b64f78dc513c1 0x223600985f117a5)) (q (w 0x9be3af826f0ec5 0x4a447c80b1159 0x22461e783d1194e 0x1e2467883ed0a09) (w 0x2394582894287db 0x232e26a8d92912f 0x1b4433081c905d5 0x2392478cb3b0872))))) (q (q (q (q (w 0x2cc44a34953976e 0x25ae2a58bd092c7 0x180421c8dc90025 0x19f44c649f98bfe) (w 0x28cc01d8a269427 0x28f252fc73d0e86 0x167451d4a678ba6 0x34fc7084a6b9442)) (q (w 0x21400946218c42 0x198a041c083010e 0x19e451c408588b2 0x116636a8a52810f) (w 0x20a53ac67913fd 0x1c0a546c4f509e6 0x4a128c65f04a2 0x295a547c6f10de6))) (q (q (w 0x153c5084abda062 0x15362a689a31442 0x10c2560c3550872 0x13545d44ac585f2) (w 0x296c51d89eb15a3 0x2b447ca4ad79442 0x2b5c7858c71010e 0x24a413f836f1e56)) (q (w 0x3b7c2608eaf0026 0x173c5f3820515a3 0x188c05880f10566 0x10840248ac50c6e) (w 0x14fc29a853902ee 0x6c56083550a9a 0x8141008ad0840b 0x108431186370092)))) (q (q (q (w 0x3c415985cf158a 0x14e40bb801b0162 0x2b041aa854d0a6a 0x3ac456242018a7e) (w 0x14d40bb85e30402 0xd54560853f0a72 0x1d4c24d86cc8403 0x81661186171bce)) (q (w 0x108433081dd0091 0x13c427780830e32 0x26842a88a1e8843 0x269c36a899e8aa3) (w 0x1534210820095a3 0x80629f83551582 0x354210c5c30a25 0x268c2a48a108a9b))) (q (q (w 0x14d22a3c547145e 0x14d2299c5390a66 0x18e421f888b9116 0x79c649865e887f) (w 0x152c5164ac18c76 0x5c7c54ad79342 0x2245ca40178372 0x8b482f41b99d6e)) (q (w 0x31c060802c95d3 0x153c6e6850100fa 0x1f3c6e6402d89aa 0x3bbc7f0407d9c7a) (w 0x151417a8cda818f 0x231c1a1808285eb 0x34606880828687 0x292c476c29911d9)))))) (q (q (q (q (q (w 0x2bb651c89e91486 0x26444ce88ed133d 0x180400948ed9336 0x1f1c3bb8e930c03) (w 0xf341e5801295e3 0x1d5661887549613 0xdb41b3817107b5 0x2cc6392818e963b)) (q (w 0x2cfe045808d07b1 0x17825abc3c51b8d 0x13bc04145e1870e 0x12dc3554b6989e2) (w 0x1c9429b853b0e32 0x4c2ff86f517ae 0xdb458e817112de 0x125423f44b786ce))) (q (q (w 0x13b4392c6a50d56 0x31f25bac71909de 0x12ec3544b898de2 0x1d825c7c7190d4a) (w 0x363464c4b959c46 0xabc1b64b9d8542 0x1e2420587aa974f 0x248453c89e28817)) (q (w 0x174c2ce8e289243 0x27644e189cb1392 0x22c2004ba9939a 0x3942a288968803) (w 0x26844f48a2d176f 0x29f40db864e9787 0xa8c15287ab1b42 0x1fc06686c30e26)))) (q (q (q (w 0x2c6c55d84ab01c6 0x22f443b881b00ae 0xc5435c8545117e 0x38c403f811e836f) (w 0x75a08fc8311166 0x1d1a255c6250c56 0x1e043a9468f8d1e 0xa7c1c28da08e27)) (q (w 0x7dc1668be905a2 0x7431d886e859b 0x21be44187c0870b 0x4a15ec2bd0105) (w 0x20a441c5f10be6 0x15da158c2b10566 0x2f8c5c548c39186 0x7d218cc0e50632))) (q (q (w 0x2f2e6f3858500ba 0x379a3aac39f0ea9 0x22aa0fac1f500ba 0x174c5a44bd18da2) (w 0xb4e169899697a7 0x10e469884c10a65 0x174c3864bd78abe 0x27344e289cb1386)) (q (w 0x28d25f1c9d9131e 0x7325f2ca290ba6 0x1d0c51b41cd8cd6 0x1dca3a1cd6713f6) (w 0x2725f4c77502f2 0x21d450e409d884a 0x2fae67a8627133e 0x272205dc0bb0105))))) (q (q (q (q (w 0x11b25fcc9cd09aa 0x1f02236c29b0642 0x11a47464c098536 0x304676d9002981b) (w 0x3044381808b1141 0x30460ee8afc9143 0x233c5b488731915 0x1f1e5b487c71e0e)) (q (w 0x21ce22080f50a75 0x2d523e3c77f0f8d 0x2bc2467cf070882 0x4a3e3c7c70efe) (w 0x395237ac6f50dee 0x1dda578c3870192 0x28f2609c5ed0efe 0xa1c4e14c198e7e))) (q (q (w 0x1cfc5254c3798ea 0xbec3954c399472 0x3cdc7de453b8a76 0x30ee2f68e711aa2) (w 0x30ec78384bf0a75 0x15742f681810ee6 0x2da43e38c130efe 0x2c9c4fb44bf89de)) (q (w 0x24d44b889cd147e 0x3c1229dc59d11ee 0x204467387d708da 0x3cec29d8c1b1166) (w 0x3fc4c9446d9eb6 0x11b6236898f134e 0x263c4c9859d15dd 0xca44d447c79336)))) (q (q (q (w 0x2f244c747d78642 0x153c4f847d78fae 0x32443a85030536 0x2c041684bc9870e) (w 0x33e41c383210a9e 0x339c61e81a50192 0x22540d481ab1dea 0x1e043e9833503b6)) (q (w 0x1c74268871916fa 0x225602384e516d2 0x2c0638e87190c11 0x126244ac8950fea) (w 0x22c439449982d6 0x20445e48e1690e7 0x31ec45987c7109a 0xe1c42d4bc99836))) (q (q (w 0x425c4e6485b9392 0x304e47b893512e2 0x2f244568b0f1579 0x1f1c609859d1836) (w 0x40623e3cdf710b6 0x131a42dcb6d1d66 0x275c50089ed216a 0x19bc72b87c7134a)) (q (w 0x66c42d84b70cdf 0x36ec14a820b0356 0x13c443984ed09a2 0x11c00b830b1b86) (w 0x1c9c25f8b310e3a 0x1c6432f86d109ca 0x1574396833903ba 0x19ba00bcb69112a))))))))) (q (q (q (q (q (q (q (q (w 0x2b040d5885b06ce 0x5c49487030cda 0x77432f8b310da2 0x1c9c396830b0672) (w 0x134438c88731b86 0x13b42788b690e3a 0x22542ae84bf09ca 0xe1c32a8a3c802f)) (q (w 0x32445f8ae3109a 0x291a14accf90a9e 0x14ec72a44b79f76 0x19a414a84b7070e) (w 0x339c0648f811cae 0x1b2a25bcc3d034a 0x8b43688b750802 0x1c7438c90290ec2))) (q (q (w 0x12dc1da829516d2 0x339c0d28f81052b 0x395c19c8b31187a 0x13446e187270e5a) (w 0x5c2ae84e509da 0xa5200bc4bf112a 0x30f42768e5709a2 0x3e040d28ce709ca)) (q (w 0x1fa214ac4bf1e92 0xa5225bc339204a 0x12dc2364295866a 0x370c562872d052a) (w 0x14bc29885ef0bd6 0x13bc5b48719002e 0x12fc27284ed09e2 0x223c2bc40178aba)))) (q (q (q (w 0x322c295872c852b 0xc7c092446d96d2 0x17b43b941258532 0x294439f8a3e863f) (w 0x2c4093447788ee 0x9fc11d836f0736 0x130484087011cee 0xad41e4846f0eea)) (q (w 0x8ee3388a088163 0x11be61c873f0ecd 0x1cfc52086671871 0x12dc2378a36896f) (w 0x2ddc60c8a4e88df 0x2a0c1e68012896f 0x220a25fc7770696 0x14ae25f84f18796))) (q (q (w 0x11dc25b877b08de 0x3a4c441452f8e86 0x1dec23784bf0a5e 0x11be3a18477096e) (w 0x1d5c7478423125d 0x91e01d8247016e 0x3c7477784238f02 0x179a237c46f0076)) (q (w 0x1e04539447781ca 0x2f3c2c444238846 0x12ec381908f0112 0x2f7c0e082ee896f) (w 0x30c481e41c1896e 0x18ec04142ef80d6 0x3c0484444b78c72 0x27f451689a113d2))))) (q (q (q (q (w 0x1fd229dca570a5f 0xe421e858996be 0x108e6b284230076 0x2c2c5798f470f15) (w 0x1e04211466f8076 0x27043448a148847 0x281c33d8a2c8d97 0x108e2d884228e03)) (q (w 0x16423b3c567008d 0xacc305860f05c2 0xec01c842309ea 0xace19b8b2116be) (w 0x70601d84710381 0x1e6c71080830b1e 0x159c307855d008e 0x8c5908b5f0c16))) (q (q (w 0x27d2159c2b3066e 0x2efc70882e18b76 0x22fc45e881b1636 0x2b7c0ce86690ec2) (w 0xe40e780f70ace 0x197c3688e2d0076 0x8c25b808303ba 0x3d419a820e839f)) (q (w 0x157457e8103008e 0x20c0ee84b7039e 0x9e449480890046 0x38b40ee865f0e06) (w 0xacc01d846f0106 0x8c25b84231e22 0x19840f188a081eb 0x12dc7678d230c8a)))) (q (q (q (w 0x22438141cf803a 0xe41838ba50116 0xc1e01184b70076 0x36c805841f0b25) (w 0x4004381808b10aa 0x13cc25b803b0072 0x374a20fc0230382 0x2c6c5df890d1512)) (q (w 0x15a445f88bd1036 0x19142198f210cd2 0x3c4423786d1083e 0xe415984b70846) (w 0x3d40e7801d060e 0x33ca20fc03b0046 0xc5c2dd8b951dae 0x9647af8593021a))) (q (q (w 0x7fc10183a30cd2 0xec01c842308de 0xe1c14387a283ff 0x11bc0d582039512) (w 0x358212cccf31bee 0x19a454482870146 0x33cc12c82110512 0x400411981ff008e)) (q (w 0x24b42198f2103c2 0x107c32f846f0072 0x73c00e8307096e 0x8c07a81c10076) (w 0xacc2118f110d92 0x19a45ca82e08147 0x108c78882b30146 0xc1c49684331e42)))))) (q (q (q (q (q (w 0x8c20f81cf08de 0xec01c80f5003a 0x275c36a830e8147 0x269452a89ed1eea) (w 0x37dc21180a3149e 0x12dc32f81c90566 0x107c49684331e42 0x8c07a801d060e)) (q (w 0x28e237803b0072 0x178c08182071671 0x28c27a80230aba 0x33cc71389d88147) (w 0x19ec19085fc81eb 0x38944c941c18192 0x2e520e7c9a715a2 0x28944f98221075e))) (q (q (w 0x32409d89fc83ff 0x73c4d0413b8382 0x3fec07a81ff0276 0xacc01d803908de) (w 0x269209dc4231e22 0x17ea0e0c9a1039e 0x37dc07a80c90642 0x28c484489ec81eb)) (q (w 0x73e7f88a011eba 0x7040e780f503fd 0x159c0ce40f59e22 0x28c09d840301ea) (w 0xec01c842308de 0x93c0e240398566 0x2cea051ccc7101e 0x16b483340f597ae)))) (q (q (q (w 0xe459087e7214a 0x28e19a80a28277 0x70638d8aa9096d 0x4ee01c85630275) (w 0x71612983870e09 0x144c772841b0dfd 0x73e2738e810a1e 0x3d20d5c1ab198d)) (q (w 0x10e42448b5316d2 0x81e0bc8a8483ff 0x21e41a885990d19 0x8ce1a382c88423) (w 0x94e3ab85cb185d 0x9661d58b0f04e5 0x1a8a053c0a71bb9 0xa1e6a689151b96))) (q (q (w 0xd4452a87810019 0x25044818d69017a 0xace01d8a5712fa 0xb862e98b9f11c9) (w 0x1f2a183c55b0f6d 0xaf2187c0130de2 0x1e5c6dc42bb8576 0x390a15ec54309a6)) (q (w 0x40dc30e84b1091e 0x178c2768fb70b22 0xa0449d8a00862f 0xd1e3c7830e8503) (w 0x107e50f8bc31471 0x295a244cee71435 0x38f44da441f883e 0x2782258c9bf1362))))) (q (q (q (q (w 0x20a25bc5d3076a 0x220a279c919126e 0x1dfc3bb87750dee 0xf341e5888c89eb) (w 0x22322e5c77f09ea 0x26522fecbc107a2 0x3e8429288df01ca 0x2cc07c461d9e9e)) (q (w 0x273432c89f68167 0x39cc86e8a1e81f3 0x295c4e989a113d2 0x240c4a0897d14aa) (w 0x4260848a5c8c8b 0x1a363af8b491e79 0x297485581090ec1 0x3245d546f79cae))) (q (q (w 0x6407b46ff862a 0x6600c812681ef 0x20a00dc01b024d 0xae404140b5816a) (w 0x2b60568082824f 0x20a15cc4eb0105 0x2bc04140b98172 0x48e0918082815f)) (q (w 0x20a078c0f10105 0x464041411d823a 0x20e06980828233 0xae2069c2b7024d) (w 0x29b4069412789d2 0x13a63778bb08573 0x154a275c2b516ad 0x13bc21f455396d2)))) (q (q (q (w 0x1c0e5b48c8c887f 0x6723c5c4ed0f35 0x18b4371419d8076 0x178619085e08dc7) (w 0x35e23c7c2a11a59 0x5cc64247978532 0x31e3ad80c68f37 0x1dc228dc51b0c39)) (q (w 0xec058461d8532 0x80e16082028163 0x55a053c30d014d 0xb9c2e241579276) (w 0x1dc6093871e8b8b 0x22b4281874d1445 0x17ac59247a39092 0x3e62259c4cf0966))) (q (q (w 0x75a3dbc6390c76 0x220c3bb47c78fe2 0x1df42fe8bc10fd3 0x1fc601d8f1c8bfb) (w 0x215636f83b70ec1 0x22e242dc3b91851 0x2c6c2d282bd0916 0x3a8a15ecdb9113a)) (q (w 0x10e422f83f70c1a 0x2c840248b47177a 0xae418443f78abe 0x1cf4794445f83c6) (w 0x429c3fb89f28917 0x271479489ff1326 0x245c50085fd1ca6 0x22361ea88738076))))))) (q (q (q (q (q (q (w 0x1f9c4f987f71325 0x223427a8a031936 0x16147298149138a 0x22367958a910f02) (w 0x27d46b28b2d1b09 0x27cc1b889c50642 0x16147298993062e 0x3ca44ff878114e6)) (q (w 0x22342fe8a031936 0xc5e3638c230e22 0x326c2d887131e55 0x1df44394317862e) (w 0x245a18bc3171406 0x1c4650082810076 0xc5c389c7f10e85 0x1df403b43178e22))) (q (q (w 0x27c434289fc80ef 0x29d2342c07713fe 0x379a03bc9fd00ee 0x264a195c2530656) (w 0x249c3348df7212e 0x280c4e288e712c2 0x1d0e2ce89f70076 0x10e427685e30a69)) (q (w 0x20446b985e08fe3 0x176c1a44873938a 0x8fc1c689050693 0x27f443988b3117e) (w 0x1d0c4c983210dd6 0xc5c4738961124e 0x1fc44fa85a5138a 0x16744fb803b1406)))) (q (q (q (w 0x36242b3828d1402 0x21cc0d585e0871b 0x6ae4e28d891022 0x176e01d86c31405) (w 0x24141a688490ec9 0x6ac459823f0bb6 0x27dc01d8a030b76 0x2584493859d0b4a)) (q (w 0x150426984f911ce 0x2714190804713e2 0xbdc50141ab9326 0xdc45a8807713ee) (w 0x276c6fb80e500ca 0x1e0439489ad066a 0xc5c19081ab1402 0x27c42a084d3138a))) (q (q (w 0x26b2032c993071a 0x34c078863b0c12 0x118411f41ab9b12 0x6ac4ed8669061a) (w 0x16744fb810301ba 0x370c21f8a031402 0x1944fa855d163e 0x239c4b08927071a)) (q (w 0x41a032c9c51b12 0x304083c5051226 0x47c53e40c181be 0xbde158871e8357) (w 0x4ec5468637118e 0x2804710859d13ee 0x2d7c3058781008e 0x16644d68b21066e))))) (q (q (q (q (w 0x47a1c6cd8900ca 0x367c53e86d10dd2 0x249c42d88550ad2 0x276c6c488e712c2) (w 0x3d4c2a281b7836e 0x27dc3f889f51dfe 0x24943348a030b3a 0x264c5908a0113b6)) (q (w 0x159c1468b5b15f6 0xc5c03289fd071a 0x36244738961124e 0xae418d406589f2) (w 0x350c24b84b28637 0x158c27287af0a9a 0x19458889f2871b 0x125e49f808288c3))) (q (q (w 0x12ce2b18b211951 0x2c0a2ddc06513e6 0x8fc6ae881b1ea6 0x27141a8830d017a) (w 0x280450186690b76 0x276c23087810efe 0x16644738961124e 0x32a2230c06513e6)) (q (w 0x27cc2b184610dd6 0x5d407b406580ca 0x16ee1808af308c3 0x2f6438f86390105) (w 0x7a42dd45db855a 0xfa22ddc333055a 0x2f723a1c3b302fe 0x33244fa47658b9e)))) (q (q (q (w 0x276c49c81570fde 0x158c57d86eb1406 0x32a48538a010e22 0x1944738961124e) (w 0x55e4c984b3138a 0x108c36a827513ed 0x2712259c9fd13f6 0x12cc2c287f703ea)) (q (w 0x1e042b386851406 0x3d4c2a28317051a 0x55c4f98dc313ea 0x6da0fac99305ce) (w 0x25844938a030cd2 0x280418a89fd11ce 0xb9c77f81f50e22 0x264c4fa85451ea6))) (q (q (w 0x18a0dbc15713e6 0x18e4fe81b70efe 0x1bfc4e283f720d9 0x27cc0328d891a1a) (w 0x18c4c989fd02ae 0x28a031c1f51402 0xc6c15b82ad008e 0x3c86041b78c12)) (q (w 0x1bac5ad887283eb 0x43044c989f30ace 0x1d1c459806313b6 0x280403287111a1a) (w 0x29d4031c15703ea 0xe1c6e7406593fa 0x17641dc876282af 0xb9e58988e483eb)))))) (q (q (q (q (q (w 0x12ce2aa84410a69 0x18267d6816f0035 0x1826304816f0031 0x2da2040c5dd0101) (w 0x14e4342c71914e2 0xdfe151837e8dff 0x1c462f585ef0025 0x3c417f86390cc9)) (q (w 0x168c63247ef96aa 0x17fe2ff860090e7 0x2cd224ec49d1c05 0x17ac71d46018bde) (w 0x223e68c8514911b 0x40940098ee915bd 0x49c4bf822d15ea 0x18dc15a8baf11ba))) (q (q (w 0x18c07f8d4e912b 0x2c29448a19f5e 0x12fc26488829173 0x3a4c3f444bf8efe) (w 0x28a23f4c77f0993 0x159c50387e90cd6 0x32450c48c78aba 0x38bc3a648df9336)) (q (w 0x31e23a6c94b0822 0x132452148e78ace 0x312a473c77f11ce 0x1c5c437881f084a) (w 0x239c2b38c008e2f 0x40421e49058fd2 0x220c3028283039a 0x1dfc54987770b9e)))) (q (q (q (w 0x15742b187330ace 0x3bd448284f50eb6 0xb2080c5670fd2 0x159c2c4402d8b3a) (w 0x1eec3d141cd8efe 0x18b4358859d0192 0x19ec5068a05132a 0x1d14237829b06fa)) (q (w 0x1d32141ccef07e2 0x282c50d84890a22 0x1d140e687e90506 0xec03188e70202) (w 0x158c39985670a7e 0x13d4237875b0aba 0x22cc7e64101918e 0x26742448d7d109a))) (q (q (w 0x290c4e78a411436 0x39da141c7450076 0x8ea21ec2b51ed6 0x2bb44768d7d0b3a) (w 0x305c01d82831bae 0x146c42b8b230fc2 0x277211dc75b0e66 0x35541b88411057e)) (q (w 0x33dc77a88ed0eae 0x1f8460b803b0476 0x173c28d88571646 0x8ee3ad87330eee) (w 0x6405cc0b91065 0xdbc1b3813f0036 0x9fc21e823b055e 0x420444185f10c0a))))) (q (q (q (q (w 0x40425f87750eee 0x1dfc01d84f5118e 0x15742b185670a7e 0x1d1433884888203) (w 0x4d47188da08477 0xa94151884d0f42 0x1846c988b3116e 0x167431683150e8e)) (q (w 0x282c4ca89dd0d62 0x23ac4b2892b1412 0x1ccc29f803b141a 0x11bc1d5875b0ac6) (w 0x157408085cb0792 0x309a09ac567097e 0x27944598057089e 0x19c45ed8061133a))) (q (q (w 0xa0c3388a408507 0xf2429f81350476 0xec2b1875b0e66 0x12fc2ae81010b96) (w 0x8ee63f8a1a826b 0x158c11d81351265 0x32442b384bf0aba 0x28b209ac4bf0ace)) (q (w 0x19c451442839882 0xafe2ae8567140e 0x19ec4ca810513b9 0x3bd40ec8cf70476) (w 0xeac2b18567057e 0x220c3b984b50792 0xf341e580130efe 0x324425f81350202)))) (q (q (q (w 0x4262082c567097e 0x27a414186250542 0x300209ace4d1486 0x159c01d813504d6) (w 0x18c3ad85630e66 0x1f4a09ac55d020a 0x1dfc09a8df30ace 0x85410c8408826b)) (q (w 0x140c282856d0ae2 0x202c5948f39069e 0x21d4406881315f2 0x272c82680c906e6) (w 0x297c49888f312da 0x10445958c088433 0x1c5a11dc0c90c4a 0x27a452580e50c4e))) (q (q (w 0x2faa135ca2d1342 0x206467a8b5906e6 0x1ccc0728abb0e2e 0x43446fb83ab0eb6) (w 0x1d6c3998df704d6 0xafe2b390be8507 0x11bc185828300c5 0x9ac15f90cd0a7e)) (q (w 0x1ccc2b3853f0616 0x4043ad855d0ac6 0x37dc09a90b708de 0x9ae3bf8729020a) (w 0x28aa141c2bf1341 0x281c5138a170432 0x11bc0318c751bfa 0x30dc54a42199bee)))))))) (q (q (q (q (q (q (w 0x277c4ee89c30822 0x188c141821913c2 0x159c29f803b04d6 0x1d6c2ae85630e66) (w 0x42dc03181010756 0x4160828df7026a 0xf44441834b0025 0x4043bf8105079e)) (q (w 0x40657d81cd026a 0x3b445f48b910025 0x1dd42788772820b 0x73626d8dfc826b) (w 0x126210cc2851ec1 0x5241b5426b8116 0xa1631b8f648507 0x34cc54442bf887e))) (q (q (w 0xd2e14c8731076a 0x1574204cb210fe9 0x425420e8514887b 0x1e64381444f9cc2) (w 0x14cc54e448982b6 0x1ac7308e030e5a 0x14e424485eb0bde 0x1ebc272855d1c3e)) (q (w 0x276224cc43d1aba 0x275a25fca5d0cb2 0x204458d8e111986 0x12fc42588bf117a) (w 0x12c1b580631bee 0x30dc788820b08a2 0x1fd43758dbb03c2 0x184472b85cf1d7a)))) (q (q (q (w 0x3e640818ae50006 0x1b406b8b6d0f32 0x12641f9841d00d6 0x1ebc6ae80bd1a32) (w 0x1394023855d0202 0xe21e8b450f02 0x3a8c1bd8d6b0a29 0x181c2df85c315ca)) (q (w 0x157421e8b450006 0x16745fd400389ca 0x78605b806281af 0xb1221ec6791341) (w 0x10bc05642c5855a 0x16b485281d51dee 0xabc05b87e709ce 0x19a4605884a885f))) (q (q (w 0x12663ad88e50ba6 0x12fe05b84e70e3d 0x13c62e885d50f71 0x1606780050439) (w 0x1f9c10ecd190bed 0x8fc1d58fd3056a 0x25f448189410e8a 0x295c4d083210582)) (q (w 0x2e8227ac0b70076 0x268419087e7017a 0x3a742bf4511816e 0x34644dd89e91dca) (w 0x16b43f385110566 0x13d44088563214a 0xace1c382c1016e 0x29f464f846b0f11))))) (q (q (q (q (w 0x23946e2826f0dca 0x139469d8a2d0ba6 0x25f4481894109a2 0x1bac4dd44f594ae) (w 0x146e32785118366 0x189c268874109e9 0xb4227ac80b161e 0x13d428a80bd0c9a)) (q (w 0x33040fa851b080e 0x22b443b8811161e 0x295c4a58b191166 0x26842b183210202) (w 0x13d6525862708de 0x28e4159813b1f5d 0x295c8538a5509ea 0x2b1a159c2c10202))) (q (q (w 0x13d60fa87b51aa6 0x2afa28dc71d0a1d 0x12e4009456d8242 0x15b47a185910b2a) (w 0x2f41b882c48adb 0x14e42f79094858b 0x13be2ae84ef1c3e 0x2fba019c7810065)) (q (w 0x16546cd80131e8e 0x349c1a1812309d6 0x291a1a1c4e7175e 0x1f441a14571a156) (w 0x176c7994343856a 0x170e8288a488b13 0x14022e5c1f51545 0x28da280c4110a9e)))) (q (q (q (w 0x33ca2e8ca390daa 0x7cc5af885908ee 0x28ac2e9800f1fee 0x1b54237872916fa) (w 0x1d6c56884230ba2 0x1a2430944778f02 0xe1c237890c8bab 0x176e36a8477149e)) (q (w 0xfac6b8817f1545 0xfae38386bd0d7e 0x17c685290670fcd 0x18161dc817f1d99) (w 0x6c4004821f0489 0xed41d78859130e 0x1ec53e8e311002 0x18142d18aa300be))) (q (q (w 0xfac2f885d10b42 0x22dc40887a11982 0x33cc1c385db1166 0x23fc49e86dd0dbe) (w 0x2b4423b8a4f12f2 0x158c396830b0eb6 0x20a0d8c5990daa 0x1f9c10fc6390c76)) (q (w 0x16841578a37097e 0x35c43a18aa3183a 0x3072122ce3107ca 0x168462c8a37085e) (w 0x172c2d443eb8d7a 0x2432217c97911fe 0x1afc62c45cb8716 0x172c21785db8712)))))) (q (q (q (q (q (w 0x2c3c7c885cf07d6 0x914417882d1636 0x279c7ef89b90522 0x11bc0d88333066e) (w 0x11dc52786dd0dbe 0xc2c27c875b15a2 0x1b8436a85630e5a 0x1cb419b8c5e8363)) (q (w 0x3b32122c6d50ac6 0xd4454f83eb81f6 0x1e8433e8859076a 0x914679900d116e) (w 0x158c396830b0362 0x25e447f893d08de 0x1d6c5688477149e 0x213455741b18daa))) (q (q (w 0x279c45987150dd6 0xc841a888791fce 0x23fc49e846f070e 0x293c4dc80c912f2) (w 0x1d6c56886d508ee 0x33cc33e81b10442 0xc944dc42458eb6 0x18c788813b0cb2)) (q (w 0x9142ce8a37016e 0x11dc5278cf30192 0x88436a875b15a2 0x1d0c53e42458362) (w 0xca41488831023e 0x28341fb8a2a823f 0x1744714802d0ba6 0x2a8c05b86bd0b4a)))) (q (q (q (w 0x17346b88e3100c6 0x213419482910e86 0x3f7c08f881b0396 0x1d6c56881b10442) (w 0x23fc4bc8477149e 0x11bc36f86dd127a 0x1b8436a824513ce 0x28dc65c81e0805b)) (q (w 0x2a8a0e5c5d901c2 0x3347c881cb0bb6 0x20b458d8b0f00fe 0x47c40d802d105e) (w 0x1b7c23789e71fbe 0x25e447f893d0dba 0x6c41108477149e 0x1b543ad8ad10652))) (q (q (w 0x216c58280e2805b 0x2d6c2b385d4823f 0x1742016c245005a 0x157409d858b0b3a) (w 0xb44dc8b210ace 0x11bc0d88221048a 0xb636a8477149e 0xe1c16082b30671)) (q (w 0x10a20d8c02d0e5a 0x75c272834b15fe 0x28b4062881100ce 0x24e41a8823f014e) (w 0x7cc19a89e91fa6 0x1b84328872d0362 0x1d6c4be89031282 0xc841c38a4b0dce))))) (q (q (q (q (w 0x3162b1802d1342 0x42920d8cb3d13d1 0x12fa0e5c7e71f86 0xb540e58245843e) (w 0x1cb40628cf30fce 0x72e3ad86e10ac6 0x15c179809d0a51 0x174c47288bf1036)) (q (w 0x3940e585d109b6 0x1cb418589a10da2 0x2d6c7e989e90dc2 0x1d6c0628cf30ac6) (w 0xfdc001409d805a 0x314679809d145a 0x27601686e10eb6 0x24b42198ba50fe9))) (q (q (w 0x31637086d10c72 0x110c0468bd50fe9 0x2d6c1998567008e 0x19ba0e5c6e1018a) (w 0x1f451c80b70c1e 0x78c79980ab017a 0x72c32e86630e32 0xb437086d10b76)) (q (w 0x2cf419982ad0442 0x3c440628b5b0a7e 0x42b203ec09d0e8a 0x1b845ad807d0c3e) (w 0x1b841fb87f480fb 0x189c29740ab9682 0x316c71e40c59496 0x31405b85d11286)))) (q (q (w 0x8842a287451e22 0x2ac51680e5013a 0xb44d0807d13d2 0x178429f851080fb) (w 0x22cc42688110a06 0x174426a859d1b9e 0x2c9c1c389fd016e 0x25f448189410c8a)) (w 0x1f467980c90e8a 0x88401689a10eb6 0x7d813a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,153937533927429),(1,136903627808968),(2,28685292819345556790390597344448272577852988391445),(5,30830375736082308503060484),(6,9445872513348911431893),(7,16980582601),(8,14093884491596361850967),(9,13825851550),(10,1139539913106489500),(11,1121514518876848308),(12,981874339568910491),(13,981891931754954907),(15,6491123774564556857594492190171161),(16,136903023509662),(17,136904634491092),(21,14362566807),(22,1121524958599454831),(23,51510161012201296523880265518810185732),(24,15385134050510079713299),(25,139104932946107),(26,145140367032329),(28,1121524964774281385),(29,2089179),(30,142353320381621498375545834696505773364901927924983702886337871878),(31,1042382389300726555424177168405),(32,15385066499264851099698),(33,140204713017525),(35,1638537),(36,1376393),(37,1450155),(41,11364230224052650172469),(42,3383639),(43,3449175),(45,15089778950057228369924),(46,15906611389),(47,2292105426830165765949484571869188),(48,309519165923766793322745184324),(49,16711630906),(50,1523770),(51,11363464596172608692259),(55,13691617436),(59,140204712607802),(60,127008760520743),(61,14942214005766452543494),(62,1121524958599553135),(63,1711436586065502237),(64,945889557857630063078484361247),(65,959373385405841557),(66,8781690629910171009161),(67,14630723674),(71,1144045709810909342),(72,7646782895129759473395760938139652),(73,12080996517),(76,1513254010252525640),(77,762647840287318545536752484372),(79,1630372891680661578),(80,1121499123834806441),(81,75264155491030419136331912),(83,2576175523413963073496557998358532),(84,225331383500390860229234073619),(86,106663500800149),(87,106664641708181),(88,77380661434353223074275511),(89,124259176726679),(90,116011497177239),(91,136903896236219),(92,8634112161074939969691),(93,63475763668198435427893396),(96,1785067472380881892589711554404360),(98,70730056608784742207185008),(99,14094447508078491328606),(102,14020088513050473832525),(103,10182981046451145187346),(104,959373384130732181),(105,13020618931),(107,309521886228217351523275522121),(108,14228349077),(109,9187519004479986409641),(113,103367843446410118131081241),(118,38387564200845929960104009),(119,968380583385489559),(120,968380584794800279),(122,9187519004480523354313),(123,117658684211351),(124,539798078820428755981170049044),(127,92367500042293),(128,2089209),(129,120411020517526),(130,1153061709319880887),(131,1785062519713513823463338049437704),(132,1144052856032034879),(133,1720444884831944759),(135,15121510078609214046209153087049875460),(139,18611017479185178991377928238252908562),(140,873801142919995547),(142,873801142920011931),(143,38387896174683062895108121),(145,986394983572717723),(146,2576175532480906720607926076096516),(147,14295916706),(148,23575750731573682906464262),(152,1441185969377509405),(154,140754603065531),(157,136904902926505),(158,136902688022697),(163,1153043564894748830),(169,1297054836503805975),(170,970660447901533800572012208134),(171,1711436583985127477),(173,107214464581781),(175,11437373172956055117849),(177,93694961005834405761302547),(178,130869688240410236721250326),(192,140754602877103),(193,1297054836638056472),(195,10805821596),(199,76775976996971740111642750),(203,563009331009085466),(204,14362673238),(206,9187464955787235106942),(208,855787295844130979),(210,1884184),(213,38365811942587681893849458644962996393476607754244),(214,69822948220969),(216,1153058405952127030),(219,9187537021628549882025),(220,8818471509922816508040),(224,8523418196279832281269),(225,70729171052474814881349786),(226,628943059906787889535978815541),(227,591803649728849601438074339491),(230,2474696635399476135211050985734169),(231,8634062633576015929516),(234,122060489269402),(235,10847144907794660253730),(236,139104932552885),(239,64684541936387270565503131),(240,136903896236090),(242,1148518522038804630),(246,819750800968704162),(247,1148544913472184495),(248,4686036005155095937084),(250,1720444884831920159),(251,1387139475112828948),(252,11363577186163293044765),(254,15089787958356128956422),(255,75264155635163201545887912),(256,1117019715409453145),(257,55010737027982586561314852),(258,9445872498505302843564),(259,1040455773703487679),(264,4237480544685594506041141294605134325688090628),(268,131405465510039),(270,9298014799895232659605),(271,1040456322788008085),(272,1053958869560975444),(276,1058459173606678686),(279,9445872497405791412384),(281,309521885453314471244692078628),(284,1342130966160039973),(285,2474709013893100927407871922446361),(286,96725429042773705840017453),(287,8518926508084899576100688876322820),(289,71636972352453842398707867),(290,616563963110835395556502028437),(291,1153060609539662011),(292,1053937981793280162),(293,855786745484386458),(296,9371999958766017953958),(297,1153060608600088764),(300,15237992494614740525150),(303,37783433354933995483627568),(304,1396148323836420118),(307,117661972242521),(308,115763133189788545134796850),(309,9445732883617245814943),(310,11437481256048577101871),(311,1720444884831944751),(312,128452426897000134244384806),(313,14094294326858765549630),(314,38387896273764454123626518),(320,139654889685115),(321,7010605014608973611157),(322,71032915271017248933298363),(323,76171108344370895294890181),(326,16980582616),(329,119861129420883),(330,115154685747236362636640282),(341,855785096552456355),(344,13020602547),(348,1040442027123564713),(349,13020651699),(350,38388007003766293057347640),(351,8671010164919097770171),(354,1121496924676399125),(355,4464535452037144838166),(358,51177002013388223837156702477665484804),(361,116561654882328),(363,93701122929993593387991102),(368,38387195211919061015928894),(370,8228103644170304176287),(371,1697926884614660158),(372,909835989534924979),(373,314473646274547786197221392422),(375,1139539363350618269),(378,232759024658426817720713641992),(379,124258908389557),(380,127008761438415),(387,118211393167510),(391,8671010170415716090014),(392,11437526295343385714710),(395,12483256378),(396,2576098778990725929651257982918681),(397,9187537021626872160425),(398,8781713157805590405283),(399,140754603065559),(405,1153060608600088757),(407,1139540462862295221),(417,8670960626972329730231),(418,1040449725718405270),(419,8671010170415716049054),(420,14093884496544566796367),(421,4381532852078945090862897607139381),(422,124826276897692723404488783),(424,314474550939730096870578503684),(425,52177918776150750486774610028721848348),(426,136353804877913),(427,1071983720075354287),(442,4382532011717853905141649793682105619584172036),(444,121510330073178),(445,98966516719765),(447,15385134055457680711715),(448,117112149319766),(450,1040449175089889443),(454,77380439924795104355221685),(455,93091900048575592447320089),(456,302086991515223153515914739732),(465,138551150198964),(466,14228742341),(467,14130777971495765762101),(478,1720444884227678255),(480,945879886451073128450752921647),(481,945879886451073128450752921631),(490,139650796044470),(491,1121514519010992287),(494,3137917),(496,4686036005156035461182),(501,792319406362154828955002265621),(502,65305221530102373031828195004328755204),(503,1459212463790161989),(504,119860190126170),(507,1121523315238314165),(508,8191327263358300266656),(511,127008761307339),(512,139651869827254),(513,136902688039081),(514,8539523391940764817452158882848793),(516,136903694811317),(517,7971157823259966379557825250639876),(519,11476992165),(522,11953868503918762827842),(526,112163609419970),(527,76774833289831970662907966),(528,972894631594533012),(529,139104932937947),(534,12027736546106405347394),(536,1040455772562571422),(539,69823804839829100253487270),(541,9187518984687434784937),(542,991256),(543,127008090284227),(546,1153061706232447158),(547,11363577188362450542617),(548,623959259710356020936250417205),(549,12581251463255037460505),(551,534854480019730113005347913879),(552,12819243180),(553,3514649),(554,8523413686083738976393),(555,71334740848004541286244489),(556,1116962534630219883),(557,1042422289165976587561847152690),(558,1711436585125765173),(559,8523301090044801261718),(560,117660563300503),(566,9187518998432940753065),(567,16712024187),(576,11438125340072912748566),(578,139102651064468),(580,7969961822626142978197),(581,102263105216633),(587,8670929096825860694165),(588,115459131122196482899009623),(590,124809402450117),(597,1324112719359836199),(599,12618072894360322195535),(600,940910600227260002187208392744),(601,8523395679382884991183),(603,7896026188505233973311),(606,16711934173),(609,16711934161),(611,1720444884026351671),(612,140754603008190),(615,114912791199944),(619,69289741691827889437086523318596182098),(623,8458727958949164044565169859248132),(624,14647124667723489001476),(625,519972560624358359966120099823143394344966),(628,1148547663124029642),(629,1058448729051619482),(631,1121514518004392118),(632,119687161433097691044380678),(633,8670987645269411512482),(634,7890803160398410085699156103528454),(635,981902380739748003),(640,12544200348022960889881),(653,990910679573102771),(656,1711437685778513973),(661,1153061707843100859),(664,14967005335),(665,69823804983961882663174342),(669,76774685706857888080592994),(675,136353804779609),(678,972894631594729629),(680,116556353634393),(681,9187478466035623321762),(692,14094150241908870299758),(694,66499000698568177784078490),(696,1144052859253260399),(701,12765709898993914953754),(703,8670956121723435024564),(704,8671010170415783207082),(705,16711934136),(706,140754468823228),(708,75264155626154901571543208),(724,230284051237417362433687814148),(725,963886874127425559),(733,9187518997881305866403),(734,8523301092793513304232),(737,9371999958209550753903),(738,53340324183239657721569638016092659762),(739,1148531167496429742),(742,11806479219253901189161),(744,1053962168095858778),(751,235235811468354868127023104006),(752,11363757346091306352665),(755,4686022485557503238166),(763,76169337240741745947525269),(765,37783433354930696478933012),(766,140204713009335),(767,140202699579566),(768,972895731106373791),(770,96718751605145799506518041),(772,119857237680279),(777,1053952272491208776),(782,37781219511454120953511958),(784,628928550693938084902699720742),(791,119861130461267),(792,981884782848458815),(800,109417084888047580638724170),(802,9372081013110997418096),(809,9371999958766018216134),(810,841875396419801814003538870292),(811,981902378725490711),(820,139650460467263),(822,127008761045163),(825,11585118262331840045082),(826,76775607935975732257636522),(827,1153061708111863998),(831,1135009372893061174),(832,16644374640),(834,1040449725584162985),(835,130857656180934),(838,14094348402491497857118),(839,309521886043763423784488026186),(846,72241988714110318246510746),(857,563010433741979690),(865,208915733127213),(868,16913375466),(869,1144024267790205041),(881,109412288167125515982561359),(884,8539483772414766191041708695150614),(885,136903694672041),(890,140203773485214),(891,115461787854213495716282471),(894,13423247412),(895,8523368657784113799318),(896,14362935382),(898,4686036004055584063548),(902,28413003779759010004525081),(904,14967038126),(905,15704998011),(914,71939757254718455763452074),(919,1711498159052529724),(921,117661972283475),(935,1711436585126035509),(938,1153060608532717725),(942,13355992210650044391498),(946,1040449725718405215),(947,16711884937),(950,188421),(951,75264413961639477523325096),(952,124259109585058),(962,14351864145614343290884),(963,846844683308116623263590178841),(964,14499438098204019703812),(965,1040451924607434921),(966,14647012050793696116740),(967,93696436884974090198638617),(968,3547445),(969,14942159955973048942596),(970,14794631044877875544068),(971,215427258796989490610053750803),(972,98966986522773),(973,1148546563276267675),(974,7748648061243099940566988172492855),(975,1058472920119468213),(976,3547457),(979,3252489),(980,14315015698961427202052),(981,14499483139698522718212),(982,14610163604140780027908),(984,14942204997467551956996),(985,1909593318791725106),(986,14351918195407746891782),(987,127008827957397),(988,14610172612439680614406),(989,1860053722890649650),(990,1896082519909613618),(991,1720444882751512631),(992,1927607717301207090),(993,3252501),(995,14905428604010761609250),(996,127007687352483),(997,8781690634857973399710),(998,136903493492920),(999,3121493),(1001,15436677288),(1002,3121461),(1003,12080971833),(1004,3547417),(1005,13423149168),(1006,1071983720075288739),(1007,1058470719216558134),(1011,136903896244372),(1014,15436791894),(1015,71939609631215274062962839),(1016,1040451924943102153),(1017,109962437992520),(1018,1638568),(1019,76473745627619976351752217),(1020,12080586804),(1021,3219755),(1023,819724409803595830),(1025,3514715),(1026,959382727630176315),(1027,1040432131384615062),(1029,3383643),(1031,8523224525002375504008),(1032,3449141),(1034,36573252940546272940818452),(1035,1071985917353828522),(1037,3449143),(1039,3547447),(1040,999920078253891738),(1041,3416379),(1042,126941712344346214680379418),(1043,3416411),(1044,470968576149796767899684002923542193684484),(1045,1148520721666203814),(1050,1878068121400131634),(1051,3219781),(1053,3187015),(1055,3252551),(1056,1396163717200535577),(1057,3219787),(1061,14094366414690984083550),(1062,3449173),(1063,14362288214),(1064,1032559565301339548596683456516),(1066,1720444884832100399),(1068,9187532492732100952104),(1069,1720444884831887391),(1071,1693419986183716889),(1072,77077839584549566758142111),(1074,8117540287059636199510),(1075,140204712829116),(1076,14630469705),(1077,136352864600167),(1078,115461787683056913834795062),(1079,302086991515232160715303698454),(1080,1751954682080706564),(1081,14020088513048997175325),(1082,11363577188362316300313),(1083,3449189),(1084,1711436586065559605),(1085,14631370842),(1086,37783101322572609528234026),(1087,3416427),(1088,3481963),(1089,17114587310),(1090,124259244089522),(1092,3481969),(1093,8523413694331284504774),(1094,118211795869897),(1095,7969952822025031942299),(1096,9408879919619531792553),(1097,963880277192122437),(1098,8707921675711229157559),(1099,4685882870672667426838),(1100,3800452668132514504777),(1103,1387141674270367780),(1104,1121498573877608575),(1105,1040453574143320214),(1108,1062978719441445059),(1109,210015244632123),(1111,1387177408398270500),(1112,67405731983803190244450455),(1116,465523227511552004791115300514372415275012),(1117,75263602232841540619313300),(1121,115759148657043677223993418),(1124,11806186455591039664169),(1125,309521886043781438182997532722),(1126,9335124487216131694765),(1127,77077802691061419875950755),(1128,11437553315291949621286),(1129,126455112409128),(1130,4464494904794943995929),(1131,572019282264277054),(1132,1139529467276443796),(1134,1062978720179380399),(1135,981901273039544341),(1136,140204712829101),(1138,1720444882751512638),(1140,11437553313642615029798),(1144,38386042735234841208784862232422309938),(1146,63473212966833970282993973806837661702),(1148,9298230999068712730826),(1150,8707854107422429356228),(1152,819750801170038951),(1156,1139513522209980564),(1158,1711496509650845756),(1160,1153061708312830135),(1162,9298230999067840258243),(1166,972894631594852509),(1168,539796867939254269538783125557),(1170,12215189561),(1172,1144045712696787135),(1174,130857387475139),(1179,129206912049330),(1180,2576175530969749446080843514691588),(1181,139650460000379),(1183,129206710608035),(1185,12618144953603694714902),(1187,1720444882952609847),(1189,15704498285),(1191,14094150241908870299742),(1193,1400689309208207422),(1195,113262516822174),(1197,9150409311109021220904),(1199,33234391602692647654834190029645561910),(1201,38387859308217061452742711),(1203,972891332455989384),(1205,103367622112505030739681305),(1207,12215083159),(1209,8781708641010212880551),(1210,13356212893629056663659),(1211,1148547113099509926),(1213,38388006850642804201660441),(1215,1062978718233223331),(1217,9408879931715770310831),(1221,569483248557709473859642834972),(1276,77077802691065819533222057),(1289,11275214872),(1328,16644882552),(1329,2031846),(1330,6936795524714514554937),(1331,9298140867695691423831),(1332,1071985916682657955),(1333,9150566961835326505053),(1335,8523413693780588945577),(1339,1071986469458452675),(1340,4686036004052966744086),(1341,104576584825608357357985818),(1342,14462598659850004201478),(1343,1139515171880214682),(1344,1582191371073917402547305542893572),(1346,1040455772562514078),(1347,1040453574143393993),(1348,1711436586065690677),(1349,1711436586065731637),(1350,14698569890),(1351,131407411994782),(1352,139104127639708),(1355,3383607),(1356,3088695),(1357,210470662604424519479910858758),(1360,1062978719374139562),(1362,1720444884831821886),(1363,8781708649255677542556),(1365,1139541013624758459),(1366,114859537981652103437107245),(1368,573100806694872227202540322210199157915652),(1369,129208120131762),(1370,26297272802366881110859801),(1371,8781708649257825427661),(1372,2089303612203088261587729672962052),(1373,93694961032856553415655449),(1377,1148548761293119647),(1378,1040455773703422110),(1380,14130485214428430483478),(1381,16711868600),(1382,140754468577483),(1383,1121513418693976233),(1385,14020669548878781431934),(1386,1387175209643450404),(1387,117655865262169),(1388,1630371791967707210),(1389,13355992210650044391466),(1390,1071985917487964323),(1391,1040435979809480854),(1392,1342104578082299938),(1393,14130485216627453763609),(1394,1121518367436087446),(1395,1769969080590188548),(1396,1058449279075770522),(1397,11363757331797856657444),(1399,4612100382032457539620),(1400,37783433282889045493850137),(1402,1040445327000658083),(1403,12544195846072802246676),(1407,3252519),(1408,1121523314969731241),(1409,1396149973036736534),(1410,3137879),(1411,11437553330685045260313),(1412,140201558532283),(1414,693273021577830176428665282580),(1415,3383679),(1416,17181909205),(1418,10330573027183562006550),(1419,7933050314582723428508),(1421,3416445),(1422,76773726363573865208463530),(1424,136903694655657),(1425,3416405),(1427,2576175530365434110226118603751428),(1431,69124237313667704336075293944535506994),(1433,15436415089),(1435,36573400640615597048528916),(1437,1071983720075550921),(1439,139651869827258),(1441,9335106464569808617644),(1442,140754200223957),(1443,140754200223945),(1444,210015244501051),(1445,3121529),(1446,1391679361644118066),(1447,131405465313438),(1450,1071983718196240547),(1452,3416373),(1453,136903694672053),(1454,8117540287063797637315),(1455,140754199945385),(1456,67103500542403732950991004),(1457,69823804871354847736512678),(1458,15436415088),(1459,9187518980838405775496),(1460,14430134434),(1461,12544200349672563974212),(1462,138552223965364),(1463,631420149132809441467375648930),(1464,16711852216),(1465,16912449639),(1468,3219739),(1469,16913318012),(1471,855787295844245658),(1472,1148521271623344282),(1473,3449209),(1474,1144036913717887150),(1475,8117540287063797637321),(1476,8671010170416655884454),(1477,103366625961301253300871193),(1478,68312352435422232300568732),(1479,1062978718837366954),(1481,279793189442561488444102877220),(1483,1153058408301519029),(1484,1873531533873578016),(1485,1035952722691031239),(1486,302086991293758629194781614118),(1489,1076488969238724799),(1490,1071983720075288745),(1491,846779546430947482),(1492,5152271845870006302106468158898228),(1494,2576175534295291583223646478450692),(1495,124258908332215),(1497,4612235508163153403924),(1498,14130620340011451170884),(1499,38386752472045792421928985),(1500,38387896201687616417316902),(1501,136903627710648),(1502,9187518998432739565704),(1506,1715941285204705374),(1507,4686036005156035477596),(1509,1153060609539793077),(1510,1117010361305341977),(1512,210022760964155),(1513,1720444882751512635),(1514,8523224525002241286280),(1516,127007687368867),(1518,1040453574143418569),(1520,7527113854721228750996),(1521,5152271845869047071414632778973236),(1522,8486484176281428344927),(1523,7822248249102035091607),(1526,1071983720075174051),(1528,1720444884026744894),(1529,206720400826456),(1530,1153061708111864030),(1531,12618253038345417015366),(1532,981901279079587892),(1533,309521886228221855122902892617),(1534,842274297670394025),(1535,11363464597822077575204),(1537,140204713017564),(1538,128656686538949),(1539,128657827389637),(1541,115461086585174478713471070),(1542,17780270328602092265278209970992627716),(1543,1121517267924459668),(1544,8523413693780588830883),(1546,1720444884026581023),(1550,1053944575775555645),(1551,12617996332616766644249),(1552,69823804956933137469309123),(1553,16980353196),(1554,139103053717676),(1557,14093884496542821703711),(1558,9445872498505571590354),(1560,15906717853),(1561,1053967122341511371),(1562,8523251547150365376681),(1563,12215287865),(1566,15436775508),(1570,1058450378654703779),(1574,37783433413506081285963832),(1575,2170460488623621847028147241238548),(1576,115459278781717465495486488),(1578,11363865418738669363250),(1579,1071985919434350793),(1580,1711437685778645052),(1582,100066833342518),(1584,12618144953603694714950),(1585,93091900048575593386844185),(1587,71637488735172821102379162),(1588,9335110951675620638893),(1589,1004406083547447455),(1590,116561655242836),(1591,8043735249083731468372),(1592,14228070484),(1593,1040449725382860996),(1601,8523251548799699968169),(1603,1720444885033402430),(1604,1711437685778645045),(1610,1720444884228071486),(1611,963883583579685063),(1613,119859250716795),(1614,2031784),(1616,1724945734069534770),(1621,140754200207561),(1622,12080971828),(1623,1148547113099649225),(1624,1878068122004111410),(1625,990910129817362633),(1626,117659019386966),(1627,8191345279406211408032),(1628,11437553315291949621270),(1629,7010587004609316020374),(1630,38365611197765780921311502653806152128594427559940),(1631,1376359),(1632,11363464596172608577555),(1634,15436415078),(1635,9187518980837935972488),(1637,1884328),(1638,14630576218),(1639,14093884491596093153335),(1640,572017629775437850),(1641,14227767337),(1642,14228455508),(1644,1396163716932083743),(1647,75262569062031781549850772),(1650,136355146301539),(1651,15436513332),(1652,17047027838),(1657,1144042960293060660),(1660,15436677192),(1661,1153061707239186583),(1662,102265051635863),(1664,1860045475479511093),(1665,1148544913002586302),(1667,38388006868658304236109877),(1669,1711436586065240109),(1670,102262970884154),(1671,1032513932521261816584677580850),(1672,1153060608667197621),(1674,9335110967619613073595),(1675,8117526774614708166811),(1676,12080865429),(1677,11806425144722022850592),(1678,8781690634857772146863),(1679,1071983720075288751),(1680,990912328639266975),(1682,129206710657187),(1685,71939757254711858424995998),(1689,63308864832108697392121138055808999474),(1691,1878068120326152227),(1692,16912449657),(1695,3121463),(1697,1153042465383121052),(1699,990910129817329860),(1700,12544200351321898524740),(1701,8117526774614708355227),(1702,13624737989),(1703,98967321714740),(1704,860289795624386711),(1705,117572721930475793989894150),(1706,12544177830023884349465),(1707,102762052371028396944760900),(1710,120960709206164),(1711,100066832883765),(1712,11806479191216153337904),(1714,17181909193),(1716,120411020501140),(1718,8744752085973725454484),(1719,7890624882220976496232911356428294),(1722,139653412798577),(1725,8744603470484557111450),(1726,12544200349122673680409),(1728,17046683751),(1730,215427259018350419494434127897),(1731,8117553796212875288733),(1733,9445872493556225515707),(1734,1400686560898859058),(1735,38386752472029849033523238),(1736,139101912670389),(1737,37783433354953788840624178),(1741,990912328840634522),(1742,1715938534814793778),(1744,1724175665335251888982071854546948),(1745,623996741834678803559212351544),(1746,16980582584),(1749,36876702051712625482858546),(1751,12685025454),(1753,119860593516741),(1756,1693419986183954488),(1757,129208119845033),(1759,13356014735245452337194),(1760,309521886043610281603397730324),(1761,16980582615),(1762,1720444884026613847),(1764,1071983718196175017),(1766,12544348970109601751060),(1767,1711436583985127484),(1770,995399983804268701),(1773,69124237313667704336075293944468381746),(1776,1638521),(1780,15385134056557192298533),(1781,136901614280841),(1782,112162871140533),(1784,1139515171880214698),(1785,140754199961769),(1787,102266796671027),(1788,127008761233447),(1789,4685914397519326462002),(1791,4605276765550311644441555680910001317462802438),(1793,124808261599429),(1794,2031816),(1795,124808798503109),(1796,1720444884228071483),(1798,98959737905176),(1799,12214804537),(1800,208915598770235),(1801,572025879401316411),(1804,4686036005155968368732),(1805,314473646274709936676339695666),(1806,227057674862651),(1807,1121518367436062918),(1810,572025879535648827),(1812,4686036004055584309303),(1813,37783433377468488107073609),(1814,127007485927587),(1816,11806479219254102523949),(1817,208915598811195),(1818,229256563925051),(1819,15385134055457680744503),(1820,16644472884),(1822,14020097521898660520021),(1824,10805821589),(1826,1148544913472209071),(1827,963880284776161431),(1829,119860459299015),(1831,119858042642522),(1833,140754468823221),(1835,139654889947259),(1837,986405430141468826),(1838,14832804012),(1840,100066162565269),(1844,9335124487216131555484),(1846,1135028614817333413),(1847,38387859294705713016143897),(1850,1067477920552427668),(1851,633902376736029476273035395222),(1854,1387141674135920659),(1855,103915929772194),(1856,121510733455532),(1858,115461787854213491823665214),(1860,1139532216055341243),(1863,139101912670395),(1864,7859263338287885222045),(1866,9335002860335821774996),(1867,140204713017557),(1869,1711437685778686044),(1870,1121513418693992617),(1871,6936804533563976655011),(1872,140204712845502),(1873,1121518367436087494),(1874,136901614297225),(1876,1121526613773295805),(1877,8523224525002509721750),(1878,1148548761762881719),(1882,136347495374903),(1883,828758000290545800),(1884,828761849185075261),(1885,12684894366),(1887,1040435979809628329),(1888,1076489519061254295),(1889,100066498166935),(1890,131406606360739),(1892,8523418197381021769911),(1893,8781690634858913095846),(1894,11806479191216153337888),(1896,140204713033935),(1897,1157547714076623044),(1902,9408879927317589729454),(1904,1148547113099706558),(1905,102766738411480520912969796),(1908,842270998262964375),(1909,116559507759188),(1910,16913465468),(1913,1035937872974897223),(1920,117661972168787),(1921,1711470121371697260),(1925,17046683769),(1926,9372062984418702459000),(1927,1062978719843868847),(1928,16913350765),(1930,68311909709049317496742046),(1933,17047683198),(1935,17046683721),(1936,17047289982),(1940,12483239994),(1942,2576175522507268708776790024306692),(1943,70729023208277106410512445),(1944,1153058408301519017),(1947,113812272791734),(1948,11585104751532957933594),(1949,9372080998817211940988),(1951,16912810108),(1953,846779546229661850),(1957,918837140468826260),(1962,824258248953856148),(1966,1135024768069632083),(1971,8707921672961711890605),(1972,8707723493685574607012),(1975,1053944575909773375),(1978,9297996782744386895935),(1979,122608030015637),(1980,8117553796212875280533),(1981,119988322814695694584037380),(1982,11585118260682169860122),(1984,15436529718),(1987,1711436585461309493),(1988,139654017630367),(1994,16644489270),(1995,74960116246199239473119380),(1996,106663500767381),(1997,1116992771199557683),(2001,1058466873409683663),(2002,846777347407683748),(2003,175925887434769),(2005,15532572889063621042201),(2006,106663500800151),(2007,837768498012741744),(2009,9445732885817342541973),(2012,102266662002749),(2016,113811936993429),(2018,76775497467204114939756746),(2021,1058450378587398298),(2022,1711436585461702709),(2025,139650191458367),(2028,8338770589565932830883),(2029,8523323606392395554974),(2033,71335294344902343807885467),(2035,309521885453314471244692078612),(2036,1144050657008746559),(2037,855786745685713044),(2041,109957136179285),(2042,117661166674005),(2045,16913072252),(2047,124258908332213),(2050,138549740404849),(2051,855786745148760218),(2052,124258908299445),(2058,1116991672023973949),(2061,70729097265500169176367258),(2063,120410819076292),(2068,14094366441079263150142),(2070,11585118262331840045098),(2073,11275280441),(2075,1319067),(2076,1058458075168858268),(2080,9150512907099087233144),(2082,1873567271357341758),(2085,842274297536159913),(2087,11806461176817845182512),(2091,116559172567189),(2092,8634067138824910356628),(2094,239481113664408589071131366610913509753966854041468946),(2096,1135037410910306460),(2097,71032730672951778725888163),(2100,9445872506752915439803),(2109,1711470121371779164),(2110,76171108344370895697600716),(2114,98963563192379),(2115,846777347407716521),(2116,38387010726461174886883353),(2125,116554205945929),(2126,117661167321174),(2130,136903896244420),(2131,16980582613),(2132,138554371711148),(2135,139651399532657),(2137,139649252049009),(2138,14130485216077697949721),(2141,102762089264516544363667485),(2145,130307833028780),(2146,11437945212580626333755),(2150,117661166870614),(2154,13423263798),(2157,11437553313642615029782),(2159,16913375389),(2165,7896062248094149165211)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0439483350fb5 0xb403e8a55001e 0x295429f828c813b 0x2952055c02d00fa) (w 0x72e016807d1b86 0x33ca159cb5f0901 0x27f417a81d90192 0xc2c4dd8cb9008a)) (q (w 0x1e0430987290566 0x149442e881f001e 0x268404e89e901ca 0x17442e9875b09b6) (w 0x28b403e8a550846 0x116055802d0396 0x295402290a70441 0x295a016c02d00fa))) (q (q (w 0x2f72022c02d0202 0x19f4022409d93f2 0xb408085c28157 0x63c36541cb808a) (w 0x1dbc022802d0aba 0x72c2ae86d1031e 0x181c6ae418f805a 0x2cec1a28bdd0f6e)) (q (w 0x63c5a280030443 0x14520c7c1cb0da2 0x13942ac8c0f093a 0x2b2c080818e8567) (w 0xc041278450831f 0x78c19a880f0e36 0x285a16accc7174a 0xbd65038a3117f6)))) (q (q (q (w 0x3c82192c8911d7d 0x404214ca5d001e 0x404790442f805a 0x110c2018ce88887) (w 0x100e016810113de 0x1ccc5128ab10f79 0x58a221c90f129a 0x18d432f87890392)) (q (w 0x1f9c22d86230c66 0x2f466c8a7d0886 0xc344598dc11036 0x25347e683870532) (w 0x1ac43a28989121e 0x42ba0b1c1011466 0x2704221cb210ace 0x100c0b189d90156))) (q (q (w 0x294436c86d7085e 0x1b4402281cb031e 0x116080802d08de 0x167451f80b715a5) (w 0x1d1427c846f0e8e 0x10a45288a570d62 0x19ec0078a148157 0x2ac8538a2482c7)) (q (w 0x295c7e689d8831f 0x63e0c78a5d14a2 0x28946748acf1e41 0x295a055c18f0156) (w 0x63e52b90b30886 0x27644d383870809 0x3c7c50a81cb94ba 0x100e0c780ab1166))))) (q (q (q (q (w 0x303c3038bdd1ae9 0x1bac655809b017a 0x269c2ae832119d2 0x100c0018a5713b2) (w 0x63c05588b31022 0x1f9c313845a8137 0xa641868dc1017a 0xe1c67486eb13de)) (q (w 0x2ac459846f0ac6 0x29745288a570d62 0x26c519818f13b2 0x100e20289a68137) (w 0x2ac459818f0395 0x58c78f8a150136 0xf745f8409b94ae 0x395a055c3b51f9a))) (q (q (w 0x2243014163816e 0xf14009418f811a 0x8a0e5c367078e 0xd5c58e400d801a) (w 0x72a1abc3670cea 0x12ec23f440596da 0x2ba2214c6a50d52 0xabc279822d154e)) (q (w 0x11de0b880188887 0x8b42148b8f0809 0x2ebc15a8937024e 0x14e40bb844e880b) (w 0x113e27285591d46 0xb166e782c51b99 0xac20b1c1631275 0x3d2240c2ad0b7a)))) (q (q (q (w 0xaec38f40f589ca 0x12fe546871e893b 0x285a288c56716b5 0x3f4c20f452598de) (w 0x12de25b8630883f 0x26844f488411459 0xf761ee8e3c8a5f 0xa0672b80b70501)) (q (w 0x162e5f285d31999 0x206c51e884103c1 0x3942a288bf04ea 0x4244f68a310ec2) (w 0x7861408a23134a 0x18c2b48e351179 0x33a40f08281016e 0x1ae433e84b08b4b))) (q (q (w 0x1d82258c8bd1636 0x12c42dec75f096e 0xa0467481e10b4a 0x12c666583f70a22) (w 0x7b4232822b0b01 0x167424c894f0d1e 0x6aa0f6c6370ba6 0x151437488f712e2)) (q (w 0x18c44f1899b0cae 0x1ae40f641ab926a 0x197c492885b0356 0x38f472741ab8c6e) (w 0x6ac45e8b1b0d72 0x6ae775862f196a 0x28f20f6c0e5112d 0x4244f68a31176e)))))) (q (q (q (q (q (w 0xa0477581ab134a 0x1b4466583f70a22 0x12c436e86df005a 0x18540bd41ab99d2) (w 0xe942c6858708c6 0x2cc0f38973061e 0x2dc25f83d50e3e 0xb431b865f0356)) (q (w 0x159c67484b10da2 0x1242888d650902 0x2f42016cccb07ee 0x206440d8d0f117e) (w 0x31429782a10c46 0x27a405b80630a76 0xb452a841f1fa6 0x33a4665851107ee))) (q (q (w 0x165468a856c805b 0x10a2062ca8d0246 0x20820d5c01d0c7e 0x79e2d681210bd2) (w 0x94a187d0690ea5 0x1eea129c30f1d12 0x3b0a187c62b054e 0x5de5ee834502ee)) (q (w 0x105c1d2c15b0a29 0x6de31b81b687ab 0x2c6c22e86b912f9 0x120658d8f8688c7) (w 0xb2c1908a8b1341 0x250426f8a2c8963 0x2bac0c686470d72 0x13e460780cf0642)))) (q (q (q (w 0x1ea405280bd0b32 0x12c401287ad0f86 0xdf439b8b59205a 0x4b414d8aad08c6) (w 0x123441183af0ce6 0x33e58d8c890a42 0x4b650f88751341 0x1cdc1be80cf1516)) (q (w 0x33e58d829b16b2 0x1cb4289830b18a9 0x81e17c82068963 0x33c58d8f8714ad) (w 0x1a9a26fc03b097f 0x373c51245118972 0x2c6c1be8101147e 0x12fa26fc4df019e))) (q (q (w 0x6347be44bf8202 0x2a022c3c56f09c2 0x14d22c6c945120e 0x161c6f445a599f6) (w 0x1d2c22e88230536 0x161e58d873706fa 0x1427e80c310a1 0x1ec43d487c51002)) (q (w 0x252c685868b0f2a 0x1d2c193848d026e 0x1cdc529894108ba 0x12fc23188231636) (w 0xb3c0128bff0902 0x165ac829b06fa 0x118c2d185870f59 0xdf43a5848d004e))))) (q (q (q (q (w 0x2c6c22e82410e6e 0x318c2d44025800a 0x118c5ac829b064e 0x12340028241004e) (w 0x117439b837d0e96 0x268401288d51636 0xdf414d8a531282 0x1fc2002c481097e)) (q (w 0x11f415d40258ab6 0x159c59089d88187 0x35d209bcce91e42 0x3e8c0f380211b76) (w 0x24ec72b85ad09ce 0x3c52e8a570136 0x12aa120cce91e42 0xec41788ae70fd6))) (q (q (w 0x28cc16b80e508b6 0x3604524863701ea 0x2f405f881b1ad2 0x9045448dc11166) (w 0xa6418686b9134e 0x3a7452b809b13de 0x159c0f9890f129a 0x297409b83870582)) (q (w 0x26e6748f21001e 0x28fc6e784031165 0x4dc1c38a25033a 0x26c674800f14ba) (w 0x2e1a04dcf210ace 0x1ec205fc06f1cba 0x1d2c3a3838b0d82 0x168c2d087b0826f)))) (q (q (q (w 0x26c78d4137826e 0x9062f48590833b 0xb3e51e8c611461 0x18dc3328ec10609) (w 0xbc633e897c85af 0x143a193c0dd0689 0xe1c7d3437d882e 0x116e333898a8807)) (q (w 0x34e06984170a35 0x2da2231c67912f9 0x12065f385350376 0x262221bc2b9086d) (w 0x12ae23189810202 0x206c5838dc312d9 0xed414c83e91062 0xcd44ac895112ba))) (q (q (w 0x25c04a830b066e 0xbc44aa84631302 0x19ec4b240978956 0x9e613c82d4897f) (w 0x118c4c080971b49 0x1cc45788950812f 0x25742558097130a 0x157459089590dd6)) (q (w 0x118c4c082f112aa 0x13f6186861c85ab 0x40c05b80dd0cd2 0x13e416a859d12e2) (w 0x25c4c2875b012a 0x1bac4ae8b2112b2 0x260417889550aba 0x25e2081c4ab08c6))))))) (q (q (q (q (q (q (w 0x100c2e286b1057e 0x139461b897d0696 0x256414c810312d2 0x15743758b2112ba) (w 0xbc44aa84631302 0x12ac04b89850e62 0x13f407289508207 0x25c4c28095076a)) (q (w 0x256255810312da 0x11c5b382791d6d 0xcd437581e30ace 0x118c4c0809512ba) (w 0x12fa04ac2f112aa 0x25644be8b210ace 0x26041788955012a 0x134028845b08c6))) (q (q (w 0x1c4039804f00ea 0x2b3c67c404d92fa 0x2dc2b4404f99ce 0x257c4f640518b7a) (w 0x41f464b88f880e3 0x28c2039c6370cba 0x392c47c407594ce 0x22c0e58b1c812b)) (q (w 0x1edc16f40978112 0x3afc198880716c6 0x3dea081c2ad03c6 0x1e0400642798546) (w 0x247a006c0230ac6 0x1bac590892314f2 0x19f448d4037806e 0x25044a486b9006e)))) (q (q (q (w 0x19ec4a04037929a 0x159c1468036857f 0xde15f892b0202 0x2a1a15fc5ed150d) (w 0x251216ac4390d0a 0xde4a080370cf2 0x1ffa178c39710cd 0x167450f434b8e62)) (q (w 0x182429c44039472 0xd1e31b834688b7 0xc62231cf9b13fd 0x28e42a484db0ba6) (w 0x386a18cc9a11376 0x118418044ab8b9e 0x124c0d54301860a 0xed44d5446192fe))) (q (q (w 0x4944f044bf8ec6 0x23cc4e589b31462 0x180a092c04d006e 0x13441444fd8982) (w 0x1343d44587806e 0x170e02687aa8b53 0x16a2e5c04d0f59 0x1343d8405b809a)) (q (w 0xdc026807a8ba3 0xdc02681fc80f7 0x13401b87b483fb 0xdc02687b88bab) (w 0xdc0268a7c8bb3 0x17c601b87848bb7 0x32f2301c0370f19 0x1e22307c04d006e))))) (q (q (q (q (w 0xdc3c94611806e 0x185601b8ae68c27 0x35ba30ec04d1571 0x2a6a30fc04d006e) (w 0x552319c037009a 0xdc2704155806e 0xdc0268dfe89c3 0x13401b80908c6b)) (q (w 0xdc0268d528123 0x195e01b88708c8f 0x8fe0268037047d 0x43e01b804d021d) (w 0x138e026803709c5 0x177e02680370bbd 0x196601b804d164d 0x17e01b804d00bd))) (q (q (w 0xbe01b804d005d 0x198e02680371759 0x199601b804d1e59 0x4a21bac03706e9) (w 0x24e2094c037009a 0xd42337c04d006e 0x36821a8c037009a 0xf2338c037009a)) (q (w 0xb3201ec04d006e 0x102a166c04d006e 0xfb2205c04d006e 0x13410843ed806e) (w 0x1340534211806e 0xdc60640a7806e 0x13427a4673809a 0x13447a44f5806e)))) (q (q (q (w 0x1342784675806e 0x1342c644f1806e 0x13602681368b1b 0x1fb201bc03704f1) (w 0xd444e541378b16 0x16a213cc8f31462 0xb844ca458b8baa 0x3fcc5f18ab51336)) (q (w 0x2732170c09b076a 0xed4072897b112e 0x17c62f885a88d13 0xc3411f881b005d) (w 0x272c26d89cc805f 0x15b6273856c8d1f 0x1ac635b86b50b51 0x1d1a22cc4591499))) (q (q (w 0x15943fa46b59296 0x116602284588d6f 0xe121e7c3cf0b8d 0x16646ae438583ba) (w 0x1af631c8c208b8f 0x1afe0518e9d008d 0x49a365c6f10d55 0x1b2a2c4c5890b76)) (q (w 0x20c28945bb8c6e 0x1b563db85128d97 0x1b861e490eb1701 0x401a372c41b11f9) (w 0xea400c8fd905fe 0x5a60b483a3028a 0xe8e157822d0ee1 0x2c1a15bc2b70601)))))) (q (q (q (q (q (w 0x85433943019036 0x6541384217842e 0x11c0dc41918322 0x84669982108373) (w 0x9c651c86b90e9d 0x3f9a374c84d1166 0x1c545dd830b070e 0x35f42818a270e1e)) (q (w 0x289a374c0c90dd2 0x1ba451e8d7d1b86 0x57c1ef84468e07 0xf7e19080c9161a) (w 0x278c383c7811be5 0x1e446e18a2707be 0x21244298a970fb2 0x21ec3748a3d0e06))) (q (q (w 0xd4437589e287bf 0x4046e1809b147a 0xf7c29f8545144e 0x28221efc8f70192) (w 0xf7c4e68869027a 0x2b3c1f843df9336 0x1ba651c83df1432 0x18c41a883eb14f1)) (q (w 0x26c375832113c6 0x22dc3d081010ac6 0x23dc35c899b04e2 0x1ba44e683df1432) (w 0x1e0451e42719472 0x32ac43d427184e2 0x9c61ef8a1904e2 0x2b8c07088550ce9)))) (q (q (q (w 0x18c41c3892114f2 0x2c8437589cd13c6 0x28e451e8e570d72 0x158c04d8b110f02) (w 0x2f6435f40e18202 0x3844cd43df9602 0x21541d5867481c3 0x18cc4f1843b1aaa)) (q (w 0x1784223860501f2 0x266c46f83211cfa 0x28d404d8a190b4e 0xe1c16086b9199a) (w 0x2c3c4598811109a 0x2a2c45b87a1115a 0x384138810102c6 0xfc207cca39147a))) (q (q (w 0x3e44e68b210ace 0xa6422540f99472 0x27344f184111aaa 0xcd44cd8a09144e) (w 0x35942ae809b16be 0x4043c08da5051a 0x38607c80e11432 0x28e2051cbd90145)) (q (w 0x176a07cc0e11c9e 0xcc64d41638dba 0x9c604d846f1cae 0x97e35c829104bd) (w 0x836106824f041d 0x2b5a107c7190a25 0x5b475d424f8cf2 0x1bc117849b0c2e))))) (q (q (q (q (w 0x1d442e0814904ae 0x361c061856c82db 0x139c2db80150236 0x2d844b98d208187) (w 0x8be0358ab708ea 0x1ef2146c6130f8d 0x38440cb88b30ae6 0xfc609f860887d7)) (q (w 0x291431686d310f9 0x10ee52c8a4d14a6 0x1a9a225c27b1201 0xdcc031456d88fe) (w 0x9601280228ae7 0x3e8c24e83f30861 0x42942d684e703ce 0x12c42b985a78c6e))) (q (q (w 0x3a141bc84e70276 0x206c5ac88bf11ca 0x42414c815f1032 0x2c8437589d713da) (w 0x2dec4d2810114ba 0x295480285631462 0x2f742618bbc82bf 0x3e64303820e86f3)) (q (w 0x5dc5ee80f5068a 0x1bac5a2843f0006 0x2dec0af85591e7e 0x5de26a839082bf) (w 0xe4601181b70071 0x12c60fa826f0bb5 0x141407e80fb07d1 0xedc3de81910ce2)))) (q (q (q (w 0x17c2ed86570dbe 0x16a4426811f01be 0xa04511890b134a 0x23040af8f5d14aa) (w 0x15c4a188c50f42 0x40407c8a5d117e 0x4ac2bc405f9462 0x22fc426859f0a06)) (q (w 0x2daa07ec8bd104e 0x275a0c8c4130b36 0xfe01f9005027a 0x10b420686290a0a) (w 0x20f402f86bb16e6 0xb3c52a8ffb089a 0x297403a80fd00ae 0x21340c882811eba))) (q (q (w 0x28c408080f9117e 0xfb202fc15f1446 0x242068629007e 0xa04511890b000e) (w 0x21340af8f5d1ff6 0x40452e8057059e 0x1b44343842e800f 0x26604c870a807f)) (q (w 0x10b441d8845007e 0xa3c5b98a47000e 0x242c02f85c30d76 0x222452a8ffb089a) (w 0x15c16784251182 0x3d7452e807501fa 0x22fc42681910502 0x288c518810101f2)))))))) (q (q (q (q (q (q (q (w 0xc6c0f0400782be 0x3fec0af810114ba 0x129c5238641200a 0xb3c00386dd0856) (w 0x22fc45e805710fe 0x4040af828114ba 0xda2003ca3114aa 0x2543e58b6d023a)) (q (w 0xb401f8d1f0866 0xc6c15a8c0b0c6e 0x1b442b8842f0756 0x37143b189ed1402) (w 0x57c140810b1692 0x40407c8a5d1ff6 0x1c2a289a480bf 0x28c402f815f1446))) (q (q (w 0x1e0808a5d00ea 0x2dc1c8802d1141 0x275c1b9844880bf 0x159c0318a231642) (w 0x29747ba89ed1ff6 0x1d60af80b70202 0x17c03a802d1e75 0x40452e8a311ff6)) (q (w 0x1e0af8007016e 0x17e3128ca10ded 0xb5401f86230955 0x17c523843911e2) (w 0x27b40848299061a 0x3e426a828114ba 0x57c5118101004a 0x157c79f8b2113ae)))) (q (q (q (w 0x3cfc3758ffb000e 0x1e7fd80070abe 0x8542f8400f801e 0x1da201fc46b08ce) (w 0x14e42e780dd1592 0x1574080809b1c3e 0x3c38387f480bf 0x13546584075800e)) (q (w 0x25645e8c6d0532 0x1044064854f15ed 0x254506899f143a 0xed43b088bf109a) (w 0x3242a78176812b 0x283c50f84110c4e 0xa6404a8a4b1342 0x3e403a90d50dfa))) (q (q (w 0x91c853846f008a 0x26c3c081d90066 0xce003800f0202 0x287c09684d51699) (w 0x136c2e98e1a80eb 0x189c03a8003145a 0x1142118a4b01f2 0x26ea03ac1010136)) (q (w 0x28b4341855d1e62 0x287c20887f71b0a 0x283c1908075214e 0x1c00787811342) (w 0x40404d83af0e7a 0xcc03183730536 0x286c07680f880eb 0x256080809b001a))))) (q (q (q (q (w 0x225c58a8cc120b9 0x2d6441184531062 0x206440e881b01ca 0x2540db90c513be) (w 0x285c190909b01fe 0xebc39e8997140a 0x40404d83730536 0x30b204acdc30d16)) (q (w 0x173c07085b10f16 0x82c0e48bb91b1e 0x36ec1c28daf1cfe 0xa6c160873d008e) (w 0x26c07f87810b0a 0xb844ce40e18202 0x266426980e1001a 0x4043fb8c371322))) (q (q (w 0x38603183730582 0x37ec472862504d1 0x266411d8a2881db 0x1cac29f80ed140e) (w 0x3e414980ff066a 0xebc39e8781001a 0xdcc14d81010136 0x340db80fe801b)) (q (w 0x18c6e1809501c2 0x4332006c1010136 0xc0442c40959b86 0x189c45f8729133e) (w 0x2546fd88e5035a 0x26c14d83af0f02 0x256080842301f2 0x13542ba809f1439)))) (q (q (q (w 0x22fc45e87bd10fe 0xa6c39e88ab19a2 0x18c006809481c3 0x1c0078075214e) (w 0xc644f4400d8066 0x1cac5cb8a2d066e 0x26c2e08563071a 0x2f2c2118a0f0202)) (q (w 0x1c340d840758f02 0x135404d8a2d0ba6 0x26842a7842301f2 0x2f2c03a8a1f1b86) (w 0x1c3c089d3141e 0x4040198063001e 0x2d7c3f94033801a 0xcc33d89c70f02))) (q (q (w 0x36003800f001a 0xda007cb010145 0x2f1435a403388d6 0x4ac08a4075808a) (w 0x1fbc29e4095814a 0x28e467844116d2 0x27e2076c9830bfd 0x10e434285350ed6)) (q (w 0xdb2084cb470abe 0x476622822d08ee 0x404016cb210059 0xce45dd412d8ace) (w 0x13e40968ccb03fe 0x2db47a1413d8e8a 0x1c7c63980131c0e 0x18342f585ef0576)))))) (q (q (q (q (q (w 0x1bac21f868512de 0x2d1c21c86ff05aa 0x3e020afc12d0ace 0x376a029c6eb00a6) (w 0x14a0bbc299076a 0x14841c388b31022 0x26c09e815f19ce 0x3e42ce85670202)) (q (w 0x1d1427c812d016e 0x4b650989a080a7 0x35f42f081b31365 0x22cc4268811025a) (w 0x4b6080809b0a42 0x4942e9867d097d 0x3a6c4568b0f0e8a 0x437c83041258b3a))) (q (q (w 0x4343518369027b 0xeac368863708ca 0x371403a85770af2 0x202c65a85d311ca) (w 0xa0474d88ad161e 0x3e42ce84d50e8a 0x40404d84f9016e 0x4b609689d282bf)) (q (w 0x4b409282b502bd 0x2dc07c859d0502 0x13e40298567005a 0x496080809b0e8a) (w 0x16740928b330259 0x159c01680b701f2 0x4043a284f900a6 0x4b63e78520824b)))) (q (q (q (w 0x28b44e989a11afa 0x26420afc1010136 0x1d408581a5036e 0xa0404d85d31afa) (w 0x16743a284f90202 0x1bac22389e08323 0x6461c381911332 0x13e437586b91751)) (q (w 0x3e42ce815f0202 0x6b40c880f8835b 0x22b44268811161e 0x4940af8e9b1166) (w 0x2dc07c859d0136 0x4042b38053005a 0x26a029c74509f2 0x2682092c06301fe))) (q (q (w 0x40404d89030cb2 0x1ae461b8dc082bf 0x1d1427c82810dd6 0x57c14d80c90202) (w 0x2a940948ecc8323 0x30dc4c883bd032e 0x64437586b9075e 0x40404d87450502)) (q (w 0x13e426f88bd105e 0x3ee4031812502be 0x4042b3802d00a6 0x270a094c74509f2) (w 0x197c1c881c911a2 0x97c31b80f91352 0x1b4403e85d31036 0x389470988b30616))))) (q (q (q (q (w 0x1ae471983af0e5a 0x4a467389d31396 0x18c140809b1f72 0x4042b3802d00a6) (w 0x2cba094c74509f2 0x30dc6fb89c30d0a 0x339c3758439075e 0x2c6c0318281195a)) (q (w 0x14c7dc809b1b9e 0x1d140808567005a 0x13e4094802501f2 0x173c43a8c5082bf) (w 0x40404d82d50dd6 0x646031829b0ace 0xa040c888750349 0x22b458788b31022))) (q (q (w 0x159c0168fb91b9e 0x9407c87450202 0x57c14d84f90252 0x57c07f805300c6) (w 0x40402980630136 0x22cc7d589e0804b 0x167406481571766 0x26441da8d06805b)) (q (w 0x1a22016c02d1332 0x272c4c789c30a8a 0x4352016c56b005a 0x9400b855d02ee) (w 0x26c1408e9b1636 0x1d1408084f90c8a 0x2282029c0250dfa 0x4a607c80b70072)))) (q (q (q (w 0x26c27c80530b3a 0xb409440538202 0x404140809b00a6 0x1882029c74509f2) (w 0x40404d8e2500f2 0x3e45fc80d68253 0x153c0948063016e 0x1ae431b8c37131e)) (q (w 0x271c4e1864519ce 0x1d1427c81010502 0x1c206bc053004a 0x5dc4ee89910a9e) (w 0xb458d855d002e 0x3e454584d50b3a 0x13e408082810136 0x17ea00bc0250e8a))) (q (q (w 0xb64c886b90192 0xb41768079098d 0x19a426f8819117a 0x2dc31b80631bee) (w 0x26c61b80170046 0x40427c86450502 0x5e06b80530e8a 0x1952016c0250fe9)) (q (w 0x1674064854f025a 0x69467c8ce709aa 0x1d141c8800f01f2 0x5c080809b09f2) (w 0x943fa8025008e 0x4c2f58146801f 0x14dc2f58b9a802f 0xb12029c7190a72))))))) (q (q (q (q (q (q (w 0x1e60078b231636 0x35e542866d06d5 0x343c45f86d100a1 0x189c40c881b1496) (w 0x18c29d8cb90542 0x28b418a80b701ca 0x26844f48fd3083e 0x1d1427c82810136)) (q (w 0x1ae471240518202 0x1ca094c1010136 0x173c039c65f045e 0x1b4468788bd0ec6) (w 0x1d14140809b0252 0x19a40118051004a 0x2dc03182a10202 0x1b44039412989f2))) (q (q (w 0x1ae43828e250b9e 0x1d1404d81290cfe 0x18c011802500a2 0x40427c80b70cd2) (w 0x252c03e8e248253 0x26c05b80630252 0x3b8a094c10109f2 0x22fc072884d05a6)) (q (w 0x174c1da8763112e 0x18bc2ce82f500e2 0x26c7fa812901f2 0x943a284f90502) (w 0x97a028c0510202 0x27844d983770626 0x4a61ee88e480e3 0x4a407c83910059)))) (q (q (q (w 0x26c02884f90d72 0xe443fa402d8202 0x14401284f9025b 0x250c03c885682af) (w 0x26ba0afc1010136 0x14fc2a0867d0dd6 0x3e20afc02502be 0xc0c06e815f025a)) (q (w 0x9427c802d0756 0x3c0288333055a 0x22643458634805b 0x3b8c2e9884900ea) (w 0x10440ab80f90806 0x26845078ff5023e 0xa0404d84d3005a 0x943a284f90202))) (q (q (w 0x33e2016c0250e02 0x3a028c1a50a02 0xb42ae80250812 0x3b8c6e28892805b) (w 0x22cc456884d161e 0x10445da8dc4823f 0x38f435c8a0f145a 0x167427c862f023e)) (q (w 0x1fb42ae8052823f 0x18c5bf83ab11ca 0x195442487bb0542 0xb7c05e80d91f32) (w 0x1ad41b8863f0c7a 0x22f47c0871b1b9e 0xa04016862309ae 0x3e426a800f0b3a))))) (q (q (q (q (w 0x6942a784f90046 0x26c012874519f2 0x213402840538202 0x167426a80251166) (w 0x14627c802301f2 0x14402983370fe9 0x3bca028c00f004a 0x4dc3f685231c56)) (q (w 0x215c3fa8b210aba 0x13542ce805100f2 0x69467c80f90a9e 0x404140809b0046) (w 0x3c012874509f2 0x157408f80f88047 0x1fd459080390a7e 0x1f4007802509f2))) (q (q (w 0x26c01680230c6e 0x8e61e800f8202 0x144a012c3b5014d 0xd4401780bd09a2) (w 0x2e4c46d402d876a 0xed401680271206 0xa013c3870532 0x1fb4016cf811d3a)) (q (w 0x1f45218dc50156 0x252c64488ad161e 0x3e452081010136 0x32fc66280230276) (w 0xed401681368073 0x40404d9029018e 0x22b458780390276 0x1cc43a2894b1912)))) (q (q (q (w 0xb6080809b0046 0x136c2f3876d005d 0x1fb439880f9026e 0x3de2017c09b076a) (w 0x1f9c27383431a9a 0x1fb201cc5ad214a 0x198c33784d10422 0x1d8436d86251206)) (q (w 0x30dc14c83b515c6 0xb043758f81034a 0xe1c01185630e62 0x1482028c1010136) (w 0x9c59785991636 0x3e046af8299076a 0x3572029c4e50e62 0x4c2758d19097a))) (q (q (w 0x349402986010aa6 0xb0400184e5111a 0x26c07f80630ac6 0xa5429040538202) (w 0x3e410784db0b32 0x1cc40868123015a 0x92c12c88ac80f3 0x166472e85ad0a42)) (q (w 0x894356851080fb 0x1bc382801309fa 0x17dc20d83ab078e 0x144c287834301a2) (w 0x173c03c84eb00fa 0xe1c2b182c10e8a 0xad449b81010136 0x32da063cbaf1a4a)))))) (q (q (q (q (q (w 0x17dc1e38013030e 0x4dc03e851301a2 0xb043a281d509d6 0x4dc03c411f856a) (w 0x1e604d87ed0246 0x2ebc03c811f0fa5 0x14c15a89371a4a 0x14407f8063005a)) (q (w 0x40401185630136 0x9cc5828c60823f 0x17dc0d283ab0a92 0xe4289842701f2) (w 0x173c063807d19f2 0x34945d78079023e 0x14c3f685630582 0x18c15a89370e8a))) (q (q (w 0x40404d805101fe 0x2e3201cc023005a 0x101411690df20c2 0xe438c84e7024e) (w 0x18c01182c10e8a 0x40404d805101fe 0x16b40174039805a 0xe47c08d5f004e)) (q (w 0xb4011856300a6 0x9e02881010136 0x8c2b186eb1989 0x2b945f2402d804e) (w 0x29e40e280dd0b9e 0x290c05e86b91ad2 0x23ec01689e506a2 0x158c080809b004e)))) (q (q (q (w 0x2db40d540278046 0x452016c22d188a 0x15e404a8fe7053e 0x12c42ec8b7909c2) (w 0x1d8c1dc826f070e 0x1484456880b0e62 0x119c2cd8576805f 0x146013800c8073)) (q (w 0x14e0e983b105d9 0x10651084d50081 0x1e639f87bd0c1d 0xba03ec2ad1565) (w 0x15dc0f8812b0952 0xb4438a829d0af2 0x1f541c3823315de 0x1dc2017c73b10f2))) (q (q (w 0x1f7c2d380f90932 0xa6c10d8dbf13ce 0x13743de82971bee 0x22040da81af0c22) (w 0x2c3c42a89e1116a 0x1fec08089ef115a 0x204473e88e30c2a 0x27a41a58a8b1166)) (q (w 0x2c844e183871322 0x3e0400789df0ac6 0xf44f14095801a 0x407c02c8e31013e) (w 0xa74203840b07de 0x80c1c7864f15d6 0x15c43b86b9012a 0x113440588b51102))))) (q (q (q (q (w 0xc2c45b87a121aa 0x2c3c42a89e10e5a 0x20dc08089ef115a 0x39f447186151086) (w 0xd2c54588b31022 0x270c1c3899113d2 0x3c4ef85631642 0x169c09d403d801a)) (q (w 0x1ef202cc5bd0ad2 0x238c30a803d0a3a 0xe1c45988111cfa 0x253c6fb89e10692) (w 0x197c0ee8127093a 0x4354368865d0866 0x16402287df1322 0x22b4587810113de))) (q (q (w 0x2c844e1834b1516 0x3c4ef89e90ac6 0xd242ed800d1f02 0x22b458789e110aa) (w 0x2a2c45b87a10c0a 0x1cb418589e90696 0x270c08089ef1322 0x3c4ef85631642)) (q (w 0x181c36a403d801a 0x139407a8bdd068a 0x158c39390d5007a 0x3e04006800f13be) (w 0x30c3a888a8807b 0xf462e40598b6e 0xce43e6409593d2 0x30e15884f2813f)))) (q (q (q (w 0x312063c0951f29 0x94c2db80590576 0x366c115801280b3 0x22a415d812306de) (w 0x49c36540c583ce 0x106c068806e81ff 0x346093850f0a26 0x49c28980af0ee1)) (q (w 0x2be3c186370ac6 0x2d3a08ad0150875 0x1aa43528f890976 0x4ae17f8b62823f) (w 0x4b61b5866d0461 0x304421c8b690a79 0xd3415e858a826f 0x55e391889b0e62))) (q (q (w 0x21e07c80871475 0x9740a880a5022d 0x8f41f281fb025e 0xb2c1a78f3907ce) (w 0x204441187a115aa 0xc8c45f88bd118a 0x220a052c3730536 0x4d405887770df6)) (q (w 0xd9a058c77d0bfa 0xecc2ed40f987e2 0xb6c0938512822f 0x2d7407f412f8376) (w 0x17bc7304151824e 0x57e5ee83451aba 0x72c0bbc3f106dd 0x252c7084191856a))))))))) (q (q (q (q (q (q (q (q (w 0x49c1be80fe834b 0x6c661883a0835b 0x3420dbc3970205 0x62068c12706fa) (w 0x3f2c0b981c5827e 0xa7c3014173988a 0x170c11b83528397 0xebc0aa83e316f2)) (q (w 0x74e31f831c82ab 0x17c20eacc2501a1 0x296a0f0c46b08ce 0x18c4ff41f18136) (w 0x7fe14c8dfa83f7 0x1ca439383350d6d 0x84620384a28407 0xa6c08887bd1049))) (q (q (w 0x8be007800c842b 0x30f4375876717a9 0x1c00780a1066a 0x8ce3a2800c8143) (w 0x3c66a40a18142 0x284119c233000e 0x332c02483788143 0x12605080031d3a)) (q (w 0x22f458d8c891a9d 0x418408e42379b8a 0x225455990df024e 0x1c8465a823708b2) (w 0x1d1404380a1056a 0x1ae4050856316b6 0x1bac04d80491996 0x1baa08ec0a10ac6)))) (q (q (q (w 0x332c11bc0a10ac6 0x1ab444a894a8477 0x24dc057423d8142 0x1b4422c859914d2) (w 0x2c3c4058dc5005e 0x1c1410188ad0756 0x6cc1c3823d1512 0x16243eb85d313a6)) (q (w 0x8ec4818a2d1376 0x1c84024811d046e 0x21c04d873b056a 0x2aca017c0a10e8a) (w 0xbc0064049856a 0x67c0bb81a0805f 0xbe080802e815f 0xea2016d0610059))) (q (q (w 0x4fc5b7411d829a 0x2dc4050414d80d2 0x366c286896682ef 0xf1417d80210176) (w 0xad40f381230496 0x73c03483d51d4a 0x2842b2802f09ce 0x1f9a0d0c1770666)) (q (w 0x73c03481a10f32 0x5dc05083330aca 0x16b46cd41a1805e 0x6cc68c87e68367) (w 0x2840f383c50026 0x6ce0bb8333005e 0x68c09186390fa5 0xacc11b802b0612))))) (q (q (q (q (w 0x5dc19981b3043a 0x284273871f0342 0x6860178423056a 0x6841258e8120b1) (w 0x5dc19981b3043a 0xbc05082b50846 0x5dc2d6834282ef 0x339a017c0a1005e)) (q (w 0x127431b80a1804e 0x1c2d6859508fa 0x1662738d2500b2 0x2e9c6f684751cb5) (w 0x79c1ed805904fa 0x145a02cc02f0076 0x2e9c6f684930922 0x1bd404741778d42))) (q (q (w 0x1a9c73a8dec8343 0xd6466f41a3974e 0x5dc0d081a3044a 0x3ffc24b80bb02ea) (w 0xabc49b802f1a4a 0x5de39780068177 0x123c0d1c5630c31 0x2c6c0bb846112fe)) (q (w 0xf3404d8761117a 0x1b4476281a102d6 0xdc46f683950886 0x1c6409383a315d2) (w 0x1cd41d5802f0176 0x16404381d9000e 0x5de2ac88ba8177 0x2ec0d9c0a1000d)))) (q (q (q (w 0x73e093849d0c6e 0x73a0f3c77b04a5 0xf2c01041cfa14e 0x1cd45d94021879a) (w 0x174c46188e48407 0x1cd410189cb0d1e 0x166405e8465010e 0x26c2b1851b0a2a)) (q (w 0x2541fa84790042 0x2ec02c83ab005e 0x1c0e78937024e 0x106426781a28043) (w 0xf842cc850f082e 0x5e41e6809b0ac6 0x684356808b02d6 0x8435586a90da2))) (q (q (w 0x49c1d5802f000e 0x73c49b835f0c7a 0x122428a4021a14e 0x1aac1fa83fb123a) (w 0x842ac83d70342 0x73c49b863d06be 0x8605d802f024e 0x73e116805d08c1)) (q (w 0x2ba455580bb0279 0x5ac0d140bb8042 0x2e3c2478ec50026 0x6ac4bf81d31e1e) (w 0x8b457481cf0176 0x1640108d250c7e 0x10040f390de8043 0x5c401781a10e4a)))))) (q (q (q (q (q (w 0x18fc23b806b0852 0x34942738361126e 0x145a02cc02106c6 0x2ee23f8db30926) (w 0x1bc12a82e30365 0xd6c05d86a71cea 0x5c40d087710c6e 0x49c09180ad0232)) (q (w 0xd8c1b0893700b2 0x205a05dc02f0042 0x83c09ec5170aca 0x2ec08084008357) (w 0x10042b640bb805e 0x2ec0f38a910b92 0x1dc408c81a10356 0x1640938123015a))) (q (q (w 0xd841b18171126e 0x6ca010c02f0042 0x3fac38d863718d2 0x145202cc02100de) (w 0x39a448a80bb8ac6 0x29a40938059093a 0x4f428940598042 0x4f60108a69024e)) (q (w 0x8409e8dd500b1 0x128424986a680b3 0xa0a02cc13d00b2 0xabc15d815b1a32) (w 0xdba09ec0590042 0x16409e8937015a 0x83a02cc02114d2 0x24dc09ec0ad0ac6)))) (q (q (q (w 0x39740108a690ee2 0x39720d0c059044a 0x2db20d5c059044a 0x143c0688e03214e) (w 0xda40d5856301fe 0x49c49b87710342 0x845348059044a 0x105c853828681a3)) (q (w 0x34415d871b05d2 0x42a207fc0590d36 0x1b3a0d0c059044a 0x68428b815b00d6) (w 0x845348225024e 0x3fc1f98059055e 0x3fe85380d10576 0x1bc0d0c5631239))) (q (q (w 0x3fc3518a7708e6 0x845348225024e 0x16406882bb0e36 0x105c1f9844e80b3) (w 0x1a46ea824281a3 0x223c20b800281ff 0x3aa47ff849d06d6 0x16401086950d32)) (q (w 0x116a0d5c4e50ab2 0xaec7b38aa107f6 0x8941b3836b0e36 0x24dc14281b283cf) (w 0x79c1cc839306ba 0x8427285590356 0x3d9c1fd84ee83cf 0x79c125871b0576))))) (q (q (q (q (w 0x79e01081ab005e 0x1c6c15d83f51ecd 0x18f42398fe28407 0x56a11bc0ad126e) (w 0x8f649b823b855e 0x13940f3806f02ee 0xaec34e849c8487 0x5dc11b8243048f)) (q (w 0x16401081e700de 0x5de0d584e51a4a 0x156448e806b01a1 0x46412340d189ca) (w 0x1394692817701a2 0x34602c8021005e 0x186208cc5630841 0x23a20bbc4c1096a))) (q (q (w 0x30dc45f881b1bf2 0x5ec2e78fc50ebe 0x40404d81770026 0x1cd40d083f30a16) (w 0x8ac34f8087000e 0xdac06287590166 0x4640a4814b0286 0x344368802f012a)) (q (w 0xabc14b863d1a4a 0x8402c8247126e 0x164123823d0167 0x80c03740c58042) (w 0x2cc06280bb0832 0x8402c8247126e 0x145c0a4815a8167 0x2ec20c86ce8177)))) (q (q (q (w 0xdac12b805d1556 0x24dc15780b30d32 0x17602c8021048e 0xd94010856301fd) (w 0x56c28940b380ba 0x24dc15780b30ac6 0x2cc6ea823a8167 0x8402e893706ca)) (q (w 0x2f1c25b83e08177 0x166408087e70136 0x375454880bb000e 0x8401786ad0166) (w 0xd9406880590da2 0xe9202cc05d126e 0x1aa41fa82af0ac6 0x24dc1b2863d00b2))) (q (q (w 0x375468b40b380ba 0x16435483f50166 0x8449b863d06ca 0x4f424e405980ba) (w 0x2ce692805d00b2 0x429c72e8feb0365 0x127405686370166 0x84692805d00b2)) (q (w 0x311409f802c80b3 0x123c4bf402d9f96 0x18640168ded0936 0x73c0b98563214e) (w 0x311409f801902ce 0x1640938fcb09ce 0x3c66a80218042 0x16ac44b402d801a))))))) (q (q (q (q (q (q (w 0x11b429f8059942e 0x21c3cf83371642 0x40404d83b5016e 0x3c010802f012a) (w 0x2c6c545405d801a 0x1b443b08a1f117a 0x272405381c90cbe 0x2dc138863700ba)) (q (w 0x8401683b511de 0x40404d800d001e 0x8461e802f012a 0x162010c00d001e) (w 0x34007853f0aba 0x2c84080809b076a 0x2dc043802f012a 0x1eea016ccd31362))) (q (q (w 0x19ec50281090c5e 0x287405b846f0c4e 0x2ac45681f10042 0x1c840228a1f1f9a) (w 0x334c4d88021143a 0x25401689c90532 0xb6117800d005e 0x8409d4059a14e)) (q (w 0x4b4036841c80bb 0x4c1ed81dd01b6 0x404010802f04a2 0x29c04680d6814f) (w 0x23a40728e0c814f 0x94421281c90a52 0x2ae04580890ca6 0xfcc49681770861)))) (q (q (q (w 0x174c0558e41014e 0x2f468c827909b6 0x30dc04a85130a1e 0x15c40d80870ac6) (w 0xdc435a8599117e 0x164003894b18b2 0x1742de88bd1636 0x84016804508de)) (q (w 0x29e01781010136 0xd5c0ee822704a1 0xdc4053871d024e 0x164003894b18b2) (w 0x1742de88bd1636 0x84016804508de 0x29e01781010136 0x84c0ff869313a1))) (q (q (w 0x17dc13c836d0756 0x1c6c10780bd1a32 0x16641b880a70c46 0x2544a586b518b2) (w 0x21c2b18059000e 0x16f445e887f1636 0xb4022846f00ba 0xbc080809b0042)) (q (w 0x176001802c80b3 0xd143db8607181d 0x2d1402e80f517ba 0x2c8202cc02d00b2) (w 0xb402c80a78ac6 0x16402e909c80b3 0x1741fb819880bb 0x40404d80590ba6))))) (q (q (q (q (w 0x13140be81a280bb 0x2b82055c70b07d2 0x26e46df804d1002 0xd04055829111b6) (w 0x2304444887f008a 0x6b40c488c50f42 0xe241da80750b32 0x16449285630e92)) (q (w 0x17442588bd1636 0x26c017809508de 0x1c010802d0202 0xcc56c404d83b2) (w 0x28b44d085cb160e 0xe240268a4b1206 0x21fc45f881b008a 0x212c45e8b1b0e92))) (q (q (w 0xfdc03a85a30b42 0x26c010846f00ba 0x1c01780950202 0x112c172403383b2) (w 0x81c17c82510026 0x6b431d8033031e 0x1d43a4859906e2 0x1642b1800707ee)) (q (w 0x212c45e8b1b0ad6 0x26c017846f00ba 0x840ec802d0202 0x35a2019c0590fea) (w 0x252c0198087048a 0x76415780070ac6 0x1fd2003c02d0042 0x164017809f00b2)))) (q (q (q (w 0x30f4003c02d000e 0x8e011800c8043 0x26da016c0071995 0x9c673867d1642) (w 0x1c5218563001a 0x9c335804e805f 0xbc003802d001a 0x922003c22f0042)) (q (w 0x28400640218336 0x26a41d7825e804f 0x1f3418581250e6e 0x1c0318fb91f5e) (w 0xb600681010136 0x38ca017c73704bd 0xbc4c6878f1a7e 0x17142e688d2805f))) (q (q (w 0x1cdc080809b06f2 0x2541508deb001a 0x1c031802d0666 0xcc01780708067) (w 0x18c00687370136 0xb41998669012a 0x552017c101000e 0x216c472848d0266)) (q (w 0x384483d88c907ce 0x2c6c4118831117e 0x28b429788191036 0x26c04a86690e6e) (w 0x341bb89030202 0x2d92019c00700c6 0x37ac4dd803306f2 0xba016c02d0666)))))) (q (q (q (q (q (w 0x18c006802d06ee 0xb62b1872d000e 0x1fd4016830b0f99 0x33c55d898e805b) (w 0x239445f88bd1036 0x9041a3402f810e 0x16b409d8d190afe 0xbc2b184e71ad2)) (q (w 0x2543348df70616 0x18c01383df0e5a 0x40404d800d000e 0xb4590802d0ac6) (w 0x3ec5cc402f8ac6 0x266413c80cf0cca 0x26c03188f31396 0x1c7dc87450202))) (q (q (w 0x1b4402f4033801a 0xcc00184390442 0x37dc1858727100a 0xf7c39680950cd2) (w 0x1cdc080809b004e 0x158c0038063001a 0xe016802f014e 0x3ec1a840278466)) (q (w 0x2d9a016c3211972 0xb401e86eb0ece 0xc841f283e70512 0x20bc40c8377075e) (w 0x18c080809b019e 0x1444cb800d000e 0x34007800311de 0x18dc039402d804e)))) (q (q (q (w 0x1c1436884590a4a 0x15742b386b91c4a 0x8c5908583143e 0x9c01689c9066e) (w 0x1c8400183af06ee 0x40404d800700c6 0xe006800f0e8a 0x1e34982170d21)) (q (w 0x2e2a006c03b010d 0x3e0018a2f179a 0x8e1508d8d04c1 0x672013c0031dd9) (w 0xb601d80270e62 0x3b82017c1fd110d 0x1cd477640339106 0xb6001802d010e))) (q (q (w 0x3ba41b381c506dd 0x8c40348608807b 0x18451040458386 0xc5268a5314d6) (w 0x13e0018c9c809b 0x1e6c05c814d0035 0x13c0f181db0386 0xf2415a803b0612)) (q (w 0x70c02280f880a3 0x1662968176808b 0x43ac81b81411e2a 0xf40d3819b02de) (w 0x3ab415a803b015e 0x3da02ec3c90a62 0x293202ccf1500b2 0x17e0018a590d66))))) (q (q (q (q (w 0x31342a586b3133d 0x17c1c08d391296 0x47402c80f309ee 0x88c016837102d2) (w 0xf40d382130336 0xc2c15a803b015e 0x14c475686d10662 0x182202cc3c90556)) (q (w 0xec02c8b8100ba 0xf40d3871f009e 0xec1e48051008a 0x9fc0c8403d856a) (w 0xad401d89111cee 0x116044808d0792 0x2d41fe8d1d14c5 0x64413f82270e32))) (q (q (w 0xc01d808d0792 0x31341638a3080a3 0x144c1aa80599b46 0x77c1b485f706e2) (w 0x37415a802d009e 0x173c13d882b0616 0x3c44022860b0c0e 0xf240c8827f1d5a)) (q (w 0xf4028803b011a 0xdc402c405d8006 0x17445886e106aa 0xc2c06e82b5005a) (w 0x181c2e7827b1056 0x3ab478880450c16 0x2341e4819104fe 0x166001803d0076)))) (q (q (q (w 0xd5402682111bd9 0x136c15a88b10dc2 0xc01d8087145e 0x28846be89a2809b) (w 0x22cc289884d14d6 0x275408a87490f6e 0x2964517804d202a 0x14438f8c3300b2)) (q (w 0x18343058f110d92 0x11415a802d0c0e 0x9fc756827b0426 0xec04683c90322) (w 0x3ab42f68003007a 0xf2401d819104fe 0x6a022c03d011a 0xd9c1b780b9027e))) (q (q (w 0xc240f2827b03d6 0xec01e8089008a 0x298a01ec3c9056a 0xc19f40458006) (w 0x146001886a809b 0xc7078eb513d5 0x16041fd872480b3 0x220c4ab827d12ee)) (q (w 0xec31b8bf502f2 0x17626d8d928077 0x268a031c0031489 0xc4ea40718006) (w 0x1d60018a2080e7 0x284204ac003145d 0xc52c409b8006 0x2860018a52813f)))))))) (q (q (q (q (q (q (w 0xcea053c00313d5 0xc52640ab8006 0x2ce0018906815f 0x1e0a05bc0031379) (w 0xc19e40b98006 0x3160018bcc8177 0x38e2067c00312b5 0xc78640d18006)) (q (w 0x36e001835481af 0x405207ac00314c1 0xc7f440f98006 0x3fe001904081f7) (w 0x802080c0030d01 0xc2a341098006 0x4660018e04822b 0x1632092c00319c9))) (q (q (w 0xc231412d8006 0x4ee0018f968267 0x18a001c0030081 0x1cf43b140418cce) (w 0x8342288c34827b 0x4fe0f182b9101e 0x21a0a0c597010d 0x31c403a41438b26)) (q (w 0x5362a880a08297 0x4120aac63b1821 0x172465941058efa 0x59e31b858082b7) (w 0x1b8a0b4c56107f1 0x18dc5c4416f8e7e 0x5de27284b282e7 0x2f820bdc6391d95)))) (q (q (q (w 0xa4338417d80da 0x64639d8274831f 0x9aa0ccc73b03e9 0xbf4095417982f2) (w 0xe626a80388257 0x30205fc561017d 0x135407e40c189b2 0xa601482cc81fb)) (q (w 0x219a0cdc73909e9 0x1cfc003416d82da 0x1d140168a8a800f 0x68e27380868343) (w 0x21a0d3c4ed010d 0x11d404341ab951a 0x70e23e80868367 0x21a0e2c5f5010d))) (q (q (w 0x16b404341c988f6 0x7662d78086839f 0x21a0efc5b1010d 0x178c04341e58b66) (w 0x7ae2f2808683cf 0x21a0fac5e9010d 0x11c404341fd8bf2 0x8062db808683ff)) (q (w 0x21a090c121010d 0x16e4043411b8236 0x81e2da80868407 0x21a091c123010d) (w 0x163c043420d8b22 0x21e2ca80868423 0x11fa10bc56b0905 0x15ac00d42218ad6))))) (q (q (q (q (w 0x662b580188037 0x2c20bbc5eb02ed 0xbec09540b18792 0xe639f80388257) (w 0x3a5a060c5450181 0x22b422e416d82da 0x4c21a8480844f 0x313a117c55b0e22)) (q (w 0x136c5ce42318536 0x25405381fb024a 0x3b4401d86768467 0x4a01dc6ef0efa) (w 0x17b40bb8ac303de 0xce6dd803283df 0x1de472288610025 0xc1211bc0ed1a06))) (q (q (w 0x132205ac2b7016a 0x1abc050423b8efa 0x3b4051423d815e 0x43a051c3cf0df2) (w 0x209c41a8a7b054e 0x3b4235857681db 0x832076c73f104e 0x43e6038c051f82)) (q (w 0x9061088f77010d 0xb7c1718331081d 0xe5c6f88a7f01b2 0x22401080968487) (w 0x2e9c7a18020848b 0x91e23282108043 0xa640fd803d014d 0x94e74787588493)))) (q (q (q (w 0x842128c1e304a1 0x28c11b42598356 0x8de1b981fa8147 0xcba12ec5cf0419) (w 0x6c056425f83be 0x7640f2806e815b 0x7ec086836c83cb 0x2cc41380ed14f6)) (q (w 0x48c10640ed89aa 0x9a61e78ea084c3 0x2b7a12cc1df04b1 0x3a409640f781ee) (w 0x8a40b340eb81d6 0x7745b441678026 0x17ac22081730a6a 0x17602e80948453))) (q (q (w 0x9ae35181b300dd 0x26a0b1c6df02c5 0x18ec5f6426f8cf6 0x9ce2ce88ca84e3) (w 0x9d61588e9f0105 0x1af213ccbdd0089 0x167c2c3427b882e 0x218c1df8693000e)) (q (w 0x1ecc3de8e1b1102 0x1cfc345823d0166 0x1a4a003c07509aa 0x8f40598691007e) (w 0x1d6201fc73f0d16 0x1bc61285130292 0x3b7437d89f884fb 0xa0e027828197ba)))))) (q (q (q (q (w 0x45a13ec6cd04f9 0x124410841178762 0x68c28985170c16 0x8342488ed2850b) (w 0x68c1428d19010e 0xa3e0f482b68513 0x125420c8ed30421 0x97c3ab827500de)) (q (w 0x68c10083972096 0x9dc1ec420181aa 0xaac182820902ea 0xe74843420983b6) (w 0x2dc194807084ef 0x49c0ed82b68523 0x106c6c841db89ca 0x112149c2df0a2e))) (q (q (w 0x35405f4295864a 0x309415681db0526 0xc2c02c811904ee 0x6fc81942938522) (w 0xb7c16e80d500de 0x164156830b1b22 0xcb421e42978526 0x76c05f81188557)) (q (w 0xa4c02c830b2066 0x1ae14b806d00d6 0x30d4755821f0255 0x6ec104406d855a) (w 0x57c08c4209855a 0x57e050866700c6 0x2c30e817f02c9 0x3940598529001e)))) (q (q (w 0x68c108400f812a 0x43400785cf0ba6 0xbcc1cb8ba704ca 0x1c5409982a50546) (w 0x57c04a8b0701ca 0x119405383b500e2 0x21fc56d85c10426 0x22f4462881b00ae)) (w 0x116464a88d7117e 0x1ac1da87390142 0x7c0af014e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,153937533927429),(1,126038338654803130382508082),(2,229256563482677),(3,35227118051458793230670032896916938802),(5,30830375736082308503060484),(6,2089050),(7,76473192126218579706110072),(8,14093884491596361850967),(9,13825851550),(10,1139539913106489500),(11,9445705861470262509726),(12,734173611150237787),(13,878288799226093659),(15,6491123774564556857594492190171161),(16,70729097265500169579045018),(17,36875853429412245696602134),(18,4686035974915774267396),(19,2064508),(20,93090424367598141247356948),(21,14362566807),(22,2064507),(23,201765618565150),(24,15385134050510079713299),(25,1148547113099444393),(26,145140367032329),(27,1787965339641208836),(28,12765628835850292469837),(29,140204713009383),(30,1148556459149582519),(31,60150000970799032473778193407108415506),(32,15436021873),(33,140204713017525),(34,230),(35,1638537),(36,1058472920119468215),(37,1450155),(38,12416614568),(39,168),(40,13422755943),(41,11437445227251558137903),(42,3383639),(43,3449175),(44,1491001),(45,1842014031989407748),(46,4340745177067944019059958677725234),(47,9298212921440498843690),(48,309519165923766793322745184324),(49,15436021862),(50,1523770),(51,11363464596172608692259),(53,139102516584505),(54,69823325224483184006471829),(55,13691617436),(56,983064),(57,12080578612),(58,14228062292),(59,140204712607802),(60,145657137991884338798340874955976585134084),(61,222656339492894),(62,1058472920119435445),(63,1711436586065502237),(64,945889557857630063078484361247),(65,959373385405841557),(66,8781690629910171009161),(67,990907380299677786),(71,1144045709810909342),(72,113945944534685603877838852),(73,12080996517),(74,14362280022),(75,9371792768990681841823),(76,7464758664006427665798456781897776),(77,13422755912),(78,77077802691061421352493225),(79,16912449656),(80,983152),(81,1148544913002389682),(82,948298946794716055240719163445),(83,12214796342),(84,225331383500390860229234073619),(85,12416630964),(86,5977456734395329323099),(87,15704457322),(88,140204712616119),(89,983045),(90,64685316749181261339574438),(91,11275272232),(92,17249059068),(93,12416630952),(95,959382182841122972),(96,26297272829386277838282760),(97,8670987645270283952290),(98,117653717458969),(99,1490998),(102,14020088513050473832525),(103,824250549083619368),(104,1474612),(105,8117540287063193477299),(107,1144016572014461048),(108,14228349077),(109,14363033689),(112,4746608772218712112815189873090613),(113,103367843446410118131081241),(117,297131906443057227474093228055),(118,312053620205933469709341207394071547440994594499166252),(119,968380583385489559),(120,968380584794800279),(122,1884280),(123,8523359636839957029022),(124,98964436090941),(125,139650191523903),(126,115759148657043127266877469),(127,927846539149631608),(128,1376368),(129,1040434880298000553),(130,140204713033911),(131,1785062519713513823463338049437704),(132,127007821570137),(133,1720444884831944759),(135,579422437054183623254145671258),(138,14362935385),(139,215509514051639),(140,200),(141,102814874558554),(142,1135028614817284268),(143,76775497467204114939461799),(144,102815008776282),(145,873801142919979098),(146,15704457315),(147,14295916706),(148,38388006945221697059070014),(149,1040455771555815575),(150,36270652577777240387076114),(151,66498890031615083761967269),(152,1441185969377509405),(153,102266796179507),(154,140754603065531),(155,69823805010983479823114390),(157,6715430092230641336468),(158,1720444882952634427),(159,8523301086746266378376),(160,999914579554418778),(161,999920077112557658),(163,1153043564894748830),(165,1736788),(166,14227996761),(168,8117540287063461896354),(169,1297054836503805975),(170,1040449724912836771),(171,11602063207600238939656054842372175021823379079172),(173,1139528917520589001),(177,1765480880501809182),(179,8671010159420666831006),(180,999916229023572128),(182,1148557007697649813),(183,13355929156956256428111),(185,1058472920455176358),(187,127008023158991),(188,1153040265285984415),(189,1071983719337189542),(190,842272647731691668),(192,140754602877103),(193,1297054836638056472),(195,10805821596),(199,3136257265096450080786),(200,4685968440714922221590),(203,563009331009085466),(204,210015244476447),(205,14353287334229856444462),(206,2080894),(208,208915598811189),(209,14295916634),(210,208922913775675),(211,14430134362),(213,14161297498),(214,8117540287063193460898),(216,8744810637167464710316),(217,129206375243866),(219,9335092935627575304361),(220,8818471518719916187814),(224,8523418196279832281269),(225,129206240960602),(226,122609976598618),(227,591803649728849601438074339491),(228,129206509461594),(229,14647012061241271402500),(230,2474696635399476135211050985734169),(231,14832803930),(233,1071986469458370723),(234,9335025395928023793826),(235,10847144907794660253730),(236,14832738394),(237,959382731456176297),(239,16980353114),(240,264946674236677399775751061508),(242,14832468058),(243,14967038042),(245,14966972506),(246,38386752476550491560927257),(247,9408911461311208661179),(248,17046683768),(250,14966579290),(251,1387139475112828948),(252,11363577186163293044765),(253,12483231802),(254,122609976205402),(255,112713566543962),(256,626462042078207943518463369306),(257,121510330343514),(258,9445872498505302843564),(259,121510330736730),(260,628929761796811337279447785608),(262,999920077649428570),(263,1022438076189417620),(264,999920077649821786),(266,2474696635399291667772513181933599),(267,1053955576127045723),(268,131405465510039),(270,9298014799895232659605),(271,1040456322788008085),(272,927853687049044059),(275,1855551773201621045),(276,8671010164919097745577),(279,35727302755263101297367926099175260311),(280,264948790115188213748553130004),(281,38884259772932675980407045087253954598),(283,102262634946613),(284,1342130966160039973),(285,140204712976574),(286,15704457325),(287,126941897095514827610562564),(288,8117513259417108389978),(289,76472380365899293970047154),(290,76775423468534994893578399),(291,999920077648904267),(292,77078319213354046896644147),(293,855786745484386458),(295,14362288217),(296,76775423662211219682869417),(297,1139540462862434491),(300,1139532765072736346),(302,990907377077968986),(303,1139540460647653466),(304,67103500501866938325287002),(307,117661972242521),(308,1148557007630483639),(309,71939794188743395593388122),(310,11437481256048577101871),(311,13422755953),(312,130857387237539),(313,37783433354953788773539890),(314,64382458077957500022628501),(315,1139511323186798761),(316,122060220833993),(317,8523355144236721316035),(318,76473192139746422965239980),(320,9408879927317589729449),(321,1148544913002635465),(322,9482617362916477927514),(323,76171108344370895294890181),(324,9482617362916478189658),(326,252559716987521837669936152580),(327,1040449174016286883),(328,11275272249),(330,1148528418180473001),(341,991289),(344,13020602547),(348,1040442027123564713),(349,13020651699),(351,1148544913002610889),(362,1040453574143320233),(363,581901641235950890175106957470),(371,1697926884614660158),(373,314473646274547786197221392422),(375,1139539363350618269),(376,1148557007496110261),(379,124258908389557),(387,118211393167510),(391,1860053721816719395),(392,11437526295343385714710),(395,12483256378),(399,140754603065559),(402,9408879919618994905257),(403,1040449725718405143),(405,1153060608600088757),(407,1139540462862295221),(418,1040449725718405270),(419,1058472919515340958),(420,14093884496544566796367),(442,534977052211652088029986547080335158640644),(445,98966516719765),(447,15385134055457680711715),(448,117112149319766),(467,14130777971495765762101),(480,945879886451073128450752921647),(481,945879886451073128450752921631),(487,140201558532279),(496,4686036005156035461182),(501,2535603290470657555105912925380658),(511,127008761307339),(522,11953868503918762827842),(534,12027736546106405347394),(539,69823804916390844010143910),(543,127008090284227),(545,589330491430631061169829544090),(546,1153061706232447158),(553,3514649),(554,8523413686083738976393),(555,71334740848004541286244489),(556,128651384258671),(559,8523301090044801261718),(578,139102651064468),(581,102263105216633),(599,12618072894360322195535),(625,7748194942241286634894014892326942),(628,1148547663124029642),(632,1783477685348655150),(633,8670987645269411512482),(661,1153061707843100859),(663,1396233544443756603),(665,69823804983961882663174342),(678,972894631594729629),(692,14094150241908870299758),(701,12765709898993914953754),(709,23576857594774246886965252),(722,77380661294731738014695575),(724,1747438439814627332),(733,1058472919918264490),(737,1769956437951479812),(739,118211795386461),(744,1823999633479925764),(746,213860246470686),(748,217708537167902),(749,215509513912350),(751,3505286745255513014302),(752,11363757346091306352665),(766,140204713009335),(767,140202699579566),(768,972895731106373791),(769,1787965338231652356),(778,216060678782980),(783,117579473290159948114051094),(793,3136257270044453732370),(803,1751970081485447198),(820,139650460467263),(825,264946674236686412472698241028),(831,1135009372893061174),(834,1040449725584162985),(838,14094348402491497857118),(856,14315236411082597957636),(858,1711496509650845788),(862,8523341629039725543619),(865,208915733127213),(868,16913375466),(882,8707854111820677202121),(890,140203773485214),(895,8523368657784113799318),(898,4686036004055584063548),(904,14967038126),(905,15704998011),(938,1153060608532717725),(942,13355992210650044391498),(946,1040449725718405215),(963,846844683308116623263590178841),(967,93696436884974090198638617),(971,215427258796989490610053750803),(972,98966986522773),(974,7748648061243099940566988172492855),(976,3547457),(979,3252489),(985,1909593318791725106),(987,127008827957397),(989,1860053722890649650),(990,1896082519909613618),(991,1720444882751512631),(992,1927607717301207090),(995,14905428604010761609250),(996,127007687352483),(1006,1071983720075288739),(1020,12080586804),(1025,3514715),(1026,959382727630176315),(1027,1040432131384615062),(1029,3383643),(1032,3449141),(1034,36573252940546272940818452),(1037,3449143),(1041,3416379),(1043,3416411),(1050,1878068121400131634),(1055,3252551),(1056,1396163717200535577),(1061,14094366414690984083550),(1062,3449173),(1063,14362288214),(1066,1720444884832100399),(1069,1720444884831887391),(1071,1693419986183716889),(1074,8117540287059636199510),(1075,140204712829116),(1078,115461787683056913834795062),(1079,302086991515232160715303698454),(1081,14020088513048997175325),(1083,3449189),(1087,3416427),(1088,3481963),(1089,17114587310),(1090,124259244089522),(1092,3481969),(1093,8523413694331284504774),(1094,118211795869897),(1099,4685882870672667426838),(1103,1387141674270367780),(1105,1040453574143320214),(1109,210015244632123),(1111,1387177408398270500),(1116,465523227511552004791115300514372415275012),(1126,9335124487216131694765),(1131,572019282264277054),(1132,1139529467276443796),(1134,1062978720179380399),(1136,140204712829101),(1138,1720444882751512638),(1148,9298230999068712730826),(1156,1139513522209980564),(1158,1711496509650845756),(1172,1144045712696787135),(1179,129206912049330),(1183,129206710608035),(1185,12618144953603694714902),(1187,1720444882952609847),(1189,15704498285),(1191,14094150241908870299742),(1193,1400689309208207422),(1201,38387859308217061452742711),(1205,103367622112505030739681305),(1207,12215083159),(1210,13356212893629056663659),(1330,6936795524714514554937),(1332,1071985916682657955),(1335,8523413693780588945577),(1347,1040453574143393993),(1348,1711436586065690677),(1351,131407411994782),(1352,139104127639708),(1355,3383607),(1356,3088695),(1362,1720444884831821886),(1369,129208120131762),(1378,1040455773703422110),(1382,140754468577483),(1385,14020669548878781431934),(1387,117655865262169),(1389,13355992210650044391466),(1390,1071985917487964323),(1391,1040435979809480854),(1392,1342104578082299938),(1393,14130485216627453763609),(1396,1058449279075770522),(1402,1040445327000658083),(1407,3252519),(1409,1396149973036736534),(1411,11437553330685045260313),(1412,140201558532283),(1415,3383679),(1419,7933050314582723428508),(1421,3416445),(1422,76773726363573865208463530),(1425,3416405),(1435,36573400640615597048528916),(1439,139651869827258),(1441,9335106464569808617644),(1444,210015244501051),(1445,3121529),(1450,1071983718196240547),(1452,3416373),(1460,14430134434),(1471,855787295844245658),(1473,3449209),(1474,1144036913717887150),(1489,1076488969238724799),(1490,1071983720075288745),(1491,846779546430947482),(1495,124258908332215),(1513,1720444882751512635),(1518,1040453574143418569),(1528,1720444884026744894),(1529,206720400826456),(1531,12618253038345417015366),(1534,842274297670394025),(1535,11363464597822077575204),(1537,140204713017564),(1539,128657827389637),(1541,115461086585174478713471070),(1546,1720444884026581023),(1550,1053944575775555645),(1551,12617996332616766644249),(1553,16980353196),(1554,139103053717676),(1557,14093884496542821703711),(1560,15906717853),(1562,8523251547150365376681),(1563,12215287865),(1574,37783433413506081285963832),(1579,1071985919434350793),(1584,12618144953603694714950),(1587,71637488735172821102379162),(1589,1004406083547447455),(1601,8523251548799699968169),(1603,1720444885033402430),(1604,1711437685778645045),(1610,1720444884228071486),(1623,1148547113099649225),(1625,990910129817362633),(1628,11437553315291949621270),(1629,7010587004609316020374),(1639,14093884491596093153335),(1662,102265051635863),(1664,1860045475479511093),(1669,1711436586065240109),(1670,102262970884154),(1672,1153060608667197621),(1676,12080865429),(1677,11806425144722022850592),(1685,71939757254711858424995998),(1691,1878068120326152227),(1697,1153042465383121052),(1699,990910129817329860),(1700,12544200351321898524740),(1701,8117526774614708355227),(1702,13624737989),(1704,860289795624386711),(1706,12544177830023884349465),(1707,102762052371028396944760900),(1712,11806479191216153337904),(1718,8744752085973725454484),(1725,8744603470484557111450),(1733,9445872493556225515707),(1736,139101912670389),(1742,1715938534814793778),(1749,36876702051712625482858546),(1756,1693419986183954488),(1757,129208119845033),(1760,309521886043610281603397730324),(1762,1720444884026613847),(1764,1071983718196175017),(1776,1638521),(1782,112162871140533),(1784,1139515171880214698),(1787,102266796671027),(1789,4685914397519326462002),(1796,1720444884228071483),(1799,12214804537),(1800,208915598770235),(1801,572025879401316411),(1804,4686036005155968368732),(1806,227057674862651),(1810,572025879535648827),(1812,4686036004055584309303),(1814,127007485927587),(1817,208915598811195),(1819,15385134055457680744503),(1822,14020097521898660520021),(1827,963880284776161431),(1833,140754468823221),(1838,14832804012),(1846,1135028614817333413),(1847,38387859294705713016143897),(1863,139101912670395),(1864,7859263338287885222045),(1866,9335002860335821774996),(1867,140204713017557),(1872,140204712845502),(1884,828761849185075261),(1887,1040435979809628329),(1892,8523418197381021769911),(1920,117661972168787),(1921,1711470121371697260),(1925,17046683769),(1928,16913350765),(1940,12483239994),(1943,70729023208277106410512445),(1947,113812272791734),(1953,846779546229661850),(1957,918837140468826260),(1962,824258248953856148),(1972,8707723493685574607012),(1975,1053944575909773375),(1996,106663500767381),(2002,846777347407683748),(2006,106663500800151),(2009,9445732885817342541973),(2025,139650191458367),(2028,8338770589565932830883),(2029,8523323606392395554974),(2052,124258908299445),(2061,70729097265500169176367258),(2068,14094366441079263150142),(2076,1058458075168858268),(2082,1873567271357341758),(2085,842274297536159913),(2087,11806461176817845182512),(2091,116559172567189),(2097,71032730672951778725888163),(2109,1711470121371779164),(2114,98963563192379),(2115,846777347407716521),(2116,38387010726461174886883353),(2138,14130485216077697949721),(2141,102762089264516544363667485),(2145,130307833028780),(2157,11437553313642615029782),(2159,16913375389),(2165,7896062248094149165211)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2476082 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252086c5a50a6d 0x1c46a18555039a 0x4cc24d83ad0e7e 0x1df403b82ef1b22) (w 0x170474b886705e2 0x49400781f1001a 0x3e053806b015e 0x145c3058d4d0421)) (q (w 0x39444b81a311b2 0x17042428095018a 0x1ae04d877d03e2 0x13942aa893f02a1) (w 0x68c0d9824082bf 0x25406280e5112e 0x541cb8d9102be 0x29c04d806b01aa))) (q (q (w 0x1df407d81f10b82 0x1ae038800f0656 0xb8c16f81bb0175 0xac400a80d50177) (w 0x254c58340c5803a 0x7ec05f88050346 0xe5c1ce839f0266 0x1ac2b081ad018a)) (q (w 0x7c42e080a700e2 0x3c195877d01f6 0x1ae0a8806e801f 0x406c122801b0401) (w 0x3e940dd82df04ea 0x219c156833104ee 0x3160dd8fa48037 0x15840d6867d016e)))) (q (q (q (w 0x13a0afc0a10232 0x2fc28c82d903b6 0xe7c08c85610836 0x3c0af8d91073a) (w 0xe74843804e82bf 0x3e007815f184a 0x57e16f8331009d 0x278451683b51929)) (q (w 0x174c42541659456 0x14bc4fe417f8e76 0x3dbc00889fc8403 0x9162e988e51692) (w 0x28ac5168e0913e9 0x6fc09d4245848a 0x4ee17181bd05c6 0x2c740468fdb0089))) (q (q (w 0xac40de8223012e 0x5fc0ce408d803a 0xe045f9889b161e 0x35404680bf0346) (w 0x93c08c8561035a 0x13a046c00f0b82 0x6e06a808d0036 0x68c120810f0a1d)) (q (w 0x25e33c8200811b 0x914087c8bf1036 0x3c00d808d1e16 0x6e08c85c10ac2) (w 0x6b400d80c5009d 0x6e08c85c10ac2 0x222a046c17f02c9 0x155c2728439043e))))) (q (q (q (q (w 0x6e00d8119008a 0x146474a841b1685 0x17042b081ad0a26 0x21c603820c818b) (w 0x46400d80c4837b 0x2ec093401b90ce 0xab40af40bb8e3a 0x57e57a85ba818b)) (q (w 0x53c015817115bd 0x57c1108167030a 0x57e5598044829f 0x2ec28b84170562) (w 0x6c00a80d50232 0x6c00a80d5018a 0x127c688401b8b82 0x68c2e48517050a))) (q (q (w 0x22c0c381688177 0x1d4425182170972 0x5440d18d43003a 0x106c2b080bf099a) (w 0x36442e4839f073a 0x280c4208a32818b 0x59e062811881ab 0x87c38f41718036)) (q (w 0x6cc12080ba830b 0x36442e483970346 0x269c06a89ee8177 0x67408788e481ab) (w 0x4640ad80bf0702 0xe7c1ce800f0176 0x6c1cb86691b22 0xcac0b3400f82e2)))) (q (q (q (w 0x3e007801b0efa 0x28b415086270399 0x27f452589a113d2 0x239451640bb8e26) (w 0xebc4fe410f94ae 0x2f4c4d3416794ae 0x47a0b8c9991326 0xb6405a81e9033e)) (q (w 0x146438c89370d8a 0x158405f80c502a2 0xe7408c815b0836 0x6c6c885c9073e) (w 0x13a00dc00f055a 0x6c08c80c5852a 0x3464106400f801e 0x68c2e0848503ce))) (q (q (w 0x362c6a580868037 0x17047478289159a 0x6f428b411f8346 0x236468c81bc82a3) (w 0x61e2e081a30a1e 0x3c2a0cfc24f17e5 0x67c44d8b0f011a 0x4642b0800f030e)) (q (w 0x47c15d8f42811b 0x6f6245894e823f 0x7d4009811f01aa 0x21c10681c90b9e) (w 0x143c46c84171a32 0x15842e0800f0346 0x2a5c587808d0232 0x2ba403481d4823f)))))) (q (q (q (q (q (w 0x1e640ea41c9802a 0x34640e481490732 0x49c2e98c0a8293 0x1cec0a4851310ca) (w 0x4642b085c1012e 0x47c54b8b0f011a 0x674007819f1136 0x9f46bd8758811b)) (q (w 0x40a204bce8f0576 0x421208fc84b0eca 0x22fc40882cb0cf2 0x37dc3348065023e) (w 0x3c2c068873b012e 0x105c0ad84e5186e 0x9e20e4c00f1a8e 0xc420dec1bd0b9e))) (q (q (w 0x3440638045064e 0x6f40ce41cd9036 0x52433481cd117e 0x6c05e8d190392) (w 0x3c2e0808d090a 0xb2a046c1190ac2 0x236405e8149046e 0x325447280af0346)) (q (w 0x206440d8b59117e 0x1c42b085c1160e 0x1920dec0730532 0x139404b811f216a) (w 0x1966a3841702b6 0x333c2e78bdd00c5 0x7ec1b98ae3129e 0x346439d80650292)))) (q (q (q (w 0x6f404a84850036 0x7c403880a100e6 0x170404680a701f6 0x4642b0800f186e) (w 0x19601d80448037 0x186c2f986f51a55 0x1bc3668221028a 0x7420d8d8b088a)) (q (w 0x7540b68519041e 0x219c00681190ac2 0x1df42e08c0311c2 0x3534043401b8036) (w 0xebc4fa40878a2e 0x2362458dc50ec2 0x1b442128b550d19 0x122c0468c610ba6))) (q (q (w 0x52468c8096811b 0x236428784170836 0x61a04bc5c10ac2 0x1c8a08fc00f02be) (w 0x5160688323049e 0x57c12288bf1706 0x34c785800f023e 0x46404b85c10ac2)) (q (w 0x1d8a08fc00f0036 0x203458788e504ba 0x1c468c83210596 0xdcc1d78073017a) (w 0x1cc04a829b0e7a 0x25c08f81fb03e2 0x4642b0800f11b2 0xf1407b40978b82))))) (q (q (q (q (w 0x2d402682510112 0x11400e871903d2 0x1cec2e98c0b009b 0x3c2c0a2889b161e) (w 0x4642b080d3001e 0x49c0d185c10036 0x3c2a044c0970702 0x1540b8854b011a)) (q (w 0x6c0a2889b161e 0xe0400781270346 0x102044c089012e 0x106c7478015029e) (w 0x1340a4822d0a32 0x6c08c856101a6 0x49c00e81a30b82 0x224050800f012e))) (q (q (w 0x1ff414582388083 0x180c164834f07ca 0x18a440888230f42 0x22fc45e88c50c4e) (w 0xebc5a480a91bf6 0x1040fd829b06e6 0x49c0c480710642 0x3c03980a10166)) (q (w 0x68c0f885d30e76 0x1060448095012e 0x2d52026c3450089 0x10e40aa863b038e) (w 0xdec0788069008a 0x34c20b8013009a 0x17042878119111a 0x15542728601001e)))) (q (q (q (w 0x10602084850036 0x238460185fd0361 0x6c02088670162 0x1c2007c00f0b82) (w 0x70c13d401b8642 0x27f46808a4a8083 0x1a61a28118809b 0x982044c29d0395)) (q (w 0x364633408d8356 0x38c0384097a0ae 0x77c0d382108153 0x2d623280b183ce) (w 0x962017c02f0dd9 0x46c57440d395ba 0x70c747806f011a 0x34e0ef80d30366))) (q (q (w 0x9aa06cc61502c5 0x2d2418b40e39522 0x355a07bc5dd10b6 0xc5a08fc4d50826) (w 0x1a5c12941498e7a 0x4c09081430366 0x34a0a7c6f30de2 0x77c31b814f119a)) (q (w 0x53c0fa801282b7 0x90a0a7c6f30de2 0x70c15d415f856a 0x46c1158f430d56) (w 0x233407180130736 0x56c0a781f503d6 0x1af2071c63703be 0x5fc091849f0356))))))) (q (q (q (q (q (q (w 0x6ec03790c302ca 0x242409d8b0f0042 0x6dc0cf80971136 0x30c41cb82af001e) (w 0x867858119009e 0x394018800b0a4d 0x36c0388195014e 0x1ef443f8adb036e)) (q (w 0x22fc45e80b700ae 0x113464a867d11ae 0x2bc39c80b30ca2 0xc604a807509a6) (w 0xc41d5824301f5 0x7c40508459024a 0xabc08c800f0042 0x135406d8b368043))) (q (q (w 0x24240a58a65017a 0xabc00781bf036e 0x3b2018c04f072e 0x21fc01c8adb0426) (w 0x442e988bd104e 0x116409280950e72 0x2bc0f880a100ea 0x166461182350062)) (q (w 0x3c010832f04be 0x460228397055e 0xb0c3198809003d 0x103401481f70112) (w 0x1e844d08d550192 0x229c14f8b2316b2 0xc8c3918dab113a 0x1ce42a1862703e6)))) (q (q (q (w 0x292c50f810113a6 0x7e42786791206 0x10b443740219e16 0x117c41f808901ba) (w 0x21541a483ab0bb2 0x1ce4328844d192a 0xd406481068063 0xc2c06e8071081a)) (q (w 0x320c22f80310f4a 0x30541d580fb0baa 0x113464a88550692 0x7c439c80a10166) (w 0xa2018c0b709a6 0x3241908d550c9a 0xa6426881100e2 0xa445f80db0061))) (q (q (w 0x49404a80730cfa 0x7c4050807508b2 0x4640228021015e 0xdba008c011001e) (w 0x3eb4078827f011e 0x10fc37f8dc90576 0xb540aa85ef0e22 0x13c010c4390ab6)) (q (w 0x4608c8011008a 0x33f42e781df0419 0x4f41228719073e 0x2c3c5d28103100e) (w 0x36e4150889b13d2 0x3c50f87131b56 0x2682018c9fd145a 0x1b4470e4039865a))))) (q (q (q (q (w 0xe46dc80311136 0x27f40b38627009e 0x3c5258a1f145a 0x2fda018c6790022) (w 0xaa4403800b01b6 0x15c3de8133054e 0x235c33e88bf016e 0x7ec26983af1156)) (q (w 0x1d422c8125012a 0xc405980af0142 0x464226800f0ca2 0x67402280110e26) (w 0x22ac26983a68017 0x49404a807303f6 0x67400f807508b2 0x2e008800f0016))) (q (q (w 0x534078896313d1 0xe44fe86ff0b9e 0x10fc21c82d502aa 0x156c022804f0cf2) (w 0x372438882d4803f 0x7c78540318872 0xc459f8928803f 0x69c54340899d7e)) (q (w 0x173c0998006811f 0x11416a80890162 0x235c33e8465016e 0x49422c80a1015e) (w 0x7c0f881fb075e 0x3c08c80110016 0x235c07080b4800f 0x7ec0038073075e)))) (q (q (q (w 0x7c40508459024a 0x44005801f015e 0x43a003c119001e 0x1944071802f076e) (w 0x7ac009400b8d16 0x46c0698f4318d6 0x77c12f80150d8e 0x36e2008c397055e)) (q (w 0x6dc01c8fd305ce 0x1b440088045009e 0x3c5168a1f000e 0x1a6408d8ba68113) (w 0x77c12f8011002a 0xe46dc4011872e 0x371445f8b83002b 0x287c00380890022))) (q (q (w 0x2a044ca2d001e 0x12bc02280e30332 0x1c8c44d8055161e 0x112005ca2d0a86) (w 0x2c04bcdc501c6 0xc8c391889b161e 0x3c042a1808913a6 0x1c0078a1f145a)) (q (w 0x226007814a8017 0x21b2005c6790015 0x1d841d583b502be 0x13a058c0110e76) (w 0x239407d80b5974a 0x29a069c0630c6e 0x6dc06d80710f0e 0x174c0078095009e)))))) (q (q (q (q (q (w 0x22fc02b881b01c3 0x1b6c03180e301a6 0x2c04a86d10142 0xa403940ed800e) (w 0x34c45f80ed0203 0x1b4436d806301c6 0x1d404a80a1000e 0x42069c00f0016)) (q (w 0x15c022809501c2 0x1c05888bf1036 0x46069800f0016 0x63a04bc097000d) (w 0x3246aa80df03ee 0x36c038894301fa 0x15c408884d00ea 0x2542e9873b117e))) (q (q (w 0x38c39d8d370036 0x3c03a84d3000e 0x4404b88bd00e6 0x2e005809501a6) (w 0x25426980db0151 0x2c022401180ea 0xa8454b83c08017 0x1c8c4f484e31136)) (q (w 0xe45d289fd02ce 0x52c02786790a86 0x524345800f01ee 0x1c31b86510da2) (w 0x52c33c80148073 0xe400ac8bf1706 0x114005884f001e 0x544558f288073)))) (q (q (q (w 0x2c01c800f109e 0xe631480ea802b 0x2a5c18787bb21b6 0x25e053813303f6) (w 0x35c03e87dd0355 0x1c0318637174a 0x30430a908880fb 0xdd401a81830826)) (q (w 0x19f438483e90262 0x1f40538097105a 0x2cc0a48119089a 0x1b44007807509a6) (w 0x58c1d788e50db6 0x1f8c2ec87a703f6 0x1b7c36e80f70baa 0x2e9414840358142))) (q (q (w 0x1b4401a807d80b2 0x28436d80630c6e 0x18ac01c4035800e 0x4cc05387bd21b6) (w 0x1d426980b51036 0x1f431b8095001e 0x18c31b8035117e 0x1b4436d86dd0dbe)) (q (w 0x2840058149000e 0x54a01ac015012a 0xe61458d1b0262 0x1f9401c867d0519) (w 0x189431480e90c2a 0x1ef486d8b070326 0x2cc09980a705d6 0x1e8445f881b075e))))) (q (q (q (q (w 0xe60fd88ab118a 0x149c06e88070201 0x78c33080db084a 0x25403a84d30c6e) (w 0x22ac45f804500ae 0x5240038039009e 0x254007807509a6 0x28400581fb006a)) (q (w 0x78c21b400b802a 0x13c02280158c6e 0x464005830b00b2 0x14ca005c19d000e) (w 0x10e431b82290d0a 0xd62ad8045009e 0x1e08c80070016 0x2e09081f50419))) (q (q (w 0xe626a859f2175 0x36a03ec263209d 0x3ec5f84097801e 0x2c631b80b48153) (w 0x2b205acc1f00e1 0x37c45d383cd0032 0x1d5c611824d1ada 0x1df40068397055e)) (q (w 0x38dc4f440ad8086 0x1c8c44e86791496 0x1dc70784d50e26 0x2243be8755015a) (w 0x378203bc007001a 0x1be41e74089818a 0x1da060c1050476 0x1df472980070112)))) (q (q (q (w 0x3c1334077800e 0x95458b408980ee 0x1d54102810d04ae 0x1c3be80430bda) (w 0x10e04480770a7e 0x10c03bc77d1ca5 0x21040384043800e 0x7ec41a88190113)) (q (w 0x1d540568133014e 0x3439f84d50efa 0x1c03b80af024a 0x254021800f00ea) (w 0x30402240d38086 0x34e00380d30183 0x2e8c06bc8a30231 0x3a842f684451aa2))) (q (q (w 0x2b4069831f0302 0x1c03b877d0eaa 0x5c2ad805080ef 0x9a41e88063096a) (w 0x60403b82ad0146 0x1c3be8ea1063e 0x406a00bc04301a6 0x10e4b78f9902fa)) (q (w 0x1463be852b0475 0xc8c00686790175 0x5c11d83ab01a2 0xee003803b00a2) (w 0x17b418f821901ad 0x3cdc3be803b00ef 0xee00380510476 0x8641e988a302f1)))))))) (q (q (q (q (q (q (q (w 0x28e2f6831f0302 0x1c060803b0089 0x9b4257858a8077 0x2ffc033803f036a) (w 0x203444080cb023e 0x8c440c88571092 0x20d43dd87b3042a 0x2cc04a82330f2e)) (q (w 0x494053829909aa 0x1dc0fd80af0e7e 0x11141d581fb06e6 0x1df4068823b00a2) (w 0x1c006800f00ea 0xfe01d8017186e 0x19e0da8383113d 0xbb42be81d103c1))) (q (q (w 0x45c0ac80e702c2 0x16a42e1861f0baa 0xe408f816f00ce 0x2034401888100a6) (w 0x1f043d988191092 0xfc03180030f76 0x3c03a84d50166 0x3440538299186e)) (q (w 0x1cfc092823d002e 0x1c006803b015e 0x147c27f80788073 0x2cc04a80230462) (w 0x1cfc053829909aa 0xeac0fd80a306e6 0x3411d8051088a 0x1d4003877d01a2)))) (q (q (q (w 0x14fc00b8c37001e 0x19cc07381e08047 0x2da458186910312 0xc7c08683ab0da2) (w 0x19c04b85ed1d42 0x2034440805303f2 0xc3dd87b31032 0xe429f802300c6)) (q (w 0x8f405781250e7e 0x1d426a80b30efa 0xa6461b800d001e 0x5c068803b014e) (w 0x3040038065000e 0x1bbc0584003800e 0x3e01a8118800f 0x50200bc1a30081))) (q (q (w 0xd1c4b780ef0386 0x69c0aa8637026e 0xd627281848047 0x8c21c81fd1589) (w 0xc01640238c6e 0xe60f3808e805b 0xee10881c30119 0x154587808102ad)) (q (w 0xfe01687231136 0x106001829b0491 0x2052013c003004d 0x5340648c4d0c96) (w 0xe1c01686791342 0x52c0688323004e 0xc0d0809e80a3 0x1784326850680a7))))) (q (q (q (q (w 0x1c42ce84d50192 0xc408884d013e 0xe4014809480c7 0x1cc02988b300c6) (w 0x144050811900ea 0x49402087ba8053 0xa407a4041805a 0xedc643402980a2)) (q (w 0x1460cc819b0c8e 0x3182029c00314a9 0x3cc2568a2d15ae 0x175c18480130ebe) (w 0x176c0f182b5094a 0xedc7e988dd0b86 0x243435686c10756 0xe1c644823f0332))) (q (q (w 0x342c439890313fa 0x145878055005a 0x227444d8b831636 0x18e029804f0ff2) (w 0x3e642e785c71c31 0x2f741a28a4b0da2 0x3c018843f02aa 0x14fc0148119028a)) (q (w 0x18c029804f0e46 0x2b5c626400f94ae 0x29543fc83871e22 0xba031c003005a) (w 0x2a94417885b00fa 0x59c00280a51156 0xc0168a5513fa 0x140058346800b)))) (q (q (q (w 0xe451680630d16 0x13c0d187f90ca2 0x464014800f039e 0x174c4b5400594ae) (w 0x1633c8004801f 0x5ac21981690441 0xffc019865d1106 0x18dc3778dbb068e)) (q (w 0x34356894b09d2 0x27f40268226805f 0xa646ce8a88809b 0x189c026803d13d2) (w 0xf6001802d1496 0x10cc0b4822111f1 0x1974441808b02d6 0x1bbc6dd83470066))) (q (q (w 0x28b426d803d0c6e 0xa408c802f0506 0x14c00280d1001a 0xca002c003009e) (w 0x12017c347079a 0x1a42002c0450cf2 0xb43a34033805a 0x13600186c8807b)) (q (w 0x27a029c02d15b5 0xb42bb40638006 0x19e00180b880cb 0x42a03bc02d0ec1) (w 0xb46154079805a 0x20601687ba80fb 0x2a92045c02d0f79 0xb4626408f805a)))))) (q (q (q (q (q (w 0x27e01683c2812f 0x1d72051c02d1b81 0xb403f40a5805a 0x2b6016890c80ff) (w 0x212a058c00315a5 0xb483d40b9805a 0x30601680cc8177 0x19fa064c02d0ad1)) (q (w 0xc14340cb8006 0x3460168854819b 0x39b2069c02d10b5 0xb41e040d78006) (w 0x37e01686b481b7 0x437a070c02d07d5 0xc10e40e38006 0x3a6016834881cf))) (q (q (w 0x472076c02d06fd 0xc02f40f58006 0x176016805c8007 0x192016c02d04e5) (w 0x81c037405f82ba 0x168401e40658406 0x91a07bc6b10b52 0x21fc01e80330b32)) (q (w 0x32ec5b440339636 0xad430080f3078e 0x3f60c581d681e7 0x27a2080c5c302c5) (w 0x41651689a1001e 0x22b2002c3230009 0x1c246b040818102 0x1600287f8820f)))) (q (q (q (w 0x13c08c8ec914dd 0xa2085c0450052 0x2c0c06e804500d2 0x29c07d823f1036) (w 0x1cc05980630216 0x3892034c75b000a 0x1e8435c83af020e 0x1cc03181a1116e)) (q (w 0x82a083c0050142 0x24c107851908aa 0xdbc12580f50096 0xa407390eb06d2) (w 0x51a049c0450572 0xf1c47281eb0996 0x33c04983ab01fe 0x1d6c03380450ca2))) (q (q (w 0x2c3c0148561012a 0x1cc03181a1115a 0x22ba049c0050142 0x24c053802501fa) (w 0x176457f810703f6 0x2c3c06980e901a2 0x13c45988ad1022 0x194408c867d0342)) (q (w 0x1cc0598063008a 0x1403480950142 0x136c0038040804b 0x7c4006810b012a) (w 0x6844568045004a 0x14050807300c6 0x182c3038518800f 0x1742b7808a80d3))))) (q (q (q (q (w 0x65c08c86430502 0x940f8800d008a 0x2dc35c80290532 0x22cc40888af0cfa) (w 0x29c03980a10342 0x24e0028063000e 0x14d432d80ab0371 0x15542f6817703de)) (q (w 0x7c402284e50506 0x2dc0148007004a 0x24c0fd80a10cfa 0xa2c07540ab800a) (w 0x2c241f28b03094a 0x4d403487790756 0x1bbc01780cd0c52 0x136c020808b0c6e))) (q (q (w 0x24c0fd80ab012a 0x206c3d088af035e 0x22b445b80bd1022 0x68405180b71166) (w 0x3e401486b90cfa 0x7c400680a100c6 0x29c14c8045004a 0x6c0028073000e)) (q (w 0x32ca002c00500e6 0x39740354007840e 0x6e00281bf0376 0x36c047809f0bbd) (w 0xa845878a97128e 0x15840d640258776 0x944f04029800a 0x217c54c878e804b)))) (q (q (q (w 0x238c04889e88083 0x1a6081800480c7 0x285a035c1090e45 0x167451289f317a6) (w 0x268402089e880e7 0x276c00789f48083 0x343471e400f9326 0x1e74031408b93e6)) (q (w 0x227458d80450116 0x3c2c44d8a97161e 0x154048800e80c7 0x3b24442400f9136) (w 0x102045c005055a 0x13a012c0250cf2 0x31400240418046 0x9c421980c2811f))) (q (q (w 0x1431b86ef0cba 0x10e434282be8123 0x27e2ce814a8127 0x4fc06b8085025d) (w 0x540818b3f1252 0x1b461a8f5503c6 0x13c00282ad0662 0xcc400a406d808a)) (q (w 0x1140278015800a 0x1edc75c8096810b 0x30d440381090256 0x28e00282ad0662) (w 0x1b4042894b009e 0x5c17b406d808a 0x1402281a30c6e 0x155c272888a810b))))))) (q (q (q (q (q (q (w 0x2ae02286370872 0x35473788f3001d 0x2c3c54b8171021e 0x1b4334819f1136) (w 0x102007c0850156 0x1aa020c04500da 0x1b421c804100c6 0x1400780450c6e)) (q (w 0x2a5c01280d48083 0x3434020806d1136 0x18e1338722804b 0x227458d8e111e51) (w 0x94007804100c6 0x1cc007804100c6 0x226c58d8b0f0176 0x3c0208063113a))) (q (q (w 0x206c65c8f28801f 0x2e438288bf0196 0x2f741a285cf01ba 0x252c0368669008a) (w 0x7e00f819d001e 0x2b40648f2f0401 0x2c6c5878a970162 0x7c0cf889d1136)) (q (w 0x314007c06d001e 0x244027401f800a 0x2ea012c00f008a 0x18c44e8b1b013e) (w 0x340228caf004a 0xa0c0224025801e 0x1b444ba4041801e 0x6ec13882b10352)))) (q (q (q (w 0x6b400e863b03ba 0x2b47818599183a 0x227458d887f0176 0x252c022819f0ac2) (w 0x14020801f004a 0x2d2c05d401f809e 0x52c049859d00c6 0x3c006801f009e)) (q (w 0x4024002400f808a 0x3e0078118803f 0xfa012c10514ad 0x1b9c03b403f89a6) (w 0x11c10480f08083 0xcc40f1880702f6 0xa040844047800a 0x3c0134063800a))) (q (q (w 0x141178306801f 0x3e155800e80d7 0x1b63918b4b01bd 0x12028c05101ed) (w 0x6ec00240738662 0x24e0df8004810b 0x1204fc3950009 0xab400240ab855e)) (q (w 0x2ee5bf80048163 0x1205ecded0009 0x201c00240c39d7e 0x3267488004818b) (w 0x12065cf4b0009 0x5f400240cda096 0x3460848004819f 0x12069c54d0009))))) (q (q (q (q (w 0x20c00240d58382 0x35e22180048107 0x1206dc3250009 0x87c00240e78f92) (w 0x3c60d6800481d3 0x1207ac4f30009 0x10c0024035806a 0x2ac0d1871e800b)) (q (w 0x1940d180868087 0x74c07a4087819e 0x3de05586370dde 0x18dc27280e701e9) (w 0x18e4091808681f3 0x2ac021803501ce 0x48c0a8403589ca 0x7c07380e90c72))) (q (q (w 0x18dc021401f8346 0x1cc0ed8048810f 0x18e405e80048093 0x10c0458345000e) (w 0x68c007803501ce 0x35410380bc800b 0x68c039801f175e 0x2140ee9062800f)) (q (w 0x6200fc6370156 0x38c53480d7079a 0x18dc07b86ef01ea 0x144a00cc00d0156) (w 0x68c0e7800b1f66 0xedc020400b801e 0xd9c08d9038806b 0x7fc10840418176)))) (q (q (q (w 0x2ac0204043840e 0x1ac0094041817a 0x35243248e3c80d7 0x2e14106408b8b3a) (w 0x2ee0558f430176 0x287206ac2a30f8d 0x2c3c4778a2500a2 0x16742d183891636)) (q (w 0x1b404b889d1136 0x114068805917e6 0x21c02240519296 0x19e40124087801e) (w 0x960cf889b00aa 0x3c05580f9010e 0x1560228119002a 0x24c3568f691639))) (q (q (w 0xf405e8041044a 0xec2cc81d903ca 0x2ac0d580790b9e 0x11400a800f003e) (w 0x226c587889d1636 0x2c8c58d819d0116 0x3440a58bf3113a 0x11400a80c700aa)) (q (w 0x158400540418232 0x19e452b80b90b9e 0x1c0cf889b161e 0x464022800f000a) (w 0x27c05f400580ce 0x1cc0ed8069019a 0x1e08c8045001e 0x940228021001d)))))) (q (q (q (q (q (w 0x10408c8005000e 0xe401f8a2c800b 0x295c5258389006a 0x2c3c22980010cf2) (w 0x14409c889b114a 0x28c04b806d0e46 0x14068814b0556 0x11408c80411296)) (q (w 0x85c372806e8003 0x39c7168fd90192 0x7431d808503ba 0xf41b885990052) (w 0x67c44e8b1b015a 0x64140894b009a 0x23c022800f001a 0x3a002c1190002))) (q (q (w 0x1b2003c045005e 0x52c2ce80070556 0x11408c800501a2 0x9c0278001001a) (w 0x1aa002c0b30003 0x2ac03980f317fa 0x10c04640078ab6 0xdc405e87050b9e)) (q (w 0x2ea005c0270346 0x68c0f8800b0246 0x692005c00101f6 0x4940fd81330102) (w 0x282007c001004e 0x17c2bd40198002 0x96013859d09aa 0x9a01ac6510089)))) (q (q (q (w 0x1c201cc0190d72 0x38cc459881b160e 0x25405381fb0266 0x402280150046) (w 0x19201fc019004e 0x20c091800b019e 0x402005c045002e 0x1fc36180c100fa)) (q (w 0x1400c88b3117e 0x3541794017804e 0x16403d80e5160e 0x206c02b801100e2) (w 0x7cc36f86dd002e 0x1d40118095014e 0x3ec01f801f0016 0xd401c801503e2))) (q (q (w 0x4602280190002 0xec02b85cf0169 0xf8403b8599117e 0x6ac00580750022) (w 0x25407d803f003e 0xe400a80a70046 0x9c022800103e2 0x407f80c28017)) (q (w 0x2c08c4011808a 0xf640238e468017 0x1cc0ba82d7151e 0x5406280c303c6) (w 0x38200ac0450162 0x384c088811301b2 0x640028e25032e 0x540538133004e))))) (q (q (q (q (w 0x7ec00581f10072 0x4a404a40158002 0x441d5807502e6 0xe406181e30092) (w 0x5e02280270002 0xe401485991c51 0x174c00b80a7003e 0x9c05580f9012a)) (q (w 0x7b200fc0450002 0x7c038811501f6 0x29c05580f9012a 0x7c40058015002e) (w 0x25200fc0450002 0x5c05387bf0042 0x38f44568b0f002a 0x2c01c801f00ea))) (q (q (w 0x9c000804503e2 0x24408c400b8232 0x25200ac0450016 0x2e940538c570112) (w 0x400586ef0c6e 0x22cc40d8119008a 0x5403a859d007a 0x2c006803903f6)) (q (w 0x2c01780270002 0x64000826f008a 0x4057400b809e 0x116471240158016) (w 0x2c0fd801783e2 0x7e01c80270002 0x4112010c67d0031 0x441d581c50066)))) (q (q (q (w 0x69c01080b70186 0x7c09281f108b2 0x11400a8001004e 0x50a010c00b0072) (w 0x235c2cc84650056 0x441d581eb07c2 0x7c422c80c50186 0x114000801f0042)) (q (w 0xe40138019002a 0x42010c04f0016 0x3c2008c04502ee 0xf8429f81150b32) (w 0x4414780950322 0x1cc00f81f108b2 0x30c1d580c501ba 0xe40138021009e))) (q (q (w 0x4600580450002 0x25433d80070135 0xeac00880750252 0x7c4010804f0186) (w 0x11400c8001003e 0x5a003c039004e 0x2c01380390002 0x19ec27d84148023)) (q (w 0x24076818d0c9e 0x200441c825b0436 0x84c2e8805b163a 0x2b402983710716) (w 0x21dc58d887f0d86 0x235c45f88bd090e 0x2ac07d80a907c2 0x1164092801103f6))))))))) (q (q (q (q (w 0x6400380a703e2 0x9c00280150072 0x34003c0010016 0x16fc00d80ca8013) (w 0x3a42b0802901a6 0x136c00780ab0e3e 0x36c04e8127012a 0x1b44027811904e2)) (q (w 0x240038001008a 0x22e4012400d8016 0xc4027401189e2 0x3446a44017808a) (w 0x2402280750b3a 0x4b200dc0270002 0x103407580370022 0x17415182a50036))) (q (q (w 0x23c0538017012a 0x15c405867b0136 0x37c45988ad109a 0x3403a84d50b3a) (w 0x49436886d70db2 0x40048005006a 0x540038039004e 0x292006c00b0032)) (q (w 0x101c35e888108ca 0x37c03080ef116a 0x4c26a859d0a7a 0x1be437d80750bfe) (w 0x5c140815500c6 0x3421c804f0d0a 0x9c02280150032 0x400380090016)))) (q (q (q (w 0x32403740118232 0xc105837108ae 0x3f6410b82130096 0x21471681a90cc2) (w 0x7431d80e703ba 0x2ac006804d0052 0x25426d804f001e 0x2c000808f0022)) (q (w 0xe00380450012 0x32c07485090e3d 0xc72e85bf0126 0x25426d800f0156) (w 0x1c008808f009e 0x24000800b008a 0x211c57080988007 0x104c23480370ffa))) (q (w 0x6c02980a5081a 0x22d442688891102 0x37c15082a31166 0xc03a859d005a) (w 0x494226808f014e 0x6401c8009001a 0x9c0008015000a 0x8c80070016)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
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
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h50 h52 h58 h59 h64 h76 h112 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u96 := (R u32 Z1587 32)
  have u48 := (R u112 Z2435 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476082 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,Z4088,Z980,Z980⟩,(R u65 Z1684 65),Z2427⟩,⟨⟨(R u71 Z303 71),Z3806,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1153 71),(R Z1901 u69 69),(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨Z534,Z3930,Z534,Z534⟩,(R Z1370 u123 123),(R Z2138 u58 58),(R Z2855 u120 120)⟩,⟨⟨(R u32 Z751 32),Z4009,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1491,Z2306,(R u112 Z3302 112)⟩⟩,⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨Z1032,Z4120,Z1032,Z1032⟩,(R Z1744 u114 114),(R u112 Z2487 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3861,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1229 57),(R u70 Z1951 70),Z2745⟩,⟨⟨Z622,Z3948,Z622,Z622⟩,(R u32 Z1387 32),Z2183,Z3052⟩,⟨⟨(R u65 Z832 65),(R (R Z4028 u76 76) u120 120),(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1528 u96 96),Z2337,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3651,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1076 6),Z4153,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1789,(R Z2537 u114 114)⟩,⟨⟨Z425,Z3884,Z425,Z425⟩,Z1269,(R u71 Z2004 71),(R u50 Z2770 50)⟩,⟨⟨(R u70 Z668 70),(R Z3971 u120 120),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,Z2225,(R u57 Z3123 57)⟩,⟨⟨(R Z894 u114 114),Z4047,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1552,(R u112 Z2367 112),Z3408⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3735,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1118 7),(R Z1850 u116 116),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z480,Z3908,Z480,Z480⟩,(R Z1319 u122 122),(R u57 Z2081 57),Z2817⟩,⟨⟨(R u7 Z704 7),Z3987,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1466,(R u112 Z2260 112),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z931,Z4067,Z931,Z931⟩,(R u32 Z1595 32),(R Z2406 u48 48),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3547,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z998,Z4104,Z998,Z998⟩,Z1695,(R u112 Z2466 112)⟩,⟨⟨(R u71 Z311 71),Z3829,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1163,(R u6 Z1923 6),(R u52 Z2666 52)⟩,⟨⟨Z552,Z3934,Z552,Z552⟩,(R Z1374 u123 123),Z2150,(R u52 Z2866 52)⟩,⟨⟨Z792,Z4013,Z792,Z792⟩,(R u32 Z1496 32),Z2315,Z3319⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3598,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1043,Z4126,Z1043,Z1043⟩,Z1760,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z391,Z3866,Z391,Z391⟩,(R u57 Z1235 57),(R u7 Z1974 7),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3952,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1392 32),(R Z2196 u59 59),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z840,Z4032,Z840,Z840⟩,(R Z1533 u96 96),(R Z2351 u48 48),Z3372⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3707,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u70 Z1089 70),Z4157,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1797,(R u52 (R u50 Z2553 50) 52)⟩,⟨⟨Z437,Z3896,Z437,Z437⟩,(R Z1291 u58 58),(R u112 Z2039 112),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R u70 Z676 70),Z3975,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1440,Z2232,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z898,Z4052,Z898,Z898⟩,Z1573,Z2372,Z3424⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3746,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1126 7),Z1866,(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨Z490,Z3912,Z490,Z490⟩,Z1336,(R u121 Z2098 121),Z2823⟩,⟨⟨(R u71 Z717 71),Z3993,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),(R Z2273 u76 76),(R Z3237 u59 59)⟩,⟨⟨Z939,(R Z4073 u120 120),Z939,Z939⟩,(R (R u32 Z1612 32) u64 64),(R u112 Z2412 112),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1003 u116 116),Z4110,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u50 Z1707 50),(R u112 Z2475 112)⟩,⟨⟨Z315,Z3837,Z315,Z315⟩,(R u32 Z1181 32),(R u70 Z1938 70),Z2721⟩,⟨⟨Z596,Z3938,Z596,Z596⟩,Z1379,Z2165,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z806 1),(R Z4017 u76 76),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1506,(R Z2325 u125 125),Z3324⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3616,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1053 u69 69),Z4130,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1774,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z405 65),Z3875,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1251 121),(R u71 Z1988 71),Z2755⟩,⟨⟨(R u6 Z647 6),Z3959,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1403,Z2209,(R u57 Z3106 57)⟩,⟨⟨Z856,Z4037,Z856,Z856⟩,(R u32 Z1539 32),(R u112 Z2358 112),Z3378⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3713,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1097 70),Z4161,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1803,Z2594⟩,⟨⟨Z454,Z3900,Z454,Z454⟩,(R Z1295 u58 58),Z2064,Z2806⟩,⟨⟨(R u7 Z688 7),(R Z3979 u76 76),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1451,Z2239,Z3199⟩,⟨⟨Z913,Z4058,Z913,Z913⟩,Z1579,Z2393,Z3433⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3763,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1132,Z1883,(R u52 Z2653 52)⟩,⟨⟨Z516,Z3918,Z516,Z516⟩,(R Z1346 u59 59),(R u121 Z2106 121),Z2844⟩,⟨⟨(R u71 Z726 71),Z3997,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2285,Z3257⟩,⟨⟨Z949,Z4078,Z949,Z949⟩,(R u1 Z1653 1),(R u112 Z2416 112),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1022,Z4114,Z1022,Z1022⟩,Z1724,(R u112 Z2483 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3854,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1220 57),(R u70 Z1946 70),Z2730⟩,⟨⟨Z612,(R Z3944 u76 76),Z612,Z612⟩,Z1383,(R Z2169 u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z821 65),(R Z4022 u76 76),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,Z2329,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1063 6),(R Z4136 u120 120),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1780,(R u121 Z2528 121)⟩,⟨⟨(R u65 Z412 65),Z3880,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1258 121),(R u71 Z1999 71),(R u50 Z2764 50)⟩,⟨⟨(R u6 Z653 6),Z3967,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1422 u76 76) u96 96),(R Z2220 u123 123),(R u57 Z3116 57)⟩,⟨⟨Z872,Z4043,Z872,Z872⟩,(R u32 Z1544 32),Z2362,Z3385⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3719,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1105,Z4165,Z1105,Z1105⟩,Z1834,Z2636⟩,⟨⟨(R Z469 u76 76),(R Z3904 u76 76),(R Z469 u76 76),(R Z469 u76 76)⟩,Z1307,(R u57 Z2074 57),Z2810⟩,⟨⟨(R u7 Z697 7),Z3983,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,Z2252,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z924,Z4062,Z924,Z924⟩,(R Z1584 u96 96),Z2398,Z3439⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3780,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1146 71),Z1890,(R u52 (R u50 Z2658 50) 52)⟩,⟨⟨(R Z524 u76 76),Z3922,(R Z524 u76 76),(R Z524 u76 76)⟩,Z1353,Z2117,Z2849⟩,⟨⟨(R u71 Z732 71),Z4005,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,Z2299,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u52 Z958 52),Z4084,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u65 Z1676 65),Z2421,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,Z4089,Z982,Z982⟩,(R u65 Z1685 65),Z2434⟩,⟨⟨(R u71 Z308 71),Z3823,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1155 71),(R Z1904 u69 69),(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨Z537,(R Z3931 u120 120),Z537,Z537⟩,(R Z1371 u123 123),(R Z2140 u58 58),(R Z2856 u120 120)⟩,⟨⟨(R Z761 u48 48),Z4010,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1492 32),Z2307,(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3591,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1035,Z4121,Z1035,Z1035⟩,(R Z1745 u114 114),Z2488⟩,⟨⟨(R u1 Z370 1),Z3862,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1231 57),Z1952,(R Z2747 u125 125)⟩,⟨⟨Z625,Z3949,Z625,Z625⟩,(R u32 Z1388 32),(R Z2191 u59 59),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z834 65),(R Z4029 u76 76),(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1529 u96 96),Z2339,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3663,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1077 6),(R Z4154 u120 120),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1794,(R u52 (R u50 Z2545 50) 52)⟩,⟨⟨Z431,Z3885,Z431,Z431⟩,Z1274,Z2005,(R u50 Z2771 50)⟩,⟨⟨(R u70 Z670 70),(R Z3972 u120 120),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1431,Z2226,(R u57 Z3124 57)⟩,⟨⟨(R Z895 u114 114),Z4048,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1553,(R u112 Z2368 112),Z3415⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3737,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1120 7),(R Z1851 u116 116),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z481,Z3909,Z481,Z481⟩,(R Z1320 u122 122),(R u57 Z2083 57),Z2818⟩,⟨⟨(R u7 Z706 7),Z3988,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,(R u112 Z2261 112),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z933,Z4068,Z933,Z933⟩,(R u32 Z1601 32),(R u112 Z2409 112),Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3560,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1000 u116 116),Z4107,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u50 Z1699 50),(R u112 Z2467 112)⟩,⟨⟨(R u71 Z312 71),Z3830,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1172 32),(R u6 Z1924 6),Z2700⟩,⟨⟨Z553,Z3935,Z553,Z553⟩,Z1375,Z2158,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z795 1),Z4014,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1497 32),Z2317,Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3613,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1045,Z4127,Z1045,Z1045⟩,Z1763,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u65 Z396 65),Z3868,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1237,(R u7 Z1976 7),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z638 6),Z3955,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1393 32),Z2198,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z845,Z4033,Z845,Z845⟩,Z1534,(R Z2353 u48 48),Z3373⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3708,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u70 Z1091 70),(R Z4158 u120 120),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1798,(R u52 (R u50 Z2554 50) 52)⟩,⟨⟨Z440,Z3897,Z440,Z440⟩,(R Z1292 u58 58),(R u112 Z2042 112),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u70 Z677 70),Z3976,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1445,Z2233,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z900,Z4053,Z900,Z900⟩,Z1575,Z2374,Z3425⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3749,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1127 7),Z1869,(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨Z493,Z3915,Z493,Z493⟩,Z1339,(R u121 Z2100 121),Z2824⟩,⟨⟨(R u71 Z720 71),Z3994,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),Z2276,Z3245⟩,⟨⟨Z942,Z4074,Z942,Z942⟩,(R (R u32 Z1613 32) u64 64),(R u112 Z2413 112),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,Z4111,Z1004,Z1004⟩,(R u50 Z1710 50),(R u112 Z2477 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3839,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1186,(R u70 Z1940 70),Z2722⟩,⟨⟨Z599,Z3940,Z599,Z599⟩,(R u32 Z1380 32),(R Z2166 u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z808 1),(R Z4018 u76 76),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1512,(R Z2326 u125 125),Z3325⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨(R Z1056 u69 69),Z4131,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1775,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z408 65),Z3876,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1252 121),(R u71 Z1991 71),(R u50 Z2758 50)⟩,⟨⟨(R u6 Z648 6),Z3960,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1405,Z2214,(R u57 Z3110 57)⟩,⟨⟨(R u50 Z860 50),Z4038,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u32 Z1540 32),(R u112 Z2359 112),Z3380⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3715,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u70 Z1100 70),(R Z4162 u120 120),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1826,Z2607⟩,⟨⟨Z457,Z3901,Z457,Z457⟩,Z1296,(R u57 Z2067 57),Z2807⟩,⟨⟨(R u7 Z691 7),(R Z3980 u76 76),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1452,Z2243,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z916,(R Z4059 u120 120),Z916,Z916⟩,(R Z1581 u96 96),Z2394,Z3434⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3775,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1139 71),Z1884,(R u52 Z2654 52)⟩,⟨⟨Z519,Z3919,Z519,Z519⟩,(R Z1347 u59 59),(R u121 Z2107 121),Z2845⟩,⟨⟨(R u71 Z727 71),Z3998,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1482 32),Z2289,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z951,Z4079,Z951,Z951⟩,(R u65 Z1670 65),(R u112 Z2418 112),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1025 u5 5),Z4117,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1730,(R u112 Z2484 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3858,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1223 57),(R u70 Z1947 70),Z2736⟩,⟨⟨Z616,Z3945,Z616,Z616⟩,Z1384,Z2170,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z824 65),(R Z4023 u76 76),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,Z2334,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1067 6),Z4137,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1783,(R u121 Z2529 121)⟩,⟨⟨Z417,Z3881,Z417,Z417⟩,(R u121 Z1260 121),(R u71 Z2000 71),(R u50 Z2766 50)⟩,⟨⟨(R u70 Z661 70),Z3968,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1424 u76 76) u96 96),(R Z2221 u123 123),(R u57 Z3117 57)⟩,⟨⟨Z873,(R Z4044 u120 120),Z873,Z873⟩,Z1547,Z2363,Z3386⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3722,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1110,Z4166,Z1110,Z1110⟩,(R Z1846 u116 116),Z2639⟩,⟨⟨(R Z473 u76 76),Z3905,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1312,(R u57 Z2076 57),Z2811⟩,⟨⟨(R u7 Z700 7),Z3984,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R u112 Z2254 112),Z3211⟩,⟨⟨Z926,Z4063,Z926,Z926⟩,(R Z1585 u96 96),Z2399,Z3441⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3789,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1148 71),Z1892,(R u52 (R u50 Z2659 50) 52)⟩,⟨⟨Z528,Z3927,Z528,Z528⟩,Z1354,Z2122,Z2850⟩,⟨⟨Z735,Z4006,Z735,Z735⟩,Z1487,Z2301,Z3291⟩,⟨⟨(R u52 Z964 52),Z4085,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u65 Z1679 65),Z2422,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3540,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z985,Z4102,Z985,Z985⟩,Z1687,(R u112 Z2462 112)⟩,⟨⟨(R u71 Z309 71),Z3824,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1156 71),(R u6 Z1912 6),(R u52 Z2664 52)⟩,⟨⟨Z550,(R Z3932 u120 120),Z550,Z550⟩,(R Z1372 u123 123),(R Z2141 u58 58),(R Z2857 u120 120)⟩,⟨⟨(R u112 Z769 112),Z4011,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1493 32),Z2309,Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3593,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1039,Z4122,Z1039,Z1039⟩,Z1746,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u1 Z373 1),Z3863,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1232 57),Z1958,(R Z2748 u125 125)⟩,⟨⟨(R Z627 u69 69),Z3950,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1389,(R Z2193 u59 59),Z3097⟩,⟨⟨(R u65 Z835 65),(R Z4030 u76 76),(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1530 u96 96),Z2346,Z3351⟩⟩,⟨⟨⟨Z161,Z3689,Z161,Z161⟩,⟨Z1079,Z4155,Z1079,Z1079⟩,Z1795,(R u50 Z2547 50)⟩,⟨⟨Z433,Z3886,Z433,Z433⟩,Z1277,Z2011,Z2787⟩,⟨⟨(R u70 Z673 70),Z3973,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1436,Z2227,Z3158⟩,⟨⟨(R Z896 u114 114),Z4049,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1571,(R u112 Z2369 112),Z3417⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3739,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1122 7),Z1852,(R Z2646 u123 123)⟩,⟨⟨Z484,Z3910,Z484,Z484⟩,(R Z1321 u122 122),(R u121 Z2093 121),Z2820⟩,⟨⟨Z709,Z3991,Z709,Z709⟩,Z1471,Z2263,(R Z3235 u64 64)⟩,⟨⟨Z935,Z4071,Z935,Z935⟩,(R (R u32 Z1609 32) u64 64),(R u112 Z2410 112),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1001 u116 116),Z4108,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u50 Z1701 50),(R u112 Z2469 112)⟩,⟨⟨(R u71 Z313 71),Z3833,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1174 32),(R u6 Z1925 6),Z2707⟩,⟨⟨Z580,Z3936,Z580,Z580⟩,(R u32 Z1376 32),Z2161,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z798 1),(R Z4015 u76 76),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,Z2320,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3614,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1048,(R Z4128 u120 120),Z1048,Z1048⟩,Z1769,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z399 65),Z3873,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1246 121),(R u7 Z1977 7),Z2753⟩,⟨⟨(R u6 Z642 6),Z3956,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1394 32),Z2200,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z847,Z4034,Z847,Z847⟩,(R u32 Z1535 32),(R u112 Z2356 112),Z3375⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3710,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1093 70),Z4159,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1799,(R u52 (R u50 Z2557 50) 52)⟩,⟨⟨Z442,Z3898,Z442,Z442⟩,(R Z1293 u58 58),(R u112 Z2048 112),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u70 Z679 70),Z3977,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1448,Z2237,(R Z3183 u58 58)⟩,⟨⟨Z903,Z4054,Z903,Z903⟩,Z1576,Z2380,Z3427⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3756,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1129 7),(R Z1875 u5 5),(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨Z500,Z3916,Z500,Z500⟩,(R Z1344 u59 59),(R u121 Z2102 121),Z2829⟩,⟨⟨(R u71 Z721 71),Z3995,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),Z2280,Z3246⟩,⟨⟨Z945,Z4075,Z945,Z945⟩,(R u1 Z1644 1),(R u112 Z2414 112),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1013,Z4112,Z1013,Z1013⟩,Z1715,(R u112 Z2481 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3840,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1213 u96 96) u120 120),(R u70 Z1941 70),Z2727⟩,⟨⟨(R Z601 u5 5),Z3941,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1381 32),(R Z2167 u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z809 1),(R Z4020 u76 76),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1513,(R Z2327 u125 125),Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3620,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1057,Z4134,Z1057,Z1057⟩,Z1777,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z409 65),Z3877,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1255 121),(R u71 Z1994 71),Z2761⟩,⟨⟨(R u6 Z650 6),Z3961,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1410,(R Z2217 u123 123),(R u57 Z3111 57)⟩,⟨⟨(R u50 Z863 50),Z4039,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u32 Z1541 32),Z2360,Z3382⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3716,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u70 Z1102 70),(R Z4163 u120 120),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1829,(R Z2620 u59 59)⟩,⟨⟨Z466,Z3902,Z466,Z466⟩,Z1298,(R u57 Z2070 57),Z2808⟩,⟨⟨(R u7 Z694 7),Z3981,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1453,(R u112 Z2250 112),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z919,Z4060,Z919,Z919⟩,(R Z1582 u96 96),Z2395,Z3436⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3776,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1142 71),Z1886,(R u52 Z2656 52)⟩,⟨⟨(R Z521 u76 76),Z3920,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1349,(R u121 Z2109 121),Z2846⟩,⟨⟨(R u71 Z729 71),Z4003,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1483 32),Z2294,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z952,Z4080,Z952,Z952⟩,(R u65 Z1673 65),Z2419,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3578,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1027 u5 5),Z4118,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1742 u114 114),(R u112 Z2485 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3859,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1225 57),(R u70 Z1949 70),Z2739⟩,⟨⟨Z618,Z3946,Z618,Z618⟩,Z1385,Z2171,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z828 65),(R Z4026 u76 76),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1525,Z2335,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1069 6),Z4138,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1784,(R u121 Z2531 121)⟩,⟨⟨Z421,Z3882,Z421,Z421⟩,(R u121 Z1261 121),(R u71 Z2002 71),Z2767⟩,⟨⟨(R u70 Z664 70),Z3969,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1426 u76 76) u96 96),(R Z2222 u123 123),(R u57 Z3118 57)⟩,⟨⟨Z876,Z4045,Z876,Z876⟩,Z1549,Z2365,Z3388⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3724,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1113 7),Z4167,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1847,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z474,Z3906,Z474,Z474⟩,(R Z1317 u122 122),(R u57 Z2078 57),Z2814⟩,⟨⟨(R u7 Z701 7),Z3985,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1460,(R u112 Z2255 112),Z3227⟩,⟨⟨Z928,Z4065,Z928,Z928⟩,(R u32 Z1589 32),Z2401,Z3443⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3801,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1150 71),Z1895,(R u52 (R u50 Z2660 50) 52)⟩,⟨⟨Z530,Z3928,Z530,Z530⟩,Z1360,Z2124,(R Z2853 u120 120)⟩,⟨⟨Z739,(R Z4007 u120 120),Z739,Z739⟩,Z1488,Z2302,(R u112 Z3293 112)⟩,⟨⟨Z972,(R Z4086 u120 120),Z972,Z972⟩,(R u65 Z1681 65),Z2424,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3545,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z991,Z4103,Z991,Z991⟩,Z1693,(R u112 Z2464 112)⟩,⟨⟨(R u71 Z310 71),Z3825,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1158,(R u6 Z1914 6),(R u52 Z2665 52)⟩,⟨⟨Z551,Z3933,Z551,Z551⟩,(R Z1373 u123 123),(R Z2142 u58 58),Z2863⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z4012,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,(R u32 Z1494 32),Z2313,Z3318⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3596,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1041,Z4123,Z1041,Z1041⟩,Z1754,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u1 Z379 1),Z3864,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1234 57),(R u7 Z1971 7),(R Z2750 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3951,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,(R Z2194 u59 59),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z837 65),(R Z4031 u76 76),(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1531 u96 96),Z2348,Z3353⟩⟩,⟨⟨⟨Z164,Z3691,Z164,Z164⟩,⟨(R u70 Z1086 70),Z4156,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1796,(R u50 Z2548 50)⟩,⟨⟨Z434,Z3895,Z434,Z434⟩,Z1290,(R Z2033 u48 48),Z2788⟩,⟨⟨(R u70 Z674 70),Z3974,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1438,Z2231,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z897 u114 114),Z4051,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1572,(R u112 Z2371 112),Z3422⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3742,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1124 7),Z1860,(R u52 (R u50 Z2648 50) 52)⟩,⟨⟨Z486,Z3911,Z486,Z486⟩,Z1322,(R u121 Z2096 121),Z2821⟩,⟨⟨(R u71 Z714 71),Z3992,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),(R u112 Z2266 112),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z937,Z4072,Z937,Z937⟩,(R (R u32 Z1610 32) u64 64),(R u112 Z2411 112),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1002 u116 116),(R Z4109 u120 120),(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1704,(R u112 Z2473 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3835,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 Z1178 32),(R u70 Z1935 70),Z2713⟩,⟨⟨Z590,Z3937,Z590,Z590⟩,Z1378,(R Z2164 u122 122),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z804 1),(R Z4016 u76 76),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,(R Z2323 u125 125),Z3322⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3615,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1051 u69 69),Z4129,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1773,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z402 65),Z3874,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1249 121),(R u7 Z1978 7),(R u50 Z2754 50)⟩,⟨⟨(R u6 Z644 6),Z3958,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1395,Z2207,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u50 Z854 50),Z4036,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u32 Z1538 32),(R u112 Z2357 112),Z3376⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3712,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1095 70),Z4160,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u52 Z1802 52),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z443,Z3899,Z443,Z443⟩,(R Z1294 u58 58),(R Z2060 u120 120),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z682,Z3978,Z682,Z682⟩,Z1450,Z2238,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z907,Z4057,Z907,Z907⟩,Z1578,Z2382,Z3432⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3757,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1130 7),Z1880,(R u52 Z2652 52)⟩,⟨⟨Z513,Z3917,Z513,Z513⟩,(R Z1345 u59 59),(R u121 Z2104 121),Z2843⟩,⟨⟨(R u71 Z723 71),Z3996,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),Z2283,Z3247⟩,⟨⟨Z947,Z4076,Z947,Z947⟩,(R u1 Z1647 1),(R u112 Z2415 112),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,Z4113,Z1019,Z1019⟩,Z1721,(R u112 Z2482 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3841,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1216,(R u70 Z1944 70),Z2729⟩,⟨⟨(R Z602 u5 5),Z3942,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1382 32),(R Z2168 u122 122),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z811 1),(R Z4021 u76 76),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1514,(R Z2328 u125 125),Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3633,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1060 6),Z4135,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1778,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z411 65),Z3879,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1257 121),(R u71 Z1997 71),Z2762⟩,⟨⟨(R u6 Z651 6),Z3962,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,(R Z2219 u123 123),(R u57 Z3112 57)⟩,⟨⟨Z866,Z4042,Z866,Z866⟩,(R u32 Z1543 32),Z2361,Z3384⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3718,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u70 Z1103 70),(R Z4164 u120 120),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1832,Z2632⟩,⟨⟨(R Z468 u76 76),(R Z3903 u76 76),(R Z468 u76 76),(R Z468 u76 76)⟩,Z1306,(R u57 Z2072 57),Z2809⟩,⟨⟨(R u7 Z695 7),Z3982,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1455,Z2251,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z921,Z4061,Z921,Z921⟩,(R Z1583 u96 96),Z2396,Z3437⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3778,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1144 71),Z1889,(R u52 Z2657 52)⟩,⟨⟨(R Z522 u76 76),Z3921,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1350,Z2112,Z2847⟩,⟨⟨(R u71 Z730 71),Z4004,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1485 32),Z2297,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z957,Z4081,Z957,Z957⟩,(R u65 Z1675 65),Z2420,Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3579,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1030 u5 5),(R Z4119 u120 120),(R Z1030 u5 5),(R Z1030 u5 5)⟩,(R Z1743 u114 114),(R u112 Z2486 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3860,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1226 57),(R u70 Z1950 70),Z2742⟩,⟨⟨Z619,Z3947,Z619,Z619⟩,(R u32 Z1386 32),Z2177,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),(R Z4027 u76 76),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,Z2336,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1073 6),Z4139,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1786,(R u121 Z2532 121)⟩,⟨⟨Z424,Z3883,Z424,Z424⟩,Z1263,(R u71 Z2003 71),Z2768⟩,⟨⟨(R u70 Z667 70),Z3970,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1427 u76 76) u96 96),Z2223,(R u57 Z3122 57)⟩,⟨⟨Z882,Z4046,Z882,Z882⟩,Z1550,(R u112 Z2366 112),Z3390⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3733,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1116 7),(R Z1849 u116 116),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z478,Z3907,Z478,Z478⟩,(R Z1318 u122 122),(R u57 Z2080 57),Z2815⟩,⟨⟨(R u7 Z703 7),Z3986,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1465,Z2257,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z929,Z4066,Z929,Z929⟩,(R u32 Z1590 32),(R Z2404 u48 48),Z3446⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3803,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1152 71),(R Z1900 u69 69),(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨Z533,Z3929,Z533,Z533⟩,Z1365,Z2130,(R Z2854 u120 120)⟩,⟨⟨(R u32 Z745 32),(R Z4008 u120 120),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1490,Z2304,(R u112 Z3296 112)⟩,⟨⟨Z979,Z4087,Z979,Z979⟩,(R u65 Z1682 65),Z2425,Z3522⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
