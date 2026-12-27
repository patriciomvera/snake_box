import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424599) (lf 286739) (lf 286739)) (lf 1417261) (lf 106115691421857) (lf 1908841)) (node (node (lf 3691241495) (lf 123155503644696) (lf 3691241495) (lf 3691241495)) (lf 1080969475564863656) (lf 120410416439491) (lf 1135037413930401964)) (node (node (lf 4228112407) (lf 123158187999296) (lf 4228112407) (lf 4228112407)) (lf 66524279119897) (lf 6107586579) (lf 679987)) (node (lf 56627600613411) (lf 106115557187757) (lf 6510338139) (lf 3195149))) (node (node (node (lf 1679517) (lf 3457387) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 15235326147) (lf 136904835915945)) (node (node (lf 88520954912905) (lf 1376296) (lf 88520954912905) (lf 88520954912905)) (lf 12550824083) (lf 15906513101) (lf 110620845065368920025317422)) (node (node (lf 53330676293657) (lf 138551887888456) (lf 53330676293657) (lf 53330676293657)) (lf 106115288703129) (lf 778263) (lf 8389615723)) (node (lf 127005875298467) (lf 9298023808194401697964) (lf 140202699612319) (lf 3195163))) (node (node (node (lf 1812127763) (lf 3473779) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 6912794691) (lf 109412288176133265261412394)) (node (node (lf 120407194837147) (lf 131953475846196) (lf 120407194837147) (lf 120407194837147)) (lf 1499191) (lf 16040730831) (lf 140203773452463)) (node (node (lf 2885984291) (lf 136354072559706) (lf 2885984291) (lf 2885984291)) (lf 94905178124558541550665770) (lf 8120868889) (lf 16980476092)) (node (lf 92919941079177) (lf 69823216672815) (lf 1859683) (lf 3195179))) (node (node (node (lf 10182981046451145187346) (lf 3539325) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11216124826914795126824) (lf 1044949476249747652) (lf 68727060930667)) (node (node (lf 6241361941) (lf 139650191573046) (lf 6241361941) (lf 6241361941)) (lf 1515577) (lf 123709085556937) (lf 13577312604388730732592)) (node (node (lf 1351717) (lf 128658296356966) (lf 1351717) (lf 1351717)) (lf 855786745484361882) (lf 122060489244874) (lf 140203706269886)) (node (lf 8560118009301034107016) (lf 140200551866527) (lf 13208364209916567371814) (lf 3359035)))) (node (node (node (node (lf 1597603) (lf 3277149) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 106115557171361) (lf 66527500755017)) (node (node (lf 100615985504407) (lf 131951596797976) (lf 100615985504407) (lf 100615985504407)) (lf 3557187619) (lf 981897982156300482) (lf 69826572574827)) (node (node (lf 10805829783) (lf 131954281152576) (lf 10805829783) (lf 10805829783)) (lf 66524279021593) (lf 14698569923) (lf 1728691)) (node (lf 56628540203047) (lf 103916399665309) (lf 69825498701855) (lf 3326221))) (node (node (node (lf 647199) (lf 3342701) (lf 647199) (lf 647199)) (lf 1433647) (lf 14161633475) (lf 132506789159081)) (node (node (lf 720660063086346376) (lf 136350717116456) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464594523139899412) (lf 5436465227) (lf 132507192090799)) (node (node (lf 106113677910169) (lf 1736788) (lf 106113677910169) (lf 106113677910169)) (lf 136901614280857) (lf 696393) (lf 8523833435)) (node (lf 1035927981128999074) (lf 9298023808193998979228) (lf 1144037465621381278) (lf 3211553))) (node (node (node (lf 12013707411) (lf 3408249) (lf 12013707411) (lf 12013707411)) (lf 16040452267) (lf 127007486189767) (lf 131407546245291)) (node (node (lf 120407194820755) (lf 102266795671606) (lf 120407194820755) (lf 120407194820755)) (lf 11437233557518980268054) (lf 14966972615) (lf 9372026984762365821102)) (node (node (lf 6644097059) (lf 126458870415456) (lf 6644097059) (lf 6644097059)) (lf 105016045559963) (lf 8120770585) (lf 2089087)) (node (lf 128104447402121) (lf 106115691405487) (lf 7181459523) (lf 3211569))) (node (node (node (lf 117110136283283) (lf 3441023) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849709) (lf 1044949476249731208) (lf 68727060930605)) (node (node (lf 12684861595) (lf 119859250413626) (lf 12684861595) (lf 12684861595)) (lf 66524279136309) (lf 1008921229322191048) (lf 132507192074417)) (node (node (lf 1315079681447600162) (lf 139653412798566) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 33539064504365) (lf 999919527894007962) (lf 3219847)) (node (lf 10994736874783114616866) (lf 9371810785588751548590) (lf 128108608643239) (lf 3277119)))) (node (node (node (node (lf 145140366901257) (lf 3408231) (lf 145140366901257) (lf 145140366901257)) (lf 7315365933) (lf 869299194305052832) (lf 66528037642281)) (node (node (lf 100066162565266) (lf 98967321215016) (lf 100066162565266) (lf 100066162565266)) (lf 12282405043) (lf 7315497035) (lf 69826572574799)) (node (node (lf 12819095707) (lf 116561655005256) (lf 12819095707) (lf 12819095707)) (lf 136901614297269) (lf 117112149942421) (lf 206716307046456)) (node (lf 96218610196643) (lf 106115557138605) (lf 8523604047) (lf 3260687))) (node (node (node (lf 1695903) (lf 3375473) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 117111747289283) (lf 1080992019110232232)) (node (node (lf 828750302635262088) (lf 102266661453876) (lf 828750302635262088) (lf 828750302635262088)) (lf 99517816152213) (lf 7449731147) (lf 140203907735759)) (node (node (lf 123705863938201) (lf 136353669906516) (lf 123705863938201) (lf 123705863938201)) (lf 136901614182553) (lf 991329) (lf 8255135803)) (node (lf 26940786663461) (lf 69823350956091) (lf 6510321745) (lf 3227941))) (node (node (node (lf 14161240211) (lf 3539321) (lf 14161240211) (lf 14161240211)) (lf 8781505959783715651750) (lf 126457663258823) (lf 131407411765419)) (node (node (lf 981871590655615122) (lf 119858981978166) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091735) (lf 1712209) (lf 62129856946281)) (node (node (lf 12013838499) (lf 138553498501216) (lf 12013838499) (lf 12013838499)) (lf 105015911276715) (lf 51133398278171) (lf 14093884496544365527102)) (node (lf 128105521160357) (lf 106115691372703) (lf 15504007331) (lf 3424565))) (node (node (node (lf 117110136348821) (lf 92369177608216) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766697) (lf 50033081278531) (lf 132507057873069)) (node (node (lf 846764701413228692) (lf 128655343566906) (lf 846764701413228692) (lf 846764701413228692)) (lf 31339772715033) (lf 696403) (lf 1085498367919587504)) (node (node (lf 99517413531813) (lf 139653681234026) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860061) (lf 68725718605853) (lf 3416479)) (node (lf 129204227498147) (lf 9371806279240076607646) (lf 131407143526567) (lf 3440961)))) (node (node (node (node (lf 13423149193) (lf 3211625) (lf 13423149193) (lf 13423149193)) (lf 15906218155) (lf 6644359235) (lf 136905372803303)) (node (node (lf 1677893641) (lf 109962437656616) (lf 1677893641) (lf 1677893641)) (lf 12550856883) (lf 14027432139) (lf 69826438324303)) (node (node (lf 14966841503) (lf 126457259802696) (lf 14966841503) (lf 14966841503)) (lf 101717107875993) (lf 117112082825364) (lf 16712007864)) (node (lf 127005338443943) (lf 139101174472861) (lf 123710025195679) (lf 3227925))) (node (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 116561924366530) (lf 59930565173291)) (node (node (lf 50031738707987) (lf 123157382692916) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163571348) (lf 100949364644900102929465414) (lf 131407411994799)) (node (node (lf 1008894837821505688) (lf 1785946) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 9150449853405299277976) (lf 991257) (lf 1711436586065690684)) (node (lf 89464347826477860678582280) (lf 69823350956063) (lf 15101313184) (lf 3309863))) (node (node (node (lf 46732801122323) (lf 3391869) (lf 46732801122323) (lf 46732801122323)) (lf 35737416605737) (lf 128106595147973) (lf 1071986469458493610)) (node (node (lf 6241361947) (lf 128655075131446) (lf 6241361947) (lf 6241361947)) (lf 855785096552530070) (lf 123709085573325) (lf 13577312605488510992464)) (node (node (lf 15235080355) (lf 1966192) (lf 15235080355) (lf 15235080355)) (lf 855787295844221098) (lf 122610245066955) (lf 17114710238)) (node (lf 8560118009301034123428) (lf 105015911309487) (lf 1892455) (lf 3408183))) (node (node (node (lf 954862087519273109) (lf 105563317338136) (lf 954862087519273109) (lf 954862087519273109)) (lf 864788446912544936) (lf 129206509478091) (lf 139104396091565)) (node (node (lf 6375612447) (lf 139650460008506) (lf 6375612447) (lf 6375612447)) (lf 35737953542169) (lf 745555) (lf 1085497268139327664)) (node (node (lf 98967590576290) (lf 138555109113976) (lf 98967590576290) (lf 98967590576290)) (lf 68723839311901) (lf 68725718556749) (lf 3383707)) (node (lf 129205167055019) (lf 11806208975238779568176) (lf 8781695141208057757862) (lf 3178833))))) (node (node (node (node (node (lf 141841429446674) (lf 3359067) (lf 141841429446674) (lf 141841429446674)) (lf 3020251173) (lf 106115691389105) (lf 66528037642343)) (node (node (lf 10256632915856673923090) (lf 1245208) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1466419) (lf 129206509461699) (lf 1135039063399170220)) (node (node (lf 6375596055) (lf 1572928) (lf 6375596055) (lf 6375596055)) (lf 35737953443865) (lf 14698586323) (lf 1666398938913718322)) (node (lf 56628003282983) (lf 106115557187741) (lf 69825498701915) (lf 3244301))) (node (node (node (lf 1679533) (lf 3178861) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 13624729795) (lf 128108608430249)) (node (node (lf 101715631349909) (lf 126455112319016) (lf 101715631349909) (lf 101715631349909)) (lf 1482805) (lf 15906480325) (lf 132507192090855)) (node (node (lf 10625756950164884652056) (lf 139651399532616) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 136902151184565) (lf 6376022087) (lf 8389615707)) (node (lf 127005875364007) (lf 9298023808194401697948) (lf 1144037465621479630) (lf 3244315))) (node (node (node (lf 5570256915) (lf 3539315) (lf 5570256915) (lf 5570256915)) (lf 16040468655) (lf 6912860231) (lf 109412288167125515646877738)) (node (node (lf 102814874558611) (lf 136351522422836) (lf 102814874558611) (lf 102814874558611)) (lf 34638441930791) (lf 13893198023) (lf 9372026984762366017742)) (node (node (lf 6644080675) (lf 138553095848026) (lf 6644080675) (lf 6644080675)) (lf 94905178124558541550665754) (lf 8120967241) (lf 2072764)) (node (lf 128104447402149) (lf 69823216672799) (lf 7181492323) (lf 3244331))) (node (node (node (lf 99516071190675) (lf 3359103) (lf 99516071190675) (lf 99516071190675)) (lf 11216124835161333661736) (lf 936859236700815496) (lf 68726792478797)) (node (node (lf 6241624093) (lf 105565599039546) (lf 6241624093) (lf 6241624093)) (lf 35737953558581) (lf 132505178579145) (lf 132507192107241)) (node (node (lf 29139809902627) (lf 131956831289446) (lf 29139809902627) (lf 29139809902627)) (lf 1548349) (lf 122060489244826) (lf 3162371)) (node (lf 1400875) (lf 140200551833775) (lf 13208337187768711561254) (lf 3391803)))) (node (node (node (node (lf 13020446866) (lf 3318163) (lf 13020446866) (lf 13020446866)) (lf 4094042157) (lf 7121298999747529801888) (lf 66527500754985)) (node (node (lf 100615985488019) (lf 136349643374616) (lf 100615985488019) (lf 100615985488019)) (lf 3557187603) (lf 1053955576194228418) (lf 69826572574823)) (node (node (lf 12819112095) (lf 136352327729216) (lf 12819112095) (lf 12819112095)) (lf 106115288719541) (lf 14698569875) (lf 15168323762)) (node (lf 10846928735012546469922) (lf 139100906021045) (lf 8523604059) (lf 3162383))) (node (node (node (lf 647215) (lf 3162479) (lf 647215) (lf 647215)) (lf 3288719399) (lf 8338874188302428700867) (lf 136904835670185)) (node (node (lf 828750302635278484) (lf 138549740404776) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363464596172608667668) (lf 6376005711) (lf 140203907735783)) (node (node (lf 123705863954585) (lf 126458065109076) (lf 123705863954585) (lf 123705863954585)) (lf 106115288604825) (lf 991317) (lf 8523833403)) (node (lf 1035927981531660455) (lf 1564735) (lf 1144036915530023070) (lf 3277089))) (node (node (node (lf 14161191059) (lf 3424633) (lf 14161191059) (lf 14161191059)) (lf 12819226791) (lf 127007486173379) (lf 130307900137643)) (node (node (lf 120409073901723) (lf 105565330604086) (lf 120409073901723) (lf 120409073901723)) (lf 11437260579666835849238) (lf 16040714439) (lf 9372026984762097385646)) (node (node (lf 6644129827) (lf 128657893703776) (lf 6644129827) (lf 6644129827)) (lf 103916399648939) (lf 1794139) (lf 1720444884832075870)) (node (lf 97318121808009) (lf 106115691405471) (lf 7181459491) (lf 3326257))) (node (node (node (lf 99516339658901) (lf 3473791) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783081) (lf 1663051) (lf 13429734148749316948012)) (node (node (lf 10805813397) (lf 123157785346106) (lf 10805813397) (lf 10805813397)) (lf 35737953558569) (lf 1080978823360118984) (lf 132507057856721)) (node (node (lf 95119098552483) (lf 131957099724906) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504349) (lf 68725987057755) (lf 3227907)) (node (lf 102816082665643) (lf 9371810785588751548574) (lf 131407277777095) (lf 3350935)))) (node (node (node (node (lf 110512261243017) (lf 3424615) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 869299194036617376) (lf 62129453998121)) (node (node (lf 1253401) (lf 100066832859176) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 6241787981) (lf 69826572574767)) (node (node (lf 14966579355) (lf 119860189937736) (lf 14966579355) (lf 14966579355)) (lf 106115288719529) (lf 14295908548) (lf 2040040)) (node (lf 100616656707747) (lf 106115557138589) (lf 8523603999) (lf 3293455))) (node (node (node (lf 1695919) (lf 3408241) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 117111747322053) (lf 1117020816129196200)) (node (node (lf 1269787) (lf 105565196386356) (lf 1269787) (lf 1269787)) (lf 103916265447589) (lf 6375989319) (lf 140203907735727)) (node (node (lf 123708011454621) (lf 138552693194836) (lf 123708011454621) (lf 123708011454621)) (lf 7084382990303170461848) (lf 794649) (lf 2072701)) (node (lf 31339370061863) (lf 35738356211743) (lf 123710025113761) (lf 3309861))) (node (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 126457663250626) (lf 129207851638955)) (node (node (lf 2214830107) (lf 123157516910646) (lf 2214830107) (lf 2214830107)) (lf 105015642841239) (lf 62128917192777) (lf 62129856946225)) (node (node (lf 15235063971) (lf 139653010145376) (lf 15235063971) (lf 15235063971)) (lf 105015911276699) (lf 104576584825608357357961290) (lf 1720444884026638398)) (node (lf 128104447385737) (lf 140200686117047) (lf 15772442819) (lf 3473717))) (node (node (node (lf 810733705035423890) (lf 98966247473176) (lf 810733705035423890) (lf 810733705035423890)) (lf 132503030833321) (lf 58829979639883) (lf 139104127639757)) (node (node (lf 1302559) (lf 131953878499386) (lf 1302559) (lf 1302559)) (lf 66524279136297) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 810742502202319010) (lf 136355548954736) (lf 810742502202319010) (lf 810742502202319010)) (lf 35738221977645) (lf 68725987057749) (lf 3449251)) (node (lf 129205167038635) (lf 1581121) (lf 131407143297191) (lf 3522881)))) (node (node (node (node (lf 368669) (lf 3359083) (lf 368669) (lf 368669)) (lf 11879686309) (lf 13356277955) (lf 132506789404873)) (node (node (lf 88520954929301) (lf 116559507521576) (lf 88520954929301) (lf 88520954929301)) (lf 12282388643) (lf 13758980293) (lf 69826438324271)) (node (node (lf 8191210140627843104918) (lf 128656283091016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297257) (lf 117112082825364) (lf 16712007864)) (node (lf 127005875314855) (lf 139100905971885) (lf 140202833862863) (lf 3277077))) (node (node (node (lf 1812111379) (lf 3359091) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 116561924391109) (lf 109412288176133265261609034)) (node (node (lf 10404224882845128286226) (lf 1474612) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 828761849185206420) (lf 14027448523) (lf 140203773485263)) (node (node (lf 1008911880453079196) (lf 126458467762266) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1531963) (lf 8120967253) (lf 1711436586065559612)) (node (lf 89464347826477860678565896) (lf 69823216705591) (lf 123709957996704) (lf 3424553))) (node (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446957) (lf 114912455614601) (lf 1062978719843958954)) (node (node (lf 2214830101) (lf 131953610063926) (lf 2214830101) (lf 2214830101)) (lf 828762948696850582) (lf 123709085573321) (lf 13577312605488510992432)) (node (node (lf 12013887651) (lf 2031736) (lf 12013887651) (lf 12013887651)) (lf 855787295844221082) (lf 122610245066907) (lf 17114710206)) (node (lf 8560081976655523119240) (lf 105015911309471) (lf 61029808365607) (lf 3424567))) (node (node (node (lf 1237015) (lf 109961363914776) (lf 1237015) (lf 1237015)) (lf 1080961229026328744) (lf 120410282221763) (lf 1135039063399416012)) (node (node (lf 2080595991) (lf 109964048269376) (lf 2080595991) (lf 2080595991)) (lf 66524816023605) (lf 680003) (lf 1007715)) (node (node (lf 98967590600869) (lf 139654620758136) (lf 98967590600869) (lf 98967590600869)) (lf 68723570810925) (lf 68725718556701) (lf 3178761)) (node (lf 129205167022243) (lf 11806208975238779568160) (lf 1044962122311188646) (lf 3211601))))) (node (node (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 106115691389089) (lf 62129454243913)) (node (node (lf 87421443301523) (lf 126454038577176) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 129207314800843) (lf 1957999)) (node (node (lf 6375858207) (lf 126456722931776) (lf 6375858207) (lf 6375858207)) (lf 66524816023593) (lf 14295916739) (lf 1859795)) (node (lf 56628540153895) (lf 139101174472891) (lf 8523620447) (lf 3260685))) (node (node (node (lf 13691617436) (lf 3195245) (lf 13691617436) (lf 13691617436)) (lf 15906349229) (lf 14161600707) (lf 136905372803273)) (node (node (lf 101715094446217) (lf 128654135607336) (lf 101715094446217) (lf 101715094446217)) (lf 11363464596172608782372) (lf 1062963875027697860) (lf 140203907735787)) (node (node (lf 88521357631641) (lf 119860995244116) (lf 88521357631641) (lf 88521357631641)) (lf 101716973658265) (lf 1540282755110715414) (lf 8389615675)) (node (lf 819750800968704162) (lf 9298023808194401632412) (lf 1008928926708908190) (lf 3277083))) (node (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 113812943986883) (lf 109412288176132714901618730)) (node (node (lf 120409073885339) (lf 138550545711156) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579666835947558) (lf 14966972619) (lf 9372026984762366017710)) (node (node (lf 2886000675) (lf 139652607492186) (lf 2886000675) (lf 2886000675)) (lf 94905178115550791936065562) (lf 6510157849) (lf 16980476092)) (node (lf 97318121824393) (lf 96111964126363120197550110) (lf 6913024067) (lf 3309867))) (node (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526761) (lf 1044945627757707400) (lf 68726792478765)) (node (node (lf 10805813403) (lf 109963645616186) (lf 10805813403) (lf 10805813403)) (lf 31339772813353) (lf 132506252353741) (lf 132507192107217)) (node (node (lf 29140078370853) (lf 136354877866086) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026805) (lf 122060489179290) (lf 3187075)) (node (lf 58827831861283) (lf 140200551833759) (lf 13208364209916567142438) (lf 3440955)))) (node (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 869299194305118384) (lf 57731273269289)) (node (node (lf 86871620378770) (lf 138548666662936) (lf 86871620378770) (lf 86871620378770)) (lf 3959873587) (lf 1679437) (lf 62129856897103)) (node (node (lf 14966595743) (lf 138551351017536) (lf 14966595743) (lf 14966595743)) (lf 101717107974313) (lf 1744981) (lf 2039929)) (node (lf 10847144907794660253730) (lf 139100906021037) (lf 69825364451407) (lf 3211535))) (node (node (node (lf 148439304618014) (lf 3285391) (lf 148439304618014) (lf 148439304618014)) (lf 4228259887) (lf 112713432342723) (lf 1117024664621465800)) (node (node (lf 828746454143238280) (lf 139649252048936) (lf 828746454143238280) (lf 828746454143238280)) (lf 101716973740181) (lf 5302214727) (lf 132507192058063)) (node (node (lf 123708011454623) (lf 128657088397396) (lf 123708011454623) (lf 123708011454623)) (lf 136902151184553) (lf 696345) (lf 8255266907)) (node (lf 1035927981531652258) (lf 35738356244535) (lf 1843297) (lf 3178789))) (node (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 113263121064130) (lf 131407411962059)) (node (node (lf 120409073868947) (lf 109963377180726) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579116744491030) (lf 16040845519) (lf 9372022478413690945710)) (node (node (lf 11208532131) (lf 131956428636256) (lf 11208532131) (lf 11208532131)) (lf 103916399648923) (lf 52233044189211) (lf 1720444884832075838)) (node (lf 128104984289445) (lf 140200686117051) (lf 15772475619) (lf 3375413))) (node (node (node (lf 117108525703317) (lf 3506559) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 50032947060803) (lf 139104396091627)) (node (node (lf 12684894365) (lf 1523770) (lf 12684894365) (lf 12684894365)) (lf 35737953558553) (lf 1080987069898670284) (lf 132507057856689)) (node (node (lf 99517145063587) (lf 136355146301546) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860085) (lf 68725718605909) (lf 3260675)) (node (lf 129204361732267) (lf 9371810785588751483038) (lf 131407277777063) (lf 3375425)))) (node (node (node (node (lf 11275534473) (lf 3457383) (lf 11275534473) (lf 11275534473)) (lf 11611234469) (lf 869298094524989600) (lf 66527500509225)) (node (node (lf 18143619768341) (lf 102265856147496) (lf 18143619768341) (lf 18143619768341)) (lf 12148170915) (lf 7315529805) (lf 69826438324327)) (node (node (lf 12819095703) (lf 123158724870216) (lf 12819095703) (lf 12819095703)) (lf 106115288719513) (lf 117112082825364) (lf 16712007864)) (node (lf 127004935774371) (lf 139101174472885) (lf 123710025195727) (lf 3178773))) (node (node (node (lf 13825851550) (lf 3441009) (lf 13825851550) (lf 13825851550)) (lf 7449468971) (lf 112163609419970) (lf 1117024664621220008)) (node (node (lf 50031738724379) (lf 109963242962996) (lf 50031738724379) (lf 50031738724379)) (lf 103915996881045) (lf 7449731143) (lf 140203773485287)) (node (node (lf 123708011454617) (lf 139652204838996) (lf 123708011454617) (lf 123708011454617)) (lf 9150449853405433594024) (lf 991305) (lf 68726792364093)) (node (lf 57727649128485) (lf 69823350956087) (lf 15101313232) (lf 3162407))) (node (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 1646665) (lf 1071986469458690250)) (node (node (lf 1946378261) (lf 1490998) (lf 1946378261) (lf 1946378261)) (lf 105015642742935) (lf 12396644407632502292552) (lf 62129722695761)) (node (node (lf 11476983971) (lf 1884262) (lf 11476983971) (lf 11476983971)) (lf 105015911211163) (lf 104576584825608357357961242) (lf 14093884496544365527102)) (node (lf 128104984289417) (lf 140200686117039) (lf 15772442787) (lf 3522869))) (node (node (node (lf 954848893111279762) (lf 100065759117336) (lf 954848893111279762) (lf 954848893111279762)) (lf 132504104607917) (lf 58829979607107) (lf 139104127639725)) (node (node (lf 2214846487) (lf 136351925076026) (lf 2214846487) (lf 2214846487)) (lf 66524279136281) (lf 5704933443) (lf 1085498367919390896)) (node (node (lf 94569275629730) (lf 138554572243056) (lf 94569275629730) (lf 94569275629730)) (lf 68723839311925) (lf 68725987057741) (lf 3482023)) (node (lf 102816082649251) (lf 35738222010417) (lf 1071984270166999238) (lf 3547567)))) (node (node (node (node (lf 147339658756124) (lf 3391851) (lf 147339658756124) (lf 147339658756124)) (lf 12685025453) (lf 13624713411) (lf 132506789404841)) (node (node (lf 101715094462613) (lf 119858042454056) (lf 101715094462613) (lf 101715094462613)) (lf 12282388627) (lf 15906480331) (lf 69826438291535)) (node (node (lf 1318945) (lf 131954818023496) (lf 1318945) (lf 1318945)) (lf 136901614297241) (lf 14295793812) (lf 16712007864)) (node (lf 100617059360931) (lf 139100905971869) (lf 140202833862815) (lf 3211543))) (node (node (node (lf 3422724115) (lf 3391859) (lf 3422724115) (lf 3422724115)) (lf 11879702699) (lf 1630279) (lf 109412288176133265261609002)) (node (node (lf 10404368998033204142098) (lf 126455917625396) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846776247694688404) (lf 14027448519) (lf 140203773485231)) (node (node (lf 1008911880453062808) (lf 128657491050586) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 34638710399027) (lf 8120868937) (lf 14020088513050138345532)) (node (lf 97318121824421) (lf 69823216705583) (lf 123709957996704) (lf 3457321))) (node (node (node (lf 46732801155093) (lf 3441021) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446953) (lf 128107132035269) (lf 1071985919098699946)) (node (node (lf 4093911069) (lf 136351656640566) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 132505178595529) (lf 13577312605488510795824)) (node (node (lf 15235113123) (lf 2064508) (lf 15235113123) (lf 15235113123)) (lf 855787295844155546) (lf 122610245001371) (lf 17114579134)) (node (lf 8560118005452542083208) (lf 140200551866551) (lf 56631493189671) (lf 3473719))) (node (node (node (lf 3691192343) (lf 116558433779736) (lf 3691192343) (lf 3691192343)) (lf 1080969475564880044) (lf 129206375243971) (lf 1135039063399415980)) (node (node (lf 4228112411) (lf 116561118134336) (lf 4228112411) (lf 4228112411)) (lf 31339638497305) (lf 679955) (lf 811091)) (node (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (lf 68723570810909) (lf 105180088500219139439820828) (lf 3211529)) (node (lf 837765199746654370) (lf 11806208975238511067168) (lf 1071984270166769830) (lf 3342673))))) (node (node (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 106115691323553) (lf 62129454243881)) (node (node (lf 100615582834835) (lf 128653061865496) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 129207314768067) (lf 62129856929895)) (node (node (lf 10805829787) (lf 128655746220096) (lf 10805829787) (lf 10805829787)) (lf 66524816023577) (lf 14295916691) (lf 1859763)) (node (lf 56628540137507) (lf 103916399665325) (lf 69825498701903) (lf 3293453))) (node (node (node (lf 385055) (lf 3309933) (lf 385055) (lf 385055)) (lf 8707709976289488486564) (lf 15235342531) (lf 136905372803241)) (node (node (lf 101715631349897) (lf 131952670539816) (lf 101715631349897) (lf 101715631349897)) (lf 11363464596172608782356) (lf 1695823) (lf 132507192090831)) (node (node (lf 106113677910173) (lf 123159530176596) (lf 106113677910173) (lf 106113677910173)) (lf 136901614280873) (lf 794709) (lf 8523833451)) (node (lf 1035923583082487970) (lf 9298010295745849426076) (lf 1144037465621479582) (lf 3178785))) (node (node (node (lf 10403094675) (lf 3375481) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 127007083520195) (lf 131407546245323)) (node (node (lf 102815008776339) (lf 139650057355316) (lf 102815008776339) (lf 102815008776339)) (lf 11437260579666835947542) (lf 16040714443) (lf 8855513644349823500462)) (node (node (lf 3422871587) (lf 1835104) (lf 3422871587) (lf 3422871587)) (lf 105016045559979) (lf 8120967193) (lf 16980476092)) (node (lf 128104984289447) (lf 106115691405495) (lf 6913024035) (lf 3178801))) (node (node (node (lf 117108525670547) (lf 3408255) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783085) (lf 1044949476249747592) (lf 68727060930637)) (node (node (lf 10537361557) (lf 116560715481146) (lf 10537361557) (lf 10537361557)) (lf 31339772813337) (lf 132506252353737) (lf 132507192074449)) (node (node (lf 1315075283132653602) (lf 138553901154406) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 68723839311931) (lf 120410617757850) (lf 3195139)) (node (lf 10994520702001000833058) (lf 7084410014100092207262) (lf 13208364209366475784230) (lf 3522875)))) (node (node (node (node (lf 40134926082057) (lf 3359079) (lf 40134926082057) (lf 40134926082057)) (lf 7315234853) (lf 869299194305118368) (lf 66528037642313)) (node (node (lf 100066162573463) (lf 139648178307096) (lf 100066162573463) (lf 100066162573463)) (lf 3691405347) (lf 6241755211) (lf 62129856897071)) (node (node (lf 10671579287) (lf 139650862661696) (lf 10671579287) (lf 10671579287)) (lf 101717107974297) (lf 51132995624981) (lf 8121032761)) (node (lf 10847144912193109418018) (lf 139100906021021) (lf 69825364451359) (lf 3244303))) (node (node (node (lf 1433759) (lf 3309935) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 117111478853827) (lf 1117024664621465768)) (node (node (lf 828750302635278472) (lf 100067638165556) (lf 828750302635278472) (lf 828750302635278472)) (lf 103915996995733) (lf 6375989323) (lf 132507192058031)) (node (node (lf 106113677893785) (lf 131955623329876) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184537) (lf 794697) (lf 8255266875)) (node (lf 1384489) (lf 35738356244511) (lf 6510338129) (lf 3195173))) (node (node (node (lf 12013756563) (lf 3473785) (lf 12013756563) (lf 12013756563)) (lf 16040583343) (lf 126457260597442) (lf 131407411962027)) (node (node (lf 837756402579759250) (lf 116560447045686) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015777091751) (lf 8781650092566125297862) (lf 1974385)) (node (node (lf 11476967587) (lf 136354475212896) (lf 11476967587) (lf 11476967587)) (lf 103916399583387) (lf 51133398278219) (lf 1720444884831944766)) (node (lf 101716168319113) (lf 106115691372719) (lf 15504007363) (lf 3391797))) (node (node (node (lf 117110136316053) (lf 3539327) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607919) (lf 58829979623499) (lf 132507057873101)) (node (node (lf 12684861589) (lf 126456320278586) (lf 12684861589) (lf 12684861589)) (lf 66524816023607) (lf 1728595) (lf 1085498367919587536)) (node (node (lf 99517413499043) (lf 138554169589866) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860077) (lf 68725718605901) (lf 3293443)) (node (lf 102815948431523) (lf 9371810785588483047582) (lf 131407143526599) (lf 3408193)))) (node (node (node (node (lf 13423018121) (lf 3539303) (lf 13423018121) (lf 13423018121)) (lf 12684992683) (lf 5033746499) (lf 13282160193960348811304)) (node (node (lf 2214797333) (lf 105564391079976) (lf 2214797333) (lf 2214797333)) (lf 12148170899) (lf 7315628109) (lf 61030076833839)) (node (node (lf 14966579351) (lf 1638472) (lf 14966579351) (lf 14966579351)) (lf 136902151184567) (lf 14295908500) (lf 2039992)) (node (lf 100617059377319) (lf 139101174472877) (lf 140202833862875) (lf 3195157))) (node (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 116561655931074) (lf 1925227)) (node (node (lf 50031738740763) (lf 116560312827956) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571364) (lf 7449862223) (lf 131407411994831)) (node (node (lf 864779649745649816) (lf 123159932829786) (lf 864779649745649816) (lf 864779649745649816)) (lf 9150449853405433495704) (lf 598041) (lf 1711436586065690716)) (node (lf 89464347826477860678582308) (lf 69823350956079) (lf 123709957996704) (lf 3227943))) (node (node (node (lf 29138736029715) (lf 3375485) (lf 29138736029715) (lf 29138736029715)) (lf 62125695688745) (lf 5436416071) (lf 1071986469458690218)) (node (node (lf 4093878299) (lf 126456051843126) (lf 4093878299) (lf 4093878299)) (lf 855785096552530086) (lf 114912858317001) (lf 62129722499121)) (node (node (lf 12013854883) (lf 1917034) (lf 12013854883) (lf 12013854883)) (lf 102816351084699) (lf 104576584825607806998102042) (lf 140203773386943)) (node (lf 6789194545579406164104) (lf 140200686117023) (lf 1053968771877191842) (lf 3359031))) (node (node (node (lf 954862087519248530) (lf 102264782405656) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607913) (lf 120410416455883) (lf 139104396091597)) (node (node (lf 4228128799) (lf 138550948364346) (lf 4228128799) (lf 4228128799)) (lf 35737953542185) (lf 5704933395) (lf 1085498367650955440)) (node (node (lf 98967322140834) (lf 139654083887216) (lf 98967322140834) (lf 98967322140834)) (lf 68723839311917) (lf 68725987057693) (lf 3547567)) (node (lf 129204361715875) (lf 96716463925156082222497824) (lf 1071984270166999206) (lf 3457359)))) (node (node (node (node (lf 1417373) (lf 3441003) (lf 1417373) (lf 1417373)) (lf 15906250925) (lf 14161584323) (lf 136904835915977)) (node (node (lf 88520954929289) (lf 123156577386536) (lf 88520954929289) (lf 88520954929289)) (lf 12550824099) (lf 14027432133) (lf 69826438291503)) (node (node (lf 35736342749209) (lf 136352864600136) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703145) (lf 778311) (lf 8523849851)) (node (lf 127005338427555) (lf 7084401006900703232156) (lf 140202699612367) (lf 3162395))) (node (node (node (lf 5570207763) (lf 3424627) (lf 5570207763) (lf 5570207763)) (lf 11879702695) (lf 6912811079) (lf 109411845445267746617638954)) (node (node (lf 102815008792731) (lf 128654940913716) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163456660) (lf 14966989007) (lf 140203773452495)) (node (node (lf 2617548835) (lf 131956025983066) (lf 2617548835) (lf 2617548835)) (lf 34638710399019) (lf 5704851481) (lf 2072812)) (node (lf 101716168335525) (lf 69823216705567) (lf 15101198496) (lf 3162411))) (node (node (node (lf 46732801187861) (lf 3473789) (lf 46732801187861) (lf 46732801187861)) (lf 11215908654132681343016) (lf 128106595131529) (lf 1941613)) (node (node (lf 6241394717) (lf 138550679928886) (lf 6241394717) (lf 6241394717)) (lf 855784546461073558) (lf 132506252353743) (lf 13577312605488242360368)) (node (node (lf 8338730055520019054755) (lf 2080894) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 846779546229620890) (lf 120410684874907) (lf 140203706269886)) (node (lf 8560118009301034123400) (lf 140200551866543) (lf 13208364209916567371846) (lf 3522871))) (node (node (node (lf 3691175955) (lf 119856968712216) (lf 3691175955) (lf 3691175955)) (lf 1080969475564880040) (lf 129207314784459) (lf 1080994218401956012)) (node (node (lf 6375596059) (lf 119859653066816) (lf 6375596059) (lf 6375596059)) (lf 66524279119913) (lf 6107586627) (lf 811059)) (node (lf 30239321546787) (lf 106115557187765) (lf 1826911) (lf 3178765)) (node (lf 1053937981860438178) (lf 11806208974138999439392) (lf 1071983720075411622) (lf 3408215))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x253a4bfc0e70049 0x249a4c0c9310a4e 0x26044c1c52b0a62 0x261629889469303) (w 0x256c4aa860312b1 0xba417788b2930f 0x232c17d88ae9313 0x14d4466498b9312)) (q (w 0x14c429a8914931b 0x232c1828892931f 0x264e17d88ca9323 0xaea4cac06f0a31) (w 0x17ea4cbc00b02da 0x180c38849998336 0x108420e86549337 0x267e3b9885c933b))) (q (q (w 0x1e3401649a18e6e 0x1d9c42a878c9347 0x6244d2c003005a 0x120421549a7830e) (w 0x26ae1ba87389353 0x26624d6c3bb0e99 0x167c2b049998e0e 0x19cc01249af890a)) (q (w 0x203c2ef49b18cea 0x26d643287d69367 0x214c3bf49b7908e 0x26e6001801d0ec6) (w 0x174c4ddc5d50015 0x26fe3b18002937b 0x1e024e0c6870bc1 0x1e343b4c01d0ed2)))) (q (q (q (w 0x270e35d80348f03 0x11fc01249c58d7a 0x89424e8024938f 0x2a4e4c6570cba) (w 0x273614f89cb8542 0xe3c4e7c38d0049 0x274e1c789b093a3 0x142c4eac5090015)) (q (w 0x1c2a4ecc56713af 0x1f3c15349db8b9a 0x167c01a49dd8ee2 0xb124f0c5a113bf) (w 0x1f416349e3830a 0x279e066856293cb 0x1f7440ac8391029 0x20403f89a693d3))) (q (q (w 0x27ae42d8848934f 0xd24f6c6b10eb1 0x158a4f7c3e107be 0x1cfa4f8c709069a) (w 0x12742b349f3893a 0x27de0fa836093eb 0x121c4fcc1fb0015 0x27f6127803493f7)) (q (w 0x206e42b88651035 0x17ea4ffc6ad0069 0x1972500c1950c42 0x132c01a4a0383f6) (w 0x132c4fe4a058d82 0xfec04a82c693fb 0x1f343f687db054e 0x218c43487790ee6))))) (q (q (q (q (w 0xe440124095850a 0xa1c1b682a4940f 0xa4418882da9413 0x27ae4f587ce9417) (w 0x1c5a506c84d10d1 0x1de43f04a0f862e 0x1c523f0c3410ef3 0x21143db4a11862e)) (q (w 0x212c42688348f6f 0x285643288629427 0x28663a68a17908e 0x9250dc3270e31) (w 0x1ddc3ea4397872e 0x287628185628fab 0xb6250fc2770829 0x2042510c2910616))) (q (q (w 0x216c42c47718ee2 0x1cec512c8491447 0x28a6355875a944f 0x1884515c32d0e29) (w 0x28be2188512945b 0x20ea518c4850ad1 0x28ce38187cd10ca 0x1cea3bac7750f79)) (q (w 0xc4416c47bd86ce 0x20542f04a358522 0x28e614c82d8946f 0x1d2a51dc2770825) (w 0x285c3a74a3d8d22 0x1e8642a87a0947f 0x1e3601680bd0f1a 0x29063a784b70e99)))) (q (q (q (w 0x286a521c11907dd 0x21343f84a458c56 0x214c3cf4a479096 0x1dce3b9884a8f3f) (w 0x1f5e3eb88650fd9 0x179a524c4330a25 0x189438945e78d2a 0x2836506874c9497)) (q (w 0x28664cd868b1431 0x1f3a526c6790049 0xc8c38b47cf90b6 0x29463e787ee949f) (w 0x1c4a529c3110e2d 0x92c01a4a558c32 0x296635f875894af 0x296e14c83dd06b5))) (q (q (w 0x28e252ec19b0bed 0x267c3e84a39878e 0x297e1e98a20933f 0x1cea526c6771499) (w 0x21343dd4a61933e 0x298e34e874a8f77 0xd82532c3950e85 0xc4438c4a67819a)) (q (w 0x29ae1b6834294d3 0x29b6149837f056d 0x287a537c6770049 0xc7c51d4a1f863e) (w 0x29ce21f85de94e3 0x29be1ce839b14dd 0x1fa226cc4d90949 0xb41e28791105a)))))) (q (q (q (q (q (w 0x1fa64268800878b 0x1d62400c3b50e9d 0x285442b4a758d4a 0x17d253cc73714ef) (w 0xca438a4a7b8b9a 0x29fe194871694fb 0x2a062e0817d0bed 0x782541c3b50e99)) (q (w 0x90c3774a8584e2 0x1abc4ff4a878df2 0x2a2622485f493ff 0x2ba545c3950571) (w 0x1d72546c32b026a 0xe643a14a8f87a6 0x19e433b80251523 0x1abc37b46798e7e))) (q (q (w 0x245c30988a09527 0xf5c4fe4a9592b2 0xb5a54bc7590eba 0x67c2fb4a998626) (w 0xe641cb4a9b8d5e 0x2a760cd81de872f 0xe861d1801f0741 0xe8e20e849b0871)) (q (w 0x20ba3a8c3b10ea1 0xb435087931016 0x2a7e02e82a6905f 0x26fa550c3750e75) (w 0x268442547658eca 0x1dfe3bf801c9097 0xa924d0c6230be9 0x26fe17d828706ca)))) (q (q (q (w 0x2a0a551c36507f5 0xb1a541c7270d2a 0x21944d94aa5850a 0x10fc26986d91062) (w 0x1e063c0802c9367 0x1f6a3b3c8550ecd 0xb1a506c2c5141a 0x2aa603e8aa7875a)) (q (w 0x1782555c4fb0ec9 0x134c36c4aad8d2a 0x2ac614682c6955f 0x177a559c5850e95) (w 0x1ddc3f94ab58d2a 0x21bc3f9c3fb0eef 0x2ae62eb870a956f 0x17fa55dc1a10bf5))) (q (q (w 0xc6c16d4abd8342 0x2b0628580ce957f 0x1c2a561c6890e95 0x97436d4ac582a6) (w 0x2b2602880d0958f 0x2b2e0c2825d0371 0x2b3600280070bad 0x204a567c5cd0ca9)) (q (w 0x2b464348813909a 0x21a43edc84d0fb5 0x200456ac2c515a7 0x1dc441e4ad7876a) (w 0x1dc60c287030bc2 0x2b0a56cc1850bc1 0x193c1b04ac38e4e 0x2b6e566870a8c9f))))) (q (q (q (q (w 0xcd619a806f066d 0x1d6a56ec0690579 0xa141524adf8756 0x1a1c2e185de95c3) (w 0x212e425871095c7 0x1cdc572ca770e95 0x2ba653b873a95cf 0xd6a575c06f0161)) (q (w 0x1b2c32a4aed8526 0x20c6432883095df 0x1c943de486390c6 0x1c941b6873a8f7b) (w 0x1c84330873695e3 0x1e3e3c7802c95e7 0x269e16389a70589 0x20da57ac3b10e99))) (q (q (w 0x285c38848379072 0x2be60ca85f695ef 0x1d3a57dcad10e95 0x285c3a54af795ee) (w 0x2bf64e6870a942f 0x105257fc32b0815 0x13c0674b018626 0x2c1632983609607)) (q (w 0x1f7a583c7270e99 0x1f6c16347df8fea 0xa1455082e310ba 0x2c2e32985689613) (w 0x1cda586c2990e15 0x1c7c5594b0f8e3e 0x2c464f482c49567 0x2bc05880450121)))) (q (q (q (w 0x2c5614382a49627 0x2932415c8531055 0x10742454b1781de 0x1e2e429878a9633) (w 0x158c2b284290915 0x2c6e1ea80348853 0x2c7614382851191 0xe7a58fc3e30069)) (q (w 0xf5c01a4b21843a 0x9b435986f69647 0x1acc1ef875a964b 0x2ca652b85fc964f) (w 0xb1241ec83d0e05 0xbac595c28d075a 0x23c41b38906965b 0xadc0778074965f))) (q (q (w 0x4641f64b318576 0x84011839e9667 0x7440e78468966b 0x2ce612481fe966f) (w 0xd641af83db1591 0x2aea564c2990e16 0x164c3a74abb8ba2 0xfac01783e89677)) (q (w 0x3a44f9802487d3 0x28741f5c561044a 0x19fa59ec5030e86 0xb7a59fc021003e) (w 0xec44654b418342 0x2d164d6874d1687 0x2d1e14683bb0685 0x1f1a5a4c19b05ad))))))) (q (q (q (q (q (q (w 0x2b6a3e3c02d0f16 0x8c33e4adb80a2 0x3a44e4467b8cf6 0x20ca33ec36106b2) (w 0x2d2e36d87391446 0x24925a6c4e70ded 0x45c01a4b4f89f2 0x203e418880e96a3)) (q (w 0x4e2418c01703c1 0x5e25a9c10701ca 0xd8c2064b55829a 0x2d660fd835896af) (w 0x4e25adc6950e95 0x216439c4b5d821a 0x15ac39b485990b6 0x2ba5b0c72316bf))) (q (q (w 0x218c36d4b638026 0x55c0aa835896cb 0x2da6315871c96cf 0x1ce23b3c7670005) (w 0x6540bc4b6b8e3e 0x2dbe53b8af296db 0x24925b8c3850e85 0x198439c4b738ad6)) (q (w 0x2a5bbc72116eb 0x202c3c340c7818e 0x31c1ad4787803a 0x2dee211844c96f3) (w 0xa9a5bcc9cd16f1 0xdf41534b7d81c2 0x16243a7405b80b6 0x8ec11c82c496ff)))) (q (q (q (w 0x2e061be873a8473 0x8640ff4b838aee 0x1e2e3c5802c970b 0x2e1e33786710049) (w 0x2e2635486a70069 0x21225c5c11306b5 0x394207485990b2 0x207642d881c971b)) (q (w 0xa943e8c84d0fa1 0x2e4600980b0971f 0x2792410c8391041 0x4c2334b9385ce) (w 0x173435b8654972b 0x88c5aa4b97890a 0x6b25aac1e103be 0x8c1d44b99829a))) (q (q (w 0x48417c83fa9737 0x2e7e14c8b48973b 0x59c3b188530f59 0x17142e387638006) (w 0x2c6624d8b189743 0x1d325d1c32314d9 0x1c7c4d54ba58e3e 0x28062e88a00974f)) (q (w 0x2a6a4d6c72b1359 0xcc45b14a9b8ba2 0x2d0614d8b409753 0x179a5d5c33116d1) (w 0x1cac3a845e78b86 0x2b6e0278ada975b 0x280a04ac2e70129 0x1dac0014a038baa))))) (q (q (q (q (w 0x1db63b680028ed7 0x72001c76f0005 0x1e0c00e476f8f0a 0x763c4801c8f07) (w 0xb23c2c7910059 0x1fdc25c402d8f26 0x1e2642087028973 0x1c0a3c8c83b0e05)) (q (w 0x210c3814793907e 0x12e641c84b88e07 0x1f9a3fbc80d100d 0x219440147e78fea) (w 0x1e4643287908feb 0x20123f1c85b0fc5 0x216c41e480390b6 0x1e4e4268792900b))) (q (q (w 0x1efa3dac8530f69 0x21543cb47bf90a6 0x1ebe42a87ae8f2f 0x20923e0c8550f81) (w 0x21143cc480790aa 0x1ec642287b08f33 0x1db23b5c8450ed5 0x20b43b7476d905a)) (q (w 0x1e1641687848edf 0xb2001c80b0005 0x1fac3e5402d9016 0x763f5801c8f97) (w 0x61416287d707f1 0x1fae14683ad05d6 0x5ca405c29d0015 0xc0c1ff4173842a)))) (q (q (q (w 0x86432e480d8242 0x121c21548258caa 0xeb417583f8905b 0x20ee30f87189073) (w 0x121c23f84350a25 0x8840ba483d8a06 0x1a441fc2bb0572 0x235418e88829083)) (q (w 0x211630887109087 0x1a0a0b9c14f02e5 0x33a426c655104a 0x14cc44548538042) (w 0x2bc445d4855929e 0x1414b884090b7 0x1074218884c9083 0x2ebe109865690cb))) (q (q (w 0x2ec614b85070e15 0x2ece29885391101 0x2ed64a3856b1271 0x21d25dbc66112ad) (w 0x21c25dcc30305d6 0x2ee65dc889305da 0xae415f829502e9 0x2ef6308895a9777)) (q (w 0x21525dfc5cf0be9 0x10bc23148559766 0x2f0621984629767 0x253c4458545123d) (w 0x24542a3887a8a8b 0x150c2a488808a8f 0x1c2a2a2c5450a8e 0x253e28285478ba6)))))) (q (q (q (q (q (w 0x2f0e392871f11f1 0x168e2d380310b45 0x169e2ea82950e15 0x1b2c5e2c02f0b51) (w 0xeec3a74bc7899a 0x2ede5db89589793 0x2f2e47188011191 0x17445e6c5cf0015)) (q (w 0x2f4608980ce979f 0x23625e9c6870c75 0x2f565e488db1586 0x2d0e3a78bc91685) (w 0x2f5e1d883bb1195 0x2ab25a1cb431795 0x1c8449e4aad8b86 0x13242294bcb8e46))) (q (q (w 0x1324262842a97b3 0x1c9439088f097b7 0x2f7e30d85f497bb 0x2f8632e882503f9) (w 0x19525f1c033098a 0x2e1c32b4be5970e 0x67c2ff4be783f6 0x924126815e97d3)) (q (w 0xbd4179887097d7 0x224c184887497db 0xe4c15c4bed97da 0x7ec33e4bef80e2) (w 0xeb41b383f88cfb 0x2fce0f6865897e3 0x25125fac28d0589 0x24da5fbc9530b02)))) (q (q (q (w 0x2fde5fb85850b16 0x23a25fcc72b1685 0x224a474c72b0e52 0x22ba5fdc89105d2) (w 0x2fee5fd82f305fe 0x22ca5fec3b11205 0x22425ffc89705fe 0x2ffe5ff830505f6)) (q (w 0x160649c8581128d 0x219a51bc185146d 0x69a600cbc9100a 0x149c4a34c038536) (w 0x301e1cc89b0980b 0x24a2604c73f0e86 0x1cc44a24c0b980a 0xcbc38b4c0d8e56))) (q (q (w 0x30461438804981f 0x1c4a3f5c25d0fd5 0x2e44dc4c138c3e 0x305e18e8716982b) (w 0x1c5c18b831d10f1 0xefc1de87809833 0x256430c89549837 0x1c544ab8ac30d2a)) (q (w 0x235448183171812 0x1d3c5e4874b0762 0x307e12b86de983b 0x303c610c5331105) (w 0x309642187169847 0x2c541fc81b1058a 0xec417b8365173a 0x1f6c3bb8c231206))))) (q (q (q (q (w 0x3074434886f0fa2 0x257c143898512b6 0x257445089471176 0x11325cecbf7181a) (w 0x219c3a54c0d8996 0x309e1dd82c6983b 0xfe238ec32f0e39 0x21ba614c25d05ee)) (q (w 0x14bc4884c2b8eee 0x14a448a4c2d8a4e 0x246a616cc2d124e 0x2692617c96b09a6) (w 0x30c628084ff016e 0xa92619c1851559 0xda61b48c3582ca 0x25ca61bc25d07f1))) (q (q (w 0xfe261cc8a91852 0x1c4261dc9bf036a 0x6044d24a17942e 0x13fc4024c3d8306) (w 0x240a2e4c5c9187f 0x185448b4c418cf2 0xec41828af69887 0x1406280876a95ef)) (q (w 0x1c5c481832f1105 0x13d427b8764988b 0xda6143836889eb 0x145a27bc7e710dd) (w 0x11c5e84c478a06 0x944f985671893 0x140c59e8c4701de 0x2cf63a1873f044a)))) (q (q (q (w 0x2c6227bc4f70685 0xcec59e4c4b898a 0x1cfc1f58562989b 0x8d43c643eb8e86) (w 0x257462689288f1b 0x15428b4b9d973a 0x146a626c7d1054e 0x27cc25185671892)) (q (w 0x21a21ccc399072e 0xbfc4ad4c49989a 0xd1401d80bc989b 0x313e3d087c103d2) (w 0x314615380d50685 0x59a629c72b12bd 0x17c1534c558f62 0x21c202fc28706d6))) (q (q (w 0x7c432b4c5780fa 0x306446a4c598baa 0x316e34489569833 0x1a2c4824c5d92b2) (w 0x202e14d880a98bf 0x318648783ad11c1 0xd25cec5271739 0x5540fe4c63879e)) (q (w 0x2e765ce894698cb 0x319e460868b1179 0x1d0c281839907d5 0x7a41a243998e7e) (w 0x31ae40a878898d3 0x17c15380590179 0x5040b34c6d850e 0x1de4636834298df)))))))) (q (q (q (q (q (q (q (w 0xa1c42e88570fa2 0x81c3f087cc98e3 0x15ec3bf87e186d2 0x31c457887390af2) (w 0xdb43c2878b0f4a 0x1e7c3bf4785850e 0x2bc41a1857918da 0x288c3f1805f06d2)) (q (w 0x290443488670fa2 0x17e143836d0f0a 0x1dbc01d87a50179 0x31b61438369054e) (w 0x256a638c1631371 0x209c3354c738a62 0x18e40f44c758f0e 0xec41dd8c1898ef))) (q (q (w 0x1f8260ccc730a66 0x1a4c33547e1850e 0x31b41a14c798d36 0x21a443387d10fc6) (w 0x268c4138c790e9a 0x15d43f087690f0e 0xa1c1b68af10e72 0x1e3263cc5870b12)) (q (w 0xd0c1a0874d00ae 0x1f443bc8a15054e 0xdb463c885d10ae 0x1e362c38589050e) (w 0x215c3e8877918a1 0x182628cb8310ba 0x2f43d187990f1a 0xd0c3a7803b0b12)))) (q (q (q (w 0x1f443bc8a15054e 0x31423c6c85d10ae 0x31e43d1c28706da 0x3144624874e98a3) (w 0x1e8c3c6828706da 0x140c2a5828706da 0x1c5c4ad478d9252 0x314617082ff1893)) (q (w 0x1e3619d8bc30f1a 0x15d463ccc550f05 0x2bc41a082030282 0x1f4451187e3162a) (w 0x16143a7886910ce 0x1e8e143836d0f46 0x401d81670551 0x18463782a898f7))) (q (q (w 0x31be180820718f6 0x1ec463787171151 0x15d410387830f32 0x2e0c39c83430682) (w 0x1f4451187e315e2 0x16143a7886910ce 0x30643c687a305c2 0x2e741b6833b1786)) (q (w 0x20223c6cc05050e 0x1f923d1c57d0ede 0x3841a182a70fa2 0x125c3f087a301b2) (w 0xa1c1b68af10e72 0x1e363c689468fc3 0xd14402823318ed 0x31b2637c03b007e))))) (q (q (q (q (w 0x1e344af4c7b81fa 0x3ec02080bc8f1b 0x2bc453b874e8083 0x306449c856b0b06) (w 0x1e3419d8b9d1786 0x1e363f18c6e81f7 0x28541a1854d0e9d 0x2e7642488470fc6)) (q (w 0x2dca07dc0fb128d 0x11b42a94b738ae6 0x3ee07d895e88db 0x4861b3812107f5) (w 0x22ea274c49909d1 0xec409040fb81f6 0x30661468c268243 0xd0260fc693183d))) (q (q (w 0x309e1b78739040e 0x195a637c4230015 0x1f040f44c7d83c6 0x1da2640c9a318ff) (w 0xdac5be4c83892e 0x26c43a3436b850e 0xc41b1848b16fb 0x33c20e849b054e)) (q (w 0x158402a80e7008e 0x140c2898517143a 0x1c444db8bf4990b 0x1ca4dbc60b030a) (w 0x255a643c0e7008e 0xb5a53dc95514f6 0x121c0054c89833a 0x323608985669917)))) (q (q (q (w 0x2a647c42f0015 0x1ae401a4c918342 0x17fc64ac6b71927 0x32662ea870a992f) (w 0xeec4f24c9b8536 0x327e0328bce993b 0x7a261dc3651875 0xa743854ca18f7e)) (q (w 0x17042f04ca38a16 0x31ce6398946994b 0x1582653c2ff1141 0x130c2454c8d991a) (w 0x32ae1b182a69953 0x2a656cbd10acd 0x12f42764caf8a0e 0x32ce1d8874e9963))) (q (q (w 0xec4614c3651851 0x32de3458954996b 0x7a265cc52f122d 0x1f1265dc34502c6) (w 0x15ac5784cbd8f0e 0x33063008718997f 0x32ea661c50317ed 0xa9a63dca0918f6)) (q (w 0xbf454f4cbb933e 0x331e3128718998b 0x31fa664c99f15e1 0x8d463fc9a30d12) (w 0x29043a6816301fe 0xdb41438c7a9997 0xa9a63dc7870f8a 0x52c63b4ccd8fa2)))))) (q (q (q (q (q (w 0x31de11681b88297 0x1074667c49b0869 0x1782669c51319a3 0x318a0c0c5c70302) (w 0x83c39c4c6387a2 0x335e334873899ab 0xa6c6444cd986de 0x48618181209913)) (q (w 0x25e44ba82ff1089 0x25cc61d890899b7 0x242c1b28c389877 0x30ee3bb8c3a9873) (w 0x30da66ecc8511f9 0x332c1a04cdf86ca 0x28541b48b150686 0x1fbc3f687d10fc6))) (q (q (w 0x337447f4ccb8fe2 0xa1c19d858b0a56 0x21243e783b10afe 0x242c17f86110e22) (w 0x14ac47e4cdd8762 0x1ddc61c8cdf19c3 0x21144ad4ce390a2 0x24e46428ce319cb)) (q (w 0x33742bf82870676 0x30e2671c58b12b2 0xbdc4854c39908a 0x1fbc61c4ce785fe) (w 0x30e63ea87cf10a2 0x1d3a674c47f09d5 0x1cac1d88cdf1856 0x33b629a88fa99d7)))) (q (q (q (w 0x255a63fc0ff18fd 0x14ac4944cef9812 0x28545618cee99e3 0x33be17f8845108e) (w 0x33ce26a801d0ff9 0x25644ae8cef12b5 0x33d62e1880499df 0xcec4948c851271)) (q (w 0x211442487cf050e 0x1dec0084c8585fe 0x162c2958c848ef7 0x25644ad895d0afe) (w 0x1f4461d4c8599de 0x2bdc3a7886910de 0x339c39589090762 0x2bdc675890295ef))) (q (q (w 0x33ac4854af799ce 0x2bde6738af712e6 0x25646718cdd1871 0x337a57bcce715ee) (w 0x243466d83b1148e 0x32146738af712ea 0x4d418a840e948f 0x30e629a891695ef)) (q (w 0xef461dc6930e99 0x30e44ad4c858e56 0x332e6658cde99b7 0x228266ec7f909a9) (w 0x1a2c4b04a47948e 0x255a66fc74b1586 0x1f46224ce39586 0x23541dd82e5058e))))) (q (q (q (q (w 0x1f6c50783f3050e 0x25746048ce310d2 0x33aa523ca4712b2 0x338e4ac890305ee) (w 0x339e21184c30899 0xe5a523ca4719c5 0x1cfc3a185b50942 0xe7a671c95d0afe)) (q (w 0x1d0c0768ceb844a 0x1c5a677c5b90e7e 0xcec6774cf785c2 0xbdc6654cef8afe) (w 0x25d448683b106ca 0x3ec5238ce319de 0x13aa523c72b050e 0x12fc24f871308ba))) (q (q (w 0x332e28e85bf0b72 0x16e254fc2f9153d 0x291c4504ce3826a 0x2e405a8060948f) (w 0x1f544288ce499df 0x33e63f388608fab 0x33ee42b87f50aa5 0x33f62b785711835)) (q (w 0x1ce41b586671835 0x21144248a2315e2 0x1a441b4836d0e56 0x1dcc6268ce499ff) (w 0x1d2a672c74f10d2 0x21144238a1519fe 0x31343ea895b0e56 0x291c395895919ca)))) (q (q (q (w 0x1efc2a68c688fab 0xdb4395877f18f6 0x31b2626c36b050e 0x31341a18b9d01fe) (w 0xdac333866102c6 0x1ce466c82a5190a 0x1f3c3f18a1515e2 0x211442488471446)) (q (w 0xdb4395828705fe 0x1e125cec95912b6 0xd0c6428a4101fe 0x1cac1438779142a) (w 0x13dc64240ff86da 0x1cac143805f18da 0x21bc64244f786da 0xd0c3b487e71346))) (q (q (w 0x33642a6856f0ae2 0xdb4395828715e2 0x1f523c2c58f0b1a 0x9ea3eaca47173a) (w 0x5140db47e7843a 0xb43e24b9d82c6 0x1b445ce8c80989b 0xd143a586910da6)) (q (w 0x1f343ba8779142a 0xa1c1b580d90fa6 0x1f4e1de83bf0e56 0x1b5436b80990371) (w 0x10642e284b9031e 0x18427f84710f26 0x58c3c6856d0ed6 0x1f8c50482a718f6))))))) (q (q (q (q (q (q (w 0x219c43587bb0fa2 0x1edc3e2874b10d2 0x1e0c3c386910f36 0xa1c3e98c1b0ede) (w 0x2bc466c83bb077a 0xdb439c86610cce 0x30c423640998e56 0x1da462787670ade)) (q (w 0x7a41a280d50076 0x58c34889a30f82 0xa9c1b4874b1586 0x1de43fa8a151412) (w 0x26442e88570fa2 0xefc1b6872b050e 0x2664ac8cf7077a 0x1b7c0dc800f09a9))) (q (q (w 0x15b467787130c02 0x1a4c12b823118da 0x1fec0f480270056 0x1e1c3b4879b0f8a) (w 0x3643dd85ad0ede 0xdb41538a0902c6 0x198467b87d1050e 0x33641a083430cce)) (q (w 0x1f8c41b8af10e72 0x21a4433886b1446 0xa1c4ac80990e9e 0x2352007c36d0e56) (w 0xeec5fe8099941e 0x290453b87e0831f 0x1f820dcc72b0b1a 0x31fa12bc72b0f0a)))) (q (q (q (w 0xd0c642874d02c6 0x285450483690682 0x217442b87d10ef2 0x16b40dc825706d3) (w 0x6e61b6872b050e 0xa4015858d00bd 0x164c27b405f8e56 0x2bc42bd85790ada)) (q (w 0x15b407f42578372 0x1f3412b40ff95e2 0x17c1b481b901fe 0x6e41b6872b050e) (w 0x3fe06c87a280bf 0x17c17b82fd1889 0x1f540078959031e 0x59a007ca4701f6))) (q (q (w 0x80c0f4405f8286 0x27ac15341438282 0x6e600788a0831f 0x257212bc2750de9) (w 0xda61d881b91882 0x220a20cc8490e21 0x11b648188d515ee 0x4d4238c4e50b7d)) (q (w 0x2c427380188973 0x8741d380ef0b7e 0x13de09a83150826 0x1d2a36ac58b1271) (w 0x293439f46d78b1a 0x185630a87108ef3 0x256a3c2c71112b5 0xeac236878d8a72))))) (q (q (q (q (w 0x11b607d83b10776 0x298a3ddc6a30bed 0x13dc44147c18b1a 0xeec1d588d50f1a) (w 0xda4399846d0742 0xda60dc80fb0676 0x2702236c70717c1 0xa2c15344f78b86)) (q (w 0xc6c0ee478d80ae 0x8dc16447d38336 0x4144d147d5858e 0x29b24e0c4b30fc3) (w 0x1da44e049eb8642 0x291e18882d69383 0x332a536c3dd06b1 0x4da578c0ed01de))) (q (q (w 0x16fc2048af7821a 0x2bc401284a10b6a 0x2bc639f8743044a 0x311c643883d0acd) (w 0x1bfc1524b9d8a06 0x8c40a281e697c3 0x30c608385b69837 0x284e36c8a130e21)) (q (w 0xd82620c3670fd5 0x1f62622c35b042e 0x8641af49dd93ba 0x31a634286f0989f) (w 0x114a636c4e70b7d 0x139c2334c7b8836 0xe3c251802498ff 0x1d0c640c73f071a)))) (q (q (q (w 0x1c0a672cb3d1997 0xe740124cf78fbe 0x110c4d24cff8736 0x12f422949a58882) (w 0x7c3404d01884a 0x1bc15c4d038042 0xb2403f876a9a0b 0x159a683c1850b8a)) (q (w 0xf343ae4d09898a 0x343630f844c9a17 0x11a2687c5f70bfe 0x2b8a658c4651962) (w 0x97441c4d11887e 0x1c7c3458b4a9073 0x34560c281b69a27 0x78268bc3310e2d))) (q (q (w 0x166c4f64d1984ee 0x3476089835c9a37 0x2bd268fc71f1541 0xed41624af58e56) (w 0x348e0fc86569a43 0xf061e082390e99 0x34960cb83cf05b9 0x7f2693c5970eb9)) (q (w 0x1a143a94d298696 0x1a442c3874a9a57 0xff406e83f89a5b 0x34be121827a81bb) (w 0x1dc634385c30ee1 0x34c636c84570bbd 0x34ce1e6838506b1 0x1c4469ac791108d)))))) (q (q (q (q (q (w 0x34e620285b89a6f 0x1cda69dc7df0591 0x140c28d4d3d8af2 0x335e1bd8cd69a7f) (w 0xf0c16381030e9d 0xf0e34c878a8207 0x1ce26a0c1a50bfd 0x189c1994d439976)) (q (w 0x351e31087189a8b 0x2c1a6a4c1090121 0xeb45514d4b8d12 0x5946384aa385c6) (w 0xecc04082c698e3 0xfe26a6c28505c6 0x35460d88d4f86ea 0x1f6c3bb82a5058a))) (q (q (w 0xb8c434886f0fa2 0x354e1ba83b5050a 0x35560fc83df06c1 0x195a6abc24f07dd) (w 0x288c5504d59848a 0x12cc2ef4d5b8fde 0x357e0fc83609abb 0xdcc152820907f1)) (q (w 0xdce1b98c348413 0x134e12e84d30dbd 0x30d62b687230e75 0x26e26b0c72119e9) (w 0x8ac1fc49b98072 0x51c09f82a49ac7 0x358e11b8d629acb 0x102a6b3c7250e71)))) (q (q (q (w 0x1fba6b4c315026a 0xdd45a54d6b9446 0x92c0d34d6d84ba 0x35c6017808c9adf) (w 0x1d3a13ec24104f9 0x1d8207cc0f701f2 0x35d635d8d738b3e 0x35de2b084cd0ca9)) (q (w 0x35e62e285c70ed5 0x1d3a3e9c6210fa5 0x35f63948d7b8b16 0x1bba6bfc3dd0eb5) (w 0x94c3794d8189be 0x361634a8b069b07 0x35660d3824d1ab1 0x1cea6c3c59114c5))) (q (q (w 0x29726c4c3790ae2 0x1b942dd4d8b8c3a 0x36362c58ac28dcb 0x1d6a6c7c10f0119) (w 0x1ae46914d918d6a 0x33245044d238b9a 0x364e313871a9993 0x2e7e18983c7173d)) (q (w 0x17e62e686a30bf1 0x5d26cac5cd0bfd 0x365e15c82bd064e 0x10423f0c4ab0fc1) (w 0x8540fe4d9981d6 0x367607480ce9b37 0x1222694c2171a51 0x162c3a54d9f8936))))) (q (q (q (q (w 0x128c21a4da18e52 0xaec0258b309b47 0x22cc3f588b09b4b 0x224445e88af1182) (w 0x61403e88849b4f 0x1ca6d4c2c5058e 0x34042324dab81de 0x4540464d0188d2)) (q (w 0x36b638482d705b6 0x36be14282e30589 0x34262818d091439 0x36c6034807101a1) (w 0x17dc2fa84471921 0x36ce30e86829923 0x108c2fa85ff034a 0xa44149846d093a))) (q (q (w 0xa5c2e682950016 0x3e411789a288db 0x2a117c74d1482 0x36de14a8db5852e) (w 0x1d6a6dcc2770df1 0x1d726ddc6c107aa 0x6642fb4dbd87ae 0x370627385b49b7f)) (q (w 0x370e4d8839d0e85 0x1d0c39f838f1499 0x13fe27f85009b8b 0x52280c7f710d9) (w 0x1dfa3fbc3270652 0x1cdc39d866706e2 0x21b63108a1a86e3 0x92116c22d1875)))) (q (q (q (w 0xe240124c3b844a 0xa4c15b8dc7870e 0xadc0778c3a9b93 0x7ec32d4c3b8576) (w 0x373600380749b97 0x35be16d8d6f05b1 0x232447c8c3311e1 0x333e4ce8cce9b9f)) (q (w 0x1bc26e8c31b0e29 0x1ee40c54dd384ee 0x31ec2344dd5805a 0x6540ed4c7b88ce) (w 0x376603785169baf 0x20146edc7d913c9 0x377e2108da29bbb 0x159a6f0c4210869))) (q (q (w 0x108421c4de3819a 0x20544358ab29bcb 0x379e066835e9567 0x114a6f4c20d07f1) (w 0x121c2b04427884e 0x12ac25b86d89bd7 0x12de03a82bc8957 0x37b639283670e71)) (q (w 0x2d224f3c50b13cd 0x14243854def8626 0xfbc0aa83609be3 0xb6460182dc9be7) (w 0xb2e17782ca9807 0xffa6fac31d0e31 0x15ec39d4df78eee 0x1da26fdc3791bf3))))))))) (q (q (q (q (q (q (q (q (w 0x1e8a6fec5710ade 0x37c1fd4dff81c2 0x380e336873e9c03 0x291a702c14d02e9) (w 0x5ec0af4e078522 0x83410883fe9c13 0x3836574874c9c17 0x1ca707c00700e5)) (q (w 0x2e4a708cc0f149e 0x141421a4b93850a 0x2a62709c51d0a2e 0xf343ad4e1587a6) (w 0xc940378b909c2f 0x2ac61d68ab09c33 0xaf270dc19305ad 0x7ec32b4e1d80de))) (q (q (w 0x38861c587469c3f 0x205a711c14f02e9 0x55c0d248179a76 0x38961da8dae9a77) (w 0xaea713c36d0e71 0x298a714c06f064a 0xd9c41c4e2b8b0e 0x1f863b487e09073)) (q (w 0x1ca716c007019d 0xf7416b4e2f800a 0x16145614e318532 0xed40c28dae9c67) (w 0xdd41718ae09c6b 0x38de1dd8bf495c3 0xd26c7c04d1b1d 0x12f42344a899512)))) (q (q (q (w 0x53c6cd4e3988ca 0x56e0ad8d289b37 0x52a632c24518c9 0xa64536414b840e) (w 0x34961898d2494db 0x372a694c6b51b29 0x1cac5a34e3b8baa 0x2f263958bc8968f)) (q (w 0x1f025f4c5d117d1 0x181468847c18e52 0x389e3928e269a23 0x2f8a55ac5c31569) (w 0x1cb42e44be3899a 0x33663928cd88b93 0x32ca1b9c2f706e5 0x1cac5a24cb38e56))) (q (q (w 0x2fe619d8bf8968b 0x2f52432c42110c9 0x1d2407d4bd58e56 0x309e3928c269c7b) (w 0x3a0dcc2a30371 0x6bc1b4400f8e92 0x1b0c01986c486d3 0x1b161518e3c8d87)) (q (w 0x3a0dcc7490371 0x181c3b8400f835e 0xda615183688ee3 0x77a71ec24d0069) (w 0x4c0f04e3f8026 0x2c7e1f28b1e9c83 0x2eda721c11513f9 0x10e2722c65f0caa))))) (q (q (q (q (w 0x391e2328467093e 0x27744f24e4988a6 0x392e12786c693bb 0x1d62726c6bd0eb5) (w 0xf8c7264e4f8d76 0x394e08b8e3c9ca3 0xc6c1b08155034d 0x395e07783a89cab)) (q (w 0x2b8a72cc19705ad 0xe8c2b04ae398d6 0x39760fa83589cb7 0x2dcc493856d126d) (w 0x397e35e803496e7 0x369a730c04d019d 0x369e45988b106ce 0x22ba553c2e3154d))) (q (q (w 0x20ba731c8b1051a 0x1d2c2a9823b0962 0x399650a87f50e9e 0x37b4733ca771965) (w 0x39ae2ca80349cd3 0x37b2736c19503b9 0x2a62737caf514ee 0x84c13c4a99832e)) (q (w 0x2b9e38f8ae69ce3 0xb32739c0850015 0x13a2166c3bb051a 0xcc45c84e758976) (w 0x39e60cf80349cef 0x2c6a73dc3970e89 0x4c2314e7d87ae 0x1be631486f89cff)))) (q (q (q (w 0x1dfc6b181451941 0xd0424b80d90cc2 0x37b466c8bf50686 0x1c941b3828d0f7a) (w 0x26d442487e31446 0x32864288777108e 0x96e1bb825b07f1 0x3723d6c7b50f59)) (q (w 0x18a471f4e8184a6 0x3a0e34a88be9c7f 0x93c742c1190069 0x3a2612086f29d0f) (w 0x3982745c0c506bd 0x1b043b04e61821e 0x3a3e003808c9d1b 0x17da748c29f0015))) (q (q (w 0x120c0ff4e938c42 0x108c2444e958012 0xcb46c94e978986 0x61430685e29b27) (w 0x370e6e1873e8bc7 0x175474cc24703f9 0x7f274dc6550cb2 0x3a7632d86550492)) (q (w 0x3a7e4ba871f12ed 0x3a8638f87291285 0x3a844be87231289 0x1d4e1da87529d43) (w 0x282c1888045107d 0x2e2a751c29d000a 0x390c2fb4b8b8232 0x1182721c2db0bf6)))))) (q (q (q (q (q (w 0x1e5c3d44ea58c3e 0x1ac1908bba8f2f 0x3a9e6b58dec9777 0x3aa61128223057d) (w 0x32861778ca10e21 0x3aae4bb83b51211 0x1c14756c4a30a35 0x1d6c71e82de9d5f)) (q (w 0x3ace2d080349d63 0x5e23c6c2f90f19 0x34d44cd4eb58442 0x3ade17d899a9a6b) (w 0x341475cc7090a2d 0x2a75dc06f01da 0x141c4cb4ebd82da 0x17f24cbc7090a0a))) (q (q (w 0x186c3568ebf8892 0x3b0e06280249d83 0x3b161ac835b03e6 0x3b1e450860b12a9) (w 0xd2764c0650a2d 0xaec5fd4ecb8d52 0x7bc1ac4ecd85c2 0xa3c0bf8d209d9f)) (q (w 0x8446f44ed185d6 0x1d34520882e9bd3 0x3b4e1e382d6905f 0x3b5615b83350579) (w 0x274c112849d0d05 0x3b5e3828a030cae 0x9276cc46f0f01 0x1d6a76dc3830702)))) (q (q (q (w 0x170c69a4edd8d82 0x5bc1cd82bc9a6b 0x166c58d4edf8e12 0x2c6e3ac875b0232) (w 0x32820fbc1f70069 0x542314ca1875a 0x3b8e35880349dc3 0x1e2c4d18dfd06e1)) (q (w 0x1cc43a78a410b1e 0x32144248a2319b2 0xdc26fec847142a 0x33643988cfd0f16) (w 0x1a4436b4cfd877e 0x28546428dfd19fa 0x1cc442488471446 0x37a43b4822e99fb))) (q (q (w 0xfec1fc856f0ae2 0xd9c1d887bd1bda 0x30342fd4dfd8e62 0x29bc39f4c0d8bee) (w 0x5b415b4a6f8e86 0x1a5457d8aac9dcb 0x38424b89b895f7 0x26ac10482a71aca)) (q (w 0x1ddc16282c71542 0x21bc3e887db1446 0xa143a6886910ce 0x16d24dcc37505c6) (w 0x232a57bc5bf15ee 0x21d2773c30705ea 0x3b9e773887905de 0xa926e8c62b1ba1))))) (q (q (q (q (w 0x3192528c3f914a2 0x3ba6382865d104a 0x83411780df1905 0x353c1fd8ba71542) (w 0x1c7c3f8885d10d2 0x17144dc420d86ea 0x8be38f83b50bb6 0x176e0c687ad02cd)) (q (w 0xfe415282090362 0x271a0d8c3751ac6 0x2874104c561018a 0x8242b147ad8a06) (w 0x26e61c98a068413 0x1d6a4e3c19b05b5 0x28e2503cb271dc6 0x1a6c1e14c83862a))) (q (q (w 0x8c410185da8787 0x9b4379413f827e 0xf743b045db8d52 0x358e25e844c9a9f) (w 0x3b8e2fb81a31511 0x5d2775ca2316c1 0x3bb65988075003e 0x3bbe148830d1cb1)) (q (w 0x271a09cc3930271 0x4da778c291061a 0x9745a54ef381da 0xa441868b489deb) (w 0x3be63d887829def 0x1bdc377821f04f1 0x118e26084628def 0x1bd2743c4cd1d0d)))) (q (q (q (w 0x390c6f74efb8482 0x3bfe27585be9dfb 0x271a780c3c706b5 0xf6c01a4f038626) (w 0xdd41fd4f0587b2 0x3afe35f8ebe9e0f 0x3afa784c59b0eb1 0x111c4cc4ebf8c46)) (q (w 0xf9401a49998c46 0x3c3600b81d69e17 0xd0a787c6b30eb5 0x310c4504f1199f2) (w 0x2e2c10b81fe9887 0x3c4e089829906c2 0x30da78ac6611ad9 0x2d460a4f17860a))) (q (q (w 0x3c660b882be982b 0x16f278dc6b50ec1 0x5b47364f1d89ce 0x342458c85669cdb) (w 0x18740ef4f1f8a06 0xf3c2094f2184ee 0x170c5714f2384d6 0x3c9624f85be95c7)) (q (w 0x1a5e0c186970bc1 0x37aa793c81d1021 0x1340484deb8a12 0x43c1b04f29821e) (w 0x371c7454f2b822a 0x3cb624987a29d17 0x16d2797c20b0f45 0x1c844ab4f319d0e))))))) (q (q (q (q (q (q (w 0x127c22c84ce9e67 0x15842818439086e 0x23f42b989009e6b 0x288c79989ab0e6e) (w 0x131c3ac4f37976e 0x3cee2818f398ac2 0x16d44c04f3d8b3e 0x18b422e8f3d1e7f)) (q (w 0x1c2a79ec59f14b2 0x27443a34f418a06 0x3d162b989469e87 0x3d1e293852d1101) (w 0x3d1c43e8533124d 0x5ec7a4ca7f1e8f 0xd5479881ab02be 0x3cd430f862b0e0a))) (q (q (w 0x8c24f85610aca 0xcc21c83a3086e 0x167c79e83dd053e 0x3cc62cf8f3b0012) (w 0x251a79dc5951301 0x3d2e4af8f3d8b0a 0x2421c849f1e7d 0x17443854f3f9e76)) (q (w 0x3d3e2ca8c729e9b 0x3d4679f85030ac2 0x3d4e25d85b518e5 0x3cfc6848f510aba) (w 0x38ec36184ce9ea3 0x254c29389349eab 0x1c7c39089708a4f 0x219c66f852692a7)))) (q (q (q (w 0x3cde4a98f3712b2 0x3cdc7abca531175 0x30cc46a4f37878e 0x204c4ab89551142) (w 0x3cdc293874f10d2 0x2574293c9530756 0x159c1a4857f0e8e 0x255279bc5951c76)) (q (w 0x149a7acc9570b86 0x1c9c57d45278afe 0x257c4ab89551eb7 0xd1c0af817d1ebb) (w 0x2574710874702f6 0x165479b87050a4e 0x187c3158f550afe 0x8c24f8e3b08b2))) (q (q (w 0x180421c83a3086e 0x3d44798829f0012 0x258c57d896a8a4f 0x14bc4a84afb92ee) (w 0x2e8c58980729e6f 0x9fc2018407078e 0x100e0198031044e 0x101e4bb85851299)) (q (w 0x25427afc5851291 0x100a4a8c97d0b0a 0x18ac28b8403958a 0x11dc21a802508be) (w 0xd5400480050ac2 0x140c6848349018a 0x2b1614f8f510a4e 0x255c4aa8d11122d))))) (q (q (q (q (w 0x257c66f88691026 0x24827b0c95312b2 0xc9c7724f379e6e 0x3d967b08f369ec7) (w 0x10cc28b84030049 0x38ec7b2845f0c56 0x2b142bf84c50b2a 0x3141aa8f31000a)) (q (w 0x3d3468483490e8e 0xa7c7a885270a06 0x149e13c86f48807 0x2b162cf86b11e69) (w 0x10da798c9530e99 0x100c0048f3f0c4a 0x255c34a89549e6b 0x211c50a8f311e7f))) (q (q (w 0x256c5ff895d0e22 0x3d4c2b04f3192be 0x34127a8cf350a06 0x1c9c4b74f538642) (w 0x2fec3884f658e3e 0x3d3e7a78f5097f7 0x2ad24c7c98f12b5 0x255448b8f51887e)) (q (w 0x3da64098f6792ae 0x3d943a78f6b90d2 0x18941d5860112be 0x34241a487470c32) (w 0x140c2b0857f1c76 0x189421a849b158a 0x3cd420180091e9e 0x2b1679d85648807)))) (q (q (q (w 0x2b1279ac59f0ac9 0x2421c8021019e 0x100c01883a3000a 0x3d167a28928958b) (w 0x283c5624f4f8e6e 0x33c79a83f107da 0x1421c83a30042 0x100c01980310012)) (q (w 0x3cd627888e6958b 0x3db64dc830b056d 0x55e2ff81570e15 0x22f445f8d111169) (w 0x29ae1438a6a9edf 0x23b27b8c0e7019d 0x3dc428b4f7381f6 0x140c0028d091eeb))) (q (q (w 0x100e2018ac50062 0x91c2b3870902bd 0x1401a8a57019e 0x4640888564958b) (w 0x10da562cac51eef 0x3d243174f798012 0x18ac4c04f4982da 0x1bd45f48f4902f6)) (q (w 0xd4120824f0b2e 0x3d2600280cf0aca 0x3dee494852b12b5 0xfa27b2cf6512f9) (w 0x18ac0bd8a4f14a6 0x2b140118f491ef6 0x10e41d18f770042 0x3de422e84590012)))))) (q (q (q (q (q (w 0x3c4614ac58806 0x93c12386569e93 0x101c3458f5e9ef3 0x23da203c74f0e9a) (w 0x15827afcbc30e56 0x10e41d18021195a 0x240028ac50e0a 0x3d964a98f64958b)) (q (w 0x23546c28ad11865 0x3df6450895512ae 0x3e063158f7f92be 0xf7c1ec8be91ef6) (w 0x32c01a824f1f07 0x38ec1d586010aca 0x3b9e77387109f0b 0xd27c3c52d1115))) (q (q (w 0x3e1408c8e871f06 0xe8c21b8e3b08b2 0x100c00483ab0c02 0xf8401a4ac5958a) (w 0x3e160fa815e9f07 0x3c7a7c4c29f0496 0x2b1428180051eea 0x17547bc4f75805e)) (q (w 0x25727bacf751f17 0x30ac0904f8d976e 0x3e3e09980248243 0x28727c8c25d1205) (w 0xd27c9c1190222 0x100c5628f931eea 0x257c51f8ee69eeb 0x3b9e14f8f4c947f)))) (q (q (q (w 0x3e567ba8ac50a06 0x1c4251fcf65147d 0x21a44c687731312 0x3d942bf895f0e9e) (w 0x18a47984f9792b6 0x3cc63008f970c02 0x10cc012816b044d 0x37647988f7f0c5a)) (q (w 0x18047ca895b147e 0xf2412082470756 0x3e4c01a83d907be 0x2c642b0857f018a) (w 0xd243a385030806 0x28fe7ba8ac51e3e 0x189437a849f0869 0x3e560b782269e63))) (q (q (w 0x3d8c3188433004a 0x3cc67a680091e62 0x3d8e48183751175 0x3e5e4338a230e72) (w 0x3e665db895f0e9e 0x18047bf862712ba 0x28fc7a68f311eca 0x904123824f0756)) (q (w 0x31414f83d90792 0x140c58c85610afe 0xf7c78f83490e8e 0x100c5628f93006a) (w 0x3e4c01a8f8b1eea 0x10da201c403158a 0xe9251fc4590836 0x1bd2562c0210046))))) (q (q (q (q (w 0x127c21d4f31893e 0x1c4294f7588ba 0x1ce2429c4370876 0x18947bd4f8b976e) (w 0x25ba7cdc02f10a6 0x2f765ee88f70e5e 0x1c2a7cec5971815 0x3e627cfc00b0842)) (q (w 0x398402380ad061e 0x16fc0728137019e 0x3dd41d5895d0b52 0x214c22f85610afe) (w 0xfa45ee83a30ace 0x15847ce802f0066 0x3dc27ccc3a313ae 0x187c7c04f71808e))) (q (q (w 0x3e747cc83cf1ef6 0x15841d586011f36 0x100c4eb856710a6 0x25c27c0c02f0746) (w 0x23c27ccc8f90e5e 0x3e667cc872b0e4e 0x2b6c7cdcd9d0e8d 0xbc4298f7b0c3e)) (q (w 0x100c4eb85671f02 0x10042df4f818746 0x3e86185883e9f3b 0x167c7d1c9d70ac1) (w 0x27627d2c3a3006a 0xa4441f4fa78746 0x3cec18b862b1ee6 0xd44eb85610b2a)))) (q (q (q (w 0xfb47d388531ee2 0xe8c7bb8fa507e2 0x1e121f8c4031f02 0x257c3a788690ee6) (w 0x26244c947859eca 0x2374171890a90a7 0xd4c7cf485390a6 0x100c4eb8567019a)) (q (w 0xfc61f889938746 0x2a79dc18509ed 0x275c2b38f81819a 0x35063108d409f4b) (w 0x311a7d3c72712ad 0xfc478f81111ee2 0x3eae29b88829f53 0x3dc428b4fad922e))) (q (q (w 0x3ec6026808c9f5f 0x32ca7d9c41b0899 0x22844a388830242 0x486476890312be) (w 0x2a7dac4591f65 0x3ee628b8fb780d2 0x3eee45d82e911a9 0x231a7dec0450015)) (q (w 0x22f27dfc8e105d2 0xc2c7b94e839d06 0x2c0228d6e9f83 0x3f1614882ba9f87) (w 0x3e7a7e3c41d0015 0x3c7c06683530a06 0xfc61f88fa90806 0x24127cfc03307cd)))))))) (q (q (q (q (q (q (q (w 0xd0a7d4c9071b0a 0x24227e4c28706ca 0x3f2e47d89051a22 0x25da7e6c53910ed) (w 0x248a7e7c9710cc2 0x89c0124fd18a52 0x3f4e03480670742 0x227a7eac9b90579)) (q (w 0x25244a588d31e76 0x3dc42b2494d929a 0x3db4185849b1f8a 0x23bc34588f29edb) (w 0x3f467e889349faf 0x3f6629a852b1221 0x23d44bd8f491151 0x23bc6e788949e93))) (q (q (w 0x231c7e78e269b9f 0x22aa7edc8f912fa 0x25bc46f89671866 0x2b7614b8adc9fbb) (w 0x378a0d8cd650361 0xd42628d658a16 0x279c7e385609bc7 0x3f7e5688d849f8f)) (q (w 0x2fce1278bf31d35 0x13346f280231d35 0xd44eb856117c6 0x2f8e1d18f7717e6) (w 0x3f4c0bb862b10a9 0x91c1ea85970e7e 0x1a42818ec90482 0x3f4c0e883389bcb)))) (q (q (q (w 0x91c12583cf05b6 0x3a6e02280690482 0xbd646a82f51105 0x1d3a7e9c7730e22) (w 0x3f4c434895f1ebe 0xeac3008e9b12b6 0x3a6e28185170e7e 0x5dc1138f9d15ed)) (q (w 0x37942d48e9b0c56 0x19c50e80250afe 0x3b2428b8f7100d2 0x1c1c23f800b08ba) (w 0x3de45f9899d199e 0xcc12782470482 0xfc45f18f930a06 0x3ebc2b14bf38806))) (q (q (w 0x3ebc6844ccf8a06 0x2f8c7c98503006a 0x2f8e5f9840307e2 0x444005850b0ac5) (w 0x93c4ce800a97e7 0x1c141aa85669bcb 0x3a1c74dc6550cb2 0x264e4c98be29f3b)) (q (w 0x2a7d7c2ef0e21 0x3f866f58fd393ce 0x3f8e5f183f10806 0x145c0338af70b51) (w 0x3a6c668845d1d92 0x93c1e483df1bca 0x2f8c1f884030066 0x3f8c4c98f930a06))))) (q (q (q (q (w 0x323c6688f9c9bcb 0x37946f183f10806 0x264c7c98be31fc6 0x100e6e382bc87e3) (w 0x264e511873712b9 0x10162de84050e2d 0x264a5f1c80b0e15 0x20e445049939f1a)) (q (w 0x23b446a890312b2 0x323e5ee89930fde 0x259c4ba87eb1155 0x379647b88df121a) (w 0x2a74dc19b0bfd 0x93c77d4f9380a6 0x3e764dc82b89df7 0x3f8e47687bd1205))) (q (q (w 0x259c4bc89b71155 0x3f8a4dbc8f711be 0xd9c4594fe590ba 0x169c0054fe786da) (w 0x37961b28de49fd3 0x3e827f5cbb10015 0xc3c7e24fa18522 0x230c78a890a9fdb)) (q (w 0x2a454c8a912e6 0x3dbc4604fef82be 0x3fc61868fc49edf 0x239c49a81b9116d) (w 0x231c662888e916f 0x169c6da4cc5915a 0x369c4624db58e16 0x196c24286ca9b4f)))) (q (q (q (w 0x3de40f98ff38cae 0x100e14984029feb 0x5da7fbcf3312b9 0x18a421a4ff9853e) (w 0x3ff617488ba9ff7 0x89a7ffc3df13bd 0x10d2800c2470482 0xa4c7fc50038c4a)) (q (w 0x25543908bd29ff3 0x217c410895712b2 0x165426750059eb2 0x402619182b8a00f) (w 0x25aa805c1d10e2d 0x25824b1c9630d2a 0x258e4b1868b0d12 0x2354806c3ad1205))) (q (q (w 0x165c4c7500f91da 0x333c0188b18a023 0xeb44db50138ac2 0x22ac46f890d05e6) (w 0x16d24dbc8f712f2 0x9bc37a50158b2e 0x40662818f7aa02f 0x406e47883b1120d)) (q (w 0x396a80eccd10ac1 0x2ff44764e5ba026 0x23547f38b4697fb 0x2d1c476501f8fc6) (w 0x237c34a89aca043 0x408e47b896712de 0x2b2812c45d0b69 0x352605888411a92)))))) (q (q (q (q (q (w 0x409e46a83bb11d9 0x40a647b83bb11bd 0x1d2a815d0270f09 0x409c3a7502d9e7e) (w 0x22ba817c847142a 0x1c424c4c98910a6 0x3e644ad902f17da 0x14d443d502f92be)) (q (w 0x40ce5fe8784a063 0x2ffa81ac26f0069 0x40ce81982e1057e 0x40de38585e905bd) (w 0x2f4481cc047188d 0x10d421b85670042 0x3dc281dce5b19a2 0x3c7c623903d8226))) (q (q (w 0x2b34027870aa07f 0x159c0108bd10c36 0x40ec81f84390746 0x2d1c46a4e5b9cb6) (w 0x2c0ce8034a077 0x2ff47bf503f85ae 0x406472d4f7f92be 0x2c7658e8e629cb7)) (q (w 0x1c40338339207d 0x8421c851700da 0x41060f680349cc7 0x145c821c0670015) (w 0xaf2822c0210872 0x2b142b381751ee2 0x411e21c83a30046 0xfc472d86a50eb5)))) (q (q (q (w 0x412e62c800aa093 0x41362b1897f008e 0x2e2432c8c6505bd 0x159c0898b031cc2) (w 0xe8c01080230ac2 0x1a8c567504f8872 0x159a828ccd10c66 0x92829c561207a)) (q (w 0x1c4034904ba096 0x415e8218024a0ab 0x410632b81f72082 0x9a404d80a31805) (w 0x9411385bf15ee 0x17543298e6302ee 0x3b2c82a90410742 0x10cc22e8ccf0b52))) (q (q (w 0x413c28b9053090a 0x412430d880b07e2 0x3dca1d0ce5b20a2 0x300e826859920aa) (w 0x285a42acdd910a9 0x23e45ff8bc30b0a 0x3ec47a88f711d6 0x1616300902510aa)) (q (w 0x23e45ff8bc3142d 0x398e07d88f511ee 0x16142bf859910aa 0x145c1d08c030d0a) (w 0xfc4300904f0866 0xe868248e5b20a2 0x219c3c9901f1e69 0x257c58e8b4310d2))))) (q (q (q (q (w 0x2c0c2e085d5208e 0x159c32a857f0166 0x10e41d180210ac2 0x9422c2c9b71786) (w 0xd40d4802504d2 0x41042ea8653208a 0x10cc28b9053090a 0x41241d083f10b0a)) (q (w 0x2e2472d90510c36 0x8c29341a99cb6 0x145a293c02f0872 0x149c21985859806) (w 0x396c828845d2092 0x36d403945278352 0x11c7308107015e 0x398a42ac56301ce))) (q (q (w 0x21542bf85991b6a 0xe8c3268517066a 0x6a42938685191a 0x414422f86010742) (w 0x412a0d4d0491cb6 0x145a064c0c10192 0x126c21b8335a0a6 0x6a41d0cffb0c52)) (q (w 0x175480b81fc8353 0xe8c01186550cb2 0x7dc32b45278872 0x95c7c748558baa) (w 0x414c24285a918da 0x149c2198ccf0a2e 0x414422e81a92092 0x149e72d8b891cb6)))) (q (q (q (w 0x149a4dbc36d0689 0x41242c243a18742 0x323423f8ffb0746 0x2a293ce5b0742) (w 0x1a44dc80251f2a 0x4b4636458580e2 0x3dcc2c285169807 0x149c37486511806)) (q (w 0x11fc1d18cd11ff6 0x412472d83a1191a 0x166481241a98352 0x3a7435381f71302) (w 0xe8c01186550cb6 0x1c142818439086e 0x23220d4ce5b0352 0x6a21d0c8e3076a))) (q (q (w 0x26020d4ce5b1c06 0x149e1d185610b2e 0x3c7c28b85a11ee1 0x149e2938585a026) (w 0x19463c2902712bd 0x40aa374c5991cd5 0x5d44af895b1d9a 0x39845818005206e)) (q (w 0x414c646857f17a2 0x8401185610ace 0x18bc30084390746 0x85e10b82bc9193) (w 0x145a72dc4c71631 0x398e8098f1f207a 0x6a41f885271192 0x232656d8bd08a4f))))))) (q (q (q (q (q (q (w 0x8431185610ace 0x39ae21c84370746 0x22ea765cfe711d9 0x9ac206485390a6) (w 0x3e3e0b882b69d9b 0x149e2938e631cd5 0x39ae3b08e5b0ac1 0x3e5636081990bfd)) (q (w 0xb5c16f83191f61 0x33a7d8c035032e 0x404e2b285b7020e 0x240a293d0190a4d) (w 0x23b446a89591942 0x40de01786caa03f 0x121428b8ccf209a 0x1b2c06450418ac2))) (q (q (w 0x5ac0af5045805e 0x412642a800aa08f 0x236c46082e9054d 0x196401981fca097) (w 0x145e385a9209b 0x8c2b38c8d17a2 0x413e21c83a30042 0x28544af8f5f0e95)) (q (w 0x2f2446b5051908e 0x2f24479505591de 0x257c82a868b11b6 0x41564239051142a) (w 0xe8c2db8107199d 0x40742b0856308ba 0x26b446a50598b2e 0x41764af905b91da)))) (q (q (q (w 0x417e174830110e9 0x41862b08ccf0745 0x1ae432b82450bfd 0x16547da80350b9a) (w 0x418e2938c7320c2 0x419632a82490cb5 0x215432b81ed20ad 0x16fa0f6d06508fe)) (q (w 0x12438540eb81d6 0x3ac012816b0016 0x414438882e103ae 0x7b4342824d0486) (w 0x419423f895b0a2e 0xd483283a3006a 0x417c29c887283db 0x9440cb90550e22))) (q (q (w 0x1934329802504ca 0x3b24829806900ce 0x2c67884330a2e 0x117c22e81ed0baa) (w 0x18b4317895b006a 0x41842bf859520c6 0x31cc82c83f10c02 0x30c2033c1a90a4e)) (q (w 0x166480e856308ba 0x1592033cc7300ce 0x6a606781f7099a 0x26020f6c31f0575) (w 0x166480942bb8a06 0x3a740d482bb0c9b 0x8401186550cb6 0x142c21c8f750746))))) (q (q (q (q (w 0x149c03387050a06 0x149e5ea88ec80cf 0x19a5eac28d11a9 0x3e1c49840678e7e) (w 0x63e0c787109d93 0x2a7c3c07f1349 0x255a828c03517d2 0x3e44450472f8e5e)) (q (w 0x35ca82ac6db1f23 0x2d4a6b9cb191cb6 0x416620684110656 0x275a6ccc0ef1b31) (w 0xb7a830c70917d6 0x178a831c709033a 0x3a45c65067887e 0x26de39289b6971b))) (q (q (w 0xd141a1823303d1 0x3b266788ec8a0d3 0x37de12e8df710a1 0x41ae01a90630015) (w 0x41b61a080fd0179 0x158c2b3859f1631 0x195c71e8feea0df 0x12142ca85609fdf)) (q (w 0x16648228562a0e3 0x3a45815045a0e2 0x317e62f8908a0e7 0x89a83ac1f71fdd) (w 0x12146bb426784ce 0x166461885649aef 0x41e62788934a0ef 0x37b283dc10f0ac9)))) (q (q (q (w 0x23e44be890f1f9e 0x41fe1da88e2a0fb 0x241283dc11720f5 0x239a840c8ef0762) (w 0x15ce47b88eb0ae6 0x2a630cc6111f1 0x124c7975083809a 0x1a2436d86d901c6)) (q (w 0x2bce3308b7515e6 0x3cbe47981b91181 0xffa842c6610db5 0x14e4818508781be) (w 0xb5c04e82dea063 0x3f745689022a113 0x32cc62f874a95a3 0x30ac57a50238e56))) (q (q (w 0x422e04480349857 0x22da596c1851659 0x14ac473508d8a56 0x399e73387bca11f) (w 0x1c242b38c8d1605 0xadc19480749607 0x37944865091857a 0x424e41986da9bcb)) (q (w 0x42561f88d271815 0x145c8298e5f1ae5 0x169c7db4d738a06 0x398c84cc517212f) (w 0x54c41f509b8a06 0xa441888fc50e16 0x240c62088d49f8b 0x334419a509d9142)))))) (q (q (q (q (q (w 0x35cc3ad509f8a06 0x42543ae859f0b42 0x140c19a4d7387e2 0xaf42859052866b) (w 0x2bda84acb032122 0x310447050a1863a 0x25a44bb88ad121e 0x35dc5774c4191f2)) (q (w 0x2cb44574aefa0ca 0x6e445e88911166 0x23c43458f14a147 0x23e447988b111c6) (w 0x3dc244ac89511de 0x3c7c58c88f18062 0x22ba78ac50320a6 0x22f444888b30fd6))) (q (q (w 0x22540dc8fe71182 0x2b544d648959882 0x61434582f10776 0x22f44488873115e) (w 0xd245ec1b91182 0x404c361859504a2 0x534002865b0c9a 0xa0484a8175029e)) (q (w 0x10e40118021158a 0x54c0ba4ad58746 0x293c5628ad5212a 0xe8c7ba8d7307e2) (w 0x189421c80230042 0x19c21b861f0c56 0x323c5eb857295ab 0x196c4af8ad11efa)))) (q (q (q (w 0x294c84a8175029e 0x15ce0118021158a 0x215c50a8cdf12bd 0x2f744ae8afb1f16) (w 0x15fc5e383630caa 0x5f47028f6d056e 0x28d41488a4720f6 0x2cc257dc3230746)) (q (w 0x196c2858d9b14fe 0x31061918aef20ca 0x285446a89ad1b9d 0x1ce442e88571026) (w 0x31047c68ad112c6 0x3df24d6cf5f06c6 0x23b4620c8d50776 0x5d40a7865b191f))) (q (q (w 0x257c58189ad056e 0xe8c2b98afb0646 0x23222b9c0230042 0x1c142b08567209e) (w 0xfc43008ad50ae6 0x10e401083a31ae6 0x10dc30f862b0c4a 0x142c81f457380ce)) (q (w 0x39842b285670b2a 0x232658182d920f6 0x19340d449ada142 0x195474e865b0a16) (w 0x225456841a995de 0x2f7430089ad12be 0x1e4c4348b42912b 0x1c142b084f10afe))))) (q (q (q (q (w 0x6a445b8f5f0b82 0x26b444a8b1d12be 0xe8c7ba8d7307e2 0x189421c80230042) (w 0x19c21b861f0c56 0xc5c46441a98ae6 0x2c7445e88ec912b 0x4d444a88b792be)) (q (w 0x35cc1f881a90b7e 0x10e401083a31eea 0x10dc30f862b0c4a 0x15cc7b9857300ce) (w 0x35cc03384370c56 0x3f0a2b9d09b0353 0x42845f18c890e0e 0x1f6c85188ec912b))) (q (q (w 0xd444a8b4310d2 0x410482290710afe 0x1174623850307e2 0x257c7af81a90866) (w 0x35cc033862b0ae6 0x3ac0d48c471e2a 0x3ae22e81a9188e 0x283c2df8135116d)) (q (w 0x1174315857301d6 0x414a075c0671ae6 0x140c075857399a2 0x15ca075c1a9188e) (w 0x311c28180eb0c4a 0xb5a075c0670352 0x6e445d48958346 0x23264af88ed116f)))) (q (q (q (w 0x311c075861f0ae5 0x3ae03381a90a06 0x41040058bc718b1 0x9403480eb1ae6) (w 0x10cc281851700e2 0x140c28b8f150352 0x35cc0758f730352 0x19624d6c0670c56)) (q (w 0x413456d4ad183fa 0x2f1c5e885a9000a 0x140c2b08567191a 0x3cdc79e8f6095ab) (w 0x8c56a4aef92be 0x26b466884350042 0x26b607581a91ae6 0x2b4256ac0331789))) (q (q (w 0x1456d80330d4e 0x159c6468bd10b52 0x334401080230ac2 0x35cc4d686252006) (w 0x3ac03381a90a06 0x26b683d808c81d7 0x6a4075861f213d 0x2372033c73f00ce)) (q (w 0x38ec00540eb931a 0xdfc4f584b68353 0xc1450b44b78526 0x27ae29a8918931b) (w 0x3bd2568cf850069 0x243c4b88fcf0d0e 0x25f44b48977115a 0x419401a49719eca)))))))))) (q (q (q (q (q (q (w 0x32c2cc856495f7 0x240c79f898c978b 0xd24c6c95b1142 0x5542ff4bc79a46) (w 0x20445118f8a97c7 0x9440be85e112ba 0x25c4140896312aa 0x7d41ac836306fe)) (q (w 0x3d943619007006a 0x2f140058e3b1eb2 0x359471082931a4e 0x9744c990928503) (w 0x255c7a287210d0e 0x25744ac88a11206 0x42424b8cf8d12aa 0x264e1498359029e))) (q (q (w 0x38ec4c9837f12e1 0x18ac30f82810016 0x840118f7b0c4a 0x10e421b8f75147e) (w 0xe8c6b28e210c02 0x2a140c06707e2 0x371c012835903de 0x1a403882930866)) (q (w 0x31661da89029327 0x235266fcbcf15f9 0xdfc7a94d7398b2 0x37647d64dcf8526) (w 0x1c2a710c5031c0b 0xed47be4f378526 0x38827afc8d51206 0x140c1f885171326)))) (q (q (q (w 0xd82140c0670502 0xdd45ba499383f6 0x388640e863c96eb 0x3d8648283b511ad) (w 0x2352755ceab11b5 0x70c1284f6d850a 0x3e1630f84369efb 0x1d6c2cf8beb0d8d)) (q (w 0x3d545684fc38eba 0x1c141ad8b670ab6 0x3f0c0054f558e12 0x5ec28587090e0a) (w 0x8c7c2828107e2 0x10dc31586250872 0x40927e1d0190a06 0xd40fa83610ab6))) (q (q (w 0x19c1f88bc5200e 0x28fc1d18f750e12 0x10dc312800b0d86 0x142c28190191f0a) (w 0xcbc7a34fcf9f86 0x32c7aa50078752 0x3f3c38b900706b6 0x1c2403383f10016)) (q (w 0x28fc1d18f750a16 0x18ac0bd86250042 0x10e40118281086e 0x140c80c8f851f86) (w 0x142c1d181a90e7e 0x2b421d1c0670a06 0x28fe14f85d11cf2 0x39e626484cd0bfd))))) (q (q (q (q (w 0x2d96561868916c9 0x3dec78f80cd19bd 0x1c2a66fc3a300ce 0x3f0e0058f558542) (w 0x337c03385cd0746 0x401e06583609f9f 0xa7c0fd9013806a 0x337c5cb8d231f9e)) (q (w 0x285a5cbc06707e2 0x126c7614cdf97fe 0x263a761c5610ac6 0x312c7d24fcf8b2a) (w 0x19c1d18fc72033 0x25748028f8aa083 0xd8c1c68f8d1fee 0x3b0c23581ef06b2))) (q (q (w 0x2162822c29f0ac2 0x3e344ae87111fee 0x75c170895b10b3 0x10cc012816b04ca) (w 0xd8c0c880c51ef6 0x167c01a81f506b2 0xa7c83780cb208a 0x3ca40548ec8a09b)) (q (w 0x4ec21980771f62 0x41341c68d33004a 0x165c01a81f506b2 0x18b422f90450b3e) (w 0xa041f886010c5e 0x410414f8005172e 0xe8c83780c50196 0xfc4735413b80ce)))) (q (q (q (w 0x1acc80b4d338746 0x167c7878034a02f 0x41bc06583f11a66 0x4ee09d80670746) (w 0x5640eb82e110b1 0x214c50b48598e16 0x117c30088589a67 0x256c317816b0c5a)) (q (w 0xd641b1838d043a 0x216614f8ec303de 0x257c822c9630e95 0x3dea826c857142a) (w 0x7bc827c0250866 0x3e2c1b1907b86b2 0xa7c7b2895d209a 0x314316873f0afe))) (q (q (w 0x4ec42c8c4b0ace 0xe8c1f88b972082 0x2ffc388485980ce 0xd6410e86f4a127) (w 0x3b0c22e8e5b03de 0xe8c1f8901d0ac2 0x21640339041053e 0x3141c0904ea12b)) (q (w 0x15fc4c68c4b0ace 0x18cc83d895f1eca 0x410414f83f10c02 0x312c2b380c5172e) (w 0x4ec03383a3212a 0x104c09a9030972f 0x1bd43428a1705c2 0x257c7b2898f20f7)))))) (q (q (w 0x18041d4827712b6 0x159c062857f07e2 0x19c1d190951896 0x8c314813b0502) (w 0x21645cb8ffb093e 0x7d47e780348277 0x2e5c314813b06b2 0x2164820829f07e2)) (w 0x19c84a8c4b191a 0x21640338dc50746 0x277 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,222655534088210),(7,8855247873136459685929),(14,224855228514332),(22,222656339492894),(32,1270064574820999191),(45,93091900048575593386844185),(47,1315105519970877477),(51,8707912661913830965434),(74,115757045584086491657052185),(76,16711688246),(99,873801142920011931),(100,589330793994154389098380648603),(110,11806208975238511067165),(117,136352865108022),(124,1720444884831445023),(125,1144037462735388731),(127,29017651170518961221894171),(129,945879886451073128450752921631),(144,628941246887259085086875689054),(156,67706967192911531851628696),(157,74962108733280220347932866),(159,459390804176461861),(161,1342130966160039973),(165,1342132618984276011),(171,8781690634858577576099),(173,103915862737067),(185,98967523492005),(192,13208364209916566904867),(199,36573843236356631646584852),(212,8707921659767035486354),(216,435612607472192712366031549903601534386215),(220,1080956278068961333),(246,7121258461852318597268),(251,1058459173606678686),(260,8670969634171383144620),(262,126941897095516477280682037),(267,6678523090535762395284),(278,14093884496544566485039),(279,314474552710824718271183757351),(284,11437481256048577101871),(299,8892402629995650359469),(301,96718677764131257546375213),(307,71333744647248522018898084),(318,1080969476504428716),(320,8707912661913830965429),(349,136354476024019),(357,93696215424967663082061846),(358,11437553315291882373142),(378,100065759666233),(410,120410819084474),(436,76775939702581303783628841),(437,11363613216609780801565),(440,960756323050554002803826057260),(441,11363487112521276825641),(459,139101912703165),(460,1139531116543746234),(464,7084387493899240202298),(465,8707912661914770514114),(480,945879886451073128450752921647),(481,1751970081485447198),(482,23576414949485369715179550),(500,1144019871287689398),(501,139103120875730),(504,1062977619862528191),(513,918837140468826260),(514,9187491980683265974463),(515,945862965659049165424230875198),(524,228706539601976),(531,126459072594119),(532,8634076146023695745178),(561,8818476022870239117448),(566,5111756551216446610158013136617644),(568,132506252320928),(597,13577312604388730855503),(603,64080189725060445274079378),(604,1085491219013312665),(617,911158025127196119508502192169),(620,8707876626520279171268),(628,1008921229322182856),(634,213860716535842),(635,13208377722364784074790),(639,218259165700130),(640,3137883),(659,115461271264297046370148446),(674,136354475868312),(675,129206710722738),(697,8080619770170916159637),(704,15034171487),(706,77077655063064536434647226),(721,139653010940122),(723,129206710608035),(740,1878059874593038386),(749,72846488553457668425375913),(753,108202661326181395658629161),(755,13208440772759499882534),(764,8892389116999288537254),(778,1693419985244192809),(806,557139214041800388705076347026),(807,72241988714110318246510746),(808,5152356036069358849444249116327992),(828,16980517057),(829,138554573168874),(830,71939757254703061325463715),(843,108202808927172077652664361),(865,1144046262788374758),(866,1008898684031033397),(874,14630772831),(875,14093884496544365502543),(882,8892407134146174632096),(884,123710025195694),(891,72846562326909969168187560),(892,8892393607402762928297),(897,1945622115810689074),(910,136904768495769),(919,15704481851),(936,115457101795691442398044219),(937,14093884489946221781047),(945,2435168398105980977170),(946,213859441066002),(947,216058464321554),(948,216059135492124),(949,218257487577106),(950,220456510832658),(951,220457182003228),(952,302091525688104047968703103017),(953,3449209),(954,3481897),(955,3547457),(956,16980517020),(957,213310087823369),(959,213310356422684),(960,2878034374362090684444),(961,217708402933788),(962,628949711434247861340417278008),(963,222656205258780),(964,1909593318791725106),(965,213860246470686),(966,11363487116369768685587),(967,217708537167902),(968,1860053722890649650),(969,1896082519909613618),(971,2367765),(972,3252501),(975,3186971),(976,3219739),(977,29017651170518961221894172),(982,8670969634171584471212),(983,3219749),(984,3252517),(986,3186983),(987,3252519),(989,8892389116999288766630),(990,1711436584052072507),(991,3186987),(992,1720444883556851791),(995,167680758104094),(997,3350833),(999,3416373),(1000,3449141),(1001,9187518980837935972488),(1002,11437233557518980341782),(1003,2629943),(1005,3449143),(1007,3547447),(1008,28714976930695593230434332),(1009,3416379),(1011,1080967826297438376),(1012,3449175),(1013,34155954726159423440871465),(1017,15975173135897138233376),(1018,3383643),(1019,136901614280841),(1024,14093884496543291547703),(1025,3416411),(1026,1878068121400131634),(1027,3219821),(1029,13020618931),(1030,96717644530287597978984473),(1031,3023207),(1033,3449191),(1034,3481959),(1035,13245014476742516326422),(1037,3121515),(1038,3416427),(1040,3481963),(1042,1071985919098699949),(1045,3187055),(1046,71032730817084561135534275),(1047,7748194942241286634894014892326942),(1048,70125077064037075755761816),(1051,3481969),(1052,96718677764131257345040425),(1053,136904701452472),(1054,1058466323251159240),(1055,6789217068525479542932),(1056,959367887847751827),(1057,136901613240344),(1058,1693419987928547369),(1061,37783433413506082359967800),(1062,76171182144862937689981130),(1065,1116998272919437369),(1066,8781713157804248031390),(1069,1711466822836650043),(1073,3137905),(1074,76171182144862936817508547),(1078,136904701288617),(1098,8523251547150365376687),(1108,337599988720112856326614842418943753019496),(1115,1080962877890748475),(1118,4868347812307238553694265598763058),(1124,1144046259231162536),(1140,119859250716795),(1144,113811936993429),(1190,7261696920056801952941164018335840),(1191,129206912049330),(1192,1144052858850607199),(1193,139653681225851),(1201,1080992568865448047),(1208,5111761502069724888019249667571816),(1215,112161730027669),(1216,16644833492),(1217,15034122361),(1218,1835129),(1219,136355549855849),(1220,9150449851756031451193),(1221,864791196093849657),(1222,5030617007164318757347617697235038),(1223,16644833480),(1224,7084369471803746623542),(1225,8670825501388973564058),(1226,959382182505652377),(1227,7859263336088862007444),(1228,8523301092793580413097),(1229,1693419987928932408),(1230,1071986469458452675),(1231,3121461),(1232,8781690634857973596329),(1233,215509513912350),(1234,3800349060048760324114),(1235,767553957074780194301421215794),(1236,68312389428000567644946627),(1237,14020088513050138124341),(1238,986399379270328466),(1239,1148547112294301903),(1240,139104127639708),(1241,279807698323500495343442468937),(1242,3383607),(1243,94905288791508336031121434),(1244,112163139592373),(1245,129207851565202),(1246,15772442770),(1247,11363739320698083385380),(1248,28714792440736857998065692),(1249,1148549312391004318),(1250,140203773485214),(1251,8523224525002509721750),(1252,8781708649255677542556),(1253,106665178718370),(1254,13020651699),(1255,1139522868595875996),(1256,139101912670395),(1257,1139541013624758459),(1258,120410684539026),(1259,14698569890),(1260,120410080559258),(1261,129208120131762),(1262,153522700824964436900500938772),(1263,1148540515224240286),(1264,140202699612334),(1265,93695551328666912121307177),(1266,11437260579666835947545),(1267,122060489056403),(1268,2941239),(1269,126457259958374),(1270,140203907596495),(1271,140201558532283),(1272,999919526484598963),(1273,16980222155),(1274,1067473522304589978),(1275,7010605019008228155546),(1276,1058452577610719378),(1277,8670956114574864375954),(1278,131404995747998),(1279,132507192058014),(1280,1121523314097201315),(1281,1071985917487964323),(1282,1148549312122773662),(1283,1148550408882839710),(1284,11363757331797856657444),(1285,1121496924677259414),(1286,314473646274547786197221392422),(1287,16711688375),(1288,136904768495799),(1289,36574175502958530512158776),(1290,3383679),(1291,38387896323314496458965048),(1292,38387896323316145659035704),(1293,136904768397481),(1294,122060489269402),(1295,8892199941622327484576),(1296,869299193969549462),(1297,3416445),(1298,3121529),(1299,1697925787183448124),(1300,140203907670206),(1301,136904768495785),(1302,136904701386921),(1303,117112082899139),(1304,8670969634171383308442),(1305,1391679361644118066),(1306,1121500773102297238),(1307,128452427086181558586368041),(1308,869297544769233046),(1309,8892199942722040438944),(1310,14093884496544566853711),(1311,8523323606392395554974),(1312,1720444884831821886),(1313,9371950397727291392174),(1314,136902688022697),(1315,9187334333254019203238),(1316,117112082899145),(1317,16712081609),(1318,139104396091548),(1319,16711688373),(1320,160950945671164982053787009060),(1321,16711606453),(1322,16712081639),(1323,113262516822174),(1324,140203236507855),(1325,1148521271623344282),(1326,8781695141208057634985),(1327,1148524020133961878),(1328,1391681012522254396),(1329,14093884496543895765071),(1330,16980123829),(1331,8080529691030267969683),(1332,136904768413877),(1333,94905289075240060961857562),(1334,1148521271623344298),(1335,16980517045),(1336,8892199942721839112352),(1337,13208364209916567371849),(1338,140203907703006),(1339,3137917),(1340,1724947384947802204),(1341,1071984267951423590),(1342,136904768397465),(1343,16711590041),(1344,1071984270165958695),(1345,14093884488297558319159),(1346,70124818809618394554597512),(1347,1085497268139327663),(1348,71939646596776409353797790),(1349,9334921797192333541524),(1350,8301904120816382165128),(1351,140202632290487),(1352,16980123805),(1353,8892375605649106927791),(1354,131954818482281),(1355,140202632339649),(1356,7121298996998348071081),(1357,1085495069048692899),(1358,70126220762173494508462216),(1359,93090424349585941761245209),(1360,14020088513049064382517),(1361,11806208973589176557600),(1362,11437260579666835972118),(1363,93694149362605961423241238),(1364,93694149362606511313272857),(1365,213860581916690),(1366,13208440772759567261734),(1367,111225344864161882050404425),(1368,11437274092115052650518),(1369,1616862093603881057),(1370,13208440772759567261766),(1371,14130498728526183071776),(1372,8634112169872106864802),(1373,1044962120432017571),(1374,8781690634857772146851),(1375,9187302805307043135638),(1376,8080624266071344644251),(1377,1720444884228071518),(1378,1135019818925662394),(1379,111225344864161882050142249),(1380,68312352435422232300568732),(1381,6003873048565644573454822088712200),(1382,128658297348243),(1383,1071986469458731210),(1384,559611164336586053228418064542),(1385,3137847),(1386,139653010940079),(1387,314473645684265486637397852198),(1388,108202919607636519910039593),(1389,128658296758419),(1390,959370086870974611),(1391,17114710079),(1392,11363757335096324431908),(1393,302091525688108563115014668338),(1394,1715941285204705374),(1395,4686036005156035477596),(1396,1724947384947671100),(1397,7859141737248246145160),(1398,855787295844245658),(1399,76776087785534671074099400),(1400,76473745650161622579617944),(1401,517290344783808112144473411680275635322964),(1402,1720444884026400827),(1403,1013424278253830296),(1404,8781695141208057520291),(1405,8707921672961980448926),(1406,124258908389563),(1407,58337681405927365620793497),(1408,7121289989798959063200),(1409,986399381552259228),(1410,71032767638504118662086810),(1411,1720444884026744894),(1412,309521885453336992541498056726),(1413,71032767724088456044175514),(1414,124258908332215),(1415,1711437685778645084),(1416,13245041498890372005926),(1417,6789221562228831101064),(1418,11363464597822077575204),(1419,1139543212782231701),(1420,128656686538949),(1421,140203706294465),(1422,102266796671027),(1423,140201558532279),(1424,7084401006900703273116),(1425,1148531167630713006),(1426,9408924972659376513193),(1427,140203907309743),(1428,71939646596765414036332702),(1429,11437274092115052650534),(1430,11437445232199628939305),(1431,8633941019887496151101),(1432,64079857656643871470452882),(1433,9371950397727291424942),(1434,923343489412317364),(1435,7674750865952830988453),(1436,1076488965346123938),(1437,1720444884831682591),(1438,139102919499962),(1439,131957302050973),(1440,1040435979809480854),(1441,115459500160690985425125470),(1442,14094177263506634424379),(1443,11585127268431583174682),(1444,8523251547150365376681),(1445,309521886228302930912586727472),(1446,8892402627797768020144),(1447,119860995194963),(1448,122609372348567),(1449,123156108107928),(1450,71637414930178279128506504),(1451,869299194036617277),(1452,8670825501939333480611),(1453,14093884496544164274270),(1454,1008928922883293336),(1455,14020088513050138386523),(1456,1711436585126076507),(1457,7416419872882147139734),(1458,38387564223372725263777840),(1459,855787295844130979),(1460,136902688047273),(1461,1711437685778645052),(1462,8523206504556082290853),(1463,1724947384343814236),(1464,16980123835),(1465,1008926177526521949),(1466,114852565098909483112341557),(1467,1711436585461702716),(1468,7158192487895150117023),(1469,113263322398919),(1470,139103993036956),(1471,14093884496543492849695),(1472,14020088513049064284189),(1473,14020088513049399828509),(1474,1067481766225600674),(1475,132507057873052),(1476,132507192090782),(1477,1004406083547447455),(1478,869299194036461723),(1479,15532428756830967447588),(1480,7416419872882147139732),(1481,1396149973036736537),(1482,8560226109437932544153),(1484,1035927981531652261),(1485,9298082356639026282652),(1486,8670956120073295003800),(1487,1040437629345521833),(1488,3800475159739217780754),(1489,1121502422638174372),(1490,1720444885033402430),(1491,14020097521898660306997),(1492,9187383865151929393302),(1493,136902687924377),(1494,14093884489946221781051),(1495,8781713157805590323373),(1496,124259109609619),(1497,7859249834636969795720),(1498,123159933067357),(1499,131957099831405),(1500,819747501359243321),(1501,58337607587423674300604569),(1502,136347026006057),(1503,1071984270166769859),(1504,7859249836836194402440),(1505,139650460000379),(1506,1013430326239125663),(1507,8707921675710759395486),(1508,1720444882952609847),(1509,128657491206267),(1510,127008828047506),(1511,15504007314),(1512,1004404981955256466),(1513,896305464849564173465694257226),(1514,12214296627),(1515,864791192536604731),(1516,126458804101314),(1517,8338932739496235008195),(1518,138554170097787),(1519,8892402627248079315142),(1520,11363640238757300838436),(1521,8781690634857772048547),(1522,8892402629447102578844),(1523,72846562340430663319314588),(1524,1071983718196175011),(1525,8818561578617231671459),(1526,819747501359702073),(1527,7859182271295569412253),(1528,96718677547955176495046704),(1529,8191340763710882070687),(1530,11437260581316170539046),(1531,139653010899039),(1532,14094177263506634293307),(1533,13872771297529086025832),(1534,105565599555647),(1535,864790095776915513),(1536,314473645831970057910187647026),(1537,1085491218744877215),(1538,1835093),(1539,1139541013624791229),(1540,16980467905),(1541,1835220),(1542,8560329705973391835302),(1543,16711688345),(1544,15385134050509878419509),(1545,16711999689),(1546,27505866598602031528951835),(1547,16711606425),(1548,11437553315291949621270),(1549,1342104577746755623),(1550,1873567272162672734),(1551,111225861386504544165683241),(1552,1245281),(1553,16711688289),(1554,16710549528),(1555,114859537981652103437107245),(1556,96718234826099056934559785),(1557,1445725306756800571),(1558,15034122440),(1559,8855491107651666583633),(1560,1013431975908991131),(1561,108203546810446375008264233),(1562,1711436583985127484),(1563,96718234826099057001693225),(1564,1638521),(1565,8744675526429528965284),(1566,31132717844412317951049746),(1567,15385134050510482464818),(1568,70730646769477212795895867),(1569,109962438058089),(1570,855786745484386458),(1571,14698586260),(1572,1507448),(1573,128657827389637),(1574,164382223220766),(1575,8744603470484557111450),(1576,3825639465),(1577,17046659131),(1578,1787953244006555682),(1579,756688303973269527),(1580,105561639608375),(1581,128651384201327),(1582,131957099847791),(1583,8855473088856519991360),(1584,9371810782839703584831),(1585,113262651236535),(1586,102266125508775),(1587,8855473082259450224692),(1588,1085497268139065455),(1589,1616859343012642866),(1590,132506252288160),(1591,111613786210450),(1592,22972025781609006702493714),(1593,2031840),(1594,4132561623149539852316),(1595,732891937652797083806635180040),(1596,2804103279580172009500),(1597,8560325192478562525320),(1598,1071986469458690091),(1599,8892375602350102462600),(1600,139101442908347),(1601,869297544701878422),(1602,1720444884227678255),(1603,98966449619093),(1604,855785096552505507),(1605,1058466322579734674),(1606,120410617757855),(1607,70730646787499310638424168),(1608,71939646596776409353871506),(1609,1076489519061647518),(1610,131407411994782),(1611,8671010170415514697886),(1612,129206710583459),(1613,129206710624419),(1614,93696436758871651297673241),(1615,1040456322787778709),(1616,37783396483986936281129015),(1617,124259512279187),(1618,13208891134371571752998),(1619,92367097372725),(1620,1053954476615459010),(1621,11364045560524539576340),(1622,67405695063286846179213458),(1623,117112149917858),(1624,72544109475046431921832072),(1625,1720444882952659003),(1626,96718751551107552183230505),(1627,126452360945775),(1628,1638497),(1629,14056689230934203318292),(1630,164382088986652),(1631,14020088499305101877301),(1632,16711614569),(1633,1144037464950333535),(1634,6247611085872532137038899719929906),(1635,136905372541112),(1636,4612100382032457539620),(1637,16980156603),(1638,15532428756830967447572),(1639,999919528095203486),(1640,13624737989),(1641,117112082882760),(1642,14020088513046916735013),(1643,14020088513050473570349),(1644,1711436585461309485),(1645,2031816),(1646,14315105791298295660616),(1647,3894668353094833904611665870913630),(1648,116561118437440),(1649,123709957873817),(1650,139102919499973),(1651,13624737991),(1652,72544220132995625156960456),(1653,8744621485983115149468),(1654,109964048670784),(1655,83419239239165634297397269),(1656,1736825),(1657,29017208394613598349262876),(1658,15385134055459090219058),(1659,1400686560898859058),(1660,3121467),(1661,115154685747236362636640330),(1662,13909417057456738754619),(1663,139101912670389),(1664,8560325194127494381704),(1665,138554371817629),(1666,7859159753297432559769),(1667,8052884166607562656712611015761954),(1668,120410819125402),(1669,140202632290491),(1670,9187528014427953094850),(1671,75264413961645524434567334),(1672,1612350796187099209),(1673,314474553079800153585719148592),(1674,732891939128536614101915607076),(1675,16711491737),(1676,72846340790327503502999688),(1677,140203907621071),(1678,8228103644170304176287),(1679,14020097521897586565173),(1680,93696436785893249061896230),(1681,1062978720179380399),(1682,869295345141883030),(1683,140202833830078),(1684,1148547113099509926),(1685,1720506457818644542),(1686,14093884496544566878287),(1687,1080995314088116392),(1688,7464813133368156222544847806677065),(1689,41209962542640873828522995521682210910),(1690,302093943761122232056760696882),(1691,36876702078740270359707698),(1692,1013431974902620345),(1693,819753550150434983),(1694,14020088513050138288205),(1695,120410819035284),(1696,5050909321196418182810300444950690),(1697,309521886043610281603397730324),(1698,616566985941798689501686956184),(1699,136904701313193),(1700,527418074038704356781139853448),(1701,1720444884228071486),(1702,1396151622304178207),(1703,1148548761762881719),(1704,6490680577825688097965428208623653),(1705,115759333264081156944863273),(1706,9408897926320587399322),(1707,9372022455321329320094),(1708,71335294362929935181734050),(1709,11843372712351337291829),(1710,108202919607636519910367311),(1711,8670825501388973662362),(1712,15385147566257972330546),(1713,114912388505794),(1714,120410080764051),(1715,1711436585125773371),(1716,68009198652322638539915417),(1717,3121473),(1718,2535603291982257610035910807035945),(1719,69520023853916902279889046),(1720,96217469214866),(1721,105565331120191),(1722,1148547112294277310),(1723,8707921672962852929743),(1724,218259971137554),(1725,1720444884831920190),(1726,210015244476478),(1727,140203705983159),(1728,8892402629997261234383),(1729,8892402629997261094961),(1730,1720444883825385534),(1731,1720444884832018511),(1732,14020088513048997273629),(1733,8892402627248079167657),(1734,1720444884228071515),(1735,10403119255),(1736,140203505017022),(1737,136905372475561),(1738,1071985919434211494),(1739,75262569062031781549850772),(1740,869299193499590805),(1741,102266259726501),(1742,851282594758877330),(1743,981897982089142466),(1744,210015244632155),(1745,130305551278274),(1746,64080853794336300875415704),(1747,5111761500859396944701739247140916),(1748,767592343199653063989620260905),(1749,851279295821291666),(1750,7785354762053322211474),(1751,11437274093764252966950),(1752,8043739782374401204373),(1753,76171071441878296795906217),(1754,1058470171340456117),(1755,13020602547),(1756,8892393620597372362921),(1757,140203236270255),(1758,140202632290463),(1759,8781695141208057569449),(1760,132506252460233),(1761,16980467893),(1762,16980517051),(1763,112162871140533),(1764,918837140670292132),(1765,8707921672961711890595),(1766,954870333856481429),(1767,959372836052836505),(1768,136902688039081),(1769,8892402629997260972201),(1770,23576045938032805247467550),(1771,70126220726137000102748296),(1772,117112082702489),(1773,15347970323293260890137),(1774,302086991293758627545447022617),(1775,130307363242181),(1776,124808261599429),(1777,8228234248008869593235),(1778,41875550215040179770996641312555884597),(1779,8080520683831013228691),(1780,11806407135271785529389),(1781,129207516225731),(1782,1711436585125814331),(1783,8523265061247782371497),(1784,124259512377522),(1785,42206883551859567470766568871793246362),(1786,136904768413849),(1787,113945427755606422961070112),(1788,14020088513048594579485),(1789,14020088513048594620445),(1790,7748821399743546596121815091208248),(1791,29017651170518961221894165),(1792,96717496956336108619628573),(1793,16980517099),(1794,117112082858165),(1795,1121500773102297254),(1796,559603305986690145413538037923),(1797,11806407135271382786080),(1798,38388007008282537538076732),(1799,878300893853974677),(1800,1121502420557537426),(1801,117111680204948),(1802,9408708772937214533798),(1803,140203706032315),(1804,7859218298442515480729),(1805,7010591510958326489251),(1806,7859159751647963676825),(1807,8781713157805590405283),(1808,126035018195834416413818922),(1809,94569476980901),(1810,11437553318590417379366),(1811,1711436585125765173),(1812,7859128224800700661913),(1813,14093884496543895789647),(1814,878304192523108507),(1815,810737553594581141),(1816,1148520721666203814),(1817,1720444884228071521),(1818,93696436957034982704324649),(1819,11437553315291949621286),(1820,1044948926493917320),(1821,1062978718233223331),(1822,131405465313438),(1823,72845197051658138817970329),(1824,70125113957525223174865049),(1825,574474002033287802400930152614),(1826,8855509136350269907053),(1827,8560244123836442230920),(1828,70126183994798782717378696),(1829,8855513644349823500479),(1830,140203504681135),(1831,140203504943311),(1832,140203504623791),(1833,1076482920313839767),(1834,41376886793488085464959554867162308762),(1835,9298023808193998979221),(1836,7010591510958326538409),(1837,131407344656581),(1838,7010609527555859275939),(1839,1148549312391266462),(1840,102265051635863),(1841,8634062631926547128506),(1842,562167574122554729435578695285163590041630),(1843,4686035996358868475963),(1844,4686036004055584088123),(1845,77077655076578633851642046),(1846,70126220762172394527023240),(1847,4686036005156035239995),(1848,864788446912536744),(1849,873787398823288983),(1850,123159329726664),(1851,9187383865151929393300),(1852,1040455773703495846),(1853,139104060276929),(1854,140201558548671),(1855,7674750867053080813721),(1856,11806713380046446723101),(1857,8634112153374935605300),(1858,122609372487854),(1859,16040845503),(1860,72846562344937562891083951),(1861,66196215737755668879589533),(1862,1148544913472209071),(1863,107212988154007),(1864,106665178718354),(1865,9187550532427431878822),(1866,7637866384454172639403),(1867,119860459299015),(1868,860289794953273506),(1869,8781690634857772146857),(1870,71335294344902343740719266),(1871,1144052859924340848),(1872,139654889947259),(1873,9187302806956243468435),(1874,9187518994583979081924),(1875,1445724207110955067),(1876,1067454278904684692),(1877,9372026958920352137279),(1878,1067470223769706644),(1879,1067477920552427668),(1880,77076621914775524683792534),(1881,1148540515224502446),(1882,103915929772194),(1883,13872496541113814360117),(1884,14295654548),(1885,7859141737248313286809),(1886,873797844854939794),(1887,9408879922918737649830),(1888,1085494517682479270),(1889,8191340772507377950892),(1890,71032472495102539003814066),(1891,126455112474729),(1892,16644735128),(1893,864793395117137981),(1894,7121298999747529793705),(1895,7010609527555859259555),(1896,11437553318590417281059),(1897,7121285486749557342374),(1898,5030565002197725974164590453653668),(1899,594283158614169680468738654371),(1900,264946674347497482404600463388),(1901,112163139592379),(1902,140203236245679),(1903,9335002860335821774996),(1904,7674750867053080805528),(1905,71939646596776409353871518),(1906,6936804533563976655011),(1907,127007687401635),(1908,8781708641010212880551),(1909,1878069771338784859),(1910,4300326452619072284963998948040850),(1911,855784546662473897),(1912,1040432131384615062),(1913,864795043109781656),(1914,2535603291982257610035910807093289),(1915,1040435979809628329),(1916,161083554103324),(1917,1085497266528575663),(1918,4706091024656767464244714648445094),(1919,8855450578560132645024),(1920,7121289991998452154522),(1921,8523265057399156056214),(1922,113262516986039),(1923,96718677547956825762471968),(1924,140203706294479),(1925,1148531167496429742),(1926,60453080175277038141472920),(1927,140203907334319),(1928,115154685603103580226994202),(1929,579423343010606505986220114079),(1930,8634062631925674623125),(1931,96718530190178667869995049),(1932,6936804533563641110676),(1933,1148547113099706558),(1934,1085491220154228896),(1935,1053962723623739546),(1936,72846303896839356083912840),(1937,7121271975400382472352),(1938,123708817055904),(1939,2974055),(1940,12215083159),(1941,842270998262964375),(1942,29017651170518961557438492),(1943,8855274923878597517424),(1944,8892402629995449065648),(1945,15704498299),(1946,116560715472954),(1947,124258908332213),(1948,1148539965468721359),(1949,108203030301612311140818985),(1950,15033426015),(1951,128658296529007),(1952,124259512524978),(1953,139104060276923),(1954,123159530414173),(1955,15034122392),(1956,76775940211555689762717816),(1957,17047486559),(1958,127007687327907),(1959,14020534418892412371052),(1960,13208440772759567261769),(1961,7859182273494592667801),(1962,124258908332179),(1963,16711606324),(1964,15705358435),(1965,4685954937063872380966),(1966,9371999958208074203174),(1967,70730646814520908402647144),(1968,8486367065098930667583),(1969,105565196886077),(1970,139654890078331),(1971,13208922725546103660648),(1972,15533212478833507164264),(1973,14131259929231581241448),(1974,12214247475),(1975,108207716346633461786116148),(1976,102265185853589),(1977,1144037463138140328),(1978,128107333427397),(1979,120410080796831),(1980,1062978719843868847),(1981,2031828),(1982,589329885639389040764133908645),(1983,628944270603787702757120868456),(1984,986394983572717723),(1985,1148531167496462510),(1986,9187528014428355731650),(1987,31132459540458438559776791),(1988,8338788611661627687075),(1989,14020606488581078204476),(1990,138554573144173),(1991,6936804533563976687785),(1992,105564391481393),(1993,63475763668198435427893396),(1994,9408879933363896836265),(1995,14131070750554407780460),(1996,139653681725563),(1997,9335115453074278408338),(1998,7527140877968797483156),(1999,7637816842660053696670),(2000,7121267470700773654676),(2001,122060489179298),(2002,986399382089195682),(2003,15704514683),(2004,115461049885357058189426750),(2005,1245257),(2006,1638552),(2007,1693419987324641335),(2008,62266690297158011813347483),(2009,113263121064133),(2010,128106930692293),(2011,959373385405841557),(2012,959382182371434658),(2013,100067638714425),(2014,106663500767381),(2015,9371765743541136859193),(2016,76775054556170969553494184),(2017,1017928977527300258),(2018,9187424405246566531220),(2019,8191340772507377950882),(2020,94905178138070439944429594),(2021,108207716328602570064748608),(2022,102264782921786),(2023,1117015317832917192),(2024,139652205445246),(2025,999919526820143266),(2026,7527140876319328600212),(2027,8855473085557985108026),(2028,14228717689),(2029,940911205944674543591455359102),(2030,7261726630617744612908877915062376),(2031,1616862092395864126),(2032,1058467972921122978),(2033,1711473424000327772),(2034,1891617409095147612),(2035,864790092890742843),(2036,1058461374173585554),(2037,1017930626794692770),(2038,824258248618221716),(2039,39216992801523040988052408341697380498),(2040,824258248953856148),(2041,5152326321881675633144492010619050),(2042,42207857228854686786719678552132247725),(2043,16913350779),(2044,102816351060133),(2046,98964167139383),(2047,9408843900718117511326),(2048,8707723493685574607012),(2049,9187564044324349452482),(2050,115159039809417574506922058),(2051,8080529691030267969695),(2052,9187347846801680384148),(2053,136904835408037),(2054,105557344608311),(2055,105565600006207),(2056,1148554259388391624),(2057,66196289538246061134823594),(2058,140202833830096),(2059,9408924974858399916207),(2060,70730388681709314490458274),(2061,8633941019887630368831),(2062,999919527893991621),(2063,72542633564371649588830312),(2064,11585393017643304673306),(2065,115461271246285942704291899),(2066,1049462423135264965),(2067,102266796236863),(2068,9297996782744386895935),(2069,42208100647480187694647301406014029880),(2070,14094366441079263150174),(2071,5152346128316033292297679825338462),(2072,13423018105),(2073,190088386348008165246035233521376253553734224549052510),(2074,1085480772847411358),(2075,9372026984762097385631),(2076,120410818699411),(2077,11585375003244795224090),(2078,122608030015637),(2079,510089936098419493731738828946),(2081,959373384130732181),(2082,115461271264321231934931038),(2083,68310876628332994337489059),(2084,71939794188732401953521810),(2085,6247576424156337638436999453360148),(2086,115159556345275442208391262),(2087,1117003221728329884),(2088,71939609590682877617750162),(2089,986403780672569493),(2090,111228259710937055728861288),(2091,7859231816388424515733),(2092,67706967197418980776419483),(2093,1720477324451766382),(2094,1720514708115996782),(2095,819738703185780789),(2096,8818561601159636050084),(2097,7785381783651690504342),(2098,1062978719843958959),(2099,13208332681418627276841),(2100,52178243294709244542988366859307597850),(2101,522472963416333114554352582802),(2102,427441510614226947383157761527430594650130),(2103,9408893440315293737114),(2104,1058469622188753103),(2105,851282596168188059),(2106,39216992801523040988052405043095388306),(2107,1013430326641901727),(2108,139652204838995),(2109,22016500206518846032668551953246330371007755124830),(2110,940911205944674543591858061438),(2111,7084387463658375430199),(2112,8486367067297953923135),(2113,106663500800151),(2114,111225787599531549674766384),(2115,96717496956335008839499805),(2116,7010587004609114611861),(2117,927842140230459543),(2118,76775644937549720843518073),(2119,116560715784250),(2120,616558219569349973360910762130),(2121,13872816333525359730792),(2123,8670929096825860694165),(2124,1058463024514875573),(2126,58035154713018495121809467),(2127,986405429805883578),(2128,75263934242698123449655452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c411089bb1fdd 0x21660f980cb13ce 0x7cc42c89cd06b1 0x15842b18209090a) (w 0x4ec1d1806707e2 0x26ee08b805290b3 0x196a4c9c29f1325 0x378a5cbc567069e)) (q (w 0x94077800b1376 0x272c1b081f303f2 0x26ee5cb855d1326 0x272e2ae89cb06b5) (w 0x2c125acc29f16b1 0x3e94582c7070aba 0x38ec2ae89929bc7 0x19c42c89cb1fdf))) (q (q (w 0x3fbc7d2813b07e2 0xfc4033813b10b2 0x2e5c24d89ba9ff7 0x21647f78ffb1bc6) (w 0x4ec1d1806707e2 0x2d644e58fa48277 0x2d647e983f100ce 0x3f0a42cc06707e2)) (q (w 0x19c7f783a3160a 0x19c7f78fa507e2 0x175483a49bb87e2 0x32c11084850016) (w 0x15842b1820913e2 0x19c42c89bb13ce 0x21a481648598746 0x272e4af89bb9ed2)))) (q (q (q (w 0x180431286191eca 0x41347a74b978afe 0x3e34577843312ba 0x132426685950bfe) (w 0x7d40ae8025006a 0xa7c5b3835903de 0x15fc7b28b972032 0x312c2b380c5191a)) (q (w 0xa7c72e8034972f 0x32345cb859f0016 0x3b3a5cbcc4b1aca 0x2e5c7e38ec3053e) (w 0xe8c03383f10e8e 0x272a5cbc8590276 0x15fc30086250c32 0x272e42c8f650276))) (q (q (w 0x219c5118f8b12b9 0x3d944af89630e96 0x3d342bf89cb1bc7 0x159c1a683632032) (w 0xe8c5cb88591896 0xcb478649cb80ce 0x8c1d48c0f04d6 0x228272ec4350c62)) (q (w 0x2554767c8d515b2 0x1a147c5885d1026 0x42241288f0d92ba 0x145c0128dab043a) (w 0x180472e862b0866 0x1d6a6d5cf5906c6 0x18ac1d48a0f1e1a 0x36ac21c84370046))))) (q (q (q (q (w 0x3d6459383630c02 0x1c2c0a981591fee 0x3d344e5859f006a 0x4ec14083f12032) (w 0xd340628c8d1aca 0x21646258567069e 0x54e0338b970746 0x251a140c52f1231)) (q (w 0x272e48b84398a5e 0x54a6d5c72712bd 0x3d947c541538e7e 0x3e344ae90051cd6) (w 0x126c7a6838d2006 0x3f1c76189f108d6 0x2e5c1b181530ac2 0xe8c03383f110b2))) (q (q (w 0x35dc57d40678276 0x256a09dc509191a 0x94420686851a66 0x54e30081c303a2) (w 0x256c50b907b1311 0x9424f86f50d0a 0xd5c4af8153044e 0x3d94300834d0532)) (q (w 0x920a9c63304da 0xe8e0f582491e62 0x2166483880111b1 0x211c7b08695142a) (w 0x26243888785142e 0x1e164af895b1eca 0x75c4d6809f0b7d 0x1b9c50b82e105ba)))) (q (q (q (w 0x18040cb82510d0a 0x127c76d409f84da 0x257c04f878520f6 0xe8c1ac8eb512b6) (w 0x1804319826d02a6 0x314004800707e2 0x4ec7b285090ace 0x27e033841d0842)) (q (w 0x89c0a9cedb1319 0x5dc4af81eb04d2 0x27c2168629004a 0x243008595006a) (w 0x4ec7b280c50afe 0x14242b38c8d0842 0x1bd204fc067083a 0x92373c4bf099a))) (q (q (w 0x3f3c2d4478584e6 0x19c20e8509191a 0x95c4c6409f813e 0x89a4c4c57f099a) (w 0x262401a81eb04d2 0x257c0a9800902ee 0x11742168629004a 0x3142bf8601013e)) (q (w 0x3234210813b1eca 0x19c20e85090ace 0x256c2188fd8813f 0x9b41d183591b8e) (w 0xfc43198fcf006a 0x1b9c01a41538526 0x371c1ac81eb0426 0xa4c0a9842d004a)))))) (q (q (q (q (q (w 0x323406283f1013e 0x19c20e85090ace 0xa6469d8e78813f 0xd4373821306b2) (w 0x9a41d1822682a7 0x39e24c4c42102a6 0x244c6c035034a 0x2e5e11f85fe95f7)) (q (w 0x2bec357c6af0dea 0x2624012849f161a 0x240bb84210836 0x2bee1a6870a9313) (w 0x108430e83f11312 0x10746468567018a 0x262604f80670a12 0x54e004815303fd))) (q (q (w 0xd640a9823d0745 0x9e437341538842 0xbcc44b43a3806a 0xe8a4c8c99105de) (w 0xe1c1bf849f0d5e 0x262414981531b8e 0x106c1f8809f0c3a 0x14242b380c5191a)) (q (w 0x19c20e84210276 0x54e2178f7a813f 0xe8e0f58f7d044d 0x1abe29d853d1229) (w 0x2626481880111a9 0x27c03381530c59 0x99e0f582669a67 0x1d3c42c8ac31d55)))) (q (q (q (w 0x39761c082669aef 0xd413381d10819 0x74613890590b2a 0xa6450b829310a5) (w 0x99412883590d0a 0x3f3c01a819903d6 0x7444af895b0afe 0x18d47b283f10c02)) (q (w 0x3142188025085e 0x35dc3428e9a83a3 0x257c42b8a150e96 0x7441b18edb0e72) (w 0x3e347b284210836 0x18d4218857f12ba 0xd620e8cf7b085e 0x74469948539b8e))) (q (q (w 0x14242b38c8d013e 0x19c20e84210276 0x99457d83a2813f 0x10bc2188633004a) (w 0x28a47bd86b30842 0x32342cf803507e2 0x10742b380c5013e 0x18d20e8c0670a12)) (q (w 0x3dec217862d1f2a 0x27c2cf803503a2 0x10842848c8d0836 0x273a04fc067083a) (w 0x17fa0e8c7470862 0x27a4e7c2450492 0xc4c328409f8e7e 0x18cc13b840b05c2))))) (q (q (q (q (w 0x40d420846518c02 0x3f048154afb8b2a 0x194430e895f05c2 0x40ba328c40f0c02) (w 0x18a47b9830b0642 0x180457d840f0ca2 0x398c21d46518afe 0x159c0038bd10042)) (q (w 0x142420e84210276 0x256a57dc067013e 0x18a44af81752066 0x24300865115f6) (w 0x32346ce90530afe 0x1c5e880e5003e 0x108409d85090ace 0xfc4033809f083a))) (q (q (w 0x263c2ca8efe8ca3 0x10bc2df898095f7 0x843288afb08ba 0x27c0038bd101ca) (w 0x19c20e85090ace 0x2bee80688ec8ca3 0x165c0338153131d 0x9ac20841538ca2)) (q (w 0x24442a189268ca3 0x159c6468f9a9a67 0x1424003809f02a6 0x14242b08067083a) (w 0x216204fc067083a 0x220a0a9c74b0d2a 0x14fe48b89290a7e 0x2166294852d10f5)))) (q (q (q (w 0xd2735cd991c21 0x26ea74dc59f164e 0x18044af8f650afe 0x4ec2848c8d1d36) (w 0x1894033841d0842 0x26ee39f809f0c32 0x32b621d80211959 0x108409d89bb1cc5)) (q (w 0x32b40338509083a 0x27c3128509000e 0x26ee033841d1376 0x145a656c26f0821) (w 0x92708c0071c22 0x3a6e76d826784ce 0x378c216836304cd 0x4d429f42678c62))) (q (q (w 0x99c30f843b1e4a 0x99e2bf800902ee 0x12dc1ac821502e9 0x1c133829306fe) (w 0x8f420642678012 0x384413344b786b2 0x9ac5ab8de284cf 0x15fc1338621065a)) (q (w 0x2d5e1218b9684cf 0x1c2c1a68ff9044e 0x378a5cbc1eb0c62 0x99436183a306c6) (w 0x10c40128b970c42 0xe8e210841b085e 0x255c45d8b751205 0x288c4ae86c392b2))))))) (q (q (q (q (q (q (w 0x35dc4af4de390ce 0x1c2c1498de31c23 0x378e7b2857f161a 0x99c2848d270842) (w 0x349c2b380c51376 0x108409d83f1013e 0x10746468595006a 0x12da133c0670a12)) (q (w 0x12de149837f0646 0x3b0e497852d1111 0xd42668d4115dd 0xfc421783a3161a) (w 0x4ec04f841b0012 0x32344dd857f0842 0x10742848567018a 0x2c3a1d1c26700ce))) (q (q (w 0x288c7ee8f8d1e8a 0x411443488671026 0x35044af8f650c02 0x2bbe210841b0012) (w 0x2b9a587c68912b1 0x25744ab8f450d12 0xe8c7c6895f12b2 0x26ec2bf84210276)) (q (w 0xe8e1338067083a 0x18c476d8b530ca1 0x19462178431181e 0x5dc318842d1d35) (w 0x18ac6164b538012 0x3b743288b531d37 0xe8c2cf8035096e 0x32344dd809f07e2)))) (q (q (q (w 0x10742848567018a 0x25c2328c26700ce 0x3f2c4834b538c3e 0x99480582269e1b) (w 0x941a68357172e 0x106c21784310e16 0x2d4c61642658842 0xd41328e9b0c02)) (q (w 0x27c32883a30b3e 0x32344dd84210276 0x10742848567018a 0xd2132c26700ce) (w 0x133436442678b32 0x19462848e628747 0x187c0d38e071ee5 0x3a6c0048aef185a))) (q (q (w 0x15fc37483a30ca2 0x2f4407285be8747 0x14240038f750ace 0xbc2d48651083a) (w 0x27c1f883a30066 0x19c20e84210276 0x10ea1d1c2651376 0x41bc5e880210b0a)) (q (w 0x1044697875a8b0b 0x10bc315861f12e2 0x367400f80e50b0a 0x349c83785a117a2) (w 0xfc430082650746 0x4ec04f8509000e 0x26ec033841d0842 0x1c2c1a68d9c813f))))) (q (q (q (q (w 0x9963a38567191a 0x15821d1c31d1359 0x10742108265013e 0x19e03380070a12) (w 0x167c2d08edd0069 0x233459688fa813f 0x99647288991232 0xd721f8cc171e8d)) (q (w 0x85442945859db6 0x4242328c4030526 0x3182429cdc70526 0x1acc3af48e597ae) (w 0xd406585689233 0x8841d449718a12 0x2bbe106896e9377 0x2bbc6c2820d12cd))) (q (q (w 0x2bbe7d4874d1d06 0x2bba12bc2570049 0x424c4238773142a 0x1abc6994aef97fe) (w 0x2d4e24080348d5f 0xd825cbc3c91959 0x140c2894bd18e12 0x31423d802497af)) (q (w 0x32b628485630ac2 0x379a53cca790e99 0x167c4f64d338542 0x379e14c8f0093db) (w 0xe061c0821906b1 0x3d82741c9630e99 0x1d3c3a58eab0d16 0x243434587529e03)))) (q (q (q (w 0x3a7c38f896711be 0x192c1af4e9f9e02 0x3cc610485650e12 0x1c2428489f906bd) (w 0x3a424fccd650ace 0x121c1af8e919a66 0x27e676d89f90c96 0x37627a7cedb1bcd)) (q (w 0x60c63b4f698a06 0xdb414383408307 0x3dd60aa8d5898ef 0x3df628180710a35) (w 0x35647ba819d1fe5 0x20d44098ab49eeb 0x2652255c4ab0966 0x17142ef49958a06))) (q (q (w 0x3ea6295892e9f37 0x3bd27e0c0870015 0x15e43bf4ef586ce 0x20844354fcb8af6) (w 0xc42cc84289f9f 0x252c61786d89fbb 0x1a469f4c2f92d6 0x3fce63182d89fdf)) (q (w 0x51c45d828b1349 0x8dc0828523100a 0x1a545568ab519be 0x424c42788151092) (w 0x3d945778f5912aa 0x3b3a577c60112ae 0x213c40a8f590d2a 0xf127fbc95517f6)))))) (q (q (q (q (q (w 0x3614259810506d2 0x205450a8ab50d2e 0x1c4450b884f108e 0x1a5445088bb05fe) (w 0x3fdc1608f651eb2 0xfcc300895712aa 0x306c3224aef95de 0x306e03385128c8b)) (q (w 0x33c47fbc50307d5 0x2bbc3008cdf0afe 0x2bbc33c86950e4e 0x337e072813695df) (w 0x2bbc4aa4ff9820e 0x4d478e4aef92ae 0x15fc6e08f3c9e3b 0x128c0334ffb942e))) (q (q (w 0xa447a989951372 0xc2448188d51106 0x33c47fd830505e6 0x1c9c57786330c02) (w 0x26564aa88a10d2a 0x255a577c2151c45 0xdf46fc4995932a 0x388e23f84a49bf3)) (q (w 0x288c1bc8e010e75 0x380642887771092 0x3fee2bb83790e75 0x161c2c489a30ed2) (w 0x174c41645878e3e 0x20b667f87468b13 0x1292032c0650015 0x19bc23f84e30866)))) (q (q (q (w 0x400e0338bd689c7 0x140c802c0710a2d 0x27e606289f8a017 0x23b2806d00319e1) (w 0x26ac713890313f2 0xbfc38888491446 0x2574805871f1176 0x403432f866d170e)) (q (w 0x265467884e31142 0xd2271c6330c02 0x27e61e489958796 0x38ec5ac847f1db5) (w 0x175414f867ca017 0x138e271895a8cfb 0x3a2e1498e8b0049 0x4036745847f0cb5))) (q (q (w 0x16ea80cc47f1c75 0x4d420a502b81da 0x334469f502d8656 0x138c3148c38a05f) (w 0xa6c70d44e392b6 0xd9417d83f89c37 0x2d6e3938b5aa067 0x5c40eb4f6b9ed6)) (q (w 0x13c44675041863e 0x416678f8d3ea09b 0x1cfc5268b1701d2 0xd62837c7431c06) (w 0x2b042b2507b83d6 0x91c1ad4ac18ac2 0x1bac8158a4ca12b 0x426e11e86f4a057))))) (q (q (q (q (w 0x1962851c29f06bd 0x1cfa274c6f509d2 0x138c4af50a5962e 0x429e27085b489c7) (w 0x2bda854d02517ad 0x311c289807108ba 0x285a855c5031ed2 0x22ec345871f05f6)) (q (w 0x18044ac895d1206 0x42a42bf90ab12aa 0x138c4ad862d1ef6 0x7ec0af50a998e6) (w 0x8dc0a38dd4a157 0x1f820a3c74d100a 0x2e94105822d0926 0x38c38f86db0db2))) (q (q (w 0x8de7b48cf08417 0x8dc3f0c5391105 0x11745eb50ad92b6 0x15fc29589290b6e) (w 0x82c5b5445d826a 0x1454033865f0e6e 0x33c42818563190e 0x211c5118837142a)) (q (w 0xc043888849109e 0x42b445d845d1106 0x256434586010afe 0x42a44ae871f12aa) (w 0x82e271862d12b6 0x1ce41d3865f2015 0x75c1b18eb50442 0x9ac1e781970816)))) (q (q (q (w 0x2bc0368089006a 0x4c8388fbb0162 0x140c4ab8f69026a 0x14e44948af31106) (w 0xb8451188370a56 0x1d2c50b886710d6 0x2574345871f0416 0x152c2d6895912aa)) (q (w 0x256c316862f0c02 0x256c4c290a909c6 0x117641287ac8417 0x388a105c20b12bd) (w 0xf647624af389c2 0x388e58980350532 0xd275ac19303ad 0x16542cc8b131e46))) (q (q (w 0xcac00981350b72 0x30463958c109d8b 0x34ca60ec72b183a 0xa140a34f2383e6) (w 0x3c7e6438f1ea017 0x3612838c9d30e85 0x15044944ab7956e 0x19c5798f428a83)) (q (w 0x388c18c88d49e87 0x15fc2ca85990ea6 0x274c06281311e62 0x3d0c33989b10cea) (w 0x211c50a8af511da 0x4c76289031d6e 0x25546e188bb0d16 0x41c47a14e2392b2)))))))) (q (q (q (q (q (q (q (w 0x25643458af511da 0x2bcc73d4f3192aa 0x94c5804af380ce 0x301c36d813320b6) (w 0x2bcc32f89b120e2 0x20dc50a8f311206 0xc04388884f108e 0x370c45d8e231106)) (q (w 0x25544ac868b0c02 0x235414982d695e7 0x361454183ab17fa 0x148c0a34b019206) (w 0x361454184b3020a 0x205450a8ab509ee 0x21244278847142e 0x8dc45d8eb705f6))) (q (q (w 0x6bc3008ec51206 0x2c020a3c7270d16 0x2a0c0be88d5061a 0x211c40a8a1509ee) (w 0x240c1838711109e 0x402c69a423794ca 0x361425981050a46 0x205450a8ab509ee)) (q (w 0x285c424884f108e 0x8dc45d83010e22 0x255c39381471106 0x6bc3008af31eb2) (w 0x31cc4aa89590d16 0x18bc316820b12b6 0x3d4091414789c6 0x51e0a3895e8417)))) (q (q (q (w 0x3aca11bc0630015 0x14242c444b39aea 0xf5c2d0875e89c7 0x19742e9800a89ef) (w 0x3345858d328a47 0x121c09d45898e0a 0x2a0e005813b8ba6 0x359a579cf711a7d)) (q (w 0x19f40054b019fce 0xcac2094b0b87be 0x240c59688d49a6b 0x37b44764d679142) (w 0x39ee32f8e239206 0x1d643ae86b31e15 0x3cc61f1875a9d8b 0x23b2762c9ed1d89))) (q (q (w 0x2a8445d472f8e5e 0xf745034f439206 0x3f9e1d5875e940f 0x31cc2cb8dc11871) (w 0x1172805c95b028e 0x2bcc50e445d890a 0x34fc0888f7095e7 0x1c9463b4d3f943a)) (q (w 0x42a60838f7098ef 0x178a856c1070069 0x10fc857cb2d13d2 0x1acc1ea875ea163) (w 0x42d62968932a167 0x3b2285bc0211581 0x9c42054e7f9cfe 0x42e608887609d93))))) (q (q (q (q (w 0xafa7cec31f1f39 0x2ba85dc31f02da 0x233a85ec10b022a 0x131c2b050bf8a56) (w 0xf9480f50c18a06 0x1804860803507ae 0x402c3ae8759049e 0x3c2a860c981028e)) (q (w 0x2572861c75d049e 0x41c57950c1a182 0x409650e90250b72 0x39fa862c759028d) (w 0x1304265867b00ce 0x2c8a73fd0250d76 0x430c80f875d049e 0x18bc8628e7f0c02))) (q (q (w 0x51c805862d2182 0x170c5e94b2392ba 0xc401786c697a7 0x11fc4d880c89cff) (w 0x333c6f585610182 0x22ea064c5030ac6 0x31543e150c186ca 0x2c8c064898098ab)) (q (w 0x431617d89028193 0x2f5c4c050c79176 0x3242b0864700ce 0x191c39f40c98576) (w 0x1af485682bb8aca 0x3242dc87590d76 0x15a2064cb23028e 0xc40038481019e)))) (q (q (q (w 0x3e7e0188f9ea193 0x15842638e4b0eb9 0x43362638564a197 0x392a865d0cb0eb1) (w 0x1d0c3ae8d9d219a 0x1d6473f90cb0a16 0x236c59688a6a197 0x32486550cd9212)) (q (w 0x32680581471646 0xd9c6f683ad1e21 0x256a591c28d0e4a 0x31ac2f140c98192) (w 0x13de73f84f698d7 0x226a788c6bb1cf9 0x23f448888cf2162 0x1f7c5398264a017))) (q (q (w 0x9963c48703102a 0x994278900b1e69 0x9945ea88ec84cb 0x1a144aa8f5917ba) (w 0x18943008e7d1d8a 0x1d643ae89ed0c4e 0x1b8c0338d3f0192 0x257a132c75d0eb2)) (q (w 0x1a544914bdd9e7e 0x14a44944ec59236 0x402e3128f35922e 0x28742dc90a90a2d) (w 0x189479a90a98a06 0x3cf47b550b18192 0x1894300895f12ae 0x255485882650192)))))) (q (q (q (q (q (w 0x35bc2e98fbc84cb 0x169c1488fc50e16 0x5340054f6b8622 0x402e80580c8a163) (w 0x42a4611cc23128d 0x3522867c0c92016 0x3dac6a4c06f0652 0x23b479e80fb0242)) (q (w 0x402c28190a9219e 0x29d431286270032 0x257c4ae82650192 0x38ca090c26514ea) (w 0x255c4a38f4516de 0x3c443ac426592b2 0x3de41f64b6f8eba 0x282c5238f11822a))) (q (q (w 0x3daa523c2911eea 0x197c46a8a470e0a 0x240c1b38ef50fd6 0x32430088a1149e) (w 0x257c34588ed0e4a 0x245a523c12112b2 0x433e31590a98a52 0x1c5a523c0c9148e)) (q (w 0x1fac45090d1864e 0x1aec1b38f0b11aa 0x2dbc3ac89030d7a 0x24a44768a471a4e) (w 0x302c064812112b2 0x18c453f8ee0948f 0x392c4fe84c121a2 0x32469387591cfe)))) (q (q (q (w 0x18045298c409dc3 0x23b4494895f219e 0x291c33d80671dc2 0x257460581210192) (w 0x86c10e82bc948f 0x3b867de883e9883 0x322867c67b2005 0xab438b50d194a6)) (q (w 0x1a42d3800b129e 0xab606485030a32 0x8941118add1fd1 0x19c219842f0d06) (w 0x4843188503055a 0xc8c38b80c8855b 0x434430082ad1efe 0x23b2156ca470192))) (q (q (w 0x2b740054f7fa13a 0x10bc34182250446 0x169c5eb80670866 0x3e7c7254add8a06) (w 0x293c84ec75d0eb2 0x48431882ad15ba 0xab68688a470192 0x114627190c908a1)) (q (w 0x3df42288fef1fd1 0x4074064862b0a06 0x433c064862b0a06 0xab61568a470242) (w 0x223a228c68b12bd 0x2232271c9350a5a 0xc481b4a47a16a 0x1146228895895bb))))) (q (q (q (q (w 0x3df64ba868b12f9 0x3fa609082ad1191 0x3fa4064862b1e69 0x2b8c4e189569fd3) (w 0x1c9421f828709e2 0x24a447689171176 0x25741f283e312b2 0x2edc72790c29fdf)) (q (w 0x228448187251dea 0x1a14300895911da 0x1d647f7862b12ba 0x18045478c0b1a4e) (w 0x3fa406482ad0242 0xf9c08585b89deb 0x349c3ac86bd1fdf 0x2b8c4ab8b6f185a))) (q (q (w 0x245c392843f09e2 0x18044ac892911da 0x3bd41568b1d1fd2 0x3dfa571c95d0242) (w 0x13c43b8895716de 0x256449488a111aa 0x18ac58e88ed0e4a 0x484571895d0192)) (q (w 0x2b8e1568ef51fd2 0x25626f2cde511ed 0x33446464ef59efe 0x2b8c2818bd7199e) (w 0x389c32f8c1a999f 0x1d727f4c8ed0a06 0x117c05850378222 0x47444188430a32)))) (q (q (q (w 0xa9c1ff880d00aa 0xbdc12e87d10eee 0x3fa4481885d10c2 0x228428182c1151e) (w 0x23b41b682870c56 0x5403384629fd3 0x1d743ac867b1c96 0x3dfc5b78a97181e)) (q (w 0x256445d89471fd2 0x18ac57190251ee6 0x48415680c9199e 0xbf443a42ad92ba) (w 0xab44aa42fd85ca 0x6141758ad6855b 0x3cf446a872b051a 0x23b448188a112be))) (q (q (w 0x1d0c8538cfe88c7 0x18c48688a6508c6 0x2b02231c2ad14de 0x41dc85b48759eee) (w 0x1cfc67f849d0942 0x118c4aa4a978e86 0x118c31589ca88c7 0x118e15680c9152e)) (q (w 0x40ac39f4ad79ee6 0xab43188ad70e86 0x2b5c312895895af 0x189c4ac4ad78192) (w 0x257a56bc0c915ae 0x1b3c4644ae38372 0x32474d8ad708c6 0x128483b8ac095af))))))) (q (q (q (q (q (q (w 0x1d0c548839713e6 0xe7c07685b89523 0x1d0c39f82251522 0x118e156846315ae) (w 0x10a42b284bb0b75 0x21d2214c0e901da 0x131c3ae873f167e 0x29bc6e188759c96)) (q (w 0x118c156875d0eb2 0x1d6460488749583 0x402c23182ad0eba 0x3261f880c890eb) (w 0x44415dc2bb0eb1 0x1d743ac824f07ce 0x402c43a80c9213a 0x1c5a064c2ad08c6))) (q (q (w 0x3a415d43f1865a 0x40ac548839f2196 0x3243a1873f044a 0x32615684631582) (w 0x39c03389b11e29 0x140c28b8a1d0a26 0x2282064c2ad0192 0xcc438c40e78c1a)) (q (w 0x36b48588b30855b 0xaee148850b0a12 0x219a231c2210049 0x13c465988759822) (w 0x2b5e666820c9583 0x832598c2f900ba 0x3bd44aa4c118f26 0x309c07f8342999b)))) (q (q (q (w 0x14b6296888281ff 0xbb614682ed1551 0x2aa61b382871661 0x1040a581890599) (w 0xa345a387930682 0x1f5c17640418fb6 0x2cc67cf87608faf 0x333e8328d9b0cb5)) (q (w 0x1592554c3b11551 0x31a266fc5bb19be 0x37b43a682530cbe 0x1fc442e886907f2) (w 0x2772634c3b106ce 0x2aaa4eec05d05ce 0x181c44f4aab89fa 0x392e06487129b5b))) (q (q (w 0xe7a74dc53310e5 0x8945488b350852 0x10a654b87430e7e 0xbb254bc49d0cfd) (w 0x41e4470828d19ee 0x3bd647c888f121e 0x23f443e82ed119d 0x3fa601d90689eff)) (q (w 0x3902805c68d1345 0x10746cf4e418656 0xd361a690729b3f 0x418274ac0331d29) (w 0xcec47250258e0a 0x2f9e2ea8be691cb 0x2af2815c5030acd 0x4647ff4abd8ba2))))) (q (q (q (q (w 0x29ae3928a6a9fff 0x41024dbc287136d 0x16746de504184e2 0x2c2e35e8b0aa0c3) (w 0x1a5a553c285154d 0xa7c56846978b86 0x2fce08c8bf295a3 0x12da328c0230ca1)) (q (w 0xa8c00744b78792 0x2eee00f8bba801f 0x3b5a789c02f1e25 0x17440ab4ed783f6) (w 0x2dd63908b7482af 0x42821b4c74906d1 0x2f143265065862e 0x35de3a48d768c9b))) (q (q (w 0x144a1b8c72506e1 0x1c7c6344e639cc6 0x39963948e6498d3 0x19747bc849d1d2d) (w 0x295c2ff8035048e 0x17342cd875b0232 0x3a5e35a87590b2e 0x2eea79dc6071e75)) (q (w 0x46478943938726 0x3c4e2d686c49777 0x101a4eec28513b9 0x33641b844078e92) (w 0x398e2818e6286e3 0x102683c5c71a0d 0x1a2c60e40418776 0xaa417b8166983b)))) (q (q (q (w 0x1d943d88059054e 0x2e523d8c77f0f06 0x2a4439f4b9589ce 0x41a6725895a9523) (w 0x2b064868ac112f9 0x41ce1b287eb1141 0x21d64af88752045 0x41de01a83d51e1d)) (q (w 0x3672663c32f198d 0x393256dc56715b6 0x1f8c07f4d9d87aa 0x32cc24b88671446) (w 0x1cac73383b11cd2 0x23f449a893306ca 0x2a7c44140ff850e 0x32cc49149339206))) (q (q (w 0x139c543509d91f6 0x427443a8a878c4a 0x14a458080350cbe 0x1e44402885710ce) (w 0xa1c1518ac10e4a 0x2a7c447487589e2 0x21d407f4ac1921e 0x366243ac5ad0a96)) (q (w 0xd403b826f079e 0x2c4c05880af010e 0xcbc66386270032 0x31ea03bc71d026a) (w 0x331e2738d93002a 0x189448b509d90b2 0x1dc294909d2143 0x427615188751252)))))) (q (q (q (q (q (w 0x6e483c8a331989 0x1c941b682870546 0x28ae38e8a2b1467 0x28ce519862b10b1) (w 0x2472662cbab15c5 0x13c42948fd1183a 0x42745158a33198a 0x165c2bf88751252)) (q (w 0x331a515c5990b2a 0x40a203bc0770c4a 0x1dc7be8755141e 0x201443385291242) (w 0x28ac4be84f10e56 0x15fc15188751252 0x302c2cb85950b32 0x1d4243ac28720d2))) (q (q (w 0x14a447d89231d8a 0x31b4278880510ce 0xa1c3368f991252 0x1cfc112839f01da) (w 0x3dfa3a8c7430546 0x29ca490ce771ba2 0x226c49089110c0a 0x1f6c4098777196a)) (q (w 0x1a2c3aa886910de 0x24d4497872b0762 0x1a2c3aa492191fa 0x2b044728ec31457) (w 0x28ce1438e771ba2 0x22b460b8b2d11c1 0x2b06143890f1582 0x433260ec2871265)))) (q (q (q (w 0x307460b88e51456 0x1f7c4338a331582 0x1e4438188050f9a 0x314c2788921050e) (w 0x3bc3a88eff1242 0xa8c59a839f01da 0x1cfc3a1822506c6 0x102620487168e07)) (q (w 0x1c0c1cb84a10b7e 0x15fc43a873f0e86 0x41a460585970b2a 0x3482381c95511da) (w 0x210c3ed822f845e 0x25744818aa918d2 0x1c6c4af82e10dfe 0x15e43d847518c4a))) (q (q (w 0x216c1b68df9184e 0xa8c4ae8bfd1206 0x171c2e286ff0df6 0x219c3e88a230fc6) (w 0x1d444af902310d2 0x15fc2d6859701fe 0x165c07f90a90a96 0x1d462a5857f0b5a)) (q (w 0x31dc3c387c50295 0x219c51187e3184e 0x39a43a785790af6 0x259c11490811cce) (w 0x1d4401a8969120a 0x16b42bf854b01fe 0x1bec2cb85950b32 0x2eac49940ff8dfe))))) (q (q (q (q (w 0x2eb443481b90fa2 0x257c63684511206 0x1ec67018f588ea3 0x1bfc49487511dfd) (w 0x22145d58efe8ea3 0x6e443487d1153e 0x24ac4b489052046 0xe7c07687b10ea2)) (q (w 0x1cfc1b18225166a 0x15fc15180ff0e86 0x3fe37f85970b2a 0x6e43a8c32d16d1) (w 0x257c85482a300ee 0x16542cc80ff1252 0x302c38188ed0b2e 0xf8c7874077a0d2))) (q (q (w 0x232381c03501ff 0x1684381429d853a 0x393401a47038b3e 0x3b844eb85468fbf) (w 0x3bbc14882d91912 0x77411f81ac8a8f 0xa34600423f83c2 0x2cb4456485b8e56)) (q (w 0x29f440286270fb2 0x243c4708ef5051a 0x197c54388cc90eb 0xd446f8e690a52) (w 0x21d4278885b1196 0x1894854452989e2 0x16642bf852914d2 0x24a472585970b2a)))) (q (q (q (w 0x257c42d88d48a53 0x392c2cb895e90eb 0x21c5228858919b 0x282c42a800b1dc2) (w 0x151c09d824b049e 0xd9c7348f8b0cbe 0x240c1488311006a 0x257481188671446)) (q (w 0x15fc2948875119a 0x392c2cb85950b32 0x25f2294c92909e2 0x41d22a3c7250e56) (w 0x23547b5829502da 0xdc02085590016 0x1dac3cf87bf0cb6 0xd043c1877f03c6))) (q (q (w 0x4ec51187e3184e 0x15ec32f886910ce 0x39a41d88cb30af2 0x25744af83671cce) (w 0x17142e38f591206 0x13c429485c10dfe 0x16542cc857f0a96 0x392c2cb85471252)) (q (w 0x21a45ea87928083 0x14a627888e50eaa 0xc4460b82bb15b5 0x27cc6e18e4b0b32) (w 0x258c294874319fe 0x370c7ac8f9912be 0x15fc494804114de 0x255445d8e4b0b2e))))))))) (q (q (q (q (q (q (q (q (w 0x1c6c3fb8c7a8083 0x177416642bb89ce 0xaea166c6fd0a4a 0x10447642bb8c4a) (w 0x165415d90a88083 0x3e1a15dc9291c96 0x61416685e50102 0x11443ed87e91026)) (q (w 0x2f242e388691142 0x1d4438d860110b6 0x235449490a909e2 0x2554114832312be) (w 0x165c2bf82bb006a 0x392c2cc8595141e 0x2c9c7c1875c8453 0xaee59389ed1d66))) (q (q (w 0x3042166c5d31be1 0x1c7c14283b505c6 0x1566342867c8a53 0x15e63a7874b0756) (w 0xb6416f831b034d 0xb6472a82de8af7 0x395c02945dd8532 0x21561508b8b188a)) (q (w 0x2c2c2e984870cb9 0x25c242cc6bd03f2 0x16847e9885b890e 0x21d60658993005e) (w 0x216415080cd1aa9 0xd41f0887490b3 0x24865668ca2919b 0x25c62d083e10eb9)))) (q (q (q (w 0xa14171822f0a51 0x282e0628360845f 0x3e6a515c17d1949 0x25443a944418882) (w 0xa6416b475392fa 0x28ce62281fe92a3 0x21646ba88750069 0x3cec4078ac690eb)) (q (w 0x9745b2480f8c0e 0x203e343880e94fb 0x371a4fac9f50d05 0x1c7c4af4a8788fe) (w 0x5d41108d32953f 0x1d4c46f4ac195de 0x1d4e3a5871f121a 0x1c142c48a870ad1))) (q (q (w 0x181c7af4589819a 0x25544ac895f1142 0x2c2e656800a95b7 0xf7470d4b3593ce) (w 0x1c843438b4a96d3 0x25744ab860704ba 0x2e2e4aa89031142 0x27624b8c9710069)) (q (w 0x32ec39d4bc9890a 0x3006838873e97ab 0x27d221dc4a30875 0x8941d449f5844a) (w 0x307631587129823 0x1b2a629c22302f5 0x195c4a88485049e 0x31a60fd8f751c76))))) (q (q (q (q (w 0x224a644c22102f5 0x236446588db14fa 0x1e6077807894fb 0x2242552c2e31549) (w 0x2ad2651c2e305d6 0xf6472c4ab59fbe 0x218c2694ca58532 0x255c48b88a11586)) (q (w 0x240c54a894712b2 0x11942108e46996b 0xb1c60c907e9977 0x331e6b388ec998b) (w 0x119c232849f09d9 0x54c7b0874e89db 0x326614f8c9882a7 0x237a543ca870cb1))) (q (q (w 0x231448688ab1c6a 0x42541af4d5592ce 0x2b4e5698b429be3 0x9b471ac19703bd) (w 0x395664c800a9c9b 0x1a0a72cc24d0cb9 0x2562733c021003e 0x16d25c5cf8d1716)) (q (w 0x1d0c39f89d10942 0x381c01083a89cef 0x2c4fd81551fba 0xd6c0448cad135a) (w 0x17741b08c4513ce 0x32c017829907b6 0x16dc24c8fdc935b 0xbc018885a9c0f)))) (q (q (q (w 0x279c4c9800a9d87 0x2f52762cec30196 0x16da777c28505c6 0x42c0188f7719d2) (w 0x3b5e76b835e99d3 0x158c5f989fb0e12 0x3b0c06589e71eee 0x32c7038bc49deb)) (q (w 0x1e4c14288ba9c0f 0xc746c74eff90d2 0x3d86384903f20d6 0xa641668c991fa5) (w 0x3dfe7cb874c9eeb 0x1c7c53c4f838e3e 0x3e5e29b88729f0f 0x24a2793cf270c75))) (q (q (w 0x18c43894f998a5a 0x4d45894f9b9a2e 0xcb47664fd1865e 0x22ec11488ec9d9b) (w 0x2c2a020c0770082 0x1de4f381f503d6 0x28320f5c6270e25 0x3144dd4229850a)) (q (w 0x38f41b0835903b6 0x2c2e01780330492 0x2f4603b8bd10ac5 0x38327eec22302f1) (w 0x13c42944e0d8e3e 0x214a7efc9031176 0x363c1b048538446 0x40fe53b8b6aa053)))))) (q (q (q (q (q (w 0x3f7a834c71f0e9e 0x39c4aa4fdf8b82 0x334577909081cf 0xa4c5768359018a) (w 0xd2424e8564a0d7 0xd3c4ec50719b8e 0x78c12849d983ea 0x39e073891684a3)) (q (w 0x5ce0b98a0b1375 0x27624ddc2a114cd 0x166476249d98916 0x1e603c8df09417) (w 0x16da4d6c5991359 0x1ba473b4a6789b6 0x17747fc85b6a0eb 0x165426d89e7011a))) (q (q (w 0x305c83a89ad006a 0x41fe1b18b8a935b 0xe3c4e884e115ed 0x3d8472a50818e86) (w 0x7e41668361019a 0x395601780330532 0xb7c122907f06b1 0x3d8672a8dd10532)) (q (w 0x39547b089210119 0x26b40178c172102 0x2a490cc0b1e6a 0x39562ca89ad9bd6) (w 0x7ec2ea817302bd 0x279c72a829f16b2 0x282e50580350b2a 0x39567ac8eff1d05)))) (q (q (q (w 0x316438f84f11416 0x2eac0d5895d12be 0x302c83a892911aa 0x2b6a741c9211e6a) (w 0x1c4c31581ab1416 0x3cd46058e832102 0x2eac56d41ab9242 0x282e4908f351802)) (q (w 0x5cc2ea8beb0cf9 0x279c6f589f10016 0x5cc5ac89ac82e7 0x8bc45d417393ce) (w 0x26b63ed890312aa 0x23544ae8e9f10d2 0x15fc0b98e549d07 0x316438f84f11d06))) (q (q (w 0x23545d5895d12be 0x248479a8a0b1252 0x277445d41738356 0x2354494888318b2) (w 0x5ce0b98f988357 0x197c4ae8f8312bd 0x275c5018c690d0a 0x24867ba84850e0a)) (q (w 0x3e344b18f8312b9 0x7ec629815e9417 0x142c4eb82cf0352 0x3dd424289210e0a) (w 0xd414c83ab059a 0x257a0d4c3db07b2 0x16540d489219416 0x374460b9081006a))))) (q (q (q (q (w 0x302c79a83db07b2 0x37c20d4c1730756 0xdd44ee4a0b9d22 0x243c47088c7111e) (w 0x42c70349dd926a 0x1bec5064c538b32 0x181c0c288150bc2 0x3df465182850fba)) (q (w 0x237c4628d551156 0x259c4be8975121a 0x27747b181aa9157 0x3cd46059081148e) (w 0x6ae0d481730756 0x3bd2462c9ad10b9 0x15fc1f780310d96 0x197c7ef8f7891bf))) (q (q (w 0x317c46289aa92eb 0x237c4ba8f8318ce 0x257c38f84f11d06 0x300446a89291156) (w 0x6a40d58bab0756 0x275a0d4cf3502e6 0x5ec2b387051f12 0xe344e88349093a)) (q (w 0x24843a1873f20ea 0xeac0d58bab0352 0x5ce79a8c0b02e6 0x8220d4cc5920d1) (w 0x3de47fa83ef0b32 0x5cc5228f348357 0x231652981729157 0x18f246fc607158d)))) (q (q (q (w 0x406454149218b86 0x1d324bac47f1aca 0x32b450a800b0ab2 0x6a439c857f10ae) (w 0x257c46a871f18b2 0x11fc6b289750cbe 0x371c1c38adb12ba 0x5cc83583630716)) (q (w 0x2f120d4c8c51156 0x40341f7850b13f6 0x6ae7bc8ff50356 0x355c1238a871be1) (w 0x16242ca8599006a 0x17542e9800b019a 0x148a0d5c2930356 0x355c1f78a03048e))) (q (q (w 0xe1e23f8bc51aca 0x1a0c00f8f2310a5 0x30040d583871b8e 0x23140d48adb1816) (w 0x3cd452581731156 0x1c5c1978f9882e7 0x302c386804102e6 0x5ce01182088083)) (q (w 0x1b0a0d4c31b1949 0x220a0d5c8671446 0x130466f405d80ba 0x1d641f089ef098e) (w 0x349c6858f9b0b2e 0x302c02085971c96 0x1042cb8e4b0576 0x136c2da42099816))))))) (q (q (q (q (q (q (w 0x349c10489ef070f 0x10460585971c96 0x17dc26585fa8083 0x131c26185f48413) (w 0x17ec71e85f48a47 0x162633a87468ab3 0x214e4ab8b0f12bd 0xb5c364831d1ae1)) (q (w 0x22ae0d08abd1682 0x17fc8288155200d 0x67c0aa9012918b 0x324c828419f8bee) (w 0x25f6649867c92eb 0x157c1ac84a508c5 0x2f4403b9025018a 0x10dc38588c50d92))) (q (q (w 0x1de02089cd0016 0x17ec2fa824d0d91 0x257c132895c849b 0xb5c26383a284cb) (w 0xe8e0d08abd1682 0x26a2231cf6d1175 0x31bc2ac49a98896 0x26b62b085630196)) (q (w 0x2c1a4fdc50b1ea9 0x2a0e393863b1f9e 0x17da543c24f0d91 0x2b6e2ac8a5713fa) (w 0xd7a583c4630589 0x130c55e4b0f83de 0x1adc5014bc5898e 0xa7c7a6804097a3)))) (q (q (q (w 0x2f462428bd098bf 0x1d32633c32f1075 0x36bc45c4c699aa6 0x2e6a637c90111a6) (w 0x3b0c7e14b9b8042 0xd435c884c9927 0x324c4f3800b090e 0x1046058e7702e6)) (q (w 0x324e62f817393ae 0x3b5a4becec512f9 0xa7c4be8adb0196 0x118c1524ca383f6) (w 0x1d3443487d11176 0x291c0b089dd0e3e 0x27760ca8ba902be 0x2354450871f18d1))) (q (q (w 0x291e45d890312be 0x1c6417089dd12ba 0x42c08a83ab19d2 0x371a4eec04115b6) (w 0x1a144ee90712032 0x32c1af83631946 0x324c56d83db0796 0x5cc4be81fb053e)) (q (w 0x27760208c0b1cee 0x277430f8ce912f9 0x25d40208c0b02e6 0x244ee861f089a) (w 0x5ce0208173000a 0x291c7558f911695 0x275c4f389ac92eb 0x27c4385497d8082))))) (q (q (q (q (w 0x89c2118b56935b 0xd5c01a8cad0ac2 0x26b438585630196 0x188479b81770cf6) (w 0x5cc4f3800b12fa 0x25f66058e770082 0x25f24d6c0cb0ac5 0x214c3a6497d93ae)) (q (w 0x2a1c0e78b0a93bb 0x3a4c364824317d6 0x291a0e7c29f032a 0x32441d5895d10a6) (w 0x28fc01786c9033e 0xa7c00281cf1912 0x73e004824d089a 0x28fc3268b1908d1))) (q (q (w 0xe2415987f709c2 0x1473b81cf1b8e 0x5cc126844d0e32 0x104605897d0012) (w 0xace5438358839f 0xa7c0a6814f0bee 0xd7c0aa85f68c9b 0x28fc01780cb0d92)) (q (w 0x5cc02081cf0c9a 0x27720e7c97d053e 0x285436c89771d56 0x1ce442f8857106e) (w 0x1dc45584d112ba 0x5342ff8685150e 0x180414f80051eca 0x39dc0b9867b1f1a)))) (q (q (q (w 0x73c30f844d1816 0xd8c4be80090082 0x1b2462988c480ef 0x1403b8a3f005e) (w 0x11340b98c0b053e 0x2402081cf0c3e 0xacc2ff407792fa 0xace14f814d029e)) (q (w 0x32c3648be306bd 0x1dc1598a3f005e 0x1040e7861f089a 0x25f414f800902e6) (w 0xf2c36488c480ef 0xa7c0048005005e 0x12dc64482b2839f 0x11340e78035147e))) (q (q (w 0x1dc51687130c3e 0x1040b9897d0012 0x3e8a03bc04114aa 0x24ca0b9cbd1090a) (w 0x6920e7c92908c6 0x148c2b042b3961a 0x12de020807713ae 0x215c50a874d12bd)) (q (w 0x19c4d48afc8c9b 0x5cc73b84b70cf6 0x10403b89d71816 0x523fbcc5f096f) (w 0x1c6472385b7014e 0x25d2053c44909b6 0x3e347b2895d10a6 0x371a455ca9506c6)))))) (q (q (q (q (q (w 0x29c21b88ab09b2 0x6841f78b670cf6 0x39dc1048523032a 0x1dc0b980330062) (w 0x12dc00480411816 0x10de4558b66814f 0x3142af84d90049 0xa7c1ac835b03de)) (q (w 0x130c26385fe8abf 0x32240af834f0aca 0xa7c1f784370abe 0x247c2861f0c42) (w 0x39dc0b980a70cf6 0xc401984b70fee 0xd3e0208c0b00ee 0x25441d184bd20c9))) (q (q (w 0xe8e0d0829f000a 0x22b20d5c1ab0e99 0x25dc48788c71ada 0x25747c68f650356) (w 0x3141d183ab10a6 0x39dc1a78bc50aca 0x29c310860102e6 0x1046058077096e)) (q (w 0xd3e23b84d88357 0xadc15c816f12fd 0xfbc5e283110aca 0x6ac1a78dc720d6) (w 0x29c3108f850cf6 0x5cc01980311cee 0x240208c0b00ee 0x157a053c4b7053e)))) (q (q (q (w 0x223a0d5c34f1db6 0xe8e46388e11726 0x10de46a8b931105 0x21a426cc7db1176) (w 0x25644af8c5b0e9a 0x5bc745455f9eca 0xd3c2af8ba3029e 0x6ac1d583c71fa2)) (q (w 0x187c7c2867b0032 0x1fdc0538a2d0e26 0xc473b84b70012 0x104605807702e6) (w 0x29c26f85b4814f 0x3f4a03bcc0b00ee 0x10403b85d10b9e 0x156c0d08df280ef))) (q (q (w 0xcc018870913ae 0x1c2c5868d3a814f 0x13342fa8621014e 0x1040198e790992) (w 0x9242fb40a780ee 0x2854708414f848a 0x28cc1b0417390ae 0x21521a7c9cd0357)) (q (w 0x1ce225bc1170232 0x1b0a2afc95d02e6 0x5ce4ae8f6502e6 0x282a2b2cde300ed) (w 0x19742ae848713ea 0x1b0e69186b903f2 0x29c03b856504ce 0x16a403b42678082))))) (q (q (q (q (w 0x2eec0b94565814e 0x3cdc03b857f0aca 0x121c646417384ce 0x32c25b800b04cf) (w 0x1dc0b986c3006a 0x3b9c0208f37014e 0x12de4eb81738082 0x187c2b2c44d17d1)) (q (w 0x7d41b08adb049e 0x1b2468747f7806a 0x4641b0899302aa 0x156c25b87f7005e) (w 0x1040b987090a12 0x159a0b9c0a700ee 0x1d0c4e8834d08f6 0x12de4fd870b0016))) (q (q (w 0x1dc25b85991815 0x5ce4fd89d502e6 0x1b240cf8d0d1189 0x1fdc01781191326) (w 0x2414f8f4d0ab6 0x10405389fb02e6 0x13342fa40a780ee 0x295405341738992)) (q (w 0x11ec2c240a78082 0xf244e7842b0aba 0x255c5b2895e833f 0xd34208895904a6) (w 0x9425285b30e16 0x67c2118567018a 0x19c7c686010afe 0xd41e487130cf6)))) (q (q (q (w 0x29c02080770b2a 0x11344e789ba833f 0xf2472e819f0016 0x29c03b8595006a) (w 0x3cdc0bb867b0c3e 0x99402087130c42 0x9920cfc0411dce 0x156c00587f70b2a)) (q (w 0x67c38485090a16 0x29c5b880770082 0x5cc3618034833f 0x18841598e78869b) (w 0x1b0c01a8c090d86 0x29c0cf8c09069a 0xd2159c04100ee 0x10436182b317a2))) (q (q (w 0x29c0cf8c0900ee 0x16543fb89d68567 0x156c28487090082 0x2c5e885a8869b) (w 0xacc284850b069a 0x67e03b8041033e 0x1040538c671e8d 0x29e03b819f0b32)) (q (w 0xace38f8ae90e95 0x67c2cc80a71859 0x2a6c01a40a780ee 0xd36017834e833f) (w 0x29e0208a55014d 0xd3e4af88531969 0xf264e889f31ac9 0xf247b28f8d0abd)))))))) (q (q (q (q (q (q (w 0x29c2e6857f06c6 0xd46f880770082 0x29c3838bcf019a 0x11ee03b85950082) (w 0xf645cd89d91375 0x37c401a8ea30792 0x11ec5e780cd006a 0x173c38380770b2a)) (q (w 0x1c4c2f486210b9a 0xd3a1e4c041014e 0x18842e680770afe 0xf24020861f014e) (w 0x2e8c03c434f8e26 0x334560803500a6 0x647e8808f179e 0x283c51687130c3e))) (q (q (w 0x1c1c38280770b2a 0xd3c02080a70ba2 0xe145c28d3280a7 0x2b5400582650e7e) (w 0x17342e885cf00ee 0x104029834f014e 0xd32029c04114aa 0x173402980cb0232)) (q (w 0x1dc05385cf0ba2 0x29644f740538082 0x349c020859700ef 0x3e441fc407980a6) (w 0x3361ef8e8c814f 0x20ea132c3df1db9 0x1e4605434f8652 0x73e0e788ba80f3)))) (q (q (q (w 0xd422686c117d1 0x1ae432e43c98012 0x1296776883e88f7 0x12de29184230ab1) (w 0x66c18d8e431691 0x157635c8dbe8ab7 0x178a2afc5a11b79 0x614178807d102e)) (q (w 0x27b483b4585887e 0x10bc28945b38abe 0x2c361cfad0bc7 0x2d723fbc503181e) (w 0x9ac3ae841301da 0x215619683d51d9a 0x367401a859f1461 0x146433d80669157))) (q (q (w 0x231638988ad8a06 0xa8459e80490b66 0x1fdc385804f1156 0x393a027c5030abe) (w 0x1fde6ce80350b3e 0x90c4628d9900e5 0x16cc60783d50eb6 0xa7c59e8295000a)) (q (w 0x13c3fb85030e16 0x167c79c404f8abe 0x140c027803500e7 0x34e438b404f8abe) (w 0x13a3fbc5971a4e 0x2dc41cc48ab937a 0x13b473588ac8733 0x5412184271f5a))))) (q (q (q (q (w 0xd41ea88550eb6 0x1fdc2d9855f181e 0x1cc455804f0732 0x367456643998a06) (w 0xe64027855f006a 0x167c6858e4a809f 0x157c01a404f809e 0x29621ccc04f1b76)) (q (w 0x13c1cc84278b3e 0xe668678712809f 0xe64276cce517ad 0xe645938e628733) (w 0x1d6c2d083e68733 0x3acc090455f8eb2 0xaec389906f0732 0x1b1c75987588243))) (q (q (w 0x140c03983990242 0x33446ef865c80e7 0x13a41ccc5130243 0x140c2af82470482) (w 0x1a943ad89ed009e 0x1cc53a85971496 0xaec0398a750e06 0x334409086588577)) (q (w 0x145c4328fb689d3 0x1c4c06487570a26 0x1cc2d38b3d0576 0x168472f455f8a06) (w 0x157c3ae875b1aea 0x33346f2455f80e6 0x157c15d8b3d1b4e 0x1aec4f742bb809e)))) (q (q (q (w 0x157c7ff87588abf 0x1cc15d88750abf 0x169e1f289de8577 0xf942d389c30eb1) (w 0x12cc3ae45a79ca2 0x1cc15d8e510b4e 0x20f41cc86588577 0x16841f382470a06)) (q (w 0x30740398757009e 0x167c2d087df0576 0x1ca1ccce4b00e6 0xf9e03988750abe) (w 0xc6c38a89e10191 0xaec1f383991ca2 0x90c01a407380e6 0x15a42e98f808487))) (q (q (w 0x167c35d848508ba 0xe6661089468577 0xaea1f3cf631715 0xdd477742bb8a06) (w 0x12ce6c782de88bb 0x3d322afc5e905b5 0x3c5462345a78536 0x2c342e78fa48b67)) (q (w 0x334428180730b4e 0xcd65eb8cd1066a 0x25c2381c841179d 0x1d62066c0cd084e) (w 0x173c38544278d56 0x1f7e35f8b308e2b 0x27a41ec6210e25 0x1a45e7409f9ffe)))))) (q (q (q (q (q (w 0x21560cc85fc9083 0x19ea43acbcd0ab1 0x21d2455c06719ca 0x167c2d08fb31aca) (w 0x140c0398ee719a2 0x140c80e8bd71156 0x427c0398a5517ae 0x278442d487597ae)) (q (w 0x216415082bb0016 0x1cc28189db1932 0x414c0248c8a8543 0x167c2d083c90a36) (w 0xa84039850313b6 0x92c6a0404990ea 0x113469485f502ae 0x173478d87df1bd6))) (q (q (w 0x48432b41578d6a 0x12401a8fb3139e 0xa840ab859f0b42 0xcd443a85cd0d6a) (w 0x126039804f0a06 0x1ca027c53310e1 0xd62024c0491826 0x4a457f40739db6)) (q (w 0x27e04f80cc82af 0x263a066c0492021 0x388c4ae42a18092 0x89a19acf8d1446) (w 0x6fe138840b037e 0x1d721e4c60f122d 0x140c2b08cd11a7e 0x18fa04fc0cd013e)))) (q (q (q (w 0x389c45d459f8df6 0x288c7998f8a8b43 0x2cfc675463f9092 0x7d44f783588fbf) (w 0x22920fac29f006a 0x216e4b0891b20ce 0x9cc0f082230de5 0x22ae03782be90eb)) (q (w 0x245a456c68712a9 0x5c40f048c58c12 0x3fdc4ae495184e6 0x7d459a4971819a) (w 0x7d61d4802508ee 0xa143318dff2095 0x26ac550837516ea 0x1f3c40a8f0d1ede))) (q (q (w 0x1c44424884f1446 0x262c07589eb0c12 0x27428a40eb8e42 0xb5c7d882df0672) (w 0xf742638e5b1c7a 0x3aa04ec2991a9e 0x14342a581f50402 0x3fdc06285ad013e)) (q (w 0x1584065809d12e2 0x12406682a1143a 0x28945ba409d8a06 0x247447d88b51d6e) (w 0x25c404f89eb013a 0x27429a891a813b 0x2d4c1ef8918813b 0x405427284df0916))))) (q (q (q (q (w 0x287406585030ac2 0x2747b49030818b 0x27606682a1018a 0x3dc4062ce7f2171) (w 0x158450e809f205e 0x27604e8503019a 0x1d64359903716a5 0x405427284df0916)) (q (w 0xa842b08a1d013a 0x344204ec503019a 0x1c8434386611e4e 0x42b42dc40eb8b86) (w 0x405426f87590d66 0x25944bc80eb12e6 0x12404e891f12da 0x11ac50e8ff7013e))) (q (q (w 0x140c06682a10ac2 0x2bcc72d8758813b 0x158404f84f71a16 0x27e066809d0a06) (w 0x1d643588dbd0069 0x274066809f2166 0x27e18782d8813b 0x3ae66c8d6b04b5)) (q (w 0x1aec2428a030575 0x7d604e8859119a 0x85a12dd01d15e5 0x7d412d42179b36) (w 0x287461880cd0a06 0x26bc2b0847f09d6 0x3341508503013a 0x276066809d14ea)))) (q (q (q (w 0x10da066c62303b1 0x10aa0fac8d515f6 0x574385425b888e 0x1260248c7282bb) (w 0x3e2a150c59f0c81 0xaee390863b1036 0xae219cc32b16c5 0xe1c58c43a9852e)) (q (w 0x1242cb856117ae 0x41221c3c09d0a06 0x7c4268683090e 0x216406744378042) (w 0x203448140cf805e 0x251c44188a11f22 0x4c63d447792b2 0x2c2ea84368917))) (q (q (w 0x33e01786bd019e 0x165c50e81070b71 0x37ac06780350092 0x28747fb8503135e) (w 0x40e41c380490b2e 0x33e0248597143a 0xe1e18c80131c99 0xf8c0ce829b05bd)) (q (w 0x66400981da833b 0x13de0ff8a6c886f 0x1c4228ac0130151 0x7dc32e459f9d8e) (w 0x1242cb8dc08c13 0x1cfa024c09d019e 0x4ec7430fbe 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,222655534088210),(7,1080933733517140009),(14,224855228514332),(22,222656339492894),(32,136904634491092),(36,17114554581),(39,92369178075176),(41,1144051209248342203),(45,93091900048575593386844185),(46,83568588398613),(47,1315105519970877477),(50,959373384130699413),(51,129758010237125),(57,7527140881267735019690),(59,1148544913472217275),(60,136903896236219),(74,115757045584086491657052185),(76,16711688246),(78,9335133493863348912308),(79,7010587006259187359894),(83,792339659780599829398416752696),(98,77077876491556762013655195),(99,873801142920011931),(100,1049465171914481850),(102,69822882502621565881204900),(110,11806208975238511067165),(115,126457260343401),(117,37783101119885884667658285),(124,1720444884831445023),(125,1144037462735388731),(127,140203907276975),(129,945879886451073128450752921631),(144,8781717661403473027242),(156,67706967192911531851628696),(157,129758144454851),(159,459390804176461861),(161,1342130966160039973),(163,1144050660432199899),(165,1342132618984276011),(167,1044962122311000235),(169,945856920660845050928582049886),(171,58337681405927365620785305),(173,103915862737067),(174,115460667695267),(185,1044962122311393487),(192,13208364209916566904867),(193,732891939128568139848995905544),(199,36573843236356631646584852),(206,1148518522038804630),(207,8892375605648972603550),(212,1121499123834806441),(213,70729171052474814881349786),(216,435612607472192712366031549903601534386215),(220,1080956278068961333),(223,4787126568747871563520468321624224),(231,93095110394604895396364348),(232,76473265913203121821540508),(245,16712081577),(246,7121258461852318597268),(250,11437846119095173578805),(251,1058459173606678686),(260,1044962122311262374),(261,10625756950164750401559),(262,126941897095516477280682037),(267,56221729135171342276321428),(276,314473646274547786197221416998),(278,14093884496544566485039),(279,767561212363858469187100270645),(283,873797844385079445),(284,11437481256048577101871),(287,574473698252265855907775398024),(289,131405465395358),(294,628946084140271246017618886854),(296,8781505959783715618859),(299,72846562344924368483131548),(301,69823804956933137469309123),(306,140203236221103),(307,1058466323049767071),(318,1080969476504428716),(320,126457259802721),(334,824257148703932567),(336,13355938164705535279146),(342,136904768299161),(345,4686036005155095937084),(349,4868357698597777092816961115078716),(357,93696215424967663082061846),(358,129207314702514),(374,1396151622572630041),(378,100065759666233),(382,819738698890780713),(410,15385719596536963793082),(412,7416460405278793474198),(422,70729318639943150436868250),(423,1121523314298626201),(436,9150157052351189786665),(437,11363613216609780801565),(440,14316384837784073633851),(441,11363487112521276825641),(448,8744625990132565426349),(451,72846340826355751168843929),(457,869294245160394905),(459,139101912703165),(460,1835160),(464,7084387493899240202298),(465,93701122785877303921459262),(468,846777897163325587),(480,945879886451073128450752921647),(481,1751970081485447198),(482,23576414949485369715179550),(484,109959283875945),(499,623994323983120696275203588221),(500,1144019871287689398),(501,139103120875730),(504,16711688361),(513,918837140468826260),(514,9187491980683265974463),(515,115461271246303534890565694),(516,136902151217313),(524,228706539601976),(531,140203907670238),(532,9335106467319795900602),(539,574474001110883039772300050585),(540,1835081),(541,130306356609221),(544,1612349146718330947),(552,139654083764327),(558,37783433282878050377572372),(561,12215287859),(566,5111756551216446610158013136617644),(568,132506252320928),(571,96722921015237595484061756),(573,8671010170415783207082),(581,70126183976784384207691929),(594,524942193923226597285644402834),(597,314470926117869365361472430159),(601,7010587004609114628248),(603,8560329705973593170078),(604,1085491219013312665),(617,911158025127196119508502192169),(620,1896115510761947198),(625,139652205052030),(628,1071985917353828522),(630,16980336853),(634,213860716535842),(635,631420149132809441467375648930),(639,218259165700130),(640,3137883),(650,7416352313939464470676),(657,1044962122311262411),(659,115461271264297046370148446),(660,38388006900180751506399285),(662,1245269),(671,14228717720),(672,14228070425),(674,136354475868312),(675,139654889168955),(684,8560329705973794521246),(685,75264192600716638376313001),(686,8671014676765800259753),(687,70428452410732486004719766),(690,71939609590683977129517219),(697,8080619770170916159637),(700,115461086585174478713471070),(701,616563659809334222686961025174),(704,15034171487),(706,31133455745708161044389913),(707,7707630123940124206880991633326124),(708,139103993036973),(719,1693479915003781176),(720,1711466822836781115),(721,139653010940122),(723,127007687368867),(729,1053962723623739578),(740,1878059874593038386),(749,72846488553457668425375913),(750,616563659809352239834249511062),(753,117112082866371),(755,13208440772759499882534),(764,8892389116999288537254),(772,71939757254711858424995998),(778,1693419985244192809),(799,1697989016618508348),(802,60153611269419950440400420359408812071),(806,1716011104193069118),(807,72241988714110318246510746),(808,855786745685713044),(828,16980517057),(829,138554573168874),(830,1071985916682657955),(843,13208350699117684842537),(855,123159531028601),(865,117112082817176),(866,1008898684031033397),(874,14630772831),(875,14093884496544365502543),(882,8892407134146174632096),(883,1085497267535339696),(884,123710025195694),(891,72846562326909969168187560),(892,8892393607402762928297),(897,8523418196279563821224),(906,127007687467186),(910,136904768495769),(919,15704998011),(936,136902688121001),(937,7748509418305486716985351168966750),(945,2435168398105980977170),(946,213859441066002),(947,216058464321554),(948,216059135492124),(949,218257487577106),(950,220456510832658),(951,220457182003228),(952,302091525688104047968703103017),(953,3449209),(954,3481897),(955,3547457),(956,16980517020),(957,213310087823369),(959,213310356422684),(960,2878034374362090684444),(961,217708402933788),(962,1085479672261976220),(963,222656205258780),(964,1909593318791725106),(965,213860246470686),(966,11363487116369768685587),(967,217708537167902),(968,1860053722890649650),(969,1896082519909613618),(971,2367765),(972,3252501),(975,3186971),(976,3219739),(977,29017651170518961221894172),(982,8670969634171584471212),(983,3219749),(984,139104396034147),(986,3186983),(987,3252519),(989,8892389116999288766630),(990,1711436584052072507),(991,3186987),(992,1720444883556851791),(995,167680758104094),(997,3350833),(999,3416373),(1000,3449141),(1001,9187518980837935972488),(1002,11437233557518980341782),(1003,1445691218473705497),(1005,3449143),(1008,1245305),(1009,3416379),(1011,1080967826297438376),(1012,3449175),(1013,34155954726159423440871465),(1017,15975173135897138233376),(1018,3383643),(1019,1148554809278423233),(1024,14093884496543291547703),(1025,3416411),(1026,1878068121400131634),(1027,3219821),(1029,13020618931),(1031,34156139382774984788598825),(1033,3449191),(1034,3481959),(1035,13245014476742516326422),(1038,3416427),(1040,3481963),(1042,1071985919098699949),(1045,3187055),(1046,139104060276917),(1047,7748194942241286634894014892326942),(1048,70125077064037075755761816),(1051,3481969),(1052,96718677764131257345040425),(1053,136904701452472),(1054,16711999657),(1055,6789217068525479542932),(1056,1040456322788008085),(1057,136901613240344),(1058,1693419987928547369),(1061,37783433413506082359967800),(1062,76171182144862937689981130),(1065,139654084771951),(1066,8781695141206178521257),(1069,886435798775182818832452173879),(1073,3137905),(1074,76171182144862936817508547),(1078,136904701288617),(1082,596759038582046463027678879880),(1098,8523251547150365376687),(1108,337599988720112856326614842418943753019496),(1109,7859159753297432445081),(1110,126451421405291),(1115,1080962877890748475),(1118,4868347812307238553694265598763058),(1122,109959283810407),(1124,1144046259231162536),(1135,111225344864161881983033385),(1138,1144019870682701883),(1140,119859250716795),(1144,113811936993429),(1168,109412288176133265261649962),(1177,93094372344644627551658034),(1190,7261696920056801952941164018335840),(1191,129206912049330),(1192,72846340749793457857699976),(1193,139653681225851),(1201,1080992568865448047),(1215,112161730027669),(1216,16644833492),(1217,15034122361),(1218,1835129),(1219,136355549855849),(1220,14094177263506634522718),(1222,571996610686721521227194974366),(1224,864791195288543289),(1225,1058450378587398298),(1226,927847638929727662),(1227,7859263336088862007444),(1228,8523301092793580413097),(1229,1693419987928932408),(1230,1071986469458452675),(1231,3121461),(1232,8781690634857973596329),(1233,215509513912350),(1234,3800349060048760324114),(1235,767553957074780194301421215794),(1237,14020088513050138124341),(1238,999919527893885087),(1240,139104127639708),(1241,279807698323500495343442468937),(1242,3383607),(1243,11585118260682169860122),(1244,112163139592373),(1247,11363739320698083385380),(1248,28714792440736857998065692),(1249,1148549312391004318),(1250,140203773485214),(1251,8523224525002509721750),(1252,8781708649255677542556),(1253,1835208),(1254,13020651699),(1256,139101912670395),(1257,1139541013624758459),(1259,14698569890),(1261,129208120131762),(1265,93695551328666912121307177),(1266,11437260579666835947545),(1268,2941239),(1269,126457259958374),(1271,140201558532283),(1273,16980222155),(1275,7010605019008228155546),(1276,113262651236539),(1278,131404995747998),(1279,132507192058014),(1280,1121523314097201315),(1281,1071985917487964323),(1282,1148549312122773662),(1283,1148550408681480350),(1284,11363757331797856657444),(1286,314473646274547786197221392422),(1287,16711688375),(1288,136904768495799),(1289,36574175502958530512158776),(1290,3383679),(1291,38387896323314496458965048),(1292,38387896323316145659035704),(1293,136904768397481),(1294,122060489269402),(1295,8892199941622327484576),(1296,869299193969549462),(1297,3416445),(1299,1697925787183448124),(1300,140203907670206),(1301,13208891165708055806055),(1302,136904701386921),(1303,117112082899139),(1306,1121500773102297238),(1307,128452427086181558586368041),(1308,869297544769233046),(1309,8892199942722040438944),(1310,14093884496544566853711),(1312,1720444884831821886),(1313,9371950397727291392174),(1314,136902688022697),(1316,117112082899145),(1317,16712081609),(1318,139104396091548),(1319,16711688373),(1320,160950945671164982053787009060),(1321,16711606453),(1322,16712081639),(1323,113262516822174),(1324,140203236507855),(1325,1148521271623344282),(1326,8781695141208057634985),(1327,1148524020133961878),(1328,1391681012522254396),(1329,14093884496543895765071),(1330,16980123829),(1331,1013431975842226336),(1332,136904768413877),(1333,11585118262331840045082),(1334,1148521271623344298),(1335,16980517045),(1336,8892199942721839112352),(1337,13208364209916567371849),(1338,140203907703006),(1339,3137917),(1340,38388007008282538612064318),(1341,1071984267951423590),(1342,39881586432818718087049931953617485878),(1343,16711590041),(1344,1071984270165958695),(1345,38387453542908282603651134),(1346,70124818809618394554597512),(1347,9372026984762365821119),(1348,71939646596776409353797790),(1349,9334921797192333541524),(1350,8301904120816382165128),(1351,140202632290487),(1352,9335065933273680584890),(1353,8892375605649106927791),(1354,131954818482281),(1355,1080994218401947820),(1356,7121298996998348071081),(1357,1085495069048692899),(1358,70126220762173494508462216),(1359,17046675579),(1360,14020088513049064382517),(1361,11806208973589176557600),(1362,11437274093764252966934),(1363,11437274092114985525270),(1364,38388006841624610099077145),(1365,26106028066),(1366,13208440772759567261734),(1367,111225344864161882050404425),(1368,11437274092115052650518),(1369,1616862093603881057),(1370,4685954937063872184382),(1371,314469112544483328403635109920),(1372,8634112169872106864802),(1373,1044962120432017571),(1374,1071983718196240547),(1375,9187302805307043135638),(1377,1720444884228071518),(1378,1135019818925662394),(1379,111225344864161882050142249),(1380,68312352435422232300568732),(1381,6003873048565644573454822088712200),(1383,1071986469458731210),(1384,68311909709049317496742046),(1385,94001066862531317574090846),(1387,2576175524320915724159657292742676),(1388,108202919607636519910039593),(1389,8560329705973794463902),(1390,1144046262788341919),(1391,17114710079),(1392,11363757335096324431908),(1393,1144046258022211637),(1394,1715941285204705374),(1395,4686036005156035477596),(1397,7859141737248246145160),(1398,855787295844245658),(1399,11476992165),(1400,76473745650161622579617944),(1402,1720444884026400827),(1403,1013424278253830296),(1404,8781695141208057520291),(1406,124258908389563),(1408,14020390286112150356027),(1409,986399381552259228),(1410,71032767728592055201939643),(1411,93698466445658612862214182),(1412,309521885453336992541498056726),(1414,124258908332215),(1415,6936818042713255731354),(1416,13245041498890372005926),(1417,6789221562228831101064),(1418,11363464597822077575204),(1419,1139543212782231701),(1420,128656686538949),(1421,140203706294465),(1422,102266796671027),(1423,140201558532279),(1424,7084401006900703273116),(1425,4612172442925231693850),(1426,9408924972659376513193),(1427,140203907309743),(1428,71939646596765414036332702),(1429,11437274092115052650534),(1430,11437445232199628939305),(1431,8633941019887496151101),(1433,9371950397727291424942),(1435,7674750865952830988453),(1436,1076488965346123938),(1437,1720444884831682591),(1439,131957302050973),(1440,1040435979809480854),(1441,115459500160690985425125470),(1442,14094177263506634424379),(1443,11585127268431583174682),(1444,8523251547150365376681),(1446,8892402627797768020144),(1447,119860995194963),(1448,122609372348567),(1450,71637414930178279128506504),(1452,1058450378654703779),(1453,1720444883825385566),(1455,14020088513050138386523),(1456,1711436585126076507),(1458,38387564223372725263777840),(1459,855787295844130979),(1460,9408681751889541669027),(1461,1711437685778645052),(1462,8523206504556082290853),(1463,140203504943297),(1464,16980123835),(1465,1008926177526521949),(1466,14020088508102268690485),(1467,1711436585461702716),(1468,7158192487895150117023),(1469,113263322398919),(1470,139103993036956),(1471,14093884496543492849695),(1472,14020088513049064284189),(1473,14020088513049399828509),(1475,132507057873052),(1476,132507192090782),(1478,869299194036461723),(1479,15532428756830967447588),(1480,7416419872882147139732),(1482,72846340934452039373889689),(1483,8892199941622730186912),(1484,1035927981531652261),(1485,1135019818925662388),(1486,8670956120073295003800),(1487,1040437629345521833),(1488,3800475159739217780754),(1490,1720444885033402430),(1491,14020097521898660306997),(1493,136902687924377),(1494,14093884489946221781051),(1495,8781713157805590323373),(1496,124259109609619),(1497,7859249834636969795720),(1498,123159933067357),(1499,131957099831405),(1500,819747501359243321),(1501,8634080632029593223327),(1502,136347026006057),(1503,1071984270166769859),(1504,7859249836836194402440),(1505,139650460000379),(1506,1040445327000658083),(1507,8707921675710759395486),(1508,1058466322848170138),(1509,128657491206267),(1511,15504007314),(1513,109412288189644064143761482),(1514,309521885453314471244692078612),(1515,14698586308),(1516,126458804101314),(1517,8338932739496235008195),(1518,139653682085999),(1519,8892402627248079315142),(1520,11363640238757300838436),(1522,8892402629447102578844),(1523,8892402629444485013660),(1525,8818561578617231671459),(1526,819747501359702073),(1527,7859182271295569412253),(1528,96718677547955176495046704),(1529,986394983841153183),(1530,11437260581316170539046),(1531,139653010899039),(1532,14094177263506634293307),(1533,13872771297529086025832),(1534,105565599555647),(1535,864790095776915513),(1536,16980467899),(1537,1085491218744877215),(1538,1835093),(1539,1139541013624791229),(1540,16980467905),(1541,1835220),(1542,8560329705973391835302),(1543,16711688345),(1544,9298226471827102138524),(1545,16711999689),(1546,27505866598602031528951835),(1547,16711606425),(1548,11437553315291949621270),(1549,1062977619862659282),(1550,16711753897),(1551,111225861386504544165683241),(1552,1245281),(1553,16711942337),(1554,16710549528),(1555,114859537981652103437107245),(1556,96718234826099056934559785),(1557,1445725306756800571),(1558,15034122440),(1559,7464521016093097188125774514569320),(1561,108203546810446375008264233),(1562,1711436583985127484),(1563,96718234826099057001693225),(1564,1638521),(1565,8744675526429528965284),(1566,31132717844412317951049746),(1567,15385134050510482464818),(1568,815249400968618132),(1569,109962438058089),(1570,855786745484386458),(1571,14698586260),(1572,1507448),(1573,128657827389637),(1574,164382223220766),(1575,8744603470484557111450),(1576,3825639465),(1578,1346600480524247074),(1579,756688303973269527),(1580,105561639608375),(1582,131957099847791),(1584,9371810782839703584831),(1585,113262651236535),(1586,102266125508775),(1589,2474709016915304755445956419665961),(1590,132506252288160),(1591,767590531287203668070379274278),(1592,22972025781609006702493714),(1593,2031840),(1594,4132561623149539852316),(1595,11585118262331840045098),(1596,2804103279580172009500),(1597,8560325192478562525320),(1598,1071986469458690091),(1599,8892375602350102462600),(1600,139101442908347),(1601,869297544701878422),(1602,1720444884227678255),(1603,98966449619093),(1604,103915929796773),(1606,120410617757855),(1607,70730646787499310638424168),(1608,71939646596776409353871506),(1610,131407411994782),(1611,8671010170415514697886),(1612,129206710657187),(1613,129206710624419),(1614,93696436758871651297673241),(1615,1040456322787778709),(1616,37783396483986936281129015),(1618,842274297670394025),(1619,92367097372725),(1620,1053954476615459010),(1621,11364045560524539576340),(1623,117112149917858),(1624,72544109475046431921832072),(1625,1720444882952659003),(1627,126452360945775),(1628,1638497),(1629,8560311683878368100488),(1630,164382088986652),(1631,14020088499305101877301),(1632,16711614569),(1633,1144037464950333535),(1634,767580859659038056000489144342),(1635,11437846119095173709927),(1636,4612100382032457539620),(1637,16980156603),(1639,8707921672961711882405),(1640,13624737989),(1641,117112082882760),(1642,14020088513046916735013),(1643,14020088513050473570349),(1644,1711436585461309485),(1645,2031816),(1646,14315105791298295660616),(1648,116561118437440),(1649,123709957873817),(1651,13624737991),(1654,109964048670784),(1655,83419239239165634297397269),(1656,1736825),(1657,29017208394613598349262876),(1658,15385134055459090219058),(1659,1400686560898859058),(1660,3121467),(1661,115154685747236362636640330),(1662,13909417057456738754619),(1663,139101912670389),(1664,8560325194127494381704),(1665,138554371817629),(1666,7859159753297432559769),(1667,983018086744087238368238649385),(1668,120410819125402),(1673,314474553079800153585719148592),(1674,732891939128536614101915607076),(1675,16711491737),(1676,72846340790327503502999688),(1677,140203907621071),(1678,8228103644170304176287),(1679,14020097521897586565173),(1680,93696436785893249061896230),(1681,1062978720179380399),(1682,869295345141883030),(1684,1148547113099509926),(1685,1720506457818644542),(1686,14093884496544566878287),(1687,1080995314088116392),(1688,7464813133368156222544847806677065),(1690,7121298993149453271193),(1691,36876702078740270359707698),(1694,14020088513050138288205),(1697,309521886043610281603397730324),(1698,616566985941798689501686956184),(1699,136904701313193),(1700,75263491403740715653734536),(1701,1720444884228071486),(1702,1396151622304178207),(1703,1148548761762881719),(1704,6490680577825688097965428208623653),(1707,9372022455321329320094),(1708,71335294362929935181734050),(1709,11843372712351337291829),(1710,108202919607636519910367311),(1711,8670825501388973662362),(1712,15385147566257972330546),(1713,114912388505794),(1715,11437846116895210397755),(1716,68009198652322638539915417),(1719,69520023853916902279889046),(1721,105565331120191),(1723,945858734197148425462020522078),(1724,218259971137554),(1725,1720444884831920190),(1726,210015244476478),(1727,140203705983159),(1728,8892402629997261234383),(1729,8892402629997261094961),(1730,1720444883825385534),(1731,1720444884832018511),(1732,14020088513048997273629),(1733,8892402627248079167657),(1734,1720444884228071515),(1735,10403119255),(1736,140203505017022),(1737,136905372475561),(1738,1071985919434211494),(1739,75262569062031781549850772),(1740,869299193499590805),(1741,102266259726501),(1742,140203504705711),(1743,119860593516741),(1744,210015244632155),(1745,130305551278274),(1746,64080853794336300875415704),(1748,767592343199653063989620260905),(1749,17046659179),(1750,8264898011888731611232),(1751,11437274093764252966950),(1752,8043739782374401204373),(1753,76171071441878296795906217),(1754,1058470171340456117),(1755,13020602547),(1756,8892393620597372362921),(1757,140203236270255),(1760,132506252460233),(1761,16980467893),(1762,16980517051),(1763,112162871140533),(1764,918837140670292132),(1765,8707921672961711890595),(1766,954870333856481429),(1767,959372836052836505),(1768,136902688039081),(1769,8892402629997260972201),(1770,23576045938032805247467550),(1771,70126220726137000102748296),(1772,117112082702489),(1773,15347970323293260890137),(1774,302086991293758627545447022617),(1776,124808261599429),(1779,869298094726373530),(1780,11806407135271785529389),(1782,1711436585125814331),(1783,8523265061247782371497),(1786,136904768413849),(1787,113945427755606422961070112),(1788,14020088513048594522141),(1789,14020088513048594620445),(1790,7748821399743546596121815091208248),(1792,113945870734172119932272669),(1793,16980517099),(1794,117112082858165),(1796,559603305986690145413538037923),(1797,11806407135271382786080),(1798,4686036005154961473596),(1799,878300893853974677),(1801,117111680204948),(1802,9408708772937214533798),(1803,140203706032315),(1804,7859218298442515480729),(1805,855785096552456355),(1806,7859159751647963676825),(1807,8781713157805590405283),(1808,126035018195834416413818922),(1809,1711473424000327788),(1810,11437553318590417379366),(1811,1711436585125765173),(1812,7859128224800700661913),(1813,14093884496543895789647),(1814,878304192523108507),(1815,810737553594581141),(1816,1148520721666203814),(1817,1720444884228071521),(1818,70124486763723117825433736),(1819,11437553315291949621286),(1820,1044948926493917320),(1821,1062978718233223331),(1822,131405465313438),(1823,72845197051658138817970329),(1824,70125113998057619821199513),(1825,574474002033287802400930152614),(1826,8855509136350269907053),(1828,70126183994798782717378696),(1830,72846340749794557503545480),(1831,140203504943311),(1832,140203504623791),(1833,1076482920313839767),(1835,9298023808193998979221),(1836,8670987639221694840999),(1837,131407344656581),(1840,102265051635863),(1842,68623971425746554798507030023783464990),(1843,138554573168797),(1844,4686036004055584088123),(1846,70126220762172394527023240),(1847,4686036005156035239995),(1848,864788446912536744),(1849,873787398823288983),(1850,123159329726664),(1852,1040455773703495846),(1853,1711498163415105661),(1854,140201558548671),(1855,1080995317913796767),(1856,11806713380046446723101),(1858,122609372487854),(1859,16040845503),(1860,72846562344937562891083951),(1863,107212988154007),(1865,9187550532427431878822),(1866,932356736383549611),(1867,140203505017057),(1868,860289794953273506),(1869,98966247841844),(1870,71335294344902343740719266),(1872,139654889947259),(1874,9187518994583979081924),(1875,1445724207110955067),(1876,1067454278904684692),(1878,1067470223769706644),(1879,1067477920552427668),(1880,77076621914775524683792534),(1882,55617340003330373889319048),(1884,14295654548),(1885,7859141737248313286809),(1886,873797844854939794),(1887,9408879922918737649830),(1888,1085494517682479270),(1891,126455112474729),(1892,58337681405931763935813792),(1893,864793395117137981),(1895,108205576227017358930927714),(1896,11437553318590417281059),(1897,7121285486749557342374),(1898,5030565002197725974164590453653668),(1900,264946674347497482404600463388),(1901,112163139592379),(1902,140203236245679),(1903,9335002860335821774996),(1904,58639691468378040452792471),(1905,71939646596776409353871518),(1906,6936804533563976655011),(1907,127007687401635),(1908,8781708641010212880551),(1909,1878069771338784859),(1912,1040432131384615062),(1913,864795043109781656),(1915,1040435979809628329),(1916,161083554103324),(1917,1085497266528575663),(1918,4706091024656767464244714648445094),(1920,7748509414678930619070348159565918),(1921,8523265057399156056214),(1922,113262516986039),(1923,96718677547956825762471968),(1924,140203706294479),(1925,1148531167496429742),(1927,140203907334319),(1928,628944875251318076495273345175),(1929,756674562896650293),(1931,96718530190178667869995049),(1932,6936804533563641110676),(1934,8892344075503443386521),(1935,70730241080735126110011541),(1936,72846303896839356083912840),(1938,123708817055904),(1940,12215083159),(1941,842270998262964375),(1942,29017651170518961557438492),(1943,8855274923878597517424),(1944,140203705950383),(1947,124258908332213),(1949,13208377722364716572713),(1950,15033426015),(1951,128658296529007),(1952,124259512524978),(1953,14020390286112150470748),(1954,123159530414173),(1955,15034122392),(1956,76775940211555689762717816),(1957,17047486559),(1958,127007687327907),(1959,918840439406518426),(1960,13208440772759567261769),(1961,7859182273494592667801),(1963,16711606324),(1964,15705358435),(1965,4685954937063872380966),(1966,9371999958208074203174),(1967,70730646814520908402647144),(1969,105565196886077),(1970,139654890078331),(1971,13208922725546103660648),(1972,120410818912409),(1973,75264303276668684913254568),(1977,1144037463138140328),(1979,120410080796831),(1980,1062978719843868847),(1981,2031828),(1983,475423381433504695627365056574),(1984,986394983572717723),(1987,4686036005156035461182),(1989,14020606488581078204476),(1990,138554573144173),(1991,6936804533563976687785),(1992,105564391481393),(1993,63475763668198435427893396),(1994,9408879933363896836265),(1995,98966247645236),(1996,1736856),(1997,1121528264047263897),(1998,7527140876319328641172),(1999,932350688801276086),(2000,7121267470700773654676),(2002,986399382089195682),(2003,15704514683),(2004,131955623403632),(2005,1245257),(2006,1638552),(2007,1693419987324641335),(2010,128106930692293),(2011,959373385405841557),(2012,959382182371434658),(2013,100067638714425),(2014,106663500767381),(2015,9371765743541136859193),(2016,873798943896707223),(2018,9187424405246566531220),(2019,8191340772507377950882),(2020,94905178138070439944429594),(2021,1747465381138309164),(2022,102264782921786),(2026,7527140876319328600212),(2027,8855473085557985108026),(2028,14228717689),(2029,940911205944674543591455359102),(2030,130304208838818),(2032,1058467972921122978),(2033,1711473424000327772),(2034,1891617409095147612),(2035,140203706269759),(2036,427444169070258131296160701311447841546259),(2037,1017930626794692770),(2038,824258248618221716),(2039,68010268572487762417467566),(2040,824258248953856148),(2041,7600927854263769907350),(2044,105563922063512),(2045,14020088513049399926813),(2046,98964167139383),(2048,8707723493685574607012),(2049,129758010237141),(2050,117112082702493),(2052,9187347846801680384148),(2053,14462756321575989264414),(2055,105565600006207),(2059,9408924974858399916207),(2061,8633941019887630368831),(2063,72542633564371649588830312),(2064,11585393017643304673306),(2065,115461271246285942704291899),(2067,102266796236863),(2068,7010605019007892521111),(2069,120410819084442),(2070,8301904131263286288537),(2072,13423018105),(2073,96718529974004236287385648),(2074,1085480772847411358),(2077,11585375003244795224090),(2078,122608030015637),(2079,1724948484660756540),(2080,7121258459103539544200),(2081,959373384130732181),(2082,115461271264321231934931038),(2083,68310876628332994337489059),(2086,116560447037494),(2087,1117003221728329884),(2089,986403780672569493),(2090,111228259710937055728861288),(2091,7859231816388424515733),(2092,1053962723623387284),(2093,1720477324451766382),(2094,1720514708115996782),(2095,819738703185780789),(2096,140202833617055),(2097,7785381783651690504342),(2100,4686036004055584063548),(2102,427441510614226947383157761527430594650130),(2105,50779053851881583403262005),(2108,139652204838995),(2109,7010609527555859275949),(2110,940911205944674543591858061438),(2113,106663500800151),(2114,111225787599531549674766384),(2115,96717496956335008839499805),(2116,7010587004609114611861),(2117,927842140230459543),(2118,76775644937549720843518073),(2119,116560715784250),(2121,13872816333525359730792),(2123,8670929096825860694165),(2124,1058463024514875573),(2125,8892402629995650212011),(2128,136905372803144),(2129,846779545692692634),(2130,139104395698325),(2132,1638485),(2133,71032730672951778725888163),(2135,255045269468908817517598138409),(2141,7121289988698977624212),(2142,860288694569083016),(2143,116560447348790),(2144,98960409075771),(2146,105561236906037),(2147,105565196853305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x942067c62310a9 0x124494425184a6 0x23144aa4641980a 0x89407683a68e43) (w 0x10342098edb1372 0x23541778902874f 0xf261e4895a8fbf 0x2ef4450480d92b2)) (q (w 0x82242ac9591037 0x3afa42cc5d1032a 0x22404f48cd8336 0x174441f409f8522) (w 0x240c18288a09233 0x25c605e8344923f 0x6924bacb991c81 0x3f2c1b841a582aa))) (q (q (w 0x304c616437199b2 0x25f60948d3492f3 0x1ff24c5c0491ef5 0x263e26a825f0f96) (w 0x26a64028a810589 0x2c7a4d7c6671a79 0x1d72466cef7119a 0x19943c149bb87ba)) (q (w 0x418401a49bd8cc6 0x183e3078ca0939f 0x104610f82250821 0x27563388baf0de1) (w 0x3e3419a883320a9 0x1d6434286010c42 0x1e42cb8429084e 0x19044c580411d2e)))) (q (q (q (w 0x10421389590092 0x19044c580490b2e 0x124389898a8093 0x262c3fb86408093) (w 0xcd64af80498092 0x3d607b80f5058d 0x3482213c7db0419 0x1f6c3bb82a51aa2)) (q (w 0x347c10688610fa2 0xfe2214c375076a 0x165e1ba825d1ab6 0x372403882230049) (w 0xd62320c2930572 0x1fde13c823d0482 0x1c41948ebb0161 0x27662828cae9317))) (q (q (w 0x277626084cd0b79 0x1cfc4efc4a10b7d 0x1e0c27f87a293c3 0x27b65b9895c93cf) (w 0x114c4f8c0070121 0x5b40c981dc88a7 0x2c4fdc09113eb 0xcc01784529417)) (q (w 0x3c640124453835a 0x4bc24f8a259372 0x4c5c8846708ca 0x295c2054a318656) (w 0xcc017826b03be 0x102c16a81ac9467 0x17ea0d6ca3303be 0x9ac0ef4a33837a))))) (q (q (q (q (w 0x3b240124a3f8332 0x119c232849f1372 0x2c5c8844700d6 0x39b404281150252) (w 0x216311832b0026 0x130465d8a5d0121 0x28c4233806f00c6 0x28fc04280350892)) (q (w 0x21619580130c46 0x26e401282710359 0x38d20d6cfbd085a 0x111401a809104d6) (w 0x27ec7de81ad08ca 0x4c031806b0136 0x114a04dc0850656 0x39040ef816d032e))) (q (q (w 0x214195801304d6 0x5c482741ad9462 0x11a40028087047e 0xd422284bd1416) (w 0x28c40978a45035a 0xcac009809b1722 0x1384605409b810a 0x31ec11f8171004a)) (q (w 0x21404480130062 0x4a45c8806b1c32 0x3922035c32b0136 0x4a470c806b0012) (w 0x214009809b0062 0x1ac3158f7a80d7 0x216024814680d7 0x1bc04dc9971bb1)))) (q (q (q (w 0x1ae195806b028f 0x16a2097c12f1721 0x302a0d6c5a50092 0xcac0568a8d00de) (w 0x77a035c06b0026 0x8fe195801312ea 0x10b638387090855 0xcac7908b6d1c81)) (q (w 0x114e009806b04ee 0x85411090bd037d 0xd409484530446 0x28fc13b8f211c82) (w 0x6b20dfc0130656 0x319472c4215822e 0x1196429905c88a7 0x173425ec6210ab5))) (q (q (w 0x1696219851c8ab7 0x922d4c37515ad 0xa7c58749759f1e 0x234c1da8aa4932f) (w 0x1d324fdc8b91202 0xd6a505cb450742 0x3852518cc451cae 0x15b447e4197832e)) (q (w 0x13c45a748fd921a 0x23441da88fe89e3 0x291e2b68928921b 0x1d343a5858b1219) (w 0x318447283a0921b 0x23963f190208743 0x355a505c6851415 0x295e1af83590222)))))) (q (q (q (q (q (w 0x13c252ec65f16d5 0x30b2540d0790092 0x23944334a8d869e 0x20fc02284a491cb) (w 0x129630c8a68808b 0x17da534cec10069 0x253c7f54ac18342 0x2b560248938959b)) (q (w 0x2acc5394ad792be 0x289e513871094e7 0x2012559cea717e1 0x2f02574c76b0b8e) (w 0x89439f4af389c2 0x4c40544afb8e86 0x189463f4aff80da 0xb8c14285a89617))) (q (q (w 0xf4c16e45a9876a 0x17e630e85f885bb 0x2c3e13b86291699 0x2cc6273862908cd) (w 0x832109c21303b5 0x1dec0c14b3585f6 0x1f403f89a50eca 0x17940c087750a6a)) (q (w 0xb2416281010b8a 0x205430585e10dfe 0x26d40c282f3109e 0x1cb467a407f908e) (w 0x1e3c34f85e08203 0xa24145876b187a 0xdec5b541818dfe 0xe6c3a041838cca)))) (q (q (q (w 0xe2e1c587428737 0x144c28b84a312fd 0x1d0601983ee8c17 0x1d723b2c4a30a25) (w 0x1dee7cf875b099a 0x24a24bfc7db198d 0x1f3448183651266 0x393a499ca810f22)) (q (w 0x28ea4d2c0350b36 0x18840dc4a3b8656 0x8ec3a74a818c32 0x4c598423b8e96) (w 0x2cf618d8d469663 0x241446b82ed1109 0x17343dd42ed91de 0x22162248bde8f77))) (q (q (w 0x2d16498856d1281 0x2d2e0cd861d0f75 0x159a19cc1350671 0x5b44ec40c18182) (w 0x141475e81ec969f 0x146c5d8870903db 0x3aa42e686830946 0x2d4e604861d063e)) (q (w 0x49c07881110815 0x17ec35b81bd1c7a 0x146c217841b0242 0x1c2414b800b1b36) (w 0x2a2c15f90bb0c82 0x17344d88c070ce6 0x11b2090cb53063e 0x3aa47ce86830d46))))) (q (q (q (q (w 0x141c0f64127863e 0x3ab47ce41bd8e12 0x484756812683db 0x17345a981bd0aba) (w 0x17cc00b81dc8243 0x1274236842b04b6 0x17342ae87090046 0x9400b8a84824f)) (q (w 0x17d20dec4a3085e 0x5c223825b0c8e 0x49c012827103c2 0x173418f800b037a) (w 0x1c44d8806f00d2 0x48415882950e12 0x7863848512824f 0xe9e20a810b074d))) (q (q (w 0x17b403780172081 0x19ec6d988650242 0x188c25184350c3a 0x6f2090c1e114ca) (w 0x19fc512822300de 0x78418f84a3167e 0xa5c14a800b0cf2 0x12da215c121024e)) (q (w 0x254400b825b074e 0x26e4512802500de 0x1c1c0058709063e 0x9dc6818297052a) (w 0x10ac09081270cf6 0x1bc1588830874f 0xe9c24e825b0a36 0x1c2418f867b04ee)))) (q (q (q (w 0xa5c14a87070016 0xe9e2158121024e 0x289403782b10379 0x10ac1d384a31a06) (w 0xa5c090800b024e 0x25d2090c31f052a 0x49e18f8bef1372 0x2c09085050e29)) (q (w 0xae415b806902da 0x3bda0dec121063e 0x276c33d429798c6 0xe9c30e8d18874f) (w 0x7b403782b5002e 0x2c2e7850504b6 0x49c251849d063e 0x146a0dec1bd0242))) (q (q (w 0x762034c0690a0e 0x15120f6c61d04ee 0x188c2268e790b6a 0x192474985f70bfe) (w 0x38a40af81ed0cf6 0x240ca816d0ba2 0x1a4250831f037a 0x6f609081270946)) (q (w 0x144a0f6c68912e5 0xadc0b6800b0a0a 0x128c03481bd072a 0x1a618f8121024e) (w 0x4862fb82090d91 0x6640e381570069 0x102c05081d682af 0x1ac0348c2c837b))))))) (q (q (q (q (q (q (w 0x27f408a80aa838f 0xa4c2168e990cba 0x26521d3c00b0b9a 0xae2215ce99048e) (w 0xc7c20590bb074e 0x17d40e185fe874f 0xc7c1d483a68387 0xe9c0e580b0874f)) (q (w 0x3aa4034806b0876 0x399c512849d057e 0x71a0e5c31f14ca 0xd620e3c1cb026a) (w 0x73451941cb8796 0x74e0e990bc839b 0x74c2fd81c12179 0x173418f81cd0816))) (q (q (w 0x10b46da41c18252 0xc7c0e082b70e12 0x191c35c80350b9a 0x706034806b0876) (w 0x7240ab90bd0069 0x7042fa85ff0332 0xada0abc5cd063e 0x6540058483085a)) (q (w 0x55c35b81c30bfe 0x1ac21d85cd063e 0x55e0e3806300d2 0x7140e0cf29015d) (w 0x10ac632840b15da 0x173418f865d104a 0x4a414b84230012 0x55c2258199006a)))) (q (q (q (w 0x4a40e08aec838b 0x9ac0ea803503fa 0x1974412842b037a 0x71c2e681c50bee) (w 0x112c14b84230012 0x2d120dec31f02ae 0x219c51187371fb2 0x3a844ae895f0e96)) (q (w 0x15fc2db8bf68383 0x1a0c2508c8d0382 0x76409482711436 0x1ae42f585f3006a) (w 0x197c0de86850d6a 0x29940358069063e 0x55c2258423084a 0x4a415889da8253))) (q (q (w 0x4a60ab81c7084a 0x4a400582951dc9 0x18e18f81c700c6 0x5d2094c7091b49) (w 0x1a2444341578446 0x4242db4175911e 0x111c2178460837b 0x5ac10990468383)) (q (w 0x71e2e28c3e838b 0x72634f83bd0e99 0x41120e6c1fb2145 0x160c57341d39eca) (w 0x7663458da083ab 0xfba109c3311a8d 0x9ae1af83590222 0xa56018803307d9))))) (q (q (q (q (w 0x357a158c06d0a2d 0x2c9c74243a787b2 0x12221d4c7590eb6 0x102e32b865d093a) (w 0x1c1432b84c70cb5 0x25743268738884b 0x3ddc75083630756 0x2dca215c6850cbe)) (q (w 0x3c47bb86e500e2 0x1a1432f83ab14f2 0x2f0c08581190222 0x29dc580443b87b6) (w 0x197c1d5843b0e9a 0xf6c5e183d10d0a 0x219c5118ba68897 0x23e421d874d1162))) (q (q (w 0x1a1432f83ab11c6 0x10ee1ed8bc307a2 0x257421d844b12bd 0x215c50a8ba48877) (w 0x1b9403889ec8897 0x46408880f11eee 0x33dc5fa44b78216 0x12dc53c4507851a)) (q (w 0x1c7c342865f0756 0x112c32f85a0896f 0xeac1e584b711da 0xa4c7bf444b8d0a) (w 0x1c7c22583e906be 0x1924342865f0756 0xd4215843b0222 0x2e1c32386a90d4e)))) (q (q (q (w 0x1a944af86a50cda 0x10ae149835e87d3 0xfa633683e912b9 0x1cda21dc0310e81) (w 0x42416f444b99f6 0x132c36444b78216 0x15160028abb1922 0x168600485d11819)) (q (w 0x33422d8fdd0de5 0x3b0401a826d1c9a 0x3360cd861d0bfa 0x5c43a817903b9) (w 0x17f404380cd1ac6 0x390c4ff8bcf0ba2 0x18745a489c7022a 0x13245a840878336))) (q (q (w 0x17ae2ce8034819b 0x103c20a824104f5 0x19063338c148bf7 0x39fc326c4cd0359) (w 0x1a9e3ae875b0cdb 0x17aa269c61309a5 0x79460a45eb8b36 0x184e2cd803483cb)) (q (w 0x33ca354c0930245 0x162c65944a98952 0x1b9609a85be8d93 0x41843ad859b0485) (w 0x184a121c3d3151e 0x1d6a309ca8f20c2 0x3fc30947418c9a 0x22c64bf89549063)))))) (q (q (q (q (q (w 0x1d6a045c08b0015 0xa1c49949518232 0x1d62499c8bb11da 0x25ce01a81ad0d66) (w 0x3c3c4bac5eb0eb9 0x22947a8889892ff 0x25fc07f8f0a932b 0x13e449c497f9a36)) (q (w 0x1d0c852851693db 0x10fc3d890ae93fb 0x23b446a890312aa 0x1c4c30c86271142) (w 0x1c4c31289171b8a 0x161449d46258cf2 0x244c44e887f11a2 0x1bf638086fd09f2))) (q (q (w 0x141a3d8c58b12bd 0x4284389487f875a 0x189460b8faa91a3 0x2bc438b462591a2) (w 0x11cc76c49138c4a 0x286e41b87889277 0x24b44958771119d 0x250a467c92f1136)) (q (w 0x351438b492b8e5a 0xddc68949438e26 0x1c1425e4a258cd2 0xbdc21444bd8e12) (w 0x28ce39689388853 0xd841c7804d01a1 0x1b1c758824914da 0x26ec3ad84cd1cfe)))) (q (q (q (w 0x3e6a026c29907ba 0x1cb44ab46c79756 0x1cb4519893c8e5b 0x2f2c495896e8e5b) (w 0x1de03b875c9257 0x255a49ec4ed00f1 0x1cb639680491b56 0xe7a2d9c93d0b65)) (q (w 0x25be0778221056a 0x1d0a2d9c5b317ad 0x189424e867f044a 0x21bc3bb8476893b) (w 0x127624e873e9467 0x2bda536c5b31e8d 0x29b439f8a778942 0x2c0c7a68edf004a))) (q (q (w 0x10424e804900a6 0x1c5203ac5b300ea 0x2c0c03a800b0a12 0x16cc020804900a6) (w 0x2cfc4164075893a 0x27431280750042 0x18942d9804900a6 0x16545f5856480eb)) (q (w 0x1c2c2848a910dd2 0x2c389861f1ee6 0x2c0c644870b0a12 0x28b459f874314ca) (w 0x12745e780750e7e 0x16cc020804900a6 0x1f9481d40758c4a 0x13643f2449d8f26))))) (q (q (q (q (w 0x127482683bb168e 0x127418b82da893b 0x13662e0872d0bd2 0x1cb426c8a110939) (w 0x157c508449d8b82 0x127447644d9862e 0x1c2c4af84d9163a 0x159c58180b31cc2)) (q (w 0x29941b1839713e6 0x14c39f8b3f0e86 0x18942d980410092 0x29f224ec0750a16) (w 0x138c54a852711ca 0xfac2bf865f06c6 0x414c2b380b31f8a 0x1cfc3a18225152e))) (q (q (w 0x14c04e886d0a16 0x1040248075093a 0x10460986250b66 0xcbc04e40758b66) (w 0x14c03a871714fe 0x1d631285b30092 0x23b21f5ca2d0081 0x257c48188531cde)) (q (w 0x3e34024805312ba 0x102029c3eb00ea 0x5e2029c05314aa 0xfae3e98a9d0436) (w 0x12766238f1f17ad 0xfae310831b07d5 0x41a226cc9ff0bf9 0x1272271cc591ec6)))) (q (q (q (w 0x14c38c8331064e 0x1d433d90030a13 0x189c284405380a6 0x46456d405380a6) (w 0x8341ba8b8e8a13 0x157e53082a48a17 0xa601380290d41 0x1d6c2ce859b1c79)) (q (w 0x159671883dd0eba 0x1952213c4271b5d 0x7522d9c8651b46 0x33442d941d58ad6) (w 0x17a60378fec8b67 0x92350c0191a91 0x166c27546e99316 0x1e3a38ac5b90b7e))) (q (q (w 0x1adc54442398472 0x2f0c47b47d3806a 0x15743e945478a8e 0x1d6c35e85ea8abb) (w 0xf7c4d246bd8eba 0x232a3e9c6bd07c2 0x2ee443c889705e2 0x39441f289a4905b)) (q (w 0x2abc56388fa90db 0x3b407281cc91cb 0x1d2c8118fd681cb 0x23ee728861291ef) (w 0x2424c5c8fd11fd 0x140464091800a 0x1600280d0811b 0x2a003c00701a1)))))))) (q (q (q (q (q (q (q (w 0x11c0054037806e 0x12e025800a808f 0x2a028c0510015 0x2664405400b8186) (w 0x34635a8ace8187 0x3f1a1d3c299074d 0x31c1a6499993ae 0x25e64bc8980869b)) (q (w 0x32720e4c72b0391 0x36dc7704981851a 0x31608980c4934b 0x165a4f9c70d06d1) (w 0x1ccc1f3459785ee 0x26ce30289b287cf 0x1a9a0e9c74903a5 0x1bfc6834a118c4a))) (q (q (w 0x29863a48f00945b 0x1323a9c7490ea5 0x18dc15d404d8092 0x109e17184268577) (w 0x31da536c9d90e15 0x3ef253cce2719f2 0x25d253ec5cf0ba2 0x1d32542c86d1ca2)) (q (w 0x2a2e3498a89876e 0x2a22548c3b91675 0xc4c206469f8d3e 0x42409c4a8987a6) (w 0xf4c52f8a8914e2 0x1cac476410984ee 0x297e3148b248273 0x273e2f58a59139d)))) (q (q (q (w 0x296609a83150825 0x28da52fc4e714bd 0x278c50687dd0df6 0xbdc14283b5030a) (w 0x283618d87168df7 0x1bee34586070df5 0x2daa51bc5911479 0x4540464a3d86c6)) (q (w 0xecc08f83fc94e3 0xece1a786a0823f 0x273a350c31d1075 0x4d451d49cf9b76) (w 0x163c1dc874e9513 0x2b3e1da8b34952b 0x40a56dc61d1ba5 0xb5a573c2e9050a))) (q (q (w 0x1a746ae4af19c86 0x43c003469d94c6 0x43c0024a63a106 0x1374377410f94c6) (w 0x17ac3af4a638c36 0x4cc13a80248ebf 0x2c064dc840f081a 0x26445082f11105)) (q (w 0x2284441830912b6 0x228444183031206 0x240c1828c488133 0x3fca182c2e11142) (w 0x314445d4b038522 0x29fc04c4b359142 0x16944dc4b3b966a 0x24a4682806f16a3))))) (q (q (q (q (w 0xa4429a852b122e 0x256c45082f311aa 0x2641828b351676 0x15ac4a3409985c2) (w 0x255c3328780860b 0x2cee4ff86f2966b 0x27fc01a826f0de1 0x30e25a9c9ff1b02)) (q (w 0x2edc389895b09ce 0x2edc5a9812d0b7e 0x2b7c6d74b538cbe 0x3b3c45d868517ba) (w 0x210c194890301ce 0x24c1978331063a 0x20443ec89551eb2 0x27b256fc95b1892))) (q (q (w 0x35844af89ed8092 0xca407384631ebe 0x31241978331063a 0x256c4aa895715be) (w 0x23546b984268663 0x292c1984adf9206 0x25545db88d5030a 0x305c68b88a112b6)) (q (w 0x36e476343318e1a 0x14dc48b4b578c02 0x2d8e299894696bb 0x245a198c3311105) (w 0x116c37945438a86 0x27fc1208e4d019e 0x2d244e38115006a 0x66c76080c30c36)))) (q (q (q (w 0x256c18c87e0819f 0x197c5db80cf0636 0x2db626e846688b7 0x68c7e08035002a) (w 0x116c4ff85fd177e 0x2dce5db861b1576 0x2edc30d8c7f16c5 0x2245c2c0151106)) (q (w 0x3f025b9c45b16e6 0x256a5c5c089033e 0x220c29c8b8f94aa 0x11242238b8b1727) (w 0x2dce5db861b16e6 0x31ca5c5cb93176d 0x4642db4b938d42 0x3a2401a4b998256))) (q (q (w 0x186c32f8b9913fe 0x1bba5cccbb709ce 0x139c5cc82df0be6 0x186c32f8b8b1726) (w 0x202c48b8b73176e 0xb3c1ed84d89717 0x68c1a68034859f 0x2aec40582cf05be)) (q (w 0x3c1416c42cf8c36 0x2ca2167c80b059e 0xf947b94b2993fe 0x2edc30d8b991652) (w 0x44c2de4b2988b6 0x14ac49489d91f26 0x139c0958467014a 0x68c4ad8035130a)))))) (q (q (q (q (q (w 0x2ca416c82df063a 0xb3c30d8abb1016 0x20fa0d1cbb716e6 0x116c0d18237061e) (w 0x2edc30d8abb1016 0x245c5c5845b170a 0x139c0e08cf08347 0x14c44a38bb70c36)) (q (w 0x1a8400a42cf92b6 0xc7461046a19616 0x23b414c83db05b2 0x1294350894701f6) (w 0x2efc2ac86ab059e 0x186c0d185cf088e 0x245c5b9845b176e 0x68c3568a628347))) (q (q (w 0x14d45db865f122e 0x14d44ad41a392b6 0x2edc52a81a2859f 0x116e12080348347) (w 0x30e2252c66312ad 0x255a2accbb70c36 0x15645a9469b8d36 0x2a4459a4559930a)) (q (w 0x1c7c6b98a41094a 0x1a6c0d185591206 0x15640d18d73174a 0x1a867b489388d37) (w 0x2aac49c893b0aa5 0x22ec7688f6912ae 0xfec78382610e6a 0x24a4441812307fa)))) (q (q (q (w 0x2cd429585390b22 0x1c7c2988bb70d9e 0x21a443388030fb6 0x1da43e487a90efe) (w 0x21bc3bb84a51bd2 0x35cc46a82ef0d36 0x9862ac89030346 0x6bc01a82690fed)) (q (w 0xa3c0be818d1d82 0x23b41b182cb0506 0x2fc41fc820b01ea 0x1bcc129811f07fa) (w 0x251c2ec865f09ce 0x3ebc30087db0a62 0x1dfc3da88690ee6 0x12946f487690f52))) (q (q (w 0xbbc34d886f0eee 0x240c0d18d7311aa 0x98407989ff0ab2 0x17cc71f40f5976e) (w 0x1bcc4508325172a 0x3c1c12982551176 0x197c441812307fa 0x12946f487690f52)) (q (w 0x240c0d188d505de 0x251c5db84e70ab2 0x3d429c80270a62 0x3ebc3008535122e) (w 0x21a443787730eee 0x35cc48188d50d36 0x1fca07ac5590346 0x2e94706886f01be))))) (q (q (q (q (w 0x3da445d411f86f2 0x35f42908939154a 0x1fb43ed8a151002 0x1bcc12980dd0fe2) (w 0x14ac494811f0d0a 0x245c27385391106 0x38047d785350c02 0x197c38f8d7301ea)) (q (w 0x68c46a82ef176e 0x14c44a385591206 0x1bc43bb8e8081bb 0x3ebc39d860110c2) (w 0xbbc70083790ae2 0x2fc41d488ec81eb 0x1bc4377825309be 0x1d62130cbb70cbe))) (q (q (w 0xa0e59382698bd6 0x2ac41fd807d0415 0x288c4da8fe30e6a 0x18043888849108e) (w 0x37a43b487a904c2 0xa0c47682ef094a 0x124495893901ea 0x2edc48189470e66)) (q (w 0x15444d440f58cbe 0x3ebc7f183430c02 0x1f6c3b98a230fc6 0xbbc07a87f10fde) (w 0xa3402489391256 0x23b41b381a311aa 0x3744af86ab0506 0x2edc29889470e66)))) (q (q (q (w 0x23b41d685591206 0x3744af86ab0506 0x15644818531128e 0x2e3c0d188d5176e) (w 0x18cc37840dd976e 0x3d680b86b309ce 0x1b320d1c53d122d 0x374c260824f0eae)) (q (w 0x18047638b571476 0x1c444dc8ffc849f 0x21a477d877309ca 0x4643a788d5006a) (w 0x1b9c81683ab18c6 0x93c2bf82771476 0x197c5db80dd026a 0x2bfa130c95312be))) (q (q (w 0x9bc0128035022e 0x18cc00c86f104ea 0x16fc27284e709be 0x98404c8a170d0a) (w 0x24a4386895f12a6 0x4d4127857f0a56 0x93e32f8bb701ba 0x9bc1ea8a3b01e9)) (q (w 0x37432f824f0bd6 0x338c09a8bb70e1a 0x3744aa40f58fc2 0x9862b88b80849f) (w 0x255a137c4e70df1 0x93c2528b350d2e 0x9be13b826e84eb 0x2b207ac0f51309))))))) (q (q (q (q (q (q (w 0x292c5db42cb80ca 0xcc21d4c0f512b6 0x245c198c0dd0a6e 0x3d607a895b0752) (w 0x2bda1d4cd731af5 0x341229ec02109ca 0xcc41674559861e 0x220c0a388ba859f)) (q (w 0xb8404c830705f6 0x51e07a89030e22 0x21d41c384cb0d99 0x4c455b80251ae6) (w 0x93c06e8b91023a 0x139c3a480f51206 0xb3c48b8b950026 0x61c4f34331976e))) (q (q (w 0x2b7c2948e0d023e 0x3d6425288d51ae6 0x37479f8903049e 0x3d8c45d89570cca) (w 0x9cc71f411f81ea 0x1b403280250326 0x3d8c08f83190662 0x11a421784331bb2)) (q (w 0x255c28680f50026 0x245c5db84e70b5a 0x18043f0811f859e 0x31cc38780dd1d8e) (w 0x4c43c243318e1a 0x10cc26585b70de6 0x2e546808c7b17b2 0x14e427388830026)))) (q (q (q (w 0x197c198850518e6 0x1c341678917176e 0x51c06e8ec70c02 0x8dc7e080ac828f) (w 0x139c5ca84690836 0x22ec198c01313ea 0xb8417782fb11aa 0x245c07a8903176e)) (q (w 0x51c6784591859e 0x287408f8ff8828f 0x15c42db89390a06 0xde46fd873b1252) (w 0x161c4a384e70afe 0x1a7c4248a2316b6 0x1c7c0a38847142a 0x129412789570cca))) (q (q (w 0x245c5db80f51206 0x19142f3411f859e 0x2cd44e087bf095e 0x2bd41dc811f0efe) (w 0x3cfc3328d8516b6 0x3747ac84a512ae 0x213c40a8849103a 0x51c4238a150d3e)) (q (w 0x93c07a89030e3e 0x12be1dc8b7e823f 0x38ac2578ffb1669 0x1a7c4248a23094a) (w 0x1c7c0a38847142a 0x129612780f51206 0x47c18385911105 0x12944a380f51206))))) (q (q (q (q (w 0x158472d8460823f 0x285c2ef857f087a 0xffc12986f30d0a 0x15c406f89390a06) (w 0xde46fd873b1252 0x240c1278f590cbe 0x2124511871f01ea 0x21443bb884f102a)) (q (w 0x12944a384e7028e 0x2641678917176e 0x37e06e811f1d8e 0x2e941fe86851b05) (w 0x1a7413a83b901f2 0x228404c8ec701be 0x3747ac865f023e 0x1c7c07a8903049e))) (q (q (w 0x211c50a884f102a 0x139c0a388510eee 0x245c5db84a5128e 0x362413a4099859e) (w 0x1a7449c88a1152a 0x26430080850c52 0x211c5118815142a 0x1c7c0a38849109e)) (q (w 0x93c06e8f59176e 0x240c38682cf122e 0x17ac6e0408581ea 0x1acc77d875a8133) (w 0x139c32f85b50bd6 0x14c44a382cf122e 0x216042895f176e 0x256c5db82cf11a1)))) (q (q (q (w 0x1a5453940df810a 0x2b1c4318da081eb 0xd47958b4081f3 0x38ec0fd8bc51e0a) (w 0xa645868d2313b2 0x9942f5411f8b9a 0x3b744ba407780ee 0x93e5938974828f)) (q (w 0x22ba132c18510fd 0x9d617e887305e2 0xb3e14c90291d61 0x1ef217ec0511571) (w 0xb9c6ee44618ada 0x29fc4898f98894b 0x220c5258b5c895f 0x1f5c41c458794fe))) (q (q (w 0x235453f888311da 0x1c5c19388a114a6 0x293c481858712b2 0x203a2c8c4af12ba) (w 0x1f4c4aa895701be 0x161c4ac859100ee 0xc9c45084af12ba 0x294c38b890311aa)) (q (w 0x13e43c94327949e 0x3d647c584af90ba 0x1c8c23180770fa6 0x161e19380491272) (w 0x2c8c23a846f03c9 0x3d6434382bb14f2 0x2564075895701be 0x32f20f2c95505c6)))))) (q (q (q (q (q (w 0xa9c06d81e90cce 0x1f3455183411356 0x61c3f787e510ba 0x20143c987910312) (w 0x61e17180eb0a0e 0x21747e486411355 0x2e820c4c7230fca 0xa9c1528aa70072)) (q (w 0x171c0c487d10fb6 0x18dc4f681870b8a 0x118c4aa87eb03ca 0x3ac02489390e46) (w 0xc9c45d88d505c6 0x3ae4ac858711da 0x1f6c31082ad03e9 0x3e2c559885d1f22))) (q (q (w 0x403c0758e9701ba 0x1c8c7b1858711da 0x235417180491272 0x256419388bb1206) (w 0xc9c48981ce81bb 0x255474b809c81d7 0xd940758d171ace 0xc9c45d890311da)) (q (w 0x1f6c3e880dd12ba 0x1f4c7ac8792830f 0xc9c231818700ee 0x1f4c476418793da) (w 0x3aa0c4c72d0e62 0x9943e688a10d8e 0x12449c81890f22 0x25744f682e308c6)))) (q (q (q (w 0xc9c45d836501ba 0x3ae46a89551206 0x1b1c60e89130a7d 0x73e74b80dd12ba) (w 0x3e4419986a907ed 0x171c3b387a9039e 0x3a5c4aa80eb0b8a 0x256446a82e30b5a)) (q (w 0x2d41b287f10e2e 0x403c7e480b9016e 0x61c3f283271176 0x12449c89030312) (w 0x2574193809d11da 0x30747d640dd81ba 0x255c3b888a10d8e 0x37403b87d312aa))) (q (q (w 0x118c02489390312 0x27b44ac832711aa 0x37605189e080ef 0x48c0f4825507ed) (w 0x1cf43d487c30cc6 0x2e42b787670ed6 0x50460a80b5016e 0x2b841b98c771f92)) (q (w 0x1f3c3f181c70fe2 0x359c3ec87db1446 0x189c04989551142 0x16b4389894314aa) (w 0x118c02489390312 0x22ec48188d505c6 0x1dc312895d1ec6 0x2d680788ed064e))))) (q (q (q (q (w 0x93c14186b113dd 0x1de03b80b5016f 0x17ac2cd8249059d 0x26ec3ad831d0b3a) (w 0x257205ac3dd0aca 0x1d241f389331226 0x12449c8189064e 0x1dc5428f59016a)) (q (w 0x3fc29b89171ba2 0x1dc3ae81470bd6 0x2d603b8c171106 0xd42f584c10b69) (w 0x1dc05a83e307ca 0x2d41f185eb0eb2 0xf54134407780ee 0x129444140b580ee))) (q (q (w 0x1afc4f681351eb2 0xd45b780b513ba 0xf5c58e85eb11aa 0xeac1e683d507a6) (w 0x24e40c483271176 0x2b6205ac0770092 0x3d6403e8185102e 0x2354450814712aa)) (q (w 0xb84196888308c6 0x1c5c6078a0f0c02 0x1af403b83270e26 0x2d43ad8685016a) (w 0x1d6479885ea80ef 0x1d641ef85ea816b 0x1a3c80540b98eb6 0x61e2b8878281d7)))) (q (q (q (w 0x278a0c4ca8111d9 0x39c437941cf93d2 0x163450b41e5829e 0x1e20f4c7290d22) (w 0x47f441f59e82 0x321c518424f80c2 0x1e2c1e186d684ab 0x36ec4ba4265952a)) (q (w 0x9ec6978f308507 0x4d452c840f043a 0x2a7213dc3d3062a 0x33545f042bb8c46) (w 0x64456842cf86f6 0x2fcc58241918066 0xe9c2b38d09006a 0x2c3464d8fe11f02))) (q (q (w 0xc9e14c82cd0a06 0x25644ab861f1159 0x214c03b843886f7 0x37721bdc37b122e) (w 0xf7e27c82e7050a 0x244c28e80dd13a1 0x37638b8ccb0e86 0x2d7a0fac84103e9)) (q (w 0xf7c44043e38cc2 0xf9646989371172 0x1c4a1fbc5371101 0xbc2d5437b86f6) (w 0x2b8c47644398066 0x1296782835888eb 0x17da276c4ed0081 0xd6452b826b0496))))))))) (q (q (q (q (q (q (q (q (w 0x141e2c582b28497 0x30da29fd0c11205 0x6e443788910eee 0x1a2c29f83b115ea) (w 0x256417089551206 0x292c389861f11da 0x15965cd84a48a7f 0x195c32d84c70911)) (q (w 0x7ec4e481cc8b0f 0x122c8c293159a 0x10942b245e78222 0x253c4ec81fb0b0e) (w 0x145a2b2cb0d0532 0x26c40e8463380ca 0x141428b851300da 0x3a8403c854683a3))) (q (q (w 0x257c02086d48a8f 0x1b7c25485528c83 0x13c42b68607144a 0x24e44aa88a11f22) (w 0x20dc4ae8dfb135e 0x219c4358a231006 0x19044ac8cb70e96 0x257c02089031252)) (q (w 0x16b4527854708aa 0x12a41a78f988953 0x17542c3434f9816 0x422c16c44a98012) (w 0x121c7c94641912a 0x3064eb80ef0182 0x275c4cc8c4b0acd 0x1a1e1b38a268c8b)))) (q (q (q (w 0x9a2347c571144d 0x9a68308b891b3a 0xaa417b814118f1 0x15345d642f7854e) (w 0x9c3498a15017a 0x2dd461481430fda 0xa8c19d81af1e5e 0x59c68f80d90762)) (q (w 0x52c402454d8282 0x118428780bd004e 0x153458a82f900c2 0x1ecc3e287990f3e) (w 0xec3c387830efe 0x1f3c392836d05ee 0x125c63b8287184e 0xec453580d9174e))) (q (q (w 0xbde5118d1f0fc6 0x20142d685510af9 0x125c39282870d8a 0xec453580d9174e) (w 0x11865118d1f0fc6 0x19ac2a6c63701bd 0x309c2bec787104e 0x3645d38497050e)) (q (w 0x347c3f183b114d6 0xbde17b86cf1446 0x24a4511836d1869 0xbdc48146959272) (w 0xcbc02e82a68d2f 0x1761b6828705c2 0x1c6c30c8621116d 0x1043e7805d0546))))) (q (q (q (q (w 0x10649486970d2a 0x21c202ec0270179 0xa8c13a889305ce 0x80c0a0876284eb) (w 0xeec02b81c718ee 0x224c43888a3113a 0xa9c50487e30e4a 0x1f3c1b6828704ea)) (q (w 0x1d5462386d480af 0x8d416287db10d2 0x1cf433181430462 0x31c43b5856f0f86) (w 0x3540b180551446 0x303c13a82a70076 0x58e3e78a0f1b26 0x31da101c1c712a9))) (q (q (w 0x23545a383bb02c6 0x311c02b89390406 0x9d450482a700aa 0xa1c5078d93181e) (w 0x1f8c3e7872506da 0xbdc481804114aa 0x1c5c19681b88083 0x1422020c6970082)) (q (w 0x1044af405782e6 0x80e020833482c7 0x17a118c4c50cb1 0x24e211ac20f1df2) (w 0x1dc13ac947197e 0x58e0b18a230406 0x26da101cc150689 0xb9e2a884ff0282)))) (q (q (q (w 0x1f8c2e486390405 0x12451182748407 0xbde4ab826904eb 0xeb42e08c7d18ed) (w 0x1c9414388dd100a 0x250219ac1630fc6 0xb9c3c1450989f2 0xdac10785c98f46)) (q (w 0x1f8c3e782fb137e 0xdb439d8e27092e 0x58c2848a230e4a 0x143413a85ad0092) (w 0x83c28785c88a13 0xbec4df82a706d6 0x1f3c1438509168a 0x16b402481630fc6))) (q (q (w 0x1cec713849704ea 0x1426511872506da 0x12428484f911fd 0x241c6b089048a13) (w 0x241a2e4c6a50d56 0xeac63b8f790c72 0x80a30cc5c10cbe 0x80e39285cb0cca)) (q (w 0x20142f586190eb5 0x288c71385090b92 0xa1c39287e304ea 0x18647f383408c33) (w 0x80c483865703c6 0x23fc40285c10b92 0x197c02487e3050e 0xdb439d8e27092e)))))) (q (q (q (q (q (w 0x17262848a230e4a 0x20141b582cf0af9 0x1b3c3e7828705f6 0xdb439d8e27092e) (w 0x17242848a230e4a 0x1a9405a8334859f 0x288c713865f04ea 0x37c16785c90a12)) (q (w 0x201205aca231c4e 0xdb4143820305ce 0x80e24b87e30e4a 0x389c05a854d05ed) (w 0x80c4de40b59446 0xdb4713873b0ae2 0x3e2a101ca230e4a 0x1c9451180b51b3a))) (q (q (w 0x2d47c542cf86da 0xbde1b687251446 0xbdc58d90611385 0x256a167c275059e) (w 0x1ad458d42f782c6 0xcd611a880485f7 0x50a284c53905ed 0xa1c1a189b70466)) (q (w 0x21122a6c72506da 0x25c02f89031bee 0x93c2a68551100a 0x1e6c15387e316ee) (w 0x1e1c3e287b30ede 0x83c2d6850d0f46 0xa1c71384971412 0x9d417b90c506d6)))) (q (q (q (w 0xdb4167873b0f9e 0x19aa04bca230e4a 0x14343d180970406 0x83c00e88290b5a) (w 0xdac71384971412 0x4314392836d0e76 0x288c13a82cf05ee 0x30d4497401d8f9e)) (q (w 0x50c63b4097927e 0x33ba013c027075e 0x9c05e8c350a12 0x25c5bb854d0076) (w 0x1e6c3e2801d1316 0x83c3b787870f4a 0x431450482a706d6 0x389c39d849705ee))) (q (q (w 0xa1c02480b5059e 0x288c392836d0e66 0xcd200ec7e30f9e 0x125c3f1828705ce) (w 0xdb439d85711c4e 0x93a013ca230e4a 0x9c58a82a90602 0x1e0c3cd87c5001e)) (q (w 0x2d1449a876f0f0e 0xa1c2a58c350ae2 0x335c5bb87e30f9e 0x1b3c39d8e27092e) (w 0x1c941b68163003a 0x1740a540979446 0x25c202ecc7714d6 0x2d61de83bf0296))))) (q (q (q (q (w 0x202c5a48d7912d1 0x3f6c4a28fbf0276 0x201402e83ab016a 0x1f14127850f00b2) (w 0x1e1c3c187a50f36 0xc0407088a10ede 0x2c5415482e105fe 0x1f3c14382a30676)) (q (w 0x197c66b8b770fc6 0x1b3c39d8e27092e 0x1c941b6801d0e66 0x3f402e413b9446) (w 0x143c02c8805017a 0x1cec71387e3050e 0x288c3928df906da 0x3f60a0906c80bb))) (q (q (w 0xa9c17f81670002 0x1efc3d9854d00ba 0x37e41b887870f3e 0x2ddc3f187cf050e) (w 0xdb439d849719ae 0x4ec5118e270e4a 0x153402180fc8287 0x1ecc3e2880502ce)) (q (w 0x1dbc3c382350f4a 0x335c5bb87e3050e 0x1c941b6873b092e 0x3152021ca231c4e) (w 0x3644db854d0282 0x24d400780fd8086 0x1cec3f1813b0286 0x1c9466b836d16ee)))) (q (q (q (w 0x25c511801d0d9e 0x201405a83428287 0xaa4287805900ba 0x1f3c143800f0086) (w 0xdb439d8e270fc6 0x1c946fc897b012e 0x24c41b887bf0f3e 0x58c0a1801d0d9e)) (q (w 0x1f8c07e40439446 0xdb439d8cd716ee 0xbdc09d8a230e4a 0xdac2d687a280b3) (w 0x1640d782ff01f6 0x335c3e782a305ee 0x7439d8e27092e 0x1434511872506da))) (q (q (w 0x3c4af40598086 0x1ecc143880500be 0x1e1c3e2854d0aa2 0x1cec71384970ae2) (w 0x1b3c5bb872519ae 0x1f8c511836d003a 0xc044ad400f80b2 0x1e6c3e2824f00bb)) (q (w 0x2c54154876f0f0e 0x143402c8571001e 0x2ddc66b84970086 0xdb41438e270e76) (w 0x1f8c3e78a230e4a 0x10e4ac800f82c6 0x1f1405a8c3500c1 0x1db400187a50f36))))))) (q (q (q (q (q (q (w 0x255401d85c70b8a 0x309c4508b4b068a 0x31d417f8fbb040e 0x1f8c151895b12be) (w 0x2c54007801d02c6 0x1cec07084970086 0x18dc3e7836d0552 0x20145118e2701be)) (q (w 0x58c02e8725050e 0xe3e7836d162a 0xd141df85510179 0x1dbc1038c2712be) (w 0xa1c3ca879b0f3e 0x389c24b801d0fc6 0x288c392836d0e76 0x16402e806080b3))) (q (q (w 0x58c001850f007e 0x1c9439d80e1162a 0xa1c1b682a91446 0x2a2482f40038f9e) (w 0x228417488d31196 0x18e463b403f85fe 0x1c94143880506d2 0x288c71381630fc6)) (q (w 0x1762a887a280b3 0x1cec24b8027030d 0x389c107872506da 0x172013c0031446) (w 0xdac63a80590a1e 0x27cc17f8a6b054e 0x3c3f187cf050e 0x1c941b6873b092e)))) (q (q (q (w 0xc5118e27041e 0x143c01387a280b3 0x83c2d687cf054e 0x389c24b8235100a) (w 0xc511836d0e76 0x1761b58725050e 0xa1c180805b18e9 0xc107800f0f9e)) (q (w 0x1c941b6873b092e 0xbdc4418a231c4e 0x288c71380df0c6e 0x154427a87a280b7) (w 0xeac63b8a6b0282 0x8d440288a11476 0xa1c2d6813500b2 0x1dfc021805b0fc6))) (q (q (w 0xdb439d8497041e 0xc5118e270e4a 0x1cec24b8c78812f 0x389c107872506da) (w 0x2f205ac0031446 0x5041a08345077e 0x601380b50002 0x1e9404b86c5035e)) (q (w 0x83c3f182870ede 0xdb439d84970006 0x9e5118e270e4a 0x9dc01f8a59128d) (w 0x1641a188a10756 0x9c2bb80d906d6 0xdb4143873b0086 0x1f8c3e78a230e4a))))) (q (q (q (q (w 0x9e17b805b07e6 0xfe10786390cd5 0x13d405a81af08c1 0x209c404803f100a) (w 0x3643c3876f0efe 0xec463b8a6b0282 0x3c3f182871216 0x1cec24b8003041e)) (q (w 0x9c713872506da 0x2007ca2302c6 0x1f8c143876f0f4a 0x1cec24b8003041e) (w 0x288c713872506da 0x3645fe83428003 0xa1c19d81af0002 0xdb4013873b0fc6))) (q (q (w 0x172000ca230e4a 0x3c4c5ff86c500b2 0x9c39d87cf0546 0x3c511872506da) (w 0x600e895f0002 0x49a001ca490049 0xbfc20c400f9b6e 0x16642b1401d8002)) (q (w 0xfe116825e804f 0x1462021c5cd192d 0x2e340874059885e 0x17614c8ed280b7) (w 0x25e405842f03c1 0x376405acb4f1c51 0x36610c860a817b 0x338a005c00b0049)))) (q (q (q (w 0x4d419c8b13022e 0x16ea07dc0130656 0x2c3c3588035025a 0x18a42738b250bd6) (w 0x4ee14c855a81fb 0x9aa0a0c077128d 0x50e0178031094a 0x31c05f847d0049)) (q (w 0xae205fc1fb03e6 0xc347788e4314fa 0x31e148819b1dee 0x186c54982411451) (w 0xa444f880ac8297 0x4c192812b1b6e 0x2b60378e19017a 0x31d20b3c3d50821))) (q (q (w 0x1554108849101ae 0x15ac5b0873b0aa6 0x27fc77140d78e46 0xac4640839e830f) (w 0x2bec3a18dd90a26 0x2160428b608407 0x103a103c13518d9 0x846830841508b6)) (q (w 0x36dc384806f00b1 0x105410f85fa80b3 0x93e83089f08433 0x2ac4ee82af0421) (w 0x36dc190824f1636 0x1647a940ab826a 0x226c308892e80b3 0x33c2108c52b0e22)))))) (q (q (q (q (q (w 0x1b92127c9b900b2 0x93e127826b89c2 0x260c0378b5100b1 0x124c26a424f849e) (w 0x17ec10c839a84eb 0x17342ae4219872a 0x423c47a42a98c46 0x1974262840a855f)) (q (w 0xb3e58f82d68563 0x1d7a173c53d0869 0xbde3528e5110da 0xb5a173c2e70a25) (w 0x257219ac2db14e2 0x118c48188a10852 0x16aa1a1c8bb11aa 0x181448d4345899a))) (q (q (w 0x30ea1b4cc2f12c2 0x7644ac436b8446 0x21c429b889886db 0xebe29b88708737) (w 0x14dc63585c3110d 0xebe37e843f075e 0x240c45086fb1175 0x18944ae43bd92aa)) (q (w 0x14dc48843d592b2 0x1f6c117441590fa 0xf52117c2e3041a 0x7c401244198e66) (w 0x1fc51682388853 0x1bfc42389b505e6 0xbce71088328473 0x116e33286630efd)))) (q (q (q (w 0x5c41878fc11add 0x92230c80b02de 0x311423f89930182 0x25b2060c0cb06b6) (w 0x5741a641ed83da 0x26b408c80cb06c2 0x32320aec503139a 0x140c08c81170182)) (q (w 0x32c50e815d139a 0x57606f87368183 0x99e060850304cd 0x144a1a6cec71095) (w 0x2406585030c8a 0x1e8a060c2670182 0xdec0f6426781c6 0x11f67c0864483db))) (q (q (w 0x205436d822b1559 0x4212115c68b106e 0x352c116823305e6 0x1c9c345822b10d6) (w 0x164c3c5422b8b86 0x6cc22b898e85e7 0x1b642d8820507ea 0x2ab45b589210db6)) (q (w 0x204c511881d106e 0x219c435848f095a 0x2ad450c8a8310d2 0x1c9c345874d1f0e) (w 0xfd6301822b0b86 0x97c5b582051241 0x219c0d98a23103a 0x285c7ad8b650772))))) (q (q (q (q (w 0xbcc3c587cb0e96 0x1c9c34587f90ffa 0x97e1fa86030456 0x1b6424785b109a9) (w 0x207441b873717a6 0x180c433886b1446 0x814247876885e7 0x8165b5873701c6)) (q (w 0xb0c0a281b30315 0x20dc55687110db6 0x217442f88130ee6 0x1a2c5e98921040a) (w 0x1e3c3db89a30e4e 0x180c11583f5020a 0x1b642d78274820b 0x207442f88330e6e))) (q (q (w 0xbcc56181051042 0x1c9c301868b04be 0x177c2568bd2828b 0x21a44338813103a) (w 0x1c9c34584ab0e96 0x20dc698418b8b86 0x180c434886b1026 0x204c4198d308367)) (q (w 0x2b0c082881f103a 0x170c34581450366 0x3c2082c6030316 0x6542d040f180da) (w 0x1c2405a414593b2 0x6ce2e7825a816b 0x26e03783250135 0x27ea102c0490b01)))) (q (q (q (w 0x8ae44088d300fa 0x5a12dd00120f5 0x296a12fc3eb1ba2 0x156213ac3dd0966) (w 0x422428e42c38522 0x73e0e78f3a85e7 0x1c64219845f0dd1 0x7ec53643258652)) (q (w 0xa6c19a43eb8526 0x14cc297887a8537 0xfd63ed8980866b 0x2a2178c2f113c5) (w 0x6b222bc12b1ce6 0x177222fc033005e 0x3fc50381170226 0x169c12f40ff87ba))) (q (q (w 0x7ec704425f897a 0x47c53686750342 0x123e14c838b0b9a 0x23a2255c6911345) (w 0x257c3968ea11802 0xf1c02d8de6895b 0x1bda02dc3171472 0x12ce30d86ab0296)) (q (w 0x2e42198c6290661 0x135c23444bd8632 0x86c0ef44d78866 0x3f0416541dd83ba) (w 0x38e421781dd0326 0x4c18c84d7004a 0x86e2248b6c83bf 0xb2e18c8fc105b5)))))))) (q (q (q (q (q (q (w 0x145a097c32b025d 0x4c6eb44d78e0a 0x6841d5908889eb 0x2e45028bd88a13) (w 0x1bc050839f15e6 0x43407780250dca 0x2994717450f8b6a 0x14144ec850f1de6)) (q (w 0x16d408684a30a26 0x89401289e10942 0x66c77e410d81de 0x4ba251c3130186) (w 0xc84455412f80da 0x239455788988a1f 0x71c4da89a68a5f 0x25f229ec849108e))) (q (q (w 0x8147a543d787ae 0x1536074810e840b 0x154601783e10355 0x103a22fc45f0ec1) (w 0xf7433e440f8fce 0x69612281a48ab7 0x91654a823b1345 0xccc1c58dc3191d)) (q (w 0x1c4c315860112be 0xcce03b8c130e2e 0x255423181cf11a9 0x304c38b82e1149e) (w 0x1c4c31583331142 0x22fc0c282288abb 0x257c2ae88a511b2 0x293c604895506f6)))) (q (q (q (w 0x18ac38b82e10666 0x13b403b84ad0e26 0x2c42114c6251826 0x23046198185050a) (w 0x8a44b588a711b6 0x30244aa860112be 0x1c5c1708333149e 0x304c03b87130c56)) (q (w 0x2dc481342298c4a 0x1dc4af83330452 0x13c450d8ac68453 0x12b439f80dd0cbe) (w 0x3d64344860109da 0x257c3898c130c6e 0x6e4476433380ee 0x18ac31289030666))) (q (q (w 0x1dc4af8a0f0e26 0x177c20b863a8667 0x163c409881d0302 0x62c5b288351066) (w 0x197c7c889550db6 0x3d6445d83330e7e 0x24e44af86370d12 0x1dc60984ed095a)) (q (w 0x294c389862b0c02 0x300429f4181941e 0x18ac38b807712be 0x8a45078a530e26) (w 0x8a40c089568317 0x257431289590316 0x606389862b1142 0xcbc4ac83bd1085))))) (q (q (q (q (w 0x18ac0c0809314fe 0x189460987130e2e 0x60603b895f12ba 0x255c32f86d516c9) (w 0x257c600873f127a 0x3e4445d818900ee 0x256453f895f1f36 0x189438986011a2e)) (q (w 0x3eb438b832f00ee 0x16a0c0c95d0302 0x394a02dc93d070a 0x26ec02e8a39099a) (w 0x14b202ece17062e 0x2b940ae41899756 0x35405d418b86f6 0x3fc4dd403b8076))) (q (q (w 0x8a6550890281ff 0x25ca199c2e5112d 0x29d4352877b12a2 0xd7e2f3835e877b) (w 0x337220bcb5903f6 0x1f043c586df0cce 0xee41db860711be 0x9742cb895508a2)) (q (w 0x285442f88371142 0x240c4ac8d1f10ae 0xd3e522834e895b 0xd0e2b687330685) (w 0x19541ad8e671821 0x1a142e6846b0166 0x62c2a985550756 0x1fd42c58d7d1b42)))) (q (q (q (w 0x151c7a18857142a 0x24e42b684f30e66 0x1dc4af850d00f2 0x24e41a18299180a) (w 0x1434525834f00f2 0x301403b895f0e66 0xd0c25688ba8687 0x15b422a85470b5a)) (q (w 0x292c1a780791272 0x1dc4af87330a1a 0x14b46078189180a 0x6243a888c88313) (w 0x14346028077069e 0x2aa448143438e66 0x220c602807712be 0xd0c47684751756))) (q (q (w 0x22ec60280770312 0x14346028077069e 0x6268548a4b0e66 0x2be0958089015d) (w 0xd0e32b8e710de9 0x246201cc039058d 0x8de2e885cf046e 0x24a21a7c52316f5)) (q (w 0x1f043c544ad8312 0x13bc28b44ed952a 0xed42d4822f00aa 0x39e0738f66845f) (w 0xa8c0738a4b07cd 0x37c5d3885d1026 0x74a073c07712be 0x14c03b895f0daa)))))) (q (q (q (q (q (w 0x215c50a80e703d6 0x257c39980df174e 0x8bc4af40e780ee 0xc9c2b941d380ee) (w 0xf9e5eb8c470a06 0x23b447b816310cd 0x1a2c51544f38e3e 0x197c4ac8abf0aca)) (q (w 0x288c292873900f6 0x21a443387e91026 0x10fc38f82a30e66 0xdb414c893909f2) (w 0xf9c49c86d509e6 0x235418d87190c02 0x39c1ba891703a6 0x12b40f5807712be))) (q (q (w 0x254228874c86db 0x2eac46a8883076a 0x1c7c0f5836d1ba2 0x25603b895f06ea) (w 0x8c21b6c04709ad 0xd41a281f30cbe 0xeac1ed802520d2 0xc9c8218a310866)) (q (w 0xdb41d385170a26 0xdd415187330afe 0xa644a7807712be 0x299a118cb0d1932) (w 0x28c41ed8035026e 0xe9c28b80652086 0x4de14c82a30e66 0x245c3188df51f55)))) (q (q (q (w 0x2c341b68137068b 0x39c14c894f1932 0x257c04a81b911da 0xd1209bc077095a) (w 0x6e447681370462 0x39c03b895f012a 0x30445644137895a 0x27642b281fb1cce)) (q (w 0x1ccc09b87050a06 0x6e447684ad0546 0x39c03b895f012a 0x25411788d4812b) (w 0x25603b895f095a 0x4de25681d311a9 0x58c43386d51965 0x253c60b82e682c7))) (q (q (w 0x3942db41d38532 0x2e1c37186eb0562 0x1c144ec856503f6 0x23b414c894f03a6) (w 0x1c4c09b83e702c6 0xa8c39980951496 0x39c256807712be 0x12a204ac90312aa)) (q (w 0x39e0fd8b591736 0x2ea09bc57902a5 0x145a05dcbd50516 0xec05d415384aa) (w 0x1e3c3d084ff0aaa 0xee411d8375048a 0x215c3fa871f0e9e 0x318c580403b9a3e))))) (q (w 0x2ee18584e509be 0x58e0ef83870069 0x26627390170131 0x421a0e9c12307fd) (w 0x3dc1ff422f86f2 0x1b4c07580f787f2 0x1d7 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229256563482677),(1,959382182841122972),(2,981874339568910491),(3,981891931754954907),(5,7527145383217088184475),(7,7859231816389833957545),(14,4612231011160864235561),(19,1013430326775767194),(20,13503521126143666995231),(22,222656339492894),(27,13020446739),(28,93694038668630720082255891),(29,34894767858752217622309179591960932381681596514332),(31,7748633174526719900415395639951400),(32,15385706023608358756405),(33,1058472919313989790),(34,524942193923226597285644402839),(35,106663500800149),(36,2089179),(37,116011497177237),(38,77078356133926475786576055),(39,92369178075176),(40,116011497177243),(41,136904902926505),(43,1044962122311393471),(44,7859218305040860487833),(45,1139547607875936439),(46,1148554807130677431),(47,1315105519970877477),(49,4868365159487937339417254643966105),(50,959373384130699413),(51,129758010237125),(52,8744797139563191902377),(53,905329640121639065),(57,7527140881267735019690),(58,139104932937947),(59,17114800353),(60,136903896236219),(63,13909390027611965939753),(66,14020579407059661627483),(67,596756921559801500884354351273),(69,873798943896756375),(70,89620802109591),(72,100066498166935),(74,9187514500329595969589),(75,117111478739123),(76,9408924974859540832449),(77,117110136447129),(78,9335133493863348912308),(79,855784546662342809),(83,792339659780599829398416752696),(85,77077322904560574974550169),(86,8301994210402994823321),(87,8301863596116719902856),(90,959382731254735001),(91,140203907621051),(92,140203706294459),(93,8892344068356080853173),(94,959366238378991769),(95,8670884048183659585691),(96,120410818961567),(97,1040442027123564713),(98,9408920470160737034395),(99,8560329685081529950377),(100,1049465171914481850),(102,122608902586519),(103,72846488535426225875116201),(104,1148547663124029642),(107,7708172341677884655314751455977554),(108,1067470223769428123),(110,1139547610023633083),(111,15704498285),(114,1058448727709327517),(115,5111751598851199193895655699808419),(117,7951496880412847521809884244312120),(120,7859159740101682217113),(122,314474552858421209752603992137),(123,11806208974138999439391),(124,314470926191660845255132454953),(125,8301940162809486975129),(126,9408924968810616201385),(127,9408961006405674295479),(128,15385066499264851099698),(129,945879886451073128450752921631),(130,38388007003780588252258407),(132,631422266081186361973753061528),(134,631425893338404683459818135701),(135,119857237680279),(143,8707921675711229157559),(144,628946084140271246017618624678),(147,7859231815839272812713),(148,7822369847941442863256),(151,7859218305039585222809),(155,7748449979048348620404822249521246),(156,12483289211),(157,9187537021625932636329),(159,459390804176461861),(160,17114800224),(161,76773873942032803291283615),(162,8560329698827304501417),(163,140203236532414),(165,9408924972109620912303),(167,1044962122311000235),(169,5111694646052646454110896109535384),(171,130303403532450),(173,103915862737067),(174,1711496509650845788),(177,4888635183040997298467126692249753),(179,9408906936818175680672),(185,1044962122311393487),(186,9371999915327724838936),(192,16711950460),(193,14020097521898593099821),(195,72846340961487381234901150),(196,16711131221),(197,616566683746944507026657230940),(199,36573843236356631646584852),(200,68311208678732970272776350),(203,9408708772937214582953),(206,1148518522038804630),(207,8892375605648972603550),(209,13422764117),(210,100067035119783),(212,1121499123834806441),(213,70729171052474814881349786),(214,123160269275294),(216,435612607472192712366031549903601534386215),(217,8523341629039725543619),(220,1080956278068961333),(222,1013431975908991127),(223,596757225156414555084433989785),(224,8560329698827103183043),(225,8781690634857772032165),(226,574472489105044779997573963912),(227,15385134053259261534258),(228,1720444883556589615),(229,7121289991998116544671),(230,1058449279075770522),(231,279806791444479166608707043369),(232,9335110964320541302937),(233,53174961403066621398457646538876485656),(234,4686036005156035502171),(236,1720444884228038747),(238,8560118007651766681736),(239,574468561166168297214259200153),(240,14295793843),(242,40047821170884084532438915312965214376),(244,38387859393794252613476408),(245,16712081577),(246,1080992561953177711),(250,616563963110835395556502028437),(251,1058459173606678686),(257,1139527817807528089),(258,1835103),(259,1085491218744877209),(260,1044962122311262374),(261,10625756950164750401559),(262,126941897095516477280682037),(264,13873032523899659558968),(265,136904701190297),(266,123160269275287),(267,56221729135171342276321428),(268,76473413397076571185283232),(269,8892375605649040023688),(276,14020390255875379134517),(277,767590531287203668074137903200),(278,14093884496544566485039),(279,96718677674059264596246557),(282,4021836106215918444572),(283,69823841733316148160954521),(284,933443363427695248238396645406),(285,1720444884831944751),(287,4706088541220902511881684694409369),(289,1148541612991111345),(293,42207694957195735695284647328931528874),(294,628946084140271246017618886854),(295,905329640121507961),(296,8781505959233354866731),(298,623979815249778180857485525141),(299,72846562344924368483131548),(301,71333560175305834697695396),(303,9187518980838674210968),(304,14020088513048997175325),(306,963232807665821543664447922222),(307,29017651170518961222033452),(308,1148550411903049921),(309,1013422629590671513),(311,8892393616748611903657),(314,77075957818478072257888408),(317,77077876451004021785034905),(318,1080969476504428716),(320,126457259802721),(321,1148544913673560254),(330,1144028117692047546),(331,8523323609692205654185),(333,828762947891519640),(334,824257148703932567),(336,13355938164705535279146),(340,1058472919515340958),(342,136904768299161),(343,136353670447162),(344,71939757254721205347827882),(345,4686036005155095937084),(349,69822882502625414641688712),(353,959370087005331609),(357,58639654561374146215035033),(358,129207314702514),(359,9408767320282461782182),(366,9408708773487305867414),(374,93700237387201062685048934),(376,93695551328666362029875225),(377,64382531873940444158410905),(378,100065759666233),(379,1148550411903049911),(381,1148547113099731137),(382,8634112161074939969691),(386,123153691680859),(402,75263491489317905539367065),(403,1058466323251028151),(408,596755108429326495972593049753),(409,7084306364230063808565),(410,13423018081),(412,8301940162808614428822),(417,4888650045274046758087782221332648),(422,569503197567934264988563898424),(423,8560329705973593211079),(431,539799590273130441112164786332),(436,61149356163836466439704809020683288682),(437,8744675526429528965293),(438,1022434226421907611),(440,14316384837784073576507),(441,11363487112521276825641),(445,136905305702511),(448,8744625990132565426349),(453,16980074677),(457,869294245160394905),(459,139101912703165),(460,1835160),(461,109962438311976),(464,1144019870952112191),(465,93701122785877303921459262),(467,1058448729051619482),(468,14094177263506634522715),(471,2609500284231169988666708005914156046460837938),(473,75264155626139508274430105),(478,77077913389545208512200886),(480,945879886451073128450752921647),(481,1751970081485447198),(482,23576414949485369715179550),(484,136352864542825),(490,16711123056),(491,9408708769088319774873),(495,36875853469946291543253017),(497,114852565098909483112603739),(498,4543799548087868905710423341006910),(500,1085498917742534847),(501,8670987645269814190251),(504,16711688361),(506,15532730499655470080025),(507,123155503644745),(513,918837140468826260),(514,9187491980683265974463),(515,115461271246303534890565694),(516,136902151217313),(517,71939757254718455763452074),(519,594269556538370445468782362784),(520,1067459227310989472),(522,116561655562324),(523,71032435529555147608055964),(524,16980582512),(530,1062978718837366954),(531,38388006751550968015790118),(532,1058458074095050908),(533,846779546430947482),(534,909835989534924979),(539,574474001110883039772300050585),(540,139652943790255),(541,1144028117692047542),(544,1612349146718330947),(549,309521886043763423784488026186),(552,139654083764327),(553,71032730740510171787002023),(555,68009235419694051460546696),(557,1747465382212231196),(558,37783433282878050377572372),(559,1148548761897124015),(560,69520392788800026073931929),(561,12215287859),(562,14094456518576549871798),(566,5111756551216446610158013136617644),(568,132506252320928),(570,1144046259231064117),(571,96722921015237595484061756),(573,8671010170415783207082),(574,8634062623129380282530),(581,70126183976784384207691929),(583,76473229100788563251224744),(590,1053962723623600280),(593,70126220951334575603638441),(594,7600905337914900496554),(596,8707921668563799457955),(597,14462819373070820950046),(598,16711843965),(599,1715938534814867506),(601,77077913371522014513725608),(603,824256599485063327),(604,1085491219013312665),(606,7416415369282519769236),(617,111225344864155832655814697),(619,15235457172),(620,8892375605648435757214),(625,58035080741394615225794615),(628,1071985917353828522),(630,963232807665821541465424666670),(632,14631469139),(634,574474001110883036473429614745),(635,631420149132809441467375648930),(640,3137883),(643,4686036005154961711164),(644,69822218392806166673662015),(645,314474551308705530535108558884),(647,7859182273494592553113),(650,7416352313939464470676),(657,1044962122311262411),(659,115461271264297046370148446),(660,38388006900180751506399285),(663,7464421968194166824600753199186017),(670,7646770509079462896428165062123570),(672,14228070425),(673,13422764129),(674,42207857223902019972106924731932197027),(678,119859452272791),(680,77077654918930103683768474),(684,7859159752747676745881),(685,9408911463508352622755),(687,309521885453314471244692078628),(697,8080619770170916159637),(700,115461086585174478713471070),(701,616563659809334222686961025174),(706,31133455745708161044389913),(707,71335294344911141041881258),(708,139103993036973),(712,589330491430631061169829544090),(719,1693479915003781176),(721,139653010940122),(722,117111747322004),(729,623994324130717185556929380549),(749,72846488553457668425375913),(750,616563659809352239834249511062),(753,117112082866371),(755,981889733067243675),(756,959367338091905177),(757,140202833862830),(764,8892389116447317893286),(772,71939757254711858424995998),(773,1067470223769436315),(775,37783396483969893850898487),(777,1148541612991111342),(778,1693419985244192809),(786,16980582641),(793,959382182371279001),(799,1697989016618508348),(800,69823066997088299727077529),(806,131406673731742),(807,72241988714110318246510746),(808,855786745685713044),(822,8855513644349823647967),(828,16980517057),(829,138554573168874),(830,1071985916682657955),(835,309521886523423805695465054264),(839,309521886523423805145373671453),(847,14093884496543895527471),(848,117110136315994),(851,9408920470160737566910),(855,123159531028601),(865,117112082817176),(868,1720444882751332411),(874,14630772831),(882,123709018349721),(883,1085497267535339696),(897,8523418196279563821224),(906,9408920465211190214816),(910,136904768495769),(912,126457259958377),(918,1917051),(919,15704998011),(928,1148541065248620702),(937,945862360605672387875353509982),(943,1148548761964232878),(946,130306423800013),(948,216059135492124),(949,218257487577106),(951,220457182003228),(953,3449209),(954,3481897),(955,3547457),(956,16980517020),(957,1148531717319377078),(959,213310356422684),(960,2878034374362090684444),(961,217708402933788),(964,1909593318791725106),(965,213860246470686),(966,11363487116369768685587),(969,1896082519909613618),(971,2367765),(977,29017651170518961221894172),(982,8670969634171584471212),(983,3219749),(984,17046429787),(989,1085496718383702182),(995,167680758104094),(999,3416373),(1000,3449141),(1002,11437233557518980341782),(1005,3449143),(1007,105565331071033),(1008,1245305),(1009,3416379),(1012,3449175),(1018,3383643),(1024,14093884496543291547703),(1025,3416411),(1026,1878068121400131634),(1027,3219821),(1029,13020618931),(1030,136355549610089),(1033,3449191),(1034,3481959),(1037,136350717059177),(1038,3416427),(1040,3481963),(1042,1071985919098699949),(1045,3187055),(1046,864791195288797241),(1047,7748194942241286634894014892326942),(1048,1148550411231699127),(1051,3481969),(1052,96718677764131257345040425),(1053,136904701452472),(1054,16711999657),(1055,6789217068525479542932),(1056,1040456322788008085),(1061,37783433413506082359967800),(1062,76171182144862937689981130),(1065,139654084771951),(1066,136355549347945),(1068,1044962121035882659),(1069,886435798775182818832452173879),(1074,76171182144862936817508547),(1090,8892402627248079364297),(1098,8523251547150365376687),(1108,337599988720112856326614842418943753019496),(1112,15533194443543337681064),(1118,4868347812307238553694265598763058),(1122,109959283810407),(1124,1144046259231162536),(1126,9408879919618994905257),(1127,39881586526911228533079431908589977650),(1135,111225344864161881983033385),(1144,113811936993429),(1147,945858734049574475071367364702),(1149,1148547112696815799),(1150,9298113881829974696000),(1158,115460459418404416086032494),(1167,105564391546937),(1185,9187564021782884548760),(1190,7261696920056801952941164018335840),(1191,129206912049330),(1201,1080992568865448047),(1207,864795044787560597),(1212,15503982804),(1215,140203907621047),(1218,1835129),(1219,136355549855849),(1220,14094177263506634522718),(1222,571996610686721521227194974366),(1224,864791195288543289),(1225,1058450378587398298),(1226,886435797668234036681680674856),(1227,846779545894019226),(1228,999919527021469858),(1229,1693419987928932408),(1230,1071986469458452675),(1231,3121461),(1232,8781690634857973596329),(1233,215509513912350),(1234,7158165462447820128407),(1236,567642500436749982214277302694852273037362),(1237,14020088513050138124341),(1240,139104127639708),(1241,34156213174254881469112393),(1242,3383607),(1244,112163139592373),(1245,140202632241335),(1247,11363739320698083385380),(1250,140203773485214),(1251,8523224525002509721750),(1252,8781708649255677542556),(1253,1835208),(1254,13020651699),(1255,140203236532417),(1256,139101912670395),(1257,1139541013624758459),(1258,8892402629447505428653),(1259,14698569890),(1260,14295916706),(1261,129208120131762),(1263,130307229065376),(1264,139103322087584),(1265,93695551328666912121307177),(1266,11437260579666835947545),(1269,126457259958374),(1271,140201558532283),(1274,70124486763725866201800840),(1275,7010605019008228155546),(1276,113262651236539),(1278,139104395894994),(1279,132507192058014),(1280,1121523314097201315),(1281,1071985917487964323),(1285,115461234181657714601484410),(1286,16711606441),(1287,16711688375),(1288,77078356174458872433213630),(1289,36574175502958530512158776),(1290,3383679),(1291,38387896323314496458965048),(1292,38387896323316145659035704),(1294,122060489269402),(1295,8892199941622327484576),(1296,869299193969549462),(1297,3416445),(1299,37783433413503882531143736),(1300,140203907670206),(1302,119997325042002836714872873),(1303,117112082899139),(1304,623979815249778180857485541525),(1305,115763502674168004985684028),(1306,1121500773102297238),(1307,1720444884832100431),(1310,1711471770773463148),(1311,70126220802706440843501704),(1313,9371950397727291392174),(1314,136902688022697),(1315,116556621914203),(1316,117112082899145),(1317,16712081609),(1318,139104396091548),(1319,16711688373),(1320,160950945671164982053787009060),(1321,16711606453),(1322,16712081639),(1324,8301904132363267735705),(1326,1711498159052529724),(1327,9408924968810616053929),(1328,945858734049574472872344109150),(1330,16980123829),(1332,8892371085554523357342),(1334,124259109585058),(1335,16980517045),(1338,140203907703006),(1339,8744770113567313854616),(1341,1071984267951423590),(1342,127008827957397),(1343,16711590041),(1346,140203504967863),(1347,9372026984762365821119),(1348,8892344059559786389657),(1349,14093884496544566616111),(1350,9187519003380810162329),(1351,140202632290487),(1352,1720444884831707167),(1353,8892375605649106927791),(1354,14093884496543090221087),(1355,1080994218401947820),(1356,7121298996998348071081),(1357,1085495069048692899),(1359,17046675579),(1360,14020088513049064382517),(1361,11806208973589176557600),(1362,11437274093764252966934),(1368,11437274092115052650518),(1369,37782916652443498103365680),(1374,1071983718196240547),(1376,8781695141208057634979),(1377,1720444884228071518),(1378,1135019818925662394),(1381,6003873048565644573454822088712200),(1382,8670987645269411512482),(1383,126941897095547263807578165),(1385,94001066862531317574090846),(1386,2089050),(1387,1032282),(1388,108202919607636519910039593),(1389,8892402629997193863337),(1390,1144046262788341919),(1395,945879886451073164184880848927),(1396,1032561983153073371042615279634),(1397,7859141737248246145160),(1398,855787295844245658),(1399,11476992165),(1400,70126220951325229083672742),(1401,8301994212603360493704),(1403,1013424278253830296),(1404,8781695141208057520291),(1405,2072749),(1406,124258908389563),(1407,8301994186211859808392),(1409,7600927854263769931926),(1411,93698466445658612862214182),(1412,309521885453336992541498056726),(1414,124258908332215),(1415,8892402623947866644649),(1419,1139543212782231701),(1420,128656686538949),(1422,102266796671027),(1423,140201558532279),(1424,7084401006900703273116),(1426,9408924972659376513193),(1429,11437274092115052650534),(1430,11437445232199628939305),(1431,8633941019887496151101),(1432,8892344063958369771673),(1433,9371950397727291424942),(1435,7674750865952830988453),(1436,1076488965346123938),(1437,72846488539946319787458718),(1438,136904701305001),(1439,131957302050973),(1440,1040435979809480854),(1441,115459500160690985425125470),(1444,8523251547150365376681),(1445,1085496718316200105),(1446,8892402627797768020144),(1450,71637414930178279128506504),(1452,1058450378654703779),(1453,1720444883825385566),(1456,1711436585126076507),(1457,1835033),(1459,855787295844130979),(1460,9408681751889541669027),(1463,140203504943297),(1464,16980123835),(1468,7158192487895150117023),(1470,139103993036956),(1473,14020088513049399828509),(1475,132507057873052),(1476,132507192090782),(1483,8892199941622730186912),(1485,1135019818925662388),(1486,8670956120073295003800),(1487,1040437629345521833),(1490,1720444885033402430),(1491,14020097521898660306997),(1493,136902687924377),(1497,7859249834636969795720),(1498,123159933067357),(1501,8634080632029593223327),(1507,8707921675710759395486),(1508,1058466322848170138),(1515,14698586308),(1516,126458804101314),(1517,8338932739496235008195),(1518,139653682085999),(1522,8892402629447102578844),(1523,8892402629444485013660),(1526,819747501359702073),(1527,7859182271295569412253),(1528,96718677547955176495046704),(1531,139653010899039),(1532,14094177263506634293307),(1533,13872771297529086025832),(1534,105565599555647),(1535,864790095776915513),(1536,16980467899),(1537,1085491218744877215),(1540,16980467905),(1541,1835220),(1543,16711688345),(1544,9298226471827102138524),(1545,16711999689),(1547,16711606425),(1548,11437553315291949621270),(1549,1062977619862659282),(1551,111225861386504544165683241),(1552,1245281),(1553,16711942337),(1554,16710549528),(1557,1445725306756800571),(1561,108203546810446375008264233),(1564,1638521),(1565,8744675526429528965284),(1568,815249400968618132),(1569,109962438058089),(1570,855786745484386458),(1571,14698586260),(1573,128657827389637),(1574,164382223220766),(1575,8744603470484557111450),(1579,756688303973269527),(1580,105561639608375),(1582,131957099847791),(1585,113262651236535),(1586,102266125508775),(1590,132506252288160),(1591,767590531287203668070379274278),(1594,4132561623149539852316),(1597,8560325192478562525320),(1600,139101442908347),(1601,869297544701878422),(1602,1720444884227678255),(1603,98966449619093),(1604,103915929796773),(1610,131407411994782),(1612,129206710657187),(1615,1040456322787778709),(1618,842274297670394025),(1619,92367097372725),(1620,1053954476615459010),(1621,11364045560524539576340),(1624,72544109475046431921832072),(1625,1720444882952659003),(1628,1638497),(1632,16711614569),(1633,1144037464950333535),(1634,767580859659038056000489144342),(1636,4612100382032457539620),(1637,16980156603),(1639,8707921672961711882405),(1640,13624737989),(1641,117112082882760),(1643,14020088513050473570349),(1645,2031816),(1648,116561118437440),(1649,123709957873817),(1651,13624737991),(1654,109964048670784),(1656,1736825),(1657,29017208394613598349262876),(1661,115154685747236362636640330),(1662,13909417057456738754619),(1663,139101912670389),(1665,138554371817629),(1668,120410819125402),(1674,732891939128536614101915607076),(1675,16711491737),(1678,8228103644170304176287),(1681,1062978720179380399),(1682,869295345141883030),(1684,1148547113099509926),(1685,1720506457818644542),(1686,14093884496544566878287),(1691,36876702078740270359707698),(1697,309521886043610281603397730324),(1699,136904701313193),(1701,1720444884228071486),(1702,1396151622304178207),(1703,1148548761762881719),(1707,9372022455321329320094),(1708,71335294362929935181734050),(1716,68009198652322638539915417),(1723,945858734197148425462020522078),(1726,210015244476478),(1727,140203705983159),(1730,1720444883825385534),(1731,1720444884832018511),(1733,8892402627248079167657),(1734,1720444884228071515),(1735,10403119255),(1736,140203505017022),(1738,1071985919434211494),(1739,75262569062031781549850772),(1740,869299193499590805),(1741,102266259726501),(1743,119860593516741),(1744,210015244632155),(1745,130305551278274),(1748,767592343199653063989620260905),(1750,8264898011888731611232),(1752,8043739782374401204373),(1755,13020602547),(1760,132506252460233),(1761,16980467893),(1762,16980517051),(1763,112162871140533),(1765,8707921672961711890595),(1766,954870333856481429),(1767,959372836052836505),(1768,136902688039081),(1770,23576045938032805247467550),(1772,117112082702489),(1773,15347970323293260890137),(1776,124808261599429),(1780,11806407135271785529389),(1782,1711436585125814331),(1783,8523265061247782371497),(1786,136904768413849),(1790,7748821399743546596121815091208248),(1792,113945870734172119932272669),(1793,16980517099),(1794,117112082858165),(1797,11806407135271382786080),(1799,878300893853974677),(1801,117111680204948),(1803,140203706032315),(1805,855785096552456355),(1806,7859159751647963676825),(1807,8781713157805590405283),(1809,1711473424000327788),(1810,11437553318590417379366),(1811,1711436585125765173),(1814,878304192523108507),(1815,810737553594581141),(1816,1148520721666203814),(1817,1720444884228071521),(1819,11437553315291949621286),(1821,1062978718233223331),(1822,131405465313438),(1825,574474002033287802400930152614),(1826,8855509136350269907053),(1830,72846340749794557503545480),(1842,68623971425746554798507030023783464990),(1843,138554573168797),(1844,4686036004055584088123),(1850,123159329726664),(1853,1711498163415105661),(1854,140201558548671),(1855,1080995317913796767),(1859,16040845503),(1863,107212988154007),(1866,932356736383549611),(1869,98966247841844),(1870,71335294344902343740719266),(1872,139654889947259),(1874,9187518994583979081924),(1876,1067454278904684692),(1878,1067470223769706644),(1879,1067477920552427668),(1880,77076621914775524683792534),(1882,55617340003330373889319048),(1884,14295654548),(1888,1085494517682479270),(1891,126455112474729),(1893,864793395117137981),(1898,5030565002197725974164590453653668),(1901,112163139592379),(1907,127007687401635),(1908,8781708641010212880551),(1909,1878069771338784859),(1915,1040435979809628329),(1917,1085497266528575663),(1921,8523265057399156056214),(1924,140203706294479),(1928,628944875251318076495273345175),(1931,96718530190178667869995049),(1934,8892344075503443386521),(1938,123708817055904),(1940,12215083159),(1941,842270998262964375),(1942,29017651170518961557438492),(1947,124258908332213),(1949,13208377722364716572713),(1950,15033426015),(1951,128658296529007),(1953,14020390286112150470748),(1954,123159530414173),(1955,15034122392),(1956,76775940211555689762717816),(1959,918840439406518426),(1961,7859182273494592667801),(1963,16711606324),(1964,15705358435),(1966,9371999958208074203174),(1967,70730646814520908402647144),(1969,105565196886077),(1971,13208922725546103660648),(1973,75264303276668684913254568),(1977,1144037463138140328),(1980,1062978719843868847),(1984,986394983572717723),(1989,14020606488581078204476),(1990,138554573144173),(1992,105564391481393),(1993,63475763668198435427893396),(1994,9408879933363896836265),(1995,98966247645236),(1996,1736856),(2000,7121267470700773654676),(2002,986399382089195682),(2003,15704514683),(2004,131955623403632),(2005,1245257),(2006,1638552),(2007,1693419987324641335),(2010,128106930692293),(2011,959373385405841557),(2012,959382182371434658),(2013,100067638714425),(2014,106663500767381),(2016,873798943896707223),(2022,102264782921786),(2026,7527140876319328600212),(2028,14228717689),(2033,1711473424000327772),(2034,1891617409095147612),(2039,68010268572487762417467566),(2040,824258248953856148),(2044,105563922063512),(2050,117112082702493),(2052,9187347846801680384148),(2055,105565600006207),(2061,8633941019887630368831),(2063,72542633564371649588830312),(2069,120410819084442),(2070,8301904131263286288537),(2072,13423018105),(2073,96718529974004236287385648),(2074,1085480772847411358),(2078,122608030015637),(2079,1724948484660756540),(2081,959373384130732181),(2082,115461271264321231934931038),(2090,111228259710937055728861288),(2091,7859231816388424515733),(2092,1053962723623387284),(2093,1720477324451766382),(2094,1720514708115996782),(2096,140202833617055),(2097,7785381783651690504342),(2100,4686036004055584063548),(2105,50779053851881583403262005),(2110,940911205944674543591858061438),(2113,106663500800151),(2116,7010587004609114611861),(2118,76775644937549720843518073),(2119,116560715784250),(2121,13872816333525359730792),(2123,8670929096825860694165),(2124,1058463024514875573),(2125,8892402629995650212011),(2133,71032730672951778725888163),(2143,116560447348790),(2146,105561236906037),(2147,105565196853305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x276a118c741151d 0x189c15642458522 0x354258803a855b 0xa242aa85530566) (w 0x157c66482ab0e02 0x1ca4550899f06ea 0x24e428190988077 0x19422b40d58ad6)) (q (w 0x10dc0ca80350567 0x3ee20edc01303b6 0x10cc82b42e793b2 0xd164ec85130a2e) (w 0x1bca0dec1170379 0x131c71e43878d46 0xee632d865715ba 0xe8a16ac2d51c85))) (q (q (w 0x215c3ed8a150e9e 0xa7c85543a390ba 0xf6e06f89aa853f 0x1343ae86c10bd5) (w 0x58a05cca850172 0x1e2c1b841638c52 0x16400c4371990a 0x11c457589b9143e)) (q (w 0x27643b243e7826a 0xadc631816d0dce 0xa440938277081a 0x10fe4ec8516856f) (w 0xb9a15ac16d056a 0x386c258c9d9145e 0x11c42da82b70802 0x2ee14881270176)))) (q (q (q (w 0xd423c8e950015 0x2e0fc81f3017e 0x352a05fc2850781 0xa140d842b78756) (w 0xd820d8c375084e 0xa6425284278a9a 0xd040be825088e3 0xa341b38b2b17e2)) (q (w 0xd0606f8dec84a3 0x21243f183ad04a1 0x21443bb8847136a 0x27642f182e684a3) (w 0xe7e59f839e875b 0xd12259c4e70965 0x10d21a2c9d90bc6 0x84036851d03a2))) (q (q (w 0xb7408b8230898f 0x44c2a8423187a6 0x1396074800485bb 0x13ce5ac89930226) (w 0x13fe185829105ad 0x6ea296c28b0ed5 0xf401c41bb8c22 0xf62ea8e1e8073)) (q (w 0x38bc70785d714d9 0x1804389453f8a3a 0x20dc29789468a8f 0x97c7b3452f90d6) (w 0x21a4409895f0a5e 0x304c29f452f86f6 0x4ee09d848e8a7f 0x123e39981811395))))) (q (q (q (q (w 0x1062026c6250099 0x197c59f853f0a5e 0xa641c5873f1996 0x16c8228547182e) (w 0x2fdc312872d12be 0x1d43998181009a 0x14be21085128833 0x22921afc35f06b1)) (q (w 0x258446f83691ba2 0x78c31e890712d6 0x6043a3865f06be 0x1cb403a82990e66) (w 0x25720f1c62506f6 0x30040264369895a 0x1ccc0c08c0a809b 0x28a407f436986d2))) (q (q (w 0x2e9c45d40ff87ba 0x14fe6d088671446 0x399c4ec8c11082d 0x14fc0f6811f13b6) (w 0x24e41b482990e1a 0x37a20bc6cf0e66 0x15361b4865f023e 0x154650780951ead)) (q (w 0x2564481854d082d 0x399c4e4835e882f 0x7b408f83eb14da 0x1c0c66080f90d0a) (w 0x22844ac84170622 0x2cf452a89030a9a 0xa643868a0f0aa2 0x1ccc4af893906d2)))) (q (q (q (w 0x47e14c89da81f3 0x1ce445c83751201 0x305c61041ed96c2 0x228207cc0f9128e) (w 0xd7e1ea89550c0e 0x41541ea43759eba 0x155c235865d0d0a 0x200c41b81cd0166)) (q (w 0x219c435865f13a6 0xd7c1ba85790772 0x64c38584ef1986 0x5f40d0815902aa) (w 0x257c39483690532 0x16c31281811272 0x78a1bac0f912ba 0x16c3128747167e))) (q (q (w 0x10641b441e39eb2 0xfae07c895d07ab 0x17540e68c89053d 0x3e44ae838b07d6) (w 0x15e482243eb86ea 0xd2408782de882f 0xa7a1a4c299071e 0x78c33a85d502f6)) (q (w 0x219c40e838b0e8e 0xa7a0f1c86b106e 0xd241f5429f8baa 0x1ca4312841703c6) (w 0x3e44ae895f1272 0x16240bd41e386ea 0x78a0bdc29f1912 0x257c49c89470b06)))))) (q (q (q (q (q (w 0x123a0f1c0f90302 0x3e44ae81e31ba2 0x53c238906283c7 0x187c2a2820907b2) (w 0x174409d83750c4a 0x3e44ae81e31dce 0x3e40c089cb06d2 0x89c12d827e8277)) (q (w 0x10641c6867503e6 0x18946e88177068a 0xda414c805b0716 0xeac5198406829f) (w 0xe9c5be857b06c6 0x145c64390431f7a 0x18c46fa83d5129e 0x24e44af87290532))) (q (q (w 0x276402d838b0c4a 0x60409d814f06d2 0x16e50680f912ba 0x3e4441818116c5) (w 0x53e109825e81f3 0x3e40bbc9d90c65 0x4ec536805b0b9e 0x2eea02dc3690532)) (q (w 0x1afc32682151682 0x1d6c4dd804d1802 0x11da026c3dd00ee 0x37c4a38eeb0fde) (w 0x38c418e827506c6 0x257402e82990342 0x16c07f80771272 0x5542138b6681f3)))) (q (q (q (w 0x39fc08b8d4e8277 0x4ec718831d011a 0x16c07f83dd0532 0x3a40628004811b) (w 0xb7c0ce8b670bba 0xf7414c80f9011a 0x23602d804d01fe 0x28d416c831d02a5)) (q (w 0x276402683dd00ba 0x3e602d83690532 0x31140d58b3908bd 0x14bc84140ff86c2) (w 0x29b407c89d901fe 0x1dc1b48299011a 0x54a046c05b07ba 0x27640bb89db1ed6))) (q (q (w 0x253c02683dd00ba 0xda402d8299011a 0x39e60880e681f3 0x27140748f2b146a) (w 0x156c5ac899303f6 0xa64026808d01f2 0x13602d83dd00ba 0x27644a78fbd0a2d)) (q (w 0xc6c16c836916d2 0x16c1ee8299009a 0x7c07484f680bb 0x1740d5810f011b) (w 0xc6c0d48b6905b2 0xa6402d83dd009a 0x34246438516809b 0x140c06083d9006a))))) (q (q (q (q (w 0xc44026831d06d2 0x108428c405b8e2e 0x363c16f81591f02 0xc74188805b04aa) (w 0x140c3858717062e 0x13403a829906d2 0xc7402d825520b2 0x1d438b8311062e)) (q (w 0xc9c02683690532 0x6b2026c369009a 0x25445d405b8182 0x2bf42e6805b00bb) (w 0x10ec50e8567090e 0x30044ae8049009a 0x2f244fc405b8a06 0x371c23f902a81f3))) (q (q (w 0xfbc02d82470856 0x140c0608c9901f2 0x146a02dc04d0092 0x194c2158dc70936) (w 0x3fe4e28d5681f3 0x10ac32c8eaf1b8d 0x7cc1a38d96821f 0x45407c80ff021e)) (q (w 0x326479b90971f26 0x3e6149894f009a 0x154a087ca5d12b9 0x12642db8205176a) (w 0x200c0878e3b08d6 0x257c3a688671446 0x3a1c07f810b07c2 0x371c1c485910d0a)))) (q (q (q (w 0x13bc4ec81cd06c6 0xeac02680f90e0a 0x24e41c5895d0e46 0x12c84b40f980b6) (w 0x3e41bf9009039a 0x220a025c293129e 0xeac03288bb07be 0x23a07ccea11272)) (q (w 0x170407c8f93181e 0x276402589cd15fa 0xf3402d8c090796 0x251a047c04d11aa) (w 0x130432f81d5080a 0x197432d86851d0e 0x253c2e9848306a2 0x25744fc805b1272))) (q (q (w 0x23c1e6895f1812 0x3e602e895c811f 0xe8c2b582291d35 0x257c394820507ca) (w 0x257407c81771272 0x1704025805b0756 0x1344ec8afd0b9a 0x117448140f9811e)) (q (w 0x240c58488ba821f 0x276446a8f9300f6 0x4ee49c895d0e46 0x1940878e9b07c9) (w 0x170446a813b00aa 0x24e44ae872300ee 0x15ac0bb83e4821f 0x3e43918077021e))))))) (q (q (q (q (q (q (w 0x2bf42e08c0112ba 0x24e41d5804d139a 0x23c4ec804b00b6 0x253c20e81e081f3) (w 0x16dc0f6410f81f2 0x144c217843109d6 0x257c48688671446 0xc4085811907c2)) (q (w 0x1a1407f865f07d2 0x1c8c087865d0cb6 0x16c49c804d12ba 0x174c04789d90096) (w 0x300407c894f06a2 0x3e61f48e66811f 0x13403b843b0816 0x16c0fd85d50012))) (q (q (w 0x7344e9804b1822 0x41a44af410f811e 0x4ee4ae82050233 0x1aec1588a751ccd) (w 0x3044087813b13de 0x24025805b0756 0x197c1b181fb0baa 0x43e04781cd13a6)) (q (w 0x3a1c2dd81d5128d 0x257c4e484a10d0a 0xf341c18edb0802 0x197c4e9895d021e) (w 0x7340fd85d51272 0x5ea087c05b011e 0x8ac637821302fa 0x2cdc14f413b809a)))) (q (q (q (w 0x654310844d0e32 0x22420a9c0091402 0x67645988b509a6 0xa1471283330589) (w 0x5f42f98ea5033a 0x20dc09d815302f6 0x1d54434886b0fb6 0x1ca45fb89590d96)) (q (w 0x2e6c4af85b70c4a 0xd44fc89ef0216 0x126c24c86851d0e 0x38ec01e8f79084a) (w 0x7ec0e6810f0952 0x12c0478c990baa 0x13446a805b1272 0x3004733404b8756))) (q (q (w 0x102c158843b14ea 0x161c088804d01fe 0x253c2ea85e70042 0xd5464c850306a6) (w 0x219c2bc405b8096 0x16dc5fb85571006 0x280c158846b0976 0x17544a783550166)) (q (w 0x27e4072893909de 0x257c02585e706a6 0xf342818c091d42 0x302407c8c9900b6) (w 0x179c010858700b6 0xd5464c85d50a06 0x16e0258353129e 0x253c02384d714d9))))) (q (q (q (q (w 0x12c02d8353011f 0x12c33e843e8097 0x39620e851280b7 0x276438389cd0cba) (w 0xd8207cc04b0cfa 0x16c07c894f008e 0xb32023c04b0cfa 0x13146848fa506ae)) (q (w 0x7cc06087ad006a 0x19f404740f983f2 0x46c01a408f8096 0x168c09e80ff899e) (w 0x7e406e875b1812 0x127c047865301f2 0x3ef482185131bc2 0xd1422789d90a2e))) (q (q (w 0x253c0bb804703e6 0x12c33e8a6d0b9a 0x3fc79285a28217 0x42c5cd8e170812) (w 0x378424f8fbd089e 0xb9c2898517068a 0x1734329808f06b6 0x7cc4ec894f14da)) (q (w 0x19f402380f903f2 0x1bb4389408f8096 0x21944ce80251b32 0x144c28b8c090862) (w 0x12c33e81f313b2 0x3fe023808f139a 0x1c1c5f2806d1285 0x257c36a84e28217)))) (q (q (q (w 0x42c4328bdb0ec2 0x276402688d512ba 0x1c1c025867d01f2 0x3fc04789cd0526) (w 0x3004023864b0cbe 0x494078405b80b6 0x9460085b31286 0x134216842f0862)) (q (w 0x2734149870703e6 0x3fc04783570696 0x7e402d80350c96 0x27642894047808e) (w 0x11c20d804b0cfa 0x144a023c08f139a 0x19f44ec8047133a 0x11e04789cd0096))) (q (q (w 0x2bf202dc01f0c15 0x1b0a047c9cd0c9e 0x11c047851700da 0x39432d40f98096) (w 0x9207fc5d301cb 0x3e407f81f3145e 0x3e60258047011e 0x10c401280ef0a2d)) (q (w 0x19241ae82250a26 0x11c025808f01f2 0x1d4a02dc05b011f 0x1d7442b895f142a) (w 0x1c391811303da 0x304102895d1272 0x1ae427580350b7e 0x345c05186310d6e)))))) (q (q (q (q (q (w 0x13438b8713181e 0x383c02386850096 0x2e1c28b894f0526 0x10c4217805b1362) (w 0x16e289865f011e 0x392060c5010e95 0x253c1ab85d300b6 0xdb457e405b811e)) (q (w 0x16e64c808f00b6 0x264c5ac80e901cd 0x41c27985b8811f 0x140c5ac80e9000a) (w 0x12c02d89d91326 0x1474037839881cb 0x3a400280311b3e 0x140c0728e3b16b2))) (q (q (w 0x12c02d89d91326 0x251c06a855481cf 0x197c39c88570fea 0xd8c28284ef01ce) (w 0x24e439189930166 0x3944ae82050a06 0x12c02d89d916b2 0x11ac060855681ab)) (q (w 0x257c10287230d0a 0x197c81f85788183 0x39c0608e3a81cf 0x3540478b6f12be) (w 0x11c4ae8723040a 0xd8c279893909de 0x264c2818b590166 0x394025805b13b2)))) (q (q (q (w 0x12e60580479802 0x24a202dc38b1175 0x12c0c08189008e 0x6240c08978808f) (w 0xecc610404b9252 0x251c026883d0096 0x23c03b87b0811f 0x134408e85b68167)) (q (w 0x3067c886dd07fa 0x1ddc435883706f6 0xecc41683b510de 0x1cb40598d77107a) (w 0x1dc4af804d11aa 0x12c0478a4f14aa 0x35652a8959008e 0x48401a81a51a39))) (q (q (w 0x35421c805702e6 0xd8c1d685d11206 0x20f44ae861f0e72 0x35dc4338a230a96) (w 0x257c026872d0166 0x23c5278a5500ee 0x356023838b0096 0x36c400280211c25)) (q (w 0x20f45768113131a 0x12c52784391486 0x396026808f00ee 0x12c072884109ad) (w 0x219c511895d147a 0x257c026872d1aee 0x23c5278a5500ee 0x302072c0470716))))) (q (q (q (q (w 0x21bc3bb83b3105a 0xed406a854b01ca 0x35dc43588371206 0x293c1bd872d0166) (w 0x11c41e804b14aa 0x2354047807712be 0x23e52a8959009a 0x23c49c81f5188d)) (q (w 0xe2c149895d01be 0x932047c04b008e 0x16542e7841b00ce 0x3b9c4cc847d0cf6) (w 0x1dc023850317ae 0x12e0258a5501ba 0xdec607853f1205 0x29544af804b1272))) (q (q (w 0x11c04780770302 0x1c4c30f89171f56 0x140c60d871c8097 0x12c60989ca80cf) (w 0x257432f873e8097 0x12e023804b01be 0x23e49783e3124d 0x11c3968bdd0e99)) (q (w 0x3d9a059c7490096 0x12c7af88bb148a 0x26ac2a388691026 0xed405988671446) (w 0x1cb41f9804d11aa 0x11c06f40b3808e 0x4044ab40b38166 0x219c27c805b050a)))) (q (q (q (w 0x6041da8625080e 0x257403a89390096 0x2354023872d0166 0x12c4aa405b809a) (w 0x345c1cc405b80b6 0x118c17181cf1142 0xeac4ac89571176 0x13446a838b1422)) (q (w 0x1d603b804b008e 0x220c79d8bab1141 0x26cc5b18811122e 0x37c4a389591dd6) (w 0x13446a8f5912ae 0x2574023837b0096 0x1dc024893900ea 0x272a03ac05b12be))) (q (q (w 0x257c03b80751496 0x16e025895500b6 0x1a9a03acc4d03cd 0x2ce0258047079a) (w 0x1e4496808f1249 0x23e0c480470e5a 0x22ea060c05b1205 0x35602d8903149e)) (q (w 0x6040258c0f0129 0x292c46740dd81aa 0x1cb403c84f1082a 0x13446a8285008e) (w 0x6040c4804b01aa 0x1b54822407981ba 0x216c619899481cb 0x21a440a80e51496)))))))) (q (q (q (q (q (q (q (w 0x1cb47ac87930f12 0x13446a8285008e 0x1c4c300807712be 0x24e427c804b01aa) (w 0x1e424e804b12aa 0x37406a82a3008e 0x12c0c0809507e2 0xfc4481407981aa)) (q (w 0x2dc4060405b80b6 0x257c102818a812b 0x11c39680c10166 0x37603c809512ba) (w 0x1e0c164817f0ed5 0x13f427d888300fa 0x22843c9806705ca 0x23541428f590cf6))) (q (q (w 0x21a43ed805b009a 0x288c06a8cd7011e 0x257c102904510ce 0x12c03c80c10166) (w 0x2544ae80470e5a 0x3742ba856b1272 0x219c51180d51706 0x12c4af8205208a)) (q (w 0x30405980470e5a 0x19e03c809512ba 0x19c4a48dad1299 0x4114434881312b2) (w 0x11c39680b312be 0x30402d804b009a 0x2202033c079040a 0x292c60789150b0a)))) (q (q (q (w 0x25244a5889f0b86 0x354142804b008e 0x16c03c804d11aa 0x14cc03cc0c100ce) (w 0x12407a895e80fb 0x21ec2e1860d075e 0x292c607807d110e 0xa1402580470e5a)) (q (w 0x257402d804d11aa 0x30403380d5012a 0x292c140404780f2 0x1e4033804b008e) (w 0x292c607839a808f 0x304033805b008e 0x12e03b83bd008f 0x2322026c05d0301))) (q (q (w 0x1fc202dc077008e 0x228441c888307ea 0x23b40c0895f1206 0x16c18888d50652) (w 0x19e4ac8077008e 0x25541fc84511855 0xd9c1d888a104ba 0x240c02388ed12b2)) (q (w 0x1dc4af80671076 0xc9428e40678302 0x17a42ac806f0442 0xc0c46a88830522) (w 0x19c48188a105d6 0xc0c612405b80b6 0x19e48188a105d6 0x140c623857317ad))))) (q (q (q (q (w 0x29a02dc04700b6 0xec46be886f0eee 0x257c02d893906ce 0x11c476818100ee) (w 0x16e481895900ce 0x1f6c02089e510e5 0x24e46be886910ce 0x2e7401382a88083)) (q (w 0x140c6238053190e 0x2c7417080410426 0x351c10988d50742 0x11c476804d029e) (w 0x16c03b895f0302 0x1060378eb8804f 0x245c29b809b1105 0x9e02d8027148a))) (q (q (w 0x6040138a5500b9 0x36a462b8c18809b 0x11c47688d5051a 0x15fc06486d480a7) (w 0x14c3ed886917f2 0x13452983290742 0x7ac389871705c2 0x1dc4af802714aa)) (q (w 0x602013c04711da 0x251c013c027095a 0x16e0238f72809b 0x13202ec00110cd) (w 0x84c1d940679842 0x2a3203cc067182e 0x8da03ec079004e 0x1f47a3408f8e0e)))) (q (q (q (w 0x13203cc079004e 0x2b4c029407d9972 0x257c02383a1105a 0x81402388ed0e4a) (w 0x2cb443c4053804e 0x1f6c176804f0a66 0x2354026804711da 0x12449c856b1fca)) (q (w 0x134023895d00a6 0x29fc5228dc3009f 0x14e529807900fa 0x18941bd835f15b1) (w 0x20540278f590e66 0x14c03c89e30fba 0x11c47688d5051a 0x2284023900f105a))) (q (q (w 0x1e44aa8a53148a 0x13e53f804d066a 0x14e0268c170669 0x37c39e88b110b9) (w 0x1c4c31380530096 0x11c76588ed0e4a 0x24e42b58a4b009e 0x18944ae804d0092)) (q (w 0x12c027805a8097 0x1745fc4053804e 0x11c47682051d36 0x2834027804d004e) (w 0x12c4af8053055a 0x12e52a862512ba 0x19a029cc1300f9 0x41cc45d405b982e)))))) (q (q (q (q (q (w 0x23b4025895912aa 0x13c02d88d5008e 0x32e2025c0531206 0x9c5b188831756) (w 0x303c013c04d0096 0x22f44af404b9842 0x2c74197832d11da 0x1c5c18b80470646)) (q (w 0x304c0a080271496 0xb840008dda809b 0x21ec58e88b50776 0x293c4af88d50e2e) (w 0x1dc0c08a0f181e 0x23b4025804d122a 0xfda026c027008e 0x13e0268027181e))) (q (q (w 0xcb41dd8da90735 0x283c38b88d505c2 0xa1c22a8027181e 0x23b40c080010fb2) (w 0x13403b895f008e 0x14c6078f9680a7 0x12c0268027009e 0x11d403b8c228097)) (q (w 0x11e01380471176 0x12a026c40f0825 0x12c41e804714aa 0x11c5278026808f) (w 0x12454f895c804f 0x24e4391895c808f 0x2c32a4047808e 0x13941b0400b8cae)))) (q (q (q (w 0x22a44b6404b86b2 0x15b4425404f804e 0x9c42a8929009e 0xc3c6e68650809f) (w 0x13c4ae4053803e 0x256a027cf8d008e 0x320c00a8cb11fb2 0x17b4029804f0506)) (q (w 0xb746a786850d56 0x24e4011801f000e 0xb6417082df0092 0x9c1ee8b410532) (w 0x14e013895a809f 0x3a400382dd1375 0x107c02781ff06b2 0x2d040d589d900a2))) (q (q (w 0x13e14c83dd0092 0x17844b380851291 0x21244278a23102a 0x256c7ac859f1d8e) (w 0x44c05b8d4f0d0a 0x5540258361018a 0x12449c804f034e 0xb6417082df02fa)) (q (w 0x12e013829907ba 0x5640d385f10eb5 0xf7416f804b0e16 0xc641cc404b8532) (w 0x2dc14c83dd05b2 0xbf40468006809f 0x64c0d5804f018a 0x12416f804b0336))))) (q (q (q (q (w 0x14a003c3dd0532 0x2614029404b8fc2 0x45c2f5864c809f 0x1e0038d7f1376) (w 0x35fc758824908e1 0xcc1ee82990092 0x2572003c007005e 0xbc2024c94716c2)) (q (w 0x220c46a88a1051a 0x9c66d405191da 0x176314848a80b7 0x4c42f58b871df5) (w 0x1f8427385bf0b6a 0x19e013895b00b6 0x9442cf8a5f13d5 0x235c48288ef05de))) (q (q (w 0x1d7c023896512ce 0x2d344624077804e 0x167c7d7826d0c02 0x944476407985de) (w 0x1d7c02382ef00f2 0x2dc514807711aa 0xbdc1348e0300ce 0x380c4ae80530d4a)) (q (w 0x256c4c282691206 0xd3c2fa4067804e 0x1e6763909280ef 0x18ba03ec027130d) (w 0x9c31a4085804e 0x256013862c811b 0x230a053c0271115 0x9c46e40b3804e)))) (q (q (q (w 0x316013890a8183 0x3d22064c027066d 0x9c76a40d5804e 0x396013881a81bb) (w 0x2032073c0270791 0x9c15740f5804e 0x9e013885481f3 0x2d2207fc72b0e9d)) (q (w 0x30c15d81dd04fa 0x15a449c41018336 0x4047268a68820f 0x188c080410b8c46) (w 0x4c08541018026 0x2be00980af0336 0x312085cfbb00a5 0x83c02f410f99c2))) (q (q (w 0x30685f80c080bf 0x221208dc5cd08f5 0xc344fa41258d5a 0x4f61858b028277) (w 0x12920a0c02f0321 0x188c251414f8532 0x55630d821a82a7 0x2e20acc32107cd)) (q (w 0xf3c54c40b9816e 0x5fe311843682e7 0x4220c0c623037d 0xc3c19841099062) (w 0x62e3948a948313 0xb2a0a1c1cb0285 0xb4c16a41919016 0x69e3928686833b))))))) (q (q (q (q (q (q (w 0x21a0d4d01f00a5 0xa4405540879016 0x2ee18f80ba8157 0x112a0d5c72909d9) (w 0x1c9c13241bf8e46 0x43608687428397 0x2a8205fc2e9017d 0x2e0a0e7c733008e)) (q (w 0x24e20eac733008e 0x275c49c41dd8a06 0x78e23f893883c3 0x24e20f3c4871271) (w 0x165449c41eb890a 0x7ce2cc893883db 0x24e2065c0cb1271 0x3e0449c41f58902))) (q (q (w 0x7fe2b1893883f7 0x24e2102c5611271 0x152c24442098ace 0x162a58004841f) (w 0x2e2109c54b0b55 0x198408240b987ba 0x676168819c820b 0x1cfa005c03d0015)) (q (w 0xfc131410d821a 0x8560ee89fc807f 0x1bcc032845713fd 0x9cc0ed822302d6) (w 0x112400984e70382 0x5e40bf41db9662 0x45c066809104da 0x2bfc03684bd0b6e)))) (q (q (q (w 0x10cc0ed80250262 0x2cc4009809b08d2 0x14e427388790123 0x5e6062810f130a) (w 0x94340839d018d 0xc345a580cf1d52 0x1b6c24a86de82ff 0x17440d08af083b7)) (q (w 0x5fc33b8ac48437 0x269415c83d9019e 0x4542e78a7d006a 0xb6c16b8ec1033a) (w 0x33e30d82910436 0xc0447680011119 0x206040823882ff 0x23a0b3c1670bd5))) (q (q (w 0xa441878fc1138e 0x13a113c5d10b9e 0x3c244c24147828e 0x51c0298b1f0d7e) (w 0x2c6447881fe828f 0x40f410442299896 0x8cc03a422b840a 0x8ce2bf81fe80eb)) (q (w 0x16ea11bc4231951 0x27fa11cc4df03da 0x132c63d4247825a 0x18a413c424d88ce) (w 0x139c37a86ef043a 0x9560fd81fe84a3 0x8fa12dc6331f59 0x9dc01984dd1676))))) (q (q (q (q (w 0x15fc293423f8c52 0x98e0f6820484bf 0x7ac32a426583d6 0x9c4112902c84d3) (w 0x9ce0f081fe84e3 0x4d413889df0cfd 0xd40fb811a84e3 0x4c3148b548237)) (q (w 0x604018823e83ef 0x8fe2bf82048303 0x9a62e686b704d1 0x2de213ac6930955) (w 0x78c4fc80351db6 0xf432a81eb03ce 0x46a13ecd230b9a 0x3a7410482050226))) (q (q (w 0xe5a08dc26903c6 0x9fe3a286e509c2 0x1952140c5d115f1 0x3d4a141c1e70ba6) (w 0x8ac15f40418082 0x84107429f999e 0x860048be71406 0x6ca156c1eb0409)) (q (w 0x3bc3a341b3885e 0xabe33f80250a2e 0x145a01cc03900c1 0x9041f642b183ba) (w 0x386c16d81d7022a 0x64c14d41158326 0x75e4ec80b50327 0x220a120c2910e16)))) (q (q (q (w 0x67214dc903060e 0x2d244e388410c46 0x1ad403b419d8522 0x5b406442bb81a2) (w 0x368a15ec2bd0572 0x147428b82cb883e 0xb4603785a4859b 0xb4e50a8d7d12bd)) (q (w 0x35da16ac3b51a95 0x147216ec7290b16 0x7d413142df8596 0x406c6c688f283eb) (w 0xb8e2c58d7d1966 0xb8c4838d8d1211 0xb96342905c85c7 0x8a611582290a25))) (q (q (w 0x50c00242e783ba 0x7fa0a1c1ef132e 0x27620f7c2091896 0x145a15ec709057a) (w 0x223a173c1dd05ce 0x902174c8770d92 0xb4461c4241861a 0x1d0c67f80530096)) (q (w 0x3a40f7851a85d7 0xea2074c1dd01de 0x4e45a142ed8e52 0x73400f834485df) (w 0x38bc1a2401f96fa 0x321c00f80ef071a 0xabc6278746803f 0x1d0a077c9d1139a)))))) (q (q (q (q (q (w 0x139c57b85bf01da 0x15fc7d38d76839b 0x7742898cd1040a 0x211c50a895f05ba) (w 0xbac08580f50e22 0xac471d806485e3 0x15e40bb42b183c6 0x274415887290b16)) (q (w 0x131c0e88b7d1362 0x774669820482ef 0x2d0c2bf8d7d03a3 0x12c0bb83a10272) (w 0x1c444238a1505e2 0x5de07a82eb0216 0x135c4ec8cd11b95 0x63c02a85170a3a))) (q (q (w 0x131c5be89b106c6 0x82c3cb80388563 0xd94551818f01b6 0xac41d088f9154a) (w 0x231c48788e1050a 0x21444da877702ee 0x143407a8711108e 0x24c175810b0b5a)) (q (w 0xe602982f10096 0x1f343788a151415 0x2c840c782a70c02 0x1b4526874506c6) (w 0xbac58e810b00aa 0x36e7018dc50e5e 0x145c28e82cb0e7d 0x257c17588bb01b6)))) (q (q (q (w 0xe602980390096 0xe452489d10e85 0x2bfc002836081b7 0x26a403d8a870492) (w 0x48462c802f058e 0xa140ca88590026 0x180446a807d004e 0x219c3ed87730e22)) (q (w 0x276439482dd10d2 0x1c14277870903ba 0xe4025810b01b6 0x1d0a06dc2eb1176) (w 0x2762090c0551956 0x135c0128709038a 0x2bfc09085a50a2e 0xb1c009817d00f6))) (q (q (w 0x180446a8027058a 0x1f443ed87730e22 0xe8417382e310d2 0x42c45d80db163a) (w 0x36e01c804b05d6 0x9a0bbc2eb1175 0x63c300807d09ea 0x88403283631642)) (q (w 0x1b4012842f16fa 0x145c524851300aa 0x4ac054418f85d6 0x331400982a900f6) (w 0x48446a807d004e 0x1f443ed87730e22 0x63c0ee8d7d10d2 0x5dc6008b1d0742))))) (q (q (q (q (w 0x12c175810b01b6 0x2a6029895f0072 0x139c2df81310ef1 0xe602580390152) (w 0x2bec33f8b3f14ed 0x27bc4fb40a98e7e 0x4ac2cd85eb000a 0x2cfc25089e10b6a)) (q (w 0x2b54175867f013a 0x2764384873f15f6 0x27601c80a90406 0x26c433980ed0e29) (w 0xe439f8743013a 0x16744e28608813b 0x19fc10780ed0b72 0x10cc640877b004a))) (q (q (w 0x43428e84d70012 0x1d0c56a809d068a 0xe601c873f15f6 0x3eb439f82df0405) (w 0x1cfc3a18039162e 0xe452680ed18da 0x53a01cc7430e7e 0x285a04ec74701b2)) (q (w 0x327c58640a9a18e 0x41142848d7c81b3 0xbca06dc58b0e52 0x321c07740ed8756) (w 0x144c2178433003e 0x119c75a8084803f 0x16dc11b80a30142 0x87c26d81ed040a)))) (q (q (q (w 0xabc04e81430446 0x1b403280d901de 0x27443a3801f1802 0x10bc2198517012e) (w 0x431c388401f8a26 0x23dc4348773013b 0x3ed42fb40a180fa 0x422414a8a87157a)) (q (w 0x1c42051cc9f0342 0x22ec051807d218a 0xb9c17188690ee6 0x7c4af87e100ca) (w 0x145c01c809705d6 0x28e02d8513085e 0x7c44b783b902bd 0x276c5be89b10baa))) (q (q (w 0x1b403280030146 0x10bc28b80970fc2 0xe402d801f0a26 0x8cc3a740a385d6) (w 0xa9c3e68a151afa 0x1540538c8705f2 0x5ac08a40a78166 0x19400983190006)) (q (w 0xd941d880a700da 0x257c05982870e56 0x28c47680d5018a 0x145c289842f003e) (w 0xe402d809705d6 0x2af422c85f6803f 0x36c6d0851d0d0a 0x86a036c1a1012e))))))))) (q (q (q (q (q (q (q (q (w 0x28e30080270632 0x1c4484982e10201 0x1b443487730146 0x258c054406d812e) (w 0x1ca4036c06d00fa 0xc6408040a78b16 0xbac0d0817b0153 0x2cc03e809c8167)) (q (w 0x29c2bc88690ee6 0x1c1401c87290b16 0x257c17589d903ba 0x27600f805b0fc2) (w 0x29e29c82e910f1 0x1b62c5813900d9 0x17dc6be845901d9 0x211c3428a151b2a))) (q (q (w 0x2a45ff9093142e 0x162c04b81a10146 0x4e42c5806d0142 0xe404e87e112be) (w 0x27640ee870500b6 0x7e02982eb003e 0x1b600f81cd1f59 0x1d1401984cd04a1)) (q (w 0x4c40958a4d0426 0x8546e084e70b7e 0x7e00f806d00b6 0x2bec39f8a85073d) (w 0x7c4bf87430172 0x17f200fc2eb0072 0xbb2019c61d032a 0x261201cc847142a)))) (q (q (q (w 0x6ca00fc053003e 0xa24296405b83ce 0x285469586f280db 0xa9452887cd04a6) (w 0x2761d88365050e 0x257c4ac82d511a9 0x952050c90312ae 0x2ff46a540a383c2)) (q (w 0x36540cd808c8167 0x2e64aa863714f6 0xd2062ccf30dbd 0x7c67840d583e6) (w 0x33c4029401f80a6 0x3160ed80c481b3 0x188c0cd80c315e1 0x7cc0ff40db8b9a))) (q (q (w 0x3fe40ff40ed8196 0x4065ee8da081df 0x4364a38e3312ad 0x3ab208ac1c715d1) (w 0x89454b83970456 0x30240ee873f0e86 0x7a090c01f16e2 0x29f426b413194ca)) (q (w 0x25e04b81531e06 0xab209cc58b0a4d 0x5cc0218c63019a 0x10e0cd8f031bde) (w 0x3d2066c27104fd 0x1dcc38887e101f6 0x50e085813910d2 0x7c7ec80cd1f31))))) (q (q (q (q (w 0xe540208bec819b 0x21a43b98bfb0e22 0x7c0908b710272 0x27e42084041804e) (w 0x9ac372867f09b6 0x7c1c281350e8a 0x4e412f85b88273 0x93c5fd8847142a)) (q (w 0x1047ec8f99026a 0x50a020c027003e 0x3340908b710262 0x7c604801f0082) (w 0x7c138873e8083 0xbc02641318096 0x16fc25f8c630426 0x1f8409a831519c6))) (q (q (w 0x10400f81210262 0x8645b8908c809b 0x7c7cc8135062a 0x3024020804d019a) (w 0x16a020c95f003e 0x32c01a404d83ba 0x41a02dc2ad03fe 0x1044c240cd83ce)) (q (w 0x211c50a810c8083 0x4366318640820f 0x143c7a9815102ad 0x7c4e789848243) (w 0x13e440241318082 0x42c56a87111092 0x1cbc58e8f5900fa 0x7c604813116e2)))) (q (q (q (w 0x66c11841398082 0x50e00f8313151e 0x19b40a7cc09003d 0x2a3c1e9875b0286) (w 0x296414e4143803e 0x90c83081971a4a 0xf4c0a181518c26 0x50e00f80410272)) (q (w 0x1d6c73f864d151d 0x104098813907a6 0x3eb20a7c14f003e 0x1d0c1cb84a118f6) (w 0xf4c3ad84cd0e7e 0x9ec00a8085151e 0x4c409c814f0286 0x2994020c041003e))) (q (q (w 0xf442094085803e 0x38dc46a412d825a 0x7c33c80408263 0x29bc042401f80a6) (w 0x11c00fc053003e 0x4b42f784d88083 0x66c0a98313161e 0x2572023c61b04ee)) (q (w 0xf6c4ae4085803e 0x4b600f80411206 0x11e18c8047015d 0x202c55e81e113b5) (w 0x2be1348283089a 0x139c0a585eb0b69 0xa1c00388ec8273 0x50e00f88bb08c6)))))) (q (q (q (q (q (w 0x53e13b832b03ed 0xc4c0a985cf010d 0x21c0a78180810f 0x5d44338ba4810f) (w 0x2234447817f1112 0x173c6f781910756 0x30c0cd80db0ba2 0x329c1808b9f02a6)) (q (w 0x30e00f82e10216 0x104015822d0189 0x139c30d86ee8057 0x55481a8b4c829f) (w 0x81c601801513fe 0x186c0f241538c36 0x91c587415f89ce 0x1874048416b98da))) (q (q (w 0x38c155409189ce 0x139c23440e181c2 0xedc5d241758c36 0x5de0c581cb0786) (w 0xde29280370105 0x2564041c1531871 0x160c27c80d682f7 0x200c31b817b128e)) (q (w 0x37c38888491446 0x147206bc01f12ba 0xa640af8a3119a2 0x15ac1d588d5128e) (w 0x240c0e7820d159e 0x2c32b865501ae 0x21243b988ed1446 0x228406c8711003a)))) (q (q (q (w 0x37c35185cd0cbe 0x35e00f895912ba 0x141c41580291cc9 0x9842b8882310ae) (w 0x162c27c8c750cd6 0x348c47640298082 0x8040b28279013a 0x2761c389031142)) (q (w 0x125c2488cfb039d 0x240c7b1809d0052 0x162c4c2815309ce 0x35c3008c4309f2) (w 0x176432f80df0c6e 0x7c020895912ba 0x15ac04189468053 0x1044ac895d1096))) (q (q (w 0x54c4c24083803e 0x20e4ac80831886 0x12d44ab8021006d 0x1e043ce8177094e) (w 0x62c4ae87690efe 0x162c11d880109f2 0x7c0208da10d0a 0x6d406983fe8043)) (q (w 0x842b8803b0aaa 0x162c6be853917fa 0x1c44481895d09f2 0x182010c01f0082) (w 0xffc14581230f2e 0x59412c83730556 0x11bc73240378036 0xdc010856f037e))))) (q (q (q (q (w 0x70427c858b0a72 0x176428685ad09ce 0x1fd43f487d112b2 0x28540c588610eee) (w 0x1dcc388860110ae 0x25744818ba710ba 0x1c446218985003e 0x3d8c5d3885d0ee6)) (q (w 0x228401480831206 0x22ec06c895d12be 0x77c01a4021803e 0x4c07d8a3f0112) (w 0x364195812f0672 0x30e404387e08053 0x163434c874a806f 0x2fc573856f0f02))) (q (q (w 0x26d413087370306 0x21244238a23142a 0xee00f804112ba 0xde010803712b1) (w 0x28540968b4b1311 0x10442488471446 0x41a402f850a80c3 0x235423183b50a52)) (q (w 0x185c40c80470f5e 0x25740d785d908aa 0x12c61c801f12b2 0x13e42c580610e22) (w 0x25747b1890312b2 0x257c01b8985003e 0x16a010c8bb0042 0x9f46918c9503e6)))) (q (q (q (w 0x35201bc65f01be 0x4d46718239172e 0x1ce41b185491106 0x21244768a23006e) (w 0x245c6218615003a 0x22844ae81dd02a6 0x25644c2801f0082 0xde06c80211176)) (q (w 0x1f84300802901e9 0x5ac61c405f8e22 0xde01b8959130a 0x54052821b00c9) (w 0x139c0e081750a3a 0x35405140618c36 0x9a41418d23007a 0x1a8c0a740838d46))) (q (q (w 0x27fc2e88ac0810f 0x2760f780cb03f6 0x2754378823d04f1 0x426c1a140a38cae) (w 0x1954051861b1cea 0x37c2e686a30cae 0x7447640a38cbe 0x228404380831886)) (q (w 0x7c4ae80df0cbe 0x7600f895d0146 0x2ff481981b5137d 0x182041c90311da) (w 0x1864e681dd013a 0x18204ec3b50361 0x77427381c1023e 0x20c04e88d5130a))))))) (q (q (q (q (q (q (w 0x1ddc38886011886 0x217443087d10ee6 0x2284481801d1356 0x176406c895d12b2) (w 0x10401b80211176 0x12dc2db401d803e 0x8a426b406183e6 0x202c03089ff1b16)) (q (w 0x7040ee819b1696 0x16da030c61d09ce 0x37a041c1dd01de 0x41a401a865f0bb6) (w 0x20c2bf81f303da 0x24427380610742 0x9b454940618c3a 0x139c04181ed006a))) (q (q (w 0x774076861d0122 0x9a45e3409181b2 0x182052c0ed0147 0x3d8c61c80d90122) (w 0x25644c2801f12ba 0x257c0108037003a 0xac2c783c4803b 0x214c5618d4b0076)) (q (w 0x20dc36789571f1a 0x7c4238a15109e 0x2c23c8f4e8043 0x325401a88d51c8a) (w 0x307c3c580f315ce 0x1dfc3b487fb09aa 0x1b3c32f86671a46 0x12a005c0410b9a)))) (q (q (q (w 0x2b9c46a83c71ad2 0x284c370827504a6 0xd8c3b487fb09aa 0x2c42587390ade) (w 0x11542d683f30042 0x2854427883703d2 0x335c1308847136a 0x23b438888491446)) (q (w 0x2a2c3c0400b8082 0x240c7b180f70ade 0x22840058f911e86 0x1ddc042826119ae) (w 0x211c4288a23142a 0x6e438881e91092 0x7436788bb01ca 0xa43f0400b8082))) (q (q (w 0x6c2010c00b0c46 0xed443787d10eee 0x2a446a8989159e 0x22ec2ec858b0fc2) (w 0x104481801d0d9e 0x2e00580850042 0x104333856f1095 0x26140058c388043)) (q (w 0x3cb44298a128017 0x3e347c5815d06fa 0x335c36780d90a1a 0x39438888491446) (w 0xe02014c01f0082 0x213434181eb13f2 0x1ce44818267091a 0x28c32f89ab1096))))) (q (q (q (q (w 0x23b407689cd192a 0x288c66b86cf0372 0x16b407287111092 0xae020801f0b9a) (w 0x197473381f91c59 0x7cc64a80350caa 0x79c0fa82050412 0x16b401485cd0056)) (q (w 0x7436788bb0a1a 0x21406c800b03ba 0x41c3884029803e 0xae014801d01ca) (w 0x197c3c080f30145 0xd8c51387390aea 0x15e41d581fb06b6 0x273479e823b0e9e))) (q (q (w 0x28544248a23009a 0x1044a38711108e 0x23b40ea8d2d0a86 0x335c014802b128e) (w 0x21244238a23142a 0x36407281b90e22 0x2c00e86cf1176 0x1f1a014c041010a)) (q (w 0x1a4c348803f0206 0x335c1338f8a8057 0x284c42484931446 0x1b3c7c687111096) (w 0x119201bc01f0082 0x28201dcbfd012e 0x1b3c3f0805f0152 0x335c03a403f803a)))) (q (q (q (w 0x207431d82a10b96 0x11ac01f88491446 0x164c01d833b040a 0x2b0c6a58a370afe) (w 0x39c4ab8f8d03ba 0x16b43678853006e 0x7400580850052 0x10406c850d1176)) (q (w 0x17c0964037803e 0x21a443387731446 0x7436788bb006e 0xac37040378052) (w 0x3cb446a84631426 0x1ce4481837d173e 0x28c32f884b1356 0x26d466b88ed01da))) (q (q (w 0x288c0008837142a 0x1c44424884f108e 0x77400e88bb0a1a 0x16b401481af010a) (w 0x10401b80d90016 0x2ff404b905a8057 0x197c368874d014a 0xee02080e703ba)) (q (w 0x1f44481809d11a9 0x12c42e805f0152 0x471387ef1092 0xa404288bb0bb2) (w 0x74367802b01ce 0x77407682a8807f 0x219c01d404d81b2 0x1344768001007e)))))) (q (q (q (q (q (w 0x36401b802b01ce 0x214005801d1176 0x2e4af89850052 0x7615483e11b21) (w 0x4b2014c1391871 0x2124015ca23139e 0xb201bc0e50e22 0x63415087b908e6)) (q (w 0x1ec16487d5027e 0x1b0401a812b0a2a 0x2b542ec86850d7e 0x115c01a402d835e) (w 0x17dc22384490332 0x172c01682811342 0x1e4c41082a50b82 0x217442f80550fa2))) (q (q (w 0x4b446a8d4d1a86 0x4c05489031ec6 0x39c3f0805f09f2 0x1f6442487110c02) (w 0xa44ac80370056 0x2b540a180df12ae 0x1044ae800b1176 0xeac6c84029803e)) (q (w 0x1c4442887771e2e 0x19c4ac80e51142 0x2c1c46a402b9206 0x34a405c83ab02fa) (w 0x391400e8ce71b22 0x44da873911da 0x176442488471446 0x1ad42e680671176)))) (q (q (q (w 0x7c4ae82fb1ec6 0x111c159401d8082 0xa042fa82a90026 0x1c4430080e70096) (w 0x25647b1802b003a 0x19c17d85cd0d6a 0x257400580d90052 0x1a3a005c985003e)) (q (w 0x28540d5877f06f2 0x760208711108e 0x12a014c9cd00e5 0x261429a8917040e) (w 0x382c29c81228057 0x201c3d3866b0036 0x2a4434f89a30f16 0x214450a87771b0e))) (q (q (w 0x73c5d38497108e 0x135a00dc0411446 0x130c01e865500ca 0x4c02e824d088a) (w 0x231402584e71662 0x6c38880790c02 0x45d388ed0cbe 0x255445d80d91446)) (q (w 0x25744af86cf0016 0xac48189850b5a 0x81200dc01f0c6e 0x1ec57f402d83ba) (w 0x13e44c4852502c6 0x1324261802d0b16 0x4c02e843d0062 0x231402584e71662))))) (q (q (q (q (w 0x2124433871100f2 0x255406c801b0ffe 0xac4c2895f0016 0x77411f401b8082) (w 0x18ec0808b5b08d6 0x217c42b8821142a 0x3d644ab80df025a 0x257c015801b17ba)) (q (w 0x255445d895d01b2 0x6e00f80410016 0x1a02015c01f0091 0x4d425c8f1d02ce) (w 0x14d448b804b0132 0x13e43c9885d0056 0x2b544ae806701be 0x3d640a18041003e))) (q (q (w 0xae00d80670016 0xac48184af1355 0x19c0a18f5901be 0x22ec4ae801b15aa) (w 0x6e00f80410016 0x79c0f181f90051 0x7640ee802d00b6 0xeac424800111da)) (q (w 0x15fc08289571432 0x266c4238a150e96 0x25644af845112ba 0xa6020801f12aa) (w 0x3e440b085d50281 0x79c11780e103f6 0xb43d1805b03fe 0x2e9c333801d03ba)))) (q (q (q (w 0xa44818f431516 0x1d2c4ab857f0a62 0x14344af8451020a 0x28543e7807d01b2) (w 0x335c4288777108e 0x212400088ed1446 0x255400d89591336 0x1044ae88bb0016)) (q (w 0x3ec025401d803e 0x28b429a88a1122e 0x26d446a84631a6e 0x841308783108e) (w 0x13e45118cd700fa 0x25644cd8849130a 0x22ec00589550036 0x10400e8ad512ba))) (q (q (w 0x23ec0034029803e 0x212400088ed0052 0x255400d89591336 0x744ae88bb0016) (w 0x74a014c01f130a 0x8d43c6825d01ee 0x1b469b82a5022a 0x26ac07584f90882)) (q (w 0x16b401489031ec6 0x1dbc3b487ab130a 0x2b5401082610f06 0x20543bb8cd7003a) (w 0x213c4288a230f9e 0x256403e899b1092 0x257445d89550036 0x2e00f80410016)))))))) (q (q (q (q (q (w 0x1cda00dc0410e71 0x7c341401d8082 0xae00f86808043 0x190a016c01f0749) (w 0x1043a540318082 0xee0208804806f 0x340a01fc01f1099 0x10466b4049803e)) (q (w 0x1560208102809b 0x20ba02dc01f08d9 0x7c562405d8082 0x18600f907c80bf) (w 0x3e32032c041142d 0x104530406d803e 0x1d60208e0080e7 0x16ca03cc01f11f9))) (q (q (w 0x1041e04091803e 0x2660208a18812f 0x57204ec0411095 0x10429e40a18082) (w 0x296020834c8147 0x4da05cc041146d 0x7c00340bf8082 0x7e0208260800f)) (q (w 0x95a020c00b00a5 0x4cc5c4801515e6 0x31b4601820717b2 0x2e1c5d98dc109ce) (w 0x4cc00a82130992 0x31b460182071b82 0x15bc00e40cb89ce 0x16fa069c45b0efe)))) (q (q (q (w 0x2a2409a8c6309be 0x431c44180410216 0x13c0208301194e 0x6b2020c0531176) (w 0x9dc54783d70dce 0x164c1df80fe81ab 0x386020895881af 0x39607682650069)) (q (w 0x17942ef81491ba9 0x72406b80b90a3e 0x44088867006e 0xb04345860311da) (w 0x2c17f80e10216 0x39201bcad70003 0x3644ab81dd194a 0x3841708105130a))) (q (q (w 0x2c0858037194e 0xf4c0a8403795ae 0x42c0008ca712be 0x35a2000c9850016) (w 0x2bcc0628edb04a6 0x1ec292843d0886 0xce4009804d003e 0x245c3f48a23106e)) (q (w 0x14d4434886710d6 0x220c6d0858b09f2 0xf1c4c285ad01b2 0xdc000868b0216) (w 0x180c0058ca70602 0x23ec003401381c2 0x2614000801312be 0x255445d800b0216))))) (q (q (q (q (w 0x2041644001810a 0x1fc01d89b50d1a 0x1e0c28849108e 0x2d8400e856d124d) (w 0x40618c388027 0x273c45d80290082 0x60298001130a 0x14c00090c70015)) (q (w 0x238430788f88003 0x2005c9771246 0x2ec4ac401f8546 0x33f46fe80011206) (w 0x211c50a88491446 0x12a014c8510eee 0xde00081dd1bb2 0xa479f80cb08a1))) (q (q (w 0x26142c5871100ca 0x257c4aa8535122e 0x1f405d8ec68053 0x23b401b89850052) (w 0x2014ccf10002 0x93c7ec4037875a 0x14e4441804182b2 0x26141dd809912b2)) (q (w 0x25544af88ed11aa 0xa604280010052 0x31d2026c3b100e9 0x37b46c28de9092e) (w 0x1345118a150eee 0x69c424884710a2 0x24a2026c0990e22 0x14ac025804f015a)))) (q (q (w 0x2ff40268ec70e42 0xa44aa890311da 0xa6042895f0002 0x13600081e7053d) (w 0x35409381d70ec9 0x20c418582910212 0xc14052404f8002 0x37c56a8831009e)) (q (w 0xa34051404f80ce 0x39f425388ed11aa 0x6c1b1840d0756 0x2b5438888491446) (w 0xa4027806701be 0x1d60008277063e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,180),(1,959382182841122972),(2,734173611150237787),(3,7646768036222141614573057137328169),(5,5152326310999535259465841898364993),(7,7859231816389833957545),(9,14020534418892412256347),(13,208915598770236),(14,208915598770268),(15,53),(16,131957301805228),(19,16107503721),(20,1144040761672540216),(21,130307833036972),(22,864795044787617948),(24,13355929156955920744490),(25,8892402627246200004771),(27,14295834786),(28,1697962624849797211),(29,229254751731762),(30,1071986469458370723),(31,8855509141299683492042),(32,8892344059559182278777),(33,4766938248632019192551690692968538),(34,524942193923226597285644402839),(35,72846304040963890948153497),(36,15906717853),(37,152),(38,4787230566592315667823554188476506),(39,5172611205551205321510970056450104),(40,93698614028676682352484414),(41,120),(42,115463853326510728799469599),(43,1044962122311393471),(44,7859218305040860487833),(45,589331096225663323305812541612),(46,945824577541351404649922805790),(47,112712828297402),(48,114857324890371782365102206),(49,4868365159487937339417254643966105),(50,4686017990757257560120),(51,17114734827),(52,8744797139563191902377),(53,905329640121639065),(54,16108044397),(57,115461271246285946395549790),(58,328070421337294641764295237697734508863544),(59,8781695141208057798856),(60,954868680360681536),(62,16108011625),(65,68010268667072700843491418),(66,124),(67,8892393622248183570633),(69,873798943896756375),(70,131957033337000),(71,8523418180336443785369),(72,72544330885527007770771653),(74,131957033582792),(75,115463853326510728799469615),(77,117110136447129),(78,4612231013362907709496),(79,855784546662342809),(80,208922913775708),(82,69519433296866425078251576),(83,115461787583979923874717787),(84,72544072477968894795260057),(85,9408852893623049937049),(87,71939794188746146251726938),(89,14094177265705657704555),(90,959382731254735001),(91,140203907621051),(92,210015244656719),(93,72846082625987412858675369),(94,959366238378991769),(95,945855710333050368701760528478),(96,14228570166),(99,8560329685081529950377),(100,864792845495894168),(102,8670969629222573916250),(103,596756921818091947263264202918),(104,1148547663124029642),(105,117279824591123832606392348),(107,210015244214303),(109,8671010156670679965865),(110,527420492111709025672134721700),(111,15704498285),(116,1053959423477915738),(120,7859159740101682217113),(122,16107765865),(124,14228602938),(126,9408924968810616201385),(134,69823067010599098609189017),(135,14228652096),(140,9371508998777810174012),(141,4787230568104063305715539621806170),(144,71636713994440273193926809),(146,1085494518957596873),(147,7859231815839272812713),(148,7822369847941442863256),(152,11437801050655051677734),(157,8560113508450185797768),(158,927847638392807574),(162,8560329698827304501417),(163,17114652855),(165,9408924972109620912303),(169,8892371098750475051176),(170,1085494517682479240),(171,130303403532450),(172,8892344070555104092313),(173,103915862737067),(185,869295345343258793),(186,8892371098750475075720),(187,117582129842020880671793217),(188,72846340961473636735459392),(195,72846340961487381234901150),(196,72846082571938719637774489),(201,828762948092846232),(206,571992680866160046587086446741),(207,8892375605648972603550),(209,13422764117),(210,100067035119783),(212,8855301948775836131432),(221,732897077432204853901338640392),(222,123709018071191),(224,8560329698827103183043),(225,8781690634857772032165),(232,122060086509658),(235,7859263336088996323497),(238,14295916634),(240,14161297498),(249,123710024704090),(259,1085491218744877209),(263,927853687049044059),(264,13873032523899659558968),(267,56221729135171342276321428),(269,8560329682882506670243),(275,1040456320774742169),(277,945866984905678938),(288,1017930626056495273),(290,1058472920119435445),(293,42207694957195735695284647328931528874),(295,905329640121507961),(301,959382182774194338),(305,1013425378772467802),(307,29017651170518961222033452),(308,1062978720179544154),(311,8892393616748611903657),(313,122056663580762),(320,1071984270166532259),(321,1071986469458436186),(331,8523323609692205654185),(333,105563317805113),(346,959370636626829477),(347,1720480069539733611),(349,77077728922108872080769224),(350,527426234656953169898112221332),(353,959370087005331609),(358,130306423718036),(359,9408767320282461782182),(360,959379434062127257),(361,227066197532734),(369,115461271264300345173467227),(370,1720514711672799414),(372,115461787556939630318723096),(375,14094177265709348806750),(378,100065759666233),(381,1148547113099731137),(386,123153691680859),(416,1711496509650378811),(437,8744675526429528965293),(440,7748821341412801958693169382514718),(457,869294245160394905),(460,1835160),(464,1144019870952112191),(513,918837140468826260),(530,1062978718837366954),(532,1058458074095050908),(533,846779546430947482),(553,71032730740510171787002023),(560,69520392788800026073931929),(562,14094456518576549871798),(600,117111747158178),(601,77077913371531360362561704),(603,824256599485063327),(619,15235457172),(628,1071985917353828522),(639,869299193969549478),(647,7859182273494592553113),(657,1044962122311262411),(672,14228070425),(719,1693479915003781176),(756,959367338091905177),(757,140202833862830),(764,8892389116447317893286),(799,1697989016618508348),(800,69823066997088299727077529),(848,117110136315994),(855,123159531028601),(868,1720444882751332411),(897,8523418196279563821224),(912,126457259958377),(943,1148548761964232878),(954,3481897),(955,3547457),(983,3219749),(989,1085496718383702182),(1005,3449143),(1007,105565331071033),(1008,1245305),(1038,3416427),(1042,1071985919098699949),(1051,3481969),(1055,6789217068525479542932),(1098,8523251547150365376687),(1126,9408879919618994905257),(1167,105564391546937),(1215,140203907621047),(1218,1835129),(1224,864791195288543289),(1242,3383607),(1244,112163139592373),(1250,140203773485214),(1255,140203236532417),(1260,14295916706),(1261,129208120131762),(1279,132507192058014),(1290,3383679),(1296,869299193969549462),(1297,3416445),(1315,116556621914203),(1357,1085495069048692899),(1368,11437274092115052650518),(1369,37782916652443498103365680),(1381,6003873048565644573454822088712200),(1382,8670987645269411512482),(1386,2089050),(1389,8892402629997193863337),(1397,7859141737248246145160),(1399,11476992165),(1407,8301994186211859808392),(1426,9408924972659376513193),(1431,8633941019887496151101),(1433,9371950397727291424942),(1437,72846488539946319787458718),(1440,1040435979809480854),(1475,132507057873052),(1490,1720444885033402430),(1527,7859182271295569412253),(1564,1638521),(1565,8744675526429528965284),(1568,815249400968618132),(1569,109962438058089),(1582,131957099847791),(1585,113262651236535),(1586,102266125508775),(1651,13624737991),(1654,109964048670784),(1656,1736825),(1662,13909417057456738754619),(1674,732891939128536614101915607076),(1708,71335294362929935181734050),(1726,210015244476478),(1735,10403119255),(1741,102266259726501),(1745,130305551278274),(1755,13020602547),(1763,112162871140533),(1767,959372836052836505),(1772,117112082702489),(1782,1711436585125814331),(1794,117112082858165),(1806,7859159751647963676825),(1809,1711473424000327788),(1816,1148520721666203814),(1844,4686036004055584088123),(1853,1711498163415105661),(1863,107212988154007),(1891,126455112474729),(1908,8781708641010212880551),(1915,1040435979809628329),(1921,8523265057399156056214),(1928,628944875251318076495273345175),(1940,12215083159),(1942,29017651170518961557438492),(1954,123159530414173),(1964,15705358435),(1980,1062978719843868847),(1992,105564391481393),(1994,9408879933363896836265),(1996,1736856),(2000,7121267470700773654676),(2004,131955623403632),(2006,1638552),(2011,959373385405841557),(2016,873798943896707223),(2022,102264782921786),(2026,7527140876319328600212),(2028,14228717689),(2033,1711473424000327772),(2039,68010268572487762417467566),(2040,824258248953856148),(2050,117112082702493),(2055,105565600006207),(2072,13423018105),(2094,1720514708115996782),(2119,116560715784250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1c8407e824f0731 0x1d6000802900ea 0xec2a7803112ad 0xc640e833d067e) (w 0xc44a3815900a1 0x288c4da801b11da 0x29442488470ad6 0x2b5402780750b3e)) (q (w 0xa40338f5901be 0x3f62018c9550002 0xc44c28f99040e 0x24041a088ea8063) (w 0x274424856b1446 0x24a201dc0df0e22 0x251c29d83990136 0x2b5401d8ec70002))) (q (q (w 0x37c711403b8052 0xc44248a2300ce 0x403a027c7110052 0x16f408e83fb12fe) (w 0x37b41b388610eee 0x19c06f88ed1206 0x139c59285eb09ce 0x13c3008ec70e42)) (q (w 0xa403380310076 0x18fc3884031810a 0x412787e08077 0x2c405e8018809f) (w 0x1bc19081350156 0x26140278fad0002 0x109401d40518052 0x5341b18021059e)))) (q (q (q (w 0xb44230830f15de 0x17a41618dd90136 0xdc0048db700fa 0xc340c940098002) (w 0x243f040218002 0x1f40d480310052 0x10d2004c03100a2 0x376428e805f083e)) (q (w 0x3eb4000806f0586 0x6a4004805100bf 0x26018805100fa 0x3f62028c24f0001) (w 0x3f8a03ac04f0012 0x1c444248a23148e 0xa456a807d00ea 0x2604280090062))) (q (q (w 0x1bc187821b107d 0x54c034826e8053 0x26141278f990002 0xa2018c0010012) (w 0x4148861b008e 0x66c18680ce8053 0x15c5a040478002 0x67c25b81bd0b6e)) (q (w 0x186c01b85d10342 0x554000829109ce 0xa60238029002a 0x4ac04f8b330b6d) (w 0x186c1138187005e 0x24018898509ce 0x26140148f990002 0x239a014c0310012))))) (q (q (q (q (w 0x1e42b689350d92 0x11e1408036805f 0x5e202bc61b0d46 0x219c5118fcd1bda) (w 0x1d601880090c36 0x4174342861b008d 0x2f402b80df00ea 0x186c0e08db70052)) (q (w 0x4004898509ce 0x40145c38086808f 0x3ba202bc00103ba 0x40143dd8125041e) (w 0x186c0e0866f170e 0x435185cd09ce 0x2cea02bc057010e 0x37461d81f3043a))) (q (q (w 0x5bc06480830866 0xdc6ec85130006 0x7046db81dd200a 0x1d600084e70c36) (w 0x310413c8a9b006d 0x139c30d81c11b6e 0x46203cc00100de 0x44c078807b86c6)) (q (w 0xb442db80250afe 0x387203fc0010256 0x16dc0b7857f00f6 0x4ac03f8001006e) (w 0x36dc03c86f313fe 0x4273861b0382 0x21e450a82e880f3 0xd8c00d853910ae)))) (q (q (q (w 0x1c0c3858511057a 0x1e400a80c902ea 0x186c0e08db70742 0x15c03a80df09ce) (w 0x26140188029008e 0x9203ac0010012 0x3872012c00105a2 0x40128223044a)) (q (w 0x10cc1b5802a80f3 0x1e400a80c902ea 0x11c02b80750092 0x2430d81c11b6e) (w 0xa4018898509ce 0x2acc07c40158002 0x7cc4ff86f304a6 0x94c559908e8057))) (q (q (w 0x16dc09589ff0de6 0x2408780c10056 0x11e50a8d7c8057 0x291c7f182d310ad) (w 0x12406f802a8093 0xa41d084e70c36 0x26140188087002a 0xae00a8f990012)) (q (w 0x43c8478e6912bd 0x1f6c2908ab08093 0x423c0248ded10ba 0xac32f810f0182) (w 0x560188029002a 0x23342f58fef0ebd 0x5435584b30296 0x244c284e70062)))))) (q (q (q (q (q (w 0x33f44af40158002 0x24ba014cfa911da 0x15b4476893519fa 0x22c08b80cc8057) (w 0x363c0d0803503c2 0x318c09e84ff112a 0x4185829104d2 0x1734011811a8063)) (q (w 0x5b4094403583ba 0x282024c00103c2 0x4c447640579e8a 0x9c3888847136a) (w 0x5c4074802c80eb 0x6747f880db0572 0xb60008291061a 0x256203cc2450001))) (q (q (w 0xec0308b2f0166 0x211c5118a1500f2 0xb401387111092 0x54027800903ba) (w 0x3fc415a80c6805b 0x41868623033a 0xb5c78882da80f7 0x12c0008291061e)) (q (w 0xdc0d085d10cbe 0x29a03fc009009e 0x1fc00d83630586 0x288c0168847142a) (w 0x1ec01387111092 0x40048015009e 0x1fc171806080ff 0x21244238a23142a)))) (q (q (q (w 0xb403d80270e22 0xb600a804f0012 0x44416d81a104e5 0x3de459983ed0112) (w 0xa44027830f0c82 0x400482690b9a 0x418680da80c3 0x197c0308f9880f7)) (q (w 0x37b48474061805a 0x8444248a23021e 0x1ec0308015009e 0xea030c02d0012) (w 0x423c1b380a9004e 0x24030810f1f32 0x1860168015009e 0x288c50a802f1fc5))) (q (q (w 0x9c3888849108e 0x54027800900f6 0x3e62017c061005a 0x291c04e407b8152) (w 0xbc06f807b004e 0x13c004802d00c2 0x9c0d4402d802a 0x54025809b005f)) (q (w 0xb6000804f005a 0x33c2030ca231c45 0xb60048147005a 0xbc000809b0095) (w 0x33c40168015009e 0xc4134810c802b 0xb6000830b0522 0xeec04b805500b9))))) (q (q (q (q (w 0x1a456d402f851a 0x3eda018c0010d46 0x36dc7ea80710852 0xd432b828315de) (w 0xb32027c0010b9a 0xc40278b8700e2 0x17fa018c0010d46 0xc47ec4055834a)) (q (w 0x3192018c0150012 0x17e47db8199042e 0xa0c6738db70066 0x1a8c2e686550cae) (w 0x31942fc40338002 0x146c6d184e90836 0xcc5c3867100e2 0x3f6400086a303ba))) (q (q (w 0x2ba019c009002a 0x15400486a3002a 0x173432a865719ce 0x2401980150d46) (w 0x1c444248a231cf6 0xc400a80331886 0xc7c026800e8063 0xd44dc81dd0b9a)) (q (w 0x13a007c0010012 0x211c50a800f05ca 0xc400a80f50e22 0x3e004802d15aa) (w 0x24a2017c02f11b5 0x35c01780b906e2 0x23b44af89b5142a 0x1764016800f0067)))) (q (q (q (w 0x212451186370012 0x5407a8711108e 0x10a007cad50062 0x41488ef707a2) (w 0x1a403180490066 0x18dc00485d9063e 0x197c00d8363108e 0x1c444248a23001e)) (q (w 0x2b54018801501ea 0x5f403a402d8002 0x1a1401f8ce70bfa 0x18dc2ec802f0db2) (w 0x285442788370b9a 0x3cb40468847136a 0xdbc133848d01c6 0x26142d6850d11da))) (q (q (w 0x6c00481dd00f2 0x3c32f801d005a 0x3d438888491446 0x223a00ec031002a) (w 0x48400e89230a92 0x3c32f801b06c6 0x3d438888491446 0xb456a8031002a)) (q (w 0x191c03b401d8002 0x7840ab82bf0456 0x1734148830b0436 0x23400e80330002) (w 0x197c00d8363005a 0x18dc00485d9001e 0x1c4442388491446 0x2b54018801501ea))))))) (q (q (q (q (q (q (w 0x2e005890e801f 0x74200ec0151fb1 0x1e400582ef0afe 0x3c00e8ad503ba) (w 0x3d43888847142a 0x2e00a80090062 0x544c281591f59 0x547ec800f8002)) (q (w 0x23b467e802e803b 0x18dc00485d912be 0x211c4da8a150016 0x23ca016c0f50e22) (w 0x242ec8977005e 0x1c4467e88ec805f 0x257c018c01501ea 0x17a4010402f805e))) (q (q (w 0x11e432c8d9b03fa 0x5cc09386b70046 0x40348291052e 0x5400e802c8043) (w 0x143a010c0090042 0x3e540e189db02b6 0x195c1cc8ce7016a 0x8435a82fb01a2)) (q (w 0x2400a85cd00d2 0x8600a8fd90002 0x86c7d0806f1f59 0x23400482910616) (w 0x400e80150042 0x28540058637005e 0x3d43888847136a 0x144a016c015003a)))) (q (q (q (w 0x17dc03b80911dd2 0x242e6802d0d6a 0x7400a8021011a 0x1c44014800a805b) (w 0x54016801d01ea 0xaec32f80128053 0x234016802905f6 0x1c444248a230042)) (q (w 0x173400a801d01ea 0x3812009c00b0012 0x2430e8021828a 0x11a014c001002a) (w 0x1c44423805f0742 0x5400580291886 0x19c4af801300ce 0x2472016c0151fb2))) (q (q (w 0x5400580310a6a 0x2017c95f005a 0x4c2e681a90482 0x5401680f50012) (w 0x114c02d89da8063 0x1dc15d8ee9104a 0x54018808d0bee 0x2435a802d0b9a)) (q (w 0x15b44948001005e 0x1c444248a231fc6 0x2c009802d01ea 0x1524443400b802a) (w 0xb0c81840139236 0x774702402d8002 0x34a017c0150002 0x23e4471817706ee))))) (q (q (q (q (w 0xc46f68cec8063 0x288c50a801b165e 0x27442488470ae2 0x2c06f80150e22) (w 0x310a00ec02f003a 0x2400e86010042 0x18200ec001002a 0x747ec402181be)) (q (w 0xb4232401d802a 0x1c444238a1506c6 0x2c00a80f50076 0xeac77b402d803a) (w 0x462e8ba508ca 0x4342918262805f 0xa4410d81e1011e 0x4a018c0010616))) (q (q (w 0xa440228a21056e 0x86c01880010616 0x119400082910616 0x24017808d12b2) (w 0x211c50a895f00ae 0x3d438888491446 0x74005802d002a 0x274388802d0056)) (q (w 0x37c00e801501ea 0x1c4442480210016 0x2c00a801d01ea 0x273c182809c8027) (w 0x2b5400580df0012 0x5400780f50026 0x244e786ae801f 0x260078013002a)))) (q (q (q (w 0x2c38880211091 0xa47ec40098012 0x310c004400b802a 0x22005c00b002a) (w 0x214005801501ea 0x220c18488a08013 0x1ac0ac8fd88017 0x2007c001130a)) (q (w 0x26140078f990176 0x5602089848027 0x4c004800f05e9 0x4e00a8000801f) (w 0x4c007800b0011 0x4e14d8008801f 0x3c00480bd0535 0x3f6200ac0010522))) (q (q (w 0x400a89850312 0x22009c00f0026 0x4e0078013123e 0x3c00987df0011) (w 0x1ac05e8fd8801f 0x12c2009c0010522 0x25400980170276 0x2fbc0eb80230006)) (q (w 0xa44093800905c2 0x220c2a08001001e 0x26c000400f8026 0x5600482f50027) (w 0x1ac0d14017801e 0x2417a801d9252 0x3e0008017001e 0x3a3c011800304b5)))))) (q (q (q (q (q (w 0x4c5f781270326 0x3c0c00482e103ae 0x3c77b83d10522 0x400e80038002) (w 0x3c0018f98801f 0x400e80150007 0xe004800305ea 0x1641c983910049)) (q (w 0x4d4575400f8002 0x3c00c89850002 0x2c001800905c2 0xe67880030012) (w 0x33c400082910179 0xa6c00480030fbe 0xc48f80090006 0x2f467840038012))) (q (q (w 0xc6e78fd88013 0x22005c0510002 0x2600080030526 0x3e67886a10001) (w 0xb0c11083890049 0x33c4009c0010bd2 0x162c05f40158006 0x211c50a8003006e)) (q (w 0x92a00bc9910b3e 0x135c6e3840315de 0x4037829305a2 0x2c00a80030c36) (w 0x5c4af40198012 0x2c00a800f0032 0x5661c8cf10012 0x5400180b71309)))) (q (q (q (w 0x5e1878000802b 0x5a200cc2930001 0x1bc000401d803e 0x8641f8000803f) (w 0x2011cdd90001 0x10ac0004025813e 0xae05e80008053 0x2016ce1d0001)) (q (w 0x5c0104001959a 0x1a1450a803d00e6 0x1c4400f8065108e 0x257c678858b123e) (w 0x197c00580030032 0x3c004801500da 0xc0098c38803f 0x1df43d7801c8027))) (q (q (w 0x1c00881b7051e 0x13e429a8acb030a 0x240c46a89551142 0x1dd44ac86691f22) (w 0x24c4c8859f109e 0x3c004800b002a 0x35642e98fc0800f 0xb6401289c5007a)) (q (w 0x1c00b8e3107ba 0x640368009003e 0x1e32f80150006 0x2282008c01500f9) (w 0x25547c888d51a2a 0xd8c016816112b2 0x213c51187750036 0x4c4c8859f1092))))) (q (q (q (w 0x2c00a80030032 0x33c40048011000e 0x1ad401e8000800f 0x33c2000c0190b9a) (w 0xe438840098026 0xc00c802b1322 0x33c4004800f0016 0x257c0008cf08023)) (q (w 0x1c008865f00da 0x2bfa000c003002a 0x4440dd8005001a 0x25647c888a11e52) (w 0x584577802906b2 0x6c4ec8363005a 0x213c51187750046 0xac4c887111092))) (q (w 0x2c00a80030032 0x24000800f130a 0xac013400199e2 0x400a80030032) (w 0x14c025808519e2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h44 h50 h58 h59 h64 h107 h110 h114 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1057,Z1616,Z2647⟩,⟨⟨(R u43 Z493 43),Z4024,(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1215 u72 72),Z1889,(R Z2804 u114 114)⟩,⟨⟨(R u7 Z703 7),Z4094,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1391,(R u57 Z2083 57),(R u57 Z2928 57)⟩,⟨Z902,Z1509,(R u43 Z2383 43),Z3373⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3806,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),(R u65 Z1676 65),Z2682⟩,⟨⟨Z564,(R (R Z4041 u50 50) u114 114),Z564,Z564⟩,(R u121 Z1261 121),(R u70 Z1947 70),Z2829⟩,⟨⟨Z758,Z4111,Z758,Z758⟩,Z1413,(R u44 (R u43 Z2177 43) 44),(R u57 Z3110 57)⟩,⟨Z939,Z1529,Z2424,Z3443⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3839,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1144 71),(R u43 Z1760 43),Z2724⟩,⟨⟨Z610,Z4059,Z610,Z610⟩,Z1322,(R u71 Z1994 71),Z2850⟩,⟨⟨(R u1 Z798 1),Z4137,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1450,(R u44 Z2239 44),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z980,Z1552,Z2488,Z3519⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3879,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1186 u8 8),(R Z1846 u108 108),Z2755⟩,⟨⟨(R u6 Z651 6),Z4076,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1375,Z2048,(R Z2885 u64 64)⟩,⟨⟨Z845,Z4153,Z845,Z845⟩,(R Z1480 u125 125),(R (R Z2323 u110 110) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨Z1003,Z1576,(R Z2616 u59 59),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3746,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1069 6),Z1625,Z2655⟩,⟨⟨Z506,Z4028,Z506,Z506⟩,(R u57 Z1225 57),(R Z1900 u69 69),Z2808⟩,⟨⟨(R u71 Z717 71),Z4098,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1395,(R u121 Z2107 121),(R u121 Z2944 121)⟩,⟨Z916,Z1513,Z2392,Z3380⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3817,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1110,(R u65 Z1684 65),Z2692⟩,⟨⟨(R Z575 u108 108),Z4045,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1294 u58 58),(R u7 Z1962 7),Z2836⟩,⟨⟨Z771,(R (R Z4116 u50 50) u114 114),Z771,Z771⟩,Z1417,(R u44 (R u43 Z2225 43) 44),(R u57 Z3117 57)⟩,⟨(R Z948 u67 67),Z1533,(R Z2433 u107 107),Z3470⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3859,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1152 71),Z1778,Z2730⟩,⟨⟨Z619,Z4063,Z619,Z619⟩,(R Z1346 u59 59),(R u71 Z2002 71),Z2856⟩,⟨⟨(R u1 Z808 1),Z4141,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1457,(R u44 Z2243 44),Z3211⟩,⟨Z987,Z1562,(R u57 Z2505 57),Z3546⟩⟩,⟨⟨⟨Z457,Z3883,Z457,Z457⟩,Z1193,(R Z1851 u108 108),Z2768⟩,⟨⟨(R u70 Z667 70),Z4081,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1379,(R Z2059 u72 72),Z2892⟩,⟨⟨(R (R Z870 u2 2) u50 50),Z4157,(R (R Z870 u2 2) u50 50),(R (R Z870 u2 2) u50 50)⟩,Z1486,(R Z2328 u125 125),Z3320⟩,⟨(R Z1027 u5 5),Z1582,Z2624,Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3786,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1077 6),(R Z1637 u128 128),Z2665⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4032,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u121 Z1246 121),(R u6 Z1915 6),Z2814⟩,⟨⟨(R u71 Z726 71),Z4102,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1405,Z2152,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨Z925,Z1518,(R u43 Z2399 43),Z3386⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3826,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),Z1724,(R Z2696 u114 114)⟩,⟨⟨(R Z579 u108 108),Z4049,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1303,(R u7 Z1974 7),Z2840⟩,⟨⟨Z778,Z4120,Z778,Z778⟩,Z1421,(R u44 (R u43 Z2229 43) 44),(R u57 Z3124 57)⟩,⟨Z952,Z1538,(R u44 Z2446 44),Z3491⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3864,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1158,(R (R Z1797 u67 67) u107 107),Z2742⟩,⟨⟨(R Z628 u69 69),Z4068,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1354,Z2011,Z2860⟩,⟨⟨(R u65 Z826 65),Z4145,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1465,Z2283,(R Z3235 u64 64)⟩,⟨Z992,Z1566,(R u121 Z2529 121),Z3566⟩⟩,⟨⟨⟨Z466,Z4015,Z466,Z466⟩,Z1200,Z1863,Z2783⟩,⟨⟨(R Z682 u110 110),Z4085,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1383,(R u57 (R u43 Z2067 43) 57),(R Z2907 u128 128)⟩,⟨⟨Z882,Z4161,Z882,Z882⟩,Z1491,Z2339,Z3331⟩,⟨Z1037,Z1586,Z2633,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3794,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1093 70),(R u1 Z1656 1),Z2678⟩,⟨⟨(R u44 Z542 44),Z4036,(R u44 Z542 44),(R u44 Z542 44)⟩,(R u121 Z1255 121),(R u70 Z1935 70),Z2820⟩,⟨⟨(R u71 Z732 71),Z4107,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1409,(R (R Z2167 u108 108) u122 122),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨Z931,Z1523,Z2412,Z3415⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3830,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1129 7),(R (R Z1744 u66 66) u114 114),Z2707⟩,⟨⟨Z599,Z4055,Z599,Z599⟩,(R Z1318 u122 122),Z1979,Z2845⟩,⟨⟨(R Z787 u72 72),(R (R Z4133 u50 50) u114 114),(R Z787 u72 72),(R Z787 u72 72)⟩,Z1427,(R u44 (R u43 Z2233 43) 44),(R (R Z3180 u58 58) u64 64)⟩,⟨Z976,Z1544,(R (R (R Z2484 u108 108) u110 110) u128 128),Z3505⟩⟩,⟨⟨⟨Z431,Z3874,Z431,Z431⟩,Z1174,Z1828,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z642 6),Z4072,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1371 u123 123),Z2039,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z834 65),(R (R Z4149 u50 50) u114 114),(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1476 u125 125),Z2313,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z999,Z1571,Z2594,Z3574⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4019,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1210 u72 72),Z1881,Z2794⟩,⟨⟨(R u7 Z695 7),Z4089,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1387,(R u57 (R u43 Z2076 43) 57),(R Z2911 u128 128)⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4165,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1497,Z2346,Z3341⟩,⟨Z1045,(R Z1609 u64 64),Z2643,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3733,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1063 6),Z1618,Z2652⟩,⟨⟨(R Z495 u3 3),(R (R Z4025 u50 50) u114 114),(R Z495 u3 3),(R Z495 u3 3)⟩,Z1216,Z1890,(R Z2805 u114 114)⟩,⟨⟨(R u7 Z704 7),(R (R Z4095 u50 50) u114 114),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1392,(R u121 Z2096 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z905,Z1510,Z2385,Z3375⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3810,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),(R u65 Z1679 65),Z2683⟩,⟨⟨Z565,Z4042,Z565,Z565⟩,Z1269,(R u70 Z1950 70),Z2833⟩,⟨⟨(R Z761 u8 8),Z4112,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1414,(R u43 Z2181 43),(R u57 Z3111 57)⟩,⟨Z942,Z1530,(R Z2429 u107 107),Z3445⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3841,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1146 71),(R u43 Z1763 43),Z2725⟩,⟨⟨Z612,Z4060,Z612,Z612⟩,Z1327,(R u71 Z1997 71),Z2853⟩,⟨⟨(R u1 Z802 1),Z4138,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1451,(R u44 Z2240 44),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨Z981,Z1553,(R u57 Z2499 57),Z3521⟩⟩,⟨⟨⟨Z450,Z3880,Z450,Z450⟩,(R Z1189 u8 8),(R Z1847 u108 108),Z2761⟩,⟨⟨(R u6 Z653 6),Z4077,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1376,Z2049,Z2886⟩,⟨⟨Z847,Z4154,Z847,Z847⟩,Z1481,(R (R Z2325 u110 110) u125 125),Z3317⟩,⟨Z1004,Z1578,(R Z2618 u59 59),Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3756,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1071 6),Z1634,Z2656⟩,⟨⟨Z512,Z4029,Z512,Z512⟩,(R u57 Z1226 57),(R Z1901 u69 69),Z2811⟩,⟨⟨(R u71 Z720 71),Z4099,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1402,(R u121 Z2109 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R Z919 u3 3),Z1514,(R u43 Z2394 43),Z3382⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3818,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1116 7),Z1687,Z2693⟩,⟨⟨(R Z576 u108 108),Z4046,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1295 u58 58),(R u7 Z1967 7),Z2837⟩,⟨⟨Z772,Z4117,Z772,Z772⟩,Z1418,(R u44 (R u43 Z2226 43) 44),(R u57 Z3118 57)⟩,⟨(R Z949 u67 67),Z1534,(R Z2434 u107 107),Z3472⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3860,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1153 71),Z1784,Z2736⟩,⟨⟨Z622,Z4064,Z622,Z622⟩,(R Z1347 u59 59),(R u71 Z2003 71),Z2857⟩,⟨⟨(R u1 Z811 1),Z4142,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1459,Z2276,(R (R Z3232 u59 59) u64 64)⟩,⟨Z989,Z1563,(R u57 Z2506 57),Z3551⟩⟩,⟨⟨⟨Z459,Z3884,Z459,Z459⟩,Z1194,Z1852,(R Z2776 u50 50)⟩,⟨⟨(R u70 Z670 70),Z4082,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1380,(R Z2060 u72 72),Z2897⟩,⟨⟨Z872,Z4158,Z872,Z872⟩,Z1487,Z2332,Z3321⟩,⟨Z1032,Z1583,Z2626,Z3613⟩⟩⟩,⟨⟨⟨⟨Z187,Z3787,Z187,Z187⟩,(R u70 Z1086 70),(R Z1638 u128 128),Z2666⟩,⟨⟨Z527,Z4033,Z527,Z527⟩,(R u121 Z1249 121),(R u6 Z1920 6),Z2815⟩,⟨⟨(R u71 Z727 71),Z4104,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1406,(R (R (R Z2164 u108 108) u110 110) u122 122),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨Z926,Z1519,(R u43 Z2401 43),Z3388⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3827,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),Z1730,(R Z2697 u114 114)⟩,⟨⟨Z580,Z4050,Z580,Z580⟩,Z1306,(R u7 Z1976 7),Z2841⟩,⟨⟨Z781,Z4121,Z781,Z781⟩,Z1422,(R u44 (R u43 Z2230 43) 44),Z3158⟩,⟨Z956,Z1540,Z2470,Z3495⟩⟩,⟨⟨⟨Z417,Z3866,Z417,Z417⟩,Z1163,(R (R Z1798 u67 67) u107 107),Z2745⟩,⟨⟨(R u6 Z635 6),Z4069,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1360,Z2028,Z2863⟩,⟨⟨(R u65 Z828 65),Z4146,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1466,Z2297,(R (R Z3236 u59 59) u64 64)⟩,⟨Z993,Z1567,(R u121 Z2531 121),Z3568⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4016,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1202,Z1866,Z2787⟩,⟨⟨Z686,Z4086,Z686,Z686⟩,Z1384,(R u57 Z2070 57),Z2908⟩,⟨⟨(R Z892 u66 66),Z4162,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1492,Z2341,Z3333⟩,⟨Z1039,Z1587,Z2639,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3801,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1095 70),(R u65 Z1670 65),Z2679⟩,⟨⟨Z554,Z4037,Z554,Z554⟩,(R u121 Z1257 121),(R u70 Z1938 70),Z2821⟩,⟨⟨Z735,Z4108,Z735,Z735⟩,Z1410,(R (R Z2168 u110 110) u122 122),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨Z933,Z1525,Z2416,Z3417⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3833,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1130 7),(R (R Z1745 u66 66) u114 114),Z2721⟩,⟨⟨(R Z601 u5 5),(R (R Z4056 u50 50) u114 114),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1319 u122 122),(R u71 Z1988 71),Z2846⟩,⟨⟨(R Z789 u72 72),Z4134,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1428,(R u44 Z2235 44),(R (R Z3181 u58 58) u64 64)⟩,⟨Z977,Z1547,(R (R Z2485 u110 110) u128 128),Z3510⟩⟩,⟨⟨⟨Z433,Z3875,Z433,Z433⟩,Z1178,Z1832,(R Z2751 u125 125)⟩,⟨⟨(R u6 Z644 6),Z4073,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1372 u123 123),Z2042,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z835 65),(R (R Z4150 u50 50) u114 114),(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1477 u125 125),Z2315,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z1000,Z1572,Z2607,Z3575⟩⟩,⟨⟨⟨Z474,Z4020,Z474,Z474⟩,(R Z1212 u72 72),Z1883,(R Z2800 u114 114)⟩,⟨⟨(R u7 Z697 7),Z4090,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1388,(R u57 (R u43 Z2078 43) 57),(R u57 Z2923 57)⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4166,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1499,Z2348,Z3351⟩,⟨Z1048,(R Z1610 u64 64),(R Z2644 u123 123),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1065 6),Z1619,Z2653⟩,⟨⟨Z501,Z4026,Z501,Z501⟩,(R u57 Z1220 57),Z1892,Z2806⟩,⟨⟨(R u7 Z706 7),Z4096,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1393,(R u121 Z2098 121),(R u121 Z2942 121)⟩,⟨Z907,Z1511,(R u43 Z2388 43),Z3376⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3811,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1103 70),(R u65 Z1681 65),Z2690⟩,⟨⟨Z567,Z4043,Z567,Z567⟩,(R Z1291 u58 58),(R Z1952 u110 110),Z2834⟩,⟨⟨Z766,Z4114,Z766,Z766⟩,Z1415,(R (R u43 Z2196 43) u59 59),(R u57 Z3112 57)⟩,⟨(R Z945 u67 67),Z1531,(R Z2430 u107 107),Z3446⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3854,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1148 71),Z1773,Z2726⟩,⟨⟨Z616,Z4061,Z616,Z616⟩,(R Z1344 u59 59),(R u71 Z1999 71),Z2854⟩,⟨⟨(R u1 Z804 1),Z4139,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1453,(R u44 Z2241 44),(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨Z983,Z1555,(R u57 Z2502 57),Z3524⟩⟩,⟨⟨⟨Z451,Z3881,Z451,Z451⟩,Z1190,(R Z1849 u108 108),Z2762⟩,⟨⟨(R u70 Z661 70),Z4078,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1377,Z2051,Z2888⟩,⟨⟨Z856,Z4155,Z856,Z856⟩,Z1482,(R (R Z2326 u110 110) u125 125),Z3318⟩,⟨Z1022,Z1579,(R Z2619 u59 59),Z3593⟩⟩⟩,⟨⟨⟨⟨Z141,Z3763,Z141,Z141⟩,(R u6 Z1073 6),(R Z1635 u128 128),Z2657⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4030,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u57 Z1229 57),Z1905,Z2812⟩,⟨⟨(R u71 Z721 71),Z4100,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1403,Z2117,Z3052⟩,⟨(R Z921 u3 3),Z1516,Z2396,Z3384⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3823,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1118 7),Z1720,(R Z2694 u114 114)⟩,⟨⟨(R Z577 u108 108),Z4047,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1298,(R u7 Z1971 7),Z2838⟩,⟨⟨Z775,Z4118,Z775,Z775⟩,Z1419,(R u44 (R u43 Z2227 43) 44),(R u57 Z3122 57)⟩,⟨(R Z950 u67 67),Z1535,Z2435,Z3488⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3861,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1155 71),(R (R Z1794 u67 67) u107 107),Z2738⟩,⟨⟨Z625,Z4065,Z625,Z625⟩,(R Z1348 u59 59),(R u71 Z2004 71),Z2858⟩,⟨⟨(R u65 Z821 65),Z4143,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1460,Z2280,(R (R Z3233 u59 59) u64 64)⟩,⟨Z990,Z1564,(R u121 Z2525 121),Z3563⟩⟩,⟨⟨⟨Z460,Z3885,Z460,Z460⟩,Z1196,Z1857,Z2781⟩,⟨⟨(R u70 Z673 70),(R (R Z4083 u50 50) u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1381,(R Z2061 u72 72),Z2898⟩,⟨⟨Z873,Z4159,Z873,Z873⟩,Z1488,Z2335,Z3323⟩,⟨Z1034,Z1584,Z2627,Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3789,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1089 70),(R Z1639 u128 128),Z2667⟩,⟨⟨Z528,Z4034,Z528,Z528⟩,(R u121 Z1251 121),(R u6 Z1921 6),Z2817⟩,⟨⟨(R u71 Z729 71),Z4105,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1407,(R (R Z2165 u108 108) u110 110),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨Z928,Z1520,Z2410,Z3412⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3828,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1126 7),(R (R Z1742 u66 66) u114 114),(R Z2699 u114 114)⟩,⟨⟨Z590,Z4051,Z590,Z590⟩,Z1312,(R u7 Z1977 7),Z2843⟩,⟨⟨Z784,Z4122,Z784,Z784⟩,Z1423,(R u44 (R u43 Z2231 43) 44),Z3178⟩,⟨Z964,Z1541,(R (R (R Z2482 u108 108) u110 110) u128 128),Z3498⟩⟩,⟨⟨⟨Z421,Z3868,Z421,Z421⟩,Z1168,Z1799,(R Z2747 u125 125)⟩,⟨⟨(R u6 Z638 6),(R (R Z4070 u50 50) u114 114),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1365,(R Z2033 u8 8),Z2871⟩,⟨⟨(R u65 Z830 65),(R (R Z4147 u50 50) u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1468,Z2299,(R Z3237 u59 59)⟩,⟨Z996,Z1569,(R u121 Z2532 121),Z3570⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4017,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1204,Z1869,Z2788⟩,⟨⟨(R u7 Z691 7),Z4087,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1385,(R u57 Z2072 57),(R Z2909 u128 128)⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4163,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1494,Z2343,Z3335⟩,⟨Z1041,Z1598,(R Z2641 u123 123),Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3803,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1097 70),(R u65 Z1673 65),Z2680⟩,⟨⟨Z556,Z4039,Z556,Z556⟩,(R u121 Z1258 121),(R u70 Z1941 70),Z2823⟩,⟨⟨Z739,Z4109,Z739,Z739⟩,Z1411,(R (R (R Z2169 u108 108) u110 110) u122 122),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨Z935,Z1526,Z2418,Z3424⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3835,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1139 71),Z1746,Z2722⟩,⟨⟨(R Z602 u5 5),Z4057,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1320 u122 122),(R u71 Z1991 71),Z2847⟩,⟨⟨(R Z791 u72 72),Z4135,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1429,(R u44 Z2237 44),(R Z3183 u58 58)⟩,⟨Z978,Z1549,(R (R Z2486 u108 108) u128 128),Z3512⟩⟩,⟨⟨⟨Z437,Z3876,Z437,Z437⟩,Z1181,Z1837,(R Z2752 u125 125)⟩,⟨⟨(R u6 Z647 6),Z4074,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1373 u123 123),Z2043,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z837 65),(R (R Z4151 u50 50) u114 114),(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1478 u125 125),Z2317,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z1001,Z1573,Z2610,Z3577⟩⟩,⟨⟨⟨(R u43 Z484 43),Z4021,(R u43 Z484 43),(R u43 Z484 43)⟩,(R Z1213 u72 72),Z1884,(R Z2801 u114 114)⟩,⟨⟨(R u7 Z700 7),Z4091,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1389,(R u57 (R u43 Z2080 43) 57),(R u57 Z2926 57)⟩,⟨⟨Z898,Z4167,Z898,Z898⟩,Z1500,Z2351,Z3352⟩,⟨(R Z1051 u69 69),(R Z1612 u64 64),(R Z2645 u123 123),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1067 6),Z1621,Z2654⟩,⟨⟨Z503,Z4027,Z503,Z503⟩,(R u57 Z1223 57),Z1895,Z2807⟩,⟨⟨(R u71 Z714 71),Z4097,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1394,(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨Z913,Z1512,Z2390,Z3378⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3816,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1105,(R u65 Z1682 65),Z2691⟩,⟨⟨Z570,Z4044,Z570,Z570⟩,(R Z1292 u58 58),Z1958,Z2835⟩,⟨⟨Z768,Z4115,Z768,Z768⟩,Z1416,(R u44 (R u43 Z2224 43) 44),(R u57 Z3116 57)⟩,⟨(R Z947 u67 67),Z1532,(R Z2431 u107 107),Z3469⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3858,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1150 71),Z1775,Z2729⟩,⟨⟨Z618,Z4062,Z618,Z618⟩,(R Z1345 u59 59),(R u71 Z2000 71),Z2855⟩,⟨⟨(R u1 Z806 1),(R (R Z4140 u50 50) u114 114),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1456,(R u44 Z2242 44),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z984,Z1561,(R u57 Z2503 57),Z3545⟩⟩,⟨⟨⟨Z454,Z3882,Z454,Z454⟩,Z1191,(R Z1850 u108 108),Z2767⟩,⟨⟨(R u70 Z664 70),Z4079,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1378,Z2054,Z2891⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4156,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1485,(R (R Z2327 u110 110) u125 125),Z3319⟩,⟨(R Z1025 u5 5),Z1581,(R Z2620 u59 59),Z3596⟩⟩⟩,⟨⟨⟨⟨Z161,Z3784,Z161,Z161⟩,(R u6 Z1076 6),(R Z1636 u128 128),Z2664⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4031,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u57 Z1231 57),(R u6 Z1914 6),Z2813⟩,⟨⟨(R u71 Z723 71),Z4101,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1404,Z2124,(R u44 Z3072 44)⟩,⟨(R Z924 u3 3),Z1517,Z2398,Z3385⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3824,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),Z1721,(R Z2695 u114 114)⟩,⟨⟨(R Z578 u108 108),Z4048,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1301,(R u7 Z1973 7),Z2839⟩,⟨⟨Z777,Z4119,Z777,Z777⟩,Z1420,(R u44 (R u43 Z2228 43) 44),(R u57 Z3123 57)⟩,⟨Z951,Z1537,(R u44 Z2440 44),Z3489⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3862,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1156 71),(R (R Z1796 u67 67) u107 107),Z2739⟩,⟨⟨(R Z627 u69 69),Z4066,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1353,Z2005,Z2859⟩,⟨⟨(R u65 Z824 65),Z4144,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1462,Z2281,(R (R Z3234 u59 59) u64 64)⟩,⟨Z991,Z1565,(R u121 Z2528 121),Z3564⟩⟩,⟨⟨⟨Z463,Z3886,Z463,Z463⟩,Z1198,Z1860,Z2782⟩,⟨⟨(R u70 Z676 70),Z4084,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1382,Z2064,(R Z2906 u128 128)⟩,⟨⟨Z876,Z4160,Z876,Z876⟩,Z1490,Z2337,Z3325⟩,⟨Z1035,Z1585,Z2632,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3792,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1091 70),(R u1 Z1653 1),(R Z2670 u50 50)⟩,⟨⟨(R u44 Z540 44),Z4035,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u121 Z1252 121),(R u6 Z1925 6),Z2819⟩,⟨⟨(R u71 Z730 71),(R (R Z4106 u50 50) u114 114),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1408,(R (R (R Z2166 u108 108) u110 110) u122 122),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨Z929,Z1522,Z2411,Z3413⟩⟩,⟨⟨⟨Z368,Z3829,Z368,Z368⟩,(R u7 Z1127 7),(R (R Z1743 u66 66) u114 114),Z2700⟩,⟨⟨Z596,Z4052,Z596,Z596⟩,(R Z1317 u122 122),(R u7 Z1978 7),Z2844⟩,⟨⟨(R Z786 u72 72),Z4132,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1426,(R u44 (R u43 Z2232 43) 44),(R (R Z3179 u58 58) u64 64)⟩,⟨Z973,Z1543,(R (R Z2483 u108 108) u110 110),Z3501⟩⟩,⟨⟨⟨Z424,Z3873,Z424,Z424⟩,Z1170,(R u44 Z1804 44),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z641 6),Z4071,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1370 u123 123),Z2038,Z2875⟩,⟨⟨(R u65 Z832 65),(R (R Z4148 u50 50) u114 114),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1471,Z2302,Z3257⟩,⟨Z998,Z1570,(R Z2537 u114 114),Z3572⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4018,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1207,Z1880,Z2793⟩,⟨⟨(R u7 Z694 7),Z4088,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1386,(R u57 Z2074 57),(R Z2910 u128 128)⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4164,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1496,Z2345,Z3339⟩,⟨Z1043,Z1608,(R Z2642 u123 123),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3805,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1099 70),(R u65 Z1675 65),Z2681⟩,⟨⟨Z558,Z4040,Z558,Z558⟩,(R u121 Z1260 121),(R u70 Z1944 70),Z2824⟩,⟨⟨Z745,Z4110,Z745,Z745⟩,Z1412,(R u44 (R u43 Z2175 43) 44),(R u57 Z3106 57)⟩,⟨Z937,Z1528,Z2422,Z3441⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3837,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1142 71),(R u43 Z1754 43),Z2723⟩,⟨⟨Z609,Z4058,Z609,Z609⟩,(R Z1321 u122 122),(R u71 Z1993 71),Z2849⟩,⟨⟨(R u1 Z795 1),Z4136,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1430,(R u44 Z2238 44),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨Z979,Z1550,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3517⟩⟩,⟨⟨⟨Z440,Z3877,Z440,Z440⟩,(R Z1184 u8 8),Z1841,Z2753⟩,⟨⟨(R u6 Z648 6),Z4075,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1374 u123 123),Z2045,(R Z2884 u64 64)⟩,⟨⟨Z840,(R (R Z4152 u50 50) u114 114),Z840,Z840⟩,(R Z1479 u125 125),Z2320,(R (R Z3261 u125 125) u128 128)⟩,⟨Z1002,Z1575,(R Z2615 u59 59),Z3579⟩⟩,⟨⟨⟨(R u43 Z490 43),Z4023,(R u43 Z490 43),(R u43 Z490 43)⟩,(R Z1214 u72 72),Z1886,(R Z2802 u114 114)⟩,⟨⟨(R u7 Z701 7),Z4093,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1390,(R u57 Z2081 57),(R u57 Z2927 57)⟩,⟨Z900,Z1508,Z2382,Z3372⟩,⟨(R Z1053 u69 69),(R Z1613 u64 64),(R Z2646 u123 123),Z3718⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
