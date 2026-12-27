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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 109963645616186) (lf 141841429446674) (lf 141841429446674)) (lf 1450033) (lf 129207314784459) (lf 132507192090831)) (node (node (lf 88520954929301) (lf 138553901154406) (lf 88520954929301) (lf 88520954929301)) (lf 855785096552530070) (lf 981901281160872082) (lf 2072701)) (node (lf 106113677893785) (lf 855786745484361882) (lf 8523603999) (lf 3473719)) (node (lf 89464347826477860678582280) (lf 7084410014100092207262) (lf 136904835915945) (lf 3408255))) (node (node (node (lf 385055) (lf 126456722931776) (lf 385055) (lf 385055)) (lf 864788446912544936) (lf 15906513101) (lf 8855513644349823500462)) (node (lf 120409073885339) (lf 35737953542169) (lf 794649) (lf 17114710206)) (node (lf 15235063971) (lf 106115557187741) (lf 7181492323) (lf 3424599)) (node (lf 10994736874783114616866) (lf 869299194305118368) (lf 109412288176132714901618730) (lf 128653061865496))) (node (node (node (lf 12013756563) (lf 123159530176596) (lf 12013756563) (lf 12013756563)) (lf 12282388643) (lf 13893198023) (lf 1085498367919390896)) (node (lf 1286299) (lf 101717107875993) (lf 14698504347) (lf 3178765)) (node (lf 810742502202319010) (lf 9298023808194401697948) (lf 13208337187768711561254) (lf 3178861)) (node (lf 7315234853) (lf 117111747322053) (lf 68726792478765) (lf 131952670539816))) (node (node (node (lf 954862087519248530) (lf 1835104) (lf 954862087519248530) (lf 954862087519248530)) (lf 846777897163571364) (lf 1008921229322191048) (lf 2040040)) (node (lf 12819112095) (lf 94905178124558541550665770) (lf 16980385997) (lf 3195173)) (node (lf 127004935774371) (lf 106115691405495) (lf 1908841) (lf 3375481)) (node (lf 3154468903) (lf 128106595147973) (lf 1957999) (lf 138550545711156)))) (node (node (node (node (lf 13020446866) (lf 1523770) (lf 13020446866) (lf 13020446866)) (lf 62126769446957) (lf 129207314768067) (lf 132507192058031)) (node (node (lf 828750302635278484) (lf 138554169589866) (lf 828750302635278484) (lf 828750302635278484)) (lf 1515577) (lf 14295802005) (lf 1711436586065690684)) (node (lf 864779649745649816) (lf 33539064504365) (lf 140202833862863) (lf 3440955)) (node (lf 101716168319113) (lf 9371810785588483047582) (lf 132506789159081) (lf 3539327))) (node (node (node (lf 1695903) (lf 138551351017536) (lf 1695903) (lf 1695903)) (lf 1466419) (lf 1695823) (lf 1974385)) (node (lf 120409073868947) (lf 66524279119897) (lf 8120967253) (lf 3162371)) (node (lf 12013887651) (lf 139100906021045) (lf 7181459491) (lf 3490139)) (node (lf 129204227498147) (lf 5033746499) (lf 131407411962059) (lf 139648178307096))) (node (node (node (lf 29138736029715) (lf 131955623329876) (lf 29138736029715) (lf 29138736029715)) (lf 6863008549520194945170) (lf 16040714439) (lf 1007667)) (node (lf 12684861589) (lf 106115288703129) (lf 15101288661) (lf 3293453)) (node (lf 98967590600869) (lf 1564735) (lf 131407277777095) (lf 3309935)) (node (lf 12684992683) (lf 116561924391109) (lf 139104396091627) (lf 100067638165556))) (node (node (node (lf 3691175955) (lf 136354475212896) (lf 3691175955) (lf 3691175955)) (lf 846777897163456660) (lf 696403) (lf 16712007864)) (node (lf 14966579355) (lf 105016045559979) (lf 1008926177527169180) (lf 3457321)) (node (lf 100617059360931) (lf 106115691372719) (lf 66527500755017) (lf 3473785)) (node (lf 7449600047) (lf 1044949476249747652) (lf 62129856897103) (lf 109963377180726)))) (node (node (node (node (lf 13423018121) (lf 136351925076026) (lf 13423018121) (lf 13423018121)) (lf 132503030849709) (lf 7315497035) (lf 131407411994831)) (node (node (lf 1269787) (lf 139654083887216) (lf 1269787) (lf 1269787)) (lf 66524279136309) (lf 6376022039) (lf 2089087)) (node (lf 2885984291) (lf 35738221977645) (lf 1144037465621479630) (lf 3408193)) (node (lf 8560081976655523119240) (lf 11806208975238779568176) (lf 1117020816129196200) (lf 102264782405656))) (node (node (node (lf 1543675923) (lf 123158724870216) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 6375989323) (lf 13577312605488242360368)) (node (lf 2214830107) (lf 66524279021593) (lf 8120868889) (lf 3227907)) (node (lf 29139809902627) (lf 106115557138589) (lf 15772442819) (lf 3408231)) (node (lf 129205167022243) (lf 15235326147) (lf 1071986469458690250) (lf 105564391079976))) (node (node (node (lf 117108257235091) (lf 123159932829786) (lf 117108257235091) (lf 117108257235091)) (lf 11363446580124630417428) (lf 12396644407632502292552) (lf 1666398938913718322)) (node (lf 2214846487) (lf 136901614280857) (lf 14698586317) (lf 3244303)) (node (lf 30239724216359) (lf 69823350956087) (lf 131407143526567) (lf 3457393)) (node (lf 15906250925) (lf 6912860231) (lf 139104127639725) (lf 116560312827956))) (node (node (node (lf 100615582834835) (lf 1917034) (lf 100615582834835) (lf 100615582834835)) (lf 11437233557518980268054) (lf 679955) (lf 8389615707)) (node (lf 1318945) (lf 105015911276715) (lf 1826911) (lf 3309867)) (node (lf 819750800968704162) (lf 140200686117023) (lf 66528037642281) (lf 3375485)) (node (lf 16040468655) (lf 1044949476249731208) (lf 69826438324327) (lf 1490998)))) (node (node (node (node (lf 1417373) (lf 116561118134336) (lf 1417373) (lf 1417373)) (lf 106114751766697) (lf 1679563) (lf 140203773452495)) (node (lf 10404224882845128286226) (lf 31339772715033) (lf 991317) (lf 1720444884026638398)) (node (lf 6644097059) (lf 68723570810925) (lf 1144036915530023070) (lf 3178833)) (node (lf 1400875) (lf 106115691389105) (lf 61030211084331) (lf 119856968712216))) (node (node (node (lf 12013707411) (lf 131954818023496) (lf 12013707411) (lf 12013707411)) (lf 12550840499) (lf 7449862223) (lf 132507057856689)) (node (lf 4093911069) (lf 136901614297269) (lf 14967070931) (lf 3547567)) (node (lf 95119098552483) (lf 139100905971885) (lf 61029808365607) (lf 3211625)) (node (lf 1417261) (lf 8338874188302428700867) (lf 1071985919098699946) (lf 123156577386536))) (node (node (node (lf 117110136316053) (lf 131956025983066) (lf 117110136316053) (lf 117110136316053)) (lf 99517816152213) (lf 132506252353743) (lf 15168323762)) (node (lf 6375596055) (lf 136901614182553) (lf 16980336797) (lf 3195163)) (node (lf 56628540203047) (lf 69823216705583) (lf 8781695141208057757862) (lf 3424627)) (node (lf 8707709976289488486564) (lf 127007486173379) (lf 1135039063399415980) (lf 126455917625396))) (node (node (node (lf 100066162573463) (lf 2080894) (lf 100066162573463) (lf 100066162573463)) (lf 105015777091735) (lf 14295916739) (lf 8523833403)) (node (lf 106113677910173) (lf 855787295844221098) (lf 8523604059) (lf 3424565)) (node (lf 1384489) (lf 140200551866543) (lf 136905372803303) (lf 3473789)) (node (lf 12819226791) (lf 58829979639883) (lf 69826438291503) (lf 136351656640566))))) (node (node (node (node (node (lf 1335443) (lf 116560715481146) (lf 1335443) (lf 1335443)) (lf 35737416622121) (lf 120410416439491) (lf 132507192090799)) (node (node (lf 101715094446217) (lf 139653412798566) (lf 101715094446217) (lf 101715094446217)) (lf 828762948696850582) (lf 1744981) (lf 208915598884972)) (node (lf 123705863938201) (lf 1548349) (lf 123710025195727) (lf 3522871)) (node (lf 101716168335525) (lf 9371810785588751548590) (lf 128108608430249) (lf 3441023))) (node (node (node (lf 647199) (lf 128655746220096) (lf 647199) (lf 647199)) (lf 1080961229026328744) (lf 1679557) (lf 9372026984762365821102)) (node (lf 102815008776339) (lf 66524816023605) (lf 991305) (lf 17114579134)) (node (lf 11476983971) (lf 139101174472891) (lf 6913024067) (lf 3359067)) (node (lf 102816082665643) (lf 869299194305052832) (lf 131407546245323) (lf 131951596797976))) (node (node (node (lf 14161240211) (lf 1736788) (lf 14161240211) (lf 14161240211)) (lf 12282388627) (lf 14966972619) (lf 1085498367650955440)) (node (lf 10805813397) (lf 136901614297257) (lf 122610245066907) (lf 3195149)) (node (lf 94569275629730) (lf 9298023808194401632412) (lf 13208364209916567142438) (lf 3309933)) (node (lf 7315365933) (lf 954875284611965122) (lf 68727060930637) (lf 136350717116456))) (node (node (node (lf 954862087519273109) (lf 126458870415456) (lf 954862087519273109) (lf 954862087519273109)) (lf 846777897163571348) (lf 1080978823360118984) (lf 16712007864)) (node (lf 14966595743) (lf 94905178124558541550665754) (lf 16980385949) (lf 3227941)) (node (lf 100617059377319) (lf 106115691405487) (lf 66528037642343) (lf 3408249)) (node (lf 7449468971) (lf 114912455614601) (lf 62129856929895) (lf 139650057355316)))) (node (node (node (node (lf 145140366901257) (lf 126456320278586) (lf 145140366901257) (lf 145140366901257)) (lf 62126769446953) (lf 981897982156300482) (lf 140203907735759)) (node (node (lf 828746454143238280) (lf 139653681234026) (lf 828746454143238280) (lf 828746454143238280)) (lf 35737953558581) (lf 117112082825364) (lf 208915598770236)) (node (lf 1008894837821505688) (lf 68723570860085) (lf 140202833862815) (lf 3522875)) (node (lf 128105521160357) (lf 9371806279240076607646) (lf 136904835670185) (lf 92369177608216))) (node (node (node (lf 1695919) (lf 139650862661696) (lf 1695919) (lf 1695919)) (lf 3691421747) (lf 5436465227) (lf 62129856946225)) (node (lf 837756402579759250) (lf 35737953443865) (lf 6510256153) (lf 3187075)) (node (lf 15235113123) (lf 139100906021037) (lf 15772475619) (lf 3318163)) (node (lf 129205167038635) (lf 13356277955) (lf 131407411962027) (lf 98967321215016))) (node (node (node (lf 46732801155093) (lf 136353669906516) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 16040845519) (lf 811091)) (node (lf 1286293) (lf 136902151184565) (lf 15101288653) (lf 3326221)) (node (lf 1368103) (lf 35738356244535) (lf 131407277777063) (lf 3375473)) (node (lf 15906218155) (lf 1630279) (lf 132507057873101) (lf 102266661453876))) (node (node (node (lf 3691241495) (lf 138553498501216) (lf 3691241495) (lf 3691241495)) (lf 1499191) (lf 6107603027) (lf 16712007864)) (node (lf 12819095703) (lf 105016045559963) (lf 1135030266031079580) (lf 3162411)) (node (lf 127005338427555) (lf 106115691372703) (lf 66527500754985) (lf 3539321)) (node (lf 11879702699) (lf 936859236700815496) (lf 62129856897071) (lf 116560447045686)))) (node (node (node (node (lf 13423149193) (lf 138550948364346) (lf 13423149193) (lf 13423149193)) (lf 106114751783081) (lf 7315529805) (lf 131407411994799)) (node (node (lf 50031738724379) (lf 138555109113976) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558569) (lf 1540282755110715414) (lf 1720444884832075870)) (node (lf 6644080675) (lf 68723839311925) (lf 1008928926708908190) (lf 3440961)) (node (lf 8560118005452542083208) (lf 11806208975238779568160) (lf 1117024664621220008) (lf 105563317338136))) (node (node (node (lf 1812111379) (lf 1638472) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 7449731147) (lf 13577312604388730732592)) (node (lf 1946378261) (lf 106115288719541) (lf 1794139) (lf 3416479)) (node (lf 29140078370853) (lf 139101174472885) (lf 15772442787) (lf 3424615)) (node (lf 837765199746654370) (lf 13624729795) (lf 1071986469458690218) (lf 109962437656616))) (node (node (node (lf 117110136283283) (lf 1785946) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608667668) (lf 114912858317001) (lf 1859795)) (node (lf 4228128799) (lf 106115288604825) (lf 16980336853) (lf 3293455)) (node (lf 56628003282983) (lf 69823350956079) (lf 131407143297191) (lf 3482023)) (node (lf 12684992677) (lf 113812943986883) (lf 139104396091597) (lf 119858847760436))) (node (node (node (lf 100615985504407) (lf 1966192) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835849238) (lf 6107586627) (lf 8389615675)) (node (lf 35736342749209) (lf 105015911276699) (lf 6510338139) (lf 3211569)) (node (lf 1035923583082487970) (lf 105015911309487) (lf 62129453998121) (lf 3391869)) (node (lf 11745452199) (lf 1663051) (lf 69826438324303) (lf 126456051843126)))) (node (node (node (node (lf 1679517) (lf 119859653066816) (lf 1679517) (lf 1679517)) (lf 132503030833321) (lf 15906480331) (lf 140203773452463)) (node (lf 10404368998033204142098) (lf 66524279136297) (lf 696345) (lf 14093884496544365527102)) (node (lf 11208532131) (lf 68723570810909) (lf 1843297) (lf 3211601)) (node (lf 58827831877675) (lf 106115691389089) (lf 109412288176133265261609034) (lf 123155503644696))) (node (node (node (lf 14161191059) (lf 138551887888456) (lf 14161191059) (lf 14161191059)) (lf 12148170915) (lf 14027448519) (lf 1085498367919587536)) (node (lf 10805813403) (lf 106115288719529) (lf 14967070923) (lf 3383707)) (node (lf 99517145063587) (lf 139100905971869) (lf 56631493189671) (lf 3359083)) (node (lf 3020251173) (lf 112713432342723) (lf 1941613) (lf 1376296))) (node (node (node (lf 117110136348821) (lf 136354072559706) (lf 117110136348821) (lf 117110136348821)) (lf 103916265447573) (lf 123709085556937) (lf 2039929)) (node (lf 6375858207) (lf 7084382990303170461848) (lf 15101239501) (lf 3211553)) (node (lf 10846928735012546469922) (lf 69823216705567) (lf 1044962122311188646) (lf 3473779)) (node (lf 1433647) (lf 113263121064130) (lf 1080994218401956012) (lf 128654940913716))) (node (node (node (lf 100066162565266) (lf 128658296356966) (lf 100066162565266) (lf 100066162565266)) (lf 105015642841239) (lf 14295916691) (lf 8255266907)) (node (lf 106113677910169) (lf 855787295844221082) (lf 69825364451407) (lf 3359031)) (node (lf 26940786663461) (lf 140200551866527) (lf 132506789404873) (lf 3539325)) (node (lf 16040452263) (lf 58829979607107) (lf 110620845065368920025317422) (lf 138550679928886))))) (node (node (node (node (node (lf 1597587) (lf 119859250413626) (lf 1597587) (lf 1597587)) (lf 62125695688745) (lf 129206509461699) (lf 140203907735783)) (node (node (lf 101715631349897) (lf 131957099724906) (lf 101715631349897) (lf 101715631349897)) (lf 855785096552431766) (lf 14295916741) (lf 1711436586065690684)) (node (lf 123708011454621) (lf 35738222026805) (lf 140202833862875) (lf 3359035)) (node (lf 128104447402149) (lf 9371810785588751548574) (lf 136905372803273) (lf 3473791))) (node (node (node (lf 148439304618014) (lf 131954281152576) (lf 148439304618014) (lf 148439304618014)) (lf 1080969475564880044) (lf 15906480325) (lf 9372026984762097385646)) (node (lf 120407194820755) (lf 31339638497305) (lf 598041) (lf 140203706269886)) (node (lf 12013854883) (lf 103916399665325) (lf 6913024035) (lf 3391835)) (node (lf 129204361732267) (lf 869299194036617376) (lf 131407546245291) (lf 136349643374616))) (node (node (node (lf 7748434236364146507923) (lf 126458065109076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824099) (lf 16040714443) (lf 1085497268139327664)) (node (lf 12684894365) (lf 136901614297241) (lf 122610245001371) (lf 3244301)) (node (lf 98967322140834) (lf 9298010295745849426076) (lf 13208364209366475784230) (lf 3162479)) (node (lf 11879686315) (lf 112163609419970) (lf 68727060930605) (lf 138549740404776))) (node (node (node (lf 1237015) (lf 128657893703776) (lf 1237015) (lf 1237015)) (lf 828761849185206420) (lf 1080987069898670284) (lf 2039992)) (node (lf 10671579287) (lf 94905178115550791936065562) (lf 16980287693) (lf 3162407)) (node (lf 127005338443943) (lf 106115691405471) (lf 62129454243913) (lf 3424633)) (node (lf 4228243495) (lf 128107132035269) (lf 69826572574827) (lf 102266795671606)))) (node (node (node (node (lf 110512261243017) (lf 128655343566906) (lf 110512261243017) (lf 110512261243017)) (lf 11216124826914795126824) (lf 1053955576194228418) (lf 140203907735727)) (node (node (lf 828750302635278472) (lf 136355548954736) (lf 828750302635278472) (lf 828750302635278472)) (lf 31339772813353) (lf 778311) (lf 16980484285)) (node (lf 1008911880453079196) (lf 68723570860077) (lf 140202699612367) (lf 3350935)) (node (lf 6789194545579406164104) (lf 1581121) (lf 1117024664621465768) (lf 98966247473176))) (node (node (node (lf 13825851550) (lf 116561655005256) (lf 13825851550) (lf 13825851550)) (lf 3959857203) (lf 6376005711) (lf 13577312605488510992464)) (node (lf 981871590655615122) (lf 66524816023593) (lf 8120868937) (lf 3195139)) (node (lf 8338730055520019054755) (lf 139100906021021) (lf 15504007363) (lf 3514795)) (node (lf 102816082649251) (lf 13624713411) (lf 131407411765419) (lf 100066832859176))) (node (node (node (lf 10182981046451145187346) (lf 138552693194836) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11363464596172608782372) (lf 8781650092566125297862) (lf 811059)) (node (lf 1548445) (lf 101716973658265) (lf 16980386011) (lf 3162383)) (node (lf 30239321546787) (lf 69823350956091) (lf 128108608413863) (lf 3408241)) (node (lf 11879686309) (lf 6912811079) (lf 132507057873069) (lf 105565196386356))) (node (node (node (lf 10256632915856673923090) (lf 139653010145376) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11437260579666835947558) (lf 745555) (lf 8523849851)) (node (lf 14966579351) (lf 103916399648939) (lf 1135026967093543068) (lf 3195179)) (node (lf 127005875298467) (lf 140200686117047) (lf 57731273269289) (lf 3187075)) (node (lf 11879702695) (lf 1044945627757707400) (lf 69826572574799) (lf 119858981978166)))) (node (node (node (node (lf 368669) (lf 139650460008506) (lf 368669) (lf 368669)) (lf 132503030849705) (lf 14027432139) (lf 140203773485263)) (node (node (lf 50031738740763) (lf 139654620758136) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558553) (lf 794709) (lf 1720444884832075838)) (node (lf 2886000675) (lf 68723839311917) (lf 1144037465621479582) (lf 3522881)) (node (lf 8560118009301034123400) (lf 11806208975238511067168) (lf 1925227) (lf 109961363914776))) (node (node (node (lf 10134659219) (lf 126457259802696) (lf 10134659219) (lf 10134659219)) (lf 3691405347) (lf 6375989319) (lf 132507192074417)) (node (lf 4093878299) (lf 101717107974313) (lf 12765696389844703002698) (lf 3449251)) (node (lf 1315075283132653602) (lf 139101174472877) (lf 1053968771877191842) (lf 3457383)) (node (lf 1053937981860438178) (lf 15235342531) (lf 1071986469458493610) (lf 116559507521576))) (node (node (node (lf 99516339658901) (lf 126458467762266) (lf 99516339658901) (lf 99516339658901)) (lf 101716973740181) (lf 123709085573321) (lf 1859763)) (node (lf 6375596059) (lf 136902151184553) (lf 14698586269) (lf 3195157)) (node (lf 56628540153895) (lf 69823350956063) (lf 1071984270166999238) (lf 3359091)) (node (lf 15906218149) (lf 127007083520195) (lf 139104396091565) (lf 123157382692916))) (node (node (node (lf 100615985488019) (lf 2031736) (lf 100615985488019) (lf 100615985488019)) (lf 11437260579116744491030) (lf 6107586579) (lf 8523833451)) (node (lf 53330676293657) (lf 105015911211163) (lf 69825498701915) (lf 3375413)) (node (lf 1035927981531660455) (lf 105015911309471) (lf 66527500509225) (lf 3416479)) (node (lf 12819226795) (lf 50032947060803) (lf 69826438324271) (lf 128655075131446)))) (node (node (node (node (lf 1679533) (lf 123158187999296) (lf 1679533) (lf 1679533)) (lf 132504104607917) (lf 14027432133) (lf 9372026984762366017742)) (node (lf 102815008792731) (lf 66524279136281) (lf 794697) (lf 140203773386943)) (node (lf 11476967587) (lf 106115557187765) (lf 123709957996704) (lf 3342673)) (node (lf 58827831861283) (lf 7121298999747529801888) (lf 109411845445267746617638954) (lf 1245208))) (node (node (node (lf 10403111059) (lf 139651399532616) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 14966989007) (lf 1085498367919587504)) (node (lf 10537361557) (lf 106115288719513) (lf 14967070875) (lf 3178761)) (node (lf 99517413499043) (lf 7084401006900703232156) (lf 13208364209916567371846) (lf 3391851)) (node (lf 3288703013) (lf 117111478853827) (lf 68727060930667) (lf 126455112319016))) (node (node (node (lf 810733705035423890) (lf 138553095848026) (lf 810733705035423890) (lf 810733705035423890)) (lf 101716973625493) (lf 132506252353741) (lf 8121032761)) (node (lf 10805829787) (lf 9150449853405433495704) (lf 16980386005) (lf 3277089)) (node (lf 10847144907794660253730) (lf 69823216672815) (lf 1071984270166769830) (lf 3539315)) (node (lf 3288719399) (lf 126457663250626) (lf 1135037413930401964) (lf 131953475846196))) (node (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 105015642742935) (lf 14698569923) (lf 8255266875)) (node (lf 123705863954585) (lf 855787295844155546) (lf 69825364451359) (lf 3408183)) (node (lf 57727649128485) (lf 140200551833775) (lf 132506789404841) (lf 3359103)) (node (lf 16040583343) (lf 129206509478091) (lf 132507192090855) (lf 139650191573046))))) (node (node (node (node (node (lf 1597603) (lf 123157785346106) (lf 1597603) (lf 1597603)) (lf 35737416605737) (lf 129207314800843) (lf 132507192058063)) (node (node (lf 720660063086346376) (lf 136355146301546) (lf 720660063086346376) (lf 720660063086346376)) (lf 855784546461073558) (lf 117112149942421) (lf 208915598884924)) (node (lf 123708011454617) (lf 68723839311931) (lf 123710025195679) (lf 3391803)) (node (lf 101716168335497) (lf 9371810785588751483038) (lf 136905372803241) (lf 3506559))) (node (node (node (lf 1433759) (lf 136352327729216) (lf 1433759) (lf 1433759)) (lf 1080969475564880040) (lf 1941709) (lf 9372022478413690945710)) (node (lf 120409073901723) (lf 66524279119913) (lf 991257) (lf 140203706269886)) (node (lf 15235080355) (lf 103916399665309) (lf 7181459523) (lf 3440987)) (node (lf 102815948431523) (lf 869298094524989600) (lf 130307900137643) (lf 138548666662936))) (node (node (node (lf 1220629) (lf 128657088397396) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 14966972615) (lf 1007715)) (node (lf 1319069) (lf 106115288703145) (lf 999919527894007962) (lf 3260685)) (node (lf 98967590576290) (lf 9298023808193998979228) (lf 128108608643239) (lf 3285391)) (node (lf 11611234469) (lf 116561924366530) (lf 13429734148749316948012) (lf 139649252048936))) (node (node (node (lf 3691192343) (lf 131956428636256) (lf 3691192343) (lf 3691192343)) (lf 846776247694688404) (lf 1080987069898653896) (lf 16712007864)) (node (lf 12819095707) (lf 105016045559987) (lf 16980287645) (lf 3309863)) (node (lf 127005875314855) (lf 140200686117051) (lf 62129454243881) (lf 3449251)) (node (lf 7449468967) (lf 128106595131529) (lf 69826572574823) (lf 105565330604086)))) (node (node (node (node (lf 11275534473) (lf 131953878499386) (lf 11275534473) (lf 11275534473)) (lf 106114751783085) (lf 1053962173398221003) (lf 140203773485287)) (node (node (lf 828750302635262088) (lf 138554572243056) (lf 828750302635262088) (lf 828750302635262088)) (lf 31339772813337) (lf 778263) (lf 16980476092)) (node (lf 2617548835) (lf 68723570860061) (lf 140202699612319) (lf 3375425)) (node (lf 8560118009301034123428) (lf 96716463925156082222497824) (lf 1080992019110232232) (lf 100065759117336))) (node (node (node (lf 1204243) (lf 119860189937736) (lf 1204243) (lf 1204243)) (lf 3557187619) (lf 5302214727) (lf 13577312605488510992432)) (node (lf 981886983818403986) (lf 66524816023577) (lf 5704851481) (lf 3219847)) (node (lf 1351717) (lf 106115557138605) (lf 15504007331) (lf 3359079)) (node (lf 129205167055019) (lf 14161584323) (lf 129207851638955) (lf 102265856147496))) (node (node (node (lf 99516071190675) (lf 139652204838996) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608782356) (lf 62128917192777) (lf 679987)) (node (lf 1302559) (lf 136901614280873) (lf 15101288605) (lf 3211535)) (node (lf 56627600613411) (lf 35738356211743) (lf 131407143526599) (lf 3441009)) (node (lf 12685025453) (lf 6912794691) (lf 139104127639757) (lf 109963242962996))) (node (node (node (lf 87421443301523) (lf 1884262) (lf 87421443301523) (lf 87421443301523)) (lf 11437260579666835947542) (lf 680003) (lf 8389615723)) (node (lf 14966841503) (lf 103916399648923) (lf 1135030265628426396) (lf 3244331)) (node (lf 127005875364007) (lf 140200686117039) (lf 66528037642313) (lf 3219847)) (node (lf 12819243183) (lf 1044949476249747592) (lf 69826572574767) (lf 123157516910646)))) (node (node (node (node (lf 147339658756124) (lf 109964048269376) (lf 147339658756124) (lf 147339658756124)) (lf 132504104607919) (lf 13758980293) (lf 140203773485231)) (node (node (lf 50031738707987) (lf 139654889193596) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023607) (lf 696393) (lf 1720444884831944766)) (node (lf 3422871587) (lf 68723839311901) (lf 1144037465621381278) (lf 3547567)) (node (lf 8560118009301034107016) (lf 11806208974138999439392) (lf 61030211084363) (lf 116558433779736))) (node (node (node (lf 10403094675) (lf 128656283091016) (lf 10403094675) (lf 10403094675)) (lf 12282405043) (lf 7449731143) (lf 132507057856721)) (node (lf 2214830101) (lf 101717107974297) (lf 12765696389844703002650) (lf 3482023)) (node (lf 1315079681447600162) (lf 139101174472861) (lf 1892455) (lf 3539303)) (node (lf 1053944579064430763) (lf 15235375299) (lf 1062978719843958954) (lf 119858042454056))) (node (node (node (lf 117108525703317) (lf 128657491050586) (lf 117108525703317) (lf 117108525703317)) (lf 103915996995733) (lf 132505178595529) (lf 1728691)) (node (lf 4228112407) (lf 136902151184537) (lf 16980336845) (lf 3211543)) (node (lf 56628540137507) (lf 69823216705591) (lf 1071984270166999206) (lf 3391859)) (node (lf 15906349229) (lf 127007486189767) (lf 1135039063399416012) (lf 1474612))) (node (node (node (lf 86871620378770) (lf 2064508) (lf 86871620378770) (lf 86871620378770)) (lf 105015777091751) (lf 14698586323) (lf 8523833435)) (node (lf 10625756950164884652056) (lf 102816351084699) (lf 8523620447) (lf 3391797)) (node (lf 1035927981531652258) (lf 140200551866551) (lf 13282160193960348811304) (lf 3441021)) (node (lf 16040452267) (lf 58829979623499) (lf 69826438291535) (lf 131953610063926)))) (node (node (node (node (lf 13691617436) (lf 1572928) (lf 13691617436) (lf 13691617436)) (lf 132504104607913) (lf 1712333) (lf 9372026984762366017710)) (node (lf 102814874558611) (lf 35737953542185) (lf 991329) (lf 17114710238)) (node (lf 12013838499) (lf 106115557187757) (lf 1859683) (lf 3408215)) (node (lf 10994520702001000833058) (lf 869299194305118384) (lf 109412288176133265261412394) (lf 126454038577176))) (node (node (node (lf 12013723795) (lf 119860995244116) (lf 12013723795) (lf 12013723795)) (lf 12550856883) (lf 16040730831) (lf 8892402629997261095088)) (node (lf 12684861595) (lf 136902151184567) (lf 14698569883) (lf 3211529)) (node (lf 99517413531813) (lf 9298023808194401697964) (lf 13208364209916567371814) (lf 3457387)) (node (lf 7315267629) (lf 117111747289283) (lf 68726792478797) (lf 128654135607336))) (node (node (node (lf 954848893111279762) (lf 139652607492186) (lf 954848893111279762) (lf 954848893111279762)) (lf 103915996881045) (lf 132506252353737) (lf 206716307046456)) (node (lf 10805829783) (lf 1531963) (lf 15101239453) (lf 3178789)) (node (lf 100616656707747) (lf 69823216672799) (lf 1071983720075411622) (lf 3252619)) (node (lf 4228259887) (lf 1646665) (lf 1135039063399170220) (lf 136351522422836))) (node (node (node (lf 18143619768341) (lf 136354877866086) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552530086) (lf 14698569875) (lf 8255135803)) (node (lf 123708011454623) (lf 846779546229620890) (lf 8523604047) (lf 3424567)) (node (lf 89464347826477860678582308) (lf 140200551833759) (lf 136904835915977) (lf 3383707)) (node (lf 8781505959783715651750) (lf 129206375243971) (lf 140203907735787) (lf 105565599039546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x212e425849510d1 0x226624c849f1081 0x127c430484b9096 0x21bc2b188729137) (w 0x128c3f4489d90ea 0x127c2518830913f 0x228e15687ac9143 0x16424548a58fce)) (q (w 0x2409d8264914f 0x22ae0b3855a9153 0x16c2456c5630cbd 0x1dda457c3b1075a) (w 0x22ce34188b18d6a 0x1b3a45ac6cf0049 0x401286ad0ede 0x22e60ab8159116f))) (q (q (w 0x1a1245dc4030771 0xd5c34a48bd8626 0x22ae32a88aa917f 0x230611c831d05f5) (w 0x173e2e885cf003d 0x1bea461c72f0a79 0x9b43b088c58efe 0x1aa43b686c0918f)) (q (w 0x22464c001002e 0x16da465c5310a66 0x2466c5310812 0x178c29f48cf8d52) (w 0x5c35786c291a3 0xb2361c6cf0d5f 0x234e30b86cf8c2a 0x16e40eb841b003d)))) (q (q (q (w 0x91c00448d58b66 0x7a46cc24511af 0x173a46dc32d0656 0x135c00f48dd865a) (w 0x11fc23e800891bf 0x238e295865891c3 0x239635986f7049d 0x143c473c50d0059)) (q (w 0x23ae0aa826c91d3 0x1cd2476c06704dd 0x23be38087358ea6 0x22e603580691171) (w 0xb2478c60b0d3d 0xb2479c37b06f2 0x1dfc39d48f583fa 0x181c016473b8ee2))) (q (q (w 0x5842c0855a91ef 0x23ee0d885b891f3 0x9ba47ac44911e9 0x1bfc127839300fe) (w 0x1aec35a86f50e1e 0x23f6115877d0f06 0x16da47fc32f003d 0x3342758419084e)) (q (w 0x240e211801e9203 0x2416116830b0499 0x241e11b82b90505 0x1992484c7670f05) (w 0x1aec382490b857e 0x24363bf877c8e0b 0x244634a890f8ec2 0x7a489c2cf0ccd))))) (q (q (q (q (w 0x18340164915866a 0x24662f08556922f 0xa0248dc21f074d 0x1cc248ec2370566) (w 0x1dd43b946b38d66 0x247e34387630ee7 0x1a4a490c6050d41 0x1aee37a86bb0efa)) (q (w 0x1604491c2d50cc5 0x249e20384c6924b 0x194437a877f0ea9 0x1ade35b86e89253) (w 0xa02374c3070d0d 0x14fa495c2370572 0x8fc140492d8e6a 0x24c610f83a4925f))) (q (q (w 0x1b62499c5ed0d25 0x10e434a46d98ede 0x162c48949358d2e 0x1d943b38712926f) (w 0x1ad635a87649273 0x1bee37d877f0e1d 0x19822a2c5f10a89 0x242434a493b8b0a)) (q (w 0x22b42f389109213 0x24f62ea801e9223 0x199237bc7750ded 0x1bdc388493f8596) (w 0x250e15c86649283 0xb24a2c5790cc1 0x186434f494783f2 0x252e27b86969293)))) (q (q (q (w 0x253611f837705f5 0x24ba4a7c1670aad 0x22c437c492f86c2 0x25461b6891c9163) (w 0x1a1a49ec5d31279 0x17dc34949539162 0x255e054830092ab 0x131a4acc2b90ccd)) (q (w 0x19542d9495b8152 0x8e418e826092bb 0x246e163891a92bf 0x99a4b0c2c71261) (w 0xf3429e49638912 0x1c863b3872092cb 0x13dc4b3c3510d2d 0x25ae2ff869e92d3))) (q (q (w 0x1a0c4b6c90d0ee1 0x25c6295855492df 0x65a4b9c2d10cc9 0x7c431d49758432) (w 0x182447b49778c8a 0x25e61eb855491ef 0x2324bdc33304c5 0x1a8a4bec2d3020e)) (q (w 0x136446f497f86da 0x2606347833511bf 0x260e4c085d511bd 0x21cc41985730f75) (w 0x261e21183c6930b 0x17721e1c4230785 0x2626213801f09c6 0x1a7c351837111e9)))))) (q (q (q (q (q (w 0x263615d827e9317 0x1826304816b0aad 0x65219bc3371229 0x139c49e491582ce) (w 0x139419b493d8d1e 0x6419f493d927a 0x105c1e3433f8682 0xfdc4644341875a)) (q (w 0x12d4049809707f6 0x66e0cd819d096e 0x17ec369872b0e91 0x12c1274749804a) (w 0x26461898686931f 0x264e1a483030745 0x1d92355c6ab119d 0x1b0400b47659166))) (q (q (w 0x22ce2c185548d83 0xa8c11683050499 0x26561828392919f 0x18b43a5877f1185) (w 0x92461c3cd089e 0x1dbc35646c38d86 0x9b448486fe8d5b 0x265e1a5826e9213)) (q (w 0x11bc355499980ce 0x266e2f8853e88df 0x9ba319c44f0c65 0x13dc349499d8466) (w 0x26862f8853c933f 0xe4c35cc6b90e29 0x14d432c47158f12 0x269620684c69347)))) (q (q (q (w 0x157a4d3c16d0ab5 0xb0c14149a982da 0x26b62f286929357 0x18ba4d7c5e10c7d) (w 0x10c05649b18416 0x55410581809367 0xc0028534936b 0x26e629585b0936f)) (q (w 0x1e0c399c7670e65 0x1bfe3b386fe9377 0x259c4dec26d0f06 0x1acc3ab49bf86a2) (w 0x1ace0aa86510a7e 0x9424e0c1550a7d 0x19d44d642518096 0x270e2d58300935b))) (q (q (w 0x99a4e2c9b70cb1 0xd2435049c780a6 0x272e115824c9393 0x27362f185210a79) (w 0x1a4a4e7c7650cbd 0x274e34189d192da 0x23a4eac96d0d0d 0x8e417d49d780b2)) (q (w 0x1d2e3bf874a93b3 0x276e316877d8efa 0x1a1a374c6730dd1 0x131a4eec6730616) (w 0x195c20488cd05ee 0x1405489a493bf 0x19bc2de8682934b 0x1b46368802493c3))))) (q (q (q (q (w 0x22e613788b904d9 0x120600180070901 0x1d424f1c34d0d29 0x243c32f47518ea6) (w 0x279e0b0855693cb 0x1a5a4f4c2490cb1 0x243c34949e593ca 0x27ae46c8658921f)) (q (w 0x1a524f6c0410155 0x1c5c38149ef8cea 0x1ddc37f826e8e07 0x27ce090853493e3) (w 0x8ac4c8828b13e1 0x27d62d784c693e3 0x1a7a4fbc23f0cb1 0x19b434149f98c1e))) (q (q (w 0x27f6336899e93f7 0x1ea4ffc8ef04d9 0x2806046808f006a 0x1d12501c22d0499) (w 0xeb420647458eda 0x1b363b686cc940b 0x1f92503c36f0059 0xb2504c22d0456)) (q (w 0x18343214a0b86fa 0xde43504a0d842a 0x251c2ae4a0f8c1a 0x1d5e3ab86509423) (w 0x284e119834b04d9 0x10842304a158526 0xdac03982808843 0x984064805e942f)))) (q (q (q (w 0x16f43164a1984ca 0x286e22785e30aca 0xcf600d801d0679 0x287627084e3003d) (w 0x287e27384e5003d 0xbe417f83751365 0x269a4d9c23f0cb2 0x140434b49a78a5e)) (q (w 0xe0a511c35f1443 0x176a1c1c385004e 0xa1a1c2c01b0032 0xd343f34a2582da) (w 0x28a60b3827e944f 0x17624e2c0431389 0x23522ebc5d7003a 0x176618082f9017e))) (q (q (w 0x18bc34287730e99 0x28b622f86429457 0xb2517c46d107d 0x1d2c3974a3181da) (w 0x37405d810a8e5f 0x28ce08d81468e97 0xbe251ac44b0059 0x17c43494a378362)) (q (w 0x28ee071810a9473 0x23251ec6710d05 0x1df43174a3f801a 0x49409182f89483) (w 0x29162c5866a9487 0xbe2523c3230d1d 0x1ab4000495d92ba 0x292633686848d5b))))))) (q (q (q (q (q (q (w 0x2782525c161028d 0x31c00f4a4d92da 0x113c4ed89fc949f 0x29462de868493b7) (w 0x1b22051c0a30011 0xf6a364c0170e56 0x79c1364a538766 0xc6c34341e783d2)) (q (w 0x29560e581b48637 0xbe2366c6cd0049 0x173400f4a578356 0x180401645cb8b96) (w 0x3a417d4a598c06 0x2ee05d83a094b7 0x1be239ec7750e79 0x297612686f98ece))) (q (q (w 0x1cfa52fc00d011d 0xa3c476473f8ea6 0x2986203844c8ea7 0x16c2531c00d07dd) (w 0x2996203852b0c22 0x299e31e843f0c89 0x65c0ca81d51465 0x29a608d81769467)) (q (w 0xd1a535c4070b6d 0xa841c94a6d803a 0x8fc5144a6f81ea 0x1aa43b686de94e3) (w 0x148c2928001026a 0x281620b8a048d53 0x1a52539c2cb12bd 0x19b445e4a758cda)))) (q (q (q (w 0x23e629788f894ef 0x182245fc679117d 0xaf450b46098a5e 0x29e616c8a3e942f) (w 0x2912512c2411449 0x14842a24a7b85b2 0x269623f89a48a8b 0x23f24e2c0411389)) (q (w 0x19f40cd48fd851e 0x23ee29988fa8337 0x5a000c6b10001 0x1b1400b46b18d8e) (w 0x5e36580168d8b 0x1942012c6d30049 0x1d5432846c78eb6 0x1b4e3ac86508d97))) (q (q (w 0x1ca2328c75d0ca1 0x1c5c38547298e5a 0x1c5e3bf87228e17 0x1c1a365c77f0d95) (w 0x1dd439247078eea 0x1c963ba87568e47 0x1b92369c7670da5 0x1db437546e58eda)) (q (w 0x1b563b786d48dd7 0x1bb2370c76f0dc1 0x1d7c37146ed8ede 0x63af80008dc7) (w 0x92358c7470d61 0x1c3400b40258e56 0x9b437d8390802f 0x8cc1a5829302aa))))) (q (q (q (q (w 0x1cae12180088e1b 0xe5a0a0c1c70281 0x16e2396c0f50556 0xee23a3c5b10396) (w 0xa4c1c847558812 0x15fc33347578696 0x98c0e981428eb3 0x1d76029875b84ca)) (q (w 0x12ec26a8747003d 0x1fc4162879c8ebf 0x1db62b8865e8ecf 0x177a0a0c11d0281) (w 0x1f7a3b7c5b10e8e 0x1e923bac7d5093e 0x1f5a3bfc8690942 0x8f43ae486993ba))) (q (q (w 0xefc3b7475d8006 0x19cc4024a7d875a 0x13443af4a7f8ce2 0x8f423d86588ebf) (w 0x2a0e065848a9503 0x129c3cd4a8589d6 0x16f44384a87893e 0xaac149878e9513)) (q (w 0x1eb414a878a9517 0x8ec0a14a8b9516 0x982546c26304d2 0x2a3e11d86590242) (w 0x1552548c57110e9 0x3b403d4a938a5a 0x1dfe543877e952b 0xfaa54bc3bd07d5)))) (q (q (q (w 0x3b403b4a998782 0x11e429886589537 0x19cc3368814953b 0x14540148510953f) (w 0x14cc11d86588a23 0x2a8601385168a2b 0x1a5a551c44b0c4a 0x2a244394aa586ae)) (q (w 0x1ffc4b387e49513 0x14bc2968008954f 0x2aae2f1859a9553 0x289e34b8aa5144d) (w 0x2ab61a683570fcd 0x266a513ca27154d 0x19bc42b499b8a42 0x111c1ee4aa78ce2))) (q (q (w 0x1e7c50d8794955f 0x110c1dc4ab18f46 0x19bc4064ab3888e 0x15ec2aa4ab58ce6) (w 0x16e43a381b2956f 0x2aee01584431573 0x2af60d885cb0b65 0x4b255fc16b0abd)) (q (w 0x98a560c1f703f6 0x1762561c05b0662 0xc1c1c845d98362 0x6942da4ac58696) (w 0x2b1e119826c834b 0x2b2643684f310bd 0x2b2427b84f910a1 0x2b2e33c8a269593)))))) (q (q (q (q (q (w 0x201633c86771009 0x1eb63d582910f59 0x1eb414d82a70f91 0x2b361a6881e8f5b) (w 0x2b3e3d882a70f99 0x2b3c15682a30f55 0x214c2798860959f 0x24b60aa892c95a3)) (q (w 0x2a94569c7250f01 0x2b5e24a886095ab 0x19fc42f4ad99086 0xb5c3324adb8cf2) (w 0x2b7e116872495bb 0x1a3a386c20b0e19 0x139c27285cf066e 0x2b862bf8660866f))) (q (q (w 0x1992464c0971191 0xb143c94ae3858a 0x198a572c665057e 0x15e44374ae78af2) (w 0x21c44d685f110e6 0x207c15f83370cc6 0x2a94349834d0fe2 0x8143184ae98d2e)) (q (w 0x2bae250879c840b 0x1d9c3324aed95ba 0xe440bd826d15df 0xa7c1828a6f1406) (w 0x1ae4576881f069a 0x1e0c3c486f90dfe 0x8b444d887515d2 0x1eec43087d710f2)))) (q (q (q (w 0x2b2456d8ad910ee 0x2ba622483da95b7 0x9ba578c7810d25 0xb5c3354af386ae) (w 0x82c14f83908cd7 0x2bde35c878895eb 0x20b2537c94b14de 0x20c257cc495093a)) (q (w 0x2be657c8841092e 0xb8257dc0cd09d1 0x66e38487270336 0x11d42398095116d) (w 0x266e0aa899a8e4f 0xc2457ec1330499 0x2bfe10583908613 0x2bd63e18af51119))) (q (q (w 0x233e467817d0721 0x17c4487c90f0cbd 0x54c0a788b69603 0x2c1623987249607) (w 0x18b22bac5751065 0x173a583c44f0bca 0x2792584c68f09ce 0x24f2c34d055a)) (q (w 0xb5c3ce447588ea 0xc22585c665103e 0x17f42aa4309845a 0x2c3e2e7868e961b) (w 0x2b6c43b84d31085 0x2c46153887495b7 0x68417280330135 0xe8a04dc6d90dda))))) (q (q (q (q (w 0x19c3c54b1381c6 0x14cc0d485b2962b 0x2b9657287f0962f 0x1caa58cc5e71041) (w 0xd2c3fe472b8482 0x173c4c04b1b9056 0x125456d4b1d89b2 0x2c7e1b4802c95b7)) (q (w 0x2192590c1230365 0x2b6c4304b238be2 0x1f742f387d895b7 0x2c9e39a86c6964b) (w 0x1e04594c77313b9 0x21d2596c9351657 0x1d0c2e34b2f893e 0xd5c57247438d92))) (q (q (w 0x2b9659784a1069a 0xa9c598c66510e9 0x2cac34b4b338512 0x2a7c57284f7166b) (w 0x21e44308adb05be 0x2b964b6869695b7 0x12d259bc0c7011d 0x3d41c943f587ea)) (q (w 0x105423040f5860e 0x554463865e882b 0x2b6c3eb48c78ad6 0x2ce61a680f495b7) (w 0x812579c23315e5 0x1bb40d042058bde 0x2f401b805c9677 0x21bc4b88870817b)))) (q (q (q (w 0x2cf60b7855e92e3 0xb259fc16d0011 0x2d0e3088b418c26 0x14cc32c4b458abe) (w 0x233a5a4c241168f 0x90c32c48cf860a 0x147c29f4b4b88fe 0x2cbe5978860969b)) (q (w 0xf125a7c2a70f75 0x225a8c3ab07c2 0x10ec2324b5388f6 0x2d5e1a6869696ab) (w 0x2d662f2809b1169 0x20ca5adc5e710dd 0x1b243784b5d893a 0x1bc62b086668d93))) (q (q (w 0x263a5afc8b1049d 0x16143334b61854a 0x2d9645889dc96c7 0x2cea5b3c7730df9) (w 0x78c59dc8b50bca 0x24d434a813101aa 0x2da637c824e83c7 0xf120c0c1df0301)) (q (w 0x14fa0efc3ad082e 0x2c7a0a7c525029e 0x1714342441786d6 0x2ce2186c30d16d7) (w 0xa9c3b64b398556 0x20925b6c893111e 0x2bd2467c88d119e 0x233a57ac827060a)))))))) (q (q (q (q (q (q (q (w 0x134c40c48cf8d72 0x2dc61828afe96df 0x280c17181e305c1 0x1be4383890d0612) (w 0x78e38987110e1e 0x13e424c8b6f1035 0x2dbe1a68827069a 0x2dc45b9c4991031)) (q (w 0x2bd63b586b915ea 0x134c57a876d10e9 0x13e44398b6f10a6 0xa9c14f882695eb) (w 0x2dc457b869696df 0x205a5bac679069a 0x35459d4b778946 0x2cee19b887081ab))) (q (q (w 0x2cec5bcc4991085 0x1db43b0890d135a 0x5c38e4b3b854e 0x2cec43a401788a2) (w 0x1c9238ec87310ee 0x134c4294b3b8a42 0x1af40054b7b9086 0x13e424c8b7a8d7b)) (q (w 0x2c3c19a8a1c96f7 0x21d45bd8876866b 0x1be4467471d8e3a 0x279434b87830f12) (w 0x2dbc33c8825069a 0x233c5ba881e919f 0x2dd441348cf96de 0x2bd45b788cf111a)))) (q (q (q (w 0x24e45b848cf96de 0x223c4148b6d069a 0x1c7638e8b6f119e 0x1a52467c4a31065) (w 0x17be33c83590bde 0x2dc249cc8cf10e9 0x138c19a41e383c6 0x1c6638c8450866b)) (q (w 0x21c238ec71d0f75 0x19c58549e5935a 0x1fc41ab828d04de 0x1bfc485838d045a) (w 0x21dc19a89e50f06 0x279638e8adb10e6 0x21cc40f829f16e9 0xecc22083da95eb))) (q (q (w 0x27964f28af496db 0x21c257ac4cd0fd9 0x22fc2f28b6f866a 0x2dbc29388b696eb) (w 0x1a40a8814d0da6 0x1bfc1378ac70922 0x2bd41ab8b750f06 0x8b428084ff09f2)) (q (w 0x1fc4146890b0cf2 0x54643b88731216 0x1a5409880b316b1 0x93c18482e30bde) (w 0x1be4383890d1406 0x2dc438987110e1e 0x206c1a68305053e 0x8b428084ff09f2))))) (q (q (q (q (w 0xa24332428d8cf2 0x21cc266828c8923 0xc1414f81e2851b 0xa344478829069a) (w 0x8b456d89e502a2 0x263a0a8c71d0cf2 0x5443dd41e38542 0xa36385877a82a3)) (q (w 0x149e3b887170969 0x21d43b68b290ec5 0x1c2e0a888731622 0x26c356872707e9) (w 0xb9405980330d5e 0x17b445a86ed0342 0xc2434989ad0262 0x1c5c4868905049e))) (q (q (w 0x1ddc3b886f90e0a 0xc2c33c822d13ba 0x21cc248835906b6 0x207a04dc679166a) (w 0x242c3f843f595ba 0x1bb61ab8acd0923 0x35238ec6791659 0xb8c2f786950262)) (q (w 0x2434482830905c2 0x1ddc3b886f90e0a 0x19e4116871d13ba 0xa9458540d58616) (w 0x21cc37680d5053e 0x26e0a8870b0136 0x1eea06ac1130269 0x874320409b8136)))) (q (q (q (w 0x4c627c88528227 0x155a0a8c4fb0d25 0x13ec4aa42a58bfa 0x1bb632a8ab88613) (w 0x23fa385c52111a1 0x8c4127471d9586 0xb0c0c940498092 0x794138472782ce)) (q (w 0x36c45a476d84de 0xb244af40db886a 0x36e35780da91a3 0x2c324aac2b904fd) (w 0xddc17c495f8a56 0xbfc0fa8a54931f 0x4540cf49dd93b2 0xc1c386411583c2))) (q (q (w 0xbec0e48300833f 0x239647286fc93cb 0xf72501c5e10c79 0x117c1f74ab98756) (w 0x1946381865095eb 0x1a3c19c833b1205 0xce419d801e9207 0xf3c1e888b69617)) (q (w 0x6c00c85dc916f 0x2c4602c8262961b 0x148c13880690001 0x38c0864b2d82aa) (w 0x2d661b386a2966b 0x155c2af857f07b5 0xfb45aa83f096df 0x22c06f810c96ab)))))) (q (q (q (q (q (w 0xf344e64b71811e 0x1d5e105875696eb 0x2dee33685e71455 0x19925bec15502fd) (w 0x14244784b7f85b2 0x3bc07482fc9703 0x2e1633689909707 0x9b24f1c67913c5)) (q (w 0x6bc2d94b8786a2 0xd740f386949713 0x58c1b4828486bb 0x2e2e28286a2850b) (w 0x1a625c6c2ed0365 0x2e41c84b8f8bc2 0x7c411140b9872a 0x178c29086b29723))) (q (q (w 0x197c36587608d67 0x1c0e38182709727 0x1a5a18cc31916d5 0x3661af826f01b2) (w 0x157a1afc5f30d99 0x2d7c34245f382e2 0x2e562c382da96d7 0x1ea5cbc5810ccd)) (q (w 0xd2c4ca4b9981be 0x1ac13749958516 0x2e6e115828b069e 0xe425cec1b505fd) (w 0x2e860bd8b9f8626 0x1bfc35c824d04da 0xa2c3c187890df2 0x2e8e18983510456)))) (q (q (q (w 0x2e960d783790601 0x16ca5d3c1fd0711 0x1dcc4c84ba983e6 0x155a5d6c7111757) (w 0x6f41c84baf8afa 0x2bf20dec311049a 0x113c31843118622 0x19bc59d444f8416)) (q (w 0x7760ee839095fb 0x45e08b810f0499 0x1a120eec1e503b9 0x41c1ce41e58ce6) (w 0x1dcc3884bb1857a 0x82c1898a2a9767 0x2ede0fc8172976b 0x1a9a112c1ef0449))) (q (q (w 0x16c25dcc6150a1a 0x16043934bbb8896 0x2ef627c86968e4f 0xddc3504bbf8cee) (w 0x27be2f889ee9783 0x2ea60b981fb1751 0x1da5e1c3170d0d 0x183c3504bc581ca)) (q (w 0x14ac3098b88978f 0x24165b289049713 0x29c25b2c5870cd1 0x15625e4c2bb06c2) (w 0x1a2a2acc52b0bfa 0x14ac2af468b8626 0x99c16781429797 0x3040564bcd84c6))))) (q (q (q (q (w 0x30e06183a2979f 0x2e325e8c1c70365 0x13e43494b8d8392 0x10941e24bd38cee) (w 0x33406082fc97ab 0x1f3438687ca97af 0x1eac3ec87c90fba 0x554033879e97b3)) (q (w 0xa1a5edc26d04de 0x9b25eec6a31536 0x2cfa5efc22b0516 0x2cfe2ab855507aa) (w 0x5c45f0c57d0bbd 0x106c1d985550abe 0x2411b82390dda 0x2f8e11e852b0476))) (q (q (w 0x2f9611d823d0011 0x1a825f3c21f0c89 0x1a8a5f4c61b06de 0x5942ab4beb86e2) (w 0x11ce239847497db 0x11d621380cd003d 0x3a394c7290f0d 0x1b023c3c2cf05a2)) (q (w 0x1a0c34385c3061e 0x244e2c08912861f 0x7a5f7c1d7003d 0x2fba5f8c325064e) (w 0x2fbe13282610192 0x17a5f9c1b10b6d 0x32c1e18bf5800a 0xa0c5db82808787)))) (q (q (q (w 0x2fe635c839097ef 0x1f9440a899b1019 0x2ff6161866297f7 0x1f925ffc21f0c79) (w 0x1b9c0ad4c01860e 0x2ae41f8415b804a 0x2b4c5df4ab987de 0x1bf44764ad388da)) (q (w 0x2f52602c7251807 0xec41e24c078762 0x302e1d883c69813 0x303639a878513f9) (w 0x1a4a607c313049d 0xbfa2cbc4b50b2e 0x6fc1c84c118152 0xed61da83dc837f))) (q (q (w 0x304e13280351431 0x231434b864911d9 0x10e43164649921a 0xc1c342442d885a) (w 0xaec51444398ce6 0x305623e86588c5b 0x305e1c481230601 0x93a139c29704e5)) (q (w 0x50a60cc3130456 0x8dc4aa4c1b8236 0x307e0a4812c983b 0x172610c9d50d29) (w 0x24fc02e4c23800a 0x8ac3a94c2595ba 0x309e1b6898c8ea7 0x297a614c3670d41))))))) (q (q (q (q (q (q (w 0x2672615c2cd00b2 0x57c13f499d8696 0x30be02c8266985b 0x50a618c1b10b65) (w 0x1c0c39b4c33823a 0x1cde09281708e07 0x99261ac30b0d09 0x1d5a61bc059059a)) (q (w 0xc2c5b54757860e 0x15cc5834c398ce6 0x304c0018bf6960f 0x9fa50cc2371432) (w 0x26b2609c23f06ee 0x5545ef4c3b89ee 0xa2c4e54c3d86a2 0xf45e249cb8626))) (q (q (w 0x25e64bc802c978b 0x30fe1f6843b07e1 0x2e325e8c11d17a1 0x7cc5904b8d8252) (w 0x263e11f898e9643 0x2f2a142c2bb0509 0x14cc5f94c418c1e 0x2a9633c8aa497e7)) (q (w 0xc2255fc52f157d 0x15945ba43098cee 0x30d63398c3496eb 0x2aea4d0c5211341) (w 0x19cc1864abb8896 0xc4614f8310861b 0x2b2a5abc67916ad 0xec453e4acb85be)))) (q (q (q (w 0x26e125809a94fb 0x187630e802b0c3d 0x1aca04dc6910135 0x7ec016461f8ace) (w 0x310e00681948d67 0x282a622c00d032d 0x3ac47a4a0b86fe 0x16ec2d88a88988f)) (q (w 0xfbc20e83c69893 0x31361ee8c4b87da 0x1882472c8e511d9 0x185c3504c4f83fa) (w 0x314e30a869e98a3 0x1aca62ac37d18a1 0x48c0b94c5781da 0xd1a62cc2c30602))) (q (q (w 0x58c13f4c5b8192 0x273659389cc98bb 0x131c060842309dd 0x185c0164c5f8682) (w 0xa541a580f498c3 0x1f243c687cb01eb 0xf40554c638f9a 0x319e00c84ee98cb)) (q (w 0x31a626380c10155 0x2f62635c0eb0701 0x2f663e687cb060e 0x10324cbc28b132d) (w 0x8cc3e44c6d8832 0x10cc3a44c6f8f96 0x1a5c34984b503d2 0x2d5a638c90d0e2e))))) (q (q (q (q (w 0x31d621c8c7392da 0x64a63bc5030059 0x25b421c4c7982c2 0x58c4c64c7b93c6) (w 0x27ec4b68966931b 0x19b44e94c7d8cda 0x31fe037800893a7 0x9d61ab823304e9)) (q (w 0x281a640c16b0059 0x16243224c8386e2 0x1d8c3b986e8990b 0x3226083851c990f) (w 0x82618a82090721 0x310a36fc6e50dbd 0x3bc0164c438b12 0x18fa646c1fd1917))) (q (q (w 0x28417f4c8f83de 0x31960728c649923 0x22649c61b0d4d 0x16042ab4c95848a) (w 0x1c20281b4992f 0x11041d9840a9933 0x2d9616a8b649937 0x15060aa856d0a81)) (q (w 0x135c26c8b0b161d 0x14cc0fa81b2993b 0x6ca64fc5b10b6a 0x32862db85b103ee) (w 0x328e447866d1121 0x3296336867710b9 0x329444b867110bd 0x32961a8869890bf)))) (q (q (q (w 0x241c15c80350eb5 0x7a653c2430006 0x5c2654c4db09be 0x156c5498cab83f6) (w 0x3bc52d4cad8caa 0x32be0608c6494b7 0xa0c2ad8c470aad 0x32c62e785b2988f)) (q (w 0x1b6a659c57f07d1 0xb2454646d58daa 0x2ecc21c4a8d80aa 0x75c0ea8268996b) (w 0x74c0668342996f 0x2c44132871d1973 0x321e643865e8e3b 0x118e28e841f08c5))) (q (q (w 0x209265dc297190d 0xa1a65ec89106a2 0xb265fc6a10d66 0x7541334cc18a1e) (w 0x3316585868f1987 0x22a2024c2a10091 0x11ee32b847908f6 0x22a626a84d1003d)) (q (w 0x15ec30383d70ab9 0x6ac050801e998f 0x2f3a664c2f905f6 0x2f3e17f82f901ce) (w 0x332e3dd856b10dd 0x39c19581a705f1 0x2e1a666c0ad003e 0x5361498235029a)))))) (q (q (q (q (q (w 0x1d220dfc1c3037d 0x9fa3a4c695126a 0xcac50f4ccf86c2 0x75c20d85de99a3) (w 0x194c47d85b311ba 0x334e1fb86c291bb 0xc86190831f003d 0x281a66ac61b0d41)) (q (w 0x1a7c35080ef0a12 0x335e00783ea940f 0xc3a66cc60b0059 0x24d427e8cdb8d9a) (w 0x1dcc186867f0d2e 0x1d8448685ef0ec6 0xc3433f8cda99bb 0x17b40a84cdb86b6))) (q (q (w 0x24342f78cdd19b6 0x19fc3b187610ee6 0x155c574855a99b7 0x337626f85ca95d3) (w 0x1e020dbc1c9036d 0x2c2a5d5c6951756 0xa743f34cdf89ca 0xa5c3c74ce1855e)) (q (w 0x2ff23c7cce10f26 0xcac52b4bfd8b16 0xe444a0824c94af 0x19b43bb89909283) (w 0xd4429c8baa99c3 0x1b7c09a45398cda 0x6f40bd813582ba 0xc4c0ee8391049a)))) (q (q (q (w 0x6f619888fe82f7 0x1a820eec1670505 0x24ba36fca0f19b2 0x17d41af48ff857a) (w 0x16c409581b286bf 0x8645274bab8b6a 0x293e16a839f0742 0x91411185c90369)) (q (w 0x3045eb82fb03d6 0x336621381d1003e 0x37412384cd0159 0x72c17e82f90e96) (w 0xe7c06382d7003e 0x33662138cd90746 0x43c0f081bb0269 0x4d61bb86a6821f))) (q (q (w 0x6ee0b7837d04fd 0x25e20f0c43b07b5 0x28f2671c55702de 0xcc40854ce58ee6) (w 0x8dc15a81dc8217 0x33a61058a2a99cf 0x33ae11b82b51451 0x1b125fccbf90ef5)) (q (w 0x74411046e38dc6 0xfaa676c6430c76 0x112c6464cef887e 0x33c60f78640991b) (w 0xe8a679cc470c59 0xbea67ac21d1476 0xdd40164cf786c2 0xc4c1c94cf986e6))))) (q (q (q (q (w 0x2ebe3028bae99f7 0x22aa67ec5090d3d 0x172455c58307aa 0xb267fc48b1506) (w 0x18343504d0186fe 0x341614682e29a07 0x6d22bac5750f75 0x8fc1808a5b0392)) (q (w 0x16f45da4d0781d2 0x34261568afe8b7b 0x9a2464c0931191 0x183c3534d0b827e) (w 0x343e22f851c9a1b 0x1a3a63cc13b18f1 0x65219cc3390baa 0x27322eac21f0afa))) (q (q (w 0x39418049cd8a42 0x2fc46484d1181d6 0x344e33788709923 0x1fd43f98a1b0fdd) (w 0x1e6a68ac7e90fee 0x210224ac4950936 0x125624a87970942 0x2182420c5031095)) (q (w 0x346643c8d1789ee 0x19624edc5e513b5 0x127c44a4d1b8a5e 0x19bc4454d1d90da) (w 0x250c3eb488b8cda 0x21c4290886e9a3f 0x348e0ba812c9a43 0x219a692c49d10d5)))) (q (q (q (w 0x218a693c89109ee 0x13dc4354d2989ee 0x349441d4d2b912e 0x21c42f8886e9a4b) (w 0x2c42697ca751a5b 0xe643204d318592 0x19b433a88888733 0x1eb63d6865e9a67)) (q (w 0x268269ac8a110e9 0x21bc4198d37879a 0x34ee3998d3990e2 0x49432c4d3d8f06) (w 0x2dd43e741258abe 0x286a69fc7d90fb6 0x2b6c4094a1b8e5e 0x350e56d88089a83))) (q (q (w 0x3516421849910e9 0xe0a699cd33112d 0x231c3fe4d479286 0xa9c3e38883112a) (w 0x231e3e388950fc6 0x35260fe81f50b65 0x1a5469385e71a51 0x19e44094d278d2e)) (q (w 0x1eb44084d4b953e 0x222c69947ad95b6 0x27bc4dd899a9a67 0x1eec43788710fe2) (w 0xb26a6c8791377 0x6b40964d4f86f6 0x354e54488769aa3 0x199257bcaf71671))))))))) (q (q (q (q (q (q (q (q (w 0x82c40f4b3984f2 0x20ec25287a69aab 0x35661228d1a9aaf 0x356e40f83130fad) (w 0x35763c087730d0a 0x21dc54488790d2e 0x34cc2b08d4d0b0e 0x6c00e83429abf)) (q (w 0xf9420e83c88687 0x358e54486849ac3 0x2ad4409867d1111 0x2ad62828ad88cfb) (w 0x359600483b10cb1 0x1c2a6b3c2b30eb5 0x2a4004470b82aa 0x17ce2c085f29ad3))) (q (q (w 0x11861f2841d08c1 0x20cc6b5c4a50f39 0x35be1d583da9adb 0x21843ce8af716ad) (w 0x202440f88790f76 0xf861f08d6e95ef 0x1fc26b8c0530011 0x226b9c7d70522)) (q (w 0x2c1c4394d75806a 0x20cc43887bb10c2 0x8dc1324b078ea2 0x35de1d6800884cb) (w 0xe0269ac3bd1a69 0x9e40474d798056 0xc141714d7b810e 0x2dd441242e3845a)))) (q (q (q (w 0x1e425bac8171042 0x125c41e4d7d894e 0x36060de82669aff 0x360e40585e7101d) (w 0x20b26bfcd7f109d 0x11326c2c4a30932 0x8cc463446788ce 0x1eba463c8150ffa)) (q (w 0x1f123d7c80b17f6 0x22243fd88811336 0x271e11e89c697f7 0x45c0bd4d87837a) (w 0x7f40d28c9e822f 0x1fc414e879c82f7 0x362655d802c993f 0x362e2c2857f0c49))) (q (q (w 0x99a6c6c2970cbd 0x39c0554d8f97e2 0x1a0c43b4d918182 0x131a6cac7731b27) (w 0x146c8847d156a 0x24346978878956b 0x354c697c6830ee2 0x14741cd86649b2f)) (q (w 0x36666c884c68737 0x11f41a08d9b800a 0x2b9443c4d9d930e 0xd243208d530d06) (w 0x21dc0f781fd09e2 0x365c43b4d9f8cfa 0xb442085850afe 0x2ad46ce80ef1b3e))))) (q (q (q (q (w 0x35841a083490cfa 0x210621183c9130e 0x1a3c4f4cb0b13d1 0x1c002850d1416) (w 0x242c1c54ab588fa 0x365e28b802b070e 0x131c0778ab51a8a 0x11f46c88841099a)) (q (w 0xd044c38c0b000a 0x7f434f48418846 0x39c50284c6956b 0x367e0168d918052) (w 0x35ee0868d7b0efd 0x2aa6cacd531b29 0x1a7c22284c7138a 0x2ad46cf8b2f0afe))) (q (q (w 0x13542648423078a 0x271642084771b22 0x271400283ad1b31 0xb6a4e2c84108ee) (w 0x1ec11d8d9f810e 0xfc6cf4da18012 0xfe32c8da11502 0x207c43987570f75)) (q (w 0x365438888090fe2 0x1c343e24da18cfa 0x1fec4148881111e 0xc0c6d08da39026) (w 0xfc29a812103b2 0xf141f3858b0afe 0x924167858e807f 0xef41d886590abe)))) (q (q (q (w 0x43401f8005000e 0x7bc1be836f0c82 0x2cbc016866503ea 0x14341f0894708c2) (w 0x108c4e280ef0d3a 0x122426a84c908ee 0xfe42084d31152 0x350a1f0c02b0715)) (q (w 0x34bc69249c58eba 0x384043877e9b43 0x226d3c0eb1b4b 0x4f40044da9808a) (w 0x36b62648b2e9b57 0x366c1e24daf9082 0x21046cdc47703be 0x36ac1344db18846))) (q (q (w 0xb2c0de875d1b57 0xef42c58d431a8e 0x13242118daf1b62 0xfc42088a90912) (w 0x33c60fe8cf09a8f 0x6f41314db1870e 0x3bc6cb8dae9b67 0x2104264803f1a8e)) (q (w 0x108c6cd83c8807f 0x2024374881e9083 0xb26cbc7771a8f 0x36be3678d9b94c2) (w 0x1f326dac37f06fa 0x226dbc30b060e 0x36ee5408db98a2a 0x7f41c08c6b1b49)))))) (q (q (q (q (q (w 0x1126d2c4c90d3e 0x1e46dec6550982 0x36fe6a4817b0012 0x226d1c3051b45) (w 0x14542d48dc19502 0x39c04382db098e 0xe04635866501c2 0x36942c5869f03fa)) (q (w 0x36ba6d2c4771b6a 0x2d446d2837106de 0x12241f283e70846 0xfc4208d9d077a) (w 0x2412180449b4b 0x36c26d7c0eb01ce 0x298458b8daf163e 0x36be5a48dae963f))) (q (q (w 0x8dc6b34db19b62 0x36c41b5802c9acf 0x2c7e58f86030c02 0x226d8cdbf0715) (w 0x22a458b8399138a 0x19221ccc3830992 0x20443b084f7053a 0x1eb440387e50f22)) (q (w 0x16a46dd8adb118e 0x3840738087098e 0xe64301838b01d6 0x16142bd8589163e) (w 0x132423b83490ac2 0xda46bd429d9152 0x14cc53543999b36 0x1dfa324c1a9005a)))) (q (q (q (w 0x131c15d8c650116 0xb453284070b1a 0xe661cc81fd070e 0x5ec0048b391b79) (w 0x298458b802d1a92 0x131c63282828eff 0x101c39582bf176e 0x7f46c583870c92)) (q (w 0xe642c5857f0efe 0x2cac69343999b5e 0x202454f8d1d0eea 0x1634169871d10ee) (w 0x2c5c32a852b1b62 0xd241c581fd1a92 0x132426988a908ee 0x16362648da70706))) (q (q (w 0x7f458b8add1b61 0xe0c45484770716 0x11411e8d428707 0x39c6c58b170012) (w 0xe0c014802701d6 0xa741cc858d0b16 0x122445483bd1b4a 0x367423b84c909aa)) (q (w 0x2d4442083e707ca 0x362214ec03f0846 0x108c4c38c0b000e 0xe6607788e68707) (w 0x9f46c3818d1a85 0x1145e881c504f2 0x24225872b0b6a 0xe6428b838b070e))))) (q (q (q (q (w 0x12e421183c507ce 0x192424484c9097a 0x5ec07783831152 0xe0e01f829d0976) (w 0x5ec1c18a35115d 0xfc14e80ef0976 0x5ee15b8264807f 0x22343ef85bd104d)) (q (w 0x34fc3ee429d8f86 0xe2e15a82648707 0x99a1ccc02907c1 0x1f6a1f0c0cb019a) (w 0x7a2c6c7dd13c2 0x2b6c40a45bd899e 0x1f8c5b087a88c93 0x10246cc471d8f8e))) (q (q (w 0x17a3bac47d000a 0x1dfe1308269047a 0x18923d6cbd90fc1 0x1f0e25d85b10896) (w 0xb9e17882e703b1 0x18923efc5e31769 0x21062d985b7080e 0x363a463cd490356)) (q (w 0x185453049c58472 0x261a4f0c02d0a1a 0x9140a24a659b5a 0x2c5e0778d9094d7) (w 0x113258fcd2f10ed 0xdec016850d0c16 0x6ac2db4b3986f2 0x2ede2648d3496c3)))) (q (q (q (w 0x1f5a5eccd4514ca 0xbcc32c4d1d8522 0xde44734d35898e 0x131c0778a349a7f) (w 0x16dc6a488af05ea 0x28d61d883ad08fa 0x2e761b9823f1739 0x35ee0fa81ef03b1)) (q (w 0x131a6c3c5850789 0x23cc0ec850d05d6 0xb9c32c8535034e 0x29ae11c8a6a9b13) (w 0x362453589f30cb1 0x27ce1bc8367044e 0x354c1a48d33163d 0x271409e89a2963f))) (q (q (w 0x19bc5554d898472 0x1cfc438887310de 0x208a6c7cd210ef2 0x1a0c2c6866f0d16) (w 0x27cc43b83f31b1e 0x354c6c48b1f06ce 0x134c454858b0afe 0xf1c1e284770912)) (q (w 0x108c5ec8d87007e 0x27ce17984c68b1b 0x27861bc837b13c1 0x362c225895b0011) (w 0x349a4adc5b503fa 0x21dc43c866d13aa 0x256c26082ff0606 0x278446386550a66))))))) (q (q (q (q (q (q (w 0x22a41f2857f0356 0xf1423b84c909a6 0xfc1a48b51078e 0x16342118bd91b0e) (w 0x11f469f8d3487cb 0x3345ce8d4c8b1b 0x256e1a4801f0142 0xe246bd8a6b0cb1)) (q (w 0x27864fb8a470656 0x34bc6ca873117f5 0x278443c8d331aa6 0x16344ad834913ee) (w 0x15fc2b0800708fa 0x108c1e485850b16 0x2c5c1d883ad17b2 0xfc1f28a3508fa))) (q (q (w 0x1a7c21f802c92b7 0x27861bc8b391a7e 0x7bc32c8a6b05cd 0xb9c6b24b1f8b0e) (w 0xe2410e8007000a 0xeb41d589e1163e 0xec44fb8a35162e 0xfc5ec83e508fa)) (q (w 0x98a173c95b1152 0x29ac0a28b398596 0x2c7c1c4831f05ce 0xeb4003858713c2) (w 0x122451a8b170756 0xec44ad89f71152 0xfc5ec83e508fa 0xbac27884c685cf)))) (q (q (q (w 0xd244e28d7b1abe 0x62c33249e186c6 0x7e42af858f13c2 0x27ca0c5c9f703fa) (w 0x27dc2f986590896 0x34cc0c5802d1b42 0xef41738d530b1a 0x132424484d31152)) (q (w 0x2f64211834912b6 0xec41d583ad000e 0xf9451a847d162e 0x17c4442403f807e) (w 0x179443d418b90fa 0x1f520c5c18b0bce 0xd2c40f42e798c6 0x163640487f107cb))) (q (q (w 0x261a4adc4230789 0x85c32049e18992 0x28d6269898693e7 0x2c5e406834d1045) (w 0x22a566cacd1011 0x2c7e047875d1732 0x2e663f883571011 0x2e7640983570ff5)) (q (w 0x1e525ecc16f050d 0xd5c3f54c638946 0x240b4802c9a5f 0x2c5c4a54d3584fe) (w 0x2b346a64d5f90ca 0x28246374d4d90f2 0x20746a5899e9413 0x6a42db499f9056))))) (q (q (q (q (w 0xd443f24c6f8a66 0x141c63b47e58ffe 0x352e0e4826698ef 0x20226b2c4451409) (w 0x84c1cf4d899b6e 0x363e09f82609b17 0x364630d81650abd 0x20243f88cbb103d)) (q (w 0x366630b81a49977 0x21e440488bf0fe1 0x16c40fb85b69b37 0x368603488b69b3b) (w 0x36960168abf0011 0x18bc6aacd550f75 0x30e06480c29b4f 0x36be32b8169050d))) (q (q (w 0x2ea6d8c3cd0a81 0xc4c3ff40bb817e 0xb46d780089b6b 0x36ee30f878a9b5f) (w 0x9824f6c0bf13d9 0x20926dec237056a 0x101c5dd4b199632 0x83e10781d89777)) (q (w 0x278c40989fd100d 0x11a442749fd933e 0x202c1a688209b7f 0x2c6e58d88149b87) (w 0x1f6a6e2c03d0011 0x1f72406c80d0136 0x370a6e3c80f0136 0x2c5e34b8b170be2)))) (q (q (q (w 0x1a4a631c4a718c5 0x370e33c8b571632 0x1ffa6e4c0730059 0x1a1c6db87cb1322) (w 0x28560aa8a149b97 0x1ffa6e6c4991005 0x36dc40a87cb170a 0x1a1a6e7ca9f0d0e)) (q (w 0x31cc3744dd1953e 0x984168805e98e7 0x368c4144dd384ce 0x37563a6862e9b47) (w 0x375e01f8b8b15b1 0x7626ecc4a50f21 0x359430b85ad044e 0x20022d6c4bb0d4e))) (q (q (w 0x14546b84dd99bb2 0x1964090875a9bb7 0x377611b82b904ca 0x1eec40f819f0fe1) (w 0x28545b386e89bbf 0x377c3e088250fee 0x12246ee886f16cf 0x21dc2c584771012)) (q (w 0x143448b4de192b6 0x1a8c48bc6a10a1e 0x16a408f86589bc7 0x16b435381451aca) (w 0x16ac35045a98976 0x5140ec872b0cb2 0x16b66cc8c6f044e 0x1eec40f87df0fad)))))) (q (q (q (q (q (w 0x377c2d68d5310e2 0x21bc43986730ac2 0x22a42d48809067e 0x378c6f0833f08ee) (w 0x29942c5803f1bae 0x1c2c3dd45a990ee 0x1ccc3f88c6110e2 0x21bc43988690eee)) (q (w 0x143c28688771012 0xb2c15f86a30d42 0x256c2c585a90cca 0xfc53285611bc6) (w 0x16b62bf895a8b53 0x16a65328a350b52 0x1f1c415819f0ff9 0x67e40a88831122))) (q (q (w 0xa641ab89bd117d 0x1e343e481550bce 0x26c3ee87d90f56 0x1fc41ab89ba8fbf) (w 0x1eba4dec809117f 0x1ebe3c18733117e 0x1f5a637c16f04fd 0x359643c88090136)) (q (w 0x20220cfc19f112d 0x36666948b6796ce 0x67c6cc897315ed 0x29942c5894310ee) (w 0x27846a185a913c2 0x67e532858b0b52 0x1d742448dab1151 0x29942c582cb037a)))) (q (q (q (w 0x350c0cf89870782 0x27842d48a650b16 0x17c4694419f92b6 0x1ebc4fe8d5f144e) (w 0x289e0158aa08f5f 0x29940cf84231b0d 0x67e51a8a650b5a 0x16b62d88d9d0c49)) (q (w 0x20d251acbf30011 0x35440164a658946 0x34a6091855e9543 0x178c1058d951ba9) (w 0x1eec40f88710cde 0x354c437887710e6 0x357e1a8881e9aa3 0xc746984d998fe2))) (q (q (w 0x346c0044dab8472 0x375e11c86589bab 0x1fc440f83511375 0x37860d883009377) (w 0x1fca528c31314a1 0x1fda6f1c82106a2 0x8ac3f84cbd997a 0x379e4dd88789bcb)) (q (w 0x2a826f4c1a70259 0x2a86122852f1902 0x3206223844b0abd 0x29064d685e51481) (w 0x37ae00482470cb1 0xb46f6c0a70601 0x27ce30689f29bdf 0x35126f8c18b0d25))))) (q (q (q (q (w 0x197a6f9c01f0782 0x9146f04acf959e 0x28de1228a369bc3 0x37d62db82f70cb1) (w 0x1eea691c9f71a45 0x20d26fbc7f11382 0x12744304df9893a 0x21e26fec8331bf7)) (q (w 0x259c3fa4dff8cea 0x112c3204e019046 0x5c4640443d887a 0x7b42af4e03805a) (w 0xa5c14d87b09c0b 0x259c3f848a5914a 0x68c1074e07903e 0x38044d68cbc841f))) (q (q (w 0xc7c1074e098d2e 0x382e5f882f8841f 0x1a4a3e4c3510f91 0xf944044b17962e) (w 0x1a4c2f88e0087cb 0x210c257879c9c03 0x126c3ca44af9066 0x30c6124e0d892e)) (q (w 0x34ec3c18b16984b 0xe8a58bc8790cfa 0x7ac1cf4d3b842e 0x7c47024e0f85f2) (w 0x19641778a6b03b2 0x207a535c1a30b1e 0x21cc43887d714a2 0x1e043b9887714a3)))) (q (q (q (w 0x384670488789c0b 0x27dc32c82391c0a 0x383a702cd3309e2 0x383e11c831d0596) (w 0x1dcc5fd8d5313f5 0x37c43c187810e66 0x17cc43c8d330ac2 0x2fee1d883ab000e)) (q (w 0x2be2709c5e510e5 0x2dd44114e158b16 0x2dd6283802c9047 0x201a70bc44b0c45) (w 0x20346e3880113b6 0x20366a9864915b6 0x350a4edc92b1a85 0x2be42bf8173183a))) (q (q (w 0x1a825fdc00717f6 0x17ca6e3c3a31722 0x15842c7880d1256 0x9140d38300901b) (w 0x386446b89e49c33 0xf1c25e88a91c33 0x2edc01f819f0846 0x33540164bb79a8a)) (q (w 0x376270dc50d0a1e 0x31cc40e4e1d95b6 0x205a70fc86b100e 0x1ecc41a87e9142a) (w 0x127470f4e219002 0x27f43c186ff1c42 0x38746ee88791c47 0x3b407180870746)))))))) (q (q (q (q (q (q (q (w 0x18d40d581c90a2e 0x22bc4668bbb0bc2 0x15e425c84f1007e 0x161c0098c091b0e) (w 0x132426988a90912 0x2edc21185850792 0xc8456e8cf49777 0x33d64fb88791376)) (q (w 0x33d46a1893f162d 0x13c401f85611776 0x161c60485790972 0x132426988a909aa) (w 0x2edc21185850792 0x67a48bc03f122e 0x36543c04b179c32 0x15fc43c8d331be2))) (q (q (w 0xec463b83c91b3a 0x13c421189e10992 0x278648b8bb70976 0x2c5e25e803f162d) (w 0x2c5c5ddc3bd1bf9 0x20ea63bc9e11152 0x21e470f8af7093a 0x6d45eb8bfa99eb)) (q (w 0x15fc00c8aa30f86 0xf2427780070b16 0x289c63b83c71816 0x13c4211803f13c2) (w 0x379a4f0c917176e 0x15844f2823f148e 0x2a8c4818d429547 0xf242c5857f0f86)))) (q (q (q (w 0x134c58b8a270762 0xfc4f088df099a 0x245c5db84bd0846 0x35b416c80888f87) (w 0x68c17e8321166a 0x8fc54a858f005a 0x2362481c9e5048e 0x240e4f28903077a)) (q (w 0x108c4818bbb0b51 0x143401f8b8b097a 0x122426a8bb70a1e 0x240e48b87c31152) (w 0x2e2c481857f1bf9 0x240e3e1803f176e 0xb46e38d9d1aa1 0x302c1e4858b0afe))) (q (q (w 0x13bc00c80c7019a 0x12ec21185611206 0xfc5db8b8b122e 0x240e3e1850f0a1a) (w 0x27a448bcae30929 0x16a400280070762 0x237c269868f0656 0xfc3e18b8b1206)) (q (w 0x12e65db84b90846 0xf222d4c32105f9 0x15fc1e447c38b0a 0x16dc2608e189207) (w 0x35a44f244c19152 0x6ac26086550a66 0xc1c40a44c19152 0x372c4b689fc93c3))))) (q (q (q (q (w 0x19266a08649153e 0x1c144fe82e51029 0x2a7c6e88771121a 0x27f44f0899e85cb) (w 0x267e3b98d46902b 0xb9617288150f02 0x13dc71148158452 0x99c40a886b112e)) (q (w 0x3741d186491286 0x6640e481c7005a 0x2d842f086010c6a 0xfc45788cd1b3a) (w 0x132426988a90912 0x108c2c38c091b0e 0x11dc25c84c70122 0x18066d6858503be))) (q (q (w 0xe8c1cf82d70e95 0x382a324c21d0642 0x1d2e4e28239038e 0x19264fb86491bcd) (w 0x44c43c89db0f5d 0xa401384610c4e 0x34cc3248c650156 0xfc2b084c70c02)) (q (w 0x134c45484d508ee 0x161c60481df0992 0x108c6c380050b0a 0x2332230cdad0972) (w 0x130645484c10356 0x36543c08d191be1 0xfc2608d3310f2 0x1186264846109a6)))) (q (q (q (w 0x13242308bbb033d 0x67e25c803f0d46 0x11865f882391ba5 0x130632b84bf13c9) (w 0x3512300caad1635 0x18bc4394649833e 0x14fc0a581ff0402 0x62c43787310e9a)) (q (w 0x34cc69088791b2a 0xb40d1861d1aa6 0x7c5b0861d089a 0x317c26384cf014e) (w 0x2d4425c803f0ac2 0x11f46b08c0b0682 0x108c32487c3078e 0x37428e461d833e))) (q (q (w 0x317c26384cf0156 0x146b083410972 0x67c21183c708fa 0x2e2c62f461d8c3a) (w 0x11f425c803f0c3a 0x1876211819f078e 0x15845b089f71bcd 0x162c1a088df1816)) (q (w 0x11f4324861d1302 0x67c21183c9078e 0x350c4958d4c8f5f 0x319405580290b5a) (w 0x302c01f85610f5e 0x131c26684d9000a 0x11f42c587c30682 0x67c21183c9078e)))))) (q (q (q (q (q (w 0x187432489810972 0x67e25c803f0d46 0x131a1a0cdad1a89 0xf1e23e802d014e) (w 0x21e46c98b070ef1 0x17cc1e386191a66 0x37d44fb8a6b1aa6 0x22a45a885810af2)) (q (w 0xf1400384c909a6 0x30240ef84b9098e 0x108c48184770afe 0x35022d6c19f0682) (w 0x188c2f9880d1bba 0x18762bc85810afe 0xe8c67a82e51a55 0x17840cc81c9038a))) (q (q (w 0xfc30e88af119a 0x2d4426484d31152 0x19641148091000e 0x21c01380291812) (w 0xf1400280ab01ba 0x131c2d68c650912 0x135423b81df0972 0x160400984231206)) (q (w 0x1a8c0cf83410afe 0xd1a01fc4b9007e 0x74633419f83a6 0x12e64f288a885cb) (w 0x13ba2d6c4cb0b79 0x22a42d680cd0832 0x2a44f282fb098e 0x16f64b7869489df)))) (q (q (q (w 0x23c230ec2471821 0x8fc67b46498a1a 0x1f0e0c586948f5f 0x1a4c65e85e71bc5) (w 0x179c652480d8d2e 0x19b444087fb1052 0x325240ac80d1946 0xc843d7486b8c3a)) (q (w 0x54e0a981809207 0x606185822d05c1 0x21024edc1231751 0x5a65d489db02d2) (w 0x10d43a787331341 0x11dc453442d885a 0x2106291853c886b 0x224d0c4991091))) (q (q (w 0xc1c67449db80e2 0x27a620b828093c3 0x343a08ac1150b41 0x71c61945a1820e) (w 0x1d8c3b98bc293fb 0x1d56298875494d7 0x22a254ac0510011 0xd940164aa38b9a)) (q (w 0x91c2774aad86c6 0x14cc12285d889df 0x8e4648801e8bb3 0x2c1c20085b6960f) (w 0x2c5e2008bf2960f 0x2cd629884090e8d 0xb4c5a8c107074d 0x4fc11c8260976f))))) (q (q (q (q (w 0xc846644bbb864a 0x30b25fdc23f06c2 0x19d451c4c0b8482 0x632608cd3d1473) (w 0x692616c2c7027e 0xbe20d2c5cb0c06 0x7d417d46038346 0x2c4e0778b129867)) (q (w 0x37a262fc24505fd 0x4745834c65848a 0x16d2583c1430242 0x2de220ac641082a) (w 0x129c3ce4c678992 0x324665b88a898ef 0x1dfa64ac7471151 0x134c46f84d9027e))) (q (q (w 0x2b7a3bfc2c70666 0x19e45788adf8cf2 0x135c46d868e95e3 0x33260d5861c9947) (w 0x27ba674c4d90b9d 0x12c442147158e2a 0x33de06880f699eb 0x3302687c04f0011)) (q (w 0x11f43aa4d3d9772 0x2a44fa861c8eab 0x36dc0f249f58ca6 0xde42ec800883cb) (w 0x354616983a49a83 0x1eec40f8a150fe1 0x207c21c88089ac3 0x1a826c9c5bb1b0f)))) (q (q (q (w 0x26443eb4d9586fa 0x12e26e3c81f1b3b 0xddc36f4de7897a 0x37a624c884c8dbf) (w 0x60264ac4071929 0x106426341818ce6 0x13be23f84ee9beb 0x1502705c37b0012)) (q (w 0x38661e68a1511de 0x3876306836f0d49 0xe7270fc49b1099 0x39c3534e238432) (w 0x36ce1638db29c4b 0x389e07080eb0119 0x3402714c4990fd5 0x1d1a715c6a303fa))) (q (q (w 0x14845554747880e 0x38b625188009557 0x38be01480270c41 0x207a718c3050fad) (w 0x131a719c7d70546 0xa400284030156 0x100e0148d788157 0x10326bcc8ed0f41)) (q (w 0x9443c9440d888a 0x3412128c8190f9a 0x19cc18384390696 0x32bc2634d058466) (w 0x2c9e5938540995f 0x388271ac6151905 0x38643fd4e2192ca 0x204c41d87c51052))))))) (q (q (q (q (q (q (w 0x1bfc3998e209c33 0x21bc6908e191b2e 0x1834016837f06e2 0x1a8c324869f0bc2) (w 0xd042c385850ac2 0x38de69688789c43 0x20cc71cc4971085 0x200a71ec5851c77)) (q (w 0x132471d48039a5e 0x3042697c3410b0a 0x158443c88711a2e 0x34bc71083410b0a) (w 0x14c46ba4c1190de 0x8dc6ee865917ee 0x1825fbc2b90a2a 0x38f41a04d2f899e))) (q (q (w 0x2bb657688609bbb 0x38861a08ddd0992 0x2c7e02c82d1163d 0x345c56d8af717ee) (w 0x11dc2648e211012 0x16142c380131bba 0x21dc608834112d6 0x2bde608896b10f2)) (q (w 0x21c44308a4d1875 0x38d434f4a4d90e6 0x35241c34c118d46 0x5a4483895501d6) (w 0x194c5fb4387846e 0x1c342dd87f1070e 0x24fc40f830713c2 0x19cc1a085610f76)))) (q (q (q (w 0x21cc43c85e71012 0x125c419438795ee 0xe1c5fbc58b12ab 0xb3c33243878682) (w 0x1fc438687bb1877 0x185c30a83071a02 0x2e2c608869f103e 0x21cc4218809070e)) (q (w 0xe1e56c834115ee 0x30ec2c7897319ad 0x38bc62788f5087e 0x335e1a08b8b0d3e) (w 0x2fdc2b08943117d 0x335c404884310f2 0xd041c385d7007e 0xe1e43b8ad915ee))) (q (q (w 0x22fe0e681cf04cd 0x1125fbcd750eb5 0x13246fe4cd780f2 0x282c657892a9bbb) (w 0x8dc32c80ab076e 0x38864a18340995f 0x2454e82550cc9 0x11dc24580530a2a)) (q (w 0x271c6dc4e358682 0xef42ef81d703aa 0x11dc71a803f0782 0xd026dccaf70b1e) (w 0x36e46a682cb0cca 0xe1c1a08e210ac2 0x36e66ef88089a9b 0x14c00487750d45))))) (q (q (q (q (w 0x377e23b85150916 0x75c0ea89c70011 0xfc1e083bd0bbe 0x145623b85151bbe) (w 0x1a8c34f8403189d 0x353428a893f138f 0xe1c1a08af70b1e 0x37741c345159c42)) (q (w 0xe1e1a085150b16 0x1ea228ac5e710f1 0x177a6a6c84f0936 0x387c3d34ddf884e) (w 0x145628a88729c3f 0x38d644785e7112d 0x38fe57b83871ac9 0x38fc1a0858b1c75))) (q (q (w 0x273436788709c7f 0x19cc1e6822d08d2 0x210c40488330fae 0x21dc1bf837d10e6) (w 0x2a246298e2a9c83 0x1eec40f867313c2 0x17842b088731012 0x1a7c720858b10ee)) (q (w 0x15844bf8ad91716 0x38fc1a0838715ee 0x38ae070846293c3 0x100c34f86170702) (w 0x21c46088af91716 0x19cc1e68469139a 0x21cc42188091066 0xe1c5048e3f0ac2)))) (q (q (q (w 0x273643b8af713c2 0x187c4388c111b71 0x210c3dd87f108d2 0x2824404867310e6) (w 0x273443b83410b16 0xe1c4f08e3f15ee 0x27866d18812939b 0x23a6d1cddd1399)) (q (w 0x1e743b3848b07ce 0xe5c396804701e2 0x82c37c86b9049e 0x207c3bb877b053e) (w 0x11dc135897f1a8e 0xc2c116858b0f76 0xfc67743e79012 0x1a7c2eb8c4f001e))) (q (q (w 0x30444c58add0d46 0x1f5c43083e71b72 0x27342648d4310e6 0xe1c1a08da30b16) (w 0x28021c3c87715ee 0x41c16b84630052 0xe0c50d87da87cf 0xe0e3ee87d50f9e)) (q (w 0x17a1c3c38710dd 0xce446f405f8072 0x55414989be88c7 0x345c3f886790466) (w 0x202440f87bb10f2 0x32dc02f8260937f 0xccc46f897303aa 0x17e4c082cb09b2)))))) (q (q (q (q (q (w 0x388402f84cd137d 0x1dfa130c341070e 0x98443749bf92e6 0x9842c58dfc84c3) (w 0x350c1c38341099a 0x21e2130c387099a 0x385413049cd8136 0x9861c384cd0682)) (q (w 0x237c58581d50d1d 0xae450c4a1b89ae 0x286c4b9805f138e 0xd041308463193a) (w 0x36f44e3405f870e 0x286c585805f137e 0xd042318c9d09ae 0x131a02fc261070e))) (q (q (w 0x1036002847f081a 0x10340308d9f0cc9 0xe0463580e101ce 0x4c26b84d91416) (w 0x16144b5898311e2 0x98434f86a303fa 0x17e02f83870682 0xfac4c3847d0155)) (q (w 0x10fc33282d7001e 0x262c26c8b1d189e 0xe1c1a086a30d3e 0x118e02f858f04c2) (w 0x1fc2478c9170681 0x21bc40f87bb0e1a 0x2c3c181880910e6 0x118c47889c709b2)))) (q (q (q (w 0x17e1c3826100be 0x17a130c2d50cc9 0xe1c26683411c2a 0x1eea02fc38709a6) (w 0xb6433343418ada 0x118e56f8780870f 0x338226cc46916ae 0xa86150804b16d2)) (q (w 0x21ba478c6d319c1 0x126c3ce491796ce 0x8cc14a89988937 0xc1c11682a09307) (w 0x1bee37d89828543 0x280a4c5c4030d4d 0x10e434a82010b76 0x1c4c3bb87830722))) (q (q (w 0x23924ccc34d060e 0x11ba025c04b051e 0x159c3d9446f88e2 0x15943e044719072) (w 0x1982238c4710ada 0x12843c648e580be 0x12ae255879c937f 0x31124e3c5e91169)) (q (w 0x75c23a4a0385a6 0x27b617789ec88eb 0x32621e1c4890785 0x111c1ed4a198056) (w 0xb7e16f86009437 0x26a2300c5331579 0x3bc69f49a98a5e 0x2b7e10c8c2c957b))))) (q (q (q (q (w 0x35025b3c50b17d5 0x640d24b698c2e 0x265e1158996834b 0x32b2616c22d1871) (w 0x743a54c39800e 0x31161b18e0e8e97 0x2a324eec23913b9 0x746624a8d8032)) (q (w 0x1a363468cd898d7 0x237264cc0271a0d 0x14bc09248dd8362 0x2be66680ae824b) (w 0x38221c1c5370705 0x19cc1874c9d8d22 0x26663368998861f 0x66a656cd1b1a45))) (q (q (w 0x19dc638419b8cf6 0x352420d8c9a98e3 0x157c01681f50b72 0x142435080ef128e) (w 0x183c34f85050a56 0xce619c8a1c9937 0x2a32385c5670e15 0x1a3452343318662)) (q (w 0x2a360778c988d1b 0x2b4a025c22b0095 0xc0574ad38cee 0x32663488d26815f) (w 0x2cb2187c30d061d 0x9146564b2d8a4a 0x2bc62f38af0995b 0x21d2531c45f14c5)))) (q (q (q (w 0x136444b4cc591ca 0x1c343dd44d99052 0x370a66cc305199b 0x340a231c87908c6) (w 0x2a92677c02d06de 0xb5c5b14d0792da 0x345e1b78c5096c7 0x108632184210c79)) (q (w 0x20644278c731099 0x207c0f1879c9a47 0x205c5ab883c83c7 0x161422f8976907b) (w 0xb42dd883d08c6 0x1dc43c0849703ca 0x136433986cb0e4a 0x348c234822d0496))) (q (q (w 0x85c1b480c288c7 0x234038802d00c2 0x161c0098a01011e 0x19ac08382d716c6) (w 0x2d940078ab880c3 0x20f670684d988be 0x20f44bbc5851065 0x118c4218061092e)) (q (w 0x24a438e483d8496 0x8b4125809b1b7e 0x248c185c6730616 0x162c706466b8cd6) (w 0x29ec4e6430b8616 0x35fc57888388e3b 0xc2c38e8469092e 0x118c421883d0cd6)))))))))) (q (q (q (q (q (q (w 0x141c281850509e2 0x1842c284d88617 0x1a6c4858b9c80c3 0x125c41d80611c6a) (w 0x11a433c87250f02 0x118c421830b112e 0x140c28384f10496 0x8b46628ad90a0a)) (q (w 0x21bc4048ad9099a 0x118e29c8b868617 0xa844cc87670dfe 0xa243268877103e) (w 0x125e2c2866910f2 0x1dcc125886910ed 0x125c43c8dc30f02 0x255427885051a46))) (q (q (w 0x125e27885051a46 0x220c4108c731101 0x133428284f1092e 0x136616a8a44892f) (w 0x255412580610136 0x141c24b884310f2 0xc2c40485050a06 0x340a030ccc515b2)) (q (w 0x125e016830b86fa 0x125a29cc24300ed 0xb224bc50d0a1e 0x7b40bb466b98a2) (w 0x2b5238ec1970326 0x21e241cc6790466 0x207a41dc8e50a0a 0x13c441d887718e6)))) (q (q (q (w 0x19e444b483b91ca 0x133441d483d8ce6 0x19a43c38ab89077 0x14ec13a486988be) (w 0x21a213ac64b0926 0x20ec404453b8b0a 0x140c29d89549077 0x368229dc84311ca)) (q (w 0x55413a854300d6 0x145437f87210e66 0x2a9429287830f76 0x136433485611072) (w 0x1fc4421895508d2 0x21bc0ed82cb10f2 0x1414278853b005a 0x239428385031216))) (q (q (w 0x283c6a786a283b7 0x9d650786491982 0x23c229dc5311829 0xa1a334c66d0456) (w 0x20e611f828118b2 0x296c4f28c5b0089 0xb946ef4869848e 0x220e20485b885cb)) (q (w 0x185c0d78b690a62 0x248e20483c691e3 0x3784013850f1c16 0x2a45d24929814e) (w 0x2d2a478c8f1048e 0x8fc4d54999936e 0x143c1bd86a2948b 0xa2c231866894b7))))) (q (q (q (q (w 0x28418044638456 0x2bc60a58b4c95ab 0x32921e7c3cf1081 0x9fa420c8971a56) (w 0x27940da4b4d847e 0x2ee4494802c96c7 0x1cbc4d8492991e2 0x1cbe2f185670e16)) (q (w 0x21e2200c40117e1 0x74c30e4b658cda 0x1fea5b4c9fd0286 0x1a4c33688291082) (w 0x27d420084c69083 0x26ea4fac0a90ca6 0x21cc43c87bb0ace 0xddc6054b9d90de))) (q (q (w 0x19bc2f18a2a974b 0x21dc43885670416 0x28ae437881f0f76 0x1a3252dca5b0059) (w 0x2d7c3434c0b949e 0x31466748ca2982b 0xd1a62cc1d71bbd 0x275440a4c7383ae)) (q (w 0x1982651c6810cda 0x7540a44ca58b16 0x101c0fe8624998b 0x5a45f985b3169a) (w 0x74c0a441698362 0x32606480628293 0x2d3614582930f55 0x317611f837318b9)))) (q (q (q (w 0x1eec4d6877d089d 0x218443988711066 0x312a227c81f130a 0x131a4d6c3ed0762) (w 0x15cc41a4c4b98da 0x11c6238887d0f7a 0x15ce48389471255 0x11923decd611011)) (q (w 0x20d61f783ed083a 0x21f67008de30d2d 0x16d2483c245168d 0x30f43fd44018802) (w 0x22043f088290f8a 0x30ce61982fe968f 0x85461ec1630329 0x33a6483800898db))) (q (q (w 0x348e00d80190bbd 0x28ae6a98a2b10e5 0xdd4693c9e50b59 0x248a695c0a7047e) (w 0x2269fc0270052 0x34fc05384ef1bc2 0x8ac1458c149a83 0x35fe46e82fe9a9f)) (q (w 0x1e0c369822b0fad 0x36bc1628bc49b3f 0x33e269ac6571a6a 0x2a427784c7080e) (w 0x8fc29d89070012 0x19b46ae86949b43 0x16b423a8b609abb 0x19b42de4da38812)))))) (q (q (q (q (w 0x17846dcc8791b5f 0x3776252878c9b7b 0x19826f1c49b1085 0x38265bf8e018b1e) (w 0x382e16b81071401 0x20226c5c2d51b15 0x18441d87d703b6 0x76e2c3866080c3)) (q (w 0x21343f0804b0f4d 0x213611589089077 0xbe40c880a1033d 0xac0fb86b30602) (w 0x7540a34e0d804e 0x30863368c209c1f 0x19a270ac2db0cc9 0x388640f87d708d2))) (q (q (w 0x38fe26781090a39 0xc02230c1d508c1 0x25b45244e41978a 0x38824b6c66d0d2e) (w 0x390e2d98e218a3e 0x374a1a0c34110dd 0xbe405080a913fa 0x1eea4ecc23913b2)) (q (w 0x20cc43787f11b62 0x6640ff4e458e66 0x7fe1a088328333 0x1164321821d0b59) (w 0x50456a819e8683 0x67e12389568283 0x30ca4abc5071a81 0x130465640c98192)))) (q (q (q (w 0x46c0918347024e 0xa1c05081731486 0x140c27780771072 0x2b8c2668d2b005a) (w 0x28aa050cbfd047e 0x34d46744ad58606 0x6bc29d83010152 0x32b6013802b047e)) (q (w 0xa1c0f98ad505f1 0x34ae6568bfd047e 0x32b4695899900ed 0x2840138ae3099a) (w 0x25ba050cad91c76 0x6ac0ec86950b76 0x29846d185ad0bc2 0x240a283d30a62))) (w 0x25be22a85030cda 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218257487577106),(11,29017208394613598349262876),(18,222656339492894),(31,129758010237125),(36,11363487116369768685587),(37,3136225748696561000473),(47,1049465171914481850),(48,75264118786714899429408888),(77,1080956278068961333),(80,41377089716628997527215852339907190964),(81,873801142920011931),(85,67103463608385938268831900),(87,76472601789873624123146395),(92,11806208975238511067165),(93,869299194036461723),(94,98966449619093),(97,869299193499590805),(100,524943100580697823957860155541),(106,1315105519970877477),(108,945879886451073128450752921631),(109,28714792440736857998065692),(122,96718677692073663307112473),(133,67706967192911531851628696),(135,459390804176461861),(137,8892402629995650359469),(138,60153611269419950440400420359408812071),(139,435612607472192712366031549903601534386215),(146,1071983719001669795),(152,14630772831),(154,1148548761762881719),(160,41875124190354455748022019254446784677),(164,103915929796773),(166,11437553318590417281059),(167,13208364209916566904867),(168,14093884496544365502543),(169,732891939128568139848995905544),(173,23576045938032805247467550),(180,2832521350502626051332567914060743875486875811),(189,824258248618221716),(192,11585118262331840045098),(197,1080992568865448047),(204,8781505959783715618859),(205,8518876981115223087131133028556850),(207,986392784549527699),(210,1085496716369977517),(219,1053946229137195179),(221,9408879910273146044591),(222,112163139592373),(223,11806407135271785529389),(237,16712081577),(238,8523224525002509721750),(239,13624737989),(240,114912388505794),(241,93094372344644627551658034),(242,14020390286112150356027),(243,11437481256048577101871),(255,126457260343401),(258,111225861386504544165683241),(260,96718677764131257546375213),(263,8707732500335073534116),(274,1080969476504428716),(296,6247507102536452345763377940152356),(304,16711688361),(306,828762948898160788),(313,93696215424967663082061846),(314,140203907571899),(322,869295345141883030),(326,3121467),(334,337599988720112856326614842418943753019496),(336,38388006841624610099077145),(338,8892389116999288766630),(367,1144019870682701883),(369,94905178138070439944429594),(370,1135039063399334100),(371,6490925728341436736077993987776564),(388,1720444883556851791),(389,140203907276975),(390,1711436585461309485),(391,1747605571018563643),(392,11363487112521276825641),(396,14020088513050473570349),(397,1711436586065240093),(400,112163139592379),(408,869294245160394905),(410,139103993340097),(411,139103993241793),(412,139104395993269),(414,923343489412317364),(415,1135012671898730676),(416,72846562326919316829233345),(417,1135019818925662394),(430,945879886451073128450752921647),(431,1751970081485447198),(449,594281949282472151670089113652),(450,131957302050973),(451,136904768299161),(453,824258248953856148),(460,1144028117624897718),(461,9187491980683265974463),(474,126459072594119),(481,109964384469141),(483,67103463590368790980288686),(487,1612349146718330947),(496,99517749035165),(498,105565599031351),(499,5050914270538391526612475829231752),(506,16711360576),(512,589330793994154380851573858474),(513,932350688801276086),(518,72241951798120116749811859),(522,4888650045274046749079483991851178),(523,113262651236535),(528,72846562326918766200946864),(534,314470926117869365361472430159),(538,986405429537317017),(540,1711436585125814331),(542,1085497267535339696),(551,4868357728522011920548206658568286),(560,5050906838968482759243235243294866),(561,767561212363858469187100270645),(563,4868367632043137927903439725592774),(567,26106028066),(568,1080990367829262441),(569,218259165700130),(570,1941693),(573,7859263336088862007444),(576,119860996235427),(584,16711688246),(586,15034122392),(587,1148550411097694391),(589,1245269),(597,10201342037),(599,14228717720),(604,8080633275471568978074),(608,986404329623085229),(620,136902688121001),(631,9298158932676165722259),(648,139653010940122),(650,139654083764327),(659,14056968475004371615818),(668,824257148703932567),(669,129207314702514),(672,108202661326181395658629161),(674,13208440772759499882534),(684,8892389116999288537254),(697,9187406390848056967318),(698,109962438058089),(710,105565600006207),(715,7748737161490019854367731177185362),(720,8892344075503443386521),(724,7527140881267734954138),(726,15101288620),(734,4686036011753239576638),(741,132507057873052),(743,139104127639708),(746,72846303896839356083912840),(747,138554573168874),(748,1071985916682657955),(759,1720444884227678255),(761,5050909321196418182810300444950690),(768,8892402629444485013660),(769,7010609527555859275949),(772,1085495069048692899),(782,986391685037899923),(783,302091525688104047968703103017),(790,8523265061247782371497),(793,111225344855152483302449200),(804,140203907571919),(808,1400686560898859058),(820,38388006900180751506399285),(821,1148547111421722782),(830,138554170097787),(837,1711436585125814325),(838,9335174003719872667816),(852,3800475159739217780754),(853,213859441066002),(854,216058464321554),(855,216059135492124),(856,220457182003228),(857,131405465313438),(858,3449209),(859,3481897),(860,3547457),(861,1391682112034029662),(862,213310087823369),(864,213310356422684),(865,2878034374362090684444),(866,217708402933788),(867,1909593318791725106),(868,164382088986652),(869,1860053722890649650),(870,213860246470686),(871,1148549312391004318),(872,217708537167902),(873,1896082519909613618),(874,2367765),(876,3219739),(879,1148550408681480350),(880,3219749),(881,161083554103324),(882,3186983),(884,208915598417979),(885,3186987),(886,71939757146614470708412578),(888,16711614569),(891,3416373),(892,3449141),(893,1445691218473705497),(895,3449143),(897,13245014476742516326422),(898,3383611),(899,3416379),(901,13208377722364716572713),(902,34155954726159423440871465),(906,314469112544483328403635109920),(907,3383643),(908,14315105791298295660616),(910,574473698252265855907775398024),(912,3449175),(913,3416411),(914,1878068121400131634),(915,9187518980837935972488),(916,3137883),(917,13020618931),(918,96717644530287597978984473),(919,34156139382774984788598825),(921,3449191),(922,3481959),(923,819753550150434983),(925,3121515),(926,3416427),(927,3481963),(929,4132561623149539852316),(930,3187055),(931,8781708649257691111597),(932,7748194942241286634894014892326942),(933,855786745685713044),(936,3481969),(937,1396149973036736537),(938,1058466322244468931),(939,96718677764131257345040425),(940,136904701452472),(941,6789217068525479542932),(942,959367887847751827),(943,8781708649257959645397),(946,207266331443308),(947,136901613240344),(950,11437233557518980341782),(951,76171182144862937689981130),(953,3416445),(954,8670969634170376544442),(958,3137905),(959,9335038895730447425688),(963,136901614280841),(967,864791194214801465),(982,5111761500859396944701739247140916),(983,869298094726373530),(990,11437846119095173709927),(993,115461271264321231934931006),(996,6715425560586554433588),(1007,4868347812307238553694265598763058),(1010,7084387493899240202298),(1025,7822257256847622438975),(1026,119859250716795),(1030,7748509414678930619070348159565918),(1034,7748509418306077183937996963962974),(1041,108207716346633461786214464),(1050,72544109475047531433476232),(1052,616563659809352239834249511062),(1053,623985859509783715748099096631),(1054,139654889168955),(1056,7748509418305486716985351168966750),(1061,16644833492),(1062,314473646274547786197221416998),(1071,139654889947259),(1076,343041682346469918873851497681319313457299),(1077,8080547705979137319082),(1086,945856920660845050928582049886),(1089,8781708649257691013290),(1093,139653681225851),(1100,15034122361),(1101,1835129),(1102,136355549855849),(1103,109963377582134),(1104,15034024057),(1105,6715371514092491055158),(1106,864791195288543289),(1107,959382182505652377),(1108,14698586284),(1109,8523301092793580413097),(1110,1693419987928932408),(1111,1071986469458452675),(1112,3121461),(1113,8781690634857973596329),(1114,215509513912350),(1115,3800349060048760324114),(1116,767553957074780194301421215794),(1117,68312389428000567644946627),(1118,14020088513050138124341),(1119,815249400968618132),(1120,869299194237984922),(1121,279807698323500495343442468937),(1122,3383607),(1123,42207857228854686786719678552132247725),(1124,27505866598602031528951835),(1125,15772442770),(1126,1062978719374139562),(1127,1638521),(1128,869297544567750809),(1129,140203773485214),(1130,8781708649255677542556),(1131,106665178718370),(1132,13020651699),(1133,139101912670395),(1134,72544330885518759822844067),(1135,16980336812),(1136,14698569890),(1137,129208120131762),(1138,1121522765952409786),(1139,1148540515224240286),(1140,140202699612334),(1141,93695551328666912121307177),(1142,11437260579666835947545),(1143,2941239),(1144,1148547112294113455),(1145,140201558532283),(1146,131404995747998),(1147,132507192058014),(1148,1121523314097201315),(1149,1071985917487964323),(1150,115757045584086491657052185),(1151,869297544701878422),(1152,76170997623372957215072426),(1153,918840439406518426),(1154,562982392772861988),(1155,129206710657187),(1156,314473646274547786197221392422),(1157,16711688375),(1158,3383679),(1159,38387896323314496458965048),(1160,38387896323316145659035704),(1161,136904701288617),(1162,70126220762173494508462216),(1163,72544035543945052127821949),(1164,1044962122310926447),(1165,8892199941622327484576),(1166,869299193969549462),(1167,207266331443260),(1168,140203907670206),(1169,71032583243129772234465454),(1170,136904701386921),(1171,8670969634171383308442),(1172,9408974513905283350715),(1173,1121500773102297238),(1174,128452427086181558586368041),(1175,869297544769233046),(1176,8892199942722040438944),(1177,14093884496544566853711),(1178,1720444884831821886),(1179,136902688022697),(1180,2031816),(1181,16712081609),(1182,139104395894977),(1183,16711688373),(1184,160950945671164982053787009060),(1185,16711606453),(1186,16712081639),(1187,113262516822174),(1188,140203236507855),(1189,1720444884831969342),(1190,1148521271623344282),(1191,8781695141208057634985),(1192,1148524020133961878),(1193,169882936098876),(1194,1638485),(1195,76170997618866606929567903),(1196,136904768413877),(1197,13423386818),(1198,71939794188723605458084010),(1199,1085496718383702214),(1200,8892199942721839112352),(1201,7859200287893102149796),(1202,13208364209916567371849),(1203,14093884496543291547703),(1204,14093884496543492874295),(1205,140203907703006),(1206,4686036004055584063548),(1207,175868431812642591380115019839799317397960155928174654),(1208,1071984267951423590),(1209,16711590041),(1210,70124818809618394554597512),(1211,136905372803144),(1212,71939646596776409353797790),(1213,9334921797192333541524),(1214,8301904120816382165128),(1215,140202632290487),(1216,139104060399809),(1217,1396151622572630041),(1218,131954818482281),(1219,14228693186),(1220,130307833209004),(1221,77077802650524625250238646),(1222,7121298996998348071081),(1223,1148521271623344298),(1224,1711436586065338421),(1225,869291495843684413),(1226,11806208973589176557600),(1227,11437274092114985525270),(1229,108203546810446375008264233),(1230,11437274092115052650518),(1231,229261060817021),(1232,131955623403632),(1233,8634112169872106864802),(1234,70730351788226115544768659),(1235,1044962120432017571),(1236,1071983718196240547),(1237,9187302805307043135638),(1238,8560311683878368100488),(1239,8892393620597372223599),(1240,111225344864161882050142249),(1241,68312352435422232300568732),(1242,6003873048565644573454822088712200),(1243,128658297348243),(1244,1071986469458731210),(1245,70730646814520908402647144),(1246,70730646787499310638424168),(1247,98966247841844),(1248,108202919607636519910039593),(1249,72241988714110318246510746),(1250,918837140468826260),(1251,14462756321575989264414),(1252,17114710079),(1253,11363757335096324431908),(1254,1144046258022211637),(1255,4612235524109629194296),(1256,1715941285204705374),(1257,572025879535648862),(1258,210564866326588),(1259,7859141737248246145160),(1260,616560336075018552395773157544),(1261,873798943896707223),(1262,71637488735172821102379162),(1263,71335294326897291684176051),(1264,5111761500859396944701738441474101),(1265,1720444884026400827),(1266,855786745484386458),(1267,8781695141208057520291),(1268,7600927854263769907350),(1269,124258908389563),(1270,103915862605979),(1271,1720444883825385534),(1272,37783433161279211171127318),(1273,9408924974858399916207),(1274,71032767724088454500753555),(1275,124258908332215),(1276,140203505017054),(1277,208915733127276),(1278,11476992165),(1279,13245041498890372005926),(1280,6789221562228831101064),(1281,70125113998057619821199513),(1282,128656686538949),(1283,140203706294465),(1284,102266796671027),(1285,140201558532279),(1286,9408924972659376513193),(1287,140203907309743),(1288,71939646596765414036332702),(1289,11437274092115052650534),(1290,11437445232199628939305),(1291,869295345343127705),(1292,932356736383549611),(1293,122608969900226),(1294,16980385964),(1295,16980287660),(1296,1720444884831682591),(1297,1720444884831625247),(1298,1040435979809480854),(1299,139653010940079),(1300,8523251547150365376681),(1301,76171182126845788119433276),(1302,8892402627797768020144),(1303,119860995194963),(1304,122609372348567),(1305,71637414930178279128506504),(1306,8707921659767035486354),(1307,1058450378654703779),(1308,1720444883825385566),(1309,1008928922883293336),(1310,208915598770267),(1311,7416419872882147139734),(1312,38387564223372725263777840),(1313,855787295844130979),(1314,9187320822454331687062),(1315,139104060186811),(1316,1711437685778645052),(1317,8523206504556082290853),(1318,1080992568462794877),(1319,9187397389146964590761),(1320,114856808354493030183444602),(1321,113263322398919),(1322,1067481766225600674),(1323,9335110951675620638893),(1324,132507192090782),(1325,1148538315328676014),(1326,15532428756830967447588),(1327,7416419872882147139732),(1329,72846340934452039373889689),(1330,126457259958374),(1331,1085497268139319472),(1332,1035927981531652261),(1333,1697925787183226909),(1334,9298082356639026282652),(1335,314473645794945954378525614105),(1336,8523251548799699968169),(1337,1121502422638174372),(1338,1720444885033402430),(1339,14020097521898660306997),(1340,9187383865151929393302),(1341,136902687924377),(1342,76171182144862936817508547),(1343,119859250700411),(1344,124259109609619),(1345,117112082825373),(1346,76170591758968490735272132),(1347,15033630841),(1348,131957099831405),(1349,819747501359243321),(1350,8634080632029593223327),(1351,945859288190328995),(1352,136347026006057),(1353,1071984270166769859),(1354,959373384130699413),(1355,7859249834636969795720),(1356,7859249836836194402440),(1357,122605748281490),(1358,129206912049330),(1359,139650460000379),(1360,8523323606392395554974),(1361,1085497818096558293),(1362,1720444882952609847),(1363,128657491206267),(1364,15504007314),(1365,109412288189644064143761482),(1366,113262651236539),(1367,126458804101314),(1368,7464521014883285708631071437627416),(1369,8338932739496235008195),(1370,140202632274095),(1371,8892402627248079315142),(1372,8560325192478562525320),(1373,8670987650768714547362),(1374,1148540515224379579),(1375,1071983718196175011),(1376,8818561578617231671459),(1377,7859182271295569412253),(1378,96718677547955176495046704),(1379,11437260581316170539046),(1380,139653010899039),(1381,14094177263506634293307),(1382,105565599555647),(1383,13872816333525359730792),(1384,15034171487),(1385,572011034853228594),(1386,76171182126845788119605416),(1387,1835093),(1388,1835220),(1389,1144037462735388731),(1390,16711688345),(1391,7121258459103539544200),(1392,16711999689),(1393,16711606425),(1394,1715941285204574270),(1395,136905372786872),(1396,8560329705973391835302),(1397,1245281),(1398,16711942337),(1399,16710549528),(1400,13208891165708055806055),(1401,11437553315291949621270),(1402,8892375602350102462600),(1403,76171219015830337924849850),(1404,15034122440),(1405,1008926177527169213),(1406,15385147566257972330546),(1407,96718234826099057001693225),(1408,314473646680578844193563852856),(1409,31132717844412317951049746),(1410,15385134050510482464818),(1411,584378731015118026148848926885),(1412,139103993241788),(1413,139101912670389),(1414,138554371817629),(1415,139103993036956),(1416,7859159753297432559769),(1417,1004408832393609375),(1418,756688303973269527),(1419,8707921669113622519971),(1420,8855473088856519991360),(1421,9371810782839703584831),(1422,139103993290945),(1423,75263491403740715653734536),(1424,102266125508775),(1425,8634085102639039438944),(1426,8855473082259450224692),(1427,2474709016915304755445956419665961),(1428,229256563482677),(1429,210564865810485),(1430,983018086744087238368238649385),(1431,2031840),(1432,1507448),(1433,3825639465),(1434,1071985918628880557),(1435,828748653367820424),(1436,9187347846801680384148),(1437,15385134055459090219058),(1438,8781690634857772146863),(1439,71939646596776409353871506),(1440,1076489519061647518),(1441,131407411994782),(1442,8671010170415514697886),(1443,6288170968432136660401778573959292),(1444,129206710624419),(1445,124259512279187),(1446,810740296265965623),(1447,92367097372725),(1448,8301904131263823216793),(1449,117112149917858),(1450,72544109475046431921832072),(1451,1720444882952659003),(1452,140202632290491),(1453,126452360945775),(1454,1638497),(1455,14056689230934203318292),(1456,8707921672961711890605),(1457,579413369261873683508621492378),(1458,17046675579),(1459,140202833617055),(1460,8080516169785152913555),(1461,309521886043610281603397730324),(1462,13624737991),(1463,75264413961645524434567334),(1464,67706930276891641863372936),(1465,116561118437440),(1466,1013432526403387566),(1467,109964048670784),(1468,1736825),(1469,314474553079800153585719148592),(1470,732891939128536614101915607076),(1471,16711491737),(1472,140203907621071),(1473,1004406083547381919),(1474,1711437685778292789),(1475,93696436785893249061896230),(1476,1062978720179380399),(1477,140202833830078),(1478,103915862737067),(1479,1720506457818644542),(1480,1080995314088116392),(1481,36876702078740270359707698),(1482,616566985941798689501686956184),(1483,136904701313193),(1484,102266796236863),(1485,1396151622304178207),(1486,76775645036653102706901160),(1487,96718677547956825762471984),(1488,6490680577825688097965428208623653),(1489,115759333264081156944863273),(1490,9408681751889541669027),(1491,9372022455321329320094),(1492,71335294362929935181734050),(1493,71939794188730202393526444),(1494,1445724208050479157),(1495,9408924972110828609702),(1496,68009198652322638539915417),(1497,3121473),(1498,2535603291982257610035910807035945),(1499,8301904131263286288537),(1500,1148547112294277310),(1501,842274297536159913),(1502,1720444884831920190),(1503,210015244476478),(1504,140203705983159),(1505,1711436586065338397),(1506,10403119255),(1507,140203505017022),(1508,1040437629345521833),(1509,1071985919434211494),(1510,75262569062031781549850772),(1511,8043627195683594125458),(1512,102266259726501),(1513,210015244632155),(1514,130305551278274),(1515,104466155389085),(1516,8523251546600273993878),(1517,767592343199653063989620260905),(1518,77076031587437219002122386),(1519,11437274093764252966950),(1520,76171071441878296795906217),(1521,5111756551216446610158013136617644),(1522,13020602547),(1523,8892393620597372362921),(1524,140203236270255),(1525,140202632290463),(1526,8781695141208057569449),(1527,8744675526429528965284),(1528,112162871140533),(1529,1062978718233223331),(1530,954870333856481429),(1531,58639691468378040452792471),(1532,14056711752231344865328),(1533,8670956115125022974135),(1534,136902688039081),(1535,8892402629997260972201),(1536,6863008519275973943350),(1537,15347970323293260890137),(1538,302086991293758627545447022617),(1539,130307363242181),(1540,124808261599429),(1541,76473745488014442264756411),(1542,1616862093603881057),(1543,93091900089109639502118932),(1544,140203504943297),(1545,1148520721666203814),(1546,37783433138757914365149204),(1547,42206883551859567470766568871793246362),(1548,93091900089109639636361236),(1549,94569275646117),(1550,1121500773102297254),(1551,559603305986690145413538037923),(1552,572025879535271996),(1553,878300893853974677),(1554,9187347847900856230034),(1555,9408708772937214533798),(1556,140203706032315),(1557,7859218298442515480729),(1558,4612172439626495467540),(1559,7859159751647963676825),(1560,8781713157805590405283),(1561,846779546229661850),(1562,1711436585125765173),(1563,7859128224800700661913),(1564,70126220825230486764150952),(1565,16711590057),(1566,70124486763723117825433736),(1567,1044948926493917320),(1568,1148547113099509926),(1569,72845197051658138817970329),(1570,1121502422638174383),(1571,574474002033287802400930152614),(1572,8855509136350269907053),(1573,70730351788228314702299290),(1574,70126183994798782717378696),(1575,8855513644349823500479),(1576,139103993290939),(1577,140203504943311),(1578,140203504623791),(1579,1076482920313839767),(1580,138554573168829),(1581,9298023808193998979221),(1582,842274297670394025),(1583,846779545692692634),(1584,1148549312391266462),(1585,13423018105),(1586,8338770589565932830883),(1587,15101288569),(1588,67103463608383188885553298),(1589,1139510223473844372),(1590,72846340749794557503545480),(1591,8523251547150365376687),(1592,8376949636931952490052127621267486),(1593,9298226471827102138524),(1594,4686036004055584088123),(1595,1245305),(1596,70126220762172394527023240),(1597,4686036005156035239995),(1598,4686036004055584088119),(1599,873787398823288983),(1600,1040455773703495846),(1601,140201558548671),(1602,8892393607402762928297),(1603,4612231011161266937912),(1604,1013431975909269657),(1605,122609372487854),(1606,16040845503),(1607,72846562344937562891083951),(1608,8744743096367059476628),(1609,1148544913472209071),(1610,8781708649257691160783),(1611,9187550532427431878822),(1612,115461271246303534890565694),(1613,140203505017057),(1614,945858734197148425462020522078),(1615,100065759666233),(1616,71335294344902343740719266),(1617,5152326320066700267504994978873404),(1618,16711753897),(1619,9187302806956243468435),(1620,15101239468),(1621,1076460377775333538),(1623,42374193235347076594587971066745233564),(1624,9335124487216131555484),(1625,9187518994583979081924),(1626,1445724207110955067),(1627,1067454278904684692),(1628,1135012671898730661),(1629,7084387493899106459752),(1630,9372026958920352137279),(1631,77076621914775524683792534),(1632,1148540515224502446),(1633,8744603467186022228116),(1634,130304208863397),(1635,1085494517682479270),(1636,8670956106328527184019),(1637,126455112474729),(1638,50779053851881583470403639),(1639,7121285486749557342374),(1640,139102516650171),(1641,264946674347497482404600463388),(1642,140203236245679),(1643,519989829192404724739403317395),(1644,50779053851881583403262005),(1645,13909417057456738754619),(1646,1085497818096607445),(1647,139102516650165),(1648,1891581670873112629),(1649,71939646596776409353871518),(1650,229256563884123),(1651,1040432131384615062),(1652,1058461374173634706),(1653,1040435979809628329),(1654,72846562326909969168187560),(1655,1148550409956630686),(1656,1085497266528575663),(1657,4706091024656767464244714648445094),(1658,14228070425),(1659,10625756950164750401559),(1660,113262516986039),(1661,96718677547956825762471968),(1662,140203706294479),(1663,7859258839086237155474),(1664,1148531167496429742),(1665,140203907334319),(1666,4612172442925231693850),(1667,1715941283325239351),(1668,96718530190178667869995049),(1669,6936804533563641110676),(1670,1148547113099706558),(1671,873797844385079445),(1672,842270998262964375),(1673,15704498299),(1674,7464521016093318657190533075542070),(1675,140203504705711),(1676,17047486559),(1677,127007687327907),(1678,98964167139383),(1679,16711606324),(1680,15705358435),(1681,138554573168797),(1682,138553499123836),(1683,8302021225953847820442),(1684,8781690634857772048547),(1686,128658296529007),(1687,8302021238048005726354),(1688,7859182273494592667801),(1689,139654890078331),(1691,13208440772759567261769),(1692,13208922725546103660648),(1693,8892199942722308923552),(1694,9408897946114548285614),(1695,8670969634170376511647),(1696,76170997605355808047456415),(1697,1144037463138140328),(1698,2031828),(1699,208920095703165),(1700,1062978719843868847),(1701,6678523090535762395284),(1702,139652205052030),(1703,37783433161278111659499540),(1704,7121298993149453271193),(1705,138554573144173),(1706,105564391481393),(1707,138551888117884),(1708,127007687401635),(1709,105565196886077),(1710,58035080741394615360127038),(1711,105561639608375),(1712,11437846116895210397755),(1713,14020606488581078204476),(1714,1144046259231162536),(1715,7121267470700773654676),(1716,986394983572717723),(1717,1245257),(1718,1638552),(1719,113263121064133),(1720,959373385405841557),(1721,100067638714425),(1722,106663500767381),(1723,111613651992722),(1724,767593552125670840301001302066),(1725,8707723493685574607012),(1726,102264782921786),(1727,4868367635367278013387759999541402),(1728,7527140876319328600212),(1729,8855473085557985108026),(1730,14228717689),(1731,1711473424000327788),(1732,864793395117137981),(1733,9187347847901661749417),(1734,1693419987324641335),(1735,6936804533563976687785),(1736,9408879933363896836265),(1737,1711498163415105661),(1738,140203705950383),(1739,230910328258685),(1740,105565331120191),(1741,1720514708115996782),(1742,1711466822836895809),(1743,14131016675471229861943),(1744,76170997605355809389633719),(1746,71939609590682877617750162),(1747,111228259710937055728861288),(1748,63475763668198435427893396),(1749,959372836052836505),(1750,16644792533),(1751,572025879535648830),(1752,13208332681418627276841),(1753,7527140876319328641172),(1754,7084387462558729584693),(1755,864790092890742843),(1756,1143983032211701822),(1757,27916871139834514072988436216785813528),(1758,1144045705381118014),(1759,139652204838995),(1760,1017930626794692770),(1761,115461271246285942704291899),(1762,106663500800151),(1763,1711473423597674618),(1764,927842140230459543),(1765,14020390289414376366202),(1766,116560715784250),(1767,14020669515890211324029),(1768,1711507508860788796),(1769,616558219569349973360910762130),(1770,1040446975664078994),(1771,124258908332213),(1772,109963646271546),(1773,8670929096825860694165),(1774,98966247645236),(1775,138554573168812),(1776,1058450378587398298),(1777,1736856),(1778,12214247475),(1779,8228234262303594733746),(1780,138552693194873),(1781,1017928977527300258),(1782,8080529691030267969695),(1783,66196289538246061134823594),(1784,115461271264321231934931038),(1785,1117003221728329884),(1786,999919527894032538),(1787,108205576227017358930927714),(1788,126457259802721),(1789,1835081),(1790,1835208),(1791,17046659179),(1792,1121528264047263912),(1793,571996610686721521227194974366),(1794,5152356033651507390381522964447419),(1795,14094177263506634522718),(1796,1121528264047263897),(1797,75263934175138629668774024),(1798,23021316042831373384882073439620278944022687719560),(1799,130304208838818),(1800,945862965659067162234245300318),(1801,131949919068267),(1802,9187343339903450939544),(1803,9372026984762365960366),(1804,5111662454171237448989786793369698),(1805,1148544913539555518),(1806,1148550411030372527),(1807,138552693424252),(1808,68613624623572270436753463),(1809,58337681405931763935813792),(1810,1148548761762652315),(1811,860288694569083016),(1812,116560447348790),(1813,72543851211623300177846431),(1814,109963646017594),(1815,1080995317913796767),(1816,98960409075771),(1817,105565196853305),(1818,9372081028500267327591),(1819,139653682085999),(1820,1736777),(1821,1736904),(1822,136905372803284),(1823,68010268694094298607763608),(1824,7010605019007892521111),(1825,39549320105157562558172091297087266871),(1826,15533194447941115641954)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c429981410259 0x13bc4b78245146e 0x89c4ab802d0a06 0x34846cf87c28283) (w 0x20a41a8883a8f87 0x357c0a08b9c9077 0x162c0ba887710f2 0x2b6426687f10cc2)) (q (w 0x2e720a0c0a11c76 0x28471d8c5114f6 0x13044668ce882eb 0x13bc0d785ad08ea) (w 0x16ec2f085bc92af 0x195420489df0b72 0x255c51b82f90012 0x16f60d7866d09de))) (q (q (w 0x207c43784630fad 0x20543c189578dfe 0x1f0a40ac7f110ee 0x11a440a84f10b7a) (w 0x21dc43c8d5f0cda 0x2b640ba88430fe2 0x1f5a050c1410142 0x210c3ce8d5f0096)) (q (w 0x2846f141418fe2 0x21dc6ae88788143 0x23ec0b485e10b76 0x3684203865311c2) (w 0x62c6ae887682d3 0x331409641759aa6 0x238413b8a350362 0x101c0b4865308fe)))) (q (q (q (w 0x8fc1a4853b1b42 0x5a61ba8373005a 0x5a40bac17510f1 0x2ff4266802d0a06) (w 0x2b6471d837506e6 0x30ca0b4c0a10692 0xc4c025418b90d6 0x20ac3fe87e30f52)) (q (w 0x191c484453b909e 0x159c0aa87350a7e 0x38d45a6822b0e02 0x1fec3f08b470f8a) (w 0x220444b888f1052 0x14ec6ad81408b7b 0xd2456c84cd1c3e 0x390a0a0c1690142))) (q (q (w 0x255c3bb47c38b76 0x6ac3e189fb0f8b 0xe2401486250b5a 0x3522312c46910f2) (w 0x22f23e1c5bb1c42 0x35745928b190f8a 0x19b423486250f86 0x1fc442185bd10f2)) (q (w 0x50453d834918a2 0x2b6471d80a102d2 0x50426681748283 0x28656c80a10692) (w 0x38ea0a0c8c70b59 0x2820b4c0a1126e 0x159c4d841759286 0x18962658bf08b7b))))) (q (q (q (q (w 0x5a40508ad913b2 0x7d42008c328f87 0x140c283802d174e 0x14c400480a913ea) (w 0x50611c81410a66 0x177c00c8cc908c1 0x31440a084cb17e2 0x5d43e18b9d15b2)) (q (w 0x38ec49d80a102d2 0x199416b8de28143 0x2b6432d80610142 0x2861618c5c80c3) (w 0x5063c0877314a1 0xdec479843f1c7d 0x2d6470485050d3e 0x18428288e51716))) (q (q (w 0x1414472827515b2 0xfaa0b4cad900c2 0x133c01f8109010a 0x115430a851d0bae) (w 0x1984332858511e6 0x23d45ac84cd02d2 0x23945c5837b0d3e 0x1860308ad90a0a)) (q (w 0x2162ab84490ab5 0x5a622284410aa9 0x5d61ed88f90011 0x10062ad86b30aa9) (w 0x21e2230c2c314e1 0x37b23e1c8711c26 0x1f162af8da50246 0x155c0b581231bdd)))) (q (q (q (w 0x1f8631185f282d7 0x176240acb411b49 0x7ec31148299682 0x21da0fdc55b0aaa) (w 0x1f5a435c879149a 0x249434648979bca 0x22ee1ec88ba918f 0x188a47cc3d71965)) (q (w 0x23d42ab495783fa 0x9b24b7c401128e 0x37d44d24999912e 0x27660d382fe934b) (w 0x91426b88df11b6 0x111422089a889af 0x277e30888fa91bf 0x27d61228d1b00c1))) (q (q (w 0x1d624efc40713bd 0x9dc3334a3585ae 0x2e8c34a4a4d8aba 0x29b600d8a6c94c3) (w 0x37aa4d2c0a91349 0x184c3b74a719a7e 0x2c660048409005a 0x332401684751711)) (q (w 0x132c2d68a711632 0x23840308ad9099a 0x20a258cc9f514e3 0x29c6bf48299a82) (w 0x914266882912de 0x12c3ce4b258362 0x12e42187d70fe2 0x4c0258d2f010d)))))) (q (q (q (q (q (w 0x3ac1a4806102ea 0x225c126404b81c2 0x1a543c186f90fae 0x387c097853b0cda) (w 0x5d60b08a79025a 0x1fc43dd866d14c1 0x14ee3eb881f10f2 0x199c144817510ee)) (q (w 0xd2400380030096 0x1844b780e101d6 0x11d458b8bf082eb 0xc0c59285e102ea) (w 0xdd41b280a705fe 0x6c41228b1912de 0x2b642668a711052 0xc94583417580c2))) (q (q (w 0x152c025812d08ea 0x29c17f830311ba 0x6c412280070006 0x1604266882919f2) (w 0x29c40ba8d590afe 0xf6c40a806115b2 0xc00381750afe 0x1962025c06114e2)) (q (w 0x5140ec817593da 0x375c0f681650bae 0x5d240ac1a3004e 0x20ec3fd4175804e) (w 0x9343e482509053 0x1a1c61087770df2 0x387a128cd4d1052 0x65414482511ab6)))) (q (q (q (w 0x4bc0a28b7f0022 0xbe40ec8229047e 0x23846eb8d3302ea 0x7c42f085ad0346) (w 0x13342eb80610aae 0x293c0a2417595b2 0x175c0ba820f0642 0x131c013896f102a)) (q (w 0xf5426585ad078e 0x375c4d280090766 0x133403088e103f6 0x32f20bac04b15b2) (w 0x1d443e1853b1b4e 0x8fc43b86870ef2 0x158469983030cb2 0x375c0258d530b02))) (q (q (w 0x94656c84cd00c2 0x1f840d18d7b05f9 0x175c26383b30b5a 0x16046eb8145099a) (w 0x18ba0d1c9a50012 0x1a0c3bc87510f86 0x1fdc1498b9e8f93 0x32f43ee88250f82)) (q (w 0x1dec10086b90f92 0xbdc2d6868303b2 0x196411f88770346 0x354c2b08d3304a2) (w 0x16046eb81450bae 0x1334030804b02ea 0x240c0d1425195b2 0x83c18f802d014e))))) (q (q (q (q (w 0x51412885ad003a 0x5d42eb85811bae 0x2b64266804b00c2 0x624706417591c2) (w 0x188c0f88ac112ae 0x6261228161192e 0x21dc0d1c7c30a75 0x188c0b58b3f0692)) (q (w 0x6240a48aa1004e 0x7ec1ed82450006 0x199c2668625000e 0x18456c81750096) (w 0x6264ab82f882d7 0x91408d811d0aae 0xbfc091855683f7 0x2a8401380a70c46))) (q (q (w 0x12c030816b03f6 0x16b20b5c175048a 0x68a0fdcad903a6 0x26a41a488770c4a) (w 0x2a8401386230f8a 0x1604122800303f6 0xf6c0258ad9099a 0x1c030816b0afe)) (q (w 0x6242af41a382ea 0x46e122811b023a 0x29c3118d2905fd 0x68c08d8aa1004e) (w 0x1840b5857f07b6 0x5d412280070096 0xd9431187c482d7 0x9140038003004e)))) (q (q (q (w 0x31140a4811a8313 0xf6c0c4802d1542 0x5ac49286610afe 0x1840258175000e) (w 0x6ac2e685b28097 0x1844a2804a8237 0x18443a385ac8097 0x210c44b81e28293)) (q (w 0xfbc0c3866682d7 0x27dc0b841758792 0x155421f8175030f 0x2a400483d90772) (w 0x2140b484c70996 0x18402588e10056 0x22ec4f5408595b2 0x133404285d7007e))) (q (q (w 0x12c4708ad90292 0x115447c408580c2 0x5d64fa80848293 0xe240e9816d18c9) (w 0x12fc0d384c105fe 0x1a520c4c2450b5a 0x2ed43e341418282 0x504448882b0fc6)) (q (w 0x1f0c43b8d531a66 0xac01481888283 0x2140308ad90096 0xc844ec418982ea) (w 0x91426585ad097e 0x1ff43a987a88347 0x1d4c3ce41a78fc6 0x68c0c441fb8fe2))))))) (q (q (q (q (q (q (w 0x21656c808502ea 0x190c31d81d10b59 0x2142bc860708b2 0x12e56c80610096) (w 0x16042a38ca70281 0x11142208a4d0ac2 0x13bc26383490712 0xa401580090152)) (q (w 0x14ac297852d0ca6 0x2b6426680610096 0x5064d28aa8810b 0x12c2958653010a) (w 0x18c66b408580c2 0x29cc0a4801307ce 0x2da41b084cf130e 0xa400480a909de))) (q (q (w 0x24940a084cd00c2 0x14b432a8653010a 0x184025852b0a5e 0x9e4522406395b2) (w 0x13bc676838904ee 0xac004860708b2 0x5042bc84cd0052 0x14ac297852d0ca6)) (q (w 0xd02042c5790cc6 0x269400441418c0e 0x18c2bc80850282 0x194c296852f0a56) (w 0x12e0308ad90096 0x2384261816d182d 0x18e01580290cae 0x18c32c89f70e6d)))) (q (q (q (w 0x111c22585550b02 0x12c030802b1902 0x1dc44868e1080c7 0x5065b18300810b) (w 0x3bc434414991b2 0x214342417581da 0x214528418990ee 0x12a042c8771a66)) (q (w 0x31640c541a39c0a 0x6bc2dc84c50812 0x2dd4128cb890c26 0x184031804b0346) (w 0x18c28b804a8347 0xd0454680848683 0x68c6eb804b09e2 0xfc2a48754810b))) (q (q (w 0x2420482e50b62 0x94401680a702ea 0x12c33081a3010a 0x35640308dd700c6) (w 0x5d6470808580c2 0x7f42bf83db157d 0xb40d6830112de 0x48c3118b6e8347)) (q (w 0x9c07783011bc2 0x11f426181750346 0x12c03080850cae 0x133428b408580c6) (w 0x141c56c41758096 0x214031804b02ea 0x111c225855480c7 0x1844a28062810b))))) (q (q (q (q (w 0xb410785ac80c7 0x175c031804b0a06 0x19842c08dd7028a 0x1846ac886b00c2) (w 0x68c281886a82eb 0x11f423f84c30012 0x12c03081750cae 0x111c2f9808482eb)) (q (w 0x12f40168e1709ae 0x5d4463836106c6 0x5d6031804b00c2 0x21604282510059) (w 0x9442c081871901 0x214128802d163a 0x12c0318175163a 0x277c016408580c2))) (q (q (w 0x12c0308251010a 0x2160318175163a 0x18428181a311c1 0x61e261847d0cae) (w 0x61c00489df0a2d 0x5d4042847d08fe 0x1252042c04b00c2 0x141c0308063146a)) (q (w 0x1a4a031c04b010a 0x2be20bac66d13aa 0x12c042850700c6 0x216304802c80c7) (w 0x18a0a4c0270291 0x113a031c061128a 0x6220c3c8790f86 0xc0c2668d331aa6)))) (q (q (q (w 0x184031852b09e2 0x2a40168c330096 0x18403186551552 0x349a0c4c04b0a06) (w 0x2aa4054802d06e6 0x195402585030312 0x61a0c4c06100c6 0x1604295804b09e2)) (q (w 0x624030857f00c6 0x29cc06441878cc2 0x2a45b4802d008a 0x4c70580791552) (w 0x242c49286610afe 0x1954329804b0a06 0x61c03080630a5e 0xc8c52a861c808b))) (q (q (w 0x289c004886b1302 0x14ac297852d0096 0x184022818700c6 0x522022c061128a) (w 0x14ac02280a701de 0x12c031852d0a5e 0x2524479404580c2 0x2e2c03085050097)) (q (w 0xf642aa4063808a 0x107c23240a98c32 0x61e6aa83908193 0x33520c4c3791925) (w 0xb443ac41a386f2 0x18e0318ad8835b 0x2afa0b5c16b0fad 0x1c01683db0c36)))))) (q (q (q (q (q (w 0x131c06080aa841f 0x94630985b88157 0xb960b483b30801 0x59c1618c471451) (w 0xd8e3098bec8683 0x15021e4c50f17d5 0x55414c80670e06 0x192467743d9879a)) (q (w 0x24fc67f43e78792 0x246b68add077a 0x28ea20fc47715ba 0x84c35183a5018a) (w 0x113e16a836f1b16 0x345c016850d124d 0x11f62eb803e88ab 0x130623b84bf8916))) (q (q (w 0xe41f384c38cc2 0x1964020845509a6 0xe623b83c9083e 0x345c016850d18a5) (w 0x130c061805c8083 0x2b741b786a103e2 0x134c11d800307ce 0xe402084770cb2)) (q (w 0x111463440418792 0xb4286805d8d3e 0xe400182450082 0xe61e484770cb2) (w 0x309426040419196 0x7c41da8d6d106a 0xdbc22786a1001e 0xf9c1e48add005a)))) (q (q (q (w 0x10401c84d30992 0x14345ac805c8083 0x1061e484770082 0xf240168d17136d) (w 0x239201cc0410072 0xe601c850d16b2 0x2fa4020c3c90059 0x14344a4405d8072)) (q (w 0xe601c805d0187 0x1e6a02ec3830fb1 0x27c46bc807f1562 0x26541458d4f0696) (w 0x1d4435c88231a2a 0x1de43bd86ff0e66 0x36dc02e8dcb0eee 0x17633e8dd91aae))) (q (q (w 0x2d2c1148e15194a 0x134c4db86591502 0x1fe01c8477033e 0x20d401f80c907d5) (w 0xed400785d71ada 0xe4504805c8193 0x63409f88a880bb 0x379c008805d059e)) (q (w 0x1a8c32a8bdd0192 0x7c40fb807f09a6 0x329401381fd0d66 0x122a02ec4d30192) (w 0x175c01f8cff04aa 0x17432c86610cca 0x7f423b807f09a6 0x134c25f405d83ee))))) (q (q (q (q (w 0x119203fc66108ee 0xfc45483eb003a 0x3261da85d70b1e 0x1c1248ad505f9) (w 0x12f423283eb155e 0x163c2eb803f09a2 0x2dfc23b80c90cb2 0x20c57189730cc2)) (q (w 0x134c03f80510cca 0x7f40fb86a300ba 0x35ec454405d8072 0x162c16d825b04ba) (w 0x35b4330866500fe 0xdf426980390bae 0x30546db8db48193 0x28243d6804713c2))) (q (q (w 0x19944b9807f0512 0x134c33e80c916fe 0x174350837906fa 0x3864440405d8072) (w 0x351c72287768193 0x134c69080c91a42 0x340c0f784210b0e 0x24ec507830b0c1a)) (q (w 0x17601c84c900ba 0x1a7c350850f0701 0x1746608af68193 0x63613a866109a6) (w 0x6343108cc10d3d 0x1434472405d80ba 0x12943d1418d80ba 0x348441988611186)))) (q (q (q (w 0x2a5c4378d5308e2 0x51429a8973001e 0x175c11381d90242 0xb3c5dd412189a6) (w 0x2dfc05e807e833f 0xbd432c8121033e 0x13240c682f305d6 0x10fc22284c71152)) (q (w 0x1a8c34f88f50bc2 0xa4015850d0c92 0x17601c847700ba 0x1fe0ef8c070b71) (w 0x4860f2868b0f95 0x7d40f78aa30829 0x1a8432480390192 0x25ac282893b0bfe))) (q (q (w 0x1744b5849700ba 0x63670080c984ea 0xfac23a81d512c5 0x11942da8655076a) (w 0x22a426884bb0ebe 0x143c34e838103ea 0x100c0c6866100be 0x63602e80c90072)) (q (w 0x1a845dc850f18c1 0x1e1c332419f8d46 0x63602e819f031a 0x134c3d6891713c1) (w 0x32601c818d0192 0x326064850511c9 0x1a7a0c6c61511e5 0x24a40c6c18d157a)))))))) (q (q (q (q (q (q (q (w 0x32602e80c918a2 0x1a7a0cfc37f11cd 0x31541bf819f0d9e 0x67c69e86a2833f) (w 0x32602e80c918aa 0x303c173419f9876 0x1ddc3bd86f90d72 0x1f32090c1211412)) (q (w 0x349409087ff185a 0x16ec03f848b008e 0x199425d82890b6a 0x67c28284d308ee) (w 0xe4287838103ea 0x324652805d0d3a 0x143c33580c916fe 0x1fe472805d0a1a))) (q (q (w 0x3144494818d00b9 0x23a402f412180ba 0x1fc62a82c30cc6 0x17602e80c90242) (w 0x219c40786fb01e9 0x199a03fc7a30fee 0x32441688435007e 0x205a064c05905a2)) (q (w 0x7c401640f5893a 0x131c2988d688243 0x143430a8407192a 0x67e5758860831b) (w 0x6320f2cd5b1455 0xeac4ad418d88ee 0x8ac1458b5e83e3 0x353a12ac3130d16)))) (q (q (q (w 0x2f14143425b8626 0x1ee424e87b284bb 0x3d607a881c84eb 0xa040dd8bc50281) (w 0xddc4fb823f0a5e 0xd42a382828377 0x3752173c2431696 0xb9c67f8237195e)) (q (w 0x11dc3338a830916 0x90468d438380ba 0x2a6c2b98cfe8793 0xe0c173850d0a1e) (w 0x17423b86670916 0x11dc02e8ae30376 0xb9e269847c8377 0x1740dd8ae70cce))) (q (q (w 0xe0e206869e8377 0x143c016837d17b1 0x90c01a83830a1a 0x122c67f84d1017a) (w 0xae4162847700ba 0x27dc2688c08806b 0x282c351424388ee 0x2ae0ef895b0156)) (q (w 0x3024474861b1679 0x2ac2868d6f09a2 0x17423b80350486 0x315437640358376) (w 0x2d2c4fb80090812 0xd4295860f11c6 0xd602e84770792 0x296a055c75d1551))))) (q (q (q (q (w 0x6ee02e81890186 0x286a121c6050d3d 0x19621c1c55d0a5a 0xf9e12480090a5a) (w 0x18cc3f487571001 0x1d4435c82750416 0x351c43087790ef6 0x209207ac87701ea)) (q (w 0x262a03fc88f00fe 0x71c17f42758c32 0xfae11c89c5064a 0x386a206c5810cc1) (w 0x2aa220ac05d157a 0x10540dd441f80a6 0x7e41c1896e8377 0x1a7c350850f0702))) (q (q (w 0x261407a43838186 0x157203fc07f1aa6 0x103403f40f582ca 0x132401a805d0072) (w 0x83a03fc4d30376 0x764113802b004e 0xf9c68d8129023e 0x32416c8051067e)) (q (w 0x122c2eb88a900fe 0x17401c847709a6 0x1460dd8665006a 0x1fe2bc86050705) (w 0x17401c81bb00a2 0xfc2004051806a 0x13442698c090bae 0x174286850f1ade)))) (q (q (q (w 0x2a41e3403f80a2 0xfc0c4895b0a5a 0x1440ef805d05ce 0x92201fc05d128a) (w 0x14b432c8c39059e 0x7c44ad8005000e 0xd402e847705ce 0x1fc01f80510cca)) (q (w 0xd402e8039007e 0x244748922807f 0x241c4788247031a 0x14602e847711c6) (w 0x174307852b0ebd 0x7e42f9407f807e 0xf6c6208555024a 0x14ac68682750eea))) (q (q (w 0xfc028807f0c1e 0x17401c8477006a 0xe6250878a806b 0xd601a8ae100b9) (w 0x1fc201fc52d0151 0x361c43b40518536 0x76202ecd530ee6 0x1fe10c839d0306)) (q (w 0x1672054c56f1065 0x29462540c98c8e 0x1dcc6898d62814b 0x36c43df411f8ec6) (w 0x18fa092c87b106e 0x60e10d819703aa 0x21ba0c4c05904d1 0x15a4419418d8bc6)))))) (q (q (q (q (q (w 0x86c09f81968377 0x7e67178e2483e3 0x822107c2b70501 0x352a104c30d1766) (w 0x160c0c7424797a2 0x1fc41f281fa8493 0x9a61ea83b883f7 0x2cba095c12b0cb1)) (q (w 0x3242cf4035806a 0x166c39d8d628193 0xde430142758cde 0xc361698a3e85cf) (w 0xcfe22083b31895 0x330a01ac4c90069 0x1cb440f438388ea 0x21843ce87bb1aaa))) (q (q (w 0x3455c43c790e6 0xb040068c6c87cb 0x594006819087cf 0x10860da898e882b) (w 0x21a19fc33f098d 0x332c32f4435801a 0x3d62c180f48883 0x210a0ccc2010331)) (q (w 0x21ba227cad7006a 0x3141a244558376 0xe9419081bd03ae 0xa5c45140c5873e) (w 0x1fc414b881e868b 0x2a6054887488cb 0x2a443dd447190e6 0x83a24bc87308fb)))) (q (q (q (w 0x1d6a107c23700e6 0xab43dd44bb8a5e 0x29a450144bd903e 0x13060918170897f) (w 0x2eba261c2cd031d 0x29c62544c582c2 0x133e1478c148997 0x2be21f0c3e11ba5)) (q (w 0x3ec6a844d795c2 0x140e01a8d4489df 0x1a0a283c61b0d3d 0xddc351450d8b86) (w 0x14ee5b3802c8a1f 0x369a14ac2950f49 0x16046a9805d0e9a 0x90c34f85e10ac2))) (q (q (w 0x326c0318505099a 0xd4227850300c2 0x1414030824310e6 0x1762278503006a) (w 0x17602e86610a05 0x18406185070081 0x140c2278505006a 0x10643c803580ba)) (q (w 0x17606980d104dd 0x2e1a061c6ff19c1 0x1bfc35c824d1742 0x2e14670877b0df2) (w 0xe42068c31306a2 0x90e189820b175a 0xbe2137c4e11615 0x7ae11081eb03de))))) (q (q (q (q (w 0x1472227c47916a5 0x1ea23cc43f0896 0xf761ee8503800a 0x1ec09d815f0325) (w 0xf72283c0090a0b 0xf760bb802b004e 0x15060de8d0b003d 0xfbc1f68101083a)) (q (w 0x151e169800d14be 0x84c0ca89470739 0x5da2a4c02b004e 0x15240ca839d04fa) (w 0x594109819482ef 0x6f4711801e873b 0x1541f783ed083a 0x3ec0048a5f07aa))) (q (q (w 0x3463c806f01d6 0x1ea037c58305a6 0x13c21f89ad129e 0xf5c2a383ef00b2) (w 0x160c1ce806f005a 0x5da037c2d3001a 0xeec0de801f0432 0x84c61e41779aea)) (q (w 0xfb41e9802d00f6 0x2042828d7502ee 0xb4c006804f00aa 0x58c1ee404f80de) (w 0x84c50181950276 0x151c03782d3001a 0x1c7409f8df28103 0x141c1f8800300e2)))) (q (q (q (w 0x20401683d30876 0x297c2a38101126e 0x1bc169800d009e 0x7c22d8ad8809f) (w 0xa455c871d027e 0x30ac0378073001a 0x13c07d8a5f00aa 0x1c626408185a6)) (q (w 0xa407d8c2b0102 0x13e037800d009e 0x13c037c58b1a89 0x108c11e8db28103) (w 0x11ec07d848b00f6 0xb4c0408c2b00b2 0x122c2118db280f7 0x1bc169805908f6))) (q (q (w 0x13e027807b046e 0x13a2037c10114bd 0xd428b407b884e 0x16456c40818a26) (w 0x34169808b12fa 0x12fc0ca404f809e 0xee2080c2d3001a 0x280a0bbc6550cae)) (q (w 0x87c16985d51496 0x1fa109c00d009e 0x7540e381d31c4e 0x280c01680fb0426) (w 0xb4c1ce821f0baa 0x16041a0407f801a 0x2872109c52b038f 0x28721a0c68f0656))))))) (q (q (q (q (q (q (w 0x363c00f43bb8ba2 0x91612289d887a7 0xbea1eecc330711 0x309a1f6c9e518b6) (w 0x11a4517416382c6 0x1fb41a8881a883b 0xb7c3f2443b89f2 0x30043fd42df9636)) (q (w 0x16ec52444698fce 0x36fc01a841c88f7 0x13a60d68af8897f 0xb2282c57912b1) (w 0x2a746e04507998e 0x145e00c84ea8a27 0x25922a3c03510a5 0xd43f64549981a))) (q (q (w 0x15a627b84f30ffa 0x156a2b7c91f0cbd 0x32d4562455b9956 0x163e1c2807a8ae7) (w 0x167600085250e49 0x21a2cfc45b1531 0x2bd22e6c0570206 0x15f42ac45d58b0a)) (q (w 0x87c2c48a2c8ab3 0x117c2c483ee8be7 0xeee1dd83408c13 0x22dc35586bd02a5) (w 0x1adc251806700d2 0x35c2918543029e 0x14fc326827104da 0xa6c3b487350ad6)))) (q (q (q (w 0x1a63b088c502aa 0x14fa06bc67b1675 0x458186d10bf2 0x53e326822f0462) (w 0xf84065811d1799 0x2f3c0e58a1f003e 0xca434784270472 0x640658bcc823b)) (q (w 0x277401b8c6a8197 0xc0658b0f003e 0xca434784270472 0xd426980448197) (w 0x32e065811d02a7 0x216208ec05b0b9d 0x1a6434b86770bce 0xf8601583888653))) (q (q (w 0x100c350844b0d45 0x1384298840a8ad7 0x1ef2270c5b30b6a 0x2e0427046138dfe) (w 0x1a3c0e484cd0bfe 0x102a0e4ca1d0b92 0x235432083b708b2 0x78c42144e18b6a)) (q (w 0x1b2c37a881f060a 0x138c58741e3897e 0xb42848c52897f 0x1726169893089c7) (w 0x18562bc85810135 0x7a634981e90d2d 0x206a30ec7170ee1 0x1822312c82b006a))))) (q (q (q (q (w 0x1c8c2cb4609801a 0x165e3b0890d0ec6 0x1e7a319c2c3172d 0x202c41087f31306) (w 0xa9629582a48c93 0xa92331c3d7156d 0xc32152c1670afa 0xd941d1430d820e)) (q (w 0x4ec227466b8642 0xb1c65b8dde8cdf 0x287a33ec3370afa 0x2f8a345c2c7196e) (w 0x32dc6d985df0bfa 0xd8c3458427058e 0x64a2efc52b0cfa 0xee413485530022))) (q (q (w 0x195c00e841b17c6 0x25d21dcc52b06c6 0x10941de801f0022 0x9a42d185548cfb) (w 0x8640cb801107aa 0x2433e83b9003e 0x164029852b058e 0x8ec32b805b0b9e)) (q (w 0x341a029c5df04b2 0x204444a89fb09f2 0x318c449885b0ff2 0x3121dcc4eb16ce) (w 0xb2062c3a701c2 0x1d540bb84050772 0x2b7c0b2854d0012 0x1642e7801f0022)))) (q (q (q (w 0x8ec2dd85df00b6 0x160c11e82370472 0x2acc34f40e18b02 0x195c32a8035081e) (w 0x168e1cc839e8773 0xee42d1877f081d 0x2b7c2a6854b02ee 0x150410c80590022)) (q (w 0x175c1c285db0012 0x8ec16381bd01c2 0x15f411e82370472 0x2b7a070c4270b06) (w 0x177c2a580590022 0x15f42eb8be114fa 0xee62c18425078a 0xf0a08ec11d0bbd))) (q (q (w 0x4741c2854100b2 0x160c07084250772 0x19f2070c2c70afa 0x176c2a081d500b2) (w 0x4761638425070a 0x5a43118035081d 0x5941ea82690aaa 0x8640cb818f0022)) (q (w 0x15040ea80590bb6 0x4741c284270bb6 0x2432b82c7127a 0x14c11e823b0caa) (w 0x314172411d81c2 0x1640f8801104d2 0xb1c0de8541003e 0x8ec32a80090cae)))))) (q (q (q (q (q (w 0x175c10f8b0d047a 0x109c08e80e100a6 0x16412c867c818b 0x3142128b0d0a82) (w 0x3840048053023a 0x14e163823b047a 0xb1c56181bd07a5 0x38620b8cea818b)) (q (w 0x31208ec5e51119 0x14e029818f884e 0x6162aa81850abd 0x4b20cbc36505f1) (w 0x29fc43b423b82c2 0x1ea42f287a0847b 0xf541de83e884b3 0xb962918b0484d3))) (q (q (w 0xe163f78aa5100d 0xd662fc83590d29 0x37c21dcc1b118bd 0x13d44e943c39a66) (w 0xf4e1908c0a878b 0x2e5a207c5e717a5 0x39c1c4442585b2 0x122a2a0c2ff05f2)) (q (w 0x283c645454d8846 0x102a2d1c69f0d42 0x106e2d985b90836 0x194c2d984450b6d) (w 0x8cc3288ac68bb7 0x188e11c82fe8bbf 0x1a0a1f0c02907c1 0x14bc57446518a4e)))) (q (q (q (w 0x383c31f467d800e 0x854636824907c6 0x15f42ae8cc7005a 0x51c0c9424982ce) (w 0x9240f080110306 0x2aa4297855d00e2 0x7740758c4711ee 0x1c60b3857d1452)) (q (w 0x235a0f0c4471461 0x4a60c58c330252 0x88a0c5c50b0059 0x9261d083a703de) (w 0x202345c5c31191 0x1a8471786998896 0x14240c546ab8d46 0x1af657d868e8317))) (q (q (w 0x2cda367c7290969 0x674464405580aa 0x9be13784be833b 0x1a3a25fc5090059) (w 0x1f407b407b80f6 0x10ae21580168ddb 0x2d5a2adc55b0aa9 0x1424090471d89f2)) (q (w 0xdb44bf8b670d42 0x25fc5b384be8243 0x85c1b783a4897f 0x1cb618584be8e53) (w 0x2b346a3830717f1 0x21ba39bc81f1012 0x1d400446138c26 0x1cee07786a080eb))))) (q (q (q (q (w 0x78a3aac3710745 0x78e3eb8809045a 0xb4040860d0d3d 0x1a84077869e8ebb) (w 0x1dd60c586a28ebf 0x34dc3d9477f9a06 0x252c43047878f7e 0x1dfc1858d008f4b)) (q (w 0x9c313477f9702 0x11b442947ad8052 0x1f1671e86608f7b 0x1f1424e84dd10c1) (w 0x161633085851066 0x21523e2c803109d 0x1edc3cc87ed07b2 0x193c325846d105e))) (q (q (w 0x1e6627c88788c97 0x19823dbc34b0bbd 0xcf435e47c792ee 0x111c4d4433d8d1e) (w 0x3bc040856b1576 0x14ac5e3860f13f2 0x1f261fc8cd28d7b 0x1faa3e5c7510d8d)) (q (w 0x1ed442388450c3e 0x36ec3cf47d99092 0x19ec42e479f8f42 0x19845ca86648fc3) (w 0x171418a8b7a8fcb 0x195c32981c6862b 0x187630e84b6838f 0x214a068c29f01a1)))) (q (q (q (w 0xf405647e98cf6 0x7dc4c78301065a 0x112c7178621197e 0x8fc1bb850f0d42) (w 0xcb653d8e08807b 0x215a310c67b10e1 0xf4a310c6210fd2 0xf4e5238367084e)) (q (w 0x19ee55387e11111 0x21c2025c04b0d45 0x188631080351bfe 0x133626984cd15b1) (w 0x11fc00280290149 0x11fe4928060814b 0x207c3e18c7b1011 0xd4022887710f2))) (q (q (w 0x11623f84cd1aa6 0x116022894500c1 0x1c9c48a81cd028d 0x131c6bb8cfe828f) (w 0x1fba052c477014a 0xd443f1447f8ad2 0xb0c0a345698f9a 0x23dc2ae41478b02)) (q (w 0x357c6ad896c8e4f 0x1f86591886c8f9b 0x218a022c4c90089 0x1645b847e18fc2) (w 0x33841898a5c8fc7 0x1fae4a9824c8fd3 0x23ea3f6c3670741 0xde470180810886))))))))) (q (q (q (q (q (q (q (q (w 0x326c4fc86bd0ebe 0x110e295860f178e 0x8e01080230bf5 0xca61a4890d0651) (w 0x1a8428585090d65 0x17ee60983770d46 0x16c2061c0c317bd 0x77e0ef8a7d17aa)) (q (w 0x2c7a0bdc05902f5 0x79c36846b38026 0x9fc0f684be83cf 0xb4308897883db) (w 0x20f454f88128d7b 0xd8e1b186bc8ffb 0x1a8c35086170315 0xdec1bc84e28c2f))) (q (q (w 0xa643f343798c2e 0x1af654587930f62 0x138e62a837f09c5 0x360a3d8c057010d) (w 0x12fa3ffc6931b86 0xdfc4a3480198aa 0x1de00180769007 0x2b2001c0030159)) (q (w 0xbc0044005800a 0xde01b8008805f 0x2201dc03b0011 0x27c00440438086) (w 0x27e455872a8013 0x522056c60f1371 0x135c42541498146 0xd6633c835889af)))) (q (q (q (w 0x7e2403cbe517ed 0xa7c12141f981d2 0x79634081e48487 0xf0a2b2c5651185) (w 0x161435543c38d22 0x204e3268b2c9023 0x2102406c6911019 0x19d42cb48158d22)) (q (w 0xf601a803c8b2f 0x9d240bc6911945 0x113c32c42758b2a 0x30d414681809037) (w 0x14b42978d74851b 0x138c62a87749047 0x20a61a98694904b 0x20a2415c3551441))) (q (q (w 0xaec1cf45f98bf2 0x37c085482986da 0xdb44a8882912c2 0x162450640df843e) (w 0x62c4a4853a8217 0x41c15e83a48a77 0x42e22f810a9053 0x242438086471259)) (q (w 0x8ac1a8815511d6 0xb0c332429f853e 0x20be66f8b088c8f 0xa7e2f38567053d) (w 0x1da41ac4ff1265 0x3cc1ca407781d6 0x6b435940f3869e 0x1ace1628758869f))))) (q (q (q (q (w 0x172229dcbe90a75 0xd5434b4759820e 0x15f45ff483789fa 0xa4411580d89077) (w 0x20f6623827e8523 0x62a420c21b1909 0x1d5242acc8913e6 0x394002475581fe)) (q (w 0x39400148579b8a 0x115c31d40e590ae 0x62c35248578af6 0x41410e801e8d4b) (w 0x4160de83a1073e 0x12443dd82990f39 0x1eec3ce82b110ea 0x1eec3ce82ab103e))) (q (q (w 0x207c1568b308533 0x27a2156c2890f76 0x2ccc3eb4491846e 0x25cc14c48598f76) (w 0x1f84610485b90b2 0xd241b68ca910f2 0xc0c1978c1b04fe 0x127c421817b1622)) (q (w 0xa6c3f882370932 0x216442d88750f76 0xa2414c82ad10ee 0x105c42b88ce8fc3) (w 0x1fc411b8a1711ee 0x1eec42d88750536 0xab442c87e10532 0x233a42ec5bb1aa6)))) (q (q (q (w 0x5b44ed852d0cc6 0x2474637827f005a 0x1f8450b88f710ba 0x21d414d87f1046e) (w 0xab43dd885910b6 0xa666a982890532 0xab643885c10d85 0x233a331c8f70c7d)) (q (w 0x2a24330887508be 0x216610e8ca88fc3 0x2a243f0885b8c8a 0x27245ef47e18b76) (w 0x37dc3eb85e11c6e 0x1d9c168881f03fe 0x1f416b82d9058a 0x1cc437e886f1a42))) (q (q (w 0x1ef242ec8751662 0x2bf443c87bd806a 0xb440ff88971376 0x2cc416b82d9058a) (w 0x21d4437887110ba 0x2a243f881551276 0x2dfc3dd887510de 0x332a16cc65b15c6)) (q (w 0x20ca42ec56117ce 0x12844304867894a 0xb6616c879c90d3 0x21ae31e8a670c4d) (w 0x31b407a83e30c7d 0x3ac01688f703de 0x27c2bd8a2903ba 0x31da07ac167198e)))))) (q (q (q (q (q (w 0x3d416188750582 0xfba1f1c5bb1512 0x276c016800f08ae 0x23dc2ae8a9302de) (w 0x2a242bd89a707c6 0x15ec57a886890db 0x21ee007879d1512 0x21b61f1886d00e6)) (q (w 0x216039808513b5 0x129c444c94510e9 0xf54042888d8f3a 0x2a242bd886d07ae) (w 0x21b64468a88810b 0x1cda446c6b3165d 0x18fc1ba88790402 0x105c2a989471006))) (q (q (w 0x15ec2dd82810506 0x117c04283e30532 0x1a04544872b111a 0x20242cc81808e6f) (w 0x30843b8870510e2 0xc4c1bf88791b9e 0x16661a4881f0fae 0x1c1647b8c8f0059)) (q (w 0x16ec38283750b31 0x1666544845f0af6 0x166414385530c75 0x117c39b82b7057a) (w 0x15ec2dd886d111a 0x1cac41980851512 0x9dc1ba87268e0b 0x5bc0a4802c84ef)))) (q (q (q (w 0x269c3958277050e 0x33e414042778af6 0x284213bc72b04ee 0xdfc6a1473791ee) (w 0x15ec20b85990e6e 0x14722ccc3e31512 0x210c2278da901d2 0x3f41f780830932)) (q (w 0x21d4016889b08be 0xa0414382c502de 0x15ec4d3872b0b32 0x20e544808504ee) (w 0x20c68782b70eb5 0x15ec4d3872b07c6 0x1c141f1887b1512 0x9a45bc40839066))) (q (q (w 0x2184544857b08be 0x3a0b7c875093e 0x2baa13bc5d50d66 0x8fc1ba8281058a) (w 0x9dc4308adb1012 0x1004302816f0a0a 0x20c29683d51526 0x2141f18a890af6)) (q (w 0x181c42b40839066 0x2a242dd88330106 0x21d2041c8750946 0x251404140858946) (w 0x7bc01640839512 0x7be2df887082df 0x9de544857b119d 0x23021f1c5f510e1))))) (q (q (q (q (w 0x1f845bc43ef814e 0xab213bc89b04ee 0x366449a81ef1056 0x20c13b881f0cda) (w 0x20c6cc8a7507c6 0x132442943e384ee 0x214c3e484b48803 0x534264887108de)) (q (w 0x210c07b8395041a 0xab424c84a709fe 0x127c4308a890c52 0x1e0439186ff0cda) (w 0x1bcc36d86c10f06 0x1ae40f781bf0d5e 0x1fc414b83e30f12 0x9dc40f80831b32))) (q (q (w 0xb410881ea829b 0x52c0ae8cc702f2 0xc0c1398229046a 0xe4467b805d1012) (w 0x8040798395158a 0x14dc2dd845f0c7e 0x158437f849f10c2 0x1b943c186b51b1a)) (q (w 0x6fc35786db0d82 0xf8c3c486b903de 0x20c6cc87f1052e 0x33c47b8277103e) (w 0x310a02eca89029a 0x1eec1668a630aa6 0x80410187d70c7e 0x1e7407b839519f6)))) (q (q (q (w 0x6fc35786db0b76 0x20c3f8829703de 0x2a2422f8277103e 0x129c010849f10c2) (w 0x1584251883300ba 0x1e2435a86b91b1a 0x207c3f883e30f06 0x8613b80831b32)) (q (w 0x100202ec3171841 0x2e4387890d177e 0x1742f0863f0402 0x20cc22f84991086) (w 0x29ac6c684a30ac2 0x16ec3368d990042 0x20c3f882971512 0x127c4308277103e))) (q (q (w 0x2b142d188088043 0x18f431d820108b2 0x1a7a02eca890b76 0x3ce50780b98316) (w 0x197c0a6c99f0ec5 0xa5c02e8561037f 0x2a2440f886101e6 0x1744cf871080bb)) (q (w 0x181407980830fe2 0x127c430802110f2 0x2a2444482771512 0x117c2c8863c8043) (w 0x20ca02ec9f30c1a 0x1a743134083895a 0x17245ff843f03fa 0x7ae2b08ccb10ba))))))) (q (q (q (q (q (q (w 0x117432f81bd1a39 0xb43c18cf10d6a 0x105c07786970fe2 0x172421e8bb70692) (w 0x41c0f584f1043e 0x21e42dd8a890042 0x3b42e6420d9116 0x87410b801f005a)) (q (w 0x11642c880130c7a 0x32a2108c45d08be 0x178410881138226 0x222c1068299121e) (w 0x210c32d868110f2 0x41c0f584f10932 0x7ae2dd8a890042 0x85c1b785c900b9))) (q (q (w 0x842dd81eb0316 0x1760838a890cb6 0x172418182990add 0x387401683710eaa) (w 0x1164654821d020e 0x168401084551912 0x2a2402e84c90cf6 0x7ae34084991086)) (q (w 0x21ac18181fd0745 0xa642c8856f0c7a 0x196c54485bb0d02 0x15ba106c02108aa) (w 0xc0c0de87f11a3a 0x8342e48bb7082e 0x116422a867b03d6 0x322400e821d0992)))) (q (q (q (w 0x210c02e85a11952 0x8434081070932 0x21ba02ecc771512 0x117c64241eb8042) (w 0x17444d420d843e 0x84654a808a80bb 0x17443a893b1511 0x8425282d884e7)) (q (w 0x21d4139883304ef 0x36645de405d80ba 0xb6615b8b1084e7 0x2dc2042c2770109) (w 0x16406381f11952 0x1e743eb8c2b001a 0xa6415782a30b12 0x2a24340865f0512))) (q (q (w 0x17440f80851066 0xb340f88ca884ef 0xf9c224862683e3 0x1c5400f8d990306) (w 0x8452f80f10206 0x1a4402e881f03d6 0x20cc531800d08be 0x3082081ca89010a)) (q (w 0x356c0108d2d1b32 0x86c621418380ba 0x15c54a801f02be 0x356c0c182c10206) (w 0xfc41de83c103e2 0x117c438805d001a 0x31dc04288331512 0x19740108ccb0ac2))))) (q (q (q (q (w 0x2de413b865b165e 0x60e14c84408207 0x207c3368a6b0205 0x4542a241f180ba) (w 0xab406d86eb0862 0x278c1aa81f10d82 0x34b42e089ef1472 0x8469081ef10e2)) (q (w 0x1da439a87630e7a 0x40c3b0890d0bf2 0x7ac02e881f0cda 0x40e16687e281b7) (w 0x12c428e80fd0f39 0x2a24042883308be 0xb44208ca91086 0x62c2dd863b0c16))) (q (q (w 0x20cc2c4845f141a 0x36c43c8a89010a 0x80432041159136 0x27040aa85e102fe) (w 0x99c16c812f0fe2 0x15bc6a383030472 0x19ec0f58d210b76 0x332c14c87bb006a)) (q (w 0x1cd435b87630ee6 0x17408a81830ed2 0x214419845f0042 0x21e4544849f10c2) (w 0x367402c868101b6 0x36c43c80350cf6 0x4540c187630ee6 0x1a04010805d103e)))) (q (q (q (w 0x176253879d16f2 0x21d454480850f8d 0x17c42a4408580ba 0x26c43be8bd281b7) (w 0xb46888a24822b 0x2fcc0d888df19f2 0x8fc4fb8b89089e 0x68c0c541838a56)) (q (w 0x33543ba404b8096 0x7ae50787748347 0x32fa0f7c1550f6d 0x268a0f8c23f1c82) (w 0xa3c60242778086 0x25cc26e8de28533 0x1e7449d88668547 0x1bec3ab42ad92e6))) (q (q (w 0x1fc44b9879d1012 0x199416787bb1286 0x24fc40f82ad10e6 0x1cba18bc2a310ee) (w 0xde44378871010a 0xab443983170096 0xb3c3dd82a310ee 0x250c332881f0fe2)) (q (w 0x11b436942a3927e 0xde46908d630eee 0x214c33888970096 0x672156c2a3006a) (w 0xa3468283fb07ee 0x21469085e304ea 0xa2c439820910e2 0x170c364419d90de)))))) (q (q (q (q (q (w 0x22f412780b70342 0x1ddc37a899505c2 0x5640ab87110e12 0x177c39286d30d96) (w 0x22f205bc28b0412 0x1c243bb82e30d16 0xc435441578ce2 0x1bfc127824d132e)) (q (w 0x148c29281570df2 0x6742ca87bd016e 0x19c444b886f0e1a 0xa2c104803510a6) (w 0x202415187d70fe2 0x7ea018c873055a 0x355437f8581070e 0x846b185730eee))) (q (q (w 0x20242c680311936 0x214c3388d5b055a 0x207c3f8828b006a 0x8643982a30fae) (w 0xc615184dd02d5 0x2b8441984dd1c71 0xc45bf8d6110de 0x1f5c40f8809060a)) (q (w 0x1be401088770546 0x348436940b78dfe 0x225c05b804b06f2 0x202205bc7bd0546) (w 0x55e310867f06f2 0x1bd43dd832d0061 0x214c0ab86cb03de 0x1ef41458897006a)))) (q (q (q (w 0x1f5c182802110ee 0x1fc4437881f0546 0x329426e84ae8063 0x326c0108877065a) (w 0xb6c376838e8043 0x1ab436d80211aaa 0x21bc01885230a4a 0x1fc4145851b1936)) (q (w 0xc14389866510e6 0xb8c04b80950126 0x1c2415187d70b1a 0x214c40f8157016e) (w 0x38aa010c809006a 0x7f4627838115c2 0x66c27886a30d3e 0x15ac182802110e2))) (q (q (w 0x207c3eb88090b1a 0x2dc3de82a3112e 0x8601a885302ae 0x1eec1968ca51ad9) (w 0xde443788710c3e 0x214c0ab80210096 0xa8c3f88897006a 0xe3a010c7bd10e6)) (q (w 0x16fc07b81a10406 0x434486db0dde 0x24c04a80970d5a 0x60417181111192) (w 0xb9438989cb0622 0x1bfc3b986f70e0e 0x21bc3dd8d610dfa 0x1f944a2858700fa))))) (q (q (q (q (w 0x214c0ab851b0cc2 0x1fc41458897006a 0x21dc6ad87d7103e 0x202415180210b0a) (w 0x182c47940318b1a 0xc4025c1eb01e6 0x7dc0f840218042 0xb14285818b0a12)) (q (w 0xddc2fd850f0d42 0x78c26e88768063 0x55c151869103ca 0x3484018803510a6) (w 0x20cc5fe8021104a 0x68c0c5830b094a 0x2b8c3ce80210d46 0x2b8c08440318042))) (q (q (w 0xdfc0168479018e 0x1a7c010803106fa 0x84018837d0316 0x841b780b88043) (w 0x348414c879c8063 0x11e430c87bd020e 0x1fc40168c110062 0xdb41b88a090316)) (q (w 0x1f5c1a4836706de 0xd442981570546 0x1c0c4e040318042 0x21bc690806702aa) (w 0x225c3f887bb0346 0x158414482d50f3a 0x19843328add1216 0xc430b80210546)))) (q (q (q (w 0x8601886a10bc2 0x2022018c5eb138d 0x23bc47540678c2a 0x17b427d890e8127) (w 0x13dc31240958cee 0x2f41f6409789e6 0x1b341af8150816f 0x2fa43ba40f3906e)) (q (w 0x88c5c88d948213 0x41c41483a1039e 0x2452088c36d057a 0x15fc0c641518b06) (w 0x37ea0abc87310e2 0x55c41987c30042 0xa3c1158c0482af 0x256c245415988da))) (q (q (w 0x1f540ac879a82d7 0x1e6a0c0c7ef10a2 0x55c330418d894a 0x66e4e6880882af) (w 0x1820ceccf905f1 0x13e40ba41a189a6 0x78e718881e8347 0x1e243d586b915fd)) (q (w 0x78c1a689e30136 0xa24437881f0bce 0x19842bf880910e6 0x29b40ce41e39276) (w 0x16dc222840a83d7 0x23541dc41ef8b66 0x7c611c85130362 0x7aa0fdc0e70005)))))))) (q (q (q (q (q (q (w 0x113c0d881ef0bb6 0x7ae4fb823f153a 0x7f642f80630ff9 0x80e43c80610261) (w 0xc54318842b0969 0x1eec6aa841d0ace 0x2f0c286885310de 0x1dcc391875110ee)) (q (w 0x2d6c34987810f0a 0x18440f820310e6 0x24fc0fe83df10f2 0x6b46f140618a36) (w 0x7ba030cad900c2 0xa020d6c0070a66 0x2c220f7cc6f1b92 0xc1c2b7420399a2))) (q (q (w 0x7400c84ec8413 0xe9423a8cf08447 0x85e10b810716a2 0x2d9c52c8d170171) (w 0x70437180d48173 0x9d6394818a849f 0x16b2146c60f140d 0xa3e298840916c2)) (q (w 0x122a14cc52b1689 0x2ec07242a3877a 0xab611f8cce8177 0x30dc15ec13f1951) (w 0xb8e3378c36859f 0x13ba18ac009003d 0x28040758ca90432 0x341698107061a)))) (q (q (q (w 0xb423a87548433 0x17cc106821f0c16 0xc5e2c4845f141a 0x2434524899314e9) (w 0xcb63b187610ee6 0x2182109c23f0425 0x5d443b436f8042 0xa40ce854086f3)) (q (w 0xffc00f437d804e 0x6c40d580a3013a 0x311c4118262813b 0x59c67582b519ce) (w 0x140c045437f846e 0xb3407e8be5046e 0x16461582cf001a 0x104405a87428117))) (q (q (w 0x1a1c25a84b70386 0x44205ac671147a 0x23dc67141118e5a 0x28f21c0ca170387) (w 0x2c4c28e405d80ba 0xe5602787ba871f 0x2d9c1d3816f0741 0x195c02c82a282df)) (q (w 0x3bc28c42a397ca 0x85c1d0818b0732 0x9221ccc1071912 0xe9e34783a703a2) (w 0xe521f1cb670a05 0xce41d3405180a2 0x11e412b816e8673 0xb241f18a070112))))) (q (q (q (q (w 0x16820b7c10717ca 0xce213ac10704ea 0xccc02782c9020e 0xe561518d308673) (w 0x212210bc45f042d 0x126432f87b50ae2 0xf8e24c884e874f 0x12643e28bbf107d)) (q (w 0xf8e3b0890d07c6 0xfee0de839516f1 0x23440a18481151d 0x211a0a1c31d0592) (w 0x126442788451602 0x319c02781428857 0x50e1fd84db003a 0x296431a80ef0749))) (q (q (w 0x15842bd842b1756 0x109c00e885f00a2 0x41c28e84f10832 0xce41fd845b09b6) (w 0x50c164821718ce 0x154c0968d0e8857 0x6dc3d683d50a9e 0x3282096c25704be)) (q (w 0x17f41da8aaf000e 0x78428c8089025a 0x10ac31d83e908f2 0x41c211851d003a) (w 0xe6410b8419084e 0x319c1fd845b0286 0xc741f1412d8592 0x136c0968249074e)))) (q (q (q (w 0x41c028804f0592 0x4b61fd801d18ce 0x1e043b98dd110ed 0x21e424f83848287) (w 0xe544bd83030286 0xb2402c8dab0546 0x1ee198807a8287 0x4b456481431131)) (q (w 0x4b609688988287 0x4b4454832f0729 0x136c44d412d8286 0x1fb20a1c395037a) (w 0x88c12441b7863a 0x1a1c6f441e1806a 0x8f43b183030ee6 0x9d40db83a703c2))) (q (q (w 0x50c02782c9020e 0x50c32d884b006a 0x1ea028c051025a 0x50c02883330672) (w 0x146027812d006a 0x1ee2c1852b06c5 0x17fc62a84e30d49 0xa0c03b827e825b)) (q (w 0x2fcc20c81ac80ef 0x6de1a28208835b 0x207c3dd80d110ed 0x3463eb87f1112e) (w 0x2fba04bc0971039 0x103c43941e183aa 0x1e2c25287b2842f 0x8f6252878a8447)))))) (q (q (q (q (q (w 0x129459385210f41 0x8f632583cd047a 0x207c3dd829f0fad 0x161443b424990de) (w 0x1294416425790e6 0x1bfc231425f8f2e 0x11b43e9427599c2 0x6a60d4801e853f)) (q (w 0xa6c034881303cd 0x79e3268761118a 0x52208ec11d110d 0x3bc05383010256) (w 0x11dc46c80290996 0x36a454a819e8257 0x4ac0758477120e 0x132446c88a913ca))) (q (q (w 0x214341412b814e 0x22a40d585a88293 0xa6e1b280a709a2 0x21da151cccb139d) (w 0x71433543318292 0x29c45484d10b52 0x38e07181c586ca 0x38c0e280fb0149)) (q (w 0x29c1b283ef0536 0x502052c12b000e 0x75c5c140e386ea 0x14c445481ab16c2) (w 0x3ee0958d3f0812 0x327420685790ab5 0x71601a887910fa 0x25c4b482550fa9)))) (q (q (q (w 0x122c02381c508fe 0x2434042887908ee 0xd469981490ee2 0x28141db89f710ee) (w 0xa423b84c7067e 0x294264812b000e 0x25e05380fb1b5a 0x20540b885791231)) (q (w 0x34cc43e840d193a 0xcc20b8c03510f2 0x5c43c087731a66 0x3bc54681410caa) (w 0xd46d6809709e2 0x1c26480a7004e 0x134c07d80a50256 0x131c1db8658812f))) (q (q (w 0x25c11c814101de 0x29c095800701f6 0xb204bc477004e 0x472052c23f01c6) (w 0x10bc55540a782ae 0x1e04399873d0a7a 0x179c21686930f06 0x19f2071c5210cea)) (q (w 0xb8a07dc44f02c2 0xd4568411d8cae 0xb455a86a28257 0x35ec30141718102) (w 0x51c5fe8010838b 0xddc12e894c8023 0x9561668d0a828f 0x145a12ec23705b1))))) (q (q (q (q (w 0x313c3af429b803a 0x84408858502e2 0x24e049870a82e3 0xb6611c81b11035) (w 0x1e5203bc24100ed 0x21a120c4a1093a 0x20e2043c0fd18fe 0xc2c36f80ed01d2)) (q (w 0xf2400842e386ee 0x6c460f4011838e 0x60c40d85d102da 0x71e11f80cb0a56) (w 0x188442f83bb1009 0x2ec3d7430b90f2 0x2ee15f892f06c2 0xcc61e0845307e1))) (q (q (w 0x64e0c981cd0329 0x64c0af89db0421 0xcc400f8c3f077a 0x40a0cac00d0582) (w 0x15600682cd00aa 0x40e16089db0505 0x912037c2d300dd 0x287c26988db015e)) (q (w 0x137444d40af89ca 0x27c0b38cf2839b 0x15c03742118576 0x1be164818880af) (w 0x1d8417288c51171 0xdc427741898ec6 0x4ae0958d18848b 0x502198c0bf01c9)))) (q (q (q (w 0x1302199c02706f6 0x7a445a433983e6 0x9bc4de433f906e 0x158443c82db0196) (w 0x2b8433286610b16 0x24c3f8426f8042 0xa2449f886f112e 0x9bc3dd8ae10cca)) (q (w 0x213216dc6610b16 0x1efc3fa87db02aa 0x21bc0ab887905b6 0xa24137893f066a) (w 0xc2c330858b0cca 0x161457081a10042 0x55411589fe85b7 0x1f043fb87dd1336))) (w 0x158443c82db110a 0x9bc49f833510de 0x19842c586650512 0xb6e2c28ae10042)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218257487577106),(1,981874339568910491),(2,981891931754954907),(4,873801142919995547),(8,9187518980838674210968),(11,29017208394613598349262876),(16,17114800353),(17,13503521126143666995231),(18,222656339492894),(23,13020446739),(24,1765473183786131486),(26,2089179),(27,106663500800149),(28,92369178075176),(29,116011497177237),(30,77078356133926475786576055),(31,1148545463832142019),(32,1794174),(33,116011497177243),(34,1121524965176991913),(36,11363487116369768685587),(37,140203907621051),(39,905329640121639065),(40,7416460412427028340857),(41,8744797139563191902377),(42,67707705116723724418359449),(43,7859218305039585222809),(46,1711496509650837595),(47,1049465171914481850),(48,628949711471168430466410127528),(49,136903896236219),(51,9187528014426610327605),(52,13909390027611965939753),(55,7859182273494592553113),(56,596756921559801500884354351273),(58,873798943896756375),(59,828762947891519640),(61,1058472919515340958),(63,596757225156414555084433989785),(64,123160269275294),(65,13422764117),(66,15704498285),(67,68009235419694051460546696),(69,8301994210402994823321),(73,279806791444479166608707043369),(74,38387859393794252613476408),(75,120410818961567),(77,1080956278068961333),(78,8670884048183659585691),(79,1040442027123564713),(80,1121499123834806441),(81,873801142920011931),(82,70729761348287922366070938),(83,1080992561953177711),(84,136352864542825),(85,8523418196279563821224),(86,1148547663124029642),(87,9335011870833946943644),(90,940939006552476154213025144914),(91,623979815249778180857485525141),(92,1148550411903049921),(93,9187460439541613551799),(94,98966449619093),(97,38388006751550968015790118),(98,7859231815839272812713),(100,13355938164705535279146),(101,139104932552885),(104,9298023804345708249215),(106,1315105519970877477),(107,15385066499264851099698),(108,945879886451073128450752921631),(109,314474552858421209752603992137),(111,631422266081186361973753061528),(112,8523323609692205654185),(113,38387564223372725263851599),(114,119857237680279),(121,963232807665821543664447922222),(122,72846488535426225875116201),(125,8560329698827304501417),(128,4706088541220902511881684694409369),(129,58639654561374146215035033),(130,72846082585455016682127541),(132,1148544913673560254),(133,9408924968810616053929),(135,459390804176461861),(136,9408852893623184064665),(137,72846562344933714936070337),(138,314470926191660845255132454953),(139,435612607472192712366031549903601534386215),(141,8892402629447102455981),(142,959382731254735001),(143,1697989016618508348),(144,1148541612991111345),(146,886435798775182818832452173879),(148,8080547705979137286298),(149,1835103),(150,1148550411903049911),(152,14630772831),(154,1148548761762881719),(160,70729171052474814881349786),(161,7859218305040390496377),(163,77075957818478072257888408),(164,208922913775738),(166,207270828261501),(167,59485528934917309963792723343302795294),(168,69822882502625414641688712),(169,139104932815035),(171,136905305702511),(172,36875853469946291543253017),(173,23576045938032805247467550),(177,9408708772937214582953),(180,1044962122311262411),(181,959382182774194324),(183,77077322904560574974550169),(184,9408979025202499076302),(186,572025879535534140),(187,909835989534924979),(189,959367338091905177),(192,4543799548087868905710423341006910),(193,8707921675711229157559),(194,8781690634857772032165),(195,792339659780599829398416752696),(196,7646770509079462896428165062123570),(197,140202833862830),(198,123155503644745),(199,8744716063773977624745),(201,8560118007651766681736),(202,574468561166168297214259200153),(203,7121289991998116544671),(204,8781505959233354866731),(205,1144046259231064117),(206,7600905337914900496554),(207,1835160),(208,139104932905179),(209,572025879535509564),(210,1085496716369977517),(211,93701122785877303921459262),(212,1058458074095050908),(214,8707921668562658607267),(219,450660953796537758597979316283),(221,109959283810407),(222,112163139592373),(223,7084387462562756493368),(225,72846340961487381234901150),(226,71333560175305834697695396),(227,626472924181683593033033375912),(228,1148557009375551713),(230,16980287609),(237,16712081577),(238,8523224525002509721750),(239,623994324130717185556929380549),(240,8744675526429528965293),(241,616554895170942507567858122879),(242,72544183289037726044979325),(243,933443363427695248238396645406),(244,1720444884831944751),(245,41875469097791442607366718124755181748),(246,631417429234196260638070030513),(247,69823066997088299727077529),(248,589330491430631061169829544090),(252,9408920470160737034395),(253,981889733067243675),(254,1144052860529049723),(255,126457260343401),(257,139103993241787),(258,111225861386504544165683241),(260,37783433413503880719196216),(262,8892393616748611903657),(263,855784546662342809),(264,70126220951334575603638441),(265,9187537021625932636329),(267,1720507007574532187),(268,68009936571627931534958745),(273,109962438311976),(274,1080969476504428716),(285,69823804812800355059663011),(286,2609500284231169988666708005914156046460837938),(288,13423018081),(289,37783433377453643022114857),(290,9408708769088319774873),(291,56221729135171342276321428),(292,69520318988305782440599607),(295,4021836106215918444572),(296,8671010170415783207082),(298,6936791018366443921556),(299,16711123056),(300,9371999915327724838936),(301,4612235493319746428948),(302,959370087005331609),(303,116561655562324),(304,16711688361),(306,828762948898160788),(308,8560329698827103183043),(311,76473745582594432620216472),(313,14094177263506634522715),(314,38388006922698749643251765),(315,8634112161074939969691),(322,869295345141883030),(326,1148547113099731137),(327,8707921672413096992955),(328,945879886451073164184880848927),(330,9150269673678358126647),(332,1058472919313989790),(333,138553499271341),(334,337599988720112856326614842418943753019496),(335,119858847703092),(336,38388006841624610099077145),(337,69519433296866975706611768),(338,1085496718316200105),(342,869297544769233062),(350,1013427026294808741),(359,8301994199407677218969),(364,8670987645269814190251),(365,76473745582594431948881982),(367,1144019870952112191),(369,77078208564475286244516023),(370,15385134053259261534258),(371,9408686257138100986029),(388,1720444883556851791),(389,139653078007931),(390,8301940162808614428822),(391,1747605571018563643),(392,11363487112521276825641),(394,7527145383217088184475),(395,9408924968810616201385),(396,14020088513050473570349),(397,1711436586065240093),(400,112163139592379),(404,124830446294255573524078686),(406,933465126785947692845138559084),(408,119859452272791),(409,77077654918930103683768474),(411,139103993241793),(412,100067035119783),(414,626468994766882928522029383860),(415,970660447901533818167017193537),(416,139104060448955),(417,1135019818925662394),(423,75264155626139508274430105),(428,1720444883556589615),(430,945879886451073128450752921647),(431,1751970081485447198),(439,17114800224),(444,1134976932468473916),(446,76773873942032803291283615),(447,8560329685081529950377),(448,4888635188482085905014632566112409),(449,1067452629435916436),(451,136904768299161),(453,824258248953856148),(455,68009752068155648238682271),(458,7859218305040860487833),(461,9187491980683265974463),(462,70126220802706440843501704),(467,13873032523899659558968),(476,1058449279075770522),(477,139103993340091),(481,115461714013202804663902302),(482,4686036005156035502171),(483,96722921015237595484061756),(487,1612349146718330947),(489,1148557009912078523),(492,31133455745708161044389913),(494,5152207466035754578351618797060250),(496,1144028117692047542),(498,70126183976784384207691929),(499,72846340826355751168843929),(501,7527113854721228750996),(502,623979815249778180857485541525),(506,16711360576),(512,15101239386),(513,932350688801276086),(518,16711999657),(519,1720444884228038747),(522,574474001110883039772300050585),(523,113262651236535),(525,71939757254718455763452074),(526,14631469139),(527,1040456322788008085),(528,631420149132809441467375648930),(530,136904701190297),(538,7416352313939464470676),(540,1711436585125814331),(541,8043645207329901371455),(542,1085497267535339696),(544,1693479915003781176),(545,9408897950510782791848),(551,14295916706),(554,126457259958377),(560,9187518984687434784937),(562,105565331071033),(563,4868367632043137927903439725592774),(564,9298023806544864845878),(568,136355549610089),(569,218259165700130),(570,1941693),(572,131406740709536),(573,1711498159052529724),(574,136350717059177),(584,7600927854263769931926),(586,15034122392),(587,136355549347945),(589,1245269),(597,10201342037),(604,8080633275471568978074),(605,69823841733316148160954516),(606,105564391546937),(607,1148541612991111342),(609,70124376051729629281812633),(610,9408924972110828609699),(614,2072795),(615,309521884272700330879674949652),(619,15503982804),(620,136902688121001),(624,328071751031889846316291411182289874665628),(628,9187519003380810162329),(643,8892371085554523357342),(647,140202632241335),(648,139653010940122),(649,8670987645269411512482),(650,139654083764327),(659,14056968475004371615818),(668,824257148703932567),(669,140203236532417),(672,628931575333132726761755623594),(675,2089050),(678,117112082899092),(684,8892389116447317893286),(690,34156213174254881469112393),(692,9371810779533182165044),(693,1148531717319377078),(695,4612235524109360398392),(697,37782916652443498103365680),(698,109962438058089),(706,16980582641),(710,105565600006207),(711,8855504637150166204628),(715,113945944462624711506616402),(718,1032561983153073371042615279634),(719,8301994212603360493704),(720,8892344075503443386521),(734,111225344864161881983033385),(741,132507057873052),(742,8301994186211859808392),(743,139104127639708),(747,138554573168874),(748,1071985916682657955),(759,1720444884227678255),(761,8892402623947866644649),(768,8892402629444485013660),(772,8892344063958369771673),(777,15533194443543337681064),(782,14056968475004371615770),(784,1917051),(785,846779546430947482),(790,8523265061247782371497),(793,136904701305001),(803,16711606441),(804,93700237387201062685048934),(808,37783433354951589750259786),(817,72846488539946319787458718),(820,38388006900180751506399285),(838,9335174003719872667816),(844,131406673731742),(850,1148548761964232878),(853,9408920470160737566910),(855,216059135492124),(856,220457182003228),(858,3449209),(859,3481897),(860,3547457),(861,1391682112034029662),(862,864791195288797241),(864,213310356422684),(865,2878034374362090684444),(866,217708402933788),(867,1909593318791725106),(870,213860246470686),(871,14130755451299209822282),(872,217708537167902),(873,1896082519909613618),(874,2367765),(876,3219739),(880,3219749),(884,208915598417979),(888,16711614569),(891,3416373),(892,3449141),(895,3449143),(899,3416379),(901,13208377722364716572713),(907,3383643),(908,14315105791298295660616),(910,1720444882751332411),(912,3449175),(913,3416411),(914,1878068121400131634),(915,8892375605648435757214),(917,13020618931),(918,1148550411231699127),(921,3449191),(922,3481959),(925,140203706278047),(926,3416427),(927,3481963),(929,4132561623149539852316),(930,3187055),(931,8781708649257691111597),(932,7748194942241286634894014892326942),(933,855786745685713044),(936,3481969),(937,1396149973036736537),(940,8892344059559786389657),(941,6789217068525479542932),(942,1148550411164696734),(946,207266331443308),(947,136901613240344),(950,11437233557518980341782),(951,76171182144862937689981130),(953,3416445),(959,140203907621047),(963,886435797668234036681680674856),(967,864791194214801465),(972,17046429787),(975,38884584246911426049181498482432032792),(978,1720498211481665598),(984,7859033637662579933320),(997,1661895339286347826),(998,58035080741394615225794615),(1004,39881586526911228533079431908589977650),(1007,4868347812307238553694265598763058),(1010,9187564021782884548760),(1012,38388006751547669346664484),(1013,37783433138757914365149220),(1023,945858734049574475071367364702),(1024,1148547112696815799),(1027,7158165462447820128407),(1030,945858734049574472872344109150),(1032,77078356174458872433213630),(1033,119997325042002836714872873),(1035,594280739175979822393152225340),(1037,124259109585058),(1041,127008827957397),(1042,140203504967863),(1044,8301904132363267735705),(1047,139103993241781),(1050,1720444884832100431),(1051,14093884496543090221087),(1053,8892402629997193863337),(1054,70126220951325229083672742),(1066,77077913394049358969184409),(1068,1085491219550183601),(1069,72846488539943021588381889),(1071,139654889947259),(1076,1835033),(1089,8781708649257691013290),(1099,12215287859),(1101,1835129),(1102,136355549855849),(1103,109963377582134),(1104,15034024057),(1106,864791195288543289),(1107,959382182505652377),(1108,14698586284),(1110,1693419987928932408),(1111,1071986469458452675),(1112,3121461),(1113,8781690634857973596329),(1118,14020088513050138124341),(1119,815249400968618132),(1122,3383607),(1126,1062978719374139562),(1127,1638521),(1129,140203773485214),(1130,8781708649255677542556),(1132,13020651699),(1133,139101912670395),(1136,14698569890),(1137,129208120131762),(1141,93695551328666912121307177),(1142,11437260579666835947545),(1145,140201558532283),(1147,132507192058014),(1149,1071985917487964323),(1150,115757045584086491657052185),(1151,869297544701878422),(1152,76170997623372957215072426),(1153,918840439406518426),(1154,562982392772861988),(1155,129206710657187),(1157,16711688375),(1158,3383679),(1159,38387896323314496458965048),(1160,38387896323316145659035704),(1161,136904701288617),(1165,8892199941622327484576),(1168,140203907670206),(1173,1121500773102297238),(1175,869297544769233046),(1179,136902688022697),(1180,2031816),(1181,16712081609),(1183,16711688373),(1184,160950945671164982053787009060),(1185,16711606453),(1186,16712081639),(1187,113262516822174),(1190,1148521271623344282),(1194,1638485),(1198,71939794188723605458084010),(1199,1085496718383702214),(1203,14093884496543291547703),(1205,140203907703006),(1206,4686036004055584063548),(1208,1071984267951423590),(1209,16711590041),(1215,140202632290487),(1220,130307833209004),(1222,7121298996998348071081),(1223,1148521271623344298),(1224,1711436586065338421),(1228,93698466445658612862214182),(1229,108203546810446375008264233),(1230,11437274092115052650518),(1232,131955623403632),(1236,1071983718196240547),(1237,9187302805307043135638),(1239,8892393620597372223599),(1240,111225344864161882050142249),(1241,68312352435422232300568732),(1242,6003873048565644573454822088712200),(1245,70730646814520908402647144),(1247,98966247841844),(1248,108202919607636519910039593),(1249,72241988714110318246510746),(1250,918837140468826260),(1255,4612235524109629194296),(1256,1715941285204705374),(1257,572025879535648862),(1259,7859141737248246145160),(1261,873798943896707223),(1266,855786745484386458),(1267,8781695141208057520291),(1269,124258908389563),(1272,37783433161279211171127318),(1275,124258908332215),(1276,140203505017054),(1277,208915733127276),(1278,11476992165),(1284,102266796671027),(1286,9408924972659376513193),(1289,11437274092115052650534),(1290,11437445232199628939305),(1291,869295345343127705),(1292,932356736383549611),(1295,16980287660),(1297,1720444884831625247),(1298,1040435979809480854),(1300,8523251547150365376681),(1302,8892402627797768020144),(1305,71637414930178279128506504),(1307,1058450378654703779),(1310,208915598770267),(1312,38387564223372725263777840),(1313,855787295844130979),(1321,113263322398919),(1323,9335110951675620638893),(1324,132507192090782),(1330,126457259958374),(1335,314473645794945954378525614105),(1338,1720444885033402430),(1339,14020097521898660306997),(1341,136902687924377),(1342,76171182144862936817508547),(1345,117112082825373),(1346,76170591758968490735272132),(1347,15033630841),(1353,1071984270166769859),(1354,959373384130699413),(1358,129206912049330),(1366,113262651236539),(1377,7859182271295569412253),(1378,96718677547955176495046704),(1380,139653010899039),(1381,14094177263506634293307),(1382,105565599555647),(1383,13872816333525359730792),(1385,572011034853228594),(1387,1835093),(1388,1835220),(1389,1144037462735388731),(1390,16711688345),(1392,16711999689),(1393,16711606425),(1394,1715941285204574270),(1397,1245281),(1398,16711942337),(1399,16710549528),(1400,13208891165708055806055),(1401,11437553315291949621270),(1402,8892375602350102462600),(1412,139103993241788),(1418,756688303973269527),(1424,102266125508775),(1428,229256563482677),(1429,210564865810485),(1434,1071985918628880557),(1436,9187347846801680384148),(1441,131407411994782),(1444,129206710624419),(1447,92367097372725),(1450,72544109475046431921832072),(1451,1720444882952659003),(1454,1638497),(1456,8707921672961711890605),(1458,17046675579),(1459,140202833617055),(1461,309521886043610281603397730324),(1462,13624737991),(1465,116561118437440),(1467,109964048670784),(1468,1736825),(1470,732891939128536614101915607076),(1471,16711491737),(1474,1711437685778292789),(1476,1062978720179380399),(1478,103915862737067),(1479,1720506457818644542),(1481,36876702078740270359707698),(1483,136904701313193),(1484,102266796236863),(1485,1396151622304178207),(1490,9408681751889541669027),(1491,9372022455321329320094),(1492,71335294362929935181734050),(1496,68009198652322638539915417),(1499,8301904131263286288537),(1503,210015244476478),(1504,140203705983159),(1506,10403119255),(1507,140203505017022),(1508,1040437629345521833),(1509,1071985919434211494),(1510,75262569062031781549850772),(1512,102266259726501),(1513,210015244632155),(1515,104466155389085),(1517,767592343199653063989620260905),(1522,13020602547),(1528,112162871140533),(1530,954870333856481429),(1533,8670956115125022974135),(1534,136902688039081),(1537,15347970323293260890137),(1540,124808261599429),(1545,1148520721666203814),(1546,37783433138757914365149204),(1548,93091900089109639636361236),(1549,94569275646117),(1550,1121500773102297254),(1553,878300893853974677),(1556,140203706032315),(1559,7859159751647963676825),(1560,8781713157805590405283),(1568,1148547113099509926),(1571,574474002033287802400930152614),(1572,8855509136350269907053),(1579,1076482920313839767),(1590,72846340749794557503545480),(1591,8523251547150365376687),(1592,8376949636931952490052127621267486),(1593,9298226471827102138524),(1594,4686036004055584088123),(1595,1245305),(1598,4686036004055584088119),(1601,140201558548671),(1603,4612231011161266937912),(1606,16040845503),(1612,115461271246303534890565694),(1615,100065759666233),(1620,15101239468),(1624,9335124487216131555484),(1627,1067454278904684692),(1628,1135012671898730661),(1629,7084387493899106459752),(1631,77076621914775524683792534),(1635,1085494517682479270),(1637,126455112474729),(1638,50779053851881583470403639),(1640,139102516650171),(1644,50779053851881583403262005),(1645,13909417057456738754619),(1646,1085497818096607445),(1648,1891581670873112629),(1650,229256563884123),(1658,14228070425),(1662,140203706294479),(1668,96718530190178667869995049),(1671,873797844385079445),(1679,16711606324),(1680,15705358435),(1681,138554573168797),(1686,128658296529007),(1692,13208922725546103660648),(1693,8892199942722308923552),(1697,1144037463138140328),(1699,208920095703165),(1705,138554573144173),(1706,105564391481393),(1709,105565196886077),(1714,1144046259231162536),(1715,7121267470700773654676),(1716,986394983572717723),(1717,1245257),(1718,1638552),(1719,113263121064133),(1720,959373385405841557),(1721,100067638714425),(1722,106663500767381),(1726,102264782921786),(1728,7527140876319328600212),(1730,14228717689),(1731,1711473424000327788),(1732,864793395117137981),(1734,1693419987324641335),(1736,9408879933363896836265),(1737,1711498163415105661),(1739,230910328258685),(1741,1720514708115996782),(1748,63475763668198435427893396),(1749,959372836052836505),(1751,572025879535648830),(1756,1143983032211701822),(1758,1144045705381118014),(1762,106663500800151),(1763,1711473423597674618),(1766,116560715784250),(1771,124258908332213),(1773,8670929096825860694165),(1774,98966247645236),(1777,1736856),(1784,115461271264321231934931038),(1788,126457259802721),(1790,1835208),(1795,14094177263506634522718),(1796,1121528264047263897),(1812,116560447348790),(1814,109963646017594),(1817,105565196853305),(1819,139653682085999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6c1a4868d1731 0x162c010887904de 0x1f2c4d8426f8cc2 0xd0426e85bb083a) (w 0x17942b081a10616 0x198457085951a42 0x202216dc02110f2 0x161440f82db0136)) (q (w 0x21e448586610b16 0xea42cd42db8042 0x1ccc39e814f0a7a 0x29043a7874d09fa) (w 0x3554437862f01c6 0x8b440483410b76 0x179469087d705b6 0xc2c42988790b2a))) (q (q (w 0x15840108ae10342 0x242c4a186610b16 0x21e41dd81e281c7 0x19842c586650042) (w 0x53e137890b1286 0x53c13780e310e1 0x1eec43b858510e6 0x1d9a071c6610b16)) (q (w 0x25cc16b88730492 0x19942c580e300fa 0x21dc2c28ae10cc2 0x2902071c02110f2) (w 0x54c43885bb0262 0x8443c83bb0682 0x38246aa87d700ce 0x2dfc439897310f2)))) (q (q (q (w 0x842c286610ac2 0x38c6b6866505ae 0xc8c05d406790ee 0x112c62b40bb82a6) (w 0xafc28782ad125e 0x29ec24d40e39852 0x55c4e88148829f 0xcc059809882a7)) (q (w 0x686171850e8067 0x1d720f1c991103d 0x25ac2ff856b0e76 0x9be0fd82fe8493) (w 0x1c62156ca370362 0xc2436686310b86 0xd541a985670b7a 0x82c121886f0a2a))) (q (q (w 0x24343bc87510f76 0x207c4398b850ee2 0x18649b806085b7 0x31ca068c68101a1) (w 0x2442d882fb1a46 0xd242f0852b07e6 0x2f4c0a984b5096e 0x243438b84f9177e)) (q (w 0x1a040fe8dc70ee2 0x120c031885308d6 0x8fc56b802110f2 0x120c49d806101a2) (w 0x2b5c01088790d02 0xb8c16d87d685c7 0x214c1ef81fd0a36 0x120c49d806100c6))))) (q (q (q (q (w 0x2b5c01088790d02 0x53e24d8add029e 0x1840a784d91ac9 0x1a042418ad70042) (w 0x21e4150881e83fb 0x29ec3ce8ad70042 0x53c0fe88090336 0x1843eb8ad70042)) (q (w 0x1a042418ad70042 0x232030c9551276 0x12ea046c0fd00e6 0x53e297852d1a1e) (w 0x210a0b4c16914a5 0x7fc69c41fd80c2 0x7fc49d81e483ff 0x29dc3bb87330496))) (q (q (w 0x7960108879010a 0x8443c81310785 0x24340f281db008a 0x1a040428a770ee2) (w 0x9d2022c02110f2 0x132443c885308da 0x1ffa0ffc02103cb 0x9d633688091656)) (q (w 0x26ac0f585e715e1 0x1a1403285bb10e6 0x1c8439987730926 0x92c34087830f02) (w 0x214c23683cd0cda 0x4c413a8217047e 0x199c2b084c910a6 0x20cc0ff87f10586)))) (q (q (q (w 0x8443c80450626 0x1a520ffc1fd03b6 0x1e741a888fd0a2a 0x7fc5fe8a7b0fe2) (w 0x21e4189866d03b6 0x18745c241ff8042 0x2446b4885308da 0xca43b842178cda)) (q (w 0x32a42648b8513ca 0x9d611f84c90262 0x21e46b48131042d 0x8fc54e890704ea) (w 0x7fc04d8809008a 0x85e01081fd10f2 0x6c46918c731365 0x194c23b844f03d6))) (q (q (w 0x7f41258681042e 0x21e40ff809b1012 0x1fc210bc0450042 0x840fe821703ca) (w 0x84068887883cb 0x2d5a068c24b03fe 0x7fe59487810262 0xdd40e78a5909c1)) (q (w 0x122c05e830105fe 0x32a460485cb0356 0x2b8c4fb84db09be 0x7aa0e7c23f0992) (w 0x20240e7865319ba 0x24ec06884c903fe 0x21e4125868103ca 0x21bc02281fd0042)))))) (q (q (q (q (q (w 0x8c404c4045903e 0x11cc25b8033182a 0xc4c19f86d10db2 0x19b434b835503d2) (w 0xce5c287710e2e 0x41204cc21f176d 0xacc22e8459082e 0x6541f3802c81a3)) (q (w 0xc741b083a0820b 0xe5a0e7c107056e 0x34c1cb41e581ee 0x18ac01880d38722) (w 0x7ae2c383868063 0x5d405984330065 0x193c11784b7096a 0xc4c3f5890504a6))) (q (q (w 0xce33b89911162 0x21a059c56b02e1 0x5840168171952a 0x5d60068191082a) (w 0x311a0c8c5fd0c7d 0x1a5c0d341ff84fa 0x1ddc3b886ff121a 0x85e04288bc834f)) (q (w 0x152082c5890209 0x1b341874275809e 0xe54009427d8bde 0x136c4eb81bd1236) (w 0x136c06241bd820e 0xcbc12a42a1846e 0xc5212ac0591952 0x27401683fd1432)))) (q (q (q (w 0x45a04ec1af0356 0x30e18980c30456 0x67408bc3310601 0x52c0cc419d847e) (w 0xc1c5098ac505c2 0x1d8c383834b0466 0x1dac35c8761118a 0xb6e07483328333)) (q (w 0x2ba170c0bf0005 0x8dc13f40af89ce 0x3741d142e38566 0x6118800081bb) (w 0x30c2184c52f0989 0x8ac569430b8a66 0x1982187c8790fae 0x84c0e343138ac2))) (q (q (w 0xf62c2803c838f 0x72c17f837d0009 0xcac40d868f0a6a 0x2ec50f84e7015e) (w 0x84e01e84cd047e 0x21da137c26f05f1 0x9c052431583fa 0x19c56c40a58052)) (q (w 0x68218ac3150d02 0x1f5a0d0c3771242 0x2f4c3c0877314ee 0x113c63982ac8647) (w 0x29c0c188e31a46 0xc5411f865b0646 0xab6314868110a6 0xc542dd81830109))))) (q (q (q (q (w 0x242c0228d1e8653 0x207c19482ac8663 0x235413742ad90e6 0x60c16c881b1a46) (w 0x1bc408a85e1014e 0x21cc15682b90156 0x251440f83290f76 0x196c48583310c66)) (q (w 0x21e44298315047e 0x2b8c57540a78d02 0x1eea053c0a710c2 0x45612b886f0ace) (w 0x21dc18a823f015d 0x7141134183814e 0xcac2e881ab03b2 0x8fc0a28a1f0426))) (q (q (w 0xc5405d80cb0b0a 0x191c05388770306 0x1e740338868828b 0x2a5404441c5814e) (w 0x4340e282c513b6 0x1c8c25b8091014a 0x19dc2368bd30f02 0x14b405d885310f2)) (q (w 0x55c11f81831036 0x2b242c28145038e 0x21dc18a84e700ce 0x10940084091814e) (w 0x339438883c68023 0xb140a38303010a 0x38c11f816d1826 0x684010885310ee)))) (q (q (q (w 0x45c52140a58122 0x6c448040a78246 0x24aa05dca370a66 0xddc11f8c1d014e) (w 0x3341a340a78122 0x7e40608002821b 0x294053810d129a 0x8fc057829b0176)) (q (w 0xddc0718021062a 0x6d2001c0910342 0xa1c0f9817311c6 0x263c4a680c101ca) (w 0x502052c377047e 0xc040f9817311c6 0x43460e892b01ca 0x8fc14d80a5019a))) (q (q (w 0x2441bb80e30042 0x29618a8003089e 0xb6c19582e70059 0x143c50f82030896) (w 0x8fc00180a50d42 0xe0488377062a 0x118418a82030079 0xf604883770006)) (q (w 0x2534066854d09d5 0x8454e8dc51aea 0xa0418a8ba5089e 0xddc11f80030586) (w 0x108201ec03d0122 0x394052c019017e 0x2e94140803d0282 0xddc00182c30142))))))) (q (q (q (q (q (q (w 0x522001c23f0122 0x21e4264812b15ca 0x133443b8621006a 0xf600183150692) (w 0x49c6b483b10915 0xf405b8bc5050e 0x199415f82c50572 0x8fc18a84770cb2)) (q (w 0xf425c8003099a 0xf60018315047e 0x2fc43ce8a6f0fad 0xbfc57183490606) (w 0x207c43089e50cda 0x35a443b8bfb0356 0x134c26484d11152 0x21e401e8a9d1692))) (q (q (w 0xc54001803508ee 0x24343d24003847e 0x4a418186870ee2 0x19b426488a9166a) (w 0xd443c820310ee 0x24602287d6807b 0xc1c48ba70079 0xf604b80350692)) (q (w 0x323417f86550e8d 0x22a426383210356 0x11dc556840709a2 0x10645f8403d807a) (w 0x2e9a04bc5af0c46 0x109c5f840a191a6 0x2f32053c6230b6a 0x28405381ab05d2)))) (q (q (q (w 0x376c6d480eb012e 0x2a7400189071bae 0x11ec43b40978472 0x1a543c08773035a) (w 0x1784050837b10f2 0xee4181832703e2 0x25c329844f05b2 0x21dc33883490006)) (q (w 0x25e01e88530196 0x2ce41dc803b1bb5 0x8e454e8097063a 0x1f5c0ac879c8077) (w 0x217c4298349152a 0x36a456e8078812f 0x23644f5851f012e 0xcdc1b2844f0076))) (q (q (w 0xc3f88367007a 0xf141cd886080f3 0x1784646843f0b76 0x101417885b90b6e) (w 0xf44298a9d0a62 0x21e419b8877155a 0x21da03cc07906ce 0x4341ee40978122)) (q (w 0x2a546d4829b01d6 0x29e46c844f0006 0x6040d381e3137d 0x214c43c86770256) (w 0xd2443b8097014e 0x14ac28f803b007a 0x1e4001844f13d6 0x2be12d881e814f))))) (q (q (q (q (w 0x19440f89f10fad 0x19c422787f11b52 0x60205bc85310ee 0x11c54a80af137e) (w 0x8428f87f1016e 0x29c42988770ce2 0xc46c89eb0406 0x113c01d803d0692)) (q (w 0x19c405740a780f2 0x13e43678bbe816f 0x214c33880b7053e 0x122c02380bb87e6) (w 0xeb420288f310f2 0xf41a480030fe2 0x29c03c844f0076 0xdec6dc403b90ee))) (q (q (w 0x16dc2f080a10b76 0xc43b803b0b72 0xbc429880790692 0xee10180a7153a) (w 0x1e60d884750359 0xee01e803b0772 0x11dc01d80c103f5 0x2ce4187403d920e)) (q (w 0xd2400187f106ce 0x35a4429803705d6 0xf440d851f153a 0x102a053c03b05e6) (w 0x2b243e640c18832 0x7c0ea8267012e 0x3042da85bb084e 0xbac3f888f310f2)))) (q (q (q (w 0x28443b881b0a56 0x35a401b800901ce 0xbd41798a9d007a 0x30605380030076) (w 0x13ac1fe84270b69 0x35a406083e10042 0x39c05380a10012 0xf41798a9d0006)) (q (w 0xee101803b05ea 0x14ac52b809709d5 0xec00f874b0caa 0x28653e848a807b) (w 0xf44f58cb10236 0xec2ec844f003e 0x23642e580a0807b 0xcdc19082f912ba))) (q (q (w 0x2f5c2ec844f007a 0x10642da403d8076 0xf601e80a1884e 0x1954298803707d9) (w 0x16cc5f888db0642 0x2ea053c5d912ba 0x2b7443c80b70ad2 0x8e405e80210b72)) (q (w 0xbf443b84eb0caa 0x29c0eb85cf05f2 0x1fc45eb80a1003e 0x11c429803b0006) (w 0x35a4180403d807a 0x220c46c40a1953a 0x176401e80a10caa 0x6ac454403d8076)))))) (q (q (q (q (q (w 0xdc2a6801e8143 0x113c54e81ab0012 0x29e01e803b0bb2 0x1f5c3ce822b099d) (w 0x1fc40238ddb152a 0xc0c2278a9d0006 0x21dc33880a705f6 0x28442981ab143e)) (q (w 0x122c01e803b0bb2 0x6ac066801f0846 0xbec2ec844f007a 0x16c2053c03b014e) (w 0x2de54284270832 0x31c33086390745 0xefc53e88af003e 0x113c6548337016e))) (q (q (w 0xec2ec80a10356 0x29c17688d90caa 0x144423340bb807a 0x21dc03385850d42) (w 0x113431b8660817b 0x77c65486a10a22 0xef41df80bd0d02 0xec05081ab02ee)) (q (w 0x169c05388d90caa 0x31f440f40bd807a 0x21e443b812b0183 0x111c3538a1f1952) (w 0xec00187f1017a 0x16ec05d803d0356 0x1a9c0608878817b 0x7ac00987b101da)))) (q (q (q (w 0x31c09587e50fe2 0x80c43b81df1952 0x5dc1de83bf003e 0x195401d81ab0006) (w 0x2ec05388d90472 0x2f401685a70b76 0x2da05dc03d035e 0x2840d5844f1952)) (q (w 0xf432a803b0bb2 0x29c46c80bb0756 0x2a0c00f40b78406 0x2dc2d888af07fe) (w 0xec2ec81ab089e 0xf405388d90caa 0x23641d68b60807b 0x270c4f540a78caa))) (q (q (w 0x32a46fe40b791b2 0x2dc00c8a83077a 0x1f5a05dc03b007a 0x8e400187f11832) (w 0x1f5a05ec3f500ce 0x1fc41fa80bd0516 0x13e435d82390006 0x1374010885f10f2)) (q (w 0xf42f0828f10a6 0x28446640bd953a 0x2b7405787d68143 0x308c10188770ce2) (w 0x8e400187f1008e 0x28442980bb153a 0x2be01d803d016e 0x122c1df80a7003d))))) (q (q (q (q (w 0x2dc54e80bb015e 0xbf2053c03b007a 0xec05385a508ea 0x274c02040a7807a) (w 0x10643b812b09d6 0x21e44e9843b1b5d 0x21dc02080210992 0x132406e8004815f)) (q (w 0x7c0e880af0082 0x16ec5eb84270b9e 0xf42f0803b0006 0x29c54e82ef05ee) (w 0x11c05e8c228083 0x16dc1d682390916 0x2a7417b85310082 0x80c27540af814e))) (q (q (w 0x16dc1ff80a1015e 0x2a7417b85310082 0x2a7417b8bd7014e 0x13aa020c0a70076) (w 0x13941bc40a191b6 0xc0c43c8ac90142 0xc7c3a580968143 0xbe405084dd1952)) (q (w 0x28c29585ab11a6 0x27ac00480371ad2 0x241c053804111b2 0x2601e85e10076) (w 0x113c23b8079146d 0x2b64004c03b0012 0xee06587d6806f 0x19c03080091085)))) (q (q (q (w 0x19c26b4009806e 0x2baa01bc84300c2 0xc2068037069e 0x843cc403d90c2) (w 0x25140ab89d3007a 0x21e400480cb10ee 0x214200803d0042 0x240658877007a)) (q (w 0x132401b403d806e 0x2b74191881e8083 0x21e4020885302ae 0xf40108067128a) (w 0x15fc4198d6b0012 0x2b846fe403d8cc2 0x334401b403d807a 0x2401e808510ee))) (q (q (w 0x2143478876806f 0xdc01e85bb0012 0x188471b8694806f 0xf634880370012) (w 0x26ec3eb89371a71 0xc4c3c18733006e 0xf43c08773117a 0xe3400187f106a2)) (q (w 0x21201ec0090c42 0x21c201ec03d0012 0x11b401d822b01ae 0xd442c28c990f02) (w 0x1334429803700ce 0x24310803d10ee 0x21ba01dc0030fe2 0x67a01dc03b006e)))))))) (q (q (q (q (q (q (q (w 0xa2c04987bb16fe 0x21cc43887d7112e 0x1fc406588110692 0x8401b80090006) (w 0x1c2c53d87ba807b 0x21a439888330f3a 0x21844398ce50aca 0x1fc46908871010a)) (q (w 0x240ab80370006 0xd4429803d10ee 0xf601d88790042 0x8401e893b1bf9) (w 0xdc437803b10f2 0x241b386aa8077 0xec40f403d806e 0x207c49f87d68083))) (q (q (w 0x2b7402240798076 0x24e03c8067006e 0x107412f893b0fb1 0x8ac004862100c6) (w 0xdc03c80030fe2 0x18e049806700c2 0x1e1a049c1311be1 0x24c49d81251336)) (q (w 0x1b4c36387830e6a 0x8ac00486211a42 0x8443c80030fe2 0xdc03c86610ac2) (w 0xdc437885308da 0x11413080630992 0x11603c803700ce 0xee01d8261103d)))) (q (q (q (w 0x11b43a98add0f3d 0x21cc34d87830dfe 0x214c43c8ac90692 0x13341e9868d02ae) (w 0xdc00486210b0a 0xc3f880790456 0x18e020803b008a 0xf443c812b02a5)) (q (w 0x21dc00486210082 0x1e6a01ec04500c6 0x24ec56e883107b2 0x218c43287b90a42) (w 0x1e411580370012 0xec02280030fe2 0x1284022c041007a 0xd406d88788127))) (q (q (w 0x1e54290856d047a 0x24ec56e80930f42 0x8ac01b80090c42 0x21dc01d80030fe2) (w 0x10401e807900c6 0x24ec6fc4003808a 0x11401e80370006 0x24ec56e82228007)) (q (w 0x10401e803b0006 0x2601082490007 0x19a01bc0030165 0xaac577403b8122) (w 0xf640f87bb0526 0x2efc3c486b9030d 0x13244298307069a 0x2024033802110f2))))) (q (q (q (q (w 0x207c439803d0006 0x2ca4476878c807b 0x2efc3c187810dfe 0x282414484c910a6) (w 0x2e5c21287f105be 0xc404803b0022 0xf4010887900ce 0xb3c11b88168023)) (q (w 0x20cc09884a50f3a 0x244c40f8307126e 0x8443c803d0022 0x1324001880900ce) (w 0x444a280908023 0x2c54579403b80ce 0x20243f8823317b6 0x17c098403d8006))) (q (q (w 0x1bfc3c18acb09e2 0x250c16882df007a 0x198433282890076 0x21e4008894503b6) (w 0x4600188090042 0x4600881fd00cd 0xee00880030679 0x350a01ec01110c1)) (q (w 0x2bac01e40418006 0x2b8c212834e808b 0x44274405f808a 0x19540a7406380be) (w 0x44031849480f3 0x2d7401e405f80be 0x128450a879280c7 0x202437f86490072)))) (q (q (q (w 0x365c3f8803d0006 0x20bc01cc00310ee 0x17c0318973126e 0x12ac01e40919286) (w 0x246048884312e6 0x16140ab81151381 0x1cd401c8d210d02 0x24402f88eb0e02)) (q (w 0xc40487f10466 0x1eec001858d0d7a 0x17c4378943126e 0xe64b9803d0482) (w 0x17e01e8ae30481 0x21434486130eed 0x19842c3805f0012 0xc6c488090ce6))) (q (q (w 0x161443b893b0072 0x2401c80408013 0x2cac56540418022 0xc404812b137e) (w 0x191c01c803d0022 0x2443c804103d6 0x264a2858510ee 0x2b6a020cae100c5)) (q (w 0xc40480110072 0x116571804480bf 0x21243e882430f69 0x19fc004803900c2) (w 0x1fc400188090696 0x33643eb4063808a 0x2024004887310de 0xe402287f10006)))))) (q (q (q (q (q (w 0x20246c48ccc8123 0x1143f880390006 0x18403188188127 0x18e048881e80c3) (w 0x4401d84430b1d 0xd402280090072 0x184429403980be 0x21da01dc05f006a)) (q (w 0xe6031803b0072 0x2c241818ccd103d 0x244398039006e 0x1fc429b80031012) (w 0x24c40f4037808a 0x24439803710ee 0x2602f804110de 0x21a43ce8a7b16b9))) (q (q (w 0x2601e80090022 0x21e2008caeb15ba 0xb5c16a88090fbe 0xafc00182cb1412) (w 0xdbc004893b0cca 0x2ca4601403795c2 0x28243e783570512 0x21e43f886650f2a)) (q (w 0x19c4858add127e 0x4401b88310042 0xde00480031012 0xdc0048add0319) (w 0xd5c5ed82228073 0x19943f8828905aa 0xf7c0048add1216 0x19c59486fd045a)))) (q (q (q (w 0x8443c80031012 0x2b746ee403b806e 0xdc00480390076 0x8457640118022) (w 0x2400187d70336 0xc4a280108007 0x22001c011081a 0x21da001c003127e)) (q (w 0x21da004c03516ca 0x2600488530ce2 0x462d9809d0b61 0x8617c82e10601) (w 0x273c001829d110d 0x1d2a01bc003092e 0xe600c82b717ea 0x354c004803710ed))) (q (q (w 0x2d546c28874806f 0xdc08488ff001e 0x1784302854b0072 0x6400282db026a) (w 0xa241438035003a 0xddc512823f0502 0xc43a40198006 0x1416d850e806f)) (q (w 0x640da82f9017e 0x5042278043075e 0x8fc1bb8035144a 0x14fc02e88808033) (w 0x1d8c3b487730e6a 0x21d469084411996 0xc0407481350bc2 0x640b981230042))))) (q (q (q (q (w 0xa1c0a5803510a6 0x8fc1bb82810512 0x154435040198006 0x6432c812702e6) (w 0x6611f8377050e 0xddc14082c1033d 0x12010c04b047e 0x840fc8277014a)) (q (w 0x640b3815f0282 0xddc11f8035050e 0x8663b80368033 0x1a6201cc89b006d) (w 0x2f0428780ed0316 0x7dc0ce40198032 0x8fc01a8bc1197e 0x64013802b06ee))) (q (q (w 0x9e51e88768033 0x209a01dc5ff19f9 0xc3c787f9052a 0x1060018938807b) (w 0xf4021c58907c9 0x1f9c234856f036e 0xf622f80090ff6 0x2414b820910ed)) (q (w 0x10429b803d103e 0x2e401d88f30392 0xec4798809025a 0x80414b8572807b) (w 0x20243f8881f0b76 0x158431d864310ee 0x724020845f007a 0x4b405c803b11e6)))) (q (q (q (w 0xee00188750bfe 0x310412883b30835 0x3bc0c5894703ea 0x21bc01a852b13f2) (w 0x17fc05c812d0806 0x299201ac04b0076 0xa5c0cc84410216 0x22043f988211016)) (q (w 0xc352800910fe 0x158451681ba8077 0xa5c2208d8d042a 0xf40cc8808807b) (w 0x1fc43528009052e 0xd402589210076 0x17fc09680b90392 0x207c0e48877006e))) (q (q (w 0xc43a889b0172 0xee0b48554806b 0x5aa01ecccb159d 0x2272020c44f1ae2) (w 0xc2c940458006 0x17e00187f880bb 0xb72030c003104d 0xc23e40638006)) (q (w 0x24600180a880cf 0x125a049c00308e1 0x19e434b40038006 0x64c1128a28812f) (w 0x2760b3809f02a2 0x141a050c4c710a5 0x28e2c1809d18da 0x27600685830139))))))) (q (q (q (q (q (q (w 0x2340b3800d0145 0x227c02f408d801a 0x2966b980368147 0x21e2053cb7300c1) (w 0x70406a40a9806a 0x17e714805e815f 0x842059c2b30921 0xb240de40b78b06)) (q (w 0x2ee1b4898c8173 0x1fa05ec01d07d5 0x1cb406f407f8b06 0x30633b8836817f) (w 0x40a063c19706f9 0x9ec0ff40cb8e56 0x35665d8036819b 0xe02038c72b00e1))) (q (q (w 0x8dc0b740d78af6 0x376338865081b7 0x7b206fc67501e5 0x244c840e3846e) (w 0x2418d40e58d02 0x11dc42940e78d02 0x3be470885281d3 0x214a079c40910a5)) (q (w 0x13544294103880e 0x42e26888528213 0x102a086cd6910a5 0x12cc00241158966) (w 0x45e0458274800b 0x42066c2790199 0xacc07140118616 0x2a5404388f681c7)))) (q (q (q (w 0x5d40ea81390c7e 0x3422f82690436 0x1e4c654860907ae 0x184053889b094e) (w 0x177419d837e80c3 0xa9407a8cb7003e 0x104c318411b856a 0x5b441e41238c5e)) (q (w 0x174c1a141258a5e 0x98c1b980f50236 0x14b4411802d100e 0x9fc66380cd01d6) (w 0x15ec11b81250506 0x202459487a681d7 0x1ac0f340f58552 0x276c0ee807880d7))) (q (q (w 0x14bc2968237056e 0x115c331810080f3 0xae2c4821f0056 0x28ca080c1030b61) (w 0xaa081c00d0b12 0x402015c07f0052 0x279a03fc52b0c22 0x14c42d841018a5e)) (q (w 0x6c08a411b81e6 0x1e003860111f6 0x1da00dc8591051 0xabc3ce407782be) (w 0x160c0664127903e 0x8dc51481dd083e 0x2b4307803a819b 0x98c09d80628253))))) (q (q (q (q (w 0x73401b412b84ce 0x195c095844e825b 0x1e4438e87a88257 0x4d633b82728263) (w 0x157204ec2c10139 0x4d209cc57d02c2 0x209ac761121a 0x2e3c31f4001845e)) (q (w 0x250437a8201121a 0xd34182822d049a 0x2f2c0b3805c8277 0x506437859512e2) (w 0x2de200bc0170c61 0xda096c037025a 0x48c00b414596f2 0x59c04f883c802f))) (q (q (w 0x2f4a091c52b0b06 0xb942ce41479c6e 0x28607980a0829f 0x3ce48685e117a5) (w 0x226a0a8c41703dd 0x20a429c41538a76 0x4845b38163050a 0xdac1d24121897e)) (q (w 0x4b4004415781fe 0x55c2a787268013 0x59c05b82bb0be6 0x21da0abc57b043e) (w 0x85c43b4159825a 0x57e0968009103e 0x23616081570119 0x1cac4d480ef11c5)))) (q (q (q (w 0x55e03f811b07b6 0x18ec0b0c1d11311 0xd42bd845f0c86 0x3e419641638c0a) (w 0x16ec2e585e114b2 0x3e6106821f0be6 0x225c11680191011 0x40a0b4c12d0fae)) (q (w 0x1c2081c21f05a6 0x1c615d80b70a5a 0xae03881030055 0x1e8c12c878114e9) (w 0xd243d387a901ea 0x14bc296862d0196 0x2dc04f81670246 0x2945a782a91792))) (q (q (w 0x18ea038c12d0512 0xfc204fc45f0af6 0x216a065c57b08be 0x29d207ac57b08be) (w 0x30406f835f06a6 0x124c017806c81bf 0x21cc07a88ce805f 0x11b405a406d8b76)) (q (w 0x1654036886109ea 0x197c3b187730e46 0x1b60968877010a 0x1dcc03680e5103d) (w 0x21dc0a2865f0ec6 0x8c638406d825a 0x1d043b881a30e8a 0x11b43a185c70636)))))) (q (q (q (q (q (w 0x2022011c00909f2 0x4cc110813b1712 0x64440f87bb0372 0x104429380e4816b) (w 0x207c6ad80b50046 0x13e444d80f508be 0x1b42b0857508da 0x5142dd80850b2a)) (q (w 0x2443988770a6e 0x273c43b4023825a 0x28b2036c12d0012 0x27ec10e877101e6) (w 0x226c09688771952 0x21cc03685610aea 0x21c4003802e80db 0x1b5c06f8429086e))) (q (q (w 0x21dc35786c10d86 0x7a44b3846d0182 0x245e985e109f2 0x2c41cb4007825a) (w 0x1c01984b702fa 0x13e45df84a7159a 0x197c40f887708da 0x132003c12d0012)) (q (w 0xe5c11880f70daa 0x4cc103831104a6 0xfdc6384015802a 0x129c00a800701ba) (w 0x117c134846d09f2 0x21cc29b84830a36 0x1ae438b87210df2 0x1dc448680c10ef6)))) (q (q (q (w 0x1ddc35a865f0ac2 0x4b443b881f14ee 0x1ad432f85751136 0x207c6ad8a770eee) (w 0x21e43dd802300da 0x4b43eb814510ee 0x13e42cb8c70800f 0xb200ac76108da)) (q (w 0x8641ce8073032a 0xb4c02b830d001a 0xac63b4023828a 0x1d9443b402b919e) (w 0x21ca017c12d0012 0x381a015c0070056 0x1dcc486815f054a 0xce00487630ec2))) (q (q (w 0x19a44b680af0fd1 0x1b843f8889706a2 0xf7c2bb8739011a 0x21cc43b81790a6e) (w 0x197c01088cf025a 0x21cc23684f90066 0x4b443b8d5b103e 0x1c43c802b1136)) (q (w 0x100444d40078fae 0x1e0a280070057 0x31dc2b080230125 0x10040a240338cbe) (w 0x17f404f404d9136 0x18a46a9802e80af 0xff4481402f825a 0xb43f88c490022))))) (q (q (q (q (w 0x1b3406782911686 0x1abc38d8451040a 0x16ec2e18b890d82 0x273c004852b0c52) (w 0x2541ef851b005e 0x231448687690ea2 0x1dcc18c831b0ec2 0x24404865f0ec6)) (q (w 0x1dcc0ac87bb1b8e 0x19c04d865f0ec6 0x2400386290fae 0x160c0118c768023) (w 0x1ae406140238022 0x33841a887890df2 0x31dc04e87f11c0e 0x18a43eb853709f2))) (q (q (w 0x8c004881f000e 0x273a003c01102b2 0x233a008c0090b86 0x514200889b000e) (w 0x2f1a003c8791136 0x233a011c07b06f6 0x14ec0af402f82c6 0x197c3b1806d8ee6)) (q (w 0xfe4012409580ce 0x43c0ae80c90dce 0x10d403282710eda 0x186430d802d01fa) (w 0x5e42a385370bc2 0x594043802c804b 0x22cc2ab83d507ae 0x147c29480250202)))) (q (q (q (w 0x1be4369873f049a 0x2dac3bb8779008e 0x356c0af87f11736 0x11b4006809d103e) (w 0x15840488c770066 0x1b437e87630cbe 0x21c40178873012a 0x1f5c2a38169010a)) (q (w 0x4b40048877000e 0x34241a48bc6804b 0x1eec32f876b0d72 0x207c01a887300ce) (w 0x52c4cc87f0805f 0x2f1c62081410692 0x2024624802316da 0x1dcc59488c50d0a))) (q (q (w 0x1f5c29b87630ec2 0x356c307852b006a 0x240968877051a 0x341ea81708047) (w 0x84080855500f6 0x8c32f85610122 0x183c4398d5b005e 0x9401a828d0a56)) (q (w 0x4b443b8007028a 0x3fc1c740079136 0x75c0e8864311ee 0x15ec22f80f51952) (w 0x243b981488047 0xd2400d8020804b 0x288c0f387248037 0x1eec00d87f1112e))))))))) (q (q (q (q (q (q (q (w 0x2efc251883301f2 0x243c3b085f7121a 0x1c43781450cbe 0x11b443c84f91136) (w 0x4b40048877009a 0x6ec66e820c8037 0x6c3b1402f9996 0x21bc0a2802f0cbe)) (q (w 0x1e0200dc89b000e 0x13400d8147004a 0x4b443b8879000e 0x1f5c3b980e48037) (w 0x4b400d881f10ee 0x41403285cc804b 0x13e42368e070926 0x10c1e580290802))) (q (q (w 0x8422f8609001a 0x1e0432f803d0376 0x514012871f0ec6 0x226c43c800710de) (w 0x9a00dc0090036 0x11b43698777025a 0x151c43b8035010a 0x34840b48009025a)) (q (w 0x6e00d8035000e 0x1d84486840f0801 0x21e424f8861115a 0x6c0a2886f10e6) (w 0x8640104025800e 0x204c25187bb1066 0x5143f888971726 0xc6c3628761118a)))) (q (q (q (w 0x1dcc18c80450022 0x22b43b1889b08da 0x1c437801b10e6 0x942a388770fae) (w 0x62013c12d0012 0x2ca440480271002 0x6c43988ad0ec6 0x21dc3eb800710de)) (q (w 0x9e096889b004a 0x12410580d303c9 0x2e4c126814f049e 0xc423683cf0002) (w 0x9c40f8d5b117a 0x1abc36e889b0a36 0x4418d86c50d62 0x1ae418c80250a8e))) (q (q (w 0x1dac3b986f70e6a 0x11445687630ed2 0x1f5c437801b10e6 0x4b4004800710ee) (w 0x1e00486848003 0x175a008c0090d05 0x4b42ee401b825a 0xa60048692804b)) (q (w 0x1dba017c0090e49 0x2418c4031825a 0xf600480d88067 0x243a021c0090e91) (w 0x4b46a940478012 0x19e004880c8093 0xd72036c12d1971 0x24488407b8012))))) (q (q (q (q (w 0x24600489ce810f 0x62204ac0090291 0x24151409b8012 0x260048834815f) (w 0xda00cc12d0031 0x13f404b40b18002 0x62c6418d3a816b 0x168442a84750a12)) (q (w 0x1902060c10708be 0x105c22c847908ea 0x2943ac8099020e 0x38cc3ce821f0162) (w 0xe405882a9169e 0x20204cc0370fae 0x87c4bf8245087a 0x14041ad80968103))) (q (q (w 0x2c604c8872812f 0x150c29e811902b5 0xd6404b8009091a 0x2ca439887810052) (w 0x9ac2f385631012 0x415380b1014a 0x21e41b681208053 0x40528029169e)) (q (w 0x8045d840299136 0xf442cf80170642 0x39c03284930796 0x1d44186800d0066) (w 0x1e1441987210ee6 0x11b425187830f02 0x5143ce8bd309f2 0x2941b0889b0a36)))) (q (q (q (w 0xaa402680290bce 0x2c42b18001169e 0x21e44008018801b 0x29444d8029001a) (w 0x56443787d70002 0x17a40358270801b 0x1d84034802f118a 0x2d200bc1550ec6)) (q (w 0x1c4467401986b6 0x1f5c0138099001a 0xdc006889b0a76 0x347198000801b) (w 0x361258001806e 0x44a013c2bd0001 0x34b428a85cb01a2 0x8dc56180470bc2))) (q (q (w 0x21bc44d84f90566 0x332a014c00110f2 0xac44d80290542 0x3612014cb790002) (w 0x129c3ce80b900a2 0x226c1ab808710e6 0x21bc43c88090fe2 0x210a014c0010052)) (q (w 0x126401080390116 0x20246438ccb08aa 0x5640008029103e 0x2fc0c780808053) (w 0x2bc000872d046e 0x26a015c035010a 0x10a440487f10466 0xc0c1cf83491906)))))) (q (q (q (q (q (w 0x197c3b18773000e 0xac01a80850a8e 0x410f82c70052 0xc5c028819e805f) (w 0xa4015802f08aa 0xd404280af0002 0x3612015c86f0052 0xa444d8de30182)) (q (w 0x214048402b8056 0x67c02a8842805f 0x115400088610952 0x361a019c02f1996) (w 0x1d8c3b98035010a 0xe632f80290056 0x3c41c9877f0b19 0xc1c3bd86b90a3a))) (q (q (w 0x214404881f0872 0x28340c5845f006a 0x1584665845508be 0xd401580330072) (w 0x197a015c1590052 0xe7c1818033823e 0xacc1b6882501c6 0x31da01cc001008a)) (q (w 0x226c01c805580a2 0xe600080290056 0x36c04782cf0025 0x402c82c9020e) (w 0xa444d80391ada 0x415a80768073 0xe402281be80cb 0x13c08840398056)))) (q (q (q (w 0xa4010800100a2 0xe46c240299136 0xac02281bf0052 0x1e406b402982b2) (w 0xae6f18001046e 0x16415b81250eb5 0xa4011802a8073 0x8c6f1402b9136)) (q (w 0xa444d802b00a2 0x23401c40238002 0xae00082370af6 0x40b382b501d5) (w 0x19642a7863e8073 0x121424488bf0706 0x3c0658af51952 0x8dc22f857b0056))) (q (q (w 0x36f2015c0010072 0xf544af8a93010a 0x1cc1a480891a1e 0x70c09280fd041e) (w 0x226c2bd8079056e 0x378c0008029046e 0x8c014889b0056 0x22fc1c181908057)) (q (w 0x17f40808d711952 0x117c2bd826917ca 0x10e403040398002 0x15ec3c087731afa) (w 0x35c2030c0230052 0x72c1c1841f0476 0x32a409f821b0c7e 0x2140308d9b0bc2))))) (q (q (q (q (w 0x2f9401582cf0072 0x226c22f857b04d2 0x15a01cc0010052 0x32a2030c4df0b96) (w 0x15ec1348be5117e 0x1a6000805908be 0x15ec0348dbd0c7d 0x2434098406b88be)) (q (w 0x1c25387710f26 0x1964243812b0606 0x3c03180cb0156 0x9a45f282df00d6) (w 0x1004042845f0af6 0x8c015803900c2 0x1ae00080291136 0x32a40ea81d7185d))) (q (q (w 0x78401240718002 0x3c03180cb0782 0xe4030806b00e2 0xa42bd826917ca) (w 0xac011889b08be 0x24345df400f8002 0x8044d78dae804b 0x17c6e6857310f2)) (q (w 0x15ec16f8085014e 0x15c007802b08be 0xe6014889b0046 0x29c6e68c7510f1) (w 0x1bfc247899c80af 0x373402b84390eee 0xe42dd80a700be 0x3e011802b001e)))) (q (q (q (w 0x181404f81610c85 0x226c22f800f006a 0xca007c0290af6 0xc0c1978c1b0532) (w 0x13c1ca817b0006 0x8dc0a883d7142e 0x21e2011c0010592 0xae4d0880919b6)) (q (w 0xa400783a700fe 0x13c001802e8067 0x8c0198001001e 0xb24027823702a2) (w 0x4007802900a2 0x1d407680a08047 0x2f140b6802d01de 0x105c05982e318de))) (q (q (w 0x4159823700fe 0x8e0118c76805b 0x16ec05b80030121 0x3c01180290a56) (w 0x3c00d800100aa 0x6e01481530046 0x3341c5806d04c5 0x8e0008237056a)) (q (w 0x6c0118003037d 0xe9a011c029001e 0x3c00d809d029a 0x8c6f180290046) (w 0x45c00180d48047 0x6c011800f0042 0x542007cb790002 0xacc11b802d00fe))))))) (q (q (q (q (q (q (w 0xf4021401b8002 0x8e119835700f6 0x42fe80531075 0x16c0d48d70805b) (w 0x46c4fe8be51b02 0x4295810b0b66 0xe608485ca8067 0xb62fe802d0066)) (q (w 0x3612019c3390abd 0xb60078029005a 0x35c40b282471641 0x2db45f281390ab2) (w 0x14ac2d885b30236 0x361401c80010bfa 0x55a01cc029001e 0xcc01485fd001e))) (q (q (w 0x14ac2d885b316da 0xa401c800f0bfa 0x197c3b187731b26 0xb400780390aea) (w 0x8e01187f6805b 0x25c011800904f9 0x202443c88c5121a 0x165401485370036)) (q (w 0x197c3b087630ee6 0x151c016800f0126 0x462dd80108013 0x197c3b187730012) (w 0x351c016800f0126 0x24c32f87630ee6 0x35b2004c00f005a 0x4007889b0172)))) (q (q (q (w 0x8a00dc00f1b0a 0x14dc43c880919b6 0x243400485950052 0x24c32f8761118a) (w 0x2244011880e805b 0x2022011c0290a6e 0x3c049865f19b6 0x192011c02310f2)) (q (w 0x16d45e881b302f6 0x314308801d07fa 0x14c11b80e10176 0x6c016401d8002) (w 0x76014801d001e 0x6144718b8d00dd 0x67c5b6811d1b22 0x183c14680ad0b66))) (q (q (w 0x3c2958053003a 0x3c6c280010052 0x359c02c8d6c803b 0xa411b82b3024a) (w 0x6c007801d00ba 0x242ca80230002 0x197c3b088c5121a 0x8e007801b0126)) (q (w 0x4a401d84270061 0xa429580230c1e 0x6c007801d00ba 0x197c01580088047) (w 0x3c011801b0126 0x8c00881288047 0x1d8c3b9801d00ba 0x3c00d80930cbe))))) (q (q (q (q (w 0x38b2008c0290a56 0x943b88b770dd2 0xa415280a905be 0x24200ec035001e) (w 0x1d844868019002a 0xa429b8e2d0cbe 0x2400e85750c52 0xd443c8011001e)) (q (w 0x2404981be8013 0xbc004c00f0022 0x9b40a584c28023 0x8a410d82df0146) (w 0xb3c0138ca904ca 0x35b437f8059059a 0x207c21c87771136 0x442b085751012))) (q (q (w 0x6c0048085001e 0x560078d850002 0x5400780930121 0x42004c009010a) (w 0x35bc45340158126 0x10401f8a931ada 0x15f4302800f01f6 0x401480090612)) (q (w 0x42004c00f1b0a 0x26004800f0aea 0x564004800f0029 0x1e7415887ba8013) (w 0x402788a0801f 0xb3c6c24011950e 0x560008237009e 0x8dc06284db0021)))) (q (q (q (w 0x543ce8cf50002 0x95400040158022 0x540088009193e 0x210c02780828023) (w 0x4400a8009193e 0x50c00040118002 0x408389d6802b 0xa2400a80131136)) (q (w 0x2400780110012 0x226a007cb790022 0x2de40008237059e 0x49c004800f08ca) (w 0x3c25e8009001e 0xb3c5bc40098012 0x246d58d84801f 0x73c44d40118002))) (q (q (w 0x44000800900a2 0x2411c800e8023 0x2f2007c89b0002 0x7c4e2813d021a) (w 0x122c084810b077a 0x2de4000805901d2 0x74c65440138012 0x56000817b04ba)) (q (w 0x45200cc89b16f2 0xbfc1f081a5000a 0x6ac17c8541018e 0x137c26d8095064a) (w 0x11043b187731952 0x445280090472 0x32a41c18644800b 0x2411c857b00d2)))))) (q (q (q (q (w 0x402c889b08be 0x64009889b000a 0x233c5bc800f0022 0x12c44d400582b2) (w 0x2002c0050012 0x8e40004013856e 0x3600681368037 0x200ec0590001)) (q (w 0x83c000401f8eb6 0x9616780008047 0x2013cc2f0001 0x4c00f40018a26) (w 0x1784486830b00ce 0x197c00e80470ec2 0x21e45bc84f9097a 0x16ec00880090036))) (q (q (w 0x13400780050092 0x5600a889a803b 0x8d435f86e10019 0x55400b800b02fe) (w 0x1eec23684a3136a 0x355440f87f110de 0x1da435b88730b8a 0x1403e88a50882)) (q (w 0x2e026800f0022 0xc2c5d4853113b5 0xddc140802311a6 0x7400580131826) (w 0x2400d8049001e 0x112005c5bb000a 0x2df43dd400d800a 0x21cc4378d550fe2)))) (q (q (q (w 0x1c1818027025e 0x1d8c3b487730d6e 0x6c00a88a50882 0x2c00880050012) (w 0x1e5bc800f001a 0x14ac307830b0001 0x4d432f40018036 0x2400d8025114a)) (q (w 0x64026889b0022 0x45bc400b96f2 0x2c2dd804910f2 0x60048005000e) (w 0x6c01288a50121 0x444d80110012 0xa000cb790032 0x14004801b004a))) (w 0x5645bc80011136 0x370042 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4078,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1163,Z1886,Z2835⟩,⟨⟨Z554,Z4156,Z554,Z554⟩,(R Z1371 u123 123),(R Z2112 u107 107),Z3158⟩,⟨Z777,(R Z1480 u125 125),(R u43 Z2401 43),Z3577⟩,⟨Z976,Z1581,Z2682,Z3882⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4096,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1210 u72 72),(R u70 Z1947 70),Z2855⟩,⟨Z616,Z1387,(R u44 (R u43 Z2230 43) 44),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u65 Z828 65),Z1510,(R u57 Z2499 57),Z3719⟩,⟨(R Z1027 u5 5),(R Z1636 u128 128),Z2726,Z4027⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4115,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1257 121),(R u71 Z1997 71),(R Z2909 u128 128)⟩,⟨(R u110 (R u70 Z668 70) 110),Z1409,(R u110 Z2311 110),Z3372⟩,⟨(R Z892 u66 66),Z1530,(R Z2618 u59 59),Z3810⟩,⟨(R u6 Z1076 6),Z1730,Z2762,Z4044⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4140 u50 50) u114 114),(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1317 u122 122),(R Z2059 u72 72),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨(R u71 Z720 71),Z1450,(R u110 Z2369 110),Z3489⟩,⟨Z928,Z1561,Z2647,Z3858⟩,⟨(R u7 Z1122 7),Z1828,Z2806,Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4083 u50 50) u114 114),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1178,Z1895,Z2839⟩,⟨⟨(R Z576 u108 108),Z4160,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1375,(R u110 Z2161 110),(R (R Z3183 u46 46) u58 58)⟩,⟨(R Z786 u72 72),Z1486,Z2416,Z3593⟩,⟨Z991,Z1585,Z2692,Z3886⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4100,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1216,Z1958,Z2859⟩,⟨Z625,Z1391,(R u44 Z2235 44),Z3317⟩,⟨(R u65 Z835 65),Z1514,(R u57 Z2506 57),Z3739⟩,⟨Z1037,(R u1 Z1653 1),Z2738,Z4031⟩⟩,⟨⟨⟨Z424,Z4119,Z424,Z424⟩,Z1263,(R u71 Z2003 71),(R u57 Z2925 57)⟩,⟨(R u70 Z676 70),Z1413,(R u110 Z2356 110),Z3378⟩,⟨(R (R Z897 u66 66) u114 114),Z1534,Z2626,Z3824⟩,⟨(R u70 Z1091 70),(R (R Z1745 u66 66) u114 114),Z2781,Z4048⟩⟩,⟨⟨⟨(R u43 Z490 43),Z4144,(R u43 Z490 43),(R u43 Z490 43)⟩,(R Z1321 u122 122),(R u57 (R u43 Z2067 43) 57),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨(R u71 Z727 71),Z1456,(R u110 Z2377 110),Z3512⟩,⟨Z935,Z1565,Z2655,Z3862⟩,⟨(R u7 Z1130 7),(R Z1846 u108 108),Z2812,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4087,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1193,(R u6 Z1915 6),Z2844⟩,⟨⟨Z580,Z4164,Z580,Z580⟩,Z1379,(R u43 Z2183 43),Z3211⟩,⟨(R u1 Z798 1),Z1492,(R Z2429 u107 107),Z3615⟩,⟨Z1000,(R Z1609 u64 64),(R Z2697 u114 114),Z4018⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4105,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1226 57),(R u7 Z1973 7),(R Z2884 u64 64)⟩,⟨(R u6 Z635 6),Z1395,(R u44 Z2239 44),Z3321⟩,⟨Z847,Z1519,(R u121 Z2531 121),Z3786⟩,⟨Z1048,(R u65 Z1676 65),(R Z2747 u125 125),Z4035⟩⟩,⟨⟨⟨Z451,Z4132,Z451,Z451⟩,(R Z1293 u58 58),(R Z2033 u8 8),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R u7 Z691 7),Z1417,(R u110 Z2360 110),Z3385⟩,⟨Z903,Z1541,Z2633,Z3829⟩,⟨(R u70 Z1099 70),(R u43 Z1763 43),Z2788,Z4052⟩⟩,⟨⟨⟨Z503,(R (R Z4148 u50 50) u114 114),Z503,Z503⟩,(R Z1346 u59 59),(R u57 (R u43 Z2080 43) 57),(R u57 Z3111 57)⟩,⟨Z739,Z1465,Z2382,Z3524⟩,⟨(R Z945 u67 67),Z1570,Z2665,Z3873⟩,⟨(R u71 Z1146 71),(R Z1851 u108 108),Z2817,(R (R Z4070 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4091,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1200,(R u110 (R u70 Z1940 70) 110),Z2849⟩,⟨(R Z601 u5 5),Z1383,(R u44 (R u43 Z2226 43) 44),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z808 1),Z1499,(R Z2434 u107 107),Z3689⟩,⟨Z1004,Z1618,Z2704,Z4023⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4109,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1249 121),(R u7 Z1978 7),Z2898⟩,⟨(R u6 Z647 6),Z1405,(R u110 Z2303 110),Z3339⟩,⟨Z872,Z1525,Z2607,Z3794⟩,⟨Z1057,Z1687,(R Z2752 u125 125),Z4040⟩⟩,⟨⟨⟨Z463,Z4136,Z463,Z463⟩,Z1303,Z2045,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u7 Z704 7),Z1421,(R u110 Z2365 110),Z3443⟩,⟨Z916,Z1549,Z2643,Z3837⟩,⟨Z1105,Z1784,(R Z2801 u114 114),Z4057⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u107 107),(R (R Z4152 u50 50) u114 114),(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1354,(R u121 Z2098 121),(R u57 Z3118 57)⟩,⟨Z768,(R Z1476 u125 125),(R u43 Z2394 43),Z3566⟩,⟨Z951,Z1575,Z2678,Z3877⟩,⟨(R u71 Z1153 71),Z1866,Z2824,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4079,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1168,Z1889,Z2836⟩,⟨⟨Z567,Z4157,Z567,Z567⟩,(R Z1372 u123 123),Z2117,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨Z778,Z1481,Z2410,Z3579⟩,⟨Z979,Z1582,Z2683,Z3883⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4097,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1212 u72 72),(R u110 (R u70 Z1949 70) 110),Z2856⟩,⟨Z618,Z1388,(R u44 (R u43 Z2231 43) 44),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u65 Z830 65),Z1511,(R u57 Z2502 57),Z3733⟩,⟨Z1032,(R Z1637 u128 128),Z2729,Z4028⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z4116 u50 50) u114 114),(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1258 121),(R u71 Z1999 71),(R Z2910 u128 128)⟩,⟨(R u70 Z670 70),Z1410,Z2315,Z3373⟩,⟨(R (R Z894 u66 66) u114 114),Z1531,(R Z2619 u59 59),Z3816⟩,⟨(R u6 Z1077 6),(R Z1741 u66 66),Z2767,Z4045⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4141,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1318 u122 122),(R Z2060 u72 72),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨(R u71 Z721 71),Z1451,(R u110 Z2371 110),Z3491⟩,⟨Z929,Z1562,Z2652,Z3859⟩,⟨(R u7 Z1126 7),Z1832,Z2807,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4084,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1181,(R Z1900 u69 69),Z2840⟩,⟨⟨(R Z577 u108 108),Z4161,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1376,(R (R Z2167 u108 108) u122 122),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R Z787 u72 72),Z1488,Z2418,Z3596⟩,⟨Z992,Z1586,Z2693,Z4015⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4101,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1220 57),(R u7 Z1962 7),Z2863⟩,⟨(R Z627 u69 69),Z1392,(R u44 Z2236 44),Z3318⟩,⟨(R u65 Z837 65),Z1516,(R u121 Z2525 121),Z3756⟩,⟨Z1039,(R u65 Z1670 65),Z2739,Z4032⟩⟩,⟨⟨⟨Z437,Z4120,Z437,Z437⟩,Z1269,(R u71 Z2004 71),(R u57 Z2926 57)⟩,⟨(R u110 (R u70 Z677 70) 110),Z1414,(R u110 Z2357 110),Z3380⟩,⟨Z898,Z1535,Z2627,Z3826⟩,⟨(R u70 Z1093 70),Z1746,Z2782,Z4049⟩⟩,⟨⟨⟨(R u43 Z493 43),Z4145,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1322,(R u57 Z2070 57),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨(R u71 Z729 71),Z1457,(R u110 Z2379 110),Z3517⟩,⟨Z937,Z1566,Z2656,Z3864⟩,⟨(R u71 Z1139 71),(R Z1847 u108 108),Z2813,Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4088,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1194,(R u6 Z1921 6),Z2845⟩,⟨⟨Z590,Z4165,Z590,Z590⟩,Z1380,(R (R u43 Z2196 43) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u1 Z802 1),Z1494,(R Z2430 u107 107),Z3616⟩,⟨Z1001,(R Z1610 u64 64),(R Z2699 u114 114),Z4019⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4106 u50 50) u114 114),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1229 57),(R u7 Z1974 7),(R Z2885 u64 64)⟩,⟨(R u6 Z638 6),Z1402,Z2276,Z3331⟩,⟨Z856,Z1520,(R u121 Z2532 121),Z3787⟩,⟨(R Z1051 u69 69),(R u65 Z1679 65),(R Z2748 u125 125),Z4036⟩⟩,⟨⟨⟨Z457,(R (R Z4133 u50 50) u114 114),Z457,Z457⟩,(R Z1295 u58 58),Z2038,(R u121 Z2942 121)⟩,⟨(R u7 Z694 7),Z1418,(R u110 Z2361 110),Z3388⟩,⟨Z905,Z1543,Z2639,Z3830⟩,⟨(R u70 Z1100 70),Z1773,Z2793,Z4054⟩⟩,⟨⟨⟨Z506,(R (R Z4149 u50 50) u114 114),Z506,Z506⟩,(R Z1347 u59 59),(R u57 Z2081 57),(R u57 Z3112 57)⟩,⟨Z745,Z1466,(R u43 Z2383 43),Z3546⟩,⟨(R Z947 u67 67),Z1571,Z2666,Z3874⟩,⟨(R u71 Z1148 71),Z1852,Z2820,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4093,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1202,(R u70 Z1941 70),Z2850⟩,⟨(R Z602 u5 5),Z1384,(R u44 (R u43 Z2227 43) 44),(R Z3237 u59 59)⟩,⟨(R u65 Z821 65),Z1500,Z2435,Z3690⟩,⟨Z1013,Z1619,Z2721,Z4024⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4111,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1251 121),(R u71 Z1991 71),(R Z2906 u128 128)⟩,⟨(R u70 Z661 70),Z1406,(R u110 Z2304 110),Z3341⟩,⟨Z873,Z1526,Z2610,Z3801⟩,⟨(R u6 Z1063 6),Z1720,Z2753,(R (R Z4041 u50 50) u114 114)⟩⟩,⟨⟨⟨Z466,Z4137,Z466,Z466⟩,Z1307,Z2048,Z3052⟩,⟨(R u7 Z706 7),Z1422,(R u110 Z2366 110),Z3470⟩,⟨(R Z919 u3 3),Z1550,(R Z2644 u123 123),Z3839⟩,⟨Z1110,(R (R Z1794 u67 67) u107 107),(R Z2802 u114 114),Z4058⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u107 107),Z4153,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1360,(R u121 Z2100 121),(R u57 Z3122 57)⟩,⟨Z771,(R Z1477 u125 125),Z2396,Z3572⟩,⟨Z952,Z1576,Z2679,Z3879⟩,⟨(R u71 Z1155 71),Z1869,Z2829,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4081,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1170,Z1890,Z2837⟩,⟨⟨Z570,Z4158,Z570,Z570⟩,(R Z1373 u123 123),(R u110 Z2148 110),(R (R Z3180 u58 58) u64 64)⟩,⟨Z781,Z1482,Z2411,Z3589⟩,⟨Z981,Z1583,Z2690,Z3884⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4098,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1213 u72 72),(R u70 Z1950 70),Z2857⟩,⟨Z619,Z1389,(R u44 (R u43 Z2232 43) 44),(R (R Z3261 u125 125) u128 128)⟩,⟨(R u65 Z832 65),Z1512,(R u57 Z2503 57),Z3735⟩,⟨Z1034,(R Z1638 u128 128),Z2730,Z4029⟩⟩,⟨⟨⟨Z417,Z4117,Z417,Z417⟩,(R u121 Z1260 121),(R u71 Z2000 71),(R Z2911 u128 128)⟩,⟨(R u70 Z673 70),Z1411,Z2317,Z3375⟩,⟨(R (R Z895 u66 66) u114 114),Z1532,(R Z2620 u59 59),Z3818⟩,⟨(R u70 Z1086 70),(R (R Z1742 u66 66) u114 114),Z2768,Z4046⟩⟩,⟨⟨⟨Z474,Z4142,Z474,Z474⟩,(R Z1319 u122 122),(R Z2061 u72 72),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨(R u71 Z723 71),Z1453,(R u110 Z2372 110),Z3498⟩,⟨Z931,Z1563,Z2653,Z3860⟩,⟨(R u7 Z1127 7),Z1837,Z2808,Z4063⟩⟩⟩,⟨⟨⟨⟨Z187,Z4085,Z187,Z187⟩,(R Z1186 u8 8),(R Z1901 u69 69),Z2841⟩,⟨⟨(R Z578 u108 108),Z4162,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1377,(R u44 (R u43 Z2175 43) 44),(R u110 Z3204 110)⟩,⟨(R Z789 u72 72),Z1490,Z2422,Z3613⟩,⟨Z998,Z1587,(R Z2695 u114 114),Z4016⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4102,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1223 57),(R u7 Z1967 7),(R Z2880 u64 64)⟩,⟨(R Z628 u69 69),Z1393,(R u44 Z2237 44),Z3319⟩,⟨Z840,Z1517,(R u121 Z2528 121),Z3763⟩,⟨Z1041,(R u65 Z1673 65),Z2742,Z4033⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4121,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1291 u58 58),Z2005,(R u57 Z2927 57)⟩,⟨(R u110 (R u70 Z679 70) 110),Z1415,(R u110 Z2358 110),Z3382⟩,⟨Z900,Z1538,Z2630,Z3827⟩,⟨(R u70 Z1095 70),(R u43 Z1754 43),Z2783,Z4050⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4146,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1344 u59 59),(R u57 (R u43 Z2076 43) 57),(R u57 Z3106 57)⟩,⟨(R u71 Z730 71),Z1459,(R u110 Z2380 110),Z3519⟩,⟨Z939,Z1567,Z2657,Z3866⟩,⟨(R u71 Z1142 71),(R Z1849 u108 108),Z2814,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4089,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1196,(R u70 Z1935 70),Z2846⟩,⟨⟨Z596,Z4166,Z596,Z596⟩,Z1381,(R u44 (R u43 Z2224 43) 44),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u1 Z804 1),Z1496,(R Z2431 u107 107),Z3619⟩,⟨Z1002,(R Z1612 u64 64),Z2700,Z4020⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4107,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1231 57),(R u7 Z1976 7),Z2892⟩,⟨(R u6 Z641 6),Z1403,(R Z2297 u46 46),Z3333⟩,⟨(R (R Z868 u2 2) u50 50),Z1522,(R Z2537 u114 114),Z3789⟩,⟨(R Z1053 u69 69),(R u65 Z1682 65),(R Z2750 u125 125),Z4037⟩⟩,⟨⟨⟨Z459,Z4134,Z459,Z459⟩,Z1298,Z2042,(R u121 Z2943 121)⟩,⟨(R u7 Z701 7),Z1419,(R u110 Z2362 110),Z3413⟩,⟨Z907,Z1544,(R Z2641 u123 123),Z3833⟩,⟨(R u70 Z1102 70),Z1775,Z2794,Z4055⟩⟩,⟨⟨⟨Z512,(R (R Z4150 u50 50) u114 114),Z512,Z512⟩,(R Z1348 u59 59),(R u57 Z2083 57),(R u57 Z3116 57)⟩,⟨Z758,Z1468,Z2385,Z3563⟩,⟨(R Z949 u67 67),Z1572,Z2667,Z3875⟩,⟨(R u71 Z1150 71),Z1857,Z2821,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4094,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1204,(R u70 Z1944 70),Z2853⟩,⟨Z609,Z1385,(R u44 (R u43 Z2228 43) 44),Z3257⟩,⟨(R u65 Z824 65),Z1508,(R (R Z2486 u108 108) u128 128),Z3696⟩,⟨Z1022,Z1634,Z2723,(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4112,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1252 121),(R u71 Z1993 71),(R Z2907 u128 128)⟩,⟨(R u70 Z664 70),Z1407,(R u110 Z2306 110),Z3351⟩,⟨Z876,Z1528,(R Z2615 u59 59),Z3803⟩,⟨(R u6 Z1069 6),Z1721,Z2755,Z4042⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4138,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1309,Z2051,(R u44 Z3072 44)⟩,⟨(R u71 Z714 71),Z1426,(R u110 Z2367 110),Z3472⟩,⟨(R Z921 u3 3),Z1552,(R Z2645 u123 123),Z3841⟩,⟨(R u7 Z1116 7),(R (R Z1798 u67 67) u107 107),(R Z2804 u114 114),Z4059⟩⟩,⟨⟨⟨Z527,Z4154,Z527,Z527⟩,Z1365,(R u121 Z2107 121),(R u57 Z3123 57)⟩,⟨Z772,(R Z1478 u125 125),Z2398,Z3574⟩,⟨Z964,Z1578,Z2680,Z3880⟩,⟨(R u71 Z1156 71),Z1881,Z2833,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4082,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1174,Z1892,Z2838⟩,⟨⟨(R Z575 u108 108),Z4159,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1374 u123 123),Z2152,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨Z784,Z1485,Z2412,Z3591⟩,⟨Z985,Z1584,Z2691,Z3885⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4099,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1214 u72 72),(R u110 (R u70 Z1951 70) 110),Z2858⟩,⟨Z622,Z1390,(R u44 (R u43 Z2233 43) 44),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z834 65),Z1513,(R u57 Z2505 57),Z3737⟩,⟨Z1035,(R Z1639 u128 128),Z2736,Z4030⟩⟩,⟨⟨⟨Z421,Z4118,Z421,Z421⟩,(R u121 Z1261 121),(R u71 Z2002 71),(R u57 Z2923 57)⟩,⟨(R u110 (R u70 Z674 70) 110),Z1412,(R Z2328 u125 125),Z3376⟩,⟨(R (R Z896 u66 66) u114 114),Z1533,Z2624,Z3823⟩,⟨(R u70 Z1089 70),(R (R Z1744 u66 66) u114 114),(R Z2776 u50 50),Z4047⟩⟩,⟨⟨⟨(R u43 Z484 43),Z4143,(R u43 Z484 43),(R u43 Z484 43)⟩,(R Z1320 u122 122),(R Z2063 u72 72),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u71 Z726 71),Z1455,(R u110 Z2374 110),Z3505⟩,⟨Z933,Z1564,Z2654,Z3861⟩,⟨(R u7 Z1129 7),Z1841,Z2811,Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4086,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1191,(R Z1902 u69 69),Z2843⟩,⟨⟨(R Z579 u108 108),Z4163,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1378,(R u44 (R u43 Z2177 43) 44),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u1 Z795 1),Z1491,Z2424,Z3614⟩,⟨Z999,Z1608,(R Z2696 u114 114),Z4017⟩⟩,⟨⟨⟨Z368,Z4104,Z368,Z368⟩,(R u57 Z1225 57),(R u7 Z1971 7),(R Z2881 u64 64)⟩,⟨(R Z631 u69 69),Z1394,(R u44 Z2238 44),Z3320⟩,⟨Z845,Z1518,(R u121 Z2529 121),Z3784⟩,⟨Z1045,(R u65 Z1675 65),Z2745,Z4034⟩⟩,⟨⟨⟨Z450,Z4122,Z450,Z450⟩,(R Z1292 u58 58),Z2028,(R u57 Z2928 57)⟩,⟨Z686,Z1416,(R u110 Z2359 110),Z3384⟩,⟨Z902,Z1540,Z2632,Z3828⟩,⟨(R u70 Z1097 70),(R u43 Z1760 43),Z2787,Z4051⟩⟩,⟨⟨⟨Z501,(R (R Z4147 u50 50) u114 114),Z501,Z501⟩,(R Z1345 u59 59),(R u57 (R u43 Z2078 43) 57),(R u57 Z3110 57)⟩,⟨(R u71 Z732 71),Z1460,(R u110 Z2381 110),Z3521⟩,⟨Z942,Z1569,Z2664,Z3868⟩,⟨(R u71 Z1144 71),(R Z1850 u108 108),Z2815,Z4069⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4090,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1198,(R u70 Z1938 70),Z2847⟩,⟨⟨Z599,Z4167,Z599,Z599⟩,Z1382,(R u44 (R u43 Z2225 43) 44),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u1 Z806 1),Z1497,(R Z2433 u107 107),Z3620⟩,⟨Z1003,(R Z1613 u64 64),Z2703,Z4021⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4108,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1246 121),(R u7 Z1977 7),Z2897⟩,⟨(R u6 Z644 6),Z1404,(R Z2299 u46 46),Z3335⟩,⟨(R (R Z870 u2 2) u50 50),Z1523,Z2594,Z3792⟩,⟨(R Z1054 u69 69),(R u65 Z1685 65),(R Z2751 u125 125),Z4039⟩⟩,⟨⟨⟨Z460,Z4135,Z460,Z460⟩,Z1301,Z2043,(R u121 Z2944 121)⟩,⟨(R u7 Z703 7),Z1420,(R u110 Z2363 110),Z3424⟩,⟨Z913,Z1547,(R Z2642 u123 123),Z3835⟩,⟨(R u70 Z1103 70),Z1778,(R Z2800 u114 114),(R (R Z4056 u50 50) u114 114)⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u107 107),(R (R Z4151 u50 50) u114 114),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1353,(R u121 Z2096 121),(R u57 Z3117 57)⟩,⟨(R Z761 u8 8),Z1471,(R u43 Z2388 43),Z3564⟩,⟨(R Z950 u67 67),Z1573,(R Z2670 u50 50),Z3876⟩,⟨(R u71 Z1152 71),Z1860,Z2823,Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4095 u50 50) u114 114),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1207,(R u110 (R u70 Z1946 70) 110),Z2854⟩,⟨Z612,Z1386,(R u44 (R u43 Z2229 43) 44),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u65 Z826 65),Z1509,Z2488,Z3718⟩,⟨(R Z1025 u5 5),(R Z1635 u128 128),Z2724,Z4026⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4114,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1255 121),(R u71 Z1994 71),Z2908⟩,⟨(R u70 Z667 70),Z1408,(R u110 Z2309 110),Z3352⟩,⟨Z882,Z1529,(R Z2616 u59 59),Z3806⟩,⟨(R u6 Z1073 6),Z1724,Z2761,Z4043⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4139,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1312,Z2054,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R u71 Z717 71),Z1428,(R u110 Z2368 110),Z3488⟩,⟨Z926,Z1553,(R Z2646 u123 123),Z3854⟩,⟨(R u7 Z1118 7),Z1799,(R Z2805 u114 114),Z4060⟩⟩,⟨⟨⟨Z528,Z4155,Z528,Z528⟩,(R Z1370 u123 123),(R u121 Z2109 121),(R u57 Z3124 57)⟩,⟨Z775,(R Z1479 u125 125),(R u43 Z2399 43),Z3575⟩,⟨Z973,Z1579,Z2681,Z3881⟩,⟨Z1158,Z1884,Z2834,Z4077⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
