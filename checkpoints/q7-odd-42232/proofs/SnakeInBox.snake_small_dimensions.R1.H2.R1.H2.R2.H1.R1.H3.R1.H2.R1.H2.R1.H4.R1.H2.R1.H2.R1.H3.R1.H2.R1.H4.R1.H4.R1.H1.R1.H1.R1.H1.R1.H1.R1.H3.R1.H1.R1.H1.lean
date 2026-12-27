import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131952670539816) (lf 286739) (lf 286739)) (lf 11363464594523139899412) (lf 122610110881943) (lf 17249018041)) (node (node (lf 88520954929289) (lf 119861129461846) (lf 88520954929289) (lf 88520954929289)) (lf 105016045559963) (lf 68725718556749) (lf 9482770506747171569856)) (node (lf 1335331) (lf 9445602264933595545776) (lf 61029808365607) (lf 3473717)) (node (lf 58827831861283) (lf 100344827939109294114947140) (lf 1135037413930401964) (lf 3457383))) (node (node (node (lf 13691617436) (lf 138550545711156) (lf 13691617436) (lf 13691617436)) (lf 31339772813353) (lf 66526963769429) (lf 8255266875)) (node (node (lf 120409073885339) (lf 139652607492186) (lf 120409073885339) (lf 120409073885339)) (lf 35738221977645) (lf 53332690034767) (lf 3383707)) (node (lf 99517145063587) (lf 46734412128323) (lf 62129454243881) (lf 3375425)) (node (lf 7315234853) (lf 6375989319) (lf 17114734831) (lf 3424627))) (node (node (node (lf 46730922074131) (lf 116560715481146) (lf 46730922074131) (lf 46730922074131)) (lf 66524816023593) (lf 136903762026649) (lf 1720444884832075838)) (node (node (lf 10537361557) (lf 136354877866086) (lf 10537361557) (lf 10537361557)) (lf 9298023808194401697964) (lf 140202833862871) (lf 3227925)) (node (lf 12282306727) (lf 15436669122) (lf 1925227) (lf 3342667)) (node (lf 1958059) (lf 5839167571) (lf 141303419347177) (lf 3383707))) (node (node (node (lf 47832446984211) (lf 126456722931776) (lf 47832446984211) (lf 47832446984211)) (lf 136902151184565) (lf 122060556427418) (lf 141304358969569)) (node (lf 6375596055) (lf 12953575611) (lf 123709890896033) (lf 3227941)) (node (lf 89464347790445215167578120) (lf 58829979623499) (lf 1941613) (lf 3391835)) (node (lf 106114751766697) (lf 12544200348022960848916) (lf 1666398938913718322) (lf 126454038577176)))) (node (node (node (node (lf 1597603) (lf 100067638165556) (lf 1597603) (lf 1597603)) (lf 31339772698647) (lf 118761685827734) (lf 141303956185305)) (node (node (lf 7969822190145161576596) (lf 128657222615126) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104466222637210) (lf 123709890978005) (lf 3187075)) (node (lf 2886000675) (lf 9445602263833815416992) (lf 13208364209916567142438) (lf 3408183)) (node (lf 129205167038635) (lf 15906480331) (lf 69826572574827) (lf 3457387))) (node (node (node (lf 1812111379) (lf 116560447045686) (lf 1812111379) (lf 1812111379)) (lf 35737953558553) (lf 66526426865689) (lf 1711436586065690684)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (lf 68723570810925) (lf 53332690001951) (lf 3260685)) (node (lf 98967322140834) (lf 13691822274) (lf 8121098345) (lf 3522881)) (node (lf 15906218155) (lf 6510223439) (lf 17114718439) (lf 3252619))) (node (node (node (lf 46732801155093) (lf 1523770) (lf 46732801155093) (lf 46732801155093)) (lf 106115288719541) (lf 1794139) (lf 141304358756543)) (node (node (lf 12684894365) (lf 136355146301546) (lf 12684894365) (lf 12684894365)) (lf 1564735) (lf 139652943790294) (lf 3408153)) (node (lf 15503515811) (lf 7047012421) (lf 61030076801099) (lf 3375445)) (node (lf 1071961176731369638) (lf 6107619411) (lf 9445818464107210014928) (lf 3506559))) (node (node (node (lf 100615582834835) (lf 138551351017536) (lf 100615582834835) (lf 100615582834835)) (lf 106115288604825) (lf 1810525) (lf 141304358772929)) (node (lf 53328528777241) (lf 17114341567) (lf 9445746397716005191840) (lf 3408169)) (node (lf 128104447402149) (lf 129207314784459) (lf 68727060930637) (lf 3342685)) (node (lf 3959857203) (lf 14832804037) (lf 2072789) (lf 138548666662936)))) (node (node (node (node (lf 1376393) (lf 117659824472116) (lf 1376393) (lf 1376393)) (lf 105015642742935) (lf 5973401685) (lf 8523849851)) (node (node (lf 1269787) (lf 139652339056726) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 139103053766869) (lf 3260675)) (node (lf 6644129827) (lf 6644392003) (lf 130857454854342) (lf 3522871)) (node (lf 129205167022243) (lf 14832738501) (lf 69826438324327) (lf 3285391))) (node (node (node (lf 5570256915) (lf 1490998) (lf 5570256915) (lf 5570256915)) (lf 66524279136281) (lf 8120901657) (lf 17249050861)) (node (node (lf 6241361947) (lf 1884262) (lf 6241361947) (lf 6241361947)) (lf 106115557187741) (lf 69825364451415) (lf 3211535)) (node (lf 56627600613411) (lf 1630279) (lf 136905372803303) (lf 3375433)) (node (lf 15906349229) (lf 7583965261) (lf 62129856716849) (lf 3375485))) (node (node (node (lf 99516071190675) (lf 136351925076026) (lf 99516071190675) (lf 99516071190675)) (lf 106115288719529) (lf 104576584825608357357961242) (lf 140754602934462)) (node (node (lf 14832607389) (lf 138554572243056) (lf 14832607389) (lf 14832607389)) (lf 35738356211743) (lf 12986944728738600517712) (lf 3162395)) (node (lf 1384489) (lf 5973352457) (lf 109412288176133265261609002) (lf 3539285)) (node (lf 62126769446953) (lf 6107586579) (lf 9445818464106941382832) (lf 100065759117336))) (node (node (node (lf 100065759912082) (lf 123159530176596) (lf 100065759912082) (lf 100065759912082)) (lf 9150449853405433594024) (lf 68725718605909) (lf 141304224686273)) (node (lf 10625756967207516225564) (lf 17114325175) (lf 7181492323) (lf 3195179)) (node (lf 6789194545579406164104) (lf 128657491845314) (lf 132507057873101) (lf 3408225)) (node (lf 3691405347) (lf 52232775721031) (lf 2039929) (lf 105564391079976)))) (node (node (node (node (lf 147339658756124) (lf 126455917625396) (lf 147339658756124) (lf 147339658756124)) (lf 855785096552431766) (lf 66526963769431) (lf 8523833451)) (node (node (lf 10404224882845128286226) (lf 128657491050586) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33539064504349) (lf 9298154428528259072156) (lf 3449251)) (node (lf 1351717) (lf 111063963566275) (lf 130857387475110) (lf 3440955)) (node (lf 7315234859) (lf 5436465223) (lf 140203907735787) (lf 3457393))) (node (node (node (lf 10403111059) (lf 136351656640566) (lf 10403111059) (lf 10403111059)) (lf 31339638497305) (lf 123709622509721) (lf 1153060608667254972)) (node (node (lf 4093878293) (lf 2064508) (lf 4093878293) (lf 4093878293)) (lf 106115557138605) (lf 69825364418591) (lf 3326223)) (node (lf 1324114369164140578) (lf 56630687948871) (lf 136355549880550) (lf 3490121)) (node (lf 1564849) (lf 132506252353741) (lf 13577312605488242360368) (lf 3473789))) (node (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 136901614297257) (lf 122610379350171) (lf 141304359002353)) (node (node (lf 6375612447) (lf 139654889193596) (lf 6375612447) (lf 6375612447)) (lf 69823216705567) (lf 12986944727638820388896) (lf 3490077)) (node (lf 31338833158153) (lf 12101532535098593280008) (lf 130857723322538) (lf 3473751)) (node (lf 16174686381) (lf 51133264076821) (lf 1007667) (lf 117657945423896))) (node (node (node (lf 84628054252196339615170568) (lf 131955623329876) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 94905178124558541550665770) (lf 68725987057749) (lf 141303956119745)) (node (lf 123708011454617) (lf 11806208975238779568160) (lf 7181459491) (lf 3178801)) (node (lf 8560118009301034123400) (lf 6241787981) (lf 139104396091597) (lf 3195235)) (node (lf 1482805) (lf 12617969311018801217558) (lf 66527433523256) (lf 123156577386536))))) (node (node (node (node (node (lf 141841429446674) (lf 136350717116456) (lf 141841429446674) (lf 141841429446674)) (lf 846777897163456660) (lf 122609976533143) (lf 16712016089)) (node (node (lf 119307280507017) (lf 123159664394326) (lf 119307280507017) (lf 119307280507017)) (lf 103916399583387) (lf 68725718556701) (lf 9482770506746634698944)) (node (lf 2617548835) (lf 9445602264933595545760) (lf 13208364209916567371846) (lf 3506485)) (node (lf 1342130966025822242) (lf 14027432139) (lf 1135039063399170220) (lf 3506535))) (node (node (node (lf 647199) (lf 139650057355316) (lf 647199) (lf 647199)) (lf 31339772813337) (lf 53332287332377) (lf 8255135803)) (node (node (lf 120409073868947) (lf 1835104) (lf 120409073868947) (lf 120409073868947)) (lf 35738221977629) (lf 69825498701915) (lf 3178765)) (node (lf 99517413531813) (lf 5704884293) (lf 8121032807) (lf 3408193)) (node (lf 7315365933) (lf 7449731143) (lf 140203773485287) (lf 3473779))) (node (node (node (lf 46732801122323) (lf 117660227125306) (lf 46732801122323) (lf 46732801122323)) (lf 66524816023577) (lf 136904298930329) (lf 1720444884831944766)) (node (node (lf 12684861595) (lf 138553901154406) (lf 12684861595) (lf 12684861595)) (lf 9298023808194401697948) (lf 140202699612375) (lf 3277077)) (node (lf 15503532199) (lf 15436792007) (lf 61030211084363) (lf 3457357)) (node (lf 1564839) (lf 6107603027) (lf 132507057660081) (lf 3408255))) (node (node (node (lf 47832447049751) (lf 128655746220096) (lf 47832447049751) (lf 47832447049751)) (lf 101716973658265) (lf 999920078253801626) (lf 141304358969537)) (node (lf 6375858207) (lf 140200686117051) (lf 123709622460577) (lf 3309861)) (node (lf 89464347826477860678582280) (lf 58829979607107) (lf 68727060930667) (lf 3440987)) (node (lf 132504104607917) (lf 12544200349672429617172) (lf 2072825) (lf 128653061865496)))) (node (node (node (node (lf 13020446866) (lf 102266661453876) (lf 13020446866) (lf 13020446866)) (lf 11437260579666835947558) (lf 122060220711062) (lf 141303956185273)) (node (node (lf 7969822186296669536392) (lf 131955757547606) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855787295844155546) (lf 123709890977997) (lf 3195139)) (node (lf 3422871587) (lf 4765294659) (lf 13208364209366475784230) (lf 3424567)) (node (lf 12550758563) (lf 14027432133) (lf 62129856929871) (lf 3195245))) (node (node (node (lf 3422724115) (lf 117659958689846) (lf 3422724115) (lf 3422724115)) (lf 66524816023607) (lf 8120967257) (lf 1711436586065559612)) (node (node (lf 2214830107) (lf 136354475212896) (lf 2214830107) (lf 2214830107)) (lf 68723570810909) (lf 69825498701903) (lf 3293453)) (node (lf 98967590576290) (lf 14228693186) (lf 66528037642281) (lf 3547567)) (node (lf 12685025453) (lf 7583965263) (lf 1974385) (lf 3449251))) (node (node (node (lf 46732801187861) (lf 126456320278586) (lf 46732801187861) (lf 46732801187861)) (lf 101717107974313) (lf 52233044189211) (lf 140203773386943)) (node (node (lf 14832378013) (lf 138554169589866) (lf 14832378013) (lf 14832378013)) (lf 35738356244535) (lf 1843297) (lf 3424537)) (node (lf 127005875298467) (lf 4765294601) (lf 61030076801067) (lf 3391829)) (node (lf 1450033) (lf 5839151171) (lf 9445818464107210014896) (lf 3539327))) (node (node (node (lf 118207768879251) (lf 139650862661696) (lf 118207768879251) (lf 118207768879251)) (lf 136902151184553) (lf 53332555817045) (lf 141304224751857)) (node (lf 53330676293661) (lf 12819325111) (lf 9445746397716005126304) (lf 3424553)) (node (lf 128105521160359) (lf 129207314768067) (lf 68727060930605) (lf 3318163)) (node (lf 3557187619) (lf 14295802005) (lf 2072757) (lf 139648178307096)))) (node (node (node (node (lf 368669) (lf 119858847760436) (lf 368669) (lf 368669)) (lf 104465954168998) (lf 66526426882133) (lf 8389615723)) (node (node (lf 50031738724379) (lf 123159932829786) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026805) (lf 121510733455517) (lf 3293443)) (node (lf 11208532131) (lf 13356277955) (lf 130857454854310) (lf 3178809)) (node (lf 1053944578930204834) (lf 15906480325) (lf 69826438291535) (lf 3309935))) (node (node (node (lf 82814444134824463330082835) (lf 126456051843126) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737953542185) (lf 123709622509781) (lf 17249050813)) (node (node (lf 2214830101) (lf 1917034) (lf 2214830101) (lf 2214830101)) (lf 139101174472891) (lf 69825364451407) (lf 3244303)) (node (lf 56628540153895) (lf 5839052867) (lf 132506789404841) (lf 3408201)) (node (lf 8707709976289488486564) (lf 62128917192781) (lf 13577312605488510992464) (lf 3391869))) (node (node (node (lf 954848893111279762) (lf 138550948364346) (lf 954848893111279762) (lf 954848893111279762)) (lf 106115288719513) (lf 104576584816600607743361050) (lf 1153061708313116862)) (node (node (lf 2214846491) (lf 139654083887216) (lf 2214846491) (lf 2214846491)) (lf 69823350956087) (lf 12986944728738600517664) (lf 3195163)) (node (lf 26940786663461) (lf 12101532535098593296452) (lf 131407546245323) (lf 3359063)) (node (lf 1369129474381414440) (lf 1744981) (lf 9445818463007429755056) (lf 102264782405656))) (node (node (node (lf 117657945956498) (lf 1736788) (lf 117657945956498) (lf 117657945956498)) (lf 9150449853405299277976) (lf 68725718605901) (lf 141304224555201)) (node (lf 106113677893785) (lf 1144019871287689398) (lf 6913024067) (lf 3244331)) (node (lf 8560118009301034123428) (lf 5436448843) (lf 132507057873069) (lf 3440993)) (node (lf 3691405331) (lf 52232641372183) (lf 8121024600) (lf 116559507521576)))) (node (node (node (node (lf 1417373) (lf 128654940913716) (lf 1417373) (lf 1417373)) (lf 104465886920854) (lf 8120901719) (lf 8523833435)) (node (node (lf 10404368998033204142098) (lf 131956025983066) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860085) (lf 9298167940976408625308) (lf 3482023)) (node (lf 29139809902627) (lf 1613893) (lf 1908841) (lf 3522875)) (node (lf 3288703013) (lf 6376005711) (lf 16175194347) (lf 3482023))) (node (node (node (lf 84672462880915) (lf 138550679928886) (lf 84672462880915) (lf 84672462880915)) (lf 66524279119913) (lf 136903762043033) (lf 2089087)) (node (node (lf 6241361941) (lf 2080894) (lf 6241361941) (lf 6241361941)) (lf 106115557138589) (lf 105784551419033653416149022) (lf 3522835)) (node (lf 11342766243) (lf 12027736550504854511682) (lf 131957033582760) (lf 3162443)) (node (lf 1958065) (lf 15034097868) (lf 13577312604388730732592) (lf 3506557))) (node (node (node (lf 47830433718291) (lf 119859653066816) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297241) (lf 121510733373595) (lf 141304359002337)) (node (lf 2080595991) (lf 69823216672799) (lf 123710025179345) (lf 3178785)) (node (lf 57728185999397) (lf 1663051) (lf 1071986469458493610) (lf 3490135)) (node (lf 12953460905) (lf 12544200349672429731908) (lf 811091) (lf 119856968712216))) (node (node (node (lf 84628054252200188107210760) (lf 136353669906516) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 94905178124558541550665754) (lf 53332555767837) (lf 141303419248833)) (node (lf 105563922071704) (lf 11806208974138999439392) (lf 13060772241828601151522) (lf 3375413)) (node (lf 8560118009301034107016) (lf 6241755205) (lf 139104396091565) (lf 3359079)) (node (lf 11363464596172608782372) (lf 12617996333166656798742) (lf 66527433523256) (lf 1376296))))) (node (node (node (node (node (lf 1335443) (lf 138549740404776) (lf 1335443) (lf 1335443)) (lf 1499191) (lf 122060287959238) (lf 16712016057)) (node (node (lf 6789122479188201341064) (lf 1753174) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015911211163) (lf 105180088500219139439820828) (lf 9482761497348356702400)) (node (lf 2885984291) (lf 9445602264933595480224) (lf 13208364209916567371814) (lf 3522869)) (node (lf 12550774955) (lf 13758980293) (lf 1957999) (lf 3359083))) (node (node (node (lf 18120032286) (lf 102266795671606) (lf 18120032286) (lf 18120032286)) (lf 66524279136309) (lf 8120901717) (lf 2072701)) (node (node (lf 102265051635858) (lf 126458870415456) (lf 102265051635858) (lf 102265051635858)) (lf 68723839311925) (lf 53332690034719) (lf 3195149)) (node (lf 810742502202319010) (lf 1459212463857246274) (lf 66527500754985) (lf 3440961)) (node (lf 11611234469) (lf 7449862223) (lf 16040943847) (lf 3506547))) (node (node (node (lf 29139004497941) (lf 119859250413626) (lf 29139004497941) (lf 29139004497941)) (lf 66524279021593) (lf 1117015867454570708) (lf 1720444884026638398)) (node (node (lf 14832345243) (lf 139653412798566) (lf 14832345243) (lf 14832345243)) (lf 9298010295745849426076) (lf 123160269373654) (lf 3211543)) (node (lf 127005875314855) (lf 5436399685) (lf 59930565173323) (lf 3178833)) (node (lf 1958055) (lf 5704933443) (lf 141303419314385) (lf 3441023))) (node (node (node (lf 10256632915856673923090) (lf 131954281152576) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 136901614280873) (lf 120960977551514) (lf 141304358904033)) (node (lf 1318945) (lf 12953575607) (lf 9445746397716005191888) (lf 3227943)) (node (lf 89464347826477860678565896) (lf 12175328513094859710530) (lf 68726792478797) (lf 3490139)) (node (lf 132504104607913) (lf 14832836821) (lf 2040021) (lf 131951596797976)))) (node (node (node (node (lf 2751668233) (lf 105565196386356) (lf 2751668233) (lf 2751668233)) (lf 11437260579666835947542) (lf 1777753) (lf 141303956054201)) (node (node (lf 7969822190145161576584) (lf 136353804124246) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366643761306) (lf 123709890977949) (lf 3219847)) (node (lf 6644097059) (lf 5033730115) (lf 131407277777095) (lf 3473719)) (node (lf 15771984035) (lf 14832771277) (lf 69826572574823) (lf 3309933))) (node (node (node (lf 5570207763) (lf 119858981978166) (lf 5570207763) (lf 5570207763)) (lf 31339772715033) (lf 6510288921) (lf 14020088513050138345532)) (node (node (lf 1946378261) (lf 138553498501216) (lf 1946378261) (lf 1946378261)) (lf 106115557187765) (lf 69825498701855) (lf 3326221)) (node (lf 98967590600869) (lf 116561924366530) (lf 7584161833) (lf 3227973)) (node (lf 12684992677) (lf 62128917192783) (lf 62129856946281) (lf 3187075))) (node (node (node (lf 10182836931263069331474) (lf 128655343566906) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 101717107974297) (lf 51133398278171) (lf 140754603065566)) (node (node (lf 12684861589) (lf 139653681234026) (lf 12684861589) (lf 12684861589)) (lf 35738356244511) (lf 53332690051153) (lf 3490073)) (node (lf 15503646887) (lf 5973352519) (lf 61030076604459) (lf 3424597)) (node (lf 62125695672361) (lf 5839151123) (lf 8892402629997261095088) (lf 92369177608216))) (node (node (node (lf 118209782161559) (lf 117661971955796) (lf 118209782161559) (lf 118209782161559)) (lf 136902151184537) (lf 68725987057755) (lf 141304224751809)) (node (lf 53330676293657) (lf 140200551866551) (lf 9445746397715736690848) (lf 3457321)) (node (lf 128104984289445) (lf 119860459299010) (lf 13429734148749316948012) (lf 3342687)) (node (lf 3557187603) (lf 990910679573102740) (lf 1745077) (lf 98967321215016)))) (node (node (node (node (lf 630813) (lf 123157382692916) (lf 630813) (lf 630813)) (lf 104465954168982) (lf 48934106603545) (lf 8389615707)) (node (node (lf 50031738740763) (lf 1785946) (lf 50031738740763) (lf 50031738740763)) (lf 68723839311931) (lf 139103322218701) (lf 3350935)) (node (lf 11476967587) (lf 13624713411) (lf 127558852591782) (lf 3359035)) (node (lf 1417261) (lf 15906611405) (lf 13503521126143666995278) (lf 3375473))) (node (node (node (lf 10134659219) (lf 128655075131446) (lf 10134659219) (lf 10134659219)) (lf 35737953542169) (lf 119311441764505) (lf 141304224653533)) (node (node (lf 4093911069) (lf 1966192) (lf 4093911069) (lf 4093911069)) (lf 103916399665325) (lf 69825364451359) (lf 3260687)) (node (lf 56628540137507) (lf 5839118407) (lf 136904835915945) (lf 3424585)) (node (lf 1450155) (lf 7584096337) (lf 13577312605488510992432) (lf 3416479))) (node (node (node (lf 954862087519248530) (lf 139650460008506) (lf 954862087519248530) (lf 954862087519248530)) (lf 136902151184567) (lf 104576584825607806998102042) (lf 140203706269886)) (node (node (lf 2214846487) (lf 138555109113976) (lf 2214846487) (lf 2214846487)) (lf 69823350956063) (lf 12986944728738600452128) (lf 3244315)) (node (lf 31339370061861) (lf 12101532535097922191368) (lf 130307900137643) (lf 3408215)) (node (lf 1369155863667154988) (lf 48933972369429) (lf 1007715) (lf 105563317338136))) (node (node (node (lf 117659959222418) (lf 126458065109076) (lf 117659959222418) (lf 117659959222418)) (lf 1531963) (lf 68725718605853) (lf 141303956250849)) (node (lf 123705863938201) (lf 1581121) (lf 6913024035) (lf 3260715)) (node (lf 8560081976655523119240) (lf 7315497035) (lf 139104127639757) (lf 3490145)) (node (lf 3959840803) (lf 12617996333166656897094) (lf 8121024568) (lf 117659019165736)))) (node (node (node (node (lf 1679517) (lf 131953475846196) (lf 1679517) (lf 1679517)) (lf 1515577) (lf 5973401625) (lf 8523833403)) (node (node (lf 10404369013426501156891) (lf 136354072559706) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723570860077) (lf 1826911) (lf 3514795)) (node (lf 29140078370853) (lf 5167947843) (lf 66528037642343) (lf 3277119)) (node (lf 7315267629) (lf 7449747535) (lf 140203907735783) (lf 3359091))) (node (node (node (lf 1220629) (lf 139650191573046) (lf 1220629) (lf 1220629)) (lf 66524279119897) (lf 136904298930389) (lf 69826438225983)) (node (node (lf 85837127663781805736280084) (lf 128658296356966) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139101174472877) (lf 123710025195735) (lf 3178773)) (node (lf 100616656707747) (lf 127008023044291) (lf 136355080093864) (lf 3195211)) (node (lf 1400999) (lf 16107839692) (lf 141303419363561) (lf 3539325))) (node (node (node (lf 47830836387863) (lf 123158187999296) (lf 47830836387863) (lf 47830836387863)) (lf 106115288703145) (lf 122610245001371) (lf 141304359002305)) (node (lf 4228112411) (lf 11732417495893935570974) (lf 123710025113761) (lf 3277089)) (node (lf 57728186064937) (lf 50032947060803) (lf 129758144315562) (lf 3539287)) (node (lf 16174686377) (lf 12544200349672429731860) (lf 811059) (lf 123155503644696))) (node (node (node (lf 84628054252200188107194376) (lf 138552693194836) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 94905178124558541550600218) (lf 68725987057741) (lf 9482770506747171700960)) (node (lf 123156108116120) (lf 141300197728417) (lf 1892455) (lf 3391797)) (node (lf 1400875) (lf 7315497029) (lf 1135039063399416012) (lf 3408231)) (node (lf 11363464596172608782356) (lf 12617996332616565440534) (lf 17249018089) (lf 126455112319016))))) (node (node (node (node (node (lf 1597587) (lf 139649252048936) (lf 1597587) (lf 1597587)) (lf 34638441930791) (lf 122060287959190) (lf 16711884985)) (node (node (lf 7969714099905612644488) (lf 126458199326806) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104466222637226) (lf 105181121531399715726917660) (lf 3162371)) (node (lf 6644080675) (lf 9445602264933327044768) (lf 13208337187768711561254) (lf 3359031)) (node (lf 15772000427) (lf 14832738507) (lf 62129856929895) (lf 3391851))) (node (node (node (lf 1543675923) (lf 105565330604086) (lf 1543675923) (lf 1543675923)) (lf 35737953558569) (lf 5973385241) (lf 1711436586065690716)) (node (node (lf 119857237680274) (lf 128657893703776) (lf 119857237680274) (lf 119857237680274)) (lf 68723839311917) (lf 69825498701911) (lf 3244301)) (node (lf 94569275629730) (lf 117111747289283) (lf 7047274537) (lf 3473729)) (node (lf 12684992683) (lf 1712209) (lf 17114718443) (lf 3539315))) (node (node (node (lf 46731190542357) (lf 123157785346106) (lf 46731190542357) (lf 46731190542357)) (lf 94300641436780481776779288) (lf 1117015867454570648) (lf 141304358887615)) (node (node (lf 10805813397) (lf 131957099724906) (lf 10805813397) (lf 10805813397)) (lf 9298023808193998979228) (lf 139653010940118) (lf 3277079)) (node (lf 12282290339) (lf 5973270597) (lf 59930565173291) (lf 3342673)) (node (lf 1958079) (lf 5704933395) (lf 141303419314353) (lf 3473791))) (node (node (node (lf 10256777031044749778962) (lf 136352327729216) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 136901614280857) (lf 122060489179290) (lf 141304358904001)) (node (lf 53330676293663) (lf 140200686117047) (lf 8302034753247350751392) (lf 3309863)) (node (lf 92919941079177) (lf 120410282221763) (lf 68726792478765) (lf 3277149)) (node (lf 3691421747) (lf 14564368581) (lf 2039989) (lf 136349643374616)))) (node (node (node (node (lf 1245321) (lf 116560312827956) (lf 1245321) (lf 1245321)) (lf 11437233557518980268054) (lf 53332287348821) (lf 1153058409375531192)) (node (node (lf 7969822190145161560200) (lf 138552827412566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104466155389082) (lf 121510733455565) (lf 3227907)) (node (lf 3422904355) (lf 6644342851) (lf 128108608413863) (lf 3506487)) (node (lf 15772115115) (lf 15906513101) (lf 69826572574799) (lf 3342701))) (node (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (lf 66524279136297) (lf 66526963769369) (lf 1711436585126035516)) (node (node (lf 4093878299) (lf 139653010145376) (lf 4093878299) (lf 4093878299)) (lf 106115557187757) (lf 52232909938767) (lf 3162383)) (node (lf 1368103) (lf 14228750533) (lf 8121032745) (lf 3227975)) (node (lf 15906218149) (lf 6510223437) (lf 62129856946225) (lf 3219847))) (node (node (node (lf 10182981046451145187346) (lf 131953878499386) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 136901614297269) (lf 104576584825608357357961290) (lf 140754603065534)) (node (node (lf 14832345237) (lf 136355548954736) (lf 14832345237) (lf 14832345237)) (lf 69823350956091) (lf 53332690018385) (lf 3522841)) (node (lf 1035927981128999074) (lf 7047094343) (lf 109412288176133265261609034) (lf 3490133)) (node (lf 62126769446957) (lf 6107586627) (lf 9445818464107209818288) (lf 98966247473176))) (node (node (node (lf 118209782145171) (lf 119860995244116) (lf 118209782145171) (lf 118209782145171)) (lf 136901614182553) (lf 53332555816989) (lf 141304224686305)) (node (lf 10625612834976808796184) (lf 17114325179) (lf 9445746396616225063072) (lf 3162411)) (node (lf 128104984289417) (lf 128656552321218) (lf 139104396091627) (lf 3375457)) (node (lf 3959873587) (lf 1761367) (lf 138555109834932) (lf 100066832859176)))) (node (node (node (node (lf 630829) (lf 1474612) (lf 630829) (lf 630829)) (lf 101167352037526) (lf 6510288983) (lf 8389615675)) (node (node (lf 50031738707987) (lf 126458467762266) (lf 50031738707987) (lf 50031738707987)) (lf 33539064504365) (lf 139103322218653) (lf 3416479)) (node (lf 93469629776035) (lf 13624729795) (lf 1071984270166769830) (lf 3391803)) (node (lf 3020251173) (lf 8707854109071898132676) (lf 132507192090855) (lf 3408241))) (node (node (node (lf 10403094675) (lf 131953610063926) (lf 10403094675) (lf 10403094675)) (lf 66524816023605) (lf 136904298930391) (lf 16980484317)) (node (node (lf 6241394717) (lf 2031736) (lf 6241394717) (lf 6241394717)) (lf 103916399665309) (lf 69825364418639) (lf 3293455)) (node (lf 1324087979945549858) (lf 6912925767) (lf 136905372803241) (lf 3457353)) (node (lf 1450151) (lf 12396716473473078771788) (lf 13577312605488510795824) (lf 3441021))) (node (node (node (lf 954862087519273109) (lf 116561118134336) (lf 954862087519273109) (lf 954862087519273109)) (lf 101717107875993) (lf 122610379350219) (lf 141304359002361)) (node (node (lf 4228128799) (lf 139654620758136) (lf 4228128799) (lf 4228128799)) (lf 69823216705591) (lf 12986944728738332016672) (lf 3277083)) (node (lf 57727649128485) (lf 12101532535098593296392) (lf 130857723322570) (lf 3424599)) (node (lf 12953460909) (lf 51132995624981) (lf 1007699) (lf 116558433779736))) (node (node (node (lf 1253401) (lf 128657088397396) (lf 1253401) (lf 1253401)) (lf 34638710399019) (lf 53332555767885) (lf 141303956250817)) (node (lf 123708011454621) (lf 11806208975238779568176) (lf 7181459523) (lf 3309867)) (node (lf 8560118005452542083208) (lf 5436448837) (lf 139104127639725) (lf 3514795)) (node (lf 3959840787) (lf 12617996333166656897046) (lf 8120893496) (lf 119858042454056)))) (node (node (node (node (lf 1679533) (lf 136351522422836) (lf 1679533) (lf 1679533)) (lf 35737953558581) (lf 6510288981) (lf 8255266907)) (node (node (lf 120407060603027) (lf 138553095848026) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860061) (lf 53332690034775) (lf 3547567)) (node (lf 1315075283132653602) (lf 5704818755) (lf 7584161895) (lf 3350935)) (node (lf 4094009381) (lf 7449731147) (lf 16175194343) (lf 3391859))) (node (node (node (lf 29138736029715) (lf 105565599039546) (lf 29138736029715) (lf 29138736029715)) (lf 35737953443865) (lf 123709622493337) (lf 1720444884832075870)) (node (node (lf 10805813403) (lf 131956831289446) (lf 10805813403) (lf 10805813403)) (lf 139101174472861) (lf 140202833862875) (lf 3195157)) (node (lf 127004935774371) (lf 14362927298) (lf 136355549880488) (lf 3260747)) (node (lf 1564843) (lf 16107962577) (lf 132507192074449) (lf 3359103))) (node (node (node (lf 47832447000599) (lf 1572928) (lf 47832447000599) (lf 47832447000599)) (lf 106115288703129) (lf 122060556427466) (lf 141304358969585)) (node (lf 6375596059) (lf 106115691405495) (lf 141302345474265) (lf 3178789)) (node (lf 89464347826477860678582308) (lf 58829040083011) (lf 130857655943338) (lf 3359067)) (node (lf 16174817457) (lf 12544182333624451366932) (lf 679987) (lf 1245208))) (node (node (node (lf 101715094462613) (lf 139652204838996) (lf 101715094462613) (lf 101715094462613)) (lf 94905178115550791936065562) (lf 68725987057693) (lf 9482770506747171700928)) (node (lf 123158188531868) (lf 7121298999747529801888) (lf 61029808365639) (lf 3424565)) (node (lf 32438613270563) (lf 7315628109) (lf 1135039063399415980) (lf 3424615)) (node (lf 11363446580124630417428) (lf 122610110881991) (lf 17249018073) (lf 128654135607336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ec446840f1155 0x1084209888291b7 0x21b420c887091bb 0x228a46dc8db11ba) (w 0x22d246ec8850832 0x237e45b88b10a3a 0x2386112822b1019 0x238441382371011)) (q (w 0x239620d882a91c7 0x239e43a851d10f1 0x23a641382410fdd 0x17ca475c237104d) (w 0x14742fa48ed8a3a 0x1474115886491df 0x1eda478c5f30bee 0x1ac401246998d32))) (q (q (w 0x1a2c3d786b091e7 0x4d447ac003004a 0x23e6152862891ef 0xa2247dc2d70c81) (w 0x15d401048fd855a 0x1f0438345758aee 0x1d143d686868aef 0x1eb435147458006)) (q (w 0x23fe00180190d0e 0xa480c36b0ab9 0x161c28249038d0e 0x6434686a4920b) (w 0x82352c6b10d1b 0x70c08b490786d2 0x6c41c480209213 0x1d22485c5590abe)))) (q (q (q (w 0x1bf40fe490d8d42 0x24343a946978d2e 0x244602f820c921f 0x1e02489c0a308c1) (w 0x1c3638687818f36 0x2456031806111ed 0x119248bc6590c99 0xbbc32a49198712)) (q (w 0x247632f864c9237 0x1e163d887c10f09 0x145248fc5970abd 0x82490c13f0a6a) (w 0xa6c0fd42b98572 0x1e4437a492383d2 0xce41fa46f58dae 0x1cba257c3c9095e))) (q (q (w 0x1f12397c6b30f52 0x1ce2492c7570f56 0x1a8438a47398d3a 0x1b92493c2790e2b) (w 0x11b431546e58f52 0x24ae261840a9253 0x1cc4496c7c10f7d 0x24c63da874a925f)) (q (w 0x1d3c499c7770e05 0x1a7634e874e926b 0x1c1249bc2bd0041 0x122423047058d3e) (w 0x24ee0f283089273 0x23f249ec49d080d 0x1ed43d948fd85c6 0x24fe2ce864e8f67))))) (q (q (q (q (w 0x178437d87c10f39 0x1a6e34d86ec9283 0xf7a376c2950c55 0x79418349438782) (w 0x251e2c7863e928b 0x25261fa83a30c7d 0x1ac4369c7af0da5 0x1902358c0250136)) (q (w 0x1b421d2c643074a 0x1f0439046d18f5a 0x164428547078e0e 0x1b363bb86cc9297) (w 0x101a2bdc57b0041 0x1ed437e494d897a 0x25461ce863e929f 0x1efa4a9c94f0e45))) (q (q (w 0x253c364490d921a 0x255e496876e92ab 0x144a4acc4a70c85 0xb7c10a495b828a) (w 0x257e34c874c92bb 0x15ea34cc6990dfd 0x1a6431545798af2 0x1bae3d586ea8af7)) (q (w 0xa3a2c9c5930c7d 0x1ed43b849618146 0x1f04398474b8e96 0xa6c13d47318ef6) (w 0x9434a86b892c7 0x1ae612e893a8d2b 0x140a49dc39b12a1 0x1e4438e4951866e)))) (q (q (q (w 0xb7601282dd0d6a 0xfd238ec7c10ea5 0x1eac3ab490f921e 0x259e49283f492cb) (w 0x1ba24b4c2d30c85 0x166448e46e98f6a 0x25b649687b092d7 0x4bc10b496f8c4e)) (q (w 0x25ce169864092e3 0x1cda4bac3310a31 0x4f410b47378f36 0x25e611585f692ef) (w 0x17da4bdc61b12d1 0x10d4204497d846e 0x1ba637486fc92ff 0x194237ec0f90119))) (q (q (w 0x3403e498185ce 0x167c2e849838472 0x22d429687fa930b 0x26261c8832c930f) (w 0x228c4c5c4371109 0x263e2cf8510931b 0x19344c8c1c70ca1 0x265612882129327)) (q (w 0x167c4cbc1490a25 0x24de15f89369333 0xb06161801b0581 0xb0e18a83850659) (w 0x1e4a39dc7ad0e75 0x942ca86b70ed6 0x1e4e02481fc8b2b 0xfd24cdc2a50c55)))))) (q (q (q (q (q (w 0x1a24481499d866e 0x240e20685f28d13 0xf044cfc04907b9 0x268e11e85f69343) (w 0x7ea351c6a30031 0x269611b81e90526 0x250a4d3c29305f1 0x1140fe49438092)) (q (w 0x1a9635280249353 0x1e2345c7af0d15 0x8321a5c3f90696 0x26b602f89ab8596) (w 0x141a4d7c5910a09 0xed42dd49b1866e 0x26d61da85b29367 0x140a4dbc4a70c7d))) (q (q (w 0x1a7c39449b98b22 0x1ca63e582f90d3f 0x117a4ddc36f08cd 0xf041ee49bd86de) (w 0x27062c4863e937f 0xf6a4e1c71d0df5 0x270c0fe49c58782 0x271e02f83f69387)) (q (w 0x134a4e4c52f0bf1 0x1a863a986a10ede 0x17da3a9c90f137d 0x1ed43cf490f8486) (w 0x1ddc38749cb8eaa 0x10a42fc49cd8eb6 0x1dfe3d5877e939f 0x1eac38549d18f8a)))) (q (q (q (w 0x274e10587c50e17 0x107c4eac3b509a1 0x2766099850493af 0x23b24edc04903fd) (w 0x1cbc01249dd8842 0x270630c89c08e5f 0x243a4efc4210be5 0x1614327490f885e)) (q (w 0x278e0f381fa93c3 0x140a4f2c5290be5 0x1dc24f3c58709e2 0x134c31589e98f66) (w 0x27b64b6863e93d7 0x25b431549ef8c4e 0x1e563e0879493e3 0x1c743b747bf8f7e))) (q (q (w 0x1bb630b86ec8edf 0x27ce30b829b0c55 0x27d600380a31375 0x27de30985630c4d) (w 0x173a3bac7770ee9 0xd3c26849f98b0a 0x1ace3598024869f 0x245610689150415)) (q (w 0x18fa4e6c9cd0419 0x163419b89fb92ce 0x27fe167864093fb 0x1d3e3a7893303f9) (w 0x24ce19b83b506a5 0x18fa3ccc79b0f31 0x105c4ea4a0193a2 0x280e3cc872693ab))))) (q (q (q (q (w 0x140c502c7810eb1 0x282619b8a0787ea 0x1c19e80710815 0x283630c86409417) (w 0x26ee00380391375 0x1c42507c7810a05 0x1c2c10647118e56 0x1eac39a4a118f6e)) (q (w 0x266c10f8a108e6b 0x283c3e34a1183ce 0x1b2e3d586ca941f 0x19321f9c3f306ad) (w 0x1eac3a64a138b46 0x189c4af83da8e9b 0x285e0e885ba942b 0x26da50cc6110c4d))) (q (q (w 0xd403a49b78c22 0x7ea01ac08d011e 0x1e443634a1b83d2 0x287601280650d6a) (w 0x195432682e30d09 0x17844e583f4943f 0x288618a836e9397 0x2092357c7ad0d5d)) (q (w 0x193a511c1e903ce 0x289e2d08a2585de 0xd1e1a3834509a1 0x82a3cfc79f0bc1) (w 0x89c0f78a298596 0x28b61c783ba9457 0x28be426829510c5 0x16ca518c40f1389)))) (q (q (q (w 0xed42c3851f0ac6 0x125424b80209467 0x17745078640892b 0x10741fc44978bb2) (w 0x12e43214a0f80be 0x2d42694a3585b6 0x1edc3b9847f0c56 0x28e629185f2946f)) (q (w 0x209a4e6c9cd141d 0x23ec3208a3b859e 0x7bc16b827a947b 0x29060a28994947f) (w 0x15fa521c1450425 0x242a2bec57d003e 0x15fe14782870186 0x18a4485c7b30f2d))) (q (q (w 0xf244374a458b6a 0x16cc3ca877a948f 0x1e5605f80fc8ef7 0xa1a524c4c30ca9) (w 0x164431f4a4b8322 0x4d427a8504949b 0x185423686268a0b 0x1efe3df85b4949f)) (q (w 0x152528c1150255 0xfda529c0370182 0xa1a3abc7ab0eae 0x1ea43964a55831e) (w 0x1a2e34580028e5b 0x27da52bc6110c51 0x32c0104a5992da 0x29763d9875494b7))))))) (q (q (q (q (q (q (w 0xe3e2e5838f0ba1 0x21ba271c4e30ba5 0x158c3144a5f88da 0x1aaa531c61314c3) (w 0x7f2355c0190ed6 0xaac0fe4a658176 0x12b43214045808a 0x18aa16dc2db14cf)) (q (w 0xc92534c47f0556 0xc961ab83590616 0x92535c4c10ca1 0x15cc01046af8d5e) (w 0x6140e44a6d8ae2 0x29c605f830294df 0x1bfa3c3c7b50f0d 0x24b44e046ff8f56))) (q (q (w 0x1e263cd878894e7 0x244226bc95709ad 0x3cc18449578446 0x29d600f82c681e7) (w 0xbe253bc0d10936 0x1b7a53cc0ed046a 0xc08f86870f5a 0x2882343c4f309ea)) (q (w 0x69452846df870a 0x294630888f89443 0x25f247dc61d11f5 0x13c44a54a7b8832) (w 0x273e11e89ce9297 0xa53ec41b1471 0x1a44001468f8d1e 0xe34980028d23)))) (q (q (q (w 0x62349c6a90031 0x1ab400c46a78d4e 0x1aa635a80248033 0xca012c6b70049) (w 0x1b6405e40338d76 0xe063a18380817b 0x178227dc77909f5 0x1e742f046ad8f46)) (q (w 0x1ade3d085e08d6b 0x178235dc7a50bc1 0x1e6c1c045e18f4e 0x1b663bb875a8703) (w 0x2f23a1c7770ec9 0x1cac36740bd8eee 0x1c6e395871a8d9f 0x1d7a019c72b0065))) (q (q (w 0x1f0435a472b8f82 0x1c5e3da87168d6b 0x1e7a3adc7b50ec1 0x1eac35b475f8f6a) (w 0x1bbe3d686ee8d6f 0x1bc235fc7af0d7d 0x1ebc39e46f18f5e 0x1d863d7878a8e7b)) (q (w 0x1b0227dc7af09f5 0x1ea437046c18f52 0x1a3e3d4868e8dc3 0x1a4239fc7910e7d) (w 0x1e4434946918f22 0x1aa63c886a88d27 0x92001c76b0005 0x1c7c00c40258ed6))))) (q (q (q (q (w 0x1c1e38382f68033 0xb2c11381330416 0x694092471f83de 0x3b411f82fa824b) (w 0x155c0d4855e847f 0x1dae1b583188ecb 0x1dde165822705ed 0x115c24987650041)) (q (w 0x20c412d87de88af 0x1e2e29585f48ef3 0x160a092c1150249 0x2923b2c5570eca) (w 0x27cc40b4791803a 0x185430b88448f37 0x1e7e03782148f3b 0x225222bc48f08ad))) (q (q (w 0x10bc3ef47a188da 0x158c45947a39146 0x22ac21687e68f4b 0x184442a47a38f46) (w 0x17042ab47a78c2e 0xb5c32147a98b7a 0x1e963d288b48f57 0x1eb641f89691049)) (q (w 0x1eac41b89c11069 0x190c3d58a3a8f5f 0xb3c16b88268f6b 0x1eb63da87ac8f83) (w 0x26ba3dac0710811 0x184c42649af89e2 0x52428c4a3b8c2e 0x7040e2811694ff)))) (q (q (q (w 0x8c411787cc9503 0x1fbc12287d09507 0xeb43524a839506 0x6442bf43ad8766) (w 0xb2c14a82f68767 0x22ac236889c950b 0x2a260f7820a950f 0x22bc448849f1141)) (q (w 0x128c25388809517 0x224c2588882951b 0x1eb2545ca8b151a 0x186c4224a8d8c3a) (w 0x8943f74a8f8c3a 0x8ec4044a918fda 0x217a548ca91045e 0x8ec4064a93859e))) (q (q (w 0x8dc3f64a958fe2 0x205a54aca950482 0x23ca54bc7fb0476 0x1b6c0774a998da6) (w 0x228c24f88849537 0x1cfc36e4a9d912a 0x22e239fc0ef06ca 0x2a6404c4a9f8bc6)) (q (w 0x2a861a283da9533 0x221238fc1d10e3d 0x2a964518aa3881e 0x2a842684aa790e6) (w 0x2aae3ba8aa987ea 0x852556c09711fd 0xb643524aaf80b2 0x2ace2f488b89563)))))) (q (q (q (q (q (w 0x26c02786c10da9 0xbe4055802901a6 0x2ad60fe827b14f2 0x2ade0e8823305ed) (w 0x2ae60f782270415 0x2aaa55dc69f0f95 0x1f143e4874d12ca 0x1a8a555c40f0782)) (q (w 0x231a39dc3650e76 0x25447a4abd876a 0x26ba04ac3d1079e 0x40c09c4abf8266) (w 0x7ea0b1c16502c6 0x852560c297023a 0x74417b4ac380da 0x2b1e11d85f6958b))) (q (q (w 0x13621d7c3af09a1 0xf3c3af4ac981de 0x1b42034acb89ee 0x2252567c435159b) (w 0x16242d94ad18946 0x9042fa4ad3876a 0xf461e8868e95ab 0x13424cfc423133d)) (q (w 0x1a2256bc3b5085a 0x22da56cc3c5078e 0x17da56dc8b90bc6 0x8ec4398add8842) (w 0x7a45604adf8ff6 0x11ec23b868c9583 0x2acc56f8ada88ef 0x2b7e38d87ca9567)))) (q (q (q (w 0x23d2559cab31145 0x2acc40b4ae189ea 0xb3c1498ab49567 0x1c5c3e286ff03d2) (w 0x2ad63e5869f0f86 0x1352571c23b116d 0x17a44394ae581de 0xd66006835895cf)) (q (w 0x60c13f80290135 0x9ea574c6d30de2 0x22e2575c1fd015a 0x1b8408f4ae795ce) (w 0xa6402581fc95db 0xf041fb4aef83d2 0x29e44a981fc95e3 0x13dc35b4a798092))) (q (q (w 0x55c2db4af3878a 0x9543e841578b66 0x16244594af584da 0x1bd40c14af7916a) (w 0x24ec26846f58136 0x2bee2fb88b695f3 0xc861e2832107b5 0x236a57ec09108c1)) (q (w 0x20f257fc3d31586 0x2242580c86b0596 0xa4c53c4b038782 0x2c16172821494f3) (w 0x2c261368b0780da 0x83432180591279 0x287249ec7090f86 0xf1c3454a1d85b2))))) (q (q (q (q (w 0xc8434543c5878a 0xc8635788f30d46 0xc8457cc4ab15f1 0x219c1298afe9617) (w 0x2b7441c87e71616 0x7f408d80430092 0xa6c50d8aef1582 0xb5c16c82c903d2)) (q (w 0x1edc37f874d059e 0x1eec3ba87b1125a 0x223256ec47913e6 0x2c3616484a71586) (w 0x1b6c16280a901dd 0xc0c18386af0356 0x18fc26880e5073a 0x2bfc58680a989a6))) (q (q (w 0x8e443388390fce 0x1dd456e821d0476 0x27cc3d887bb125a 0xb24312827508f2) (w 0xe7616782d705b2 0x8ec56ec4250bed 0x1fd21cec39d1156 0x2a42538aff9586)) (q (w 0x17dc4d1821d0f9a 0x1ec43dd892d0eea 0x1fc423c842113e6 0xe743fc88030fde) (w 0xb64164862504ea 0x20c21cec2cf05ae 0x2c3657a8885160e 0x103c587c7df10be)))) (q (q (q (w 0x46c02180491616 0x286c5778ac103fa 0xb5c16c81e90536 0x1edc37f874d059e) (w 0x1eec3ba87b1125a 0x2aa2585c47913e6 0xb5c58684a70782 0x1dd43db89650e9a)) (q (w 0x11e44f987df0f76 0x1f7a554cb0b0472 0x2aa42078b11961a 0x217c585823905ae) (w 0x164a554c7fb059e 0x25224b3c4b712ce 0x1e043564949896e 0xe7455488a29617))) (q (q (w 0xe7613a8ab30f4e 0x2aa61e3804307b9 0x8041ee811b0789 0x7f4021809a9627) (w 0x2b3258ac1e915de 0x12c1004b178876 0xf7408283c49633 0x1b5c04d804b0402)) (q (w 0x112455486a911e6 0x9ec3db86ff0e9a 0xa6c0f4871504f2 0x24b432184ab095a) (w 0x2c6e23c89f30f62 0x2c6a58ecb1710b1 0x2c5413d4b1b883e 0x1edc3d886ff0e2a)))))))) (q (q (q (q (q (q (q (w 0x249c37d4b1f83d2 0x1a8c493cac10332 0x27cc31484810906 0x1aa435786d7163e) (w 0x1a8a58fc1e90536 0x9ec2408b150da2 0x1c5c5778ac113e6 0x1f143e186ff0f66)) (q (w 0x7a414d8b1f074a 0x26c0218200962b 0x152c0c18013023a 0x1c5413d82790222) (w 0x1edc3d886ff0d6e 0x2c6c4514b2183d2 0x2acc13a87a7073a 0x1b5c04d439d9176))) (q (q (w 0x2b040fe86930052 0x46c47f4b1b83d2 0x2c9650d8ac11647 0x2bee57d842b116d) (w 0xa435b854b04fd 0x1b0c574804f005a 0x21b2593c6a911e6 0x2ca641487d7162e)) (q (w 0x2cae355878d0ad9 0x21ca596c5470305 0x13dc2a74b2f8bca 0x1a34574835f0aca) (w 0x18f435988f30d1e 0xb640f4829b0956 0x2cc65978afa86bf 0x12742538acf1119)))) (q (q (q (w 0x2cd60de85589667 0x2cc259bc11d0401 0x13a571c39d15c6 0x1aa459386c30002) (w 0x9c1e683f6964f 0xe745978ae2879b 0x106620c8afe873b 0x1fc43e682530bee)) (q (w 0x2b8c21785f695c7 0xebe23e83ae885f 0x249a1cec39d0ff5 0x11f4352892783d2) (w 0x12b414d89f30c52 0xfc3584ae38956 0x1bfc38a81fd04f6 0xa6c57187b70f62))) (q (q (w 0x1ac625584ad03d2 0x2bfe53486990089 0x1ecc3eb843b1279 0x129c57186b110da) (w 0x2c6a571c44903d2 0x27cc13d80db08fa 0x1c2c3d98717041a 0x190c3e287c30dfe)) (q (w 0x11240f4829b15c6 0x1bfc38a8aea95c7 0xa6c53487b70f62 0x2ccc3f34aeb83d2) (w 0x22da598c5e51072 0x17944014b338bca 0x2cee57686a69673 0x2b040ce86e902c9))))) (q (q (q (q (w 0x1a4c3b34165823a 0x255403e46e9890a 0x1ba405b80bb008a 0x27cc314837f02ca) (w 0x1c6203ec1e90536 0x2ec13d81fd0dfe 0xdfc49386e90162 0x7a414d89f30c52)) (q (w 0xe761ce88a282cb 0x26a493c0dd1635 0x23d206dc0db005e 0x1b6a4aac39f0622) (w 0x135436dc0ef0d5e 0x1524188873b06e6 0x18fc22786b7073e 0x12444a84a30786))) (q (q (w 0x1dd45778ac103fa 0x1eec37f872b125a 0x11e44f987b70f62 0xb3c16c81e90536) (w 0x25b4321473b90e6 0x128c59ec9f31637 0x12b458f4b3f88da 0x1ec44968643074a)) (q (w 0x2cfc437847913e6 0x10ac2fb473b8e76 0x1abc0598a9a9683 0x2d0e57c84d31537) (w 0x1e9c39d85e515f5 0x228c1ce82751566 0x10be21787f88e77 0x1adc227810712a9)))) (q (q (q (w 0x1fca4aac3c30086 0x10bc40189550bca 0x24b450d81fd0c7e 0x1ec43f786ff0e56) (w 0xb6416b82cf0f6e 0x128c59f89f30592 0x1cec3fc87f708da 0x2acc14d82750f4e)) (q (w 0x1352217c39d03d2 0x1b741b280ef06e6 0x24c34a86a90e82 0x18fc1cf85490622) (w 0x24b43ba844f08a2 0x1ec43dd86b70e56 0xf0c25189f30f6e 0x7a443d889d150e))) (q (q (w 0x11e452f40ef85b2 0x127458b8a8a86e7 0x103c56188808e77 0x216c3ed873b0152) (w 0x1cfa3a0c86f105a 0xf6c26984d106ee 0x1f7c56188308e7f 0x24c39f840f110a)) (q (w 0x11441cf85490622 0x7a41e186b7089e 0x128c3a682d90592 0x1b420b886c8e7f) (w 0x215c3eb80a9042a 0x128c31f873f1052 0x1cac49687750e82 0x27cc3db87b10f76)))))) (q (q (q (q (q (w 0x1e9c31280ef06e6 0x3be16c82c904ea 0x2a456184171119 0x1ec43dd892d0eea) (w 0x20e443387e713e6 0x9d43d38625150e 0x3bc59882d90592 0x8ec11c8ab3073a)) (q (w 0x10bc10e82330442 0xe7455980ef0bca 0x8cc11d8221043a 0x3be451842f0472) (w 0x2cf239fc96d13e5 0x1f6c2f2873b06e6 0x1e9c59f882d113a 0x11c439f474184ea))) (q (q (w 0x179439d88710c86 0x224c41788ab0fba 0x8ec11c80ef0e82 0x9d455987a70442) (w 0x91a077c42f073a 0xe7c21086af0e26 0xf0c4cf844f0152 0x91e251863f043a)) (q (w 0x8f43e684190151 0x1fe43fb84a3043a 0x91c3f98b390fe2 0x1d34395892d0eea) (w 0x1ec43dd87ef0fe2 0xb6416b82cf0f6e 0x11b459f89f30592 0x10bc07787f90fee)))) (q (q (q (w 0x9d455987a70c4a 0xd7422740a9873a 0x2a605488ba81df 0x91e14a80ed05f1) (w 0x205a1aec3830775 0xe8c1ab40a98152 0xb6447943839276 0x18a40cc8278873b)) (q (w 0xeb45644419853a 0x10be18b800a8843 0x17da389c17d0ab1 0x7a453c473b952a) (w 0x7a414c89a88e7f 0x1f6e37881828e83 0xdfc34649a991e6 0x7a414c8a6494bf))) (q (q (w 0x29e604f800a94cb 0x84a543c7170e45 0x16403c4ab3828e 0x2bee0a685189593) (w 0x2b92598c36b0015 0x4bc4ba43ad875a 0x11bc049845092eb 0x2b9619e800a88df)) (q (w 0x2d0459cc23b0ff5 0x2cda59ec8b71146 0x119214bc1e9052e 0xb3c3214b37814a) (w 0x2ade1498ab69683 0x2b043464b45859e 0xeb25a3c2390e82 0x23cc35484770dba))))) (q (q (q (q (w 0x162457488f2875b 0x2b408d80df0946 0x9ec3218641074a 0x24b40fe8a1b1582) (w 0x1c8c39086ff0e2e 0x8cc0e882f70e4a 0x22d442f82cf0526 0x18740f4866d0cd6)) (q (w 0x19ae1e083f488ef 0x2cf405484771171 0x8d439f44778ff6 0x22d42c688b08cdb) (w 0x2d2608d81828e7f 0x2ac1008b4b84fe 0x2ae00981e90166 0x27ca5a6c6ab0ded))) (q (q (w 0x27a42684b4f88da 0x15ac5584b5193e6 0x2d561da84d496a7 0xfe01f811b06bd) (w 0x15ac38087990b6d 0xe745588b47039a 0x7342b585b496af 0x2d6e0aa85b896b3)) (q (w 0xfd25aec5e51679 0x128c3584b5f8796 0x18740f4823915fe 0x248c4938b4a8d63) (w 0x1f0c37f8717124f 0x163c37b863f0f8a 0x158c2b58ab10d56 0x11f423c846d10f2)))) (q (q (q (w 0x2bfc14d89f30c52 0x2d2e30e81e90472 0x1bfc0fe804910e5 0x7a411c8b4b0f6e) (w 0x11e44394b4b8536 0x163c43c4b6193e6 0x2d8e23e84791562 0x2c9e43c858f164d)) (q (w 0x2c9a5b2c04b10e5 0x22d2593c2d90c3a 0x2bcc3454b678b1e 0x10c5b3839d15d2) (w 0x7a414d82d9164e 0x7f45b2861d0c7e 0x2c9e14d81e90dfe 0x2c9c236895510e5))) (q (q (w 0x248c0fe8ac10236 0x1bfc395871505b2 0x18fc0f4829b0f6e 0x2d8430e87b1125a) (w 0x2c9e23f8b6292ab 0xeb65b383ad1169 0xeb25b1c6db09a5 0x187431f82cf05b2)) (q (w 0xf741e2839c875b 0x46c30e841f0706 0x12c100815b02b2 0x1d345938873075a) (w 0xa6c3db86ff0e6a 0x1ec4496863f03d2 0x2d843dd87750c3a 0x21b420b83cc82b3))))))) (q (q (q (q (q (q (w 0xe7435f8ac3009e 0x20a443c87d70b1e 0xe0e16b82c908f2 0x21e42c786db16a9) (w 0x2d0c20f82cf05b2 0x56400982970706 0x259437f82cf05b2 0x1ec4496863f0f6e)) (q (w 0x2d843dd87750c3a 0xb5c5a58af512aa 0x13345ab88788027 0x18f4255847d08f2) (w 0x18740f4823915fe 0x7f4560803e82b3 0x1bfc3c487151246 0x27cc3db87b90f62))) (q (q (w 0x2bfc251829b02b2 0xfe30e81e90472 0x2ca20acc69903f9 0x10c1af438388f2) (w 0x7f45608aef0236 0xa6c251861d1246 0x16e445a43ad83d2 0x46c1e283dd099e)) (q (w 0xf36100815b02aa 0x20dc3f28b171115 0x4441ea86b6899b 0x1e24167835f0842) (w 0x1edc3dd87750f72 0x26c13f86a90dba 0xe7436984a30086 0xa6c16c804b0956)))) (q (q (q (w 0x27cc3d887150c3a 0xc3c1ed435f83d2 0xf1434784cf0d6e 0x15ac0e6817f0b6e) (w 0x12c04d827f06be 0x1b4c1d683cd0086 0xb6430e839d0d66 0x1e643a6863d0956)) (q (w 0x1ec438a87b90f12 0xa6c4f987b70dfe 0x128c25384cd03d2 0xe0c59482d7093a) (w 0x4c24e84a7007e 0x1e4a009c2d70cee 0x2b0c42c403f8472 0x2c720bfc25b081e))) (q (q (w 0x2c4c5a1849d094e 0x1f540bf8af9073a 0x1bfc4968775007e 0x1edc3d887bb0e9a) (w 0x215c3e0847913e6 0xb2416c82cf0026 0x4e14d861d03d2 0x158c35586f70305)) (q (w 0x9e443c811b08fa 0x248c56089f30c52 0x1bfc3d98717007e 0x2bfc14d87c50f86) (w 0x27ca0bfc23903d2 0xd7e23c803f0d32 0x18740bf86b10c85 0x1f0c3d98b6082ff))))) (q (q (q (q (w 0x2b8a1c1c61d0c86 0x21bc594822115d6 0x129c24e861d167e 0x2c620bfc17f0706) (w 0xf1c1e2809b0236 0x23cc37b86d71642 0x1edc37f80250d52 0x7a43d8871504f6)) (q (w 0x1ec44968641075b 0x5fc23c89f3078b 0xa6c1c184ad0956 0x190a0bfc61d167e) (w 0x2cfc42b86b1156a 0x7a41af82390c3a 0x1274594435f8536 0x2bac321895915c6))) (q (q (w 0x215c4378233156a 0xd7e1af861d167e 0xe9432080df0759 0x1c54496827b0c86) (w 0xd7c23c89f30f62 0x4c59f817f0cee 0x18740f480a916ba 0x1fec23b829b167a)) (q (w 0x23cc2c487da8027 0x4e00988a28153 0x163c240848316a5 0x1ef431f89f30c52) (w 0x187437d8705125a 0x7a4493417f8536 0xd7e35586f70536 0x120c558852d16b1)))) (q (q (q (w 0x1bfc0fe43838902 0xf560888b2c879b 0x108640b80131175 0x11de18a83850651) (w 0x2a23ec06507ed 0xa7431444ad80de 0x18a20eac1d5033a 0x7540b144cd8342)) (q (w 0x1abc35986f90dca 0x7564f4862682c7 0xa74267c56b0c51 0x1afe559800a8d63) (w 0x2b123edc23b0f15 0x2b3442c486f8526 0xec41f9807a924f 0x23cc36e8b4701e2))) (q (q (w 0x3425c84b70d52 0x2aec321407b8e82 0x3c630e82cf10de 0x2a21f9c52f0be9) (w 0x2b3441340a981be 0x7a414c8b188d53 0x22d43ed88b68533 0x1f6e278875e8dbb)) (q (w 0x1c0a4aac32306a5 0x94c1814ab38e72 0x9dc3204ab581f2 0x2a7c36e87fa84ef) (w 0x3c611980f09577 0xc8c187805b1645 0x1e40ff87411582 0x1b2c37f86b707be)))))) (q (q (q (q (q (w 0x12411c81e90e9a 0x21ba0ffc00d0782 0x8d43c94741859e 0x21be07c84e88f27) (w 0x113a38dc71b0f79 0x2ac2571c7b10e56 0x13ea575c4830902 0x1d3435b83e1061e)) (q (w 0x46c57589f30f6e 0x18740f482970402 0x2baa14bc39d0536 0x2bd630e89f30d62) (w 0xf457fc011011d 0x27042c6858f052e 0x2c661e0861d0c7e 0x9fc1cc80db07f9))) (q (q (w 0x46c0aa81830b72 0x11f21ccc1e902b6 0xf661e0804307b2 0x1d5a1ccc3990401) (w 0x2bd402187b7143a 0x27042c6858f052e 0xf0416b861d0c7e 0xcd457a429782fe)) (q (w 0x1f0c4b287b307ea 0xff61e082970f8a 0x16da06dc0db15e1 0x9fa0aec5b302ba) (w 0x10c574809b0222 0x7a400a837707c2 0x104458940158da6 0xe740f48ab10096)))) (q (q (q (w 0xa640ad8b5a88fb 0x37c58f415b9562 0x1c54496827b074a 0x16de14d861d03d2) (w 0x1a923abc61d1629 0x27cc358847308ea 0x287625a84b30c3a 0x2ac234cc69915e9)) (q (w 0x12043524b1d8096 0x18744f986b10906 0x4240af43c5878a 0x16bc2d689a90236) (w 0x24b413f863f0b1e 0x1c0437d869b0e2a 0x18740f48a650162 0x2b7c31f410985b2))) (q (q (w 0x2bac0bf858f06be 0x1ac42b181090ad2 0xa6c4f9861d0c52 0x16b62388b2e82bf) (w 0x1f0c37f871706be 0x2ac42c7863f0f8a 0x15a44f986b10212 0x187414d86290ac6)) (q (w 0x11cc04a80ee8b5f 0xa43468ae90d16 0x1bc40c1827f015a 0x270408d858f11e6) (w 0x248c0fe8ac10c7e 0x1bfc38a872b125a 0x7a42d787b70f62 0x25616c829b0c3a))))) (q (q (q (q (w 0x2c341e083d90731 0x1c5c3cc885f0fbe 0x1f143e187c712ca 0x1b5c36386f70c7e) (w 0x5fc34986ab0b1e 0x7a4597848315d6 0x27cc04a823905b2 0x18a42b185690d62)) (q (w 0x3c416b861d0536 0x2c32077c9f30b5a 0x217c3ef80f91632 0x8e410e82d701e2) (w 0x24b43db86ff012a 0x22d40778b2f0f62 0x8041eb86b6812b 0x60c37f811b0222))) (q (q (w 0x2c435586f7165e 0x9e413d85690ac6 0x1c5c4f986290d62 0x190c3e287c30f66) (w 0x18740f488b5012a 0xd240b140958536 0xb6416784ff0746 0x1eac31f83f507be)) (q (w 0x1a6c38e869d0c86 0x1c0c35a87b70f8a 0x7fc00687010df6 0x8e401f80490782) (w 0x7a43f288791116 0xc92077c29b0c3a 0x163c1d5863f125e 0x2ac4296800d0e5a)))) (q (q (q (w 0x3c630e87d70d4e 0x3c44f9847102bd 0x15a435889f30212 0x187414d86290ac6) (w 0xfc14b87d881e3 0x1ec437f892d10e6 0x7a414d80f10f6e 0x1f5c1fe87d881e3)) (q (w 0x248a078c0f10472 0x2c435586f71692 0x1f6423880da8213 0x1b5c08482390fae) (w 0x15a42b180b10d26 0x18a4358827904f6 0x25943d9871713e6 0x190c3e287c30dfe))) (q (q (w 0x10f421b80ef01e2 0x7a404a840d0886 0x2c9204ac29b0c3a 0x19e443740db8086) (w 0x292077c4691526 0x221412a84610f3e 0x13a407b8831112a 0x11c425b8a930cf2)) (q (w 0x9d44f98af508d2 0x3c616b82c9093a 0x187449d83b11561 0x2ac4259835e8213) (w 0x4240ab85690ac6 0x24b457789231582 0x1ec437f87990e2a 0x187407887b70f72))))))))) (q (q (q (q (q (q (q (q (w 0x5c00a41098c7a 0x14b45ac847c802b 0x1a3a00bc29b0706 0xf8457984f90086) (w 0x1adc00b8377002a 0x1d3430e84bb0782 0x1bfc31e8383073a 0x1db435981e90536)) (q (w 0x1a3200ac2d90d2a 0x29145ac81550532 0x24ec1ce83b10a5a 0x1bfc31e861d02ba) (w 0x127407740178536 0x2c4449387c081df 0x55616b82cf0fbe 0x55425b801502b5))) (q (q (w 0x1bfc11c863d093a 0x24b400b856b0ad2 0x1ee43cc87b10e2a 0x132c08480f10f6e) (w 0x2ac04980bc802b 0xe7455886f10096 0x158c07780150966 0x1f7c00b85690ad6)) (q (w 0x1eec08482390c3a 0x24b438a87b90f32 0x3c43db86ff0f62 0x25445a8b2f0536) (w 0x1bfc39a807a802b 0x3403e87b70d96 0x1f5c43684b10a5a 0x2acc1ab407b8c3a)))) (q (q (q (w 0x1f64296800d007e 0x103425b83a10736 0x2bd44af832080fb 0x2b0408d804315d6) (w 0x7a4577892303fa 0x1f434c82d90536 0xa6c20682cf00f6 0x15a458e40ab83d2)) (q (w 0xe0c5ac80171626 0x1d3437f8799125a 0x14b43db87b90f62 0x1f5c03e8af5073a) (w 0x10f421b80ab0472 0x18f400a840d0886 0x25414d81e90996 0x25b40b24015916a))) (q (q (w 0x5e30e84b3074a 0x2ae30e8a1d02c9 0x9ec320811b0151 0x24b44918ac104f2) (w 0x1edc3d886ff0e2a 0x132c00b80ab0153 0x5e14d861d03d2 0x2c52055c7230e81)) (q (w 0x8e30e80230966 0x1c64385820d161d 0x37c25c80e104f6 0x7a401f87570c3a) (w 0x5c4f9829b08e2 0x27cc23885b6817b 0x1bec3a080bc81c3 0x2a400b80e10e42))))) (q (q (q (q (w 0xa6c30e81e90046 0x2c43744017802e 0x287413d85690047 0x1c5c4f986290d62) (w 0xa6c30e81e90f66 0x2c4435488588153 0x12dc47940bd8fbe 0x120c34680bd0972)) (q (w 0x18744f986b10902 0x88411c8b2f093a 0x16ea05ec0170466 0xf6c296816106a2) (w 0xc3c08e856b039a 0x44427d81830272 0xf0c37886e50d6e 0xeb447986b30896))) (q (q (w 0xe9406f85890b1a 0x24b413c827b0c82 0x1d3437587990e2a 0x2f43db87b90f62) (w 0x2cbc14d861d03d2 0x2aa00bc0170442 0x1d5a03dc07b0152 0x1bec01f87d90972)) (q (w 0x7a44f980e108e2 0x12c41d640a98536 0x9ec32087d901be 0x1bfc38a892d007e) (w 0x1f405487b70f62 0xa6c206861d00f6 0x12c41e2407b83d2 0x1f5c3ec807d0972)))) (q (q (q (w 0xa6c30e807b0472 0x110c21e843703d2 0x25445a8015002e 0x2aec21084cb0dba) (w 0x5e20d85f2802b 0x27ea03dc107023d 0x60a03ec58f066a 0x2bc204ac105032e)) (q (w 0x10a44d140a98826 0x2f600a87fa8157 0x37e18285c309dd 0x37a070c3b90041) (w 0x19bc31c857901ee 0x174c28d89ce81bf 0xc1412984e10fbe 0x18dc24a81e30602))) (q (q (w 0x19bc42f883101be 0x22e416b82cf0592 0x20c455a87de81bf 0xee427740ef90be) (w 0x24dc07c849501e3 0x19bc42f87df057a 0x2bfa083c0ab059e 0xc1c0d582c5019a)) (q (w 0x19ec084c0f904a6 0x41c41d88690fd2 0xb2413a80df0156 0x2b9c45b82cf05ae) (w 0x2212055c0bd0842 0x103456340df8962 0x2a7c0558107916e 0x10c420e888c8157)))))) (q (q (q (q (q (w 0x4e62fa88b6823b 0x55611c83f3116d 0x2f4210867b01de 0x217c16782d70592) (w 0x165c28940ef859e 0x576259859282b7 0x1f7a0afc0f9011d 0xb2441881550212)) (q (w 0x3bc160867b05ae 0x108413a80ab0c4a 0x2412055c107017a 0x9640bb40ef89e2) (w 0xccc1fc4107828a 0x24d41ee41098796 0x55614d847103fa 0x119c06883870041))) (q (q (w 0x17740fd416188c2 0x59614a871e82c7 0x5de14481a7051d 0x26820bfc6970e11) (w 0x1d3c1ef4197882a 0x69e1e084150092 0x7361e1846b133d 0xd5a0ffc7110bc1)) (q (w 0x281428342978e62 0x1602160c3f90533 0x1a3a187c01d0036 0x4cc279820f00c2) (w 0xc8635a87b0841f 0x18ba0eac1d513a9 0x3b415284d913d2 0x26743b789d6864b)))) (q (q (q (w 0x270c4e343338782 0xcd61e084150092 0x283a1a4c33713cd 0x7443bb43518db2) (w 0x13ac30484e686bf 0xe9c24e846901ca 0xd5c4ce83dd1306 0x1cdc38e869d0d9a)) (q (w 0xf0438086fb0e06 0x3428d8049082a 0x18444cd4383866e 0xe6e30e89fe8733) (w 0x15621cec2d30415 0xb9410c43a3831e 0x127c4ea43ab8282 0xec625f8650875b))) (q (q (w 0x50c1e2c1db0391 0x1f625b807c8797 0xde61bb83791389 0xf6630e82d914cd) (w 0x5561e1804902a9 0x57a1efc3510e1d 0x1204313415f8886 0xff620985f687c3)) (q (w 0x114416480910511 0x10a6251861b0c86 0x18a2225c2a9099d 0x1d3c4d0447382b2) (w 0xd2a23ec049082a 0x1bec381871d0d9a 0x105402481a703fa 0x175c4cd434b8782))))) (q (q (q (q (w 0x1bfc34e87b707ba 0x11e421181fd0e06 0x269a211c2a50092 0x832259c21f0596) (w 0x79c10f82d100c6 0x12ee15282f680c7 0x7ec105815382a6 0x1f2c37f870b0d3e)) (q (w 0xb4c0f3821f0f8a 0x11a427444cf854a 0x63c177828e89c3 0x1c8c3d9899a89d7) (w 0x13fe0c7828e89f7 0x144a2d6c6151335 0x11e44f945af8a66 0xce02180328b6f))) (q (q (w 0x7ec0cdc19b05ed 0xbbc14345bb8542 0xf0c23883dc8b87 0x11c430a862a8baf) (w 0x18f620a89c68c6f 0x23fa346c6130fb5 0x9c47f4697863e 0x42c08181fa8d33)) (q (w 0x1a6e3d987228207 0x1a760e882a51489 0x2572354ca0507f1 0x1942363c25300da) (w 0x190a365c6550b7a 0x1a3a06cc0d701b2 0x41a366c4f309ea 0x11e44e241078a6a)))) (q (q (q (w 0xb0619b82c08dbb 0x1b961e4849f07ed 0x1bae30d84b10c85 0x11e421185df133d) (w 0x1bc602c89708bbf 0x19f2381c5911419 0x19f618182ff0b8e 0x164a390c1c51669)) (q (w 0x127c1fa472d896e 0x256a3a0c3370792 0x1964327474f8a66 0x1db62d1864e8eaf) (w 0x183a1d1c5a50745 0xb7c521476f8a6e 0xe841fb486f84a2 0xa9431743a187f2))) (q (q (w 0x2416063830487ef 0x18fa493c0c30149 0xa2a497c61b0962 0x2d7a49ac0d1018a) (w 0x73c352493b8616 0x3ac23d84d292b7 0x79c10f820a92e3 0x25c43a589be9307)) (q (w 0x23ca3a5c40f0096 0x193a06cc3a501b2 0x19741d2c5a905d2 0xea405a86a49343) (w 0x2d61d784d109a6 0x14cc1d4c1430a25 0x3740588a98875f 0xf4222ac455089e))))))) (q (q (q (q (q (q (w 0x34401043cf879e 0x107450443d1872a 0x15a414f86a29347 0x195214fc6270c56) (w 0x26a617789a78b4e 0x154c0d789090afd 0xad415b80209213 0xade0c8855c856b)) (q (w 0x7bc3bb8a8704f1 0x70c10a47778596 0x7942e549c3842e 0x943738136938b) (w 0x4de4e88640804b 0x1e5c373c7b313ed 0x11923cbca3308f2 0x1a6c17c49cf8146))) (q (q (w 0x1e043e389b693f7 0x28162b18a1493ff 0xa3250ac41b1411 0x5ac10a4a1d8146) (w 0x13c44d14a678436 0x8e40d349a38a3e 0x2a1e1b5845e834f 0x2a6630b82950c51)) (q (w 0x252638e892d1291 0x2ace1ad85610aad 0xf6a55ac4cf12d1 0x18aa55dc4810646) (w 0x8742fb4ac18906 0x2b9e18b8340958f 0x2bc24bdc4a312f5 0x1ca574c7c512ca)))) (q (q (q (w 0x8d42ef4aeb84b6 0x2bd64f48a188bbf 0x190257fc4791431 0x79c4ab4b0d93e2) (w 0x2c3e173899492af 0x199c588c2e30c9d 0x4f41094b138b32 0x49e08a8126962b)) (q (w 0x18a258cc69b06bd 0x12ac2c94b1f8536 0x2c8614a835e8b27 0x2c8e024822303f9) (w 0x2c9630b829b08e5 0x292569c52d15a5 0x93410b4b27800e 0xbb41094b2980da))) (q (q (w 0x2cd625389c0965b 0x2cf6251846d09a1 0xa944f1c21f13c5 0x28c623c8a309687) (w 0x1c25a3c03900e5 0x6641ea4b498072 0x94612883aa87ab 0x28fa1d5c5a30a31)) (q (w 0x18743d54a3f8c3a 0x57630d815c8f57 0xd221d7c59f075d 0x185c58f43498a3e) (w 0x26e627889b8963f 0x11ba565c61f1595 0x185c358446f8c46 0x108e11a84228d63))))) (q (q (q (q (w 0x28f25a0c61d1681 0x9d45464a3d8c3a 0xcd61118334951b 0x268a0aac1e902a9) (w 0x148c50a49a38b0e 0x1ebe30e87ae942b 0x2cfa009c63b0025 0x185c20c4b3f8c2e)) (q (w 0x2f60fc80bc8833 0x52502c6131409 0x54405540158c76 0xcd60f383348157) (w 0x2f2009c1f90025 0x54400a40bd8c76 0x2ae0fc80aa802b 0x189a550c5db1541))) (q (q (w 0x71c3264b4b86e6 0x1e925aac4c116a7 0x22ca5abc5610aae 0x2d545354b598f2e) (w 0x24425adc66116ab 0x9b4181417f82fe 0x2d7e2d3864e96bb 0x5f42af4b6185e2)) (q (w 0x2d9e06682c696cb 0x84a2bfc18f0afd 0x2c2c4f34b698282 0x126a5b6c61f16d7) (w 0x119c22f80c50722 0x62c1434b6f8586 0x26a64d488b296e3 0x228c45a8b2f0f2e)))) (q (q (q (w 0x3140528a9f1162 0x101c233845f0072 0x21c4238889296e7 0x177c597437386e6) (w 0x228c40b885f0fbe 0x177c3f048938bce 0x21d440c88a510c2 0x204c1fb885a96eb)) (q (w 0x21221fbc6270c2a 0x1ad416584f11352 0x2b3441881e71422 0x225444986150786) (w 0x22c4597881710be 0x1d343d8840700b2 0x17941b983f70f6e 0x179c54f866316e6))) (q (q (w 0x284416489a687ef 0x224c30a8acd1062 0x179c40b885f112a 0xdcc20380590cc6) (w 0x2a7c3d2874d0bca 0x217c2d688949127 0x6fc2ac45ad902e 0x91a4d4c655134f)) (q (w 0x26a2123c2290596 0xdc41b683890b4e 0xfda1b8c405062e 0x16b43db83711126) (w 0x2a7c1b985e70cc6 0xe405243718bca 0x16b600d849a87ef 0x264c1b88ae716e5)))))) (q (q (q (q (q (w 0x3140524371880a 0x26a6233845f1127 0x284610f82330fdd 0xf045b9c3210c4d) (w 0x2de610f89aa96ef 0x20225bdc38706dd 0x205a5bec80b03de 0x9b437e4b7f8bce)) (q (w 0x2e061b5833e8dfb 0x18fc227839f0b29 0x2d022cac92d0e56 0x2e1654c8b8392da) (w 0x28c01089090015 0x2e1e1b583690142 0x4b2087c10f0305 0x144a1e2c113078a))) (q (q (w 0x5342894b898386 0x2e3621b84049717 0x2e3e1cd896d1531 0x26525c8c60702f1) (w 0x18444f749958282 0x180c2fe84e493df 0x158457a84d089cb 0x2bd62e885cb074e)) (q (w 0xbda0f1c1e30611 0x20420e7c2a7039e 0x206a5c9c81f0836 0x2841464b958b22) (w 0x2e661f28460972f 0x19525cdc4711431 0x1c0394b9d8b52 0x1bc10d4b9f867e)))) (q (q (q (w 0x2e8629a851280df 0x1dba5d1c31706d9 0x141a3b7c26b0cee 0x155a5d2c1330a4e) (w 0x234a5d3c55d0382 0x227a5d4c8d10c22 0x228244fc6110c36 0x227e44f88d90c2a)) (q (w 0x1192322c2d30c89 0x3141fb4bab891e 0x2eb646f85f2818b 0x2ec62d58baf8be2) (w 0x71c2894bb3881a 0x15d62ba8558976b 0x2a625dbc2f10c9d 0x6bc1014bb98d36))) (q (q (w 0xe341de4bbb8362 0x17d25dec4e909da 0xb4c4324bbf8456 0x10944f24bc191a6) (w 0x193c0e2821a93cb 0x2f1624e86509787 0x23ba5e3c1ad0255 0x104c2f94bc9846e)) (q (w 0x2f36090800a9797 0x2f3e249848f0041 0xa240c480a10041 0x2dfc45b4bd1850e) (w 0x1fec29288b097a7 0x11243ce892897ab 0x66e0cf819a8f3b 0x67e3fa824110b1))))) (q (q (q (q (w 0x82494c2df0425 0x13a25ebc2b1055e 0x16a43274bd98b8a 0x164450089ae97b7) (w 0x2ec1bf86989403 0x23e42dd81fd0206 0x1a7c105820d1336 0x1f2c37f870b0f66)) (q (w 0x79c32087c50f86 0x2112081c2a5043e 0x13ba2ddc6210c3e 0x8c4413469981f6) (w 0x8ac3e848458486 0x7ea422c8450faa 0x24524a9c2f712a6 0x245638586b709e6))) (q (q (w 0xbe44cd80e509c1 0x39615287250f6e 0x67406c80b714bd 0x12ec17c8a511336) (w 0x184439287b70f8a 0x13cc08140b7854a 0x36630882d30a02 0x118422f80a1120d)) (q (w 0xae615d82b88207 0x2ca215dc47108a5 0x70c56144538282 0x51410b44bb9652) (w 0x16442788a1489c3 0xde61bc89548a03 0xc0418181e114b5 0xf044e5490784d6)))) (q (q (q (w 0x272e176865492ab 0x285600884450115 0x84a52dc6850c99 0x2da252fc14d05e2) (w 0x11a457e4bdd8496 0x13825efc6ed04f6 0x92c5214be18496 0x2f9637086a697c7)) (q (w 0x29025f3c1b90b9d 0x2fa60a28533176a 0x14625f5c2df0511 0xa9417c4bed867a) (w 0x2fc65f6800a97df 0x86a2d7c59d0b5d 0x16843ab4bf38282 0x1b412982188eaf))) (q (q (w 0x2fde38d827a97eb 0x2eda5fcc29b163e 0x5340374bfb8b52 0x2ffe238899a97fb) (w 0x2ada600c52f0ff5 0x158c34e4c038d36 0x2b161208ac4980b 0x1952556c0931559)) (q (w 0x1b7c2324c078b46 0x302e17283069813 0x3c25b5c4f116d5 0x148c2fc40f18cf6) (w 0x1e1c3be4c0d847a 0x7400f82c4981f 0x304e01c80749823 0x22ca60ac3910631)))))))) (q (q (q (q (q (q (q (w 0x11e442e4c178c26 0x306647c862710ae 0x223260bc7b3182e 0x17cc41c87e712ae) (w 0x1e9460b47e78e12 0x306e23c88a2982f 0x228a60ec3c11109 0x308645d8c1f894e)) (q (w 0x22da611c5f3116d 0x309e6118c2591ba 0x30844424c298a36 0x30ae60f88849843) (w 0x30b630886131199 0x30be45984f11161 0x22c4618c6191401 0x231a619c8bb1166))) (q (q (w 0x280646988bf1402 0x22c261ac3371111 0x22c261bc8850692 0x17d261cc8b30b22) (w 0x2a542fa4c3b9522 0x232a61fc8b7187b 0x30ea620c6110c32 0x26e261dc8b70bda)) (q (w 0x22cc44288b1066e 0x1f14622c77f1887 0x3104624c643188f 0x313628d8c4b9176) (w 0x21ca624cc491175 0x313e3138c1b9836 0x206440883491035 0x258e0f4896298a3)))) (q (q (q (w 0x314e44889b11189 0x29262ac42110a5 0x10844244c578182 0x308c20988b698b3) (w 0x236262dc873110a 0x71c4d34c419882 0x1e9c30e8852934f 0x30b66168c4098bb)) (q (w 0x2afa620c51b18b5 0x22cc418870313a2 0x22ec62dc7fb1162 0x318642285f498bf) (w 0x45a631c0090655 0x319e0e18c658316 0x31a629985ed0259 0x18a4424829b102d))) (q (q (w 0x1e9445c4c6b8f4a 0x740528c0898db 0x31be00480050652 0x31ba638c1d110bd) (w 0xffc19f4c6f934e 0x1ecc528885e98e7 0x190c40b8b570f86 0x14fc45d81211172)) (q (w 0xca400f8c69185a 0xb840e380090592 0x17a436f845f093a 0x31bc6318c6705de) (w 0x239447085f496af 0x173c34084bd1846 0x146c45b83290716 0x245ab85ed0a72))))) (q (q (q (q (w 0xbbc17081b9038e 0x17a436f845f05d6 0x205a5abcc6f18c6 0x18a4633c85f054a) (w 0x190c634c7c30f66 0x22e4637c7a51176 0x30b428d8c5f0a6e 0x318c2f28b5698eb)) (q (w 0xc4c1954b57934e 0x31de1c585ce98c7 0xcba63cc9df1145 0x1c3c84c7b8716) (w 0x22b23c8c32b065e 0x316263ec87d13be 0x1e943144c7f8bce 0x22e43d28c4e9903))) (q (q (w 0x22ec32187c30f66 0x214c31088ca989f 0xdc62b4c839476 0x215431088cc98af) (w 0x187430c884c990b 0x1e442324c85990a 0x2552644c2c3190f 0x10844204955866e)) (q (w 0x323621285f29917 0x323442b822b1051 0x173c2fe8139116e 0x12f46274c8f8a36) (w 0x3132627cc2d093a 0x12746478c4f0a32 0x23aa626cc7b18c6 0x87c43348eb91c2)))) (q (q (q (w 0x4e2475c8eb1072 0x205c4758c4f8a36 0x117c62685eb0bc6 0xb8417781b905d6) (w 0xb0c16481c70386 0x4cc07742c39912 0x3136051800a81df 0x8dc2fa4c6388ca)) (q (w 0x32461e08a069913 0xeea649c6df08bd 0x1e945fc4c958716 0x205c51188491172) (w 0x173c04885ed1906 0x325416481b905e2 0x324c3258649097e 0x230a325c2c31812))) (q (q (w 0xcfa64bc8cb0b22 0x17943404c998626 0x146264dcc950b9e 0x29f44304c9d9932) (w 0x17b440b823710b2 0x327428d88b70272 0x324c64d84bd0386 0xb0c32581c70372)) (q (w 0x31ba64dc2c30bca 0x326c64188b90bda 0xb0c1648c93093a 0x17b462c4c6f8c96) (w 0x327e1728c6e9937 0x328640b82251061 0x146c45b81390bda 0x6e464a85cf0cee)))))) (q (q (q (q (q (w 0x31bc1618c9f038e 0x20f4112882298df 0x2e565ca8818993f 0x127425e8c9d1891) (w 0x31bc0e381c31926 0x192c64182c90a36 0x228c56988b49893 0x2b4e3cc88b30ff6)) (q (w 0x1f0c3d985ed18d5 0x320c16488bb0c86 0x3124649849d1172 0xb0c2f482c30c96) (w 0x312618a800a8c97 0x179434085cf0a71 0x31ae25e8519192a 0x31be29985ed0251))) (q (q (w 0x327640b88eb0271 0x312c637853f0246 0x317a625c49d0a36 0x31d262fc51b0a6e) (w 0x146462f853b0246 0x840d98c6b1896 0x6e40058313064e 0xbac17781c70386)) (q (w 0x17a405082850592 0x312422f849d0502 0x192c5ab8c090146 0xa0632582e10586) (w 0xb0e0f4829304f5 0x1c0c19b89d11371 0x235c464888d1182 0x20bc07787f88c97)))) (q (q (q (w 0x2d5e45488a5114e 0x207c0f4856317f1 0x312642888c9119e 0x1402625c41b10d9) (w 0x10ec5a445018782 0x2fe262fc40b080a 0x1e5c4574bf983d2 0x236443f88d3118a)) (q (w 0x2afc4024c6b919a 0x31be465883b1186 0x1f7a63ac9d10e05 0xa02651c8310462) (w 0x224c2334281934e 0xa041c8832e9127 0x329e0a28518994b 0x2f9a01dc03b0015))) (q (q (w 0xfa46524be7838e 0x1bb442f42818502 0xa544064ca59092 0x1c6c13c4ca98536) (w 0x32b608b800a9957 0x223c461834911a1 0x314440e4caf9196 0x20744fb881a9963)) (q (w 0x221c3cb888a9967 0x146265ac8831112 0x8265bc1c3038e 0xdac4494cb9891a) (w 0x32ac4f94893800e 0x1a72655c6171952 0x32ee30985630b0e 0x1fa265ec4c30809))))) (q (q (q (q (w 0x223c410883b12ae 0x33062618b52997f 0x205a661c1890ab9 0x32842fa4cc5844a) (w 0x33262b18864998f 0xcb61c883e90659 0x332e45f8591118d 0x332c2c685891179)) (q (w 0x3336165885e9997 0x309a667c8491062 0xe4422f84bf0986 0x334628d84770652) (w 0x173a4c4c4891311 0xb3c4344cd383be 0xe4422f4cd590a6 0x212266bc4770652))) (q (q (w 0x10cc4a64a939526 0x336e61285f299b3 0x337641882d71091 0x238647088eb1011) (w 0x22dc2f9897f0f45 0x326c2998c270682 0xcac00e8bab07ee 0x334428d84770652)) (q (w 0x326e0a6821a9757 0x2fca668c46507ee 0x334429e846507ee 0x106c3ec4cd18dbe) (w 0x8942f68b928fb3 0x22dc09c85f311ca 0xca4195801d19a2 0x12f44c482810a36)))) (q (q (q (w 0x17d2472ccd71756 0x17a41954989843a 0x2df65118b7c9727 0x2e9a5d5cc5708c9) (w 0xe164728329070a 0x9fa472c18d0ab1 0xb4c4124cd18536 0x87409c4cdf907e)) (q (w 0x338e654884899c3 0xc02672c8eb102d 0x12f42024ce783b6 0x33ae1c2853e99d3) (w 0x33b62d481430a31 0x84c10d8257168d 0x331c45b4cef8282 0x4e40ed8ce499e3))) (q (q (w 0x2ff4287850d0392 0x64c614851b0812 0x7c1fb80a5000a 0x30241948539003a) (w 0xcb419583e70bda 0x17b46778cf087cf 0x12f436f84651882 0xcb46758cd707ce)) (q (w 0xcb61c282810a36 0xf9e23b85a50aad 0x14364188bbf10bd 0x61e2d381870ab1) (w 0x2ff642789f31039 0x14e2620c51b0be5 0xcb61c2832d07ce 0x21f441089430fd1))))))) (q (q (q (q (q (q (w 0x61c0104385911e 0xf9e47085f4830f 0x33ae42587ab1065 0x163441b87ab109d) (w 0x23ec4184ceb99d6 0x24b445d8cf19092 0x89411e87d099e7 0x33de0de851899eb)) (q (w 0x17ca67cc4791149 0x1ebc4244cfb91b6 0x33f653f800a8f5f 0x1fea67fc6211165) (w 0x34062da8c7198e2 0x340e43282cb106d 0xc0418282690f29 0x220c23c886c9a0b))) (q (q (w 0x61e53c81869107 0x29c2482c0cd1209 0x29f441540c38186 0x185c6684a719066) (w 0x33460c1827e94f3 0x6762dc819d0b65 0x16e644389c70fc1 0x271e13c80dd0135)) (q (w 0x22f455e8c3506a5 0x15640e28cac86a7 0x6360c68116957b 0x18fa0ebc1d70365) (w 0x2c0c43f4c3599d6 0x212c16788609607 0x211c23c8840995b 0x1e04629484190a6)))) (q (q (q (w 0x2c06580885498a7 0x2072675c0390015 0x21da683c84f017a 0x232c44488a70dba) (w 0x47608e87d88dbb 0x4cc2788c530d59 0x201c41e8b0303de 0x1ab642a88cd118a)) (q (w 0x21923ecc4bd08bd 0x28bc2b1884f0dda 0x22b2465c62b0c4e 0x230c44788d11266) (w 0x202c4cd883e9267 0x28aa629c62b1952 0xe6441f4a2b8266 0x18ac65488551016))) (q (q (w 0x3fc0444d098f4e 0x1e8c10e88e100da 0xe6a685c5f30bea 0x1bb2686c6ed12da) (w 0x19841d84b839706 0x33e667c88c28763 0x22a646884791151 0x21d2441c883111d)) (q (w 0x5944184d0f99f2 0xcaa0b2c7fb10be 0xcb61968d118bca 0x1a66305825b0d31) (w 0x25ca689c29b007d 0x274c47d4973899e 0x4cc2c6822d05ae 0x20643f687cf1012))))) (q (q (q (q (w 0x2df442480bd103a 0x534109422d9176 0x205a34cc69913a7 0x345e4248d15817a) (w 0x29c441c4d199176 0x346e15b800a94e3 0x20e443382d30c95 0x106e20d88868c97)) (q (w 0x21d445e8cf91409 0x51c6324a05917e 0x1fec56a885e9a3b 0xb4c42f4ad5916e) (w 0x316a690c8311a3f 0x316e418885f05a6 0xa3a691c5ed0655 0xa945304d258322))) (q (q (w 0x218416988329a4f 0x2f065e088369a53 0x722695c1e71061 0x1cc4657416982d2) (w 0x316c45d47319266 0x316e0a48c649267 0x130c64c85a919f9 0x27b46404c939926)) (q (w 0xa1c0e482910b0a 0x22e462d818b02da 0x4fc2f48c2d1176 0x16243df416d893a) (w 0x5b466b47bf9382 0x28c649800b0a7e 0xcb4140832b1812 0x7c0968c5a82db)))) (q (q (q (w 0x14cc4e7800b0652 0xcb40b684771a46 0x318a0b6c32d0746 0x14e2604c32d0dbe) (w 0x5b429e4c9382da 0x32be665863e82db 0xc1c2f980f90239 0x47633d85f5043a)) (q (w 0x2fd46634cfd99b6 0x17d410e830701fa 0x1f6409d81c90b7a 0xb1c0f288b719fa) (w 0x3024140851b0506 0xcb436f84650142 0x5b4194801f1a46 0x30241408b711926))) (q (q (w 0x2af20b6cb93065a 0xa1c0c48913035a 0xcb414081030312 0x28c275432982da) (w 0x1194141855c89d7 0x157422e84fe8abb 0x2af622e82888abb 0x2e4e15b845d1a49)) (q (w 0xa041968abd0651 0x5b41948b9318c6 0xca42ae8281065a 0x34440b6832d0502) (w 0x222419a87e282db 0x197c5134329906a 0x20c44ec87fa865b 0x2af6623863e8abb)))))) (q (q (q (q (q (w 0x825fac6191175 0x30260c281c118ee 0x318e43189691069 0x1cc040808309dd) (w 0x17d410e821902e2 0x146c0a081c90b7e 0x47464e408183ba 0xa1c5e388b70102)) (q (w 0x146c29e81dd1812 0x28400480070502 0x12f40b6831508ca 0x20e0c282868103) (w 0x8408ec3270bdd 0x28414080830433 0x2f5c5618c9c8b7f 0x324e60d862a98ef))) (q (q (w 0x3c63b832718fa 0x1f0c10e87b302e2 0x16140e2863f0bea 0x325426381dd0b9e) (w 0x16fc1488bc7116e 0xa0428d853d1176 0x2e9c616849d0012 0x2040b6831508ca)) (q (w 0x17cc21288728103 0xad445b83270b7f 0x14f40ee8c09050e 0x28404082810a36) (w 0x2060b6831508ca 0x31de0ec8c090365 0x167c2e781b70a31 0x4a463b821898fb)))) (q (q (q (w 0x318445b42198012 0x304c13883eb0116 0x325426d814d097a 0x2f5c0d585cf0392) (w 0xa0c0088021065e 0x14cc14082190b3e 0xc5428d84650142 0xb1a1f5c08102da)) (q (w 0xfac00f838b19a6 0x119405082190b3e 0x204299816d062a 0xfae0da8c088433) (w 0x8bc3f844db850e 0x31864748c098456 0xe2c63e4c778272 0x20410c84db056a))) (q (q (w 0x119405083130502 0x6ca040c16d062a 0x26720b4c18502d2 0x2f2c44442198782) (w 0x614010438b90ee 0x31e663c887289b7 0x14044394c7d8cf6 0x12f41c588b1110a)) (q (w 0xc9c63e838b8d02 0xa1c24e851b09b6 0x136e14088bb116e 0x2b5464e81410391) (w 0x140408e8bd68a03 0x146c2e385bd0502 0xab4193838a8a03 0x22dc45d8501056a))))) (q (q (q (q (w 0x127428d84db0506 0x25a4418438b8142 0x33dc14344db90be 0x16f418982810a03) (w 0x31dc45b46818716 0x146c5eb81c9029a 0x47418a84650506 0x47629985c70b7a)) (q (w 0xc9c0e4814d191d 0xa0c08e82b5055a 0x16f42e3838b0d02 0x119414080810b8a) (w 0x2060b68315174e 0x6140eb411d8a72 0x318c4e08bc083af 0xabc0eb42b58c86))) (q (q (w 0x84140808283af 0x329a1c5c0a1064e 0x24b431f82b50b0a 0x2f5c31488bb0f62) (w 0x30b4189838b0522 0xc9c24e88b918da 0x323445b438b8a7e 0x20408e838b10e6)) (q (w 0xc545d384650a36 0x12fc614408182da 0x206040811d8986 0xcba1c5cced0a7d) (w 0x313a340c0810bd2 0x342a4b4c67111c2 0x25a453384018802 0x1c02a853d0a36)))) (q (q (q (w 0x22dc33784c70ce2 0x2042f582810c72 0xc9c18a84650142 0x235a337c16d0d02) (w 0x12f467783e70c96 0xf9c2008bf28c97 0xacc32584c7116e 0xc9c29e80550cde)) (q (w 0x1c140851b0d02 0x28404085eb174e 0x10060b6831508ca 0x140631c85bd0a01) (w 0x14640db86330b9d 0xa0420085010b3e 0x2042f48c7b0626 0x70428c440182da))) (q (q (w 0x16f61438501837a 0x146c1f389891485 0xacc45b853f0a72 0xa0420085390b7a) (w 0x5b404085eb0626 0xe2c3ab853887cf 0xc4c14083e70eae 0x3242040c16d0102)) (q (w 0x7221f3c3370822 0x5ae0ed82ff02d6 0xc12200cce105fd 0x16f633d853983be) (w 0x16f433e851b19c1 0x17b45b488e08b7b 0x14f445b8139043a 0x2bec61d41398a36)))))))))) (q (q (q (w 0xcbc09c85330b3e 0x16f400e83130a36 0x1c49380a5017e 0x5b4040831508ca) (w 0x76c20041398502 0x2fc493853f0a36 0x308a200c007014a 0x14f61de84ef081a)) (q (w 0x10242f6806d19c9 0x308c2fa840d0f46 0xcbc29e8c27116e 0x100433f83130a36) (w 0x2fc00e82810272 0x11940408007014a 0x212209cc16d062a 0x47409c4401999a))) (q (w 0x4e62158870823b 0x47423285e90f21 0x2060b683150102 0x117a08ecbd909cd) (w 0x2060b683150102 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,222655534088210),(9,1008898684031033397),(10,8855247873136459685929),(11,8121024599),(12,224855228514332),(17,29017651170518961221894171),(18,2877935291871418138654),(25,1072081766720310875290756890643),(26,65289890294415920855195784),(29,873787398487720084),(31,93090424327064095132295193),(34,93091900048575593386844185),(49,11437373174605322559519),(55,968378385771577491),(61,1315105519970877477),(62,38387896287273603671146575),(64,9150648038179867418821),(65,104466222637229),(74,163834346430501),(84,12618117933655130808342),(85,76775939702581303783628841),(90,7139717694815128862218320439771166),(91,126941897095516477280682037),(94,1080956278068961333),(97,9445602264933326889115),(98,121508518387863),(108,314474552710824718271183757351),(109,419242000635677957816804003973085987569685),(111,117656267776091),(112,1085491219281576092),(114,571716916287133607412077311224781967130677),(119,108203030301612311140818985),(120,72846082657525256110481568),(121,77378373745326615895974041),(129,8670969634721742938284),(131,9187518980837935972488),(132,1540279456911351830),(135,1342130966495592491),(142,72846377827951733141864608),(146,98967523492005),(147,94569476980901),(155,1616862093402554430),(156,1008922872884437076),(169,6490680577825688097965428208623653),(170,309512516130751096919064748057),(171,111225344864161880439332901),(172,14056689230934203318292),(173,1085496718383702182),(174,1720444883556851791),(175,75263934175139728844816520),(176,999919526484476058),(177,11363640238757300838436),(178,58035154713018495121809467),(180,4827797863794579862468903344382121),(181,589329885750132562747999985824),(182,8707912662465063198914),(187,104466155413658),(191,1764723158218520291320311362822164),(195,631420755329857318444950896795),(198,129203757678755),(203,12544200349122673680409),(205,11806208975238511042597),(206,13577312605488242360365),(207,7896071247043240837177),(211,215427259018350417844965285913),(230,12544222869319833788441),(231,96718677764131257546375213),(234,309521886228293917665347207255),(235,1062955627482292388),(241,77380144655277889710039200),(255,1400686560898859058),(263,65969227092849154427492348360124604450),(268,12618036868861905264725),(278,628946083992490100903961231512),(287,96717644530287597978984473),(291,96718677692073663307112473),(296,106115154387094),(315,115457101795691440183402539),(320,1062977619862528191),(331,13245230667668585496584),(332,12654934865557425012774),(335,960756323050554002803826057260),(346,7748509414679078193022937835978846),(347,1062978718233223331),(348,112163139592373),(349,856692290618761535677872554010),(352,257522661627172376928806289430),(353,94905178138070439944429594),(365,14093884496543492792351),(366,2877980340513350795294),(391,138554371817629),(400,1715938534814793778),(402,2535568624824790168057856701931545),(404,4746613740603038102058592031440949),(406,140204444623035),(409,279805582297442758076517769301),(410,28412966877251568434323481),(419,12986944728738600378437),(420,1612350796187099223),(421,215427258723184498267102846998),(423,106389346379243693456162887),(424,15827698273495051329561),(425,54503216184911886705827548931442802756),(428,99135754527527676150095897),(430,15034097867),(431,96718234826097957422948393),(440,631424684523288057319761051863),(441,1008926177526521949),(444,841898362468586118456986411078),(448,128452353245149422426865732),(449,51346482234131749041606780647517790233),(450,6896643251706721355402032425140292),(453,9408956502256492798150),(455,9445818464106941358256),(460,14020097521897586565173),(461,1720444884026400827),(462,93696436785893249061896230),(464,12617969311018801291286),(465,129758144553147),(466,140754603008193),(468,130857454854313),(469,1148547113099509926),(470,12987016787981905911895),(471,16175128745),(472,1148554809278423230),(473,1071985916682657955),(482,589317796381210907221628854435),(485,8781690616715293311145),(486,15532428756830967447572),(487,218259165700130),(488,130306960498860),(490,163834548215851),(492,1720444883153936415),(495,11474266672099597148185),(496,14020088513050138288205),(499,33249297426094277889024085),(501,77380144848937621690605724),(505,8120631337),(507,102265051635863),(510,66526292647992),(512,105565599031351),(524,114859537981652103437107245),(525,1035945570160394329),(528,1144037462735388731),(529,37782510914149167374155801),(532,7748737179928536761279703933476946),(535,111613786210450),(549,14020088513050473570349),(553,968374537346687129),(554,57491585504429490480546450962001641490),(555,8781708647608557986005),(567,104575662488404121520398365),(569,309521886043610281603397730324),(571,1663173),(574,227807264501303328064137478169),(586,139103322218668),(587,38387453524891683191767091),(598,968380584794800279),(599,12618036867212637823055),(601,11806208973589176557600),(605,968375087236817049),(614,14020088513046916735013),(615,115759333264081156944863273),(619,14130642861308324216864),(621,14094177263506634522718),(624,1040432681274646678),(625,633898146602654643770208157857),(626,9187528011130492125392),(629,1148547112294113427),(637,11843372712351337291829),(639,129205368479898),(640,15503769771),(642,13208364209916567019555),(646,105565331071080),(668,9445818439365111021728),(686,108205576227017358930927714),(698,1139541563380416668),(699,3383607),(700,139104396091548),(701,1391681012522254396),(702,138554573168874),(703,130857655845051),(713,14093884496543895789647),(714,562167574122554729435578695285163590041630),(726,9298167940976408625325),(727,1148550411634155686),(731,14020088499304699224117),(732,6937153601550082178916327031980087),(733,119859250684011),(735,14228070504),(737,140200350539946),(747,12544348970109601751060),(751,102763306790157804699557913),(752,1945622115810689074),(795,1711436583985127484),(798,103366625956796554161872921),(802,14093884489946221781047),(821,12617996333166656921670),(822,29319587364915352709799961),(835,3800475159739217780754),(836,213859441066002),(837,216058464321554),(838,15385147566257972330546),(839,218257487577106),(840,220456510832658),(841,220457182003228),(842,27448164382),(843,25692477882682639640657938),(844,338959955904425703244423730536926953267356),(845,3121473),(846,2535603291982257610035910807035945),(847,3547457),(848,12654903335411828588576),(849,213310356422684),(850,351322555329789980),(851,217708402933788),(852,13245158609524925972502),(853,222656205258780),(854,345765769376034298924700825890980151378024),(855,26105987102),(856,1711436585461309485),(857,26575749150),(858,1860053722890649650),(859,1896082519909613618),(860,77380144655277889508679840),(861,1927607717301207090),(863,873802793664045202),(864,3252501),(867,968380035307593881),(869,1148550411768807614),(870,218259971137554),(871,3547417),(872,3186971),(873,3219739),(876,3514711),(877,2877980324018797117464),(878,6896643257751793328488318799380548),(879,15705137349),(880,3252517),(882,12618009845614873600022),(883,1878069771674411100),(884,29017651170518961221894172),(885,1720444882751512638),(886,1711436584052072507),(887,3186987),(888,101167350997015),(890,2150158260493919022278032306167826),(894,75263934278727468076679304),(895,3449141),(897,1720444883825385534),(898,3547445),(899,11474167581912007639088),(901,3449143),(902,2941239),(904,3547447),(905,130857723322411),(906,3383611),(907,3416379),(909,3121467),(910,3383639),(911,34155954726159423440871465),(912,15839617191),(916,14130498728526183071776),(917,3383643),(918,14093884496543895707727),(919,21945237534),(920,41875550224955186282662663088312614980),(922,3449161),(923,3481929),(924,3514697),(925,864790095776915544),(926,3219787),(927,131956831412335),(928,12618036870511374041175),(929,3514715),(930,185272138743826),(933,240188780772717486579781115933),(934,3449173),(935,1085498367583641769),(937,232760535926521445027263594516),(939,140204713058494),(941,3416411),(943,1878068121400131634),(944,3219821),(946,9298240007917838893258),(949,1058466322244468931),(950,1153061708111863998),(951,1121528812863496361),(954,3514721),(955,302077016844076556262427672617),(956,136901613240344),(957,13245271212161739063376),(959,3449191),(960,3481959),(962,3121515),(963,3416427),(964,3481963),(965,66528037240873),(969,93090424349585941761245209),(970,123156108107928),(971,4612194984016065863765),(972,3481969),(973,1711466822836650043),(974,14020363234275937181756),(975,968378385838825619),(976,119855156830301),(978,131957099831405),(979,139650460000379),(980,1157557611157856458),(981,1720444882952609847),(982,115459500160690985425125470),(983,115461271264297046370148446),(985,3416445),(986,7969961822626277163154),(991,38387564223372725263777840),(992,864791192536604731),(1004,1013430877136019658),(1005,15385134055459090219058),(1011,8438096478062827093808221495214133),(1056,9298167936026860560442),(1058,864791194214801465),(1079,1040437629345521833),(1089,9298167937128117018710),(1097,8670969635271498817722),(1103,139654889947259),(1108,9298240000213002199125),(1125,940906974040006906561313063004),(1133,1117015867253227609),(1134,123159664599129),(1135,136355549855849),(1137,864791196093849657),(1138,130857723322531),(1139,8855473099851233566804),(1140,7084369471803746623542),(1141,9150449851756030926901),(1142,66528037625944),(1143,66528037625912),(1144,8855301913036406325303),(1145,26307313694),(1146,351317057100562450),(1147,31132717844420014532444178),(1148,14020088513050138124341),(1149,1720444884026351671),(1150,1148524020402397338),(1151,2804202360970796040210),(1152,1062978719374139562),(1153,14563614824),(1154,9445602264932790018197),(1155,633900563900765432433706762409),(1156,71637525696214962395234467),(1157,3121521),(1158,3137877),(1159,66526963572761),(1160,93694961032856553415655449),(1161,999920078253678739),(1162,69953097987194788570336865873599848498),(1163,1148557009375576286),(1164,1067474072664383642),(1165,140203706269883),(1166,1148554810352320734),(1167,1085496718316355754),(1168,1121523314097201315),(1169,11363757331797856657444),(1170,3137879),(1171,103916332343442),(1172,869297544769233062),(1173,1148538315932745878),(1174,3383679),(1175,1720444884026613847),(1176,3416405),(1177,76775423657688928290668648),(1178,995399983804268701),(1179,139101912703165),(1180,1013431976647631002),(1181,12617996333166656790595),(1182,8438017250200515007395096481423410),(1183,1153061708514517182),(1184,1391679361644118066),(1185,102761941686060354120359961),(1186,77380144655278989221634208),(1187,14093884496544566853711),(1188,124826276897692723404488783),(1189,13208440772759499882534),(1190,1013430327178879126),(1191,3416373),(1192,13208364209916567371863),(1193,160950945671164982053787009060),(1194,302088503041473088973030727730),(1195,11437373172956055117849),(1196,14093884496543493054526),(1197,34155032438498081972142108),(1198,869297544769233046),(1199,3121493),(1200,986392784549527699),(1201,94905289075240060961857562),(1202,3449175),(1203,314473646016410479799841710150),(1205,1148554810352296158),(1206,3137917),(1207,1724947384947802204),(1208,106389051217824416216391709),(1209,314474553411850532668047794217),(1210,130857386434599),(1211,828762948092846230),(1212,66526359593015),(1213,14093884482799194873911),(1214,66526359593013),(1215,968391031161823382),(1216,1153061707239137463),(1217,11437274093764252966950),(1218,9445818460808339390640),(1219,16107503721),(1221,136904298930262),(1222,136903761068118),(1223,132506722296006),(1224,140754603073758),(1225,17181958366),(1226,106115624263849),(1227,130857454854307),(1228,132506722295971),(1229,14020088513049064382517),(1230,12618036868861905264722),(1231,102762273749971679968665625),(1232,140204712976577),(1233,34156102471267492534304793),(1234,11363739320698083385380),(1235,15839617215),(1236,999919527357005970),(1237,93694149362606511313272854),(1238,767549120891854861372280422425),(1239,13208440772759567261734),(1240,13208337187768711700518),(1241,13577312604388730871856),(1242,13577312605488510992481),(1243,14093884498193632993367),(1244,13208440772759567261766),(1245,8634076146023561093267),(1246,8634076146574323974338),(1247,12544200349672563974164),(1248,1720444884228071518),(1249,12349530262),(1250,77380144857966264442167465),(1251,427441510614226947383157761527430594650130),(1252,66526359519273),(1253,1148548761762881719),(1254,1764772678842627621001463918174230),(1255,990912328102273171),(1256,3137895),(1257,127006345199799),(1258,12987016787982040137815),(1259,12987016787982040137813),(1260,108202919607636519910039593),(1261,93090424309049696622772249),(1262,544997684231807061),(1263,66527433597013),(1264,140754602672239),(1265,11363487116369903132708),(1266,8121098325),(1267,13208377722364784074822),(1268,3121505),(1269,309521885637935054162676383776),(1270,1715941285204705374),(1271,4686036005156035477596),(1272,1724947384947671100),(1273,1711436584052023349),(1274,8634076146023561388179),(1275,1711436585461702748),(1276,9445818463005818880111),(1277,14056711752231344865312),(1278,314473646385412919117136715858),(1279,13245334270802993619031),(1280,5152326321277027769445000690778150),(1281,3023169),(1282,343044507442832886027498753545662219567172),(1283,2231322579063310946033274303692870),(1284,272378244514564324466952429650),(1285,8523395679381676802200),(1286,1720444884026744894),(1287,12617964804669589348377),(1288,819747495520706613),(1289,1153061708111864030),(1290,5030592243528567713126687505039508),(1291,111225344855152482161532969),(1292,1711437685778645084),(1293,11363464597822077575204),(1294,986391685037899923),(1295,631425591512845717163984273595),(1296,12080996517),(1297,102266795630643),(1298,140754603065531),(1299,140754603090107),(1300,93694149362606511313272870),(1301,11437445232199628939305),(1302,15906635985),(1303,8633941019887496151101),(1304,12544348973408069525572),(1305,13577366650333239763041),(1306,14093884496542821703711),(1307,126941823295046977894154269),(1308,8121016408),(1309,128655343722619),(1310,14094177263506634424379),(1311,11585127268431583174682),(1312,1040437629546848425),(1313,1040435979876753577),(1314,309521886228302930912586727472),(1315,981901272838471763),(1316,1148548761561784510),(1317,1058450378654703779),(1318,14093884496544164274270),(1319,1711436585126076507),(1320,14020097521898660306997),(1321,116560313409685),(1322,129205368488123),(1323,1711437685778645052),(1324,1724947384343814236),(1325,631425591512845717163984273600),(1326,3121495),(1327,140203236196535),(1328,14020088513050474012732),(1329,1711436585461702716),(1330,11363613216609780801565),(1332,14020088513049399828509),(1333,1153061707440644286),(1334,132507057873052),(1335,8781505965831096737958),(1336,1117019165787865142),(1337,1860056472676556894),(1338,9298082356639026282652),(1339,76170591772478738653487284),(1340,94905288791508336031121434),(1341,544988887064780853),(1342,8121016407),(1343,130857387475107),(1344,16040362147),(1345,819747501359702073),(1346,96718677547955176495046704),(1347,1058467972988494019),(1348,11437260581316170539046),(1349,1144037465285902431),(1350,14094177263506634293307),(1351,119859250716795),(1352,819754099503210553),(1353,105565599555647),(1354,864790095776915513),(1355,98967321780281),(1356,1711436585125814331),(1357,2877980324018797084693),(1358,123159933796447),(1359,2039932),(1360,102762347536949624275869767),(1361,117654254461013),(1362,123159664336981),(1363,123159665344601),(1364,12544200349672429494291),(1365,14130642861308592709717),(1366,27505866598602031528951835),(1367,104465954168855),(1368,38386272807148185243189276),(1369,130857655181387),(1370,314474553411778475074009866281),(1371,96718234826099056934559785),(1372,93694149376118959462752294),(1373,12544348968460132958285),(1374,579425459515964297608292008030),(1375,108203546810446375008264233),(1376,14020088513048594579485),(1377,968378385838825625),(1378,96718530190178667869995049),(1379,12416131160),(1380,84630378686081857726087176),(1381,1878059874593038386),(1382,999917878961954969),(1383,999917329071923353),(1384,119855291048031),(1385,128457223825175199779643500),(1387,12987016787982040137753),(1388,213860716535842),(1389,1015928),(1390,8120868920),(1391,3137851),(1392,3800475178432660226066),(1393,115154685747236362636640330),(1394,1040449724778561682),(1395,15436701895),(1396,14130629347210840154134),(1397,9187442420744721719442),(1398,1787953244006555682),(1399,11363577187812761837597),(1400,12617996333166656921622),(1401,15532708008047558549554),(1402,348489191548201950221914901586512551051352),(1403,131957099847791),(1404,945892580172179104599559045199),(1406,122060556427291),(1407,14020097521898660569173),(1408,9371810782839703584831),(1409,1144031967324389459),(1410,106115221610646),(1411,968380035106267289),(1412,1121514517668749465),(1413,1616859343012642866),(1414,38388007008282537538076732),(1415,1148524020133863590),(1416,1153061708312879291),(1417,1148550411902787771),(1418,855785096552456355),(1419,1121518367435841689),(1420,115154353575221052337217577),(1421,1715941285204574270),(1422,2576076493047298329831722197549077),(1423,1711436585125765173),(1424,96718677764131257345040425),(1425,93090424327065194845323289),(1426,37782916625420250870333460),(1427,107214867234971),(1428,968374537346662553),(1429,4132561623149539852316),(1430,1148520721666203814),(1431,2039892),(1432,1058466322579734674),(1433,1745016),(1434,14093884491596361900119),(1435,8117553791813754781842),(1436,92367097372725),(1437,2804103279580172009500),(1438,106390158162085375443140688),(1439,38388006895682099480059957),(1440,1720444882952659003),(1441,11363757335096324431908),(1442,96718751551107552183230505),(1443,117658147291287),(1444,100065961246871),(1445,114855996598637757629038689),(1446,164382088986652),(1447,14020088499305101877301),(1448,309514329740872988889262284853),(1449,140754602934463),(1450,140754602959063),(1451,7261696920056801952941164018335840),(1452,8633639238578811445333),(1453,140204444491991),(1454,77380439803184168842821785),(1455,140754603040958),(1456,140754603040951),(1457,58487999441028388546279534617965068312),(1458,130857655943211),(1459,9298023808193998979221),(1460,104465954169001),(1461,302091525688108563115014668338),(1462,2292177235816917609947207282769970),(1463,9298167941526634266821),(1464,104466222637219),(1465,37783433354953788840624178),(1466,6896588785367307401765100371026022),(1467,309521886043781438182729097266),(1468,93694149362605961423241238),(1469,128657693171906),(1470,102266796671027),(1471,2039860),(1472,1058466323318268103),(1473,4686035996358868475963),(1474,4686036004055584088123),(1475,71637525768281353465708699),(1476,130857454854335),(1477,130857454854327),(1478,1121520017173307590),(1479,4686036005156035239995),(1480,75264192537638754862809224),(1481,71335294331400890976002211),(1482,8634112153374935605300),(1483,986391685037899933),(1484,999919528363860122),(1485,14020097521898660520021),(1486,140203236507838),(1487,117661100081303),(1488,1121527164602491046),(1489,119860459299015),(1490,13208332681418425950249),(1491,15839617226),(1492,1144052859924340848),(1493,990912328102264981),(1494,1117024664419246168),(1495,131956831363160),(1496,126451958292568),(1497,126458400809073),(1498,127558852534438),(1499,140754603065527),(1500,1445724207110955067),(1501,1067454278904684692),(1502,9445813953359817408672),(1503,66527433334839),(1504,9372026958920352137279),(1505,1153061705091571862),(1506,140754602672223),(1507,103915929772194),(1508,544997684231544885),(1509,66527433515093),(1510,873797844854939794),(1511,121510733455532),(1512,8670956115124821655739),(1513,983092),(1514,126455112474729),(1515,112163139592379),(1517,140754603008190),(1518,104465887043753),(1519,517281374421898209943651869679310793564210),(1520,1040432131384615062),(1521,1040435979809628329),(1522,161083554103324),(1523,1153054011597390015),(1524,1085494516742807721),(1525,869298094726373530),(1526,1071983719337189542),(1527,96718677547956825762471968),(1528,8781690628808310538386),(1530,17046659179),(1531,115154685603103580226994202),(1532,37783433354933995416494106),(1533,140754603008183),(1534,114856808138313647308800092),(1535,114852565098897387008041013),(1536,11275280489),(1537,115154353575222151848828969),(1538,2535603291982257605532311179665449),(1539,1148547113099706558),(1540,864783495552507959),(1541,9445602261634725052576),(1542,544992185666674713),(1543,2974055),(1544,1135019818724311220),(1545,117659959255191),(1546,995408231148339395),(1547,1032514536947269176390071590965),(1548,940902137525071675266087878709),(1549,123159530414173),(1550,14361993299),(1551,123153825914967),(1552,139653010866271),(1553,16643850328),(1554,136354475982937),(1556,136355080044758),(1557,123159664648287),(1558,139654890078331),(1559,15705358435),(1560,4685954937063872380966),(1561,9371999958208074203174),(1562,945858734049547451274579886174),(1563,1612415124798054507),(1564,128658296529007),(1566,864790095776915560),(1567,1116998272785121384),(1568,15637356632),(1569,13208922725547043184744),(1570,15533212478834446688360),(1571,14131259929232520765544),(1572,41210936227049428538480698685536059418),(1573,963886876610732116),(1574,986394983572717723),(1576,108207494967681381326266420),(1577,114855037250882571191926876),(1578,76776087713450685401202812),(1579,12483518613),(1580,1144037463138140328),(1581,127006143709347),(1582,1144052856300494971),(1583,9187478466035421986971),(1584,864791195288543289),(1585,945856919258847435093476982878),(1586,102815478612131),(1587,105565196886077),(1588,14131070750554407780460),(1589,628949711139100025439022383230),(1590,138554573144173),(1591,7261726630617744612908877915062376),(1592,105564391481393),(1593,122610110750914),(1594,1616862092395864126),(1596,123159530381416),(1597,14228791493),(1599,1144051209583673512),(1600,14020606488581078204476),(1601,138554170097787),(1602,139653681725563),(1603,8117553797312386998458),(1604,66527433334837),(1605,76775054641739362137866324),(1606,8121024597),(1609,14020534418892412371004),(1611,9298212981914779746415),(1612,14362927301),(1613,127006345191574),(1615,9371765743541136859193),(1616,100067638714425),(1617,100065759666233),(1618,1711473424000327772),(1620,864790092890742843),(1621,3894668340097589801419176245870634),(1622,8486367067297953923135),(1623,115461271264321231934931038),(1624,108207716346633462725640244),(1625,114856808354486429422420020),(1626,594281949503941185637358157909),(1627,15503769791),(1628,1013431426891743404),(1629,309519165923820844763268423721),(1630,1148538315999994054),(1631,767598994579597709721581092926),(1632,1153061707037991103),(1633,1062978718233223341),(1634,98964167139383),(1636,8855301915235832389696),(1637,1080992568865448047),(1639,105565600006207),(1640,52178243294709244542988366859307597850),(1642,9298023806541174374463),(1643,122060489138370),(1644,1013430327111753878),(1645,1117015867252482152),(1646,102266796236863),(1647,7084387493899240202298),(1649,864793395117137981),(1650,1116998272919437369),(1651,9445602264933595545769),(1652,1013430327178879174),(1653,106663500800151),(1654,140203236311209),(1655,963874786144231579),(1656,1720477324451766382),(1657,1860126296564482158),(1658,819738703185780789),(1659,130857387475115),(1660,9298194964216057405525),(1661,9150593984538440835176),(1663,15704481851),(1664,111228259710937055728861288),(1665,8855301946572114747451),(1666,633893007081312119729128022171),(1667,8855274923878597517424),(1668,114857324674172611166445660),(1670,4686036005154961498171),(1671,9298194964223439454301),(1673,762608846267869440548622639129),(1674,1080962877890748475),(1675,1080966177231274111),(1676,1144046259231162536),(1677,8707921659767035486354),(1678,102816619462819),(1679,105561639608375),(1680,105565331120191),(1683,114852565098909483112341557),(1684,8486367065098930667583),(1685,12214247475)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139e31f859118c5 0x179463d860309dd 0x2af445d453d8cea 0x7642dec5cf0b0a) (w 0x30b433a83270042 0x19d40ef85bc864f 0xb1c14345bd985a 0x7c2de85e70c67)) (q (w 0x14f426e8327065e 0x14c425e849d0a36 0xfac14083b1174e 0x19d418a84650142) (w 0x22c2193c16d0102 0x14f6439888512aa 0x16f643984270fbd 0xc54325c5e5190d))) (q (q (w 0x178c0b68081064e 0x179404043278102 0x1f0c3d98c928cdf 0xa4445c867d8c7e) (w 0xfac2e782870b0a 0x1274140867703be 0x31ec61684650142 0x2e9c337832d1176)) (q (w 0xc9c040816d062a 0x179c1f58632864f 0x28414083270bfa 0x7c0b6831508ca) (w 0x178c040866f065e 0x7459b43278102 0x1c337832f07d7 0xc9e0b68315064e)))) (q (q (q (w 0x16f44e0890d1285 0x221445a88170fbe 0xc022e7c8b310e6 0x173a319c287036a) (w 0x180c2f384ef01f2 0x31ec33c849d0636 0x217a277c8bb0bca 0x22d445988171a4e)) (q (w 0x1f0c3d988b90b9f 0x1a0615a88ba8cff 0x22ec65786990569 0x31ec30185e70cfe) (w 0x30b423280a1093a 0x13bc2f283150762 0x2041d884bd064e 0x5b418a8ba70502))) (q (q (w 0x20dc19a87e4856b 0x22d2277c8791116 0x16244f7467f8b12 0x22d445c88b31836) (w 0x2e9c3378c6d1176 0x5b418a8327093a 0x2824502466f856a 0x2a9c3988cb50782)) (q (w 0x161461785e510e6 0x130c331864f17b6 0xa0418d851b0cde 0xc9c24e8ba70102) (w 0x1a6615a816d062a 0x2f6a3c8c1bd0425 0x238629d87a38bfa 0x1edc3a68c370db9))))) (q (q (q (q (w 0x1df463688b51832 0x1b765538731182e 0x1b74451861306a5 0x2a9c3988c170e66) (w 0x1794470853516fe 0x146c34c866f0986 0x2e9c04082810636 0xad40b68315064e)) (q (w 0xc5432580808503 0x178c22f828102da 0x2060b683150102 0x5b622c8177179d) (w 0xe4419783e90101 0x2f5c14540818102 0x20dc0998a008503 0x218a15ac801117e))) (q (q (w 0xc56466881b0732 0xc6e3f981331051 0x2c02193c3b510e1 0xe6440b43538f82) (w 0x101421c8a0a8723 0x192e02586da87d3 0xb1a337cad30f71 0x6fc1464699835a)) (q (w 0x109409c428d8512 0x16b600f85ac8273 0x282236ec591140d 0xb8429c47318822) (w 0x1f062cd857e8a73 0x122c65c48cd934e 0x250e4d38a5491c3 0x5860bb81610511)))) (q (q (q (w 0x238406883870935 0x5dc1448467179e 0x824aac0a31226 0x118422f80a106ce) (w 0x25be4b7864092d3 0x64408b81c50ab1 0x27061b58ba69313 0x2afc0f3870d0739)) (q (w 0xc640054a018266 0x266a503c45d140b 0x94c0394a0994ba 0x1902505c21b0426) (w 0x16346944a559996 0x299e321863f1782 0x20ec434858d0c89 0x299c5d486111186))) (q (q (w 0xd5c1bb83b68c8b 0x7a413c435586aa 0x1d1c1aa43778536 0x27c23043b78d2a) (w 0x1a56034800a813f 0x1d1e24184810d45 0x209a533cafd12c5 0x2af641b87ef158a)) (q (w 0x2afe42b8bcb10b1 0x2b1642585911099 0x2b4e12082430f99 0x3ea56ac1e70ebd) (w 0x6940934afb817e 0x6961558ac0824f 0x1b44344809d0065 0x211e2108846813b)))))) (q (q (q (q (q (w 0x9ea560cbd717a1 0x2f5a087c27d021e 0x9f615b8a4b06d2 0x17ca27fc0a309fd) (w 0x40a57ecc8d1896 0x146c2df4b3791c2 0x2f6621585f29753 0x1bb44304bf39146)) (q (w 0x3e41844c179096 0xae41804c2784d2 0x30de0f2825d0cf6 0x10125d4cba9116d) (w 0x12f421987d915ce 0x29f44424c3b8912 0x146c5f988b11876 0x3a45584a7d9752))) (q (q (w 0x29f653e88b681d3 0x2ac658a879f0015 0x5c230cc6191499 0xc12526c25d0246) (w 0x82a182cbd705c2 0x7a435a4ba98e12 0x2840df82889877 0x71c3b24c4b972e)) (q (w 0x27764ee8872989f 0x121e00c8769090d 0x21ca3b4c2e519dd 0x1b41284c638bda) (w 0x218411b881884a3 0x203c5e5881098ef 0x31ec5e48abe98f7 0x2f260c48a1c957f)))) (q (q (q (w 0x1932381c7290e05 0x14400547298cca 0x31f6035800a98f7 0x210a643cc1b1949) (w 0x223c44188590dda 0x220e261864c9087 0x18bc31486171081 0x323e2cc864c991b)) (q (w 0xbbc648c3b30015 0x217c5158830992b 0x2a644244c9d8ff6 0x16843264ca790be) (w 0x32e62618992996b 0x2212663ccff1091 0x333645888730432 0x334e42f899b102d))) (q (q (w 0x1c4a61dc6211875 0x1c5c54c82790ac2 0x338614a86170f66 0xdda2b7c56f134d) (w 0xe1c23343778c2e 0x21d467c8c1699fb 0x28ac3868ba4982f 0x168417486528e1b)) (q (w 0x223c0cb882099f3 0x185c5fc4cff90fa 0x342e62b83ec97f3 0x161c4278a9910c9) (w 0x1e1c3148a2f0a9e 0xba43424a2f8f66 0x348e17486549a23 0x11820c3c8e5030d))))) (q (q (q (q (w 0xe44dd8467070e 0x26ee21c80708073 0x1ca692c6691301 0x2bb43794d2d849a) (w 0x2bb611b885e8de7 0x34c37a4d2f902e 0xbc432a42f985f2 0x20344ed87d48deb)) (q (w 0xb2c5fb49db90ae 0x7bc30b82951532 0x2dde23c8b7697ef 0x26c2b58bf700c9) (w 0x1a2c36a86a70d8a 0x12c35a84f50d1e 0x1d343d881e9032e 0xa5430b862b0f6e))) (q (q (w 0x1782032c0270782 0x17860f48ab70d3e 0x31622f80c508cd 0x2ade0f78b0b1749) (w 0x32d2698c33716d5 0x34d653e8d338cbe 0x34de43b859110fd 0x208a69ccc391175)) (q (w 0x2adc41a4b95972a 0x16441e083370ffe 0x21222c8cd37158a 0x4dc4a84ab783de) (w 0x30bc64186ad0b22 0xb94458813787de 0x2b9c06245918592 0x10dc4a68ac5880a)))) (q (q (q (w 0x17942c888849a6f 0x29f429b8d351a6e 0x337435645918a36 0xfe209bcc83026e) (w 0x21cc1e08411155e 0x34e44a887830db2 0x4dc12a8c2f066e 0x16442f288851162)) (q (w 0x29f429b851b1a6e 0x125c3af41379a6a 0x2a4c1e083370efa 0x22ec4428d391886) (w 0x34dc4398c2f1906 0x29f409b8d350a36 0x4de53e85e51162 0x4dc69a853718fd))) (q (q (w 0x179c53e413794fa 0x14dc4248421092f 0x164653e813712d6 0x2e0a356cac5080d) (w 0x2a557c85f1856 0x123402a4ac58226 0x234047811d00d2 0x14dc00880f90886)) (q (w 0x110c01a4c4384aa 0x4466ec26d01f2 0xe0c01f4d358a6e 0x310e6218d348707) (w 0x7f457784f301b5 0x1d3437f86b71576 0x217c5498233016e 0xa6c1c187df1886))))))) (q (q (q (q (q (q (w 0x10442f3881703d2 0x21243fd88850782 0x25ac62e853710e6 0x29f409b85911a6e) (w 0xe0e0f48d1281b7 0x22e453e85e501b5 0x29f409b896b1176 0x296459a40db9162)) (q (w 0x22cc4518c1b110a 0xccc4424137916a 0x21cc4518c1b1856 0x26022c8caa7116a) (w 0x198c4c94a598cc6 0xda4245845e966b 0x15a424186a49887 0x217c5c78d0d0ad6))) (q (q (w 0x142262ec58d1092 0x1dfc48a83f90412 0x18244c9420992ca 0x9dc2a846098d5a) (w 0x1ecc3c387c714c2 0x13c41a4877d0f02 0xa5e14b850284ef 0x21222a8c60914f9)) (q (w 0x163445d416582ca 0x16462c888ba8c13 0xe542c147879172 0x298667f87e8922b) (w 0x21a44108cd50cd9 0x21f446c88ad0fd2 0x19e41804cd590a6 0x33ce67987b099ff)))) (q (q (q (w 0x1182304c6091169 0x12e462e47698ed2 0xf0420889fd00fa 0x22d443988bb110a) (w 0x2b9c62f4c5d8f4e 0x822689c46108be 0x20c467887c500fa 0xf0416b8411066e)) (q (w 0x20c445d88850c12 0x82642487a710e6 0x34d63fd80151175 0x36c3c386030d59) (w 0x9dc442478794fa 0x22ec66588b3116a 0x22e4641884918da 0xde458e864084ef))) (q (q (w 0x1d3439a892d137e 0x27cc0ca87b70f62 0x656208846911c2 0x65258ec3bd09c9) (w 0xf0419b841100fa 0x21cc45d88850c12 0x2dfc3d38849116a 0x310c58e88b900fb)) (q (w 0x146c3c38d3704ee 0x1920caca7d01b6 0x26fc1bc83f909e6 0x1d3439a89650d6e) (w 0x7a419987b70952 0x32941e08617066e 0x228c4428c1b10be 0x22d44398849102e))))) (q (q (q (q (w 0x146c45c8065954e 0xde617883b084ef 0x112452c855104ee 0x65453e849701b6) (w 0x19842d3864c84ef 0x2dac4598b3500ca 0x221430b83370782 0x112445a88731092)) (q (w 0x2df40ca8a7d0a36 0x22e406d8277092e 0x29f42f281950aa2 0x656585895081b7) (w 0x19e422180f91779 0x125e383898284ef 0x154642c8c051111 0x22ea06dc0db1161))) (q (q (w 0xb3c3364707817a 0x22ec43988a30fbe 0x19b642f8849102e 0x36e53e85e301b5) (w 0x174a3c3c5270ff5 0x32c1844b0b871a 0xe5458540cb81a2 0x344065849a81a3)) (q (w 0x2c2e1358c588197 0x2abc45d4b1d84c2 0x2dae4248aaf9172 0x2c2c06581e518fd) (w 0x2daa602c5e701b6 0x257c2ef4c4388d2 0x34f621d866c9a77 0x19b2621c5e71886)))) (q (q (q (w 0x183c424842104de 0x30142f38c4301b6 0x2abe2348aae980b 0x2aba621c1e90845) (w 0x2abe4248c050cee 0x301455785ff0d59 0xdc0608052955f 0xb246778830806f)) (q (w 0x1ec438a827b147e 0x10840f4829b13e6 0x22ec3d388490122 0x14e5bf85f115b6) (w 0x11840298c1b15b5 0x14e55785e70be2 0x102c1fb82e50185 0x118422f8d1315ce))) (q (q (w 0x16144db40c18cee 0x2abc0608052947f 0x2daa029c5e71616 0x22e4029887308f2) (w 0x14c69e86ac8183 0x14e45180c10bce 0x8d402483cd016d 0xf3635b80b68183)) (q (w 0x13640ce832301d1 0x12432083e315f2 0x24b43ba83b50a3e 0x16f440b874d0f32) (w 0x1ee43d887bb0fbe 0x22d42c6879b0f6e 0x11e442487a7162e 0x1ab2074c05310e6)))))) (q (q (q (q (q (w 0x1240ac419d8876 0x1f945fe829b0446 0xc8e5be881d106e 0xc8c2c68cf30f35) (w 0x2124439847901d2 0x16440ce88bb00a6 0x22c445c80530bce 0x3a669980539146)) (q (w 0x22d4224851f00c9 0x1f7a032c8b101d2 0x212442f88171886 0x1ab421d88731146) (w 0x2cd445c85e700ca 0x8c13d405380a6 0xcdc4e640238832 0x8a41e0805f03de))) (q (q (w 0x263441887df0596 0x132c43988b110be 0x36c33a860f0886 0xb3c060406580a6) (w 0x2cbc42f87df1176 0x2dfc0f485e71952 0x19d4307844306f2 0x196029806501b6)) (q (w 0x138a074c2e90761 0x2f1c0958309035e 0x7940bc817b0226 0xd5427a8744833b) (w 0xd2c39b86b500b6 0x259c38086fb063e 0x3401f81a70472 0x1fec1e083370a4e)))) (q (q (q (w 0x21cc4c687df1176 0x7a430b840d0b56 0x6744588b7f0536 0x110c00784cb0bce) (w 0x19d4307806501d2 0x16e424805301b6 0x1f7c19b83df1221 0xcdc1fc40658886)) (q (w 0x17c488870f0db2 0x22141e087df082a 0x25ac45d40e9843a 0x1c2c38680b7185e) (w 0x205c3fd8a2b066e 0x7bc074826704de 0x217c41888850596 0x22c402d8873043a))) (q (q (w 0x2a4c06040e99092 0x1ad4617896b1176 0xf040f4803f0df6 0x1de444288170ff6) (w 0x964102887310be 0x3a41278ca90c2e 0x14c69b884900b6 0x17c14d834a81d3)) (q (w 0x20c444288170fbe 0x9b469b8b7d1092 0x21cc074825504c2 0x16e029805b043a) (w 0x3a612c824f1a31 0x69e0f782291359 0x16c62e837900a5 0x244438580e4849f))))) (q (q (q (q (w 0x9bc13287df102e 0x20c40b281ef0802 0x87442f88490c2e 0xb2437f80e482cb) (w 0x1fec1d881e9007e 0x9640748779102e 0x8740b282050bce 0x22c402980db0c1e)) (q (w 0xa5402d88b50c2e 0x2dfa072c84910be 0x1f0c234871714ce 0x182454986411a1a) (w 0x14c07286611176 0x212442f805b0c2e 0x8a403240e59162 0x217c42481ef0802))) (q (q (w 0x20c2032c4430fbe 0xf040728065049e 0x14c43988b1110a 0x110c136860e80cb) (w 0x2cd410440e58cf2 0x147c424883103de 0x1da469a40e9916a 0x179c5bf8a5900fa)) (q (w 0x22d4424851f01d2 0x16c02980651162 0x1f6330899280cb 0x118437b8091021d) (w 0x15ac3e186ab0e2e 0x11a424184810ac6 0x2a4c6868b8f0736 0x217c14a88bb0c12)))) (q (q (q (w 0x185c45888b510e6 0x14c03e805b1092 0x954135822c81d3 0x19e407285e70c1e) (w 0x19421b807d01d2 0x22e402980db00b6 0x16e137860e80a7 0x88c0bf40658886)) (q (w 0x2aec351407d8092 0x1d543ae809d1262 0xaa415584f309ea 0xd2c0ca84b9141e) (w 0xf0428f89fd066e 0x17c11184150b1a 0x3a61bd8486813b 0x1faa087c1c502f1))) (q (q (w 0x236442a88af1886 0x20020b2c86b1046 0x21fa0bfc5270a3e 0x3b4381416582ca) (w 0x8b62dc88328413 0xb3c1cd8adf0585 0x14e2f18052849f 0x134a132c02919a1)) (q (w 0x27ca073c4a901ce 0x7a423c86170642 0xc8e0d883d08557 0x23aa1a5c5ed102d) (w 0x199c67c435583f2 0xd4e13a835286f3 0x258a1bdc4170e81 0x224c543439b8c2e)))))))) (q (q (q (q (q (q (q (w 0xf7e2198ce887a3 0x29321f1c1e914f1 0x169c64a448783c2 0x86620882188953) (w 0x2de2019c3c70065 0x7a459243c783ce 0xaee30a82ba89c7 0x303225dc24d0975)) (q (w 0x10944e4456b8862 0x560fc80148b23 0x24222dcc47b0e95 0x2d6c1b847018322) (w 0x15562aa8b8686e3 0x349a319c2e10c65 0xcf41f447038c26 0x1c361198a0087d3))) (q (q (w 0x259a127c61d049d 0x107c19947378672 0x2ae31d80aa8667 0x232a1e2ca210789) (w 0x7a465547419476 0x1d2e3128c8c8e8b 0x2db224bc21f092d 0x28ec624476989e2)) (q (w 0x67633d819c8f37 0x165214fc617053d 0xe245d145958c36 0x14640df855f134e) (w 0x12fc30dc64f0386 0x1f962d186610c9a 0x186e2d188830c35 0xaea019c1ed0065)))) (q (q (q (w 0x148407741ed8786 0xaee265801281df 0x4aa03ec1e700f9 0x7e43a243c5878a) (w 0xa7e358829e8e8b 0x302107c4f5041d 0x11ec1ee40c1854a 0x8cc08f404b8096)) (q (w 0x1b8402181fd0402 0x11ee35186a70d12 0x172a370c053116d 0xaac45148558a6e) (w 0x2a7c4248873183a 0x22be1eb81fc9127 0x197c465c5a10c9d 0x2d7a484c2e911d7))) (q (q (w 0x28b42e5496385d2 0x2a841fa49678ba2 0x2d443db874d12ca 0x7e4207847918a6) (w 0x22e445185db0baa 0x21cc24e8849110a 0x169c61749ad8bc6 0x26b433182e90c9e)) (q (w 0x224e3708893098e 0x1f0c3d987170045 0xb3c5c28b4106fe 0x21f4149861d1706) (w 0x8e0f4885710fe 0x1f7a42ac1dd10a9 0x8623c9c85f0f26 0x1dba4d6c6bb0db2))))) (q (q (q (q (w 0x14dc0cec26b033a 0x77c17289049393 0x23c046806900aa 0x110c29b8011006a) (w 0x19e407280f904da 0x22141e089ac80d3 0x127430b887303d2 0x241642486e115b6)) (q (w 0x22c202dc53700b5 0x3641ce4905920a 0x190c492821881b3 0x175445d8a93110a) (w 0x127426584bf0046 0x1bdc1ea49258892 0x1c5c20c83770d56 0x120424187c30f66))) (q (q (w 0x32b45c18b850c86 0x249446288611186 0x132c24e84490046 0x178c2ee85d5097e) (w 0xfc4e487fa8047 0xa6c10c8755129e 0x7e445c88850fbe 0x1a60fc8069001e)) (q (w 0x221445a841113f9 0x22ec03485db0baa 0x22c42f185dd10e6 0x212425f849d0046) (w 0x8e3708893120a 0x22da034c56f0ead 0xbc447544838046 0x3b435e804c8adf)))) (q (q (q (w 0x7d44b884d30d12 0x28c44df893b03ee 0x1d344b286b70eea 0x185c37687b70f76) (w 0x7de20784790782 0x8622edc48316fd 0x11e431587b712ca 0x22da2eac5d5052a)) (q (w 0xba446545db8bb6 0x187446c45dd8cce 0xcb42ed46e18c2e 0x25b41cc48938be2) (w 0x3fc0648c4a9197 0x40c53b8c4a920b 0x2496466857314da 0x306c45988cb0c31))) (q (q (w 0x2b6c458885f1856 0x17c42ed88bb124a 0x131c2f1889316fe 0x2c6c60c48939126) (w 0x87c1e648cb8c22 0xf3630881e705a6 0x22ca49dc5ad1229 0xe624b8c8b51466)) (q (w 0x217c615860913da 0x184443984791162 0x157a4d6c8a31176 0x63c25489c986d6) (w 0x25c445844a98b4e 0x12a627584a892e3 0x1c0c3dc879912e1 0x228c25488b51166)))))) (q (q (q (q (q (w 0x224c2f885db10be 0x26b445c44eb9172 0x13ae40b889309d6 0xed41a4851f0ef5) (w 0x178c275477b8b0e 0x87c06c83cc89d7 0x28414740d983ce 0x25c6609808a9127)) (q (w 0x24562c189151231 0x13aa48cc6111175 0xf043a944eb8bce 0x1ecc57f88b88ea7) (w 0x332c253863f0f86 0x21cc61688bb18da 0x2d6445c49ad9146 0x273645a88b11146))) (q (q (w 0x29124fec9690015 0x14840e886130b0e 0x217c3fd88b91166 0x2ba430c4a019162) (w 0x28ae12a8b2c9443 0x26da18dc31b1861 0x129c23c858d1556 0x22e445d88b1116a)) (q (w 0x12a42f188a310e6 0x26b24dbc5f10bb6 0x2dda4d6c9b70bc6 0x230c419861303ce) (w 0x1b6a516c819117a 0xfd426980d50672 0x1dd4025819715e2 0x1edc3dd874d12ca)))) (q (q (q (w 0x11e420783c10c5e 0x2dfc54f82870522 0x127461782f5145a 0x31b433182e30ca2) (w 0x7042f188731146 0xb8c32781c51456 0x176c4db89ad0cc6 0x12e2f384eb0be2)) (q (w 0x84c56085710e41 0x17c42ed82df04aa 0x1c44107419789d6 0x1acc666853d0eba) (w 0x88439b8aab146a 0x1fec0f38611094e 0xf0440b88311176 0x2bd2107c479081e))) (q (q (w 0x79429b8aab147e 0x19dc45d820f094e 0x83e45c8479081e 0x12c2f181971162) (w 0x65e43988a309d6 0x22cc45d84a71441 0x85402c8197081e 0x176c27582df04aa)) (q (w 0x65e43988a30be2 0x65c439820f1145 0x22c4275804b0bc6 0x12c2f885db065a) (w 0x564315404b8bce 0x12e025888482b3 0x2c03583410811 0x83e0e18216832f))))) (q (q (q (q (w 0x96c19cc2eb1585 0x2c17584fe89a7 0x4b40d6894289d7 0x2704275853d9312) (w 0xe4e1c9832e89d7 0x241404484030ed6 0x24ec543846514a6 0x25da317c36b1382)) (q (w 0x2e4c202472180da 0xadc2ac8ae7038e 0x24b432247378322 0x19163128aff0f62) (w 0x24ec689849d1176 0x1c8439b89058ac2 0x10ec137862f032e 0x2a7c31288a30096))) (q (q (w 0x18be0d88914832f 0x28c0c789a7143a 0x1cde005872189fe 0xa1c163c1b1058d) (w 0x63c2af81c712ef 0x270449d84650142 0x2ac24d6c62506d6 0x287612c89b785d6)) (q (w 0x12c50e83410f69 0x6ec0bc47b5800a 0x144c48559158a 0x180c4db89050322) (w 0x26b439b87b50c0e 0x228c0258197001e 0x2e4a0c8ca9f0c4a 0x26b454f4197934e)))) (q (q (q (w 0x1014573845e8e6f 0x24160d7812c8f6b 0x155422f49ad9a3a 0x13aa4dbc93b08c2) (w 0x6b409644eb935a 0x14f64db853c935b 0x12743228561032d 0x2c27588bb0a7a)) (q (w 0x189445187210e6e 0x179c4398191153e 0x65e5a484668323 0x26e2104c2d30411) (w 0xbac5b444eb98ea 0x19164e688728a7b 0x11820c8c1910bc6 0x275a390c46716f6))) (q (q (w 0x30b415a8c6f08f2 0x22fc29687fc856b 0x108441f417f82fe 0x6bc22e89148e6f) (w 0x71c4d3855f02e2 0x3c10981bf0372 0x19140a0821700da 0x12c0c8805304b2)) (q (w 0x179c68c47fd8bc6 0xbe23fec1910ffa 0x87c075802f0336 0x12cc1e389e30a0a) (w 0xa4c12782791062 0x205c167861d0b1a 0x1c2c3bf87170d3e 0x1f143e187cb0dfe))))))) (q (q (q (q (q (q (w 0x22d45be8849151a 0x135a017c85f1162 0x217c67880ed076a 0x1f5c114882881d7) (w 0x3ac3ef419b90ae 0x3ae4588609116a 0x146c2a0802f1175 0x179c30788a30c8a)) (q (w 0xbe341843b04de 0x21cc451841f01d5 0x14c24e87fd005e 0x178c224804b0322) (w 0x64463f402f9176 0x3274424402f805e 0x6460f3842281d7 0x205416981e70181))) (q (q (w 0x2174456882f0fba 0x2b9c0cb40c190e2 0x1f5a0cbc405080e 0x190a114c41f085a) (w 0xce2127c4e71a52 0x177c40b42f984b2 0x1f7c1c887b70e9a 0x228c42f88b908f2)) (q (w 0x12c2f185e705f2 0x64440b42f990e6 0xe6219cc8310fbe 0xce442f44d79a76) (w 0x1f0219cc0c11172 0x1ec449686430592 0x11e442f86110732 0x14162b088ca89cf)))) (q (q (q (w 0x20bc341c2d3119a 0x1f2e56d84e710ba 0x215c414868310f9 0x249424e87cb0d07) (w 0x1f2e2f185f116fe 0x8221c8c39110bd 0x21f4407819b054a 0x215c43b87d71052)) (q (w 0x230a0cdc0c10672 0x20cc3f088190322 0x3040cd887510c2 0x1d7c457862a8183) (w 0x87c49e87b3129e 0x217c0f382a505a6 0x6466178adb1062 0x30421d8b7f10e6))) (q (q (w 0x12c2f887cb185a 0x179c17c802f0bc6 0x135c3e840c19176 0x14f20cdc4791012) (w 0x2ad440a420984b2 0x184442e882f0ff2 0xce623c84d685f3 0x1f7a29ec5270e19)) (q (w 0x1f8a386c8a30672 0x135c3f087cd0a7a 0x27444d744d788f2 0x206c0998527141a) (w 0x135c40c87ed172a 0x30442f819b05a6 0x135e17587c08337 0x22e45bf870d165d))))) (q (q (q (q (w 0x134c45d885f0bc6 0x139c34144d38096 0x127445d88b905f2 0x10ec0cd42f9924a) (w 0x228c45d8b2f0322 0x134c45c82f9185a 0x17c42f18b7f0bce 0x306060802f0096)) (q (w 0x218a0c8c4790721 0x21dc45387e30bbe 0x1d344968b750c32 0x1f4a0cdc7b70f62) (w 0xbe664584210672 0x2b0a19ccc171185 0xe46036820f841e 0x59466a8505134d))) (q (q (w 0x321a269c2c90722 0x1b40b28cd50336 0x50410984d3042e 0x304029849d04b2) (w 0x178c2f38b7f0096 0x1b412d820e8337 0x1cdc17c8846841f 0x66c62a820f02ca)) (q (w 0x179c5bf804b0182 0x166c2ac41658bc6 0x21041a9837702fa 0x1c5c60c8d090ac2) (w 0x22ea0cdc7a70f66 0x66c3e182f98f5a 0xbe20cdcadb0f4e 0xbe664287b1125a)))) (q (q (q (w 0x66c17c8c8715b5 0x5945bf802f0be2 0x14c24e85e70bc6 0x19dc322402f8182) (w 0x15fc1478795060e 0x2b0c0e281b7037a 0x178c02582550426 0x13fa060c02f05be)) (q (w 0x24ec4e0800b05c2 0x12c060802f1a26 0x79429b80ca82cb 0x66e32280cb8cee) (w 0x22e423c89ef1175 0x157c17cc5610b0a 0x13fc005836b1202 0x134e45182e1031e))) (q (q (w 0x5944db82e104f9 0x344c0658165805e 0xbc2f1826b0182 0x304689819b0096) (w 0x12c01785e304d6 0x15fc17c8b928197 0x127445184d305c2 0xbc2f188730337)) (q (w 0x2f1c14340cb8196 0x5ec0e181bd0276 0x14dc21d800f02f2 0x9ac322876f03ca) (w 0x12c01785e30196 0x178c0b240cb8bce 0x178c01788730336 0x4ec17087c08277)))))) (q (q (q (q (q (w 0x178c322813b805e 0x26e409987fe82cb 0x20c43db877f0a0e 0x30bc61688bb1926) (w 0x181431982911162 0xcc40ef80d10a36 0x5840508c5f0936 0x59433b804b1a26)) (q (w 0x3042f188b9005e 0xbc170813b0196 0x21d418d887681a3 0x1dfc3ba8b57056a) (w 0x31ac65787c50f92 0x22ea0b2cc2d02fe 0x5fe1488c2d0cfa 0x1024183806b01f9))) (q (q (w 0x7044b386030c0a 0xb840ef82b1051e 0x66e33b80a3051a 0x4bc4b3851b1865) (w 0xabc0968c651502 0xb840ef818b050e 0x66c005427d82ca 0x5fc143419b8682)) (q (w 0x30520bfc5850382 0x15404584650806 0xac414180fd06ce 0x1814319830717ae) (w 0x5fc0e489670c06 0x66c00382e103be 0x179c45c827d029e 0x34424e81650cee)))) (q (q (q (w 0x304017804b0022 0x30609d85e30196 0x160a065c1c50abd 0x802068c01d0036) (w 0xed4469413b8092 0x24b43ba8c3509a2 0x21220a7c7b10f76 0x1e9c23c814f13e6)) (q (w 0x53e45188731172 0x1afc0de81c51391 0x596172879f0426 0x19140b2841f029d) (w 0xbc58e88731146 0x12c0608053093a 0x43a0a7cb7f0bc6 0x14dc21d8967001e))) (q (q (w 0x19dc135876f03ca 0x304017814f18b2 0x1942017c5e70096 0x130c1b885ff05de) (w 0x43e17186508183 0x30432f8cc10ca1 0x12c01784c300a6 0x31b450088b4805f)) (q (w 0x79c10f81588097 0x184463486408183 0xcbc1a1876a829f 0x5960058a870916) (w 0x2a1c47083231985 0x6b44c4417f86d6 0x40c0b287011286 0x2c8a0cdc91308be))))) (q (q (q (q (w 0x292c0b2427d83ce 0x25ba0b2c8e11792 0xb840b242838c22 0xd420b2c48b17ae) (w 0x1f3c4088783066e 0x303c2a742b59962 0x22d40f3809c85f3 0x22143ef83c1056a)) (q (w 0x9d4224809d9162 0x20c445d8873185a 0xc6e1358ce6856b 0xd429d816f060d) (w 0x39413680f90886 0x6144fe40358cf2 0x1faa0b7c9130316 0x224441e8823066a))) (q (q (w 0x6e42e8435190fe 0x208403e87e886e3 0x1a62269c88f10fa 0xa3c14381750142) (w 0x20a273c1c1038a 0x23844b444ff858e 0x141e3088b0c8a0b 0xa3a293cc450f6d)) (q (w 0x311c127453d968e 0x190c4b68a56849f 0x177e14885d18c22 0x3a322c7871161) (w 0x19d429b819d00ca 0xf040f38194833b 0x20c444288b1102e 0x30b445d8c39185e)))) (q (q (q (w 0x224c34c41958c8a 0x18f61e0863c8cfb 0x1a0e14382910095 0x134e43482d309a5) (w 0x31b4665814f1171 0x1486290869c829f 0xe120a7c14f1175 0x1c244988a6101d2)) (q (w 0x255c20a82a30542 0x20ec41087e909a6 0x223c43e88d910d2 0x32cc4cd8cc881d3) (w 0x1f0c3d983151432 0xa9403e42a194aa 0x21ac41e88230fd6 0x346a151c87f1122))) (q (q (w 0x157a18ac9cf1382 0xe161b481c7037e 0x25da1b8c1c706e1 0x347c1504415861e) (w 0x30b441888b91176 0x166c536855a8543 0x7c245810289a7 0x1a644c4800a8207)) (q (w 0x2845e8817f058e 0x5fe081816112aa 0x6c43b285550519 0x15564d381c70b06) (w 0x178c017810302fe 0x5bc341455b8bce 0x23840c286828b07 0x58467785e30b06))))))))) (q (q (q (q (q (q (q (q (w 0x53a2c1c02f0ab6 0x178c2f385830592 0x1f1452a414f8ab6 0xf0435b8d1f0b07) (w 0x20c46178c2d110a 0x53c41881e71176 0x178c4398b7f0ab6 0x11741638314829f)) (q (w 0xa1c14780a108b2 0xc541c28554862b 0xc562f185e7031e 0x32bc3e187b30b9d) (w 0xc5461688b91176 0x179c2f1814f093a 0x19d429b8064829f 0x2cdc2b988cc862b))) (q (q (w 0x15560a7802f070b 0x156e0b08b470429 0x22c41e084110581 0x2cbc3228c2f110a) (w 0x270c1098059025e 0x8242aa82eb04b6 0x51c1978a048583 0x13a410d83b908b6)) (q (w 0x2bec5a3860709da 0x19d41a182c10ab6 0xbac4aa8161029e 0x141a160c5e3005e) (w 0x1602197cc671a72 0x139c2e5838f09fe 0x584050834383ba 0x14dc33a85e70bc6)))) (q (q (q (w 0x13a40ee8b9088b7 0x19d42308afb0386 0xcba274c3150a6e 0xb2415184e908d2) (w 0xc540078adb08b6 0x53c2aa85e70be2 0x24ca197c2c1005e 0xb04197845b8c8a)) (q (w 0x34e41f342c18aaa 0x191461788851162 0x12740a784d7165e 0x2e5a197c2c10412) (w 0x29b407482a30bbe 0x23340c782c90ac2 0x2152074c4490f82 0x178c2738343061e))) (q (q (w 0xa8e0ee85370bce 0x5d442a81af0b01 0xdc40e181c70772 0x3c0ee80e90546) (w 0x178c2658537062a 0x12740a786750bce 0x3a6197802f0582 0x29b42e882911895)) (q (w 0x1f0446682c90ac2 0x22e445d8611049e 0x53c2f180e90c8a 0x3a619782c1093a) (w 0xa3c18380f9168d 0x257410981bd036e 0xbc33c82df04aa 0x77608182b4829f))))) (q (q (q (q (w 0x2f5c01081e119fd 0x584050803503ba 0x67445c826b029e 0xbc07485e30bce) (w 0x5960b2819a83bb 0x22141e086b70b05 0x5946168c2f1176 0x20c40f381dd0592)) (q (w 0x178c0178873033a 0x3a40a785e716fe 0x18440b2809c8337 0x21cc41882771176) (w 0x178c45c802f0892 0x9d4074814f0bce 0x5960ca8872813b 0xbc0cd809d070a))) (q (q (w 0x3a40a785e70bc6 0xc6c0c78164813b 0x1f7c19a8291050e 0x21cc4188035110a) (w 0x1f040b240358cf2 0x2dfc2f18035033a 0x27424e82e10bce 0xd601780e9029e)) (q (w 0x5fc14882090095 0x23840c285e7050e 0x178c25e84370f6a 0x12e017803505d6) (w 0x1fa40068427052d 0x236443e8c97100a 0x34e4281409d9186 0x1edc3bf8c2f1162)))) (q (q (q (w 0xa4404e86450c56 0x8241758645050e 0x13b46168c2f074e 0x3ec025867509a6) (w 0x11a419885e3162e 0x1ed44708185091a 0x12f45c68ae7086e 0x5fa025c02f006a)) (q (w 0x116a04ec2a1189e 0x65c04e831509a6 0x123447081850096 0x1ed457384690916) (w 0x2e3421b85e70bc6 0x12e01a802f097a 0x2f5c0c282e1050d 0x12f43da848b11c2))) (q (q (w 0xbc01a84370096 0x8c25e8052806b 0xbc2f88b7f006a 0xf7402487de8047) (w 0x12e17783b0806b 0x8c01784bf00a6 0xcfc490800a8047 0x14540e28510805f)) (q (w 0x22ec615866a80a7 0x22ea04ec873110a 0x21da074c8b30cfe 0x16941d940fb8b12) (w 0x25540118a870016 0x14d40a18514829f 0x5fe1d1802282cb 0x22ec09bc1371171)))))) (q (q (q (q (q (w 0x5fe49d817f032b 0x5fc2f1814f0329 0x34ac40b414f8bc6 0x65e34c8c5a82ff) (w 0x2b94202860300a5 0xa1c34c8c5b0337 0x179c2f180a102de 0x24d20eec91308c2)) (q (w 0xc641c3849b0a02 0x2dc20f0c00b15ca 0x7740f085e714ee 0x53c2f1895516de) (w 0x76c0b941dd8046 0x32420f0c26b0286 0x24ec22f8a870aa6 0x8264aa80230746))) (q (q (w 0x178c0a789550335 0x2be447a419b8046 0x306c27b841f05b6 0x93e2a788a31062) (w 0x80426c84ab0c95 0x107c16d83b513ae 0x228c45a883102fe 0x93c1ad845f08d2)) (q (w 0x24b43ba80331166 0x1ef402c86ff0f12 0x1edc3dc87b10f76 0x1dc21d8c93080e) (w 0x5e445d800f1172 0x290429a81db0b0a 0x4b41e2887304d6 0x4641438291055e)))) (q (q (q (w 0x24462d818b0292 0x66c0808b7f02c2 0xbd41048c2d18da 0x7742f1814f0bce) (w 0x29dc14540338046 0x8c298898e8203 0x117c2178052829f 0xe541c685cc82c3)) (q (w 0x284289849b036e 0x53c18b84670b3e 0x8c298800b02c2 0x14c44cc85e312aa) (w 0x1462019c0330046 0x70c5da414f8386 0x77601980230337 0xcc230893b134d))) (q (q (w 0x24ec48042098bc6 0x28c142800b150e 0x8262f180330412 0xe1c1b78317029d) (w 0x8240e3846708c2 0x4da0a7c0230066 0x28c0e1851915ca 0x22ec01981c7029e)) (q (w 0x4de2f180230412 0x179c62d89050745 0x77429a81370046 0x16b44de414f8046) (w 0x179c62d812d003e 0x4dc0a780090046 0x178c01181dd0a6a 0x53e67e89f4826f))))) (q (q (q (q (w 0xcc01185310335 0x133c3204033826e 0x77600e8a74826f 0x53e051814f1225) (w 0x2c1b585a50ec9 0x2c1b587648413 0x2f2419183a2849f 0x40c59b82091226)) (q (w 0x40e01180330bc6 0x2cdc1d181af18b5 0x40e08180330046 0x20c43fd8611026d) (w 0x4de40b885f1176 0x2f040d7cc711489 0x31b46168adb026e 0x8260748137930e))) (q (q (w 0x4a40d981d70522 0x6dc0a681430afa 0x6ce0c285e70be2 0x139c0b9826f001d) (w 0x96c5cf42778376 0x9dc09b821b0426 0x179c2f882910d32 0xa1c01185130b0a)) (q (w 0x178c4708185091a 0x241c09441378066 0x4dc33c81d717ae 0x23840cd81b30afa) (w 0x53c57281610916 0x178c01180530bce 0x274a09bc1030066 0x181410481b385d6)))) (q (q (q (w 0xa4408185350be2 0x82601185e30bce 0xa34529897115f5 0x180c3028bbd0366) (w 0x14d400880330bfa 0x4dc10480230bce 0x9de5728b8c8413 0x9dc10481d70a09)) (q (w 0x179c0a781290016 0x8c09b857d0a6a 0x4de01985e30206 0xdbc22f848d032d) (w 0x5e20cbc00903ba 0x394096826b001e 0x6ec1438197035a 0x179c2f1819b132e))) (q (q (w 0x65e0a4818b18b6 0x20f2104c0e90c81 0x24b4104886b1686 0x189c3db87b10dfe) (w 0x139416484691172 0x6cc1de82870c66 0x1814096801f035a 0x4640cb85350bfa)) (q (w 0x2dfc6368c5b0316 0x40c61680230bce 0x40e09b80330bc6 0x45428981c7050d) (w 0x15cc2ac41138226 0x4562cb8b370312 0x6ac191859f0b95 0x58400585050cea))))))) (q (q (q (q (q (q (w 0x14c40198115029e 0xa1a096c0230206 0x4b429881850336 0x4540a7800b0a0a) (w 0x266401980230206 0xce01181030a62 0x1bfc439817f0f25 0x3ec43c41038f6e)) (q (w 0x20c44ab87de81f7 0x7042894115910a 0x24b4340412d837a 0x6dc28941378f62) (w 0xa44143414f8376 0x127409b88b91902 0x326a0b0cc2d0066 0x25840b089d315d6))) (q (q (w 0xcc0cd84bd025a 0x258459841618046 0x6262d2818f0abe 0x586011819b02c2) (w 0x4b40cd896115c9 0x8c0298197898e 0x14a0b0c1610066 0xa3a0d6c4c715ca)) (q (w 0x140465b8961140e 0x8c2be80810066 0x4dc2e741b382c2 0x84a09bc8b9185a) (w 0x143c09b860505d6 0x5842f3849d0366 0xa320b0c0330046 0x63c2af845d0c5e)))) (q (q (q (w 0x5840c7c3a30b4a 0x44a0b0c0230066 0x66c62d818b0cfa 0xa1c17581368227) (w 0x316c0c5818f135a 0x5840898535093a 0x178c01180330bce 0x19d420a85ca8227)) (q (w 0x6b42cf812d029e 0x4de298819b000e 0x2c0b0c12d12c1 0x179c2f1819b026e) (w 0x8c01981130a62 0x4dc0cd8188826f 0x266401181130a62 0x44e01181130a62))) (q (q (w 0x32043d88a731165 0x326c1a884ef1172 0x30b424e829116fe 0x44c07280730bce) (w 0x8c09689610066 0x14c0d68ae5050e 0xcc0cd812d12c2 0xefc1cb40738046)) (q (w 0x26b4017832b097a 0x116422e8bd70afa 0x2462d828f050e 0x258408985e700e6) (w 0x8c019819b025a 0x11741b3828080e7 0x4de17085010632 0x29143df832901f5))))) (q (q (q (q (w 0x22e414881cb06a2 0x337445a8633060e 0x12745058b7f0c0a 0x14d4008851b185a) (w 0x12f42f3807318da 0x8c01982e10cf2 0x841cb84dd0226 0x143c18b84650142)) (q (w 0x15f40408007026e 0x44c011803300e6 0x14044b040fb91c2 0x75c07d800b067e) (w 0x44c01984bd05c2 0x14d42f381290afa 0x131a07dc02300e6 0x4a6003813715ca))) (q (q (w 0xa34148866f1925 0x22e4094800b0146 0x44c01980fb1176 0x2046368535185a) (w 0x3ee01180730afa 0x181462d89ad0c65 0x44c2f380fb0bfa 0x178c01180730a6a)) (q (w 0x1cc2f1818e80e7 0x18fa039c0230066 0xc1207dc61113e2 0x77c4c2838f09ba) (w 0xcc02981970b3e 0x8c03985310cee 0x1cc29889990226 0x12e02580338046)))) (q (q (q (w 0x28452980ff010d 0x44e306808480e7 0xcc094c2ef1739 0xa4408141378046) (w 0x2dfc30982871832 0x40e63688b91166 0x294c03980ff0225 0x40423240738142)) (q (w 0x40403981028203 0x4b42f381430022 0x144432783170a26 0x16a417784a90016) (w 0x4dc26180750046 0x2f6a025c04b0066 0x12c32b807385de 0x265a025c0330046))) (q (q (w 0xbbc0b040758b52 0xcc01180750096 0xcfc2d48a7e8097 0xbbc3d140758012) (w 0x12e01980230096 0x8c33182e317b5 0x16a45c541018066 0x40402580330046)) (q (w 0x297c3058bda8207 0x12c17680230206 0xcc19680330202 0x4062d2855e8097) (w 0x290a081c36b1351 0x51412c8ba1038e 0x4de18b80528227 0xea20b0c33f00a5)))))) (q (q (q (q (q (w 0xa9406041898b4a 0x62e27188488183 0x14a0c7c59d1239 0x741fb41979932) (w 0x6b6062836f0e42 0x17a425f868500e5 0x61414041b38bca 0xb8c5e7848f08b2)) (q (w 0xe5c5eb828683af 0x15f40b08137025a 0x75c17184bf077e 0x17320d9c1b30bd2) (w 0xb1c0ee81d78776 0x53c14782870142 0x196432485ed025a 0x6cc2ce8a250cce))) (q (q (w 0x65e0cb8129097e 0x11640c282810d09 0x6165e7848f0922 0x2f5c0ed81690041) (w 0x5a62be8685072e 0x6ce40a89b31039 0x119405085e902d1 0x16a41df8ced062e)) (q (w 0x2f6c0c281970a7e 0x5a62f284bf05de 0x50c0b4833f0a31 0x65c2f2853f0b52) (w 0x5a464c8cec82d3 0x4a40cb85e50a7e 0x284537802082d3 0xc6423283970a1e)))) (q (q (q (w 0x33dc14740818102 0x1714040845d062e 0xbbc49f85c70b82 0x2060b481970b3a) (w 0xa341b785ed03b9 0x2c33380a3139e 0x5a404085e9144e 0xbbc0b6408180ea)) (q (w 0x17b461f40818102 0x1794299851b0143 0x2040cb86cb05c6 0x1a12040c4a902d2) (w 0x21a2051c64f02d6 0x20fa0b4c8530586 0x1c5c0b488f917f2 0x1e6c46a41698f66))) (q (q (w 0xbc440b83550bf6 0x64c05182c905d2 0x294493801b017e 0x17b400384650122) (w 0x14fc676833f062e 0x146c25f8c2500ea 0x2042f485e50b52 0x233c0ea88d48147)) (q (w 0x31b42f9888d1156 0x11a42488c83184a 0x1274040851b0146 0x17ca051c5e5097e) (w 0x144c0a188b7130e 0x179425f8c250b52 0x16a41d440a38146 0x179425f8cda82d7))))) (q (q (q (q (w 0x5b62f288b70a36 0x2120c2c6670749 0x17b41388447017e 0x5341f680a51826) (w 0x144c5d584650626 0x4400381370a22 0x5ac040808582c2 0x5b40c285e5097e)) (q (w 0x20c2052c0a30b3a 0x17dc09bc7fb045e 0x6a40e4814d116e 0xeec4b385cd0c92) (w 0x2945e7848f03b2 0x12fc612816d02d6 0x28e051859d0bca 0x193417485e90d09))) (q (q (w 0x2962f285a9173a 0x10fc3f341618146 0xd2c1f68169081a 0x315c16482e905e2) (w 0x1184048851b173a 0x22e20b4c5e50bd2 0x5b663687b3194e 0x17a46418c6d02d1)) (q (w 0x20422f847702c2 0x344432641618146 0x30a20b4c5a9173a 0x5862f281610912) (w 0x193433385e50141 0x28c0b0859d0a66 0x32842fb40a18a36 0x65e39d88b682c3)))) (q (q (q (w 0x22d20d4c19b0ca9 0x17da0e4cc230a52 0x66c5ce41d5908a 0x14a050c0a10146) (w 0xfac12740a38716 0xcfc2f4800706d6 0x115c04085e50146 0x1d603a80a10b46)) (q (w 0x4043d481bf0ed9 0x1db42e085588147 0xcfc1d581c3037a 0x28e2d180a306d6) (w 0x1d40c283af010a 0x168c04085e508ae 0x70c1d540758142 0x301c1e88085867e))) (q (q (w 0x1d6050808100ea 0x12fc5438085180d 0x1d605080750912 0x20603a84c30149) (w 0x16a40d682ef1491 0x130c66c83df067a 0x2862618128810b 0x20603a80850101)) (q (w 0xcf40d683e5080d 0x7665a48b98810b 0x65a104c0a100e9 0xfb429985ed081a) (w 0x118423b8c570336 0x292426185e508be 0x1d42ce88830cce 0x14620cbc0810412)))))))) (q (q (q (q (q (q (w 0x29240e184c3010a 0x824040859d032e 0x10cc685408180ea 0x335c05284891272) (w 0x1d426180a107a2 0x17040c340858102 0x117c230819b06d2 0x29660383d10b46)) (q (w 0x2942498a6d134d 0x2142618c070142 0x1d603a80810c36 0x22ac467877b1181) (w 0x31b42f9888d1192 0x130c25f8c250bd2 0x2062f2807511be 0x21640c82250bed))) (q (q (w 0x2182050c8e30bed 0x77c4b340a592f2 0x32220c3c5a10cce 0x217c0cbc8170a46) (w 0x93e2f682099162 0x93a138ca391161 0x29f425f818700ea 0x22dc04080750bca)) (q (w 0x30945d640818bca 0x93e03a85e5030f 0x179413bcc2504e1 0x1034138428180ea) (w 0x20403a82810f6a 0xa2e2d089ca850b 0x17cc2fb852318ed 0x199c4c08160851b)))) (q (q (q (w 0x1794612824f051a 0x5862f680750102 0x17943428991143d 0x148c21588a4849f) (w 0xa2c47180a10bea 0x12440408075049e 0x103414640a1850a 0x20403a80a10d5a)) (q (w 0xabc04140a182c2 0x2841428bcf05c6 0x10341bc8bac8107 0x179405080830d5a) (w 0x17b40b0808100ea 0x106c2fb40839666 0x58629185f48143 0xfb2127c8e30142))) (q (q (w 0x86c139807f087e 0x1b7c0e2821319de 0x93a03fc9cb05da 0x24e422f807f00ea) (w 0x179404080830912 0x122423b83ec80ff 0x1fe2f6807e849f 0x117c49c8c57049d)) (q (w 0x282139c0810912 0x9cc2068a3918ee 0x1fe041807f00ea 0x1fa050c6651969) (w 0xbe41a4407f8bda 0x13c430985870ac6 0xa1405088ce850b 0x232446088d5111a))))) (q (q (q (q (w 0x17a403a85e500fe 0x20c244845f06b6 0x19a4087407f8102 0x29c451c80848143) (w 0x284139840d0bda 0x1fc69280750bca 0x233a042c0830102 0x235444682850bba)) (q (w 0x1fc04288c91182 0xd6c2f480750bca 0x204041848908be 0x122422f8ae707be) (w 0x1fe04080750106 0x206358869b039d 0x1d42f284c304ed 0x2fdc4194083897e))) (q (q (w 0x21643088c31096 0x20e2f28083116d 0x1fc2d385e914b5 0x348a050c5e50106) (w 0x284041807f0b4e 0x29605288328143 0x246a087c4a900fd 0x73e03f80830b32)) (q (w 0xd0449582f103b1 0xf4403a86ad086a 0x1fc04185991492 0x28605081cf0502) (w 0x43c62b8903049d 0x284244845f1272 0x179403a88df0106 0x1d42cc872880eb)))) (q (q (q (w 0x2ccc041807f0142 0xba42d3865280eb 0x20e261818680ff 0x28641884010229) (w 0x17da087cc410a25 0x1e146404115984a 0x170a0c3c6130a9e 0xc5c390416f82de)) (q (w 0x31c411f885e839f 0x22d445187df0ff6 0xbc40a3821a83b3 0x8fe5ea85f4828f) (w 0x22dc127cbd50be5 0x73e0e7846684e7 0x14ac13bc3a90ff5 0x16a467d88b50a36))) (q (q (w 0xa0645b80750986 0x1d4142c8db1759 0xa0645b84c30502 0x9da145c07510e5) (w 0x22d428d852b0b52 0xa5e29a816a84ef 0x1782150c1431741 0x205c3fd88310596)) (q (w 0xa8e1e088490c42 0x151c2a5879902ad 0xd7c3bb89530e4e 0xa4c50883b50596) (w 0x228c3fd8c711062 0x21241518621102e 0x2d420abc85f16fa 0x205c45c83b51836)))))) (q (q (q (q (q (w 0x2212151c8491146 0xa8c32b8bfb02ae 0x55e552849d052e 0x259410589750cd5) (w 0x179c0ab42978e16 0xa0402580230986 0x22d4459828b00ea 0x5ae299816a82af)) (q (w 0xa0617787570bdd 0x16fa151c90f0fbd 0x5ac45b87fb0a5e 0x55a0b5c15700ea) (w 0x176a140c0750502 0x1d446d8281051a 0x22c2140c4c302d6 0x236c138428d8a46))) (q (q (w 0xabe03a84c302d6 0x18ac07382a70169 0x1d544b287b30ee6 0x235423c82190c26) (w 0x22ac44688671182 0x127414582af1192 0x17ac0b584c311b6 0x2e22073c0750502)) (q (w 0x39c01188eb0a62 0x39e03a81570b42 0x39c0c282771795 0x130c44288b70516) (w 0x193a041c08302af 0xba415982870382 0x237c5e5416b8cba 0x6c406482c48433)))) (q (q (q (w 0xc041838bd70572 0xe3c2e58ac70193 0x168433381df14fa 0x39c17480830eae) (w 0x130c0ab807511b6 0x22ac3cb88ce8107 0x177446488d510f6 0x20c46085db02d6)) (q (w 0x39c261807502ae 0x8c33183a48107 0x20e03a80e70106 0x146c0c485eb0e75) (w 0x1d426188db0be6 0x2ae440140e78106 0xcc41d58ced025e 0x223441c83f50596))) (q (q (w 0x22da0abc71d0aee 0x29743a540e781ce 0x23541e083f5052a 0x2234433887b10a2) (w 0x146c2b083310be6 0x70c0cd89a70756 0x127407386850eda 0x1d426188db0952)) (q (w 0x53447440e78106 0x17dc28d8c090a26 0x20c1d785a70be6 0x534051851282d7) (w 0x11e437687b102ae 0x21ec42888d50782 0x5ac455888d10ce 0x12a424e80e700d2))))) (q (q (q (w 0x130c46d80830b4e 0x33ec2ed40a380ea 0x12a426180750146 0x1a405188df0106) (w 0x25e441940e78106 0x28520abc85f1472 0x9345ee803d00b2 0x1f8440c89bf0152)) (q (w 0x243c4be874d12ca 0x229419c8d0f0f6e 0x55c1788a3911b6 0x20c25485db0516) (w 0x236c05180e7093a 0x1fd2054c0750986 0x17cc408852517ba 0xbc4054888712fa))) (q (q (w 0x20c25485db02ae 0x1d426188db0146 0x19744b140a390be 0x1445dd89148153) (w 0x5241b5845d0016 0x2a4454185590abe 0x8740c4812d0a26 0x169c2f985f70a36)) (w 0x1d405484c311b6 0x14604180a3030a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,222655534088210),(9,1008898684031033397),(10,1080933733517140009),(11,8121024599),(12,224855228514332),(17,136904634491092),(18,2877935291871418138654),(23,9187518997882043965586),(25,1144051209248342203),(26,102764302891821437488349237),(27,116558635663509),(28,1053964373293457555),(29,873787398487720084),(31,93090424327064095132295193),(34,93091900048575593386844185),(37,136903896236219),(40,631424381959764738187973804153),(41,15571148998),(45,9445854494552153727129),(49,11437373174605322559519),(50,9445854489604955381913),(52,140204713058539),(55,968378385771577491),(57,140754603008187),(58,17114554581),(61,1315105519970877477),(62,26297272802366881110859801),(63,1153061708111790273),(64,37783101119885884667658285),(65,1148546562874138843),(66,623991300118846993624669667354),(74,163834346430501),(78,103372529531964217392562246),(79,999920078253432979),(80,93699647091390703979397173),(81,9408956493459728588992),(82,8486367065098528014424),(84,140204713009345),(85,9150157052351189786665),(90,7139717694815128862218320439771166),(91,126941897095516477280682037),(94,1080956278068961333),(96,37783433282878050377572372),(97,9445602264933326889115),(98,999919527357005975),(100,633901471185425953764293410992),(101,129206173647015),(104,138554573168797),(108,767561212363858469187100270645),(109,1049465171914481850),(111,117656267776091),(112,1085491219281576092),(114,1121523865665151129),(116,139654084771951),(117,11437846119095173709927),(119,13208377722364716572713),(120,72846082657525256110481568),(121,77378373745326615895974041),(125,4686036005155095937084),(128,129208120066218),(129,8670969634170376503442),(131,9187518980837935972488),(132,1540279456911351830),(135,1071983716048248920),(137,136904701305001),(138,1117015867252482104),(142,72846377827951733141864608),(146,98967523492005),(147,11476992165),(148,140203236507835),(150,15571148971),(155,100066833408057),(156,123159530381401),(157,93090424327064095132254233),(163,140200014798998),(167,15571148977),(169,6490680577825688097965428208623653),(170,309512516130751096919064748057),(172,309521885453314471244692078612),(173,1085496718383702182),(174,1720444883556851791),(175,75263934175139728844816520),(176,8121016376),(177,11363640238757300838436),(178,136904701427881),(180,77078319276470423988732126),(182,15385719596536963793082),(183,9408839397670125011131),(187,104466155413658),(191,12215287859),(195,4868357698597777092816961115078716),(196,129208187412649),(197,6862751804750760943636),(198,129203757678755),(199,1148554810352263390),(200,114855037223831836369363029),(202,76776087785534670671364308),(203,98964167516225),(205,15571148991),(206,9187564039925564604585),(207,7896071247043240837177),(210,14020088513048594522141),(211,11437373174605591011353),(212,1148548762434330846),(214,8634076146022890291351),(215,3894638629537753986648623473819708),(217,911196412728168812411651260464),(228,136355548962904),(230,12544222869319833788441),(231,1053964373293850778),(234,864791194214801496),(235,72846562344937563964932272),(236,96722921015237595484061756),(238,1135019818925662388),(240,9187523510827453063332),(241,77380144655277889710039200),(246,12765709898993914953754),(251,2535543866024078242927802709401652),(255,1400686560898859058),(260,126456723570809),(263,136903627563161),(268,9150666050922464600149),(276,116558433886297),(278,6937153601551189208745129422815314),(287,126455112474680),(291,96718677692073663307112473),(295,126455112474712),(296,968380035039043737),(306,427444169070258131296160701311447841546259),(312,15436030040),(313,136354878259288),(318,11363577188362450542617),(321,4686036005156035461182),(322,74962256289213463377117305),(325,17114554452),(326,15436030057),(331,573075055113204351490041394429361341784114),(332,12654934865557425012774),(335,14316384837784073633851),(336,136905171460265),(337,83571004678209),(341,37782547861691507384213557),(347,1062978718233223331),(348,112163139592373),(349,756674562896650293),(353,94905178138070439944429594),(355,9298226471827102138524),(365,14093884496543492792351),(366,2877980340513350795294),(391,138554371817629),(394,1121528813467279513),(400,1715938534814793778),(401,15906611389),(402,2535568624824790168057856701931545),(403,1008922872347525201),(406,140204444623035),(409,34155954870293305429254229),(419,12986944728738600378437),(420,1612350796187099223),(421,1744948),(423,106389346379243693456162887),(425,1144019870682701883),(428,99135754527527676150095897),(430,15034097867),(441,1008926177526521949),(443,11585118262331840045098),(444,140203907596481),(445,1540287703919845463),(448,128452353245149422426865732),(449,93091900179183281316896793),(455,9445818464106941358256),(456,118209849516185),(457,15906537669),(460,14020097521897586565173),(461,11585118262331840045082),(462,93696436785893249061896230),(464,12617969311018801291286),(465,129758144553147),(466,140754603008193),(469,1148547113099509926),(470,12987016787981905911895),(471,16175128745),(475,6652907680002161305438439461863432),(483,11437274092114985525270),(485,8781690616715293311145),(486,38388006900180751506399285),(487,218259165700130),(490,163834548215851),(492,1720444883153936415),(496,14020088513050138288205),(497,11585118260682169860122),(500,8523409194030191894710),(505,8120631337),(510,66526292647992),(524,114859537981652103437107245),(525,1035945570160394329),(528,1144037462735388731),(529,37782510914149167374155801),(532,7748737179928536761279703933476946),(549,14020088513050473570349),(553,968374537346687129),(554,57491585504429490480546450962001641490),(567,104575662488404121520398365),(569,309521886043610281603397730324),(573,419242000635677959327998158467071926878236),(574,227807264501303328064137478169),(577,69521315265632343302275125),(579,7121258459103539544200),(586,139103322218668),(587,19647332235249081842532390),(596,140203504918715),(598,968380584794800279),(599,12618036867212637823055),(601,11806208973589176557600),(605,118209782390937),(614,14020088513046916735013),(615,115759333264081156944863273),(621,14094177263506634522718),(624,1040432681274646678),(625,4612172439626495467540),(629,4685954937063872184382),(637,11843372712351337291829),(640,15503769771),(643,4686036005154961473596),(646,105565331071080),(656,2535603291982257610035361051222057),(659,14057472952937682559080),(668,9445818439364976795808),(670,7896062250292635435159),(680,318539856181417814088667833721582147510313),(686,108205576227017358930927714),(693,66527366127641),(695,140204444623031),(698,1139541563380416668),(700,139104396091548),(701,1391681012522254396),(703,130857655845051),(712,66526158192681),(713,14093884496543895789647),(714,68623971425746554798507030023783464990),(727,1148550411634155686),(731,14020088499304699224117),(732,29319919505400516070252573),(733,119859250684011),(734,14228324441),(746,2535556246029044718528606790754363),(747,12544348970109601751060),(749,8486488679886760657016),(750,17114734785),(772,139654083764327),(780,1720444883825385566),(781,1153061708111864023),(793,1153027620096925880),(795,1711436583985127484),(798,12617996332616766644249),(802,15436415081),(821,12617996333166656921670),(822,76775054641742661075501208),(835,3800475159739217780754),(836,213859441066002),(837,216058464321554),(838,15385147566257972330546),(839,218257487577106),(840,220456510832658),(841,220457182003228),(842,873798943896707223),(843,25692477882682639640657938),(847,3547457),(848,12654903335411828588576),(849,213310356422684),(850,351322555329789980),(851,217708402933788),(852,13245158609524925972502),(853,222656205258780),(855,26105987102),(856,1711436585461309485),(857,26575749150),(858,1860053722890649650),(859,1896082519909613618),(860,77380144655277889508679840),(861,1927607717301207090),(864,3252501),(867,968380035307593881),(870,218259971137554),(871,3547417),(872,3186971),(873,3219739),(876,3514711),(877,2877980324018797117464),(878,21103664908435791838282698514500304966),(880,139654889168955),(882,12618009845614873600022),(883,1878069771674411100),(884,29017651170518961221894172),(885,1720444882751512638),(886,1711436584052072507),(887,3186987),(888,101167350997015),(889,1346600480524247074),(890,140203706269879),(894,75263934278727468076679304),(895,3449141),(897,14020088508102268690485),(898,3547445),(899,1144046258022211637),(901,3449143),(904,3547447),(905,130857723322411),(906,3383611),(907,3416379),(909,3121467),(911,34155954726159423440871465),(917,3383643),(918,14093884496543895707727),(919,21945237534),(920,272378244514564324466885304402),(922,3449161),(924,3514697),(926,3219787),(927,131956831412335),(928,114856808354493030586097756),(929,3514715),(930,58033051441885882312204330),(931,1747465381138309164),(934,3449173),(935,1085498367583641769),(937,28413151358217949832331284),(941,3416411),(943,1878068121400131634),(944,3219821),(946,9298240007917838893258),(948,279806791481557321584113926194),(950,1153061708111863998),(951,1121528812863496361),(954,3514721),(956,136901613240344),(959,3449191),(960,3481959),(965,66528037240873),(968,104465954169003),(969,93094372344644627551658034),(971,4612194984016065863765),(972,3481969),(974,14020363234275937181756),(976,119855156830301),(978,131957099831405),(979,139650460000379),(981,1720444882952609847),(983,115461271264297046370148446),(985,3416445),(1004,1013430877136019658),(1005,15385134055459090219058),(1010,1148554809949610209),(1056,9298167936026860560442),(1057,940910600448629962464596279382),(1058,864791194214801465),(1079,1040437629345521833),(1103,139654889947259),(1108,9298240000213002199125),(1133,1117015867253227609),(1134,123159664599129),(1135,136355549855849),(1137,864791196093849657),(1138,130857723322531),(1139,8855473099851233566804),(1141,140204444623038),(1142,66528037625944),(1143,66528037625912),(1144,8855301913036406325303),(1145,26307313694),(1146,351317057100562450),(1147,31132717844420014532444178),(1148,14020088513050138124341),(1149,1720444884026351671),(1150,1148524020402397338),(1151,2804202360970796040210),(1156,140204444623041),(1157,3121521),(1158,3137877),(1160,93694961032856553415655449),(1163,1148557009375576286),(1164,17046675579),(1167,1085496718316355754),(1169,11363757331797856657444),(1172,869297544769233062),(1173,1148538315932745878),(1174,3383679),(1175,1720444884026613847),(1176,3416405),(1179,139101912703165),(1182,8438017250200515007395096481423410),(1183,1153061708514517182),(1184,1391679361644118066),(1185,129758144200891),(1186,77380144655278989221634208),(1187,14093884496544566853711),(1188,124826276897692723404488783),(1189,13208440772759499882534),(1190,1013430327178879126),(1191,3416373),(1192,13208364209916567371863),(1194,9298158932676165722259),(1196,14093884496543493054526),(1197,34155032438498081972142108),(1198,869297544769233046),(1199,3121493),(1201,140754603040961),(1202,3449175),(1203,9445818464106941513904),(1205,1148554810352296158),(1206,3137917),(1209,314474553411850532668047794217),(1212,66526359593015),(1213,14093884482799194873911),(1214,66526359593013),(1215,968391031161823382),(1217,11437274093764252966950),(1218,9445818460808339390640),(1219,16107503721),(1221,136904298930262),(1222,136903761068118),(1225,17181958366),(1226,106115624263849),(1227,130857454854307),(1228,132506722295971),(1229,14020088513049064382517),(1230,12618036868861905264722),(1231,102762273749971679968665625),(1232,140204712976577),(1233,34156102471267492534304793),(1234,11363739320698083385380),(1235,15839617215),(1236,999919527357005970),(1237,93694149362606511313272854),(1238,103915929796773),(1240,13208337187768711700518),(1241,13577312604388730871856),(1242,13577312605488510992481),(1244,13208440772759567261766),(1245,8302012232498152661138),(1250,77380144857966264442167465),(1251,427441510614226947383157761527430594650130),(1257,127006345199799),(1258,12987016787982040137815),(1259,12987016787982040137813),(1260,108202919607636519910039593),(1261,6247507102536452345763377940152356),(1262,954829649040171105),(1263,66527433597013),(1264,140754602672239),(1266,8121098325),(1267,13208377722364784074822),(1268,3121505),(1269,309521885637935054162676383776),(1270,1715941285204705374),(1271,4686036005156035477596),(1273,1711436584052023349),(1275,1711436585461702748),(1276,9445818463005818880111),(1277,14056711752231344865312),(1279,13245334270802993619031),(1281,3023169),(1284,12655029451594557562933),(1286,1720444884026744894),(1287,12617964804669589348377),(1289,1153061708111864030),(1291,111225344855152482161532969),(1292,1711437685778645084),(1293,11363464597822077575204),(1297,102266795630643),(1298,140754603065531),(1299,140754603090107),(1300,93694149362606511313272870),(1303,567630869610558176982335272234434943533130),(1304,12544348973408069525572),(1306,14093884496542821703711),(1307,126941823295046977894154269),(1310,14094177263506634424379),(1313,1040435979876753577),(1315,981901272838471763),(1316,1148548761561784510),(1319,1711436585126076507),(1320,14020097521898660306997),(1321,116560313409685),(1327,140203236196535),(1329,1711436585461702716),(1330,11363613216609780801565),(1332,14020088513049399828509),(1333,1153061707440644286),(1334,132507057873052),(1341,544988887064780853),(1342,136355080093915),(1345,819747501359702073),(1346,96718677547955176495046704),(1347,1058467972988494019),(1348,11437260581316170539046),(1349,1144037465285902431),(1351,119859250716795),(1353,105565599555647),(1354,864790095776915513),(1355,98967321780281),(1356,1711436585125814331),(1357,2877980324018797084693),(1358,123159933796447),(1359,2039932),(1361,117654254461013),(1363,123159665344601),(1364,12544200349672429494291),(1366,27505866598602031528951835),(1369,130857655181387),(1371,12482699315),(1373,12544348968460132958285),(1374,6490965342422546231211364666802230),(1375,529902416966942771768516739175),(1377,968378385838825625),(1380,84630378686081857726087176),(1381,1878059874593038386),(1382,999917878961954969),(1383,999917329071923353),(1384,119855291048031),(1385,756688308402659385),(1386,15385134050509878386741),(1387,12987016787982040137753),(1388,213860716535842),(1389,1015928),(1390,8120868920),(1392,3800475178432660226066),(1393,115154685747236362636640330),(1394,1040449724778561682),(1395,15436701895),(1398,105561236906037),(1399,11363577187812761837597),(1401,15532708008047558549554),(1403,131957099847791),(1406,117661972242536),(1408,9371810782839703584831),(1409,1144031967324389459),(1410,106115221610646),(1411,968380035106267289),(1412,1121514517668749465),(1415,1148524020133863590),(1416,1153061708312879291),(1417,1148550411902787771),(1418,855785096552456355),(1420,115154353575221052337217577),(1423,1711436585125765173),(1424,96718677764131257345040425),(1427,107214867234971),(1428,968374537346662553),(1429,4132561623149539852316),(1430,1148520721666203814),(1431,2039892),(1433,1745016),(1436,92367097372725),(1437,2804103279580172009500),(1438,106390158162085375443140688),(1439,38388006895682099480059957),(1440,1720444882952659003),(1442,96718751551107552183230505),(1445,114855996598637757629038689),(1446,164382088986652),(1447,14020088499305101877301),(1448,309514329740872988889262284853),(1449,140754602934463),(1450,140754602959063),(1453,140204444491991),(1454,77380439803184168842821785),(1455,140754603040958),(1456,140754603040951),(1457,58487999441028388546279534617965068312),(1458,130857655943211),(1459,9298023808193998979221),(1465,37783433354953788840624178),(1470,102266796671027),(1471,2039860),(1472,1058466323318268103),(1473,4686035996358868475963),(1477,130857454854327),(1479,4686036005156035239995),(1485,14020097521898660520021),(1486,140203236507838),(1488,1121527164602491046),(1489,119860459299015),(1490,13208332681418425950249),(1491,15839617226),(1492,15347970323293260890150),(1494,1117024664419246168),(1495,131956831363160),(1496,126451958292568),(1497,126458400809073),(1498,127558852534438),(1499,140754603065527),(1500,1445724207110955067),(1502,9445813953359817408672),(1503,66527433334839),(1505,1153061705091571862),(1506,140754602672223),(1507,103915929772194),(1509,66527433515093),(1510,873797844854939794),(1513,983092),(1514,126455112474729),(1516,8121024609),(1517,140754603008190),(1519,517281374421898209943651869679310793564210),(1520,1040432131384615062),(1521,1040435979809628329),(1522,161083554103324),(1523,1153054011597390015),(1524,1085494516742807721),(1525,869298094726373530),(1526,1071983719337189542),(1527,96718677547956825762471968),(1528,8781690628808310538386),(1529,15033376872),(1530,17046659179),(1531,4612172442925231693850),(1532,4612172441275964235802),(1535,114852565098897387008041013),(1536,11275280489),(1537,115154353575222151848828969),(1539,1148547113099706558),(1541,9445602261634725052576),(1544,1135019818724311220),(1545,117659959255191),(1549,123159530414173),(1551,123153825914967),(1552,139653010866271),(1554,136354475982937),(1555,77379554359467530467483801),(1557,123159664648287),(1559,15705358435),(1563,72846082585455016682102953),(1564,128658296529007),(1565,15237492543925791449141),(1566,864790095776915560),(1574,986394983572717723),(1576,108207494967681381326266420),(1580,1144037463138140328),(1581,127006143709347),(1584,864791195288543289),(1585,1482836),(1587,105565196886077),(1590,138554573144173),(1592,105564391481393),(1593,122610110750914),(1595,8486367063999016386617),(1596,123159530381416),(1597,873797844385079445),(1598,968380583385440407),(1600,14020606488581078204476),(1601,138554170097787),(1607,1153061708514549982),(1615,9371765743541136859193),(1616,100067638714425),(1617,100065759666233),(1618,1711473424000327772),(1620,864790092890742843),(1627,15503769791),(1628,140754602909911),(1629,309519165923820844763268423721),(1630,1148538315999994054),(1631,767598994579597709721581092926),(1634,98964167139383),(1635,15704998011),(1638,12618608891993600540760),(1639,105565600006207),(1641,14020390286112150470748),(1646,75263934269720270768119944),(1647,7084387493899240202298),(1648,1032513932520806920036964327474),(1649,864793395117137981),(1650,1116998272919437369),(1651,9445602264933595545769),(1653,106663500800151),(1655,963874786144231579),(1656,1720477324451766382),(1658,819738703185780789),(1664,111228259710937055728861288),(1665,8855301946572114747451),(1666,633893007081312119729128022171),(1667,8855274923878597517424),(1674,1080962877890748475),(1675,1080966177231274111),(1680,105565331120191),(1686,7896039730096213516434),(1687,105565196853305),(1688,302091525688108563115350310962),(1692,139653682085999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169c028814d021d 0x20c03a84c311b6 0x87408a4051916e 0x29f41c785cb0192) (w 0x169c5d6866703be 0x28c05482e911b6 0x130c03a80510bb6 0x157a028c0830952)) (q (w 0x70c0df83ab1702 0x1d401185a70986 0x2a629a81888147 0x22e2064cce10e45) (w 0x1d4011876d0cae 0x39e04180510146 0x7bc16580c91641 0x2752064c82f0ff2))) (q (q (w 0x11e437687bb0eea 0x8c05485a70192 0xa5c3db40c980ea 0x340c37681ef044e) (w 0x32445488371002 0x1d401180a90b4e 0x195c145884910be 0x28c475876d0cc6)) (q (w 0x20c25480510046 0x3260738075093a 0x222c3fa82951631 0x32442c88431056) (w 0x12a426180e71092 0x1db432b866311d6 0x1d401180a90146 0x144a064c08300a2)))) (q (q (q (w 0x1db42d3814d0bfa 0x28e03a80230146 0x1440518aa70191 0x14626180750106) (w 0x20e2ea8a7b03ed 0x27a051c3171351 0x146204fc5750c6a 0x86a064c0070146)) (q (w 0x86a073c2131a5a 0x245a01cc0e70072 0xfbc142410f8b42 0x17cc28d81a8822b) (w 0x236c02885a9116e 0x4520a4c07507de 0x20c208ac14900ea 0x55e42f814992f2))) (q (q (w 0x1442d086f506f2 0xfbc03a88db022a 0x5ae115885e822b 0x45445b41859062) (w 0x14409488b0822b 0x7de08a88848363 0x228c03a89dd0361 0x292444241b1916a)) (q (w 0x45417781b10b42 0x8ac29485fa822b 0x277a0d8c8571052 0x22d40d888a30a52) (w 0x3240d68407081a 0x16a44d082f10386 0x4540288075173a 0x1d409c40c983ee))))) (q (q (q (q (w 0x6c40648bac8363 0x40e081800a8193 0x19340df809f134d 0x239204fc5a70caa) (w 0x1442d3864d0c62 0x7dc04f810283ef 0x14408a810f0192 0x5a40d88bb0813f)) (q (w 0x27e45a809f00a2 0x3260d681470015 0x2f7a081c1b102ad 0x1bd4081410f852a) (w 0x14404f85a106f2 0x1ecc38b810e813f 0x43e0f7810e8207 0x6a204fc09f116d))) (q (q (w 0x1442d4864d0bfa 0x14603a809f0046 0x27e45a8529116d 0x45642682cb1069) (w 0x1abc34480610741 0x217c12087fa80c3 0x5a604d827e828f 0x1d7a030c0610d45)) (q (w 0x1d1c14f41b182fe 0x31dc2fb41f78d62 0x9de09c8270844f 0x2212140c5a1176d) (w 0x55c142c8730826 0x12fc2d486f5116e 0x55e03a80510cd2 0x215c145c8e7177d)))) (q (q (q (w 0x196c45c42979052 0x86414b429f80a2 0x144332866902ae 0xa440b7421980ea) (w 0x12fc4fb8a6308d2 0x864442416f80a2 0xa5e20988f08433 0x22da153c51d177d)) (q (w 0xff444742198432 0x32ec3f942af90fa 0x215c4738879101e 0x1d41fe887710ea) (w 0x147430985508567 0x222444388110fea 0x1d415782b31116 0x184c2b18520855f))) (q (q (w 0x233c433881f1006 0xabc46488c111aa 0xa3c073821d19de 0x19a43328955165a) (w 0x161417881570cb6 0x86437a81c50382 0xe2073c051097e 0x12fc37a81c505e2)) (q (w 0x104c113403980a2 0x2afa113c875110e 0x25f2113c2270a3a 0x222c432881d0826) (w 0x1d4113807510f2 0x89c241881e844f 0x55c10c80e70072 0x1d402886690cca)))))) (q (q (q (q (q (w 0x24ac4dd84048073 0x2342073c051097e 0x20ec4618869054e 0x86646f8bbe82af) (w 0x12fc094883310c2 0x89e02886650cd2 0x279c3be87b302dd 0xcc40ab82270a3a)) (q (w 0xe4177895501ce 0x19a432d84bf0252 0x20da073c0510cca 0x4a407388650432) (w 0x1443328669097e 0x218c15388bc81cf 0x39c4638157906a 0x19a433284bf0252))) (q (q (w 0x32a440540e780a2 0x2194087883682df 0x43e02884bf109e 0x2534206843903a9) (w 0x14425f83e9035a 0x866145882883ab 0x103404881cf1979 0x14425f80a5010a)) (q (w 0xd6c23487d8810b 0x1443d98a2f0e82 0x2ecc1988cbc814b 0x1474052877d13ce) (w 0x320c2b1808509e2 0x1ecc38b810e810b 0x2532052c84f1a06 0x26ac4bc8059081a)))) (q (q (q (w 0x7bc11580a50e12 0x1444278865106e 0x2940428156814b 0x39c64188b903aa) (w 0x14432d86690cca 0x237c2fa40858072 0x1bd40e28b2d043a 0x21425f82f1173a)) (q (w 0x1012073c0510cca 0x22d402884bf1766 0x1bc07380c90146 0xbc437a8b9d038a) (w 0x14433284bf010a 0x193201cc8b70072 0x12fc4c9406f8b52 0x11ea01cc03900a2))) (q (q (w 0xf82042c29315de 0x9143ea40a38ad2 0xbc45f140c98fe2 0xff4477888681cf) (w 0x218420988ec821f 0x15942b386a682af 0x14425f8102839f 0x7563468ba88207)) (q (w 0x2efc097851b0a25 0x212467087091452 0x12fc60382c90b46 0x2adc115829f00a2) (w 0x14433484a910be 0x1432113c0391062 0x43a145c84b0a3a 0x215a087c2190456))))) (q (q (q (q (w 0x20c4087885902ae 0x137c5438340821f 0x14425f894d1256 0x8ac47788c282af) (w 0x19a4254828a8433 0x40c384428b80a2 0x185c0f782cb1356 0x16411582190516)) (q (w 0x19a432d810f02ae 0x40e03a80510cca 0x21140b9806b1799 0x217a10cc21d11c6) (w 0x40e02886690206 0x1c8c55e821911dd 0x11844728cea8433 0x1bb454c84690ac2))) (q (q (w 0x70c0dc82190f66 0xa542d38a490592 0x20ec41388251066 0x55c062836b0206) (w 0x12fc06d8075021e 0x1994334865b0952 0xff444540c580a2 0x219430b822b014a)) (q (w 0x213c4688879106e 0xe42548227018a 0x14432d86690cca 0x169c37a40a580ea) (w 0xe40528051097e 0x2d844b1810e814b 0x12fc2d58a131972 0xe4052807500a2)))) (q (q (q (w 0x22fc14b8836818b 0x1d464788791116 0x14425f8a131972 0xe405280c516c2) (w 0x29402884bf00fe 0x1ba01cc8b70072 0xe425f80230cc2 0x215a01cc05100ea)) (q (w 0x22ea028c8590826 0x354106406f8072 0x2c7c404407581ae 0x1c2c05b407f904a) (w 0xa94238847c814b 0x54c1ce40c5846a 0x1bfc385869f03f6 0xb4c1cc80b70f7a))) (q (q (w 0x13ec17b40b7854a 0x2fc206ac2a503a2 0xdcc45c40d780d6 0x40e372888481b7) (w 0x43e1e183c11101 0x131a0a9c4870041 0x22520abc4c50072 0x6f4065420d8786)) (q (w 0x15b427c875e8197 0x109c3ee41eb83d6 0x337c32042198452 0x2d9c1444227947a) (w 0x504587417782ee 0x8ae0a789848283 0xa2e434847110ad 0x216a14ac10f148d))))))) (q (q (q (q (q (q (w 0x18fc06f882d05a6 0x175c45c42978c82 0x2c041a98cde853f 0xa54087886c854f) (w 0xb2414382a6821f 0x2c0c01c810e852b 0xace496897a855f 0xad645d80391129)) (q (w 0x1a22160c9ff12a1 0xf6c1be8aa903d6 0x15140f641eb9262 0x13401580290ebe) (w 0x1d6c18f856d03d6 0xf0c1ed837d0c2a 0x64361878f1262 0x2e41be86a30d26))) (q (q (w 0x18dc31383db0346 0x1ecc49886150786 0x2e65dc8a84809b 0x2a0f5c40300a5) (w 0x1f6a035c06b1332 0x341db41ed8c3e 0x3b421684d8858b 0xbae331896285c3)) (q (w 0xbe6496872b0851 0x21ca075c70b01d5 0x217c149c2930f26 0xc0615786b50df6) (w 0x1cc2182c4b10db9 0x258a189c3c30962 0x9a44a2431b8cc2 0x14c429a80bc8653)))) (q (q (q (w 0x1a3c1b184548657 0x194a0f8c1f103e6 0x2d20f9c6650982 0x2b0a05ac4a305b6) (w 0x19a41d2424d849a 0xdd40cc8aac865f 0x113c31681110622 0x1d8c3db827b04f2)) (q (w 0x2272088c6150e32 0x183a19ac87b08e2 0x56a19cc26d0876 0x14421a0c1450a66) (w 0x7940b943438aa6 0x2a3c31f41738a66 0xd4e0cd8ce686a3 0x228a1aac4711129))) (q (q (w 0xd0a1afc8bb15a2 0x14a1a1c3891746 0x2b8c5274367867a 0x10434b436988da) (w 0x175c1ed8abb008e 0x175a020c3c3084e 0xdae5cd804792be 0x27ba0bbca5302ed)) (q (w 0xed4170436f8946 0x1f3c40a880d05c3 0x16344974371903a 0x1f243ba89d686f3) (w 0x17c354437d916a 0x22cc41883370692 0xd2645a88b10fbe 0x15642af838906d9))))) (q (q (q (q (w 0x7bc0ff8a8886db 0xe162b48aac83ff 0x2ab2199c49f0665 0x19cc31c43878302) (w 0xe5e0ef8c0a8717 0x78e24a82bd03c5 0xaf60ef82e9060d 0xe7607c867b0611)) (q (w 0x6ca1d0c6631621 0x6ce0e885ab0a5a 0x6de0e281b70b95 0x2252075c0eb1161) (w 0x188c44c40df81be 0xc021d2c5bb109a 0xc0640b884903d2 0xea644a83c310e5))) (q (q (w 0xe9661783a50ebd 0x26721d8c2cb03fd 0x25aa14cc3370532 0x55c50943b3893a) (w 0x1fa417088ac877b 0x18da170c8d110d2 0x86401a43bf93d2 0xf164cf87de806b)) (q (w 0x266a1e8c2d7167d 0xdce1b98047808e 0x79c05bc233016d 0xf86260864c87bf) (w 0x22ca1f2c61f1129 0xf9444c43e78c3e 0x2fd445943e587ce 0x14421f2c3e50072)))) (q (q (q (w 0x9ac33643e7867a 0x179c019800f02f2 0xe409f85130376 0x8a1f4c0230a6a) (w 0x9640bc402f805e 0x10dc4a6800f00e2 0x2c09f8535005e 0x144c0dd83e90046)) (q (w 0x8c29a800b027e 0xbe01c81948017 0x260048ae502c9 0x5ba038c1130045) (w 0x276c65f8c8111f2 0x1f0c37f870b0f66 0x46415382270f8a 0x5e40ba821d04d6))) (q (q (w 0x50c0a7800f1176 0x31b429a83e50b0a 0xcc2f38b7d0bc6 0x8c005800900e2) (w 0x2601182a10072 0x3c0bd8bc706a5 0x2e13585350cf2 0x6c0cd80fd05fd)) (q (w 0x8c29a8bc70256 0x78413580050bce 0x8c29a81db0016 0x2600480050bce) (w 0x217c0748b8f1091 0xe401988b91176 0xebc00485e318da 0xebc01140098046)))))) (q (q (q (q (q (w 0x14d4072802e8017 0x178c004800b0046 0xbe15080228017 0x1f0c42087b3163d) (w 0x6b207ec7af13de 0x12742028407067a 0x22e4017858501fa 0x205c3b7811318da)) (q (w 0x2c21d85e71176 0xe401985e301ca 0x2e00480230a6a 0x12f41b381ad1299) (w 0x89c0b687c2805f 0xcc45d85e307ca 0x8c089800b0072 0xa8401185850b3e))) (q (q (w 0x167c28b400b8046 0x3f62f2800a8067 0x2d8a095c57b03f5 0x25243b88a37146a) (w 0x1d24498874d125a 0xc3447f4165894e 0x5b6228844f015a 0x19840b7c1c50c9d)) (q (w 0x260a0bccb2d05da 0x5bc10940a5814a 0x9b4331816f85ce 0x656236836e82f7) (w 0x6b637087a710a5 0xbbc0edc66116bd 0x8b64ce822c83c3 0x21c2150c90b1365)))) (q (q (q (w 0x216a10cc2290432 0x1405342298516 0x29e00380a6800b 0x2dfa003c00700a9) (w 0x17c4055405583f2 0x35611980d48517 0xc120e4c5f10391 0xfbc116430589e2)) (q (w 0xa4e17a8292845b 0x2920c3c541030d 0x7a404240a5843e 0x7c62ec81f0810b) (w 0xc361a2834d07b5 0x2c7c1a2c71b06ed 0x24c402685d6869b 0x7160e28212809b))) (q (q (w 0x5be330825502dd 0xd4e07c8253060d 0xfe4257805d076d 0xcdc1e487330eaa) (w 0x1a841bd405d883a 0x252a1b7c46d093e 0x25943bf83fb0de2 0xcca1dbc6190f8a)) (q (w 0x12dc4a3433388d6 0xfae2968a1687d3 0x274a1dec61b0779 0xa9431b43ed85ca) (w 0x94e129839087ef 0xfee07c867b0651 0xff625a82d50c85 0x27142e6867b06b9))))) (q (q (q (q (w 0x56a1aec53303ca 0x2ed41094401837a 0x140538cea882b 0x199c2ce8b10800b) (w 0x8e41228bd2814f 0x2f4a20ec7df0ff6 0x1fec42f82410466 0x10be54e8ccc8857)) (q (w 0xcdc182817b1175 0x22cc44288b10822 0x19140118895021e 0x20c42f288731612) (w 0x205c11d88b70442 0xc1620e842b0ff6 0x14c4219c59f1715 0x8ec41888b7060a))) (q (q (w 0x1fec63688170442 0x1aec36c842e8443 0x882087caa7021e 0x104c631405580aa) (w 0xc161108055116e 0x2214182805504e5 0x8bc418841d0976 0x8843fd8055116e)) (q (w 0x20c4172842a8443 0x1fec02a88b7045e 0x88410e89d284e7 0x22dc117883104e6) (w 0xd2a02ac7fb00aa 0x1b42704221846e 0x1ae19e806a84e7 0x9ca182c3af0f49)))) (q (q (q (w 0x4840b9425784ae 0x167c0ef85ca84e7 0x2a721a5c67b067b 0x2cba20ec4a700de) (w 0x3162215c8a308f2 0xe42f3804b0016 0x1df42f381b0886b 0x184c61c864513b2)) (q (w 0xea461787fb1166 0x20c445b85e50046 0x27842ae41b19162 0x1a340ea877d0592) (w 0x179c307817f0a36 0x2214322829883ab 0x1034221843b153a 0x6c445d865f03aa))) (q (q (w 0x22cc3d288310266 0x22c461787fb00aa 0x22dc2f280230752 0x26c444241b18c4a) (w 0x228c3468b5b0efa 0x289c42482ab03d2 0x21cc45985e7102e 0x8c1d488b1185e)) (q (w 0x7563d2865f0bca 0x1d5404284110211 0x1b434686fb110a 0x85c0f48c3b00b2) (w 0x5ec2f3885f102e 0x21cc45985650ace 0x8c1d488b1185e 0x4c459688490bca)))))))) (q (q (q (q (q (q (q (w 0x1fec02a81d5025e 0x42632286251162 0x5b42a1810b0a15 0x1d6c3c08a31089e) (w 0x1d543ac802b1262 0x2254217810f0ea6 0x8c20e83c1066e 0x228c60d888510e6)) (q (w 0x1034221843b0882 0x22cc2b285670c26 0x292015c8b1185e 0x29642f88311a42) (w 0xea435a87b117fd 0xe42f2889510e6 0x205c0bf80a51176 0x4cc136826710be))) (q (q (w 0x22cc30988310362 0x1fec45b88b1185e 0x127456680de8217 0x37e45d8d3901f6) (w 0x1e9432f805b0211 0x2212084c25b0056 0x1dbc322820f0626 0xac4588c2f0f4a)) (q (w 0x1794011889510e6 0x43e0848d391176 0x217c06f82a517a5 0x22542388109021e) (w 0x17c42f288730046 0xf345bf40df8056 0x197c01183a91176 0x1dbc02d885f0bca)))) (q (q (q (w 0xac06f88310216 0xae2f887a5185e 0x4bc28385851741 0xf7c0528d210ff6) (w 0x22ec60d885f18ce 0x183c32f86750cee 0x179c40b88310a62 0x13e403040a58f4a)) (q (w 0x259457986b700c6 0x266c2dc87b70e16 0x22ea030c3c10c26 0xc3428881650b3a) (w 0x1dc433584d10662 0x10d444a804d0eaa 0x14c445986130b56 0xf0460d88a30f4a))) (q (q (w 0x221420e806110e6 0x110c21d88a31836 0x205c0bf80a5081a 0x159c2f285e710e6) (w 0xac03b88b30aca 0x19dc140404d9062 0x1b3c56440618f4a 0xf74424875112ba)) (q (w 0x1fec0248155001a 0x179c3b7881700aa 0x22ec69c8313131a 0x1e9412a85bd00c2) (w 0x1f7c4588c2f0996 0x225423883a90056 0x18643986250046 0x1e94030819d0c89))))) (q (q (q (q (w 0x175a030c5e70bca 0x5fc35a87490b7a 0x179c40b804900c2 0x21cc01188950752) (w 0x30bc01587df0bca 0xd2a030c8b30c26 0x1e942b080610a62 0x18e21a83a880c3)) (q (w 0x12c45d80b51129 0x7f414d8849014e 0x24c449687050ee2 0x88c4cf87490ea2) (w 0x22cc2b386130092 0x5fc0318c1b102e 0x20c420f87a50bce 0x29603088a310e6))) (q (q (w 0x2943ef826d0099 0xdec0f68754814b 0x7a41e488b31162 0x22ea053c8a3102e) (w 0x16c418865f07a2 0x2d63d2843b041e 0x37e2168155165d 0x2712084c0b50fbe)) (q (w 0x2e0c2c2885f0cee 0x14dc14d856101f6 0x132c60f842b0f4a 0x20c408a84968217) (w 0x172c3a7812f0396 0x30bc2a2859d0b5e 0xf2424f86b7089e 0x11b43d28561198e)))) (q (q (q (w 0x1e743d8872b0f6e 0x1f7a087c039112a 0x2d605a8109046a 0x9d405a810f1109) (w 0x197c29b829b03d2 0x42601c88950f4a 0x21cc61783c30555 0x217c4e285e50b3a)) (q (w 0x197c29b85610212 0x42601c88950f4a 0x11e444a84a316a1 0x10341d388730012) (w 0x1dbc19c85d30bca 0x14dc2b081e50cee 0x22ec08588850f4a 0x3f444a40098212))) (q (q (w 0x2214004885f016a 0x2608488bb0216 0x240fc84cb0841 0x132c01c8420816b) (w 0xa4a084c00903f2 0x42e0f4802b0bca 0x113c24e818f06bd 0x21cc031808506c6)) (q (w 0x22cc2b2810b0bca 0x68408d86ff0e56 0x1e7409587b70f62 0x331c084889508da) (w 0x7a426587a504ea 0x2402a87fb0536 0xcf405340638c4a 0x22142b08039112a)))))) (q (q (q (q (q (w 0x10843d286770672 0xe406f8894810b 0x132c04287df016a 0x1894004805503f2) (w 0x1f7a031c06310be 0x15420f81550056 0x18c29886250012 0x21cc01188950f4a)) (q (w 0x1e9403185310bca 0x11b450483f48013 0x1541f940638792 0x167c3d240858ff6) (w 0x2163128084814f 0x14cc0428531116d 0x29c0a685130f4a 0x2d62f2804a814f))) (q (q (w 0x105c03140df912a 0x15602a85f48213 0x172a042c3050109 0x158432f810b829e) (w 0x1e9404288b70a62 0x22dc0048b7e821f 0xbc44a4115810a 0x88c4428155086e)) (q (w 0x29c418807d084e 0x179443982750a62 0x1e942f388170536 0x125a017c085116e) (w 0x217c289807d825e 0xa6c01787df01ca 0x45445185e7102e 0x20c408788bb05ae)))) (q (q (q (w 0x15842e581cb014e 0x1e9404288b70a62 0x144c152807c805f 0x14c4072885f1a42) (w 0x29c418810f1176 0x22dc3d285e7102e 0x18442f407d810a 0x175c3a687b70732)) (q (w 0x1f43ef84270092 0x12c40b889508e2 0x22ec2f285e710e6 0x15842e581cb021e) (w 0xbc42487a50a62 0x2cba03ec085116e 0x2cf43b9874d039a 0x10b406f8085116e))) (q (q (w 0x1f7c4518085116e 0x22ec04288b716fe 0x29c303804c81bf 0x125a026c085116e) (w 0x9b442f8d21054a 0x144c097804d0c1e 0x1f406f85e7102e 0x72c1d3802f1092)) (q (w 0x14c42b085cb0b92 0x22ec3d28085116e 0xbe0538831021e 0x64444a82b30f61) (w 0x22ec43985e7086a 0x217c0538831021e 0xbc33a88a30cee 0x179404288b70f4a))))) (q (q (q (q (w 0x22da017c085116e 0x2cba026c0850bce 0x13440b82a50c6e 0xb4c32087c30f66) (w 0x161404288b707ca 0x1e94017859d1176 0x29203ec0a71062 0x1f4052c85f0bca)) (q (w 0x29c04288b7112a 0x23ec05a884880fb 0x22ec2c28085116e 0x20c43d2802f0b3a) (w 0x205a05ac07d014e 0x29c418804d099e 0x1e94017859d1176 0x22dc03e80fd0ff6))) (q (q (w 0x22dc05280b5010a 0x9f2017c0a7010a 0x2712026c1e71282 0x146c5ea8329038e) (w 0x17d415c8cc480fb 0xb944188be70772 0x1f40f28329184e 0x1e94017867b01f2)) (q (w 0x1f431280550ac2 0x1e94017867b01f2 0xbc45840558ac2 0x1f7c21885f280fb) (w 0x15603e852300aa 0x154451852317b1 0xbc015405580fa 0x15448488b6810b)))) (q (q (q (w 0x18445140a58f4a 0x15403088b6814f 0x37e02a8b32816b 0x8c44a84a3014d) (w 0xbc05288bb01be 0xf12052c055116e 0x22cc0158619121a 0x29403e80b51146)) (q (w 0x8c44a83c308e2 0x21cc02a88b7005e 0xcb442440a5902e 0x27cc0f48320814f) (w 0x29445d832d1092 0xf9461787a5102e 0x8c44a83c308e2 0x21cc02a88b7005e))) (q (q (w 0x179402a88b70bce 0x2cba02ac055116e 0x34e416040a58822 0xdbc44a80391176) (w 0x1f40178c2f01da 0xb1205ac05510be 0xb5439c87c70e5a 0x26e427587830f02)) (q (w 0x7a405340df866e 0x22541e4805d0ebe 0x2d406f88bb0072 0x2143ef800d1166) (w 0x1e942d587fb0c8a 0x15442f802f185e 0x176052807d07ca 0x422053c1791175))))))) (q (q (q (q (q (q (w 0x197c1768895178a 0x15442f87a50072 0x212403e833707ca 0xedc45d40098012) (w 0xfbc2658009083a 0x17412c80a5066e 0x29a004c07d1166 0x5543a988490962)) (q (w 0x2254597804908e2 0x8d400488a301fa 0x17412c802b0fbe 0xcdc02a885f005e) (w 0xad2004c0a500fa 0x2dfa015c4a7093e 0x4245bf40098012 0xf9402a885f0056))) (q (q (w 0x205a015c07d066e 0x1d5402ec5e715aa 0x1e9418a87df141e 0xcdc1f2802f185e) (w 0xf24004883100fa 0x1df2015c02b1146 0xac3fd8ba500ba 0xf940178c2f0792)) (q (w 0x24418807d066e 0xbc2f280228013 0x2600488950057 0x1242388427008d) (w 0x217c3ef85e510e6 0xac44a83e500aa 0x221410785e7102e 0x27ec31540098012)))) (q (q (q (w 0x30bc0268b2e808f 0xa943ef83e5005e 0x20c440b805510be 0x1341e18b2e809b) (w 0x225400480850bce 0x88442f40098056 0x17d400488b700aa 0x9c445b402b90e6)) (q (w 0xaa026c02f0012 0x22dc146804d084a 0x2212004c02f0012 0x15245b9402b96b6) (w 0x13623683c906d2 0x1ca02ac34513e5 0x4cc1d8405d8cc2 0x1b645e2822c80e7))) (q (q (w 0xabc41881ef0d76 0x13c427e88490c76 0x5bc180407d881a 0x10dc21e84430bce) (w 0x76c1f2807d0c76 0x198421b843d0886 0x24fa03ec98b09e2 0x22cc03e88b10cc2)) (q (w 0x159c316407d83b6 0x7b40fa8041053a 0x10623889310f66 0x2f6a03ec07d1169) (w 0x8e40aa40858cc2 0x21dc3f1881b0ffe 0x5543e640a59132 0x29e3f687f70fe6))))) (q (q (q (q (w 0x2d644b8d311131 0x1df206fc51f1161 0x37c05a40418082 0x2d61f2881303d2) (w 0x37c19b87691165 0x1f3a06fc1e9016a 0x206c628880f0082 0x22c41f280b501be)) (q (w 0x1f454f85e7010a 0xabc22180391092 0x76c31d8437087a 0x14f45e140419316) (w 0x18ec157834880fb 0x193c19681c100fa 0x76c4c5804100ba 0x10f4221840d0cc2))) (q (q (w 0x1f61778041886e 0x1c440d3831b10bd 0x283c3aa875d074a 0x20c43ef833703de) (w 0xabc22180391162 0x1f4424863b087a 0x262c02082f1086e 0xfe41988052816b)) (q (w 0x17c488870f0db2 0x2df4164863b055e 0x20c44c587df0446 0x10dc2068b7f0c06) (w 0x1f40208443087a 0x179c02082f1016a 0xae1e4802a8083 0x30bc64087b70d6e)))) (q (q (q (w 0x18540bf805d03c2 0x1762f38039112a 0x2fdc1b18361070d 0x30bc2c38187069a) (w 0x22d404088b30012 0x225202fc8b1043e 0x2d32015c0390056 0x7f405981830ad2)) (q (w 0x1bec259827911f2 0x4d439187190f6e 0x7fc3af86b70d6a 0x23e203ec21f0102) (w 0x1c643db82c3070a 0x9c34340b38c2a 0x1c2c0fe81fb078e 0x13cc27a80b30dfe))) (q (q (w 0x17c2a0802b00fa 0x18540bf88b10e3e 0x87c0408039112a 0x21242f388171062) (w 0x282013c8b500ba 0x1c2c29a8b5b00ca 0x320405c87b718e2 0x333c01387e5005e)) (q (w 0x1854633805d1092 0x87c01c88950cc2 0x179c40b885f1062 0x7844244027916a) (w 0x2a7a017c3e50c46 0xecc0884027804e 0x22c40758073185e 0x87c0bf8039112a)))))) (q (q (q (q (q (w 0x319c40b885f1062 0x333c42485e31172 0x66c49f405d8ff6 0x16c02e805f8a62) (w 0x221423880c50fbe 0x19845ad8b2f0056 0x225401788170082 0x179c0bf885f0072)) (q (w 0xcb401385e31172 0x268c45a4027804e 0x127444288b10ade 0xac3288a6b010a) (w 0x19840138b611166 0x96c0e240418fbe 0x198432780270082 0x1c0a013c02705e2))) (q (q (w 0xba401340419806 0x1fec1488c2680b7 0x18f4077862d0fbe 0x1d543be87b1116a) (w 0x1d7c35a89090376 0x18424e88b1185e 0x5fc418888508e2 0x2b6c0158651010a)) (q (w 0x17c40b78b5b165e 0x225401785e70cc2 0x76c45980270072 0x198402d864f00b6) (w 0xa6c1438848804f 0x11d4353402b8522 0x16e01388ba805f 0x17604580c701fd)))) (q (q (q (w 0x99200bc51f002d 0x2eda030c04f0002 0x19617383530376 0x1ce15484cd02c5) (w 0x9f203ec5970ab1 0xe407440818536 0x22c42c388b2810b 0x242c1f540a1916a)) (q (w 0x129439740b3876a 0x22e415089f6816b 0x22e2062c85f03a2 0x1fec063c0c50f42) (w 0x146c45a88a301bf 0x22cc0508c6d0a6a 0x3be01380e881d7 0x2d419d40eb81d6))) (q (q (w 0xd641d68ad70616 0x1eec39a877506ae 0xed423689f70f6e 0x146c05ac8a3001a) (w 0x228a07fc02709fa 0x225407f8027085a 0x2a6a07fc8b50b16 0x134426c829f094a)) (q (w 0x1eec20f874d0eea 0x17945a588730f6e 0x225417a83b508da 0x3fc45a858b1146) (w 0x9c0508c6d07ca 0x14d43fd80eb01d2 0x21445988b90142 0x127426a40858bc6))))) (q (q (q (q (w 0xbec16485b10caa 0x161415280ed17de 0x1ef43ba869f01d7 0x218c4cd82350f76) (w 0x8d407540ed9036 0x3ac2f2885681d7 0x1d343ba869f039a 0x27dc3db87bb0f7a)) (q (w 0x22d41f2846d01da 0x3fe013837081d7 0x3ac07f86e70ee1 0x22d41f2807701da) (w 0x37c3f140eb88da 0x31b44c380110116 0x1794300814302ee 0x2142c288b50a26))) (q (q (w 0x4a417783ff0806 0x16140758a250072 0x37e2c280850a22 0xb2c3f780b300fd) (w 0x1e84062407f9092 0x28406f87f70a5a 0x158c01c826704de 0x6ca059c8b3116a)) (q (w 0x74402082f71406 0xc741c040418ac6 0x25c049895b11ea 0x1ee42a6818101a6) (w 0x1d145fc80470172 0x1fb423683b50e06 0x1fc02087f70fde 0xf94059884919c6)))) (q (q (q (w 0x9bc107858b043a 0x158c013803904ce 0x9c45188b3116a 0x14b406340419172) (w 0x21a442e87f10ac6 0x22d401c80270082 0x2bdc45d826f1166 0xc9c19240418bc6)) (q (w 0x86443e87d710ae 0x1edc31382e0808f 0x1fe498874d0ee2 0x228c023820d0789) (w 0x31b440b804780fe 0x36c02088b507ca 0x9c2f180390bca 0x22ea020c5e701d2))) (q (q (w 0x2bdc63985ff0c9a 0x1614042851107ce 0x31b402340938142 0x174046404781b6) (w 0x7ac0a18011008e 0xf9401c80270352 0x161428985e5116a 0x24c0508b7f0bc6)) (q (w 0x2bdc45d8041010a 0x144463989928083 0x2bdc45d86630c1e 0x284020858507ce) (w 0x2d43ef4047810a 0x212405380a50b16 0x22542f183a11172 0x161403782191176))))))))) (q (q (q (q (q (q (q (q (w 0x87427e88b515ee 0x9b4135898704c2 0x3bc0508041008e 0x16145c540418bca) (w 0x22ca023c0a1010a 0x225454e817f009a 0xe42f38a9f07ca 0x31b4020804701d2)) (q (w 0x22144518a9f0c4a 0x10657b805b0082 0xb4c381896d1419 0x1363838848808f) (w 0x84066801102bd 0xc1c1818c110356 0x562010c26d01f2 0x16e42481ad0536))) (q (q (w 0x17644f804b0359 0x21641e822f100d 0x15c00386950429 0x24e63e894c80af) (w 0x6e00f801b0931 0xe74183832317cd 0x2860ef867b01f2 0x80411981051675)) (q (w 0x1c0c04a40a583fa 0x7e413a81511a0e 0x1d7a053c105023e 0x8d402783d707aa) (w 0x1bdc36080a71436 0xa435586a70dc6 0x253c30b829b014a 0xdfc1bb81e90832)))) (q (q (q (w 0xb3c1cd80b114a2 0x2963d983990e2e 0x1d7c265844d0909 0xdfc30b81e90026) (w 0xb3c1cd80b114a2 0x29e3d983990e2e 0x15b4059c5410011 0x106405ac6ab0f1a)) (q (w 0x2c4528837f03d2 0xe6438b82cf0736 0x29605285ab0f66 0x21cc3d9829b0c6d) (w 0x31606d89f28173 0x217a05cc0b91129 0x41c3fd40a5814a 0xfc00788310232))) (q (q (w 0x3943ef80810276 0x345201fc29b03d2 0x7e401f85310a6a 0x29405c8023129e) (w 0x16dc451403f90e6 0x17943d9803f10e6 0x1ba040c8bb007f 0x9c062406f807e)) (q (w 0x29603787b30c4a 0x294450863710fd 0x1bc01f87b30536 0x6845f2807a807f) (w 0x228c5a78894814b 0x1ecc03780270173 0xbac42f406f8102 0x316556827e8103))))) (q (q (q (q (w 0x11341e7810507c5 0x2b2c2a380c4818f 0x1ecc05c40c58e2e 0x19944b140b98072) (w 0x37e45980b901a7 0x20e4165871306ed 0x21ca074c06f0e2e 0xf2444640eb86aa)) (q (w 0x31c35340ed913a 0x29940d080ef8dd2 0x1c5c4a78237134a 0xa6c3158b1f06fe) (w 0x1bc07687b30c2e 0x2d5405c84cb0072 0x3b605c866507a6 0x29940d083d701dd))) (q (q (w 0xcd411b89a503fa 0x1c5c4a781e901da 0x2e4265803900de 0xa6c3158b1f06fe) (w 0x7ca076c7b30c2e 0x216413d82c90b42 0x3b442d83c9089a 0x2e401c871703d2)) (q (w 0x1ecc30b829b0c56 0x218c346886081db 0x218a077c5990b3a 0xb241bb89a70a8e) (w 0x159c06240ff8ac2 0x193a062c61709f2 0x3b4077875f01fe 0x2e433287b3163e)))) (q (q (q (w 0x3be0f486170e2e 0x1d7c53280730169 0x16ac4a781e9046e 0xa6c3158b1f06fe) (w 0x3bc07687b30c2e 0x16645db80e880e7 0x2c7c2b080b90cca 0x2403980ef0f66)) (q (w 0x1d7a039c7b3163e 0xa6c0f480c5018e 0x2d61bf87170c2e 0x2c7c03980b301bd) (w 0x2d40e740738f66 0xa6c58f862b08ea 0x258a059c7b30c2e 0x1cc64080b90cd2))) (q (q (w 0x2d614d86170f66 0x1d7a062c06f116d 0x2541f140df814a 0x1d7c3c5807a81d3) (w 0x298c07480ed889a 0x1aac37b86e30e2e 0x68426583d30dd2 0x7a458f837f1246)) (q (w 0x2e40628aed14ca 0xa6c05a862b129e 0x15b2077c7b30c2e 0xf4c37480ef0166) (w 0x68400c878f0996 0x299458f837f1246 0x2bb430b829b0c56 0x1ecc05c80b5018a)))))) (q (q (q (q (q (w 0x18dc43c4019929e 0x2541bb40b39136 0x3b404d4095859a 0x298c0748029012a) (w 0x1bdc00c82290166 0x1a4c35586d70dc6 0x248c0fe8a650342 0x18ac1bf80c515da)) (q (w 0xe403980b5163e 0x185c14d862503d2 0x6638b894f0f66 0x1c5c0f480c701bd) (w 0x18ac23a8b1f06fe 0x1ce3d986170536 0x286c100823d00c1 0x1b0c37b801500e6))) (q (q (w 0x21fc34986ab0d4e 0x112431b8475066a 0x298c38b894f03d2 0x18ac58f837f0896) (w 0xa6c03780190b56 0xdda04ac7b30c2e 0xf540b440b387aa 0x1b3446240b585b2)) (q (w 0xb2405a8c9f1486 0xf5c021875f0166 0x1b5c36186f700c2 0x1fec34986ab0d4e) (w 0x87411d823d0176 0x7a40fc8a1b0402 0x112c5318717129e 0x643158b1f06fe)))) (q (q (q (w 0x31e3d986170536 0x1d7c04d80dd0165 0x1c5c0f483d70086 0x69414d862b163e) (w 0x271a059c7b30c2e 0x47c00080df820a 0x3a405981fd0476 0x1aac36886ef0dc6)) (q (w 0x253c0f481a503ee 0xdfc2258a630e2e 0x2c7c30b829b0c56 0x37a076c0c70f66) (w 0x1d7c08f80e90062 0x29436b86e30dee 0x1c5c0f486930d56 0x18ac1bf844b14c6))) (q (q (w 0x1ecc58f86170536 0x3a408286f28063 0x37e01880b107c6 0x31c076887f002a) (w 0xa6c531862b0e2e 0x642d586170896 0x9ea076c0950f66 0x10c059875f016a)) (q (w 0x54018820107ae 0x2c7c38b894f03d2 0x235c04a829b0c56 0x1bbc3688617034a) (w 0x642d5887b03ee 0xc63d9806f01da 0x112c531871701bd 0x1ecc30b829b0c56))))) (q (q (q (q (w 0x1ba204ac0c5018e 0x8ec2108a650996 0x7e4062809502a2 0x2c7c1bf844b129e) (w 0x185c14d80190c56 0x25601883d30f66 0x1d7c03d80151175 0x3a422686e303d2)) (q (w 0xdfc23a86ab0dee 0x185c225862b163e 0xa6c00c85ab14c6 0x5604a87170f66) (w 0x18403dc23d116d 0x1a4c35586c30dee 0x11d400a8a1b0402 0xdfc01883d3012a))) (q (q (w 0x2c7c3158a630896 0x1ecc30b829b03d2 0x560378717129e 0x18dc0274031916a) (w 0x1b5c36186f7016a 0x13d427986910006 0xd0413f88b10052 0x32840cc84190ff6)) (q (w 0x22dc45d8b2b0476 0x64037871703f2 0xdfc0188a1b002a 0xa6c100862b0176) (w 0x2c7c0048541129e 0x185c0f4875f0f66 0xa6c50d806f00f6 0x113404d4003929e)))) (q (q (q (w 0x106445d827f05b2 0x1b0c36886930332 0x6438b81e90d7a 0xa6c3158b1f06fe) (w 0x13a030c7b30c2e 0xf5c016806100f6 0x2ec50d806f0006 0x8043d986170c56)) (q (w 0xe4a781e90536 0x33d2016c67b06a5 0x894417882707f6 0xdda027c23b0ff6) (w 0x7a43af80ab0a8e 0x2c7c03787170c2e 0x113437440618f66 0xdfc039802e80f7))) (q (q (w 0x68430b829b0c56 0xbe00187b3163e 0x2cac03083d700f5 0x8ec1cd81fd14ca) (w 0x1c5c4a781e90516 0xa6c315837f002a 0x1ecc58f81a10c2e 0xbc37440618006)) (q (w 0x132c4a781fd07ae 0xdfc052875f0342 0x1ecc14d862b163e 0x299430b81e90006) (w 0x8f40228b2a80e7 0x68400a894f03d2 0xa6c315837f0006 0x1f7c3d98b1f0c2e))))))) (q (q (q (q (q (q (w 0x2c7c0048541018a 0x2b6437440458f66 0xddc1cd8105089a 0x1d7c3fd83290592) (w 0x19ec07c8061014a 0x11438b81e90996 0xdfc0d086a30062 0x2c7c30b829b0c56)) (q (w 0x2cea03dc0030f66 0x185c14d862b06fe 0xc3d98b1f0342 0x9fc16c809a812b) (w 0x254000810504f2 0x4c0a88001805e 0x7a434986d700f6 0xdfc00181a10e2e))) (q (q (w 0x2c7c30b829b0c56 0xb4451402f8f66 0x1fec16481e5009e 0x2c4532806104f6) (w 0x18ac018802f08fe 0x1ecc30b829b03d2 0x11417a8717129e 0x151c2b6402d818a)) (q (w 0x544053402f8342 0xbc3af8ad9012a 0x1a4c351878d0ece 0xe6c08280b10d56) (w 0x7a443382cf06ee 0xc0d080150e2e 0x185c14d862b06fe 0x1ecc037802d163e)))) (q (q (q (w 0x1a4c36b8000802b 0xc0d0871703d2 0x185c14d862b06fe 0x9ea000c7b3163e) (w 0x54400080b11526 0x18ac38b81e904ea 0x1ecc30b829b005a 0x4c03080728003)) (q (w 0x253c0fc82bb152a 0x185c14d802d0c56 0x22ec00080150f66 0x30c00240018032) (w 0xe544fc85068007 0x1dcc4ea401388d2 0x561fa89651146 0x6614b804b044d))) (q (q (w 0xd2016c0eb19a5 0x2212017c0db041a 0x269c3274015802a 0xd633480648063) (w 0x11633480f90579 0x217c3fd80b71171 0x13e40b883102fe 0x2a72030c0090c4d)) (q (w 0x55c4c940658072 0x12742318a8a80df 0x1ee49b838a80e7 0x2d7204ac317174d) (w 0x2faa04dc67901f2 0x9544ae82df0006 0x1960328c208007 0x17a052c65f127d))))) (q (q (q (q (w 0x2f4424405f8cbe 0x2ae1488942814f 0xe8c00440b18ac2 0x275c59540b38ac2) (w 0x11441ba80af016b 0x1d6c1e184a3089e 0x28640d187c90eea 0x1ecc03085410c56)) (q (w 0x17423c88bb0f86 0x329205bc62507a6 0x225205dc3d30096 0x1f0c3d980bb016e) (w 0x128c26d40b788f2 0x22ec31283d300ba 0x87c5bf40c3816e 0x91c3ef843b127a))) (q (q (w 0x20c442f888503de 0x1ef43d989590d3e 0x12c05d8849054e 0x11e405b80c3112a) (w 0x22ec31283d300ba 0x2a407e40b79146 0x212401185e70842 0x18205dc3d30096)) (q (w 0x22d2061c04113da 0xdf2062c77513ae 0x3143dd40c788f2 0x31645d84a308f2) (w 0x205c16d8a690d49 0x68c2c780a31062 0x22d423c862b1432 0x174063863f018a)))) (q (q (q (w 0x22ec251862507a6 0x6dc0ad40a38bce 0x14c450c80610ac2 0xeec11540c58cee) (w 0x14c42cb85570ae2 0x7c435b40c78cee 0x16541cf85490d66 0xb6c3d581950c86)) (q (w 0xd6c06380091062 0x1ec4496872b089e 0x28c2d580c50f6e 0xf4c02e847909fa) (w 0x128c1e180b70c4a 0x228c45d80bb112a 0x1eec0d1862a8147 0x113c1b487430ada))) (q (q (w 0xc7c39e876106ca 0x2aec2c983db11e6 0xf0c2d588b1083e 0x18fc61c854105b6) (w 0x128c31283d300ba 0x1cfc45184791176 0x18941e9805d0c7e 0x2de45d88a30946)) (q (w 0x113c50c8ab300c1 0x1d243a6872b0f6e 0x11e431f8585016e 0xf0c31283d300ba) (w 0x2de45188bb0946 0x150405781a30169 0x18ac227845106ea 0x1d6c3ba8a1900c2)))))) (q (q (q (q (q (w 0x2dc3e187c90f66 0x18941e9805d08f2 0x228c45d84a30786 0x2ec44a80a31062) (w 0xa405680988147 0x334c0488bea8053 0x22541e184a308a2 0x18ac42482910096)) (q (w 0x1f0c3d9875b007e 0xbfa04cc47907a6 0xac00280bf036a 0x9544ae82df17d6) (w 0x18ac14885e719a6 0x16dc424804b08f2 0xf4c02e83d316fe 0x10a444a40058c4a))) (q (q (w 0x772056c8bb0096 0x163c3b282dd05ea 0x190c31f80dd0b0a 0x11441ad80ad0186) (w 0x22d41e184a3089e 0x11e413a804b112a 0x179c5bf8099040a 0x22ec31283d300ba)) (q (w 0x28c00287b10e56 0x103c4f540ad9146 0x83c2c786db110a 0x22541a88b4108de) (w 0xf64038835f0fbe 0x1742f380990842 0x1cac45d862507a6 0x2b4424829b0f62)))) (q (q (q (w 0x1edc3a6899f116a 0x11e45bf80a3000a 0x1c444a40059146 0x1404cc3c30842) (w 0xf4c2f380ad1092 0xf4c04c40058146 0x164c57040998bce 0x11442ca8311012e)) (q (w 0x22542a084a3089e 0x1ad40898071185e 0x17445d842107b2 0x1cac5bf81e90bce) (w 0x16dc3e187b10132 0x11e41e98625007e 0x142d580a31146 0xe7c16e407196fe))) (q (q (w 0x190c227845101ba 0x3ec3d8892d0e56 0x19dc00182910c6e 0x22541e1820505ea) (w 0x25e1e988490096 0x1b4c014841f06e5 0x113c228839f11e6 0x3ec496872b07fa)) (q (w 0xf4c1cc82a50f62 0x217c25183c308f2 0x12c44a84a3012e 0x11e45bf80711092) (w 0x22ec31283d300ba 0x1600280a31146 0xba038c7991a01 0x2d84004856f00fe))))) (q (q (q (q (w 0xf4c312860104aa 0x225430a88a308f2 0x1fe0028b7f0072 0x18dc3db874d005d) (w 0xbc410981bd0056 0xe444a83d30c4a 0xbe03f800516fe 0x319c0ec407f841e)) (q (w 0x11e41e287510d3e 0xe444a83c31146 0x334a04bc817000a 0x15bc00240998c2a) (w 0x2b60ab86508147 0x12057c2e70cc6 0x96404b40b585e2 0x1fc05780a304b6))) (q (q (w 0x2b204bc5e7000a 0x28e03f8005016a 0x18dc3db89650205 0x2b610a80591546) (w 0xaac1bb8b65185d 0xb2417686471092 0x1cac227835b015a 0x319c31b87b10e2a)) (q (w 0x179c5bf80970146 0x18541e188a308f2 0x2bc0328039112a 0x275a03fc00500fe) (w 0x26d204bc479077e 0x297c00240a38012 0xbe03f802f04b6 0x184485851b0145)))) (q (q (q (w 0x2a9c00a40418082 0x56288833107a6 0x22d2037c06f0009 0x197c32385fd002a) (w 0x228c23c806500de 0x1401c88950786 0xdb402088b4802b 0x6fc0cd805f17da)) (q (w 0x11e400a85a90386 0xe444a86151146 0xac04b4015800a 0x2e7409688b5093a) (w 0x228c5ed80a50bfa 0x540028039112a 0xd1c518401596fe 0x1edc3dd874d0eea))) (q (q (w 0x185423c899b00c6 0x1940028039112a 0x22145bf88a3081e 0x212458988b28083) (w 0x5fc42f80b903da 0x205c458837b0eaa 0xe444a83c31146 0x22d40178015000a)) (q (w 0x22c2020c8850082 0x228c02088850666 0x540028039112a 0x18b404080088083) (w 0x266c19688490536 0x228c23c86b70f6e 0xe444a86150786 0xd6c571405f800a)))))))) (q (q (q (q (q (w 0x338c2b0855f0c5a 0x2894018864f037e 0xbac4b58599093a 0xe444a8615185e) (w 0xcb451140318cbe 0x228c23c803100be 0x1401c88950786 0xc640b8015005e)) (q (w 0x2f1202fc0151161 0x319c04b849d16a6 0x22d43cb88b305d6 0xe444a88a300be) (w 0x23ca018c031000a 0xa202fc4a1094a 0x2fba014c067078e 0x1144014807505a2))) (q (q (w 0x1a3c36286d500be 0x1a7c27984f50d16 0x10c38586b70e56 0x108c3db87b10f7a) (w 0x217c04c821f0182 0x11e4458883102fe 0xc433186150786 0x5402083ef102e)) (q (w 0x1401c8895005e 0x18ca002c5e71146 0x189402740158cf2 0x344163402988e2) (w 0xd6c04885570512 0x113c22882c90b0a 0x12c4375892f0186 0x1ec4496872b110a)))) (q (q (q (w 0xf0c312805d19a6 0xf4c025889508e2 0xbe00280271176 0x2e01180a90015) (w 0x2124148804b0005 0x9c02e89f30c56 0x2dfc31283d3000a 0x1e402c8b048007)) (q (w 0x12c424803f0d92 0xf4c12a800301d6 0x2caa001cb7f0092 0x2a4c0f48b450832) (w 0x2402585411092 0xe6452888950902 0x1c6445d885f07ee 0x2dfc3db81a50e4a))) (q (q (w 0xf4c002802700ba 0x100403e40318c4a 0x138c05e85610012 0x8c02588490656) (w 0x1401388bb07a6 0x2dfc3ef82390092 0x2c402d40418ff6 0x3ac1b5863700c2)) (q (w 0xc0bf8041112a 0x22ec3db80310cf2 0x1894002802700ba 0x12400683d30b7a) (w 0x1fec5bf87df0472 0x12c1c188488007 0x1d3437f85d7112a 0x16f43fd80490006))))) (q (q (q (q (w 0xe5bf83d30fbe 0x27cc31580ab1091 0x1584004874d0f6e 0x16f4024836b07ba) (w 0x22541e184710fbe 0x17445d80030016 0x18941e98005004e 0xa4400a400396fe)) (q (w 0x27cc3158cd31092 0x2dfc312802700ba 0x11c4001800504de 0x361e9800b112a) (w 0x2b9c04a82b718f9 0xe44202840719e2 0xde431f8885093a 0x182400687b1125a))) (q (q (w 0x158400480a91162 0x1894013805d1176 0x2c44a826f0886 0x1418a88b507a6) (w 0xaa4239400d8006 0x23dc10381d30086 0x20c427986f901b2 0x140c28486af02fe)) (q (w 0x2214071830d0722 0xa0c31f85b30b6a 0x182428f815d06f2 0x1c2c3a684710786) (w 0x1ee43cc87b70efe 0x565cd87b1125a 0x20c4072804710bd 0x44c29a8af71166)))) (q (w 0x3400a88b10152 0x1894013805d1176 0x2254137815116fe 0xc5445a83d30016) (w 0x5c003000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229256563482677),(1,1121495273463324757),(2,136904231067733),(3,954870335467126933),(4,15704498285),(5,1121495274604175445),(9,42540184473064157056209813021739434044),(11,66528037625943),(12,7748497027419855854985855988875374),(13,1135028616763703469),(16,42540407648899576916640359074885861529),(17,136904634491092),(18,2877935291871418138654),(19,17114800353),(20,475423987851963032288927375445),(21,855777396077862965),(22,114855996598674595161022586),(23,616566683009367512142807277653),(25,1085495069048881318),(26,1148541612991111321),(27,116558635663509),(28,2089179),(29,873787398487720084),(31,15385706070337602936885),(34,9408924968810079256729),(37,136903896236219),(38,1144046259231064117),(40,7896161332229927804992),(41,15571148998),(42,4612100383681926307882),(43,524944007422659008266870423701),(46,1144052860529049723),(48,1711496509650845788),(52,140204713058539),(53,72846340961481333786484887),(56,128455452640445521468424296),(57,76775054677783553795899487),(61,9335115474518916300993),(65,2535600813079384811833132333932603),(66,9371765736944067092537),(73,68010158000122905893290137),(77,9187491964739139371161),(78,103372529531964217392562246),(79,16644964457),(80,72846082662024456885960857),(83,1080966176425631797),(89,127006143389805),(100,7084306412612870471737),(101,15772237991),(105,1148550411903049921),(106,309521886228221842476975431721),(107,71939609631197679930515607),(112,1085491219281576092),(114,1121523865665151129),(115,1148544910854889641),(120,72846082657525256110481568),(121,77378373745326615895974041),(128,129208120066218),(133,9445818464107210014951),(142,72846377827951733141864608),(146,98967523492005),(147,11476992165),(150,15571148971),(155,100066833408057),(156,123159530381401),(160,140200686051497),(163,105564391546937),(164,100063679021121),(169,61662338058802992224895112),(171,15034212566),(173,1085496718383702182),(175,75263934175139728844816520),(176,8121016376),(181,105561236906039),(185,72846303896839356083912868),(187,76170148920004485466980501),(194,105565331071033),(196,129208187412649),(197,6862751804750760943636),(198,129203757678755),(203,98964167516225),(205,15571148991),(207,7896071247043240837177),(215,3894638629537753986648623473819708),(219,1153054011597586599),(228,16107118680),(235,72846562344937563964932272),(241,633901773564549400996802396320),(260,126456723570809),(263,136903627563161),(277,1153054011329142992),(287,126455112474680),(294,968378385771700377),(295,126455112474712),(296,968380035039043737),(297,118210453495961),(299,1040449723704877209),(312,15436030040),(313,596756921522908011636685324451),(315,126458871316601),(322,117661972242521),(326,15436030057),(330,9371810783939215573055),(337,83571004678209),(339,1144019870952112191),(348,112163139592373),(355,9298226471827102138524),(380,1022595298862900288690424864850),(391,138554371817629),(407,140203236532417),(417,8744815164409612288203),(423,106389346379243693456162887),(430,72846562344937012799742121),(435,127558852731075),(438,1071985918561763498),(444,14093884491596093415511),(455,9445818464106941358256),(456,118209849516185),(457,15906537669),(459,9445818439364708327584),(462,72846082535912671599263897),(469,1148547113099509926),(471,16175128745),(478,1153061708111864032),(485,8781690616715293311145),(496,1153061708313141463),(499,1071984270166909123),(500,14093884496544566796367),(502,127006546526391),(509,8892344059559786389657),(522,1044962119492493478),(525,1035945570160394329),(537,132506722295991),(553,968374537346687129),(598,968380584794800279),(605,118209782390937),(640,15503769771),(659,14057472952937682559080),(668,9445818439364976795808),(693,66527366127641),(700,139104396091548),(703,130857655845051),(712,66526158192681),(727,1148550411634155686),(734,14228324441),(750,17114734785),(802,15436415081),(860,77380144655277889508679840),(867,968380035307593881),(882,12618009845614873600022),(894,75263934278727468076679304),(901,3449143),(935,1085498367583641769),(954,3514721),(956,136901613240344),(968,104465954169003),(981,1720444882952609847),(985,3416445),(1079,1040437629345521833),(1134,123159664599129),(1135,136355549855849),(1150,1148524020402397338),(1164,17046675579),(1167,1085496718316355754),(1172,869297544769233062),(1174,3383679),(1183,1153061708514517182),(1190,1013430327178879126),(1202,3449175),(1203,9445818464106941513904),(1206,3137917),(1209,314474553411850532668047794217),(1212,66526359593015),(1215,968391031161823382),(1218,9445818460808339390640),(1219,16107503721),(1226,106115624263849),(1227,130857454854307),(1235,15839617215),(1238,103915929796773),(1266,8121098325),(1313,1040435979876753577),(1319,1711436585126076507),(1321,116560313409685),(1334,132507057873052),(1345,819747501359702073),(1355,98967321780281),(1358,123159933796447),(1377,968378385838825625),(1383,999917329071923353),(1385,756688308402659385),(1390,8120868920),(1403,131957099847791),(1406,117661972242536),(1411,968380035106267289),(1418,855785096552456355),(1427,107214867234971),(1428,968374537346662553),(1436,92367097372725),(1456,140754603040951),(1470,102266796671027),(1471,2039860),(1485,14020097521898660520021),(1489,119860459299015),(1495,131956831363160),(1498,127558852534438),(1502,9445813953359817408672),(1503,66527433334839),(1509,66527433515093),(1514,126455112474729),(1520,1040432131384615062),(1521,1040435979809628329),(1524,1085494516742807721),(1525,869298094726373530),(1526,1071983719337189542),(1529,15033376872),(1536,11275280489),(1545,117659959255191),(1549,123159530414173),(1554,136354475982937),(1557,123159664648287),(1563,72846082585455016682102953),(1566,864790095776915560),(1574,986394983572717723),(1581,127006143709347),(1584,864791195288543289),(1585,1482836),(1596,123159530381416),(1597,873797844385079445),(1598,968380583385440407),(1616,100067638714425),(1617,100065759666233),(1627,15503769791),(1646,75263934269720270768119944),(1649,864793395117137981),(1650,1116998272919437369),(1666,633893007081312119729128022171),(1675,1080966177231274111),(1687,105565196853305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x20c41bc8ac31109 0x1de4458892d0592 0x217c3d880d505a6 0x22540728471005a) (w 0x22ec011853b0ff6 0xf4c002802700ba 0x2c03b8b7f0c4a 0x15a006c003116a)) (q (w 0x26c0af814b0562 0x345c017892905be 0x22ec1e9825b0722 0x2c0088005004e) (w 0xba00ac00d0006 0x2dfc013804d19ba 0xc0058011000a 0xa3c010402f802a))) (q (q (w 0x100c2808cb70cf2 0x57c5de808d14a6 0x44221867901f2 0x2457b80708043) (w 0x6fc016836d0f72 0x70c1798bed0096 0x9c02e88bb038e 0x8400a8987116a)) (q (w 0xc005800d005e 0xb631283d3000a 0x16142d28009035d 0x2bdc0d74031930e) (w 0x2c4c388b51176 0xf4c002802700ba 0x15fc05340418c4a 0x84018802d0082)))) (q (q (q (w 0x2c45a800d005e 0xf4c02e8b7f0006 0x1401388bb0c4a 0x15842ac80088087) (w 0x9c02e80310086 0x340178021116a 0xf4c00280030016 0x2dfc016802b0c4a)) (q (w 0x20c42c289728087 0x242ac87fb10be 0x2402040478ac2 0x8462d818d19c6) (w 0x2c092862507a6 0xbc0068043037a 0x152024c0050006 0x225442482a708e2))) (q (q (w 0x35c045894d02ee 0x5f40de81c10092 0x1894010802d0086 0x110c5bf802707a6) (w 0x3400a800b0022 0x860028003005e 0x1044cb809306d9 0x4b401580470062)) (q (w 0x9b430283670336 0x3400a802f0042 0x9c02e88bb116a 0x110c5bf862507a6) (w 0x3600580050006 0x21c01e81770315 0x6dc20384dd0ac2 0x144c10e806b0456))))) (q (q (q (q (w 0x39430780530336 0xf4c31285310b3e 0x2c008844316fe 0x14001800d0cea) (w 0x83c37e8028802b 0x4422180271176 0x225400280030016 0x861e980150046)) (q (w 0x6fc08b800718f9 0xc1c4d680cd0386 0x57c07c81df073a 0x84036802904da) (w 0x22ec00a8023112a 0x4400183d3004e 0x1400686750016 0x19d41cb8cdc800f))) (q (q (w 0x38200ac26d01f2 0x474276801b019e 0x149c030401b811e 0x1e442ac40218c8a) (w 0x3d42cd8a6d134e 0x183c01084c90036 0x2254238802904b6 0x9c02e88bb0046)) (q (w 0x5433a84430c4a 0x2c008800d000e 0x6e1e980050006 0x2e6c424804b1129) (w 0x243e187b3007e 0x22ec2c285970032 0x545bf862500ba 0x96c1e9800b0022)))) (q (q (q (w 0x110c00d85310c1e 0x1c001800d0cea 0x20c200cc005004e 0xa1c14a8b7d0416) (w 0x1edc187870b058e 0xac18b86290abe 0x4bc0e181bd067e 0x42c28985110ac2)) (q (w 0x183c10e825b0032 0x1c00a801b0a62 0x2c008800d0cea 0x1745bf80030886) (w 0x18941e98005004e 0xe2f288730bce 0x54a002c26901e5 0xae435c80f70386))) (q (q (w 0x1e1dc867b186e 0x2ed2005cad30191 0x7941ce400d8422 0x56178824c8023) (w 0xe2f180031171 0x6601c89191171 0x6444a86151171 0x6e00188b68033)) (q (w 0x6a010c66516c1 0x22da011c83102d6 0x34c001802302c2 0xc5c1b640238042) (w 0x70c0df83ab0202 0x8c2cc88b10072 0x218420d89788047 0x9e00188c11066)))))) (q (q (q (q (q (w 0x9c4188523177d 0xf840698023127e 0x6c2cc80210cca 0x217a010c0d310be) (w 0xbbc2bf40238bba 0xa8c45b40278b32 0xc01080231146 0x157c5d1840a8053)) (q (w 0x9345948649037a 0xae0368b610072 0x19245d180cb0435 0xe42f78acf12fe) (w 0xac001806d16c2 0xa342fa402b8292 0xbd42f68ce5005b 0x86a017c1390006))) (q (q (w 0x2e8c2af81bd05e2 0x1034017806d0812 0xa445b80390056 0x1a401080230b32) (w 0x318a014c0030ae2 0x2a7445188170106 0x221411b88b11092 0x22dc46e88b90bee)) (q (w 0x1a401180270052 0x9e00180390042 0xd0c0ad81bd123d 0xe401383bd0b82) (w 0x17b409c40278042 0x22dc17a85f3187a 0x8c2d7815b0a36 0x15640de80030042)))) (q (q (q (w 0x22c2013c0270b32 0x17b413b4029832e 0x8c013801b0052 0x9a400740218042) (w 0xc46f402382ea 0xa60018866804f 0x3092015c0030889 0xc04f402f8006)) (q (w 0xc609c81c88007 0x225201cc61d0c85 0x328400d403d88c6 0xa60288028807f) (w 0x2652010c0211175 0x19cc0f1404185ca 0xbe017809c8087 0x2252009c38d0025))) (q (q (w 0x119444a4047989a 0xee023803a8093 0x8e0f2802302e5 0x14a002c2bf0009) (w 0x19c4002404780d6 0x155a002c1e50af2 0x6e40b8404b86ba 0x1f7a026c13d162a)) (q (w 0x132027c85f0486 0x39c013404d8242 0x27944394027930e 0x6c2f48051916a) (w 0x1560a2841480a7 0x34bc2fa83af1801 0x82202bc0530bd6 0x15e00d80570bd6))))) (q (q (q (q (w 0x17e2013c0270be5 0xc2fa405b851a 0x17e020805680bb 0x205a031c3af00a5) (w 0x6c45887df0ad6 0x3c403d406580c6 0x1413484390086 0x14c032805701f2)) (q (w 0x4e40318270800b 0x17ac2f480050036 0xebc142805a800b 0x142f585e9007e) (w 0x16029805f0036 0x205c4398b390b21 0x6c00287fb000a 0x64002c5eb0bd2))) (q (q (w 0x10e00288b88033 0x259a029c5330311 0x14cc2ce866703ca 0x16e36387de80af) (w 0x22d202fcc010be9 0x17202fc05f075e 0xb6016805f0b56 0x189a02ec0051009)) (q (w 0x142c0405f8032 0x16002883a80c7 0x18fa032c0190c85 0x6403040678032) (w 0x6600c83e880c3 0xa1a034c02d0035 0x874583406b85be 0x1b60348d2f007e)))) (q (q (q (w 0x1b4034823d0fbd 0x34ba036c01b102e 0x1be01f8b3904a2 0x6c03688dd04e1) (w 0xfc17283fa80db 0x2ce469787df00d2 0x205c0368069047a 0x34bc00d406d8036)) (q (w 0xfc5f48a9680e3 0x1c400d806900da 0xb6401c406980d2 0x1a445a40398972) (w 0x140c086802480d3 0xe400c83f10a12 0x1df43e185f300ce 0x147442488850002))) (q (q (w 0x8143ef806f0b1a 0x1a411e823b007e 0x50445d4001805a 0xb401f80011672) (w 0xb402d803e8003 0x6400b88848033 0x1a4016823d0002 0x602188b1102e)) (q (w 0x293c02f847110e1 0xfc1f68000802f 0x600d802d043a 0x6c0008d2f0059) (w 0x11200cc5ed0003 0x2012c00104ba 0x10e45de4015802a 0xe607c86690982))))))) (q (q (q (q (q (q (w 0x2f8201fcc1b00c1 0x12a006ca43001a 0x6443940458b2e 0x15e19780568097) (w 0xe62de80390509 0x2fb4007804d0959 0x92c0a28be104ae 0x6409c404d8002)) (q (w 0x9143fd405b84e2 0x28407840678fbe 0x3e400882b90772 0x1f5a034c0010872) (w 0x9c2036c8290462 0x1a400c806d084a 0x16c016821d0082 0x94c2de824e8083))) (q (q (w 0x3c2034c0410032 0xa4415c82c90026 0x3e40ef8309060e 0x2a0c04280138872) (w 0xb410e804100d2 0x106000805b0cf6 0x17b402dc28d15f9 0x10602180010082)) (q (w 0x2a034c04f0059 0x114c027406d8976 0x1be000802d0082 0x1be037801900b5) (w 0xa4038c2410fe5 0xb2014c19f0826 0x1be020806f028e 0x10403781850059)))) (q (q (q (w 0x1be60085f28083 0xfb203acc0115f9 0x1de020802d043a 0x45f181c70099) (w 0x1dc020802d00da 0x14cc006404d8002 0xa4037400d8002 0x104026800d0032)) (q (w 0x360168077043a 0x136000813f04e5 0x12036c3af0081 0x2fca002c05d045e) (w 0x4a02ec06d1802 0x214002805d0cf6 0xb410e806d1506 0x75a002c001001a))) (q (q (w 0x50c011401383ca 0x14cc00980630246 0x4e000804100a6 0xf4032896d002d) (w 0xb2419f8b2700e6 0x55c0a183cb0066 0x259401740238a66 0xc64198803f0f6e)) (q (w 0x2401140338086 0x7c0c9801d0086 0x134002801900a6 0xe341ae802d043a) (w 0x79402085330b9a 0x59c289401d8026 0x22404582fd0406 0x1eac415401f8002))))) (q (q (q (q (w 0x21244b2892d0dca 0x5c3db87b11146 0x16460980730092 0x23740268c7b003e) (w 0xe240f28533071e 0x2445d801d072a 0x1401580530086 0x64016821d001a)) (q (w 0xcc00080130082 0x22ec00e83890726 0x10400c800500a6 0x328c020859f0026) (w 0xe3a004c02d001a 0x14cc00882b90b3e 0x4e000867b03ca 0x4c00780071309))) (q (q (w 0x14cc0f280090cf6 0x4020802d043a 0x1c2f68074800f 0x340c28001000a) (w 0x1600c8051005a 0x17cc003c4250095 0x215a001c0030013 0x504002400d80e2)) (q (w 0x15c0128276801f 0x2eba009c019000a 0x6400280310072 0xcbc01840178026) (w 0x4c00c8005002e 0x3e016800f1946 0x640078c0118f1 0x4c01a81368027)))) (q (q (q (w 0x19c0078005005a 0x1d3a007c02d001e 0x17b4002805b0b3a 0xa140e4800108a6) (w 0x61400085ed08a6 0x2f52009c02d001e 0x67c5e5851b0866 0x340028c61002a)) (q (w 0xb400780130032 0x9c00a8028801b 0x4c630800d0032 0x40078005005a) (w 0x16016800f009e 0x23f417186671a09 0x3600081e5055a 0x4e407c867b0a71))) (q (q (w 0x400285ed055a 0x11c63d803a801f 0xba009c00107ce 0x22ec0098c2b069e) (w 0x1edc3dd89650eea 0x146c09c80b300be 0x167c02688a31836 0x440068c79051a)) (q (w 0x1415685ed04be 0x1ec45cd40138002 0x8402282f90ac2 0x41e18005055a) (w 0x22ec17c87b0802b 0x4c1e1801500c2 0x31e460d88a3051a 0x4400685ed10e6)))))) (q (q (q (w 0x400282ad04be 0x3c2f9400d8086 0xe001800d1802 0x98c28d80550519) (w 0x61456e400d8002 0xc004800d10e6 0x8fa004c0010bda 0x12ec000400d8052)) (q (w 0xc00685f2801f 0x3600c800f17aa 0x4142814d1651 0x64600800d0be6) (w 0x31842fa400d8012 0x240068c010006 0x2615680008007 0x2006c2030001))) (q (q (w 0x49c00640018492 0x2fac0358001006e 0x9c2000c003000a 0xc6514007800e) (w 0x16f4002886f0bee 0x1e00180070032 0x1e003800300d1 0x17da006ca830bed)) (q (w 0x24000400b8016 0xc2de800d000a 0x16f400580070032 0x6c00380030032) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h50 h58 h59 h64 h79 h100 h103 h114 h122 h123 h125 h188
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u36 := (R (R (R Z4106 u50 50) u100 100) u114 114)
  have u87 := (R (R (R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72) u79 79) u103 103)
  have u23 := (R u87 Z1110 87)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4044,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1294 u58 58),Z2203,(R u122 Z3091 122)⟩,⟨⟨Z558,Z4123,Z558,Z558⟩,Z1457,Z2346,Z3313⟩,⟨Z792,Z1635,Z2607,Z3568⟩,⟨Z1022,Z1926,(R Z2804 u114 114),Z3789⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4061,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1377,Z2235,(R u57 Z3123 57)⟩,⟨⟨Z616,Z4139,Z616,Z616⟩,Z1492,Z2384,Z3341⟩,⟨Z873,Z1698,Z2654,Z3614⟩,⟨(R u6 Z1076 6),(R u7 Z1976 7),(R u87 Z2841 87),Z3837⟩⟩,⟨⟨⟨Z425,Z4079,Z425,Z425⟩,Z1393,Z2265,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4155,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1529,Z2414,Z3415⟩,⟨(R u87 Z929 87),(R (R (R Z1795 u67 67) u100 100) u103 103),Z2700,Z3670⟩,⟨(R u87 (R u71 Z1152 71) 87),(R u57 Z2067 57),Z2896,Z3881⟩⟩,⟨⟨⟨Z490,Z4096,Z490,Z490⟩,Z1414,(R (R Z2325 u105 105) u125 125),Z3296⟩,⟨(R u7 Z704 7),(R u87 Z1562 87),Z2476,Z3491⟩,⟨Z974,Z1860,Z2753,Z3735⟩,⟨Z1200,(R Z2142 u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4048,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1330,(R (R Z2220 u105 105) u123 123),Z3095⟩,⟨⟨Z576,Z4127,Z576,Z576⟩,(R (R Z1477 u89 89) u125 125),Z2356,Z3318⟩,⟨(R u1 Z804 1),Z1639,(R Z2619 u59 59),Z3574⟩,⟨Z1039,(R u70 Z1941 70),Z2808,Z3806⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4066,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1381,Z2239,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z633,Z4143,Z633,Z633⟩,Z1499,Z2389,Z3376⟩,⟨(R (R Z895 u66 66) u114 114),(R (R (R Z1742 u66 66) u100 100) u114 114),(R u36 Z2664 36),Z3619⟩,⟨(R u70 Z1093 70),(R u36 Z2016 36),(R u87 Z2850 87),Z3854⟩⟩,⟨⟨⟨Z437,(R (R Z4083 u50 50) u114 114),Z437,Z437⟩,Z1402,Z2276,Z3247⟩,⟨⟨(R u70 Z673 70),Z4159,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1534,(R (R Z2434 u79 79) u103 103),Z3433⟩,⟨(R u87 Z937 87),(R u36 Z1802 36),Z2712,Z3707⟩,⟨(R u87 Z1158 87),(R u57 Z2076 57),Z2906,Z3885⟩⟩,⟨⟨⟨Z503,Z4100,Z503,Z503⟩,Z1418,Z2329,Z3300⟩,⟨Z752,(R u87 Z1569 87),Z2484,Z3509⟩,⟨Z981,Z1886,Z2767,Z3749⟩,⟨(R u57 Z1223 57),(R u122 Z2160 122),(R u122 (R u121 Z2978 121) 122),Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4053,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,Z1365,(R u36 Z2225 36),(R u57 Z3106 57)⟩,⟨⟨Z580,Z4131,Z580,Z580⟩,Z1481,Z2361,Z3323⟩,⟨(R u1 Z811 1),(R u1 Z1659 1),(R (R Z2641 u113 113) u123 123),Z3579⟩,⟨Z1048,(R u70 Z1949 70),Z2817,Z3823⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z4070 u50 50) u114 114),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1385,(R u36 Z2243 36),(R u122 Z3195 122)⟩,⟨⟨(R u6 Z642 6),(R (R Z4147 u50 50) u114 114),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1510,Z2394,Z3384⟩,⟨Z902,Z1746,Z2678,Z3652⟩,⟨(R u70 Z1103 70),(R u36 Z2023 36),Z2869,Z3873⟩⟩,⟨⟨⟨Z450,Z4087,Z450,Z450⟩,Z1406,Z2299,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4163,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1540,(R Z2456 u64 64),Z3441⟩,⟨Z951,(R u36 Z1817 36),Z2722,Z3715⟩,⟨Z1181,(R u57 Z2083 57),Z2910,Z4017⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u79 79),Z4115,(R (R Z521 u67 67) u79 79),(R (R Z521 u67 67) u79 79)⟩,Z1423,Z2335,Z3305⟩,⟨(R Z763 u8 8),(R u87 Z1578 87),(R u57 Z2499 57),Z3519⟩,⟨Z998,(R (R Z1904 u69 69) u103 103),Z2782,Z3759⟩,⟨(R u57 Z1231 57),Z2175,Z3052,Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4057,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1373 u123 123),Z2229,(R u57 Z3116 57)⟩,⟨⟨(R Z601 u5 5),Z4135,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1487,Z2380,Z3333⟩,⟨Z845,(R (R Z1687 u105 105) u113 113),(R (R Z2646 u113 113) u123 123),Z3593⟩,⟨(R u6 Z1067 6),(R u7 Z1965 7),Z2834,Z3829⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4074,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1389,Z2256,(R Z3208 u125 125)⟩,⟨⟨(R u6 Z650 6),(R (R Z4151 u50 50) u114 114),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1518,Z2401,Z3390⟩,⟨(R (R Z924 u3 3) u23 23),Z1763,(R (R Z2694 u100 100) u114 114),Z3658⟩,⟨(R u87 (R u71 Z1144 71) 87),Z2051,(R Z2884 u64 64),Z3877⟩⟩,⟨⟨⟨Z474,Z4092,Z474,Z474⟩,Z1410,Z2306,Z3292⟩,⟨⟨(R u7 Z695 7),Z4167,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1550,(R Z2461 u64 64),Z3456⟩,⟨Z965,(R u36 Z1825 36),(R (R Z2748 u113 113) u125 125),Z3721⟩,⟨(R u87 Z1193 87),Z2130,(R u57 Z2925 57),Z4022⟩⟩,⟨⟨⟨Z551,Z4119,Z551,Z551⟩,Z1450,Z2341,Z3309⟩,⟨Z784,(R Z1610 u64 64),(R u57 Z2506 57),Z3545⟩,⟨Z1002,(R u6 Z1920 6),Z2793,Z3767⟩,⟨Z1269,(R Z2194 u59 59),(R (R (R Z3076 u58 58) u59 59) u188 188),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4045,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1316 u89 89),Z2214,(R u122 Z3092 122)⟩,⟨⟨Z562,Z4124,Z562,Z562⟩,Z1462,Z2348,Z3314⟩,⟨(R u1 Z795 1),Z1636,(R Z2615 u59 59),Z3569⟩,⟨(R (R Z1027 u5 5) u23 23),(R u70 Z1935 70),(R Z2805 u114 114),Z3791⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4062,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1378,Z2236,(R u57 Z3124 57)⟩,⟨⟨Z625,(R (R Z4140 u50 50) u114 114),Z625,Z625⟩,Z1493,Z2385,Z3372⟩,⟨Z882,(R u36 Z1704 36),(R u36 Z2655 36),Z3615⟩,⟨(R u6 Z1077 6),(R u7 Z1977 7),Z2843,Z3839⟩⟩,⟨⟨⟨Z431,Z4080,Z431,Z431⟩,Z1394,Z2268,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4156,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1530,Z2420,Z3417⟩,⟨(R u87 Z931 87),(R (R (R Z1797 u67 67) u100 100) u103 103),Z2703,Z3675⟩,⟨(R u87 (R u71 Z1153 71) 87),(R u57 Z2070 57),Z2901,Z3882⟩⟩,⟨⟨⟨Z493,Z4097,Z493,Z493⟩,Z1415,(R Z2326 u125 125),Z3297⟩,⟨(R u7 Z706 7),Z1564,Z2479,Z3495⟩,⟨Z976,Z1869,Z2755,Z3737⟩,⟨Z1204,(R Z2143 u58 58),(R u122 (R u121 Z2973 121) 122),Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4049,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1344 u59 59),(R (R Z2222 u105 105) u123 123),Z3096⟩,⟨⟨Z577,Z4128,Z577,Z577⟩,(R Z1478 u125 125),Z2357,Z3319⟩,⟨(R u1 Z806 1),(R u1 Z1644 1),(R Z2620 u59 59),Z3575⟩,⟨(R u87 Z1041 87),(R u70 Z1944 70),Z2809,Z3811⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4067,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1382,(R u36 Z2240 36),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4144,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1500,Z2390,Z3378⟩,⟨(R (R Z896 u66 66) u114 114),(R (R (R Z1743 u66 66) u100 100) u114 114),Z2665,Z3620⟩,⟨(R u70 Z1097 70),(R u36 Z2017 36),Z2859,Z3861⟩⟩,⟨⟨⟨Z440,Z4084,Z440,Z440⟩,Z1403,Z2280,Z3257⟩,⟨⟨(R u70 Z674 70),Z4160,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1535,Z2435,Z3434⟩,⟨Z939,(R u36 Z1803 36),Z2713,Z3708⟩,⟨Z1163,(R u57 Z2078 57),Z2907,Z3886⟩⟩,⟨⟨⟨Z504,Z4101,Z504,Z504⟩,Z1419,Z2330,Z3301⟩,⟨Z755,(R u87 Z1571 87),Z2485,Z3510⟩,⟨Z986,Z1895,Z2768,Z3756⟩,⟨(R u57 Z1225 57),(R u122 Z2163 122),(R u122 (R u121 Z2979 121) 122),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4054,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1370 u89 89) u123 123),Z2226,(R u57 Z3110 57)⟩,⟨⟨Z590,Z4132,Z590,Z590⟩,Z1482,Z2362,Z3325⟩,⟨(R u65 Z821 65),(R u65 Z1670 65),(R (R Z2642 u113 113) u123 123),Z3581⟩,⟨(R Z1055 u69 69),(R u70 Z1950 70),Z2823,Z3824⟩⟩,⟨⟨⟨Z391,Z4071,Z391,Z391⟩,Z1386,Z2250,(R u122 Z3197 122)⟩,⟨⟨(R u6 Z644 6),(R (R Z4148 u50 50) u114 114),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1511,Z2396,Z3385⟩,⟨Z907,(R u36 Z1748 36),Z2680,Z3653⟩,⟨Z1105,Z2025,(R Z2880 u64 64),Z3874⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4088,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1407,Z2301,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z688 7),Z4164,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1541,(R Z2458 u64 64),Z3443⟩,⟨Z952,(R u36 Z1820 36),Z2729,Z3716⟩,⟨(R (R Z1184 u8 8) u23 23),Z2117,Z2911,Z4018⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u79 79),(R (R Z4116 u50 50) u114 114),(R (R Z522 u67 67) u79 79),(R (R Z522 u67 67) u79 79)⟩,Z1427,Z2337,Z3306⟩,⟨Z777,(R Z1583 u79 79),(R u57 Z2502 57),Z3521⟩,⟨Z999,(R u6 Z1909 6),Z2783,Z3760⟩,⟨(R u57 Z1232 57),Z2188,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4058,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1374 u89 89) u123 123),(R u36 Z2231 36),(R u57 Z3117 57)⟩,⟨⟨(R Z602 u5 5),Z4136,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1488,Z2381,Z3335⟩,⟨Z847,Z1693,Z2647,Z3596⟩,⟨(R u6 Z1069 6),(R u7 Z1967 7),(R u87 Z2836 87),Z3830⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4075,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1390,Z2259,Z3211⟩,⟨⟨(R u6 Z651 6),(R (R Z4152 u50 50) u114 114),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1519,Z2404,Z3410⟩,⟨(R u87 Z925 87),(R Z1772 u3 3),(R (R Z2696 u100 100) u114 114),Z3661⟩,⟨(R u87 (R u71 Z1146 71) 87),(R (R (R Z2059 u72 72) u100 100) u103 103),(R Z2885 u64 64),Z3878⟩⟩,⟨⟨⟨Z478,Z4093,Z478,Z478⟩,Z1411,Z2311,Z3293⟩,⟨(R u7 Z697 7),Z1553,Z2466,Z3469⟩,⟨Z966,Z1852,(R Z2750 u125 125),Z3722⟩,⟨(R u87 Z1194 87),(R Z2138 u58 58),(R u57 Z2926 57),Z4023⟩⟩,⟨⟨⟨Z552,Z4120,Z552,Z552⟩,Z1451,Z2342,Z3310⟩,⟨(R (R Z786 u72 72) u79 79),(R Z1613 u64 64),(R Z2511 u50 50),Z3563⟩,⟨Z1003,(R u6 Z1923 6),Z2794,Z3784⟩,⟨(R Z1291 u58 58),(R Z2195 u59 59),(R (R (R Z3078 u58 58) u64 64) u188 188),(R (R Z4041 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1322,(R (R Z2217 u105 105) u123 123),(R u122 Z3093 122)⟩,⟨⟨Z574,(R (R Z4125 u50 50) u114 114),Z574,Z574⟩,Z1468,Z2351,Z3316⟩,⟨(R u1 Z798 1),Z1637,(R Z2616 u59 59),Z3570⟩,⟨(R u87 Z1032 87),(R u70 Z1938 70),Z2806,Z3801⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23),Z4063,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23)⟩,Z1379,(R u36 Z2237 36),Z3158⟩,⟨⟨(R (R Z627 u69 69) u79 79),Z4141,(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,Z1494,Z2386,Z3373⟩,⟨(R Z892 u66 66),(R (R Z1718 u2 2) u50 50),Z2656,Z3616⟩,⟨(R u70 Z1089 70),(R u7 Z1978 7),(R u87 Z2845 87),Z3840⟩⟩,⟨⟨⟨Z433,Z4081,Z433,Z433⟩,Z1395,(R Z2270 u100 100),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4157,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1532,(R (R Z2430 u79 79) u103 103),Z3424⟩,⟨Z933,(R u36 Z1800 36),Z2706,Z3689⟩,⟨(R u87 (R u71 Z1155 71) 87),(R u57 Z2072 57),Z2902,Z3883⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4098,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1416,(R (R Z2327 u105 105) u125 125),Z3298⟩,⟨Z739,(R u87 Z1565 87),Z2482,Z3501⟩,⟨Z977,(R Z1875 u5 5),Z2761,Z3739⟩,⟨Z1207,(R u122 Z2155 122),(R u122 (R u121 Z2975 121) 122),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z4050,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1345 u59 59),Z2223,Z3097⟩,⟨⟨Z578,Z4129,Z578,Z578⟩,(R (R Z1479 u89 89) u125 125),Z2359,Z3320⟩,⟨(R u1 Z808 1),(R u1 Z1647 1),Z2626,Z3577⟩,⟨(R u87 Z1043 87),(R u70 Z1946 70),Z2811,Z3816⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4068,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1383,(R u36 Z2241 36),(R Z3183 u58 58)⟩,⟨⟨(R u6 Z638 6),Z4145,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1508,Z2392,Z3380⟩,⟨(R (R Z897 u66 66) u114 114),(R (R Z1744 u66 66) u114 114),(R u36 Z2666 36),Z3635⟩,⟨(R u70 Z1100 70),Z2019,Z2860,Z3866⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4085,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1404,Z2283,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4161,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1537,Z2437,Z3437⟩,⟨(R u87 Z942 87),(R u36 Z1804 36),Z2716,Z3710⟩,⟨Z1176,(R u57 Z2080 57),Z2908,Z4015⟩⟩,⟨⟨⟨Z510,Z4113,Z510,Z510⟩,Z1420,Z2332,Z3303⟩,⟨Z758,Z1573,Z2486,Z3512⟩,⟨Z990,(R (R Z1900 u69 69) u103 103),(R Z2776 u50 50),Z3757⟩,⟨(R u57 Z1226 57),(R Z2165 u105 105),(R u122 (R u121 Z2982 121) 122),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4055,(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R Z1371 u89 89) u123 123),Z2227,(R u57 Z3111 57)⟩,⟨⟨Z596,(R (R Z4133 u50 50) u114 114),Z596,Z596⟩,Z1485,Z2369,Z3328⟩,⟨(R u65 Z824 65),(R u65 Z1673 65),(R (R Z2644 u113 113) u123 123),Z3589⟩,⟨Z1057,(R u70 Z1951 70),(R Z2829 u23 23),Z3826⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4072,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1387,Z2253,Z3198⟩,⟨⟨(R u6 Z647 6),(R (R Z4149 u50 50) u114 114),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1512,Z2398,Z3386⟩,⟨Z913,(R u36 Z1751 36),Z2682,Z3654⟩,⟨(R u87 (R u71 Z1139 71) 87),(R u36 Z2028 36),(R Z2881 u64 64),Z3875⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4089,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1408,Z2302,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4165,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1544,(R Z2459 u64 64),Z3445⟩,⟨Z962,(R u36 Z1823 36),Z2736,Z3718⟩,⟨(R (R Z1187 u8 8) u23 23),Z2121,(R u57 Z2923 57),Z4019⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u79 79),Z4117,(R (R Z526 u67 67) u79 79),(R (R Z526 u67 67) u79 79)⟩,Z1428,Z2339,Z3307⟩,⟨Z778,Z1587,(R u57 Z2503 57),Z3522⟩,⟨Z1000,(R u6 Z1915 6),Z2787,Z3762⟩,⟨(R u57 Z1234 57),(R Z2191 u59 59),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4059,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1375,(R u36 Z2232 36),(R u57 Z3118 57)⟩,⟨⟨(R Z604 u5 5),Z4137,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1490,Z2382,Z3337⟩,⟨Z856,(R u36 Z1694 36),Z2652,Z3610⟩,⟨(R u6 Z1073 6),(R u7 Z1968 7),Z2837,Z3833⟩⟩,⟨⟨⟨Z421,Z4076,Z421,Z421⟩,Z1391,Z2261,Z3231⟩,⟨⟨Z656,Z4153,Z656,Z656⟩,Z1522,Z2409,Z3412⟩,⟨Z926,Z1786,(R (R Z2697 u100 100) u114 114),Z3663⟩,⟨(R u87 (R u71 Z1148 71) 87),(R (R (R Z2060 u72 72) u100 100) u103 103),Z2890,Z3879⟩⟩,⟨⟨⟨Z481,Z4094,Z481,Z481⟩,Z1412,Z2317,Z3294⟩,⟨(R u7 Z700 7),(R Z1555 u23 23),Z2470,Z3472⟩,⟨Z969,Z1857,(R (R Z2751 u113 113) u125 125),Z3724⟩,⟨(R u87 Z1196 87),(R Z2140 u58 58),(R u57 Z2927 57),Z4024⟩⟩,⟨⟨⟨Z553,Z4121,Z553,Z553⟩,Z1452,Z2343,Z3311⟩,⟨(R (R Z787 u72 72) u79 79),Z1629,Z2594,Z3564⟩,⟨Z1004,(R u6 Z1924 6),(R Z2800 u114 114),Z3786⟩,⟨(R Z1292 u58 58),(R Z2196 u59 59),(R u122 Z3089 122),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4047,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1327,(R (R Z2219 u105 105) u123 123),(R u122 Z3094 122)⟩,⟨⟨Z575,Z4126,Z575,Z575⟩,(R (R Z1476 u89 89) u125 125),Z2353,Z3317⟩,⟨(R u1 Z802 1),Z1638,(R Z2618 u59 59),Z3572⟩,⟨(R u87 Z1034 87),(R u70 Z1940 70),Z2807,Z3803⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4064,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1380,(R u36 Z2238 36),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z628 u69 69) u79 79),Z4142,(R (R Z628 u69 69) u79 79),(R (R Z628 u69 69) u79 79)⟩,Z1496,Z2388,Z3375⟩,⟨(R (R Z894 u66 66) u114 114),Z1724,(R u36 Z2657 36),Z3617⟩,⟨(R u70 Z1091 70),Z2011,(R u87 Z2847 87),Z3841⟩⟩,⟨⟨⟨Z434,Z4082,Z434,Z434⟩,Z1400,(R Z2274 u100 100),Z3246⟩,⟨⟨(R u70 Z670 70),Z4158,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1533,(R (R Z2433 u79 79) u103 103),Z3427⟩,⟨(R u87 Z935 87),(R u36 Z1801 36),Z2707,Z3696⟩,⟨(R u87 (R u71 Z1156 71) 87),(R u57 Z2074 57),Z2903,Z3884⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4099,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1417,(R (R Z2328 u105 105) u125 125),Z3299⟩,⟨Z749,Z1567,Z2483,Z3505⟩,⟨Z980,Z1883,Z2762,Z3746⟩,⟨(R u57 Z1220 57),(R u122 Z2157 122),(R u122 (R u121 Z2976 121) 122),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4052,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R Z1346 u59 59),Z2224,(R Z3103 u123 123)⟩,⟨⟨Z579,Z4130,Z579,Z579⟩,(R (R Z1480 u89 89) u125 125),Z2360,Z3321⟩,⟨(R u1 Z809 1),(R u1 Z1650 1),Z2630,Z3578⟩,⟨(R u87 Z1045 87),(R u70 Z1947 70),Z2814,Z3817⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4069,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1384,Z2242,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z641 6),Z4146,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1509,Z2393,Z3382⟩,⟨Z898,(R (R (R Z1745 u66 66) u100 100) u114 114),(R u36 Z2667 36),Z3645⟩,⟨(R u70 Z1102 70),(R u36 Z2022 36),Z2863,Z3868⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4086,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1405,Z2297,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4162,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1538,Z2440,Z3439⟩,⟨(R Z948 u67 67),(R u36 Z1805 36),Z2721,Z3713⟩,⟨Z1178,(R u57 Z2081 57),Z2909,Z4016⟩⟩,⟨⟨⟨Z516,Z4114,Z516,Z516⟩,Z1421,Z2333,Z3304⟩,⟨(R Z760 u8 8),(R u87 Z1575 87),Z2487,Z3517⟩,⟨Z996,(R (R Z1901 u69 69) u103 103),Z2781,Z3758⟩,⟨(R u57 Z1229 57),Z2170,(R u122 (R Z2998 u114 114) 122),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R (R Z4056 u50 50) u114 114),(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1372 u89 89) u123 123),(R u36 Z2228 36),(R u57 Z3112 57)⟩,⟨⟨Z599,Z4134,Z599,Z599⟩,Z1486,Z2371,Z3331⟩,⟨(R (R Z840 u89 89) u113 113),(R u65 Z1679 65),(R Z2645 u123 123),Z3591⟩,⟨(R u6 Z1063 6),Z1952,Z2833,Z3827⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4073,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1388,Z2255,(R u122 Z3201 122)⟩,⟨⟨(R u6 Z648 6),(R (R Z4150 u50 50) u114 114),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1513,Z2399,Z3388⟩,⟨(R (R Z919 u3 3) u23 23),(R u36 Z1754 36),Z2691,Z3656⟩,⟨(R u87 (R u71 Z1142 71) 87),(R Z2035 u8 8),(R Z2883 u64 64),Z3876⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4091,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1409,Z2304,Z3291⟩,⟨⟨(R u7 Z694 7),Z4166,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1547,(R Z2460 u64 64),Z3446⟩,⟨Z964,(R u36 Z1824 36),(R (R Z2747 u113 113) u125 125),Z3719⟩,⟨(R u87 Z1191 87),Z2124,(R u57 Z2924 57),Z4021⟩⟩,⟨⟨⟨Z527,Z4118,Z527,Z527⟩,Z1430,Z2340,Z3308⟩,⟨Z781,(R Z1609 u64 64),(R u57 Z2505 57),Z3524⟩,⟨Z1001,(R u6 Z1918 6),Z2788,Z3763⟩,⟨(R u57 Z1235 57),(R Z2193 u59 59),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4060,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1376,(R u36 Z2234 36),(R u57 Z3122 57)⟩,⟨⟨Z613,Z4138,Z613,Z613⟩,Z1491,Z2383,Z3339⟩,⟨(R (R Z868 u2 2) u50 50),(R u36 Z1695 36),(R u36 Z2653 36),Z3613⟩,⟨(R u6 Z1074 6),(R u7 Z1974 7),(R u87 Z2839 87),Z3835⟩⟩,⟨⟨⟨Z424,Z4077,Z424,Z424⟩,Z1392,Z2262,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4154,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1523,Z2411,Z3413⟩,⟨Z928,(R (R (R Z1794 u67 67) u100 100) u103 103),(R (R Z2699 u100 100) u114 114),Z3666⟩,⟨(R u87 (R u71 Z1150 71) 87),(R (R (R Z2062 u72 72) u100 100) u103 103),Z2891,Z3880⟩⟩,⟨⟨⟨Z484,(R (R Z4095 u50 50) u114 114),Z484,Z484⟩,Z1413,(R (R Z2323 u105 105) u125 125),Z3295⟩,⟨(R u7 Z701 7),Z1561,Z2473,Z3488⟩,⟨Z973,Z1858,(R (R Z2752 u113 113) u125 125),Z3733⟩,⟨(R u87 Z1198 87),(R Z2141 u58 58),(R u57 Z2928 57),(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨⟨Z556,Z4122,Z556,Z556⟩,Z1453,Z2345,Z3312⟩,⟨(R (R Z789 u72 72) u79 79),Z1634,Z2606,Z3566⟩,⟨Z1009,(R u6 Z1925 6),(R Z2801 u114 114),Z3787⟩,⟨(R Z1293 u58 58),Z2201,(R u122 Z3090 122),Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
