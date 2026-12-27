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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195211) (lf 286739) (lf 286739)) (lf 1369155862660481064) (lf 5436448837) (lf 130857723322538)) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (lf 66524279021593) (lf 1761367) (lf 1007715)) (node (node (lf 53328528793625) (lf 128655075131446) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472877) (lf 68725718605909) (lf 1153061708313116862)) (node (node (lf 89464347826477860678582308) (lf 2031736) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13624729795) (lf 123710025113761) (lf 3424537))) (node (node (node (lf 1679517) (lf 3408215) (lf 1679517) (lf 1679517)) (lf 3959873587) (lf 15906611405) (lf 139104396091597)) (node (node (lf 7969822186296669536392) (lf 105563317338136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280873) (lf 53332287348821) (lf 8121024568)) (node (node (lf 2617548835) (lf 139650460008506) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 139103053766869) (lf 141304224555201)) (node (node (lf 1400875) (lf 139654620758136) (lf 1400875) (lf 1400875)) (lf 1468229559387742274) (lf 13060772241828601151522) (lf 3309863))) (node (node (node (lf 1220629) (lf 3195235) (lf 1220629) (lf 1220629)) (lf 34638307680279) (lf 1513262256791076940) (lf 132507192090855)) (node (node (lf 2214830107) (lf 116559507521576) (lf 2214830107) (lf 2214830107)) (lf 105016045559963) (lf 136904298930391) (lf 8523833451)) (node (node (lf 1315075283132653602) (lf 126458065109076) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 35738356228129) (lf 53332690001999) (lf 3260675)) (node (lf 3020251173) (lf 14027366537) (lf 127558852591782) (lf 3522869))) (node (node (node (lf 954862087519248530) (lf 3285391) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279136309) (lf 102157552558725185994768402) (lf 13577312605488510992432)) (node (node (lf 14832378013) (lf 123157382692916) (lf 14832378013) (lf 14832378013)) (lf 35738221977645) (lf 52232909905995) (lf 16980484317)) (node (node (lf 100616656707747) (lf 1785946) (lf 100616656707747) (lf 100616656707747)) (lf 141300197728417) (lf 139653010940118) (lf 3293453)) (node (lf 1450155) (lf 58829174300739) (lf 136905372803241) (lf 3375425)))) (node (node (node (node (lf 1335443) (lf 3490127) (lf 1335443) (lf 1335443)) (lf 12953460905) (lf 7315497029) (lf 1941613)) (node (node (lf 88520954929301) (lf 3539325) (lf 88520954929301) (lf 88520954929301)) (lf 101717107974297) (lf 103366625961301253300994070) (lf 679987)) (node (node (lf 53330676293657) (lf 139650191573046) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808194401697948) (lf 68725987057749) (lf 141304359002337)) (node (node (lf 128104447402121) (lf 131956831289446) (lf 128104447402121) (lf 128104447402121)) (lf 178125984538690) (lf 141302345375905) (lf 3244315))) (node (node (node (lf 18120032286) (lf 3277145) (lf 18120032286) (lf 18120032286)) (lf 33538661834773) (lf 6376005711) (lf 1080994218401956012)) (node (node (lf 50031738724379) (lf 123155503644696) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184537) (lf 53332287348761) (lf 17249018089)) (node (node (lf 3422871587) (lf 123158187999296) (lf 3422871587) (lf 3422871587)) (lf 12953575611) (lf 123709890928845) (lf 141303419248833)) (node (lf 1342130966025822242) (lf 127008023044291) (lf 61029942616103) (lf 3162411))) (node (node (node (lf 46732801155093) (lf 3408231) (lf 46732801155093) (lf 46732801155093)) (lf 11437233557518980268054) (lf 132506252353741) (lf 16175194343)) (node (node (lf 4093911069) (lf 1376296) (lf 4093911069) (lf 4093911069)) (lf 104466222637210) (lf 136903762043033) (lf 8255266875)) (node (node (lf 810742502202319010) (lf 138552693194836) (lf 810742502202319010) (lf 810742502202319010)) (lf 11806208975238511067168) (lf 69825498701855) (lf 3416479)) (node (lf 7315267629) (lf 14564335753) (lf 66528037642343) (lf 3473719))) (node (node (node (lf 47832446984211) (lf 3457393) (lf 47832446984211) (lf 47832446984211)) (lf 31339772715033) (lf 51133264076821) (lf 141303419363561)) (node (node (lf 8117414157133615939732) (lf 131953475846196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810925) (lf 122610379350219) (lf 1720444884832075870)) (node (node (lf 127005875314855) (lf 138553095848026) (lf 127005875314855) (lf 127005875314855)) (lf 9445602264933595545760) (lf 53332690051153) (lf 3244303)) (node (lf 1400999) (lf 120410282221763) (lf 1925227) (lf 3547567)))) (node (node (node (node (lf 17716936713) (lf 3227987) (lf 17716936713) (lf 17716936713)) (lf 132503030833321) (lf 13758980293) (lf 68727060930637)) (node (node (lf 119307817394327) (lf 3441023) (lf 119307817394327) (lf 119307817394327)) (lf 136902151184567) (lf 122609976533143) (lf 2039989)) (node (node (lf 123705863938201) (lf 119859250413626) (lf 123705863938201) (lf 123705863938201)) (lf 1564735) (lf 68725718556749) (lf 141304358969537)) (node (node (lf 101716705222793) (lf 131957099724906) (lf 101716705222793) (lf 101716705222793)) (lf 14295802051) (lf 9445746397716005126304) (lf 3211553))) (node (node (node (lf 5570207763) (lf 3277149) (lf 5570207763) (lf 5570207763)) (lf 11363464594523139899412) (lf 7449731147) (lf 62129856929895)) (node (node (lf 10404368998033204142098) (lf 131951596797976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9150449853405433594008) (lf 66526426865689) (lf 16712016057)) (node (node (lf 11208532131) (lf 131954281152576) (lf 11208532131) (lf 11208532131)) (lf 17114341567) (lf 9298167940976811278492) (lf 9482770506746634698944)) (node (lf 102815948431523) (lf 13356277897) (lf 13208364209916567371846) (lf 3309867))) (node (node (node (lf 99516071190675) (lf 3359083) (lf 99516071190675) (lf 99516071190675)) (lf 104465954168982) (lf 6107603027) (lf 17114718443)) (node (node (lf 6241624093) (lf 138549740404776) (lf 6241624093) (lf 6241624093)) (lf 1548349) (lf 16711950553) (lf 1711436586065690716)) (node (node (lf 98967590600869) (lf 1753174) (lf 98967590600869) (lf 98967590600869)) (lf 141300197744829) (lf 69825364418639) (lf 3547567)) (node (lf 12684992683) (lf 1044949476048404616) (lf 1621357445551800360) (lf 3359035))) (node (node (node (lf 100615582834835) (lf 3424627) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542169) (lf 14832836821) (lf 132507057660081)) (node (node (lf 6375612447) (lf 102266795671606) (lf 6375612447) (lf 6375612447)) (lf 106115557187757) (lf 122060556427466) (lf 14093884496544365527102)) (node (node (lf 15503646887) (lf 128657893703776) (lf 15503646887) (lf 15503646887)) (lf 4765294659) (lf 53332555800609) (lf 3178773)) (node (lf 1958055) (lf 119860459299010) (lf 61030076801067) (lf 3195205)))) (node (node (node (node (lf 630813) (lf 3424597) (lf 630813) (lf 630813)) (lf 3691421747) (lf 14832771277) (lf 132507057873101)) (node (node (lf 101715631349897) (lf 92369177608216) (lf 101715631349897) (lf 101715631349897)) (lf 106115288703145) (lf 118761685827734) (lf 138555109834932)) (node (node (lf 123156108116120) (lf 128655343566906) (lf 123156108116120) (lf 123156108116120)) (lf 35738356211743) (lf 123709890977997) (lf 141304224751857)) (node (node (lf 8560081976655523119240) (lf 136355548954736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630151012419) (lf 6913024067) (lf 3227941))) (node (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (lf 12685058213) (lf 1712209) (lf 69826438324327)) (node (node (lf 102265051635858) (lf 98967321215016) (lf 102265051635858) (lf 102265051635858)) (lf 94905178124558541550665770) (lf 12691900407449987498008) (lf 8523849851)) (node (node (lf 1351717) (lf 117661971955796) (lf 1351717) (lf 1351717)) (lf 17114325175) (lf 53332690034775) (lf 3187075)) (node (lf 15771984035) (lf 15638143175) (lf 13208364209366475784230) (lf 3391797))) (node (node (node (lf 117108525703317) (lf 3178861) (lf 117108525703317) (lf 117108525703317)) (lf 1515577) (lf 5839151171) (lf 62129856946281)) (node (node (lf 12684861595) (lf 105565196386356) (lf 12684861595) (lf 12684861595)) (lf 33539064504349) (lf 1794139) (lf 1711436585126035516)) (node (node (lf 1324087979945549858) (lf 136353804124246) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 141300197744801) (lf 140202833862875) (lf 3178765)) (node (lf 12684992677) (lf 1663051) (lf 16712016103) (lf 3277117))) (node (node (node (lf 100065759912082) (lf 3187075) (lf 100065759912082) (lf 100065759912082)) (lf 66524279119897) (lf 121510330671253) (lf 8892402629997261095088)) (node (node (lf 4228112407) (lf 119858981978166) (lf 4228112407) (lf 4228112407)) (lf 103916399665309) (lf 1810525) (lf 140203773386943)) (node (node (lf 57727649128485) (lf 139653010145376) (lf 57727649128485) (lf 57727649128485)) (lf 6644392003) (lf 12986944728738332016672) (lf 3211543)) (node (lf 35737416605737) (lf 1679437) (lf 109412288176132714901618730) (lf 3211591))))) (node (node (node (node (node (lf 548883) (lf 3260747) (lf 548883) (lf 548883)) (lf 11879686313) (lf 6241787981) (lf 1071986469458493610)) (node (node (lf 18143619768341) (lf 3441021) (lf 18143619768341) (lf 18143619768341)) (lf 94300641436780481776779288) (lf 52232775721031) (lf 1007699)) (node (node (lf 53330676293663) (lf 131953610063926) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472861) (lf 68725718605901) (lf 140203706269886)) (node (node (lf 89464347790445215167578120) (lf 2064508) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 111063963566275) (lf 141302345490593) (lf 3490073))) (node (node (node (lf 1679533) (lf 3424599) (lf 1679533) (lf 1679533)) (lf 3959840803) (lf 8707854109071898132676) (lf 139104396091565)) (node (node (lf 7969822190145161576584) (lf 116558433779736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280857) (lf 66526426882133) (lf 8120893496)) (node (node (lf 2885984291) (lf 116561118134336) (lf 2885984291) (lf 2885984291)) (lf 69823216672799) (lf 121510733455517) (lf 141303956250849)) (node (node (lf 32438613270563) (lf 139654889193596) (lf 32438613270563) (lf 32438613270563)) (lf 14430036163) (lf 1892455) (lf 3326247))) (node (node (node (lf 29138736029715) (lf 3309923) (lf 29138736029715) (lf 29138736029715)) (lf 30239992635415) (lf 1513271052884099148) (lf 140203907735787)) (node (node (lf 1946378261) (lf 117659019165736) (lf 1946378261) (lf 1946378261)) (lf 103916399583387) (lf 123709622509721) (lf 8523833435)) (node (node (lf 95119098552483) (lf 128657088397396) (lf 95119098552483) (lf 95119098552483)) (lf 35738222010401) (lf 69825498701911) (lf 3293443)) (node (lf 7315234859) (lf 15638143173) (lf 1071984270166769830) (lf 3359031))) (node (node (node (lf 954862087519273109) (lf 3309935) (lf 954862087519273109) (lf 954862087519273109)) (lf 35737953558569) (lf 1744981) (lf 13577312605488510795824)) (node (node (lf 12684861589) (lf 1474612) (lf 12684861589) (lf 12684861589)) (lf 68723839311925) (lf 104576584825608357357961290) (lf 1153060608667254972)) (node (node (lf 127004935774371) (lf 128657491050586) (lf 127004935774371) (lf 127004935774371)) (lf 141300197695649) (lf 139652943790294) (lf 3326221)) (node (lf 1450151) (lf 58829979607107) (lf 16175145129) (lf 3408193)))) (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (lf 16174686377) (lf 7315628109) (lf 68727060930667)) (node (node (lf 101715094462613) (lf 3359103) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297269) (lf 12617996333166656897046) (lf 1666398938913718322)) (node (node (lf 10625612834976808796184) (lf 105565599039546) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9298023808194401632412) (lf 53332555767837) (lf 141304359002305)) (node (node (lf 101716168319113) (lf 136354877866086) (lf 101716168319113) (lf 101716168319113)) (lf 178126521409602) (lf 9445746397716005191888) (lf 3277083))) (node (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (lf 11363464596172608782372) (lf 7449747535) (lf 1135037413930401964)) (node (node (lf 50031738740763) (lf 1245208) (lf 50031738740763) (lf 50031738740763)) (lf 136901614182553) (lf 66526426882073) (lf 17249018073)) (node (node (lf 6644097059) (lf 1572928) (lf 6644097059) (lf 6644097059)) (lf 140200686117051) (lf 123709890928797) (lf 9482770506747171700960)) (node (lf 11611234467) (lf 126458200121538) (lf 61029808365639) (lf 3195179))) (node (node (node (lf 46732801187861) (lf 3424615) (lf 46732801187861) (lf 46732801187861)) (lf 11437260579116744491030) (lf 16175079633) (lf 17114734831)) (node (node (lf 6241394717) (lf 126455112319016) (lf 6241394717) (lf 6241394717)) (lf 855787295844155546) (lf 15101272277) (lf 8255135803)) (node (node (lf 94569275629730) (lf 139652204838996) (lf 94569275629730) (lf 94569275629730)) (lf 11806208974138999439392) (lf 69825364451415) (lf 3449251)) (node (lf 7315234853) (lf 15638077577) (lf 62129454243881) (lf 3506487))) (node (node (node (lf 47832447049751) (lf 3482023) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136297) (lf 12544200349672429731908) (lf 141303419347177)) (node (node (lf 2214846491) (lf 136351522422836) (lf 2214846491) (lf 2214846491)) (lf 68723570810909) (lf 122610379350171) (lf 1720444884832075838)) (node (node (lf 12282290339) (lf 139652607492186) (lf 12282290339) (lf 12282290339)) (lf 9445602264933595480224) (lf 53332690018385) (lf 3260687)) (node (lf 1564843) (lf 129206375243971) (lf 59930565173323) (lf 3490115)))) (node (node (node (node (lf 11342651529) (lf 3277139) (lf 11342651529) (lf 11342651529)) (lf 132504104607917) (lf 14832738507) (lf 68727060930605)) (node (node (lf 101715094462601) (lf 3473791) (lf 101715094462601) (lf 101715094462601)) (lf 101717107875993) (lf 122060287959238) (lf 2072789)) (node (node (lf 123708011454621) (lf 123157785346106) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244535) (lf 68725718556701) (lf 141304358904033)) (node (node (lf 128105521225897) (lf 136355146301546) (lf 128105521225897) (lf 128105521225897)) (lf 14295867589) (lf 9445746397715736690848) (lf 3277089))) (node (node (node (lf 1812127763) (lf 3318163) (lf 1812127763) (lf 1812127763)) (lf 11363464596172608667668) (lf 7449731143) (lf 69826572574827)) (node (node (lf 120407060603027) (lf 136349643374616) (lf 120407060603027) (lf 120407060603027)) (lf 9150418326558640242840) (lf 66526963769369) (lf 16711884985)) (node (node (lf 11476967587) (lf 136352327729216) (lf 11476967587) (lf 11476967587)) (lf 12819325111) (lf 9298154428528259072156) (lf 9482770504547611443392)) (node (lf 129204227498147) (lf 14564335815) (lf 13208364209916567371814) (lf 3211569))) (node (node (node (lf 117108257235091) (lf 3391851) (lf 117108257235091) (lf 117108257235091)) (lf 101167352037526) (lf 5704933443) (lf 17114718439)) (node (node (lf 85837127663781805736280084) (lf 139649252048936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026805) (lf 15101272217) (lf 1711436586065690684)) (node (node (lf 1368103) (lf 126458199326806) (lf 1368103) (lf 1368103)) (lf 106115691389089) (lf 69825364418591) (lf 3383707)) (node (lf 15906218155) (lf 1044953874094915720) (lf 136905372803303) (lf 3391803))) (node (node (node (lf 118207768879251) (lf 3539315) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023605) (lf 14564368581) (lf 141303419314353)) (node (node (lf 2080595991) (lf 105565330604086) (lf 2080595991) (lf 2080595991)) (lf 106115557187741) (lf 122060556427418) (lf 141304358887647)) (node (node (lf 1384489) (lf 131956428636256) (lf 1384489) (lf 1384489)) (lf 5033730115) (lf 12986944728738600517712) (lf 3195157)) (node (lf 1958079) (lf 128656552321218) (lf 58830516477995) (lf 3293509)))) (node (node (node (node (lf 630829) (lf 3490133) (lf 630829) (lf 630829)) (lf 3959857203) (lf 15906513101) (lf 132507057873069)) (node (node (lf 6789122479188201341064) (lf 98966247473176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703129) (lf 999917878962077846) (lf 2039929)) (node (node (lf 123158188531868) (lf 131953878499386) (lf 123158188531868) (lf 123158188531868)) (lf 69823350956087) (lf 139103322218715) (lf 141304224751809)) (node (node (lf 8560118005452542083208) (lf 138554572243056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687883331) (lf 6913024035) (lf 3309861))) (node (node (node (lf 10403094675) (lf 3440993) (lf 10403094675) (lf 10403094675)) (lf 12148056213) (lf 53331750412365) (lf 69826438324303)) (node (node (lf 119857237680274) (lf 100066832859176) (lf 119857237680274) (lf 119857237680274)) (lf 94905178124558541550665754) (lf 14564384981) (lf 8389615723)) (node (node (lf 29139809902627) (lf 119860995244116) (lf 29139809902627) (lf 29139809902627)) (lf 1144019871287689398) (lf 53332690034767) (lf 3195139)) (node (lf 15772115115) (lf 14564253833) (lf 128108608413863) (lf 3424565))) (node (node (node (lf 117110136316053) (lf 3309933) (lf 117110136316053) (lf 117110136316053)) (lf 35737953558581) (lf 5839151123) (lf 62129856946225)) (node (node (lf 14832345243) (lf 116560312827956) (lf 14832345243) (lf 14832345243)) (lf 68723570860085) (lf 52233044189211) (lf 17249050861)) (node (node (lf 1324114368224616482) (lf 138552827412566) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 106115557171361) (lf 140202833862871) (lf 3195149)) (node (lf 15906218149) (lf 50032947060803) (lf 136904835915945) (lf 3162431))) (node (node (node (lf 117657945956498) (lf 3219847) (lf 117657945956498) (lf 117657945956498)) (lf 35737953443865) (lf 14832803989) (lf 9445818464107209818288)) (node (node (lf 6375596055) (lf 123157516910646) (lf 6375596055) (lf 6375596055)) (lf 139100906021037) (lf 53332555817045) (lf 140754603065566)) (node (node (lf 57728185999397) (lf 1884262) (lf 57728185999397) (lf 57728185999397)) (lf 97322144410151951708749891) (lf 12986944727638820388896) (lf 3227927)) (node (lf 62125695672361) (lf 5436448843) (lf 131407546245323) (lf 3227975))))) (node (node (node (node (node (lf 548899) (lf 3342667) (lf 548899) (lf 548899)) (lf 12953460909) (lf 7315529805) (lf 129758144315562)) (node (node (lf 48930482233365) (lf 3473789) (lf 48930482233365) (lf 48930482233365)) (lf 106115288719541) (lf 52232775720983) (lf 811091)) (node (node (lf 35736342732825) (lf 136351656640566) (lf 35736342732825) (lf 35736342732825)) (lf 7084401006900703232156) (lf 68725718605853) (lf 141304359002361)) (node (node (lf 97318121824421) (lf 2080894) (lf 97318121824421) (lf 97318121824421)) (lf 1613893) (lf 123709890896033) (lf 3162395))) (node (node (node (lf 13691617436) (lf 3490135) (lf 13691617436) (lf 13691617436)) (lf 3959840787) (lf 5436465227) (lf 1135039063399416012)) (node (node (lf 7969822190145161560200) (lf 117657945423896) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288604825) (lf 48934106603545) (lf 66527433523256)) (node (node (lf 6644080675) (lf 117660629778496) (lf 6644080675) (lf 6644080675)) (lf 11732417495893935570974) (lf 139103053766861) (lf 141303956250817)) (node (lf 58827831861283) (lf 15503777987) (lf 57731273482311) (lf 3424553))) (node (node (node (lf 46732801122323) (lf 3342691) (lf 46732801122323) (lf 46732801122323)) (lf 11437260579666835947558) (lf 15101206733) (lf 16175194347)) (node (node (lf 6241361947) (lf 119858042454056) (lf 6241361947) (lf 6241361947)) (lf 105015911211163) (lf 16711885015) (lf 8523833403)) (node (node (lf 99517145063587) (lf 131955623329876) (lf 99517145063587) (lf 99517145063587)) (lf 11806208975238779568176) (lf 53332690001951) (lf 3326211)) (node (lf 3288703013) (lf 15637979273) (lf 130857387475110) (lf 3408183))) (node (node (node (lf 1237015) (lf 3375473) (lf 1237015) (lf 1237015)) (lf 35737953558553) (lf 48933972369429) (lf 13577312605488242360368)) (node (node (lf 14832345237) (lf 126455917625396) (lf 14832345237) (lf 14832345237)) (lf 68723839311917) (lf 104576584825608357357961242) (lf 2089087)) (node (node (lf 12282306727) (lf 131956025983066) (lf 12282306727) (lf 12282306727)) (lf 7121298999747529801888) (lf 1843297) (lf 3162383)) (node (lf 1564849) (lf 12175256455500821782594) (lf 16712016041) (lf 3440961)))) (node (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (lf 16174817457) (lf 100344827939109294114947140) (lf 68726792478797)) (node (node (lf 88520954929289) (lf 3383707) (lf 88520954929289) (lf 88520954929289)) (lf 106115288719529) (lf 12617996333166656798742) (lf 2072825)) (node (node (lf 10625756950164884652056) (lf 116560715481146) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 9298010295745849426076) (lf 68725987057741) (lf 141304358969585)) (node (node (lf 128105521160357) (lf 138553901154406) (lf 128105521160357) (lf 128105521160357)) (lf 178126521466949) (lf 8302034753247350751392) (lf 3490077))) (node (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (lf 11363464596172608782356) (lf 5302214727) (lf 1135039063399170220)) (node (node (lf 50031738707987) (lf 126454038577176) (lf 50031738707987) (lf 50031738707987)) (lf 7084382990303170461848) (lf 66526963769429) (lf 17249018041)) (node (node (lf 3422904355) (lf 126456722931776) (lf 3422904355) (lf 3422904355)) (lf 12953575607) (lf 139103322218701) (lf 9482770506747171700928)) (node (lf 12550774955) (lf 14027382981) (lf 61029808365607) (lf 3244331))) (node (node (node (lf 10182836931263069331474) (lf 3457383) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 105015777091735) (lf 131956429430988) (lf 140203773485287)) (node (node (lf 4093878293) (lf 131952670539816) (lf 4093878293) (lf 4093878293)) (lf 103366643761306) (lf 123709622493337) (lf 2072701)) (node (node (lf 98967322140834) (lf 119861129461846) (lf 98967322140834) (lf 98967322140834)) (lf 106115691421881) (lf 69825364451407) (lf 3482023)) (node (lf 7315365933) (lf 1044953874766020804) (lf 66527500754985) (lf 3522871))) (node (node (node (lf 10256632915856673923090) (lf 3359091) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 66524279136281) (lf 12544200349672429731860) (lf 141303419347153)) (node (node (lf 2214846487) (lf 138550545711156) (lf 2214846487) (lf 2214846487)) (lf 95507501207548606221221916) (lf 121510733373595) (lf 1720444884831944766)) (node (node (lf 15503515811) (lf 1835104) (lf 15503515811) (lf 15503515811)) (lf 9445602264933327044768) (lf 53332690018337) (lf 3293455)) (node (lf 1958059) (lf 129207314784459) (lf 59930565173291) (lf 3539267)))) (node (node (node (node (lf 11275534473) (lf 3375445) (lf 11275534473) (lf 11275534473)) (lf 132504104607913) (lf 15906480331) (lf 13429734148749316948012)) (node (node (lf 119307817394325) (lf 3506559) (lf 119307817394325) (lf 119307817394325)) (lf 136901614297257) (lf 999917878962077846) (lf 2072757)) (node (node (lf 123708011454617) (lf 1523770) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244511) (lf 105180088500219139439820828) (lf 141304358904001)) (node (node (lf 6789194545579406164104) (lf 138554169589866) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 116561924366530) (lf 9445746396616225063072) (lf 3178789))) (node (node (node (lf 5570224147) (lf 3342687) (lf 5570224147) (lf 5570224147)) (lf 12685090997) (lf 7449862223) (lf 69826572574823)) (node (node (lf 120409073885339) (lf 138548666662936) (lf 120409073885339) (lf 120409073885339)) (lf 9150449853405299277976) (lf 12691792317210438565912) (lf 141303956185273)) (node (node (lf 11476983971) (lf 138551351017536) (lf 11476983971) (lf 11476983971)) (lf 140200551866551) (lf 9298167940976408625308) (lf 9482761497348356702400)) (node (lf 129205167038635) (lf 15638077639) (lf 13208337187768711561254) (lf 3244337))) (node (node (node (lf 117108525670547) (lf 3457387) (lf 117108525670547) (lf 117108525670547)) (lf 855785096552431766) (lf 5704933395) (lf 1144046262788374758)) (node (node (lf 10805813403) (lf 100067638165556) (lf 10805813403) (lf 10805813403)) (lf 68723839311931) (lf 136904298930329) (lf 1711436586065559612)) (node (node (lf 56628540153895) (lf 128657222615126) (lf 56628540153895) (lf 56628540153895)) (lf 141300197744825) (lf 105784551419033653416149022) (lf 3227913)) (node (lf 12685025453) (lf 1044953874766020744) (lf 16175145191) (lf 3440955))) (node (node (node (lf 118209782161559) (lf 3252619) (lf 118209782161559) (lf 118209782161559)) (lf 31339638497305) (lf 14564368533) (lf 9445818464107210014928)) (node (node (lf 4228112411) (lf 116560447045686) (lf 4228112411) (lf 4228112411)) (lf 139101174472891) (lf 120960977551514) (lf 141304358887615)) (node (node (lf 26940786663461) (lf 136354475212896) (lf 26940786663461) (lf 26940786663461)) (lf 6644342851) (lf 12986944728738600517664) (lf 3227925)) (node (lf 1071961176731369638) (lf 128657491853515) (lf 109412288176133265261609034) (lf 3342661)))) (node (node (node (node (lf 147339658756124) (lf 3539285) (lf 147339658756124) (lf 147339658756124)) (lf 3557187619) (lf 14832738501) (lf 139104127639757)) (node (node (lf 7969714099905612644488) (lf 100065759117336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184565) (lf 122060220711062) (lf 66527500640313)) (node (node (lf 123158188531864) (lf 136351925076026) (lf 123158188531864) (lf 123158188531864)) (lf 69823350956063) (lf 123709890977949) (lf 141304224686305)) (node (node (lf 8560118009301034123400) (lf 139654083887216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687948871) (lf 7181459523) (lf 3162407))) (node (node (node (lf 10403111059) (lf 3490145) (lf 10403111059) (lf 10403111059)) (lf 846777897163456660) (lf 62128917192783) (lf 69826438291535)) (node (node (lf 119859250954395) (lf 102265856147496) (lf 119859250954395) (lf 119859250954395)) (lf 94905178124558541550600218) (lf 119311441764505) (lf 8389615707)) (node (node (lf 29140078338083) (lf 123159530176596) (lf 29140078338083) (lf 29140078338083)) (lf 1581121) (lf 69825498701915) (lf 3219847)) (node (lf 129205167022243) (lf 15637995657) (lf 130857454854342) (lf 3473717))) (node (node (node (lf 810733705035423890) (lf 3342701) (lf 810733705035423890) (lf 810733705035423890)) (lf 31339772813353) (lf 6107586627) (lf 62129856913489)) (node (node (lf 10805813397) (lf 117659824472116) (lf 10805813397) (lf 10805813397)) (lf 68723570860077) (lf 51133398278219) (lf 17249050845)) (node (node (lf 1324114369164140578) (lf 139652339056726) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 141300197728441) (lf 140202699612375) (lf 3244301)) (node (lf 15906349229) (lf 58829040083011) (lf 15638257833) (lf 3277119))) (node (node (node (lf 117659959230615) (lf 3375485) (lf 117659959230615) (lf 117659959230615)) (lf 66524816023593) (lf 14295802005) (lf 9445818464106941382832)) (node (node (lf 6375858207) (lf 1490998) (lf 6375858207) (lf 6375858207)) (lf 106115557138605) (lf 68725987057755) (lf 140754603065534)) (node (node (lf 57728186064937) (lf 1917034) (lf 57728186064937) (lf 57728186064937)) (lf 13356277955) (lf 141302345490653) (lf 3277079)) (node (lf 62126769446957) (lf 5167996997) (lf 130307900137643) (lf 3342663))))) (node (node (node (node (node (lf 141841429446674) (lf 3457357) (lf 141841429446674) (lf 141841429446674)) (lf 16174686381) (lf 6241755205) (lf 130857655943338)) (node (node (lf 84628054252200188107210772) (lf 3506557) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107974313) (lf 12617996333166656897094) (lf 811059)) (node (node (lf 53330676293661) (lf 138550679928886) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401697964) (lf 53332555767885) (lf 141304359002353)) (node (node (lf 128105521160359) (lf 128658296356966) (lf 128105521160359) (lf 128105521160359)) (lf 46734412128323) (lf 141302345474209) (lf 3195163))) (node (node (node (lf 647199) (lf 3178841) (lf 647199) (lf 647199)) (lf 1482805) (lf 5436465223) (lf 1135039063399415980)) (node (node (lf 1269787) (lf 119856968712216) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 66526963769431) (lf 66527433523256)) (node (node (lf 2886000675) (lf 119859653066816) (lf 2886000675) (lf 2886000675)) (lf 106115691405495) (lf 139103053766813) (lf 141303956119745)) (node (lf 1342104577746755618) (lf 15503909063) (lf 61029942616135) (lf 3457321))) (node (node (node (lf 29139004497941) (lf 3359079) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579666835947542) (lf 16174948557) (lf 140203907735783)) (node (node (lf 2214830101) (lf 123156577386536) (lf 2214830101) (lf 2214830101)) (lf 104466222637226) (lf 14564384921) (lf 8255266907)) (node (node (lf 99517413531813) (lf 136353669906516) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779568160) (lf 69825498701903) (lf 3350935)) (node (lf 4094042157) (lf 15638143185) (lf 1908841) (lf 3424567))) (node (node (node (lf 47832447000599) (lf 3408241) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023607) (lf 51132995624981) (lf 132507192107185)) (node (node (lf 14832607389) (lf 128654940913716) (lf 14832607389) (lf 14832607389)) (lf 68723839311901) (lf 104576584825608357357895706) (lf 69826438225983)) (node (node (lf 15503532199) (lf 136354072559706) (lf 15503532199) (lf 15503532199)) (lf 9445602264933595545776) (lf 53332690051161) (lf 3211535)) (node (lf 1958065) (lf 12175328513094859710530) (lf 1117024664621465768) (lf 3522881)))) (node (node (node (node (lf 13020446866) (lf 3342673) (lf 13020446866) (lf 13020446866)) (lf 106114751766697) (lf 14027432139) (lf 68726792478765)) (node (node (lf 101715631349911) (lf 3408255) (lf 101715631349911) (lf 101715631349911)) (lf 106115288719513) (lf 12617996332616565440534) (lf 2040021)) (node (node (lf 106113677893785) (lf 117660227125306) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808193998979228) (lf 68725987057693) (lf 141304358969569)) (node (node (lf 128104447385737) (lf 139653412798566) (lf 128104447385737) (lf 128104447385737)) (lf 13758931139) (lf 9445746397716005191840) (lf 3178785))) (node (node (node (lf 1812111379) (lf 3440987) (lf 1812111379) (lf 1812111379)) (lf 11363446580124630417428) (lf 6375989323) (lf 1957999)) (node (node (lf 10404224882845128286226) (lf 128653061865496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9150449853405433594024) (lf 53332287332377) (lf 16712016089)) (node (node (lf 6644129827) (lf 128655746220096) (lf 6644129827) (lf 6644129827)) (lf 140200686117047) (lf 139103322218653) (lf 9482770506747171569856)) (node (lf 15772000427) (lf 15637995717) (lf 61029808136231) (lf 3260715))) (node (node (node (lf 10182981046451145187346) (lf 3211625) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 104465954168998) (lf 5839167571) (lf 16040943847)) (node (node (lf 6241361941) (lf 136350717116456) (lf 6241361941) (lf 6241361941)) (lf 104466155389082) (lf 14564368537) (lf 68726792364093)) (node (node (lf 98967590576290) (lf 123159664394326) (lf 98967590576290) (lf 98967590576290)) (lf 106115691421857) (lf 69825364451359) (lf 3514795)) (node (lf 11611234469) (lf 972891882010476680) (lf 66528037642281) (lf 3178809))) (node (node (node (lf 10256777031044749778962) (lf 3391859) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 35737953542185) (lf 12544200348022960848916) (lf 141303419347121)) (node (node (lf 4228128799) (lf 139650057355316) (lf 4228128799) (lf 4228128799)) (lf 106115557187765) (lf 122610245001371) (lf 1720444884026638398)) (node (node (lf 127005875298467) (lf 126458870415456) (lf 127005875298467) (lf 127005875298467)) (lf 9445602263833815416992) (lf 53332555800657) (lf 3326223)) (node (lf 1564839) (lf 129207314768067) (lf 61030076801099) (lf 3178821)))) (node (node (node (node (lf 368669) (lf 3391829) (lf 368669) (lf 368669)) (lf 1080969475564863656) (lf 14027432133) (lf 139104396091627)) (node (node (lf 101715094446217) (lf 3539327) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297241) (lf 122060287959190) (lf 1745077)) (node (node (lf 105563922071704) (lf 126456320278586) (lf 105563922071704) (lf 105563922071704)) (lf 69823350956091) (lf 123709890978005) (lf 141304358772929)) (node (node (lf 8560118009301034123428) (lf 139653681234026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1630279) (lf 7181492323) (lf 3195173))) (node (node (node (lf 5570256915) (lf 3375457) (lf 5570256915) (lf 5570256915)) (lf 103915996881045) (lf 100949364644900102929465414) (lf 69826572574799)) (node (node (lf 120409073868947) (lf 139648178307096) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 12691900403601495457816) (lf 1153058409375531192)) (node (node (lf 93469629776035) (lf 139650862661696) (lf 93469629776035) (lf 93469629776035)) (lf 17114325179) (lf 1826911) (lf 3162371)) (node (lf 12550758563) (lf 14027382921) (lf 13208364209916567142438) (lf 3375413))) (node (node (node (lf 99516339658901) (lf 3506539) (lf 99516339658901) (lf 99516339658901)) (lf 104465886920854) (lf 6107619411) (lf 1974385)) (node (node (lf 10537361557) (lf 102266661453876) (lf 10537361557) (lf 10537361557)) (lf 33539064504365) (lf 16711884953) (lf 14020088513050138345532)) (node (node (lf 56628540137507) (lf 131955757547606) (lf 56628540137507) (lf 56628540137507)) (lf 106115691323553) (lf 123710025195735) (lf 3293449)) (node (lf 15906250925) (lf 1044953874766004360) (lf 132506789404841) (lf 3522875))) (node (node (node (lf 118209782145171) (lf 3449251) (lf 118209782145171) (lf 118209782145171)) (lf 66524279119913) (lf 14832804037) (lf 9445818464107210014896)) (node (node (lf 6375596059) (lf 117659958689846) (lf 6375596059) (lf 6375596059)) (lf 103916399665325) (lf 122060489179290) (lf 141304358756543)) (node (node (lf 31339370061861) (lf 138553498501216) (lf 31339370061861) (lf 31339370061861)) (lf 6644359235) (lf 12986944728738600452128) (lf 3277077)) (node (lf 1450033) (lf 128657491845314) (lf 109412288176133265261609002) (lf 3162439)))) (node (node (node (node (lf 1417373) (lf 3359063) (lf 1417373) (lf 1417373)) (lf 3557187603) (lf 15906480325) (lf 139104127639725)) (node (node (lf 7969822190145161576596) (lf 102264782405656) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973658265) (lf 1777753) (lf 8121024600)) (node (node (lf 1335331) (lf 138550948364346) (lf 1335331) (lf 1335331)) (lf 69823216705591) (lf 121510733455565) (lf 141304224686273)) (node (node (lf 8560118009301034107016) (lf 138555109113976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1468229558850871362) (lf 7181459491) (lf 3227943))) (node (node (node (lf 84672462880915) (lf 3514795) (lf 84672462880915) (lf 84672462880915)) (lf 1499191) (lf 62128917192781) (lf 13503521126143666995278)) (node (node (lf 1286173) (lf 105564391079976) (lf 1286173) (lf 1286173)) (lf 94905178115550791936065562) (lf 15101272279) (lf 8389615675)) (node (node (lf 29140078370853) (lf 1736788) (lf 29140078370853) (lf 29140078370853)) (lf 35738356260921) (lf 53332690034719) (lf 3227907)) (node (lf 1053944578930204834) (lf 15638077637) (lf 130857454854310) (lf 3506485))) (node (node (node (lf 954848893111279762) (lf 3162479) (lf 954848893111279762) (lf 954848893111279762)) (lf 31339772813337) (lf 6107586579) (lf 13577312605488510992464)) (node (node (lf 12684894365) (lf 119858847760436) (lf 12684894365) (lf 12684894365)) (lf 68723570860061) (lf 51133398278171) (lf 141304224653533)) (node (node (lf 11342766243) (lf 123159932829786) (lf 11342766243) (lf 11342766243)) (lf 106115557105825) (lf 123160269373654) (lf 3260685)) (node (lf 8707709976289488486564) (lf 58829979623499) (lf 16712081641) (lf 3350935))) (node (node (node (lf 117659959222418) (lf 3391869) (lf 117659959222418) (lf 117659959222418)) (lf 66524816023577) (lf 990910679573102740) (lf 9445818463007429755056)) (node (node (lf 1318945) (lf 126456051843126) (lf 1318945) (lf 1318945)) (lf 106115557138589) (lf 53332555816989) (lf 140754602934462)) (node (node (lf 89462576903014139050622984) (lf 1966192) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13624713411) (lf 141302345490649) (lf 3375385)) (node (lf 62126769446953) (lf 7315497035) (lf 130857723322570) (lf 3162443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251c4ac84a112e9 0x12b4251894e934b 0x24e4253893c934f 0x25b24d2c9a5134e) (w 0x25fa4d3c951094e 0x26044d4c97b0b92 0x98413388d89357 0x23cc13988d4935b)) (q (w 0x17244a249af935a 0x9f445d49b19282 0x23ca4dac8f31367 0x172447449b784e6) (w 0x172434f49b991ca 0x26f64d286a29377 0x24c24dfc5c90d41 0x1a7c35185c904ce))) (q (q (w 0x1d2e3a588829383 0x1d9a4e1c7670051 0x1c014873b10f6 0x124a4e3c157138b) (w 0xb8c36949c9874e 0x273618f86ea9397 0x924e7c2ef0591 0x202a30ec61f0c3a)) (q (w 0x1f0a30fc76510f2 0x21e43ac49d1911a 0x274e003801d0e6e 0x1a4eac3ef0c09) (w 0x18c42d949d78e6e 0x7439e875a93b3 0x924edc7670e7b 0x7bc09b49dd87da)))) (q (q (q (w 0x77420a802493bf 0x924f0c6010c0e 0x1d4c40a45258a4a 0x1d243dc822c93c7) (w 0x279e4f1881e93cb 0x13ca4f4c067048d 0x21ac42649eb816e 0x1a44e347c98f92)) (q (w 0x1c1c37d406b80d6 0x271e20a84f4909b 0x1bea4f6c3370e05 0x223442849ef8e1a) (w 0x1904303485190fa 0x58c2ed85c093e3 0x27d60de860693e7 0xe243ff88790fdd))) (q (q (w 0xf961b983fd07ca 0x211a17ec2fd0049 0xb6c11549f7911a 0x21843d749f98436) (w 0x27ee25d84988f5f 0x1da43fdc8750ff5 0x27fe1d385c093fb 0x208c500c8771121)) (q (w 0x28161d389fa9407 0xae43e8c7530fa1 0x1e7e43a879e940f 0x1272504c4fd0da9) (w 0x22344454a0b8aba 0x283e4408816941b 0x206c508c83f0f7d 0x206a117c22f1427))))) (q (q (q (q (w 0xa1c129474f8e9e 0x285e1808024942b 0x13ca3e0c7510f81 0xa141284a198a2e) (w 0x287629b84969437 0x273a3a4c7491091 0x220443f49cf8656 0x287e32386fc90ff)) (q (w 0x1a2c3db888d10d9 0x1d363a687a69443 0xdb23d3c2d50da9 0x18dc3744a23842a) (w 0x289e17a82c8944b 0x1d9c3c3c87b0f0d 0x1baa514c0290162 0x1e12515c6ed086a))) (q (q (w 0x22343f0478590f2 0x18e42dc4a2d8f86 0x280650086ea945f 0x923c1c83f0f05) (w 0x155c24b46238c46 0x1ee644087b89463 0x1f8a519c42b0dd1 0x278c4454a358f72)) (q (w 0x28de506883693c7 0x1bb251cc3a70b79 0xcd41644a3b8a86 0x28fe0b485be947b) (w 0x2062520c32704a1 0x1d2c3dd4a438e96 0x286e1978a1a8e97 0x1b52311c6210c45)))) (q (q (q (w 0x21dc3d24a458e96 0x291e31e86e88f4b 0x20e2524c0b7059d 0xaea40bc8171102) (w 0x1d1c3b74a4b85b6 0x1dbe41a87478052 0x1f72214c4291465 0xa4192876b10c2)) (q (w 0x28ce446881e8fbb 0x208a526c9e7090d 0x280c243482390ee 0x293e18d86ec9407) (w 0x190c4f74a518a86 0x2956506887c94a7 0x1baa52bc1530b7d 0xe5c2e24a598636))) (q (q (w 0x5140af819a94b7 0x297e13386a294bb 0x298633f81e70ce9 0x1a8a531c6c3149d) (w 0x17542df4a6584e6 0x29a625e849894cf 0x28a535c4d30b25 0x1bfa536c2a5022a)) (q (w 0x149c2924a6f865e 0x29c6324867c8a4b 0x16f2539c41d0729 0x7cc37f4a758c92) (w 0x93a53cc6fb14ef 0x5b42df4a7b851a 0x285a53fc64914fb 0x5a40ce4a178606)))))) (q (q (q (q (q (w 0x1d4c44589cc9503 0x222e35c86d510fa 0xc1e184801f060d 0xc261bf84110729) (w 0x2c23ffc8790ffd 0x20cc4314a83806e 0x218e014863f0eda 0x1b52542c0490459)) (q (w 0x1ce44eb4a8785c6 0x275e18882c68e73 0x11b2544c49f0d3d 0x2a362278a8b8092) (w 0x1642547c2790d45 0x1d6400e4a918a6e 0x2a4e2ee85bc8eb3 0x9cc10d82d30455))) (q (q (w 0x2a5e1698346952b 0x296254cc0470459 0x91a52cc6c10c72 0x276c0144a9b8432) (w 0x1cee43d873a93b7 0x28061228a010f8d 0x1dfe3e1888d0efd 0x19c3e1c313048d)) (q (w 0x2a7e31c85b2953b 0x1b5a550c221048d 0x113c284846d1486 0x2a962a186e89547) (w 0xd1c3a8c7510fcd 0x13da553c8970fcf 0xfcc2784aa987e6 0x2ab60b785c09557)))) (q (q (q (w 0x1ba2557c44f08d9 0x28cc3db4ab18c66 0x2ad629c85729567 0x198255bc44f08d5) (w 0x2acc1164ab983fe 0x1d4c40f848a9567 0x122a3a9c81500ce 0x4242ba481f80ce)) (q (w 0x2af61cb83ce9577 0x1a8a526ca4d155d 0x22044374abf84fe 0x18c01f4ac19042) (w 0x209441f87ca80c7 0x2b162588abe9587 0x1a92563c0750145 0xa3c0514ac98962))) (q (q (w 0x21dc4254acb80ea 0x1f1a566c8911097 0x2b3e44887c790ee 0x1d244374ad1848a) (w 0x1d260aa868b0b66 0x2aea569c1550b65 0x12b44dd4ad5895e 0x27f64fe802895af)) (q (w 0x1a7a558c6c11561 0x12cc55f4ad9895a 0x2b6e03a8a68957f 0x8aa56ec62f0df9) (w 0x165c2d84adf8432 0x21fc41c4ae18c62 0x2b962ba86d515c7 0x1b44573ca550dd1))))) (q (q (q (q (w 0x2bae52a86d495d3 0x1e9a432c88d10c9 0xb6c36a47a78d7e 0x21442fb4aed8d7e) (w 0x2c05b8aa88bef 0x1aec30586d095df 0x20f641f883c95e3 0x15d2579c70b14dd)) (q (w 0x1da40144a37946e 0x91c03582448ed3 0x2bd618b86ea80d7 0x206e40d8a110459) (w 0x121a434c86b10d1 0x2b343744a11872e 0xea403c849c95ef 0x1b043754af98016))) (q (q (w 0x2c01e8aa895f7 0x1f363f487cc95fb 0x2bfe44187c7048d 0x2bfa580c4bb1391) (w 0x2bfe10c8a8704b6 0x1bea3c0c8770f01 0x21dc40c4b038c9a 0x1b44521846a9033)) (q (w 0x2c1e35c86d0960b 0x1fa584c6b91549 0x2c2e05180a50072 0x1df2586c21b0455) (w 0xa4036876b10c2 0x217e43c885e961f 0x1c0c37d832b0e69 0x1a2c56084869623)))) (q (q (q (w 0x2c4e1bf83f29583 0x23c23b2c8790ec9 0x19f258ac21b0432 0x1bf258bc20b0c96) (w 0x2c6e3258b19866e 0x912437c86f0d15 0x98c1108b1d8626 0x246416a892e963f)) (q (w 0x2c8e2508ab69643 0xc1601080230609 0xd461ae8351049d 0x2c960c6818b07ad) (w 0x14b6296852f0049 0xc8c297c5530dd9 0x1b540648574964f 0x2ca6441883b0a1e))) (q (q (w 0x23ca595c16f04ad 0x27343758b2d862e 0x88418f82ba965f 0x2cce0b48a7a9663) (w 0x1fda59ac169049d 0x8c31347f790f2 0x3644f046258c4a 0x219a313c2cf058e)) (q (w 0x278633086d310fe 0x1ca459bc44b0cf9 0x2cee22b893a9673 0xdb41b380df0231) (w 0x211e4328846967b 0x1c0a432c0d50231 0x4c40a74b3f8aba 0x2d0e16883669683))))))) (q (q (q (q (q (q (w 0xb1a5a2c3a30931 0x187c0144b47837a 0x18e4374461f8886 0x2d2e26286b69693) (w 0x73c1634b4d8bca 0x674098814f03b2 0x1af427e86d0969f 0x4d609a82c696a3)) (q (w 0x53a5a9c0130135 0x35c0304b558266 0x21ec3f84b578076 0x2d660dd82c68fe3) (w 0x1a3f9c8330fe5 0x1ae4369473b8e76 0x18e179806296b7 0x20825aeca5515e1))) (q (q (w 0x106c33e4b5f90fe 0x13f449d4b618cee 0x2d9630586d296c7 0x20cc3b04b678d76) (w 0x33c1164761803a 0x11c175822c96d3 0x2db62a486ec96d7 0x143400e4b6f8646)) (q (w 0x1b4c36882eb05d2 0x2dce17586d496e3 0x156c37f4b758a1e 0x1d963b2802896ef) (w 0x2de630c861b0049 0x725bdc4571271 0x1d6c5b8860f0c1a 0x18ec014876710f6)))) (q (q (q (w 0xda23adc6b916ea 0x2204429476781aa 0x1eee43b87ba90a7 0x28345584b718456) (w 0x2dfe4de894696fb 0x21525c0c0130149 0x97c4f4485590d6 0x2e1600983d49707)) (q (w 0x2d025c3c10f06dd 0x2d060cf819d03b6 0x28a5c4c0131615 0x8c1874b8b8026) (w 0x2e3e0738535171b 0x2e460848271068d 0x50439b88790f29 0x1cde2cc859b000e))) (q (q (w 0x2d52589c4111625 0x1ae43754b55839e 0x2e5635c89ca9727 0x29924e6c6c51399) (w 0x165c5174b97894e 0x2b2613c8ac8945f 0x1a5ccc9bd12e9 0x1d04003473f8e7e)) (q (w 0x1d0e3a180068e83 0x72003c745000d 0x1d7400e47458ebe 0x763b1801c8ebb) (w 0xa23afc76b0051 0x1e3406940298eda 0x1d8e3f5837a81a7 0x10321bdc7ed06f5))))) (q (q (q (q (w 0x202421b440d900e 0x1dae4088460886f 0x1682230c81308c1 0x21142d0476d9086) (w 0x168642085a08f1b 0x1a2a3f5c86d0d15 0x21cc34547ed90e2 0x1036435840c8d17)) (q (w 0x34a403c83f1049 0x20fc3b140d3907e 0x10de41f84368ec7 0x20aa3ebc7e90fad) (w 0x22343f547e9911a 0x1f4e44087d28fd7 0x21ba404c8811059 0x21dc3f648119102))) (q (q (w 0x1e7643c879c8fdb 0x1f6a3d4c8790f51 0x21ec3b947db90f2 0x1e5e43d87968ee7) (w 0x20023d5c87b0f55 0x21ec2d0480190f6 0x1d5643a87548b43 0x1dea3bac8750ee9)) (q (w 0x21d43cc477b90ea 0x1cfe43a873e8f33 0x200a3b5c8750ed5 0x21843a0480390c2) (w 0x1d1643087448e83 0x1d5a3afc8610ebd 0x20cc3a147579066 0xa641980288e87)))) (q (q (q (w 0x1a3d1c7df0f45 0x1f7c00e40078fbe 0x1f7e1938a26803b 0xd12409c4a11545) (w 0x5541228825945a 0x20ae110831304c6 0xd2a0a4c1cf0291 0x181a416c10904f6)) (q (w 0xd12419c5ff03a6 0x9241fc31304c6 0x210627485231066 0x210e47e82971155) (w 0x522422c5cf0d41 0x20cc31641498266 0x12a445948338bfe 0x1712430c97512b2))) (q (q (w 0x238a435c5bf0772 0x12cc452486d95da 0x1afc488486f894e 0x1dc12848718d7a) (w 0x210628f884090e7 0x21bc4a784ab1151 0x25b425988aa90df 0x21de305897c90eb)) (q (w 0x218243cc5cf1301 0xe4c1e7486190de 0x1afc35c892090f7 0x19a433585fe9103) (w 0x289e18f86ec911b 0x23c243bc87712fd 0x17d2551c90b149e 0x2ac44804b9b8c62)))))) (q (q (q (q (q (w 0x2cb25ceca271206 0x23ca596c6ed144e 0x2a8a5cfc317063e 0x165c54f4aa3965a) (w 0x1af435d8962953f 0x2e860848576965b 0x2e8e35f86bb1231 0x17fa5d2c5d50b79)) (q (w 0x2de43004ba796f2 0x5b42e24ba9837a 0x7b40f881369757 0x9b41358898975b) (w 0x22ec140889c975f 0x10f44ed4baf975e 0x4060808bb1887e 0xd125d9c1bd0c4d))) (q (q (w 0x259a5dac31305aa 0x180a5dbc97509fa 0x8841224603835e 0x257429c896a9773) (w 0x150c4a64bbb92f2 0x152c4a74bbd8a7a 0x2eee5dd8bbd12be 0x244636286c31221)) (q (w 0x2ef645c82611175 0x2ef4135827711a9 0x2efe18b892a977b 0x2f0645f827711b1) (w 0x2f0413e82731171 0x2f0e40083e69783 0x42a5e2c78f0215 0x14e44a84bc78f22)))) (q (q (q (w 0x1e4a5e4c96112da 0x200e08583e71006 0x42c5e5c7450f25 0x2f3e408888e979b) (w 0xe7a3bdc77b0ed1 0x1fdc39c8bd18b36 0x260a3fbc3890fde 0xc0c30e4bd38d1a)) (q (w 0x2f5e39f878897ab 0x1fda5ecc21b1021 0x11b423580450802 0x1fd23fbc377084e) (w 0x20aa003c389000e 0x12844a8482b83fe 0x2f7649f896d17b7 0x20f424387f70ae5))) (q (q (w 0x10cc4fe839e97bf 0x1dd43ae49fd8dd2 0x2f8e05689d297c3 0x260a5f2c32113b5) (w 0xc7c1234be78d26 0x13c3ba878897d3 0x30401780eb0162 0x8b415d8b91068e)) (q (w 0x7fc137834497d7 0x2fbe3e38bb897db 0x1fb25f8c751112d 0x225440c882317be) (w 0x2f7e250844f1122 0x2fce1f387ff0eb1 0x117c22e80ab1389 0x2fd60aa8a9e8157))))) (q (q (q (q (w 0xb5c5fbc13f0455 0x2fee03a825097f3 0x1a8a5fec1ff0689 0x42c2bd4bff84ee) (w 0x300622e88108af7 0x1d424b4c038b3a 0x2582603c4bd180b 0x9f43504c098a7a)) (q (w 0x117e22f873e9817 0x1ce2545c4af1515 0xf9a606c45308aa 0x1a344c04c0f884a) (w 0x1241178a8a9823 0x304e1ba8388845f 0x1a8a60acc111305 0x9dc49f8c17895a))) (q (q (w 0x86c5fc4c199192 0x142c283873c97f3 0x2f9c60c8c148a0f 0x19042de4c1b92da) (w 0x307e2cd89c4983b 0x2faa60dcc1b11c5 0x1eec10d831705a6 0x1d4444787d31122)) (q (w 0x9dc4c04beb912e 0x308e08585769843 0x2c2612c693127d 0x1eac0d482bf005e) (w 0x30c15d4c278f0e 0x30944c14c29845a 0x30b63cc81409857 0x86c16c804b0459)))) (q (q (q (w 0xb4c0818346985f 0x30ce227848a9863 0x8b20d9c1b30c01 0x30d60248b91146a) (w 0x30de229859d0fd9 0x198a61cc4c507ad 0x227261dc65f02f2 0x25f261ec2a90522)) (q (w 0x24b261fc97f0c66 0xb4c4954c418c6a 0x311621485729887 0x2412623c6a31301) (w 0x1dec0374c49980a 0xe1c235477b848e 0x305c4c0438788a6 0x313605384f29897))) (q (q (w 0x2692627c3a3001d 0x1262628c46317f6 0x314e03a84c7074e 0x242262ac81b155d) (w 0x257262bc9370626 0xb4c61a4c59889e 0x1d41968250986b 0x1bb40328a1c98b7)) (q (w 0x28763e2888f048e 0x1cea62ec321161d 0x25c262fc45308aa 0x30ca630c9730c66) (w 0xe1c39d4c638a86 0x175451c43878eb2 0x1d941c389c298cb 0x31162a38c44870f)))))))) (q (q (q (q (q (q (q (w 0xa3c6284c67870e 0x24144598c671266 0x4ec0228049182e 0x2c346178bf9045a) (w 0xc84188821b05b6 0x1eec40c8317063e 0x20f443e8a0d1106 0x31a62848aed110e)) (q (w 0xc442a18bfb12b1 0xc3405f810a98d7 0xdb43b281d50f1e 0x15cc07f842b06d2) (w 0x31ac215c5750dd2 0x24cc48288b318a2 0x31a412c827704ea 0x21f44438a0d107a))) (q (q (w 0x1b3415b850915da 0xc5c18f83210622 0x22a4629896e98a3 0x1a845cc84b10b9a) (w 0x23ec4ba82770d46 0x2e6618f846318a2 0x150c628cbfb1185 0x2a3c12c88990856)) (q (w 0x221c506883d0d46 0x14242568aed10fa 0x231c46788bb117e 0xc4436682b71732) (w 0x2e6618b831f0642 0x30f44a88c5b11f9 0x31a6455892b18b7 0x1140248c670942)))) (q (q (q (w 0x30bc5fc822d0276 0xc8410d82db161a 0x1eec40c8317063e 0x20f443e8a0d1106) (w 0x319e2848aed110e 0x15cc24387f70fd5 0x86c62d8543089e 0x220c4118819063e)) (q (w 0x22ac43e8887107a 0x319c13a850915da 0x31b662d88aa98d7 0x9d418f8c6b0942) (w 0x232418b892b18ce 0x15445018a4698cf 0x31ae21984869407 0x22045cc8c6712d9))) (q (q (w 0x11b25ccc2b71836 0x317a633c455008a 0x31be118846d0276 0x1e1c63380b10096) (w 0x206410d82db1386 0x142457688830f76 0x8b402280b098e3 0x3122639c21b185e)) (q (w 0x270c3c38c7304ba 0x269425684af1166 0x136416d8c71093e 0x2bb444187bb08c6) (w 0x48c0a04c498a12 0x14dc62488c898e3 0x3012624c5470a92 0x12c1184c758992))))) (q (q (q (q (w 0x11b40918c5e98ef 0x1e2c058804b0462 0x1364633875f1386 0xaec44187bb1032) (w 0xb6c10d87d10572 0x283437685470a92 0x31e62848aed10fa 0x1fb43d785f10351)) (q (w 0x31cc09d84650f16 0x86c5868bf9045a 0x31d449247af8f76 0x22ac62d88f318f7) (w 0xb6c3d7825d04de 0x23323d7c88309b2 0x232c35b86350bbe 0x124c63983a704b2))) (q (q (w 0x1ebc461875f0f16 0x312463c849f095e 0x28ec29b85490a8e 0xaec15c86eb0dda) (w 0x21f43dd87d1141a 0xb6c2848aed1106 0xaea3d7c4d90436 0x21f43dd87d118e6)) (q (w 0x1eda624c21b1106 0x281e5fc81c3140e 0x1b4c28885130eb2 0x1d943c58c4915da) (w 0x312610d82db0ebe 0x144463987850eb1 0x30bc5fc8aed0576 0x223c3dd887f0fa6)))) (q (q (q (w 0xb6c6248a2b1122 0x1141184c738436 0x6a400b813f0162 0xaec15c812f0be2) (w 0x21f43dd87ed0fa2 0x25b263cc21b1106 0xadc4408b990f5e 0x15e23d7c9851836)) (q (w 0x151c5ccc4290216 0x1e2c3c2875f0f1e 0x251a63ec8911076 0x31fe29b8c070d46) (w 0x20ec3c88b991385 0x2a0c15f4b999122 0x31fc5cc873d0386 0xc5c190821b18fa))) (q (q (w 0x440bf4a838faa 0x5743de874d02ff 0x291c09f8bf90392 0x1dac3af8745000a) (w 0x1e243c587550f3e 0xc7c19080370162 0x400284608ed7 0x1d843a287b10352)) (q (w 0x1d6c3b582bf0386 0xc8410d85670dd2 0x143416d86d316ea 0x1644887d515da) (w 0xc7c0028a8311f9 0x143416d86d316ea 0x1e2c058400595da 0x2fe41168745005e)))))) (q (q (q (q (q (w 0x18dc30a44618436 0x1cf43b089c310b6 0x5fc095815c8ed7 0x1d543cf875f148e) (w 0x5fa541c7890f16 0x1da43b687550b5a 0x5740bf4c7f8052 0x1db43c687570f46)) (q (w 0x40018c7f148e 0x4fc0e48a830162 0x1edc3a687eb0ed6 0x86c16d84610f7a) (w 0x5fe374831f0642 0x5fc15f81c30ed5 0x311c2b386e90eb6 0xc8426c821b000a))) (q (q (w 0x143416d86d316ea 0x254444887d515da 0x116c019848a800b 0x1edc15f8a330162) (w 0x2e6439e8bf90386 0xc5c190821b18fa 0x274a0bfc5430faa 0x2c345fc87578276)) (q (w 0x5fc25389808ed7 0xb6c3698b7509b2 0x1a8a0bfcaed0a1a 0x14455478d894e) (w 0x12cc4c0400582fe 0x160028c4702ff 0x17ac37484371129 0x17341d0876d0eb6)))) (q (q (q (w 0x1fb44e186a1094e 0x12cc02780030062 0x311c2b3856f1302 0x1d843a287f90eee) (w 0x2fe4116813b0e7a 0x143400287bb161a 0xb6c5768b750da6 0x1032002c3210436)) (q (w 0xe2c3f682bf0be6 0x18340018031005e 0x1ddc3fa8c27009e 0x15ac3af87471386) (w 0xc8410d82db0a8e 0x17c415f438b8966 0x13c018802f0fda 0x1d7c4e18777184e))) (q (q (w 0x15dc6138bc68743 0x1ba41d0843b0c76 0xc8410d82db0716 0x15da1c5c4b3062e) (w 0x270c08585470852 0xc841c5873d0f22 0x6a21c5c4b3062e 0xafc4e187a90c76)) (q (w 0x118439e87590dd2 0xc841c5850d0ace 0x21f450687d1110a 0x8b45fc8887107a) (w 0x1eec586813b0436 0x2821c5c2db1106 0x301445143a180ea 0x22b2206c8f516fe))))) (q (q (q (q (w 0x23f44a88c071602 0x129c24f8537081a 0x10a430f440d8966 0x143c063840d0aee) (w 0xe2c2e685cf0032 0x136462389810d42 0x21f4506831f0642 0x1eec1168887107a)) (q (w 0xb6c10d80051106 0x228c63a8938800b 0x216c30a438b91ea 0x17b40d4440d8ec2) (w 0x10ee347893e886f 0xf74306859d0be9 0x270c39f873d184e 0xb6c2a386e70ed2))) (q (q (w 0x121eec3210436 0x301c4ac456f8876 0x18022f8c5370a86 0x4fc11845f383d2) (w 0x1ebc610856e8c3f 0x15be60d82b71102 0x122a3adc2130cfd 0x15ba3b6c02d08b6)) (q (w 0x31422b7c7af0876 0xa3c35187a3894e 0x1a8a3fcc8bf1132 0xc443fcc7f90966) (w 0x2a0e18f88bb062e 0x14dc2a18c071185 0x15be2b788c896ff 0x281a5cccbe1009d)))) (q (q (q (w 0x14344ed8a078436 0x152416d8aed0da6 0x10c5144bc78a8e 0x1eec3e8822d0576) (w 0xb6c5e3888310fa 0x2f862a385490436 0x30865ba874b16d5 0x21fc45184c91439)) (q (w 0x150c5e38be11272 0x1182623c4d90436 0x2bb415d80f30a1a 0x1f1c43f87d3048e) (w 0x1bb4448888f0f76 0x136410d82db188e 0x1eec3e88c28988f 0x30a65ba888310fa))) (q (q (w 0x182c0bf84430af1 0x9c075804f0352 0x118440687a90eee 0x1d643a2813b005e) (w 0x8b415d82b90e7a 0x1eec3e9883d161a 0x1bb4448888f112a 0x1b4c2868a07178e)) (q (w 0x136410d82db15da 0x1dd45f0804e82ff 0xbc2a480b10f12 0x283411682bb0dda) (w 0x220c43e87bb0fa2 0x136410d82db02fe 0x15e62598a8e82ff 0x2f1e10d82db1851))))))) (q (q (q (q (q (q (w 0x24fc5e3868f02fd 0x24142f888b29853 0x1a3c4c045f18d1e 0x24fc614827718a3) (w 0x233a614c2b71102 0x159c3518c7d8d1e 0xbc5144c7f95da 0x1eec3e8822d0576)) (q (w 0x151c63f888310fa 0x2f1c10d82db0a92 0x31fe616875c9453 0xae40e081230a1a) (w 0x21fc3e98b0d15da 0x1bb4448888f0f76 0x86c16d8bc71452 0x9e45bf88989453))) (q (q (w 0x8c25bfcc7d177a 0x3206000802f0282 0x32040278c710461 0x1e6463e82790386) (w 0x14340e1875d0eea 0x2dd436982bb0572 0x1eec43f87d315da 0x2dfc3768891111e)) (q (w 0x15bc61488c11452 0x306c16d82b71102 0x15be3d784d90436 0x1ebe28a87451061) (w 0xaec11687bb0fa9 0x281c3d780c5019e 0xb6c57686d30816 0x15bc4b64a078436)))) (q (q (q (w 0x118607a84608adf 0x3f607e85411385 0x2c22b7c56f1309 0x2712019c0f30066) (w 0x1e3a079c43106f2 0x15dc3c7c10b0eca 0x17bc1bc8bf307f6 0x1ba427187ed0862)) (q (w 0x1244b0853d08a2 0x20f46178bf9045a 0x221c3dd87e9141a 0x1424576888310fa) (w 0xc5c190821b05b6 0x29543764a29927e 0x14f45bfcaed16eb 0x15246244bf389fa))) (q (q (w 0x21f450686ed1456 0x2fcc49d850915da 0x314c4bd4a299452 0x173445588fd12a2) (w 0x1a8c35084a70966 0x31c618f89811853 0x15d43b280c71789 0x1a3c6384bc5988a)) (q (w 0x2fcc4b04a299452 0xadc60d88811452 0x231a514c96d0ade 0x49407947f98ff2) (w 0x114402287ed09c6 0x3cc34788c081e7 0x8b437487f9119e 0x1eec3f48a0d161a))))) (q (q (q (q (w 0xc5c441887d1176 0x2bb41888321063e 0x231427e853d17e6 0xadc4408a29118e) (w 0x15bc10d8c1b05b6 0x42c1fd857681e7 0x1d7c402879307ce 0x17bc1bc80a90e8e)) (q (w 0x138c27286e90862 0x1fb43f48a0d107a 0x2bb4441887d110e 0x259c5db84510a7a) (w 0x1fe6190821b128e 0x2eea402c50916c5 0x2532514c53718ea 0x28a421584a117f6))) (q (q (w 0x24ec47c8927114e 0x15cc200880296c7 0x23f2401c46b0aea 0x12844a888ab17f6) (w 0x17bc1bc80a91006 0x1fb427184e50862 0xc84188821b08a2 0x2502401c53d1032)) (q (w 0x123c3f685d90b56 0x19403a893908ae 0x10ac24f86b704a2 0x200c47a89231146) (w 0x20f45b1853d0dd2 0x221c41187e9141a 0x2014576888310fa 0xadc44086cd0ff2)))) (q (q (q (w 0x16ae19083110436 0x1cec3fd8bd1091d 0x2b44e1876918ba 0x138c272843106f2) (w 0x2fec4ac84570fda 0x208c3f48a0d0dd2 0x22cc576888310fa 0x22044b38bb7120a)) (q (w 0xc84188821b056e 0x306c2b785ab0be2 0x9bc12e827704ea 0x16ac34780f304b2) (w 0x97412c856f1836 0x3cc13a826f04ee 0x295457645ab92da 0x28a44028b7e8be3))) (q (q (w 0x23e44b388a70d1e 0x1fe615b888117e6 0x24f437685010be1 0x25d4454868f1452) (w 0x16ac3fc895f11f6 0x220412e827704ea 0x3cc2b782b71836 0x1d943e782828b57)) (q (w 0x138c2158431095a 0x1ba412c84511516 0x1e8c21542838a7a 0x14f412c82791132) (w 0x31f445f88c7118a 0x283441e82831182 0x22ec45f88190fd2 0xc5c441887d110e)))))) (q (q (q (q (q (w 0x2bb41888321063e 0x231c46284fd17e6 0x220436680f30b56 0x3ce2b782b71836) (w 0x15d2141c3db09c5 0x3cc4c240838106 0xb54084834681e7 0x10ae2e686a087b7)) (q (w 0x238a2b7c05501d1 0xc5c1ed40f381e6 0x17c61108be88b57 0xae23d1c3211385) (w 0x1f3e16e86d30386 0x3a2bdcbb10af5 0x68430047f98702 0x200e5e086a28ff7))) (q (q (w 0x2a62453c21b1869 0x1a8a462c21b05b2 0x1eac0d44a29977a 0x1cf25b1c9c31533) (w 0xb645b44b7f8816 0x2cc0074b698436 0x35c01d805c97a3 0x306e0b5824e97d3)) (q (w 0x3a61ac1710b89 0x31143c74c7187de 0x2ec46114c7d8aea 0x296e0a98a5a9847) (w 0xc016839f091d 0x2a42724c81809e 0x2e461698b909907 0x3b4085843f1795)))) (q (q (q (w 0x320a085c5750ae6 0x12b449f44ff89fe 0x320e1d4800e9797 0x25b45f38c191301) (w 0x1b145138c289833 0x1b14002817e9853 0x1b140028bc708c6 0x14f4002c96108c6)) (q (w 0x305c49f8c191852 0x220c2d48bee82ff 0x2c0457688bb1196 0x127c2b38899180a) (w 0x14dc35185790d42 0x28ec37586ed1186 0x305c46086c51506 0x120bfcc1902fe))) (q (q (w 0x223c43f8aed09fa 0x305c49f8c1902fe 0x9dc46440059192 0x26044b6800502ff) (w 0x86c16b861e800b 0x15e605c84f485af 0x2fb230fc3170dd9 0x2fe439e4a8385a6)) (q (w 0x13c2462c275118a 0x308a5f6c5ff0dbe 0x270c3af85070f26 0x18cc61389c28a0f) (w 0x30c09d80f70a7a 0xaec37686eb1456 0x28341168b0d17f2 0x1f8c3f087bb0fa6))))) (q (q (q (q (w 0x9bc0ff83450fca 0x25fc495831705a6 0x1b1410d871b0e32 0x1c6e2ec8a388e33) (w 0x260a51cc44f090d 0x232400280f30e32 0x229e13888a68e33 0x2fbe15f813b0351)) (q (w 0x86c06380c10462 0x1d843d84c19802e 0x30a627e8aec9847 0x32165768ae30ae5) (w 0x123a643c61317c9 0xc8451389fd18ba 0xf9a4fec6c50dda 0x115c3f684e306f2))) (q (q (w 0x15dc2ba843f096e 0xf9c60c878e87cf 0x1e8c41487ab1002 0x4ec1ee43e78ebe) (w 0x21a433140438086 0x23140fd86130f7a 0x199221fc7a317ca 0x1a3c00244b782ee)) (q (w 0x20a622c84869003 0x9d4610853d17c1 0x2fba462c6c50436 0x1f4c230c9f908c2) (w 0x1ba4448888f0f76 0x2f943b086370f62 0x13f44a2860b0c26 0x2bb4369850d0a12)))) (q (q (q (w 0x86c13a8c2105b6 0x12449f4be18d8a 0x2f8444187bb045a 0x2f8616d821b04ea) (w 0x2fbe5768509127d 0x14245f286371289 0x18dc4bf4c898a1a 0x32262878c889917)) (q (w 0x141e645850712fd 0x1b1437483170642 0x1fb4609846e991b 0x1fc640c87f118be) (w 0x4ec3f88c8b0f45 0x323400c804b0462 0x220c3dd8c89127e 0x2834374821b05b6))) (q (q (w 0x221c41e86c510fa 0x116c64047f197de 0x1ff45fd804f1272 0x18d43d187470ee6) (w 0x23d44a288a30c6e 0xc84188850908b7 0xc4422d4c13863e 0x262222dc31f0642)) (q (w 0x240c458895718a6 0x60a640c6370c7a 0x7ec32e81a302ba 0x4422182bf0c6a) (w 0x1d543cf85770162 0x1da43c78787101e 0x128464087a30e8e 0x304c5e2845b008a))))))))) (q (q (q (q (q (q (q (q (w 0x5c00d813f05ae 0xc8416d821b0fe2 0x1eec3d28317063e 0x1ba43e888831046) (w 0x20f4362887d141a 0xf9a008cbef110e 0x86c4a28ab10c6e 0x1ba43dd83170642)) (q (w 0x2f0c3d1415d8d8a 0x322c1bc85ef0036 0x13fc3f684e30a0e 0xc8434d815d08a2) (w 0x20f43f487d1062e 0x1ba410d8883110e 0x13f4362887d141a 0x2f8461e8bef0022))) (q (q (w 0x2512008c31f05b6 0x14342848569087e 0x9d461086e70a8e 0x10a0aec6c50436) (w 0x1f444fc822d17f2 0x221443e87bb10aa 0xb6c0ae8aed1106 0x86c13a8c210a7a)) (q (w 0x1d2c11640438d8a 0x60e284838a82bb 0x30bc09d804507b9 0x1b144fc822d17f2) (w 0xf9e10d82db0a7a 0x11b42b5866512fd 0x5ec0bb813b18be 0x31d44ab443f8462)))) (q (q (q (w 0x1fb222dc9031162 0xf742bd812f08ca 0x20f44428855062e 0x1d7c3c98883110e) (w 0x14f402280b1057e 0x12c2a387a30f0e 0x1f4436282db0642 0xf7610d8aed10fa)) (q (w 0x15ac3f6837508d5 0x68c3318c5f0e7e 0xafc1ee861303f6 0x10fc022804b0162) (w 0x1e8c3b4878707ce 0x1b9c2a383210d8a 0x221442a88691032 0x220c3dd887d0fa2))) (q (q (w 0x116c10d82db15da 0xc7c29b853d0a86 0x150c02181830716 0xc7c39280110a6e) (w 0x10e13a8a848023 0xa5c2508bfb1249 0x14dc2a18c7a8307 0x31143d18c6f178a)) (q (w 0x20f402188a10306 0x221c40c87bb141a 0x1424576888310fa 0xc5c0088923173e) (w 0x1b1410d83110642 0x1ec40d4401185b6 0x4ec286860b0ec2 0x2bb436982b9128a))))) (q (q (q (q (w 0x1f4c02189f917f2 0x224444787bb10fe 0x9d410d8c2105b6 0x68e3a58aec8307) (w 0x1bb21eec5090086 0x60e3628183118a 0x1bb4447887f17dd 0x2f1c62343e78d8a)) (q (w 0x2fcc49d838b04ba 0xf9c2a185370d8a 0x4ec63b41838306 0x31e422a8c5f0162) (w 0x1d7c4e187b10f16 0xaec44187bb0052 0x10fe10d887d0fa2 0x2bb443e8a0d0dd6))) (q (q (w 0x15242a381830a12 0x1b145f982db07ce 0x23145f586ec8307 0x9d43628bf31246) (w 0xf7616d821b07ba 0x28ec62385370715 0x9bc5f58bc70dda 0x1b145f989231276)) (q (w 0x3dc21f438b87ba 0xaec3768a2b0dd6 0x2bb443e87d1141a 0x60c392838b0a12) (w 0x3cc400801117e6 0xb6c00286c50436 0x1f12002c8c90e32 0x113c508401190fe)))) (q (q (q (w 0x270c3198a9881e7 0x16002896c8307 0x18dc2888513190d 0x22243748aed0da6) (w 0x1b143db87c1141a 0x86c230438b85b6 0xf763b087b105b6 0x184c0fd84410cc5)) (q (w 0x202c288851317ca 0x8b20fdc3210eca 0x4bc21b43e78f76 0x116e0028984886f) (w 0x238a230c83d0aed 0x1b4245445b88b6 0x143603b800e8a0f 0x30ca2a4c1cb0da5))) (q (q (w 0x208c41e8aaf0106 0x20e44888951032 0xb742b4c6130da5 0x15ae60d800e85bb) (w 0x211213dc27b0b55 0x12fc4e4457b84ee 0x1c661698bfc8cbb 0x1bb23aacc051249)) (q (w 0x1b1418b871917e2 0x60e07b81828ebf 0x23ca3c9c4c31809 0xb6463b479f980a) (w 0x7440742d98436 0x15ec4c047a58882 0x146c2ab858e8af7 0x15ee2bd897e8f83)))))) (q (q (q (q (q (w 0x14b23f8c5971021 0x130c56548018602 0xa3c1b4480f822a 0x202c22048c5822a) (w 0x2f4c2bd88c89277 0x1d7e137875e9423 0x1c623b7c76f0aa9 0x9c45424719862e)) (q (w 0x2a6608a858e950b 0x138a3ebc7d71111 0x2f92565c87d0fd2 0x16825e1c5130a22) (w 0x20643f6846f06ea 0x4ec5e18aed1106 0x1b1410d82d70462 0x2f0a16bc7a305b6))) (q (q (w 0x2f163628aed05ba 0x1fb4247837713f9 0x31745e288831046 0x18d431b82d7008a) (w 0x1b1410d86e91562 0xcc24742d7889e 0x6a433282bf084e 0x86c0bd813b02ee)) (q (w 0x11423485068067 0xcc1184177889e 0x197c0be86628067 0x2c409782be82fb) (w 0x10042378045184e 0x663c3821b0032 0x2f9416c817b096d 0x28ac07b8c4882f7)))) (q (q (q (w 0x86c3e88a0d0576 0x31ca16cc2db0d8a 0x14144ed43778d8a 0x1b1457682dd0a06) (w 0x602213c54f0a9a 0x19645b1813b024e 0xafc37486370cb6 0x1edc3a687d1141a)) (q (w 0x86c5b480c50f7a 0x10ea093c3210d8a 0x1f4c1ee81818a02 0x1ba4448888f0f76) (w 0xb740938be50c6e 0x1b4c305861115da 0xa0a093c6c505b6 0x309c39d85030156))) (q (q (w 0xafc061802f0e7a 0x18dc4e187ab0352 0x2fe43748ab10276 0x1fa450689f9045a) (w 0x220c43e87bb0fa2 0xb6c362821b024e 0x5dc01940ab8642 0x24ac4558c5b089e)) (q (w 0x224c41187d310d2 0x1ec43748891111e 0x1d8431b878b0efa 0x144c5e1838b0e8a) (w 0x9d4190821b0876 0x184416e8aed0156 0x1b1416d86d30c16 0x2bb40c0875f063e))))) (q (q (q (q (w 0x22ac16b8c5a8067 0x9d418f875f1256 0x283444187bb0156 0x25fc019843b10fa) (w 0x8c423387ec8067 0x6a43dd813b025e 0x3143b087b10876 0xae415d86110c16)) (q (w 0x1f4c57686d305ba 0x1bb4448888f10fe 0x1b1410d897f0066 0x1c9c54c403385b6) (w 0x2e2055c4f9177e 0x254414884f310e6 0x163c08988fd12c2 0x14042a88bbf0e4e))) (q (q (w 0xadc5768bc509f2 0x49e18f83110a6e 0x14441ee8c370ed5 0x1145fc8c2f0a02) (w 0x86c16d87bb045a 0x12e42a58c2682ef 0xe1c39d8827186e 0x1b1421487a30eca)) (q (w 0xf720c0c8190642 0x18443058be50a9a 0x1140bb81811876 0x27e41168bf90276) (w 0x1f445068043185e 0x221443e87bb10d2 0x86c2b281271106 0x1b9c34d82db0d8a)))) (q (q (q (w 0x6600d801882ef 0x6e19087651275 0x30dc2cf80450e7d 0x6c200801908de) (w 0x1b142aa844f0fda 0x1b9c0fd87a31032 0x20d43b4821b05b6 0x11aa00cc3210e8e)) (q (w 0x1104200801b8972 0x209c00c854b08a2 0x10a40fd87651016 0x1b9c19086c502fa) (w 0x2aa0bec81904ea 0x1d545cf40ab8a6e 0xc7c18b88ab18da 0x154400c817a8303))) (q (q (w 0x9d437385370302 0x5f430986110f76 0x21a443e87d1141a 0x5dc0938883110a) (w 0x34a00cc5650d36 0x1eac0258c190152 0x642a687a317ca 0x1844309860b0156)) (q (w 0x1b142b288ab02fa 0x221c0bb82750d36 0x28343e8888510d2 0x49c44187bb10fa) (w 0xcc4bf843b05b6 0x2954503401989a2 0x2ae362854d1456 0x34e3628427140d))))))) (q (q (q (q (q (q (w 0xaec375813b0305 0x28344fc8bf90572 0x220c43e87bb0fa2 0x159405580d3024f) (w 0x2ae16d86c50436 0x1b14013854d18e5 0x1f1c1238c6881a7 0x154c07d82bb0faa)) (q (w 0x10c1bb86c501ee 0x2bb416d85010436 0x140416c40fb8156 0x1c6407d417795da) (w 0x2ac0bb87e10f6e 0x1b1410d80d3024e 0x1eba055c0ab05b6 0x1e7c49240d3818a))) (q (q (w 0x270a07dc8ab18da 0x1cf407d85530aa2 0x2bb416e85110a26 0x9d421d85370d8a) (w 0x3ee055826f04ba 0x4bc2d083750035 0x136c22888270fda 0x10fc4e187650a96)) (q (w 0x28ac07b86330c6a 0x283415c82bb0dd6 0x220c43e88190fa2 0x1b1410d856501f6) (w 0x9d421d869b05b6 0x25fc00c84d10156 0x284422d857b0066 0x6e09281408033)))) (q (q (q (w 0xce09181c10351 0x2322055c4b1151d 0x19c42ca40f78032 0x84c33d40fb86d6) (w 0x188c08980fa824b 0x2b2207dc71d0dc6 0x1614455867f0b8e 0x84c1b3836b051e)) (q (w 0x23f407d86e10a5a 0xc5c188871d1256 0x22aa07dc983063e 0x49e49588fd118a) (w 0x14b40bbc4490b29 0x22ac1808a17022a 0x2ac18b871d1256 0x5f6225859482f7))) (q (q (w 0xdb40ea830d01ce 0x1ca40c0c115051e 0x5ec4838935116a 0xc4415b80fb0156) (w 0x30ac4c08317063e 0x254207dc0f708b6 0x127c5ff417b8a96 0x153437441839302)) (q (w 0x2f4c0c180fa8383 0x7ee350898081f7 0xf544bd83a712a1 0x1a8c2e385cd0956) (w 0x112c13a89810d42 0x49c141c081002a 0xc4407b845b0e52 0xc5c4958317063e))))) (q (q (q (q (w 0xb5e32085be824f 0x291a093c183024d 0xa0c22d42d98a9a 0x604455428381ee) (w 0xc7c18888fd0506 0x1b3409383070e52 0x3dc22d82b701f6 0x165c4ec40fb8306)) (q (w 0x60600983d2824f 0x11b20c1c71716ed 0xb6c280822d1426 0x39c20980248507) (w 0x8aa1bac4f309ee 0xb5441543778d0e 0xb240e882ce870f 0xb3c0e8830e8717))) (q (q (w 0xf764f287c483a3 0x19da213c4a51519 0xdf41d544298c5e 0x110622583d4887f) (w 0x2a2a234c0b509e9 0x1a2a25bc45109f6 0xe744e244b98f9a 0x177c1eb44db8736)) (q (w 0x8400f862a8a0f 0x155614086a28a9b 0x2a2a2bdc11b0135 0x1284227881f13ce) (w 0x19663f5887c8b43 0x29232dc8170ae9 0x2acc40f46638236 0x19c622784a50092)))) (q (q (q (w 0x2a1a373c1ff107d 0x190463247198d72 0x1d563628af48e9b 0x18023afc31b0489) (w 0xcb412a476b8376 0x156437f477d82ca 0x1e8e10481f48f3f 0x2ada3d5c62f0ddd)) (q (w 0x1bea3dec4010806 0x3241a248178e12 0xc845b640c98692 0xc5461843498d8a) (w 0x18c42cb8748906b 0x20fe17782c68e93 0xbb2141c0490505 0xa0a176c7450fb2))) (q (q (w 0x1444368428388a2 0x231625186a28fb3 0x139418880a70591 0x271629e86c30dda) (w 0x1d922b4c2e90ad1 0x574369463b8c76 0x27962ef86b693b3 0x152c3a949e78e4a)) (q (w 0x1d4e22884a5151a 0x124252881b1519 0x11b43418a869037 0x1efc3dd874f1106) (w 0x12428484af045a 0x28ac3b7474f85c6 0x18cc57d47bf8dda 0x96c1898a9693fb)))))) (q (q (q (q (q (w 0x1d5e09f8756940f 0x1c62508c2e30689 0x1ae4280854b16ea 0x2a360ba8a109427) (w 0x1f1c3a8822b048a 0x96c44888970f76 0x2a5e171831b0432 0xb3a54cc4f90b1d)) (q (w 0x2a1a559c1bb066e 0xb3a57ac7e310fe 0x1af45434b638376 0x2f0e2eb85be96db) (w 0xd125e2c50915d9 0x716170822b038a 0x2fda5e3c337058d 0x140423642e185c2))) (q (q (w 0x1af436a4be188a2 0x129440f4be58a02 0x1fc635d87f097d7 0x274a548c0ff1521) (w 0x48411549d3805a 0xcbc37e41218252 0x1afc36941298e2a 0xa3c08a836497df)) (q (w 0x2fde43f87e297e3 0x2fe60ff82e313c1 0x2ffe03a84c31461 0x304e14780751481) (w 0x19a638186690dfd 0x3c607780f10dd9 0x30662cc859b0e7d 0x308622b85390915)))) (q (q (q (w 0x309e361854b0dd9 0x2a2a615c3350df9 0x30c6284874f0d12 0x122a61bc109010d) (w 0x18e457d4c3b8a96 0x30ee22b8c3a95f7 0xda41b286730e55 0x17ce0f885f286d3)) (q (w 0x11e17580470465 0x28fa339c06504ad 0x1c1c37e4a3f8bae 0x311632686fc987b) (w 0x27e23b5c64f0ed5 0xcbc0c141a38346 0x311e2f086b68307 0x21a624c4d113cd))) (q (q (w 0xc9c59a4c5b80ce 0x2a440434c5d851a 0xb8c36c40878916 0x317e13086a09523) (w 0x272634c0d90171 0x10541f94c6d899e 0x1b0c2a586e898df 0x39c06d82ca98e7)) (q (w 0xdc61b8882898ef 0x15d2414c0e300b9 0x91263cc1070a16 0x165263dc21904b6) (w 0x270a640c44b0e52 0xd1a643ca2b01e2 0x22243a886a30ada 0x159e2b386a28adb))))) (q (q (q (q (w 0x1bf22b6c56d0daa 0x322e3298c898662 0x1f6c3ac4c8d8e16 0xc9616d82e9064a) (w 0x175c3edc1670b7d 0x112c265858a991f 0x17541d38a749923 0x325606a80b89927)) (q (w 0x9222ec45d08bd 0xf4222fc42101ce 0xb7c3ac4c97802a 0xb7e36886d50c22) (w 0xcdc64cc6510e05 0x76c4ef86269937 0xbe401249df8bf6 0x6f430242f785ee))) (q (q (w 0x24845fa891885f3 0x85433b4c9d91e2 0xa43d08158993f 0xf5421f83d68053) (w 0x115c5e78c2682b3 0x1e8605b84f4887f 0xd1a5e7c50915e1 0x182c5824ca197ee)) (q (w 0x328e05b82cc960b 0x27a2652c3ef09e1 0xb543694ca78636 0x10d46354ca98d7e) (w 0x8641ee8ca6886b 0xf76132804905c6 0x1b52635ca97149d 0x9643514ca78a26)))) (q (q (q (w 0x1bb407c848a9957 0x298e29e8a6281f3 0x32b644888231865 0x1ea631c4a118c5) (w 0x9c46184caf852e 0x5bc0a881369863 0x121c5af8b069963 0x32ce2a1844f0a12)) (q (w 0xe52571cae3160d 0x14245834cb586fa 0x32e657586ea996f 0x299a5c1c2191705) (w 0xcbc53d4a678c8e 0x32f619586fc9977 0x2a8265fc2010695 0x240304aa18626))) (q (q (w 0x330e0b0824e9983 0x1b9a662c1330295 0xb6c3694cc797ee 0x151e2a38a469993) (w 0x2762373c2d50dcd 0x2e2523c6bf05b6 0xa241294ccb8016 0xcd41274ccd80ea)) (q (w 0x33462a18ab0999f 0x2b7e171825b15bd 0x2ee2669c5091645 0xf403d4cd5863e) (w 0x336601e807899af 0x1df221bc1c3086d 0x19342e2477d851a 0x2cc63628b3099b7)))))))) (q (q (q (q (q (q (q (w 0xb62513c6c5144d 0x192464742d98d86 0x332635f8cc8991f 0x13fa601c6c71805) (w 0x12ac2aa44ff8d96 0xb7635f82dc8aab 0x1d3a170c26f05c1 0x1b1430f474f84e2)) (q (w 0x2cbe3628b2e8c3f 0xa0a338c25f0ce1 0x1b145ce42838436 0x163728004973b) (w 0x1f3a5f9c6bf17e5 0x89c07b47cf8d7e 0x2c1635d8b0481ef 0x3ea00cc6e50031))) (q (q (w 0xbac19240fb82e6 0x19c610c8670864b 0x3da002c2270009 0x5cc00c40f78dca) (w 0x1d262e587488033 0xc9207dc22701f5 0x1a143fb432585c6 0x337640286d08fef)) (q (w 0x67a66fc0130339 0x7cc37d4ce18026 0x672672c55b19c7 0x33945bb4ce783ca) (w 0xe52674c70f19cb 0x33ae1e983d5082e 0x13e40434ced8756 0x283c3c1880708da)))) (q (q (q (w 0x97c4f487c50f96 0x113c0338049094a 0x194437e40878432 0x181a3e5c3390f07) (w 0x1f3403548078342 0x2b04345839d0736 0xc3a035c44f0942 0x6ec31340e381c6)) (q (w 0x37400980a08c4f 0x30da345c11b023a 0x93a3e6c04904e2 0x107429a4c3782ca) (w 0xc2427b84f101b6 0x33c6207844c99df 0x36c679c4190a69 0x33d667884f709e2))) (q (q (w 0xcdc67bc1b7058d 0x25f267dc00f19f3 0xe8c67d4c9b9936 0xf406d8b8f0172) (w 0x1a3434884f709e2 0x33f624b87110d1e 0x108a67fc3391835 0x1e2680c3b1076e)) (q (w 0x257a681c00f19fe 0x2016402893d0a02 0x24ac4558c310875 0x257e348896d11c6) (w 0x25bc4968c311159 0x249a682c94111ca 0x1b4435e88df1522 0x165c64d891491bf))))) (q (q (q (q (w 0x86457f87eb0626 0x1af42288c0511fa 0x238c495896112be 0x125c032897b0876) (w 0x237c441881910fa 0x1c4467e868f100a 0x326246fc69117a6 0x301447e8aff0622)) (q (w 0x24ac4b0895f0d7a 0x194388869111c6 0x20643478805092e 0x25824afcbd310ee) (w 0x2db6471892b16da 0x1c0c64dc1eb0c01 0xfc420a86511a0f 0xfde249838107ee))) (q (q (w 0x220c1fb895f11bd 0x124c348871116da 0xfde3478bd3100a 0xb1c46fc03d0171) (w 0x8c209830f09e6 0x19440f683f30042 0xe0438886910dea 0x125c53c83f719fa)) (q (w 0x14d24afc68d0926 0x53c2098b6d803e 0x3364004819709e6 0x1a343488d03002a) (w 0x29e435686a90d1e 0x340e2498381092e 0x8c0ed8d0707e5 0x4c007813702a2)))) (q (q (q (w 0x7ac0f28d0300e6 0x257c38181ef0672 0x33d467e838107ae 0x29e435483f719de) (w 0x1a343488493092e 0xe041d543f78d1e 0x33f606d80b892bf 0x1b42681c4f709e2)) (q (w 0x34262278d078cb2 0x2ad2685c25b0f85 0x27241fb4ab58942 0x343620983f29393) (w 0x343e46b822111a9 0xf32688c69111c5 0x29ca689c5df09a2 0x5428383d506fa))) (q (q (w 0x279c2c582a9054e 0x34562ef844b09a2 0x218a68bc16d026d 0x1fa437484e30862) (w 0x295430f4d19941a 0x3a68ecca91a37 0x2d405b802513be 0x6a24efc3ef07da)) (q (w 0x1e8c0a8412d825a 0x7bc2df47a38262 0x32ce2508cb29a3f 0x16fa4e4c4c51391) (w 0x13042494d2182e2 0x1d5452a8ca89a47 0x29ee0b28a7a9a4b 0x16040898b790cf5)))))) (q (q (q (q (q (w 0x2ba635c8ae89a4f 0x92a64ac03d1929 0x15ca125c31f0442 0x19dc21c860915c6) (w 0x4942964ae38cfa 0x84c1b746e18dc2 0x34ae00983ce9a53 0xd12696c5e30cfd)) (q (w 0x1e520fec2e503fa 0x1a2c05142e58f3a 0x34be2f18cde8f3b 0xb32698c1e50cf1) (w 0x14045834d33816a 0x34de32987029a6b 0x27fa69cc07704ad 0x176c2df49ff8bba))) (q (q (w 0x34f61c083f09a77 0x311e1538725188d 0x34fe30281ed0bfd 0x35064cd86b91339) (w 0x350e35c86c312d1 0x350c4d186bd12d5 0x1bbe18d86ee9a87 0x14a6294852b0049)) (q (w 0xcdc16381ed0e05 0x351e06d88de9a8b 0x1a6c6a4c9ab0d3d 0x353624f86571a97) (w 0x1e26a7c1f30b7d 0x3546249849d098e 0x1bf26a9c61d0c01 0x135c00a4d558672)))) (q (q (q (w 0x355e2ec83d1079a 0x32a23c8c7730f21 0x76c11e4d5997ee 0x12ac3514d5b83ba) (w 0x357e13386a09abb 0x35864ce831b1261 0x358e37e81f104ad 0x95a6b2c1d9029d)) (q (w 0x26fa6b3c24f011e 0x128c34f4d6984e6 0x35b60a2800e9ad7 0x35be291851f0049) (w 0x299a563c293158d 0x2d40124d7183de 0xb1c16481b51ae7 0x35de68889809aeb))) (q (q (w 0x259a176c1cd05d9 0x25ea6bcc97509f6 0x28226bdc8c90b9a 0x218a438c4d910e2) (w 0x2492431c6eb1456 0x1ea504c8c304fa 0xcd466782570526 0xbcc17880249afb)) (q (w 0x360632986fc9aff 0x2a7a295c52b16f1 0x274a54fc63915ee 0x8b409080cf0816) (w 0x91c54389cb038a 0x1f1c43f8751048a 0x224444788970f76 0xb8c12d82190dd6))))) (q (q (q (q (w 0x2bde08b859493a7 0x360e13f826d11e5 0x360c45082671139 0x2dde3848b769b07) (w 0x361614b82950029 0x28d61a28a350455 0xd1c54380ff1531 0x2a6617187e51106)) (q (w 0x72464380cb16fd 0x28441a38b95150e 0x1ae43f288831122 0x16644e941c985c6) (w 0x274e35c831b0b5a 0x5d40ad82e50281 0xb8c1a2822b038a 0x13c405a89dc82b7))) (q (q (w 0xbfc17e417589e6 0x23f45ff88aa838b 0x98413c895112da 0xb963508d6b15b2) (w 0x11141d1838f079d 0x51c0a28025001e 0xbbc125891485fb 0x6540a981ef06ca)) (q (w 0xbf440788fd00ca 0x1cc08a8b8100ae 0x92e104801314da 0x23f417ec1651999) (w 0x964125892b04ce 0x33340f78bfa8497 0x232413588fd05ff 0x127c4a8896d0496)))) (q (q (q (w 0x1a7c6b58ad904b2 0xd042ba424b8d42 0x283441e88c51476 0x1ae42a1887d110e) (w 0x28dc51d480f8a12 0x23142a1833f0686 0x1ae4284880f0daa 0x5a4129433f894e)) (q (w 0x27761058678901f 0x1bea51bc3350e05 0xce41274b7f8e6a 0xa1c61b4c8782e2) (w 0xaec27c8c4c9b0f 0xa1c59a4d898f4e 0x362e3cc875c850f 0x2cca6c6c1e50cf5))) (q (q (w 0xc9c1644b339a9e 0x36461d485c49b1f 0x3a6c9c2e3068d 0x364669c86531b22) (w 0x2f0a6cac3ef0bfd 0x8240ca4bc38c8e 0x36660b282569b2f 0x95261ec64b1879)) (q (w 0xaea6cdc075051e 0xb6c6648d9d8fae 0x368619c8d369b3f 0x2eaa6d1c6531aa9) (w 0x5c412b8d910922 0x368e6d186f70de6 0x2fe26d2c501150d 0xc241e84da78c16))))))) (q (q (q (q (q (q (w 0x2ff613e8bfc9b53 0x8f2054c0a917c5 0x19343814be3828e 0x29ae2258a6a9b57) (w 0x25326d6c40f0705 0x36be55b846b08a2 0xdb26d8cb1309e9 0x36d61048db3865a)) (q (w 0xc320bbc72902ed 0x1fa6dbc0210046 0xfb45d34db9807a 0x71c3d74ba7804a) (w 0x248c2848928838f 0x25626ddc9cb0da2 0x1a7c48288b31706 0x14245824dbd8f8a))) (q (q (w 0x3706284896c9b7f 0x253c49c84af1149 0x128425288a89b87 0x228c254893c9b8b) (w 0x25426e1cdc31b8a 0x150c4b64dc5889e 0x26026e4c9851b8f 0x269c4c04dcb8d3e)) (q (w 0x171c6e7cdcb1b9b 0x374e4d3869e9ba3 0x372a6e4cdc912a1 0x371c4a84dd58b8e) (w 0x251c6df89749baf 0x265a6dfc9991326 0x25ea6ecc6b90d76 0x2a7a6edc97d0b2e)))) (q (q (q (w 0x2a7e4be897b0d82 0x26744ab854312e5 0x25bc2a189529bbb 0x256c2a189769bbf) (w 0x26946e54de19346 0x23245de842a9bc7 0x25ea6f2c97b1302 0x2e4c6f3c97d0c72)) (q (w 0x37ae5de86a09bd3 0x2bec4c64ded9302 0x2f043504def932a 0x26526f9c9811be3) (w 0x37aa6fac6b90d82 0x24fa6fbc9810d2e 0x37e63688dc19b82 0x37ee1e183af0925))) (q (q (w 0x37f6487844f1219 0x28405180dd00c1 0x21dc664891481bb 0x380610d8a4a9bff) (w 0x292e5d18a4b1229 0x2e2701c45b123d 0x116c48a4e0581ae 0x32c62ee8cb09c0f)) (q (w 0x26022bcc0090af1 0x38264a88dcb0946 0x38362ab8e0b927e 0x171c2f3867b0e5e) (w 0x3846394867a9c1f 0x22046facdf51345 0xc2401085789c27 0x23aa2bcc00d072a))))) (q (q (q (q (w 0x7cc64d4e158032 0x2204362891e9937 0x37d66ec8df49c2f 0x2fd270cc5c71c15) (w 0x25f447e8afb159a 0x261470dc8c912f6 0x25b270fc5e51c3b 0x2b646b589510aae)) (q (w 0x38862e38981127e 0x3882711cd830d41 0xcdc1998bab1c3e 0xbe41d784f103e6) (w 0x15e418885c70612 0x38960db81368af3 0x36f43e98a4b17cd 0x1a3c4718861162a))) (q (q (w 0xf0c1e2809d0d2e 0x3542ac855d00fe 0x13c405380b91c0a 0xc442e38b131b62) (w 0x326c19c85790012 0x245416d88e29497 0x260c5f3c8770da6 0x389e376888f10fe)) (q (w 0x238a714c8771305 0x44c0124e2b8436 0x260443a8dca9c5b 0x14dc71389849c5f) (w 0x1a5c0a885e31c26 0x36c405c801f0d26 0x2c4c6818a4b0622 0x7bc0f581370012)))) (q (q (q (w 0x7fc4954a4b8af2 0x292e64d8a4a9c27 0xccc2e385dd1bed 0x37ca713ca4b0af2) (w 0x50c0ef4df38bc6 0x389c70e8393004a 0x7940f583110b8e 0xb0405a8333066e)) (q (w 0x292e52585791b62 0x389e49582e311c5 0x38c6447887f0da6 0x38ce43b89850dda) (w 0x326c2bc868f1495 0x84011830a8af3 0x292e125893e8617 0x38d62e383111c39))) (q (q (w 0x386271bcad912d9 0x1d443a4e398926 0x38e47058dcb0aae 0x28562e38981142a) (w 0x381a71cc4ad12d9 0x21dc3694e3b8d22 0x38fe70280a49c7b 0x3362707c6f71c1d)) (q (w 0x38d271fc03d1c7e 0x178c2ef8e0f065a 0xefc33d86f70baa 0x36fa707c1e503e6) (w 0x251c4cf8959089e 0x269434f8dbf934a 0x39061c285c71c6b 0x344448a8b151b3d)))))) (q (q (q (q (q (w 0x1d22721c0a710ee 0x23444ad8221089e 0x25244c6899b120e 0x390e721891f132a) (w 0x2e8c48f86c91329 0x17642f28e429c8b 0xce42ac855d1c82 0x1a62720ce450622)) (q (w 0xebc2e285e7142a 0x344250ac33b0786 0x223c43f89831bfe 0x28544c28e450dda) (w 0x14dc0f781f30622 0xc2427a84f11c82 0x37fe71b8980942b 0x387a702c03b1c09))) (q (q (w 0xcb470fce210bb2 0x171c7078e41142a 0xc2427a84f10622 0x3646658394942b) (w 0xc163718695060a 0x381a665c3310dee 0x7c06c814b047a 0x158424c824d11be)) (q (w 0x381433d85e30e3a 0x248436489969c1f 0x1b1436089189c43 0x36446f4e219c42) (w 0x155c39984990dc6 0x171c707893f1c12 0x7940f983bf075e 0x13c4665833b0786)))) (q (q (q (w 0xc242bc84f5142a 0x19ea707ca150d1a 0x38fc24c4e418e3e 0x6521acc35506b2) (w 0x1a543718d65069a 0xd362e285e706b2 0x1c84371834f0b29 0x1584346834c869f)) (q (w 0x383c1968e41069e 0xf0c1e28a151996 0x7bc0f284f509e2 0xebc184857903e6) (w 0x116c486434d877e 0xd662f28e3a869f 0x241250ac5c71c3d 0x332e3e386a11536))) (q (q (w 0x24ca4dbc9ad136d 0x26de4db890504b6 0xcdc1998a1509e1 0xd361a683090622) (w 0x3a093c155024d 0x383e27a8a15816e 0x13c270fc2730d41 0x21dc6cf4e439626)) (q (w 0x238c58a89151306 0x19ec05386971c8a 0xefc18881e50672 0x36c472186f90dee) (w 0x1a5c6f94e47869a 0xd34347834d0b8e 0x260c34b8e329be7 0x390c29b8df31c8a))))) (q (q (q (q (w 0x37ce723834d0622 0x37ca719c6971c0d 0x98447e4e49865a 0x393634b8e4b91c6) (w 0x7ea727c039001d 0x1c942e389811c9a 0x7cc0f283bf0cf6 0x37ce6f9834d1c92)) (q (w 0x3926484826111dd 0x223c43f869717cd 0x391418889850dda 0x37cc72185371306) (w 0xd34349834d1c8e 0x2dc1c8800e97cf 0xd345f385791b62 0x86c16982ba869b))) (q (q (w 0x265c305899c8af3 0x37ce07b88dc97cf 0x38544674e47921e 0x22f270ac91d1342) (w 0x367a64ec917193a 0x2fd44684d9f8436 0x39364ca8907131a 0x22aa090c12102b5)) (q (w 0xd320adc8fd04da 0x7cc2ff434d9936 0x394e4f5800e9ca3 0x395643f86d11305) (w 0x2542711ce231b7d 0x220c21d8819156e 0x388c4c18dc30da2 0x38433d809d1c52)))) (q (q (q (w 0x794198807f01ca 0x15742ac83390a6a 0x171c27b86f70df2 0x39140058cfd09f2) (w 0x28346f489848df3 0xc4455bc6d110fa 0x2c67e84f69bd3 0xd34711ca730612)) (q (w 0x1cbc1968bae9caf 0x9642f1867b014a 0x2adc4c081fb10ee 0x171429a80e501c2) (w 0x13e418885c70aae 0x39660f281ef03e6 0x38a43688b751309 0x39642b0857d0cf6))) (q (q (w 0x7cc29b84f90622 0x37a272cc98303ca 0x17644c18e291c8a 0x391427c8e590bbe) (w 0xc241c286f91cae 0xf0c53983bf075e 0x1be61a6841d078a 0x146c2ae868d1bc5)) (w 0x1bd3 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1008898684031033397),(3,342311509260779538),(8,3121463),(12,8855247873136459685929),(13,1315105519970877477),(14,224855228514332),(20,2877935291871418138654),(25,163834346430501),(33,93090424327064095132295193),(35,93091900048575592447320089),(49,4300348737957963156470329735561363),(53,166074910855780030900442387515433065832498),(65,948291390012129210737680359449),(67,5192853994419858785923800360198169),(84,27505866598602031528951835),(85,66526158168089),(100,11806208975238511067165),(105,29017651170518961221894171),(110,534854176828936405283429826696),(113,9298023808193998979221),(120,1720444884831445023),(121,12618469214426132832341),(123,1080956278068961333),(124,7748727257969705503761091743334431),(125,76775939702581303783628841),(126,1765464386619236415),(128,34155733437279335126106137),(133,479136349937748310583274662501231697788951),(144,435612607472192712366031549903601534386215),(146,77380144857966262831554733),(147,108203030301612311140818985),(148,1148550412104114359),(150,1342130966495592491),(154,855787295844130979),(164,98967523492005),(172,8560325196877145964680),(173,100065759666233),(174,14056689230934203318292),(186,8670969634721742938284),(187,72846082657525256110481568),(189,117656267776091),(190,9445818456959310561440),(191,92367097372725),(192,8560262136585549848729),(193,1148541614467588279),(209,4612100382032457539620),(217,1071986469458256035),(224,14093884496544365502543),(226,112163139592373),(227,237712598388891330330898079772),(228,126941897095516477280682037),(232,623979815249787191905165213850),(253,16643850296),(254,96718677764131257546375213),(279,1967621538214139726163142689194009),(293,93698429430609013994487893),(317,792320013149539043741066928153),(321,309512516130751096919064748057),(323,1040435979809628329),(363,1085496718383702182),(364,1720444883556851791),(366,1711436585461309485),(367,960756323050554002803826057260),(368,11363487112521276825641),(370,986354845827637301),(374,32946032777861764011687964),(379,112162871140533),(380,1062978718233223331),(382,968374537346687129),(383,968375087236817049),(386,5192923327529446910476584580759707),(387,1135012671898730676),(388,14228742341),(389,1135019818925662394),(402,37781736051816680814714910),(415,38388007003771790749769793),(420,1720444883153936415),(422,8707912662465063198911),(423,76775054641739362137866324),(424,1157531219791372454),(428,1144051210187964602),(436,42208100647479886865194521586801508512),(440,12617996333166656790595),(442,999919526484476058),(443,11363640238757300838436),(445,130567604449554254013169731),(451,37783101291024319775170601),(453,104466155413658),(464,65289927187904617560309896),(493,792319407653467451461401509913),(494,314474552120465857517694918681),(498,49483258355781),(499,15532428756830967447572),(507,631424684523288057319761051863),(518,4132561623149539852316),(531,12544200349122673680409),(532,9445818463007429492847),(533,66527366152233),(538,12618072894360322195535),(539,163834548215851),(541,2039892),(543,38387896219721258527866930),(544,8892375602351109095560),(557,1144037462735388731),(558,218259165700130),(559,130306960498860),(560,15827743316089871400992),(564,990912328102273181),(603,12544222869319833788441),(604,1400686560898859058),(621,3800421131386693599250),(639,104575662488404121520398365),(643,9187564034978769043592),(646,968380584794800279),(658,139103053766828),(660,123709890928812),(661,8892398125847408255189),(662,139103322218668),(663,14093884496542821761055),(675,14093884496543895789647),(676,14020088513046916735013),(678,138554371817629),(682,66526292287513),(691,544988887601881144),(692,14020088513050473570349),(693,873802793664045202),(694,2535603294399629575351016874278968),(695,66498779238544706291056787),(700,94905178138070439944429594),(701,554655172828296330144885407880),(720,240188780772717486579110027289),(725,792320013149539043741067051033),(760,11437553315291949621270),(761,15839617191),(763,115154685819302753841463338),(769,1071986469458493613),(782,139104127639708),(783,1720444882952659003),(785,139104396091548),(786,138554573168874),(787,130857655845051),(797,1751970081485447198),(812,1715938534814793778),(813,12581116359116990382112),(814,127008694321367),(817,554662426678488025538321612936),(820,1148550411768807614),(824,28412966877251568434323481),(825,104465886920727),(837,67707815756651371177451670),(880,633901773564607949992860713153),(883,96718677764131257345040425),(887,14093884489946221781047),(892,5111751598549521262923494930768058),(908,14020097521897586565173),(909,136905171460311),(923,3800475159739217780754),(924,213859441066002),(925,216058464321554),(926,216059135492124),(927,218257487577106),(928,220456510832658),(929,222655534088210),(930,220457182003228),(931,27448164382),(932,302091525688104047968703103017),(933,3121461),(934,132506923622615),(935,37782510914149167374155801),(936,3547457),(937,314464578630037007611051024409),(938,1720444884026400827),(939,22972025781609006702493714),(940,213310356422684),(941,77380144848956864553558189),(942,217708402933788),(943,93696436785893249061896230),(944,222656205258780),(945,129660910084843282132140099),(946,26105987102),(947,77378373754336014710841499),(948,26575749150),(949,129758144553147),(950,12617996333166656397331),(951,3542202753600629358622),(953,3219733),(954,3252501),(957,51509329317028790663685394410724589586),(958,106115154387094),(959,2547993),(960,3449113),(961,140754603040958),(962,3186971),(963,3219739),(966,66526963753016),(967,2877980324018797117464),(968,2367765),(969,1013431976378949785),(971,3219749),(972,3252517),(974,554662426678488032685147209864),(975,1153061707440677054),(976,990912328102273171),(977,589317796381210907221628854435),(978,3542139696608105037852),(979,1711436584052072507),(980,3186987),(981,1720506457818644542),(983,29017651170518961221894172),(988,3416373),(989,3449141),(990,12544182334724164427853),(991,945824577910241243532381110302),(992,77380587521267891393192096),(993,93694149362606511313272854),(995,3449143),(996,2941239),(997,140754603040951),(998,693275741697948407379888644118),(999,114859537981652103437107245),(1000,3383611),(1001,3416379),(1003,3121467),(1004,14020088513050138288205),(1005,130857454854313),(1006,2877980340513350795294),(1007,1139516821147672730),(1011,15975173135897138233376),(1012,3383643),(1013,1860053722890649650),(1014,1896082519909613618),(1016,15385147566257972330546),(1017,3318085),(1019,841829151022691322067925131317),(1020,111613786210450),(1021,130857723322411),(1023,3187019),(1024,1139534415615500477),(1025,864790095776915544),(1026,1008926177526521949),(1027,130857655943211),(1028,3416411),(1031,1040432681274646678),(1032,1878068121400131634),(1033,309521886043776931834188234772),(1035,1148557009174143198),(1036,3449173),(1037,227807264501303328064137478169),(1039,103366625961301253300871193),(1041,3449175),(1042,11474167581912007639088),(1044,851279295821291666),(1045,34155954726159423440871465),(1046,96717644530287597978984473),(1049,9298240007917838893258),(1050,96717644530287048760139807),(1054,3514721),(1055,869299194237984938),(1056,8781708647608557986005),(1057,136901613240344),(1058,66528037240873),(1059,3023207),(1061,3449191),(1062,1148557009375576286),(1064,3121515),(1065,3416427),(1066,3481963),(1071,3187055),(1072,1117015867252736089),(1073,945824577910313309923585802270),(1074,123156108107928),(1076,3481969),(1077,130857387630758),(1078,1711466822836650043),(1079,1008923974476701785),(1080,14020363234275937181756),(1081,968378385838825619),(1082,123155503849561),(1083,131957099831405),(1084,136347026006057),(1085,7969952820926124441736),(1087,3416445),(1088,139650460000379),(1093,38388006954229444257472567),(1094,1157557611157856458),(1107,29319587364915352709799961),(1122,66526292647992),(1135,102265051635863),(1160,119859250716795),(1181,1747449437414342732),(1199,126458200154311),(1234,1117015867253227609),(1235,123159664599129),(1236,131956831363177),(1237,136355549855849),(1238,864790092622274615),(1239,864791196093849657),(1240,8855473099851233566804),(1241,6715371514092491055158),(1242,7084369471803746623542),(1243,9150449851756030926901),(1244,8855473082259047522356),(1245,66528037625944),(1246,9150593984538440835128),(1247,66528037625912),(1248,8855301913036406325303),(1249,26307313694),(1250,7748737179928536761279703933476946),(1251,1067474072664383642),(1252,9408961005855516115159),(1253,14020088513050138124341),(1254,1720444884026351671),(1255,1148524020402397338),(1256,3383607),(1257,314474552710824718271183757351),(1258,1062978719374139562),(1259,103366643761215),(1260,309521886043610281603397730324),(1261,351322555329789980),(1262,8892402629997261095081),(1263,71637525768281353465708699),(1264,309521886228302930912586727472),(1265,3137877),(1266,1153058409979510968),(1267,1121528812863496376),(1268,93694961032856553415655449),(1269,999920078253678739),(1270,140203706269883),(1271,1148554810352320734),(1272,1085496718316355754),(1273,1121523314097201315),(1274,1071985917487964323),(1275,3383655),(1276,11363757331797856657444),(1277,118211795796118),(1278,1720444884228071486),(1279,127008022798502),(1280,314473646274547786197221392422),(1281,314473646016410479799841710150),(1282,127008023158934),(1283,11806208973589176557600),(1284,7896071247043240837177),(1285,1148538315932745878),(1286,3383679),(1287,3416405),(1288,96718677547956825762471984),(1289,314474552268048828302413512757),(1290,986394983572717723),(1291,139101912703165),(1292,1013431976647631002),(1293,1148524020133961878),(1294,8438017250200515007395096481423410),(1295,1153061708514517182),(1296,1391679361644118066),(1297,77380144655278989221634208),(1298,14093884496544566853711),(1299,1720444882952609847),(1300,819754099503210584),(1301,1720444884831821886),(1302,2629943),(1303,13208440772759499882534),(1304,1013430327178879126),(1305,3383639),(1306,160950945671164982053787009060),(1307,1148548761762881719),(1308,12617996333166656921670),(1309,14093884496543493054526),(1310,1148521271623344282),(1311,1085498367583641769),(1312,869297544769233046),(1313,3121493),(1314,1391681012522254396),(1315,37782916625420250870333460),(1316,986392784549527699),(1317,93699573254856667607015528),(1318,232760535926521445027263594516),(1319,14093884496543291547703),(1320,115457101795684295102701623),(1321,1148554810352296158),(1322,3137917),(1323,130857454854183),(1324,14093884488297558319159),(1325,130857386434599),(1326,8560118012049813168264),(1327,66526359593015),(1328,1153054011597586640),(1329,14093884482799194873911),(1330,66526359593013),(1331,140203907670182),(1332,968391031161823382),(1333,9445818456959444320409),(1334,68010047216050380687458440),(1335,1153061707239137463),(1336,9445818460808339390640),(1337,121510263562434),(1338,132506722296006),(1339,140754603073758),(1340,17181958366),(1341,106115624263849),(1342,130857454854307),(1343,132506722295971),(1344,70126220762173494508462216),(1345,96718234826099056934559785),(1346,93090424349585941761245209),(1347,14020088513049064382517),(1348,14563614824),(1349,102762273749971679968665625),(1350,6490680577825688097965428208623653),(1351,66526359494681),(1352,14020088505352482988085),(1353,130857387475113),(1354,11363739320698083385380),(1355,115759333264081156944863273),(1356,571716916287133607412077311224781967130677),(1357,11437260579666835972118),(1358,767549120891854861372280422425),(1359,8634112124236333826086),(1360,11437274092115052650518),(1361,115459500160690985425125470),(1362,14093884496544365551703),(1363,14130498728526183071776),(1364,8634076146023561445530),(1365,8634076146574323974338),(1366,1044962120432017571),(1367,12544200349672563974164),(1368,1720444884228071518),(1369,140203504656538),(1370,106389051208818866363474000),(1371,628944270603485926392748277822),(1372,111225344864161882050142249),(1373,106389051217826615440973849),(1374,972891881875767367),(1375,66526963572761),(1376,302086991736597595949030228018),(1377,2810167),(1378,66526158266393),(1379,65289927183393321821347976),(1380,544992735221162009),(1381,115154685747236362636640330),(1382,3137895),(1383,3137847),(1384,14130485214428430483494),(1385,108202919607636519910039593),(1386,106389051217826615239647257),(1387,544997684231807061),(1388,66527433597013),(1389,968391031162069145),(1390,140754602672239),(1391,11363757335096324431908),(1392,13208377722364784074822),(1393,348489191548201950221914901586512551051352),(1394,309521885637935054162676383776),(1395,1715941285204705374),(1396,4686036005156035477596),(1397,1724947384947671100),(1398,1711436584052023349),(1399,8634076146023561388179),(1400,1711436585461702748),(1401,1148557008100139191),(1402,11843372712351337291829),(1403,633893310309008307953239031960),(1404,8523395679381676802200),(1405,1720444883825385534),(1406,8634076146023561093267),(1407,309521885453336992541498056726),(1408,127008492937429),(1409,1153061708111864030),(1410,309519165923766793322745184324),(1411,1711437685778645084),(1412,14093884498193632993367),(1413,65289890294415920855195784),(1414,11363464597822077575204),(1415,2877935286372853276690),(1416,631425591512845717163984273595),(1417,15705137349),(1418,102266795630643),(1419,9445881516150992011433),(1420,140754603065531),(1421,140754603090107),(1422,93694149362606511313272870),(1423,11437274092114985426982),(1424,8633941019887496151101),(1425,12544222869869724082244),(1426,7969930296329575407781),(1427,14093884496542821703711),(1428,126941823295046977894154269),(1429,1040435979809480854),(1430,128657491206267),(1431,14094177263506634424379),(1432,11585127268431583174682),(1433,8560329687830308921510),(1434,1040435979876753577),(1435,9445818464106941522096),(1436,8892402627797767954608),(1437,981901272838471763),(1438,77379517465980483096936600),(1439,1148548761561784510),(1440,71637414930178279128506504),(1441,9445602264933327044669),(1442,118761685803158),(1443,1058450378654703779),(1444,14093884496544164274270),(1445,1153058409375523000),(1446,1153058408234418345),(1447,4705989501786187262407964290752648),(1448,1711436585126076507),(1449,6789163015433339715732),(1450,12080996517),(1451,116560313409685),(1452,129205368488123),(1453,1711437685778645052),(1454,1724947384343814236),(1455,3121495),(1456,9445818464106941358256),(1457,129205368479898),(1458,14020088513050474012732),(1459,1711436585461702716),(1460,11363613216609780801565),(1461,93091900048575593386844185),(1462,9298167940976408625325),(1463,14093884496543492792351),(1464,15532428756830967447588),(1465,14020088513049064284189),(1466,1715941285204574270),(1467,1148557008301646014),(1468,132507057873052),(1469,963886874597425235),(1470,1860056472676556894),(1471,631425591512845717163984273600),(1472,7969822195093433688212),(1473,11437373172956055117849),(1474,8560262142083242205337),(1475,77378373745326615895974041),(1476,65289890294415921459232921),(1477,7969822195093433688214),(1478,9298082356639026282652),(1479,76170591772478738653487284),(1480,96717644530288698228908057),(1481,1720444885033402430),(1482,14020097521898660306997),(1483,544988887064780853),(1484,25390246315180194898550802),(1485,896305464849564173465694257226),(1486,115461271264294843655635003),(1487,864791192536604731),(1488,106389051217826614904102937),(1489,128655343722619),(1490,132507124949190),(1491,8892402629446632571036),(1492,8892402629444485013660),(1493,130857387475107),(1494,16040362147),(1495,819747501359702073),(1496,4169401054355387564060),(1497,1071985916682657955),(1498,96718677547955176495046704),(1499,9150593986731625611357),(1500,11437260581316170539046),(1501,1144037465285902431),(1502,819754099503210553),(1503,105561639608379),(1504,864790095776915513),(1505,1148550411634155686),(1506,14020088499304699224117),(1507,140200350539946),(1508,123159933796447),(1509,116556353511513),(1510,22971951954095916701679640),(1511,14020088508102268952661),(1512,986394981894955163),(1513,2039932),(1514,1139541013624791229),(1515,155585324793874),(1516,15385134050509878419509),(1517,117654254461013),(1518,123159665344601),(1519,7768464964888094933078487689764914),(1520,12544348970109601751060),(1521,6936804533563641110676),(1522,1711436583985127484),(1523,9372026982006338330733),(1524,98966449619093),(1525,103366625956796554161872921),(1526,77682819034727140338393290),(1527,1711436585125773371),(1528,68009198652322638539915417),(1529,38388006895682099480059957),(1530,108203546810446375008264233),(1531,3121473),(1532,2535603291982257610035910807035945),(1533,968378385838825625),(1534,96718530190178667869995049),(1535,1013430327111508121),(1536,15385134050510482464818),(1537,1878059874593038386),(1538,999917878961954969),(1539,999917329071923353),(1540,119855291048031),(1541,66527433334825),(1542,213860716535842),(1543,12175328514744127152194),(1544,2072696),(1545,968380035307593881),(1546,1015928),(1547,66526963736632),(1548,218259971137554),(1549,104465954168995),(1550,1085496718383702214),(1551,3800475178432660226066),(1552,12618009845614873600022),(1553,164382088986652),(1554,2072660),(1555,1720444882751512638),(1556,14020088499305101877301),(1557,1153061708312830135),(1558,1787953244006555682),(1559,11363577187812761837597),(1560,102763306790157804699557913),(1561,12617996333166656921622),(1562,130857387475127),(1563,104465954169001),(1564,9187523502032366895240),(1565,12618144953603694714902),(1566,140204713058494),(1567,131957099847791),(1568,8486367034861421453376),(1569,105557210390581),(1570,1153061708111863998),(1571,1121528812863496361),(1572,1121528813467476152),(1573,136345952100408),(1574,122060556427291),(1575,118210855977106),(1576,1745016),(1577,127008022913177),(1578,1866199587280140699289012062797844),(1579,9371810780636921716795),(1580,1144031961552691283),(1581,693273021577830176428665282580),(1582,1040437629345521833),(1583,66527433252917),(1584,8855491120847215517792),(1585,12618144956902162472982),(1586,132507124949207),(1587,12544200349672429494291),(1588,103916332343442),(1589,314474553411778475074009866281),(1590,7859033635463355334792),(1591,130307833028802),(1592,1058466322579734674),(1593,1720444884026613847),(1594,1121518367435841689),(1595,995399983804268701),(1596,106389051217824416216391709),(1597,11437274093764252966950),(1598,4259921471595942828635844380384738256078733336),(1599,2804103279580172009500),(1600,8892344074404938391712),(1601,1040449724778561682),(1602,309514329740872988889262284853),(1603,140203236196535),(1604,140754603065537),(1605,140754603008193),(1606,140204712976577),(1607,16175128745),(1608,9445818456959444811989),(1609,16175128791),(1610,102265387180183),(1611,8560226107788530876568),(1612,140203504943294),(1613,15839617215),(1614,7261731582377901772452075353735226),(1615,77380144857966264442167465),(1616,14056711752231344865312),(1617,986391685037899923),(1618,1058467972988494019),(1619,14020088513048594579485),(1620,1711436585125814331),(1621,12416131160),(1622,14130629347210840154134),(1623,9187442420744721719442),(1624,70428452212571902638899363),(1625,38388006945224995593953350),(1626,116561924382917),(1627,14020097521898660569173),(1628,38388007008282537538076732),(1629,1148524020133863590),(1630,1153061708312879291),(1631,6491123774564741343056225133461536),(1632,954862087989067925),(1633,855785096552456355),(1634,94569476980901),(1635,115154353575221052337217577),(1636,1711436585125765173),(1637,1042420473194189549754036690966),(1638,968374537346662553),(1639,1148520721666203814),(1640,14093884491596361900119),(1641,12544348973408069525572),(1642,11437553315291949621286),(1643,117658147291287),(1644,100065961246871),(1645,1148547113099509926),(1646,114855996598637757629038689),(1647,8560118009301034123417),(1648,8560118009301034107033),(1649,140754602934463),(1650,140754602959063),(1651,8560149538896472227976),(1652,140204444491991),(1653,8560262144282265665672),(1654,70126184012817580011569288),(1655,9298167941526634266821),(1656,131956429430987),(1657,9298167940976408666268),(1658,76171182081805395611517137),(1659,104466222637219),(1660,140200350539939),(1661,1148524570225369234),(1662,121508518387858),(1663,140200082071715),(1664,8707854107422429339785),(1665,999919527357005970),(1666,6896588785367307401765100371026022),(1667,37783433354953788840624178),(1668,309521886043781438182729097266),(1669,93694149362605961423241238),(1670,128657693171906),(1671,837769598329061427),(1672,2039860),(1673,9187564039926571385028),(1674,77380440019376194692219073),(1675,127005002858659),(1676,562167574122554729435578695285163590041630),(1677,1715941283325288507),(1678,4686036004055584088123),(1679,130857454854335),(1680,130857454854327),(1681,1121520017173307590),(1682,4686036005156035239995),(1683,5192893617573520432040601749684385),(1684,77380144655277889710039200),(1685,7969930297429825233049),(1686,9445818463005818880169),(1687,8892159402627806052505),(1688,8892402629997261095103),(1689,986391685037899933),(1690,14020097521898660520021),(1691,140203236507838),(1692,968378385771577491),(1693,1121527164602491046),(1694,119860459299015),(1695,15839617226),(1696,1144052859924340848),(1697,139654889947259),(1698,140202632249531),(1699,121508518387863),(1700,1117024664419246168),(1701,131956831363160),(1702,126458400809073),(1703,127558852534438),(1704,999917328065282194),(1705,1139541563380416668),(1706,140754603065527),(1707,9187518994583777738920),(1708,1445724207110955067),(1709,1067454278904684692),(1710,66526292410393),(1711,66527433334839),(1712,9372026958915654115383),(1713,1153061705091571862),(1714,103915929772194),(1715,855784545655726233),(1716,544997684231544885),(1717,66527433515093),(1718,873797844854939794),(1719,121510733455532),(1720,140203907670207),(1721,986400481130938523),(1722,8670956115124821655739),(1723,983092),(1724,9150593986731289845845),(1725,126455112474729),(1726,77076917049169904550592658),(1727,112163139592379),(1728,140754603008190),(1729,864791194214801465),(1730,136901614297225),(1731,104465887043753),(1732,517281374421898209943651869679310793564210),(1733,161083554103324),(1734,9445818464107209818303),(1735,869298094726373530),(1736,77077544364573049471942818),(1737,96718677547956825762471968),(1738,1071986469458632899),(1739,7121271967703197057160),(1740,104465886945430),(1741,7932969250889076621465),(1742,115154685603103580226994202),(1743,37783433354933995416494106),(1744,140203236507831),(1745,1148544913539522743),(1746,114852565098897387008041013),(1747,2535603291982257605532311179665449),(1748,8560244127685068505224),(1749,1148547113099706558),(1750,941365035351441603),(1751,102766738411480520912969796),(1752,1053963273782206618),(1753,9445602261634725052576),(1754,9445602261634724995232),(1755,1135019818724311220),(1756,117659959255191),(1757,940902137525071675266087878709),(1758,8438096478062827093808221495214133),(1759,5111781310923889757479282345443396),(1760,123159530414173),(1761,1008923978503487577),(1762,14361993299),(1763,123153825914967),(1764,139653010866271),(1765,16643850328),(1766,136354475982937),(1767,136354475982952),(1768,136355080044758),(1769,123159664599144),(1770,16644907096),(1771,123159664648287),(1772,139653681225851),(1773,15705358435),(1774,9372026976514685665375),(1775,8486511197879192567903),(1776,9372081019710214209631),(1777,1117015867253227624),(1778,1117019163640365224),(1779,128658296529007),(1780,77078356057358134557704296),(1781,819754099503210600),(1782,1116992775226982504),(1783,115461713986179000964186174),(1784,864790095776915560),(1785,72543445194081598597414971),(1786,139654890078331),(1787,1117009817791430760),(1788,14020534418892412371052),(1789,128108004565189),(1790,963886880972759098),(1791,136354475081813),(1792,94905289075240060961857562),(1793,76776087713450685401202812),(1794,12483518613),(1795,1144037463138140328),(1796,136353803993173),(1797,136353804877928),(1798,9150598493086341038184),(1799,8117553791814291906722),(1800,72846562344933714600403120),(1801,105560699969577),(1802,76775940211555689762717816),(1803,1144052856300494971),(1804,136355079962836),(1805,70730646769477212795895870),(1806,76775423657683429792481342),(1807,66527433334837),(1808,139653681725563),(1809,8191349784655441731770),(1810,102815478612131),(1811,105565196886077),(1812,138554573144173),(1813,12080078899),(1814,1013422079297814689),(1815,136354475475048),(1816,14131070750554407780460),(1817,1144037464950128808),(1818,5111781310923889757479282345312324),(1819,123153423335509),(1820,123153423212629),(1821,1144051209583673512),(1822,14020606488581078204476),(1823,534846318811117921241675260040),(1824,76473450493255290950525104),(1825,1053964373361123525),(1826,138554170097787),(1827,72543445221109796183203926),(1828,9371765743541136859193),(1829,100067638714425),(1830,7261726630617744612908877915062376),(1831,106663500767381),(1832,129758144315583),(1833,8191345281054606319778),(1834,1878139591266762844),(1836,104502195547407317307123937545441237868816751279759907826670043258)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38ba72bc6dd0cf5 0x1584196811b158e 0x260417288e29c5f 0xcec50b81df028e) (w 0x24fc0f281eb1c5e 0x7942e28e570bce 0x14942e381f303de 0x171c6f485270a36)) (q (w 0x33f437c84f70d1a 0x29cc00583c3078a 0x107418483af077e 0x38a472a433b869a) (w 0x1be601f800e8a4f 0xcea67ec1f31b19 0x24aa19dc34d08ee 0x23426c6c9150f4e))) (q (q (w 0x10ae4c6899f0856 0x37a616d82d511b1 0x388a717c86d1229 0x3942711c34d08ee) (w 0xcec1a68e2309d2 0x23ac04388b28677 0x388e4a38959120a 0x394625884a31149)) (q (w 0x164a72ac137001d 0x236a1a9c35306aa 0xd56486894b01ee 0x395e0f781f30b89) (w 0x22da72dc51d0049 0x397646988ef0086 0x257272fcb09121d 0x18c45fc4e479c8e)))) (q (q (q (w 0xd32730c6bb0c16 0x15742494e6394e6 0x1aec0338afe9ccb 0xd3423b8e6295ff) (w 0x241c5c188b49cc7 0x338a733c95b11da 0x223c6f74ce38aba 0x37be4c28527156e)) (q (w 0x326c72ccdf51cb1 0xd3420e83c50786 0x398c1be83bf066e 0x124c7054e698676) (w 0xdf41e185c71cd2 0xccc70e4e699cc6 0x175419b85c70622 0x181270ec33b0bc6))) (q (q (w 0x149470e8e6b836a 0xdfc19d834d1cd2 0x392c3504e1d9cc6 0x387423b834c9cd3) (w 0x396619b8e589c3b 0x39b62e38e651c15 0x292e44887c71495 0x30fc6fa89850dd6)) (q (w 0x79408b81df029a 0xc4439689850b26 0xd5c0514e6f9302 0xd5e11e81df00be) (w 0x284738cbaf0d41 0xd4c34c83570476 0xccc249807f1cde 0xb14006800b0bba))))) (q (q (q (q (w 0x39b44c084f70582 0x39b46fa8def0b8e 0x3964677851d004a 0xdfc27c83111c52) (w 0xf0c1df8e1d06fa 0x398c1a6841d078a 0x13ac16642c18676 0x149417d81eb0926)) (q (w 0x171c160851b1bc6 0xf0c731837d0676 0x398c64d8391069a 0x7ac0f281de8583) (w 0x107423b839486a7 0x149c4248e4c86af 0x26146fa8e29156e 0xcdc34683110666))) (q (q (w 0x171c2ef85e50bb2 0x326c160834d09f2 0x18e44c842c18676 0x18cc4c3433b9312) (w 0x24aa19dc33b0c6a 0x245447e834d8626 0x2ade6b589508a4b 0x1a5c7054def927e)) (q (w 0x39662ac8dce9c3b 0x2344483826b0855 0x145c539442b933e 0x1564389858b1cc7) (w 0x39be106867a9cdb 0x39b41d78e651ba1 0x29ca6e8c3c3077e 0xc5c49a4e738a42)))) (q (q (q (w 0x37447194e75923e 0x245273bccef0bc6 0x398c7214bbf977e 0x18e44e64e779cee) (w 0x247c4c68995120e 0xf0c1df858a9cf3 0x26b44db88d49cf7 0x22cc2578946935b)) (q (w 0x260273ec87512ea 0x292c5514e7f9ce2 0x237c24c85609497 0xe5418484f50042) (w 0x21cc2b54e8194e6 0x178c7198e809d07 0x39dc6e883c3075e 0x3a060b882569c67))) (q (q (w 0x2f02742c2590d41 0x3a1e0fd8259047a 0x3a1412a430b8616 0x1ca4106867b03e2) (w 0x3814004814b0616 0x8c01080b911be 0x398c589839509ea 0x7ec34b8bc08617)) (q (w 0x95446f8db09d13 0x4940f886a104b2 0x1ca46408113004a 0x398c18583931d12) (w 0x45452542559302 0x39fc6f582591616 0x26147108df703f6 0xefc2f182551302)))))) (q (q (q (q (q (w 0x38cc2ab83c3078a 0xb042e38e770a6e 0x1a4c18442559ba2 0x237c24c430b89e2) (w 0x178c34a8e069497 0x23f2719c2551ba2 0x39de3e989151662 0x1bc4728831f11e9)) (q (w 0x21244478c9d0d4a 0x32767108bbd1cee 0x2474482831f1c45 0x9443178985193a) (w 0x1a54168835b1c82 0x1b8c182811506be 0x38cc38e85570b2a 0x8427a88df014e))) (q (q (w 0x178c34983950612 0x14dc1e183bf0baa 0x171c12a8e730616 0x343a12acdd10582) (w 0x359c08e4305962a 0x2e9a185c0e903d2 0x11f4183830b035e 0x180418484ef0d2e)) (q (w 0x4a433486fd111a 0xf0c1df8e6d0c86 0x2452185c2c104aa 0x6cc007435b8d7e) (w 0x281c66587e48367 0x24cc475831304c6 0x37ac48e88cf120a 0x3fc08e80a100ca)))) (q (q (q (w 0xfc0d9488d855e 0x2c2c074807d174e 0x11f418382af111a 0x19a418484ef0d2e) (w 0xf1432185c70bfe 0x39941df8e6d0bc6 0xb0412a83c3075e 0x1c5473741b38616)) (q (w 0x190c1df81b30617 0x13a430141b384aa 0x22341608668911b 0x6cc3218a731ade) (w 0x381427a41b384aa 0x24a470b8aa48cd3 0x3a2446c937124a 0x1cbc05984f30b06))) (q (q (w 0x7840d7867b004a 0x1a5c23e8307001e 0x18041f683090372 0x9541df86450bfe) (w 0x180233dc3570366 0x4947164aa58372 0xafa092c7291902 0x49422d4c9d85b6)) (q (w 0x11cc34b83bf122a 0x17fc1f683090bc6 0x191433d81b304aa 0x23c2092c35704aa) (w 0x34fa0d9c90b0636 0x49412a86930612 0x95612c81fa824b 0x396233dcdc11305))))) (q (q (q (q (w 0xebc1e184f11cca 0x332e2e38a730612 0x24fa687cdff127d 0x37a448a4d679ca2) (w 0x37fe66488e09ba3 0x124a711c9b711c5 0x2845d74e2d8aae 0x3a044c081fb04b2)) (q (w 0x8427a866911be 0x3a719c3950612 0xf40f6801f1962 0x5c474085c511be) (w 0x38cc34b8db11bee 0xf0c2f382c10b8e 0x32c609283af078a 0x335a6fbc6531525))) (q (q (w 0x59412782570526 0x3906152811a9c67 0x218463680a101aa 0xf147198db91b96) (w 0x11cc6d885590aba 0x171c6658e4308fa 0x39a44c04ccb86ae 0xd8c46f82511ca3)) (q (w 0x39ec2c6872d01aa 0xefc18486971b9e 0x37ec27884f30786 0xd8e66583570b8e) (w 0x13d446f84991bc5 0xc241d780210786 0x332e1ab85c7072a 0x38fa6e7c2551d05)))) (q (q (q (w 0x237c06a8dcf04aa 0xebc6e58dcd13f6 0x332c2398db1078a 0x39424fdc3570b8e) (w 0x13d470c86971c66 0xd8c4fd85571626 0xb042e383571962 0x357c4954363824a)) (q (w 0x1802658c8fd13f7 0x23a2665c651035e 0x2826e7c91b15da 0x1a7a71fcc6d1c82) (w 0x50c09b4e418b8e 0x3966552800e9ca3 0x23f447182610459 0x39be66580249cdb))) (q (q (w 0x23fa73bc9ad0d41 0x246a73dc917144e 0x39ec31a8903144e 0x24544e688fc9cf7) (w 0x2834741c9851cff 0x98413c889c9d13 0x18040f485c49d17 0x3a361b183af0c9e)) (q (w 0x2d54742ce850329 0x392a747c1e903c2 0x7c43508259049e 0xc2434b8e8f0c02) (w 0x179c1e289811a7e 0xd8c16085c71d1a 0x14244b74125824a 0x3a364d2869e86c7))))))) (q (q (q (q (q (q (w 0x382a747c6711165 0xc2401084f51496 0xf0c1d78693072a 0x4960928e730b8e) (w 0x248a525cb9d1229 0x2eac0074b9d8626 0x1b26364897c9757 0x23d2709ce131191)) (q (w 0xc4c4814b9d973a 0x142449c4e739262 0x43c04e4e91929e 0x3a565e88e6e9d27) (w 0x39ba3b3c0d90ecd 0x1afc64e4e978166 0x3a660d482be993b 0x25644a384a51165))) (q (q (w 0x3d40584d679ace 0x7c472a4e9b8572 0x31044984e558c02 0x3a760dc81369883) (w 0x77a74fc1b91ca9 0x397c4894ea1840a 0x22364468755123e 0x252a72fce7b0dd1)) (q (w 0xc6c4854c5998b2 0x245c18b892c9cf7 0x244c284890c9d47 0x315c4904ea5923e) (w 0x38546b58e4698af 0xf40074e1586aa 0x34420181c69c8f 0x2bc431986610cbe)))) (q (q (q (w 0x23a2068c60b16ca 0x13ca0e3c91b01ee 0x163424d811311be 0xefc1d783c30aae) (w 0x197e12c823c8807 0x3a9e127808b04ad 0x2b367268acd1cf1 0x1b1430f8c410dd1)) (q (w 0x39362ab84f09883 0x235c73cc2770d41 0x24c2754c45b117a 0x2c84305891b0f4e) (w 0x242a755c6d50da2 0x1b546f488d7150e 0x2c7e0aa8b1e9d5b 0x248446b87191215))) (q (q (w 0x3abe44086d51bd2 0x3ac63d38a550ea9 0x1e7a68dcd1b0f4d 0xd8c4c6479f8e1e) (w 0x266c284897286c7 0x3a46748895a9d67 0x19821b1c3631281 0x14244c14eb590ce)) (q (w 0x19ee3cf867a9d6f 0x220c40c8b2312a1 0x25b44c186bf1d5a 0x19ec3488915127e) (w 0xaa408c467b8f3e 0x36dc0f3836706d6 0x19ec38886910dfa 0xebc01083c31cca))))) (q (q (q (q (w 0x4943cf8385072a 0xe1c47e467b8582 0x1e9a6dbc8c91256 0x3ae658f80118022) (w 0x19ee092868f0cf5 0x19ee33d868d0249 0x3aee35a829715ed 0x234c49b83871211)) (q (w 0xe1e490898f133a 0x242c48c86351b4d 0x245c490891b11ae 0x2c4c3344ebd917a) (w 0x236441588d49d7f 0x37a447488e51172 0xe1e1c38ebd01ee 0x9a418f8ad11399))) (q (q (w 0x226c46a81550c6a 0x3dc47488e51172 0x2b4634881249173 0x3af612888df09e9) (w 0xe1c5664ec19d76 0x39142e38ec1130a 0x29cc33d82c11a7e 0xe540108309077e)) (q (w 0x17642f285df0786 0x3af21c3cad1024a 0x22e448a4acd8522 0x2b3445cc985060a) (w 0xe1c3938595022a 0xefc539867b0582 0xf0c1ca80210612 0x4942ec85e50bbe)))) (q (q (q (w 0x17945688e0715a2 0x93a1c3c67b024a 0x2b3675d867b82e2 0x2454568c0f711c5) (w 0x1a3c1c34ebb930a 0x496092868d024a 0x2e9a1c3c2f9001d 0x57c7124ba78c86)) (q (w 0x179c00781451d7b 0x3b0609283090f42 0x24aa761c16b1c49 0x302e4c088c91816) (w 0x3c0db82c705de 0x1e842e38ec10bc6 0x3b0609282c10612 0x6dc7128239058d))) (q (q (w 0xc243d0800f02da 0x8e676081250582 0x18c40ff85271d69 0x24ac4be8dc10d76) (w 0x25ec4c1897f1192 0x1a4411c4eb59c52 0xc6c495423994e6 0x386a760c8fd14e7)) (q (w 0x386e47e892b0636 0xb3a11cc6970471 0xb8c5b24ec5837a 0x24b418d88fe9d8f) (w 0x35866b089029d93 0x1bf2765c21911f9 0x17dc5b24ecd975a 0x2b9a2fbc6bb0c16)))))) (q (q (q (q (q (w 0x6c409b4b658676 0x3b460b68e249d9f 0x17743d08151001e 0x8e41ca83090046) (w 0x5b47674ed3824a 0x940d882c703b2 0x3c6d880b50726 0xb047698db1016e)) (q (w 0x3b3e092876b024a 0x13c427984111ae5 0x35ce5898e0e8823 0x9540ca4ed3824a) (w 0xe4c01281430406 0x36c40af80b51c16 0x241474789589dab 0x388c04e86a1128e))) (q (q (w 0x3b52747cdb911c6 0xf0c1e283af1cca 0x3b4c76785c70bce 0x192c1854ed5824a) (w 0x7d40b58dec8617 0xb1c185830f040e 0x36c405a864b036e 0xb042e383bf187a)) (q (w 0x3b540928ed30472 0x57c10581f49bdb 0x3b546f6864b036e 0x37b676981250582) (w 0x171c72881611ced 0xb1c17889810bce 0x1ba2208c4110362 0x28344c28ed58676)))) (q (q (q (w 0xb4467b4ed790fa 0x37d44c18ed71c7a 0x45c7474ed78a6e 0x36e40fa819301ba) (w 0x171c2ab8e3302be 0x37600480610a6e 0x584127818d026d 0x2e040c68e248327)) (q (w 0x3a3c24c8cd902be 0x179c06e811b0326 0xebc1e283c30caa 0xbd416182d10a6e) (w 0xbec012839300c2 0x2d400485c71dae 0x37b42088b1309ea 0xb0411c8ecf1da6))) (q (q (w 0x2d547124061824a 0xb0403082c7026a 0x1860928ed30472 0xbc401283930d31) (w 0x302c58984f5016a 0x4d40a48e2481bb 0xb042e380dd058e 0x178c11c81251da6)) (q (w 0xbd460540dd80c2 0x1b8c38f8c0a826b 0x49403085c7026a 0x57c0fa40dd81ba) (w 0x1842f180dc826b 0x27ac0ec8e5480c3 0x5d40da82c7036a 0x37603081250582))))) (q (q (q (q (w 0x18120c6c0b71565 0x2d8a0c9c4f50586 0xb220c9c19309de 0x13bc76242c389de) (w 0xb0c06e441185f2 0x104470782c1024a 0xb04092806101ba 0x49416080dd0326)) (q (w 0xb0c707406180c2 0x394c1608125168e 0x37609282c1168e 0x383c030868f0611) (w 0x64e16081250822 0x5d40ec8e9f001d 0x49406e819313d6 0x2c4c67b8e0e81bb))) (q (q (w 0x64e06e81250582 0x260a161c5df00c1 0x2ace447887f1c7a 0x37d44c2833b0dd2) (w 0x176429b82c31bdb 0x1840c980dd05a2 0x383e3868b1a8587 0x3b340ec85e502a1)) (q (w 0x2b4c4644e558d52 0x39541614ad391fa 0x18411c82c11ae6 0x64e092819301ba) (w 0x64a11cc6c11309 0x37472180610d1a 0x376104813480c3 0x64e4978a4f1201)))) (q (q (q (w 0x1712161c1ad058d 0x9ac45f4d7383c6 0x25524dac9b504ce 0x7d272ac9431ad6) (w 0x293c47e4e9f82ca 0x6b47504ec59256 0x25146b589569d43 0x64c5588d609d9b)) (q (w 0xbdc1634ab18dda 0xb0401281ad0d32 0x13d405a8391071e 0x77a767c06106fe) (w 0xe4470541df83c6 0x302a769c55d0b8e 0xbec1614c0b8bc6 0x2d476782c1004a))) (q (q (w 0xbee030837f09ea 0x3b3e0f481ed0b89 0xbee030838f05f5 0x8241b2818703e9) (w 0x36e47498e70830f 0x3a4e12a83649ce3 0x1ca476bc20d06d5 0xda42e382549db3)) (q (w 0x3a1c4c043699db2 0x171c1b485e30296 0x7c6348669001a 0x13d400580b901aa) (w 0xb0403082fb06fe 0x171c1048e9286d3 0x39c4142823c9d0f 0x35ca70ac9811c2a)))))))) (q (q (q (q (q (q (q (w 0x100c395836b03ce 0xf0c1e283911c2a 0x171c74385e70296 0x7c634837d001a) (w 0x100e00580b901aa 0x343a6b9c49f1b95 0xf0c1df83910b2a 0x171c1b484030e5a)) (q (w 0x2e406a86690582 0xdfc27a82fb0016 0xd3448a436980c2 0xda47698060869b) (w 0x171c38f8c0a86d3 0x155c2e38e088807 0x19540c385e69817 0x17747548980830f))) (q (q (w 0x24fc6058733030e 0x24ca0c3c4030b8e 0x238c48a869f05a6 0x171c2f38e331d1e) (w 0x310c48a4733934a 0x17140b88e8f11c6 0x156438586f30e66 0xf1420181870aba)) (q (w 0x1a4c0df86950786 0x31a400f80d50dc6 0x13d469f86690172 0x171c29b82fb06d2) (w 0xdfc006800b0582 0x9420c3c06106fa 0x61c27842fb856a 0x64a0c3c06106fe)))) (q (q (q (w 0x61a0c9c6e90c72 0x177c0c343698d1e 0x18e675080248807 0xb4431c46f39afe) (w 0xd9a31ccded071e 0x18e2399c2c703c2 0x34348814d0bb2 0x2d0c6f646398a6e)) (q (w 0x18e42ed82a70412 0x24aa31cc5370e4e 0x25fc4be88e31d8e 0x223c43f89831687) (w 0x310e55889849817 0x261476a8acd1561 0xefc35786911816 0x37d427a80b50a6e))) (q (q (w 0x100c31c837f0f3e 0x61c3cf84f5016a 0x1841bf8d3f0582 0xbbc14e87328c73) (w 0x240c33888b0959b 0x25fa605c94512ae 0x18cc5744ded8c66 0x23d2704c97d1b82)) (q (w 0x260a70ac8fb0a12 0x38a44c2897f1c12 0x100c29b8d3f06d2 0xda631c806106fe) (w 0x340a6838f0de5 0xda43888acd0bca 0x13d405a81870582 0x3ad21b4c06106fe))))) (q (q (q (q (w 0x1aa46c04acd8bb2 0x17942e38acc9c13 0x34fc0c383690d1e 0x18e4030837f0806) (w 0x354354859486d3 0xefc1e184f50172 0x61c1ac837f0016 0x1bf21acc36900c2)) (q (w 0x18e6388836b03ce 0xe442f285d91d6a 0x36c405c8c6901aa 0x171c1b483590f3e) (w 0x34fc0c3800b0582 0x13c4201806106fe 0x1841bf81870d1a 0x61e0d882ce80c3))) (q (q (w 0x6c6275838b1add 0xb04092841d072a 0x11dc030412580c2 0x1842748d3e86b3) (w 0xd642e38e0c86d3 0x100e1ac8e1886ff 0xb24703865f03f5 0x100c2ae85e30296)) (q (w 0x3427582c10b8e 0x39c072801f024a 0x10741ac837f0a6a 0x3184374412580c2) (w 0x1b4443e8a0d15b2 0x38a44c08983130a 0x38d42ae8df5127e 0xe142e3837f024a)))) (q (q (q (w 0xda4030853709f2 0x7a40ef412586b2 0xd642e38d0e8297 0x49603081250a36) (w 0x149c44741df8bbe 0x17644c28df51daa 0x13a429b84f91a7e 0x7ee0ef812500c2)) (q (w 0x7ea1b4c68f0249 0x3ad20fdc1250d1a 0x17942ec86391a7e 0xda429a80e101ce) (w 0x184274841d0b8e 0xb04092879f03be 0x496092868d03f6 0x36320efcd7f0595))) (q (q (w 0x55447a41fb90fe 0x2e7c62b43699182 0x100e0928dfa86ff 0x23aa31cc71911c5) (w 0x382a32fc93305c6 0x100e1ac85c70806 0x7d40fb866112fd 0x212443385b302a6)) (q (w 0x2614293833b12f6 0x19547148df51bb6 0x14740128e6b035a 0x13e416085c719de) (w 0x100c2ef8309024a 0x149e1ac8061083a 0x33bc27b851d0171 0xe540058309024a)))))) (q (q (q (q (q (w 0x149c1ac8061083a 0x149c3cf8cee8a4f 0xd6409282c10806 0x171c2498de28583) (w 0xb0428d83c3075e 0x1861ac8061024a 0x186030868d0581 0x49624984c315f1)) (q (w 0xb0603085d90805 0xb321acc1d9061d 0x2db2166c2c903d6 0xca476b43c38046) (w 0x149e32286268807 0x146472d45b39936 0x2b3664d8b5890cf 0xf1e2c883c70b1d))) (q (q (w 0xdd61c583750591 0x219c07384130a69 0xe2c16484f71ade 0x922c7c0b713d6) (w 0x13cc27880b507d2 0x2be61d183828b23 0x6f409b81f10c01 0x2db61f78d3e96b3)) (q (w 0x31a62778383001d 0xc3a5afcb5f150d 0x74c1634de3816a 0x3836147807a9bf7) (w 0x3b2271ac33b0dd5 0x1bb43748d610c6a 0x24d431a86ee9ac3 0x350435c898d120e)))) (q (q (q (w 0xa0444d46ef9ac2 0x86c15c4d4184ee 0x2cc2794d6185b6 0x12741dc84969cb7) (w 0x3a1e038800e9ce3 0x12562ab84bf0929 0x3a3e28985110eb1 0x17d2626cc4d1c01)) (q (w 0x2ff44794e9387b2 0x24925fec9031176 0x2262750c9231ad6 0x313a754c27d04fe) (w 0x39e44714eb580ee 0x3b4e28b8c909cf3 0xb9647182e5127d 0x3b5e22584bf0b15))) (q (q (w 0x329a0e7c1cf1989 0x301447e4ca785d6 0x12c413589511156 0x1a7c3508d6b093e) (w 0x3b664628950998b 0x33146b5855712a1 0x24fc71b88c90b8e 0x116c4894cc58b8e)) (q (w 0x3b6e029800e9c6f 0x111c1c9851f0845 0x35d2211c61907da 0xfbc57c4edd9afe) (w 0x39e434b8cc49dbf 0xaea662c8c90b8e 0x15da096c2bd025a 0xaf64e184430206))))) (q (q (q (q (w 0xbe45a383ed1afd 0x15de05b8b6285f3 0x2d1e5d98d95001d 0x260215ec80d0579) (w 0x219c0ba480d998a 0x20362f1880c998b 0x365648b87a71259 0x39e60078073092d)) (q (w 0x3b86152811506dd 0x16162c286451c21 0x11a2172c5c705c9 0x186c5bc83ef1ade) (w 0x11a65d98b47001e 0x2d1e16982730689 0xa346618873001d 0x2d263608b489c23))) (q (q (w 0x3b8e14c81470329 0x3b966bf832906d5 0x180e5bc86450c05 0x912773c44f11e9) (w 0x19146934ee98f8a 0x7ac1644d27841a 0x162a699cd33016a 0x394a775c519088a)) (q (w 0x51c0a288670b22 0x3bb605a805e9ca7 0x39e2777cd6b127d 0x164c28e81171d7a) (w 0x124c1da83a30b16 0x3bbc4a884bf1ca6 0x1cb44c085e70b8e 0x32542794e79901a)))) (q (q (q (w 0xf1c2c583b5092a 0x3bbc27c8951097e 0x24ac48a86351d62 0x171c73c897f1306) (w 0x25ec406872d1302 0xf1c1728980878f 0xb942ab8dee85cb 0x238a172c9810b8e)) (q (w 0x25ec4bf892b1ad2 0x387c47143c78d2e 0xf1c17244959256 0x24fa172c80d1302) (w 0x25fc4b683c795ae 0x2034396c98112f6 0xe846e64ad785ca 0x1a7c6a6805b0026))) (q (q (w 0x9cc45588fd11c6 0x1a8412c827f04ce 0xb9456b897f1256 0x20344c085e70b8e) (w 0x286408a8be885cb 0x111423f858d0d2e 0xe8626585170726 0x381256bc15f1b2d)) (q (w 0x4c05283650652 0xbbc1648209022a 0xa6425f8bff1cfe 0x8f264acb930622) (w 0x394c164858f1dda 0x365e14c855705de 0x21cc1d18cc3001d 0x32546cb8e7f0926))))))) (q (q (q (q (q (q (w 0x18d44c18b930622 0x12fc2ab897b12fe 0x12c44554c958532 0x1f1c125869f1987) (w 0x1a5c49f8c951122 0x2ffc734424b8b8e 0x124c1d18e1097ff 0x22ac13c86a0992b)) (q (w 0x92c4718bff1b2f 0x1a5c777424b8b8e 0xb9412589510b8e 0x2ffe40685e71302) (w 0x392c49f8e331431 0x2e4c18886a11ad6 0x37be29b89510b8e 0x3c70281ad1ca1))) (q (q (w 0x32940a9802509e6 0x16dc28b83a100b2 0x344241893f12fa 0x21fc434869f1ad6) (w 0x224444788931096 0x29405180391bde 0xa9408a84d30026 0x18d42b285c709b2)) (q (w 0x14dc4a889830d72 0x171c5ff88e31b2e 0xb94125897b12fe 0x28e40685e71302) (w 0x1b4c186860905f1 0x6541688d6503b2 0x824196816506ca 0x4c72580a500b2)))) (q (q (q (w 0x22ac4be8697022a 0x127c255893f01a2 0x21fc434869f1ad6 0x1a84447889304b2) (w 0x92c4a880a30dd2 0x25ec4c186350d72 0x171c26c856512fe 0xb9440689810bce)) (q (w 0x25bc25389528147 0x34634b893e814b 0x25b44c085c715b2 0x1d43be424b8146) (w 0x1a8443a8e4b05f3 0x179c2e3824b0d3e 0x28c172880d1302 0x26042e380a31ba6))) (q (q (w 0x4445c040a3930a 0x92e269829f00ae 0xb96496827311c9 0xe8646d8d6b11b9) (w 0xe861d08d691d41 0x134c3e08db51615 0xa940098721022a 0x2f663628bd88f83)) (q (w 0x24f25ffc1b51945 0x22a26dac4b30962 0x36d66da88a315b2 0x24aa553caa715f5) (w 0x1a5447187c11ad2 0x238c6cb897f12f6 0x30923e0c5c70d2a 0x1f044b685c715b2))))) (q (q (q (q (w 0x20342f380a31302 0x42e0858c328147 0x3a3e0c051001d 0x37046c64d6980e6) (w 0x36d66da869e9b2f 0x3a4449287a7121d 0x157437d4def92b6 0x7ee0fd89829c3f)) (q (w 0x2e2729c6430df5 0x1c546444bd197a2 0x2fbe6f48bee9913 0x39e619b8bb3001d) (w 0x23244958b1f11f9 0x24ac65489149cff 0x3bb632586fa9d7b 0x2694777c55d14f1))) (q (q (w 0x1b2448a4ef18d3e 0x24ac54388e28d93 0x16d412187ea9de7 0xae430487fa8487) (w 0x1afc43f87d31952 0x2c7c48245b585aa 0x3bde30b8c9a9deb 0x192c19b818d08d1)) (q (w 0x3be6275838a88d3 0x23d26b0c6bf1ac1 0xda648683691772 0x1c0277dc41309ed) (w 0x262a77ec64b0662 0x1afc6cf4ef59dea 0x132c702847e9b3f 0x21ba77fc5171432)))) (q (q (q (w 0x2af25c4c49f1712 0x32a44984abd8026 0x2c842fa86311236 0x2c8643f88530da6) (w 0x3c0624f8d2b1acd 0xd92781c3310e69 0x3c0c64c4f05841e 0x3a1264cc0a3101a)) (q (w 0x18b40f781d703b6 0x3bfc03083c50e06 0xb0477f40618b8e 0x18428b84f10bf6) (w 0x326428b84f107da 0x18640685e70146 0x1c0a1e2c3310e05 0x2034742c0a31e06))) (q (q (w 0x237c1d18aa89e0f 0x16c2554ce711cca 0x2aa4052886f157a 0x220c425869f093e) (w 0x148c28f86d1089a 0x39146ed85c709f2 0x29631282c11c52 0x21be7028a8908fd)) (q (w 0x3c1c31780a509e6 0xb042f380a30b8e 0x260c40680610c4a 0x18431282c11dfe) (w 0x127c6954061901a 0x16c434f8db5072e 0x220c6fc40a59096 0x39147148cf5014a)))))) (q (q (q (q (q (w 0x171c742897b0c5e 0xb046ed80610bce 0x260c4068c990c4a 0x237c0888cd8814b) (w 0x23f2088c4f30b1a 0x1c0c4958d5f0672 0x24346b5890e9553 0x326619c8b0a957b)) (q (w 0x29438b85c71551 0x2aa605186510146 0x6544d6814710cd 0xed40f283390222) (w 0x399424b81ef077a 0x171c35082590146 0x215474984f08223 0x4c64c88850b0e))) (q (q (w 0x39546b386311952 0x4447668abd1d42 0x127c0518717101a 0x4462e386a104b2) (w 0x38f448a82d51255 0xe5c2d8884910fe 0x361c58543b58b8e 0xe846b383cb0b12)) (q (w 0xed47328f011d9a 0x25ec08887030c5e 0x1a8412c849f1bb6 0x28c40685e70e2e) (w 0x38a4160869f0b8e 0x171c5548e450c4a 0x260c0528061101a 0x2e6a030c0a314f2)))) (q (q (q (w 0x2a9474a40a58b2e 0x136c07e84868223 0x3f62cc859b0e76 0x2bf427b841309e5) (w 0x130c03c43b5807a 0x161e144807a8797 0x24aa2c4cc2d0f59 0x26b647187ad84e6)) (q (w 0x2f42554c27311c5 0x32941f68e97154a 0x1b7436d8bed09e6 0x2af603080a30df6) (w 0x23d446a8a8b1139 0x1b747784afd91f6 0x18434980a30b8e 0x28c3288abc8dbb))) (q (q (w 0x2e6e19c8702957b 0x25445e8c8c5127d 0x30b65cd80a297db 0x846a883a307e5) (w 0x326673888df007a 0x1bec3858c2d1ced 0x18405185c70d2a 0xe8c5448e64985b)) (q (w 0x39c446f802107e6 0x38cc27884f30b8e 0x28c36e84f303e6 0x203455e8c2d0bce) (w 0x2d4c06a811a9a57 0x1a4c5f682591b06 0x13c47028c991b72 0x18469586dd09e6))))) (q (q (q (q (w 0x1b764068abd0bce 0x30b436e870b14ed 0x29da36ec0610146 0x18436e88170e12) (w 0xc4c6ce40618146 0x88435f82d51952 0x205e2848d088dbb 0x13da030c0611301)) (q (w 0x3bb253bc4f11a8e 0x379c4c24abd8e1a 0x32661108914985b 0x182684c5df00c1) (w 0x375c68d4d2b8d22 0x4c40074d479256 0x25445ae8cd09aa3 0x25fc4be896d1b82))) (q (q (w 0x29be3888a6e96bb 0x265a668c71114f1 0x24526cec33b0c62 0x18d44c24db59b6e) (w 0x36e6210862c9b6f 0x24d44768e75114d 0x25244d18977116a 0x3a2443e4df9923e)) (q (w 0x36de6db897e9cab 0x17946848d2b1d75 0x20d407e4e7580c2 0x1d4402280fd9506) (w 0x22243f68c551046 0x1284227826f1106 0x36346f486bf0436 0x25b44a88dc11256)))) (q (q (q (w 0x24fc48a88c911c6 0x20d64c185e512fe 0x29e400786b519fd 0x131403b84930746) (w 0x1e7a35ac0611ce2 0x29bc35a88350672 0x39d40308d2b1a12 0x25fc6688db48d6b)) (q (w 0x34244c180610bca 0x18434786b51cea 0x20964128c7a8d6b 0x20d64928da712a9) (w 0x29be12e82751139 0x261235ac6b512f5 0xc5c4534a8381ee 0x261449f896d1156))) (q (q (w 0x229e495891511c6 0x186030868d0d69 0xdba35ac4190cfd 0x1ad2073c0e701c2) (w 0x39c29a46b58842 0xa9c70340e78d6a 0x261262ac29d0d6b 0x245467fc9831a8e)) (q (w 0x377c68d892c9a13 0x34ae48b898d131e 0x248c1b48a2d04f5 0x252c5ce88c11146) (w 0x2fdc1ed427b9292 0x24b475188ad1b2a 0x245c4c6898f12de 0x39c10a8e3a86d3))))))))) (q (q (q (q (q (q (q (q (w 0x39e34880610d6a 0x30c26a3c4f91a11 0x13244534d8d9486 0x351e3488d471b4f) (w 0x116c6efc2ab114d 0x18435b8e71922a 0x39e07386911a8e 0x33fa6a3c74f116d)) (q (w 0x86c3a74cff89f2 0x39c3928cfe9ceb 0x2e044534cff922a 0x38473bc91508b6) (w 0x29dc209853501ca 0x1a4435586ad092e 0x396073872519fe 0x17e01d80d700bd))) (q (q (w 0x2cc41888e3311f9 0x2bb443e87d10576 0x29c22d821b05b6 0x30544c28881122a) (w 0x305206bcd110d36 0x1a6c27980d71b82 0x2d2a06bc0e50d22 0x1ad406b80610e4a)) (q (w 0x142468440e78d22 0x223a35ac0e7127e 0x113c30f8b3197b2 0x1ad635a89829697) (w 0x39da5ecc3631a55 0x13cc5ab88df01aa 0x39c0728da7092e 0x23ba072c6b50d22)))) (q (q (q (w 0x287235ac9371a8e 0x3944b64b5784b6 0xf9e1f381c881cb 0x72267fc2710092) (w 0x9ec4864d098fda 0x227458f88989a57 0x22243e387510b56 0x142449587a71106)) (q (w 0x242475c88d28b57 0x16ae28485ab126e 0xa841518d2b122a 0x39c73882590516) (w 0x23fa58fc98301ca 0x13241518305143a 0xda4440887f18ea 0x263c1b18ea31b2a))) (q (q (w 0x25b21b1c259131a 0x39406b8363163e 0x20c58440d781ce 0x36dc4a888ab1bae) (w 0xf5a041cdc30a12 0x135c0098cef19ea 0x394041893e81cb 0xcb464a4083930a)) (q (w 0x392073ce07098a 0x1240ae436980c2 0x22c46e782db04be 0x2c7e18288e91206) (w 0x2c7c31a8e5510d9 0x245449f850901ce 0x20c1b4898501ae 0x35c3488e0700c2))))) (q (q (q (q (w 0x20a073c97b1306 0x25b43488ebb00c2 0x1cc435b8da701ae 0x18406b896d01ce) (w 0x20e4bd89830d22 0xa8415185ab04f5 0x3aea073c2590516 0x25b448a80e71bbe)) (q (w 0x2f62073c98318aa 0x20c62a80e706c6 0x35e55e808381ae 0x3ab44418dc50fd9) (w 0x38ac48a40e78a12 0x3f2073c93f01ce 0x319c07288c904de 0x25443a784a11156))) (q (q (w 0x238c495897f122a 0x1d4407386850d0e 0x220c44488191046 0x18449f85091d5a) (w 0x25b44bd835b01ae 0x20c06b89c881cf 0x1d3c44f40d781ce 0x260c34880d681cf)) (q (w 0xaea041c08319a2 0x1ada069c7cf01a6 0x18439180d789a2 0xcc43cf40fd8106) (w 0x162c070811684f7 0x1c8c22580e18b26 0xf541be8e6286b7 0x29ac2c580990a0e)))) (q (q (q (w 0xd6a1b1c7230896 0x13441adc36309a2 0x345404180fd00c2 0xf3207ec0830e46) (w 0x3aea1b1c3970872 0x2a72145c2950516 0x33fa1b4c22104ca 0x2a622d5c2d50436)) (q (w 0x22ac47189e90f8e 0x8841a682ab0542 0x245435f88fd1b6a 0x2a62150c2591256) (w 0x86c02183110f76 0x210c47188c90f3e 0x8fc34882950516 0x18435b82590542))) (q (q (w 0x25fc35f897b0106 0x245449582d501fa 0x1f4c6268d108087 0x1bac758888f09f2) (w 0x1c3c4c28db7177e 0x3f435f80830086 0x13444bd89151256 0x10e041893f12a2)) (q (w 0x1c9c26a82a90d6d 0xa741538ad08517 0x134413d86b7130a 0x18402189150e4e) (w 0x29e2021c0fd0106 0x29c096427b8e1e 0x1d843e984f30f62 0x14443058613111e)))))) (q (q (q (q (q (w 0x34943aa84f90a26 0x26146db8bbf1d62 0x25fc49f892b05aa 0x3f448a86bf12f6) (w 0x22e2096c08304f6 0x1a4435b8291054e 0x9ec09687270516 0x18407e80430982)) (q (w 0xd6c35b40438106 0x3f639184d10107 0x260a041c7230105 0x28b41b440438086) (w 0x248c47a88a307b6 0x228c132893d1272 0x4b65ce88f51246 0x1ada13dc3170b55))) (q (q (w 0xa8c35b429d8556 0x182421442a189aa 0xd1465486eb03ee 0xb543f288831122) (w 0x135414e435b862e 0x10a64e688fa87b7 0x22da26ac1f10339 0x268c49089791cea)) (q (w 0x16ae4a5893711de 0x2e0a3aac109154d 0x124a45ccb91145a 0x27a626284971d6a) (w 0x3a62021c68d0085 0x40c2ba4a6b805e 0xa9467045458a8a 0x1afc32c8aec9533)))) (q (q (q (w 0x117a54ec21b0a12 0x1b9470b445f83ba 0x2c7e34b88e2957b 0x3bf24dbc227136d) (w 0xadc1bf4b918e2a 0x2e762258d1286ff 0x32725ecc6bf1c01 0x168c6ce4c4d8436)) (q (w 0x32561078ee298eb 0x180a64ec6511cf1 0x8646854603803e 0x291e10d8a4699a3) (w 0x272255ac4fb1569 0x12bc3e649c999d2 0xbfe14482fe8f9b 0x349a670c4791d7d))) (q (q (w 0x89c00c45838b06 0xfde67483f68033 0x1b8267ac7251a29 0x17f44ef46e18e52) (w 0x1cce19487328bfb 0x4924efc6bb1d8d 0xe7450141258752 0x3ee37280fa9407)) (q (w 0x1e8a685c69511c5 0x2e8c75547a396aa 0x209612d88249747 0x38fa446c6e51119) (w 0x1b945584d13899e 0xb7e35f82de9563 0x34621adc6b906b5 0x12840854d158d86))))) (q (q (q (q (w 0x326c20a8d3c8217 0x7bc2e281eb0c0e 0x1bec2ac8d198dfa 0xa72693c64d0e1e) (w 0x3462695c5e509ae 0x31d268cc64d1c3e 0x172c0934c758cae 0x351e2b28004824f)) (q (w 0x53a21fc6c3087d 0x4c68947a38f46 0xb7e16e82de9a27 0x33fa6cac6e51c0d) (w 0x142c2364cff85c6 0x9bc0a0450b8096 0x1e64022822d0462 0x36763ac875d0e72))) (q (q (w 0x2e16269844b1709 0x2b026d3c0431301 0x25b21cdc4590736 0x116649f8dc5153a) (w 0x2452560c41b0899 0x268a22ccbd308b2 0x2d2e49a895b1696 0x31026dac4670459)) (q (w 0x1bf2598c9851662 0x373e3868dc58c96 0x135c4f34ddf8662 0xcc43c14e018552) (w 0x208c3fb84869c2f 0x3ab464288831032 0x1a0411384a10a12 0x25444c1896d0d0a)))) (q (q (q (w 0x1a3449f8537122a 0x1bf43288dda8d0b 0x158434287110662 0x34a22ccda708b2) (w 0x102c447887f0fa6 0x346c18b8d1d0c3e 0x252c4a482d30d8a 0x22aa069c21b1246)) (q (w 0x2982342c92b150a 0x387e39185df0896 0x21f45f786091662 0x89c5a586bf0fd6) (w 0x1cfa598c44f0436 0xae4118875d0246 0x115422984670f9e 0x1eec3f6887f0fa6))) (q (q (w 0x144c30f8891111e 0x346c18b82d30a22 0x2574492895b0d8a 0x159426c80d31662) (w 0x540ac44538436 0x13442258c4708ab 0x114c598ce010bbe 0x31645108e5c9697)) (q (w 0xb6c10d822701ee 0xa9c06b4a218d7e 0x38ae393828b1442 0x2a0a510c5e51441) (w 0x2d2c7158a211a56 0x14dc229893f0e4e 0x369c22c8c150ab2 0x5f6268817c88a7))))))) (q (q (q (q (q (q (w 0x114e48a868d08a5 0x1d7a14ec5e10539 0xd6c42187c713a6 0x1a1c4c1892b04f6) (w 0x177c35b898504b2 0x36721adc4d10e46 0xb6c65387cf0a22 0x260c5df892b10da)) (q (w 0x16643438681044e 0x1eec43f87d30b36 0x26146208891111e 0x15942ac80d306b6) (w 0x10da1adc4d90a6e 0x1f3c6b087610f62 0x144c447887f0fa6 0x346c68e86ed0a22))) (q (q (w 0x263c496898d1d46 0x14dc26c80d306b6 0x1a1c34085590aca 0x179435b40d38d1a) (w 0x3dc288c2a706b7 0x261439384d11662 0x114c48a855901a6 0x30f2069cda708b2)) (q (w 0x34c4c044539dee 0x144e19c8dce88b3 0x1ce408487710099 0x8941118c790aea) (w 0x20f46698aaf06e2 0x221c40c88230fda 0x113c35f87a71106 0xda2111c4a10a12)))) (q (q (q (w 0x3442112c81f1586 0x1ef4003468788b2 0x2abc6198573005a 0x2064411883d19a6) (w 0x142436a8883110e 0x166c2cc868105aa 0x1a1c4c040078942 0xda43bf8c5a8d03)) (q (w 0x66a343c10904ca 0x37123bfc19f03c6 0x268a3dec7150662 0x1a0240fc6bf0d8a) (w 0x1c62421c69b1c1e 0x2e3c699486d94aa 0x16cc30d8b7902ea 0x25f44368b4893a7))) (q (q (w 0x25ec4958dd71b82 0x1a044c289d3182a 0x1a344218d110d36 0x341a421c8430ac2) (w 0x2dd46dd486d8432 0x96c6844a218d72 0x2abe35c82190636 0x91c51580350ef5)) (q (w 0xc6c12d8aaf16de 0x36e201ac6b90432 0xf94052477b8786 0x2b0e4bf897d10ee) (w 0x375c6db8ae70e31 0x24fc284897b1256 0x2cc64b689850d72 0x136e243876d09b5))))) (q (q (q (q (w 0x6ec64e83ef0c0d 0x87426d476d8ca2 0x376c56187ed0a82 0x1db226dc82312f6) (w 0x151426d418d831a 0x22144438855107a 0x25fc4be86bb13be 0x1aec58288831026)) (q (w 0x63443b897d1522 0x25fc22784a105c6 0x2544495896d1b82 0x1a6c34084d9127e) (w 0x260a26dc9831086 0x238c42184db1662 0x2d416744db8d1a 0x49c4238ab88a83))) (q (q (w 0x234c5f38c750b96 0x268c4ce89971212 0x34cc0124545926e 0x65a409c2f70edb) (w 0x36e44e3484383d2 0x1ae44c248478c5a 0x136e34884da91a7 0x386a4cbc44f1499)) (q (w 0x25fc4c288c90b96 0x15144c7499d92f6 0x21fc65b89828a8b 0xcec2a186e9111e) (w 0x24fc6fa89851c52 0x164400749c792da 0x1aec31889e0949b 0x260c4be85cb03fe)))) (q (q (q (w 0x27864bd892b1192 0x2d22548c5a71611 0xa446674ac3995a 0xbb40788324960b) (w 0x32dc36a85751476 0x21fc41d88911652 0x150c63188211046 0x261428484a10d72)) (q (w 0x290476e806507f2 0xadc11f83270522 0x2f7a176c96d067a 0x18d458488e30432) (w 0x25fc2a186b90a12 0xbb44c2897b11fa 0x24fc4c1869b0d02 0x63426d868d12da))) (q (q (w 0x271a176c69b0d02 0x205a192c2ed0d1a 0x263447f86bb0432 0x1e3a40bc8e5130e) (w 0x121c2ba80ed073a 0x20f428584271866 0x220c44388191046 0x1424250844f0db2)) (q (w 0x34445e982c705a2 0x14dc6ed833d102e 0x38a4388832b0dfe 0x7b4346893f12da) (w 0xcac37e81f1160a 0x1a0417683250e22 0xbb634884db0d36 0x93c76e86190be5)))))) (q (q (q (q (q (w 0x1a6c34083270522 0x3804455432589b6 0x23f44c285430b42 0x109e4c1850911c6) (w 0x136c176868d064a 0x2b0a192c93f12da 0x12844be89850a86 0xa441288065064a)) (q (w 0x1a6c34084db064e 0x25b2192c93f12da 0x1a34192893f084e 0x383c4bd84db05da) (w 0x1a44176869b0d02 0x5760ae86d485db 0x94a176c2ed12a1 0xccc5fd432583de))) (q (q (w 0x15da26dc297084f 0x2b3236cc00f0666 0x205e5ac815103b2 0x1bba36ccb6d0db2) (w 0x1b3465b887d141a 0x271e0ee88468ddf 0x2dc0dd8c9b1946 0x7741874ac38aee)) (q (w 0x7cc584c2c7160b 0x13d405a81bb0c0e 0x1b341f78b6d0ef6 0x2d2e03c84969663) (w 0x2c925b7cc9b0821 0x2dbc316841b083e 0x2d2c0af8e51026e 0x2cc4561800f037a)))) (q (q (q (w 0x13146958b4d052a 0x2f4c366873105da 0x6f65988bd2826f 0x3b0c592c1db02a1) (w 0x13cc2fe84f09663 0x2cc436c4b758ef6 0x2cc60ec81508db3 0x2dba40bcb75102d)) (q (w 0x205c29b86ef0c12 0x6f400786d9130a 0x2f4c366896d1586 0x4de348893f026e) (w 0x2a6a0dec31b0ea9 0xccc61b46d984b6 0x85e0ea82168eab 0x1e040a986730f99))) (q (q (w 0x2d242e58891153e 0x238c4be88c91156 0x25ec495896d12fe 0x1e0614a8b4c8ce7) (w 0x5ac163821703e9 0x85e4f48333036e 0x14dc19986731309 0x24fc3c084db042e)) (q (w 0x1cc432a82ed0d22 0x2d2a10bc1370d1a 0x260a339c497076a 0x1ad2377ce290dde) (w 0x1bbc4d189090432 0x1a4468886730a6e 0x85c39882ed1a56 0x4dc346893f12da))))) (q (q (q (q (w 0x13dc68684f28d6b 0x85c35a899c8ddf 0x4de17684c5026e 0x23d210bc45b1215) (w 0x1ad649188a304ca 0x1f36695868d0e61 0x17c612385f11cf5 0x4dc34887cd114d)) (q (w 0x1f3409b8e3a8f9b 0x1f3673f8914826f 0xf541e984170899 0x229e10c874e902f) (w 0x26760f481ef058d 0x238418d821919fd 0x24a44bb88fb1152 0x1fd41c449a3927a))) (q (q (w 0x3b243764a9b803a 0xa5421341938326 0x206461888e2884f 0x142445586391106) (w 0x109c4b6892b1306 0x24fc176868d0d22 0x22ac45388e2884f 0x363438c4a9f91fa)) (q (w 0x2d2e0a7877e9587 0x260c54fca9f1255 0xc442934b4d9346 0x1c6443e8a0d0dda) (w 0x2dbe284892b0d72 0x16cc510c6091441 0x24a447d8b758636 0x25225f3cc1516de)))) (q (q (q (w 0x2dd649188f516ea 0x34444e9853717ce 0x24aa5f3c68d0d36 0xb8c0de46398c72) (w 0x23d44a488db0d6a 0x2d3449189431146 0x229c4c641bd9346 0x24b447f88ad11ca)) (q (w 0x6f64d181bd1282 0x220c3e3803511f9 0x1b5201ac87d141a 0x21fc3dc88111b6a) (w 0xb8c18d825b143a 0x23f449586b58432 0x344449f8ddb182a 0x2f9c6fa81bd0992))) (q (q (w 0x4dc34682ed0d36 0x28340c941bd884e 0x1a440de442790fa 0x2b0c44e41bd930a) (w 0x2d1244ec50911aa 0x1d52453c00f00f2 0x31ac47048e5852a 0x1ae449488fb118e)) (q (w 0x28762848ac29347 0x149a561c96d1156 0x2b0c21d45278666 0x24ac34689831a22) (w 0x136e17684db130a 0x260c4d18b6f16e9 0x18e628486389347 0x25c44578c31125d)))))))) (q (q (q (q (q (q (q (w 0x28346828b491286 0x2b0e441887d1032 0xd66ed84810069 0x22fc4978155145d) (w 0x212c01a892d11e6 0x261421d86391106 0x260c4b683970102 0x4dc4e984930ce6)) (q (w 0x344417684c5037a 0xd626d868d0d22 0x18e24d1c5371345 0x25b40c9843b14aa) (w 0x26144d18df51306 0x1a4426d80350a6e 0x4dc0de868d1a22 0x116c50e889e806b))) (q (q (w 0xc945fd41bd869e 0x6721a7c075064b 0x268e10584db82ca 0x16ac6fc8a211935) (w 0x365a4e9c311069e 0x1d42d58df91586 0x59412789d304a6 0xd40218537052a)) (q (w 0x1a343488d1105da 0x1d414b832493a7 0x85c0de8e36864b 0x274c70183250b56) (w 0x1a4468882ed006a 0x191430041bd8d1a 0x3a941bf8d610342 0x1f4c6dd8eaf0c12)))) (q (q (q (w 0x261210bc88110fe 0x85c44785ab9546 0x16aa10bcc151102 0x16ae710887d141a) (w 0x85c2d58d971829 0x6f468881370d36 0x10c29b86910d1a 0x306c4f44035806a)) (q (w 0xd4193829105da 0x13bc1c78382826f 0x7a416382cf1afe 0x93c09b84910ad6) (w 0xbb41488a4110e6 0x15da09bc035064e 0x2ba44c241bd8652 0x182431789830a12))) (q (q (w 0xfbc4ea8607042f 0xca40dd8577001e 0xca41ba456b92da 0x279c24b80e519b2) (w 0xa9c09b84c50bca 0x39617680350d1a 0xca431382170821 0x24fc29b896d0ad6)) (q (w 0x39607280350d1a 0x85e0098b4f1531 0xe2c167814f1085 0x4d2208c8a7016e) (w 0x82410b8411036e 0x17944f386550652 0xa9c09b80e5098a 0x39634882ed006a))))) (q (q (q (q (w 0x3a10bc1511759 0x1814712841f1dbe 0x7c401183ed02a2 0xca40dd86271dba) (w 0x39401a81bd0d22 0x16e44bd41bd85da 0x1b4c19d88831096 0x38940a98c15130a)) (q (w 0xb4417782f102a2 0x3c19481b7058e 0xe8c1da8ddb1c52 0x124c24b8e01072e) (w 0x4dc01a869b0ce6 0x1a340de8df501ca 0x2c1a208c2ed098a 0x3054284898516ca))) (q (q (w 0x25b46fa893f1c52 0xb3424880628ad7 0x18e00580b719d6 0x35fc178821716c1) (w 0x6dc194820d058e 0x177c00a8063114e 0x1a442b587251c02 0x6f426284110a6e)) (q (w 0x1a6c09b80e50d1a 0x181a031c03505da 0x7c31640e583e2 0x1aa459e41378042) (w 0x5940f18015102e 0xcb4128824f0922 0x38ba0dec4c5064a 0x223c43f8c150a12)))) (q (q (q (w 0x26144b68abd1cbe 0x1a6c62a893f037a 0x6f6348868d0a6e 0x13140de8c471c0d) (w 0xd403180430d22 0xcdc37f403585da 0x18e2ae83f70d56 0x1bfa0dec32b0dfd)) (q (w 0x10c031870d19c6 0x18e17680350aba 0x85e71489e112fd 0xbb610c825b02b9) (w 0x1baa078c0f1068d 0x39aa1fbc6b91c62 0xfbc652886708be 0x15ae77388f68823))) (q (q (w 0x3b922bbccd709e5 0x6b45264205840a 0x22da2d5c9eb036e 0x257448488ef0ce2) (w 0x79433e45b99296 0x164643385908c0b 0x53a161c2c30049 0x117c6fd46ab83b6)) (q (w 0x212e35c8cb89087 0x1ae43768a5516b5 0x15062a0835890e7 0x113c5f548a78292) (w 0x249447988a113a7 0xb1c168821693c3 0xcec1fb898293cf 0x172c5fc433b9c52)))))) (q (q (q (q (q (w 0x288619d898487ef 0xe1a517c5cb1571 0x181a1c3c7a116da 0x29361f681f303d6) (w 0x177c0c886450cf9 0x18160f9860494ab 0x7b455cc54d1611 0x177c0c8867d0cfe)) (q (w 0x254433888aa8323 0x1bce5aa86f28ce3 0x1db255ec1e1058d 0x11142c08d7f040a) (w 0x14441458454840b 0x378a22ac72709a2 0x7d416382cf03aa 0xcee19d85448edb))) (q (q (w 0x5d6011851902e9 0x2c141ac8b59001d 0x163c05a8d750822 0xb32208c17506ea) (w 0x77441985458bfa 0x17f664d81f30c5a 0x1a3403181750822 0x16ac4f34ac38d22)) (q (w 0x219c0d689e69613 0xdd4719868d1612 0x28824f3c0631586 0x1a3434889e70622) (w 0x224471a49e79586 0x254422787ed14e6 0x261447e8ddb1bea 0x2b0c4f388fd0432)))) (q (q (q (w 0x279e346893f1a22 0x13ac2778b05070d 0xe1e16382cf016a 0x6ec1c38a4d0bf9) (w 0x2d0a1c3c68d0d22 0x261476a888f10fe 0x14dc1c38df51306 0xe1e348868d13ce)) (q (w 0x17f639185e107b5 0xe1c03185df01f9 0x1adc6c2815881fb 0x1c8c26885df0896) (w 0x6424f3c063070e 0x6462ef860514aa 0x2640be8ef910cd 0x5643028191055a))) (q (q (w 0x13442ef844b0d6e 0xe1c39180fd13ce 0x3f6348868d00c6 0xb3c1b6811519ad) (w 0x290412781e903c6 0x18c39383270522 0xab60ba8edc8323 0xb1c05a86250de5)) (q (w 0xca46bf8375055a 0x1344156ccf51dd6 0x18c39386910d1a 0x454338437581fa) (w 0xb446bf85190b2a 0x81422a86b10e66 0x14dc268893f11fa 0x3f4393819106ea))))) (q (q (q (q (w 0xb1a07ecd1100c6 0xccc7618149114e 0x1a4434689e911ca 0xb440af82168293) (w 0x19540db82c70eda 0x155c2c78411001e 0x7c58285448323 0x5d46628c9b1066)) (q (w 0x17941558cde840b 0x79410286730676 0x64418881ef03e6 0x348c1d186910d1a) (w 0x18c26085570292 0x177c041414981fa 0x3f42ab84c10292 0x1c9c156408380c6))) (q (q (w 0x3f42ab84c10106 0x20e348868d00c6 0x20c06985570085 0x20e031869b1a22) (w 0x1e7a069c0491155 0x18c2ac8043066e 0x7c42de40438106 0x375c51c40638b82)) (q (w 0x20e49f8951130a 0x3f64be8ded1309 0x2eca0a4cc6112f1 0x10c652800f0c9e) (w 0x59c2e041918b1e 0x1dac02142058bb6 0xcee5ae8982855b 0x1dec1568375930a)))) (q (q (q (w 0x1a340c88374855b 0x238a0c8c68d055a 0xd6476842ad9d96 0x124c3578062870f) (w 0xd6476884119906 0x1a3405a85ab058e 0xd664f584f30d22 0x104c29a8ecf18ed)) (q (w 0x13060078c830706 0x13043488b8f19ed 0x1a342c78cef06b2 0x65a1acc0430322) (w 0x130615381670412 0x1a340c8858f0821 0x27fc0a844118086 0x6dc0b682c705e2))) (q (q (w 0x64434884111da2 0x29d20c8c04306b2 0x18a178c0430ba6 0x19e21acc4f10ff2) (w 0x14d40f184210832 0x13dc32480b50b7e 0x3c1ac82f10702 0x1a342c780430ba6)) (q (w 0x64402185d314fe 0xbc60f785c48323 0x10c208c1ef1a9d 0x1dec64d45358322) (w 0x1516346819109e6 0x3c652877b13a9 0x6442a280b7058a 0xe0417842c58d1a))))))) (q (q (q (q (w 0x13dc279841307e6 0x10c0c882c503e6 0x1714641833a85e3 0x7cc17880b703de) (w 0x10c16289850322 0x2c943b542c58d1a 0xb1402186911da2 0xbc602185350bb6)) (q (w 0x54401183c31555 0x3402186911da2 0x14d42ed82c505e2 0x2bba162c68d0086) (w 0x174c20842f19df6 0x64616281910086 0xb164bb84a112b5 0x252219dc0211719))) (q (q (w 0xbc44f542c5858a 0x193c41942f1816e 0x1daa1e1c00f07de 0xf0c4f58bff08be) (w 0x6443468175198a 0x76c76841758086 0x6440218cc50ed6 0xe94007417582ea)) (q (w 0x5d4021806305e2 0xf0c2ec80428787 0x13c428e83868787 0xe1e006833b07e6) (w 0xa9c0ce83bb0d6d 0xe1c0ec872702a2 0x104453e81e7058e 0x3b44348868d00c6)))) (w 0x10c2ec816d036e 0x5d61e1819102ea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1008898684031033397),(3,2535556246029044718528606790754363),(8,1400688209763508283),(12,1080933733517140009),(13,1315105519970877477),(14,224855228514332),(20,2877935291871418138654),(25,163834346430501),(26,9372067512210538848468),(33,136904634491092),(35,93091900048575592447320089),(47,116558635663509),(48,1049465171914481850),(49,15571148998),(53,166074910855780030900442387515433065832498),(65,103372529531964217392562246),(67,5192853994419858785923800360198169),(81,1144050660432199899),(82,109412288189644064143761482),(84,27505866598602031528951835),(85,66526158168089),(100,11806208975238511067165),(104,1482836),(105,83568588398613),(107,1153058409375604920),(110,8781519478278843605155),(112,77379554490087314971689112),(113,9298023808193998979221),(114,129206173647015),(115,3772904557833664368606925782687794),(120,7748672788607976816410311524810783),(121,12618469214426132832341),(123,1080956278068961333),(124,7748727257969705503761091743334431),(125,9150157052351189786665),(126,139654084771951),(128,34155733437279335126106137),(133,3925396679996650583682331118865414026967613464),(136,631421359829732679748003840155),(144,435612607472192712366031549903601534386215),(146,8523409194030191894710),(147,13208377722364716572713),(148,1148550412104114359),(150,4543789653634941126760195294920763),(154,8781505959783380099235),(155,138554573168797),(164,9372026982012914884704),(165,1062952877763649700),(172,8560325196877145964680),(173,100065759666233),(174,309521885453314471244692078612),(186,76775977105063631008727227),(187,72846082657525256110481568),(189,117656267776091),(190,9445854494552758124704),(191,92367097372725),(192,8560262136585549848729),(193,1148541614467588279),(195,855786745148760218),(198,140203504918715),(200,76775977033006036970799291),(201,945856920660845050928582049886),(209,4612100382032457539620),(216,8228243272802927886523),(217,7084387493899240202298),(222,1153061707239137467),(224,14093884496544365502543),(226,112163139592373),(227,8855274923878597517424),(228,126941897095516477280682037),(231,11476992165),(232,623979815249787191905165213850),(239,7527140881267734954138),(253,1878139595965022300),(254,96718677764131257546375213),(258,136904701427881),(267,76171182126845788119433276),(273,2535543866024078242927802709401652),(274,232759326963785813255873028121),(279,1967621538214139726163142689194009),(284,17046659179),(289,68628656687123194694084257069186605079),(293,1013409433303359641),(298,16644513896),(317,38388006841624610099077145),(321,309512516130751096919064748057),(323,1040435979809628329),(325,1121523865665151129),(334,9445854494552153727129),(336,9445854489604955480217),(342,12215287859),(350,7951576108272613754849715775176769),(352,129758010237125),(353,918838790206218396),(354,9298167937128117272665),(358,12617998490),(363,1085496718383702182),(364,1720444883556851791),(366,1711436585461309485),(367,14316384837784073633851),(368,11363487112521276825641),(370,8486367063999016386617),(374,309521885453336991441986428948),(376,1053964373293752467),(379,112162871140533),(380,968380035039043737),(381,614076294935477124259111960726),(382,968374537346687129),(383,118209782390937),(386,102266796671027),(387,1135012671898730676),(388,14228742341),(389,1148550411970019521),(402,136903627563161),(413,1135019818925662388),(415,38388007003771790749769793),(420,1720444883153936415),(422,105565599031351),(423,118209849516185),(424,1157531219791372454),(425,1062954528037773476),(426,76775644937549720843518036),(427,14832672962),(428,70126220933330624199278738),(429,1153058408301527209),(433,1044953873959755847),(436,11437373174605591011353),(440,12617996333166656790595),(442,76776087785534670671364308),(443,11363640238757300838436),(445,130567604449554254013169731),(447,1144019870682701883),(453,104466155413658),(461,302088503041473088973030580274),(464,529902416966942771768516739175),(474,1053964373293457555),(482,140203706269889),(483,954829649040171105),(485,8302012232498152661138),(493,9445854489604955381913),(494,314474552120465857517694918681),(498,49483258355781),(499,2576175524320915724159657292742676),(507,2535603291982257610035361051222057),(513,9445818439364976795808),(518,4132561623149539852316),(520,15571148991),(529,1085496717511139533),(531,943381040582274290378783801438),(532,115460680734267066616119355),(533,9298276032313254281340),(538,12618072894360322195535),(539,163834548215851),(541,2039892),(543,4685914397519326462002),(544,8892375602351109095560),(553,140204713058539),(554,75264192596212491073749185),(556,69521315265632343302275125),(557,1144037462735388731),(558,218259165700130),(559,15906611389),(560,15827743316089871400992),(564,9408924974309382463675),(586,105565196853352),(603,12544222869319833788441),(604,1400686560898859058),(608,9187523510827453063332),(618,8818588603513597927560),(621,8560118013149794607240),(639,104575662488404121520398365),(643,9187564034978769043592),(645,102762273731957281459183645),(646,968380584794800279),(648,1153058408301600937),(649,140204444623031),(658,105565600006207),(659,132506923262135),(660,123709890928812),(661,8892398125847408255189),(662,139103322218668),(663,14093884496542821761055),(672,5111709495892877898928469147205797),(675,14093884496543895789647),(676,14020088513046916735013),(678,138554371817629),(682,66526292287513),(691,544988887601881144),(692,14020088513050473570349),(693,963886880704323638),(694,2535603294399629575351016874278968),(695,66498779238544706291056787),(699,8191345281055948210327),(700,94905178138070439944429594),(701,554655172828296330144885407880),(705,8892389113150460928161),(706,596758434229893701691321483425),(707,7896039730096213516434),(708,1346600480524247074),(711,9298158932676165722259),(712,8302034752696185479340),(720,240188780772717486579110027289),(725,999920078253678763),(729,132506990764219),(730,1032513932520806920036964327474),(732,5152261941744122295589939454918716),(760,767580859659038056000489144342),(761,15839617191),(763,37783101322572609528234026),(766,1121528813467279513),(769,132506923385005),(782,139104127639708),(783,1720444882952659003),(785,139104396091548),(786,138554573168874),(787,130857655845051),(796,114855037223831836369363029),(797,1751970081485447198),(812,1715938534814793778),(813,12581116359116990382112),(814,127008694321367),(815,9150449850652828827709),(817,554662426678488025538321612936),(820,990912328102264981),(825,70730351788231613841064088),(829,127006345199799),(832,8486488679886760657016),(834,93094372344644627551658034),(835,240186967199421530412798910484),(837,67707815756651371177451670),(853,130304208838818),(858,35893516918732067089340439754902528053),(868,15704998011),(876,11437274093764252966934),(878,4612172442925231693850),(880,76473450493249244509110465),(883,96718677764131257345040425),(887,1053964373293809818),(892,873787398487720084),(908,14020097521897586565173),(909,136905171460311),(918,1117024664420090068),(921,1153027620096925880),(923,3800475159739217780754),(924,213859441066002),(925,216058464321554),(926,216059135492124),(927,218257487577106),(928,220456510832658),(929,222655534088210),(930,220457182003228),(931,27448164382),(932,302091525688104047968703103017),(933,3121461),(934,132506923622615),(935,37782510914149167374155801),(936,3547457),(937,314464578630037007611051024409),(938,102816686727337),(939,22972025781609006702493714),(940,213310356422684),(941,77380144848956864553558189),(942,217708402933788),(943,93696436785893249061896230),(944,222656205258780),(945,129660910084843282132140099),(946,26105987102),(947,9445602264933326889115),(948,26575749150),(949,129758144553147),(950,5111756545774693817257556708769958),(951,3542202753600629358622),(953,3219733),(954,3252501),(958,106115154387094),(959,1044936279962452104),(960,1153058408234410153),(961,140754603040958),(962,3186971),(963,3219739),(966,66526963753016),(967,2877980324018797117464),(968,2367765),(969,1013431976378949785),(971,3219749),(972,3252517),(974,554662426678488032685147209864),(976,990912328102273171),(977,8781519478279514718373),(978,3542139696608105037852),(979,1711436584052072507),(980,3186987),(981,1720506457818644542),(982,105561236906037),(983,29017651170518961221894172),(988,3416373),(989,3449141),(990,17114734785),(991,945824577910241243532381110302),(992,873797844385079445),(993,93694149362606511313272854),(995,3449143),(996,2941239),(997,140754603040951),(998,11437846119095173709927),(999,114859537981652103437107245),(1000,3383611),(1001,3416379),(1003,3121467),(1004,14020088513050138288205),(1005,130857454854313),(1006,2877980340513350795294),(1007,1139516821147672730),(1011,15975173135897138233376),(1012,3383643),(1013,1860053722890649650),(1014,1896082519909613618),(1016,15385147566257972330546),(1017,3318085),(1019,841829151022691322067925131317),(1021,130857723322411),(1023,3187019),(1024,1139534415615500477),(1025,864790095776915544),(1026,1008926177526521949),(1027,130857655943211),(1028,3416411),(1030,136355616989403),(1031,1040432681274646678),(1032,1878068121400131634),(1033,986400481131012268),(1035,8855482113653934178440),(1036,3449173),(1037,227807264501303328064137478169),(1039,139654889168955),(1041,3449175),(1042,19647332235249081842532390),(1044,851279295821291666),(1045,34155954726159423440871465),(1046,96717644530287597978984473),(1049,9298240007917838893258),(1050,318539856181417814088667833721582147510313),(1054,3514721),(1055,869299194237984938),(1056,8781708647608557986005),(1057,1067474620473893037),(1058,66528037240873),(1059,9298240007367009075354),(1061,4686036005154961473596),(1062,1148557009375576286),(1064,3121515),(1065,3416427),(1066,3481963),(1071,3187055),(1072,1117015867252736089),(1073,945824577910313309923585802270),(1074,123156108107928),(1076,3481969),(1077,130857387630758),(1078,309521886043781438182393307189),(1079,66498779274587796826693736),(1080,14020363234275937181756),(1081,4686036004055584063548),(1082,123155503849561),(1083,131957099831405),(1084,136347026006057),(1085,7969952820926124441736),(1087,3416445),(1088,139650460000379),(1093,38388006954229444257472567),(1094,945862360605771472568673362030),(1102,3691844252222613935411279723765814),(1116,240186664156296376713403080729),(1122,66526292647992),(1129,17046675579),(1135,102265051635863),(1138,136901748514985),(1160,119859250716795),(1181,1747449437414342732),(1199,126458200154311),(1227,28413151358217949832331284),(1230,12617998503),(1233,8892375579808905896072),(1234,1117015867253227609),(1235,123159664599129),(1236,131956831363177),(1237,136355549855849),(1238,105565196853305),(1239,864791196093849657),(1240,8855473099851233566804),(1241,6715371514092491055158),(1242,864791195288543289),(1243,1116998272918429749),(1244,8855473082259047522356),(1245,66528037625944),(1246,9150593984538440835128),(1247,66528037625912),(1248,8855301913036406325303),(1249,26307313694),(1250,7748737179928536761279703933476946),(1251,9298240007367009214618),(1252,1148554810285080791),(1253,14020088513050138124341),(1254,1720444884026351671),(1255,1148524020402397338),(1256,3383607),(1257,12617996332616766644249),(1259,103366643761215),(1260,309521886043610281603397730324),(1261,351322555329789980),(1262,8892402629997261095081),(1263,14020088508102268690485),(1264,846815671486918953697689641024),(1265,3137877),(1266,1153058409979510968),(1270,140203706269883),(1271,1148554810352320734),(1272,1085496718316355754),(1273,1121523314097201315),(1274,1071985917487964323),(1275,3383655),(1276,11363757331797856657444),(1277,105561237291063),(1278,1720444884228071486),(1279,127008022798502),(1280,314473646274547786197221392422),(1281,38387896242237607397441615),(1282,127008023158934),(1283,11806208973589176557600),(1284,7896071247043240837177),(1285,1148538315932745878),(1286,3383679),(1287,3416405),(1288,96718677547956825762471984),(1289,314474552268048828302413512757),(1290,986394983572717723),(1291,139101912703165),(1292,1013431976647631002),(1293,1148524020133961878),(1294,38388006895678801146454041),(1295,1153061708514517182),(1297,77380144655278989221634208),(1298,14093884496544566853711),(1299,1720444882952609847),(1300,819754099503210584),(1301,1720444884831821886),(1302,2629943),(1303,111225344864161881983033385),(1304,1013430327178879126),(1305,3383639),(1306,160950945671164982053787009060),(1307,1148548761762881719),(1308,12617996333166656921670),(1309,14093884496543493054526),(1310,1148521271623344282),(1311,1085498367583641769),(1312,869297544769233046),(1313,3121493),(1314,1391681012522254396),(1315,4612172439626495467540),(1316,986392784549527699),(1317,115461271264297046370148446),(1319,14093884496543291547703),(1320,115457101795684295102701623),(1321,1148554810352296158),(1323,130857454854183),(1324,14093884488297558319159),(1325,130857386434599),(1326,8560118012049813168264),(1327,66526359593015),(1328,1153054011597586640),(1329,14093884482799194873911),(1330,66526359593013),(1331,140203907670182),(1332,968391031161823382),(1333,427444169070258131296160701311447841546259),(1334,68010047216050380687458440),(1335,819738698890780713),(1336,9445818460808339390640),(1338,132506722296006),(1339,999919527357005975),(1340,17181958366),(1341,106115624263849),(1342,130857454854307),(1343,132506722295971),(1344,70126220762173494508462216),(1345,1144046258022211637),(1346,93090424349585941761245209),(1347,14020088513049064382517),(1348,14563614824),(1349,102762273749971679968665625),(1350,6490680577825688097965428208623653),(1351,66526359494681),(1352,945824578020962247518848737351),(1353,130857387475113),(1354,11363739320698083385380),(1355,115759333264081156944863273),(1356,8560158541697680441497),(1357,342311509260861468),(1358,37782547861691507384213557),(1359,58035154767076534862487637),(1360,11437274092115052650518),(1361,115459500160690985425125470),(1362,130857723322531),(1363,314469112544483328403635109920),(1364,98964167204921),(1366,1044962120432017571),(1367,38388006900180751506399285),(1368,945858734197148425462020522078),(1369,14131340999524713709628),(1370,12986944727088997507152),(1371,117655865196629),(1372,623993417288584847418440712362),(1373,106389051217826615440973849),(1374,104466222637233),(1375,66526963572761),(1376,131957301969105),(1378,66526158266393),(1379,65289927183393321821347976),(1380,544992735221162009),(1381,115154685747236362636640330),(1382,129758144200891),(1383,3137847),(1384,1080962877890748475),(1385,108205576227017358930927714),(1386,106389051217826615239647257),(1387,7121271967703062831240),(1388,66527433597013),(1389,968391031162069145),(1390,140754602672239),(1391,11363757335096324431908),(1392,13208377722364784074822),(1393,348489191548201950221914901586512551051352),(1394,309521885637935054162676383776),(1395,1715941285204705374),(1396,4686036005156035477596),(1397,1724947384947671100),(1398,1711436584052023349),(1400,1711436585461702748),(1401,1148557008100139191),(1402,11843372712351337291829),(1403,633893310309008307953239031960),(1404,118211057582275),(1405,1720444883825385534),(1406,6896573926458951659654898766200886),(1407,2535566147433369751745595634524185),(1408,127008492937429),(1409,1153061708111864030),(1410,9298226471827102138524),(1411,1711437685778645084),(1413,65289890294415920855195784),(1414,11363464597822077575204),(1415,2877935286372853276690),(1416,631425591512845717163984273595),(1417,15705137349),(1418,102266795630643),(1419,9445881516150992011433),(1420,140754603065531),(1421,140754603090107),(1422,93694149362606511313272870),(1423,1744948),(1424,567630869610558176982335272234434943533130),(1425,12544222869869724082244),(1427,14093884496542821703711),(1428,126941823295046977894154269),(1429,1040435979809480854),(1430,128657491206267),(1431,14094177263506634424379),(1432,103915929796773),(1433,8560329687830308921510),(1434,1040435979876753577),(1435,9445818464106941522096),(1436,8892402627797767954608),(1437,981901272838471763),(1439,1148548761561784510),(1440,71637414930178279128506504),(1441,114856808354493030183444602),(1443,96718529974004236287385648),(1444,1720444883825385566),(1445,70124486750210119517356168),(1448,1711436585126076507),(1449,6789163015433339715732),(1450,12080996517),(1451,69124237313642618940594144473237594162),(1453,1711437685778645052),(1454,72544183262028225055809661),(1455,12655029451594557562933),(1456,9445818464106941358256),(1457,129205368479898),(1459,1711436585461702716),(1460,11363613216609780801565),(1461,93091900048575593386844185),(1464,15532428756830967447588),(1465,14020088513049064284189),(1467,1148557008301646014),(1468,132507057873052),(1469,963886874597425235),(1470,1860056472676556894),(1471,631425591512845717163984273600),(1472,7969822195093433688212),(1473,11437373172956055117849),(1474,8892375602349900898457),(1475,77378373745326615895974041),(1476,554661821920421312992421814361),(1477,7969822195093433688214),(1480,140203907596481),(1481,1720444885033402430),(1482,14020097521898660306997),(1483,544988887064780853),(1484,25390246315180194898550802),(1485,140203706269879),(1486,1121528813467517124),(1487,864791192536604731),(1488,106389051217826614904102937),(1489,114856808354493030586097756),(1490,132507124949190),(1491,9408924974309382127772),(1492,8892402629444485013660),(1493,1071983718196330642),(1494,16040362147),(1495,819747501359702073),(1496,4169401054355387564060),(1498,96718677547955176495046704),(1499,9150593986731625611357),(1500,11437260581316170539046),(1501,1144037465285902431),(1502,819754099503210553),(1503,105565599555647),(1504,864790095776915513),(1505,1148550411634155686),(1506,14020088499304699224117),(1507,140200350539946),(1508,123159933796447),(1509,116556353511513),(1510,22971951954095916701679640),(1511,14020088508102268952661),(1512,116556353429560),(1513,2039932),(1514,1139541013624791229),(1515,155585324793874),(1516,11585118262331840045082),(1517,117654254461013),(1518,123159665344601),(1519,7768464964888094933078487689764914),(1520,12544348970109601751060),(1521,6936804533563641110676),(1522,1711436583985127484),(1524,98966449619093),(1525,103366625956796554161872921),(1526,117661972242488),(1527,14020390286112150356027),(1528,68009198652322638539915417),(1529,38388006895682099480059957),(1530,108203546810446375008264233),(1531,3121473),(1533,968378385838825625),(1534,6490965342422546231211364666802230),(1536,15385134050510482464818),(1537,1878059874593038386),(1538,999917878961954969),(1539,999917329071923353),(1540,119855291048031),(1541,4868308207292998783531895990222901),(1542,213860716535842),(1543,12175328514744127152194),(1544,2072696),(1545,968380035307593881),(1546,1015928),(1547,66526963736632),(1548,218259971137554),(1550,1085496718383702214),(1551,3800475178432660226066),(1552,12618009845614873600022),(1553,164382088986652),(1554,2072660),(1555,1720444882751512638),(1556,14020088499305101877301),(1557,1153061708312830135),(1558,139653682085999),(1559,11363577187812761837597),(1561,12617996333166656921622),(1562,130857387475127),(1563,104465954169001),(1564,9187523502032366895240),(1565,12618144953603694714902),(1566,140204713058494),(1567,131957099847791),(1568,115461271246285942704291899),(1569,945862965659067162234245300318),(1570,1153061708111863998),(1571,1121528812863496361),(1572,1121528813467476152),(1573,136345952100408),(1574,11585118260682169860122),(1575,118210855977106),(1576,1745016),(1577,127008022913177),(1579,9371810782839703584831),(1580,1144031967324389459),(1582,1040437629345521833),(1583,66527433252917),(1586,132507124949207),(1587,12544200349672429494291),(1588,67405695009240350505263250),(1590,7859033635463355334792),(1591,130307833028802),(1592,1058466322579734674),(1593,1720444884026613847),(1596,106389051217824416216391709),(1597,11437274093764252966950),(1598,4259921471595942828635844380384738256078733336),(1599,2804103279580172009500),(1600,8892344074404938391712),(1601,1040449724778561682),(1602,309514329740872988889262284853),(1603,140203236196535),(1604,140203907727553),(1605,140754603008193),(1606,140204712976577),(1607,16175128745),(1608,9445818456959444811989),(1609,16175128791),(1610,7121258459103539544200),(1611,8560226107788530876568),(1612,12482699315),(1613,15839617215),(1615,77380144857966264442167465),(1616,14056711752231344865312),(1618,1058467972988494019),(1619,14020088513048594522141),(1620,1711436585125814331),(1621,12416131160),(1623,9187442420744721719442),(1624,105565331071080),(1625,38388006945224995593953350),(1626,116561924382917),(1629,1148524020133863590),(1630,1153061708312879291),(1631,6491123774564741343056225133461536),(1632,954862087989067925),(1633,83571004612693),(1634,8670983146620136677548),(1635,115154353575221052337217577),(1636,1711436585125765173),(1637,140203572158637),(1638,968374537346662553),(1639,1148520721666203814),(1640,11437274092114985525270),(1641,12544348973408069525572),(1642,11437553315291949621286),(1643,117658147291287),(1644,100065961246871),(1645,1148547113099509926),(1646,114855996598637757629038689),(1648,8634062631925674623125),(1650,140754602959063),(1651,8560149538896472227976),(1652,140204444491991),(1654,70126184012817580011569288),(1655,9298167941526634266821),(1656,131956429430987),(1657,9298167940976408666268),(1660,140200350539939),(1661,1148524570225369234),(1662,1153054011597390015),(1664,8707854107422429339785),(1665,999919527357005970),(1667,37783433354953788840624178),(1669,2072628),(1671,136354475966568),(1672,2039860),(1673,67707704972588743253999764),(1674,68623971425746554798507030023783464990),(1675,127005002858659),(1676,1153061708111864023),(1677,4686035996358868475963),(1679,130857454854335),(1680,130857454854327),(1682,4686036005156035239995),(1683,1148554809949610209),(1684,77380144655277889710039200),(1685,140754199847065),(1686,9445818463005818880169),(1687,8892159402627806052505),(1688,8892402629997261095103),(1689,120409141239965),(1690,14020097521898660520021),(1691,140203236507838),(1692,968378385771577491),(1693,1121527164602491046),(1694,119860459299015),(1695,15839617226),(1696,810731503931039785),(1697,139654889947259),(1698,140202632249531),(1699,756674562896650293),(1700,1117024664419246168),(1701,131956831363160),(1702,126458400809073),(1703,127558852534438),(1704,106663836426386),(1705,1139541563380416668),(1706,140754603065527),(1707,9187518994583777738920),(1708,1445724207110955067),(1709,1067454278904684692),(1710,66526292410393),(1711,66527433334839),(1712,11585118262331840045098),(1713,1153061705091571862),(1714,103915929772194),(1715,1117010369560379481),(1716,968380583385440407),(1717,66527433515093),(1718,873797844854939794),(1719,121510733455532),(1720,140203907670207),(1721,16644776040),(1723,983092),(1724,9150593986731289845845),(1725,126455112474729),(1726,77076917049169904550592658),(1727,112163139592379),(1728,140754603008190),(1729,864791194214801465),(1730,136901614297225),(1731,104465887043753),(1732,517281374421898209943651869679310793564210),(1733,161083554103324),(1735,869298094726373530),(1736,77077544364573049471942818),(1737,96718677547956825762471968),(1738,1008908583193346175),(1739,14020534418896909189245),(1740,104465886945430),(1741,7932969250889076621465),(1742,419242000635677959327998158467071926878236),(1743,4612172441275964235802),(1744,140203236507831),(1745,1148544913539522743),(1746,114852565098897387008041013),(1748,8560244127685068505224),(1749,1148547113099706558),(1750,941365035351441603),(1751,102766738411480520912969796),(1752,1053963273782206618),(1753,9445602261634725052576),(1755,139654083764327),(1758,8438096478062827093808221495214133),(1759,5111781310923889757479282345443396),(1760,123159530414173),(1761,1008923978503487577),(1763,123153825914967),(1764,139653010866271),(1765,16643850328),(1766,136354475982937),(1767,140204444623038),(1768,864793395117137981),(1769,123159664599144),(1770,16644907096),(1772,139653681225851),(1773,15705358435),(1774,9372026976514685665375),(1775,140204444623041),(1776,9372081019710214209631),(1778,1117019163640365224),(1779,128658296529007),(1780,864790092890742843),(1781,819754099503210600),(1783,940910600448629962464596279382),(1784,864790095776915560),(1785,72543445194081598597414971),(1786,139654890078331),(1787,140203236311209),(1788,5152356028814992302041032736047228),(1790,963886880972759098),(1791,114856217815451453128179771),(1792,136905372475545),(1794,12483518613),(1795,1144037463138140328),(1796,1148554809815392446),(1797,136353804877928),(1798,7896075759992878325906),(1799,140204444623035),(1800,7932973756138441334953),(1801,105564391481393),(1802,8265096208206829166646),(1803,140754603040961),(1804,136355079962836),(1806,136353804623976),(1807,136905372827873),(1809,1116998272919437369),(1811,105565196886077),(1812,138554573144173),(1814,1013430327178879174),(1817,963874786144231579),(1820,123153423212629),(1822,14020606488581078204476),(1824,15637356632),(1825,1053964373361123525),(1826,138554170097787),(1827,106663500800151),(1828,9371765743541136859193),(1829,100067638714425),(1830,1013430877136019658),(1831,106663500767381),(1833,1153061708514549982),(1835,15503769791),(1836,1071986469458428050),(1837,999920078253432979),(1839,945858734049547451274579886174),(1840,309519165923820844763268423721),(1842,1148538315999994054),(1843,767598994579597709721581092926),(1844,100067638714472),(1846,93094003535883734136274964),(1847,1148547663123808412),(1849,8855301946572114747451),(1854,1117015867118518361),(1856,127006345191574),(1857,1720514708115996782),(1859,873798943896707223),(1861,819738703185780789),(1862,9150593984538440835176),(1863,1747465381138309164),(1864,9298167937128117018710),(1869,427441510614226947383157761527430594650130),(1870,129203757678755),(1871,8781505963632073457833),(1874,9298167936026860560442),(1875,855784545655660693),(1876,756688308402659385),(1881,9298240000213002199125),(1883,138544975421525),(1885,1144046259231162536),(1886,1711473424000327788),(1888,105565331120191),(1890,14094177263506634522718),(1895,15503769771),(1896,127006143709347),(1897,9445818456959444803797),(1898,115461271264321231934931038),(1899,9445818456959444811991),(1900,117655865040952),(1901,959373384130699413),(1904,77379554359467530467483801),(1906,9445651806178696888480),(1908,15347970323293260890150),(1911,140754602909911),(1913,14020390286112150470748),(1914,767597786244073872459924201513),(1921,77682892884760977993367743),(1922,58337681405931763935813792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fc0ecc1f3058d 0x1802098c1310266 0x190466281b50c36 0x117c32486768267) (w 0x3c2c8872303aa 0x64409982f106b2 0x6d602181750ba6 0x174c0d68411058d)) (q (w 0xbc40078591036a 0x64402181750266 0x10c0ba85d314fe 0x24fc15686848267) (w 0x24245c188b682eb 0x22aa0c8c95d11de 0x6b64a888fd1706 0x6d60f481ed0b7d))) (q (q (w 0x75643e8a0d1885 0xbc60f381e30b7d 0x260c71e82d1058d 0x37d4099853703aa) (w 0x19ec6578e8086b3 0x155c0da8a4906b2 0xd6602181330822 0x6ec3038a4918e1)) (q (w 0x10441ac83878c9e 0x292464143598086 0xeee2b081b50822 0xd64099804300c6) (w 0x1584641806286b3 0x292463482ce8787 0xb040998ecf1cae 0x104e1ac80430c4a)))) (q (q (q (w 0x260c6fa81d51685 0x1ac4199824e83ab 0x14dc20985bb03aa 0x4cc02183590d22) (w 0x13bc4e382cc86b3 0x1dac32781bb0c0e 0x10c09983590827 0x6dc2a0813086b3)) (q (w 0x752098c4111da2 0x104c59882c70666 0x176c29b8ed1036e 0x4cc34883590262) (w 0x19da098c68d0086 0x6d417887231572 0x104400583c30c92 0x6d452441d58ba6))) (q (q (w 0x10440ea800f06b3 0x4c42e986910d1a 0xe1a0eac0430266 0x4c42e981d50822) (w 0x4c42e98a7f0086 0x2df44be41318086 0x302c4c18e3d10fa 0xb446888e810b72)) (q (w 0x1ec3488df50a6e 0x292409981310516 0x320c1638043036a 0x6d452480630786) (w 0x75602181330822 0x2cc41538d010339 0x13ac2778d7f0c4a 0x3b440b682cf058e))))) (q (q (q (q (w 0x18c098869103aa 0x4cc20881b505e2 0xfa40ef41d58086 0x17640ea41df89de) (w 0x104a0eac68d0086 0x10c09981d50d1a 0x1ae457586e883ab 0x2d842c08ee4870f)) (q (w 0xeec324820d14e2 0x174c392813300c6 0x29fc098804303aa 0x4c602181d50ba6) (w 0x272099c1710b85 0xcdc69b41d58236 0x3c1d285bc8777 0x4c402183c38ca6))) (q (q (w 0x14d619b8d808827 0xd622a0c65314f9 0x10c2a08413066e 0x5d447143598262) (w 0x38220bac8830f76 0x4c40218359066e 0x104e327860686b3 0x227a2a0c9e11245)) (q (w 0x24346fe88f117d6 0xfbc6814545921e 0x34ec0f98b348b03 0x227a2c8c169052a) (w 0x243448588f107ba 0x193c3ed43dd91ae 0x245434389508b73 0x16ee4b688ab11fa)))) (q (q (q (w 0x17061238a2d1b25 0x22d447688b912b5 0x247c49a8977120e 0x42418985c08c0b) (w 0x80c0fa461b80ce 0x7bc67341af835e 0x19c08485c08c9f 0x243c478889f11ae)) (q (w 0x389c10b4109860a 0xbb617182ec8b83 0x95a32ac6f7186d 0xce4740467199ae) (w 0x1abe32389ee8d0f 0x24aa379c25f148d 0x237a2ddc0410b76 0x29dc1f986ef0042))) (q (q (w 0x260c7138e6c8ef7 0x6c619b81b08f3f 0x1f6a3fccdff1225 0x153405c48678ca6) (w 0x322a453c2c11b62 0x9ac47e48b98e2a 0x1cd24bbc8c911df 0x34dc37d83310d26)) (q (w 0x260a4bcc68f0ca6 0x271e714887f1d7a 0x34dc4eacf030df5 0x392c35149e18ca6) (w 0x27a6208870293cf 0x27824f5cd830d45 0x26bc35149ef8a42 0x28b652f892c9443)))))) (q (q (q (q (q (w 0x25ea4f6c64b13d9 0x51c0cf4a4d8c62 0x133423f4a558422 0x38cc12b82b50116) (w 0xcd458981f1049e 0x1c5c0de408b946e 0x28b43e588fe837b 0xb745fb81fc899b)) (q (w 0x245c36e88fe83fb 0xe6a539c92d131a 0x1a4c5bf439b8b32 0x28b651688fe9557) (w 0x1c021e2c3c51555 0x33ea555c3310ca2 0x17740cb4ab98f42 0xe0c0f481de9587))) (q (q (w 0x77e1c883a50b8a 0xef458588611451 0x7a40da85c510d6 0xd741b083511586) (w 0x292416681e903c2 0x1e8c768800f016e 0x2ae21a8c7350046 0x77c1a883f31afe)) (q (w 0x157434786fd0e6a 0x35220efc693066e 0xef62ae83519b9a 0x11fa0efc68f03be) (w 0xb0a3d1c053099e 0x1a5c0ef42c39a66 0x2ae62f38c9683bf 0x2b0e4718e8b0d45)))) (q (q (q (w 0x6b647e834d0359 0x5b41a6ce410b7d 0xf3c00985e695d7 0x37aa577c3ab079a) (w 0x5b42df85c70bba 0x133c1f4800f15de 0x4c6f54b0999e2 0xe041e683cf0b8e)) (q (w 0x33c42678b0907e6 0x179c1c083cc9613 0x5c40b2816b001e 0x33c458483391d4e) (w 0x1a3c267847f0cd2 0x3522584c1df0aba 0x13d41f4800f15d6 0xe0a575c0210172))) (q (q (w 0xee42df4b25874a 0x3c5d5816d1663 0x19a423f8b25167b 0x37dc2e38dea9687) (w 0x2d0c1f983810b7a 0x21840ef8aeb1a92 0x2bae347855d1612 0x2bac19c8e811a91)) (q (w 0x1a3c584886100f6 0x29f41a84aeb8aba 0xe444538b09801e 0x77c2ae868f15d6) (w 0xee423f4aeb8d26 0x5c461a8e4f0b7e 0x2d1656183391d02 0x335c55c8cf109e9))))) (q (q (q (q (w 0x2d3634782571976 0x1e8c4308b451a91 0x2c004855d0d1e 0xcc41284b4595d6) (w 0x2d3e12c8bc1177a 0x2d3c5accdcd0d45 0x2d964308ac2969f 0x344c5b283391c65)) (q (w 0x36c4059803d169e 0x1a3c5758b4519c2 0x1f6a0efc1df0aba 0x10042b94aeb8bba) (w 0x1a5c0ef4401880e 0x4c72083d683bf 0x28a2203cdcd1452 0x101c4308d4915d6))) (q (q (w 0x3a04706867a95d7 0xce437e873506a2 0x2c22575c47115d6 0x1a3c57583910582) (w 0x189428f844d0aba 0x101a575c1df0a42 0x238c3518e8b099e 0x5c4655824e9613)) (q (w 0x2c265848b458672 0x14c2038071007d 0x3522029c49f10c2 0x672029c0531612) (w 0x59c2e183b11956 0x37345a28a290406 0x2bac02982c106a2 0x13ac6b7855d0d1e)))) (q (q (q (w 0x1484312851f089a 0xef2029c69703be 0x260434780530ca6 0x317c48340538d1e) (w 0x214471e41df91da 0x2402101c6bb0bea 0x77c10188e718be 0x7cc6a28ea705a2)) (q (w 0x11fc1dd8ddb1356 0x18bc71483d9099e 0x2c4427881f11626 0x77e029868f0d26) (w 0x11fc24f83bb1a91 0x13cc58981df17d2 0x77e029868f09e2 0xeec34789ab1cd1))) (q (q (w 0x35fc161440780a6 0x101c19a86ff0e6a 0x1a3c0ef851f0a42 0x77e347898100a6) (w 0x77a161c5ab178d 0xa945c541df8d2e 0x11360298978880f 0x1a3c22689ab10dd)) (q (w 0x260402984f303be 0x3734514444d8d1e 0x1a3c4f7844c8a3f 0x125c1a845ab80a6) (w 0x14c3478a7708e2 0x170e2d5844d03be 0xf32428c3810ddd 0x33c427688511512))))))) (q (q (q (q (q (q (w 0x16ac4d580610b86 0x1a3c22681df00a6 0x390a0efc68f1302 0x77c23b81df00a6) (w 0x77e2ac83ba80a7 0x22a226c9af0d41 0x18c4101408b980e 0x26644cf898b0cbe)) (q (w 0x26ac045844d1326 0x38a40ef81bd1bb6 0x2fa41ec868f0d26 0x13c423f8a190d2e) (w 0x14c28b85590996 0x2864265847f1c0a 0x2c4c02985590a2e 0x14c28b855909e2))) (q (q (w 0x345a045c18d00a7 0x940dc8aa503b6 0x1641f783ed001e 0x133c3d1847f1686) (w 0x76e1f78b24837b 0x181c23f81e910d5 0x5c459841df8cd2 0x2cf401f807d186a)) (q (w 0x211c552444d88ea 0x17602e800f003e 0x267c48286f31165 0x1a1c5b288eb123a) (w 0xe40128ccb0c12 0x11fc020805d00aa 0x77c27783ed089a 0x1a4c2ae868f037a)))) (q (q (q (w 0x14c32681db0116 0xce46cc40398d2e 0xfbc6788aee80bb 0x6f6267847f0cd2) (w 0x1fe4084c1091215 0x36f44db887f148e 0xc4447183310c0a 0x9466581af0c12)) (q (w 0x393c007805d00aa 0x2ae40c781891d3a 0x33c44af83cf079a 0x11d433483ef07da) (w 0x21844d586930082 0x15740458039037a 0x15602986510d1e 0x940a1815f1d39))) (q (q (w 0x13d41f783ed001e 0xfbc72c41438172 0x8400f88330c5a 0x33c44af83d08313) (w 0x50c27a85e7002a 0x31320a1c1890172 0x24744cf8cc90fae 0x18240d08ac311d6)) (q (w 0x29c2778d3f0c0e 0x1574430807d007e 0x63e02986510d1e 0x5943e58cbb0e69) (w 0x2d3456085f2835f 0x1f2c0d787351572 0x2c1d5818f0672 0x1a4c32880550286))))) (q (q (q (q (w 0x15740458039037a 0xe634b868f00a6 0xe402986511081 0x15632883c48073) (w 0x125c03083ab0799 0x1640c688df12f2 0x14c65284cf08fe 0x22e27984f119e2)) (q (w 0x25e40a1c9ab1b95 0x2fa423f849f0d1e 0x22e01c84f30116 0x22a0c7c18d0171) (w 0xac40cb408b8d2e 0x6f64ea8702835f 0x14c290868f0ca2 0x29f201cc0390116))) (q (q (w 0x19345d5800f075e 0x384c416892a8117 0x25fc4b688ab1192 0x10441d785c483b7) (w 0x6d430041df83de 0x147c4c043af8582 0x74c0fa816702e2 0x77c1d7862d03ae)) (q (w 0x75e009815883a7 0x1a4c0e983511301 0x14c347855d0ca2 0x1a3c02a80390726) (w 0x63a01cc69700a6 0x286434986510312 0x15602980390ab2 0x77c4c089ab1961)))) (q (q (q (w 0x194438183310672 0x132c02a803b08fe 0x156428b868f1432 0x3a7a01cc0530072) (w 0x5b4007403b8416 0x2d62029cb2514ce 0x1564d7868f0aba 0x37c20c4c2ad0f3d)) (q (w 0x154719818f9af6 0x1a3c4c0855d066e 0xf4c009818e80ab 0x13bc029805483a7) (w 0x74416640558072 0xcdc349805900aa 0x2fa441482cc80ab 0x127c4f5405580aa))) (q (q (w 0x74602a847f099e 0x1a3c0e88e3305f5 0x11fc267807b066e 0x27aa0e8c55d00aa) (w 0x74416781e904ae 0x133c03d849f066e 0x260402a847f0aba 0x5b41e140558d1e)) (q (w 0x74a0e8ca670baa 0x133c23f866912be 0x2d2c0af819c83a7 0x7c2a686790792) (w 0x2d540fa41df8416 0x21844f54351832e 0x20342ae81d3075f 0x920e9c0390d1e)))))) (q (q (q (q (q (w 0x5341f4866d0296 0x5ac0078165079a 0x19a402c8ea712be 0xbea0a5c4cf08fe) (w 0x52c03d814d80ba 0x157434783390dfa 0xe434983070c96 0xbee1b488b28297)) (q (w 0x1540a581d31301 0xe434781d1101a 0x15601c864b1912 0x52e68982af013d) (w 0x133c08d807f08f6 0xa4c00989a283a3 0x7460e883ae83a7 0x7440e9807b00b9))) (q (q (w 0x148c4c08053031e 0x13a4347880d0aba 0x192c644803900aa 0xf0458540538072) (w 0x5ac0af8679055e 0x46c3b682c1040e 0x2d40db8b05061e 0x1a4c347833719f2)) (q (w 0x133c01c864b0aba 0x31b400982ae80ab 0x746267807f013e 0x74c160c18f1301) (w 0x2e453e80d503a2 0x157402a8ce1114e 0xe4325868f0d26 0x14c6d88391001e)))) (q (q (q (w 0xce40b5825680ab 0xda64f58980861f 0x15403d8861061e 0xe44007868f0aba) (w 0xe43258c8900a6 0xce40b581f480ab 0x61e19b818682d7 0x256449982fb1209)) (q (w 0x7ec3e289eb123a 0x46c0e881f590c2 0xbee6bd8dea83a3 0x22e419880dd1bc9) (w 0x6ac0b5818703a2 0x35bc2758479040e 0x3c02a84f90a46 0xe4349855d0c96))) (q (q (w 0x1a5c02983910d1e 0x1054185833a80a7 0xcdc16483f3088e 0xe434980b70f42) (w 0x1e8c1d740558016 0x376347855d00a6 0x241445989b70c35 0x24744cf89591266)) (q (w 0x3740c3c97511d6 0x1574349868f060a 0x37602980550f46 0x520a6c3390299) (w 0xeac0df83d10076 0x11340118447101a 0x393c27a847f07e6 0x37419c814d19ae))))) (q (q (q (q (w 0x2c004855d0d1e 0x1543d180390c96 0xe43258c8900a6 0x123451489588077) (w 0x323c1cb81fb1042 0x3bd446740dd974a 0x63c3e2891d1266 0xeac1e9801303f6)) (q (w 0x373406e41ab901a 0x157429b80710356 0x1a4c27c868f0c96 0x11c400581b10072) (w 0x13ac23d803f00ca 0x299a038c0530076 0x32144cf40dd82e2 0x1a8c4ba88eb123a))) (q (q (w 0x10e40b2835104b2 0xeac1e983cd002a 0x1f419c80dd101a 0x11ec01f807110c2) (w 0x192c2ae853708e2 0x13ac27c868f0d26 0x35bc103800b0362 0x322401c80530076)) (q (w 0xee34b80390c96 0x2604038cd7b0d41 0xec412c82af186a 0x1f6636809f1a26) (w 0x1f4430814d06d1 0x192c2ae811b08e6 0xf458986690d1e 0xec6d880b300aa)))) (q (q (q (w 0x192c644803900a6 0x4c0cc403d8072 0xf423b803a80a7 0x35ec34f403b8d2e) (w 0x19e202ac981007b 0x2e41e4800b18de 0xac402a81df0c9e 0x381423f849f099e)) (q (w 0x79419c83371ae2 0x1a4c27884f30e06 0x2e44325868f101a 0x27b203ec03b0072) (w 0x60204fc0390076 0x282c0fa40dd899e 0x1a4c16080dd00f2 0x16f45cd84f91722))) (q (q (w 0x340c29180b910a2 0x192c03e803b013e 0x2e63478039101a 0x52e08d84cf0295) (w 0x7d40c0c4bb0ce5 0x1bbc702814b0333 0x2e6c05c800b076a 0x1f427c8523013e)) (q (w 0x1a4c01d864b1722 0x241203ec68f0072 0x256449988b315fe 0x238c4f58993133e) (w 0x2a3c455409f8622 0x6ae42884f68173 0x1a4c347803b0331 0x6c605c88e28333)))))))) (q (q (q (q (q (q (q (w 0x6fe01d8e4300f9 0x28dc2c78b3f00fd 0x1c0a0e8c693066e 0x52c0c08861013e) (w 0x13e4291847903a2 0x1a4c01d8a37037e 0xe4325807d0d1e 0xce43bd814a813f)) (q (w 0xe4401d868f0e06 0x6fc291809f19c2 0x2e6c0cc407d80fa 0xec0df84f900fa) (w 0x4c636407d813e 0xe4325807c813f 0x1a5c01d80391722 0x1f601c84690077))) (q (q (w 0x52e33781e10c01 0x1645bc8ccb174d 0x60601c84cf08fe 0x6c20ccc0b30add) (w 0x534182818710c2 0x1574347819900f6 0x474349807d060e 0x39ba0a6c03b0302)) (q (w 0x108c0a6818796f2 0x244a0a6c0390076 0x13a430141098212 0xec0a681b19ade) (w 0x5ac17d414d8072 0x22c00781b9026a 0x22e1c880390c86 0x23c0cf8dcd1005)))) (q (q (q (w 0x66401f814f011a 0x203404580090166 0x1f4183868f0aba 0x53423e86f70d26) (w 0x61c00f86430296 0x260401c803b0846 0x6e4303408b8d1e 0x664074800f09de)) (q (w 0x11f40c3808b023a 0xe4401d84230c86 0x1a4c03e8307029a 0x81c33b408b8072) (w 0x3a2046cb79004a 0x6e430384ef0b76 0x218408e8199001e 0xc1c0a683910aba))) (q (q (w 0x2343e5869300fa 0x108c347880d0116 0x23e01c803b0c86 0x24cc2da87e31b25) (w 0x3fc5ac891d133e 0x181c4db84ef01d2 0x1bf418881eb11c6 0xc14046808f00b2)) (q (w 0x108c321808b0f96 0x1a3c2ae880d0076 0xe4349807d060e 0x1a5c01d80390362) (w 0xe438a8e1680fb 0x42203ec03b00fa 0x238c3028d9f136e 0x44438186090622))))) (q (q (q (q (w 0x1a3c0c0847f0976 0x2e6c5c884230d26 0x29c65280390c86 0x63403e84f31c0a) (w 0x10446d5408b8076 0x62c5c486a2811b 0x3c0ac8e9d02a2 0x2cc06a866d03de)) (q (w 0x44437d8703003e 0x108c4d78473030e 0x2e6c406808d1722 0x13cc01d8ca50c86) (w 0x22c347803900fa 0x367c3048110811b 0x267c49989050626 0x1a4c34788eb123a))) (q (q (w 0x2e6c5c8818d0846 0xec65280390c86 0x23e03e84f3014e 0x18244c18d9f1229) (w 0xc440f288e30cf2 0x12ec2498b3f075a 0x1a4c045808f011a 0xe4321868f101a)) (q (w 0x63403e84f3014e 0x61a03ec6970076 0xec211807d0a46 0x1c4c769403b8072) (w 0xe601c803b0ab2 0x232201dc9a50285 0x171c2e7807d8fb6 0x15743298e8d12fe)))) (q (q (q (w 0x3522045c9810072 0x22c01c808d934a 0x24fa045c9810aba 0x194c03e408f8072) (w 0x25fc2e385cf00fb 0x3a62ed88668167 0x2092084c1671a75 0x238c709815305a6)) (q (w 0x24ac47e83130b7e 0x176448a80e91a42 0x128448740e98ca6 0x296c51c41119226) (w 0x4763e38823048a 0xd64021869101d1 0x22e4bf80390116 0x1e82074cabf1155))) (q (q (w 0x111c33c845f082a 0x292416481e105ee 0x5363258337016e 0x24ac03e827d0d45) (w 0x2694045880d1302 0x252203ec0390aba 0x35f2096c90d025a 0x2e5c46d416b82ca)) (q (w 0x2c6a0c0c93d1246 0x231412c89af0caa 0x15744d281811006 0x15ea0c3c0390116) (w 0x204c1638021046e 0x34bc52a819f03d2 0x5ac4f5807f0026 0x35ac12c8d7b0416)))))) (q (q (q (q (q (w 0x61c0a6893f118a 0x157403e880d134a 0x254401c808b066e 0x28820a6c9810aba) (w 0x192c38386951aaa 0x534340808b134a 0x5ae03e855d0072 0x9644d786551aa9)) (q (w 0x192c0c08803118a 0x534340808b134a 0x60601c807d0aba 0x23d446081d31145) (w 0x1a8c52f827d04fe 0x74c46541879246 0x99c13e88ad11fe 0x23ea0c5c92d158a))) (q (q (w 0x66646388a903a6 0x234445a81d3120d 0x227c0e988f0833f 0x6640cf8223117a) (w 0x6c64628ac504ce 0x67c2cb80071231 0x2b1413381b10332 0x35ac0c585cd1256)) (q (w 0x6041138187118a 0x20344d2853702d6 0xe40a686810116 0x230a0c0c07d0aba) (w 0x297c13e88f703a6 0x249455f88a50d46 0x5343408181129e 0xe44d2807d101a)))) (q (q (q (w 0x347a0a6c08b0aba 0x5340218dcf0ba6 0x22e01c808b0c96 0x22c45c80b31ad5) (w 0x15744a88981011e 0x1bf20a6c3bd0167 0xcc417a82c703da 0x26ac6b541818e16)) (q (w 0x77406f830c830f 0xd9c1b68d7f038a 0x2d8433b8cab0373 0x192c38a820d101a) (w 0x22c198814d187a 0x5362ae8039134a 0x28e4052839d07c9 0x220c442882310aa))) (q (q (w 0x26646df860b179e 0x251c4ac8975134a 0x1ef44c9899f0d76 0x5344c586810302) (w 0x14dc01c84d90166 0x322a052c08b0aba 0x29402180b38e22 0x1a9a045c0390116)) (q (w 0x26c449188f504ce 0x53670a87a6814b 0x99c11086bf00d5 0x240c739899b000e) (w 0x25cc4ab89311236 0x1334052869f0b92 0x1ae4d287350f96 0x2964918a5f11e9))))) (q (q (q (q (w 0x23fa0c0ca5f11e1 0x5340cf41bf94be 0x20842e6826710fe 0x28e434f86a3158a) (w 0x169413981b0829b 0x53434f86a30b9a 0x5364958181037e 0x6064928a5f11ed)) (q (w 0x1a8a052c0a5029a 0x6c20a6c9a50316 0x2b140cc819f000e 0x1a7c35185cd04e6) (w 0x29411f814d122a 0x1a04035880d011e 0x5ac29b808b031a 0xe42ae89a500fa))) (q (q (w 0x17346c388c2829b 0x254c532869f11ba 0x20340528339029a 0x22c0c6868100d6) (w 0x269403e816b0a6e 0x1ae49580390aba 0x211a03ec70b1c2d 0x13bc00780511ab6)) (q (w 0x1804303816d07de 0x6d42df8bbd175e 0x1a8c2e382590b72 0x15744d286510d3e) (w 0x1ac45c803900fa 0x5c41a640a58116 0x15744d28651014a 0x2964c0808b0072)))) (q (q (q (w 0x19dc0dc825916b1 0x1c54106880d16c2 0xcc44d286511a92 0x294340806b00fa) (w 0x22c0c6855d0072 0x10c2ec841080d7 0x176c2dc407d8072 0x5362da87e2814b)) (q (w 0x10c62287051305 0x22c035807d0072 0xc4c0a686e682d7 0x53647d88c70442) (w 0xe1421c80f31aad 0x208c41e8cd30ae6 0x1e9c44188871032 0x294328814d0a12))) (q (q (w 0x220a079c0390086 0x1e9c1108263023a 0x3acc48188cd1ce6 0x10c052865101e6) (w 0x23c48a892b0072 0x373c62287110e0a 0x634035804300fa 0x5ac01c85370116)) (q (w 0x230c16a8cc681e7 0x24946f788f712ae 0x15740b5891501e6 0x1c143888dcf031a) (w 0x10c052807d188a 0x3ce045806b0072 0x19440b886a90b7d 0xe4021807d188a))))))) (q (q (q (q (q (q (w 0x24a40a68972823b 0x255c37388c2829b 0x534250892511ee 0x18245f788890ea2) (w 0x17640da86010d22 0x4740798111058a 0x1c4438280a5011e 0x10c03e8dcf188a)) (q (w 0x22c0c6865100d6 0x88a035c55d0072 0x340a003c007172e 0x1b7c72d407d8702) (w 0x99c60b408b9aa6 0x1f42e2408f91fa 0x33c46d440f38016 0x93c2c382568223))) (q (q (w 0x4741da8256823b 0x5ae325884c829b 0x26ca046c4810119 0x171c4f4416d84ce) (w 0x1ac32989810d3e 0x62e01c8481134a 0x2360c580390119 0x24ac0c5ca5f11f9)) (q (w 0x67e5cd8b910333 0x2694046806b0c96 0x24aa046c4810072 0x26020d8c8fd04ce) (w 0xeec4bd408d811a 0x2344a841b980d6 0x74660b896c837f 0x77e4d289bb12ad)))) (q (q (q (w 0x25b401c83c70371 0x2cfc4a841b992fe 0x23419b81b90c96 0x1dec1d38a0a8373) (w 0x34dc32981ef01e6 0x3ce0df81b900d6 0x399424b83a30ef5 0x3cc6a441f5893e)) (q (w 0x1ac0dc81bf03ea 0x6fe2c0800e81e7 0x1bec0f5808b1935 0x2a92045c6510e06) (w 0x1ac32886fb0db6 0x7ec04581be83f7 0x1ac0dc816b01e6 0x27840ef89528117))) (q (q (w 0x2e445cd818082d7 0x5ae4d2816b0c96 0x6063bd830f001d 0x6fe03581f50331) (w 0x6fa0efc2d51b11 0x3cc3258b911736 0x6e4046806b02d6 0x6f2046c0390116)) (q (w 0x1ac04686510116 0x21fc3e981de8117 0x1944035819e81e7 0x77a045c08d0116) (w 0x38e449f408d8442 0x260401c808b02d7 0x1bec35489e88117 0x22c021806b0ca6))))) (q (q (q (q (w 0x21e4464406b8072 0x24020cfc97f0117 0x23220dcc9190626 0xafa0dec92b04fa) (w 0x3a3c16f41bf8162 0xb9435141df85ba 0x244c07388d683eb 0x7ee3258d5481cf)) (q (w 0x24fc103c4a312a1 0x2604131c1990447 0x1c5c2ac86531736 0x357a157c03900d6) (w 0x23d449182b19362 0x1ac3848982858b 0xabc0c382c485bb 0xe403587130e2e))) (q (q (w 0x13e416882c2830f 0x1ac2ac8af116ce 0x61e0c389508587 0x357a162c4a31381) (w 0x61c4c042df8b92 0x2524462895a830f 0x236c73088c085cb 0x250449189b1128a)) (q (w 0xbde01c88c51286 0x230c2e486bb1069 0x255c4aa895311ba 0xb9601c82e505ee) (w 0x233c35d860b07ed 0x267c4cc893311d6 0x38cc17289931316 0x333c167811d04b2)))) (q (q (q (w 0x1c2438b87130b1e 0x7b43178339055e 0x15640c38b9b03e2 0xce40a6411d80d6) (w 0x1ac2ac8b9b03e2 0x254c25181f4829b 0x17241d041f59282 0x128c53241f583ea)) (q (w 0x25144ab893111d2 0x7d601c81f50072 0x5340fa845911d5 0x1c4c1578187023a) (w 0x47601c806b0e2e 0x156450583cb0925 0xb7c4cd414d80d6 0x61e483898d126a))) (q (q (w 0x24b40fac9ab1abd 0x1c5c2ac83bb11fe 0xb0a157c06b0e26 0x1724570884910fe) (w 0x5341cb8187055e 0xeec08e83370b1e 0x1c4c38b87090ab2 0x7d4481414d80d6)) (q (w 0x15641dd814d1262 0x53603587130e2e 0x240449782df130d 0xeec0a68991030f) (w 0x1ac38b87130ab2 0x24c40468902829b 0x23603585591236 0x28c424f84c313d5)))))) (q (q (q (q (q (w 0x1ac2ac81250ef6 0x7d615888f4824b 0x127c05381ab1cc9 0x1ac2ac8a2d14e6) (w 0xf6427c8e4c8357 0x1ac43f8b211746 0x35341cb8e64855f 0x1724157884915c2)) (q (w 0x391430581ab0b2e 0x21fc3e9808c8357 0x28c2046c91b1ce6 0x1f0c52f8065093e) (w 0x884133808d0f8a 0x1ac48d89311206 0x2340d58186811b 0x5347228983024a))) (q (q (w 0x1ac38487170e26 0x26ac3504125823a 0x2e6c0f88ccf04b2 0x4942ac83391a6e) (w 0x124a0a6c06b0e26 0x25fc03585591a9a 0x34e40a6818100fa 0xce45cd8d3703e2)) (q (w 0x1ac3898559024a 0x1bea03ec981023a 0x156453c411d8ca6 0x91203ec07d00d6) (w 0x30bc6ce412594ae 0x18443ec414d85a6 0x22fc14088a08303 0x6ae19c8286830f)))) (q (q (q (w 0xa1e46289bf12a5 0xabe49684a31375 0xac6306860f0eb9 0x3ce035855901e5) (w 0x16fa161c7f11dd1 0x2c746af81530b8e 0x193448a85b50f8a 0x1ac2ac8dab0622)) (q (w 0x24ac64c826705ba 0x23f40358717031a 0x172465842dd80fa 0x99c14342df922e) (w 0xabc49141f583ea 0x7d647e81f5124a 0xa1e03584bf1461 0xabe13389bf1319))) (q (q (w 0x1ac38b818d05bd 0x1f0c07987c485bf 0xb7c35f82210626 0xa1c0328267055e) (w 0x1c4c38b870903ea 0x35b2079c03900d6 0x26bc6c1819700e6 0x3cc495419784b2)) (q (w 0x26fa079c06b0e2e 0x65e3f18bfd032e 0x18242798aa51c8d 0x21fc3d38ca909f2) (w 0xc440f781e5032e 0x23fc16a8651167e 0x3cc48388f311e2 0x7d41438a7707de))))) (q (q (q (q (w 0x6342ac80610072 0x1ac38987170e12 0x234462895680c3 0x240c49886bf04ce) (w 0x18448d899b128a 0x1c4c03e818d05ba 0xe403587090e2e 0x15643288b9a80c3)) (q (w 0x18603e806100d6 0x3bbc3e58e1703e9 0x1ac2ac86571606 0x23603e80610072) (w 0x255c4c482c51205 0x3bbc01c8e53128a 0x1f2c03585591606 0x2aac03e8061011a))) (q (q (w 0x1f4030806b0ab2 0x99445940619302 0x10c387811c80fb 0x1ac01c80610ab2) (w 0x249425189228073 0x1ae1d3806280c3 0x2312046c0391309 0x3ce49f89511c96)) (q (w 0x3be07780ed048d 0x206a08ec7c70391 0x63613882e30a02 0x1d441158a8d0ebd) (w 0x72444487bb0f8e 0x65e171831b0e32 0xb8c0ff8af50689 0x7840f282c683eb)))) (q (q (q (w 0x1d7422e87ae848f 0xa1e402898284cb 0xabe1d5800b00fd 0x66a162c9ab1c15) (w 0x387216ac14502c2 0xb7634882151356 0xb740ce8165055d 0x3a157c2a50026)) (q (w 0x1cc1d182dd94ba 0xabe1528013055e 0xb7e0e28be30049 0xf541e9810f082e) (w 0xb9615280131702 0x8240ce81ef06c9 0x201427d896885ef 0x85426a867885f7))) (q (q (w 0xabc1e8841f058a 0x4c16285e3088e 0x131c26784d7054a 0x4c2f182f7038a) (w 0x131c1628091054a 0x2542048c4d7099e 0x8240ce42c59842 0x17740b3c167060f)) (q (w 0x4c15280910617 0x71478280248123 0xa94009830a861b 0xe3c0e282f6869b) (w 0x82426d43519c9e 0xd441e983a300fe 0x1440448a5d1c9e 0x1fe04882a50026))))))))) (q (q (q (q (q (q (q (q (w 0x244172834d055d 0x8ec3bf407f80fe 0xabe0068cec8477 0xb96228844f1299) (w 0xbee17282fb08d9 0xd4603f85e51c31 0xd42051c0390145 0x51456b43518d2e)) (q (w 0xc341c78e4f06d3 0xa940098b8100ae 0x45468743a18122 0x1fc2f285c70742) (w 0xda400743a18d2e 0x15c044830c875b 0x43c16f4089854a 0x24415280891702))) (q (q (w 0xeb41d183cf1b5a 0x24415280130742 0xfd2044c35100e6 0xc361df8383081e) (w 0x15c1c1c10f1701 0x51c1a943a1854a 0xf3c1c781c5004a 0x28c00983a3061a)) (q (w 0xd441a6807f0bca 0x18941d680910742 0x1cc2f182a50026 0x1fe044807f06a2) (w 0x3c1c783eb15f1 0x65464a8145004a 0xa94009820903de 0xd4403980910742)))) (q (q (q (w 0x1fe34a808900fe 0x2262af80390ac1 0x4c03f8a6d0932 0x29b40448369189e) (w 0x4c15280a100a2 0x14e432d409180fe 0x259c4ac8d7905f6 0x51e34f89a5128e)) (q (w 0x6564d285c712da 0x51e4b689ab028d 0x313c24d41c5934a 0x13c4679815885f7) (w 0xc3601c80350146 0x4c152823b0141 0x17940ca423b80fe 0xe941c0830d0476))) (q (q (w 0x1041d08a6d001e 0xbec34a80ff00b6 0x144048840706d2 0x1fc00982a50142) (w 0x178c2f281c4832b 0x105c52a8024838b 0x8ee0ac83d3102e 0x28c11d41c5838a)) (q (w 0xd340e28039006a 0x2441b482fb032a 0x16c02880ff0d2a 0x29b41d084070082) (w 0x1fc15280130142 0xf441c7800e806b 0xf42048c013088e 0x3c1c784f10832))))) (q (q (q (q (w 0x4c05180910222 0x131c04484cf09ae 0x178c048411189a6 0x25416f8111028e) (w 0x133c26984d7093e 0xa941b48035098e 0x24401240958026 0x246152801314aa)) (q (w 0x134c26b849f028e 0xda401a84c7099e 0x51a088c013054a 0x135c24f81110bc6) (w 0xd426384cf09a6 0xbdc11b8a988223 0x4c152809b0412 0x444051819580fe))) (q (q (w 0x25601a84d7012a 0x111c33c841f07a1 0xee0ce81f10076 0xec2f180a3028d) (w 0x25402882df0412 0x135c24f82a50026 0xd426384cf09a6 0x15c0878b528077)) (q (w 0xec04ac07f054a 0x283c75b846c8077 0x25b422780831042 0x2c5a051c951127e) (w 0xecc39680a30e2a 0x127c01d83970772 0x131c26784d309ae 0x127c051403b806a)))) (q (q (q (w 0x28e26384cf09a6 0x25646bc8539132d 0x25b434f894712ce 0x28c01c81950b8e) (w 0x135c26384d3093e 0xec07f8035099e 0x2a640068d508147 0x8542f18d2f0122)) (q (w 0xe5c0a18095054a 0xd426b849f0146 0xec07f809b00a2 0xee03f8013054a) (w 0x2d4c11e835f1531 0x50a028c07f054a 0x127c1b081f116c2 0x25416f803509ae))) (q (q (w 0x61403f82a516a6 0x26e01d804100a2 0x7c40f780890e05 0x28e01a84c709a6) (w 0x221c41e857512d9 0x2eec4c188050da2 0x186421084f11bea 0x111c33c83810c12)) (q (w 0x1cac0f885610122 0x133c263849f06ce 0x28c07f809505be 0x2d4c02881850136) (w 0x1fc152803b0082 0x3c01a84d709a6 0x1440a2830703de 0xa9401d80410026)))))) (q (q (q (q (q (w 0xd426b849f1baa 0x135c4d58d7280a3 0x2a440414091806a 0x20ec41b8823141a) (w 0x25ec4c28dc10aea 0x43e34f896d12a2 0x14dc67783ab07a1 0x2c05b8681021e)) (q (w 0x267405e40b7888e 0x28c01f8983016e 0x24410a8d2f0136 0x2d4c07f80511baa) (w 0x4c01d804105be 0x134c24f807f054a 0x135c2638095099e 0xc2c34a8035806a))) (q (q (w 0x59a01dc2a50026 0x53a01fc013054a 0x1460ce819b041e 0x121c5878003073d) (w 0x1d1c3fe844f1866 0x2460f480e480ff 0x204204ac2e307cd 0x26e10e86150b3e)) (q (w 0x27fa051c59d0c29 0x12a461040b782d2 0x6cc375406780ce 0x37c08d40bd965e) (w 0xe2c07182c881bf 0x3960b28cba81c7 0x248a087c2f114e1 0x2492088c9350a02)))) (q (q (q (w 0x46e452894f1576 0x249a0a1c2e51675 0x1ba40bd88f90636 0xdfc0d941458dd6) (w 0xb9449c414798ae 0x316401c81438286 0x6162a58a3882cf 0x298a0cac37d14e9)) (q (w 0x5bc2df419b941a 0x71629e8d1a8367 0x261411bc03912c1 0x319c04d87388477) (w 0x26e507846b0812 0x2042001c0030711 0x134114809b0146 0x1ddc3fa885d0006))) (q (q (w 0x10243ac8745003a 0x1b4423581cd019a 0x283c35e845117ca 0x1344288400390fe) (w 0x1294112409b8e4e 0x252c45b89371242 0x2ed2051c90912ba 0x176403140cd9ab2)) (q (w 0x124403141cd874e 0xa7c03982dc844b 0x111443d40738026 0xb762ef84408453) (w 0xc6c12d82190129 0xb7626882dc85bf 0xb9610a85e31671 0xbde22585e307a9))))) (q (q (q (q (w 0x8be27d8451045d 0x335217dc2730391 0x2d6a183c26b02aa 0x385a185c60f05d2) (w 0x1fa44e2430d8e22 0x1f1c3e64351941a 0xb4c342893e86a7 0xd86253857486bf)) (q (w 0x2b1a1b4c2a51445 0xdfe00980750d16 0xc1e5fa87c9060d 0xbda039c3a300e5) (w 0x1c0217bc4d30026 0x2fea1c5c7130ab6 0x14c0d7438f8512 0xffc0e180a880a7))) (q (q (w 0x138c36b812f06f2 0x20bc44182bb0572 0x259a097c6bd0faa 0x1ada0d7c9470a02) (w 0xb5a1cfc2a90992 0x101a1d0c1690bae 0x16f21d6c11509a6 0x56c35143af8bf6)) (q (w 0xed648886e88767 0x25821d9c8750765 0x30244b643b98a02 0x34f41d743bb930a) (w 0xe9c6b343af882a 0x1a821dfc063077b 0x1dc5d783c18b8e 0x359c24f83bd0932)))) (q (q (q (w 0x1de4c083bf0bba 0x171c0f982550cf5 0x1dc03c8063186a 0x359c1de849f0932) (w 0x22c4258894480ef 0x9561c883cc80f3 0x166460043bd874a 0x13f45658b50877f)) (q (w 0xf165218be08787 0x37d476a43c79a6a 0xf2e29e8ae88793 0x236447985a11141) (w 0x18d463943cd924a 0xf461998b62879f 0x1804303841507e1 0x2834378819087a7))) (q (q (w 0x646441887d0f8e 0xf9611084b91771 0x1b42029c5e300a5 0x184405443e79596) (w 0x6960d280a887d3 0x15ca1f5c7210dc5 0x1652080c5750202 0x36ca1f6c11509a6)) (q (w 0xc0469443f3841a 0x2af41b243018a5a 0xb4405382ca87eb 0x21fc40486d509ca) (w 0x1ca41b743f78d7a 0x78c33b436f822a 0xd4c4bd440783e2 0x5ee0bd896086a7))))))) (q (q (q (q (q (q (w 0x10264b08451127d 0x294a207c31307c9 0x22458144158a6e 0x258c25b88e6882f) (w 0x10664b88943115e 0x22aa211c6c712d1 0xc7c5f944419516 0xf161e28a86888f)) (q (w 0x9bc0cb444d900a 0x1bea22cc219032f 0x1b1c4b044698ab6 0x11ce363897c88e3) (w 0x11c6239847112c5 0x108e59684231329 0x11c401c823912f9 0x11c61d485bc8473))) (q (q (w 0x292a051c1670145 0x18cc44544739566 0x23dc4aa890f1d22 0x524214891288eb) (w 0x21f450684750a86 0x11cc6ee8de10da6 0x15820a4c9851c52 0x10c2ed803900d6)) (q (w 0x399c5f785448853 0x22440c887c71046 0x2cac0518ab1028e 0x10a42ab807b0136) (w 0x1a4409882390a6e 0x7cc317868d1c52 0x3c01c81630b7e 0x243a051c0430bb6)))) (q (q (q (w 0x21fc7338bef07ba 0x1bac448888f0f8e 0x26c5958985028e 0x18bc01c813100f6) (w 0x176c00781630b7e 0x3c0b189ff0086 0x37a407341918086 0xc14495812d1bf2)) (q (w 0xd9443286ee81cf 0x52416880e7054e 0x6441d3807b1656 0x16fc0f381f30146) (w 0x8e4007816313e6 0x1a442ed80390262 0x1ee021868d1c52 0x10a051c03906e9))) (q (q (w 0xe9410240e78b22 0xd9203dc04300f6 0x53c00f84110232 0x1a4402185db1aca) (w 0x26c26082a70012 0x1ec02185db0412 0x3f4692891480f7 0x4c44c189851256)) (q (w 0x1ec3468e290072 0x10a03dc043191e 0xa2c0514119991e 0x1ec08c80430bb6) (w 0x42402140a38d1a 0x3a9443f8cc88233 0x4b65258ae9111e 0x124c24b83a90ef5))))) (q (q (q (q (w 0x464317812d0a6e 0x311c2c88e291306 0x1324348898511c6 0x4c4346828b0146) (w 0x1ec02185db0072 0x2f44e3888e8147 0x4c44c2868d0472 0x10c2c880a30072)) (q (w 0x424021862f0c92 0x42634780a38086 0x2dc202dc05b0cc5 0x8aa08cc1c905c6) (w 0x9c31f412d948a 0x4c60f886fc804f 0x93a08ec11d18f5 0xf2a098c32f0262))) (q (q (w 0xbd4399414989fa 0x207c440891e829f 0x6462848a8a82c7 0xcdc0e4c70f0f05) (w 0x229402483c6840b 0xa9e46e894d12ba 0x249a1bac7170f95 0x2405d41118222)) (q (w 0x2e00580ba8013 0x3442007c02b001d 0x79c0a5402b844e 0x52e2e683068177) (w 0x7d2183c69b01f5 0x1b342e041f584de 0xf2637283c88753 0x80a1afc33d06bd)))) (q (q (q (w 0x96c08e42038bd2 0x53610d814c823b 0xf2e66487d71ac1 0xa4c1eec4c706fd) (w 0x283c0018be08853 0x1c3c14881308007 0x11d618e852e88e7 0x44e08981f306d5)) (q (w 0x178c172867f0c46 0xdb223bc2150896 0x38b223cc115051e 0x1544512447b874e) (w 0x105e68c841688fb 0x43a246c1691665 0x19ea24dc44b0e52 0xa3c1a744a5865a))) (q (q (w 0x4543948368896f 0x153c18e86ec8973 0x130e18d82fa8983 0x391a266cd4f049d) (w 0x32f226ac0090016 0x35da26dc7150c8e 0x22ac46482750502 0x9f41378d7684eb)) (q (w 0x2602274c8c91256 0x232447182771c02 0x13ae13a84e91c52 0x13aa276c6491a41) (w 0x154c07c44ef8056 0x13de2698c8081f3 0x260427dc4a301a1 0x15228fc4eb09de)))))) (q (q (q (q (q (w 0xbfc4a8851f09de 0x260413588fd04ea 0x15627588c909de 0x9ac47e832d09d1) (w 0x9d646484ef1302 0x9d402a82590cf5 0x13bc4c0826b11fa 0x183c4ed40559192)) (q (w 0x9cc58f426b92fa 0xa4c03a880e84eb 0x1924106867689d3 0x1924238850c89d7) (w 0x13be39484ea88e3 0x147e2a1808d1791 0x14864b685090875 0x1a441ac80a31c0d))) (q (q (w 0x11646bb45238072 0x10c4b085011256 0x23f44c0868f127e 0x260443b8e011192) (w 0xc4456e8ad28a5f 0x171c3f882c31092 0x135c34886b7055a 0x55429789850e1a)) (q (w 0x1544be887711fa 0x10244bd8ddb1192 0x1b344c0868f0086 0x1c3426b89e48587) (w 0x1404001452f90ee 0x23f4760811c8007 0x21f46d245459256 0x258449f84090fd6)))) (q (q (q (w 0x15144c280390d1e 0xa8c49588e3055a 0x23f416181550552 0x25ec6ed897d0d76) (w 0x5ea151c8c91302 0x30b41c38537180a 0xa5c29742c3930a 0x153e70088768a5f)) (q (w 0x24ac16182e31aed 0x2584280852f0a9e 0x1a6c347893f0086 0x2abc68842c389ae) (w 0x1c340218409130a 0x311c14e892b0d1e 0x135c16188fd0546 0xa8e34d88771bb6))) (q (q (w 0x54c425862f1a75 0x11642a28ec11192 0x26146e0892b1c4e 0x1adc38687230e4a) (w 0x1a4447188fd0ba6 0xa8c34784d710ee 0x21dc1488c488587 0x112c00a850688b3)) (q (w 0x11bc24f8385188e 0xab43f5881517c2 0x1a44471804908b2 0x10c4b084090a02) (w 0xa8c455868f127e 0x25f435d88771bb6 0x11642e984ee88b3 0x168222cc8770c12))))) (q (q (q (q (w 0x73445589510a3e 0x1a44471896d1c02 0x11646e0893f10ee 0x102629184088a3f) (w 0x1c228fc51f11f9 0x153e366852f80aa 0x22ac49f84af0505 0xa0e43b8e010d1e)) (q (w 0x23f46ed86b51309 0x34ac192806b0e1a 0x1a3c49f80491156 0x1314141892b02ba) (w 0xb6c10d82b70d92 0x154643b85e109fa 0x23f438684471309 0x21dc2648325053a))) (q (q (w 0x24ac3928c9e888f 0x18241c38d1b0c5e 0x148443b85e105b6 0x2092264c5651b8e) (w 0x54c0fb88fd0372 0x191c5e18677147e 0x1fb42718ddb0bd6 0x182436484570a72)) (q (w 0x1fa444184fd10ee 0xe44b0887110fa 0x154413888aa8373 0x6e44a84447888e) (w 0xb6c10d82b7088e 0x258443b870d0bc2 0x114454e41b98072 0x1a3c323893f1bb6)))) (q (q (q (w 0x18240dc892b193e 0x258443b870d0bc2 0x14f464241b98072 0x24fc03d850912c2) (w 0x19fc347849f0872 0x8543928c47073e 0x254443b85e10c12 0x1ee0dc89850992)) (q (w 0x24ac223810912c1 0x2614264895100f6 0x159422d407b8372 0x116a0dcc07b044e) (w 0x1ec11385650072 0xa8c347835e873f 0x1abc1dd435f8436 0x5341f184e30a6e))) (q (q (w 0xd7c347893f0812 0x1eec3f4897d0c1a 0x220c43e81cb0276 0x258427e8871025a) (w 0x21dc15b86c9073e 0x232416d821b0aca 0x4ee366807b00aa 0x6e401c828312c1)) (q (w 0x24ac366807b00aa 0xedc33c407b8276 0x19240f289a31526 0x357209dc5d5166a) (w 0x260414988ab04b2 0x21dc304813b052a 0x4ec05b89508277 0x1314625896c816f)))))))) (q (q (q (q (q (q (w 0x281424c893f097e 0x1b3405b83a700aa 0x17541d38aad08e2 0x19245d2413b90ee) (w 0x1c94275414d90ee 0xa0e3c6896c8373 0x2604277835f92a2 0x21dc2ea86090372)) (q (w 0x4ec36680b700aa 0xe7e53f8e868373 0x115c27e8b5f0911 0x12a437789610a72) (w 0x1944a8896d0112 0x1a444718e1f0472 0x22ac66b8d5d1302 0xe940dc892b073e))) (q (q (w 0x1754304814d072e 0x1b3405b805510ee 0x35720a6c13b12a2 0x254436680b700aa) (w 0x35744c041b98276 0x6e470f8980873f 0x6e645588770c12 0x2a1c4c284db1255)) (q (w 0x20645198883030a 0x14240c88961102a 0x21dc49f8359089e 0x1ec48a82390952) (w 0x13f45af848680f7 0x1a3c03d418588ae 0x25444b6869111c6 0x22ac0dc839f0276)))) (q (q (q (w 0x254436680b700aa 0x260203dc3970276 0x9420c8c96d0f1a 0x17540c882970822) (w 0x1b3405b805510ee 0x2de0a6813b12a2 0x175430486491a61 0x2dc74088770896)) (q (w 0x4ca03dc14d00f6 0x21dc2ea807b0c92 0x2de347835880f7 0x25f2099c6ad04a1) (w 0x1541e0413b8c1a 0x53643b86cd0bae 0x64647e82610505 0x154136803b1155))) (q (q (w 0x129c0c886a311c6 0x646366896d11fa 0x6440dccc9312a1 0x182443b814d09de) (w 0x31944a8414d80f6 0x192443b84a70323 0x1ec47e8a5f10ee 0x2542136c14d1256)) (q (w 0x11d40c8428389f6 0x28ac09d887704d6 0x2e4c317892b0d72 0x6460a6807b1d82) (w 0xd1448a82d1048d 0x112c33c81f7176a 0x171c136896d0c12 0x64444b87511abe))))) (q (q (q (q (w 0x1ec76088fd04ce 0x21dc324814d1256 0x225c06587e68323 0x32e1738b931096) (w 0x293c24286d9163d 0x1f943f087c7141a 0x18bc33c81f70192 0x2544251893f0196)) (q (w 0x357c2e3844b1926 0x1ae4760819114be 0x23f413388770c12 0x25b40a6892b00f6) (w 0x2c6c48a40c984da 0x182433b81f7176a 0x2c6a0c8c8770e26 0xf040c842478e26))) (q (q (w 0x646495896d04ce 0x1f1c6af85c70249 0x88413381910fca 0x91c48a807b11fa) (w 0x25b406489850c8e 0x534495887704da 0x261412389150626 0x24ac136896d0192)) (q (w 0x1ec47e8877029a 0x1c3417886768193 0x3244c085d30c12 0x112c33a412590ee) (w 0x260443b85d30c12 0x371c2d0414d8192 0x254449f8523050e 0x3244c081cd0d1e)))) (q (q (q (w 0x25b4366807b11fa 0x3244c08d111156 0x1acc1614191930a 0x886064898100f6) (w 0x24ac76082e31049 0x54c11086b70552 0x64434888e30b7e 0x182433b81f7029a)) (q (w 0x21dc06489810ba6 0x1ec47e8125130a 0x25840cd887c829b 0x24fc34885230c72) (w 0x1ec47e8125130a 0x1c8c4b687251256 0x3244c08877029a 0x49606489810d1e))) (q (q (w 0x53606486911301 0x238c1718be50875 0x1bac447887f029a 0x3244c082390636) (w 0x49432389850c5e 0x64603d88fd10ee 0x66e495868f0a3d 0x3244c089610322)) (q (w 0x2dc48a419180f6 0x18bc0648981139a 0x21dc0928647130a 0x2de0c8807b11fa) (w 0x23f40a68a9711c5 0x494323898500f6 0x64408488c910ee 0x66c05b80c91302)))))) (q (q (q (q (w 0x1ee03d80c91302 0x14145b940b792f6 0x4262258d2c8193 0x1ca43048125842a) (w 0x14a4648414d90ee 0x1b340a6852e8323 0x1ca4092414d80f6 0x19dc2f1854e824b)) (q (w 0x1ec304820d0c96 0x392a0cdc8770e2a 0x1df2110c3b3006a 0x258404481d30aee) (w 0x376436a84f909fa 0x21fc43b85c70902 0x25f45a48221111e 0x26144b6878d1b8e))) (q (q (w 0x5346bd80b70336 0xd92136c6cd00f6 0x1b3c1b080ff065a 0x20f4110826d05a2) (w 0x2d243c6889504b2 0x21dc6bd821512fa 0x371c4b680b700f6 0x534366819b130a)) (q (w 0x5344b684a70d3e 0xb0e0e988fc84db 0x22ac34b88e304c2 0x154259893f0bc6) (w 0x21dc350869f15b2 0x156366814d12da 0x53443b81d310e9 0x15403d8d7b0b8e)))) (q (q (q (w 0x238c1968d8685e3 0x21dc17881d30172 0x1ec02a8d7b0b8e 0xe8c1c880dc8173) (w 0x391c76d80a081bb 0xc7c48a82cb01ba 0x4d40a98d651402 0x67449f81ef03e2)) (q (w 0xa9460b8b55055a 0x131c54c80350026 0x2e447e83b30442 0x1b344c2814d12da) (w 0x171c13689511bb2 0x30b443b8d7b042a 0xd60cd807b00aa 0x260202ac07b0545))) (q (w 0x2e643b80351bbe 0x260209ac45912d9 0x31420a6c03508b2 0x14f409a4153806a) (w 0x26140a9804312c2 0xd44c0807b0172 0x173 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,126035128885296710801858584),(2,1008898684031033397),(3,2535600813079384811833132333932603),(4,119857707450523),(5,119859854934171),(7,13020446739),(8,1400688209763508283),(12,1080933733517140009),(13,1315105519970877477),(14,224855228514332),(19,13503521126143666995231),(20,2877935291871418138654),(21,2039989),(25,163834346430501),(26,1053948424066375789),(28,2089179),(29,106115020169369),(30,126455112474712),(31,1044962120096358553),(33,136904634491092),(35,93091900048575592447320089),(40,574462515688425413388788842632),(41,5030634326839704585521151652184228),(42,1121524960344383597),(45,4543794605697329732208096439378056),(46,140200014848150),(47,116558635663509),(48,7896161332229927804992),(49,15571148998),(51,12618009845614806229017),(53,15571149015),(56,126455112474680),(57,70125630533916030231847063),(59,1117019715409215577),(60,8855392002072592121945),(61,128658363621485),(62,9150269673678358126647),(63,56826565858344053000820325647860875288),(65,103372529531964217392562246),(67,5192853994419858785923800360198169),(68,15034212566),(69,136350717059177),(70,1794174),(71,819721659145166913),(72,15772237991),(74,314474551308705530535108558868),(77,136904298733737),(79,7859074171708493709460),(81,1121524964774281385),(82,136904970133673),(84,27505866598602031528951835),(85,66526158168089),(89,140204444541121),(91,128651249950822),(92,1053948424066277471),(93,141303419330737),(94,115459500160690985425125486),(100,14020088513048997175325),(101,38388006954214600984690717),(102,37782916652443498103365680),(104,1482836),(105,83568588398613),(107,1153058409375604920),(110,8560257641232192577689),(111,123158188761249),(112,77379554490087314971689112),(113,76169411041232688092758165),(114,140200686051497),(115,1121516717967073449),(116,83571004678209),(119,11437233557518980227103),(120,7748672788607976816410311524810783),(121,963886880705118329),(123,1080956278068961333),(124,945889557857630063078484361247),(125,9150157052351189786665),(126,139654084771951),(128,7139687984254186013091721719808025),(132,9445818463006959730857),(133,3925396679996650583682331118865414026967613464),(135,1153054011329142992),(136,9298140914429498990656),(137,77380071012419531995218077),(140,314474551308705530535108558884),(141,7139962842307603423298379156488278),(142,38388006751550968015790118),(144,435612607472192712366031549903601534386215),(146,1085497267669442729),(147,13208377722364716572713),(148,1148550412104114359),(150,309521885453314471244692078628),(151,571695147622802069226536013820290876792882),(152,1153061705292906679),(153,1157562006184059030),(155,138554573168797),(157,128651249950797),(161,119861130461267),(162,945852084367270782053177573486),(163,1144019870952112191),(164,4686036005156035502171),(165,38387859366772102945759273),(166,1053966020815855725),(167,1153060605781303480),(172,8560325196877145964680),(173,100065759666233),(174,309521885453314471244692078612),(177,139654889685115),(179,117661972283475),(181,123159530381401),(182,819747499278868537),(186,115158006602571877834752060),(187,72846082657525256110481568),(189,119861129764959),(190,9445854494552758124704),(191,92367097372725),(192,14020088513050473832525),(193,1148541614467588279),(194,20771662128299736753742210013373931573),(195,7084306412612870471737),(196,93096586134130792160239636),(197,100063679021121),(198,309512516093857612069979176985),(199,1035933479492452473),(200,9445818456959444754604),(201,945856920660845050928582049886),(202,1085495069048873155),(203,314474552304843220764550643753),(204,105565331071064),(207,136355549347945),(209,4612100382032457539620),(210,264946674273669980859941609499),(213,1148544910854889641),(214,93699647091390703979397173),(215,9150566961835326505053),(216,105565331071033),(217,1071984270166646947),(218,15571148971),(220,16175128662),(222,105564391546937),(223,427441510614226947383157761527430728876050),(224,14093884496544365502543),(226,38388006895682651182080059),(227,8855274923878597517424),(228,1148554809949561022),(230,16711999703),(231,11476992165),(232,123153423179832),(233,1085495065827418265),(234,554662426678361923099286470792),(235,70126184012817579742929049),(236,131404257517738),(237,96722921015237595484061756),(239,14316384837784073576507),(250,309521886228221842476975431721),(253,140754603090103),(254,37783101119885884667658285),(257,594249001847615632919595925564),(258,1148554809949561019),(259,117655865073749),(267,76171182126845788119433276),(273,117661972242521),(274,1044962122110001303),(276,8302007727800557551752),(279,240187873819958729394325061657),(283,2089050),(284,1917051),(285,1032282),(289,68628656687123194694084257069186605079),(291,140203907621051),(293,1013409433303359641),(298,8560262144832692601027),(305,963886881376223353),(306,237712598167525897845615116316),(309,70726772624409479545602076),(314,117106109063225),(317,38388006841624610099077145),(321,117659891867737),(323,1135030266031145053),(325,1121523865665151129),(334,9445854494552153727129),(336,9445854489604955480217),(337,9187532517474267275373),(339,42207410961357419113246918375027425365),(342,12215287859),(343,70126184012817580011315336),(344,1783494179231195164),(350,7951576108272613754849715775176769),(352,1117019164311453864),(353,1085495064887762998),(354,12618536770070012166166),(358,12617998490),(362,70124486763725866201800840),(363,1085496718383702182),(364,1720444883556851791),(366,1121528813467517064),(367,4686035980413466746900),(368,11363487112521276825641),(370,1085498367181070505),(374,37783433282878050377572372),(379,1085491218543354009),(380,968380035039043737),(381,126941897095547263807635509),(382,968374537346687129),(383,118209782390937),(384,633901773564549400996802396320),(386,102266796671027),(387,4686017964915714072617),(388,14228742341),(389,14020097521898593099821),(390,140204444573889),(391,140200014798998),(402,136903627563161),(413,1135019818925662388),(415,38388007003771790749769793),(420,1720444883153936415),(422,127006546403481),(423,118209849516185),(424,1022595298862900288690424864850),(425,15533194443543337681064),(426,76775644937549720843518036),(427,14832672962),(428,136903896236219),(429,1153058408301527209),(431,123159664599096),(433,1044953873959755847),(436,77380144655278988214927513),(439,72846082535912671599263897),(440,12617996333166656790595),(442,1148547112696815799),(443,11363640238757300838436),(445,130567604449554254013169731),(447,554662427527074297121156178073),(449,65289115531157678027120788),(451,4686036005155095937084),(453,9408924975959052574910),(455,968378385771700377),(461,36876037950912123319640114),(464,1085496718316200105),(468,72544183289037726044979325),(470,1013416030373093526),(471,8744815164409612288203),(473,123157517369465),(474,14094294359295969312862),(476,119855156797525),(477,139653010899039),(478,8560329700476706226371),(479,15385134053259261534258),(480,15637356600),(481,309521886043776935682881765450),(482,2535603285634695990701868768993300),(483,38388006945221697126178836),(484,115461714013202804663902302),(485,4612172441275964235818),(486,35560743560554982290906414365668974656),(487,14093884491596093415511),(488,129205167120538),(489,1071985918561763498),(493,9445854489604955381913),(494,67707778863163224697938073),(498,302086991293758629194781614118),(499,309521886043763423784488026186),(500,2535581007851923488125607714504731),(501,9335115474518916210876),(502,9445746396615688069273),(505,9445818439364708327584),(506,7121298999747731194016),(507,8458235278461229534261077261115474),(512,12986944728738331992133),(513,9445818439364976795808),(515,1153054011597586599),(518,4132561623149539852316),(519,302086991293772139993663725606),(520,15571148991),(521,129208120066218),(522,1148554810352296031),(523,1153061708111864032),(524,841869957139629289039084060778),(529,138554170359931),(531,943381040582274290378783801438),(532,8265109724507162353817),(533,9298276032313254281340),(538,12618072894360322195535),(539,163834548215851),(541,2039892),(543,4685914397519326462002),(544,102764302914341634648457269),(550,304929226524226360080290953977904792772628),(553,140204713058539),(554,75264192596212491073749185),(556,9187532514728172560493),(557,1144037462735388731),(558,218259165700130),(559,15906611389),(560,15827743316089871400992),(564,1153061708313141463),(569,1148554809278210231),(571,77380587593328782422278313),(572,77379554359468630448930969),(573,1040455223679320279),(574,14093884496544566796367),(582,1044962120096473257),(586,105565196853352),(589,1085495069049102529),(594,127006546526391),(603,118210453495961),(604,8892344059559786389657),(608,14093884496543090221087),(609,126941897095547263807578165),(614,1044962119492493478),(618,119857237680279),(628,1040449723704877209),(630,132506722295991),(635,8892344074403394617497),(639,104575662488404121520398365),(643,9187564034978769043592),(645,102762273731957281459183645),(646,968380584794800279),(648,1153058408301600937),(649,140204444623031),(658,105565600006207),(659,132506923262135),(661,8892398125847408255189),(662,139103322218668),(663,9298212981917531185261),(666,140754603008187),(672,846815672224833769138912215104),(674,7084369449264026656806),(675,14093884496543895789647),(676,14020088513046916735013),(678,138554371817629),(682,66526292287513),(691,544988887601881144),(692,14020088513050473570349),(693,963886880704323638),(694,2535603294399629575351016874278968),(700,94905178138070439944429594),(705,8892389113150460928161),(706,596758434229893701691321483425),(708,1346600480524247074),(712,136904701305001),(720,240188780772717486579110027289),(729,132506990764219),(732,129208187412649),(760,767580859659038056000489144342),(763,37783101322572609528234026),(766,1121528813467279513),(782,139104127639708),(783,1720444882952659003),(785,139104396091548),(786,138554573168874),(787,130857655845051),(797,1751970081485447198),(812,1715938534814793778),(814,127008694321367),(815,9150449850652828827709),(817,554662426678488025538321612936),(824,7896062248093343768728),(853,130304208838818),(858,35893516918732067089340439754902528053),(868,15704998011),(878,4612172442925231693850),(880,76473450493249244509110465),(892,873787398487720084),(908,14020097521897586565173),(909,136905171460311),(921,1153027620096925880),(923,3800475159739217780754),(924,213859441066002),(925,216058464321554),(926,216059135492124),(927,218257487577106),(928,220456510832658),(929,222655534088210),(930,220457182003228),(932,302091525688104047968703103017),(933,3121461),(934,132506923622615),(935,37782510914149167374155801),(936,3547457),(937,314464578630037007611051024409),(938,102816686727337),(939,22972025781609006702493714),(940,213310356422684),(941,77380144848956864553558189),(942,217708402933788),(943,93696436785893249061896230),(944,222656205258780),(945,129660910084843282132140099),(946,26105987102),(947,9445602264933326889115),(948,26575749150),(949,129758144553147),(951,3542202753600629358622),(953,3219733),(954,3252501),(959,1044936279962452104),(960,1153058408234410153),(962,3186971),(963,3219739),(967,2877980324018797117464),(968,2367765),(969,1013431976378949785),(971,3219749),(972,3252517),(974,554662426678488032685147209864),(975,762647233610799449376683343892),(978,3542139696608105037852),(980,3186987),(981,1720506457818644542),(982,105561236906037),(983,29017651170518961221894172),(988,3416373),(989,3449141),(990,17114734785),(991,945824577910241243532381110302),(992,873797844385079445),(995,3449143),(997,140754603040951),(999,114859537981652103437107245),(1000,3383611),(1001,3416379),(1006,2877980340513350795294),(1007,1139516821147672730),(1012,3383643),(1013,1860053722890649650),(1014,1896082519909613618),(1016,15385147566257972330546),(1017,3318085),(1019,841829151022691322067925131317),(1021,130857723322411),(1023,3187019),(1024,1139534415615500477),(1027,130857655943211),(1028,3416411),(1032,1878068121400131634),(1035,8855482113653934178440),(1036,3449173),(1041,3449175),(1045,34155954726159423440871465),(1049,9298240007917838893258),(1054,3514721),(1055,869299194237984938),(1057,1067474620473893037),(1058,66528037240873),(1061,4686036005154961473596),(1065,3416427),(1066,3481963),(1071,3187055),(1073,945824577910313309923585802270),(1074,123156108107928),(1075,140203303690409),(1076,3481969),(1078,309521886043781438182393307189),(1080,14020363234275937181756),(1081,4686036004055584063548),(1082,123155503849561),(1083,131957099831405),(1087,3416445),(1094,945862360605771472568673362030),(1102,3691844252222613935411279723765814),(1122,66526292647992),(1129,17046675579),(1138,136901748514985),(1143,100063678767145),(1181,1747449437414342732),(1211,100066833408057),(1234,1117015867253227609),(1235,123159664599129),(1236,131956831363177),(1237,136355549855849),(1238,105565196853305),(1240,8855473099851233566804),(1242,864791195288543289),(1244,8855473082259047522356),(1245,66528037625944),(1246,9150593984538440835128),(1247,66528037625912),(1249,26307313694),(1250,7748737179928536761279703933476946),(1252,1148554810285080791),(1253,14020088513050138124341),(1255,1148524020402397338),(1256,3383607),(1257,12617996332616766644249),(1259,103366643761215),(1260,309521886043610281603397730324),(1261,351322555329789980),(1262,8892402629997261095081),(1263,14020088508102268690485),(1265,3137877),(1267,100067638714456),(1272,1085496718316355754),(1274,1071985917487964323),(1275,3383655),(1276,11363757331797856657444),(1277,105561237291063),(1278,1720444884228071486),(1280,314473646274547786197221392422),(1281,38387896242237607397441615),(1282,127008023158934),(1283,11806208973589176557600),(1284,7896071247043240837177),(1286,3383679),(1287,3416405),(1288,96718677547956825762471984),(1289,314474552268048828302413512757),(1290,986394983572717723),(1291,139101912703165),(1293,1148524020133961878),(1294,38388006895678801146454041),(1295,1153061708514517182),(1299,1720444882952609847),(1301,1720444884831821886),(1303,111225344864161881983033385),(1305,3383639),(1306,160950945671164982053787009060),(1307,1148548761762881719),(1308,12617996333166656921670),(1309,14093884496543493054526),(1310,1148521271623344282),(1312,869297544769233046),(1318,126451421405291),(1319,14093884496543291547703),(1320,115457101795684295102701623),(1321,1148554810352296158),(1322,72846340749793457857699976),(1324,14093884488297558319159),(1326,8560118012049813168264),(1327,66526359593015),(1328,1153054011597586640),(1329,14093884482799194873911),(1330,66526359593013),(1331,140203907670182),(1332,968391031161823382),(1333,427444169070258131296160701311447841546259),(1335,819738698890780713),(1336,9445818460808339390640),(1340,17181958366),(1341,106115624263849),(1344,70126220762173494508462216),(1345,1144046258022211637),(1346,93090424349585941761245209),(1347,14020088513049064382517),(1349,102762273749971679968665625),(1351,66526359494681),(1353,130857387475113),(1354,11363739320698083385380),(1357,342311509260861468),(1358,37782547861691507384213557),(1359,58035154767076534862487637),(1360,11437274092115052650518),(1361,115459500160690985425125470),(1363,314469112544483328403635109920),(1364,98964167204921),(1367,38388006900180751506399285),(1370,12986944727088997507152),(1371,117655865196629),(1375,66526963572761),(1378,66526158266393),(1380,544992735221162009),(1381,115154685747236362636640330),(1382,129758144200891),(1383,3137847),(1384,1080962877890748475),(1386,106389051217826615239647257),(1389,968391031162069145),(1391,11363757335096324431908),(1393,348489191548201950221914901586512551051352),(1394,309521885637935054162676383776),(1395,1715941285204705374),(1396,4686036005156035477596),(1398,1711436584052023349),(1401,1148557008100139191),(1403,633893310309008307953239031960),(1405,1720444883825385534),(1406,6896573926458951659654898766200886),(1408,127008492937429),(1410,9298226471827102138524),(1411,1711437685778645084),(1414,11363464597822077575204),(1417,15705137349),(1418,102266795630643),(1419,9445881516150992011433),(1420,140754603065531),(1425,12544222869869724082244),(1427,14093884496542821703711),(1428,126941823295046977894154269),(1434,1040435979876753577),(1435,9445818464106941522096),(1440,71637414930178279128506504),(1443,96718529974004236287385648),(1444,1720444883825385566),(1445,70124486750210119517356168),(1448,1711436585126076507),(1451,69124237313642618940594144473237594162),(1454,72544183262028225055809661),(1459,1711436585461702716),(1460,11363613216609780801565),(1461,93091900048575593386844185),(1467,1148557008301646014),(1468,132507057873052),(1469,963886874597425235),(1472,7969822195093433688212),(1474,8892375602349900898457),(1475,77378373745326615895974041),(1482,14020097521898660306997),(1484,25390246315180194898550802),(1486,1121528813467517124),(1487,864791192536604731),(1488,106389051217826614904102937),(1492,8892402629444485013660),(1494,16040362147),(1495,819747501359702073),(1496,4169401054355387564060),(1498,96718677547955176495046704),(1499,9150593986731625611357),(1503,105565599555647),(1504,864790095776915513),(1506,14020088499304699224117),(1508,123159933796447),(1509,116556353511513),(1510,22971951954095916701679640),(1512,116556353429560),(1513,2039932),(1514,1139541013624791229),(1515,155585324793874),(1516,11585118262331840045082),(1517,117654254461013),(1518,123159665344601),(1519,7768464964888094933078487689764914),(1522,1711436583985127484),(1524,98966449619093),(1526,117661972242488),(1528,68009198652322638539915417),(1537,1878059874593038386),(1539,999917329071923353),(1542,213860716535842),(1543,12175328514744127152194),(1544,2072696),(1545,968380035307593881),(1546,1015928),(1547,66526963736632),(1548,218259971137554),(1550,1085496718383702214),(1551,3800475178432660226066),(1552,12618009845614873600022),(1553,164382088986652),(1554,2072660),(1555,1720444882751512638),(1556,14020088499305101877301),(1557,1153061708312830135),(1558,139653682085999),(1562,130857387475127),(1564,9187523502032366895240),(1565,12618144953603694714902),(1566,140204713058494),(1567,131957099847791),(1568,115461271246285942704291899),(1571,1121528812863496361),(1574,11585118260682169860122),(1576,1745016),(1577,127008022913177),(1582,1040437629345521833),(1586,132507124949207),(1587,12544200349672429494291),(1593,1720444884026613847),(1596,106389051217824416216391709),(1598,4259921471595942828635844380384738256078733336),(1599,2804103279580172009500),(1600,8892344074404938391712),(1603,140203236196535),(1606,140204712976577),(1607,16175128745),(1608,9445818456959444811989),(1609,16175128791),(1613,15839617215),(1615,77380144857966264442167465),(1616,14056711752231344865312),(1619,14020088513048594522141),(1620,1711436585125814331),(1624,105565331071080),(1625,38388006945224995593953350),(1626,116561924382917),(1629,1148524020133863590),(1631,6491123774564741343056225133461536),(1632,954862087989067925),(1633,83571004612693),(1636,1711436585125765173),(1638,968374537346662553),(1639,1148520721666203814),(1640,11437274092114985525270),(1641,12544348973408069525572),(1644,100065961246871),(1645,1148547113099509926),(1646,114855996598637757629038689),(1650,140754602959063),(1652,140204444491991),(1662,1153054011597390015),(1667,37783433354953788840624178),(1669,2072628),(1672,2039860),(1674,68623971425746554798507030023783464990),(1680,130857454854327),(1683,1148554809949610209),(1685,140754199847065),(1687,8892159402627806052505),(1694,119860459299015),(1696,810731503931039785),(1697,139654889947259),(1699,756674562896650293),(1701,131956831363160),(1706,140754603065527),(1707,9187518994583777738920),(1710,66526292410393),(1711,66527433334839),(1712,11585118262331840045098),(1713,1153061705091571862),(1714,103915929772194),(1715,1117010369560379481),(1716,968380583385440407),(1717,66527433515093),(1723,983092),(1725,126455112474729),(1727,112163139592379),(1728,140754603008190),(1729,864791194214801465),(1730,136901614297225),(1731,104465887043753),(1733,161083554103324),(1735,869298094726373530),(1736,77077544364573049471942818),(1737,96718677547956825762471968),(1738,1008908583193346175),(1739,14020534418896909189245),(1741,7932969250889076621465),(1744,140203236507831),(1745,1148544913539522743),(1751,102766738411480520912969796),(1755,139654083764327),(1761,1008923978503487577),(1764,139653010866271),(1766,136354475982937),(1768,864793395117137981),(1769,123159664599144),(1773,15705358435),(1775,140204444623041),(1779,128658296529007),(1785,72543445194081598597414971),(1792,136905372475545),(1795,1144037463138140328),(1799,140204444623035),(1800,7932973756138441334953),(1801,105564391481393),(1803,140754603040961),(1807,136905372827873),(1809,1116998272919437369),(1811,105565196886077),(1812,138554573144173),(1820,123153423212629),(1822,14020606488581078204476),(1828,9371765743541136859193),(1829,100067638714425),(1839,945858734049547451274579886174),(1844,100067638714472),(1854,1117015867118518361),(1857,1720514708115996782),(1859,873798943896707223),(1861,819738703185780789),(1869,427441510614226947383157761527430594650130),(1870,129203757678755),(1875,855784545655660693),(1876,756688308402659385),(1885,1144046259231162536),(1888,105565331120191),(1890,14094177263506634522718),(1899,9445818456959444811991),(1900,117655865040952),(1901,959373384130699413),(1904,77379554359467530467483801),(1913,14020390286112150470748),(1914,767597786244073872459924201513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8c5a489e30881 0x2dc0a6896d12fa 0x258422885010172 0xd44c0807b0086) (w 0x196205cc8e3127e 0x383c48a8aed0436 0x21dc47180b9130a 0x114428082391bb6)) (q (w 0x260403d804312c2 0x2604348893f006a 0xd44c0868f006a 0x112420e8af6806b) (w 0x328436a40b98042 0x3c618e80f0826b 0xd449582750d41 0x2a9c0e98ec0829b))) (q (q (w 0x24ac05b8b8101fe 0x9920a9c877006a 0x2abc42580cb02ae 0x4ec47e8ec10a8a) (w 0x379c49580b71bb6 0x238c4be860f00f6 0x34ba0cdc0351c4e 0x3b6c01281610422)) (q (w 0x66c149815300b2 0xe441c986971c4e 0x118c01a801307ae 0x21dc225856512fa) (w 0x1e6410e814082a7 0x2143ae822d0466 0xbec55380cb0f76 0x32fc3a8837a82c3)))) (q (q (q (w 0xf841cc838d020a 0x1ce43f987610f6a 0x1e543cd87990eca 0x14dc27c858c820b) (w 0x28344418b490daa 0x11c08b87b70f76 0x215a023c6b9017e 0xe641c685f90ec6)) (q (w 0x1ce43fa81a707c2 0x9ac3ac801d0f52 0x87c0828141008e 0x4ec32b8689043a) (w 0xd449580b71bb6 0x183c03d8de70d72 0x22ac43b844b12fa 0x9ac50682d8820b))) (q (q (w 0x4b402387b70f5e 0xd405b813b0456 0x112c2b2860f0d72 0x952023c8ab10ee) (w 0x2eb428641178746 0x95c08280470272 0x7cc0b0831d062e 0x66c10581650cf2)) (q (w 0x4ec30488e31c4e 0x118c01a892b016e 0x25f4307807b1bce 0x12ac4a881170aca) (w 0x21dc22581531156 0x7cc33c4047893e 0x416225820b1b0e 0x7b416881d91229))))) (q (q (q (q (w 0x80433c8345176a 0x21dc32b86090416 0x1d442e68d7b0b8e 0x1ecc47e8a59112e) (w 0x1a7476080cb0e7a 0xd4495807b1bce 0x2dc09d897d0c1e 0x11c08288770896)) (q (w 0x35ec2e388770c12 0x1a7405b85cd00f6 0x284414f88e2808f 0x82c20382011a5e) (w 0x24ac43b86570c12 0x1cf43a887b3006a 0x3b0452c80cb112e 0x24ac05b813b11fa))) (q (q (w 0xdfa065c60f006a 0x21d46e680cb0526 0xd436680470e5e 0x35ec2e386e50d36) (w 0x2dc6f3897d0b9a 0x53434e849f00f6 0x11c13a86a2808f 0x282023c0351256)) (q (w 0xf5c1be87c11d0e 0xb5422584d3170a 0xf744a840b78026 0x238c05b896d067e) (w 0x35ec12c827311fa 0x1a7c3518a5f0b8e 0x2b14455807b10ee 0xd44958047127e)))) (q (q (q (w 0x28452e87c08197 0xe8c009849f00e6 0x1d435a88fc80e7 0x22ac35c807b1bb6) (w 0x127c01a892b158a 0x24fc06584a312a2 0x33045a54105808e 0x1cc47181050142)) (q (w 0xe8c1ca80230042 0xf5c2518951170a 0x24ac56288ab0026 0x25b4225849f006a) (w 0x21dc49f80cb095a 0x119416f4023808e 0xa7c47e88e3155e 0x1ec6ed80230526))) (q (q (w 0xd44958ac51156 0x178c023893f0196 0x1ec43b86cd0a5e 0x23f40e988aa8047) (w 0x14bc2f1826704fe 0x1b3403d80351256 0xa7c02d404790ee 0xdfc020818880b7)) (q (w 0x752065c0130cc6 0x504020811f1ad2 0xa4c47e8adf05da 0x1e5c02d88e30196) (w 0x24fc65f80dd0f66 0x373460b81070026 0x1a6c32b896d10ea 0x1d443dd80bf002e)))))) (q (q (q (q (q (w 0x14bc2f181731112 0x1a8c24f887700f6 0x141436a8883008e 0xe421182e712c2) (w 0x24ac3668023130a 0x1c4c58b4047806a 0x178c023805b8896 0x261403d88770a5e)) (q (w 0x2612023c6cd0046 0x21dc2f1802300b6 0xd455f892a80b7 0x32e2f181d2817f) (w 0x178c0e980350331 0x25b405f88ab10ee 0x35a43ce40bf80b6 0x82c0098d2f02be))) (q (q (w 0xc40e58b98820b 0x86417687ed025a 0x2a1c44182e304ce 0x41414f88e30586) (w 0x22ac49f895101ba 0x127c25984ad094e 0x16c4b684fd017e 0x376c09d88770bc6)) (q (w 0x108c01a892b00f6 0x8c4c2803912c2 0x1b3429780470d9a 0x11e6bb802380f6) (w 0x24ac02380490789 0x25842808239006a 0x260403d84630086 0x8c62840358046)))) (q (q (q (w 0xd601a893f008f 0x24fc2578e1f12d9 0x8c4c08609008e 0x254201ac03510ee) (w 0x154455404799d2 0x8e0118981006a 0x115c1e185ef1a0d 0x1c3c29a403589fa)) (q (w 0x16e0aa840e80ab 0x235205fc70f1b01 0x416537889b04d2 0x1fb4023c457008d) (w 0x8146ed8e3d1106 0x258435e82ad00aa 0x69202ac6910072 0xf2c36e83e307be))) (q (q (w 0x8c6ed86310406 0x96c4bf81fd12fa 0x11c4b0411f92f6 0x184461140478072) (w 0x272c11680c70352 0x220c3db8a070572 0x1fac0ab87e30faa 0x7f41f288110fda)) (q (w 0xfa44e540c784b6 0x1af43ea88830af2 0x334401687368277 0x1eec3e3822d0456) (w 0x31c2cc859b0276 0x20ac08f85e9008e 0x258435e82ad12f6 0x23f412d81fd0072))))) (q (q (q (q (w 0x15448a869111c6 0xf6c0d6402d92fe 0x384c3e385db19d2 0x1ec71e80cd1106) (w 0x2454292802d1a4e 0x1c3c35e8e2700aa 0x23f412d803912c2 0x25fc34888e31256)) (q (w 0x1b2c1028914805b 0xb45e940558472 0x376c20a812e805b 0x25844bd835300b6) (w 0x23f412d82ad0072 0x260c71388e31256 0x232429289150d1a 0x174c2088a1e80b7))) (q (q (w 0x634455829d00b6 0x10ec02389510a02 0x238c268870f19d2 0x24ac01c896100aa) (w 0x1a344c18691055a 0xb60168e0f005a 0x1f2c34883a917a5 0xd6a02dc70f005a)) (q (w 0x2fc289805b052a 0xce4387802d09a2 0x16e198802d805a 0x22ac46482d11dc1) (w 0x25fc4e981270dae 0x79c410884910fa 0x376c40887eb1bbe 0x140422c853712f6)))) (q (q (q (w 0x2fc15688fd12a2 0x10ec60a80470dfe 0x1c3c34d847319d2 0xe44b080550d22) (w 0x16c0e4897d005a 0xb6387805b0dfa 0xb4416d82c71229 0x156282875c808f)) (q (w 0x29aa02dc02d1309 0x38a03dc04f0002 0x18ec0e040bf97d2 0x3552063c4c10eca) (w 0x38e197847903ce 0xdda08fc5dd1501 0x1a82093c2e90a92 0x1764526412f9352))) (q (q (w 0x25f209dc97f12fa 0x5364bf897b0c62 0x54e40a8a331875 0x5320b0c73d0579) (w 0x34820c6c62f0e36 0x4ee0a6813b0c5e 0x2f24156803512f9 0x1a445e9823912c2)) (q (w 0x63409d80fd0072 0x25b45e986cd1c52 0xce414a8b3481fb 0x63407e89508277) (w 0xe5202dcc3f00b6 0xdf405c80fd8d1e 0x134400a82dd07ae 0x2e622587230bbe))))))) (q (q (q (q (q (q (w 0x3a720a6c42114c1 0x158c1d186f90122 0x36c53081510a9a 0x10c69e8533003e) (w 0x1a3c150868d005a 0x2e742c98093012e 0x141c04c8595029a 0x112c26886b70172)) (q (w 0x112c08785df0e46 0x164a00fc5df0e46 0x24c04c84990ac6 0x6541be804305ba) (w 0x2e4225802d06ae 0x13442ef87230d6e 0xb72049c01f0d1e 0x24c0be8099196a))) (q (q (w 0x13442ef87230d6e 0x24e00f868f0172 0x7c049841f14c1 0x7e2ef87230896) (w 0xf5c1ea837d01f9 0x2a0c48a409389a2 0x2e619982c68133 0x249a06dc54b070d)) (q (w 0x126c00f40fd8a96 0xd8c51c414d8bb2 0x2c8c25083850ae6 0x350c1ac816282a3) (w 0x23f44e9895082c7 0x2244411817b1156 0x249407e854082fb 0x6360be893e81fb)))) (q (q (q (w 0x142a0cac4d702a1 0x283c43f8ca70d06 0x10f429d85728337 0xdb422f8cfc834b) (w 0x834394811506de 0x9bc0918c7e834f 0xca0d4c22d0462 0xadc0b981c713be)) (q (w 0x7060918141044e 0x13c23384371021 0x1dd40e08b0d04e2 0x1d843ae879b0f62) (w 0x1afc16d81a9005e 0x358410d87cf0f72 0x2f640628b950816 0x21fc38c87d3062e))) (q (q (w 0x159426f85148353 0x1afc10d80051022 0x2f640628b950816 0x21fc38c87d3062e) (w 0x71e2f480228383 0x7263b0885b0c2a 0x2e54205821b0f9e 0x1f4c18b8bd9018a)) (q (w 0x6a432b887f0e32 0x21fc16d8be48353 0xa1c57641d3927e 0x74e0e9896083b3) (w 0x8b20d4c1a91255 0x86c12c82a901a6 0x1c9c06b40d385b6 0x174c2ed8ad081af))))) (q (q (q (q (w 0x1ee4069822701ae 0x24fc0d481d30086 0x24fc5e2896c81a7 0x34e347887f01a6) (w 0x41445d825f1131 0x34c4c240d7844e 0x236069808c820b 0x21fc366802d03b1)) (q (w 0x2f944a541a9811a 0x21fc16d81a912d6 0x6a069c08d01a6 0x25820d4c1cb1b16) (w 0xb40e9c96d1852 0x236082887f011a 0xafa082c30d1255 0x48c62640a98152))) (q (q (w 0x2a20ecc4df08ba 0x2a63e98c030bda 0x74e01c887f03a5 0x74c0f3c7131c2d) (w 0x1fec6b041f392fa 0x2343e989050626 0x8061dc893e83fb 0x80e4b3845712b1)) (q (w 0x8163d781d90eb9 0x9cc54a8b690396 0x332420587d30f72 0x21fc35f82db0daa) (w 0x159401c808d0406 0x1c4c2318ce503a6 0x119c102420383a6 0x2a541168b690396)))) (q (q (q (w 0x86c10181af04e6 0xe404687d30f72 0x332420581d30aca 0x21fc35f82db0daa) (w 0xc44325838a8407 0x115c26f89250576 0x1f4c10d8203124e 0xb6c36a81d30072)) (q (w 0x24b2101c87f0d7e 0x190c323892f0fe2 0x326c2f6892e840b 0x83630483111ac2) (w 0x1afc2cf860f0151 0x204410686fc8153 0x21fc6648203040a 0x1afc3e981d30e26))) (q (q (w 0x49c0e442058436 0x86c139881116d2 0x332420586570f72 0x21fc35f82db0daa) (w 0x7f2093c2050406 0x74c38986431aaa 0x81443f8cc90c12 0x21fc6648023024e)) (q (w 0x2a40ec8810824f 0x1f4c35f82db0436 0x71c0f940a98816 0x49e43f8cc9024e) (w 0x1b5428280a90561 0x21fc35f82db1992 0x74c38b8e168153 0x1afc43f81271c7a)))))) (q (q (q (q (q (w 0x2344c041c785b6 0x7ce0d488108393 0x6a0fec0331899 0x80e26f8811108a) (w 0x1e6c3e98b6703fa 0x118c3d787610f62 0x102c4fc81cb0aca 0x1eb45b4821b1992)) (q (w 0x1b543dc81d30392 0x21fc35f82db038e 0x8140548614840b 0x21742b284630f5e) (w 0x102c4fc81cb003a 0xb6c36a8b691992 0x71c0e487ad0d7e 0x763dc887f03a6))) (q (q (w 0x2a64b28be51289 0xce18a80331ac1 0xbc01982030161 0x4440548b6703fa) (w 0x1e2c3cd87b1003a 0x2da40e587450ec2 0x7243d689f9045a 0x71c66486d50816)) (q (w 0x1b3410d8039024e 0x1ee443f86bf05b6 0x7640f9401d8fa6 0x332420587d30436) (w 0x1afc16d86d50a0a 0x9e403d403390fe 0x640198b0d0462 0x1d843ae87770f62)))) (q (q (q (w 0x14140d7894b0e8a 0x1ee410d84d917ca 0x102c2b48b670fa6 0x7432b86d51992) (w 0x21fc35f82db011a 0x44621b8d608153 0x49e1908437037d 0x392459a8c19131d)) (q (w 0x20440888311024e 0x1ec403d8467008a 0x1d843ae878b0eee 0x9e406788c90e8a) (w 0x2c34118825904ee 0x1f4c3dc821b044e 0x3324205856916ce 0x1afc16d801d0daa))) (q (q (w 0x3d408841af90fe 0x119c02288110162 0x1b5466487d30436 0x21fc35f8ca705b6) (w 0x6fe0918e9a8223 0x8b413b81410002 0x1ea43cd81fd0222 0x329c0ef87610f0a)) (q (w 0x2d9c3e987b90436 0xb6c36a840b0ad2 0x6bc43f8cc90d7e 0x7f401b81be838f) (w 0x1e6c3d888110282 0x1d143b081a90f16 0x15a45b387d30436 0x1afc16d86d50816))))) (q (q (q (q (w 0x162201bc87f1992 0x31462681fd0246 0x252c00c8141806e 0x1b543e981af038e) (w 0x1afc2b482db16ce 0x2a443f801d0cae 0x204409382ba837f 0x8c423380450222)) (q (w 0x1ee410d8019006e 0xb6c36a8cc90fa6 0x1afc65389a10152 0x251c0ef87a90f0a) (w 0x2340df801d0cae 0x1f4c0a0403790fe 0xb6c36a856916ce 0x7240d7887f0d7e))) (q (q (w 0x2da42b287ae8153 0x2a40b9827708b6 0x15a43dc82270392 0x7436a8cc90816) (w 0x118c43f86bf05b6 0x644c240a9806e 0x1e6c10d88110036 0x1d843d881fd09be)) (q (w 0x1b54664840b0a0a 0x195c5b386bf0ad2 0x1f4c43f82db003a 0x9e44c040198152) (w 0x1ddc3d8807b0223 0x2c3411887450ec2 0x118c05485050032 0x2d9c2b4840b006e)))) (q (q (q (w 0xb6c10d8cc90daa 0x1f4c3dc887f0d7e 0xde4bf8019811a 0x1ec40938be5009d) (w 0x1d043a1878b0eee 0x25ec017859b0b32 0x1f3c46483a1057e 0x103413b8e4b0386)) (q (w 0x1f4c1138981130a 0x2c3400c801d011a 0x1b54067840b006e 0x17a43dc82db0462) (w 0x204443f8cc90046 0x23408886bf0436 0x1ee3dc82db161a 0xafc19084df0161))) (q (q (w 0x1d140e187cf130a 0x86c3b887770f0a 0x3324205801d0fa6 0x21fc35f82db0daa) (w 0x2a4088804e8153 0x23403d84670062 0x1afc36a80cf161a 0x86c16d823110fe)) (q (w 0x1ca423c40318f72 0x23cc25c8e8a80f7 0x9dc464826111f6 0x3ec2f68d608153) (w 0x1f4c35f821b1022 0x3ee43f8cc9011a 0x152088c4df0f5d 0xb6c36a840b0066)))))))) (q (q (q (q (q (q (q (w 0x21fc66481cb0d7e 0x119c08840338062 0x8b45b4840d01f6 0x86c183827717b2) (w 0x102c00c87d30f72 0x72c35f82db0daa 0x156018887f1992 0x8b423380330f5d)) (q (w 0x20440e585650f72 0x1b54664840b0352 0x86c018887f05b6 0x103207dcb690d7e) (w 0x1ee410d827916d6 0x102c01881cb0032 0x332435f82db0daa 0x17a40e488ab10fe))) (q (q (w 0x44643f8cc90046 0x48c26f8c0d0f5d 0xda41888d6117b2 0x1540d488111192) (w 0x86c2b28729022a 0x1d6401b81110fa6 0xb6c36a840b0396 0xc443f8cc90d7e)) (q (w 0x1b542058c7e824f 0x33240e586bf05b6 0x2c20a0c03110fe 0x48c15c82bf0642) (w 0xce01981410002 0x1e2c093800502e6 0x72c3e9821b0e8a 0xb6c36a840b0062)))) (q (q (q (w 0x2c643f8cc90d7e 0x854054807b12d9 0x15415d88c90622 0x2c428780c516d2) (w 0xb6c10d86d5006e 0x1f4c3dc887f0d7e 0xde0e48111067a 0x1ee0e585ed0c29)) (q (w 0x30340a081730381 0x216c418807b1022 0x3143b087450eb2 0xc5c6b08bd90246) (w 0x643e9821b1266 0x1b5420580310396 0xdc66486bf05b6 0xca00cc87f011a))) (q (q (w 0x1f4c10d87450f16 0x1b5420580310396 0x21fc66486bf05b6 0x3145df82ba8063) (w 0x86c15b81730062 0xb6c01b86d50fa6 0x3ea018c87f0d7e 0x351c5e0800500aa)) (q (w 0xdc36a87b9044e 0x6443f86bf05b6 0x1600e89850062 0x19da00cc4bf08f5) (w 0x185c00ec60103c2 0x1d9c26a40318c82 0xde1528d2e8067 0x49423b8621142d))))) (q (q (q (q (w 0xde10a803680ab 0x1ee0a283590179 0x23647e87531155 0x2a6633806902a5) (w 0x287a058c5e3193d 0x3162ea8a7103ca 0x38a07dcc9b0df9 0x177403540e38e2e)) (q (w 0xe9c25f83d48223 0x49e01d88c88247 0x32020a0c11509ed 0x23bc0934145834e) (w 0x4542258144824f 0x173c4a2414589a6 0x54e46286a11182 0x54c461884512ad))) (q (q (w 0x51434b81270076 0x2ca463e41458536 0x1a5c34d89bc82a7 0x122a0a2c145024e) (w 0x1a242a18a3b0482 0x1a6c0cf86a4834f 0x49c01d80708353 0x1bb40dd89d6835f)) (q (w 0x1aa0dfc5370792 0x51409381c18782 0x17742dc4127835e 0x6be3628e5e828b) (w 0x260a0b6c16d0d41 0xab449588c9032e 0x7a0cbc8e311fa 0x65a0e1c5fd1c02)))) (q (q (q (w 0x19c0a941c78402 0xc8c4108839111e 0x115c21f88110fda 0x1cfc593876880cf) (w 0xe6c033859b17be 0x2a422b8a030432 0xba41ff875c80cf 0x1b54271873f05d6)) (q (w 0x20241df859b0da2 0x224444787ed10fe 0x54e41e81508153 0x25420e4c0230da1) (w 0x2720ecc8ab0956 0x2b3c3af409d9ad2 0x10940b041df94c6 0x2f220b0cba107f6))) (q (q (w 0x19c451e41f38072 0x5540ef41fd866a 0x28142ea822483bf 0x285c1f542019602) (w 0x8165068a508407 0x54e40c882302a5 0x290419380331b1d 0x178c05b40338522)) (q (w 0x7947538662816f 0xa4c0b2819d0412 0xa941c1419d8026 0x35a4050405980b2) (w 0x7cc6e440a19db6 0x83606c84d483e7 0x262c2cb86310bed 0x8464cf89931332)))))) (q (q (q (q (q (w 0x16f41d281e907a5 0x88601c864d0b7e 0x270a00cc0190085 0x54c44a42258982) (w 0x26c0a641539122 0x118c2268960829b 0x21f410288a48463 0xf345438a1d113a)) (q (w 0x26144b6850903e6 0x89c366846302c6 0x2bf40ca88f6840b 0x14240f98a270ad6) (w 0x20e441082270bca 0x206423180d3111e 0x34444c28bc51106 0x7340d7419592da))) (q (q (w 0x2a8a0d7c915130a 0x13144c281af188e 0x25840e68042835f 0x223c0ca81af0a7a) (w 0x118c0b1891501a6 0x34444b689850d9a 0x6be2f2806a832b 0x189c1e48c470325)) (q (w 0x1ba4376862f0622 0x258429e86cd02c6 0x2614231819506b2 0x64e0d784c512da) (w 0x2f9430482d11599 0x223c43f8b070392 0x1b340b185090326 0x118c0ca835912c2)))) (q (q (q (w 0x2b320c9c96d130a 0xabc3bf8d650d56 0x109c0e441af88c6 0x135c1558013035e) (w 0x1b340b18509040a 0x14f468882270bca 0x118c0ca835912c2 0x6be0c9896d130a)) (q (w 0x2b8c317818d0dd1 0x8543928e01093e 0x1b340b18509188e 0xd644b0853d0bca) (w 0x25b44c28463032a 0x19c4bd418d8326 0xcf447e89510942 0x1b340b18509035e))) (q (q (w 0xd644b0853d1a22 0x25b44c28463032a 0x118c5ae40678326 0x26140c680a5032b) (w 0x1cc20c6c0670326 0x6341028d2b191e 0x1b34688819300ce 0x1424348819680cf)) (q (w 0x19c4b689850d9a 0x64e65982a6831b 0x64c304876b0045 0x69c01a4193872e) (w 0x283457e84190dd2 0x220c43e88191046 0x307401181c9054e 0xd644b081430326))))) (q (q (q (q (w 0x380422d8dc3122a 0x118c0b185090d22 0x19c4b689850d9a 0xd60f9818d0bb2) (w 0x5f426b815312a1 0xd640f985d90a12 0x261403386911b2a 0xf4a0a1c46312da)) (q (w 0x50c374862f0376 0x36541ac8063074a 0x7cc01a81950d22 0x2614366846302c6) (w 0xd60e685d900ce 0xbac41c810112fd 0xf1c0ae8a0f0396 0x12bc0248a8b045e))) (q (q (w 0x114428488ab01ae 0x18e47e82190a7a 0xc8c5e68bb108c1 0x184c30882eb112a) (w 0x2ba41c386e91402 0x25ec31a815503be 0x2044bf88c904ba 0x23f4471821900c6)) (q (w 0x1b340b185090d22 0x118c02189610a7a 0x1a440e34063930a 0x118c02186cd1c02) (w 0xd42031c063130a 0x2a2c0ae881505a2 0xab447189150092 0x22ac134869108b6)))) (q (q (q (w 0x142403188fd1192 0x11444c286cd02c6 0xd4231804312c2 0x72201ac96d00ce) (w 0x2ba024c05b15ce 0x363a031c02f0186 0x14f42728ef3014e 0xb441ac896108a2)) (q (w 0x202406986d5122a 0x1424231888f10fe 0x3540f0836480cf 0xc9c6c7804709aa) (w 0x1a4477982911482 0xd6428486d505a2 0x118c6888bc5122a 0x11e366846302c6))) (q (q (w 0x26141ac89c512c1 0x1f7419e833a81ab 0x3d431786371066 0x35402486ed0dd2) (w 0x14f427184e507b2 0xd644b0897f08a2 0x19c11f8509056e 0x118c0b186911a22)) (q (w 0x21f43f489850d9a 0x3564b68035008e 0x1e3c4a884a115c9 0x187c27f83250c6e) (w 0xeec4558961076a 0x19c22d834901ce 0x1b3423181630d22 0xb6c43e87e9130a))))))) (q (q (q (q (q (q (w 0x2a2c4bf80d5122a 0xd402388831032 0x11e4b685091a22 0x114422d80e712c1) (w 0x35448a804700cf 0x11e01a84630d22 0x19e348846300cd 0xde40568547183d)) (q (w 0x14f427184e51a2a 0x39c6ed89610bd2 0x116c1a487eb0b22 0x86c3488163130a) (w 0x21f403387e91a22 0x1b340698bc5111e 0xd44b6850908c6 0x19e68880470cae))) (q (q (w 0x139407a84310fb9 0x28343f486ed09c6 0xb445f2838710fa 0x8fc19e87250066) (w 0x24541ac896108a2 0xff41c440ad88c6 0x1e1c031846f06e6 0x10c43b289c30fde)) (q (w 0x1fa426084e309ca 0x21f41c38819141a 0x142438c82e31106 0x2b4495853d08a2) (w 0x24541ac89610a7a 0x58c2848d1100ce 0x25b44c286cd08c6 0x13201ac047006a)))) (q (q (q (w 0x139456a8c79005e 0x20643f4883d08da 0x1144441887d110e 0xce40998d62805f) (w 0x12442898816808f 0x1ac46c2824d0dfe 0x13601a80470d5a 0x546aa86a9102d)) (q (w 0x144c127816503e2 0xd402384910672 0x1c344e44047809a 0x131401a804714f2) (w 0x389c0ed4047864a 0x1424220881d0ea2 0xe44b0845112da 0x3bca026c8e3006a))) (q (q (w 0x144c01a40678d7a 0x35604486fe815b 0xd206bc32f0e22 0xa5402640e78672) (w 0x11c06b80ad052e 0x352026c691006a 0x2b6023803501ce 0x2f9444188230589)) (q (w 0x356128806517b6 0x2a746b088071bb5 0xc4419a86f5122a 0x1fa427183d901aa) (w 0x389c5f2887d0fa2 0x1a44688804d015a 0x1af4228896d0a12 0x35c0f9803912c2))))) (q (q (q (q (w 0x2ad2023c035008e 0x1362508a390fee 0x1d943f740ad92a2 0x10041b980eb0712) (w 0x11ac27184e5034a 0x221c40c87e9107a 0x2f94572888310fa 0x35635e84510a12)) (q (w 0x28e41cb813b1aad 0x206423583851046 0x11c01c896108a2 0x15cc21c80351106) (w 0x118c6e181f30236 0x25b42848887107a 0x2f92073c03501ae 0x39c01c89611c4e))) (q (q (w 0xae015803501ae 0x368c01a8da1008d 0xae02380350056 0xac14b8c870069) (w 0x5444a8402b808e 0x221c40c8823107a 0x7cc0118cdd1106 0x176426b81cd0442)) (q (w 0x1af44b6850908c6 0x11e01a803912c2 0x11c4b68691153d 0x11e01a80b30056) (w 0x23f445585a111c5 0xac4b6850912a2 0xba406a40b383e6 0x20e4410804b0216)))) (q (q (q (w 0x42a06ac4a10a12 0x20644418b290ad2 0x208441c80d508da 0x128435e84510a12) (w 0x138c1b98a9a81ab 0x66c23585690302 0x354507887f1012 0x128435e84510a12)) (q (w 0x202c3c2806281ab 0x10b40568443153a 0x138c2728ab50802 0x1fa441e810319a6) (w 0x221c57288191046 0x8c40c2888310fa 0x11442848a8705c6 0xd401c89610d7a))) (q (q (w 0x34444b684a103e6 0x380449540ad92a2 0x2b605680b312fe 0x1af42848a8701a9) (w 0x18c10e8bd681ab 0x13407687ed153a 0x3084272857506e2 0x20f42368cd318ce)) (q (w 0x221c40c88230fd2 0x142406a888310fa 0x238c25086bd08a2 0x2cc04080ad12a2) (w 0xe44b0896d03e6 0x414011404d806a 0x383c48a82db0dae 0x14243f68883150e)))))) (q (q (q (q (q (w 0x258435e845112da 0x2b2a056c0350072 0x182430386d707b2 0x3ec37e81eb1ba2) (w 0x294c32185371632 0x258435e8ddb061a 0x2c52059c70d0072 0x142405980ad1c1e)) (q (w 0xe44b0845112da 0x238c023802b006a 0x2ce023897a815b 0x20ac48a86511631) (w 0x25f41868e271256 0xab4464897f0e92 0x258435e845111fa 0x2b401580350072))) (q (q (w 0x34ac54f40ad8166 0xac4b684c50a22 0x270a056c0ad009a 0x18a059c53b0a7e) (w 0x364a037c06f19a2 0x139403780ef0632 0x1cfc3bc87890166 0x1d442cc859b0e76)) (q (w 0x1143e387ed0fd2 0x1d3c441887d1112 0x24ac033825b05da 0x14244bd88fd055a) (w 0x2b438886bd08a2 0x11c026848111c6 0xd401c89610056 0x24ea015c69112da)))) (q (q (q (w 0xb643b286650c22 0x36dc18e85cb145e 0x23240ff81f512f6 0x21f4506888510d2) (w 0xd6495897f0e32 0x376c011886d11f9 0x13540f482ce808f 0xcc128824f05e6)) (q (w 0x11c026c291064e 0x1144366802d02c6 0x118c1ac89610a02 0x11e01587271a22) (w 0x94417984d507a1 0xce14883270066 0x1d5c3f6859912f5 0xfe4441804b008a))) (q (q (w 0x35fc36a815d025a 0x1c9c399404585a2 0xca40dd83f68097 0x125c29b81bf111e) (w 0xac0168163130a 0x258428084510d9a 0xb32033c46306b2 0x12c154806719b2)) (q (w 0x864464825d008a 0x1c9c023803311fa 0x1144366802d02c6 0x118c1ac89610a02) (w 0xd401584d11a22 0xb40b189850aca 0x258428086cd0056 0x734688846306b2))))) (q (q (q (q (w 0x86418d8b56806b 0x11447288fc808b 0x238c495871910fe 0x58c4c280350136) (w 0x258428084d1005a 0x118c015869106b2 0xa4400f40358d9a 0x177c39186b70f02)) (q (w 0xb8c0ba404b89a2 0x24ac28084630e32 0x34440e18691130a 0x12e015802d0096) (w 0x19e049841f1c3d 0x12c28880150a0e 0x70c22587230bbe 0x258401584d1006a))) (q (q (w 0x115201ac46306b2 0x1be2ef844b029a 0x3841ac802d0ac5 0x70c225872300de) (w 0x4dc582409389a2 0xf6405385ff0592 0x138c27283110c5e 0x152c6138c730092)) (q (w 0x21f450687e912a2 0x114436681631de6 0x118c1ac89610a02 0x1a44015802d130a) (w 0xac23180350126 0x29402d807a8093 0x2a202dc9850b22 0x5543e3824900d2)))) (q (q (q (w 0x23f444882ad04ba 0x11c4bd8033079e 0x238c0bd89511192 0x2614145897f0bb2) (w 0x2584280845102c6 0xd4049869106b2 0x1c9c3668463005a 0xce01580490136)) (q (w 0x14044c2808d12a1 0x11e015802d12c2 0x238c02387270099 0xd434880490066) (w 0xce015846306b2 0x1a44019809b1d75 0x310201ac02b005a 0x223c02d804302f6))) (q (q (w 0x24540b180d30132 0xb40198035130a 0x238c36684630056 0xd3c47e40358d22) (w 0x2a1445580450556 0x1eec43f81631256 0x37444c28be51106 0x1b3401684d10d22)) (q (w 0x118c01a801912c2 0x2454688821b0056 0x261468880f70066 0xac0168033122a) (w 0xd404d8ad0806b 0xac01689850d22 0x30e201ac033122a 0x26c037801500ce))))))))) (q (q (q (q (q (q (q (q (w 0x11e2ef844b0386 0x11c00c804b12c1 0x66231802b006a 0x10e02180a50145) (w 0x3f4509827b1149 0x2e7c00c804312c2 0x2084023801f052a 0x177c35b8d1101a6)) (q (w 0x245401a81c30e46 0xb44c284630066 0x6649f802b09a2 0x7e26082d90ec9) (w 0x62015c31b0239 0x87c05740198d1e 0x1174272806302ba 0xb8c11287690f0e))) (q (q (w 0x1fa435c86ed063a 0x582016c71910fa 0x8ac273804f027a 0x410e80af045a) (w 0x1bb418e82e3005a 0x21f43f488830f76 0x1e1c38c8887107a 0x635c82250ee6)) (q (w 0xce22586e11901 0xd1a01ac2a5170d 0x225c3a886a30ae2 0x10c2b38a4e8087) (w 0xfd2021c2670636 0x45414482ef064e 0x1267548186808f 0xe1c06184310059)))) (q (q (q (w 0x1a2410e84e509c6 0xb8c09681a30466 0xb63618a870e96 0x272a025c65f0421) (w 0xbfc093404d8046 0x133c02c819c80b7 0x85414c836680b3 0x188c50b811280c7)) (q (w 0x19e33387290c42 0xb8c08e82190241 0x2e410682ce80d3 0x1ee10f873e80df) (w 0x1bb2046c339071d 0x41c50680010682 0xe1c572887d0c7a 0x635e82e3150e))) (q (q (w 0x6634680191305 0x24e01c88d31305 0x24c4b086bd1305 0x26600c89808127) (w 0x1ba04dc8750d45 0xe46158d6303da 0xec423f40a3866a 0x12f42ad81d50a62)) (q (w 0x85a052c03915b6 0x3b6c0528089048e 0xad419d86990016 0xb441ae823501b2) (w 0x7a451b82c7059e 0x28c187805d03e2 0xcd412882570072 0xcd412b81710032))))) (q (q (q (q (w 0x96404d898080bb 0x7a40448ccf00ea 0xe4325806f146e 0x17400c8247066a) (w 0x32ec0388098814b 0x2946c8855b0e6a 0x7b451b81b70146 0x1bc0f48ccf04b2)) (q (w 0x6401c805d066a 0x26ac350804a814f 0x333c12c81a1014a 0x29c044871703d2) (w 0xcd403781ed146e 0x64051803900ba 0x29675380be8097 0x260a054c5dd0369))) (q (q (w 0xad4054804b8096 0x2240f48717199e 0x1bc0f68a37014e 0x28c01c805d066a) (w 0x30d402540a98032 0x11fc0548e8706fa 0x7a40db8699014a 0x22438b857f0afa)) (q (w 0x1bc0f68a37014e 0x28c01c805d066a 0x8d40fe404b8032 0x333c053804b0512) (w 0xcd401c806f03d2 0x1c4c3e5404b80ba 0x241403e893280bb 0x562037c0191b06)))) (q (q (q (w 0x1bc2f1801309a6 0x112c47986a102da 0x1f62f181d680df 0x1be2d189fb00dd) (w 0x1ba051c49f0d49 0x17438981e708d2 0x99c066406f8c86 0x23f4495860903ee)) (q (w 0x19d433e8983122a 0x114c225806f0b8e 0x17438981e7066e 0x1be00c89810c86) (w 0x336c209838107a5 0x25ec01c81ef03d6 0x2cda037c06f0c86 0x1c46af820b0b8e))) (q (q (w 0x287c47e871304ce 0x190c02e871300de 0x1760f3892b0132 0x189a037c7bd1255) (w 0x244a052c643066e 0x2602053cca916a2 0x174037896d01d2 0x34f424e40a98032)) (q (w 0x333437b81e90c0e 0x1d43e58039071e 0x34f40488256815b 0x1a646038a690dee) (w 0x6403a87cb0072 0xf4a048c18b015a 0x37429283cb0342 0x1a842e3803911c6)))))) (q (q (q (q (q (w 0xcf434b8e2306a6 0x29c44189150032 0x5ac01c89611306 0x7a419c8256814f) (w 0x1d424c8d3d0c0e 0xe4048849f014e 0x1bc32180a91302 0x1864304845300ba)) (q (w 0x342048c019014a 0x2f244b688e3000e 0x2544139897b122a 0x26044d389830d46) (w 0x114c03780a50122 0x1e00c803900ba 0xebc16b81e913e1 0xe400384170cd6))) (q (q (w 0x74c470400780ba 0x25846e888711226 0x299a048c87f0072 0x1c321860103d2) (w 0x35ec75486a0814f 0x1e0038c9a8153 0x3bd2056cd7b02d9 0x6448e88cf0022)) (q (w 0x26d40384011815a 0x10ac0088bb7015b 0xb02008c019067a 0x262057c019067a) (w 0x44057838f0152 0x174229806f014e 0x1c31380070072 0x10a445540078c86)))) (q (q (q (w 0x464b6833d157e 0x29e00c84291cf9 0x440c5869702d5 0x17403780070132) (w 0x19407f809e8153 0x1e7c55081350082 0x245429288fd0766 0x388c0498dd1060a)) (q (w 0x5ac04fc019067a 0x1f1444186a30f76 0x374404884fd10e2 0x388c4b6803912c2) (w 0x2a44c18019067a 0x114c02e806f0022 0x1e0528099000e 0x269c008caa90d45))) (q (q (w 0x1bc34b89810123 0x29600c800700ba 0x1ffc2008373181d 0x1fa43b88daf09c6) (w 0x220c43e802f1032 0x15cc35183430daa 0x2afc00188390aea 0x24fc4b68bc914ca)) (q (w 0x195c4c18019134a 0xe4143809312c2 0x2944c086e502ce 0x174229806f000e) (w 0x26aa003c0190bd2 0x64475402f8032 0x17600c89468073 0x1cba037c0190d31))))) (q (q (q (q (w 0x6439540a58032 0x2be00c89988153 0x24ca059c0190565 0x646b340b98032) (w 0x30e00c8dcc817f 0x14a045c0190115 0x6473e40538032 0x1de00c8076819b)) (q (w 0x1bb200cc019033d 0xa4c12940d18d8a 0x2cd2069c16500ea 0x356009811f03ca) (w 0x17201cc9b90071 0x21d404c405d9362 0x366725809881af 0x2ba030c0610171))) (q (q (w 0x1c1c0fd407980f2 0x6e0e5801a815f 0x8a205cc1d90131 0x1c8402a40e18996) (w 0x39e25d811680ab 0x29ea074c5dd0919 0x1c8418040eb865a 0x2de14480b681db)) (q (w 0x2f72077c6c30981 0x175427640a7814e 0x7e361801e81eb 0x20a07bc4fd0389) (w 0x1af41f340838186 0x31e36080c68187 0x1ca07dc9f70485 0x24c5434073853e)))) (q (q (q (w 0xfbc4b040fd8d9a 0x40628b896081ff 0x2582081c51912c1 0x14744b041058a36) (w 0x42e2ab8960820f 0x258205ac0b512c1 0x13cc4b04113942a 0x46e2788960822f)) (q (w 0xfc208ec4f512c1 0x1364005411f89b2 0x2626c80088017 0x1992090c1890131) (w 0x1332096c661080a 0x1c246c0413382de 0x2c00487c0826b 0x35540f88d9a8013))) (q (q (w 0x92005c70b065e 0x2dda012c103020e 0x26ec45841038672 0xe454788ad04f2) (w 0x14b42ca40398d3e 0x7c401b41078e42 0x4ee1818034826f 0x4f610781dd1dc1)) (q (w 0x4f4314841b020d 0x41e08a86250e42 0x18745ea82090069 0x178c5a040358e42) (w 0x1c7c09d413d8026 0x2c209dc2150c46 0x83c29640b1826e 0x4de3908ee10dc6))))))) (q (q (q (q (q (q (w 0x20041f68445142d 0x17fa09bc721026e 0x2ea408940ff81fe 0x47a07fc0b501fe) (w 0x345d489f50042 0x24ac13f88aa801b 0x47e18d89fc8043 0x253a08ecb130239)) (q (w 0x50e63986e90a7a 0x53600c81ab005d 0x4ca0a8c1d90d45 0x54e2e380190526) (w 0x3fa06ac29301a9 0x87403d40ff8c8a 0x28343d5867880f7 0x8ac51a87b703ee))) (q (q (w 0x55618b82d30436 0x23f20acc7c50359 0x25f44c2897f023e 0x34c47e411f9256) (w 0x9fc13388c91156 0x1e9433240d384fa 0x22ac06a88fc82bb 0x4b40ae416184ce)) (q (w 0xbc0b08018825b 0x25446b58ac5118a 0x5764958693127e 0x5862ee81690999) (w 0xba0aec15d0131 0x1a840b1c5c700d6 0x124a0b6c15d02cb 0x34c0ae416f8216)))) (q (q (q (w 0x34e04c892b02da 0x12c403c89bf1159 0x17635086a300ba 0x3ca03cc0130139) (w 0x1aa04ec6930d2a 0x3640e040f38b8e 0x3b5a0aec695013a 0x41638e81050216)) (q (w 0x238c10c88110089 0x1a8c49f849f08a2 0x23f43618ddb01b2 0x1a4c0ae81051256) (w 0x26140698695013a 0x28340778862808b 0x5c630b85b282db 0x16b42d4845d01f5))) (q (q (w 0x9143b481570b5e 0x2f451580ef0be2 0x1b0c50689d102da 0x2d1c0fb8108817b) (w 0x1f8403888e3122a 0x2f447e40fb81b2 0x5c40a3830501f6 0x185c2f4871d0cae)) (q (w 0x414022869501b2 0x24ac069809d02ba 0x3b62022c099130a 0x1a5461289ad0382) (w 0x25446168c72813b 0x12c406588aa817b 0x24fc24a8d7b0022 0x11406986930d2a))))) (q (q (q (q (w 0x42022c92b013a 0x262008c92b0d2a 0x305a022c96d008a 0x1146128695135a) (w 0x38e461240458132 0x34e0a6869e813b 0x11207dc3390269 0xbc35241038206)) (q (w 0x1f2084c9ad020b 0x35ec269807d8896 0x1b2440881590d4a 0x59c0848247060a) (w 0x238c4d686e50d26 0x5746ed8695008a 0x426022870919ca 0x26b408480070209))) (q (q (w 0x4160ae8695008a 0x1a4c0828ce50445 0x88a082c0450e12 0x3ec01786a50206) (w 0x1a4c4d68105015e 0x11604c80450d2a 0x46022809d0021 0x262022c1d11849)) (q (w 0x1a544f340118022 0x2be2288b7a813b 0x964471816102fd 0x27604e86950d46) (w 0x352a07dc107026d 0x3ec05f409d813a 0x1a4c088849f0022 0xd409b40fb813a)))) (q (q (q (w 0x5940088693017e 0x27434a80d901f6 0x3ee34a8e68806b 0x37ca01ac0350032) (w 0x40e1aa89150946 0xd601a802f01f5 0x4207dcd411191 0x53c081410581d6)) (q (w 0x1c8405f828f0d2a 0x1da081c09d0022 0x17204ec09d0d26 0x41404e869501f6) (w 0x366a02ec693006a 0x174196847903c6 0x1c8434981050206 0xd64c280350022))) (q (q (w 0xd434980cd13cd 0xd4022405d8d2a 0x1740938010808b 0x17406c804480bb) (w 0x238c055893e808b 0x374a02ec6931156 0x6434f409d89d2 0x269c4dd897b18ba)) (q (w 0x54c02840ab9826 0x5a404e85c70026 0x269c4dd4051851e 0x116c028897b05f2) (w 0x4402e80ab122a 0x25fc34a8045006a 0x1163618142806b 0x14601a8c8d0021)))))) (q (q (q (q (q (w 0x14602880d9025d 0x44385828d0261 0xf5a02ec03500a2 0x2b24455409d8996) (w 0x2c3498019127e 0x2bcc02e88e30112 0x2e008803500a2 0x38c34980bf0351)) (q (w 0x5fc028800b0306 0xd400888e300ba 0x2a4a005c0990d2a 0x4201ac3a70c92) (w 0x1540084051829e 0x1ef400840558016 0x3ac1d9809880bb 0x2c202ac0550022))) (q (q (w 0x2c38f80550276 0x22670380558022 0x2c044832f1879 0x219420140898022) (w 0xbd43ef8051051e 0x44005871f0112 0x22625b80cc80a3 0x2f2c4f3869500a1)) (q (w 0x14604c869312da 0x142055c1270199 0x43c6bd40518d2a 0x24fc2258ac90b8e) (w 0x154008872111c6 0x502058c0511156 0x45447e828f01da 0x2c602880110162)))) (q (q (q (w 0xcc29680670eb5 0x1c840a0844b0baa 0x2542019c011022a 0x171c22580870246) (w 0x15400a88ab1592 0x19e00880510e42 0x25ec03384d30065 0xce028831f0296)) (q (w 0x1c8402a80b30e65 0x14400882f5047e 0x19c08a840280cf 0x24fc019891505ea) (w 0x14439088e312fa 0x15446480b10022 0xcc02e89848067 0x1540bf8d0a8067))) (q (q (w 0xce019809880bb 0x11240bb85830b15 0x185c00887210406 0x171c0188d7a80cf) (w 0x19a018cc1100aa 0x1c840188c110146 0xdaa018c01100a2 0x14b410985851936)) (q (w 0x17430b80311002 0x14439080331822 0x1a54349800b0022 0x260a008c0930017) (w 0x2c03740318016 0x24ac02689828067 0x1972026c00b0022 0x112c06240518216))))) (q (q (q (q (w 0x160c2ca40558e26 0x17625f844b1dae 0x19e05a8b7901fd 0xab410d804b1229) (w 0x4f2037c00b11c6 0x21e0928215054a 0x3c2049cc131155 0x175433a40a38022)) (q (w 0x175424d40b18896 0x1754225809c8167 0x123c007806c813b 0x217c0138d14801f) (w 0x141442c887d01b6 0x115c20686150192 0x2452013c0110a96 0x232409f81550ed6))) (q (q (w 0x2b2c07e406d9256 0x1b4013840b07fe 0x2cc225892b1c4e 0x254422b854b06be) (w 0x17a435085c70e9a 0x260c2d186090046 0x9e005801112fe 0x18bc3518c65134d)) (q (w 0x260c059896d0292 0x3a036c00b12fe 0x31c219897d001a 0x1cf43ac89db0ef2) (w 0x152c527845701de 0x360088c730c5e 0x13940bc80c10695 0x2efc0068505005a)))) (q (q (q (w 0x115c2a58c270aaa 0x44350892b1306 0x1e44027400d8016 0x8cc1a5821f021a) (w 0x5c09f81f905c2 0x30c1ef8d14801f 0x1554007800d0a06 0xef40dc84570a96)) (q (w 0x168c23185650896 0x1eec351849f12fe 0x22243a887e91046 0x171c43e8a0d01de) (w 0x24ac5ca88830d42 0x269a006c00b1306 0x389c351800d1926 0x2614464802700da))) (q (q (w 0x238c019898312fe 0x3574455400d8016 0x254200bc34d001f 0x344bf8017006a) (w 0x21cc00d8118802f 0x23f4156831b155e 0x174442780d50f2e 0x2c4c181730b46)) (q (w 0x152c35086a30172 0x389c495895108ae 0x25fc01a800b1306 0x9e088835e8037) (w 0x344c280170035 0x8041af400d91c6 0x5e019897f0166 0x1a840a885c7007d)))))))) (q (q (q (q (q (w 0x25c0998eda8037 0xef404e847f002a 0x562ea84cb0896 0x112c05880bb0cf1) (w 0x6ca016c6410baa 0xd608e81130c92 0x8c32085d50039 0x1824016401d8c12)) (q (w 0xb600589830046 0x260c01680a50039 0x5e454a401d8016 0x24ac48a8bbf168e) (w 0x40401a8014805b 0xd618d8068802b 0xef400a86411a41 0x314c06b40158896))) (q (q (w 0xd447e8015134e 0x1d4435085c7005a 0x220c444849f0f76 0x24ac00e89cb0d46) (w 0xcc4c1897f1192 0x5c00688e30b46 0x25fa006c00b0022 0x364c2800d191e)) (q (w 0x3400ac08b0d41 0x1774035801a802f 0x1d44034401d802e 0x130c18d88970f76) (w 0x54406a88fd1d8a 0x238c2d189510a96 0x7403580111256 0x7600b85dd0062)))) (q (q (q (w 0x54400d80d5023d 0x5c028800d0cae 0x6c026400d803a 0x144006888f10fe) (w 0x51400b801d11c6 0x261400b8027002e 0x1a842e38866801b 0x3402a897f002a)) (q (w 0x1a8c07989a6801b 0xb92006c00d0d42 0x14ac09240158c8a 0x28200bc72900ba) (w 0x19c1e8401b82be 0xdc06e801a803b 0x26c25d8013054a 0xcc35085c71af6))) (q (q (w 0x23f200dc35f001a 0x3f448a8043003a 0x444c1887f000a 0xc6c2b6401d8016) (w 0x35c21488fd1d8a 0x25b44c1888f0d46 0x9e00580111256 0x9c43f801d0099)) (q (w 0x25b44c286a11af6 0x3447180911256 0x260c00d8e271256 0x9c6bd401d8016) (w 0x1c6435089a710fe 0x14f427e80f70002 0x6c4958e27003a 0x238c019846312da))))) (q (q (q (w 0x261432b800d12f6 0x3242000c00b1306 0x6e08087290216 0x1a846bd8087001d) (w 0x34019801b12a2 0x5c6bd400f8002 0x400680330d42 0x137403d8810802f)) (q (w 0x17d4281875d07c6 0x214c06481c90616 0x6e008802310fe 0x32440c888431d05) (w 0x2d2418885371c22 0x39c00d888f15f6 0x171c6bd81250896 0x30b46ed897d0d42))) (q (q (w 0x25ec4718033002e 0x1ca44c18985001a 0x5e005800f0002 0x3435080151af5) (w 0x6c44740158002 0x30b46ed897d017a 0x340078017002a 0x2c4c1898511c6)) (q (w 0x33c0e5840c801f 0x149c47e812115be 0x3f45ca89150816 0x260c43f87b9000a) (w 0x24ac4c2865711c6 0x5600585e9001e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9372031480112031408184),(1,126035128885296710801858584),(2,229256563482677),(3,17114734827),(4,6678424001447147511899),(5,253),(6,127005673594936),(7,9372031463069601177656),(8,123),(10,126039888726311250808479800),(12,16107503721),(15,14353287334229588009025),(16,105563317805113),(17,15704498285),(18,123709890592858),(20,2877935291871418138654),(21,4686035980413466746918),(23,16108011625),(24,124),(25,1736884),(28,72544035489883160807407673),(29,106115020169369),(30,126455112474712),(34,14094321396286896324699),(35,8301904130714000335001),(36,864783497633407033),(37,1148556459149582519),(38,208922914324533),(41,596745134090320382233333252260),(44,70125962638366349796384921),(45,968380034904694905),(47,116558635663509),(48,963886881375461440),(49,77380144655278989490167977),(51,1085496715363180634),(55,140203437490227),(56,126455112474680),(57,70125630533916030231847001),(59,127007821332569),(60,534855083892186463082074284180),(61,218257487732787),(62,72846267147483991946633369),(63,56826565858344053000820325647860875288),(65,12618716983882350755910),(67,8892344059559115301017),(68,8265109735502949834841),(70,1148536114761867417),(71,819721659145166913),(73,968380035307593752),(74,314474551308705530535108558868),(76,120),(79,28320028881088666316961953235201225514670329921601),(81,115464222261397151128420383),(83,8265096213708280242265),(84,1157564759124345056),(85,67707668187201282421760089),(86,1035933479626670201),(87,117661971996755),(91,8892344054061624271001),(92,14362542169),(100,14020088513048997175325),(101,132503433453721),(104,1720444882952634427),(105,9408920442119901880408),(106,127005875314841),(107,15033630809),(108,12215287865),(110,8560257641232192577689),(111,123158188761249),(112,1013427027905659016),(113,1148541612991111321),(114,140200686051497),(116,127006546518185),(117,12953510057),(122,16175128759),(124,945889557857630063078484361247),(128,123709890928730),(133,123710025162842),(139,122060555894874),(141,122060556288090),(147,869294795788591225),(148,1148550412104114359),(150,7464206541841990606512797969121308),(173,100065759666233),(177,16107888745),(181,123159530381401),(183,1013428677844189274),(191,92367097372725),(199,1035933479492452473),(204,105565331071064),(213,1148544910854889641),(216,105565331071033),(222,105564391546937),(224,127008022405176),(231,11476992165),(259,117655865073749),(283,2089050),(285,1032282),(291,140203907621051),(293,1013409433303359641),(305,963886881376223353),(321,117659891867737),(379,1085491218543354009),(380,968380035039043737),(382,968374537346687129),(383,118209782390937),(388,14228742341),(415,38388007003771790749769793),(442,1148547112696815799),(470,1013416030373093526),(473,123157517369465),(505,9445818439364708327584),(532,8265109724507162353817),(538,12618072894360322195535),(574,14093884496544566796367),(594,127006546526391),(630,132506722295991),(659,132506923262135),(692,14020088513050473570349),(936,3547457),(938,102816686727337),(948,26575749150),(951,3542202753600629358622),(969,1013431976378949785),(989,3449141),(990,17114734785),(991,945824577910241243532381110302),(995,3449143),(1013,1860053722890649650),(1014,1896082519909613618),(1041,3449175),(1055,869299194237984938),(1066,3481963),(1076,3481969),(1087,3416445),(1094,945862360605771472568673362030),(1211,100066833408057),(1235,123159664599129),(1238,105565196853305),(1242,864791195288543289),(1247,66528037625912),(1253,14020088513050138124341),(1255,1148524020402397338),(1260,309521886043610281603397730324),(1262,8892402629997261095081),(1284,7896071247043240837177),(1286,3383679),(1293,1148524020133961878),(1322,72846340749793457857699976),(1371,117655865196629),(1378,66526158266393),(1444,1720444883825385566),(1468,132507057873052),(1495,819747501359702073),(1503,105565599555647),(1512,116556353429560),(1526,117661972242488),(1528,68009198652322638539915417),(1545,968380035307593881),(1558,139653682085999),(1593,1720444884026613847),(1607,16175128745),(1609,16175128791),(1624,105565331071080),(1633,83571004612693),(1650,140754602959063),(1701,131956831363160),(1717,66527433515093),(1725,126455112474729),(1727,112163139592379),(1735,869298094726373530),(1737,96718677547956825762471968),(1739,14020534418896909189245),(1773,15705358435),(1800,7932973756138441334953),(1811,105565196886077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1efc08b8067177d 0x12042b281010216 0x2146c940178022 0x24545df821b012a) (w 0x6e005892b1306 0xc6c01585a90dd5 0x12d400d852711fa 0x28c00b801f104e)) (q (w 0x1f8c44786a10d46 0x25ec4718463002a 0x42b28985001a 0x260c0078e271256) (w 0x2c00880330902 0x138403d87ea802b 0x10bc3b4876f07c6 0x1d442fa8b490146))) (q (q (w 0x21f44448855141a 0x25f4011804d110a 0x120400a8c2d1bb6 0x2614006897b11c6) (w 0x389c49580010aca 0x2c0088983001e 0x127c03e80b8802b 0x4006818f0d46)) (q (w 0x1ef4000c015001e 0xb1c06f8078801f 0x14c19b81e902be 0x374214820b013e) (w 0x127c4b680d709fa 0xcc0c787c70f76 0x220c3f6845712a2 0x260c011892b1396)))) (q (q (q (w 0x1c0378ddb11c6 0x56008800b046e 0x254400a871319c9 0x1a8422b81390b8e) (w 0x1043dd87ed0456 0x272c4ec86a31106 0x8c007892b1c4e 0x8dc003806f1bb6)) (q (w 0x3447189830002 0x25fa000c00b0022 0x344bd8001137e 0x36005862a8003) (w 0x1ba2007c00b0151 0x442b440158022 0x6e005888c802f 0x11f200ec01101f1))) (q (q (w 0x2c025401f8022 0x4600880c88017 0xb1a011c0010131 0x9e44554027864e) (w 0xcb4708402b8046 0xbe44d6402d8746 0x16201ac0d902fe 0x36401988ab0bc6)) (q (w 0x8c0bf8279135a 0x22aa01bc09911c6 0x9e40bf89ad010e 0x26447180370046) (w 0x1a7c17c89a68047 0x201bc023005e 0x201bc03701b2 0xac01b88e302fe))))) (q (q (q (q (w 0xc84068402b91c6 0x8c4bf40378aa6 0x127c016816e807f 0x8c08587930072) (w 0x8e0bf80d90056 0x16dc2d8812b0051 0x5401b801f0906 0x14424888f0d3e)) (q (w 0x18d42e4891512a2 0x36411f8023000b 0x8ec0008277007e 0x5fc12c8754802b) (w 0x5600080d9002a 0x8fc45580350009 0xfc13c827701b2 0x3944c240058002))) (q (q (w 0x406c800502fe 0x404980d8800b 0x35fc0fb8bf0803f 0xe5c1ce80e1025a) (w 0x5c0088065091e 0x21fc43483ad0026 0x224444788931046 0x2544639854b08ae)) (q (w 0xac2b280331156 0x7c31a80d9064e 0x5fc13c8015000a 0x4601f85c90002) (w 0x444c283750015 0x406c802b000a 0x1294018897b11c6 0x264000825901b2)))) (q (q (q (w 0x144d68000800b 0x1634b80018132 0x1a8a008c0eb1af5 0x35ec17e88ab0962) (w 0x4002893f0d42 0x12c409388aa802b 0x1449f80010d46 0x1cc17b4017802a)) (q (w 0x8e047892a803f 0x1a8c562801f1155 0x8c4b68001127e 0x1a844bf85c71af6) (w 0x25ec495893f137e 0x5600a8005002e 0x544a8800517a1 0x5e0468000802b))) (q (q (w 0x277200fc6470251 0x8e22585d50c92 0x29541eb841f0019 0x112c269829f0026) (w 0x70400a400d8002 0x24fa00ac00517da 0x140444029800a 0x400280aa8057)) (q (w 0xae075803d0056 0x540ad8001024e 0x269c01e402b8056 0xae075802b005b) (w 0xce45582811191 0x201ac15b0029 0xae0158035024e 0x56c01ac03b0001)))))) (q (q (q (q (q (w 0xe600a80eb006f 0xcc394811507e5 0x5401c82590056 0xee0938bae8057) (w 0x401c80150056 0xfe01080148057 0x24b2020c5a70105 0x25bc4a08953067e)) (q (w 0x28344c2801b0082 0x365c441887d1046 0x10a4010401b8d3e 0x6a021c02b002a) (w 0xac02189a7000a 0xbfc024401b8062 0x6c0168001002a 0xfc00080b70056))) (q (q (w 0x9f4460401b8056 0x282425180610087 0x6c0de80148097 0x6c400a401b8056) (w 0xbdc2f18072809b 0x6c026404f8002 0xae07a801b8056 0xac01d8c8f0035)) (q (w 0xac0d88001002a 0x2de4006401b802a 0x42eb824b0046 0x24fc2588d4a801b) (w 0x6c01a88ab000a 0x8e00a803701d2 0xae49f80191ad5 0x6c015805b12a1)))) (q (q (q (w 0xcc00080050046 0x352a011c023002a 0x24fc17e89510946 0x35400080050036) (w 0x8400a80230362 0x248a00dc0150046 0x6c0de402b8086 0x39400dc0150046)) (q (w 0xf4011c015006e 0x286c03a801f134e 0x269c06980010036 0x400d8a1b00ea) (w 0x25da00fc001024e 0x6c00a801f01c6 0x5401180330046 0x417e8282803f))) (q (q (w 0x32c0d5802f0d3e 0x7c0d880010036 0x13b46bd4023802a 0x5c5048d6b0b8e) (w 0x14015801b136a 0xae00a801f0046 0x1406980170095 0x5401189b50056)) (q (w 0x84000801f0036 0xb200ac015003e 0x49c60980f5008e 0x5e0008015006a) (w 0xc9c1b381e1004d 0x49c000829b05de 0x400b8015001e 0x3c0238126801f))))) (q (q (q (q (w 0x22007c001002a 0x20fc0e7823d00ae 0xbbc11b89cf0656 0xd400780010536) (w 0x5ac0cc4009802a 0x406580090d2e 0x24fc0278206801f 0x46a00bc0010d2e)) (q (w 0x9418483ab0216 0xbdc52a83d706fa 0x178c00684d30896 0x3c34b829f0026) (w 0x10403f400d8002 0x1142a5801d086a 0x20844478985015e 0x24fc34f800312a2))) (q (q (w 0x20411f80a70852 0x3400486970cae 0x23c4b640038002 0x24006c0291256) (w 0x5c0cc40038006 0xc00080b70012 0x2405640038062 0x4e0258070801f)) (q (w 0x1a7a00bc2ff0001 0x5c6bd80090026 0x4e00180f5000a 0x26d40078c9317d9) (w 0xc00980050012 0x54005800c8007 0x91c00180070012 0x2001c003002a)))) (q (q (q (w 0x8f4000400785de 0x3614280008017 0x32c2000c0630001 0x5c00181630012) (w 0x1449f8ab7001f 0x35ac001802e8027 0x140078951127e 0x3c004826301aa)) (q (w 0x640094009800a 0x330c001c0030012 0x1a7a007c93f0013 0x3a004c0290012) (w 0x73c005400f800a 0x363c013800d00be 0x82005c003002a 0x44004400d8006))) (q (q (w 0x4e00183b28023 0x4c39483290001 0x54003802f0022 0x1a8a000c0091af6) (w 0x60078001001a 0x2601c8003007d 0x1a8a006cbaf0d45 0x1c005400f8092)) (q (w 0x403b800d002a 0x3c00480050006 0x4001800500ee 0x990012) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1799 100)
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
  have u87 := (R (R (R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72) u79 79) u103 103)
  have u23 := (R u87 Z1110 87)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1186 u8 8) u23 23),(R u6 Z1918 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z527,Z3875,Z527,Z527⟩,Z1395,Z2170,(R u57 Z2923 57)⟩,⟨⟨Z746,Z4072,Z746,Z746⟩,Z1522,Z2335,(R Z3261 u125 125)⟩,⟨⟨Z973,(R (R Z4150 u50 50) u114 114),Z973,Z973⟩,(R u65 Z1679 65),Z2470,Z3434⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3718,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1229 57),(R u70 Z1951 70),Z2793⟩,⟨⟨Z577,Z4019,Z577,Z577⟩,Z1416,Z2224,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u1 Z795 1),Z4089,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,Z2361,Z3306⟩,⟨⟨Z1004,Z4166,Z1004,Z1004⟩,(R (R Z1770 u3 3) u36 36),(R Z2511 u50 50),Z3505⟩⟩,⟨⟨⟨Z421,Z3767,Z421,Z421⟩,Z1334,(R (R Z2033 u8 8) u36 36),Z2833⟩,⟨⟨(R u6 Z635 6),Z4037,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1457,Z2255,(R u57 Z3116 57)⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4117,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1593,Z2387,Z3323⟩,⟨(R u6 Z1063 6),(R u100 Z1838 100),(R (R Z2644 u113 113) u123 123),Z3570⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3823,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1379,Z2086,(R Z2881 u64 64)⟩,⟨⟨(R u70 Z674 70),Z4055,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1492,Z2287,(R u122 Z3201 122)⟩,⟨⟨Z926,(R (R Z4133 u50 50) u114 114),Z926,Z926⟩,Z1629,(R (R Z2433 u79 79) u103 103),Z3378⟩,⟨(R u87 (R u71 Z1139 71) 87),Z1864,Z2691,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3686,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u87 Z1194 87),(R u6 Z1924 6),Z2753⟩,⟨⟨Z554,Z3879,Z554,Z554⟩,Z1404,Z2192,(R u57 Z2928 57)⟩,⟨⟨Z758,Z4076,Z758,Z758⟩,Z1530,Z2341,Z3293⟩,⟨⟨Z987,Z4154,Z987,Z987⟩,(R (R (R Z1716 u2 2) u36 36) u50 50),Z2481,Z3445⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23),Z3729,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23)⟩,Z1275,(R u7 Z1967 7),(R Z2802 u114 114)⟩,⟨⟨Z590,Z4024,Z590,Z590⟩,Z1420,Z2230,(R u122 Z3089 122)⟩,⟨⟨(R u1 Z806 1),Z4094,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u87 Z1562 87),Z2366,Z3310⟩,⟨(R (R Z1027 u5 5) u23 23),Z1786,Z2601,Z3517⟩⟩,⟨⟨⟨Z437,Z3786,Z437,Z437⟩,(R Z1346 u59 59),Z2051,(R u87 Z2839 87)⟩,⟨⟨(R u6 Z647 6),(R (R Z4041 u50 50) u114 114),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1477 u89 89) u125 125),Z2259,(R u57 Z3123 57)⟩,⟨⟨(R Z892 u66 66),Z4121,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1612 u64 64),Z2392,Z3331⟩,⟨(R u6 Z1073 6),(R u100 Z1843 100),Z2652,Z3577⟩⟩,⟨⟨⟨Z490,Z3829,Z490,Z490⟩,Z1383,Z2130,Z2890⟩,⟨⟨Z682,Z4059,Z682,Z682⟩,Z1499,Z2304,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z933,Z4138,Z933,Z933⟩,Z1636,Z2437,Z3385⟩,⟨(R u87 (R u71 Z1148 71) 87),Z1883,Z2700,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3701,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,Z1202,(R u70 Z1938 70),Z2767⟩,⟨⟨Z560,Z3883,Z560,Z560⟩,Z1408,Z2214,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z778,Z4081,Z778,Z778⟩,Z1534,Z2346,Z3297⟩,⟨⟨Z994,Z4158,Z994,Z994⟩,(R u100 Z1721 100),Z2485,Z3470⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3746,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1294 u58 58),(R u7 Z1974 7),Z2807⟩,⟨⟨(R Z602 u5 5),Z4028,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1424,Z2239,(R u122 Z3093 122)⟩,⟨⟨(R u65 Z821 65),Z4098,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u87 Z1569 87),Z2379,Z3314⟩,⟨Z1035,(R u100 Z1829 100),(R Z2615 u59 59),Z3524⟩⟩,⟨⟨⟨Z450,Z3801,Z450,Z450⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2070 57),(R u87 Z2847 87)⟩,⟨⟨(R u6 Z653 6),Z4046,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1481,(R u100 Z2266 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z897 u66 66) u114 114),(R (R Z4125 u50 50) u114 114),(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1617,Z2399,Z3339⟩,⟨(R u70 Z1091 70),(R u100 Z1848 100),(R (R Z2670 u36 36) u50 50),Z3589⟩⟩,⟨⟨⟨Z503,Z3837,Z503,Z503⟩,Z1387,(R u122 Z2155 122),Z2901⟩,⟨⟨(R u7 Z695 7),Z4063,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1509,(R (R Z2323 u105 105) u125 125),(R Z3237 u59 59)⟩,⟨⟨(R u87 Z942 87),Z4142,(R u87 Z942 87),(R u87 Z942 87)⟩,(R u1 Z1644 1),Z2448,Z3412⟩,⟨(R u87 (R u71 Z1155 71) 87),(R (R Z1900 u69 69) u103 103),Z2713,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3710,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1220 57),(R u70 Z1946 70),Z2782⟩,⟨⟨Z570,Z4015,Z570,Z570⟩,Z1412,(R (R Z2220 u105 105) u123 123),(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨(R (R Z787 u72 72) u79 79),Z4085,(R (R Z787 u72 72) u79 79),(R (R Z787 u72 72) u79 79)⟩,Z1540,Z2357,Z3301⟩,⟨⟨Z1000,Z4162,Z1000,Z1000⟩,Z1758,(R u57 Z2502 57),Z3491⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3759,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u122 Z1313 122),Z2011,Z2817⟩,⟨⟨(R (R Z627 u69 69) u79 79),Z4032,(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,Z1450,(R Z2248 u36 36),(R u57 Z3106 57)⟩,⟨⟨Z845,Z4113,Z845,Z845⟩,(R u87 Z1578 87),Z2383,Z3318⟩,⟨(R u87 Z1043 87),(R u100 Z1833 100),(R Z2620 u59 59),Z3564⟩⟩,⟨⟨⟨Z460,Z3810,Z460,Z460⟩,Z1375,(R u57 Z2078 57),Z2860⟩,⟨⟨(R u70 Z667 70),Z4050,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1487,Z2276,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z919 u3 3) u23 23),Z4129,(R (R Z919 u3 3) u23 23),(R (R Z919 u3 3) u23 23)⟩,Z1623,Z2411,Z3372⟩,⟨(R u70 Z1100 70),Z1852,(R u100 Z2681 100),Z3602⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u79 79),Z3866,(R (R Z521 u67 67) u79 79),(R (R Z521 u67 67) u79 79)⟩,Z1391,Z2161,Z2908⟩,⟨⟨(R u7 Z703 7),Z4068,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1513,Z2329,Z3257⟩,⟨⟨Z964,Z4146,Z964,Z964⟩,(R u1 Z1659 1),(R Z2460 u64 64),Z3424⟩,⟨Z1174,Z1905,Z2726,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3666,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u87 Z1190 87),(R u6 Z1920 6),(R Z2750 u125 125)⟩,⟨⟨Z528,Z3876,Z528,Z528⟩,Z1400,Z2175,(R u57 Z2924 57)⟩,⟨⟨Z749,Z4073,Z749,Z749⟩,Z1523,Z2337,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z974,(R (R Z4151 u50 50) u114 114),Z974,Z974⟩,(R (R Z1687 u105 105) u113 113),Z2471,Z3437⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3719,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1234 57),Z1952,Z2794⟩,⟨⟨Z578,Z4021,Z578,Z578⟩,Z1417,Z2226,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u1 Z798 1),Z4091,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1553,Z2362,Z3307⟩,⟨⟨Z1009,Z4167,Z1009,Z1009⟩,(R u100 Z1774 100),Z2594,Z3506⟩⟩,⟨⟨⟨Z424,Z3773,Z424,Z424⟩,Z1336,(R (R Z2034 u8 8) u36 36),Z2834⟩,⟨⟨(R u6 Z638 6),Z4038,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1462,Z2256,(R u57 Z3117 57)⟩,⟨⟨Z872,Z4118,Z872,Z872⟩,Z1599,Z2388,Z3325⟩,⟨(R u6 Z1067 6),(R u100 Z1839 100),(R Z2645 u123 123),Z3572⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3824,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1380,Z2117,(R Z2883 u64 64)⟩,⟨⟨(R u70 Z676 70),(R (R Z4056 u50 50) u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1494,Z2297,(R Z3208 u125 125)⟩,⟨⟨Z928,Z4135,Z928,Z928⟩,Z1632,(R (R Z2434 u79 79) u103 103),Z3380⟩,⟨(R u87 (R u71 Z1142 71) 87),Z1869,(R u100 Z2692 100),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u87 Z1196 87),(R u6 Z1925 6),Z2755⟩,⟨⟨Z556,Z3880,Z556,Z556⟩,Z1405,(R Z2193 u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z760 u8 8),Z4077,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1531,Z2342,Z3294⟩,⟨⟨Z991,Z4155,Z991,Z991⟩,(R (R (R Z1717 u2 2) u36 36) u50 50),Z2482,Z3446⟩⟩,⟨⟨⟨Z368,Z3733,Z368,Z368⟩,(R Z1291 u58 58),(R u7 Z1968 7),(R Z2804 u114 114)⟩,⟨⟨Z596,(R (R Z4025 u50 50) u114 114),Z596,Z596⟩,Z1421,Z2233,(R u122 Z3090 122)⟩,⟨⟨(R u1 Z808 1),(R (R Z4095 u50 50) u114 114),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1564,Z2368,Z3311⟩,⟨(R u87 Z1031 87),(R (R Z1798 u67 67) u103 103),Z2606,Z3519⟩⟩,⟨⟨⟨Z440,Z3787,Z440,Z440⟩,(R Z1348 u59 59),(R u100 Z2054 100),(R u87 Z2841 87)⟩,⟨⟨(R u6 Z648 6),Z4042,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1478 u125 125),(R u100 Z2260 100),(R u57 Z3124 57)⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4122,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,(R Z1613 u64 64),Z2394,Z3333⟩,⟨(R u6 Z1076 6),(R u100 Z1844 100),Z2654,Z3578⟩⟩,⟨⟨⟨Z493,Z3830,Z493,Z493⟩,Z1384,(R Z2138 u58 58),Z2896⟩,⟨⟨(R u7 Z688 7),Z4060,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1500,Z2306,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u87 Z935 87),Z4139,(R u87 Z935 87),(R u87 Z935 87)⟩,Z1637,Z2440,Z3386⟩,⟨(R u87 (R u71 Z1150 71) 87),Z1884,Z2706,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3703,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1204,(R u70 Z1940 70),Z2768⟩,⟨⟨Z561,Z3884,Z561,Z561⟩,Z1409,(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z781,Z4082,Z781,Z781⟩,Z1535,Z2348,Z3298⟩,⟨⟨Z995,Z4159,Z995,Z995⟩,(R u100 Z1730 100),Z2486,Z3472⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3756,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1295 u58 58),(R u7 Z1977 7),Z2808⟩,⟨⟨Z613,Z4029,Z613,Z613⟩,Z1425,Z2242,(R u122 Z3094 122)⟩,⟨⟨(R u65 Z824 65),Z4099,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u87 Z1571 87),Z2380,Z3315⟩,⟨Z1037,(R u100 Z1830 100),(R Z2616 u59 59),Z3546⟩⟩,⟨⟨⟨Z451,Z3803,Z451,Z451⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2072 57),(R u87 Z2850 87)⟩,⟨⟨Z656,Z4047,Z656,Z656⟩,Z1482,(R u100 Z2267 100),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z898,Z4126,Z898,Z898⟩,Z1619,Z2401,Z3341⟩,⟨(R u70 Z1093 70),(R u100 Z1849 100),Z2678,Z3591⟩⟩,⟨⟨⟨Z504,Z3841,Z504,Z504⟩,Z1388,(R u122 Z2157 122),Z2903⟩,⟨⟨(R u7 Z697 7),Z4064,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1510,(R (R Z2325 u105 105) u125 125),Z3245⟩,⟨⟨Z951,Z4143,Z951,Z951⟩,(R u1 Z1647 1),(R Z2456 u64 64),Z3413⟩,⟨(R u87 (R u71 Z1156 71) 87),(R (R Z1901 u69 69) u103 103),Z2719,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3713,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1223 57),(R u70 Z1947 70),Z2783⟩,⟨⟨Z574,Z4016,Z574,Z574⟩,Z1413,(R Z2221 u123 123),Z3052⟩,⟨⟨(R (R Z789 u72 72) u79 79),Z4086,(R (R Z789 u72 72) u79 79),(R (R Z789 u72 72) u79 79)⟩,Z1541,Z2358,Z3303⟩,⟨⟨Z1001,Z4163,Z1001,Z1001⟩,Z1760,(R u57 Z2503 57),Z3495⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3760,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u122 Z1315 122),Z2013,Z2820⟩,⟨⟨(R (R Z628 u69 69) u79 79),Z4033,(R (R Z628 u69 69) u79 79),(R (R Z628 u69 69) u79 79)⟩,Z1451,(R u100 Z2251 100),(R u57 Z3110 57)⟩,⟨⟨Z847,Z4114,Z847,Z847⟩,(R Z1583 u79 79),Z2384,Z3319⟩,⟨(R u87 Z1045 87),(R u100 Z1834 100),Z2630,Z3566⟩⟩,⟨⟨⟨Z463,Z3816,Z463,Z463⟩,Z1376,(R u57 Z2080 57),Z2863⟩,⟨⟨(R u70 Z668 70),Z4052,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1488,Z2280,(R u122 Z3195 122)⟩,⟨⟨(R (R Z921 u3 3) u23 23),Z4130,(R (R Z921 u3 3) u23 23),(R (R Z921 u3 3) u23 23)⟩,Z1625,Z2414,Z3373⟩,⟨(R u70 Z1102 70),Z1857,Z2682,Z3606⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u79 79),Z3868,(R (R Z522 u67 67) u79 79),(R (R Z522 u67 67) u79 79)⟩,Z1392,(R u122 Z2162 122),Z2909⟩,⟨⟨(R u7 Z704 7),Z4069,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1516,Z2330,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z966,(R (R Z4147 u50 50) u114 114),Z966,Z966⟩,Z1661,(R Z2461 u64 64),Z3425⟩,⟨Z1176,(R u6 Z1909 6),Z2729,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3670,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u87 Z1191 87),(R u6 Z1921 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z540,Z3877,Z540,Z540⟩,Z1402,Z2177,(R u57 Z2926 57)⟩,⟨⟨Z751,Z4074,Z751,Z751⟩,Z1528,Z2339,Z3291⟩,⟨⟨Z978,(R (R Z4152 u50 50) u114 114),Z978,Z978⟩,Z1693,Z2476,Z3441⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3722,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1235 57),(R u7 Z1962 7),(R Z2800 u114 114)⟩,⟨⟨Z579,Z4022,Z579,Z579⟩,Z1418,Z2227,(R (R (R Z3076 u58 58) u59 59) u188 188)⟩,⟨⟨(R u1 Z802 1),Z4092,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1555 u23 23),Z2363,Z3308⟩,⟨Z1022,(R u100 Z1775 100),Z2597,Z3510⟩⟩,⟨⟨⟨Z431,Z3774,Z431,Z431⟩,(R Z1344 u59 59),(R u100 Z2048 100),(R u87 Z2836 87)⟩,⟨⟨(R u6 Z642 6),Z4039,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1468,(R u100 Z2257 100),(R u57 Z3118 57)⟩,⟨⟨Z873,Z4119,Z873,Z873⟩,(R Z1609 u64 64),Z2389,Z3327⟩,⟨(R u6 Z1069 6),(R u100 Z1841 100),(R (R Z2646 u113 113) u123 123),Z3574⟩⟩,⟨⟨⟨Z474,Z3826,Z474,Z474⟩,Z1381,Z2121,(R Z2884 u64 64)⟩,⟨⟨(R u70 Z677 70),Z4057,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1496,Z2299,Z3211⟩,⟨⟨(R u87 Z929 87),Z4136,(R u87 Z929 87),(R u87 Z929 87)⟩,Z1634,Z2435,Z3382⟩,⟨(R u87 (R u71 Z1144 71) 87),(R Z1874 u5 5),(R u100 Z2693 100),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u87 Z1198 87),Z1926,Z2761⟩,⟨⟨Z558,Z3881,Z558,Z558⟩,Z1406,(R Z2195 u59 59),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R Z761 u8 8),Z4079,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1532,Z2343,Z3295⟩,⟨⟨Z992,Z4156,Z992,Z992⟩,(R (R (R Z1719 u2 2) u36 36) u50 50),Z2483,Z3456⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3735,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1292 u58 58),(R u7 Z1971 7),(R Z2805 u114 114)⟩,⟨⟨Z599,Z4026,Z599,Z599⟩,Z1422,Z2235,(R u122 Z3091 122)⟩,⟨⟨(R u1 Z809 1),Z4096,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u87 Z1565 87),Z2369,Z3312⟩,⟨(R u87 Z1032 87),(R u100 Z1826 100),Z2607,Z3521⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3789,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1354,(R (R Z2061 u72 72) u103 103),Z2843⟩,⟨⟨(R u6 Z650 6),Z4044,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1479 u89 89) u125 125),Z2262,Z3158⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4123,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1614,Z2396,Z3335⟩,⟨(R u6 Z1077 6),(R u100 Z1846 100),Z2656,Z3579⟩⟩,⟨⟨⟨(R Z495 u3 3),Z3833,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1385,(R Z2140 u58 58),Z2899⟩,⟨⟨(R u7 Z691 7),Z4061,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1502,Z2311,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u87 Z937 87),(R (R Z4140 u50 50) u114 114),(R u87 Z937 87),(R u87 Z937 87)⟩,Z1638,Z2442,Z3388⟩,⟨(R u87 (R u71 Z1152 71) 87),Z1886,Z2707,Z3631⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3707,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1207,(R u70 Z1941 70),(R Z2776 u50 50)⟩,⟨⟨Z566,Z3885,Z566,Z566⟩,Z1410,(R Z2218 u105 105),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z784,(R (R Z4083 u50 50) u114 114),Z784,Z784⟩,Z1537,Z2351,Z3299⟩,⟨⟨Z998,Z4160,Z998,Z998⟩,(R (R Z1744 u66 66) u114 114),Z2487,Z3488⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3757,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u122 Z1308 122),(R u7 Z1978 7),Z2811⟩,⟨⟨Z616,Z4030,Z616,Z616⟩,Z1427,(R Z2245 u36 36),Z3096⟩,⟨⟨(R u65 Z830 65),Z4100,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1573,Z2381,Z3316⟩,⟨Z1039,(R u100 Z1831 100),(R Z2618 u59 59),Z3547⟩⟩,⟨⟨⟨Z454,Z3806,Z454,Z454⟩,(R Z1373 u123 123),(R u57 Z2074 57),(R Z2853 u103 103)⟩,⟨⟨(R u70 Z661 70),Z4048,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1485,Z2268,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z907,Z4127,Z907,Z907⟩,Z1620,Z2404,Z3353⟩,⟨(R u70 Z1097 70),(R u100 Z1850 100),(R u100 Z2679 100),Z3593⟩⟩,⟨⟨⟨Z510,Z3854,Z510,Z510⟩,Z1389,(R u122 Z2159 122),Z2906⟩,⟨⟨(R u7 Z700 7),Z4066,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1511,(R (R Z2327 u105 105) u125 125),Z3246⟩,⟨⟨Z952,Z4144,Z952,Z952⟩,(R u1 Z1650 1),(R Z2458 u64 64),Z3415⟩,⟨(R u87 Z1158 87),(R (R Z1902 u69 69) u103 103),Z2721,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3715,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1225 57),(R u70 Z1949 70),Z2787⟩,⟨⟨Z575,Z4017,Z575,Z575⟩,Z1414,(R (R Z2222 u105 105) u123 123),Z3072⟩,⟨⟨(R (R Z790 u72 72) u79 79),Z4087,(R (R Z790 u72 72) u79 79),(R (R Z790 u72 72) u79 79)⟩,Z1544,Z2359,Z3304⟩,⟨⟨Z1002,Z4164,Z1002,Z1002⟩,Z1763,(R u57 Z2505 57),Z3498⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3762,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1316 u89 89),Z2019,Z2823⟩,⟨⟨(R (R Z630 u69 69) u79 79),Z4034,(R (R Z630 u69 69) u79 79),(R (R Z630 u69 69) u79 79)⟩,Z1452,Z2253,(R u57 Z3111 57)⟩,⟨⟨Z850,Z4115,Z850,Z850⟩,Z1587,Z2385,Z3320⟩,⟨Z1048,(R u100 Z1835 100),(R (R Z2641 u113 113) u123 123),Z3568⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3817,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1377,(R u57 Z2081 57),Z2865⟩,⟨⟨(R u70 Z670 70),Z4053,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1490,Z2281,(R u122 Z3196 122)⟩,⟨⟨(R (R Z924 u3 3) u23 23),Z4131,(R (R Z924 u3 3) u23 23),(R (R Z924 u3 3) u23 23)⟩,Z1626,Z2420,Z3375⟩,⟨(R u70 Z1103 70),Z1858,(R u100 Z2683 100),Z3610⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u79 79),Z3873,(R (R Z525 u67 67) u79 79),(R (R Z525 u67 67) u79 79)⟩,Z1393,(R u122 Z2163 122),Z2910⟩,⟨⟨(R u7 Z706 7),(R (R Z4070 u50 50) u114 114),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1518,Z2332,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z969,(R (R Z4148 u50 50) u114 114),Z969,Z969⟩,(R u65 Z1670 65),Z2464,Z3427⟩,⟨Z1178,(R u6 Z1912 6),Z2736,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3675,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u87 Z1193 87),(R u6 Z1923 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z550,Z3878,Z550,Z550⟩,Z1403,(R Z2191 u59 59),(R u57 Z2927 57)⟩,⟨⟨Z755,Z4075,Z755,Z755⟩,Z1529,Z2340,Z3292⟩,⟨⟨Z986,Z4153,Z986,Z986⟩,Z1698,Z2477,Z3443⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3725,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1269,(R u7 Z1965 7),(R Z2801 u114 114)⟩,⟨⟨Z580,Z4023,Z580,Z580⟩,Z1419,Z2229,(R (R (R Z3078 u58 58) u64 64) u188 188)⟩,⟨⟨(R u1 Z804 1),Z4093,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1561,Z2365,Z3309⟩,⟨(R (R Z1025 u5 5) u23 23),(R u100 Z1780 100),Z2600,Z3512⟩⟩,⟨⟨⟨Z433,Z3784,Z433,Z433⟩,(R Z1345 u59 59),(R u100 Z2049 100),Z2837⟩,⟨⟨(R u6 Z644 6),Z4040,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1476 u89 89) u125 125),(R u100 Z2258 100),(R u57 Z3122 57)⟩,⟨⟨Z882,Z4120,Z882,Z882⟩,(R Z1610 u64 64),Z2390,Z3328⟩,⟨(R u6 Z1071 6),(R u100 Z1842 100),Z2647,Z3575⟩⟩,⟨⟨⟨Z484,Z3827,Z484,Z484⟩,Z1382,Z2124,Z2889⟩,⟨⟨(R u70 Z679 70),Z4058,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1497,Z2300,Z3231⟩,⟨⟨(R u87 Z931 87),Z4137,(R u87 Z931 87),(R u87 Z931 87)⟩,Z1635,Z2436,Z3384⟩,⟨(R u87 (R u71 Z1146 71) 87),(R Z1875 u5 5),(R Z2695 u114 114),Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3696,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1200,(R u70 Z1935 70),Z2762⟩,⟨⟨Z559,Z3882,Z559,Z559⟩,Z1407,(R Z2196 u59 59),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z777,Z4080,Z777,Z777⟩,Z1533,Z2345,Z3296⟩,⟨⟨Z993,Z4157,Z993,Z993⟩,(R u100 Z1720 100),Z2484,Z3469⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3737,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1293 u58 58),(R u7 Z1973 7),Z2806⟩,⟨⟨(R Z601 u5 5),Z4027,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1423,Z2236,(R u122 Z3092 122)⟩,⟨⟨(R u1 Z811 1),Z4097,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1567,Z2371,Z3313⟩,⟨(R u87 Z1034 87),(R u100 Z1828 100),Z2613,Z3522⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3794,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2067 57),(R u87 Z2845 87)⟩,⟨⟨(R u6 Z651 6),Z4045,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1480 u89 89) u125 125),(R u100 Z2264 100),Z3178⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4124,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1616,Z2398,Z3337⟩,⟨(R u70 Z1089 70),(R u100 Z1847 100),Z2665,Z3581⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3835,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1386,(R Z2142 u58 58),Z2900⟩,⟨⟨(R u7 Z694 7),Z4062,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1508,Z2317,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z939,Z4141,Z939,Z939⟩,Z1639,Z2446,Z3390⟩,⟨(R u87 (R u71 Z1153 71) 87),Z1895,Z2712,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3708,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1215 u72 72),(R u70 Z1944 70),Z2781⟩,⟨⟨Z567,Z3886,Z567,Z567⟩,Z1411,(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R (R Z786 u72 72) u79 79),Z4084,(R (R Z786 u72 72) u79 79),(R (R Z786 u72 72) u79 79)⟩,Z1538,Z2356,Z3300⟩,⟨⟨Z999,Z4161,Z999,Z999⟩,Z1746,(R u57 Z2499 57),Z3489⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3758,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1312,Z1979,Z2814⟩,⟨⟨Z625,Z4031,Z625,Z625⟩,Z1428,(R Z2247 u36 36),(R Z3103 u123 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4101,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u87 Z1575 87),Z2382,Z3317⟩,⟨(R u87 Z1041 87),(R u100 Z1832 100),(R Z2619 u59 59),Z3563⟩⟩,⟨⟨⟨Z459,Z3808,Z459,Z459⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2076 57),Z2859⟩,⟨⟨(R u70 Z664 70),Z4049,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1486,(R u100 Z2269 100),(R Z3183 u58 58)⟩,⟨⟨Z913,Z4128,Z913,Z913⟩,Z1621,Z2409,Z3357⟩,⟨(R u70 Z1099 70),(R u100 Z1851 100),Z2680,Z3596⟩⟩,⟨⟨⟨Z516,Z3861,Z516,Z516⟩,Z1390,(R u122 Z2160 122),Z2907⟩,⟨⟨(R u7 Z701 7),Z4067,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1512,(R (R Z2328 u105 105) u125 125),Z3247⟩,⟨⟨Z962,Z4145,Z962,Z962⟩,(R u1 Z1656 1),(R Z2459 u64 64),Z3417⟩,⟨Z1163,(R (R Z1904 u69 69) u103 103),Z2722,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3716,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1226 57),(R u70 Z1950 70),Z2788⟩,⟨⟨Z576,Z4018,Z576,Z576⟩,Z1415,Z2223,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z792,Z4088,Z792,Z792⟩,Z1547,Z2360,Z3305⟩,⟨⟨Z1003,Z4165,Z1003,Z1003⟩,(R (R Z1769 u3 3) u36 36),(R u57 Z2506 57),Z3501⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3763,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1322,Z2025,(R Z2829 u23 23)⟩,⟨⟨Z633,Z4035,Z633,Z633⟩,Z1453,(R u100 Z2254 100),(R u57 Z3112 57)⟩,⟨⟨Z856,(R (R Z4116 u50 50) u114 114),Z856,Z856⟩,Z1588,Z2386,Z3321⟩,⟨(R Z1055 u69 69),(R u100 Z1837 100),(R (R Z2642 u113 113) u123 123),Z3569⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3818,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1378,(R u57 Z2083 57),(R Z2880 u64 64)⟩,⟨⟨(R u70 Z673 70),Z4054,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1491,Z2283,Z3198⟩,⟨⟨(R u87 Z925 87),Z4132,(R u87 Z925 87),(R u87 Z925 87)⟩,Z1627,(R (R Z2430 u79 79) u103 103),Z3376⟩,⟨Z1105,Z1860,(R u100 Z2690 100),Z3613⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u79 79),Z3874,(R (R Z526 u67 67) u79 79),(R (R Z526 u67 67) u79 79)⟩,Z1394,(R Z2165 u105 105),Z2911⟩,⟨⟨Z739,Z4071,Z739,Z739⟩,Z1519,Z2333,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z972,(R (R Z4149 u50 50) u114 114),Z972,Z972⟩,(R u65 Z1673 65),Z2467,Z3432⟩,⟨Z1181,(R u6 Z1915 6),(R (R Z2747 u113 113) u125 125),Z3661⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
