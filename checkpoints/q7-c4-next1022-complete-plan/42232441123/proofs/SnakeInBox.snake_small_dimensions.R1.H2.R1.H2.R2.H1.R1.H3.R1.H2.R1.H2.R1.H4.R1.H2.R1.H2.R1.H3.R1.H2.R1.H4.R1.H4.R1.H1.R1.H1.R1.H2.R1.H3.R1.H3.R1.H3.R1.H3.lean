import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s2474192 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14362386518) (lf 286725) (lf 286725)) (lf 4228243499) (lf 122609976533143) (lf 1085498367919390896)) (node (node (lf 1695889) (lf 14630469649) (lf 1695889) (lf 1695889)) (lf 16711491737) (lf 68725987057693) (lf 3219847)) (node (node (lf 48929945346069) (lf 138550679928886) (lf 48929945346069) (lf 48929945346069)) (lf 6644342851) (lf 12986944728738600517664) (lf 3424565)) (node (lf 3422871587) (lf 7449862223) (lf 61030076801067) (lf 3424613))) (node (node (node (lf 873787397950718084) (lf 17046741118) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030849705) (lf 66526963769369) (lf 2089179)) (node (node (lf 1712273) (lf 92369177608216) (lf 1712273) (lf 1712273)) (lf 33539064504349) (lf 139103053717661) (lf 3244301)) (node (node (lf 1946378261) (lf 128657088397396) (lf 1946378261) (lf 1946378261)) (lf 56630687883331) (lf 9445746396616225063072) (lf 3162431)) (node (lf 30239321546787) (lf 16174948559) (lf 68727060930605) (lf 3391859))) (node (node (node (lf 1237127) (lf 14362001415) (lf 1237127) (lf 1237127)) (lf 33538661834773) (lf 16711950553) (lf 69826438225983)) (node (node (lf 46731190542357) (lf 102265856147496) (lf 46731190542357) (lf 46731190542357)) (lf 34638576148527) (lf 69825364451407) (lf 3277079)) (node (node (lf 2214846491) (lf 131956025983066) (lf 2214846491) (lf 2214846491)) (lf 118761216049288) (lf 7315431461) (lf 3211601)) (node (lf 22542605918217) (lf 102157552558725185994768402) (lf 69826572574767) (lf 3391869))) (node (node (node (lf 1286277) (lf 17046683655) (lf 1286277) (lf 1286277)) (lf 104465886920854) (lf 14967087323) (lf 141304358904033)) (node (node (lf 47832447049751) (lf 123157382692916) (lf 47832447049751) (lf 47832447049751)) (lf 17114325167) (lf 122610245099679) (lf 3424547)) (node (node (lf 8191210140627843104918) (lf 136355146301546) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7315497029) (lf 8121098343) (lf 3359067)) (node (lf 3020251173) (lf 121510330671253) (lf 140203907735759) (lf 1187845)))) (node (node (node (node (lf 286739) (lf 15033475168) (lf 286739) (lf 286739)) (lf 7449600047) (lf 999917878962077846) (lf 811091)) (node (node (lf 1433759) (lf 15435874321) (lf 1433759) (lf 1433759)) (lf 33539064487979) (lf 105181121517887267174711324) (lf 3350935)) (node (node (lf 10330573015638421454856) (lf 119859250413626) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 97322144410151951708749891) (lf 123710025212121) (lf 3359031)) (node (lf 1351717) (lf 13893198023) (lf 13355929156955920744490) (lf 3178857))) (node (node (node (lf 303109) (lf 10200743943) (lf 303109) (lf 303109)) (lf 16174686377) (lf 119311441764505) (lf 1794235)) (node (node (lf 5570207763) (lf 116558433779736) (lf 5570207763) (lf 5570207763)) (lf 68723570810925) (lf 9298167940976408625308) (lf 3162383)) (node (node (lf 4093911069) (lf 139652204838996) (lf 4093911069) (lf 4093911069)) (lf 14430036163) (lf 811043) (lf 3547567)) (node (lf 56628540203047) (lf 132506252353741) (lf 132507057873101) (lf 3539315))) (node (node (node (lf 9740061023700435124228) (lf 15033171975) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1387137825643986964) (lf 1794139) (lf 1720444884026638398)) (node (node (lf 83418980732527781374738436) (lf 123156577386536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 69823216705567) (lf 105785658228184424395685918) (lf 3490073)) (node (node (lf 2080595991) (lf 126458870415456) (lf 2080595991) (lf 2080595991)) (lf 58829979607107) (lf 7449927719) (lf 3277139)) (node (lf 792726454291169416) (lf 51132995625029) (lf 69826438324303) (lf 3506557))) (node (node (node (lf 1679517) (lf 11274616849) (lf 1679517) (lf 1679517)) (lf 1499289) (lf 53332555817037) (lf 141304224751841)) (node (node (lf 118207768879251) (lf 136351522422836) (lf 118207768879251) (lf 118207768879251)) (lf 1564861) (lf 8265145767599913156766) (lf 3408169)) (node (node (lf 10625473221738958618640) (lf 138554572243056) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 14832738501) (lf 925737) (lf 3539291)) (node (lf 4094009381) (lf 118761551593620) (lf 131407411994799) (lf 10201636888)))) (node (node (node (node (lf 1204357) (lf 15704563818) (lf 1204357) (lf 1204357)) (lf 12819226791) (lf 66526426882133) (lf 2039929)) (node (node (lf 1187857) (lf 16107044881) (lf 1187857) (lf 1187857)) (lf 11584834534455804051498) (lf 123709890977949) (lf 3514795)) (node (node (lf 50031738724379) (lf 131953878499386) (lf 50031738724379) (lf 50031738724379)) (lf 46734412128323) (lf 141302345490593) (lf 3522871)) (node (lf 29140078370853) (lf 16040845519) (lf 68727060930667) (lf 3457387))) (node (node (node (lf 1351813) (lf 12080021511) (lf 1351813) (lf 1351813)) (lf 3557187603) (lf 14564384921) (lf 208915598639164)) (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (lf 12685107373) (lf 69825498701915) (lf 3293455)) (node (node (lf 85837127663781805736280084) (lf 128657222615126) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 127008023044291) (lf 7181459491) (lf 3162439)) (node (lf 127004935774371) (lf 6107603027) (lf 1135037413930401964) (lf 3424633))) (node (node (node (lf 368657) (lf 15704342535) (lf 368657) (lf 368657)) (lf 1499191) (lf 51133398278171) (lf 17114718431)) (node (node (lf 6641530511650192507012) (lf 136350717116456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11732696719070832476190) (lf 123710025195679) (lf 3244315)) (node (node (lf 6375596055) (lf 138553498501216) (lf 6375596055) (lf 6375596055)) (lf 5436448843) (lf 15973802150) (lf 3473749)) (node (lf 58827831861283) (lf 48933972254741) (lf 110620845065368920025317422) (lf 3408255))) (node (node (node (lf 647185) (lf 12214255633) (lf 647185) (lf 647185)) (lf 16711606425) (lf 68725718605909) (lf 17249050849)) (node (node (lf 118208171532435) (lf 116560447045686) (lf 118208171532435) (lf 118208171532435)) (lf 1548449) (lf 9371950412022486253726) (lf 3244331)) (node (node (lf 15100813471) (lf 139654889193596) (lf 15100813471) (lf 15100813471)) (lf 5436465223) (lf 1925227) (lf 3318163)) (node (lf 12685025453) (lf 52232775720983) (lf 9372022478413690945710) (lf 12080685108)))) (node (node (node (node (lf 1335431) (lf 16644087928) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 66526426882073) (lf 2072811)) (node (node (lf 663569) (lf 16912449553) (lf 663569) (lf 663569)) (lf 11584834533905444192282) (lf 123709890928797) (lf 3211529)) (node (node (lf 10404368998033204142098) (lf 117661971955796) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 14295802051) (lf 8302034753247350751392) (lf 3473723)) (node (lf 810740302977712260) (lf 62128917192781) (lf 68726792478797) (lf 3342703))) (node (node (node (lf 188423) (lf 12482723847) (lf 188423) (lf 188423)) (lf 3959840803) (lf 123709622493337) (lf 16980353213)) (node (node (lf 29138736029715) (lf 138548666662936) (lf 29138736029715) (lf 29138736029715)) (lf 16980091061) (lf 53332690001951) (lf 3227925)) (node (node (lf 12684861589) (lf 139652339056726) (lf 12684861589) (lf 12684861589)) (lf 118761216065732) (lf 7315677221) (lf 3244363)) (node (lf 127005875298467) (lf 5839151171) (lf 62129856929871) (lf 3539321))) (node (node (node (lf 9887797121271134814212) (lf 16643981319) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1396149973036711958) (lf 12765570287955625000986) (lf 141304359002353)) (node (node (lf 30238650343447) (lf 102266661453876) (lf 30238650343447) (lf 30238650343447)) (lf 12819325087) (lf 140202833862863) (lf 3211553)) (node (node (lf 10671579287) (lf 136354877866086) (lf 10671579287) (lf 10671579287)) (lf 5436448837) (lf 130857387475110) (lf 3408215)) (node (lf 102816082665643) (lf 12544182333624451366932) (lf 132507192090799) (lf 1105925))) (node (node (node (lf 647215) (lf 14227767313) (lf 647215) (lf 647215)) (lf 16711590057) (lf 53332555767885) (lf 17248952545)) (node (node (lf 7896026202252887867526) (lf 126456051843126) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 2105521) (lf 53332690051105) (lf 3178801)) (node (lf 1335331) (lf 6375989323) (lf 59930565173323) (lf 3490145)) (node (lf 8707709976289488486564) (lf 12617996333166656897046) (lf 132507192107217) (lf 12483338298))))) (node (node (node (node (node (lf 155655) (lf 14630469637) (lf 155655) (lf 155655)) (lf 7449468971) (lf 122060287959238) (lf 9445818464107209818288)) (node (node (lf 1302663) (lf 14630920282) (lf 1302663) (lf 1302663)) (lf 1531963) (lf 68725718556749) (lf 3227907)) (node (node (lf 48930482233367) (lf 139650191573046) (lf 48930482233367) (lf 48930482233367)) (lf 5033746499) (lf 12986944728738600452128) (lf 3473717)) (node (lf 3422904355) (lf 14027448519) (lf 13355938164705535475786) (lf 3457381))) (node (node (node (lf 1089541) (lf 139271) (lf 1089541) (lf 1089541)) (lf 16174686383) (lf 123709622509781) (lf 2089147)) (node (node (lf 1543675923) (lf 98966247473176) (lf 1543675923) (lf 1543675923)) (lf 68723570860085) (lf 8265136760400524181660) (lf 3260685)) (node (node (lf 4093878299) (lf 131955623329876) (lf 4093878299) (lf 4093878299)) (lf 56630687948871) (lf 843875) (lf 3277119)) (node (lf 30239724216359) (lf 132506252353743) (lf 8389501005) (lf 3424627))) (node (node (node (lf 1368199) (lf 14362402902) (lf 1368199) (lf 1368199)) (lf 29140480991253) (lf 15101272217) (lf 210015244632158)) (node (node (lf 46732801155093) (lf 116559507521576) (lf 46732801155093) (lf 46732801155093)) (lf 34638576148511) (lf 69825364451359) (lf 3375385)) (node (node (lf 2214846487) (lf 136354072559706) (lf 2214846487) (lf 2214846487)) (lf 58829040083011) (lf 1603340847549022244) (lf 3244369)) (node (lf 2751782949) (lf 1744981) (lf 69826438324327) (lf 3416479))) (node (node (node (lf 1417349) (lf 17046757502) (lf 1417349) (lf 1417349)) (lf 1499317) (lf 999920078253801626) (lf 17249067249)) (node (node (lf 84022336846697872777953286) (lf 126455917625396) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 17114325151) (lf 140202699579599) (lf 3457315)) (node (node (lf 1318945) (lf 138554169589866) (lf 1318945) (lf 1318945)) (lf 7315628109) (lf 7584145449) (lf 3391835)) (node (lf 4094009387) (lf 120960776315076) (lf 140203907735727) (lf 1089553)))) (node (node (node (node (lf 548883) (lf 15435874309) (lf 548883) (lf 548883)) (lf 91277957943850287122169894) (lf 122060220711062) (lf 811059)) (node (node (lf 1695903) (lf 15436226662) (lf 1695903) (lf 1695903)) (lf 33539064487963) (lf 123709890978005) (lf 3416479)) (node (node (lf 10330573015638421438472) (lf 123157785346106) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 13356277955) (lf 141302345490653) (lf 3408183)) (node (lf 29139809902627) (lf 16040714443) (lf 13355938164155175485482) (lf 3359083))) (node (node (node (lf 565253) (lf 10201653272) (lf 565253) (lf 565253)) (lf 3691421747) (lf 15101272279) (lf 2072701)) (node (node (lf 1812127763) (lf 117657945423896) (lf 1812127763) (lf 1812127763)) (lf 68723570810909) (lf 1826911) (lf 3211535)) (node (node (lf 4093878293) (lf 119861129461846) (lf 4093878293) (lf 4093878293)) (lf 15503777987) (lf 7181492323) (lf 3457347)) (node (lf 88858040197222780681601030) (lf 16175079633) (lf 132507057873069) (lf 3252619))) (node (node (node (lf 11342651529) (lf 15033491552) (lf 11342651529) (lf 11342651529)) (lf 11363464594523139899412) (lf 52233044189267) (lf 1720444884026638398)) (node (node (lf 117110136283283) (lf 126455112319016) (lf 117110136283283) (lf 117110136283283)) (lf 69823216672815) (lf 123710025195735) (lf 3522841)) (node (node (lf 4228112411) (lf 128657893703776) (lf 4228112411) (lf 4228112411)) (lf 12175256455500821782594) (lf 13208364209366475784230) (lf 3375445)) (node (lf 32438613270563) (lf 51132995624981) (lf 69826438324271) (lf 3539325))) (node (node (node (lf 918828892453732484) (lf 11275477032) (lf 918828892453732484) (lf 918828892453732484)) (lf 2039991) (lf 68725987057755) (lf 17249050873)) (node (node (lf 118208171548823) (lf 138550545711156) (lf 118208171548823) (lf 118208171548823)) (lf 1564833) (lf 9371954918371161194654) (lf 3457321)) (node (node (lf 10625756950164884652048) (lf 139654083887216) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 15906480325) (lf 991273) (lf 3277149)) (node (lf 7315234853) (lf 120960574849172) (lf 140203773452495) (lf 11274616837)))) (node (node (node (node (lf 1335429) (lf 16107044869) (lf 1335429) (lf 1335429)) (lf 16040452263) (lf 48934106603545) (lf 25233924184)) (node (node (lf 139273) (lf 16107315312) (lf 139273) (lf 139273)) (lf 11584834534455804051482) (lf 139103053766869) (lf 3547567)) (node (node (lf 50031738740763) (lf 136351925076026) (lf 50031738740763) (lf 50031738740763)) (lf 5704818755) (lf 141302345474265) (lf 3359035)) (node (lf 3020234789) (lf 8781650092566125297862) (lf 8389501035) (lf 3506539))) (node (node (node (lf 1613957) (lf 12080701492) (lf 1613957) (lf 1613957)) (lf 3959873587) (lf 136903762043033) (lf 1711436585126035516)) (node (node (lf 10403094675) (lf 128653061865496) (lf 10403094675) (lf 10403094675)) (lf 12685107357) (lf 53332690034719) (lf 3326223)) (node (node (lf 10537361557) (lf 131955757547606) (lf 10537361557) (lf 10537361557)) (lf 127008023109831) (lf 893027) (lf 3342663)) (node (lf 127005338443943) (lf 5704933443) (lf 1957999) (lf 3449251))) (node (node (node (lf 630801) (lf 15704580202) (lf 630801) (lf 630801)) (lf 34638307680279) (lf 52232909840411) (lf 17114587327)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 11732696719070564040734) (lf 123710025162959) (lf 3277083)) (node (node (lf 6375858207) (lf 139653010145376) (lf 6375858207) (lf 6375858207)) (lf 5167996997) (lf 130857387475110) (lf 3490133)) (node (lf 10994520702001000833058) (lf 51132995510293) (lf 132507192090855) (lf 3441023))) (node (node (node (lf 253959) (lf 12215001142) (lf 253959) (lf 253959)) (lf 1482921) (lf 51133398294557) (lf 141303956250849)) (node (node (lf 118209782145171) (lf 117659958689846) (lf 118209782145171) (lf 118209782145171)) (lf 2105533) (lf 1843297) (lf 3260715)) (node (lf 15100813469) (lf 6376005711) (lf 61030211084387) (lf 3375457)) (node (lf 15906250925) (lf 47834326425623) (lf 1974385) (lf 12214255621)))) (node (node (node (node (lf 1597575) (lf 16912449541) (lf 1597575) (lf 1597575)) (lf 62125695672361) (lf 66526963769429) (lf 2072795)) (node (node (lf 1187977) (lf 16912621692) (lf 1187977) (lf 1187977)) (lf 855787295844155546) (lf 139103322218701) (lf 3227913)) (node (node (lf 87421711769747) (lf 119860995244116) (lf 87421711769747) (lf 87421711769747)) (lf 14295867589) (lf 9445746397716005191840) (lf 3506491)) (node (lf 810742502000967812) (lf 12396716465226540220432) (lf 68726792478765) (lf 3457393))) (node (node (node (lf 319495) (lf 12483354682) (lf 319495) (lf 319495)) (lf 3959840787) (lf 16711885013) (lf 141304224653533)) (node (node (lf 46731190509587) (lf 139648178307096) (lf 46731190509587) (lf 46731190509587)) (lf 16980091053) (lf 69825498701903) (lf 3277077)) (node (node (lf 14832607389) (lf 123159932829786) (lf 14832607389) (lf 14832607389)) (lf 114362498449544) (lf 6644342821) (lf 3260747)) (node (lf 127005875364007) (lf 5839151123) (lf 62129856929839) (lf 3187075))) (node (node (node (lf 1286289) (lf 16644104312) (lf 1286289) (lf 1286289)) (lf 1396146124410372118) (lf 12765570287955624935450) (lf 141304358969585)) (node (node (lf 47830836387863) (lf 116560312827956) (lf 47830836387863) (lf 47830836387863)) (lf 17114325179) (lf 140202833862815) (lf 3244321)) (node (node (lf 12819095703) (lf 138553901154406) (lf 12819095703) (lf 12819095703)) (lf 6241787981) (lf 925799) (lf 3424599)) (node (lf 1053944578930204834) (lf 12544200348022960848916) (lf 140203907735783) (lf 1089543))) (node (node (node (lf 9961593105864873607174) (lf 14228267092) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1384601) (lf 68725987057749) (lf 3162371)) (node (node (lf 7896026205551422750854) (lf 128655075131446) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1153025970829394080) (lf 53332690018385) (lf 3211569)) (node (lf 2617548835) (lf 7449731147) (lf 59930565173291) (lf 3514795)) (node (lf 1433647) (lf 12617969311018801217558) (lf 132507192107185) (lf 14227767301))))) (node (node (node (node (node (lf 286727) (lf 14630821978) (lf 286727) (lf 286727)) (lf 4228243495) (lf 122060287959190) (lf 1153054011731607728)) (node (node (lf 1433735) (lf 15033171985) (lf 1433735) (lf 1433735)) (lf 34638710399019) (lf 68725718556701) (lf 3260675)) (node (node (lf 10330573015638421454868) (lf 116560715481146) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 6644359235) (lf 12986944728738332016672) (lf 3506485)) (node (lf 6644129827) (lf 14966989007) (lf 13355938164705535475754) (lf 3408231))) (node (node (node (lf 73733) (lf 1187847) (lf 73733) (lf 73733)) (lf 132503030833321) (lf 14564384981) (lf 1925339)) (node (node (lf 1812111379) (lf 100065759117336) (lf 1812111379) (lf 1812111379)) (lf 68723570860077) (lf 9298167940976811278492) (lf 3293453)) (node (node (lf 6241361947) (lf 136353669906516) (lf 6241361947) (lf 6241361947)) (lf 12027664488512300269574) (lf 876643) (lf 3309887)) (node (lf 56628540153895) (lf 15101206733) (lf 8389500973) (lf 3473779))) (node (node (node (lf 1630343) (lf 14630469639) (lf 1630343) (lf 1630343)) (lf 1387141674136125476) (lf 136904298930329) (lf 210015244632126)) (node (node (lf 46732801187861) (lf 117659019165736) (lf 46732801187861) (lf 46732801187861)) (lf 69823216705591) (lf 69825364418639) (lf 3408153)) (node (node (lf 4228128799) (lf 138553095848026) (lf 4228128799) (lf 4228128799)) (lf 58829979623499) (lf 1892455) (lf 3342673)) (node (lf 10920688686960707141640) (lf 51133264076883) (lf 61030076833871) (lf 3441021))) (node (node (node (lf 1679493) (lf 10200743953) (lf 1679493) (lf 1679493)) (lf 16711606453) (lf 1810525) (lf 17249067233)) (node (node (lf 84023517438318590189256710) (lf 128654940913716) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 140200551833759) (lf 140202699579551) (lf 3227943)) (node (node (lf 53328528793625) (lf 139653681234026) (lf 53328528793625) (lf 53328528793625)) (lf 13758980293) (lf 8121016361) (lf 3440987)) (node (lf 7315234859) (lf 990910679573102740) (lf 140203773485287) (lf 1187973)))) (node (node (node (node (lf 548899) (lf 15436128358) (lf 548899) (lf 548899)) (lf 11879702695) (lf 1777753) (lf 679987)) (node (node (lf 1695919) (lf 15704342545) (lf 1695919) (lf 1695919)) (lf 34638576115739) (lf 123709890977997) (lf 3449251)) (node (node (lf 88520954912905) (lf 126456320278586) (lf 88520954912905) (lf 88520954912905)) (lf 13624713411) (lf 123710025212065) (lf 3424567)) (node (lf 2751766563) (lf 14966972615) (lf 1941613) (lf 3391851))) (node (node (node (lf 1122437) (lf 11274616839) (lf 1122437) (lf 1122437)) (lf 3959857203) (lf 136904298930391) (lf 208915598770268)) (node (node (lf 3422740499) (lf 119856968712216) (lf 3422740499) (lf 3422740499)) (lf 11658617006051033448476) (lf 53332690034775) (lf 3244303)) (node (node (lf 6241361941) (lf 123159664394326) (lf 6241361941) (lf 6241361941)) (lf 15503843527) (lf 6913024067) (lf 3178821)) (node (lf 88859811084653856798556166) (lf 8855446076609906966672) (lf 139104396091597) (lf 3375481))) (node (node (node (lf 6198790635083801870468) (lf 15435874311) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1387141674136010772) (lf 52233044189211) (lf 17249067247)) (node (node (lf 117108525703317) (lf 128654135607336) (lf 117108525703317) (lf 117108525703317)) (lf 69823216672799) (lf 123710025195727) (lf 3162395)) (node (node (lf 6375596059) (lf 131956428636256) (lf 6375596059) (lf 6375596059)) (lf 12175328513094859710530) (lf 131407143297191) (lf 3391829)) (node (lf 58827831877675) (lf 46734814781461) (lf 69826438291535) (lf 3359103))) (node (node (node (lf 253969) (lf 12080021521) (lf 253969) (lf 253969)) (lf 12282306713) (lf 53332555816989) (lf 141304224686305)) (node (node (lf 118209782161559) (lf 139650057355316) (lf 118209782161559) (lf 118209782161559)) (lf 12819243169) (lf 9371954918371161129118) (lf 3162411)) (node (node (lf 10805829789) (lf 138555109113976) (lf 10805829789) (lf 10805829789)) (lf 15906611405) (lf 8121098281) (lf 3342685)) (node (lf 7315365933) (lf 990910679573102740) (lf 140203773452463) (lf 11275378728)))) (node (node (node (node (lf 1597573) (lf 16107217008) (lf 1597573) (lf 1597573)) (lf 16040583343) (lf 66526963769431) (lf 17181909208)) (node (node (lf 270353) (lf 16643981329) (lf 270353) (lf 270353)) (lf 11584834534455803985946) (lf 123709890928845) (lf 3383707)) (node (node (lf 50031738707987) (lf 138550948364346) (lf 50031738707987) (lf 50031738707987)) (lf 5704884293) (lf 123709890896033) (lf 3391803)) (node (lf 3557105701) (lf 1712209) (lf 7315742797) (lf 3285391))) (node (node (node (lf 1105927) (lf 12214255623) (lf 1105927) (lf 1105927)) (lf 3691405347) (lf 15101272277) (lf 17249050861)) (node (node (lf 10403111059) (lf 131951596797976) (lf 10403111059) (lf 10403111059)) (lf 16980091067) (lf 53332690001999) (lf 3178773)) (node (node (lf 10805813397) (lf 136353804124246) (lf 10805813397) (lf 10805813397)) (lf 8486466157489704943750) (lf 811045) (lf 3162443)) (node (lf 127005875314855) (lf 5704933395) (lf 62129856929895) (lf 3473785))) (node (node (node (lf 368669) (lf 16107044871) (lf 368669) (lf 368669)) (lf 34638307581975) (lf 50033349713947) (lf 1153061708313116862)) (node (node (lf 30238247673875) (lf 139649252048936) (lf 30238247673875) (lf 30238247673875)) (lf 12819325111) (lf 140202833862871) (lf 3522845)) (node (node (lf 10805829783) (lf 128658296356966) (lf 10805829783) (lf 10805829783)) (lf 6241755211) (lf 15503769766) (lf 3539285)) (node (lf 10994736874783114616866) (lf 12544200349672429731908) (lf 140203907735787) (lf 3473791))) (node (node (node (lf 385055) (lf 12482723857) (lf 385055) (lf 385055)) (lf 1482905) (lf 68725718605901) (lf 17249018097)) (node (node (lf 118209782210711) (lf 119858981978166) (lf 118209782210711) (lf 118209782210711)) (lf 12685025441) (lf 53332690051161) (lf 3309867)) (node (lf 15100813465) (lf 7449747535) (lf 61030211084363) (lf 3408225)) (node (lf 15906218149) (lf 52232641372183) (lf 13577312605488510795824) (lf 12214902838)))) (node (node (node (node (lf 1335443) (lf 16912523388) (lf 1335443) (lf 1335443)) (lf 11216124826914795126800) (lf 53332287332377) (lf 2072763)) (node (node (lf 1319057) (lf 17046683665) (lf 1319057) (lf 1319057)) (lf 1548349) (lf 139103322218653) (lf 3178765)) (node (node (lf 981886983818403986) (lf 123159530176596) (lf 981886983818403986) (lf 981886983818403986)) (lf 954875284410613892) (lf 9445746397716005126304) (lf 3522875)) (node (lf 1368103) (lf 14027448525) (lf 8389533805) (lf 3482023))) (node (node (node (lf 581639) (lf 14227767303) (lf 581639) (lf 581639)) (lf 1482805) (lf 14564368537) (lf 1153060608667254972)) (node (node (lf 46732801122323) (lf 98967321215016) (lf 46732801122323) (lf 46732801122323)) (lf 16980091037) (lf 69825498701855) (lf 3211543)) (node (node (lf 8117414157133615939732) (lf 126458467762266) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 118760544960648) (lf 892965) (lf 3342667)) (node (lf 8486322024707295297670) (lf 6107586627) (lf 69826572574823) (lf 3219847))) (node (node (node (lf 1417361) (lf 16912449543) (lf 1417361) (lf 1417361)) (lf 11437260579116744491030) (lf 12765561280206010400794) (lf 141304358969569)) (node (node (lf 47832447000599) (lf 117659824472116) (lf 47832447000599) (lf 47832447000599)) (lf 12819292335) (lf 122610245099727) (lf 3277089)) (node (node (lf 14966579351) (lf 139653412798566) (lf 14966579351) (lf 14966579351)) (lf 7315529805) (lf 991335) (lf 3490135)) (node (lf 1053944579064422562) (lf 12544200349672429617172) (lf 132507192058063) (lf 1106053))) (node (node (node (lf 1302673) (lf 14362001425) (lf 1302673) (lf 1302673)) (lf 2039977) (lf 53332555767837) (lf 3187075)) (node (node (lf 1253401) (lf 131953610063926) (lf 1253401) (lf 1253401)) (lf 4765294659) (lf 53332690018337) (lf 3375413)) (node (lf 2885984291) (lf 6375989319) (lf 59930564976683) (lf 3375461)) (node (lf 7449485359) (lf 12617996333166656798742) (lf 1153054011731837136) (lf 14228168788))))) (node (node (node (node (node (lf 548871) (lf 15033171973) (lf 548871) (lf 548871)) (lf 7449468967) (lf 118761685827734) (lf 1153054011597390000)) (node (node (lf 1695879) (lf 15033573472) (lf 1695879) (lf 1695879)) (lf 34638710399003) (lf 105180088500219139439820828) (lf 3326211)) (node (node (lf 10330573011789929414664) (lf 117660227125306) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 6644392003) (lf 12986944727638820388896) (lf 3522869)) (node (lf 87650737709102135901454371) (lf 16040730831) (lf 13355938164705535279146) (lf 3424615))) (node (node (node (lf 172037) (lf 1105937) (lf 172037) (lf 172037)) (lf 16174686381) (lf 136903762043093) (lf 1925307)) (node (node (lf 3422724115) (lf 102264782405656) (lf 3422724115) (lf 3422724115)) (lf 68723570860061) (lf 9298154428528259072156) (lf 3326221)) (node (node (lf 2214830101) (lf 138552693194836) (lf 2214830101) (lf 2214830101)) (lf 12027736546106338197510) (lf 811075) (lf 3350935)) (node (lf 56628540137507) (lf 16174948557) (lf 139104396091627) (lf 3506547))) (node (node (node (lf 9739988966106397196292) (lf 14630838362) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1387141674136125460) (lf 16711884953) (lf 210015244501054)) (node (node (lf 83417800140907063963435012) (lf 119858042454056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 69823216705583) (lf 69825364418591) (lf 3424537)) (node (node (lf 6375612447) (lf 139652607492186) (lf 6375612447) (lf 6375612447)) (lf 58829979639883) (lf 7449927751) (lf 3227987)) (node (lf 11879653543) (lf 48933972369429) (lf 61030076833839) (lf 3473789))) (node (node (node (lf 1417373) (lf 10201735192) (lf 1417373) (lf 1417373)) (lf 1499305) (lf 53332555817045) (lf 141304224751857)) (node (node (lf 84023517546408279781031942) (lf 131953475846196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9371806279240076607646) (lf 9371954918371161194702) (lf 3309863)) (node (node (lf 53328528777241) (lf 136355548954736) (lf 53328528777241) (lf 53328528777241)) (lf 14027432133) (lf 991345) (lf 3490139)) (node (lf 7315267629) (lf 120960776315028) (lf 131407411994831) (lf 10200743941)))) (node (node (node (node (lf 9518817198302440767492) (lf 15704342533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040468655) (lf 53332287348821) (lf 203416228479026)) (node (node (lf 927837191354318982) (lf 15704662122) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638576050203) (lf 139103322218715) (lf 3482023)) (node (node (lf 7969714099905612644488) (lf 128655343566906) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1613893) (lf 123710025113761) (lf 3506487)) (node (lf 3557072931) (lf 16040714439) (lf 7584194667) (lf 3441003))) (node (node (node (lf 1220741) (lf 11275395112) (lf 1220741) (lf 1220741)) (lf 3557187619) (lf 16711885015) (lf 208915598770236)) (node (node (lf 5570256915) (lf 123155503644696) (lf 5570256915) (lf 5570256915)) (lf 11658900734477227884572) (lf 53332690034767) (lf 3260687)) (node (node (lf 6241624093) (lf 126458199326806) (lf 6241624093) (lf 6241624093)) (lf 15503909063) (lf 7181459523) (lf 3227973)) (node (lf 88859811120685952352403462) (lf 5839167571) (lf 139104396091565) (lf 3408249))) (node (node (node (lf 237585) (lf 15436144742) (lf 237585) (lf 237585)) (lf 103366241058964) (lf 51133398278219) (lf 17249067231)) (node (node (lf 117110136348821) (lf 131952670539816) (lf 117110136348821) (lf 117110136348821)) (lf 11732412989545260630046) (lf 140202833862875) (lf 3195163)) (node (node (lf 4228112407) (lf 136354475212896) (lf 4228112407) (lf 4228112407)) (lf 1053955576194228418) (lf 15973802182) (lf 3424597)) (node (lf 58827831894059) (lf 51133264076821) (lf 69826438291503) (lf 3383707))) (node (node (node (lf 385041) (lf 12080783412) (lf 385041) (lf 385041)) (lf 16711606441) (lf 51133398294605) (lf 17249050865)) (node (node (lf 100615985488019) (lf 102266795671606) (lf 100615985488019) (lf 100615985488019)) (lf 1548465) (lf 9371954918370892693662) (lf 3195179)) (node (node (lf 10805829785) (lf 139654620758136) (lf 10805829785) (lf 10805829785)) (lf 5436465227) (lf 1621361844068073512) (lf 3277151)) (node (lf 15906218155) (lf 1761367) (lf 9372026984762365821102) (lf 12080021509)))) (node (node (node (node (lf 1204359) (lf 16643981317) (lf 1204359) (lf 1204359)) (lf 8781505959783715651750) (lf 53332287348761) (lf 2089213)) (node (node (lf 401425) (lf 16644186232) (lf 401425) (lf 401425)) (lf 11584825526706189451290) (lf 139103322218709) (lf 3178761)) (node (node (lf 10404224882845128286226) (lf 139650460008506) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11953868503918561476612) (lf 9445746397716005191888) (lf 3440955)) (node (lf 3557138469) (lf 62128917192783) (lf 7315742765) (lf 3309935))) (node (node (node (lf 73735) (lf 12214919222) (lf 73735) (lf 73735)) (lf 3691405331) (lf 136904298930389) (lf 17249050845)) (node (node (lf 1220629) (lf 136349643374616) (lf 1220629) (lf 1220629)) (lf 139100906021045) (lf 69825498701911) (lf 3195157)) (node (node (lf 14832378013) (lf 138552827412566) (lf 14832378013) (lf 14832378013)) (lf 14027382981) (lf 7315677253) (lf 3195211)) (node (lf 127005338427555) (lf 6107619411) (lf 69826572574827) (lf 3506553))) (node (node (node (lf 630813) (lf 16107233392) (lf 630813) (lf 630813)) (lf 1396149973036711974) (lf 12765570287955625001034) (lf 141304359002361)) (node (node (lf 47830433718291) (lf 100067638165556) (lf 47830433718291) (lf 47830433718291)) (lf 12819325103) (lf 123710025162911) (lf 3178785)) (node (node (lf 14966595743) (lf 131956831289446) (lf 14966595743) (lf 14966595743)) (lf 7315497035) (lf 130857387475110) (lf 3359063)) (node (lf 10994736881380318609451) (lf 12544200349672429731860) (lf 132507192090831) (lf 3506559))) (node (node (node (lf 647199) (lf 12483436602) (lf 647199) (lf 647199)) (lf 2039989) (lf 68725718605853) (lf 17249018081)) (node (node (lf 6715326495144419672198) (lf 123157516910646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1450145) (lf 53332690051153) (lf 3440943)) (node (lf 8264866511433774596240) (lf 5302214727) (lf 61030211084331) (lf 3440993)) (node (lf 15906349229) (lf 12617996333166656897094) (lf 141303419363565) (lf 12482723845)))) (node (node (node (node (lf 1597603) (lf 17046683653) (lf 1597603) (lf 1597603)) (lf 132503030849709) (lf 66526426865689) (lf 2089195)) (node (node (lf 1450129) (lf 17046839422) (lf 1450129) (lf 1450129)) (lf 33539064504365) (lf 139103053717709) (lf 3195149)) (node (node (lf 2214830107) (lf 126458065109076) (lf 2214830107) (lf 2214830107)) (lf 1630279) (lf 9445746397715736690848) (lf 3277117)) (node (lf 25841275035683) (lf 15101206735) (lf 68727060930637) (lf 3359091))) (node (node (node (lf 1122439) (lf 14228185172) (lf 1122439) (lf 1122439)) (lf 33538661834789) (lf 136903762026649) (lf 2089087)) (node (node (lf 29139004497941) (lf 100066832859176) (lf 29139004497941) (lf 29139004497941)) (lf 1564735) (lf 69825364451415) (lf 3227927)) (node (node (lf 1302559) (lf 128657491050586) (lf 1302559) (lf 1302559)) (lf 118761216065672) (lf 565285) (lf 3178833)) (node (lf 1384489) (lf 6107586579) (lf 69826572574799) (lf 3375485))) (node (node (node (lf 1679505) (lf 16912539772) (lf 1679505) (lf 1679505)) (lf 12282290327) (lf 12765570287405265141786) (lf 17249067257)) (node (node (lf 47832446984211) (lf 119858847760436) (lf 47832446984211) (lf 47832446984211)) (lf 12819292319) (lf 140202699612375) (lf 3391779)) (node (node (lf 14966841503) (lf 131957099724906) (lf 14966841503) (lf 14966841503)) (lf 6241755205) (lf 843817) (lf 3539287)) (node (lf 1417261) (lf 121510599237829) (lf 132507192058031) (lf 139269))) (node (node (node (lf 1433745) (lf 14362484822) (lf 1433745) (lf 1433745)) (lf 2039961) (lf 68725987057741) (lf 3195139)) (node (node (lf 18143619768341) (lf 136351656640566) (lf 18143619768341) (lf 18143619768341)) (lf 5033730115) (lf 12986944728738600517712) (lf 3391797)) (node (lf 2886000675) (lf 7449731143) (lf 61030076801099) (lf 3391845)) (node (lf 3154468903) (lf 12617996332616565440534) (lf 1153054011731837104) (lf 14362001413))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x249449a840f129d 0x106c208892c92e7 0x246420a891c92eb 0x255a4b9c97312ea) (w 0x259a4bac55d0ace 0x25d44bbc9590ab6 0x247c2b0892292f3 0x25f64b9861292f7)) (q (w 0x15524bfc5671299 0x1f124c0c32f036a 0x261631689838d1a 0x1aaa4c3c6ab00f5) (w 0x3c03d867f0f7a 0x6a60d381a91313 0x19124c5c32f0805 0x1f3c384498d858a))) (q (q (w 0x1a724c8c7ad131f 0x264e02c867b0f76 0x19ec0074995801e 0x164340869e932f) (w 0x101a4cdc6ab1333 0x65c4c9499d8862 0x1a543a54993801e 0x25342ad8948933f)) (q (w 0x1a2c37f82469343 0x267e4cf87569347 0x1e0a4d2c0dd04b1 0x30c47049a78d1e) (w 0x37c0d449a9915e 0x1f0c3d749ab81c2 0x26be2da8948935b 0x23a4d8c5250b15)))) (q (q (q (w 0x1f3c3c549b3842a 0x14942c985828f17 0x26de2ee808e936b 0x26e6292858f0b09) (w 0x1cb24d9c38f1365 0x10124ddc7350f76 0x149c00749bd884e 0x162340c6810cfe)) (q (w 0x9122cfc59f0b42 0x1bca4dfc22d0546 0xcbc2aa46f38f2a 0x270e33986149383) (w 0x18124d6c9ad0dfd 0x109420349c58bb6 0x27261d883d8938f 0x272e3ad87b30fa5))) (q (q (w 0x1fec4e6c32f138d 0xa40138248939f 0x1c4a4e9c22d13a3 0x275614887138d2a) (w 0x1b924ebc26b0fe5 0x10dc30a46e58f56 0x276e235863093b3 0x1eb44eec7cf0f99)) (q (w 0x1d324f0c64513bf 0x1dec38249e38f86 0x9244f3c75313cb 0x1a46348875293d3) (w 0x1aa4f5c9df0c25 0x1ebc30949ed8576 0x1d344f8c68b13df 0x27d62ae880a93e7))))) (q (q (q (q (w 0x1bfa349c6930e0d 0x27de124870793e2 0x184a4fcc5b30aa1 0x27ee38486950f5a) (w 0x1faa4fec56b0fd5 0x10124ffc2670aca 0x1012500c42309aa 0x12c43234a038956)) (q (w 0x281e4c786fc940b 0x1852504c42f0c29 0x9c4e44a0b884e 0x19dc30a49c98056) (w 0x1f02507c42d141b 0x284e3d78a118f86 0x1af636787bd0d79 0x1e7a50ac47b07b9))) (q (q (w 0x285e30786fd0f9e 0xf62375c68f0dd5 0xdfc3214a19875e 0x1ef43674a1b87ee) (w 0x1ec08c86ab143b 0x191c1c08644943f 0x288620686148703 0x1ec2366c7bb0d99)) (q (w 0xcbc4fa4a238d1a 0xc6c1f149f5938e 0x107c4fa87fa944b 0x289e2e1854a93eb) (w 0x273a514c32f0811 0x1dec36449cf883a 0x28b613e87ea9457 0x1dfa517c5af00d5)))) (q (q (q (w 0x132c202477f8f86 0x28ce3e186fe9463 0x23a1bac3750c85 0x28cc36242118422) (w 0x94085824d146b 0x202a51bc029004e 0x1fec4e3832f13fe 0x28e6197854e93ff)) (q (w 0x105c40b8a0d100d 0x191a51dc40d0832 0x260c3a74a3d896e 0x275e06e89d6947f) (w 0x28ba4c1c9830e01 0x16b43034a2f8b5a 0x290e2e686429483 0x28b640585631459))) (q (q (w 0x19d44038813139e 0x1ffc0698a210cee 0x1ffc06989f4939f 0x18124e7c9cf102e) (w 0x273a4fac6430b66 0xcbc51649cf9476 0x34c33a8813080e 0x18543ff842f0ffe)) (q (w 0x1162516c7ff085e 0x28b251dc3b7095a 0xa8c14949d793ae 0x1ec34486b2945b) (w 0x205c13989fc8d13 0x2852359c7ef13ae 0xdd250ac02b004e 0x8ac4fb437586e6)))))) (q (q (q (q (q (w 0x273c4fbc029004e 0x27fa522c9d7102e 0x1d34124860d07b2 0xac01480270dfe) (w 0x1acc52287f313e2 0x273c4eb88170ffe 0x167431746b381a6 0x205c13389fc8dff)) (q (w 0x1acc06e87f313ae 0x1abc3ca87228d67 0x1d5a391c07b059e 0x267c1fb49cf8f9e) (w 0x27f63d9875a93af 0x1f9a4e5c9cb07ed 0x205c35989ff84fe 0x291e2198614948b))) (q (q (w 0x18b4524c9dd0f7d 0x1a543ab83f69497 0x293e0ce8550949b 0x28f2528c9e30f5d) (w 0x176c2a84a53858a 0x295e18f855894ab 0x17f252cc19d0ab1 0x26da52dc607041e)) (q (w 0x134c28b49b78bbe 0x297e196854e94bb 0xbea530c4430a3d 0x250a0adc15502b6) (w 0x186c4b78a638962 0x16c43034a658c2e 0x299e02e805f0142 0xc72534c5df0c09)))) (q (q (q (w 0x12742d84a6b86d2 0x25e2536c36d00d6 0x27b2537c5f3065e 0x1f344c642bd857a) (w 0x27b631887bf0d2a 0xc3618683650639 0x4541a483451329 0x74422c84570222)) (q (w 0x2bc08c4365839a 0x1ac43b8879694e3 0x91a3cbc07b0ba2 0x159c4494a738186) (w 0x29de303889294eb 0xbea53cc5930c59 0x265a53dc2bf053a 0xc3c19d467d8cfa))) (q (q (w 0xfdc1ec8997863e 0x29fe215887e94fb 0xebc540c0c307ad 0x26164c287b09507) (w 0x27c2c6858f14ed 0x1a7402c4a778142 0x2a1e0da8260950b 0x28404f86591389)) (q (w 0x2a2e2ae888a9513 0x2862546c27310dd 0x21ec43f88670186 0x10ec217844710de) (w 0x157429f889704f2 0x2fc1234a19881a 0x16141ab834a951f 0x1d3450c4a918b16))))) (q (q (q (q (w 0x2a4e06e825a9433 0x176c54485b10c01 0x28404f805f00ba 0x266e4cd807a80bb) (w 0x2a3233fc7bd0cfd 0x153a546c25b0456 0x102c25586430b66 0x219c06e887f065e)) (q (w 0x1eb434a87cd04f6 0x2a34069840d0c26 0x184c3d686950e12 0x17444f8873081a) (w 0x6740da85671126 0x62404f809b0392 0x225a384ca191116 0x183a384c70904fa))) (q (q (w 0x164c3174a198466 0x21dc15b889b152b 0x2dc127829d1432 0x223c292840d07b2) (w 0x10bc43d887f075e 0x14fc13288730876 0x1f043d0874d0312 0x1c24435819510de)) (q (w 0xecc1da899484cb 0x9942b58896856f 0x13c2132c70910d6 0xee433e47098c36) (w 0x10344f88264952f 0x27c6119825884cb 0x9dc435819510dd 0x996132889704fa)))) (q (q (q (w 0x225a54cc4b70c85 0x29d444b4a9b8ace 0x2a7e334866d153b 0x2a861fb831f0675) (w 0xf5a551c1b90aa9 0x199c44d4aa5875e 0x21ca53bc59314ee 0x1d5c1fc80dd04de)) (q (w 0x1d2c3ad8a7c954f 0x1f343e986950d1a 0x1a361d780a10136 0x11ec44d866713e9) (w 0x1a34050809f154a 0x227c2208887096e 0x29f6206843b10f6 0x1e0c1fb89970a85))) (q (q (w 0x1d4434a868f0eae 0x26c53b8a7d0e96 0x223c292840d0142 0x10ec43d83af04ca) (w 0x1104443889f096e 0x1d462db86428d1f 0x12dc346868f1126 0x21ec206888f113e)) (q (w 0x1a3622088870876 0x2a9423d86171135 0xebc55386950e96 0x1104443856910d6) (w 0x21ec346844710ce 0x1bf2347c40d0876 0x9241fc8783939e 0x21cc43780dd0456))))))) (q (q (q (q (q (q (w 0x157c435826f04f2 0x1a3c449805d1116 0x111c4338265081a 0x1a3421d887b075e) (w 0x1a3e503825880bb 0x17425686211105 0x17622088870d1a 0x1802346c3af07a9)) (q (w 0x1e0c12349978b66 0x1a543ab83f88f07 0xfe2503c74b01ba 0x273c3d64a7781ba) (w 0x2a9e0ca824894fb 0x18c24ebc9d71549 0x185c2784aa9853a 0x17c02d8461094e))) (q (q (w 0xf52555c08100fa 0x1e82556c3f7133e 0x1c3a557c7590f86 0x129a558c75d0ef6) (w 0x17c02d84a90996 0xb9c17d4ab39556 0x27403f807d04c6 0x2acc31c861d013e)) (q (w 0x27cc1eb42e78a16 0x2ad620f80c313e7 0x222c13d856510d5 0x28404d833f065e) (w 0x21bc2848ab510ce 0x132c44183b105ce 0xb9e232887b1556 0x1c323c3c7b30f0d)))) (q (q (q (w 0x2ad63e9870d8f66 0x185444b4ab784ae 0xb9e284850b05ce 0xcfa55cc0c30491) (w 0x28404d832f085e 0x2af62b0888a9577 0x2afe55d855b1115 0x184a54dcaab1536)) (q (w 0x199c5044ac18836 0x1a543d68ac1112e 0x199c30246958f9a 0x1802561c0a1013e) (w 0x28404f86050c76 0x1a5432185b30c77 0x221c54d8893113e 0x2aac43d84ab05ce))) (q (q (w 0x137c25142e79566 0x16c55582e709aa 0x196450582e780be 0x17c26a84df094a) (w 0x2a24545465980b6 0x129432c88970d2b 0x16c02f84d509be 0x2a6e32b8a0a8cb3)) (q (w 0x109419f832f12e9 0x2a6c44b80a10136 0x16c02f84df094a 0x137e26a865905ce) (w 0x1f4249849709d9 0x1dd232cc2e70102 0x118427649759422 0x2a6e2b6886a88c3))))) (q (q (q (q (w 0x2aae050809b0681 0x190a230c50b08c1 0x2b163168ab39492 0x181c302858d0b66) (w 0x2b262b5886a958f 0x137c040807d08c1 0x1f2c349824488c3 0x2612565c631032a)) (q (w 0x27c56349858b3a 0x225c53a8ac78142 0xb9c25584651416 0x137c32c889b113e) (w 0x122c278446188c2 0xb9c040807d09de 0x125c27444df88c2 0xb9c040807d0926))) (q (q (w 0x1f04316465988c2 0x27c533468b8d16 0x28404f86050baa 0x193c26f86590bab) (w 0x18c232cca7509be 0x99c4354a678546 0x2b3e1db8a76959b 0x185421b862109d1)) (q (w 0x225c173808100fa 0x193c23084df0cb2 0x198454e42e789be 0x164431644618cba) (w 0x193e3bd877889bf 0xc0c1cd87510699 0x1d5c22b83f706a2 0x1eb43e187cf0ec6)))) (q (q (q (w 0x1cdc39f86130f5e 0x1aac35487bd0f76 0x13fc0b2837500f6 0xedc41280910a02) (w 0x28f425886430412 0x26c3ad8aa08cb3 0x1f4c32c47798142 0xedc3bc87b30eee)) (q (w 0x12c4433840d10fe 0xf7c2328425110e 0xf7c30b889e87bf 0xf7c21d889687bf) (w 0x17c25184a5087a 0x183a1efc88300b6 0xa2c007834d0a62 0x1eec43b867b0e6a))) (q (q (w 0x2ac02c869d0c46 0x48c0f683770606 0x18c422b845906ae 0x1f84232889b0c5a) (w 0x1d8c3e088250122 0xfdc3d787c30f42 0x1eb43e7875707f2 0x10f644183b7081a)) (q (w 0xc7c050809b0675 0x1eb43e7875707ee 0x21ec1ea830f081a 0x1f0c3a6843d092e) (w 0x103423286130f5e 0x10f61ef8883076e 0xd34146857f0c1d 0xf540908353022e)))))) (q (q (q (q (q (w 0x48c2cf4659954a 0x2b1c31686311126 0x196443d84971136 0x1ef4367869f0e6e) (w 0xc0c055807b0d56 0xfe4104837f029e 0x1164321864707ee 0x1e843e9875708ae)) (q (w 0x1f3c3a687c10ec6 0x1ec43d687c30f66 0x10f444f86130f5e 0x209404887e108ca) (w 0x220c1db8513081a 0x10d41ef443d87be 0x167e356807a8a27 0x196612c89ab04ad))) (q (q (w 0x227c2898617094d 0x16c02f843d097e 0x2ac412c443d9106 0x10f422088968a27) (w 0x2794123443d87be 0x10f453f467b8ea6 0x29441ea43df87be 0x1a76334851e887b)) (q (w 0x223a356c79d0f35 0x16342c986010ba6 0x219a367c0a1013e 0xffc20c80d3021e) (w 0x1f143d9875b07ee 0x12fc1db86cf0c5a 0xc7c197889f10fe 0x224c445833f0cc2)))) (q (q (q (w 0x2aac2b3855d07c2 0x220c44d809b08ca 0x16c02f84a50a3e 0xb9c05083df013a) (w 0x129428f8677112e 0xf7c04e805b00be 0x18dc1f0c2e70142 0x225a31bc3df0c2a)) (q (w 0xcfa39ac6371516 0x1ecc3ad83f7063e 0x227c3a6c6430fa6 0x26c31d8a890b66) (w 0xedc39a83df0142 0x221c20a8883095a 0x18dc44b83e1092e 0xf844c5887e87c3))) (q (q (w 0x29d41ef82e70e6a 0x2a721f0c637112e 0x129c28f866d0d3a 0x17c1ef83e10946) (w 0xb9c050809d00b6 0xf8615f82fa87bf 0xf7a251c7290e21 0x163430346378c36)) (q (w 0x1f0c3e0862d0c77 0x1b3c449469d8f5e 0x1cd633c88928e23 0x10ac28f47538ace) (w 0xb9c050809d0ea6 0x1d5e212898a8ea7 0x1d4c254855d1116 0xb9c02d805f0c6e))))) (q (q (q (q (w 0x157c435475390fe 0x1de6310889e8eb7 0x1e6e3a9826b112d 0x26ae3a98277112d) (w 0x224c4f2c6750c29 0x1de415189ed0b6e 0x1894314888f10ee 0xf7c23289ab10de)) (q (w 0x21cc44d8753112e 0x10b425447798f36 0x21fc02d805f084e 0x1d4e3bc8753112e) (w 0x1b1a3bcc66b0c29 0x195c30a46c78f66 0xf7c30d87528f37 0x26ae2b4886a8ea7))) (q (q (w 0x1d743bd87d70c85 0x110421d84a894a3 0x2a2602f863700b6 0x1d323c0c7b30f01) (w 0x227c44985b7096e 0xebc20786570cce 0x124c443887b0c2a 0xf7c050809b091e)) (q (w 0x19dc25446578ea6 0x195c02f805b0786 0x1d4202dc88f1512 0x164444f84b71496) (w 0x1884443889b1126 0x119402d887b0916 0x2a2432b875307be 0x2a2430a8675111e)))) (q (q (q (w 0x17e3d9874e80b7 0x16e02d862507bd 0x912254c0ff1549 0x1e543604657845a) (w 0x1d3603d80e30d5e 0x1ecc3a7c7b10c25 0x18b4545c7c51513 0x1b3e2b388930d9e)) (q (w 0x119420a889b112e 0x16c44b888b0ea6 0x10443674aa18c6e 0x2a84443848b10f6) (w 0x225c3a983df08ca 0x222c31b889b00b6 0x1b3e31083de8c6f 0x2a86017803307d5))) (q (q (w 0x2aae3078aaf07ed 0x29da563c7bb0d51 0x255250cca19155e 0xf9a557c5230a4a) (w 0x8ac4774ad1884e 0x28d41234ad3845a 0xbc01983e8946b 0x2b5e32d861495ab)) (q (w 0x88611085e30c09 0x183a108c0430421 0x188c48447a18f42 0x245a56dc94715b3) (w 0x1a3256ec6210c52 0x12740354adf881e 0x127c0354ae18936 0x131c3234ae38942)))))))) (q (q (q (q (q (q (q (w 0x4a42804ae5859a 0x1f143bb84810c62 0x184c53e83fc95cf 0x1cc63dd873095d3) (w 0x190a575c55d123d 0x2bb63d887b30fa6 0x19e4577c3ab0c09 0x2bce1db891a95e3)) (q (w 0x22a257ac59d1245 0x249448c841904f6 0x2be6210810895ef 0x12c457dc5c30c85) (w 0x18a4313891b1242 0xe9c31d862e95fb 0xacc158892700d6 0x18ba31dc29d056a))) (q (q (w 0x22a257fc7c30f82 0x11ac3164b0181ba 0x2c1618f854e9607 0x1eac3974b078b66) (w 0x19fe33f800e8e5f 0x18ee43d87fd0c75 0x41c08480bf02d5 0x1eec36e86970092)) (q (w 0x1ec35786a90f2a 0x137a354c4b7098a 0x12c423587511492 0x18a4313891b1242) (w 0x95612a810489bf 0x37412d8ab107f9 0x11ac48d4b098456 0x2c362c8862e9617)))) (q (q (q (w 0x2c3e3e187c10dfd 0x12fc588c3b707ed 0x1643b886a49627 0x2c5609682468d4b) (w 0x2c5e05f82ab048d 0xb3458cc4bd0c8d 0x82410382569637 0xaa423f8058963b)) (q (w 0x2c7e317862d0556 0x1204590c2ab0c61 0x2b1e563807a9647 0x2c962d485ab00d5) (w 0x1472593c0b90209 0xedc48c4b298752 0x2cb62b389249657 0x249257fcaff0f5d))) (q (q (w 0x164c58f4b2f8aba 0x1ec35587bd0d3e 0x1ecc3e087d31636 0x184c3d787b10f86) (w 0x9cc45488db0842 0x21e43fd883d04f6 0x166c2cc80588f83 0x1aac3de869f163e)) (q (w 0x1a7e59185c900f6 0x1aae20c84bf1611 0x67418f832f1232 0x18a42a8854f1236) (w 0x23c4311892915d6 0x9f449285b304ce 0x9cc46d827b1152 0x248c13e8b2c963f))))) (q (q (q (q (w 0x2472598c229165b 0x19ac493867709be 0x197c49486751246 0x1e363e1878c89bf) (w 0x2494599c5671245 0x1ecc3804b3589be 0x248c2ad891e8e03 0x2ce64f58a98966f)) (q (w 0x247421089eb15f9 0x24a448f897b15e2 0xc7c3554afd8c46 0x15442a78919033a) (w 0x22a446d8afd1472 0x9f413d8273124a 0x188c49486291236 0x1542355c26711e2))) (q (q (w 0x1aac114897b038e 0x2cba0e3c27d124a 0x1912355c91f04fa 0x1b24354897b8596) (w 0x1ecc3bd84c70fa6 0x184c3d887b715da 0x20f448c8af701ba 0x24940df88790ff6)) (q (w 0xb2c25d87c08d53 0x1ecc3e986450c86 0x22a421086130f62 0x249c48e892104f6) (w 0x19bc33c85d31252 0x137c4928b350cc6 0x71c58f826711e2 0x10343a744df8d56)))) (q (q (q (w 0x8a459946c98f66 0x2bb6197840a8e9f 0x24a40ad81570d52 0x20fc43d85db136e) (w 0x99c47882fb165a 0x9ec45481c7163e 0x137c13e827311b6 0x9f4492874f0d56)) (q (w 0x1d3e57f86128d53 0x2bde197842b0671 0x12ac28d87c11239 0xbc420683790596) (w 0x184c4da86450c86 0xdb43d887910f9a 0x181c3d9879d0f9e 0x24843e287c70f7e))) (q (q (w 0x248c2e9863b074e 0x249431189290ace 0x2c7c13388f104fa 0x1ac26f86ab038e) (w 0xac443d87fd0566 0x71e35482b5124e 0x71a31dc79d0f21 0x12c19f41c79662)) (q (w 0x17fc1c386068d53 0xe441c286048f23 0xe0e1c1854e8f63 0x2cb411489b70c0a) (w 0xb6404784df0d56 0x71c41f887b05ae 0x137e20c8a76838f 0x2b6a186c0330619)))))) (q (q (q (q (q (w 0xc40cc46ab95ba 0x66e018819a8333 0x6f218ec0330639 0x10407d41bd8086) (w 0x3e602080f881f7 0x26ca07bc04101ed 0x2740bb47c1808a 0x13601f804c82ef)) (q (w 0xeb2068c02f01a1 0x11419a43ad8142 0x1f360198a6a866b 0x122063c027018d) (w 0x2641cd4049804a 0x11e01280468737 0xc9a18bc02b062d 0xf41924327807a))) (q (q (w 0x6be01d81ae864b 0x6b20d5c03b0355 0xe407141ad8076 0x39e01c80e681c7) (w 0x5aa064c0270191 0x2540b4416b812a 0x87604b821c82d3 0x289a072c03901c9)) (q (w 0x25f44a749b38a56 0x6a601d81a892fb 0x3a341c683001d 0x1a1c00746858d0a) (w 0x1a1e3518058801f 0x162350c6a100b1 0x1abc03d40598d4e 0x1ee358807a8d47)))) (q (q (q (w 0x61a098c6d50261 0x1b7c0c346a78dc2 0x61e37181868d5f 0xc22105c6f70415) (w 0x1d1c1e043098e56 0xf063a483c08d63 0x183a36ac7a50c1d 0x1e8c30746df8f3e)) (q (w 0x1b8e3d3860e8dc3 0x61a307c7a90c1d 0x1e7418441878f3a 0x1bde3bd875c8613) (w 0x1b2a395c77b0ecd 0x1ca438e46cb8e52 0x4c639481308e3b 0x1b7a394c7cf0ec1))) (q (q (w 0x1f0c38a46df8f9e 0x1d1e3e187628e2b 0x1e82357c7c30d5d 0x1ecc35347498f86) (w 0x1b863d986e08d4f 0x1c82376c7bb0dd9 0x1ef435b47218f76 0x1bbe3de86ee8d6f)) (q (w 0x1a6a39bc7bd0e6d 0x1eac35c469b8f56 0x1afe3d586be8d73 0x1ac2341c7ab0d05) (w 0x1e5439d46b18f56 0x1a163ca86848e77 0x1a8a343c7950d0d 0x1dc403d46a38f2a))))) (q (q (q (q (w 0x3e393800e80f7 0x8202cc72700b1 0x21c01040418082 0x1c9e3ec8020810f) (w 0x8201ac0350041 0x10c010403f807e 0x11602280208087 0x82041c0830041)) (q (w 0x209c0104085810a 0x1d8642380208ebb 0x823b1c83b0041 0x213c0104767905e) (w 0x1dee41580208ee3 0x823cac8330041 0x218c010479d90a6 0x1e8642d80208f3f))) (q (q (w 0x823d1c84b0041 0x20dc01047a590be 0x1ea641f80208f4f 0x823d5c8430041) (w 0x5c047402190ae 0x6600c808e802f 0x23a00dc01b011d 0xdc024408f8fba)) (q (w 0x11e01b80468093 0x11a024c0930091 0xb402640478126 0x1c9e0118726809b) (w 0xfa01ac7db0069 0x1f8c3ae403f805a 0x23e3f2808e8ebb 0x1d8a3b0c8050ec1)))) (q (q (q (w 0x1fb43b347638ff2 0x1dc640687708ecf 0x1e523bdc7e90ef5 0x20443ce47958fe2) (w 0x1e7e410879e8f3b 0x1e8a3d0c8190f41 0x20743d247a39012 0x1e9e3fa87a68f4b)) (q (w 0x1eaa3d4c7fd0f51 0x205401047ab9002 0x242c23589088043 0x6544df47b38c5a) (w 0xfce1f9825a8f77 0x1ef602280430ab1 0x16743dd89830c5d 0x105447447c38546))) (q (q (w 0x22da3e7c8e111ba 0x1f664a78935082e 0x1f763b0846b0f45 0x1f9620a84211155) (w 0xa8c470846b11bd 0x1ece3d9862d0c5e 0x1f944968419115d 0x22b406e88f48fcb)) (q (w 0x244c3e188e8900b 0x26bc4a5480d91a2 0x3ee0ae80fa9023 0x96a3ecc7e50fb1) (w 0x22c27347e59562 0xb1432344e789d6 0x16742c9895e89d7 0x23f43a888fa902b))))))) (q (q (q (q (q (q (w 0x164c4b2481d89d6 0x252c235893e904f 0x229c27588a49057 0x1140208406905f) (w 0x1842528aa09067 0x13ac4b744a580ca 0x156241bc8ff1226 0x15ac46a41b7836e)) (q (w 0x254c23589468ab3 0x20fe2c988fa9077 0xff2417c82f1175 0xe5c4cd484381ba) (w 0x105446243978732 0x211e309856b1192 0x212e1c2838d067d 0x213e4a7846b1285))) (q (q (w 0x253a429c23304ad 0x12b44a3485794ca 0x24aa42dc9531272 0x24b242fc4b1096e) (w 0x216c42f893b097e 0x914143845890b7 0x184c3d78a330e8e 0xebc116819508ce)) (q (w 0x23dc45f88d711ea 0x13ac32388f111e6 0x1f4c511884690bf 0x1adc063485f90be) (w 0x49c05280ff130e 0x140422c83f906fe 0x119c1d883f707ae 0x20c443688df11ba)))) (q (q (q (w 0x262235bc8db11c2 0xdbc4c448638a52 0x149c29484ff014a 0x193c1eb845908ae) (w 0x1edc4f187470e92 0x261a4d7c4670f5e 0x15ac46049b7943a 0x299602f8764944f)) (q (w 0x47c093845907ae 0xdd435186dd02d2 0xec423384ff0a02 0x2ac636b816894d7) (w 0x484061867d0226 0x14a422c8501014a 0xa7c4ca4adb8a4e 0x2bf62ac896e95bb))) (q (q (w 0x21944578a6b1159 0x30c5534a6b9052 0x218a535ca6b154f 0x1d241bf80b90a4e) (w 0x6541db83f70492 0x20f448d89191152 0x190c5198a6b10f2 0x231c1db89ae94d7)) (q (w 0x230c434882d118a 0x8b44e98a6b1192 0x190c16482c70d6e 0x273c4ee864f0c8e) (w 0x1edc4f18a330e8e 0x9a430987af0f5a 0x2bf442d897310be 0x279c55246b7944e))))) (q (q (q (q (w 0x9a445b80c30492 0x8b42338195106e 0x2b6c552485f9226 0x17c37087470c9e) (w 0x217c3e987d10fae 0x23a423383b1045a 0x21644a18913126a 0x249440b894f11a2)) (q (w 0x1ade4b9885b0d6e 0x247448d84ad1231 0x237c25688dc90bf 0x29ae2b588c693a7) (w 0x1d2256dc56b1189 0x185c4694aff8a46 0x1a0c39c4b1f8ad6 0x15ac45e4739869a))) (q (q (w 0x2c7e58f86b6965b 0x1adc58f861712d9 0x2c7e18a83d48d6f 0x19f45428b2f88f2) (w 0x14a406280bd053e 0x1d2412486570a4e 0x2cc611689e31466 0x13ac59ac26b11e9)) (q (w 0x200c59887d11677 0x6542078881108a 0x24ec463892b075e 0x2cc259ec85b128e) (w 0x2cfe420887d0ffe 0x2d06275826b11e5 0x24e44968b3f0fa2 0x1cca59fc1950762)))) (q (q (q (w 0xddc5a1c327001e 0x1cec36e4b45807a 0x14041b78169069a 0xfdc4e7877309fe) (w 0x30c05e8113168a 0x14a42928315018a 0x116422b85230a4e 0x1d244e483d5154a)) (q (w 0xec411689e30e8e 0x1a1c36e473b88ce 0x30c14f8b4782d2 0x2a9432b811106a2) (w 0x1a44349845908ae 0x1b84371860f0eca 0x2640ca83b1045a 0x2a9405e8b429693))) (q (q (w 0x14a42938523007a 0x4541a88adc9687 0x116422b86570222 0x1d2c3aa87290d26) (w 0x2d2429385291686 0xdc401e81950762 0x140452281430132 0x1dd41fb83f909fe)) (q (w 0xec4233873b0eb2 0x149430c894a8e77 0x2d2611687491687 0x13ac5a5c26b11ed) (w 0x25445a4cb490fa2 0x184459f873b12a6 0x1f4259fc3b110b6 0x2d3e2758b4d8e92)))))) (q (q (q (q (q (w 0x104c207827f115d 0x107413f88aa96a3 0x2cfe59f8b51125a 0x13ac5a9c26b117d) (w 0x14ec5984b558fa2 0x2d544f1874907aa 0x20b44628467081e 0x232446a88690fd6)) (q (w 0x216c59e83b1167e 0x1afc2cf4b3d845a 0x13ac13588f0967f 0x24825acc7d116af) (w 0x2d643a485250c32 0x2464493891b076e 0x8b442d8b3d1252 0x2d6613588d6967b))) (q (q (w 0x2d763e88b5b89d6 0x2d7e29185291689 0x1d2411c855f1689 0x14a433f4b6196be) (w 0xa341bd89870e92 0x1f5c3238643058e 0x4545b083f70dee 0x116422b83130226)) (q (w 0x2d744f1874707aa 0x237423383b1081e 0x1fbc418886d11be 0x23b446d88bd11c2) (w 0xc9a146c85b167a 0x242c23383d50626 0x2cf648289090762 0x50c055811f022d)))) (q (q (q (w 0xc542de839a823f 0x1d9402f83d5167a 0x1d14369811f08b2 0x82434486a30e66) (w 0x191c32183710286 0xfdc1fc84ff0a02 0x20e43ac87750fa2 0x24241d8846710ea)) (q (w 0x47e482890b081e 0x45c11786830da1 0xfe45af81490e92 0x26dc08b4b3d87ee) (w 0x14040a2837b0412 0x1f5c3b986470c86 0x2f459e86f7139e 0x116422b8313018a))) (q (q (w 0x278c3a383d5154a 0x119c1d8840f023e 0x21d446c8909120e 0x241448b87f71072) (w 0x47e42d828d1216 0x1ca43c583650b09 0x12b4207873a851b 0x2544475893711a6)) (q (w 0x185c4938915128a 0x47e35b8611023e 0x253a35bc619127d 0x15ac4a1473b8ad6) (w 0x1d224dbc8c70fef 0x2b6c49a4b3d845a 0x2d7e2b5892496bb 0x24da5b0c4470c29))))) (q (q (q (q (w 0x15ac4654b638c2e 0x184c59887ae96cb 0x15ac4744b67832a 0x1d825b5c8bd16d3) (w 0x220c00d80170032 0x25445a488e09107 0x2542824b4992a6 0x10ec30a4b6d8132)) (q (w 0x2dc6143865696df 0xb145b9c61911f5 0x25925bac52504d6 0x14945ba8b778c32) (w 0x2de6135890096eb 0x2dd44b88b7b858a 0x2a1414f865696eb 0x11625bec46d08d2))) (q (q (w 0x2b1c5be8b7196e2 0xf4163864306fe 0x1a825bec14f16da 0x32414f8b7f8d72) (w 0x29dc06f86570492 0x11b4234826b1206 0x29140ca822d076e 0xedc5b84b818c22)) (q (w 0x29145be8b81032a 0x1cac3e88b6d07f2 0x2aac3b986fd0dee 0x2dd436f86e30e92) (w 0x8b41db86110786 0x18644594b71832a 0x2dd453b8b7296eb 0x27f4292826b04fe)))) (q (q (q (w 0x2ddc1db8a3d0fa6 0x2b7432b4b738a4a 0x22e41fc8add81ae 0x1f4c13f870113fa) (w 0x226440d8971147a 0x149c2948b7310ba 0x11a42368195076e 0xfe43238b809707)) (q (w 0x1bf437b87d116da 0x1b7c37187490ee6 0x8b41db83c31706 0x291408a8b449703) (w 0xfdc1fc845908ae 0x1f4c3e889fd0e8e 0x14a42938523076e 0x2c740cf820a9707))) (q (q (w 0x864563867d1206 0xa7c17d8a8504d6 0x2ddc1b28291053a 0x291408881150606) (w 0xdc41a881630286 0xfe422c84570c8e 0xf45b684ff0a02 0x1cac38587d10e2e)) (q (w 0x1b8455587730dee 0x2dcc36f86e30e92 0x58e11683b70c22 0x28f43e98b830dc1) (w 0x2dc45c0816312e2 0x58e11683b70c22 0x14940cfc6191199 0x82c3a48b548417))))))))) (q (q (q (q (q (q (q (q (w 0x8b40b188d511a6 0x4544ca4163876e 0x149430c88e48433 0x2dc61628b5896ab) (w 0x1b845acc23316b1 0x2dc451e8b738fa6 0x58c47688eb16aa 0x9fc5ba4163876e)) (q (w 0xf45228add0a4a 0x11a41fb83f916da 0x1c044fe864f08da 0x28f43e987d71706) (w 0x149c15f83b70c22 0x14945bb81950a52 0x9ac481420b8416 0x9fc45d8a7716eb))) (q (q (w 0x2e162af895c9703 0x1bdc3e886471701 0x8b410586e30e92 0x2dca105c2bf076e) (w 0x82c4768a3d16aa 0x22e2105c2bf076e 0x11a456e8b5584fe 0x149c2948b8308da)) (q (w 0x1c044fe86e107f2 0x8b40ca8a3d0fa6 0x226440d88d312e2 0xafc10588eb10ba) (w 0xedc3088b4902c6 0x1a1435d41639442 0x68406e82a10192 0x95c12c86570492)))) (q (q (q (w 0xeec13588f5058a 0x1c0438686e10772 0x24fc2928b3b0fa6 0x25140ca822d0c32) (w 0x200c42288c711be 0x58e1e18163128e 0x32407f81010a01 0x19f435086b508d2)) (q (w 0x684150829f0d06 0x95c12c86570492 0xef413588f3058a 0x1c34370864f077e) (w 0x2d043e987d70e02 0x8b430c89310a4a 0x24ac46e892d032a 0x23143ff887d1082))) (q (q (w 0x216c0b18939126e 0x14943a441638786 0x18643d7894b0417 0x24ec4a783b7108e) (w 0x2df41fc4685845a 0x273c32783f715bb 0x1eb43db8a330e8e 0x258440788470f5e)) (q (w 0x149430486190c8e 0x18644b04b41832a 0x211c4ef8b409693 0x2d062928b49082a) (w 0xfdc1fc8b7d0c8d 0x1d1c4e789dd0c9e 0x1ebc3d687b71466 0x14945a0819e9693))))) (q (q (q (q (w 0x216c2928b770d6e 0x2b74555419f8d0a 0x1bdc36f86fd0ee6 0x1f4432386e30e56) (w 0x1ade11683b70e92 0x20dc35b82690fb1 0xa0c0ca8847102e 0x1d243e886df0f5a)) (q (w 0x232a35bc22d076e 0x10542ae8aab160a 0x190c2d986b711a2 0x8b41db87490fa2) (w 0x1adc423896e8d6f 0x8b41db86df0f5a 0xb24163899a8d6f 0x67c35b89b695bb))) (q (q (w 0x2d745b5885b0d0a 0x211c0ca8b48833f 0x234c4b883b7082a 0x23ac4b6881b126e) (w 0x58c0cf894512a2 0x47e141811f10b6 0x9620b1c7d10c85 0x1c34429419f858a)) (q (w 0x1d941b282908d0b 0x193c27f46b78e2e 0x29343d648478f6e 0x29362758b78936f) (w 0xefc1de81131311 0xa7c0c882449683 0xe440ae84ec9693 0x2d763ab89cd1472)))) (q (q (q (w 0x10125b9c1690a0d 0x10a62148b7781da 0x2df6444884d1335 0x282c2af8b5d12b1) (w 0x232a5c0c11f0ad6 0x282c468855d16ba 0x1a0a5c0c11f1702 0x30c4504b83877e)) (q (w 0x2a0620e8a80970f 0x218a5c4c27f1142 0x44c18382c706f6 0x115c3238643022a) (w 0x1ca44ee86df08b2 0x21a41168b890e96 0x119c1d8882d0fd6 0x218e46384b11186))) (q (q (w 0x184a5c4c41b13d5 0x20b43f58869135e 0xb1c164841b0762 0x23445c484b10c8e) (w 0x8b446188c710c6 0xecc1da867c90c7 0xd441b7834c935f 0x1b6439e81690a06)) (q (w 0x1494294867f001e 0x44408a8113060e 0x1b84540845908ae 0x250c1d884670962) (w 0x2824492881710b2 0x1d1c3e9805f045a 0x3e3eb864f0fa2 0xd4606189e91501)))))) (q (q (q (q (q (w 0xd44135827f105d 0xa1c123482f832a 0x1d54394869308b2 0x8b40618a810e96) (w 0x20ba4f4c4670762 0xa0c5ab83b108ce 0x9a445b482f845a 0x249441b89e916af)) (q (w 0x20be3238283105e 0x20be4178b3b1285 0x20bc2588a091285 0x15ac431400f801e) (w 0x20de1168b48905f 0x27a623e84791331 0x47c431882f001d 0x291c45d400f9702))) (q (q (w 0x2354116819506a2 0x20be49484670762 0x2d9a431c1951661 0xec4417896f0836) (w 0x227446a8929128e 0x47c007881f10c2 0x291c457400f9702 0x65411682490186)) (q (w 0x1bf45a186de905f 0x47c464822d105e 0x247449d83b112a2 0x153a08fcb81001e) (w 0x47c39d482f8ba6 0x1ce2007c00f1192 0x13fc18a811506de 0x14a4292845908ae)))) (q (q (q (w 0x1d1c32783d50a4e 0x1f443eb805f0dc2 0x2d6c23383b10fa6 0x2d6425888310fde) (w 0x288446d88e111be 0x3c47688bd16d2 0x80c50f400f9702 0x3fc12c8b78823f)) (q (w 0x1db42444739845a 0x1404282835b00b2 0x2d521adc81b1132 0xa7c1ad8b7b0e72) (w 0x193c32b82490542 0x1f4c3eb87010e1a 0x234c5108195045a 0x282c49b435b949a))) (q (q (w 0x249c4b8835b096e 0xd6e00784490c36 0x25b2244c56b1185 0x29408c47398ad6) (w 0x287437781d5052e 0x1ce639c88d28e77 0x1db612381210525 0x293600d80170085)) (q (w 0x1ce2598c15705f5 0xd6e007835b0c36 0x8b415080c5048d 0x2d0e1d786e09677) (w 0x1b825a4c3af07f1 0x1fa25aac3b30a5e 0x22925acc801148e 0x24c25b3c27f04d6))))) (q (q (q (q (w 0x291c4594b698a4a 0xdd427f4b819262 0x2c7459f80e49713 0xc441ea4b3f84b2) (w 0x2f44f94b8b8766 0x27a45c58683076a 0x2b1c2cf8987150a 0x27a418a83dc971b)) (q (w 0x2e3e5638987150a 0x184c3d789e31719 0x80c4cd4b8d8836 0x2e4e29289609723) (w 0x464368869b008d 0x80c10381c50532 0x8740e241fd83fa 0xa641cc817f008e))) (q (q (w 0x27a40b481190a0e 0x1b5c37c8a85143a 0x2e3456389870d2e 0x191c25e84bb03fa) (w 0x1ed437587150c8a 0x1edc32787ad13ba 0x2f441b8b3b13a2 0x1ebc51982490186)) (q (w 0x7f6116841b0c26 0x81e0dc83331499 0xe66218832f080d 0xe6234bc567119d) (w 0x15a44b546f981da 0x2e361d789388f6b 0x7125cac61b001d 0x9a44804b97808e)))) (q (q (q (w 0x21740ca81fd058a 0x218c3e841fd9132 0x103c1d78b7b0c8e 0x21745238937096e) (w 0x280a431c81b1132 0x1f4412c864701a6 0x218c4b64a038e16 0x7f622488d303fa)) (q (w 0x1a0c54289e91715 0x68456389870b3e 0x96412b8b1d01aa 0x12f425d826b1202) (w 0x21745bd86470c8a 0xa8420e881b1132 0x1bf44ee898f053e 0x8b412487050d22))) (q (q (w 0x39a431c1950186 0xed41a849e98156 0x5340b384f90232 0x34c217840482cf) (w 0x261c50e8167020a 0x80c49b84ab0976 0x28f43238645029a 0x21745bd82930522)) (q (w 0x2774389841d1132 0x91c3828a2b0dfa 0x11242b5896d10c6 0x19fa0b3c0c3045a) (w 0x59a431c3b3076a 0x25c40fe88b9032a 0x3c1ad8b9511a6 0x25342db894a82cf))))))) (q (q (q (q (q (q (w 0x59c30d895083fb 0x12dc5a44167801e 0x1a06294868086b7 0x2dee5428b8b0cfd) (w 0x2e2e47285b711cd 0x23aa5cac52511c9 0x3e00781670c36 0x59e5638b7b130d)) (q (w 0x59c5bdc4bb1711 0x2b045ab88fe9713 0x8b415182470186 0x1f145118701058a) (w 0xa5a5abc47b14ce 0x1bb4297811903aa 0x1a8434186df0d9a 0x62c05e83cb150a))) (q (q (w 0x195c59d824706c6 0x1c54533862f106e 0x1ebc3d68a111466 0x25225ccc22d0546) (w 0x107c2b288af0df2 0x253c5cc861312fa 0x2124403888511ee 0xb241e1844916ae)) (q (w 0x299a4bec2c7058a 0x2a2e23d841b1516 0x25f64be88c911a2 0x2e6643288291711) (w 0x2e6e420887d1711 0x1f145cec7010f75 0x11ec5d0ca67173f 0x63c0cb8b889747)))) (q (q (q (w 0x291c4624ba593ba 0x30c4508ba5081e 0x195c59d8247017a 0x21a416382c9045a) (w 0x193c5d1882d0fd6 0x1efc3e4805f0e02 0xa8c23d8a670f8a 0x13144e58a42974b)) (q (w 0x13162628a1a9397 0xb144be8ba51695 0x2f45c4497d801e 0x91c42c88950316) (w 0x2b0432b8b3b106e 0x288c380822d0546 0x1f2432787bf13ba 0x299c3e2805f142a))) (q (q (w 0x2f41eb4a1b88f6 0x2f408c4b89876a 0x2e961168b3b048e 0x22545d3c987143a) (w 0xa8c50d841b10b2 0x299c3e287010892 0x2b044684ba988f6 0x299c3e28a231752)) (q (w 0x2ea625d84bd08f6 0x2d5407688350d05 0x10cc0ea8a03080a 0x1b4c5cc8b9b0de6) (w 0x2e940c580c30da2 0x195c59d8837048e 0x28f43808449045a 0x12f425586450406))))) (q (q (q (q (w 0x3b602f8b890c8e 0x92a5aac43316ed 0x5f44314b99818a 0x464062824b07ae) (w 0x20b435189870da6 0x28545c480ed10d2 0x1c0402f8a110892 0xa4c3e4864f0f8a)) (q (w 0x8b438982910406 0x12ec25e86450546 0x299c3df89dd0c8e 0x16040ea40ed88f6) (w 0xf1c36986e10de6 0x20dc1238ba50316 0x80c380822d0cae 0x28563e284490546))) (q (q (w 0x2854434882d174d 0x12f425d8ba901da 0xa4432286470406 0x1c0438989dd0526) (w 0x11ec53387c50f7e 0x3b6224822d0546 0x1c043898ba50525 0x285611687c50f7e)) (q (w 0x20dc0f289d50df9 0x120c2428a8513ab 0x1b4c50a8a670c5e 0x8b415186a3158e) (w 0x2e943668a84942b 0x20dc53382930906 0x1c0450887151676 0xe045cdc7d30fa2)))) (q (q (q (w 0x285611682a3142a 0x64408c80bd0495 0x6142c081d500aa 0x1b8438982930522) (w 0x8b43e287bf0e02 0x21242248a1480ab 0x28564648885100e 0xa445d2cb9d0e2d)) (q (w 0x2e9e11682a30406 0xa8c5d38b9b0c89 0x28544428807045a 0xa4a50ac8c90892) (w 0x8b4151814d174a 0x2e965ce87d29737 0x28545cd8bab8c8e 0x3c4be80ed1192))) (q (q (w 0x25f60a2850081db 0x3b44a98ba311a9 0x5a428240ed801e 0x1b5c25d8a1586ea) (w 0x1ddc36986cd0d46 0x1c1c41b46d78fa6 0x10a44c389251332 0xb1c16484ab0976)) (q (w 0x1b6450a89869737 0xa5a36cc7d30eee 0x1b644cc81e514e2 0xb2411686d71736) (w 0x2e5a50ac717058e 0x79c0d787030dd6 0x345218191106e 0x1b9435886a30d0e)))))) (q (q (q (q (q (w 0x46436886d30d36 0xb1c16282c9015e 0x2400683c08323 0x1a9434386f503aa) (w 0x1a7c0c8829703ca 0xb2411684f50c86 0xa8c3178b23058e 0x1f4c38b8a6708fe)) (q (w 0x6462b588fe801b 0x2c8c162800d142a 0x299c23f82a30c5e 0x6be2d28998801b) (w 0x299c23f8b9b0db2 0xb1c59182a30c5e 0x64616281910592 0x1a1c05286d30231))) (q (q (w 0x79e1168837048e 0x79c37e85330dbd 0xf06164822d0546 0x7540c28a170f75) (w 0xa5c0f286a50dea 0x13d4321869f0782 0x1124116800d0322 0x18bc59182c70592)) (q (w 0x1c5c533847f0546 0x15ac40b400d8fa6 0xf062b588588323 0x24d2006c191001a) (w 0xfe2006c00d0ad6 0x273c08c83bb0156 0x20dc0f286fd052e 0x8b436b86d91332)))) (q (q (q (w 0x12dc38b82c70592 0x20dc0c589948323 0x293c4ac46d78cae 0x11c10e8a43038a) (w 0x1bac34c86fb130e 0x1eec2d287031332 0x64420a880d032a 0xb1c16484490506)) (q (w 0x11fc151862f1646 0x2a642d984b714ce 0x105457440478fa6 0xf401c88590323) (w 0x274420a8706843b 0x12dc10e8047102e 0x15ac45b4047845a 0x190a006c047001a))) (q (q (w 0x1bd425d81d50d3e 0x26643528297130e 0x195c41b81e70316 0xb1c164822d0546) (w 0x1c5c533847f1646 0x18944b040478fa6 0x261c4cc859b043b 0x1a6616382c90976)) (q (w 0x1a64321869f0439 0x2c8c16382c90c26 0xa8c3178a6708fe 0x11c34987b90fa6) (w 0x28e44ac421d8892 0x16944cc89871486 0x13d43ec86430b66 0x3f423f862f0842))))) (q (q (q (q (w 0x2c8c16382c9043a 0x343e982a314ce 0x190c2bb81d4843b 0x1a9414b84f90dea) (w 0x28ac41b81e70212 0x184c3d787b71466 0x1401b88590842 0x1124116821d0072)) (q (w 0x18bc59182c70592 0x1c5c533847f0546 0x41a10ec00d0fa6 0x274421087051456) (w 0x9c01288170d66 0x36116800d043a 0x3210ec56b1129 0x365cf821d173a))) (q (q (w 0x75442085771531 0x20f414b86ed15a2 0x79c0c58a85016e 0x195c41b8247008e) (w 0xb1c164822d13a2 0x18bc59187d30e2e 0x299c23f84650546 0x2d5448c40478f8a)) (q (w 0x1ffa34cc8f11152 0x2e02375c7e7148e 0x1bac4cc859b0c4a 0xb2425d84b7130e) (w 0x291c48c46eb858e 0x18bc59181ae8df7 0x27fc533847f0546 0xb1c16486eb0db2)))) (q (q (q (w 0x11fc151862f1646 0x20a20d7c7c514ce 0x6be0d786d984fe 0xa5c08c89e9164d) (w 0x1b4c360899903ca 0x13e43518987146e 0xb2411684bb096e 0x23ea360c2c7058a)) (q (w 0xb2434f826b0c4a 0x1bae32182c7058a 0x9c01286b3020d 0x112436086ea8e0f) (w 0x11fc151862f1646 0x2102375c70714ce 0x2dc27c8ad107fa 0xdc41e81070212))) (q (q (w 0x6bc375803d0072 0x1bf438289cf1456 0x1f4c5338465008e 0x11e22487170f8a) (w 0x14120d7c57b03a9 0x2dec1ba847f168e 0x14bc2c1457b8976 0x266439d83430b32)) (q (w 0x19042cf89870d06 0xb2411682a30976 0x2e740234343858e 0x11c1358870808f) (w 0x11e0068a21058a 0x65412580b707cd 0x1cee2e189588dd7 0x92a406c2270c0d)))))))) (q (q (q (q (q (q (q (w 0x15ec4c349e9832a 0x11c007457b9332 0x9a4450404781da 0xa5c0c781d493ff) (w 0x1b4c376869f0232 0x1b043438a850c86 0x91c23f81eb0172 0x299c591862f0cae)) (q (w 0x28cc38a89dd1456 0x1ebc3d687b71422 0xa8c4ff84210c26 0x21a416382c9045a) (w 0xb1445f882d0fd6 0x234250ac4490d83 0x22fc50a8a1784d6 0x11e00782c5008e))) (q (q (w 0x191c23f84bd03cd 0x27745338b230526 0x1eb45088a330e2a 0x285611682a30f5e) (w 0x32237dc6fb1151 0x8b44ea4a4796fe 0x1c540f3829293ab 0x19143e987d10e02)) (q (w 0x27544cc8987174e 0xa8c533862f08fe 0x293e25d84bd045a 0xa4432280b9023d) (w 0x1c4c4ee82470526 0x293c3e287bf0e02 0x12ec25e822d0546 0x2c8c4c18b1694e3)))) (q (q (q (w 0x191c37d8a7115d3 0x11241168ba5147a 0x1bee41e88790ff6 0x22a4219c4331405) (w 0x293c53889191422 0x1fec224822d096e 0x79a593c83d10f2 0x299c149814908fe)) (q (w 0x1c34508871504b2 0x191c3e987d10e02 0x112411682a3164e 0x1db2593c8790ff6) (w 0x1f143df87010e26 0x1bec5af476d9646 0x293c30988588df7 0x285653384f5142a))) (q (q (w 0x28dc3ff84290fcd 0x13d427c8a150fff 0x299c15184ab096e 0x14161cd8504946f) (w 0x112410e8a371755 0x24c57c8894946f 0x1ac40038a71012a 0x39c0ea85810dc2)) (q (w 0x1ae435f86f30192 0x12f408c86d10da6 0x191c0c580a50406 0xa4c1488a3d0c8a) (w 0x274432b8837048e 0x1b1c380871313ba 0x94451b87c50f7e 0x39e224822d0546))))) (q (q (q (q (w 0x205c4fbc9f70fe5 0x28565338a1509ea 0x164447f84210a09 0x50406481d504b2) (w 0x1bd403a80770292 0x2940f387410d72 0x266435086a50316 0x195c12382930522)) (q (w 0x1c3438a864f13a2 0x1f4c3e887d70e02 0x275410e8a150c8e 0xa8c533862f08fe) (w 0x184a50ac449045a 0x29c444a8a378842 0x160437086b1000e 0x1ae437980c903aa))) (q (q (w 0x12f408c86d10da6 0x191c0c580a50406 0xa4c1488a3d0c8a 0x274432b8837048e) (w 0x1c04511871313ba 0x39c50a87c50f7e 0x1e224822d0546 0x39e11682a30ed9)) (q (w 0xa4c08486c70e2d 0x1b4c21481191052 0xc01c80371082 0x39c1168a4f0d0e) (w 0xa8c31789d508fe 0x13d425b84bd0956 0x4222c0ca6709f2 0x219405b80d3146a)))) (q (q (q (w 0x21f42148ad1137a 0xa8c3ff85810126 0x12dc2558465045a 0x10a653384f909ea) (w 0x46438587150525 0xe441a86d304b2 0x8b452786870006 0x2754533847f01ce)) (q (w 0x13e625e82a30c5e 0x29144e8868f0fe5 0x280c05b89a28b03 0x21c443e842715a2) (w 0x12dc214858109f2 0x1194308822d0546 0x1644282442994ce 0x1d403b814103aa))) (q (q (w 0x1a940f387410dea 0xf9c2068b6d1332 0xa4c148818b016e 0x193c4e88657048e) (w 0x1f443eb87010e2a 0x275421486470fa6 0x299c317846508fe 0x506073822d0546)) (q (w 0x11240738007173e 0x643d044f98df6 0x19140f58b908a0b 0x1c544ee86570522) (w 0x8b43d787ad1466 0x184c50588d08b03 0x18bc23f84f50b02 0x1fac43482a314ce)))))) (q (q (q (q (q (w 0x12ec25e80e7105a 0x47a347c4b7118a 0xa4c1488645014a 0x1c0438989dd048e) (w 0x12ec34787c50f7e 0x21a411682a3097a 0x752347c0e7105a 0x46454a86b180ea)) (q (w 0x1a9434386f50da6 0x7840be80a508fe 0x91c53382930522 0x1c0450887150cae) (w 0x1a3c32387d30fa2 0x21a411682a301ce 0x643b3468f8fd6 0x13e434788c28d73))) (q (q (w 0x3b4224800f008e 0x121c343876a808f 0x15ac135894e890f 0x1c5a27cc2c511ee) (w 0x4b414982470e02 0xd8c4ea8487024a 0x8b41518a670c5e 0x2e9c0a68a1e825b)) (q (w 0x191c1c08121014a 0x277412382930c8a 0x1f143df87010e26 0x212411682a3025a) (w 0x232427c8885100e 0x3b4224800f008e 0x4b60a581e6808f 0x1a3e0a781450211)))) (q (q (q (w 0x15ac4b78b6f1251 0x11e076804711aa 0x2ae0a480ab0231 0x2f41bd83071311) (w 0x190c22b86e10316 0x12c41d88657048e 0x2254380872913ba 0x1efc4a1881710b2)) (q (w 0x286c533841b0f8a 0xb2411682a308f6 0x2e82076cb5f058e 0x298c32346f388d6) (w 0x1efc51189dd1582 0x1bee23d8a670f8a 0x12c45338a490c8d 0x1bcc3fb476b88d6))) (q (q (w 0x2b1c0938ab08de7 0x299c2358b34824f 0x1bcc3dd86930f96 0x293c32346f3858a) (w 0x1bf434989dd0f96 0x200c42288810f76 0x3c37980e70ed6 0x113432346f3808e)) (q (w 0x1eb438a89dd0526 0x1134533476d8f5e 0x27743e582930c8e 0x1eec37e86930e26) (w 0xa8c379893b09f2 0x1136023822d001e 0x2324309842113fd 0x22fc5118a1709f3))))) (q (q (q (q (w 0x1dac53382c50f8a 0x113446488c708d6 0x2c2a226c047001e 0x105449c46f388f6) (w 0x235441d8ba08fff 0x11e0078047089a 0x11364c385a31331 0x20c43f782c9058e)) (q (w 0x28e4471480790da 0x168c4cc89870b9e 0x16cc43688310fde 0x191432388dd097a) (w 0xa941538807147a 0x193c318862d16f6 0x1eb43db8a1113ba 0x11ec560841b0f5e))) (q (q (w 0x1894472480791c2 0x268e13f88a29077 0x1fbc22685cb1075 0x12ec25e886d1062) (w 0x68c0b3444d91c2 0x96442980d50342 0x19143e9805f0e1a 0x9ac46b8233089a)) (q (w 0x20c43f784bd0976 0xa943168b7110da 0x107423d8631054e 0x22f440388e91346) (w 0x643ca444d91c2 0x20ee43780170036 0x3fc0d089af07ad 0x235c119825910a6)))) (q (q (q (w 0x13fc1ae8a8504d6 0x17c386864f0a02 0x113432387d30fae 0xa9415389a3083a) (w 0x20c43f786310c5a 0x23a45b8847b10da 0x113647088bd100e 0x235c119842f1405)) (q (w 0x277451e88dd04d6 0x2dc422687bf1422 0x1136470880711d2 0x237c47084b116b5) (w 0x140c20e8168900f 0x15e41a6836f09fe 0x1b8439e86dd060e 0x44c14580590d0e))) (q (q (w 0x115c0f68357054e 0x193c3d9863108b2 0x1f443eb8a110e8e 0x15ac47488070fa6) (w 0x113446f84b10762 0x238445e828308f6 0x18ba1b7c86d0fde 0xd744cd444d8b4a)) (q (w 0x18b427f8b7b054a 0x191c16382c90c62 0x201e0238b6a8f67 0x23720cfc233033d) (w 0x23845ad84b71416 0x23b41b788db100e 0x26924dec047001e 0x2dc413588d70466))))))) (q (q (w 0x268e4d18a0b11ba 0x275616482c7130d 0xa9431781e50521 0x1f4c38689a293ff) (w 0xdbc46d8807137a 0x3e023800f11da 0x25b2023c39716e5 0x1894466436f8c36)) (w 0x42c3638776872f 0x26404a80930a0e 0x217 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,2765590527364491574951801231975194818091753500),(6,22655773360208495122355509474575442647672116650025),(7,9445877003202025816123),(11,927837191354343568),(12,927837191689978000),(13,927848737300267152),(16,1080970574069645424),(26,106663500726279),(31,106663500726409),(32,873787398286360708),(33,873790147803627652),(34,896322989347455108),(35,263423979375920752346121010714476946373733714896142340),(36,17717067785),(38,92369178460297),(42,285125271009965355445950671389475085785968985680191518),(44,15089778950057228369924),(45,16711917713),(46,9187532510326904512532),(47,3449173),(61,14942214005766452543494),(65,873787398823231620),(66,873794545850138756),(67,932351786366419076),(71,113261375897733),(85,1270064574820999191),(99,10182836931263069331474),(100,10182981046451145187346),(104,810733705035423890),(113,10256632915856673923090),(114,10256777031044749778962),(115,4612122901680063160349),(118,41210489959550952788067342632815599657),(123,819742003801809042),(124,963870386017198226),(125,1004420376862843026),(133,3579082729845560606737),(143,18444864051511679574889418418651529222),(147,193132549993065121168972972038),(150,3434437274854751401975716602293882419102744580),(152,130869614444426742494085140),(160,517270574261662990101168757847144454856745),(173,1153024870512320663),(177,228706942304350),(179,254426609642326730393683722865885989214686525366779908),(180,1297054836638056472),(181,1297089471455674396),(187,1008894837821505688),(195,128451984121095870547787811),(200,4464548966684451979286),(204,98967322140834),(205,98967590576290),(207,1396185707433091094),(212,2089281327771555914135819929124868),(213,10846928735012546469922),(214,10847144907794660253730),(215,90068995397379597028122658),(219,1071983718196175011),(222,1035927981531652258),(227,116560783286356),(243,3434437274854690552269211737211030718858264580),(254,8855491120847215517792),(259,4685768992811240399326955795775620),(261,229255355711538),(264,927846537807249552),(268,123875410563966681466545386598760192196612),(270,16643334161),(272,9445881516149381128361),(298,693273020692381948494886412308),(306,128657424261157),(326,37726237701609613682603340368872850858710633857028),(347,1724210337328127398455371941068804),(350,1139522868595523716),(371,14967087249),(388,128451984265228652957433923),(390,14228742341),(395,1459212463857246274),(398,116561924366530),(402,1468220762757849154),(403,1468229558850871362),(410,1035945575865442498),(417,1220066765174617848898988184247719927707587507601502021284705949761540),(424,240188176051530726641930371097),(429,103367843486943064869216278),(434,470968576149796767899684002923542193684484),(439,136354139701368),(442,210015244394575),(448,210015244378174),(449,130857387565263),(459,120407798399016),(460,127008022667414),(461,1513271052884099148),(470,1080987069898670284),(480,16643334151),(495,14832844945),(496,1153024870512328767),(505,93694961127440391927644198),(532,4237480544351543214908774648877350550518538281),(537,1030041376250496471643441258546),(542,13909259411126936551492),(550,208915598377005),(560,141304358772881),(579,1947341606001797778061369811271684),(580,116559507824724),(593,3547447),(594,1135030266031153285),(596,841827035254928540274344009751),(610,115465033918149040544563279),(623,103367622112502831380881433),(627,1144037465621479638),(629,1720444882952609847),(636,13872960450362703028264),(642,614080526323379183558149144696),(649,1544768760739938326),(684,139649252049017),(701,2341916595716227675152216090423849792861348126395499331588),(704,282116493928903312972583214835650239546785422632861700),(719,14610172612439680614406),(746,1153061709252796561),(775,237501088940082),(795,14832246886),(797,3481963),(807,3514721),(811,1387141674538803236),(812,421967250557172199599835663569578553819140),(829,1535760461839351828),(830,14351864145614343290884),(831,14499438098204019703812),(832,1769969080590188548),(833,14647012050793696116740),(834,1896049531943313446),(835,14794631044877875544068),(836,15089787958356128956422),(837,229256563884124),(838,12544200349672563974212),(839,10330573032681254363144),(840,3514709),(841,3547445),(842,1148557009374814329),(843,131952670613544),(844,75263823580189798806503448),(845,3252489),(846,113950704317126410224246876),(847,4237314471934653280185028529401894961879760900),(848,14610163604140780027908),(849,14794640053176776130566),(850,14942204997467551956996),(851,127243058301481241373081635),(852,972891882010255513),(853,8456454202),(854,3481969),(855,126034132481866612198375459),(856,10994736873683535806495),(857,1677910021),(859,38365611197765780921311502653806152128594427559940),(860,510089935508051612032952303656),(862,2318615),(863,3252503),(864,27916364087024480499585909728808968232),(868,28254609529),(869,3547417),(870,3186971),(871,17114570897),(874,233103042428978),(875,3434418217380607984984112947094243016936833028),(876,16710303751),(879,227055728476210),(880,231453774987314),(881,235302065684530),(882,3252519),(885,762637563089825793494531588137),(886,3186987),(887,3219755),(889,981901275388715101),(891,3514711),(892,127008022913177),(893,5030577361950749586617575282270261),(895,208915598811196),(896,3449141),(899,153937533673477),(900,9372085522760086438046),(902,3449143),(904,1040411236905123949),(905,3383611),(906,3416379),(910,3547451),(912,3187007),(913,193137688850243785514731831302),(915,106663500726277),(916,3383643),(917,3514715),(919,3252549),(920,3187015),(922,141302344851568),(923,3219787),(924,138555109474428),(925,9150620958301275152491),(931,3416411),(932,229254751731762),(934,1582161660512826952449269436645382),(935,563016481123270716),(936,1720444884228071518),(937,14832246870),(939,127008492937429),(941,11275477095),(942,106663500726289),(944,981891382267494490),(945,873800593164091450),(947,873790697559441448),(949,38388006895682099480059957),(950,933445176447453751115191377970),(952,1035934577795940454),(956,16980582616),(957,873787398353469464),(959,3416421),(960,3449189),(961,1544767661094092820),(963,3449191),(965,3383659),(966,3416427),(968,1153054011597381808),(970,873797294629208116),(971,2271904730338006148787891343589382),(973,140204713124056),(974,1053948976305422442),(975,1144020968852832382),(976,1116999371088609400),(977,1008912980031717472),(978,1135013769598091388),(979,873798394140835894),(980,954869784503271508),(981,963876983758012502),(984,1153054010724966576),(985,285881050824717964453197402117884972673210799628533764),(986,139654083887145),(989,1387177408666705961),(990,8781690617263169880196),(992,1076469725167599760),(993,563012079788138537),(998,121510263562434),(999,9150593984536293089332),(1004,1117015867252736089),(1006,67707889552622769098694749),(1010,1544764912113598486),(1019,136354072313897),(1023,9371909829042063024217),(1026,8043600154838470156311),(1030,1153054011597389997),(1032,8634112177563251892320),(1034,131957099831405),(1038,115461271264294843655635003),(1043,1144042956669296749),(1045,8634085152667758051421),(1047,132506923622598),(1049,7969961820425911681156),(1051,1387141124380270633),(1053,927840490963058740),(1055,1053942376752324662),(1057,103366625961301252495564825),(1059,13909281932424078098512),(1061,122610043707528),(1063,9150593986731625611357),(1065,1396149973305188390),(1067,1139547060199948383),(1069,1144037465285902431),(1071,8265123247402617921620),(1073,14499523693536048365572),(1089,981897980142665818),(1209,1117015867253227609),(1210,3121505),(1211,136355549855864),(1212,16644964582),(1213,1720444884026318895),(1214,106389051217826615440957471),(1215,131956428709984),(1216,127008022913193),(1217,3121461),(1218,207266331369564),(1219,14462598659850004201478),(1220,1582191371073917402547305542893572),(1221,127008492945623),(1222,1720444884026351671),(1223,3383607),(1224,3088695),(1225,12629004730223369785420599748915675140),(1226,1541626551262151142884897198227460),(1227,1085497266528452719),(1228,14499483139698522718212),(1229,1582216129875072045039775274549252),(1230,118210788794518),(1231,2810197),(1232,131956832206944),(1234,11437373172956055093273),(1235,3481957),(1236,8264952076524132671509),(1237,11275477105),(1238,3088693),(1239,14351949740946371952644),(1240,1630363545428901930),(1241,13208440772759499882534),(1242,1630371791967707210),(1243,13909268418326325510214),(1244,1630365194897940522),(1245,2711877),(1247,1387177408666705956),(1248,15503909030),(1249,136905372737752),(1250,9445881516150924902576),(1251,118211795796118),(1252,1531273906991308805),(1253,38387195198408261932539974),(1254,127008023158934),(1255,3383639),(1256,169328347856901),(1257,8043744285420178628660),(1258,118479416146543790858043398),(1259,232760535926521445027263594516),(1260,140754200305877),(1261,1711436584387829820),(1262,3383679),(1263,3137913),(1264,207266465562686),(1265,3416405),(1266,16712081624),(1267,2793781),(1268,11363464594523139940372),(1269,25703686232),(1270,38388006954229444257472567),(1271,27918278744),(1272,1396149973305188374),(1273,4464526445387646124052),(1274,115461861591644696692645982),(1275,819721658540924933),(1276,15503507567),(1277,20871848024),(1278,3449175),(1279,114859537981652103437107245),(1280,1148541614467752086),(1281,125736255201705019729961010),(1282,1720444883154198590),(1283,103064394506397596007194649),(1284,17181909207),(1285,140754200223957),(1286,16711950552),(1287,16711950551),(1288,3416445),(1289,3121529),(1292,242664660703714292890232872985),(1294,3219739),(1296,17181909081),(1297,3449209),(1298,120960776315085),(1299,102265856663610),(1300,1040453574210543766),(1301,3514649),(1302,94905288805022433649508378),(1303,9335137999109827461252),(1304,1013430327178879126),(1305,3416373),(1307,206716306989081),(1308,15973802199),(1309,12765583798754507153434),(1310,1720444883154165822),(1311,3121493),(1312,9445872508950126633136),(1313,1720444883556876367),(1315,1703910586891928834940339568640004),(1316,3137917),(1317,210564866211932),(1318,62266099929281262238433412),(1320,188574767890526),(1321,14093884482798926389303),(1322,140203907670182),(1323,130857387212871),(1324,130857387474983),(1325,1153054011597389999),(1326,77379554481080116186841295),(1327,15973802191),(1328,9445746397715199426713),(1330,2842965),(1331,1711436584052023349),(1332,9445818460257039810735),(1333,119858042708058),(1334,71637488901824698408632452),(1335,136353871880305),(1336,95044101529061743415562655899571990883477035721736196),(1337,11363577188362316300313),(1338,16107315321),(1339,103366625961301253300871193),(1340,208915598762076),(1341,1153018272368025661),(1342,3088727),(1343,123709621936214),(1344,102762273749971679968665625),(1345,102762089264517644076621849),(1346,14315015698961427202052),(1347,1040435979809530006),(1348,28253823064),(1349,4612231007314318417973),(1350,11437742513755231928342),(1351,11363464594523139842073),(1352,7343049350197241128486661276581930),(1353,11437373169107428753433),(1354,208915598762044),(1355,117571246064808974679588868),(1356,1720444884026662999),(1357,92368708509809),(1358,16644964497),(1359,141304224555153),(1360,14765695109),(1361,127006882062499),(1362,12544200349672563974164),(1363,11363577184513824202777),(1364,208919893876828),(1365,29622150964808873643917362),(1366,232760535926521445027263594564),(1367,15705358435),(1369,209465488818270),(1370,3137847),(1371,1724912745834758182),(1372,11363577184513824161817),(1373,136904701567121),(1374,126453568970865),(1375,136903627251825),(1376,206716306989141),(1377,1139547611097579665),(1378,4686036005156035477596),(1379,14351918195407746891782),(1380,11275477113),(1381,4612100382582012002345),(1382,12282109992),(1383,103366625974812602274340889),(1384,1121517267924459668),(1385,102266795630643),(1386,14497259653),(1387,140204444623064),(1388,140202363011130),(1389,117659019452502),(1390,21103076649220553042591711637287256068),(1391,12544222869869724082244),(1392,9335065932720770252932),(1393,9335047913924214259844),(1394,1720444882482815007),(1395,15495828025202067570717),(1396,4612122896731656658969),(1397,126458065264724),(1398,127008492937366),(1399,1153054011731746992),(1400,132507124900016),(1401,981901272838471763),(1402,1080980467190964308),(1403,1040455223410819268),(1405,1720444883825385566),(1406,139654621102206),(1407,229255087276082),(1408,7822104082230603603991),(1409,1711436585126076507),(1410,15973802055),(1411,15503056967),(1412,232759326963731764562383650841),(1414,1711436585461702716),(1415,229256563925052),(1416,12617996334815991488582),(1417,12618144953603694714950),(1418,11363613217159335264285),(1419,11363757328498918924313),(1420,1720444883153960991),(1421,1720444883153903647),(1422,1396176911071592495),(1423,12544200349672429731917),(1424,1711436584051974173),(1425,1711436584387518493),(1426,8892398125842777112708),(1427,22747061451141966946709132140532065209909384650780),(1428,77380144799411771899748512),(1429,963886874597425235),(1430,98967321780276),(1431,12544222867670566584397),(1432,9445737372922416595103),(1433,131955623403604),(1435,131956832108628),(1436,4686017990756787748951),(1437,1387155418434150429),(1438,1878054926186668085),(1439,3456766605433942619773933980811573315894378502),(1440,15121652085187000624538223610226065412),(1441,1896069325031907378),(1442,30830375731575960096620548),(1443,188180185373013794954013704196),(1444,12617996333166656921622),(1445,136904230830134),(1446,210563054059570),(1447,38387010757986372278476850),(1448,1121519458490966101),(1449,136900472389672),(1450,1121518367435841689),(1451,614056647492444295150977900597),(1452,1153058402730688536),(1454,9371986444118308610261),(1456,17181909145),(1457,140202094854230),(1458,126455112474726),(1459,16710549528),(1460,128657222557782),(1461,136351522816052),(1462,1585320401457315857),(1463,17181909205),(1466,139654687866934),(1467,999917878961954969),(1468,138555176222774),(1469,115465402853035462873514063),(1470,4665206772184756009858194104090628),(1473,119989245278008415965200388),(1474,139653412798505),(1475,6198790602642570936341),(1476,12544200349672429494291),(1477,8855491096657959706676),(1478,1144031961552691283),(1479,31057991499217333532818073915550196949525066727428),(1481,136355146301539),(1482,128654940856372),(1484,93090424327064095132254237),(1487,1715940181464752169),(1488,563000534916046889),(1492,2765590519887584098661649852823232517054513179)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474192,get4 s2474192 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474192 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1e11682a1151d 0x2c52403c6810e91 0x193c5b649a38542 0x53408f49bd8f6e) (w 0x91c1498291017a 0x15ac464411f845a 0x268e11689a2829b 0x3424dec9bd0c25)) (q (w 0x1b72059c1330166 0x1542068c1690d46 0x19bc34b41338376 0x234a50ac00f0ad6) (w 0x285650a8a178ad6 0x295a50dc3310a9d 0x44422c4a1f833a 0x29162b28948946b))) (q (q (w 0x293e4b3856911a1 0x228252bc2c51349 0x11b451a4a638ad6 0x3c3378a4e946b) (w 0x1a50aca1512da 0x3407383c3001a 0x2d5c00640078786 0x11fc2c0400d81da)) (q (w 0x1ebc5088a670c5e 0x1a12076c0e70546 0x22fc46587c50a92 0x22845bb875714ce) (w 0x184c51b840d09ea 0x231425584bd01da 0x28f432286470702 0x1fac43484490d82)))) (q (q (q (w 0x3b654588c3105a 0x1f1445f8a2309f1 0x11ac2588a6709d6 0x28542b580ed118e) (w 0x26fc29e862e81db 0x1f4c3e887011422 0x3b650a82a301da 0x53227ac2031751)) (q (w 0x213c5d040ed81da 0x1e4a788d1000e 0xa4432284f50c8d 0x1efc38989dd0526) (w 0x249437d847b14ce 0xa8c1168007001a 0x2854076894f11a2 0x1b1c41b8998800f))) (q (q (w 0x3b6217898a801b 0xfda0a6c8630e91 0x15a44b444f5875e 0x3c335867509f3) (w 0x19ac4694581800e 0x1606003800f0b02 0x13ac342c26b11f9 0x160400786750f86)) (q (w 0xee436b46c1800e 0x1d242c888551266 0xa5c37681af03aa 0x10345b681e7150a) (w 0xb2416383e715a2 0x2dc05c846508fe 0x299c0a0862f0316 0x26fc4e88247106e))))) (q (q (q (q (w 0x1c0450887150c9e 0x1b043e987d10fae 0x1604151822d15d2 0x1124003800f0cea) (w 0x1b0615186fe8283 0x1b5e14b818b03a9 0x1baa37dc4eb16cd 0x167411688b5087e)) (q (w 0x2844533862f08ca 0x1bec3e987d10e02 0x19d42c082a30282 0x1a120a0c007001e) (w 0x25043b5843f858a 0x50400786750f86 0x29c20a0c0070b02 0x21544098891087e))) (q (q (w 0x10fe1168ae90962 0x2e605c818b0685 0x168438186ad0be9 0x275456e800d0436) (w 0x19d43e1843e801b 0x9c014824a887f 0x1bae1628b668d0b 0x29407286bd0155)) (q (w 0x1c4c12382590526 0x1f143df87010e1a 0x1bac5b3842901ce 0x12c4151822d087e) (w 0x3c0a084b7097a 0xfda055c0070b02 0x4b436b40e58772 0x1f443808715137e)))) (q (q (q (w 0x16fc37a86430fa6 0x16442d08add0d4a 0x1fec43c883d1246 0x18bc23f847b08d6) (w 0x2ba416382a314ce 0x2bd2096cb9f045a 0x506533862f08f6 0x4b6162812d16cd)) (q (w 0x13dc3fd800d1245 0x190425d847f08f6 0x2e2006c22d15d2 0x1a144df8247106e) (w 0x1efc380863b0e26 0x3453387c50f8e 0x8b457484b10546 0x30c20e810a801b))) (q (q (w 0x91a05cc87908f6 0x30c533810b9306 0x3441e842988f6 0x36151822d0172) (w 0x24ca21fc47b0d31 0x13de47e88b516aa 0x11c0c283c70dc1 0x193c3e3863b0686)) (q (w 0x1f1438086850f92 0xa5c16386a30dba 0x287425880bd0232 0xb2406284bb13aa) (w 0x299c3df87130546 0xc041ea4047845a 0x218c34184fb0dc2 0x168410d81cb0bea)))))) (q (q (q (q (q (w 0x31408c8297008e 0x167c50e89e9017a 0x12ec16382c913aa 0x1f1c356805f0c82) (w 0x1c0434287bf0e26 0x8b41518a670f8a 0x12ac25884b709ee 0x2d5443e4047858a)) (q (w 0x21020e5c86510e2 0x11c414883516aa 0x3421f86990396 0x19d409684ab096e) (w 0x1bd4358400d858a 0x11fc2c886a503ce 0xa4c14889230316 0x26fc41b8a670c5e))) (q (q (w 0x284438a868514e6 0xa8c3e987d10e02 0x11e05c822d15d2 0x1dac3fd883d14e1) (w 0x10a405c822d15d2 0xa8c11680470c8e 0x28440a040478ed6 0x2e615186470fa2)) (q (w 0x246c34c80e7164d 0x2e425b84ab0ed6 0x62c5cc40e7808e 0x1541da88630232) (w 0x1a8c4c386f50da6 0x1f14380868500f6 0x1c4c14882030526 0x20d202ac22d0f7e)))) (q (q (q (w 0x20a4420825d16aa 0x72a096c0390076 0x154432887d0866 0x1c344ee8645025a) (w 0x299c3e287bf1422 0x12ec25b80e708f6 0x11c05c84ab097a 0x19d43b582a3045a)) (q (w 0x1c00780ab001a 0x2c3c3e8400d8b02 0x1c1628b52808f 0xa8c0234055801a) (w 0x19142db8396808f 0x11e3b588c7008e 0x1540238675119d 0x342c08007001e))) (q (q (w 0x11e0c281ae801b 0x254446487c31299 0x3400780070cd6 0x1e00780070cea) (w 0xfaa006c42507c5 0x14bc3414055816e 0x2e634d86a08157 0x15ac4b786750f69)) (q (w 0x1e007800711aa 0x15a445e40e796d6 0x38e07183f8825b 0x239a0a0c55b11c5) (w 0x25d4316418b825a 0x17c2548b48835f 0x168431741cb93fa 0x62a101c2a503cf))))) (q (q (q (q (w 0xa9c318418b800e 0x19d40c5421b8902 0x262a007c00f01ce 0x30c1ec40e78856) (w 0x15a42b589668317 0xd0e1db820a8603 0xe5e11682a11731 0xfea1e3c0590e89)) (q (w 0xf9a214c03d0072 0x28428f4433892e 0xb9c290443f813a 0xb9e21f809d0142) (w 0x1b8221fc1350a41 0x134c52644a98a4a 0x1a5c46844f789ae 0x110430a43018602))) (q (q (w 0x3c2c0c67709f7 0x1a0436f45a18602 0x19ae24583e68beb 0x230a2fac5f5130d) (w 0x19a430a4685875e 0x1a6634886e28d2f 0x1ab63df872908ad 0xebc05e83cf01c5)) (q (w 0x1ac62328a6681c7 0x1af614885770c89 0x1af2296c52d0dc1 0x41a35ec7170fa6) (w 0x7840ea46d78186 0x10445a441e182fa 0x184c4d682468dd7 0x180a37dc41f0186)))) (q (q (q (w 0xec422c46ff844e 0x1dae1d485208e8b 0x297202ac30f00a9 0xcc1f647b58746) (w 0x174c2a843ed805e 0x213e2608a428ff7 0x25d600c801b0081 0x96a006c31b0019)) (q (w 0x3da4c5c259040a 0x279c1eb415982b2 0x26b61518471048e 0x2756294822f0e91) (w 0x264a226c2a90899 0x5c3d14993831e 0xc5a3d1c8870032 0x5fc0e949e986a6))) (q (q (w 0x104c541417f83fe 0x293e2d985fe942b 0x12d620b84b51085 0xcfa19ac30b0669) (w 0x104c0c54a5d8756 0x119c540418b875e 0x183a547c3b114e3 0x19c2d84ab18946)) (q (w 0x108c1f3406780d2 0x2b4630d876080d3 0x1c3c37b8a77076e 0x4c00880dd04b2) (w 0x267c5404ae9802a 0x2bd620783af14ee 0x265257cc6df0f7d 0x29da585c3150626))))))) (q (q (q (q (q (q (w 0xebc20980c30f06 0x2c3e2ad87708f07 0x8258ac43715a9 0x14a433e4b27961e) (w 0xeac1a04b358a4e 0x15041ee4b539012 0x14dc1ea4b558492 0x28e25abc9e30e92)) (q (w 0x15ac3b34b5b8ba6 0xf4e1e9824896bf 0x2d5e5088b570c59 0xfaa5b3c56b0f41) (w 0x2a843d444938926 0x4c008846508f6 0x2c743224b6b802a 0x26644c38b718596))) (q (q (w 0x2dde151874e96e7 0xb40ba8443021d 0xb2458c410f805e 0x2dfe21184a49633) (w 0x178401085eb161d 0x23c00a80130022 0x2e062ad8020961f 0xbc01882b9049d)) (q (w 0x1ea45bf8ad49723 0x1dc42f18b8096ff 0x5400880130bda 0x1b7c3d64b0f961e) (w 0x2e662118ad4972f 0xedc1d88b7f0f55 0x4430b86210ec2 0x146a5bfc0150026)))) (q (q (q (w 0x1945cc84a70856 0x185c328864d00c2 0x110c28d4b998c42 0x129c21c8ad49737) (w 0x2e6407c8b9b9736 0xb8c032817102c2 0x19443268617161e 0x1840088623023a)) (q (w 0xbc41274b998c42 0x5bc3bd8af50fe2 0x5400980110062 0x2b043d0416f805e) (w 0xfe437b827f0f6e 0x5bc0b080d301f2 0x1fd4400840f095a 0x4c00a87fd1012))) (q (q (w 0x2aa412740f98022 0x2a2c3d787f11422 0x5be01780311582 0x1e54178c0c31359) (w 0x20645ac841d04ee 0x1ff407c83ef02de 0x2e6440484a50fba 0x1fe408e87610466)) (q (w 0x193431086510f4a 0x4c00886170c46 0xb8c3fa8061002a 0x93a07ccb7f161e) (w 0x476017803105e6 0xab6343871f0559 0x96a179c5670041 0xba432a464d931e))))) (q (q (q (q (w 0xbc018824f023a 0x198c17987a0823b 0x119455042e98cbe 0x445458a670f52) (w 0x194640480150026 0x25f2545c0e107f1 0x54174497d8972 0x2b52174c0130022)) (q (w 0x19443d487c50d92 0x54009801102de 0x2d843f4465189e6 0x1b261d889ad0186) (w 0x1b24207841d16b1 0x1d84364c4a50ffa 0x8ac32888190c42 0x4400a811d0f2a))) (q (q (w 0x195416d87f90026 0x2dac279862b05d2 0x1ff41db82f0935b 0x2aa621684371002) (w 0xfa425382eb0a35 0x184019802f00ca 0xbac2068aa885d7 0xb6c3fc827f0ef6)) (q (w 0x5400987610c56 0xec417842eb8022 0x129e21a8ad485e3 0x129c3fe841f05e1) (w 0x5d45cd44a78456 0xbac3d084a70fd2 0x18403286210ec2 0x5408e87950456)))) (q (q (q (w 0xb6c3fc80130022 0x202431582e90caa 0x185c3d24061935a 0x54009801100c2) (w 0x1d82030c0f90fea 0x9fc3f440658926 0x1e943648808823b 0x4c3b082770f2a)) (q (w 0x1ea216dc011002a 0x20043bd8783162a 0xa8c16d84d504fe 0x1e543fc86210456) (w 0x12ac32f82770c46 0x4400980150f4a 0xfac2848ad485b7 0x1fa2174c033005e))) (q (q (w 0xba43fe8783021e 0x12ac26a880101f6 0xa8c3fa823300c2 0x4400980150f4a) (w 0x3ee31186170ff2 0x3ec40487dd0ca1 0x185c16d87a10f4a 0x54009801100c2)) (q (w 0x188c3fc86210fea 0x1f740b787fc81f7 0x543d28809094a 0x1f92087c0110026) (w 0xedc06e84df033a 0x136c0478801042e 0x1dec08784d909aa 0x1fc4127827505de)))))) (q (q (q (q (q (w 0x76c3b0823301f6 0x188c30f86210ff2 0x12ac031802f0062 0x18430b82db0f42) (w 0x54009801101f2 0x284c56040638fea 0x3e617f834a811f 0x186030865300c5)) (q (w 0x11fc54281ff158d 0xa4458d838104ae 0x263c318821b13fe 0x1eb4508871513ba) (w 0x1dec21086130f5e 0x93c3d08275053a 0x8c008803104ee 0x1f6c01780150026))) (q (q (w 0x1fd416282330fc6 0x18e03088210ff2 0x2dac328827d1031 0x20240318795000e) (w 0x1fe400a80130022 0x28cc3dd400780c2 0x200406e82590e16 0x443b38233141e)) (q (w 0x9fc3bd80150026 0x54009801104fa 0x121a031c821058a 0x1db44d18363023e) (w 0x27fc32284eb0702 0x28cc38a89dd14ce 0x184c3d787ad1422 0x1f8c3ed80230e9e)))) (q (q (q (w 0x3ee15182c50466 0x11941e783ed0f51 0x103400a80130022 0x5241f88b3e821f) (w 0xe0414980a30202 0x2774389825909d6 0x27b43e287bf0e1a 0x1f8c3ed810f14ce)) (q (w 0x28e15182c50466 0x2b1c1b181251509 0x27fc533862f02a2 0xe0412c8b1d0526) (w 0x1c4c3e2864509d6 0x1bf438089dd131e 0x1e8407d80a3048e 0x8c00882a300c6))) (q (q (w 0x1f8c3ed80150026 0x13cc41082c50466 0x28e1398b5e80c7 0x1fc400a80130022) (w 0x3ee3fa806100c6 0x1fc407d82771031 0x1843fa800700c6 0x12fc57440078ff2)) (q (w 0x10b422288010ef6 0x540098011081a 0x2b443fc82c50466 0x4c00880150ef2) (w 0x3ee13e800e80c7 0x20840318b910ff2 0x1c3d287f500c2 0x18e0088013002a))))) (q (q (q (q (w 0x277427584b100c9 0x4c0088a370f5a 0x2084019802f002a 0x261c340814c80cb) (w 0x5ec0a88b1d01aa 0x19141c0825904ae 0x27744c7824909d6 0x184c3d787ad1466)) (q (w 0x8cc3f187db0046 0x2084061841f058a 0x4c00887a10f2a 0x543d28b91002a) (w 0x2a82080c0110026 0x1ea40328809092e 0x443d087a50202 0x184a032c0150026))) (q (q (w 0x545b341018822 0x1fb2087c0110026 0x1943f4810f04f6 0x1843fc800700c6) (w 0x1a1c38f40078fea 0x14d41244063855e 0xf6429f824880cb 0x1b8c30786910d26)) (q (w 0x47e30e87a4821f 0x1c00a80130022 0x28dc2068b52824b 0x536019802d0c26) (w 0x54009801105e5 0xaa42d18b7282df 0x18b45918b1b16f6 0x27744c7864f0c62)))) (q (q (q (w 0x1ebc3d687b71422 0x1f8c3ed80230c26 0x9ec3f441db8456 0x6f20edc1db0842) (w 0x2bc419d82130a9a 0x76c40483ab0392 0x4c018816f0452 0x20843fa8033005a)) (q (w 0xd020b7c12500c2 0xcc01683ab0856 0x1ea421283e4837b 0x1eac0de880908f6) (w 0x1eb44c7825b01ba 0x9ec0ce877b029a 0x4401882290392 0xbc01680150026))) (q (q (w 0xbe232822b0066 0xc63098a7d07f5 0x4c008802f05e5 0x36412c402f802a) (w 0xaa40f340d9859a 0x49401787f4829b 0x544323402f82de 0x2b1a092c2cd04b2)) (q (w 0xbc5af41518b92 0xbe00a80130022 0x1fc20b7c5b71371 0x4c008802f0146) (w 0x42c317402f802a 0x1d842168a308147 0x11ec23887ab1012 0x96c31680d301ba)))))))) (q (q (q (q (q (q (q (w 0x1bf4380898f0f8a 0x76e00a80130022 0x261c0b582550701 0x120c34389990dba) (w 0x18b40d182ab08f6 0x8c0ed844d0146 0x28ac4ee87e30fb6 0x36438087c50e0a)) (q (w 0x65412486fd131e 0x1e72011c22b0186 0x1d9c01185930c4e 0x1e54030882104fa) (w 0x1c017881904ee 0x1fd40098011002a 0x8e0178819023a 0xcf40de832f164d))) (q (q (w 0x9fc3bd841d1012 0x4c2068033005a 0x472016c0150022 0x8c01688010826) (w 0x2832011c02f1032 0x10ec56a402d886e 0xbc40c80230f52 0x8e0098011002a)) (q (w 0x104c54184bf140d 0x8c08f402f8762 0x540098011000e 0x104c33d8a82800f) (w 0x12b426f40238186 0x1862b080208067 0x185208ec3130d05 0x1b940d6411f8cba)))) (q (q (q (w 0x6b60d985568347 0x6f61d8847107ad 0x18c20edc6670c29 0x104c53b41e788e2) (w 0x85e18983d483ff 0x93e28383730735 0x95611b83b50e91 0x91216dcb5f0f41)) (q (w 0x191a0c0c18102f6 0xfea0a2c145028e 0x12b41fc42e9875e 0x12fc32342eb876e) (w 0xd2e1d185fc85e7 0x19121b9c4bf07f1 0xedc1b943cf8b86 0xaac05f824c86e7))) (q (q (w 0xf9633484fa849b 0x44135826705b5 0x1e00380150026 0x1d42008c5f90a39) (w 0x8bc1244013897e 0x6344ca4015831e 0x51c082418d8326 0xfe2082c0db07f2)) (q (w 0xcea0a3c3fb06fa 0x174c2a941938756 0x10c022855d0ee2 0xc4c4c942db800e) (w 0x12dc27f437d862a 0x4de09b817687d7 0x190a09ac13505f5 0x1c03543ed897e))))) (q (q (q (q (w 0xaf600382bc80d7 0x29b21f8c007145d 0x1c5924437800e 0x12960038ae08927) (w 0x1ef2253c00715c5 0x1c02244df800e 0x154e0038832808b 0x21a021c0070085)) (q (w 0x1c0204087800e 0x20e00380828083 0x2932042c0070109 0x1c1034561800e) (w 0x19460038974840f 0x392003c00709ed 0x1a5453a40e585fa 0x13de2da88e485fb))) (q (q (w 0x6400d80170ef5 0x16cc52c465390ce 0xcac0dc80448cbb 0x1482334c5510a9e) (w 0x1e9a33dc3ab0cf2 0x21cc00c80170036 0xb3c3908a848d2b 0x1542167c2a30552)) (q (w 0x10d428b46c98366 0x8e43a446e58756 0x1b4c3418681022e 0x824351859f130e) (w 0xdec0a580a50242 0x1d1c22b87450c8e 0x15542ef80068d03 0x1e00f854f0806)))) (q (q (q (w 0x134c34a821f14d1 0x1d5c035815d0a16 0xda43e68499139a 0x10ac1d58af7000e) (w 0x28e200fc873065e 0x57426986950bbe 0x180210fc9cd0eae 0x142e2ef8557041a)) (q (w 0xe4e2ee84d30725 0x135c28c81550811 0xdac28583930d2a 0x1c10f831d061a) (w 0xcbc2158af7003e 0x2e0a003c3ab10e6 0x4ec035401f877a 0x14e43a4413b86da))) (q (q (w 0xfdc1bf832682ab 0xfca10fc4b70c86 0x8a42ff430d8c1a 0xcfc19a834086db) (w 0x12dc28c8886866b 0xe4e050809d0956 0x18da1f9c27b10d5 0x2d34179450b8a8a)) (q (w 0x1d6453b4637876e 0x1d2438589a48edb 0x1dee21682e68ef3 0x11c444384cf1105) (w 0x1fc03e808108f6 0x1d063a0839a8f2b 0x4021e3c3c70735 0x123c1ef47a194fa)))))) (q (q (q (q (q (w 0x1e9e22082e687bf 0x1ef63d382fd112d 0x20403e83ef0e11 0x2741ef851d0f7a) (w 0x2a7c1738a7f0142 0x274215851887bf 0x14663a9887f0142 0xf5432183130d01)) (q (w 0x1ebc3d689e313ba 0x11c41d8861313e6 0x1354265889f1106 0x1f8404085190956) (w 0x2094048807f00fa 0x107c43f83df1136 0x2afc449451990ce 0x146444b877b0ce6))) (q (q (w 0x19e454e451990fe 0x118444f47098cee 0xf7c4c2889a88c3 0xc3c18f8aac8ea7) (w 0x11041c98341067e 0x26c309889700b6 0xebc43384130142 0xe4e23087530a32)) (q (w 0x1cd2230c5cf0c89 0x277426243938726 0x15b456644c5939e 0x36c26383f88e6b) (w 0x19e439a88928ea7 0x1dee2e0897a8e6b 0x5ac084856d0091 0x167c351869b0dba)))) (q (q (q (w 0x224c44f87530ef6 0x209404886790cca 0x21cc06e814709e6 0x27744e78a2b0e6a) (w 0x104c30987ad0f6e 0x121428c83af10ce 0x5ae1ef889b0726 0x5ae0b58677112d)) (q (w 0x98c43943938f4e 0x2af22b6c9cf14ee 0x15b4255851d0a16 0x1eb40b580a1013a) (w 0xebc1c988970c26 0x142e43385190826 0x261c25585c10c85 0x121424189990a3a))) (q (q (w 0x1f84541814d08ca 0x2094050809d0122 0x1ebc50889e302d6 0x273c3a984c513ba) (w 0xe4c44b86130f5a 0x104c1d783df1136 0x21ba2b6c8670a32 0x1a72285c56d0a16)) (q (w 0x15b623280a1013e 0x225c43384130c25 0x226c2b685190d37 0x16c285889307be) (w 0x184c44b405b82d6 0x288c220869a8adb 0x14640b582e70fa6 0x16c28e84ab13ea))))) (q (q (q (q (w 0x27c04e850b1126 0x21ba02dc16b0142 0x226c3ca8a8304c6 0x219c28c841307be) (w 0xf7e4f1805b113e 0xf7c285c6cf0a39 0x28404e8a7710e6 0x14641d788670826)) (q (w 0x1ebc02d889f02d6 0x142a1efc7ad139e 0xf7c25580a1013a 0x16e0b5805b113e) (w 0x104c02d83930ad9 0x271202dc8670a32 0x18c20b5c0a1013e 0x9ec54d4393890a))) (q (q (w 0x19dc33c88971126 0x1d621efc05b05ce 0x110c1ef450b8d16 0x53c1fc405b80b6) (w 0xb9a28cc64707bf 0x1c2402d887b086a 0xb9e55d887e80b7 0x220c2b6c46b14f1)) (q (w 0x2043138629111e 0x16c443807f00fa 0xd6e207835a8d17 0xfda34dc59d0e21) (w 0x12dc1d7847b0a16 0x1a764d588928a17 0x1a72367c27d0eb5 0x17417346dd84fa)))) (q (q (q (w 0x174c13f88670186 0x20ec36e8ac303b6 0x1fc03e808104ee 0x49a02ec6cf1116) (w 0x2dec4be82090396 0x28f454c8aa50a02 0x2aec43f84b7081e 0x1f2402f89dd0c9e)) (q (w 0x11ec31687c50f7e 0x222c02e889b0d36 0x221c41280910d9e 0x19d434e405d80b6) (w 0x21ec21d861504fa 0x8ac4d2405d80ba 0x225c1398ac88123 0x15ac566412780ba))) (q (q (w 0xfca0e5c05d112e 0x76e02e88970ad6 0x16c4438a3710ce 0xcfa02dc05d112e) (w 0x28e419785d304ca 0x67454680dd10fe 0x27c04d81890392 0x16c3d6898f0142)) (q (w 0x1574445856b10d6 0x17444b85671126 0x76c43381cb10e6 0x3744e6887e8137) (w 0x1a2c44d40a181a6 0xb1417d88770cde 0x21ec0508259057e 0x26c1228ab9053a))))))) (q (q (q (q (q (q (w 0x224c43988670456 0x159c0e581db1116 0x2844519898f0aba 0x20ec02d87af0f5a) (w 0x20402e8897024e 0x27c04e807f00fa 0x1763a4875880b7 0x214a03ec65b02d5)) (q (w 0x96a03fc6fd131e 0x175444f40818456 0x159c17e889300b6 0x26e44b805b113e) (w 0x227c2b386631125 0x26e04d889700b6 0x224c4d5809d84fa 0x222c04e875a813f))) (q (q (w 0x16c44f809f00fa 0x6744fc405b8136 0x26e1868a7680fb 0x290a04ec2a30c5d) (w 0xa8c051409f8976 0x11ec047862c8143 0x12c423584fe811f 0x49e23d8ade8147)) (q (w 0x24da0b5c2c510a5 0x626493897106b6 0x8420e5c0190ac1 0x6426f41db80b6) (w 0x297c02d80170036 0x5c00d87708423 0x56212cc05b0032 0x79402340b5816a)))) (q (q (q (w 0x56617f89e8808f 0x1b22132c4230865 0xc0c5a242e78bbe 0xd6e20c861285fb) (w 0x3421f9c80b16f9 0x8b417840d1812a 0x137e11e85a085e3 0x6321bec02906f9)) (q (w 0x30c071418d8052 0xb3e15582ce81c7 0x137a2b0c22b0f05 0x15a446544df8c7e) (w 0x1756379862c8b43 0x84c0e5c05b0395 0x1a6e2af88c48d17 0xcf419f83670639))) (q (q (w 0x6c00b87a48d3b 0x25a2364c05b0032 0x128c32c46cf8ab6 0x2aac30783230642) (w 0x22e2190c3af081e 0x11c449d465994ee 0x233a36ec6f3123a 0x255a379c55f0ab6)) (q (w 0x238a2d0c6f30b42 0x194227bc8e709ee 0x239a328c05b002e 0x65446041418282) (w 0x24442ad890c8de7 0x1c4657c862c8e13 0x1cd646c823311ad 0xd0419f830b0f99))))) (q (q (q (q (w 0x145c13f827d009a 0xc2e02d83ab0882 0x115c104837b0f2d 0x277439486470c86) (w 0x1d6e2af88bc8ea7 0x142a3b8c2230bfd 0x2acc53c450b881e 0x1d243e8864a8ef7)) (q (w 0x180a3cac2c50f07 0x16c28781730926 0xb14119825c8a1f 0xb14119851284bb) (w 0x1e963e8898c8a27 0x4ac19185a5078d 0x18b431883eb062a 0x193c3468aa507ee))) (q (q (w 0x1f5c02f89fd1422 0x103c1d787d30fa2 0x20a1e3c47b096e 0x157447140f181e2) (w 0xb8c170883a87d7 0x1ef62b388e68f4f 0x23a23edc2290f61 0x19e41b647dd8f7a)) (q (w 0x1f8e238862c8fc3 0x231a1c4c3890a9d 0x6c3b147e58ad2 0x1fa602d8019002e) (w 0x1aa3f6c5691181 0x1fc602d84950932 0x3da3fac43507cd 0x6c35c40b18162)))) (q (q (q (w 0x17dc00846b980b6 0xce4223804c8023 0x29e22fbc05b0676 0x6944a447f988f6) (w 0x6c28247fd91ee 0x186c4a3450580b6 0xcb40ed48018c2e 0x20262ed8a550a9e)) (q (w 0x6a240cc32d0aad 0x4020d4c3b3076a 0xab2410c3af172e 0x16c035482583da) (w 0x1f0602d87c080d7 0xaf2026c05b0099 0x16c1f842bd80b6 0x10de02d843687e3))) (q (q (w 0x1292249c05b0925 0x16c25344a580b6 0x6e02d801a894f 0x6200bc05b002d) (w 0x16c103401980b6 0x16e02d813a840f 0x1e5a09dc55d16c9 0x24ca3cbc6450702)) (q (w 0xd144cd48338ace 0xacc158806a90cf 0x1b84144858490d7 0xa263e987d10f1a) (w 0x124a437c5691189 0xa944ca44998932 0xa5411c823b054e 0x10ec56b423b8532)))))) (q (q (q (q (q (w 0x21de33a8a0890e7 0x184a22ec47108b9 0x172c0a8487b883e 0x11e40cb806282a3) (w 0x2ae42b0847b08fa 0x17b4328406395ea 0x2844581487f8bd6 0x222e3d78593110f)) (q (w 0x81e0dd82070815 0x6c00b80190f55 0x176c33186548f57 0x3d42a6840a911f) (w 0x177c328489389ca 0x179c32848978bba 0x6c3cf45e98bd2 0x3d443f479f802e))) (q (q (w 0x17ae2f5881890ff 0xb9617280ef04c1 0x81a366c6cd022d 0x81e43f82611126) (w 0x273427284e30ca1 0xcbc2ab48198eae 0x866088821890ff 0xb4e03d872505a5)) (q (w 0x2982392c5e51471 0x1c2c04d48938756 0x9a40bb409b8eb2 0xda4290417785f6) (w 0x19e43b5436986ce 0x1e7e00c879e8ed7 0x22aa44dc56712d1 0x227e4968919083a)))) (q (q (q (w 0x25d62078413115d 0x25d445484171239 0x15a4461489f913e 0x25a42b3896c92eb) (w 0x254c3ff896e92fb 0x24d425b894e8fff 0x254c0938928930b 0x12dc4a641279272)) (q (w 0x25424c9c96b1266 0x26564b88937096e 0x241239dc73b12c1 0x23224d5c907075e) (w 0x14ac48f47fd8ffa 0xebc49949ad9242 0x8b451649c59246 0x27b62ad891093d3))) (q (q (w 0x180a4fac00f0e11 0x157c46149ff8cf2 0x25aa506c91f140f 0x163c4b44a2d8ace) (w 0x25ba517c81512c6 0x19bc3014a31945a 0x29860078904949b 0x7e2536c0170041)) (q (w 0x28447341998332 0x149448741f99222 0x23a42c7809c94eb 0x244c4b0896d12ce) (w 0x1bce37988d894ff 0x1f9a541c5c30c95 0x2e2c47647e78e0e 0x22f42b188e2951b))))) (q (q (q (q (w 0x89c526456391ce 0x254420a8936949b 0x2a7625b8ac49537 0x2a7e20f84111155) (w 0x2a8648380dd114d 0x241449484df11b5 0x249c1d789369553 0x2aee248806a955b)) (q (w 0x170e4ab85c312bd 0x170c2de85b712a9 0x245416289008b87 0x22dc20e8924957b) (w 0xb144784abf929e 0x1cd656987349587 0x19ea564c2a3052d 0x2744704acd82e2))) (q (q (w 0x2b562ad88fc95a3 0x256a56fc5ed0359 0x299c4734ae18aba 0x11ec4a44ae39222) (w 0x23fc2b388fc95d3 0x2c5611988fe961f 0x2c76496847b1231 0x1fba09ac1390269)) (q (w 0x2c7453349d193a2 0x8040ea4b25920e 0x22a20eac2970526 0x2a7e54f89190832) (w 0x24d44928413116d 0x52c08c4a9f953e 0x2d161198296967f 0x2d3648584b7120d)))) (q (q (q (w 0x2442066c0cd07cd 0x2e344944b538ea2 0x26164c2896e96b3 0x2454485847b1209) (w 0x244426f88e696bf 0x20745a9890e96cb 0x2ba6574895a903b 0x2d4e4b4847b1299)) (q (w 0x247a58ecb1d126d 0x2adc4c64b6795d2 0x6942de8ab7858a 0x239c47188bd11ae) (w 0x1cd43848b6b89be 0x2df62b588cc96e7 0x248a5bfc47b1241 0x2ac2cf4b5396a6))) (q (q (w 0x2e0e2b488be8157 0x2025c5c22b11fa 0xe443014b8d931e 0x3740404385870a) (w 0x236c0ca88c28c07 0x23c454988a89723 0x2e5e2c9890e9527 0x252a5ccc52512c5)) (q (w 0x11ec4784b7f96fe 0x15a44694b9b91ee 0x1140208408973b 0x2e8624583e2973f) (w 0x141255dc48d1575 0x28445864505802e 0x292e5258644961b 0x2e8e151822d0521))))))))) (q (q (q (q (q (q (q (q (w 0xa263e882891619 0x145a586c48b0dc9 0x18f25d2c3ab0856 0x5d44494ba78cda) (w 0x2e825d4c6791127 0xaac1c94ba1886a 0xe6e39f839a8727 0x191a39fc21b15b9)) (q (w 0x1ae2521ca4315ba 0x10844324bab802e 0x1694152862e975b 0xf5406282b6975f) (w 0x168c31642b787ba 0x2ebc39f4bb188fe 0x90e12183d88e7f 0x26604c80950a0d))) (q (q (w 0x2ece485822d11c1 0xb145dac26711fd 0x1e8e00d87a2976f 0xaee2d782bb0c79) (w 0x143e11185d90a1d 0x2cc25dcc22d0dbd 0x2a40644b3182be 0x254421088b88153)) (q (w 0x58e59e81628193 0x2eee47084211145 0x24725dec47907b9 0x1025dfc421083e) (w 0x15ac35c40e981d2 0x5cc28e46b9802e 0x2dfe5bf89629783 0x22925e1c19510d1)))) (q (q (q (w 0x23dc47888d71502 0x24bc2da8932978b 0x2d0e5a18934978f 0x24125e4c4111245) (w 0x1a144624ac39586 0x29b600c8a6c8d0b 0x2f2e2e185b512c9 0x2f364b485bd12e1)) (q (w 0x23b25e7c55b1389 0x27b45b988d50f86 0x2f4650886328f87 0x1cd446c8b6b11d9) (w 0x2f4e2af88c096d7 0x23225eac69907a9 0x15a446a4bd78ad2 0x2f6e007890c97b3))) (q (q (w 0x24044ca85230641 0x1cd440d885d1132 0x2f764b88937157a 0x23643798351114d) (w 0x1cd4530800f1356 0x28245308bdd08f6 0x1eec162807e94c3 0x238446488f70ffa)) (q (w 0x29844a8890b12a6 0x9f4135827f17b6 0x27d203fc67504ee 0x1fc3fec27704fa) (w 0x16ac2f8407f8c42 0xc2a4fac6070c0a 0x233a530c07f0ce6 0x183c3e186930f76))))) (q (q (q (q (w 0x1cd43108bcf16d6 0x148c530827704fa 0x9f45b947c384d6 0x18844ae826b04ee) (w 0x298438487c314c2 0x1b3a384c07f141e 0x256c03f86770616 0x1634527407f8e12)) (q (w 0x294c55a80908617 0x236c4788ac31152 0x2852367c929123a 0x2d9c4588a67147e) (w 0x1f0e1dd8a968e13 0x1fa507cb011231 0x15744ae407f8c36 0x11ec57c8a66949f))) (q (q (w 0x7dc02d4a61845a 0x3e61a980f880b7 0x2b2215dc66f0575 0x16bc5264353845a) (w 0x2a5e2a28bca949b 0x143a050c22d0141 0xc8c4e5450f8a22 0x87e20a821e8a23)) (q (w 0x1eca340c0270d01 0x17cc54b47b396da 0x11761d8845c9397 0xa2254bc5ed0265) (w 0x172c34f42898b22 0x1a061d886808d3f 0x24d41d78a6106dd 0x16f40b14ac3929e)))) (q (q (q (w 0x31423e83d68b7b 0xe9e1d38a409593 0x29064928ac31225 0x1fc4ac852300fe) (w 0x110c1d586a89587 0x62c29f824a8d53 0x19e444988b70186 0xebc36f86fd0e96)) (q (w 0xa8c4bb8925126a 0x181a449c22d12da 0x18ec36a42f585ea 0x244c30d889295f3) (w 0x181a449cac300fe 0x148c44942f785ee 0x2b5a449c07f12b2 0x9bc0074447888e))) (q (q (w 0x240a367c9190d9e 0x2982561c8bb14ee 0xc844804a61875e 0x226442e8971157a) (w 0xc861168a611036 0x254447b82a30ac1 0x13aa190c321115e 0x24dc4798b251492)) (q (w 0x1b3c13583211272 0x8f430d84ab0c42 0x9ac477432184fe 0x229a367caf50ac3) (w 0x242c5af86cf04fe 0x12ac1908907120a 0x256a190c8930c36 0x2b2430d8ae90f66)))))) (q (q (q (q (q (w 0x1dd43e887c50d22 0x257459e86e10dc6 0x103c1d7822d0c42 0x247c405892f121a) (w 0x12ac190884d1292 0xa0438443219126 0x8f44ad862117b6 0x148c497891f121a)) (q (w 0x296a190c3210c36 0x281a367c6730756 0xbdc33d470984fa 0x163433b84410756) (w 0x1efc533809d08ca 0xbde11683af0dbe 0xbde17b827d0d35 0xeac13e804d0669))) (q (q (w 0xbdc384469b8882 0x2244521896a85ef 0x120c2ce88551026 0x299c1c9809d089a) (w 0x1b7c3a487bf0fa2 0x1c2417b822d179e 0x1a6a17bc4cf0956 0x9ac55e469b84fe)) (q (w 0x1f4434d8bcd0c96 0x24dc4b883af0e92 0x1334255870905ee 0x8b44498321099e) (w 0x1a6c4f642f78c36 0x224c19084cd05ee 0xd8c2df8adc85ef 0x18c41c9814d0c8e)))) (q (q (q (w 0x21344ab809d02c6 0x2cf43e888891016 0x257411686df0f7e 0xebc34d890d0546) (w 0x256a0a6c91f125e 0x12ac17b814d0c36 0x224c19084cf099a 0x58e13e84de829b)) (q (w 0x1334291895d0d36 0x148c48642f7899e 0x224c190814d05ee 0x25642918a41029b) (w 0x70c0d542f7829a 0xc8c071854b0496 0x1a8456e86e70d7e 0x12140e681d10d4a))) (q (q (w 0x161416282c90906 0x163432589610c66 0x2bc430385b30bb2 0x205c33c82230756) (w 0x1e140fd8859112a 0x8b436f86fd0fa2 0xa8c1d78b3d0eb2 0x38c2de896681c7)) (q (w 0x14141d784ab12da 0x133c4b784d1099a 0x2d0c3c787c50c36 0x148c116893512b2) (w 0x24944ac891305ee 0x3ea071c893029a 0x38c13b88d90c42 0x3ee1198b4e81c7))))) (q (q (q (q (w 0x278c5088b2f0e7d 0x1d642a383f68357 0xf1c32186470356 0x216444a88170ab6) (w 0x24d41d78511129e 0x24944b9895906de 0x18844b78913130a 0x9f42b140e381c6)) (q (w 0x6ae03f84cd0d36 0x248a0e1c3af13ad 0x2e744b442f792ea 0xc8e5ec896a8643) (w 0x4721b7c2370d05 0x1b841ea8237046a 0x28cc031411d80be 0x8ac1d781ff0eb2))) (q (q (w 0xf1e34c8a8080c7 0x38a085c10b0c61 0xeb2071c6110c52 0xcf619f833d06ce) (w 0x22e21b3c59311c9 0x240411588eb1572 0x22344cd43ad91d6 0x1ff2266c80f10a2)) (q (w 0x1884071862910ee 0x133e56a88f881c7 0x151e458855b1169 0x66a2b1c22b14e5) (w 0x7c430341f583ea 0x191c524862e83e3 0x1a6e1d781fe8b7b 0x6aa35fc52b0b09)))) (q (q (q (w 0x1844314814d04ee 0x18a403f414d81c6 0x1fe071814d0996 0x153a071c38b0711) (w 0x254a0a6c5550d16 0x16dc49041ab83fa 0x153c10985ee83fb 0x1142aa42138aaa)) (q (w 0x2a72021c0430713 0x252c498896316fe 0x76c3e085508717 0x2a4c48c41db829a) (w 0x7f60fe89228d17 0x23b448180911175 0xe442a746e79272 0x8342a8438d871a))) (q (q (w 0x7fc453420d841e 0x241c48289ab11de 0x27f404d8842841f 0x2a1204dc7c51422) (w 0x7740cc47098f86 0x25842c9896c8333 0x1cfe568890a83bb 0x1f0647182a312b5)) (q (w 0xa5a3fec395132d 0x13419d480f967e 0xd7c1ac84fe911b 0x5644dd80f886b3) (w 0x1f063e0890c9127 0x25a447382a31221 0x23ac301890092eb 0x233a301c9371172))))))) (q (q (q (q (q (q (w 0x155a4cbc5670ad6 0x266e2ae82590bb6 0x17aa4ddc56b117d 0x4dc17d45eb836a) (w 0x275e0848864826f 0x3424f6c5251771 0x252207fc14301fe 0xdc407f4a078aba)) (q (w 0x1bac21484ff0a02 0x193c5738aa509ea 0x1edc51189e3139e 0x11ec1d787af0f5a) (w 0xdc62928aaa81ff 0x2d5a25cc4b91515 0x106c5034a418466 0x15a42b388d09487))) (q (q (w 0xebc4f6879c94b7 0x6c00c87e91076 0x51a3f4c7ab002e 0x2986563867d01be) (w 0xf401c82e91081 0x29ce115882085d3 0x1a0c53080df1315 0x29ca530c6a1150a)) (q (w 0x6c452a4a8b8a4a 0x22a420d88ae9527 0x299c4714a9d977e 0xc3c1ee4aa592b6) (w 0x2ccc208883287bb 0x2af62b488cc9067 0x1e72568c55d12ad 0x1e7600d80170032)))) (q (q (q (w 0x29b256ac11903a9 0x7dc17d4a6d8036 0x74c2c44ad783e6 0xce1db80329603) (w 0xe1e1c383910a3d 0xe76196839d0675 0x2c961d883af1255 0x13ba53eca7d0dd5)) (q (w 0xc9a274c4e90c42 0x2d241fb874d0016 0x2e3448733075e 0xd3a193c15d09d1) (w 0x119c49340e381c6 0xd3e36e894512a2 0x13a606e841705d5 0x18c41ab81231049))) (q (q (w 0x83453444ef8c5a 0x1d365928af2841b 0x29a64a28593127d 0x2402413c82712e1) (w 0x2c9448c483f907e 0x2d64310874d8e9a 0x13d625f84f495e7 0x2c9649683af1239)) (q (w 0x24b449b846b1255 0x240c31088f4967f 0x2d5a5a7c4b7095a 0x2cd43a440a7814e) (w 0x1aec05380c70482 0x4ac1b08a850d0e 0x79c31683d503da 0x29e50889e30762))))) (q (q (q (q (w 0x31e44086211139 0x17161a385c50b05 0xe6451c80eb112d 0x1a0634086428733) (w 0xe340a6815d080d 0x10040ae814c8d77 0x24a423d89708803 0x28a62158a28912f)) (q (w 0x245253eca7d0201 0x15742824b598c46 0xb6e16d8a6c96cf 0x2dae1dc852f0e91) (w 0x6400b856705b5 0x94c40342db8036 0x6c1c4480781be 0xe2600b81cb0032))) (q (q (w 0x1eac14084170ca5 0x1d9c19f83ab0f46 0xfc1c482590abe 0x6400d8017008a) (w 0x194434e89c7081a 0x6c00b8045007e 0x5c5c0840d0032 0xe2412c80190036)) (q (w 0xe261c4825916ce 0x29721e8c3d10491 0x72c4e047678882 0x154e213855296cf) (w 0x2cf24ecc67313b1 0x95c1d8870b0a46 0x96403f81a51106 0x1e7c1628bab0456)))) (q (q (q (w 0x5c3d4826b0d2a 0x1bf25b6c0190036 0x194c5b38ab90fd2 0x2db4417819504fe) (w 0x2eac115823d008a 0x1ea43b1826b0d2a 0x1fa600c801b002e 0x1d8430d87bb0d91)) (q (w 0x1c3c51986f706e6 0x194c04880dd0e16 0x1fa42a9827f0f56 0x6c00b8763058a) (w 0x2eac3cf83890032 0x2792048c26b0d2a 0x10bc5cf45538876 0x194c233802f0f56))) (q (q (w 0x1d9c13f87a309da 0x9ac34a8045007e 0x6400d80170f52 0x1e7c2a986291106) (w 0x9dc41d40918122 0x2bd2048c27d0122 0x1ea43298467095a 0x1d9c439827f0f46)) (q (w 0x6c00b8045007e 0x220c13586950032 0x24413b883b0c42 0x282c217869c8123) (w 0xfc04887ab0cea 0x6400d8017008a 0x2440218b268123 0x10e00d80170032)))))) (q (q (q (q (q (w 0x2942048c4ab09d5 0x1a5234ec373097e 0x8241338987100e 0xbcc3218373029e) (w 0x1eb44ee89cf098a 0x1c9c01a86130f5e 0x6400d80170eba 0xedc02185050712)) (q (w 0x9cc0cd414f897e 0x19e41d581c913ea 0x66e01f8b270452 0xb6e02182db0a09) (w 0x2c34303836b0639 0x8a433c83ab0326 0x190c25582db0bde 0x53c2ab87610b66))) (q (q (w 0x184c3d689dd0336 0x5c022803f0396 0x14141c480190036 0x2bc20a7c63f0086) (w 0x7d4303419b8452 0xfc0e482730756 0x199400c801b002e 0x8a40a7879f0396)) (q (w 0x10c2b38504829f 0x5c0a780210393 0x182010c01b0032 0x10ac4e0825914ba) (w 0x5c022803f0396 0x10c28280190036 0xd42010c0210f56 0x29b201fc4670762)))) (q (q (q (w 0x1140e581c91336 0x141400c801b002e 0x109420440618086 0x2a3c01987a90f56) (w 0x6c00b80450ca2 0x273c3d789e30032 0x14141c486130f5a 0x34428040338086)) (q (w 0x9ec329404596f6 0x99c34a8033029f 0x1e8c030844909da 0x1a7c4c640338042) (w 0x189436487630f3a 0x1c9c01a861b0c52 0x6c00c80170eba 0x1a54115814f01b2))) (q (q (w 0x263c019876104ce 0x1ebc3d68a1113ba 0x6c00c80170c26 0x1414030879f0712) (w 0x20ec01087a30086 0x1d244f7401784e6 0x6e21a8a5c8033 0x1ae2010c35907a9)) (q (w 0xce0218505002e 0x120c01ac5990c59 0x166c154862e8087 0x53e425833c80c3) (w 0x726213832f0eae 0x23ca0e5c2250c0d 0x14020fac90307da 0x8243234225882a))))) (q (q (q (q (w 0x20441a42098c86 0x115a12cc0390076 0x1d1c31682db8af2 0xcf623586091422) (w 0x291a1b9c0eb1399 0x2400a82450256 0xec43884389831e 0x198426a86548813)) (q (w 0x15e62ed8a388a0b 0x23ca067c0cf00d5 0x13aa2ccc9070466 0x106456745ef93d6) (w 0xcbc0d680328ca3 0x233a329c4e309ca 0xb9234ac56b0bd6 0x1a544678033036a))) (q (q (w 0xca34ac9670ad6 0x296c0da85eb05ca 0x2a5c334826b0d2a 0xd5c0f2821885cb) (w 0x115c3198185060e 0x1d943e282930522 0x2b7c40c41858e2e 0xeac28e41e5865e)) (q (w 0x177c2ee8032860f 0x2494238894286af 0x111622289c28bd7 0xbea334c1b50ff5) (w 0x2bba34ac86b05b2 0x17f235cc2290ba6 0x1fea2d4c5a90752 0x19e435c46c9833a)))) (q (q (q (w 0x1eb4306864c8d73 0x24e406e835b0062 0x9ec51c88bb0fb2 0x1ae4334890312de) (w 0x153c18f87fb033a 0x214019464d8ba6 0x2502041c083010e 0x16dc4b340858ace)) (q (w 0xb6616c8032810f 0x53235cc32f153d 0xec407d4727871a 0x1aee35d84028ebb) (w 0x1ae620686b9153e 0x248a3b0ca9d157d 0x100a3b1c8b5083e 0x134c3cec4070802))) (q (q (w 0x1e8e198879f8806 0x1ea645a84191265 0x1eae19583190671 0x242a3f4c6791781) (w 0x2c0a403c8f709d6 0x6f240cc46b0d5a 0x220e3f1883b947e 0x2b124cdc22b1571)) (q (w 0x139401949ef8962 0x28544cf81fe89cb 0x7fe470892d115e 0x20124cfc9d50d05) (w 0xfee1fb83fb095a 0x214e1198ab110a5 0xca356c6ad0c59 0x1c6a2ebc5d70bb2)))))))) (q (q (q (q (q (q (q (w 0x136c01945d98e56 0x53c20144d989b2 0x10b6216811e829f 0x144e06e851314ed) (w 0x274c25b862111d9 0xf7419d49d391ba 0x27d6026814e87bb 0x1e4a51fc6710c79)) (q (w 0x125c5d34a478e56 0x110c0ba867a94a3 0x29b62c988cc94bb 0xcbc07683910f39) (w 0xb1454140ed885e 0x10607780409507 0x3be48b822d11d9 0x22f254bc2e305f5))) (q (q (w 0xfa54ec8c1045a 0x2242f84ab1832a 0x144c4594abf8116 0x1494567c8fb121e) (w 0x23c256fc74d16d2 0x286446b88f7151e 0x2a140a8864a95df 0x2cec25c82c5165e)) (q (w 0x228443288af106e 0x2bbc45188a9114a 0x2b3c1fc8429100a 0x1d243e886f70d22) (w 0x28ac3f386df0dfa 0x22aa214c7350dc6 0x2464495892d151e 0x1bdc107842911ba)))) (q (q (q (w 0x1cd456f86e30d22 0x83e42d874d04d6 0x22ec46a8ab11251 0x2004476895301de) (w 0x186c30b827d041e 0x10bc20686190c3a 0x9dc33384fb0c2a 0x199c30a843b04fe)) (q (w 0x24e41db894681df 0x23cc1db88f4841f 0xfa605883e88853 0x115a24dc49b0579) (w 0x8b437144b994ca 0x18561a3886689f7 0x238a0d8c1b11381 0x22c449e894914e2))) (q (q (w 0x24fc54788e48ccf 0xec434c48019166 0x20044904805951e 0x11044e148019296) (w 0x3b60768a38906f 0x23ca04dc4170135 0x2852433c8f7169e 0xcc43ce49c393ce)) (q (w 0x1e7632f8b608663 0x27ba532c61d1221 0x18844a049ef88d6 0x4a4097822494e3) (w 0x3fc4ee82088253 0x264a07fc4150f5a 0xfbc27984ad14e2 0xcc2f3821094e3))))) (q (q (q (q (w 0xebc21e81008423 0x1044262443d8822 0x26dc08045e7875e 0x16f24dbc3af0822) (w 0x244c47f82c50546 0x16f64b688e912de 0x2ac64a48a371161 0x254a567c47b1501)) (q (w 0x199c48f4adf912e 0x2bbe13f88b48ccf 0x25144a884ad126d 0x22ac0618882961b) (w 0x3da593c8dd1256 0x3cc041401d803a 0x3de08d808281e7 0x25ca041c0cb0105))) (q (q (w 0x14ac2e240cb9442 0x17161198a568237 0x253a510c0ef176d 0x84c1c680e713de) (w 0x25bc2db86291286 0x25b431389610b22 0x18744bb832f12ce 0x296a52bc9130c46)) (q (w 0x1a0a597c96704ce 0xd2435082370306 0x11dc23a81e30dc2 0x18bc292816f136a) (w 0x1e3459788ff158a 0x12fc3e987d11422 0x295c49a83b70026 0x25844a185b70b22)))) (q (q (q (w 0x189c314896d12de 0x2254489861d0c46 0x4e40b885912ce 0x1f4c1db82330951) (w 0xd5438441838ea2 0x26d415386e103a2 0x80c317852502de 0x186c4b68591158a)) (q (w 0x225411981831286 0x16dc009881710b2 0x1f443c68a110fa6 0x23fa0b7c9670ea2) (w 0x84a0b7c16f165e 0x25e45378757071a 0x9ec059418392ce 0xc64071846304e6))) (q (q (w 0x122c4bc8a5b0636 0x10d44a1866b1742 0x5bc2558985097e 0x259c2b88183126a) (w 0x9cc2de40b38c7e 0x259c52d859d04ce 0x25b431f80130506 0x18944a184bf0c32)) (q (w 0x17a2071c0b312c2 0x27343ab8a3902ba 0x2584071893512f2 0xcc407840b38166) (w 0x10ac3cf408b8116 0x8cc55b40e3865e 0x27042d988ff033a 0x25b20b7ca391302)))))) (q (q (q (q (q (w 0x258450886190fc6 0xbcc29285330fa2 0xa2432241838c6e 0x25844b685b70a4a) (w 0x60c4a186250c36 0x2ed41d78233058a 0x25e452d816f126a 0x4c4b380b3124a)) (q (w 0x1f141398a7e8167 0x4c14182330dc2 0x250c1db86170c3e 0x296c2928bb50c42) (w 0x2cc4b7861f12c2 0x253a0b7c93512ce 0x5bc259818381c6 0x2cc4b786211286))) (q (q (w 0x13f4098420392f2 0xa9c05d84c9037a 0x1a8c30a867f0ede 0xd240e681cf130e) (w 0x2d1205dc453068e 0xd1c30a82d3054e 0x4c61a483450476 0x4c2103c20705c9)) (q (w 0xb04098c297054a 0xafc10388ff0466 0xd1422980bb0476 0x205c42c88950692) (w 0x187c4b086211286 0xfbc4b7861712da 0x16e405540bb8956 0x2ae2c385890b76)))) (q (q (q (w 0x14bc188831f0611 0x103433f89990806 0x60a0b3c167130e 0x7340e78167095e) (w 0x117408a81110156 0x205c42c88950176 0x25b430f89610b22 0x250c1d889670c2e)) (q (w 0x12ac31d896f0c42 0x16ec22981308157 0x14c40e885850b12 0x25e410180ab0472) (w 0x4c40b8859112a 0x1f2c492816f1286 0x1f1c31d87c500be 0x18b43df87290e26))) (q (q (w 0x25842c886210bd6 0x25bc30b896d0c3e 0x153a055c9670166 0x14c414685b314de) (w 0x216440b89250762 0x16ec4dc40bb912a 0x164405d86830b3e 0xd9431d896712da)) (q (w 0x44c44a8859102e 0xd1c1a48459022a 0x24941d8872908ae 0x16d435f40bb92c2) (w 0x2ac1b280bb12b2 0x1f1c3df863b0e52 0x24942f583b10c5a 0x4c40b8859112a))))) (q (q (q (q (w 0x25842c886211286 0x25bc30b896d0c3e 0x4e0b789670166 0x4c4bc81e514b5) (w 0x259c059896f02de 0x278c05381bc8027 0x12f40a28500814f 0x2ce0a281688157)) (q (w 0x120c21e83610c59 0x2ee08087af1422 0x30624280c113e5 0x2cc417d8215002d) (w 0x10dc3f481730722 0x181c2d385af07e2 0x5e11483ab0336 0xf5a098c9dd15c9))) (q (q (w 0x9f45e941678e96 0x16044854169921a 0x2d7c30d890882df 0xf0c0b784f308ce) (w 0x60e13e87ec82df 0x10ec0c189e51221 0x5be0b789050307 0x1a445048a15120d)) (q (w 0x229c477899b0e0a 0x2364379827f04d6 0x5bc13b867504fa 0x5a20f2c183120a) (w 0x9f4026420381da 0x28241978677029e 0x7040d14207885e 0x4144cd817b0b3e)))) (q (q (q (w 0x2044c58147020e 0x263c4e786cb0d26 0x30c50a874b0eaa 0x21d441c88d90e6a) (w 0x26ac0b781690a8a 0x241c2098aa104a2 0x241413f88a70406 0x4162b082770306)) (q (w 0x181a0b4c53b07a5 0x4920b7c22715ae 0x5c454b417b8456 0x108c19984028307) (w 0x70625885ee8347 0x17f2101c3a10bf9 0x8e633185db0706 0x22ca11dc4d90ca9))) (q (q (w 0xb7c01942898b26 0x164c490428d85ba 0xb062c98930854f 0x252a169c4c70a31) (w 0xc2625b82e58b26 0xc462c985a50999 0x101c20180eb0e4d 0xd5c3b8803281d7)) (q (w 0xd5c50d80f28637 0xd86171888e8663 0x19e41ab834b0635 0xe0e00781048697) (w 0x188413b862904fa 0x29e23880a6871b 0xf4e2e28ab514a5 0x2552229c41d05e1))))))) (q (q (q (q (q (w 0x1884007445d8b26 0x118e13e823d09e6 0x118c534846b1595 0x9f453682a3045a) (w 0x1e442f844638c56 0x137401944a98bfe 0x30c1ee44c989c2 0x98c27f8367072a)) (q (w 0x1ebc3db89e30c9e 0xb940ee847b1582 0x12ac206842b085e 0x27342058407054e) (w 0xcbc37c804d0512 0xcc21eec62b04ce 0xcbc55183dd01ea 0x97c2aa40f5902a))) (q (q (w 0x209c184819084bf 0x18ac1728327111e 0x64606982c1102a 0x209c55d869d14d1) (w 0x223c2d98227081a 0x17f428e86070a3e 0xeac33c817102ba 0x9ac0ee81910696)) (q (w 0x18ac40a858d051a 0xc7c06980f50582 0x145a0c8c25f065a 0x19cc4ec83410f9a) (w 0xd6a12fc3ab0882 0x209c13082bf13c2 0x20542d985db0a9a 0x64407a82c10c56)))) (q (q (q (w 0xc9c33c85fc864f 0x18ac2c6825f03ba 0xeac133804d0512 0x1344019425f902a) (w 0xedc1308a690376 0x273c32383f7057e 0xd6c41387ad13ba 0x106419385fd0cc2)) (q (w 0x3d4160862b0b1a 0x20541d5831f0322 0xda418e41918956 0x2764019834102ae) (w 0x77436784410ce6 0x18ac1d5825f0322 0x13414488150b1a 0x188c413419184ce))) (q (q (w 0x29a43a589cf09ea 0xa9c31483af159e 0x118c08284170c56 0x205413b83670aa6) (w 0x6ee07a82c105ca 0x6ec12fc56b03b9 0x99c53682890322 0x29b20c8c31f0c56)) (q (w 0x77413381bb8ad6 0x644130c62b04e2 0xd6c4ef83ec8323 0xc9c13581dc864f) (w 0x153c53488270b66 0xb0431586290c46 0x118c172432781ea 0x97c40a876703ca))))) (q (q (q (q (w 0x29b41318367064e 0x98402682890c56 0xd9a0c8c19104ce 0xc3c153818b04c6) (w 0x2a6417281930036 0x1ebc3d689e313ba 0x99c07e835b009a 0x77407a82c10b66)) (q (w 0xcac2a785db104e 0x2b320c5c62b102a 0xc3c153843d08ca 0xeac22183390f56) (w 0x205419580f50582 0x97e20a8b388327 0xa2412f819305c9 0x3d416081dd0316))) (q (q (w 0x176c41385b3029a 0x18ac40a832b0a9e 0x297a07ac19104d6 0x205407a814d8bba) (w 0x62e104831081eb 0xca0c8c1b50aad 0x70a0c9c4d309ae 0x21443cb41b588e2)) (q (w 0x12f4188804f0b26 0x191c2d188150be6 0x2c6c0c542618702 0x10542f7418b8b46) (w 0x209c172883f0612 0xe8401943278c56 0xb041ab8a388663 0x18843148b97064e)))) (q (q (w 0x3d42c688150696 0x263c5b88260864f 0xb942a286130f5a 0x20fc5cb8233058a) (w 0xc6a130c62b01ea 0xb0211cc6630472 0x1dda18dc4151472 0x18041ca80a31512)) (w 0x209c1938a690446 0xb9418d862b0472 0x20541ab858d0696 0x473)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8892371098751414485046),(5,31240734963913968173390586858193028441040689954822),(6,120960709206221),(7,1144037462735388731),(8,72846599242925462586622112),(9,16644964472),(10,169328347734036),(11,9445872508951267344553),(12,544989436887842866),(13,1085491219550224520),(14,819744752983539863),(15,14647124667723489001476),(16,7140250009032021575736528674111565),(17,27808503967444253712728089),(22,16711950549),(23,314464578630037007611051024409),(24,4464508430439179403286),(25,13825851550),(26,1711436585058926669),(31,29319808815911281365385241),(32,873798943896756375),(33,1711436585058869325),(34,4259921471595435760967508242238928144956588038),(35,1342132618984276011),(36,17717067785),(38,11275534473),(42,120960573808661),(44,15089778950057228369924),(45,15906611389),(46,188572821504050),(47,3449173),(48,1711436585058607149),(49,16118796210822106865371530018479538180),(50,1387163114612867092),(51,138554371817629),(52,1013430876867567764),(53,13691617436),(61,14942214005766452543494),(62,15503056935),(63,136904634491092),(64,1396146124611698710),(65,959373385405841557),(66,131956026056794),(67,9150665994297548857451),(69,8523368657781697798295),(71,563016481123344469),(72,1720497661725335607),(76,1585320401323098129),(77,115153763410029925963710489),(78,1711436585125765173),(79,1720444883556900943),(80,563009331009069076),(81,106390158162085375443140688),(83,8458074317238877317863678712791044),(84,10182981076687983411221),(85,115465402853035462873514015),(88,819742003801809045),(89,14094609578827983323160),(90,100065961246871),(92,9777116656828877504516),(93,563016479713960013),(96,37783396371386501377007641),(99,8456454161),(100,9298167903037351207001),(101,1153044664272191577),(102,990910679572783257),(103,959378882964062357),(104,23575750731575332442406918),(108,11437553313092523515929),(113,15503990999),(114,12617996333166656790595),(115,127008694321367),(116,968380583385440407),(117,1040450275608412313),(118,16711999703),(119,16980582641),(120,968380583385489559),(121,968380584794800279),(122,1053969318679650413),(123,873787398823321755),(124,1486237360290619461),(125,4685914399168258334775),(127,933445177628180499065159213141),(128,206716306907221),(130,16711630906),(133,4612100382582012002324),(135,29621929590366439521796116),(141,13355929156956256428111),(142,69958675637457903765516631982135623684),(143,140204444491992),(146,14094708658021262049311),(147,841876001768709347782824009796),(148,106389936675054051826049053),(150,98967321714740),(152,1860056470931300383),(153,130857387352239),(154,1153025970023932053),(155,633893008114329787856862822552),(157,15436415097),(160,131956831846452),(162,210015244001311),(163,12617969311018801291286),(166,16175128783),(167,8855446080458801594504),(168,117572721930475793989894150),(170,1878060973500547109),(172,178126521458757),(173,1153024870512320663),(177,1121528257133895733),(179,15200531496286605164564),(180,93090940984534540164177970),(181,1396185707433091110),(183,9445818447611448107168),(187,633893006970622645338836811932),(189,14094708658021262073887),(191,1342104577746755623),(192,1387141674136035363),(193,9445881507351945937055),(194,314292731177193859994764824924717227140171976188936196),(195,128451984121095870547787811),(196,846827762958868537010020950038),(197,63475383197051540354212646686093139996),(198,188186834760201105790816354310),(200,1071983718196240553),(201,123710025162926),(204,39216972425023949205077171292744253602),(205,132507124900009),(207,1396185707433091094),(209,8523409194030192042191),(212,2089298664070889265111775794298884),(213,9372026982012914884704),(214,1071983718196175017),(215,194072191795292),(216,127008022798499),(218,309513422935809798527194284052),(219,1071983718196175011),(221,1053934680171028589),(222,12544348970109601751060),(224,38387859321729511548477495),(225,28413151358217949832331284),(227,116560783286356),(228,75264487748620720365281416),(229,9445818463005818855593),(234,6369414459848786694579663816376346),(237,127007418998942),(238,1135043461243666541),(240,1342130966160039973),(242,136905372418106),(243,1711436583985127484),(248,9445818463005818986669),(250,115461787683056913834795062),(252,594267440548985490276962680852),(254,8855491114250145751124),(255,37222724763337182764857828372394950711),(257,1153054011731837135),(259,1121528264114495640),(260,210015244501039),(261,229255355711538),(262,1153054011261845679),(263,1144034166481862739),(264,129208119836830),(265,9372026982013385425094),(267,12544200349672429731907),(268,15121510078609214046209153087049875460),(269,1711436584387567645),(270,16643334161),(271,63477574189989475275853967130708557890),(272,9445881516149381128361),(274,106389936675054052161806368),(284,70730683631434665131188333),(285,9445881514501254660270),(289,841825826218405933860268695589),(294,11363757328497979400217),(295,7140240110045289810226629250220064),(298,1878054926387961875),(300,170436516552711),(302,11437553315291882373142),(303,572023680512303191),(304,63475383454572992280540918322593374296),(306,1139534415213011092),(324,1053925884077907992),(326,13825990839),(339,1053958869426741332),(342,188185324230183448801647394820),(347,3791251922284464986053451287997968896386711556),(349,139104395952301),(350,16980213949),(352,1053959968938369110),(359,20770729053268071102268319071845089284),(361,115465033918149040544563231),(364,113262516986030),(365,856687454362116788695379697746),(370,1053965466496508000),(371,132506654728361),(372,1540348726211158023),(373,12618009845614873600022),(376,37782289566742077260603417),(377,1720444882751512638),(378,9445818463005818986657),(379,131955623788628),(382,3763473600043745951748),(384,16644964520),(387,9445818456959444811936),(388,70730425160826708067868759),(389,1153054007570063469),(390,11437373184502000967718),(392,579393721339162456438645964828),(395,1459212463857246274),(397,589330189383247245193706741849),(398,116561924366530),(400,138554572603516),(401,139654084231294),(402,1468220762757849154),(408,132505178325150),(410,8486475169087610273928),(414,126035128862783111315570779),(417,1878059874593202226),(421,1085497268072358046),(423,1135030266031145053),(424,240188176051530726641930371097),(425,11585118260682169860122),(427,132507192058014),(428,12986944728738331992133),(429,206716306907161),(432,1148550411634589855),(434,470968576149796767899684002923542193684484),(435,1053941277240696884),(436,9445746394416463519904),(438,1153054011731837097),(439,119988322814695694584037380),(440,32342234058941789287006258),(441,1040449725718061209),(442,210015244394575),(446,210470662604424519479910858758),(448,210015244378174),(449,9372067508909453508776),(450,9445818463006825767088),(451,9445809449759787311264),(452,51176981748308873930472464008756723716),(453,5111746643766348564519088959619178),(454,16711942363),(457,1711436583582212125),(459,11363577187812560371741),(460,132506655056025),(461,1747458233507364940),(462,1040445327134982280),(467,1153060609002676400),(470,762647233241855545310276395044),(480,16643334151),(483,242665567545643949252132880409),(487,1720444883825385534),(488,93090572013615471787393060),(489,4685909891718796730393),(495,103366625961301253300936735),(496,1153024870512328767),(498,16980582625),(500,65289853454970968830312599),(501,126455917781044),(502,1720444884026613847),(504,139104396091548),(505,569483248557709473859642834972),(509,6937123881317732750351399316504646),(512,1040454123899175063),(516,37782916801080430097506354),(532,981902378725433398),(534,140204444491991),(537,1139534415280119956),(539,1067481769648562348),(543,77379554481080115716661397),(546,136905372737689),(547,140204444623001),(550,208915598319661),(553,37782510941181760657334297),(558,1053968765031391334),(560,1720444883556614191),(561,75264265910247045510684725),(579,1947341606001797778061369811271684),(580,116559507824724),(585,132507057873052),(588,8892398125847408255189),(589,139103322218685),(593,3547447),(594,139103322218668),(595,139103053717676),(596,633902075796053851399305691310),(602,103366736637257697078992921),(604,12581102847218529484874),(610,15237582610421116452943),(612,122610245099694),(614,579387977797812130688010534940),(615,131956831862838),(620,140202833862830),(623,1080956278068961333),(626,1148540514956066990),(627,1144037465621479638),(628,12618009845614806229017),(629,1720444882952609847),(631,7707625162205517230153575222607876),(635,8855491124149307170868),(636,138554572242985),(637,1927594522087743541),(642,9408924975959052574910),(645,38388006945224995593953350),(647,8892389113150460780705),(648,4685936913868196036687),(649,314465182982266348834382077977),(662,1896072073475285042),(675,131956831617048),(681,16712081621),(684,139649252049017),(689,11363577188362450542617),(694,1711436585058967643),(700,140203907670231),(701,2341916595716227675152216090423849792861348126395499331588),(704,2040033),(716,963872587053187123),(719,14610172612439680614406),(720,16108011688),(724,9445818464107142848717),(737,1080992568865448047),(738,11437553330685313736729),(746,14020507397294648033377),(747,132507192090782),(748,2842939),(755,15237582628563058335823),(759,4686017981960090509367),(762,68623058633117540774133881577303752708),(763,1121510669713703080),(769,767598994579597709721581092902),(775,237501088940082),(778,17780270328602092265278209970992627716),(797,3481963),(806,76775940216086230847529086),(807,3514721),(808,103367622112505030739681305),(809,9408911461311745548457),(811,1387141674538803236),(812,6937208052172427477921447029653559),(814,127006881472551),(819,6896588785367528852765977432866898),(820,1085496718316200105),(829,1085491220020134048),(830,14351864145614343290884),(831,14499438098204019703812),(832,567654461237022866989639338716439488102406),(833,14647012050793696116740),(834,963886879764799528),(835,14794631044877875544068),(836,15089787958356128956422),(837,767587509710524379051856379942),(838,12544200349672563974212),(839,10330573032681254363144),(840,3514709),(841,3547445),(842,9445651802879423676575),(843,139104932864216),(844,187473309876274),(845,12617996332616766644249),(847,517250301749835605491336490396707723460612),(848,14610163604140780027908),(850,14942204997467551956996),(851,127243058301481241373081635),(852,1085491218543354009),(853,8456454202),(854,37782916783066031587999818),(855,126034132481866612198375459),(856,1711489362824749109),(857,1677910021),(859,38365611197765780921311502653806152128594427559940),(860,1117019715409215577),(861,127008090284230),(862,1039908020416364322709259640882),(863,13355938164705535516714),(864,1711436585461309493),(867,1387141124380139545),(868,132506923622439),(870,14351828114618972332050),(874,233103042428978),(875,84628054382816122173046792),(876,16710303751),(878,1008926177526521949),(879,227055728476210),(880,231453774987314),(881,235302065684530),(882,9445818456959444811989),(883,767599599042507517036168462398),(885,12618117933655130808342),(886,3186987),(887,3219755),(891,3514711),(892,127008022913177),(893,4464494904794943995929),(895,9445818464107209818285),(896,3449141),(899,153937533673477),(902,3449143),(904,4612172461069388365874),(905,3383611),(906,3416379),(910,3547451),(912,3187007),(913,193137688850243785514731831302),(914,140203505017047),(915,127008559906974),(916,3383643),(917,3514715),(919,3252549),(920,3187015),(922,102266796671027),(923,3219787),(924,138555109474428),(925,9150639029325103300719),(927,114856217842503288603115616),(928,1765472632016846924),(930,12765570287955625025562),(931,3416411),(932,229254751731762),(934,119861130461267),(935,563016481123270716),(936,1720444884228071518),(937,4605276765550311644441555680910001317462802438),(939,127008492937429),(941,98967321632820),(942,38387010757991321825665079),(944,1117015867118518361),(945,8855392002072592121945),(949,8892344074404938490016),(950,125731753624171893032935449),(956,29621892683356498238521369),(957,4686036005155968368732),(959,3416421),(960,3449189),(961,38387453497865138430525490),(963,3449191),(965,3383659),(966,3416427),(968,1153054011597381808),(970,314470019054511214022663528498),(973,140204713124056),(974,17114800281),(975,1040455223477985478),(976,188574365048917),(977,1040455223477985475),(978,1873567271356948535),(979,1148531167496405044),(980,8855401009271846862937),(984,1153054010724966576),(985,34897589212001704645165698500718380453272802607108),(986,77380144799410672119767247),(989,1387177408666705961),(990,131953475919924),(992,9298194943330571042877),(993,14351958748145626693636),(998,121510263562434),(999,9150593984536293089332),(1004,1117015867252736089),(1005,1153054010724966569),(1006,136355549446196),(1008,1085498367919530153),(1009,1711436585126027349),(1010,119858042642522),(1011,153941829156869),(1016,123709890928812),(1018,123709823819924),(1019,136354072313897),(1020,1711436585058967637),(1021,132506923622566),(1022,1085497264380436561),(1023,9372063005311704744025),(1024,841869957139629289039084060778),(1026,29622261658783013325389849),(1027,115460680752311702836215902),(1028,1148550411634335902),(1030,1153054011597389997),(1031,52177918696914427649436388845980712978),(1032,8634112177563251892320),(1034,131957099831405),(1036,37782916796577929981739082),(1038,115461271264297046370148446),(1040,544989436820758578),(1042,269893900405549592242462785540),(1043,1144052859521712237),(1045,8634085152667758051421),(1047,132506923622598),(1049,1080981572541161561),(1051,16712081633),(1053,14056981984153784983572),(1055,1135035761172521014),(1057,103366625961301252495564825),(1059,13909281932424078098512),(1061,122610043707528),(1063,1720444883556851791),(1065,3615931167705336832038),(1067,1139547060199948383),(1069,1144037465285902431),(1071,8265123247402617921620),(1073,14499523693536048365572),(1075,1008923976489754678),(1077,13691756731),(1079,117659019386966),(1081,140204444623061),(1083,16712081623),(1085,206716306890777),(1087,130857387614374),(1089,4612172457220829257748),(1091,1878069771338784859),(1093,1697925786176856155),(1094,936857587298926744),(1095,1148550411634589886),(1097,405370151186817093),(1099,9372081013107238641757),(1101,138554572243065),(1103,1008923978503487577),(1209,1117015867253227609),(1210,9298239979326844829757),(1211,136355549855864),(1212,16644964582),(1213,1720444884026318895),(1214,138555110064252),(1215,131956428709984),(1216,127008022913193),(1217,3121461),(1218,9372063005311704694879),(1219,14462598659850004201478),(1220,1582191371073917402547305542893572),(1221,1396146124410445846),(1222,1720444884026351671),(1223,3383607),(1224,3088695),(1225,9372026976514685665375),(1226,9372081019710214209631),(1227,16107503737),(1228,14499483139698522718212),(1229,11363577185613537116185),(1230,118210788794518),(1231,1032561981677167196013498253316),(1232,131956832206944),(1233,1387159816480661533),(1234,11437373172956055093273),(1235,3481957),(1236,8264952076524132671509),(1238,1053968770869780564),(1239,14351949740946371952644),(1240,1630363545428901930),(1241,13208440772759499882534),(1242,1630371791967707210),(1243,544987237797503046),(1245,100066833408054),(1246,544988887534731281),(1247,1387177408666705956),(1248,15503909030),(1249,11400502216552681480217),(1250,1080981572541087827),(1251,118211795796118),(1252,1531273906991308805),(1253,1144042955796766823),(1254,127008023158934),(1255,3383639),(1256,169336870682629),(1257,963869282814124084),(1258,229253677752355),(1259,84630415579556810804305928),(1260,136905372737749),(1261,1711436584387829820),(1262,3383679),(1265,3416405),(1266,16712081624),(1267,2793781),(1268,11585118262331840045082),(1269,25703686232),(1270,1860045475479511093),(1271,4686036005156035502171),(1272,1396149973305188374),(1273,4464526445387646124052),(1274,72543814291118502662439064),(1275,819721658540924933),(1276,15503507567),(1277,20871848024),(1278,3449175),(1279,8892402629996791333040),(1280,1148541614467752086),(1281,125736255201705019729961010),(1282,1720444883154198590),(1283,126458870571104),(1284,17181909207),(1285,140754200223957),(1286,126458065649748),(1287,7896161310237211942935),(1288,3416445),(1289,3121529),(1291,138549740404857),(1292,242664660703714292890232872985),(1293,130857387614403),(1294,3219739),(1295,130857386434599),(1296,76473450182446987371601979),(1297,3449209),(1298,120960776315085),(1299,102265856663610),(1300,1040455223880638614),(1301,3514649),(1302,139654083887225),(1303,138554573144173),(1304,139654621692030),(1305,3416373),(1306,104575662488404121520398365),(1307,206716306989081),(1308,15973802199),(1309,12765583798754507153434),(1310,1720444883154165822),(1311,1139540463198109884),(1312,1032479775090467379492092862519),(1313,1035951067718426709),(1314,1035951067718484009),(1315,2974043),(1316,3137917),(1317,4686036005156035461182),(1318,1139543212849496237),(1319,139653412798585),(1320,9335137998564702724284),(1321,14093884482798926389303),(1322,140203907670182),(1324,130857387474983),(1325,16644374641),(1326,132506252443801),(1328,17176050708345997873207242825958933713903949711578413439959044),(1329,92369178271768),(1330,139104327958586),(1331,1711436584052023349),(1332,1135035763588440154),(1333,119858042708058),(1334,1053934680170930216),(1336,1080925489730412631),(1337,4464553466435654311989),(1338,128655343509562),(1339,103366625961301253300871193),(1340,208915598762076),(1341,1153018272368025661),(1342,544987237797502998),(1344,102762273749971679968665625),(1345,115457101728133599696740407),(1346,14315015698961427202052),(1347,1040435979809530006),(1349,4464593998832300646453),(1350,9372026982009962094644),(1351,12544222869319833788441),(1352,7343049350197241128486661276581930),(1353,1148550411634155683),(1354,208915598762044),(1357,9298167937122211668057),(1358,837768498012119080),(1359,1117010369560379481),(1361,127006882062499),(1362,114857251058329798398672955),(1363,11363577184513824202777),(1364,76775644937549720843518036),(1365,29622150964808873643917362),(1366,1135024768069632083),(1367,15705358435),(1368,13872987494499381878886),(1369,209465488818270),(1370,3137847),(1372,11363577184513824161817),(1374,128654135664746),(1375,1144045712696983711),(1376,206716306989141),(1377,6937213013000561428338879849226322),(1379,14351918195407746891782),(1380,102762273731957281459183645),(1382,1085491220020134047),(1384,131956831363184),(1385,102266795630643),(1386,28685292827509674815923575552947507181664432521234),(1387,1153051809486839968),(1388,140202363011130),(1389,117659019452502),(1390,21103076649220553042591711637287256068),(1391,9372081019710080008285),(1392,138553901154425),(1393,114856808138313647308800092),(1394,1720444882482815007),(1395,15495828025202067570717),(1396,9298194964216057405525),(1397,126458065264724),(1398,127008492937366),(1399,136905304703000),(1400,132507124900016),(1401,117661972283475),(1402,240188780772717486579110027289),(1403,1040455223410819268),(1404,199567937781810),(1405,1720444883825385566),(1406,139654621102206),(1407,229255087276082),(1408,60153611234756722313895573175625154594),(1409,1711436585126076507),(1410,15973802055),(1411,15503056967),(1412,232759326963731764562383650841),(1413,1724175665335251888982071854546948),(1414,9298167939327274745951),(1415,136355549462582),(1416,12617996334815991488582),(1417,12618144953603694714950),(1418,1116992771199557683),(1419,11363757328498918924313),(1420,1720444883153936415),(1421,1720444883153903647),(1422,9298167937128117018710),(1423,12544200349672429731917),(1424,1711436584051974173),(1425,1711436584387518493),(1426,1008923978503028819),(1427,4422095186340148551044211126485077),(1428,77380144799411771899748512),(1429,963886874597425235),(1430,98967321780276),(1432,1153044112771252383),(1433,131955623403604),(1434,1751954682080706564),(1435,131956832108628),(1438,1878054926186668085),(1439,9298167939327274491990),(1440,15121652085187000624538223610226065412),(1441,127248593063336578107744306),(1443,188180185373013794954013704196),(1444,12617996333166656921622),(1445,136904230830134),(1446,8265105217605241397306),(1448,1121519458490966101),(1449,9298240000219713241181),(1450,6896781869252390920163110875971604),(1451,126035128795223068785655858),(1452,140204644991034),(1453,132506923622615),(1454,9371986444118308610261),(1455,9298167936026860560442),(1456,17181909145),(1457,140202094854230),(1458,8855274923878597517424),(1461,1878059874324602930),(1463,17181909205),(1464,14094708658021262049327),(1466,139654687866934),(1467,4612231013361833697333),(1468,138555176222774),(1469,115465402853035462873514063),(1470,128654135730282),(1471,9298212978621948969053),(1473,100066833342518),(1474,139653412798505),(1475,6198790602642570936341),(1476,12544200349672429494291),(1477,1080963977401770035),(1478,1860016886230859798),(1479,31057991499217333532818073915550196949525066727428),(1480,954862088324022309),(1481,136355146301539),(1482,128654940856372),(1483,1053944575775580218),(1484,138554169589859),(1485,8265096208206829166646),(1486,138549740404849),(1489,11585118262331840045098),(1490,9445818456959444811991),(1492,132506252460185),(1494,684613670324084753),(1495,208915598368813),(1496,208915598680141),(1497,1008908583192756275),(1500,1860040527677186101),(1501,8264952076525810425908),(1502,102762273731957281123762196),(1505,92362533806097),(1506,6896573926458951659654898766200886),(1507,8855473100950074122326),(1508,8855391985029557723223),(1512,1878069771338743868),(1514,29622077177831479294066738),(1515,123156577525856),(1516,139649252049009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474192 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8410182f90c01 0x16341ab82390066 0x2dec0c54203902a 0x288c4ee864f15ce) (w 0x12c423587ad0f6e 0x3d441f86130317 0x98211cc31b0c56 0x184c3d689dd0c52)) (q (w 0x8e4534831b09e6 0x211c30942398c56 0x17f4255846b072a 0x1884331836114d2) (w 0x18ac18d8239104e 0x8e610188150b1a 0x17f2130c4db06c1 0xc6e33c82f98756))) (q (q (w 0x20542c6823905ca 0x8a41d586068473 0x163433c81bb064f 0x18a45cb41bb902a) (w 0x62c4ee8a69131a 0x20fc309862b0f5a 0x176c41385b301ea 0xb9431588150472)) (q (w 0xdcc153418b8376 0x105420d82890582 0x6ec172818b0842 0x8c144418b8406) (w 0x79423882a3088a 0xa9c1b387350582 0x276413b842d0c46 0x7743108a6901ea)))) (q (q (q (w 0x8e40a862b0316 0x118c0ddc27706cd 0x794315818b03ba 0x77401182e50c46) (w 0x8e40a862b0316 0x79640a858d05f1 0xe341a7830915e9 0x28245b782c1054e)) (q (w 0x3d441f818b03ba 0x6ec14482e50c56 0x18ac413818b03ba 0x62c5b081dc8377) (w 0x8c0f281bb0c56 0x62c0ee88150cea 0x9fc0ee40238c56 0xf6a0ddc62b0316))) (q (q (w 0x11c41d88ab90a82 0x20fc11582a70186 0x77413b836701ea 0x1c0402f862b0316) (w 0xb9427482c083cb 0x27f40f289d91416 0x205433a80f5107e 0x796315818b03ba)) (q (w 0xc445058393054d 0xfb426082cb0582 0x1f143e986430c8a 0xd9c0dd828903ca) (w 0x168c53482770cea 0x4fc2d9818b03ba 0x8c2ed882706ae 0x18ac07a883f102a))))) (q (q (q (q (w 0x263431481048377 0x209c2d9818b03ba 0x20fc40a80230bb6 0x8e0dd862b01ea) (w 0x18ac0c5855303b9 0x2a9c15341bb902a 0x1c0413e8a6d0376 0xd9c11580230fa6)) (q (w 0x20fc0c581dd04ee 0xa22011c62b01ea 0x62c0ee802304fe 0x157c4aa40238c56) (w 0x9f453680230b26 0x62e37f87f081eb 0x2c82011c02308b9 0x1fc437241bb88ee))) (q (q (w 0x80e33c832683cb 0x1b32011c55d0045 0x50c0568a850516 0x89404c874908b2) (w 0x10541db83f90252 0x138c27240ad8e8e 0x18c40f680ac8253 0x1edc50889cf0c9e)) (q (w 0x12b423587af0f5a 0x8c07a81dc815b 0x188c08240f58c56 0x20642bf87108287) (w 0x1a7a0f6c46b076e 0x8963e287d31636 0x2d9408284df0259 0x8e631f800e825b)))) (q (q (q (w 0xa2645680c31235 0x1de2145c61f155d 0x2e2c37042a7876e 0x47e220811e8583) (w 0x25fc21085671169 0xc2623d835085cb 0x15642ae864d12b9 0x6ac4c643118c22)) (q (w 0x158a193c8f712a6 0x16d44b143618546 0x25721b3c95b12d2 0x16dc49f43739396) (w 0x9f455e43dd9282 0x9fc103442d8b6e 0xff2220c5c3087b 0x1c344fe8081143e))) (q (q (w 0x9ac47e822501ba 0x224440988550b66 0x264c5468aef082e 0xb40d584411266) (w 0x10b42e1895f0c7e 0x244431489408103 0x20613b80808883 0xd8416287010d79)) (q (w 0x18ac082897503f2 0x7e6577822b0186 0x11c401782071265 0x23f40fc862907ba) (w 0x257c13f85c304d6 0x2bbc31f8277151a 0xbe04081fd085a 0x24cc13e804d0391)))))) (q (q (q (q (q (w 0x6ac20e841703fa 0x170c31f840d0d2e 0xbc4b48aef04fe 0x16cc51c4081885a) (w 0x29920fcc5c30393 0xfe43af84a3033e 0x24cc06e84bf076e 0x9ac47e808103f2)) (q (w 0xbc4b4861b07ba 0x2f42017c42d15de 0x13a450c87590ae6 0x4144ba826b11fa) (w 0x105c25683b70c46 0x25342358aef1266 0x25a43108941023e 0x114c49140818c2e))) (q (q (w 0x188c32f81051416 0x2534310894115de 0x185c4b488e7023e 0xbc4b582770102) (w 0x194c3ab408192be 0x11ac2da893c83f3 0x2020fec8111056 0x81e14088cb0ad2)) (q (w 0x81c1b0c55b0101 0x247c5058bc6840f 0x81c458856309d2 0x2a943e2870113fa) (w 0x41427b87c111f2 0x188c32f827704d6 0x7f41b08955127a 0x47c40886210c56)))) (q (q (q (w 0x7f6040802f06e6 0xdcc0fe861706cd 0x10f40fec02f0102 0x27f417e83f6840f) (w 0x20643e28237046a 0xd862568b0303da 0xd9e19082811171 0x2e721b9c27711d5)) (q (w 0x19621eec8eb04f2 0xc843a482810eb2 0xa0648083dd0456 0x2e64140841706cd) (w 0x2041038b0d12a2 0xbc13e8bd88503 0xa0614086170102 0xedc21d879b1289))) (q (q (w 0xbc140820f15e6 0x186c4b8420f840e 0x9ac10742818c42 0xd82107c02f0502) (w 0x2dbc06588bf076e 0x188432f826b118e 0x1fac46688d50b22 0x81c10785690a8a)) (q (w 0x206017808103fa 0x238448e82f1115d 0x4145b780cb16c2 0x188c32f82771276) (w 0x81c04081ab0c42 0x22aa040c27d041e 0x237448c827f05e2 0x9dc0828b6f0196))))) (q (q (q (q (w 0x188449586230cbe 0x204103802f1272 0xbc040893916c6 0x9f41914081840e) (w 0xbc040811f0197 0x36c06b89888103 0x23404484f081af 0x6ae41b8322811b)) (q (w 0x2bcc184822b16e9 0x3bc2a989711252 0x6ac4a988bb0196 0x235413b88ed032a) (w 0x9fc4fa40cb84fe 0x2824197842f0cea 0x23545c281ab0196 0x6ae52487e28197))) (q (q (w 0xe2a0fecb570fa1 0xbe0178a2f0ef6 0x1d5c4e6815d0039 0x32e13e80ca803b) (w 0x267a103c6211089 0x1d2441187df0a4e 0x11c1a9420f845a 0x83c36886f10232)) (q (w 0x1bc036804f0e2a 0x8b43a48a11013a 0x2f429c824a808f 0x2745198749008e) (w 0x8b415184711422 0x11c1e58246808f 0x299c51982a3045a 0x189401140479422)))) (q (q (q (w 0x272107ca11013a 0x1ac403442818a72 0xa043a483b710fa 0x11c43c822d137e) (w 0x22044ed88851466 0x11e1518a11041e 0x114400f86f103a9 0x14e43a486251102)) (q (w 0x2743188a950046 0x208c3ef87151422 0x2dc028824b031e 0x28cc151822d008e) (w 0x1a650886c0808f 0x28cc4df827d1785 0x3d2023c047112a 0x2e1c5c8420f8ae2))) (q (q (w 0x91c4df823d0f76 0x9fc13e82a3045a 0x189407a424b9466 0x26fa140ca11013a) (w 0x9f446343099466 0x276c1408309032a 0x2322140ca110546 0xa0432b819504fa)) (q (w 0x92a140ca330546 0x32c0b1828113b2 0xa0630f80f482c7 0x58c190ca11013a) (w 0x7c0be835282c7 0x205c4c4432388a2 0x83c04e435390b2 0x7845d1420f9422))))))) (q (q (q (q (q (q (w 0x8b4191815483c3 0xa8c318809d0e2a 0x11c23b86a11422 0xa8c31883630052) (w 0xc24508809d03d6 0x1410781d482ab 0xf2c243815508a2 0x13cc38a8a33048e)) (q (w 0x1d240f586a50dea 0x18c404e83630a72 0xc240148a110546 0x2bc2107c22d008e) (w 0x2a5456a43238b66 0x1cc002884913b6 0x52c0f040038006 0x754057811900ea))) (q (q (w 0x1b4c38a822d152a 0xa435286f50d0e 0xa8c3188363008e 0xc24508809d03d6) (w 0xa5c1648118800b 0x14004817d0522 0x14e43a4800302aa 0x1a9436986f5041e)) (q (w 0x11c38a822d0d0e 0xd8c18481eb0052 0x284404e82a30c62 0x284415186311346) (w 0x114400240039466 0x1c545d189e902fa 0x284415186310612 0xa8c4d1863080e7)))) (q (q (q (w 0x19ea03aca331422 0x80c02d80af886a 0x2b341ab8a4e82ab 0x11940618929086a) (w 0x163413d86331176 0x8b412382030336 0x25bc034896b1466 0xc1518a1102c6)) (q (w 0x5f440740698642 0x1d2403980050012 0xd8c34385390da6 0x276c04e863103d6) (w 0x2844151822d12a6 0xc2401480470e2a 0x1a403a83210006 0x143dd88d4800b))) (q (q (w 0x1651983210006 0x2603587f11449 0x32c4b783111461 0x1a60658a308053) (w 0x5c428a85d713fd 0x1d6127850080e7 0x8720b1c0cb15f9 0x15a4448417d81de)) (q (w 0x7120bec17d03ab 0x25e0ca80970126 0x1ba4023862710e9 0x22643fd819d012e) (w 0x9dc0ea886d02fa 0x3740844047843a 0x11ec0d78098812f 0x2dbc43e8879081e))))) (q (q (q (q (w 0x22642c986751412 0x224441b80ef110a 0x1c402784cd0ad2 0x144029806d00de) (w 0xf8a023c21d008e 0x157c1f940998632 0x1c40278053008e 0x11e036806f00a2)) (q (w 0x31a027c5671121 0x21a2028c4ad096e 0x275a029c04704ce 0x1444de406d81a6) (w 0x24c04a809680a3 0xaf2029c05310e2 0x5e10180170b5a 0x5c40c1805b0a39))) (q (q (w 0x80c11485e10066 0xeac11084d90336 0x11c0cd886880df 0x147c26b887c80e3) (w 0x28a204bc40d0832 0x424255887d01a6 0x2774515864300a6 0x25c30987ad0f6e)) (q (w 0x16cc13d817110ca 0xeac049809500e2 0x15744448a55113a 0x14e33c804710d2) (w 0x222402983570aa1 0x142027c04f0aba 0x270443e4051882a 0x2224027888500a2)))) (q (q (q (w 0x12543b5404f8aba 0x1c61d1803280a7 0x31e1d187b10a2d 0x12ac20689eb0c85) (w 0x16cc2fc80110a42 0x18bc53d86448023 0x1ebc3d68a1113ba 0x11c00b88688213)) (q (w 0x5f62b388910cda 0x42443280970c25 0x15342c681710d52 0x80c44e85b306ae) (w 0x8a433c806f0336 0x21a41d5817d1132 0x1574444804f008e 0x26f2027c5671122))) (q (q (w 0x109425580eb175a 0x14443e832f0eae 0x1574444804f110a 0x102c218806c812f) (w 0x1edc2558a2b0806 0x21e420d8613137a 0x14443e832f012e 0x15744448093012a)) (q (w 0x21a2027c04f110a 0x13c44a804704fa 0x13e5828b12808f 0x11c01280b90091) (w 0x1262418b1e804b 0x6d2028c4171611 0x3bc4a1406d897e 0x274c47040939282)))))) (q (q (q (q (q (w 0x82412985f4812b 0x37c4ee85e70c8e 0x25e02389cf0dd6 0x216205cc23506dd) (w 0x47c42440df8aba 0x5f625f84ad0196 0x157c0c1c27d1059 0x15a40c140df81be)) (q (w 0x60c33a88548307 0x81c43041839412 0xf41fe82eb096e 0x14441a41af8072) (w 0xf413f826b1052 0x212443084b70076 0x20c2028c1831082 0x20a2028c05104ee))) (q (q (w 0x2dbc41e8a8f16c2 0x9dc32f88451062 0x1d2c42480510c42 0x30c209810680a3) (w 0x9fc418883d1052 0x1b0c0288277005a 0x60c42080370072 0xba420986d8806f)) (q (w 0x210401b89cf107a 0x20d2028c02d0306 0x1834414825b04e2 0x12dc0d783ff082e) (w 0x210401d8039007a 0xdc4e7898f0306 0xffa028c0511092 0x188442283b702fa)))) (q (q (q (w 0xe401e805110c2 0xdc4e781831082 0x10443d082e8806f 0xfbc41e803710b2) (w 0xcbc21880ea807b 0x21744458ac080a3 0x1884422883d0c2e 0xdc42c872510a2)) (q (w 0x37c426803d1082 0x212426a80e681d7 0x210406f884d01d6 0xdc1e0403d807a) (w 0x20b20bec82d01d7 0x104417441838ad6 0x71601b88591082 0x216402881011081))) (q (q (w 0x37c426883d006e 0x7562b388548203 0x1eb44e780510389 0x40441e80df109a) (w 0x66c26b83568203 0x273c0e281e181ce 0x20f406f884d0f5a 0x107c30980eb105a)) (q (w 0xdc42c81011052 0x187441c41eb907a 0x99c41a825d040f 0x2d6c42887f910ba) (w 0x28444c789cf038a 0xec01c87af0f5a 0x212401e8861107a 0x2134075882d03d6))))) (q (q (q (q (w 0x20a420f861301be 0x20f401b88590202 0xdc2b38858807b 0x210201ec03d10aa) (w 0x10844fd410180a2 0x81a0e2c03710b2 0x98c41a825b0466 0x20a40e2803b0072)) (q (w 0x99c0c1403984ea 0x40201dc03710b2 0x216406f884d082a 0x6bc08041c5806e) (w 0x40606f884d038a 0x1ee40808a371051 0x96438784a30dee 0x216401c88310076))) (q (q (w 0x5c42a4039806e 0x19c401b88590ace 0x3ac41680391092 0x10840e288288073) (w 0xee01b88590c26 0x554080cb310a3d 0xeac0cd835702e2 0x37c42682290cf2)) (q (w 0x5560ea803d086a 0x3ac416803b1092 0x216201dc03710b2 0x3ae0be803702aa) (w 0xdc42c8415035d 0x212401d87ad139e 0x6b40c1415581d6 0x132443086430b66)))) (q (q (q (w 0x284458188450c42 0xec3d689dd0f5e 0xe442e80eb1092 0x12ac197803710b2) (w 0x21340aa88410eae 0x215201dc03d01be 0x2134011859d16b6 0x217401b885901be)) (q (w 0x55401d88410072 0xde13d813a8047 0xec4233841b13e5 0x82457380448073) (w 0x94c1fc403b8046 0xf630684b7147a 0x2322022cbc91265 0x2c5448940df948a))) (q (q (w 0x55625f851281d7 0x33c3fa417d876e 0x10dc28e40cf8fe2 0x6be221888c8307) (w 0x716011804706c9 0x75602380230d3d 0x26620f5c0471509 0x11c3504207808e)) (q (w 0x1660238058841f 0x1a1a10ec0470d49 0x11c03d4221808e 0x11c344407b8046) (w 0x8c563424f8046 0x11c2cf4253808e 0x11c4c342598046 0x8c33e425d8046)))))))) (q (q (q (q (q (q (q (w 0xba6011868284e3 0xbae01180471681 0xc2602380230d6d 0x1eca188c0230cfd) (w 0x8c06843198046 0x8c023857a81a3 0xd8602384868643 0xd8e023802315b9)) (q (w 0xd960238023171d 0x218a1b3c023135d 0x11c1be436f8046 0x11c0c6437d8046) (w 0x11c167418d8046 0x7e011801e859f 0xe2e01180470ea5 0x20920d4c0470351))) (q (q (w 0x11c0a843c1808e 0x8c59a41518046 0x8c023821887bb 0x11c01182b68433) (w 0xab602382ac856f 0x1f0a08ec0230239 0x11c03143f38046 0x8c0238a6080c7)) (q (w 0xff602384ee87ef 0xffe01180471615 0x2e01180470015 0x102e01180470d01) (w 0x61601180470309 0x1c8a1c4c0470711 0x1852207c023008e 0x89220bc0470046)))) (q (q (q (w 0x35a112c023008e 0x29a06bc023008e 0x2d1a053c023008e 0x11c1a9442d808e) (w 0x25e0118096808f 0x7aa011c0230171 0x9c40f540b984a6 0x115c27583fc86a7)) (q (w 0x1d943e287d308b2 0xee3bb803a87fb 0x83a218c13f022d 0x117c22d801f08da) (w 0x111651a84168877 0x261425686211285 0x2582228c94f126a 0x3d43164087810e))) (q (q (w 0xd86097836088a7 0x11764588419125d 0x2542043c081010d 0x2422231c9370846) (w 0x1cdc12e44778c3a 0x128e0e88218890f 0xf9a260ca711265 0x121c1a640838106)) (q (w 0x73c0e68416890f 0x27342ee8400839f 0x28fa200ca390eae 0x157449e44c9857a) (w 0x136e13b88de899b 0x50e3e28a670285 0x24a096c2770259 0x9f43f244dd8fca))))) (q (q (q (q (w 0x156c21e893c89bf 0x22b2271c8771282 0x9dc46f8af504fe 0xf0c1a7826b11ea) (w 0x138c49584f310b6 0x137613e861109ba 0x2502271c5bf04b9 0x137448d84df0aa6)) (q (w 0x1f9441b894089bb 0x137613e84dd1276 0xd44311826b15a5 0xd3c48d893b032a) (w 0x1d3408f86110126 0x111c45688731412 0x250426e88c70cb6 0x24e26d827d0fca))) (q (q (w 0xcfa1a8c8c70fee 0x2b6a196c32d0742 0x18443ec83a184f6 0x136e0698b8c888f) (w 0x2324308827b0fb1 0x1aa20ac447082a 0x15ac20a40cd819a 0x111e25083f0882b)) (q (w 0x10fe1d5843f07e1 0x212a26ec5670f51 0x55c0468033021a 0x105420685210a2e) (w 0x84c4bc408d89ba 0x10fc046839f066e 0x184430d861907c6 0x105430b8497081a)))) (q (q (q (w 0x125c51f408d8c6a 0x1c9a046c08d082a 0x4363ab832f09c2 0x55e44782e31011) (w 0x12b406586210125 0x2f5c4378213896e 0x232410988c485c7 0x2524109892e873f)) (q (w 0x2f406283528427 0x10fe260894c817b 0xb8a260c6ef04b9 0x412171c43f04fa) (w 0x157c10942398472 0x12ac13e839f02ae 0xe3442d41578196 0x55e17181570c7e))) (q (q (w 0x47c4a88af506e5 0x24dc5b088b916f2 0x28241a78927161a 0x197c08f862116de) (w 0x13e413e88d28427 0xdd4129839a85c7 0xdce2a982e2869f 0x11621bac42713c9)) (q (w 0x17c23983d70242 0xe363e887470fa6 0x1a341eb83130815 0x1d644fe89e30fa6) (w 0x18a413e812c8737 0x104c2898062825b 0x20dc4a8899516f2 0x22e45048937155a)))))) (q (q (q (q (q (w 0x25c440d827f0cea 0xdcc13b88eb124e 0xd4a031c21305c6 0x7361a48345039a) (w 0x2d2a109c61d00c5 0xb8e13f88af14ee 0x92c3ac827f113e 0x18a413b810511c2)) (q (w 0xf0c5928157125a 0x1d2c4e782e28497 0x9fc13b89a9037a 0x24c5928157125a) (w 0x24b45a883c30496 0x4b4065424b90ee 0x10f2096c24b0c42 0x9fc0ff42e38496))) (q (q (w 0x232413c826f11ee 0x253417181570ad2 0xec41e186dd0496 0x92c4d0812d0126) (w 0xf0c315802e825b 0x2c9a017c12d08f6 0x189c07a41ff8a16 0x7b20ffc31f03fe)) (q (w 0x2f144008643007a 0x1efc02f89fd13ba 0x3d42298b270f8a 0x24c3a681ff105e) (w 0x3c44f81050c52 0xf0c23d827704fe 0x55c13e812d0196 0x9dc3138238807b)))) (q (q (q (w 0x32c0ab803d005e 0x220a017c0ed04fa 0x30c1e3803f0a72 0xec423d8547083a) (w 0x50413f84cf0456 0xf0c03f809304ee 0xfe3138452807b 0x4b401788770079)) (q (w 0x7fe06180a6807b 0x18b40f38bb10782 0x17c50889c907ae 0x11ec3e987d1071a) (w 0x96211cc4b10762 0x2dec2918b1b023a 0x193c3338bc51392 0xec43e287c900be))) (q (q (w 0x12c410483c3113e 0x227c0828239007e 0x11ec13b827f001e 0x4b413e80cb0126) (w 0xf0c017807f007a 0x2045598452805f 0x2940908116807b 0x1fe4ee8648807f)) (q (w 0x103a017c26b005d 0x82404f84590296 0x12c44ee87290c8e 0x45e3ce802e814b) (w 0x10bc197865b029d 0xbc08b804d1412 0x2a3c46e411d84fa 0x17dc18f83fb1156))))) (q (q (q (q (w 0xf5427f830f072a 0x1f2402f89fd0c9e 0x4b423d85d50f8a 0x55c31080930762) (w 0x45c1e1811d113e 0x187c07a827704fa 0x1d6a08bc26b005e 0x47608b88e304fa)) (q (w 0x4b423d86e10285 0xbc31080930762 0x4b43118ad2825b 0x45c135802f0516) (w 0xbe2c08277023a 0x1b7c348853707b5 0x45e12486fd0e0a 0xd208ec1ab05e5))) (q (q (w 0xaec066403588fe 0x5d424b843900a6 0x33652684a480a7 0x2aa096c3ab0cf6) (w 0x1edc32787ad13ba 0xd1423784568157 0x1f145118a368287 0x53e4ad89491606)) (q (w 0x101a0d5c22b1315 0xcbc55187a301e6 0xd741e040f38856 0x13fc31686310632) (w 0x1ddc3e287d315ce 0xbc2a988f08473 0x2e0a125c0ef1202 0x92e12588fd04fa)))) (q (q (q (w 0x11ac58182db0159 0x9be3d787471422 0x184a13cca1108a5 0x11ac22b834504de) (w 0x1ca443384290fe6 0x92c47f862111ea 0x2402137c8f711e6 0x2c3a137c26f0c2e)) (q (w 0x9bc47d428b8496 0x288c055803a84df 0x24c2b389428077 0x24c2ae894285b7) (w 0x24c042894285c7 0x4ae09582ac8633 0xb621aec5a3040d 0x66c46342d785ae))) (q (q (w 0x250404989430ad6 0x8ac5b842d985b6 0x19e459484c886e7 0x250c1018a6a871b) (w 0xd5c26643958126 0xb64049894302e2 0xbec10a8032873f 0xe1c28f805b1662)) (q (w 0x184c206839f0a42 0x250c31687c51446 0x17ec2c686790126 0xe1e16c83950bf2) (w 0x8540af83910065 0x12740b982fb0a3a 0x19e42d683f1057a 0x421e0c5f90bf6))))))) (q (q (q (q (q (q (w 0x19e40498943073e 0xf044a2838708ca 0x1362008c2d9072a 0xb6400889470bc6) (w 0x441cf851c8023 0xf044a2838708ca 0xb6433c83950bf2 0x64449e40118632)) (q (w 0x250c2b5855d118e 0x21fc49e41918126 0xb6604989430aba 0x1052041c0990105) (w 0x4404989430eae 0xc660a8898c8133 0xe1e2cd82a50e9d 0x250c2b58273118d))) (q (q (w 0x189c48443958126 0x23d41338a6a873f 0x106c04c891a87f7 0x4449d80931286) (w 0x101e00789088133 0x24f42b58981118d 0x102e049894305c6 0xdbc00a80510511)) (q (w 0x8ac5b8874904ba 0x200c292840b11ea 0x1ebc51982e3127a 0x184c3d6898f13ba) (w 0x24c4a1839511be 0x12f430c893f1236 0x216c49d89470976 0x12ac04c80110c2e)))) (q (q (q (w 0x216c3ab82e3127a 0xb8c49e84ab0c2e 0x17bc23b42898022 0xa24049894311ea) (w 0x24f430b89470132 0x99c203440b85c6 0x185c1ca80110c3a 0x17bc47a44078816)) (q (w 0xad413384211212 0x8a413d8b31115a 0x250c008893b06a2 0x185c4a382890126) (w 0x29aa144c66f080e 0x19bc14484ed0fb6 0x250c00882db1282 0xa2620386170126))) (q (q (w 0x184c3d7800515b1 0xe5446f841509ce 0x4414489451286 0x6cc16c42b58126) (w 0x24c4a1856b118e 0x24f415a81290bda 0x136c3d6412985c6 0x22b448d8a37138e)) (q (w 0x23d407a8051011e 0x2140c8819d105e 0x13b4199839105b2 0x24ec4a182b50252) (w 0xb8c49e839511be 0x24c0088289128a 0x2d6c112893e8253 0x188c4a384e70c86))))) (q (q (q (q (w 0x288c00289dd1212 0x22b451b87af0f5a 0x231c543827b11ea 0x250c401856b010a) (w 0x24f41ca88df1276 0x44144894505c6 0x5740af84ab0126 0x75432140858252)) (q (w 0x1ebc3d68a1113ba 0x1ebc002839e8253 0x24f404280990c26 0x2514049894305c6) (w 0x5761ca88df0512 0x57e09484bb04b9 0x27740af8b1b07f5 0xd403082070f5a))) (q (q (w 0x5745918803127e 0x1ebc508839511be 0x24f404280990c26 0xa244a2894305c6) (w 0x46008893b0126 0x2774008837307f5 0x26430987ad131e 0x250c171893d010a)) (q (w 0x1aac1ca88df0126 0x26430987af000a 0x24f41448945010a 0x250c1ca88df05c6) (w 0x8c417440118126 0x2161ac8316806b 0x22ea049c2070e81 0x184c20a842100a2)))) (q (q (q (w 0xd241a283528133 0x57e065896e82bb 0x2cda0c8c1051225 0xfe20d9c063005e) (w 0xbda02ec3b700ba 0xcf43ac41d5838e 0x22a45078a7700ba 0x18c48e885f113e)) (q (w 0x754077883704fe 0x246413b88db0456 0x44135824b0e9a 0x3b431389210c52) (w 0x754017821283ab 0x896314801083ab 0xb02016c02d03a9 0x1f4c47083b70a4a))) (q (q (w 0x190c4f78b3f1056 0x4432f80cb007a 0x189c040827d04d6 0xb4031815704ee) (w 0x18a40ea8b6f01da 0x154c0ea402d8c3a 0x37402e402d805a 0xb407a8212807b)) (q (w 0x9f42d0802d8c4e 0x28320eac3750103 0x18c017802d04fa 0x7560ea808101de) (w 0x74a109c61702bd 0xb40a041d38982 0x154c46d414184ee 0x3bc031802f04ee)))))) (q (q (q (q (q (w 0x154c04040ef8282 0x1c2c13f868a8283 0x18a43a689ad0e92 0x75431381a50282) (w 0x18c017822b005a 0x3bc135824b0c3a 0x3bc2a9891e81df 0x1874031802f005a)) (q (w 0x154c461402d8102 0x18c017827d005a 0x42016c0810c3a 0x44c14a40818c4a) (w 0x50630b806281df 0xec40d2c61b0021 0x16140e7858283ab 0x10ec234845a839f))) (q (q (w 0xa26310801084ff 0x1b8406d878f039d 0x9fa06dc3b700ba 0x143ac42198432) (w 0x46603b8118852b 0x197c13e82770705 0xad6016858116de 0x9f413b83e5001d)) (q (w 0xb408281b30583 0x20dc00740ed81da 0x414076827d04ee 0xb0408240ed805a) (w 0x9dc46d41b3805a 0x247452987d1000a 0x2464065802d020a 0x2aa2065c2b5005e)))) (q (q (q (w 0x32c13e883704ee 0x92c0d98063005e 0x9ac15a80ed005a 0x236c14a8a7680c7) (w 0xbc0ab89191152 0x50444f802d020a 0x18fc5798277023e 0xad432f8b611412)) (q (w 0x9ac125402d80c6 0xbe4be802d805a 0x1ce2031c24f0f31 0xe9419d40cb805a) (w 0x416016830081db 0x47e293852907ed 0x23820a0c3b70e21 0x6420abc8eb08d6))) (q (q (w 0xb44bc41b38c4e 0x9ae01689588497 0x23a213bc02d116d 0xb4492427d805a) (w 0xad60168972852b 0x25b2160c02d1269 0xb44b342d9805a 0xb8e01688fe85b7)) (q (w 0x205a17bc02d12c1 0xb44a74301805a 0xcce01688d0862f 0x1f6219dc02d10ad) (w 0xb43e7433d805a 0xd4601687dc868b 0x2a7a1acc02d0ffd 0xb44bb4375805a))))) (q (q (q (q (w 0xe460168b428707 0x296a0eec02d03b9 0xb43b04395805a 0xe9601686b8873f) (w 0x4a1f2c02d0c99 0xb45c94013805a 0x11e016804687ef 0x1142075c02d01d5)) (q (w 0xb439d43f9805a 0x13ac00187d0805b 0xfee2ae8ab08007 0x9f2074c0e91339) (w 0x2a6c16c44079776 0x104e59982948817 0xb6a1f2c61f07c9 0x1174135441d8ec6))) (q (q (w 0x3624f800c884f 0xb62214c9f70601 0x3cc00340c98192 0x5e3388016800f) (w 0xffa037c66300dd 0x1acc06b402b8056 0x6be0d7833881af 0x50a013c0270179)) (q (w 0x10d400440bd8762 0x30620f80c08013 0xe22086c10d16b9 0xedc1cd40018002) (w 0x47e305811e8287 0x4219cc48b0021 0x123c0084389891a 0xffe24880108737)))) (q (q (q (w 0x42217c4cb0021 0x1124273401189a2 0x10ee22484ec8873 0x5a20d1c4d30345) (w 0x12dc07f41698c16 0x6117800081ff 0x6120a1c4bf0285 0x182408f41858c16)) (q (w 0x2763df809c823f 0x6441fb83b710a5 0x60a21ec2c105c6 0x18142fe82ed044e) (w 0x199430f85e10746 0xd4417084d90f4e 0x83426c888e8307 0x19942b288e30756))) (q (q (w 0x60e13e818306a2 0xd440c1806f1179 0x23ac0ab84528307 0x187c3d78a110c2e) (w 0x238a170c2890306 0x101c1a2855d00a2 0xb840c1827d0c26 0xb644db89268307)) (q (w 0x3d406542e1926e 0xbdc2c782da85db 0x8ee330823a8893 0x772228c55f0665) (w 0x3bc0a8445d8c2e 0x44405c40ef8aee 0x172c2ba845b0226 0xef410c40b98b92))))))))) (q (q (q (q (q (q (q (q (w 0x8662c5845703a2 0x115630684550531 0xaf2234c61d0321 0x69422e8439001a) (w 0x10ea21cc1dd052a 0x129c11383851662 0x11742c684390c7a 0x112414a81a50cde)) (q (w 0x9ec1f4438583ba 0x114413381cb066e 0x72e21284050806 0x1e520bbc28d02ed) (w 0x5dc17183e981d6 0x14940e582c1076e 0x18740c881a50676 0x129c11384a104d6))) (q (q (w 0x89c3c8866f0c7a 0x5de337863d094e 0x89c0bb80890951 0x19bc17b863d094e) (w 0xa42044c15f005a 0xef438a82930946 0x5de32587830fa2 0x361db800d0581)) (q (w 0x105c2c5828f08bd 0x72e395878f146a 0xb2400684fb0dc2 0x9f41168177058e) (w 0x22414e82b9057a 0xc042c6802d070a 0x165c2ca8525062e 0xcec17b845d02be)))) (q (q (q (w 0xa5430e8191034a 0x72a006c1dd0892 0x13ec37082c70592 0xc04116852502ee) (w 0x2260af85970b2a 0x72e1db84010581 0x1a9a044c2950112 0x1c5c13f87010302)) (q (w 0xd8c12e80ef0226 0x2e4236820703d6 0x8b42cb85950a4a 0x15d42bb85cb0b92) (w 0x4441b140ef832a 0xcca088c2970522 0x1c6c39580ef06da 0x16cc2e485770222))) (q (q (w 0xae413e822d0112 0xc5c180858d053a 0x19bc0af85970b2a 0x18740c881a50676) (w 0x2e42ec81108113 0x5da077c5c90aee 0x5de0af83011442 0x8641a3857d0221)) (q (w 0x1bf431d87130e52 0xccc0ca82450e06 0xc5c18080ef02ee 0x57c2cb85950a4a) (w 0x18740c881a50676 0x19bc2c6863d08ca 0x26c4523845681df 0x6640bc801f02ba))))) (q (q (q (q (w 0x454089825303f6 0x64417b83630532 0x446180820f03d6 0x1f5422d82870c95) (w 0x26c43c9863b0e56 0x64417b8111068e 0xa1400f87828223 0x192a0bbc1a503a2)) (q (w 0x1f442c5834706c6 0x44438c87150c76 0xbdc0af852502ee 0x89c23281a50676) (w 0x8f4337863d094e 0x18740c882a1041e 0x72c3c141118602 0x57c29281111442))) (q (q (w 0x6440d2833b05ee 0x1c7414c41118c3a 0x5441b187690226 0x4442e485770172) (w 0xc0407782a103d6 0xcec0af85970b2a 0xa5430e8191034a 0x34044863d08ca)) (q (w 0x19bc2c682f708ba 0xc2a05cc44903ba 0x1152077c2270cde 0x1e3410c86e10afa) (w 0x1f4c3e887150e8e 0xb8c16280ef0c96 0xc0405c827d04c6 0x165c2ca8525062e)))) (q (q (q (w 0x6440d2833b02be 0x18f425384650c3a 0xbdc22e800d0112 0xa540ee866f0b1a) (w 0x98c13e400d8892 0x2e6075822d0113 0x77430e8191001a 0x2e614180b8801b)) (q (w 0xb1c164844508ad 0x119c37087830eca 0xb4077c1a50762 0x57c29283170602) (w 0x77422e800d0172 0x3ea088c2f70b2e 0x57c29282e303aa 0xccc136839e82ef))) (q (q (w 0xe5c2a08195056e 0x7ac02f870108fa 0x1e0c32583670fa6 0x5e61e183170602) (w 0x1c041ed8541072d 0x3ba0c0c0c500be 0x149418b83010aee 0xd8a077c15f0b2e)) (q (w 0x1a444d88ac906ee 0x1b8427d87830f1e 0xb0415a83af06e2 0x57c29283170602) (w 0x1d9451a41998786 0x60623383b10302 0x60454784170971 0xec423386f904ee)))))) (q (q (q (q (q (w 0xc0416382c9034a 0x1d2a0c0c597062e 0x1be413b8a8f00fe 0x14943c1407f862e) (w 0x46454841cb82be 0x164110873d0da6 0x1c543c683970532 0x63c3e987d10e02)) (q (w 0xed41d981790c96 0x6640c0807f0396 0x165c2ca85250602 0x1fe077817702be) (w 0xd8c12e81490531 0x1bdc5648b49040e 0x1b8427d87170d22 0x72416082b5075e))) (q (q (w 0x3bc03f85c90b96 0x165429283170602 0x2241e1815f0b2e 0x3405c811102ee) (w 0xcec17b81dd08ba 0xe641cf400d83ba 0x157c135407f8786 0x2e61c0825c8113)) (q (w 0x11a2077c4ab15d9 0x8e2006c1dd001a 0x188c0c841118962 0x52610081d28233) (w 0x220bbc30f17a9 0xeac1f3813903e2 0x1124336849714a2 0x342c6843503ba)))) (q (q (q (w 0x1f4c2bb898c8013 0x57a09cc2130dc2 0x44c0f586170632 0x4e414c82910246) (w 0x1c742cb85950602 0x48e37087d30c1e 0x48a09cc2c50425 0xfdc0d281390762)) (q (w 0x2414a82e305ee 0x260ee80eb0322 0x2407a861d05b1 0x143431c82fa8013) (w 0xa7452882948247 0x65437e82451572 0x98c13e822d1772 0xb041db82670666))) (q (q (w 0x9dc30e8191034a 0xea4303413984d2 0xb7411181230992 0xfdc33c81390326) (w 0x34004858d03ba 0x4e60b883568247 0x7720bcc49703b9 0x341d185dd019a)) (q (w 0x60624d81dc819b 0xe340ccc3a905e9 0x19e42c681dd057a 0x340c08123001a) (w 0xcfc1c783348303 0xe241ff806a8393 0x14ac5dc81668397 0x147c13580c3081a))))) (q (q (q (q (w 0x6441d180cd04ee 0xb54146827d04d2 0x19e417b82fb04c6 0x2423281810246) (w 0x1294113839b0762 0x11a2066c00d03ba 0x65408b8167845a 0x98c199827d0186)) (q (w 0x3340ba827704ce 0x11940ee839b0762 0x772004c00d0012 0x3433c80090c7a) (w 0x772004c1810b1a 0x48c006858d071a 0x13240cc863c819b 0x33433c858d03ba))) (q (q (w 0x2414a8179001a 0x8940c84009801a 0x3360048448801b 0x2774258846b0075) (w 0x504160403b8f5a 0xb2c1668320822f 0x190c3fe84fe8247 0x5e604080f48283)) (q (w 0xba20c0c5c109c5 0x1c7a0ccc01f0a5a 0x11f423c82af0442 0x74e238808083a3) (w 0x10220eac0050f49 0x5c22841dd88e2 0x19b440641f184d6 0x8661d584a50b5e)))) (q (q (q (w 0x6dc19f80e90099 0x177c1d58a1b035a 0x642074c32f0856 0x16120dbc2e307d2) (w 0x3341808583039a 0x12cc12e41cd8ae2 0x9b60a983de8443 0x692143c56905b5)) (q (w 0x1004044428f8962 0x2814179892c8523 0x12b425889388527 0x190c258892c852f) (w 0xa764f5829987da 0x241a0acc1590b11 0x184a157c8a709d2 0x238a15bc5670f52))) (q (q (w 0x257a163c55d16b6 0xd2164c91113da 0x105414e4035845e 0x18e03185d0853b) (w 0x38626380e114f9 0x1e7a166ca390495 0xb56215824b065e 0x150a16dc42f0805)) (q (w 0x1dfc4f187490486 0xb7621487ee8487 0x263c0cf80d315d9 0x14415a42f38f5a) (w 0x13fc055834e85eb 0xf5c01f87448617 0xfe1d889e30e8e 0x8a010c4790041))))))) (q (q (q (q (q (q (w 0x121a011c60d042e 0x115c104884f05fe 0xe2c327802107aa 0x2ac4f1874713ba) (w 0xec43d787ad0f6e 0x12bc11040218962 0x6be18f81ae842f 0x1aba013c02700c9)) (q (w 0x1612032c1a703ae 0x9cc08241a795f2 0x1e0c18f865c8443 0x12fc1db837110a6) (w 0x24444998525058a 0x1cd44b5895f11fa 0x187430c82210ace 0x2732110c24b034a))) (q (q (w 0x9943ab84d70162 0x148419b86ba8163 0xf8c33880b102ea 0x88412584970846) (w 0x88613381048163 0x9cc4cb40b18162 0x237425f809684cb 0x9ec45a42ff91b6)) (q (w 0x1494467810f0186 0x18644af43198ad6 0x2714473822b0632 0x994058892311fa) (w 0xec459540b18ace 0x236c1d788dc84cb 0x2c413389968633 0xcd621780e68163)))) (q (q (q (w 0x2bfa058c2d50161 0x23f447389570456 0x5d41b482bc866f 0x103433887a9011a) (w 0x125c1f1843301c6 0x14420e408d881a 0x159c0468045068f 0x242a022c24b0162)) (q (w 0x17bc488408d864e 0xaba058c8fd087e 0x43412543278bde 0xa2a1c0c04506d3) (w 0xa4c3208807064e 0x1eb44e789dd0532 0x187402283810c26 0x10844a64327834a))) (q (q (w 0xb941934381916a 0x12ac17942e5808a 0x28740c042f38bde 0x2ac010803f0c86) (w 0x1ebc4bf84670962 0xe7c30987ad13ba 0x82405e830a8043 0x25fc25884670ea2)) (q (w 0x27743d787470042 0x184c3db864f0f5a 0xa3c0464021873e 0x184c3d689dd103a) (w 0xb941cf861d0c32 0x1944496403f808a 0x25a046c8f7115e 0x25e1d789dd1636))))) (q (q (q (q (w 0x13142a2837300c5 0xcdc4ee898f0262 0x184c1db87af0f5a 0x23f420a8933053a) (w 0x1054058418191ce 0x2c40288ad08163 0x159c30e8045007e 0x34201fc10504ce)) (q (w 0x13fc280834f00ae 0xfc516404596f6 0x2604125403f8c2e 0x9dc40281a480af) (w 0x8ac14a831700a2 0x9f4125803f05c6 0xfc30c836907ee 0x92c071861700ae))) (q (q (w 0xb5c17d405784e6 0x34600b80568163 0xdf401280d5020d 0x11f41ec899b032e) (w 0x1a44515869308f2 0x8ac371860f078e 0x2cc457641078186 0x6b4198428f82b6)) (q (w 0xaf414783570c0a 0x8a4337832f074e 0x1b1c0e741ad80ae 0x1f4c3e887010f1a) (w 0xcec0c882c50c96 0xbdc1fb82e304ee 0xc0413e815f0012 0x20120e7c1a50c3a)))) (q (q (q (w 0xa5418b827702ce 0x186455780d104fa 0x41c4584167835a 0xfac2ae894911f2) (w 0x99c1d88aaf037e 0x59c57581ad01a2 0x1864068839f035a 0x2afc10a813682cf)) (q (w 0xaf41b684a90c7a 0x4de114866f074e 0x14fc1b38bbd03d5 0x158c124801503d2) (w 0x8ac06189e31466 0x59e0b381a4842b 0x59a147ca4f02bd 0x2ad406c416784f6))) (q (q (w 0xbdc17181cf1506 0x18740c8822d0676 0x185c133827704fa 0x6b4016826b01a2) (w 0x73e13d80570c32 0x28143e98a2307f5 0xf9c09a82bf140e 0x109409b844707e2)) (q (w 0x3440d686170452 0x59c0d2866f0c32 0x9ec14781cf00ae 0x15e1398617035a) (w 0x52202ec4bf00b9 0x51c00a824703c6 0x1d64349826d058a 0x1d243078779034e)))))) (q (q (q (q (q (w 0xa541ba80c3075e 0xb0413b80dd0456 0x12fc30e81b681a3 0xfdc04381a5076e) (w 0x57c02b82c10c32 0x21e133803f0c2e 0x18740c88a210f05 0xb040d284bf076e)) (q (w 0x21c30c802d00ae 0x1f421e41358a8a 0xb1409a826b036e 0x12fc13382e301d6) (w 0x18740d28191076e 0x18641fb80570582 0x23ec2f7890e80fb 0x4d42928018826b))) (q (q (w 0x1cd430c83b7097e 0x1f402b8415034a 0x241a00cc26704e6 0x6449688f30382) (w 0x99c03e8057082a 0x21c00b861d034a 0x2b0a03ec2130033 0x149437186f704f6)) (q (w 0x259447682970456 0x18641db89531206 0x10541338019034a 0x1f630b805700fa) (w 0x9cc03e86171271 0x21c00b801900ae 0x36a00cc105002f 0xcf413b8b11160e)))) (q (q (q (w 0x9ac160830104d2 0x1d64395855f146a 0x241168b3d09f6 0x186417b80170666) (w 0xedc18b84b10032 0x2623481a50582 0xa5440286f904ed 0xccc11680890802)) (q (w 0x6940048469002e 0xfdc1098019062e 0x289a004c61904fa 0x185c02bc017001e) (w 0x9fa004c61d0012 0xc44175815d042e 0x2203ec3bd077e 0x187402b400984c6))) (q (q (w 0x2e2401540578c2e 0x1a440d082a1053e 0x1b8c37088530612 0x119c1d884b117aa) (w 0x6440d282c50456 0xc0417b83f70c3a 0xb8c18b80170666 0x57c14a827d0012)) (q (w 0x21e30b861900ae 0x4142af807f04d5 0x21c15a80170666 0x1e0a043c057052a) (w 0x10f41db819d13f2 0x157c13584010582 0x12c430e8191058a 0x8ac00b8333034a))))) (q (q (q (q (w 0x2408283f705c6 0x5c0af8087062e 0x185c30c805704fa 0x21e13a839e80af) (w 0x230425885250eb9 0x235446688bf1186 0x69400b856b1192 0x185c004861d0c32)) (q (w 0x6340d081868113 0xd2408a8113008e 0x28d40e2845708b2 0x172c2e48765017a) (w 0x6440db86e10daa 0x119c1d884b101d6 0xb8c18081a50c3a 0xc5c00b83330012))) (q (q (w 0xbdc0af8089052a 0x186430b808907ee 0xa9c200892c8113 0x22bc2928233058a) (w 0x23dc4a5890b01be 0x228421085ee817b 0x26ec258856b1182 0x187413a8163017a)) (q (w 0x2400b803f0c2e 0xb0205ec08900ae 0xb1415380db8522 0x3ac0c8827504ee) (w 0xb8c00b83330c3a 0x41402b80890012 0x2f41fb801702be 0x2630c8617034a)))) (q (q (q (w 0x30c087861d1539 0x228429283b1083e 0x15ac46688bd1186 0x9a445f4057802e) (w 0x15e00b80570ad6 0x4b425283c11019 0x5d43388a5d0756 0x30c08740898886)) (q (w 0x22445040bd883e 0x149411583b1017a 0x15ac46688bd1186 0x694004801700ae) (w 0x2ae452e827680af 0x6541168bb90dfa 0x2410c84690113 0x9f41d880170666))) (q (q (w 0x15c1fb81a5052a 0x2ae202bc0190c32 0xc7c00d40df9386 0xedc25f841906e2) (w 0x23544668a9d1142 0x186430e856b118a 0x14c02681a50c2e 0x5c02b8009007e)) (q (w 0x14e071813a8037 0x6e00b80090036 0x1df412480550a85 0x8b43078bb90d26) (w 0x1541db80da80ab 0x65430c80cd034a 0x18740c880170666 0xfdc1438009092e)))))))) (q (q (q (q (q (q (w 0x186400d833304fa 0x22fa00dc01700ae 0x149425f8a1904c6 0x233446088a1118a) (w 0x187430b801711aa 0x99413a83750c32 0x14c2b5801b034a 0x33a00bc009002e)) (q (w 0x125c52882bb0b5a 0xfc00b80538572 0xb0200bc0090036 0xec41d2815501c6) (w 0x98c14a81f105c6 0x14c0c8815f04ee 0x5c30e861704ea 0x64004801b034a))) (q (q (w 0xaa00bc2ed0013 0x2f4060822f0462 0xaa412188a10033 0x1a14309874f0f5e) (w 0xdd4292856b11a6 0x2df413380170012 0x99c596848904ce 0x6e0048a16802f)) (q (w 0x2dc00d88830911 0x142400882ef027a 0x1040b8834102c2 0x1634249831d01ee) (w 0xa3419581b90422 0x16a409986050bfa 0xeac0a6854f0ff6 0x19a402685d30cf2)))) (q (q (q (w 0x26d200bc375002e 0x1e2c117823105fa 0x11c43a580df0386 0x30c0ca84bf037a) (w 0xc1c0b781ca807f 0xb7c0b8803f0022 0xdd42a285b306ae 0x1b4112403f8cf2)) (q (w 0xdac0768191063e 0x89c21b85b10112 0xeac01f86050bfa 0x19e41ba804d0666) (w 0x9dc06182d90602 0xbdc14a82c1075e 0x4201fc00907ee 0x5c40b084ab036a))) (q (q (w 0x844249804101ee 0x1fec09985fd0372 0xeac146831f0656 0xfc2e9814d0a9e) (w 0x57c16080c304ce 0xb6413e829504ee 0x241ba8679002e 0xfe31380cc802f)) (q (w 0xab40f182fd0b11 0x8cc11b82350f1a 0x184c41080310f5e 0x37405d80c10e9e) (w 0x237418c88d701ea 0x2e5447288db1146 0x241ba88eb0fde 0x2ab411580bc8063))))) (q (q (q (q (w 0x244808b991172 0xf640b480188083 0x278c061801506ce 0x6630987af1466) (w 0x22cc4558a8b1149 0x114c24181eb0032 0xaa415587af1422 0x3d43a782dd0c26)) (q (w 0x241200cc3750082 0x15ac4618b77038e 0x10649089270b26 0x241ba80310032) (w 0x1eb417f80808033 0xc6446b861301c2 0x1fbc47688db11ba 0x151400b801906ea))) (q (q (w 0x15ac0cd88d28063 0x6f404040538012 0xdd430987af13c6 0x38408f8a7280ab) (w 0x15e45588a50176 0x113402b80c300a9 0x28444c789cf0726 0xb7430987af0f5a)) (q (w 0x642e9837500a6 0x14e0188545002e 0x6402983e50ab1 0x122200cc545002e) (w 0x1ebc0028905038e 0x6449380538c26 0x6600483750062 0x1d243bc86410ed9)))) (q (q (q (w 0x33417b83f701a2 0xb041d7827706ea 0x37a018c22b052a 0x8ac16c819503a6) (w 0xacc05840558012 0x1540cd833280af 0xb0417180310ba6 0x9f414a827702be)) (q (w 0x3cc00bc0170032 0xc63f183348033 0x2d6c00488eb01ea 0x107c30987af1422) (w 0x15600b88db1146 0x8ac05e83b10669 0x244808b991172 0x1ebc508803080db))) (q (q (w 0xc603680f50c26 0xb6c115852503b9 0x107c19780071166 0x1b407a8031081a) (w 0x2d6c02a8019002e 0x240204007802e 0x15ac0f088c28063 0x5da003c017000e)) (q (w 0xb6c57b83b108e2 0x106197842b0756 0x10c00a83b306a5 0x284451982550e92) (w 0x8ac02040438456 0x9f400b82d907ee 0x1c14a801905c6 0xdac10140078012)))))) (q (q (q (q (w 0x2bdc19f831d009a 0x103419783ab0f46 0x5c5ad8017000e 0x30c116810e800f) (w 0x245cc88b9122a 0x298c1788a26802f 0x2f200cc3b1002e 0xec4178890f0a4a)) (q (w 0x60c0cd80188083 0xa242ed86230c3e 0x15607183748033 0x187c0c180190061) (w 0x18ca00cc00700aa 0x11c406182a31076 0xa5413b80cd0322 0x188c02a801905b2))) (q (q (w 0x1c14481830c3e 0x119452e40078012 0x663d78a1108a6 0x1c309800911d6) (w 0x10441cc88dc8063 0x32a018c0070062 0x99c48040558012 0x1540048a7300db)) (q (w 0x2401889371732 0x1c00c86128063 0x29c3d740198062 0x62018c61305ba) (w 0xe8200cc00700a2 0x1c00c83990822 0x174c02780808033 0x174c0cd8054809f)))) (q (q (q (w 0xc404040898032 0x64003826901fa 0x66c46240318112 0x104400c85d30ad6) (w 0x6600383990062 0xc6493805311b5 0x1c2b5827b1185 0x10dc28b40198032)) (q (w 0x18142fe84d903e6 0x187c22183ab041a 0x1d22029c6610bb6 0x2aaa044c00514ea) (w 0x150c255830f035e 0x8ac36a89a71752 0xccc0ca826905c6 0x9ec1d582c1075e))) (q (q (w 0x33414a827d000e 0x50a053c01907ee 0x2c6040804f08e2 0xb040af829505b2) (w 0x29e00480a70032 0x150a05bc269000d 0xccc0ca80bb87a2 0x1b7c3be86fd04f6)) (w 0x2f611580cd07ee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,93090387505633541348417560),(1,4686035996356653801525),(2,229256563482677),(3,8892371098751213142168),(4,253),(5,465523227511554482182720107707277364150296),(6,8053801018),(7,1144037462735388731),(8,123710024704090),(9,1966200),(10,169328347734036),(11,579412159044538742055128154165),(12,8892371098751213142137),(13,11275305081),(14,8523364153083901010072),(15,1787979085415464964),(16,4868332966092677573907928316551226),(17,983027153281856454812456345604),(18,342297763620552713),(19,6247227295744970865046973057433634),(20,17047576702),(21,3136257265096450080786),(22,1053968765165699183),(23,16913399932),(24,9298113875234783952980),(25,13825851550),(26,1787965339506991108),(27,15436292217),(28,544988887333380116),(29,113945944534676807785054232),(30,242664660814399263680628146201),(31,12550340717),(32,38883691714416651678227406874403553305),(33,567611759382019985897554684451691771887620),(34,520009945263151856022925764609434678706200),(35,36270652577777240387076114),(36,12544348968460132958285),(38,11275534473),(39,103372049966167236989878359),(40,15503909017),(41,1148550411634614425),(42,1376380),(43,9445660810078678417565),(44,1842014031989407748),(45,15906611389),(46,38387010744478873810255894),(47,3449173),(48,1711436585058607149),(49,33854018603831621241389086),(50,4650111008089364958651736194094351541703311395),(51,138554371817629),(52,17047617662),(53,13691617436),(54,138549807513654),(55,140203907621033),(56,1085491219281592478),(57,72846488553453821007102113),(58,871611341558262914637894352928),(61,222656339492894),(62,3858174576317575318835701598245988517380587524),(63,8892371098201657909333),(64,1925210),(65,990910679572979874),(66,871607714227388235540909826114),(67,123159530872921),(68,126039150608789843204284466),(69,8523368657781697798295),(70,6937138746270717784192276128055387),(71,563016481123344469),(72,1720497661725335607),(73,33852911673072113168908292),(74,1008923976355536948),(75,8376949639651703506759070779891716),(76,113648399030219254556205153),(77,115153763410029925963710489),(78,1855551773201621045),(79,1720444883556900943),(80,563009331009069076),(81,106390158162085375443140688),(82,8376949634211537309488239060926518),(83,628946386261014150688475086936),(84,10182981076687983411221),(85,13909417042062166655007),(86,62642404902179053321040163937266008068),(87,1085491220020109472),(88,596758131850423439897263792213),(89,14094609578827983323160),(90,100065961246871),(91,8892371098751213166772),(92,14463967798669093486622),(93,7221300422608807557475093744861220),(94,579402184225777673010598567989),(99,77380144799410672119701680),(100,1135030261601239129),(101,16912810108),(102,15704457325),(107,26297014565956549695709207),(108,11437553313092523515929),(114,12617996333166656790595),(115,127008694321367),(116,1085494518890553519),(117,102266796179507),(119,127008022642783),(120,968380583385489559),(122,15704498285),(124,1486237360290619461),(125,4685914399168258334775),(127,113945944534690002327232597),(128,633893310161398315570353668255),(130,1966248),(131,1987916328124989412659943094681625),(132,933484167367606623254640181356),(133,4612100382582012002324),(134,1144041313979261141),(136,8518926508086191010336330683416580),(139,529876120173710735150827659314),(140,17113743418),(141,13355929156956256428111),(142,38388006945221697059070014),(145,34897276695314462112668396390467033971243557781508),(146,14094708658021262049311),(147,841876001768709347782824009796),(148,7646782895129538139507718124453892),(149,22971841336692315527487492),(152,1860056470931300383),(156,1085498917339799713),(157,15436415097),(160,63477776803668650371882496614585827416),(161,103670074919330373360607317),(162,210015244001311),(164,23576378033471526839533598),(167,623991301299145839683968917529),(168,1751970081485447198),(171,9298167918428433375284),(172,896366515418982762953216401450),(173,1153024870512320663),(174,264946674236677399775751061508),(175,17046683768),(177,17047027838),(181,1396185707433091110),(187,59543212592238483861028914),(188,8389501018),(189,14094708658021262073887),(190,38386752476550491359600665),(191,1342104577746755623),(192,39881383663192043741624289493057880155),(193,17114234932),(194,571695147622802069226536013820290876792836),(196,846827762958868537010020950038),(197,633898146676459634463824584912),(200,12483231802),(201,123710025162926),(204,1042465502766326077650983075844),(205,132507124900009),(207,1396185707433091094),(209,1040455223410860239),(212,255041340828965974745089818628),(213,1396146124611772438),(216,127008022798499),(217,15771566138),(221,1711436583984865309),(222,12544348970109601751060),(228,8818579613909079687304),(229,123709890592858),(230,60150000970799032473778193407108415506),(232,307038449625377200149769846788),(234,4686036005152746823733),(237,127007418998942),(238,4612172461069321281586),(242,9445818456959444754604),(243,1711436583985127484),(245,1747438439814627332),(246,2535576055790125327142042586505266),(250,115461787683056913834795062),(252,9408911461311208661161),(254,115759259328498720800653362),(255,1032479775053573891342727290884),(257,132506990682281),(259,1769956437951479812),(260,210015244501039),(261,229255355711538),(262,1153054011261845679),(263,1783467236833591300),(266,69287976891923433737443048506924408836),(269,1711436584387567645),(270,1823999633479925764),(271,63477574189989475275853967130708557890),(272,1966263),(274,1531994),(284,8518926508086191019344079693971460),(285,9408924975959052370094),(289,1032474637377094946202615054389),(293,1966310),(294,11363757328497979400217),(295,224855362748446),(297,213860246470686),(298,1878054926387961875),(300,217708537167902),(302,215509513912350),(303,572023680512303191),(304,1148550411634614431),(309,15436021862),(310,12617969311018801160223),(311,1022615550104809690149123981366),(312,1751936541212688388),(315,10201530392),(316,229263878889564),(318,12080578612),(320,17113784429),(324,2089050),(325,16107618358),(329,14094321396286896169022),(330,14228062292),(332,14094321396286896324699),(342,22971841336692315527544836),(343,846815671265422886587582595127),(346,123159665344601),(347,1693485415649181817),(352,14362280022),(355,8892389107650016518196),(356,124830446366310417776132149),(358,16108077271),(359,2535489386385262585726113167949828),(361,115465033918149040544563231),(362,16107970775),(364,16912449656),(366,100067638444037),(368,9298122900026426114118),(369,12214796342),(371,132506654728361),(372,1787965338231652356),(376,37782289566742077260603417),(377,933476613019931447482921738295),(378,1040454673453228121),(379,15704457322),(380,1153054011731837153),(384,983045),(387,9445818456959444811936),(390,11437373184502000967718),(395,15033368672),(397,132507124990177),(400,34897276695314462112668396389839795125444950556676),(401,132506252083311),(402,1468220762757849154),(406,1085494518286508168),(409,11275272232),(410,127008694263898),(412,123709890928730),(414,123159664853081),(417,1878059874593202226),(418,1008923976355487796),(419,8855477605106235342937),(421,1085497268072358046),(424,16107601972),(427,132507192058014),(428,1144037465016746073),(429,206716306907161),(430,14499703851815465615364),(432,237712598388891330330898038788),(433,314460346836157933512206548996),(434,462800137686987720918924717836829974495236),(438,1153054011731837097),(439,1769961388371099652),(441,14094708658021262073903),(442,117661972496473),(448,8855446045268120567897),(449,16108011640),(451,4612231012812077883437),(456,15533122346360974778418),(457,1711436583582212125),(458,1376369),(460,132506655056025),(462,1040445327134982280),(463,123159530635353),(466,127007821332569),(470,762647233241855545310276395044),(483,242665567545643949252132880409),(487,1720444883825385534),(489,4685909891718796730393),(494,213861655527428),(496,1153024870512328767),(498,1085496718316085374),(501,126455917781044),(502,1720444884026613847),(505,1751948089373245444),(507,15704457315),(508,123159664590943),(509,1693479918762131577),(510,69787045954241170062310506688334430212),(512,132506655056085),(515,1008905282778767412),(517,1135030265761988697),(519,2877975834164675854366),(521,16107864148),(522,123159664599129),(523,264946674236686412472698241028),(531,1035945572240769113),(534,22971214034791723016847364),(535,123710025162842),(536,10404679761800655495186),(543,1080987070233444447),(544,131948912263226),(550,208915598319661),(552,11275272295),(553,208922913775708),(560,1720444883556614191),(561,9298136411375064055894),(580,116559507824724),(585,132507057873052),(588,8892398125847408255189),(602,103366736637257697078992921),(610,15237582610421116452943),(628,12618009845614806229017),(629,1720444882952609847),(642,9408924975959052574910),(647,8892389113150460780705),(648,4685936913868196036687),(684,139649252049017),(694,1711436585058967643),(700,140203907670231),(716,963872587053187123),(738,11437553330685313736729),(747,132507192090782),(755,15237582628563058335823),(769,767598994579597709721581092902),(797,3481963),(807,3514721),(839,10330573032681254363144),(842,9445651802879423676575),(844,187473309876274),(845,12617996332616766644249),(851,127243058301481241373081635),(852,1085491218543354009),(854,37782916783066031587999818),(855,126034132481866612198375459),(863,13355938164705535516714),(868,132506923622439),(875,84628054382816122173046792),(879,227055728476210),(880,231453774987314),(882,9445818456959444811989),(883,767599599042507517036168462398),(886,3186987),(887,3219755),(892,127008022913177),(893,4464494904794943995929),(896,3449141),(899,153937533673477),(902,3449143),(904,4612172461069388365874),(912,3187007),(916,3383643),(919,3252549),(920,3187015),(927,114856217842503288603115616),(931,3416411),(932,229254751731762),(935,563016481123270716),(939,127008492937429),(956,29621892683356498238521369),(957,4686036005155968368732),(959,3416421),(960,3449189),(963,3449191),(966,3416427),(977,1040455223477985475),(980,8855401009271846862937),(986,77380144799410672119767247),(989,1387177408666705961),(990,131953475919924),(998,121510263562434),(1008,1085498367919530153),(1009,1711436585126027349),(1011,153941829156869),(1016,123709890928812),(1020,1711436585058967637),(1028,1148550411634335902),(1030,1153054011597389997),(1040,544989436820758578),(1049,1080981572541161561),(1057,103366625961301252495564825),(1075,1008923976489754678),(1077,13691756731),(1085,206716306890777),(1091,1878069771338784859),(1097,405370151186817093),(1099,9372081013107238641757),(1101,138554572243065),(1213,1720444884026318895),(1216,127008022913193),(1217,3121461),(1221,1396146124410445846),(1222,1720444884026351671),(1223,3383607),(1224,3088695),(1226,9372081019710214209631),(1234,11437373172956055093273),(1235,3481957),(1236,8264952076524132671509),(1241,13208440772759499882534),(1242,1630371791967707210),(1245,100066833408054),(1247,1387177408666705956),(1254,127008023158934),(1255,3383639),(1256,169336870682629),(1258,229253677752355),(1262,3383679),(1265,3416405),(1267,2793781),(1271,4686036005156035502171),(1272,1396149973305188374),(1278,3449175),(1280,1148541614467752086),(1281,125736255201705019729961010),(1288,3416445),(1289,3121529),(1292,242664660703714292890232872985),(1295,130857386434599),(1297,3449209),(1299,102265856663610),(1301,3514649),(1305,3416373),(1307,206716306989081),(1308,15973802199),(1309,12765583798754507153434),(1312,1032479775090467379492092862519),(1313,1035951067718426709),(1317,4686036005156035461182),(1321,14093884482798926389303),(1324,130857387474983),(1326,132506252443801),(1337,4464553466435654311989),(1339,103366625961301253300871193),(1340,208915598762076),(1344,102762273749971679968665625),(1353,1148550411634155683),(1366,1135024768069632083),(1367,15705358435),(1376,206716306989141),(1380,102762273731957281459183645),(1382,1085491220020134047),(1387,1153051809486839968),(1391,9372081019710080008285),(1392,138553901154425),(1393,114856808138313647308800092),(1394,1720444882482815007),(1395,15495828025202067570717),(1396,9298194964216057405525),(1397,126458065264724),(1400,132507124900016),(1401,117661972283475),(1402,240188780772717486579110027289),(1405,1720444883825385566),(1408,60153611234756722313895573175625154594),(1409,1711436585126076507),(1419,11363757328498918924313),(1420,1720444883153936415),(1421,1720444883153903647),(1422,9298167937128117018710),(1425,1711436584387518493),(1430,98967321780276),(1446,8265105217605241397306),(1449,9298240000219713241181),(1450,6896781869252390920163110875971604),(1452,140204644991034),(1453,132506923622615),(1455,9298167936026860560442),(1461,1878059874324602930),(1464,14094708658021262049327),(1467,4612231013361833697333),(1469,115465402853035462873514063),(1471,9298212978621948969053),(1482,128654940856372),(1484,138554169589859),(1485,8265096208206829166646),(1490,9445818456959444811991),(1492,132506252460185),(1495,208915598368813),(1496,208915598680141),(1497,1008908583192756275),(1500,1860040527677186101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474192 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1b7c3be86fd0175 0xb1438081848177 0x2ec0d982a30f76 0x17f423284ab0b1a) (w 0x19e452e8ba90102 0xeac14a82d90602 0x6542e982e30456 0xebc0af80090666)) (q (w 0x174c0cd82950582 0x29c05b82e3017a 0x9f400382c1075e 0x1c1cc8019052a) (w 0x422003c00700a6 0x124c2d985d702da 0x80c114819b0b1a 0x1c1f540198cf2))) (q (q (w 0x2de0048ae0814f 0x2e94290850f0325 0x243205dc42b0756 0x140de80bd844a) (w 0x30c43d87af13c6 0x2dc2ae88b1083e 0x66a053c0a7000e 0x1c09d804b0392)) (q (w 0x30605384430756 0xd0419487cd14b9 0xeac465804b0d52 0x3042ae856b0886) (w 0x1c5758007014e 0x1214062810a814f 0x99c19940c18556 0x157c11582e3018b)))) (q (q (q (w 0x29c13e800704d6 0x9dc1fa86d6819f 0x12ac1028ba90a96 0x9742e782090c8a) (w 0xb4c0248207004a 0x1b143ac87850e96 0x14443e987490dbe 0xc041608391075e)) (q (w 0x3040af826b0a46 0x2e92068c00905b2 0x774388842f08ca 0xb6433c82030b1a) (w 0x52206dc009052a 0x1afc00a815306f2 0x1c0431d877b136a 0x2843e287c705ee))) (q (q (w 0x30c3168a4b0b56 0x16cc13b84650396 0x66c5d48ba50b1a 0x10bc16c86790406) (w 0x34406d83b10012 0x57c291829504fa 0x1c135855f0666 0x18ca050c0cf014e)) (q (w 0x1b7c3e285430792 0x1c0c37e8701134e 0x16941548197048a 0x9f416c80cf0142) (w 0x29c1358523052a 0x462050c009000e 0x1a640de40d1845a 0x34414483b105b2))))) (q (q (q (q (w 0x5dc1a040df8012 0x157c22183330096 0x148c06f80c304ee 0x11c41d883ab04d6) (w 0x2406882d90512 0x1c14a827d0142 0x99c171404b814e 0xccc29180da8143)) (q (w 0x260c31940db8abe 0xa8c00640df848e 0x36c1d883c501be 0x16341ba82770186) (w 0x9f416c820304f6 0x157c199804b052a 0x24053800704d6 0xb1c46e4007819e))) (q (q (w 0x60c47680f501fe 0x23c560800911d6 0x12e00488eb11c2 0x58c46480ff1189) (w 0x2430980cb0ad6 0x3d404788c8814f 0x29c5ad80cb0ad6 0x2403640a78012)) (q (w 0x49c0588b1c80db 0x3d44d486f90012 0x90c1ec847b1736 0x11341c9802b07aa) (w 0x8bc11880a700da 0x12c305860d0456 0x184c3d78a1113c6 0x124013406d800e)))) (q (q (q (w 0x1c05340278a4e 0xc1406b800a8093 0x1d2404b85e705a6 0x624170820913aa) (w 0x1ebc4ca8aad126e 0x184c3d689cf13ba 0x2e004895112e2 0xbcc12e81d116f5)) (q (w 0x3640c7819706de 0xeb43a486fb06e6 0x26045cc88b91202 0x25440058b5b00a2) (w 0x27742a2804b12e2 0x1edc32787ad131e 0x184c3d78a3313a2 0x240368049000e))) (q (q (w 0xec404084528017 0x28444108749163a 0x14a401340978012 0xf2c02140278c12) (w 0x26042298b9b16fe 0x9c3a4809716b6 0x12400580c1089a 0x2844519806d13a2)) (q (w 0x12c30987af13c6 0x1d3a005c009000e 0x245401c80f50482 0x10e004822d1766) (w 0x5c2b5827b11a5 0x9ec45740178012 0x1ebc2b58ac11192 0x10c00b80890082)))))) (q (q (q (q (q (w 0xa2430f86230762 0x2e003804b0016 0x2c00bc2f5073d 0x2ba41ea400b800e) (w 0x8bc118802b0aba 0xe4c22689e30c1a 0x2430987af1422 0x30c21685068057)) (q (w 0x2ac5bd8b550126 0x2ba44ae808f1762 0xac4e8855d1292 0x193c05b844d0726) (w 0x278c5088a3313ba 0x184c3d787ad0f6e 0xac05b40418012 0x2abc05b80f503ba))) (q (q (w 0x17cc02082890c3e 0x1c025800b1486 0x2c00480308017 0xac00b8aea8057) (w 0x9a005c0070016 0x50c02740278c16 0xae5ad80810582 0x1b6c3a180b300e9)) (q (w 0x183401a8a811592 0x9241e687108063 0xc4c18a847b0062 0x1c044ee864f0a86) (w 0x1efc3e4878100be 0x3341fb84530f8a 0x11ec18085f30056 0x240af82d9062e)))) (q (q (q (w 0x2bd4160402b832a 0xb6418b847b07f2 0x5413840318012 0xed41d987010f12) (w 0x114c38887c50ade 0xc45ad80cd07ee 0x8ac13d82770186 0xac199826705c6)) (q (w 0x11ec13e83010be6 0x242a282d9062e 0x1c043dd83328057 0x18cc13b87c504f6) (w 0x3340c882a305e2 0xac144861f0c46 0xb6418b847b04fa 0x157c062402b8012))) (q (q (w 0x106015803184d6 0x11c1b289e70029 0x2dec0d482570596 0x1c2c3ba87d101b2) (w 0xed41d982a9042a 0xc0406181070216 0x57c291831708f6 0x2416c822b0182)) (q (w 0x12613d82768087 0xccc02082e30086 0xac135827d0abe 0x157c13d83328083) (w 0x3441e382770087 0x148c02082890762 0x11ec13e802b04d6 0xae00482d9062e))))) (q (q (q (q (w 0xad403f804304d5 0x1c14a802b073e 0x2e1a880078016 0x226a015c0070441) (w 0x29cc49940418012 0x11341458567004e 0x28444f1802b0082 0x1c30987af1466)) (q (w 0x2c00382d5004f 0x2c00388328017 0xac2b383468057 0x1c12580070016) (w 0x24003802e8017 0x1c00584128057 0x2b8c01082248017 0x2d4c508800500a2))) (q (q (w 0x184c2b387af004e 0x2c3de8069002e 0x5e004802b000e 0x2b0401c81ff0f5d) (w 0x159c409894d0836 0x8414480168043 0xac003800b0f7a 0x1c12580070826)) (q (w 0x2c00380128017 0x2bc41118032800f 0x2b340268357065a 0x2cb2005c43514ba) (w 0x5e4475401784ce 0x2b430940218012 0x4341a288dd004f 0x174c3f088e10a66)))) (q (q (q (w 0x1c2c680f50b46 0x2459687ef11d6 0xe8c0b980568057 0x2bc09c819a805f) (w 0x2423281570073 0x273407883568083 0x10e0cd81b10f46 0xd6c206840711ba)) (q (w 0x18b43e28a230c26 0xac13d88a30082 0x2459688eb000e 0x78c156402b91ce) (w 0x150a020c98d0b0a 0x7ac0f481e302b2 0x2e5402081510e5a 0x1fbc00383c311ca))) (q (q (w 0x8241bf80628083 0x237404a884304be 0x2c6c020857116b6 0x1dfc3c689dd139e) (w 0x184c3a787af0f5a 0x2384203847f0902 0x151400384650072 0x239c13d88a311d6)) (q (w 0xcd446e40418012 0x288c309835b080e 0x84020862d0f8a 0x235c475827b1146) (w 0x5c476802b0012 0x1fc200bc567165a 0x19e400583ab101a 0x231401388c88043))))))) (q (q (q (q (q (q (w 0x1fac5ad8021082a 0x15ac29980f50b46 0x242c680cb020a 0x2734462402b800e) (w 0x16cc1ab83ed02b6 0x89c3df8af113ba 0x11943f8805b0c5a 0x10633c800b0042)) (q (w 0x288c3098a390829 0x27bc3e285b30097 0x15ac02088c91606 0x1c0158055020a) (w 0x100449b402b82c6 0x1c13d88b909d2 0x244a882671202 0x10e21a80428083))) (q (q (w 0x10c2d983ed126d 0x273c02080090336 0xac00387ad13ba 0x24da020c00912d2) (w 0x22e406484190086 0x1c020861304f6 0x10600489690056 0x163407a85d30fc1)) (q (w 0xb4c1048062809f 0xedc25f83ed098a 0x1ea202bc9cf13ba 0x1514499805704f6) (w 0x1b6232803880d3 0x1c02780758c5a 0x24cc1a1806880ff 0x8ac16a87ad0f5e)))) (q (q (q (w 0x284403f82670516 0x16340a040698f5e 0x1ebc5088b0308d6 0x1edc32787ad13ba) (w 0x1fc13d808c80ff 0xa6420a82930c82 0x99c3d689cf13ba 0x1a400384010452)) (q (w 0x15b408681808113 0x1a4044894d04ce 0x1ebc508802b000e 0xf82034c041002e) (w 0xd5c02d864502e2 0x66c10180390b66 0x1efc4ee86790452 0x16e003804f00ea))) (q (q (w 0x16c13d82d5056d 0x1d6028838080b7 0x1c02d810d0829 0x1a430980410056) (w 0xe423287108083 0xf9407a8007076e 0x24e202dc00912e2 0x1494003805b0086)) (q (w 0x240c11583e512ca 0x2c0a02dc01704ce 0x25c44a980991426 0xf9407a805b0012) (w 0xac020897112d6 0xce4005402b8012 0x1060158105000e 0x12dc39780e50109))))) (q (q (q (q (w 0x4bc1af8361041e 0x8fc1f9874880b7 0x87a034c18f0a6a 0x1a42a186090a4e) (w 0x16c5d881eb0e62 0x15ac3f588c51192 0x1eb44e789dd0efe 0x4bc22687b70c9e)) (q (w 0x1ebc508862f0c5a 0x1540bc84150c26 0x5c2a280070786 0x1a020c0410056) (w 0x10608280410802 0x1c19c803912d1 0xce401c405b8012 0x9ec15b4085800e))) (q (q (w 0x23e0c781488113 0x26d42a185890b92 0x1422040958a4a 0x16c04480978f5e) (w 0x210a02dc335010a 0x240445c8603143e 0x16cc13d8009126e 0x27744c789cf0c86)) (q (w 0x10544ca86130f5a 0x25a4200800904ce 0xac020805b000e 0x252a044c009002e) (w 0x37404a825b0d92 0x8ac13d88af134a 0xd541af826711ee 0x23dc496836102f6)))) (q (q (q (w 0x99c16e80070786 0x263c4ee878d0efe 0x18bc316844d0f5a 0x1ebc508800502f2) (w 0x25602d84150c26 0x191c104868f059d 0x241a053c867114a 0x190c1bf84b5044a)) (q (w 0xdcc19082530976 0x9ec01280a71636 0x273c4c789dd037e 0x1edc3278a2b0f5a) (w 0xaac13382dd03d6 0x284400281790c5e 0x2ec420a86130f5e 0x1ebc508844d012a))) (q (q (w 0x100402d84150c26 0xdfc4214095800e 0x23f4098812304a6 0x191c10481eb04ce) (w 0x193c573844d1762 0x288c50889dd139e 0x97c3d787ad0f6e 0x10fc20a89330c26)) (q (w 0x184a053c94d1026 0x254053809700ea 0xac00b805b0112 0x16e2ac80418082) (w 0xce4020896b0072 0x1aba015c0070056 0x1a3c16882050402 0x1b9c390827100d2)))))) (q (q (q (q (q (w 0x9ec01281eb1176 0x1d2453c83bb08fe 0x28ac15482ab16d6 0x14941158a11131e) (w 0x1eb43db8b770e9e 0x240c49c83590f5e 0x100404c80f512ca 0x16c0df83e504ce)) (q (w 0x25ac4b88017000e 0x1040158953103e 0x76a00bc5670012 0x14140d18a010116) (w 0x13cc2ed893708c6 0x14c45c40258012 0x2ee43d686130832 0x188c48a8025076e))) (q (q (w 0x2430f8b990512 0x1eb45dc8b58804b 0x24dc20583b70c26 0x154549802503f2) (w 0x25a42ed861f1732 0x5c0c18289000e 0x202411d40258012 0xeac015c20d04c2)) (q (w 0x4142ed86610073 0x188c39f4041802e 0xa2430f80f51606 0x14c02587c480a7) (w 0x5c02081050bb6 0x5c0378041804a 0x16e26a87568097 0x188c48882c90139)))) (q (q (q (w 0x16c49983b70c3e 0xa24003804b0502 0x12e01280170306 0x288c30981f90829) (w 0x1c2ed80530f8a 0x10540134053802e 0x14cc2f282cd1266 0x204c14480f50b46)) (q (w 0x14420a4027929a 0x1f1451186130702 0x14c4a680271606 0xa2401280410096) (w 0x40200bc567002e 0x7cc302835702e2 0x2c01087f103ee 0x1c2005c4350756))) (q (q (w 0x984114860505ce 0x5c09d40218bb6 0xeac0c580ba804b 0x1cc34a85d6804f) (w 0x12542d58227004e 0x2c02013c0bb0fe2 0x1060f5815d0dda 0x10d40cd8acd0bad)) (q (w 0x2ec24c82028097 0x5c57040518cf2 0x11d402040538012 0x113422981bb0462) (w 0x1e3400289d50e92 0xfb2020c0f51422 0xedc02087d10646 0x16cc4da405b955e))))) (q (q (q (q (w 0x18bc1b08af106aa 0x28443c6844d08a6 0x109a034c0f509e6 0x1c600b861304f6) (w 0x277425f820900b5 0x1c43d787ad00d2 0x238c4ae8955125e 0x5c00383c31016)) (q (w 0x1574012822900a6 0x7ec227804080b7 0x31c2d985f1136a 0x1e34229846515e2) (w 0x10655786791422 0x2dc44da8b17082d 0x23e4380863b0456 0x29e413387c50f8e))) (q (q (w 0x1b940f2846503be 0x22c432184ab0986 0x1f44578827b0b66 0x19e402980410e16) (w 0x16c21180250452 0x2574471880b000e 0x1b92020c01712aa 0x1c0208339085e)) (q (w 0x1062ae805b0cf2 0x2434013801900e1 0x19e40128007000a 0x5c4ae88e30082) (w 0x144038401980a6 0x643d74027800e 0x15740208025004e 0x4ea00cc0170496)))) (q (q (q (w 0x5c00c824b00de 0x8ac13388f88033 0x1d243138aae804b 0x4ec002890d004a) (w 0x1ebc13d83fa804b 0x64471813b004a 0x108403f4025802e 0x12c400f8001146e)) (q (w 0x400280bc8003 0x28cc107813b0452 0x25245d88b23004a 0x238c508844d1016) (w 0x1c1e180170032 0x1ebc01b83fa8003 0x6400b895d0002 0xd3422d400180a6))) (q (q (w 0x2012c3bd08d6 0x600b824b0aba 0x7c37a818f00c9 0x8ac291820f043a) (w 0x4ec13d88b0804f 0x256c30f80f5029e 0x6400082890aba 0x1d22000c009002e)) (q (w 0x83c1a4844f006a 0x114c030858308ea 0x3d4508878d0376 0xa6c05a8404802f) (w 0x120405f810a8033 0xd7201ac2a3045a 0x9405240378b4a 0x1cf412e8b1b0296)))))))) (q (q (q (q (q (q (q (w 0x16942358059006e 0x277432387290b46 0x2416c40258962 0x14e00480668083) (w 0x225a02dc00916bd 0x2456f40618012 0xd8c230825c8013 0x1f4401b809f1632)) (q (w 0x168c2d28005006a 0x19e0a2850280cb 0x27c104809304ba 0x19a034c7770fa6) (w 0x24c012825d0ee6 0x168c2d2809f0412 0x9601b84b108d6 0x1dc0b280930a05))) (q (q (w 0x40c0d580a080cf 0x24c12e80a30a06 0x10423584b100ce 0x1b82033c3010be6) (w 0x99c171822b004e 0x1f5c327806700f2 0x1a438680250fa2 0x148c2f98b23006e)) (q (w 0xc0403285a30b4a 0x9e258804108d6 0x1c044ee824d0049 0x20401387c50f7e) (w 0x104180853d00ca 0x15c42af83330be6 0x7542a4816a804b 0x284013c0050e16)))) (q (q (q (w 0xccc13e80410322 0x78c0eb40378abe 0x1bbc0c786a7048a 0x96412e80d50332) (w 0xb8c115812504b6 0x1c2c3e8870104ce 0x1f142e685cf0a92 0x20458189ef110e)) (q (w 0x15c401280370506 0x148c13e80410602 0x9613b855f0666 0x99c12e82cb05c5) (w 0x27c57d83cf097a 0xddc181832480cb 0x1afc4da817f1366 0x1f4c3e887870f1a))) (q (q (w 0x81c37a873300ca 0x2ec4591821d00b2 0xfbc0208301089a 0x65c04740598506) (w 0xf3c44984bd0a86 0x1afc4da809f15f6 0x1efc3c0863b13ba 0xa0c02c87c50f8e)) (q (w 0xbdc016803713de 0xccc13d8025019a 0xf0c2a285230abe 0x57c18b827d0082) (w 0x5444bd8252804b 0x94200826a805b 0xe0a012c001000e 0x40038025021a))))) (q (q (q (q (w 0xde5818224804b 0x10400180a1001d 0xda001c15f04fa 0xc5c0018191007e) (w 0x28ea007c3f90082 0x103c0a5822508d6 0x644160804104a2 0x2a40bf809a806f)) (q (w 0x3e415482ab0b12 0x63c00a8543048a 0x1ad439e86f505d2 0x93c03d83b90776) (w 0x1b840f6802d04b2 0xdc171822b15ca 0x1e04380863b0e52 0x3c3e287c70f7e))) (q (q (w 0x191c10486430b92 0xfdc17b83010786 0xc0c8803f0c4e 0x941fc82c104fa) (w 0x1c020831702be 0x221c112400f8002 0x64401f800f0fa2 0xfe418b80410006)) (q (w 0x732001c001004a 0x65c0c7807d0b8e 0x64413b89bf006a 0x104180862304f6) (w 0x9ac08d83bf062e 0x187c066828905ee 0x1c04135855f0666 0x33413e80d10e22)))) (q (q (q (w 0xc5c020846b0c3e 0x1ca416084010512 0x1f1c3df83b70c76 0x34422987110f8a) (w 0x1c30f80cd07ee 0xc144846b04fa 0x4c00083170082 0xbc24940038002)) (q (w 0x19e4114836d0c0a 0x214001400f8ba6 0x1ac0ec8018802b 0x5c41d4803310d6) (w 0x1ed428d851702e6 0x2b5c2868018804b 0xa00cc1ef0562 0x1a016c0070086))) (q (q (w 0x1714024402f8086 0x10413e80050e16 0x401840058002 0x12c23281168063) (w 0x1634020822500a2 0x640f240358406 0x12ac15f82c1004a 0x1f4432183cf07da)) (q (w 0xd417b8225002e 0x66c101827b0b66 0xccc29183010cf2 0xc00384350abe) (w 0xb8c01381910456 0x9f40af826b0062 0x2a00bc0010082 0xb416040198cf2)))))) (q (q (q (q (q (w 0x413382e3000a 0x540368116800b 0x644007802f07ee 0x99c171822b000a) (w 0x1040038019009e 0x57c001800104fa 0xa002c0170002 0x157c199800500de)) (q (w 0x8400c400f8002 0x1984003800f04d6 0xe00080050006 0x1c1c03181290471) (w 0x190c10480ab16f6 0x277451184b10076 0x1edc3278a2b0f5a 0x2634483400588d6))) (q (q (w 0x3ba003c1f507da 0x3fc478400f81a6 0x11c448e401591e6 0x4a00bcb030c5a) (w 0x8f4000c0010006 0x8613980008007 0x4ea012c46b0221 0x98c00040278042)) (q (w 0x79c09581bc805b 0x26442e2402f8006 0xc012403186b6 0x1ebc5088016804b) (w 0x23bc157890a802f 0xc7c52c830c806b 0x190c53b88430b66 0x229c5a688ef120e)))) (q (q (q (w 0x294c4554037922e 0xee45d88af114a 0xb145b882070171 0x2ebc58c8bb10436) (w 0x24e449688f30b32 0x263c4ee87af1422 0xfe20a86130f5a 0x401682731375)) (q (w 0x16241bd825c8083 0xe1c14282070b0a 0x259423f862f0a4a 0x86c014845301ea) (w 0x26944c589530586 0x10406e82330062 0x1f9c01b803b007e 0x27744c789cf1456))) (q (q (w 0x1eb43db8a110f1a 0x100420a86130f5e 0x4013802d04ea 0x16c1798b9a8053) (w 0x284401384530012 0x21c5ad86130f5e 0x40148027005a 0xc400a88f68013)) (q (w 0x1845798a40802b 0x544a989031252 0xec30987af007e 0x28ac3f38009006e) (w 0x1edc4ee898f139e 0x9d404386130f5a 0x40138029005a 0x234225820a8013))))) (q (q (q (q (w 0x18b401a82331296 0x28444e7826f1606 0x105430987af0f5a 0xb413a82890802) (w 0x2430f802701ea 0x5c30940158002 0x15e420a80150502 0x260048289004e)) (q (w 0x2e00082730015 0x5607380e90325 0x24a4482809111e1 0x5cc2328471060e) (w 0xbe42c684930c5a 0x19e400585d30102 0x5c40088306802f 0xdac1ce40118cf2))) (q (q (w 0x88c113806b0066 0xd5c1a58af100a6 0x24a40a880068053 0x11c423a892103d6) (w 0xa94014813f0022 0x4bc010804d144e 0x3d4229874f08ca 0x1edc51587e7002a)) (q (w 0x28443d689dd002e 0x2c1d286130f5e 0x2401682750cf2 0xaa003c001004e) (w 0x9c33c80070bb6 0x412003c0090756 0x2a003c0070042 0x9cc00d40098cf2)))) (q (q (q (w 0x189c003c001000e 0x4613a80008017 0x8e200bc00307f9 0x20c00040038006) (w 0x24b425f89528003 0x105200dc011011a 0x1f8c112402b8802 0x273c00d403181ea)) (q (w 0x151430980050f5a 0x28440184005804e 0x2c00386130f5e 0x2e0088027074a) (w 0x100401580050449 0x9c0038009005a 0x840b18395020a 0x140058488800b))) (q (q (w 0x1600386230042 0x14003c02100a9 0x1142005c301000b 0x6e002826b0042) (w 0x9627489fd0049 0x4501846504f1 0x1c1718425003a 0x3ac00d8081000a)) (q (w 0x441718191058a 0xf7407d4001800a 0x3540f5820f003e 0x2ec45d7821b0342) (w 0x1c34508825713e2 0x12c427587d30fa2 0x76003800b058a 0x7400083d30581))))))) (q (q (q (q (q (w 0x9dc01682e301d6 0xc5c0c8815f0022 0x600280210666 0x8400080190035) (w 0x66086801a8003 0xcf401282250001 0x4413b80190582 0xb4171831702be)) (q (w 0x600280070016 0x600080090035 0xb041fc833d0079 0x100400282e304ee) (w 0x3ac30f83f70512 0xb400d80010c46 0x6c00480050022 0x3ac0fe8a528003))) (q (q (w 0xebc23d82e30322 0x67a004c005000e 0x3400d84eb001e 0x1f143df870d13ba) (w 0xb8c0af8b5b08a6 0xa5418b847b0512 0x14016801b0002 0x27f4001400d800e)) (q (w 0x3416083f90d36 0x57c0088277073e 0x11ec144802d05c6 0x2c0008295062e) (w 0x6a001c005000e 0x1de2001c003002a 0x8940c880eb058a 0xa240af808107ee)))) (q (q (q (w 0xb041d7802d05c6 0x9dc00082950006 0xba001c0050022 0x2402b82830f7e) (w 0x17c5ad82c1056a 0x17cc18b84b1002e 0x11c41d8801b0a8a 0xb8c00082950006)) (q (w 0x57c2d185a50b26 0x2c01680cd0c3e 0x163418d8005000e 0x1400d80cd0ba6) (w 0xd2458d80468013 0x1ab42e585c913ba 0x27bc3df8237046a 0x57c3fc81dd0962))) (q (q (w 0x2d6c2bc82f707ee 0xc23883b10036 0xb41718001052a 0x1c00283170012) (w 0x112006c01b002a 0xb2c34d87750fa2 0x4740a1888704da 0x11c41d885f302be)) (q (w 0x2417182950006 0xfe418b802d0582 0x1c0068001056a 0x3ac0ee400f800a) (w 0x3c30f862307ee 0x2400082950006 0x260038005005a 0x400d80110749))))) (q (q (q (w 0x9dc0be81b2801f 0x3c01682e30022 0x14001800d0582 0x4843688430802b) (w 0x6f401184590052 0x278c3a38255009a 0x28643ac805d0042 0x4413b869b01ba)) (q (w 0xec400d801507ee 0xb8c000829508e2 0x12fc0078009005a 0x1c001800d0582) (w 0xe2000c0050016 0x19e4000815f0bb6 0x4c002801b0012 0xa))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h50 h52 h58 h59 h64 h92 h96 h100 h114 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u36 := (R u100 Z1799 100)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474192 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3920,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1124 7),Z2214,(R Z2908 u116 116)⟩,⟨⟨(R u71 Z303 71),Z3997,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u92 Z1421 92),Z2345,Z3320⟩,⟨⟨Z531,Z4075,Z531,Z531⟩,(R u1 Z1650 1),(R Z2458 u64 64),Z3566⟩,⟨(R u1 Z806 1),(R u7 Z1978 7),Z2713,Z3778⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3938,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1196,Z2242,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4015,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1487,Z2374,Z3375⟩,⟨⟨(R u6 Z638 6),Z4118,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1760,Z2487,Z3606⟩,⟨Z900,(R u100 Z2043 100),Z2768,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3959,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1275,(R u100 Z2266 100),Z3231⟩,⟨⟨Z434,Z4034,Z434,Z434⟩,Z1545,Z2396,Z3427⟩,⟨⟨(R u7 Z688 7),Z4136,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R u100 Z1851 100) u116 116),(R u50 Z2560 50),Z3690⟩,⟨Z954,Z2086,Z2815,Z3874⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3977,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R Z1374 u89 89) u123 123),(R u125 Z2305 125),Z3298⟩,⟨⟨Z493,Z4055,Z493,Z493⟩,(R u96 Z1569 96),Z2421,Z3481⟩,⟨⟨Z735,Z4159,Z735,Z735⟩,(R u6 Z1924 6),(R u52 Z2652 52),Z3733⟩,⟨(R u6 Z1063 6),Z2161,Z2840,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3924,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1130 7),(R Z2221 u123 123),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z311 71),Z4003,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1433,Z2354,Z3328⟩,⟨⟨(R Z552 u28 28),Z4081,(R Z552 u28 28),(R Z552 u28 28)⟩,Z1661,Z2462,Z3572⟩,⟨Z845,(R u71 Z1997 71),(R Z2725 u61 61),Z3793⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3943,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u96 Z1207 96),Z2253,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u1 Z377 1),Z4021,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1499,Z2381,Z3382⟩,⟨⟨(R u6 Z647 6),Z4122,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u100 Z1774 100),(R u57 (R u50 Z2497 50) 57),Z3620⟩,⟨Z916,Z2051,Z2782,Z3841⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3963,(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R Z1293 u28 28) u58 58),Z2276,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z443,Z4040,Z443,Z443⟩,Z1550,Z2407,Z3437⟩,⟨⟨(R u7 Z697 7),Z4141,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1869,(R u52 Z2601 52),Z3703⟩,⟨(R Z1000 u116 116),Z2122,Z2820,Z3878⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3981,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u96 (R u92 Z1407 92) 96),Z2331,Z3302⟩,⟨⟨Z504,Z4060,Z504,Z504⟩,(R u96 (R u92 Z1614 92) 96),Z2430,Z3509⟩,⟨⟨(R Z760 u32 32),Z4163,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u70 Z1949 70),(R u52 (R u50 Z2660 50) 52),Z3741⟩,⟨(R u6 Z1074 6),(R (R Z2167 u105 105) u122 122),Z2845,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1153 71),Z2226,Z3052⟩,⟨⟨Z315,Z4007,Z315,Z315⟩,(R Z1450 u61 61),Z2359,Z3337⟩,⟨⟨Z590,Z4086,Z590,Z590⟩,Z1698,Z2471,Z3579⟩,⟨Z856,(R u71 Z2004 71),Z2755,Z3806⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3947,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 Z1226 57),(R u100 Z2258 100),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4026,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u96 Z1509 96),Z2385,Z3388⟩,⟨⟨Z656,Z4127,Z656,Z656⟩,Z1786,(R u57 Z2506 57),Z3642⟩,⟨Z928,(R u57 Z2070 57),(R Z2804 u114 114),Z3860⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3969,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1322,Z2283,(R u125 Z3251 125)⟩,⟨⟨Z468,Z4045,Z468,Z468⟩,(R Z1558 u32 32),Z2412,Z3445⟩,⟨⟨(R u7 Z704 7),Z4145,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u6 Z1909 6),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3712⟩,⟨Z1022,Z2132,Z2829,Z3882⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3985,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u92 Z1411 92),Z2335,(R u96 Z3306 96)⟩,⟨⟨Z513,Z4066,Z513,Z513⟩,(R u96 (R u92 Z1625 92) 96),Z2434,Z3521⟩,⟨⟨(R u96 Z775 96),Z4167,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u7 Z1965 7),Z2700,Z3756⟩,⟨(R u70 Z1097 70),Z2177,Z2858,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3934,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1163,Z2233,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4011,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1454 u61 61),Z2368,Z3352⟩,⟨⟨(R Z602 u5 5),Z4113,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u100 Z1721 100),Z2483,Z3594⟩,⟨(R Z895 u114 114),Z2025,Z2761,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3951,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1234 57),Z2262,(R u125 Z3194 125)⟩,⟨⟨Z424,Z4030,Z424,Z424⟩,(R u96 Z1520 96),Z2389,Z3415⟩,⟨⟨(R u70 Z676 70),Z4131,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R u100 Z1846 100) u116 116),(R u50 Z2548 50),Z3665⟩,⟨Z939,(R u57 Z2078 57),Z2809,Z3864⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3973,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1345 u28 28) u59 59),(R Z2299 u61 61),Z3292⟩,⟨⟨Z480,Z4049,Z480,Z480⟩,(R u96 Z1563 96),Z2416,Z3470⟩,⟨⟨(R u71 Z723 71),Z4155,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u6 Z1918 6),(R (R Z2646 u113 113) u123 123),Z3718⟩,⟨Z1032,(R Z2141 u58 58),Z2836,Z3896⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3993,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u92 Z1416 92),Z2340,(R u96 Z3310 96)⟩,⟨⟨Z524,Z4071,Z524,Z524⟩,(R u96 (R u92 Z1631 92) 96),Z2439,Z3545⟩,⟨Z792,(R u7 Z1973 7),Z2706,Z3762⟩,⟨Z1105,(R Z2193 u59 59),Z2888,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3921,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u7 Z1126 7),(R (R Z2217 u105 105) u123 123),Z2909⟩,⟨⟨(R u71 Z308 71),Z3998,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1428,Z2346,Z3321⟩,⟨⟨Z534,Z4076,Z534,Z534⟩,(R u1 Z1653 1),(R Z2459 u64 64),Z3568⟩,⟨(R u1 Z809 1),(R u71 Z1991 71),(R Z2721 u61 61),Z3780⟩⟩,⟨⟨⟨Z35,Z3939,Z35,Z35⟩,(R u96 Z1198 96),Z2250,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u1 Z370 1),Z4016,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1488,Z2377,Z3376⟩,⟨⟨(R u6 Z641 6),Z4119,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1763,(R u57 (R u50 Z2490 50) 57),Z3610⟩,⟨Z903,Z2045,(R u50 Z2770 50),Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3960,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1277,(R u100 Z2267 100),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z437,Z4037,Z437,Z437⟩,Z1546,Z2398,Z3432⟩,⟨⟨(R u7 Z691 7),Z4137,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1858,(R (R u50 Z2566 50) u58 58),Z3691⟩,⟨(R u52 Z955 52),Z2117,Z2817,Z3875⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3978,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u96 (R u92 Z1402 92) 96),(R Z2324 u105 105),(R u96 Z3299 96)⟩,⟨⟨Z495,Z4057,Z495,Z495⟩,(R u96 Z1570 96),Z2425,Z3483⟩,⟨⟨Z739,Z4160,Z739,Z739⟩,(R u6 Z1925 6),(R u52 Z2654 52),Z3735⟩,⟨(R u6 Z1065 6),(R (R Z2164 u105 105) u122 122),Z2841,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3927,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1132,(R (R Z2222 u105 105) u123 123),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z312 71),Z4004,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1434,Z2356,Z3331⟩,⟨⟨(R Z553 u28 28),Z4082,(R Z553 u28 28),(R Z553 u28 28)⟩,(R u65 Z1670 65),Z2464,Z3574⟩,⟨Z847,(R u71 Z2000 71),(R Z2726 u61 61),Z3801⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3944,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u57 Z1220 57),(R u100 Z2254 100),Z3158⟩,⟨⟨(R u1 Z379 1),Z4022,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1500,Z2382,Z3384⟩,⟨⟨(R u6 Z650 6),Z4123,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u100 Z1775 100),(R u57 Z2499 57),Z3627⟩,⟨Z919,(R u100 Z2054 100),Z2783,Z3854⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3964,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1294 u58 58),Z2277,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z457,Z4042,Z457,Z457⟩,Z1552,Z2409,Z3439⟩,⟨⟨(R u7 Z700 7),Z4142,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1874 u5 5),(R Z2620 u59 59),Z3707⟩,⟨Z1009,Z2124,Z2821,Z3879⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3982,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u96 (R u92 Z1408 92) 96),Z2332,(R u96 Z3303 96)⟩,⟨⟨Z507,Z4061,Z507,Z507⟩,(R u96 (R u92 Z1619 92) 96),Z2431,Z3512⟩,⟨⟨(R Z763 u32 32),Z4164,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u70 Z1950 70),(R u52 (R u50 Z2662 50) 52),Z3746⟩,⟨(R u6 Z1076 6),(R (R Z2168 u105 105) u122 122),Z2849,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3931,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1155 71),Z2227,(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4008,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1451 u61 61),Z2361,Z3339⟩,⟨⟨Z596,Z4087,Z596,Z596⟩,(R u50 Z1701 50),Z2473,Z3589⟩,⟨(R u50 Z858 50),Z2005,(R u50 Z2758 50),Z3808⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3948,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 Z1229 57),Z2259,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u65 Z399 65),Z4027,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 Z1510 96),Z2386,Z3390⟩,⟨⟨(R u70 Z664 70),Z4128,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1789,(R u52 (R u50 Z2542 50) 52),Z3651⟩,⟨Z931,(R u57 Z2072 57),Z2806,Z3861⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3970,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1334,Z2291,(R u125 Z3253 125)⟩,⟨⟨Z474,Z4046,Z474,Z474⟩,(R Z1559 u32 32),Z2413,Z3446⟩,⟨⟨(R u7 Z706 7),Z4146,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u6 Z1912 6),(R (R Z2643 u113 113) u116 116),Z3713⟩,⟨(R Z1025 u5 5),Z2135,Z2833,Z3883⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3986,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u96 (R u92 Z1412 92) 96),Z2336,Z3307⟩,⟨⟨Z516,Z4067,Z516,Z516⟩,(R u96 (R u92 Z1626 92) 96),Z2435,Z3522⟩,⟨(R u96 Z781 96),(R u7 Z1967 7),Z2701,Z3758⟩,⟨(R u70 Z1099 70),Z2185,Z2859,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3935,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1176,Z2235,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4012,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1475 u89 89),Z2369,Z3353⟩,⟨⟨Z607,Z4114,Z607,Z607⟩,(R u100 Z1730 100),Z2484,Z3595⟩,⟨(R Z896 u114 114),(R Z2034 u36 36),Z2762,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3952,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1235 57),(R u100 Z2263 100),Z3198⟩,⟨⟨Z428,Z4031,Z428,Z428⟩,(R u96 Z1522 96),Z2390,Z3417⟩,⟨⟨(R u70 Z679 70),Z4132,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R u100 Z1848 100) u116 116),(R u50 Z2551 50),Z3666⟩,⟨Z942,(R u57 Z2080 57),Z2810,Z3866⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3974,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1346 u28 28) u59 59),(R Z2300 u61 61),Z3295⟩,⟨⟨Z481,Z4052,Z481,Z481⟩,(R u96 Z1564 96),Z2418,Z3471⟩,⟨⟨(R u71 Z729 71),Z4156,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u6 Z1920 6),(R u52 (R u50 Z2648 50) 52),Z3719⟩,⟨(R Z1055 u69 69),(R Z2142 u58 58),Z2837,Z3897⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3994,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u96 (R u92 Z1418 92) 96),Z2341,Z3317⟩,⟨⟨Z526,Z4072,Z526,Z526⟩,(R u96 Z1637 96),Z2440,Z3546⟩,⟨(R u1 Z795 1),(R u7 Z1974 7),Z2707,Z3763⟩,⟨Z1110,(R Z2194 u59 59),Z2889,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3922,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u7 Z1127 7),(R (R Z2219 u105 105) u123 123),(R Z2910 u116 116)⟩,⟨⟨(R u71 Z309 71),Z3999,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1430,Z2348,Z3323⟩,⟨⟨(R Z550 u28 28),Z4079,(R Z550 u28 28),(R Z550 u28 28)⟩,(R u1 Z1656 1),(R Z2460 u64 64),Z3569⟩,⟨(R u1 Z811 1),(R u71 Z1993 71),(R Z2722 u61 61),Z3786⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3940,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1202,(R u100 Z2251 100),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u1 Z373 1),Z4017,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1490,Z2379,Z3378⟩,⟨⟨(R u6 Z642 6),Z4120,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1768 u36 36),(R u57 (R u50 Z2493 50) 57),Z3611⟩,⟨Z907,(R u100 Z2048 100),(R u50 Z2771 50),Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3961,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1291 u28 28) u58 58),Z2268,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z440,Z4038,Z440,Z440⟩,Z1547,Z2399,Z3433⟩,⟨⟨(R u7 Z694 7),Z4138,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1860,Z2594,Z3696⟩,⟨(R Z972 u28 28),Z2118,Z2818,Z3876⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3979,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u92 Z1405 92),Z2329,(R u96 Z3300 96)⟩,⟨⟨Z496,Z4058,Z496,Z496⟩,Z1579,Z2427,Z3501⟩,⟨⟨Z746,Z4161,Z746,Z746⟩,(R u70 Z1938 70),(R u52 Z2656 52),Z3737⟩,⟨(R u6 Z1067 6),(R Z2165 u105 105),Z2843,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3928,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1142 71),Z2223,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z313 71),Z4005,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1440,Z2357,Z3333⟩,⟨⟨Z564,Z4084,Z564,Z564⟩,(R u65 Z1673 65),Z2465,Z3575⟩,⟨(R u50 Z849 50),(R u71 Z2002 71),Z2753,Z3803⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3945,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u57 Z1223 57),Z2255,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z382 1),Z4023,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1502 u32 32),Z2383,Z3385⟩,⟨⟨(R u6 Z651 6),Z4124,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u100 Z1778 100),(R u57 Z2502 57),Z3632⟩,⟨Z921,Z2061,Z2793,Z3858⟩⟩,⟨⟨⟨Z188,Z3967,Z188,Z188⟩,(R (R Z1295 u28 28) u58 58),Z2280,(R u125 Z3239 125)⟩,⟨⟨Z460,Z4043,Z460,Z460⟩,Z1553,Z2410,Z3441⟩,⟨⟨(R u7 Z701 7),Z4143,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1875 u5 5),Z2639,Z3708⟩,⟨Z1013,Z2126,Z2823,Z3880⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3983,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u92 Z1409 92),Z2333,Z3304⟩,⟨⟨Z510,Z4062,Z510,Z510⟩,(R u96 Z1621 96),Z2432,Z3517⟩,⟨⟨(R u96 Z768 96),Z4165,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u70 Z1951 70),(R u52 Z2665 52),Z3749⟩,⟨(R u6 Z1077 6),(R Z2169 u122 122),Z2850,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3932,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1156 71),Z2229,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4009,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1452 u61 61),Z2366,Z3341⟩,⟨⟨Z599,Z4088,Z599,Z599⟩,(R u50 Z1710 50),Z2476,Z3591⟩,⟨(R u50 Z860 50),Z2011,(R u50 Z2759 50),Z3823⟩⟩,⟨⟨⟨Z88,Z3949,Z88,Z88⟩,(R u57 Z1231 57),(R u100 Z2260 100),(R u125 Z3186 125)⟩,⟨⟨(R u65 Z405 65),Z4028,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u96 Z1511 96),Z2387,Z3412⟩,⟨⟨(R u70 Z670 70),Z4129,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1798,(R u52 (R u50 Z2545 50) 52),Z3661⟩,⟨Z933,(R u57 Z2074 57),Z2807,Z3862⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3971,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1339,Z2294,(R Z3262 u123 123)⟩,⟨⟨Z477,Z4047,Z477,Z477⟩,(R u96 Z1561 96),Z2414,Z3458⟩,⟨⟨(R u71 Z717 71),Z4153,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u6 Z1914 6),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3715⟩,⟨(R Z1027 u5 5),(R Z2138 u58 58),Z2834,Z3884⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3987,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u96 (R u92 Z1413 92) 96),Z2337,(R u96 Z3308 96)⟩,⟨⟨Z519,Z4068,Z519,Z519⟩,(R u96 Z1627 96),Z2436,Z3524⟩,⟨(R u96 Z784 96),(R u7 Z1968 7),Z2703,Z3759⟩,⟨(R u70 Z1102 70),Z2188,(R Z2883 u64 64),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1187 u32 32),Z2236,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4013,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1481,Z2371,Z3372⟩,⟨⟨(R Z631 u69 69),Z4115,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1744 u114 114),Z2485,Z3596⟩,⟨Z898,(R u100 Z2038 100),(R u50 Z2764 50),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3957,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1269,(R u100 Z2264 100),(R Z3210 u122 122)⟩,⟨⟨Z431,Z4032,Z431,Z431⟩,(R u96 Z1523 96),Z2392,Z3424⟩,⟨⟨Z682,Z4134,Z682,Z682⟩,(R (R u100 Z1849 100) u116 116),(R u52 (R u50 Z2554 50) 52),Z3670⟩,⟨Z950,(R u57 Z2081 57),Z2811,Z3868⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3975,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1348 u59 59),(R Z2301 u61 61),Z3296⟩,⟨⟨Z484,Z4053,Z484,Z484⟩,(R u96 Z1565 96),Z2419,Z3472⟩,⟨⟨(R u71 Z730 71),Z4157,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u6 Z1921 6),(R u52 (R u50 Z2649 50) 52),Z3722⟩,⟨(R Z1056 u69 69),(R Z2143 u58 58),Z2838,Z3898⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3995,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u96 (R u92 Z1419 92) 96),Z2342,Z3318⟩,⟨⟨Z527,Z4073,Z527,Z527⟩,(R u1 Z1644 1),Z2442,Z3563⟩,⟨(R u1 Z798 1),(R u7 Z1976 7),Z2710,Z3775⟩,⟨(R u7 Z1120 7),(R Z2195 u59 59),(R Z2906 u116 116),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3923,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u7 Z1129 7),(R (R Z2220 u105 105) u123 123),(R Z2911 u116 116)⟩,⟨⟨(R u71 Z310 71),Z4000,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1431,Z2351,Z3327⟩,⟨⟨(R Z551 u28 28),Z4080,(R Z551 u28 28),(R Z551 u28 28)⟩,(R u1 Z1659 1),(R Z2461 u64 64),Z3570⟩,⟨Z814,(R u71 Z1994 71),(R Z2724 u61 61),Z3787⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3941,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u96 Z1204 96),Z2252,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u1 Z376 1),Z4018,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1491,Z2380,Z3380⟩,⟨⟨(R u6 Z644 6),Z4121,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1769 u36 36),(R u57 (R u50 Z2496 50) 57),Z3613⟩,⟨Z913,(R u100 Z2049 100),Z2781,Z3840⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3962,(R Z163 u36 36),(R Z163 u36 36)⟩,(R (R Z1292 u28 28) u58 58),(R u100 Z2269 100),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z442,Z4039,Z442,Z442⟩,Z1549,Z2401,Z3434⟩,⟨⟨(R u7 Z695 7),Z4139,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1866,(R u52 Z2600 52),Z3701⟩,⟨(R u92 Z982 92),Z2121,Z2819,Z3877⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3980,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u96 (R u92 Z1406 92) 96),Z2330,Z3301⟩,⟨⟨Z500,Z4059,Z500,Z500⟩,Z1586,Z2429,Z3505⟩,⟨⟨Z752,Z4162,Z752,Z752⟩,(R u70 Z1944 70),(R u52 (R u50 Z2658 50) 52),Z3739⟩,⟨(R u6 Z1073 6),(R (R Z2166 u105 105) u122 122),Z2844,Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3929,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1146 71),Z2224,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4006,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1442,Z2358,Z3335⟩,⟨⟨Z575,Z4085,Z575,Z575⟩,Z1693,Z2470,Z3578⟩,⟨(R u50 Z854 50),(R u71 Z2003 71),(R u50 Z2754 50),Z3805⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3946,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u57 Z1225 57),(R u100 Z2257 100),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z386 1),Z4024,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1505 u32 32),Z2384,Z3386⟩,⟨⟨(R u6 Z653 6),Z4126,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u100 Z1780 100),(R u57 Z2505 57),Z3635⟩,⟨Z924,(R u57 Z2067 57),Z2794,Z3859⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3968,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1320 u89 89) u122 122),Z2281,(R u125 Z3240 125)⟩,⟨⟨Z466,Z4044,Z466,Z466⟩,(R Z1555 u32 32),Z2411,Z3443⟩,⟨⟨(R u7 Z703 7),Z4144,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1901 u69 69),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3710⟩,⟨Z1019,Z2130,Z2824,Z3881⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3984,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u92 Z1410 92),Z2334,(R u96 Z3305 96)⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,(R u96 (R u92 Z1624 92) 96),Z2433,Z3519⟩,⟨⟨(R u96 Z771 96),Z4166,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u7 Z1962 7),(R u52 (R Z2672 u36 36) 52),Z3754⟩,⟨(R u70 Z1093 70),Z2170,Z2856,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1158,Z2230,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4010,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1453 u61 61),Z2367,Z3351⟩,⟨⟨(R Z601 u5 5),Z4089,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1715 u36 36),Z2482,Z3593⟩,⟨(R u50 Z863 50),Z2019,(R u50 Z2760 50),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3950,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1232 57),Z2261,(R u125 Z3187 125)⟩,⟨⟨Z421,Z4029,Z421,Z421⟩,Z1514,Z2388,Z3413⟩,⟨⟨(R u70 Z674 70),Z4130,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u100 Z1826 100),(R u50 Z2547 50),Z3663⟩,⟨Z937,(R u57 Z2076 57),Z2808,Z3863⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3972,(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R Z1344 u28 28) u59 59),(R Z2297 u61 61),Z3291⟩,⟨⟨Z478,Z4048,Z478,Z478⟩,(R u96 Z1562 96),Z2415,Z3469⟩,⟨⟨(R u71 Z721 71),Z4154,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u6 Z1915 6),(R (R Z2645 u116 116) u123 123),Z3716⟩,⟨(R Z1028 u5 5),(R Z2140 u58 58),Z2835,Z3885⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3988,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u96 (R u92 Z1414 92) 96),Z2339,(R u96 Z3309 96)⟩,⟨⟨Z521,Z4069,Z521,Z521⟩,(R u96 (R u92 Z1630 92) 96),Z2437,Z3539⟩,⟨Z787,(R u7 Z1971 7),Z2704,Z3760⟩,⟨(R u70 Z1103 70),(R Z2191 u59 59),Z2887,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3937,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1193,Z2239,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4014,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1486,Z2372,Z3373⟩,⟨⟨(R u6 Z635 6),Z4117,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1746,Z2486,Z3602⟩,⟨Z899,(R u100 Z2042 100),Z2767,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3958,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1274,Z2265,Z3211⟩,⟨⟨Z433,Z4033,Z433,Z433⟩,Z1534,Z2394,Z3425⟩,⟨⟨Z686,Z4135,Z686,Z686⟩,(R (R u100 Z1850 100) u116 116),(R u52 (R u50 Z2557 50) 52),Z3689⟩,⟨Z951,(R u57 Z2083 57),Z2814,Z3873⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3976,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u92 Z1356 92),(R Z2302 u61 61),(R u96 Z3297 96)⟩,⟨⟨Z490,Z4054,Z490,Z490⟩,(R u96 Z1566 96),Z2420,Z3479⟩,⟨⟨(R u71 Z732 71),Z4158,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u6 Z1923 6),(R u52 (R u50 Z2651 50) 52),Z3724⟩,⟨Z1057,Z2154,Z2839,Z3899⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3996,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u96 (R u92 Z1420 92) 96),Z2343,Z3319⟩,⟨⟨Z528,Z4074,Z528,Z528⟩,(R u1 Z1647 1),(R Z2456 u64 64),Z3564⟩,⟨(R u1 Z804 1),(R u7 Z1977 7),Z2712,Z3776⟩,⟨(R u7 Z1122 7),(R Z2196 u59 59),(R Z2907 u116 116),Z3919⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
