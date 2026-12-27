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
private def s2474191 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3473789) (lf 155655) (lf 155655)) (lf 96768366002340) (lf 7449731147) (lf 139104127639725)) (node (node (lf 1695919) (lf 11274616849) (lf 1695919) (lf 1695919)) (lf 31339638579237) (lf 118761685827734) (lf 2072763)) (node (node (lf 31337759301653) (lf 128655075131446) (lf 31337759301653) (lf 31337759301653)) (lf 16980091061) (lf 123709890928845) (lf 3260687)) (node (lf 14966841503) (lf 12027736546106338197510) (lf 9445746397716005126304) (lf 3195211))) (node (node (node (lf 1089541) (lf 12214255621) (lf 1089541) (lf 1089541)) (lf 3020251173) (lf 62128917192781) (lf 61030076833871)) (node (node (lf 5570224147) (lf 16107315312) (lf 5570224147) (lf 5570224147)) (lf 1499191) (lf 14564384921) (lf 69826438225983)) (node (node (lf 972865490711134344) (lf 119860995244116) (lf 972865490711134344) (lf 972865490711134344)) (lf 12819292335) (lf 53332690001999) (lf 3277083)) (node (lf 6644080675) (lf 14564335813) (lf 892997) (lf 3539285))) (node (node (node (lf 1630343) (lf 2031621) (lf 1630343) (lf 1630343)) (lf 3154468903) (lf 5839151123) (lf 131407411994799)) (node (node (lf 99516339626131) (lf 131951596797976) (lf 99516339626131) (lf 99516339626131)) (lf 1405154423445192728) (lf 52232909840411) (lf 17249050873)) (node (node (lf 2214830101) (lf 123159932829786) (lf 2214830101) (lf 2214830101)) (lf 17248428193) (lf 140202833862815) (lf 3424565)) (node (lf 3557105701) (lf 120410416455883) (lf 843817) (lf 3490145))) (node (node (node (lf 1679533) (lf 14362001415) (lf 1679533) (lf 1679533)) (lf 16174686383) (lf 120960776315076) (lf 1085498367919390896)) (node (node (lf 84022336846697872777953286) (lf 100067638165556) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33539064504365) (lf 68725718605901) (lf 3416479)) (node (node (lf 2214846487) (lf 139653412798566) (lf 2214846487) (lf 2214846487)) (lf 13624729795) (lf 53332690018385) (lf 3473723)) (node (lf 100616656707747) (lf 13758980293) (lf 1941613) (lf 3457393)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (lf 32438613270563) (lf 14027448523) (lf 1135039063399415980)) (node (node (lf 270353) (lf 14227767313) (lf 270353) (lf 270353)) (lf 33538930286629) (lf 53332287348821) (lf 1925339)) (node (node (lf 31338296188949) (lf 139650191573046) (lf 31338296188949) (lf 31338296188949)) (lf 1564735) (lf 139103322218653) (lf 3195157)) (node (lf 53328528777241) (lf 14430101703) (lf 876643) (lf 3178833))) (node (node (node (lf 565253) (lf 14227767301) (lf 565253) (lf 565253)) (lf 7315234853) (lf 132506252353743) (lf 69826438291535)) (node (node (lf 10403111059) (lf 16912621692) (lf 10403111059) (lf 10403111059)) (lf 11437233557518980268054) (lf 123709622493337) (lf 1720444884026638398)) (node (node (lf 50031738707987) (lf 131955623329876) (lf 50031738707987) (lf 50031738707987)) (lf 17114325151) (lf 69825498701855) (lf 3244321)) (node (lf 6644129827) (lf 118761216065732) (lf 1603340847549022244) (lf 3490135))) (node (node (node (lf 237585) (lf 17046741118) (lf 237585) (lf 237585)) (lf 7449600047) (lf 1744981) (lf 9372022478413690945710)) (node (node (lf 117108525703317) (lf 98967321215016) (lf 117108525703317) (lf 117108525703317)) (lf 34638710399019) (lf 12765561280206010400794) (lf 141303956250849)) (node (node (lf 85837127663781805736280084) (lf 138553095848026) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1153025970829394080) (lf 140202699579599) (lf 3359031)) (node (lf 99517413499043) (lf 129207314768067) (lf 61030211084363) (lf 3424613))) (node (node (node (lf 647185) (lf 15033171975) (lf 647185) (lf 647185)) (lf 16174686377) (lf 1761367) (lf 811091)) (node (node (lf 100615985504407) (lf 123157382692916) (lf 100615985504407) (lf 100615985504407)) (lf 68723570860061) (lf 53332555767837) (lf 3547567)) (node (node (lf 4228112411) (lf 139653681234026) (lf 4228112411) (lf 4228112411)) (lf 5704818755) (lf 12986944728738600452128) (lf 3277119)) (node (lf 127005875314855) (lf 15906513101) (lf 7315742797) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (lf 10994520702001000833058) (lf 13893198023) (lf 62129856929895)) (node (node (lf 1450129) (lf 14630469649) (lf 1450129) (lf 1450129)) (lf 11363446580124630417428) (lf 123709622509781) (lf 208915598770268)) (node (node (lf 84628054252200188107210760) (lf 123157785346106) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 69823216705567) (lf 9298167940976811278492) (lf 3211543)) (node (lf 15100813471) (lf 127007486173379) (lf 6913024067) (lf 3162451))) (node (node (node (lf 1613957) (lf 14630821978) (lf 1613957) (lf 1613957)) (lf 11879686309) (lf 16175079633) (lf 132507192090831)) (node (node (lf 46731190509587) (lf 100065759117336) (lf 46731190509587) (lf 46731190509587)) (lf 12752183446) (lf 16711950553) (lf 1153061708313116862)) (node (node (lf 120409073868947) (lf 119861129461846) (lf 120409073868947) (lf 120409073868947)) (lf 9371806279240076607646) (lf 105785658228184424395685918) (lf 3424547)) (node (lf 11476983971) (lf 118761216049288) (lf 13208364209366475784230) (lf 3490139))) (node (node (node (lf 630813) (lf 11274616839) (lf 630813) (lf 630813)) (lf 16040468655) (lf 51132995624981) (lf 13577312605488510795824)) (node (node (lf 7822122132367603810436) (lf 119858042454056) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 34638576050203) (lf 1810525) (lf 9482770506747171700960)) (node (node (lf 10805813397) (lf 131956428636256) (lf 10805813397) (lf 10805813397)) (lf 5033730115) (lf 9371954918371161194654) (lf 3522871)) (node (lf 810742502000967812) (lf 5167996997) (lf 61030076801067) (lf 3178857))) (node (node (node (lf 9961593105864873607174) (lf 16107044871) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187603) (lf 103366625961301253300994070) (lf 17181909208)) (node (node (lf 118208171532435) (lf 16644472884) (lf 118208171532435) (lf 118208171532435)) (lf 11658900734477227884572) (lf 68725718556701) (lf 3195149)) (node (node (lf 6375858207) (lf 16913465468) (lf 6375858207) (lf 6375858207)) (lf 14295802051) (lf 123710025212065) (lf 3457347)) (node (lf 127005875364007) (lf 8707854109071898132676) (lf 8389533805) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 10201636888) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 16040845519) (lf 69826572574823)) (node (node (lf 1812111379) (lf 15436226662) (lf 1812111379) (lf 1812111379)) (lf 12617949348) (lf 15101272279) (lf 17249050861)) (node (node (lf 119307817394327) (lf 16644522042) (lf 119307817394327) (lf 119307817394327)) (lf 11732696719070564040734) (lf 53332690034775) (lf 3490073)) (node (lf 8264866511433774596240) (lf 14027382981) (lf 893027) (lf 3391829))) (node (node (node (lf 581639) (lf 15436128358) (lf 581639) (lf 581639)) (lf 15906218149) (lf 5704933443) (lf 132507192058031)) (node (node (lf 46732801187861) (lf 119856968712216) (lf 46732801187861) (lf 46732801187861)) (lf 31339772813353) (lf 9150593986187843240088) (lf 141304358904033)) (node (node (lf 2214830107) (lf 131955757547606) (lf 2214830107) (lf 2214830107)) (lf 17248542881) (lf 123710025162959) (lf 3260715)) (node (lf 2751766563) (lf 58829979639883) (lf 15503769766) (lf 3318163))) (node (node (node (lf 1679505) (lf 12482723847) (lf 1679505) (lf 1679505)) (lf 16040583343) (lf 12544200349672429731860) (lf 141303419363537)) (node (node (lf 47830433718291) (lf 131952670539816) (lf 47830433718291) (lf 47830433718291)) (lf 11584825526706189451290) (lf 53332555816989) (lf 3219847)) (node (node (lf 14832345237) (lf 128658296356966) (lf 14832345237) (lf 14832345237)) (lf 6644392003) (lf 1843297) (lf 3309881)) (node (lf 56628540153895) (lf 7315529805) (lf 13355929156955920744490) (lf 3457387))) (node (node (node (lf 1433735) (lf 16912449543) (lf 1433735) (lf 1433735)) (lf 3959840803) (lf 12617996332616565440534) (lf 17181909208)) (node (node (lf 7895918115861830975622) (lf 117659958689846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916399665325) (lf 139103322218715) (lf 3326221)) (node (lf 14966595743) (lf 1630279) (lf 123709890896033) (lf 3342661)) (node (lf 1384489) (lf 6376005711) (lf 139104396091627) (lf 3375485))))) (node (node (node (node (node (lf 548871) (lf 3506557) (lf 548871) (lf 548871)) (lf 92919873962120) (lf 6375989319) (lf 139104396091597)) (node (node (lf 927837191354318982) (lf 12080021521) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339638579221) (lf 999917878962077846) (lf 2089195)) (node (node (lf 31338296188951) (lf 131953610063926) (lf 31338296188951) (lf 31338296188951)) (lf 16980091053) (lf 139103322218709) (lf 3293455)) (node (lf 8191210140627843104918) (lf 13893165251) (lf 9445746397715736690848) (lf 3244363))) (node (node (node (lf 73733) (lf 12214902838) (lf 73733) (lf 73733)) (lf 4094009387) (lf 12396716465226540220432) (lf 61030076833839)) (node (node (lf 5570256915) (lf 2031633) (lf 5570256915) (lf 5570256915)) (lf 34638307581975) (lf 136903762043033) (lf 210015244632158)) (node (node (lf 972865490711117960) (lf 123159530176596) (lf 972865490711117960) (lf 972865490711117960)) (lf 12819292319) (lf 69825498701911) (lf 3522845)) (node (lf 2886000675) (lf 14027366537) (lf 892965) (lf 3359063))) (node (node (node (lf 9740061023700435124228) (lf 2031749) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228243499) (lf 6107586627) (lf 140203773452495)) (node (node (lf 117108525670547) (lf 16644243480) (lf 117108525670547) (lf 117108525670547)) (lf 1405154423310975000) (lf 12765570287955625001034) (lf 141304224686305)) (node (node (lf 4093911069) (lf 126458467762266) (lf 4093911069) (lf 4093911069)) (lf 104466222547104) (lf 122610245099727) (lf 3473717)) (node (lf 3557138469) (lf 129206509478091) (lf 925737) (lf 3514795))) (node (node (node (lf 918828892453732484) (lf 14362402902) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686313) (lf 120960776315028) (lf 9445818464107209818288)) (node (node (lf 87421443301523) (lf 102266661453876) (lf 87421443301523) (lf 87421443301523)) (lf 33539064504349) (lf 68725718605853) (lf 3449251)) (node (node (lf 4228128799) (lf 131957099724906) (lf 4228128799) (lf 4228128799)) (lf 111063963566275) (lf 53332690018337) (lf 3506491)) (node (lf 127004935774371) (lf 15906480331) (lf 7584194667) (lf 3482023)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408255) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831877675) (lf 14027448519) (lf 1080994218401956012)) (node (node (lf 663569) (lf 14228267092) (lf 663569) (lf 663569)) (lf 31339638464533) (lf 48934106603545) (lf 1925307)) (node (node (lf 48932092846101) (lf 116560715481146) (lf 48932092846101) (lf 48932092846101)) (lf 34638576148527) (lf 139103053717709) (lf 3227925)) (node (lf 10625473221738958618640) (lf 15503843527) (lf 811075) (lf 3211601))) (node (node (node (lf 1122437) (lf 14228168788) (lf 1122437) (lf 1122437)) (lf 7315365933) (lf 15101206733) (lf 69826438291503)) (node (node (lf 1220629) (lf 17046683665) (lf 1220629) (lf 1220629)) (lf 11437260579116744491030) (lf 16711885013) (lf 1720444884026638398)) (node (node (lf 10404224882845128286226) (lf 16644735060) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911309471) (lf 69825364451415) (lf 3277089)) (node (lf 87650737709102135901454371) (lf 114362498449544) (lf 1892455) (lf 3359067))) (node (node (node (lf 368657) (lf 1187847) (lf 368657) (lf 368657)) (lf 11879702699) (lf 51133264076883) (lf 1974385)) (node (node (lf 117110136316053) (lf 100066832859176) (lf 117110136316053) (lf 117110136316053)) (lf 34638710399003) (lf 12765570287405265141786) (lf 17249018097)) (node (node (lf 10805813403) (lf 139652607492186) (lf 10805813403) (lf 10805813403)) (lf 140750240481440) (lf 140202699579551) (lf 3408183)) (node (lf 99517413531813) (lf 1053955576194228418) (lf 61030211084331) (lf 3457381))) (node (node (node (lf 385055) (lf 15435874311) (lf 385055) (lf 385055)) (lf 3691421747) (lf 47834326425623) (lf 811059)) (node (node (lf 118208171548823) (lf 126455917625396) (lf 118208171548823) (lf 118208171548823)) (lf 68723570810925) (lf 68725987057741) (lf 3383707)) (node (node (lf 6375596059) (lf 16644964464) (lf 6375596059) (lf 6375596059)) (lf 5704884293) (lf 12986944728738332016672) (lf 3309887)) (node (lf 100617059360931) (lf 14832738501) (lf 7315742765) (lf 3473779)))) (node (node (node (node (lf 1204359) (lf 1089543) (lf 1204359) (lf 1204359)) (lf 10994736874783114616866) (lf 16040714443) (lf 69826572574827)) (node (node (lf 1712273) (lf 15033171985) (lf 1712273) (lf 1712273)) (lf 11363464594523139899412) (lf 14564384981) (lf 208915598770236)) (node (node (lf 84628054252200188107194376) (lf 126456320278586) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 69823216672815) (lf 9298154428528259072156) (lf 3277079)) (node (lf 10805813401) (lf 127008023044291) (lf 6913024035) (lf 3227987))) (node (node (node (lf 73735) (lf 15033171973) (lf 73735) (lf 73735)) (lf 12685025453) (lf 8855446076609906966672) (lf 132507192090799)) (node (node (lf 46732801122323) (lf 102264782405656) (lf 46732801122323) (lf 46732801122323)) (lf 12282282134) (lf 15101272217) (lf 141304359002361)) (node (node (lf 837756402579759250) (lf 123159664394326) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819341489) (lf 123710025195735) (lf 3457315)) (node (lf 93469629776035) (lf 1663051) (lf 131407143297191) (lf 3539291))) (node (node (node (lf 630829) (lf 11275395112) (lf 630829) (lf 630829)) (lf 11745452199) (lf 46734814781461) (lf 141303419363565)) (node (node (lf 7822230220957683957892) (lf 123156577386536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11584834534455804051498) (lf 53332555817045) (lf 3162371)) (node (node (lf 12684894365) (lf 16644833376) (lf 12684894365) (lf 12684894365)) (lf 6644342851) (lf 9371954918371161129118) (lf 3178809)) (node (lf 1368103) (lf 6241755211) (lf 13355938164705535475786) (lf 3359083))) (node (node (node (lf 1302673) (lf 16107233392) (lf 1302673) (lf 1302673)) (lf 3959873587) (lf 12617996333166656897046) (lf 2097401)) (node (node (lf 118209782145171) (lf 138550545711156) (lf 118209782145171) (lf 118209782145171)) (lf 12685107381) (lf 105180088500219139439820828) (lf 3244301)) (node (node (lf 10805829787) (lf 17047683198) (lf 10805829787) (lf 10805829787)) (lf 117111747289283) (lf 123710025179297) (lf 3178821)) (node (lf 6715398561535624495238) (lf 1695823) (lf 68727060930605) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 11274616837) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 8781650092566125297862) (lf 69826572574799)) (node (node (lf 5570207763) (lf 15704342545) (lf 5570207763) (lf 5570207763)) (lf 12617949332) (lf 136904298930391) (lf 16980353213)) (node (node (lf 119307817394325) (lf 138550948364346) (lf 119307817394325) (lf 119307817394325)) (lf 12819325111) (lf 53332690034767) (lf 3162395)) (node (lf 1335331) (lf 14564253893) (lf 811045) (lf 3424597))) (node (node (node (lf 1122439) (lf 15704563818) (lf 1122439) (lf 1122439)) (lf 15906349229) (lf 5704933395) (lf 140203907735759)) (node (node (lf 83418980732527781374738436) (lf 123155503644696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 31339772813337) (lf 1794139) (lf 17249067249)) (node (node (lf 1946378261) (lf 16644751446) (lf 1946378261) (lf 1946378261)) (lf 12685025441) (lf 140202833862871) (lf 3309867)) (node (lf 3557072931) (lf 58829979607107) (lf 130857387475110) (lf 3375457))) (node (node (node (lf 1679493) (lf 12483354682) (lf 1679493) (lf 1679493)) (lf 62125695672361) (lf 12544182333624451366932) (lf 132507191877809)) (node (node (lf 30238650343447) (lf 16644374568) (lf 30238650343447) (lf 30238650343447)) (lf 11584834533905444192282) (lf 51133398294605) (lf 3227907)) (node (node (lf 14832607389) (lf 131956831289446) (lf 14832607389) (lf 14832607389)) (lf 97322144410151951708749891) (lf 53332690051161) (lf 3359035)) (node (lf 56628540137507) (lf 6241755205) (lf 13355938164155175485482) (lf 3506539))) (node (node (node (lf 1695879) (lf 16912539772) (lf 1695879) (lf 1695879)) (lf 3959840787) (lf 122609976533143) (lf 2089213)) (node (node (lf 7896026205551422750854) (lf 119858981978166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399665309) (lf 123709890977949) (lf 3162383)) (node (lf 10671579287) (lf 56630687883331) (lf 9445746397716005191888) (lf 3227975)) (node (lf 3825541159) (lf 7449747535) (lf 132507057873101) (lf 3391869))))) (node (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (lf 96768366002312) (lf 7449731143) (lf 139104396091565)) (node (node (lf 1187857) (lf 12214255633) (lf 1187857) (lf 1187857)) (lf 33538661834789) (lf 122060220711062) (lf 2089179)) (node (node (lf 48930482233367) (lf 16644489270) (lf 48930482233367) (lf 48930482233367)) (lf 16980091037) (lf 123709890928797) (lf 3326223)) (node (lf 1318945) (lf 14430036163) (lf 9445746396616225063072) (lf 3260747))) (node (node (node (lf 172037) (lf 12482723845) (lf 172037) (lf 172037)) (lf 7315234859) (lf 14027448525) (lf 69826438324303)) (node (node (lf 10134659219) (lf 2031761) (lf 10134659219) (lf 10134659219)) (lf 11437260579666835947558) (lf 15101272277) (lf 210015244632126)) (node (node (lf 50031738724379) (lf 126458065109076) (lf 50031738724379) (lf 50031738724379)) (lf 17114325175) (lf 53332690001951) (lf 3178785)) (node (lf 3422871587) (lf 14564237449) (lf 565285) (lf 3408215))) (node (node (node (lf 11342651529) (lf 16912523388) (lf 11342651529) (lf 11342651529)) (lf 7449468971) (lf 6107586579) (lf 140203773452463)) (node (node (lf 117110136283283) (lf 138548666662936) (lf 117110136283283) (lf 117110136283283)) (lf 1531963) (lf 12765570287955625000986) (lf 17249050865)) (node (node (lf 4093878293) (lf 131956025983066) (lf 4093878293) (lf 4093878293)) (lf 140750240579760) (lf 140202699612375) (lf 3506485)) (node (lf 88253503491431971867082756) (lf 120410282221763) (lf 197919610028072) (lf 3375461))) (node (node (node (lf 253969) (lf 14630469639) (lf 253969) (lf 253969)) (lf 132503030833321) (lf 118761551593620) (lf 1153054011731607728)) (node (node (lf 100615582834835) (lf 116560312827956) (lf 100615582834835) (lf 100615582834835)) (lf 68723570860085) (lf 53332555767885) (lf 3482023)) (node (node (lf 6375612447) (lf 16644915306) (lf 6375612447) (lf 6375612447)) (lf 1613893) (lf 12986944728738600517712) (lf 3522875)) (node (lf 100617059377319) (lf 14027432133) (lf 68727060930667) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (lf 58827831894059) (lf 14966989007) (lf 1135037413930401964)) (node (node (lf 1187977) (lf 14362001425) (lf 1187977) (lf 1187977)) (lf 11363464596172608782372) (lf 53332287348761) (lf 1794235)) (node (node (lf 84628054252200188107210772) (lf 117660227125306) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 69823216705591) (lf 139103053717661) (lf 3277077)) (node (lf 10625756950164884652048) (lf 15503909063) (lf 811043) (lf 3244369))) (node (node (node (lf 1220741) (lf 14362001413) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 16174948557) (lf 110620845065368920025317422)) (node (node (lf 29138736029715) (lf 17046839422) (lf 29138736029715) (lf 29138736029715)) (lf 105015642742935) (lf 14564368537) (lf 17249067231)) (node (node (lf 10404368998033204142098) (lf 138552693194836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200551833775) (lf 69825364418639) (lf 3293473)) (node (lf 11208532131) (lf 118760544960648) (lf 7449927751) (lf 3391835))) (node (node (node (lf 630801) (lf 10200743943) (lf 630801) (lf 630801)) (lf 11879702695) (lf 48933972369429) (lf 62129856946257)) (node (node (lf 117110136348821) (lf 116559507521576) (lf 117110136348821) (lf 117110136348821)) (lf 33539064487979) (lf 14967087323) (lf 17249018081)) (node (node (lf 10537361557) (lf 126458870415456) (lf 10537361557) (lf 10537361557)) (lf 140750106263712) (lf 9371954918371161194702) (lf 3424567)) (node (lf 774711505958748292) (lf 1679437) (lf 59930565173291) (lf 3408231))) (node (node (node (lf 647199) (lf 15436144742) (lf 647199) (lf 647199)) (lf 3959857203) (lf 52232641372183) (lf 679987)) (node (node (lf 118209782161559) (lf 128654940913716) (lf 118209782161559) (lf 118209782161559)) (lf 68723570810909) (lf 68725987057693) (lf 3227913)) (node (node (lf 4228112407) (lf 138554572243056) (lf 4228112407) (lf 4228112407)) (lf 11953868503918561476612) (lf 12986944727638820388896) (lf 3350935)) (node (lf 127005338427555) (lf 15906480325) (lf 68726792478797) (lf 3506547)))) (node (node (node (node (lf 1335431) (lf 1089553) (lf 1335431) (lf 1335431)) (lf 10994736881380318609451) (lf 14966972615) (lf 62129856929871)) (node (node (lf 1204243) (lf 15033573472) (lf 1204243) (lf 1204243)) (lf 11363464596172608667668) (lf 136903762043093) (lf 208915598639164)) (node (node (lf 88520954929301) (lf 128655343566906) (lf 88520954929301) (lf 88520954929301)) (lf 69823216672799) (lf 9298167940976408625308) (lf 3408153)) (node (lf 15100813469) (lf 127008023109831) (lf 7181459523) (lf 3342675))) (node (node (node (lf 188423) (lf 15033475168) (lf 188423) (lf 188423)) (lf 15906250925) (lf 5839167571) (lf 140203907735783)) (node (node (lf 29139004497941) (lf 116558433779736) (lf 29139004497941) (lf 29139004497941)) (lf 104465886920854) (lf 136904298930329) (lf 141304358969569)) (node (node (lf 981871590655615122) (lf 126458199326806) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819341473) (lf 123710025195727) (lf 3195173)) (node (lf 1351717) (lf 58829040083011) (lf 15973802182) (lf 3277149))) (node (node (node (lf 9887797121271134814212) (lf 12080701492) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226791) (lf 48933972254741) (lf 132507192107217)) (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (lf 11584834534455804051482) (lf 53332555817037) (lf 3187075)) (node (node (lf 14832378013) (lf 138553498501216) (lf 14832378013) (lf 14832378013)) (lf 5033746499) (lf 9371954918370892693662) (lf 3211577)) (node (lf 30239321546787) (lf 7315497035) (lf 13355938164705535475754) (lf 3391851))) (node (node (node (lf 1695889) (lf 2031623) (lf 1695889) (lf 1695889)) (lf 3691405347) (lf 12617969311018801217558) (lf 17181909208)) (node (node (lf 118209782210711) (lf 102266795671606) (lf 118209782210711) (lf 118209782210711)) (lf 12685107373) (lf 123709890978005) (lf 3260685)) (node (node (lf 10805829783) (lf 139654889193596) (lf 10805829783) (lf 10805829783)) (lf 14295867589) (lf 123710025113761) (lf 3195205)) (node (lf 8486285992611741450374) (lf 5436465227) (lf 8389501005) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 11275378728) (lf 1597603) (lf 1597603)) (lf 1053944579064422562) (lf 1712209) (lf 69826572574767)) (node (node (lf 1812127763) (lf 15704662122) (lf 1812127763) (lf 1812127763)) (lf 12148048020) (lf 123709622509721) (lf 1153060608667254972)) (node (node (lf 720660063086346376) (lf 139650460008506) (lf 720660063086346376) (lf 720660063086346376)) (lf 12819325103) (lf 69825498701915) (lf 3195163)) (node (lf 2617548835) (lf 14564335815) (lf 7315677253) (lf 3473749))) (node (node (node (lf 1237127) (lf 16107044869) (lf 1237127) (lf 1237127)) (lf 8707709976289488486564) (lf 6107619411) (lf 140203907735727)) (node (node (lf 99516071190675) (lf 126454038577176) (lf 99516071190675) (lf 99516071190675)) (lf 31339772715033) (lf 51133398278219) (lf 17249067233)) (node (node (lf 4093878299) (lf 138552827412566) (lf 4093878299) (lf 4093878299)) (lf 17248526513) (lf 123710025162911) (lf 3375413)) (node (lf 29140078370853) (lf 12175256455500821782594) (lf 130857387475110) (lf 3408225))) (node (node (node (lf 1417373) (lf 14227767303) (lf 1417373) (lf 1417373)) (lf 11879702697) (lf 12544200348022960848916) (lf 1153054011731837136)) (node (node (lf 47830836387863) (lf 138549740404776) (lf 47830836387863) (lf 47830836387863)) (lf 855787295844155546) (lf 68725718605909) (lf 3326211)) (node (node (lf 1302559) (lf 16644882534) (lf 1302559) (lf 1302559)) (lf 13356277955) (lf 53332690051153) (lf 3391803)) (node (lf 56628540203047) (lf 7315628109) (lf 131407546245291) (lf 3285391))) (node (node (node (lf 1433759) (lf 17046683655) (lf 1433759) (lf 1433759)) (lf 1482805) (lf 122060287959238) (lf 2072811)) (node (node (lf 1253401) (lf 123157516910646) (lf 1253401) (lf 1253401)) (lf 12685058221) (lf 121510733455565) (lf 3211535)) (node (lf 12819095703) (lf 56630687948871) (lf 8302034753247350751392) (lf 3342663)) (node (lf 97318121824421) (lf 5302214727) (lf 132507057873069) (lf 3416479))))) (node (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (lf 96768365985928) (lf 7449862223) (lf 1135039063399416012)) (node (node (lf 139273) (lf 12482723857) (lf 139273) (lf 139273)) (lf 29140480991253) (lf 1777753) (lf 2089147)) (node (node (lf 48932092846103) (lf 138550679928886) (lf 48932092846103) (lf 48932092846103)) (lf 9298010295745849426076) (lf 139103322218701) (lf 3178773)) (node (lf 53328528793625) (lf 15503777987) (lf 843875) (lf 3342667))) (node (node (node (lf 303109) (lf 12483338298) (lf 303109) (lf 303109)) (lf 4094009381) (lf 16174948559) (lf 69826438324271)) (node (node (lf 10403094675) (lf 16912449553) (lf 10403094675) (lf 10403094675)) (lf 11437260579666835947542) (lf 136904298930389) (lf 210015244501054)) (node (node (lf 50031738740763) (lf 128657088397396) (lf 50031738740763) (lf 50031738740763)) (lf 17114325167) (lf 69825498701903) (lf 3211553)) (node (lf 3422904355) (lf 14564335753) (lf 7315431461) (lf 3424599))) (node (node (node (lf 6198790635083801870468) (lf 17046683653) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243495) (lf 102157552558725185994768402) (lf 9372026984762365821102)) (node (node (lf 99516339658901) (lf 139648178307096) (lf 99516339658901) (lf 99516339658901)) (lf 34638710399027) (lf 12765570287955624935450) (lf 17249050849)) (node (node (lf 6241361941) (lf 16644784218) (lf 6241361941) (lf 6241361941)) (lf 140750240579744) (lf 122610245099679) (lf 3522869)) (node (lf 99517145063587) (lf 129207314800843) (lf 1925227) (lf 3391845))) (node (node (node (lf 385041) (lf 14630838362) (lf 385041) (lf 385041)) (lf 16174686381) (lf 120960574849172) (lf 1153054011597390000)) (node (node (lf 118207768879251) (lf 117659824472116) (lf 118207768879251) (lf 118207768879251)) (lf 68723570860077) (lf 68725987057749) (lf 3514795)) (node (node (lf 2080595991) (lf 138554169589866) (lf 2080595991) (lf 2080595991)) (lf 46734412128323) (lf 12986944728738600517664) (lf 3277117)) (node (lf 127005338443943) (lf 14832771277) (lf 8389501035) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (lf 58827831861283) (lf 16040730831) (lf 1957999)) (node (node (lf 1319057) (lf 14362484822) (lf 1319057) (lf 1319057)) (lf 11363464596172608782356) (lf 53332287332377) (lf 2072701)) (node (node (lf 84628054252196339615170568) (lf 119859250413626) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 69823216705583) (lf 8265136760400524181660) (lf 3162391)) (node (lf 10805829785) (lf 118211393151171) (lf 7181492323) (lf 3342673))) (node (node (node (lf 1351813) (lf 14362386518) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 132506252353741) (lf 132507192090855)) (node (node (lf 46730922074131) (lf 92369177608216) (lf 46730922074131) (lf 46730922074131)) (lf 12752183462) (lf 136903762026649) (lf 141304358887615)) (node (node (lf 87421711769747) (lf 139652204838996) (lf 87421711769747) (lf 87421711769747)) (lf 140200551833759) (lf 69825364418591) (lf 3391779)) (node (lf 11476967587) (lf 118761216065672) (lf 7449927719) (lf 3440987))) (node (node (node (lf 368669) (lf 10201653272) (lf 368669) (lf 368669)) (lf 12819243183) (lf 51132995625029) (lf 7584211025)) (node (node (lf 6641530511650192507012) (lf 117659019165736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34638576115739) (lf 999920078253801626) (lf 17248952545)) (node (node (lf 12684861595) (lf 128657893703776) (lf 12684861595) (lf 12684861595)) (lf 1597507) (lf 8265145767599913156766) (lf 3506487)) (node (lf 810740302977712260) (lf 5436448843) (lf 61030076801099) (lf 3424615))) (node (node (node (lf 647215) (lf 15704580202) (lf 647215) (lf 647215)) (lf 3557187619) (lf 12617996333166656897094) (lf 203416228479026)) (node (node (lf 100615985488019) (lf 131953475846196) (lf 100615985488019) (lf 100615985488019)) (lf 11658617006051033448476) (lf 68725718556749) (lf 3178765)) (node (node (lf 6375596055) (lf 139654083887216) (lf 6375596055) (lf 6375596055)) (lf 13758931139) (lf 141302345490653) (lf 3547567)) (node (lf 127005875298467) (lf 15906611405) (lf 68726792478765) (lf 3539315)))) (node (node (node (node (lf 1597575) (lf 10200743941) (lf 1597575) (lf 1597575)) (lf 102816082665643) (lf 16040714439) (lf 62129856929839)) (node (node (lf 1543675923) (lf 15435874321) (lf 1543675923) (lf 1543675923)) (lf 103915996881045) (lf 119311441764505) (lf 1711436585126035516)) (node (node (lf 119307280507029) (lf 131953878499386) (lf 119307280507029) (lf 119307280507029)) (lf 11732412989545260630046) (lf 1826911) (lf 3424537)) (node (lf 15100813465) (lf 8486466157489704943750) (lf 7181459491) (lf 3375445))) (node (node (node (lf 319495) (lf 15435874309) (lf 319495) (lf 319495)) (lf 12684992677) (lf 6107603027) (lf 132507192058063)) (node (node (lf 46732801155093) (lf 117657945423896) (lf 46732801155093) (lf 46732801155093)) (lf 104465886920854) (lf 16711884953) (lf 17249067257)) (node (node (lf 1286173) (lf 128657222615126) (lf 1286173) (lf 1286173)) (lf 17248542909) (lf 123710025195679) (lf 3195179)) (node (lf 29139809902627) (lf 58829979623499) (lf 15973802150) (lf 3277151))) (node (node (node (lf 1286289) (lf 12214255623) (lf 1286289) (lf 1286289)) (lf 16040452263) (lf 12544200349672429731908) (lf 132507192107185)) (node (node (lf 30238247673875) (lf 128654135607336) (lf 30238247673875) (lf 30238247673875)) (lf 11584834534455803985946) (lf 68725987057755) (lf 3195139)) (node (node (lf 12684861589) (lf 139653010145376) (lf 12684861589) (lf 12684861589)) (lf 5570617411) (lf 9371950412022486253726) (lf 3277113)) (node (lf 30239724216359) (lf 5436448837) (lf 13355938164705535279146) (lf 3441003))) (node (node (node (lf 1302663) (lf 2031751) (lf 1302663) (lf 1302663)) (lf 3691405331) (lf 12617996333166656798742) (lf 2040024)) (node (node (lf 6715326495144419672198) (lf 116560447045686) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685107357) (lf 123709890977997) (lf 3293453)) (node (lf 12819112095) (lf 954875284410613892) (lf 141302345490593) (lf 3227973)) (node (lf 8486322024707295297670) (lf 5436465223) (lf 8389500973) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 12080685108) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 62128917192783) (lf 69826438324327)) (node (node (lf 3422740499) (lf 16107044881) (lf 3422740499) (lf 3422740499)) (lf 103366241058964) (lf 16711885015) (lf 2089087)) (node (node (lf 972861642219094152) (lf 117661971955796) (lf 972861642219094152) (lf 972861642219094152)) (lf 12819325087) (lf 53332690034719) (lf 3244315)) (node (lf 2885984291) (lf 14564253833) (lf 7315677221) (lf 3490133))) (node (node (node (lf 1368199) (lf 16107217008) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 5839151171) (lf 131407411994831)) (node (node (lf 117108257235091) (lf 128653061865496) (lf 117108257235091) (lf 117108257235091)) (lf 31339638497305) (lf 51133398278171) (lf 141304224751857)) (node (node (lf 6241361947) (lf 139652339056726) (lf 6241361947) (lf 6241361947)) (lf 17248526497) (lf 140202833862863) (lf 3391797)) (node (lf 3020234789) (lf 12175328513094859710530) (lf 925799) (lf 3440993))) (node (node (node (lf 1679517) (lf 14228185172) (lf 1679517) (lf 1679517)) (lf 132503030849705) (lf 12544200349672429617172) (lf 1153054011731837104)) (node (node (lf 47832447000599) (lf 139649252048936) (lf 47832447000599) (lf 47832447000599)) (lf 1548349) (lf 51133398294557) (lf 3350935)) (node (node (lf 2214846491) (lf 138553901154406) (lf 2214846491) (lf 2214846491)) (lf 13624713411) (lf 53332690051105) (lf 3440955)) (node (lf 96218610196643) (lf 14027432139) (lf 1071986469458493610) (lf 3342703))) (node (node (node (lf 1695903) (lf 10200743953) (lf 1695903) (lf 1695903)) (lf 33538930286643) (lf 122060287959190) (lf 2072795)) (node (node (lf 18143619768341) (lf 126456051843126) (lf 18143619768341) (lf 18143619768341)) (lf 12685058205) (lf 121510733455517) (lf 3244303)) (node (lf 14966579351) (lf 12027664488512300269574) (lf 9445746397716005191840) (lf 3162443)) (node (lf 792726454291169416) (lf 6375989323) (lf 139104127639757) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ac49d848912a5 0x25742df896a92ef 0x25ee0e3829c92f3 0x25f61c681e90b71) (w 0x1ffa4bfc0ed0901 0x1bf403846e38dc6 0x1b5c3fb86fc9303 0x7744c1c00b00e2)) (q (w 0xe3423e41dd83b6 0x261e18686a4930b 0x17fe30085ff00c5 0x1bba300c8090e91) (w 0x1d2602a86d30fea 0x1b4c00549898016 0x15436c86f08da7 0x12024c6c6fd1317))) (q (q (w 0x70c3a4498f8942 0x1bac3cb47498016 0x25442df894c9323 0x1b8439f828e9327) (w 0x265e4c887a2932b 0x1f2a4ccc0df054d 0x16242ed46e58dca 0x267612c80829337)) (q (w 0x174a3e9c8090fa5 0x17524cfc5890bce 0x26724d0c5890bc6 0x1fd43b9499d882e) (w 0x125423f47738efe 0x1b5c2c5800a8eff 0xbf403146d98db2 0x269606284629347)))) (q (q (q (w 0xa324d3c4b50ce9 0x1ce24d4c26d05ca 0xe342dc47398fba 0x26b636486709357) (w 0x116a4d7c4930901 0x1fc43bd49b1886e 0x26ce36586728ef7 0x1e9c4dac7f31019)) (q (w 0x26e61c689ae936f 0x26ee01380250521 0xb4c3adc6eb0eb5 0x26fe3608672937b) (w 0x1a524e0c4a70ce1 0x202440349c389ae 0x1e663fe8798938b 0x1e7c4e3c7c30e89))) (q (q (w 0x1e724e5c2911393 0x1e7622d87cb0fc6 0x1e7a3e5c6c10ce9 0xc0c03146e78dce) (w 0x273e24f8676939b 0x1d1a4e8c2690409 0x183c2db46e98dd2 0x274e134834c8e8f)) (q (w 0xaca4eac5470909 0x145c23f49d783d2 0x276e35b867293b3 0x19c24eec6010e79) (w 0x125433849df893e 0x278e19282b093c3 0x26c601480251361 0x1fea4f2c6cd0ce1))))) (q (q (q (q (w 0x6bc10d49e78ffa 0x27a6273845e8437 0x116a1b9c37308c1 0x27ae0148025086a) (w 0x1a8a4f6c2690695 0x19ca4f7c46f080a 0x12ac33b49f18d9a 0x1e5c4f5882913e7)) (q (w 0x1c724f5c8070dd6 0x4b437e871d8fee 0x101c35249f580e2 0x121c33844078d4e) (w 0x1c6e3fa871a93ef 0x16c24fcc37508c1 0x26d435249fb8c3e 0x1c663e18718936b))) (q (q (w 0x1f1a4fec60500c5 0x14cc23f47c78ffa 0x1cfe3fe873e93ff 0x201a500c3fb0d45) (w 0x95404149919322 0x281639f87149407 0x940118113052a 0x27143dd4a07804e)) (q (w 0x282e18482b09413 0x16d2506c3210561 0x148c3534a0f871a 0x284e0f485b69423) (w 0x1e6a50ac31b0561 0x1b8c3a04a178dc6 0x27f630189fc8dc7 0x19da50cc6030ccd)))) (q (q (q (w 0x18a43514a1b890e 0x287e50d8840943b 0x20b2510c5f10d21 0x27ac5084a23939e) (w 0x1adc42382b10612 0x1b3441949eb9042 0x146426249eb93d6 0x27ac3394a25887a)) (q (w 0x288c06f80d5143e 0x287e17282d493d7 0x1c12511c3091421 0xd0a36fc0710dbe) (w 0xbcc14c470584d2 0xa401289e8944f 0x28061fc8a0093d3 0x28a638787f50e49))) (q (q (w 0x1da2515c5f10d25 0x1c418b87010fba 0x1da64f58840862f 0x19da4f5c4a30ced) (w 0x20243d14a2d896e 0x28be4cb846e8f47 0x11ba3d3c7f30f4d 0x28b440b4a31936e)) (q (w 0x19c2519c8410ed2 0x27143fc4a358946 0x284251cc691146f 0x18d42db4a3b861a) (w 0x28fe0228120947b 0x120a520c6370b69 0x80a521c5390712 0x291e0e38a4583be)))))) (q (q (q (q (q (w 0x16da524c297040d 0x292e0f3820504a2 0x15ea526c2690689 0x125c2404a4f8a72) (w 0x294e1c585b494a3 0x160a52ac3010535 0x65c0904a578966 0x5d40be834894b3)) (q (w 0x11fc1ce848494b7 0x297e28e894694bb 0x298633d867f12e6 0x1992531c5bf1269) (w 0x12c44994a658c72 0x14243064a67893e 0x2902534c3ef00c6 0xe344bc4a41872a))) (q (q (w 0xc144e64a6b8c96 0x29b60f48204939b 0x1fe43758807130d 0xf841bb46eb8d2a) (w 0xedc4c4435f86be 0x130c09281290776 0xf86105820f098a 0xd2a403c0b7051d)) (q (w 0x179c3484a6f864a 0x1b4e36a86d294e3 0x10d436ac0b708b1 0x1bbe377805494e7) (w 0xef253ac0b5051d 0x29de2ed85d507aa 0x1b5a4c6c98d00e1 0x183c2da46d78fee)))) (q (q (q (w 0xa944da874c94f3 0x29ee139866e936b 0x262253ec5e70d25 0x1b4a53fc4390876) (w 0x9cc1534a81887e 0x2a1650b86969507 0x11623cec79d0b51 0x2a1e21a84e7150a)) (q (w 0x16e2544c5230d45 0x7bc2de4a8b83de 0x2a3e21a8458951b 0x1cf2548c6130d45) (w 0x27741534a938f46 0x2a5628c856493bb 0xa3a54bc43508ad 0x37c2394a939526))) (q (q (w 0x28be5178a8e9533 0x1334289867b0aad 0x1d4039805900ae 0x1e943fe87e69537) (w 0x1ea43e1874e953b 0x145429985128e9f 0x2a7e54d805900ae 0x1f3a550c0ed0241)) (q (w 0x1fcc3a647cf8fe6 0xa42551c80d0e9b 0x127c1d74aa5816e 0x236049808d071a) (w 0x229404685bf1131 0x1afc4ef4aa79536 0x2a6c55388a1114a 0x3b452846bf953e))))) (q (q (q (q (w 0x229435989e094a3 0x15c02c85450a22 0x1ef202bc53b0d7e 0x1662b3869513ce) (w 0x13362b784cd0aa5 0x1a44288ca370d45 0x15be51b86948a8b 0x15c03a80730999)) (q (w 0x1afc4f088a480af 0x13d42ab405780ae 0x1afc03a80730aaa 0x1fec34844cd80ae) (w 0x1e8c3dd46b38dc2 0x2a6e17286948dc3 0x19c425386850a9d 0x229435f807500e6))) (q (q (w 0x13343568057099a 0x1ce2f2869080af 0x159a03ac7c30f81 0x1bfc03844cd9412) (w 0x1afe3a782a68d5b 0x1bfe3cf89c7051d 0x22723a7c7e30fc1 0x17842f386610c5e)) (q (w 0x22923cfc0930122 0x1dbc3a847c18d9a 0x1e7e3cf88a08ea3 0x26123f0c4990b05) (w 0x1b2c33a489d8926 0x1c5e3f98716938f 0x1ea43e188110d45 0x1f263f987c8953f)))) (q (q (q (w 0x115a3cdc7f30f35 0x2a3a553c691142e 0x9b41464aa981fe 0x1c043ee87129557) (w 0x119a389c07101c2 0x11ba556c02d0062 0x251a557c66f153a 0x1fd437d4ab18956)) (q (w 0x29ec54e8a988df7 0x161c2c4895894f7 0x2ace43b8082953b 0x23d255ac49508c5) (w 0xa3a55bc26d04d6 0xc42324a05940a 0x18f43324ab9805a 0xfc5014abb84be))) (q (q (w 0x1f9e3f3866e9407 0x2af619180e90561 0xa7414c815701a1 0x2b062448a96957f) (w 0x14842b583f708dd 0x141c28480629587 0x14342858062958b 0xc5429786a68a1b)) (q (w 0x1a540a18566958f 0x50e3ff87bf09da 0x182e02f805d0c15 0x1822564c1e9055d) (w 0x1992303c60700c2 0x2482304c6cf0862 0x17c44944acb887a 0x2b3e2df8928959b))))))) (q (q (q (q (q (q (w 0xec2568c61f0d45 0x37c45a4ad3808a 0x2b5e26b869095ab 0x183c56cc3790b69) (w 0x2b76022811c95b7 0x19e256fc1af03a1 0x1fdc3ba4ae1896e 0x1dde3f887768eeb)) (q (w 0x1ca36bc6d70015 0x147426b8a91146e 0x1a343458921124e 0x436151810c80e7) (w 0xa8e32f83e90cc9 0x1a4a571c4d71241 0x1fec5154ae58bca 0x10f423747fb8ffa))) (q (q (w 0x1bda574c52b15cf 0xa3a37bc0550f72 0x1a9a575c0b505da 0x2bbe18a8aed8a52) (w 0xbb417584eb00a9 0x1a52578c6930d22 0x2bd62768af385da 0x18a37dc6fb00e1)) (q (w 0x160257bc5fb0bfa 0x17b402a4af9885e 0x1fdc3788af10bde 0x2bd431280710dfa) (w 0x1bf6339892a8de3 0x24b436680731245 0x24bc36589290d82 0x1ff43ea40738d6e)))) (q (q (q (w 0x1ce039892a8fab 0x24923a0c7f30e81 0x1bf2578c9290b7e 0x114091407380e6) (w 0x2bee18986a48dfb 0xea257ec38d0909 0x1f6257fc38d0932 0x28242b547d98fc6)) (q (w 0x2c0e02283ae9603 0x2c1632f840f0ccd 0x2c1e20c840d0cc9 0xd7a584c1930699) (w 0xbc0e7435f8062 0x73601781cc839f 0xdda0e8c02f03a1 0xfc0fa43778062))) (q (q (w 0x7de01f81f683eb 0x7ca07dc03d01f5 0xf407c41f3807e 0x3de01e80f681f3) (w 0x6624cec0411339 0xec0234199811e 0x11e01680d28077 0x33a068c02d01a1)) (q (w 0x24c21940cf805a 0xe5e020839681a7 0x10a219c22d15bd 0x22c21140438046) (w 0xdb6014836c8847 0xdfa1c0c0390701 0xd4070437f8072 0x71601381c481c3))))) (q (q (q (q (w 0x63205dc0250175 0x2240c5418d8112 0x27ee2c789fa8317 0x2a0eec03703b9) (w 0x1b7400546db8db6 0x1b7637a80548017 0x152379c6f300a9 0x1c0403840558df2)) (q (w 0x1c638180708deb 0x6aa0a4c7230291 0x1cbc0d546f98e62 0x6ae39981aa8e03) (w 0x111a1adc77106b5 0x1e5422347038f26 0x111e3c884468e47 0x19ba397c7eb0cdd))) (q (q (w 0x1fa433747318fca 0x1dc63f6866e8e67 0x6aa337c7ef0cdd 0x1f8c1ad41ab8fc6) (w 0x1e463e187a886b7 0x1d923c9c7c30f61 0x1dbc0a447658ede 0x1dbe40487aa8293)) (q (w 0x1d72398c8090e61 0x1ff43d6475d8ffa 0x1c063fe87008f2b 0x1be23d4c7fd0fcd) (w 0x1fcc39946f98fe6 0x1c3e3fa870e8e67 0x1c22223c7f5088d 0x1fdc39a47098fee)))) (q (q (q (w 0x1cde3fb87368e6b 0x1bb23c0c7f70f01 0x1fc438546ed8fe2 0x1b6e3f886da8e17) (w 0x1e12381c7f10e05 0x1f7436e47858fba 0x1bd63ee86f48dbb 0x1c2396c7b90e59)) (q (w 0x1db400540718f72 0x1563b680548017 0x7a01ec03d003d 0xfc00f407b80f6) (w 0x106020801e807f 0x7a03bc077003d 0x219c00f407980f2 0x1eae42d801e8edb))) (q (q (w 0x7a3d6c853003d 0x213c00f47b190da 0x1f0e42a801e8f73 0x7a3eec86f003d) (w 0x21ec00f47e390ee 0x1f9e42f801e8fcb 0x7a3f4c863003d 0x4c041401f90e6)) (q (w 0x5600a80828027 0x10a00bc0170105 0xea021c0870066 0xbc219403b8056) (w 0x10ce418876c8107 0x1eb23b6c8270f55 0x20e43d847ab903a 0x1ec640c87b88f5b)))))) (q (q (q (q (q (w 0x1f723dcc81f0f85 0x210c3f147c39076 0x1f8e42287e48fbb 0x1fa23f2c82b0fcd) (w 0x20fc00f47e7905e 0x1fa62448a86803f 0xa7414d82370399 0x1fb60e089a88fd7)) (q (w 0x16f2235c46b0551 0x1a4a3f7c041007e 0xb942f887ed0dc6 0x24ec24688c28fe3) (w 0x3cc15847f392a6 0x210c45280628feb 0x154403f854c8fef 0xbc016829c8a9b))) (q (q (w 0x1ff618686a68aa3 0x20262f885e712c5 0x1ff44818a911201 0x22cc3fe88b09063) (w 0x20fe53e89649073 0x241448c87fd12e5 0x7b60f685bc908b 0x16f64ab84d71295)) (q (w 0xa6a427c0df08ed 0x1982429c0cd05fe 0x107c4c648558742 0x10541d7441f8842) (w 0x135c4a34421881a 0x9cc152485b92a6 0x218e530895290bf 0x255c49f85191295)))) (q (q (q (w 0x1474291893090cf 0x2504295893290db 0x1312433c86710da 0x10f4239486d8596) (w 0x21ce2c6898290df 0x130c2c58589077d 0xf3439e876f0e62 0x1e0416f89cd1556)) (q (w 0x28040c28981068e 0xc4413685650ace 0x2aaa43bc6a7061e 0x1ef43a0879510da) (w 0x21b635388770f7e 0x116443bc79b0f5d 0x62c09c8141098a 0x159c50086f50e56))) (q (q (w 0x21ee21b84d30aca 0x131404c84051305 0x1164237858b0b1a 0x1e6c3d387330f2a) (w 0xafc43d87bf0f7a 0x1a8c188830f10da 0x10dc26981c10d4e 0x1c940c5486d84da)) (q (w 0x2dc369812710f7 0x13142b380990276 0x1d422c858b0b1a 0x20443cd87330f2a) (w 0x9b4436880d1016 0x24ec47884d3086e 0x228c4a3891912e2 0x22944a988db10ea))))) (q (q (q (q (w 0x25dc49588411086 0x2986170898890db 0x21b2543c58b10e5 0x2372436c97310ce) (w 0x17044ae4adf8cf6 0x21b433d89709617 0x2c361b5845690db 0x2c3e1c0800b0ef9)) (q (w 0x1caa588c03907fa 0x1e160c583bf0f0a 0x1eec2b2856707ea 0x49c588846f0f46) (w 0xdac05c80b70166 0x161c2c5858d0b12 0x115c54784c50986 0x1e643ca87a91362))) (q (q (w 0x2c4e269843704da 0x2c560c586dd0e55 0x4941e780b705c2 0x13142618a8f1556) (w 0x19bc3d786e70dd2 0x10dc13687330ee2 0x2c3a58bc08b0382 0x161c01c8a8f0166)) (q (w 0x2982587c58d0b16 0x2aac0928129079e 0x1dbc37484c50986 0x163458787970f42) (w 0x70421b8b170b16 0x298604583f70072 0x4a40c58a2901c1 0x1cca514c161024a)))) (q (q (q (w 0x13143d7879b161e 0x298415c82bf1452 0x159c1fb8a3302c2 0x1ef423784730aca) (w 0x9b42698b130f4a 0x19f44a74a29886e 0x1ea44054a618b12 0x1c4a589c7fd161f)) (q (w 0x164c1c04b17861e 0x161c2c68b108b27 0x9e42e08b109633 0xe0258dcb190f52) (w 0x2444269845706d2 0x2c76485890f086e 0x58404e81390255 0xdac30c8422963f))) (q (q (w 0x1ebc3cd8457163a 0x1e3c3908b1f098a 0x92436f86f50efa 0x1a9c35183f702c2) (w 0x11bc23985650ace 0x21643d287bd1016 0x243c21b84d3110e 0x58648589110912)) (q (w 0x4ac13786db0e3d 0x11cc58c81670f52 0xf842ea4b1d88de 0x21b258fc76f0fa6) (w 0x2cc58e486d8ce6 0x131426183690172 0x1e543d38ac1151e 0x58421b880d0f32)))))))) (q (q (q (q (q (q (q (w 0x243426984890d4e 0x209442c88e3121e 0x219c488890b123a 0x209613687a882c3) (w 0xd5458d8b191192 0x134c22c84c3012e 0x11cc49587951362 0x251c49d843d08de)) (q (w 0x202c3cd87a712a6 0x25dc4b986a7101a 0x58643381610ce6 0x2b7a42cc67b12a9) (w 0x19ec47949b19452 0x2522479c8591362 0x23ce4798a298cf6 0x23cc56fc67b1279))) (q (q (w 0x2c6633d892c91e7 0x251a479c9f711e6 0x24ec42c88f11362 0x23ce47989771632) (w 0x2b7c42c85191451 0x19ec48d485991e6 0x21b4184816110b2 0x22c044856a82c3)) (q (w 0x21b6255867090b3 0xb2c0c582bf1555 0x25c15f80ba91e7 0x1bbc17082931556) (w 0x26c613684d909aa 0x13142b3812511e5 0x1bec386872b1362 0xc3c35184050dea)))) (q (q (q (w 0x23ce0b688590072 0x26224d8c4af0ce9 0x23cc2394a298252 0x2b7e33e896491e7) (w 0x23cc5574b198b12 0x1e44398873d0f76 0x202c35387710f26 0x23ce136843d0f52)) (q (w 0x3940f783870081 0x257415882af0b6a 0x210c3078adf0c3e 0x210442288f30fe6) (w 0x1a8c22482c50382 0x1ea440586a70612 0x25cc46d826d087a 0xc44187898c91e7))) (q (q (w 0x2c64479894695bf 0x24ec478886712a6 0xb140b0867312e2 0x23ce54c890282c3) (w 0xb4a58cc30d054d 0x2c6e3af87af07c2 0x111422181271305 0xb840de828c963b)) (q (w 0x2c8e07682b09643 0x283c20c817f0aa5 0x15b2592c89d1372 0x3b423f4b278316) (w 0x2632595c4971653 0x2572435c89710d6 0x5844f085c1164a 0x225c4f088da912f))))) (q (q (q (q (w 0x111436d489782c2 0x116405b88ae93c3 0x1b52596c4870946 0x2cb433a46d5891e) (w 0x2cbe2c686da965b 0xd64187840110e5 0x1a9c3518129024e 0x271439884c50986)) (q (w 0x9b459687970ede 0x10dc428881b1102 0x234428e88cd09a6 0x10ec369487391b6) (w 0xfd41df4b2d8872 0x1e1c0c58569079e 0x163436b800b0e4e 0x4a409383590b12))) (q (q (w 0x1b5426284c3024a 0x10dc269851d0e66 0x24ac4208875128e 0x20343cd826d13be) (w 0x204403a880b0f2a 0x2dc4e586d49663 0xb2c14749cb857e 0x1e843b786e9098a)) (q (w 0xafc05b86d50f2e 0x2cce269843704da 0x21145998b231185 0xc2416286731256) (w 0x19cc4a348458d4e 0x277c4a34845908a 0x211659888450a3a 0x262a590c26d1641)))) (q (q (q (w 0x21ca598c4e909ca 0x211644b8161108a 0x7044e58a35118d 0x134c21b88df04da) (w 0x21144a58973125e 0x22ea422c89702c2 0xafc439c6750946 0xa4405b88729397)) (q (w 0x21ce0e089cb04da 0x21cc39e8a610e61 0x261a439c8d304da 0x21cc0b049cb8c26) (w 0x248c4a0843712aa 0x21144a98897108a 0x21144ef88f0908b 0x9144fa416182c2))) (q (q (w 0x21ce0c58568908b 0x84c16c80990259 0xb5244bc71d0e6e 0xfa4fac28f0276) (w 0xd22530c0170026 0x19fc4b8417982f2 0xa3a0b0c1610ce6 0x2cce13682e30172)) (q (w 0x11ca59ac4350e65 0x16543994b37886a 0x28042b24b398872 0x2cf659489049677) (w 0x2cfe21c836708ad 0x1bbc598836b08bd 0x1bba598c6fb1302 0x2d0622f8b2d06d6)))))) (q (q (q (q (q (w 0x108a5a1c58912c9 0x2c8c4bb4b458b86 0xe545304b478892 0xe342404b4983de) (w 0x2d360768b4b8942 0x24fa5a7c5c312dd 0x3544ec4b51886a 0x1d2c40582a70d4e)) (q (w 0x2c5e1888b1693b3 0x1b5a5a9c1b10431 0x253a5aac4390876 0x2cda5abc9510c26) (w 0x163436c4b598a46 0x1bbc59f86d68db3 0x2cea59fc6fb1302 0x2d6e59f8b3b8a4e))) (q (q (w 0x228c48288c3168e 0x6dc05980b710ea 0x2ccc59089bb051e 0xc2413682e51556) (w 0x1e6c187830d0622 0x1fe44e287ff0e82 0x139c54d880300ea 0x148c591893a96bb)) (q (w 0x4dc0c54b5f8612 0x1bec1198725060e 0x6141fd83470696 0x2d862b386a30aca) (w 0x24144618b4716be 0x2d7415f88751146 0x1fe440189c500ea 0x1a3c16284e71536)))) (q (q (q (w 0xc3c18683110612 0x2d6a5aec8db12a6 0x2d6a5b1c87f109a 0x1fb25b2c861111a) (w 0x2da63ff8b678e82 0x2db62738b6b9536 0x159c29189df116d 0x70414980b90316)) (q (w 0x21fc42686fb0e4a 0x9b41728b3b15c2 0x1ffc3a0830f0622 0x200c03a87f9138a) (w 0x2db415f84e71536 0x70c5ad49df93ee 0x233a5adc9c50376 0x22bc5ad8489146a))) (q (q (w 0x2ccc14780b3016e 0xc3c188826d1556 0x2d6e428881b1102 0x1b5414981bb16a9) (w 0x26043a982c1016e 0x22041368b3b0df6 0x22ba5b7c8511036 0x122424788cf146a)) (q (w 0x1d44ef8b5b16de 0x200c3cd8741138a 0x139c54d87ff0ff2 0xc3c186831105ca) (w 0x14b45188a1c93bf 0x27be29689ee9463 0x1bec51a8933086a 0x13bc27885f70dde))))) (q (q (q (q (w 0x27144028a9b0d26 0x1fb439e86e90f46 0x224c419886905ca 0x299c33c4b5b91a6) (w 0x1cc42ce845a8cf3 0x20143498679086a 0x1cf43a286e90dce 0x2d6c45d80b7051e)) (q (w 0x19e64fb826d05ca 0x19e415f8ae11175 0xc3c5ae89df11a6 0x116233cc1610622) (w 0x2d524efc43b0166 0xa4c22c8b5b836e 0x277c5aec12d0172 0x21d445189810e3a))) (q (q (w 0x1e6c13682e513d2 0x139c54d87ff0e82 0xa3c059812c96e3 0x2cf25b9c26d1666) (w 0x260438e8b730572 0x123c43a88a31186 0xb945b8848712ee 0x1ffc3a084490976)) (q (w 0x236c59ec4e71536 0x2dc629385290a2e 0x2ce407688570db5 0x128c10989d908fe) (w 0x1c845b18b650e72 0x2dcc0db80b70e3e 0x2aac5998b21051e 0x28443a084bb04da)))) (q (q (q (w 0x14a428b86a5048a 0x2cce3cd89df0d4e 0x2ca259cca3510c1 0x1c845ae4b638946) (w 0x22345aec6f51302 0x277c25d8b3916c6 0x2d9605c82929673 0x1c840968b738382)) (q (w 0x2ce442b88850dea 0x2d7259cc9df0976 0xafc59c887f109a 0x12ec1368b330572) (w 0x1a941228a110e82 0x1a9c29385290a2e 0x2d52599c79b13be 0x2e41498459033e))) (q (q (w 0x1bd44c08721025a 0x277c599888110a2 0x1e6c4f384bb13d2 0x200c03a87ff0e82) (w 0x1d6c169824505aa 0x14a435282e504da 0x1fe44e286a70a4e 0x2dc44fb84e71536)) (q (w 0xb4c35286a7048a 0x1fe43ad89c505aa 0x9b417284e71536 0x8944de873c93d3) (w 0x2cc14949bd9642 0x13c0de812d1667 0xb4c0d485d10426 0x1d04399875b05aa))))))) (q (q (q (q (q (q (w 0x2ce613687ff0ff2 0x9141698b670ebd 0x254a5aec26d05ca 0x2d9c4064b758ce6) (w 0x2dd25bcc6a716ef 0x19e60b0867913d2 0x1cb4038818b1585 0x1c7a396c3190ed6)) (q (w 0x90c16c812d165e 0x277c21a826d0e5a 0x2a3c05c8ac106a6 0x58c2b3472d8912) (w 0x1224396817113d3 0x14940af85668e5b 0x6a436d871f025a 0x2e439682d505a6))) (q (q (w 0x2a3c4ef873306a6 0x24fc24484351582 0xafc4b988c7146a 0x1d6c03a8b6d0572) (w 0x1fe4401879b0f4e 0x237c2738a9b0ffe 0x255c423887d1156 0x9b40b082e50cf2)) (q (w 0x62c2b546798976 0x1efc39389811402 0x17dc4c5472d901a 0x264390812c965f) (w 0x9b4590828f0dba 0x110404e847296f7 0x2dfe344896496fb 0x149c4c0898b0bde)))) (q (q (q (w 0x2dfa5c0c30f0622 0xc445c086a30de2 0x2a6c2758af5061e 0x21d440682e50d26) (w 0x11cc49d4b819082 0x230c04d8097092e 0x2e025c1c92b0176 0xb625b3c8a316ce)) (q (w 0x26c04c87330ba2 0x260438688970176 0x2da45b34b818dea 0x22d45b1891e96cf) (w 0x28d448f4b8591ee 0x21744d8884c970f 0x2e2e34489269713 0x15aa2e6c5cd0425))) (q (q (w 0x2cec50084eb162a 0x12bc45b4b158a4e 0x16542e94b8d892a 0x262c44b83b50bda) (w 0x1a8435689810db6 0xc4413682e50a4e 0x19cc5b343b5861e 0x148c595893a8bdb)) (q (w 0x13ac59748978a2e 0x50c3968a9b0d26 0xc3c18882e50ffe 0x225c45188751082) (w 0x2cbe18689051186 0x101405d809708ed 0x262c36e89810e1a 0x24ec0e085f70526))))) (q (q (q (q (w 0xc44184826d1646 0x228c43a8841061e 0xc3448288c3112e 0x24ac59787a70e82) (w 0x1a4c54d84eb15ea 0x11045614b8f85ca 0x2604386818b0176 0xa4c4c586dd0e4e)) (q (w 0x2c8c49d81c10bee 0x230c45188751082 0x6f41494b91857e 0x27145c786a29727) (w 0x1a4c2758b910f76 0x9b41728a9b15ea 0x225c18783110612 0x1d0418689051186))) (q (q (w 0xafc4958b2f0f4e 0xa4c0558462971f 0x2e564958b918382 0x1d45b084d1095a) (w 0x2e3c3fc8803138a 0xb943478b2f0e82 0xc3c188830904da 0x230c44b88a310ea)) (q (w 0x24ac1868905057e 0x58416286790bda 0x20fe344883e972f 0x187c4ae4b9985ca) (w 0x2e7613386669737 0x2e0438680050175 0x18945bf4b818dea 0x7041494b7f8d46)))) (q (q (q (w 0x9b45bf8b81173f 0x21d418783110976 0x225c35187411146 0xc3448282bf1186) (w 0x26025d0c0531256 0x18c10f898b16fe 0x210c42084fd09fe 0x225c4518875114a)) (q (w 0x2e462438b909747 0xc3c1888ba11745 0x230c18689051256 0x2d142b44ba1857e) (w 0x1e3c0e082930282 0x2e840288b7f0dbe 0x271403a8b9109a2 0x1fe440187410eb6))) (q (q (w 0x225c5cb8b990ffe 0x21d445189051186 0xc4413682e51256 0x17b415f830f061a) (w 0x2e2a5a2c1610cf2 0x222441486a30de2 0x110407084769717 0x1d42b58ac307ee)) (q (w 0x62c3d38b8b1022 0x1c44393872d1302 0x1a4c27585f71316 0xc441728a9b15ea) (w 0x22244148b89061e 0x26021fbc523061a 0x11ca561c98b162a 0x11da5c5c0970882)))))) (q (q (q (q (q (w 0x1c3c37d80e1080a 0xa4c5c580bb0e0e 0x13ac2768ac3037a 0x271403a86a316c2) (w 0x1fe440187410f4e 0x1a3c16283f70ffe 0xc44184826d05ca 0x20a41868b89061e)) (q (w 0x247c4fb85231112 0x17b415f88b5146a 0x19e40b08b4510da 0x11bc05080e087ef) (w 0x26043d3840508ee 0x108a050c7110e5a 0x19cc46d40e18c9e 0x22d21fbc3f7080b))) (q (q (w 0x9b44de45ed970e 0x1d745bd82d48e1f 0x1a94406880b0e82 0x1c3c4c5898116ba) (w 0xb9454d869309d6 0x1c46293852904da 0xb4c35280ad1089 0x1d6c4e2828f05aa)) (q (w 0x1c443ff87f90e82 0x149c294826d05ca 0x2bd43718aea8e5b 0x1a9c2f6872d108b) (w 0x12ec1368b771422 0x17b642e88891052 0x279c45a84a313b1 0x148c388872d123e)))) (q (q (q (w 0x222441484bb04da 0x13ac5bd49bd90ba 0xa9c54d82d502ce 0x1d043a689e70eba) (w 0x26f4353880d1016 0x20a425d826d05ca 0x1d6c4fa49bd9112 0x2bd43ff87f90e82)) (q (w 0x11cc1ab86da93eb 0xa4c0b381b708ee 0x2b0e5be80bb025a 0x1bcc38d870d13ee) (w 0x13ac2fb86ef0dba 0x2a6c57a869305aa 0x1d043d389e70eba 0x148c508880d1016))) (q (q (w 0xafc45a8a35123e 0x222442e892b0bda 0x12ec13682e51052 0x1c6e43a87108bdb) (w 0x281c4168b2b102d 0x156c2af871b105b 0x2a6c17285170a46 0x2bae211856a940f)) (q (w 0x12ec4518a0716f1 0xc451872c940f 0x84c2e887330e06 0x1c8438587390176) (w 0x914294812d0e3e 0x1a9435381b70132 0xa3c16a82d31422 0x27144dd8aab1642))))) (q (q (q (q (w 0x1ffc3fc87410eb6 0x9b41728a070007 0x210438d45d18976 0x59c15389048e07) (w 0x1d744dd82d516f6 0x203440587410e9a 0x13ac45187030d4e 0x12ec13682e51536)) (q (w 0x9b417285d10006 0xb944fa40038976 0x1c5c3af45d184da 0x4b442682d50222) (w 0xcc43087211656 0x1c4436e8001006a 0x1c3c27585d104da 0x14a428b82e50d26))) (q (q (w 0x2a6c2af855b0a46 0x35450281108067 0x2ad43bf887f0156 0xcc043888d1656) (w 0x134413682e5105a 0x157c2ad85230a2e 0x1d7416a40339536 0x1c84153812d0e96)) (q (w 0x1b74000803510ae 0x13ac2e8826d0e22 0xb94349870f1536 0x277441040018a52) (w 0x2652088ca331376 0x125455a89d90156 0x4440008885111a 0x9b417285230066)))) (q (q (q (w 0x2baa000ca9b09a2 0x1b40af82130bca 0x2dec3c5873b00d6 0x121c42c898b0dee) (w 0xb4c0db80ab08c6 0x26ec555828f05aa 0x20443a0875d00ea 0x4353880d1016)) (q (w 0x1a4c26884eb0e1e 0x174413682e51536 0x12ec2e8800316d2 0x225c46140018bda) (w 0x2e3433a4033920a 0x1f72088c5230066 0xc84559415f802a 0x2cac59185470a86))) (q (q (w 0x26405d455b914a 0x1bcc38581c10526 0x2b0a2afc8411146 0x1bcc36e870b0e42) (w 0x12bc5c68859102e 0x157c5c48675090e 0x2bd434984eb044a 0x12ec13682e51536)) (q (w 0x1d416a82d313ce 0x20443a087a70eba 0x444353880d1016 0x17b400082b9057e) (w 0x84a000c26d05ca 0x420245ed80d6 0x633c816107ee 0xfde27986dd0f69))))))))) (q (q (q (q (q (q (q (q (w 0x2dea000c00116e9 0x21b4497440582d2 0x633c800112e6 0x2760b3809d0259) (w 0xafc4b989b1118d 0x10041ac898289e7 0x1ccc0db80b30cf3 0x2aac14786a30986)) (q (w 0x1dbc4e2851d086e 0x210443a88a30e82 0x2a6c3ff87f9128e 0xc4413682e509ce) (w 0x2daa381c92b061e 0x297c353470b89ae 0x139c54d87f9138a 0x2a6c51b86a68e1f))) (q (q (w 0x1c6e26b851d0e23 0x21ea385c70b128d 0x159c39cc6fb0282 0x1c2a3bfc8591676) (w 0x2dd400081610ce6 0x130c0d086788e17 0x68621b80b30e66 0x159c46780ff10dd)) (q (w 0x19d44578487092a 0x236c0d088cd1362 0x1d4555828f0d46 0x1d043d3876f138a) (w 0xc3c3ff87f91006 0x147438d8a9b0622 0x206c42888d109ae 0xb9438588d31102)))) (q (q (q (w 0x686000826d02c2 0xefc0c583cf0ad1 0x1b7c37a87870e56 0x10042e78359024a) (w 0x1d426184c50d46 0x200c399876f138a 0x147454d87ff0ff2 0x216c43a88a3086e)) (q (w 0xc44136892b128e 0x139c5714679861e 0x1ed651a88668e17 0x1ed440bc9f716c1) (w 0x206e43288911172 0x159c2b283d70f09 0x4944fb878588ae 0x131420085cf06b2))) (q (q (w 0x9b421b87330986 0x208628e879b0622 0x2084444885d102d 0x1d440d851d0d46) (w 0x1fe4401876f138a 0x19e43858a9b0ffe 0xc4418482c50d1e 0x164c23c4817861e)) (q (w 0x1ab458b86d70ef6 0x10041ac81291302 0x10f439984c3098a 0x27143518b231276) (w 0x1ffc3fc87a70ede 0x228c48288c31536 0x251c42d884110ea 0xc3c188830904da))))) (q (q (q (q (w 0x58400088170222 0x164e0d082b9057e 0x2d823bdc9b11171 0xc2434782c510b2) (w 0x1fe44e2830f0622 0x27dc54d880300ea 0x164c5c4877b09ae 0x58440b84490222)) (q (w 0x68415f82b90002 0x10040948a868223 0x271426184c50d46 0x1ffc3fc87330ede) (w 0x248c26e84371536 0x254c45d89b10f6a 0x21a441988931282 0x584188830f0222))) (q (q (w 0x68415f800104da 0x164e51b8a9a8223 0x1dec3da870b0e21 0x1c4638d89471172) (w 0x248c35384dd0b25 0x254c45d89b10f6a 0xafc08887111282 0x4460d0800102c2)) (q (w 0x100437d87530581 0x1a8c21b86d50986 0x40c43745938a3a 0x121c24a8567119e) (w 0x236c4d888af0cea 0x271403a8593119a 0x200c3cd87a70ede 0xc3418787ff0ff2)))) (q (q (q (w 0x147438d8a9b0622 0x220442888d109ae 0x5840d0811111a6 0x165c36941118002) (w 0x62c1fa87250f0a 0x27dc1ac85670aca 0x13140928129024e 0x25cc46387b50986)) (q (w 0x2db421b82bf0e66 0x21f4423895704da 0x1dbc3ff879b1296 0x2a6c40180750ff2) (w 0x16f45b541a18b7a 0x68449784f311be 0x3fc2b341a191be 0x408881a081ff))) (q (q (w 0x2a1c399400182c2 0x130c09482cf0802 0x1ffc3fc876f098a 0x5862fb86928223) (w 0x2cec17383d91319 0xc4434a86910aca 0x23c20d0c6a7061e 0x9cc58c40018002)) (q (w 0x63398000859f 0xfd6188830f1301 0xb9c349822505a5 0x13ce20f8b26892b) (w 0x235a2c9cb471185 0x1c5c3df45bd8d12 0x224043856d0226 0xb8c53a40878116)))))) (q (q (q (q (q (w 0x2ca447e471184da 0x29c0674717861a 0x7ac1574725829a 0x62c37a872a83d7) (w 0x107e20f88728ea7 0x16d23bdc1f10b6d 0xe0423c47858726 0x25e05d8007012e)) (q (w 0x236a23cc1250989 0x205e4b587b58b86 0x11e240dc30d1331 0x1b1440b447989b2) (w 0xa410c9710002 0x2d9c2e8844916ce 0x1c0e5b387028007 0x2daa416c24516e1))) (q (q (w 0x254c46d800310b6 0x1a9441686a68007 0x1d6c4e282d505a6 0x1c3c2738a9b0ff2) (w 0x9b400187031256 0xe4a988db05ca 0x6f41498b831729 0x1d043d387091316)) (q (w 0xb941368b2f0142 0x112445188751082 0x1a9c18783110d46 0x254c27684eb0066) (w 0x230c268855b1276 0xc15c8905057e 0x2e42050c82111b6 0x28441f87ff0e82)))) (q (q (q (w 0x2084172826d09a2 0x1dfc5cf40a191b6 0xc3c188887504da 0x108c2b441bd8d4e) (w 0x2e043c480510282 0x7041498b7f0df6 0x13f427f87f7043e 0x1d6c03a81bd1722)) (q (w 0x1ffc3fc88030e82 0xc4418780a11536 0xb9413686a70d46 0x228c43a86d10c96) (w 0x254c15f80330892 0x434780030572 0x28625d88db1042 0x11241368b91171d))) (q (q (w 0x254c172880d0e82 0x202c4f38a9b09a2 0x208446d80030142 0x12542af82d4837b) (w 0x2a6c57a84eb037a 0x202c3a089e70eba 0xb9413680a1101a 0xc4a982bf0892)) (q (w 0x442050c8db1042 0x271449d86a3087a 0xc4418787f91646 0x216c38d8a9b0612) (w 0x254c01980a1128e 0x230c45188751082 0xc15c8905057e 0xfd2050c8db1042))))) (q (q (q (q (w 0x2cec149845916b6 0xc3c5af85930efe 0x254c13683090622 0x230c45188751082) (w 0x14a41228b3c8223 0xb5416984070a2e 0x9b408886a70d4a 0x1ffc3a0879b05ca)) (q (w 0x1d43fc89c50eb6 0x254c2738a9b1006 0x251c33c871a8223 0x2414050892b0222) (w 0x254c00182bf0572 0x2e4a001c82111b6 0x34a050c26d05c2 0x2c844c541118816))) (q (q (w 0x1eea0dec2bf0e22 0x127c4c244ff8ede 0x157e21a846e8ab7 0x25b22c9c3790912) (w 0x436086cb0b86 0x1b0446e46798006 0x19e600180010cf2 0x19da381c9f30005)) (q (w 0xb94515470f895e 0xb640db82128fef 0x50409c82931043 0x15a209cc04f04da) (w 0xed20a0c08b0112 0x1942416c0ad036e 0x96c2f987430e9e 0x6f61fa8adf037a)))) (q (q (q (w 0xa4a41fc2bf0fe1 0x2082428c025004e 0x1d043ae89a9080a 0x1cec351880d1016) (w 0x17cc56f86f70c36 0x222442e89290bca 0x13ac27384d71052 0xc3c1728a9b0d26)) (q (w 0x2da413682bf108a 0x139c5664405857e 0xb94410ca9b0d26 0x2b7c30d892890db) (w 0x502439c4eb09ce 0x21ca0a0c88909ce 0x193c2b4487389da 0x1cdc395841f0272))) (q (q (w 0x2a4430d83f50dea 0x214418783111252 0x159a09cc6a304da 0x15a220fcb150ea6) (w 0x1c9c1fa818b07f6 0x2cc22687330db2 0xc4420f81c10526 0xb943a08851061e)) (q (w 0x4e45b986a304da 0x1d04428875b10e6 0x1a8c13682e50ffe 0x1d40a087f9138a) (w 0x25a09cc86d1006 0x2c8c05d891f0882 0xfd436f87090efa 0x24a445a861b0c32))))))) (q (q (q (q (q (q (w 0xc24273809791ee 0xfee187830d0622 0xc341888309012d 0x2d344ad4097861e) (w 0x18a448188c11272 0x3842b4441f8c36 0x107c36f87530f1e 0xfec3bf80970912)) (q (w 0x4e402780530142 0x1d04187830d0622 0x271435187ff0f4e 0x200c03a81410ff2) (w 0x170c438404f90da 0x24a2027c405009e 0x139c2ae8829037a 0x2114350852709d6))) (q (q (w 0x20b2029c26d057e 0x21444d4828f1642 0x1fe43a087d90eb6 0x14c54d87ff1002) (w 0xafc422851d05ca 0x123c043405384da 0x21e44484e7016e 0x2a6c04bc6e3051d)) (q (w 0x14c42e84e7016e 0xb9413682bf010e 0x2862738b8480a7 0x240c4608b631271) (w 0x6a4226873281c3 0x20043ec83b509e6 0x1d04428880300ea 0xc3c37a872b0ffe)))) (q (q (q (w 0x1474059812d05b2 0x2e429383f50e3a 0x1fe43ad82e50622 0x115a09cc26d1536) (w 0x1b6c2b0873306a6 0x96c104865116aa 0x4b416c81390be6 0x1c745cf80b30172)) (q (w 0xc3c18883f50d5a 0x1d3c3cd86a10a4e 0x21443fc875b1002 0xb9454d87ff0e82) (w 0x147429180e104da 0x2232070c30d0a2e 0x4e643f888516c6 0x213442b8b6310c1))) (q (q (w 0x2845c2813901c2 0x13c28b852300a6 0x201a027c30d0d96 0x1cec2f64053857e) (w 0x13ac2f286f716f6 0xb541698929036e 0x26a45908a9b0d26 0x279c3ae885100a6)) (q (w 0xb94406880b0e82 0xafc043826d108a 0x20a442e872c8143 0x21c13688450e36) (w 0x1b8c54d4087857e 0x21c273805301c3 0xb9413680a10d4e 0x279c41040878e36))))) (q (q (q (q (w 0x28617286a71016 0x2e1415c85d11379 0x148c28b871b1242 0x2d920a0c0870142) (w 0x10ec5aa812d036e 0x260439d87211672 0x1d0442880710dea 0xb4c12282d50ffe)) (q (w 0x6de13687f90eb6 0x21841558b6310ad 0xde01a8037109a 0x4e425182b913b1) (w 0xdc0db887f111a 0x279c3a689c50d4a 0x139c54d87ff0ff2 0x14a429385230282))) (q (q (w 0x9b404380a10a2e 0x13c365871b05ca 0x19e400180010e06 0xb943fd880a806f) (w 0x21e30985bc809f 0x16d2050c6cb11b1 0x235450788cf0b26 0x4e6351860f0c32)) (q (w 0x2dc2478b6f051d 0x148c4678b63115e 0x1b2c46c81390a2e 0xc44186830f1196) (w 0x21c468413984da 0x4e438d86a50142 0x1d043d389c500ea 0x1ffc3fc88030f36)))) (q (q (q (w 0x1c0c46684e71536 0x433c82e5006e 0x1c3c45d40378006 0x13c42f98ade810f) (w 0x2a6c349861b09de 0x1ba44e288050d46 0x1b62050c2e50e7a 0x4e639981c11666)) (q (w 0x20cc4348141886a 0x2c8c49941bd9246 0x1a8c30d83f5037a 0x1fdc3ff87f9138a) (w 0x9b405080531176 0x234c449883310d2 0x4360895505ca 0xc18688fd0612))) (q (q (w 0x24ca029c0371246 0x2b7c050cb630a5a 0x1a4c27784f10be6 0x224c41988691536) (w 0x145c18688fd05ca 0x28628b80a0837b 0xfd4172826d0281 0x21a441988931246)) (q (w 0x82625187168283 0x8243a081411265 0x22ec0de87ff0142 0x248c0298517107e) (w 0x234c18688fd0e06 0xdc360895112aa 0x21a029c0010006 0x1732043c7f1057e)))))) (q (q (q (q (q (w 0x10dc09c40a18352 0xb540b58981036e 0x1ffc3fc87410eb6 0x101c352861d0fee) (w 0x21c491804f0d4e 0x21a4136895100a6 0xb9446988931066 0x400186c112aa)) (q (w 0x400186cb006e 0xde24984608007 0x1b6a027c0ab08cd 0x10dc22b40538b2a) (w 0x4e637686f2810f 0x237c4b986cb169d 0x23c40a0c0010006 0x6de2e188c882d7))) (q (q (w 0x23ba0dec5bf11d5 0x3fc59b4209836e 0x1e6c3d38075151e 0x96e406881101ff) (w 0x1e9c3cd8aa9166d 0xb9c2f9869286a7 0x8260a08208876b 0x13b41fdc2e90d29)) (q (w 0x5ac3658208880b 0x12644c240018002 0x9b41718b6482d7 0x107e02a878e8413) (w 0x128e04780930b05 0x23c04980570b09 0x162439940578946 0x205c4f880008947)))) (q (q (q (w 0x157627a846289e7 0x116c2b0c6e70ee1 0x1fe43b784c28b27 0x17362c887328b7b) (w 0x84a2e8c0b7021d 0x1312110c19f0442 0x10bc2c245ed886e 0x13e1b2804e8be7)) (q (w 0x16da30dc429149d 0x65c091461d8c5e 0x5400b803c8247 0xde1ba80368c9f) (w 0x268a328c0450759 0x7a4101467990a6 0xa9c12382a88ddb 0x1c260bd80f68e07))) (q (q (w 0x137414789c908b1 0x9bc3d4471785ca 0xbac0b047278b1a 0x1cb60dd874882c3) (w 0x8423a4c3d106d9 0x1d2a120c2410346 0x29ca3a7c2a7132a 0x16fc4b7477f8916)) (q (w 0x1234290884e8fe3 0xd761ae83968a43 0x1fee21b84d30da9 0x18323a8c7510cdd) (w 0xa6a403c05f00ba 0x124423148218196 0x20ce11c8298905b 0x10d454c89970da9))))) (q (q (q (q (w 0x1cc43fc483f8912 0xdac1b48988908b 0xeb408883b090a3 0x16e018802b00b6) (w 0x122c05b8a931531 0x16fc3d64111886a 0x21b62e1801e90af 0x1b4a439c857003d)) (q (w 0x81a2c5c58b0b1a 0x1636015802f04d2 0x1e643d4859d08ad 0x21ee3178a0e8b3b) (w 0x16764f3859d0d21 0x13442738aad0fc9 0x225e008800f001a 0x22be0f283210569))) (q (q (w 0x7a464c31115d9 0x154440f48cb8b7e 0x1c5e05b8716903f 0xbbe36e876705dd) (w 0x27a2468c6b70fb9 0x4446845258a4a 0x210a468c00f001a 0x1c5a468c8d10ce6)) (q (w 0xd441de4717886e 0xa9c09d809c877b 0x27ac40c409d851e 0x1c74421809d0576) (w 0xb4c3f382451302 0x2bbc508840705aa 0x1d043a689c50eb6 0x2a6c37587ff0ff2)))) (q (q (q (w 0x1ee438d82e5112e 0x3c00688350aa2 0x9cc40a88130022 0x21244138823061a) (w 0x12d4091409d91a2 0xac15d88191086 0xac0914245805a 0x2dc3a7402d805a)) (q (w 0x20bc41587b101be 0x279424d84a7096a 0x9cc008800f001a 0x9141728849061a) (w 0x44007800d0fba 0x2344411809d103e 0x26fc3f1409d904e 0x340078011013a))) (q (q (w 0x48e2438ab8813b 0x3c006809d0fb9 0x1b14526409d8022 0xbc436e8766848b) (w 0x1c7634087e285e3 0xac21884990761 0x36c153474f8062 0x5bc35340db862a)) (q (w 0x1bea0b7c315054e 0x184c4d042a78c4a 0x1d9e04b8692862b 0x20d4219849b13fd) (w 0x37c27384dd0fce 0x1ffc154869101aa 0x3439e87410c02 0x20d224dc011001e)))))))) (q (q (q (q (q (q (q (w 0x116240fc4e713e2 0x1a443ff879b1682 0x126c14881bb103e 0x17c43b382ed05d6) (w 0x80c2c681d3003e 0x3c010800d005e 0x2054409802b0022 0x207e05b82bb04d6)) (q (w 0x26040c6810d080d 0x13bc36e898b0e56 0x1a440eb82ed09ce 0x8424d81610ece) (w 0x1c644e288151026 0x36c3a087ff0e8a 0x704148873d0c02 0x8613582bb016e))) (q (q (w 0x842f3868b0f85 0x2344424881f0f56 0x2744218a270f72 0x3c0068011005e) (w 0x271c02d40219046 0xb202dc4b7005a 0x16c40c410d896a 0x864218021031b)) (q (w 0xb641a802d1031 0xeb43a7838d10e5 0x16c3d8848f106a 0x3c24380310056) (w 0xb2018c011001a 0xc441784890916 0x210c010802d890e 0xc625389e48043)))) (q (q (q (w 0x843f284ab1571 0x3c00680111086 0x3c006809d0e3a 0x1bfc53940218022) (w 0x1a9204ec0b70916 0x1ad433841d78c26 0x126e2738a9a880f 0x2ae225ac1e70b75)) (q (w 0x137422c44af895e 0x137434a4601886e 0x1ad62458a988ce3 0x108a37fc36908ad) (w 0x1ea21fcc56d07f2 0xa3238ec2770876 0x7d20d2c1a5033a 0x3b450a472b84aa))) (q (q (w 0x58c0b286a68e8b 0x59621a847482c7 0x20ec0f4861f0f59 0x10cc07686890566) (w 0x2844352851d0fce 0xc2419288490d4e 0x84008800f001a 0xac01786ec8e9f)) (q (w 0x163446546ed8042 0x3456487ad8f5a 0x1f9e0108011001e 0x1f9c3d582bf0319) (w 0x4442185510f72 0x10ca0c6c00f001a 0x29f426e87c30d12 0x26fc3f182e51536))))) (q (q (q (q (w 0x1ee4010831b104e 0x3400888430aa2 0x20d20c6c18d001e 0x3b44178b59021a) (w 0x10ce01082b101aa 0x443dc874f0281 0x209c41a800f001a 0x1eb20a0c0210636)) (q (w 0x1ec415f881d0dda 0x442a887b90ddb 0x5023a7c00f001a 0x5062a88021064a) (w 0x10ce21989db1091 0x1d3c219810d0281 0x1fe43d389c51086 0x1bb2086c18d0ffe))) (q (q (w 0x342a887b9095e 0x1f943ee8011001e 0x44007800d021a 0x10f428c8472821b) (w 0x63629586a68283 0x1972219c0d51415 0x14ac23944af8852 0x1d3e30f86a48ddb)) (q (w 0x215a376c43d0dd9 0x80c2c6801f03d2 0x44007800d005e 0x1f7200fc0210056) (w 0x343f1802b937e 0x272017c011001e 0x20ac41a882f09ce 0x12c424f826d05ca)))) (q (q (q (w 0x15444e387b90956 0x44007800d1086 0x29ca04ec02f021a 0x20bc2738b59132e) (w 0x12c424f882b106a 0x15444e387b90956 0x1f74008800f001a 0x2743b68a1501aa)) (q (w 0x44007800d0f62 0x1f72010c02f0042 0x3c006802100b6 0x343d5886d0022) (w 0x7e00f8011001e 0x7c42489db0fb9 0x7e008800f001a 0x8617680b50529))) (q (q (w 0x2a42017c6550b01 0x5ec07c405b8a56 0x38607089a8813b 0x4400f81230fc9) (w 0x7a086c00d001e 0x343ee810d005a 0xac2006c011001e 0x9bc148400f81ea)) (q (w 0xc6c56440118376 0x6fc0dc8988803f 0x11d42018472805b 0x48e21883aa821b) (w 0x6e61b583690e59 0xa6a0dfc5230ac9 0x5540cc440382a2 0x100e18084028aa3)))))) (q (q (q (q (q (w 0x4ca10cc22d0431 0x14ac351414f829e 0x17fe00685fe8b1b 0x2732031c00d00c5) (w 0x344fe472d801a 0x1eae0068a688edb 0x2bda3d6c00d157d 0x3456247b1801a)) (q (w 0x1436006850c8f73 0x1023e1c00d0fdd 0x3401f4041801a 0x1ee006807a807f) (w 0x1da01ec00d0079 0x3403c4077801a 0x1f8e0068a6080f3 0x193a3f2c00d1691))) (q (q (w 0x3433c464f801a 0xe1c0f78040801b 0x161233cc5b70b6a 0x199a3f3c4310d9e) (w 0x16e23f7c6c504d2 0x79c2db4813870e 0x10c4252857a902b 0x4ac13c87a89033)) (q (w 0x260439086db0db2 0x4ec12486f50d5a 0x1a9c20081690132 0x1b663ca84c30bda) (w 0x1a340b9814b0265 0x52c09a481d899e 0x207e22189e08297 0x56e1f7815b00c5)))) (q (q (q (w 0x964198807f0c8d 0x209e2cf87a89047 0xac2415c01b01a1 0x11aa395c2b30e56) (w 0x178c2e9446b8cda 0x20d6134865e905f 0x1a2c125821b0531 0x5340a882dd0686)) (q (w 0x86e18d805d0536 0x92e1d7835d0761 0x6321aec0cb08c5 0x2a6241dc43d161e) (w 0x1d2c4cc48438f4a 0x179455348498f52 0x1e2e3c5842290af 0x1eb220fc41f0845))) (q (q (w 0x15a436c29d014a 0x18ac35240578962 0x1e8c4e289ee912f 0x22943e080569197) (w 0x1f06278869480af 0x11ca359c6b30f49 0x2346353816d82da 0x81c10281ad03a1)) (q (w 0x235e0d681cc91ab 0x1e7a46cc48916b1 0x1acc237479f8be2 0x23ae291843509ce) (w 0x19924c2c4e70d21 0x183c30c88a10d96 0x1a92049c0930122 0xd3418482df0ade))))) (q (q (q (q (w 0x1b2c048808f0696 0x22542df84e71142 0x22a2047c09300ae 0x1ce2047c08f137e) (w 0x2cec292824906a6 0x28445448a8f0ace 0x23444785230912 0x200c3cd89c500ea)) (q (w 0x139c34887ff0ff2 0x22644df88a90f3e 0x22544258085011e 0x27cc445405780ae) (w 0x6c067405780ae 0x15e02b88a4810b 0xaba046c7a90f49 0x6b43d6408f864a))) (q (q (w 0x32c37e40918032 0x7841574093895a 0x1ce60d781cc819f 0x229435b86731149) (w 0x1d1a02bc057115a 0x11ac54c479f83a6 0x212e172869288d7 0xa3a445c5271439)) (q (w 0x1d9a447c0b70576 0x3fc401476785ca 0x6439540ff8ffe 0xaca44ac7ad10da) (w 0x135c2b2489981da 0x139c56048a18a3a 0x22a6186885e914b 0x1f8a456c2730551)))) (q (q (q (w 0x15c50147e3802a 0x5c00a87c2932b 0x2723e1c0570026 0x294c3e1409d8152) (w 0xeb420583b08f87 0x265e1b283a88817 0x862384c0a90e11 0x94c5a941af835e)) (q (w 0x28611280a08433 0x20521a8c3510e91 0xd5458847498c72 0x20be2c4882e902b) (w 0x1d4a41bc83710d5 0xaec08847538112 0x1c5e13687168223 0x13ca001c69f0005))) (q (q (w 0x122c1a944f384fa 0x6e601381b886a7 0x442016c0270059 0x9f4001411184d6) (w 0x13ce34f84f28007 0x11fa3f1c0570fc5 0x95c3f1486b81ea 0x268e02282049333)) (q (w 0xeb24d8c045040d 0x5f44ce49bb86ca 0xebc1f28376937b 0x27761cb89cd875a) (w 0x257c4f0c5bf12d9 0x10241ef80d293cb 0x27a61f385148813 0x1c2c49184dd1281))))))) (q (q (q (q (q (q (w 0x15c009864e8e17 0x6f60de88ee8c9f 0x245a4f5c0a90265 0x17428a49ef8be2) (w 0x27d642286908a2b 0x122454a49f7886a 0x238c13988e093fb 0x27fe13989f491c3)) (q (w 0x23aa501c2610cbd 0x144453848eb8912 0x1ea440586aa940b 0x80a513c30d140f) (w 0xd4c2b34a2b83c6 0x28d60f282ae9467 0x15d40ca87b10cc5 0x6041584a4f80ae))) (q (q (w 0xc3413982aa94bf 0xc3413986be94c3 0x29a640589868d7f 0x5141be85f7083d) (w 0x1a4434a81bf06d6 0x1d454b8a8f08de 0x20443cd87a713ce 0x122421a880d1016)) (q (w 0x1da20fc4e70a46 0x99c1a640f181e2 0x29d60cb858294e7 0x11f2543c6cf1069) (w 0x13743484a938712 0x104620885b4952b 0x3e24f5c17b13d5 0x14140314aa78036)))) (q (q (q (w 0x118a554c0570a02 0x1840e84aad894a 0x2ace00d801906ee 0x3da55ac25703e5) (w 0x26f42db4ab9814a 0x26f602b82b30b72 0x3da017c653005d 0x194e23e84850942)) (q (w 0xeac1d484b70075 0x139c5384abf80ae 0x2b0e063829a94e3 0x3602b800d1041) (w 0x57e02b801702bd 0x1192562c23703a1 0xe2c4ca4497892e 0x28f631a8a3d0b6a))) (q (q (w 0x18dc2ddc38b0b75 0x10e421d81dc959b 0x8ae11582ee83bb 0x18a2ffc0570bfd) (w 0x15c4ce406380ae 0xee02b803a933b 0x1db2396c0570e59 0x15c3d5476d80ae)) (q (w 0x1ec602b87b08f57 0x14323dcc0570f71 0x15c00b450d80ae 0x4e02b8012802f) (w 0x1f9200ac0570029 0x15c0ad47e580ae 0x254c269894680af 0x2b8e18d82ae82b7))))) (q (q (q (q (w 0x18a4c6c3b71319 0x1752575c2f705ea 0x202c3ea8733059a 0x170c46742cd901a) (w 0x2bb60e38298919f 0x262257bc5050f61 0x9e413d82e905ce 0xaba4c4c2db05ae)) (q (w 0xcb61968b0f83e2 0x2c4617f82fd00c5 0xa9a264c4dd0991 0x10d455742a78c4e) (w 0x13940e182f0962b 0x2a9408884e709d2 0x19143274111907e 0x7c43e142f18c86))) (q (q (w 0x279c56b4b178b6e 0x34402e81cc9633 0x56406847ad8f5a 0x2c9e17f81989643) (w 0x1212597c63b1331 0x1ac2599c1f10fca 0x121259cc6350d76 0x2cf62a580f50b66)) (q (w 0x2d0631b86390c9d 0x1906320863f0c9d 0x2654190864f0565 0x93c3314b458646) (w 0x7a44de8ac8849f 0xbc607a82f0968f 0x16ea5a4c3930081 0x124c54945bb8c86)))) (q (q (q (w 0x3b424e847e8c87 0xadc59e8b32893b 0x152432742b785e2 0xbc644e89b90a96) (w 0x28a259ec35f0755 0x32c24b4a29824a 0x1c43b58318892f 0x1dae0e5829e8633)) (q (w 0x2c4252bc43114ad 0x71c5154b5387d6 0x18c5888ac29457 0xeac1ef836296ab) (w 0x1d2c2354b5986de 0xc841a5446b8f4a 0x17ce36785f296b7 0xc1a53ac6cf14e9))) (q (q (w 0x250a5aec05f00c2 0x215a4a1c95f09ba 0x123c45b485789ce 0x22ea5afc933123e) (w 0x248a5b0c4890916 0x2d7c5b088b5091a 0x24ec291895296bf 0x24ac42b895296c3)) (q (w 0x24fa42bc96b12ca 0x2d8e4ab892f0912 0x25bc49c852312a1 0x2534291893496cb) (w 0x24f4291895496cf 0x2e6c4b24b6992ea 0x243421a890a96d7 0x2dbe588829896db)))))) (q (q (q (q (w 0x2dc649484351271 0x4ca50fc26d143d 0x7240314133829a 0x198a5b9cb6f019a) (w 0x18645b34b758d9e 0x2dde35386a516ca 0x20244b385e312d9 0x2dee404869296f3)) (q (w 0x25c449d843510ad 0x4ca42bc9771256 0x1b143314133814e 0x73e0e7823c96ff) (w 0x193c079838f0081 0x118a11ec47f08fa 0x178c425438f8266 0x25944b8896b11e2))) (q (q (w 0xe3c2674b819232 0x2e0e30f86aa871f 0x2e164b485e512dd 0xcc25bfc26716fd) (w 0x9641274b878102 0x2e26588829a849f 0x24f25c3c07f170d 0x258a5c5c92d086a)) (q (w 0x25624b1c95b0c3e 0x25664b186190c26 0xe3a4b1c2610cc5 0x15f6267857d02e6) (w 0x254c461848f1255 0x2e3e18688f6971b 0xb62470cab711c1 0x6443f34ab785ca)))) (q (w 0x2e4e2df89029723 0x12d25cac1cb0531 0x1ff447f46458c8a 0x1ff448b49139226) (w 0x2e5e48986191206 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1144037462735388731),(1,1008898684031033397),(5,15089733908562725355524),(6,117111680049305),(7,118210252169375),(8,1387139475112747028),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,127006143865001),(16,93091900048575592447320089),(21,139101241360530),(22,188186834760201105790816354310),(23,72846599242925462586622112),(24,16711950549),(25,74961259701092894466555928),(27,120960709206221),(29,11275534473),(30,106663500767378),(31,106663836401810),(32,109414427410578),(33,17717067785),(35,954862087519248530),(39,120960573808661),(41,119989835645858775448993796),(42,15089778950057228369924),(43,130306960498860),(44,37782510954696409776357408),(45,14093884491596361850967),(49,13691617436),(56,14942214005766452543494),(57,14228611156),(58,3514721),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,12080996517),(66,878300893853974677),(67,12544200351321898524740),(70,188572821504050),(71,17114259622),(72,954862638013374616),(73,959366237774938265),(75,14056689230934203318292),(78,117658147291287),(80,1342132618984276011),(93,10182981046451145187346),(103,104465886945443),(104,954848893111279762),(105,1080987069898670284),(109,93696436745360302324047897),(112,4612100382032457539620),(120,968380583385489559),(123,819742003801809042),(124,963857191877664914),(125,963870386419851410),(127,943339629854987689638083862553),(134,12617969311018801291286),(136,28134988232722636951518755016411298188626011226116),(145,1085491218543575176),(153,102265185853589),(156,9777116656828877504516),(160,12618009845614873600022),(161,15495828025202067570717),(164,130869614444426742494085140),(165,981873240057274514),(167,851282594758877330),(173,1117015867520688213),(175,1117005968963780754),(176,208915598319661),(177,210015244001311),(178,12617969311019002544150),(181,127008694321367),(182,103366625961301253300936735),(183,115463853326510728799469599),(188,9445737372922416595103),(197,1297054836638056472),(198,1720444882751512638),(204,1008894837821505688),(208,285881050824717964453197402117884972673210799628533764),(210,11363464596172608692259),(213,128451984121095870547787811),(215,102266259726501),(219,98967321714740),(220,210470662604424519479910858758),(222,131956831846452),(223,106390158035981836896362576),(226,10773132750418941878306),(230,94569275629730),(231,584364524697841972512619298978),(232,98967590576290),(235,1720444884228071486),(238,2089298664070889265111775794298884),(245,104465886994595),(246,1071983718196175011),(249,819750800968704162),(250,1035923583082487970),(251,1035927981531652258),(260,11363577187812560371741),(268,102266125508775),(269,846779546565255325),(272,1342130966160039973),(277,269893900405549592242462785540),(286,67103352950426298599358622),(288,1342104577746755623),(290,1139543209628106921),(293,8486475169087610273928),(295,9445818463005819003055),(301,948291390012129210737680359449),(337,1153054011731583152),(339,117572721930475793989894150),(347,77077839584553417196421303),(358,948295319537619351837998555195),(359,11437553315291949621270),(375,188185324230183448801647394820),(376,1148544913002635438),(394,1630372891680661546),(395,193137688850243785514731831302),(396,311984466277931287501548421126),(406,140203236188335),(424,178126521458757),(425,127242910916704578211946521),(429,128451984265228652957433923),(430,990910679572979865),(431,14228742341),(438,1459212463857246274),(441,990910679573176515),(443,116561924366530),(447,1468220762757849154),(448,1468229558850871362),(455,549711876443434445575661502622),(459,1035945575865442498),(474,1711436585461309485),(478,12175256455500821782597),(496,470968576149796767899684002923542193684484),(506,118479416146543790858043398),(507,1947341606001797778061369811271684),(508,7140240110045289810226629250220064),(509,1711436584052023325),(513,139100368937117),(514,1711436584387567645),(515,140204444491992),(516,131956429430987),(517,118761148940424),(520,130857387548875),(527,63639366473741374722174058835990413316),(528,122610043707528),(529,1513271052884099148),(537,12281438231),(547,117571356758811707972272146),(565,8437715154446058632630768436035609),(572,104575662488404121520398365),(586,114859537981652103437107245),(587,968391031027835033),(589,14020088499304699224117),(590,1013431976378949785),(593,231454378967090),(599,9445818464107209957583),(602,1071983718196175017),(612,104576695492558151838416922),(614,14130642861308592717856),(633,1080956278068961333),(639,2892123),(646,139103053717676),(648,209465488818270),(650,9298167940976408625325),(656,103366736637257697078992921),(658,106389051208817217095852063),(674,4686036005156035477596),(678,1144037465621479638),(680,1008927823371681944),(685,136904701624535),(686,1013430327178862740),(687,12617996333166656921670),(688,187473309876274),(695,210564866080828),(702,4564091872698069279833707603640506),(709,1751954682080706564),(710,1720444884026613847),(713,29621929590366440528429076),(718,126035128795223068785655858),(733,140203236384934),(734,14056842373115293614154),(742,1896072073475285042),(744,693273021504043199033845661704),(758,12765570287955625025562),(761,8892344074404938490016),(767,139104127639708),(768,12544348970109601751060),(771,138554573168874),(772,132507124900016),(773,131957302050973),(781,77380144799410672119767247),(782,132506923622566),(800,1076489519061254295),(801,122060220833999),(802,1148544911861473449),(807,113261375897751),(808,972886384317898905),(809,8191322751510791831698),(823,237501088940082),(824,1711436583985127484),(828,130857387352210),(854,14610172612439680614406),(857,188574633656412),(858,103366625956796554161872921),(863,12655038424156780027926),(873,14351864145614343290884),(874,102762273749971679968665625),(875,14499438098204019703812),(876,312071340344536793053234263152011549192619384494931972),(877,14647012050793696116740),(878,14794631044877875544068),(879,15089787958356128956422),(880,2892119),(881,3121461),(882,3481957),(883,3514709),(884,3547445),(885,38388006954229444257472567),(886,12618144953603694714902),(887,14315015698961427202052),(888,4237314471934653280185028529401894961879760900),(889,14610163604140780027908),(890,14794640053176776130566),(891,14942204997467551956996),(892,127243058301481241373081635),(893,14351918195407746891782),(894,972870438983245972),(895,12544200349672429731907),(896,126034132481866612198375459),(897,11437233557518980341782),(898,1085471976418779296),(900,100065961246871),(901,1008926177526521949),(903,16711852185),(904,11363460092572981239833),(905,1582161660512826952449269436645382),(907,309512516130751096919064748057),(908,3514649),(909,38388006895682099480059957),(910,1878054926387961875),(913,123313754401981196552126482),(914,98966449619093),(915,229253677752355),(917,1035928530884771990),(918,16980213949),(919,233103042428978),(920,227055728476210),(921,231453774987314),(922,3219749),(923,3219755),(924,94569476980901),(927,3416373),(928,3449141),(930,118210050842777),(931,15503507567),(932,132506654728361),(934,3449143),(935,1720444883825385534),(936,170980635459634),(937,23575750731575332442406918),(941,3383611),(942,3416379),(946,3547451),(947,37782916625420250870333460),(948,1677910021),(949,846776247359185044),(950,139104396091548),(951,3383643),(952,235302065684530),(953,2711877),(954,3219781),(955,3252549),(957,130857387352239),(959,12544200349122673680409),(960,3219787),(962,130857387614403),(965,1765472632016846924),(968,3514711),(969,3514715),(970,3416411),(972,3416405),(973,3449173),(974,267424670415232505818739146772),(975,15503056935),(977,3383639),(979,3449175),(980,229254751731762),(981,1067481769648562348),(982,64079746917623837158973586),(984,132507057873052),(986,16644374641),(988,139103322218668),(992,1711436583582269469),(993,130857387278494),(995,3416421),(996,3449189),(997,16980582616),(999,3449191),(1001,3383659),(1002,3416427),(1004,3481963),(1006,136352462291090),(1008,9445746397715669581984),(1009,113261375971486),(1010,69823399079013472785457310),(1011,1085491220020134048),(1012,37782916796574081288208404),(1013,99517077930132),(1014,11363757331797856657449),(1015,1139543212715278505),(1016,139654083887207),(1017,1117015867252736089),(1018,118210252169363),(1019,1711436585461309493),(1021,12544222869319833788441),(1022,1720444882952609847),(1027,138554371817629),(1028,131957099831405),(1033,15503745190),(1034,3763473600043745951748),(1035,16644964520),(1036,9445818456959444811989),(1037,767561210961707746907247755289),(1038,8191345281055142977682),(1039,14647124667723489001476),(1040,117110606307481),(1041,76775645059173299799933110),(1042,1878054926186668085),(1043,1878060973500547109),(1045,954870333856481429),(1046,1013430876867567764),(1047,1630365194897940554),(1048,115461271264294843655635003),(1049,130304745840813),(1050,1153054011731837097),(1051,569483248557709473859642834972),(1052,115459278781731209726378008),(1053,4685914397519326462002),(1055,240188780772717486579110027289),(1057,125731753624171893032935449),(1058,209463542431794),(1060,242662544862056434120058617881),(1061,1711436585125765173),(1063,103366625961301252495564825),(1064,1724175665335251888982071854546948),(1065,14295670941),(1066,8892402629996254372016),(1067,623996742056138886411045208132),(1068,1585320401457315857),(1069,1117015867520950365),(1071,11437260581316170539046),(1073,139104865747039),(1075,1144037465285902431),(1077,999917878961954975),(1078,954862637811957911),(1079,12617996334815991488534),(1081,1080990367426560146),(1083,2842965),(1085,132506923622615),(1093,1720444883556900943),(1095,93090424327065194845323289),(1098,69521056871586679282237592),(1099,1720444883556614191),(1100,118209782268057),(1102,127008492937429),(1104,106390158162085375443140688),(1106,12544348973408069525572),(1108,11437553315291949621286),(1110,11437247068867953737750),(1111,100617059377302),(1124,1720444883153936415),(1125,15237582610421116452943),(1127,117659019386966),(1128,945889557857503962288917987359),(1130,810744701494042760),(1131,94569275646117),(1132,12618144956902162472982),(1136,102266796671027),(1141,38388006945224995593953350),(1145,6937178350677985554046799231729689),(1161,115460902113240587350884446),(1185,9298194960917522522197),(1196,1080992568865448047),(1201,9445818464107209818287),(1211,1117015867253227609),(1212,16644964582),(1213,99517145047188),(1214,127008022913193),(1215,972895730301067417),(1216,14462598659850004201478),(1217,1582191371073917402547305542893572),(1218,1711436585126076501),(1219,1720444884026351671),(1220,427415423581759406123752360328824545656836),(1221,14499483139698522718212),(1222,145655974592827369775372087065332959723524),(1223,118210788794518),(1224,3137877),(1225,131956832206944),(1226,113262516822174),(1227,118761216065605),(1228,131405465313438),(1229,1630363545428901930),(1230,131404995747998),(1231,1630371791967707210),(1232,1630365194897940522),(1233,96768366002329),(1234,990910679572979859),(1235,140754200305817),(1236,11363757331797856657444),(1237,15503909030),(1238,136905372737752),(1239,118211795796118),(1240,96768365985945),(1241,2040049),(1242,38387453335714659312222246),(1243,3137879),(1244,127008023158934),(1245,118760544469061),(1246,127006412300454),(1247,2072825),(1248,140754200305877),(1249,1711436584387829820),(1250,3383679),(1251,16712081624),(1252,2793781),(1253,14093884491596361588791),(1254,972894081033715848),(1255,2040023),(1256,132502493905032),(1257,1153054008375845024),(1258,986406529182982294),(1259,127005875314838),(1260,1030031402612367521627907743794),(1261,2089209),(1262,69521204585167902387749000),(1263,12544200349672429494291),(1264,138554572243047),(1265,17114259606),(1266,138554573111420),(1267,3416445),(1268,9298167940976408666268),(1269,102265051635863),(1270,1153054008510062752),(1271,1080966173539803194),(1272,2040033),(1273,2040021),(1274,4612172461069388365874),(1275,37782916801080429829070898),(1276,120960776315085),(1277,13208440772759499882534),(1278,106389051208818866363474000),(1279,37782916801080429493313591),(1280,210015244394575),(1281,1153054011731837103),(1282,4686036005155968368732),(1283,38387453497865138430525490),(1284,3137889),(1285,12282150975),(1286,12282355862),(1287,15973802199),(1288,1720444883154165822),(1289,130857387352233),(1290,12550856854),(1291,3121493),(1292,9445872508950126633136),(1293,2039897),(1294,1720444883556876367),(1295,11585118262331840045082),(1296,208915598811228),(1297,1720480069539602519),(1298,12765583798754507153434),(1299,314470019054511214022663528498),(1300,15121510078609214046209153087049875460),(1301,1040431031067631752),(1302,2039961),(1303,232760535926521445027263594516),(1304,38387195198408261932539974),(1305,8539765982244929684115486726070297),(1306,104465886994601),(1307,3137917),(1308,210564866211932),(1309,14093884482798926389303),(1310,1148550411634335902),(1311,972870438983245974),(1312,132506655056079),(1313,1013428677844263062),(1314,788222854529573000),(1315,815247751164223624),(1316,6973684508163130433672),(1317,127005338443912),(1318,1153054008510218409),(1319,633898146676455130864331128993),(1320,968391031162069145),(1321,15973802191),(1322,16980025492),(1323,9445818456959444320409),(1324,1013428673683046536),(1325,1153024870512320663),(1326,122060220801174),(1327,122607828721814),(1328,11437553315291882373142),(1329,126458199416918),(1330,9445818460257039810735),(1331,136903761068118),(1332,1873567271356948535),(1333,136353871880305),(1334,1040432131049070728),(1335,1153061704621752480),(1336,1711436585058967637),(1337,1153054008375877792),(1338,8892344075504450142361),(1339,7343049350197241128486661276581930),(1340,15503769711),(1341,242664660703714292890232872985),(1342,208915598762044),(1343,1724210337328127398455371941068804),(1344,117571246064808974679588868),(1345,11437260581316170539030),(1346,1535796199658586172),(1347,1085498367919530153),(1348,1720444884026662999),(1349,127006882062499),(1350,1071983718196240547),(1351,12544200349672563974164),(1352,1720444884228071518),(1353,122060287959247),(1354,1711436585126027349),(1355,12544200349672563974212),(1356,103366625961301253300871193),(1357,1711436584052023349),(1358,15705358435),(1359,188574767890526),(1360,7969961814378463568008),(1361,3137847),(1362,93090424309049696622772249),(1363,963877533245440151),(1364,123709890928812),(1365,11363464597822077575204),(1366,123709823819924),(1367,29622150964808873643917362),(1368,119861331796058),(1369,954871434978828435),(1370,1076460377775333538),(1371,94905288791508336031121434),(1372,819742003801809045),(1373,9445881516149381128361),(1374,12282224793),(1375,1121510669713703080),(1376,12544222869869724082244),(1377,103366241001625),(1378,103915929772194),(1379,1720444882482815007),(1380,127006345191593),(1381,981901272838471763),(1382,132506654990502),(1383,131955623256148),(1384,1720444883825385566),(1385,972891881876037785),(1386,7822104082230603603991),(1387,1711436585126076507),(1388,15973802055),(1389,15503056967),(1390,761196308224721044),(1391,21103076649220553042591711637287256068),(1392,17181909145),(1393,12550856870),(1394,1711436585461702716),(1395,12617996334815991488582),(1396,12618144953603694714950),(1397,13691756731),(1398,103366241099939),(1399,1720444883153903647),(1400,131956832108628),(1401,1711436584051974173),(1402,1711436584387518493),(1403,8892398125847408255189),(1404,77380144799411771899748512),(1405,1720444884026318895),(1406,127008492937366),(1407,1040455223410819268),(1408,14130642861308324216864),(1409,972891882010255513),(1410,1153054011597381808),(1411,1153054010724966576),(1412,1153024870512304281),(1413,16644882473),(1414,12544200349672429731917),(1415,127006345191599),(1416,13691756725),(1417,38387010757986372278476850),(1418,29622150964808873845243954),(1419,130857387352222),(1420,1878069771338784859),(1421,38365611197765780921311502653806152128594427559940),(1422,15121652085187000624538223610226065412),(1423,37726237701609613682603340368872850858710633857028),(1424,995412076083191954),(1425,118210252169369),(1426,9371986444118308610261),(1427,8264992624868060283032),(1428,999917878961954969),(1429,999917329071923353),(1430,14351949740946371952644),(1431,1148550412171010206),(1432,31057991499217333532818073915550196949525066727428),(1433,69823657405488098287272086),(1434,1896069325031907378),(1435,12617996333166656921622),(1436,1148550411634589886),(1437,115465402853035462873514063),(1438,954877483836555400),(1439,254426609642326730393683722865885989214686525366779908),(1440,1085498917339250839),(1441,16644915299),(1442,13825990839),(1443,15503646889),(1444,1040449724778561682),(1445,127008022667414),(1446,127008022913177),(1447,139654083887145),(1448,1144031961552691283),(1449,121509256863925),(1450,112162334146713),(1451,8855491120847215517792),(1452,112713230999688),(1453,1153022121733382304),(1454,1135019818724311220),(1455,1008923978503487577),(1456,1117015867252531295),(1457,9371954913422955495513),(1458,9372026976514685665375),(1459,8486511197879192567903),(1460,9372081019710214209631),(1461,1117021365884412015),(1462,963886880972759098),(1463,13691691172),(1464,1080981572541087827),(1465,959378882963988629),(1466,8892402629996791333040),(1467,945862965659049165430069387326),(1468,138554573144173),(1469,1711499815500619836),(1470,12617996333166656446483),(1471,9335137999664952508589),(1472,114857251139427585899315380),(1473,14093884488297558556734),(1474,9372026982006338330733),(1475,1144028117624897718),(1476,13691691156),(1477,1135024768069632083),(1478,1117015867118518361),(1479,7822239212209657339963),(1480,1085491220020134047),(1481,131953609990198),(1482,103366241132713),(1483,945858734049547451274579796062),(1486,1153054011597389997)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474191,get4 s2474191 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474191 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf25ccc4e71299 0x9cc4824b9b814a 0x2e8617288e4973f 0x2e8e49984e7123d) (w 0x242a5d2c8591125 0x9cc5574ba19742 0xb541218212974f 0x122c461421385b2)) (q (w 0xb625d4c93b1256 0x8cc1834bab84e6 0xf401f82b4975b 0x2ec60648462975f) (w 0x1a8a5d9ca91122d 0x2d444974b97972e 0x5ee0bd84ce96a3 0x5ea5b0cb6112e5))) (q (q (w 0x139c485417b82fe 0x244a5dac91b1222 0x2a401e491396ce 0x245c27988ee96cf) (w 0x20c45d98914976f 0x1f8c32782b49063 0x2ee63cc8a969767 0x25425cccb9912bd)) (q (w 0x24f25ddc96d09ce 0x2e644924ba39746 0x2ef627389269733 0x24a25dfc2f31041) (w 0x14c3564bbb9776 0x2f064ac851080a7 0x258e31e86bb12c5 0x198a5e1c9590d45)))) (q (q (q (w 0x1512206c40d0832 0x16244b34bc589ce 0x2f261308348978f 0x23da5decbbd129d) (w 0x23725e5c8fd09ce 0x53c14d4bcd8b86 0xf424141338266 0x2af45d9414f8082)) (q (w 0x145603085149767 0x57a5e7c4f508c1 0x279c572415f8026 0x28e651c86a495cb) (w 0x1aaa5e8c63b0d61 0x9b41694bd38a5e 0x39401e4bd585ca 0x2f663ec880e97af))) (q (q (w 0x1025edcb450561 0xb345724bdd870a 0x12642bd42cd9016 0x1b0c34e4ae58862) (w 0x1b3c0cb8a5697bf 0x8b6116873894af 0x1f0239cc4a5179d 0x1e2421147c185da)) (q (w 0x2f862028ade979f 0x274a5f1c1970699 0x5843774be58d9e 0x17dc173869297cf) (w 0x23b4172891497d3 0xbe617c8b9491db 0x117c22b80b914fd 0x13ac2fa869094ff))))) (q (q (q (q (w 0x1b3c588834497d7 0x2fa45f04bed84d2 0xa1e143845a97c3 0x2eba5f7c72d0489) (w 0x2fba3fac0cf0fea 0x640684baf8612 0x1814181869c97df 0x9843198a4e97e3)) (q (w 0x2fce1368730949f 0xd720bcc18102f1 0x64c3b6435d895a 0x2fd6362869d069a) (w 0x24e25fbc09b0175 0x54c14d4bf98b7e 0x20c0ff415182a2 0xd745a988208107))) (q (q (w 0x6c40fb41ff892e 0x139422f41b184a6 0x125e073803c86bb 0x259a5a9c1950b01) (w 0xc9c3584bfb977a 0x98c1a14bfd8c7a 0x256c5cc8a2097ff 0x5dc0be81209443)) (q (w 0x104c1b1807a8243 0x104c1e54c01882e 0x2cd659a893a9807 0x23c24fbc4e713ed) (w 0x2e3c48542b98572 0x30160d6803e971f 0x24e449487e912a1 0x30265cd87ea980f)))) (q (q (q (w 0x25a2605ca371309 0x7da606c9590c22 0x1fe434b4c0f84aa 0x2ddc21988d89823) (w 0x24d64a68961126a 0x234a4a6c56108ad 0x170c46f4c138b86 0xfbc1f38666982b)) (q (w 0x29c0a680d0982f 0x107c3448bc2814f 0x16fc291883d113e 0x26cc3f88acf17f2) (w 0x5364d989cf13c2 0x273c4b089351225 0x1ffc3d387f9138a 0x26cc4af89251442))) (q (q (w 0x1a144d98993029a 0xde420e83a8829b 0x20f653189388fe3 0x269a0a6c9f10299) (w 0x261c47e49138d9a 0x24d625b86fc924b 0x28ca4cbc379132d 0x110454049e18a46)) (q (w 0xcf619e82069443 0x23ca531cad5123d 0x2dc449c88c116ca 0x19fc0a648f396be) (w 0x26604c8212829b 0x2a6a540c52315a1 0x211613684e7108a 0x52a02bc23b00ad)))))) (q (q (q (q (q (w 0xf441de414b82e6 0xef61908a3482e7 0x2fc21e8c6bb17f9 0x7c43f24a358d8a) (w 0x2ade1368ab68fcb 0x3032567c60516fd 0x9b43b34ad58b56 0x27f626989fc8ecf)) (q (w 0x15f22bbc577149d 0xdf4518457d89ea 0x44615d81109463 0x68236cc0250db1) (w 0xbec10d41a190b2 0xbee3258ad48437 0x2b0a264c4370991 0x1a7c5bb42ff85fe))) (q (q (w 0xb362f282cc90b3 0x1b62378c6270de1 0x63c1a546d9886e 0x2e42748458949f) (w 0x28662168a189587 0x2b5625984311605 0x1cba581c33b0ccd 0xdec5574b718fb2)) (q (w 0x2a644844b77887e 0x28dc3fe4b7f918e 0x1dfc50b86909787 0x80c12681f697e3) (w 0x9cc5894bf9840e 0x159a5fec5871627 0x10b433341898312 0x28be21a8a2e981b)))) (q (q (q (w 0x1b6a5e6cbcd12d9 0x301c4b64c1984ee 0x306e1a885a8980f 0x148c3538991151d) (w 0x1cfc088499189ce 0x9ac21a86b50f4a 0x2a3c50b89848223 0x256c4af8b990be2)) (q (w 0x256e57889930912 0x1a525ccc5610da9 0x54c0cc4097812e 0x2b4260ec34b068a) (w 0x34a2b5c56b1412 0x34e1d783ad07ca 0x1a5434985e717f5 0x308607a864e983f))) (q (q (w 0x97c611c1e50409 0x309615d8aa484bf 0x309e020803d0909 0x30725e0cbc10d21) (w 0xa4a60ec2610642 0x2e4c47f4c29816e 0x22f42df88c091ff 0x223e135888e917b)) (q (w 0x199a5c9c23903a1 0x28dc34942338466 0x10d435a4c2b8d4e 0x30be2c785d4985b) (w 0x269a0a6c68d0299 0x2bac1a346c98d92 0x16dc20b85b8934f 0x10462098410882f))))) (q (q (q (q (w 0x30c62dc89990b69 0x249a5abcb5712ad 0x95c32349278c26 0x2d24619c5b90b6a) (w 0xfc02085b8986b 0x79c12e8200986f 0x30ee1c58abe9873 0x2f662e98bd90d49)) (q (w 0x30c44ca899d0b6d 0x16243098bd8987b 0x2554244893c97b3 0x249e4938928987f) (w 0x310620a84190b69 0x936128824d0b6d 0x16d2128c56f0d45 0x2fec51743918722))) (q (q (w 0x1ad4459456f926e 0x24344858b6d11ea 0x1eb63d687ea8d6b 0x23d620883611861) (w 0x279c3d3846b109d 0x554231446b8ffe 0x310e51086ee909f 0x16d20e7c21d039d)) (q (w 0x179c4b8421d86c2 0x63c1a14c4592ca 0x25b44178966988f 0xd1c5d6834a905f) (w 0x81c11c8660975b 0x72c1034c4984ca 0x16445bb4c4b84ca 0x2dde01d83aa8b23)))) (q (q (q (w 0x1592626c38706c5 0x5ca1ebc3db07ae 0x97a1a8c3510ee6 0x2c2c46d425f808a) (w 0x1946256865087b7 0x1dce4918a8f1265 0xc1a585ca7b1185 0x2bac588823b02a6)) (q (w 0x2aba183c3450696 0x102459e4c4f8b12 0x6c1c28652967b 0xd40b288608ca7) (w 0x6b40fb41658072 0x1e4423a4c519362 0x9cc2c489f488eb 0x8d411d834898a7))) (q (q (w 0x24643b388f098ab 0x2d661c38b5898af 0x3166071818f15b9 0xe5e1cb801b01f5) (w 0x316e1f6866712f1 0x80a151c2a312f1 0xf407d81c703c2 0x317e134897898bb)) (q (w 0x24d44bc4c618ce6 0xd061348c610682 0x7dc040807d072d 0x193c1c18c5c872f) (w 0xe5c55e80e503ca 0xd0410289b1035a 0x291c3274341808a 0xe241c280eb007a))))))) (q (q (q (q (q (q (w 0xd06022834101ce 0x1dae588876b00c5 0xebc1d6819307ca 0xd0a49ac0450dfa) (w 0x1f412e8205132a 0xab40fb4a478102 0xab652382050686 0x318638584d31291)) (q (w 0x1984102825703ed 0xeac1f6897904d2 0x25e42168341038e 0x45c25b804501ca) (w 0x10b41a083aa98c7 0xf41b78979008a 0x71c08b84b718c6 0x26c40d682ad1622))) (q (q (w 0x46402282691346 0x1a521a0c4b712f2 0x204c03b4c638e16 0x16ee2dd864f01c6) (w 0xd0c35783290f85 0x291c2dd81fd069a 0xd040228a2b0232 0x24ec0a089528b77)) (q (w 0x318c3ff87a7128e 0x1a1406a86af92e2 0x121c2dd82df0602 0x12dc25084ad0966) (w 0xb7c18086ae8b77 0x35434285bb053e 0x45c25984b7090e 0x133a2ddc4a1095a)))) (q (q (q (w 0x974357864f1882 0x2d0442a46af81aa 0x79c198834b0da2 0xb7c17986af040a) (w 0x295414d835f090e 0xf462c80e50152 0x12dc1b783ed07d6 0x46425084ad0966)) (q (w 0xd042dd80451456 0x10941d540a9822e 0x7f42dc41e78716 0x1dc1a1838706bf) (w 0x291c32780e302fa 0x1145158119053e 0x1da357c1170682 0x79a409c0e316b2))) (q (q (w 0x2a61a080450152 0xd341d584270da1 0x3ec00d8a5506ee 0x292c327838b14da) (w 0xd7c14f48559622 0xe2c0548b1110aa 0x12b425984b70c9e 0x16ec08b81190942)) (q (w 0x2a602283411496 0x1fc35788131621 0x1141a08a2b0152 0x2c445ff80628153) (w 0x31c1d783ad07ca 0x63c03b86fd070e 0x28ac05480e302fa 0x283c07d40e3808a))))) (q (q (q (q (w 0xebc05e840f1426 0x38c327838b126a 0x38e05480451496 0x2c4403182630559) (w 0x273208bcb9b06de 0x291400a8c5d0712 0x308a156c01d038e 0x193c07d834184ba)) (q (w 0x45c1d68383070a 0x31c08a82ad1736 0x2a402280cb017a 0x11ec61340fb81c6) (w 0x7941cb80e7070a 0x9744d88205038e 0x2a449a80e3008a 0x45662f820481cf))) (q (q (w 0x317400c80e503ee 0x39c32783890706 0x11407d89350cee 0x25e2072c0e30152) (w 0x5f414b87050cee 0x11407180e917f2 0x394054818f0dfa 0x39c00e89dc81cf)) (q (w 0x1fc075818f0126 0x38c054804501ca 0x2a618082988127 0x10d449840e3838e) (w 0x318422c40e5886e 0x64c37e40e781ca 0xdbc1d640fb818e 0x72c13189b0822f)))) (q (q (q (w 0x45c131c06303ef 0x2f407d80e30056 0x45e0228093023e 0xc041a286c112f1) (w 0xe0c00b825d070e 0x2f4071802b031e 0x24c51f8045023e 0xab44ca89a2855b)) (q (w 0x63c1c1801704ba 0x2f4071802b147e 0xab60498045023e 0xab44d182550489) (w 0x45c1c1801704ba 0xac1808a3f031e 0x24c08f80bd01c6 0x1a142aa40e3808a))) (q (q (w 0x95624081178a9e 0xab60e38a450029 0x28fc0c78a5904a9 0xab45ee80450126) (w 0x47c05e8a59022e 0x24c51f818f008a 0xfa12ac0450842 0x26c41d781ad0706)) (q (w 0x1141348427040a 0x11408f80bd12f2 0x98a1afc6770126 0x1141c583af084a) (w 0x53a131c35f01f6 0x92a0a7c483070a 0x24721afc81d13d2 0x12242b7856b174e)))))) (q (q (q (q (q (w 0x23fc578843512b6 0x276c433883d1326 0x10b42ef8979153a 0x94c03182dd07d2) (w 0x72c14b89951332 0x92c5fc8205083a 0x9741bc81850156 0xd7c0a58017115e)) (q (w 0x53c020838706c2 0x954131818f055a 0x296407d80cb01c6 0x28fc022811f017a) (w 0x312c03140418126 0x92c1d680d307ca 0x292c00b89cc81a7 0x63c022811f0196))) (q (q (w 0x1041318093147e 0xab40a7804101a6 0x2f40c7825504c6 0x47c52c80fb147e) (w 0xfa020c093008a 0x10b44d183ab06de 0x312c031804504d2 0x12dc4bc803f808a)) (q (w 0x34e02282ad0082 0x10b433083ed0755 0x974102899912f2 0x34c05e80130ed6) (w 0x34e02084b7008a 0x38e0228c510409 0x38c14b8323188d 0x10425b8c5f1362)))) (q (q (q (w 0x1140c7811d00fa 0x64c56e40fb8126 0x316a063c093018e 0x38c1d582b10672) (w 0x1dac56e8c5f084a 0x10425b8093008a 0x31c07d80d30102 0xfc368834c8297)) (q (w 0x26c40d689e3052e 0x11462f820501c6 0x20425984b70126 0x2f406380fb01a6) (w 0x34e020814b0236 0x254c5b084e7145d 0x3ee49d892b12e2 0x278c35d8abb01c5))) (q (q (w 0xe744bc826901f6 0x121c04980d306f2 0x128425684b3096e 0xcec4d840d38082) (w 0x3ee0498add053e 0xac407182570545 0x10425b8335067e 0x24c56e80c70ed6)) (q (w 0x34c05580fb03fa 0x45406980ab0536 0x34e0228041096e 0x3ee02084b712f1) (w 0x2fd43f783e70a1d 0x12cc134867f0eda 0xc040638041095a 0xd8c05e802a822b))))) (q (q (q (q (w 0xe841ce84090536 0x3ea08dc3010966 0xeaa069c0d3022a 0x2f4015838706de) (w 0x10408a811b14aa 0x18c06980451456 0x34a015c0c703ee 0x7dc031804516b2)) (q (w 0x10425b87dd018e 0x3ee06980451456 0x12b4250863f10ad 0x10425984b70056) (w 0x316400981e706ca 0x18c52580fb017a 0x11406980c703ee 0x3ec05e8c590f86))) (q (q (w 0xae06980451496 0x79c31b83ed0cc1 0xe1c6024041885a 0x63c08e80bd007e) (w 0x27444d880410fc6 0x7dc031802b04d2 0x31c0698a4b1456 0x742015c0450126)) (q (w 0x9a44e889b103c6 0x16d201fc0450056 0x3122020c3ab0cb2 0x2acc02085b3073a) (w 0x5f4256811d008e 0x8dc5ff834d0242 0x1f8c0c7803f00ba 0xac13489d11362)))) (q (q (q (w 0xe0201fc0451496 0x2cdc2378713000e 0x1e36f877d086a 0x26ea020c4110795) (w 0x134c496404786f2 0x24e385894912aa 0x62205ec15b1255 0x12340a040c789b2)) (q (w 0x2e5403140d381be 0xf5409e822a81f7 0x299208ac6910d2a 0x394565411b849a) (w 0x474072891e823b 0x4765a8868501cb 0x48649984351245 0x241a0a0c689183d))) (q (q (w 0x2943d6414b9796 0x26f4157414f8fd6 0x1a1447d415b83de 0x62629185191212) (w 0x64e44886851155 0x7461dc86210ba5 0x2d2c50780eb1681 0x8de55a85b883ef)) (q (w 0x53a125c6d90d45 0x93615782b103de 0x3104618817f0901 0x11ec0bf8c3084a7) (w 0x24bc273897484ab 0x5fc4d280f884c7 0xab622a82908547 0x21ca19cc4ab138d)))))))) (q (q (q (q (q (q (q (w 0x4c00a89b3186e 0x145c3fe4013802e 0x1bb42958a9e802b 0xcee1348608802f) (w 0x159a009c01302bd 0xbac349415f8ea6 0x17c456b435f8bde 0xe061f6846086c3)) (q (w 0x228a132c2650ccd 0x1a9a1cbc87f15c2 0x27d21d0c6a30492 0x6b40f943ad886e) (w 0xf2e31a8a0e83e7 0xac21f3c0cd00c5 0x19e43e1832f01de 0x894514432f865a))) (q (q (w 0x1a5c0d4835907aa 0x1ffc16a82d30986 0xbc20d4c75f0f5e 0x2602112c38d0c8a) (w 0x2522178c3f517a6 0x10c42c043598a56 0x18e431b801287ab 0x24ac26e894687d3)) (q (w 0x103e0f4861c8813 0x1972208c2190c39 0x177a22ac5fb085e 0x19841ef868b0822) (w 0xf7e31780610bf6 0x2f0a208cb871879 0x4a23dc6910a56 0x3ea03cc07b00f2)))) (q (q (q (w 0x3ee429807b9622 0x3ec1f683e31899 0x1de03b80788907 0x2d1456440798906) (w 0xcf619e86728907 0x119a2a7cc4d00ed 0x9a41004555818a 0x181c2ee85b68ad7)) (q (w 0x78c0e381b30ad6 0xfb41f7855500f2 0x184c4b5407981f6 0xa640e3854e8367) (w 0xfbc2aa80790602 0x1e607d83ed07c6 0x344305815113a5 0x1e4180867d0536))) (q (q (w 0x208c2db43e38d32 0x153e1a6834703fa 0x191a208c1770821 0x9740fe85b7082e) (w 0x1a042a78411068a 0x17fc3b689d70cf6 0x295414c80c1014a 0x306180869907c6)) (q (w 0x25cc49d8017128d 0x16d46008c3283fb 0xac060425d9692 0xc7e18f80128183) (w 0xf8e30084dd1509 0x30c2208c38d1751 0x8e40e644179882 0x2ea4129847c8a9f))))) (q (q (q (q (w 0x22fa129c4870822 0x118a208c8c70c26 0x11f2066c0cd0a0a 0x14e4282c48104aa) (w 0xe4e1c9855588fa 0x4a2b7c3710751 0x2d4a2d9c329064e 0x16f456b45bb8d9e)) (q (w 0x5440cc45dd89ae 0x17be50b860082a3 0x9ac61245ff952a 0x30e06180768c17) (w 0x4a310c51d0a89 0x18642c6454b8a96 0x9cc3a8885e8c8b 0x16f62de86908c9f))) (q (q (w 0x18ce31886330025 0x4a23ac4750ee1 0x1d8a32cc41502fe 0x150400946798f26) (w 0xc241268b8e8d33 0x1a6629f86988d5f 0x37c15e86bf1531 0x1b46363869c8d7f)) (q (w 0x1e4c3ed46d98602 0x8de11b85b48e27 0x1b623b5c50317bd 0xbfc133876d0f72) (w 0x65c3628301069a 0x1eb61308b5a85ff 0xcce34e83330819 0x1f9a181c30314e5)))) (q (q (q (w 0x1ee23eec4b3032e 0xc9c1a543038606 0x153c436432784c2 0x15cc2b889630546) (w 0x1eb40f5853b0aea 0xa8e19289e307a2 0x225432d85010b01 0x6440d6834b16de)) (q (w 0x2ce431d899903ea 0xabc15186990d62 0x1ec430642a3864a 0x307229dc3ef0472) (w 0x1b3c1a6457380fa 0x141232dc1970aeb 0x127c1c6855b0832 0x156e1868b828a0b))) (q (q (w 0xd2201ec0ef0079 0x1cf455540ef8652 0x1fbe55c84648fc7 0x130a283c5070e59) (w 0x9b43b8481390ee 0x208e1dc898c903b 0x158242ac1e31355 0x1c6a42bc7fb086e)) (q (w 0x1f447a471b861a 0x104e20986471806 0x876209821d0081 0xd341a281770aa1) (w 0x1840e58b6e8827 0x20bc30989668aa3 0x202c4f387d516f6 0x1fa44ba46479062)))))) (q (q (q (q (q (w 0x1fa64978957127e 0x24b446283531279 0x13443b98b7b0ace 0xfc43cd89e700ea) (w 0xecc406880b1022 0x301c30386471062 0xc3448643b396f2 0x1dcc51c852311f2)) (q (w 0xfc420d84d10c1e 0x4c3ff83c10f36 0x145c5b481830d26 0x273c1d287e90766) (w 0xcdc19f839f074e 0x18c366833d1872 0x275c05580a702ae 0xa64436829d05be))) (q (q (w 0x181c5bc86850d1a 0x121c339867f1366 0xcf62a8814d0cee 0x24345d186130dd5) (w 0x244219fc8f9126e 0xcfc2918b57124a 0x2da434987f9138a 0x2e2c53d893c867f)) (q (w 0x2f1c4628907074b 0x1e9c4f386b516f6 0xe9e418880d1016 0x2de41d3833f16c9) (w 0x25d41318c52867f 0x255c48e811d1212 0xcfe5bc833f12d2 0xb7c19b8ac9139e)))) (q (q (q (w 0x19cc33b84870d1a 0x19fc342814d1366 0x249c4c28b56874f 0x2034418898716d2) (w 0x2a3c49b43b38ffe 0x261c0eb892717f6 0x14841a841d7861a 0x10d40148815116a)) (q (w 0xb342d4820f0242 0x1624309831517b2 0x2de43488ba3177a 0x202c3ea89e7061a) (w 0xe965b483a48243 0x75c0908bc7118a 0x1f243cd87a711e6 0x1a3425d89cf0766))) (q (q (w 0x26cc5bc85ab0d0a 0x25433b84870cfe 0x275c055833d036a 0x5341d3829b014a) (w 0x23e40c48a04812b 0x240447e8613139e 0x19fc483814b1206 0x273c48641219366)) (q (w 0x2ed43098a050a46 0x245448889171236 0x1a3433f8121012a 0xa6c05289d71366) (w 0x24fa04ac14d074e 0x162413989cf13ee 0x255c48e890912ea 0x275c04a892f12d2))))) (q (q (q (q (w 0x1a341d3829b014a 0x19fc4d98b790d0a 0x25633986cd029a 0x29634283c50439) (w 0xb7c03f8c35067d 0x745a3829b0266 0x26cc342868d0cfe 0x27c40a68677090e)) (q (w 0x1da090c0a7012a 0x29c090813392f6 0x3440994121812a 0x1a1410e80a500be) (w 0xcfa052c14d1366 0x2e2416f83eb04ba 0x4cc00e8b470536 0x1a3409084cf1642))) (q (q (w 0x26cc4f88677090e 0x29433f8685029a 0x28ac03b401d812a 0x3104619839f070e) (w 0x26cc33b8095003a 0x2e6200ec14d0d0a 0x24444718bb516da 0x27dc47340959166)) (q (w 0x2e8404a82e511d2 0x238419f8b790b12 0x241a04ac8ed16be 0x2f1c48d88c5074a) (w 0x273c5af833f012a 0x1a14346867f168e 0x19cc366801d029a 0x283a00eca2d1366)))) (q (q (q (w 0x123423540958a0a 0x23f40c488f8814b 0x4864f9801c81a3 0x57a099c9c90efd) (w 0x1ef40a18ac70742 0x1e643cd89c51196 0x18820a5c5230f2e 0x1a144a2415f89ae)) (q (w 0x11a42ac851916ca 0x55411a80628313 0x5561f78347068a 0x1f0a0ebc4991485) (w 0x30aa10ec0130c7e 0x2464482830d05ca 0x9764b888f112e6 0x255a19ec4e70da9))) (q (q (w 0x1afc462426384c6 0x246c483893d11ba 0x28b4460433f92ea 0x22dc05b85fe874b) (w 0x3e21d3c8e71262 0x6407b40f98032 0x6600c813481ef 0x1da00dc01b0269)) (q (w 0x2fc03b41318262 0x3ce0798076817f 0x1da097c12f00ed 0x163c0e84077818a) (w 0x4d6139881a818b 0x39a0e8c5bf083d 0x57c4a940e78892 0x251c6198c4102d6))))))) (q (q (q (q (q (q (w 0x17944b986130d1a 0x25ac4b8868b12ca 0x1a1c3408979071a 0x7c3da43b39232) (w 0x7e4b5891912f2 0x1bcc13b81a70db5 0x138411187330776 0x162418a899f09c6)) (q (w 0x7c48285450d26 0x203440589e70faa 0x24ec21e805b0a56 0x251c30985e50766) (w 0x1a344b8897312ca 0x246434086870d16 0x210443a896b1146 0x10f413984a2803f))) (q (q (w 0x310a02dca91101a 0xba4399820f07a6 0x1a4c2c48315133e 0x25c42f28545076a) (w 0x9cc02d89470cfe 0x7c42088751146 0x1f544f3880d0c26 0x16e4b58a911016)) (q (w 0x25ac4bc8b470f69 0x30ca02dc05b120a 0x25e4535889d1882 0x296439241a792d6) (w 0x133c07d83a302f6 0xdc4020857d071e 0x13d44bc87b506ea 0x12944a3855d0e72)))) (q (q (q (w 0x16c28b8b610a56 0x25ac2e381a71276 0x10634f801f058a 0x216c1ba84a508c1) (w 0x97423d80fb09a2 0x1ed42f88b47120a 0x7c162896b12f2 0x14ac33e89710d3e)) (q (w 0x1044b28689128e 0x283c0bf864080b7 0x24ec4bc89b9113a 0x106020896500b6) (w 0x16e1c684990aa9 0x40c4ea80bd0acd 0x121c4618517082e 0x3542408b4b090a))) (q (q (w 0x20443a6807514c2 0xc344c389b5101a 0x24140e9895304e6 0x25f44d5805b0c1e) (w 0x25c205ec38d141e 0x25944f3867d152a 0x6342c485991016 0xb34352417b9076)) (q (w 0x25944b886130b12 0x5ec4a386890cfe 0x5ee21a8273061a 0x5ec0d3cb471209) (w 0x25e43da80bd1276 0x7c4b580411256 0x2d1c4ff89048083 0x251c49d843d0812))))) (q (q (q (q (w 0x11841ba80fa817b 0x216c3ff84a51702 0x9cc4fa873309a2 0x25942f2801f058a) (w 0x25ac33d89710d06 0x69c3428947087a 0x25e43da8589017a 0x25942f28685003e)) (q (w 0x25cc33d89710d06 0x2f649d896b0082 0x147c0bdc05b12a5 0x25cc3428947017a) (w 0x5220d3c9790082 0x2c429886010ac6 0x208c36b87b705d2 0x82c10689810dea))) (q (q (w 0x2c626083b90776 0x208c18c82e91755 0xeec1db89890772 0x97615b832e8293) (w 0x52616c82e70291 0x97448282730616 0x130405889890612 0x21d445183bb076e)) (q (w 0x259434289471082 0x25cc33d89710d06 0x14a058c51708d2 0x175c2ec86170c2a) (w 0xd9c1bc835a80a7 0x1b5c4c5847d0b2a 0x97659f8981090e 0x83412e851b02f5)))) (q (q (q (w 0x4a409280530416 0x21d445180b10992 0x1a0c4b285e51082 0x10dc4b5867b12e2) (w 0x1f644b98685128e 0x13040a440538a2e 0x83c2ea85d90c2e 0x69c02982790b2e)) (q (w 0x210443a88a312f2 0x24ac05e8947003e 0x1f643ff879b100a 0x1fe43b7875b1002) (w 0x179434284090d22 0x19ec4b8868312ca 0x14e4b5804112e6 0x2c7c3078a6b0b69))) (q (q (w 0x210449584370b2e 0x2682058c8a310ea 0x2c436d86ad0c2e 0x1f644b589710bca) (w 0x228c43a884107c2 0xeec2628129024e 0x10dc3b784c30772 0x30ba058c9651256)) (q (w 0xf84058895d0c22 0x1fe43ec876f00a6 0x102421b86911002 0x210443a88a31256) (w 0x17943428947003e 0x19ec4b8868312ca 0x2f44b5804112e6 0x25e411287b4803f)))))) (q (q (q (q (q (w 0x1044b980bd003e 0x58c0c5401f92d6 0x14e0f7803c8083 0x5e41a482590025) (w 0x1eac2dd81950832 0x199c2fc86050eda 0x2c613484310676 0x2c9a05ec3250689)) (q (w 0x278c05e89ed02ea 0x52613486bb064a 0xd820bdc1970695 0x62e28c84dd01fe) (w 0x243a0d3c9f11221 0x15642698bb50cfe 0x242a0d3c449034e 0x3e20d3c1a713e6))) (q (q (w 0x5f615782b302fa 0x2784486422583de 0x244433b848f093e 0x1ffc51688b31216) (w 0x27bc348880300ea 0x26fc48d81a71366 0x27c44ed891d13e6 0x99c62a8666834f)) (q (w 0x65c36789ec84bb 0x29d44b18698856f 0x3be0c880ee859b 0x1972185c6bd14dd) (w 0x1a643584315884e 0x6541338062865f 0x1b3c5888347068a 0x31144d98b7886b7)))) (q (q (q (w 0xe3e4d98c4486cf 0x2f5a1d1c52f11a1 0x275a1c8c1ef0722 0xfa433043b381da) (w 0x11f40758416876b 0x71c2b543d38902 0xfa4501801287d7 0x107e1948b388813)) (q (w 0x1b3c1f484af0811 0x11ae1338aa88813 0x11ee09a8aa31475 0x123e32f8b050c91) (w 0x4a251c63714a5 0x28ba257c5390a7a 0x109c00944c189ba 0x107e2a0841e8993))) (q (q (w 0x1b3c282c4310cb9 0x9a421886668a43 0xabc0c88b2e8a5f 0xc941de830b065e) (w 0x138c579430b84d2 0x150655488188a63 0x152a297c6cf0a5d 0x1084009454b8a92)) (q (w 0x97c550818f1652 0x1942210c4a1008a 0x47a2a8c38506e2 0x1a3c1c74555817e) (w 0x14f4435438f9012 0x158e1c2856e8abb 0x10f42ee85cf13e9 0x2bbc378456b89ae))))) (q (q (q (q (w 0x6da2b7c7ff101a 0x6de5db81a709e6 0x101a279c1910025 0xf9423044078962) (w 0xf960318aa90af6 0x25141d287fb11dd 0x2ec0028098874b 0x266172888e800b)) (q (w 0x261217dc2fb12c1 0x159c32683530ffe 0x26122bec523037e 0x15f43de89e716f2) (w 0x12ac49b892717f6 0x184c4df8967093e 0x104433b84870ab2 0x27c44a744118d3e))) (q (q (w 0x19dc25b86130822 0x23ac36689508823 0x2de4339892706f2 0x10444f989390d1e) (w 0x127c4ac860f0b6a 0x26fc4b645598cee 0x283a208c4110ab2 0x276c4b7457d8c1e)) (q (w 0x276c17d45958822 0x11ba17dc5950822 0x9dc13a87a7102a 0x2b5c2b585dd0ffe) (w 0x276c4ba45978a32 0x2ee43d245998822 0x26fc2cc45cf8abe 0x175e4ed88de8b33)))) (q (q (q (w 0xabc15880530025 0x30ec1c38b45161e 0x170c2eb4053957e 0x2d5a2cac4110b2a) (w 0x4844a545d793b6 0x27cc08e8b630b2e 0x25a42eb89cf0b56 0x284c4848b85108e)) (q (w 0x183c17d85990b2a 0x24fa17dc9db0822 0xbec4e7841113b6 0x3644c142fb93e2) (w 0x62c4ab40d981ba 0x12c44978975118e 0x27cc4df8a2d090e 0x252c4b7893f0cee))) (q (q (w 0x25bc60a89cf0242 0x165e055829a8b2b 0x19d22ccc0f91811 0x6b42558299066e) (w 0x175e159872b0122 0xc8c2eb8aa70b31 0x175e048814e8b33 0x179646f89b3169d)) (q (w 0x157a2fcc18b1295 0x12241b285650fe2 0x28dc54a45ff9582 0x24c5e089e48c0f) (w 0x18460a6886716f2 0x219c04985451799 0x15162f28b790822 0x2332309c6a30bc9))))))))) (q (q (q (q (q (q (q (q (w 0xb2460985c31322 0x2eec14d89a10156 0x1a4416f8bfb1746 0x279c5bc8411183e) (w 0x202c5e686158faa 0x2d7c2f284110c26 0x2cf428a84ce8c2f 0xacc1c5829911ae)) (q (w 0x53c5a28337014e 0x344112824d0fd6 0x2da430a880b130e 0x1a340d386170a2e) (w 0x19cc01d8b5f0a8a 0x10444df8611145a 0x1a2443344118bca 0x23e22a2c6130a2b))) (q (q (w 0x69c357830d145e 0x219c049868b0d4e 0x14c3f586890156 0xde41cd839d0122) (w 0x151430785b50b6e 0x121c4df89cf0bca 0x247a029c677096e 0x219c049846f08b2)) (q (w 0x1fac34480ab01ca 0x16d42db83790122 0x12dc24389cf137e 0xd8449040918cee) (w 0x1e6c22c8773125a 0x39440589e7101a 0x94419f439b8126 0x2ac14d82df05e6)))) (q (q (q (w 0x1e9c2f288f30736 0x94604980e5101a 0x942126cb450499 0x94633b84870d12) (w 0x234c45d82bd0269 0x1a440d38ba30a46 0x219c06885f10d1a 0x934479825116d2)) (q (w 0x279c048860f0c7e 0x202c3cd874d0f4e 0x26fc2f28053101a 0x19dc25b89cf0822) (w 0x20343458b9680a7 0x179447f8a990f4e 0xac2048c867107a 0x2442cc82af0bae))) (q (q (w 0x14c0a688bd01ca 0x104433b8487096e 0x16744054053939e 0x17c44a186908123) (w 0x27c402940d18b7e 0x9365878bb280a7 0x22744dc817f01ed 0xdc4042846481ef)) (q (w 0xd2c02b824e810b 0x98436781970cb6 0x9463428864849f 0x2644408b471109) (w 0x266224814d057e 0x26419fc91310fd 0x266172826d051e 0x228c04c80b7067d))))) (q (q (q (q (w 0x139c26e88931122 0x2664f38a9b0e7e 0x227c19fc9e70fed 0x26444488a30672) (w 0x1a3c0498a9a8133 0x5021cdc9e713e2 0x279c4f882e50d1e 0x1ac09641418736)) (q (w 0x270c34489448737 0xb943fb8b7b12a2 0x5021cec9b313ce 0x5061ce86cd1382) (w 0x279c4258683071d 0x207c0cf8ab6873b 0x18ec5d94411897e 0x119619283d10d62))) (q (q (w 0x151643a88411305 0x16661a28b5d060d 0x209a110c22117a9 0x212c3ae826d0822) (w 0x10464f382e50d2a 0x2f5450f839b0141 0x2cc3d4812d02d2 0x212c3ae826d08a2)) (q (w 0x279c3e082e50d2a 0xcfc0a0896a8143 0x84c26e80a08167 0x1c84386873b000a) (w 0x58439386dd0dee 0x9404c875d04da 0x1a540a3884b07ba 0xb9414989e705ca)))) (q (q (q (w 0x212c1c785c70e7e 0x2f9a002c26d13ce 0x1405688750b16 0x940a080990f52) (w 0x1a540a3884b07ba 0x9b4172829313ce 0x58436e40058e7e 0x212c1ee80990e1a)) (q (w 0x2864f382e50d2a 0xe6e25f8689128d 0xdf440687cf0b61 0x19a41fb84471116) (w 0x7f21bec6290dde 0xdf425d885b105a 0x2b7c00481a30c52 0xe6c16a8ab70426))) (q (q (w 0x103c37b895d0e76 0x24ac48288db02c2 0x40415f887512e6 0x28405d82bb0216) (w 0x171c00284510136 0x50404c875d071e 0x2ac0128aab073a 0x134442583dd0166)) (q (w 0xa4c4f38695028e 0x1639f826d05ca 0x19945838057005d 0x14ba004c429160a) (w 0x961348b450b32 0x260cb80090cb5 0x178432e8631071d 0x10a436789e71096)))))) (q (q (q (q (q (w 0x236c2f0852e805f 0x13440558aac8137 0x2dc495809b0d2e 0x50439f88c3051e) (w 0x26e4f382e504da 0x26a012c6cf0049 0x236c01289050576 0xbc347827d058a)) (q (w 0x140e081411186 0x29f41cd8212804b 0x167c3d48c450376 0x254c57a86f70e76) (w 0x9c04c875d04da 0x1a541ee80050452 0x1a3c012884b05ca 0x5044b589e70282))) (q (q (w 0x5a41104025867e 0x84c051812d00d6 0x1c843ae826d14fa 0x9c37b873b0dba) (w 0xb9434a83dd0132 0x144f3884b0452 0x65c1848bac805f 0x4fc4a982d50d9e)) (q (w 0x9f4162813709da 0x1d74172868f04da 0x1ae0a0833f12d6 0xa3c3d4845117ed) (w 0xc340e0859f0582 0x1c3407e873f04da 0x9403586dd0eae 0x1a541ee82290132)))) (q (q (q (w 0x9c4f3884b05ca 0xbc3d4409b800a 0x21d4136859f0822 0x9c04c86f30282) (w 0x1a541ee80050452 0x67c4f3884b05ca 0x1a54035809b17aa 0x143ae89e705ca)) (q (w 0x12943f34005804a 0xadc0048b44804b 0xe7400289728013 0x5342fc40278282) (w 0x2dfa017c93f125e 0x1e9c0178b470a2a 0x16542f886910ffe 0x47449f895712de))) (q (q (w 0x26fc1318975118e 0x127c24389b30bca 0x27c433b84ab096e 0x18c55489f8805f) (w 0x2661fc856680d7 0x26e4a48ae91279 0x221a050c5c3113d 0x26cc05040a38d16)) (q (w 0x127c44640a19146 0x224c4558ba50a46 0xdc423040b3890e 0x1a640cb87ac8177) (w 0x22085c2a308ca 0x120a004c2690d9e 0x2b34241411d8c6e 0x148c0c9413783d2))))) (q (q (q (q (w 0x180c396413f8a32 0x268a058c52f0162 0x15c2c0414184d2 0x18ec009819101de) (w 0x1a6419d852f04d2 0x17ca077c4311576 0x10a400941478a02 0x10a4583857a833f)) (q (w 0x22ac4ed88a28347 0x4fc5808a1083fb 0x228a109c0890116 0x19dc4514221937e) (w 0x2ba2114c8a3093e 0x27c4451426395b2 0x226c18680a28547 0x27145648a91110a))) (q (q (w 0x4fc10987bb0612 0x227c15188930166 0x223433b89b3090e 0x28444088a30452) (w 0x227a051c1fd0d3e 0x1c3c45140b38b7e 0x228c35b839683fb 0x2294023855e8427)) (q (w 0x1e6c3d384b7008a 0x22c24489fd0f7e 0x88445380a11102 0x84c455852b1112) (w 0x21fc0fe814d1122 0x8a444688a30146 0x224c36480b2808f 0x20dc451887f008e)))) (q (q (q (w 0x1a4024804d0146 0x11e03280670096 0x28605989ad1145 0x39c16f85971105) (w 0x27cc44486950ff6 0x1efc3de879b13ce 0x4fc26b8569091a 0x22c25d82a31126)) (q (w 0x8a444688a30112 0x2260238221114e 0x2a2430c8339113d 0x12345d287bb138a) (w 0x13441b8893027e 0x19c02580690092 0x11c114888d00ca 0x224448814d0326))) (q (q (w 0x282023c8a30146 0x22440a68047094e 0x228c05188370112 0x134032806700d2) (w 0x10a023c04b0092 0x8e02380230272 0x1302021c4ef1619 0x1d0461440498a56)) (q (w 0x12e54d82e50ffe 0x3062026c3591279 0x101c434406584ea 0x19e2958519005e) (w 0x2c8a034c54917a1 0x94443e4089864a 0x19e23888d900ce 0x23ac544864d037d))))))) (q (q (q (q (q (q (w 0x1b04438887909ce 0x1e9c40687bb0d96 0x148c01c84890abe 0x27cc42e89cf10c2) (w 0x276c434887d0ce6 0x244c426408b93e2 0x1e8c42e81650916 0xc44e788610116)) (q (w 0x10d424480668063 0xc443489f310ba 0x273c430808b0f46 0xf4a018c0350072) (w 0x2c5a01ac38d0942 0xcea01ccabd07d2 0x5e42c14067823a 0xc601888748117))) (q (q (w 0x10c453a824f095d 0x28e35d83268143 0x65c25080a10fcd 0x25745fe89048143) (w 0x2462059c9731232 0x14ac35f40e7973e 0x2ab209cc43d023b 0x2dda09fcaa907ce)) (q (w 0x1b8429241658966 0x11c1f041938746 0x11c37741bf8062 0x84e023898a83fb) (w 0x152110c0470de5 0x11c37b4055808e 0x94602386dc8453 0x1c6018804700e1)))) (q (q (q (w 0xa8e01880470dbd 0xade02380310df5 0xb0601880470d59 0xc9e01880471301) (w 0x1b6a19cc0310da5 0x11c58e433f8062 0xc458d43598062 0xc436b437d808e)) (q (w 0x2e018800a872f 0x1d4a0d0c0310341 0xc456f439b8062 0x11c1fa439d808e) (w 0xc459843d38062 0xc459643dd808e 0xc402381b887c3 0xc4023802c8373))) (q (q (w 0xf9e018881e805b 0xfd60188047163d 0x8aa0eec04703b9 0x11c0e8422b808e) (w 0xc402382a683a3 0xfde018858a854f 0xfe601880471451 0x101e023803114fd)) (q (w 0xc6602380310631 0x2f82177c04705dd 0x2882207c0470062 0x11c08844118062) (w 0x45602381148223 0x111e018804710a1 0x1e0188047000d 0x92e01880470495))))) (q (q (q (q (w 0x6a601880470351 0xbc6023803105e1 0xc5a0a5c0310295 0x208a18bc031008e) (w 0x15ba228c0470062 0x362238c031008e 0x151206cc031008e 0xc40324047808e)) (q (w 0x19615b81fc8063 0x452241c33903f9 0x203426284c30ffa 0x4aa08ac7af0ffe) (w 0x1d42ff412b82ba 0x236c15c890482bb 0xf9c26c82208573 0x1142245c4cb098e))) (q (q (w 0x1a144a3448d88f2 0x254c49d8b610a32 0x12ae0738730894f 0x12fe35d83250d61) (w 0x2592277ca7d12e1 0xe3c34841b38366 0x6ce17d81b28a4b 0x30434e850b01f5)) (q (w 0x99c20945458602 0x15263b6869d0a1a 0x24e22afc20f07f1 0x1dc23141898312) (w 0x158e24985628adf 0xd0a2c1c68b034d 0x5d4158458b82ea 0x83410584508b2b)))) (q (q (q (w 0x26e431b82548b2f 0x1b4212aca0f113a 0x13fc06345998e5a 0x1f408b40c788f2) (w 0x26fc4a444ff8102 0x17c407f86908b3b 0x219c4d9894501ff 0x24c425889411436)) (q (w 0x16744ed8677093e 0x12c451688b88963 0x167655886768963 0x24a258c4b11242) (w 0x26fc2ce84b113e2 0x167602981b68963 0x167e01786cb142a 0x5763cd87a702b9))) (q (q (w 0x10961ba84250761 0x80e10182310409 0x80c0f08bd70aa9 0x1094031840b06e2) (w 0x3a451f4203808a 0x80c1a0801281d3 0x213c37e4203808a 0x109c1d740c98192)) (q (w 0xd0601f82058716 0x105a1b8cbb100c5 0xe2e44e838d0a8e 0x2fe05f8497023d) (w 0x12c2194c329149d 0x148c28c802f0d0a 0x109634f85148817 0x10962128683005d)))))) (q (q (q (q (q (w 0x102e609840b119d 0xc9a0c4c18912a1 0x48420545158e6e 0x10940c4869f10ce) (w 0x4864d989db005e 0x2f3a0c4c1ad03e9 0x720faca01056e 0x574408401d8d12)) (q (w 0xda4125415d901a 0x1e644068a9708b2 0x1a8a125c7a50f4e 0x231453c84b702ba) (w 0x92c04d8c2d06f2 0x16fc4af8b47120e 0x27c44aa8093187e 0x24b4258804d179a))) (q (q (w 0x24f44f98b8b12da 0x1672026c9db12ea 0x25d400ec68d003a 0x273c4f9804d13b6) (w 0x82c241404d9366 0x1ff2049c3bb076e 0x7204dc51d099a 0x26cc342802f0892)) (q (w 0x4843598c2c82bb 0xcdc564440b9176 0x1dcc055829b0fd6 0x89434887ff0f36) (w 0x102c47e84870ce6 0x19dc24f8a67096e 0x17c4224815d0e16 0x23a219bc9b312a2)))) (q (q (q (w 0x12dc45d833717e2 0x574385867714ce 0x26cc4a885f10892 0x23ca0aec9b31326) (w 0x202c3d389e706c2 0x23e219bc449101a 0x20e43fe89030316 0x1a2c017851d034e)) (q (w 0x2d7c19b86a30ab2 0x12c428e89b3139e 0x28b40ae802f0892 0xcde4db8c2c8317) (w 0x3fc48143618ffa 0x302a07fc4e706c2 0x24e447c87fd0be2 0x20e4139809086c3))) (q (q (w 0xd8421a80ff1162 0x4845af89b309ce 0x53434681a7012a 0xbc0ae8a2d0316) (w 0x1a2c29240ff8892 0x14920c5c7bd13ce 0x236217dc2fb0a22 0xc2415880d50496)) (q (w 0x3fc01784e710b2 0x53407284b10242 0x57441e84890892 0x122451688bd04b6) (w 0x4840ae84e7107a 0x1124029425b939e 0x96e07f825b168e 0xe9a1b0c9c50d51))))) (q (q (q (q (w 0x874307838f002e 0x17c41d3440b8f86 0x16d430780171272 0x354205803d070e) (w 0x28b400e859f0962 0x7c433b84870ce6 0x96c5a382af03de 0x3fc224802f139e)) (q (w 0x2d1c18d81b6802f 0x5c01780ff04b6 0x279c06883a4802f 0x1a3c406880b0f36) (w 0x160a00ec449029a 0x191400340d18936 0x232c1d287fb0746 0x1ffc3fc879b0f4e))) (q (q (w 0x122400e83a101a2 0x139c0de883d05f6 0x394258802f0542 0x96c00b8449029a) (w 0x3fc0ae89cf0242 0x13140b48316800f 0x1dbc35383a11116 0x1a00bc51d138a)) (q (w 0x932003c9db1366 0x27c4003401d9882 0x346303818c800f 0xdc2072c14f17b5) (w 0x140c2548147146a 0x9a45f140ff832e 0x57656787b8829b 0x10bc2148b4506b5)))) (q (q (q (w 0xedc26d84c2831b 0x6f61358702836f 0x1202085c30b0215 0xe34545839301e6) (w 0x27416e41f18932 0x96e399837c813b 0x1a540d083d90455 0x20340a185650d22)) (q (w 0x241a0a1c7bf0ffe 0x27cc47b41a1937e 0x14920d0c1a1000e 0x5dc1f4422b93ce) (w 0x9a41a289d3106a 0x9a41ef80fa85f7 0xdd4061806286e3 0xbba061c46108c6))) (q (q (w 0x63c0744145828a 0x32625680c90406 0x65c25481470019 0x2d141c0840c801b) (w 0x3a607d8269068a 0x15ba101c29708c5 0xcd406782ef86e6 0x1b3c2f9857b01d2)) (q (w 0x3a607d8501031a 0xd0c0a8817517b5 0x17d41094175968a 0xc7618e831e8687) (w 0x57434e85bb0ed9 0x2be42cc431f8d9e 0x60419843738d9e 0x60420c80128663)))))))) (q (q (q (q (q (q (q (w 0x6541a4858104b2 0x180c3b6872d0a12 0xe9632a86570d9e 0x30a1d3c0bb0add) (w 0x3d424240bb8176 0xf662b9854a8187 0x251a1efc2a7130d 0x9c419f440b8962)) (q (w 0xf5e1eb836c884b 0x4a005c00b0e45 0x84c3c544818712 0x2ee28680ba8913) (w 0xede1dd83b70905 0x2462241c02f12e5 0x1c039449b834e 0x2bc2039c681009a))) (q (q (w 0x1ca256c04d000e 0x234239407393e6 0xfbc1c0408d887a 0x11ce346840a8703) (w 0x120a258c0df0119 0x145410844b78cf6 0x20342388a888423 0x1336344840a88e3)) (q (w 0x102a16bc12705ad 0x144621b84db8cfe 0x14562ea85970ba5 0x122e24584d5098d) (w 0x145226ac6850815 0x23439980dd0fae 0x1b409640dd887a 0x127c3e584ac825b)))) (q (q (q (w 0x25624f89c7012a 0x10441b6819d0b51 0x29842f883570cd2 0x298c49484771532) (w 0x26cc3bb8b5f116a 0x2fac11081fd145a 0x279c3ae8405092a 0x202c3e4874d0f4e)) (q (w 0x4844918a3b101a 0x1cc0d3830d04e6 0x1c414891f005e 0x26fc02689f113e6) (w 0x4864f980950342 0x7a44058a23055d 0x69c4728001004e 0x25448f802f00e6))) (q (q (w 0x13400389f11246 0x2d1c0294007937e 0x12b2003c0071366 0x48400389b3137e) (w 0x1a72003c9db13e6 0x18f4009402f8826 0x14e15187de809b 0x205a039c42b0755)) (q (w 0x216c2614095800e 0x24ec21e84a712e2 0x48600386850816 0x241449d8b0b1231) (w 0x10f44fa419d800e 0x1dc43c984c48343 0x21bc21e809f16fa 0x1ef41e78564813f))))) (q (q (q (q (w 0x69e2fa8b190bba 0x7a6003802b0fe5 0x126a139c00707b5 0x1c4bc43578d16) (w 0xf3e003895c8757 0x23c21edc0071185 0x1c4954413800e 0x125600389768857)) (q (w 0x25c224fc0071275 0x1c4b544ad800e 0x152e00389048a47 0x12e22aac00712c9) (w 0x1c42044b9800e 0x15be00389528ab3 0x218a2b9c00711b5 0x1c3f94583800e))) (q (q (w 0xce00380328b2f 0x2cd22cec0071751 0x1c62b459f800e 0x16fe0038b8c8b77) (w 0x7a129c00704a5 0x1c5a1401f800e 0x2ce00380b28baf 0x39a023c007008d)) (q (w 0x1c25540e7800e 0x13be00384ee8957 0xae2253c007094d 0x1c5b542b9800e) (w 0x1ff4002880a800f 0x179624b898e800b 0x14ea267c4cf0815 0x142c01b453b8eda)))) (q (q (q (w 0x2c636380b08be3 0xc520aac05702a9 0x1ae408543158c6e 0x3be35d80ee8217) (w 0x932232c6bb08c9 0xa4223424d968a 0xc0e36383028053 0x3620a4c10b0291)) (q (w 0x5941d440d98ed2 0x6de21b81b682cb 0x20ca035c4a500d5 0x1b1419944478476) (w 0x12e136804a8667 0x103a1c5c38b1649 0x10f4125440f97d6 0x69e27581a68497))) (q (q (w 0x102a1e4c3c90815 0x150c20543c18782 0xf1e1e3840a8a87 0x102a27ac4f50815) (w 0x13e420544f789ee 0x13ee27d840a89f3 0x102a299c5330815 0x14dc20545358a6a)) (q (w 0x151e2a3840a8a6f 0x102a1e2c3c50815 0x4c420544fd89fa 0x102e25d854c8263) (w 0x6200dc4bb0035 0x12ec28740198976 0x144e25d85128a1f 0x155a2a6c4bb0aa5)))))) (q (q (q (q (q (w 0x14ac12544bb8976 0x6a633581a88497 0x4a24ec4af0939 0x154e24c84af1526) (w 0x25fc23e85390b7d 0x10f43274557890e 0x127c2a5849b0bae 0x15542f185228bf3)) (q (w 0xcbe35c832e8bc7 0x12fc35d810b07b1 0x2bc01443d98112 0x17b413c83f8815f) (w 0x173a1fcc7950f52 0x130a2e7c37b06d2 0xfe63ca83f90776 0x25322f6c5c10ae5))) (q (q (w 0x19ec1b345ff8b42 0x172c16b82a68c0f 0x49c092806485af 0x189431385c9098e) (w 0x1846340849a80cb 0x181c20585f10e59 0x102e1b3842b09b6 0x99c20681790a99)) (q (w 0x1784205869d0a1a 0x10ac26d86c50c0e 0x1fba205c3670bc6 0x9944cc83990282) (w 0x17b400983bd106a 0x996249847f08fa 0x289a1cccb450689 0xe642a5861381ce)))) (q (q (q (w 0x1624132849f087a 0x1a0424d84db0b06 0x1a742868267079e 0x14341338b050d8a) (w 0x123a132c6c50d3a 0x1434133826500fa 0x1c36285550d3a 0x157c16942658906)) (q (w 0x202c221875d05aa 0x127a16ac6ab140e 0x132a1ccc43d0be2 0x11e422885db05a2) (w 0x1ccc168c7930fae 0xc3c1888399103a 0x1cb4209826d05aa 0x102c13282df0602))) (q (q (w 0x15bc2ac85e1000e 0x120c2f585e90b12 0x136c2c185550c0e 0x178c21586810936) (w 0xc44168426586ce 0xb5440e8733061e 0x17a42ac826d0b12 0x127a168c4830bd6)) (q (w 0xb441ccc43d04aa 0x7ec0d242d18856 0x1d7c24587410df2 0xe7419382d7024e) (w 0x19426c821303fa 0x9b42f585e90b12 0x17242e586270c4a 0x4941ce41a58382))))) (q (q (q (q (w 0x15ca092c2d905a6 0x1d8c3c981a5106a 0x183c31285cb024a 0xc04209826d05a2) (w 0x15bc2ac85e105be 0x1b1424185eb0bd2 0x1a0424d84db0b06 0x19433c8124834b)) (q (w 0xb52092c6250b96 0x156409283450612 0x120c2f585e90b12 0x1a0424d84db0b06) (w 0x1a74286826709a2 0x130a092c6c50bc2 0xf9c1db899b0e26 0xadc11f81cf0336))) (q (q (w 0xe7416d8129024e 0x8840fe849b0aaa 0xb2c355419b8ab2 0x1f643c9880f098e) (w 0x66c1dc899b0fb6 0x281a0cdc49b0aaa 0x136c10782c907ce 0xee41ce86aa839f)) (q (w 0x1d743ec880b0bb6 0x16240e7819b0ec2 0x136c2c185550906 0x1a74286826709a2) (w 0xb8c110827d0d8a 0x66e2ac86810936 0x66c5d78399140d 0x160c2aa84830b12)))) (q (q (q (w 0x1b1434e850b09b6 0x49c3b282da8337 0x194153839d0f66 0x7f40cd86250b96) (w 0x17a42ac812505c6 0x136c2c184830bd6 0x134421586810936 0x181c13281a50d3a)) (q (w 0xd9c36285e10aaa 0x208401740658bc6 0x99c03281258826 0x9940d2869d0a1a) (w 0x1b142f085550c0e 0x1962f1842b06ce 0x99c032826d0249 0x9940d2869d0a1a))) (q (q (w 0x10ac36286810936 0x178c1b385550bc2 0x236424f40658c0e 0x2fbc06a8899024b) (w 0x18446b81cd0566 0x5641fc850f0f4a 0xbec2c184db09a2 0xc0414d80a90d3a)) (q (w 0x11242b785590d8a 0x39c13684130cda 0x66e2418589058a 0x49606a80ed0249) (w 0xc24157824511ad 0xfe4030880b0d56 0x136c26881590a1e 0xa6c054869d0b06))))))) (q (q (q (q (q (w 0x66c00386c50602 0x19b4073826d0826 0x155424185890ab2 0x130a0cdc2c50892) (w 0x1ebc1878311091a 0x10dc2698733140e 0x73e15f83da834b 0x1c0d2c1a509b5)) (q (w 0x120c2c4856f0ab2 0x178c30380650336 0x15542f485eb06ce 0x144458941fb8bc2) (w 0x99624185890a96 0x101c2b983b30b7d 0x13a410485a70382 0x127c0fe879b0e82))) (q (q (w 0x1aac21a83e1101a 0x11242b78559140e 0x11742d382088593 0xb2e05c879b0e82) (w 0x15bc2ac85cb0349 0x69624185eb0b12 0x266c56183fd0739 0x207450387d70dce)) (q (w 0x125421a8c4f0e66 0x16242b78559093e 0x11e2168c4490906 0x134c21b82cb0f5e) (w 0x1fec22888128597 0x134c5a683db0596 0xc3c18884db086e 0xb2e2f5856f0ab2)))) (q (q (q (w 0xf6c3fd83610f2d 0x281a16ac56f169a 0x29da16bc4830b12 0x9443c38721025a) (w 0x1f5410482db00aa 0x203440587410eba 0x10e416486ab0376 0xb2c16a82d70876)) (q (w 0x17a42c4855905a2 0x69413284830bd6 0xc9c0b382da825b 0x2b0c59b8213073a) (w 0x20743af86e70f22 0x127c24a84350e66 0x4b431286270afa 0x16242b78559034a))) (q (q (w 0x112424185eb0bd2 0x1ccc40686a6825b 0x1e4459b80d51416 0x127c24a84350ee2) (w 0x2fba0b3c4490906 0x1840e688d71132 0xbec34e81590a1e 0xc040548a5509b6)) (q (w 0x150c00941598d8a 0x5640b341a58a8e 0x7ec132812d0826 0x1940cd84490b12) (w 0x17ac1b385e30c0e 0x160c2f085550bd2 0x7dc2df406586ce 0x17041e7412d8892))))) (q (q (q (w 0x59e28b8afc82b3 0x1961b380650c21 0x126a0cdc51d0285 0xc6c38241fb8d0e) (w 0x84612182108413 0x1aa128c3651299 0x10c423181570466 0x178c36185030ed6)) (q (w 0x1942f084a506ce 0x20342e5898682af 0x120a119c4b70e66 0x49c0fe867b07be) (w 0x8cc16d82d3027a 0x1d942f585e90ab2 0x4f6399880d0cde 0x4f2119c30d096d))) (q (w 0x175c26d8233086e 0x55c215854b0aaa 0xf6a09ec0e70936 0x4f41b341578576) (w 0xe3c34084ac827b 0x13d827a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037462735388731),(1,1008898684031033397),(2,4686035996356653801525),(3,128658296529007),(4,1085491217536721049),(5,222855202075917003447540531204),(6,1085491219550085273),(7,118210252169375),(8,1387139475112747028),(9,13825851550),(10,1720497661725335607),(11,8376949634211537309488239060926518),(12,734173611150237787),(13,878288799226093659),(14,1040454122221265049),(15,240),(16,93091900048575592447320089),(17,342297763620552713),(18,1085491220020109472),(19,229256563482677),(20,3136257265096450080786),(21,12148088985),(22,2804202359321729925138),(23,77380587570810234193969304),(24,1787965339641208836),(25,7858884985885634773016),(26,15503909017),(27,120960709206221),(28,132506654793881),(29,11275534473),(30,873798943896756375),(31,1085494517615108249),(32,14094609578827983323160),(33,12544348968460132958285),(35,2877989338365145890834),(36,314474552268053333002894753812),(37,37782326446705131743641625),(38,1148550412171329694),(39,120960573808661),(41,201765618565150),(42,1842014031989407748),(43,15906611389),(44,37782510954696409776357408),(45,15503990999),(49,13691617436),(50,15705309293),(51,1085494518890291369),(52,9445881516149851152574),(53,123709353722012),(56,222656339492894),(57,1013422629389369480),(58,3514721),(59,959373385405841557),(60,1067480119575486633),(61,112162334122140),(65,6641620594089442721928),(66,7969952813777620795544),(67,12544200351321898524740),(68,140202162446489),(69,633893310161398315570353668255),(70,29622150978320222617223190),(71,17114259622),(72,115759259328498720800653362),(73,2170443155347414701820859834843140),(74,1966248),(75,37782326334113491792052244),(76,871611341558262914637894352928),(77,314466089824223030092983885856),(78,64684541958910216168997015),(79,846780609022182933502580416531),(80,132506252402841),(81,140203907211424),(82,943339629854965154045613096985),(83,116558635663509),(84,16980025508),(87,25692219515670119061856277),(88,139104395993257),(89,9371981919625543401554),(93,1139529467276132514),(94,1153061704957354160),(95,65289927318515054672027784),(96,1139541013356257449),(97,999917328065290399),(98,13355929156956256428111),(99,240188780735828500382319091737),(100,117110270664857),(102,1013428677709832349),(103,104465886945443),(104,38388006945221697059070014),(105,12618009845614806229017),(108,26297014565956549695709207),(109,93696436745360302324047897),(110,10049028142547816208181838165463562180549339717636),(112,4612100382032457539620),(113,8486322025807276744857),(114,64080669322391963481424024),(115,12483739699),(116,72846082639509206857064617),(119,140203907621033),(120,968380583385489559),(121,968380584794800279),(123,8523364153083901010072),(124,963859941059395735),(125,117111680049321),(127,1139543211977121945),(133,1148550411231617205),(134,12617969311018801291286),(136,1967626490578870466964298097958916),(138,69787045954241170062310506688334430212),(139,1008928926440472734),(141,1153054011261845679),(142,2576091351350490217369608588173337),(144,12766295455465488433226),(145,1085491218543575176),(146,103369909774515536772472917),(149,10404679761800655495186),(150,8892371098201657909333),(151,873787398823321755),(152,873801142919979098),(153,11400502216552681480217),(154,93696436884974090198638617),(155,132506654793897),(156,314464276287901625217848778777),(158,15704965229),(159,1013427027838410924),(160,132502493905049),(161,8518926508086191019344079693971460),(162,22971841336692315527487492),(163,8892344072205713907872),(164,9408924945719529644184),(165,56660919495866032511736614891655979032),(166,9445818456957162692761),(167,7822234731155253559447),(168,1008905833139126424),(170,140753394966718),(171,83566709366837),(172,1884201),(173,15503646883),(174,9335137999664214417616),(175,4686036005156035502171),(176,208915598319661),(177,210015244001311),(178,1013424278656811176),(179,127008022642783),(181,127008694321367),(182,103366625961301253300936735),(183,115463853326510728799469599),(185,1486237360290619461),(186,67707446803754949526552728),(188,1153044112771252383),(189,1153045212417097881),(190,963870936712634520),(196,1035923583082487973),(197,194076352684124),(198,1085491219281666229),(201,7748194934684762311466595880787999),(204,1008894837821505688),(205,8518926508086191010336330683416580),(206,529894558580054281769464823890),(207,1085491219281592478),(208,37782916801080430097522738),(209,77380144799410672119701680),(210,122609976328282),(211,37782510954695860020723789),(212,571695147622802069226536013820290876792836),(213,128451984121095870547787811),(215,102266259726501),(216,126456052408487),(217,131957099847791),(219,12765628835850292469837),(220,3136257270044453732370),(222,11437233557519181668374),(223,7017978670445036409790575547867140),(226,10773132750418941878306),(230,94569275629730),(231,83566709350441),(232,948300458099523997570186256388),(235,123709488226454),(238,255041340828965974745089818628),(243,1040445327134982280),(244,1008923976423252057),(245,104465886994595),(246,1071983718196175011),(248,127008694263991),(249,819750800968704165),(250,115457101750639501997621278),(251,132506655056025),(253,2089018),(254,1747438439814627332),(255,118211795656857),(257,8117540287062388154533),(258,1085494518286508168),(260,8892177423074569035936),(264,23576378033471526839533598),(265,1769956437951479812),(268,102266125508775),(269,102816619602077),(270,129208119836830),(272,1783467236833591300),(274,1040449173949014168),(276,1823999633479925764),(277,229263878889564),(278,11476992165),(283,1040440377788924066),(286,67103352950426298599358622),(288,1342104577746755623),(290,1139543209628106921),(293,103670074919330373360607317),(294,127007418933401),(295,8892344074954157187225),(296,59543212592238483861028914),(297,127007821332569),(298,132506655056085),(301,145657137991884338798340874955976585134084),(302,9445818447611448107168),(303,1085468127255666841),(305,103371939267631219202523223),(313,1884328),(323,841825826218405933860268695589),(337,224855362748446),(339,1751970081485447198),(342,762597965935537946531792830500),(347,213860246470686),(348,100067639099449),(352,217708537167902),(358,77077913394049359506178201),(359,11437553315291949621270),(375,8117540287063461896354),(376,970660447901479771122325479470),(380,102816485318825),(381,9445818463007362482345),(383,1139543211976859801),(385,1139543211977187488),(387,9445868003151207448752),(389,9445881516150522044585),(394,1153054011597578447),(395,2877975834164675854366),(396,4648930821983982436382),(398,13825990843),(399,76473450493249244576219324),(403,215509513912350),(404,1153061704151851161),(406,140203236188335),(407,9408924975959052370094),(408,9371950397177200033966),(409,76473450484240945675624639),(411,14130629346660949876761),(412,1751936541212688388),(413,132507124900009),(414,102763306790157805840408601),(415,1787965338231652356),(416,8892371093800524914824),(417,14499703851815465615364),(424,405370151186817093),(425,127242910916704578211946521),(427,1925178),(428,225330175238654026754770034692),(429,1085491218946179253),(430,102762273731957281123762196),(431,1711436585058607149),(435,16913350765),(438,1459212463857246274),(440,8892389116448324624553),(441,76473450484242045321576608),(443,116561924366530),(446,571692156758394553084842900243493201264644),(447,1468220762757849154),(448,130306625151181),(453,1144041313979261141),(455,15704498285),(456,71939609595178229095932055),(457,1040455223477985475),(459,1769950939722170372),(461,2877899259225504448536),(462,314460346836157933512206548996),(464,210015244501039),(465,115465033918149040544563231),(466,1139543212916842721),(467,990910679572979874),(469,1966310),(470,37782916801080430097506354),(474,8892393620047616409758),(475,264946674236677399775751061508),(478,12282355881),(480,113813212455002),(482,112713566543962),(483,129206509461594),(484,129206240960602),(485,140203907670231),(487,1884262),(488,140203907596463),(489,1765480878152605755),(490,9445818456959444811936),(491,871607714227388235540909826114),(492,9408924975958381224117),(493,1245208),(494,462800137686987720918924717836829974495236),(496,1751946989861617668),(497,37782916769553033279799316),(498,77379554490087315307069596),(499,1787979085415464964),(500,132507192058014),(501,1085467027341361315),(506,562164749229097570219685738814962668101636),(507,213861655527428),(509,1711436584052023325),(513,139100368937117),(514,1711436584387567645),(515,56494056020445599944195915579765571588),(516,1085497268072358046),(518,9445818463006825767088),(519,940872817863784683876055998468),(520,1751948089373245444),(521,1474612),(523,127008559906974),(527,1148550411634614431),(528,1085485719978582169),(529,1513271052884099148),(530,14647012061241271402500),(533,1736788),(537,12281438231),(547,15906283693),(554,9445818464107142848717),(562,1148550411030290585),(565,1085491220087218353),(568,8518926508086559967733601773461508),(569,1531994),(570,29621929599373639917387798),(572,104575662488404121520398365),(573,38386973832960382882734105),(576,118210856075422),(577,2080894),(580,33852911673072113168908292),(581,7017953911644213732114844082192388),(586,123159665344601),(587,968380583385440407),(589,1523770),(590,1013428125940695193),(591,1753174),(593,16175128783),(595,15034138719),(597,1860088912900014162),(598,2064508),(599,123710025162926),(600,242664660814399263680628146201),(602,1071983718196175017),(603,2072702),(604,1008925627905638552),(605,9371950409822925733979),(607,1148550412104351927),(608,309513422935809798527194284052),(612,132505178325150),(614,1925210),(615,999920077112557658),(618,2089050),(621,2072666),(631,208924121587772),(633,123708883976353),(634,123709890928730),(635,123709890863194),(636,139103322218586),(637,123709890469978),(638,121510330736730),(639,123160269340847),(642,1153054011731837153),(643,139103322218685),(648,16979238995),(649,9298154425229186924635),(650,60149798141751235799932432834730622980),(656,132507124990177),(657,1966192),(658,208922913775708),(663,132506990682281),(664,1711436583984865309),(665,123710025162842),(666,123710025097306),(667,123710024704090),(669,1085497817156591772),(672,9445818456959444754604),(673,122609976598618),(674,9445872503452903841961),(675,122609976205402),(676,633901773564544892998792741016),(677,1490998),(678,9371954918370355429467),(679,130303403532450),(680,968391030960627865),(681,123709487956126),(682,1917034),(683,7933054828628852269145),(684,5),(685,115457101728133599696740407),(686,1013428677844066463),(688,187473309876274),(689,118211795878083),(693,2535576055790125327142042586505266),(695,1835104),(697,1376296),(698,1085491217872322720),(699,8892389113150460780705),(705,16980377695),(709,855787295105867927),(710,1720444884026613847),(712,3800452665933491101746),(713,29621929590366440528429076),(714,104465886879903),(715,123159664853081),(716,1139540463198109900),(718,117661972496473),(719,1896133097444515890),(729,17114448063),(733,6862999512079604842516),(734,37782916783066031587999818),(735,123159530635353),(742,1896072073475285042),(743,31133308257342108713263171),(744,693273021504043199033845661704),(747,1917027),(750,37782916796577929981739082),(753,16108044397),(754,968382784556253337),(758,1376359),(759,14056981984153784983572),(760,139102651064525),(761,8892344074404938490016),(764,579420622779915851897711820838),(767,32946844560716642017493042),(768,12544348970109601751060),(772,132507124900016),(773,11363577185613537116185),(776,2072634),(777,3772978834840964075139390450917431),(781,77380144799410672119767247),(782,132506923622566),(793,132507192090782),(801,122060220833999),(807,29621708125842119395303462),(809,999917327863955614),(812,122608902586519),(813,1085491217872322713),(823,237501088940082),(824,1711436583985127484),(844,140202833862830),(874,102762273749971679968665625),(876,1139540463198109877),(881,3121461),(882,3481957),(883,3514709),(884,3547445),(886,12618144953603694714902),(892,127243058301481241373081635),(895,12544200349672429731907),(896,126034132481866612198375459),(900,100065961246871),(904,11363460092572981239833),(907,309512516130751096919064748057),(908,3514649),(909,38388006895682099278700597),(910,1878054926387961875),(917,1035928530884771990),(918,16980213949),(919,233103042428978),(920,227055728476210),(921,231453774987314),(922,3219749),(923,3219755),(927,3416373),(928,3449141),(930,118210050842777),(931,15503507567),(932,132506654728361),(934,3449143),(935,1720444883825385534),(936,170980635459634),(941,3383611),(947,4612172439626495467540),(949,9335137998564702724284),(950,139104396091548),(951,3383643),(952,235302065684530),(954,3219781),(957,130857387352239),(960,3219787),(962,130857387614403),(969,3514715),(970,3416411),(972,3416405),(973,3449173),(974,267424670415232505818739146772),(975,15503056935),(977,3383639),(979,3449175),(980,229254751731762),(981,1067481769648562348),(982,1153054008040349856),(984,132507057873052),(988,139103322218668),(992,1711436583582212125),(993,130857387278494),(995,3416421),(996,3449189),(999,3449191),(1001,3383659),(1002,3416427),(1004,3481963),(1006,132506252443801),(1008,9445746397715669581984),(1009,15200387365153664311332),(1010,8523364145387386757278),(1011,1085491220020134048),(1013,99517077930132),(1014,11363757331797856657449),(1018,968380585264734377),(1022,1720444882952609847),(1027,138554371817629),(1034,3763473600043745951748),(1038,1927594522087743541),(1040,117110606307481),(1042,1878054926186668085),(1045,954870333856481429),(1050,1153054011731837097),(1055,240188780772717486579110027289),(1057,125731753624171893032935449),(1058,37782547861691507384213557),(1060,242662544862056434120058617881),(1061,1711436585125765173),(1065,14295670941),(1066,127008022798499),(1067,29622261658783013325389849),(1071,11437260581316170539046),(1078,954862637811957911),(1085,132506923622615),(1093,1720444883556900943),(1095,11363577188362450542617),(1099,1720444883556614191),(1104,106390158162085375443140688),(1108,11437553315291949621286),(1110,11437247068867953737750),(1111,100617059377302),(1124,1720444883153936415),(1125,15237582610421116452943),(1130,810744701494042760),(1131,94569275646117),(1190,29622077177831479294066738),(1214,127008022913193),(1215,972895730301067417),(1218,1711436585126076501),(1226,113262516822174),(1227,118761215025221),(1228,131405465313438),(1230,131404995747998),(1231,1630371791967707210),(1235,1153033667545096352),(1236,11363757331797856657444),(1239,118211795796118),(1240,96768365985945),(1244,127008023158934),(1250,3383679),(1252,2793781),(1253,14093884491596361588791),(1257,1153054008375845024),(1260,1030031402612367521627907743794),(1263,12544200349672429494291),(1265,17114259606),(1267,3416445),(1269,102265051635863),(1270,1153054008510062752),(1274,4612172461069388365874),(1275,37782916801083178608140338),(1277,13208440772759499882534),(1282,4686036005155968368732),(1283,38387453497865138430525490),(1284,3137889),(1286,12282355862),(1288,1720444883154165822),(1290,12550856854),(1291,3121493),(1292,1153060609002676400),(1294,1720444883556876367),(1298,12765583798754507153434),(1303,28413151358217949832331284),(1304,4685936913868196036687),(1305,8539765982244929684115486726070297),(1306,139104395952301),(1308,4686036005156035461182),(1309,14093884482798926389303),(1310,1148550411634335902),(1311,972870438983245974),(1312,132506655056079),(1316,6973684508163130433672),(1318,1153054008510218409),(1320,968391031162069145),(1322,16980025492),(1323,132506252460185),(1325,1153024870512320663),(1326,122060220801174),(1327,122607828721814),(1328,11437553315291882373142),(1332,1873567271356948535),(1336,1711436585058967637),(1341,242664660703714292890232872985),(1344,14093884488297558581335),(1345,11437260581316170539030),(1347,1085498367919530153),(1350,1071983718196240547),(1351,12544200349672563974164),(1353,122060287959247),(1358,15705358435),(1361,3137847),(1362,93090424309049696622772249),(1363,963877533245440151),(1364,123709890928812),(1367,29622150964808873643917362),(1374,12282224793),(1377,102762273731957281459183645),(1378,103915929772194),(1379,1720444882482815007),(1382,132506654990502),(1384,1720444883825385566),(1385,972891881876037785),(1386,1085491218543354009),(1387,1711436585126076507),(1389,15503056967),(1393,12550856870),(1394,9445818456959444811991),(1395,12617996334815991488582),(1396,12618144953603694714950),(1397,13691756731),(1398,103366241099939),(1399,1720444883153903647),(1402,1711436584387518493),(1403,8892398125847408255189),(1405,1720444884026318895),(1406,127008492937366),(1407,1040455223410819268),(1409,9445818463005818986657),(1410,1153054011597381808),(1411,1153054010724966576),(1412,1153024870512304281),(1415,127006345191599),(1416,13691756725),(1417,4685914399168258334775),(1418,29622150964808873845243954),(1420,1878069771338784859),(1429,999917329071923353),(1433,69823657405488098287272086),(1437,115465402853035462873514063),(1442,13825990839),(1443,15503646889),(1446,127008022913177),(1450,112162334146713),(1452,127007351922824),(1454,1135019818724311220),(1459,106663500800151),(1463,13691691172),(1464,199567937781810),(1465,959378882963988629),(1466,8892402629996791333040),(1475,1144028117624897718),(1480,1085491220020134047),(1481,130304208838818),(1484,242665567545643949252132880409),(1486,1153054011597389997),(1495,1139543210567475263),(1503,117110539198617),(1506,38388006954238242833809493),(1508,9445818437715709255840),(1514,11585118262331840045098),(1517,13825925270),(1522,1085491217872265376),(1524,208915598368813),(1525,208915598680141),(1526,8892344065607100440745),(1527,954852741670437013),(1529,1860040527677186101),(1531,10182981076687983411221),(1535,855787294904623264),(1540,873797844787806359),(1542,1153054011597365424),(1543,1035932929870848162),(1544,1855551773201891388),(1547,1153054010590732464),(1549,107606351922304401801830436),(1552,968387181864665239),(1557,4686036004055584063548),(1558,12617996332616766644249),(1559,13355938164705535516714),(1578,1153051809486839968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474191 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ce21485350b01 0x198a00dc01b16cd 0xd22132c26104ae 0x23215dc5710d36) (w 0xccc24382b101aa 0x12bc00985f3093e 0xc0c3d6826d0b32 0xbfc0cb8abd0826)) (q (w 0x126c26d85170d9e 0xafc3f142c98d02 0x104c16f8bf30382 0x5742b986d90d3a) (w 0x10a4206841904d2 0xf6c340849b0d9e 0x12ec0bf82b08597 0x127c21e82cb168a))) (q (q (w 0xb2633d82c909b6 0xaec2cc842f0ccd 0xb24257832104c2 0x17841b385d70d9e) (w 0xfa215dc065027a 0x140c1b342c98322 0xb4628383668597 0xdcc169c42f1605)) (q (w 0x1b3c2f083670e5a 0x19416882bb00ca 0x13dc27d806285a3 0x99c168857485ab) (w 0xb5e03283670f72 0x14ac22c8557093d 0x2dc5f98a070f2e 0xb6621b844904da)))) (q (q (q (w 0x2fbc0c4814f0565 0x104c52a80a90396 0x2d144ce849b05b2 0x1124184831b0642) (w 0x183c0cb83db0906 0xfa41e7858f0cf6 0x9b430841898322 0xc7c0c4834485b3)) (q (w 0x142413382d70af2 0x13441b384f90f72 0x194367813d0aaa 0xd9a09ec2d10576) (w 0x194367813d0d3a 0xd9a09ec2d10bc2 0xaec03285e106e6 0x1664169869c8313))) (q (q (w 0x62436785e106ce 0x4f421582cb00ca 0x11cc24d406580ca 0x18402e8512827b) (w 0x2c3c61082b08313 0xb2e03285e28577 0x20421383b501c5 0x18dc01f42d184d2)) (q (w 0x504134825701c6 0x20d4582804c84af 0x2c22026c6bb04d2 0x128451f42d3860a) (w 0xdb42d440eb81d6 0x10fc02a82890ef2 0x5843498beb15ea 0x27dc3e389e70f52))))) (q (q (q (q (w 0x152c0ab84128513 0x235411c820682af 0x1b1416942d7808a 0x127a169c2690eda) (w 0xa2c2d441a18342 0x1e6c22b845f0cd2 0x139c4c287ff0f92 0xb5e13482d68517)) (q (w 0xb6e0ab82b9003e 0xb42181c2571069 0xcfa01fc03f00fe 0x20a168c3e70b9a) (w 0x137426640838362 0x3ae0c780ea860b 0x125c405801514b9 0x126c38d83c9004e))) (q (q (w 0x29a200ac5df0d16 0x145c5e2418f804e 0x4c42a886530856 0x57c0c7849b05ba) (w 0x2b1400a8065000e 0x1aec3628483095a 0x19840d881df181e 0x3ac2b780e31362)) (q (w 0xfc12b8141106a 0xb6c0ab854b0142 0xae400f82690826 0xf9c0ed87008143) (w 0x2bbc406880b0e66 0x84c39d8327042a 0x132098c2290442 0x13613486bb0652)))) (q (q (q (w 0x134241852b0009 0xb6c2a58413003e 0x28424f82b902ae 0x2fac44581308363) (w 0x6d410f847115ea 0x81c46a856f047e 0x1564022852f01c6 0x7c026848304d2)) (q (w 0x6c415c815705b6 0x10f4399880d0ffe 0x152c13580a1093e 0xf3a026c5ab0826) (w 0xb6c00f804d007e 0x1552026c2b902ae 0xfc1e7858f0d16 0x55c0d8849b009a))) (q (q (w 0x13615c801f05b6 0x13425686c50605 0xae400f82db02ae 0x4c626682ca809b) (w 0x7c16d852f0571 0x12b4002813c8363 0x6c425383030d8a 0x28402684d50906)) (q (w 0x55c16d8413003e 0xeb2026c2b90a96 0x2bb403b40a189ba 0xb7400c847282af) (w 0x2c42f6401985e6 0x1b0c5ce41b1879e 0x81e21887b90c0a 0x7b41d785e50075)))))) (q (q (q (q (q (w 0x18e42188785096a 0x126a0f6c38d0932 0x6fa11fc54b0c26 0xc442ea851509be) (w 0x1ccc50387d90f5e 0x171c16585590e5e 0x175215cc42b086e 0xb2c2ac85d30126)) (q (w 0x147c19340938b8e 0x5b60b8816c85b7 0xc463ee846b02f5 0xcce0cb84a9028d) (w 0x1da1b0c5c30a45 0xbbc0314367878a 0xdb612a815885df 0x159428c851d127d))) (q (q (w 0x17602e80ba86e7 0x18b205dc26f0849 0x14dc009405380a6 0xeb6299847c8733) (w 0x16a212fc25f0939 0x1f1c3cc87a9050e 0x19b437f8030850f 0xb6e28d82da8063)) (q (w 0x1c020b2c37902c9 0x17521d9c1db042a 0x10cc35543b596e2 0xeaa1dcc52b0dda) (w 0x17c407d43c98716 0x33c02e808487bf 0x11f202ec4930fea 0x12844bf40858a2e)))) (q (q (q (w 0x3ac457848087f3 0xaea075c0ed07f2 0x1441cd42bb968a 0x2cec2b2856703ea) (w 0xe6e4be83aa83eb 0xd41ed885709b5 0x152c135842b0ade 0xf242eb84130756)) (q (w 0x16c33d839b0cfa 0x424454439b8756 0x203428887328213 0x25f42a580e71396) (w 0x10ac340849b0aaa 0x175c33d85230906 0xe6a1fcc3ab0cfa 0xd221cdc3f907be))) (q (q (w 0x2c41cd4349863a 0x8c06b810e87bf 0x116c30581c30372 0x1c6437484e509d2) (w 0x1dc43378b990dce 0x2bf2087c0b704d6 0x13220bcca5b02f2 0x5e41f48665096a)) (q (w 0x1b141c68a190e5a 0x14520bcc39b04d2 0x202c3a087d50e22 0x126c18686ab101a) (w 0x175c2a583db0b06 0x104c24180650aaa 0x13426d86810ab2 0x644191834a8373))))) (q (q (q (q (w 0xf6c16c885687f3 0xf7c209842b0ade 0xb660bc867d153a 0x16941f0835d03f9) (w 0x223c1488011044e 0x9ac05b87990e7e 0xb6616c84da844f 0xd7616980eb0605)) (q (w 0xb661cd86c505b2 0x6e42ad8aa301b5 0x160c2aa804d0a96 0x104c340849b04da) (w 0x2c1c32141b987b6 0x9a40dc805d168a 0x1c1e783df0cf6 0x1b1416c867d02f2))) (q (q (w 0xe6c362835d0736 0x54202ec67b0906 0xa640e587b90056 0x100c0bb876d0d3a) (w 0x1b141808a4d13a6 0x23202ec39b00ba 0x88c108408d8a56 0xc340868011051e)) (q (w 0xed43d286e902da 0x10d43d4866f1092 0x9ac215859d016e 0x43624f83db01be) (w 0x14ac0a8c681047d 0x175c0d984db087a 0x120c02e849f0cfa 0x5de1d58b470cf6)))) (q (q (q (w 0x1b145038a19175d 0x136c295843d04d2 0x19f4003805d093e 0x180c017417982ee) (w 0x1b14180882101f6 0x9b40bc402f84d2 0x2d1c0d8802f0826 0x1a0424d867d0bae)) (q (w 0x16ac0bc402f82ee 0x8fc3cf85f882f3 0x5e41e78545009a 0xbc2a580e7061a) (w 0x136c24d843d0a56 0x17424f86c50d02 0xbe0bb867d0bae 0x9b43b684030825))) (q (q (w 0x2d14503849b160a 0x9141a683090636 0x6c42538a190e5a 0x9a436285ab0c3e) (w 0x10d40bb867d0aaa 0xf3a0bcc05d093e 0x19f42eb8179168e 0x5420bcc02f0856)) (q (w 0x16ac30f81b1094e 0x10d40bb867d0aaa 0x6ce02e849f0856 0x127c215843502a1) (w 0x4420a8c05d094e 0x3041ed841314f6 0x544307883505a6 0x1b142b784a7092a))))))) (q (q (q (q (q (q (w 0x10ac21a81770ab2 0xf3c2a5805d093e 0xbc0bc80b10366 0x12dc0bb867d0bae) (w 0x37202ec095005f 0x165c1ed8ae715b6 0xf3c24f85590072 0x1e943c985c108f2)) (q (w 0x1941368825103a 0x19f42aa802f0ae6 0x10f42b7851d00ba 0x19630884db093e) (w 0x10ac42b8b4d07b5 0x15cc136815904aa 0x136c0328611005e 0x175c25b805d0ade))) (q (q (w 0x122a032c67d0826 0xe5c1ac83b705b6 0xae2058c443088a 0x3061e780070b1e) (w 0x1b1441088530a91 0x99c46b40dd8602 0x1b1401782af068a 0x562088c0a90602)) (q (w 0x15cc0888b450946 0x19602e8065005e 0xb8c17089df0051 0x193c1be86e703aa) (w 0x14744a687710e66 0xc3413584d3086e 0x175c340849b09b6 0x15cc2ac804d0aaa)))) (q (q (q (w 0x1942a5856f005e 0x19f4241842b0826 0x3042aa41518cf6 0x170409683ce8183) (w 0x12540178573012a 0x281a0a8c42b02a2 0x17e421e81d30e8e 0x17041e78255093e)) (q (w 0x1474340849b061a 0x9ac017857309b6 0x13404a85d70a96 0x120c0a8856f00ca) (w 0x19ec33e8413005e 0xb40ea81aa82a3 0xeec0948127008e 0x11e40df84c3098a))) (q (q (w 0x189c31287af036e 0x126c11f87330e5e 0x134c21b851d01ce 0x152c2ac84db0d02) (w 0x15bc017857300ca 0x175c2aa84830856 0x127a016c67d0cf6 0x374016406586da)) (q (w 0xb6017809502a2 0xc740098191068d 0x3763ee83da812b 0x9b45f9873d154a) (w 0x81c30881298382 0x10dc0178573005a 0x54415f80dc82a3 0xbc2b9802d040e))))) (q (q (q (q (w 0x175c26d842b0826 0x2a9206ec05d0cfa 0x13c2d441338266 0x2fcc37487c50522) (w 0x192027c26d0cde 0xf6c15f804f087a 0x19f416580ff09b6 0x126c01785730382)) (q (w 0xd8401685030d02 0x19f42b984130bae 0x1caa027c02f01ba 0x20ac604815d0c6e) (w 0x29540c68b4517de 0x142417f802f0222 0xc84257831e80cb 0x3761808111031a))) (q (q (w 0x1dac51a8603027d 0x5f207fc3010a06 0x2a406e854f11ae 0xe9451a82ff005e) (w 0x127a032c0650db2 0x10dc129811d00b6 0x19421581b10a96 0x3fc24d848307b6)) (q (w 0x15cc340867b05fe 0xb402784db005e 0xf4158402d80ba 0x2d141c381ef043a) (w 0x128c2da861d0ef6 0x20544cf402f8c5e 0x28bc3e9826f04e2 0x180426e87970266)))) (q (q (q (w 0x2dc15f81c10a56 0xf5412e82d4809f 0xc8c0c8804f0a6e 0x16742d5860f07d2) (w 0x124239404f8d9e 0xfb4039849b06f2 0x99c3d5860d0252 0x10c402786650cba)) (q (w 0x167401d8573057e 0x2dc25685590d9e 0x10ac24f843507b6 0x12601685d70aaa) (w 0x60c28b84c10a6d 0x1ec401e812f0322 0x1dec32e81ef043a 0x2d141bc83870c3a))) (q (q (w 0x18bc25185b50862 0x127c05b80670092 0x104c21583db0906 0xb42ce86cf095a) (w 0x13e27880288093 0x210a02ec68b0595 0x4343d488490d42 0x167416585550bae)) (q (w 0x10ac24f843507b6 0xc14099406584d6 0xb413584ad0382 0x2a617b834880e7) (w 0x18bc039833b0ae5 0x120c24f854b00ca 0x134209842b07b6 0x1960f880498092)))))) (q (q (q (q (q (w 0x2bfc21b84dd04a1 0xe3424c8431075a 0x12425685d704d6 0x10ac032854b0826) (w 0xfb42974065805a 0x2bfc1d783770076 0x121c1c684310726 0x12443d804900ca)) (q (w 0x16e02d859c8093 0x2dc17285ef0d2d 0xf6c165849b09ba 0x1a1c02d84ad0856) (w 0x12426a84130d06 0x14cc23f4049805a 0x196022834080b7 0x1ce31782630999))) (q (q (w 0x1a6411a87ab0af5 0x10c408d86650cba 0x1ae431a86830966 0x2fcc39e87ec81bb) (w 0xc6c0aa831481ff 0x43636787dd049a 0x10d42b980ff0936 0x3fe01684ad093e)) (q (w 0x145c1b28165155d 0x1cbc3728a570b52 0x70407f854b04d6 0x10c424f84350ae6) (w 0x104c02484b300ca 0x1962eb82cb0856 0x126c1728bf31821 0x12b43ee810d09a2)))) (q (q (q (w 0x19402680ff805a 0x104c02482cb0bae 0x196215849f086a 0x133403984dd0495) (w 0x2c544cb894c821b 0x4342564111886a 0x19424f84830856 0x175c07f4065805a)) (q (w 0x3fe20980490596 0x18bc3bd8abd0f85 0x127c21a804901fe 0xab42d440ff8856) (w 0x5342b981c1021b 0x1f74268869705be 0x1f143fc873d0d9e 0x12b416585d70e62))) (q (q (w 0x43208ec02d04d6 0x43639887c50e7a 0x1fb418687410351 0x1784086835705ca) (w 0x133432e84d10a2e 0x156436787dd14ae 0x9ac218842b095a 0x15cc0e0862f0a96)) (q (w 0x127c21a8483005a 0x474317833b0856 0x19407f804d0a96 0x104c024849f086a) (w 0x37402481f70856 0x15dc25740498092 0x12642188ae50b0a 0xa542d3869680cb))))) (q (q (q (q (w 0x1e843cd86e90ffe 0x47650b840681ff 0xbb427880ff08b1 0x13c405c809681ff) (w 0x8c089412985da 0xf340c28715016e 0xc1c1a5828707b6 0x9a418d85e102f6)) (q (w 0x19b42b986cf0a5e 0x9ac2a5826d0936 0xb413782710052 0x44e1e785870856) (w 0x13c405c80ff0239 0x9bc33680510f82 0x1564256842b0226 0x1241e785c1005a))) (q (q (w 0x12cc56940518826 0xa541b280b707b6 0x1ffc3e487410b52 0x17dc17581c302c2) (w 0x161c20984ad00a2 0x10ac2e085730862 0x1460168049079e 0x16c41ed846d0ba1)) (q (w 0x1a9428b824714ae 0x8c193862b0742 0x1e5c1d180430426 0x1cc438a87a50f9a) (w 0x10d4518880d0f52 0x161c2ac849f0b3e 0x12b40948483079e 0x13445724023805a)))) (q (q (q (w 0x178405089f50a66 0x10ac25686cf0a5e 0xffc10840b9805a 0x267c617801102e2) (w 0x15543a087d9140a 0x17f43b387ff1002 0xb5405b86911472 0x178430783db09a2)) (q (w 0x14bc19d8a5715ca 0xb429984ad0d9e 0x104c01180b9086e 0x15cc24185870856) (w 0x14402483cf0b82 0x16a422786968047 0x1d0437287310ffe 0x70c14687430e7a))) (q (q (w 0x14401185f705d6 0x161c2158413095a 0x8e0168049079e 0x1e6c2d4804f08b1) (w 0xa43ce404f8f92 0x13c3ff869709e2 0xf3c2c384ad00ba 0xf8c09e404f805a)) (q (w 0x9fc24d804f0bee 0x9bc13882810506 0x10ac256866d04da 0x35423a404f805a) (w 0x97c08f8379093e 0xf6c259804515aa 0x126a028c0ab016e 0x9a41a280ff8636)))))))) (q (q (q (q (q (q (q (w 0xa4c16f82e50d9e 0x15cc02885930b4a 0x1cc439e84ad0b82 0x10ac209802d0b0e) (w 0xc840f54051809a 0xe141c480f30026 0x12642ae83ad00b6 0x14421a8437093e)) (q (w 0x104c011804d009e 0x8e02483cf0856 0x1802027c26d03f5 0x135421b84ad0ac2) (w 0xec2028c02d009e 0x12cc2b9804504a2 0x14405b83db0b82 0x10dc21883cf0b0e))) (q (q (w 0x13c25684d509ba 0x10ac2098023005a 0x68c4cc40238092 0x9a4157815507f2) (w 0x1b3c18d852f0676 0x9b424d848700a3 0x15cc209826b0a96 0x1241e780230b82)) (q (w 0x3ce16b852e80b7 0x7944cc84af1525 0xcec36783f90402 0x161c05c411384d2) (w 0x1a5a05cc5c10ae6 0x4f208ec28f0dc6 0x112c08e811f85ca 0xf6c05b80b9086e)))) (q (q (q (w 0x14bc07985e10b3a 0x8c2158413095a 0x1241e785c10ae6 0x152a02dc05b005a) (w 0x9b4135849b0e8a 0x1eac0d18b448173 0x2e4c11c8633019e 0x9a42ce811307f2)) (q (w 0x121c079852f0676 0x1b3c02d804d0046 0x1272011c04904e6 0x12636781970f5a) (w 0x16e2df84210929 0x133424f824b00e5 0x10404c407390f6 0x1b5456187290f1a))) (q (q (w 0x27d2020c66d0176 0x139c020829108a6 0x1d42d4836906d6 0x1f243cd8741138a) (w 0x14943ff87f91006 0x192c03982cb0bae 0x12b42b784e70ab2 0x1060e0802d0906)) (q (w 0xfe5a382d7007d 0x139c253883f093d 0x33e01684ad0ade 0x1d043e880110671) (w 0x1ffc2e2843b0872 0xb2c2eb852513ea 0xf6c05b80cf10f6 0x2d1c2a5826b007e))))) (q (q (q (q (w 0x156432580410ae6 0x12b42b784e70826 0x15ca020c02d0b56 0x1ffc01f87410fda) (w 0xb9438b869707b6 0x1a0c34382cb0936 0x139c209804109aa 0x10601684ad0ade)) (q (w 0xa843cb801708e5 0x11410f88d4819f 0x115c56183db0052 0x9c424d80cf067a) (w 0x104c336826d04de 0xb413484ad09ce 0x215c08f80968053 0x12b42b784e7016e))) (q (q (w 0x17fc4fb40cf805a 0xf6c075849f086a 0x161c2738029019e 0xf3c24185c10ae6) (w 0x12b4209856f0082 0x272400840cf805a 0xa94189804707ba 0x202c06d8b3b03ba)) (q (w 0xbac113874b0f7a 0x43c04b843b0872 0x15bc2738559016e 0x9ac09484830b0e) (w 0x15b205bc02d095a 0x3840c2849b0316 0x6d4562841d17fe 0x198446a81df181e)))) (q (q (q (w 0x1140a080e31362 0x2dc1ed825705ae 0x15cc13480cf0a96 0x15bc27384130b82) (w 0xb402083cf095a 0x1ffc044859e816f 0xb9438b869707b6 0x135425686870936)) (q (w 0xb4341804f0596 0x15cc16b8302819f 0x33c5cc83db0b82 0x135435d8437009e) (w 0x1041e78587016e 0x12b42b784e70826 0xc24d4041805a 0x16fc02d80b78e8a))) (q (q (w 0x1d0414840cf892a 0x149408687ff089a 0x77c0da80150596 0x38c4d886610106) (w 0x95c16b80450282 0x152c2e0857304d2 0x4b41e78587019e 0x12b42b784e70906)) (q (w 0x1042df84950172 0xb420980230856 0x12ac1728c10802b 0x10dc16585d70936) (w 0x135434186870112 0x1042df8495002a 0x8c2b784e70826 0x5601684ad0856)))))) (q (q (q (q (q (w 0x1ffc50a87a70249 0x1cc00185250936 0xafc1ed8b4d092a 0x139c2098b470ae6) (w 0x120c256842b0ade 0xb400a804d0046 0xe840c983168007 0x74451888450d4e)) (q (w 0x1564253849f086a 0x161c256856f09ce 0x12c18b4041805a 0x149c2ea85a50486) (w 0x281451c87d90a52 0x1494003828b1002 0x12b427382cb0aaa 0xb41e785870906))) (q (q (w 0x1ce1bf85b08097 0xa442b84cd0095 0x104c1ed82bf0ae6 0x161c241804d0542) (w 0x3ac05b4029879e 0x104c06780410052 0x134150856f0856 0xf3c0118483002a)) (q (w 0x92418c40038006 0x13142008bd5024e 0x129c09081bf07ea 0x1dbc19e83db0112) (w 0x1ffc3fc879b0eb6 0x175c24d82e50d2e 0x1a1c21b82cb0aaa 0xc34f84d50d06)))) (q (q (q (w 0x15bc27384130ab2 0xa84256842b0046 0x7c0168015009a 0x182413080128007) (w 0x2e4401d83e9040a 0x2a200ac4a50fba 0xcea011c429032a 0xfa2012c0250592)) (q (w 0x21541c989b901e2 0x2e7455440298676 0x10636780150862 0x2a1a014c4a50051) (w 0x12e2f0838f0c5e 0x232c1d183a100a5 0x271421e852b0b1a 0x134401240538f46))) (q (q (w 0xa1420887a88107 0x92054c1bb0b36 0x842012c00309ea 0x1aec41a40b78376) (w 0x28f419740b98c6a 0x33e218811b083e 0x19941f481910115 0x104554823b046a)) (q (w 0x562528431002a 0x9a43328749033d 0x1032020c635083e 0x2aa45a285fd04ce) (w 0x22e52b87dd0622 0x129419d8b910c65 0x19457b852e81b7 0x77c05f40658d9e))))) (q (q (q (q (w 0x5042a8804501c6 0xe143fa404581d6 0x131a042c31b010a 0x2fe22184d7077e) (w 0xf9c39d81bb0765 0x9ac2c382210452 0x124c134804481c3 0x12f405d87a8808b)) (q (w 0x174c27082210776 0x1f54298852506be 0x11fa05dc38f13ce 0x36a071c2dd0e12) (w 0x25a075c52f15ee 0xb9413684ed016a 0x3c62fb8342812f 0x2bbc0b480bf002d))) (q (q (w 0x1540788787064e 0x1dbc2fa85f709ae 0x5e28e89c50d4e 0x12b205fc02d0c19) (w 0xb4403410d805a 0x46e0168b5c821f 0x13ba08ec02d060d 0xb40c4411f805a)) (q (w 0xe7444b8326805b 0x202c078888b1192 0x17d42fb8027012e 0x4960b185688243) (w 0x222c1d08489064e 0x492093c7bf101a 0x122400b83270f76 0x17d42fb888b0742)))) (q (q (q (w 0x5e078851d09ae 0x1b40c384890ad1 0x6f4104854a80db 0x22842b48185020a) (w 0x14740368489064e 0x1564325810d09ae 0x28541de8c2080db 0x9ac0708732820b)) (q (w 0xfcc03781050a96 0x202c408807500da 0xb7c093874d002e 0x192c57a869501e2) (w 0x126c2fa85f70b0e 0x43426b85590242 0x8400b406d8a3a 0x1ffc3fc8741138a))) (q (q (w 0x168c09084cd00da 0x15cc325810d0ab2 0x152a00bc5c70b82 0x1a9c00283090fea) (w 0x8608680271016 0x1b63fa86431689 0x1d2c0c785af1151 0xd3c036406f804e)) (q (w 0x11a4224800b034a 0x110c1d080468017 0x8040f2800b0a3a 0x6d40dd806f0a96) (w 0x23243a087331352 0x2b440587ff1116 0x16ec13680271096 0x104c08685590936))))))) (q (q (q (q (q (q (w 0x17042b982690b0e 0x109c2b1400b87b6 0x852036c1050fea 0x6ec37c828d0446) (w 0xc9c06b82d10e6e 0x9ac0b782a90582 0x1a9c184806d0a96 0x16bc3a5880b0e82)) (q (w 0x2c643ff86290c56 0x133428e8ad702be 0x171c00b800b058a 0x161c209810d0ab2) (w 0x5e1ed85c10ae6 0x21419383130a95 0x222c568874f0a52 0xff41aa837e80db))) (q (q (w 0x30bc4cf824113f6 0x203440587cf0faa 0x84c39d877d00da 0x2fac57a822900aa) (w 0x11a4086855902c2 0x70c05b406d858a 0x1d3c1a885290b52 0x30bc4cf888b15a2)) (q (w 0x1fe43e487d9138a 0xb1403687ff1002 0x1554003800b02be 0x124c02280170596) (w 0x16ac2c385c10ae6 0x15bc209810d0892 0x2bec15b400b8906 0x9541e74017854e)))) (q (q (q (w 0xc1e480030016 0x1b656b84728017 0x140008b470a95 0x62418413021a) (w 0x1d0406c81bb1351 0x165c3ff84770b22 0x32420785ad07b6 0x222c35383a10d46)) (q (w 0x1bc3d2880b0a96 0x4342ac826d004e 0x127c25384830ade 0x161ab85c10ae6) (w 0x15405487791835 0x47c0b0899f03fa 0x13b43e489e70faa 0x2814406880b09d6))) (q (q (w 0xb2c2aa80071502 0x11241e78587000a 0x120c2b7810d0ab2 0x1b2002c49f094e) (w 0x15bc000849b00ba 0x2892036c4a7021a 0xc5c0b4847309ae 0x126c24f810d0542)) (q (w 0x2fdc12080a4810b 0x5cc17582ed0bb2 0x6ec00885a9051a 0x1c1c3c3873b067e) (w 0xa8c038843f0882 0x1ccc2b580170582 0x2142a5826b158e 0x1f243a087d90ede))))) (q (q (q (q (w 0x1b43ff88010ff2 0x1a9c1d086a30c4a 0x175c2aa85590892 0x424d805d0d16) (w 0x129c24f8413000a 0x4342b784830016 0x2c6423940118006 0x126c02e80111016)) (q (w 0x43400180050002 0x2c253856f0826 0x2c43118092800b 0x26a404b81c30376) (w 0x1a1c022849b07b6 0x11142b7810d0ab2 0xf3c062843d093e 0x1a0c16584d50aaa))) (q (q (w 0x1d041e785c10ae6 0xb2c209804f13ea 0x15bc08684d70d06 0x1dbc24f825509aa) (w 0x20043fc843d0fb2 0x13c29289f50ffe 0xc34182cb0bae 0x1426a84d70826)) (q (w 0x1600f856f021a 0x20d433280230f61 0x2e31786cf04d2 0xd141fc80f91589) (w 0x2d140bd8201056a 0x94002401184d2 0x18c10b80e28047 0x644217801315d6)))) (q (q (q (w 0x186c2bf857b032a 0x31542b880e2804b 0x12022c22f05ea 0xa027c0030052) (w 0xfc1ed40298052 0x104c013874b026a 0xccc4d3403f821a 0x15ea02ec31b032e)) (q (w 0x1a9428b830902aa 0xcec297860f0d46 0x434013880b0d9e 0x1294028406d8862) (w 0x104c036849b00a3 0x12942e085730906 0x1b60028003079e 0x19406d84d10341))) (q (q (w 0x14bc2f0810d08e6 0x94022854080e3 0x163428b8309093e 0x2ec40586a30e9e) (w 0x183c038855508e6 0x1b3c19d852f01e6 0x17042b985870ab2 0x9ac0028003094a)) (q (w 0x1b42a5806f0936 0x4342098483079e 0x464cc8010804b 0x127a022c6cf0029) (w 0x2d1c2a5803f009e 0x8c04181a0807f 0x126c00580290bae 0x2d1c2a5826b007e)))))) (q (q (q (q (q (w 0x43400180450096 0x9424180050826 0x8e35c830a8017 0x15cc00580ef0009) (w 0x10402240258b82 0x1ae40018025079e 0xd2a002c00b000a 0x2e3678233168a)) (q (w 0x1b3c218853d0fc1 0xcac00740258322 0x65c0518698801f 0x16cc5e4402988ca) (w 0xb3402b853f0d32 0x10c425987dd14ae 0x153201fc1970d76 0x2d143fa404181ea))) (q (q (w 0x2832025c3850712 0x13e59581a501da 0x10540278a5f0a99 0x13e0768b2b14a2) (w 0x124c23e83bd0349 0xafc2b9804d0096 0x15e209800507b6 0x863fa802101fd)) (q (w 0x26bc23e84270081 0x8402584930ac6 0xafc2b980570a3a 0x134001804f07b6) (w 0x15bc2418413000a 0xfb411c80be8043 0x14bc02581130752 0xc248843100ca)))) (q (q (q (w 0x104c1ed82bf0ae6 0x84002804d0092 0x13406485ec8043 0x1061e78003000a) (w 0x16a414980b501e1 0x1ccc22083970376 0x1ffc1eb87c90e82 0x28741e9840f0eea)) (q (w 0x16443de880b0d4e 0x161c136802705ca 0xa2413f811e809f 0xb2c540880b13ce) (w 0x13c24d868b0aaa 0x161c2248559021a 0x104c00283cf0006 0x129c02083db0b2e))) (q (q (w 0x84241856f093e 0x13e367808a8083 0xc2428b80070d55 0x1b3c1888a57009e) (w 0x17424d80271016 0x434002804d0006 0x10436784830826 0x9a41fc8010804f)) (q (w 0x4600286cf009a 0x10f4295830904b5 0x68c26884f502aa 0x126c13682e50022) (w 0x14bc25280510aaa 0x43402680eb0676 0x15cc134849f0ab2 0x141ed86cf057e))))) (q (q (q (q (w 0x120c2c380030826 0x1040138021079e 0xca420681168023 0x9a435d808908ca) (w 0x842ca81988043 0xd2c08d8153023a 0x17042b98269017a 0x1a1c35d8325079e)) (q (w 0x9e002804d0022 0x8c01481cf0ae5 0x442098005009a 0x18dc1c84011804e) (w 0x126c1268ae3142a 0xa8400180330002 0x104c15f83db0ade 0x440268b470ae6))) (q (q (w 0x1192000c483000a 0xf6c0008325003a 0x2d1c2b98413057e 0x6002804d0022) (w 0x19c36780150005 0x1402680110002 0xe06a81668003 0x2b5c34884dd1245)) (q (w 0x6000801e800b 0x135c0cd401184fa 0x3ec27e8036803b 0x266410040238002) (w 0x80c0c8861b16ea 0x27b421785010702 0x9a42488bed149a 0x2aa417740278002)))) (q (q (q (w 0xa600081cb038e 0xe041f28265095d 0x334157835b00c2 0xce000818d0922) (w 0xf9428081c916dd 0xc8429c861b047a 0x3342ae8033168a 0xce36780010922)) (q (w 0x198a01bc3c70835 0xfe42f0838f0c66 0x106000818d0d9e 0x961de80250aa5) (w 0x4433881450c01 0x13e27883fa809b 0xe9a028c4a501d1 0x7202bc001094a))) (q (q (w 0xd9c233401d8022 0x8cc5a2405d87e2 0x17c0ca84fb06b6 0xe0202fc0010d9e) (w 0x27b401080fb0232 0xc9408586bb0292 0x3032010c00113c6 0xba434b40658702)) (q (w 0x3d4034899880cf 0xc9404789e307b2 0x2034c0010d76 0x8c40ba406d83fe) (w 0x2d1c14c84a3039a 0x1be000803902b6 0x53c57e854317b5 0x21ec4be838f000a))))))))) (q (q (q (q (q (q (q (w 0x16000815b0072 0x2d1c01d820501c9 0xe400284b902b6 0x196420b40058002) (w 0x278c25f832d02fe 0x1e429740718c6a 0x12ba00ac001002a 0x2f92041c16b03da)) (q (w 0xf52042c33b0592 0x22636781910a6e 0x18c00983ed03cd 0x1824087826104ce) (w 0x12ea031c3e90812 0x203ec08100fa 0xc8c3f240819042 0x22e15982b1090a))) (q (q (w 0x24e00080790171 0xaea033c4e300cd 0x2d6403b40979482 0x89401d87eb1622) (w 0x401c825500de 0x56367801480df 0x28e1c685470185 0x2f6a01bc631006d)) (q (w 0xac00040a59842 0x2d142c580128057 0xef41b1838317b6 0xdd42338157078a) (w 0x2a600080fb09fa 0x78403b83c506c5 0xa5c5248201073e 0xdd423384610152)))) (q (q (q (w 0x407d84fd04d2 0x2a610c820080ef 0xac203dc07b0001 0x29c4f5829b066a) (w 0x2c03d83c1099e 0x2e000805f04d2 0x26540c8814701f5 0xa40138201170e)) (q (w 0x9a43678491019a 0x14400040278002 0x2e1c12c84f28053 0x45888bed17ca) (w 0x15ec03e864880a3 0x3ac0288c170346 0x1b3c218833b094a 0x14d41cc405f84d2))) (q (q (w 0x2c44133865a80f7 0x1ec2c084f705aa 0x63436781970f5a 0xdd45b9407d8002) (w 0x129402b846108c6 0x22a02bc00109ea 0xe5429c8a8d029e 0xcc4be82bb0c6e)) (q (w 0x48a024c0010092 0xd6c01e836f070e 0x18c03f832317b6 0x89401d8001005e) (w 0x40f183ea807b 0x57c27e805c80ff 0x10b41ba86610c1e 0xdc41c780fb0002))))) (q (q (q (q (w 0x403f826900f2 0x1fe07d800080bb 0x2045c2fd0001 0xa7400040a785e6) (w 0x2c614d8000815b 0x71205ac29f0001 0x4416140b78022 0x2ee06580008173)) (q (w 0x205ec21b0001 0x2d5400040bf90da 0x3165df80008187 0x2064cc090001) (w 0x53c00040cb888e 0x35617c8000819b 0x203cc0790001 0xd6c00040d98292))) (q (q (w 0x386085800081b7 0x452071c2990001 0x3400040e58022 0x460088142801b) (w 0x2074c3a70001 0xf6400040eb83d2 0x6c00c800081db 0x2854007822d05ba)) (q (w 0x29c05e80e30636 0xf3c03b85ec8003 0x74c3be8072801f 0x1fd415782a3069e) (w 0x14a4184830f0f9e 0x14945028a390ffe 0xdc2aa82cb000e 0x69405283f3084e)))) (q (q (q (w 0x120c234804b077a 0x4342b783cf0b0e 0xd4c16380588033 0x74400887330d4e) (w 0x6424f84a7086a 0x120c015805b07b6 0x10ac27383cf0b0e 0x126c2ac810d0ade)) (q (w 0x3e1e785ed001e 0x22a453080df0171 0x8a419c875903b6 0x2fac5f4840503fa) (w 0x202c220874d13ce 0x28ec2c880b3101a 0x8c24f80eb094e 0x15bc24183cf03f2))) (q (q (w 0x3c073854b0936 0xf3c2f6810d0ab2 0x13c5f481fc8033 0x4345f5810d0ab2) (w 0x117c1b580988037 0x22a453081010206 0x200c3cd874d00ea 0xadc3c7801b0ffe)) (q (w 0x1a9431585af0546 0x139c18688c91116 0x42404c4023821a 0xf843c7845f03b6) (w 0x2fa400d80550b42 0x1d4027898517d6 0x1e6c3a6873313ce 0x8c406880b1022)))))) (q (q (q (q (q (w 0x161c01583db0b7e 0x15642b7842b09ce 0x39c00c85ed021a 0x192c24d800f0a96) (w 0x3e23983cf0906 0x32c16a401980ae 0x2c009401b8a5e 0x9a41fc807d00f6)) (q (w 0x17b400d83bd0d9e 0x2e00c800f079e 0xcec57284f700a1 0x2c00785330d9e) (w 0x2dc0b985a8801f 0x14b417887350f02 0x1f14105820f041a 0x12ac1da8a070ba6))) (q (q (w 0x167c21a87d7101a 0xb2c003800f093e 0x161c0fc84cd0aaa 0x39c00c842b079e) (w 0x126c005854b061a 0x11cc1e785ed0906 0x177c0d780a88017 0xef405286310786)) (q (w 0x1fc2fd806104d2 0x28445048372801f 0xe5c3c483d30846 0x27c13c837b0672) (w 0x28c43d3873315ce 0x127c075843d003a 0x15bc28e84d70b0e 0x4e08685590906)))) (q (q (q (w 0x120c2aa80071409 0xf340094019821a 0x126c325800f00fe 0x40c083809a801f) (w 0x76c42f82ab0172 0x3c40fe87550672 0x2c645f5840517d2 0x2034405874d13ce)) (q (w 0xc343fe84450886 0x3c2a580e70166 0x147400c83cf03f2 0x2c2b784d70906) (w 0x17b408685590936 0xfcc1df400f879e 0x17dc3c180a50bba 0xda4057833f077a))) (q (q (w 0x1804043827b04f2 0x1e6c3998013018e 0xac00e81a707b6 0x135c2c3864b00b6) (w 0x15bc21584370a3a 0x17b42ac810d0906 0x3c21584370166 0x642e383cf0936)) (q (w 0x15bc26b84830a3a 0x72007c10d0016 0x3a009c0d30f4e 0x135c28e80190d16) (w 0x43400584830ade 0x17b40198026801f 0x17a00cc00f079e 0x2c00c800f0052))))) (q (q (q (q (w 0x183c19d401984e6 0x6e21b8587047e 0x14bc57283ef00a1 0x9400d85170676) (w 0x7621586cf0906 0x1a5c03382e70441 0x1e5c3fc833f0086 0x3041fa827b04f2)) (q (w 0x183c31985cf0aaa 0xfe4004833b0b3a 0x127c295801b0082 0x161c2418269003a) (w 0x126c00786cf079e 0x64215843709ba 0x17b42ac810d0016 0x3540354009879e))) (q (q (w 0x2b9429d80be8033 0x14e4367852f03ae 0x14ac19b86aa8037 0x64215801b093e) (w 0xc2418d831d0a96 0x2934003819507b6 0x120c3458be5029a 0x242f680a70d9e)) (q (w 0x1e1e7800b001e 0x17b4134806500fd 0x1c35d83cf0926 0x24050842a8013) (w 0x1354343806901ce 0x1a0c2aa858f0596 0x2608683cf000e 0x84075802b0339)))) (q (q (q (w 0x1a0c2aa858f0d0e 0x135424f843d079e 0x17b400484a7000e 0x3640ce400b879e) (w 0x15542c786870056 0x1254253849f087a 0x2434183cf0016 0xf3c2f6800709aa)) (q (w 0x39c3a888ac8017 0xaf4343854b0936 0xf6c2b980df03b2 0x3842a5803f01de) (w 0x2424f843d0016 0x1a0c2aa858f09aa 0xf42003c3cf000e 0xe4003400989fe))) (q (q (w 0x3e16f80b08017 0x129c61582df0101 0xc34006813100da 0x152c062849b0906) (w 0x1a5200cc10d0016 0x1ff440589e7001e 0x120c00c84d70a3a 0x126c006856f0176)) (q (w 0x434005854b018a 0x16dc0f980ac801f 0x18d4049806d0012 0x1c006800b001e) (w 0x17424140098176 0x2e08680070ade 0x36005806f000d 0x3a44ec84d10455))))))) (q (q (q (q (q (q (w 0x4342a5849301ee 0xc340738007099a 0x15cc2a582bd0936 0x2c4a007c00907b6) (w 0x7f411083e707ee 0x2fa420281d501ae 0x279c1528a8317d6 0x1ff4406880b0e9a)) (q (w 0x156415e830d0a3a 0x11ec24f4019821a 0x39c15e8019001e 0x241ed800d0a96) (w 0x15cc2b7849b0906 0x10bc028400b8016 0x1e43678a870cce 0x2c0038269026e))) (q (q (w 0x2c0228006801b 0x404e400b801a 0x28540718473045a 0x2409b80a70636) (w 0x1a000c00b000e 0x11cc005400d8716 0x3424f85970026 0x15bc241800907b6)) (q (w 0x4342ac80010a96 0x1c03c82fa8003 0x1c36780a7008a 0x322000c0010016) (w 0x23c0bf81ef154e 0x36425f80ed13c6 0x400480070c6a 0x129c2cb84b08017)))) (q (q (q (w 0x9542a583db093e 0x39c34185d709aa 0x2c00380010d0e 0x600380150012) (w 0x2b342a180cd1665 0x44be82bb0146 0x26003815b0072 0x2424f84a71465)) (q (w 0x200c1ed85bf00ea 0x1c00280390ffe 0x4215856f09ce 0x2d1c01e4005821a) (w 0x1c002804900fa 0x39c0488a3a800b 0x10d4273854b0936 0x6b411b4009821a))) (q (q (w 0x2405380b50b72 0x2a3c23780ab06f2 0x10d4008814b0f4e 0xd424f84a7092a) (w 0x152c24180fd0056 0x10ac2b784e709aa 0x156408680070002 0x192c0fc85c48017)) (q (w 0x2cec00b87d10b56 0x2c2df880300ea 0x27142a58aef0aaa 0x1c43d85250ff2) (w 0x4215856f09ce 0x43426a80050906 0x1ff400182ce801b 0x15cc15e813d000e))))) (q (q (q (q (w 0x1fe43a689c5001a 0x120c43d85250ffe 0x15bc27384d50a96 0xf6c00380010856) (w 0xe08680050016 0x129c61687a70021 0xf6c2df8003093e 0x142a584830016)) (q (w 0x10ac2b784e709aa 0xe08685590002 0x2e0018083000d 0x295c3ee824f00f5) (w 0x222006c0030862 0x14bc04583e90f56 0x1c26680850676 0xc3442440038006))) (q (q (w 0xaf4239849b01ce 0x13342eb80030ae6 0x142a584d50906 0x10ac005849f086a) (w 0xe00683db0002 0x16003802f0595 0xee2005c097000d 0x2c24f8ae915b6)) (q (w 0x1e9c003803904a6 0x1a443fc89c50ffe 0x434000842b09ba 0x2c03884828017) (w 0x160028003000e 0x14c16287f90099 0x21ec24f84950012 0x15bc28e80e50f36)))) (q (q (q (w 0x10dc00385ab0c96 0x4215800309ba 0x17d42fb85e70a96 0x1416586830906) (w 0x1784290810d0ab2 0x2600382cb0c5e 0x27141dd8aef008d 0x9d42de86270c4a)) (q (w 0x14740af87f904ee 0x175c2418a710142 0x1c43d83cb0aaa 0x10ac00184dd086e) (w 0x24002854b0002 0x1c041810d0ade 0x1ef440581f48017 0x2c640b68313185a))) (q (q (w 0x192c24180d10496 0x10ac00184dd086e 0x1424f80090a96 0x424a84a70ade) (w 0x282006c10d0016 0x1a0c34385d701ce 0x42158003001a 0x2608680050012)) (q (w 0x1a2c22a833101b5 0x295c36780050c5e 0x65c3f3824f01ba 0x94c0048431090e) (w 0x8fa006c001000e 0x6043078347014e 0x175c3d584090a0a 0xb428b8483001a)))))) (q (q (q (w 0x65c3f38a5701ba 0x10dc003848704a6 0x14000842b0006 0x30a006c0090d9e) (w 0x18bc28285fd08aa 0xd5a007c6cf000e 0x15cc00783db0272 0x142a5862f0676)) (q (w 0x2c24f800d0012 0x252007c0070006 0x1eac0738315014e 0x12cc016824f0222) (w 0x421584dd0fba 0x14ac00686cf000a 0x1c001800b093e 0x3c2eb80090862))) (q (q (w 0x1c7c0954011821a 0xc426280630276 0x1e5438e803b0c02 0x1e9404680850f32) (w 0x30b406f8a7b014e 0x175c00883db033a 0x137421b8007001e 0x142a580010856)) (q (w 0x127c295800d0012 0x156408680030016 0x120c31a80ce8003 0x1c00486cf0002) (w 0x3e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  intro h32 h50 h52 h58 h59 h60 h64 h92 h96 h100 h114 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2474191 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3877,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z999 u92 92) u116 116),(R u7 Z1974 7),Z2788⟩,⟨⟨(R u71 Z313 71),Z3981,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1271,(R (R Z2220 u105 105) u123 123),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z530,Z4072,Z530,Z530⟩,(R u96 Z1520 96),Z2366,Z3386⟩,⟨(R u71 Z732 71),(R Z1769 u36 36),Z2485,Z3663⟩⟩,⟨⟨⟨Z35,Z3909,Z35,Z35⟩,(R u6 Z1063 6),Z2025,Z2818⟩,⟨⟨(R u1 Z383 1),Z4008,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1322,(R u100 Z2258 100),Z3231⟩,⟨⟨(R Z578 u92 92),Z4114,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u96 Z1565 96),Z2387,Z3446⟩,⟨(R u1 Z802 1),(R u100 Z1836 100),(R u52 (R u50 Z2553 50) 52),Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3933 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1122 7),(R u57 Z2080 57),Z2845⟩,⟨⟨Z453,Z4028,Z453,Z453⟩,(R (R Z1400 u32 32) u60 60),Z2291,(R u96 Z3303 96)⟩,⟨⟨(R u6 Z644 6),Z4132,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1633 96),Z2418,Z3566⟩,⟨(R u50 Z860 50),Z1880,(R u52 (R u50 Z2651 50) 52),Z3762⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3959,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u96 Z1198 96),(R (R Z2164 u105 105) u122 122),(R Z2908 u116 116)⟩,⟨⟨Z495,Z4048,Z495,Z495⟩,Z1486,Z2337,Z3331⟩,⟨⟨(R u7 Z691 7),Z4157,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u65 Z1679 65),Z2440,Z3594⟩,⟨Z926,(R u70 Z1938 70),Z2753,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1009,(R u71 Z1988 71),(R Z2801 u114 114)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3993,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1280,Z2224,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z539,Z4076,Z539,Z539⟩,Z1534,Z2371,Z3413⟩,⟨Z752,(R u100 Z1777 100),(R u57 (R u50 Z2493 50) 57),Z3689⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3917,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1076 6),Z2045,Z2823⟩,⟨⟨(R u65 Z405 65),Z4012,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1346 u59 59),Z2262,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z599,Z4119,Z599,Z599⟩,(R u96 Z1570 96),Z2392,Z3471⟩,⟨(R u1 Z811 1),(R (R u100 Z1846 100) u116 116),(R (R u50 Z2566 50) u58 58),Z3722⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3938,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1130 7),Z2117,Z2858⟩,⟨⟨Z460,Z4032,Z460,Z460⟩,Z1430,(R Z2301 u61 61),Z3307⟩,⟨⟨Z656,Z4138,Z656,Z656⟩,(R u96 Z1637 96),Z2425,Z3572⟩,⟨Z876,Z1895,Z2703,Z3778⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3963,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u96 Z1207 96),Z2170,(R u57 Z2926 57)⟩,⟨⟨Z506,Z4055,Z506,Z506⟩,Z1491,Z2342,Z3339⟩,⟨⟨(R u7 Z700 7),Z4161,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u50 Z1701 50),(R Z2459 u64 64),Z3610⟩,⟨Z933,(R u70 Z1947 70),(R u50 Z2759 50),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1025 u5 5),(R u71 Z1997 71),Z2807⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3997,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1293 u58 58),Z2250,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z552,Z4082,Z552,Z552⟩,Z1550,Z2379,Z3424⟩,⟨(R u96 Z775 96),Z1784,(R u57 Z2502 57),Z3697⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3922,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1095 70),(R u100 Z2054 100),Z2835⟩,⟨⟨Z428,Z4017,Z428,Z428⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R u100 Z2266 100),(R Z3262 u123 123)⟩,⟨⟨Z625,Z4123,Z625,Z625⟩,Z1586,Z2407,Z3481⟩,⟨(R u65 Z830 65),(R (R u100 Z1851 100) u116 116),(R Z2620 u59 59),Z3739⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3945,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1146 71),Z2124,(R Z2883 u64 64)⟩,⟨⟨Z469,Z4039,Z469,Z469⟩,Z1442,Z2329,Z3311⟩,⟨⟨(R u70 Z670 70),Z4143,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u1 Z1647 1),Z2431,Z3579⟩,⟨(R Z896 u114 114),(R u6 Z1912 6),Z2713,Z3793⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3971,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1226 57),Z2192,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z513,(R Z4060 u60 60),Z513,Z513⟩,(R Z1505 u32 32),Z2348,Z3373⟩,⟨⟨(R u7 Z706 7),(R Z4165 u60 60),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u100 Z1721 100),Z2465,Z3627⟩,⟨Z942,Z1952,(R u50 Z2764 50),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3904,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1051 u69 69),(R u71 Z2004 71),Z2811⟩,⟨⟨(R u1 Z373 1),Z4004,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R u100 Z2254 100),(R u125 Z3186 125)⟩,⟨⟨Z560,(R Z4087 u60 60),Z560,Z560⟩,(R Z1559 u32 32),Z2383,Z3437⟩,⟨Z787,(R u100 Z1826 100),(R u52 (R u50 Z2542 50) 52),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3928,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1102 70),(R u57 Z2072 57),Z2839⟩,⟨⟨Z440,Z4023,Z440,Z440⟩,Z1377,Z2272,Z3298⟩,⟨⟨(R u6 Z635 6),Z4128,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1623 96),Z2413,Z3522⟩,⟨(R u50 Z849 50),Z1866,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3756⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3951,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1156 71),(R Z2140 u58 58),Z2893⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,(R Z1453 u61 61),Z2333,Z3320⟩,⟨⟨(R u70 Z677 70),Z4153,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u1 Z1659 1),Z2435,Z3586⟩,⟨Z907,(R u6 Z1921 6),(R Z2725 u61 61),Z3806⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3975,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1234 57),(R Z2196 u59 59),(R (R (R Z3103 u92 92) u116 116) u123 123)⟩,⟨⟨Z522,Z4067,Z522,Z522⟩,Z1512,Z2358,Z3380⟩,⟨(R u71 Z721 71),Z1746,Z2476,Z3641⟩,⟨Z951,(R u7 Z1967 7),Z2781,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1001 u92 92) u116 116),(R u7 Z1976 7),Z2793⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3983,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1272,(R Z2221 u123 123),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z533,Z4073,Z533,Z533⟩,(R u96 Z1522 96),Z2367,Z3388⟩,⟨Z735,(R u100 Z1773 100),Z2486,Z3665⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3910,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1065 6),(R Z2034 u36 36),Z2819⟩,⟨⟨(R u1 Z386 1),(R Z4009 u60 60),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1339,Z2259,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z579 u92 92),Z4115,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u96 Z1566 96),Z2388,Z3458⟩,⟨(R u1 Z804 1),(R u100 Z1838 100),(R u52 (R u50 Z2554 50) 52),Z3716⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3934 u60 60),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u7 Z1124 7),(R u57 Z2081 57),Z2849⟩,⟨⟨Z454,(R Z4029 u60 60),Z454,Z454⟩,(R (R Z1401 u32 32) u60 60),(R Z2297 u61 61),Z3304⟩,⟨⟨(R u6 Z647 6),Z4134,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 (R Z1634 u92 92) 96),Z2419,Z3568⟩,⟨(R u50 Z863 50),Z1881,(R u52 (R u50 Z2660 50) 52),Z3763⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3960,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u96 Z1200 96),(R (R Z2166 u105 105) u122 122),Z2909⟩,⟨⟨Z501,Z4049,Z501,Z501⟩,Z1487,Z2339,Z3333⟩,⟨⟨(R u7 Z694 7),Z4158,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1687 u105 105) u113 113),Z2442,Z3595⟩,⟨Z928,(R u70 Z1941 70),(R u50 Z2754 50),Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3882,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1013,(R u71 Z1991 71),(R Z2802 u114 114)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3994,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1283,Z2227,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z543,Z4079,Z543,Z543⟩,Z1545,Z2372,Z3415⟩,⟨(R Z760 u32 32),(R u100 Z1778 100),(R u57 (R u50 Z2496 50) 57),Z3690⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3918,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1077 6),(R u100 Z2048 100),Z2824⟩,⟨⟨Z421,Z4013,Z421,Z421⟩,(R Z1348 u59 59),(R u100 Z2263 100),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z601 u5 5),(R Z4120 u60 60),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1572,Z2394,Z3472⟩,⟨Z814,(R (R u100 Z1848 100) u116 116),Z2594,Z3733⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3940,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1139 71),Z2118,Z2859⟩,⟨⟨Z463,Z4033,Z463,Z463⟩,Z1431,(R Z2302 u61 61),(R u96 Z3308 96)⟩,⟨⟨(R u70 Z661 70),Z4139,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 (R Z1638 u92 92) 96),Z2427,Z3574⟩,⟨Z882,(R Z1901 u69 69),Z2704,Z3780⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3967,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1220 57),Z2185,(R u57 Z2927 57)⟩,⟨⟨Z507,Z4057,Z507,Z507⟩,Z1499,Z2343,Z3341⟩,⟨⟨(R u7 Z701 7),(R Z4162 u60 60),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u50 Z1710 50),(R Z2460 u64 64),Z3611⟩,⟨Z935,(R u70 Z1949 70),(R u50 Z2760 50),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3897,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1027 u5 5),(R u71 Z2000 71),Z2808⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3999,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1294 u58 58),(R u100 Z2251 100),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z553,Z4084,Z553,Z553⟩,Z1552,Z2380,Z3427⟩,⟨(R u96 Z777 96),Z1786,(R u57 Z2503 57),Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3923,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),Z2061,Z2836⟩,⟨⟨Z431,Z4018,Z431,Z431⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R u100 Z2267 100),Z3291⟩,⟨⟨(R Z627 u69 69),Z4124,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1615 96),Z2409,Z3483⟩,⟨(R (R Z840 u89 89) u113 113),Z1852,Z2639,Z3741⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3946,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1148 71),Z2126,Z2887⟩,⟨⟨Z472,Z4040,Z472,Z472⟩,(R Z1450 u61 61),Z2330,Z3317⟩,⟨⟨(R u70 Z673 70),(R Z4144 u60 60),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u1 Z1650 1),Z2432,Z3581⟩,⟨Z898,(R u6 Z1914 6),(R Z2721 u61 61),Z3801⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3972,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1229 57),(R Z2193 u59 59),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z516,Z4061,Z516,Z516⟩,(R u96 Z1508 96),Z2351,Z3375⟩,⟨⟨(R u71 Z714 71),(R Z4166 u60 60),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1724,Z2468,Z3632⟩,⟨Z945,Z1958,Z2768,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3905,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1053 u69 69),Z2005,Z2814⟩,⟨⟨(R u1 Z377 1),Z4005,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2255,(R u125 Z3194 125)⟩,⟨⟨Z566,Z4088,Z566,Z566⟩,(R u96 Z1561 96),Z2384,Z3441⟩,⟨Z792,(R u100 Z1827 100),(R u52 (R u50 Z2545 50) 52),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3930,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1103 70),(R u57 Z2074 57),Z2840⟩,⟨⟨Z443,Z4024,Z443,Z443⟩,Z1378,Z2276,(R u96 Z3299 96)⟩,⟨⟨(R u6 Z638 6),(R Z4129 u60 60),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1627 96),Z2414,Z3524⟩,⟨(R u50 Z854 50),Z1869,(R (R Z2645 u116 116) u123 123),Z3758⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3952,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1176,(R Z2141 u58 58),Z2895⟩,⟨⟨Z480,(R Z4045 u60 60),Z480,Z480⟩,(R Z1454 u61 61),Z2334,Z3321⟩,⟨⟨(R u70 Z679 70),Z4154,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1661,Z2436,Z3589⟩,⟨Z913,(R u6 Z1923 6),(R Z2726 u61 61),Z3808⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3976,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1235 57),Z2214,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z526,Z4068,Z526,Z526⟩,Z1513,Z2359,Z3382⟩,⟨(R u71 Z723 71),Z1760,Z2482,Z3645⟩,⟨(R u52 Z960 52),(R u7 Z1968 7),Z2782,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1002 u92 92) u116 116),(R u7 Z1977 7),Z2794⟩,⟨⟨Z315,Z3985,Z315,Z315⟩,Z1274,(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z534,(R Z4074 u60 60),Z534,Z534⟩,(R u96 Z1523 96),Z2368,Z3390⟩,⟨Z739,(R u100 Z1774 100),Z2487,Z3666⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3911,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1067 6),(R u100 Z2038 100),Z2820⟩,⟨⟨(R u65 Z396 65),(R Z4010 u60 60),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1344 u59 59),(R u100 Z2260 100),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z590,Z4117,Z590,Z590⟩,(R u96 Z1567 96),Z2389,Z3469⟩,⟨(R u1 Z806 1),(R u100 Z1840 100),(R u52 (R u50 Z2557 50) 52),Z3718⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3936,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1126 7),(R u57 Z2083 57),Z2850⟩,⟨⟨Z457,Z4030,Z457,Z457⟩,Z1428,(R Z2299 u61 61),(R u96 Z3305 96)⟩,⟨⟨(R u6 Z650 6),Z4136,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 (R Z1635 u92 92) 96),Z2420,Z3569⟩,⟨Z866,Z1883,(R (R u52 (R Z2672 u36 36) 52) u60 60),Z3775⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3961,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1202,(R (R Z2167 u105 105) u122 122),(R Z2910 u116 116)⟩,⟨⟨Z503,Z4052,Z503,Z503⟩,Z1488,Z2340,Z3335⟩,⟨⟨(R u7 Z695 7),(R Z4159 u60 60),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1693,(R Z2456 u64 64),Z3596⟩,⟨Z929,(R u70 Z1944 70),Z2755,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1019,(R u71 Z1993 71),(R Z2804 u114 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3995,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1291 u58 58),Z2230,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z550,Z4080,Z550,Z550⟩,Z1547,Z2374,Z3417⟩,⟨(R Z763 u32 32),(R u100 Z1780 100),(R u57 (R u50 Z2497 50) 57),Z3691⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3919,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),(R u100 Z2049 100),Z2829⟩,⟨⟨Z424,Z4014,Z424,Z424⟩,Z1365,(R u100 Z2264 100),(R u125 Z3240 125)⟩,⟨⟨(R Z602 u5 5),Z4121,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1578,Z2399,Z3473⟩,⟨(R u65 Z821 65),(R (R u100 Z1849 100) u116 116),(R u52 Z2600 52),Z3735⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3943,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1142 71),Z2121,Z2862⟩,⟨⟨Z466,Z4037,Z466,Z466⟩,Z1433,(R u125 Z2305 125),(R u96 Z3309 96)⟩,⟨⟨(R u70 Z664 70),Z4141,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 (R Z1639 u92 92) 96),Z2429,Z3575⟩,⟨(R Z894 u114 114),Z1905,Z2707,Z3786⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3968,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1223 57),Z2188,(R u57 Z2928 57)⟩,⟨⟨Z510,Z4058,Z510,Z510⟩,Z1500,Z2345,Z3353⟩,⟨⟨(R u7 Z703 7),Z4163,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1715 u36 36),(R Z2461 u64 64),Z3613⟩,⟨Z937,(R u70 Z1950 70),Z2761,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1028 u5 5),(R u71 Z2002 71),Z2809⟩,⟨⟨Z368,Z4000,Z368,Z368⟩,(R Z1295 u58 58),Z2252,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z554,Z4085,Z554,Z554⟩,Z1553,Z2381,Z3433⟩,⟨(R u96 Z781 96),Z1789,(R u57 Z2505 57),Z3706⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3924,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1099 70),(R u57 Z2067 57),Z2837⟩,⟨⟨Z433,Z4021,Z433,Z433⟩,(R (R Z1373 u92 92) u123 123),Z2268,Z3296⟩,⟨⟨(R Z628 u69 69),Z4126,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1616 96),Z2410,Z3489⟩,⟨Z845,Z1858,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3746⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3948,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1153 71),Z2132,Z2888⟩,⟨⟨Z474,Z4042,Z474,Z474⟩,(R Z1451 u61 61),Z2331,Z3318⟩,⟨⟨(R u70 Z674 70),Z4145,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u1 Z1653 1),Z2433,Z3582⟩,⟨Z900,(R u6 Z1915 6),(R Z2722 u61 61),Z3803⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3973 u60 60),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1231 57),(R Z2194 u59 59),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z519,Z4063,Z519,Z519⟩,(R u96 Z1509 96),Z2356,Z3376⟩,⟨⟨(R u71 Z717 71),Z4167,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u100 Z1730 100),Z2470,Z3633⟩,⟨Z947,(R u7 Z1962 7),(R u50 Z2770 50),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3906,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1056 u69 69),Z2011,Z2815⟩,⟨⟨(R u1 Z379 1),Z4006,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2256,(R Z3210 u122 122)⟩,⟨⟨(R Z574 u92 92),Z4089,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u96 Z1562 96),Z2385,Z3443⟩,⟨(R u1 Z795 1),(R u100 Z1830 100),(R u50 Z2547 50),Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3931,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,(R u57 Z2076 57),Z2841⟩,⟨⟨Z450,Z4026,Z450,Z450⟩,Z1383,Z2281,(R u96 Z3300 96)⟩,⟨⟨(R u6 Z641 6),Z4130,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1628 96),Z2415,Z3563⟩,⟨Z856,(R Z1874 u5 5),(R (R Z2646 u113 113) u123 123),Z3759⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3957,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u96 Z1194 96),(R Z2142 u58 58),(R Z2906 u116 116)⟩,⟨⟨Z481,Z4046,Z481,Z481⟩,(R Z1475 u89 89),Z2335,Z3327⟩,⟨⟨Z686,(R Z4155 u60 60),Z686,Z686⟩,(R u65 Z1670 65),Z2437,Z3591⟩,⟨Z916,(R u6 Z1925 6),Z2730,Z3823⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3977,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1269,(R (R Z2217 u105 105) u123 123),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z527,Z4069,Z527,Z527⟩,(R u96 Z1518 96),Z2360,Z3384⟩,⟨(R u71 Z729 71),Z1763,Z2483,Z3651⟩,⟨Z978,(R u7 Z1971 7),Z2783,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1003 u92 92) u116 116),(R u7 Z1978 7),(R Z2800 u114 114)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3987,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1277,Z2223,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z537,Z4075,Z537,Z537⟩,Z1532,Z2369,Z3412⟩,⟨Z746,(R u100 Z1775 100),(R u57 (R u50 Z2490 50) 57),Z3670⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3912,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1074 6),(R u100 Z2043 100),Z2821⟩,⟨⟨(R u65 Z399 65),Z4011,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1345 u59 59),Z2261,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z596,Z4118,Z596,Z596⟩,(R u96 Z1569 96),Z2390,Z3470⟩,⟨(R u1 Z809 1),(R u100 Z1843 100),(R u50 Z2560 50),Z3719⟩⟩,⟨⟨⟨Z188,Z3937,Z188,Z188⟩,(R u7 Z1127 7),Z2086,Z2856⟩,⟨⟨Z459,Z4031,Z459,Z459⟩,Z1429,(R Z2300 u61 61),(R u96 Z3306 96)⟩,⟨⟨(R u6 Z651 6),(R Z4137 u60 60),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 (R Z1636 u92 92) 96),Z2421,Z3570⟩,⟨Z873,Z1892,Z2700,Z3776⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3962,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u96 Z1204 96),(R (R Z2168 u105 105) u122 122),(R Z2911 u116 116)⟩,⟨⟨Z504,Z4053,Z504,Z504⟩,Z1490,Z2341,Z3337⟩,⟨⟨(R u7 Z697 7),Z4160,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1698,(R Z2458 u64 64),Z3602⟩,⟨Z931,(R u70 Z1946 70),(R u50 Z2758 50),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1022,(R u71 Z1994 71),Z2806⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3996,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1292 u58 58),Z2236,Z3158⟩,⟨⟨Z551,Z4081,Z551,Z551⟩,Z1549,Z2377,Z3422⟩,⟨(R u96 Z771 96),Z1783,(R u57 Z2499 57),Z3696⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3920,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),Z2051,Z2833⟩,⟨⟨Z425,Z4015,Z425,Z425⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2265,Z3246⟩,⟨⟨Z607,Z4122,Z607,Z607⟩,Z1579,Z2401,Z3479⟩,⟨(R u65 Z824 65),(R (R u100 Z1850 100) u116 116),(R u52 Z2601 52),Z3737⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3944,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1144 71),Z2122,(R u52 Z2865 52)⟩,⟨⟨Z468,Z4038,Z468,Z468⟩,Z1440,(R Z2324 u105 105),(R u96 Z3310 96)⟩,⟨⟨(R u70 Z667 70),Z4142,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1640,Z2430,Z3578⟩,⟨(R Z895 u114 114),(R u6 Z1909 6),Z2712,Z3787⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3970,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u57 Z1225 57),(R Z2191 u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z512,Z4059,Z512,Z512⟩,(R Z1502 u32 32),Z2346,Z3372⟩,⟨⟨(R u7 Z704 7),Z4164,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u100 Z1720 100),Z2464,Z3620⟩,⟨Z939,(R u70 Z1951 70),Z2762,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3903,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1032,(R u71 Z2003 71),Z2810⟩,⟨⟨(R u1 Z370 1),Z4003,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1312,Z2253,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z557,Z4086,Z557,Z557⟩,(R Z1555 u32 32),Z2382,Z3434⟩,⟨(R u96 Z784 96),Z1798,(R u57 Z2506 57),Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1100 70),(R u57 Z2070 57),Z2838⟩,⟨⟨Z437,Z4022,Z437,Z437⟩,(R (R Z1374 u89 89) u123 123),(R u100 Z2269 100),(R u96 Z3297 96)⟩,⟨⟨Z633,Z4127,Z633,Z633⟩,(R u96 Z1617 96),Z2412,Z3519⟩,⟨Z847,Z1860,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3754⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3949,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1155 71),(R Z2138 u58 58),Z2889⟩,⟨⟨Z477,Z4043,Z477,Z477⟩,(R Z1452 u61 61),Z2332,Z3319⟩,⟨⟨(R u70 Z676 70),Z4146,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u1 Z1655 1),Z2434,Z3585⟩,⟨Z903,(R u6 Z1918 6),(R Z2724 u61 61),Z3805⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3974 u60 60),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1232 57),(R Z2195 u59 59),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z521,Z4066,Z521,Z521⟩,(R u96 Z1510 96),Z2357,Z3378⟩,⟨(R u71 Z720 71),(R Z1744 u114 114),Z2471,Z3635⟩,⟨Z950,(R u7 Z1965 7),(R u50 Z2771 50),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1057,Z2019,Z2817⟩,⟨⟨(R u1 Z382 1),Z4007,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1321 u92 92) u122 122),(R u100 Z2257 100),Z3211⟩,⟨⟨(R Z577 u92 92),Z4113,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u96 Z1563 96),Z2386,Z3445⟩,⟨(R u1 Z798 1),(R u100 Z1834 100),(R u50 Z2548 50),Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3932,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1110,(R u57 Z2078 57),Z2844⟩,⟨⟨Z451,Z4027,Z451,Z451⟩,Z1389,Z2283,Z3301⟩,⟨⟨(R u6 Z642 6),Z4131,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1629 96),Z2416,Z3564⟩,⟨(R u50 Z858 50),(R Z1875 u5 5),(R u52 (R u50 Z2648 50) 52),Z3760⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3958,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1196,(R Z2143 u58 58),(R Z2907 u116 116)⟩,⟨⟨Z484,Z4047,Z484,Z484⟩,Z1481,Z2336,Z3328⟩,⟨⟨(R u7 Z688 7),Z4156,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u65 Z1673 65),Z2439,Z3593⟩,⟨Z925,(R u70 Z1935 70),(R Z2749 u113 113),Z3825⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3979,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1270,(R (R Z2219 u105 105) u123 123),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z528,Z4071,Z528,Z528⟩,(R u96 Z1519 96),Z2362,Z3385⟩,⟨(R u71 Z730 71),(R Z1768 u36 36),Z2484,Z3661⟩,⟨(R Z998 u92 92),(R u7 Z1973 7),Z2787,Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
