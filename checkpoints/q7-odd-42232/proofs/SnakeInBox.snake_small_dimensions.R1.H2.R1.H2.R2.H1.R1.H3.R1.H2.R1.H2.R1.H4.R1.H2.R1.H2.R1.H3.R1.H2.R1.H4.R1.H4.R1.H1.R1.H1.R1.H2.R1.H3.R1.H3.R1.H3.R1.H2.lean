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
private def s2438090 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 119859250413626) (lf 286725) (lf 286725)) (lf 15906349229) (lf 12544200349672429617172) (lf 141304359002353)) (node (lf 927837191354318982) (lf 104465886920854) (lf 68725718556701) (lf 3408183)) (node (lf 7896026205551489900678) (lf 17248526513) (lf 123709890961569) (lf 3506557)) (node (lf 10805829789) (lf 6241755211) (lf 140203907735787) (lf 14362001425))) (node (node (node (lf 73733) (lf 123159664394326) (lf 73733) (lf 73733)) (lf 16040452263) (lf 122060287959238) (lf 3326211)) (node (lf 5570256915) (lf 1548349) (lf 8265136760400524181660) (lf 3195211)) (node (lf 720660063086346376) (lf 13624729795) (lf 7315677253) (lf 14227767301)) (node (lf 3557072931) (lf 8707854109071898132676) (lf 132507192107185) (lf 11275534360))) (node (node (node (lf 1188959098322862084) (lf 139653010145376) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3959873587) (lf 14564384981) (lf 3211535)) (node (lf 117108257235091) (lf 12685058205) (lf 123710025195727) (lf 3162463)) (node (lf 4093911069) (lf 14430101703) (lf 59930565173291) (lf 1376263)) (node (lf 127005338427555) (lf 16040714443) (lf 25233653816) (lf 14228455508))) (node (node (lf 253969) (lf 103915996881045) (lf 12765561280206010400794) (lf 3244315)) (node (lf 47832446984211) (lf 12819325111) (lf 9371954918370892693662) (lf 3424627)) (node (lf 2080595991) (lf 118760544960648) (lf 139104396091627) (lf 1966215)) (node (lf 10994736874783114616866) (lf 8855446076609906966672) (lf 208915598639164) (lf 128654940913716)))) (node (node (node (node (lf 548883) (lf 16107651130) (lf 548883) (lf 548883)) (lf 7449468971) (lf 120960776315028) (lf 17249067233)) (node (lf 663569) (lf 3825655833) (lf 139103322218715) (lf 3359035)) (node (lf 31337759301653) (lf 140750240579744) (lf 9445746397716005191840) (lf 3441023)) (node (lf 15100813469) (lf 6241755205) (lf 132507192058063) (lf 15033171985))) (node (node (node (lf 1122437) (lf 138552827412566) (lf 1122437) (lf 1122437)) (lf 11879702697) (lf 122060220711062) (lf 3514795)) (node (lf 84672462880915) (lf 68723570860061) (lf 1826911) (lf 3342673)) (node (lf 972865490711134344) (lf 5704884293) (lf 892965) (lf 14630821978)) (node (lf 99517413499043) (lf 7449747535) (lf 141303419347121) (lf 116558433779736))) (node (node (node (lf 368657) (lf 17047535742) (lf 368657) (lf 368657)) (lf 3959840787) (lf 14564384921) (lf 3326223)) (node (lf 99516339658901) (lf 139100905971885) (lf 123710025162911) (lf 3408225)) (node (lf 10805813403) (lf 127007486173379) (lf 13355938164705535475754) (lf 12214255623)) (node (lf 8486285992611741450374) (lf 8781650092566125297862) (lf 2072763) (lf 1884328))) (node (node (lf 385055) (lf 103366241058964) (lf 53332555817045) (lf 3277089)) (node (lf 87421443301523) (lf 12819292335) (lf 53332690051105) (lf 3375481)) (node (lf 10805829787) (lf 58829979607107) (lf 139104127639725) (lf 10200743953)) (node (lf 3020251173) (lf 5704933395) (lf 141304224653533) (lf 102266795671606)))) (node (node (node (node (lf 1597573) (lf 119860995244116) (lf 1597573) (lf 1597573)) (lf 11879702699) (lf 52232641470487) (lf 17248952545)) (node (lf 1712273) (lf 33539064487963) (lf 121510733455517) (lf 3277119)) (node (lf 84628054252200188107210760) (lf 1597507) (lf 876643) (lf 10200743941)) (node (lf 6644097059) (lf 13758980293) (lf 140203773485287) (lf 15704342545))) (node (node (node (lf 73735) (lf 128657491050586) (lf 73735) (lf 73735)) (lf 132503030833321) (lf 48934106603545) (lf 3227913)) (node (lf 46732801122323) (lf 11658900734477227884572) (lf 69825498701911) (lf 3490133)) (node (lf 10404224882845128286226) (lf 117111747289283) (lf 131407143297191) (lf 1966085)) (node (lf 1368103) (lf 6375989319) (lf 9445818464107209818288) (lf 15436283928))) (node (node (node (lf 9887797121271134814212) (lf 16913399932) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 33538661834789) (lf 15101272217) (lf 3277077)) (node (lf 6641530511650192507012) (lf 34638576148511) (lf 140202699612375) (lf 3391845)) (node (lf 14832378013) (lf 14027382981) (lf 131407411765419) (lf 14228185172)) (node (lf 97318121808009) (lf 132505178595533) (lf 1925339) (lf 17047027838))) (node (node (lf 1433745) (lf 11437260579666835947558) (lf 68725718605901) (lf 3195179)) (node (lf 118208171548823) (lf 17114325151) (lf 12986944727638820388896) (lf 3506553)) (node (lf 10671579287) (lf 120410416455883) (lf 1135039063399415980) (lf 12080021521)) (node (lf 7315234853) (lf 6107586627) (lf 210015244632158) (lf 123157516910646)))) (node (node (node (node (lf 1335443) (lf 16107864148) (lf 1335443) (lf 1335443)) (lf 11745452199) (lf 12617969311018801217558) (lf 3195139)) (node (lf 5570207763) (lf 11584834534455804051482) (lf 139103322218701) (lf 3227973)) (node (lf 119307280507029) (lf 6644359235) (lf 7181459491) (lf 12080685108)) (node (lf 11476967587) (lf 15906513101) (lf 9372026984762365821102) (lf 16912449553))) (node (node (node (lf 1122439) (lf 15436873824) (lf 1122439) (lf 1122439)) (lf 3691421747) (lf 6510288981) (lf 3260685)) (node (lf 46732801187861) (lf 16980091067) (lf 69825364418639) (lf 3490135)) (node (lf 1286173) (lf 1468216364241534982) (lf 130857387475110) (lf 17046741118)) (node (lf 100617059377319) (lf 14027448519) (lf 811059) (lf 139648178307096))) (node (node (lf 1417373) (lf 11363464596172608782356) (lf 51133398278219) (lf 3408153)) (node (lf 47830433718291) (lf 69823216672815) (lf 9371954918371161194702) (lf 3309935)) (node (lf 1302559) (lf 14564335813) (lf 68726792478797) (lf 15033171975)) (node (lf 96768366002312) (lf 15101206733) (lf 2072701) (lf 117659824472116))) (node (node (lf 1695879) (lf 105015642742935) (lf 53332555767837) (lf 3424565)) (node (lf 118209782145171) (lf 12819341489) (lf 123710025179297) (lf 3375485)) (node (lf 1318945) (lf 981897982156300482) (lf 69826438324303) (lf 12482723857)) (node (lf 12685025453) (lf 51132995510293) (lf 17249067231) (lf 138550679928886))))) (node (node (node (node (node (lf 155655) (lf 123157785346106) (lf 155655) (lf 155655)) (lf 8707709976289488486564) (lf 121510599237829) (lf 17249067261)) (node (lf 1187857) (lf 104465886920854) (lf 105180088500219139439820828) (lf 3424567)) (node (lf 7896026205551422750854) (lf 17248526497) (lf 123709890896033) (lf 3359103)) (node (lf 10805829785) (lf 7315497035) (lf 132507192090831) (lf 14362484822))) (node (node (node (lf 172037) (lf 15436791894) (lf 172037) (lf 172037)) (lf 16040583343) (lf 122060287959190) (lf 3350935)) (node (lf 10134659219) (lf 33539064504349) (lf 9298167940976811278492) (lf 3178833)) (node (lf 7969714099905612644488) (lf 111063963566275) (lf 7315677221) (lf 14228168788)) (node (lf 3557138469) (lf 1695823) (lf 141303419363537) (lf 98966247473176))) (node (node (node (lf 11342651529) (lf 15705358442) (lf 11342651529) (lf 11342651529)) (lf 3691405347) (lf 119311441764505) (lf 3244303)) (node (lf 99516339626131) (lf 16980091061) (lf 123710025195679) (lf 3318163)) (node (lf 4093878293) (lf 15503843527) (lf 61030076801099) (lf 1376391)) (node (lf 127005875298467) (lf 14966972615) (lf 2089213) (lf 14362673238))) (node (node (lf 385041) (lf 12617949348) (lf 14967087323) (lf 3277083)) (node (lf 47832447049751) (lf 12819325103) (lf 9371950412022486253726) (lf 3506547)) (node (lf 4228112411) (lf 118761216065672) (lf 132507057873101) (lf 16912449543)) (node (lf 837765199746654370) (lf 5839167571) (lf 1711436585126035516) (lf 16107601972)))) (node (node (node (node (lf 9518817198302440767492) (lf 138550948364346) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243495) (lf 118761551593620) (lf 141304224686305)) (node (lf 1187977) (lf 3825639449) (lf 123709890977949) (lf 3391803)) (node (lf 31338296188949) (lf 1153025970829394080) (lf 9445746397716005126304) (lf 3506559)) (node (lf 15100813465) (lf 7315497029) (lf 132507192058031) (lf 15033573472))) (node (node (node (lf 1220741) (lf 139652339056726) (lf 1220741) (lf 1220741)) (lf 132503030849705) (lf 1777753) (lf 3547567)) (node (lf 1220629) (lf 68723570810925) (lf 53332690034775) (lf 3375445)) (node (lf 972865490711117960) (lf 11953868503918561476612) (lf 565285) (lf 15033171973)) (node (lf 99517413531813) (lf 5302214727) (lf 1153054011731837136) (lf 117657945423896))) (node (node (node (lf 630801) (lf 16108044394) (lf 630801) (lf 630801)) (lf 1482805) (lf 15101272277) (lf 3178773)) (node (lf 117108525703317) (lf 139100905971869) (lf 140202833862863) (lf 3440993)) (node (lf 10537361557) (lf 127008023044291) (lf 13355929156955920744490) (lf 12214919222)) (node (lf 8486322024707295297670) (lf 1712209) (lf 2089195) (lf 15704850538))) (node (node (lf 647199) (lf 1499191) (lf 68725987057755) (lf 3391779)) (node (lf 100615582834835) (lf 12819292319) (lf 12986944728738600517712) (lf 3408249)) (node (lf 10805829783) (lf 12175256455500821782594) (lf 139104396091597) (lf 10201735192)) (node (lf 4094009387) (lf 6107619411) (lf 1153060608667254972) (lf 116560447045686)))) (node (node (node (node (lf 1204359) (lf 123159530176596) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 47834326425623) (lf 1157564759124345056)) (node (lf 1543675923) (lf 34638576115755) (lf 123709890928845) (lf 3350935)) (node (lf 84628054252200188107194376) (lf 4765294659) (lf 811075) (lf 1376261)) (node (lf 6644129827) (lf 15906480331) (lf 131407411994831) (lf 15704662122))) (node (node (node (lf 188423) (lf 16107913306) (lf 188423) (lf 188423)) (lf 16174686381) (lf 6510288983) (lf 3178765)) (node (lf 29139004497941) (lf 12685107381) (lf 69825498701903) (lf 3359063)) (node (lf 10404368998033204142098) (lf 14295867589) (lf 15973802182) (lf 1966213)) (node (lf 96218610196643) (lf 7449731143) (lf 1153054011731607728) (lf 128653061865496))) (node (node (node (lf 1286289) (lf 17047617662) (lf 1286289) (lf 1286289)) (lf 33538661834773) (lf 1008925627905638552) (lf 3162391)) (node (lf 7822122132367603810436) (lf 69823216705591) (lf 122610245099679) (lf 3359083)) (node (lf 12684861589) (lf 14564335815) (lf 1071986469458493610) (lf 14362001415)) (node (lf 96768366002340) (lf 15101206735) (lf 1925307) (lf 100067638165556))) (node (node (lf 1695889) (lf 11437260579666835947542) (lf 68725718605853) (lf 3244331)) (node (lf 118209782161559) (lf 105015911309471) (lf 123710025212121) (lf 3539321)) (node (lf 12819095703) (lf 120410282221763) (lf 1080994218401956012) (lf 12080783412)) (node (lf 7315365933) (lf 6107586579) (lf 210015244632126) (lf 15436529718)))) (node (node (node (node (lf 1597587) (lf 138552693194836) (lf 1597587) (lf 1597587)) (lf 12819226795) (lf 12617996333166656798742) (lf 3219847)) (node (lf 1812127763) (lf 11584825526706189451290) (lf 139103322218653) (lf 3162439)) (node (lf 119307817394327) (lf 6644392003) (lf 893027) (lf 12214255621)) (node (lf 11476983971) (lf 14832738501) (lf 9372022478413690945710) (lf 16912621692))) (node (node (node (lf 1237127) (lf 128657893703776) (lf 1237127) (lf 1237127)) (lf 3959857203) (lf 5973385241) (lf 3293453)) (node (lf 83417800140907063963435012) (lf 103916399665325) (lf 69825364418591) (lf 3359067)) (node (lf 1946378261) (lf 13893165251) (lf 130857387475110) (lf 139271)) (node (lf 127005338443943) (lf 14966989007) (lf 679987) (lf 12080971828))) (node (node (lf 1679517) (lf 11363446580124630417428) (lf 51133398278171) (lf 3490073)) (node (lf 30238650343447) (lf 69823216672799) (lf 8265145767599913156766) (lf 3342703)) (node (lf 2214846487) (lf 118761216065732) (lf 68726792478765) (lf 1884167)) (node (lf 96768365985928) (lf 16174948557) (lf 68726792364093) (lf 119858847760436))) (node (node (lf 1433759) (lf 12752183462) (lf 68725987057741) (lf 3506485)) (node (lf 118209782210711) (lf 12819341473) (lf 123710025113761) (lf 3391869)) (node (lf 53328528793625) (lf 1679437) (lf 69826438324271) (lf 12483436602)) (node (lf 15906250925) (lf 12544200349672429731908) (lf 141304358887615) (lf 139650191573046))))) (node (node (node (node (node (lf 286727) (lf 15436562490) (lf 286727) (lf 286727)) (lf 1433647) (lf 121510330671253) (lf 141304358904033)) (node (lf 139273) (lf 31339772813337) (lf 123709890978005) (lf 3506487)) (node (lf 1253401) (lf 104466222547104) (lf 9445746397716005191888) (lf 3383707)) (node (lf 15100813471) (lf 5436448837) (lf 132507192090799) (lf 14630469649))) (node (node (node (lf 303109) (lf 128657222615126) (lf 303109) (lf 303109)) (lf 11879702701) (lf 118761685827734) (lf 3416479)) (node (lf 10403094675) (lf 68723570860085) (lf 9298154428528259072156) (lf 3211601)) (node (lf 972865490711134356) (lf 1613893) (lf 6644342821) (lf 14362001413)) (node (lf 95119098552483) (lf 5436465223) (lf 132507191877809) (lf 100065759117336))) (node (node (node (lf 6198790635083801870468) (lf 1966310) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3691405331) (lf 15101272279) (lf 3260687)) (node (lf 117108525670547) (lf 16980091053) (lf 123710025162959) (lf 3342687)) (node (lf 6241361941) (lf 15503909063) (lf 61030076801067) (lf 12080021511)) (node (lf 127005875364007) (lf 16040714439) (lf 2072811) (lf 14631108698))) (node (node (lf 647185) (lf 12617949332) (lf 999920078253801626) (lf 3178785)) (node (lf 84022336846697872777953286) (lf 12819325087) (lf 1843297) (lf 3539315)) (node (lf 4228112407) (lf 118761216049288) (lf 132507057873069) (lf 17046683655)) (node (lf 1053937981860438178) (lf 6107603027) (lf 17249050861) (lf 138550545711156)))) (node (node (node (node (lf 1204357) (lf 139650460008506) (lf 1204357) (lf 1204357)) (lf 7449468967) (lf 120960574849172) (lf 17249050865)) (node (lf 1319057) (lf 1531963) (lf 121510733455565) (lf 3277117)) (node (lf 84628054252200188107210772) (lf 140750240481440) (lf 9445746397715736690848) (lf 139269)) (node (lf 8264866511433774596240) (lf 7315628109) (lf 140203907735759) (lf 1884177))) (node (node (node (lf 1351813) (lf 123159932829786) (lf 1351813) (lf 1351813)) (lf 16174686383) (lf 53332287348821) (lf 3383707)) (node (lf 29138736029715) (lf 68723570810909) (lf 69825498701915) (lf 3391829)) (node (lf 50031738724379) (lf 13758931139) (lf 7315431461) (lf 1884165)) (node (lf 774711505958748292) (lf 6375989323) (lf 1153054011731837104) (lf 119856968712216))) (node (node (node (lf 237573) (lf 138554169589866) (lf 237573) (lf 237573)) (lf 33538930286643) (lf 123709622493337) (lf 3195157)) (node (lf 117110136316053) (lf 9298010295745849426076) (lf 140202833862815) (lf 3490145)) (node (lf 10805813397) (lf 127008023109831) (lf 13355938164155175485482) (lf 12482723847)) (node (lf 97318121824421) (lf 1513254010252525584) (lf 2089179) (lf 1966248))) (node (node (lf 9961593105864873607174) (lf 34638441930775) (lf 51133398294605) (lf 3522851)) (node (lf 118207768879251) (lf 17114325175) (lf 12986944728738600517664) (lf 3424633)) (node (lf 12819112095) (lf 12175328513094859710530) (lf 139104396091565) (lf 1376273)) (node (lf 7315234859) (lf 5839151171) (lf 2089087) (lf 117659958689846)))) (node (node (node (node (lf 1335431) (lf 15436775508) (lf 1335431) (lf 1335431)) (lf 12819243183) (lf 12617996333166656897094) (lf 3162371)) (node (lf 1812111379) (lf 34638576115739) (lf 139103322218709) (lf 3547567)) (node (lf 88520954929301) (lf 5033730115) (lf 811043) (lf 1376389)) (node (lf 87650737709102135901454371) (lf 14027432133) (lf 140203773452495) (lf 1966097))) (node (node (node (lf 319495) (lf 138553095848026) (lf 319495) (lf 319495)) (lf 16174686377) (lf 53332287348761) (lf 3195149)) (node (lf 46731190542357) (lf 12685107373) (lf 69825498701855) (lf 3408215)) (node (lf 837756402579759250) (lf 954875284410613892) (lf 15973802150) (lf 16912449541)) (node (lf 100616656707747) (lf 7449862223) (lf 1153054011597390000) (lf 16107372568))) (node (node (node (lf 1417361) (lf 139654889193596) (lf 1417361) (lf 1417361)) (lf 29140480991253) (lf 1794139) (lf 3211543)) (node (lf 7822230220957683957892) (lf 69823216705583) (lf 140202699579599) (lf 3391851)) (node (lf 14832345237) (lf 14027382921) (lf 1941613) (lf 14630469639)) (node (lf 792726454291169416) (lf 16174948559) (lf 1794235) (lf 102266661453876))) (node (node (lf 1302663) (lf 11437233557518980268054) (lf 53332555767885) (lf 3309867)) (node (lf 100615985488019) (lf 140200551833775) (lf 141302345490653) (lf 3187075)) (node (lf 14966579351) (lf 120410416439491) (lf 1135037413930401964) (lf 12214255633)) (node (lf 11879686315) (lf 1744981) (lf 210015244501054) (lf 128655075131446)))) (node (node (node (node (lf 1597603) (lf 139652204838996) (lf 1597603) (lf 1597603)) (lf 16040452267) (lf 12617996332616565440534) (lf 3227907)) (node (lf 3422740499) (lf 11584834533905444192282) (lf 139103053717709) (lf 3342663)) (node (lf 88520954912905) (lf 13356277955) (lf 811077) (lf 12214902838)) (node (lf 93469629776035) (lf 15906480325) (lf 141303419363565) (lf 17046683665))) (node (node (node (lf 1368199) (lf 16107962464) (lf 1368199) (lf 1368199)) (lf 3557187619) (lf 6510288921) (lf 3326221)) (node (lf 83418980732527781374738436) (lf 103916399665309) (lf 105784551419033653416149022) (lf 3391835)) (node (lf 4093878299) (lf 14430036163) (lf 1925227) (lf 1187847)) (node (lf 127005875314855) (lf 16040730831) (lf 203416228479026) (lf 12215189558))) (node (node (lf 1679533) (lf 11363464594523139899412) (lf 12765570287955625001034) (lf 3162395)) (node (lf 47830836387863) (lf 11732412989545260630046) (lf 9371954918371161194654) (lf 3359091)) (node (lf 4228128799) (lf 972891882010476680) (lf 8389501005) (lf 15704342535)) (node (lf 58827831861283) (lf 132506252353741) (lf 208915598770268) (lf 123157382692916))) (node (node (lf 1695903) (lf 12752183446) (lf 68725987057693) (lf 3522869)) (node (lf 6715326495144419672198) (lf 17248542881) (lf 141302345490593) (lf 3416479)) (node (lf 10625473221738958618640) (lf 5436448843) (lf 1648378493627121710) (lf 14227767313)) (node (lf 12684992677) (lf 12544200349672429731860) (lf 17114718431) (lf 116560715481146))))) (node (node (node (node (node (lf 286739) (lf 128655343566906) (lf 286739) (lf 286739)) (lf 4228243499) (lf 120960776315076) (lf 17249067249)) (node (lf 270353) (lf 3825655861) (lf 123709890977997) (lf 3522871)) (node (lf 18143619768341) (lf 140750240579760) (lf 8302034753247350751392) (lf 3408255)) (node (lf 10805813401) (lf 7315529805) (lf 140203907735783) (lf 14630920282))) (node (node (node (lf 565253) (lf 16107880534) (lf 565253) (lf 565253)) (lf 132503030849709) (lf 999917878962077846) (lf 3449251)) (node (lf 10403111059) (lf 68723570860077) (lf 9298167940976408625308) (lf 3244369)) (node (lf 972861642219094152) (lf 5704818755) (lf 892997) (lf 14630469637)) (node (lf 99517145063587) (lf 6376005711) (lf 141303419347153) (lf 102264782405656))) (node (node (node (lf 237585) (lf 16913318012) (lf 237585) (lf 237585)) (lf 3959840803) (lf 123709622509721) (lf 3293455)) (node (lf 117110136283283) (lf 16980091037) (lf 140202833862871) (lf 3375457)) (node (lf 6241624093) (lf 118211393151171) (lf 13355938164705535475786) (lf 12080701492)) (node (lf 6715398561535624495238) (lf 16040845519) (lf 2072795) (lf 15033761888))) (node (node (lf 253959) (lf 12148048020) (lf 1810525) (lf 3211553)) (node (lf 84023517546408279781031942) (lf 17114325179) (lf 53332690051161) (lf 3252619)) (node (lf 6375596055) (lf 58829979623499) (lf 139104127639757) (lf 17046757502)) (node (lf 1417261) (lf 5704933443) (lf 16980484317) (lf 139650057355316)))) (node (node (node (node (lf 1335429) (lf 117661971955796) (lf 1335429) (lf 1335429)) (lf 7449600047) (lf 1761367) (lf 17249050849)) (node (lf 1450129) (lf 34638710399019) (lf 139103053766869) (lf 3162431)) (node (lf 84628054252196339615170568) (lf 140750106263712) (lf 9445746396616225063072) (lf 1187845)) (node (lf 2885984291) (lf 14027432139) (lf 140203907735727) (lf 1884305))) (node (node (node (lf 1613957) (lf 15436824666) (lf 1613957) (lf 1613957)) (lf 11879686313) (lf 5973401685) (lf 3178761)) (node (lf 46730922074131) (lf 11658617006051033448476) (lf 53332690001999) (lf 3424597)) (node (lf 50031738707987) (lf 14295802051) (lf 1603340847549022244) (lf 15704342533)) (node (lf 810742502000967812) (lf 7449731147) (lf 1085498367919390896) (lf 123155503644696))) (node (node (node (lf 630813) (lf 139653681234026) (lf 630813) (lf 630813)) (lf 31339638579221) (lf 14564368537) (lf 3227925)) (node (lf 117110136348821) (lf 1564735) (lf 122610245099727) (lf 3514795)) (node (lf 12684894365) (lf 8486466157489704943750) (lf 131407546245291) (lf 14227767303)) (node (lf 92919941079177) (lf 14027448525) (lf 2089147) (lf 16912810108))) (node (node (lf 1302673) (lf 34638307680279) (lf 68725718605909) (lf 3162411)) (node (lf 100615985504407) (lf 17114325167) (lf 12986944728738332016672) (lf 3449251)) (node (lf 14966595743) (lf 113813212455107) (lf 1135039063399416012) (lf 1376401)) (node (lf 4094009381) (lf 5839151123) (lf 69826438225983) (lf 119858981978166)))) (node (node (node (node (lf 1597575) (lf 128657088397396) (lf 1597575) (lf 1597575)) (lf 16040468655) (lf 12617996333166656897046) (lf 3187075)) (node (lf 3422724115) (lf 11584834534455804051498) (lf 123709890928797) (lf 3178821)) (node (lf 84122774184073) (lf 5033746499) (lf 7181459523) (lf 12080021509)) (node (lf 11208532131) (lf 14832771277) (lf 140203773452463) (lf 1966225))) (node (node (node (lf 581639) (lf 139652607492186) (lf 581639) (lf 581639)) (lf 8855234388183685070992) (lf 5973401625) (lf 3244301)) (node (lf 46732801155093) (lf 12685107357) (lf 69825364451415) (lf 3424599)) (node (lf 981886983952629915) (lf 1630279) (lf 15503769766) (lf 17046683653)) (node (lf 127004935774371) (lf 14027448523) (lf 811091) (lf 138548666662936))) (node (node (lf 1679505) (lf 11363464596172608782372) (lf 52233044189267) (lf 3277079)) (node (lf 1237015) (lf 69823216705567) (lf 140202699579551) (lf 3285391)) (node (lf 14832607389) (lf 14564253833) (lf 8389501035) (lf 14630838362)) (node (lf 92919873962120) (lf 132506252353743) (lf 1144052859522465978) (lf 116560312827956))) (node (node (lf 1433735) (lf 11437260579116744491030) (lf 68725987057749) (lf 3391797)) (node (lf 118208171532435) (lf 9371806279240076607646) (lf 123710025212065) (lf 3219847)) (node (lf 14966841503) (lf 129207314800843) (lf 1957999) (lf 12215001142)) (node (lf 11879686309) (lf 51132995624981) (lf 1720444884026638398) (lf 16107618358)))) (node (node (node (node (lf 873787397950718084) (lf 119861129461846) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226791) (lf 122609976533143) (lf 3293443)) (node (lf 5570224147) (lf 855787295844155546) (lf 139103053717661) (lf 3162443)) (node (lf 119307817394325) (lf 13624713411) (lf 811045) (lf 12482723845)) (node (lf 1351717) (lf 15906611405) (lf 132507192107217) (lf 17046839422))) (node (node (node (lf 1630343) (lf 138553498501216) (lf 1630343) (lf 1630343)) (lf 3557187603) (lf 123709622509781) (lf 3162383)) (node (lf 99516071190675) (lf 12685058221) (lf 123710025195735) (lf 3277149)) (node (lf 6241361947) (lf 15503777987) (lf 59930565173323) (lf 10200743943)) (node (lf 100617059360931) (lf 13893198023) (lf 729145) (lf 12483625018))) (node (node (lf 918828892453732484) (lf 11363464596172608667668) (lf 12765570287955625000986) (lf 3195163)) (node (lf 47832447000599) (lf 11732696719070832476190) (lf 9371954918371161129118) (lf 3391859)) (node (lf 6375612447) (lf 114362498449544) (lf 8389500973) (lf 1966087)) (node (lf 10994520702001000833058) (lf 16175079633) (lf 208915598770236) (lf 15436513332))) (node (node (lf 1695919) (lf 12282282134) (lf 68725718556749) (lf 3359031)) (node (lf 7895918115861830975622) (lf 12685025441) (lf 141302345474265) (lf 3441021)) (node (lf 10625756950164884652048) (lf 5167996997) (lf 132507192090855) (lf 14228267092)) (node (lf 15906218149) (lf 12544182333624451366932) (lf 1153061708313116862) (lf 117660227125306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215e21c842f1041 0x215c40784331025 0xd140de853690af 0x216e079842490b3) (w 0x1b242ec6270dfd 0x1bdc320485f8c82 0x2186005806d0c32 0x17ca431c3450841)) (q (w 0x159c02f486585a6 0x1c1433f45678ad2 0x18ca33fc6e90ad3 0x2c02886150dea) (w 0x21a630a800a90cf 0x21ae028861b0c69 0x1124212486d8c82 0x21c606f827290df))) (q (q (w 0x1f72439c0ab07f9 0x1baa43ac7af016e 0x88c04048778dfa 0x1b4e38286d290f3) (w 0x151e28885570a8d 0x21e243dc5890101 0x144c0054879878a 0x102230dc61b0c32)) (q (w 0xa9412b487d818e 0xd1429b487f8476 0x220e161830e9103 0x16ca43bc8770ced) (w 0x110421248858b0e 0x22261f283fe910f 0x222e35b86ef0e11 0x96a446c345110d)))) (q (q (q (w 0x8ec447c0250046 0x1a2631686889123 0x1c0a449c46b0bc1 0x225e37488958e0a) (w 0x19ea44cc6fd0d59 0x1ac233dc6b10d9e 0x225c2e0489b8c52 0x227e162805e913b)) (q (w 0x1894450c6eb0b81 0x762452c6ad1147 0x18ac33e48a7846a 0x96c45186768c57) (w 0x22a611a830e8cfb 0x108a455c1bd04fd 0x17d2456c43f098e 0xbb413e48af895a))) (q (q (w 0x9c01188889163 0x22ce37e86fa9113 0x6640f248b58dd6 0x22de23b84008333) (w 0xffa198c331080d 0x172438f48b987c6 0x9c01188b89177 0x22f611a830c9173)) (q (w 0x17c245fc2c30611 0x197a460c4150766 0x1b409986410dee 0x17d41da85f29187) (w 0x197637a865c918b 0x1cb2313c6270dd9 0x101a463c887068a 0x231c39048c98666))))) (q (q (q (q (w 0x109a466c43b1197 0x1b3c32d48cf868a 0x234e2b6805e91a3 0x108a368c6fd0da1) (w 0x222439388d5897e 0x236637e867691af 0x196c31486f10b81 0x23761d485f091b7)) (q (w 0x1c0246fc4b309de 0x1ac635885e10c52 0x1962470c21f0101 0x84089825f11b2) (w 0x1b1a12fc0250046 0x6f43964659912a 0x14ca471c71304fe 0x12c42fa48e5868a))) (q (q (w 0x23a60de853491cf 0x1aba475c2e104f9 0x217433c48ed90ba 0x234e2b588d290bb) (w 0x2332477c56b0b69 0x16ca466c72501ae 0x2332478c5f10aee 0x170c39a48cd886e)) (q (w 0x23d6152829891e7 0x235e45688d70e41 0x188e03686230c91 0x110421146498d8a) (w 0x12a427484010e42 0xc12362c0270046 0xacc38988f7846a 0x17d416782d30e3e)))) (q (q (q (w 0x35c27286130d8a 0x1ba431687030bb2 0x5e437586250d5a 0x1bc4314865b0226) (w 0x8c14488cd0b82 0x1cc247cc5ed0042 0x1c5c47c872b0c22 0x23ee159826291f3)) (q (w 0x22de0138023116d 0x1cdc304872b1196 0x1bac31286ad11f2 0xa2446680d70b82) (w 0x17d416988ba91f3 0x1ab432d81130d8a 0x18b431286290e06 0x8437486eb0de2))) (q (q (w 0x1cac14485c10046 0x1cd4301860f0e6e 0x1c9446680d711f2 0x1c7c15983088c07) (w 0x232a314c2cf05a6 0x185c36084bd1112 0xed4362817f0cca 0x1ab431485f30bea)) (q (w 0x1bac31686250e06 0x13438685c10dd2 0x36c46d811302f2 0xa24466872501ae) (w 0x1c5c30180210046 0x1c844638724809b 0x1bac31286ad116e 0x235a089c2890b82)))))) (q (q (q (q (q (w 0x1bac31286ad088a 0x1c94089872b0b82 0x13439b88f30512 0x2372026c0d7119a) (w 0x1bd43324113874e 0x35c47143b58ca6 0x13602686038e36 0x9401182390cf9)) (q (w 0x18a614588cd0c4b 0x19dc44888eb0e3d 0x18a438d828b1146 0x13606b88cd009a) (w 0x13602680df0c05 0xb7432286d70d21 0x1c14359460380da 0x19de37786b68c53))) (q (q (w 0x1be233ec88b0829 0x1b062ee8691912a 0x1b1631686b30829 0x1baa444c1b10a69) (w 0xb4c47348919132 0x22ee2c385349147 0x13b2463c3370a75 0x6c429d48cb8956)) (q (w 0x235e0218128919b 0x109a46ec5890a65 0x98a471c4c50682 0x6cc0eb48f3832e) (w 0x76a47ec1a711f3 0x10bc45c48ff84c2 0x76410b85349173 0x8d418349018376)))) (q (q (q (w 0x21ee2c5887a9207 0x14ca482c4c50a09 0xb0c13249078686 0x242e228850c9213) (w 0x16ca486c18b0251 0xc2a487c58d07aa 0x16d2488c16b02e6 0x15402b80910aea)) (q (w 0x24562c585b29227 0x15d248bc39b0669 0x24661cf805f0936 0x227a46ec34d11b9) (w 0x6f40ec489f858e 0xc7c1c883349237 0x247637a869e863f 0x1b6248fc87b0a65))) (q (q (w 0x1b42be86470d86 0x2486176830c8db3 0x1dda491c2a1061d 0x155c2ee49259242) (w 0xb3c150830a924f 0x185e30b88689253 0x1e0a434c32506bd 0x6f43bb492b888a)) (q (w 0x1702497c1d9125b 0x18cc02849318516 0x24d60de82829267 0x24404786011109) (w 0x23414389248c03 0xe0c1b54885811e 0x1b21b5c54d0a92 0x1bdc30c454d90da))))) (q (q (q (q (w 0x21b612085bc8c33 0x138a49bc5570bbd 0xfb430b49398b8e 0x24f625885f09277) (w 0x23c04581db0edd 0x25063058796927f 0x250e20a833706bd 0x14ea4a2c1c30a6d)) (q (w 0xa2449749478386 0x13ba497c08f0116 0xf8c1fe494982f6 0x25361f183fa9297) (w 0x105a4a7c5770b5d 0x18a4374495181be 0x234144892492a7 0x24bc3c74925811e))) (q (q (w 0x170c27149558ede 0x15c0298463094a 0x1b7a4abc07300de 0x12924acc6b50dfa) (w 0x15c02984a7097e 0x234441495b92ae 0x3cc0944883811e 0x256a4afc76b12bb)) (q (w 0x257a4b0c4f51106 0x257e046808b0516 0x258e046808b12b9 0x2dc452c8a507f9) (w 0x258c3b589658876 0x24324afc46712be 0x2440458363083e 0x1ddc14389650ed6)))) (q (q (q (w 0x25843b984f312be 0x255c25f878707ca 0x1a0a279c4670efe 0x2586384895f8dde) (w 0x1daa4b1c0b704b5 0x170414483630892 0x76449680910116 0x10e43c7876f068a)) (q (w 0x18b4374808f0116 0x17a42d7462d8e06 0x17a6048808f0b66 0x1e7c31685f10aee) (w 0x12a4279878b0f2e 0x13ce4ad89570efe 0x13cc26384d10941 0x13ce02b805312ae))) (q (q (w 0x128c316c6010f1d 0x14c02b84c709a2 0xd8c1a2884489a3 0x13cc048808b0882) (w 0x125426f44d189a2 0x13cc039806f091e 0x118e23184de8e07 0x24b6048808b06c9)) (q (w 0x17c2231c4f508c5 0x17824abc5dd0d22 0xa842fa895b8d22 0x234186830f059e) (w 0x1bc2314965811e 0x2592231c4d100e6 0x1e6c3cf84a908ce 0x118e23184d10e06))))))) (q (q (q (q (q (q (w 0x1bc270848509c5 0x134623184f300e6 0x1bc247849509b5 0x118e23184f300e6) (w 0x244a247c6290d8d 0x23c2d98581011e 0x134423184f38122 0x118e3cb84d10bf2)) (q (w 0x1782268c91b0f1d 0x3340954581854a 0x13443b746c78ed6 0x1c0e1f5895089a3) (w 0x1b32489c5550b5d 0x24bc3b746cd8d9e 0x196632c84ec925f 0xc2c4b3c60d0f2d))) (q (q (w 0x23449887730586 0x25a647382cf011e 0x1af422e837d0799 0x1a8c4b486eb0dfa) (w 0x44c036863f0dea 0x20c27684eb02f6 0x17c410783eb0e7a 0x250a0bdc8e7095a)) (q (w 0xdf6048808b0d6e 0x1bbc365870902f5 0x10ac3c183eb06fa 0x11043c584ad0ed6) (w 0x1e7a0bdc40308ce 0x128c227817b0b86 0x1e1c02980570942 0xdb428c85bc82f7)))) (q (q (q (w 0x185434f82910016 0x18cc2e786f50ef6 0xeac18b809b00a2 0x117c1c1813d03e6) (w 0x1e6c2ee85e108ba 0x1cf4041870f08ce 0x1bf436f86bd0df6 0x1acc20b84150dd6)) (q (w 0xfac21586e90e0a 0x22c1af437d8f0e 0x1acc20a83370122 0xc9421586e90e0a) (w 0xdf424a877f07f6 0x170437586fd0d5a 0x1e1c1f5842b08ce 0x220c3b9437d82f6))) (q (q (w 0x100e27f88850707 0x129422689250ed5 0x14c02b837d0806 0x1e6a1bec17b09fe) (w 0x13fc233840392ca 0xa2c1c1461582f6 0xe0c228876a8707 0x1e7c0bd84ff0c2a)) (q (w 0x150c2de438386fa 0xdfc098836d052a 0x150e4a583fb0276 0x150c3bf84950805) (w 0x190437b865f0d42 0x59418b809b00da 0x105420b820f0766 0x117422f85f10bea))))) (q (q (q (q (w 0x1af436f87090d66 0x1bf437787050d5a 0x170437586ed0dd2 0x119c1be879f0706) (w 0x13fc215873d0106 0xdf60bd878707d6 0x1b21c1c44b02f5 0x170c25244038c86)) (q (w 0xdf425b879f0706 0x24ac3c3805300ae 0x123c20a417b82f6 0xe0e44883fa86fb) (w 0x14d2247c5770be5 0x15fc3c944ff836e 0x23c2aa85570b5e 0x48c3b545438122))) (q (q (w 0x105420e843701ae 0x177437f86ef0d6e 0x1e0c25b83eb0a86 0x181419b83450f3e) (w 0x10143cb878f06c6 0x1e6c0458467125a 0x15c251850d0f0e 0x2440bd808d00a6)) (q (w 0xcdc1b1440588c6 0x1c2437786b7082a 0x18042bb879f0be2 0x5ec048808b0bd2) (w 0x1e1c25583eb0f1e 0x101424a878b0866 0x10144318782880b 0x1e5c0bd84630f1e)))) (q (q (q (w 0x12944a0850c880b 0x15c0bd84050942 0x118c048808d00a6 0x1016167830a82f7) (w 0x5ea20ec6950d0d 0x18443cb45e98b8e 0x1856222850c8c03 0x118c048808d0c02)) (q (w 0x190e22088628c67 0x17a431984a70f1e 0x1e0c231805300ae 0x15e37786ae80a7) (w 0x195a253c23b04ad 0x1b407286450dae 0x197e2e6817a8c67 0x1a1e2de89590829))) (q (q (w 0x254234fc6f50c7d 0x210a356c86d12b2 0x8e43f446af8a22 0x163c2d946b38476) (w 0xf4470486d8456 0x1b7e36f85bc910b 0x20dc448c5cf1001 0x17342ea880c91c3)) (q (w 0xbac077827c925b 0x98c0a980d29287 0x10b44a6495984ce 0x13bc1d2841492cb) (w 0x126c02f4969895e 0x127402f44998932 0x12ec2fa496b893e 0x504276496d85b6)))))) (q (q (q (q (q (w 0x1bfc365847d0bc2 0x16c02c857292df 0x25c60de827a8ae7 0x15c234dc6f50d35) (w 0xc122b7c56f00ba 0x15c614387d70566 0x1bb437787090be1 0x15541ed85ae92e7)) (q (w 0xad440d85df00be 0xc1430682a1056e 0x25d63bf8723061a 0x18444bbc3df0b65) (w 0x25ee1f5881092f3 0x25f615982b701a9 0x25fe13d81bd1029 0x10dc3d480431219))) (q (q (w 0x2606407842b10ae 0x10c0c584510251 0x5a40a4818c9307 0x26161ec85068293) (w 0x108407883bb0101 0x7641b181bb084a 0x261e1a284490086 0xc1448f816f0851)) (q (w 0x5bc0c6491f868a 0x2626183830d056e 0x177a4bec0a312f9 0x177237dc6fd0df6) (w 0xcdc299498b88d6 0x263e0218120931b 0x15dc2f788c70835 0x4ac4be83089323)))) (q (q (q (w 0x10c4c184510316 0x1a66373869892fb 0x5fa30cc6190015 0x10408781110166) (w 0x1b5c37a86690c5e 0x12e403686450c7e 0xe642d9417f8962 0x11ac40843998b5a)) (q (w 0x12dc1f584148c5f 0x144361863a8c7f 0x264e2dd82748c77 0x9624cac14504b1) (w 0x17d2059c0b3055a 0x266616d8997896a 0x266e107820d04e1 0xab4155847b00a1))) (q (q (w 0x17824cec5df0bba 0x268623e899f855a 0x17a34fc69f00d9 0x4324d1c5630aca) (w 0xfac407410d815a 0x1bee37d86ea934b 0x215c27683eb06f9 0xcdc1a28179101e)) (q (w 0x11ac40a8533060a 0x15dc2ea8811095a 0x204c306881b046a 0x2064303881d0c22) (w 0x156c2ac805086fb 0x190437b8635133a 0x18d64d0857900da 0x215c40a834506b5))))) (q (q (q (q (w 0xe7437685c10856 0xf6c37f85af0dde 0x15c402f857712ea 0xdf415b8303056a) (w 0x1c8c40c82350c22 0xdf64bf87eb0efe 0xe6440c4641860e 0x1dfc39182b500be)) (q (w 0xdf42bb8641056e 0x190611a881886fb 0x181c40c437d86fa 0x1b5637e86d492eb) (w 0x215c2f883eb0cf9 0xcdc1a284ad101e 0x204c2ea85331022 0xdf440a88190c22))) (q (q (w 0x19e233ec975103a 0x227449e46798dde 0x204c407885712eb 0x190433e8306933b) (w 0x105406b89808cfb 0x1bbc34186b704ea 0xfac25b85f10e12 0x14cc40781b1066e)) (q (w 0xa1c40a88e50a6a 0x19f415987d70472 0x17542e78811103a 0x19f61be897f0fd6) (w 0x1702341c0430255 0x10f435bc6ff0c4e 0x5fc16c85f2934f 0x1b3c25d87090cb6)))) (q (q (q (w 0x1bb437889730dde 0x203c4c080df0b82 0x4043be87210e9e 0x4063d487eb0ea2) (w 0x1ea448f82891339 0xdf4182818302d6 0x21ec11a897f0fd6 0x1dfc3a888150cfa)) (q (w 0x20643038611103a 0x24dc4d387a882ff 0x204c4ce8817130e 0x181c308857f103a) (w 0x15c43a8877f1032 0xae418183011036 0x25fc3f5817f0542 0x5fe40a867d06fa))) (q (q (w 0xae60bf8641060d 0x17022b8c3450851 0x5ac214465b8df6 0xd144c3818d1312) (w 0xdf43a8877f133a 0x25fc3f58287056e 0x207415c82b30fae 0x5fc18688150b9e)) (q (w 0xd14222835a8cfb 0x6141ec81010ddb 0x5fc40a837d12fa 0x1dfc39182b700be) (w 0x25fc3f58287056a 0x173c40e82b30fae 0x5fc186867d0572 0x20641ed85b5073a)))))))) (q (q (q (q (q (q (q (w 0x1c8c15b805f02fe 0x190415c82b50efe 0x5fe14288708203 0x20215cc04306c5) (w 0xb9443d82e3120e 0x206440a877f0ea2 0xef42da41018202 0xeec2d9437d8b5a)) (q (w 0x61c1874641878e 0x1bee1dc85328cfb 0xc7a391c43712a1 0x24b4470431f805e) (w 0x52604681488ea3 0x6ba0d6c02d0359 0xbc19a41af805a 0x72601e81c8866b))) (q (q (w 0x40a0e5c03d0395 0xf40e341038076 0x3fe01d80fe838f 0x21e207ec03b01f9) (w 0x2340c64879807e 0x11601c8044831b 0x35211bc08f046d 0xac06940d58056)) (q (w 0xae01580d081a7 0xd3a068c09107c1 0xbc48b434f807e 0x2ee01180ba805f) (w 0xf32020c0210081 0x9c19543cd8112 0xce601b83388657 0x39a072c03301c9)))) (q (q (q (w 0x8c05e40e78066 0x5f6043817c817b 0x2a1f0c2870c49 0x187c005461d8c3a) (w 0x2e310800a8c3f 0x142310c63900a1 0x18f402846258c6e 0x18de322806c80a3)) (q (w 0x652036c64700d9 0x19ac0ca46398cda 0x18f636e85bc832b 0x16f2322c6e10b79) (w 0x1b942de46478dc6 0x19ae36786b88b7b 0x1aea31cc6950c71 0x1c1431e466d8e0a))) (q (q (w 0x1a2e37e868a8c7b 0x65234ac6fd0d79 0x1bf436f41958dfa 0x191637786448d73) (w 0x19ba329c6f50ca5 0x1bd4347466f8dea 0x193637b864c8d1f 0x1a82338c6f70ce1)) (q (w 0x1b9c31846a18dee 0x193e373864e8c63 0x188230ec6e70c39 0x1b5c31b46218dae) (w 0x187e361861e8c6f 0x2a036c6c300d9 0x1a4c028400b8d26 0xee01d801e80a3))))) (q (q (q (q (w 0x7a03cc079003d 0xf400f40398072 0xfe01f801e807b 0x7a03ac075003d) (w 0x1d5c00f407780ee 0x1aee3a1801e8d27 0x7a35ec747003d 0x1d2c00f46c38ece)) (q (w 0x7e3b0801e8d9f 0x202009c0130101 0x5c0404015802a 0x2140188040802f) (w 0x11601480448083 0x1a4a01cc0290071 0x1c5435d40818e52 0x1aee38c86bc8d27))) (q (q (w 0x1b3a35ec7390d85 0x1ccc00f46c38e3a 0x9940fe81ac803f 0x104c13a46cf84ce) (w 0xfc01e853a8827 0x1f7421987d88daf 0x10cc21e87aa8dbb 0x1b8607c827c8dbf)) (q (w 0x5562058155080d 0x1b7c41084370f5d 0x1eb406f87ee8dbf 0x137403e84d88dc7) (w 0x137616985f489b3 0x1fda372c5571095 0x155c42746e789ba 0x7060e0853a8ddf)))) (q (q (q (w 0x1e8237ac5570fe9 0x106a37bc7bd0512 0xb0413246fd81be 0xd642d74705819e) (w 0x1c7621987c28e33 0x1ca61dd83c306c5 0x20da399c24104e1 0x1ce6420882b0956)) (q (w 0x1d0e25684b1103d 0x1d0c41684b71041 0xa1c3de47398e72 0xb1c46947438f76) (w 0xf2c0bc85ab0612 0xfea3a3c4eb09da 0x1b2c02b86450a3a 0x17c42bb87cd0e8e))) (q (q (w 0x147623487150ede 0x1c563ed84ab0fb1 0xfea3a3c5c30f9d 0x1d5e23a874b8652) (w 0xeac19c800b0d39 0x1884334400b806e 0xed407243ab82fa 0x56c096812f02fa)) (q (w 0x137435c8706825b 0x1d8628a800a876b 0x1ae23b3c5c51061 0x54040487b8476) (w 0x2063c380170026 0x1e1e044808709dd 0x1f2a470c64f0c49 0x144435c49178b8a)))))) (q (q (q (q (q (w 0x245e2888916923f 0x10cc343898d0f91 0x1ae438385f10aee 0x24b63e8823b07d6) (w 0x25ce16b82d50a99 0x1f1c48b892d0f89 0x1f3c3e187bb0e72 0x24b638385f0922f)) (q (w 0xff24bec2d304e5 0x1b14374497f88d2 0x2606079827c8d8b 0x23941e3817509bd) (w 0x108a4c3c643111a 0x2676221898981e6 0x269e3c6875b0a99 0x26a648b89870f91))) (q (q (w 0x4921f9c3f30c39 0x1e840bc844901e6 0x24c427680ab0e86 0x189c36683fd0b82) (w 0x10e4384870b00ae 0x10e41f2851c9357 0x26ac25685f5059e 0x1f141f28469095a)) (q (w 0x147611d87cf0f82 0x26ae1f383e90c2d 0x1f444d4851d122d 0x245e2bf85328a3b) (w 0x14763dd851d0f8d 0xa62461c2091185 0xf24d4c2590276 0xc2a4d6c0170026)))) (q (q (q (w 0x171c3e749af82de 0xf8c20b451d8a3a 0x26ce21c85c09363 0x15324dac11309d5) (w 0xd344d649b78412 0xd1421249b98386 0x112421149bb8892 0x12c43e180f3137b)) (q (w 0x26fe14587a10952 0x20aa4e0c0f31375 0x66c0f149c387c6 0x39e04d80e68337) (w 0x78e1f383e90c31 0x186a4e2c4b11361 0x14443f0461b8a2a 0x26d625989b4938f))) (q (q (w 0x1994166813902f9 0xc24186869f03f2 0x17c427581790752 0x26043e1413989da) (w 0x1e8409c84b10753 0x189c44a86cd1262 0x160437f86f90e02 0x1d043de84770872)) (q (w 0x176414687c70eda 0xb5416982d7059e 0x12e625c88c09393 0x1d0a460c9c90a39) (w 0x1bfc31389b3137e 0x7824dfc4770b02 0x26fc2fa45458a8a 0x11dc2c086f9112a))))) (q (q (q (q (w 0x1f4428e88c10f8e 0x44c0be84ee9183 0x1c24365866710be 0x272e2af886a9393) (w 0xa6c09980e70219 0x198c32b886b03da 0x13a431b885f04be 0xb5c11d84b30962)) (q (w 0x43a073c2d505a6 0x4360118021009a 0x13ba12fc54103c1 0x26d4089847b0756) (w 0x8cc2da44e98966 0xfbc072841a8a83 0x195e2778969074a 0x13a643584e910bd))) (q (q (w 0x2f404983ef082d 0x7c4274409384ba 0x26842ef84a708f6 0x236444a86cd0b02) (w 0x1bac37486f11166 0xea24b4c2a50b82 0x1e844b489cd8866 0x25a63a087130eda)) (q (w 0x4cc14d81a103c1 0x17c4331866f0c6a 0x2b407386211266 0x129c12c847b03e2) (w 0x23442c089a10bbe 0x22cc46c868b112a 0x170437586e90de2 0x8ec1528969087a)))) (q (q (q (w 0x1db416a82d7059e 0xb4c3de87410e26 0x12c44ce87c281cf 0x27c072499d8952) (w 0x19dc1d9841b082a 0x272c32a89c910be 0x1c4c3b689810f86 0x1ef43d0899d0e82)) (q (w 0x5f432b409f9342 0x195632a866710be 0x193443581f10125 0x1b344c087c30caa) (w 0x1c2438586790cee 0x177c23d809f0be2 0x8ec15285811342 0x26743a087130eda))) (q (q (w 0x24e3e087bd0f42 0x1aa40be83cd09dd 0xb5c31b86230cd2 0x194c072409f85aa) (w 0x106c20a866507de 0x27c46f83b302fa 0x11f44c087c3013f 0x1b342f8813908f6)) (q (w 0x1be43808677112a 0x176414680930dfe 0x1db416a82d7059e 0x1ef43d0899d0e82) (w 0x1e844e687c105a6 0xb3c22a80e70516 0x13b2072c2d30f7a 0x1472326c7010d9a))))))) (q (q (q (q (q (q (w 0x2f2072c8c101ca 0x1a244d4465391c2 0x268437f86f90cf2 0x195e1f0871a8cab) (w 0x1952333c43d1261 0x26da32ac23b054a 0x129c14b85f303e2 0x1ba446c868b112a)) (q (w 0x139c2e0823b0dd6 0xa942c085df08f6 0x19543a087130eda 0x230a273c4b3096a) (w 0xa6414b85f3012a 0x19e4344889504b2 0x12cc27386ff0df2 0x1db411d82a5096a))) (q (q (w 0x782273c6550e82 0x198c099893700d2 0x11ec31d86210cea 0xa5c0f4818f012a) (w 0x129c12c85810532 0x1c1c33c88b30d16 0x195427385f50e12 0x1c4c3b6823b054a)) (q (w 0xa2c4ce87a089cf 0x14a412e46558e86 0x1a22461c0950d13 0x1a4a344c8c3017a) (w 0xa2c34448c3802a 0x7b4327c6250c9e 0x177c14c829708f6 0x22cc34585811342)))) (q (q (q (w 0x17d438487070cf2 0x1db438984e70caa 0x147415280e50f82 0x39646084550476) (w 0x120e24186210d7d 0x442072c0e50f8d 0x1f42273c16502ba 0x26c09940e581ca)) (q (w 0x1a442fa409b82c2 0x58623584ad0b02 0x1f1c2e0843d12d1 0xb5437f87bd0c4e) (w 0xb3c16b82d30d13 0x1f1423581610b02 0x1afe072851d0f8e 0x4e2317c4770c5d))) (q (q (w 0x1db414587a1139a 0x1f1c3e284ad0e82 0x1c043de88950d9a 0xb5c16982d50df2) (w 0x11ac0b08581059e 0x176435f87c70f8a 0x396072828d0a3a 0x1f4209cc4331055)) (q (w 0x5435d40e581ca 0x14763b98013002e 0x153235dc55f0bbd 0x13ac4da82a7070e) (w 0xb5416b85e10bba 0x3943dd46bf8bea 0x1dce120897c81cb 0x230616b82d510bd))))) (q (q (q (q (w 0xa9c2ef81ed052d 0xa8e151899491bf 0x238637886cd0f0d 0x1702151c23b0545) (w 0x6fc13d48e191c2 0x5f431b8668837f 0x25a60e285348cd3 0x1f3c072860d0f99)) (q (w 0x25f61a5853281cb 0x21c2463c1b1118d 0x22d42c0499585a6 0x1f224cec4771366) (w 0x17d43e184a90c86 0x1f0422a80e711ce 0xb5c34440e7933a 0x5842c084dd059e))) (q (q (w 0x39c3e2846b095a 0x14a42ef40e781ca 0x1c1c33c88b310fe 0x39415280e70e12) (w 0x19dc366809e81cf 0x10cc04986ff0e02 0x11ec23e89810f86 0xfd43d087410eda)) (q (w 0xb5416b82cf0be2 0x13c1e6409f8bea 0x1a7c33286a302fa 0xb5c4da84eb09da) (w 0x16fc027c5f505aa 0x27c2c087010d9a 0x1d043b682870e86 0x24a04fc6550516)))) (q (q (q (w 0xb5c16a89810e3a 0x24e1fa87a1059e 0x24c46f864f0531 0x16044d085df08f6) (w 0x1c1c33c88b30d16 0xa9411d809f0e12 0x1db4143828b0e86 0x39c07283f50e26)) (q (w 0x1b344df804e8127 0x160437c8701112a 0x24c3e084770872 0x39c145876d0e82) (w 0x1052027c7c701ca 0xfb420a409387c6 0x39642e8258813f 0x101a073c19304bd))) (q (q (w 0x18c4312417d8882 0x97e32685808327 0x13e3dd804f0fa1 0x11f4154c2a90bc1) (w 0x18c6222886285ab 0x1062326c3eb123d 0x1022327c0370066 0x2442864655892a)) (q (w 0x118c2874665811a 0x118e332808d0122 0x26b2332c14d0a1d 0x18f233cc4c9098a) (w 0x192425e46898c36 0x1926344885e897b 0x1422344c3e30f81 0x226c323471d8316)))))) (q (q (q (q (q (w 0x218e233858090bb 0x78246fc3390831 0x26c20f4c18f03d2 0x21dc12c499d885e) (w 0x21de21d80b71262 0x117a4d4c2330b61 0xf7428749b787ca 0x24161eb8904937f)) (q (w 0xea4e4c57f0a69 0x5f24e5c015002e 0x10c1b0417d8666 0x2b411f8258939b) (w 0x9cc1058274815b 0x96433d83fc939f 0x1ae233dc2a508de 0x1aea4e8c515047a))) (q (q (w 0xdfc19546bb8556 0x10d425786fc86ff 0xc7618e834e895f 0x16f24e9c3df06c5) (w 0xb2c02f49d5883a 0x1642ba42c98592 0x33413242cb80b6 0x275e21f84088aeb)) (q (w 0x13b24ecc1ff04c5 0x1be24edc46902f2 0xc9c43349dd8c7a 0x145430b43298652) (w 0x8d40ed48678a26 0x1002014c029005a 0xfea016c25b0a5a 0x100644c86b90a42)))) (q (q (q (w 0x96a290c57f11c9 0x10042ee43f987f2 0x266c2f944019166 0xba4140452d85b2) (w 0xa9432d499b8372 0x51c0a1894a93bf 0x21de145887693c3 0x1ba24cbc2d7132d)) (q (w 0x2dc33d49e38c7a 0x188434682ae8cf7 0x27962b48274855f 0x26ca33dc3e50cf5) (w 0x10bc2e049e7916a 0x27ae306890293d3 0x96a4f6c51f04b5 0x226c31583ff0a56))) (q (q (w 0x7a295c6470b7a 0xa4008800f001a 0x17044a984188053 0xb6c06d82728b7b) (w 0x9cc0b385f481b7 0x15e434f416785b6 0xa6014869284e7 0x18ae2fa88c50979)) (q (w 0x14e2349c3270c39 0x11bc1fe489b8376 0x11bc2f049ef87ca 0x27ce218895093e3) (w 0xe9e27883a70799 0xfa612283e90d71 0x235210fc21f0391 0x17d246ac0f3088e))))) (q (q (q (q (w 0x10620aec15d02be 0x12ac20b415f87c6 0x12dc2fa49f587d6 0x27e61eb85aa93ef) (w 0x27ee1f584b7082d 0xa24fec59f0a15 0x36008800f001a 0x96a007c0fb04f9)) (q (w 0x25c2008c1a1047a 0xec420b402985c2 0xf7c1af425b8832 0x170c13f82f68763) (w 0x28060a6826493ff 0xb0c2e489ff060d 0x6b413149ff8c1a 0x1dc4ff82350466))) (q (q (w 0xb0c03a803d0076 0x5440c649ff801a 0x170c2e482f69407 0x281e0a6830a940b) (w 0x7a500c2c31401 0x12dc2f849ff93fe 0x159e00685669413 0x227a02fc00d00bd)) (q (w 0x34469489f801a 0x2466006891891a7 0x268a4acc00d12b1 0x3424c49a3801a) (w 0x25ae006896a8933 0xfa36bc00d0dad 0x3401e403f801a 0x1e60068078807b)))) (q (q (q (w 0x1d201dc00d0075 0x3403b4075801a 0x26b600689ac80ef 0x272a4dcc00d1371) (w 0x3433c49cb801a 0x3600682c88cf3 0x1e5a04fc313013d 0x15dc46642c98c5a)) (q (w 0xf7c308850e8c5b 0x183411a85b49417 0x4c00b86c2941b 0x14da507c777002a) (w 0x1a3c4994a11867e 0xb7615282ab05ba 0x284e1ef844b0a09 0x186c09882470d71))) (q (q (w 0x100c42f86630c3a 0x25409d820f0c6e 0x26dc2fa83af02c6 0x19e230dc69508ba) (w 0x14cc21085370b16 0x89c48a4679803a 0x5d427a84c5141e 0x125c446864300be)) (q (w 0x1bb433c839b005e 0x1ddc1a2844507be 0x283c2c588e4844f 0x22343218175098a) (w 0x14e410985ae89eb 0x13141e44a158b16 0x5ac2134a178b12 0x285c50784c90a0e))))))))) (q (q (q (q (q (q (q (q (w 0xcd418f839d142a 0x1bb4113867909ea 0xf7c3bb8345088a 0xfc61f883f2844f) (w 0xfce1cf815700bd 0x88c17b807d0b31 0x19e629186b889eb 0x17c420a83b30671)) (q (w 0x6c06946ed8962 0x9fc10f827c941f 0x104e2dd8412843f 0x98a50ac2350b59) (w 0xc142e982110332 0x9940a5814d053e 0xd920ccc2e100b2 0x1022108c363063a))) (q (q (w 0x28c081431d819a 0x21c250bc12b0252 0xf32340c6b90d02 0x254c4f446a58d4a) (w 0x99c05189589433 0x5ee244817a9437 0x1cc037840f1271 0x2340bd850b0592)) (q (w 0x2504231892b0122 0x234222850682f7 0x14e02987830122 0xfec2f883270c35) (w 0x1bac3748899112a 0x11bc1f285c1114a 0x131c25f879f0102 0x1c3c03980530952)))) (q (q (q (w 0x1cf4041807100de 0x10ec3c1817b0f36 0x1e3a029c76b12aa 0x225425c40838a86) (w 0xb3c24744b98c52 0x23c046830d12f2 0x1782247c6010f2e 0x123c38388b31246)) (q (w 0x1804047808d08ce 0xffa0bdc17b0f36 0x22c2e0810910d2 0xf8c3b584310122) (w 0x189c20b8415066e 0x10c438480570cee 0x142c25483e30ed6 0x244046860102f6))) (q (q (w 0x142c25488f100a6 0x23c046879702f6 0x1e7a0bdc6010122 0x142a247c17b1162) (w 0x35c24745438cbe 0x10c44a884170eee 0x18a402983e30ed6 0x2342a1448f8dd2)) (q (w 0x1e7c24784a90122 0x1702048c60102f6 0x14c2188091124a 0x5ec3cf86010ed6) (w 0x24624085e080a7 0x14c228860108c5 0x17d40b2841680a7 0x1dfc225846282f7))))) (q (q (q (q (w 0x6ba029c60100a6 0x10c60ed81d9032e 0x22c0ed819703b1 0x65c0d64463811e) (w 0x150e2358926891f 0x1342300c42d1389 0x6ba047c08f0116 0x11dc2ee446388c6)) (q (w 0x197e4ad85f289a3 0x5fa015c01b0055 0x259c2f5417f8472 0x179444145e98bd2) (w 0x1e3a2f4c2c30bd2 0x1c3e2bb878311ca 0x1e2c3bd88651146 0x23c3bb473d80a6))) (q (q (w 0x1c3a39ec73d011f 0x1e2c16785f311ce 0x23dc3b7470f80a6 0x23439e82b30e1e) (w 0x20c2ee470f8f2e 0x1e5c38787071166 0x1e6c029878b08ee 0x20c3cb470f8bd2)) (q (w 0x10ac21e86c68107 0x14c3c5808d0116 0x1e6c04185dc8d8f 0x1e5a041c8b30bd2) (w 0x24dc150876f11ee 0x17542e882f70f26 0x22cc2f6808d04d6 0x1e2c041846b0102)))) (q (q (q (w 0x1cc2f4879b00a6 0x14e047806f00e2 0x1dac066844f0255 0x1bac2e0878f125e) (w 0x1c3c3bf86c700a6 0x24fa029c08d0116 0x14c02a876f08c6 0x156176827a80a7)) (q (w 0xcd2037c23904e9 0x13cc3cf4071803a 0x1a0a039c79700a6 0x9ea040c44f019a) (w 0xb240394083836a 0x1e5a039c0530f3e 0x1cc029879f0c0e 0x1ce21989f480a7))) (q (q (w 0x1772045c2a50bbd 0x87a046c47713ce 0x23e4ac8a1b0032 0x87e256846b09d5) (w 0x1cca164c47712c9 0x1804414446385a6 0x26b2279c81b10aa 0x14c44245e9802a)) (q (w 0x5c00a86d68d8f 0x1b5e48380530026 0xee61b083b906c9 0x39a0cdc2190335) (w 0xc541bf40e783da 0xdfe21f865483db 0x2a18dc31b0ec1 0x1cb44d3400b862e)))))) (q (q (q (q (q (w 0x19a60438668862f 0xb7233dc23b0cf5 0x14c2f442dd855a 0x1c3e07d84228bd3) (w 0x76239ec2210bd1 0x10c0ed47618086 0x1dbe0b988788ed7 0xd841b183950669)) (q (w 0x108a3bdc34f0eef 0xe3c068477f81e2 0x11bc41643b7876e 0x272a317c62f1026) (w 0x4d23c1c0530026 0x27742ee4135814e 0x1f4a3c7c3e30f17 0x1b623c9c7d50482))) (q (q (w 0x17c422e820f075e 0x1e5e44a866d0bea 0x17da3cdc22d0b59 0x75a2fbc6b90e0e) (w 0x6e413d479f836e 0x6244d185b08fab 0x1d2434c05309f6 0x90413b488381d2)) (q (w 0x3dc03a427785a6 0x2216119830e81ef 0x147617882ef0a39 0x1902478c18b0a19) (w 0x184450a4923846a 0x24ae14487d2924b 0x1772497c3410841 0x5c409a493988de)))) (q (q (q (w 0xefc1908378826b 0x124c24b805e82e3 0x112c204432180a6 0xcd402e81ae86f3) (w 0x71a1dfc01b0032 0x28c07e493f8442 0x14dc3b785349283 0x230a3b7c05304fe)) (q (w 0x27f2461c053002e 0x112407e459d8b3a 0x249a07ec4210852 0x324132495588ee) (w 0x27dc21b889c92cf 0x26b60fe81ae934f 0x27162e185c7106d 0x17a4e5c4430815))) (q (q (w 0x12460298491091a 0x22ec29983430d8d 0xd0c29c49dd8b0e 0x27a250ec58913fb) (w 0xaba4f1c3e313c6 0x14c2b34a1f83e6 0x17e029805e8acf 0x11243cc05310f1)) (q (w 0x14c44f404580a6 0x234e02988d2913f 0x268a48cc0531231 0x14c24c49a380a6) (w 0x25ae029896a8933 0x4a00bc053002d 0x14c00a401380a6 0x26e602989b8802b))))) (q (q (q (q (w 0xfca006c0530019 0x231436c405380a6 0xad402f43f38be6 0x69c13142b5856e) (w 0x1b6624b89a2856f 0xbd4510c1c504f5 0x288e0de805485eb 0x289616082bf00bd)) (q (w 0x24c2230c46f08c1 0x15ec1394a278876 0x16542cb878284e7 0x113419084089453) (w 0x28b60fb82369457 0x28be29a81c50dad 0x155c518c8b31315 0x1640d64a338dd6))) (q (q (w 0x6324acc95901a6 0x163439e4a358582 0xd34009803e946f 0x181c2ff4a398696) (w 0x162c3c14a3b8b0e 0x5451c4a3d8b12 0xba43c1827e9473 0x1af251fc2eb0d8e)) (q (w 0x16c2520c013002e 0x1dbc4b84a43842a 0xba451c4a45837a 0xa0a51cc34d05d6) (w 0x27f2141c0fb05d6 0x110449749fd8b2a 0x29260798280948f 0x108a525c65d0261)))) (q (q (q (w 0x1e0a526c0f3088e 0x190c44684d709aa 0x29461a28538949f 0x9a24e5c0cd1395) (w 0x25ac0068a538356 0x272c06684090736 0x1644472400d8886 0x10c228812a8887)) (q (w 0x242e1ef890a8257 0x1e7a52ac39b1449 0x28944b3479f834e 0xe3c1914a5780be) (w 0xc3252cc32d06be 0xe6c2874a5b85d2 0x18444df4a5d872a 0x290600a8a40937f))) (q (q (w 0xb3252fc61111e1 0x1532530c05b00ba 0x4e44204a6383e6 0x2104164881c8273) (w 0x12c441e42c99056 0x208a532c853104e 0x20fa533c8390962 0x29a642a88290962)) (q (w 0x29ae3ff83e30ff9 0x209a536ca2504c5 0x23d2537c81907c6 0x18442d848f58476) (w 0x29ce37285de94e3 0xfa53ac511100d 0x10843c180f9068e 0xa1c3f343478846))))))) (q (q (q (q (q (q (w 0x4343884a778ff6 0x29e612089e28e23 0x29ee41f84331051 0x290a53ec07f05ed) (w 0x28941324a438446 0x23c630488f094ff 0x2a0621d842f0f55 0x20a253ec07d14f9)) (q (w 0x17a541c81b07c6 0x8541014a858916 0x8b42d842038436 0x202c16987f88437) (w 0x2a2616987ea950f 0xa6a359c6b30f25 0x6145054793854a 0x2a3604587dc9517))) (q (q (w 0x226a547c1ab04c5 0x16043f14a918b2e 0x6940ce4a939012 0x201426e87f2952b) (w 0xa1c14587a4952f 0x2a6e23b88389533 0x203a54ec0a30075 0x281a54fc82108ee)) (q (w 0x223c38b415382a6 0xa6410381e0911f 0x10dc3d441e18536 0x4ca503ca81101e) (w 0x12c43ff4a8182c6 0xf41404aa19006 0x32c2044aa38076 0x270e4e1881c954b)))) (q (q (q (w 0x202c40184770ff9 0x1b9e3738808954f 0x2aa62f487830501 0x211a555c44d0639) (w 0x11dc41e4a9b9536 0x2a7c4144aad90a2 0x2abe54d8814953f 0x205a558c6011045)) (q (w 0xacc2ba4ab388ee 0x2ab65568818956b 0x2ade1e183c70a75 0xf414382810d85) (w 0x181c10d42818076 0x15a4037421b8b1e 0xeec1e385b08d87 0x2aee06f806e9573))) (q (q (w 0x213255ec557100d 0x2acc41d4abf8a22 0x1fc423b87ea9567 0xfc01d84269583) (w 0x2aa64a18aa89587 0x297a562c4b9062d 0x121c5424ac7888e 0x1b0636085f2950b)) (q (w 0x2aaa564c58d0bfd 0x8ec14b4acb890a 0x3ac01d4acd854a 0x202443287f6959f) (w 0x2b4e51f827c95a3 0x141256ac33d007d 0x17aa56bc3df088a 0x62c4854ad98c16))))) (q (q (q (q (w 0x178256dc6111217 0x24256ec48113c2 0x1a8c1e64091855a 0x25ca56fc4ef0d47) (w 0x10f43b44ae185aa 0x217c1e6894895c7 0x146028886b0d52 0x177a1e6c6111151)) (q (w 0x2a3a354c55f054e 0x15742ee42bb8576 0x2894183494988f6 0x2b82572c2350c22) (w 0x9541ff4ae18d52 0x22404384f084ab 0x200c11d87dc8113 0x20c3708aa295cf))) (q (q (w 0x2a8e00c80d28dc3 0x2ba62b682c50bd5 0x21a6116858510d1 0x26ba575c23b0c79) (w 0x113c18e49af82ee 0xc3c0c388d2863b 0x992576c60d0bd6 0x15d20a6c14d029e)) (q (w 0x272e4e5831d14aa 0x295641f843d0f6d 0x2bbe41c84331045 0x1e8a43dc87b1259) (w 0x204a496c7dd087a 0xea578c43d0876 0x4c4614af381da 0x2bd60c4850a9187)))) (q (q (q (w 0x20a2426cab31099 0x17fa57bc81b085e 0xc1257cc58f05de 0x5cc0944afb845e) (w 0x15440ce412982da 0x1e3e23b878e8aa3 0x1f0a544ca890ff9 0x65c01e46898d12)) (q (w 0x2bfe30087c295fb 0x99242ec85d07f5 0x34a439c5bb10e6 0x24f2052c0a50296) (w 0xf2c1ad414b8aee 0xfbc49d493d866e 0x2c0604a81e09277 0x1f52029c20100a5))) (q (q (w 0x181c57c47d585d2 0x2ba63068ae895f3 0x1e4a0e2c1c51371 0x13f443447938476) (w 0x21a6227812689fb 0x142376c4330dd9 0x8c30d40518f0e 0x1afe3c386be8c37)) (q (w 0x11820ccc2bd0331 0xb044b342bd87ca 0x21a6021886888c3 0x186a31ac57b0c69) (w 0x60c186461b87ca 0x23be1ed88ee92cf 0xae622883df0571 0x26e63dc89510ff5)))))) (q (q (q (q (q (w 0x76c0eb82130395 0xed612083b49607 0x16d2582c5d114e5 0x90c3494b0787b6) (w 0x3942f04693848a 0xc1c0a7818c81cb 0xe540684b09861a 0x762585c36306c2)) (q (w 0x3ec3c14b0d8456 0x2c462ab87e0961f 0x8ac589c1b903b1 0x1edc14289628457) (w 0x1fe411c87e50ff2 0xec21442858fca 0x1e442a64963807e 0x2c222a6c72f0eba))) (q (q (w 0x197a397c22d05d2 0xf1429b465f8aee 0x1cf429947918a6a 0x8842cc4b098a6e) (w 0x14d258ac5370a66 0x14d210cc219043a 0x87658486c710f2 0x1f9c3fd817f0f71)) (q (w 0xf1c299417f9056 0x84c29a48798786 0x256c2f84213842e 0xd261a48532842f) (w 0x29ac3f489f30f4d 0x1b3a4adc7ff0ffa 0x544204495992b2 0x29ae0c1830493e7)))) (q (q (q (w 0x16ba546ca8d1005 0x2c5e11881db03fe 0x76a4a7c3cb129d 0x1c72118c2310356) (w 0x2a0414d471d889a 0x2c6619f83229503 0xe161c4838509d5 0x24ae54c892b0f45)) (q (w 0x1f943fc828b1575 0x8aa55dc8290f6e 0x113c4e64b1b8086 0x2c76501830a939b) (w 0x2baa58fc1110ed1 0x41c3344b218a22 0x53c1664b2382b6 0xc3415a8a250402))) (q (q (w 0xe94591414f860e 0x267432784eb09da 0x1b344b7894b0126 0x1bc431388990c52) (w 0x11dc1f186eb0dd2 0x193e0198632874b 0x1002343c5110d0d 0xcf407e494b8482)) (q (w 0x2c8e21c883881fb 0x96a07ec01b01f9 0x96e34f861701c2 0xdc019815f0ea5) (w 0x2c9611c89e282bf 0x187412d80e1139d 0x2c9212dc6251266 0x2c9e2888b25850e))))) (q (q (q (q (w 0x2ca63fb82870fc5 0x2cae3b581970395 0x22ea4dec0f11379 0x10e43d74b2d836e) (w 0x209a578caf10f52 0x9c2597c819085e 0x4cc0f042719112 0x2cc60ef854a9113)) (q (w 0x2052599c2890b81 0x143259ac83d0872 0x296259bc3bd078e 0x60c4c74b39867e) (w 0x229c4294b3b81d2 0xb2423b86b0967b 0x11241928841103a 0xd8c1af8451089e))) (q (q (w 0x6ec52083cf0686 0x29fc42a82a1167a 0x10c59d890904ca 0xd7c1ed88529483) (w 0x1af419f8a7f065a 0x1af6021879f1482 0xd3e1a7801b0205 0x29061ce85b51089)) (q (w 0x75a53fc3991089 0xec08181a7036a 0x2cfe11a8844967b 0x72c03f807b069d) (w 0x1e0c19d8b3c869f 0xd3c4a180eb0372 0x2cfc0ec876b032e 0x23f43c14b418086)))) (q (q (q (w 0xd0419e80f10076 0x23f60218b4101da 0x294e5128a5300bd 0xd8c1b08187072a) (w 0xc125a0c0430d06 0x1ec11481d90d8e 0x9e40e54b4380fe 0x9e65a181d9060a)) (q (w 0x2d1631784691069 0x16bc0ec82210395 0xd7c1ce8845046a 0x21141ed88fd034e) (w 0xd7a5a3c04301d6 0x211402183db11fa 0x69c5a3803b065a 0x1dac0cb8279144a))) (q (q (w 0x46c02182350ec2 0x18bc2f048fd908a 0x3a45088074968f 0x1b5a4fec9fd0f06) (w 0xc3c18285fb05e2 0x46c5a189fd039a 0x17ee47e80430f3e 0x209a508ca290dad)) (q (w 0x19dc419883d13ea 0x28a64288b470dfe 0x284417881751476 0x173406b81d90376) (w 0x8a40e689fc9423 0x17ec15082c31422 0x1e7c22784510856 0x17ee22488fd0086)))))))) (q (q (q (q (q (q (q (w 0xa8416182351451 0x17342fd82690ed6 0x464228842b01ae 0x11922fdc449089e) (w 0x8a4514878310f2 0x1c624fec0d7046a 0xbdc1868613147a 0xacc4fe81d90376)) (q (w 0x99418f842b0542 0x2cec07580a71212 0xcb41ce839b0076 0x46c224844f08a2) (w 0x23f42fd80430f3e 0xf3c1af40a78232 0x73429b431f8686 0x1d4182833f0e33))) (q (q (w 0x2d0c3c180e902e6 0x10c3cf811b04d2 0x1d24fec11911fa 0xc7a508c0e91672) (w 0x29e47e8043014e 0xc3c1af83d50c25 0x40c00d8909066a 0x24043c183431236)) (q (w 0x1c64134401b944a 0xd0c0538a250036 0x112422784510f06 0x24042fd81190236) (w 0x289200dc04311fa 0x6c03e89fd1422 0x6e02188fd0f3e 0x29e5128afb00bd)))) (q (q (q (w 0x3241b18361072a 0x60c03a8683067e 0x1e7c00d80e902e6 0x239408140e98086) (w 0xd8c05f83bd11d2 0x3a43c183431682 0x3a600d80431202 0x289402f822f04f1)) (q (w 0x1dda08cca9d065a 0x23e400a8b3d0682 0x2c4a08dc01d034e 0x1e0c08182798452) (w 0x4641b0833b067a 0x32408a811b153a 0x6c02180cd017e 0x107c4b1410381d2))) (q (q (w 0x6e41a780ed067a 0x8a43b581d9034e 0x6c5a080e90086 0x46659f81d881db) (w 0x2cf400c80eb0396 0x3b43c183410676 0x6c02181031682 0x23dc42240ed81d2)) (q (w 0x3bc581817304c2 0x60c341804301d2 0x1dea081c0ed0036 0x60c0408103003a) (w 0x10c076807d01e2 0x98a00dc0e90036 0xf8c40f401d8586 0x2d141fe408187ca))))) (q (q (q (q (w 0x254c4ce40e98102 0x3240c3868281db 0x46e19683608207 0x6e60d5822f0ed5) (w 0x173427041cb80be 0xef6212834f89b6 0x136e0d388f90029 0x235c0c1890d0779)) (q (w 0x136c56a80430036 0x49c05f890d069e 0x6c46b81830086 0xf21dec0430e52) (w 0x1dac1b181970676 0x10c11a83d503b2 0x10c09380bf108a 0xf3c0e544e18036))) (q (q (w 0x40c021834306c6 0xcf456141cb89c2 0xf6c42244e1884e 0x84458181ab00be) (w 0xfc19f80171336 0x72c0c184db09c2 0x49c05f8103077a 0xfe00d88d70086)) (q (w 0x2c2c1ca823100bd 0x1dda2fdc21106c2 0x49c0668901002e 0x6c46b81830086) (w 0xfc2fd803f0396 0xef40e584db09c2 0x40c46b80bf0306 0x6c0218127121a)))) (q (q (q (w 0xd7c196803c807f 0x10c11a83db0ec2 0xf6021823100be 0x40e02184db108a) (w 0xf6c2d7839d06bd 0x8a40ec873d108a 0x40c05f801314a6 0x2cac0ec41038086)) (q (w 0xbac53541cb8086 0x2cfc3b581cb04c2 0x10c0c1812100f6 0x61c4c743bd8036) (w 0x290226dc01b0192 0x72c1af827d05fa 0x294c4c78b3f079e 0x40c03f801b0086))) (q (q (w 0xc3a17ec4db077a 0x22c4130803d0c26 0x7640e5876b032e 0x114400d8043167e) (w 0x136c1de810300fe 0xfc17e811f017e 0x226455783fc8207 0x24c2588848823f)) (q (w 0xbf408f86b485fb 0x208c40a883907c6 0x181c43681ca823f 0x211411a811f1162) (w 0x6c081833706a6 0x112422784510856 0xbfc3b54103807e 0x47e00d898f04d2)))))) (q (q (q (q (q (w 0x9f40e5822114fd 0x136c52982fb0606 0x47c0e6801b131e 0x2ac13281030156) (w 0x40e02181190206 0x20a441a84691195 0xe5c25041199036 0x171c4698aed141a)) (q (w 0xfc2278451046a 0x27fa08fc2c309b6 0xedc1328323017e 0xb0c228835906a6) (w 0x40c08f884485fb 0xcfc196835e8207 0xbf448480bf13fe 0x10c3cf803f023e))) (q (q (w 0x136c0dc805f0206 0x10c59c8102807f 0x7c26d81b900be 0x47e08180430f3e) (w 0xbf608f80bf04c9 0x29cc37c889515a1 0x16542c986bd10a2 0xfc00d88ab0aee)) (q (w 0x47c05f8b3b0026 0xa8402181031202 0x2cec36b82fd0566 0x10c480811f017e) (w 0xe742d7403f8206 0x47e1ed831f0b12 0x2fc01e833f15f9 0x47c2f481830242)))) (q (q (q (w 0xfc11a88a70ed6 0x24043cf81b900be 0x10c00d84db0206 0x1dac0db81ae8037) (w 0x10c00d8235114e 0xd7c2d18532807b 0x14c41a98b16807f 0x48406a83bf007e)) (q (w 0xc3c0948173089e 0xf402c81fd15f6 0x229c3b585e90306 0x10c480801b046a) (w 0x18cc0048338807b 0x1a741f189b1082a 0x5d41a7403f8c46 0x40e28c86b881ab))) (q (q (w 0x20d441f84691035 0x10d44fa411f8c5e 0x2a3c02f412181be 0x6e61098914835f) (w 0x207a109c08112f5 0x155c41842fd8dc6 0x1bbc42a42ff906a 0xce637a87f88607)) (q (w 0x2061098081101d 0x1dca109c9c30b9a 0x25621a9c70912be 0x1ffa1acc6cf0146) (w 0x1dbc13d435f8baa 0x16425143b78386 0x1fec2e687ee877b 0xdb21dfc4b10956))))) (q (q (q (q (w 0x25415e89b7075a 0x25c20040098012 0x94c43386b8812f 0x188432880970176) (w 0x7cc0a1838b1266 0xf944f885dd07f6 0x1e7204bc8b31132 0x28f215ec7850b9a)) (q (w 0xeb64dd88e501e2 0xc1220ac93f0a6d 0x186c2f84435945a 0x9f40e183588947) (w 0x5d421244db84f6 0x2c22270c8791612 0x21522cac41f02ea 0x26122d1c81d08ee))) (q (q (w 0x111446745fb8926 0x3b607689e88c37 0x18be0ba887d01fd 0x1ae2319c5cf1015) (w 0x137228bc3ed0a2e 0x8d44bc46bd8952 0x4c01c81d88dc7 0x8d42f48015002e)) (q (w 0x5c00a8013003e 0x26d433484ec8027 0x5e0fa81d4802b 0x274a00fc6b91141) (w 0x4c46140398896 0x7d62ac85dc83ab 0xaac2ef45e988fe 0xe7420346ef8ab6)))) (q (q (q (w 0x1c6621b85c08deb 0x1dbe3fd8a090fd9 0x17d23bdc43309d9 0x1d223c1c5f1041e) (w 0x1be019803500de 0x223229fc53f08b9 0xc4c1ff479f81e2 0x194a189c61903c6)) (q (w 0x1c00882570286 0x124418e46198342 0x27dc44589fa863b 0x194e1f2878a8923) (w 0x1dca0e3c197038d 0x22542b484dd0822 0x181426385fe8823 0x21f62c388e490cf))) (q (q (w 0xccc445c0cf00bd 0x1fb2450c4070812 0x1372461c7ff0482 0x10dc38148cb913a) (w 0x233e44d81d48e07 0x23e626a84d7068a 0x23f61a28a91149d 0x142a486c4b71069)) (q (w 0x16240ea491587be 0x11bc41b493f8b16 0x6f44e44953903a 0x258e0cd89c892b3) (w 0xad615a82e50615 0x25de11a857f12ed 0x154a4bdc1b11391 0x25da4b1c5d312c6))))))) (q (q (q (q (q (q (w 0xe3c4b149778c22 0x15fc02e85630b5e 0x1ba42dd89e4871f 0xa2406f87190b7a) (w 0x23943dc86df1056 0x25643fd8907007a 0xcdc4e481b112ee 0x245a4acc57f0a66)) (q (w 0x29f410e496382e2 0x1e403b81d492ef 0x1e651281ae80ef 0xe4c58c41af8e0a) (w 0x1da4c2c1af073a 0x1de4c2807580ea 0x1d24c2ca3f12e1 0x31c206498f9632))) (q (q (w 0x26ee11a81d29363 0x26ec2b7854f0a69 0x1dc0db81a7033a 0x6bc1ce839f1362) (w 0x98c0d3898e80ef 0xe7c4d880770586 0x1de0d7839d0726 0x1fdc0cec2890f69)) (q (w 0x1fea4c7c5c10a9f 0x22a24d8c7b90512 0x9940698573029a 0x179403b82c30b8a) (w 0x73427a853481a7 0x25da27ac30f0612 0x1e442cc457382da 0xc1c11481cd0a6a)))) (q (q (q (w 0x170c2e484f50ae6 0x28c2b388d31156 0x34c48482630186 0x28e00d82c30bca) (w 0x281a069c2e503a9 0x21e458441cd868a 0x13d60ff81ac8453 0x10821dac3e50769)) (q (w 0x73450384e189c2 0x10ec40c41cd8856 0x125c20445678f6a 0x165421040cf819e) (w 0x10842628497884a 0x209a2ccc34b0ae7 0xd6a3c8c7b5086e 0x5c54a4879865e))) (q (q (w 0x5c42a94017834a 0x184457a41718ba2 0x1fc426e880292ef 0x5360a6818c9387) (w 0x23b649c88ed13dd 0x255a062c0c500e9 0x135c0ea4957895a 0x274e4e8861c89af)) (q (w 0x275612089d50e65 0x16162c1858503a9 0xf0e1e1817503a9 0x8da4f2c4cd03a9) (w 0x27f6184830f042a 0x1d2265c4cb13c9 0x17343f340c38186 0x1c563ec87150962))))) (q (q (q (q (w 0xb0c4f2c60f0bd5 0x105620a853293ff 0x143a508c49515b1 0x27fa514c18b08a2) (w 0x118411988d30932 0x62c30682c3061e 0x29061168a5a947b 0x282a162c2c51109)) (q (w 0x23ac16648858316 0x22162288884949f 0x1e820fcc1f9149d 0x7e41864a4f9286) (w 0x7e60ab87a10316 0xbe43e8865f14e1 0x14c0fc82cf05da 0xf5c44284670542))) (q (q (w 0x62c5208a4f03aa 0x2b1a0fcc7cf0f42 0x27dc2fa87c30952 0x16043e286f9112a) (w 0x8cc3e887bf150a 0xc3c16782ed05c2 0x1eec3e781f90612 0x7541eb888508ce)) (q (w 0x1e840c58a41149e 0xb16162849883f3 0xb3c17684910fa1 0x27ec2e787d085f3) (w 0x27c416686ff0cee 0xbe418482a102ae 0xb143e78a850f8a 0x197c4d44157885e)))) (q (q (q (w 0xa8402982cf0fa2 0x1294187830d0b9a 0x55c02e80590466 0x7e406b80f30f86) (w 0x1f0452781d507ae 0xb143e784671482 0x55e3d0818b110a 0x7541eb8ab90a19)) (q (w 0xc3c186805305d6 0x55c22683210466 0x1e840c58a41110a 0x18443e641578f9a) (w 0x1eec3a1828b02ae 0x7e62ab87ca82af 0xb362d783010b55 0x13c17cc5d50f7d))) (q (q (w 0x9f232fc1570b9a 0xd2414040eb81d6 0x9ec0ea893f0386 0x3ac3e48a211286) (w 0x1eec14587a10f9a 0x117a075c74305c2 0x19dc33689f5025a 0x97c2c086ff0df2)) (q (w 0x1d1c1f584ab08d6 0xbb41d487c70866 0x1f1407587bf009e 0x1e8414387430cbe) (w 0x3ae0ab87bb0516 0x4b611682ef0619 0x86c31784f51435 0x131c27d84f909ee)))))) (q (q (q (q (q (w 0x22c457c8a41037e 0x124c285415785da 0xc34536808f0b4a 0x1cf40e48185032e) (w 0x132c2ff8a3b0b1a 0x23e176827b02ae 0xc3a0abc07b0e5d 0xea0dfc18b0c22)) (q (w 0xbc4185403b81ea 0x2a6054807481eb 0x7263df823b0f75 0x86e03e807b0b35) (w 0x1fba12fca891039 0x2ba2140c7ed07d6 0xd2602e80590942 0xea63e283e50f81))) (q (q (w 0x582250c1b71101 0x5b4501416185a6 0x1fb227bc30f060e 0x14e21dfc7f1077e) (w 0xb0418244f9927e 0xd2e1a5849689f7 0x1cc444c809701d1 0x20f423587950ebe)) (q (w 0x3a640c883310a2 0x255a173c2e70611 0x1734419449788d6 0x5040a3877a8b4b) (w 0xe9444a87828283 0x28b21d2c4330dd2 0x1694532462f842a 0x169620784e50956)))) (q (q (q (w 0xc1c0a881fb00bd 0xff232fc39f0612 0x238a397c5bb0872 0x164c36b4747888a) (w 0x1144283459383aa 0xe0c4f448e38316 0x12e21c1c42f07c6 0x27a24abc3e3085e)) (q (w 0x1b161f1842f0d8a 0x280e41c86670f61 0xc2250dc5a31081 0x109a317c30f0c5e) (w 0x3fa527c3410892 0x2fc03a40198032 0x3060608074817f 0x1d207cc0f900e9))) (q (q (w 0x9044ca4075818e 0x1f41a580f6818f 0xd14222857281ff 0x26563048a288697) (w 0x25e44c809713dd 0x57625a815d09d9 0x11fc1c1838b0bb9 0xe0e4f486eb1166)) (q (w 0x296e24080b51149 0x26bc18582230025 0x24644bb8189078e 0x16d42b0856d11a6) (w 0x4e11a83df0dc6 0x28d2532c2ed060d 0x22c453288bd02d6 0x28d611a860705da))))) (q (q (q (q (w 0x24098806b06d9 0x155c1f2845f08ba 0x247432e845d062a 0xe2c3bc81f31266) (w 0x17840a183fb0bba 0x1c7c1f2846907fa 0x1ae44a896c8013 0x202a098c18b0619)) (q (w 0x5cc00c40098012 0x660e1827b04fe 0x22f20a1c52507f1 0x27da18ac18b0c22) (w 0x8e40b3436d912e 0x61407a438b850e 0x10fc1a6842081eb 0x1496304892087f3))) (q (q (w 0x16aa32ec4ad1195 0x1bec2d5471f87aa 0x17fa37dc6070b0e 0x8cc02f47798996) (w 0x289418483070312 0x155c3d9491d8c22 0x29ae0fc87ce9243 0x2092539c557102d)) (q (w 0x12ec0bd4a7f8aae 0x2a162ab883a82f7 0x157c2a64a898962 0x3cc455454d8aae) (w 0x2a4649f85ae951f 0x109421080f10451 0x26ee0d389ba952b 0x752081c2430205)))) (q (q (q (w 0x28ea3cdc93f0f36 0x27e43cd4a3b85e2 0x25a4fcc611127e 0x25844514aaf88de) (w 0x2b0e2ab884292c3 0x16b62d6837d0b35 0x2b4626984cf03a9 0x244e37282351225)) (q (w 0x8ac44d83550b5d 0x5cc0ea893f042a 0x6f450e89711156 0x8560fc86e50aaa) (w 0x25d2115c8971411 0x162448348978866 0x25d63c1854c920f 0x75229cc1bd0a71))) (q (q (w 0xfca56ac4c50992 0x153402385570eba 0x23142fa855d096a 0x15744cc897495b3) (w 0x1bf42af84e892eb 0x1bc3c3854d0766 0x1ac366896f0f06 0x189c44a85690c52)) (q (w 0xf842e086e90de2 0x15745448433112e 0xce41438303150a 0x6c49043e18bb2) (w 0x2c442a6ca6b0512 0x2a2421983e11196 0x17641818a850672 0x1e1e1ea81d48abf)))))))))) (q (q (q (q (w 0x157c53f893f11c9 0x27e42e685d5157a 0x157e10a85550dca 0x1ba42b4852d15b1) (w 0x9041698a850b82 0x176410a8339157a 0x9c42ec854c9513 0x1374588870912be)) (q (w 0x24fc25682d302c2 0x27e4542855f05fe 0xce412085550dca 0x1e6a0b0c5d9042a) (w 0x29fa138c6070df6 0x24822a6c43311ca 0x29ac14481bb0ec2 0x87c36586270b82))) (q (q (w 0xce411685af0796 0xc0c2af82ff042a 0x2a142a685d904e2 0x1b9449f855513f2) (w 0x75446e86e4843f 0x71c47d43cb843e 0x2c441ea8a1d1226 0x7541e58a7f07c2)) (q (w 0xc0c0b08abd043e 0x176449f89f904e2 0x58610a86e50aaa 0x1b344b789b512e9) (w 0x1ba43788627112a 0x24820e3c4ad08d6 0x87e5358289007a 0x1b940e382718b82)))) (q (w 0x1f42ec82150672 0x1b921e5c54d02c2 0x176410a8339043e 0x2a2210fc16100fa) (w 0x170437488950baa 0xbfc2a684e5043e 0x10fc5d90796 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,517286693727287405315829972571214337187898),(5,337809006997422084),(6,9335020892327054221465),(7,118210252169375),(8,1387139475112747028),(9,9445872508951267344553),(10,4259921471595435760967508242238928144956588038),(11,779215655409049736),(12,1040449173949014168),(13,12148088985),(14,16980025508),(15,441401147497316402),(20,127006143865001),(21,878300893853974677),(22,56498437072915586417976205945428394004),(23,121510263562434),(28,1085491219550224520),(29,873798943896756375),(30,1085494517615108249),(31,3813555389741971563807845075196699275849498630),(32,2162697),(34,11275534473),(38,1677910021),(39,1144037462735388731),(40,3925063200119968992693610475341464865832222724),(41,15906611389),(42,17114259622),(43,3449173),(47,13691617436),(53,1860056470931300383),(54,14942214005766452543494),(55,1396215943801511943),(56,116561924366499),(57,1540284404982276118),(58,959373385405841557),(59,1067480119575486633),(60,112162334122140),(64,119861130461267),(65,104465886945443),(68,1585320401323098129),(69,1711436585125765173),(70,563009333559468088),(71,633902378027459187419863384216),(72,1711436583582212125),(73,12617996333166656921670),(75,69288544809297669871829915955108036612),(77,1270064574820999191),(79,12617996333166656790595),(81,1139541013356257449),(82,116558635663509),(83,7527127365519842476188),(84,873787398487720084),(86,11363464596172608577555),(89,93091900048575593386844185),(93,10182836931263069331474),(94,10182981046451145187346),(95,873797844385079445),(96,959373384130699413),(97,873797844385112213),(98,959373384130732181),(99,93696436884974090198638617),(103,1013428677709832349),(104,1080987069898670284),(105,113262516986030),(106,1008928926440472727),(109,93696436745360302324047897),(114,37782326334113491792052244),(115,1342132618984276011),(116,8458388799046360698569706045112344),(117,12080971833),(118,423386199433347094),(122,9445881507351945937055),(123,968380583385489559),(124,968380584794800279),(126,999917327863955614),(127,8523368657781697798295),(128,116560783286356),(129,1878059873988960291),(134,1261056277933662213),(137,210015244394575),(140,7140032168159541151180116554612768),(141,972890232743026824),(143,1135030266031145053),(144,12618009845614806229017),(148,972882533544042632),(149,1013402835629580436),(150,1153061708514058400),(152,1153045212417097881),(154,102265051635863),(156,1144037465016746073),(160,12986944728738264752157),(161,762600988545306953025147281458),(164,123156108107928),(165,1720506457818669143),(166,1008905833139126424),(167,9445868003151207448752),(169,1153025970023932053),(170,118761551593629),(171,9445818456407071383704),(174,115465402853035462873514015),(175,1540348726211158023),(176,1053969317001928813),(179,115463853326510728799469599),(184,8781713157804114108586),(189,115465033918149040544563231),(190,120960709206221),(191,767599599042507517036168462398),(198,1008894837821505688),(201,9777116656828877504516),(202,126034132481866612198375459),(204,102816619602077),(205,102266125508775),(206,131951596347447),(214,94569275629730),(215,117111680049321),(220,1153054011261845679),(223,1085491217872322713),(224,1071983718196175011),(226,8523364145387386757278),(227,7647047814903072257525362014748727),(228,102266662354995),(229,8486322025807276744857),(230,127007821332569),(234,13825851550),(240,6369414459848786694579663816376346),(241,14499523693536048365572),(244,1342130966160039973),(246,178126521458757),(250,1711436585058926669),(252,128654135763053),(257,8707723493685574607012),(264,8486475169087610273928),(265,117661972283475),(266,1053969318679650413),(267,4686036005155095937084),(268,15503581355),(269,1144045712696983711),(270,127007418998942),(271,71939720383698273265623137),(275,8892371098751414485046),(276,127008559906974),(277,1697926885889761367),(280,1085467027609821320),(283,1080961229026328744),(298,841825826218405933860268695589),(301,140706207402770414577313733230421839910680591713272024777334243332),(303,9371900854832250650687),(312,62478827565868995866750087152441950263),(313,117572721930475793989894150),(315,11437553315291882373142),(316,100617059377288),(320,981902378725433398),(321,118209782268063),(322,762647233241855545310276395044),(337,11363613216609780801565),(340,1711436584052023325),(343,188185324230183448801647394820),(346,9445651802879423676575),(347,103366241099939),(348,1085491218543354009),(349,102816485318825),(350,8456454161),(354,9445872508951267614880),(356,841876001768709347782824009796),(357,138554371817629),(358,1085498367919390909),(362,1711436584387567645),(366,20770729053268071102268319071845089284),(371,1153061704957386912),(378,140203236188335),(380,14698217530),(382,8043744286523381202967),(383,1135035763588440154),(385,1144052859521712237),(393,65305221530102373031828195004328755204),(394,1085491218006483097),(395,69516112662215539636289564),(397,445897599560597508),(398,986405428530610329),(399,1040445327134982280),(400,123709890928812),(404,1724175665335251888982071854546948),(405,1459212463857246274),(408,990910679573176515),(410,116561924366530),(412,1135035761172521014),(419,67103352950426298599358622),(420,9335137991967163187373),(421,15503990999),(423,1008928926440472734),(425,14130777950053544157206),(428,7822234731155253559447),(431,120410885242938),(437,7343049350197241128486661276581930),(438,1697926884614660158),(444,123709823819924),(446,1153054011597381808),(447,1139534415213011092),(449,562997787882004536),(450,12986944728738331992133),(453,14094708658021262073887),(455,1085496718316380336),(460,1153054011731583152),(466,113945944534676807986372693),(467,871611341004851585227353063456),(468,119860995883091),(469,188180185373013794954013704196),(470,132506655056025),(472,1085491218543575176),(474,38387010757991321825665079),(475,15503646883),(476,118761148940424),(478,9298167940976811278509),(479,1008923976489754678),(481,122608902586519),(486,1085491217872265376),(500,1878054926387961875),(504,14647124667723489001476),(505,945824577319792286593330577414),(508,8523409194030192042191),(512,126035128795223068785655858),(513,14610172612439680614406),(514,1153024870512328767),(520,124826276740063985788190775),(521,93694961127440391994794022),(522,1040440377788924066),(526,3547447),(536,810744701494042760),(538,72542559786398158844895392),(545,140203505017047),(560,12147990681),(561,11437553315291949621286),(577,1947341606001797778061369811271684),(583,94569275646117),(584,4685882870672667426838),(587,4686036005156035502171),(588,139103322218668),(592,127008022798499),(593,567654461237022866989639338716439488102406),(595,11363464597822077575204),(599,103366736637257697078992921),(604,15237582610421116452943),(606,1947346557762028715567063146561542),(613,140202833862830),(616,1711436585126076501),(619,1148540514956066990),(620,1144037465621479638),(621,69823288358016634351583384),(622,1720444882952609847),(624,127008090284230),(627,84628054283738580041015304),(628,2341916595716227675152216090423849792861348126395499331588),(633,846827762958868537010020950038),(634,130303403532450),(635,9445741893564474196120),(636,1085494517078212766),(637,855783446815178909),(638,8892389113150460780705),(639,130857387237539),(651,1878059874324602930),(654,1148531167496405044),(656,132506923622615),(658,1148541612319965344),(661,242662847204281874212022796308),(662,115463853326510728799469615),(668,1071983718196240553),(671,856687454362116788695379697746),(672,1153054011597389997),(673,1711436585058967643),(674,90069069184355891866329122),(675,1630371791967707210),(679,131953610391609),(680,8818602124757169373347),(691,131955623657561),(692,3383607),(695,138554573168874),(696,127008492937366),(697,1040455223477985478),(698,117110606307481),(704,1711436584052023349),(706,132507192090782),(713,129208119836830),(714,1040454123899175063),(716,1040455223477985475),(718,72846599242925462586622112),(721,9372081013107238641757),(722,131947905671255),(726,633902075796053851399305691310),(734,3247018815225137135638),(756,1711436585058869325),(763,38387453497865138430525490),(765,8302034751048126144672),(768,12618144956902162472982),(769,193137688850243785514731831302),(778,9445746397715669581984),(779,14351864145614343290884),(780,419241834482153723785581903619685368332292),(781,1040455223880638614),(782,14647012050793696116740),(783,14942159955973048942596),(784,14794631044877875544068),(785,15089787958356128956422),(786,14610163604140780027908),(787,3449209),(788,3383639),(789,63473212902461088240154199512083202054),(790,127006881472551),(791,9445813933015227998368),(792,127008694321367),(793,140204644991034),(794,517250301749835605491336490396707723460612),(795,14794640053176776130566),(796,130869835760325128897200163),(797,14942204997467551956996),(798,227055728476210),(799,12618144953603694714950),(800,1153054010724966576),(801,127008492937429),(802,231453774987314),(803,235302065684530),(804,68623058633117540774133881577303752708),(806,1878059874593202226),(807,193134968324319696343904960528),(809,37782916801080430097506354),(810,1139534415280119956),(811,100061464141829),(812,14130642861308592717856),(813,563009332955283512),(814,38386973850990724512153655),(815,1153051811567354044),(818,77379554481080115716661397),(819,206714696015897),(820,23575750731575332442406918),(821,3514711),(822,3383643),(823,3186987),(824,3219755),(827,3449175),(828,1878060973500547109),(829,309512516130751096919064748057),(830,1153024870512304281),(831,3088695),(832,242662544862056434120058617881),(833,972870438983245972),(835,32342234058941789287006258),(836,117661972627539),(837,3416379),(839,3187007),(840,3137917),(841,119989023854023090494291972),(842,3416411),(844,3252549),(845,3187015),(847,14351918195407746891782),(848,3219787),(849,213310692245580),(850,215509715501132),(852,208915598368813),(854,242664660703714292890232872985),(855,15705358435),(856,187475121897532),(857,102266796671027),(859,25569198136),(860,229254751731762),(861,208915598319661),(862,1720497661725335607),(863,34897589212001704645165698500718380453272802607108),(864,4686036005156035461182),(865,15237262836703349227542),(866,423386199433461816),(867,113262516822174),(870,3514721),(871,99517077930132),(872,3416421),(873,3383659),(874,3416427),(875,130857387278494),(876,8892398125847408255189),(878,1008923976355487796),(879,123159664853081),(880,968380585264734377),(881,132507124900009),(882,131957099831405),(883,14094393438491462590558),(886,945889565199456727360825081922),(887,1711436585058607149),(890,1067474072463122637),(891,100066833662009),(894,103366625961301252495564825),(897,12617996334815924117529),(898,14295670941),(903,999917878961954975),(904,1261091464453488645),(906,963869282814124084),(908,206714024951833),(910,9445746397716005167257),(911,1153054011731837135),(913,12617996332616565317657),(916,122610043707528),(919,12544222869869589585940),(921,11437260581316170539046),(924,1144037465285902431),(926,131405465313438),(929,100067639099449),(931,123709488226454),(933,12544200349672429731917),(936,8456454202),(939,12544222867670566584397),(944,96768366002329),(947,139102851514458),(949,96768365985945),(951,115461787683056913834795062),(953,11437553315291949621270),(955,972894081033715848),(956,9445881514501254660270),(957,12986944728738600509472),(959,999917878961758361),(961,210015244501039),(963,132505178325150),(965,4612172461069388365874),(967,37782916801083178608140338),(968,131955757875289),(969,11585118260682169860122),(971,68623971410887647180675225062744391686),(975,1040449725718061209),(1002,12282355881),(1062,9298212978621948969053),(1067,123159665344601),(1068,127008022913193),(1069,972895730301067417),(1070,29622077177831479294066738),(1071,14462598659850004201478),(1072,1582191371073917402547305542893572),(1073,1711489362824749109),(1074,1720444884026351671),(1075,9408924975959052574910),(1076,959359639631347860),(1077,14499483139698522718212),(1078,9445881516149381128361),(1079,118210788794518),(1080,93694961032856553415655449),(1081,102765631458217310636646451),(1082,8264952076524132671509),(1083,382838957232504857),(1084,972894631460651203),(1085,38387453497865138430500917),(1086,140203907670231),(1087,11363757331797856657444),(1088,15503909030),(1089,873787398823288983),(1090,132506252443801),(1091,118211795796118),(1092,28685292827509674815923575552947507181664432521234),(1093,959378882964062357),(1094,127008023158934),(1095,1387207645035118597),(1096,140202363011130),(1097,1711436584387829820),(1098,3383679),(1099,572017632325853240),(1100,3416405),(1101,1071983718196175017),(1102,25703415864),(1103,16980213949),(1104,990910679572979884),(1105,14093884482798926389303),(1106,3394597273064513667092),(1107,132502493905032),(1108,1153054008375845024),(1109,127005875314838),(1110,1148541614467752086),(1111,1720444883154198590),(1112,17114259606),(1113,3416445),(1114,3121529),(1115,12544348973408136634373),(1116,186922815889413),(1117,140203907670182),(1118,1153054008510062752),(1119,1153060605579927712),(1120,118479416146543790858043398),(1121,963872587053187123),(1122,210015244378174),(1123,130857386434599),(1124,120960776315085),(1125,4685896381469670441015),(1126,130857387474983),(1127,8781690623862655754398),(1128,3514649),(1129,139104396091548),(1130,1013430327111508121),(1131,972870438983245974),(1132,3416373),(1133,18858311736),(1134,132506655056079),(1135,846849517572517515534413611030),(1136,436900846807482385),(1137,1013431976714698905),(1138,15973802199),(1139,1720444883154165822),(1140,130857387352233),(1141,12550856854),(1142,4612172457220829257748),(1143,1153060609002676400),(1144,9408852909568317587609),(1145,103366241083555),(1146,11585118262331840045082),(1147,1085471976418779296),(1148,9408911461311745548457),(1149,12550840484),(1150,1148544913002635433),(1151,6973684508163130433672),(1152,127005338443912),(1153,1153054008510218409),(1154,77380144799410672119767247),(1155,16175128783),(1156,16980025492),(1157,1153054010859307161),(1158,9298140867695691423831),(1159,1153061708514320560),(1160,1153024870512320663),(1162,9445818456959444811936),(1163,132506923622598),(1164,1067481769648562348),(1165,1040432131049070728),(1166,1085491218946179253),(1167,229255355711538),(1168,1053925884077907992),(1169,1153054010724966569),(1170,1085498367919530153),(1171,208915598762076),(1172,1153018272368025661),(1173,100067638968377),(1174,1008905282778767412),(1175,122060287959247),(1176,206714092036121),(1177,14315015698961427202052),(1178,1040435979809530006),(1179,208915598762044),(1180,1711436585126027349),(1181,14351958748145626693636),(1182,118760409800775),(1183,132507192058014),(1184,819742003801809045),(1185,12282224793),(1186,127006882062499),(1187,1071983718196240547),(1188,208915598680141),(1189,1032479775090467379492092862519),(1190,12544200349672563974212),(1191,1085497264380436561),(1192,103366625961301253300871193),(1193,9371927890719908274269),(1194,1711436585058967637),(1195,1860056470931546191),(1196,9372031486162768306302),(1197,846815672224806747541147992122),(1198,7969961814378463568008),(1200,11474446824332170059831),(1201,8892389116448660357323),(1202,12544222869869724082244),(1203,1153025970023948441),(1204,130857387352239),(1205,139103053717676),(1206,1720444882482815007),(1207,15495828025202067570717),(1208,127006345191593),(1209,21103076649220553042591711637287256068),(1211,8892344075504718577821),(1212,132507124900016),(1213,132506923622439),(1214,130857387614403),(1215,102762273745469729810300948),(1216,118210252169369),(1217,123706400776342),(1218,127007418933417),(1219,9371986444118308610261),(1220,999917878961954969),(1221,1711436585126076507),(1222,15973802055),(1223,1693485413501698136),(1224,6937156062922128617626739300360214),(1225,11437355155259010629654),(1226,1148541614803255449),(1227,1720444883153936415),(1228,1720444883153903647),(1229,100617059377302),(1230,1540282755446382614),(1231,1711436584051974173),(1232,1711436584387518493),(1233,132507057873052),(1234,963886874597425235),(1235,4685882870121233842201),(1236,9445818464107209818285),(1237,14351949740946371952644),(1238,103915929772194),(1239,1153044112771252383),(1240,1144014371111813177),(1241,206714696278072),(1242,115465402853035462873514063),(1243,12765570287955625025562),(1244,6937213013000561428338879849226322),(1245,1085467027341361315),(1246,122060220391577),(1247,8892344074404938490016),(1248,127008022913177),(1249,115460680752311702836215902),(1250,16979574874),(1251,128654940856372),(1252,132506923622566),(1253,118211795656857),(1254,959375585435787417),(1255,11437233557518980341782),(1256,229253677752355),(1257,1032561981677167196013498253316),(1258,29621708125842119395303462),(1259,1013430876867567764),(1260,130304745840813),(1261,106391412414579948858835029),(1262,1148550411634335902),(1263,4612172455569615421493),(1264,12544182334724164263965),(1265,441400597942829106),(1266,1139540463198109884),(1267,209463475347512),(1268,206714025189432),(1269,1139543209628106921),(1270,11363640236558076231700),(1271,12544348970109601751060),(1272,1711436583985127484),(1273,972894628306198676),(1274,12618009845614873600022),(1275,1720444882751512638),(1276,1085497268072358046),(1277,12618144953603694714902),(1278,9445813933015496458400),(1279,1139540463198109877),(1280,139100368937117),(1281,1693479918762131509),(1282,1139515721300426910),(1283,117661972496473),(1284,1720444884026613847),(1285,1085491220020134048),(1286,1139543212715278505),(1287,954870333856481429),(1288,9335137998564702724284),(1289,9445818456959444811989),(1290,1153054011731837097),(1291,65289890285396626838331528),(1292,188572083331128),(1293,9372081019710080008285),(1294,132506654990502),(1295,269893900405549592242462785540),(1296,127006345191599),(1297,140203236188329),(1298,13691756725),(1299,206713890709529),(1300,1153045214430625945),(1301,1013427025690697876),(1302,1080961229026295973),(1303,130857387352222),(1304,1878069771338784859),(1305,1697925786176856155),(1306,77077913339983071884419224),(1307,1148550412171010206),(1308,1040449724778799287),(1309,1148550411634589855),(1310,1139543211976859801),(1311,13825990839),(1312,1153054008040349856),(1313,9445818463005819003055),(1314,15503646889),(1315,122060220833999),(1316,968378385771577497),(1317,14351828114618972332050),(1318,1013431976378949785),(1319,999917328669024406),(1320,130857387614374),(1321,918833841128571028),(1322,1135030261601239129),(1323,112162334146713),(1324,112713230999688),(1325,37782178872765186652217369),(1326,9445746394416463519904),(1327,8892344075504450142361),(1328,1135019818724311220),(1329,18112313658703887385969942125837598724),(1330,1153061704957354160),(1331,1035951073959862367),(1332,9372081019710214209631),(1333,138554169950317),(1334,13691691172),(1335,131955758366803),(1336,8892402629996791333040),(1337,1053958869426741332),(1338,128655343509562),(1339,1144014372990861369),(1340,3615953698347857412151),(1341,1135030265761988697),(1342,1144028117624897718),(1343,1053959968938369110),(1344,52177918696914427649436388845980712978),(1345,1135024768069632083),(1346,1053965466496508000),(1347,9297996782744386895935),(1349,1085491220020134047),(1350,114856217842503288603115616),(1351,1040449723704877209),(1352,8892393620047616409758),(1353,14020606462196490149980),(1354,1040450275608412313),(1355,14094348402495188885598),(1356,100065759141941),(1357,1135033564967706709),(1358,106663500767381),(1359,9298167937128117018710),(1360,8265105217605241397306),(1361,954852741670437013),(1362,990910679572783257),(1363,9298167936026860560442),(1364,927845989125308569),(1365,1013430876733087897),(1366,1135039062526820445),(1367,8458074317238877317863678712791044),(1368,103371644043164846587027478),(1369,8634085149369223168093),(1370,117110539198617),(1371,127008559980710),(1372,9445818463006825767088),(1373,767598994579597709721581092902),(1374,1053944575775580218),(1375,138554169589859),(1376,8265096208206829166646),(1377,128658296512621),(1378,562184688034353081380679391645083621376028),(1379,8892344075504383033497),(1380,9445881516150320914622),(1381,1013430326977274009),(1382,11585118262331840045098),(1383,873798943896707223),(1384,122610245099694),(1385,13825925270),(1386,123710025162926),(1387,9445818456959444811991),(1389,132506252460185),(1390,114860497212358231864287261),(1391,960747859536672917737467117600),(1392,517250301749800934404749589343792422502404),(1393,83569393999889),(1394,8892344065607100440745),(1395,1008908583192756275),(1396,139104395952301),(1397,1860040527677186101),(1398,9335137989766126370969),(1399,126458871332953),(1400,123159530635353),(1401,968380583385440407),(1403,1135024768069632089),(1404,140203907596463),(1405,855787294904623264),(1407,103371053540188905022332950),(1408,52178243255081260601996605983754985491),(1410,1711499814493986876),(1411,1153054011597365424),(1414,1085463728806477960),(1415,968387181864665239),(1418,9372026982013385425094),(1419,8892402614600138563720),(1420,127007150604483),(1421,1085468127255666841),(1422,633893008114329787856862822552),(1423,693292364427837485997824811016),(1424,1860045475479511093),(1425,126458870308949),(1426,441400597942820917),(1427,481932994589155381),(1428,131953610620985),(1430,1148550411634155683),(1431,131955758366809),(1432,60153611234756722313895573175625154594),(1433,206714092052505),(1434,1080990369440235609),(1435,9445809449759787311264),(1436,127007351922824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438090,get4 s2438090 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438090 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0c3038a1514d5 0x1b942aa85d9043e 0xf2e2668a3a843f 0x18441f0c3df0b55) (w 0x1b942aa821f150a 0x8d41ef85b4843f 0x155430881f9099b 0x175455e41f98dca)) (q (w 0x71c44a82ff10ca 0xce413885d90dd2 0x15dc0b0807d042a 0x1b9410f85870606) (w 0x71e0fc8a850bb2 0x248453f879f14e5 0x71c21e84330872 0x5860b081f9150a))) (q (q (w 0x1de413d8185146d 0x8d417687d50a4a 0x7e6190871c838f 0x2b0a10ac9a90641) (w 0x11cc4cf416182c2 0x9c630884cc843f 0x27449982911495 0x22435c845f02b6)) (q (w 0xfac20b81410ef6 0x135a044c6950866 0x7cc044409d89aa 0x22cc31486cd0bc2) (w 0x11ac37586e90de2 0x1ca40ea40898956 0x2c6c4ae81831312 0x27320a0c4490086)))) (q (q (q (w 0x49a0adc33d065e 0x132438741f38182 0xbfe19e88788523 0x27452389bd03a9) (w 0x1c244cc86348607 0x2dc40843398dfe 0x6140ea44cd8f5a 0x14961f5868089af)) (q (w 0xc842828395080d 0x6dc00b439580be 0x20f421e87b4802f 0x2f40038b008a9b) (w 0xb0c31782628abf 0x1f444ac88488b6b 0x20242ea88328d03 0x1bee2bb88e48dcb))) (q (q (w 0x2182387c8f90c85 0x138a06cc0dd01b2 0x105206ec07f00f6 0x24f40494415867e) (w 0x2594216832509d6 0x10b63488938864b 0x102a26dca3f09b5 0x91c31e471d8182)) (q (w 0xac205479b8a2a 0xc6c049402b865e 0x164252431b88ba 0x14c52144a580ba) (w 0x18440c581bf061a 0x17343aa479f845a 0x1c3428989d290c3 0x21e611d86b90e76))))) (q (q (q (q (w 0x19cc09980e70f25 0x11c34588790cc2 0x22cc045806300c2 0x972330c23b0d72) (w 0x1ae433080b10a46 0x11bc459808b11b2 0x1dd2330c23b054a 0x1e0412c88d5050e)) (q (w 0x1da433083e307ee 0x2364152823b10ee 0x11bc3c284770f12 0x5822c0c8b30b02) (w 0x1986459808b0ba2 0x275a43cc5230115 0x1ae41f5878110c6 0x1df411d887f10f2))) (q (q (w 0x224c3c488d90b02 0xa9445986610f0a 0x62c226868290c7 0x1e24431828b0ed2) (w 0xa9433087851126 0x1db42c0877d1166 0xfc433981e08b03 0x1ae42e8878508b6)) (q (w 0x178449b81610a46 0x1c3434588b30116 0x12412e81a10e76 0xa9411d85810156) (w 0x14f40b0458191b2 0x1c3603481328ce7 0x5821a9c35309b9 0x22cc045873b8b96)))) (q (q (q (w 0xfc40c787928f0b 0x1634554486388b6 0x21e61768af90bfe 0x53e1838a61029d) (w 0x22a096c12d0995 0x2b32339c8b30ce6 0x218c33c41e983d2 0x1784045868b0476)) (q (w 0x39a33cc8b3054a 0x58c56688f50e1a 0xfdc05886b90266 0x1784045868b0476) (w 0x11bc4598091054a 0x194433a855f03c2 0x2744310863b0cc6 0x1604345823b0d76))) (q (q (w 0x514045838d0046 0x97445982a50bc2 0x58429e88d9054a 0xa2c11d88b30116) (w 0x39e46c82a5094e 0x160432886bb0c41 0xa942f0808b071a 0xa2c05e455f9166)) (q (w 0x39c1fb80990abe 0x17840a28023094e 0x8ec152825d1166 0x1844098409991b2) (w 0x1fc418a8a98817b 0x39e12580eb050e 0x16cc32080530b39 0x9c2098c3d706fa)))))) (q (q (q (q (q (w 0x51611a8a3f029e 0x4c60c58131037d 0x15542d5858302c1 0xf5c30888b30116) (w 0x11cc33c8624829f 0x17841c680250b02 0x22cc04581f1054a 0x19cc0f0425d8132)) (q (w 0x120c12e845b000a 0x1a2c46c825907ee 0x7c431d867509ca 0x22c1c685230d72) (w 0x9445982a50bc2 0x11ce11d85810132 0x92c54c814501d5 0xa8c23941458c22))) (q (q (w 0x176414685e1028a 0x53c46c88b3054a 0x53e2bb8978828b 0x1ba40998895132d) (w 0x19d433381a103c2 0x188431d84830cc6 0x236411d828b0166 0x7c401285810d16)) (q (w 0xa942f0838d0132 0x2b449b88b30116 0x23643d6828b015b 0x17642f0811f07ea) (w 0x972059c8b3054a 0x198405988930eb2 0x2ce45982a5028a 0x97414588770159)))) (q (q (q (w 0x8ec059875f0f6a 0x2b646c88b3054a 0x20cc45982a51609 0x187a059c75f04ba) (w 0x1ae433a83ef07da 0x22cc49b852303c2 0x5160f880250d16 0x120c09980671355)) (q (w 0x23d40c780a108b6 0x3ac45e82cf159a 0x62c29184730d72 0x8ec12584e50c22) (w 0x24cc05980ad0d16 0x7c42c086210cc6 0x22c15285e1071a 0x11ce04c80251166))) (q (q (w 0x1d6444989371111 0xe0018067000a 0x4cc034816303d1 0x8ec49b81e10142) (w 0x19d431086630d16 0xe342c080250c76 0x22c0f882a50bc2 0x4ca002c0991166)) (q (w 0x63c14b829b05ae 0xc12e8005000e 0x19d423985230d72 0x8ec310863b0cc6) (w 0x7c401285810d16 0xa942f0838d0132 0x2082001c8b30116 0x2f43ac8981028a))))) (q (q (q (q (w 0xb3c0c7823501ce 0xa8c14c879301d6 0x2cc001847d027e 0x8ec125808b0bc2) (w 0x1a2c46c88b3054a 0x12001c0ad0132 0x2b3447a818f08b6 0xa942f080990d16)) (q (w 0xc543dc40679166 0x210414c828b059e 0x178416a813f0546 0x236445982a50476) (w 0x1e1400188530d16 0x2862258a0a80d3 0x2122056c27100a6 0x20742258a8b127e))) (q (q (w 0x178c3dc8467016e 0x9c437185550ed6 0x236411d8259046a 0x22cc04c819f10a6) (w 0x2ce3c28003054a 0x2f618a8131147d 0x2cc1458a770f72 0x214c11a824b0c22)) (q (w 0x2a02059c7850006 0x19c0028007031e 0x188429186630d72 0x22c2f081f1071a) (w 0xa9411d88411126 0x942c0868b1166 0x1a43c280030132 0x1e1400187d10166)))) (q (q (q (w 0x17c19088c88007 0x1e3408852800b 0x614281858514e1 0x19e1d384ec804b) (w 0x17442a9839112c5 0x37c08840698afe 0x2ce0dc86d68133 0x2902073c32f080d)) (q (w 0x23c43c84cb0316 0x4c61628a0a811f 0x2f611a86110179 0x1db2099c5891309) (w 0x28744c2413f8036 0x1dd43c68145837a 0x1db409f87690512 0x10c48d8316827f))) (q (q (w 0x18402580470092 0x1db411a806500c6 0xa2c3b482870eea 0x11e3ca813f0ee2) (w 0x12625584b10579 0x1db43c681450f29 0x18606b8b1e8097 0x124031c04711c1)) (q (w 0x21404380988093 0x12e0258775008e 0x9c4009856b113d 0x7e411789668027) (w 0x260c50b817502e6 0x1d82032c0430316 0x14c2854099846a 0x16340ea818501ea))))))) (q (q (q (q (q (q (w 0x132c3718271046a 0x1db207ac3df10da 0x13243c0413f8dc6 0x58e21584370a1a) (w 0x12a43c080d70c35 0x23442f8804b0222 0x170437486f1112a 0x2640c2876902c6)) (q (w 0x214043813f0aee 0x22ec3ce83df008e 0x12e308876d0f1a 0x1e34025893f0a69) (w 0x10cc024404b8f2a 0x12444087808093 0x12e3c6804b0f12 0x1412088c493137d))) (q (q (w 0x17c209fc3d70c82 0x143c254842b113a 0x63e2bb859f0b3a 0x22542ef89290be5) (w 0x67e37586e91166 0x1e5430580130ed9 0x1da40b185c083c3 0x15540c282b9033e)) (q (w 0x1e742bb893f0a62 0x184407a86e304e2 0xf7c0f08799046a 0x1e3402580470eda) (w 0x2b8c031404b8f2a 0x190c22084a9152a 0x1e240248781068a 0x1820b1c78d0096)))) (q (q (q (w 0x234421084290892 0x170403186f10952 0xd140b1877d0872 0x21404380490f02) (w 0x12c3c4878d008e 0x1264c6863e808f 0x11c01081930081 0x10623f874a8043)) (q (w 0x7640ed81b71359 0xefc2f8404b8602 0x2434414406190ca 0x21638a87dc80c7) (w 0x1ff440589f11001 0x215403186c4810f 0x1922031c8291036 0x255c2fa878304de))) (q (q (w 0x18a44ce80e1112a 0xa1c3a44163808e 0x78626a8ac88327 0x1d920f4c2ed1301) (w 0x106c4fa84b110c2 0x1d0201bc033006e 0x7c6176875b12e2 0x103c2178a1902bd)) (q (w 0x1d1400d874083f3 0x7e414482870e7e 0x7c63a781f10e92 0x7e61a284491529) (w 0x170c3b18a331365 0x1d742e687550e9e 0x7e439f82890886 0x7c43a988590e92))))) (q (q (q (q (w 0x131c31842598eb6 0x1d4c3ad82590eb2 0x28ba0f8c74103e2 0x57a12cc943127e) (w 0x64a0afc753085e 0x6c11a87451236 0x7e4021875313d2 0x1d7c3ad87410e9e)) (q (w 0x18a40fc815e8327 0x64c3a7875b0dd2 0x1b8c264893e8327 0x18a40af825d8c62) (w 0x1d043a7875b0dd2 0x4ce09986e28533 0xa642e082890e92 0x1cfc21d87410eb6))) (q (q (w 0x1d3214cc74f0326 0x29143a482770b92 0x14843ae89550ec6 0x22cc2b4862902be) (w 0xd401986eb0dd2 0x1d640f887650e9e 0xd63ad87410532 0x170414481450e91)) (q (w 0x10ec3a0875b006a 0x1d7c3a781930e7e 0x57e0fc8752806b 0x64e16185750069) (w 0x242405588db021d 0xcc0c9873f087a 0x29143ad40318062 0x10cc0af410f8e82)))) (q (q (q (w 0xdc0af41938eb6 0x1cfa0afc75b0326 0x19ac379815f0cce 0x43c0378685083a) (w 0x1d22018c0310e8a 0x1d6c144806f948a 0x1d54169849082bf 0x1d943a9874d0e92)) (q (w 0x3455a8a450b8e 0xd43ad80330b86 0xa1c037400d8326 0x57c39f800d0e8a) (w 0x3601887410eb6 0x1d6430780130ebd 0x1cfa006c741001a 0xc62e0843d0326))) (q (q (w 0x2b4019c9af0a19 0xf7c371893f030a 0x112c3ad82350c22 0x1d64056c75f006a) (w 0x1d02018c7410062 0x10cc01b40ad815a 0x1d6401886e90c52 0x226c3a04037815a)) (q (w 0x2b443b285f10aee 0x22cc4c587550b9a 0xc437488950dd6 0x343b180ad0eb2) (w 0x1d4c32184a9068a 0xc601a875b006e 0x1d6c0b085210ebd 0xc43a9800d0ec6)))))) (q (q (q (q (q (w 0x1bc3a0400d806e 0x343ad8745050e 0x1d0400d873e8063 0xc408787490512) (w 0xccc205400d801a 0x3342ba8a250063 0xeb43444035889e 0x1bfc3e486450f9a)) (q (w 0x1f3201bc9370a22 0xb32037c7c90a42 0x1f342bf83db0ac6 0x22143e340ad8f92) (w 0x1f2a087c46708ee 0x28941508037015a 0x90400d82c30f9e 0x1ef401a82b30f7e))) (q (q (w 0xea44bf40378036 0x27fa056c7c10f8a 0xff43e387cf08ce 0x1f143e080ad13de) (w 0x10543e440ad8752 0xdc13280bf0036 0x1c4c55787c4817f 0x57e023800d0f82)) (q (w 0x1f320c9c01b0f91 0x1f1c0c584511416 0x7c63e0846708ee 0x1754344894b0f7d) (w 0x17743e681610a42 0x414459815f03e2 0x64c00d87c10f7a 0x1efc120885c82bf)))) (q (q (q (w 0x146c03785d50d12 0x1be3e081610a4e 0x12a42588adb0f8d 0x1f0c344817b02c6) (w 0xeb400687c10e26 0x1f4403785dd0df2 0x6c3e681930b9a 0xd14479853680df)) (q (w 0x27ec13689f683e3 0x98c0cb88bb0fa2 0x9b600d81f10f86 0x1f043e6810f00dd) (w 0x9b43e2406f8036 0x1ad438387cd00de 0x1ef401a819302be 0x1be05f801b006e))) (q (q (w 0x1f44355806b02c5 0x171c2e180ad0e72 0x1f0c344856b147a 0x1c4c3e481f10f9a) (w 0x242405580350f82 0x6a400d846100be 0x1bc3e7800d04c6 0x6c3de8037017e)) (q (w 0x183c09885b4806f 0x2b52037c18b0036 0x2b61ef8a5f0f3e 0x138a01bc5bf006d) (w 0x2b42658a7d02ee 0x282c52f879f0612 0x2b6228818b0c22 0x2fe18781fb13f9))))) (q (q (q (q (w 0x18240c5812d1215 0x15d415f8a2a821f 0x121c283412d819a 0x10e4452413187b2) (w 0x1ba0afc3e508d2 0x6c3de406f88a2 0x9b64f08a1e83e3 0x62c1ef879f1415)) (q (w 0x6c3e8427788a2 0x1f0c4f487c08533 0x225426e82f88537 0x6c14c829b0dd2) (w 0x12a456581f1006e 0xa7409e809a8547 0x6440f38545052e 0x198c33a863d00be))) (q (q (w 0x18dc03684110192 0x35c462862b024a 0x14b4169846310ca 0x115412088530ee6) (w 0x342b488950d16 0x1ba437587bf008e 0x230c0b3406d8536 0x1754036885312da)) (q (w 0xa6c37488950ad2 0x13940f880370036 0xa8c0988adb1596 0x27ea036c4510316) (w 0x1dcc40087fd085e 0x20ca04dc6290ad2 0x202a098c4dd096e 0x10bc098880113de)))) (q (q (q (w 0x27dc4084131912a 0x494055813104be 0x209c429809b01ae 0x1ba444a86eb1132) (w 0x25b425b81628137 0x20cc00688b9112a 0x1bac44c80811032 0x214c413829b0dd2)) (q (w 0x282c2528a568263 0x7c401b801b0262 0x28942ba806d0316 0xf1c2d5413188a2) (w 0xacc18482e503aa 0x11442868a29073e 0x1bc09883d90316 0x15fc3e4413d84ee))) (q (q (w 0x2b42eb801b059a 0x28a41cf806d027a 0x2b6037813107b2 0x27f414d82b30135) (w 0x6c5148493015a 0x11440c581f1006e 0x4c41ec805d00da 0x22e413640ad80de)) (q (w 0x1f0c3e08047085e 0x18c09ec5e10bba 0x22cc146835b066e 0xa6c375809b1132) (w 0x92c23384930736 0x62c0f880370036 0xf641bd806d08a2 0x2b4308806f0262)))))))) (q (q (q (q (q (q (q (w 0x22cc44c813c80c7 0x254a09ec29b0dd6 0xc1409e82cf0bea 0x225414682b30f9e) (w 0x92c14d86e90136 0x12a406e8237025a 0x2b4308806311c6 0x4c402e837b07b2)) (q (w 0x62c228806d00de 0x18e0f880370036 0x113c066803114ad 0xa8415980868063) (w 0x232c2fa82cf060e 0x2022036c61310a6 0x1f4442b806f9196 0x1b42e4809b8e72))) (q (q (w 0x1bac37488b3112a 0x1b639c829b10ae 0x26c37585c901d1 0x414018829b10ae) (w 0x18c0f880370036 0x1b40fb88fa8063 0xc415f85750136 0x18c0f880370036)) (q (w 0x1ff400488028063 0x25bc00a40099002 0x2aba00ac00d0f06 0x54409882d0e56) (w 0x19a2036c047001a 0x12e40af81190276 0x20a440d883f136e 0x1e0c16d806d106a)))) (q (q (q (w 0x1a5444a86cd0bea 0x1bac37486f10c4e 0x20439c811f0b82 0x200a036c00d10ae) (w 0x22fc40087fd13b6 0x1b342fa82cf0b92 0x232c37486f1112a 0x414036860d0b82)) (q (w 0xd414c88570e72 0x18c0f880370062 0x52036c5c70063 0x204c40d806b0962) (w 0x58a04dc895101e 0x22641f188b90962 0x22542b481670dd6 0x1f0c00685c10dd2))) (q (q (w 0x177456e8a62815b 0x1cac4ab83830bc2 0x14b40568821107e 0x1bac459889902ce) (w 0x17043748569112a 0x21cc056c00d008e 0x3362e086eb1132 0x100a070c0e111bd)) (q (w 0x466023800d0d26 0xa8415985e11015 0x26c0568241019a 0x1ba437588b30c4e) (w 0x215c2e086f10d9a 0x2ec08c83fe8137 0x17cc2bd82730c96 0x16ec42b81050496))))) (q (q (q (q (w 0x2b6023800d048a 0x106432580bb0625 0xb64137869f10be 0x92c45c8481015a) (w 0x16ec4b68857020a 0x11c00682450486 0x239c1378416815b 0x20fa05dc5bb0962)) (q (w 0x12e405d8813015a 0x18a444a88570b76 0x1872056c84d153e 0x188c201869d01c2) (w 0x255c1f188b90a32 0x14b44b6862913c6 0x11c00688950ad2 0x9cc3348ade8177))) (q (q (w 0x225c23e847b0af2 0x2ec409881b0962 0x25b4056852d0a2e 0x174404d8a9f109a) (w 0x226444a85690d9a 0x170437586e90de2 0x41442b829900da 0x18c0f880370036)) (q (w 0x18e023800d0062 0x18c18e82bf0ae9 0xacc17340318062 0x80c265850880c7) (w 0x18bc05f8309094a 0xc6a036c5cd13fa 0x2bdc40d845f025e 0x178441a88290e6a)))) (q (q (q (w 0x90425484670d72 0xf6404388f1132a 0x289445986950c52 0x1b437586e90542) (w 0x182408780630536 0x20400d818b08a2 0x1f3a031c5cd006a 0x1bac459811f0bc2)) (q (w 0x1bac2e680e880db 0x25a040c8570b82 0x13b4409882d0e56 0x16342ff84a90f9e) (w 0x5e40c1822d03aa 0x47c42b8309060e 0x181c37886cd0dd6 0x4142e6806d0542))) (q (q (w 0x1f22036c047001a 0x15a439981b1143a 0x21e42b85c10dd2 0x200c3ff84ab0011) (w 0xbc40ea80871002 0x173c03682cf05de 0x226445986950102 0x18c42b85c10dd6)) (q (w 0xd42e6801b020a 0x170c01b81f10062 0x29f421a40098062 0xd143e4403180fe) (w 0x137c031c421006b 0x5dc182406d8892 0x1b403d877f145a 0x11242e482630062)))))) (q (q (q (q (q (w 0x6c00485c30586 0x137c01a84268063 0x6c00485c30892 0xc448481150306) (w 0x1b43948a4e80db 0x1124484811d022a 0x137a018c0310012 0x4541ae84230682)) (q (w 0x1b62248183023a 0x290c50281770efd 0x17ac1cd806d117e 0x99452b856b07b6) (w 0x170c018860d0692 0xb0c00484491396 0x2cd42e040318b8e 0x1b654b87090c4e))) (q (q (w 0x109440480d706a5 0xd142e688530892 0xdc25485d500da 0x214c00489cb03e2) (w 0x6c01a406d8b9a 0xeb40c940818012 0x1b403140878012 0x24224801b010e)) (q (w 0x1b608b826480c7 0x2be419a80d106ca 0x3f4211834103aa 0x11244e58421137a) (w 0xd6c03881ac810f 0x3240928269083e 0x181c11280d100be 0x272c00d8309060a)))) (q (q (q (w 0x27417784d50892 0x8942fc830680e3 0xbbc038818700be 0x1082038c087013a) (w 0x21e04080090892 0x3c426f806d0e51 0x2403180710892 0x242248425010e)) (q (w 0x17f426f406d8102 0x109455b853b01e2 0x21c3e48449068a 0x24031801b032e) (w 0x1b402e801b035a 0x45c08d877680e3 0x244e58449084a 0xd4038826900da))) (q (q (w 0x1f2201ac0090036 0x279c449406d875a 0x1f1c41988190f9e 0x18c01a82a100da) (w 0x272c01b801b0062 0x241a580318012 0x2a5c42440098326 0xc8422588a0806b)) (q (w 0xc844458378806f 0x11c006863480c7 0x1c6023893280db 0x1892040c04710d5) (w 0x11c3104087808e 0x340238622812f 0x11c006869e8137 0x340238402815b))))) (q (q (q (q (w 0x34023885e8177 0x3260068616817f 0x1afa066c00d0c39 0x11c27440d1801a) (w 0x11c24140e1801a 0x11c006897281d3 0x3402388c081fb 0x45600689aa821f)) (q (w 0xb7208bc00d03c5 0x341f84119808e 0x3402387968237 0x4b60238a1e824b) (w 0x4be006804704e5 0x4c6023800d07e5 0x4ee023800d0979 0xaba028c00d00a1))) (q (q (w 0x34570413d808e 0x3449d4187808e 0x64e023864e8323 0x78e006804704b5) (w 0x79e00680470651 0xfe0068047007d 0x7c600680470945 0xc4a101c0470c31)) (q (w 0x11c3014225801a 0x11c19c4237801a 0x11c06c425b801a 0x11c55740d9801a) (w 0x11c1d5425f801a 0x360068162808f 0x1c20b1c0ad00e1 0x33405d426d8192)))) (q (q (q (w 0x5636580148177 0x17fa137c6cd0649 0x1772139c60705da 0x51c074427782c2) (w 0x1ec421b882281d3 0xa660d388fa852f 0x6960d2822f03a5 0x8be414843f107d)) (q (w 0x6ba14dc5c91001 0xb0c05185eb093a 0x25ac11984f6853b 0x209a151c8d30bd6) (w 0x1d420442af8b4a 0xafe02e83bc857b 0xc1216ec44105fd 0x16242ca42e582d6))) (q (q (w 0xb9e4728643111a 0x1ee03f807b069d 0x9be02b867704dd 0xbbe19983cf06c9) (w 0x75e0eb81f703b1 0x75c0da8acf03e5 0xbbc02f83b9065e 0x3bc46b41d98086)) (q (w 0x3bc49a882283e7 0x1b7c021842b0252 0x76413c81d48253 0x27cc34142798086) (w 0x215c21580cb8196 0x4a413c42ef8dbe 0xbbc42b86df0856 0x5c38e41298f86))))))) (q (q (q (q (q (q (w 0xe5c02f8823067e 0x101c0aa89cd06ca 0x1a0a0aac7c30086 0xa941af415182a2) (w 0x8e441482bf01ca 0xf5450642a588ce 0xf541b142bf807a 0x15b415f42ef8686)) (q (w 0x32c02f8823054a 0xa9619987ed050e 0xa9420480170181 0xcbc19980cb00be) (w 0x5e41388230086 0x220c09181690151 0x6dc02182ef03aa 0x75c19788270376))) (q (q (w 0x54402f41238086 0x208c20483330246 0x48c05580168247 0x1b7200bc7c302aa) (w 0x10ac09480170062 0x1b0a00bc6df10ae 0xbbc01e403181ae 0x10c2158aef0247)) (q (w 0x5c219883d0dbe 0x5e00b84330f8e 0x234a094caa500bd 0x19944694151893e) (w 0x474394415587be 0x14140b780dd03aa 0x1e4400b842b0a1e 0xd4458a884481bb)))) (q (q (q (w 0x101c0aa80dd07a6 0x125421585c70b8a 0x3762f280170b86 0x37400b849513c9) (w 0xd14269822881bb 0x2bcc093411d8c86 0xbc44b341278182 0x2c405c826c82ab)) (q (w 0x5a6157883c8163 0x1dca0ebc671017d 0x2b435142a592c2 0x9bc38541138226) (w 0xc9c0f8426f8e12 0x2264384894d07fa 0x97a0f8c6b50cee 0x10b44fb42af816e))) (q (q (w 0xbc61ac8ad2857f 0x210a0fac47b03e9 0x16a418442f98af2 0x2ba409442ff860a) (w 0x62c24a844d0222 0x2bb41cc889e8253 0x18342bb87c9046a 0x28543e44301908a)) (q (w 0x179c422860d0aee 0x28fc48e43018602 0x572184c3dd07ae 0x1bc436686e9112a) (w 0xd9c236845c82bb 0x1bfc31386668627 0xc6e42388391316 0x1092047c1c7011d))))) (q (q (q (q (w 0xd144a2859901f2 0x16142d540f9888a 0x19040ea41c79346 0x1fe459987b6863b) (w 0x3441c3812c8653 0x25bc27585dd0bc2 0x34636586ff0e12 0x11ac4c5853f0111)) (q (w 0x4b637586951166 0x1fcc0d785870731 0x24c43de87d3046a 0x11741b38607025a) (w 0xa043d2871b08d6 0x17343f7866d077e 0x1fe2140c7f10fda 0x1fd43fb82810b86))) (q (q (w 0x28540b6893e8503 0xce611a83071152 0xd2611a838f035d 0x56313815d0029) (w 0x1b340ae89b5046d 0x31402f434f8de2 0x31620384090666 0x86614f821903c9)) (q (w 0x1ba425c838302c5 0x243d641638b82 0x20442ba87ac86a7 0x6fa1afc439087a) (w 0x2f441941bf846a 0x1eb414387ef0f8a 0x52c41b40bd8516 0xc3838a2311d2)))) (q (q (q (w 0x20b441780291002 0x1fbc3e2881f017a 0x2a3c41740bd850e 0xa1c3f787c5017a) (w 0x7ca05ec28b0f5a 0x113c06582790306 0x2f605e87da8297 0x7ce144801b0f59)) (q (w 0x20bc0f98a450fdd 0x2ae205ec7c5017a 0x8d41838a3f0dea 0x98420441f3835e) (w 0xcc619882bc84f3 0x14140f982fb0106 0x124c1848611137e 0x5ac56941f3835e))) (q (q (w 0xc1651f8305029a 0x1eb417e89930e45 0x34a1bcc81f0fde 0x1b8c3e240d385c6) (w 0x8e429642e39066 0xe3613887c4870f 0xb8c0c2893f105d 0xc2c11181d48723)) (q (w 0x2cdc2868053135e 0x170421583910a1e 0x18442ee86ff0c4e 0xe342cf85a10aaa) (w 0x7521cbc0bd05c6 0x142c1118177078e 0x227c24d81890616 0x1684308856b11a6)))))) (q (q (q (q (q (w 0xe440c7430b8b3e 0xe5c23380bd0c22 0xb8c1c6830b106a 0x20dc2c784ca831f) (w 0x142a0c7c2e3031e 0xe5c233818f0722 0xe342cf830b106a 0x63e41982e30c22)) (q (w 0xb8e3e28539105d 0xaf2185ca51105d 0x39c06242bd81ce 0x39e0de87c4818b) (w 0xbb41c6c9710f89 0x15a429681308723 0x12d43748131912a 0x63c41688cb0b82))) (q (q (w 0xe5e12082d3017a 0xe6e0c78643002d 0x28fc417834d09f1 0x1fbc13d82831066) (w 0xa0c07387ee8507 0x55c04e40e7905e 0xe9e1a2882e8507 0x1eb43e281831151)) (q (w 0x1c2431385c10512 0xd7c2bb893f0be6 0x63c416860d0586 0xea6299882e86bf) (w 0x161c41b82d306bd 0x20bc2e488010752 0x20b421e835286bf 0xb9c08f4353831e)))) (q (q (q (w 0x170437588b304ee 0x20d40c780bd06a6 0x14f41d3882f06be 0x39e41980e704d6) (w 0xd7e2ad82a70cb5 0x225c4c881b106f1 0x181c41b873911ce 0x1f1415080770672)) (q (w 0x20b413b8937023e 0x1bac459853d103e 0x1ba43148569112a 0x5c41a80bd0b82) (w 0x20cc00482fd031e 0xe3208fc0e7105e 0xe4441b88e7059e 0x17043748895023e))) (q (q (w 0x207c4168835017a 0x20bc0c780e7002e 0x20bc52287c4823f 0xa2415289c486f3) (w 0x1fbc00487ad05fa 0x47c2e4880106f2 0x63c073881f105a 0x200208fc76701cf)) (q (w 0x20dc1cb82a58ba6 0x20d41bc83530fde 0x172c0738831023e 0x992073c0e71062) (w 0xa43e2411f8566 0xe6c40842fd8fde 0xd4e0c7882d0872 0x1f121bcc04f1001))))) (q (q (q (q (w 0x13321c6c82f10b2 0x2fc08b801103f2 0x1fbc11c852d0d72 0x20bc3938511071a) (w 0x15a444a86eb11b2 0x39c3ed85c10dd2 0x12d42e288311022 0x1ce441688370966)) (q (w 0x12a41a9818f0b86 0x170c39c8643105e 0xe360c7882f0952 0x3cc5248a390851) (w 0x1fbc3e287ad037a 0x39c3ed82870516 0x170c39c838d105e 0xa6a0dec18f0952))) (q (q (w 0x1f6c3f782871196 0x20dc1a981bd01ce 0xde20dec82f0b86 0x39c0c785c9148a) (w 0x6f60de882f0b86 0x5dc0b788bd0f89 0x1f120b7c60d037a 0x18340b784df1246)) (q (w 0x6f42e1818f1066 0x1bac001889082df 0x1f6c00b84d90b82 0x5bc41a80bd01ce) (w 0x6ec18541bd831e 0x6f404e85970f8a 0xc4374409d905e 0x1eb44088667110e)))) (q (q (q (w 0x1fbc0b081f9011a 0x20cc17181b1122e 0x137c1a683c70616 0x1f6c41681bd013a) (w 0x20d405e882f01ce 0x20c2018c18f02de 0x13642f8852104b6 0x225440085cf106e)) (q (w 0x1bac37486270006 0xf43f787ad0cce 0x1c9c41987c5126a 0x20bc07387db105a) (w 0x12a40c7816f106a 0xc40ba817700fa 0x225403685f08063 0x1b637586e91166))) (q (q (w 0x170437580030549 0x2f4417803106a6 0x39c3ed816f106a 0x1b425980be813b) (w 0x6c44cc82fc8363 0xc40086e9112a 0x20c40fa86ef0102 0x1f6c04e89a10e4e)) (q (w 0x170437588b301ce 0x2f4417803106a6 0x63c416816f106a 0x2741c382fc813b) (w 0x20043748569112a 0xd4c2e086eb0006 0x1f6c05e882f0062 0x1d440b7883501ce))))))))) (q (q (q (q (q (q (q (q (w 0xd4c2e086eb0006 0x5bc41a80bd0062 0xc607387db105e 0xcaa04ec23f0199) (w 0xd040ea40bd870a 0x5be04086a481cf 0x1ee2062c96b0189 0x170400b843d03f2)) (q (w 0xda41b3826c831f 0x20e455888148363 0x7d61cf86f4837b 0xc212dca310e0d) (w 0x75c0ef429b8baa 0x77e2e8803083af 0xc2152c5c70061 0x13dc2f542e38b9a))) (q (q (w 0xff405a81e685fb 0x1b6a05ac43b07f6 0x14540f1409b8136 0x11ac3ee41e38a26) (w 0xa243d8430b8fca 0xd9e2e083538fe6 0xde62e08a031259 0xc21c2caf310dd)) (q (w 0x172c4ac438d88ca 0xe5e24e817c8723 0x17ea113c0f9044d 0x183c009439b8896) (w 0xe9e029865e8027 0x23a1d4c5890e3d 0x181c07a408f8c0a 0x32e22780ca81eb)))) (q (q (q (w 0xb12013c02703cd 0x23c51a41e78c1e 0x13602680d8858b 0xc4a011c0230161) (w 0x112c00240b187ca 0x36610089d8800b 0x762189c43b14b5 0x4744c341d9889e)) (q (w 0x61e4a48186823b 0xe1a032c44f00c9 0x41014387850e 0x7c61f581f08003) (w 0xc20f1c5b903c5 0x133c018420386e2 0xdde1bb803086e3 0xc21d5c4850061))) (q (q (w 0x122401843b9890e 0xf1e2458030877b 0xc21e9c4bf0061 0x130c01843f18982) (w 0xff6269803087e7 0xc21b9c3730061 0xdd40184403891a 0x4de22a81368063)) (q (w 0x175a1bac45509bd 0x13141fc440b88aa 0x50e2dc814287f3 0x21d2c4b10749) (w 0x12dc0f84001847a 0x78e2db81e283e3 0x2932045c6f90115 0x24bc0ea441195aa))))) (q (q (q (q (w 0x9ca20ac44515aa 0x156451844178b1a 0x4b61f586eb025a 0x17042d9823501d5) (w 0x5c3ee87e5025a 0x12a41dd87d90b86 0x163420b81e10ef2 0x1f8438b82e300fe)) (q (w 0x4b617686070b96 0xbb409680d504f9 0x8d40aa831c81ab 0x181c06a892b0e86) (w 0x3d43dd407b80f6 0x135c18640d58fc6 0x9da0aac2350faa 0x22cc2e187e50616))) (q (q (w 0xb8c06a85cb0dd6 0x9f40ab8b0e863b 0x4b430382ed03d2 0x22f20abc0d50fc6) (w 0x75413e87bb02d6 0x4b430382ed15f2 0x5c2e0807b0fc6 0x3543f1831d02ae)) (q (w 0x14740fe830680f7 0x10c487876b0862 0x1ec4958743046a 0x7e43ef407b8c0e) (w 0x1ec2e0892d0dba 0x1ee3f1831d01aa 0x35641486c51035 0xa0a096c6050ef1)))) (q (q (q (w 0x7a41398607011e 0xff41b881d482af 0x7f61d68af083d3 0x2fa141c12f0be5) (w 0x12b4068431d918a 0x75e10381d6882f 0x106651283dd158d 0xf5e1eb83f10a15)) (q (w 0x106e11682210b61 0x84220ec185127d 0x17a108c363078a 0x9f21e2c3b9078e) (w 0x1a9a20fca21161e 0x92c07540cd819a 0xf5454881ca8847 0x1fca03fc23500fe))) (q (q (w 0x10c58b83d5007a 0x72c2c4803c884b 0x88604c82350442 0x10c11a84250861) (w 0x2ca43a1892b0442 0x12b42358014884b 0x19f200ac6e9112a 0x112446b42c7858e)) (q (w 0x34c18340f181e2 0x10c40ff81da884f 0x183416341db8086 0x3820ffc23511a6) (w 0x76a163c2d905b6 0x1d0c59481db846a 0x253c27542d99256 0x88450a42db8be2)))))) (q (q (q (q (q (w 0x2bcc06088688443 0x10c60ef81608183 0x17c032804b15f5 0x285c0ba81730736) (w 0x109414387de8097 0xf403e807e80cb 0x19416c892b007b 0x1a32032cb290e86)) (q (w 0x11e423a82b1012e 0x62c025898280ff 0x113c06581f90086 0x25e0c180f08097) (w 0x1d2078c46f0ca5 0x941874183856e 0xf1451282330aca 0xcbc58c42878772))) (q (q (w 0xd8c1c280448563 0xf7c4be889b0382 0x7061a284450b16 0xa562dd829508bd) (w 0x1d2054c1370151 0x288c422413786e6 0xb6625682a4856f 0x2082197c33100bd)) (q (w 0x20aa1c2c8af13ee 0x20821cdc4ab095a 0x109650485f1095a 0x7b42a54433913a) (w 0x1e9c09087fe83db 0x9042888524886b 0x212c3da87f7104e 0xadc3e644439012)))) (q (q (q (w 0x16602c80c4889b 0x1f8c3da87911261 0x113e29087de818b 0x11564048b211095) (w 0x10ca04ec23d0139 0x26c2be4433802e 0x12ec07180ec8137 0x116e1f1800c81c7)) (q (w 0x21121b6c36d13d1 0xd142b9445f91ca 0x1082230c445108a 0x8ac4f4446387a6) (w 0x2032115c819104e 0x954297446594f2 0x95636888990d72 0x1c5a236c8b90e49))) (q (q (w 0x35c2b844738cae 0x11d637485690ee6 0x13ba23cc1f910ad 0x64c1128113020e) (w 0x2fc11b8249048e 0x180404986b90eae 0x226421c83e302f6 0x24e44a87830c52)) (q (w 0x41e275815d0225 0xf94374815d0249 0x4962348113895a 0x110a011c02313d9) (w 0x214c3fb880905a6 0x183c14e87cc8327 0x17dc19b862c844b 0x12dc1f5868713aa))))) (q (q (q (q (w 0x2024413851105a6 0x194429884b0fee 0x17242e282250d66 0x6740c94225854a) (w 0x89442241938fee 0x8960d787cc833b 0x190c26489411119 0xd44270423786fe)) (q (w 0x183c11b818b0a1e 0x211424a843f080e 0x29143e6419d833a 0x676422819d046f) (w 0x28e4ff80a30f99 0x28c1de85c90325 0xd72051c5c50012 0x1404281802f0686))) (q (q (w 0x13d41ac89ff15a6 0x62c5518a0f008a 0x74522862f0312 0x183c16180a31212) (w 0x12dc00640a3833a 0x4aa14ec7d70fb2 0x2ac05b87b50316 0x4ae28887cd0a56)) (q (w 0x8e409585c51095 0x20643fb8a6f0fc6 0x28e0518065033a 0x1f62095c3e51349) (w 0x26a0cec7d707c6 0x3b410783b302ca 0x2064115836d0d8a 0x28a076c827096e)))) (q (q (q (w 0x18c2051c845046e 0x1184051416587a6 0x62c52e889e8147 0x10ac307879101ba) (w 0x125420386550696 0x7e42b340dd8856 0x28c06e8b2f041f 0x5a403740a3908a)) (q (w 0x232c21a406f8fee 0x28c08e884481bb 0x270c06e87f68457 0x225421283850bde) (w 0x8ac2e086e90c52 0x3762e480a300ca 0x64a115c397035d 0x172406e822b0b8a))) (q (q (w 0x376051854d054a 0x64e46584a908e9 0x20f2115caa112b5 0x2bc403285c1024a) (w 0x1e0c0588106846f 0x8dc41e84ad08d2 0x1ba444a86eb0d2a 0x1942e086f10d9a)) (q (w 0xb6441e40b195e2 0x263c37488950dce 0x28c06e8af10b92 0x1ebc381882081bb) (w 0x266400641078fe2 0x1f32006c3e3112a 0xe1c04d40dd81ba 0x22542b4806b0972))))))) (q (q (q (q (q (q (w 0x10cc2e083eb0dd2 0x1943fb8017104e 0x5c03742378fc6 0x1bc0fc884480df) (w 0x172405180dd00ca 0xaa051c0dd0012 0x1104370808300b2 0x16652280a28057)) (q (w 0x28e3d4828b0fad 0x39a06ec44910b5 0x3cc06e80971336 0x1f3402c8844812f) (w 0x37600d87cc80b3 0x214a073ca3f083d 0x4c02cc5c300b2 0x24444d7857081e7))) (q (q (w 0x16cc44d878685b3 0x23bc44f82d9127e 0x16411a860d068a 0x614175830c85b3) (w 0x21d4145852a8687 0xd463ee8ae70f5e 0x12b42348659115d 0x27ac0bc82cf06a2)) (q (w 0x18341f285c9061e 0x1abc0798059046a 0x2bc416c881505b2 0x1834477889f01e6) (w 0xc3e02c85c5046a 0x17ac10d82231639 0x23bc44f8a150b5a 0xa9210dc2350c1a)))) (q (q (q (w 0xb642e18849061e 0x7fc04b82208447 0x1643068223061f 0x28fc3208a468447) (w 0x189c1bc402b8056 0xb3c41c88af0e12 0x544469840902a6 0x8d403284410436)) (q (w 0x171407982d90b86 0x16411182a50c1a 0x88c30682350056 0x1834187402b80b2) (w 0x3cc015884881e7 0xae02c85c305b2 0x6ac24c801b0299 0x5b446985eb04c6))) (q (q (w 0xb0c48188a91402 0xae02c802b0c1a 0x15d40d7856b05f9 0x3ce11a860d0586) (w 0x21ec37483011405 0x201453383eb15d6 0xac07987df1046 0x291435782a50b92)) (q (w 0x16400980590b8a 0xc1c1ed889e81e7 0x18341be8a0d147e 0x53602c8561046a) (w 0x7fc457845304dd 0x266c4f585ad059e 0x6f447780d7113e 0x208c533846903e2))))) (q (q (q (q (w 0x5c1528839102a 0x17b411a860d0056 0x164522814d01e6 0xbf2079c0590026) (w 0x18344778221113e 0x22a450088d3046a 0x201a0a6c60d0586 0x7a0a8c7f51196)) (q (w 0xfac25b81510a22 0x5c15286b30b8a 0x3cc0a680650056 0x19743ff401f80b2) (w 0x5c00f88210fda 0x1640a680650056 0x4c2e482a501e6 0x2914424401f80b2))) (q (q (w 0x882079c01f0b86 0x191c33589b903fe 0x1f9c1cd82390a22 0x183442087fb109e) (w 0x7c15285c507d6 0xac00b80f300b2 0x170c41541538b86 0xac079814d02a6)) (q (w 0x164009801f00b2 0x4c02787be8027 0xa8a00fc5c90b86 0xb0c30685750e0a) (w 0x96448384da8057 0x8cc247404f8026 0x1834009827b060e 0x1f2200ec01d0586)))) (q (q (q (w 0x7c0158013009e 0xda405d404f80b2 0x11740ae8103012a 0xf940af834f136e) (w 0x22bc375869508d2 0x22542f885790f06 0x25625685c10dd2 0x20943fa84b10019)) (q (w 0x3ce0048af08177 0x1efc25685110769 0x1f443e587bd0f82 0x171415280130f8e) (w 0xac2e1804f0b92 0x7e00987cd003e 0x2dc29585c90391 0x1e8428883e50876))) (q (q (w 0x3ac3e587bb0f82 0x79c442402b8026 0xae00f802b0316 0x13e21d80b70a55) (w 0x1f2449f83df0165 0x171401582a48167 0xcdc01c402b80b2 0xfac25b84370d0e)) (q (w 0x1f443e581c90f42 0x170c2e285c90f86 0x1640948045054a 0xae009802b003e) (w 0xac01cc34b0f91 0x2ca015c013003e 0x1ab43de801d05d6 0x1e843e18511096e)))))) (q (q (q (q (q (w 0x4c3e887cb0f7e 0x183c2e285c90b86 0x4ac02c8a3d140e 0xe400f802b054a) (w 0x18a009c01f0026 0x12545088ae90ad6 0xac02c80130586 0x765358013803e)) (q (w 0xc4c11e823f004d 0x9543d0801f809e 0x170432d86eb0556 0x281c28887cf0d12) (w 0x1f2c522801d0026 0x1eec3e08a4501d6 0x4c3e7401d948a 0x164c01d827c8057))) (q (q (w 0x25a451f833f0386 0x15fc48385331392 0x152a00ec01d0073 0x1b5409e81eb0016) (w 0x1bac12082450486 0x196c2e089e30b7a 0x58406f83830626 0x1e8c3ec819d0fa6)) (q (w 0x1c5c4e387e10fae 0x4c0328a070fca 0x2a0c11c804e8017 0x4c3fc8abf0f6e) (w 0xffc0a1801e80b3 0x226405b8011022a 0x7e2e086eb11b2 0x1ecc3d58b270f49)))) (q (q (q (w 0x9dc23f8071003e 0xaac15686eb1166 0x19432d84730b82 0x194503805902c2) (w 0x277c08087fc803f 0x205c40d85570f82 0x281c005801f00b3 0x77a005c01300ca)) (q (w 0x170407186e9053a 0x1f5c3ec819d0fa6 0x19450387170fce 0x1f3a00fc01d0016) (w 0x77a031c0130dc6 0x1704375889913de 0x2c92059ca0700ca 0x1e941c180e303c6))) (q (q (w 0x2dc05941038f56 0x18a404886bb0206 0x1bac37488b30ad2 0x281c03184730b82) (w 0x74005857f00ca 0xe443e840b3803e 0x2e00e800b0166 0xc3fe81010f81)) (q (w 0x206c059c5c10dd6 0x194503801f0016 0x3e4005c013003a 0x7e49c8164803b) (w 0x148400987e502c2 0x10ec2e086eb1166 0x19400587d70f46 0xf940b24103803a))))) (q (q (q (q (w 0x2afc3db8239009e 0x7a094c0130ff2 0x5842e086eb1166 0x3c200fc0650252) (w 0x1ecc23182390a22 0x10ac21d8345044e 0x2c0948161003e 0x76081801d00ca)) (q (w 0x7e375825f03bd 0x7600585210039 0x1f0202cc01300b1 0x2e005801d04ba) (w 0x17a400883e704d9 0x22cc46c83e90d72 0x8ec29540118472 0x1edc405828b016e))) (q (q (w 0x1efa00ec013157e 0x7407587a10cf6 0x1444027410387ca 0x13e1f2867b100e) (w 0x172c03d86e30205 0x40e17185870b9e 0x162094c34b140d 0x172c03d81030146)) (q (w 0x2212005c00b0252 0x1bac459827708ce 0x28e00987e500b3 0x17043dd8a4500c9) (w 0x28e00580a30207 0x4a621783ad0fb1 0x1fe2051c00b0146 0xac0098b25148a)))) (q (q (q (w 0x19409984228257 0x20a455f812a8267 0x1702095c0130146 0x166095800b00b2) (w 0x1704239825f0dd5 0x4cc0fc80588257 0x48a02cc00b0146 0x10ac3e180a38086)) (q (w 0x2c02c83ad085e 0x41400f810280b3 0x1f9438b80590016 0x7e00581290026) (w 0x1262bf804903bd 0x18e02c857f00c5 0x414099812b03bd 0x7c02c800b04b2))) (q (q (w 0x5ec0b1401f80c6 0x17043748629112a 0x15fc37187c280c7 0xeb400f842f00b2) (w 0x4cc059401f8016 0x4c00f881b0fae 0x10ac05187c080b3 0x2e02c801f0016)) (q (w 0x132c0fd89190a09 0xf7c0dc85b30b56 0x18142c385cb08a2 0xc53a86b8803f) (w 0x12423781f080b3 0x6040cf404983be 0x15544d185770b0a 0x184413882350dc6)))))))) (q (q (q (q (q (q (w 0x40e00587de8147 0x2b52082c013108d 0xf7c56b850f09fa 0xa6c4024123888a) (w 0x226400189ef0253 0x10ec05b8a270dd6 0x40c00581050f62 0x10c10886e28207)) (q (w 0x11441ef800b0f92 0xbc442412b8206 0x10c15c8365067a 0x4ac22883df0f92) (w 0x2c40a800b0206 0x120405c80e48017 0x11bc14d402f855a 0x3960ed82708173))) (q (q (w 0x18440c58a410821 0xe9422787d88207 0x1f9403d87e702c2 0x1f7404689b30026) (w 0x1f0a095c0130fca 0x1f3c3e887c7074a 0x1f1a099c0130b82 0x14843e78161011a)) (q (w 0x1fe2099c0130266 0x50e009880b0052 0x4c1648049153d 0x2b040b088751382) (w 0xfec12a83ff08ee 0x50c35d8091004e 0x8e411e823f0266 0x4ac2dc85bb0476)))) (q (q (q (w 0x170437588b31132 0x10401140498016 0x2c09940238a26 0xc64026803e8083) (w 0x1ae4006895702f6 0x13cc06a878313a2 0x1bac5348a831052 0x17043748629112a)) (q (w 0x36009883f10aa 0x64c05f807f1369 0x36c0d081a3022e 0xa1435c8877070e) (w 0x216455f87b70ff2 0x20fc006852103f2 0x15a444a812b10aa 0x223c37886cd0dd2))) (q (q (w 0x2c2e086eb11b2 0x3600980490082 0x2a7c1f281df04ed 0x4c45989e30d72) (w 0x16dc28a8022807f 0x21341fb80108047 0x148442c82771582 0x1aec01186b9007e)) (q (w 0x223c020800d005e 0x226445988d90092 0x2c09585c10dd6 0x94c32d400d8026) (w 0x2b9c405815f02c2 0x2852008c0130476 0x743e7802f83b6 0xbc3d7401d8026))))) (q (q (q (q (w 0x13c37589b30f8e 0xf94008801d00b2 0x172c2c386070b9e 0x2c095800d05c6) (w 0x4623c8af0801b 0xfea006c00b001a 0x8f411f80271536 0x24435d88990b76)) (q (w 0x4c2e086eb1166 0x2dc02384f0803b 0x5744da802d02de 0x2a6c424808d1292) (w 0x24400e888f1072 0x225436681050d76 0x1bc444c88b311b2 0x4c2e086eb0dd2))) (q (q (w 0x3c400e8104804f 0x172c357810502c2 0x34591802705c6 0x1f5a006c00b0256) (w 0x34009881b0166 0x740088814803b 0x22aa006c00b001a 0x19dc30087bb01ae)) (q (w 0x19404287d901a2 0x10e43f284770e2e 0x3aa00ec0130fba 0x1f9c00e806510b2) (w 0x1cba00ec7df00f6 0x11dc127824d0d62 0x1b2438382da804f 0x299c0ed83e30802)))) (q (q (q (w 0x11dc11a87b11046 0xa2c5228839004e 0x2c00e80650846 0x25c3d84027801a) (w 0x108c522828b004e 0x340058065003a 0x108c52281051092 0x2c0068065003a)) (q (w 0x2bc40a08856804f 0x26b43b587b0805b 0x181c1768a650106 0x8d4522802d004e) (w 0x19400e84230516 0x2052005c00b001a 0x2c3eb8423148a 0x20a2005c00d00ca))) (q (q (w 0x266439a8a6908b6 0x4c41f8855112a 0x762dc8022801b 0x8e52281db0079) (w 0x2142013c00b0fc5 0x202201ec0130016 0xf400187cd0052 0xfe00585c10dd6)) (q (w 0x209a020c01310a1 0x1aec3fb801d164a 0x22cc44c803f0082 0x2c2e086eb11b2) (w 0x9c0058461003b 0xfc0058b2e807f 0xfe005803f041e 0x11e0328a450845)))))) (q (q (q (q (w 0x2c4228027007e 0xa6a013c00b1032 0x7e442c8a930162 0x1bac00e8aad1166) (w 0x214c00885c10f9a 0xf400580270fc6 0xabc37540118026 0x20f421c89b302be)) (q (w 0xb8c008401d8e62 0x2c01387e3003a 0x2c3f18047007a 0x2c422800b1032) (w 0x25e411681d48017 0x2a2c022893f05de 0x1eea008c44b110a 0x10c43f2401d948a))) (q (q (w 0x2242e040278026 0x47436e87d9007b 0x15fc49287dd0a36 0x2c2aa81610aba) (w 0x4c3dd87170fca 0x28420e86e2807f 0x4c233830b008f 0x223407b893e8093)) (q (w 0x13637184a10b32 0x1c64215892d0fb2 0x177437f86270b82 0xfc01187a30092) (w 0x4c3dd87e50016 0x7ac09e403f8fc6 0x14ba024c8650a92 0x1c40f781eb03da)))) (q (q (q (w 0x271c024812f0d2e 0x1c5c00583f50fc2 0x1e0c1d9809a8093 0x1f6404286fd112e) (w 0x2664024853d0a42 0x1b4436a88950c52 0x170432d86eb0dd2 0x1f74496847b08fa)) (q (w 0x1f940058467008e 0x4c3f180230f46 0x24b40b287d88093 0x1bfc31385c10e32) (w 0x1e8c01380490bba 0x1f8c3e987e50046 0x743f3803f0026 0x1504190401d8f76))) (q (q (w 0x9e308801107be 0x5c3e1803d0f8d 0x15743898521004e 0x1f3c3e6851b02c2) (w 0xfe00580130aaa 0x2824488888d0f85 0x25e444a8577127e 0x14c2ee82330df2)) (q (w 0x4401384670642 0x239400b40498c22 0x15dc027c6270b82 0x1f1c4c584970dfe) (w 0xfc01587cd0092 0x1fc7d10016 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,229256563482677),(2,123709353722012),(3,17047576702),(4,12215296153),(5,1736884),(6,124830962830123879337992247),(7,118210252169375),(8,8892371098751750283432),(9,253),(10,113945944534676807785054232),(11,15034138713),(12,1040449173949014168),(13,12148088985),(14,1144041311025168436),(15,1148550411634614425),(16,41784394874889),(17,1085494515870277785),(18,72846488553453821007102113),(19,8892393620048757563560),(20,127006143865001),(21,1376380),(22,8892339566405049720921),(23,9445818464103451402393),(24,113813078171738),(25,633893310161398315570353668255),(26,14094456513075770474590),(27,123709353795756),(28,132506923622583),(29,873798943896756375),(30,20771398459451676054962170221189070852),(31,9371986419925696340024),(32,1966204),(34,11275534473),(35,8892371098751750283433),(37,69823768076944792406532249),(38,72846304040972139433205929),(39,1896146300510666808),(40,479133691420894652428419247478206160379908),(41,15906611389),(42,17114259622),(43,3449173),(47,13691617436),(48,115460680878412492402704443),(49,172884213368338351130790261101674874765316),(50,12215287865),(51,106397868775004647488847904),(52,8892393622248183341226),(53,1860056470931300383),(54,7646782895129538139507718124453892),(55,72543814282095359415017528),(56,1747438439814627332),(57,1540284404982276118),(58,959373385405841557),(59,1067480119575486633),(60,112162334122140),(61,17114234932),(64,1769956437951479812),(67,1783467236833591300),(69,1855551773201621045),(70,563009333559468088),(71,1148550411231617205),(73,38094992005958829986393035112857165869070951038980),(74,2576130968151978044659802296483844),(75,118209782292633),(76,132502493905049),(77,499957837989265438),(78,1787965339506991108),(79,12617996333166656790595),(81,113950150887791946552565885),(82,116558635663509),(83,7527127365519842476188),(84,480376956270796361312477806683),(86,213860246470686),(90,6896247071901495585128682184916996),(92,102812726566997),(93,8377214586930771979299791997411332),(94,871607714227388235540909826114),(95,215509513912350),(96,7933059325079707730073),(97,873797844385112213),(98,1693485415649411224),(99,93696436884974090198638617),(100,1751936541212688388),(101,117109331042457),(102,1517749360589422596),(103,1013428677709832349),(104,8518926508086191019344079693971460),(105,13825990843),(108,15906283693),(110,16107610265),(112,34897276695314462112668396389839795125444950556676),(113,4685864854622810071071),(114,1085491217335394457),(115,127008023101623),(116,237712598388891330330898038788),(117,12080971833),(118,72543445338174245275656248),(120,4612172461069321281586),(121,1008922876978831449),(122,140203907621033),(123,968380583385489559),(124,127008694263991),(126,314460346836157933512206548996),(127,8523368657781697798295),(128,116560783286356),(129,1085491219684319385),(130,1884284),(131,846818694613124729513980969051),(134,1261056277933662213),(135,1765480878152605755),(136,8892344072205713907872),(137,933445176927096135124158971989),(138,1751946989861617668),(139,1769961388371099652),(140,2535489386385262585726113167949828),(141,1787979085415464964),(142,1144041313979261141),(143,12550840468),(144,12618009845614806229017),(145,9445818462457204277463),(146,113945944449108414865014869),(147,65289927318515054672027784),(148,15435776058),(150,9408924975959052370094),(151,1751970081485447198),(152,1022576859755485869136312418334),(154,102265051635863),(155,64382863973879465500647514),(156,1144037465016746073),(157,29017724957496355705962526),(159,77380144799410672119701680),(161,1040424430977105974),(162,132506654793897),(164,123156108107928),(165,117110270664857),(167,132506252083311),(168,579412160151356907172792041528),(170,77380144799402973793280169),(171,9408924975958381224117),(173,968391030960627865),(174,13909417042062166655007),(176,15704498285),(178,127008694263898),(179,115463853326510728799469599),(180,131956429471839),(184,8781713157804114108586),(189,115465033918149040544563231),(190,120960709206221),(191,767599599042507517036168462398),(193,7859186777094219964565),(195,940872817863784683876055998468),(198,1008894837821505688),(199,113648399030219254556008504),(200,1751948089373245444),(201,933476613019931429339033698359),(202,126034132481866612198375459),(204,102816619602077),(205,102266125508775),(210,95119098560675),(214,94569275629730),(215,117111680049321),(216,264946674236677399775751061508),(220,1153054011261845679),(223,1085491217872265369),(224,1085494518890553519),(226,8523364145387386757278),(227,9445818462456062918812),(229,8486322025807276744857),(230,127007821332569),(234,13825851550),(235,23576378033471526839533598),(236,7859245321139791298713),(239,1925210),(240,9445881516149851152574),(244,122609976328282),(249,72846082639509206857064617),(250,130306625151181),(252,15503909017),(254,8892371098201658916953),(257,113813212455002),(265,117661972283475),(266,633898146676459634463824584912),(267,4686036005155095937084),(268,579425760862250241043085934746),(270,127007418998942),(271,1711436583984865309),(274,131955691192501),(276,127008559906974),(277,6937138746271824741992624894763066),(279,9298136411375064055894),(280,1085467027609821320),(283,594278926598907168829802889307),(300,132506654793881),(301,1724947384008187995),(303,126035128790719469157810180),(312,132506990682281),(313,1148550412104351927),(315,208922913775708),(316,8117540287062388154533),(320,68626567876268859242239364256701808694),(321,14353287334229856206878),(323,77380144844449417507807322),(328,1013428677844066463),(330,104575551798932478733279283),(331,126458199736409),(332,102816485286051),(333,1531994),(340,1711436584052023325),(344,127007888851139),(346,9445651802879423676575),(347,140203840168105),(349,102816485318825),(350,990910679572979874),(351,38388006945221697059070014),(354,9408924945719529644184),(355,34897276695314462112668396390467033971243557781508),(357,138554371817629),(358,1085498367919390909),(362,1711436584387567645),(365,63477776803668650371882496614585827416),(366,118211795878083),(369,2089050),(370,855787295105867927),(371,132506655056085),(375,1085494518286508168),(376,64080669322391963481424024),(378,140203236188335),(380,1053968765165625423),(383,1085497815076405408),(385,1148536116775075993),(386,67707446803754949526552728),(388,1085491219281666229),(394,1085491218006483097),(395,69516112662215539636289564),(397,76170813146861240666464281),(398,14463967798669093486622),(399,1040445327134982280),(400,123709890928812),(402,7140255034238923286921632906141781),(404,13873086550601439871064),(405,1459212463857246274),(407,66498890031610685111419036),(408,8117540287063461896354),(410,116561924366530),(412,9445818463007362482345),(417,1153045211947335839),(419,67103352950426298599358622),(420,8892389116448324624553),(421,15503990999),(425,126456052252729),(428,7822234731155253559447),(431,4612167951969988050989),(435,1693479915943559256),(437,7343049350197241128486661276581930),(438,4685882870122777395256),(440,122609976598618),(441,112713566543962),(442,9371954918370355429467),(443,129206509461594),(444,13872987494501261180984),(449,562997787882004536),(450,14094321396286896169022),(451,14094708658021262073903),(453,14094708658021262073887),(454,999920077112557658),(455,1085496718316380336),(456,1085496718316085374),(458,77379554490087315307069596),(460,1153054011731583152),(461,1144031959606616155),(466,13909417057455664980053),(467,140753394966718),(468,1153054011597578447),(469,123709890928730),(472,1085491218543575176),(475,15503646883),(476,123709890863194),(479,1008923976489754678),(481,122608902586519),(482,123709890592858),(483,123709890469978),(485,1148550411634614431),(486,1085491217872265376),(489,123710025162842),(491,77380144799410671515336794),(496,1153054011731837153),(504,123710025097306),(505,123710024704090),(508,1040455223410860239),(510,122609976205402),(513,121510330736730),(514,1153024870512328767),(517,1144052859522203739),(521,93694961127440391994794022),(522,123709487956126),(523,8518926508086191010336330683416580),(524,72846082666531904535568537),(525,9445818463005818871975),(526,1085498917339799713),(529,11274756149),(530,14094321396286896324699),(531,1153034766922506416),(534,1724947384008138837),(536,8389501018),(538,846815671265422886587582595127),(550,17114726583),(554,15238091597450001924149),(559,16108077271),(560,16107970775),(562,628929759656606167078128779319),(566,186931338715141),(569,100067638444037),(587,4686036005156035502171),(599,103366736637257697078992921),(604,15237582610421116452943),(616,1711436585126076501),(622,1720444882952609847),(627,84628054283738580041015304),(634,130303403532450),(637,855783446815178909),(639,130857387237539),(651,1878059874324602930),(656,132506923622615),(662,115463853326510728799469615),(673,1711436585058967643),(675,1630371791967707210),(678,131956428963929),(679,131953610391609),(680,8818602124757169373347),(692,3383607),(695,138554573168874),(696,127008492937366),(706,132507192090782),(721,9372081013107238641757),(778,9445746397715669581984),(787,3449209),(788,3383639),(792,127008694321367),(793,140204644991034),(796,130869835760325128897200163),(798,227055728476210),(801,127008492937429),(806,1878059874593202226),(813,563009332955283512),(819,206714696015897),(822,3383643),(823,3186987),(827,3449175),(831,3088695),(839,3187007),(840,3137917),(842,3416411),(844,3252549),(845,3187015),(848,3219787),(852,208915598368813),(855,15705358435),(859,25569198136),(860,229254751731762),(861,208915598319661),(862,1720497661725335607),(864,4686036005156035461182),(867,113262516822174),(870,3514721),(871,99517077930132),(872,3416421),(873,3383659),(874,3416427),(876,8892398125847408255189),(880,968380585264734377),(881,132507124900009),(882,16106864698),(886,945889565199456727360825081922),(891,100066833662009),(893,15503908975),(894,103366625961301252495564825),(898,14295670941),(903,9408911461311208661161),(904,1261091464453488645),(908,206714024951833),(919,12544222869869589585940),(925,17113784429),(926,131405465313438),(931,123709488226454),(939,12544222867670566584397),(944,96768366002329),(949,96768365985945),(951,115461787683056913834795062),(957,12986944728738600509472),(961,210015244501039),(965,4612172461069388365874),(967,37782916801083178608140338),(968,131955757875289),(973,227054654545955),(975,8892344074954157187225),(1002,12282355881),(1067,123159665344601),(1068,127008022913193),(1074,1720444884026351671),(1075,9408924975959052574910),(1080,93694961032856553415655449),(1086,140203907670231),(1088,15503909030),(1091,118211795796118),(1098,3383679),(1099,572017632325853240),(1100,3416405),(1102,25703415864),(1105,14093884482798926389303),(1107,132502493905032),(1108,1153054008375845024),(1110,1148541614467752086),(1111,1720444883154198590),(1112,17114259606),(1113,3416445),(1114,3121529),(1115,12544348973408136634373),(1118,1153054008510062752),(1121,963872587053187123),(1122,210015244378174),(1123,130857386434599),(1125,4685896381469670441015),(1126,130857387474983),(1127,8781690623862655754398),(1128,3514649),(1132,3416373),(1134,132506655056079),(1138,15973802199),(1139,1720444883154165822),(1141,12550856854),(1142,4612172457220829257748),(1147,1085471976418779296),(1148,9408911461311745548457),(1149,12550840484),(1150,1148544913002635433),(1151,6973684508163130433672),(1152,127005338443912),(1153,1153054008510218409),(1154,77380144799410672119767247),(1155,16175128783),(1162,9445818456959444811936),(1163,132506923622598),(1166,1085491218946179253),(1167,229255355711538),(1170,1085498367919530153),(1171,208915598762076),(1180,1711436585126027349),(1183,132507192058014),(1184,819742003801809045),(1187,1071983718196240547),(1188,208915598680141),(1189,1032479775090467379492092862519),(1192,103366625961301253300871193),(1195,1860056470931546191),(1207,15495828025202067570717),(1211,8892344075504718577821),(1212,132507124900016),(1213,132506923622439),(1214,130857387614403),(1217,123706400776342),(1218,127007418933417),(1221,1711436585126076507),(1223,1693485413501698136),(1227,1720444883153936415),(1228,1720444883153903647),(1232,1711436584387518493),(1233,132507057873052),(1235,4685882870121233842201),(1240,1144014371111813177),(1242,115465402853035462873514063),(1245,1085467027341361315),(1247,8892344074404938490016),(1252,132506923622566),(1255,11437233557518980341782),(1256,229253677752355),(1262,1148550411634335902),(1263,4612172455569615421493),(1265,441400597942829106),(1268,206714025189432),(1271,12544348970109601751060),(1276,1085497268072358046),(1277,12618144953603694714902),(1283,117661972496473),(1284,1720444884026613847),(1287,954870333856481429),(1289,9445818456959444811989),(1290,1153054011731837097),(1293,9372081019710080008285),(1297,140203236188329),(1298,13691756725),(1304,1878069771338784859),(1311,13825990839),(1314,15503646889),(1321,918833841128571028),(1322,1135030261601239129),(1324,112713230999688),(1331,1035951073959862367),(1332,9372081019710214209631),(1334,13691691172),(1336,8892402629996791333040),(1341,1135030265761988697),(1342,1144028117624897718),(1347,9297996782744386895935),(1350,114856217842503288603115616),(1357,1135033564967706709),(1358,106663500767381),(1360,8265105217605241397306),(1361,954852741670437013),(1363,9298167936026860560442),(1365,1013430876733087897),(1369,8634085149369223168093),(1373,767598994579597709721581092902),(1375,138554169589859),(1376,8265096208206829166646),(1378,562184688034353081380679391645083621376028),(1385,13825925270),(1386,123710025162926),(1387,9445818456959444811991),(1394,8892344065607100440745),(1397,1860040527677186101),(1400,123159530635353),(1407,103371053540188905022332950),(1411,1153054011597365424),(1414,1085463728806477960),(1415,968387181864665239),(1430,1148550411634155683),(1432,60153611234756722313895573175625154594),(1436,127007351922824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438090 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1edc09082e71051 0x29143fc800b0046 0x132024c013107e 0x2824414404d8896) (w 0x4c371804d0aee 0x1ba444a86290092 0x4c428803f0016 0x10dc02688288093)) (q (w 0x170401187b714aa 0x214401f800b0092 0x15fc49240498026 0x26a02cc55502c2) (w 0x282425c817b0f06 0x18a444a83eb096e 0x1fc025879080ff 0x11a03fc00b104e))) (q (q (w 0x164041c5dd08ce 0x193403f40858016 0x118437486eb104e 0x202401487f70472) (w 0x1bac4598003010a 0x11ac2aa82da80ff 0x225437588b31316 0x21637886cd0dd2)) (q (w 0x17bc0428023020d 0x22542128017070a 0x8d452286e90c52 0x22603f800b05ce) (w 0xa42a1811d046d 0x1fc0448809107a 0x22cc001803f0016 0x1fe024801d0dd6)))) (q (q (q (w 0x14c2f981850809 0x9c40238577127e 0x225430882350dc6 0x2c02c80830df2) (w 0x3bc0ec81d480a7 0x260c021804b1202 0x312025c00b0196 0x14e029804b08c2)) (q (w 0x5a041c1f90a99 0xfc0058053023a 0x12603f85c10092 0xfac02384670f15) (w 0x21541c881610016 0x13441540538026 0x213c288800b00a6 0x29143fd82390722))) (q (q (w 0x22d44c5404d803a 0x4c42a8841031e 0x214c1c88161009a 0x4c01f804910aa) (w 0x2c1d58010807f 0x2f2024c03f0f9a 0x21c2588699013e 0x1360a3838901d2)) (q (w 0x147c12881910d71 0x144c37640538342 0x1a6c029852f0b6e 0x1f1c026894900e2) (w 0x225436887130f86 0x1bc436686e90c52 0x177c2ee81470d76 0x5c2e086eb1166))))) (q (q (q (q (w 0x2c1fa802b0862 0x126024803f003a 0x1f3402482e70015 0xeac02388508093) (w 0x11a026c0130016 0x31203fc00b0756 0x6840eb404b8096 0x151c297854b0af2)) (q (w 0xc37240898a22 0x13402580918dd6 0x1bf2025c16500fe 0x1fe43db8abb118e) (w 0x15dc01180131052 0x22542b486290be2 0x5c53485c10dd2 0x21441738013148a))) (q (q (w 0xfc024804b0016 0x20ea026c013003a 0x37c044827512f6 0x8e401187af10e2) (w 0xe041c48a450fe2 0x1fc441080e90716 0x2914239800b07ea 0x15a444a86d50da2)) (q (w 0x177c2ee86bb0dd2 0x1bac45980030862 0x1fe02580170b82 0x17d43c184e70231) (w 0x1ffa044c3bf0f4a 0x17c41d984af0536 0xe1c07080ad0966 0x8c01080891332)))) (q (q (q (w 0x1ba43148569112a 0x1c437886cd11a2 0x177c1568a4508e6 0x1bac45980030862) (w 0x1fc4a480170b82 0x170437588b30d76 0x2c173804b002e 0x2b41d986fc80ff)) (q (w 0xa43fb806b058e 0x20242fa878300e2 0x1b344b786bb1292 0x22cc00188950c52) (w 0x1bac37486f10c4e 0x5c41385c1112e 0x1ae41e873102d2 0x1ac04880830b81))) (q (q (w 0x74025804d00fe 0x1f44024c049007e 0x12442980470097 0xfe005803f0756) (w 0xb7c10582070329 0x1a3c064805309ce 0x8403887b902fe 0x249c1f7847b0046)) (q (w 0xaac15685170d72 0x8e4459856911a2 0x1bc44ef865b0a22 0x20ac09c86eb0dd2) (w 0x63c0b0884f0ff6 0x12c1c88a4505ce 0x214c42a801d0016 0x12401f88410e6e)))))) (q (q (q (q (q (w 0x3fc10e401d8026 0x8bc43383f9115a 0x4c27285871052 0x10dc00f87b68043) (w 0xfac57586e90b82 0xb8c2e7880b0042 0x8600985cb157e 0x8e2c386071429)) (q (w 0x17043748aeb0c65 0x1c3c4148a7b07d6 0x2afc0158b2d0042 0x2c42885870b96) (w 0x4c00e807b05c6 0xf2c4ee812c8043 0x18141ef803f8372 0x11e00e87cd0b0e))) (q (q (w 0x5844c585cf1519 0x1bfa024c2e30b96 0x1f342c38049009e 0x11e010801d008e) (w 0x190a025c01d01ea 0x1154045404d898e 0xfac2e585cf1012 0x12c39d804d104e)) (q (w 0x7403d82e30016 0x1c3c00b404b8042 0x12437f86270b82 0x12600e800b0b0e) (w 0x117c41380170079 0x5842ae851b0b22 0xf641e873105c6 0x17042a681f9002d)))) (q (q (q (w 0xf44c586ff0c4e 0x11c0258049107a 0x7600e82e30042 0x16cc49f81850065) (w 0x9c190820103f6 0x4622583df0022 0x48a010c01d0f91 0x1612019c3df042a)) (q (w 0x8cc0198025056a 0x48c19084930aca 0x6c43378b30804b 0x1b64138403380e2) (w 0x211a01ec6110246 0xca023c013003a 0x9dc10f823f08e2 0xc4e886b90d76))) (q (q (w 0xce0b088b30daa 0xcc383814f1411 0x151a024c6af07d6 0x3a44bc83810aee) (w 0x1b5435d82770bbe 0x12e0b084e51166 0x742e080e5052d 0x12dc3c18048809b)) (q (w 0x1bac374804b112a 0x21244218823009a 0x2c1fa872d0fbe 0x8411a8047003a) (w 0x81422c80328093 0x4fc2bb859b0a8e 0x1b5413b846712f2 0xce35786111166))))) (q (q (q (q (w 0x12a416783a71425 0x9c42bb85f10be6 0x11c019870712f2 0x10fc01082350c22) (w 0x1f7c396800b0092 0xce00e88431092 0xcc1d583d31425 0xce02486110016)) (q (w 0x201401280a30099 0x1844010800b0006 0x7442487df0066 0xf40264025808e) (w 0x94375403d8016 0x21140198021007a 0x3d43e44021803a 0x8600e8021108a))) (q (q (w 0x18a444a817b1589 0x26d42ed852e804b 0x412b80510656 0x16ec1f681910342) (w 0x1c434c80250b6e 0x252435d8783010e 0x236444a86cd12de 0x1bc431386d11166)) (q (w 0x208c2e086eb0dd2 0x1cb441c8a67002e 0xc4417086e0804b 0x1cb411c809d0fe6) (w 0x1ae42e986ae8067 0x1aec40280870066 0x22cc00189491342 0x49a019c7c90e5a)))) (q (q (q (w 0x56c02181cb0366 0xde401ec0970132 0x8d422080330dd6 0x1f7c01288390f92) (w 0x2c1fa801d0042 0x199c21e80848067 0x6256811b0002 0x8d400080030251)) (q (w 0xcc46c80870f92 0x1cb441c89491342 0x843ef88b30d76 0x600583f5003a) (w 0x56c3b581970181 0xde43e482350ec2 0x212401280010dd6 0x7400583f50fbe))) (q (q (w 0x7442280470042 0x163c303802e8003 0x1ec42e080170606 0x1bfc18d87c90c4e) (w 0x21142e5827702c2 0x1ec423883908d6 0x2c010800105c6 0xf2000c013003a)) (q (w 0x202a001c441046a 0x4c2b7401d8026 0x9600988288043 0x20fa017c01310a9) (w 0x4c40d40338026 0x10e00987b6807b 0x184a023c0130ff1 0x4c39a40498026))))))) (q (q (q (q (q (q (w 0x13600982ca8097 0x2a1a027c0131535 0x4c55340538026 0x1ee0098a6880d7) (w 0x29ea03fc013157d 0x4c2d140838026 0x21e0098a1a810b 0x2952044c0130651)) (q (w 0x4c205408b8026 0x26c03680d08027 0x1e0c0ae89b5021a 0x189c25680150be2) (w 0x1b3446886e9112a 0x215a00ac46b0de2 0x28fc186406d83fa 0x2c32048c61107ae))) (q (q (w 0x132430a40998376 0x26e0c2861107be 0x3a04ec42d0be1 0x21943ff400f85e6) (w 0x204a04fc76f1412 0x28fc37040a188d6 0x7a2051c33d0682 0x28c22084210faa)) (q (w 0x2c0a587b0815b 0x4211828b00ca 0x2914075400b8fbe 0x600080650016) (w 0x2e25d82d70be9 0x1963f683a50fd5 0x204a058c8b70e41 0x2ce4c585dd08de)))) (q (q (q (w 0x205bc2cf0d81 0xeec1ad40bd8496 0x221c21080fb06ea 0x6bc05180ad0666) (w 0x52060c0010882 0x31641c87b1087a 0x1f22064c46b082d 0x100c0be40c18182)) (q (w 0x35600081af0197 0x1ec4062843d06cd 0x211400188491072 0x4143e480c101aa) (w 0x30602e81ae8007 0xc21f80cf000a 0x1cf40e940038002 0x9e40c2890514e2))) (q (q (w 0x22f41ee849303ea 0x8d421f8ae51206 0xc8419740c58002 0x35600081ab034e) (w 0x7d41ca841b15a9 0x33c13d891d00ba 0x36e0008309087e 0xe5424981a914d9)) (q (w 0xba42628905068e 0x33c14880db147e 0x36e3088001087e 0xf22001c0030f91) (w 0x83431c40e186ee 0x17cc2dd81150412 0x146c05f818707f6 0x20403885270a52))))) (q (q (q (q (w 0xb544cb89b51292 0x2054354808d08ee 0x226437988051072 0x1ba444a86eb1166) (w 0x2362e086f10d9a 0x1bc446887110006 0xb400d88490b82 0x1f240008003108a)) (q (w 0x16142d8402d820a 0xd0c072c55502c2 0x3a600083090c22 0x27bc3cd80af0169) (w 0x2be21d83e508de 0x1f243ea809b0829 0xb601680b5908a 0x232075c1670275))) (q (q (w 0x3cc42480030e5a 0x236000802d0006 0x3ae29688c501d5 0x90444a8569006a) (w 0x3be40287f305a6 0x10ec07fc0090f61 0x97a086c001102a 0x22cc07786a9015e)) (q (w 0x170437586e91132 0x1cb44028815021a 0x13940168003081e 0x1372001c849011a) (w 0x90444a856901d6 0xc082402d85a6 0x9c406c83c48007 0x23600083d315ae)))) (q (q (q (w 0xbe2057c4810551 0x1e0c2d783170ac6 0x22542bb86a90016 0x189c44b896f1166) (w 0x20e453386eb0dd2 0x1ec414b80050e32 0x6c1ed805d06f6 0x21143e48235035e)) (q (w 0x2e00087051046 0x142c4bb8185038d 0x210c3088309050e 0x17cc2bd88450952) (w 0x3f4031836d0bea 0x225425c86a9015e 0x1bac37488391166 0xe0c1d2842f07c6))) (q (q (w 0x208c005881513d2 0xc402872d1092 0x112c0f9400b8002 0x2254533803480bb) (w 0xc00b85c10dd2 0x112c15e40358016 0xb43f640638002 0x1c6433f80c6805b)) (q (w 0x1fcc41187b1015f 0xd41d58aab100a 0xd6000800b0006 0x208c16989a701fd) (w 0xc01a88050fe6 0x4c201ac0010016 0x17044f186e90a22 0x2054071824105a6)))))) (q (q (q (q (q (w 0x20143f9810d1046 0x212401a800b0006 0x2f40644003820a 0xe8409b840c8017) (w 0x24741eb8a3e806b 0x184402d8189078e 0x11b4390405b8002 0x6bc0fa8b06818f)) (q (w 0x421582350c0e 0x3ec0f0873c8193 0xbb402a88b102ae 0x150a02ac0010c0e) (w 0x32407a88390d6e 0x172c17188430f92 0x22cc05940c98006 0x90407840d98dd6))) (q (q (w 0xb1440288150fe6 0xb8c06487c90036 0xc2e586af02c2 0x10d440140038002) (w 0xc08240c98fd2 0x7dc1824003908a 0x29141318907035a 0x38e0008259076e)) (q (w 0x15540b0857f0599 0xa84512865b07b6 0x4173801701c6 0xcdc466841281d7) (w 0x17c44a886fd0aee 0x1e9c55087e90ffe 0x228c3d540ef901a 0x3fe3dc87af0f4a)))) (q (q (q (w 0xb4c29680810639 0x1aa44cb894905aa 0x20ac41087ed1186 0x15a444a86eb1166) (w 0x43600b85c10dd2 0x15e40a883490f79 0x252416a878300a2 0x1fc41df86a900c2)) (q (w 0x1b3437588b30ff6 0x15a431480ef01fe 0x234438886e9112a 0x2400b85c10de2) (w 0x400180eb05ce 0x152c1d780be80a3 0xd7c14780810a92 0x213c23d85df0a22))) (q (q (w 0xb54003827702c2 0x21c44e7884105a2 0x14406f8241015e 0x1c4407780ff021a) (w 0x22542b4862911a2 0x1ba437888b30daa 0xb9c00b85c10dd6 0x400180eb0012)) (q (w 0x15c41b88ad2800f 0x21640b080b306b2 0x41db82590a42 0x11417782f080a3) (w 0x14422983b7148a 0x22cc028c00104b2 0x9640e685c10dd6 0x1ac0c98ac080c3))))) (q (q (q (q (w 0x22cc0018277010e 0x1484035c5c10dd6 0x1c001806101e6 0x1943f840818002) (w 0x84c4a54065815e 0x21043fd881d010a 0x1704375810d00ca 0x204077806581fe)) (q (w 0x15a431488d10e22 0x170437486f1112a 0x1c030800901e6 0x8a2003c0010006) (w 0x9cc17a81750786 0x1c030c5871162 0x115c48f40818006 0x324120883b020e))) (q (q (w 0x18a4140898b0bba 0x170437586e91166 0xb8c1738087802e 0xc0b080810012) (w 0x20600080070b96 0x20439d80d90b81 0xb8c001887d002e 0x13d41d44007800e)) (q (w 0x9641ac826315a6 0x196c1508001076e 0x3e4503803902c2 0x1844522801104b2) (w 0x9c2040c0070006 0x46000801100ee 0x2ce31881c115a9 0x20743fe86bd0fd5)))) (q (q (q (w 0x624233846f122a 0xf842aa89a30bba 0x1844008857f03be 0x1b8c20e83cc817f) (w 0x6141f989148193 0xe7418f40d98c22 0x8b4119805f03aa 0x24fc4fc8979009a)) (q (w 0x2074097809e81bf 0x11bc238881700e2 0xa9c06f815901b2 0xa8406480450f7e) (w 0x9dc32d8467028e 0x234438880b302c2 0x1ba444a80bf0de2 0x7342e086eb1166))) (q (q (w 0x20400486110022 0x2060008003000e 0x18440408587007d 0x1e00383df0006) (w 0x1f3201fc00101ba 0x2060018a45000e 0x2e429800b1079 0x202205fc0ed10a5)) (q (w 0x1c44374889500ca 0x7342e086f111a2 0x1c40440658006 0x1ed405787f681bb) (w 0x214c08e806e815f 0x13fa075c003000e 0x3541d081b70aa2 0x124c19983d90662)))))))) (q (q (q (q (q (q (q (w 0x422581af0e0a 0x1f34040800301d6 0xd2c05f40eb800e 0x170431380030016) (w 0x1bc44688711000e 0x77c07581cd0b82 0x2e01f80030a7a 0xccc1e784030741)) (q (w 0x44c281af0406 0xc00387cd017f 0x4065822481d7 0x1be03788528197) (w 0x143e681b70349 0x112c1d580cf00c6 0x1c07580cb00de 0x2c00980010006))) (q (q (w 0x7340b2806a80c7 0x2bc016406b8006 0x1fec2888464805b 0xb4415884f103a) (w 0x1ac03284e501ba 0x73400385c10dd2 0x2c01f80810006 0x11bc13b402d80c6)) (q (w 0x22cc01680659032 0x18c0e685c10dd6 0x1c001803f0016 0xc03b87cc8017) (w 0xb6000800b000e 0x2c00381df0041 0x177423788188043 0x7342e086eb1166)))) (q (q (q (w 0xc0408009005a 0x840058555000e 0x21c171400b8002 0xc2e5816111fa) (w 0x8406080368043 0x1c005844d0012 0x8600387cd0002 0x1bac45985cb00c9)) (q (w 0x840e682e30b82 0x1c005844d0012 0x282003c0010006 0xd24000400b88de) (w 0x10a417581c48043 0x8a016c27f04fa 0x39a01bc00100ee 0x2ce403a403f91ba))) (q (q (w 0x6402286cf144a 0xb9c05f806381c6 0x1ea032c00104b2 0x22c46584a90c86) (w 0xbc03280470012 0x9c401340658002 0x4e01c8012804f 0x11c004808b1195)) (q (w 0xcc03284ad0026 0xbc00e8003004e 0x18a009c001000e 0x9e000825905ce) (w 0xaa008c6110021 0x1c001801300ee 0x3f414140138002 0x255c049406380e2))))) (q (q (q (q (w 0xfc012807b11ce 0x12c135803900fe 0x19644a8033005e 0x19402381930019) (w 0x1bac37486f10d9a 0xf4017806d0b82 0x196522802a801b 0x944f18241008e)) (q (w 0x340ef816500fe 0xa5435c400d807a 0x1bac45785110d2a 0x11a42e0889d0226) (w 0xf940198439095a 0x2cc1b6802480d7 0x34035806500a6 0xf4017801d0006))) (q (q (w 0x1c02080070026 0x4e511802a801b 0xb8c1f588e50049 0x23e421040538b0e) (w 0x7c0214065868a 0x1940128083086e 0x1bac2e0802b0856 0x1fc2c380530d72)) (q (w 0x4c02382410b96 0x1c00e8003001a 0xd6a001c0070082 0x1e0d783db0666) (w 0x382006c5bf0005 0x1c8403140138b06 0x2acc23d82a7132e 0x9dc2ef808508ee)))) (q (q (q (w 0x19a00ec16105aa 0xfec0858327019a 0x924123872f0eae 0x2a8c54e401f8b76) (w 0x1341c9803114a6 0x4c11a85af0792 0x45c31e40258002 0x20541b5829303ba)) (q (w 0x1b8435083111086 0x22542f982cf021e 0x15c42480b10da6 0x2254357801d0dfe) (w 0x294132401d9072 0x177c23382a1071a 0xf0400e86f904ee 0x4c0b080250aee))) (q (q (w 0x3ec0ea83a307aa 0x1f5405681e90852 0x4e00080970146 0x1e0008441000d) (w 0xb3c276817905fd 0x1b3442488af095a 0x268c4c582c10e02 0x16ba00ec0010aaa)) (q (w 0x2b4a012c3d50b06 0x96c00e4031961e 0x205200ec0250aaa 0x22bc256829501e2) (w 0x1be444a866d1092 0x74357816104ee 0x4c003800b1072 0x1f5401882350146)))))) (q (q (q (q (q (w 0x1e3e4800d100a 0x1eba005c0010012 0xd4a006c7f10512 0x1e00380030016) (w 0x752005c01b0001 0xcec5698a3f05ca 0x60c1b987d50646 0x6bc2018333081a)) (q (w 0xdcc19140138002 0x74c1ab81b500ea 0x101c009826111fe 0x100c11a8333081a) (w 0x2052009c001035e 0xc9200dc16109a2 0x19dc366881508ee 0x6c37f870100ae))) (q (q (w 0x114c41181df0962 0x2124003800b0026 0x1dea00dc7c91072 0xa8436688f702f2) (w 0x15dc21282170e16 0x268c0128a3f0b5e 0xe1200ec46b046a 0x2014383866d052a)) (q (w 0x9dc3c58a310df2 0xf6c00e86af02c2 0xe6c235882307d6 0x6bc38280070036) (w 0x27bc40a401d8002 0x15c33b89fb0212 0x1cb406888230f62 0x20e41cd846b003a)))) (q (q (q (w 0x6c00580170006 0x1f2442480bd000e 0x241a98002800f 0x2003c001000e) (w 0xbec13e401b80f2 0xe34052813504ca 0x8d4048801b0406 0x1a00dc00100b6)) (q (w 0x10640df401d816a 0x184404640258002 0x1e7c4df4031800e 0x5dc17b8a2507ba) (w 0x62c18a81bf004a 0x6ba012c001088e 0x29f436381850222 0x33c06a80c503a6))) (q (q (w 0x411a8611087e 0x1fac14487a880a7 0xb3c1d38ad680b7 0x15dc04e86c10952) (w 0x1b8c04d827101ca 0x11bc11a861107be 0x944d8805300b6 0x1c001801d0062)) (q (w 0xee4512401d8f92 0x8d40c581bf0122 0x6c0aa40258002 0x1be444a85f10952) (w 0x184415082fb0bbe 0xc611a8091004a 0x240c51f83f10035 0x15dc01286110062))))) (q (q (q (q (w 0x2dc1d3401b8dc6 0x9c42bb801b08ce 0x3a400986110dc6 0x4e0038849046a) (w 0x27200dc05d0001 0x15dc40a8823096e 0x8d4074801b12f2 0x7400380131092)) (q (w 0xd4c0008009000f 0x4143e48003000e 0x9a009c03f000f 0x1a00dc007028a) (w 0x2bfc3e0401d84b2 0x1bfc569867701ae 0x114522805105de 0x291400e87c708a6))) (q (q (w 0xac00d80070026 0x29143e88007148a 0xd640164013800e 0x16241a684c5128e) (w 0x40c06d885901ce 0xcfc1d8401b8002 0x2b4c48e803b065a 0xe406f807d05d6)) (q (w 0x7400c80450002 0x1c009801b148a 0x40db89ba8027 0x13405580a88033) (w 0xdc44be85af11da 0x58403e858907aa 0x24fc467401b8a42 0xff437d809c803b)))) (q (q (q (w 0xd140b0801b003a 0x10a00dc4a90a42 0x15c2012c0470512 0x73c133401b8036) (w 0x22040538a0f14b2 0x5cc07b816b09f6 0x8d400d8907003a 0x16c1a280250032)) (q (w 0xb9c07980010006 0x4c00580071362 0x16ba00dc0010006 0x6a00ec58907a2) (w 0x1bda00dc0070166 0x4c00d80278012 0xd200dc0010006 0x16bc2bb84970806))) (q (q (w 0x6bc00083db0666 0x8d403b834902c2 0x1a2016c0010032 0xc61b083630b4e) (w 0x5c419a85a706c9 0x6044548031067e 0xbbc0cd81d500be 0x289445380990462)) (q (w 0xc60008235071e 0x16bc13480c31345 0x14cc4e48355039e 0x8d41c78a250032) (w 0xcfc48b40198002 0x1fb200cc0310032 0x1444144801f0f1e 0x31c11580bb01fe))))))) (q (q (q (q (q (w 0x15c33b88950d9a 0x9dc37f86f90e02 0x11dc4d8801702c2 0x4c006802500b6) (w 0x15fc00c401f8006 0x340168453003e 0xc00489b1004a 0x4003801b0026)) (q (w 0x66348809e801b 0x36200fc1af0001 0x15dc49f85df0032 0x1b8c1508a25073e) (w 0x402c80c904e2 0x3400589b1004a 0x6c00980070006 0x4c0138002800f))) (q (q (w 0x2114003c001000e 0x2c2a7400d948a 0x1c001800d0027 0x3400387cc801b) (w 0x2c16282b6800f 0xd4a006c001000e 0x6600680030016 0xc00c80370025)) (q (w 0x294a009c00d000e 0x161c055804d0732 0x15c1a989ef0046 0x181c11a82770dfe) (w 0x11bc578854f0b96 0xb8c012801300b6 0xc005800d000e 0x153c00380f50002)))) (q (q (q (w 0x36001800d0016 0x1f3400380610f92 0x4e0008009001a 0x1bfc33b80730f85) (w 0x35c2e5805504ee 0x1f34171846b1162 0x1c37b802b0f8e 0x66001800d0026)) (q (w 0x1bdc00c808f0f99 0x1c00680030026 0x9643e440038002 0xa6c00140078012) (w 0x362e980028013 0x1e000800b000d 0x1e003800b0f99 0x2e2e088b504ed))) (q (q (w 0x2009c5cf0005 0x99400040198566 0x8e38280008037 0x2012c1990001) (w 0xaec000402786b2 0xc603b8000805b 0x201ac0750001 0xa64000403791f6)) (q (w 0x608f80008073 0x210201dc14911ed 0x1c0838821096e 0x1161738016807f) (w 0x34c308803b0431 0x8d4018801d0672 0x1c01c801f005a 0xa7a00ec0030032))))) (q (q (q (q (w 0x23dc3ea814903ca 0xb400c800705c2 0xfa018c0030072 0x22cc0b0829b1316) (w 0xd9c37486290dd6 0xb7400b800d0062 0x7c1ed8001006a 0xe400285cf000e)) (q (w 0x1f244228023005a 0x23da00bc1050006 0xb8400780b5031a 0x644228007004a) (w 0xd9a007c7c90006 0x13c5788277116a 0x41400b8815000e 0x1d1c4a0801a8063))) (q (q (w 0x184404d890301a6 0x2114003800f0062 0x343e480030032 0x6340b588ea801f) (w 0xb8448188f70c22 0xc00c8007004a 0xc15f829a804b 0x184448182cf1092)) (q (w 0x3c41180250062 0x5c40a800d02c2 0x21140018019020a 0x3e00185cf0f92) (w 0x5e0b089390535 0x7600780210039 0x543748629007d 0x2ac00d40158b82)))) (q (q (q (w 0x24006816111da 0x40400c8007039a 0x6e001800f003a 0x29641b781d1084d) (w 0xd4024833f0562 0x7c0118001000a 0x640168039006e 0x600d800f0006)) (q (w 0x263c37588b3002d 0x73400680030052 0x440c8007001e 0xa6a000c0130036) (w 0x1bdc1738045002a 0xc00c801101c6 0x1f443e68007001e 0xedc01340058002))) (q (q (w 0xc007800711d6 0x1bdc05c800a8023 0x73400680030022 0x143e08007001e) (w 0x600185cf0002 0xcc04480950249 0xa2401e81cd0192 0xac0a18029003a)) (w 0x1c021804b051a 0x3c2e7802f0032 0x10400480010006 0x2)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h50 h52 h58 h59 h60 h64 h92 h96 h100 h114 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u51 := (R u60 (R u52 (R u50 Z2649 50) 52) 60)
  have u56 := (R u60 (R u52 (R u50 Z2658 50) 52) 60)
  have u20 := (R u60 (R u52 (R u50 Z2662 50) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438090 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4081,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u70 Z1103 70),(R Z2143 u58 58),Z3292⟩,⟨(R u71 (R Z314 u69 69) 71),(R (R Z1373 u92 92) u123 123),Z2348,Z3574⟩,⟨Z525,(R u96 Z1628 96),Z2474,Z3878⟩,⟨(R u96 Z768 96),(R u6 Z1914 6),Z2834,Z3995⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4124,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1155 71),(R (R Z2217 u105 105) u123 123),Z3327⟩,⟨(R u1 Z386 1),Z1481,Z2377,Z3663⟩,⟨(R Z574 u92 92),(R u65 Z1679 65),(R u50 Z2547 50),Z3917⟩,⟨(R u50 Z854 50),Z1952,Z2889,(R Z4015 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4146,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u57 Z1229 57),(R u100 Z2251 100),Z3384⟩,⟨Z451,(R u96 Z1519 96),Z2410,Z3750⟩,⟨(R u6 Z647 6),(R u100 Z1777 100),Z2707,(R Z3945 u20 20)⟩,⟨Z937,(R u71 Z2000 71),(R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64),(R Z4037 u20 20)⟩⟩,⟨⟨(R u7 Z285 7),Z1312,(R Z2301 u61 61),Z3445⟩,⟨Z490,(R u96 Z1561 96),Z2433,Z3837⟩,⟨(R u7 Z697 7),(R (R u100 Z1849 100) u116 116),Z2781,(R Z3972 u56 56)⟩,⟨(R Z1027 u5 5),Z2061,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4086 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1126 7),(R (R Z2166 u105 105) u122 122),(R u96 Z3300 96)⟩,⟨(R u7 (R u6 Z319 6) 7),(R u60 Z1385 60),Z2358,Z3589⟩,⟨Z530,(R u96 (R Z1636 u92 92) 96),Z2484,Z3883⟩,⟨(R u96 Z781 96),(R u6 Z1923 6),Z2838,Z3999⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4130,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u96 Z1194 96),(R (R Z2222 u105 105) u123 123),Z3337⟩,⟨(R (R Z417 u89 89) u105 105),Z1491,Z2382,Z3696⟩,⟨(R Z578 u92 92),(R u50 Z1710 50),(R u52 (R u50 Z2554 50) 52),Z3922⟩,⟨Z876,(R u7 Z1968 7),Z2900,Z4021⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4157 u51 51),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1235 57),(R u100 Z2258 100),Z3390⟩,⟨Z459,Z1525,Z2415,Z3759⟩,⟨(R u70 Z661 70),Z1784,(R Z2722 u61 61),Z3949⟩,⟨Z947,Z2005,(R u125 (R u121 Z3138 121) 125),(R (R Z4042 u20 20) u51 51)⟩⟩,⟨⟨(R u7 Z295 7),(R (R Z1321 u92 92) u122 122),Z2330,Z3472⟩,⟨Z501,(R u96 Z1565 96),Z2439,Z3858⟩,⟨(R u71 Z714 71),Z1869,Z2788,Z3979⟩,⟨(R u6 Z1063 6),(R u57 Z2074 57),Z3198,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4114,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1139 71),Z2183,(R u96 Z3310 96)⟩,⟨(R u71 (R u70 Z345 70) 71),Z1434,Z2362,Z3610⟩,⟨Z552,Z1640,(R u57 (R u50 Z2493 50) 57),Z3903⟩,⟨(R u1 Z808 1),(R u70 Z1938 70),Z2843,Z4005⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4135,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1202,Z2227,Z3353⟩,⟨Z431,(R Z1505 u32 32),Z2388,Z3713⟩,⟨(R Z601 u5 5),Z1724,Z2639,(R Z3931 u56 56)⟩,⟨Z898,(R u7 Z1976 7),Z2909,(R Z4026 u51 51)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4163 u56 56),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1274,(R u100 Z2267 100),Z3417⟩,⟨Z468,Z1546,Z2420,Z3776⟩,⟨(R u70 Z674 70),(R u100 Z1826 100),Z2742,Z3958⟩,⟨Z989,Z2040,(R u125 (R u121 Z3148 121) 125),(R Z4047 u20 20)⟩⟩,⟨⟨(R u71 Z302 71),(R Z1344 u59 59),Z2337,Z3519⟩,⟨Z507,(R u96 Z1570 96),(R Z2461 u64 64),Z3863⟩,⟨(R u71 Z723 71),Z1880,(R Z2801 u114 114),Z3983⟩,⟨(R u6 Z1076 6),(R u57 Z2081 57),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4119 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1148 71),(R Z2194 u59 59),Z3319⟩,⟨(R u1 Z377 1),(R Z1451 u61 61),Z2369,Z3635⟩,⟨Z557,(R u1 Z1656 1),(R u57 Z2506 57),Z3908⟩,⟨(R u65 Z824 65),(R u70 Z1947 70),Z2856,Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4141 u51 51),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1220 57),(R u60 Z2235 60),Z3376⟩,⟨Z440,(R u96 Z1511 96),Z2399,Z3722⟩,⟨Z633,(R (R Z1769 u36 36) u51 51),(R (R Z2645 u116 116) u123 123),Z3938⟩,⟨Z929,(R u71 Z1991 71),(R u57 Z2927 57),Z4031⟩⟩,⟨⟨(R u70 Z277 70),(R Z1292 u58 58),Z2281,Z3433⟩,⟨Z478,Z1552,Z2429,Z3824⟩,⟨Z686,(R u100 Z1836 100),Z2761,Z3963⟩,⟨(R (R Z1002 u92 92) u116 116),(R u100 Z2048 100),Z3158,Z4053⟩⟩,⟨⟨(R u71 Z310 71),Z1365,Z2342,Z3566⟩,⟨Z516,(R u96 Z1615 96),Z2468,Z3873⟩,⟨Z739,(R Z1900 u69 69),Z2820,Z3987⟩,⟨(R u70 Z1097 70),Z2135,(R u125 Z3240 125),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4082,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1105,Z2154,(R u96 Z3294 96)⟩,⟨Z315,(R (R Z1374 u89 89) u123 123),Z2351,Z3575⟩,⟨Z526,(R u96 Z1629 96),Z2476,Z3880⟩,⟨(R u96 Z771 96),(R u6 Z1915 6),Z2835,Z3996⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4126 u51 51),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1156 71),(R (R Z2219 u105 105) u123 123),Z3328⟩,⟨(R u65 Z396 65),Z1487,Z2379,Z3689⟩,⟨Z575,(R (R Z1687 u105 105) u113 113),(R u50 Z2548 50),Z3918⟩,⟨(R u50 Z863 50),Z1958,Z2893,Z4016⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4153 u51 51),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u57 Z1231 57),Z2253,Z3385⟩,⟨Z453,(R u96 Z1520 96),Z2412,Z3756⟩,⟨(R u6 Z650 6),(R u100 Z1778 100),Z2712,(R Z3946 u20 20)⟩,⟨Z939,(R u71 Z2002 71),(R u125 (R u121 Z3132 121) 125),(R Z4038 u20 20)⟩⟩,⟨⟨(R u7 Z286 7),(R (R (R Z1317 u89 89) u92 92) u122 122),(R u125 Z2305 125),Z3446⟩,⟨Z493,(R u96 Z1562 96),Z2434,Z3840⟩,⟨(R u7 Z700 7),(R (R u100 Z1850 100) u116 116),Z2782,Z3975⟩,⟨(R Z1051 u69 69),(R u57 Z2067 57),(R (R Z3183 u58 58) u61 61),(R Z4059 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4088,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1127 7),(R (R Z2167 u105 105) u122 122),Z3304⟩,⟨(R u71 (R u70 Z342 70) 71),(R u60 Z1391 60),Z2359,Z3591⟩,⟨Z539,(R u96 Z1637 96),Z2485,Z3885⟩,⟨(R u96 Z784 96),(R u6 Z1924 6),Z2839,Z4000⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4131,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1196,Z2223,Z3339⟩,⟨Z421,Z1499,Z2383,Z3707⟩,⟨(R Z579 u92 92),(R Z1715 u36 36),(R u52 (R u50 Z2557 50) 52),Z3923⟩,⟨Z882,(R u7 Z1971 7),(R Z2906 u116 116),Z4022⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4158 u56 56),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1269,(R u100 Z2260 100),Z3412⟩,⟨Z460,Z1526,Z2416,Z3760⟩,⟨(R u70 Z664 70),Z1786,(R Z2725 u61 61),Z3950⟩,⟨Z950,Z2011,(R u125 (R u121 Z3142 121) 125),(R Z4043 u20 20)⟩⟩,⟨⟨(R u7 Z296 7),Z1322,Z2332,Z3479⟩,⟨Z503,(R u96 Z1566 96),(R Z2456 u64 64),Z3859⟩,⟨(R u71 Z717 71),(R Z1874 u5 5),Z2793,Z3980⟩,⟨(R u6 Z1065 6),(R u57 Z2076 57),(R Z3210 u122 122),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1142 71),Z2185,(R Z3311 u124 124)⟩,⟨(R u1 Z370 1),Z1439,Z2366,Z3613⟩,⟨Z553,(R u1 Z1644 1),(R u57 (R u50 Z2496 50) 57),(R Z3905 u20 20)⟩,⟨(R u1 Z811 1),(R u70 Z1941 70),Z2844,Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4136 u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u96 Z1204 96),(R u60 Z2229 60),Z3372⟩,⟨Z433,(R u96 Z1508 96),Z2390,Z3716⟩,⟨(R Z602 u5 5),(R u100 Z1730 100),(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z3932 u56 56)⟩,⟨Z925,(R u7 Z1977 7),(R Z2910 u116 116),Z4027⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4164 u56 56),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1275,(R Z2272 u124 124),Z3422⟩,⟨Z469,Z1547,Z2421,Z3801⟩,⟨(R u70 Z676 70),(R u100 Z1830 100),(R Z2749 u113 113),Z3959⟩,⟨(R (R Z999 u92 92) u116 116),(R u100 Z2042 100),(R u125 (R u121 Z3149 121) 125),Z4048⟩⟩,⟨⟨(R u71 Z303 71),(R Z1345 u59 59),Z2339,Z3521⟩,⟨Z510,Z1572,Z2462,Z3864⟩,⟨(R u71 Z729 71),Z1883,(R Z2802 u114 114),Z3984⟩,⟨(R u6 Z1077 6),(R u57 Z2083 57),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4071 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4121,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1150 71),(R Z2195 u59 59),Z3320⟩,⟨(R u1 Z379 1),(R Z1453 u61 61),Z2371,Z3642⟩,⟨Z560,(R u1 Z1659 1),(R u52 (R u50 Z2542 50) 52),Z3909⟩,⟨(R u65 Z830 65),(R u70 Z1949 70),Z2858,Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4142,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1223 57),(R u60 Z2239 60),Z3378⟩,⟨Z442,Z1512,Z2401,Z3733⟩,⟨(R u6 Z638 6),(R u100 Z1773 100),(R (R Z2646 u113 113) u123 123),Z3939⟩,⟨Z931,(R u71 Z1993 71),(R u57 Z2928 57),(R Z4032 u20 20)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1293 u58 58),Z2283,Z3437⟩,⟨Z480,Z1553,Z2430,Z3825⟩,⟨(R u7 Z691 7),(R (R u100 Z1846 100) u116 116),Z2762,(R Z3967 u51 51)⟩,⟨(R (R Z1003 u92 92) u116 116),(R u100 Z2049 100),Z3178,Z4054⟩⟩,⟨⟨(R u71 Z311 71),(R (R (R Z1370 u89 89) u92 92) u123 123),Z2343,Z3569⟩,⟨Z519,(R u96 Z1616 96),Z2470,Z3874⟩,⟨Z746,Z1905,Z2821,Z3988⟩,⟨(R u70 Z1099 70),(R Z2138 u58 58),Z3246,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4084 u51 51),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1110,Z2161,Z3298⟩,⟨(R u7 (R u6 Z316 6) 7),Z1378,Z2356,Z3578⟩,⟨Z527,(R u96 (R Z1634 u92 92) 96),Z2482,Z3881⟩,⟨(R u96 Z775 96),(R u6 Z1918 6),Z2836,Z3997⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4127,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u96 Z1191 96),(R (R Z2220 u105 105) u123 123),Z3331⟩,⟨(R u65 Z399 65),Z1488,Z2380,Z3690⟩,⟨(R Z576 u92 92),Z1693,(R u50 Z2551 50),Z3919⟩,⟨Z872,(R u7 Z1965 7),Z2895,Z4017⟩⟩,⟨⟨⟨Z188,(R (R Z4154 u51 51) u56 56),Z188,Z188⟩,(R u57 Z1232 57),(R u100 Z2254 100),Z3386⟩,⟨Z454,(R u96 Z1522 96),Z2413,Z3757⟩,⟨(R u6 Z651 6),(R u100 Z1780 100),Z2713,Z3947⟩,⟨Z942,(R u71 Z2003 71),(R u125 (R u121 Z3136 121) 125),(R Z4039 u20 20)⟩⟩,⟨⟨(R u7 Z287 7),(R (R (R Z1318 u89 89) u92 92) u122 122),(R Z2324 u105 105),Z3469⟩,⟨Z495,(R u96 Z1563 96),Z2435,Z3841⟩,⟨(R u7 Z703 7),(R (R u100 Z1851 100) u116 116),Z2783,Z3977⟩,⟨(R Z1053 u69 69),(R u57 Z2070 57),(R u125 Z3186 125),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4089,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1129 7),(R (R Z2168 u105 105) u122 122),(R u96 Z3305 96)⟩,⟨(R u71 (R u70 Z343 70) 71),Z1428,Z2360,Z3602⟩,⟨Z550,(R u96 (R Z1638 u92 92) 96),Z2486,Z3899⟩,⟨Z787,(R u6 Z1925 6),Z2840,(R Z4003 u51 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4132,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u96 Z1198 96),Z2224,Z3341⟩,⟨Z424,Z1500,Z2385,Z3708⟩,⟨Z590,(R u100 Z1720 100),(R u50 Z2560 50),(R Z3927 u51 51)⟩,⟨(R Z894 u114 114),(R u7 Z1973 7),(R Z2907 u116 116),Z4023⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4160,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1270,Z2262,Z3413⟩,⟨Z463,Z1532,Z2418,Z3762⟩,⟨(R u70 Z670 70),Z1789,(R Z2726 u61 61),Z3951⟩,⟨Z978,(R (R Z2034 u36 36) u56 56),(R u125 (R u121 Z3143 121) 125),(R (R Z4044 u20 20) u56 56)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1328,Z2334,Z3486⟩,⟨Z504,(R u96 Z1567 96),(R Z2458 u64 64),Z3860⟩,⟨(R u71 Z720 71),(R Z1875 u5 5),Z2794,(R Z3981 u20 20)⟩,⟨(R u6 Z1067 6),(R u57 Z2078 57),Z3211,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4117 u51 51),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1144 71),(R Z2191 u59 59),Z3317⟩,⟨(R u1 Z373 1),Z1440,Z2367,Z3620⟩,⟨Z554,(R u1 Z1647 1),(R u57 (R u50 Z2497 50) 57),(R Z3906 u20 20)⟩,⟨Z814,(R u70 Z1944 70),Z2849,(R Z4007 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4138,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u96 Z1207 96),Z2230,Z3373⟩,⟨Z434,(R u96 Z1509 96),Z2392,Z3718⟩,⟨(R Z627 u69 69),(R Z1744 u114 114),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3935⟩,⟨Z926,(R u7 Z1978 7),(R Z2911 u116 116),(R Z4028 u56 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4167,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1277,Z2276,Z3424⟩,⟨Z472,Z1549,Z2425,Z3803⟩,⟨(R u70 Z677 70),(R u100 Z1832 100),Z2753,Z3961⟩,⟨(R Z1000 u116 116),(R u100 Z2043 100),(R u125 (R u121 Z3150 121) 125),Z4049⟩⟩,⟨⟨(R u71 Z308 71),(R Z1346 u59 59),Z2340,Z3524⟩,⟨Z512,Z1578,Z2464,Z3866⟩,⟨(R u71 Z730 71),Z1889,(R Z2804 u114 114),Z3985⟩,⟨(R u70 Z1086 70),Z2117,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4122,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1152 71),(R Z2196 u59 59),Z3321⟩,⟨(R u1 Z382 1),(R Z1454 u61 61),Z2372,Z3651⟩,⟨Z564,(R u65 Z1670 65),(R u52 (R u50 Z2544 50) 52),Z3910⟩,⟨(R (R Z840 u89 89) u113 113),(R u70 Z1950 70),Z2887,Z4013⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4143 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1225 57),(R u60 Z2242 60),Z3380⟩,⟨Z443,Z1513,Z2404,Z3735⟩,⟨(R u6 Z641 6),(R u100 Z1774 100),Z2700,Z3940⟩,⟨Z933,(R u71 Z1994 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z4033 u20 20)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1294 u58 58),(R Z2297 u61 61),Z3441⟩,⟨Z481,(R Z1555 u32 32),Z2431,Z3833⟩,⟨(R u7 Z694 7),(R u100 Z1847 100),(R u50 Z2770 50),Z3969⟩,⟨Z1022,Z2051,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4055⟩⟩,⟨⟨(R u71 Z312 71),(R (R (R Z1371 u89 89) u92 92) u123 123),Z2345,Z3570⟩,⟨Z521,(R u96 Z1623 96),Z2471,Z3875⟩,⟨(R Z760 u32 32),(R u6 Z1909 6),(R (R Z2829 u51 51) u56 56),Z3993⟩,⟨(R u70 Z1100 70),(R Z2140 u58 58),(R u125 Z3251 125),Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4085,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1124 7),(R (R Z2164 u105 105) u122 122),(R u96 Z3299 96)⟩,⟨(R u7 (R u6 Z317 6) 7),(R u60 Z1379 60),Z2357,Z3579⟩,⟨Z528,(R u96 (R Z1635 u92 92) 96),Z2483,Z3882⟩,⟨(R u96 Z777 96),(R u6 Z1921 6),Z2837,Z3998⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4128 u56 56),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1193,(R Z2221 u123 123),Z3333⟩,⟨(R u65 Z405 65),Z1490,Z2381,Z3691⟩,⟨(R Z577 u92 92),(R u50 Z1701 50),(R u52 (R u50 Z2553 50) 52),Z3921⟩,⟨Z873,(R u7 Z1967 7),Z2899,Z4018⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4156 u51 51),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1234 57),Z2256,Z3388⟩,⟨Z457,(R u96 Z1523 96),Z2414,Z3758⟩,⟨(R u6 Z653 6),Z1783,(R Z2721 u61 61),Z3948⟩,⟨Z945,(R u71 Z2004 71),(R u125 (R u121 Z3137 121) 125),(R Z4040 u20 20)⟩⟩,⟨⟨(R u7 Z292 7),(R (R (R Z1319 u89 89) u92 92) u122 122),Z2329,Z3470⟩,⟨Z500,(R u96 Z1564 96),Z2436,Z3854⟩,⟨(R u7 Z704 7),Z1860,Z2787,Z3978⟩,⟨Z1057,(R u57 Z2072 57),(R u125 Z3192 125),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4113,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1130 7),Z2170,(R u96 Z3306 96)⟩,⟨(R u71 (R u70 Z344 70) 71),Z1430,Z2361,Z3606⟩,⟨Z551,(R u96 (R Z1639 u92 92) 96),Z2487,Z3900⟩,⟨(R u1 Z798 1),(R u70 Z1935 70),Z2841,(R Z4004 u51 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4134 u51 51),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u96 Z1200 96),(R u60 Z2226 60),Z3351⟩,⟨Z425,(R Z1502 u32 32),Z2387,Z3710⟩,⟨Z599,(R u100 Z1721 100),(R (R u50 Z2566 50) u58 58),Z3929⟩,⟨(R Z896 u114 114),(R u7 Z1974 7),(R Z2908 u116 116),Z4024⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4161,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1272,(R u100 Z2264 100),Z3415⟩,⟨Z466,Z1534,Z2419,Z3763⟩,⟨(R u70 Z673 70),Z1798,Z2730,Z3957⟩,⟨Z980,(R u100 Z2038 100),(R u125 (R u121 Z3144 121) 125),(R Z4046 u20 20)⟩⟩,⟨⟨(R u71 Z301 71),Z1334,Z2335,Z3517⟩,⟨Z506,(R u96 Z1569 96),(R Z2460 u64 64),Z3861⟩,⟨(R u71 Z721 71),Z1879,(R Z2800 u114 114),(R Z3982 u20 20)⟩,⟨(R u6 Z1074 6),(R u57 Z2080 57),Z3231,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4118,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1146 71),(R Z2193 u59 59),Z3318⟩,⟨(R u1 Z376 1),(R Z1450 u61 61),Z2368,Z3632⟩,⟨Z555,(R u1 Z1653 1),(R u57 Z2505 57),Z3907⟩,⟨(R u65 Z821 65),(R u70 Z1946 70),Z2850,(R Z4008 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4139,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1212,(R u60 Z2233 60),Z3375⟩,⟨Z437,(R u96 Z1510 96),Z2394,Z3719⟩,⟨(R Z630 u69 69),Z1746,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3937⟩,⟨Z928,(R u71 Z1988 71),(R u57 Z2926 57),Z4030⟩⟩,⟨⟨(R u70 Z273 70),(R Z1291 u58 58),Z2277,Z3427⟩,⟨Z474,Z1550,Z2427,Z3823⟩,⟨(R u70 Z679 70),(R u100 Z1834 100),(R u50 Z2758 50),Z3962⟩,⟨(R (R Z1001 u92 92) u116 116),Z2045,(R u125 Z3155 125),Z4052⟩⟩,⟨⟨(R u71 Z309 71),(R Z1348 u59 59),Z2341,Z3564⟩,⟨Z513,Z1586,Z2465,Z3868⟩,⟨(R u71 Z732 71),Z1892,Z2806,Z3986⟩,⟨(R u70 Z1095 70),Z2124,(R (R Z3237 u59 59) u61 61),(R Z4073 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4123,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1153 71),Z2214,Z3325⟩,⟨(R u1 Z383 1),(R Z1475 u89 89),Z2374,Z3661⟩,⟨Z566,(R u65 Z1673 65),(R u52 (R u50 Z2545 50) 52),Z3911⟩,⟨Z845,(R u70 Z1951 70),Z2888,Z4014⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4145,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1226 57),Z2250,Z3382⟩,⟨Z450,(R u96 Z1518 96),Z2409,Z3746⟩,⟨(R u6 Z642 6),(R u100 Z1775 100),Z2706,Z3943⟩,⟨Z935,(R u71 Z1997 71),(R u60 (R u52 Z3072 52) 60),(R Z4034 u20 20)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1295 u58 58),(R Z2299 u61 61),Z3443⟩,⟨Z484,(R Z1558 u32 32),Z2432,Z3835⟩,⟨(R u7 Z695 7),(R (R u100 Z1848 100) u116 116),(R u50 Z2771 50),(R Z3971 u56 56)⟩,⟨(R Z1025 u5 5),(R u100 Z2054 100),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4057 u51 51)⟩⟩,⟨⟨(R u71 Z313 71),(R (R (R Z1372 u89 89) u92 92) u123 123),Z2346,Z3572⟩,⟨Z522,(R u96 Z1627 96),Z2473,Z3876⟩,⟨(R Z763 u32 32),(R u6 Z1912 6),Z2833,Z3994⟩,⟨(R u70 Z1102 70),(R Z2141 u58 58),(R Z3262 u123 123),Z4080⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
