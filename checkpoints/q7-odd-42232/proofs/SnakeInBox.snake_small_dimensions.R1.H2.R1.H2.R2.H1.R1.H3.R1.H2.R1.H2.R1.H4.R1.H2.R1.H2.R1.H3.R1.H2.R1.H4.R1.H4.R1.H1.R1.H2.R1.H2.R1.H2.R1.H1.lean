import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1834087 : Store4 := (node (node (node (node (node (lf 548883) (lf 14027432133) (lf 116558433779736) (lf 548883)) (node (lf 10671579287) (lf 68725987057749) (lf 10671579287) (lf 10671579287)) (node (lf 12819226791) (lf 7584211051) (lf 12819226791) (lf 12819226791)) (node (lf 4362592303) (lf 3522841) (lf 4362592303) (lf 4362592303))) (node (node (lf 148439304618014) (lf 1712209) (lf 116560312827956) (lf 148439304618014)) (node (lf 93469629776035) (lf 6510338127) (lf 93469629776035) (lf 93469629776035)) (node (lf 12819308711) (lf 9445818464107210014928) (lf 12819308711) (lf 12819308711)) (node (lf 106115691389089) (lf 3522881) (lf 106115691389089) (lf 106115691389089))) (node (node (lf 117110136316053) (lf 14966907031) (lf 128657088397396) (lf 117110136316053)) (node (lf 89464347826477860678565896) (lf 9445746397716005126304) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12953526425) (lf 1925339) (lf 12953526425) (lf 12953526425)) (node (lf 1459208065542299714) (lf 3318163) (lf 1459208065542299714) (lf 1459208065542299714))) (node (node (lf 102815008776339) (lf 1777817) (lf 102815008776339) (lf 102815008776339)) (node (lf 7315234859) (lf 1908905) (lf 7315234859) (lf 7315234859)) (node (lf 33539064504349) (lf 1157563658807279808) (lf 33539064504349) (lf 33539064504349)) (node (lf 128107668906181) (lf 3219847) (lf 128107668906181) (lf 128107668906181)))) (node (node (node (lf 1597603) (lf 15906480325) (lf 128653061865496) (lf 1597603)) (node (lf 14966841503) (lf 123709890978005) (lf 14966841503) (lf 14966841503)) (node (lf 62126769446957) (lf 16175194319) (lf 62126769446957) (lf 62126769446957)) (node (lf 12953575611) (lf 3211559) (lf 12953575611) (lf 12953575611))) (node (node (lf 13825851550) (lf 1080978823360118984) (lf 109964048269376) (lf 13825851550)) (node (lf 99517413499043) (lf 15101321375) (lf 99517413499043) (lf 99517413499043)) (node (lf 12752191638) (lf 17248887001) (lf 12752191638) (lf 12752191638)) (node (lf 9445602264933595545776) (lf 3408201) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 1237015) (lf 14899789974) (lf 1785946) (lf 1237015)) (node (lf 1400875) (lf 16040648871) (lf 1400875) (lf 1400875)) (node (lf 12953526453) (lf 2072701) (lf 12953526453) (lf 12953526453)) (node (lf 116561655931074) (lf 3514795) (lf 116561655931074) (lf 116561655931074))) (node (node (lf 4093878299) (lf 15101272265) (lf 4093878299) (lf 4093878299)) (node (lf 11879686309) (lf 61030211084363) (lf 11879686309) (lf 11879686309)) (node (lf 68723839311901) (lf 3416479) (lf 68723839311901) (lf 68723839311901)) (node (lf 58829979623499) (lf 3441021) (lf 58829979623499) (lf 58829979623499)))) (node (node (node (lf 13423018121) (lf 14027448519) (lf 109962437656616) (lf 13423018121)) (node (lf 864779649745649816) (lf 123709890928845) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1080969475564880044) (lf 1080995317913600174) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12819325087) (lf 3424565) (lf 12819325087) (lf 12819325087))) (node (node (lf 10403111059) (lf 1531274456747122708) (lf 116561655005256) (lf 10403111059)) (node (lf 1368103) (lf 12986944728738600517712) (lf 1368103) (lf 1368103)) (node (lf 35737953542185) (lf 17181769912) (lf 35737953542185) (lf 35737953542185)) (node (lf 5033730115) (lf 3375445) (lf 5033730115) (lf 5033730115))) (node (node (lf 1302679) (lf 48933972287513) (lf 138553498501216) (lf 1302679)) (node (lf 58827831861283) (lf 130857454583974) (lf 58827831861283) (lf 58827831861283)) (node (lf 12953526425) (lf 778303) (lf 12953526425) (lf 12953526425)) (node (lf 1646791) (lf 3375473) (lf 1646791) (lf 1646791))) (node (node (lf 12684861595) (lf 1558297154291458122) (lf 12684861595) (lf 12684861595)) (node (lf 1433647) (lf 68727060930667) (lf 1433647) (lf 1433647)) (node (lf 103916399665309) (lf 3178765) (lf 103916399665309) (lf 103916399665309)) (node (lf 981897982156300482) (lf 3359103) (lf 981897982156300482) (lf 981897982156300482)))) (node (node (node (lf 1679517) (lf 16040714443) (lf 1376296) (lf 1679517)) (node (lf 2885984291) (lf 9298167940976811344028) (lf 2885984291) (lf 2885984291)) (node (lf 1387141674136010772) (lf 13577312605488510992432) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 11806208975238779568160) (lf 3350935) (lf 11806208975238779568160) (lf 11806208975238779568160))) (node (node (lf 46731190542357) (lf 120960776315028) (lf 131954818023496) (lf 46731190542357)) (node (lf 11745419427) (lf 141302345490649) (lf 11745419427) (lf 11745419427)) (node (lf 12953526453) (lf 140753059381432) (lf 12953526453) (lf 12953526453)) (node (lf 111063963566275) (lf 3539285) (lf 111063963566275) (lf 111063963566275))) (node (node (lf 50031738724379) (lf 1777877) (lf 50031738724379) (lf 50031738724379)) (node (lf 837765199746654370) (lf 1974505) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 855787295844155546) (lf 17249050817) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1646665) (lf 3482023) (lf 1646665) (lf 1646665))) (node (node (lf 14832345237) (lf 1810525) (lf 14832345237) (lf 14832345237)) (node (lf 16040468655) (lf 132507057873101) (lf 16040468655) (lf 16040468655)) (node (lf 9298023808194401632412) (lf 3326221) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6241755205) (lf 92369177608216) (lf 6241755205) (lf 6241755205))))) (node (node (node (node (lf 141841429446674) (lf 14832771277) (lf 119856968712216) (lf 141841429446674)) (node (lf 12819095707) (lf 68725987057693) (lf 12819095707) (lf 12819095707)) (node (lf 16040452263) (lf 7584211023) (lf 16040452263) (lf 16040452263)) (node (lf 4362592287) (lf 3162395) (lf 4362592287) (lf 4362592287))) (node (node (lf 1433759) (lf 62127843418185) (lf 1474612) (lf 1433759)) (node (lf 1351717) (lf 6510338079) (lf 1351717) (lf 1351717)) (node (lf 12416508055) (lf 9445818464107210014896) (lf 12416508055) (lf 12416508055)) (node (lf 141300197744817) (lf 3547567) (lf 141300197744817) (lf 141300197744817))) (node (node (lf 117110136348821) (lf 14899937478) (lf 131955623329876) (lf 117110136348821)) (node (lf 128104984289445) (lf 9445746397715736690848) (lf 128104984289445) (lf 128104984289445)) (node (lf 1581241) (lf 1925307) (lf 1581241) (lf 1581241)) (node (lf 1459212463857246274) (lf 3408225) (lf 1459212463857246274) (lf 1459212463857246274))) (node (node (lf 837756402579759250) (lf 15101272277) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 7315234853) (lf 16175145129) (lf 7315234853) (lf 7315234853)) (node (lf 68723570860085) (lf 3162371) (lf 68723570860085) (lf 68723570860085)) (node (lf 8560262138234951729288) (lf 3375485) (lf 8560262138234951729288) (lf 8560262138234951729288)))) (node (node (node (lf 13020446866) (lf 8707854109071898132676) (lf 131951596797976) (lf 13020446866)) (node (lf 53328528793625) (lf 121510733455565) (lf 53328528793625) (lf 53328528793625)) (node (lf 62126769446953) (lf 16175194287) (lf 62126769446953) (lf 62126769446953)) (node (lf 12953575599) (lf 3424553) (lf 12953575599) (lf 12953575599))) (node (node (lf 1812111379) (lf 1080987069898670284) (lf 116561118134336) (lf 1812111379)) (node (lf 94569275629730) (lf 14967070927) (lf 94569275629730) (lf 94569275629730)) (node (lf 12349390998) (lf 17248886969) (lf 12349390998) (lf 12349390998)) (node (lf 9445602264933595545760) (lf 3424585) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 10671562903) (lf 1777753) (lf 138553095848026) (lf 10671562903)) (node (lf 32438747504683) (lf 15973810374) (lf 32438747504683) (lf 32438747504683)) (node (lf 12416622761) (lf 208915598770268) (lf 12416622761) (lf 12416622761)) (node (lf 116561924366530) (lf 3359083) (lf 116561924366530) (lf 116561924366530))) (node (node (lf 6241361947) (lf 15101272217) (lf 6241361947) (lf 6241361947)) (node (lf 15906250925) (lf 1630363545496281130) (lf 15906250925) (lf 15906250925)) (node (lf 68723570810909) (lf 3449251) (lf 68723570810909) (lf 68723570810909)) (node (lf 58829979639883) (lf 3473789) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 13423149193) (lf 14966989007) (lf 116559507521576) (lf 13423149193)) (node (lf 1008894837821505688) (lf 139103322218709) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1482805) (lf 1974385) (lf 1482805) (lf 1482805)) (node (lf 864796144299262110) (lf 3506485) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 1220629) (lf 121510599237829) (lf 123158724870216) (lf 1220629)) (node (lf 161631296610338) (lf 12986944728738600517664) (lf 161631296610338) (lf 161631296610338)) (node (lf 35737953542169) (lf 17181638840) (lf 35737953542169) (lf 35737953542169)) (node (lf 13356277955) (lf 3391829) (lf 13356277955) (lf 13356277955))) (node (node (lf 84628054252196339615170568) (lf 53332287234073) (lf 1917034) (lf 84628054252196339615170568)) (node (lf 10994736874783114616866) (lf 15973531814) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 12416524441) (lf 210014103650366) (lf 12416524441) (lf 12416524441)) (node (lf 13893165251) (lf 3408241) (lf 13893165251) (lf 13893165251))) (node (node (lf 10805813397) (lf 1558297154291458074) (lf 10805813397) (lf 10805813397)) (node (lf 11879702699) (lf 68727060930637) (lf 11879702699) (lf 11879702699)) (node (lf 106115557138605) (lf 3195149) (lf 106115557138605) (lf 106115557138605)) (node (lf 1053955576194228418) (lf 3383707) (lf 1053955576194228418) (lf 1053955576194228418)))) (node (node (node (lf 1679533) (lf 14966972615) (lf 102266661453876) (lf 1679533)) (node (lf 11208532131) (lf 9298167940976811278492) (lf 11208532131) (lf 11208532131)) (node (lf 103366442524836) (lf 13577312605488242360368) (lf 103366442524836) (lf 103366442524836)) (node (lf 11806208975238779502624) (lf 3375425) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 46732801155093) (lf 118761551593620) (lf 119860995244116) (lf 46732801155093)) (node (lf 1368227) (lf 141302345490641) (lf 1368227) (lf 1368227)) (node (lf 12416622745) (lf 2072811) (lf 12416622745) (lf 12416622745)) (node (lf 1613893) (lf 3359067) (lf 1613893) (lf 1613893))) (node (node (lf 50031738707987) (lf 1843417) (lf 50031738707987) (lf 50031738707987)) (node (lf 1053937981860438178) (lf 16175145161) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1548349) (lf 17248952545) (lf 1548349) (lf 1548349)) (node (lf 99135754527527676485877768) (lf 3252619) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 10805829787) (lf 53332555817045) (lf 10805829787) (lf 10805829787)) (node (lf 11745452199) (lf 1135039063399416012) (lf 11745452199) (lf 11745452199)) (node (lf 9298023808193998979228) (lf 3211535) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7315628109) (lf 98966247473176) (lf 7315628109) (lf 7315628109))))) (node (node (node (node (lf 1335443) (lf 15906513101) (lf 123155503644696) (lf 1335443)) (node (lf 12819095703) (lf 68725718556749) (lf 12819095703) (lf 12819095703)) (node (lf 16040583343) (lf 7584210991) (lf 16040583343) (lf 16040583343)) (node (lf 4228341807) (lf 3277083) (lf 4228341807) (lf 4228341807))) (node (node (lf 1695903) (lf 62128917192777) (lf 105565599039546) (lf 1695903)) (node (lf 29140078370853) (lf 15101321435) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819161239) (lf 8892402629997261095088) (lf 12819161239) (lf 12819161239)) (node (lf 141300197728417) (lf 3178821) (lf 141300197728417) (lf 141300197728417))) (node (node (lf 810733705035423890) (lf 14899937430) (lf 138552693194836) (lf 810733705035423890)) (node (lf 8560118005452542083208) (lf 9445746396616225063072) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1515689) (lf 1794235) (lf 1515689) (lf 1515689)) (node (lf 117111747289283) (lf 3440993) (lf 117111747289283) (lf 117111747289283))) (node (node (lf 981871590655615122) (lf 14564368585) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7315365933) (lf 15638012073) (lf 7315365933) (lf 7315365933)) (node (lf 68723570860077) (lf 3195139) (lf 68723570860077) (lf 68723570860077)) (node (lf 8560262142083443769480) (lf 3391869) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 40134926082057) (lf 5436465227) (lf 98967321215016) (lf 40134926082057)) (node (lf 35736342732825) (lf 139103053766869) (lf 35736342732825) (lf 35736342732825)) (node (lf 864788446912544936) (lf 16040943823) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12953575583) (lf 3309867) (lf 12953575583) (lf 12953575583))) (node (node (lf 10134659219) (lf 1744981) (lf 1572928) (lf 10134659219)) (node (lf 98967322140834) (lf 14967070879) (lf 98967322140834) (lf 98967322140834)) (node (lf 12752044182) (lf 17248755897) (lf 12752044182) (lf 12752044182)) (node (lf 9445602264933595480224) (lf 3162443) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 1253527) (lf 53332287332425) (lf 1835104) (lf 1253527)) (node (lf 58827831877675) (lf 15973810342) (lf 58827831877675) (lf 58827831877675)) (node (lf 12416622745) (lf 208915598770236) (lf 12416622745) (lf 12416622745)) (node (lf 116561924391109) (lf 3342701) (lf 116561924391109) (lf 116561924391109))) (node (node (lf 4093911069) (lf 14564270233) (lf 4093911069) (lf 4093911069)) (node (lf 12684992677) (lf 1071986469458493610) (lf 12684992677) (lf 12684992677)) (node (lf 106115557187765) (lf 3547567) (lf 106115557187765) (lf 106115557187765)) (node (lf 58829979607107) (lf 3506557) (lf 58829979607107) (lf 58829979607107)))) (node (node (node (lf 147339658756124) (lf 13893198023) (lf 119858042454056) (lf 147339658756124)) (node (lf 1008911880453079196) (lf 123709890928797) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1387141674337476644) (lf 62129856946257) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 1581121) (lf 3359035) (lf 1581121) (lf 1581121))) (node (node (lf 46730922074131) (lf 121510330671253) (lf 1638472) (lf 46730922074131)) (node (lf 11745435815) (lf 141302345490653) (lf 11745435815) (lf 11745435815)) (node (lf 31339638497305) (lf 15571026104) (lf 31339638497305) (lf 31339638497305)) (node (lf 13624713411) (lf 3424597) (lf 13624713411) (lf 13624713411))) (node (node (lf 7969822186296669536392) (lf 15101272277) (lf 1966192) (lf 7969822186296669536392)) (node (lf 102815948431523) (lf 1908841) (lf 102815948431523) (lf 102815948431523)) (node (lf 1414164371881812010) (lf 17249050865) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 1630403) (lf 3441009) (lf 1630403) (lf 1630403))) (node (node (lf 12684894365) (lf 14967087323) (lf 12684894365) (lf 12684894365)) (node (lf 11879702695) (lf 68727060930605) (lf 11879702695) (lf 11879702695)) (node (lf 106115557138589) (lf 3244301) (lf 106115557138589) (lf 106115557138589)) (node (lf 5436448837) (lf 3408255) (lf 5436448837) (lf 5436448837)))) (node (node (node (lf 13691617436) (lf 16040714439) (lf 105565196386356) (lf 13691617436)) (node (lf 11476967587) (lf 1826911) (lf 11476967587) (lf 11476967587)) (node (lf 103366442524820) (lf 13577312604388730732592) (lf 103366442524820) (lf 103366442524820)) (node (lf 11806208974138999439392) (lf 3408193) (lf 11806208974138999439392) (lf 11806208974138999439392))) (node (node (lf 10182981046451145187346) (lf 120960574849172) (lf 123159530176596) (lf 10182981046451145187346)) (node (lf 1433767) (lf 8302034753247350751392) (lf 1433767) (lf 1433767)) (node (lf 1515701) (lf 2072795) (lf 1515701) (lf 1515701)) (node (lf 46734143692867) (lf 3391835) (lf 46734143692867) (lf 46734143692867))) (node (node (lf 10404224882845128286226) (lf 15101272217) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1053944579064422562) (lf 16175145129) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 35738222026805) (lf 17248952513) (lf 35738222026805) (lf 35738222026805)) (node (lf 99135754527527676485861384) (lf 3449251) (lf 99135754527527676485861384) (lf 99135754527527676485861384))) (node (node (lf 10805829783) (lf 68725987057755) (lf 10805829783) (lf 10805829783)) (node (lf 12819226795) (lf 1135039063399415980) (lf 12819226795) (lf 12819226795)) (node (lf 1564735) (lf 3260687) (lf 1564735) (lf 1564735)) (node (lf 14027432139) (lf 105563317338136) (lf 14027432139) (lf 14027432139))))) (node (node (node (node (lf 1597587) (lf 14832738501) (lf 1245208) (lf 1597587)) (node (lf 14966579351) (lf 68725718556701) (lf 14966579351) (lf 14966579351)) (node (lf 1450033) (lf 16175194347) (lf 1450033) (lf 1450033)) (node (lf 4228341791) (lf 3309861) (lf 4228341791) (lf 4228341791))) (node (node (lf 1695919) (lf 1008921229322191048) (lf 1523770) (lf 1695919)) (node (lf 1315075283132653602) (lf 15101321423) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 12752191654) (lf 9445818464106941382832) (lf 12752191654) (lf 12752191654)) (node (lf 7121298999747529801888) (lf 3227973) (lf 7121298999747529801888) (lf 7121298999747529801888))) (node (node (lf 954848893111279762) (lf 14497136790) (lf 123159932829786) (lf 954848893111279762)) (node (lf 8560118009301034123400) (lf 15637995687) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1515673) (lf 138554170359994) (lf 1515673) (lf 1515673)) (node (lf 112163609419970) (lf 3490145) (lf 112163609419970) (lf 112163609419970))) (node (node (lf 1946378261) (lf 14564368537) (lf 1946378261) (lf 1946378261)) (node (lf 11611234469) (lf 1925227) (lf 11611234469) (lf 11611234469)) (node (lf 68723839311925) (lf 3219847) (lf 68723839311925) (lf 68723839311925)) (node (lf 1663051) (lf 3416479) (lf 1663051) (lf 1663051)))) (node (node (node (lf 11275534473) (lf 5302214727) (lf 105564391079976) (lf 11275534473)) (node (lf 53330676293657) (lf 121510733455517) (lf 53330676293657) (lf 53330676293657)) (node (lf 1080961229026328744) (lf 16040943791) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12819325103) (lf 3391797) (lf 12819325103) (lf 12819325103))) (node (node (lf 10403094675) (lf 1531274456747122756) (lf 128655746220096) (lf 10403094675)) (node (lf 98967590600869) (lf 1843297) (lf 98967590600869) (lf 98967590600869)) (node (lf 1515577) (lf 17181769944) (lf 1515577) (lf 1515577)) (node (lf 9445602263833815416992) (lf 3342667) (lf 9445602263833815416992) (lf 9445602263833815416992))) (node (node (lf 1237139) (lf 53332287332377) (lf 128657893703776) (lf 1237139)) (node (lf 58827831894059) (lf 15570878630) (lf 58827831894059) (lf 58827831894059)) (node (lf 12953526441) (lf 208915598639164) (lf 12953526441) (lf 12953526441)) (node (lf 1630279) (lf 3285391) (lf 1630279) (lf 1630279))) (node (node (lf 10537361557) (lf 52233044189211) (lf 10537361557) (lf 10537361557)) (node (lf 8707709976289488486564) (lf 1941613) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 103916399665325) (lf 3383707) (lf 103916399665325) (lf 103916399665325)) (node (lf 12175328513094859710530) (lf 3539325) (lf 12175328513094859710530) (lf 12175328513094859710530)))) (node (node (node (lf 1417373) (lf 14966972619) (lf 123156577386536) (lf 1417373)) (node (lf 2617548835) (lf 9298167940976811344076) (lf 2617548835) (lf 2617548835)) (node (lf 1387141674337476628) (lf 13577312605488510992464) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 11806208975238779568176) (lf 3391803) (lf 11806208975238779568176) (lf 11806208975238779568176))) (node (node (lf 29139004497941) (lf 120960776315076) (lf 128656283091016) (lf 29139004497941)) (node (lf 1384615) (lf 123710025179345) (lf 1384615) (lf 1384615)) (node (lf 35737953443865) (lf 140753059381432) (lf 35737953443865) (lf 35737953443865)) (node (lf 13624729795) (lf 3490133) (lf 13624729795) (lf 13624729795))) (node (node (lf 7969822190145161560200) (lf 14564368585) (lf 2064508) (lf 7969822190145161560200)) (node (lf 129204227498147) (lf 62129453998121) (lf 129204227498147) (lf 129204227498147)) (node (lf 1414164371881811994) (lf 17249050849) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 1695943) (lf 3457393) (lf 1695943) (lf 1695943))) (node (node (lf 12684861589) (lf 999920078253801626) (lf 12684861589) (lf 12684861589)) (node (lf 12819243183) (lf 13429734148749316948012) (lf 12819243183) (lf 12819243183)) (node (lf 139101174472885) (lf 3293453) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315529805) (lf 3506559) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 385055) (lf 16040845519) (lf 109963242962996) (lf 385055)) (node (lf 11476983971) (lf 6510338139) (lf 11476983971) (lf 11476983971)) (node (lf 101167217803412) (lf 141303419363537) (lf 101167217803412) (lf 101167217803412)) (node (lf 141300197744829) (lf 3440961) (lf 141300197744829) (lf 141300197744829))) (node (node (lf 117110136283283) (lf 14967054487) (lf 1736788) (lf 117110136283283)) (node (lf 89464347826477860678582280) (lf 9445746397716005191840) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12953526441) (lf 2072763) (lf 12953526441) (lf 12953526441)) (node (lf 46734412161093) (lf 3440987) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 10404368998033204142098) (lf 1777865) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3020251173) (lf 1908937) (lf 3020251173) (lf 3020251173)) (node (lf 68723839311931) (lf 17248821441) (lf 68723839311931) (lf 68723839311931)) (node (lf 128106595147973) (lf 3187075) (lf 128106595147973) (lf 128106595147973))) (node (node (lf 12819112095) (lf 68725718605909) (lf 12819112095) (lf 12819112095)) (node (lf 16040452267) (lf 1957999) (lf 16040452267) (lf 16040452267)) (node (lf 4362592315) (lf 3227925) (lf 4362592315) (lf 4362592315)) (node (lf 13758980293) (lf 109961363914776) (lf 13758980293) (lf 13758980293))))))
set_option maxRecDepth 65536 in
private def p1834087 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa222cc04d048d 0x744121436b86d6 0x11760b3834c88b7 0x541b183df06e1) (w 0xd9c1b943638006 0xdce1bd8367802a 0xf2a1bdc1050051 0x8741bd43cb87e6)) (q (w 0xeb41ef83a4843b 0xe9612c824486f7 0x117e16c835b065d 0x91a230c13d0255) (w 0xd74198446384ae 0x74423144658292 0x119e0a1833288c7 0xcc21b7c36f0729))) (q (q (w 0x9f41a743958286 0x11ae1f983f088d3 0xeca0a5c14b0669 0xf241c9446d87ce) (w 0x11be15682488727 0xcc2238c1390251 0x96419744738292 0x11de12c833288eb)) (q (w 0xcba23cc2590669 0xf9223dc25b06be 0x27406d447d87ce 0x11fe0af834e813b) (w 0x6aa240c13d0251 0x52a241c1770272 0xf7c1c142e585ca 0x121615282448707)))) (q (q (q (w 0xcca1c7c3e7071d 0x4f419944878292 0x122e16c832e8913 0xb2a246c1010051) (w 0x624094448f83a2 0x124e1b583b48923 0xe2a1b5c36b0721 0x4f419a438b87ba)) (q (w 0xecc1f383c2892b 0x125e0b181568767 0x30224cc16d0235 0x98419a449b8216) (w 0x127e18482ca893b 0x115421a82d70831 0x128e10381ca8943 0x127a252c25b0899))) (q (q (w 0x4fc093449f83ae 0xc2c05c82cc827f 0x12a605b80c6894f 0x12ae0da81ff0395) (w 0xd4a1d6c3df0759 0x7a41b143df82fe 0x9c402c805b03da 0x16606680d104e6)) (q (w 0xd3a02dc03b022d 0xec11840cd82ce 0x4fe05b813e81a3 0x45a0f4c3710029) (w 0xdcc0104037806e 0xd961f0836483db 0xdc616c83550661 0xe821b9c225062d))))) (q (q (q (q (w 0x2ec167436d86da 0xf8605d82d28743 0x2fa256c10b0631 0x89415844af8216) (w 0x97c0f244b1849a 0xd82259c1d105be 0xf0a25ac3350286 0x12de159834f08fa)) (q (w 0x10402b44b982ce 0xfc41f983d08977 0xda41f2834a87a3 0xf960b1834e86d3) (w 0xf1a1f8c2f10695 0xe4c08b43c78792 0xf641eb4393876e 0x16602c82ea876f))) (q (q (w 0xeaa12bc25708b5 0xd7424542eb87ba 0xc5c1b483d28757 0xed61ee83b486d3) (w 0xf261a58493045d 0x8e21ebc1b503e5 0x81411343d984b2 0x46c03b8046840b)) (q (w 0x1b4159448b823e 0xfa41e28283069e 0x12f605d812c80db 0xbf225fc0b7024d) (w 0xf4a17dc2fb0036 0xc641a682fd88fa 0x130613e834a87a7 0xe9a261c033022d)))) (q (q (q (w 0xd9400143a787b6 0xd9613e843a8007 0xdda262c2f10699 0xd3a1bbc0150782) (w 0xe420b5c28302d6 0x62409f428387ba 0x5ee00d817a827f 0xe4604781330331)) (q (w 0x521e0c1ff07ad 0xde400a437586ea 0x861be8020802b 0xeea1bcc3a30701) (w 0xf9c1cb437d87e6 0xe5e1f383bc8703 0x821bfc3db06fd 0xe6400a4021879e))) (q (q (w 0x23c09b819c802b 0xe8e16f83348733 0x3b405543bb84ca 0x18a1dec11f023a) (w 0xdac1a643cf8032 0xf5e1f2842286d7 0x8da1edc04f0251 0x114a03cc23b00f2)) (q (w 0x6e21eec45505e2 0xb4a0dcc21b042e 0x5d408e42178172 0x86c0f243e78086) (w 0xf2c02c42138426 0xb7c197405986fa 0xfce0a383328797 0xb6419844c784ce)))))) (q (q (q (q (q (w 0x61c0c281ec8993 0x61e0a88338830b 0xce60858131032d 0x2ca265c10b0731) (w 0x2ce06080bf012e 0x912266c04d0251 0xc0418b44cf809a 0x93c0684317844a)) (q (w 0x89412982b089a3 0x102e258840a89a7 0xb2a26ac2610665 0x340ee44d7860e) (w 0x13560a884d483bb 0x114a26cc17f0859 0xf2a26dc4550602 0x75c01444dd84be))) (q (q (w 0x1386155802889bf 0x8c2124c4df0492 0x27c06c43938726 0xfb41e382b281b3) (w 0xd96140836489c7 0x6660af808f0331 0x3840aa44e582fe 0xda070c165069a)) (q (w 0xbc022403782c2 0x2f4169416180de 0xe460ae839082cb 0x77c0e344e782fe) (w 0x57419c44e98366 0x116a275c17f0673 0x9b41d1445b84be 0xe8e16a833484db)))) (q (q (q (w 0x71a276c13500b5 0xdd2277c1b503fe 0x13920e1c1c3074e 0xb6419a43a7826e) (w 0x13ce149823889e3 0x13a227ac1b3038d 0x13de1ec823b0522 0x119a02dc13300b5)) (q (w 0x37c06944f986be 0xb402240d38132 0x13ee131846681bf 0x31227ec3070599) (w 0xe4a27fc0b7028a 0x49a280c16304fe 0x2340ce4503827a 0x9ec268408d82d2))) (q (q (w 0x1416020811c833b 0x95411c4507829a 0x3441d982b28a13 0xdac08b43b3811e) (w 0xb0419482bc86d7 0xca61af84868583 0xa141a5448784b6 0xa0412783928a17)) (q (w 0x14360b383938076 0x65a287c2e10669 0xa041f2451182ce 0x144e13f823087cb) (w 0xd8a28ac27f069d 0x11f41ce4363837a 0x42c0b383d28a2f 0x13412e84848a33))))) (q (q (q (q (w 0x504026849084bb 0x13fe17084fe8283 0x4b20c1c18303d9 0xd7c27d41ed80a2) (w 0x146e13483ca89f7 0x5dc0d080730239 0x82610481c68343 0xbde00a83cd05ed)) (q (w 0x52a1e6c259046d 0x5c400e414b85c2 0xdb40cb416f82de 0xb8c0a283308a3b) (w 0x147e09c811c85c7 0xd0c079809d0235 0x1bc0398159034e 0x62409c80170a3e))) (q (q (w 0x3ce13f834a813b 0xaca1e4c2f10791 0x57c1a6408b8116 0x3409b849a8a3f) (w 0x42418c449b85ae 0x51c19a410985ea 0xa140df822e8a43 0x5a4143834e837f)) (q (w 0x26e04d80aa82d3 0x112142c1330a19 0x56c08e4287800e 0xd32291c0330a1b) (w 0x58c1b5452582c6 0xc5e16b831686d7 0xac2293c0050089 0x362294c29f04fa)))) (q (q (q (w 0x95427940d981f6 0xa5c00c829889e7 0xa660288244852f 0x872081c1030051) (w 0x2d4093452b810a 0xece12783b2816b 0xd9421e827f088d 0x108c066842c86cb)) (q (w 0x14b60188062888f 0xb32297c21b0919 0x96c1214531817a 0x14d603980908a67) (w 0x4b2296c0810a59 0x6dc0f84537809e 0xa5400e41b7842a 0x14ac16641f18522))) (q (q (w 0x147a295c12b059e 0x8a228fc4e50a2e 0x80e15f82c30406 0xafe10d821f07c1) (w 0x72161c0750a09 0x11a2145c28f0516 0x2f4093428f88fa 0x14e612c82428a0b)) (q (w 0x14ee0a38145001d 0x5ce0ba81730039 0xd3a087c0e9021d 0x2aa0bac47d0a1a) (w 0x2ae2458047002e 0x31c06280e90221 0x664147839c818b 0x42c1e940c782be))))))) (q (q (q (q (q (q (w 0x66628e83ee8223 0xc9c19080eb0219 0x6340c5802881d7 0x6340c584de851f) (w 0x122e0ea800a8643 0x8da286c27b0765 0x14da15cc2b9056a 0xb1228ec029017a)) (q (w 0x113229bc201040e 0xafc13b453d8502 0x72c00c853f80c6 0x9425580050012) (w 0x14f421f41cb868a 0x150609c811a8a7b 0x7fc29f454382e6 0x2400281c70032))) (q (q (w 0x18a0ffc025068a 0x86413b453f80de 0x8e429f83e1057e 0x7840ef8025000a) (w 0x72e1a281cb03fe 0xa424680fd0141 0x224041827683c3 0xf7422b41e183c2)) (q (w 0xb8423080ae83ff 0x18c13b82170482 0x71c00c801b03c2 0x4140118009000a) (w 0x18e0e583c10202 0x41403181df042d 0x2be085842c80c7 0xf02031c34100c5)))) (q (q (q (w 0x22404182770682 0x784031802883c3 0x722031c3450396 0x5e20e5c1df0366) (w 0xf3a0bcc0190036 0x77e0e481cd000e 0x85e080810505a5 0xb4a15fc3dd0699)) (q (w 0x40608081050396 0x13820e5c02f0a7d 0x40425582770112 0xf3e09c83bc8203) (w 0x40404182df03bd 0x40605680ee8107 0xf62041c3450105 0x8c1e082770396))) (q (q (w 0x782013c083004e 0xdac21141e1804a 0xf0622b83dd084e 0xccc2448033025e) (w 0xa941b083d904b2 0x7840c9802705b2 0x74c00540278106 0x9141218029009e)) (q (w 0x72e0e5823883a7 0x62c0f0825903a5 0x72e0e5827683a7 0x74c0f0818b09c1) (w 0xcf40418063004e 0x14b413b4027868a 0x1104262844280c7 0x9a041c34f0502))))) (q (q (q (q (w 0xb7c0e640278682 0x74e0138207039b 0x119a0f0c35909a9 0x13a410b43e186b2) (w 0xb4a10bc027040e 0x9419983110242 0x402012c19306c2 0x119c1e781a3033e)) (q (w 0xb6401280dd05c2 0x8d414481c70012 0x74c119828d0516 0x85c013820709d2) (w 0x9e1b08488804b 0x10b2012c2df0049 0x107206ec42708fe 0x92080c16302be))) (q (q (w 0x4ec08f40258682 0x64e04280288277 0x10a2012c3450049 0xa2425141a38962) (w 0x85e26c842683a7 0x9dc15e807b0395 0x72e016800a80f7 0x2bc20c4233848e)) (q (w 0x8d60b38424815f 0x100420984cb0855 0x21c04082768517 0xc6018800a851b) (w 0x106a15ec2f10631 0x91211ac101046a 0xa9403d406380c6 0x26c0bc811a80f7)))) (q (q (q (w 0x72616f81c88137 0x13bc0e3820100f5 0x7240e9826305be 0x74e18b845280f7) (w 0x2c01480b90a05 0xfc03182ad0556 0x6410382590472 0x18e16f84ef038e)) (q (w 0x9dc15682ab0a39 0xd84263804502c2 0x2ec0e540458472 0x1140a18129024e) (w 0x81c03182590472 0xb6427781c70032 0x940e4807b05be 0x59c2624045867a))) (q (q (w 0x1161a2804480c7 0x1ee07d80ff05a5 0x10d421f8251080d 0x108c031842c8173) (w 0x11f422b845508a6 0x87c18841c987ea 0xaac1568028854b 0x72410b83528557)) (q (w 0xb4c281814305fe 0xa740d980bd0a0a 0x1141a080250556 0x14e2012c34505b2) (w 0xa3423741c98366 0xd140e482df03be 0x6cc19e802504ee 0x9d4012c045036a)))))) (q (q (q (q (q (w 0x6b419581a6808b 0x10d40e9844c834f 0x89421841ad8832 0x13a429c41b5887a) (w 0x941038045039a 0x1160b18154804b 0x105a088c15f0221 0x5a40c141c984ba)) (q (w 0x1d408e41698302 0xdc1b3407380e6 0x1d6080834c806f 0x1c607680710039) (w 0x406227808f0811 0x8da0c0c26b07e5 0x11a0e6c28904c6 0x1c2017c02f00de))) (q (q (w 0xbc08e811f02f2 0x11e03e8090805f 0x61a037c13d0661 0x1482038c35f04d6) (w 0x145c272409184d6 0x2f426f411f88fe 0x74e05e8248830f 0xc8a04ec1710139)) (q (w 0x101a0b8c327040a 0x138a02dc42d00b6 0x123409541df811e 0x2d60c780b4840b) (w 0x81e230848d0901 0x8aa124c14d0939 0x78e0f281e30402 0x8ae12682530801)))) (q (q (q (w 0x8ac218824f07fd 0x93629e834e8457 0x1340a382050999 0x81601d8118809b) (w 0xb2a05ac1450169 0xb2a10ac219042a 0x1102081c2cf0206 0x41418842198602)) (q (w 0x5ee00c817a849f 0x110a135c05b087d 0x3fc16642198432 0xaec19740ff81f6) (w 0x129c0144275856e 0xa361ae83948513 0xef2136c14d04d9 0x14ac25f40ab8156))) (q (q (w 0xade05b81450557 0x312167c13107f1 0x7d415840c5816e 0xe6421641f583f2) (w 0x11342038419015e 0x6d422141f988aa 0x39e07380da836b 0x10ac21083910801)) (q (w 0xcac0934311887a 0x142a18bc0bb0742 0x44420c431985e6 0x54e0a9850e8223) (w 0x53413382c300ad 0x5241f340578086 0x12fc05b852a829b 0x7ce10a81f28587))))) (q (q (q (q (w 0xcc215bc2e1056d 0x1434226432385c2 0x1012193c4230892 0xcae115843304a2) (w 0x112c228827b0889 0x96c122434d86ca 0xd6c03743658552 0x144c22b436785b2)) (q (w 0xe6617581dc8723 0xb61de802d0155 0xa2405d80850a05 0x21609e82d9005a) (w 0x1c0f9801b0135 0x21409580bb0156 0xb0c13b8341042a 0xd341a28465005e))) (q (q (w 0xd9c13c813d06e2 0x74c095402f85b2 0x1254017823f055a 0x4f41b8834d05b2) (w 0x96416c824906ce 0x13c2017c2d9092a 0x77c06e408584b2 0xf0a04dc42d080e)) (q (w 0x144c159803302ea 0x10b42038449011e 0x92c124809b068a 0xbc278837108ae) (w 0x10ba04dc2d908ca 0x5a41a940ab8202 0x9c40f582e9085a 0x9241a184490156)))) (q (q (q (w 0xec41be846b068a 0xed41f4834f01ca 0xd9c017837108ae 0x7dc06e82d908ca) (w 0xfa415982b10696 0x26c23683b50786 0x13c41b884570496 0x26e16c8465005e)) (q (w 0x1132055c3670899 0x21421f83670136 0x26e14f8448810b 0x21604283450156) (w 0x66c08384a90831 0x97c008808f074e 0xd9c278844d0492 0xfbc1b6815f02fe))) (q (q (w 0x101c16c802f08fe 0x21421382d90492 0x115c16c8465085a 0x5c14d402f86e2) (w 0x21609e802e802f 0x2ae113801b0219 0x140c23880bb0059 0x21c081402d8292)) (q (w 0x2ac07540878482 0x84c0f140ab82e2 0x74416f825701d7 0x4f408e410184b2) (w 0x41e0ae826a8207 0x476112827d06d1 0xa2095c27d0971 0xcda0b4c30b0612)))))))) (q (q (q (q (q (q (q (w 0x13f20b8c15104c2 0x13f20bac0b705ba 0x7f41a182ed01b2 0xc1c00d82f9064a) (w 0x66e1ac847281b3 0x10ca04dc09b0899 0xa7c21e41d3853e 0x10c14a823883bf)) (q (w 0x91c04382428087 0x3540b78158810f 0x6dc17640d58036 0xd41b1416f8682) (w 0x144c11781bf0072 0x1cc049403984a2 0x3cc249851280e7 0x10ec0da852881e7))) (q (q (w 0xf1c26941b7887a 0xf0c1d981a283c7 0x10b20d1c4d108da 0x14520f5c407064e) (w 0xed423e83910a46 0x6020f9c3c50786 0xb74155418186ae 0xe641e241f7816e)) (q (w 0x3ae075824283fb 0x4a4241807d00e5 0x2fc058846080fb 0x14641ea84230716) (w 0x7fc22984db057a 0xd2421684550216 0x29411181828163 0x30418e808d0a22)))) (q (q (q (w 0xfbc1c583b706da 0x117418183e907d6 0x42c23084230a32 0x2362168137001a) (w 0x11841c480370845 0xe7c1c582830166 0x109c10b815f032e 0x23417a82f30686)) (q (w 0x86c163802901e2 0x42c1d28365048e 0xde2168137001a 0x85c06e815f0331) (w 0x9fc1a1842d084e 0x11240588037087e 0x3422a810b090a 0xde203842d026e))) (q (q (w 0x13ac1cf8283020d 0x122419f8423084e 0x14dc274408d885a 0x13cc1498535046e) (w 0xd5c22a8365011a 0x128421a803708ae 0x87c0434037848e 0x97c16f81d108b6)) (q (w 0x26c0f5843e811b 0x96c198833d0286 0x9840428355065e 0xcbc12c8355065e) (w 0x77c21d409b86aa 0x26e16c809a814b 0x2c620e81370819 0x2c409a8133081d))))) (q (q (q (q (w 0xff416783fa8163 0x134420340b18162 0x3060ea82ca817f 0x42078c1450a1d) (w 0x234247415f84d2 0x54e1338152811b 0xd820c1c16905a1 0x96423a8335029e)) (q (w 0x23616f808c829f 0x65e24582410979 0x75c26780890099 0x65a026c26108b2) (w 0x133c22c804d07b6 0x4ea026c14704c2 0x3dc087413b8082 0x100a07bc1af0356))) (q (q (w 0x10a2087c405053e 0x10f20cbc373095a 0x102a0ccc22b0656 0x43e1ff8405021e) (w 0x6ae20a827f0825 0x192002c00500c9 0x13c0054007800e 0x186030800a809f)) (q (w 0x41a005c03f0015 0xa9c121403f832a 0x22a032c2290422 0xaec299408b8546) (w 0x12cc16f81d101d6 0x97c172800f09ba 0x41e133833481d7 0xf2a0efc0a30935)))) (q (q (q (w 0x35c05041eb84ca 0x7340f883470152 0x2541ab81788143 0x12ec025801d034a) (w 0x4c02a80ed00ae 0x131c020813b0a0e 0x4f41dd815304ce 0x10616c828c8027)) (q (w 0xf2a025c26308bd 0x146a02ac2df096a 0x97c02a405786ae 0x9540eb824280ab) (w 0xc40408006812b 0x1c0408004800f 0x27c0738498800b 0x49c002815901f6))) (q (q (w 0x27409c81890922 0xd74264400782da 0x10b409781ff0063 0x20620c8407026e) (w 0x10b4098802f0845 0xbe09781ff0832 0x2040ff835d09a9 0xa24027402f805e)) (q (w 0x2060ea81d700a2 0x2760b480c1009d 0xf6204fc1430921 0xe7c13c82830986) (w 0x51c20384e7023e 0xbc0b18259066a 0x101a054c349056e 0x35e21f8285009a)))))) (q (q (q (q (q (w 0xf7406b82d90151 0xf741ae81708153 0x11d41c9843e81af 0xd741a4802f02c6) (w 0x10b406b840707ba 0xf7416c82b70152 0x74412f8246805f 0x2a4028809c8153)) (q (w 0xf7416d81d10742 0xd6c1ee409d886a 0xa1412c843e8153 0x50c164842d048e) (w 0x109c0c88129025a 0x108c1b2844d005e 0x1440268085080e 0xb2a06bc3dd02d2))) (q (q (w 0x39e1ee80d705b2 0x108a076c12505a5 0x3ee0428427005e 0x2f416682d907b9) (w 0x1441b2411f81ae 0x49407d844c824b 0x47c014819107ba 0x20207dc0e703ae)) (q (w 0xf740c3812d05b2 0x4aa040c0fb01ce 0xd141228449053a 0x23c129832d084e) (w 0x10b422680ab005e 0x50c1b284070846 0x7641ee804d010a 0x8c0eb80d7013a)))) (q (q (q (w 0x4b405b82c70252 0x39c07d808100a2 0xbe15482988047 0xe2040c25b09f1) (w 0x4140c9403984fe 0xe9402382c0813b 0x11e12d80430652 0x81a01bc0370831)) (q (w 0x11c15382a90482 0x13427482910402 0x2c06a80a0808f 0x7c41ab81d5058e) (w 0x2c0c780a08157 0x75416380290156 0xe94002802f012a 0xae411d81cd046e))) (q (q (w 0xd5c12d8043008e 0x1412d8494800b 0x141404e82d2800b 0xaa4014813d017a) (w 0x142998247054e 0x1612d848904b6 0xda005c25b09ed 0x14d40eb82030482)) (q (w 0x2c0408145005e 0x96c1998475009a 0xb1429b80648017 0x96c1e685090a6a) (w 0x149c119402f809a 0x2bc1e94037850e 0xbec077815b08aa 0xc3c07c845703fe))))) (q (q (q (q (w 0x59403d80ad05fe 0xdc11d81c70012 0xa440f882950526 0x1340408145005e) (w 0x11d416a8333000a 0xaa4153802904b6 0xf02004c00b0a66 0x1ec187824f02b2)) (q (w 0x58401980b102ca 0x1dc014808705c2 0x14cc01b82a70552 0x241ab835f04b6) (w 0x2e02680050a12 0x109c17680a906d5 0x63c10e80fd08ae 0xcc1ab8187025a))) (q (q (w 0xd7c05883650a12 0x2410484ef0846 0x149c0e5836509be 0x13400281c70032) (w 0xf3400581b30a12 0x8ea005c25b01e2 0xe9429c80df09ea 0x2c15a8291052a)) (q (w 0x13412d80050012 0x48c18f82d0800b 0x2623181d103ca 0x73c03c80370475) (w 0x2e0ee81db0376 0x660bb80f70235 0x14f2017c15b0205 0x7ba01bc25b04b2)))) (q (q (q (w 0x6c410681c106f6 0x9c429484d303ea 0x134c22a4043853e 0x11b41e1810f053e) (w 0xb5c0fe4047845e 0x6d42218413036e 0x172023c0470802 0xeb40c281ef0002)) (q (w 0x3940f483530706 0xd2c18c820d062a 0x9c4158808b069e 0xf0c1f4806d04e6) (w 0x11b41da846b06fa 0x10c41ff822f0762 0x6023843903a6 0xefc1f483f10085))) (q (q (w 0x10c180805880bb 0x9c40f3820b05de 0x145421383e306fa 0x40c0ad816d02e6) (w 0x674289841f0066 0x8840dd805d076a 0xacc04784290562 0x10e41e480008087)) (q (w 0xcc01740018862 0x674289834f083e 0xf141e183b508fa 0x10c41ff80010086) (w 0xd2414b843903a6 0x76c10781ee8003 0x5400682d7075e 0x144c0198103081a))))))) (q (q (q (q (q (q (w 0x6c40e18225033a 0x56c139827100d2 0xd2c1f880e505e6 0xbac23e8397069e) (w 0x14a41e283c3076a 0x40238225053e 0x98412d8037094a 0x1154125825904be)) (q (w 0x62248261080e 0xd2c14f81e307d9 0x634039401584fa 0x41a00cc07d0032) (w 0x684049402f828e 0x5dc0d481af00fe 0x146a021c3590292 0x234002404786be))) (q (q (w 0xddc1c380a680b3 0x45c08c81310132 0xcc13c83d880bb 0x58c1c7804500ba) (w 0x5fc24b806b01c2 0x117406681fb0702 0x9bc1ef406588fa 0x7c182846b00be)) (q (w 0x18c19c80d30736 0x334035817f08aa 0x2c200fc099014e 0xf9415b81ab0392) (w 0x4540988133007a 0xdfc1c18065003e 0xdd40f48387071a 0x44c02e802b06ee)))) (q (q (q (w 0x3840ca838f02c6 0x1ac22e81fb008a 0x3341c0817f092e 0x5d4086401f88fa) (w 0x5bc00d80d901ea 0xb6418384fd09ae 0x32400f8023032a 0x11740bf82ef008a)) (q (w 0x10fa00fc38108fa 0x11240b1847d0a2a 0x11600f842c807b 0x54408b803b080d) (w 0x106202ec163025e 0x13b400880a309fe 0xcdc2038269040a 0x461af816300e2))) (q (q (w 0x1064276825d080d 0x1740b1801105c2 0x10fc022803d071e 0x11f40b1824c8023) (w 0xd0415f40118022 0x58c22684690892 0xd04011403d88fa 0x8f4012839480bb)) (q (w 0xbdc07181190066 0xb9c216844906ba 0x4400f838f0046 0x5ac234803d0626) (w 0x9e429281fb05de 0x113423e8163069e 0x11427d8010803f 0x9fc2244011803e))))) (q (q (q (q (w 0xcec26d401f887e 0xf60bb8540804b 0xd2a00fc01f088d 0x14c401440458046) (w 0x5a031c49f02d2 0x22429740178036 0x9142308481048e 0x10c061801880cb)) (q (w 0x26c09e803d06b2 0xf3403c829a8033 0x4013403d84b2 0x65c1b98410804f) (w 0x11e02381008087 0x1a619081870a05 0x5cc00e80e9034d 0x13c0dc81c50a86))) (q (q (w 0x119c28283170052 0x90c0a6814308f2 0x7612c805100d2 0x3b4147830d0549) (w 0x1a4121801d0316 0x964032805100e6 0x50c0078047000a 0x12cc16f8274803b)) (q (w 0x115a023c10104ae 0x204216404f80ae 0x514252833280a3 0x19619f845680af) (w 0x1a622b809b08a9 0xe7427580570831 0xabc21f805b071e 0x5740ca818106ae)))) (q (q (q (w 0x26c0348005084e 0x1440328457009e 0xd5c12d8488809f 0x15e19e844880a3) (w 0x115c02780510845 0x11542588434809f 0x14614083f7078e 0x1141a183d7084d)) (q (w 0x2fa034c44d0502 0x108c026844d0502 0x1a603483e9076a 0x32c21b81bf03d1) (w 0xe141c18021019e 0x55c033802b00be 0xf8c1b7835102aa 0xcc081815b0106))) (q (q (w 0xa8414f82810462 0xd041a284270546 0x1141f483b5045a 0xa0414f84490682) (w 0x1540cc8069089a 0x86026822d0692 0xfac22a83b70359 0xd0402280230057)) (q (w 0x15415b844d0502 0xcc079405f8692 0xd4c0818455062a 0xac4016817d033e) (w 0x122402881f306c2 0x8402f84490002 0xadc02680550332 0x11341a4822d0502)))))) (q (q (q (q (q (w 0x214000c069027a 0xed405f84228043 0x10422383e9005b 0x8422682810002) (w 0x8c0214001809a 0x136c02282fd05aa 0xed4068402185c2 0x8b400f83e9080e)) (q (w 0x13400084230102 0x8b405c844904fe 0xff200fc04d011a 0x136c1b581110076) (w 0x108c05883410046 0xd1421384550102 0x415b84a1003e 0x108a00fc04d011a))) (q (q (w 0x1d41f4828300b6 0x11ec1a082350046 0x1341a282d9084e 0x10b2019c01f0002) (w 0x14c0668049013e 0xee41da837907d2 0x4d42808391084e 0x2e420c800d0076)) (q (w 0x9fc2118435080e 0xd6c17180330892 0x8b41a4804d003e 0x200fc08d0002) (w 0x372019c01f06ce 0xee13f80450686 0x4241c483050165 0x12bc04b80390006)))) (q (q (q (w 0x2bc09b800d0936 0x10b421a84a10832 0x6f401a814b08aa 0x2e4203822f0722) (w 0xed41c583b7086a 0x9fc01d83e907d6 0x13412d8349045a 0x7c04680330002)) (q (w 0x10b408884548007 0xd0426d80230942 0x11241a2814b084e 0x234000825b0006) (w 0x7c2438033003e 0x3fc06d40018002 0xd0c003400382b2 0x7e0eb8182800f))) (q (q (w 0xcbc0a282650941 0xc8a019c2d50662 0xd609f814506c2 0xb84062809102bd) (w 0x2d40a2803501e2 0xcfc0a281f7027e 0x4020842a806b 0x110c17880148073)) (q (w 0x11042188039002b 0x2340008401087a 0x112421580810282 0xcfc22b8001068a) (w 0x59c04284208073 0x664200808f096e 0x54000843d009a 0x13404684010862))))) (q (q (q (q (w 0x11241a6843d014a 0x5622b80010882 0xe2c09e81df0235 0xf4c1ea842102b6) (w 0x42c20084ad0a32 0x86402682f105ae 0x421884410886 0x5412d845f011a)) (q (w 0x420983450072 0xd0c01a833f08ae 0x9e0138456802b 0x162011c3430045) (w 0x11c25040358096 0x42c22984db057a 0xe622a8419085a 0xe415e853b0745))) (q (q (w 0xedc1a1845309b6 0x54211845d07d6 0x1064216810b0046 0x1201cc45501e2) (w 0x12c01c813d0776 0xe600a826309f6 0x214003836108ed 0xe41a48015027a)) (q (w 0x113408e8454800f 0xcc21a834309b6 0x112400a836103d6 0xce1a480390046) (w 0x5c001c17b0005 0x5e00a83cd007a 0x5c0e3801b0005 0x18c16680bb00c2)))) (q (q (q (w 0x96423a84790012 0x5401782b7001e 0xa2001c2d90182 0x6440c78121003e) (w 0x2616c801508f2 0xc240f682c9010d 0x964004800302d2 0xd24019801505b2)) (q (w 0xe1a18039000e 0xd0c226802b0981 0x4fc0a180310776 0x112400a80230006) (w 0xe1a280650072 0x13c003c001087d 0x562268009806a 0x5e136808501d5))) (q (q (w 0x214004836100dd 0x110c1a080208037 0xd842448477006e 0x115c0008015004e) (w 0x6c1708009027a 0xc6a00bc017010a 0x128421a8225015e 0x5fc14f835307a2)) (q (w 0xc213801b885a 0xcf4224809b002a 0x5c04d80eb056e 0x5c04d8455009a) (w 0x7c04d8024803f 0x1742244017802e 0xe742738406803f 0xb64017842d0022))))))))) (q (q (q (q (w 0x109c00a809b08ae 0x7c28f40218006 0x10741fd817f018e 0x109c01780b10042) (w 0x115c00b80150006 0x7e15b82d90136 0x5fc026839d0621 0x7c210842b0022)) (q (w 0x400b8003084e 0x7e004809b08ae 0x1152010c283007d 0x6c2244023803e) (w 0x109c19e833b09b6 0x3c02380150006 0x3e00f804d056e 0x108c008839d03f1))) (q (q (w 0x1340078457046a 0x5c0018427056e 0x3e0118009003e 0xadc1458021073d) (w 0x1084215815d009a 0xc2138023001e 0x68a007c017002a 0x115400a827b053e)) (q (w 0x15c00f800f011a 0x101c007800108ae 0x3e00b8423009a 0x53a00ac08d0869) (w 0x3c12c83ab05c2 0x54006800a802f 0x1064203825304b2 0xea42508455044a)))) (q (q (q (w 0x5c02684230022 0x9641d580050692 0x109c00a81d9001e 0xeac002844d0006) (w 0x540ec800f04b2 0x141f08456800b 0x115a002c00f04b2 0x1404d8007800e)) (q (w 0x1e00280068017 0x9ec258802d0789 0x1154226843f053e 0x1c19e844903c2) (w 0x2c0028015001e 0x640cd40058012 0x3c21f800108ae 0x602680050012))) (w 0x72003c041001d 0xc00980070296 0x40028259001e 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1834087 : (runProg 5 (evenMask 217) (s1834087,get4 s1834087 0) p1834087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  intro h50 h58 h59 h64 h114 h115 h125 h127
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u63 := (R (R (R Z4152 u50 50) u114 114) u127 127)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u91 := (R (R (R Z4070 u27 27) u50 50) u114 114)
  have u107 := (R (R (R Z4125 u43 43) u50 50) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have good : Claims4 f s1834087 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u70 Z1944 70),Z4021,(R u1 Z16 1)⟩,⟨(R u71 Z723 71),Z2341,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u71 Z1153 71),(R u63 Z2808 63),(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R u63 Z1543 63),Z3439,(R u63 Z1543 63),(R u63 Z1543 63)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2011,Z4052,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R (R Z840 u89 89) u113 113),(R u63 Z2390 63),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R u91 Z1353 91),Z2906,(R u91 Z1353 91),(R u91 Z1353 91)⟩,⟨Z1619,Z3619,Z1619,Z1619⟩⟩,⟨⟨Z463,(R u107 Z2214 107),Z4118,Z463⟩,⟨Z977,Z2485,Z977,Z977⟩,⟨(R u91 Z1407 91),(R u125 (R u121 Z3148 121) 125),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R (R Z1716 u2 2) u50 50),Z3756,(R (R Z1716 u2 2) u50 50),(R (R Z1716 u2 2) u50 50)⟩⟩,⟨⟨Z618,(R u124 (R u107 Z2259 107) 124),Z618,Z618⟩,⟨(R u6 Z1067 6),(R u124 (R u115 Z2682 115) 124),(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1487,(R Z3314 u127 127),Z1487,Z1487⟩,⟨Z1839,Z3868,Z1839,Z1839⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1950 70),Z4027,(R u65 Z33 65)⟩,⟨(R u71 Z732 71),Z2356,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1178,(R u115 Z2838 115),Z1178,Z1178⟩,⟨(R u91 Z1561 91),Z3500,(R u91 Z1561 91),(R u91 Z1561 91)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z2060 u72 72),Z4090,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z876,(R u107 Z2415 107),Z876,Z876⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u124 Z3095 124),(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩,⟨Z1635,Z3653,Z1635,Z1635⟩⟩,⟨⟨Z474,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z4133 u50 50) u114 114),Z474⟩,⟨Z1004,(R u115 Z2639 115),Z1004,Z1004⟩,⟨(R u124 Z1414 124),Z3158,(R u124 Z1414 124),(R u124 Z1414 124)⟩,⟨(R (R Z1743 u66 66) u114 114),Z3763,(R (R Z1743 u66 66) u114 114),(R (R Z1743 u66 66) u114 114)⟩⟩,⟨⟨(R u6 Z641 6),(R u124 Z2266 124),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u70 Z1095 70),Z2703,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1497,Z3331,Z1497,Z1497⟩,⟨Z1860,Z3876,Z1860,Z1860⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u71 Z1991 71),Z4036,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z786 u72 72),Z2366,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨(R Z1213 u72 72),(R Z2856 u127 127),(R Z1213 u72 72),(R Z1213 u72 72)⟩,⟨(R u91 Z1572 91),Z3566,(R u91 Z1572 91),(R u91 Z1572 91)⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z2140 u41 41) u58 58),Z4102,(R u65 Z405 65)⟩,⟨Z898,(R Z2456 u64 64),Z898,Z898⟩,⟨Z1386,(R u124 (R (R Z3100 u122 122) u123 123) 124),Z1386,Z1386⟩,⟨(R u1 Z1647 1),Z3707,(R u1 Z1647 1),(R u1 Z1647 1)⟩⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z2238,Z4145,(R u107 (R u91 Z519 91) 107)⟩,⟨Z1022,(R (R u115 Z2645 115) u123 123),Z1022,Z1022⟩,⟨(R u124 Z1420 124),(R u63 (R u59 Z3230 59) 63),(R u124 Z1420 124),(R u124 Z1420 124)⟩,⟨(R u115 (R u107 Z1780 107) 115),Z3826,(R u115 (R u107 Z1780 107) 115),(R u115 (R u107 Z1780 107) 115)⟩⟩,⟨⟨(R u70 Z667 70),(R (R Z2297 u41 41) u61 61),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1110,Z2755,Z1110,Z1110⟩,⟨Z1513,Z3372,Z1513,Z1513⟩,⟨(R Z1900 u69 69),Z3880,(R Z1900 u69 69),(R Z1900 u69 69)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u71 Z2000 71),(R (R Z4041 u50 50) u114 114),(R u70 Z278 70)⟩,⟨(R u1 Z798 1),Z2378,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z2881 u64 64),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,⟨(R Z1610 u64 64),Z3613,(R Z1610 u64 64),(R Z1610 u64 64)⟩⟩,⟨⟨Z434,(R (R Z2166 u105 105) u122 122),Z4109,Z434⟩,⟨(R u115 Z937 115),Z2467,(R u115 Z937 115),(R u115 Z937 115)⟩,⟨(R u91 Z1402 91),(R u124 (R Z3104 u122 122) 124),(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R (R Z1687 u105 105) u113 113),Z3715,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩⟩,⟨⟨Z590,(R u124 (R u107 Z2252 107) 124),Z590,Z590⟩,⟨(R Z1051 u69 69),(R u124 (R u115 Z2678 115) 124),(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R Z1475 u89 89),(R u124 Z3303 124),(R Z1475 u89 89),(R Z1475 u89 89)⟩,⟨Z1799,Z3830,Z1799,Z1799⟩⟩,⟨⟨(R u70 Z677 70),Z2329,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u71 Z1146 71),Z2782,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨Z1531,Z3380,Z1531,Z1531⟩,⟨(R u6 Z1923 6),Z4015,(R u6 Z1923 6),(R u6 Z1923 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u70 Z1946 70),Z4023,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u71 Z726 71),Z2345,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u71 Z1155 71),(R u63 Z2814 63),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R u63 Z1544 63),Z3441,(R u63 Z1544 63),(R u63 Z1544 63)⟩⟩,⟨⟨(R u71 Z311 71),Z2023,(R (R Z4056 u50 50) u114 114),(R u71 Z311 71)⟩,⟨Z845,(R u63 Z2392 63),Z845,Z845⟩,⟨(R u91 Z1356 91),Z2907,(R u91 Z1356 91),(R u91 Z1356 91)⟩,⟨Z1622,Z3620,Z1622,Z1622⟩⟩,⟨⟨Z466,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z4119,Z466⟩,⟨Z990,Z2486,Z990,Z990⟩,⟨(R u124 (R u91 Z1408 91) 124),(R u125 (R u121 Z3149 121) 125),(R u124 (R u91 Z1408 91) 124),(R u124 (R u91 Z1408 91) 124)⟩,⟨(R (R Z1718 u2 2) u50 50),Z3759,(R (R Z1718 u2 2) u50 50),(R (R Z1718 u2 2) u50 50)⟩⟩,⟨⟨(R Z627 u69 69),(R u124 Z2261 124),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u6 Z1076 6),(R u124 Z2691 124),(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1488,Z3317,Z1488,Z1488⟩,⟨Z1849,Z3873,Z1849,Z1849⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1952,Z4028,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z746,Z2360,Z746,Z746⟩,⟨Z1181,(R u115 Z2839 115),Z1181,Z1181⟩,⟨(R u91 Z1565 91),Z3510,(R u91 Z1565 91),(R u91 Z1565 91)⟩⟩,⟨⟨(R u1 Z373 1),(R Z2061 u72 72),Z4091,(R u1 Z373 1)⟩,⟨(R (R Z894 u66 66) u114 114),(R u107 Z2419 107),(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u124 Z3096 124),(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,⟨Z1636,Z3654,Z1636,Z1636⟩⟩,⟨⟨(R u91 Z506 91),Z2223,Z4138,(R u91 Z506 91)⟩,⟨Z1006,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z1006,Z1006⟩,⟨(R u124 Z1416 124),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u124 Z1416 124),(R u124 Z1416 124)⟩,⟨(R (R Z1744 u66 66) u114 114),Z3801,(R (R Z1744 u66 66) u114 114),(R (R Z1744 u66 66) u114 114)⟩⟩,⟨⟨(R u6 Z642 6),(R u124 Z2268 124),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u70 Z1099 70),(R (R Z2722 u49 49) u61 61),(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1500,Z3333,Z1500,Z1500⟩,⟨Z1866,Z3877,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u71 Z1993 71),Z4037,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z787 u72 72),Z2367,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1269,Z2859,Z1269,Z1269⟩,⟨(R Z1584 u127 127),Z3569,(R Z1584 u127 127),(R Z1584 u127 127)⟩⟩,⟨⟨Z421,Z2154,Z4105,Z421⟩,⟨(R (R (R Z924 u3 3) u27 27) u51 51),(R Z2458 u64 64),(R (R (R Z924 u3 3) u27 27) u51 51),(R (R (R Z924 u3 3) u27 27) u51 51)⟩,⟨Z1387,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z1387,Z1387⟩,⟨(R u65 Z1670 65),Z3708,(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩,⟨⟨Z551,Z2241,(R (R Z4148 u50 50) u114 114),Z551⟩,⟨(R Z1027 u5 5),(R (R u115 (R Z2646 u113 113) 115) u123 123),(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R u124 Z1421 124),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u124 Z1421 124),(R u124 Z1421 124)⟩,⟨(R u107 Z1783 107),Z3827,(R u107 Z1783 107),(R u107 Z1783 107)⟩⟩,⟨⟨(R u70 Z670 70),(R (R Z2299 u41 41) u61 61),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u71 Z1139 71),Z2767,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨Z1518,Z3373,Z1518,Z1518⟩,⟨(R Z1901 u69 69),Z3881,(R Z1901 u69 69),(R Z1901 u69 69)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u71 Z2002 71),Z4049,(R u70 Z279 70)⟩,⟨(R u65 Z821 65),Z2379,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z2884 u64 64),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,⟨(R Z1611 u64 64),Z3614,(R Z1611 u64 64),(R Z1611 u64 64)⟩⟩,⟨⟨Z437,(R (R Z2167 u105 105) u122 122),Z4114,Z437⟩,⟨(R u115 (R u91 Z939 91) 115),Z2469,(R u115 (R u91 Z939 91) 115),(R u115 (R u91 Z939 91) 115)⟩,⟨(R u91 Z1404 91),(R u125 (R u121 Z3136 121) 125),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z1693,Z3733,Z1693,Z1693⟩⟩,⟨⟨Z599,(R u124 (R u107 Z2255 107) 124),Z599,Z599⟩,⟨(R Z1053 u69 69),(R u115 Z2679 115),(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1481,(R u124 Z3307 124),Z1481,Z1481⟩,⟨Z1824,Z3854,Z1824,Z1824⟩⟩,⟨⟨(R u71 Z714 71),Z2330,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u71 Z1148 71),(R Z2800 u114 114),(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨Z1533,Z3384,Z1533,Z1533⟩,⟨(R u6 Z1925 6),Z4016,(R u6 Z1925 6),(R u6 Z1925 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u70 Z1947 70),Z4024,(R u65 Z31 65)⟩,⟨(R u71 Z729 71),Z2346,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u71 Z1156 71),(R u63 Z2815 63),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R u63 Z1549 63),Z3446,(R u63 Z1549 63),(R u63 Z1549 63)⟩⟩,⟨⟨(R u71 Z312 71),Z2028,Z4077,(R u71 Z312 71)⟩,⟨Z856,(R u107 Z2409 107),Z856,Z856⟩,⟨(R u91 Z1365 91),Z2908,(R u91 Z1365 91),(R u91 Z1365 91)⟩,⟨Z1629,Z3632,Z1629,Z1629⟩⟩,⟨⟨(R Z468 u66 66),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z4121,(R Z468 u66 66)⟩,⟨Z1001,Z2487,Z1001,Z1001⟩,⟨(R u124 (R u91 Z1410 91) 124),(R u125 (R u121 Z3150 121) 125),(R u124 (R u91 Z1410 91) 124),(R u124 (R u91 Z1410 91) 124)⟩,⟨Z1724,Z3760,Z1724,Z1724⟩⟩,⟨⟨(R Z628 u69 69),(R u124 Z2263 124),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u6 Z1077 6),(R u124 Z2693 124),(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1490,Z3319,Z1490,Z1490⟩,⟨Z1850,Z3874,Z1850,Z1850⟩⟩⟩,⟨⟨⟨Z161,(R u7 Z1962 7),Z4032,Z161⟩,⟨Z751,Z2361,Z751,Z751⟩,⟨(R Z1210 u72 72),(R u115 Z2844 115),(R Z1210 u72 72),(R Z1210 u72 72)⟩,⟨(R u91 Z1566 91),Z3524,(R u91 Z1566 91),(R u91 Z1566 91)⟩⟩,⟨⟨(R u65 Z396 65),Z2117,(R (R Z4095 u50 50) u114 114),(R u65 Z396 65)⟩,⟨(R (R Z895 u66 66) u114 114),(R u107 Z2421 107),(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u124 Z3097 124),(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,⟨Z1637,Z3661,Z1637,Z1637⟩⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z2234,(R (R Z4140 u50 50) u114 114),(R u107 (R u91 Z510 91) 107)⟩,⟨Z1013,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z1013,Z1013⟩,⟨(R u124 Z1417 124),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u124 Z1417 124),(R u124 Z1417 124)⟩,⟨(R (R Z1745 u66 66) u114 114),Z3817,(R (R Z1745 u66 66) u114 114),(R (R Z1745 u66 66) u114 114)⟩⟩,⟨⟨(R u6 Z647 6),(R u124 Z2269 124),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u70 Z1100 70),(R Z2749 u113 113),(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1508,Z3339,Z1508,Z1508⟩,⟨Z1869,Z3878,Z1869,Z1869⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u71 Z1997 71),Z4039,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z789 u72 72),Z2368,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨(R (R Z1291 u25 25) u58 58),Z2862,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,⟨Z1587,Z3589,Z1587,Z1587⟩⟩,⟨⟨Z425,Z2161,(R (R Z4106 u50 50) u114 114),Z425⟩,⟨(R u91 Z929 91),Z2464,(R u91 Z929 91),(R u91 Z929 91)⟩,⟨Z1389,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z1389,Z1389⟩,⟨(R u65 Z1673 65),Z3710,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩,⟨⟨Z577,(R u107 Z2250 107),(R (R Z4149 u50 50) u114 114),Z577⟩,⟨Z1035,Z2647,Z1035,Z1035⟩,⟨(R (R Z1450 u25 25) u61 61),(R u124 Z3301 124),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,⟨(R u115 (R u107 Z1786 107) 115),Z3828,(R u115 (R u107 Z1786 107) 115),(R u115 (R u107 Z1786 107) 115)⟩⟩,⟨⟨(R u70 Z673 70),(R u125 Z2305 125),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u71 Z1142 71),Z2768,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨Z1519,Z3375,Z1519,Z1519⟩,⟨(R u6 Z1918 6),Z3882,(R u6 Z1918 6),(R u6 Z1918 6)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u71 Z2003 71),Z4050,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u65 Z824 65),Z2382,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z2885 u64 64),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,⟨(R Z1613 u64 64),Z3615,(R Z1613 u64 64),(R Z1613 u64 64)⟩⟩,⟨⟨(R Z443 u2 2),(R (R Z2168 u105 105) u122 122),Z4115,(R Z443 u2 2)⟩,⟨(R u115 (R u91 Z942 91) 115),Z2483,(R u115 (R u91 Z942 91) 115),(R u115 (R u91 Z942 91) 115)⟩,⟨(R u124 (R u91 Z1405 91) 124),(R u125 (R u121 Z3137 121) 125),(R u124 (R u91 Z1405 91) 124),(R u124 (R u91 Z1405 91) 124)⟩,⟨Z1695,Z3735,Z1695,Z1695⟩⟩,⟨⟨(R Z601 u5 5),(R u107 Z2256 107),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1056 u69 69),(R u115 Z2680 115),(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1482,(R u124 Z3308 124),Z1482,Z1482⟩,⟨Z1825,Z3861,Z1825,Z1825⟩⟩,⟨⟨(R u71 Z717 71),Z2332,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u71 Z1150 71),(R Z2801 u114 114),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨Z1534,Z3386,Z1534,Z1534⟩,⟨(R u70 Z1935 70),Z4019,(R u70 Z1935 70),(R u70 Z1935 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u70 Z1949 70),(R (R Z4025 u50 50) u114 114),(R u65 Z32 65)⟩,⟨(R u71 Z730 71),Z2348,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1163,(R u115 Z2833 115),Z1163,Z1163⟩,⟨(R u63 Z1550 63),Z3495,(R u63 Z1550 63),(R u63 Z1550 63)⟩⟩,⟨⟨(R u71 Z313 71),(R Z2059 u72 72),(R (R Z4083 u50 50) u114 114),(R u71 Z313 71)⟩,⟨(R (R Z868 u2 2) u50 50),(R u107 Z2413 107),(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2910,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩,⟨Z1634,Z3635,Z1634,Z1634⟩⟩,⟨⟨(R Z469 u66 66),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z4132,(R Z469 u66 66)⟩,⟨Z1002,(R u115 Z2630 115),Z1002,Z1002⟩,⟨(R u124 (R u91 Z1411 91) 124),(R (R u125 Z3155 125) u127 127),(R u124 (R u91 Z1411 91) 124),(R u124 (R u91 Z1411 91) 124)⟩,⟨(R (R Z1742 u66 66) u114 114),Z3762,(R (R Z1742 u66 66) u114 114),(R (R Z1742 u66 66) u114 114)⟩⟩,⟨⟨(R u6 Z638 6),(R u124 Z2265 124),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u70 Z1089 70),Z2700,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1494,Z3320,Z1494,Z1494⟩,⟨Z1852,Z3875,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u7 Z1971 7),Z4035,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z758,Z2362,Z758,Z758⟩,⟨(R Z1212 u72 72),(R u115 Z2845 115),(R Z1212 u72 72),(R Z1212 u72 72)⟩,⟨(R u91 Z1571 91),Z3564,(R u91 Z1571 91),(R u91 Z1571 91)⟩⟩,⟨⟨(R u65 Z399 65),(R (R Z2138 u41 41) u58 58),Z4097,(R u65 Z399 65)⟩,⟨(R (R Z897 u66 66) u114 114),Z2435,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,⟨Z1375,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z1375,Z1375⟩,⟨Z1639,Z3670,Z1639,Z1639⟩⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z2236,Z4142,(R u107 (R u91 Z516 91) 107)⟩,⟨Z1019,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z1019,Z1019⟩,⟨(R u124 Z1419 124),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u124 Z1419 124),(R u124 Z1419 124)⟩,⟨Z1746,Z3823,Z1746,Z1746⟩⟩,⟨⟨(R u70 Z664 70),Z2280,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1105,Z2753,Z1105,Z1105⟩,⟨Z1512,Z3341,Z1512,Z1512⟩,⟨(R Z1875 u5 5),Z3879,(R Z1875 u5 5),(R Z1875 u5 5)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u71 Z1999 71),Z4040,(R u70 Z277 70)⟩,⟨(R u1 Z795 1),Z2376,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z2880 u64 64),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,⟨(R Z1609 u64 64),Z3591,(R Z1609 u64 64),(R Z1609 u64 64)⟩⟩,⟨⟨Z433,(R (R Z2164 u105 105) u122 122),Z4108,Z433⟩,⟨(R u115 (R u91 Z933 91) 115),Z2466,(R u115 (R u91 Z933 91) 115),(R u115 (R u91 Z933 91) 115)⟩,⟨Z1392,(R u124 (R Z3103 u123 123) 124),Z1392,Z1392⟩,⟨(R u65 Z1679 65),Z3713,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩,⟨⟨Z579,(R u107 Z2251 107),(R (R Z4151 u50 50) u114 114),Z579⟩,⟨Z1037,Z2666,Z1037,Z1037⟩,⟨(R (R Z1451 u25 25) u61 61),(R u124 Z3302 124),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,⟨(R u115 (R u107 Z1789 107) 115),Z3829,(R u115 (R u107 Z1789 107) 115),(R u115 (R u107 Z1789 107) 115)⟩⟩,⟨⟨(R u70 Z676 70),(R Z2324 u105 105),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u71 Z1144 71),(R Z2776 u50 50),(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨Z1520,Z3378,Z1520,Z1520⟩,⟨(R u6 Z1921 6),Z3885,(R u6 Z1921 6),(R u6 Z1921 6)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u71 Z2004 71),Z4051,(R u7 Z295 7)⟩,⟨(R u65 Z830 65),(R u63 Z2385 63),(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2893,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,⟨Z1617,Z3616,Z1617,Z1617⟩⟩,⟨⟨Z457,(R u107 Z2203 107),(R (R Z4116 u50 50) u114 114),Z457⟩,⟨Z976,Z2484,Z976,Z976⟩,⟨(R u91 Z1406 91),(R u125 (R u121 Z3138 121) 125),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z1704,Z3737,Z1704,Z1704⟩⟩,⟨⟨(R Z602 u5 5),(R u124 (R u107 Z2257 107) 124),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u6 Z1063 6),(R u124 (R u115 Z2681 115) 124),(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1485,(R u124 Z3309 124),Z1485,Z1485⟩,⟨Z1828,Z3866,Z1828,Z1828⟩⟩,⟨⟨(R u71 Z720 71),Z2335,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u71 Z1152 71),Z2806,(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨(R u63 Z1538 63),Z3415,(R u63 Z1538 63),(R u63 Z1538 63)⟩,⟨(R u70 Z1938 70),Z4020,(R u70 Z1938 70),(R u70 Z1938 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1834087 ok1834087)
