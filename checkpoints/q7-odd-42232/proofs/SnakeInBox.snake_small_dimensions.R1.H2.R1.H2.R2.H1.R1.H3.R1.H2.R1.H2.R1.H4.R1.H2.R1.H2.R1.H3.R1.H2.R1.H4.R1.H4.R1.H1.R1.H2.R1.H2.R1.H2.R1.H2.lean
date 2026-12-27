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
private def s2472821 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3522869) (lf 286739) (lf 286739)) (node (lf 10994736874783114616866) (lf 12214845494) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13490512067) (lf 53332690051105)) (node (node (lf 1695919) (lf 3539301) (lf 1695919) (lf 1695919)) (node (lf 1080969475564880016) (lf 138555109113976) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 15906611405) (lf 61030076604459)) (node (node (lf 119307280507029) (lf 16107044869) (lf 119307280507029) (lf 119307280507029)) (lf 34638710399003) (lf 122610110881943) (lf 132506789224625)) (node (node (lf 1318945) (lf 15033573472) (lf 1318945) (lf 1318945)) (lf 106115691372719) (lf 999920078253801626) (lf 3187075))) (node (node (node (lf 172037) (lf 3473729) (lf 172037) (lf 172037)) (node (lf 4094009381) (lf 123158187999296) (lf 4094009381) (lf 4094009381)) (lf 99135754527527676485861384) (lf 141302345490649)) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (lf 846777897163456660) (lf 14966972615) (lf 68727060930637)) (node (node (lf 50031738707987) (lf 12080701492) (lf 50031738707987) (lf 50031738707987)) (lf 33539064504349) (lf 48934106505241) (lf 141303956185273)) (node (node (lf 7084274890716363292816) (lf 109961363914776) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 141300197744829) (lf 68725718556749) (lf 3326221))) (node (node (node (lf 79791760533807327459983364) (lf 3162443) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 119860995244116) (lf 4228259887) (lf 4228259887)) (lf 50032947060803) (lf 195720049623076)) (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (lf 66524279136309) (lf 132505178595529) (lf 62129856929839)) (node (node (lf 4093878293) (lf 15033491552) (lf 4093878293) (lf 4093878293)) (lf 139101174472891) (lf 123709622509769) (lf 2072701)) (node (node (lf 29140078370853) (lf 14362001448) (lf 29140078370853) (lf 29140078370853)) (lf 4765294659) (lf 9298167940976811344076) (lf 3490073))) (node (node (node (lf 1679533) (lf 3490139) (lf 1679533) (lf 1679533)) (node (lf 1450033) (lf 131956025983066) (lf 1450033) (lf 1450033)) (lf 6241755211) (lf 8121032777)) (node (node (lf 118208171548823) (lf 12214255621) (lf 118208171548823) (lf 118208171548823)) (lf 94300641436780481776779288) (lf 12544200349672429617172) (lf 62129856946225)) (node (node (lf 6375612447) (lf 12080783412) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 8265118743802991411352) (lf 69826438225983)) (node (node (lf 819750800901554310) (lf 128654940913716) (lf 819750800901554310) (lf 819750800901554310)) (lf 5704851525) (lf 52232909938719) (lf 3457321)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 102816082649251) (lf 117660227125306) (lf 102816082649251) (lf 102816082649251)) (lf 118211393151171) (lf 53332555800609)) (node (node (lf 270353) (lf 3457387) (lf 270353) (lf 270353)) (lf 1387141674337476644) (lf 5436465223) (lf 1071986469458493610)) (node (node (lf 119307817394325) (lf 16912449541) (lf 119307817394325) (lf 119307817394325)) (lf 1414164371881811994) (lf 122060287959190) (lf 9445818464107209818288)) (node (node (lf 35736342732825) (lf 16107315312) (lf 35736342732825) (lf 35736342732825)) (lf 864796144299327662) (lf 68725987057755) (lf 3416479))) (node (node (node (lf 1220741) (lf 3424579) (lf 1220741) (lf 1220741)) (node (lf 11611234469) (lf 138551351017536) (lf 11611234469) (lf 11611234469)) (lf 119311039013063) (lf 123709890961569)) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (lf 105015777091735) (lf 1712209) (lf 132507057873101)) (node (node (lf 120407194837147) (lf 12483354682) (lf 120407194837147) (lf 120407194837147)) (lf 35738221977629) (lf 53332287332377) (lf 140754200363192)) (node (node (lf 2617548835) (lf 123155503644696) (lf 2617548835) (lf 2617548835)) (lf 106115557171361) (lf 139103322218715) (lf 3260687))) (node (node (node (lf 237585) (lf 3211601) (lf 237585) (lf 237585)) (node (lf 7449600047) (lf 136353669906516) (lf 7449600047) (lf 7449600047)) (lf 12175256455500821782594) (lf 16040927399)) (node (node (lf 117110136348821) (lf 3506559) (lf 117110136348821) (lf 117110136348821)) (lf 31339772715033) (lf 132506252353737) (lf 69826438324271)) (node (node (lf 10805813403) (lf 16107233392) (lf 10805813403) (lf 10805813403)) (lf 106115557138605) (lf 119311441666201) (lf 208915598639164)) (node (node (lf 99517413499043) (lf 16107044904) (lf 99517413499043) (lf 99517413499043)) (lf 13356277955) (lf 9298154428528259072156) (lf 3277083))) (node (node (node (lf 647185) (lf 3375457) (lf 647185) (lf 647185)) (node (lf 35737416605737) (lf 128657893703776) (lf 35737416605737) (lf 35737416605737)) (lf 7315529805) (lf 66528037642281)) (node (node (lf 118209782145171) (lf 12885426181) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719513) (lf 121510330671253) (lf 13577312605488510992464)) (node (node (lf 6375858207) (lf 12483436602) (lf 6375858207) (lf 6375858207)) (lf 69823350956091) (lf 52233044189259) (lf 141304224751809)) (node (node (lf 89462576903014139050622984) (lf 12080627764) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117111478853827) (lf 123710025195679) (lf 3195179)))) (node (node (node (node (lf 1335431) (lf 3178813) (lf 1335431) (lf 1335431)) (node (lf 1053937981860438178) (lf 131953878499386) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7896134315035445444742) (lf 12986944728738600452128)) (node (node (lf 1319057) (lf 3375473) (lf 1319057) (lf 1319057)) (lf 11363464596172608667668) (lf 7449862223) (lf 62129722712141)) (node (node (lf 7969714099905612644488) (lf 1187847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819341499) (lf 1777753) (lf 991319)) (node (node (lf 87045020344130017658339344) (lf 16912621692) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1581121) (lf 51133398294557) (lf 3547567))) (node (node (node (lf 188423) (lf 3211591) (lf 188423) (lf 188423)) (node (lf 15906250925) (lf 119860189937736) (lf 15906250925) (lf 15906250925)) (lf 128107668906181) (lf 8302034753247350751392)) (node (node (lf 46732801122323) (lf 3375485) (lf 46732801122323) (lf 46732801122323)) (lf 104465954168982) (lf 62127843418185) (lf 1135039063399416012)) (node (node (lf 981871590655615122) (lf 13422878792) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570810925) (lf 66526963769417) (lf 1153058409375531192)) (node (node (lf 11208532131) (lf 138548666662936) (lf 11208532131) (lf 11208532131)) (lf 141300197695649) (lf 121510733455517) (lf 3227925))) (node (node (node (lf 1286289) (lf 3424597) (lf 1286289) (lf 1286289)) (node (lf 16040468655) (lf 123159664394326) (lf 16040468655) (lf 16040468655)) (lf 129206509461699) (lf 15973810342)) (node (node (lf 7822230220957683957892) (lf 1187845) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524816023605) (lf 8855446076609772716176) (lf 132507192090799)) (node (node (lf 12684894365) (lf 16912539772) (lf 12684894365) (lf 12684894365)) (lf 139101174472861) (lf 123709622493337) (lf 17249050813)) (node (node (lf 1368103) (lf 100067638165556) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 69825498701915) (lf 3211553))) (node (node (node (lf 1302673) (lf 3490145) (lf 1302673) (lf 1302673)) (node (lf 91882494582086001678942224) (lf 15033417824) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14027432139) (lf 16175145161)) (node (node (lf 7896026205551422750854) (lf 14228168788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184565) (lf 118761551593620) (lf 13577312605488242360368)) (node (node (lf 12819112095) (lf 13422960712) (lf 12819112095) (lf 12819112095)) (lf 69823350956063) (lf 1558297154291458074) (lf 141303956250849)) (node (node (lf 89464347826477860678582280) (lf 116560447045686) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 918844288368394372) (lf 122610245099679) (lf 3178801)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 3020251173) (lf 109964048269376) (lf 3020251173) (lf 3020251173)) (lf 99135754527527676485877828) (lf 123710025212113)) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (lf 103366442524836) (lf 16040730831) (lf 7315742765)) (node (node (lf 1269787) (lf 10201653272) (lf 1269787) (lf 1269787)) (lf 35738222026797) (lf 48934106603545) (lf 712759)) (node (node (lf 106113677893785) (lf 98966247473176) (lf 106113677893785) (lf 106113677893785)) (lf 11806208975238779502624) (lf 68725987057749) (lf 3195149))) (node (node (node (lf 1237127) (lf 3424585) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 136352864600136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262138234951729288) (lf 9445746396616225063072)) (node (node (lf 46732801187861) (lf 3473789) (lf 46732801187861) (lf 46732801187861)) (lf 1515577) (lf 101553901283135817486237712) (lf 1135039063399170220)) (node (node (lf 4093878299) (lf 14362402902) (lf 4093878299) (lf 4093878299)) (lf 95509714816837451367415836) (lf 123709622509781) (lf 1925339)) (node (node (lf 1351717) (lf 12482723880) (lf 1351717) (lf 1351717)) (lf 9445602264933595480224) (lf 139103322218701) (lf 3375385))) (node (node (node (lf 1417349) (lf 3424599) (lf 1417349) (lf 1417349)) (node (lf 12819226791) (lf 138552827412566) (lf 12819226791) (lf 12819226791)) (lf 1053962173263995074) (lf 1908841)) (node (node (lf 47830836387863) (lf 327685) (lf 47830836387863) (lf 47830836387863)) (lf 35737953443865) (lf 1531274456747122756) (lf 16040943791)) (node (node (lf 14832607389) (lf 10201735192) (lf 14832607389) (lf 14832607389)) (lf 9298023808194401697964) (lf 136904298930377) (lf 1153060608667254972)) (node (node (lf 100617059360931) (lf 116560312827956) (lf 100617059360931) (lf 100617059360931)) (lf 5167947843) (lf 53332690001951) (lf 3211559))) (node (node (node (lf 1433735) (lf 3391845) (lf 1433735) (lf 1433735)) (node (lf 132504104607919) (lf 15704506474) (lf 132504104607919) (lf 132504104607919)) (lf 14832771277) (lf 1925227)) (node (node (lf 84628054252196339615170568) (lf 14630821978) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1116994424628740248) (lf 52232641372183) (lf 141303419347177)) (node (node (lf 14966579355) (lf 14362484822) (lf 14966579355) (lf 14966579355)) (lf 96111964126363120197550110) (lf 122610379350219) (lf 1157563659344281792)) (node (node (lf 58827831877675) (lf 128655075131446) (lf 58827831877675) (lf 58827831877675)) (lf 1630279) (lf 1008928926440472734) (lf 3391797))))) (node (node (node (node (node (lf 548883) (lf 3277113) (lf 548883) (lf 548883)) (node (lf 129204361732267) (lf 105565599039546) (lf 129204361732267) (lf 129204361732267)) (lf 118211393167559) (lf 53332690018385)) (node (node (lf 927837191354318982) (lf 3359083) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1080969475564863632) (lf 16644030584) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 8707854109071898132676) (lf 1630363545496281162)) (node (node (lf 119307817394327) (lf 16107217008) (lf 119307817394327) (lf 119307817394327)) (lf 33539064422427) (lf 119311441649815) (lf 9445818464107210014928)) (node (node (lf 35736342749209) (lf 15704342545) (lf 35736342749209) (lf 35736342749209)) (lf 106115691372703) (lf 1810525) (lf 3195139))) (node (node (node (lf 303109) (lf 3506497) (lf 303109) (lf 303109)) (node (lf 7315365933) (lf 128655746220096) (lf 7315365933) (lf 7315365933)) (lf 114912455614661) (lf 141302345490641)) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 16040714439) (lf 68727060930605)) (node (node (lf 10404224882845128286226) (lf 12214255623) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860085) (lf 66526426882073) (lf 141303956054201)) (node (node (lf 8264866511433774596240) (lf 116558433779736) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691389089) (lf 105180088500219139439820828) (lf 3162383))) (node (node (node (lf 684626317392527492) (lf 3195211) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243499) (lf 123159530176596) (lf 4228243499) (lf 4228243499)) (lf 58829979623499) (lf 195720318058532)) (node (node (lf 117110136283283) (lf 3408255) (lf 117110136283283) (lf 117110136283283)) (lf 35737953558569) (lf 132506252353743) (lf 69826572574799)) (node (node (lf 6241361941) (lf 15704342535) (lf 6241361941) (lf 6241361941)) (lf 103916399665325) (lf 136904298930391) (lf 68726792364093)) (node (node (lf 3020234789) (lf 14630469672) (lf 3020234789) (lf 3020234789)) (lf 5033730115) (lf 8265136760400524181660) (lf 3522841))) (node (node (node (lf 918828892453732484) (lf 3539291) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 35737416622121) (lf 136354072559706) (lf 35737416622121) (lf 35737416622121)) (lf 7315497035) (lf 8121032745)) (node (node (lf 118209782161559) (lf 12214902838) (lf 118209782161559) (lf 118209782161559)) (lf 106115288719541) (lf 121510599237829) (lf 62129856913489)) (node (node (lf 2080595991) (lf 12214255633) (lf 2080595991) (lf 2080595991)) (lf 35738356244535) (lf 9150562459341049888920) (lf 1720444884026638398)) (node (node (lf 57728185999399) (lf 131953475846196) (lf 57728185999399) (lf 57728185999399)) (lf 5704884293) (lf 69825364451359) (lf 3506473)))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 1335429) (lf 1335429)) (node (lf 129204361715875) (lf 119859250413626) (lf 129204361715875) (lf 129204361715875)) (lf 13893165251) (lf 53332555735073)) (node (node (lf 401425) (lf 3506539) (lf 401425) (lf 401425)) (lf 1387141674337476628) (lf 6375989323) (lf 1941613)) (node (node (lf 119309428007061) (lf 16912523388) (lf 119309428007061) (lf 119309428007061)) (lf 11584834534455803985946) (lf 118761685827734) (lf 9445818464106941382832)) (node (node (lf 53328528777241) (lf 16643981329) (lf 53328528777241) (lf 53328528777241)) (lf 864796144299327646) (lf 53332555816989) (lf 3449251))) (node (node (node (lf 1351813) (lf 3178821) (lf 1351813) (lf 1351813)) (node (lf 12684992683) (lf 12885934144) (lf 12684992683) (lf 12684992683)) (lf 128107668906183) (lf 123709890896033)) (node (node (lf 29138736029715) (lf 3539321) (lf 29138736029715) (lf 29138736029715)) (lf 101717107859607) (lf 53331750412361) (lf 132507057873069)) (node (node (lf 102814874558611) (lf 12885426183) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311925) (lf 66526426865737) (lf 140754200232120)) (node (node (lf 2885984291) (lf 128653061865496) (lf 2885984291) (lf 2885984291)) (lf 141300197728441) (lf 123709890977949) (lf 3293455))) (node (node (node (lf 368657) (lf 3342673) (lf 368657) (lf 368657)) (node (lf 11879702699) (lf 138552693194836) (lf 11879702699) (lf 11879702699)) (lf 12175328513094859710530) (lf 15637995687)) (node (node (lf 6641530511650192507012) (lf 3539327) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524279136297) (lf 8265082710607389065360) (lf 13503521126143666798638)) (node (node (lf 10537361557) (lf 16643981319) (lf 10537361557) (lf 10537361557)) (lf 106115557138589) (lf 136903762043033) (lf 1711436585126035516)) (node (node (lf 94569074278532) (lf 16643981352) (lf 94569074278532) (lf 94569074278532)) (lf 13624713411) (lf 9298167940976408625308) (lf 3490077))) (node (node (node (lf 385055) (lf 3408225) (lf 385055) (lf 385055)) (node (lf 62125695672361) (lf 131956428636256) (lf 62125695672361) (lf 62125695672361)) (lf 6241755205) (lf 62129453998121)) (node (node (lf 118209782210711) (lf 12885991488) (lf 118209782210711) (lf 118209782210711)) (lf 136902151184567) (lf 120960776315076) (lf 13577312605488510992432)) (node (node (lf 86441664369572614550798358) (lf 12885426193) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211743) (lf 51133398212635) (lf 141304224686305)) (node (node (lf 89464347826477860678582308) (lf 102266795671606) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 117111747289283) (lf 123710025162959) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3277117) (lf 1597575) (lf 1597575)) (node (lf 1053944579064422562) (lf 136351925076026) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1646665) (lf 12986944728738332016672)) (node (node (lf 1450129) (lf 3408241) (lf 1450129) (lf 1450129)) (lf 103916265447573) (lf 14027448523) (lf 62129722712109)) (node (node (lf 7969822186296669536392) (lf 1105937) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855787295844155546) (lf 53332287348821) (lf 991287)) (node (node (lf 87046200935750735069642768) (lf 1032209) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 96716463925156082222497824) (lf 68725718605901) (lf 3383707))) (node (node (node (lf 319495) (lf 3227975) (lf 319495) (lf 319495)) (node (lf 12684992677) (lf 123158724870216) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443769540) (lf 9445746397716005191840)) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (lf 101167352037526) (lf 62128917192781) (lf 1135039063399415980)) (node (node (lf 981886983952629915) (lf 14227767303) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570810909) (lf 53332287234073) (lf 2072811)) (node (node (lf 11476967587) (lf 10201579544) (lf 11476967587) (lf 11476967587)) (lf 7121298999747529801888) (lf 123709890928845) (lf 3277077))) (node (node (node (lf 1417361) (lf 3473749) (lf 1417361) (lf 1417361)) (node (lf 11745452199) (lf 128657222615126) (lf 11745452199) (lf 11745452199)) (lf 981897982156300482) (lf 15570878630)) (node (node (lf 7822230220957885309060) (lf 1089553) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 31339638497305) (lf 1744981) (lf 16175194319)) (node (node (lf 14832378013) (lf 1032199) (lf 14832378013) (lf 14832378013)) (lf 139100905971885) (lf 136903762026697) (lf 16980484285)) (node (node (lf 25841275035683) (lf 102266661453876) (lf 25841275035683) (lf 25841275035683)) (lf 46734143692867) (lf 53332690034719) (lf 3277089))) (node (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491191824) (lf 131957099724906) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 13758980293) (lf 16712016073)) (node (node (lf 1253401) (lf 14362001413) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 120960574849172) (lf 13577312604388730732592)) (node (node (lf 14966595743) (lf 14227767313) (lf 14966595743) (lf 14966595743)) (lf 69823216705591) (lf 12765570287955624935450) (lf 141303956250817)) (node (node (lf 89464347826477860678565896) (lf 117659958689846) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 954873085387358340) (lf 1008928926708973774) (lf 3211569)))) (node (node (node (node (lf 873787397950718084) (lf 3375425) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288703013) (lf 116561118134336) (lf 3288703013) (lf 3288703013)) (lf 99135754491495030974873608) (lf 141302345490653)) (node (node (lf 1812111379) (lf 3506545) (lf 1812111379) (lf 1812111379)) (lf 103366442524820) (lf 13893198023) (lf 8389533805)) (node (node (lf 50031738724379) (lf 327687) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026781) (lf 53332287348809) (lf 2039929)) (node (node (lf 123705863938201) (lf 100065759117336) (lf 123705863938201) (lf 123705863938201)) (lf 11806208975238511067168) (lf 53332555767837) (lf 3244301))) (node (node (node (lf 1368199) (lf 3457353) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 138551887888456) (lf 1433647) (lf 1433647)) (lf 8560262142083443769480) (lf 7315431461)) (node (node (lf 83418980732527781374738436) (lf 3506557) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737953558581) (lf 101553901350691461298487312) (lf 1957999)) (node (node (lf 2214830101) (lf 14630469639) (lf 2214830101) (lf 2214830101)) (lf 106115557187765) (lf 119311441764553) (lf 1925307)) (node (node (lf 29139809902627) (lf 12885426216) (lf 29139809902627) (lf 29139809902627)) (lf 9445602264933327044768) (lf 139103322218653) (lf 3408153))) (node (node (node (lf 1679493) (lf 3359067) (lf 1679493) (lf 1679493)) (node (lf 16040452263) (lf 14362329174) (lf 16040452263) (lf 16040452263)) (lf 1679437) (lf 8121098345)) (node (node (lf 84023517546408279781031942) (lf 1089576) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524816023593) (lf 1531274456747122708) (lf 1080995317913600174)) (node (node (lf 1302559) (lf 327697) (lf 1302559) (lf 1302559)) (lf 9298023808194401697948) (lf 123709622395033) (lf 8523735135)) (node (node (lf 11745419427) (lf 117659824472116) (lf 11745419427) (lf 11745419427)) (lf 5704818755) (lf 69825498701903) (lf 3309863))) (node (node (node (lf 1695879) (lf 3424613) (lf 1695879) (lf 1695879)) (node (lf 132504104607917) (lf 136355548954736) (lf 132504104607917) (lf 132504104607917)) (lf 15906513101) (lf 61030211084363)) (node (node (lf 84628054252200188107210760) (lf 15033475168) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1116998273120764056) (lf 6376054807) (lf 132507057856689)) (node (node (lf 12819095703) (lf 14630469649) (lf 12819095703) (lf 12819095703)) (lf 106115691405495) (lf 14967087323) (lf 1157563659344150720)) (node (node (lf 58827831894059) (lf 131953610063926) (lf 58827831894059) (lf 58827831894059)) (lf 43435608825923) (lf 1004422578034032798) (lf 3424565))))) (node (node (node (node (node (lf 548899) (lf 3359035) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 109963645616186) (lf 102815948431523) (lf 102815948431523)) (lf 13893181639) (lf 53332690018337)) (node (node (lf 1187857) (lf 3391851) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 16912466044) (lf 1482805) (lf 1482805)) (lf 1695823) (lf 1630363545496281130)) (node (node (lf 119309428007063) (lf 16643981317) (lf 119309428007063) (lf 119309428007063)) (lf 34638576050203) (lf 122609976533143) (lf 9445818464107210014896)) (node (node (lf 53328528793625) (lf 15704662122) (lf 53328528793625) (lf 53328528793625)) (lf 105015911309487) (lf 53332555817045) (lf 3219847))) (node (node (node (lf 565253) (lf 3522881) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651620) (lf 131954281152576) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 119310502125765) (lf 123710025113761)) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 16040845519) (lf 8389501005)) (node (node (lf 10404368998033204142098) (lf 12214919222) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860061) (lf 53332287332425) (lf 136904835801273)) (node (node (lf 8265006124671624773776) (lf 117657945423896) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 141300197744817) (lf 123709890978005) (lf 3211535))) (node (node (node (lf 7379382255801213173892) (lf 3342667) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228243495) (lf 128657088397396) (lf 4228243495) (lf 4228243495)) (lf 58829979639883) (lf 1603340847951675428)) (node (node (lf 117108525703317) (lf 3441023) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558553) (lf 132505178579145) (lf 69826572574767)) (node (node (lf 6241624093) (lf 15704580202) (lf 6241624093) (lf 6241624093)) (lf 103916399665309) (lf 123709622509721) (lf 208915598770268)) (node (node (lf 3557105701) (lf 15033172008) (lf 3557105701) (lf 3557105701)) (lf 5033746499) (lf 9298167940976811344028) (lf 3162395))) (node (node (node (lf 253969) (lf 3277149) (lf 253969) (lf 253969)) (node (lf 62125695688745) (lf 138553095848026) (lf 62125695688745) (lf 62125695688745)) (lf 5436448837) (lf 7047028777)) (node (node (lf 100615985488019) (lf 12482723845) (lf 100615985488019) (lf 100615985488019)) (lf 101717107974297) (lf 121510599237781) (lf 62129856913457)) (node (node (lf 6375596059) (lf 12215001142) (lf 6375596059) (lf 6375596059)) (lf 35738356244527) (lf 9150593986187708924056) (lf 141304224751857)) (node (node (lf 31339370061861) (lf 136351522422836) (lf 31339370061861) (lf 31339370061861)) (lf 97926090784102505085681668) (lf 123710025195735) (lf 3522857)))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1597573) (lf 1597573)) (node (lf 129205167055019) (lf 123157785346106) (lf 129205167055019) (lf 129205167055019)) (lf 14430036163) (lf 12986944728738600517712)) (node (node (lf 663569) (lf 3162479) (lf 663569) (lf 663569)) (lf 1387139475112755220) (lf 6375989319) (lf 7584194667)) (node (node (lf 119309428072601) (lf 1032197) (lf 119309428072601) (lf 119309428072601)) (lf 1414163272302936090) (lf 999917878962077846) (lf 9445818463007429755056)) (node (node (lf 53330676293661) (lf 16644186232) (lf 53330676293661) (lf 53330676293661)) (lf 864796144299262110) (lf 51133398294605) (lf 3482023))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 11879686309) (lf 116561655005256) (lf 11879686309) (lf 11879686309)) (lf 128106595147913) (lf 141302345474209)) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (lf 105015642742935) (lf 62128917192783) (lf 139104396091597)) (node (node (lf 102815008776339) (lf 12886007872) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311917) (lf 48933972287513) (lf 136904768684216)) (node (node (lf 2886000675) (lf 131951596797976) (lf 2886000675) (lf 2886000675)) (lf 106115557105825) (lf 121510733455565) (lf 3358995))) (node (node (node (lf 630801) (lf 3375445) (lf 630801) (lf 630801)) (node (lf 11879702695) (lf 14228111444) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 16040648871)) (node (node (lf 7822122132367603810436) (lf 1105925) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737953542185) (lf 8855378520966094717072) (lf 16175194347)) (node (node (lf 12684861595) (lf 16644104312) (lf 12684861595) (lf 12684861595)) (lf 139101174472885) (lf 123709622493385) (lf 17249050861)) (node (node (lf 98967120789636) (lf 16912449576) (lf 98967120789636) (lf 98967120789636)) (lf 13624729795) (lf 1826911) (lf 3408159))) (node (node (node (lf 647199) (lf 3440993) (lf 647199) (lf 647199)) (node (lf 62126769446957) (lf 136354475212896) (lf 62126769446957) (lf 62126769446957)) (lf 7315497029) (lf 66527500509225)) (node (node (lf 6715326495144419672198) (lf 13422362629) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297241) (lf 990910679573102740) (lf 111225344864161882050265136)) (node (node (lf 10805829787) (lf 12886089792) (lf 10805829787) (lf 10805829787)) (lf 69823350956087) (lf 52232909840411) (lf 141304224686273)) (node (node (lf 89464347790445215167578120) (lf 105565330604086) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 117111747322053) (lf 123710025162911) (lf 3457325)))) (node (node (node (node (lf 1335443) (lf 3309885) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 138550948364346) (lf 1417261) (lf 1417261)) (lf 48933703852101) (lf 12986944727638820388896)) (node (node (lf 1712273) (lf 3441009) (lf 1712273) (lf 1712273)) (lf 101716973625493) (lf 14027448519) (lf 8389501035)) (node (node (lf 7969822190145161576584) (lf 1187975) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1548349) (lf 48934106603593) (lf 1040471)) (node (node (lf 123705863954585) (lf 1187966) (lf 123705863954585) (lf 123705863954585)) (lf 11806208975238779568176) (lf 68725718605853) (lf 3227913))) (node (node (node (lf 581639) (lf 3375433) (lf 581639) (lf 581639)) (node (lf 15906218149) (lf 128656283091016) (lf 15906218149) (lf 15906218149)) (lf 7969930299079227113608) (lf 9445746397716005126304)) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (lf 855785096552431766) (lf 62128917192777) (lf 1080994218401956012)) (node (node (lf 1286173) (lf 14228185172) (lf 1286173) (lf 1286173)) (lf 95507501207548606221221916) (lf 66526963769369) (lf 2072795)) (node (node (lf 11476983971) (lf 12080021544) (lf 11476983971) (lf 11476983971)) (lf 9445602264933595545776) (lf 139103322218709) (lf 3162391))) (node (node (node (lf 1679505) (lf 3490133) (lf 1679505) (lf 1679505)) (node (lf 12819226795) (lf 131955757547606) (lf 12819226795) (lf 12819226795)) (lf 1053955576194228418) (lf 130857454583974)) (node (node (lf 1237015) (lf 1187973) (lf 1237015) (lf 1237015)) (lf 66524279119913) (lf 48933972254741) (lf 16175194287)) (node (node (lf 12684861589) (lf 1106046) (lf 12684861589) (lf 12684861589)) (lf 139100905971869) (lf 119311307448473) (lf 16980353213)) (node (node (lf 30239321546787) (lf 105565196386356) (lf 30239321546787) (lf 30239321546787)) (lf 4899512387) (lf 53332690001999) (lf 3424547))) (node (node (node (lf 1695889) (lf 3539297) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 136355146301546) (lf 106114751783085) (lf 106114751783085)) (lf 14832738507) (lf 136905372803273)) (node (node (lf 84626873552489231146975240) (lf 14362386518) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136902151184537) (lf 990910679573102740) (lf 132507192074417)) (node (node (lf 10671579287) (lf 14228267092) (lf 10671579287) (lf 10671579287)) (lf 69823216705583) (lf 1558296054712582170) (lf 141303956119745)) (node (node (lf 1400875) (lf 119858981978166) (lf 1400875) (lf 1400875)) (lf 954875284410613892) (lf 1008928926708973726) (lf 3309873)))) (node (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 4094042157) (lf 117660629778496) (lf 4094042157) (lf 4094042157)) (lf 99135754527523827993837576) (lf 123710025212065)) (node (node (lf 1812127763) (lf 3539313) (lf 1812127763) (lf 1812127763)) (lf 101167217803412) (lf 14966972619) (lf 7584194637)) (node (node (lf 32437673615379) (lf 1105960) (lf 32437673615379) (lf 32437673615379)) (lf 68723839311931) (lf 66526963769431) (lf 1693419987324829752)) (node (node (lf 123708011454621) (lf 102264782405656) (lf 123708011454621) (lf 123708011454621)) (lf 11806208974138999439392) (lf 68725987057741) (lf 3260685))) (node (node (node (lf 1630343) (lf 3490121) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 13422805064) (lf 3288719403) (lf 3288719403)) (lf 8560262142083443753096) (lf 195720318353476)) (node (node (lf 83418980840616371454885892) (lf 3539325) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 31339772813353) (lf 114912858317001) (lf 69826572574827)) (node (node (lf 4093911069) (lf 14630838362) (lf 4093911069) (lf 4093911069)) (lf 106115557187757) (lf 136903762043093) (lf 1794235)) (node (node (lf 2751766563) (lf 13422362664) (lf 2751766563) (lf 2751766563)) (lf 9445602263833815416992) (lf 139103053717709) (lf 3424537))) (node (node (node (lf 1417373) (lf 3391835) (lf 1417373) (lf 1417373)) (node (lf 16040583343) (lf 123159932829786) (lf 16040583343) (lf 16040583343)) (lf 5436448843) (lf 7584161865)) (node (node (lf 87421443301523) (lf 12080021509) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023577) (lf 1531272257522401300) (lf 1974385)) (node (node (lf 2214846491) (lf 1187880) (lf 2214846491) (lf 2214846491)) (lf 9298023808194401632412) (lf 136904298930329) (lf 8523735103)) (node (node (lf 12282290339) (lf 119858847760436) (lf 12282290339) (lf 12282290339)) (lf 46734412161093) (lf 69825498701855) (lf 3408169))) (node (node (node (lf 1433759) (lf 3457381) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 138554572243056) (lf 864788446912544912) (lf 864788446912544912)) (lf 14832738501) (lf 61030211084331)) (node (node (lf 84628054252200188107194376) (lf 15704342533) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1531963) (lf 12617996333166656798742) (lf 132507057660081)) (node (node (lf 14966579351) (lf 14630920282) (lf 14966579351) (lf 14966579351)) (lf 106115691405487) (lf 14832853195) (lf 1157563658807279808)) (node (node (lf 58827831861283) (lf 136351656640566) (lf 58827831861283) (lf 58827831861283)) (lf 47834058006599) (lf 1843297) (lf 3473717))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391803) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129204227498147) (lf 116560715481146) (lf 129204227498147) (lf 129204227498147)) (lf 14430052551) (lf 53332689952801)) (node (node (lf 139273) (lf 3441003) (lf 139273) (lf 139273)) (lf 33538661720085) (lf 5436465227) (lf 1630363545428901930)) (node (node (lf 101715631349909) (lf 16644087928) (lf 101715631349909) (lf 101715631349909)) (lf 1414164371881812010) (lf 122060287959238) (lf 8892402629997261095088)) (node (node (lf 53330676293663) (lf 16107044881) (lf 53330676293663) (lf 53330676293663)) (lf 105015911309471) (lf 53332555817037) (lf 3227907))) (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (node (lf 11879686315) (lf 136352327729216) (lf 11879686315) (lf 11879686315)) (lf 128106595147973) (lf 141302345474265)) (node (node (lf 84672462880915) (lf 3473785) (lf 84672462880915) (lf 84672462880915)) (lf 105015777091751) (lf 8781650092566125297862) (lf 8389500973)) (node (node (lf 87421711769747) (lf 12482723847) (lf 87421711769747) (lf 87421711769747)) (lf 35738221977645) (lf 66526963769429) (lf 140754200363224)) (node (node (lf 1335331) (lf 119856968712216) (lf 1335331) (lf 1335331)) (lf 141300197744801) (lf 123709890977997) (lf 3244303))) (node (node (node (lf 900799099506311300) (lf 3178833) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468967) (lf 131955623329876) (lf 7449468967) (lf 7449468967)) (lf 58829979607107) (lf 16040927431)) (node (node (lf 117110136316053) (lf 3473791) (lf 117110136316053) (lf 117110136316053)) (lf 66524816023607) (lf 132506252353741) (lf 69826438324303)) (node (node (lf 85837127663781805736280084) (lf 16107044871) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021045) (lf 136903762043081) (lf 208915598770236)) (node (node (lf 3557138469) (lf 15704342568) (lf 3557138469) (lf 3557138469)) (lf 1450199766641705027) (lf 9298167940976811278492) (lf 3244315))) (node (node (node (lf 385041) (lf 3318163) (lf 385041) (lf 385041)) (node (lf 62126769446959) (lf 14630764634) (lf 62126769446959) (lf 62126769446959)) (lf 6241787981) (lf 66528037642313)) (node (node (lf 118208171532435) (lf 12483338298) (lf 118208171532435) (lf 118208171532435)) (lf 136901614297269) (lf 119311307415701) (lf 62129856716849)) (node (node (lf 6375596055) (lf 12482723857) (lf 6375596055) (lf 6375596055)) (lf 35738356244511) (lf 1794139) (lf 141304224751841)) (node (node (lf 26940786647049) (lf 138550545711156) (lf 26940786647049) (lf 26940786647049)) (lf 112713432342723) (lf 123710025195727) (lf 3162411)))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 837765199746654370) (lf 128655343566906) (lf 837765199746654370) (lf 837765199746654370)) (lf 14430101703) (lf 12986944728738600517664)) (node (node (lf 1187977) (lf 3285391) (lf 1187977) (lf 1187977)) (lf 1387141674136010772) (lf 7449731143) (lf 68727060930667)) (node (node (lf 6789122479188201341064) (lf 1089662) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1414164371814563866) (lf 122060220711062) (lf 1040505)) (node (node (lf 53330676293657) (lf 16912449553) (lf 53330676293657) (lf 53330676293657)) (lf 860289795624386718) (lf 68725718605909) (lf 3514795))) (node (node (node (lf 73735) (lf 3162439) (lf 73735) (lf 73735)) (node (lf 12685025453) (lf 117661166649416) (lf 12685025453) (lf 12685025453)) (lf 128107132035269) (lf 9445746397716005191888)) (node (node (lf 46731190509587) (lf 3219847) (lf 46731190509587) (lf 46731190509587)) (lf 104465954168998) (lf 53331750395977) (lf 139104396091565)) (node (node (lf 837756402579759250) (lf 13422362631) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311901) (lf 66526426865689) (lf 1153058409375531192)) (node (node (lf 1306066984232058915) (lf 136349643374616) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 141300197728417) (lf 139103053766869) (lf 3391763))) (node (node (node (lf 9887797121271134814212) (lf 3391829) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12819243183) (lf 119861129461846) (lf 12819243183) (lf 12819243183)) (lf 120410416439491) (lf 15973810374)) (node (node (lf 7822230218758660702340) (lf 1089543) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35737953542169) (lf 8855446076609906966672) (lf 132507192090831)) (node (node (lf 10805813397) (lf 16912449543) (lf 10805813397) (lf 10805813397)) (lf 139101174472877) (lf 136904298930389) (lf 17249050845)) (node (node (lf 98967590576260) (lf 1032232) (lf 98967590576260) (lf 98967590576260)) (lf 111063963566275) (lf 53332690034775) (lf 3178785))) (node (node (node (lf 9961593105864873607174) (lf 3473761) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 62126769446953) (lf 138553498501216) (lf 62126769446953) (lf 62126769446953)) (lf 7315628109) (lf 16712081641)) (node (node (lf 7895918115861830975622) (lf 13422862408) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288703129) (lf 120960776315028) (lf 13577312605488510795824)) (node (node (lf 10805829783) (lf 13422362641) (lf 10805829783) (lf 10805829783)) (lf 69823350956079) (lf 1558297154291458122) (lf 141304224555201)) (node (node (lf 89464347826474012186542088) (lf 109963377180726) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 7822338331541218279556) (lf 122610245099727) (lf 3522861)))) (node (node (node (node (lf 1597587) (lf 3162431) (lf 1597587) (lf 1597587)) (node (lf 3288703019) (lf 12483280954) (lf 3288703019) (lf 3288703019)) (lf 48933703852041) (lf 123710025212121)) (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (lf 103915996881045) (lf 14966989007) (lf 7315742797)) (node (node (lf 7969822190145161560200) (lf 10200743943) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738222026805) (lf 66526426882133) (lf 1040439)) (node (node (lf 123708011454623) (lf 10200875032) (lf 123708011454623) (lf 123708011454623)) (lf 11806208975238779568160) (lf 53332555767885) (lf 3178765))) (node (node (node (lf 1122439) (lf 3408201) (lf 1122439) (lf 1122439)) (node (lf 15906349229) (lf 131954818023496) (lf 15906349229) (lf 15906349229)) (lf 8560226109437932765320) (lf 9445746397715736690848)) (node (node (lf 46732801155093) (lf 3441021) (lf 46732801155093) (lf 46732801155093)) (lf 104465886920854) (lf 101553310987325458780586000) (lf 1135037413930401964)) (node (node (lf 1946378261) (lf 14362001415) (lf 1946378261) (lf 1946378261)) (lf 95509714830349899919622172) (lf 66526426767385) (lf 2072763)) (node (node (lf 93469629776035) (lf 12214255656) (lf 93469629776035) (lf 93469629776035)) (lf 9445602264933595545760) (lf 123709890928797) (lf 3211543))) (node (node (node (lf 1286277) (lf 3539285) (lf 1286277) (lf 1286277)) (node (lf 16040452267) (lf 136353804124246) (lf 16040452267) (lf 16040452267)) (lf 1053962173398221003) (lf 15973531814)) (node (node (lf 47830433718291) (lf 10201636888) (lf 47830433718291) (lf 47830433718291)) (lf 66524279119897) (lf 51132995510293) (lf 16040943823)) (node (node (lf 14832345237) (lf 10200743953) (lf 14832345237) (lf 14832345237)) (lf 7084401006900703232156) (lf 136903762026649) (lf 141304224522429)) (node (node (lf 10846928735012479320070) (lf 109963242962996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 46734412128323) (lf 69825498701911) (lf 3162407))) (node (node (node (lf 1302663) (lf 3375461) (lf 1302663) (lf 1302663)) (node (lf 132503030849709) (lf 138554169589866) (lf 132503030849709) (lf 132503030849709)) (lf 14027432133) (lf 136355549880520)) (node (node (lf 84628054252200188107210772) (lf 14630469637) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 864792845495992472) (lf 1761367) (lf 141303419363537)) (node (node (lf 12819095707) (lf 14362001425) (lf 12819095707) (lf 12819095707)) (lf 69823216705567) (lf 1558297154224209946) (lf 141303419248833)) (node (node (lf 32438747504683) (lf 123157516910646) (lf 32438747504683) (lf 32438747504683)) (lf 954875284611965060) (lf 1008928926708908190) (lf 3375413)))) (node (node (node (node (lf 73733) (lf 3440961) (lf 73733) (lf 73733)) (node (lf 7315267629) (lf 119859653066816) (lf 7315267629) (lf 7315267629)) (lf 99135754527527676485877768) (lf 123710025179345)) (node (node (lf 1234000593027235859) (lf 3252619) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 103366241058964) (lf 16040714443) (lf 7584194605)) (node (node (lf 50031738740763) (lf 12080021511) (lf 50031738740763) (lf 50031738740763)) (lf 33539064504365) (lf 53332287348761) (lf 141303956185305)) (node (node (lf 123708011454617) (lf 105563317338136) (lf 123708011454617) (lf 123708011454617)) (lf 106115691421857) (lf 68725987057693) (lf 3293453))) (node (node (node (lf 40134926082057) (lf 3539273) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719399) (lf 117661971955796) (lf 3288719399) (lf 3288719399)) (lf 1663051) (lf 195720318353444)) (node (node (lf 99516071190675) (lf 3359103) (lf 99516071190675) (lf 99516071190675)) (lf 31339772813337) (lf 123709085573325) (lf 62129856929871)) (node (node (lf 6241394717) (lf 15033171975) (lf 6241394717) (lf 6241394717)) (lf 106115557187741) (lf 119311441764505) (lf 138554170359994)) (node (node (lf 3557072931) (lf 14227767336) (lf 3557072931) (lf 3557072931)) (lf 1597507) (lf 139103053717661) (lf 3473689))) (node (node (node (lf 1679517) (lf 3440987) (lf 1679517) (lf 1679517)) (node (lf 8781505959783715651750) (lf 128657491050586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5167996997) (lf 7584161833)) (node (node (lf 100615985504407) (lf 12080685108) (lf 100615985504407) (lf 100615985504407)) (lf 66524279021593) (lf 1531274456545656852) (lf 62129856946257)) (node (node (lf 2214846487) (lf 12080021521) (lf 2214846487) (lf 2214846487)) (lf 9298023808193998979228) (lf 136903761928345) (lf 8523604031)) (node (node (lf 12282355879) (lf 123157382692916) (lf 12282355879) (lf 12282355879)) (lf 5167980613) (lf 69825364451415) (lf 3424553))) (node (node (node (lf 1695903) (lf 3506533) (lf 1695903) (lf 1695903)) (node (lf 1080961229026328720) (lf 16107159664) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15906480325) (lf 59930564976683)) (node (node (lf 101715094462613) (lf 15704563818) (lf 101715094462613) (lf 101715094462613)) (lf 34638710399019) (lf 122610110881991) (lf 141303419314385)) (node (node (lf 14966841503) (lf 15033171985) (lf 14966841503) (lf 14966841503)) (lf 106115691405471) (lf 14967070875) (lf 3162371)) (node (node (lf 10994520702001000833058) (lf 138550679928886) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12027664488512300269574) (lf 53332690051161) (lf 3506485))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292452b851314d9 0x149c28b8a50950f 0x28fc28e8a429513 0x26da28eca871512) (w 0x2a264f68a8785b6 0x142a545c0c709e1 0x1e2c45b4a8d81c6 0x29a548c745151f)) (q (w 0x1ba549c1190152 0x22bc3d24a958f4a 0x2a5e003806f0f06 0x141a54cc3e11465) (w 0xcac3a34a9b880e 0x1e5a54fc69b153b 0x2a86027877f115a 0x1dfc0034aa3800e))) (q (q (w 0x1e163c287988eff 0x1e963d28799809e 0x2a82552c1b9036d 0x136a550c007038e) (w 0x21f2553c789109e 0x2dc4ef4aa98f1a 0x9740414aab9352 0x220e4608882955b)) (q (w 0x1a543414aaf9162 0x2ace34686849563 0x20aa556c4a31559 0x7fa55ac841115a) (w 0x14f42844ab7847a 0x2aee1f086409573 0x1c9a55ec3230511 0x150c55fc66f0ee2)))) (q (q (q (w 0x2b0e17382b29583 0x142a562c34d0779 0x227c4194ac78a76 0x1ca2564c7a71067) (w 0x2b361788acb8ee6 0x1f8c41ec78f1079 0x2b462038ac6959f 0xa32569c2eb0e55)) (q (w 0x201256ac0230042 0x2b5446e47938f26 0x2b561758728900b 0x16243a44ad78ed2) (w 0x2b6e452889495b3 0x1ff256ec8c1117d 0x22d44274adf9552 0x1ffa571c83715c3))) (q (q (w 0xa3442a8ae590e6 0x21f444c885295cf 0x1caa575c4dd15d3 0x1da43954aed8ece) (w 0x2bc63c7885495df 0x2bce45a87f90519 0x200257ac34f00c5 0x14e428448018f22)) (q (w 0x2be62f8850e95ef 0x1ca257dc2e30561 0x14f43934afd85e2 0x2c0629e872a95ff) (w 0x1c9a581c53d0e59 0x2c1e2a18b058eea 0x143a584c8b51165 0x6cc1084b0b881a))))) (q (q (q (q (w 0x2c3e2cc84e0961b 0x1d22588c78d0fc1 0xb9c1584b13863a 0xe543c68820962b) (w 0xb8c1db47e18fc2 0x2b3c2104b17869a 0x1f1645687c49633 0x143258dc78b1145)) (q (w 0x19d43934b1d880e 0x1f0643987c0963f 0x1abc0314b219152 0x2c9645a88789647) (w 0x17942844b27906e 0x1fe645a87f89653 0x2072595c2f10e55 0xb9c3954b2d8ff2))) (q (q (w 0x2cc63378726965f 0x2cce3c4881d072d 0x20a59ac78b10d9 0x101c3274b3784b2) (w 0x190459287dc9673 0x2cf61bd82b09677 0x1fea59fca8f10a1 0x1ab45914b41951e)) (q (w 0x2d0e5758aba9647 0xe325a2cb410e91 0x21da5a3c17f04b2 0x22943ef4b4995ba) (w 0x1f963c887e48fbf 0x1cb25a5c8ab03de 0x2cd441c4b4d85ce 0x213c45a886a969f)))) (q (q (q (w 0x2d4e15c872a96a3 0x184a5aacb270841 0xcec14c4b57896a 0x940108b0e96b3) (w 0x2d6e13781f2961f 0x21625aec2f30e55 0x1ff41464859914a 0x1cb25afc87d0f1a)) (q (w 0x7441594b618a96 0x2d960e8865096c7 0x195a5b3cae11141 0x7741594b6987f2) (w 0x2db60e8865696d7 0x20ea5b7c6d30c9d 0x17ac317483b9132 0x2dce29f850a96e3))) (q (q (w 0xa6a5bac4050c9d 0x17445314b77869a 0x27225bcc7351506 0x29325bdca370cca) (w 0x3f25beca5b0a7a 0x23ba5bfc2d3007e 0x199451e4b818cca 0x26042a186369707)) (q (w 0x2e16048809512f2 0x26f25c3c6d50e15 0x2dee5bd865d0cbe 0x29425c4c47d07e9) (w 0x28ba5c5c5470ab2 0x2e365c58a330a86 0x193c32986d503c1 0x20a5c7c019081a)))))) (q (q (q (q (q (w 0x143c36a86d301d6 0x2e462068b8f0c9e 0x2dba1f7c47d07dd 0x16ec3194b6f881e) (w 0x76c3284b93833a 0xd4457a4b958daa 0xd6c02e835895eb 0xf2c23983f486b3)) (q (w 0x2106456884086b7 0x2dc0e282d30519 0x2e661b48762972f 0x2e5c5cdcadf0c7d) (w 0x110c5514b9d838a 0x15bc08d8121088e 0x2e7e0fc81fd0ae2 0x18f45d0cae909b1))) (q (q (w 0x2a46548887a9747 0x2dc1454ba58c7a 0x2ea61958748974f 0x1d125d5c71112f1) (w 0x1e043bf4bad8d2a 0x1e06575863c8eff 0x26525d7c3e10c79 0x2dc26d4bb18e1e)) (q (w 0x1e5e3cb804e9767 0x2ed616883170511 0xa2a5dbc0b709b9 0xdac1cd4bb98166) (w 0x86c1ce4bbb830e 0x1e940374bbd8442 0x1e0a5dfc18d0f4b 0x196c31e4783915e)))) (q (q (q (w 0x1c5c4ca4bc18d1a 0x2f1638c89789787 0x1ef25e1cbc312c9 0x1c544ca4adb95b6) (w 0x2f2634a8746978f 0x1ca25e5c0a90539 0x13725e6c66f0eca 0xf8c31e4bcf87c2)) (q (w 0xf442794bd18d2e 0x1dac3ac4bd38b06 0x2f5e2cc874497ab 0x18f25ecc7350bf5) (w 0x1c5c4b24bdb87be 0x2f7e25a86f297bb 0xa625f0c4b50dd1 0x2a3c43d4be385ce))) (q (q (w 0xfc16c80fc951f 0x1e444124be5831e 0x2096387898c8f23 0x13825f3c18f16ad) (w 0x1c544bc4be995d2 0x2fb60ee865297d7 0x184a5f7c1dd0cad 0x214426d4bf1830a)) (q (w 0x2eac4c6478b8f16 0x2d265a4863e9757 0x13625f9c5cf0c19 0x9bc3754bf587c2) (w 0x2dc14d896097ef 0x63c3074bf98152 0x2ff613781f097f7 0x2d6a5ffc1c50c81))))) (q (q (q (q (w 0x228a600c03f038a 0x15ec2fd48a3966a 0x29a59ac07500e2 0x226a082c10b020a) (w 0x1722085cbdf0f1e 0x15402885cb0bca 0x3a4066478f966a 0x300e02888d501c6)) (q (w 0x301607182e90229 0x2dc2968be90c89 0xbd44b08959038a 0x13625f4c3e105e2) (w 0x214c0f986f3082e 0x1e243c687dd1126 0xf84322887910fa 0x25845978bdc882f))) (q (q (w 0x25b41378417038a 0x2aea20bc2b917d2 0x1e360e2828915be 0x105c34687331309) (w 0x25c4337898912ba 0x1cac39386590ce6 0x185c30d8bb1131a 0x26543c789750b06)) (q (w 0x185e25a860c882f 0x2dc14648798a4a 0x2fa62948bfa90fb 0x10ea603c5470e59) (w 0x302620386730a8e 0x1ba605c095011e 0x213c5fa4ac99592 0x21e4606c86b0f12)))) (q (q (q (w 0x302c4124c0f8a4a 0x17344ba8c0f12e2 0x2cd420b89810b06 0x19945ce4417932a) (w 0x1a2c4ae895912c2 0x1c344b8854b05ce 0x19bc60587270e52 0x1c5c4c689650eca)) (q (w 0x265404a80930e1e 0x304e2a58b5c9823 0x25d420b8c111311 0x18fa20bc78f166a) (w 0xf44278478f838a 0x30560718b729823 0x3042085c10b10e1 0x16d42fb4c118152))) (q (q (w 0x105c03a80710b5e 0x30661768114982f 0x306e048808f01c6 0x307639682eb0ef9) (w 0x22cc60fc69b0e89 0x12d4306886b0f12 0x30864c889811312 0x1d24611cb0910d5)) (q (w 0xcac613c60f184b 0x25b44b0818f1853 0x1c9c396877305ce 0x26042998c210cde) (w 0x1f940f94c219322 0x2a7c0e288bd1857 0x25744c4826f007e 0xbac32c866f12da))))))) (q (q (q (q (q (q (w 0x1cac39389610572 0x2564610861b165e 0x14f460589711836 0x1c3c38b898d12ca) (w 0x265420b85cd0b06 0x45a20bcc171322 0x302c4b84c17818e 0x2624610c95d0cd6)) (q (w 0x23044484c2d8ee6 0x200414448bf917e 0x105c59a4c2f917a 0x1e244598744882f) (w 0x2cd619187488f13 0x30c614f81b90c7d 0x23c1798557182d 0x1a3431f4c338122))) (q (q (w 0x30de3fd828a986b 0x21c261cc68f0e89 0x228c38e487190e6 0x25e2451c18f0c1e) (w 0x263429e8c3b978e 0x14402a85c31762 0x1e9e3d3806e987b 0x24c04882f11589)) (q (w 0x2154572828a958b 0x2b965d8898c90ab 0x17f43138bc7170a 0x136261ec417187a) (w 0x1d9c31b4b6796ce 0x310644c8896987f 0xd72621c5370e39 0xb9c14c82af0622)))) (q (q (q (w 0x13c400d80cb03ba 0xf4420680e301d2 0x18fc31e89650372 0x14446a89150e2e) (w 0x22dc452887b00a6 0x2654283869b0e8a 0x1dc43ba8ab91312 0x26442c18bb1131a)) (q (w 0x14402a85c70c6e 0x105c04a8c3d0122 0x1b344c24c459876 0x24c34586950e0e) (w 0x30844bc4c47812a 0x2b943b88bc71312 0x1542e38637188a 0x25461e809100a2))) (q (q (w 0x146c30b4c21882e 0x31163a78c208c2f 0x21744428b9f0d09 0x12d43748893116a) (w 0x1a3435e867312e2 0x261432c8b311312 0x1cdc399872712d2 0x21446885830ba2)) (q (w 0x260461e897d1222 0x26546228c210b6a 0x30fc572408595ca 0x30f404285c30b92) (w 0x254048805100aa 0xf842704085882e 0x234639c89848b93 0x20e2488c53b1535))))) (q (q (q (q (w 0x107c45b8839914a 0x1a6c01f87451843 0x302c4b8895d096a 0x30f42998970987b) (w 0x1dcc61689891816 0x25641fc82eb0e56 0x2cca616c53d1836 0xda415788b30572)) (q (w 0x25a41c68b13063a 0x103400d81dd0e7a 0x1cc03888d5122a 0x26044b6818f12da) (w 0x264429e8c1b12b2 0x141c0748c2d132a 0x26042e5853d1572 0x105c02880550b06))) (q (q (w 0x25e45d8898d010a 0x229461b48b39322 0xb3c5d488d5916e 0xd7248ac32b016e) (w 0x2584173829b0e7a 0x26440298051122a 0x1dd4601895912da 0x2e144ba85091836)) (q (w 0x22cc2fe85a50a86 0x263404284170b06 0x2caa459c9791762 0x22cc5e149158ee6) (w 0x2cce3b98b309167 0x22ca3dec8a50f79 0x2f1c459c0850e6a 0x21ee452887a970b)))) (q (q (q (w 0x19743a28a8f0c7d 0x1ba43c488929787 0x214645288508f13 0x1d14601cb3f09b1) (w 0x30de34d83e1185b 0x190261ec26f0de5 0x2232622c4d915d2 0xb4279488d915a)) (q (w 0x154c5184c498052 0xf2c22a4c4b94c6 0x18f456f8288989b 0x22b43d14c4f838a) (w 0x31460bd850e8f47 0x3112629c53d09dd 0x151c58f4c5587c2 0x31662928bf498af))) (q (q (w 0x316e014802d09e1 0x31560e2852518a9 0x107259bc03b166d 0x107262ec63d164e) (w 0x318626c8c5f95c6 0x213e45a884f09b1 0x132a5d1c5251745 0xc74511447b88f6)) (q (w 0x1cf450b4c63941e 0xe0c06f82b098cb 0xa640aa80cc98cf 0x144c26c4c69853a) (w 0x31b60bf838c98d7 0x31be02f806106ad 0xeae1d583a1055d 0x31c62dc85bb00c5)))))) (q (q (q (q (q (w 0x16fe2df85bd00c5 0x1c1a639c3871559 0x31d620884950946 0x63c4e2803f1465) (w 0xe5263bc0f901ee 0x183a63cc26f06d2 0x21b42cf8749027a 0x1f41c44c7b916e)) (q (w 0x5fc55c43898716 0x17435a438b82f6 0x77415b46b580be 0x1c4438989f298fb) (w 0x27ac38c8a0898ff 0x27cc38a8a009903 0x321638c8a5a9907 0x2fda643cc830e2e))) (q (q (w 0x22b44174c898cbe 0x1ac403086b2905f 0x1ace58488928d63 0x32363758c8b8e8e) (w 0x323e3bb84c90e15 0x141a648c451079d 0x1a6c6464c938812 0x325e38b8a4c992b)) (q (w 0x291264cc5890e89 0x2a41454c9b8d1a 0x13c3c287f2993b 0x327e2c48c388f0b) (w 0xee23c1c783000d 0x322c3744ca1833a 0x325e64b89f09917 0x225e44b889910dd)))) (q (q (q (w 0x1d1a651c5891481 0x219c3cf4ca58d1e 0xccc3a4479f809e 0x1e8c0374ca78b3e) (w 0x32a620784a68f47 0x1aae35486ab00c5 0x27c2655c4c70c69 0x22d44424cad8e2e)) (q (w 0x1fee45287fa910b 0x32be20385410865 0x1c32444c8991111 0x158a658c7050932) (w 0x32ce31a862f033e 0xd7a65ac40f0cad 0xb3c1cb435f80c2 0xb41ad4cb7831e))) (q (q (w 0x32e66328a6686b7 0x732626c4731899 0xac0e541cd8056 0xfde01683f68397) (w 0xfd21f8c02d07e1 0x2440d243f5805a 0x73e01581ce834b 0x3c2069c02901a5)) (q (w 0xec0f040f18072 0x3be01c80ee83c3 0x2ab2076c03901d9 0x2440d14aad807a) (w 0x2ade10b8ab68347 0x10a022c0370089 0x2440d04043806e 0xa0e04982828343))))) (q (q (q (q (w 0x9f2140c0930501 0x24c13f427d8126 0x34601480d084ff 0x33a066c0290199) (w 0xa406540cf8052 0x133604a84cc8197 0x132a267c095099d 0x25426844cb812a)) (q (w 0x11e01b804689a3 0x10421f9c02d07e5 0xb45c44411807a 0xfbe01683ee9713) (w 0x11ea60dc54b1835 0x1da4562447b812a 0x32ee1788b58958b 0x12ea25cc08d0971))) (q (q (w 0x7c02044bb811a 0x10604684b6803f 0xffa1f2c02507c9 0xcc0eb43ff806a) (w 0x36e01880da83af 0x2ea05ec0210179 0x2240c940bb8042 0x64604481908327)) (q (w 0x9ca138c08b04e1 0x1dbc5c942738116 0x2e4e1748c66896f 0x31d2633c03d18e5) (w 0x4c5c74c73807a 0x2e460098b90971f 0x1e325e1c69b1785 0x1e1c003478d8cca)))) (q (q (q (w 0x1e1e3ce804e800f 0x13a3cdc79b009d 0x1ea4037404f8f42 0x1be3d5806e8f3b) (w 0x27a3d0c7ad013d 0x1f2c0a3409f8f5e 0x5ae3e6816a828f 0x8920d7c7d5035d)) (q (w 0x1fbc11247a98fda 0xf1e41483c6844b 0x21823d4c8990f51 0x21cc0a347ab90e6) (w 0x1eb641387c2828f 0x8923d7c827101d 0x230442d4225904e 0x1e8646087a08f87))) (q (q (w 0x21723e5c8b5100d 0x22d404f47cd916a 0x6be45281ae813f 0x1ed21e3c8a5078d) (w 0x22b43eb47b5915a 0x1f5e45687e68fab 0x1fa23f3c8ad102d 0x22bc42147e9915e)) (q (w 0x1e5644f87948fdb 0x1a3d8c89f0f61 0x223c3c34007913e 0x1e76447879c8f0f) (w 0x13a037c86700dd 0xe400d404f9032 0x1ee03d801a8073 0x6a3f7c8cd0035)))))))) (q (q (q (q (q (q (q (w 0xec00d4037806e 0xf601e801a8077 0x6a03bc0770035 0x244c00d407980f2) (w 0x203e49e801a900f 0x6a40bc9290035 0x246400d4819923a 0x20a6490801a904f)) (q (w 0x6a421c9310035 0x255400d485b928a 0x21864a6801a90bb 0x6a433c9410035) (w 0x249400d487392a2 0x2266496801a911f 0x6a44fc9350035 0x252400d48a59272))) (q (q (w 0x3e00780828037 0x20a008c0110105 0xbc00f40138026 0x9c022401f810e) (w 0x10e0138042808b 0x1fba023c027008d 0x9c01b4083803a 0x1fbe4698806806f)) (q (w 0x205a403c8f9101d 0x236c40c480f91ce 0x206646b8826902f 0x210a413c8df1051) (w 0x23fc42d482991de 0x216e487885c9087 0x219a42ec90710c1 0x242c439486191f6)))) (q (q (q (w 0x21ce471888e90cf 0x227a447c8eb1131 0x23d4452489991e2 0x6e481801a913f) (w 0x22960c782d90739 0x22b61b182c30729 0xb34457c1c50511 0x2306339872c916b)) (q (w 0xfc427548cd8aa6 0xa6c11981ca91cf 0x23fe06188f9853a 0x2742485c1c51579) (w 0x195a489c99905da 0x4ba48cc03d0076 0x2d043a3491d80be 0xc8c34d890b1243))) (q (q (w 0x195c2158676924b 0x5447f442b8ca2 0x201c2c4886091ff 0x24b607482b09253) (w 0x24c6278815709d5 0x266a49ac90b13a1 0x265a49cc2d90586 0x24e649c89b7058a)) (q (w 0x10d2023c08f008d 0x14cc51c493d87d2 0x26824a0ca6d135e 0x26a24a2ca330a6a) (w 0x25044a285310a6e 0x25160be80ee9283 0x252603d80770bf1 0x17ce2fa807f0be5))))) (q (q (q (q (w 0xae01580290539 0x142a2fac07d0bf1 0x12942fb817d0c8e 0xfc20f45f38be6) (w 0x1a54539494d896a 0x1c5c4f549518d36 0x31d634a863c92ab 0x18f465ec69514f1)) (q (w 0xda41b989ec997f 0x29a42c48a5e86e7 0x330e0c786109983 0x142a662c7171335) (w 0xf3a663c03d0072 0x193a664c4a1093a 0x76c32b4ccb8ce2 0x95c12d81b6999b))) (q (q (w 0x334633189ce999f 0x334e538858914cd 0x335616f803f03e5 0xa6a66bc69513f1) (w 0x1e9266cc0c90696 0x10ea259c4b3095a 0x29b266dc4970942 0x173c5334b7996f2)) (q (w 0x293a66eca7114b6 0x294266fc5d10bae 0x337466f8a5d0bbe 0x337618b88b48bbf) (w 0xb064da82c1136d 0xb0416582d513a1 0x337e428885e8583 0x33862cb83e309b1)))) (q (q (q (w 0x1ca2671c1d103e1 0x1a643d44ce585da 0x339e38a8a3e8f53 0x1c544ed4ce9949a) (w 0x33b617a872a99d7 0x4c0078011100d 0x224309497d92fa 0x19cc3934cef811a)) (q (w 0x33ce25a841e99e3 0x1e6a67ac73314f1 0x155c67647b18f62 0x33e60908aa299ef) (w 0x1caa67dc0d50561 0x33fe2ab8cfd85da 0xc6413481f90f51 0xbb44cf47a98386))) (q (q (w 0x1ca2680c72b05d6 0x1e141394d038cde 0xddc1ba87a48f0b 0x341e13286f09a0b) (w 0x2f7a684c4950995 0x128c2084d0b84de 0x1cc617a87309a1b 0x343e13782cd0729)) (q (w 0x136a688c4ab0f49 0x146c5164d138b0a 0x14545194d158a26 0x136268acd151486) (w 0x12d451a4d1796a2 0xbac4f74d1994e6 0x9bc4524d1b9432 0x7c40d481d69a3b)))))) (q (q (q (q (q (w 0x7041444d1f83e6 0x38c1584d21863e 0xe52692c2e91a47 0x5f42fb4d2784de) (w 0x24445688b39094a 0x34ae257860c9a53 0x6e45da4d2d8b0e 0x2a418b828a976b)) (q (w 0x34c607185089a5f 0x30441464d338a7e 0x34d659287f90c82 0x34de25a86bd0dd1) (w 0x265a69cc3c107fd 0x14a45d94d3b816e 0x12d4299860c9a7b 0x350643c89ac9a7f))) (q (q (w 0x34aa6a1c6651575 0x2b9c69e4d458b2e 0xb546904d47816e 0x166c2cb87989a93) (w 0x166e2a5872a8b2f 0x19126a5c6cd0c9d 0xfc2104d4d838a 0x1a1423186869a9f)) (q (w 0x4c007803a88c7 0x354e0b983b89aa3 0x2dc65b8b2d0515 0x166e17a859a9aab) (w 0x355e17a82eb1335 0x356651186bd1449 0x19126adc54719e1 0x306c4bc4d5d87c2)))) (q (q (q (w 0x21e260dc96512b2 0xf5c26c4d5f90d6 0x21c04581f287af 0x7742078d509ac3) (w 0x1524203850a9ac7 0x143c2f78d509acb 0x35926b3cd6303ba 0x215426d4d6981c6)) (q (w 0x28ac1b18a009ad7 0x355618b8d549adb 0xf5a107c1b5041d 0x1e9c00387970b2e) (w 0x10823d3c7a3152a 0xf845fa8b7f0c16 0x20ec05b8529007e 0x1ffc3e08af10ffa))) (q (q (w 0x27604e80da8c17 0x35be53586bd14d1 0xf5e3cb83d70f05 0x3f26b8c6711671) (w 0x1af44f14d73816a 0xf5c54a4d7593c2 0x2e414743d78f46 0x35e607181129aef)) (q (w 0x35ee29e85571349 0x1c326bec4ab0c25 0x2a3c3a34d7f84f6 0x34ae2ce8d2a9b03) (w 0x360e45d88710c1d 0x205a6c2c01110b9 0x1e1c4324d878022 0x144468045a38b46))))) (q (q (q (q (w 0x328e2cc8ca290cb 0x3c0098011104d 0x63c1cb4d0192c2 0x132a6c5c31d1b13) (w 0xda46c54d8d88e2 0x12ac1fe841e9b1f 0x36463628d0687fb 0xa325dcc3211771)) (q (w 0xfe420f4d938376 0xbc679892e9b2b 0x34e42104cf3806a 0x207269cc03f083e) (w 0x28c0654d978f96 0x7140f74d998296 0x353a6cdc02f0066 0x77c32b4d9d87a2))) (q (q (w 0x184c233860e9b3f 0x368e0bc80a69b43 0x353a6d2c03f0839 0x46c2b84da78cd6) (w 0x12c434886e89b53 0x185c09f86128d23 0x32da6d5c51b096a 0x36b61b48cb7862e)) (q (w 0x369a6d4c58b1b51 0x126c22a4da7896a 0xf242c0805f0e72 0x314c2758d990196) (w 0x109c1f84daf8a7a 0x12542674db18792 0x36d60c287a49b67 0x343a6dbc6131a5a)))) (q (q (q (w 0x36e61b48d0f862e 0xb4c5dc8d210f31 0x36ee3e188689773 0x30626dec5471535) (w 0x230260cc0e30a96 0x19cc59c4dbf8abe 0x35561678d549b83 0x1832259c08d0965)) (q (w 0x370e2c48b351846 0x2ae462980a11b5d 0x9ac35186ea9b5f 0x371e1698ba69b8b) (w 0x24926e4cb411669 0x37364e28dcb85a6 0x13ba6e7c7fb19b9 0x14ec2754dd18a7e))) (q (q (w 0x375605484f29ba7 0xfc26c4c3691b11 0x13ac6ebc3cb08e6 0xb640c7839a9bb3) (w 0x377661187449bb7 0x34ac3cb4ddf8c1a 0x1bca6f0c86d18f6 0x167c6da4de384d6)) (q (w 0x14cc69f8d2b0c26 0x14cc69c4db5896a 0x379616c8d8e9a73 0x2a6a6f3c66f0e59) (w 0xc5c6934a9b8a82 0xb541668a269bd3 0x37b6346863c9bd7 0x212a6bbc3211aed))))))) (q (q (q (q (q (q (w 0x9ca6f7c041009e 0x37c60f981ef047e 0x37ce04880950c6d 0x30160cf85451809) (w 0x18e26fac5b509dd 0x105e0488095082e 0xb447885b509e9 0x105c6f94df78052)) (q (w 0x37ce43d863e882f 0x1bc26fcc1c51ac1 0x35426fdc08d0116 0x21f26fec5ed0bd6) (w 0x71461a4dff85a6 0xf241f84c358cbe 0x13c42d98db09c03 0xb3c5d34e0398a6))) (q (q (w 0x48408d80ba974f 0x381e3d788bc9c0b 0x382645887c30add 0x2b4a705c69b0dd1) (w 0x1a6c3794e0d8eea 0x38463ba8cf69c1f 0x384e0d582190401 0x18e270ac0a10195)) (q (w 0xf446ea4e17898e 0x21c210896e9c33 0x153c5694e1b811a 0x2dc62618b709c3b) (w 0x45a70fc6cd0ca1 0x4c01c4e21833e 0x1fec1444e238022 0x2a52712c32b059e)))) (q (q (q (w 0xd43cc848d02d2 0x123617382ae82d3 0x389e19886a70e8d 0x2182550c1bf1541) (w 0x21864c08011001e 0x6821f2c45f07c9 0x22fc6444e2982e6 0x6241ce4e2b9732)) (q (w 0x2c944494e2d865e 0x18f4718cc891c5f 0x37ca719c65f0d7a 0x13c45264e35838a) (w 0x38e628c8bb29c6f 0x146405b885509b9 0x38ee28c8bb690ab 0x18a71ec5851a79))) (q (q (w 0x1ada1aac35306aa 0xa6a35bc05f00ba 0x39061798e3f818e 0x13ba721c1c70c7d) (w 0x5cc0d24e458a72 0x1c5447a4173821e 0xf8c1ed8aa29c8f 0x205c3c688ee9c93)) (q (w 0x3400580090cea 0x39365a8860e9c97 0x144c727c18f1766 0x10e46d9843c9ca3) (w 0x16e016802700b6 0x45c089816f0349 0x394e38b890e9b67 0x22b272ac3e10f01))))) (q (q (q (q (w 0x22dc3a348ad84de 0x2486490828a9caf 0x396631a871f0c61 0x35e601480271af1) (w 0x2a7445b8e35102d 0x23ac00d8e5b8d36 0x2c00487750ee2 0xa3272ec659001a)) (q (w 0x692305c1c50c16 0x1dd45954e5f81c2 0x2172731c5431cc3 0x1c4447a4e658e1e) (w 0x39a6387890e9ccf 0x2262735c6cd1ae1 0x242c185991892 0xa22736c00d0016))) (q (q (w 0x173c30b4e6f864e 0x1e1c40983349ce3 0x39ce1e18448866b 0x388273ac55d1c41) (w 0x1d12710c029004e 0x153c6fb4e778b42 0x3400580091132 0x23bc1f088549bef)) (q (w 0x15742ac88f51032 0x3400580090a86 0x388617a8e2090ab 0x13ca409c7871025) (w 0x39e601680290b5e 0x1e8a73dc09b0245 0x78432b4e7d8d8e 0x3a0635e8ab29cff)))) (q (q (q (w 0x1cba741c1c51a85 0x3882742c7730cea 0x7145e14e218aba 0x182e05b860a9d0f) (w 0x1722744c737101d 0x14f462d45c98a5a 0x3a363e088229d17 0x23ea2eac5d51af9)) (q (w 0x14a46b54e6d9cda 0xcac6b5c0b70b32 0x6a60d48aa29d1f 0x1422748c16f01e1) (w 0x1e643db4e938a8a 0x3a562cc8b348f6f 0x1bc274bc21b0729 0x136a74cc26f096a))) (q (q (w 0x1d945984e9b8b1e 0x3a7e2c787489d3b 0x12ea471ce5311c5 0x2c2440e44898912) (w 0xe54750c7471ca7 0x9bc1958c8c9d47 0x3bc2a181a29d4b 0x37dc47d4ea78206)) (q (w 0x3e407d80b7031e 0x63c05b80f69d53 0x15642a988fb11e2 0x1444754803f1052) (w 0x3aa6006800b0012 0x3aae07185451651 0x3ab617480e31679 0x195c757c2ad0a1d)))))) (q (q (q (q (q (w 0x3ace3b487289d63 0x3ad61f0859909b1 0x227c75bc54b1af1 0x3400580090e2a) (w 0x241c15c8eb991c6 0x236a75dc90f1cd2 0x209c75d881905a6 0x3400580090056)) (q (w 0x3adc4714ebb8572 0x3af6734885c9d6f 0x35e64718d791ccd 0x35e66bc853f1ccd) (w 0x2c245e487391085 0x3400580091142 0x198c46d4ebf8656 0x2ea2760cebb0e3a))) (q (q (w 0x209c4758ebf1252 0x2c240058009001a 0x174448749299142 0x312440385830c1e) (w 0x21c449488671cf2 0x23ac0c78ec11152 0xac6bc88fb1032 0x2174004800d0016)) (q (w 0x24a600680090016 0x240058e6710b9 0x14e42784c49801a 0xa44948c491af3) (w 0x3a2c7234929805a 0x24a64948c49921e 0x227c75b8e8f1031 0x23c44758ebb0e2a)))) (q (q (q (w 0x3401588271252 0x3a22733c00b0012 0x3dc3de881f1b5a 0x34005800901aa) (w 0x3afe0c780b71d76 0x340058d551d11 0x3afc15883610012 0x399c4338eb91032)) (q (w 0x238c49488f111d6 0x24006802b104e 0x396a733c90f0016 0x396e006800b0012) (w 0x196472d8e4b1205 0xac413832b0e5e 0x21540058009001a 0x3401588270656))) (q (q (w 0x399c47d800b0012 0x3aec475892911e2 0x396c32f881690ab 0x23ac42a87710036) (w 0x24006802b104e 0x215673388fb0016 0x19bc00d8c0111b5 0xf8426e88531622)) (q (w 0x196440c88ef016e 0x1cac394855d0ab2 0x23ec42a88670ece 0x2401588271cce) (w 0x23ac75d800d0016 0x2475e892911e2 0x3da42ac00d0016 0x130c38140f7831e))))) (q (q (q (q (w 0x2d8e06a8b629253 0x3a9a725c3d50c81 0x2439783bb02de 0x3a0c46d405780ae) (w 0x238c3ba8e1d11e2 0x24005802b104e 0xf8405b8aeb001a 0x1dd440c8e1d11e2)) (q (w 0x209c47788e31c42 0x2c004800d0056 0x201c39a886691e3 0x13642c285991c43) (w 0x205c741887f15e2 0x34015882707c2 0x396e47d800b0012 0x23c472d8c491131))) (q (q (w 0x2154006800b0012 0x2c75e48f191de 0x23c6478800d0012 0x23c47348673120d) (w 0x31247598e649893 0x2c0048867121e 0x391a624c855001a 0x39947428e478a8e)) (q (w 0x2154006800b0012 0x391c02d4e5b91e2 0x77c13f80570eea 0x203c1bd8b3d055e) (w 0xac3398827124a 0x396c00d870f120e 0x340058009102e 0x215475d88e300b2)))) (q (q (q (w 0x15e4878c4911e2 0x209e19980b30521 0x2156414853b18b5 0xa7a478c0eb056d) (w 0x31046444907862a 0x22dc5d4490f914e 0x2ea471288b69893 0xa42c184f29c4b)) (q (w 0x71c1484e47805a 0x151c21c4e5b864e 0x19cc0168027080e 0x2d9635d8b649ccb) (w 0x9bc32f86f103d6 0x219a733c1c51d76 0x132447d8e8f1d3a 0x10f42548e671206))) (q (q (w 0x224c3ee802d004e 0xf84414867315e6 0xbec00680090016 0xe4402b828501e6) (w 0x2dc75d88db038a 0x39b42c28e2095e7 0x2ecc579855911f6 0x2c00483e11052)) (q (w 0xa1407982fb001a 0x3a0a579c39100ae 0x1372575c3e115d6 0x71457380b715e6) (w 0x236e05b8ebb11b6 0x2284579c7f9172d 0x205c3318bb38e3a 0x236c44782eb10ba))))))))) (q (q (q (q (q (q (q (q (w 0x238c006800b0012 0x3af246dc0571d76 0x15c471888f05d6 0x3886006800b0012) (w 0x1c1c639842918b5 0x352c32881df04fa 0x3417d8e8b0cde 0x210c36688e300b2)) (q (w 0x1a2c34d86951206 0x166006800b0012 0x38d2421c65b0e39 0x154c62d49038cbe) (w 0x2440b8e351702 0x227a639c00d0016 0x1c74388866110aa 0x2c6c639885590ba))) (q (q (w 0x3aec006800b0012 0x15c142839100b2 0x31cc45b8a9c98e7 0xe44142805700b2) (w 0xa1417d805680b3 0x3ba639c0f30722 0x391c3074e6782ea 0x23d447d818f0b9e)) (q (w 0x21b46398e8b1bee 0x1644338e79100e 0x236c44c80f31c42 0x201e004800d0016) (w 0x2cc1ef823f0f49 0x2ffc1fe81ef03e6 0x2e0406c803f16fe 0x3a742a98ea911de)))) (q (q (q (w 0x23d446988cf003a 0x2440b81c51d16 0x760c7800d0016 0x20a42a9867300b5) (w 0x7400d865f1802 0x22646fb881711f6 0x2154004800d0016 0x1ef43ef88391636)) (q (w 0x164433880710f6 0x22640798ebb1c42 0x24006800b11b6 0x71c75d8e6e803b) (w 0x1c7202dc7fb003a 0xbac42e88170cc6 0x2458d805b111e 0x3aec471800d0016))) (q (q (w 0x389c433405b80ae 0x1fe46a4880f0e6e 0x205c331871d1142 0x2c00482eb10ba) (w 0x238c02b8ebb001a 0x23ec13488a4900f 0x2c0048df7102e 0xc9c4338c73001a)) (q (w 0x22dc40388eb00b2 0x226400e805b103e 0x34005800911b6 0xcb43a3401d81e6) (w 0x122420e40598d4e 0x212402dc03f1a9e 0x241738ebc900f 0x7446f800d0016))))) (q (q (q (q (w 0x3af200ec05711c6 0x15c00e88d705da 0x238c006800b0012 0x15e2888c5a803b) (w 0x226240bcdc91579 0x24006800b00ae 0x399444f4057803a 0x206429685191052)) (q (w 0x34005800905da 0x215602b801d11c6 0x1cac3b38e5d10cd 0x3400580090e5a) (w 0x215600e851110aa 0x235c44f82ed1d6d 0x2c00485290a26 0x23ea467c8e3001a))) (q (q (w 0x15c00e88cf10aa 0x1434312843490ab 0x227c0718111080e 0x145c41488d711f6) (w 0x2174295852f0a4e 0x2c004805710aa 0xb40148027001a 0x9e00e851111c6)) (q (w 0x237a014c7751c39 0x2262015c0270056 0x217440c852f18b6 0x237c01582e705ca) (w 0x2400e8511004e 0x26471800d0016 0x3a12005c0eb0561 0x2dc575400d8ab2)))) (q (q (q (w 0x9e2ac8cf0803b 0x19d4015c5590e4d 0x15e0df828c805b 0x2a8a21ac1c50519) (w 0x10da312c1c3037a 0x2a8242ac4c90ce2 0x1832467c3e307b6 0x72c14f48d38bae)) (q (w 0x236e0e5829891af 0xa6a46fc1530345 0xe8e1a683a3029e 0x4ba471c14f0765) (w 0x11fc1f848eb829a 0x18e004806291df 0x2c8a47ac00915e9 0x2463448fb8012))) (q (q (w 0x1aae00486aa9543 0x16fa551c00918e1 0x2448c45bf8012 0xf6004803c9233) (w 0xea57ac009198d 0x2403d403b8012 0xe6004803880f7 0x252203bc00900ed)) (q (w 0x2403c49498012 0x2c6e0048d6680f3 0x358a591c0091aa1 0x247114b818012) (w 0x30060048dfc97ff 0x1e92004c00906a9 0x3c40c435584da 0x20664ac80110026)))))) (q (q (q (q (q (w 0x2db262dcb5109b5 0x8c3224b6d8d76 0x1ddc31c4c69804a 0x5f40764c718992) (w 0x21ca639c91115a2 0x2594008800f0026 0x12ac09e87a4998f 0x4f6695860d0c1e)) (q (w 0xde61bc87e70f2d 0x30023f3c6a517b5 0x193c28386530daa 0x9dc5c34bdb8032) (w 0x5f430d85eb198e 0x16dc568891100c6 0x32bc5ed847d1712 0x19c420385410992))) (q (q (w 0x1b546b84b8792ca 0x24440be85eb198e 0x9343834d4995a2 0x129a6a8c6d50caa) (w 0x14326b1c6d30bd6 0x331c2f6863102de 0xd6c23f8d511ac6 0x2e1c5ed8d4907ea)) (q (w 0x25942038541195e 0x4ba5c3c4c90ce2 0x160439e816d0292 0x32be29e84ea97b7) (w 0x1b6a5d7c68d175d 0x352612e838f00fe 0x18a6a8c2f30085 0xd140314d67846e)))) (q (q (q (w 0x5546b34dc98686 0x13726b3c29d0532 0x5c0664df790a2 0xfbe0ab83ef1bfb) (w 0x1a0a70ec7910729 0x2e6c66e4e218d1a 0x27aa5cdc665038a 0xb8c14d4e23863a)) (q (w 0x92c58682989c8f 0x53c18983b30e76 0xb8c02e8e470296 0x31c277424b86f6) (w 0x391e2a18416961b 0xf843748e2f0c79 0x19745d74e5d896a 0x39962cc8c38975f))) (q (q (w 0x1d12734ce53072d 0x1a3c6164e6d8b1e 0x2e9634d8ba4985b 0x1d1225cc8490971) (w 0x1a5431f4e6f8d4a 0x183a744c87b1cf3 0x2845504e8b830a 0x16a40424ea7853a)) (q (w 0x26342a18bd89d53 0x105c03880751762 0x2540488ea90c6a 0x3aa43b38ae49d53) (w 0x3ade19683949d53 0x30da75cc31d0e8d 0x262460589710a5a 0x3aa44c88e470ee2))))) (q (q (q (q (w 0x18c42f2897d0b1e 0x22cc5d8898d0a86 0x1cc038807512f2 0x3aa44c880950122) (w 0xb645ad48b392b2 0x3aee3358e47807e 0x257275ec0b70521 0x2f1c4594ebf85b2)) (q (w 0x99e13383549167 0x306a1aac2ed0e59 0x22cc0798717178e 0x22ce4ca8825132a) (w 0xf762d083dd09b1 0x22cc4ba85a50109 0x153c29c8baa810b 0x105e4598975082e))) (q (q (w 0x2b925d5c015025d 0x3b0620b896d0eea 0x25744c2868f1c65 0x3aa44c88ec10e76) (w 0xf4420b87711312 0x1c3c4c68085195e 0x265461d88b312ea 0x1f643f48e129877)) (q (w 0x91c35e8d1f060e 0x2b740f881f30ec6 0x207440d87df0f96 0x19ac1378395103e) (w 0x306c4ae8ebf007e 0x3aa44c8831d0546 0x18c42e687711312 0x25445989750a9e)))) (q (q (q (w 0x26541b48091010a 0x30ec4b48ec1082e 0x2b944ca8bdd178e 0x257471988d0848f) (w 0xf4434d877512da 0x17ec0478673087a 0x26543b889891816 0x1d40388ea91322)) (q (w 0x18c420b8bb1131a 0x25412389710a9a 0x22cc4ba8091010a 0x23e6058978810b) (w 0x72a04ac69f0f2d 0x16245d642478362 0x1cec39e898512fa 0x2604039807100ea))) (q (q (w 0x6e414c4417810a 0x1a545e4863f062a 0x26243378c46887b 0x12344b045fb8d36) (w 0x1c44b4838d1b5a 0x2144c0839100e6 0x1cdc20b89908fb3 0x22ce1678e8e882f)) (q (w 0x25d43ee853d1a69 0x7440e2860b03de 0x1d458a82b71a02 0x2144c0807300e2) (w 0xc5446d48d1807e 0x362415581dd12c2 0x105c4b487d91b5a 0x1eec3de8b09103e))))))) (q (q (q (q (q (q (w 0x14c46880d501f6 0x257401f82d9031e 0x25e460589710a66 0x26045ee82a31836) (w 0x1eec07e4053810a 0x14f469a80a90fb3 0x714305897518a6 0x2144c08533007e)) (q (w 0x2cbc6f3877c91a3 0xb9c042853d0e6e 0x2fe44288e9a91b7 0xc4445b899112fa) (w 0x1d420b87370e7a 0x236c4ba807300e2 0xe34468896105ce 0x25c416c853300a6))) (q (q (w 0x306c605818f12ba 0x1c544c68b8512f2 0xe4403980710e1e 0x2f7415180851302) (w 0xc46331895c80a7 0x302c4ae866512e1 0x14c5f58311131a 0xc462ed8d7c80a7)) (q (w 0x105e23784690c29 0x234610f82230739 0x2f7a46dc5571bcd 0x31040f98d4f0c76) (w 0x21b443787df1072 0x63c13784b50c26 0x2586332803f05b2 0x182c4b88c0b1789)))) (q (q (q (w 0xbac17a896512b2 0x259604289810572 0x1c543c682d31835 0x19cc1c789710546) (w 0xef475983150682 0x262432f89650776 0x2b1468080930122 0x257403a807300e2)) (q (w 0x246029896d0ed2 0x19944b88bc7011d 0x244337872912ca 0x1da45628d0112ba) (w 0x25b4039807100ea 0x31644c0408f80a6 0x302c5f54091810a 0x214404889710127))) (q (q (w 0x17ec2cc8745116e 0x2144c0808f1322 0x24600b80ca811f 0x32a1a0c01711cd) (w 0x2faa473ccf71656 0x259604789750a7a 0x19145ef81e501f1 0x2c943d6889501aa)) (q (w 0x20dc41f88390a16 0xf441f88d4f081a 0x25e46298caf0152 0x14cc4ae803f0e2a) (w 0x25d44b28c3312b2 0x17ec02a8b85011e 0x260425a87691322 0x1dcc4c4865d010a))))) (q (q (q (q (w 0x24c4b8805312da 0x353415e8b5e810b 0x3cc60d895d038a 0x32bc05480cb07a2) (w 0xd04028897918a6 0x1c46808055170a 0x197438a807500e6 0x2144c889890bf6)) (q (w 0x13bc47387690ee6 0x14402a89650682 0x25d45c2805312da 0x20940498971011e) (w 0x14e29a884280a3 0x2a402ac3150535 0x1e1c3d980bc80e3 0xf842cc8ba480e7))) (q (q (w 0x216592864080eb 0x23e00a81b11541 0x24e1958e351cad 0x72a19cc8130671) (w 0xaf462741b38366 0x17ee3328e548683 0xc7475c8e531159 0x14602889949027)) (q (w 0x32ba412c7730e61 0x3f2421c8391b3a 0x1d1a4acc0a90f82 0xcac617495d8646) (w 0x2486191892092cb 0x32a4b4c66b1a6d 0xb94159496d802a 0xb640f9497181c6)))) (q (q (q (w 0x16243064975807e 0x61c5df49798ba2 0x260615d828892fb 0x1f7c07d8b6303dd) (w 0x166463549858f7a 0x263638a8a589313 0x2d9c38e4991950a 0x2b162938599132b)) (q (w 0x2cda572c0111645 0x3040534b2380a2 0x2d8e0be82b6966f 0x3c00980111231) (w 0x2947334b8580a2 0x2dd65ba8b849763 0x440078013111d 0x94c107488f80a2))) (q (q (w 0x2760b1809c841f 0x37d20b1c3c307c9 0x19b466a43e58a72 0xff628d83fc977f) (w 0x17525e2c5251a89 0xb7445145d58a36 0x233e01188ce9147 0x182a011c0230c49)) (q (w 0x197403a460b8cca 0x189632e8e5c80eb 0x17062e0805f0b89 0x228a2e2c6991c85) (w 0x1a3471948a38a6a 0x182e169860a978f 0x2b925eecca30e89 0x3ac2844ae580a2)))))) (q (q (q (q (q (w 0x2fe612d8ae497d7 0xfd2605c17b1559 0x306e21c843b08ee 0x44009800f10cd) (w 0x2cb46f4486780a2 0xb3c07b4c2f99ba 0x14a472740f7816e 0x30ee07085089867)) (q (w 0x311e2498471099d 0x328c521858f14b9 0x1440078bfe989f 0xb141b18d8a9947) (w 0x34de052812e99ab 0x28426a2c0b71241 0x1742e54d7d8d36 0x24d649a89b68b97))) (q (q (w 0x2fca6cec1c51371 0xbac1574bf38a26 0x12845914de983be 0xc9430381469c27) (w 0x112409080af1b52 0x1fa43f68783156e 0x12b411e84b3152a 0x1bac1ed81ab0432)) (q (w 0x2e945e8863f0dd2 0x22dc43d88bb0d2a 0x2ac445887c31882 0x2eb445c88891566) (w 0x77c32840af8b32 0x6ae2a18506828f 0x317a10cc65d1749 0x1c5c4e8423d807e)))) (q (q (q (w 0x89e113827c8c0f 0x30da3f6c4cd0c5d 0x124c6c64c5f8a2a 0x38ce59f87449b1b) (w 0x131c55188f50eb1 0x144382870304f6 0x393e30e83b89c87 0x15d42b781651cf5)) (q (w 0xcb4136839482cb 0x15d60a781a084db 0x358e20784c31ac5 0x3ba69bc1751a6d) (w 0x3a415b4e5d802e 0x126c1e684529ccf 0x3c009880e9cf7 0x23e2407c0510022))) (q (q (w 0x5456182e70142 0x16cc2db80629d1f 0x15341f84ea980a2 0x3b275fc4ef09e6) (w 0x3b0e2848ec18142 0xacc3298c0b0ca1 0x4c6c34c0b80a2 0x157c0214d8780a2)) (q (w 0x14433984370866 0x3b1e2cc8bac9d8b 0x3b266c78e531d71 0x3b2e11b82350541) (w 0x37220acc15906b9 0x1dc462b4dc980a2 0x18dc23c84cc9d9b 0x12945f744798c66))))) (q (q (q (q (w 0x4c6c24ecf8942 0x1c4c0eb4d8580a2 0x3b4639a8a6683af 0x13c2769c1511c7d) (w 0x16b4031453f8a7e 0x2a122d8c0510b62 0x101432a4ed58e2a 0x1e6a76bc6710da6)) (q (w 0xa34320814108da 0x144031446d8512 0x2ab60288aac80c7 0x10a022c0510089) (w 0x14447a404380a2 0x23ee02888fa91eb 0x1aaa5c8c0511721 0x14455146ab80a2))) (q (q (w 0x319e0288c669547 0x4a2dfc0510b7d 0x144007401380a2 0x460288010801f) (w 0x2e0258dc0511635 0x1445ff4b8180a2 0x30060288c0097ff 0x359a004c0510011)) (q (w 0x1446a84d6780a2 0x35461108e9680a3 0x1e9274bc37b055d 0xcf40314ed98886) (w 0x1bfc319433d867e 0x1bfe1058010867f 0x3b6e18e869b0e8d 0x34363288d0d0ca5)))) (q (q (q (w 0x2b6276ec26f1bb5 0x19cc7594edf9612 0x3b8e0ef82ae9dc3 0x3b965ef86b31d71) (w 0x3b9e61a8adf1215 0x16141f08d1717e5 0x18e4714862e9dd3 0x3bae29e85069c53)) (q (w 0xa22776c77318ad 0x18a777c395165a 0xd240314ef1818a 0xba459e4ef38696) (w 0x39f63648e7c9deb 0x348c16d837b1455 0x3bde15c8a5b139e 0x5ca77cc1cb0541))) (q (q (w 0x29c02385450256 0x2fc6b4850b0a1e 0x77c5c0837b01c6 0x25c41728d23070e) (w 0xf442c289948257 0x1514664866d14e2 0x142c2878a3d0a22 0x2934095885b1ad2)) (q (w 0x3bdc4e78a6716e6 0xe1c5918b1b1702 0x25c407181df03ba 0x1c3c3888a5b1a46) (w 0x116c011412b85ca 0x36a409083f70c82 0x214c3e18aa90ae2 0xf442c284d9109a)))))))) (q (q (q (q (q (q (q (w 0x2c8c58d8cc914ce 0x17340bf866d14e2 0x293451e85110a8a 0x2dcc6b4850b0a1e) (w 0x254c4c983bf081a 0x77c3888a5b01c6 0x4ca0b9c70f139e 0x2c6c1c681998332)) (q (w 0x29c0238177021e 0x5cc01d80bf1ad2 0x25c407181df03ba 0x1c4452d8a171a46) (w 0x4ae09582e50e1e 0xa724cacae11a25 0x8b413f4d138372 0x2c2402a87489def))) (q (q (w 0x19440ef8b7480ab 0xfc5a5871c96eb 0x1eb445e4b4b85be 0x1c7459080f89df7) (w 0x3262590c2df007e 0x1740e54efd9612 0x3c065508eff819a 0x17c0a784cd0c61)) (q (w 0x107424484209e07 0x362c76f881c8913 0x2e042874edf863a 0x4444f4f0583be) (w 0x68244fc013001e 0x3c01e4f0782a2 0x3232784c40d081e 0x387445e4f0b84de)))) (q (q (q (w 0x1dec29c8a4c9c3b 0x1c2c383874d07c2 0x98413784a914fe 0x20ec0f8841f083a) (w 0x1c6c62188a71622 0x19b42888a2b05be 0x8c413e474d807e 0x28f2786c70b0e06)) (q (w 0x101c325864d0e9a 0x142428781d107f2 0x273c0758afb056e 0x14ec77f8ea68e9b) (w 0x26cc0548b21147a 0x23e428880d5139e 0x2e0432785070cb2 0xaac0ef81dd01d2))) (q (q (w 0x3bfe4d9874d1e0a 0x13c4787c3e11499 0x20ec788c41d07a2 0x1c7459088a70152) (w 0xfc29b865905be 0xfe42818407147a 0xadc32b865101aa 0x1c4452d89cf1dfe)) (q (w 0x3bfe387812b1366 0x3c4e36986d51945 0xf3c78ac3d11781 0x1ec36b849f14f2) (w 0x2c941578bf903ba 0x29fc334871d1142 0x26cc4e782df1e26 0x1b6436b8ca29e2f))))) (q (q (q (q (w 0x3c643468a789e33 0xb8c515826f0dd6 0x1c744538c411e2e 0x3c4c2888a7f0cd2) (w 0xb7c287850701d2 0x3c5e35d89b3139e 0x28ac58881b916b5 0xb8c4538a7f199e)) (q (w 0x310c7898ca310b6 0x399c157866d007e 0x101c3268a3d056e 0x3bfc78b840f081a) (w 0xb7c3888a5b0e9a 0x1c3c09589b3139e 0x2544487871c8e9b 0x3c4c78c8a2b14fe))) (q (q (w 0xabc32b82e30d76 0x243e5428cd1139e 0x2d6e1568f130cad 0x143a77fc1dd10b5) (w 0x447844f1796b6 0xe0465182b29e37 0x3c761c18b2305c6 0x2a9278fc70f139d)) (q (w 0x1a34559863f03ea 0x195c35d8f1914f2 0x221459281dd0566 0x3c86074850e954b) (w 0x10ac218849f079d 0x1ec2878507055a 0x14bc38e88a1154a 0x1c6c33b8911149a)))) (q (q (q (w 0x26cc16f8f1d1e42 0x29fc78f86690256 0x1d3417183831e2e 0x10ae387871114b6) (w 0xb8c2158eaf1815 0x1c443878a5b0e9a 0x3abe64489ce8857 0x29e4552868d1126)) (q (w 0xaa45ad8f1914fe 0x10ac515874d02f6 0x195c35d8bed0cb2 0x296c287870f03ba) (w 0x3c52552c70f0e22 0x127c45083cf164a 0x19646518a790e3a 0x194c53f825d1e32))) (q (q (w 0xab45ad85110cae 0x216c287850702f6 0x10ac51582dd154a 0x296c09589b31e42) (w 0x10ae3a6870f0e22 0x98c0b381410f49 0x3f4307839704d2 0x376c255858301f6)) (q (w 0x30c53884f3031e 0x254c4c9890d0a72 0x1b425d4141807e 0x13c3da884b01b6) (w 0x36e13782690f2e 0x7c44ba82210351 0x36e01f80db072a 0x3c3a0d4c1891ae5)))))) (q (q (q (q (q (w 0x107c1e884650282 0x1f044388791083a 0x229c45488ab1076 0x273c336803f0e3a) (w 0xd8442d80e90a12 0x28f429b840d07f2 0x3c7451582dd080e 0x1c4452d842b081e)) (q (w 0x1c3c09589b30e9a 0x354413481f28283 0x1dfc1e980bc8443 0x2b46bc8a4c8977) (w 0x1e5c3c387b30976 0x6240c78a710442 0x3ec05483d108ca 0xfc590841d083e))) (q (q (w 0x264c4868a5b050a 0x229c41d8b1112a6 0x22ac3c888a90f82 0x12ee16e85370e3a) (w 0x13cc38485bf0ef5 0x18fc526868b15ee 0x72414a867707c2 0x93c12a81b70372)) (q (w 0x1c6c55680110ca2 0x296c2038a3d081e 0x1ed61e8870f0e22 0x1bc57b84ab14e1) (w 0x75c1f087db149a 0x6e45a581f3047e 0x254c4c9871114b6 0x2c4401f81a70e1e)))) (q (q (q (w 0x1be29b871d114e 0xc1c04e81390f6d 0x1bc0db81f5061e 0x1ed40ad8387142e) (w 0x35423284a90566 0x12ec20e841f0442 0x1f2c588883b0f22 0x228445388ab164a)) (q (w 0x264c48687130e3a 0xb7429b83f906c2 0x7740d38f1d1456 0x103c0a089cf007e) (w 0x28f409589b30e9a 0x1c4452d842b080e 0x28f44e7866d0e1e 0x1c4452d842b080e))) (q (q (w 0x101c51e406f8e1e 0x27632c866d17da 0x12940bf825d0021 0x1a34718863e8283) (w 0x29e451581b903af 0x328c78c82e3199e 0x50463e82af02fa 0x19c435d84a514fe)) (q (w 0x1bc2038bed0cae 0x1c4452d809d03ba 0x3c4c33b42dd8e1e 0x195c0a08c7d02fa) (w 0x38da215c1dd17da 0x12ae3208abb07a2 0x12ac43f883d1e21 0x9540db81b9052a))))) (q (q (q (q (w 0xadc159817f0022 0xfe420784ff0a0a 0x28f429b803f0856 0x1c6c4e7809d05ba) (w 0x1c4452d812b1366 0x27638781dd00de 0xb76007801310b5 0x10ae0bf84a504ba)) (q (w 0x3f46d0814300e5 0x15940c788a309a6 0x264c486871b14e2 0x22a443887c10a22) (w 0x1ce51e89b31886 0x274255c42b0cad 0x332225dc70f00de 0x23fc47c885b09ce))) (q (q (w 0x15c23a6c6710aca 0x161442d84db1526 0x2b442188a4d1992 0x228457087cd0cee) (w 0x1c6c32c874d0e3a 0x14d44e782df0b9a 0x1c4452d85eb14e2 0x142c327870f1366)) (q (w 0x299c153809d0856 0x2c8c15681df1636 0x296c037817f0976 0x12ee387812b0e22) (w 0x16145c285f114cd 0x2b442188a4d1992 0x1ce04c80728e9b 0x7c407e80fb0436)))) (q (q (q (w 0x1d3451e803f1696 0x229c4548b110f82 0x196432488a30e3a 0x14440e882df0b9a) (w 0x86e4d98a71031e 0x3f407d8bbd00e5 0x22a445587c10f22 0x19b401f8c431696)) (q (w 0x63c28882df147a 0x228a039c9b314e2 0x29343a6c58519a2 0x17c4533807315a2) (w 0x86c32784a50026 0x77c5158c0114e2 0xadc2858afb03a2 0x173409589b3050a))) (q (q (w 0x27425d89cf00de 0x86e387871114b6 0x29fc2c28b6700a5 0x299c6b883d1149a) (w 0x17bc2528cc9127a 0x1c3c3888a5b092e 0x1cd448747b58a6a 0x1ed400985f703be)) (q (w 0xb7c0218a710a6a 0x4ac4d984bb139e 0x296c10d850102fa 0x1ede03787110e1e) (w 0x38841e8843f079d 0x224c43d88851782 0x29e43468c89112a 0x3c4c78c8a2b14fe))))))) (q (q (q (q (q (q (w 0xabc32b82e30d76 0x1edc2f5801303be 0x1c4452d84bb139e 0x1bc10d817d0e1e) (w 0x1f540c487968f6f 0x1bac68f80fb0d26 0x310458887c10d22 0x9bc62188a71152)) (q (w 0x3c645158a7f14f2 0x195c17186bb1e26 0x243411d81df055e 0x14dc06a82df1326) (w 0x1a464e7803f0cda 0x26cc29b80a91641 0x195c15588f90cda 0x28f43488ca3094a))) (q (q (w 0x86c06a817d0f6e 0x1bc09589b30e26 0x1c3c04e84bb139e 0x17bc3a68a668437) (w 0x393426d46918b9a 0x29c53380a90b0a 0x1a4400781790be2 0x63c0398ad1149a)) (q (w 0x30042888a2b14e2 0x142c57d81d103be 0x86c42d80e91cce 0x26cc14284bb139e) (w 0x27403785cd0256 0x1ce387871114b6 0x310c05389591151 0x2e04538818f02f2)))) (q (q (q (w 0x2bec0ef8c011456 0x103427f8af5056e 0x28f401f866d0a6e 0x14144e782df080e) (w 0x135c2768a4c8437 0x107407e83d10152 0x229c454883b0f82 0x63c4518c430b06)) (q (w 0x7f422544bb8a6e 0x121c3cb88410efe 0xc3c2bb81350786 0x4ce23281190266) (w 0x29340c483d301b5 0x2a40618b2101fa 0x8842328133014e 0x1f043c8841d083e))) (q (q (w 0x1f2c3e68b111076 0x228445388a91156 0x243438987111886 0x14dc04b89531326) (w 0x285c16f803f0cda 0x29c42f2870f14ce 0x3c2451583850976 0x86c1b0817f1e3a)) (q (w 0x273c336803f05be 0x10342038af5147a 0xfe420784ff0a0a 0x1bc2e6809d00e6) (w 0x1c4409589b314b6 0x93c384406f8e1e 0x2760b98efe80e7 0xf440e28b3b03dd))))) (q (q (q (q (w 0x4ae3468b9c81b7 0x244429d84971279 0xacc074885a8267 0x2d6c2078ca282e7) (w 0xacc15780eb0702 0x35a40238c048313 0x18e42f584cc8437 0x17c0ab850908cb)) (q (w 0x38c6b48545033e 0x399a25dc0cf01a2 0x3c8226bc1df0702 0xe0c0078f090bd6) (w 0x55426b827f0772 0x86c069805d029e 0x32e2069c4bb002a 0x1fe474d8dc70646))) (q (q (w 0x19a438e88a115c2 0x26cc4e782d70a5e 0x2a452689e90436 0x1bc069876f150a) (w 0x1c3c53f871114b6 0x9fe206865681a7 0x6440af815d013d 0xf4c3cb87d10efe)) (q (w 0x34845e286130b2e 0x21c426d84dd1b26 0x22844548ae10ff2 0x17344e782d50e3a) (w 0x264c03789e9121a 0x3cc293839112a6 0x296c0718ef5142e 0x216a04fc70f0e22)))) (q (q (q (w 0x143c0afc40d16d6 0x28f433384b5013e 0x38c6b482e9026a 0x296c03780cf01a2) (w 0x2a43878a4d0e22 0xa2c0a288ce813f 0x33e26d84dd051a 0x1c744508ae10ff2)) (q (w 0x25c4e782d50cd2 0x34c5388527013e 0x264c03789e90152 0x1c3c5268a7f12a6) (w 0x254c4c980ce813f 0x43c58d8198819f 0x3bd45c9804702e6 0x5c00a8d6905d2))) (q (q (w 0x34607484d7014e 0x26cc069c52f1765 0x273c16a866901a2 0x1bc4f4871114b6) (w 0xb5406940d18e1e 0x34e037870f13d2 0xacc691809d142d 0x34c4d982e91dea)) (q (w 0x1c4452d89cf0cd2 0x19a4069409d8e1e 0x27407189b3139e 0x344387871114b6) (w 0x1c3c53f8a4d013e 0x2dcc174815e813b 0x2ab45c2409f81c6 0x1072068c3830702)))))) (q (q (q (q (q (w 0x140c01f8b211822 0x34415b89cf01aa 0x199c38e88a71076 0x216c51e81dd0a6e) (w 0xfe4207840d080e 0x27c4d982d714fe 0x27a43888a5b013a 0x19da068c06f0e1e)) (q (w 0x11746f740d38e36 0x14c37484870166 0x229c4498e21051a 0x2aa459288831002) (w 0x1a3410a88771102 0x34c20981cf186a 0x29fc4c9890d0372 0x273c32c89e905ae))) (q (q (w 0x20cc3cd40538e1e 0x118c69c821f021f 0x310441d86f10d0a 0x229c25a80b3110a) (w 0x1c745388b211142 0x24442888539147a 0x7d424284a50a0e 0x14c66781b717fe)) (q (w 0x24343888a5b139e 0x27a416b8a7f1326 0x29e435d865901aa 0x2fb438786571e32) (w 0x27404f89b303ba 0x296c07580d100de 0x115a029c70f0e22 0xf3c62384710bca)))) (q (q (q (w 0x14ec1f48133127a 0x3c6402180d31222 0x3ac04f86530cae 0x12c41ff841e81a7) (w 0x1e0c41d87971062 0x229c0dd81c10efe 0xfc5a580b30156 0x28f429b8b211886)) (q (w 0x10c24281330cd2 0x7440ef8ae5139e 0x14c42d83bf01a6 0x264c48680d501d6) (w 0x26cc16b8a7f12a6 0x1c4452d809d013e 0x344037870f13d2 0x12ac0d3877e80a7))) (q (q (w 0x87405582b70f2e 0xa241468bbf03a2 0x62c23581c51696 0x107c309860d0782) (w 0x2c4441d88711a9e 0x229c45484b50ff2 0x310c01f8a711142 0x14e42e689cf0cce)) (q (w 0x142c2878a3d0a22 0x2434068805315a2 0xb5c53f89531326 0x296c04e809f1366) (w 0x1bc38789e90e22 0x7146ea828c80a7 0x108430683d10b06 0x12d43fc883b10e2))))) (q (q (q (w 0x29c445088a71152 0x144429c8c43007e 0x2dcc28585cd1366 0x2b4451e86671e42) (w 0x29fc3888a5b01d2 0x1c3c4f489cf05aa 0x7145a5409f80de 0xadc29b81d101a3)) (q (w 0x3c245c983831366 0x28f44e78667013e 0x5407484d715a2 0x296c53f809d00a6) (w 0x1bc38789e90e22 0x26cc29b80d080a7 0x7440ef8b811726 0x28f4336806f13d2))) (w 0x1c3c3888a5b080e 0xe0c1c08f1a813b 0x9f881e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696116740),(4,139101912670389),(5,968378385838825631),(6,9187564039926101582008),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,3247009803076939096089),(15,145140366901257),(17,188186834760201105790816354310),(19,140754200305865),(20,1121520016569147575),(21,1153058409375604937),(22,1153058409979584713),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,12396644407632502292552),(33,1245321),(34,13423018121),(35,1638537),(39,15089778950057228369924),(40,136901614280841),(41,131954348843129),(42,15385413319320937668700),(43,1387139475112747028),(44,208915598417965),(45,457394001761455872600189615078820624539673),(49,13691617436),(55,12282404985),(56,101167216959509),(57,77380144857966262831538351),(58,563012082338537545),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,106663500726277),(66,229255154270244),(71,7822248249101296885912),(72,878300893853974677),(73,4612172464366111072297),(74,117269973957713831009583108),(78,7342673436681006161961),(79,968383334245195959),(87,170159961037239700674133249156756889714692),(93,10182981046451145187346),(94,10182981059645553156114),(101,810733705035423890),(102,954848893111279762),(103,6896781874390178066045953391099922),(109,59543433791018537383673864),(118,819742003801809042),(119,963857191877664914),(120,963870386419851410),(123,693275741697948407379888644118),(130,977382834300985491),(133,106691873031597623897301040),(135,12064512921968861904900),(149,34156102475766142077313049),(153,64987622049617355482882184),(158,263409090149580398795993841135296989075763166640652292),(160,131406606360739),(163,130857454461103),(172,9298154414233064259756),(177,1459212463790161989),(178,856739739850376759401481732117),(180,1927017100693637863179502787624964),(181,125731753507048062728749078),(196,8892299023563110146214),(200,10625612834976808796184),(201,10625756950164884652056),(208,864779649745649816),(209,1008894837821505688),(210,1008911880453079196),(212,693273021504083733080027897864),(213,1121520017173307590),(215,1896038535417593891),(217,11544125605),(229,11544076450),(230,12080947362),(231,12081004709),(235,34156213169751829382504484),(240,100067236438178),(263,102266125508775),(268,563012082002894916),(269,1013428126611857561),(272,6491103965106261146749767719919624),(274,130870204740245898366631972),(275,105564995961003),(286,844306542110895086072894922777),(291,11544092837),(293,7121289991998452179101),(307,18776927656597554358921924727409786884),(310,96718677764131257546375213),(312,11216124826914795126824),(313,11216124835161333678124),(318,105564995961004),(319,130856313708710),(320,131954281685166),(321,131954281685164),(352,100067638714425),(366,927837191622869118),(392,106390158035979637269012512),(410,1541621604640814286542195166150660),(412,2515206976177037316018260806860804),(414,112163139592379),(415,596757527166580597898155270304),(416,32644834358640083005251625),(426,1121523865061089433),(428,1135012671898730676),(429,14228742341),(431,9298082356639026282652),(441,864791192536604731),(444,103456474645866994616657315363458203648004),(452,105565935583414),(453,1121514519010992287),(465,9334921801040624099485),(469,1157531219791372454),(483,1896056129751384131),(491,254426609642326730393683722865885989214686525366779908),(494,12544348968460132917321),(498,1139534415213011092),(503,8154415753665008828565),(504,112163609419970),(505,116561655931074),(506,116561924366530),(507,116561924391109),(510,99135754568063921825587208),(511,1468220762757849154),(520,963883583378350274),(523,12986998773583127879712),(533,1076482919307165822),(538,1387139475112796180),(542,114861087773932098425806952),(562,42540164200562607744228500713282011296),(566,539066426095831015169745885093370662092804),(572,633897843965326329546490314912),(573,1067476271016558792),(580,55834228730646468823265333871926345736),(582,1121500773102297254),(601,2292152470062705267505270049783812),(603,9335065933273479258269),(604,14462751801482010001480),(613,1008921229322191048),(614,1080978823360118984),(615,1080987069898670284),(616,1080987069898653896),(654,1117015867253227609),(671,968391031027605652),(698,864779649745617045),(717,1153058408234492057),(721,1947341606001797778061369811271684),(728,121510733455532),(735,139103053717676),(736,1135030266232520916),(738,1603340298195738669),(740,12544200348022356516884),(741,9298167940976408625325),(746,12986944724889437282336),(751,123159933796447),(761,8818593129106612371672),(762,1008928926440472751),(765,3984893083422615216148),(771,100067638763572),(773,3579051196403711025177),(779,106389641527148872808980553),(786,4169459615997507575881),(853,132507057873052),(856,138554573168874),(857,3121521),(858,131957302050973),(859,138554371817629),(895,1058459173606678686),(920,9445854489604351598745),(959,14351864145614343290884),(960,3984965142666726113300),(961,14499438098204019703812),(962,2271818061839579567226941136306180),(963,14794631044877875544068),(964,37783101322573159686963280),(965,1896066026564132884),(966,3136275288292529184809),(967,1603340847951552553),(968,3547457),(969,3383611),(970,3252489),(971,14315015698961427202052),(972,14499483139698522718212),(973,14610163604140780027908),(974,14794640053176776130566),(975,14942204997467551956996),(976,1860000941231734803),(977,14351918195407746891782),(978,1582216129875072045039775274549252),(979,254427066361588396300845661517396213053130167845699588),(980,15680214383551335211049),(981,3514715),(982,3547417),(983,3547451),(984,10219838514597906743300),(986,303567764648319801838609966916322437038105),(990,3449113),(992,3514649),(993,3383643),(994,3186971),(997,3416379),(998,3416411),(1003,3186987),(1004,125731532119097580047204360),(1007,3449129),(1008,10957658747848140193840),(1010,3547433),(1011,1603350193800585289),(1012,3219755),(1014,5192891137763953309664745130393800),(1015,106663500726289),(1020,3416373),(1021,3449141),(1024,3547445),(1026,169336870731781),(1027,533617251951746088415985527143536703905817),(1031,927843789497942074),(1033,37783101313542317912023081),(1035,4612100382032457539620),(1036,927837191354384408),(1042,9187564043775398912153),(1043,93091900048575592447320089),(1044,900826588974825544),(1047,3187015),(1052,3449161),(1053,3481929),(1054,3514697),(1056,3187019),(1057,573076882578891669378264390303538512994329),(1063,1878051628054650948),(1064,3449173),(1066,8892344063958369992840),(1068,3449175),(1069,106663500726398),(1070,1116999371088609400),(1072,8265069193209423577184),(1074,9445854462657792835608),(1075,1135020367473262716),(1080,3514721),(1081,873798394140835894),(1084,106389641527148872808964169),(1085,3449189),(1086,11363577186163292930073),(1089,3383659),(1090,3416427),(1092,3481963),(1094,3187055),(1095,927847088032825408),(1099,3023201),(1100,954869784503271508),(1103,963883581633183830),(1106,96717644530287597978984473),(1110,96718234826097957422948393),(1111,1387141674337476649),(1113,4612122914324849532953),(1114,1387144423384981545),(1119,3137905),(1120,136903694819512),(1126,136903493492920),(1128,11806407135271382786080),(1129,106390158035981836896362576),(1130,1715904447135522836),(1131,846776247292018836),(1133,1121528812662096025),(1135,1008927823371681944),(1137,58337681405931764137042069),(1139,633900563716338524090975559826),(1141,851282594758877330),(1143,130305551278274),(1144,968378385771577503),(1146,139101912703165),(1148,101167217787028),(1149,139104396091548),(1151,117110337872019),(1153,1896077572778139689),(1155,99516809379901),(1157,11363757331797856657449),(1160,122060220833993),(1161,9187311813598091051032),(1162,1121528812863496373),(1164,130854904152210),(1166,923340188796805266),(1168,4612172439626495467540),(1170,4612194957624632320041),(1172,77380144857966264442429647),(1174,968378385838825619),(1176,118761551593629),(1178,93094003535885933092470838),(1180,100065759207481),(1184,1117015866313211993),(1186,1004420374849577106),(1188,8265145765399547363474),(1190,6652910155882276769684387900235801),(1192,131957099831405),(1194,102266796236858),(1198,1711436585125765173),(1200,279803768798005839645829832729),(1202,14056981969857986076708),(1204,911162256478263255050549272617),(1206,810737553594581141),(1208,968374537346662553),(1210,732891938021772498227228344345),(1212,106390158162085375443140688),(1214,16118471665027722502496899308154044420),(1216,11363487116369903132708),(1218,573066081850701901132260924682485511692296),(1220,12544348973408069525572),(1222,138552827437180),(1224,16913186940),(1226,15385021456671306326036),(1347,819721656997453878),(1348,864791192133902390),(1349,972894630655205529),(1350,972895730301067417),(1351,3121509),(1352,196271215050844),(1353,82473237307413),(1354,14462598659850004201478),(1355,1582191371073917402547305542893572),(1356,1008916274136916037),(1357,123709958054089),(1358,1711436585125814325),(1359,1711436585461358645),(1360,7822248249101095469202),(1361,139103322218668),(1363,1878051628054650900),(1364,3481957),(1365,8264952076524132671509),(1366,131404995747998),(1367,3121515),(1368,1630371791967707210),(1369,1630365194897940522),(1370,2711877),(1371,1342104578082299938),(1372,1121518367436087446),(1373,1603338647653392420),(1374,11363757331797856657444),(1375,136905372737752),(1376,136905372737751),(1377,1121496924677259414),(1378,37783396443450692686348344),(1379,968391031363518614),(1380,12064521930267762491398),(1381,1121528813937238200),(1382,1121528813937238197),(1383,2695465),(1384,118211795820694),(1385,1153058408301600951),(1386,1153058409375342775),(1387,1139547610493231287),(1388,1711436584387829820),(1389,3023129),(1390,3383679),(1391,2924853),(1392,3416405),(1393,2793801),(1394,113261375971486),(1395,1535758262815981588),(1396,2924885),(1397,3247009803076939096084),(1398,1139547610023657656),(1399,1139547609419489464),(1400,3514709),(1401,1878047777414783001),(1402,972895730032459922),(1404,986406529182982294),(1405,869299193969549462),(1406,1153058409375342773),(1407,1153058409375523029),(1408,1153058408234655928),(1409,1121523864994226360),(1410,1121523865665339585),(1411,1121523865665331393),(1412,3416445),(1413,122060220686486),(1414,990910679572979865),(1415,12544348973408136634373),(1416,3481897),(1417,1711436584052072507),(1418,1121500773102297238),(1419,77380587377136758183862432),(1420,89766579425514300381888520),(1421,66196621548107042951250070),(1422,999917878962102422),(1423,1153058409979510985),(1424,299612924825327749171475824660),(1425,113262516822174),(1426,3416421),(1427,2924873),(1428,1013430327178879126),(1429,1153058408301600949),(1430,2629941),(1431,1153058408301519029),(1432,140754200436952),(1433,136905372664001),(1434,1711436584052023349),(1435,959351393294139539),(1436,130857454723273),(1438,869297544769233046),(1439,3121493),(1440,3121461),(1441,31435318319783436488048660),(1442,169882935853116),(1443,1004408282839204007),(1444,210563725328420),(1445,299612924825327749172348354585),(1446,1121523865061089461),(1447,2892105),(1448,2892117),(1449,140754200231993),(1450,107900466719733738002481160),(1451,106389641527148872540430368),(1452,869297544769216676),(1454,1153058408301502617),(1455,1607815856853909524),(1456,1121523864993988761),(1457,1004407182790541471),(1458,15570165799),(1460,15973269575),(1462,13288464423),(1463,132506722164943),(1464,77380144799410672119767247),(1465,968391031161823382),(1466,1071984268153381022),(1467,1139516820946329748),(1468,1139547060199948383),(1469,16107765865),(1470,1121515612683288660),(1471,693273021061307823869334331412),(1472,7932996268637946175646),(1473,109959619354665),(1474,130855709556894),(1475,8892344071655152599094),(1476,121510263562434),(1477,1121515617716535382),(1478,1121515610670022728),(1479,1085495067975114934),(1480,1085495068445040835),(1481,106115154305177),(1482,132506721837219),(1483,1387155418031398937),(1484,14093884489946221781051),(1485,3984825518432148955177),(1486,3984965141015310966809),(1487,57491281268285738268900803298793144324),(1488,1607835650412421188),(1489,32644834489262066398470212),(1490,563012082808356932),(1491,11363577191111565156377),(1492,1711436584052072501),(1493,837759151493054619),(1494,208915598762076),(1495,1603343596932210761),(1496,117658147291287),(1497,299612924825381800615220682777),(1498,11363937509868415967285),(1499,12544182333623511719961),(1500,7971749568271073798052581579292676),(1501,96717644530285399425548319),(1505,563012082002894884),(1507,4685981960308554997801),(1508,208915598762044),(1509,101167217803285),(1510,139104932995256),(1511,1531272257522442260),(1512,1603340298196000845),(1513,117107921231941),(1514,9335137998564702781628),(1515,1711436585126076501),(1516,1139533315634217118),(1517,8191345281055142977682),(1518,14020507397294648033377),(1519,111225344855152483302449200),(1520,111225344864161882050404425),(1521,1121499673590669476),(1522,693275741697894364183554891796),(1523,871543943390403563851205845017),(1524,106389051217826615239647257),(1525,999917878961954975),(1526,127556637876387),(1527,130855172759715),(1528,106389051217824415880568857),(1529,106389051208818866363474000),(1530,1531274456747122761),(1531,111225344864161882050142249),(1532,131405465313438),(1533,106389051217826615440973849),(1534,732894659248564768110910160904),(1535,927837191354376338),(1536,8302039254095380144290),(1537,1715922041469313092),(1538,8302003213204337139848),(1539,1121523864994128056),(1540,1121514518675529864),(1541,1044940129259937958),(1542,1589821251902939209),(1543,4169401061505434820681),(1544,118761550553109),(1545,1153058408234393753),(1546,968391031162069145),(1547,65289853400927223680278664),(1548,9187446923243293974664),(1549,70125667485961969869537416),(1550,636377351706880723112464941239),(1551,208915598811228),(1552,115154021637421513050734600),(1553,3121505),(1554,194072191664188),(1555,37782510954696409776357408),(1556,309514329740872988888255602720),(1557,130870057148278909912252424),(1558,37783101309053563638030404),(1559,34154552760098472675680297),(1560,13134928556726881714280),(1561,29319919527918514207105049),(1562,1603343596931948585),(1563,4612194975768721924169),(1564,1711436585461702748),(1565,999917878961758361),(1566,111225344855152482161532969),(1567,76473745582605979103133856),(1568,3481969),(1569,13872496536163998695449),(1570,3837337146881521254436),(1571,131956429430987),(1572,1891580569146892341),(1573,8043757814362546061384),(1574,128656686538949),(1575,1008926177526521949),(1576,999917328065355935),(1577,1121517267924459668),(1578,31435650392708558057021481),(1579,1153058409979502793),(1580,1531277205794627657),(1581,1589821251902939156),(1582,32644834448719223384997896),(1583,4612194975768654815305),(1584,257519336712220036728116248584),(1585,8633941019887496151101),(1586,14697873466),(1587,1076469725167837367),(1588,195720318353413),(1589,12544222869869724082244),(1590,1004408282839204014),(1591,923343489412317364),(1592,72846082657525255842046112),(1593,7933059328928870760594),(1594,1603350194002133060),(1595,5679629346609605469521580566691860),(1596,792320012706673068035182886953),(1597,15495828025202067570717),(1598,104465886896278),(1599,14362787961),(1600,117660227911738),(1601,14362787894),(1602,14362329143),(1603,1753270),(1604,13577312605488510672937),(1605,37783101322573159686864956),(1606,37783101322573159686701104),(1607,72846562326919315621159088),(1608,1058459725174702275),(1609,999917878962151619),(1610,4612194985665400111152),(1611,14228570196),(1612,1711436585126076507),(1613,1053958868621434964),(1614,1387190602873372725),(1615,14020088508102268952667),(1616,77379554359468630784475293),(1617,113261375897751),(1618,1711436585461702716),(1619,1711436584387518493),(1620,8781650096414483144906),(1621,77380144799411771899748512),(1622,116560447397972),(1623,1121517267924459716),(1624,9445818463007429746864),(1625,42540326459839134726127979785744875713),(1626,130856313807014),(1627,96717644530288698228908057),(1628,8456454202),(1629,1121502422638174372),(1630,128651317190765),(1631,13135135692071627456580),(1632,8634085152667758051421),(1633,106389051217826614904102937),(1634,100065759715352),(1635,927841590474686518),(1636,122609439637699),(1637,132507124703430),(1638,130855172694179),(1639,131403384914083),(1640,8456708201),(1641,1008926171755159645),(1642,96718677692073663307112473),(1643,1053942376752324662),(1644,959372835851509917),(1645,8560293671679284551816),(1646,1387144423317872681),(1647,2842965),(1648,1531277205526192205),(1649,89466672332408328712167432),(1650,1153058409375260825),(1651,117661972291668),(1652,14363033684),(1653,117659824807988),(1654,1153058408301600921),(1655,1585320401457315857),(1656,140754200232137),(1657,99139296414993015154343943),(1658,16979574890),(1659,1153058408100274329),(1660,123875410563966681466545386598760192196612),(1661,104465954168855),(1662,1153058408301519001),(1663,1153058408100192409),(1664,927840490963058740),(1665,140754200436920),(1666,21103076649220553042591711637287256068),(1667,111225344864159681416126505),(1668,1008921229187940551),(1669,911158025053409143213663985705),(1670,1044952774717489318),(1671,96718234826099056934559785),(1672,132043018340425329124535490640242781765636),(1673,101167217672229),(1674,1008922878186037335),(1675,1589821251902939204),(1676,8855491107651666583633),(1677,9187379370342488735798),(1678,96718234970215894344867865),(1680,11363460092572981370921),(1681,968378385838825625),(1682,968380035508920473),(1683,96718234826099057001693225),(1684,8560298176378960519369),(1685,106390084249006641569701961),(1686,106389051217826065685258313),(1687,11363865421487649783861),(1688,999917878961954969),(1689,999917329071923353),(1690,126038486647588832982507556),(1691,102265051635863),(1692,54504960150233189029299359746003116057),(1693,684593876161593365),(1694,12544222869869589602329),(1695,106389641527148872808865817),(1696,7140002437647005208856540536709144),(1697,1603328201487360036),(1698,37782916742515490650759193),(1699,29319845709401078253256729),(1700,8855513644347206090934),(1701,132506923630790),(1702,13134568226420125245481),(1703,812120101089506725772176728089),(1705,77379480572492335946268831),(1706,29319587364915352709799961),(1707,1121502422502916120),(1708,8855491103255029473344),(1709,140754200223945),(1710,13134568226421266260004),(1711,125732454640982939604262985),(1712,10920940896786378424337),(1713,1085491219684516042),(1714,118210990121110),(1715,1067465274222354596),(1716,118210990366873),(1717,37782510914146418796437529),(1718,864791192469495867),(1719,8855491120847215517792),(1720,132507124818121),(1722,8855491096657959706676),(1723,11363577187812560371741),(1725,1121515618521759768),(1726,1080966173539803194),(1727,77380144848956864553558189),(1728,196271215050812),(1729,14056855885013754511392),(1730,9150512897751291936888),(1731,927837191354335272),(1732,792320012116377257676477235225),(1733,792319407653467451461401509913),(1734,123159329726664),(1735,792320013149539043741067051033),(1736,111225861386504544165683241),(1738,99139259480963673854910472),(1739,2629947),(1740,98966449619093),(1741,10920940896787183771655),(1742,102258474131493),(1743,130855172759727),(1744,12986944728738331992096),(1745,1004390138145570963),(1746,812120101089475198925517692953),(1747,812122821504678280811610710041),(1748,12765583799854018551837),(1749,106389641527148872473321501),(1750,96718751479049958145302553),(1751,5050869703185709365504841402974360),(1752,128106796474565),(1753,554662426678488025538321612936),(1754,32154429971678521008880133346533593942607945318404),(1755,2157826314143824837549357088167646152077864753058023522308),(1756,96718751551107552183230505),(1757,2892123),(1758,136904097587401),(1759,136902688047257),(1760,136905171329225),(1761,309514329740868485289634914357),(1762,111225787599531549472956457),(1764,112162871140533),(1765,4612194957624430895129),(1766,67704458093397199582306329),(1767,1896051181210738729),(1768,990910129816936596),(1769,990910129817329860),(1770,120960574849045),(1771,13624737989),(1772,990910679573160136),(1773,96717644530288697490612249),(1774,194072191795292),(1775,37782916796577930048897104),(1776,69792339663148629916429328440216387588),(1777,111225344855152482161369129),(1778,792320013149539043741066928153),(1779,136905372663992),(1780,1121502422839517359),(1781,1116998264529788969),(1782,1603343596932366404),(1784,50516667710399487297460785818942865416),(1785,231454446256164),(1786,1139534415280119956),(1787,1896063827339411476),(1788,10920940896787183771665),(1789,1657386792662138897),(1790,954870333856481429),(1791,11363577184513220182041),(1792,112163609436357),(1793,616564567795119657949796556948),(1794,83419239239165634297397269),(1795,3121467),(1796,1715923141249425482),(1797,13577366650333441097808),(1798,1121520016770474167),(1799,13577366650333038247984),(1800,1121520016569147545),(1801,1004412131129745566),(1802,810733705035440277),(1803,77380144799410672119685280),(1804,120960573808661),(1805,12101964889459450740753),(1806,14056711752231344865328),(1807,132506923630758),(1808,1630365194897940554),(1809,6863008519275973943350),(1810,4612100385330790957081),(1811,208915598319661),(1812,633893310309008307953239031960),(1813,314470926191660839755829436457),(1814,96718677547953526690521113),(1815,3023205),(1816,13171484235866900537385),(1817,187475122028636),(1818,1896074823730634793),(1820,12544200349122673680409),(1821,12544177830023884349465),(1822,12544222869319833788441),(1823,959370087072440473),(1824,1121513417821560985),(1825,633901773564607956040913002689),(1826,1013430876867567764),(1827,732894659248600801855731433497),(1828,1724175665335251888982071854546948),(1829,1603338646848036900),(1831,633893310419711282147162030256),(1832,240188780772717486579781115929),(1833,3121473),(1834,3984965142666726154260),(1835,230905831325756),(1836,75264229467180991491211424),(1837,11363487114170745593876),(1838,963877533245440151),(1839,67707778863150578502148247),(1840,1121520016770474165),(1841,1121520016703365301),(1842,14020088508102268952661),(1843,968378385771577491),(1844,14056711752231344865312),(1845,132506923491529),(1846,1711436585126027349),(1847,208915598639181),(1848,106389641527147773230243913),(1849,12175256455500821782597),(1850,75263934175139728844816520),(1851,1711436585125978189),(1852,1603350194002133028),(1853,119860459299015),(1854,117572721930475793989894150),(1855,1071965575180566690),(1856,1630372891680661546),(1857,1603328201487458345),(1858,9187564034978299257016),(1859,4612194975767715029033),(1860,1896084169781215268),(1861,106389051217826615440695321),(1862,2629913),(1863,1121496924677259411),(1864,963870386621178002),(1865,1013431976378704022),(1866,14020088499304699224117),(1867,869297544769233062),(1868,911158025127196119508502192169),(1869,12544348970109601751060),(1870,139104932995288),(1871,1711436583985127484),(1872,176480005750844),(1873,37782916652445147639250992),(1874,309519166034519324153791029289),(1875,7822248249101095469207),(1876,123709890928812),(1877,1013430327111508121),(1878,968380035307593881),(1879,13577371153933068501057),(1880,8781650096413811925175),(1881,1139547610493231288),(1882,12544348973408136634441),(1883,96718677547956825762431021),(1884,1711436585125814331),(1885,89464679944441726964629529),(1886,93090424327065744601022489),(1887,8302025742198999892116),(1888,819742003801809045),(1889,67103352950425747769720981),(1890,1121510669915046084),(1891,1711436585058967637),(1892,314474552895283151809292992537),(1893,1067454278904684692),(1894,1121528813467656393),(1895,122609439531171),(1896,16979574874),(1897,7859141737248313286809),(1898,16912449623),(1899,132505044328614),(1900,145655974592827369775372087065332959723524),(1901,1711436585461358651),(1902,96718234970215894479085593),(1903,309514329630070912962005499929),(1904,1139547608412856504),(1905,104465954169007),(1906,2535581007550171788187153308540976),(1907,37783101309035419548426281),(1908,29319808829440774294339657),(1909,1121518367436087494),(1910,1121528812796453057),(1911,19647332235249631598346276),(1912,959378882359926933),(1913,112163139592373),(1915,131953275027621),(1916,6936804533563573944468),(1917,3121433),(1918,1878069771338784859),(1920,64079857656635074572099730),(1921,4868335444997579851766178946195605),(1922,8191322743263447990422),(1923,864795043109781656),(1924,968383332969889950),(1925,309519166034519324153791086633),(1926,77380144857964063808290990),(1929,132507191459991),(1931,72845971954532919172063390),(1932,131407411396759),(1934,927847638929694901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472821,get4 s2472821 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472821 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171431f800708d9 0x1fe453c81c51c96 0x228410580ab164a 0x14dc621825f1642) (w 0x26cc7898279034e 0x3540758bff10b6 0x62415b8e6705d2 0x273c16a866d013a)) (q (w 0x10342038a3d013e 0x24343888a5b081e 0x254c4c9806f13d2 0xe0c15b409d8e1e) (w 0x1b5400840d181d6 0x195a069c6570da6 0x195a09ac09d0da6 0x34c09a82dd0daa))) (q (q (w 0x1c3c3888a5b01a2 0x293209ac053013a 0x2c940718b731576 0x1c745a588a11366) (w 0x71416a871114b6 0x57e037870f13d2 0x14dc28580e31365 0x19c451e815f0a22)) (q (w 0x2743888a5b0cb2 0x4d44e781d100a6 0x2e5c52641738e1e 0x28f44508ad10ff2) (w 0x296c668815f0e3a 0x27a44e782d50e22 0x142c288806f0e1e 0x2b945c980eb1366)))) (q (q (q (w 0x7440ef817316de 0x296c029809d026a 0xaca029c70f0e22 0x7445268b7305f6) (w 0x1c6c0e2815f1576 0x2284592871114b6 0x28ac16886610e3a 0x1bc38789e900a6)) (q (w 0x4d60a0842a813b 0x2744e7415f8cae 0x2eca04ec70f0a22 0x26cc52689cf19a2) (w 0x27451e854915a2 0x28ac168871114b6 0x1bc38789e900a6 0x2bcc3dd409d8a22))) (q (q (w 0x15045268a7101ee 0x1c3c3888a5b1222 0x63c53840f78a22 0x1f0452680fb0a72) (w 0x1c7459088a9016e 0x3dc51e866d007e 0xb44388870f14b6 0x14044d989cf0a22)) (q (w 0x296c04e80d501c6 0x27a40298a2b0e22 0x2e1204ec06f0e1e 0x103c6338385070e) (w 0x5ce66e8a1681ef 0x1fe428182b701ee 0x273c336871d1142 0x28ac1688407147a))))) (q (q (q (q (w 0x29a0c4c51113d2 0x3dc0bb8a171a5e 0x414096817281ef 0x216c07b82b105f6) (w 0x6240ef81dd1702 0x19b438e88a10ff2 0x101c2818a3d139e 0x1c6c288809d081a)) (q (w 0x28ac168871114b6 0x1bc38789e900a6 0x1fe40678a4c813b 0x2a445080c115c2) (w 0x29c298871d05f6 0x29c433680970562 0x273c42d817f02f2 0x77c0ee8b811802))) (q (q (w 0x14c51582d10e36 0x1034284806f13d2 0x2742858407147a 0x33e387871114b6) (w 0xc5c1458a930611 0xd840078385142e 0x285c5da81b681ef 0x416008838504aa)) (q (w 0xbec088c0470221 0xa2c1cb80a90302 0x285c3e58317103a 0x3c2442d838501ee) (w 0x28ac168871b020a 0x103c03789e900a6 0x5fc1b082b3080e 0x142c20680cf056e)))) (q (q (q (w 0x1c3c52d809d0a12 0xcac1cb40f78e22 0xf940c08a8502e7 0x392c3bf41118222) (w 0x57409081930f9e 0x6e418483970236 0x95450b81b7062e 0x216c0d38011070a)) (q (w 0x3aac53381110182 0x14c44d98a4d14e2 0x198438e8c430a56 0x2aa43c9881d1142) (w 0x3dc3fe87f70ff2 0x33c15b836102fe 0x103c2068407147a 0x1c4452d850b0a12))) (q (q (w 0x28ac1688953121a 0x1bc38789e900a6 0x41442d40cf813a 0x141a07bc40f081a) (w 0x22843fc80f702be 0xaa460586590e3a 0x3de07480eb05a2 0x1bc38d82fb055d)) (q (w 0x296c06780e300a6 0x33c07b870f0e22 0x27a40298a2b013a 0x1c3c3888a5b00de) (w 0x296c07189b30a6e 0x3de067870f0e22 0x195c17d8135055d 0x3dc51e84070a0e)))))) (q (q (q (q (q (w 0x274029806f0e36 0x1c3c3888a5b01c6 0xfc06d40f7819e 0x29c432c87b5147a) (w 0x12942f5864f1992 0x273c021885b0a0e 0x77c0ee8b8115ca 0x3a44d980f703a2)) (q (w 0x27406780e301d6 0x296c0298a2b05a2 0x1bc38789e90e22 0x14bc29589a080a7) (w 0x276206803c80df 0x13aa067c505056d 0x32a06dc6210c36 0xad207bc4f11262))) (q (q (w 0x3a4a082c0e305d2 0x381c184411181c6 0x399a09ac32312ba 0x29ba0afc00f03be) (w 0x27344d88a7d129a 0x30d43468e3082f3 0x64e3478ea48313 0x10da0ccc3e11805)) (q (w 0x1c3c50041bb86b6 0x14fa029c71300a6 0x46c67c41c1818e 0x1a6c04989d08417) (w 0xe041dd421f936e 0x11dc23e863885a3 0xf4e3bb8e1685af 0x3ea16ec01105b9)))) (q (q (q (w 0x10ae0c2860f02ce 0x115e0e282cd03dd 0x279210ec21d0b45 0x1c6452b446380a6) (w 0x2a02235c05313fa 0x1664616446d80a6 0x28fc52a8a530957 0x14a44d244b194a2)) (q (w 0x26a225dca51147e 0x290a26bc5130a32 0x12ec26b89a30a3e 0x29343878a488977) (w 0x140e0ee8c8689af 0x29b2298c71514a9 0x12ae53a8a490956 0x14ee53889891499))) (q (q (w 0x296a255c4ab14f5 0x144c52d453b8a76 0x29aa2a4ca71149a 0x165e53f8a550bae) (w 0x2a1452c85d714dd 0x19860298a828c43 0x1602333c2ef1c7d 0x4bc1c786699d9e)) (q (w 0x5400c83f500be 0x1cf4040807f06b6 0x10c421385068cdb 0x1c3e17182988d23) (w 0xe9c31847119de6 0x641f847138c5e 0xd0619183408e3b 0x29f44e489fb0d2a))))) (q (q (q (q (w 0x19a23a6ca731422 0xfc402f8473025e 0x2041c78019002a 0x3baa334c07f0e7a) (w 0x52c09747b59b5e 0x3b3c24f85808f6f 0x5427787b717de 0x1fc040838f00fe)) (q (w 0x19b43348431084e 0x9540db46698e7a 0x1602336c0111646 0x19b43e7c17f02ee) (w 0x1f5600c83f28cdb 0x33323edc7770e11 0xd6c3e7801104ba 0x1f5633487d5084e))) (q (q (w 0x29f2418cbc7144d 0x6da419ca770d1a 0x1c5c4fe485b8412 0x228e33088a180a6) (w 0x974384877b0702 0x229e39a8677049e 0xfc454c53316a9 0x26cc53f8e79096a)) (q (w 0x28f45428a71139e 0x25a44db48ab94f2 0x27bc4fc89f713f6 0x233e59288930e2e) (w 0x2544419490f8c8a 0x31c455890f1067 0x229c33781cf1586 0x179428284ff09de)))) (q (q (q (w 0x160439a8ccd0822 0x11dc336812f0372 0x19641f8805f00c2 0x1f5400c801507a2) (w 0x313412c825d00fa 0x109c666466d8cd2 0x19b639c825d0cda 0x5dc2c087391899)) (q (w 0x13fc20847d582fe 0x1f543368010914f 0x2a3c54f46698cd2 0x27a453f8a2b197e) (w 0x19a639e86688cdb 0x243e21383c907e5 0x24f602f806106b9 0xfda4a6cbdb0c61))) (q (q (w 0x24724acc42f08ee 0x24761f983f7002e 0x195a549ccbf1509 0x2bce12c8aa584ba) (w 0x2a4c57bca8f1d71 0x31945428a2b197a 0x25443a34b218e6a 0x97448786569677)) (q (w 0x12ac5404b4b84b2 0x1c5452b44ab8a3a 0x1ede05187b696ab 0x2d560298b551505) (w 0x2d525adc76d0e11 0x14c42e4b678bde 0x5fc5b38013001e 0x29fc03a8a7090bb))))))) (q (q (q (q (q (q (w 0x2dae5268a3d150a 0x12ec258c7150961 0xe9c02382ad022a 0x12941758ad30cae) (w 0x17bc2f3899116d6 0x14442584b738b02 0x19bc5b5899116e6 0xfcc00985ef0bce)) (q (w 0x19a442e890f07a2 0x16040bf838d071e 0x21743398b4b06b6 0x2d2c1ad86690b02) (w 0x2d2e17188f890bb 0x15fc5b9c50716a9 0x5dc48e84310ce6 0x15fe39a890f10ba))) (q (q (w 0x321a42ec67316cd 0x14c6c24b678bca 0x14945284bb3801e 0x2ef60e68238976b) (w 0xfcc4a4843115e9 0x15fe39e857e9293 0x2efe21784770995 0x28445128af71cf1)) (q (w 0x1dea57bc95114e6 0x2f065df87090e3e 0x2f162a7853916a9 0x93c12e80811782) (w 0x15fc03e87b709de 0x1c2438f88a29783 0x2f041c08bc5177e 0x13bc127825d0102)))) (q (q (q (w 0x2f062bf807d0f6e 0x1c9415980a501dd 0x10425e2cc530aae 0x2f1433b4bff8792) (w 0x300e21887b70712 0x321a621c4310ced 0x1edc2778c4318a6 0x300c1c08c4d0b02)) (q (w 0x16043db84ef1782 0x20403e8259189a 0x1fc3ea4bc18afe 0xb6434a8ec88fab) (w 0x1c24337877a9807 0x17945aa4c65977e 0x2f040408c6518cf 0x1f541c6825d049e))) (q (q (w 0x24844f24c658cde 0xae40298cd19426 0x141405480c30566 0x195c27783c9007a) (w 0x195a67cc46d12a2 0x278a27fccf909fe 0x318a67cca111242 0x22e43b18b3b0d7a)) (q (w 0x18f443b8aa915ba 0x19b6336895119f2 0x2a144e68bc714f9 0xae43368a771452) (w 0x14f43958b2f0152 0xf4432c84ff18a6 0x2042fc877d0b9a 0x195c2138bfe89ff))))) (q (q (q (q (w 0x2f0463284ff0bca 0xe24040825d04b2 0x1f543348361071a 0x3c2478b44ff8afe) (w 0x3a4204803c8cdb 0x2ffe28485071946 0x1f545aa83810cd9 0x328c285466d8cde)) (q (w 0x347e2f78c659e12 0x2b4a697c66f16aa 0x14f45d94d518ee6 0x2d526b9c3810bde) (w 0x19b46978d730cde 0x15fc3ea86690702 0x28403c466d89fe 0x2b1e21383e9158e))) (q (q (w 0x2efc38487731145 0xe3c040825d049e 0x2efe27f87d50cda 0x2f02697c7b709dd) (w 0x2efc336838f16ce 0x14f433b466d8faa 0xe043ea8bff1222 0x34be6978580977f)) (q (w 0x1924253847709a1 0x1edc5e28ae50c96 0x19cc6eb85811a5e 0xe043ea8bbf16aa) (w 0x31342498712894f 0xa462187d51a5e 0x35cc68f4493894e 0x2c9c6a744a78702)))) (q (q (q (w 0x2a4c25a851b0e27 0x28f44d98a7f139e 0x22a2593ca5b14e2 0xfc4a8863d096a) (w 0x296452a8a51134a 0x2c9c38a8a2f1382 0x2c9e6ce89d29153 0x11c15681151151)) (q (w 0xe9c32c86730cae 0xf445aa82eb15a6 0x129c2fc84a1094a 0x22a208ac4930faa) (w 0x10c45aa83a78aae 0xf4432c84a7022a 0x2eca08ac4930faa 0x124c08a80290bce))) (q (q (w 0x142a08ac7d50702 0x13bc76080c3013a 0x4544514493961a 0x22ac0e289e8894f) (w 0x233c31e48ab939e 0x141404e8b371156 0x20cc32c86570926 0xf4462987b70a7a)) (q (w 0x2042fc82591a92 0x129c6298ac7071e 0x4541c780810bf2 0xe3c5e08b670faa) (w 0x19a427f866d022a 0x362208ac57f0faa 0x29b44d783091b2e 0xe3e0298a13144e)))))) (q (q (q (q (q (w 0x227a08ac7350229 0x331a253c2dd0e2a 0x45227fc2dd0e2e 0xc5c18441158e7a) (w 0x29e43478a7e8aff 0x5e60bc8a3a8cd3 0x296a336cea70565 0x284a3eaca3d0a2a)) (q (w 0x34dc2c048ab8612 0x2b1e6ba89e8919f 0x2e1259bc7d51499 0x19a44ae4b678db6) (w 0x285c5428b8593d2 0x29146528a46977f 0x142a5e0c7490b32 0x2f16629853d0142))) (q (q (w 0x2dca08ac7390229 0x243c1fb84310ce6 0x4a621c11508fa 0x310c0bf8af310ba) (w 0x11f41fb8b89121e 0x9ec5ad485d822a 0x2d6e3b4859a921f 0x29ea621c76915a5)) (q (w 0x2bca6b9ca81174a 0x2bce08a847d1b62 0x21746bac4e316e5 0x35e608a847d1b62) (w 0x1cac36d82a70cad 0xe341c4877d00fe 0xe941d08bbc9b27 0x39fa1d2cad31696)))) (q (q (q (w 0x364c10983a51a92 0x16941f880190cde 0x138c2d785b109d2 0x45423e8db110ba) (w 0x2cba1d2cd7915e6 0x19cc1d2485d8efa 0x97403943a59af2 0x4542bd83a480e7)) (q (w 0xc8c18e89d4822b 0x2cd47038306874b 0x5dc053807695e7 0x1ce408a4d4982f6) (w 0x35e6172829c822b 0x145e29785171349 0x17bc5918aa50025 0xe945794aa582fe))) (q (q (w 0x364e0bd8ca295e7 0x141a6cbc5ef1945 0x365c2854aa5954a 0x1cf408a4d979dd6) (w 0x367643c8a18822b 0x318e3a48bad18c5 0x29d45228ac514d1 0x36be2d28b88958b)) (q (w 0xada6e3c1c513cd 0x160469b850f0c96 0x375c1f8805f08fa 0x37be08a88a30d22) (w 0x385e50783691445 0x38c650a83691451 0x34ba6f7cdef16a9 0x38de2c0863102da))))) (q (q (q (q (w 0x18ba726c71713fd 0x2eb2749c431085e 0x29e45428a93151e 0x23fc74881129527) (w 0x14140694e91822e 0x57c57a81dd18fa 0x3b3e5aa85ef0be2 0x57c15b8c7d0075)) (q (w 0x2d542f785f10a02 0x2922767c8a31d9e 0x3bd653689af0a52 0x37be6f781151d9d) (w 0x1f6e36a82790fb5 0xabc01c81d91945 0x1c545294ecf8562 0x3c3e3db829e9dff))) (q (q (w 0x3c4628580a115e9 0x27aa78ac19718e1 0x228a78bca0306da 0x228a78dc91903ba) (w 0x72c14f893d1696 0x3a44514f1f80c2 0x3c6c5aa8f218a16 0x19dc21386570862)) (q (w 0x19dc3488b549e37 0x12ac15b8c7e9e47 0xf442c086911a6e 0x12ae02f835b0cee) (w 0x2bdc02988311395 0xb8c15c8b21158a 0x6dc0dc88a31d9e 0xf4423686591292)))) (q (q (q (w 0x540508f1e9063 0x95c2fc850b1062 0x12ac25286db00fa 0x2e2433b84270862) (w 0x12ae78d864907ea 0xec400a80a311f1 0x1604318894d0ef2 0x319c21784311d26)) (q (w 0xd6c5c486770956 0xe473388a286b7 0x17c42f78b67199e 0x109c21886910a16) (w 0x73c5aa86490cee 0xfd40308f1b06b6 0xec65f7891886b7 0x333a1facc7308d5))) (q (q (w 0xabc36d8039052a 0xec432484a5056e 0x13bc58680c307ea 0x109c2188f230af6) (w 0x228a1d8c35b0cee 0x73c02e80cb1ad2 0x2847888ccd199e 0x17bc2bd8ca309de)) (q (w 0x2d54348850b0be2 0xd6c33b84270862 0xd6e6f781150762 0x25721d8c5e50a0d) (w 0x109e31e83f5951e 0x278a217c69b12b9 0xd6a235ca11166a 0xd8c50d435b8e72)))))))) (q (q (q (q (q (q (q (w 0x1a4605080388957 0x27c21adc73506b5 0x166451f44ab8956 0x33bc4bf477994a2) (w 0x24661958a029063 0xc3418482430401 0x28fc29189a28403 0x14644d742438a2e)) (q (w 0x90e1218a571492 0x268c4df8d1d1435 0x148e0ba85808a2f 0x2a1451586691d71) (w 0x5f42914949942e 0x28342cc8a068a47 0x35b450b494d942a 0x2bde5c28a16958b))) (q (q (w 0x872052c0a50071 0x1bac374814508ce 0x1a3c6528c390d7a 0x119e34786ea843b) (w 0x2e1650283691431 0x3fe15780ff056d 0x24661d2891913a5 0xe944e98ba91405)) (q (w 0xbcc0664b898e92 0x29aa63fc29f0532 0x2962666ca7d0b32 0x2ed451f4d1d8ef2) (w 0x204a5dacd15145e 0x2a3c31e48138d36 0xd0634d83409a2b 0x14226b6c55d1cc1)))) (q (q (q (w 0xbb471448cf919e 0x125c6974def8e42 0x38da749c4cd00fe 0x24f414c4ecf8bca) (w 0x19cc1f94f1b848e 0xd0450043f386b6 0x2a1453f89cf13d2 0x1ce45904f1f942e)) (q (w 0x321c6f78ee29643 0x1d363a689e29bdf 0x37bc791c029190d 0x3b3c2f385e916ce) (w 0x17c23b87391c6e 0x19cc3378dd707e2 0xfcc08a8daf0a9e 0x2042fa4daf86b6))) (q (q (w 0x38de29180ee8beb 0x22a2767c6bd141d 0x18f2792c739161a 0x26cc25a85330e26) (w 0x29fc4e78a71147a 0xfc20d4f279066 0x27ec4fb883d096a 0x1c5c43f89b713de)) (q (w 0xfe47938cc50c7a 0x76c24680ed0a16 0x17c42f78af516ce 0x1ce44198f25119e) (w 0x106e2778b0d0186 0xa74123848d190d 0x106c273853d0e4a 0x18433783d10cb2))))) (q (q (q (q (w 0x375c1f8805f08fa 0x17bc0af441b8ce6 0x366445485810be2 0x27e25b3ccff0196) (w 0x27fc4e889eb1dce 0x1c5c5b3874d136e 0x1df4590872b0572 0x1a423a6c4ef0e72)) (q (w 0xbac15882af03ba 0x27441fa89ea96cf 0x3c7c38b863d13fe 0x20cc3a68b6707eb) (w 0x22a25b3c4ef0e72 0x14f41e886590e72 0x11f420d8b670aae 0x19bc6eb83f100be))) (q (q (w 0x19641f98daf0ce6 0x1cd41ad811507a2 0xfce42d801086b7 0x291220dc59914d9) (w 0x1574550485b8b32 0x1a545114aa18e4a 0x36be19d866696cf 0x291a773c32b1949)) (q (w 0x1ddc6594ccd999a 0x29f435e8a849967 0x371e6e389cc9e3f 0x42792c205036d) (w 0x195a794c3f303b6 0xd6a795c4a1094a 0x1c64529435b8e7a 0x3cbe38b89f89e5b)))) (q (q (q (w 0x125e24b84a50e11 0x26ea798c1df1145 0xb2e54482c70596 0x2a264ec81c5137d) (w 0x3cce12982570cad 0x1a3479ac6bd0c49 0x1b5479886569e6f 0x2d542f785f10026)) (q (w 0x35ca798c35b0792 0xfa426b80530836 0x3cc42368c670cee 0x1cd41ad83d10cb2) (w 0xcfe19f86308837 0x2d5226bcc751c61 0x3c3a633c52315f2 0x1a542134c7591d6))) (q (q (w 0x284c5408a7513ca 0x1740e58c7500a6 0x196463383d1025e 0x1cf42c080170792) (w 0xf2c39a80190e72 0x19bc20dc35b0836 0x145428c89a0884f 0x28bc29689a48a33)) (q (w 0x41c0d04c678a32 0x13bc395814f11ce 0x251415848e7802e 0x2b4c1758cff0a7a) (w 0x35ce13c83b898eb 0x29144d585190039 0x28d44e38a5313c2 0x231443d863c8a33)))))) (q (q (q (q (q (w 0x2ed42584f0f9066 0x216c53444b196d6 0x292c79a8a6e90b7 0x27c2798ca771476) (w 0x2cea79ac9f70b32 0x17a40094f399a2a 0x129436d4f3b8bce 0x17c429e8d969e7b)) (q (w 0x28244ae89da9b2f 0x2aa445c8af70e2a 0x264457bc8330c7a 0xac438f8e37161a) (w 0x196473f82eb18ea 0x22a238fcd971e7a 0x3cf432c8e7f19fe 0xfa46cb871f0efa))) (q (q (w 0xf2c00c801707a2 0x4a38fcf3b0792 0x264263ac5ef0be2 0x31d433983d10962) (w 0x18e2258cf3b0e3e 0x321a38fc54f11ce 0x37bc06289450562 0x1c843ba854f0bca)) (q (w 0x5c2a784ef0e3e 0xfa41f584cd00fa 0xfd2062c4b10102 0x124e24983f59066) (w 0x37ec37484b50439 0x200445c8893100a 0x135c4408aa9164a 0x38c470b8b8519f2)))) (q (q (q (w 0xbac35d8f0f0ec6 0x3c9c32b848d0572 0x124c07181df1dc6 0x20cc269807d0cb2) (w 0x314c054853d0a16 0x159c1f480c50bf2 0x17341e4801907a2 0x316258807d0102)) (q (w 0x398210ec2f10531 0x19646f483f51542 0xfd43928ee28927 0x124c49e8c7f1bde) (w 0x1840e5805f0cb2 0x19cc4ac83d107ee 0x12c400c80170bca 0x3cc453e4493818a))) (q (q (w 0xc5479c471f9066 0x20cc6f483f518fe 0x2532402cb6b0e3e 0x1a145c48b3b05fe) (w 0x21dc55488831172 0x1aec3b18e1709ae 0xfd478781df0cae 0x72c402893d18fe)) (q (w 0x18402f88330cb2 0xf441fb8b6b0e3e 0x12c406284930ce6 0xf2400c8017022a) (w 0x17341ad87390836 0x2c32062c73d084e 0x3a4c31843f58aae 0xe9c69744278a9e))))) (q (q (q (q (w 0xbac3a643a78cb2 0x39fc1588b150e4a 0x1f409485230db6 0x160432c83a700fe) (w 0x17446b41299dd6 0x4be09787b711d6 0xfa41f584270251 0x5c5ed83c907a2)) (q (w 0x19bc1e580190e7a 0x2f6c4ac8e588253 0x2bdc58a8e7e874f 0x1c7c36d8af90cb2) (w 0x2dac03f807d0a46 0xe9c33983d1123a 0x160439e866f0252 0x106c39c8735018a))) (q (q (w 0x5c00c83cb0792 0x15ec062c11506b6 0x4a671a88b6822b 0xeca1adca8f1cf1) (w 0x27621d3c3b90e42 0x26fc5228a1b0312 0x71416988168767 0x29f450889e3135a)) (q (w 0x19cc1fb43cb9392 0x109e31583b88837 0x124e52184b51459 0x28fa1b9c3731589) (w 0xcac4f244b18bae 0x10c45b944d7944e 0x11f46d8811507ee 0x36c408a8d75018a)))) (q (q (q (w 0x22a21fbc0c508fa 0x2632218c77d16ba 0x1ce4590843115ee 0xbc447c44318e7a) (w 0x2bdc4c68a928a47 0x1ce439e84310a46 0x16bc2d28eeb0032 0x36c41f884e309d2)) (q (w 0xfdc339866f0836 0x3142c1847d022a 0x172a062c65907a2 0x1fc4139411580c2) (w 0xdf46b942738f46 0x10c60078d8487ef 0x138e1c383850021 0x172e51685991465))) (q (q (w 0x58407d47259476 0xb5416f899882c3 0x201619183068e9b 0x3c2a0b0c16702c1) (w 0x1c5c4fd4167863a 0x29a468c86e89153 0x3c7415848e794e6 0x268c29b8a2c923b)) (q (w 0x71473c406f80de 0x5b40a481a08a6f 0x2c94584843c8293 0xf8c352863c82db) (w 0x6ce11481b2887b 0x120a4acc2691d6d 0x13142414aa18b4e 0x2bde0078d86898b))))))) (q (q (q (q (q (q (w 0x2be6044808b0735 0x10c200fc01f03e5 0x3622218c387070a 0x2c4c50c4b2185b2) (w 0x16747374b73940a 0x17145478e2697b7 0x23404486148b8b 0x28bc2eb8a3298ff)) (q (w 0x25cc1f08e1a99f3 0x35ce00a80cc9a5f 0x35d619e837d0771 0x1d62430c01310c1) (w 0x354a1a7c6af069e 0x2b7c4c04d5382fe 0x155458649818c82 0x267c58989b09b0b))) (q (q (w 0x54414d4d87933a 0x3b2c2d84151829e 0x14d42978a429b2f 0x28845898a0c8a5f) (w 0x28745898a088a6b 0x14d26f4ca591a3a 0x1c945b94def8c1e 0xe943a347259476)) (q (w 0x2dce0ce8634874b 0x3ae450d8ec71441 0x318c4a6885b0d2a 0x39be42d8a769c63) (w 0x23e414e81c90b61 0x3b1c52c4e9389e6 0x289275bca3f14a2 0x1d246be869b063a)))) (q (q (q (w 0xc5c4f14ecb8e8a 0x5340314f0b944a 0x63c4d5414d8466 0xaf44f24f0f94d2) (w 0x3cc600b80ec9e4f 0x3b1a79cc3170f19 0x1c544e04ec79a2a 0x3cfe0d8803a9e77)) (q (w 0xa6405481b91685 0x33f25a1c3e10536 0x155c7484cfd8aba 0x2f2a748c0c705e6) (w 0x15647304f418372 0x8b4117829e9e87 0x3d1e1f08a3c9e8b 0x13aa7a4c69111f1))) (q (q (w 0x1ac27a5c5a50a9e 0x266a7a6c0c50e72 0x27da7a7c2bd05a6 0x3d4e5388f518e2e) (w 0x18fa7aac955142d 0xda46aa4f579c5e 0x273c30589b29eb3 0x3d764f48f5b947a)) (q (w 0x274c5018189141d 0xb146c54f5f9372 0x29347ad8a70858b 0x267c05b85c89eb7) (w 0x22cc4d94f619432 0x3327b2ca711ec7 0x532051c0a30296 0x28c14d829d127a))))) (q (q (q (q (w 0x28ac7b189e8819b 0x5362ec8a948297 0x286c25582c513e1 0x22f43c88cd4858b) (w 0x291c49289be8957 0x5bc0d04cd593b2 0x3d9e2a187269ec7 0x3ae27b4c2e70e51)) (q (w 0x15743984f6b9a2a 0x15741aa47318eea 0x27a47b28a849edb 0x363a7b2ca4d1456) (w 0x271a6c7cb131ca6 0x132a729ca350f1a 0x1892658c70d1962 0x182c4e446258d1a))) (q (q (w 0x3dbe4f189ad146e 0x288451186251431 0x275c6d689a09ee3 0x26827b9ca331432) (w 0x28cc50c89d71aaa 0x26c1004b85970a 0x355613883988403 0xe727bac1870c1d)) (q (w 0xfba7bbc0890116 0x117c73943ef89d2 0x229e25088a69ce7 0xd3a5bbc2e316ed) (w 0xbf41b9434f8eda 0x2e060ef8b8086e7 0x2c6a487c6af121d 0x1ddc7214b1b83be)))) (q (q (q (w 0x2fce2c28bf29c87 0x72099c4030265 0x197c095401d8a5a 0x100e0ab8f028257) (w 0x4f2139c08b04e5 0xd14125413d99de 0x2a962068aa48497 0x2582677c5f11a3d)) (q (w 0xa1457949618a66 0x347e2898ee895e7 0xc5c5d38cdd132d 0x3c0e5968cdc9dd3) (w 0x3c00980111051 0x3de638c8a009053 0x3a1617a855f1d09 0x1d12663c719198d))) (q (q (w 0x11ec3824f7b9b06 0x744246447b8e16 0x3dfe0c78d829efb 0x27e27c0c0a911f1) (w 0x19d43964f838e32 0x61c3094f858abe 0x62e0c5860e830f 0x3e1e25a82670de1)) (q (w 0x37605f80dd014d 0x136a7c4ce4d1509 0x23543a44ae995d2 0xe401d82b291ab) (w 0x3e3659182b29f17 0x3e3e4fc868d13f5 0x26d27b8cf711449 0x32227c8c2bb0586)))))) (q (q (q (q (q (w 0x446774f938d1a 0x271a677c5ef0be2 0x29cc51a89ab12c2 0x6244e64f9594d2) (w 0x29dc4f38a2914fa 0x29347ae8a709f2f 0x3e665918b149ebb 0x3e6e5028e991371)) (q (w 0x29a27cccf991585 0x3e765358a33175e 0x2e9a5c2cb851409 0x28844d489df062e) (w 0x2d825d3ca0d1486 0x11dc2674b6185e6 0x268a21cc43b0872 0x2682267c5250a66))) (q (q (w 0x133e2678a2d0a52 0x1d243a386951cdd 0x3e860758ca29f3f 0x27ba7d1c69513c1) (w 0x94413e4fa58e2e 0x37ba7d3c70d0e06 0x37be2cc8d87031e 0x38c1768f8d1a45)) (q (w 0xafe15f887c9f1b 0x3ea601e80390a1d 0x23f44a189830f49 0x3eae05b828e8f4b) (w 0x2352235cc1f08d5 0x53c1de42bb8576 0x9d613a8d749f5b 0x26c26bacf7914b5)))) (q (q (q (w 0x28ec4f389cd003a 0x1c644f64faf9496 0x194425186529f63 0x127c24d864e9f67) (w 0x194c5fc864e8937 0x3dc67b88a1a97f3 0x29126b7cd6f14e1 0x3dbc5354fb58d7a)) (q (w 0x273c00e89b29edf 0x3ede5268a3d13d2 0x3ea27dccd5d1469 0x28ba7d4c0130022) (w 0x10147624fbb8e2a 0xec01e86529f7b 0x3f0612e86da9f7f 0x2fe45918aad0ca1))) (q (q (w 0x28ac69389ce9f87 0x13641f08fba9a4f 0x34727ddc8b710a2 0xbd46df4fc58e2a) (w 0xd7e02f835e9f8f 0x28d2211c4230c61 0x3ee27e4ca370d7a 0x3abc53f4fb99cf2)) (q (w 0x3f2e20781aa9d5f 0x28da7dacfb5148d 0x3f364d689c9003a 0x95e12982570ca1) (w 0x187e30f86230e4d 0x946128824d0ca1 0x28f220dc47f0835 0x193a7e7ca7f0cba))))) (q (q (q (q (w 0x427e8c4a1094a 0x1dcc56a4b95972a 0x3f56205864e9fa7 0x6927ebc6b31879) (w 0x224c61e4fd982a2 0x3f761798dbe9fb7 0x26fc51689611345 0x25844d84fdf9436)) (q (w 0x28a44e68a3b14de 0x3f8e7ca8a229fc3 0x312780cf0111f1 0x19ac4dc441b8836) (w 0x274a7f2ca051422 0x26e45078a150326 0x28d20c9ca031422 0x3f9e35e8a5318be))) (q (q (w 0x1ba27f4c7670e4d 0x3fae25a8c351c5e 0x27da7f6c6b10189 0x1cb27f7ca510e32) (w 0x155c1798a8b018a 0x2c3406382f31b2e 0x3042784d978aae 0x3fce32f8ba49fe3)) (q (w 0x265a15dc32b0575 0x24944dd4ff5859a 0x3fe618b8eee9fef 0x30bc4f34ffb838a) (w 0x30be51489cd142a 0x193a109c2131779 0xf343274bbd8822 0x337456f8c349ffb)))) (q (q (q (w 0x29d434a8a809fff 0x34462578d10a003 0x39ca801c2e50561 0x12ca55ac163156a) (w 0x2abc5584e73830a 0x273434d89c8955f 0x401e33189c8a00b 0x37e64af8df912b5)) (q (w 0x291a7cecf9d1485 0x30d44e250098926 0x2f7a805ca6913be 0x16645c44e2f9c5e) (w 0x197c0118e78a01b 0x9bc00f500f87b6 0xc6618c8798803f 0x2a1a0ddcc470375))) (q (q (w 0x2ebc50c42c7858e 0x2a6654c8a42950f 0x272a623c3e11471 0x29ea32dc65f0cb6) (w 0x268232dc65b200e 0x9ac3755007831e 0x37c80150118d26 0x341e3608d06a007)) (q (w 0xc32114c2290421 0x1f1c0fc831f024a 0x1e3bf80070f2e 0x286c4ec8cb71345) (w 0x3c7d4431f9486 0x268c29389a88f8f 0x1f2c2bf45278a5e 0x12ae2558b128a5f))))))))) (q (q (q (q (q (q (q (q (w 0x7745f68721055d 0x3ea62008ec4996f 0x2ed266accd5140d 0x39da809c51119e2) (w 0x2fdc4e546a18d42 0x39de45c8c410cb2 0x1a3c5e8900f0c79 0x403e43d8bae97a3)) (q (w 0x59c45b89c7137a 0x311c52450159d72 0x3d1e7a38a4ca02f 0x40664f5895d13a1) (w 0x406e505895d13b9 0x40761c882851711 0x1f1a80fc23500c5 0x31123e3c50901c2))) (q (q (w 0xbcc5765021838a 0x149454189b314e2 0x2934288852b0a5a 0x1364526452b947a) (w 0x3b4c08b4aed90a6 0x3b4e06482f30aae 0x1e02811c2f119b1 0x1f565268f470faa)) (q (w 0xd9613183651bb5 0x376e627858514c9 0x10de20284bd086d 0x115225ecddb09b5) (w 0x3d0426e4ddb8936 0x241f684f4a04b 0x13d672080c70eae 0x1d5e3bf83290f2d)))) (q (q (q (w 0x26a2216c42d008d 0x409e2678a330a5a 0x299453785851495 0x162c0c55029989e) (w 0x2c7e3b98b1e8317 0x2dfc13480b30f31 0x197c34d8df2a057 0x6c4686502d838a)) (q (w 0x153c7f4502f8032 0x7145c18abaa063 0x104c526887b139e 0x33d65d78cf4a067) (w 0x273a81ac7331509 0x1a7404a5037838a 0x1a762ab8ff0812b 0x13bc00b85bd07e1))) (q (q (w 0x28427f8cec101da 0x40e65068a051a7e 0x3fc281dc583195d 0x3fc6285850702fa) (w 0x27d281ec71713d9 0x142281fc9f70ba2 0x1422073c0e71b46 0x3d9a6d1c5ed0a86)) (q (w 0x363c4f54f678ee2 0x27b450089ff1336 0xc743a5504193ee 0x28a45908a148e97) (w 0x286a590c9b1139a 0x2872821ca290b1e 0x41164d28a5117f6 0x321a823c58f1525))))) (q (q (q (q (w 0x1dc47b3cf691ece 0x17ec51850498cde 0x28ea2fdca411386 0x3a6c26e904b87c2) (w 0x299434a8a5ea09b 0x32f665e8a84a09f 0x3c5a828ccd713fd 0x34521b9cac506e6)) (q (w 0x34563328ac587c2 0x388e4f68e2313fd 0x285c29d8b3f1625 0x37a278bcf471456) (w 0x1de451f8a2f0332 0x26ca829cbb514b2 0x28aa82ac99b0e2e 0x291282bc9ed0e2e))) (q (q (w 0x409c26c5059975a 0x3d4a82dca431532 0xb144d1505da092 0x1c5c54242c58b32) (w 0x418639c8f9ea0bf 0x286c40e831d1612 0x25347c48599058a 0x41748248c8716c2)) (q (w 0xb163378acd0e7a 0x40f449c87172081 0x280425589b2a083 0x285a255d0411456) (w 0x12ac7aa50418e2e 0x2d8439e82c51f12 0x19bc5669049190e 0x1cec82842c5a0ba)))) (q (q (q (w 0x183c4358b090e8a 0x27c481f89eb0a52 0x40a46c7818f0e2e 0x19bc5b089392092) (w 0x12ae3378b61198a 0xfc33283e118c1 0x31861fc84071432 0x19bc56684ab2079)) (q (w 0x3d1c2548c088957 0x214443884d90c2a 0x418e52688b71176 0x285c832c73b1979) (w 0x63c8318b130e8a 0x28ac52689b30a52 0xb148148f890956 0x10c8248acd20ba))) (q (q (w 0xb163378c8716c2 0xd94110842b1a21 0x1e444358d4f0352 0x2b84588883b0f5a) (w 0xfc26c885310ae 0x285c5c18a3d1e8e 0x24344a98993139e 0x1c5c1f089ee8957)) (q (w 0x183c436885109b2 0x63c1b984ab0ba2 0x344638b89f48957 0x325c255906794ce) (w 0x2b3482b8f5320aa 0x1cd43378b612092 0x14445e682b90e6e 0x321c1628e9d0a8e)))))) (q (q (q (q (q (w 0x13c42584888957 0x325c2c29066a0ab 0x415e41c8d4e992f 0x41741628735192d) (w 0x13cc38e88d6992f 0x1abc47d86ad0192 0x13ca38ec7650eb2 0x1d4c0048fa708ee)) (q (w 0x154c38e83530526 0x2b345e68e9d0eca 0x1c54528471d8cde 0x321a74eca7111af) (w 0x41ae64b90698a7a 0x419c39e85f1119d 0x31cc6eb8b6f172a 0x32bc06180c915ea))) (q (q (w 0xbcc3378b8f18a6 0x41ac82e85891bce 0x3e246438583192e 0x1c762c18c970e3a) (w 0x7747a480171289 0x17d4636848d162a 0x28478045f585ce 0x5ec24640a191f2)) (q (w 0x19bc0508b9503ba 0x18478d494585ce 0x77478080171bb6 0x1ce424d89450566) (w 0x1cf456680cd0b02 0x1c741738bcd2052 0x251633790490b06 0x14042f88b1b0565)))) (q (q (q (w 0x2d3456689450bea 0x2f34814873d0cde 0x1406824871d05ce 0x3b547378aaf1c61) (w 0xec1e6864f0d76 0x160406e8739087e 0x77c0ee8c6d071a 0xb9c2c182b3162a)) (q (w 0x152c68e90290e7a 0x40bc47c40dd969a 0x2d342a582e7053a 0x5dc1c643cd9fba) (w 0xacc58a80dd03be 0xb9c5a683cd0202 0x2b3428090290e7a 0xb9c5e6866f2092))) (q (q (w 0x3f5401d40dd8e3a 0x3e6415986d303ba 0x2d3429e88db01de 0xb9c06e88ff0cde) (w 0x1624527403b8e3a 0x2a120bbca5114b2 0x5dc38a83cd99a6 0x2d3429e8bcd2092)) (q (w 0x1c7417380dd0cde 0x38dc3e78b1482ef 0x28a45f28a3a8a03 0x17d64d889cd14de) (w 0x29645298c031411 0x294450e89c11af6 0x1f623e7c53d0e2a 0xb640c7803f02da))))) (q (q (q (q (w 0x2a144d98a3d14f2 0x29c451589cf1706 0x37523e7c5110f9e 0x1ce428087cf189a) (w 0xec03f81770e7a 0x236c466853d11fe 0x2d341738bcd01ba 0x19bc56685830e3a)) (q (w 0x1cf43e7403ba092 0x23346eb8e930152 0x2f348248acd0d9a 0x3766f388db0cde) (w 0x3747fe849b1779 0x379c29e88cd0cde 0x14042728e9281bb 0x23fc29e807d03c2))) (q (q (w 0x1cf4097858082ef 0x17e447f8e9309ca 0x19441e4840b02ee 0x4be29e80190c9e) (w 0x1cf447584e50b01 0x104414c807f053a 0x19443278f3f114e 0x23fc29e88cd025e)) (q (w 0x3efc2818d0c825f 0x5de466853d11fe 0x23e42728501190d 0x6400988ff0a7a) (w 0x4bc36986d502ee 0x236c337904901ba 0x3d0407e40dd9bce 0x4be43687bd130a)))) (q (q (q (w 0xb640c7803f0c1e 0x273c5c189b3147a 0x321c2ef85110e2a 0x236c466853d01ba) (w 0x5de824803b1bce 0x5dc205c7151455 0x4ba0bbc66f159a 0xb6401f818f0cca)) (q (w 0x27046bd8a2f208a 0x177c2888177143a 0x233429e80dd190e 0x412401d8de711b6) (w 0x412474e866f159a 0x29e206ecde70a7a 0x4be50b8bad0e76 0x21ac5848b130e2a))) (q (q (w 0x1c544d941778076 0x3b540bb860f031e 0xec5e68de70a22 0x102e3378acd0816) (w 0x102c208c71514e1 0x41943a2440ba092 0x3c5c6358851116e 0x104438a8a4d1e8e)) (q (w 0x19bc01d9049159a 0x3f7427b8bcd01ba 0x102e5e68ed50816 0x28ec0c78c0d0c1d) (w 0x29645b085471362 0x10462888a6f1452 0x28644d08f7f0e49 0x154435450187c2))))))) (q (q (q (q (q (q (w 0x63c74d860f0152 0xf8450c89a11462 0x151c26c85010e7a 0x102c208851116c2) (w 0xec6f38bcd01ba 0x1563378acd2092 0x21c48298fdd2089 0x4112280cde91176)) (q (w 0xa6c7ee8315184a 0x12f41f080a9145e 0x154280873d09b2 0x37420584110a22) (w 0x412401d8de7179a 0x294a02ac66f159a 0x214445b8eb70e76 0x2eb47878a22897b))) (q (q (w 0x22dc25e8b610e76 0x374205841110a2 0x412401d8de7179a 0x26ea25ec66f159a) (w 0x352c6f78d8718c2 0x12f46f48c6316c2 0x214443588b70c1e 0x1044288805515c2)) (q (w 0x379c5e680dd0816 0x19bc56690490076 0x63c68b860e80ab 0x140659f905a897b) (w 0xec39d8a69175a 0x19bc5b0904901ba 0x140c0cc85348a07 0x1545288b8d1716)))) (q (q (q (w 0xec8248acd0822 0x2f343378de70a22 0x1cec50340558816 0x21ac5848b1320b2) (w 0x2d844d1818f0c1e 0x290c50d8a4b147e 0x4124566840b00aa 0x19bc6f385110076)) (q (w 0x413a02acbcd01ba 0x2992205ccbd0ba2 0x190a208ca850ba2 0x17241f080a91a26) (w 0x17e65208a31134e 0x17445be8f4709b1 0x22dc43d88510bf2 0x144420584110e8a))) (q (q (w 0x102c2818a6e8817 0x13dc5b085470e76 0xec824873d0bbe 0x3743378bcd1bce) (w 0x151c82d440b80aa 0x22dc46b885116c2 0x140e5388a6f0a6a 0x3ea47de873908a9)) (q (w 0x8cc0ac84a90b02 0x33414d8615127a 0x2a40c78177053a 0x136c51589b307a2) (w 0x173428885d71312 0x37402a840b0a06 0x412401d8de7179a 0x2702066c66f159a))))) (q (q (q (q (w 0x28244d28d8f05b2 0x102c2818a5b143a 0x18843378acd0076 0x379c06e8bcd00aa) (w 0x21440664159a092 0x28ac50b8b13116e 0x140c2b081590bae 0xec6f380dd0816)) (q (w 0x154310866f159a 0x414a066cbcd2092 0x3347ee8f170bae 0xec6f380dd0a06) (w 0x154310866f159a 0x3362058bcd2092 0x140c06684b11499 0x2f3406e80550816))) (q (q (w 0x2b34824803b1bce 0xb644df40cd8cde 0x292c50389a31b1e 0x26f20acca1b149a) (w 0x5642888de517ea 0x379c2818b610a8e 0x2144566840b2092 0x2c4c45e8791116e)) (q (w 0x2f3406e866f0076 0x5dc5fa89a082ef 0x144458988b710a2 0x3345b0854702b2) (w 0xec6f380dd0a06 0x102c3378acd2092 0x2fd45024455979a 0x151c0ac851108aa)))) (q (q (q (w 0x41246f3850316c2 0x1ce463188b710a2 0x2b3401d840b019a 0x11565e680dd0cde) (w 0x214422a8bf51431 0x5642888c63116e 0x379c2818b610a8e 0x2b3401d80dd2092)) (q (w 0x102c06687390cde 0xc6c18c4455979a 0x215c3d685f48633 0xc5414d80a909c2) (w 0x14445fa431b8a22 0x215c3c88b208963 0x28ec825831b0962 0x2d842a3815908aa))) (q (q (w 0x102c8248de70a06 0x2b3401d8bcd01ba 0x172218dc0cd0cde 0x21ec42886431e82) (w 0x3d1c50b874b116e 0x28ac54289b3147a 0x56439c831b197a 0x140c0668b610a8e)) (q (w 0x379c5e680dd0816 0x19bc56690490076 0x63c8318b12819b 0x56651589b3142e) (w 0x269c50f81771415 0x151c02281590ba2 0x3342ef841116c2 0x37402a840b0a06)))))) (q (q (q (q (q (w 0x2b346f38bcd0a22 0x11601d90490cde 0x1d043a487171c45 0x1c5c0c789ec80ab) (w 0x15445d88710c1e 0x28646c78a0480ab 0x287c6c78a0a819b 0x33429980550ba2)) (q (w 0xec8248f51198a 0x19bc56682f30572 0x40f202ac04505ce 0x1e4466283731b16) (w 0x1ce463140cd917a 0x37601d866f159a 0x3d4406e80cd12a9 0x41243378acd00aa))) (q (q (w 0x11417382f30572 0x63c2998f7a80ab 0x27b481f89ef19ae 0x412439d8cc50e2e) (w 0xb9c02a873d05e6 0x19bc566803b008a 0x11417390491ea2 0x2f142bd85f680ab)) (q (w 0x2b4463984c102fa 0x41246048911080e 0xb1402a805105e6 0x15602282e70e82) (w 0x321a02ec05d0b8d 0x15602282e700aa 0x15402282e71ef1 0x11417989b2819b)))) (q (q (q (w 0x302451e40dd80aa 0x183c30885330952 0x2c24589812e82b3 0x63c0ac886b025f) (w 0x33406e8a2b14b6 0x14401d866f159a 0x1eea066c055008a 0x14cc01f80fb025e)) (q (w 0x244455c8a3d01aa 0x28ac4e78a5b031e 0xec3378acd058a 0x1d0402282e70572) (w 0x37406685cd00aa 0x132c030827c819b 0x280438c80cc81bb 0x29c402a804505ce))) (q (q (w 0x395a02ad04900aa 0x2a3c6a640cd9be6 0x11f42e3412f8e8a 0x3b4c6cb81c1161a) (w 0x4e41ce41598aae 0x175c5004139831a 0x63617a88da82ef 0x35946b880e11e25)) (q (w 0x297403a8a6481c3 0x1d8474c431b9482 0x20e43c888951dba 0x197c4b08d4f107e) (w 0x5c47ec439d896a 0x102e1798c191a46 0x44c08b87691cbd 0xbcc76980c702b2))))) (q (q (q (q (w 0x1c4c5d744558a7a 0xf843328529096a 0xec17384aa8963 0x174443c44ab808a) (w 0x20ec4358d4f139e 0x12d426c885315c2 0x14a42c2865d07c2 0x27bc1b08f7c8997)) (q (w 0xb6438b8edd03d6 0xc5474f41eb84de 0x13865bb829b1476 0x7ac50c82f11f4a) (w 0x2a405a80ad0046 0x136426d8ce107b6 0x21443ef8b090f22 0x1614436886b10ea))) (q (q (w 0x2820f5c92f12de 0x123457d850383ba 0x2ba431f453585e2 0x12cc47c81c30152) (w 0x1aec36286df17de 0x2a427045f58ec6 0x230c4288b0909b6 0xd8404f85f5118a)) (q (w 0xbc438b89ef0a6a 0x62c0c2818f1432 0x17440f5860f0c1a 0x28f4476892f137a) (w 0x161460984cf1342 0x7ae36e8d5b16f6 0x26cc57085d11abd 0x7ac1f084cb09b2)))) (q (q (q (w 0x16146098d5b099e 0x132e3498de283d7 0x1386282817d17f1 0x37623d80dd1e19) (w 0x11ee52685991509 0x17d621c84990875 0x314a2fcc5411639 0x1a4e278862188fa)) (q (w 0x15e62758579079d 0x1444007801115e9 0x306c41447138026 0xdc01e85110a2a) (w 0x3c44c8713113e 0x20a433980110026 0x2264389889f0a2a 0x4400780131766))) (q (q (w 0xf638b82dc806f 0x3c01e8f8b10e5 0xda01ec0130022 0x33c201bcbb3119a) (w 0x3efa389cbb30a22 0x3c01b87130e42 0xde5d980110026 0x44009800f1f7d)) (q (w 0x331a389cbb30e42 0x1484430881919fa 0x3c57a889f0a36 0x2ecc28880130022) (w 0xf438980371052 0x3c1768f8a806f 0xb7201ec0130022 0x2bac41442dd8e2a)))))))) (q (q (q (q (q (q (q (w 0x2b945618d01006e 0x3c44c8af71946 0x227c62b80110026 0xf440c80b705ba) (w 0x328c5728ac31a02 0x44009800f1132 0x219c459886085bb 0x226416e87650ee2)) (q (w 0x34040098011001e 0x223c6518ae51586 0x2bd201ec03d1032 0xf425382dd8a7a) (w 0xf600780110026 0x3c01e82eb1f15 0x2c7a01ec0130022 0x19bc6a547138aa6))) (q (q (w 0xf601e84fe8e3b 0x5a2392c01118c9 0x105c11182490652 0x107c4528edd0c26) (w 0x207c4368bdf1d32 0x1efc3de8c411076 0x9bc01f866b16fe 0xbac4478af7031e)) (q (w 0x12d401b87ef0106 0xf400d85471052 0x340405b854310c2 0x22646518ae51586) (w 0x44009800f05ba 0x3e2c392854b1032 0x13fc0088013001e 0x364297816a801f)))) (q (q (q (w 0x47c0c183670bc2 0x3e00784a68023 0x16146a340139766 0xde1bd82b68037) (w 0x102c071842d0a19 0x185201ecb610a96 0x3262041c18f0a66 0x2ebc4fc416b8d36)) (q (w 0xb765a88c588493 0x10e21b3c5851a7e 0x19cc488840b99b6 0xa6a20bc53d080e) (w 0xb9c643442d85ce 0x129e1f089a08873 0x2bba27fc47f09d5 0x3ba4544450d85e2))) (q (q (w 0x14be14283170512 0x178629683e1176d 0x1cba392c5431fd1 0x16243c4474b8eea) (w 0x5440d04761896a 0x1f3e06480628f13 0x30a23ecc2e51a45 0x197c4e647ef8b12)) (q (w 0x20a632f89c29033 0x2704517801d147d 0x10146654861934a 0x21ce600850e90cf) (w 0x18d431984c90ac5 0x1b5436980128ac7 0x223e2ae8abe8dab 0x226633782f50e51))))) (q (q (q (q (w 0x227e17a854b0e5d 0xaf443e8adf1d05 0x83c70f487d838a 0xcf41bf83b8841f) (w 0x1cec1078688867b 0x184354870708e2 0x39ec6a5420f8d9a 0x229e3a28a848d53)) (q (w 0x1dc03d80790025 0x1e635e8a7a80ef 0x314203dc76915f9 0x101c2b248eb82fe) (w 0x27da47fc50f0a12 0x2c8a4a2c9f50b0a 0x261604e865711d6 0x4a1bfc37f0025))) (q (q (w 0x28f2557c6d70db2 0x290a56fca330ba2 0x1c545274ae58ba2 0x29242968a3895d3) (w 0x101c037c06f135e 0x1c544d24aeb8486 0x2fe257bc9b315eb 0x8d40e54b139fa2)) (q (w 0x2bac79082429637 0x149c77a4b1d8a22 0x39b439b8a808a4f 0x1a347158e771426) (w 0x298c4e58a2714ea 0x14c53d8a491506 0x1b647e08ee305c6 0x2c4c6cf86710d76)))) (q (q (q (w 0x17ac58e801301da 0x141c2e6817d0bca 0x90c57585110a16 0x26aa076c52700de) (w 0x141a575c9b30d7a 0x333c79e86db0946 0x3242db84ee8947 0x14240b786308db7)) (q (w 0x2c7e0098b1d8bda 0x2c8628584e10a0d 0x1841028dc90625 0x141c2f58b20840b) (w 0x333c3284b51881a 0x1b6412f4b8b83b6 0x76e00981db0dfe 0x10ce20083e90865))) (q (q (w 0x1a221cfc39f1e0d 0x2dca5c6c7391cf6 0x382464c4b738eee 0x5440d14b8f8b12) (w 0x2cfe59f8e9a82a3 0x40244bc4bb39cda 0x2ede5268a431482 0x20a5dec8711a7d)) (q (w 0x28ac53f8083896a 0x225c3064bc594e2 0x21ac6198d9c912f 0x28da5e6cd3d15c2) (w 0xc6c5304be598b2 0x41340388e9e8637 0x21b443588511612 0x29e434687d480e3)))))) (q (q (q (q (q (w 0x161476847d594fe 0xae3b3802a97f3 0x33d2600c58514cd 0x14947a38aed1552) (w 0x193a576c4d30826 0x151c20380430bea 0x2bb451e86731fba 0x17d64f486dd0bfa)) (q (w 0x15c445283011db9 0x21ac43a87cd0f22 0x17f453385df0c1e 0x28ac137818f0a52) (w 0x1fc040838c8603 0x17d439a830095db 0x273c39b8a171366 0x300e74c8a2a8603))) (q (q (w 0x3baa606c2f515dd 0x44a60cc40f1fa2 0x306e2ab82f3018e 0x32d2612c32b1d79) (w 0x40cc51e4c298dae 0x1e0c1ec879898a3 0x1e0e2ac877c87b3 0x31860b8816f056d)) (q (w 0xf2631c76719f9 0xbb46918971168e 0x1b3c3688012807b 0x3f404c80bc8d9f) (w 0x3aec51540bd81f6 0x1b463b8877514fe 0x39c25a3c5331a9d 0x299c1e68c991846)))) (q (q (q (w 0x2032632ca8514e2 0x415c4364c738f56 0xda43f08e46992f 0x19ac16c826f063a) (w 0x328e3ba8afc8fc3 0x82a65ac66b1d31 0x3eb414d4cc5835a 0x1bee1a688fb0df6)) (q (w 0x2862663c2f11dc1 0x102c2834ccba00e 0x276c2eb89e88817 0x335e3b78758999f) (w 0x1eac4454cdb869a 0x183c739860c9117 0x42e085808299c3 0x268a5eac5b517a9))) (q (q (w 0x1d5c14844a7894e 0xb4202bc0571cb6 0x1a544e342d184f2 0x2c5c0b781508eaf) (w 0x1ddc1de4b178562 0x54c3f64cf5833e 0x36c20a9c47900be 0x1cdc4f347ed85ae)) (q (w 0x2772680c569175a 0x1d8c6808d0d8e7a 0x38844488add1612 0x2fdc0c48893110a) (w 0x7fa680c65f0d1a 0x1fa40eb81c3037a 0x2acc7108445152a 0x1a345fb8893110a))))) (q (q (q (q (w 0xdc448f895f0cbe 0x6244e98d0106de 0x75e0c489d31a1a 0x6045258c171361) (w 0xe64023904b05b2 0x2d3418a8673072a 0x29bc17385430532 0x1fa654089ff14b2)) (q (w 0x34062a18767165d 0x284c50489eb141a 0x9bc0eb87e90e6e 0x1c54029889d0f22) (w 0x18fc0dc8bc70e2e 0x197c5fb889510f6 0xc6454a41d78d1a 0x34364b189230fd3))) (q (q (w 0x344e4c5894b0fd1 0x2f8c4af891f0fd1 0xc2418a8d0d1a26 0x15b45d681d703f6) (w 0x6242f185690ba2 0x14c63487cb1612 0x2b743b1848b1566 0x2f1c22f87171122)) (q (w 0x6e444988851c42 0x2fdc44a887b0c7e 0x2c820ebc68d0cbe 0x19cc2038dbd094a) (w 0x2fec4ea448b8a8e 0x934382456993be 0x22bc4db456d84b6 0x182c4f845e393a2)))) (q (q (q (w 0x26dc4fb8d5713de 0x1c5c7db47e993a2 0x3d644df47e98fd2 0x26ec4da89b9132e) (w 0xe60728038915f 0x276a072c2eb190d 0x29c03b4d0d8e32 0x287c1b48a0a814f)) (q (w 0x275400e8a1a9a27 0xbb46434d17933e 0x2e165c28a2c9a3b 0x6a691c5431eb9) (w 0x6c4d24d4d838a 0x1c540e28a4f14a2 0x355e6758f3b19d2 0x355a6afc7151439))) (q (q (w 0x35345264d578572 0x27a453889b3139e 0xae439a8d571da2 0xb439385470e52) (w 0x15826abc4ab0eca 0x355c3b287271ece 0x218643089da9acb 0x35946ab8d7b8e2a)) (q (w 0x35966ab8d651f6e 0x71443585691331 0xf8426c8c4515c2 0x2e142e885850cca) (w 0x744ef4569915e 0x15a44e28a331352 0x33745968dac8ad3 0x26fc50389a3115f))))))) (q (q (q (q (q (w 0x2cb64ec8a1b1486 0x270c4ee860b134d 0x2cb42b48a5d1462 0x71400d8a328ad3) (w 0xbac3f44b8590fa 0x1cdc39a8d230ad2 0x150c6ab85110e52 0x12ac3b287271aca)) (q (w 0x15a42a58d1c8ad3 0x15a63b287270e52 0xff4131902b1529 0x2c4441d87c112ea) (w 0x7143fe87ff0d2e 0xfc0c78cdd1736 0x28ac4e786650022 0x296c53c8a171366))) (q (q (w 0x254c4c989e914e2 0x1cdc7688a3d121a 0x22bc4e040118e66 0x29444d289db143a) (w 0x1cdc00887151412 0x153c2a9853d0a22 0x1d9439385690aae 0x15a429e872901ca)) (q (w 0x1ca421c87650e4e 0x1d9439385690a7a 0x266c00e89ee8023 0x3964e889b713e2) (w 0x5f4131cec109e1 0xff6283850b1fe2 0x28aa2b4cae51481 0x15745ae47659abe)))) (q (q (q (w 0x40e08182b48fd3 0x15ba15ac5b911e9 0x17844cb4ae599be 0x26742998a0c8bc3) (w 0x4633780109623 0x288266fc4451db1 0x34765148a1b201a 0x281c4ce8e3d13a5)) (q (w 0x11943194d239416 0x30066008a4c88cb 0x26c453780831475 0x1ba26abca7d1452) (w 0xb644da4c9b9936 0xb3c4dd4d5f93aa 0x26626afcd5f05a6 0x35966af899f1fea))) (q (q (w 0x6a42c88aa70f75 0x30be6178a7c954f 0x11e26c3c717136d 0x367603f81970bda) (w 0x133c69e84a709b1 0x281400e89b8894f 0x27126deca07133a 0x2cfc5d44dd5803a)) (q (w 0x1a6c0974b3f989e 0x2a7c81688b6825f 0x19ac1f0812e9bb7 0x378e7678f5e825f) (w 0x2a1451e8525186d 0x1d44ff4de994fe 0x37be38b89ef13f6 0x9bc3468e2f1869))))) (q (q (w 0x3de45be4df38cd6 0x8cc14b83569c13 0x1034327435782aa 0x39638b80e49c5f) (w 0x26cc51e84b1139d 0x293453c8a7f14e2 0x27ec12489ee9c63 0x2fe65fc85f49c6f)) (w 0x28f272bc7151411 0x28ac53889cf1a16 0x294c79b8a549cb7 0x72fca2f14a2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,234972470026251241507785255614542907455784168672247812),(4,139101912670389),(5,968378385838825631),(6,9187564039926101582008),(7,136903023509662),(8,16980582641),(9,13825851550),(13,29319808815912930834153497),(14,382846104058011673),(15,49186790679983134944862617169488543768),(17,188186834760201105790816354310),(19,140754200305865),(20,1121520016569147575),(21,1139547610493493449),(22,1153058409979584713),(27,869297544701984918),(28,873798943896756375),(29,136905372377181),(30,616561847342982541223973527705),(32,12396644407632502292552),(33,1245321),(34,136905372401845),(35,1638537),(39,15089778950057228369924),(40,136901614280841),(41,121),(42,136905372377213),(43,3434418217380709389604490785230611569684037636),(44,208915598417965),(45,457394001761455872600189615078820624539673),(46,9298167940976811278509),(49,13691617436),(55,1117009269243445337),(56,7160314572321919689082770851299413),(57,9445818463005819003055),(58,563012082338537545),(59,13020446866),(60,9150665994297548857451),(61,1139547610493231285),(65,106389641527147772022104089),(66,229255154270244),(71,7822248249101296885912),(72,878300893853974677),(73,4612172464366111072297),(74,14315182367881767813124),(78,118210855977106),(79,968383334245195959),(80,7822248249100961251479),(81,116558635663509),(82,106663500800151),(83,873787398487720084),(87,170159961037239700674133249156756889714692),(93,10182981046451145187346),(94,46528578015425499835378633176240037896),(98,129758010237125),(101,810733705035423890),(102,563009334029025316),(103,8228216240208503824550),(104,968380035039019167),(105,1085476372988846238),(109,1157548814259364036),(110,5192893617573409747063214486061230),(112,132505581199513),(114,7822320307245962952831),(115,972895727683534995),(118,1117009267968376921),(119,963857191877664914),(120,963870386419851410),(123,7969952814327376576658),(127,855784545655660693),(129,65591236305604590248927385),(130,7932969250889076621465),(133,2292179711696774792747378056495129),(135,12064512921968861904900),(136,1013431976378949785),(138,1135030266232471725),(148,1715930838635814953),(149,4169446092551288594457),(151,37783101241495719929880617),(153,7933059332228681064584),(154,4612172441275964235802),(156,96717644530285398955630619),(158,32154429949899951024901591935461058236787495845892),(160,131406606360739),(163,130857454461103),(164,105563922063512),(165,58035080853985156806746197),(166,970574310756137020334836678662),(168,8264970106869923430552),(169,633897843965326329546490314909),(172,623997043697212405267184165000),(175,7933027797684232372371),(176,84628312650745602659000328),(177,1459212463790161989),(178,856739739850376759401481732117),(179,309519166034519324153791078441),(180,1927017100693637863179502787624964),(181,1711436585461620827),(182,15385413319319394017384),(185,96718677547956825762471968),(187,819708464871432246),(188,54503459588680597092266120168063303750),(195,106389051217824415880847391),(196,4169459615445604016169),(197,106389051217826065684865049),(198,1121528812662169753),(200,10625612834976808796184),(201,5111761502068322764315264212074554),(204,1715922041469313097),(208,864779649745649816),(209,1008894837821505688),(210,1008911880453079196),(212,693273021504083733080027897864),(213,1121520017173307590),(215,1896038535417593891),(217,1400997),(221,594281344819616400200514977928),(224,968391031027835033),(229,11544076450),(230,12080947362),(231,12081004709),(235,314470926191656334506934648873),(237,8670897560632144715934),(240,100067236438178),(245,5192913417661976786894628554760277),(256,6369414459848786694576364610297875),(258,7010605020657361379482),(261,15121510078609214046209153087049875460),(263,1085496718383489200),(265,4787228079226556299447896886321314),(268,563012082002894916),(269,1013428126611857561),(270,1121502422705283236),(271,55012766183344245695848502),(272,6491103965106261146749767719919624),(274,130870204740245898366631972),(275,105564995961003),(276,1053937981793280162),(286,844306542110895086072894922777),(289,1117010369560379481),(291,11544092837),(292,107603031841645752912257078),(293,869297544702107805),(296,15570706607),(299,15570690219),(305,65289853454970968830312599),(307,18776927656597554358921924727409786884),(310,96718677764131257546375213),(312,11216124826914795126824),(313,277322145214811609954594832390),(314,77378779596215884843425952),(318,105564995961004),(319,130856313708710),(320,131954281685166),(321,131954281685164),(346,1139534415615500477),(349,4612100385330925314068),(351,11363577185613537116185),(352,100067638714425),(354,9298280541962208985269),(355,100063678832697),(357,105565331071033),(360,77380144655275690619691168),(363,9445746394416463519904),(366,1589824000950444105),(384,42041886162104192662338309282027184180),(392,106390158035979637269012512),(396,118779765975004035110010884),(397,76171182081803196117499977),(399,6490925734386287186057427394478139),(410,1541621604640814286542195166150660),(412,2515206976177037316018260806860804),(414,77378779596215884910428319),(415,72846377827951733141864608),(416,309519165812978226544498876457),(423,1139543211641413805),(426,1121523865061089433),(427,864795044787560597),(428,1135012671898730676),(429,1715940184686395428),(431,1135019818925662388),(434,96717644530287048156061721),(435,34155733495851972295204889),(441,105565600006207),(444,103456474645866994616657315363458203648004),(447,927847638929727662),(452,105565935583414),(453,1121514519010992287),(455,41210611604508805778773278520133484570),(462,2576145823432338721195319038910489),(463,860291443482411160),(465,9334921801040624099485),(466,14020390286112150356027),(467,75264229323048209081565344),(469,1157531219791372454),(472,1013430327178879174),(473,70729982731733151656034388),(483,1896056129751384131),(485,76171181910645515530141788),(486,1135030266030440541),(489,72846082657525256110481568),(491,254426609642326730393683722865885989214686525366779908),(492,7971157823259966379557825250639876),(494,12544348968460132917321),(498,1139534415213011092),(503,995405482033348757),(504,112163609419970),(505,7600900822769125843102),(506,1121517267789979801),(507,77380144655277889911382176),(510,626462949805720937454579925144),(511,1468220762757849154),(513,594279229125663114352330514581),(517,594281344819634421196094226568),(520,1135026961187086431),(523,75264487717090575037046920),(525,1121524415018467525),(529,557140121178950016089791701152),(531,633893310345870262656795377840),(533,7140101456227233525095251621126152),(534,1121499673590669460),(535,1711436585461309493),(536,9150512907099087233144),(537,8560262144832692625603),(538,1387139475112796180),(539,8560221608037529976968),(540,136903560470709),(542,1603350193800650829),(554,636376444090066208016175407240),(555,89464347867013006103986184),(561,16644472884),(562,5192891137763879504673501892640928),(563,111225787599531549674766384),(565,14020606462196490149980),(566,16913465468),(572,633897843965326329546490314912),(573,1135023662786420829),(580,55834228730646468823265333871926345736),(581,136905238438089),(582,1121500773102297254),(585,8265096218101628436561),(587,9445818463006825767088),(589,15570952395),(593,72544367774506058138288291),(595,841863307161880392237333520437),(597,136905372631221),(600,34156102444240946027896857),(601,2292152470062705267505270049783812),(603,9335065933273479258269),(604,14462751801482010001480),(605,1008923978503487577),(606,240188780772721990179609911321),(610,72846488485888830205403332),(613,111225344850648882533998633),(614,1080978823360118984),(615,954873082366664793),(616,1080987069898653896),(619,9150449850652828827709),(624,1044957723526545559),(625,927846539149631651),(634,636377653938227529931797471385),(639,1067474072463122637),(640,115158449414511533136543836),(641,64079857665652720193962135),(646,1139547609419489461),(651,792345705295317284858444283964),(652,70730056608792438654566506),(654,1117015867253227609),(657,1121502422235365524),(659,1117015867118518361),(661,9335007374381346177113),(663,93095110214396580750360629),(664,131955757670512),(666,75263454559797112944894104),(667,13134644789265473904681),(669,102766959772475378675720260),(671,968391031027605652),(676,1008923978503274585),(689,42540326499454122751438858546780045464),(692,8265123246297402040404),(694,9445818463007429484711),(698,864779649745617045),(700,67405695090314492063023299),(703,11584848046354197815322),(715,1080987070233444447),(717,1153058408234492057),(721,1947341606001797778061369811271684),(728,121510733455532),(735,139103053717676),(736,1135030266232520916),(738,563008784273154093),(740,12544200348022356516884),(741,8265096218102433816648),(746,12986944724889437282336),(751,123159933796447),(752,12544470563999998976040),(753,11364014103497338716214),(761,8818593129106612371672),(762,5132066188847848629388537668214836),(764,1013431976379097238),(765,65894279489263848013889556),(771,100067638763572),(773,3579051196403711025177),(779,106389641527148872808980553),(783,1121523865665396945),(784,9187446939738988650644),(786,4169459615447751761993),(813,16644964457),(816,2031742),(819,959372836119945369),(820,1080992561886109805),(822,64079857665652720126951576),(840,106663500767381),(841,9187451444438664585364),(846,1121513418358202515),(848,1711436585461522509),(852,8892389116998416171211),(853,132507057873052),(856,138554573168874),(857,3121521),(858,131957302050973),(859,138554371817629),(871,132507192090782),(872,6004229619125021004287207929053209),(874,16175194270),(877,1013428677709832349),(893,633901773564603450789400608949),(895,1058459173606678686),(903,869298094457921700),(904,918840439138066596),(905,1121528812662235329),(910,136905372819654),(911,623994323983093685673897484412),(914,1139547610493493463),(920,1121523865665151129),(933,9187523507530461880504),(934,810731503931039785),(939,128651249950760),(944,309519166034519324155938824265),(946,14362869824),(956,8265105231898758324310),(959,14351864145614343290884),(960,3984965142666726113300),(961,77682782190781337263743168),(962,2271818061839579567226941136306180),(963,14794631044877875544068),(964,7084378486152512127128),(965,1896066026564132884),(966,3136275288292529184809),(967,1603340847951552553),(968,3547457),(969,3383611),(970,3252489),(971,14315015698961427202052),(972,14499483139698522718212),(973,14610163604140780027908),(974,14794640053176776130566),(975,14942204997467551956996),(976,1860000941231734803),(977,14351918195407746891782),(978,579387977797812130688010534940),(979,254427066361588396300845661517396213053130167845699588),(980,15680214383551335211049),(981,3514715),(982,3547417),(983,3547451),(984,10219838514597906743300),(986,616561243064661787781352554648),(987,102265185853589),(990,3449113),(992,3514649),(993,3383643),(994,3186971),(995,8191327264457878782105),(997,3416379),(998,3416411),(999,959378882964062357),(1002,594281948913591324386609922068),(1003,3186987),(1004,968378385771700377),(1005,8892393616749081665711),(1007,3449129),(1008,2576175538828431410424475598225433),(1010,3547433),(1011,1603350193800585289),(1012,1153058408905482393),(1014,77379849651503292602687648),(1015,309514329740868485288628232224),(1020,3416373),(1021,3449141),(1024,3547445),(1026,11585118262331840045098),(1027,533617251951746088415985527143536703905817),(1031,927843789497942074),(1033,4612194960923368546345),(1035,4612100382032457539620),(1036,138546787524713),(1042,9187564043775398912153),(1043,93091900048575592447320089),(1044,119854351589466),(1047,3187015),(1048,1585390220445679633),(1049,138554573144173),(1052,3449161),(1053,3481929),(1054,3514697),(1056,3187019),(1057,573076882578891669378264390303538512994329),(1063,1878051628054650948),(1064,3449173),(1066,8892344063958369992840),(1068,3449175),(1069,8634085149369223168093),(1070,623997044287548749672542036149),(1072,7896161336631934255190),(1074,9445854462657792835608),(1075,132507124752585),(1080,3514721),(1081,68010010345082981123899542),(1084,106389641527148872808964169),(1085,3449189),(1086,3136275285543548690457),(1089,3383659),(1090,3416427),(1092,3481963),(1093,2974043),(1094,3187055),(1095,136905372737689),(1099,13614134027244725272656),(1100,1153058409979322521),(1103,9445854489604284489881),(1104,16644489343),(1105,2031798),(1106,96717644530287597978984473),(1107,1711506405322489948),(1108,131953610186864),(1109,94909827262544455701856282),(1110,96718234826097957422948393),(1111,38386973733881190879141913),(1113,4612122914324849532953),(1114,1387144423384981545),(1119,3137905),(1120,136903694819512),(1126,136903493492920),(1127,549711876443434446675173130396),(1128,11806407135271382786080),(1129,106390158035981836896362576),(1130,4612100382582213353492),(1131,123159664648288),(1133,1121528812662096025),(1135,1008927823371681944),(1137,58337681405931764137042069),(1139,7464521016093097188125774514569320),(1141,118210789105823),(1143,130305551278274),(1144,968378385771577503),(1146,139101912703165),(1148,101167217787028),(1149,139104396091548),(1151,74961665957369359715467414),(1153,1896077572778139689),(1155,99516809379901),(1157,11363757331797856657449),(1159,9335137999663073337517),(1160,122060220833993),(1161,9187311813598091051032),(1162,1121528812863496373),(1164,864793395117137981),(1166,7600927854263769931926),(1168,4612172439626495467540),(1170,4612194957624632320041),(1172,77380144857966264442429647),(1174,968378385838825619),(1176,118761551593629),(1178,93094003535885933092470838),(1180,100065759207481),(1182,1135019818925662394),(1184,1117015866313211993),(1186,8265123229802445840438),(1188,114857251103395487526895742),(1190,9298167936026860560442),(1192,131957099831405),(1194,102266796236858),(1196,96718677547956825762406441),(1198,1711436585125765173),(1200,34155733495842075348115481),(1202,14056981969857986076708),(1204,911162256478263255050549272617),(1206,810737553594581141),(1208,968374537346662553),(1210,732891938021772498227228344345),(1212,106390158162085375443140688),(1214,16118471665027722502496899308154044420),(1216,31434580359941347860717604),(1218,8781618566268148007058),(1220,12544348973408069525572),(1222,138552827437180),(1224,16913186940),(1226,15385021456671306326036),(1347,107601777508084738412945472),(1348,116560312827941),(1349,972894630655205529),(1350,972895730301067417),(1351,3121509),(1352,196271215050844),(1353,9298212924738631336004),(1354,14462598659850004201478),(1355,1582191371073917402547305542893572),(1356,1008922878186094661),(1357,123709958054089),(1358,1711436585125814325),(1359,1711436585461358645),(1360,71334925378498971968291012),(1361,139103322218668),(1362,986407080079941823),(1363,1845917177071288231265558046343176),(1364,3481957),(1365,8264952076524132671509),(1366,131404995747998),(1367,16040943774),(1368,1630371791967707210),(1369,1630365194897940522),(1370,3320792278522405650501),(1371,1342104578082299938),(1372,1121518367436087446),(1373,1603338647653392420),(1374,11363757331797856657444),(1375,136905372737752),(1376,136905372737751),(1377,1121496924677259414),(1378,1715930838636077129),(1379,1080992565509873716),(1380,12064521930267762491398),(1381,1121528813937238200),(1382,1121528813937238197),(1383,2695465),(1384,118211795820694),(1385,1153058408301600951),(1386,1153058409375342775),(1387,1139547610493231287),(1388,1711436584387829820),(1389,3023129),(1390,3383679),(1391,1008916274069856328),(1392,3416405),(1393,2793801),(1394,1535779156154605642),(1395,1535758262815981588),(1396,119861129764954),(1397,1053925883272618008),(1398,113812339941562),(1399,1139547609419489464),(1400,3514709),(1401,58033051441885882312204330),(1402,117657945759768),(1403,14362542104),(1404,1441187619047669777),(1405,869299193969549462),(1406,1153058409375342773),(1407,1153058409375523029),(1408,1153058408234655928),(1409,1121523864994226360),(1410,1121523865665339585),(1411,1121523865665331393),(1412,3416445),(1413,122060220686486),(1414,990910679572979865),(1415,12544348973408136634373),(1416,8264979098121427034170),(1417,127558315720862),(1418,1121500773102297238),(1419,5192923323901673228366377509101720),(1420,89766579425514300381888520),(1421,15906152610),(1422,8302025743849005645983),(1423,68010194893611054252277934),(1424,1044953875235848390),(1425,113262516822174),(1426,3416421),(1427,102266661453861),(1428,1013430327178879126),(1429,1153058408301600949),(1430,554661217752677431302473900116),(1431,1153058408301519029),(1432,140754200436952),(1433,136905372664001),(1434,1711436584052023349),(1435,963886881912635481),(1436,130857454723273),(1437,1711499815500619836),(1438,869297544769233046),(1439,37222805972195599452026996823521927188),(1440,3121461),(1441,56826302738915409391165513),(1442,169882935853116),(1443,812120101421548119098948657177),(1444,210563725328420),(1445,869295345544478868),(1446,1121523865061089461),(1447,2892105),(1448,1044958823105355971),(1449,140754200231993),(1450,2031830),(1451,106389641527148872540430368),(1452,869297544769216676),(1453,1139547609352380569),(1454,1153058408301502617),(1455,1607815856853909524),(1456,1121523864993964185),(1457,1004407182790541471),(1458,15570165799),(1459,1053947874310463552),(1460,15973269575),(1461,9298240000219713962110),(1462,13288464423),(1463,132506722164943),(1464,77380144799410672119767247),(1465,72846082666534654589804701),(1466,1071984268153381022),(1467,1139516820879220884),(1468,1139547060199948383),(1469,16107765865),(1470,1121515612683288660),(1471,693273021061307823869334331412),(1472,968383333573910686),(1473,109959619354665),(1474,4543754954739886922031307545714713),(1475,8892344071655152599094),(1476,14020390289414376366172),(1477,127555094216867),(1478,8781713157804114108586),(1479,4612172460519766843466),(1480,1085495068445040835),(1481,106115154305177),(1482,1085495067370872990),(1483,1387155418031398937),(1484,14093884489946221781051),(1485,3984825518432148955177),(1486,3984965141015310966809),(1487,57491281268285738268900803298793144324),(1488,1607835650412421188),(1489,32644834489262066398470212),(1490,563012082808356932),(1491,762638771867976949219611312224),(1492,1711436584052072501),(1493,837759151493054619),(1494,208915598762076),(1495,1603343596932210761),(1496,117658147291287),(1497,4612172457220829257748),(1498,1008923978503880793),(1499,7140002459412134605469835735007316),(1500,7971749568271073798052581579292676),(1501,96717644530285399425548319),(1502,129661463554730484421959705),(1503,114857251103395487124193406),(1504,114856808354504021608505404),(1505,563012082002894884),(1506,871582331471090696705207246873),(1507,4685981960308554997801),(1508,208915598762044),(1509,101167217803285),(1510,4056957323861153166667533571760153),(1511,1531272257522442260),(1512,484582861975027747098612833388890880606214),(1513,117107921231941),(1514,9335137998564702724284),(1515,1711436585126076501),(1516,1139533315634217118),(1517,208915598680141),(1518,14020507397294648033377),(1519,111225344855152483302449200),(1520,111225344864161882050404425),(1521,1121499673590669476),(1522,102767550005180365070368853),(1523,871543943390403563851205845017),(1524,106389051217826615239647257),(1525,999917878961954975),(1526,127556637876387),(1527,130855172759715),(1528,106389051217824415880568857),(1529,12986944727088997507152),(1530,1531274456747122761),(1531,111225344864161882050142249),(1532,626472923443340897142155419700),(1533,106389051217826615440973849),(1534,732894659248564768110910160904),(1535,67103352950426298599358622),(1536,981901275455823965),(1537,7464402141204233079512767224422441),(1538,8302003213204337139848),(1539,1121523864994128056),(1540,1121514518675529864),(1541,1044940129259937958),(1542,1139547609419489433),(1543,4169401061505434820681),(1544,118761550553109),(1545,1153058408234393753),(1546,968391031162069145),(1547,65289853400927223680278664),(1548,1121523864994226383),(1549,9187437914944057819272),(1550,636377351706880723112464941239),(1551,208915598811228),(1552,115154021637421513050734600),(1553,3121505),(1554,762608846267896463795855589401),(1555,37782510954696409776357408),(1556,129207046365350),(1557,130870057148278909912252424),(1558,37783101309053563638030404),(1559,623994322433396029099168219192),(1560,13134928556726881714280),(1561,29319919527918514207105049),(1562,1603343596931948585),(1563,4612194975768721924169),(1564,1711436585461702748),(1565,999917878961758361),(1566,111225344855152482161532969),(1567,76473745582605979103133856),(1568,3481969),(1569,1139547609419489463),(1570,3837337146881521254436),(1571,1117002666804420677),(1572,1891580569146892341),(1573,8043757814362546061384),(1574,128656686538949),(1575,1008926177526521949),(1576,1896132004778328117),(1577,1121517267924459668),(1578,31435650392708558057021481),(1579,1153058409979502793),(1580,1531277205794627657),(1581,1589821251902939156),(1582,32644834448719223384997896),(1583,4612194975768654815305),(1584,100616455331999),(1585,1139547610023387289),(1586,623989487689078009603010781257),(1587,963880281621340245),(1588,195720318353413),(1589,12544222869869724082244),(1590,1004408282839204014),(1591,923343489412317364),(1592,72846082657525255842046112),(1593,2842939),(1594,1004423127856865454),(1595,5679629346609605469521580566691860),(1596,792320012706673068035182886953),(1597,15495828025202067570717),(1598,104465886896278),(1599,1585320401323098129),(1600,117660227911738),(1601,14362787894),(1602,14362329143),(1603,1753270),(1604,13577312605488510672937),(1605,37783101322573159686864956),(1606,37783101322573159686701104),(1607,72846562326919315621159088),(1608,1058459725174702275),(1609,999917878962151619),(1610,4612194985665400111152),(1611,874017103053775739517132939289),(1612,1711436585126076507),(1613,911194598896415792623338029136),(1614,1387190602873372725),(1615,14020088508102268952667),(1616,77379554359468630784475293),(1617,1121523865665151157),(1618,1711436585461702716),(1619,1711436584387518493),(1620,8781650096414483144906),(1621,77380144799411771899748512),(1622,116560447397972),(1623,1121517267924459716),(1624,633898146602654643219580125360),(1625,41210956487186993291531205094705529025),(1626,111225344864155832655814697),(1627,9482747959058328117411),(1628,8456454202),(1629,1121502422638174372),(1630,138554169606253),(1631,13135135692071627456580),(1632,8634085152667758051421),(1633,106389051217826614904102937),(1634,123875410563966681466877477531682865201156),(1635,1139547608412856501),(1636,122609439637699),(1637,7379562404181669642273),(1638,9298240000219713241181),(1639,963869282814124084),(1640,614074481177551579073395228692),(1641,1008926171755159645),(1642,72543371434133498458964024),(1643,9335115474518916210876),(1644,959372835851509917),(1645,9335115474518916210869),(1646,1387144423317872681),(1647,17780270328602092265278209970992627716),(1648,3925084978690034160298185371127303414810198020),(1649,89466672332408328712167432),(1650,1153058409375260825),(1651,117661972291668),(1652,14363033684),(1653,117659824807988),(1654,1153058408301600921),(1655,1004423127924138158),(1656,140754200232137),(1657,99139296414993015154343943),(1658,72846082535912671599263897),(1659,1153058408100274329),(1660,8265105225301822791752),(1661,104465954168855),(1662,1153058408905498777),(1663,1153058408100192409),(1664,9335174021313736401077),(1665,140754200436920),(1666,21103076649220553042591711637287256068),(1667,111225344850648882534015017),(1668,1008921229187940551),(1669,911158025053409143213663985705),(1670,117659824218164),(1671,96718234826099056934559785),(1672,119858982281306),(1673,8043645209528924586047),(1674,1715930837360910377),(1675,64080152800031151437119529),(1676,8855491107651666583633),(1677,9187379370342488735798),(1678,940910600448620944269822558272),(1679,3579078225700204445769),(1680,11363460092572981370921),(1681,841865120993484839971214598202),(1682,968380035508920473),(1683,96721149686410318061207608),(1684,8560298176378960519369),(1685,106390084249006641569701961),(1686,106389051217826065685258313),(1687,99139739528663951160713233),(1688,999917878961954969),(1689,999917329071923353),(1690,126038486647588832982507556),(1691,102265051635863),(1692,54504960150233189029299359746003116057),(1693,684593876161593365),(1694,12544222869869589602329),(1695,106389641527148872808865817),(1696,7140002437647005208856540536709144),(1697,1603328201487360036),(1698,37782916742515490650759193),(1699,29319845709401078253256729),(1700,873803341943267476),(1701,132506923630790),(1702,29319808815912930834194457),(1703,812120101089506725772176728089),(1704,1121528812863496375),(1705,9445737374571684036767),(1706,53175285961234361156121588086444720160),(1707,7140032174809002039936242764709980),(1708,8855491103255029473344),(1709,140754200223945),(1710,13134568226421266260004),(1711,105565196328985),(1712,10920940896786378424337),(1713,1085491219684516042),(1714,105565197107257),(1715,1067465274222354596),(1716,118210990366873),(1717,37782510914146418796437529),(1718,1121520015226871961),(1719,1080992568462663776),(1720,132507124818121),(1721,954852741670437013),(1722,14362787966),(1723,11363577187812560371741),(1724,824258248618221716),(1725,7896161336631934255231),(1726,1080966173539803194),(1727,77380144848956864553558189),(1728,196271215050812),(1729,14056855885013754511392),(1730,990909029500231833),(1731,12214853672),(1732,792320012116377257676477235225),(1733,792319407653467451461401509913),(1734,123159329726664),(1735,314474552489432264189546004505),(1736,111225861386504544165683241),(1737,113262516879511),(1738,99139259480963673854910472),(1739,1121516718034165913),(1740,98966449619093),(1741,10920940896787183771655),(1742,633897843965299307398567567519),(1743,130855172759727),(1744,12986944728738331992096),(1745,1121520016703086742),(1746,812120101089475198925517692953),(1747,812122821504678280811610710041),(1748,12765583799854018551837),(1749,106389641527148872473321501),(1750,96718751479049958145302553),(1751,959372836052836505),(1752,128106796474565),(1753,554662426678488025538321612936),(1754,32154429971678521008880133346533593942607945318404),(1755,2157826314143824837549357088167646152077864753058023522308),(1756,96718751551107552183230505),(1757,2892123),(1758,7822320309443106390069),(1759,136902688047257),(1760,136905171329225),(1761,309514329740868485289634914357),(1762,111225787599531549472956457),(1763,138550545711141),(1764,112162871140533),(1765,4612194957624430895129),(1766,67704458093397199582306329),(1767,1896051181210738729),(1768,990910129816936596),(1769,990910129817329860),(1770,8264573737320250253337),(1771,13624737989),(1772,990910679573160136),(1773,563012080190791721),(1774,194072191795292),(1775,37782916796577930048897104),(1776,69792339663148629916429328440216387588),(1777,70729244834948606449295418),(1778,792320013149539043741066928153),(1779,136905372663992),(1780,76171181973666219808227413),(1781,1116998264529788969),(1782,1603343596932366404),(1783,76171181973697008147112021),(1784,50516667710399487297460785818942865416),(1785,34156102444234348421357609),(1786,1139534415280119956),(1787,1896063827339411476),(1788,1333164452727947281),(1789,1657386792662138897),(1790,954870333856481429),(1791,11363577184513220182041),(1792,112163609436357),(1793,616564567795119657949796556948),(1794,83419239239165634297397269),(1795,3121467),(1796,1121515616441712724),(1797,13577366650333441097808),(1798,1121520016770474167),(1799,13577366650333038247984),(1800,1121520016569147545),(1801,1004412131129745566),(1802,810733705035440277),(1803,8633941019887630368831),(1804,120960573808661),(1805,12101964889459450740753),(1806,14056711752231344865328),(1807,132506923630758),(1808,1630365194897940554),(1809,9298023806544864845878),(1810,4612100385330790957081),(1811,208915598319661),(1812,633893310309008307953239031960),(1813,314470926191660839755829436457),(1814,96718677547953526690521113),(1815,130857454723267),(1816,72544183262027124739080318),(1817,187475122028636),(1818,1896074823730634793),(1819,107603253436809653315608630),(1820,12544200349122673680409),(1821,12544177830023884349465),(1822,12544222869319833788441),(1823,959370087072440473),(1824,1121513417821560985),(1825,76473450493255292561400001),(1826,1013430876867567764),(1827,732894659248600801855731433497),(1828,1724175665335251888982071854546948),(1829,1603338646848036900),(1830,138550679953532),(1831,633893310419711282147162030256),(1832,240188780772717486579781115929),(1833,70729539622513584313401397),(1834,3984965142666726154260),(1835,117660227461178),(1836,75264229467180991491211424),(1837,911191576139500691448631492712),(1838,963877533245440151),(1839,594281949282535213060122656853),(1840,1121520016770474165),(1841,1121520016703365301),(1842,14020088508102268952661),(1843,968378385771577491),(1844,14056711752231344865312),(1845,132506923491529),(1846,1711436585126027349),(1847,9298212978621948969053),(1848,106389641527147773230243913),(1850,75263934175139728844816520),(1852,1603350194002133028),(1853,119860459299015),(1854,117572721930475793989894150),(1855,1071965575180566690),(1856,1630372891680661546),(1857,1603328201487458345),(1858,1121528811856863385),(1859,4612194975767715029033),(1860,1896084169781215268),(1861,106389051217826615440695321),(1862,2629913),(1863,1121496924677259411),(1864,75263528436841002149552264),(1866,14020088499304699224117),(1867,869297544769233062),(1869,12544348970109601751060),(1870,15034138720),(1871,1711436583985127484),(1872,176480005750844),(1873,37782916652445147639250992),(1874,309519166034519324153791029289),(1875,7822248249101095469207),(1876,123709890928812),(1877,1013430327111508121),(1878,968380035307593881),(1879,13577884571437414318145),(1880,8781650096413811925175),(1881,1139547610493231288),(1882,12544348973408136634441),(1884,1711436585125814331),(1885,89464679944441726964629529),(1887,8302025742198999892116),(1888,819742003801809045),(1889,67103352950425747769720981),(1890,1121510669915046084),(1891,37782916841619424216260676),(1892,314474552895283151809292992537),(1893,14020606465495427686492),(1894,1121528813467656393),(1897,9187437914944326279304),(1899,132505044328614),(1901,1711436585461358651),(1902,96718234970215894479085593),(1903,309514329630070912962005499929),(1904,1139547608412856504),(1905,104465954169007),(1906,2535581007550171788187153308540976),(1907,14020088508102268690485),(1909,1121518367436087494),(1910,1121528812796453057),(1911,19647332235249631598346276),(1912,959378882359926933),(1913,112163139592373),(1915,131953275027621),(1916,6936804533563573944468),(1917,3121433),(1918,1878069771338784859),(1919,128657222787178),(1920,7822248249100961251474),(1921,1445691218473689129),(1922,8191322743263447990422),(1923,864795043109781656),(1924,968383332969889950),(1925,8855301945472603103291),(1927,8634085116382598930465),(1928,7969961822627082551445),(1930,72846082657525255842046111),(1932,131407411396759),(1934,927847638929694901),(1935,1135039055815106667),(1937,1121520016636420289),(1938,842268249215500451),(1939,9150395774467387613225),(1940,927844338582708382),(1941,14966972582),(1942,128657222615095),(1943,128655075303530),(1944,878301993499820183),(1945,13288988843),(1946,8265096208206829166646),(1948,25692367184212046687674409),(1949,14362337320),(1950,1080995317913739438),(1952,101167216762901),(1953,1121520015763841205),(1954,99517682000020),(1955,116561655349317),(1957,1121520016971964612),(1958,1135039063130857669),(1959,819738698890780713),(1961,15033876576),(1962,12483739706),(1963,202867143933988),(1965,8265096218104246026293),(1968,841859680089273640421207572533),(1969,864779649611399319),(1970,76170591731935346085265534),(1972,1153058409375260853),(1973,4612172464366312497211),(1974,1121523865665069209),(1975,72543814219041664083558485),(1976,594281949282526205865230188608),(1977,6490925730759509727213542756122683),(1978,106389051217826615440973855),(1979,1441187618913452049),(1980,12214845527),(1984,101167217786901),(1985,128655075131479),(1986,1121528811856789657),(1987,275380615581335613240420343180608564062020228350001156),(1988,16912924796),(1990,9187446935889221238937),(1991,1080992565644075062),(1992,98960409042999),(1993,13577312605488443564073),(1994,594281949282472136275651182657),(1995,76171182126824896592838766),(1996,9187406390848056967318),(1997,7464421966378748939816603230937146),(1998,107603253436822849469349984),(1999,114857251076368393546211388),(2000,968387181864665239),(2001,1053941277240696884),(2002,109963377631304),(2003,77380144848956864553549996),(2005,11363577188362316185625),(2007,9298113886233860178044),(2008,105565330792512),(2009,15570952358),(2010,8855491114250145751124),(2011,954873084246163582),(2012,881484037510898850352746635300),(2013,115158080425546727216054357),(2014,1121510670317723844),(2016,1080995317913600191),(2017,127557174812830),(2018,9298167937128117297245),(2019,136902688120985),(2020,8855491107653075984456),(2021,1121520017173307599),(2022,8855337958876459474997),(2023,131954818138217),(2024,15571083471),(2025,1121528813937238199),(2027,115154353768900026979328041),(2029,125732454690528032258007081),(2030,136902688022681),(2031,524947030032216301592709414996),(2032,623989487025292481966424072286),(2033,594281949282472158268970844254),(2034,1080973874214805562),(2035,4746613746042282038699577865633877),(2036,1139547610493493464),(2037,2292184664666226742820971223621673),(2038,9298240005718681542853),(2039,123159665098848),(2041,563012082002853929),(2043,58033051536462573998637109),(2044,19647332230746031970975780),(2045,19647332230746031970975785),(2047,4169446081556575068201),(2048,1135043461243666541),(2049,855784546662342809),(2050,138554572120104),(2052,8855446078258770772049),(2053,13135135745951388278880),(2055,1896077572711293001),(2056,111225344864161332294164521),(2057,9445854485206171025497),(2058,38883975668148685651040470118590586939),(2059,1117009269243183173),(2060,114854815871939288167710774),(2061,114855996481574404088496218),(2062,14020363234275601424437),(2063,130305819451548),(2064,31435465907253422116479017),(2065,1121513418157105309),(2066,102765483884262521735512101),(2067,8265096218104245723221),(2068,1135030266031145053),(2070,1896084170183450665),(2072,1139547610493493461),(2074,15771615356),(2075,8456151077),(2076,7140002459411470405531315548405785),(2077,1121514519011033181),(2078,105565331120192),(2079,8265123229804727623734),(2080,12482723895),(2081,9298113881829974696000),(2082,7139962842307603423298379156488278),(2083,623992506609421628064819486788),(2084,136905372737717),(2085,1135017065582338117),(2086,102767992727026588623478804),(2087,1135035763588440154),(2088,1135035761172521014),(2090,29962032548588044698171518934869291031457450491908),(2095,16912449591),(2096,114857251031329648493436988),(2100,136903762026678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472821 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef41da817111bd 0x39ce1808a7091bf 0x2ce273bc559157d 0x32f454e448b8916) (w 0x27ca749ca2b13d2 0x19520bbc9f702ee 0xd6c5e44e998daa 0xd6e53c8a851f9e)) (q (w 0x36ca6c0cd810c89 0x174c6d44db3818e 0x1f5c3d1804f156e 0x2e8a415c82b105a) (w 0x20b62c283e10cca 0x29545d1c6730915 0x3ade0298a7b0e2a 0x22d275ec2ed1b7d))) (q (q (w 0xcac5d488b59682 0x29fa767c5891683 0x1840e74eb79d6e 0x207c6d641cf87e2) (w 0x128a768ca110f7a 0x3adc0758f19039e 0x1cb41768b4d01ee 0x2740ee8651081a)) (q (w 0x29ec29e8c191642 0x27ec38a8a5500a6 0x31f2251ca7f0e2e 0x19442518ab90282) (w 0x3064590809d03ba 0x29ec29e871713f6 0x29fc38a8a5500a6 0x128e0bf8fc28283)))) (q (q (q (w 0x63c39b8ed101f9 0x29ac3be80a90a66 0x128c0af85ed01ce 0xae45a689e30e4e) (w 0x26b401f82eb144a 0x272475b8a3705da 0x142c55c84a10e5a 0x1c5c4fd814101d2)) (q (w 0x29540298a7b0a7a 0x3312073ca7f0e2a 0x392c2bf830707be 0x2aa43c98a610c82) (w 0x29ac3fe87f70bca 0x9a46d68f0b19ba 0xfc0f984571422 0x26b43ee881d070a))) (q (q (w 0x71469a8a250026 0x27c0bf82b905da 0x399c15989e306c2 0x142c250864b1d1e) (w 0x251c48080e91572 0x27ec75b8a37130e 0x1c5452a853d0e2e 0x14c53d89c90cb2)) (q (w 0x3e340e780f68283 0x10342828f99036e 0x97412a8657130a 0x14f40bf8b230026) (w 0x2742828c7c82bf 0xf941958a7c930b 0x15ec17585f7144a 0x2a462982891dc6))))) (q (q (q (q (w 0x19044408801051a 0x196429e80f707a2 0x261460a89ad05a6 0x77c24689e3038a) (w 0x3adc0a0815f0026 0x39c4e4871713f6 0x29ec53f871514aa 0x261428580eb00a6)) (q (w 0x1c5c4fd8eb702be 0x29ec38a8a550a7a 0x29fc073814100a6 0x34d43ee81ee82bf) (w 0xffa2bdc1c505a6 0x10740c58d2d021e 0x1efc3de883b10da 0x3bdc1d3410f8a66))) (q (q (w 0xb645128ef30e22 0x18c10a810f01f2 0x23e40a880a90192 0xfc1e8857b13c6) (w 0x14cc1df83cf07d6 0x35415682ab135a 0x30545358a6100ee 0x17bc5f781d10a16)) (q (w 0x3cac20785eb093a 0x1fc0408485094a 0x261c48085cd02be 0x1c5c4fd8eb7146e) (w 0x196438a8a550a7a 0x5040298a7b1392 0x2892087ca7f01ce 0xae416c82af013e)))) (q (q (q (w 0x29ac2998c7682bf 0x1cfc61f87c10152 0x3143c4887f09de 0x190423e84770d12) (w 0x36c46eb88ef039e 0x14f475b8a3707a2 0x35420686470cb2 0x272469989ad02be)) (q (w 0x27c51284e30552 0x4c12a81b70372 0x2742078ab901d6 0x192c38b89fb0282) (w 0x1c5452a810f1dd6 0x39c53f805314f6 0x724754877c82bf 0x57c65780f70e9e))) (q (q (w 0x27c12a872b036e 0x192c699853d0552 0x4c0738141013a 0x1c5c4fd8ab901d6) (w 0x29ec0878eeb081e 0x29fc38a8a5500a6 0x11f406584ee813b 0x123407b8db100be)) (q (w 0x34cc775864b013a 0x14f40738141021e 0x1c5452a805314f6 0x27653f871713f6) (w 0x278c04e8fcd148d 0x77478040cb9d6e 0x32c173848d125a 0x1c5452a805314f6)))))) (q (q (q (q (q (w 0x27453f871713f6 0x1744038860e81cf 0x1cdc5308a7d199a 0x2745238eb70e7a) (w 0x27ec0298a7b05ce 0x3de5358a7f0e2e 0x3adc51b8b7b1575 0x1eec4ca8a60821f)) (q (w 0x2a43be80fd0e6a 0x10343258d491ed2 0x3ac56181dd11d6 0x29ac0c780f7071a) (w 0x39c04e8a470a5a 0xb6475b8a37007e 0x29ec4e489ad144a 0x27ec38a8a5500a6))) (q (q (w 0x298207bca7f0e2e 0x291c74f8b3b0e72 0x88482a4141813a 0x20e43c887e70352) (w 0x22f443d87bd0fbe 0x14b44c38901116e 0x28dc1f082d9007e 0x2d0c18a81411d6e)) (q (w 0x2cbc32c876714fa 0x14b42fe8543169a 0x291c75b8a37135a 0xb9c0738361013a) (w 0x29540298a7b1392 0x29fc38b89fb0e2a 0x1eec592810e81cf 0x19b406a81b901f6)))) (q (q (q (w 0x20403e81df1f32 0x39c53580f7031e 0x291c2968a2505b2 0x272401f82e7013a) (w 0x1c5c4fd805314f6 0x26b475b8a3714fe 0x33340cc814081cf 0x2d0c18a834d14fa)) (q (w 0x291c75b8a3716f6 0x1c5c4fd82e7013a 0x29fc38a8a551cc6 0x3c1207bc05314f6) (w 0x14b407b410f855a 0x291c75b8a37135a 0x43a04ec0e7013a 0x27c1c186531626))) (q (q (w 0x27604e80ca81cf 0x103c698817f1f19 0x2612065c54b151a 0x2a3406580f7925a) (w 0x32e176854b1a62 0x1c5c52a89fb013a 0x27653d8a7f0e2a 0x25945d4410f80a6)) (q (w 0x57e5a282888283 0x2c3422a862d182d 0x5020e7c2f30a96 0x1b43654141838a) (w 0xb0c0a0406b80d6 0x8860638d78842b 0x5bc34e81c101e1 0x306c1798557182e))))) (q (q (q (q (w 0x5be0e78c1281e3 0x39d20e7c0471d22 0x93c77b42a9808e 0x11562fe8596849f) (w 0x351224ecb111409 0x26cc4e789e905a6 0x2762252ca17149a 0x29c2271c95d17ae)) (q (w 0x93c1db447b88f6 0x1b444d9424f877a 0x26a42e889a68c5b 0x26ec16489ec8d3b) (w 0x2862365c939133e 0x26c2368cbe117ee 0x1e265378a29031e 0x27ba3f3c6b317bd))) (q (q (w 0x290a475c9b71a16 0x3502480c4cf204e 0x26cc4d089a90d3a 0x269405b8bb28d3b) (w 0x1192496c9db149e 0x53e2db8e45029e 0x2672232c5851ee9 0x26b44cf89971a1e)) (q (w 0x25968218a1e9273 0x27345148e471475 0x54077498594fa 0x5600a813081df) (w 0x1da00bc0170261 0x2fc03b4097812e 0x3060608076817f 0x1da074c0e900ed)))) (q (q (q (w 0x49c03b412d825a 0x1de0618076824f 0x3092061d0130a39 0x1af40eb4131859e) (w 0x265605a8aa683af 0x29f20f5c4d303d5 0x9d24e4ca6f096a 0x16cc754861b0c3a)) (q (w 0x12542f5850684eb 0x49c0534495899a 0x5f478c41278072 0x2574703880494f7) (w 0x18f40df83d8954f 0x2c414641bf8c7e 0x2c461f08e3a87b3 0x1d125a2c5dd1d15))) (q (q (w 0x77401c4bd79afa 0x102c31181aa9827 0x356c6048673080e 0x3572311c5470086) (w 0x1a7e32e869f0386 0x1cb25d0c5151741 0x157c6064c198aae 0x306e59382be981b)) (q (w 0x8e40db824d0501 0x6e475d4281840e 0xec620383b0984b 0x274c3fd8b270261) (w 0x285c1d88e56987f 0x3fa450a858f1416 0x1c5450b43b18ab2 0x1aec78c819298ef))))))) (q (q (q (q (q (q (w 0x7745ca86511fca 0x2c1c4aa80e901d6 0x282c2f28b291f96 0x2d4450b8a150b1e) (w 0x31dc50485430e4a 0x283a0c9ca0d0762 0x285c5e383b18e66 0x280c6ed8a1518fb)) (q (w 0x36f2662c9b913a6 0x233a685c4d316b6 0x18bc0a984cd08e2 0x163c50585e51f96) (w 0x33143ba8d0b142a 0x274c50685830a86 0x28141f0866f1422 0x33b20a9c1930ce6))) (q (q (w 0x3202238c55d0eea 0x280c6ed8a1518c6 0x26e40a98dbd08e2 0x64c33786731422) (w 0x54e50684d313a6 0x28540c9c7351415 0x10740e88b68919f 0x31dc5044b6983e2)) (q (w 0x285c5e38a0e98ef 0x31f45084cc58e72 0x31f64dc8a032092 0x28542c78cc51415) (w 0x412450883e118fa 0x28344dc8a03140a 0x398c63b4c7d82a6 0x31f65068c7d02a6)))) (q (q (q (w 0x19cc2ac8b4d1ea9 0x54e506815318fa 0x2552615cc2b1101 0x1e8c04a4c7d85da) (w 0x99c7c386f30d8a 0x61a04ac65d096a 0x64c4a641878bba 0x134c0a985fd0b0a)) (q (w 0x27ac0658e5682a7 0x25844ce82678e2e 0x253650689b90bb6 0x27ac1b98f910735) (w 0x11c065816f04de 0x182428d8a091372 0x28340a98a07093a 0x1062304c4130722))) (q (q (w 0x3bac1e883f91fca 0x17342eb8a09195e 0x99c4ce818f0c26 0x20e443887910c12) (w 0x160c44a889b113a 0x283425a84130dba 0xce2133c153140e 0x229446882870e86)) (q (w 0x1f943c880fd1d76 0xfc137818f0f5a 0x61c04a428785b2 0x3f9461e828710ea) (w 0x23944b389271372 0x127425a84130dba 0x25345068413133a 0x1ccc3be409584ce))))) (q (q (q (q (w 0x283c1c8895519fe 0x3f941338f9b0d7a 0x1b740a98a07012a 0x233204ac413141a) (w 0x61e0a98a0718fa 0x1b7402184171cad 0x254502818704cf 0x1cb204ac153140e)) (q (w 0x395c29e8caf1e9a 0x1d0436e858305d6 0x281c50685891416 0x254501895502a6) (w 0x1c5c0c28378830f 0x1d8c30990111a0e 0x20e456e886f112a 0x23944b388351076))) (q (q (w 0xa1e35e8a0b0ba2 0x353c1e88caf1cad 0x3f9424e84b5050e 0x283c4dc86dd140a) (w 0x283439a85830e66 0x28543b48cf7133a 0x280c0a98a07030e 0x154c6784287812a)) (q (w 0x28543b482870673 0x281c04a8a03030e 0x19ac61e409582a6 0x167c2c588ce830f) (w 0x16742c388ce850f 0x283450b8287012a 0x33bc36a8146812b 0x14f406587b50be2)))) (q (q (q (w 0x54c503858318ee 0x1624505803b0cde 0x2545088011142a 0x125204acf55141a) (w 0x1b6c714828788ee 0xde62a78e61195e 0x378a20ccddb1429 0x2afc5088a170e66)) (q (w 0x2542a78f550052 0x274c20c8153140e 0xa45018abf1422 0x2542a78f551372) (w 0x1a2220cc153140e 0x2c741c682551e32 0x77423b82af1586 0xa403b83f111de))) (q (q (w 0x32bc6eb8e4505ce 0xe362a78b4d0ce6 0x17b478c8d9f101d 0xf24775850b0bd6) (w 0xf445e38a0f071a 0x2afc5088583195e 0x285c4dc80291406 0x281c2a78f550832)) (q (w 0x25663b809502a6 0x2b0c077c17b01dd 0x186c2f94153855e 0x10345528eeb0cae) (w 0xabc561817b1cba 0x10665978b4d05ce 0xa450182d917f9 0xf3c2be84750b8e)))))) (q (q (q (q (q (w 0x284420c81d10c96 0x28144dc803f1fca 0x1f7c498899d119a 0x1146be8745116e) (w 0x2d343a78a15012a 0x10661738b2f09d6 0x1cfc0e48207036d 0x2f820dbcf4b1d52)) (q (w 0x6dc50690390eb6 0x106403b81dd142e 0x22e445d8c4110e2 0x1d3c50a8d7d0e8a) (w 0x2cbc7f284eb09e2 0x28140228a11012a 0x81e4ce82e7119a 0x54e17381dd02a5))) (q (q (w 0x81e103853d18ed 0x81e10385571515 0xebc0d287671279 0x3b4c60b80df00c6) (w 0x390402381130466 0x155c67f80c70442 0xfc206fc2e7119a 0x72c00c81530c42)) (q (w 0xa7414d8233119a 0x37c10381a585ce 0x353c5a78d3e875f 0x283424e84b50ba2) (w 0x1cfa20cc99d140a 0x285c20c8767071a 0xfac0a980c51416 0x25403181cb08fe)))) (q (q (q (w 0x32406f83d11422 0x3f944dc8b4d09d2 0x2cbc17388cd008a 0xe3610383af09ce) (w 0x3aec3ee8b0917ad 0xa43b38a03142a 0x23345028a11012a 0x127420c8a16893b)) (q (w 0xe3411a80c51416 0xf4450880950372 0x26e45a680df133a 0x2cbc46680451fca) (w 0xb9c10383af09ce 0x1d447f98a14871b 0x2cbc4dc838d17c6 0x81c1e883af09ce))) (q (q (w 0x25417380451422 0x60c1cd42079eaa 0x3f740e7438d86d6 0x10660658c76875f) (w 0x4a43a2449d9eaa 0x285434d809509cf 0x26e432f820713a6 0x3f4c57f8c8089d3)) (q (w 0x13a4508866f0ee6 0x15f62a78b0489d3 0x1dfc3cf844102c9 0xcdc40888150f8a) (w 0xa2414680b30156 0x259c49389eb03aa 0x5964e982d311ca 0xa45068969142d))))) (q (q (q (q (w 0x7bc0f9826b02ca 0x1f0c3f288011126 0x30d443b8881164a 0xfc1698b270d1a) (w 0x283c5028fe51372 0x1ccc50883391416 0x1d0400887690e6a 0x274c04a839109d2)) (q (w 0x59624e899d040e 0x154c7f48267142d 0x284475d8a050ce6 0x26740b28a030022) (w 0xa220eac7e5093a 0x20040ea8a151232 0x26740b28a03059e 0x75610389d3093a))) (q (q (w 0x274c04a901d1429 0x5960b28a03040e 0x445088c350761 0x75444088bd02ca) (w 0x2c9c4dc820713a6 0x153c55f4165840e 0x15445989d283ab 0x4450a8165140e)) (q (w 0x2542e44207941a 0x26e2133c165140e 0x99c4298aa91d06 0x19bc56689d3016e) (w 0x81c5018165140e 0x274a133c99d140a 0x59413390491b7a 0x25402a8b8884cf)))) (q (q (q (w 0x2b2a1d8c011142a 0x214445b83b105ea 0x59450383e11312 0x28340088a150cde) (w 0x99c2ae854b1412 0x306c4f54267940a 0x34f442b88011fa6 0x81c5018acd13a6)) (q (w 0x15645068a070cde 0x99c04a855f133a 0x38e4504426782ca 0x1ffc5028af11ab6) (w 0x26744f582bf10fa 0x26e459382f505d6 0x2b343b989d30e5e 0x19bc0b28a07012a))) (q (q (w 0x2c9c71243b184ce 0x254103904913a6 0xec45018011142a 0x19bc1aa89ea840f) (w 0x8544dc426784ce 0x280c0088a15012a 0xec4103899d04ce 0x81c02a89d2840f)) (q (w 0x3fa2103c011142a 0x10c20542678aba 0x151c6ad84070eea 0x26740658a0886ab) (w 0x20ec4358d4f11a6 0x149426c885315c2 0x281c04a83e1096a 0x197c82089eb02ca)))))))) (q (q (q (q (q (q (q (w 0x36f21d8c2071422 0x27ac0b289d30832 0xbac3a5440ba082 0x28341d889b88833) (w 0x102a1d8ca05142e 0x2e9450a8767165e 0x31dc1d88543012a 0x281c1f0904113d6)) (q (w 0x81c508865d02ca 0x307467843b1940a 0x2dc573440b8ce6 0xb9c4e98b271a46) (w 0x3af44ce85670572 0x281c82089eb0762 0x151c63b444182ca 0x19cc50684410e5a))) (q (q (w 0x1d9c01344418762 0x12742208192893b 0x151c72b41938762 0x41044f583b10816) (w 0x110650b8193040e 0x1dd45a68c3f1405 0x281c2208559004e 0xec475e899d0ce6)) (q (w 0x1d1445b904113d6 0x285404a82071afa 0xaba04ac1650326 0x11f41f841659816) (w 0x183c234897c8327 0x103c28343b18c1a 0x39b452f44418a72 0x5d400b44e9948a)))) (q (q (q (w 0x5d400a45c9814a 0x8a45ac41758b92 0x5d41898253036a 0xb8c1bd8b3d055e) (w 0x1c0a114c33b0496 0x4002129c6710982 0x17ce33785c980a6 0xed40ce827b00c5)) (q (w 0xede3bb8ef3076e 0x4002304c6951355 0xb7c309c9e7008a 0x20cc4e689b105a6) (w 0x1dcc68146218572 0x400415c88330e87 0x1884304875705be 0x1d5c30482d916ce))) (q (q (w 0x1147d142df8c42 0x288c16d82cd2002 0x1d5c15c88330d2a 0xb6c16686128c43) (w 0x20cc31089cd1452 0xe0c00942db8572 0x1142e446138702 0x2642310c2b91066)) (q (w 0xb5480087730b36 0x20cc4e6862113ce 0x28d216fc2db05be 0x1a5452246218d2a) (w 0xb543a190008e97 0xb6c15c88331f46 0x1cfa16dc2df0eae 0x11441942df8452))))) (q (q (q (q (w 0x294a16dc2db0572 0x156c63847578d2a 0xb6e16d85c88ab7 0x32f2407c69514d1) (w 0x2e5407448118e2a 0x103441ac40f01d6 0x4c13c8704919f 0x38bc07448d18daa)) (q (w 0x368c2e448d38daa 0x24a446848e58e82 0x3aa2468c7770daa 0x1c5c65e492784f6) (w 0x25362d98c529253 0x314a4aac2e70089 0x207c2c187fb193a 0xbb43048dad1b1e))) (q (q (w 0xb6c191853d0e5a 0x1c5c82887150eae 0x18224bec741197a 0x26263a588b30196) (w 0x41444c4866f12f9 0x32f438a87170eae 0x1d5a4bec9510e82 0x1d0444f89899022)) (q (w 0x1d2a4cec9510ee6 0x1c543ab8aff1ad6 0x1d0416d8323197a 0x267430489510ee6) (w 0x2544337897d16ce 0x142c2a385c885b7 0x234a4bec741080e 0x101c5f6897d01d6)))) (q (q (q (w 0x2042469c9510ce2 0x234c3ab88118e82 0x1d042e446218c42 0x25443b885c891a7) (w 0x14f43a5497d8e82 0x19345b3850b1166 0xe1c15882b705d6 0x368c40782db012a)) (q (w 0x32c4aa86091f46 0x1b54408875701d6 0x17263a085c912a2 0x14c800866f0c9d) (w 0x1d2e4a885c90e82 0x1d5e2f585ed0025 0x3e8a156c2ad0cad 0x81e4aa820705b6))) (q (q (w 0x20464a887410be5 0x22ce2e481df0ca2 0x1dea472c0eb11c9 0x239440780dd040e) (w 0x1724310841312a2 0x103c4598013070e 0x20443a5809f0e82 0xadc2f988ce840f)) (q (w 0x1d2c4a887411702 0x17343f745f3840e 0x25439e8509209e 0xb6c0c785330e46) (w 0x3e8c5b3880f01ba 0x25541758da30c12 0x25443a088d30196 0x103c2e486210826)))))) (q (q (q (q (q (w 0xadc32582b100fa 0x1d2c10385f301d6 0x414206ec7411312 0x3763a080dd1252) (w 0x3d2a103c53d1229 0x11f471442db818a 0x1d222e4c05f098e 0xb9471f45f39cd2)) (q (w 0x18862f68bea8c13 0x26f450c809313ad 0x1d2e17688da8e47 0x26dc48986650125) (w 0x236c17a82f313da 0x1d2c07980dd13de 0x26dc04989128ef7 0x2a723f7c0f305e6))) (q (q (w 0x26dc489832b116a 0x3a144f688db05e6 0x374079874b0ef6 0x1dee02a82f68e97) (w 0x40ea407d0691bcd 0x18f43a2881187a2 0x3baa459cb251612 0x1dec40748b58b9a)) (q (w 0x2bfc641477b8e96 0x1dee3bd87730cde 0x1dec407c66f1fa5 0x22dc48189c08ef7) (w 0x33ac34d895d0e2a 0x233e08780951322 0x3b8a469c5431c19 0x14f42f78cef0c26)))) (q (q (q (w 0x162427189dd0f6a 0xbac2c188d313be 0x1a6c04a83a5183e 0x1d6c6da44e38196) (w 0x70c3dac6c50d86 0x102c4eb863f17c2 0x257c48f88dd13be 0x278c4da865f0d36)) (q (w 0x22e462088b710f6 0x31e2472c8bb10e2 0x383448c89d51aca 0x26d4065899911ca) (w 0x22f43c882fd13c6 0x277a472c4630c0e 0x150c4ec89d71d6a 0x14c4f2853d0a8e))) (q (q (w 0x22dc42888e50a22 0x138c38b901891cb 0x1a6c17e88e508c6 0x224c6e2446393c6) (w 0x27845e388b3066a 0x1b744af88dd158e 0xf4439d865f0d36 0x274219ac9d3195e)) (q (w 0x138e7a789990592 0x364a472cd171431 0x11dc275425d84ba 0x240e0318ea90c5e) (w 0x1e4449a87171a4d 0x244e45b88bd0ff6 0x2464489869b0749 0x43c04a83731f12))))) (q (q (q (q (w 0x1cec41949138572 0x71439d835a922b 0x28ac4f489cf0656 0x1c5c3f789ec9253) (w 0x244c48a8b7b1252 0x2c1c392872d1eda 0x1c947b68f890a86 0x244e6ed89ce8fdf)) (q (w 0x3e240878a2b13d2 0x87c4f649158196 0x43c7c489150e2e 0x87e3f780cb0cb2) (w 0x87c3f7c7750b35 0x18e41438cae843f 0x150c1f285b5020e 0x3ce404a41078ece))) (q (q (w 0x273c5268a2b0e6e 0xae43f78a3d13d2 0xa1e2a187670e56 0x26dc4f8878d13dd) (w 0x25481e83170e2e 0x41c14387370c0e 0x1d9c631872b0572 0x41e3f78543043e)) (q (w 0x2b1210fc26f1b0d 0x27fc4f88edb0d36 0x1964087871713de 0x40f40658767012a) (w 0x32c2a18b5d0fde 0x273a143c10716c2 0x2a145158a011026 0x43c06582870c0f)))) (q (q (q (w 0x41c5ae87670fde 0x2e92143c0950a86 0x3d0426f47ef8b1e 0x1cec12448139aba) (w 0x22dc43d871713de 0x3442124c69b0e8a 0x32b439e82490b1e 0x9260658287021e)) (q (w 0x29347a3904714cd 0x32c39d8f890492 0x2d743b382870e7a 0x41c5b086590a86) (w 0x16cc6d88eea8493 0x92458681c10c36 0x150c0838b5d16c2 0x2ae47b18e58820f))) (q (q (w 0x7062a186db1cc2 0x9261c481db0e7d 0x1d8c143c6bd1e5d 0x28f431689ce8713) (w 0x24541c4810e922b 0x21dc4408add0fca 0x97c0dc83610c8a 0x1cec10483f31066)) (q (w 0x191c32582830492 0x17b428280131f32 0x1dc0e085cd0bd6 0x11dc23f8e4505b6) (w 0x36c41e480610b66 0x150c730810707a2 0x6da0e0c6590ece 0x10343258077040a))))))) (q (q (q (q (q (q (w 0xe2c124cea90ece 0x1b6c55c81751d86 0x6da141cf4b0a86 0x4c1248077070a) (w 0x1884220840d0c96 0x13ac55c81750506 0x70406d84f11e96 0x1d9c2a186db020e)) (q (w 0x7063038a7e81b7 0x27fc7118e1d1d71 0x40f4454821f0e2e 0x1cfc140868b0382) (w 0xe2c102809506e6 0xa4c14a80771d86 0x2ae41f8817509e2 0x169430d85b31d52))) (q (q (w 0x1d9c36d8e61020e 0x2d4439682b9169a 0x2e2c58f42058a86 0xfc414a807708ee) (w 0x103c1028caf1c8a 0x150c06d872d16a2 0x3b8c12e865681b7 0x391476082e703be)) (q (w 0x17ac2f6861b0026 0x41c06d81ab0a16 0xfc427840db8a86 0x17b4102cec11e62) (w 0x87e2a181ab0a16 0x1dc14a8f25036d 0x36c4206864b09e2 0x16cc75485b5043e)))) (q (q (q (w 0x2bfc3958379165e 0x36e083854301b6 0x6de490846313d1 0x1a2434582499f12) (w 0x9d404a873f0406 0x1a446ce8ab90026 0x16d44b682f708a6 0x191c20685b31d52)) (q (w 0x3d2c2758931081e 0xae457f80db020e 0x80e05485430e56 0x28044f4834114fd) (w 0x1a6c0874275950a 0x2547c482490503 0x32fc0e28b5e8493 0xa0e54289e9139e))) (q (q (w 0x51421a833513c5 0x200445c87451676 0x393431e88811552 0xa0c0a2c8331b0e) (w 0x1d6412482fd0e76 0xb5c23b8e290752 0x36c4477805f08b6 0x80c1e883c907de)) (q (w 0x196406d81070152 0x150c39582b915fe 0x9262a18e028407 0x30bc1e5869b036d) (w 0x32ba141c5830b6a 0xe1404a82830fda 0x4c28282b706c2 0x15d4207864b08f2))))) (q (q (q (q (w 0x2a410188d30c42 0x2bfc06d81070492 0x80e2a1872b0572 0x15d431c82d70929) (w 0x41c2a18caf1c8a 0x2444b68f108493 0x1c8c10c810e8507 0x1aec36c8f971066)) (q (w 0xa0c27883d11b3e 0x9242c185b70b6a 0x196406d810711a6 0x17ac009854315fe) (w 0x92610181ab0bda 0x92410f8ec11299 0x80c0d5850b0bda 0x252101c1070a86))) (q (q (w 0xc4c7cb8833036e 0x3ccc35d86d91f82 0x36640548d651b3e 0x28ac4898a7e836f) (w 0x3b02124ca85043f 0x17b40aa8013036e 0x6ac28582830bd6 0x80c3b387750a86)) (q (w 0x6de08380db1c8a 0x254344897d1241 0xe145568255185e 0x1d9c5c082b706c2) (w 0xa0449042558eea 0x1cec0a24281812a 0x2a465783d105fa 0xa047c441459c8a)))) (q (q (q (w 0x2a43b38255028a 0x1dd46b28da31c8a 0x25439d89e0828b 0x26d44f38463178e) (w 0x1dd40a289d513c6 0x51665783d10ece 0x51412ac24913d1 0x23bc6eb877516f6)) (q (w 0x3c24101876708b6 0x17c4b686911b46 0x391408380db07e2 0x51665781b70792) (w 0x3bac70a8e0109e1 0x186c2d985b71572 0x150c06d8203028a 0x1cf404a4145820e))) (q (q (w 0x1b9c6718656836f 0x89c38342038d76 0x2bfc472422784ae 0x16646a342819ab6) (w 0xaac37b86548527 0xa5656884070876 0x10ac13985db0279 0x4f6299815f0662)) (q (w 0x17142cf859d0f09 0x387c11f8a23027a 0x1f7443581d103e6 0xfc69a857b0f76) (w 0x379c14a8a190cca 0x28841498a1b0a7a 0x19bc51482810ee2 0x23a44b586dd0022)))))) (q (q (q (q (q (w 0x10c6b2899f1256 0x27b44dd81c50196 0x4f614287650e2e 0xfe4498828309e1) (w 0x337a11fc41f07a2 0x3e407d80b3030a 0x2ec0008200830b 0x2ee2eb8a2a8003)) (q (w 0x8061a6824f0531 0x2cb2127c6bd1c41 0x40a439e8cd5101e 0x268c4ec82d30e82) (w 0x1d0423d8599137e 0xa0618a842c84e7 0xb5e0b6889312d1 0x19ac34d873910b6))) (q (q (w 0x9cc4aa82e7148e 0x151c2e5854b137e 0x150c29e847b189e 0x3cd2139c5990e82) (w 0xcd63a0847b0e2e 0x277c16983230f19 0x9cc52189a9138a 0x1cf404a85cb066a)) (q (w 0x313c01d85470a96 0x313a01dc5430a7a 0xd062a1853d0e72 0x28c69b834b0859) (w 0x14d4156849f0b02 0x1cf42f7840f0a1e 0x184c77180128697 0xd2e175834b06f3)))) (q (q (q (w 0xd2c03f80eb1239 0x4ac4ef434b85d6 0x19ac0b38a210696 0x9cc52189a9138a) (w 0x216c34786bd066a 0x25401d8ccd0682 0x172c23d8c4f0e7a 0x150c2a585470b06)) (q (w 0x1d1201dc7410a7a 0xec2a585470a02 0x29ac34d85430a7a 0x2f1451e412b8a86) (w 0x174469f810e84e7 0x273c6d38a7e866b 0x20ec435869d066a 0xcd626c885315c2))) (q (q (w 0x26fc5db866b192d 0xcd44d19009148e 0x112c0018122866b 0x1d8c3e288411a0a) (w 0x121c36f82230f2e 0x2d143a487450d42 0x31ec2b8856f0c1a 0x2b743e1886b116e)) (q (w 0x13644268ae110a2 0x25bc51e8a2d1342 0x24bc51b8adf11da 0x22dc0b54003866a) (w 0x21ec32f863e8447 0x10fc241868b0446 0x3a7c45887c30ade 0xa7418a8ef30372))))) (q (q (q (q (w 0x3a6c4eb80a9085a 0xf4411188511c7a 0x63c50c860d0952 0x30b400142238c1e) (w 0x346a001ca2d146e 0xa8c3078223031e 0x275c05482808447 0x2c2471e8e9b0e92)) (q (w 0x88c436886b10a2 0x26f451689a10006 0x1d042e08a3715be 0x21ac584816a8007) (w 0xcd47a384b512f2 0x150c01d812b0006 0x144429e85470a96 0x88c1f08a468447))) (q (q (w 0xec0958003066a 0x14f42a3854b0a86 0x14f418d40038a22 0x151c51885430e82) (w 0x1a3c4b440038006 0x1d1439c88328257 0x1c4472d42238e82 0x6e40e28c41158e)) (q (w 0x16b45d68bc31172 0x1cd4542865905b6 0x19cc51e8a79139e 0x2a4a19ac58314fe) (w 0x20cc35883351e8e 0x160c33987350cb2 0x9d473181c0866b 0x3d1c5b58095190e)))) (q (q (q (w 0x9d64e787350e7a 0x2b1c72d83490439 0x22e40dc81c51882 0xb6c2d88bad1786) (w 0x1ac42c1833504ea 0x1cd454286591066 0x19cc51e8a79139e 0x32bc643433594fe)) (q (w 0x1ac4062865904ea 0xd0619a86730e6a 0x14dc0dc8be3158d 0x5346da43498c7e) (w 0x21c444984cb0f32 0x167c25a887f164a 0x4743d0414d8b3a 0x2cec54a8cb91162))) (q (q (w 0x8c18a879901ae 0x18fc1a483d50386 0x167c2ce814d0c7a 0x24344a988330ace) (w 0x273c39a8a851326 0x29fc53c86c10d7e 0x79427c80f8823b 0x21c420f8bdf0c2e)) (q (w 0x22ec3de88391882 0x2eb45e188b71172 0x12d44d9803f023a 0x296c05485110aae) (w 0x32bc27984eb1ade 0x31432c883305b6 0x273c39a8a850d62 0x29fc3398a3d14f2))))))))) (q (q (q (q (q (q (q (q (w 0x1cfa08ec341066a 0x2b1c2758ea90686 0xb6c2a785370692 0x22dc1e88f4710f6) (w 0x1a3c32c8bad1526 0x1ac44e78673150a 0x2da219aca7914fe 0x5b41e887dd106e)) (q (w 0xb6456382e709d6 0x153c515824904de 0x2a1453c86bb0052 0x14844e7803f14fe) (w 0xd0e4d98a3d14b6 0xb9c1a4c1531f01 0xd0e1a18fb70faa 0x299c45c873d1291))) (q (q (w 0x29345d7858f1552 0x29e453f88d3028a 0x2cea1a5ca3d150a 0x2d0c55483151172) (w 0x29fc5268b37175e 0xd6a1c4ca79147a 0x182411083150372 0x1dd41248ac70712)) (q (w 0xd2c1a182ed19fa 0x2a1432c83350b06 0xb7c72d43358ce6 0x22e40e28c41158e) (w 0x4746698bad1786 0x2a14347865916d6 0x29fc3398a3d139e 0x36ca08ec33514f2)))) (q (q (q (w 0xb7e17985571da6 0xb0c5dd81390965 0x180c065857111d6 0x2f7c4978c3d176a) (w 0x2f2c826413984de 0x39e40dc81c30272 0x30f45ef84931462 0x31043e1879118d2)) (q (w 0x22c445e887b10a2 0xb7c5ee88b71172 0x4e6137804705e6 0x5ac25a86b3030d) (w 0x23aa19ac9a71342 0xc542598be306d6 0x229471681b90386 0x1e4473c8c3d1dba))) (q (q (w 0x22e445e887b1882 0x28c4476816b116e 0xcd416c810b125e 0x2b2209cc26f0272) (w 0x34fc69c83358ba6 0x20e4438899f1ce2 0x286c45b88bb05be 0x24ac416816b096a)) (q (w 0x4e450f8a1912d6 0x1ec405e4139808e 0x224c3de8b0900b2 0x63c01f8533112a) (w 0x269c25a818705b2 0x25ec47b8a1f1462 0x167c2ce859905be 0x11c09c8c4f0b12))))) (q (q (q (q (w 0x5a40bc4139850a 0x17fc0e1858b0b0e 0x26c475d8d571dba 0x20e443887911fc2) (w 0x226c44e82df0fbe 0x12d40c38a4b112a 0x299451d8a29105a 0x11c09c8909131e)) (q (w 0x20c4cb41399066 0x26fc45d82df10e2 0x26ec2c4807502d6 0x4e44e689c3137a) (w 0x60c05e4139808e 0x1e1c3cc87b3152a 0x30f471681c3082a 0x1ef462087911cf2))) (q (q (w 0x22dc45c88bd10f6 0x3fcc5d683df07c2 0x5a601f82d904de 0x1af4360813914e1) (w 0x4e633986590d7e 0x5e639187e71871 0xd6e51d8df313cd 0x27520bcc26f02f2)) (q (w 0x5e45148a191d0e 0x287c2c48a2882f3 0x16246f989dc86d7 0x5e41b5835b0e46) (w 0x23ac05482ba82f3 0x265c4e080cb0a7e 0x310443880831ce2 0x22e445d89bf07a2)))) (q (q (q (w 0x162464c8075174a 0x270c4de89bb136a 0x277a0bcc179139a 0x29bc4e28a211bb6) (w 0x1964087813902f2 0x3f5a09cc8330ce6 0x288c534816b096a 0x29dc51a89c714be)) (q (w 0x19cc32c813914e6 0x51452941399066 0xaee52281798e2a 0x18f453c8a3507c2) (w 0x13a21adc8b710f6 0x29dc53c835b02f2 0x3a3405e41799066 0x296c01f8521071a))) (q (q (w 0x2a540a289b30306 0x1e645268e410f66 0x16542c783150f0e 0x24344a98bad1792) (w 0x2f61618a3d1326 0x29340c1c145190d 0x28f445b887b175e 0x164c19680bc86b7)) (q (w 0x2b1c1ad8bad1792 0x9245338a0104de 0x1af4360811d139e 0x196433981790d7e) (w 0x28aa05ec10f0272 0x5e478f80bd1ab2 0x2f633986590272 0x293409cc54f1cc1)))))) (q (q (q (q (q (w 0x29fc61a8baf158e 0x26cc17a8e7482f3 0x136426f852d0152 0x60c5268f470b1e) (w 0x28f40bc887f15e2 0x10ac564417994ce 0x7944d985331a72 0x2b1c5ef80f103ce)) (q (w 0x1ef441c8c4110e2 0x22e445d83d1038a 0x2a4c5e184b5116e 0x2dac6b78c65175a) (w 0x1afc360817919a6 0x264c08e89cf147a 0x11c32c8a7f12a6 0x3c605e88330ce6))) (q (q (w 0x3c40bcc6bd021d 0xd6e3e1857081e3 0x31fc1e0833507fd 0x353c6798e711a7e) (w 0x22ec41c8871083e 0x12d42c48c39116e 0x36ac6db4335807e 0x3c7a1b5c5330b9e)) (q (w 0x2ef445d40f181e2 0xe2e2c487450ba2 0x153c7da858f1fcd 0xe2c5348e631cc2) (w 0x29cc52f8a3514f2 0xf062c782ba871b 0x29a41e0812f0575 0xe344f08a790716)))) (q (q (q (w 0xaee5398a5f146a 0x3ed44f0858f025d 0x271c51a8e111ada 0xaf421a438d94e6) (w 0x45c4fc89e10152 0x14440c080cb02de 0x25e43088a4514a6 0x1fec4388c591ce2)) (q (w 0x174445b88bb10a2 0x35bc6608d190e8a 0x28d40238a79071a 0xbd45398a5f138e) (w 0x29dc4e382bb1356 0x20cc33980bd01e2 0x365c3c789e0817b 0x1d1445b887b138e))) (q (q (w 0x1d65398075148a 0x1d4575875b1a7d 0x29e43a288bb10e2 0x32bc77f407594e6) (w 0x17f403a858310b6 0x1ac406288330cb2 0x29e453b8673146a 0xfe462e4075817a)) (q (w 0x1c5452985e50356 0x29e44e3803f0a5a 0x3cba078ca3507c2 0x26ac77f8a791d56) (w 0x29a416d8fb501e2 0x19cc32c8a7900ea 0x5e405e88330d62 0x1d408e834080eb))))) (q (q (q (q (w 0x143472d4075817a 0xfe420f8839112a 0x26cc1fe803f0a66 0x12d44e7804702de) (w 0x365205ec53d147a 0x26cc1fe803f0a66 0x21fc515883d16b6 0x2f44f48c351be6)) (q (w 0x12d434689cf0a7a 0x293464380bd947a 0x299c32c8d6f105a 0x28f44e780750e6a) (w 0x29e453f868d0ce6 0x45e339818281e3 0x22b405481b9120d 0x28ac3c080951d76))) (q (q (w 0x3edc730852d0e6e 0x321c08385431366 0x2ebc44087e50f22 0x3c408b8a4d1e8e) (w 0x28f44e780750cb2 0x29e453f868d0ce6 0xe0c0a840f19402 0xdaa08bcb170402)) (q (w 0x21c43f281f304d6 0x714169887f1102 0xbac08b89e9186a 0xfc4b08a2b0ed2) (w 0x264c486895301e6 0x12d44e786c10d7e 0x37cc4f4411d94fe 0x155c6218a2b05be)))) (q (q (q (w 0x4762e7811c8357 0x42c44a85831085 0x310c5158e5b04de 0x14cc08e8a5b16fa) (w 0x20b452681ab1366 0x299c32c8d6f096a 0x273c02380750e6a 0x29fc3468673147a)) (q (w 0x252085c0f114f2 0x2cbc39b89e91736 0x1d9c014854f1456 0x1e042a183488357) (w 0x3edc29682e7165e 0x26cc0d58a4d1e8e 0x3c4085876718c6 0x19cc4e78a3d0d1a))) (q (q (w 0x1d432c8a7f14f2 0x42e2c28be481e3 0xd9c5638d0114d1 0x27e40658aeb003a) (w 0x294c52f89c7146a 0x43c3ad87150d7a 0x19cc03a87350e2e 0x409432042bb81e2)) (q (w 0x3ed216dcb2515c2 0x297a15dc0f10576 0x3e521a0ca610d7a 0x27e452981450196) (w 0x19cc38b875b0e2a 0x3c40bc82bb01e2 0x14f46218f2e82f3 0x3c40bc8d590576))))))) (q (q (q (q (q (q (w 0x43c35e8eff00ea 0x2bfc796407581e2 0x1d43b48ad513f2 0x2c1c1aa8b8481e3) (w 0x3c47da8f8314a6 0x2b1c4fc89c715d6 0x1ec56a82b905ea 0x1af403a87691d66)) (q (w 0xd9a078c7350682 0x356c6b78fc90ba2 0x1c9c39a83410a86 0x3ed435e8eff00ea) (w 0x3b744e3417995d6 0x21d43c887371c2e 0x17442c285290c1e 0x5e43b38d6f1e1e))) (q (q (w 0x3c46ac86bd15d6 0x5e639a83411f6a 0x1af415dc0cb1e5d 0x5e635e8eff02f2) (w 0x1af460c82ed1e5d 0x35621a4c07502f2 0x3bfa1c6c6bd1f2a 0x1744021838d082e)) (q (w 0x40c46b783490682 0x1af439a80f102f2 0x376c53b40f180ea 0x5e635e89c701e2) (w 0x5e45638f691e5d 0x3c403a83910efa 0x193a0bcc5fd0d7a 0x144435d841f07f2)))) (q (q (q (w 0x5e46ac82f10e5a 0x1af468c8fc900ea 0x29dc73782228683 0x88e2fe86bd01e2) (w 0x19ac13586a317bd 0x294c58182228693 0x36d44bc85d714be 0x2c2444a834910de)) (q (w 0xd0441b883b1072 0x3f2468c866b007e 0x23f44a186c30d8a 0x1af40788a771306) (w 0x3564178872d0a22 0x88e03a8aeb02f2 0x1cb435e85471dfd 0x1d40bc8d5905e2))) (q (q (w 0x5e411189c682f3 0x250c3da41798d7a 0x88e35e898311fa 0x147c670873d1981) (w 0x28d420b8a530bae 0x25419983310446 0x197c0e28925019a 0x271c02182d31066)) (q (w 0x29dc47e89430d8a 0x2bac2fe86bd01e2 0x297a111c179158e 0x3745d98921036e) (w 0x2b1c05b89c705a6 0x88c7da852902f2 0x1af40788a7715d6 0x3c406e8a768447))))) (q (q (q (q (w 0x6dc66043318d7a 0x2c24198874512ba 0x5e4563822310d6 0x1af40788a770bfa) (w 0x1cb41738f2e82f3 0x1af40bc8a690a9e 0x376c563422380ea 0x29a42be8d590446)) (q (w 0x3c453b807502f2 0x88e35e89c70d7a 0x1462198c6bd138d 0x29a411185590a86) (w 0xafa1a0c6bd02f2 0x1d140e288b70ff6 0x1cbc175883313f2 0x29dc03a87750682))) (q (q (w 0x5e45348aeb01e2 0xcc41118fb50d7a 0x376c6ac42bf958e 0x3c453b8331057e) (w 0x271a15fcac70d7a 0x254419892105a6 0xafc2c78a5f0e7a 0x3c453b8ac7016e)) (q (w 0x88c7da86bd15d6 0x2d342a18efe81e3 0x5e453480f1050e 0x1af415d80750d7a) (w 0x3c608786bd1dfe 0x3c412a417994f2 0x37cc4e7422385e6 0x27a45158287947a)))) (q (q (q (w 0x88c39282bb9ade 0x43c0788dc105e6 0x88e0bc80750d76 0x395215fcacf17f9) (w 0xaec0874331816e 0x3c459c872502f2 0x38c215dc6bb00ea 0x35bc51e865d017a)) (q (w 0x1c9459c82bb05ce 0x43c07880750d76 0x9ca05ec22302f2 0x2bfc23d8c391846) (w 0x9ce542877d1ab6 0x163c1a5827514cd 0x1afc360824902d2 0x28ac4c9890d12a6))) (q (q (w 0x19ac5268a850cd2 0x26cc13989cf147a 0x1d40bc80bd0446 0x1aec59c810f01e2) (w 0x2ce40a2416980ea 0x3c44d9827302d2 0x5e403a86bb021e 0x13c205ec0bd0446)) (q (w 0x2fe46b741698326 0x43c0788a4d16d6 0x150c03a80bd1606 0x29e45158d6f050e) (w 0x37042a1810f01e2 0x1d405e872d0d76 0x5e60788b6a817b 0x1d458180bd1d66)))))) (q (q (q (q (q (w 0x1dd42a1872e8327 0x1d435d8b390326 0x21f44e74193817a 0x26cc5268a0113d2) (w 0xbc4078857d147a 0xbd403a82eb06aa 0x38c2111c0bd0326 0xbd403a835501e2)) (q (w 0x9ce11180bd0326 0x14cc49283351971 0x27a44e786c10d7e 0x28f46b78a851366) (w 0x9cc57f876914f2 0xbc41aa8b7b0446 0x2f40c982b905ea 0x2f608780f100ea))) (q (q (w 0x1afc61a814d1785 0x254c4868a5b0d82 0x264c54281c514f2 0x2dec05e810f01e2) (w 0x64e05e8c86829b 0x64c56b814d1add 0x5b441b414d80ea 0x2a1432783f9083e)) (q (w 0x12d4299807b05e2 0x53453c8d6f13d2 0x3c403a86bb007e 0x28f20a6cb7b021e) (w 0x5344e7422381e2 0x3c44d9822301e2 0x88e17a8c18829b 0x321a0a6c075029a)))) (q (q (q (w 0x2f40a68b6b15ae 0x299a0a6c0f100ea 0x5e4139c7351a3e 0x296c08784b5149a) (w 0x3c451e8d6f017a 0x2f40788c8482f3 0xa1e6f98ac684eb 0x29e215dc2ed1831)) (q (w 0x3c451e89cf050e 0x4745334287821e 0xa1c7b4877d0e6a 0x19ac0c982bb1366) (w 0x35bc52d8179139e 0x1d453c8a2b147a 0x53405e810f01e2 0x20c0548bd2823b))) (q (q (w 0x20f443880fd1a9e 0x63c29984b50f82 0x20e16c803f0cd6 0x28bc4d28be71439) (w 0x296461b8a3e82f3 0x1cd45424287945e 0x3ffc39b8094866b 0x29e446682e7158e)) (q (w 0x28ac08e89cf021e 0xd06078807515ae 0x29346008e510601 0x3af451589b30682) (w 0x35bc54285df15ae 0x47405e810f00ea 0xc0607883350326 0x1c9c7b4855f1ec9))))) (q (q (q (q (w 0x3c403a877d0672 0xe441808741023a 0x3c47bc41938326 0x1d042a9840a8683) (w 0x26c09b8bd08697 0x177c5f985710dc6 0xe364c9895314ce 0xfe43098cfb09f9)) (q (w 0x18342548ec51f7a 0x304c00943c185d6 0x184c77182af0562 0xbac7628fbd0802) (w 0xfbe0a985228797 0x4ec0c880f3094a 0x1f4c1e584a90c2a 0x1cf41e085d90f3a))) (q (q (w 0xf4426d80a9071a 0x214442c87c310e2 0x22c445d8c2d10f6 0x229c5268549116e) (w 0x254c4c98a2b08f6 0x1d0436086bf0696 0x64c4e7834114f2 0x43c05e811d0602)) (q (w 0xc044a88d6f01e2 0x47605e80f114b6 0x9d45008f691f6d 0x99c3b39031093a) (w 0x3c408e8075150a 0x273c33583428327 0x2d342ac8627147a 0x87c4f48f6d1ed2)))) (q (q (q (w 0x1d0405e810f00ea 0x4740788a010326 0xbac3ba8728843f 0x1d4500821f04eb) (w 0x296c38c811d01e2 0xe2203ac0bd01e2 0x398c17880270cb2 0x25245df87751946)) (q (w 0x1d142c78a670e7a 0x29fc347874109a6 0x3da44f4421f94f2 0x99c4d98f79016e) (w 0x1d9c2698fcf0faa 0xae015872514b6 0x1dfc05687e91365 0x118422385910f2e))) (q (q (w 0x388426c81f903fa 0x1e044418af11566 0xf84295887710fe 0x24344a98413175e) (w 0x1a343b384d31326 0x28f2133c737012a 0x29e413383018ce6 0x14b419842678cb2)) (q (w 0xd060838c868663 0xcc44d9834398c6 0x99c4f48673147a 0x29e453f80750d1a) (w 0x2a14533802b0cb2 0xc02015c21f066a 0x29c453389cf105a 0x29e40158a7f0d1a)))))))) (q (q (q (q (w 0x1cd43398b6a843f 0x87e01584d3043e 0x29e453f8e650669 0x2a12133c02b14e2) (w 0xc065388a7f1cca 0xa1403d8fdd1ce5 0x303469e89b2866b 0x62443f8a2b15e2)) (q (w 0x273c19a89e9186a 0x1d45388625147a 0x29c46008a7914fe 0x87c133830109a6) (w 0x321a015ca790056 0x87e3b48ad515fe 0x28ac133c18913d1 0x20c4114301939e))) (q (q (w 0x105c76e8a3d066b 0x2d8402883731366 0x35d458183010e6e 0x273c5158a7114fe) (w 0xc06041889a80a3 0x28f41a5c66b1806 0x28ac5388a7f082e 0xd2e1a58a2a8713)) (q (w 0x28f42a98b4d04cd 0xaec4d98a2b0696 0x29c453f89cf00a2 0x14653c8075043e) (w 0x11141c4836b14b5 0x2544d981f903f6 0x1cdc16f8ab31c42 0x226c4f4888510e2)))) (q (q (w 0x28ac6018df31126 0x24344a98a7900ea 0x196439a8a671326 0x28f425a8047139e) (w 0x29c453f80510ce6 0x143408b8e08843f 0x21ec61a89e905e2 0x1da467b89cf14fe)) (w 0xe8c0d14267949a 0xd341da83bd02e2 0xd1c76905e2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,427444172193749217512109798307643250638869),(1,75264487690070076918521981),(3,234972470026251241507785255614542907455784168672247812),(4,139101912670389),(5,968378385838825631),(6,9187564039926101582008),(7,136903023509662),(8,16980582641),(9,13825851550),(10,981874339568910491),(11,981891931754954907),(13,29319808815912930834153497),(14,382846104058011673),(15,49186790679983134944862617169488543768),(17,188186834760201105790816354310),(19,140754200305865),(20,1121520016569147575),(21,14020647024283574321237),(22,1153058409979584713),(27,869297544701984918),(28,873798943896756375),(29,1121515618656297053),(30,616561847342982541223973527705),(32,12396644407632502292552),(33,1245321),(34,136905372401845),(35,1638537),(39,15089778950057228369924),(40,626472924366164555016854741118),(41,121),(42,136905372377213),(43,3434418217380709389604490785230611569684037636),(44,208915598417965),(45,457394001761455872600189615078820624539673),(46,9298167940976811278509),(49,13691617436),(53,1648379043718709279),(55,1117009269243445337),(56,7160314572321919689082770851299413),(57,9445818463005819003055),(58,136905305702511),(59,959373385405841557),(60,9150665994297548857451),(61,1139547610493231285),(65,1062216933176151804825752117273),(66,229255154270244),(71,7822248249101296885912),(72,878300893853974677),(73,4612172464366111072297),(74,16711630906),(75,13020446739),(78,16107110512),(79,968383334245195959),(80,7822248249100961251479),(81,116558635663509),(82,106663500800151),(83,873787398487720084),(87,170159961037239700674133249156756889714692),(93,864744461145137216),(94,1121528264315822191),(95,873797844385079445),(96,959373384130699413),(97,1153044664272191577),(98,129758010237125),(101,136903627563161),(102,563009334029025316),(103,8228216240208503824550),(104,968380035039019167),(105,1085476372988846238),(109,75264487721594174664409269),(110,15704498285),(111,9187437917694850408601),(112,132505581199513),(114,7822320307245962952831),(115,1044953324003516599),(116,968380584794800279),(118,1117009267968376921),(119,963875334557728919),(120,1121528264315101295),(123,8228216240208503832759),(127,855784545655660693),(129,65591236305604590248927385),(130,7932969250889076621465),(131,9187559536327413792921),(133,102767550005180365070360661),(135,1966192),(136,1013431976378949785),(138,1135030266232471725),(139,5192923328738520218468263082238104),(142,1121528264315895919),(147,7158160948402228273300),(148,1715930838635814953),(149,911162256921007630817715363881),(150,873801142920011931),(151,37783101241495719929880617),(152,93091900179186579851739161),(153,7933059332228681064584),(154,4612172441275964235802),(156,1121520016569147573),(158,9187564021779192610869),(160,4612100385330992422953),(162,9187559536327413899464),(163,130857454461103),(164,105563922063512),(165,58035080853985156806746197),(166,75264487762131518240596079),(167,5192891137763731926216213077229725),(168,8264970106869923430552),(169,9187442419645075972248),(172,623997043697212405267184165000),(175,4612100382582213353508),(176,84628312650745602659000328),(177,1459212463790161989),(178,127555698352294),(179,309519166034519324153791078441),(180,8154433775210545561748),(181,1711436585461620827),(182,15385413319319394017384),(183,9187446939737377677448),(185,96718677547956825762471968),(186,119857237680279),(187,1008923976489754678),(188,58490372745425529627051006022365413462),(193,9187559536327279575222),(194,14061363867949986099722710471622631967705404708724207379333124),(195,111225344855139287552237609),(196,4169459615445604016169),(197,106389051217826065684865049),(198,1121528812662169753),(200,10625612834976808796184),(201,1121528264315076719),(204,1715922041469313097),(208,864779649745649816),(209,76473745578086434208088216),(210,75263491471295810448326804),(212,693273021504083733080027897864),(213,5132066191873373227161853975142441),(215,1896038535417593891),(217,1400997),(219,16711901242),(221,594281344819616400200514977928),(223,534983033636285438063211416663413510684676),(224,9298239982625514045499),(229,11544076450),(230,12080947362),(231,9187437925391364694169),(234,136905372737749),(235,38387564218860326925877289),(237,8670897560632144715934),(240,100067236438178),(245,633900563679300876771055591509),(256,77380587588807590004826272),(257,6004083501092701505793779365650440),(258,534854479798351159825108500631),(259,9187564034429348749493),(261,15121510078609214046209153087049875460),(263,1085496718383489200),(265,4787228079226556299447896886321314),(266,4612100385330925314089),(268,563012082002894916),(269,1013428126611857561),(270,1121502422705283236),(271,626472924366164550618069860478),(272,959367338091905177),(273,1121523864859844761),(274,130870204740245898366631972),(275,72846562344937562891092139),(276,8634058117330259861685),(286,844306542110895086072894922777),(287,3657616252251364871713839203666650800757186568),(289,1117010369560379481),(291,11544092837),(292,1135039060378632245),(293,869297544702107805),(295,1630372891680661578),(296,15570706607),(297,9445818464107209810121),(298,1135039060379074686),(299,15570690219),(302,131405465510039),(305,65289853454970968830312599),(307,8539520916061719367979366318170196),(310,96718677764131257546375213),(312,11216124826914795126824),(313,76469207107028868422828105),(314,1121523865665151159),(318,105564995961004),(319,130856313708710),(320,1121496924677111869),(321,65289927250953363277414549),(323,623986465153501310516911079510),(329,37782510914144219571716121),(330,42706337999774370625341939556766113928),(340,75263934206669876119150740),(342,1071965575784620183),(346,1139534415615500477),(349,1121523864859762841),(351,814598701841399866254252359688),(352,100067638714425),(354,9298280541962208985269),(355,100063678832697),(357,105565331071033),(360,77380144655275690619691168),(363,250477898413390881660391031390082632851497),(365,126037305911852929643094084),(366,1589824000950444105),(367,75263897371727973898723464),(384,913664128461906171837857210393),(392,106390158035979637269012512),(396,118779765975004035110010884),(397,76171182081803196117499977),(399,6490925734386287186057427394478139),(408,3984965141016653242393),(410,794821884690509665447541284889),(412,140754200207561),(414,77378779596215884910428319),(415,72846377827951733141864608),(416,9187559536326407012505),(417,9335174029560744837273),(420,111225787599524400567001129),(421,4320628652638224163797093373517849),(423,1139543211641413805),(426,75264487753119371250639000),(427,864795044787560597),(428,1135012671898730676),(429,1860038329325281306),(431,1135019818925662388),(434,96717644530287048156061721),(435,34155733495851972295204889),(441,105565600006207),(444,927847638459932830),(447,927847638929727662),(453,314474553079800149736623251481),(455,41210611604508805778773278520133484570),(462,2576145823432338721195319038910489),(463,860291443482411160),(466,14020390286112150356027),(467,75264229323048209081565344),(469,1157531219791372454),(471,1121513417418907801),(472,32154251543938362779916461161019725520770653274116),(473,70729982731733151656034388),(475,72846082585455016682127541),(483,1896056129751384131),(485,9187415407943923278007),(486,1135030266030440541),(489,72846082657525256110481568),(491,254426609642326730393683722865885989214686525366779908),(492,11363577186163292930067),(494,12544348968460132917321),(498,1139534415213011092),(503,75263528346769559357948052),(504,112163609419970),(506,1121517267789979801),(507,77380144655277889911382176),(513,594279229125663114352330514581),(520,1135026961187086431),(523,75264487717090575037046920),(524,9187523507530461880503),(525,1121524415018467525),(529,557140121178950016089791701152),(531,633893310345870262656795377840),(533,7140101456227233525095251621126152),(534,1121499673590669460),(535,1711436585461309493),(536,9150512907099087233144),(537,8560262144832692625603),(539,8560221608037529976968),(540,136903560470709),(542,1603350193800650829),(544,1013431976379195599),(554,1080981565830078559),(555,89464347867013006103986184),(561,623994323281919205755052318772),(562,871539107576431130094172905503),(563,111225787599531549674766384),(565,14020606462196490149980),(566,16913465468),(568,136904298733721),(573,1135030265627787357),(580,55834228730646468823265333871926345736),(581,136904768676041),(582,1121500773102297254),(586,72543851184606650820034760),(587,9445818463006825767088),(589,15570952395),(590,139104932864201),(593,127558315786431),(594,64079931439102270479769708),(595,841863307161880392237333520437),(597,136905372631221),(600,34156102444240946027896857),(603,9335065933273479258269),(604,14462751801482010001480),(605,1008923978503487577),(606,240188780772721990179609911321),(610,72846488485888830205403332),(614,1080978823360118984),(615,954873082366664793),(616,1080987069898653896),(619,9150449850652828827709),(624,1044957723526545559),(625,819754098428944425),(627,4612172464367923011625),(634,636377653938227529931797471385),(639,1067474072463122637),(641,64079857665652720193962135),(646,1139547609419489461),(651,792345705295317284858444283964),(654,1117015867253227609),(657,1121502422235365524),(659,1117015867118518361),(663,93095110214396580750360629),(664,131955757670512),(666,75263454559797112944894104),(667,13134644789265473904681),(669,102766959772475378675720260),(685,72846082657517008967696537),(689,42540326499454122751438858546780045464),(692,8265123246297402040404),(694,9445818463007429484711),(698,864779649745617045),(700,67405695090314492063023299),(703,11584848046354197815322),(715,1080987070233444447),(717,1153058408234492057),(721,1947341606001797778061369811271684),(735,139103053717676),(738,563008784273154093),(740,633898146196754205558101770392),(746,12986944724889437282336),(751,123159933796447),(752,12544470563999998976040),(753,11364014103497338716214),(761,37782326356634788933599264),(762,5132066188847848629388537668214836),(764,1013431976379097238),(765,65894279489263848013889556),(772,959370087005331609),(773,3579051196403711025177),(777,113262651236535),(783,1121523865665396945),(784,1013428677844066463),(785,1121528263040639128),(790,6004229619125021121409937446346788),(813,16644964457),(816,2031742),(819,959372836119945369),(822,64079857665652720126951576),(841,9187451444438664585364),(846,7140002459412134551400249712877592),(847,13134590733973237112873),(852,8892389116998416171211),(853,132507057873052),(856,138554573168874),(857,3121521),(858,131957302050973),(859,138554371817629),(869,105565331324985),(871,132507192090782),(872,7464421968192137669240746486276137),(874,16175194270),(877,1013428677709832349),(893,633901773564603450789400608949),(895,1058459173606678686),(903,869298094457921700),(904,918840439138066596),(905,1121528812662235329),(910,136905372819654),(911,623994323983093685673897484412),(913,60453375341172422855163976),(920,1121523865665151129),(929,136905372475576),(933,75264524655613615191072822),(934,810731503931039785),(939,123710025162926),(944,309519166034519324155938824265),(946,14362869824),(956,8265105231898758324310),(957,75264524655613617875427382),(959,14351864145614343290884),(961,77682782190781337263743168),(963,14794631044877875544068),(964,9298167925029462835233),(965,1896066026564132884),(966,3136275288292529184809),(967,1603340847951552553),(968,3547457),(969,3383611),(970,3252489),(971,14315015698961427202052),(972,14499483139698522718212),(973,14610163604140780027908),(974,14794640053176776130566),(975,14942204997467551956996),(977,14351918195407746891782),(978,579387977797812130688010534940),(979,254427066361588396300845661517396213053130167845699588),(980,15680214383551335211049),(981,3514715),(982,3547417),(983,3547451),(987,102265185853589),(990,3449113),(992,3514649),(993,3383643),(994,3186971),(995,8191327264457878782105),(997,3416379),(998,3416411),(999,959378882964062357),(1003,3186987),(1004,968378385771700377),(1005,8892393616749081665711),(1007,3449129),(1008,2576175538828431410424475598225433),(1010,3547433),(1012,1153058408905482393),(1015,4612194982365993017412),(1020,3416373),(1021,3449141),(1024,3547445),(1026,11585118262331840045098),(1027,533617251951746088415985527143536703905817),(1031,136905372475575),(1032,1121514519010189381),(1033,59157542287310640247486204246695157828),(1035,4612100382032457539620),(1036,138546787524713),(1042,9187564043775398912153),(1043,93091900048575592447320089),(1044,119854351589466),(1045,258937625890162415602954175163537931741801187295412228),(1047,3187015),(1048,1585390220445679633),(1049,138554573144173),(1050,72846340889414943320236183),(1052,3449161),(1053,3481929),(1054,3514697),(1056,3187019),(1063,1878051628054650948),(1064,3449173),(1066,8892344063958369992840),(1070,623997044287548749672542036149),(1072,7896161336631934255190),(1074,9445854462657792835608),(1075,132507124752585),(1080,3514721),(1081,68010010345082981123899542),(1084,106389641527148872808964169),(1085,3449189),(1086,3136275285543548690457),(1089,3383659),(1090,3416427),(1092,3481963),(1093,2974043),(1094,3187055),(1095,136905372737689),(1099,13614134027244725272656),(1100,1153058409979322521),(1103,9445854489604284489881),(1104,16644489343),(1105,2031798),(1106,96717644530287597978984473),(1109,94909827262544455701856282),(1111,38386973733881190879141913),(1113,126039704141764825082331240),(1114,1121514519011049567),(1119,3137905),(1120,136903694819512),(1126,136903493492920),(1127,76171514195251916160008319),(1128,8892393620598513213598),(1129,1121520016703365303),(1130,4612100382582213353492),(1131,123159664648288),(1133,1121528812662096025),(1135,633893008114343298656281952408),(1137,58337681405931764137042069),(1139,7464521016093097188125774514569320),(1144,968378385771577503),(1146,139101912703165),(1148,101167217787028),(1149,139104396091548),(1151,74961665957369359715467414),(1152,1008922878186553433),(1153,77379554490087315307069596),(1157,11363757331797856657449),(1159,9335137999663073337517),(1160,122060220833993),(1164,864793395117137981),(1166,7600927854263769931926),(1168,4612172439626495467540),(1170,4612194957624632320041),(1171,8892344074954492879025),(1174,4422095186340148551044211126485077),(1176,118761551593629),(1178,93094003535885933092470838),(1180,792354167776207731088125501464),(1182,1135019818925662394),(1184,1117015866313211993),(1186,8265123229802445840438),(1194,136905372393653),(1196,96718677547956825762406441),(1198,1711436585125765173),(1200,34155733495842075348115481),(1202,9298140914429498990656),(1204,911162256478263255050549272617),(1206,810737553594581141),(1208,968374537346662553),(1210,732891938021772498227228344345),(1212,106390158162085375443140688),(1216,31434580359941347860717604),(1218,6004217237003623016413474997960729),(1222,138552827437180),(1224,16913186940),(1226,225331686654209989168158941192),(1252,9298240000213807407177),(1341,131407411929239),(1347,107601777508084738412945472),(1348,116560312827941),(1350,972895730301067417),(1351,3121509),(1352,196271215050844),(1354,14462598659850004201478),(1355,1582191371073917402547305542893572),(1356,1008922878186094661),(1357,123709958054089),(1358,1711436585125814325),(1359,1711436585461358645),(1360,71334925378498971968291012),(1361,139103322218668),(1363,4612172441275964235818),(1364,3481957),(1365,8264952076524132671509),(1367,16040943774),(1368,1630371791967707210),(1369,1630365194897940522),(1370,3320792278522405650501),(1371,1342104578082299938),(1372,1121518367436087446),(1373,1603338647653392420),(1374,11363757331797856657444),(1375,136905372737752),(1376,136905372737751),(1377,1121496924677259414),(1382,1121528813937238197),(1384,118211795820694),(1385,1153058408301600951),(1387,1139547610493231287),(1388,1711436584387829820),(1389,3023129),(1390,3383679),(1392,3416405),(1393,2793801),(1394,1535779156154605642),(1396,119861129764954),(1398,113812339941562),(1399,1139547609419489464),(1400,3514709),(1401,58033051441885882312204330),(1402,117657945759768),(1403,14362542104),(1404,1441187619047669777),(1405,869299193969549462),(1406,1153058409375342773),(1407,1153058409375523029),(1408,1153058408234655928),(1409,1121523864994226360),(1411,1121523865665331393),(1412,3416445),(1413,122060220686486),(1415,12544348973408136634373),(1416,12544177830024219893785),(1417,127558315720862),(1418,1121500773102297238),(1420,89766579425514300381888520),(1421,15906152610),(1424,1044953875235848390),(1425,113262516822174),(1426,3416421),(1428,1013430327178879126),(1429,1153058408301600949),(1431,1153058408301519029),(1432,140754200436952),(1433,136905372664001),(1434,1711436584052023349),(1437,1711499815500619836),(1438,869297544769233046),(1439,37222805972195599452026996823521927188),(1440,563000535318700073),(1441,56826302738915409391165513),(1442,106390158035981836895903769),(1443,812120101421548119098948657177),(1444,210563725328420),(1445,869295345544478868),(1446,1121523865061089461),(1448,1044958823105355971),(1449,140754200231993),(1450,2031830),(1451,106389641527148872540430368),(1453,1139547609352380569),(1454,1153058408301502617),(1456,1121523864993964185),(1457,1004407182790541471),(1458,15570165799),(1460,446499651663586309747575408240502736494600),(1461,9298240000219713962110),(1462,13288464423),(1463,132506722164943),(1464,77380144799410672119767247),(1465,72846082666534654589804701),(1466,1071984268153381022),(1467,1139516820879220884),(1468,1139547060199948383),(1469,16107765865),(1470,1121515612683288660),(1471,693273021061307823869334331412),(1472,968383333573910686),(1473,109959619354665),(1475,8892344071655152599094),(1476,14020390289414376366172),(1478,8781713157804114108586),(1479,4612172460519766843466),(1480,1085495068445040835),(1481,106115154305177),(1482,1085495067370872990),(1483,1387155418031398937),(1484,14093884489946221781051),(1485,3984825518432148955177),(1486,3984965141015310966809),(1487,57491281268285738268900803298793144324),(1488,13171389647628798599236),(1489,16711868617),(1491,762638771867976949219611312224),(1492,1711436584052072501),(1493,837759151493054619),(1494,208915598762076),(1495,1603343596932210761),(1496,117658147291287),(1497,4612172457220829257748),(1498,1008923978503880793),(1500,7971749568271073798052581579292676),(1503,114857251103395487124193406),(1504,114856808354504021608505404),(1507,4685981960308554997801),(1508,208915598762044),(1510,4056957323861153166667533571760153),(1511,1531272257522442260),(1514,9335137998564702724284),(1516,1139533315634217118),(1517,208915598680141),(1519,111225344855152483302449200),(1520,111225344864161882050404425),(1521,1121499673590669476),(1524,106389051217826615239647257),(1526,127556637876387),(1527,130855172759715),(1528,106389051217824415880568857),(1530,1531274456747122761),(1531,111225344864161882050142249),(1533,106389051217826615440973849),(1534,732894659248564768110910160904),(1535,67103352950426298599358622),(1536,981901275455823965),(1537,7464402141204233079512767224422441),(1538,8302003213204337139848),(1539,1121523864994128056),(1540,1121514518675529864),(1542,1139547608412856473),(1543,4169401061505434820681),(1544,118761550553109),(1546,968391031162069145),(1548,1121523864859771033),(1551,208915598811228),(1552,115154021637421513050734600),(1553,3121505),(1554,89466598585973777509982233),(1555,37782510954696409776357408),(1556,129207046365350),(1557,107900466575600955592835080),(1560,13134928556726881714280),(1561,29319919527918514207105049),(1562,1603343596931948585),(1563,4612194975768721924169),(1564,1711436585461702748),(1565,999917878961758361),(1566,111225344855152482161532969),(1568,3481969),(1569,1139547609419489463),(1570,3837337146881521254436),(1571,1117002666804420677),(1572,1891580569146892341),(1573,8043757814362546061384),(1574,128656686538949),(1576,1896132004778328117),(1577,1121517267924459668),(1578,31435650392708558057021481),(1579,1153058409979502793),(1580,1531277205794627657),(1581,1589821251902939156),(1583,4612194975768654815305),(1584,100616455331999),(1585,1139547610023387289),(1586,623989487689078009603010781257),(1587,963880281621340245),(1588,195720318353413),(1589,12544222869869724082244),(1590,1004408282839204014),(1591,923343489412317364),(1593,2842939),(1594,1004423127856865454),(1599,1585320401323098129),(1601,14362787894),(1603,1753270),(1604,13577312605488510672937),(1605,37783101322573159686864956),(1606,37783101322573159686701104),(1607,72846562326919315621159088),(1608,1058459725174702275),(1609,999917878962151619),(1610,4612194985665400111152),(1612,1711436585126076507),(1613,911194598896415792623338029136),(1615,14020088508102268952667),(1616,77379554359468630784475293),(1617,1121523865665151157),(1618,1711436585461702716),(1619,1711436584387518493),(1620,8781650096414483144906),(1621,77380144799411771899748512),(1622,116560447397972),(1623,1121517267924459716),(1624,633898146602654643219580125360),(1625,41210956487186993291531205094705529025),(1626,111225344864155832655814697),(1627,9482747959058328117411),(1629,1121502422638174372),(1630,138554169606253),(1631,13135135692071627456580),(1633,106389051217826614904102937),(1635,1139547608412856501),(1636,122609439637699),(1637,7379562404181669642273),(1639,963869282814124084),(1640,614074481177551579073395228692),(1643,9335115474518916210876),(1644,959372835851509917),(1645,9335115474518916210869),(1646,1387144423317872681),(1647,17780270328602092265278209970992627716),(1650,1153058409375260825),(1651,117661972291668),(1652,14363033684),(1653,117659824807988),(1657,99139296414993015154343943),(1658,72846082535912671599263897),(1659,1153058408100274329),(1660,8265105225301822791752),(1662,1153058408905498777),(1663,1153058408100192409),(1665,140754200436920),(1666,21103076649220553042591711637287256068),(1668,1008921229187940551),(1670,117659824218164),(1672,119858982281306),(1673,8043645209528924586047),(1674,1715930837360910377),(1678,940910600448620944269822558272),(1680,11363460092572981370921),(1682,968380035508920473),(1684,8560298176378960519369),(1685,106390084249006641569701961),(1687,99139739528663951160713233),(1688,999917878961954969),(1689,999917329071923353),(1690,126038486647588832982507556),(1692,54504960150233189029299359746003116057),(1693,684593876161593365),(1694,12544222869869589602329),(1695,106389641527148872808865817),(1697,1603328201487360036),(1701,132506923630790),(1702,29319808815912930834194457),(1703,812120101089506725772176728089),(1704,1121528812863496375),(1705,9445737374571684036767),(1706,53175285961234361156121588086444720160),(1709,140754200223945),(1711,105565196328985),(1712,10920940896786378424337),(1713,1085491219684516042),(1714,105565197107257),(1715,1067465274222354596),(1716,118210990366873),(1718,1121520015226871961),(1720,132507124818121),(1721,954852741670437013),(1722,14362787966),(1723,11363577187812560371741),(1725,7896161336631934255231),(1727,77380144848956864553558189),(1728,4612172464366312456228),(1729,14056855885013754511392),(1730,990909029500231833),(1732,792320012116377257676477235225),(1733,792319407653467451461401509913),(1734,123159329726664),(1735,314474552489432264189546004505),(1736,111225861386504544165683241),(1740,98966449619093),(1741,10920940896787183771655),(1742,633897843965299307398567567519),(1743,130855172759727),(1744,12986944728738331992096),(1746,812120101089475198925517692953),(1748,12765583799854018551837),(1750,96718751479049958145302553),(1751,959372836052836505),(1752,128106796474565),(1754,32154429971678521008880133346533593942607945318404),(1756,96718751551107552183230505),(1757,2892123),(1759,136902688047257),(1761,309514329740868485289634914357),(1762,111225787599531549472956457),(1763,138550545711141),(1764,112162871140533),(1765,4612194957624430895129),(1766,67704458093397199582306329),(1767,1896051181210738729),(1768,990910129816936596),(1769,990910129817329860),(1770,8264573737320250253337),(1771,13624737989),(1772,990910679573160136),(1773,563012080190791721),(1774,194072191795292),(1775,37782916796577930048897104),(1776,69792339663148629916429328440216387588),(1778,792320013149539043741066928153),(1779,136905372663992),(1780,76171181973666219808227413),(1781,1116998264529788969),(1782,1603343596932366404),(1783,76171181973697008147112021),(1784,50516667710399487297460785818942865416),(1785,34156102444234348421357609),(1786,1139534415280119956),(1787,1896063827339411476),(1788,1333164452727947281),(1789,1657386792662138897),(1790,954870333856481429),(1791,11363577184513220182041),(1792,112163609436357),(1794,83419239239165634297397269),(1797,13577366650333441097808),(1798,1121520016770474167),(1799,13577366650333038247984),(1800,1121520016569147545),(1801,1004412131129745566),(1802,810733705035440277),(1804,120960573808661),(1805,12101964889459450740753),(1807,132506923630758),(1808,1630365194897940554),(1809,9298023806544864845878),(1811,208915598319661),(1812,633893310309008307953239031960),(1813,314470926191660839755829436457),(1814,96718677547953526690521113),(1815,130857454723267),(1817,187475122028636),(1818,1896074823730634793),(1819,107603253436809653315608630),(1820,12544200349122673680409),(1822,12544222869319833788441),(1825,76473450493255292561400001),(1826,1013430876867567764),(1828,1724175665335251888982071854546948),(1829,1603338646848036900),(1831,633893310419711282147162030256),(1833,70729539622513584313401397),(1834,3984965142666726154260),(1837,911191576139500691448631492712),(1839,594281949282535213060122656853),(1840,1121520016770474165),(1841,1121520016703365301),(1842,14020088508102268952661),(1845,132506923491529),(1846,1711436585126027349),(1851,136905372737737),(1852,1603350194002133028),(1853,119860459299015),(1854,117572721930475793989894150),(1855,1071965575180566690),(1856,1630372891680661546),(1857,1603328201487458345),(1858,1121528811856863385),(1860,1896084169781215268),(1865,114857251076350799212691581),(1866,14020088499304699224117),(1867,869297544769233062),(1868,1085495066834026654),(1869,12544348970109601751060),(1870,15034138720),(1871,1711436583985127484),(1872,176480005750844),(1873,37782916652445147639250992),(1874,309519166034519324153791029289),(1875,7822248249101095469207),(1876,123709890928812),(1878,968380035307593881),(1879,13577884571437414318145),(1880,8781650096413811925175),(1884,1711436585125814331),(1885,89464679944441726964629529),(1886,136902688039065),(1887,8302025742198999892116),(1888,819742003801809045),(1891,37782916841619424216260676),(1892,314474552895283151809292992537),(1893,14020606465495427686492),(1894,1121528813467656393),(1895,4612122917623384416297),(1899,132505044328614),(1901,1711436585461358651),(1902,96718234970215894479085593),(1903,309514329630070912962005499929),(1904,1139547608412856504),(1905,104465954169007),(1906,2535581007550171788187153308540976),(1907,14020088508102268690485),(1909,1121518367436087494),(1910,1121528812796453057),(1911,19647332235249631598346276),(1912,959378882359926933),(1913,112163139592373),(1916,6936804533563573944468),(1917,3121433),(1918,1878069771338784859),(1919,128657222787178),(1921,1445691218473689129),(1922,8191322743263447990422),(1923,864795043109781656),(1930,72846082657525255842046111),(1932,131407411396759),(1934,927847638929694901),(1937,1121520016636420289),(1939,9150395774467387613225),(1940,927844338582708382),(1941,14966972582),(1942,128657222615095),(1944,878301993499820183),(1948,25692367184212046687674409),(1949,14362337320),(1950,1080995317913739438),(1953,1121520015763841205),(1954,99517682000020),(1955,116561655349317),(1957,1121520016971964612),(1959,819738698890780713),(1961,15033876576),(1963,202867143933988),(1965,8265096218104246026293),(1968,841859680089273640421207572533),(1972,1153058409375260853),(1973,4612172464366312497211),(1975,72543814219041664083558485),(1976,594281949282526205865230188608),(1977,6490925730759509727213542756122683),(1979,1441187618913452049),(1986,1121528811856789657),(1988,16912924796),(1991,1080992565644075062),(1993,13577312605488443564073),(1998,107603253436822849469349984),(1999,114857251076368393546211388),(2000,968387181864665239),(2002,109963377631304),(2003,77380144848956864553549996),(2005,11363577188362316185625),(2007,9298113886233860178044),(2008,105565330792512),(2009,15570952358),(2010,8855491114250145751124),(2011,954873084246163582),(2012,881484037510898850352746635300),(2013,115158080425546727216054357),(2017,127557174812830),(2018,9298167937128117297245),(2019,136902688120985),(2021,1121520017173307599),(2022,8855337958876459474997),(2024,15571083471),(2025,1121528813937238199),(2029,125732454690528032258007081),(2030,136902688022681),(2031,524947030032216301592709414996),(2033,594281949282472158268970844254),(2036,1139547610493493464),(2037,2292184664666226742820971223621673),(2038,9298240005718681542853),(2039,123159665098848),(2041,563012082002853929),(2043,58033051536462573998637109),(2044,19647332230746031970975780),(2045,19647332230746031970975785),(2047,4169446081556575068201),(2048,1135043461243666541),(2049,855784546662342809),(2050,138554572120104),(2053,13135135745951388278880),(2055,1896077572711293001),(2058,38883975668148685651040470118590586939),(2059,1117009269243183173),(2060,114854815871939288167710774),(2061,114855996481574404088496218),(2063,130305819451548),(2064,31435465907253422116479017),(2065,1121513418157105309),(2068,1135030266031145053),(2070,1896084170183450665),(2072,1139547610493493461),(2074,15771615356),(2075,8456151077),(2079,8265123229804727623734),(2082,7139962842307603423298379156488278),(2084,136905372737717),(2085,1135017065582338117),(2086,102767992727026588623478804),(2087,1135035763588440154),(2095,16912449591),(2096,114857251031329648493436988),(2100,136903762026678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472821 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35e06c80d7152d 0x35c52d8b7d0a15 0x7bc06a83f9035a 0x20f43f28185083e) (w 0x71443f88810f82 0x68c4f482d3186a 0x1114130826504d6 0x2acc71086ed088e)) (q (w 0xfc1338887112a 0x1da467b89b30a66 0x28f425a868d043e 0x14432c8673139e) (w 0x254c53c8a7f00ea 0x29c45268993121a 0x1cb2028c73514ce 0x13ac74980c505ea))) (q (q (w 0x2eb4533858307ea 0x2a1453886b102d6 0x155c53c8a7f00a2 0x5b206bc02b149a) (w 0x21ec61a89e905e2 0xd2c5f088951126 0x1cb20c2c65f0d1e 0x2adc17e8bbf05e2)) (q (w 0x1fac4228449000a 0x1e7c02784ad1456 0x371423386e91912 0x220c4498ab11566) (w 0x31431e8877164a 0x28f42a984eb07a2 0x16744e7865f030a 0x2eb453385830b3e)))) (q (q (q (w 0x243403a86b102d6 0x1a3c5388a4d1326 0x29fc0158051150a 0x31606b89b314f2) (w 0x20424c80191cfd 0x11dc2668db107e2 0x1b6c275849d1c52 0x2cbc73085b51fd2)) (q (w 0x2934062854f0ece 0x29342a78b5d0056 0x35e06287670056 0x220440090370519) (w 0x13ac05483d10c7a 0x16d439582b91bea 0x153c3b387270cb2 0x293406280d713d2))) (q (q (w 0x29e453f868d0056 0x1dd4013818281af 0x27a47738a2b0052 0x29fc0158a4d018a) (w 0x61606b8a8514f2 0x224c459843902d9 0x1d44e78eaf0cbe 0x1a340c2802b149a)) (q (w 0x2a145158a7f14f2 0x3142a78e6101ae 0xae0c2802b149a 0x31653f8bf71455) (w 0x35e53f8be114e1 0x16142b885f50bbd 0x22c43e18a7100a2 0x264c0fe820b050a))))) (q (q (q (q (w 0x388422389530886 0x2acc0fc873514ce 0xac45c888914fe 0x1cdc04a807514f2) (w 0x61624e8051921a 0x29340a281ab1ae9 0x1440c28a3d175e 0x273c01588b710f6)) (q (w 0x14653c8a7f0d1a 0x4e473085591e8d 0x157c21589b2830b 0x11ec05788c10a22) (w 0x264c4868953149a 0x58a0d1ca71150a 0x68c2698ab51056 0x28f40f381e5095a))) (q (q (w 0x29c406b84670dd2 0x32ec04a81fb030a 0x6e40de81c308be 0x31473c8cbf05e2) (w 0x388432f8051150a 0x1d44e7868d1566 0x24344a98a7914fe 0x22dc3de887b1326)) (q (w 0x1f0c45c88891882 0xac45d88711162 0x31643d8c3480a3 0x29e453f802b116e) (w 0xae4e7805113d2 0x512013c775004d 0x1ccc01540519746 0x321a0b1c01101af)))) (q (q (q (w 0x27a47ee8623169a 0x61673b85590ce6 0x9243988355190d 0x39dc2ac86731fd2) (w 0x106412441a3830a 0x19cc7f481850346 0x38a20c2ce770ab2 0x1cec01541a38b66)) (q (w 0x3d3c49241ab8dba 0x39847068e1113d2 0x153c0d58095139e 0x39ec1158688835b) (w 0x16cc14c8d670406 0x6e416c803f1d52 0x18b40c389b309d6 0x1aec3ef8c4101be))) (q (q (w 0xb9c59788b71172 0x70475c816713d2 0xac0d68a2b0492 0x273c335869b0e82) (w 0x2540c286dd147a 0x61e7a5854f0356 0xd741158d670d11 0x69414c80c9127a)) (q (w 0x360435d81b901be 0xc740b389e905ce 0x6b451582490382 0xac0c383d11bae) (w 0x273c335869b0e82 0x2540c286dd147a 0x20e45b441878356 0xb6445b86bb0fbe)))))) (q (q (q (q (q (w 0x28ac1378eb902ce 0x129401f852d1cc6 0x28f44e7866b1366 0x6147a38a4d012a) (w 0x69636e8185020e 0x317c2c7873914cd 0x61c52681a514b6 0x28f434d802b0356)) (q (w 0xac81a81850dba 0x12ac7db41878dba 0x6142ae818714fe 0x61c53f87711662) (w 0x68e26381a2830b 0x61c53f81d50309 0x4402a8a84830b 0x69629e8de6830f))) (q (q (w 0x61c0d28b3305ed 0x173469f41a58a7a 0x2a407c80d50a12 0x21bc20683f109e2) (w 0x107c41f883b0f5a 0xfe40d28a7f096a 0xfc0c28a710a66 0x2804164853d147a)) (q (w 0x6964e78b831366 0x3bac285817d0409 0x380465741ab8a7a 0x6960d581a50b06) (w 0xac39c87330799 0x3f40c78a2b1666 0x2a420e883f0f5a 0x160c6578c5307a2)))) (q (q (q (w 0x29c451e89b30a66 0x29fa0d5c3f90a7a 0x28ac2e68b331a7e 0x3f406a818f0a12) (w 0x2a43d6886f01f2 0x1074629883f1076 0x26cc29983d108fa 0xfe429e8a71147a)) (q (w 0x12d4610816a81f3 0x70629e8b32835b 0x28ac10a805513d1 0x299c0d68a7f0382) (w 0x32bc2de85ad150a 0x14cc1fc81ab01f2 0x28f401f818514e2 0x2e0c4d98a010592))) (q (q (w 0x1a4a07cc1a5139e 0x3bac285817d1d82 0x3e629e81a501f2 0x63c07e8efb1751) (w 0x2a145158d6513d2 0x14cc00881c112aa 0x26cc01f818514e2 0x160c07c89cf147a)) (q (w 0x14f427880a9195e 0x2a1433581ac834b 0xac39c8a670e66 0x14cc0d281ab94fe) (w 0x26cc01f818514e2 0x6961fc89cf147a 0xfc53885330355 0x21441b41ab947a))))) (q (q (q (q (w 0x27a45c181c5083a 0x29c429981ab12aa 0x28f44d9803f030a 0x6941e883f9139e) (w 0xb6407d408581f2 0xf346ef41a5831e 0x367c0748c750d36 0x2a1425a8f1917de)) (q (w 0x35443b48a7f0056 0x29c451e853315a6 0x14f428580eb030a 0x29fa0d5ceeb0b9a) (w 0x3a4a0d6ca7116ae 0x2a144aa866f1a96 0x2c2443681ad0022 0x63c0d287bb0f7a))) (q (q (w 0x3542e681ab1456 0x3e4042850b1dd6 0x61453885330a7a 0x273c51e89b3007e) (w 0x6f424887a6810b 0x3b746018099048a 0x3f40b08bfd1d76 0x225434f81a9034a)) (q (w 0x2b843d687e50f22 0x20dc41f8839164a 0x12d47a389611a9e 0x24344a98a7f0cd6) (w 0x28f401f85331326 0xb64538818f149a 0x52a04cc9b31456 0x2a145388a4d0956)))) (q (q (q (w 0x6144e780990022 0xc8c46a4099810a 0x2140c28b6a81f3 0x58617887428297) (w 0x26604c89e90296 0x26207cc0f90129 0x26604281851eb6 0x3d1c62c8ae31a9d)) (q (w 0x29fc600866b096a 0x293404c80110e6a 0x273c4d98533010a 0x21651e818514e2) (w 0x19ac29290210be9 0x28f42698f47139e 0x4453f818514e2 0x26439c8c008133))) (q (q (w 0x61453880110056 0x40844f4409989a6 0x2140658de9058a 0x3d1c5388a3d0a4a) (w 0x134c0c2809908f6 0x260204cc9cf1706 0x2e0c0e28b411022 0x27a450089cf0656)) (q (w 0x21404c8a4d02de 0x1cec04a414b808e 0x6b601589250357 0x52c515818d14fe) (w 0x27a44e78a01057a 0x21404c8a4d02de 0xdcc7fc4099808e 0x2640b18a848297))))))) (q (q (q (q (q (q (w 0x3192042c0850196 0x266542869b0e72 0x1dcc6218a7f0056 0x21452d8a3d030a) (w 0x1df20c6ccff0aae 0x33fc0c680d781ae 0x63617688db030a 0x1d220decc5113d1)) (q (w 0x27a419581bd116e 0x44542847b12aa 0x213c7ed41bd830a 0x29342cc8f470d36) (w 0x29fc25a866b1456 0x273c81a8a71147a 0xac0428a5b0a36 0x28f40c68a2b037a))) (q (q (w 0x37a20dec18514e2 0x29fc25a827308f6 0x293452d8a3d14e2 0x7943b9889883cb) (w 0x2140c2818d037a 0x1f8a0c6c085190e 0xc0472d41bd8106 0x28f453889cf1456)) (q (w 0x71443f863e83cb 0x6dc63241e78d36 0xb4c53f869b124a 0xfe438e4203950a) (w 0x1f74592878e840b 0x19bc70f81d103de 0x26cc1698a3d007e 0x80c4e781c5031a)))) (q (q (q (w 0x21452d81850e66 0x273c5c1818d1366 0x1845c64215947a 0x51c113821f84fa) (w 0x1b347e98d4b0e0e 0x296c38c8a010cde 0x12a410a868b010a 0x29c428d883d083e)) (q (w 0x1ccc1018205007e 0x6140c689b31706 0x28f40428a5b139e 0x7443378e1e840b) (w 0x80c10287e303de 0x6145c181c50e66 0x28f401f808514b6 0x273c0c689b305a6))) (q (q (w 0x1e5c27d8d2a8407 0x36412082690f46 0x6942ea8173114a 0x22f43de88710f22) (w 0xcac54e88b71176 0x24344a98a2b031e 0xfc538851b1326 0x36654289cf05a6)) (q (w 0x209c06c87190ef5 0x71429b88811002 0x445428b8301ba 0x296c101802b14f2) (w 0xb4c51e8185010a 0x3edc4e7818d1366 0x37a206cc18d050a 0x29c4526847b0956))))) (q (q (q (q (w 0x29fc34d81e48407 0x273c5c1820300aa 0x3644f4818d1366 0x58e0c28163150a) (w 0x29fc52d87330131 0xbc4022802b147a 0x27a40c2808502c6 0x35c7b4408581b2)) (q (w 0x19cc0c28d7512aa 0x61c3114099810a 0x1aec6e240d79fba 0x69c0478e490ca2) (w 0x2a405a80ad0a46 0x214462084db0a76 0x197c3a288b71172 0x29fc34d8a4d08f6))) (q (q (w 0xbc45668a85119a 0x296c04c851f198e 0x19cc7ee89b301ae 0x273c4c9890d12a6) (w 0x23e042818514e2 0x27a416981ad1509 0x1ccc53f89cf011e 0x293204cc9b30056)) (q (w 0x443898a850526 0x29c44d982d30132 0x27a40e28085030a 0x139a04cc9cf011e) (w 0x2a1423d865f0d36 0x3a14606822314fe 0x23c4f481850132 0x2660428673139e)))) (q (q (q (w 0x35e04c808f04a9 0x35a06ccba3190d 0xf32015c02b0e66 0x1cec04a88170e72) (w 0x273c51582cd038a 0x44542808f13d2 0x35e01581850132 0x58e3218c110521)) (q (w 0x3a4c45b887b0ff6 0x7142a980d7197a 0xcac4e782cd010a 0x28ac0158011150a) (w 0x21604789e90132 0x2a14042847b1681 0x264515802b0022 0x273c04789e9030a))) (q (q (w 0x3da43c18b4c8057 0x2a41f78c86810b 0x1d1445b885109b6 0x20cc814898d19d2) (w 0x23e0158fc70976 0x1d8c64383610a69 0x3f143a240998056 0x230c4c68b091066)) (q (w 0x26601580f10132 0x91c0dd81150b01 0x28c56184050532 0x2d2c05086130742) (w 0x1c5c0bb81530a6a 0x10c04780990b9a 0x1ec1788fc715fa 0xf2c643407b8056)))))) (q (q (q (q (q (w 0x301c32784250852 0x14d2047c2f10e5a 0x1b5c64380998c26 0x157c603807b011e) (w 0x3d0c33982f10e5a 0x1a94548843c80f7 0x35e3118c86811f 0x1ec3398fdd010a)) (q (w 0x4c2a2862080f7 0x21607182b703be 0x20543ca801f066d 0x119200fc79f0f36) (w 0x7144ad41158ba6 0x61e15c8742830b 0x6364c38b09085d 0x6340c381851579))) (q (q (w 0x616029898b0ff2 0x25ac3fc8cdd12b5 0x2a7c0874185830a 0x93413e41879612) (w 0x352c5c68061041e 0xe4433786cd1c3e 0x20140fa818701ba 0x2c2454e83690d16)) (q (w 0x40a459a41878f96 0x150c6bd418d8e82 0x43c006866f0e5e 0x11c43ba8285085e) (w 0x34ec54441ad9612 0xa2c55e82851216 0x6b415c81bb8646 0x2c240c687f908e2)))) (q (q (q (w 0x6344b28b34831b 0x6360c38b090e82 0x286450e8b11133d 0x6b62ac85430aba) (w 0x1cbc15c890b1375 0x28943378771035a 0xbf468e8a1b085e 0x2c245708741050a)) (q (w 0x6ea0d6c1870ff2 0x43a0f2c2b905ea 0x7943ba87290cde 0x6b4584842f0ff2) (w 0x6ec16989be835b 0x1d0483041e59346 0x6b40c68b090646 0x2c24217810e831b))) (q (q (w 0x80e39c80dc835b 0x270a102cb0912ba 0xa24147800105a6 0x134c3e587f90646) (w 0x83c0e289c2841f 0x1e7c3c387eb0f66 0x614713820511ee 0x11bc6538ad9031a)) (q (w 0x37433c83230e92 0x2712102cb0912ba 0x33fc4fb420f838a 0x271416982bd1352) (w 0x28843b9820f0512 0x1fe419181ad040a 0x632102c18d030e 0x2892107c20503aa))))) (q (q (q (q (w 0x83c0c38b09085e 0x6342a78b52830f 0x83e10281870eea 0x1fe414287171269) (w 0x8140c3818d0052 0x3f442514187841e 0x8160c3802a831b 0x2107c05314c5)) (q (w 0x19943d987eb1576 0x28e43c3879f05a6 0x2d547358e271396 0x6143e58b2500a6) (w 0x6b40108289040a 0xa3c3a4814308de 0x37433c87f90646 0x29a000cb0912ba))) (q (q (w 0x7144e5414381d2 0x602982050002 0x33d20d6c02b0cc1 0x3c64159421585de) (w 0x29ec28542238cae 0x8ae20686570a0e 0x2b4a120c0eb1e31 0x255c4b581010756)) (q (w 0x1eb43c880fb0726 0x88c1fc841f107e 0xd840bd829d01aa 0x12341738ac3062a) (w 0x21c044808d17c6 0x2f3c4b941018116 0x1eb407e8957018e 0x22441b883f15c2)))) (q (q (q (w 0x3f20bdc0a9010e 0x1aec4ab86ed15b6 0xfe44b98657039e 0x386c20f83e10c76) (w 0x22404680a902f6 0x6e4080808b010e 0x32544c7417b92de 0xfe432b87330d76)) (q (w 0x22c043808d083e 0xa941c9422392de 0x20fc3d6879101f6 0xbcc4b589570446) (w 0x2240bd829d05e2 0x19bc4c3808b010e 0x25bc0dc810112c6 0x3ee18a86590ce6))) (q (q (w 0x406045808d1c1d 0x3ec0dc817b053d 0x22c04381f11ac2 0x19cc33789870cb2) (w 0x37ea07dc0531316 0x107c1fc86570d76 0x1f8c3ef883d112a 0x1964043808d01f6)) (q (w 0x19cc4b7866f130e 0x263a07dc0531316 0x1f7c44a87331c1e 0x23407d81d103e2) (w 0x261c32c808b010e 0x3ee029898b0cde 0x263a0bdc73b12cd 0x1f7c44a81010e66)))))))) (q (q (q (q (q (q (q (w 0x196407d81019bf2 0x14c4c5866f130e 0x261c32c810081f7 0x406029898b0cde) (w 0x25cc4ab815912ed 0x25fc29285330a36 0x88e5f1896282b3 0xe6c0dc831506da)) (q (w 0x2c243c88d610e8e 0x2254449889d0fbe 0x39844b5802b0de6 0x1ccc4c7869b02b2) (w 0x11c07d85110202 0x19bc339898712de 0x22404680531316 0x5ea07dc6590116))) (q (q (w 0x406730896b1d72 0x25bc288854f1a5d 0x257c166896a848b 0x91439581010eea) (w 0x225444988391612 0x19cc4c3869b0de6 0x1964045808d0cde 0x262a07dc0fb0572)) (q (w 0x263c07d810180a6 0x5ac39c897a81f7 0x1a6c5ef88931612 0x19bc339898712de) (w 0x3ec4bf80531316 0x1ccc32c808b131e 0x9161fc8b6c81f7 0x31046fd8b6503e1)))) (q (q (q (w 0x21c40f88210fbe 0x1aa2124c0fb0116 0x1b3439c868908e6 0x95671a8894849b) (w 0x25ba133c0fb1c3d 0x25ac4c589571d0a 0xb3416a82d30cca 0x22c04381e903da)) (q (w 0x6140bd41e9838a 0x99c0e881e90fba 0x99e4af8733131e 0x261c32f869b04a9) (w 0x1ccc4c7895f04ce 0x261c34d865f0de6 0x263c045808d04ce 0xc740bd42558e66))) (q (q (w 0x1ccc4c782491eee 0x954824898712d6 0x1cb42ae895682f7 0x5ea124c2b905b2) (w 0x41244c382490cbe 0x5ee12a896b01f6 0x95402a865f130d 0x25ea133c733131e)) (q (w 0x5ac135c9670e7a 0x1bcc4498b091db6 0x1544c382670d36 0x22c046817b12fe) (w 0x25ac3998255131e 0x99c4c5417b8202 0xec4bb42678cc6 0x264c4188c7f0bae))))) (q (q (q (q (w 0x383a139c51112fe 0x261c139886f1882 0xbc402a8ca30e5a 0x99c080808b011a) (w 0x1ccc4c7825502f6 0x3ddc4b540fb81f6 0x22520bdc315069a 0x1d433586f1201e)) (q (w 0x1144b78973130e 0x2341798dbf018e 0x12403287a50116 0x12c034804d00ce) (w 0x95607d80531316 0x22c046868d0ddd 0xd345e4898e84cf 0xb6414c896b062a))) (q (q (w 0x1ef458480fd0572 0x21c04488951126 0x12403280fb0f4a 0x12c034804d00ce) (w 0x9ce12a89570152 0x1e9436e807504cd 0x134033804900ca 0x263a133c04b00d2)) (q (w 0x99c4c3801100aa 0x14c4c580fb04e6 0x8761a6821c84e7 0x2be40bd83630445) (w 0x99c16c889d0f22 0x8744c3896712d6 0x262c07d80110e6e 0x197c0f8417b80a6)))) (q (q (q (w 0xc545f18963054a 0xb6407a8f7715f2 0x22c043808912d6 0x1e4444a87df0f7a) (w 0x1544c38267113a 0x25ba07ac0fb131e 0x398439681590ce6 0x14440bd80f505e2)) (q (w 0x9544ab804304e6 0x3d6029898b0152 0x310402a8267130d 0x3ddc0bd8821131e) (w 0xbcc18a896b12ae 0xa7414f82b905e2 0x3ec029898b01ea 0xb347508f7681eb))) (q (q (w 0x3a6c13541598656 0x3f43dd8ae1030a 0x25bc4b980b70a5a 0x1cc473b81d512ae) (w 0x5ee33780870112 0x144c2cc8ddd18fd 0x25dc38a8992830b 0x258c4ab80cb03e3)) (q (w 0x225210ec2bd05a6 0x1d437780c5818a 0x2340bd8223930e 0x8740ac896b0116) (w 0x19407d87a50d2a 0x1a402680670092 0x234111417b8096 0x12403287a50116)))))) (q (q (q (q (q (w 0x12c034804d00ce 0x3bec3a2422381f6 0x240405b859901fa 0x2bfc6ad895712e6) (w 0x88c3378773113e 0x8740bd897f03e2 0x22434a815912d6 0x12403287a5010e)) (q (w 0x12c034804d00ce 0x22607d80f512be 0x1943d280c504cd 0x1a402680670092) (w 0x3ec07a895f0096 0x2244c78011130e 0x1dd44b540898202 0x444c340c58492))) (q (q (w 0x225473c86f1131e 0x23441b8839164a 0x2644b540f58116 0xb2416c895f12c6) (w 0x23346df895705a6 0x1aec07a841f12de 0x194c3288fb307f2 0x3ec3d28087011a)) (q (w 0x1a402480890372 0x12c026806500ce 0x74415c872d0a22 0x6e4045808703da) (w 0x1144af40878112 0x197c0f1898703d2 0x3592043c2b9010e 0x25bc02287731f0a)))) (q (q (q (w 0xae432f8665130e 0x25ec2e8899281eb 0x3d473c898f0e6a 0x1f8c59288711062) (w 0x14444bf80870fba 0x1e94394872d018a 0x12404481b901f6 0x134032806700d2)) (q (w 0x1bb2043c2b90096 0x261c03a868d1eae 0x23404386590cde 0x1e9404481b90116) (w 0x19c024806501f6 0x21e0258069009a 0x261c03a868d0dd9 0x225473c898f0022))) (q (q (w 0x35843ee87df164a 0x1943d2808b011a 0x1a402680670092 0x6144b9408b8096) (w 0x23662b833912ee 0x1544b5815912bd 0x234008898f0ee6 0x444bf898f0d2a)) (q (w 0x19944c3896f1cee 0x1e94043808b0cbe 0x1a402480890372 0x12c026806500ce) (w 0x13aa024c10101f6 0x1da4597404b87d2 0x11c2ab82df039e 0x1963998074809b))))) (q (q (q (q (w 0xf4a033c34d0e1d 0x1244ad40698b66 0x21e34d838a8093 0x226530801114c5) (w 0x2942045cccf13bd 0x252a046ca3f0b0a 0x17ac08840c580a6 0x3ee38b892281eb)) (q (w 0x4066ed891f169a 0xf8416c82bf0839 0x24bc49989170a5a 0x247c33980db020e) (w 0x246c32f8ddb0202 0x254c4a3894f1256 0x1dc43b387750a86 0x36e019802f006a))) (q (q (w 0x1b7406d83910ef9 0x19cc7e383548203 0x2f8439c80bc82b3 0x24ec6798839112a) (w 0x36c49f838b0a66 0x24bc4a7869b0dba 0x248c38b8952817b 0x2f448b817b8196)) (q (w 0x404495895302b2 0x2f648d86dd0cbe 0x12a43328c09125d 0x10c48d8cc308ae) (w 0x1f7c43880cb122e 0x1c5c45b88bb1246 0xbc2c485d11752 0x40606d893f0066)))) (q (q (q (w 0x40449d82030125 0x1dcc4958055123e 0x2e8c497410192a6 0x246c0808665030b) (w 0x2f64a780bd128e 0x444a389611235 0x24fc2e887691256 0x36e05e895301b6)) (q (w 0x36c48b80cb01f5 0x24ea06dc18512a6 0x2f605e80db0e6a 0x71443e8d351265) (w 0x245c1698d9b0fba 0x356c497866502f6 0x3a0c49940db817a 0x36c49182eb1602))) (q (q (w 0xb4c6cd87dd164a 0x5ec48b8b2b123e 0x2f46ad892f0cca 0x1ce40f5893a81b7) (w 0x2c944a38baf1286 0x247c41b82f1008a 0x24cc1f0860b083a 0x14442a1853d127e)) (q (w 0xd448d866501b6 0x2f46ad892f005e 0x24fa06dc17b122e 0x251c0a28bfd037a) (w 0xcc017853d1662 0x2f46ad892f0cca 0x5ec48b891b05b2 0x251a07dc0db1256))))))) (q (q (q (q (q (q (w 0x6945fe893f1582 0x107441f87ad0fca 0x3ec499852d07c2 0x24ac48d866505b2) (w 0x24bc0bd891701b6 0xc401a80bd1ab6 0x254a017c033005e 0x31401789370e2a)) (q (w 0xc636a8b74805f 0x354c31b40339726 0x2f60cf855a806b 0x31618981750a15) (w 0x2b0c2468cfd01dd 0x13ac2e483f081b7 0x3aa43e78ebe81f7 0xacc07782ae8203))) (q (q (w 0x1a2423a8b8c81df 0x292c825864082eb 0x2ec50e417b9cf2 0x1245cf40bb9442) (w 0x1243cb4185805e 0x7a6024879883c7 0x1e7a027c049009d 0x1243c341ed8092)) (q (w 0xbc024879c83e3 0x12401787a2843b 0xbc0248a948447 0x956017877e8493) (w 0x99e017804907ad 0x3412135c0490b45 0x2ee2139c049005e 0x1246da42918092)))) (q (q (q (w 0x1246f04293805e 0xbc0248022854b 0x12401780ae8047 0xbc0248e7c815f) (w 0xbc024820a857b 0x12401780068417 0xbc0248e48800f 0x1240178056857f)) (q (w 0xb16024831880af 0x6fe024802f037d 0xb26024802f19bd 0xbe01780490761) (w 0x78a00fc049003d 0x9540f140498446 0xbc4006807a84ab 0x272c79389fc85ab))) (q (q (w 0x1e453a42c18582 0xb7e06e874480f3 0x374a03cc07500f1 0x155427642ed87da) (w 0x8d400c81ca85df 0x1b540a380128603 0x19ac52a431996de 0x197c52a4337945e)) (q (w 0x9ec46f434b9382 0xd7647d87590b7e 0x16f435683ed0989 0xda46d6893886c7) (w 0x17444b0436b812a 0x26644da89d713ba 0x2f821b6c9e313aa 0x13ba1c4c4b5112e))))) (q (q (q (q (w 0x18402e438d80ee 0x142c0bf8e1280bb 0xe4e2848ac3162a 0x29a21cdc9851361) (w 0x45a1d1ca5d03ae 0x45e00882e70ed2 0xeae0fd81f90591 0xec66848647121d)) (q (w 0x2b4433886d309c1 0x335a1decd711222 0x36ec0c543c191ea 0x1a347f5418b9b52) (w 0x1a3c5f043cb8cd6 0x297453080750cd6 0x1e2c62443cd94be 0xaa1e9c0b7143e))) (q (q (w 0xfa652783d78e2a 0x14f465789310b8d 0xfce38b802a87df 0x182c1fac0cb134d) (w 0x2e8c51843fd9386 0xff61f489dd07fa 0xe7629483e10739 0x270c1ce86231461)) (q (w 0x45c50f43ff934e 0x1c6c04485fd07fe 0x2d6c01e43ff8022 0xac1fe873707fe) (w 0x217201ec3e90bfa 0xb9c02283fd8006 0x14a481483d313ba 0xf453280cb134e)))) (q (q (q (w 0xf4e2fe84d307d2 0xc6c39686731461 0xbac3a18a650006 0x134c1f4803d07a6) (w 0xf60158d110bfa 0x233476e83351461 0x270c06f82e7134e 0x277218dc03d1482)) (q (w 0x287c137831b1ff6 0xac68980951386 0x13218dc3f313ea 0x27742ab8cff09ea) (w 0x270c16c82cd134e 0x9bc0de8974809b 0x13439b831a837b 0x17f450f83f313ea))) (q (q (w 0x28c2026c03d1482 0x270c4ee83cb0672 0x2ba218dc03d1482 0x1d418d8b2b0a7a) (w 0x1343b4873314be 0x1b7401e8a410056 0x224c4598a4e809b 0x17f44e183cd0e2a)) (q (w 0xc6e34d88290dba 0xfe424788b50525 0x107c5f083491b22 0x12d441b886b1126) (w 0x22cc19ac533007e 0x270c47b816f134e 0x2904574869b1052 0xac0268a65007a)))))) (q (q (q (q (q (w 0x23340b7ca31008e 0xd2601e8a4105e2 0x2904518873b0635 0xac0268a65007a) (w 0xc6c0ac8ae88637 0x406a18dc02b0dba 0xd244ee831b0252 0x299434d88291386)) (q (w 0x5bc4ee431b809a 0x287c3be8ddb0672 0x1b740268a650636 0xf452085fd1386) (w 0x299402a8a60809b 0x5be38d804d0112 0x21ec3fd8c4b02c5 0x2f2404988b70cca))) (q (q (w 0xcac39d8a5f209e 0x5bc4ee81c5059a 0xf452089c3143e 0x1c6c026808914ca) (w 0x29840e08ae882c7 0xac01e8a41009a 0xfd20b1c163009b 0x287c6888a4f115e)) (q (w 0x5bc4ee804d0e2a 0xac4e18163012a 0x7fc0028448809b 0x121c0f187d71082) (w 0x382c230833304ca 0x93c61c8ca508ce 0x220c45c88931566 0x171443b8aa9164a)))) (q (q (q (w 0x23dc41486bd186a 0x299417e802b1386 0x39dc51840058e6e 0x269a0b1c9c30cca) (w 0x19bc52087311bfe 0x5be4e181c503aa 0x58c29b88811002 0x13452e800514c2)) (q (w 0x70639b8a651386 0x22e40e08a9d143d 0x29840b185371552 0x13452e89c3000a) (w 0x1cdc8278a5f14ca 0x5b41738d10800b 0x1d44148c891126 0xac4e1904914c2))) (q (q (w 0x413c532804d14ba 0x144ee8a5f0e6e 0x144405485fa8383 0x4e4730829b05aa) (w 0x70450f82f10676 0x2974827800513ba 0x22da002c737009a 0x1d1c1f085151bee)) (q (w 0x41c34d8a31149e 0x1fa43b88a6100f6 0x2904532804d14ba 0x1639d80048383) (w 0x7fe34d826f1d45 0x99633786cd0e09 0xb644d380c70381 0x2a48248a6103fe))))) (q (q (q (q (w 0x13452e89c3053a 0xac53280051a26 0x59a0e0c2e7143e 0x20a434d868900ea) (w 0x29944e18a610d72 0x2cbc2a180da82cf 0x114c12e81670ee2 0x23e412380191586)) (q (w 0x7040d983570466 0x29741ac893d05ce 0x287c18a8095009a 0x3e4a00cc00515da) (w 0x31043998a5f0326 0x269c16c83951042 0x2240088c6304de 0x29744e1871b0e82))) (q (q (w 0xac6898a1f009a 0x8cc12340db800a 0xd6400c81c1091a 0x344418a800501b6) (w 0x15744d340198056 0xa2415c82d315de 0x71461a88811002 0xd3439989dd14be)) (q (w 0x29744e1871b0112 0x59e00c8315009a 0x64e34d8129085d 0x1404a89c31052) (w 0x3415489a68383 0xa3c15c82d30152 0xc540268a5d157a 0x2544e181c50032)))) (q (q (q (w 0x29940e08a61000a 0x75452e400d82ce 0xb4518425d809a 0x2aa412e8a411d06) (w 0x704530800d0ffa 0x643ba89c313ba 0x59c532804d14ba 0x347318ae8801b)) (q (w 0x13452e802b0032 0x28c43f08a64801b 0x188c50f87670372 0x270c7318b2f17c6) (w 0x1b740068005012a 0x269c0268a5d0a86 0x293c38b89f50196 0x287a006c02b0e2a))) (q (q (w 0x299462180db062e 0x150c00689dd0382 0x1c5438b8a4f13ea 0x2540268a5d0056) (w 0x974530400d800a 0x28c45548e828033 0x270c0b78e770ffa 0x2904530804d14ba)) (q (w 0x277200cc00d0032 0x13452e80192092 0x297200cc00d14c2 0x34530804d2092) (w 0x3741308264805b 0x24c1668eef0d16 0xc7401689dd038a 0x299400c8a1f1a26))))))))) (q (q (q (q (q (q (q (q (w 0x3453080890ee2 0x297401589c30e36 0x160028095009a 0x14414816314c1) (w 0x83c002c04d14ba 0x1014260843a801b 0x101c2f88b128033 0x1024648402d9222)) (q (w 0x1b445f089bc809b 0x36e1eb8a508113 0x3b920b1c73d0bbd 0x19cc4e08a2f04de) (w 0x196405d8163012a 0x1a6c22a802b0bae 0x58e06d866f08aa 0x294c0b3c5d70055))) (q (q (w 0x7fc4e0416f94d2 0x27140b389c08383 0x7f4428826682cf 0x4ec058860503f6) (w 0x2bcc45b881d12b2 0x81416680f90be6 0x1de474a85dd0bb6 0x33a44798a5113b6)) (q (w 0x25448c83690e2a 0x59c05d873d0056 0x29443008b4081f3 0x59c166871502e6) (w 0x3da40458205103a 0x2ec643802b06d2 0x4ee2ef81b702c6 0x1c545288d8b1349)))) (q (q (q (w 0x81416682bb103a 0x19bc4aa808b01f2 0xda409d87410efa 0x2ec015873d012a) (w 0x1ce40b740bb82ce 0x95205dcc870176 0x177a07cc0b10172 0x233467c40bb8176)) (q (w 0x2bc4498ce912d2 0xbac46785dd02da 0x1c5464388f314a2 0x5bc34d80bb0e82) (w 0x165c0b3865f00ea 0x4ee2ef81b705fa 0x165a0b1c7390bbd 0x23343a18cf90256))) (q (q (w 0x1c546438a5105d6 0x5bc05d80011126 0x59c015808b02c6 0x4ea095c5df036e) (w 0x1d0c09dc02b02c6 0x4ae05d812b05e2 0x7f422f83c3000d 0x190c14785dd0136)) (q (w 0x4d455386831aee 0x22243c988f314a2 0x33a40e2887b0ff6 0x59c38a875f0eb6) (w 0x37445b88b91162 0x25404583231f3e 0x177c2b3873d00aa 0x58c0b787410056))))) (q (q (q (q (w 0x7ba003c13b0256 0x27344f38dc705a6 0x4ae01f81a48117 0x4d6296823d09b9) (w 0x292c814841110f1 0x32c4c6413b94de 0x5be7c48163950a 0x1284159817f1645)) (q (w 0x13e027884a82e7 0x12320d2c027082d 0xe9a0dbc09f1702 0x1c447798063045a) (w 0x4c0748cc907d6 0x2c0c5698ee3196e 0x6dc283902305d6 0x3cf2107c53d01d6))) (q (q (w 0xab478e823d8dae 0x6dc283820f0702 0x14f41c980eb02a2 0xbac02181a5028a) (w 0xab411e861282a3 0x2c6404541b78702 0x3cac66481d107a2 0x3fb2107c9cd007e)) (q (w 0x17dc0ef85790456 0x32dc074820f0026 0x141c285817d036e 0x14cc4e48a7d1032) (w 0x69451d814514de 0x14f456989b10086 0x3e240a882eb1606 0xaba0bec16f1322)))) (q (q (q (w 0x2c0c0be809f0c96 0x5f64c88f8905d6 0x1df40de8b2f1b8d 0x26c451d814514de) (w 0x20644e6853d02de 0x187a0d2ca2914fa 0x105c4888c090ce6 0x6dc0d28f88836f)) (q (w 0x26440b7804302fa 0x14240c682b682fb 0x4ac04580d503a2 0x21fc44087c10fca) (w 0xfc4aa8fd31452 0x2bfc14a8a3b0a66 0x14f43378b030086 0x29bc82f89ff1322))) (q (q (w 0x5bc4d8817d03aa 0x1eec3fc80568117 0x2444b68b7f012e 0xf7c27889310152) (w 0x22c725864107a2 0x2c0c14a8a3b0a66 0x371c4c8853d15fe 0x28a43c489e71abe)) (q (w 0x417c4ff8fd312aa 0x5bc4d889090086 0x5f40ea8a6f0cde 0x233414a898c80af) (w 0x154c7c48339150a 0x199451d817d0cde 0x5bc02189cd00ae 0x40a416e813a80af)))))) (q (q (q (q (q (w 0x22e53e8a4b14de 0x255454287390e3d 0x29da048cf8900ae 0x398c39c8a29178e) (w 0x412c54289cd1322 0x3e244aa8a7d1496 0x26c2048c09100ae 0x20044c680cb1bfe)) (q (w 0x1ce453b817b1102 0x279c4e68dc70cca 0x15c5258a850122 0x2642048cf891476) (w 0x77c09a83f910e6 0x3a9c05481551ae6 0x412c5f1829d0cda 0x22c1738a4b1362))) (q (q (w 0x2dec02b8a3b0122 0x25e7c489cd12aa 0x54c47c82971685 0x15c52589b10a5a) (w 0x25545bd82e71476 0x1f7206ac0971f12 0x354469839b05b6 0x22c5bd80970372)) (q (w 0x3e2482582e712aa 0x292c4d8852d0122 0x15c7d78a3b00ae 0x233a02bcf8902c6) (w 0x15a045c73d00f6 0x356a02bc9911746 0x15a048c1590efa 0x441a14097893a)))) (q (q (q (w 0x286c0a2876481ab 0x288c32e868d0662 0x289450c89d50e66 0x4ae06a899f0022) (w 0x153c50e8b2f1f61 0x4d63b38011028a 0x110c0fe81f904a9 0x220c1278ab3088e)) (q (w 0x395443b80ad016a 0x4d450d8a870a5a 0x2864015865d0d1a 0x3544cf88e9144a) (w 0x288c0088075000a 0x1cd404a812b0e66 0x35ec46980e4816b 0x27c2095c02b01aa))) (q (q (w 0xac38b8ce911a6 0x4ac0a28f22826b 0x2d0c51f412b8022 0x2c6c66d413b945e) (w 0x19c10081530c52 0xbc406a87670022 0x398c6438e631cc2 0x25c05a812b8256)) (q (w 0x2d602b873700ae 0x43a0a9c73700ad 0x26f20aac0570022 0x2bc47ff81638bc2) (w 0x359429787ff1ca6 0xc5c142839101aa 0x1d414283910766 0x35604a87330022))))) (q (q (q (q (w 0x2aa438a8ded14a5 0xae4054828b0ffa 0x13ac39584ef07a2 0x16d42a786590e66) (w 0x55406a9031028a 0x15c04b87670022 0x54c04a83170056 0x75c4db4097816a)) (q (w 0x2541b483f313f2 0x1ccc39a80050056 0x294c0eb89c081ab 0x1401583690e2a) (w 0x1ccc39a8b2f0a86 0x35604a80d50ece 0x26d40eb873313c1 0xac04a83690056))) (q (q (w 0x5bc39a800482df 0x54c04b815501aa 0x86204bc057016a 0x163c51984d31532) (w 0x1439c8a68816b 0x29ac4e280b5178e 0x2a64510802b0956 0x32c4fb40d589a6)) (q (w 0x55601588d70e2e 0x5be2698b3f0009 0x1ffc5788a9909b9 0x2aac0b7873d174e) (w 0x3544ef81551202 0x28ca06ac4d31442 0x277a0b7c9a91baa 0x35606a816f02c2)))) (q (q (q (w 0x2d606a80b514d5 0x2a47a982810e8d 0x3e745548e551172 0x134c0b789df1202) (w 0x29ac34d8a330cba 0x2d4002873901aa 0x2e8c74e40b582aa 0x2ea44f640b5816a)) (q (w 0x12ac76540d593a2 0x134c3a4873d1232 0x27ec25580d482fb 0x134c2cc816b0e2e) (w 0x316442888b70056 0x35601585991f4a 0x5f445b885118b1 0x166406c80d5007a))) (q (q (w 0x3e9401540d5816a 0x42a06ac0d901aa 0x230c4288b0902d6 0x1d046f7410b918a) (w 0x6d4344416b8056 0x1c0c2b68d8d03c2 0xb7c34586cd1c3e 0x5f63b9866f0e8a)) (q (w 0x1c5c0c6cc5913dd 0x5ac0be88b710a2 0xac06a80d90b32 0x21e44eb40d5816a) (w 0x43c34e85d11c7a 0x1cec235416b800a 0x5f605a859905be 0x26820b5c16b0055))))))) (q (q (q (q (q (q (w 0x129a0d2c9d7016e 0x1d0404880b50b32 0x118c06a80cb09a6 0x2440b5873d012a) (w 0x22ec42888710196 0x16643a0817d116e 0x5ae06a80b50056 0x7dc51a83dd03c5)) (q (w 0x1f243e2821d03f6 0xc2409b809b024a 0x22c43c9875f060e 0x2a421683151782) (w 0x176c2e8859909b6 0x1ce439e80950bba 0x22dc4288b0f09a6 0x174401e873905be))) (q (q (w 0x5ac05a802b0b32 0x134c3a080911202 0x2ba01ec0d50196 0x23b44d08a35168a) (w 0x22ec087838910e2 0x1d416f8b7b01ba 0x2d401585990e72 0x134c3a080911202)) (q (w 0x2eca04dc0d50196 0x10b408786df0152 0x14d41b083a10ec6 0x42c038877d0c1a) (w 0x26c0028003165e 0x32c0488901007a 0xac3a084d30b32 0x3540b582e7016a)))) (q (q (q (w 0xf638a82868007 0x166401e4071976a 0xf6015874109a6 0xac2cc8071021d) (w 0x134c3a0807b016a 0x2b743b140718006 0x144401e810e8123 0x2d400182eb0e5a)) (q (w 0x1a6c496403d81aa 0x3f1c045871514aa 0xbac3968511007a 0x134c015800300e2) (w 0x411201ec0d50e82 0x307c45d88710e2a 0x1df467280c3021e 0xc0038741007a))) (q (q (w 0x2d42cc802b01aa 0x1cec467403d89a6 0x1d04001802b00e2 0x1c438a8e5e80e3) (w 0xac001803d0ce6 0xf61698d4c8007 0xa038c66518a9 0x2702045c0d512aa)) (q (w 0x1c543b289db1682 0x166401580d5101e 0x26e001808b016a 0x2e24061c73b05bd) (w 0x136c5fa81a48217 0x133c08588b710a2 0x1664001880f09a6 0x26c065808b016a))))) (q (q (q (q (w 0x19bc04d848b01aa 0x8c31f40038006 0x196406e80888047 0x22e03a82df0d66) (w 0x26e012802109bd 0xa05acecd00f5 0x40b44cb40d59cee 0x7144e0410b821e)) (q (w 0x1fec0858e390262 0x42e5d488b710a2 0x4964e08ddb1439 0x4de5d18ebd190d) (w 0x1c54092c12513b5 0x42c512416b8056 0x163c09b816b13c6 0x39dc03d873d000a))) (q (q (w 0xc3a084d31746 0x321c2ac8e0c8217 0x42e0018ba30216 0x42c09bc8cf0055) (w 0x2e8c3a084d300f6 0x134c072407b81aa 0x223c06ac07b0056 0x1ec00183410006)) (q (w 0x38340b540d581aa 0x1dc4083810f0aba 0x1ec00180d519fa 0x42e59a81aa81cb) (w 0x278a0b5cc371f99 0x1ec0b5858f186e 0x5ae002858f01ca 0x26644cb812f021d)))) (q (q (q (w 0x163c072816b0a5a 0x1444569412f800a 0x1a6c3918bb30eea 0x140978a37034a) (w 0x2dec07280d50006 0x2dc4cf412f80f6 0x3740788921202a 0x234c2318d650e72)) (q (w 0x1cf404a88cf021e 0xac3a08b7b025e 0x39406a807b0006 0x5ae26981ba825f) (w 0x5f61f086650c79 0x1fec0b589b513ae 0x3741d288b710f6 0x25413a82b90e72))) (q (q (w 0x1ec39e866f1a06 0x354001877101ca 0xc940d5416b825e 0x1a9c244884903d2) (w 0xb7c7368e9f08d2 0x214441d88b71a9e 0x14b401f84d910a6 0x26644da83e10cca)) (q (w 0x1ec2fe88dd13ae 0x4bc00186dd01ca 0x6960b580050b1e 0x142c7810b05bd) (w 0x2fd45a088648217 0x234c7b041ab803a 0x268471c813110c2 0x1fec0b181c50356)))))) (q (q (q (q (q (w 0x134c08588b710a2 0xc3b880e500f6 0x142c7812f01aa 0xa06ac1a502d6) (w 0x2862072c0d52092 0x4052085c99f0a5a 0x1ce45bd80dd01e2 0x1ec015873d012a)) (q (w 0x214440940f181ca 0x39b42c788b710f6 0x1a6c32e83e1000a 0x295450e8a2f01e2) (w 0x1ec64382e707ae 0x862078c0e501aa 0x3b2a097c3e10b1e 0x163c07282df0e76))) (q (q (w 0x136429689ac8263 0x163c07283e1025e 0x7a41b8826c825f 0x10442388490446) (w 0x1b1436187ef07c6 0xb646448c3d1c5a 0x28dc4de869b04de 0x26c2fe812f1342)) (q (w 0xc015858f16f6 0x30da020c07b01ca 0x10450c8a250216 0x1e442c780e500f6) (w 0x22e445e88511882 0x3c40838131116e 0x10603d80e50006 0xb9c04dc7171c6d)))) (q (q (q (w 0x21ec7dc81b91d4e 0x35403d802b09a6 0x35ca085c0dd01ca 0x388c074842d0806) (w 0x22dc59d8717062a 0x2dec39c840d0216 0x2ca42f285071f96 0x41c02080050e7a)) (q (w 0xc01580f10a86 0x35403d874109a6 0x1c5409d404181ca 0x22dc59d831505e2) (w 0x35b463380e50056 0x328c32c807b1cc6 0x3c626980d50006 0x26422684bf1541))) (q (q (w 0x6e414c8ef30136 0x1ac4078887b1f72 0x1ec015874101ba 0x19646b682f101ca) (w 0x3540018ca30836 0x266020873909a6 0x3eec736869b0a61 0xac04c80050b1e)) (q (w 0x398c6b68c6701ca 0xc06a804100f6 0xd3c77884ee8007 0x67c2da855100d2) (w 0x1ee4878aa28083 0x131c2618613076d 0x3a4285409985c6 0x101c3388bed16a2))))) (q (q (q (q (w 0x2ec4189409b8a82 0x26dc6ed89d081ab 0x39600189f1039e 0x12d4041889b1879) (w 0x3944cd89b70107 0x1a6c4f6800313e2 0x502072c9ef0cba 0x1dc44e889f70b12)) (q (w 0x1c9c4f682b905e6 0x155c4fa88251832 0x27fc00189f1136e 0x1ccc4fc40f18022) (w 0x444fd8c350217 0x632097c7fd1552 0x21e4098c86d10a2 0x27ec3a0809713ee))) (q (q (w 0x3fea09dc4130022 0x50639e89eb06e6 0x1d0404b813b128a 0x27ec4db826f13a2) (w 0x1d2a09dc9ed0022 0x1cd44ff877d0e72 0x58e2ab872705ea 0x27ec4fc80790311)) (q (w 0x27b44db80110e66 0x1c6c17989d105ea 0x376c4fd416b9402 0xbcc4e880f1031b) (w 0x27fc4db82f513da 0x1dc40c640f182d6 0x5ac4ff80f102c6 0xbcc4e885570e4e)))) (q (q (q (w 0x3c64db82f513da 0xbcc4e882b90281 0x444fd89b704de 0x27b44f8800313fe) (w 0x52c4f5414185ea 0x27fa0a5c9ed13a2 0x26dc17989d1025e 0x27ca097c9f10006)) (q (w 0x21fc5788c6b1746 0xc04b894513ee 0x71432f864113e2 0x27bc4fd89b713a2) (w 0x504500903f0276 0x25c17a82b905e6 0x27c400189ff0022 0x15c408a812282c7))) (q (q (w 0x1f743f187cd10e2 0xf8c0f1801f0f8a 0xca4146816309aa 0xbf41ec85e3064e) (w 0x71432f814b025e 0x2384500903f0276 0x274415c89f701e6 0x27ec4db826f05e6)) (q (w 0xbd44f689ff0022 0x27d40018097128a 0x27fa00fc9f10282 0x4564f880030e6a) (w 0x251481f81310c19 0x27bc25a8525022a 0x27ec04b89f71b7e 0x27fc500801f0022)))))))) (q (q (q (q (w 0x63200fc9f10006 0x1c9c04b81158cde 0x27444db8cf713da 0x48e00f855716ba) (w 0x33dc4f681150e4d 0x155c5ae89d1136e 0x37cc085412f803e 0x4bc4ff801113f6)) (q (w 0x2d744e889b713da 0x27dc00f8cf70aae 0xae40a541238246 0x19d44fd826f0e56) (w 0x71467b89ed0e4e 0x27bc5ae89d1136e 0x4be00f85570246 0x27ec4fc80750311))) (q (q (w 0x27fc39b812e8263 0x27bc33a89fb1bb6 0x27b44db89d10246 0x155c67b8b5d0e4e) (w 0x1ccc0984123803e 0x1cb2097c9b70022 0x3c600f855701e2 0x3c4097811513fd)) (q (w 0xebc00f4115936e 0x27e403a83ca825f 0x48c3b989fb0263 0x27bc4db8e1113ee) (w 0x4544f6801f1f8e 0x406209dc12f13a2 0x1a6c09d873b0252 0x2bbc4ff8659136e)))) (w 0x7c07887210aae 0x4544f6877313f6 0x7e091812f13a2 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229256563482677),(1,16711131221),(2,16711893082),(3,1121519466879885407),(4,139101912670389),(5,968378385838825631),(6,1785946),(7,136903023509662),(8,16980582641),(9,13825851550),(10,981874339568910491),(11,981891931754954907),(12,8892375597402702815368),(13,29319808815912930834153497),(14,382846104058011673),(15,136901412724790),(17,881445952805585427905795817490),(19,136904298799297),(20,1121520016569147575),(21,2039934),(22,1044955524503347401),(23,479135685323750418125338273659642421018628),(24,1085495067035492510),(25,8892375589155425935513),(26,5192853996842175023676933530714271),(27,869297544701984918),(28,873798943896756375),(29,1121515618656297053),(30,3579078224598545014809),(32,9335137992516583301273),(33,1245321),(34,136905372401845),(35,1638537),(36,23576857594774246886965252),(37,990910679573143747),(38,1058464123825193155),(39,1517754858818732036),(40,1121528263711842517),(41,121),(42,136905372377213),(43,16913473660),(44,208915598417965),(45,457394001761455872600189615078820624539673),(46,1135030266232520877),(49,13691617436),(50,139104932986991),(51,1139516820879220900),(52,72846082639509208333557920),(53,1648379043718709279),(55,1117009269243445337),(56,3579082728199514660905),(57,9445818463005819003055),(58,136905305702511),(59,959373385405841557),(60,1080992561953177711),(61,76473450493249244509110465),(65,4320433052671518785494511421562905),(66,8302003220351632728217),(67,38388006967742993999142937),(68,911184322289079305327239561313),(69,41377089726536748639145652233087754332),(70,8265105231896610824278),(71,563007134200668237),(72,1860056472475123774),(73,4612172464366111072297),(74,16711630906),(75,16711950460),(76,8892344068356080853173),(77,1085491219684466871),(78,16107110512),(79,968383334245195959),(80,7822248249100961251479),(81,116558635663509),(82,106663500800151),(83,873787398487720084),(87,2535581008154745409997303026270212),(90,76171514127698473250267317),(93,9187487472684517793887),(94,8892344074403931758745),(95,873797844385079445),(96,959373384130699413),(97,208919759659100),(98,4422100148680104007426060169068700),(101,136903627563161),(102,563009334029025316),(103,8228216240208503824550),(104,968380035039019167),(105,1085476372988846238),(106,64684541958910216168997015),(107,1121528262100959384),(108,16711753910),(109,136904231796832),(110,15704498285),(111,9187437917694850408601),(112,132505581199513),(114,616554592939469556522209255478),(115,1044953324003516599),(116,968380584794800279),(118,1117009267968376921),(119,7896035226495579611288),(122,1013428127551381657),(123,8228216240208503832759),(124,210472778704296257388619669508),(125,42540184482971304553946742053085380760),(127,855784545655660693),(128,8301994212053134778540),(129,65591236305604590248927385),(130,7932969250889076621465),(131,9187559536327413792921),(133,139100435595318),(135,1966192),(136,1013431976378949785),(139,76473745578086434342346904),(142,1121528264315895919),(146,7896071253640579260502),(147,7158160948402228273300),(149,1139547610023526593),(150,873801142920011931),(152,41377089726521331624784226329785966633),(153,7933059332228681064584),(154,1121520016502038612),(155,9298280541412587421876),(156,1121520016569147573),(158,9187564021779192610869),(161,7932973750639003910292),(162,9187559536327413899464),(163,130857454461103),(164,105563922063512),(166,75264487762131518240596079),(167,5192891137763731926216213077229725),(168,616566683046355579181137830040),(169,16711639164),(170,136904231297120),(172,1121528263040639169),(175,4612100382582213353508),(176,136905372475573),(178,127555698352294),(179,1121519466879639592),(180,8154433775210545561748),(182,15385413319319394017384),(183,8265042148516680081461),(185,8228144178216016732310),(186,8781713157805254959274),(187,1008923976489754678),(188,58490372745425529627051006022365413462),(189,107603696059588225509687332),(190,1603340846676647977),(193,9187559536327279575222),(194,856686849419560108615469981700),(195,15385706023608358756405),(196,4169459615445604016169),(197,29319919523416563444326425),(200,10625612834976808796184),(201,4612194982363845271593),(204,1715922041469313097),(208,864779649745649816),(209,5192893613643810487965164768559256),(212,693273021504083733080027897864),(214,126),(215,1896038535417593891),(217,1400997),(219,9187559530829721444488),(223,7971868420187911958444288621297668),(224,529876119915357220783136407608),(229,11544076450),(230,12080947362),(234,136905372737749),(235,38387564218860326925877289),(237,8670897560632144715934),(241,1747438439814627332),(242,93095110214429567776940085),(243,15790975939178184220713),(244,1769956437951479812),(245,633900563679300876771055591509),(246,1823999633479925764),(248,1805985234970443780),(255,37783101119885884734767145),(256,77380587588807590004826272),(257,14697865325),(258,1878137942200246325),(259,9187564034429348749493),(261,225328059175747842285173432324),(265,4787228079226556299447896886321314),(266,72846082535912671397937305),(269,1013428126611857561),(271,589330793994064310507622744234),(272,959367338091905177),(273,213860246470686),(274,130870204740245898366631972),(275,72846562344937562891092139),(276,8634058117330259861685),(287,3657616252251364871713839203666650800757186568),(288,1076489517987717271),(289,1117010369560379481),(290,7449665575),(291,11544092837),(292,215509513912350),(293,869297544702107805),(294,8892393622248250450090),(296,15570706607),(297,9445818464107209810121),(298,22972025741072761161400324),(299,15570690219),(305,65289853454970968830312599),(309,237712598388891330329757057028),(312,11216124826914795126824),(313,314460346836157933512206548996),(318,105564995961004),(319,130856313708710),(321,65289927250953363277414549),(328,973113960970590063238840524804),(329,479138344104267969859840472735965161660420),(330,42706337999774370625341939556766113928),(338,8519572712786697987845377006862340),(342,1071965575784620183),(346,1139534415615500477),(349,1121523864859762841),(350,1751970081485447198),(351,25692219515670119061798916),(352,136351657132089),(354,14499483151245609754628),(355,100063678832697),(356,264946674236686412472698241028),(357,105565331071033),(360,77380144655275690619691168),(363,250477898413390881660391031390082632851497),(365,126037305911852929643094084),(367,208922913775708),(374,990910129817362633),(375,8117526769666905809044),(384,15906398373),(392,106390158035979637269012512),(396,1085495067975016606),(399,6490925734386287186057427394478139),(410,311310903755234687053392426114165863688404741700919300),(411,8855401035659051974697),(412,140754200207561),(414,77378779596215884910428319),(415,72846377827951733141864608),(421,131955757490262),(423,1139543211641413805),(426,75264487753119371250639000),(429,1860038329325281306),(430,42540427911501838446173069813501624472),(431,1135019818925662388),(433,9335137985918976737481),(434,96717644530287048156061721),(435,34155733495851972295204889),(437,53174170745657198341285291817561497653),(438,4868318107186904668734463863955508),(444,927847638459932830),(447,927847638929727662),(453,314474553079800149736623251481),(454,8117540287062723698850),(455,41210611604508805778773278520133484570),(462,314470925711941899503079333913),(463,860291443482411160),(465,4746638510283233880518362669760553),(469,264946674236744958718098243588),(471,1121513417418907801),(472,5132046387251002223292615761600685),(475,72846082585455016682127541),(478,132505581297865),(480,9335115474518916300993),(483,1896056129751384131),(485,34156213169747981628776489),(491,2039895),(498,1139534415213011092),(503,623997043697225917167725805764),(504,112163609419970),(507,77380144655277889911382176),(510,41875732781495086009035232072412078205),(529,557140121178950016089791701152),(531,633893310345870262656795377840),(535,1711436585461309493),(536,9150512907099087233144),(537,8560262144832692625603),(539,8560221608037529976968),(544,1013431976379195599),(561,623994323281919205755052318772),(566,16913465468),(581,136904768676041),(586,72543851184606650820034760),(587,9445818463006825767088),(589,15570952395),(600,34156102444240946027896857),(603,9335065933273479258269),(604,14462751801482010001480),(606,240188780772721990179609911321),(615,954873082366664793),(616,1080987069898653896),(619,9150449850652828827709),(625,819754098428944425),(639,1067474072463122637),(641,64079857665652720193962135),(646,1139547609419489461),(651,792345705295317284858444283964),(654,1117015867253227609),(659,1117015867118518361),(663,93095110214396580750360629),(667,13134644789265473904681),(689,42540326499454122751438858546780045464),(692,8265123246297402040404),(698,864779649745617045),(703,11584848046354197815322),(717,1153058408234492057),(735,139103053717676),(738,563008784273154093),(751,123159933796447),(764,1013431976379097238),(772,959370087005331609),(777,113262651236535),(784,1013428677844066463),(785,1121528263040639128),(813,16644964457),(819,959372836119945369),(853,132507057873052),(858,131957302050973),(859,138554371817629),(869,105565331324985),(871,132507192090782),(874,16175194270),(877,1013428677709832349),(893,633901773564603450789400608949),(895,1058459173606678686),(903,869298094457921700),(904,918840439138066596),(905,1121528812662235329),(913,60453375341172422855163976),(920,1121523865665151129),(929,136905372475576),(934,810731503931039785),(939,123710025162926),(944,309519166034519324155938824265),(946,14362869824),(966,3136275288292529184809),(967,1603340847951552553),(968,3547457),(969,3383611),(980,15680214383551335211049),(981,3514715),(983,3547451),(987,102265185853589),(990,3449113),(992,3514649),(993,3383643),(995,8191327264457878782105),(997,3416379),(998,3416411),(1004,968378385771700377),(1005,8892393616749081665711),(1007,3449129),(1010,3547433),(1012,1153058408905482393),(1015,4612194982365993017412),(1020,3416373),(1021,3449141),(1024,3547445),(1027,533617251951746088415985527143536703905817),(1031,136905372475575),(1047,3187015),(1050,72846340889414943320236183),(1052,3449161),(1053,3481929),(1054,3514697),(1056,3187019),(1064,3449173),(1066,8892344063958369992840),(1075,132507124752585),(1080,3514721),(1081,68010010345082981123899542),(1085,3449189),(1089,3383659),(1090,3416427),(1092,3481963),(1093,2974043),(1094,3187055),(1104,16644489343),(1105,2031798),(1109,94909827262544455701856282),(1119,3137905),(1126,136903493492920),(1127,76171514195251916160008319),(1128,8892393620598513213598),(1129,1121520016703365303),(1130,4612100382582213353492),(1131,123159664648288),(1135,633893008114343298656281952408),(1137,58337681405931764137042069),(1139,7464521016093097188125774514569320),(1144,968378385771577503),(1146,139101912703165),(1148,101167217787028),(1149,139104396091548),(1151,74961665957369359715467414),(1152,1008922878186553433),(1153,77379554490087315307069596),(1157,11363757331797856657449),(1160,122060220833993),(1164,864793395117137981),(1166,7600927854263769931926),(1170,4612194957624632320041),(1171,8892344074954492879025),(1184,1117015866313211993),(1186,8265123229802445840438),(1194,136905372393653),(1196,96718677547956825762406441),(1200,34155733495842075348115481),(1208,968374537346662553),(1212,106390158162085375443140688),(1226,225331686654209989168158941192),(1348,116560312827941),(1350,972895730301067417),(1351,3121509),(1356,1008922878186094661),(1357,123709958054089),(1358,1711436585125814325),(1361,139103322218668),(1363,4612172441275964235818),(1364,3481957),(1367,16040943774),(1372,1121518367436087446),(1375,136905372737752),(1376,136905372737751),(1384,118211795820694),(1385,1153058408301600951),(1387,1139547610493231287),(1390,3383679),(1392,3416405),(1394,1535779156154605642),(1399,1139547609419489464),(1400,3514709),(1402,117657945759768),(1403,14362542104),(1405,869299193969549462),(1407,1153058409375523029),(1408,1153058408234655928),(1409,1121523864994226360),(1411,1121523865665331393),(1412,3416445),(1413,122060220686486),(1421,15906152610),(1424,1044953875235848390),(1426,3416421),(1429,1153058408301600949),(1431,1153058408301519029),(1433,136905372664001),(1437,1711499815500619836),(1438,869297544769233046),(1440,563000535318700073),(1441,56826302738915409391165513),(1442,106390158035981836895903769),(1443,812120101421548119098948657177),(1444,210563725328420),(1445,869295345544478868),(1450,2031830),(1453,1139547609352380569),(1456,1121523864993964185),(1457,1004407182790541471),(1464,77380144799410672119767247),(1465,72846082666534654589804701),(1467,1139516820879220884),(1468,1139547060199948383),(1469,16107765865),(1472,968383333573910686),(1475,8892344071655152599094),(1479,4612172460519766843466),(1480,1085495068445040835),(1482,1085495067370872990),(1483,1387155418031398937),(1484,14093884489946221781051),(1485,3984825518432148955177),(1486,3984965141015310966809),(1488,13171389647628798599236),(1489,16711868617),(1492,1711436584052072501),(1493,837759151493054619),(1497,4612172457220829257748),(1498,1008923978503880793),(1507,4685981960308554997801),(1510,4056957323861153166667533571760153),(1514,9335137998564702724284),(1516,1139533315634217118),(1517,208915598680141),(1519,111225344855152483302449200),(1520,111225344864161882050404425),(1524,106389051217826615239647257),(1526,127556637876387),(1527,130855172759715),(1528,106389051217824415880568857),(1531,111225344864161882050142249),(1533,106389051217826615440973849),(1535,67103352950426298599358622),(1538,8302003213204337139848),(1539,1121523864994128056),(1543,4169401061505434820681),(1546,968391031162069145),(1553,3121505),(1554,89466598585973777509982233),(1555,37782510954696409776357408),(1556,129207046365350),(1557,107900466575600955592835080),(1560,13134928556726881714280),(1561,29319919527918514207105049),(1562,1603343596931948585),(1565,999917878961758361),(1568,3481969),(1569,1139547609419489463),(1570,3837337146881521254436),(1571,1117002666804420677),(1574,128656686538949),(1580,1531277205794627657),(1581,1589821251902939156),(1584,100616455331999),(1588,195720318353413),(1590,1004408282839204014),(1591,923343489412317364),(1593,2842939),(1601,14362787894),(1603,1753270),(1604,13577312605488510672937),(1605,37783101322573159686864956),(1606,37783101322573159686701104),(1607,72846562326919315621159088),(1609,999917878962151619),(1610,4612194985665400111152),(1612,1711436585126076507),(1613,911194598896415792623338029136),(1615,14020088508102268952667),(1616,77379554359468630784475293),(1620,8781650096414483144906),(1621,77380144799411771899748512),(1622,116560447397972),(1623,1121517267924459716),(1624,633898146602654643219580125360),(1625,41210956487186993291531205094705529025),(1626,111225344864155832655814697),(1635,1139547608412856501),(1637,7379562404181669642273),(1640,614074481177551579073395228692),(1644,959372835851509917),(1645,9335115474518916210869),(1646,1387144423317872681),(1651,117661972291668),(1652,14363033684),(1653,117659824807988),(1663,1153058408100192409),(1670,117659824218164),(1674,1715930837360910377),(1680,11363460092572981370921),(1682,968380035508920473),(1684,8560298176378960519369),(1688,999917878961954969),(1689,999917329071923353),(1692,54504960150233189029299359746003116057),(1694,12544222869869589602329),(1697,1603328201487360036),(1701,132506923630790),(1703,812120101089506725772176728089),(1706,53175285961234361156121588086444720160),(1709,140754200223945),(1713,1085491219684516042),(1714,105565197107257),(1716,118210990366873),(1720,132507124818121),(1721,954852741670437013),(1723,11363577187812560371741),(1727,77380144848956864553558189),(1728,4612172464366312456228),(1729,14056855885013754511392),(1730,990909029500231833),(1732,792320012116377257676477235225),(1735,314474552489432264189546004505),(1740,98966449619093),(1742,633897843965299307398567567519),(1743,130855172759727),(1744,12986944728738331992096),(1746,812120101089475198925517692953),(1748,12765583799854018551837),(1750,96718751479049958145302553),(1751,959372836052836505),(1752,128106796474565),(1756,96718751551107552183230505),(1757,2892123),(1761,309514329740868485289634914357),(1764,112162871140533),(1765,4612194957624430895129),(1766,67704458093397199582306329),(1767,1896051181210738729),(1768,990910129816936596),(1772,990910679573160136),(1773,563012080190791721),(1778,792320013149539043741066928153),(1781,1116998264529788969),(1784,50516667710399487297460785818942865416),(1790,954870333856481429),(1794,83419239239165634297397269),(1797,13577366650333441097808),(1802,810733705035440277),(1804,120960573808661),(1807,132506923630758),(1808,1630365194897940554),(1813,314470926191660839755829436457),(1815,130857454723267),(1817,187475122028636),(1820,12544200349122673680409),(1822,12544222869319833788441),(1825,76473450493255292561400001),(1826,1013430876867567764),(1829,1603338646848036900),(1831,633893310419711282147162030256),(1842,14020088508102268952661),(1845,132506923491529),(1846,1711436585126027349),(1852,1603350194002133028),(1856,1630372891680661546),(1860,1896084169781215268),(1867,869297544769233062),(1868,1085495066834026654),(1874,309519166034519324153791029289),(1876,123709890928812),(1878,968380035307593881),(1880,8781650096413811925175),(1891,37782916841619424216260676),(1892,314474552895283151809292992537),(1895,4612122917623384416297),(1899,132505044328614),(1901,1711436585461358651),(1902,96718234970215894479085593),(1903,309514329630070912962005499929),(1904,1139547608412856504),(1905,104465954169007),(1909,1121518367436087494),(1910,1121528812796453057),(1911,19647332235249631598346276),(1913,112163139592373),(1916,6936804533563573944468),(1918,1878069771338784859),(1919,128657222787178),(1921,1445691218473689129),(1922,8191322743263447990422),(1923,864795043109781656),(1930,72846082657525255842046111),(1940,927844338582708382),(1942,128657222615095),(1944,878301993499820183),(1948,25692367184212046687674409),(1949,14362337320),(1954,99517682000020),(1963,202867143933988),(1972,1153058409375260853),(1973,4612172464366312497211),(1975,72543814219041664083558485),(1976,594281949282526205865230188608),(1977,6490925730759509727213542756122683),(1991,1080992565644075062),(1993,13577312605488443564073),(2000,968387181864665239),(2003,77380144848956864553549996),(2005,11363577188362316185625),(2010,8855491114250145751124),(2017,127557174812830),(2025,1121528813937238199),(2030,136902688022681),(2031,524947030032216301592709414996),(2033,594281949282472158268970844254),(2039,123159665098848),(2041,563012082002853929),(2043,58033051536462573998637109),(2048,1135043461243666541),(2049,855784546662342809),(2050,138554572120104),(2053,13135135745951388278880),(2059,1117009269243183173),(2063,130305819451548),(2068,1135030266031145053),(2079,8265123229804727623734),(2084,136905372737717),(2086,102767992727026588623478804),(2100,136903762026678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2472821 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c2078c00313e1 0x36404b80030306 0x48e8348b32822b 0x48c17b8b031905) (w 0x27fc00189f100aa 0x4a600f80110cde 0x27ec072877d0671 0xc4f8874113ee)) (q (w 0x21c40bb8be881cb 0x25145fb889b0c46 0x266c39a80751f1e 0x26dc32f89f7003e) (w 0x4be094873313f6 0x27bc09dc39d1401 0x26dc00f899b025e 0x27fc4fb89ed13f6))) (q (q (w 0x3e3a097c12901ca 0x27bc04181418e66 0x27dc4f6801f1336 0x26dc32f80e513fe) (w 0x4bc4f8812913f6 0x52c0db8c828297 0x7c021812f13e2 0x45609481150252)) (q (w 0x140b6873913f1 0x27fc34d838b066a 0x238429e8aef1402 0x26dc335801f1336) (w 0x4be09c89f705e2 0x4a44fd81151906 0x1ccc09889f68297 0x26dc4f789ff012e)))) (q (q (q (w 0x142a098c9d113f6 0xfe4641853d04c6 0x20f46a7841f07a2 0xfc29984b503ce) (w 0x27444fd866b1336 0x52c09889b7003e 0x27da0a5c12913de 0x52e094814b0306)) (q (w 0x52c33983551905 0x52e08a8129003e 0x38e442b8801172d 0x27fc39a8945136e) (w 0xc04b801f1336 0x58e4f9814b13e2 0x274466385610a19 0x27fc08a801f02c6))) (q (q (w 0x52c4f88003012e 0x280481f836682c7 0x27d40b18d5b13de 0x25c3b4873513ee) (w 0x52c4f8800313fe 0x27ec00f899b022a 0x19bc6ce41158252 0x2c1c2a18775004e)) (q (w 0x27d44bc8a00804f 0x79c04a88710e7a 0x19ac2998131124a 0x274427189fb096a) (w 0x27bc4db801f1336 0x454643802713ee 0x12c408589fe8263 0x4c409789f10006))))) (q (q (q (q (w 0x27bc4db801f1336 0x45401389f713f6 0x2bfc078410b990e 0x42c008866f13fe) (w 0x1cf400240f1990e 0x814437809512f2 0x1082002c8371076 0x4bc4e88005047e)) (q (w 0x19ac25a89f10a7a 0x27fc50089fb0006 0x14cc07887690ee6 0x7c4cd89ef007e) (w 0x321c01389f7136e 0x3bb41aa4005822a 0x321c00f80050ce6 0x9e00f80d6800b))) (q (q (w 0x9c008805513fd 0x7c3398c0705ee 0x27fa013c005190e 0x27dc07280830282) (w 0x321c00f899b028a 0x27ec335800513da 0x9c4f789b70252 0x25c09d89f68107)) (q (w 0x27ec04189f10006 0x27b401389ef0252 0x26dc00f899b000a 0x7e3668706800b) (w 0x9e02f8539029d 0x842041c3810771 0x8a206bc31304ae 0xab443940e58e76)))) (q (q (q (w 0x1a940f440f197de 0x4561be837e8217 0x1ec3ac8b7311f5 0x1c0421341298eee) (w 0x131c3bb8e430782 0x23ec37e8ca0825f 0x4be3bb8129025e 0x1ab431a83ad0e11)) (q (w 0x4bc47a85b9098e 0x32ac1e0412f8eee 0x12c1c641318eee 0x30403b82fa8097) (w 0x506075850e8277 0x3a620a5c2e3055d 0x2c2c05f414f881e 0x12e205fc1dd11f2))) (q (q (w 0x110c12a416383d2 0xac541416b888e 0x60e04a8a1282ef 0x1964393855316f5) (w 0x29a40c489c4831b 0x6265358a2113be 0x28fc0468c0f145d 0x290a046ca5514a2)) (q (w 0x33a20b7c9df02de 0x1cdc02b81a58006 0xc4078a1a8357 0x291c347838a836b) (w 0x291451681b50377 0x2e8c00189a31486 0x3450d88d31d5a 0x6ac01580030e7a)))))) (q (q (q (q (q (w 0x27620dac73700ae 0x63c613832b00aa 0x290c06589011346 0x268c51681bb0006) (w 0x290c2b480cb1746 0xc522800d2052 0xa620ddc02b00ae 0xc543ef82e7184a)) (q (w 0x3a94646889513b2 0x19ac13789a317ee 0x291c7da81070d1e 0x2e8c0018a2d148a) (w 0x6d40dd8543157e 0x26fc39e802b0356 0x1cec39b80570006 0x6d61fe80568357))) (q (q (w 0xd2a0ddc73b01b9 0x19645bd848b0e2a 0x75402841bd8056 0x224c173816c80a3) (w 0x27045298c89024a 0x287403a80dd14aa 0x7540de80510e2a 0x6ac39d80290056)) (q (w 0x28bc4b08a548053 0x1c545288a1d1382 0x33fc58080bb15ee 0x255446680e50efa) (w 0x1d0401581ab05ce 0x1d8408740bb8052 0x1c8c39d811d0312 0x6ac3be8339031a)))) (q (q (q (w 0xa405d81bb001a 0xd7c06b40e58e82 0x32bc1f7805d01af 0x18406b405d8356) (w 0x774096805d07e2 0x2c0c14a83190ca2 0xaec021853d15fe 0x1763378e2f0356)) (q (w 0xe14153814f001d 0x19bc0d58b03070e 0x23c43268b20801f 0x3c02e86d50da6) (w 0x3e0d5866f0a7a 0x28744ed8ecf1381 0x394007871514a2 0xac01480bb0e82))) (q (q (w 0x2952007c73b001a 0x2bdc5288a2f0716 0xac15d8b030e2a 0x30d44de405d801a) (w 0x31043b088e713ae 0x22dc45c810f10f6 0x13ba06bcb7b1932 0xc5413080c511c6)) (q (w 0x29440fa85830076 0x3a043a28b3b0dd6 0x220c45c88930e2a 0x402c43b8aa9164a) (w 0x192c06b8a6b14d2 0x2dec39d814d00ba 0xdec74b8743119a 0x6ec05d800f05d6))))) (q (q (q (q (w 0xa4006802b0356 0x32d452a400f82a6 0x3a014c9c1145e 0x1c5c002400f8e7a) (w 0x3e015800f00bb 0xaa05dc48109fd 0x33ac01540c580ba 0x39638c800481af)) (q (w 0x183430784b51995 0x26ec61a8a22823b 0x27541b481fe824b 0x14409b412d936a) (w 0x14604b8741001e 0xac0a6c2e700b9 0x2bd2028c8cd00a2 0xb6400288cf01be))) (q (q (w 0xac0a287410586 0xac79d800f012e 0x5143b28051028a 0x1c540e0414f80a2) (w 0x25c0158369063a 0x1440a2800f012a 0x5143b2810f029e 0x291a028c1d500a2)) (q (w 0x69404b414f83fe 0x1dc43f4415380a2 0x41240a74107820e 0x2d408389a305b2) (w 0xac1b4874102a6 0x3c04a8a1b063a 0x14404b8003137e 0x291c5608ce8816b)))) (q (q (q (w 0xac0c3881d1b72 0x286c4df80b513b2 0xc028800f012a 0x47c1854051812e) (w 0x41e02880da816b 0x53e02881551351 0x1df439a87330745 0xac1b489c51602)) (q (w 0x29ac00780951442 0x29a20a9c051008a 0xc5e380570e66 0x28840a98a431532) (w 0x3cc311802b138a 0x1440228a6b029e 0x2c0c0018a4282a7 0x29ac008866f00ae))) (q (q (w 0xc5c0e28eef04de 0x271416c815313be 0x28840158369029e 0x235c028800f012a) (w 0x15a0a9c0510056 0x556008805580aa 0x160c534824d195d 0x2ea40fa867d0d16)) (q (w 0x202445b8307153a 0x15c0018a43063a 0x3c04a83690022 0x3c04a8dcf0cde) (w 0x3bac41a8ab8830f 0x61c3b185cd1722 0x277c17b80011186 0x2714079866f02aa))))))) (q (q (q (q (q (q (w 0xac1b48153029e 0x15c0018a43020e 0x2540288a210022 0x5340a940f3801e) (w 0x36e2083c71b02ee 0x254015814d9e06 0x28840798a6b001e 0x41c02889df138a)) (q (w 0x37e06f83ae81e7 0x1df2083c71502ed 0x14451f833902aa 0x53e02b800307ae) (w 0x3f740a781550c45 0x286c6c789a2829f 0x1df43938aff0076 0x14400780950056))) (q (q (w 0x1b2c02b800301e6 0x3da20a9cb6100aa 0x54c02a80510efa 0x291c39c808a82a7) (w 0x1df45978b010076 0x15c00180f3036a 0x54c02880c505ce 0x3b6a02ac14f00aa)) (q (w 0x14cc0bc886b1612 0x37c0aa89a514aa 0x28bc51f8a1d000e 0x15c001814f00aa) (w 0x3cc028800f012a 0x1cd4006400787ae 0x3f74032802880ab 0xf8416d40298022)))) (q (q (q (w 0x270419b8a2f05ce 0x37c5da8a3f0022 0x224c7ee8051001e 0x1c50e8c870052) (w 0x2e62014c0f307ae 0x177c40d8add00ca 0xa44d287351dba 0x144007809506d2)) (q (w 0x3cc003801114aa 0xa61eb89c1143a 0x22e34283ab0d05 0xa638d802902ed) (w 0xa429e8b2f0189 0x2243468fe2829f 0x2d1c4cf408996f6 0x1d3c25a8caf07a2))) (q (q (w 0x2b745cc89bb1432 0x22444a88911072 0x14439a800d0ba2 0x37c3118b7b01e6) (w 0x53c01580290022 0x1ccc0078095000e 0xd9c50c414f800e 0x21a456e8b99133e)) (q (w 0x17447ef8585023a 0x25439c800d0056 0x53c07984cf001e 0xa400380110c46) (w 0x1d8c45f8088823b 0x3dc401583690ba2 0x3cc028800f012a 0x47439a800d0022))))) (q (q (q (q (w 0xa400380110c46 0x32c062411d829e 0x43c014811d029f 0x192014c0070022) (w 0x1e00380290022 0x2694000881d1bc9 0x1c543b289db1382 0x196101800c8053)) (q (w 0x36b44cb8ecf1736 0x3dcc09e8001103a 0xa540288001103a 0x14f457f80431606) (w 0x15c33782bb0052 0x3c04a80f30022 0x1c0158717000a 0x3b7c0328ec88053))) (q (q (w 0xa44ea899906d2 0x3c04a82bb1aca 0x4402b800701e6 0xac38b80050cde) (w 0x32c40e831e8053 0x286c674800106d2 0x1c5c002802913b2 0xc003800f012a)) (q (w 0x144015801100ae 0x28740a689c08053 0x1c087871513b6 0x3c04a802b0052) (w 0x4f61058576823b 0x14ba0a6cdc300ad 0xa408741538ff6 0x2b745cc812482ab)))) (q (q (q (w 0x22444a889110f6 0x1d400685d106da 0x3c04a87350e66 0x144015800701e6) (w 0xa40658043036e 0xdac7fb4089823a 0x24640968001103a 0x32c6b2808900ae)) (q (w 0x1c079800f012a 0x554015811d0052 0x145c0a9881e8113 0x286c18b80cb1aca) (w 0x2540aa808913b2 0x47400380f3001e 0x2f342e881768113 0x3dbc079871b0b0a))) (q (q (w 0x22408e80cb1746 0x15402880070052 0x496044800300ae 0x267c4cb8f391341) (w 0x32c5d18d65024a 0x2540038089023a 0xe740bb4125801e 0x27544eb89b51332)) (q (w 0x14438d8f6f024a 0x32c014800701e6 0x31408e80891746 0x1c569805c800f) (w 0xa61eb8a2f0a7a 0x32c4d08dcb1379 0x15c51b8717000a 0x275c01487690ee6)))))) (q (q (q (q (q (w 0x28bc003800f012a 0x32c0a8402987ae 0xa41038717000a 0xf5c51780070056) (w 0x1da417888ce8053 0x1c4c0078339119a 0x1a028c02b000e 0x144003871302b2)) (q (w 0x2e8c67440298052 0xbac77080570006 0x14601480d9000e 0x1584044c1090535) (w 0x2cac1a681eb0402 0x25c519876905e2 0x1cd40068011146e 0x144516800300ae))) (q (q (w 0x268206cc0070052 0x1c54517859b007a 0x1cd40068769137a 0x28cc02b802b000e) (w 0xa45168003012e 0xa602880d913ae 0x2a9c37982170525 0x1b143ad875d0d86)) (q (w 0x23644cb8e0b200a 0x21ac2098b7b0e82 0x3c04a80011126 0x43c0c98029096a) (w 0x14065846316f6 0x14f459987410e2e 0x2540148413000e 0x26a201ec02b001e)))) (q (q (q (w 0x14065803d1b9a 0xac08784630e2e 0x2ccc0a2800f012a 0xa420980070a7a) (w 0x310c062403d8e82 0x1c29e803d00ae 0x1464678176807b 0x32e01e800f026d)) (q (w 0x366002803d1a19 0x1406c83cb1e59 0x4ac62180751fde 0xf400380cb0e66) (w 0x39206cc0290826 0x2540a680071886 0x396014851b001e 0x344e78735119d))) (q (q (w 0x27140b384b501ca 0x27044da8029001e 0x4ac09b40e5807a 0x1c00780d901ca) (w 0x36601e80290826 0x22144388bf10115 0x62c5f088931136 0x3403a89c70d1a)) (q (w 0x12d406587350e66 0x23644e28167132e 0x2dec01e800f012a 0x153c28880290826) (w 0x3d5c5f040cb8aae 0x3ce46f875881cb 0xa41e583d714a5 0x36a084c733007a))))) (q (q (q (q (w 0x42406b40db807a 0x32c2a7803d01b6 0x144399807501b2 0x43c01e800f0e36) (w 0x19bc7e98122807b 0x17201ec03d000e 0x57a028c00705d6 0xec54489bf05a6)) (q (w 0xa420989a30ac2 0x1cbc00780950646 0x276401580510cde 0x15c00180070ee6) (w 0x291201dc03d0022 0x7445548e1f02f6 0x79433281ef0ffa 0x43ee84131512))) (q (q (w 0x2764169800f012a 0x268c01489bf007e 0xc003866f0e62 0x4601e801100ae) (w 0x1c3a182f50075 0x19ac0c940118022 0xa40078095137e 0x15c0018a4713b2)) (q (w 0x23201dc011007a 0x177c006801107ae 0xf401484130e6a 0x161460740518076) (w 0xc54079405d8ba2 0x7cc144868b04c2 0x21ec3ef87fb0f1e 0x1ccc03a8c9a811b)))) (q (q (q (w 0xb4c01f808d112a 0x27644df89a31512 0x19640b784b500ba 0x1c5c00282eb15ae) (w 0x340288b5b021e 0xac01d87350ed2 0xf40148413000e 0x4d400340118022)) (q (w 0x4401dc0970006 0x19ac16b4011807a 0x1ce452289bf0d1e 0x290c003801105e2) (w 0xf601d8029148e 0x290c01e80870019 0xec0148a471346 0x15c08b8cac807b))) (q (q (w 0xec0088007007a 0xbc4022871b02ee 0x31201ec0070022 0xf40018057022e) (w 0xee008803b000e 0x15c0018ce7029e 0x802001c71b02ee 0x1da401d82f10112)) (q (w 0x44001834d0a1a 0x441788045000e 0x5840084003800e 0x4e408b403b800e) (w 0xf600380110006 0x37c01d81510189 0xc0088007001e 0x1466ec8688808b)))))))) (q (q (q (q (q (q (q (w 0x1418a81b90e1d 0x1af438b8c8b01ca 0x197425a80110056 0x1cd402b869b0052) (w 0x11477f4005800e 0x1639c80050056 0x235c002803b021d 0x11400381390056)) (q (w 0x1cfa002c0110006 0xc00780df007a 0xf606280050022 0xac003813911ad) (w 0x1e0018011008a 0xf5c52a80871349 0xec014802b000e 0x4400780df008a))) (q (q (w 0x1ccc02b8005001a 0x5aa001c003007a 0x284c53a81210236 0x11b2002c003120a) (w 0x2a3c29b40078006 0x272c53689e5193e 0x3e0018a8114ea 0x26ba008c03f1be1)) (q (w 0x29b45408a131dbe 0x5a41c640298006 0x1174306402b80ee 0x1a9477e8b8f10d6) (w 0xf60018b548077 0xc74022c73b0305 0x15c0cc874880af 0x29242cc8e6b1472)))) (q (q (q (w 0x1ce400640578006 0x29b402b8a8080bb 0x28e202bc003007a 0xf402b85251cd6) (w 0x15e0018a6d1492 0x26ba03ac0030ced 0xc4f240878006 0x2360018a488113)) (q (w 0x147204ac0030ac9 0xc52b40978006 0x32e0018a38818b 0x27f206bc0031501) (w 0xc17c40d98006 0x37e0018a7481b7 0x2412084c003144d 0xc53641178006))) (q (q (w 0x48e00189ca823b 0x2de2092c00305f5 0xc4a0412b8006 0x4d60018dea825b) (w 0xe3a09bc0030485 0xc45541398006 0x53600188a2828b 0x32ca0a7c0031141)) (q (w 0xc26b41518006 0x556001843082a7 0x311a0acc0032001 0xc80b41618006) (w 0x5a60018cd082cf 0x1ba0b7c0030a4d 0xc076406f8006 0x5e6001856281db))))) (q (q (q (q (w 0x196a0bdc00311fd 0xc16041878006 0xe001813a8313 0x48a09dc5810019) (w 0x5c41cf418d80a6 0x666029811682e3 0x2e1a0d2c5bd05d9 0x161462c41ab8136)) (q (w 0x6de3698866836b 0x24720ddc6d304a5 0x19c400c41bd85c6 0x9601282be8033) (w 0x3b1a010c02101f1 0x125426840f98d2a 0x68e02f81a28383 0x34a2019c6710065))) (q (q (w 0x197c0c9402d805a 0x6fe63481be8327 0x1bea0e7c0610761 0x167401d41d18df2) (w 0x75639e800c8077 0x320f0c44d0019 0x169400641e58bde 0x7ae2d3800c83cf)) (q (w 0x320f9c5a90019 0x179400641f78b56 0x8162f3800c8407 0x32103c5e90019) (w 0x16bc006420f8be2 0x36227800c8423 0x5a10bc56708b1 0x159c00a40178ace)))) (q (q (q (w 0x8662b385c2802b 0x1cfa10ec5670bed 0x17ac22042298ace 0x73e33881ce8457) (w 0x1f6211ec7570221 0x59211fc97104b2 0x5cc698416583ba 0x48a121c0e3151a)) (q (w 0x93616380d90586 0x93e06f868d0139 0xc1a129c71701b1 0x6163e587cd030a) (w 0x19ec1838c730add 0x61446187630cfa 0x103c10e418586d2 0x34cc15e8c1502b6))) (q (q (w 0x36b40a78763010e 0xda408e881d1186 0x56e0bb81090306 0x1fe412accdd0245) (w 0x6142c581e302b6 0x45c0448715018a 0x60c34c8697023a 0xf1a0adc1770212)) (q (w 0x82c12483d507f6 0x19fc0fd81fd023e 0x1a640f483070612 0x95e3e581858d2e) (w 0x9c212cc7cd1b51 0x1a1c16c839903f6 0x21c21f8d89031e 0x95c0658d8506c6)))))) (q (q (q (q (q (w 0x7b43fa88850d1a 0x45c34b836904b2 0x232c3c888c50d32 0x19f405a82bc84af) (w 0x2d412b8762816b 0x45c3e5825903c6 0x2d61b486990d2e 0x7a412bc11f0491)) (q (w 0x1eac6d4825d8aee 0x19ec1838263901a 0x1d8c36386c90cfa 0x56c00480b51186) (w 0x47408b83150eaa 0x15409586990d2e 0x42439b818306d2 0x337404440b582ee))) (q (q (w 0x48c09687fb0c12 0xef42b7802f10be 0x31436386c90cf6 0x230c38a814f0ec6) (w 0x1a6408e811710d6 0x5dc084818306d2 0x47c08d8048805f 0x1b1c364867b0ae6)) (q (w 0x48c1b280868093 0xc1c18b80890c12 0x36a406c811f0592 0x15bc33f87170ae2) (w 0x1243b188cb0f22 0x160c01787cb0f9a 0x60c1b480b50eb2 0x1a2c39b812b00aa)))) (q (q (q (w 0x1a6434b811d022e 0x37c0bb824f02b2 0x4b45fd402f8212 0xef40448609010e) (w 0x1c5418380c5062e 0x3643b188c910e2 0x4241b487cb0e2e 0x2d608e81770ba2)) (q (w 0x19fc05a856b061d 0x4241b480df049e 0xbc3a887cb02ee 0xb646aa40b582b2) (w 0x36140438d89031e 0x1fd40ad81850196 0x162c2bb81ed0606 0x2d4343856f03f6))) (q (q (w 0x1d8c46288cb0f22 0x1a6434b868d022e 0xbf408e85d101be 0x1f2c0bb810906d2) (w 0x5643a788850f9a 0x162c12e402f805e 0x1b2433d80b58092 0x56e3e685d10d8e)) (q (w 0x1a6434b8117005e 0xbe0bb811d01be 0xc1c18782c504ad 0x19f433d8263030b) (w 0x230c3b186c70d92 0x1a5c08b8369005e 0x174408480df0d32 0x60a017c11d02ee))))) (q (q (q (q (w 0x23401781fb8e6e 0x1c54062402f82b2 0x564017805484af 0xa3c1698e04805f) (w 0x1a1c44387fb0512 0xc140f882c90f66 0x3864147425d8236 0x98e43d87fb0c82)) (q (w 0x996186867f0aed 0x1d8c08f837504b9 0x202442f8265118a 0x48c33281c504c6) (w 0x45c01e83bd0196 0x2340bb86990d2e 0x1a6434b80b484bb 0x2d633d86c90d8e))) (q (q (w 0xc34183811b04e5 0x20343d580b484c7 0x974363867d04c6 0xc543aa834d0112) (w 0x1a6434b811d022e 0x60c02a812b02ee 0x34cc01e40b58e6e 0xed446f8613092e)) (q (w 0x98a0c4c2b90312 0x1f0c2b784450cfe 0x62414487f70f26 0x1a5c08b8123038a) (w 0x15409581770d32 0x9ec2c187370306 0x1db434587590b7e 0x222c2b74189850a)))) (q (q (q (w 0x69c0b5825d8d0e 0x47c111823b0426 0x37c139830f0242 0x48608b81e30306) (w 0x37c090844504b9 0x32c40e780d28243 0xf40a683bd01a2 0x7d411c81cd0362)) (q (w 0x1d642df827b0b7a 0x74c0d740d18eda 0x15c408f80050446 0x22243d58687088a) (w 0x484404880b101a 0x5dc09181c501a2 0x160c02a812b01be 0x1db43ac85bf04f6))) (q (q (w 0x60c19081e3050a 0xc3a002c1170e6e 0x9cc431811f0f5e 0x1b1c33e8049057a) (w 0x62419081e3000a 0x5dc34c8697022e 0x1cdc0c180550256 0x2d43ac8583011a)) (q (w 0xbc3b6868b01be 0x532002c24f02b2 0x22433380f305c6 0x1d642df827b000a) (w 0x1db434580df016a 0x93c017808d02b2 0xbe1698086800b 0x1fec26f863b1aed))))))) (q (q (q (q (q (q (w 0x48a024c0b910a2 0x1c406540b5838a 0x21c05ccd690246 0x3463ff8af11a7a) (w 0x422069c0910fed 0x77405340f384aa 0x8407183bf0566 0xa3c15c80870152)) (q (w 0x34c05a82891f56 0x1902010c03d02ee 0x9417080cb0cca 0x21c05888031ad2) (w 0xa247d5828f03e2 0x3cc1c880b51aee 0x514404887b0ff6 0xbf408b80210232))) (q (q (w 0x32a010c03d0546 0x2e5c09140259ad2 0x34405c80a7810e 0x4243b687590b06) (w 0xf40108315062e 0x1a6434b811d0d16 0x860fe867d029a 0x344058c58500a9)) (q (w 0x349408e80871f56 0xd840a6803d016a 0x841b4810905fe 0x217c6d4402182ee) (w 0x2b92024c5850092 0x21c0248e3d0592 0xddc02a85850172 0x1a6408e811706ea)))) (q (q (q (w 0x48c6a180ca8093 0x1fdc05380b51ad2 0x1240bb809110ee 0x3460a68177007a) (w 0x160c308807102c5 0x9243ac812302ba 0xc8408481e90eda 0xc1c1878315062e)) (q (w 0x1fdc3ff879310e2 0x1c636486c7022e 0x21c3ac85830171 0x1e4c1838b97062a) (w 0x350c6b880ca81a7 0x48c0e280d310ee 0x12403880f30eda 0x1a5c346811d0d16))) (q (q (w 0x34401e86bb0d32 0x860a681770042 0xb8c57d85030295 0xd841b487d90212) (w 0x91c4b88d728093 0x55c10c80610396 0x19c5bb80550eb2 0x2fa038c76d069a)) (q (w 0x8fc4b880e318da 0x34617280bf8fb2 0x34e2c28c5b17d1 0x21ac434815b0121) (w 0x21c02a858517d2 0xbf408e811701a2 0x42426981770092 0x84044803d00e2))))) (q (q (q (q (w 0x93c00284d3029a 0x37c34b869902b2 0x160ac812b0d16 0x7ea010c0b90299) (w 0x25a002c159000a 0x2132048c5111a62 0x27c07b40f386b6 0xf41748c151a66)) (q (w 0x36ec3074121829a 0x2fa408441458ade 0x30ec0374157823a 0x81431a415b8a22) (w 0x5c052415d8986 0x9e412d8708802f 0x23d426387da814b 0x58c727875882c7))) (q (q (w 0x1ddc3ab838104f2 0x5343458159007a 0x16d40ac4163800a 0x1b4c03d815882d7) (w 0x56203dc0050986 0x1b540974189856a 0x4c40cb819f02e2 0x58c002868b02b2)) (q (w 0x18a097c0050312 0x184a098c1eb03ee 0x4bc3bb83b900f6 0x564551827b029a) (w 0x1b54094407b800a 0x56403d81970c56 0x1ee0978163000a 0x1ddc03d875902b1)))) (q (q (q (w 0x1ee097868b000a 0xf3a097c16b0009 0x19946d24163881a 0x214c41d812302d7) (w 0x56c04383f909b2 0x2342c181110a1e 0x56e075809b0196 0x12a432c8d4f0245)) (q (w 0x214c38487051076 0x4c36a84d904ee 0x4440ad808700de 0x160c04d80cb02ce) (w 0x56e0468aa30ed6 0x534002868b02b2 0x1c22097c03d025e 0x56455182770daa))) (q (q (w 0x1a2c01e87570bda 0x1409786190c36 0x741508088825f 0x143c0438dfd0556) (w 0x103c10b827f01ea 0x23404087571952 0x8bc1168123007a 0x1b4c0dd87090196)) (q (w 0x7cc55185b90b76 0x130c0ac876b0b6a 0x534002868b025e 0x1c24117827c825f) (w 0x20604084c30da6 0x18bc783810d0205 0x33c6cf41038c6a 0x1cc0ef810317b2)))))) (q (q (q (q (q (w 0x3e9c13e86f500fa 0x4bc3ac8081029a 0x1a2c002807b0ed6 0x18d40bf8b6280e7) (w 0x1c3436a864918c2 0x1dac0a680730e12 0x1ce345812f000a 0x1e3203ec01d010d)) (q (w 0x240448123026a 0x1cc26484c70196 0x1dac03d8759062a 0x1ce345812f000a) (w 0x1e3406581ab0079 0x22409180cf826a 0x1ec151807306a6 0x1dac3ac8315029a))) (q (q (w 0x1ce097868b000a 0x3ec6d8823f18dd 0xc640ef8d9f04fe 0x13ac31080130daa) (w 0x1cdc01e8539077a 0x4bc3b587590102 0x1cc046814d00f6 0x367a002c0050d16)) (q (w 0x562039c0130daa 0x3e841584005800a 0x3cc26c407b9dc6 0x93a040c5910236) (w 0x1d5c3e340f3800a 0x38cc82640fb8a8a 0x540ea41038b1e 0x5f200ac33b0626)))) (q (q (q (w 0x32c04681671742 0x554042410d81e6 0x56c062408581ea 0x186426484c3021a) (w 0x2a8c35785b50b06 0x9dc3ab815a8237 0x1c3438186d3007a 0x2a8c35785b50ed6)) (q (w 0x46c091412f829e 0x46e33c814f025e 0x44c5cd82e50111 0x1bc60280e30212) (w 0x137c26c80a90a22 0x314089c87f15e2 0x32c0b3810d02fa 0x46c3388123008e))) (q (q (w 0x23439b8183029e 0x19e407985830b6a 0x5f402381128237 0x32c046867901e6) (w 0x44e04d812302ce 0x3ba097c2ff0305 0xb2c084413583ba 0xb640914159849a)) (q (w 0x16fc6e8815b810e 0xae414e829b0466 0x5fc063815a82ff 0x41e08380c50212) (w 0x41a0adc3ed05dd 0x53c0bb410780a6 0x5ac12281ee82ff 0x2b7441e87e50ec6))))) (q (q (q (q (w 0x191443b887f1102 0xf440dc803f0cca 0x3cc279829f0246 0x4b40658177010e) (w 0x7f41ea813c8313 0xc440c2863d0d02 0x21b43b183651b42 0x1f343d48add103e)) (q (w 0x1ee43de8b250f96 0x199407e87bb0f7e 0x6240548123007e 0x60c02a812b06d2) (w 0x3cc08b81070e6e 0x4740848087031e 0x4b406580df02ee 0x88c0fc81e2827b))) (q (q (w 0x4e43648307023e 0x1542e882590ec6 0x1f2c56e88710622 0x362440e881b1046) (w 0x240c1845b06d2 0x4b409e8315068e 0x63c08b81070196 0x5dc08e8109010e)) (q (w 0xef401e411f81be 0x48a08fc11f0273 0x1cdc09581831c56 0x3cc084817700f2) (w 0xf208fc11f013a 0x47c09ec0c71ba2 0x404180829e823f 0x1abc47d86ad0192)))) (q (q (q (w 0x14e412b410197aa 0x5dc08080090346 0x48a004c11f0ed6 0x13ac1e88101978e) (w 0xf40bb80df0a72 0x42408f8009013a 0x2a46184009827a 0x21b443d87bd01fa)) (q (w 0x4b401f86650c1e 0xef4043811d0196 0x21c0c781770ba2 0x1824091811d0212) (w 0x16d410885bf06a6 0x5fc07980090b06 0x7ea07ec03d020e 0x37c0bb81d706d2))) (q (q (w 0x3f404e81230422 0x2639981090012 0x70207ec0c702b5 0x14c004410788ee) (w 0xe54370863c8013 0x2aa456e881d0ec6 0xa2c3fe87f70ff2 0x60c167831706d2)) (q (w 0x5dc04e8089010e 0x18c42e680530212 0xf44054810716f6 0x15d439b85b509d6) (w 0xf41f285390c42 0x141a083c009029a 0x1b9431e411f8846 0x20743b183950dc2))))))))) (q (q (q (q (q (q (q (q (w 0x1fdc3fc8aa915ba 0xc5c1b4828b0ffa 0x2240438183059e 0x14c0848177013a) (w 0x1cdc083811f0b9a 0x16d427583d10152 0x14e431085750012 0x41e01e83e5029a)) (q (w 0x3fc6b480751f85 0x4c1f280c103b2 0x2a341e4862101ea 0x41c2da853909d6) (w 0x48a060c14d007a 0x2240c180f59736 0x14c08480cb000a 0x30439b87330012))) (q (q (w 0x534060803d0136 0x60c07980f4800b 0x2404487330212 0x23143fd82548183) (w 0x30606080ca81eb 0x30207fc2cd0245 0x4ca060c73700a6 0x2fbc10e80e90086)) (q (w 0x24442038d6901d6 0x1d8c35d810795a2 0x1542e880f5029e 0x60c08e8369007a) (w 0x2402981090112 0x6b439b80c1000a 0x2340b08100800b 0x43c029810902ee)))) (q (q (q (w 0x14c06f4009800a 0x4a004c0090183 0x3c461440f5840e 0xe140aa86d7081e) (w 0x26399800881e3 0x2a6a080c7571535 0x3cc0918e2b0b9a 0x4240c18079013a)) (q (w 0x1cdc01e805302ee 0x367c080411f8012 0x9042fc4101880e 0x1b643ab41338202) (w 0x534080c1010266 0x26004811f007a 0x15143ec82e50485 0x42418b80ce823f))) (q (q (w 0x70c1348224819f 0x21240f482c503f2 0x21fc440883d00b6 0x16442c6866502fa) (w 0x44c0658161010e 0x48c01e809b01a2 0x2436e85fd0112 0x2340848117029a)) (q (w 0x60c06f80f3000a 0x44e39b805500a6 0xa8c067c0cf0245 0x14046814d0226) (w 0x14c39b81830012 0x1b5447d87028227 0x19c431c81950336 0x4dc28a80cb0992))))) (q (q (q (q (w 0x1444046876b018a 0x47c06780888267 0x60c099809b00de 0x2340a682a30e6e) (w 0x2406f811b000a 0x1ccc089805302ee 0x60c0958b988013 0x6b403c81090e6e)) (q (w 0x48a067c0530012 0x231c089cc411f26 0x1e404e8109019e 0x1ccc0d6805301be) (w 0x46e0be8122819f 0x50a08fc0e10196 0x101c2b88bed0232 0x10fc3e681630ce2))) (q (q (w 0x2a443583d102ce 0x34c0ab84bd028a 0x2342c28109031e 0x1cdc06840a9823a) (w 0x33c00280a9010e 0x2408e81770ba2 0x30cc0108086819f 0x53401e80cf0112)) (q (w 0x16140bb85d10212 0x474002808d00aa 0x53a067c00900a6 0x25c29280cb1ad2) (w 0x5dc04680cf02de 0x240028053023a 0x26615863e800b 0x1dbc0138e15056d)))) (q (q (q (w 0x77c082814b07ca 0x184c29c86210026 0x3852013c0050456 0x69456883c10d6a) (w 0x77c0a58105004e 0x1ccc11586130026 0x18841f285b5000a 0x2ec80f40278a72)) (q (w 0x1466d80670192 0x25e29c83e50b6a 0x802064c1651635 0x6746b940cf833e) (w 0xb8c1008cdb1636 0x143b78b7700ce 0x416309807a81a7 0x4660cb83830775))) (q (q (w 0x20bc14884af1a71 0x34846f887f10fe6 0x3492099c2d3007e 0x2a3407182e902e6) (w 0x246288816f0122 0x19c03881d10191 0xd72038c00505c6 0xd343b6866719b2)) (q (w 0x9ec12340c9800a 0xd343b6814b076a 0x4de00282e300ce 0x32a09ec7f31be1) (w 0x3da0a1c665077a 0x240c14183a902e2 0x1d641e0835100d2 0x39141a780410ede)))))) (q (q (q (q (q (w 0x1062da80050a72 0x18e43ab86fd0105 0x23ec3a9819d096e 0x16d43b785390082) (w 0x1d5c0944041800a 0xd3409b80990702 0x91c0774083800a 0x19c17182351636)) (q (w 0x16d466d8667012e 0x1f204bc005069a 0x23402380cb180a 0x48c01e80410136) (w 0x14c0448005029a 0x47400d80548083 0x48c0e282d30082 0x22a00dc0530112))) (q (q (w 0x36a4099806d0d8e 0x37c36e81170722 0x4ac02a81c5023a 0x32c27b81770082) (w 0x21dc3e18883077a 0x20043f2887f107a 0xf40a1878f1102 0x3cc091801b011a)) (q (w 0x14c04480050e66 0x14c043805303f6 0xf405880b88037 0x14c020811d0112) (w 0x484046814d0036 0x6e00280530036 0x1b5404180c900e1 0xb8c01e81370706)))) (q (q (q (w 0x6e002814d0036 0x61c5ce873301e5 0x14c04481230036 0x534013803c8083) (w 0x4bc3b140278036 0x173439b86850512 0x220448888831002 0x1e3c5a480cb10ee)) (q (w 0x1e407980df0796 0x274013811d0e66 0x5dc0e2801b030e 0x22409182d3007a) (w 0x9e0298041011a 0x21c01e821b0009 0x1060a68053004e 0x37c03c83cb0049))) (q (q (w 0x5dc020811d0e66 0x274091814d007a 0x9c04380890036 0x1874283402580a6) (w 0x1dbc06985410402 0x3b45a180cb080e 0x5341718187011a 0xf40298005069a)) (q (w 0x4aa013c01b004a 0x2d243b1404180a6 0x6e40bb80f300f2 0x94002814d00ce) (w 0x1b600d818700a6 0x5dc02480410e66 0x53439b8183007a 0x9a020c053004a))))) (q (q (q (q (w 0xb8c020876f019e 0x94002801b029a 0xb43248106804f 0x3941b080cb0296) (w 0x4ac079807900da 0x25c08e873300aa 0xf404e8187004e 0x19c0dc805302ee)) (q (w 0x94002801b029a 0x6e1018a9a800b 0x35c08181d502d1 0x26c04480b7000a) (w 0x941698122804b 0x22401e809b00de 0x5340298087011a 0x48a012c05301e6))) (q (q (w 0x39ac0658089003a 0x14c0468087004a 0x80c284401d807a 0x163c5a08108804b) (w 0x48c0238025180a 0x142a280d701c6 0x7401e80e1029a 0x76029808d0112)) (q (w 0x8f2012c5a1011d 0x9e3bb819f05a2 0x29a016ce6b04ad 0x22dc3fd803d0042) (w 0x4742cc802d05be 0x224002817701ae 0x86029801d011a 0x48c0e286651889)))) (q (q (q (w 0x149406b85990112 0x59c002811d0196 0x74029808d0042 0x21c6b4803c803b) (w 0xb60ea81828043 0x39b400280d7085e 0x10600280d70d36 0x35c34d878f0245)) (q (w 0x27402088b710f6 0x14c044808d003a 0x7600e8187000a 0x6464782790025) (w 0x2f478a80430daa 0x89a020c6710a9a 0x3aa2023c4c90ce2 0x19c402084c91afe))) (q (q (w 0xfdc07d40498eee 0x13aa02ac777033e 0x4ec02e849b189a 0x19e0f386310292) (w 0x1c2c36a81970069 0x12475482370462 0x153433884c90082 0x10601f813c806b)) (q (w 0xc8c2cf80b311a9 0x1b6353810a8093 0x2ac0e3887b037d 0x1d1c0b480cd116e) (w 0xc8c08b804900da 0x1406b80890306 0x1be00280d68093 0x1a038c0050d6d))))))) (q (q (q (q (q (q (w 0x140074007800a 0xa60028028801f 0x8a202bc00500ad 0x1240204005800a) (w 0x48c0e28121010e 0x1b741c8811d0d4e 0x43ee80cb003a 0x14c03780890306)) (q (w 0x12605a80cc8083 0x1bc0c183230082 0x1cec0298e6b0112 0x60c19180488083) (w 0x126029808900de 0x3ab40918011010d 0x32c36e839100a6 0x2f6c0f687f5077a))) (q (q (w 0x2aa419987e51172 0x2d473c80cd1102 0x37c2e28049029a 0x45c00e804101e6) (w 0x14c08e808900de 0x1060a181228023 0x46029801d0022 0x1bc04e89250245)) (q (w 0x752022c0450093 0x1240c18045001e 0x14c008809d0112 0x3e01e8011030e) (w 0x48c76780650125 0x224084811d00de 0x3ca008c00f00a6 0x10401e40458e76)))) (q (q (q (w 0x46029801d0022 0x274020cddb0245 0x1bc00781090022 0x3912007c0530112) (w 0x3a2008c3131b32 0x2e0413c82b703b6 0x184c0398013081a 0x39e406f82530c42)) (q (w 0x71448587fd1552 0x14c044806f0246 0x74007822b0a72 0xdc10480e88093) (w 0x367c0ef825f081a 0x188436a801304f2 0x9840044037822a 0x21c06d803f076a))) (q (q (w 0x2004144831500aa 0x3cc06f85371102 0x71406580370e76 0x60c08a8123006a) (w 0x7429c822b0092 0x3c029808900de 0x554092807a8013 0x32a01bc22b010a)) (q (w 0x1ddc09180350cca 0x5dc00e87770012 0x26007803d00a6 0xacc27681a70005) (w 0x15fc28283d10416 0xcfc13586411c96 0x2aa43c98e1f0cae 0x3cc3528583027e))))) (q (q (q (q (w 0x25640af87fd0fee 0x71466e8b9b0cca 0x20741cb81810246 0xdc0c1800106d2) (w 0x9fc004810902a6 0x32c36a801303be 0x14e4115809b0c42 0x134c01e814d02ee)) (q (w 0x1bc00785fd003a 0x60298089022e 0x1a431989270679 0x17b40cb87770a72) (w 0x261c3800a8007 0xb4c04381210039 0x14c000818d0112 0x42407f80888017))) (q (q (w 0x6000800b00a6 0x2e3a6802f0111 0x48a017c2030221 0xde04e806f0326) (w 0x7d41068e8101bd 0x22e43a285830022 0x21dc55483151106 0x61c0e2878f019a)) (q (w 0x4c01b81830246 0x8ac34d86210c26 0x1bc00e81210a72 0x14c0bb809d0112) (w 0x53401e800f0002 0x4840058122801f 0x2e029801d001e 0x222007c22b0209)))) (q (q (q (w 0x1bc00581090082 0x60008053013a 0x2ec48180a50ead 0x1b6c0a583b700c2) (w 0x404c82e30a72 0x16cc0e487108017 0x17ac5b88bff1206 0x188400586130702)) (q (w 0x1ddc00085390db6 0x42a6804a8017 0xedc0ae86128023 0xb8c02f819d03ee) (w 0x4ea00ec0010eee 0xde03f82051756 0xc420080390379 0xb8c0b28d4b036e))) (q (q (w 0x23e2020c0010ce2 0x12606382e502ca 0x1ddc0cb820702f1 0x4c23f84368097) (w 0x1c413c827b00c6 0x19c436a88d1191e 0x4338804880ab 0x1aac7a2801e8093)) (q (w 0x4403b81271d52 0x10cc70f803103ba 0x426486710a9a 0x441038b9480bf) (w 0x132433881e700ce 0x10c00c80050a9a 0x462a6804900be 0x475480fd00c5)))))) (q (q (q (q (q (w 0x11c128821e8033 0x19c4366801f1a96 0x2abc083401f8992 0x11e568810101d6) (w 0x1ec07486d71c5d 0xb8c0b280e715f6 0x5d402840498002 0x1cc206802b0dfe)) (q (w 0x8ac36d86210d56 0x14600086cd0a72 0x358a02fc09f1d61 0x17c03d83b703c2) (w 0x26431a81970daa 0x4101877705c6 0x81c102837880bf 0x4171809902a2))) (q (q (w 0x143c1c18b8080c3 0x417182b315f6 0x17e02f806080cf 0x50201ac7770069) (w 0x122030c407041e 0x794649404980ea 0x1be10280f480d3 0x4c4779827b0429)) (q (w 0xb44037863503d6 0x404c8777033e 0xdc0518ef880e3 0xeb400981e10276) (w 0x4c403181790096 0x1ddc13c827b00de 0xde0008071003a 0x12e36786ab0e11)))) (q (q (q (w 0x17ac5f780a100cd 0x2c08286d3081e 0x2152005c001004e 0xedc01c83e70802) (w 0x15403f8383037a 0x282013c0010082 0x6c03a806702ca 0xe600081050bd6)) (q (w 0x400a02ac0bf0001 0x43388031070e 0x1a2c00f80dc8063 0x8cc1a28018803f) (w 0x6600082210c12 0x2031c2e50001 0xcec000406f8392 0x1d6063800080e7))) (q (q (w 0x203dc2e30001 0x92c000407d99b2 0x2166e480008107 0x2044c7110001) (w 0x36bc000408b9696 0x24e0b68000811f 0x204bc0a10001 0x1b6c000409d81da)) (q (w 0x2863ec8000813f 0x2051c2210001 0x1824000407780ee 0x29e3878000814b) (w 0x204cc0990001 0x344000402b8056 0x600a80008157 0x5a00ac07b0015))))) (q (q (q (q (w 0x240d983130002 0x1ec053837b167a 0x1a004c0730106 0x2ac01e40179ed6) (w 0x754041c14d0242 0x22dc74480de8157 0x32c061873b0cca 0x48c05180310372)) (q (w 0x47405585890106 0x5dc1298053000e 0xf446c0403180a6 0x16cc39d84ed01e6) (w 0xc5404281b90cca 0x6405280a30196 0x14c003855100ea 0x48c018808304a6))) (q (q (w 0x4ea00cc05302ee 0x794034800d09ca 0x1a240d98088801b 0x1aac026845107d6) (w 0x1edc03b800d000a 0x1b4c2078bef0116 0x1ec03e810500fe 0x192006c14d007a)) (q (w 0xda416c8ec90052 0x474091800d0212 0x60c0bb8019010e 0x79a014c053000e) (w 0x5c1e884eb000a 0x60c028853901e6 0x4406586650212 0x14c0918029001a)))) (q (q (q (w 0x14c0bb814f007a 0x6cc00480d4801b 0x2cf405381d50013 0x64039807b06f6) (w 0x16242e88d828023 0x11409681d51932 0x4240c78177077a 0x64043800d0022)) (q (w 0xf40298007023a 0x3cc42854011829a 0x8240004017881a 0x4c04f80170056) (w 0x8ac29c8003022a 0xd40068019002a 0x9ec0e540018022 0xdec0538135076a))) (q (q (w 0xe039801900f6 0x314001871901b1 0x4400687770002 0x1bc754400180a6) (w 0x1414015833f1e52 0x367c0a3827f056e 0x1b5400981a103be 0x14e43108155013e)) (q (w 0x4400680190456 0xf402981390002 0x25c7824001829a 0x4140308ed703ca) (w 0x19c40b280330002 0x37a001c03d00f6 0x48c33280f900ba 0x59c065811d011a)))))))) (q (q (q (q (q (w 0x1c02980010006 0x4342c1805e8007 0x10c08c804b004e 0x31409a80370246) (w 0x74005809900e2 0x1ec001877703aa 0xe0a680530002 0x22dc43d80f3023d)) (q (w 0x23408e859905be 0xc084800100ae 0xb2005c00700a6 0x22f43c881231bca) (w 0xf4005808702ee 0x15c046859905be 0x47400080030212 0x94a005c00700a6))) (q (q (w 0x14c0058177005e 0x164027400d807a 0x20f445c81a900b6 0x9443f8aa90f82) (w 0xb6401f866502fa 0x1b7402e80f30246 0x17f40018109011a 0x32c006809d010e)) (q (w 0x4005801b02ce 0xf402980070332 0x6441e2816a8007 0x183c3e8806b0896) (w 0x210444687630ade 0x20ec435806d04e6 0x2041528add0f86 0x21344298ae110a2)))) (q (q (q (w 0x60c0da85d10a4a 0x41439d811d090a 0xc2c786dd002a 0x1a5403d8391011a) (w 0x48c0bb86a50d4e 0x3cc02081670196 0x14c00381990002 0x6dc082400b807a)) (q (w 0x232006c03d00f6 0x21ec00580010236 0x34065401180a6 0x163c3a288b70022) (w 0x2c000808d0006 0x152005c00700a6 0x14c03180a101e2 0x1b441d8806801b))) (q (q (w 0xfc26c899510a6 0x1b74043809d05b2 0x1a9404680030b1e 0x407980570bfa) (w 0x14c00381990cca 0x44006803c8023 0x48c00f80cb02ce 0x42400080f300ae)) (q (w 0x4600380530016 0x17340bd8b9101d1 0x21c04e8bed0152 0x46b4809b080e) (w 0x14c00586710006 0x3454091400b807a 0x32c046858f0e8a 0x400180110016))))) (q (q (q (w 0x60a6800700a6 0x59c3f74003821e 0x14c0038003011a 0xc34d80068017) (w 0x534023803c8023 0x1240a6401380ba 0x5601e80010026 0x21c08e800d0189)) (q (w 0x56416c8bdf0e2a 0x9bc45c81ff1882 0x4241b48edb063a 0x48c00980cb002a) (w 0x60c0bb869b030e 0x4003800300a6 0x56416c8020801b 0x4241b4831d03fe))) (w 0x1c0c181770246 0x9c00300a6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,241),(1,112),(2,15704997979),(3,124),(4,3914975527546114264746871468777563),(5,116561655169115),(6,15772328122),(7,8302003224200124760247),(8,109),(9,13490454714),(13,123709488177242),(17,881445952805585427905795817490),(28,4868335442881664415940511339315290),(29,4612122919274396975181),(30,214),(41,121),(46,1925210),(51,999917327729746070),(57,12953559227),(60,1080992561953177711),(61,12953526455),(67,10201530392),(70,14228062292),(71,117110941900953),(72,8265109735502949834841),(73,1878102208072736872),(74,1008925627771322520),(83,106115490046116),(87,2535581008154745409997303026270212),(96,1917034),(98,14362280022),(101,13422755912),(116,968380584794800279),(128,1058469621920243895),(130,968387182535835831),(132,12885884992),(137,15680272956738193154113),(142,15033368672),(145,983080),(166,182),(177,118211057582275),(187,1032312),(193,12483231802),(195,1966185),(197,29319919523416563444326425),(204,5),(234,1531994),(235,38387564218860326925877289),(242,122609976598618),(356,264946674236686412472698241028),(1064,3449173),(1085,3449189),(1090,3416427),(1092,3481963),(1160,122060220833993),(1438,869297544769233046),(1442,106390158035981836895903769),(1469,16107765865),(1497,4612172457220829257748),(1553,3121505),(1610,4612194985665400111152),(1716,118210990366873),(1797,13577366650333441097808),(1808,1630365194897940554),(1842,14020088508102268952661),(1846,1711436585126027349),(1867,869297544769233062),(1901,1711436585461358651),(1993,13577312605488443564073),(2041,563012082002853929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2472821 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x62c05683db0045 0x17445d984d90076 0x35a408e8091010e 0x163c0c381230202) (w 0x39b445b885110f6 0xc003808d0d36 0x60c0a6800100a6 0x5dc006801300ba)) (q (w 0x172009c03d00a6 0x61c00680130016 0x304005c73b0002 0x382c0498892801b) (w 0x24440658b7b096a 0x3c082811d03ca 0x1c03d817700f2 0x14c0008003001a))) (q (q (w 0x22e2007c03d0016 0x4e0848edb0226 0x60c0bb8079001e 0xc02980010016) (w 0x2d12007c007001a 0x2bc73285991846 0x1e400d811d030e 0x103c283851102ee)) (q (w 0x79403380e3010e 0x34003807b020a 0x14c00081990006 0xe404a40158016) (w 0x19c28380e3002a 0x23408281e5081e 0x4c029800100f6 0x5dc03c800f007a)))) (q (q (q (w 0x3400180530306 0x1400580070002 0x3e0ea80058016 0x1cc0478009014d) (w 0x2603d8b3d06f6 0x10fc062816301d1 0xf444448e210e2a 0x163c7368ff31172)) (q (w 0x7740078009011a 0x1ec74b8123167a 0x14c002817700f2 0x440038003001a) (w 0x3882002c0010016 0xcb419788850592 0x3254449836f06e2 0x61c1378f9303ae))) (q (w 0xc0bb80790246 0x40038199001a 0x424007800b00a6 0xa68053000a) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h50 h58 h59 h64 h84 h114 h115 h125 h127
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2472821 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3570,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1027 u5 5),(R Z4076 u127 127),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u115 Z1775 115),Z2439⟩,⟨⟨(R u71 Z313 71),Z3783,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1214 u84 84),Z4165,(R Z1214 u84 84),(R Z1214 u84 84)⟩,(R u70 Z1951 70),Z2716⟩,⟨⟨Z557,Z3931,Z557,Z557⟩,Z1431,Z2203,Z2904⟩,⟨⟨Z739,Z4000,Z739,Z739⟩,Z1565,(R Z2324 u105 105),Z3318⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3617,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1074 6),Z4094,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1825,Z2467⟩,⟨⟨(R u65 Z396 65),Z3859,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1321 u122 122),(R u71 Z2002 71),Z2767⟩,⟨⟨Z599,Z3948,Z599,Z599⟩,Z1487,Z2232,Z3096⟩,⟨⟨Z786,Z4020,Z786,Z786⟩,Z1617,Z2346,Z3380⟩⟩,⟨⟨⟨Z163,Z3661,Z163,Z163⟩,⟨(R u7 Z1118 7),Z4114,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1857,(R (R u50 (R Z2565 u49 49) 50) u58 58)⟩,⟨⟨Z451,Z3881,Z451,Z451⟩,Z1379,Z2043,Z2810⟩,⟨⟨(R u6 Z650 6),Z3964,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1511,Z2254,Z3158⟩,⟨⟨Z856,(R Z4038 u84 84),Z856,Z856⟩,(R u1 Z1644 1),Z2376,Z3437⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3739,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1163,Z4136,Z1163,Z1163⟩,(R u6 Z1914 6),(R u50 Z2661 50)⟩,⟨⟨Z507,Z3909,Z507,Z507⟩,Z1400,(R Z2143 u58 58),Z2863⟩,⟨⟨(R u7 Z695 7),Z3984,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1534,Z2271,Z3231⟩,⟨⟨(R Z945 u84 84),Z4058,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u50 Z1707 50),Z2395,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,Z4080,Z1041,Z1041⟩,Z1783,Z2448⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3806,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1291 u25 25) u58 58),(R u7 Z1965 7),(R Z2749 u113 113)⟩,⟨⟨Z566,Z3935,Z566,Z566⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2219 u105 105) u123 123),Z2909⟩,⟨⟨Z751,Z4008,Z751,Z751⟩,(R Z1582 u127 127),Z2332,Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3625,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1089 70),Z4100,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1830,Z2474⟩,⟨⟨Z421,Z3863,Z421,Z421⟩,Z1354,Z2011,Z2782⟩,⟨⟨Z610,Z3952,Z610,Z610⟩,Z1493,Z2236,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z795 1),Z4024,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1625,Z2358,Z3386⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3690,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1130 7),Z4120,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1874 u5 5),(R u115 Z2627 115)⟩,⟨⟨Z466,Z3885,Z466,Z466⟩,Z1383,Z2054,Z2821⟩,⟨⟨(R u70 Z661 70),Z3972,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1518,Z2258,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z876,(R Z4044 u84 84),Z876,Z876⟩,(R u65 Z1670 65),Z2380,Z3446⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3758,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1174,Z4142,Z1174,Z1174⟩,(R u6 Z1921 6),Z2665⟩,⟨⟨Z516,Z3913,Z516,Z516⟩,Z1407,Z2161,(R Z2880 u64 64)⟩,⟨⟨(R u7 Z706 7),Z3988,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1538,Z2278,Z3303⟩,⟨⟨Z972,(R Z4062 u127 127),Z972,Z972⟩,Z1721,Z2412,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3598,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1053 u69 69),Z4086,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1794,(R Z2459 u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3826,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1295 u58 58),(R u7 Z1978 7),Z2756⟩,⟨⟨Z575,Z3940,Z575,Z575⟩,(R u125 Z1458 125),Z2223,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z760,Z4012,Z760,Z760⟩,Z1587,Z2336,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3644,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1099 70),Z4104,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1839,Z2483⟩,⟨⟨Z431,Z3873,Z431,Z431⟩,(R (R Z1371 u89 89) u123 123),Z2023,(R Z2800 u114 114)⟩,⟨⟨(R Z628 u69 69),Z3956,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1499,Z2240,(R Z3104 u122 122)⟩,⟨⟨(R u65 Z821 65),Z4030,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1632,Z2362,Z3415⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3710,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1146 71),Z4124,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1890,(R (R u115 (R Z2642 u113 113) 115) u123 123)⟩,⟨⟨Z472,Z3900,Z472,Z472⟩,Z1388,Z2063,Z2836⟩,⟨⟨(R u70 Z673 70),Z3976,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1523,Z2262,(R u125 Z3188 125)⟩,⟨⟨Z898,Z4048,Z898,Z898⟩,Z1693,Z2385,Z3470⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3762,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1186,(R Z4146 u127 127),Z1186,Z1186⟩,(R u70 Z1935 70),(R u115 Z2679 115)⟩,⟨⟨Z526,Z3918,Z526,Z526⟩,Z1414,(R (R Z2167 u105 105) u122 122),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z720 71),Z3992,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1544,(R (R Z2299 u41 41) u61 61),Z3307⟩,⟨⟨Z976,Z4066,Z976,Z976⟩,(R Z1742 u114 114),Z2421,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1063 6),Z4090,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1820,Z2463⟩,⟨⟨(R u1 Z370 1),Z3830,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1994 71),(R u50 Z2760 50)⟩,⟨⟨Z580,Z3944,Z580,Z580⟩,Z1483,Z2227,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z777,Z4016,Z777,Z777⟩,(R Z1611 u64 64),Z2341,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3654,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z4110,Z1105,Z1105⟩,Z1849,Z2487⟩,⟨⟨Z440,Z3877,Z440,Z440⟩,Z1375,Z2034,(R Z2805 u114 114)⟩,⟨⟨(R u6 Z641 6),Z3960,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1506,Z2250,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z845,(R Z4034 u84 84),Z845,Z845⟩,Z1637,Z2369,Z3432⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3719,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1153 71),Z4130,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1903 u69 69),Z2647⟩,⟨⟨Z481,(R Z3905 u84 84),Z481,Z481⟩,Z1392,(R (R Z2138 u41 41) u58 58),(R u115 Z2845 115)⟩,⟨⟨(R u70 Z679 70),Z3980,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1529,Z2266,(R Z3210 u122 122)⟩,⟨⟨Z935,Z4052,Z935,Z935⟩,(R u50 Z1699 50),Z2389,Z3500⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3776,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1198,(R Z4161 u127 127),Z1198,Z1198⟩,(R u70 Z1946 70),Z2700⟩,⟨⟨Z551,Z3922,Z551,Z551⟩,(R Z1425 u84 84),Z2188,Z2896⟩,⟨⟨(R u71 Z727 71),Z3996,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1555,Z2304,(R Z3312 u127 127)⟩,⟨⟨Z1013,Z4072,Z1013,Z1013⟩,Z1746,(R Z2433 u127 127),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3585,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1034,Z4077,Z1034,Z1034⟩,Z1777,Z2440⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3801,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1215 u84 84),(R Z4166 u127 127),(R Z1215 u84 84),(R Z1215 u84 84)⟩,Z1952,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z560,Z3932,Z560,Z560⟩,Z1436,Z2205,Z2906⟩,⟨⟨Z745,Z4005,Z745,Z745⟩,Z1566,Z2329,Z3319⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3618,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1077 6),Z4097,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1826,Z2469⟩,⟨⟨(R u65 Z399 65),Z3860,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1322,(R u71 Z2003 71),Z2768⟩,⟨⟨(R Z601 u5 5),Z3949,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1488,Z2233,Z3097⟩,⟨⟨Z787,Z4021,Z787,Z787⟩,Z1619,Z2351,Z3382⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3663,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1124 7),Z4115,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1860,(R (R u50 (R Z2566 u49 49) 50) u58 58)⟩,⟨⟨Z457,Z3882,Z457,Z457⟩,Z1380,Z2045,Z2814⟩,⟨⟨(R u6 Z651 6),Z3969,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1512,Z2255,Z3178⟩,⟨⟨(R u50 Z858 50),(R Z4039 u84 84),(R u50 Z858 50),(R u50 Z858 50)⟩,(R u1 Z1647 1),Z2377,Z3439⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3741,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1168,Z4137,Z1168,Z1168⟩,(R u6 Z1915 6),(R u50 Z2662 50)⟩,⟨⟨Z510,Z3910,Z510,Z510⟩,Z1402,Z2154,Z2865⟩,⟨⟨(R u7 Z697 7),Z3985,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1535,Z2273,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z960,Z4059,Z960,Z960⟩,(R u50 Z1710 50),Z2398,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1043,Z4081,Z1043,Z1043⟩,(R u115 Z1784 115),Z2450⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3808,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1292 u25 25) u58 58),(R u7 Z1973 7),Z2753⟩,⟨⟨Z569,Z3936,Z569,Z569⟩,(R Z1452 u61 61),(R (R Z2220 u105 105) u123 123),Z2910⟩,⟨⟨Z752,Z4009,Z752,Z752⟩,(R Z1583 u127 127),Z2333,Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3632,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1091 70),(R Z4101 u127 127),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1833,Z2476⟩,⟨⟨Z424,Z3864,Z424,Z424⟩,Z1356,Z2016,Z2783⟩,⟨⟨Z612,Z3953,Z612,Z612⟩,Z1494,Z2237,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),Z4027,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1626,Z2359,Z3388⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3696,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1139 71),Z4121,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1875 u5 5),(R u115 Z2630 115)⟩,⟨⟨Z468,Z3886,Z468,Z468⟩,Z1384,Z2059,(R Z2829 u51 51)⟩,⟨⟨(R u70 Z664 70),Z3973,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1519,Z2259,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R (R Z894 u84 84) u114 114),(R Z4045 u84 84),(R (R Z894 u84 84) u114 114),(R (R Z894 u84 84) u114 114)⟩,(R u65 Z1673 65),Z2381,Z3456⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3759,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1176,Z4143,Z1176,Z1176⟩,(R u6 Z1923 6),Z2666⟩,⟨⟨Z519,Z3914,Z519,Z519⟩,Z1408,(R (R Z2164 u105 105) u122 122),(R Z2881 u64 64)⟩,⟨⟨Z709,Z3989,Z709,Z709⟩,Z1540,Z2285,Z3304⟩,⟨⟨Z973,Z4063,Z973,Z973⟩,Z1724,Z2413,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3602,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1056 u69 69),Z4087,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1799,(R Z2460 u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3827,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1307,(R u71 Z1988 71),Z2757⟩,⟨⟨Z577,Z3941,Z577,Z577⟩,(R Z1475 u89 89),Z2224,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z761,(R Z4013 u127 127),Z761,Z761⟩,Z1608,Z2337,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1100 70),Z4105,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1846,Z2484⟩,⟨⟨Z433,Z3874,Z433,Z433⟩,(R (R Z1372 u89 89) u123 123),Z2025,(R Z2801 u114 114)⟩,⟨⟨(R Z630 u69 69),Z3957,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1500,Z2241,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u65 Z824 65),(R Z4031 u127 127),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1634,Z2366,Z3417⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3712,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1148 71),Z4127,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1900 u69 69),(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩,⟨⟨Z473,Z3901,Z473,Z473⟩,Z1389,Z2117,(R u115 Z2838 115)⟩,⟨⟨(R u70 Z674 70),(R Z3977 u127 127),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1525,Z2263,(R u125 Z3193 125)⟩,⟨⟨Z899,Z4049,Z899,Z899⟩,Z1695,Z2386,Z3472⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3763,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1187,Z4158,Z1187,Z1187⟩,(R u70 Z1938 70),(R u115 Z2681 115)⟩,⟨⟨Z527,Z3919,Z527,Z527⟩,Z1417,(R (R Z2168 u105 105) u122 122),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z721 71),Z3993,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1547,(R Z2300 u61 61),Z3308⟩,⟨⟨Z977,Z4067,Z977,Z977⟩,(R Z1743 u114 114),(R Z2429 u127 127),Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3614,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u6 Z1069 6),Z4091,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1822,Z2464⟩,⟨⟨(R u1 Z373 1),Z3831,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1997 71),(R u50 Z2764 50)⟩,⟨⟨Z590,(R Z3945 u84 84),Z590,Z590⟩,Z1484,Z2228,Z3052⟩,⟨⟨Z778,Z4017,Z778,Z778⟩,(R Z1612 u64 64),Z2342,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3656,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,Z4111,Z1110,Z1110⟩,Z1850,(R u50 Z2560 50)⟩,⟨⟨Z443,Z3878,Z443,Z443⟩,Z1376,Z2035,Z2806⟩,⟨⟨(R u6 Z644 6),Z3961,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1508,Z2251,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z847,(R Z4035 u84 84),Z847,Z847⟩,Z1638,Z2371,Z3433⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3733,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1155 71),(R Z4131 u127 127),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1905,(R u50 Z2658 50)⟩,⟨⟨Z500,(R Z3906 u84 84),Z500,Z500⟩,Z1393,(R (R Z2140 u41 41) u58 58),(R Z2856 u127 127)⟩,⟨⟨Z686,(R Z3981 u84 84),Z686,Z686⟩,Z1530,Z2267,(R u59 Z3228 59)⟩,⟨⟨(R u115 Z937 115),Z4053,(R u115 Z937 115),(R u115 Z937 115)⟩,(R u50 Z1701 50),Z2390,Z3505⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3778,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1204,Z4162,Z1204,Z1204⟩,(R u70 Z1947 70),Z2703⟩,⟨⟨Z552,Z3924,Z552,Z552⟩,(R Z1427 u84 84),(R u59 Z2189 59),Z2898⟩,⟨⟨(R u71 Z729 71),Z3997,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1561,(R u125 Z2305 125),(R Z3313 u127 127)⟩,⟨⟨Z1019,Z4073,Z1019,Z1019⟩,Z1747,(R Z2434 u127 127),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1035,Z4078,Z1035,Z1035⟩,(R u115 Z1778 115),Z2442⟩,⟨⟨Z315,Z3803,Z315,Z315⟩,⟨Z1269,(R Z4167 u127 127),Z1269,Z1269⟩,Z1958,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z563,Z3933,Z563,Z563⟩,Z1442,Z2214,Z2907⟩,⟨⟨Z746,Z4006,Z746,Z746⟩,Z1571,Z2330,Z3320⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3619,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1079,Z4098,Z1079,Z1079⟩,Z1827,Z2470⟩,⟨⟨(R u65 Z405 65),Z3861,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1339,(R u71 Z2004 71),(R u50 Z2770 50)⟩,⟨⟨(R Z602 u5 5),Z3950,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1491,Z2234,Z3098⟩,⟨⟨Z789,Z4022,Z789,Z789⟩,Z1622,Z2356,Z3384⟩⟩,⟨⟨⟨Z189,Z3670,Z189,Z189⟩,⟨(R u7 Z1127 7),Z4118,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1866,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z460,Z3883,Z460,Z460⟩,Z1381,Z2049,Z2815⟩,⟨⟨(R u6 Z653 6),Z3970,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1513,Z2256,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u50 Z860 50),(R Z4040 u84 84),(R u50 Z860 50),(R u50 Z860 50)⟩,(R u1 Z1653 1),Z2378,Z3441⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3746,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1170,Z4138,Z1170,Z1170⟩,(R u6 Z1918 6),(R u50 Z2663 50)⟩,⟨⟨Z512,Z3911,Z512,Z512⟩,Z1404,Z2156,Z2866⟩,⟨⟨(R u7 Z701 7),Z3986,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1536,Z2275,Z3301⟩,⟨⟨Z962,Z4060,Z962,Z962⟩,Z1715,Z2409,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1045,Z4082,Z1045,Z1045⟩,(R u115 Z1786 115),(R Z2456 u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3818,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1293 u25 25) u58 58),(R u7 Z1976 7),(R u50 Z2754 50)⟩,⟨⟨Z572,(R Z3937 u127 127),Z572,Z572⟩,(R (R Z1453 u25 25) u61 61),(R Z2221 u123 123),Z2911⟩,⟨⟨Z755,Z4010,Z755,Z755⟩,(R Z1584 u127 127),Z2334,Z3335⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3641,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1095 70),Z4102,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1835,Z2477⟩,⟨⟨Z425,Z3866,Z425,Z425⟩,Z1365,Z2019,Z2793⟩,⟨⟨Z618,Z3954,Z618,Z618⟩,Z1496,Z2238,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z804 1),Z4028,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1627,Z2360,Z3401⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3707,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1142 71),(R Z4122 u127 127),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,(R u115 Z2639 115)⟩,⟨⟨Z469,Z3896,Z469,Z469⟩,Z1386,Z2060,(R u115 Z2833 115)⟩,⟨⟨(R u70 Z667 70),Z3974,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1520,Z2260,(R u125 Z3186 125)⟩,⟨⟨(R (R Z895 u84 84) u114 114),(R Z4046 u84 84),(R (R Z895 u84 84) u114 114),(R (R Z895 u84 84) u114 114)⟩,(R u65 Z1679 65),Z2382,Z3462⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3760,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1178,Z4144,Z1178,Z1178⟩,(R u6 Z1924 6),Z2667⟩,⟨⟨Z521,Z3915,Z521,Z521⟩,Z1411,(R Z2165 u105 105),Z2882⟩,⟨⟨(R u71 Z714 71),Z3990,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1541,Z2291,Z3305⟩,⟨⟨Z974,Z4064,Z974,Z974⟩,Z1730,Z2415,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3603,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1057,Z4088,Z1057,Z1057⟩,Z1810,(R Z2461 u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3828,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1309,(R u71 Z1991 71),(R u50 Z2758 50)⟩,⟨⟨Z578,Z3942,Z578,Z578⟩,Z1481,Z2225,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z772,(R Z4014 u127 127),Z772,Z772⟩,(R Z1609 u64 64),Z2339,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3652,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1102 70),Z4108,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1847,Z2485⟩,⟨⟨Z434,Z3875,Z434,Z434⟩,(R Z1373 u123 123),Z2028,(R Z2802 u114 114)⟩,⟨⟨Z633,Z3958,Z633,Z633⟩,Z1502,Z2242,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u65 Z830 65),(R Z4032 u84 84),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1635,Z2367,Z3422⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3713,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1150 71),Z4128,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1901 u69 69),(R (R u115 Z2645 115) u123 123)⟩,⟨⟨Z474,Z3902,Z474,Z474⟩,Z1390,Z2132,(R u115 Z2839 115)⟩,⟨⟨(R u70 Z676 70),(R Z3978 u127 127),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1526,Z2264,(R u125 Z3194 125)⟩,⟨⟨Z900,Z4050,Z900,Z900⟩,(R u50 Z1696 50),Z2387,Z3481⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3764,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1191,Z4159,Z1191,Z1191⟩,(R u70 Z1940 70),Z2690⟩,⟨⟨Z548,Z3920,Z548,Z548⟩,Z1420,(R Z2169 u122 122),Z2892⟩,⟨⟨(R u71 Z723 71),Z3994,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1549,(R (R Z2301 u41 41) u61 61),Z3309⟩,⟨⟨Z1004,Z4068,Z1004,Z1004⟩,(R Z1744 u114 114),(R Z2431 u127 127),Z3550⟩⟩⟩,⟨⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨(R u6 Z1071 6),Z4092,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1823,Z2465⟩,⟨⟨(R u1 Z379 1),Z3832,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1999 71),(R u50 Z2765 50)⟩,⟨⟨Z592,(R Z3946 u84 84),Z592,Z592⟩,Z1485,Z2229,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z781,Z4018,Z781,Z781⟩,(R Z1613 u64 64),Z2343,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3658,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1113 7),(R Z4112 u127 127),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1851,(R (R u50 (R Z2562 u49 49) 50) u58 58)⟩,⟨⟨Z446,Z3879,Z446,Z446⟩,Z1377,Z2038,Z2808⟩,⟨⟨(R u6 Z647 6),Z3962,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1509,Z2252,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u50 Z849 50),(R Z4036 u84 84),(R u50 Z849 50),(R u50 Z849 50)⟩,Z1639,Z2372,Z3434⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3735,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1156 71),Z4132,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1909 6),(R u50 Z2659 50)⟩,⟨⟨Z501,Z3907,Z501,Z501⟩,Z1394,(R (R Z2141 u41 41) u58 58),Z2859⟩,⟨⟨(R u7 Z688 7),(R Z3982 u84 84),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1531,Z2268,(R u59 Z3229 59)⟩,⟨⟨(R u115 Z939 115),Z4054,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1704,Z2392,Z3509⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3780,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1210 u84 84),Z4163,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u70 Z1949 70),Z2704⟩,⟨⟨Z553,Z3929,Z553,Z553⟩,Z1428,(R Z2192 u41 41),Z2901⟩,⟨⟨(R u71 Z730 71),Z3998,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1562,(R u125 Z2310 125),(R Z3314 u127 127)⟩,⟨⟨Z1022,Z4074,Z1022,Z1022⟩,Z1751,Z2435,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3591,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1037,Z4079,Z1037,Z1037⟩,(R u115 Z1780 115),Z2444⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3805,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1286,(R u7 Z1962 7),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z565,Z3934,Z565,Z565⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2217 u105 105) u123 123),Z2908⟩,⟨⟨Z749,Z4007,Z749,Z749⟩,Z1572,Z2331,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3620,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1086 70),Z4099,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1828,Z2473⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3862,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1353,Z2005,(R u50 Z2771 50)⟩,⟨⟨Z607,Z3951,Z607,Z607⟩,Z1492,Z2235,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z792,Z4023,Z792,Z792⟩,Z1623,Z2357,Z3385⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3689,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1129 7),Z4119,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1869,(R u115 Z2626 115)⟩,⟨⟨Z463,Z3884,Z463,Z463⟩,Z1382,Z2051,Z2820⟩,⟨⟨Z656,Z3971,Z656,Z656⟩,Z1514,Z2257,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u50 Z863 50),(R Z4043 u84 84),(R u50 Z863 50),(R u50 Z863 50)⟩,(R (R Z1661 u41 41) u49 49),Z2379,Z3445⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3756,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1172,(R Z4139 u127 127),Z1172,Z1172⟩,(R u6 Z1920 6),Z2664⟩,⟨⟨Z513,Z3912,Z513,Z513⟩,Z1405,Z2158,Z2869⟩,⟨⟨(R u7 Z704 7),Z3987,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1537,Z2276,Z3302⟩,⟨⟨Z963,Z4061,Z963,Z963⟩,Z1720,Z2410,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1051 u69 69),Z4085,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u115 Z1789 115),(R Z2458 u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3823,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1294 u25 25) u58 58),(R u7 Z1977 7),Z2755⟩,⟨⟨Z574,(R Z3938 u127 127),Z574,Z574⟩,(R (R Z1454 u25 25) u61 61),(R (R Z2222 u105 105) u123 123),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z758,Z4011,Z758,Z758⟩,(R Z1586 u127 127),Z2335,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3642,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1097 70),Z4103,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1837,Z2482⟩,⟨⟨Z428,Z3868,Z428,Z428⟩,(R (R Z1370 u89 89) u123 123),Z2022,Z2794⟩,⟨⟨(R Z627 u69 69),Z3955,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1497,Z2239,(R Z3103 u123 123)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4029,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1629,Z2361,Z3403⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3708,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1144 71),Z4123,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1889,(R (R u115 (R Z2641 u113 113) 115) u123 123)⟩,⟨⟨Z471,Z3897,Z471,Z471⟩,Z1387,Z2061,Z2835⟩,⟨⟨(R u70 Z670 70),Z3975,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1522,Z2261,(R u125 Z3187 125)⟩,⟨⟨(R (R Z897 u84 84) u114 114),(R (R Z4047 u84 84) u127 127),(R (R Z897 u84 84) u114 114),(R (R Z897 u84 84) u114 114)⟩,(R (R Z1687 u105 105) u113 113),Z2383,Z3469⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3761,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1181,Z4145,Z1181,Z1181⟩,(R u6 Z1925 6),(R u115 Z2678 115)⟩,⟨⟨Z522,Z3916,Z522,Z522⟩,Z1413,(R (R Z2166 u105 105) u122 122),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z717 71),Z3991,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1543,(R (R Z2297 u41 41) u61 61),Z3306⟩,⟨⟨Z975,Z4065,Z975,Z975⟩,Z1741,Z2419,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3606,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1060 6),(R Z4089 u127 127),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1817,Z2462⟩,⟨⟨Z368,Z3829,Z368,Z368⟩,Z1312,(R u71 Z1993 71),(R u50 Z2759 50)⟩,⟨⟨Z579,Z3943,Z579,Z579⟩,Z1482,Z2226,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z775,(R Z4015 u84 84),Z775,Z775⟩,(R Z1610 u64 64),Z2340,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3653,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1103 70),Z4109,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1848,Z2486⟩,⟨⟨Z437,Z3876,Z437,Z437⟩,(R (R Z1374 u89 89) u123 123),Z2033,(R Z2804 u114 114)⟩,⟨⟨(R u6 Z638 6),Z3959,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1505,Z2243,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4033 u84 84),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1636,Z2368,Z3424⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3715,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1152 71),Z4129,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1902 u69 69),(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨Z478,Z3904,Z478,Z478⟩,Z1391,Z2135,(R u115 Z2844 115)⟩,⟨⟨(R u70 Z677 70),Z3979,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1528,Z2265,Z3200⟩,⟨⟨(R Z924 u51 51),Z4051,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1698,Z2388,Z3498⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3775,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1193,Z4160,Z1193,Z1193⟩,(R u70 Z1944 70),(R (R Z2699 u84 84) u114 114)⟩,⟨⟨Z550,Z3921,Z550,Z550⟩,(R Z1422 u84 84),Z2170,Z2893⟩,⟨⟨(R u71 Z726 71),Z3995,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1550,(R (R Z2302 u41 41) u61 61),Z3310⟩,⟨⟨Z1006,Z4069,Z1006,Z1006⟩,(R Z1745 u114 114),(R Z2432 u127 127),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3616,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1073 6),Z4093,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1824,Z2466⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3854,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2000 71),(R u50 Z2766 50)⟩,⟨⟨Z596,Z3947,Z596,Z596⟩,Z1486,Z2230,Z3095⟩,⟨⟨Z784,Z4019,Z784,Z784⟩,Z1616,Z2345,Z3378⟩⟩,⟨⟨⟨Z161,Z3660,Z161,Z161⟩,⟨(R u7 Z1116 7),Z4113,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1852,(R (R u50 (R Z2563 u49 49) 50) u58 58)⟩,⟨⟨Z450,Z3880,Z450,Z450⟩,Z1378,Z2039,Z2809⟩,⟨⟨(R u6 Z648 6),Z3963,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1510,Z2253,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u50 Z854 50),(R Z4037 u84 84),(R u50 Z854 50),(R u50 Z854 50)⟩,Z1640,Z2374,Z3436⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3737,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1158,Z4135,Z1158,Z1158⟩,(R u6 Z1912 6),(R u50 Z2660 50)⟩,⟨⟨Z506,Z3908,Z506,Z506⟩,Z1395,(R (R Z2142 u41 41) u58 58),Z2862⟩,⟨⟨(R u7 Z691 7),Z3983,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1533,Z2269,(R u59 Z3230 59)⟩,⟨⟨(R u115 Z942 115),Z4055,(R u115 Z942 115),(R u115 Z942 115)⟩,(R u50 Z1705 50),Z2394,Z3510⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3782,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1212 u84 84),(R Z4164 u127 127),(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u70 Z1950 70),Z2710⟩,⟨⟨Z556,Z3930,Z556,Z556⟩,Z1430,Z2201,Z2902⟩,⟨⟨(R u71 Z732 71),Z3999,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1563,(R u125 Z2318 125),Z3317⟩,⟨⟨(R Z1025 u5 5),Z4075,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1772 u51 51),Z2436,Z3569⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
