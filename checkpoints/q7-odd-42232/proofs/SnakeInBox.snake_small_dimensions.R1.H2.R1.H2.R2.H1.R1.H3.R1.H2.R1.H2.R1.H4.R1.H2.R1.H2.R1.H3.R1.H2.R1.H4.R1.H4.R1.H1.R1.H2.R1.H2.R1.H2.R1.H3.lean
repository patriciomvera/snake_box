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
private def s2472821 : Store4 := (node (node (node (node (node (lf 286739) (lf 35738222026805) (lf 9445746396616225063072) (lf 12885426193)) (node (lf 117110136348821) (lf 5167947843) (lf 16175194287) (lf 128655746220096)) (node (lf 1351717) (lf 62128917192781) (lf 1157563658807279808) (lf 1351717)) (node (lf 12953460911) (lf 136903761928345) (lf 3375461) (lf 12953460911))) (node (node (lf 1613957) (lf 106115557138589) (lf 1908841) (lf 117657945423896)) (node (lf 84628054252200188107194376) (lf 14430036163) (lf 9445818464106941382832) (lf 128657088397396)) (node (lf 15637880997) (lf 121510330671253) (lf 3162383) (lf 15637880997)) (node (lf 103366442524820) (lf 53332555767885) (lf 3424633) (lf 103366442524820))) (node (node (lf 1302663) (lf 69823350956063) (lf 61030211084363) (lf 131953475846196)) (node (lf 12684894365) (lf 120410282221763) (lf 1153058409375531192) (lf 14630764634)) (node (lf 837765199746654370) (lf 48934106603593) (lf 3506485) (lf 837765199746654370)) (node (lf 35737953542169) (lf 139103053717661) (lf 3441023) (lf 35737953542169))) (node (node (lf 10134659219) (lf 106115691421857) (lf 68726792478797) (lf 105565599039546)) (node (lf 35736342732825) (lf 5436465227) (lf 17249050813) (lf 35736342732825)) (node (lf 11879702699) (lf 123709622509781) (lf 3375445) (lf 11879702699)) (node (lf 12416622745) (lf 12986944728738600517712) (lf 13422362631) (lf 12416622745)))) (node (node (node (lf 1597575) (lf 33539064504349) (lf 195720318353444) (lf 15033171985)) (node (lf 100615985504407) (lf 5704884293) (lf 1974385) (lf 12885934144)) (node (lf 12148121765) (lf 132506252353741) (lf 3219847) (lf 12148121765)) (node (lf 16174686381) (lf 51133398212635) (lf 3506533) (lf 16174686381))) (node (node (lf 1237127) (lf 139100905971885) (lf 66528037642313) (lf 131951596797976)) (node (lf 7969822190145161576584) (lf 57729796874249) (lf 991287) (lf 14228111444)) (node (lf 1044931881714614408) (lf 118761551593620) (lf 3490073) (lf 1044931881714614408)) (node (lf 105015642742935) (lf 68725987057693) (lf 3187075) (lf 105015642742935))) (node (node (lf 1695903) (lf 106115691405495) (lf 1630363545496281130) (lf 102266795671606)) (node (lf 1302559) (lf 6241755211) (lf 1925339) (lf 138553498501216)) (node (lf 3288703013) (lf 66526963769431) (lf 3440955) (lf 3288703013)) (node (lf 106115288719541) (lf 53332690034719) (lf 12214902838) (lf 106115288719541))) (node (node (lf 1220629) (lf 141300197728433) (lf 132507057873101) (lf 119859250413626)) (node (lf 123708011454623) (lf 16040730831) (lf 1720444884026638398) (lf 123708011454623)) (node (lf 11745452199) (lf 123709622509769) (lf 3490133) (lf 11745452199)) (node (lf 136902151184537) (lf 12986944727638820388896) (lf 15033171975) (lf 136902151184537)))) (node (node (node (lf 873787397950718084) (lf 35738221977645) (lf 16040927431) (lf 16912449553)) (node (lf 118209782145171) (lf 918844288368394372) (lf 13577312605488510992432) (lf 123158724870216)) (node (lf 12282355879) (lf 8855446076609772716176) (lf 3514795) (lf 12282355879)) (node (lf 1482805) (lf 1558297154224209946) (lf 3391851) (lf 1482805))) (node (node (lf 13490135177) (lf 9298023808193998979228) (lf 1974505) (lf 100067638165556)) (node (lf 50031738707987) (lf 128106595147973) (lf 2039929) (lf 131955757547606)) (node (lf 1400875) (lf 119311441649815) (lf 3309867) (lf 1400875)) (node (lf 855785096552431766) (lf 139103322218715) (lf 3416479) (lf 855785096552431766))) (node (node (lf 270353) (lf 105015911309471) (lf 1071986469458493610) (lf 117659958689846)) (node (lf 10671579287) (lf 14027432139) (lf 2072701) (lf 138554169589866)) (node (lf 11879686309) (lf 53332287332377) (lf 3440961) (lf 11879686309)) (node (lf 12953526455) (lf 69825364451407) (lf 16644087928) (lf 12953526455))) (node (node (lf 46731190542357) (lf 9445602263833815416992) (lf 1135039063399415980) (lf 136351925076026)) (node (lf 7084274890716363292816) (lf 16040714439) (lf 141304224686305) (lf 7084274890716363292816)) (node (lf 16040452263) (lf 119311441666201) (lf 3440987) (lf 16040452263)) (node (lf 1414164371881812010) (lf 123709890961617) (lf 16912449543) (lf 1414164371881812010)))) (node (node (node (lf 565253) (lf 68723570810925) (lf 15973810342) (lf 100065759117336)) (node (lf 1253401) (lf 13490512067) (lf 9445818464107210014928) (lf 13422805064)) (node (lf 12282290339) (lf 1531272257522401300) (lf 3178765) (lf 12282290339)) (node (lf 1387141674136010772) (lf 68725987057755) (lf 3441009) (lf 1387141674136010772))) (node (node (lf 1679517) (lf 35738356211759) (lf 136905372803273) (lf 116560312827956)) (node (lf 6241361941) (lf 58829979623499) (lf 140754200363192) (lf 123159932829786)) (node (lf 10994520702001000833058) (lf 118761685827734) (lf 3375413) (lf 10994520702001000833058)) (node (lf 31339772813337) (lf 123709890928797) (lf 3539325) (lf 31339772813337))) (node (node (lf 1319057) (lf 11806208975238779568160) (lf 62129722712141) (lf 131953610063926)) (node (lf 14966841503) (lf 14832738501) (lf 1711436585126035516) (lf 16107159664)) (node (lf 1433647) (lf 66526963769417) (lf 3424579) (lf 1433647)) (node (lf 16711622839) (lf 122610245099727) (lf 12080021511) (lf 16711622839))) (node (node (lf 117108257235091) (lf 13624729795) (lf 69826438324303) (lf 116561118134336)) (node (lf 11208532131) (lf 53331750412361) (lf 141303956250817) (lf 11208532131)) (node (lf 62126769446959) (lf 119311307448473) (lf 3408225) (lf 62126769446959)) (node (lf 1414164371814563866) (lf 9445746397716005191888) (lf 12080021521) (lf 1414164371814563866))))) (node (node (node (node (lf 9518817198302440767492) (lf 35738222026797) (lf 7046996005) (lf 13422362641)) (node (lf 6641530511650192507012) (lf 46734412161093) (lf 16040943823) (lf 131954281152576)) (node (lf 3557072931) (lf 62128917192777) (lf 3162371) (lf 3557072931)) (node (lf 16174686383) (lf 8265118743802991411352) (lf 3391845) (lf 16174686383))) (node (node (lf 73735) (lf 139101174472885) (lf 8121098345) (lf 119856968712216)) (node (lf 119307280507029) (lf 14430101703) (lf 9445818463007429755056) (lf 131955623329876)) (node (lf 15637881009) (lf 120960776315076) (lf 3211535) (lf 15637881009)) (node (lf 101167217803412) (lf 68725987057749) (lf 3449251) (lf 101167217803412))) (node (node (lf 1433735) (lf 69823216705591) (lf 61030211084331) (lf 136351522422836)) (node (lf 12684861589) (lf 981897982156300482) (lf 2072811) (lf 128657893703776)) (node (lf 1053944579064430763) (lf 66526426882133) (lf 3522869) (lf 1053944579064430763)) (node (lf 66524816023605) (lf 1826911) (lf 3506559) (lf 66524816023605))) (node (node (lf 10403094675) (lf 141300197744829) (lf 8389533805) (lf 109963645616186)) (node (lf 53330676293661) (lf 7449731147) (lf 16980353213) (lf 53330676293661)) (node (lf 11879702695) (lf 119311441764553) (lf 3391829) (lf 11879702695)) (node (lf 16711622837) (lf 12986944728738600517664) (lf 14227767303) (lf 16711622837)))) (node (node (node (lf 1335443) (lf 68723570860085) (lf 195720049623076) (lf 16107044881)) (node (lf 118208171548823) (lf 117111747289283) (lf 62129856946225) (lf 116561655005256)) (node (lf 810742502000967812) (lf 132506252353737) (lf 3416479) (lf 810742502000967812)) (node (lf 132504104607917) (lf 1558297154291458122) (lf 3539301) (lf 132504104607917))) (node (node (lf 1368199) (lf 139100905971869) (lf 1621361844068098120) (lf 136349643374616)) (node (lf 1269787) (lf 99135754527527676485877828) (lf 1040471) (lf 119861129461846)) (node (lf 1044936279761125512) (lf 120960574849172) (lf 3522841) (lf 1044936279761125512)) (node (lf 104465954168998) (lf 68725718556749) (lf 3219847) (lf 104465954168998))) (node (node (lf 1695919) (lf 106115691372719) (lf 1630362445917274154) (lf 105565330604086)) (node (lf 10805829783) (lf 6241787981) (lf 1925307) (lf 15033417824)) (node (lf 4094009381) (lf 66526426882073) (lf 3506491) (lf 4094009381)) (node (lf 12416639157) (lf 69825498701911) (lf 12885426181) (lf 12416639157))) (node (node (lf 29138736029715) (lf 9445602264933595545776) (lf 139104396091597) (lf 123157785346106)) (node (lf 123705863938201) (lf 13893198023) (lf 141304224751857) (lf 123705863938201)) (node (lf 12819226795) (lf 136904298930391) (lf 3539285) (lf 12819226795)) (node (lf 16711622809) (lf 141302345490653) (lf 16107044871) (lf 16711622809)))) (node (node (node (lf 73733) (lf 35738221977629) (lf 16040927399) (lf 1032209)) (node (lf 118209782210711) (lf 954875284611965060) (lf 132507057856721) (lf 128656283091016)) (node (lf 1433767) (lf 1744981) (lf 3547567) (lf 1433767)) (node (lf 1387141674337476644) (lf 999920078253801626) (lf 3457387) (lf 1387141674337476644))) (node (node (lf 7379382255801213173892) (lf 1564735) (lf 16712016073) (lf 102266661453876)) (node (lf 120409073901723) (lf 119310502125705) (lf 1693419987324829752) (lf 136353804124246)) (node (lf 58827831877675) (lf 122609976533143) (lf 3178801) (lf 58827831877675)) (node (lf 104465886920854) (lf 139103053766869) (lf 3441021) (lf 104465886920854))) (node (node (lf 401425) (lf 864796144299262110) (lf 1941613) (lf 119858981978166)) (node (lf 12819095707) (lf 15906480331) (lf 208915598770268) (lf 15704506474)) (node (lf 12684992677) (lf 66526426865737) (lf 3506497) (lf 12684992677)) (node (lf 106115288719513) (lf 123710025195735) (lf 1032197) (lf 106115288719513))) (node (node (lf 46732801155093) (lf 5033730115) (lf 1080994218401956012) (lf 138550948364346)) (node (lf 8265006124671624773776) (lf 16040845519) (lf 141304224686273) (lf 8265006124671624773776)) (node (lf 16040583343) (lf 136903762043033) (lf 3490139) (lf 16040583343)) (node (lf 1414164371881811994) (lf 141302345474265) (lf 1032199) (lf 1414164371881811994)))) (node (node (node (lf 1122437) (lf 68723570810909) (lf 15570878630) (lf 105563317338136)) (node (lf 84628054252200188107210772) (lf 118211393167559) (lf 9445818464107210014896) (lf 117661971955796)) (node (lf 12282355879) (lf 1531274456545656852) (lf 3195149) (lf 12282355879)) (node (lf 11363464596172608667668) (lf 53332555816989) (lf 3457393) (lf 11363464596172608667668))) (node (node (lf 1679533) (lf 35738356211743) (lf 16712081641) (lf 117659824472116)) (node (lf 10537361557) (lf 58829979639883) (lf 140754200232120) (lf 128657491050586)) (node (lf 10994736874783114616866) (lf 122060220711062) (lf 3391797) (lf 10994736874783114616866)) (node (lf 35737953558553) (lf 139103322218701) (lf 3359103) (lf 35737953558553))) (node (node (lf 1450129) (lf 11806208975238779502624) (lf 8389501035) (lf 136351656640566)) (node (lf 8191210140627843104918) (lf 15906480325) (lf 1711436585126035516) (lf 138555109113976)) (node (lf 3288719403) (lf 53332287234073) (lf 3457353) (lf 3288719403)) (node (lf 136901614297241) (lf 122610245099679) (lf 12214255623) (lf 136901614297241))) (node (node (lf 117110136283283) (lf 111063963566275) (lf 69826438324271) (lf 117660629778496)) (node (lf 11476967587) (lf 62128917192783) (lf 141303956119745) (lf 11476967587)) (node (lf 11215908654132681342992) (lf 136903762026649) (lf 3440993) (lf 11215908654132681342992)) (node (lf 12819341499) (lf 8302034753247350751392) (lf 12214255633) (lf 12819341499))))) (node (node (node (node (lf 1204359) (lf 35738222026781) (lf 7315431461) (lf 14227767313)) (node (lf 7822122132367603810436) (lf 5167980613) (lf 16040943791) (lf 136352327729216)) (node (lf 3557138469) (lf 132506252353743) (lf 3187075) (lf 3557138469)) (node (lf 132504104607919) (lf 1794139) (lf 3424613) (lf 132504104607919))) (node (node (lf 188423) (lf 139101174472877) (lf 7584161865) (lf 123155503644696)) (node (lf 7969822190145161576596) (lf 7896134315035445444742) (lf 1040505) (lf 136353669906516)) (node (lf 828759099600830600) (lf 990910679573102740) (lf 3277077) (lf 828759099600830600)) (node (lf 846777897163456660) (lf 53332555767837) (lf 3473785) (lf 846777897163456660))) (node (node (lf 1695879) (lf 69823216705583) (lf 59930564976683) (lf 138550545711156)) (node (lf 14832345237) (lf 1053955576194228418) (lf 2072795) (lf 131956428636256)) (node (lf 3288703019) (lf 48934106603545) (lf 3359035) (lf 3288703019)) (node (lf 66524279119897) (lf 53332690034775) (lf 3539327) (lf 66524279119897))) (node (node (lf 10403111059) (lf 141300197744817) (lf 8389501005) (lf 116560715481146)) (node (lf 53330676293657) (lf 14027448519) (lf 1153060608667254972) (lf 53330676293657)) (node (lf 12819243183) (lf 136903762043093) (lf 3424597) (lf 12819243183)) (node (lf 136901614280857) (lf 12986944728738600452128) (lf 14362001415) (lf 136901614280857)))) (node (node (node (lf 1597587) (lf 68723570860077) (lf 195720318058532) (lf 16643981329)) (node (lf 118209782161559) (lf 117111747322053) (lf 62129856913457) (lf 117661166649416)) (node (lf 12282290339) (lf 8265082710607389065360) (lf 3449251) (lf 12282290339)) (node (lf 16174817457) (lf 1558297154291458074) (lf 3178857) (lf 16174817457))) (node (node (lf 1630343) (lf 7084401006900703232156) (lf 16712081641) (lf 138548666662936)) (node (lf 50031738724379) (lf 99135754527527676485861384) (lf 1040439) (lf 123159664394326)) (node (lf 1044936280432230536) (lf 1761367) (lf 3162411) (lf 1044936280432230536)) (node (lf 104465954168982) (lf 68725718556701) (lf 3375485) (lf 104465954168982))) (node (node (lf 927837191354318982) (lf 106115691372703) (lf 1630363545428901930) (lf 109963377180726)) (node (lf 12819112095) (lf 7315628109) (lf 1794235) (lf 131957099724906)) (node (lf 11879686315) (lf 53332287332425) (lf 3375425) (lf 11879686315)) (node (lf 101717107974297) (lf 69825498701903) (lf 14630469637) (lf 101717107974297))) (node (node (lf 46730922074131) (lf 9445602264933595480224) (lf 139104396091565) (lf 128655343566906)) (node (lf 123708011454621) (lf 16040714443) (lf 141304224751841) (lf 123708011454621)) (node (lf 16040452267) (lf 123709622509721) (lf 3359067) (lf 16040452267)) (node (lf 1531963) (lf 123710025212065) (lf 16643981319) (lf 1531963)))) (node (node (node (lf 172037) (lf 68723839311925) (lf 16040648871) (lf 1187966)) (node (lf 6715326495144419672198) (lf 1630279) (lf 132507057660081) (lf 136352864600136)) (node (lf 1499303) (lf 1531274456747122756) (lf 3383707) (lf 1499303)) (node (lf 1387141674337476628) (lf 1810525) (lf 3285391) (lf 1387141674337476628))) (node (node (lf 9887797121271134814212) (lf 35738356244535) (lf 2040041) (lf 105565196386356)) (node (lf 837756402579759250) (lf 8560262142083443769480) (lf 141303956185273) (lf 138552827412566)) (node (lf 58827831894059) (lf 122060287959238) (lf 3211569) (lf 58827831894059)) (node (lf 1515577) (lf 123709890928845) (lf 3473789) (lf 1515577))) (node (node (lf 663569) (lf 1581121) (lf 7584194667) (lf 123157516910646)) (node (lf 12819095703) (lf 14027432133) (lf 208915598770236) (lf 136355548954736)) (node (lf 15906218149) (lf 48933972287513) (lf 3522881) (lf 15906218149)) (node (lf 136902151184567) (lf 123710025162959) (lf 1089662) (lf 136902151184567))) (node (node (lf 46732801187861) (lf 1450199766641705027) (lf 1957999) (lf 12483280954)) (node (lf 8265006124671624741008) (lf 1712209) (lf 141304224555201) (lf 8265006124671624741008)) (node (lf 8781505959783715651750) (lf 136904298930389) (lf 3318163) (lf 8781505959783715651750)) (node (lf 11584834534455803985946) (lf 123709890896033) (lf 1106046) (lf 11584834534455803985946)))) (node (node (node (lf 1220741) (lf 139100906021045) (lf 130857454583974) (lf 109961363914776)) (node (lf 84628054252196339615170568) (lf 14430052551) (lf 8892402629997261095088) (lf 119860995244116)) (node (lf 12416589991) (lf 12544200349672429617172) (lf 3260685) (lf 12416589991)) (node (lf 103915996881045) (lf 68725718605909) (lf 3482023) (lf 103915996881045))) (node (node (lf 918828892453732484) (lf 69823350956087) (lf 16712016073) (lf 123157382692916)) (node (lf 12684861595) (lf 58829979607107) (lf 136904768684216) (lf 136354072559706)) (node (lf 102816082649251) (lf 1777753) (lf 3424565) (lf 102816082649251)) (node (lf 66524816023607) (lf 139103322218653) (lf 3383707) (lf 66524816023607))) (node (node (lf 1712273) (lf 11806208975238511067168) (lf 7315742797) (lf 138550679928886)) (node (lf 35736342749209) (lf 15906611405) (lf 17249050861) (lf 16644030584)) (node (lf 4228259887) (lf 66526963769369) (lf 3490121) (lf 4228259887)) (node (lf 12953526453) (lf 1008928926708908190) (lf 12214919222) (lf 12953526453))) (node (node (lf 117108525703317) (lf 1613893) (lf 16175194347) (lf 119859653066816)) (node (lf 11476983971) (lf 53331750395977) (lf 141303419248833) (lf 11476983971)) (node (lf 11216124826914795126800) (lf 136904298930377) (lf 3490145) (lf 11216124826914795126800)) (node (lf 855787295844155546) (lf 9445746397716005191840) (lf 12215001142) (lf 855787295844155546))))) (node (node (node (node (lf 1335431) (lf 68723839311931) (lf 195720318353476) (lf 14362001425)) (node (lf 1237015) (lf 5704851525) (lf 1080995317913600174) (lf 138551351017536)) (node (lf 12148056227) (lf 132505178579145) (lf 3195139) (lf 12148056227)) (node (lf 12953460909) (lf 52233044189259) (lf 3457381) (lf 12953460909))) (node (node (lf 1122439) (lf 139101174472861) (lf 8121032777) (lf 128653061865496)) (node (lf 7969822186296669536392) (lf 1646665) (lf 991319) (lf 138552693194836)) (node (lf 1044936280432230564) (lf 120960776315028) (lf 3424537) (lf 1044936280432230564)) (node (lf 105015777091735) (lf 68725987057741) (lf 3506553) (lf 105015777091735))) (node (node (lf 1433759) (lf 69823216705567) (lf 1630363545496281162) (lf 12080627764)) (node (lf 14832607389) (lf 1679437) (lf 2072763) (lf 136354475212896)) (node (lf 7315234859) (lf 53332287348809) (lf 3391803) (lf 7315234859)) (node (lf 66524816023577) (lf 69825498701915) (lf 12214255621) (lf 66524816023577))) (node (node (lf 84672462880915) (lf 106115557105825) (lf 8389500973) (lf 117660227125306)) (node (lf 123705863954585) (lf 14966989007) (lf 8523604031) (lf 123705863954585)) (node (lf 16040468655) (lf 119311441764505) (lf 3473749) (lf 16040468655)) (node (lf 16711688377) (lf 12986944728738332016672) (lf 14630469639) (lf 16711688377)))) (node (node (node (lf 1597603) (lf 68723570860061) (lf 1603340847951675428) (lf 16644186232)) (node (lf 118208171532435) (lf 7822338331541218279556) (lf 13577312605488510992464) (lf 119860189937736)) (node (lf 1368227) (lf 8855378520966094717072) (lf 3482023) (lf 1368227)) (node (lf 8855301943827497320592) (lf 12765570287955624935450) (lf 3359083) (lf 8855301943827497320592))) (node (node (lf 9740205138888510980100) (lf 9298023808194401632412) (lf 16175145161) (lf 10201579544)) (node (lf 50031738740763) (lf 114912455614661) (lf 712759) (lf 128657222615126)) (node (lf 1044936280432214152) (lf 122610110881991) (lf 3195179) (lf 1044936280432214152)) (node (lf 101167352037526) (lf 123709890978005) (lf 3391869) (lf 101167352037526))) (node (node (lf 139273) (lf 105015911309487) (lf 15906726059) (lf 116560447045686)) (node (lf 14966595743) (lf 100344827939109294114947140) (lf 138554170359994) (lf 136355146301546)) (node (lf 11611234469) (lf 66526963769429) (lf 3408193) (lf 11611234469)) (node (lf 136901614297269) (lf 69825364451415) (lf 16643981317) (lf 136901614297269))) (node (node (lf 29139004497941) (lf 9445602264933327044768) (lf 1135039063399416012) (lf 131953878499386)) (node (lf 123708011454617) (lf 14966972615) (lf 141304224751809) (lf 123708011454617)) (node (lf 12819226791) (lf 136903762043081) (lf 3391835) (lf 12819226791)) (node (lf 33539064422427) (lf 141302345490649) (lf 16644104312) (lf 33539064422427)))) (node (node (node (lf 303109) (lf 68723839311917) (lf 15973810374) (lf 98966247473176)) (node (lf 7895918115861830975622) (lf 43435608825923) (lf 132506789224625) (lf 138551887888456)) (node (lf 11745419427) (lf 1531274456747122708) (lf 3211529) (lf 11745419427)) (node (lf 1387139475112755220) (lf 53332555817045) (lf 3408241) (lf 1387139475112755220))) (node (node (lf 1417373) (lf 69823350956091) (lf 1908937) (lf 109963242962996)) (node (lf 981886983952629915) (lf 1663051) (lf 140754200363224) (lf 14362329174)) (node (lf 58827831861283) (lf 122060287959190) (lf 3309873) (lf 58827831861283)) (node (lf 35737953558581) (lf 139103322218709) (lf 3506557) (lf 35737953558581))) (node (node (lf 1187977) (lf 11806208975238779568176) (lf 68727060930667) (lf 128655075131446)) (node (lf 14966579351) (lf 15906513101) (lf 208915598639164) (lf 138554572243056)) (node (lf 15906349229) (lf 66526426865689) (lf 3547567) (lf 15906349229)) (node (lf 12416639129) (lf 123710025162911) (lf 10200743943) (lf 12416639129))) (node (node (lf 83418980732527781374738436) (lf 13356277955) (lf 69826572574827) (lf 109964048269376)) (node (lf 1335331) (lf 53331750412365) (lf 141303956250849) (lf 1335331)) (node (lf 1450033) (lf 136903762026697) (lf 3375457) (lf 1450033)) (node (lf 1414163272302936090) (lf 123709622460577) (lf 10200743953) (lf 1414163272302936090)))) (node (node (node (lf 1351813) (lf 106115557138605) (lf 15973531814) (lf 116558433779736)) (node (lf 84628054252200188107210760) (lf 13893165251) (lf 9445818464107209818288) (lf 123159530176596)) (node (lf 12416508041) (lf 119311307415701) (lf 3293453) (lf 12416508041)) (node (lf 103366442524836) (lf 51133398294557) (lf 3408249) (lf 103366442524836))) (node (node (lf 9961593105864873607174) (lf 69823350956079) (lf 1925227) (lf 128654940913716)) (node (lf 10805813397) (lf 129206509478091) (lf 1153058409375531192) (lf 138553095848026)) (node (lf 129204361715875) (lf 53332287348821) (lf 3473717) (lf 129204361715875)) (node (lf 66524279136281) (lf 139103053717709) (lf 3408255) (lf 66524279136281))) (node (node (lf 1812111379) (lf 11806208974138999439392) (lf 7315742765) (lf 12214845494)) (node (lf 53330676293663) (lf 8707854109071898132676) (lf 17249050845) (lf 16912466044)) (node (lf 4228243499) (lf 66526426767385) (lf 3490125) (lf 4228243499)) (node (lf 136902151184565) (lf 1843297) (lf 12885426183) (lf 136902151184565))) (node (node (lf 117110136316053) (lf 4899512387) (lf 16175194319) (lf 123158187999296)) (node (lf 93469629776035) (lf 62127843418185) (lf 1157563659344150720) (lf 93469629776035)) (node (lf 132503030849709) (lf 136904298930329) (lf 3514795) (lf 132503030849709)) (node (lf 1548349) (lf 9445746397716005126304) (lf 12482723857) (lf 1548349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a94359833f0d8d 0xd3c1a186ac8dc3 0x1a6c1a4869e8dc7 0x68a1a4c6e10dc6) (w 0x23419c46e1820e 0x1b9628685b28dc7 0x1a403346e789a6 0x148c01f46e98156)) (q (w 0x1bb614386908dd7 0x1352377c29d0669 0x1bce23186f1842a 0xd428185a90a31) (w 0x140c00146f58006 0x1426284851a8a07 0x148e291851b806a 0x161a37bc10101fd))) (q (q (w 0x5cc026450f8a1e 0x163e2de858e8df3 0x116c37884470b5a 0x1bf622d84468df7) (w 0x1bfe08784350835 0x1be2380c4550891 0xd9419b46f985e2 0x102e143840a8e07)) (q (w 0x12da382c20b0325 0x1c26216870789ee 0x106a385c3630671 0x13e425c470d853a) (w 0x14442ae470f83be 0x1c2e14e870a8abb 0x1512388c1d50975 0x75425c45158a2a)))) (q (q (q (w 0x1c4e1cc84d68a8b 0x14fa2ddc5bd0b75 0x78c25e47158a1e 0x1c662d885628e2f) (w 0x15a438dc57f0a81 0x159a0cbc1970e3b 0x161e18c85870b3a 0x15a238fc4ed0975)) (q (w 0x72c0d745118a22 0x896112803c8e43 0x1c8e0f3818d0259 0x9c22a1c5130a85) (w 0x77c25c4725831a 0x1ca61b284b68e4f 0x12f2395c115035d 0x16c42d7472d86ca))) (q (q (w 0x1cc60f384b88e5f 0xa2c1914733886a 0x1cde10384d68e6b 0x168239cc43d0e2d) (w 0x15fc29445a18a1a 0x1cee236803c8a53 0xcda2c1c5b10b05 0x16c429d473d87a6)) (q (w 0x1cfe0ef84ba8a77 0x12ea3a0c53b0a9d 0x10b425b4743839e 0xfa4286857a8e8b) (w 0x5bc026450d8aca 0x1c8608a87208e8f 0x10623a4c29d082d 0x1b942b2474b822a))))) (q (q (q (q (w 0x1d3e372853c8e9b 0x102a39dc46b0e75 0x1d3c26b440b8b0e 0x1d4e0e784bc8ea3) (w 0x1d562b185b10af1 0x1c92286c50d0639 0x79425d472583ba 0x1d661b984bc8eaf)) (q (w 0x105a3adc119035d 0x16742ad475d88fe 0x1d7e21884a28ab7 0x6823b0c3670671) (w 0xf1c35e47638446 0x1aa23b2c4c50dba 0x1ab23b3c6b706ca 0x1a323b4c36f06fa))) (q (q (w 0x1dae3b4869106d6 0x1d72147c2d9051d 0x7440d5475d8546 0x120408b84188edb) (w 0x8961138224822f 0x744113c1150259 0x1dc611b84e88edf 0x2c415e82b90de9)) (q (w 0x4dc1c6838b015a 0x1b9c2c247738266 0x6523bac4070dcf 0x85426b477780e6) (w 0x1dee22d84d28ef3 0x101a281c5050a05 0x109403985058b0e 0x1dfe14384068efb)))) (q (q (q (w 0x1db23c0c073062d 0x146401a4783822a 0x1e1621b84168a33 0x1e1e0e182010325) (w 0xc623c4c20104b1 0x1bc0ca478b80e6 0x52c0a4825e8f1b 0x52e291803e8293)) (q (w 0x26a283c5ab0a0d 0x101a04dc0e100de 0x1352211c4550846 0x1a40d1452388b6) (w 0x10b427584b88f1f 0x1e4e14383188f23 0x123a3cac4f109c9 0x1b942c247978606))) (q (q (w 0x144e28985548dcb 0x12e22aac1190835 0x764113479983c6 0xf8202bc05b00ae) (w 0xa1c18a479b878a 0x1e7e07283e28f3b 0xf82054c08d0151 0xd443cf47a18606)) (q (w 0x10cc1b782b48f47 0x158c3ce47a5853a 0x1d822b1c5790a16 0x118c26947a7811a) (w 0x1eae39785788f53 0x16bc26947ad89ae 0x82c26b450b8a16 0x1ebe08084088b5f)))))) (q (q (q (q (q (w 0x6523d8c4550811 0x115c26947b38a7a 0x15f62bf857c8f6b 0x15a62b4871b0329) (w 0x12ca2cdc59d0b35 0xd1c3d0471b86be 0x1ede3b984488f43 0xcea18ec2870639)) (q (w 0x1ee600682a1012a 0x12f23ddc3630ddd 0x168c3d947bd886a 0x13e43a247b38b66) (w 0x149e2d185268f7f 0x10222c2c5a30b09 0x142c2cb47c18dca 0x168c2b2450b891e))) (q (q (w 0x1f0e3a683148acb 0x1f16231828709a6 0xc9a290c5a90a41 0xd343ce47c786ca) (w 0x1d1e01587468f93 0xc323e5c43b0f31 0x81c34042d785ae 0x30c042466d8cda)) (q (w 0xc523e6c1a3033e 0xec11647cf867e 0xef401e47d18072 0xefc01e43bd8776) (w 0x94437c43c18782 0xe401b84728fa7 0x1f5608c81b288e7 0x1f5e32884ab0cbd)))) (q (q (q (w 0x12b43ecc4af0d6d 0x4540d547db8fae 0x11bc01d84708fbb 0x11c621e84be88df) (w 0x6523efc39909a5 0x142429a47e180d2 0x5ee0bd8509806a 0x9b2001c5070005)) (q (w 0x10ec25c450781da 0xfde1fb84a28fc7 0x13523f2c3990d39 0x15d428f47e788ae) (w 0x86c0ca451f806a 0x86c26b457580de 0x148401f421b8752 0x148618483fe807f))) (q (q (w 0x14f22c8c5b10b21 0x16742c9453d8b46 0x126c17484a28b27 0x1676151841e85d3) (w 0x962118c03b0461 0x63a3f4c0e50382 0x7c085414d829a 0xa4e01082928217)) (q (w 0x3ca148c0210521 0x16c0c740f380b2 0x25e0148096831f 0x1be204ac0290129) (w 0x9c01946f9805a 0xce02c80f4804f 0x21202cc05901e1 0x740414085803a))))) (q (q (q (q (w 0x20e02e830e803b 0xc42078c05d0619 0xb415240f580ba 0x15e21a8056854b) (w 0xb5a010c021051d 0x16c0a6405d80ba 0x4e009802e80b7 0x5f200ac01500ed)) (q (w 0xb43e9402f80a6 0x26e0e0809a80ef 0xd20a6c0090f71 0x156413a40358a3a) (w 0x9d62af82ce82fb 0x9d2147c57f0ae5 0x155c29542758afe 0xb5e2de856c859f))) (q (q (w 0x15ba186c5b10a8d 0x168c0be430f8b62 0xc462d4852c82fb 0xd228ec5ab0a5d) (w 0xa400840358b2a 0x11602280108053 0x42015c02b0021 0x104008402d805a)) (q (w 0x10e02180108083 0x42295c5f50021 0x1774008452d8bde 0x16002804c8023) (w 0x132003c0070099 0x8c00940098012 0x6c0134013809e 0x1360b0805a804f)))) (q (q (q (w 0x14b202dc5d50a55 0x172400841618ba2 0x14ae21984bc8023 0xac20f452d86ee) (w 0x1d3c26a452f805a 0x155e04881ac8a8f 0x156619480c50645 0x1b1c315835b0d29)) (q (w 0x1a441ae861c8abf 0xd641af86248adb 0x1b321acc55f0ada 0x19222afc46308b6) (w 0x116c369456d895a 0x8dc121864a8adf 0xf9607283e48487 0x5b60b6817101fd))) (q (q (w 0x15ce36583990d81 0x6822bfc45b0cad 0x52a2cac0810442 0xad217dc30105f6) (w 0xce215ac2e705de 0x1b1a180c32904ee 0xf1436045a38eca 0x1aaa2d4c6cb0d6e)) (q (w 0x1ab22d5c3c70796 0x16a42d586b9079e 0x16ae2b285708b53 0x16c635484ab0d35) (w 0x1eda2dec4ab0c75 0x12da2eec2d70b1e 0x130c36945ef8866 0x2c605886f48beb))))))) (q (q (q (q (q (q (w 0xa92355c1db0975 0x7a426046cd85e2 0xcfc1a3868a8983 0x1a7c1a08690868f) (w 0x1d5418a4347868e 0x1ede04681ac8ecb 0x1e1a17ec2fd07c1 0x8040ca47b98202)) (q (w 0x1fae04683368fa7 0xd443c047ed86ce 0xc0c1ad83e08fdf 0x1cc0cb87ee8fe3) (w 0xe941d0851a832f 0xe9623e84168743 0xae00480050055 0x6523f9c0750329))) (q (q (w 0x1cc3f487f58e82 0x1a0423b86828fef 0x1fee1b785ee8ff3 0xce23fec287081d) (w 0x1ffe0468371053a 0x197a400c569062d 0x1fda401c689046a 0x3f40a047f78402)) (q (w 0xe861d087ee81fb 0x201636284770d85 0x1902403c42f0e91 0x662404c63f08ee) (w 0xbe41f3480b80ea 0xbf61d382fc901b 0xe9e2db857d07c5 0x1f920b0c00702c1)))) (q (q (q (w 0x39412c47e58746 0x8dc408c207101f 0x13540a381f09027 0x8243c64147841a) (w 0x2056186854e8f1b 0x205e05d80630039 0xf8a40cc11b083d 0xe32165c3e70596)) (q (w 0x1164247481b815a 0x8043f4445985fe 0x206a40fc237103b 0xbac162481b8736) (w 0x9dc1c980390992 0x1f1c1918817003a 0xac4148482186ca 0xb5c2bb42b184ee))) (q (q (w 0x208e1b786ee8aef 0x1d22412c3810a55 0x7043fb48278866 0xbee02a82fa9053) (w 0x20ae2d787ab07c1 0x1c0c3e380611041 0x1d3e3a785ae9043 0xc9a1d9c3b3064d)) (q (w 0xd8c191482d86ce 0x38c05c83e286c7 0x203e11b880e81c7 0x1bba417c42d0979) (w 0x115420346ef86d2 0x826104880a9063 0x1022405c3b7064d 0x2fc20048338b0a))))) (q (q (q (q (w 0x20de13b8290906b 0xe2a3bbc1c10eed 0x123a41cc5ad05ae 0x18400e483b88c6) (w 0x13c1568602907b 0xdd4388404f80aa 0xab623e841880ab 0x1c4600380090051)) (q (w 0x65237ac27f0de9 0x764095483f80d6 0xe744004841822a 0x119c26a48438416) (w 0x33c02c42198432 0x211e2c18596908b 0xc62424c3450f01 0xd1403985698ad2))) (q (q (w 0x1e2e1a2878a9097 0xf23f7c3970fdd 0x682426c2290456 0x414204484f80fe) (w 0x214e1b0832690a3 0x8541f487ab09b5 0x1e043aa83e289b7 0x12b42ea478181ca)) (q (w 0x215e143850490ab 0x65242cc5b309a9 0x7ac25d45478a8e 0x15762ae855290b7) (w 0x1cfe1b584fb0e7d 0x201a2eac4a50ba9 0xf143d0485d88fa 0x1e860398842878b)))) (q (q (q (w 0x12fa421c479007d 0xc7221cc4f90872 0xd44400431d86aa 0x200610a80730746) (w 0x1e260db82350f11 0xcda3f9c2130fe5 0xe7418b485f86da 0x218e1ce84d690c3)) (q (w 0x153a2e4c8550b91 0x5940c748558e5e 0x210621a884090cb 0x6e2e4801b003e) (w 0x174200fc4ef0971 0x66a00dc5d50036 0x1d2a0cdc211020a 0x172623e82118862))) (q (q (w 0x85e233821709a9 0x1522e8c74f0e09 0xdf421c405589f6 0x17561be85ee8873) (w 0x1f723a7c37d096d 0x682433c1d10492 0x53c0a0486983c6 0x21ae05e80b4829f)) (q (w 0x2841d085170025 0x4e03980e50336 0x89201ec01b0079 0x6c39d40a18036) (w 0x89600d87cc8337 0xf021d0c01b0779 0x6c29743bd8036 0xb600d802c8783)))))) (q (q (q (q (q (w 0xa2022c01b0089 0x6c02040298036 0x10e00d80428083 0x1c42015c01b0055) (w 0x6c42645178036 0x14be3aa83168037 0x5e00c8017081d 0x1eec38580d70129)) (q (w 0x140048010881f 0x1062008c5fd000e 0x1cee21887118226 0x1f3616e80c70079) (w 0x1dfa426c3650645 0x10d438b477f88aa 0x84006808490db 0x11542234021818a))) (q (q (w 0x10ec0ec84b890df 0x21ce0c6849a90e3 0xc9a43ac2070c91 0x211c203487780fe) (w 0x21e61818287091e 0x1ed23bfc4250efd 0x215412c487b8746 0x21fe03d832a90fb)) (q (w 0x1dd2440c39d09a5 0x8540ca477588c6 0x221622d84089107 0x8960d180610449) (w 0x17f2443c20709a9 0x129430784ad00ae 0x142401740578c2a 0x7fc080819e8bfb)))) (q (q (q (w 0x183e22d85230812 0x203230ac1c11001 0xdec41743cd879a 0x203627787329003) (w 0x682444c00d0039 0xe8c3ba488b83fe 0x574017488d850e 0x6aa447c25904be)) (q (w 0x2340d74891821a 0x13e42604893822a 0x1f1c0308702912b 0x226610584d4912f) (w 0x226e03981b90329 0x7244ec20b0a8d 0x7340d7489f8016 0xe8c3e748a1811a))) (q (q (w 0xb3e167856a9147 0x1d1a015c0070055 0x35c0d9474780ae 0x2400383c0914b) (w 0x19321e0c057000a 0x3ec0a748a78f8a 0x3f60b480fc81f7 0x1cea0a7c3611015)) (q (w 0x109444641698902 0x21e621288788e77 0xaa428c45f10a1 0x24c19b402b80ae) (w 0x22a60b8802a911b 0x29a455c0d50df1 0x3cc01980bf0062 0x29e08881aa8067))))) (q (q (q (q (w 0x1ae2079c3510f01 0x1ae63f2869f073a 0x1e0602b80050a2d 0x1f960dd82351021) (w 0x18d431886170c66 0x19603280b4915b 0x1e6a457c4630cdd 0x12ac323479b867e)) (q (w 0x22ce08d84189163 0x4aa45ac36b0669 0x4443b648b7821e 0x22e625686308223) (w 0x134a45dc3410f89 0x28427248bd8e9a 0x12640c583090742 0x9b245fc0570936))) (q (q (w 0x5dc09643ed87da 0xbfc14282aa9183 0xa6e14d8334850b 0x192155c0bf00b1) (w 0x3404b406581a2 0x346023804b054a 0x106217fc4370e19 0x9e4161470d886a)) (q (w 0x18404a42c385d6 0x106c45584189187 0x1dea455c057035e 0x31c11748c58746) (w 0x240b040c782a6 0x70441f416180ae 0x23260eb87b6918f 0x15c09282ff004d)))) (q (q (q (w 0xa4c01c80849197 0xa419a827b063e 0x42a149c061012e 0x131436048cd82a6) (w 0x23461b38328919f 0x1b7a054c1d70151 0x15c01e48d38956 0x1be602b86f8807b)) (q (w 0x282013c057004d 0x15c0cd40a180ae 0xe8602b83a08337 0xef203bc05700ed) (w 0x15c00443bd80ae 0x1602b80048013 0x145a003c057000d 0x15c00d451780ae))) (q (q (w 0x15e02b87cc8037 0x13520a5c2b90295 0x106a3e6c20708c6 0x67a366c4190d9a) (w 0x1d943cd48d5820e 0xfe246bc397050e 0x192a1fcc401108a 0x18620dfc1c7037e)) (q (w 0x6f60df861b037a 0xddc0dfc1d90979 0xd9419a4845887a 0x1d063a0819291b3) (w 0x87e110821f0079 0x2282110c47b1085 0x129425386b7022a 0x236e08081a29087)))))))) (q (q (q (q (q (q (q (w 0x135a46ec4370839 0x63a445c72f1116 0x63e096812b02a2 0x21246fc395064d) (w 0x30402c40c5818a 0xa8c002802c80b3 0x72c3ee48e18542 0x11fc240878091c7)) (q (w 0x239e13e842291cb 0x23a624284830f01 0x107a475c3030d95 0xcec476c1a911ca) (w 0x23c600388e091df 0x92c479c781035d 0x23d612687470392 0x124409a820f02f5))) (q (q (w 0x1c040a384d508b2 0x163c28a85b50b2e 0x1b7c2c0850f0b06 0xa4c13e87630846) (w 0x184c2e9800f04f6 0x129422a869904aa 0x3fc0c38142828f 0x51c02281071196)) (q (w 0x11d447482ed0da6 0xbfc455841f0842 0x210c08a87210122 0x19d447a824b0466) (w 0x93447786d90492 0x129c35b88e30392 0x4c437b4147894a 0x1b4c22a87010812)))) (q (q (q (w 0x6bc20f847511d2 0x83e2c885830232 0x1a62124c0910675 0x167c38d829385fe) (w 0x23b436c820f841e 0x129c35b80d5034e 0x51c34481c711c6 0x155421088430c5e)) (q (w 0x1adc19d84a50232 0x239a22cc4a5094e 0xbb42cf827b0b06 0x1e0436984b30def) (w 0x1b640b988e90842 0x23b419e841f0836 0xcec19a80d50352 0x1a240e3845900b6))) (q (q (w 0x210c3178249028e 0x238c25284a70d6e 0x16c0488720828f 0x129c35b81470542) (w 0x59446541c7894a 0x1c8408380d50f02 0xa8c0e381190396 0x1adc42188e3028e)) (q (w 0x1a0a3c4a5094e 0x71e17980d902e6 0x1c844718333083e 0x129425386b70232) (w 0x2402d4249828e 0xbcc0b98009800a 0x92420f845981b2 0x92608a84a5028e))))) (q (q (q (q (w 0x210e13e82b704f5 0x1c82124c24911c5 0x1adc0a382490666 0x1dfa0a3c4a5094e) (w 0x18bc36980730b0e 0xa1c046809311d2 0x161e45587828493 0x161a473c091066d)) (q (w 0x161e08a81d10862 0x20a476c1d10e55 0x23b2477c40107aa 0xa8420f48f78122) (w 0xa843ad805a91f3 0x129c47b86b68eb7 0x92420f48fb894a 0x92c34c85170546))) (q (q (w 0xd5c08a878305fe 0x23b404680930c5e 0x129432384a70d6e 0x1b6435488fb028e) (w 0x74c3ad48fb894a 0xf023adc08d0ec2 0x1db4126824b0df2 0xa8c150805b0232)) (q (w 0x1d8625284a70d6e 0x155421081d1041d 0x18bc0e286d90232 0x51c32388fb0eb6) (w 0x129c35b80930ec2 0x1bdc38d4119894a 0xbfc12586990a2e 0x1b4c20d84210f06)))) (q (q (q (w 0x1b64049841f11d2 0x16c08a875b0c5e 0x1d6c31781c50232 0x191c25386b711f6) (w 0x23b43b08147094a 0x129425386b711ee 0x93412588f08233 0x1adc3c1820f8546)) (q (w 0x6ca28bc4a5094e 0x1a37bc093049a 0x1d6e20f847f0902 0x1d8628b847f083d) (w 0x1d840048481083d 0x129c35b86f70eb6 0x45408c8517094a 0x107c0e384588233))) (q (q (w 0xcec08a81b3038f 0xcee25284a70d6e 0x1aa4247836111d5 0x169412484550b36) (w 0x23a425986d90da6 0x1a64210843108ea 0x45417f841b083e 0x129c35b833b0126)) (q (w 0x191c08c86890386 0x92619e8147094a 0x1dc12782510781 0x109c25940778546) (w 0xcee0e185510b42 0x56c14184290bf9 0x7c418c84b3028a 0x14ec28a85110b3e)))))) (q (q (q (q (q (w 0x1cc0ca85390a82 0x1b2c07083610d52 0xcec12b881d04b2 0x18bc03b86750402) (w 0x1cac0d981d70466 0x70c30985d3022a 0x51c32381190d12 0xa7434c8331067a)) (q (w 0x129425386b70492 0x65437481f280ef 0x1412786750402 0x1ee407f40e18466) (w 0x1c127816b0cea 0x1c6c2108128828b 0x4040eb862f004e 0x19d42a487870b42))) (q (q (w 0x16c127816501c2 0x1a240e1814511c2 0xa8c0a386470232 0x3640d7829d0d32) (w 0xce415081150366 0x129435b8077066e 0x85412c40e1894e 0x1c6c0eb862e82b7)) (q (w 0x38429d859f084e 0xa7434c8115035e 0x70c25386b70672 0x129432381190d12) (w 0x16a070c077028e 0x51615182a1028a 0x14ec0a281c70669 0x22ac21084b30b3e)))) (q (q (q (w 0x24404981c3034e 0x21bc421805a828b 0x6ac090816d0846 0x23a436984750836) (w 0x1dc19a82f30f02 0x24420f88e50db2 0x129c35b80e10126 0x167c2c18591094a)) (q (w 0x70c20d84210966 0x1a2403b80e1028a 0x1adc0a386470232 0x1bd2090c4a5094e) (w 0x8044288423107e 0x4fc14286750da6 0x10440918175027a 0x70c2f986130ba6))) (q (q (w 0x10a407b829506be 0x1b4c08087b081ef 0x3dc20c88e902da 0x14ec2ad85290136) (w 0x167c2d285a70b06 0x5a436c84290966 0xa843c0805b0356 0xd7c0a281210546)) (q (w 0x191c08c86890386 0x24c0438077028e 0x1adc048808d0c5e 0xa4c07084a5094e) (w 0x45425284a70d6e 0xd5c1a9861c80b7 0xb6150802c80ef 0xbfa044c0890361))))) (q (q (q (q (w 0x28c191409b822a 0x156400e40a38656 0x1bcc44740e18652 0x6c207bc0e5042a) (w 0x217a08cc08d03a6 0xe743bc4121811a 0x4f614387c28247 0x12a402d84a50cbd)) (q (w 0x4fe14e88dc80b7 0x2c20a2c07f11a1 0x4240d240b1815a 0xc9c16c83bd0036) (w 0x5161b3814500fe 0x220a3c107116d 0x16c36d4009800e 0x1b2c45186a882d7))) (q (q (w 0xf2c364416d8d6e 0x1b720bac6df0d6a 0x20a431441a580b6 0x19bc34186410d8a) (w 0x6c641088d8834f 0x127a05ac0bb0169 0x115436b41c389fa 0x12b432d41c78da2)) (q (w 0x694141c05b0493 0x71e2af81c6850b 0x8be01c803b045d 0x1aca149c55f09a9) (w 0x18c05a42958956 0x16c14a86dc816b 0xcc6279849e852b 0x1b7c36c873b0d95)))) (q (q (q (w 0x58219dc6a90d32 0x1ab21b3c00500b6 0x9dc15243c1869a 0x19c444e86428823) (w 0x109e21a82948847 0x18ac0f98815101d 0x16c33886850d8e 0x2425680108853)) (q (w 0x1b4c22b86d88013 0x1a641a086b68023 0x196032839288b3 0x1aa2252c8090c8d) (w 0x4444c44a788b2 0x12a633a86df0c8e 0x682198c18b0661 0x81c31a44b3843e))) (q (q (w 0x19c02045158416 0x68a069c0d501a6 0xd0c3104517839a 0x72c0d1434386ae) (w 0x15260b281248a53 0x191c34480f30c5d 0x1e022acc6cb0d52 0x22b431e455b81aa)) (q (w 0x135c3bd866c8b3f 0x19cc11b86868b43 0x169e256865c8b4b 0x1b1c31583510d49) (w 0x12040c281c28bfb 0x198411e86488387 0xce404882848c53 0x1bd6084819e8dd3))))))) (q (q (q (q (q (q (w 0x19e237bc4631131 0x1840144235846a 0x8d611a864e8053 0x1c6e35683a30d35) (w 0x4ea3adc2150cc1 0x4ee0fb81f302be 0xd0c34d834b0c3d 0x1a941a2862a83ef)) (q (w 0x67a0fbc1f70d66 0x4444343438396 0x4633a86df0d12 0x19cc33583a30cc9) (w 0x1d8640186748697 0x12423b6c2ab07f9 0x8dc33b449188ae 0x1cdc34147878cc6))) (q (q (w 0x134c33684570cde 0x1d6c319466d89ae 0x1de433047b18a2a 0x18ce26b85150c66) (w 0x1a6a330c71b0d69 0xd1e1a3868d0782 0x1a82032c065066d 0x116c34043c18746)) (q (w 0x1f0e10a87e68f73 0x21e23f3c4ad0cad 0x202622a880388ee 0x1b0a40ac1cb0341) (w 0x200c36443c18782 0x200e36886970d4e 0x208632a83a30c9d 0x1b5a421c2f3090d)))) (q (q (q (w 0x21a2401c1c71006 0x9b205ac0b510d6 0x90c3b0485f87ea 0x1a1410a86428487) (w 0x16002816090d7 0x1a5c34583a30d21 0x228e10581f082c3 0x1dc30f835f0d15)) (q (w 0x160c397860e80ef 0xa24232840686bf 0xb7e18382de8513 0x16128824f0009) (w 0xc1e33187370ced 0x836233820d09a9 0x119e42886e50431 0x6821bcc37910ed))) (q (q (w 0x1a7a060c0bf0182 0x19aa1abc35d06ae 0x199a1aec67f0e6e 0x1ad4330867b0e6e) (w 0x1a5c0b083068c1f 0xc1e28a84d482c3 0x19fa076c0ed07fd 0x116c4438679118a)) (q (w 0x14562d0834b0782 0x1ad2330c3c10da1 0x1b9634d86ad118a 0x1a0a259c1dd0965) (w 0x135c4578463040e 0x9ec022487789a6 0xd0a443c2f105da 0x2f401e48ad8212))))) (q (q (q (q (w 0x39431340bd82a6 0xbb416248af8d86 0x22160808884916f 0x67c03481010815) (w 0x1aaa205c2870342 0x4043c746ab86fe 0x231614386988f1f 0x1a1c32285a51051)) (q (w 0x1a9c36f86c90c5a 0x211c20445a58ce6 0x69e0d386a28ce7 0x18ba408c1bb1021) (w 0x234636588478c2a 0x21246ec1eb0979 0x2f2031c0630176 0x18c0d081a3045e))) (q (q (w 0x1a2442386468177 0x8d4408864e817b 0x6e430d422f8cf2 0x5541fb4811836e) (w 0x3e4466810b04e2 0x9c60c6812d025e 0x12e21fbc36b096d 0xdfc2604847839e)) (q (w 0xbec1f444c189f6 0x23960f584b8919b 0x185e40881bb0c2d 0x23ae1bf81eb097d) (w 0x1a2432388d10dbd 0x9a6134812e91a3 0x204a468c8d10d51 0x1862478c73710aa)))) (q (q (q (w 0x193c31886550fee 0x128c17480f08fef 0xba622a887881e3 0x18bc32388290d11) (w 0x69e11b81a690f3 0x19fc34082e90ced 0x18dc414861c91ef 0x1e1e3c386910cee)) (q (w 0x96a02fc05f0275 0x14c12f413b805e 0x55c02b48fb80a2 0x86190802080af) (w 0x185a088c24b0221 0x7b4121415784aa 0xc8623683308487 0x1e6a198c4fd117d))) (q (q (w 0x75c0524617872e 0x9c627e8270814b 0x4a07bc1c101ed 0x7840a240138382) (w 0x78619f88d6828b 0xcfe275843b11c9 0x126a3cdc4af0cbd 0x18ba02ec4a100ba)) (q (w 0x1efa250c6890eee 0x11c2138c1e704e2 0x3941d3447183ce 0x22c6458863a874f) (w 0xe0445fc43d11b9 0x149c29e80128703 0x5e412e40138aca 0x169c36f41798472)))))) (q (q (q (q (q (w 0x21262b2884891af 0x6ba3d9c7b309ad 0x23dc34148e58e8e 0x93e12780a691ef) (w 0x1b0a009c3510025 0x1b1636286910efe 0x193a3c3c7870cc5 0x23f633c861f0376)) (q (w 0x189431e82010eed 0x18f6335869f0cfe 0x1d8435488790d95 0x7943ac466b8cea) (w 0x1d660f5875890f3 0x23fe1a6835b0c3d 0x23fc34583510c39 0x2406275887091ff))) (q (q (w 0x135c26a845b0cc1 0x1986049878089ab 0x19323c0c45b0c7d 0x10ec3ac4903895a) (w 0x76c47287b6920b 0xdbc29548e5811a 0x1f8e27c87e28a57 0xac479490783ce)) (q (w 0x23ce0db87b28057 0x1ada484c027025d 0x554085490b8f36 0x9c4475802682ab) (w 0x192a138c4f70876 0x243e33d890d895e 0x23ae27b843b11d5 0xbc620c82f10835)))) (q (q (q (w 0xbae17682eb082d 0x22a620d88a9082d 0x244625e82b30259 0x1a82402c8050d95) (w 0x44c20d491388ee 0x5c42434915886a 0x121a0b8c41b082e 0xe4118491782e6)) (q (w 0xabe15783fa8463 0x22d248cc1150fb5 0x244c351491b8546 0x59c0b184188d47) (w 0x1b64212869882c7 0xbbc17984169227 0x247e3ea87da923b 0x1932003c117000d))) (q (q (w 0x193c32a86590e76 0x45e19d8803095a 0x2092488c1e31221 0x1be43ee492183ca) (w 0x4540ec870d0836 0x9e445446f9886a 0x13b425b470d85d6 0x249645587dc9247)) (q (w 0x239a493c11503b2 0x121438848e786d6 0x17be1bb85ee8e23 0x216a494c2150325) (w 0x24a42cf492b86f6 0x16cc2dc853d0a26 0x24a61bb87388b3f 0x63a496c21511e5))))) (q (q (q (q (w 0x9e420b418f822a 0x1b3c22d86da925f 0x1a5421286d49263 0xa6413d493380b6) (w 0x24de0e0889c926b 0x18ca362c6c50d3d 0x10d438849398746 0x80e101851a8e23)) (q (w 0x1a7a49dc77f0ced 0xa1c34a46ed8dda 0xbc608782f0927b 0x187a49fc2e90d2d) (w 0x1a7c33c8639103a 0xd3c3124235846a 0x1e621a7c3570c3e 0x174431c4357886a))) (q (q (w 0x18aa2e8c66511fa 0x16143bf481d8376 0x250e49e86a49283 0x112a462c8c50d51) (w 0xcbc0b849458272 0x524466432f87b2 0x15e436c87f302f2 0x13ac1e485430a26)) (q (w 0x15640cb856b0e32 0xe5c3f783510dbe 0x174c1ef80e50c2a 0x1a2431786a90be6) (w 0x23ca0bcc4b70c8e 0x248c36f8215073a 0x6d436081790d96 0x18bc03981e70d12)))) (q (q (q (w 0x1aa40ec865f03d6 0xc620bcc1e30c8e 0x1bbc34c8355118a 0x1504288807307a6) (w 0x8043bb84af0d6e 0x1aa40f5862f0cea 0x1a240f186470cbe 0x7640f38179099a)) (q (w 0x78c0bc84cd0cd6 0x5e60f581e703b2 0x7ac3de41978f7a 0x1b2c0f2871e8793) (w 0xd541a686dd0c5e 0x1a64354833d06a6 0x159c18a86a883cb 0x231422c850486a7))) (q (q (w 0x45445544598d52 0xe5c35f45678fba 0x42a18bc3170d72 0x4ae096812b030e) (w 0x249a2b5c2eb0589 0x10d42b3466b886a 0x1fce21a84b88e3f 0x23fc34883550c49)) (q (w 0x1b241cb86a68d23 0x1aa235cc6b90d7e 0x248a466c53d0eee 0x131c33a48f386ea) (w 0x23fe10a82010dbe 0x954475853d0941 0xf2247fc8ff0d52 0x1aa41aa862f067a))))))))) (q (q (q (q (q (q (q (q (w 0x17d63bf85f4928f 0x101c23184c30dbd 0x1aa43bf86d30b0a 0x23142c286d91226) (w 0x9c43444949854e 0x2524153819111fe 0x18bc19f86de91ff 0xc6418a80730746)) (q (w 0x252447f86cb067f 0x1aa415388c5128e 0x4fa47fc1a50aca 0xf7415a82f3023e) (w 0x1eec030808f0766 0x1f6c08fc40f0e16 0x244c2f7837709da 0x7642c284070842))) (q (q (w 0x1b6422a805b0dba 0x10ec2758728827f 0x341df8290856b 0xece4618095064e) (w 0xf2207c4350e51 0x207c32445ef8dea 0x195431886190c96 0x8043fa87888deb)) (q (w 0x74005810a8feb 0xeca461c0390076 0xece19c833501ae 0x192c32484770ee1) (w 0x251e3f384ad0cb2 0x144c4a4c4ad0de9 0x25364a385c51297 0x3943c4813f0aa1)))) (q (q (q (w 0x191c32f86d30cea 0x253434486cb0c5e 0x225c1e184c70986 0x9dc1488039003a) (w 0x21343e3827d0766 0x47c38b84ef056a 0xd9425e81d909da 0x137c21a8759081e)) (q (w 0x1f4c324411f881e 0x12b429e86310c96 0x1b7a09fc9490aa2 0xad634486471106) (w 0x192a1d9c2150b4d 0x6541d98789895a 0x1a42a8853d056a 0x154429e82b51172))) (q (q (w 0xecc0ca488380d2 0x79c03482b51172 0x47c1b284bd036a 0x79c03482b50f12) (w 0x47c1b284bd036a 0xea428480f6856b 0x17ec30c865508ca 0x12b437887790b8e)) (q (w 0x79c45c87890432 0x146207bc365097a 0xbe41d4803f042e 0xf9c1f1823b0472) (w 0xd6c07287e905fa 0x18bc323865f042a 0x184c34486cb0d32 0x220c07b85d30be6))))) (q (q (q (q (w 0xd9425e81b503ce 0x16cc2a0857d023e 0x96207bc2b50a7a 0x1a1c072823d0766) (w 0x1b24316865d0c8a 0x47c44180f70dbe 0xd9425e81e7036a 0x9dc01c829081ef)) (q (w 0x1c0c03080e1003a 0xd9407b83c311b2 0x25406b8334803b 0xa4400682770602) (w 0x74193832905b2 0x252c2dc401d86ca 0xc9c1ca863301c3 0x3de1b2813f00d2))) (q (q (w 0x4fe32a83c70ca5 0x85e44e875b0a8d 0xad631b889d0cc5 0x34a17cc43b0e2d) (w 0xdac19b40d3863e 0x13dc1fb42fd87ae 0xc7e10384d88603 0xcde343839d0cf1)) (q (w 0x1884356879f0cf5 0x211c18087da8753 0x1a5a1d9c42d09ee 0x218418c83f7850e) (w 0x1afc22d86ba89b3 0x15be2b786de8a13 0x18a22bfc57f0cb9 0x1972121c7610486)))) (q (q (q (w 0x1cda314c64b10ea 0x1a2433a816d0e9a 0x4f4307416d918a 0x1ad438d869b0d1a) (w 0x1dec3504347868e 0x1bb434883148d77 0x8bc30f46918d3e 0x12b436f422f8746)) (q (w 0x135626484d48ddb 0x1aa447e88f10cc9 0x1e9238dc6790c3e 0xc541f488c505ea) (w 0x16cc2db85650afa 0x132c2b7475b8d52 0x1e2625586ac8ec3 0x19723d2c3650fb5))) (q (q (w 0xd9437688219042 0x1e4421687170fb6 0x1b2a376c3b303c6 0x16e428984ad045e) (w 0x8bc2648514845f 0x2084266834b0dda 0x1f6c3ac83650d72 0x1c3c0f187170f22)) (q (w 0x159a117c3b3085a 0x8bc1a5c1cf085a 0x1bb62168926845f 0x1a222b9c5730dbd) (w 0x1bb43ed48218956 0x1b4a376c82f06ca 0x12ac33a877b0996 0x8bc2bc872f0e6e)))))) (q (q (q (q (q (w 0x394255862e90eb 0xcf4469887507c6 0x20841178791105e 0x1b2a410c42d0e1e) (w 0xecc41088758956 0x16cc3b084d29043 0x23140b687cf0aca 0x1c3c43a84ab0d52)) (q (w 0x1bb4216822f0766 0x2084490832d0f22 0xf8a3b0c79111a6 0x18b434b80e50ac6) (w 0x1a1c35a887906de 0x5823e7c33d0d92 0xa1c33b861d074e 0x1a4445857882c3))) (q (q (w 0x1a3c072886107c6 0x133414386770c3a 0x21e41b7831502c2 0x1bb43b087cf067a) (w 0xecc117882f0f22 0xea20b0c42d0e1e 0x16dc2be83471242 0x1eb41d443a78c1e)) (q (w 0x1a340d0892103fe 0xc5418b828700d2 0xcf40b083a7099a 0x1e4437687610f9e) (w 0x1c3c1d9822f105e 0x132c3574161885a 0xc5e2b285b30dca 0x132c3bd88af0d01)))) (q (q (q (w 0x15942d9831710f2 0x1e4437687610f9e 0x1c3c1d9822f105e 0x159c3144317885a) (w 0xf8c26b8317095a 0x1c642b285790b66 0x1d843e7833d02c2 0xecc117882f0f22)) (q (w 0xf8a0b0c42d0e1e 0x231418bc0e50eca 0x1adc43c836f0c5e 0x1d8419e81610d12) (w 0x1c3c117882f0dda 0x1d343484161885a 0x8bc26586c30ef6 0x10b443c83b30dda))) (q (q (w 0xe9c09e835c874f 0x584356876b0ed2 0x8bc1d9870f0f9e 0x1e44216882f067a) (w 0x132c332413d8ec2 0x15e439787370d76 0x21e430f80e507c6 0x1a7c33c86a70d36)) (q (w 0xecc3878761027a 0x10b4417833d045e 0x142209ec7910dda 0x1afa0b0c56f078e) (w 0x10321d4c6df078e 0xc74143806911b6 0x183e34e868f0c46 0xf1c3b388c50629))))) (q (q (q (q (w 0x16cc2c285650c1e 0xcf40b083a909a6 0x5841d386c882c3 0xcb443c836f0996) (w 0x8bc1d984cd0b52 0x1bb42168791105e 0xdbc3484161827a 0x16cc3c4856510f2)) (q (w 0xcb636586c906ba 0xf2c25785670cbd 0x1bb409e8161065a 0xecc117882f0f22) (w 0x19421aec42d0e1e 0x188447881bb124e 0xcb435b867b0cce 0x10b4387822f02c2))) (q (q (w 0x1bb43c8813d02ea 0xd761ae83b3105e 0x24840b683cb068d 0x20bc376832d06ba) (w 0x5d4216870f045e 0x5843c883b3027a 0x96c08a88c082db 0x81c07285b90a26)) (q (w 0x1c6c30f8737046e 0x19e435486a70cca 0x89c3ce864c82eb 0x3943f2825b02ee) (w 0xdbc0138175067a 0xecc417832d10f2 0x81c11b870f02c2 0x16e428985b30aca)))) (q (q (q (w 0x1bb4216822f0e6e 0x1e7430e42078f22 0x1cdc2d98565040e 0xdbc0138175067a) (w 0x1bb4196816d10f2 0x1c3c1d9822f105e 0xd1e3c88161085a 0xcf41a3879d0cc5)) (q (w 0x21e41b7802702ea 0x15941d9882f065a 0x5b426485a10b66 0x10b4387822f02c2) (w 0x19da1a3c7910dda 0x16cc2b283470f3a 0x9c0ba833d0b42 0x20bc196887906de))) (q (q (w 0x1c3c11786ed0766 0x5840b684c9085a 0x81410143478f22 0x8162b183e88407) (w 0xd1c25685670cb9 0xc721a3c42d0f22 0x16142b2840d0f1e 0x231433a831f0b66)) (q (w 0x1a2436f862f0d32 0x5d426483470ade 0x5b443c836f004e 0x1e443768161065a) (w 0x1c3c1d9822f105e 0x1d6c39b416d885a 0x1a24317867501ca 0x19f4103866882eb))))))) (q (q (q (q (q (q (w 0x9c0ba83c70c46 0x16a41d4887906de 0x4f40b0832d02da 0x20bc3c8833d0dda) (w 0x8bc1d9842d0e1e 0x21620b0c1e3027b 0xf2c32f416d9066 0x13ec1be847082eb)) (q (w 0x8161818204840f 0x1a3c1cb83c701e5 0xf7c30e8787099a 0x3ce34c86370cee) (w 0x8be19980d71151 0xc7635483a30dbd 0xc7e25e843b0a01 0x12ea196c1eb10b6))) (q (q (w 0x764015431f863e 0x10ec39140098012 0x2600483668057 0xd1e072835b07d1) (w 0x1f221aec4630fbd 0xd9e1cb87f10eaa 0x192a102c0e50409 0x248a1d3c7771136)) (q (w 0xe6428543a986d6 0x33c01943cb8606 0xc43f5808d0152 0xce41a83f88063) (w 0x22054c1cd0f6d 0x12e21f4c48108fe 0x12fa238c42d03d2 0xab20f4c1e906e6)))) (q (q (q (w 0xb44265845101fa 0x11f401d8469093a 0x15c16d832a81fb 0x15e0ee81a10966) (w 0x10e02280430011 0x7742ca821f0bdd 0x9ec0168294808b 0x68403d819f020e)) (q (w 0x11416d81dd05a6 0x87c49387da843f 0xb6c169827b005a 0x41c0d0807b008a) (w 0x10a10fc1dd033e 0xb421340418082 0x41c020827b043e 0x7740d0819f00f6))) (q (q (w 0x10e02282db05a6 0x1c9a10fc8f511c5 0xa540ee843504d2 0xb403f819d004e) (w 0x10449a827b00ae 0x10c02282db05a6 0x10c40c681268087 0x15c227846e80af)) (q (w 0x10c087810701fe 0xb6c16e887f03ba 0x11dc36a4043808a 0x49e277872680af) (w 0xa7c016821f0fb5 0x67c083804104f6 0xb7443f80430446 0x77402282db05a6))))) (q (q (q (q (w 0x49e21a81268087 0x9a632983970ca9 0x1c9214fc1270509 0x68404284730182) (w 0x10c11181dd0986 0x23b414f40c189ba 0x774060876300c2 0x1c8404682948183)) (q (w 0x105c4438170853f 0xa7c14242d3805a 0x22060c0c1024e 0x1a52093c483090a) (w 0x1dc31586a506aa 0xa7e0fb829d00ef 0x18bc16dc4ab0c41 0x109e48e88a885bb))) (q (q (w 0xcf414f86e903ed 0xd3e1a785fc889f 0x35c227809b0129 0xa7c19e8339066a) (w 0x189a14fc07703ee 0xcd2227c62f08ee 0xf54234c339045e 0x162237c2a1066a)) (q (w 0xb0c228405984c2 0x13f407642618992 0xb0e2be87f081db 0x1a2436c8303068d) (w 0x115422c43478d96 0x107222cc6d90da6 0x94c43281731222 0x45411280d50212)))) (q (q (q (w 0x248421e872111c6 0x14ac263890b027a 0x12061cb88ce844b 0x13b436582250ab2) (w 0x89618987f3104a 0x892242c4ed0e9d 0x7c344422584aa 0x10f424285a9044a)) (q (w 0x1f6a112c4c50a56 0x8940ec817906de 0x1f6a112c43d0626 0x8943548845023e) (w 0x12761cb86c0844b 0x23141a9850f0be9 0xd4e18982a7069a 0xd4c26ec2250d31))) (q (q (w 0x124025825286a7 0x1566241859c8097 0x146a2b1c8ff0d31 0x1402001c0030502) (w 0x76425c84bd06fa 0x20e42694281886e 0x33406581b28b2b 0x168627686aa8b3b)) (q (w 0x15cc3ef87ab0789 0xf1636f86cb0d82 0x197c34484f910e1 0x7140dc81c10dba) (w 0x148c42a825e838b 0x172411386d302ee 0x1a24365821501ca 0x1b7c27c84f7004e)))))) (q (q (q (q (q (w 0x2404438884503b2 0x26621d81c50132 0x1b320bbc3750e0d 0x75c04441c5801e) (w 0x72c45588e28113 0x45421889248bdf 0x17d40ec81a48beb 0x183e0f588008bfb)) (q (w 0x1d6230ec28f0a95 0x13ec393461f886a 0x18a627a84e48c47 0xedc3ca46638446) (w 0x18dc3bf86388ccf 0x208c17984688c6f 0x19a61b78433053a 0x197a347c8710fb5))) (q (q (w 0x1c7419f46918dea 0x1b2c35488c50942 0x1fdc324433f8c8e 0x1f6a250c4ad0c96) (w 0x19c020469d86d6 0x1a7e0ed87da80cf 0x1a3a355c4ab0cf5 0x1aee27584b706de)) (q (w 0xcfa35fc4eb0d1d 0x191c33a86890402 0x1cc443882430942 0x12dc19e84b9036a) (w 0x1afc1b586bb098e 0x13ac3e584eb096e 0xcfc1b9869e867f 0xcfe27584b70972)))) (q (q (q (w 0x12dc19f83650d1d 0x1aac344433f89d6 0x13ae1bf87568943 0xe2a347c3bb0141) (w 0x10b419f45ab8b56 0x52e15d814a867f 0x1a1c33c89390cfd 0x8043a082348d3f)) (q (w 0x8d633c86390cca 0x210c24380490299 0x55c4088634829b 0x3ce079868a82af) (w 0x1aa21fec8ef07f9 0x18dc320449d893a 0x167e2cf866c8c6f 0x1b5c368893f0d91))) (q (q (w 0x167e11a88f70b3e 0x1b7c34c834d0f89 0x1cec32e46398db2 0x1906256864d0cb2) (w 0x30c0a9819d0459 0x22dc023870c833b 0x105a116c2ed090e 0x24bc2b542ed8542)) (q (w 0x78c370422d845a 0x15ae0ec87bc882f 0x1f6a1a9c48106a5 0x202432644818a56) (w 0x195c32786590caa 0x1b640d3866e8ccb 0x1c5431e41a78d06 0x11dc3c382e90efe))))) (q (q (q (q (w 0x1f6c29581168c7b 0x14040f1826311c6 0x13140b084350f32 0x584240866484c7) (w 0x18439084ad03c6 0x1f62240c26310d2 0x120432f833b0a56 0x98c43480610e42)) (q (w 0x186262816103c6 0xe4c17582a502e1 0xfcc27d836b0176 0x3403083ef06fa) (w 0x1e640b084cd098a 0x1860f1886d086a 0xe4a131c2c10459 0x51c02082630176))) (q (q (w 0xdf41f984fb004e 0x58426684c507de 0x78c43684350f32 0x1f6c01681708177) (w 0x3c2b380b50092 0x10d40f18161099a 0x105c02040b580c2 0x18403180b50583)) (q (w 0xe404282c080c7 0x58421a822d04c6 0xb6416987da810b 0xb0400785670966) (w 0x78c0318393018a 0x10d43cc80bb0a02 0x18404284c502c2 0xa640a3804080c7)))) (q (q (q (w 0xcbc0b883830566 0x18405d8063123a 0x10d40b0886d03c6 0x18e04b891e80c3) (w 0x76409640858082 0xbfc39e8027012a 0x43c21a808506d6 0x18f41e040858082)) (q (w 0x40411a859f034e 0x4a449381b503ce 0xcec0138803025a 0x59c23a8061099a) (w 0xbc40878419090e 0x18a04ac4c5086a 0x11c0428095053a 0x10642438167122e))) (q (q (w 0x104178810f0dfe 0x15ac3ed4063886a 0x106c08a814c810b 0x10d401682ed122a) (w 0x11c2434095801e 0x10d437c874b0092 0x11e03180950fb6 0x1f6c29584c5022d)) (q (w 0x79c39984fb0cd6 0x113c30a87f880c7 0x109424786a3094a 0x166c36280f30606) (w 0x14542d985b50b0a 0x69c46885a50ff6 0x13140e384cd0a02 0x195c4a0864c812b)))))))) (q (q (q (q (q (q (q (w 0x174425685b30cb2 0x1941ca85a70c66 0x42c01d8037058a 0x44c0b181290202) (w 0x239c013808f0012 0x1bbc39e81971236 0x133404a836b07a6 0x2c2628061086a)) (q (w 0x360318047001a 0x1a5c1fb83450ef9 0x18b436b86b50c8a 0xad2023c1c70d4e) (w 0x1df2032c6770382 0x194047c28706aa 0x24dc337406580e6 0xb7403280730d06))) (q (q (w 0x133402388b10b62 0x18c26281c700c2 0xa043ed4047801a 0x1314031800d008e) (w 0x65c1be88d0801b 0x185431d4047886a 0x16c425586ad0cf6 0x1c22031c5a505b6)) (q (w 0x34266806306fa 0x11e2628061008e 0x714031c1510215 0x76408a8841044e) (w 0x10d402380270fb6 0x18c113404780c2 0x38428a40639082 0x131418088d10b4a)))) (q (q (q (w 0x11c335800d086a 0x3448384cd00c2 0x340f5871e801b 0x19a43a440478fb6) (w 0x3430f804680c3 0x1961bd83c8808f 0x741e983af0361 0x7644368065086a)) (q (w 0x25602380850f7a 0x10d404a80610fb5 0x194204ac7bd03b2 0x192a05ac65502ea) (w 0x55c30c86310382 0x11c08a87a48177 0x76403140c5812a 0xec0784063886a))) (q (q (w 0x1072070c1550216 0x18c3ed40f187d2 0xd9421a80c5038a 0x19404a8377004e) (w 0x7140954063808e 0x18940dc8654818b 0x89c13288e281e7 0x1e640f185010fb6)) (q (w 0xdd4013806302c2 0x19404a836506ee 0x18e02384c5086a 0x1ca425e81e70a01) (w 0xd9417c410f86ca 0x43e08f810e822f 0x182095c4c900c5 0xccc3ea40618866))))) (q (q (q (q (w 0x19ac32c402d805a 0x16c36a86d9095a 0x1fac06c88e4825b 0x51e1b986e30546) (w 0x51c016c5570059 0x76c1b987eb0dc6 0x5363a88192828f 0x1020a8c07f0a2d)) (q (w 0x1b2a0aac5571122 0xf143b34157863a 0x58e18986d906ea 0xee442980bf07f9) (w 0x5c619b867c817f 0x102005c00b012d 0x244020407980f2 0x10603d80408123))) (q (q (w 0x92203dc1b70fe9 0xf5419a40978136 0x159a0bac08305ca 0x25c14a41a783a2) (w 0xa04bc6dd1266 0x6c620484070206 0xc60eb83710061 0x1ce20e2c2870f15)) (q (w 0x4540d941db86de 0x124173876c845b 0xc0407b40498106 0xbe4483843b0176) (w 0xc7a041c365120a 0xdec44a40f783b2 0x19d4493856c846b 0xb3c04e4249886a)))) (q (q (q (w 0xdac436409d8632 0x2e06a800a84c7 0x248a132c3750e11 0x79c3de428186fe) (w 0xace27685d48533 0xcd215ac36d0dc5 0x24c2160c3610546 0xb3e21682c580b6)) (q (w 0x22169c45b0c4d 0x1a4a16ec24b049a 0x116c35042e588b6 0xbb622d86ae85cf) (w 0x15ba178c45b0d85 0x22c21342ff8956 0x15ba045c339066a 0x20c2b74301895a))) (q (q (w 0xc762af84d1108a 0xb9c03988bf05a5 0x7b41b787b3063a 0x157a18ec3990416) (w 0x764041431f920a 0xb9c1b284bd0ade 0xc7c169835b0f42 0x13440f6831d05ca)) (q (w 0xb4a172c55f0876 0xb9618f82e50382 0xe8c28483c71055 0xcf417a82e7001a) (w 0x1efc0f484a30e52 0x10ec229818d09f2 0x15bc25582ed0abe 0x6fc041400d89a2)))))) (q (q (q (q (q (w 0xb94284804706ca 0x12ac176800d0f72 0x13440f6843b0ade 0x134417f400d8abe) (w 0x18541b282e6837f 0x75420a87b90672 0x92412881ad0366 0x1e0417e82f1001a)) (q (w 0x24c0a3834b05a6 0x157c1f481bf05da 0x22006c4d1058a 0x107a0dfc3d507ae) (w 0x134416741d58352 0x3420c41e98abe 0x15fa006c1e9022a 0x36268800d0602))) (q (q (w 0x10ec08b89050039 0xc2416c83f8803b 0x21f426b41e98072 0x7360e6884e858b) (w 0x1bea167c3d71119 0x194c110803f0576 0x12c421580950b1a 0x9042ed85fb0cae)) (q (w 0x13dc32a87e9047e 0xa9c10a86190912 0x192c37885b90a26 0x1d1400681e30c62) (w 0x25630783770cbe 0x21c1e187030169 0x149c2be809f07c6 0x136c2d985b70552)))) (q (q (q (w 0xd6c07283990fbe 0x99403186550ca6 0x78c31880950c9a 0x183c30c800d036a) (w 0x1e9425e40878c96 0x20ba043c0870842 0xdd425f40958f4a 0x1e344a2409f89ee)) (q (w 0xc4428181b104e6 0x97c299853502ba 0x231c08187e9111e 0x20cc2c98513080e) (w 0x16d42dc85850a7a 0x39423386f10b66 0x5dc32a40b5842a 0x10ec0f18631016a))) (q (q (w 0x17ec32b8489001a 0x183c30c85db0b8e 0x2540da80870c96 0x10b439487d6810f) (w 0x1d2a043c08709f2 0x5cc2ad4095886a 0x5762318306816b 0x5ce3fe878f0635)) (q (w 0x22d41ea843508d1 0x2274323417786d6 0x1f4c34342738dbe 0x14f439783070c8a) (w 0x9cc4a385c10b7e 0x219402681fd0492 0x44c05d81c70252 0x238421a856b0e22))))) (q (q (q (q (w 0xa438182fd0786 0xec4618231113e 0x5dc13b82910072 0x21344298069102e) (w 0x13ec30f802706d6 0xa6131840f09da 0x236441e88370651 0xfac1da83b90e06)) (q (w 0xdac131840f0052 0x402f40298c3e 0x11dc4374001802a 0x1361a38698802b) (w 0xa4a02fc20b1135 0x102c28781ff0b6a 0x1b6435484a70efe 0x1f6a089c6d30d32))) (q (q (w 0xb0c2db41778052 0x71e1cc84d3078e 0x11dc23a80950fcd 0x90406e815a83fb) (w 0x56e0fe812c81bb 0x1cc42b41fd8da6 0xd6c08786a90463 0x201422a86991226)) (q (w 0x7f409686470c5e 0x56c0f587490752 0x98e0f18475086a 0x55c3da87ab0099) (w 0x1b7c28087fb0e52 0x9cc1b5817884e7 0x7f413181eb0c5e 0xa4e096815b086a)))) (q (q (q (w 0x9cc14987490051 0x11d4096815b0c5e 0x98c0f581fd086a 0xcec1a9880483fb) (w 0x1cb4096815b0d52 0xdac21a81fd04c7 0x7f425e8475104e 0x10d413141fd886a)) (q (w 0x13ec1b584be84c7 0x10d423a874904c6 0x7f60fe81e703fa 0x78626281e10d81) (w 0x7f423a80951215 0x131436f415b82b6 0x1754210811283fb 0x13ec311873f03be))) (q (q (w 0x1b0426680110952 0x134418984d3073a 0x4636986d908ae 0x1e6c03988470c8d) (w 0x244c22c82810c5e 0xea435b84ed0626 0x13ac3174113890a 0xe7c28c850300da)) (q (w 0x4cc09b82c9057a 0x1444380886f062a 0x16042c485050b1e 0xa9c3bf828703ca) (w 0xc4c30985d30be6 0x131c124845509da 0x794219869883cb 0x8c20f2c4210da6))))))) (q (q (q (q (q (q (w 0x187c3ed423186aa 0x18bc139c5a104c7 0x191c21986990462 0x1b640ad845503ca) (w 0x1b0408984210da6 0x4600881fd0dbe 0x1b2c36c887b0dbd 0x1b2c17484dc8227)) (q (w 0x79636986d902b6 0x4636980110226 0x13bc2a287290fb5 0x89c0b3818e8227) (w 0x197c0ec8095812a 0x19401386b7095e 0x10d40898225021e 0x18c36041138d52))) (q (q (w 0x44c36f86cb06ba 0x248a0b3c6d90022 0x1aa40b38375086a 0x79c34441fd8022) (w 0x162c2a181950402 0xc8c034827d080e 0x131c0da82491016 0x12dc21083b70976)) (q (w 0x5da112c37509da 0x1a2402a84fb0baa 0x1aa40b386470f86 0x1b7c36986d90022) (w 0xdd4436405583fa 0x15400886a902ce 0x1e6c43382488023 0x55c2d485010ee6)))) (q (q (q (w 0x174c2f9892906fa 0x1fcc35b86c10c26 0x1aa202ac86d03c6 0x15434c877f02c6) (w 0x21b436c845509a2 0x13b40f2811280ab 0x16143f980550dbe 0x78c2d682d70b66)) (q (w 0x16d42c986d90e02 0x18c0ad86d30022 0x1b7c1e586ca80ab 0x1dfc354811f0052) (w 0x15429586991226 0x56c03184550d82 0x16cc2c286d30db2 0x1b2a02ac1e30022))) (q (q (w 0x18ba0b1c6d90f2e 0x1b043f781678702 0x16cc2b286a900c6 0x1b2c02a86470022) (w 0x43c42287da80c7 0x58a031c43d00c6 0x56c03186991226 0x115c00885b50b36)) (q (w 0x18e36986d90dbe 0x23320b1c8ff0c8d 0x18bc1038689042a 0x22fa0f2c6df0c8e) (w 0x58c34c81e506d6 0x18c02a80110b66 0x58c030802882c7 0xdd4042416380c6))))) (q (q (q (q (w 0x1cca0b1c16300c6 0x23340b341e589f6 0x191c34486df042a 0x58c00885b300aa) (w 0x18c34c82070d32 0x442d9816311fe 0x44a031c0550c8e 0x23fc22a877f044a)) (q (w 0x16cc2c286d30db2 0x18c02a86470022 0x130c008c06309ba 0xed41fc4063867e) (w 0x58e26486c08227 0x16ca089c3090225 0x18c36f416791fe 0x118c26483c483fb))) (q (q (w 0x55c31c42078dbe 0x1b2c36c830303c2 0x78635486b70d32 0x7860f084f908e1) (w 0x1b6435b84c3040d 0x77c09e80110d32 0x77e03087da827b 0x81e23286e70511)) (q (w 0x8962b984d70dbd 0x17e02f866b0bf5 0x13042fd807b0c01 0x17c2fb84350cd6) (w 0x574096405f80a2 0x57621a88eb0982 0x1cc2fb872f0322 0x182402d860d00be)))) (q (q (q (w 0x1cbc2d7853b0746 0xa06218887280bf 0x1f8a144c4ab0c0d 0x1cbc37b4293836a) (w 0xddc48442a98c16 0x10ec0f3818d06f6 0x1c1415dc1010f7e 0x183429d82a90526)) (q (w 0xa4e02f860500b6 0x3da154c7c70511 0x17ec04f85f706f6 0x65403d81b50382) (w 0xe5421d82a900d2 0x1cbc10584d10ef2 0x16c30680510a76 0xa4c300805f0c0a))) (q (q (w 0x17c379860a80bf 0x1cbc14986010c26 0x1cbc379812c80bf 0x20c29682a4813f) (w 0x13dc2e4811d0d72 0xbac07e82d10932 0x1144264827904c2 0x10b423e82ad074a)) (q (w 0x1f82041c4d103da 0x3de25e8327036a 0x4c404f80830019 0x8dc3bc84531146) (w 0x20e186872f0de2 0x27e26886b90b5d 0x1bdc096843904e1 0x3f60f3872f0322)))))) (q (q (q (q (q (w 0x16ba04fc72f013e 0x1cbc268809f02e2 0x71430d409f8106 0xdac1bf86770cf6) (w 0x57430d411d86fa 0x12fc0da819500e6 0x1a0c21684f7023a 0x7b434f86790dee)) (q (w 0x1c6410584d10322 0x3f4041853b0e5e 0x82c26884d481fb 0x27e07e809f0e5e) (w 0x3f639786f70259 0x1cbc44c84c90019 0x6e44388652823b 0x82c0c981990002))) (q (q (w 0xaec189830d0a76 0xd427c85310a4a 0x4742e6867d0a3e 0x27c041805f0432) (w 0xb3410d871301fa 0x3421f820b09ae 0x3ca000c72f1132 0x64c21d8871046a)) (q (w 0x433f84f90576 0x20c29d820b01fa 0x99404f4001813e 0x1bdc34140358002) (w 0xd601a80830e5e 0x27c1ba81e70975 0x6000803509f6 0x12fa01ac0990f35)))) (q (q (q (w 0x1aa202fc43b02f2 0x1cbc10586c110c6 0x1b62041c12b0002 0x2264112846304ca) (w 0x4397820b09a2 0x1af2000c0830256 0x1724142408380b6 0x226400680fd0002)) (q (w 0x24403340018e5e 0x133424e804c813f 0x1ec36f8675067e 0x1b2c34480e5017a) (w 0x18bc35480730322 0x134335865e809b 0x154261833a809b 0x15ea02ac64702c2))) (q (q (w 0x13634c804d11fe 0x44181861702c5 0x1aa4365833f0db2 0x1de203dc6b70d32) (w 0x16cc03d86df02ae 0x1341b985630af6 0x382026c0550d12 0xac3e5812f01f2)) (q (w 0x79c27c818d0876 0xac39d86d88057 0x1aa436f86990d96 0xae0318027009a) (w 0xac1b981e10099 0x1adc335879a8057 0xd5a015c02b06de 0x312026c1610a02))))) (q (q (q (q (w 0x9c1b281911232 0x10d4015837706f6 0x4f4323405583ce 0xac1bb836500aa) (w 0x1c440c7890a80ab 0xd940f181610022 0xac1bb837b004e 0x1f6a031c055086a)) (q (w 0x10d40138365031e 0xac1bb837b00aa 0x242a008c0110e22 0xac1b2801103b2) (w 0x18bc0318647006a 0xac189837b0ece 0x45c3a9890a8023 0x197a015c43b0022))) (q (q (w 0xac3238099125a 0x1efc34486df0c5e 0xd619f85730022 0x443df8069065a) (w 0x132c1214055867e 0x70404c8215058a 0x18bc01580e50c8e 0x1b2c264857300ca)) (q (w 0x1efc344833f0dbe 0x118413a402b8022 0x14d401f851b05ee 0xbc0a5827d0a66) (w 0x144c12f81490652 0x16dc2dc82390476 0x894162814d00de 0x1b042b98055006a)))) (q (w 0x12242e985f30c26 0x1b2c072802b0da6 0x1efc34482150382 0x197c19f86df0022) (w 0x191c095862f0132 0x65c032801105f2 0x15c0110876 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,229256563482677),(1,7971157823259966379557825250639876),(2,9150512907099087233144),(3,1085495067370872990),(4,13825851550),(5,963875334557728919),(6,15704498285),(8,136904231821438),(9,8539134629197304902975721874522116),(10,1630372891680661578),(11,195720318353413),(13,139101912670389),(14,75264524610578722456142006),(15,1139547610493231288),(16,995405482033348757),(19,13423018121),(20,9187559536327413899464),(21,136905372729470),(22,8228216240208503832759),(23,1369155862660497452),(24,8265109729455568773273),(25,633893310309008307953238999189),(30,13691617436),(31,14351918195407746891782),(32,959373385405841557),(33,130306423660725),(34,117111680147637),(35,136904902926548),(36,348489025131001453791300041988100272095381),(37,113812339941562),(38,1135044010328981685),(39,12101964889459450740753),(43,9150665994297548857451),(44,860291443482411160),(45,121),(46,633898146676441619514552549552),(47,9445854494552154079358),(48,16711868617),(50,16711852185),(51,873787398487720084),(59,1117009269243445337),(60,959373384130699413),(65,16644784218),(66,16711876822),(67,75264524655613617137229878),(68,855784545655709849),(69,1044953875235782809),(71,4169450596152258240537),(72,968380584794800279),(74,75264487753106725725986952),(75,136355548954729),(77,14430052535),(78,217903139096903148601212043272),(79,7932973750639003910292),(80,139101912703165),(81,990909029164458135),(82,7969817686545534206100),(83,104465954169007),(84,968378385771700377),(88,15121510078609214046209153087049875460),(90,131405465510039),(93,864791196094103609),(95,5192891137763731926216213077229725),(96,139104127295669),(99,9298154414233064259749),(104,7896107292886314451095),(105,65592084914384825035800735),(110,792320013149394923604786012185),(113,106389051217824414873919509),(118,72846082666534654589804701),(120,1085495066834026654),(122,1080987069898653896),(123,762646328392345420884789919797),(125,102266259726501),(133,98967590576290),(135,9187559540176308592853),(136,12953510063),(137,5192893613643810487965164768559256),(140,7932969250889076621465),(143,139104932782293),(144,1013431976378949785),(145,14020088496006164389941),(147,16040943774),(150,1966192),(157,6491123774564741352065623545708576),(159,8265123229804727623734),(162,1139528917520392345),(163,136903627563161),(165,17780270328602092265278209970992627716),(167,1139534415213011092),(168,959367338091905177),(170,968380585264742583),(173,136905305702511),(176,16712081589),(179,1715988014717018165),(180,1974447),(181,16913465468),(182,563009334029025316),(185,59157542287310640247486204246695157828),(186,72543851184606650820034760),(187,9187559536327279575222),(188,9187523502582391054462),(189,188186230592479744848992272388),(190,1896056129751384131),(203,1121523865061326974),(205,139104396091548),(206,864795044787560597),(210,2031742),(211,15570837687),(216,534983033636285438063211416663413510684676),(222,864791194214801465),(223,123710025162926),(225,8892393616749081665711),(227,314474553079800149736623251481),(230,959370087005331609),(234,1071965575784620183),(237,136903627710645),(239,16711753910),(242,16711950529),(244,633898146196754205558101770392),(251,1117010369560379481),(254,16711139452),(257,118779765975004035110010884),(258,279803768724218869948598460441),(259,563007134200668237),(260,11363577187812560371741),(262,208915598368813),(263,968383334245195959),(264,16175186103),(267,58035302093306951146840084),(268,208915598319661),(271,113262651170997),(272,117572721930475793989894150),(275,1044936280902074504),(278,12752183446),(279,1044957723526545559),(280,3984965141016653242393),(289,105565600006207),(292,16711630906),(295,102816686727343),(305,16711598233),(306,136905372737749),(308,8265123229802445840438),(312,9187564039926034473140),(313,139104932864153),(320,1153054011731837121),(321,16644489343),(322,2031798),(324,14362337297),(327,3514715),(328,112163609419970),(330,2031830),(332,16711876801),(333,999917878962151625),(335,136353670168665),(341,864779649745617045),(342,132506923630758),(343,557140121178950016089791701152),(344,128106796474565),(345,139104932864201),(346,1013428126947401881),(352,1013431976379195599),(354,37782326356634788933599264),(357,12986944728738331992096),(359,1013428677844066463),(365,117657945759768),(366,113262651236535),(367,72846488485888830205403332),(381,2292152470062705267505270049783812),(390,3416379),(391,3416411),(395,240188780772721990179609911321),(400,9335137999663073337517),(408,76473450493255292561400001),(415,16980582641),(417,103366375415972),(420,1117015867253227609),(423,1117015867118518361),(427,17181909173),(428,1117015866313211993),(430,1711436585461620827),(431,15385413319319394017384),(433,990910129817329860),(435,34155733495851972295204889),(444,990909029500231833),(464,139103322218668),(467,93094372479752616372772889),(468,1139547610493493463),(473,136905372737717),(478,139103053717676),(486,106390158035979637269012512),(498,106389051217826614904102937),(500,16175194270),(502,633893310419711282147162030256),(520,963883583378350277),(529,614074481177551579073395228692),(532,41210611604508805778773278520133484570),(563,563008784273154093),(567,1044958823105355971),(569,131957302050973),(584,111225787599531549674766384),(592,14362869824),(608,1121523865665151129),(620,102767992727026588623478804),(641,14351864145614343290884),(643,77379554359468630784475293),(645,37783101322573159686963280),(646,240188176162224716727684694036),(647,3481957),(648,3514709),(649,3547457),(652,14315015698961427202052),(653,14499483139698522718212),(654,3219755),(655,14942204997467551956996),(656,77380144799411771899748512),(657,208915598762044),(660,100617461989524),(661,136903627710648),(662,136903493492920),(663,1589821251902939156),(669,3416373),(670,3449141),(675,4612172440176251281428),(676,7047484994706893734024),(682,127556637876387),(684,129207046365350),(686,2695489),(690,3449173),(692,26599504284292136235868180),(693,16711876791),(698,11363757330148387692569),(699,2892123),(702,3514721),(705,3416421),(706,3449189),(707,16174817463),(711,3383659),(712,3416427),(713,3481963),(714,4612172458870365184074),(718,100616455331999),(721,1139547060199948383),(725,1535779156154605642),(733,3383679),(734,117659824807988),(740,16175161527),(750,562164749229097569010686127702842412154884),(759,127555631227046),(762,16174743735),(766,16174735486),(778,4612122914324849532953),(782,2842939),(783,16711868569),(788,9335115474518916210876),(795,107603253337730461379420212),(800,76171181973697008147112021),(816,968387181864665239),(817,9335115474518916210869),(819,9335137998564702724284),(821,2039991),(825,202867143933988),(839,1139534415615500477),(840,792349332072929289072020750390),(846,136904298930358),(881,972895730301067417),(885,14462598659850004201478),(888,1711436585125814325),(889,1711436585461358645),(891,1711436585461309493),(894,1630371791967707210),(896,1630365194897940522),(900,136905372737752),(901,118211795820694),(907,136904768684213),(912,12282405014),(914,9445818439364976746656),(916,1153058409375523029),(917,12349530262),(918,1121523864994226360),(919,3416445),(921,17181909185),(922,990910679573176515),(925,563012082338537545),(929,1153058408301519029),(930,140754200436952),(931,113262516822174),(933,15973810359),(942,132506722164943),(943,1153054011597390000),(951,1044941228704399496),(952,14093884489946221781051),(953,57491281268285738268900803298793144324),(954,563012082808356932),(955,11363577191111565156377),(956,1711436584052072501),(959,1603343596932210761),(961,12953567415),(962,15973556422),(969,1531272257522442260),(971,111225344864161882050404425),(974,1531274456747122761),(975,106389051217826615440973849),(977,106389051217826615239647257),(979,968391031162069145),(980,208915598811228),(983,195724143591528),(984,864793395117137981),(989,122060220833993),(990,16711876792),(992,209464213700644),(994,4612194975768721924169),(996,1531277205794627657),(997,140754200436917),(998,1711436585461358651),(1000,923343489412317364),(1002,104465886896278),(1003,14362787894),(1005,1753270),(1006,12752191671),(1012,96717644530288698296016921),(1013,999917878961954969),(1014,999917329071923353),(1015,12544222869319833788441),(1021,140754200223945),(1023,118210990366873),(1027,132507124818121),(1030,16980582593),(1031,792320012116377257676477235225),(1033,792320013149539043741067051033),(1034,103366375415956),(1036,130855172759727),(1037,12765583799854018551837),(1038,9150269673678358126647),(1039,96718751479049958145302553),(1042,136902688047257),(1044,29319587364915352709799961),(1046,990910129816936596),(1048,1603343596932366404),(1053,13577366650333441097808),(1054,810733705035440277),(1055,11363464596172608577555),(1058,136903493492919),(1060,15532572889063621042201),(1061,26297272829388478942191641),(1064,1603340298195738669),(1067,3984965142666726154260),(1070,132506923491529),(1071,633893310345870262656795377840),(1075,12953542839),(1077,9150449850652828827709),(1078,16711876789),(1079,1630365194897940554),(1081,9445818464107210014913),(1083,14020606465495427686492),(1088,1711436585126027349),(1090,1603372185442672744),(1092,878300893853974677),(1095,792373507637297527228543107104),(1096,104465954168995),(1097,118209849516185),(1104,968374537346662553),(1106,1004407182790541471),(1107,495231026451139551355820744758),(1110,103366375415981),(1113,130857454461103),(1116,100067638763572),(1117,4612194975768654815305),(1118,187475122028636),(1122,116561655349317),(1124,118210252169369),(1125,7932928710794708025496),(1130,103366442524835),(1131,16912924796),(1134,136904768684185),(1135,118761551200349),(1137,12752183477),(1140,131407411396759),(1141,136905372737689),(1145,1139547610493493461),(1148,130856313708710),(1149,1441187618913452049),(1153,109963377631304),(1155,16712081601),(1157,14362787966),(1158,105565330792512),(1159,117660630564928),(1163,1080995317913600191),(1171,16712007863),(1173,140754200207513),(1174,4612100385330925314068),(1176,1135043461243666541),(1177,136355549610089),(1181,107601777508084738412945472),(1182,1117002666804420677),(1185,1117009269243183173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472821,get4 s2472821 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472821 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd621a8011032d 0x242a02ac435032d 0xd421a856b021e 0x994008c0110056) (w 0x10d425e81d902ee 0x17a015c01106ea 0x1bc201ac01109ee 0x21b4344864702ce)) (q (w 0x1a64008837f0982 0x18ba02fc4350056 0x1b7c231805f011e 0x17e01586a90d32) (w 0x44335869d10d9 0x18c02f864680c7 0x18e27684b880bf 0x1a2435b82151095))) (q (q (w 0x9c41b5865f0372 0xd42fe862f0c8e 0x1b6427b88eb0f96 0x4403186df00be) (w 0x10d401588c50d52 0x212c10a81fc806b 0x18bc1b586890d6e 0x7ac0bc81e70c8e)) (q (w 0x10d401a81b503c6 0xac3548011118a 0xac42281de8057 0x44015837d00aa) (w 0x6ba015c1a50023 0x23ea01ac41f11d2 0x12b42fd4055842a 0x16c30681d900bf)))) (q (q (q (w 0x2542fd40638c26 0x1942968027095a 0x184c02d860d086a 0x13c2ae825c80cb) (w 0x17dc14384250376 0x19ac30f86030bf6 0x8dc25586070a56 0x19430284c70bfe)) (q (w 0x7c3de8601067a 0x14419f860b00c6 0x16c306843500a6 0x18542fc401f8c26) (w 0xd942fb8605009a 0x184402d860d06e6 0x1812026c25507be 0x14f41ca83a301ee))) (q (q (w 0x15410a8551058a 0x17ec2fc823d036e 0x144026856b0e2e 0x184402d860d086a) (w 0x1802026c613003e 0x16c306804d0532 0x241c39d860a809f 0x1814027836f0c06)) (q (w 0x13430081e70e5a 0x184402d860d086a 0x15ac02f401f803e 0x183400f860906d6) (w 0x184c144861300b6 0x13622a8230803f 0x17ba027c8a70cb9 0x16c2f64051822a))))) (q (q (q (q (w 0x1561ea812080a7 0x15ac02fc4ad0bb5 0x1961b580638be6 0x51c2ed84ad0be5) (w 0x23e03085e080f7 0x5842ef86150bb1 0x178c39d85eb09f2 0xdbc2eb85e10be2)) (q (w 0x17a4031836506e6 0x47c2f1406380ca 0xf1c19f85eb06ce 0x18c2f980650bd2) (w 0x175c0a3805e80cb 0x17e04785f300ca 0x18c02f84c50bcd 0x272031c73300bf))) (q (q (w 0x178c1aa828700e6 0x19ac2ec87290176 0x8c0128357086a 0x175c02f87fb0bc2) (w 0x17ca011c06300f6 0x14c01185e50956 0xa741b8808a8047 0x7a41484025886e)) (q (w 0x2c0d540538646 0x7c3b9400b835e 0x7c28c405f8046 0x19600f851a80c7) (w 0xfa03dc01f0a3d 0x1baa01fc01f0046 0x140a045c023003e 0x8c17d408f8046)))) (q (q (q (w 0x8c00f85dc812b 0x8c00f82208133 0x8c00f80b0813b 0x4e00f80128163) (w 0xa05ec01f02f5 0x80a001c01f0046 0x8c0d840c5803e 0x8c0a540e1803e)) (q (w 0xfc031401f803e 0x23e04780628047 0x1b3a079c5230db5 0x34269405780ae) (w 0x15e0ad8056801b 0x2207bc28d06c5 0x3e63ae83e91166 0xefc235828d05bd))) (q (q (w 0x45e020832681fb 0x8ba08ec1070a51 0x1eec385842f08fe 0x284314411f900e) (w 0x4ae25580108243 0x249c32984ad0021 0x20e041812f886a 0x4c614282a10dc5)) (q (w 0x1d1a09ec51d0115 0x19ac46b414781b2 0x52e26480468293 0x12820a6c2b30291) (w 0x115411886790052 0x18d42618681084a 0x186c19f86830cee 0x1d0c486415784e6)))))) (q (q (q (q (q (w 0xcfc01483750cf6 0x4cc047415d89da 0x1c0415e82b9026e 0x1b4038858f002a) (w 0x24ec1aa88570b02 0x109422a815d0cf2 0x172c34186770022 0x56c09782730c36)) (q (w 0x55c2618681067e 0x1cca00ac4c50492 0x5240a6801509da 0x52200ac149098e) (w 0xcfc096406d898e 0x13431040718292 0x1a3421286af0d1a 0x13613984350752))) (q (q (w 0x1a6c0abc4350751 0x130c00884ab009a 0x12ac41886ae809b 0x1a40ca853f0a1e) (w 0x12ec193827d036a 0xdd421084c30646 0x1344798029076e 0x534276833f00e2)) (q (w 0x92410080110292 0xd5a00ac01500da 0x55c2de402989da 0x122014c0110052) (w 0xa2019c03305aa 0x195200ac149002a 0xa600884ad0cd6 0x12631887790c95)))) (q (q (q (w 0x13343d8816110ed 0x584024404d89ae 0xe8c1ae84ad0cb2 0x1f242b285b30022) (w 0x12600883a31206 0x1342d985650f91 0xe8c0ef8049025e 0x240c00840498052)) (q (w 0x42024c1df0092 0x1344320404d9172 0x1f24326406d8022 0x77c483806c80e3) (w 0xa633580290092 0x142a024c5bb09d1 0x212036c2e105c6 0x186014837d00c2))) (q (q (w 0x24b42d988490ca1 0xe74039890f0246 0xe9a042c5bd05b6 0x12b43258619042a) (w 0x443d485b30a7a 0x18dc31f4123825a 0x1ea42d985850246 0x48e189812d00c2)) (q (w 0x48c1ce8047025d 0xa4189836b0e12 0x13a023c2630fb6 0x12b4326861906aa) (w 0x1344008812f073a 0x1cc10b404f80c2 0x1334256861908c6 0x4b400880bb009e))))) (q (q (q (q (w 0x23ac026c04d04c6 0x1324097404f8052 0x13c3a2836b010a 0x44023804d09ee) (w 0x19ac01481e50052 0x11c1d98028808f 0x13e189814a809b 0x16cc2c2856502e5)) (q (w 0xa1c0978881073a 0x1a340278463084a 0x1f6c0e7812b0d62 0x136026804700c2) (w 0x1341b5886d008d 0xc841d040298052 0x11bc0488338808f 0xda414e842f0aaa))) (q (q (w 0x15ec2b28070809b 0xa4262865c809f 0x13c1f040618c9e 0xd340308269027e) (w 0x1954412864d0606 0x7ac19f8659002a 0x193c014865d0cbe 0x2372030c92b009f)) (q (w 0x1ef2038c04f06f6 0xdec0308071096a 0x5dc327404f809e 0x9940ef80150052) (w 0x5600a80290c9e 0x1a443d184cd04d1 0xcd42a8857b0786 0xa9c1b7829d0026)))) (q (q (q (w 0x195402786190b8e 0x64412a864f002a 0x192412188288027 0xa1c2868269099a) (w 0x1cc009864d0606 0x1224087864f06a2 0x18640728255086a 0x4e00a8655009e)) (q (w 0x193410284c504d1 0xd44009863103b6 0x197432a804f0c32 0x1224087864f0052) (w 0x192a009c015086a 0xa432e8013101a 0x10d4244810f0c9e 0x21740434013802a))) (q (q (w 0xa43278015003a 0x4c32c833f0cba 0x2541f340138fae 0x21cc06683e8802b) (w 0x760c6826b0e4a 0xa601c8361017d 0xd0a00ac0e30029 0x1cd408b404f8f5e)) (q (w 0x1394076819a80c3 0x217a038c4fd008e 0x13f41988121092e 0x125428340858612) (w 0x13f403880850336 0xffc133849e810b 0x2841dd830908d6 0x482042c4fd010a))))))) (q (q (q (q (q (q (w 0x6aa043c4fd0a42 0xa8c07840bb8392 0x156416e8782817f 0x84c0ca40e3822a) (w 0xb2c1f180630172 0xaf415c808e8173 0x3b600886dc811f 0x962078c2490ce1)) (q (w 0x4a06fc0df0482 0x46008866b095a 0x7d2009c13d0271 0x12ac076410f815e) (w 0x48e2628082822f 0x5aa095c6730f2d 0x2074342412f8022 0x4e600881bd0cb6))) (q (q (w 0x20a09ec0110529 0x44315413f8992 0x52e00886428293 0xd220a6c0110d49) (w 0x4435941578022 0x576008869482b7 0x13fa0b0c0110db5 0x4432d41638022)) (q (w 0x5ae00886ce82cf 0x173a0b8c0110d09 0x4436341738022 0x5e600885a282ef) (w 0x7da0bdc01106b1 0x44214418f8022 0x65e00882848323 0x21aa0ccc0110505)))) (q (q (q (w 0x4400241a58022 0x6c60088930800b 0x250a0dbc0111279 0x4421141b98022) (w 0x6f6008834e8377 0xa7a03bc01100ed 0x4449941c58022 0x25e0088096839f)) (q (w 0x4c2079c01101e5 0x75c0d740118022 0x4c64648147011a 0x1620a3c3e90421) (w 0x16c0b94059819a 0x3de1df80f683b3 0x69a0edc1d71125 0x6400141a7886e))) (q (q (w 0x660ba80f48007 0x44a06ec1c101b9 0x5c07040398072 0x860108032802f) (w 0x20a00ec1dd0039 0xf640414033899a 0x3d61d7808281c3 0x20a089c3b10105)) (q (w 0x2cc041417587b6 0x2ce1c280b68107 0x133a05bc38507b9 0xf5416041df870a) (w 0x46008813c83c3 0x2a200ec4310039 0x22054c8a102de 0x5be1b481bf0536))))) (q (q (q (q (w 0x2fe2188115017d 0x78e0b584550259 0x7c20f2c4ad02cd 0x17e186830f00be) (w 0x11040f8861d0715 0x17c2df84e90886 0xa8c05b405f846e 0x1fb404e87a70192)) (q (w 0x207c0cc84e90292 0x8dc0bb854f0b7e 0x326076817101e2 0x144c2fa81b504ad) (w 0xbc27485c5032e 0xc340f881350886 0x1ec03185370192 0x12ac0ad805f0736))) (q (q (w 0x11540bb81730296 0x3c411b845f08ba 0x5f202fc0ed02e2 0x2c4045827f052e) (w 0x111409a8137015e 0x117c03281f103e6 0x32618680b188ba 0xba09bc30f1035)) (q (w 0x394226825b026a 0xde407e8149056e 0x164422a80c902ba 0x8dc09b807b0a6e) (w 0x170422f817308ba 0x272017c5c50a26 0x13a2064c443021e 0x4dc03180c9005e)))) (q (q (q (w 0x117c22e8173061a 0x2bc045402f846e 0x1961c880650193 0x3f62a5828f1036) (w 0x11ec221844103e2 0xbc2df84e908f2 0x7fc271805f0036 0x117c22e817702e6)) (q (w 0x3c411b812302f2 0xbe0768171098e 0x66427484750421 0x5c407882370b7e) (w 0x2b4011410f81da 0x11ec220838f015e 0x22b40a5402388f2 0x12b40b381f10402))) (q (q (w 0xc34187838b088a 0x13941ca83bd021e 0x48c0788237005e 0x6c422984c702f2) (w 0x5c40b580ed03c6 0x5240bd879e805f 0x80408f814b039a 0x15f425581f102b6)) (q (w 0x12b40b384e90b86 0xf1c0b88237061a 0x7e2056c17701da 0x78c22280ad0712) (w 0x3b40b8823702d6 0x6c401784e1061a 0x524072813a815b 0x17c058815d06f2)))))) (q (q (q (q (q (w 0xe4403d81ef0a6e 0x11341c581350736 0x17042e28513015a 0x117422a817309d2) (w 0xf1c0b581e308be 0x5c411b81ed02ee 0x1644187830d01da 0xbe01781b109be)) (q (w 0x1104011839b00c9 0xc3c1e3847908f6 0x117c22e8173005e 0x8e076817702d6) (w 0x7c40fc80c50191 0x11ec221844101fa 0x8c2df84e908f2 0x117c22e8173046e))) (q (q (w 0x3b41e3817102d6 0x131c078402382ee 0x6c40a68023005f 0x17e255815a8047) (w 0x8e0d880230245 0x8c032c587032d 0x13cc140402383c6 0xc6c202820880f7)) (q (w 0x1d603a85650a7a 0x20a4056c1db0291 0x206a058c17702e2 0x1d61cb80750ae2) (w 0x1d43f7801f0b55 0x48c1cb81db0292 0x5dc0b98245048e 0x26c0db401f88be)))) (q (q (q (w 0x5240de80730632 0x158403ac1db0626 0x4f400f80ed0092 0x2c2024c19701da) (w 0x11d4229801f00f6 0x65c0768049027a 0x13cc111801c803f 0xe5c29787a2803b)) (q (w 0x1c47c80908093 0x4540258093016a 0x1e47187210862 0x7c0a5813d003a) (w 0x78c01181ed032e 0x5e4229816b0362 0x76c0cb401d8362 0x6c400e802e803f))) (q (q (w 0x1fb4107802c803b 0x65c09e81d30f4e 0x4e0af80128047 0xb61c5857707c5) (w 0xbe0bb87a302e1 0x70a03dc0390035 0x1392050c0a10612 0x92c0c280a107da)) (q (w 0x6c409e84fd037e 0x28600e819708a6 0xc1423f80470361 0x1a3c0d84047803a) (w 0x1641f480848163 0x6c404380e901de 0x2c4050801d08a6 0x11c16e4059803a))))) (q (q (q (q (w 0x65c02c84fd04da 0x740d883a10316 0xfd41f48070808f 0x740d8804701d2) (w 0x6c2023c0590142 0x7427e804709ca 0x9ea023c05908a6 0x6243af40598542)) (q (w 0x126a038c2cf07e2 0x241f4817f0862 0x1c61d084f100e2 0x65c00e84530362) (w 0x62424f4085827a 0x6c427883a108fe 0x742298085060a 0x11fc2188498810b))) (q (q (w 0x3341164087860a 0x8b2050c3ff0196 0x2405080d901ae 0x21404381970306) (w 0x286229801d09e2 0x16741ff80d91149 0x127c25183e90826 0x7427881970142)) (q (w 0x1e4a050c453010a 0x1cc3bb85410a22 0x2c60eb814900ee 0x5741898115035e) (w 0x3160a581710616 0x2c60ae83130161 0x2c43ee80b50421 0xc2400d80c50296)))) (q (q (q (w 0x7fc0b880a10616 0x11c2728087032e 0x114c042801d09e2 0xac405487d08143) (w 0x46c40c88f900a6 0xb3c00483e901f2 0x2a61b0811f0646 0x139404384c7027a)) (q (w 0x65c023808509e2 0x7422980a1029a 0x1ec41e401d8362 0xd842788339056a) (w 0x6b2023c14f0186 0x78a03dc0a70cc2 0x4143e0401d803a 0x235402040858432))) (q (q (w 0xe7445e84d88083 0x11fc038813c810f 0xe8423684f10932 0x158418a40a18332) (w 0xf3c1a084750132 0x1c40c4815b0936 0xc2c182815d0372 0x13c400e81730142)) (q (w 0x5341d0846d072a 0x131c0788113076e 0x1c6218843f0332 0x26609c81450fb5) (w 0x24406980b300cd 0xcac145811d02aa 0x6c11583bd064e 0x68c0d08153043a)))))))) (q (q (q (q (q (q (q (w 0x5941294067836a 0x22440d7812501aa 0x152412940a1821a 0x1c8404987dd0352) (w 0x26403381b5033a 0x12c05a88f8814f 0x10439081150356 0x19c0da80a70083)) (q (w 0x8a445640a78132 0x9c26380a68163 0x48c04c806700fe 0x2a033c11702b6) (w 0xa3400d400b821a 0x17a053c1a10656 0x29c040803d01ee 0x19c07680b1077a))) (q (q (w 0x282033c1b50132 0x16c0334099820e 0x2860cc80ec80cf 0x131c40a81cb0081) (w 0x18a020c13d0142 0x7c4057803f0266 0x4dc274819108f6 0x15f41e68123078e)) (q (w 0x15342a9830d0b76 0xb1c11b880f0a9e 0x7fc10e801b01e2 0x19c0ae817b0082) (w 0x5c40a480e502e6 0xfe0b580ed02ee 0xfe01f811f0279 0x16ec3b883c70245)))) (q (q (q (w 0x7fc02b880f0a9a 0x1614027404181e2 0x25c07887710b82 0x3b402b84c702f2) (w 0xfc00e80a102e2 0x87402080ec809f 0x19c0a4803f009e 0x4f201fc17702e2)) (q (w 0xfc020c07f105a 0x66c0408814807f 0xd8402f404f8cce 0x3b4027801b0072) (w 0xe601f80a109e2 0xd0c08380610079 0x53c1b080810162 0x1384010403d827a))) (q (q (w 0x4f40a783610646 0x28401f8039007a 0x3dc08b815a8043 0x28401e801b0042) (w 0xef200dc041007e 0x130c050801b0162 0x6616a80188037 0x101a00dc05b0035)) (q (w 0x153c27482570916 0x14e429d850f0b76 0x80411b81950a7e 0x52c0a480f10382) (w 0x16c0b880ed025a 0x640e783fb0786 0xedc191827d00d2 0xd8416782ab098e))))) (q (q (q (q (w 0x6c0cb813d029e 0x8615783348033 0x95c245848d080d 0x143c2dd854f09d2) (w 0x65429f85390a76 0x3c40e08201046e 0x3b4096814b0292 0x841e1805b02e2)) (q (w 0x9f403484c70032 0xaac00d83b70646 0x53c0cb8361059e 0x4c43f54019827a) (w 0x4f400c836100aa 0x2a43334019832e 0x13c402a807d0336 0x861db814f098e))) (q (q (w 0x45424984950251 0x11c01b86670216 0x3c13b88890802 0x8402982ab004e) (w 0x53c00c84f10036 0xd841918197059e 0x4f402683b7027a 0x2e2007c1970032)) (q (w 0x161429e857d10a2 0x2bc2a88553013a 0x5240c880e5103e 0x8040b9816b03b6) (w 0xf1c0b880f1046e 0x10843a5401982ee 0x13a423a84c30032 0x65c1e382370296)))) (q (q (q (w 0x3c0b880f102ee 0x207c05640198036 0x5c400c85c50a26 0x5dc0cb80f10296) (w 0x1e200cc01b001e 0x36405280110faa 0x1fac17780b7019e 0xcf40bd86e3011a)) (q (w 0x4600781970032 0x440cb81c10159 0x48c02d81710296 0xac263813d0036) (w 0x11d414e87848023 0xc40cb401989d2 0x1714289881f0292 0x4f409183c70032))) (q (q (w 0x52c0788177046e 0x3c00d805b02e2 0x3e01584c70022 0x48a008c18300b9) (w 0x76c03b879d070e 0x14440cc877110de 0x16042c485bb0b1e 0x4f40db8057080e)) (q (w 0x57407680f1029a 0x4b402d8171003a 0x66263800f039e 0x6400dc05b02d5) (w 0x7042b440198986 0x245a010c14900e6 0x26c0cc402b8096 0x4f4018c05b01da)))))) (q (q (q (q (q (w 0xe8200cc019006f 0x14201cc19f0212 0x65c00c814b0862 0x76c010403d80b6) (w 0x5740b88201050e 0x65c01e813d009a 0x3c400c800f029a 0x1262010c05b098e)) (q (w 0x39c07583e90336 0x574185842f0802 0x13c40ad818f0682 0x1da01ec33d029a) (w 0x65c01e804d03b6 0x640b58071001e 0x130c010805b01da 0x5240ed813c8043))) (q (q (w 0x1554055809e807b 0x164217829d071a 0x9f40dc82b7061e 0xc5c01680690af2) (w 0x5c40728049005e 0x2b40bb814d072e 0x3b41e38019001e 0x65c09e802102ee)) (q (w 0x66200cc05b0246 0x55c1a6815d0ffe 0x3b40a68019037a 0x84007805b02ee) (w 0xa441e81b2801f 0x46405d814f09ea 0xd8416780090236 0x6600781e105ba)))) (q (q (q (w 0x1c2c09084731079 0x2ec08c801901ee 0x78416e80090236 0x53c1db800f0986) (w 0x1ea00cc361059e 0x3fc048402185ba 0x50c13e82b700b2 0x61c0c08407088e)) (q (w 0x165c09285850b22 0x4ac3cb81010b32 0x1cac0ae81cf004e 0x74404d81db10ce) (w 0x4b40078199022a 0x5ac02b801d02ee 0xa602d84c301da 0x88c06080390cc5))) (q (q (w 0x89a016c00f03ba 0xbe0e881db004e 0xe6074824d04dd 0x5340a482310295) (w 0xb400e81cf02ba 0x38c04d801903b6 0xa402d800f032e 0x10c404d802e8033)) (q (w 0x64007818d032e 0x10c43b7400f827a 0xe40a34019831a 0xa627e818d03a2) (w 0x58404380330375 0x1340a58073001e 0x7040148170805b 0x4f40268077005a))))) (q (q (q (q (w 0x16c0a4814d0296 0xa602d801d032e 0x3b401485c903c9 0x7c09e402980b6) (w 0xeac103401f8052 0x51c12680888053 0x6600c8027022a 0x4f2016c85d00bd)) (q (w 0x342d9856500ea 0x5840bb83a3005a 0x52c0cb800f01da 0x3602d801f029a) (w 0x360068019032d 0x18540a480250279 0x5c40bb8161029a 0xd3418a4019801e))) (q (q (w 0x159400c815d0372 0x5341d187790b66 0x7c0bb81610296 0x34007805b02e2) (w 0x1bdc01980f0801b 0x118c440800f02c2 0x6e200cc00f02c2 0x118c09e84070136)) (q (w 0x642d9858502c2 0x52c0a6800d025a 0x660cb800f00b6 0x73a00fc09b0279) (w 0x360068019006e 0x112c23c81030025 0x36a009c6fd081a 0x24c0ba82510b3a)))) (q (q (q (w 0x4400440198106 0x45400c83e9017e 0x3c0b040118862 0x9600781628033) (w 0x31a016c00f025d 0x3c079402f801e 0x3e00781de806f 0x26c02b879702b9)) (q (w 0x42cb819701c6 0x64096846301da 0x3c443381968073 0x1940a581770072) (w 0xc40e7403980b6 0xc609e80650072 0xdc07884cb02d5 0x600c872f0002))) (q (q (w 0x223c2c280170a69 0x39403585b300de 0x524378854708ce 0x17240ed801d02d6) (w 0x52c000854f032e 0x640d2817102ee 0x4f4244803100b6 0xab408a81e48003)) (q (w 0x47c00840178842 0x1bc0788013011e 0x52440987e9107e 0x100c082810303b6) (w 0x164c289819301be 0x16d42dc85850a7a 0x5ac37885470b66 0x65c09e8017003a))))))) (q (q (q (q (q (w 0x52c0b9800d0002 0x6940b880ed02ee 0xc4012805b0032 0xf9419e88de8003) (w 0x139c11f8095002a 0x52407287e900de 0x64c0ed8069020a 0x37c0cb813d0a8e)) (q (w 0x16e429e857d0a26 0x118c37985b30b6e 0x5c40d28001025a 0x5cc00680ed0062) (w 0x16c0bb814b0032 0xb3c0b480088003 0x4f40cb836103c2 0xf2008c001001a))) (q (q (w 0x5c40a580138382 0x440cb806500b6 0x5ac0e788848023 0x7440c088cb0b0a) (w 0x1bdc2d980e3034e 0x5608d812d0032 0x2400a886701e1 0x8c1b081e1059e)) (q (w 0x4402d814b001a 0x560cb813d0002 0x3400bc1e10041 0x540cb8031036a) (w 0x1b42ca4015827a 0x22c1ca80f507a2 0x20fc13e8003064a 0x52420380dd0aea)))) (q (q (q (w 0x161429e851302b2 0x40c004806903b6 0xb3c2a385b30b72 0x118c379816d010a) (w 0x34000836103c2 0x540d281710296 0x4402d812d0032 0x26c0e740018332)) (q (w 0x4f40cc80010022 0x5c2000c05b01da 0x5400081970026 0x2a000c05b0296) (w 0x5040a880010396 0xec15f845101f6 0x87c08880450906 0x242001c0010086))) (q (q (w 0x76c47c80270132 0x40e581150e42 0x1e00380008013 0x5440e6802f0145) (w 0x72c000400b8002 0x460e48000801b 0x2009c8e30001 0xd7c00040158e42)) (q (w 0x60e680008033 0x600081fb0025 0x34167824f02dd 0x2fc002401d86d2) (w 0x5400980070126 0x4f40cb806500b6 0xb2011c12d000f 0x4a012c02308c6))))) (q (q (q (q (w 0xa002c05b000a 0x2c068400381c6 0x12c12980090822 0x35401a81270006) (w 0x540098115001a 0x712001c197003e 0x22ec3e2815b03b6 0x16c0a6801f02ba)) (q (w 0xe740cb8023005a 0xb409f8003029a 0x156402f400380b6 0x65c02d8115000a) (w 0xe02d80ed0006 0x642cb400b8036 0x5740e783031076 0x840bb80e10f76))) (q (q (w 0x440768057002e 0x1c011800b005a 0x3609e800300b6 0x4c00f802b0011) (w 0x1c001800d027a 0x124409a80bc8013 0x16d42cb8449041a 0x143c2c183ad0b1e)) (q (w 0x1dfc01487750b02 0x26c0ae81cf0372 0x9540a680ed00ae 0xb4011800b03b2) (w 0xc02d8025000e 0x1dfc04d815c801b 0x5c43e685b30b0a 0x240a6813d001a)))) (q (q (q (w 0x2c011805b01e2 0x26001800f005a 0x1eec0ae400d8066 0x5dc0ea81c705e6) (w 0x140a481e10546 0x16c00a80130002 0x4f4011802d004a 0x16c006800901da)) (q (w 0xf1c00e81768003 0x16ec3bf84e902ba 0x16cc2d6815b0b0a 0x40a688810956) (w 0x15c00680130466 0x2c02d800901da 0xc012802d0046 0x197000e))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u20 := (R u84 Z951 84)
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
  have good : Claims4 f s2472821 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1482,Z2487,Z3989⟩,⟨Z466,(R u50 Z1699 50),(R u115 Z2839 115),Z4097⟩,⟨Z845,Z2025,(R Z3314 u127 127),Z845⟩,⟨(R u84 Z1194 84),Z2269,Z3775,(R u84 Z1194 84)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1519,Z2647,Z4022⟩,⟨Z553,(R u115 Z1786 115),Z2910,Z4118⟩,⟨(R u84 Z992 84),Z2161,Z3382,(R u84 Z992 84)⟩,⟨(R (R Z1318 u89 89) u122 122),Z2340,Z3860,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z308 71),Z1544,Z2703,Z4059⟩,⟨(R u70 Z673 70),Z1883,(R Z3104 u122 122),(R Z4139 u127 127)⟩,⟨(R Z1051 u69 69),Z2225,Z3569,(R Z1051 u69 69)⟩,⟨Z1387,Z2374,Z3883,Z1387⟩⟩,⟨⟨(R u65 Z396 65),Z1616,Z2761,Z4077⟩,⟨Z751,(R u7 Z1962 7),(R u125 Z3188 125),Z751⟩,⟨(R u71 Z1139 71),Z2250,Z3707,(R u71 Z1139 71)⟩,⟨(R u84 Z1415 84),(R Z2456 u64 64),Z3955,(R u84 Z1415 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1487,(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3999⟩,⟨Z506,(R u50 Z1710 50),Z2859,(R Z4101 u127 127)⟩,⟨(R u84 Z882 84),Z2051,Z3320,(R u84 Z882 84)⟩,⟨(R u84 Z1202 84),Z2285,Z3782,(R u84 Z1202 84)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1525,Z2664,Z4028⟩,⟨Z578,Z1818,(R u59 (R u57 Z3003 57) 59),(R Z4122 u127 127)⟩,⟨(R u84 Z1000 84),(R (R Z2167 u105 105) u122 122),Z3437,(R u84 Z1000 84)⟩,⟨Z1365,Z2345,Z3866,Z1365⟩⟩,⟨⟨(R u71 Z312 71),Z1561,(R (R Z2722 u49 49) u61 61),Z4063⟩,⟨Z686,(R u6 Z1914 6),(R u125 (R u121 Z3148 121) 125),Z4145⟩,⟨(R u6 Z1069 6),Z2229,Z3593,(R u6 Z1069 6)⟩,⟨Z1402,Z2386,Z3910,Z1402⟩⟩,⟨⟨Z421,Z1628,Z2782,Z4081⟩,⟨Z775,(R u71 Z1994 71),(R (R Z3235 u61 61) u64 64),Z775⟩,⟨(R u71 Z1148 71),Z2254,Z3713,(R u71 Z1148 71)⟩,⟨Z1420,(R Z2461 u64 64),Z3963,Z1420⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1492,(R u115 Z2626 115),Z4011⟩,⟨Z516,(R Z1742 u114 114),(R Z2881 u64 64),Z4105⟩,⟨(R u84 Z929 84),Z2063,Z3337,(R u84 Z929 84)⟩,⟨Z1269,(R (R Z2302 u41 41) u61 61),Z3803,Z1269⟩⟩,⟨⟨(R u84 Z187 84),Z1533,(R u115 (R u84 Z2680 84) 115),Z4048⟩,⟨Z599,Z1828,Z3052,Z4128⟩,⟨Z1004,Z2205,Z3524,Z1004⟩,⟨(R Z1373 u123 123),Z2358,Z3875,(R Z1373 u123 123)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1572,(R Z2749 u113 113),Z4067⟩,⟨(R u71 Z723 71),(R u70 Z1935 70),Z3158,Z4160⟩,⟨(R u70 Z1095 70),Z2236,Z3616,(R u70 Z1095 70)⟩,⟨(R u84 Z1406 84),Z2396,Z3934,(R u84 Z1406 84)⟩⟩,⟨⟨Z434,Z1639,(R Z2801 u114 114),Z4087⟩,⟨Z786,(R u71 Z2003 71),Z3304,Z786⟩,⟨(R u71 Z1155 71),Z2258,Z3737,(R u71 Z1155 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z2472,Z3975,(R (R Z1450 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1499,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z4017⟩,⟨Z527,(R u115 Z1775 115),Z2906,(R Z4112 u127 127)⟩,⟨(R u115 Z939 115),(R (R Z2141 u41 41) u58 58),Z3372,(R u115 Z939 115)⟩,⟨(R (R Z1294 u25 25) u58 58),Z2332,Z3828,(R (R Z1294 u25 25) u58 58)⟩⟩,⟨⟨(R u70 Z278 70),Z1539,Z2690,Z4052⟩,⟨(R u6 Z651 6),Z1860,(R (R Z3100 u122 122) u123 123),Z4132⟩,⟨(R Z1025 u5 5),(R (R Z2220 u105 105) u123 123),Z3563,(R Z1025 u5 5)⟩,⟨Z1378,Z2368,Z3879,Z1378⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1610 u64 64),Z2756,Z4073⟩,⟨(R u71 Z732 71),(R u70 Z1949 70),(R (R Z3182 u61 61) u64 64),(R Z4164 u127 127)⟩,⟨Z1110,Z2240,Z3625,Z1110⟩,⟨(R u84 Z1410 84),Z2419,Z3947,(R u84 Z1410 84)⟩⟩,⟨⟨Z451,(R u65 Z1679 65),Z2820,Z4091⟩,⟨(R u65 Z821 65),Z2016,Z3308,(R u65 Z821 65)⟩,⟨Z1172,Z2264,Z3759,Z1172⟩,⟨(R (R Z1454 u25 25) u61 61),Z2482,Z3983,(R (R Z1454 u25 25) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1483,(R u50 Z2557 50),Z3991⟩,⟨Z468,Z1704,(R u115 Z2844 115),Z4098⟩,⟨(R u50 Z854 50),Z2028,Z3317,(R u50 Z854 50)⟩,⟨(R u84 Z1196 84),Z2271,Z3776,(R u84 Z1196 84)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1520,(R u50 Z2658 50),Z4023⟩,⟨Z557,(R u115 Z1789 115),Z2911,Z4119⟩,⟨(R u84 Z995 84),(R (R Z2164 u105 105) u122 122),Z3384,(R u84 Z995 84)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2341,Z3861,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z309 71),Z1547,Z2704,Z4060⟩,⟨(R u70 Z676 70),(R Z1900 u69 69),(R u125 (R u121 Z3136 121) 125),Z4142⟩,⟨(R Z1054 u69 69),Z2226,Z3570,(R Z1054 u69 69)⟩,⟨Z1388,Z2382,Z3885,Z1388⟩⟩,⟨⟨(R u65 Z399 65),Z1617,(R u50 Z2764 50),Z4078⟩,⟨Z755,(R u7 Z1974 7),(R u125 Z3194 125),Z755⟩,⟨(R u71 Z1142 71),Z2251,Z3708,(R u71 Z1142 71)⟩,⟨(R u84 Z1416 84),(R Z2458 u64 64),Z3957,(R u84 Z1416 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1488,(R (R u50 (R Z2565 u49 49) 50) u58 58),Z4007⟩,⟨Z507,Z1724,Z2863,Z4102⟩,⟨(R Z896 u114 114),Z2054,Z3331,(R Z896 u114 114)⟩,⟨Z1204,(R (R Z2297 u41 41) u61 61),Z3783,Z1204⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1526,(R (R Z2672 u20 20) u51 51),Z4029⟩,⟨Z580,Z1820,(R u59 (R u57 Z3011 57) 59),Z4123⟩,⟨(R u84 Z1001 84),(R (R Z2168 u105 105) u122 122),Z3439,(R u84 Z1001 84)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2346,Z3868,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z313 71),Z1565,(R (R Z2725 u49 49) u61 61),Z4064⟩,⟨(R u71 Z717 71),(R u6 Z1920 6),(R u125 (R u121 Z3149 121) 125),(R Z4146 u127 127)⟩,⟨(R u6 Z1074 6),Z2233,Z3595,(R u6 Z1074 6)⟩,⟨(R u84 Z1403 84),Z2388,Z3913,(R u84 Z1403 84)⟩⟩,⟨⟨Z424,Z1635,Z2793,Z4082⟩,⟨Z778,(R u71 Z1997 71),Z3301,Z778⟩,⟨(R u71 Z1150 71),Z2255,Z3715,(R u71 Z1150 71)⟩,⟨(R u84 Z1421 84),Z2464,Z3971,(R u84 Z1421 84)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1493,(R u115 Z2627 115),(R Z4013 u127 127)⟩,⟨Z519,(R Z1745 u114 114),Z2897,Z4108⟩,⟨(R u115 (R u84 Z931 84) 115),Z2117,Z3339,(R u115 (R u84 Z931 84) 115)⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z2324 u105 105),Z3806,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨Z189,Z1534,(R u115 Z2681 115),Z4049⟩,⟨Z622,Z1834,(R (R Z3078 u58 58) u64 64),Z4129⟩,⟨Z1013,Z2214,Z3545,Z1013⟩,⟨(R (R Z1374 u89 89) u123 123),Z2361,Z3876,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1584 u127 127),Z2753,Z4068⟩,⟨(R u71 Z726 71),(R u70 Z1941 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4161 u127 127)⟩,⟨(R u70 Z1100 70),Z2237,Z3618,(R u70 Z1100 70)⟩,⟨Z1407,Z2409,(R Z3937 u127 127),Z1407⟩⟩,⟨⟨Z437,(R u1 Z1647 1),(R Z2802 u114 114),Z4088⟩,⟨Z789,(R u71 Z2004 71),Z3305,Z789⟩,⟨(R u71 Z1156 71),Z2259,Z3739,(R u71 Z1156 71)⟩,⟨(R (R Z1451 u25 25) u61 61),Z2473,(R Z3977 u127 127),(R (R Z1451 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1500,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z4019⟩,⟨Z550,Z1777,Z2907,Z4113⟩,⟨(R u115 Z942 115),(R (R Z2142 u41 41) u58 58),Z3373,(R u115 Z942 115)⟩,⟨(R Z1295 u58 58),Z2333,Z3829,(R Z1295 u58 58)⟩⟩,⟨⟨(R u70 Z279 70),Z1540,(R u84 Z2691 84),Z4053⟩,⟨(R u70 Z664 70),Z1866,(R (R Z3101 u122 122) u123 123),Z4135⟩,⟨(R Z1027 u5 5),(R (R Z2222 u105 105) u123 123),Z3564,(R Z1027 u5 5)⟩,⟨Z1381,Z2369,Z3880,Z1381⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1611 u64 64),(R u50 Z2758 50),Z4074⟩,⟨Z735,(R u70 Z1950 70),(R (R Z3184 u58 58) u64 64),Z4165⟩,⟨(R u7 Z1113 7),Z2241,Z3656,(R u7 Z1113 7)⟩,⟨Z1411,Z2421,Z3949,Z1411⟩⟩,⟨⟨Z457,(R (R Z1687 u105 105) u113 113),Z2821,Z4092⟩,⟨(R u65 Z824 65),Z2019,Z3309,(R u65 Z824 65)⟩,⟨(R Z1184 u20 20),Z2265,Z3760,(R Z1184 u20 20)⟩,⟨(R u125 Z1458 125),Z2483,Z3985,(R u125 Z1458 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1484,(R u50 Z2560 50),Z3993⟩,⟨Z469,(R u50 Z1705 50),(R u115 Z2845 115),Z4099⟩,⟨(R u50 Z863 50),Z2045,Z3318,(R u50 Z863 50)⟩,⟨Z1198,Z2276,Z3778,Z1198⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1522,(R u50 Z2659 50),Z4024⟩,⟨Z576,Z1794,(R u59 (R u57 Z3000 57) 59),Z4120⟩,⟨(R u84 Z998 84),(R Z2165 u105 105),Z3417,(R u84 Z998 84)⟩,⟨(R Z1321 u122 122),Z2342,Z3862,(R Z1321 u122 122)⟩⟩,⟨⟨(R u71 Z310 71),Z1549,Z2710,Z4061⟩,⟨(R u70 Z677 70),(R Z1901 u69 69),(R u125 (R u121 Z3137 121) 125),Z4143⟩,⟨(R u6 Z1060 6),Z2227,Z3589,(R u6 Z1060 6)⟩,⟨Z1391,Z2383,Z3886,Z1391⟩⟩,⟨⟨(R u65 Z405 65),Z1622,(R u50 Z2770 50),Z4079⟩,⟨Z758,(R u71 Z1991 71),(R Z3210 u122 122),Z758⟩,⟨(R u71 Z1144 71),Z2252,Z3710,(R u71 Z1144 71)⟩,⟨Z1417,(R Z2459 u64 64),Z3959,Z1417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1490,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z4009⟩,⟨Z510,Z1730,Z2866,Z4103⟩,⟨(R u84 Z926 84),Z2059,Z3333,(R u84 Z926 84)⟩,⟨(R u84 Z1207 84),(R (R Z2299 u41 41) u61 61),Z3793,(R u84 Z1207 84)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1528,(R u115 Z2678 115),Z4030⟩,⟨Z590,Z1825,(R u59 (R u57 Z3012 57) 59),Z4124⟩,⟨(R u84 Z1002 84),Z2170,Z3517,(R u84 Z1002 84)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2348,Z3873,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1566,(R (R Z2726 u49 49) u61 61),Z4065⟩,⟨(R u71 Z720 71),(R u6 Z1925 6),(R u125 (R u121 Z3150 121) 125),Z4158⟩,⟨(R u70 Z1086 70),Z2234,Z3614,(R u70 Z1086 70)⟩,⟨Z1404,Z2390,Z3921,Z1404⟩⟩,⟨⟨Z425,Z1637,Z2794,Z4085⟩,⟨Z781,(R u71 Z2000 71),Z3302,Z781⟩,⟨(R u71 Z1152 71),Z2256,Z3733,(R u71 Z1152 71)⟩,⟨Z1428,Z2465,Z3973,Z1428⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1494,(R u115 Z2639 115),(R Z4014 u127 127)⟩,⟨Z521,Z1746,Z2901,Z4110⟩,⟨(R u115 (R u84 Z933 84) 115),(R (R Z2138 u41 41) u58 58),Z3341,(R u115 (R u84 Z933 84) 115)⟩,⟨(R (R Z1292 u25 25) u58 58),Z2329,Z3823,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1535,(R u115 (R u84 Z2682 84) 115),Z4050⟩,⟨(R Z627 u69 69),Z1850,Z3096,Z4130⟩,⟨Z1019,(R (R Z2217 u105 105) u123 123),Z3546,Z1019⟩,⟨Z1375,Z2366,Z3877,Z1375⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1587,(R u50 Z2754 50),Z4069⟩,⟨(R u71 Z729 71),(R u70 Z1944 70),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4162⟩,⟨(R u70 Z1102 70),Z2238,Z3619,(R u70 Z1102 70)⟩,⟨Z1408,Z2413,(R Z3938 u127 127),Z1408⟩⟩,⟨⟨Z440,(R (R Z1661 u41 41) u49 49),Z2806,(R Z4089 u127 127)⟩,⟨Z790,Z2011,Z3306,Z790⟩,⟨Z1158,Z2261,Z3756,Z1158⟩,⟨(R Z1452 u61 61),Z2476,(R Z3978 u127 127),(R Z1452 u61 61)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1514,(R (R u115 Z2645 115) u123 123),Z4020⟩,⟨Z551,(R u115 Z1780 115),Z2908,Z4114⟩,⟨(R u84 Z982 84),(R Z2143 u58 58),Z3376,(R u84 Z982 84)⟩,⟨Z1312,Z2335,Z3830,Z1312⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1541,(R u84 Z2693 84),Z4055⟩,⟨(R u70 Z667 70),Z1869,(R (R Z3102 u122 122) u123 123),Z4137⟩,⟨Z1041,Z2223,Z3566,Z1041⟩,⟨Z1382,Z2371,Z3881,Z1382⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1612 u64 64),(R u50 Z2759 50),Z4075⟩,⟨Z745,(R u70 Z1951 70),(R u125 Z3186 125),(R Z4166 u127 127)⟩,⟨(R u7 Z1118 7),Z2242,Z3658,(R u7 Z1118 7)⟩,⟨(R u84 Z1412 84),(R Z2432 u127 127),Z3950,(R u84 Z1412 84)⟩⟩,⟨⟨Z460,Z1693,(R u115 Z2833 115),Z4093⟩,⟨(R u65 Z830 65),Z2022,Z3310,(R u65 Z830 65)⟩,⟨(R Z1186 u20 20),Z2266,Z3762,(R Z1186 u20 20)⟩,⟨(R Z1475 u89 89),Z2484,Z3986,(R Z1475 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1485,(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3995⟩,⟨Z474,(R u50 Z1707 50),(R Z2856 u127 127),Z4100⟩,⟨(R u84 Z873 84),Z2049,Z3319,(R u84 Z873 84)⟩,⟨(R u84 Z1200 84),Z2278,Z3780,(R u84 Z1200 84)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1523,(R u50 Z2661 50),Z4027⟩,⟨Z577,Z1799,(R u59 (R u57 Z3002 57) 59),Z4121⟩,⟨(R u84 Z999 84),(R (R Z2166 u105 105) u122 122),Z3434,(R u84 Z999 84)⟩,⟨Z1354,Z2343,Z3863,Z1354⟩⟩,⟨⟨(R u71 Z311 71),Z1550,(R (R Z2721 u49 49) u61 61),(R Z4062 u127 127)⟩,⟨(R u70 Z679 70),Z1905,(R u125 (R u121 Z3138 121) 125),Z4144⟩,⟨(R u6 Z1067 6),Z2228,Z3591,(R u6 Z1067 6)⟩,⟨Z1394,Z2385,Z3909,Z1394⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1627,(R u50 Z2771 50),Z4080⟩,⟨Z772,(R u71 Z1993 71),(R u59 Z3230 59),Z772⟩,⟨(R u71 Z1146 71),Z2253,Z3712,(R u71 Z1146 71)⟩,⟨(R u84 Z1419 84),(R Z2460 u64 64),Z3961,(R u84 Z1419 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1491,(R (R u50 Z2567 50) u58 58),Z4010⟩,⟨Z513,Z1741,(R Z2880 u64 64),Z4104⟩,⟨(R u115 (R u84 Z928 84) 115),Z2060,Z3335,(R u115 (R u84 Z928 84) 115)⟩,⟨Z1213,(R Z2300 u61 61),Z3801,Z1213⟩⟩,⟨⟨(R Z164 u20 20),Z1531,(R u115 Z2679 115),(R Z4031 u127 127)⟩,⟨Z596,Z1826,(R u59 (R u57 Z3015 57) 59),Z4127⟩,⟨(R u84 Z1003 84),Z2201,Z3519,(R u84 Z1003 84)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2356,Z3874,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1571,(R u125 Z2735 125),Z4066⟩,⟨(R u71 Z721 71),Z1926,(R (R u125 Z3155 125) u127 127),Z4159⟩,⟨(R u70 Z1089 70),Z2235,Z3615,(R u70 Z1089 70)⟩,⟨Z1405,Z2394,Z3933,Z1405⟩⟩,⟨⟨Z433,Z1638,(R Z2800 u114 114),Z4086⟩,⟨Z784,(R u71 Z2002 71),Z3303,Z784⟩,⟨(R u71 Z1153 71),Z2257,Z3735,(R u71 Z1153 71)⟩,⟨Z1436,Z2467,Z3974,Z1436⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1496,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z4016⟩,⟨Z522,Z1747,Z2904,Z4111⟩,⟨(R u115 Z937 115),(R (R Z2140 u41 41) u58 58),Z3352,(R u115 Z937 115)⟩,⟨(R (R Z1293 u25 25) u58 58),Z2330,Z3827,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R u70 Z277 70),Z1538,(R u115 (R u84 Z2683 84) 115),Z4051⟩,⟨(R Z630 u69 69),Z1852,(R (R Z3099 u122 122) u123 123),(R Z4131 u127 127)⟩,⟨Z1022,(R (R Z2219 u105 105) u123 123),Z3550,Z1022⟩,⟨Z1376,Z2367,Z3878,Z1376⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z1609 u64 64),Z2755,Z4072⟩,⟨(R u71 Z730 71),(R u70 Z1947 70),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4163⟩,⟨(R u70 Z1103 70),Z2239,Z3620,(R u70 Z1103 70)⟩,⟨(R u84 Z1409 84),Z2415,Z3943,(R u84 Z1409 84)⟩⟩,⟨⟨Z443,(R u65 Z1670 65),Z2808,Z4090⟩,⟨Z792,Z2013,Z3307,Z792⟩,⟨Z1163,Z2263,Z3758,Z1163⟩,⟨(R (R Z1453 u25 25) u61 61),Z2479,Z3979,(R (R Z1453 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1518,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z4021⟩,⟨Z552,(R u115 Z1784 115),Z2909,Z4115⟩,⟨(R u84 Z985 84),Z2158,Z3378,(R u84 Z985 84)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2336,Z3859,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1543,Z2700,Z4058⟩,⟨(R u70 Z670 70),Z1881,(R Z3103 u123 123),Z4138⟩,⟨Z1043,Z2224,Z3568,Z1043⟩,⟨Z1385,Z2372,Z3882,Z1385⟩⟩,⟨⟨(R u1 Z373 1),(R Z1613 u64 64),(R u50 Z2760 50),(R Z4076 u127 127)⟩,⟨Z749,Z1952,(R u125 Z3187 125),(R Z4167 u127 127)⟩,⟨(R u7 Z1124 7),Z2243,Z3677,(R u7 Z1124 7)⟩,⟨Z1414,Z2435,Z3953,Z1414⟩⟩,⟨⟨Z463,(R u50 Z1696 50),(R u115 Z2838 115),Z4094⟩,⟨(R (R Z840 u89 89) u113 113),Z2023,(R Z3313 u127 127),(R (R Z840 u89 89) u113 113)⟩,⟨Z1193,Z2268,Z3763,Z1193⟩,⟨Z1481,Z2485,Z3987,Z1481⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
