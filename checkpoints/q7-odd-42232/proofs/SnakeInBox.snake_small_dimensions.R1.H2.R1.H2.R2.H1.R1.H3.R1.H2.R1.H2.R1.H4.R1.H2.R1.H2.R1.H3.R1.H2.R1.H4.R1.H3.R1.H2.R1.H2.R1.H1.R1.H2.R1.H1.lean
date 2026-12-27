import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s1825502 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3342667) (lf 548883) (lf 548883)) (lf 129204361715875) (lf 141300197744817) (lf 9224444023324234498218)) (node (node (lf 10256632915856673923090) (lf 3441021) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12282405043) (lf 5167996997) (lf 1728691)) (node (node (lf 2080595991) (lf 126456722931776) (lf 2080595991) (lf 2080595991)) (lf 106115288719513) (lf 5973385241) (lf 1720444884832141374)) (node (lf 99517413531813) (lf 106115557138605) (lf 55531981545509) (lf 3440927))) (node (node (node (lf 1433759) (lf 3440987) (lf 1433759) (lf 1433759)) (lf 15906250925) (lf 5033746499) (lf 9298226494919463764140)) (node (node (lf 119307817394327) (lf 1245208) (lf 119307817394327) (lf 119307817394327)) (lf 101716973740197) (lf 7449747535) (lf 17248755897)) (node (node (lf 35736342749209) (lf 128658162139236) (lf 35736342749209) (lf 35736342749209)) (lf 34638710399003) (lf 8389369941) (lf 1148555359906676926)) (node (lf 56628540203047) (lf 35738356244511) (lf 130307497435301) (lf 3195179))) (node (node (node (lf 12013723795) (lf 3408231) (lf 12013723795) (lf 12013723795)) (lf 12819243183) (lf 1459212463857246274) (lf 131407411994831)) (node (node (lf 3959676955) (lf 138549740404776) (lf 3959676955) (lf 3959676955)) (lf 30239992635415) (lf 1712334) (lf 8255266875)) (node (lf 2617548835) (lf 7010609527555859234970) (lf 1135028616360984732) (lf 3449251)) (node (lf 1384489) (lf 106115691405495) (lf 131407143526567) (lf 3424567))) (node (node (node (lf 117108525670547) (lf 3482023) (lf 117108525670547) (lf 117108525670547)) (lf 11215908654132681343016) (lf 15436669122) (lf 202317119488048)) (node (node (lf 6241624093) (lf 125356540198966) (lf 6241624093) (lf 6241624093)) (lf 35737953558581) (lf 121510599237781) (lf 141304224768237)) (node (lf 12013887651) (lf 35738221977629) (lf 7181492323) (lf 3293455)) (node (lf 8560118009301034107016) (lf 7084410014100092207262) (lf 128108541542568) (lf 3440961)))) (node (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 141300197728433) (lf 9224444022773874507946)) (node (node (lf 100615985488019) (lf 3359103) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 13758980293) (lf 8389566517)) (node (node (lf 10805829787) (lf 1736788) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 14564360344) (lf 141304358985967)) (node (lf 810742502202319010) (lf 139101174472861) (lf 13134550210374361710628) (lf 3277089))) (node (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (lf 8707709976289488486564) (lf 13624713411) (lf 8523735147)) (node (node (lf 119309428007061) (lf 128653061865496) (lf 119309428007061) (lf 119309428007061)) (lf 103916265447573) (lf 12322920481182758551622) (lf 17181638840)) (node (node (lf 2214830105) (lf 138553901154406) (lf 2214830105) (lf 2214830105)) (lf 94905178115550791936065562) (lf 6241820749) (lf 17249050817)) (node (lf 127004935774371) (lf 69823350956087) (lf 1062975421309026468) (lf 3457325))) (node (node (node (lf 1220629) (lf 3539303) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 125908377182403) (lf 140203773452495)) (node (node (lf 102814874558611) (lf 105565196386356) (lf 102814874558611) (lf 102814874558611)) (lf 93696104730989123407757334) (lf 116562394103954) (lf 16980598971)) (node (lf 3422871587) (lf 9224218816401005428890) (lf 6241853521) (lf 3383707)) (node (lf 97318121824421) (lf 106115691372719) (lf 1044962122311188646) (lf 3178809))) (node (node (node (lf 117110136316053) (lf 3391859) (lf 117110136316053) (lf 117110136316053)) (lf 105564995961004) (lf 7181279307) (lf 958515)) (node (node (lf 14832345243) (lf 139650191573046) (lf 14832345243) (lf 14832345243)) (lf 35737953558553) (lf 990910679573217428) (lf 141304224653533)) (node (lf 29139809902627) (lf 68723570810925) (lf 7181459491) (lf 3227925)) (node (lf 32438747488291) (lf 9371810785588483047582) (lf 13355992209000575549482) (lf 3547567)))) (node (node (node (node (lf 1376393) (lf 3359063) (lf 1376393) (lf 1376393)) (lf 4094009381) (lf 9445602264933595545760) (lf 139104127639757)) (node (node (lf 100066162565266) (lf 3473791) (lf 100066162565266) (lf 100066162565266)) (lf 12550824083) (lf 14832771277) (lf 8523800679)) (node (node (lf 10671579287) (lf 2064508) (lf 10671579287) (lf 10671579287)) (lf 12416622761) (lf 190223699640346) (lf 141304358887615)) (node (lf 1026919682631073957) (lf 9298023808194401697964) (lf 128108474425541) (lf 3309861))) (node (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 14161600707) (lf 7449927759)) (node (node (lf 7969822190145161576596) (lf 100066832859176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163571348) (lf 16040714443) (lf 8523849851)) (node (node (lf 106113677910173) (lf 139654889193596) (lf 106113677910173) (lf 106113677910173)) (lf 105016045559963) (lf 8389369885) (lf 3195139)) (node (lf 100617059360931) (lf 34638576148511) (lf 56631493189671) (lf 3375413))) (node (node (node (lf 29139004497941) (lf 3457387) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 125358554316997) (lf 1076488969238724782)) (node (node (lf 102265185853586) (lf 126455917625396) (lf 102265185853586) (lf 102265185853586)) (lf 105015642841255) (lf 12544308438262711230484) (lf 1144052860663447738)) (node (lf 87650737709102135901454371) (lf 35738222026797) (lf 193520221224992) (lf 3244301)) (node (lf 128104984289445) (lf 140200686117023) (lf 7047274597) (lf 3506491))) (node (node (node (lf 954862087250813074) (lf 3539315) (lf 954862087250813074) (lf 954862087250813074)) (lf 3959857203) (lf 12175328513094859710530) (lf 1007667)) (node (node (lf 12684861589) (lf 125356808634426) (lf 12684861589) (lf 12684861589)) (lf 31339638497305) (lf 5973270551) (lf 1153060609606910172)) (node (lf 55528357437477) (lf 106115557187757) (lf 15369789603) (lf 3211543)) (node (lf 10994520702001000833058) (lf 35738222010401) (lf 131407546245323) (lf 3342661)))) (node (node (node (node (lf 1679517) (lf 3490135) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 1597507) (lf 1135037413930598604)) (node (node (lf 31338296188951) (lf 98966247473176) (lf 31338296188951) (lf 31338296188951)) (lf 93091568025198314593337364) (lf 8707854109071898132676) (lf 7986798647)) (node (node (lf 14966579351) (lf 128657088397396) (lf 14966579351) (lf 14966579351)) (lf 12416524441) (lf 761941) (lf 1153061709118554334)) (node (lf 30239724216359) (lf 9298023808193998979228) (lf 125909316706469) (lf 3375401))) (node (node (node (lf 10403094675) (lf 3424613) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 8338874188302428700867) (lf 69826438324327)) (node (node (lf 1269787) (lf 116559507521576) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 8781650092566125297862) (lf 8523833451)) (node (lf 105563922088092) (lf 105015911276715) (lf 138553297895628) (lf 3293443)) (node (lf 819750800968704162) (lf 69823216672815) (lf 108203214782563847118569510) (lf 3506485))) (node (node (node (lf 10182981046451145187346) (lf 3375473) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 35737416605737) (lf 6912860231) (lf 7047094321)) (node (node (lf 2214830101) (lf 102266795671606) (lf 2214830101) (lf 2214830101)) (lf 828762948696850582) (lf 121510330785989) (lf 14020088513050675216444)) (node (lf 15235063971) (lf 68723570860085) (lf 6913040483) (lf 3162383)) (node (lf 8560118009301034123428) (lf 140200551866543) (lf 15638257893) (lf 3277119))) (node (node (node (lf 3691192343) (lf 3219847) (lf 3691192343) (lf 3691192343)) (lf 3691405347) (lf 113263389532354) (lf 2056403)) (node (node (lf 1302559) (lf 139650460008506) (lf 1302559) (lf 1302559)) (lf 101717107974313) (lf 1540295949652901910) (lf 1153060608667254972)) (node (lf 99517145063587) (lf 103916399665309) (lf 15772442819) (lf 3162395)) (node (lf 102815948431523) (lf 11806208974138999439392) (lf 131407411962027) (lf 3162443))))) (node (node (node (node (node (lf 141841429446674) (lf 3440975) (lf 141841429446674) (lf 141841429446674)) (lf 129205167055019) (lf 141300197744801) (lf 8781713157805590528170)) (node (node (lf 87421443301523) (lf 3473789) (lf 87421443301523) (lf 87421443301523)) (lf 12550840499) (lf 5436448837) (lf 137454121795762)) (node (node (lf 4228112411) (lf 128655746220096) (lf 4228112411) (lf 4228112411)) (lf 12953526455) (lf 729113) (lf 1720444884832075838)) (node (lf 125905692598437) (lf 106115557138589) (lf 57731139018789) (lf 3522847))) (node (node (node (lf 1695903) (lf 3490139) (lf 1695903) (lf 1695903)) (lf 12684992677) (lf 6644359235) (lf 1135037413527748780)) (node (node (lf 119307280507017) (lf 116558433779736) (lf 119307280507017) (lf 119307280507017)) (lf 101716973740181) (lf 5302214727) (lf 15638143161)) (node (node (lf 2214846489) (lf 138553766936676) (lf 2214846489) (lf 2214846489)) (lf 34638576115739) (lf 6241820701) (lf 17249067261)) (node (lf 10847144907794660253730) (lf 69823350956091) (lf 1062977070778040516) (lf 3244331))) (node (node (node (lf 14161207443) (lf 3424615) (lf 14161207443) (lf 14161207443)) (lf 16040468655) (lf 1459221259950268482) (lf 131407411994799)) (node (node (lf 3959644179) (lf 139649252048936) (lf 3959644179) (lf 3959644179)) (lf 93696104730989123407855654) (lf 1712332) (lf 1007675)) (node (lf 2885984291) (lf 9224227824150620029098) (lf 17047478478) (lf 3482023)) (node (lf 26940786663461) (lf 106115691405487) (lf 131407143297191) (lf 3473719))) (node (node (node (lf 117110136283283) (lf 3506545) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783081) (lf 15436726471) (lf 974965)) (node (node (lf 10805813403) (lf 126456051843126) (lf 10805813403) (lf 10805813403)) (lf 31339772813353) (lf 119311307415701) (lf 141304224768221)) (node (lf 15235113123) (lf 68723839311925) (lf 6913024067) (lf 3326223)) (node (lf 1400875) (lf 9371810785588751548590) (lf 1925227) (lf 3473729)))) (node (node (node (node (lf 13020446866) (lf 3473749) (lf 13020446866) (lf 13020446866)) (lf 1417261) (lf 141300197728417) (lf 139104127639781)) (node (node (lf 86871620378770) (lf 3383707) (lf 86871620378770) (lf 86871620378770)) (lf 12282388643) (lf 14832738507) (lf 7852564565)) (node (node (lf 10805829783) (lf 1867876) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 6241738779) (lf 141304358985951)) (node (lf 1026915284316102818) (lf 139100905971885) (lf 107598678058756990325784612) (lf 3457315))) (node (node (node (lf 1543675923) (lf 3440993) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 14161584323) (lf 7449960527)) (node (node (lf 119307817394313) (lf 138548666662936) (lf 119307817394313) (lf 119307817394313)) (lf 101716973625493) (lf 14027448519) (lf 15571026104)) (node (node (lf 4362346525) (lf 139653412798566) (lf 4362346525) (lf 4362346525)) (lf 94905178124557991190806554) (lf 8389369941) (lf 141304291885248)) (node (lf 100617059377319) (lf 69823350956079) (lf 1062977070777794724) (lf 3440943))) (node (node (node (lf 29138736029715) (lf 3359083) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 125908377247941) (lf 140203773452463)) (node (node (lf 102815008776339) (lf 1474612) (lf 102815008776339) (lf 102815008776339)) (lf 101717107957927) (lf 1744981) (lf 17114816747)) (node (lf 6644097059) (lf 9224227823600260169882) (lf 6241853473) (lf 3227913)) (node (lf 92919941079177) (lf 106115691372703) (lf 1071984270166769830) (lf 3359035))) (node (node (node (lf 117110136348821) (lf 3424627) (lf 117110136348821) (lf 117110136348821)) (lf 105564995961000) (lf 5302214723) (lf 1007735)) (node (node (lf 10805813397) (lf 105565599039546) (lf 10805813397) (lf 10805813397)) (lf 31339772715033) (lf 972894631594852500) (lf 141304224653501)) (node (lf 55528088969251) (lf 68723570810909) (lf 15504023779) (lf 3277077)) (node (lf 58827026554915) (lf 9371806279240076607646) (lf 13355938164155175485482) (lf 3178821)))) (node (node (node (node (lf 368669) (lf 3408215) (lf 368669) (lf 368669)) (lf 11068316686594672508964) (lf 9445602264933595480224) (lf 139104127639725)) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 14832738501) (lf 1040503)) (node (node (lf 12819095707) (lf 2080894) (lf 12819095707) (lf 12819095707)) (lf 12416622745) (lf 1558312547454107674) (lf 141304358756543)) (node (lf 1368103) (lf 9298023808194401697948) (lf 128108474425509) (lf 3211559))) (node (node (node (lf 3422773267) (lf 3539297) (lf 3422773267) (lf 3422773267)) (lf 7449468971) (lf 15235342531) (lf 7449927727)) (node (node (lf 7969822186296669536392) (lf 102265856147496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828761849185206420) (lf 14966972615) (lf 8389615723)) (node (lf 106113677910169) (lf 103916399648939) (lf 68725718556749) (lf 3219847)) (node (lf 127005338427555) (lf 69823216705591) (lf 108203214782563847118798918) (lf 3391797))) (node (node (node (lf 46732801155093) (lf 3506539) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622121) (lf 1630279) (lf 1144045712696787118)) (node (node (lf 1286173) (lf 128654940913716) (lf 1286173) (lf 1286173)) (lf 105015642742935) (lf 12544308438262509764628) (lf 2072701)) (node (lf 11208532131) (lf 35738222026781) (lf 193520221159456) (lf 3260685)) (node (lf 128104447385737) (lf 105015911309487) (lf 57731273498665) (lf 3522875))) (node (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (lf 3557187619) (lf 129206509478091) (lf 811059)) (node (node (lf 14832345237) (lf 126456320278586) (lf 14832345237) (lf 14832345237)) (lf 35737953443865) (lf 188024407916614) (lf 1153060609606910140)) (node (lf 55528894308389) (lf 106115557187741) (lf 15772475619) (lf 3277079)) (node (lf 10994736874783114616866) (lf 11806208975238779568176) (lf 131407546245291) (lf 3162439)))) (node (node (node (node (lf 1679533) (lf 3539287) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 4765294659) (lf 1135037413930598572)) (node (node (lf 48930482233365) (lf 100065759117336) (lf 48930482233365) (lf 48930482233365)) (lf 93091568007182266614972436) (lf 1695823) (lf 974903)) (node (node (lf 14966841503) (lf 138552693194836) (lf 14966841503) (lf 14966841503)) (lf 7084382990303170461848) (lf 761933) (lf 1153061709118554302)) (node (lf 56628540153895) (lf 1564735) (lf 130307766132933) (lf 3408169))) (node (node (node (lf 12013707411) (lf 3457381) (lf 12013707411) (lf 12013707411)) (lf 91277957943850287122169894) (lf 1613893) (lf 61030076833839)) (node (node (lf 1946378259) (lf 125355600674856) (lf 1946378259) (lf 1946378259)) (lf 31339772796967) (lf 1712209) (lf 1040507)) (node (lf 105563922088088) (lf 105015911276699) (lf 121510263619740) (lf 3326211)) (node (lf 1035923583082487970) (lf 69823216672799) (lf 128108608643239) (lf 3522869))) (node (node (node (lf 99516071190675) (lf 3408241) (lf 99516071190675) (lf 99516071190675)) (lf 3288703017) (lf 1468229558850871362) (lf 202317522337872)) (node (node (lf 4093911069) (lf 105565330604086) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 121510330785941) (lf 1711436586065559612)) (node (lf 11476983971) (lf 68723570860077) (lf 7181475939) (lf 3211535)) (node (lf 8560081976655523119240) (lf 140200551866527) (lf 128108608659625) (lf 3350935))) (node (node (node (lf 2080563219) (lf 3375485) (lf 2080563219) (lf 2080563219)) (lf 3691405331) (lf 128656552321218) (lf 2056371)) (node (node (lf 2214846491) (lf 1572928) (lf 2214846491) (lf 2214846491)) (lf 101717107974297) (lf 1540295949652901910) (lf 2089087)) (node (lf 125905424130211) (lf 139100906021045) (lf 15772442787) (lf 3244315)) (node (lf 129204227498147) (lf 141300197744829) (lf 131407411765419) (lf 3195211))))) (node (node (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (lf 129205167022243) (lf 106115557171361) (lf 9224444023324234301610)) (node (node (lf 100615582834835) (lf 3506557) (lf 100615582834835) (lf 100615582834835)) (lf 12148170915) (lf 6241787981) (lf 8389566565)) (node (node (lf 4228112407) (lf 138551351017536) (lf 4228112407) (lf 4228112407)) (lf 12416639145) (lf 5973385241) (lf 1720444884563640382)) (node (lf 125906229469349) (lf 139101174472885) (lf 13134604255219359170628) (lf 3178785))) (node (node (node (lf 1695919) (lf 3318163) (lf 1695919) (lf 1695919)) (lf 15906218149) (lf 6644392003) (lf 1957999)) (node (node (lf 119307817394325) (lf 125354526933016) (lf 119307817394325) (lf 119307817394325)) (lf 103915996995733) (lf 7449731147) (lf 17181769944)) (node (node (lf 4362346527) (lf 139653278580836) (lf 4362346527) (lf 4362346527)) (lf 94905178124558541550665770) (lf 8389369933) (lf 141304359002305)) (node (lf 96218610196643) (lf 35738356211759) (lf 1062977070778040484) (lf 3309867))) (node (node (node (lf 14161240211) (lf 3457383) (lf 14161240211) (lf 14161240211)) (lf 11745452199) (lf 117111747289283) (lf 140203773485263)) (node (node (lf 10404224882845128286226) (lf 100067638165556) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 93696104730989123407855638) (lf 14295916739) (lf 17114833147)) (node (lf 6644080675) (lf 9224227824150620029082) (lf 14966964382) (lf 3514795)) (node (lf 89464347826477860678582308) (lf 106115691405471) (lf 1071984270166999238) (lf 3506487))) (node (node (node (lf 99516339658901) (lf 3539313) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 1663051) (lf 1007733)) (node (node (lf 10537361557) (lf 128655075131446) (lf 10537361557) (lf 10537361557)) (lf 31339772813337) (lf 121510330671253) (lf 141304224768189)) (node (lf 8338730055520019054755) (lf 68723839311917) (lf 6913024035) (lf 3490067)) (node (lf 32438747504683) (lf 9371810785588751548574) (lf 61030076801099) (lf 3506497)))) (node (node (node (node (lf 17716936713) (lf 3490133) (lf 17716936713) (lf 17716936713)) (lf 3288703019) (lf 7121298999747529801888) (lf 130307900350669)) (node (node (lf 100065759912082) (lf 3408255) (lf 100065759912082) (lf 100065759912082)) (lf 12282388627) (lf 15906480331) (lf 7852564533)) (node (node (lf 12819112095) (lf 1884262) (lf 12819112095) (lf 12819112095)) (lf 12953526453) (lf 190223699640394) (lf 141304358985919)) (node (lf 1026919682362613922) (lf 139100905971869) (lf 13134604255219358924836) (lf 3522851))) (node (node (node (lf 1812111379) (lf 3473761) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 15235326147) (lf 7449960495)) (node (node (lf 6789122479188201341064) (lf 139648178307096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 13893198023) (lf 140753059381432)) (node (node (lf 4362346521) (lf 138554169589866) (lf 4362346521) (lf 4362346521)) (lf 105016045559987) (lf 6241820701) (lf 3162371)) (node (lf 127005338443943) (lf 69823350956063) (lf 1892455) (lf 3457327))) (node (node (node (lf 46730922074131) (lf 3391851) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 116561924366530) (lf 1144045712696983758)) (node (node (lf 86871888846994) (lf 116560312827956) (lf 86871888846994) (lf 86871888846994)) (lf 105015777091751) (lf 51132995510293) (lf 17114816699)) (node (lf 3422904355) (lf 1548349) (lf 6241787937) (lf 3178765)) (node (lf 128104447402149) (lf 140200686117047) (lf 1071983720075411622) (lf 3391803))) (node (node (node (lf 810733705035423890) (lf 3473779) (lf 810733705035423890) (lf 810733705035423890)) (lf 1466419) (lf 7181295691) (lf 974947)) (node (node (lf 12684894365) (lf 1523770) (lf 12684894365) (lf 12684894365)) (lf 35737953542185) (lf 990909030104334484) (lf 141304224522429)) (node (lf 55528894275619) (lf 95509714830349899516968988) (lf 15772459235) (lf 3326229)) (node (lf 58827831894059) (lf 1581121) (lf 13355992209000575352874) (lf 3195205)))) (node (node (node (node (lf 147339658756124) (lf 3424599) (lf 147339658756124) (lf 147339658756124)) (lf 11879686315) (lf 9445602264933327044768) (lf 139104127590605)) (node (node (lf 18143619768341) (lf 3539327) (lf 18143619768341) (lf 18143619768341)) (lf 93089501971846011145191444) (lf 15906480325) (lf 8523800631)) (node (node (lf 14966579355) (lf 125358553464916) (lf 14966579355) (lf 14966579355)) (lf 12953526441) (lf 190223699492890) (lf 140204578693311)) (node (lf 25841275035683) (lf 9298023808194401632412) (lf 130307497681093) (lf 3227943))) (node (node (node (lf 10109040946669330530323) (lf 3375461) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 4228243495) (lf 14161633475) (lf 8523735119)) (node (node (lf 7969822190145161576584) (lf 105564391079976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846776247694688404) (lf 16040714439) (lf 1024123)) (node (lf 106113677893785) (lf 103916399583387) (lf 139103053717709) (lf 3227907)) (node (lf 127005875298467) (lf 69823216705583) (lf 108203214782563847118798886) (lf 3424565))) (node (node (node (lf 46732801187861) (lf 3539307) (lf 46732801187861) (lf 46732801187861)) (lf 3288719401) (lf 5302181955) (lf 1144045712428351662)) (node (node (lf 2214830107) (lf 138550545711156) (lf 2214830107) (lf 2214830107)) (lf 855785096552530086) (lf 119311307530437) (lf 1711436586065756252)) (node (lf 11476967587) (lf 68723839311931) (lf 193519952724000) (lf 3293453)) (node (lf 128104984289417) (lf 105015911309471) (lf 7047274537) (lf 3309885))) (node (node (node (lf 1677910035) (lf 3449251) (lf 1677910035) (lf 1677910035)) (lf 3557187603) (lf 129206375243971) (lf 13651140118578578866226)) (node (node (lf 14832607389) (lf 128655343566906) (lf 14832607389) (lf 14832607389)) (lf 11511056563710617518104) (lf 188022394503190) (lf 1153060609606779068)) (node (lf 55528894341157) (lf 139101174472891) (lf 15504007363) (lf 3424537)) (node (lf 10994736881380318609451) (lf 11806208975238779568160) (lf 130307900334251) (lf 3227975)))) (node (node (node (node (lf 13691617436) (lf 3359067) (lf 13691617436) (lf 13691617436)) (lf 11879686309) (lf 5033730115) (lf 1067481769849749676)) (node (node (lf 84628054252200188107210772) (lf 102264782405656) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93091568025196665124454420) (lf 5436465227) (lf 17248887001)) (node (node (lf 8191210140627843104918) (lf 139652204838996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 1024093) (lf 1153061709118423230)) (node (lf 56628003266595) (lf 35738356244535) (lf 130307766132901) (lf 3522857))) (node (node (node (lf 14161191059) (lf 3539301) (lf 14161191059) (lf 14161191059)) (lf 11879702699) (lf 55531042021443) (lf 69826438291503)) (node (node (lf 3959660571) (lf 126455112319016) (lf 3959660571) (lf 3959660571)) (lf 31339772698647) (lf 663631) (lf 8523833403)) (node (lf 105563922071704) (lf 105015911211163) (lf 138553297895580) (lf 3350935)) (node (lf 1035927981531660455) (lf 96111964126363120197550110) (lf 131407277777063) (lf 3359031))) (node (node (node (lf 117108257235091) (lf 3441009) (lf 117108257235091) (lf 117108257235091)) (lf 4362477613) (lf 127007486173379) (lf 202317522337840)) (node (node (lf 4093878293) (lf 1490998) (lf 4093878293) (lf 4093878293)) (lf 855784546461073558) (lf 117112149942421) (lf 14020088513050675216444)) (node (lf 12013854883) (lf 68723570860061) (lf 6778806339) (lf 3244303)) (node (lf 8560118005452542083208) (lf 140200551833775) (lf 15638257833) (lf 3375425))) (node (node (node (lf 3691175955) (lf 3391869) (lf 3691175955) (lf 3691175955)) (lf 3959840803) (lf 1679437) (lf 1859795)) (node (node (lf 2214846487) (lf 116561118134336) (lf 2214846487) (lf 2214846487)) (lf 12416639157) (lf 1777753) (lf 1720444884832141422)) (node (lf 125905692565667) (lf 139100906021037) (lf 8634112179769926238370) (lf 3277083)) (node (lf 129205167038635) (lf 106115691389089) (lf 129207851638955) (lf 3244363))))) (node (node (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (lf 837765199746654370) (lf 141300197728441) (lf 9224435015574619766954)) (node (node (lf 100615985504407) (lf 3539325) (lf 100615985504407) (lf 100615985504407)) (lf 12148170899) (lf 6241755205) (lf 8389566549)) (node (node (lf 10551816850933027127318) (lf 139650862661696) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 12416639129) (lf 14564368537) (lf 14093884496544902529086)) (node (lf 125906229502117) (lf 139101174472877) (lf 13134604255219359170596) (lf 3211553))) (node (node (node (lf 13825851550) (lf 3375457) (lf 13825851550) (lf 13825851550)) (lf 15906349229) (lf 13356277955) (lf 7449960551)) (node (node (lf 119307280490633) (lf 126454038577176) (lf 119307280490633) (lf 119307280490633)) (lf 99517816152213) (lf 7449731143) (lf 17181769912)) (node (node (lf 35736342732825) (lf 128658296356966) (lf 35736342732825) (lf 35736342732825)) (lf 94905178124558541550665754) (lf 8389369885) (lf 17249067201)) (node (lf 100616656707747) (lf 35738356211743) (lf 1044961022799544484) (lf 3440941))) (node (node (node (lf 7748434236364146507923) (lf 3506535) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 125907840311491) (lf 140203773485231)) (node (node (lf 102815008792731) (lf 102266661453876) (lf 102815008792731) (lf 102815008792731)) (lf 93696104703966975552176150) (lf 14295916691) (lf 16980599019)) (node (lf 2886000675) (lf 9224227824150619963546) (lf 17047478430) (lf 3547567)) (node (lf 89464347826477860678582280) (lf 140200686117051) (lf 1071984270166999206) (lf 3522871))) (node (node (node (lf 117108525703317) (lf 3359091) (lf 117108525703317) (lf 117108525703317)) (lf 97318457409704) (lf 5302231115) (lf 958563)) (node (node (lf 12684861595) (lf 138550679928886) (lf 12684861595) (lf 12684861595)) (lf 35737953558569) (lf 990910679573217476) (lf 139105067180253)) (node (lf 1351717) (lf 68723839311901) (lf 7181459523) (lf 3178773)) (node (lf 58827831877675) (lf 9371810785588751483038) (lf 13355992209000575549514) (lf 3522881)))) (node (node (node (node (lf 1245321) (lf 3539285) (lf 1245321) (lf 1245321)) (lf 3288703013) (lf 9445602264933595545776) (lf 130307900350637)) (node (node (lf 100066162573463) (lf 3441023) (lf 100066162573463) (lf 100066162573463)) (lf 12550824099) (lf 14027432133) (lf 7852433461)) (node (node (lf 14966595743) (lf 1917034) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 190221686226970) (lf 141304358887647)) (node (lf 1026919682631049378) (lf 7084401006900703232156) (lf 130307766132963) (lf 3227941))) (node (node (node (lf 3422724115) (lf 3490145) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 13624729795) (lf 8523735143)) (node (node (lf 7969714099905612644488) (lf 98967321215016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163571364) (lf 14966972619) (lf 2056315)) (node (node (lf 10625612834976808796184) (lf 139653681234026) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 105016045559979) (lf 8389369933) (lf 3187075)) (node (lf 127005875314855) (lf 34638576148527) (lf 61029808365607) (lf 3211569))) (node (node (node (lf 46732801122323) (lf 3441003) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 125358017388738) (lf 1144045712696983726)) (node (node (lf 102265051635858) (lf 125356405981236) (lf 102265051635858) (lf 102265051635858)) (lf 101717107859607) (lf 12544308438262711230532) (lf 16846250171)) (node (lf 6644129827) (lf 35738222026805) (lf 193520221225040) (lf 3195149)) (node (lf 128104984289447) (lf 140200686117039) (lf 1908841) (lf 3440955))) (node (node (node (lf 954848893111279762) (lf 3506547) (lf 954848893111279762) (lf 954848893111279762)) (lf 3691421747) (lf 7181262915) (lf 1007715)) (node (node (lf 14832378013) (lf 116560715481146) (lf 14832378013) (lf 14832378013)) (lf 35737953542169) (lf 990910679573102740) (lf 139104127525053)) (node (lf 29140078370853) (lf 106115557187765) (lf 15369789635) (lf 3162391)) (node (lf 58827831861283) (lf 35738356260897) (lf 109412288176132714901618730) (lf 3227973)))) (node (node (node (node (lf 1417373) (lf 3473751) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 9445602263833815416992) (lf 139104127590573)) (node (node (lf 18143619768329) (lf 92369177608216) (lf 18143619768329) (lf 18143619768329)) (lf 93091568025198314593337380) (lf 15906611405) (lf 974951)) (node (node (lf 12819095703) (lf 126458065109076) (lf 12819095703) (lf 12819095703)) (lf 12953526425) (lf 1810525) (lf 140203773386943)) (node (lf 56627600613411) (lf 9298010295745849426076) (lf 130307497681061) (lf 3309863))) (node (node (node (lf 10134659219) (lf 3391845) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 15235375299) (lf 8523735087)) (node (node (lf 7969822190145161560200) (lf 1376296) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163456660) (lf 16040845519) (lf 8389615675)) (node (lf 88521290514584) (lf 138001394393259) (lf 139103053717661) (lf 3260675)) (node (lf 127005875364007) (lf 69823216705567) (lf 108203214755541699262988326) (lf 3473717))) (node (node (node (lf 10182836931263069331474) (lf 3285391) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 4362477615) (lf 6912794691) (lf 7449944145)) (node (node (lf 1946378261) (lf 139650057355316) (lf 1946378261) (lf 1946378261)) (lf 855785096552530070) (lf 119311307530389) (lf 1711436586065756220)) (node (lf 12013838499) (lf 33539064504365) (lf 1859683) (lf 3326221)) (node (lf 6789194545579406164104) (lf 140200551866551) (lf 7047258153) (lf 3244351))) (node (node (node (lf 2080579607) (lf 3187075) (lf 2080579607) (lf 2080579607)) (lf 3959873587) (lf 129206509461699) (lf 2056419)) (node (node (lf 8117414157133615939732) (lf 138550948364346) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719541) (lf 188024407916566) (lf 1139548160517701820)) (node (lf 10773132750418941878306) (lf 103916399665325) (lf 15504007331) (lf 3522841)) (node (lf 102816082665643) (lf 11806208975238511067168) (lf 130307900137643) (lf 3342663)))) (node (node (node (node (lf 148439304618014) (lf 3391835) (lf 148439304618014) (lf 148439304618014)) (lf 12685025453) (lf 6644342851) (lf 1135037413930401964)) (node (node (lf 119307280507029) (lf 105563317338136) (lf 119307280507029) (lf 119307280507029)) (lf 93091568025198314593222676) (lf 5436465223) (lf 17248886969)) (node (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (lf 34638710399019) (lf 761885) (lf 1153061708313116862)) (node (lf 56628540137507) (lf 35738356244527) (lf 128108474179749) (lf 3162411))) (node (node (node (lf 10403111059) (lf 3359079) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 55531042086981) (lf 140203773485287)) (node (node (lf 2080595987) (lf 128654135607336) (lf 2080595987) (lf 2080595987)) (lf 34638307680295) (lf 663629) (lf 1007723)) (node (lf 1335331) (lf 102816351084699) (lf 138553297830044) (lf 3416479)) (node (lf 1035927981531652258) (lf 96114251527134608856825886) (lf 128108608413863) (lf 3408183))) (node (node (node (lf 99516339626131) (lf 3457393) (lf 99516339626131) (lf 99516339626131)) (lf 4362477609) (lf 13826056386) (lf 1657385142991847472)) (node (node (lf 6241361941) (lf 116560447045686) (lf 6241361941) (lf 6241361941)) (lf 1515577) (lf 121510599237829) (lf 1711436585662906428)) (node (lf 15235080355) (lf 35738221977645) (lf 6778806307) (lf 3260687)) (node (lf 8560118009301034123400) (lf 140200551833759) (lf 15638241449) (lf 3408193))) (node (node (node (lf 3691241495) (lf 3416479) (lf 3691241495) (lf 3691241495)) (lf 3959840787) (lf 5436448843) (lf 1859763)) (node (node (lf 4228128799) (lf 125357211287616) (lf 4228128799) (lf 4228128799)) (lf 106115288719529) (lf 729173) (lf 14093884496544902529086)) (node (lf 125906229436579) (lf 139100906021021) (lf 1876069) (lf 3408159)) (node (lf 102816082649251) (lf 141300197744825) (lf 9224444023324234498250) (lf 3260747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13aa499c1790565 0x6bc2e449358892 0x10b421485fe926f 0x24ee3a088809273) (w 0x1d6a49ec75b003d 0x24fe00f873110f2 0x1bfa4a0c3630dad 0x24da4a1c6950766)) (q (w 0xdbc1a249458cfe 0x184400e49478506 0x222c3de49498c26 0x1cb443b874c9297) (w 0x253e001894d802a 0x16d2396c72d0005 0x1ccc3a749518c4e 0x1d3e3ad8733802a))) (q (q (w 0x1824113848d0039 0xa44005475b8c02 0x25224aac28f12a7 0x5d44a6495786fe) (w 0x177c0c4494d8006 0x20124acc5a90b46 0x15cc341495b8e92 0x257e4ad881092bb)) (q (w 0xb124b0c19b0585 0x1d0c41d496380f2 0x259607a83448e87 0xa4b3c04909a1) (w 0x67c0d0893f927e 0x2116430884492d3 0x1f44b4496b8f86 0x15c4341496d80fe)))) (q (q (q (w 0x25c624686f092df 0x71441f888b0f31 0x66c0b985b512e7 0x1744337866b04be) (w 0x1a244a0497585c2 0x25e6127802692ef 0x21ec425c88b1095 0x25f62ad85e692f7)) (q (w 0x25fe0d485dd0b91 0x18224c0c55b0bd1 0x12d44bc4983840a 0x169424a844c92f3) (w 0x21dc3f549858b4e 0x8b40f849878ff2 0x25c62458970845b 0x14fc24584970c0d))) (q (q (w 0x15642c3498981ea 0x2636249801c9317 0xa5a4c7c88b107d 0xb624c8c27106b2) (w 0x13ca4c9c28105fa 0x265e34b899588b2 0x1d743fac8730fe9 0x205443a888e9333)) (q (w 0x182c36386f29337 0x267e2ec86a4933b 0x1bc24d0c3030d51 0x1d243e549a38e4a) (w 0xa54334829e8f97 0xa7e18186a6852b 0x21cc3ca49a58e52 0x269e28e86d88f2b))))) (q (q (q (q (w 0x1eda4d4c88b1111 0xc4435549ab8e86 0x26be43f8806935b 0x202a3dcc8310f71) (w 0x1aa241dc83b10c2 0x1d1440649b18e52 0xe1e1c3801c8e8b 0xb5a3ddc7470f75)) (q (w 0x21024d9c28105ee 0xf1c4a3473f8e7e 0xc3435349b58d9a 0x26e64d487b0936f) (w 0x8224ddc87f10f9 0xc5435349bd82aa 0x724e0c5dd137f 0x222c43349c38c2e))) (q (q (w 0x1b624e2c6750f62 0xbf416b49c786aa 0x112c00e49c98502 0x273614482d69397) (w 0x10424e7c37b0689 0x1bf24e8c38505ee 0x1b5a4e9c4f3094e 0x1d063da87411102)) (q (w 0x27563a488890e01 0x1b341a249d78f62 0x1de643b877893b3 0x1ef44edc88b0fb9) (w 0x20de43f883693bb 0x1aa23d9c87f0f65 0x128437e49df861a 0x278e3d987de93c3)))) (q (q (q (w 0x15424f2c2fd0d51 0x256c44449e78a3a 0x27a6125802692b7 0x1c624f5c9a9104d) (w 0x1a4c38049ed8c92 0xa241eb89d893df 0x27c60d785c693b3 0x27ba4e6c3c11399)) (q (w 0x16323a4c7491112 0x16ca2c4c5890cce 0x27ce317858d8ab2 0x1ed24fac93b1011) (w 0xf344d9493b9276 0x27e64d4883493ef 0x1bd23cec7470f39 0xbf435549fb870a))) (q (q (w 0x201c43f882893fb 0x27fe1cd89c8900f 0x27ba500c67f0c01 0x1cf43b14a038736) (w 0xdbc157473d803e 0x21dc3c247638506 0x15b43414a058ede 0x1d7c42b87d8940f)) (q (w 0x1aa21dec01f077a 0x222c40847d98626 0x282e43a88149413 0x27bc506c99b09e5) (w 0x1a541d48700941f 0x284e44588349423 0x28562d186e909cd 0x1b5450bc9a910f5)))))) (q (q (q (q (q (w 0x286e0c982d89433 0x7250ec3130d4d 0xecc4f74a1f8446 0x288e13281e09443) (w 0xac2512c6bb1421 0x1b1438e4a27870a 0x174c45b4a29879a 0x1bd2516c90d1457)) (q (w 0x15ac2d34a2f8712 0x22dc2eb890a9463 0x28d6249844c9467 0x1c6438e83d112f1) (w 0x28e64b88478946f 0xe1a51dc2ff05a9 0x6bc0ef43878712 0xe4251fc2ff147b))) (q (q (w 0x1fe21c8c393002e 0xe8c381439390ee 0x11bc234894e8ff3 0x143405e80c31483) (w 0x290e0f381ef0a22 0x1342396c72f0e59 0x1d3400a472f80a6 0x29161a783f48e9b)) (q (w 0x291e09283a707ed 0x7a524c26f0589 0x21e4398474f8e9e 0x292e2ad85848e63) (w 0x29362ad843f0b09 0xb12527c43b09d9 0x18e42da4a51873a 0xbf414082ae94a7)))) (q (q (q (w 0x295e13b82c494ab 0x1c6a52cc1c30cb9 0x1acc36b4a5b8d9a 0x1d1c3f34a5d8d0a) (w 0x1f9e1d187008e8f 0x1b5252fc1b50b99 0xc443534a618a3a 0x299618282d894c7)) (q (w 0x1ec2533c6290df9 0xc1451e4a699412 0x29b612f865c94d7 0x13da534ca690531) (w 0x1140664a6f80f2 0x29ce347872e94e3 0xa52537c69b14dd 0x21fc4344a7582e6))) (q (q (w 0x20c43e24a779026 0x15cc2ff4a799032 0x224c3a284ce94f7 0x210e43a884294fb) (w 0x21d43e04a7f911e 0xb0c540c88f0f83 0x2a161d48a111507 0x19d42da873f10d1)) (q (w 0x66c2da473f8336 0x2a26029829a950f 0x1414545c12d0aa1 0x26664cc801e951b) (w 0xd2a533c6b914cd 0x284c3de4a8f8bf2 0x1a340b9898a8f7b 0x2a4603182b49427))))) (q (q (q (q (w 0xe6c32e86250e35 0x2a5605c85109527 0x16ca54bc26f052d 0x20a254cc6270ac2) (w 0x154436c8a9b9376 0x2a7e50b86fc953b 0x2da550ca170db1 0xa0c1a24aa380d2)) (q (w 0x2a9e4458858954b 0x263c43d48899112 0x2aae31786fc9553 0x271a556ca09104d) (w 0xd6436c49c78d6e 0x2ab42a84aaf8d6e 0x1b52558c12d14de 0x25ec2f44ab38d6a))) (q (q (w 0x2ad635986d492f7 0x28a2417c831105d 0x27ac2a84a298e4a 0x1d763ae801e956f) (w 0x2ae6162896d0585 0x132255dc55b0b0d 0xb12264c0050012 0xba453783a914f2)) (q (w 0x283437e4abd80f2 0x2b061d186fe957f 0x1ee640687b90531 0x15ac0c285db0b4d) (w 0x2b0e55684f2901b 0x217a562c2830d05 0x1b1438c4ac790c2 0xd8c34486d89593)))) (q (q (q (w 0x2b362ec85c69597 0x15b4567c6cf0d05 0x2b4e1cd82d495a3 0x1bf256ac6250bfd) (w 0x290c2f44ad794fe 0x2b6e56387e295b3 0x205a56ec37b07c1 0x13cc2d98adf908a)) (q (w 0x2b8e140868295c3 0x1ae437f4ae58ad6 0x1f1e3f487c695cf 0xb12574c0630561) (w 0x2b2c17088810f82 0x1c9c3544aeb84de 0x1dd643a877495db 0x2a2a41cc8751071))) (q (q (w 0x18fc38c4a8b8a06 0x202643a880895df 0x2bc636a89f5099d 0x1982579c5d10b09) (w 0x1ac436a4af584be 0x2be635886fc95ef 0x2b2257dc26f12c5 0x2b7c2794afd8e46)) (q (w 0x2b8634b8ae095bf 0x162e267883b0b15 0x1dca41dc271052d 0x7c040875f10ae) (w 0x19d453b84f295ff 0x2c064d5829694ef 0x249a3acc8770eb1 0x284a581c5590ab6))))))) (q (q (q (q (q (q (w 0x2452580c1731602 0x2362582c68f0d1a 0x19d2583c27104de 0xe74161486990d2) (w 0x2c2e1738b0984ee 0xb5a56ec38515b9 0x1ba586c3cb010e 0x2c3e15982af01e2)) (q (w 0xe3a588c4ff099d 0xb52589c0190036 0x13ca203c40707f6 0x7258ac555093e) (w 0x82258bc5370a6a 0xf545384b198492 0xa2434183430692 0x1b6406d855094e3))) (q (q (w 0x2c6e440882b0a62 0xfd4408c9db1021 0x276e174812d14de 0xf8e1f2802107c5) (w 0x18721f2c5170aa1 0xb7258ec019002e 0x1a4c4954b1f836a 0x1a6c34988e89643)) (q (w 0x2c961d188da9647 0x2c9e13b83b3064d 0xb52594c5d714d9 0x18bc2da4b2b835e) (w 0x1102596c5590d22 0x2cbe2c385890aba 0x186a3f9c8770fe5 0x180230cc6190036)))) (q (q (q (w 0x39c3ad461b8c16 0x216a598c34b0686 0x2cd636b8b339376 0x4640134b378cba) (w 0x73e0e784149673 0x13da41fcaa7107d 0x223c40ac875102a 0x2cee35886d6954f)) (q (w 0x4da59ec5df0d4d 0xd0a59fc10901c6 0x18e437e4b41840a 0x67c2b285b49687) (w 0x21f436b4b458d32 0x285c36b487d90fe 0x2d264cd8a6e968f 0x29825a5c0791145))) (q (q (w 0x222432e4b4d8d6a 0x2d4622985c4969f 0xd0a5a9c2090685 0x63a5aac15d02b6) (w 0xdd43794b5782aa 0x1fb643c87ec96b3 0xd0a3f7c8730fdd 0x1cc40014a019402)) (q (w 0x2d6e2ac89148e63 0x196a5aec52f0da9 0x3bc00e4b35966a 0x2d864dd881296bf) (w 0x29e427d4b638db2 0x1a6c03c82e5058e 0x218441644fb84de 0x20943aa482d90be))))) (q (q (q (q (w 0xdac14c4755802a 0x8dc161405180a2 0xdac36c42378472 0x86c104436b8a62) (w 0x2d9623985fe90bf 0xd0a3acc759003d 0x4541a24b6783fa 0x2dae074834496d3)) (q (w 0x18342ff84890b45 0x2dbe071841096db 0x1ed2426c87f1099 0x3bc29d47b590ea) (w 0x2146430885096e3 0x1bfa5acc6c916b1 0x6c1cc4b739112 0x4b417783f496eb))) (q (q (w 0x2de61448b2a96ef 0x1aaa5bdc21504d1 0x8341164b7d8bbe 0x2d663948b58845b) (w 0x25da5abc21716ad 0x1b2c4ae4b7f8d62 0x25fe2bb897e9703 0x26424a1c6bd1285)) (q (w 0x1a2c52649918d12 0x284e2e98a12949b 0x2aba4e7c283139d 0xc045864aaf8d12) (w 0x2c7e1458b1e961b 0x2cb24dfc5df137d 0x1af45104b2d8ba2 0x1fe635e87f89707)))) (q (q (q (w 0x2be24f9c69113e5 0x15b45b64af98d26 0xdae344836a96db 0x2802028c68900a1) (w 0x1a144a04a018d9e 0x162e345858a9283 0x2a12580c68d1601 0x1a6c55e4a858d2a)) (q (w 0x2cc63678b30957b 0x2ae2521c6c11485 0x1b3c4c14ab98d32 0x1cd400149838af6) (w 0x1cde39b80028e6b 0xa39cc7390005 0x1d4c00a40038e76 0x1d463a880148e77))) (q (q (w 0x7a00ac7570029 0x1d8400f47538ebe 0xd63b28034803f 0x41a3abc781020d) (w 0x1e0c083475f8efe 0x1d863c68150820f 0x84a0a8c78b02a1 0x1ea410947658f4e)) (q (w 0x1dfe3d5823a8427 0x12a211dc7ad0475 0x21b433a44a99006 0x1e0e43386748f03) (w 0x19d23c5c86b0ce9 0x21c433a478d90de 0x54643081508ceb 0x8ea109c8610425)))))) (q (q (q (q (q (w 0x20c440c423b90c2 0x1ea641888228f4f 0x1dda01ac8310069 0x1fa43e947778fd2) (w 0x41e3f481068f57 0x20723b0c7e90ec1 0x222c3c147ad9116 0x1f3643f87cc8f07)) (q (w 0x21a23e9c87f103d 0x21d43c547e990fe 0x1dbe43b876e8f17 0x1e823cfc8770f3d) (w 0x21e43fd47a190f2 0x1d2e439874a8ff7 0x1e3a3b4c8730ed1 0x21cc39a478f90e6))) (q (q (w 0x1ffe42b87fe8e6b 0x1cea39bc8570e6d 0x215c3a9473b90ae 0x1ce641287388ea7) (w 0x1db200fc825003d 0x1f6c001476d8fb6 0x563ed80148007 0x273a3edc23d16f5)) (q (w 0x17444f948038d92 0x20762e98b009033 0x29ba40fc1711315 0x71c00688238a06) (w 0xfca006c2e70336 0x66c161882593ba 0x20c613b839d05ce 0xfe242bc2170311)))) (q (q (q (w 0x20c2430c12d05e6 0x86c30448318d32 0xb9c1f948678bfe 0x5cc14b4869873a) (w 0x62a435c27105da 0x21b615982b10446 0x5cc4c8486f80c6 0x226418388c490e3)) (q (w 0x215e0aa885690e7 0x21d62ff88670c45 0xd6435b874110e1 0x21de35b86d48e83) (w 0x21be002828710dd 0x21e6214844510e9 0xa1c43fc4c70d05 0x13ac07984e69117))) (q (q (w 0x273c29f84e6939f 0x58423c860893e7 0xb9c44d4b018012 0xba444b4b7b85e6) (w 0x62a5bdcb7b1162 0x2e1615882b7050a 0x2425c3c5750b89 0x29e41634b898232)) (q (w 0x2e3633884f71717 0x1a0a5c7c1190115 0x23e25c8c4c50af2 0x150a5c9c6b70d62) (w 0x1a0a2a1c5470046 0x2e562bd8547850a 0x2e5e4758a1111b1 0x23925ccc6270bcd))))) (q (q (q (q (w 0x2c925cdca2114ce 0x236a592c7011442 0x238a5cec3a30766 0x2e5c5928a210d22) (w 0x15843488a52973f 0x2274510889a94a7 0x12cc25784389743 0x1adc35988f49747)) (q (w 0x18244338206974b 0x2ea601284af174f 0x4da5d5c44b0b51 0x2e844564bad821e) (w 0x1ac1c182b09743 0x12fc25e874e975f 0x2ece1028b309763 0xfca5dac5d71169))) (q (q (w 0x2e5a5dbc39d06aa 0x9dc1614b25964a 0x2ee635e8b24972f 0x2c92435c34f10d5) (w 0x157c49f4bbb8d76 0xe8c4eb886a977b 0x1344404882093af 0x4bc06a80d90a22)) (q (w 0x15444f087530f12 0x4ba5dfc5190a9e 0xd5c4a74bc18f0a 0x2ef62ae8bbc9787) (w 0x2f1623887350ff9 0x2f1e294843f099d 0x2f2622d80030fed 0x1ffc3c44bcb8946)))) (q (q (q (w 0x12745e6c12f08e2 0x2824413854f0aa2 0x13c0608bcb09e6 0x156c21f805500a6) (w 0x14342ac855d0abe 0x133c268886b0a22 0x26bc3d987d30fd2 0x1e225e7c51904e2)) (q (w 0xd5c0978bd18e76 0x20ec05e847f00a6 0x144428684d110d6 0x19d441087450f76) (w 0x5cc138878b0f1a 0x13440278bc897a7 0x2f562af855d0ab2 0x2f4061847f1785))) (q (q (w 0x1eec288850d1076 0x2f54402880f0f5a 0x5cc5e9855d0abe 0x2814040480f893e) (w 0x3f405e80c3025e 0x20245ea878a940b 0xbc450285111042 0x3f440782e305da)) (q (w 0x13dc2a78551093e 0x2f3c409882909e6 0x1bc2407c2710a32 0x25c421c84950926) (w 0x1bd45b88410979f 0xa340058bcf070e 0x19fc340867b0516 0x22325b8c30305ae)))))))) (q (q (q (q (q (q (q (w 0x2f4e5108bcf8fd2 0x6ea5ebc4ff101d 0x14243544bd98516 0x2f76181809317b7) (w 0x71a5ebcbd7116d 0xb6c12885cf0326 0x105417880970d4e 0x238447f8bbf0606)) (q (w 0x47c07e83b50746 0x15443808a2100e6 0x204c414888d09ee 0x25e27f85190f36) (w 0x1c041da83a3177d 0x1e9c5048893104e 0x1cb42b2845a838f 0x1e6e22187eb0fe6))) (q (q (w 0x71c2798bdf8946 0x14c02780c10902 0x1344288850d083e 0x26bc3e987e9099e) (w 0x249428c84ff012e 0x25e1388bd71176 0x114c0398b7111bd 0x223427984f71442)) (q (w 0xe244a441c79026 0x1b1c37886f516e3 0xed4252893c97af 0x1e9c44987010dfa) (w 0x30c3988bcb09e6 0x145c288850d0182 0x157c2ad891917ae 0x1f4c3f485590aba)))) (q (q (q (w 0xc5c35441c7838e 0x13f428188a317c3 0x275c47e81c717c7 0x247448a88b91236) (w 0x232204bc271012e 0xe8c4628bbf17ba 0x1c0451080fd076a 0x20a444684f70aa2)) (q (w 0x233427f85191026 0x15642af8bca838f 0x2f762e9881e977f 0x9f439a8bcb0ea2) (w 0x2f9641b8bbf0fd2 0x24f43f4855f0e61 0x1bf41da8323094a 0x13cc3d388930e02))) (q (q (w 0x30405e80c317ca 0x1444286843f087a 0x71c4d787d3099e 0x22bc467851909fe) (w 0x1b0c04b88d7119a 0x71e18386a6812f 0x94423881ed0425 0x1d643998421069a)) (q (w 0x13d420884150726 0x4bc50287850f0e 0x154408f847f093a 0x30440988290a9e) (w 0x1a4c4894787817a 0x2f9e349891c940b 0x1dea04bca05012d 0x3145f4c2730e6a))))) (q (q (q (q (w 0x13dc5df81010fd2 0x25c4764beb89e6 0x1eb44258ad8812f 0x175c2c3883515b3) (w 0x24b428c81730ab6 0x23dc46a88c11246 0x1abc36286cb1236 0x25c38f871d0c4a)) (q (w 0x14342518bd4812f 0x1e2c3e984f30a32 0x223c44688091416 0x203c4614bed84e2) (w 0x2f925f6cbed0e02 0x10fc21e80d90056 0x13cc27b850d0aa2 0x1f4c41784cf09a2))) (q (q (w 0x223444988091416 0x22bc3808519111e 0x2f9627f8bed11ae 0x1434240804f17bd) (w 0x133c26884f30846 0x2024505878b0fa6 0x1c045efc88f111a 0x249428c84ff04e2)) (q (w 0x2f963618be5119e 0x30c5e58be309e5 0x2f5c28b85110a1a 0x15742af855b1232) (w 0x282c3c587d30ab2 0x9c4447888d11fa 0x233448d870113ae 0x2f9448e89151172)))) (q (q (q (w 0x9c43f44be38d86 0x2f8e5f188ec97cb 0x203e465880f116d 0x156c48b863f1231) (w 0x203c4844bed8ab2 0x13c241879a901f 0x108c24f84d1099e 0x24842b48bca8f37)) (q (w 0x2fbe211891f0c7e 0x2f162b285611789 0x30c23f8bef97de 0x20143d685110a1a) (w 0x153c24f84230f36 0x7ac0a84bf18a32 0x204238819902d2 0x1dbc1c987590e5a))) (q (q (w 0x106c24184430fd6 0x133c2868053009e 0x1e0440287a909a2 0x3f45f887830f1a) (w 0x13dc2a78551093e 0x1464409882909e6 0x128c5f7415184e2 0x1204268804f084a)) (q (w 0x1fc20f5c519099e 0x15a4001c4430006 0x247a3b7c63f1242 0x153c24e876f178a) (w 0x7ac2798a09104e 0x1434212804f0902 0x1f4c3f484d1099e 0x14641388151135e)))))) (q (q (q (q (q (w 0x248c45d88cf15fa 0x20c20a8c80f122a 0x1ec443541eb84be 0x2fb418b878311fa) (w 0x9c457e88a30d52 0x22e4466891b0a06 0x24523b7c4fd09fe 0x5460a8876f09fe)) (q (w 0x5423b7c79b0a9d 0x2fac28641518d86 0x23b2407c7d30a22 0x25c1cd8be302a2) (w 0x25241c386f2812f 0x1b1c5eb85370a6a 0x129c4cc845a82a3 0x156448983b50dfa))) (q (q (w 0x1b0c082888d0aba 0x20c640984f709e6 0xc8409782f11075 0x2f160a888e49333) (w 0x227a5ebc151121d 0xb7c17886a90a0e 0x1b1c37a834d1076 0x156c0b98bd71206)) (q (w 0x241a5f1c51710d6 0x1d9a5f6c92f02a2 0xbc45f7c0590e5a 0x30c190829d1076) (w 0x1f4c5f18511017a 0x132c36188310f66 0x157c2ae817304e2 0xbc402c48319222)))) (q (q (q (w 0xd5c14e883b0056 0x9c428f851b0e9a 0x154405e899897c7 0x1dac3c48be30a22) (w 0x1bf425387530eb2 0x161a3b5c105076a 0x266618186a70b9e 0x1641ab87690ea1)) (q (w 0x29bc03e883b0536 0x146c4cc88e905c6 0x241c0b982710a3e 0xb8c3c3476990d6) (w 0xa7441d809505be 0x144428685510642 0x1da4435817304e2 0x21ac27b876b120e))) (q (q (w 0x1ec43d387a9111a 0x1e0453b8835104e 0x20c43c1878d0fd2 0x5cc13884cb0d86) (w 0x16240368a4e8ed7 0x19ec14686f50712 0xb5c28385cf0d02 0x1e1e18186a90d4e)) (q (w 0x2f82418c1511151 0x29bc5e24a4f8a0e 0x156c3c38a4f1062 0x1cc43b880808f0f) (w 0xac17182f10182 0xd3414e883b064e 0x1e1c48186c70dea 0x282c3e684f700e6))))) (q (q (q (q (w 0x223c44688390f6a 0x5cc13889ef13ae 0x1e1e2ad855f0aba 0x1f7c5e2c25f07e5) (w 0x21ac176834f0f66 0x1e1e2ad878717da 0xbc403a8bc31075 0x282c45584f71787)) (q (w 0x223c4828a4f0f6a 0x1e1c49889ef13ae 0x145c0b9855d0abe 0x1da25f0c51b0a3e) (w 0x1e9c44684f70e02 0x1e343f488350f62 0x9c42658be10f06 0x14340618bca8ed3))) (q (q (w 0x282c3e984f30a22 0x15742ac888f111a 0x11943034be18abe 0x1eb410c8be38a1a) (w 0x1b1c4a487b10de6 0x2fb44978b1710d6 0x1e1c29b8be10e02 0x1dfa3c3c5570ab6)) (q (w 0x1cb44748237032a 0xb7c18182510eb2 0xd5c20884130e9a 0x2fb45218325069a) (w 0x241c05e80c30842 0x127c23f811f01fa 0x13dc288850d0e02 0x1f3c2a7855110d6)))) (q (q (q (w 0x1e9c3d487bf111a 0x1e2c53b88270f62 0x1e1c3c1878d0fd2 0x2f843c5419584e2) (w 0x65449889ef111e 0x9c4361876b0ed2 0x16416f8298832b 0x1cb428387670d52)) (q (w 0x2ddc05e80c3112e 0x1ed43e68747064e 0x27bc447888d112a 0x54445a83a3069e) (w 0x15742af855b117e 0x22fa11bc2710996 0xe8c45a815114ce 0x8dc3f4888d0e02))) (q (q (w 0x9c40ca88c31182 0x8cc3ae41958d86 0x30c5948735094e 0xd3419383250182) (w 0x253a253c6c70dea 0x82c23f87698186 0x14342a785110256 0x129c28b83e5162e)) (q (w 0x1f4c563882f09e6 0x22444498a0b0f9a 0xe8c4f7888f111a 0x156c46981511192) (w 0x129e339855d0abe 0x13dc136807305ad 0x299c4478a0b0f16 0x2324181815111a6))))))) (q (q (q (q (q (q (w 0x1dae1d983a3118a 0x154424280e10e99 0xfdc1a882530eb2 0x4b42aa8b1507ea) (w 0xc0c43988c900ee 0x1cc46282d705be 0x1d1c27b826d04ee 0x2254505878b105e)) (q (w 0x1dac4f7888f1126 0x235c45788d5094e 0x20c20cac6c3032a 0x1aa2253c55b149e) (w 0x1dfe283876b860e 0x2f0c25383e3113e 0x282c28f851b09ee 0x27bc4478be10f6a))) (q (q (w 0x15741cd831d13ae 0x7ca3c3c1730abe 0x94c12c87350f46 0xc9c19283f30186) (w 0x1ec43d987cb0fbe 0x2fb443582ed069e 0x1574138839b0f0e 0x230a3c3c55b0abe)) (q (w 0x23a23c3c787046e 0x293c4568a6f1332 0x230c435890702e6 0x1ec43d3888d0e02) (w 0x1e0c3c687e9106a 0x1e1e1cd82710f0e 0xd4412c81e70425 0x1e1c465421382e2)))) (q (q (q (w 0x2f0c52788aa84b3 0x157c5f0851f0a36 0x282c3c584f70aba 0x27bc482888f0f6a) (w 0x24c4138817313ae 0xe6c12c88d51182 0x227a0cac6c3032a 0x9663548303060e)) (q (w 0xc745dd8a4f1741 0x129c47d47878d86 0x9643c3888f0f16 0x244c13886c313ae) (w 0x1e1c1d18258894f 0x8dc3f4888d0e02 0x9c428184a71186 0x244446584fd0d86))) (q (q (w 0xed43a74195832a 0x65404b4237876e 0x25e4858543063a 0x10e20cac56b0b45) (w 0x1712253c4c50892 0x249a3c3c56b0bb2 0x299c317890102a2 0x223437e86250f0e)) (q (w 0x9c453b87e908a6 0x21ce5eb88fa9063 0x266641885611219 0x1d400581b51135) (w 0x13dc5e4802900fa 0x126c2588a0b094e 0x93437e8653111e 0x114c3c385c90c4a))))) (q (q (q (q (w 0x224c53349d78bb2 0x178c4eb84f30f4e 0x2e8625a845e93af 0x1764352850713ad) (w 0x15842b385691332 0x159e418855710e6 0xac21180bd17dd 0x13dc1938b7702d2)) (q (w 0x1d1c41d829909e6 0x1ed4505878b0f9a 0x27bc447888d112a 0x159c1d182ed069e) (w 0x1bf22b3c2710996 0x18e43f48831911a 0x2d2451048738ac2 0x293c18188971162))) (q (q (w 0x21cc45e85d90d4e 0xa624ccc151117e 0x1dcc02c808105c2 0x30c39687370ece) (w 0x108c0a780c1017a 0x13dc192832716ee 0x1e2c3e6874709e6 0x223444a87b51416)) (q (w 0xe8c1a789ef111e 0x132c2b38999116a 0xecc162405984e2 0x16636180588acf) (w 0xbb439bc34f1789 0x24324ccc3a30ee7 0x21cc35289d78bb2 0xbb41f94b4997ae)))) (q (q (q (w 0x1d1c45b8bc384be 0xe8c1a789ef112a 0x9c43618b4911f6 0x2e5a02cc05909fa) (w 0x1644654b499502 0x66c5a440599226 0x2d2651083b305c6 0x2ddc5e2c7471129)) (q (w 0x1644884bc993de 0x20bc3b74059812e 0x223c44988090f16 0x146431786fd0edf) (w 0x14642684be19212 0x1e9c4498aaa97db 0x2fc45f084f297e3 0x2f86138857f13ae))) (q (q (w 0x24225f8c99b0df9 0x2f844654bf389fe 0xa7c4804bf597e6 0x1c0451083a311c6) (w 0x9c448b85190ede 0x240a989848edf 0xc1c5fcc1b917ef 0x1a94353824d0a12)) (q (w 0x1dbc2b587870b92 0x1dbe2bf84f308a6 0x142418b83071775 0x1e9c44986a50d4e) (w 0x1dbe361831d0ede 0x124c5fdc0f50a75 0x182c37886f30b46 0x243a5fec56d0d8e)))))) (q (q (q (q (q (w 0x2ff4361876f10e6 0x23223b7cbf304e2 0x28841d188c5053e 0x1db43f84bff8e02) (w 0x2f404a844300ae 0x1544015841b08d2 0x13cc27b850d0a22 0x1f4c41784d1099e)) (q (w 0x223444988091416 0x13fc28c8bff111e 0x2ff43b788d3119a 0x1db62bf86c317ea) (w 0x1f3c4108a430649 0x1db63b689128edf 0x1bc4379897117f5 0x2f7e27f8bde97eb))) (q (q (w 0x239c4828be1053d 0x2f7c3808a210746 0x24c428c84ff04e2 0x1643b6891b11aa) (w 0x16636180970afe 0x181c22484b11471 0x88c10c85a90c02 0x185c2b686c70de6)) (q (w 0x23ec18188dc812f 0x28e658b86f08edb 0x25e363860b012e 0x1faa5f0c25f10c1) (w 0x8940c44bff8fe6 0x1cba600c5a70b46 0x176448045058a0a 0x2d2446d4c0391fe)))) (q (q (q (w 0x2d244534c039806 0xc5c452889b0bb2 0x1a9435482591806 0x300e3d588949693) (w 0x1622602c9490de5 0x12fc32d4c0782e6 0x302e08784129813 0xfd2606c079112d)) (q (w 0xa62607c34f024a 0x278e0298b7713c6 0x197432d82551761 0xd5c0b7883a84ab) (w 0xc5c181889a86af 0x304e31789009823 0x1fa24f0c9e10a9d 0x20d42c34c15883e))) (q (q (w 0x1ee42684c178f06 0x241c1ce88e89833 0x278e1a789e29837 0x169260ec15b040d) (w 0x15743984c1f8ada 0xd3437a4c218abe 0x2342612c5171847 0x156c4694c278c5e)) (q (w 0xe5c069812e9853 0x10543ac821f0f0a 0x153c08f84a10822 0x1e02250c5510dfa) (w 0x13c2684c2b908a 0x3fe07f8550985b 0x13da617c44909cd 0xac27b4c318062))))) (q (q (q (q (w 0x30d628388a09867 0x154261bc3a304b2 0x14261cc885105e 0x24fa028c36b1276) (w 0x20021b5c4a5084a 0x21ea400c471002a 0x30ee28e8aaf13aa 0x24f4399847f0a19)) (q (w 0x2f0261ec9e10a9e 0x27842a8875901b2 0x2f0427e8b489783 0x20bc43d89a910e2) (w 0x154a438caaf110a 0x14461e809b1762 0x1eb44d4882f10e2 0x1474557887b110a))) (q (q (w 0x9c41ac83570532 0x26e1d183b5076e 0x26c3dd88871699 0xc7402c8b931876) (w 0x14340a2836a8137 0x13da1b5c04f0f16 0x13f4438c551012a 0x22e43bf86a9112e)) (q (w 0xa6437e830306d6 0x1eb44d4882f1076 0x22c445a87b51416 0xe8c440887b110a) (w 0x2abc1db83b3076a 0x2e4c04d851d1876 0x9c402c8359063a 0x153c2418bcc8137)))) (q (q (q (w 0x2f427f84cf0aa2 0x144425285e5084a 0xedc138878b0a1a 0x20bc37e89091012) (w 0x21ec44287ad1352 0x2e4c28e8aaf1102 0x12845ce436b863a 0xe6c369831d186e)) (q (w 0x21ec4d483b5076e 0x12865578885105e 0x128427e825911b9 0x1645c9836b0a3a) (w 0xbb417182df063a 0x30ea12cc09b05e2 0x16412c831d1726 0x1d643e482f484b3))) (q (q (w 0x1bf4282850d094a 0x154404c84f685eb 0x1dfc44b86a909fa 0x26a441782f51172) (w 0x22c44048a0b0f5a 0xe8c440887b110a 0x2abc1db83b3076a 0xb7c12c851d1876)) (q (w 0xc7402c8b930136 0x26e2b4872c8133 0xfd204cc0991225 0x309a12cc355025a) (w 0x1e2a17ac29f0bb2 0x30c19184a5177a 0x21ec3d685110a1a 0x2d32191cb4d1102))))))))) (q (q (q (q (q (q (q (q (w 0x9621b5c88d1376 0x9dc2b344a18746 0x1f264dd86d48acf 0x2d261db83b51279) (w 0x232417a8323119d 0x23141db83b50746 0x147451087010dfa 0x26446b851d1432)) (q (w 0x16618e80591726 0x1bda04cc27113c5 0x1f343ef42f58c16 0x278e07284ec8647) (w 0x2e4e072803900d9 0x2ef62aa84850aa1 0x1e2609787530f11 0x1a0a5e0c0bd0a21))) (q (q (w 0x30de1458bcd8af6 0xe8c5bbc34f16ed 0x4bc25f8bd09877 0x2f462a8854f01fa) (w 0x19725e0c51f1781 0x215c303425b84b6 0x23ea61fc5a9187b 0x1ca447d4c418746)) (q (w 0x1af43f380591887 0x1d1c4cc8c42988b 0x311602c8c45112a 0x2442623c7ad104d) (w 0x27543ee4c45988a 0x312603984f693ab 0x4e2622cc45116d 0x312e05980b501d6)))) (q (q (q (w 0x242a04cc2ef0131 0x313627e86ab13ae 0xa74194816903e5 0x4c13880d901aa) (w 0x1af4510876c8027 0x2aba0b4c3ed06d6 0xa7644081f38a3a 0x2abc194ca9b0a9d)) (q (w 0x1ed41ab8bb10a3a 0x9c41788051053a 0x31341da83b70d7a 0x1af438086fd0c5e) (w 0x7ca028c2f10e82 0x14444681f39376 0x1094238405182d2 0x154c25f878b0a1a))) (q (q (w 0x5a4009878882d3 0x14745a487a10ff6 0x1ed43e587ad105e 0x2d34440887b110a) (w 0x1441f6835904e2 0xed41db8a67188a 0x1af437e86350e02 0x1643958c4506d6)) (q (w 0xa62009cc450da6 0x24ec55740519276 0x5a622685a880b3 0x1c02009c013116d) (w 0x1b1c17a429d968e 0x4ac06f855085eb 0xd5e3a3883281bf 0x113a1dac0131225))))) (q (q (q (q (w 0x16d21dbc4290912 0xfda0cbc565032e 0x232a2a9c2f3025a 0x21c426843b5876a) (w 0x21c64048a0b105e 0x24ee5968a591315 0x202427b809509a1 0xd6c36b40959416)) (q (w 0x14c41ae86d89443 0xd745ae874c86bb 0xbcc250435d9442 0xe8c4ea87368943) (w 0x15843f445318d7a 0x27563638c048e6f 0x270a510c8390b0d 0x1d0c3c049c38c2a))) (q (q (w 0x2a6e4fc8a6694b3 0x14c25a3c1731575 0x175c5a3453185da 0xe3e113838e96bb) (w 0x1e32602c55b0f15 0x1eac44347458e8a 0x21ec3d6850c988b 0x19ec33f8ba6989b)) (q (w 0x25462b08950974f 0x13a427580f51395 0xa5c3398586989f 0x6bc18281dc98a3) (w 0xb1411a82c698a7 0x9845bf817698ab 0x1ccc3aa87af0f22 0x504243822f01c2)))) (q (q (q (w 0x1b5436b865d0422 0x262c2c28b2d1276 0x20e442189bb158e 0x1a14447888d1122) (w 0x18bc2e885590d62 0x98617e82d48423 0x1a4431782110df9 0x9cc3f442118d62)) (q (w 0xda436b47af8abe 0x25360b6894c9277 0x110262bca590b09 0xf5c1a144418902) (w 0x1ed46284c598d9a 0x49c1fc4c519072 0x29645a3412786ce 0x216a1b3c68d0ab6))) (q (q (w 0x5cc6284a59906e 0x2d1e342836305da 0x217a62dc1850b49 0x31765528349048e) (w 0x317e118814703e1 0xd2a630c35503d5 0x1b72631c3450432 0x12543784c658d6a)) (q (w 0x19d2633cb17003a 0xdfc6334c698f8e 0x3d450f4c6786fa 0x31ae37986f10b4a) (w 0x1bc41c5838d1319 0xe3400e498d8de6 0x116449f4c6d8716 0x5c3104c6f88ae)))))) (q (q (q (q (q (w 0x1a415846218032 0x72639c31318e3 0x4e263ac60f0c1a 0x1e9c5374c77821e) (w 0x1a6c03c82c50f8a 0x31ee3208ba698f3 0x141263ec5190aa1 0x257e27f8a6f12be)) (q (w 0x1b7a63fc78310f5 0x10f44a746df86c6 0x282c2794c81887e 0xf1c393871c9907) (w 0xb4616885cc990b 0x1c6c643c4b70a89 0x1cbc40385509913 0x4e2645c4ff025a))) (q (q (w 0x2dc0598c8d8216 0x324634d8962991f 0x29ba649c6bb1509 0x1a3c280805314d2) (w 0x325612f886894d3 0x9a264bc3190d51 0x32660ee81e1047e 0xa6a64dc6b11595)) (q (w 0x1af45604c9d899a 0x327e1d482c29583 0x81a650c2030c01 0x18943824ca38666) (w 0x38406e84d0994b 0x120c24284ce81bb 0xfdc06d83f2994f 0x28de3928a3681b7)))) (q (q (q (w 0x99a607c3a1181d 0x158439f4ca98486 0xdbc1a14cab8c4e 0xd9e2eb8366995b) (w 0x31e2657c07f09ed 0x14cc36a4c798a06 0x32c62ac8a768a67 0x14441cd80b90689)) (q (w 0x1732659c6bb0e02 0x252c4134cb58372 0x257e347895e996f 0x1cba65cc6c90de9) (w 0x1cbe02985010f72 0x1aaa3dcc43d0e69 0x42c0484cbb8bba 0xb841ce8a44997b))) (q (q (w 0xe9c03f82c4948b 0x32fe34d826f05c2 0xfca660c2090691 0xfa2661c1c306c6) (w 0x9143004cc5849e 0x1f7c4dd8aca998f 0x332e101834a9993 0x2445c481170e39)) (q (w 0x1d841af81f49713 0xd7c0b7829683eb 0x333629084d08ec3 0x3196343852118c9) (w 0xad2667c50114dd 0x21f43ef4cd186f6 0x8bc1f9487d87e6 0x1adc36b4235846a))))) (q (q (q (q (w 0x33564dd87de99a7 0x1a2412f8363166d 0x3366362871a99af 0x9a266dc24b0375) (w 0x17746294cdd8482 0x337e34984f698a7 0x133a670c7290d4d 0x1c9c3534ce38a56)) (q (w 0x339e35d870099cb 0x286a282c52b0a09 0x9346634a1b80e6 0xe840834cc78376) (w 0x1cc16e4ce98182 0xd7c0ba829499d7 0x33be088808a99db 0x3282678c63f0e35))) (q (q (w 0x328636785730c86 0x27202cc0591321 0x9cc14d409d80f2 0xf045bc499182da) (w 0x5ac4a742ff85fe 0x13da67ac17119e7 0x207c6794cf780ee 0x10f44a6481f9316)) (q (w 0xc440c5494d887e 0x1732679c2b1056a 0x3a40664cf98ae6 0x33f6077813699f7) (w 0x1bd467fc67b0561 0xe141fe80ef01d6 0x340610b820687fb 0x328a681c21f04d1)))) (q (q (q (w 0x122423c4ca38432 0x341e35d86fc9a0b 0xd1a684c495089d 0x110a685c0f501d2) (w 0x106c2794d0d8fd6 0x344612e874e9a1f 0x231446481eb118d 0x229a689c8af11a2)) (q (w 0xb0c162819b00f2 0x189c4694d158d36 0x1c601e80709a2f 0xb5416c81170115) (w 0x14b42a84d198d02 0x14a42a74d1b8256 0xb841614529897e 0x1a346584d1d84de))) (q (q (w 0x2e3a658c26f0d36 0x1ffc3be4d1f8086 0x201c26847ff88e2 0x13fc34780551a36) (w 0x18c03580cc900f 0x6e440686229a43 0x1234214842f0b9a 0x2c1408283174e)) (q (w 0x348e1438573050a 0x270256cc6bf15b1 0xf3c38d4d258e4e 0x349e39286c50c96) (w 0x1bd2694c1ad0b8d 0x34ae3638949071a 0x1fa2696c37d0de5 0x1cd461080c504fa))))))) (q (q (q (q (q (q (w 0x1d4c3ae893d0efa 0x40c01680d70472 0x14342888701094a 0x1d4e3e9868b0d76) (w 0x31c23a0c6850e81 0x3d400e4d2f8506 0x15c42d44d31892e 0x34d63428b369a67)) (q (w 0x93c1f580230ca5 0x34de3d4889287d7 0x26b2539c50114e5 0x89c00e4d398bba) (w 0x169c07884951a77 0x15c415982af0b4a 0xde400e4d3d850a 0xa0c1578d3f86ee))) (q (q (w 0xabc0788d3a9a83 0x8143034d3b8566 0xc8c1924d438d9e 0xe7413b88690647) (w 0x35163488ae690d3 0x336e16c8cdb05ad 0xd0a678c6cb19e1 0xac26a3c37b0506)) (q (w 0x26f41574d4985ee 0xd0420686cf047a 0x352407280eb128e 0x251e1e082f7002e) (w 0x2424dec06909d1 0x352e05b80b5006e 0x353602180410d05 0x339a6a7cb550371)))) (q (q (q (w 0x1efc4b14d51979e 0x10b46844d538fd2 0x2076171881c9aab 0x1b526abc42d089d) (w 0x1bfa6acc7431106 0x14ac55a4d5b94fe 0x357e42185b29abb 0x1612578c68715e1)) (q (w 0x64c0ed4d599ab2 0xacc01b8b0e9ac3 0x359621586829ac7 0xfca6b3c25f07f1) (w 0x176c49b4a939526 0x258e1d48962926f 0x35a635b83550dad 0x274a6b5c6871431))) (q (q (w 0x1a9a4e9ca091352 0xf3438e4d6d8bb2 0xb5c5ec82da9adf 0x35c612e865c97b3) (w 0x2a92688c2571a21 0x10ec2694d738d9e 0x1c0408284f69aeb 0x21e62248878820b)) (q (w 0x28426bbc26f0531 0x19c46bcca0b111e 0x63a6bdcabd14de 0x35f60f081df02a6) (w 0x2ca26bfca1715ed 0x1bfa5b9c62916e6 0x1f1c4488c9f0ce2 0x66c2da8849108a))))) (q (q (q (q (w 0x1a541d485590ba6 0x54c0c54d8185ce 0xd340b382ae9b07 0x1a142ad8a5d0b0e) (w 0x361627f8cde94bb 0x592130c28104c1 0x15642da4d878322 0x13cc5b08af69b13)) (q (w 0x2bda5b0c6930a56 0x1a4c1da4d8b8a56 0x363e53f87049b1b 0x113a6c8c00700d9) (w 0x364e27784e9098a 0x161a6cac00908bd 0xb1a0a0c55f0282 0x1c944fd4d9784de))) (q (q (w 0x17843534d998d8a 0x36761e3871a9b37 0x295a6cfc6851699 0x69c16a4a57873a) (w 0x368e4d784ce9b43 0x1bda6d2c2050c01 0x5540c54da786f6 0x36ae5638af49b53)) (q (w 0x1aaa6d6c727149d 0x5740dc4daf8bb2 0x36ce1d48d1c9b63 0x1aaa6dac6cd0d05) (w 0x25fa6dbc5070632 0xc3c159497f88be 0x36da6ddc0691b73 0xd5464a4dbd8bbe)))) (q (q (q (w 0x370626486829b7f 0x22126e1c6871699 0x268a438c88110e2 0x1403649a38d8a) (w 0xa241eb82d49b8b 0x372621a84789b8f 0x153a6e5ca1d0a11 0x27ac2a74dcd8a3a)) (q (w 0x374639486f09b9f 0x2a5a6e9c28f0d05 0x37561b18a9785c2 0x375e002817f161d) (w 0x37661a680490561 0x32e26edc3b3172d 0xfc6774cb986ea 0x34060aa8d0099df))) (q (q (w 0x3552651c1611945 0x91460e45958b2a 0x129e2b784a6983b 0x110262cc28918b1) (w 0x18fc67c4441883a 0x350e2bd8d429aab 0x2c9a6a3c6c91a8d 0x1a344354b278d7a)) (q (w 0x30b63478c2c90d7 0x33324c8c68d1321 0x1a4c6734ccd8d0e 0x351631c8d449bbb) (w 0x2efa5d4c4b71751 0x10845e54bbf884a 0x2f063618bc09797 0x1d823d7c68d0f5d)))))) (q (q (q (q (q (w 0x1a144c5476185da 0x1b7e34486de9bbf 0x2bea49dc6891275 0x1a5464f4afb8d36) (w 0x1f9e35e87e6993f 0x299a544c68f1511 0xc745dc4de18d26 0x2c0633f8b009bc7)) (q (w 0x21e25c6c69b1719 0x1a3c04c4879885a 0x29a61728a688133 0x1cba628c68d18a1) (w 0x1a4c4b1472f8d1e 0x274e34989d292c7 0x2e6a6f2c68b1b45 0x1ae44394b9b8d7a))) (q (q (w 0x4e37d801290e7 0x2ee204ac5010129 0x1a3c6454bb98d26 0x35663428d589917) (w 0x276a578c6b315e1 0x1a6465549db8a06 0x2f563338bd49957 0x2faa3cdc6670f35)) (q (w 0x6429e4beb9862 0x9432745398a72 0x39400e453d8c9a 0x193e3468b5c8c9b) (w 0x2bea5aec5d11bbd 0x19ec5804afb85ca 0x29a61378a689603 0x258a282c68f0a09)))) (q (q (q (w 0x1a44439496385d2 0x4e149801290e7 0xd725dcc3ed1771 0x1754655435d8d6e) (w 0x203e346880e9957 0x25e26efc24d004d 0x93c3284de7822e 0x37ae323871a9bd3)) (q (w 0x4646ef4ded87ba 0x115c3e38ab89bdf 0x13fc53b867508b2 0xd2c0ad81ba9be3) (w 0x7d414b4df3860a 0x1e946c4816d0c4e 0x7c03e896d0e6a 0xe941d384f70eba))) (q (q (w 0x1eec4228813073a 0x1fa46f8845908ae 0x156465886750f02 0xb8413784ff0ba2) (w 0x32c6078839883eb 0x2a620d5c1ab05a9 0x16ca54cc6bf1856 0x345c4684a2b9456)) (q (w 0x2bce2ac8af29857 0x962515c5591455 0xf8268bc2e9073a 0xd546894df5822e) (w 0x1b526fbc8c9118e 0xb845284df998fe 0x37ee27f854e94a3 0x37f646382771189))))) (q (q (q (q (w 0x1f9a6ffc6391b01 0x380e6b48e01942e 0x38163f4888d0e0d 0x2ec2703c1e30bd1) (w 0x1a5454f4e09824a 0x2a705c6b115ee 0x9741f940838106 0x18e44694e0d86ca)) (q (w 0x384632587209c1f 0x171a709c0070115 0x10bc23c4e158bba 0x34ac3784e17895a) (w 0x386612382069a57 0x386e2ff86050af6 0x81a70ec4c91729 0x387e30385ff0492))) (q (q (w 0x24c2710c6c311d9 0x2af2711c6bb0d6a 0xea43824abd8ce2 0x18bc6c78b2c9c4b) (w 0x9340dc4d8f8d22 0x19fc2e48b871c4f 0x2da608d8b689c53 0x171a715cb330cb5)) (q (w 0x379e16c85c91bce 0x18026c5c6871b15 0x33546b44e2d9292 0x89c11282b69c5f) (w 0x38ce07a83949c63 0x1a240094e358446 0x38e624a8d3a9c6f 0x38ee0c28c5b0b4e)))) (q (q (q (w 0x38f624a849709d9 0x2c5c30f4e3f8cfa 0x1c6c6ef82dc9c83 0x391611282b49c87) (w 0x13a2723cc6d0de6 0x3b40778c710d02 0x44c67d4e4980d2 0x392e1a4834319f7)) (q (w 0x233a4d3c6b5134d 0xd0a726c6850d12 0x74089837d03f2 0xf0416a4e4f819a) (w 0x1c8425985cc9ca3 0x394e33c867d0c92 0x19f400e89c31755 0x1d3e234874e9757))) (q (q (w 0x186e33c867d0c35 0x1bd4378837f1385 0x395e1be801c9cab 0x136437b8e5986fe) (w 0x19e433e85a90896 0xdcc1b8801c9cb7 0x1a0403582b49cbb 0xd2408980cc9cbf)) (q (w 0x136c4e186f69cc3 0x1a0433c82b51cbe 0xe2c1c68baa9cc7 0x15143904bab9cc6) (w 0x399610d86f29cc7 0x1b6a733c201004d 0x2e842e44e698a3a 0x15644e24ba18b8e)))))))) (q (q (q (q (q (q (q (w 0x154a735c86b0d1a 0x22543a38e6d84be 0x39c60bc82ae9cdf 0x171c70b815b0c11) (w 0x39ce30685d90f0e 0x294a0a8c72902a1 0xb52529c63915ae 0xf740db8e110cf6)) (q (w 0x39de36486829ceb 0x1bcc378853518d9 0x166c07884ee9cf3 0xe744ed4e7b9386) (w 0x1b3c1be8b669cfb 0x39fe2f08a1c96cf 0x19f430488671839 0x158c55c4e818cf2))) (q (q (w 0x2dfa741c7c10f16 0xe0400e4e859102 0x6bc16c43818706 0x3a1e03282b08707) (w 0x2d7a180c3011399 0xc54207841104ca 0x342c11e826696bf 0x125c3738221003a)) (q (w 0x86c59f8346847b 0x103c0778317003a 0x1b9c394823d0826 0x8fc133423d892e) (w 0xa1c142800a8827 0xf5c36687208dcf 0x61c69d85a8967f 0x3a2e00880b49d13)))) (q (q (q (w 0x3a360db83dd05a9 0x171a747c17f0565 0x6dc1ee8e110cee 0x3a4e10e82669d23) (w 0x2c3c03780170315 0x77410e8268961f 0x26ec4d34e9583be 0x3a5e1aa82590fbe)) (q (w 0x3a6614082f90705 0x2caa74dc25f166d 0xd0a74ec28105f2 0x1e3c3a84e079c0e) (w 0x190c32080268f1f 0xf2c1e480269d3f 0x3a8623284388793 0x24da751c3c10689))) (q (q (w 0x21c16d49378ad6 0x58c42f4ea587be 0x3a9e362868282c7 0x3aa6276809f09cd) (w 0x1b627589cf00d9 0x3aae1ee83df004d 0x270a756c51914e5 0x268c37a83898712)) (q (w 0x311662283269d5f 0xd2c5b482190411 0x2a5b4c1150512 0x6e2758c28d0516) (w 0x2f43b44eb38496 0x15ac2ed85c68ed3 0x382670483f69d6b 0xada75bc6cb0e41))))) (q (q (q (q (w 0x5ec4c24eb98302 0x3af633f82b29d77 0x3ada75fc6e70d05 0xe047434eb78c7e) (w 0x204c5374ec1803a 0x33461418cd09d87 0x3b160c28309056d 0xebe1d783b11279)) (q (w 0xec605b8b7d0021 0x180e30286770c05 0x242302c5211251 0xd2a763c111007e) (w 0x238a764c1170222 0x228a765c69b0d2e 0x1612766c4ff0a06 0x1a5c59049f993f2))) (q (q (w 0x1ac4359892e9d9f 0x24842b0891e9da3 0x1a445904ed39606 0x229c7378de09643) (w 0x24ac48088bd124e 0x3b562bb86829cdf 0x39c276bc311055d 0x1ae44964e718622)) (q (w 0xbdc157492d8d62 0x245a76dc3811db3 0x229a76ec9190ac2 0x23cc48088d116ee) (w 0x17340ae86829dbf 0x22c4736889a9dc3 0x1a4434a88e29dc7 0x24b649689309dcb)))) (q (q (q (w 0x3b9e12782470c01 0x9a496ced11259 0x3ba61ec8ed187b6 0x92c0ffc1ff02c9) (w 0x1a1455d4eeb851e 0x12865e284a09577 0x24aa776c25f11fd 0x3bbe77288e90d32)) (q (w 0x3bc647f8363119d 0x3bce00c801b0729 0x254277ac281144d 0x177465a4ef78336) (w 0x3be618782b0996b 0x1f9a77dc42708bd 0x1a3446a44a18942 0xbdc4364efd9246))) (q (q (w 0x383e70788d09dff 0xed477ece4d1df9 0x3c0e14082b29e03 0x24a2782c02507c1) (w 0xc9a783c9310d22 0x23ca784c271069e 0x10a42264f0b8c5e 0x4c46a4f0d8912)) (q (w 0x130c25c401391ee 0x2a461438a909e1f 0x387a6a2ca7f1a89 0x355c70f4f118036) (w 0x3c5669f82b49e27 0xcbc00e84890c0d 0x3c5e17a837d06fe 0x230278cc7291341)))))) (q (q (q (q (q (w 0x239c482892903d6 0xe041584f1b91ee 0x11e023800a9e3b 0x3c7e1ac83551191) (w 0x3bfa790c34f1e35 0xbec7814eff8502 0x3c9613b8caa9e47 0x1c6276dc2811db5)) (q (w 0xe047624f27849e 0x3ca603c889c9d8b 0x3c0a795cab511e9 0x3d415a4f2d85f2) (w 0x2ad44694f2f81e6 0x322c4564f31955e 0x3cce48e88d7120e 0x335a6fbcdf711a9))) (q (q (w 0x45c0134cd78c4e 0x3c561418f149e6b 0x3cde33f857b008d 0x1a0a79cc1fd0c0d) (w 0xa246604f3b8512 0x9041144cc187a6 0xc341584f3d848e 0x18bc31489269e7f)) (q (w 0x23d41d189029e83 0x23c41d188fe9e87 0x21bc65e80b29e8b 0xecc4734cbd816e) (w 0x115c2794f4791ee 0x3d2e1d988de9e93 0xb7416a82fb1a3d 0x2c1c6fe4d1f8d02)))) (q (q (q (w 0x37f61ce88e6960f 0x3d362bd81fb0c0d 0x3d3e47583a911b1 0x19527a8c181055d) (w 0x2e0c4714f538042 0x181a7aac62f11e6 0xaca7abc5ff0492 0xe7447e4f598612)) (q (w 0x3d7601b800a9eb7 0x3d7e0d0807d18dd 0x1974776ceed1175 0x3d6e7ad88de9ec3) (w 0xb723c7c78f02ed 0x2dba7b1c6810362 0xd8c4754b6f81ce 0x24046b388bc9ecb))) (q (q (w 0x22e45f088fc9ecf 0x32ac44b4f699146 0x3db653788a89ed7 0x13a27b7ca6f114d) (w 0x3d5437e4f7180ce 0x23cc1d189009eab 0x306e60d88f89ee7 0x23d27bac03f0015)) (q (w 0x3dca47acb9b14ce 0x2e6e3808f430c72 0x1bf2620cc4111d9 0x3d0e35e87e71826) (w 0x9a7bbceb10d05 0x3d944634f79810e 0x2b2c4754f659e3e 0x231e36c8f1f118e))))) (q (q (q (q (w 0x2b02585c19b1615 0x13c42674f7b8c5e 0x380670089c69efb 0xad4157831300dd) (w 0x3e0618382d69eff 0x162a790cf211209 0xe74471458b89fe 0x3bdc45b4f839202)) (q (w 0x5644364f85921e 0xa0417e8f030d06 0x241c63088e89f0f 0x230e47c892b1186) (w 0x23e6458877311b5 0xb52630cf5d19b5 0x230c4984f89836e 0x3e2e7ab86549187))) (q (q (w 0x237a0ffc1ff004d 0x22e447e89191bfe 0x59c2c44dff922e 0x9c0d281fe8b13) (w 0xad405482ae834b 0x7fe102834a8153 0x359e4818d67117d 0x696340867d0349)) (q (w 0x3e3648083a911c5 0x25ee359897b0dad 0x39be4958f8d1cdd 0x17327c7c1f902c9) (w 0x2d3a7c8c4b3096e 0x240a5a7ca670c52 0x1bf27c9c8e50752 0xa3c0ff4f959e82)))) (q (q (q (w 0x2d061478b4083ff 0x23927cbc5910d05 0x23827ccc9031422 0x3e627cdc8ff1422) (w 0x34fc1a14f9d94ce 0x1bdc2228e569f3f 0x23340b988b89caf 0x2e6e5cd86fc9f43)) (q (w 0x26f27d1cecf1f29 0x2d1c4404fa58a0e 0x237458588fa968f 0x3e9e47688b7121a) (w 0x2c14466868b119d 0x3ea610c8606960b 0x3c5414182171f3d 0x22e40cd88de9f3f))) (q (q (w 0x3eb65ce8c1a9f57 0x2a7d7c30d10d9 0x8227d8c56f0ae2 0x3ece5528349048e) (w 0x1bfa760c30b1d81 0xf4c0134fb59432 0xa247514fb787aa 0x1bf43178f8c9d47)) (q (w 0x18bc7124fb98e02 0x1ac449488e7120a 0x39747514fbb9f72 0xd6413883249f7b) (w 0x3f062b185b29f7f 0x34ea7e1c065056d 0x31827e2c59d0c1a 0x16a4159856f0ae2))))))) (q (q (q (q (q (q (w 0x2140054c618502 0x3a6e1aa8e9a9f8f 0x22427e4c07518dd 0xc44b44fcb90a2) (w 0x9dc7848a510202 0x294600d8e8892d3 0x2aea744c3c905ad 0x85c6d44fcd82e6)) (q (w 0xd0c0fe801c9b53 0xe0414083c1128e 0x3f4663686f69f9f 0x2eca7e9c49f0b65) (w 0xaba7eac57b051e 0x3f5e1bb81810506 0xd226d0c28b1b41 0xdf40fe8f390cfe))) (q (q (w 0x2d0e35c8b429fb3 0xd120fbc1f70685 0x46c6054fdb848e 0x3f7614783489817) (w 0xac27c7c28f1f1d 0x23da7efc0eb01da 0x5927bdc9051ef6 0x1944a44fe1840a)) (q (w 0x75a77cc6f71df2 0xeac5d84fe3834e 0x2f9635e8be49fcb 0x6fa418c6bd1062) (w 0x16127f3c24502b6 0x16162ac898b129a 0x13da7f4c04f1299 0x8bc32e4bd197a2)))) (q (q (q (w 0x211456386331b12 0x2dc0e982b6845f 0x3c7c6694feb861e 0xf647ea800a99a7) (w 0x3fb6096809c9e3f 0x22927f7c3dd0e35 0x3fb647f88e11fda 0x16de2db82c10f05)) (q (w 0x22027f8c2770fd1 0x1adc7df4d5f9abe 0x996132840c9f7f 0xada78ec3091e39) (w 0x2d27f9c30902f2 0xe527fac10d022e 0x36227fbc75b0432 0x3cc47954aa99552))) (q (q (w 0x2e662b08b989e57 0x3cc601180210ca1 0x3fe6467855911a1 0x3c127fdc39d1921) (w 0x2c7437b4f058046 0x3ffe0c28f2c9ffb 0x22a2800c12d1151 0x2a2444f50039922)) (q (w 0x23aa544c8fd1192 0x16a2802c8b314da 0x34d2803c61702fa 0x311269ac2570c66) (w 0x1adc1aa8d69073a 0x14ac6fc4c4584ee 0x3fa602a8fe89ad3 0x1e4804c2eb058d))))) (q (q (q (q (w 0x29b459986daa017 0x18e448e500d86aa 0x18e4489500f9232 0x383c46b5011921e) (w 0x3d2e7a588ee9c1f 0x297641b89bb14b9 0x1a0c66d85791eb9 0xbf45ca82811f0e)) (q (w 0x40563d3878ca027 0x1a418985071979 0x405e3938d6e997b 0x23f280ccee707cd) (w 0x406e35b88b91d36 0x21b2715ce2b0da9 0xa146eb501d9eba 0xe6c6a289509baf))) (q (q (w 0x35164c989c90326 0x163e2c9858f18c1 0x16a22c9c30d15d9 0x31860c38ebd1c62) (w 0x188a2a3c5710a8d 0x8c7a9501f892e 0x408631789249ea7 0x23da811c62f1261)) (q (w 0x9c43c54f219e42 0x1adc66988811196 0x25a2669c6970ab2 0x209468e4969873a) (w 0xb8c178889a904b 0x409e3a284cea04b 0x232a814cbc51875 0x1bca815c9090d1e)))) (q (q (q (w 0x2ca4464502d844a 0xac2817c8cf115e 0x40ce136903192ce 0x40d601c80e500dd) (w 0x40de17082e5113d 0x3fee13b82e91ff5 0x3fea81cc2fd0d4d 0x228c12c903b93ba)) (q (w 0x228c17488fd11be 0x9667ad88df11fa 0x3d6e44f839d1135 0x47281ec10d0275) (w 0x15bc2d1503f81de 0x30ec5e289eea083 0x3d5c6808606a087 0x2612823cf0d208b))) (q (q (w 0x71c284504982fe 0x40dc1748898a097 0x1594026872ca09b 0x1fa4268835d0ac6) (w 0xd7629589af1376 0x34f2827c99b1705 0x175445b4d3d82fe 0x414e20481e0a0a3)) (q (w 0x4e4988f070025 0x41565bb89dd15f5 0x238a82bc09f19b5 0x300c78450599ede) (w 0x1692601c3a31582 0x15b430585a3208e 0x232c61d88a0a08f 0x31fc463505b91f6)))))) (q (q (q (q (q (w 0xeac31e8704918f 0x4176318893c8c7b 0x417e31982350b69 0x18cc0cec19d0b69) (w 0x418e0928550a0c3 0x1a3c02a852d1831 0x307e3058c1ea0cb 0x2aba833cc090885)) (q (w 0x1a3c29586b718fe 0x41843964aaf84e2 0x31fe399874d127a 0x3412698c2271a61) (w 0x1bec5904d058852 0x369e3648da69643 0x3bd2747c2851d1d 0x1b3c0ff4ef585ee))) (q (q (w 0x2d063678b4083ff 0x4132803c571200d 0xc747d6504d87da 0x319e3648c669f5b) (w 0xff251bc6c5146d 0xa044a343fd8806 0x159e34a85668807 0x39024a3c6c71c59)) (q (w 0x15dc52f4e2d892e 0x39061428e7094bf 0x3f3a585c6991615 0x1b3c79c4e718d9e) (w 0x3c7e3238f1e9e73 0x2ff25a1c6911685 0xc745dc4bfd812e 0x2af62818abc9773)))) (q (q (q (w 0x38a26fdc5191bf5 0x1bbc73d4e298012 0x3cde33e8f369cf7 0x3bda671c68719c5) (w 0x6c7cf4ef78d32 0x2f1e3458bc69f3f 0x3f62543c699150d 0x1a4431e4fcf8d8e)) (q (w 0x21de72688768c7b 0x14a262ec28318b9 0x14b4403452989fe 0x391e00d8e46900f) (w 0x294a11ec6ef0479 0x845b446ef8d22 0x2da62bb8ee094a7 0x395a770c2831f65))) (q (q (w 0x1b1c77c4e578d92 0x8be2e8822e9df3 0x34d22c7c56b0b1d 0x1af46014d358ba2) (w 0x3ece27f90649807 0x33a6a8c6931aa1 0x2e9436a4e4f9c9e 0x3c5e3678f16974b)) (q (w 0x3e8a74dc6b71d35 0x1a447bd4fa38df6 0x30663478c189ef7 0x40ca412c2e11049) (w 0x1ae45b94fd98cd2 0x2a662b08a9896e7 0x1c02739c5771ce5 0x1a1c6b450339d9e))))) (q (q (q (q (w 0x35163488d449ad3 0x1dba2c2c68d0b09 0x1a644b4476f8d7e 0x2f7e3478bde92d3) (w 0x7d2741c69b1d05 0x1a6c6f841f58d36 0x2f4627f8bd09be3 0x207a5f5c68d17d5)) (q (w 0xde420145d38ba6 0x207e3638d2a8807 0x3a42695c6cb1bd9 0x15e479b4ded8c96) (w 0x338e27f8ce29d23 0x3f3a77bc5d51ded 0x8f45ac4f378c26 0x1bbe35c86ee847b))) (q (q (w 0x163a529c11b14a5 0x1aec6a8458f8b22 0x2d863438b609aa3 0x3c5a727c0051c9d) (w 0x1bec8194f178c16 0x403635b900c9f9f 0x262a0fac68f03e9 0x14b4268503382ea)) (q (w 0x29da296c68f00aa 0x3d8c341506188ae 0x3d8e013828b1d56 0x2462832cc2d0b09) (w 0x5b45f750698c4e 0x2fbe1708a970532 0x257a835c3191679 0x23a2534ca69184a)))) (q (q (q (w 0x37aa612c8ad14de 0x20fc5434deb879e 0x29ba836c5d11652 0x15a837c277202a) (w 0x1544396812d0ece 0x343c13f827d1a36 0x1e2c4178ce309a2 0x220444288091416)) (q (w 0x14ac34386b7138e 0x29e47fd507189fe 0x2294470907394de 0xac6538002a0eb) (w 0x338c26884f70a9e 0x22144048a0b105e 0xd5429586d91102 0x156433686670cde))) (q (q (w 0x41de27f85650ac6 0x7840ee823f037d 0x41ee0c28d3d20f3 0x1e41ae87bf058d) (w 0xd760cd86b705d6 0x2f4a3e4c52b0f91 0x23fa5e9c6bd04ee 0x1af4498507d8422)) (q (w 0x177c62d507f8d6e 0x420e7f48296a103 0x1bf41cd86251fa9 0x3d7c27950858e02) (w 0x282c65f8d1d058a 0x6ea7afc2e10f82 0x421e16b82dd060a 0xa2416b8df305b9)))))))))) (q (q (q (q (q (q (q (w 0x422612b865c9be7 0x9bc1d482e11571 0x42361448a64a117 0x1b7a094c1290aa1) (w 0x12fc297865b1666 0x197456d83f88a5f 0xd841d68fe495b7 0x19641fc83f706be)) (q (w 0x1966177812d0aaa 0x3f0634b84571f81 0xb52712ce251261 0x318c1044fe58512) (w 0x28448318afea11f 0x26a44178c2d1b0a 0x21ec44288091416 0x13fc64d8c8b1102))) (q (q (w 0x1e2a848c6b10a56 0x9cc00150938aae 0x61c032801ca12b 0xa0c69f8d410562) (w 0x177c1888e3aa12f 0x426e1899096a133 0x2ac284ec25f169d 0x5fc7f0509f8a56)) (q (w 0x187a850c56d0506 0x239a851c019002e 0x1bf435889051c4a 0x42967a087049c4b) (w 0x3682853c27b0e69 0x40046b350a987ae 0x9e43dc4d679206 0x20243c584cf04f6)))) (q (q (q (w 0x42ae0c28ed68f73 0x1422856caa71685 0x42c635290af862e 0x8f24adc95b09a1) (w 0x408457c50b396be 0x1d1453950b5924a 0x14602886d88e8b 0x1142541ca830dfd)) (q (w 0x89c1cc4451892a 0x42e612181dea16f 0x64285dc2250321 0x427445850bd8446) (w 0x3bda84ec8e511b6 0x3e14486483f907e 0x42945a18f92a17f 0x16aa7c9d0a51f1a))) (q (q (w 0xb8452450c18306 0xb8417388ae9493 0x431659488bca187 0x6ae14483d30355) (w 0x2482703c6eb1c0d 0x240a863c91f0dde 0x2cf2864c9010dde 0x414448650cb860a)) (q (w 0x23f452488cca0a3 0x177c188907aa19b 0x238458588baa19f 0xa3c5e650d191fe) (w 0x22dc6c088dc979b 0x3606485890d2022 0x374a7edcfdb0691 0x2c2c4734dd38ae2))))) (q (q (q (q (w 0x2c2e47b89051182 0x8f6394823d1971 0x2a1a807d00f122d 0x93430450d39086) (w 0x6400b8622a1ab 0x235410888cea1af 0x1c7286cc8d111ae 0xc645be50db878e)) (q (w 0x9bc1708050a1bb 0x169c11285a2a1bf 0x438e7a086fea1c3 0x41f2872d07d1201) (w 0x229283ecf8d0752 0x3ed2873c8a70422 0x1ec454b50e98d62 0x43ae0048c008f63))) (q (q (w 0x63a876c079113d 0x33bc1a550ef844a 0x43ce50b8b3aa1e3 0x242a14ec6b10539) (w 0x18bc54150f5945a 0x43e685190b6a1ef 0x43ee46d8ccf113d 0x24025e7c26f179d)) (q (w 0x175453650fd8422 0x44062b085e8a1ff 0x6aa881d0e71155 0x43f477841ab860a) (w 0x4046808890c9de3 0x172287ec1ab004d 0x1712882c5c7096a 0x1712883c4b1095a)))) (q (q (q (w 0x2de2884c5c91bbe 0x934329510b860a 0x2382886c5c90b8a 0x32e2887c8cf04de) (w 0x378448751118e52 0x445639489c0a227 0x3f2c5735117847a 0x1ae42ad8ae78bce)) (q (w 0x1ae45734fcb8c52 0x194e127865295cf 0x44244f489790b8d 0x446e0fc8348a233) (w 0x447625884ad14bd 0x243a5bac01916e9 0x2bec456511f8c52 0x2292890c8d711d2))) (q (q (w 0x448e46788e115f6 0x449612282490b8d 0x449e121823f0b8d 0x1712847d08f0695) (w 0x1bf2894c4b3096e 0x1a9a550c6b11542 0xa4484750afa15e 0x423a895c0210016)) (q (w 0x1f04524512d87d2 0x192422e85c4a25f 0x38461ec8e10a263 0x23f2899cfdf0271) (w 0x333c44e50fba1f6 0x21b289ac8ef11b2 0x10bc8844b0f961e 0x379c5955137a20e)))))) (q (q (q (q (q (w 0x113289cc1af060a 0x261460081890036 0x113622f91088313 0x1a0a321c6431a51) (w 0xc0c5ec4d29850e 0x1a240285109879a 0x3f5e1888fd680a3 0x182264bc507192d)) (q (w 0x180c89dc3b70b2a 0x415446a513d876e 0x23dc48288e71156 0x334e3428cd2a0ab) (w 0x433a68bd03b1a2d 0xe7482a513f801e 0x3b0a82ac8f711ce 0x1742754ec39376))) (q (q (w 0x9c6ef90b8a283 0x450e2e88d58a173 0x13a28a2c5d71ab1 0x451e09c80eb01de) (w 0x335a5aec83916b9 0xd8c86f46b38d66 0x28ae34c8a2a99af 0x225a86fc28b12dd)) (q (w 0xf74390514985da 0x453667782dca297 0x3a528a7ccef211d 0xa2c76a5151835e) (w 0x45561478ed4a2a7 0xd228abc57508bd 0xa0c78a8377042e 0xfd609583f4a2b3)))) (q (q (q (w 0x193a82ad0551209 0x154a435c86b1356 0x22ac12f8ffb13ba 0x26ae47388c111ee) (w 0x11246e989530d05 0x22da4eec56b12a7 0x3fee47d88dd192a 0x24128abd1570b95)) (q (w 0x17aa8adc8c114da 0x319c37a45eb8cde 0xe3e58e838e98cf 0x16928aec30f1c75) (w 0x270c00e86f70446 0x15c40be85a4a2bf 0x458600880ac82fb 0x41828b1c2fb05ad))) (q (q (w 0x155c34150618ac6 0x121c241854ea2cb 0x3f446368e448907 0x17ae2f585ec9c8b) (w 0x2722f6c56b1b69 0x7da04ec12d05d2 0x44c39042e987b2 0x357c36a4db59e62)) (q (w 0x218447f4d5f8ab2 0x459e45288bb1dda 0xf740d8828b05b9 0x45a61048c588363) (w 0x9475b85732231 0xe3c378516b8042 0x1cc27a438f8dea 0xbf41408e8ca2db))))) (q (q (q (q (w 0x2ed65da88fe9d1b 0x45be44b90731161 0x96647782591235 0x2aea838d07720e1) (w 0x33d621e85d719ea 0xe0411380ed072d 0xe5e20784151cba 0x45c62b985dd0c85)) (q (w 0x35a2745c69d1d15 0x4b44504d698d36 0x458e0439162a2e7 0x458a8bac1af1d69) (w 0xc8c3b951638502 0x9c4360839f03da 0x6846c44323869e 0x196c6538d108d83))) (q (q (w 0x85c1044ca78cba 0x36e06d8e08a2ef 0x2a1a704c57710d9 0x56c0dc5179908a) (w 0x1b0631986c0a2f7 0x26bc3d99083099d 0x3b7e7c18edea107 0x3c227c1d0cd11bd)) (q (w 0xb9402850cd8f9a 0x45f634d88dc80a3 0x246a8bfcf2f1efd 0x23e4462501ba036) (w 0x23dc6fe89aa91f3 0x37f62ee8a629357 0x1c628c0c56b1d7d 0xf5c38e51838c96)))) (q (q (q (w 0x461e4dd8ba4a30b 0x292e5268cf51495 0x452a526c5db18b5 0x61c2d24cf58c8e) (w 0x462674d88b6a297 0x27e62ad89f914cd 0x5fc70f848b0039 0x15b463a85a9030e)) (q (w 0x940108e62a317 0x5845d38e191cc7 0x4728c6c6cb0c12 0x269a8c7c70f0e22) (w 0x330c64f51918d12 0x1ed43e08747052e 0xea464d8e85110e 0xfca64dc3630d12))) (q (q (w 0x330e1b1825f1992 0x1822664c681185d 0x19fc5808601091a 0x13ca580c1610cf6) (w 0x1e5c398801f08aa 0x2ac23cbc1a30f26 0x89400e4e858a3a 0xa0c1588d4100d6)) (q (w 0xe1439486f29a83 0x66c4b98a86a327 0x392405b497385ce 0x392603583130a0e) (w 0x2eba8cacdbd0022 0x131c0055197861a 0xe7c2a95199898a 0x6bc6f3425384a6))))))) (q (q (q (q (w 0x2cae33d86771656 0x728cdc0070121 0x77a8cec3811d72 0x14ea0d6c1ad04c6) (w 0x31f448d4263892e 0x467e02d800a98fb 0x468633f86810871 0x27c449b83cb12f1)) (q (w 0x422d49798ad6 0x1fdc27b84f315fe 0x4642a240018e7a 0x1fde60e90d48e7b) (w 0x3a5286acff52265 0x6bc1c185dd0146 0x177489c51a39976 0x2da8d3c573234b))) (q (q (w 0x74c16a840721aa 0x141c6dd86ab039a 0xc1c639877f00d2 0x177435350d58502) (w 0x46ae6988e78a353 0x46b628e85191235 0x1e3a8d7c5191229 0x19740a0820f0386)) (q (w 0x147c09441c39316 0x5cc2eb8c508253 0x147e0b38294841f 0x1e3e2d1869d0df1) (w 0x728d8c1531741 0x3bc64651b3830e 0x141c05b80b309de 0x141c2639140991b)))) (q (q (q (w 0x46d63468298a283 0x446a8dbcf510039 0x30ec46c511b851e 0x46e6462889b11b6) (w 0x1fe28ddcfdb07d1 0x1a5446d88d90c52 0x23aa3fccf9d1f32 0x1a5464f82c30766)) (q (w 0x22543e087472372 0x1fe658387f9111e 0x28441d4912f111d 0x44be1a686da9f33) (w 0x32c66318cb10689 0x388c49890230df9 0x46f61aa86daa373 0x46fe189913322c1))) (w 0xb228e0cccd1221 0x164cb971e52 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6936876269128998013175313805328408),(1,3689691126251171102738),(6,6937317024745069711352056777146409),(9,628949710769948943691168055412),(10,224855228514332),(15,222656339492894),(26,15827531609519291531283),(35,63475763668198435427893396),(40,2535603285633552143932917880659988),(44,4612100382032457539620),(54,65289853518029061671288978),(56,954879131560116373),(65,873787398823288983),(74,127243796468509256106385433),(75,1153060608600219861),(76,3136239260595223175193),(77,1751959085563527186),(78,10330573033782376603668),(84,8006733704237640089753),(109,792306108288846555724913164332),(110,12544308436063486451741),(111,1585315451708350485),(127,1585317652275388447),(130,115465033918167734322659359),(131,15975159608603635302422),(147,96718677547953526690521113),(148,193519952306201),(160,13134604255219358687267),(168,139103993241793),(177,1067481769782395051),(180,71335072983978957992378532),(190,1062977070777606307),(196,574473397570472576175874310306),(202,1062977070912282820),(203,108203214782563847118331939),(206,886400735498763035597200547875),(210,63778437885496107359035550),(213,102816619552937),(214,70126220802706440843501704),(216,1148518522038804630),(225,500954797106465739242539988556994245353500),(227,140753059111065),(231,633895727164406250445278077088),(245,3800322046149255421993),(249,229256563482677),(250,36876037982435669967298613),(251,75564874335441879278411949),(255,1058450378587398298),(263,15532613406614914244649),(264,69827377815653),(265,128452316392185424108691497),(278,1342104578082299938),(279,1914094719731540015),(282,11806208974138999431207),(283,38386272807148185243189276),(285,128452426897000134244384806),(286,1139516821349032104),(297,11806208973588639588377),(298,111225234156640653428375580),(300,76170148920002286107951188),(301,1657385142991560745),(304,104465887043750),(305,130306960687260),(306,58337681405931763935813792),(330,11363464596172608667668),(334,4686036009554618597436),(335,140753059193015),(356,767579045015889507946433273894),(360,71939609680754869964038323),(372,77078245219249010892988589),(378,1139539913710731452),(383,1040437629345521833),(384,869297544701878422),(401,3947895998188773302313),(404,209463139827792),(427,2892097),(430,170160791926421615512003436141524017291289),(435,36876591411788274305744937),(437,25703719028),(448,112163139592373),(449,8523224525002509721750),(451,139101912703165),(452,1139541013222138045),(455,5192923331761203860032088981323956),(456,1135012671898730676),(457,3187019),(459,633901471185425953764293410992),(471,1765453939111059511),(472,8449581664444295094420),(474,9371756729744275439675),(475,15302484165),(478,23576414949485369715179550),(484,113262651236535),(497,1144019871287689398),(498,193528878268448),(501,9372022478411073536182),(506,11806208975238779568157),(510,9334921801040624099485),(513,869297544702107805),(515,9482495752530923241638),(521,97318323159207),(544,178126521458757),(550,8560329705973794488478),(552,130307430449349),(577,193519952699461),(592,38388006990243397802205209),(595,1031441426213814467),(596,15495760461860801429574),(612,14228807843),(637,3246942239186923864089),(642,1531292598487392281),(655,11363937476332707291156),(660,23623016525),(662,1531272257522278429),(663,4612181471566171217973),(664,4686004455216343588905),(665,14020088513050675159117),(668,16913244372),(670,139654017663206),(673,2080991),(675,1126025815018348707),(681,11806208975237974138905),(691,11437553315291949621270),(706,881444743842984925566052040722),(708,1603372184033337412),(709,31435797993686594593783844),(710,108203214782563847118823494),(711,70428378623756191166537896),(713,140202229637301),(714,15906660549),(731,562205955580947877184268593825889521164311),(745,7220825052122675318838446948319250),(757,1630363545428901930),(758,9408879935013969682610),(769,1071986469458493610),(770,1135033556780425301),(780,138554371817700),(781,9335124487216333217962),(784,1135037413930598557),(798,1720444883556638767),(801,8671014676765800259753),(806,112161730027669),(807,1603340297994412073),(809,1144045712696787135),(812,871606506408422804928934092825),(826,15938536383718563266610),(857,37782879934619926011486249),(864,108203214755541699464192047),(879,1711436584052072501),(883,13020602547),(887,572015983528304678),(918,213859441066002),(919,27808430067875769167003673),(920,216058464321554),(921,216059135492124),(922,218257487577106),(923,126035018231867611479334962),(924,222655534088210),(925,220457182003228),(926,14966964375),(927,20273120547288536370527401496795299881),(928,4612140914429103874089),(929,3481957),(930,2474746160557239886507032508252185),(931,3547457),(932,227057674960958),(933,3252489),(934,213310356422684),(935,32341643704562092886704156),(936,217708402933788),(937,69293757475229772199010210761260154901),(938,222656205258780),(939,15495544262687186960406),(940,213860246470686),(941,75566645434563579096678556),(942,217708537167902),(943,15347970310097510547478),(944,93091568047714663261380649),(945,869297544769216676),(946,15495535264284964896804),(948,2804202369217804386331),(949,140751985369241),(950,12415664182),(951,126941159077133091793756210),(953,11806208975238712434729),(954,3449113),(955,3547417),(956,3186971),(959,140751784042649),(960,15643388478539210440754),(961,15237560108917600305202),(963,130857387729094),(964,23576414872910430543773720),(965,15532708014096953131058),(966,15790962431128886853682),(967,626468994951386402455868178620),(970,3252519),(971,56826890396704750543277495733033615378),(973,6896266883173733652932181782749237),(974,3547433),(975,3186987),(976,3219755),(979,3514711),(980,3514715),(981,3547451),(982,3383643),(983,15385134061506269716515),(984,124523639357698870430048292),(985,3416373),(986,3449141),(988,573101471308897359479866284337387249770551),(989,3547445),(990,2924855),(992,3449143),(995,3547447),(996,1878069772278464597),(997,3383611),(998,3416379),(1001,3416411),(1004,140751985352857),(1005,12886352043),(1011,1720444884563271739),(1012,15385134061507276718130),(1014,3219781),(1015,3252549),(1017,3187015),(1018,3252551),(1019,619041052373430647621349114023),(1020,38883813559921397783624165781345337382),(1021,3219787),(1023,10441334570166161858626),(1024,32039412254177979615510556),(1025,1139515171880214682),(1027,46733606690845),(1028,3449173),(1030,1040457421158785193),(1031,4650170900444703278973109591625411916160270354),(1032,2810177),(1034,231455117213718),(1036,1612358492500041798),(1038,31133566367625808347283497),(1039,1153060608600146101),(1041,22951682073),(1042,292173496603584993958035849254),(1046,3023201),(1047,3514721),(1048,38387748726843908242759733),(1051,3416421),(1052,3449189),(1053,93091568025199964062130212),(1055,1661887093284462633),(1057,3449191),(1058,3481959),(1061,3383659),(1062,3416427),(1064,3481963),(1067,98967523492005),(1071,1067481766225600674),(1072,11806208974138462511129),(1075,9224444022773874507949),(1076,302077016844076556262427672617),(1077,3948058131074296225833),(1078,68915560935102388437794964),(1079,8412674665499403288723),(1080,115154538272362964561076249),(1081,572020931531956274),(1082,623997346445266223230250221770),(1083,14020552415698735562811),(1084,76171551079744411008540867),(1086,309521886338780708079892103216),(1087,1126024165952209043),(1092,3137905),(1093,1126024165952233619),(1121,628949710769975968588407046270),(1123,31905244872720457736527122280273903666),(1146,14094366416893698367606),(1148,792339660297410461262166843446),(1174,139654890078331),(1177,6789217068525546659988),(1178,8449581680390569484436),(1179,1040457421293019305),(1180,9224444023324234260675),(1181,1711436586065240109),(1182,215509513912350),(1183,2877989338365145890834),(1184,14020088513049668362293),(1185,1720444884026351671),(1186,8560329690579088072873),(1187,9335124487216131555484),(1188,139104127639708),(1189,3383607),(1190,30528513202539431115063314),(1191,2804202360970796040210),(1192,13208400240362920927270),(1193,75566313352630710262341819),(1194,13020651699),(1195,1139541013624758459),(1196,71335072983970160288563362),(1197,14130728428601732669460),(1198,1126029114962755762),(1199,414377898653687833),(1200,767558491468922935149192429609),(1201,11437553318590417354777),(1202,75566018042581648525205658),(1203,12544457070244822450261),(1204,427446162912244386470158854985494244532263),(1205,2941239),(1206,3800380596242677555223),(1207,1126025815018324131),(1208,1153060609606656203),(1209,2231322579063310815410740550508580),(1210,304566498924727128411840356393),(1211,1711436586065338421),(1212,70126220964840976305021097),(1213,37783212003037051785543722),(1214,13355992209000575574090),(1215,1040444776640749731),(1216,13355992209000575574058),(1217,1071985917487964323),(1218,8560320698774942400676),(1219,2711877),(1220,76171551066228664860909738),(1221,13134604255219493412900),(1222,9445872513899807940789),(1223,3383655),(1224,11363649243757330849812),(1225,100617462005910),(1226,1540295950659682383),(1227,188023401283663),(1228,11806488200064876847145),(1229,3137879),(1230,1153060608600219836),(1231,140752992379096),(1232,140751985451191),(1233,1148557009039884481),(1234,139103791751351),(1235,208915598835772),(1236,3383679),(1237,76169189644264559319416897),(1238,127557845819561),(1239,3416405),(1240,139102718009528),(1241,869299193969549462),(1242,1148524020402397338),(1243,140753059193013),(1244,3137845),(1245,3416445),(1246,8117540287063797440665),(1247,140752857866409),(1248,140752992084137),(1249,139104127590556),(1250,11400637341586013569074),(1251,14020088509750529499195),(1252,104465887043734),(1253,1031441425878057116),(1254,869297544769233046),(1255,972894631594852509),(1256,77380587377136758183862432),(1257,1860056473280381007),(1258,1153060608599883932),(1259,15638241382),(1260,1148521271623344282),(1261,292768064666525721),(1262,75566387153117803982659771),(1263,140751985451189),(1264,945892580172179116144431136847),(1265,8117526774614708166811),(1266,140751985369269),(1267,193522435817504),(1268,113262516822174),(1269,3137889),(1270,9445881521098727342287),(1271,210015244730430),(1272,8781695141208057634985),(1273,9298131907781208932548),(1274,3121493),(1275,1148524020133961878),(1276,38387748726842259378315332),(1277,9445872513898734166197),(1278,127557845835957),(1279,100617461874751),(1280,71939794188723605458084010),(1281,210019539738746),(1282,2080887),(1283,1126029114828538034),(1284,3383639),(1285,3449175),(1286,210564396286022),(1287,4686022498753857503294),(1288,1720444884831707191),(1289,1603338098971156521),(1290,5213205735924504865740070982402244),(1291,3137917),(1292,1724947384947867740),(1293,828762948695810071),(1294,140753059094681),(1295,112162870960284),(1296,15532680984801600880676),(1297,70124818809618394554597512),(1298,210015244263479),(1299,9334921797192333541524),(1300,1148557008100139191),(1301,108205059456970668183699511),(1302,126455112343653),(1303,9445872513898734166173),(1304,1044962122512498852),(1305,15302197353),(1306,121510263562434),(1307,1148557008100188353),(1308,9445872513899808071852),(1309,7121298996998348021926),(1310,70126220762173494508462216),(1311,70126220802705891154796680),(1312,3947941025937434574866),(1313,1558304301116776491),(1314,11806208973589176557600),(1315,11806208971939909074975),(1316,93696104744503220824875030),(1317,59153181400863644520283000321853325330),(1318,8707903660214080413865),(1319,140751784124569),(1320,69219341984065531151794349),(1321,75566497806546353012359327),(1322,103366375415972),(1323,93696104744501571624558614),(1324,3023205),(1325,1153061708312854715),(1326,1032497610030232486351093956709),(1327,1071983718196240547),(1328,208915598884980),(1329,140753059094697),(1330,824256599686430870),(1331,210015244697707),(1332,77380587633784203992539161),(1333,8560329682332281020552),(1334,1657385142991724585),(1335,188022394380313),(1336,75566202501015186701631644),(1337,1531274456545533977),(1338,93091014622876103306715156),(1339,36876591452319024033611826),(1340,2810167),(1341,9224444023324234539210),(1342,14130728428601732669508),(1343,3137895),(1344,3137847),(1345,2576168112700718018210119968768038),(1346,38387896071083227223572518),(1347,108202919607636519910039593),(1348,6247507102536452345763377940152356),(1349,193520221036569),(1350,1585317652074078233),(1351,619042261631404247767808622746),(1352,959370086870974611),(1353,61150978811081677047066368205723729968),(1354,190225914478684),(1355,93091568047718511887687716),(1356,35667591805199002915881010),(1357,196271349350507),(1358,37783433390979287056089120),(1359,1715941285204770926),(1360,38388006990271438771683388),(1361,65289853400927223680278664),(1362,9224227824150620053658),(1363,210564396285974),(1364,115154538245347964873383974),(1365,1720444884832141415),(1366,2892119),(1367,4612217497065192120373),(1368,414379548592234521),(1369,208915598835804),(1370,1711436585663029340),(1371,210562651455520),(1372,767553957074780194301421215794),(1373,13134644789265474297892),(1374,572024777003687961),(1375,4686022498755334045766),(1376,14093884494345342033979),(1377,194071721869382),(1378,1126024165750956213),(1379,3481969),(1380,1153061709319880926),(1381,14020088513049064382517),(1382,1071983720276967590),(1383,1058470171340398770),(1384,1058471820607840434),(1385,828762948696850495),(1386,9224435015574619766895),(1387,1616862093402620014),(1388,15237506059673549897787),(1389,33249297254936598777561120),(1390,76471605598141849628164254),(1391,197370256752710),(1392,4058752127208774107206),(1393,1126024165750923445),(1394,9224412494276874133685),(1395,38387748699820661211217982),(1396,7859159753297432559763),(1397,2535603293492750608089669339357206),(1398,140202229637304),(1399,9445881521098995851486),(1400,4612167954170957701188),(1401,1603345245931348036),(1402,1657381842846228521),(1403,1711437685778710620),(1404,210015244755054),(1405,1396149973036736537),(1406,140204713033950),(1407,23576045938027306682605586),(1408,1071985917756334243),(1409,128658296316003),(1410,125358554120309),(1411,102266796671027),(1412,93696104744501571624558630),(1413,767598993767958985977455673447),(1414,869295345343127705),(1415,4624914331826504083257258937614482),(1416,1531287651155091524),(1417,923343489412317364),(1418,12988048123841177313312),(1419,139103053717676),(1420,1076488965346123938),(1421,15495828038947439312925),(1422,130307833233565),(1423,1040435979809480854),(1424,15436079223),(1425,17047142519),(1426,115459500160690985425125494),(1427,11585127268431583174682),(1428,1657385142790397993),(1429,9261310487121687404713),(1430,1612358492500041766),(1431,881511235242692595684165124132),(1432,71939757254703061325463722),(1433,3121521),(1434,37783433390989183734644796),(1435,37783433390989183734480944),(1436,122609372348567),(1437,1711437685778710588),(1438,140752857792681),(1439,1148548761762881719),(1440,1058450378654703779),(1441,210015244607591),(1442,13208364209916567019555),(1443,115154796472741747224911913),(1444,1765480878152605755),(1445,954846689523851287),(1446,25502392436),(1447,572022031043592240),(1448,1071984270166999111),(1449,5071181814282216413693064733098146),(1450,9224227824150619938979),(1451,125356406562981),(1452,139104060186811),(1453,1026937270186041428),(1454,1896084169512755236),(1455,77379406835057286410895529),(1456,572025878059065414),(1457,12655029451596168396860),(1458,75566645439072129009705165),(1459,9335110951675620638893),(1460,9224444020573777477795),(1461,75566018042582198885171357),(1462,9224444022774277382349),(1463,9445602264933326889115),(1464,1139541013624791229),(1465,38387748686306561579532329),(1466,1135019818925662388),(1467,11806208975238712434713),(1468,8523251548799699968169),(1469,819747501359243321),(1470,125908578402473),(1471,1711437685778292789),(1472,1148547113099608242),(1473,210015244214327),(1474,68915708522567426532245652),(1475,1071984270166769859),(1476,9445881521095438426258),(1477,103669742715787666243502102),(1478,4538295389689775177750),(1479,122605748281490),(1480,1126029113754673330),(1481,98966449619093),(1482,1126029113553232035),(1483,93696104730990772742447142),(1484,1630370142498906186),(1485,945856920660845053127605305462),(1486,864791192536604731),(1487,115460902140264387829555322),(1488,1044962122311155878),(1489,8338932739496235008195),(1490,14020579440595034865756),(1491,71939757146614470708412578),(1492,75566534713565092133683362),(1493,9335083942723850772644),(1494,122606352302232),(1495,7859182271295569412253),(1496,364816861537484828),(1497,71939757254703061325463715),(1498,1026926279431888960),(1499,96718677547955176495046704),(1500,1720475121737015355),(1501,14094177265709348806774),(1502,193519952699424),(1503,454917993223741458),(1504,23220150301),(1505,11806208975238779543593),(1506,3137857),(1507,1531279404549447757),(1508,38387896071086526094024729),(1509,459408398442840082),(1510,1126029113553281187),(1511,115759148765143262889959477),(1512,7140254967138965451719742316576792),(1513,4686004483256507392055),(1514,6896269359053812223692731379671093),(1515,1153060607123529834),(1516,69520245219352135603650710),(1517,140751716941976),(1518,13134604254669602922537),(1519,948298946683981548703988490290),(1520,1441187618913329177),(1521,856730073757130737513176973404),(1522,126035202699308347970510901),(1523,139652204781652),(1524,1274554981986754578),(1525,4650170900444703278971900186190451370537222171),(1526,1531287650886656020),(1527,28135200099329430420378007139351115311982412234770),(1528,1544804499364692078),(1529,1736793),(1530,9445872513899808063691),(1531,8560320698774942179491),(1532,574473397570472569578401890471),(1533,121510263619773),(1534,1153060608600244453),(1535,2679109),(1536,70126147164355531113824418),(1537,38387748699797568849616922),(1538,127243944051482240654024754),(1539,13134550210372348321833),(1540,202317522337869),(1541,9445737374571684036767),(1542,756688303973269527),(1543,11806208973589243666463),(1544,106115287662616),(1545,1035933475935215680),(1546,126035018231867608928903218),(1547,302093037177424473629816930340),(1548,227807566732758231721431154708),(1549,9371810782839703584831),(1550,102266125508775),(1551,1139539913912131748),(1552,216060813664274),(1553,1153060609606778941),(1554,12618716960788445118552),(1555,1035926878865449012),(1556,1053941275630002228),(1557,1053968768722395188),(1558,12544200349672429494291),(1559,8449599696438547857603),(1560,1540295949652549651),(1561,1540295949652500499),(1562,14564368408),(1563,1126029113553248419),(1564,209463139827744),(1565,11806488200064876847129),(1566,619041354937035039792900145317),(1567,5071186779644301834546367811715240),(1568,105565599555647),(1569,17249050688),(1570,4612208471722250657818),(1571,2892123),(1572,188026622754904),(1573,65289078637663483025604744),(1574,209465153126474),(1575,69218973125759544814043284),(1576,127243279892103603696345124),(1577,1040432130579267720),(1578,93696104703966975552249878),(1579,302093037177424473629817077810),(1580,1148521271623344298),(1581,8707908163813707784361),(1582,619041657131425310270664491162),(1583,1342104577746755623),(1584,8449491592453157134484),(1585,9224227823600260194458),(1586,208915598581820),(1587,77380587633858431631794363),(1588,11474424317880851775538),(1589,633901773896640339969205616844),(1590,139101912670389),(1591,3800349060048760324114),(1592,7859159753297432559769),(1593,959370086871089305),(1594,130307900350620),(1595,122608432717980),(1596,279253966913945625),(1597,581901641568073349944506171554),(1598,12987642851554176466976),(1599,3991994021096221501342555311041302974355963922),(1600,30528513202534483111411730),(1601,231455117213766),(1602,1148555358832697531),(1603,16040845470),(1604,9445881521098190209182),(1605,414377899324776473),(1606,64382531882948191491096712),(1607,65289078637662383513960584),(1608,11437260579666835947545),(1609,4685765759488022167590),(1610,11806208974139200823337),(1611,140751783927961),(1612,70124781916129697379680392),(1613,2576175532481275669007898214023209),(1614,6247269388124490262111353099927588),(1615,93696436785893249061896230),(1616,1062978720179380399),(1617,103915862737067),(1618,1720506457818841150),(1619,500952138650474169410240706564168744157212),(1620,131403519197352),(1621,36876517624813079113383977),(1622,75564985024913520991813802),(1623,1540295949652779039),(1624,5111786248175313583494465213120661),(1625,7748737198666924129055113772712028),(1626,589329887152247247434874732706),(1627,2892087),(1628,1153060607593291963),(1629,127008090030249),(1630,68916630850763912486527112),(1631,1396151622304178207),(1632,5071181814584447868599470671544474),(1633,309521885453336992541565165609),(1634,9372022455321329320094),(1635,619041354937053067384743846050),(1636,8449599696438547734707),(1637,75566534551415712392798362),(1638,1531292598688981012),(1639,188022193053721),(1640,1139513522209980564),(1641,7084360440963784286267),(1642,3121473),(1643,309521886338902306918762979348),(1644,1153061709319880894),(1645,69520023853916902279889046),(1646,105565935509676),(1647,188025011896342),(1648,139103791751352),(1649,186925366026308),(1650,140203303379128),(1651,210015244697662),(1652,15975173134245991538710),(1653,855784546461073431),(1654,93091014645394101443600404),(1655,10403119255),(1656,1153061708111863998),(1657,68915708509054978382643348),(1658,9408965506706229878959),(1659,1540295949652582425),(1660,1071985919434211494),(1661,121508853932178),(1662,121506840690840),(1663,1130506872912519316),(1664,102266259726501),(1665,105565801291950),(1666,13826089157),(1667,210015244697710),(1668,130307430326466),(1669,9224367436838580076701),(1670,1747451636101980226),(1671,1540295949652893763),(1672,2878034384807786692636),(1673,569510453373624978173438951476),(1674,767592343199653063989620260905),(1675,562985691509088281),(1676,7785354762053322211474),(1677,1585315453050822685),(1678,93696104744503220824875046),(1679,8228198220861722239142),(1680,959366237036699797),(1681,5111756551216446610158013136617644),(1682,140203236270249),(1683,1148557008704118959),(1684,1126024165750907027),(1685,1153061708111470767),(1686,9445872513899807858861),(1687,7859159754946901352601),(1688,15906611389),(1689,1062975419295498403),(1690,37783433332437438159093807),(1691,3137883),(1692,127008090005673),(1693,8744675526429528965284),(1694,1044961019980849315),(1695,112162871140533),(1696,71636714043979869497786549),(1697,1062978718233223331),(1698,55315034644333737875931239),(1699,1139515171880214698),(1700,7121289989799294681236),(1701,65288783480752204265234568),(1702,137454121312403),(1703,619027450555939877247706792103),(1704,572020930927640626),(1705,2474746160557239751383100902752281),(1706,1148547113099509926),(1707,125359560949957),(1708,37783433336941040001318980),(1709,13245334269154263154750),(1710,1711436585663029333),(1711,20771662180299868196784403212772540486),(1712,8560081976655388672039),(1713,64079857656643871470452887),(1714,1126024164878606514),(1715,792352354387397244354023620664),(1716,4612235511463701569586),(1717,1724947384947671125),(1718,140752992379064),(1719,9445881521098123124919),(1720,1657385142991724589),(1721,8670825501939333505178),(1722,12544673243026936209428),(1723,93091568025198314727579668),(1724,1544804499364257847),(1725,572005535550201881),(1726,574473093789347045242760929416),(1727,1724948484660822108),(1728,628944270603949830143743090753),(1729,1026915284316119205),(1730,188025011871766),(1731,4624948992938567546805386831249571),(1732,108203214782563847118823462),(1733,208915733127253),(1734,9371756729744879419451),(1735,572013784303386662),(1736,878300893853974677),(1737,8412706208291128705172),(1738,13826056355),(1739,93696104703966975753502742),(1740,1148557007965921461),(1741,1153047963746369704),(1742,9445881521099196866747),(1743,25502392421),(1744,855785096552456355),(1745,15385107025613982179396),(1746,75566645439072129009541283),(1747,1139540462862295221),(1748,125355802558629),(1749,1914087021606346793),(1750,140202028310681),(1751,127008962707640),(1752,819753550150434983),(1753,93696437024588977114882086),(1754,77078245426438236204687515),(1755,127557644394649),(1756,6678523088336269287572),(1757,7859128224800700661913),(1758,125908376952985),(1759,11806479192865622122537),(1760,1126024165885100195),(1761,25502392405),(1762,810737553594581141),(1763,1148520721666203814),(1764,116012302827723),(1765,1153049062520029365),(1766,193522435817552),(1767,210562651455568),(1768,1139548160517701825),(1769,1126025815018397859),(1770,93091900318798168434581540),(1771,8449563650047194980504),(1772,828761849184362517),(1773,93696437024585678647124006),(1774,25636626494),(1775,131405465313438),(1776,25636626539),(1777,14094177263506634489915),(1778,15385039471619571621956),(1779,574474002033287802400930152614),(1780,1076488969238724799),(1781,9445881521098995540143),(1782,9408884439713913954479),(1783,1076482920313839767),(1784,2474741204868073799700546520014898),(1785,619039539887923000384047759510),(1786,7084410014100092207255),(1787,623991300118846993629502046260),(1788,37783433399999681121714226),(1789,23623016528),(1790,140752991985833),(1791,4746653363752714963177260807135316),(1792,38388006990271437563502651),(1793,4686036009554618622011),(1794,314473646569938915446151954482),(1795,4036784733249144069298292252220614951111057506),(1796,571997215297214292179675316372),(1797,4686036008454704562231),(1798,11806479192865823457325),(1799,9371999958213174616116),(1800,9408965504507206656175),(1801,107212988154007),(1802,1071983720075174054),(1803,13691871431),(1804,860289794953273506),(1805,619041959436878867652291281068),(1806,1126029113687449763),(1807,619041354937035039793302831266),(1808,1523835),(1809,17047715963),(1810,945862966101599863317675819118),(1811,1076460377775333538),(1812,70126220825230486764150952),(1813,37783433390989183734743120),(1814,1067481769380061356),(1815,1445724207647825979),(1816,1067454278904684692),(1817,9298154414233064259756),(1818,9298154414233064259749),(1819,6198678034646481461301),(1820,8744644001232137371812),(1821,70126147164348934111248553),(1822,1067470223769706644),(1823,1067477920552427668),(1824,103366241099939),(1825,5192928283520327812727933097984150),(1826,626473225859614559696311394452),(1827,77380587633836988806045844),(1828,959366236969574536),(1829,75566018033574449270571154),(1830,125356406186101),(1831,76473782381494341534449819),(1832,7121285486749557342374),(1833,9408879925118163730598),(1834,9445872513899338367163),(1835,626468994619286449688080244892),(1836,139101912670395),(1837,76473265985269513026232484),(1838,112163139592379),(1839,7859263338287885222045),(1840,619027752787394778705708679314),(1841,1148555359906414767),(1842,9445872513896586518699),(1843,1058459173606678686),(1844,208915598884924),(1845,2474746156628341531612446357602345),(1846,1441187619047546905),(1847,628944270603787700557157957734),(1848,8670888555082895777973),(1849,75566645443575728972800163),(1850,9408879931163934122159),(1851,1139534964633067698),(1852,9445872513899808071861),(1853,76473302896780855383597245),(1854,292766965087789081),(1855,9445768919010059288729),(1856,8781708641010212880551),(1857,8539196535569588030687157965742130),(1858,562998336295460889),(1859,6936804533563976556697),(1860,7600927854263769907350),(1861,77682080921732974277501078),(1862,1148544910854889647),(1863,1031425481885638804),(1864,1058470717337813140),(1865,97318457376933),(1866,70124781916130796891324552),(1867,37783211800350326924967961),(1868,1040432131384615062),(1869,37783212003035400303501353),(1870,1040435979809628329),(1871,131407411994782),(1872,8338874186103271219275),(1873,9224241334949502181530),(1874,9408668240539762811033),(1875,1148557008368713906),(1876,8117526774614708134039),(1877,140201558532279),(1878,186922681409561),(1879,77380661434362019100459201),(1880,13020618931),(1881,860287595661549730),(1882,1071983720276500646),(1883,1148547113099706558),(1884,6936804533563641110676),(1885,70126147164364328146378915),(1886,1022418282630906004),(1887,1126024165751013557),(1888,7527140876319328665753),(1889,209462871121945),(1890,8449527626197978390676),(1891,12215083159),(1892,9224214307853038772375),(1893,15436529783),(1894,14228324441),(1895,17047535735),(1896,1148531167496462510),(1897,128658297356387),(1898,1126026914529951907),(1899,846776247694729380),(1900,7121289989799294681252),(1901,918840439138066596),(1902,1053968770869780564),(1903,6490940583621908160641292777078843),(1904,619040748739955637618738479258),(1905,96720780940701468897820726),(1906,126456052047991),(1907,9224435015574619676847),(1908,140201558532283),(1909,8338788611661627687075),(1910,1026926279431847985),(1911,139653413257335),(1912,569521333927353402381327401021),(1913,1135019818925662394),(1914,1139516820879220884),(1915,1612347497383387177),(1916,626468692387718947242868285593),(1917,13826056389),(1918,138553767395445),(1919,68915892985504563731906708),(1920,76776087731461784570085435),(1921,828762948898160788),(1922,932350688801276086),(1923,1144052859253260407),(1924,94905178138070439944429594),(1925,1035930177400332346),(1926,14228742341),(1927,8781650092016168157382),(1928,619041354937035041443644129442),(1929,41543162098845817585492202763215798434),(1930,918837140468826260),(1931,626468692719931498797232283835),(1932,139102718009527),(1933,623991300118846993628696379452),(1934,7527140876319328641172),(1935,9408897930169482076306),(1936,623991300118846993628696379445),(1937,824258248618221716),(1938,36876517624813079381860393),(1939,9445881521098123108527),(1940,837753097467387927),(1941,114856586777384762794213468),(1942,824258248953856148),(1943,995395035397914781),(1944,131407344877727),(1945,76774611829806300146942044),(1946,113262516879511),(1947,9335110958272690364570),(1948,8707921672961711890605),(1949,1126024165750956215),(1950,8707723493685574607012),(1951,869298094323679380),(1952,128658296529007),(1953,14094348405790032707643),(1954,8412580091003115700287),(1955,9297996782744386895935),(1956,1540295950659682371),(1957,7822257256847622438975),(1958,9224435015573008916643),(1959,7084387493899240202298),(1960,6936804533563976687785),(1961,139654017630367),(1962,115460902113240587351048310),(1963,9224435015574619766959),(1964,7121258461852318597268),(1965,7084369463003761303576),(1966,106663500767381),(1967,69953016857556675567848713793233633314),(1968,111229587984626990443200612),(1969,631424986238126017978182123670),(1970,864793395117137981),(1971,792351145461577602233971179552),(1972,96721887853441084459483196),(1973,3407821184061941011639786663198744),(1974,12618626872300135972919),(1975,12618608857901358055479),(1976,8117540287063797244057),(1977,8486367067297953923135),(1978,106663500800151),(1979,1126024165751013559),(1980,927842140230459543),(1981,115461713797003627358814311),(1982,102762974726246480193552407),(1983,64080005230596461146898578),(1984,855784546460967062),(1985,6288071921743829599718045540401174),(1986,108207494688405422770806839),(1987,75566276387068474184499348),(1988,8523251547150365376687),(1989,5152351081589192621469306923368650),(1990,8486367065098930667583),(1991,8338770589565932830883),(1992,1040455773703495846),(1993,115461049885357061880930422),(1994,14094366441079263150198),(1995,9224421501476128989362),(1996,38387896309778955276558358),(1997,115460828353285890277064804),(1998,115461049714214774791684214),(1999,9224227823600461521044),(2000,7822230227551531991077),(2001,1720503715952058490),(2002,990909030104211609),(2003,93700237387201062685180022),(2004,75566571647587285131042989),(2005,7822239234750920949799),(2006,1144019870682701883),(2007,68915892976495715209724052),(2008,15369789586),(2009,3136216739298148761629),(2010,314474553411886589506304573502),(2011,113262516986039),(2012,115460902140262185115271286),(2013,115461713968143715424788598),(2014,9224290877294182326426),(2015,11585118262331840045098),(2016,1612349146718330947),(2017,6936804533563037032601),(2018,71637525831346041698820274),(2019,873798943896707223),(2020,31132459499919444575199255),(2021,4686004478308906516542),(2022,107599010113662765448470569),(2023,1720501510016548926),(2024,9335178530961013440693),(2025,886400735498763035597200826447),(2026,1071985916682657955),(2027,102816485318825),(2028,841856053016797495743725871155),(2029,9224218816401005469850),(2030,9224218816400468500634),(2031,828761849185181853),(2032,71032730672951778725888163),(2033,55617340003330373889319048),(2034,855786745887121574),(2035,126456052408487),(2036,3726625146794364149781),(2037,576945347238037414245242708116),(2038,5679639247715536493057739871158292),(2039,9445881521099196784815),(2040,126035018231867610874994743),(2041,7121289988698977624212),(2042,7969853728537095381128),(2043,5111786262079620891676317857562780),(2044,1035953270701187124),(2045,11806780998369401077819),(2046,76473782516629821971726493),(2047,1031424932129874068),(2048,1053925882802479137),(2049,767593552125670840301001302066),(2050,111228259792032085591261242),(2051,1139536612960870563),(2052,767558489697981452630068764694),(2053,93696104699460626541756441),(2054,37782990615078320954892329),(2055,9371999958215322099796),(2056,139653682085999),(2057,619041052521121706996013637800),(2058,12655015938598263078962),(2059,1148555358832697527),(2060,5152351080682461322716897906999454),(2061,5111692164731515918060268242501691),(2062,564559297605601783394453438615),(2063,1135037413527888044),(2064,1144039657127600228),(2065,1144052852139614311),(2066,819738698890780713),(2067,2474746160557239886508683923324978),(2068,14130777953352280350745),(2069,14228553845),(2070,9445872513896586518693),(2071,111229587984633591405330484),(2072,6896484786313605472457563923218517),(2073,107598678058758090038616109),(2074,116558635663509),(2075,864774695164502069),(2076,140753059111093),(2077,1445691218473705497),(2078,105565935378584),(2079,67103537305263849730162838),(2080,1062977070777794755),(2081,38387896071086526026915865),(2082,75566571647587285131018405),(2083,76473782521135621226528954),(2084,70126147164364328146477219),(2085,1153049062520029367),(2086,810731500172943415),(2087,188574767472695),(2088,15436415081),(2089,636371305011517603738155253896),(2090,76169411023215540804190332),(2091,4665491530434274064884197269643413),(2092,12618608874397388030040),(2093,11806780997268816257083),(2094,1765472083737165854),(2095,59489443474633438990111421988497457199),(2096,36876591452321772812656690),(2097,1585317652275404831),(2098,59157542089216659650034412567442923548),(2099,111233129390158788189265986),(2100,1053958868487168084),(2101,140752857669785),(2102,33249260523598929268760617),(2103,302093037177397444882609922073),(2104,37783285758476052389650484),(2105,396352505296379929),(2106,68915487017478818082857019),(2107,4612149943620537425979),(2108,574473698252265855907775398024),(2109,574473699912481836888856273032),(2110,569521333927362409580582133815),(2111,139654889168955),(2112,1062975421308903593),(2113,567610263878815415872617421448957252747285),(2114,115461086585174478713471094),(2115,69520245214845787197161622),(2116,1657385142991724591),(2117,767561211552089131157102714933),(2118,842273746974982294),(2119,619040748813742612264443461786),(2120,38388006841631757327310894),(2121,15533180894256984653874),(2122,30225949706249594948968466),(2123,8449527622899644932249),(2124,1031448571629945001),(2125,1031436477404717209),(2126,579413973540270988247759126582),(2127,4612082381928203214873),(2128,8671001141774642364579),(2129,138554371817629),(2130,14094366441079263117374),(2131,1787965339641208866),(2132,9408681751889541669027),(2133,1031427680909017257),(2134,4686004478309040848918),(2135,1153049062520029377),(2136,1153049062184329401),(2137,633901772826585047062881468603),(2138,14094456511972164558948),(2139,9298226471827102138524),(2140,72241877939066984071413896),(2141,1067478468093345957),(2142,1026924630970269861),(2143,108207494967656088398004279),(2144,8707908163811694452905),(2145,810740296265965623),(2146,111229661663485007850414145),(2147,70730646976620254123032614),(2148,70730646814490667537399846),(2149,140752857784489),(2150,126035017993147141193113626),(2151,8486533698288767803528),(2152,767591740213023276102954287163),(2153,127243501266566929411661865),(2154,959367338091946137),(2155,138554371768477),(2156,9372081023009689075764),(2157,9445881521098123124923),(2158,125908578279577),(2159,1126025815018365091),(2160,1044961022799544493),(2161,115461049885321323726422078),(2162,8486529200183074332736),(2163,8486529178192841777176),(2164,38388006990271438771683390),(2165,70126147164355532120555688),(2166,864774695634264087),(2167,1067478468093321378),(2168,75564874330933331311657111),(2169,1724948484660822076),(2170,126459139391593),(2171,2576168112700459763793088035045414),(2172,9298226494917047722164),(2173,12618527815103667175488),(2174,927844339857825950),(2175,1657385142924615721),(2176,13355992209000575590442),(2177,9298194966418436382744),(2178,1044962122311262374),(2179,1044962122311262411),(2180,77077507372001861356028054),(2181,1040435980078080169),(2182,76775423666717570975252678),(2183,1026920782679015475),(2184,139102986444987),(2185,25637503103),(2186,139103724642473),(2187,1139537712271311035),(2188,8560329705973794463902),(2189,9224218816400669827226),(2190,1040445327000658083),(2191,15704514671),(2192,93701122785877303921459262),(2193,93700163555185471024562238),(2194,1044962122311000235),(2195,1044962122311016623),(2196,1044962122311393487),(2197,619040748961330080599998980250),(2198,345768427913101030253390793913674579034266),(2199,1711471770639220828),(2200,9408884439714182586563),(2201,7084378486153653002398),(2202,12618527811805132292154),(2203,8560329705973593170078),(2204,8560329705972250853545),(2205,75566645443575728771211434),(2206,9224444022774008684714),(2207,8486533698288767803544),(2208,117111142949011),(2209,37783433332437440373948484),(2210,37783433323428591448916009),(2211,7969952822024763351198),(2212,6198790591647723200536),(2213,8707908163813707784365),(2214,7010587004609114628248),(2215,5071181814282179479670320838934679),(2216,574474000778877679640929181832),(2217,1126026914529992867),(2218,1126026914530025635),(2219,8781695141208124932262),(2220,75565390839769044647886996),(2221,111230473428342529441251432),(2222,70126147164347284642406553),(2223,626473226302449032197855346844),(2224,6789158511833712345236),(2225,855784546662342809),(2226,137453047791715),(2227,96722478149251443165265980),(2228,631420149132809441467375648930),(2229,9408897951063156179119),(2230,188026622509126),(2231,55012323583069920092971048),(2232,129208119845033),(2233,10201079841),(2234,1071983720276615337),(2235,1053937981793280162),(2236,128452427086181558586368041),(2237,819750801170038951),(2238,1491063),(2239,66800973799971762447089810),(2240,9224412494276874223797),(2241,9445881521098727342255),(2242,9445881521098123075767),(2243,15385638502049541685340),(2244,50779496632310889619923003),(2245,619041052484196685954822873244),(2246,631421359792798649856881483948),(2247,77682892826165798889537686),(2248,208915598377013),(2249,1139548160517480629),(2250,1031441424804192409),(2251,959372835650158749),(2252,14295916706),(2253,107214598815895),(2254,61662338072320388378099860),(2255,873797844385079445),(2256,909835989534924979),(2257,571986333378413264928918282393),(2258,1040455771018903721),(2259,1058472918307455145),(2260,140752992010409),(2261,77380587633858981387542709),(2262,16913170525),(2263,125358553464925),(2264,8560329705972988944547),(2265,1031436477001932956),(2266,93091014622876103306788884),(2267,61662153604879651886669980),(2268,14094456525166237106279),(2269,42208059943998700112592529993692856474),(2270,14020088513049064382523),(2271,475423685546721169381105254548),(2272,1531362417677344788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1825502,get4 s1825502 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1825502 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x306e60d8fad1e9d 0x33127a7c39b0686 0x470e1a483430226 0x23a45dc8519156d) (w 0x41cc46f812d20e6 0x471628c8ab09773 0x471e44787c10acd 0x2c3a6bdcd7b1261)) (q (w 0x239a587c86d006e 0x23826bdc9051af6 0x1a1427b88a500f2 0x35ee6bd88aaa393) (w 0xc92800d0011205 0x208c45251cb83da 0x473e1a68aa0a39b 0x29ea8e8c0170a7d))) (q (q (w 0x124c29f4a7b8d96 0x47563178d06a3a7 0x475e47188e91dde 0x16a286dc6cd21b5) (w 0x131422484ed1a62 0x8643638606a3b3 0x124c214801d0a82 0x34c407a85790b52)) (q (w 0x10a47d4801c8a83 0x34c407a85790926 0x476e1828b7c9f53 0x41ca8eec4d11239) (w 0x139429d45018a02 0x477e24982b51e5e 0xd247ed85f502c5 0x19dc69f8f150c9a)))) (q (q (q (w 0x389c2e441638cfe 0x47862b587871c4f 0x1bf2717ce2f176d 0x98a3a9c6bb0ea6) (w 0x36648c991e3963a 0xa0471d51e58d8a 0xd1c33d83409c77 0x22ac2818d7a8683)) (q (w 0x35ee39586a8868f 0x479e00b81fd128d 0x28928f4ca791b2d 0x9bc80a4a7d94fa) (w 0x2af46bc8d84a3d7 0xf3416d4d7980f2 0x1a4c5f88cdea3db 0x1a5c56f85b897e3))) (q (q (w 0x39ae1388e6a95bf 0xe8403b90cd0ebd 0x48636180c10242 0x434a1d0c6cb0e31) (w 0x1bfc541888f0ce6 0x1e242a8475f8336 0x252437b50cd93c2 0x47be10a81daa1a7)) (q (w 0x185c305837f16a5 0x8841344b539386 0x176c2b585c8a3e3 0x182c2b68c3e8bb7) (w 0x1cde35f8736987f 0x1bca8f9c62721fd 0x88413351f58716 0xf441e78cfd082e))))) (q (q (q (q (w 0x1c740778bac879f 0x3f0a1e7c3cf0822 0x47e64e191f78b3a 0x464c18687231cfe) (w 0x36641e783850d8a 0x1b141869193070a 0x140446e43cf8e46 0x140647688a11212)) (q (w 0x47ee5d084310b91 0x3a4797817f1dc1 0x1bd44ce89c30c2e 0xa0c1bd86c90de6) (w 0x44c1048d46a3fb 0x184462e80cd0042 0xac46a0806300d6 0x1b241888e411ea2))) (q (q (w 0x351a720c28306f6 0x36a40358e619cc2 0x1b2415782b110de 0x208a437c28306f6) (w 0x13427a8c88f1416 0x2fcc484890b0d16 0xdec18982b10092 0x47fe44788090506)) (q (w 0x200c066916311b9 0x47fc5088ddd0736 0xac402d80651886 0x1aec141837b0626) (w 0x480e28c8908a403 0xc4c1bd8d2f2402 0x2c846248cdaa403 0x15bc22385a30bb2)))) (q (q (q (w 0x5fc4e18bf30016 0x282c90090972156 0xac402d8065111e 0xdec6978283055e) (w 0x32942ff52018626 0x3345528cc10736 0x17645908cdb010e 0x15bc223848b0b46)) (q (w 0x61c4e1800b1b4e 0x1b2484b90ab02fe 0xac402d8065055e 0x3296141837b0626) (w 0x351c1a483d50199 0x425e141837b0d92 0x33ee67d91630199 0x1c0e382866b0e05))) (q (q (w 0x189467d8aa50736 0x252477c84750bfe 0x36a40d582090af2 0x2c3649201194a) (w 0x425c10b801d02aa 0xac403282af00b6 0x244c141837b0626 0x1c8c48947058e46)) (q (w 0xdec3648e60994b 0xfa45524cfb8506 0x398614180cd1fb6 0x3be665d8daf1b51) (w 0x1a742d1851723fd 0x11d42ff86551df2 0x746d384930046 0x8244a4800b0af2)))))) (q (q (q (q (q (w 0x1c8c3828e610042 0x55410b86c90e52 0x34bc02d8cfb055e 0xdec18982b100ca) (w 0x17fc3128d070506 0x8244a484750af2 0x32945918e610042 0x1b2439487230e0a)) (q (w 0x5540058217003a 0x16c157806519f6 0xa0c1bd83130562 0x1bcc24b86f48e0b) (w 0x33ec10b801d0e0a 0xabc158806500b6 0xa0c1bd86c90626 0x3cc0aa8cf28e0b))) (q (q (w 0x86c58b801d22fe 0x125c8fe82831c96 0xdec36486f30dea 0x5c0798cf29a5f) (w 0x317401c8e469cc3 0x1473089d5003a 0x1bd424b91fd0506 0x34bc1bd86c90de6)) (q (w 0x124c34f904098bb 0x1bc00e82b119e6 0x35942d14d2f8016 0xac42b7869f1acb) (w 0x2c69780f31cc2 0x34be8bf8155042e 0x15d46c0cd811225 0x136c2d58e771886)))) (q (q (q (w 0x477c00582fd0d3e 0x85c0fc82af056a 0x34bc58b8fd703fa 0xdec36486e91c96) (w 0x317439187050506 0x5c10d8cfa83f3 0x193226dc1f91b4e 0x193627384e9092a)) (q (w 0x13146908d0909dd 0xd2408986a10c9a 0x17442da4d2f8506 0x34bc69082b09c97) (w 0x1b246a383490226 0x7e46d3828306f6 0x77a690cc5d09b6 0x36a43088209048a))) (q (q (w 0xabc6a0800f02aa 0xa0c1bd86a10d3a 0x317439487db0e0a 0x33cc035894883bf) (w 0xdec122815b10be 0x1ac6c947db8506 0x3602697c9490c22 0x21bc34f89fd1742)) (q (w 0x139c720867d098a 0x1c8c697861d092a 0x1f6c62e8c431b4e 0x7e46d38d2103be) (w 0x168427741df89b6 0x1ac6a08cd10d42 0xdec0ef89c30c2a 0x77e0fc8da718ba))))) (q (q (q (q (w 0x427444788431f09 0x414473789131f26 0x1a0c2188b2323c2 0x1a7c0bf85970016) (w 0x1b241588cd105fa 0x182c62e87230e52 0xa0c85581f91b4e 0x261226dc70506f6)) (q (w 0x15c46eb817f0d3e 0x1b2481a8ee10012 0xdec0ef8c5d0e0a 0x7e46d386170c16) (w 0x9423c44db89b6 0x6458e83e90c12 0x33ec00481590226 0x62c6a383492386))) (q (q (w 0xdec36482251b52 0x18bc0e141598506 0x24243458d8f178e 0x20243ba8ac71fda) (w 0x3b3444788911072 0x70c35d8fb88387 0x35e447141c39dde 0x70c4538597922e)) (q (w 0xe6c2e389131466 0x58c2f982050372 0x2c741a48fdb154a 0x40d400c80d3002e) (w 0x56415a8f7f0092 0xb7c18882fd0d3e 0xa0c1bd86c90526 0x369c39187290e0a)))) (q (q (q (w 0x136c62181df03f2 0x165c495415998ba 0xb045f84163914e 0x156435d8d510c5e) (w 0x35e4452868b1b1e 0x3774345895a8387 0x70e0e188e10a32 0x165e35d862f17e1)) (q (w 0x70e0e188df1696 0x23a448e91c51159 0x70e0b18ecd0386 0x2e1c0e1461d9df2) (w 0x187434e86830862 0x150c787461d8736 0xf5487e8f3b0862 0x17dc6d4800b0c3a))) (q (q (w 0x2a942fa85f3040a 0x40d400c8b1d0692 0xabc158804900de 0x77c26d8c4302b2) (w 0xdec36481f91b4e 0x317439187050506 0x1dec3fa845a80df 0x143424f80c50842)) (q (w 0x14646fd90630a22 0x3a6445c41599a36 0x2d2c48b8e6d11be 0x13dc03981591146) (w 0x1f4c417874709e6 0x223444988951416 0x1a4c35d8ddd111e 0x7e62818ab083bf))))))) (q (q (q (q (q (q (w 0x144224fc8a911ca 0x378426dc88d0fa6 0x11e4301849f0d72 0x32c28b83e9004a) (w 0x456427491c30172 0x1a8400d8225042e 0x2a441588cf305fa 0x1414184c700c6)) (q (w 0x3b340ef4217800e 0xa418e821703bf 0xe47cf8cf2842f 0xa0c1bd86c91006) (w 0x2ac230ec06f000a 0x1a8447484e90a2e 0x131c03182b105fa 0x202481847758a06))) (q (q (w 0x1544474882b05fa 0x247428c868b1562 0x249409685030eea 0x18741cd8217115a) (w 0xa0c1bd86c91886 0x1c8c03787290e0a 0xbf4474421798ba 0xf428c82b11562)) (q (w 0x15ac3ba8d29123a 0x241c456892b0a06 0x460402288028eeb 0xbf40b181df0736) (w 0x1dd40148007063a 0x1ca4391806f042e 0xdec141870518ba 0xe6c0ef41638d92)))) (q (q (q (w 0x58c1589035154a 0x85c3ba8029063a 0x3174394872300de 0x1b241bd82830e0a) (w 0x1a8458b84e882c7 0x18c54882b1030e 0x3174141837b098e 0x266c87d41df80de)) (q (w 0xac41cd82fd1bba 0x34a4022803d154a 0x77c0b189010ad6 0xdec36482170eea) (w 0x1bc39487050506 0xac20b1cc5d0e46 0x14ec722421785fa 0x1b24679801b002e))) (q (q (w 0x1bc002828306f6 0x86c29d8da68eeb 0xd2477080170036 0x1f6e141837b0d92) (w 0x223c42190bf11b9 0x2b4448990511f26 0xe402282b105fa 0xa0c855806f0e52)) (q (w 0x58c2d68ecf06f6 0x168a401cc5d0e46 0xf4158869f146a 0x182c2b68683000e) (w 0x77c40187db05ea 0x3174141837b0d92 0x26b20efc06f000a 0x404c15781cd0a12))))) (q (q (q (q (w 0x16b40e182fd1326 0x1a4467341c38506 0xdc0e187da9007 0x1dd40249035007a) (w 0x1c8c382837b0d92 0x310c0b1806f000a 0x77c30e839b18ba 0x70e01283e882c7)) (q (w 0x1a8400d844f09d5 0x131c03182b119e6 0x1400381df02c6 0xdec1418c5d00de) (w 0x58e18689b080df 0x346068813b01ed 0x3c1438d84b70e39 0x23fc83a88f083bf))) (q (q (w 0x5cc4e28a8886f7 0x18761498b0511fe 0x31aa382c6cb0e35 0x2c8c68347758926) (w 0xf3c4db47db91d2 0x256e2ef8ce490df 0xc2e18583850821 0x271637e82390e01)) (q (w 0x182251ac69709e5 0x266c66f4a89983a 0x54c0dc499b9bba 0x2c16003806c9523) (w 0x4bc3c2809b0bd1 0x26e286855108de 0xcac04d850b0bd5 0x9dc1d9807f00fa)))) (q (q (q (w 0x2f0442687cd0c52 0x224c417888d0fa6 0x13d204dc69314ce 0x37b227ac8811416) (w 0x173c01280210a8a 0xb64051800e8bd7 0x6bc1828cbb22a2 0x19fc2b58a331a4a)) (q (w 0x225a2f5c5eb0b9e 0xa7a5a5c8a50bae 0x3b342794c438e4e 0x13140054c5d8d26) (w 0x33460bc919898d7 0x13147ac81790015 0x3dc089840c99cf 0x19040e48ddf0262))) (q (q (w 0x13b4213913b0b92 0x1a04143800b1a02 0x289c15b8ff31a82 0x25245b88611162e) (w 0x38c42b986c70c16 0x188a0e4c5dd0612 0x289e1848e311d8a 0x2dc634084c719cd)) (q (w 0x3c74698849509d9 0x289a673c3090562 0x2dc432181c91c7a 0x7720e4c5730bba) (w 0x348c21c85c3001e 0x190c340801b091a 0x3c51146438ae6 0x289e24a8a23803a)))))) (q (q (q (q (q (w 0x288a5b8c5f10b89 0xc240058a270c86 0x1ac4a4806900c6 0x7260e482a7050a) (w 0x190e2ee830919c1 0x17740e4880d0c31 0xa9c5134a238c86 0x1254310919d00d2)) (q (w 0x7243218a230892 0xa1414385dd0016 0xe048db41c98612 0x23c2310c309175e) (w 0x1a148e488e1209e 0x23c428e8af691e3 0x220444787011e8e 0x2c8c48984f31416))) (q (q (w 0x1a0c89c86af0d9e 0x114c27e86191702 0x15d4262843909ce 0x12544068497091a) (w 0xc240e48c710c42 0x18c0bc800b0bba 0x72418482b1055e 0x177482989b691e3)) (q (w 0x1a4156800f0612 0x72400584c519ce 0x131c27648f191e2 0x17cc70a4a2380c6) (w 0x5e42bb81650c32 0x288c40688f10352 0x7243108495092e 0x186639489b68393)))) (q (q (q (w 0x31ea0e4c6430391 0x18862b98027226e 0x188a321c3c5004d 0x385c5b848f1844a) (w 0x3552511c573091a 0x289e2b9863f1512 0x3e42544c2250315 0x272a5b8c0270372)) (q (w 0x272e2d285a3030e 0x22c63dc10b01ed 0x8485c4ce799de 0x31345a64cfb9d2a) (w 0x3f72690c51d189b 0x4da691c6cf040a 0x38e42d24d299fbe 0x169a6a0c56b1462))) (q (q (w 0x3d746b18fb10892 0x350466d809f006e 0x350669e82811e06 0x8408b81bb04c1) (w 0x351e14082fd19b6 0x336a4fac9f51999 0x6146a382810116 0x24226b1c2fd1a7a)) (q (w 0x2fb64048bf317da 0x3e526c0d1b91251 0xd8c778492d925a 0x1b601b806c9b27) (w 0x30bc030c0610015 0x1ca48594da789d2 0x26744874e159cba 0x1ca42ac85611216))))) (q (q (q (q (w 0x1e2c35d89129c73 0x38e4465826f0d1e 0x38e6777806f11ba 0x38e444788031225) (w 0xe6c1e383c1121a 0x2d6424b837516be 0x242429c87291382 0x12dc79885449007)) (q (w 0x1a9418c850896bf 0x232271cc5dd2352 0x110a71eca691562 0x1dec3f787350f5e) (w 0x1fa4288841f018a 0x1bca3d7c7d30d1e 0x132476a47ef963a 0x4192722c28f1c83))) (q (q (w 0x2ae2730c837135e 0x2ae63df88131e92 0x289435d81f517bd 0x38f445041f584de) (w 0x1bc36485171d9a 0x38f648488030a72 0x216c55c83ef1525 0x12fc25e8d110fbe)) (q (w 0x20a465f8dfb0aa2 0x242c2e78e610f7e 0x244c403906b0d4e 0x243447d81f505c2) (w 0xae4765831904de 0x38e471e8bf31196 0x14e403786c90a2e 0x13da0fac9091006)))) (q (q (q (w 0x19741198a0915fe 0x40cc1af8765106a 0x13da119c85d0d2e 0x1dc442380810f4e) (w 0xfbe34b873318fe 0xfbc81988390465 0x30b4267843d129a 0x418c25f8d110ab2)) (q (w 0x244a119cdfb097a 0xb5c31e83ef87ae 0x13dc81980731762 0x202c4d48a090e86) (w 0x418c6fd8233100a 0x201c64586970512 0x1d4c1f782d68467 0x133c27b843d00e6))) (q (q (w 0x202450589a909a2 0x8cc4158829104e 0x1a5c353890b0b9e 0x232c14483052196) (w 0x145c47d88dd2056 0x2424401853900de 0x38e44868bf303ea 0x2314645889a83eb)) (q (w 0x236c4af889e8467 0x282c40743ef9192 0x22345ef843d00fa 0x29f44038f99111e) (w 0x1a3c34d86bb144a 0x12743ff463d84de 0x1d96831854f018a 0x20ac3e08cbf0f5d)))))))) (q (q (q (q (q (q (q (w 0x143420f84810eca 0x1f4c13787e90a22 0x14b4616868f1622 0x307a3ffc9af09fe) (w 0x2a5c49281670bbe 0x13443d9826f2106 0x1ece17089af0d1e 0x12f42518ac31bf5)) (q (w 0x10743a6839308e2 0x418a53ec4ff0902 0x2562556ccaf155a 0x14ec49280170ada) (w 0x1df439d847d178e 0x2e46918aad018a 0x1ecc1af8a7d0a1e 0x1bc3ff86bb125e))) (q (q (w 0x1f4c59186ed0dd2 0x10ec27f852d185a 0x1c8c4d7868f1622 0xc7428b81f50a72) (w 0x2fc403f87ae8a1f 0x119424085ff0c4a 0x1aec3f4850d0aae 0x14b428789071206)) (q (w 0x1b2427f8b11185a 0x1c8c3478b230dd2 0x145c40181f50a72 0x1f4c4d7826f063a) (w 0x23ec51289128a1f 0x14e4391850f111a 0x1d92287c80303ea 0x343c288850d0a52)))) (q (q (q (w 0x1f4c4178b11185a 0x223444988091416 0x13fc403868f111e 0x122c70b453b8d76) (w 0x15cc31285ff0b8a 0x14ec8eb87db0bba 0x143c46d88e911ca 0x200c3648517063a)) (q (w 0x7d43918b230dd2 0x4752287c9090a72 0x3b3c48689130a76 0xc648d1473b863a) (w 0x1df439d88fa8efb 0x143c14481ab1212 0x7d439188030a2e 0x363c001450f8a72))) (q (q (w 0x14a40c9839b1a1e 0x20bc84682d71622 0x9d413988091416 0x21cc447889300e6) (w 0xa244898a67215a 0x2424767890d0d1e 0xa240d5877d17e6 0x7d439188030a2e)) (q (w 0x143e28783190a72 0xd241a1811307d1 0x237431e891287d3 0xc744848bf311f6) (w 0x7d439188030a2e 0x1bc465850f0a72 0x26a4659450f8a72 0xa2441488270fa6))))) (q (q (q (q (w 0x1a4c462863d8aa2 0x22644648d79025a 0x229a39dcecd119a 0x8cc1828b790c5e) (w 0x442c60942339916 0xfba119c23311b6 0xe6c11982b90752 0x8ce3498d071bba)) (q (w 0x2fac29d909510e5 0x227c687848302b2 0x2c4427985110a1a 0x20bc5398c2d0a5a) (w 0x224c4048a0b0fa6 0x1a4c119888f111a 0x56635d868f063a 0x2ac4096863d11bd))) (q (q (w 0x56447e8be71146 0x143c7668f330e76 0x200c03786c90a2e 0x14e40fa86ed0e46) (w 0x242c108890c82b3 0x1a6436041f59222 0x47046ec8c648423 0x20ac41488091376)) (q (w 0x143e03989928467 0x2d3c4c08a430459 0x1cd43d187fd08e2 0x144428680330946) (w 0x52444687d3109a 0x18bc40c878b0dfa 0x210c35d8691165a 0x14ee2ac843d087e)))) (q (q (q (w 0xf9a31ec9450705 0x28d2360c023004a 0x1a4059473b9416 0x13a23bec5070626) (w 0x332a3d7c06701ea 0x13aa3d9c6cf07a6 0xaa427487db8926 0x2842154c67d1a7e)) (q (w 0x12b430447fd979e 0x18242468478895b 0x12c430347ff8c02 0x200e33c867d0c02) (w 0x249613b8c69172d 0x2582497c2830691 0xb8c1378a130f7a 0x70e01181c28f7b))) (q (q (w 0x17443188fd30cb5 0x1764857899e8c63 0x9d41b08c80928b 0x33b414d8991052a) (w 0x3bec87549918d16 0x284e88285c91742 0x3002556c5031d09 0x11240054ac393ba)) (q (w 0x2b44600829116f3 0xa46367856d179a 0x2f9e68284b10c01 0x32ce00485771741) (w 0x2b9a59cc4b31671 0x1f42665c6630cce 0xc9c28a87d18f52 0x1a9a676c6690cca)))))) (q (q (q (q (q (w 0x10d470f4d798e56 0x124c61f4dd98012 0x1b1c30886f112e2 0x88c2a081689c73) (w 0x267437880f5003a 0x5a6363856d0c16 0x150620b824104cd 0x3c83d4e3d8822)) (q (w 0xc4c7434e6f8bbe 0x387c214800a9d0b 0x3a1e33d8283050e 0x2a9407b830d2079) (w 0x3a1402f80c90562 0x3b8653c88229dab 0x26fa778d1b3055d 0x2d7c38d4ef98e52))) (q (q (w 0x1b143918b5f8e3a 0x3cce0398bf09e3b 0x284a7a4c7271289 0x13246e94f598326) (w 0x62422e8efa9eff 0x6262b58c0123c2 0x2a7c8c6172295 0x3d48c54f9380be)) (q (w 0x182c40f899d131a 0xac24c6d1fd0d8e 0x3f4e02d899d85f6 0x3cba4cec0651339) (w 0x1bcc37a89c30b3a 0x7b41b683249faf 0x1d5411b87590faa 0x3f7633486650e9a)))) (q (q (q (w 0x199c33281e70bd1 0xc9c0608fdc9fbf 0x1f54334866506da 0xdb63998b490eaa) (w 0x1f563788bfb0de5 0x2d2603c8b8b1045 0x298a5c5c6c7208d 0x282c3b74bfb8bbe)) (q (w 0x198c476890f09ee 0x1cc37885170cd2 0xd341c68cdb1386 0x2b8c7eb839b0992) (w 0x163c48986c51e3a 0xbf4037898d2072 0x3f766528bf30502 0x3f767ee8ca52195))) (q (q (w 0x2bf47f6c11b0a89 0x2fec43781df1bd2 0x263448986c51e3a 0x21be0378fdd194a) (w 0x22ce459916f1169 0x267a7eec4c90a8d 0x21be43785d91b96 0x29344e186eb1f85)) (q (w 0x21ba6e5c56b030a 0x441c682486f994a 0x290c04d4ca5a08a 0x26e3328a6f1eda) (w 0x26c4728fdf06d9 0x10441f587871e82 0x37ec2a884bd023e 0x14a422985191782))))) (q (q (q (q (w 0x20bc6c284f3226a 0x282c3e687d3109a 0x23d4447888d1126 0x2424343868f0cc6) (w 0x263437d83ed1d9a 0x1bc18683850e52 0x2ee4450409b90de 0x223c505913521f6)) (q (w 0x199437d8c1b13de 0x21bc0378ecd0136 0x19945068b248137 0x372c8f084530cc6) (w 0x176450e8d3d17e6 0x26c189886f00de 0xfae3318fa686db 0x3af415b86eb2101))) (q (q (w 0x41ac86e907b014e 0x26c18983eb030a 0x306c7e7888f0f82 0x21bc37d866500de) (w 0x2ee42ef8fa69773 0xdb47e7888f0f82 0x1bc60d86630cca 0xc2a1b6c86f0df6)) (q (w 0x2a405281870a82 0x47e4379867b19fe 0x1ca430c85df1362 0x26c189836d070a) (w 0x5fc82b85088137 0x26844df82af0bb2 0xe14394829f1dea 0x2e6a054c28105fa)))) (q (q (q (w 0x1994363829f954e 0x376414f430b8cc6 0x336c039830b0d06 0x47e40c3817f0016) (w 0x198c33282af1fa6 0x2432185c58f0502 0x210c4c981930b6a 0x3d044f2888f013e)) (q (w 0x3f7436386e51736 0x16c2d484470016 0x199c3318665055a 0x270c636858f0b9e) (w 0x17642ef830b071a 0x26c17e8bf30152 0xa7a04fc06f10de 0x44cc1d8869d131a))) (q (q (w 0x3a3c66d8d4700e6 0x19942ec85df013e 0xa0417e806f0cc6 0x26c43780a917e6) (w 0x3ec46b2800a813f 0x4348df429f810a 0x1b9414f89c9015a 0x3ffc15880110dd6)) (q (w 0xbf469e90390502 0x168c223801c8617 0x270c005856f1f22 0x34f4185806500b6) (w 0x26c05482fd013e 0x16c28489fc80b7 0x1b94158409f8136 0x279402180370d06))))))) (q (q (q (q (q (q (w 0x351c66d85090116 0x27c2ec85df0b1e 0xbf4140805b1bae 0x45cc47d40378136) (w 0x242b8904880b7 0x27e3638a068137 0x31d2054c1851931 0xdc488430ba3ee)) (q (w 0x2a201bc9090d0e 0x61452681e10442 0x2a1a054c56b0622 0x574720436d94fe) (w 0xde01b902a8a83 0x159a0b4ce3902d1 0x1e41758a6f14f2 0x26fe6e787e690df))) (q (q (w 0x242434580371215 0x1fbe1c687ee806f 0x98e37a82630de5 0xd4e1a980bd064d) (w 0x281e175819b1505 0x29365718d1f19e9 0x154a53cc2851d0d 0x2a9e1d187e7178a)) (q (w 0x3b625dcce270b89 0x1b1c8694c998502 0x17a418f8e6c9a3f 0x216c432884d0e8e) (w 0x199431391f315b6 0xc7e12f812d0cce 0x104e144841305a9 0x2c3418080850199)))) (q (q (q (w 0x104c00b82150682 0xd02042c289081a 0x1b64288834d0172 0x85635a89bb0fa6) (w 0xb5c4e8810b1a51 0xf4401348658502 0x2882586c71d13a3 0x29b45a7885d0cc6)) (q (w 0x2dca510c25f0ab6 0x5ac0f84d658d26 0x24f43d08a2102e2 0x21344c0897d08da) (w 0x175c53686b910b6 0x7c66b283ab075a 0x21641d5c9a90e05 0x367235cc5d714da))) (q (q (w 0x1bc23d0c6cd0e4e 0x1a3414b47758eea 0x231447088b102e6 0x36768b085089443) (w 0x2a6e7c3110561 0x46c56440898112 0x30a44674dd78e36 0x232483988989853)) (q (w 0x23ac138861c9c4f 0x324230ec8c9116a 0x39ac4864e398766 0x232c47688b711f6) (w 0x3d2c48e4e879216 0x24961ce89249deb 0x2c4e3798b130fa9 0xb545c780050375))))) (q (q (q (q (w 0x9c43c64b8f85ae 0x12cc52f4f418d1a 0x46c2a281df1752 0x15cc678863f15de) (w 0x1d3e236874e9e97 0x232272ac6c91ca9 0x3aea7d8d04d206e 0x1bc61e4ebb8ae2)) (q (w 0x307c36390471e1a 0x30f62b6860b0b46 0x3dae4548f6b114d 0x3f0e1c791e31625) (w 0x3f4e3228647004d 0x225a7f9d1e3071d 0x22ba815cb770ee6 0x22d2818c8c905e6))) (q (q (w 0x40c681882f105de 0x40c444f91491131 0x40d688188aca063 0x40de340867d2349) (w 0x1ae646486b9119d 0x24127bdcf7b1251 0x42f4816503da1ca 0x2282816c6790322)) (q (w 0x27d45654a7394e6 0x177c75d49f58a3a 0xd8c10788809d77 0x326a4a0c2ed1282) (w 0x1d7a64dc26f05da 0x22bc46b8c270752 0x1d7e34c85ad1192 0x6f2820c69511b9)))) (q (q (q (w 0xfc06650478496 0x92462c834b06fe 0x12dc79886511c86 0xa241eb91850e36) (w 0x19460ac8e54807f 0x395458b86171a59 0x252c1cd89609a5b 0x71431287990e36)) (q (w 0x38520e2c17312ea 0x32e45ac83c7092e 0x19ac0e247998e46 0x175417086af0ce2) (w 0x243a0e2c25f0336 0x460c768466b8d7e 0x400a357c71d13da 0x46a24a5c8a91dc2))) (q (q (w 0x1a547cc49758632 0x24ce18889329973 0x38562ba85770015 0x105c207810d19f9) (w 0x246404c88d299fb 0xc1465d40999152 0x28f410e818e9c87 0xc6465d418f98a6)) (q (w 0xea446b4ed18a0e 0xbbc46d48d79192 0x3b867d8889b118a 0x63e2ee8305031d) (w 0x941219157224d 0x100474e4f9984d2 0x2ba470a4fb1947a 0x364c14e4ae98cfe)))))) (q (q (q (q (q (w 0x7d4489429da0fa 0x323e0348c8e9b27 0x1e7c00a8bc10459 0x404a3cfc7eb0fe2) (w 0x46c88c4e158d96 0x413628386a8a093 0x28740c48bf71425 0x41ac2ec856b0a0e)) (q (w 0x56c65a4189933e 0x37ac6aa86090b8a 0x2fde2b986cb0c7e 0x35562ec81c70311) (w 0x2dc42a284af1305 0x2bbc7a58dd707b2 0x1b142b9863f19e2 0x9bc0b98c1696e3))) (q (q (w 0x5cc3c187b0982f 0x19c68f47b184de 0x2e161c68b84a09f 0x27523fec6bb0ff9) (w 0x28e24eac6f50a6e 0x1b244ea837d12ae 0x21e468485fe9473 0x415e28e8e0aa0a7)) (q (w 0x3cea829c3b720a5 0x450404850658d9e 0xc4c2838aa30216 0x287c159506b8efa) (w 0x32f4143844b18e2 0x1df4085906b0122 0x141c0088e491546 0x11e23bec0690626)))) (q (q (q (w 0x184c7a681fb1006 0x131433c8535162e 0x2b3e1418ace943f 0x3a4a65ec5371385) (w 0x1fcc22d42418482 0x15cc4338a268fe7 0x16ac1a6851ea0d7 0x9dc87b451f8dee)) (q (w 0x3bd446f891720fe 0xac246fc8ef123a 0x2b248ecd3d1f26 0x2a047bd4f9381e6) (w 0x28627bdc9291616 0x286601b8fcf235a 0x90620b82410821 0x28647aa8d6b1de9))) (q (q (w 0x22aa77ad1ad1c46 0x23dc47388c110de 0x36fc45e50759262 0x1d1c31788f311c6) (w 0x1b547da88871826 0x181630289169f6b 0x14847778fab11bd 0x3bbc7bd8fb50c0a)) (q (w 0xc3417e8c1b1186 0x181601b8e2305be 0x281a46fd0991af2 0x3d1c47382772046) (w 0x23dc49488c11156 0x2a1a503ceef1262 0x3bbc77a4fab8c5e 0x1b54440880923ba))))) (q (q (q (q (w 0x12402f8d63140e 0xe0476082b1235a 0x1aac69d84fd11be 0x15b484c86051f8a) (w 0x388c3078c750c1a 0x244a46fc0370c16 0x333277aceef1dea 0x182c77a507b9d9a)) (q (w 0x281a77ac8df0502 0x182c71185df0616 0x41f63068381061a 0x1594016847f0005) (w 0x14342a784d1099e 0x1e2c3e9882f0a22 0x223c44688931012 0x1aac27e8943235a))) (q (q (w 0x246c473862f20fa 0x3bd449888f71252 0x182c711857f061a 0xa04777826d006e) (w 0xa14143800b0832 0x1814353447f91be 0x3ed2302c72b17f6 0x177c4618f7b235a)) (q (w 0x3bbc23f8c1b0c0a 0x388c01b88df0502 0x97c553447f8c16 0x23cc45e88a71202) (w 0x230e3e08fa68c0b 0x2fec46fcfcf111e 0x388c7778c1b0e56 0x3f146bc491b9226)))) (q (q (q (w 0x182c48d828105fa 0x23747d588b69237 0x26ec36a866720b2 0x223c4468a0b1086) (w 0x145c27e8a071eaa 0x41442d084ed139e 0xa0415b8eef232a 0xc341c08ec50d02)) (q (w 0x1ac489891b232e 0x388c63a860d08fe 0x1b546c0447f8c16 0x46b45f68881111e) (w 0xdc1588eef0092 0x31d48cb830d1ce2 0x183469f860b1c46 0xfa248dc47f0506))) (q (q (w 0x8140bf8b411dd6 0x24c614186cf0ada 0x2b424a1c4531905 0x2a9e23f8a078506) (w 0x12e436a84bb0651 0x10c401b91ad1d9a 0x17cc00580271722 0x32406382030bee)) (q (w 0x1b3c7118aa50686 0xca61a385430506 0x23a44838aad1159 0xd1e1a38e231432) (w 0xe6c1a3888b18d5 0x31d43058aa70652 0x34fc48d89312136 0x15b423f86cf0c1a))))))))) (q (q (q (q (q (q (q (q (w 0xac402f8d628653 0xca417e8a551f8a 0x11fc1418d3f2136 0x182202fcc750c1a) (w 0x1b2c10380270c8a 0xf743fb8a4c840f 0x2c84d8435040e 0x351c66d80431ac6)) (q (w 0xbf47e28d3b1a7a 0x1a0c84c860f0c1a 0x81e2b6805f0d96 0x1b54194c8c31101) (w 0x46b478d83478d6a 0x46541a68ecb006e 0x182c84d8ec11d0a 0x42643078c750c1a))) (q (q (w 0x2a23fc2070ada 0x14243fbc88b1722 0x17c36586ab1a7a 0x225a445c56d08fe) (w 0x592456c89d1d36 0xd1c48848e982fe 0x1fdc01b91ad1d96 0x17cc0de88e9120f)) (q (w 0x15b4365860b0c8e 0x246e76588c2837b 0x39a2498cffb11d9 0x3c6c35a891b1102) (w 0x5fc04d8e5f069a 0x182c445830d120e 0x1b2c341909918ea 0x26e103856d00be)))) (q (q (q (w 0x1c64304811b1ccd 0x182c0de89070e36 0x1b2c34181df1b92 0x1a7c186860d0ada) (w 0x426402f809b1f8a 0xd0a04dc2070ada 0x19142f9802707b6 0x2aca0dec6cb0c8e)) (q (w 0x3dc0248bed1102 0x46b43048911067a 0x1fdc25780370a72 0xf64850813b004e) (w 0x296c38c904707b6 0x15b4365909918ea 0x6f43d0847f040e 0x26c305860d1a7e))) (q (q (w 0x10d425c488b80be 0x14e476a800b0862 0x1c4c85080270fee 0x182c82383db07b2) (w 0x1b2c341909918ea 0x34fc0de82070ada 0x183402f809b0986 0x2ac446e43d99116)) (q (w 0x46b4445c8a111f6 0x2d043fb89079d9a 0x15b4365860b07b2 0x6f43d0847f040e) (w 0x26c02f860d1a7e 0x2dec12f8e2e8137 0xd7444f41bd9356 0x3b2c0de8901120a))))) (q (q (q (q (w 0x227484f88ea837b 0x238a0dec1bd11ee 0x236447388db20e2 0x96476588b3037a) (w 0x164a0dececd006e 0xa4c0de82078a12 0x22d417588da837b 0x3a5a12ccb7b113e)) (q (w 0x6f402f435d873a 0x26c141828104da 0x1a745c441bd8c16 0xc2c07683b1015a) (w 0xc4c63a80650d96 0x220403988148617 0x3b478d89a7015a 0x3b2c0328037069a))) (q (q (w 0x2b21ecc2810506 0xd1a23fc0f71d8e 0x32dc63e43479d96 0x47c1a389291616) (w 0x14e401b83d908fe 0x46b45f9801100ca 0xc2c67282810506 0x182c0de83130022)) (q (w 0xa1c140805f18ea 0x1c9c71e41bd8136 0x46f4476430b861a 0x1ad448d888111f6) (w 0x34c4077830b1222 0x1ac22484ed0a2e 0x183c63a860b037a 0xa0c140868100be)))) (q (q (q (w 0x26c14282870016 0x19148c78026837b 0x3c348c682878c8e 0xadc6de85a701ce) (w 0x177c05580a3014e 0x6147378b7d17f6 0x15b40de8311219e 0xa0402f860f18ea)) (q (w 0x37d202fc09b0506 0x59469180af0402 0x2c69880e901de 0x45042778681098a) (w 0x1a942ce859b139e 0x15b40338dad0a0e 0xce443f409b98ea 0x260c30484a70016))) (q (q (w 0x191438c84af0966 0x2ae365856d1dd2 0x1a244d3891b1101 0x24440558df71eca) (w 0x2282055c05f0c16 0x237427b81bd80f2 0x3efc47642019d96 0x204c3e683479196)) (q (w 0x145c27743d98402 0x221c14c86dd0092 0xd643e787ab0f6a 0x226223fc6891f7e) (w 0xb7c2cd847f0a06 0x13f44768aed0d4a 0x244458386b507b2 0x1c64257860903c6)))))) (q (q (q (q (q (w 0x37ac1e880270c8a 0x411c04d80ab078e 0x17c305856d0736 0x2ba04dc0110d96) (w 0x269a055c0670a0e 0x1a241ac85031d86 0x232c45088ed11ba 0xd644aa834a86b3)) (q (w 0x43c25389110156 0x321c231873d022a 0x1c6c32285f30be2 0x182c008809b0e3a) (w 0x26e365805f18ea 0x228446e8aad11f5 0xf664bb88ca86b3 0x23223fc3591221))) (q (q (w 0xca44d345399a9a 0x37dc7908f650d12 0x1124263800b1a46 0x3b407184ef09d2) (w 0x141c0338ecb01de 0x17c04d872708fe 0x7fa076c60b18ea 0x13140058091022e)) (q (w 0xa467638291098e 0x1b7635a8f650db5 0x22046fb85171e42 0xa441c888c301ee) (w 0x2ac05b8ec70d3e 0x19c765801101da 0x26c393847f0a0e 0x26e3058c7500be)))) (q (q (q (w 0x2444465805911d9 0x11e42578b3f0a3a 0x4012055c6cb0c12 0x220c3da8ac71076) (w 0x232c34489a71102 0x9c16e8ec91eca 0x189432386450e22 0x54c0aa89110156)) (q (w 0x1a942d3903102ce 0x1834305856d1886 0x2c82886cb00be 0xa4653688fa81db) (w 0x23ea43fc0c703fd 0x2cdc25f84bd1a22 0x41444658689166a 0x3e443f8f650d6a))) (q (q (w 0x191c3228eab004e 0x2e3a459c0d30c4a 0xf7c38d87210d3e 0x1a7c5ec48c38042) (w 0x1a2469048d98e36 0x12e423286b51196 0x1f2c1a348eb8e26 0x232c34489a710f6)) (q (w 0x1aa4166816503c6 0xe6c1eb8f6511d6 0x22c0d88f6311b2 0x1b2c48888b31186) (w 0x1184263800b0d02 0x1c9c4d04347898a 0x3b42ce834691b3 0x17c63a860b0ada))))) (q (q (q (q (w 0x26c46c860d0986 0x3b626284c70d02 0x3b403383071919 0x26c46c801118ea) (w 0x3a042578d0481db 0x1a04365872105ba 0xd1c1ef80d0868f 0x2eca1a3c39119ce)) (q (w 0x2444459834707ae 0x136426e86ab060e 0x131400580ed0b36 0x31d42b68681098e) (w 0x182c04d88d900be 0x273c1468b7881db 0x15b40768683186e 0x3b604d86cb18ea))) (q (q (w 0x463438d84771d55 0x118c25343478d96 0x1a741a386450be2 0xa3400584491802) (w 0x15b48328683186e 0x26c365805f0c1e 0x2e3c38e434781da 0x24421efc69d0d46)) (q (w 0x3aac1ef8c431166 0xf7e36586470c8a 0x59c0aa80ab1221 0x15b462185a72062) (w 0x2c02f860d0c16 0x12bc1eb8e808157 0x1c6c68c808b1ec6 0x1a7435188c30e32)))) (q (q (q (w 0x135400583df0156 0xd1c34084c7098a 0x182c2b680ed0a0e 0x26c365805f18ea) (w 0x2ae26490de8137 0x20243a38a731ed1 0x1b7c1b18881110e 0x17c48888fb1196)) (q (w 0x26c30588d9235a 0x12403980b281db 0x22045058bed09ee 0xd1e0088037169a) (w 0x1aac1a3869713ad 0x2fcc07683071222 0x3002076c60b0136 0xd8c549843b0d3a))) (q (q (w 0x232c12f82ed099e 0x2b1c3a388b71212 0x220444188871012 0x244427e8037169a) (w 0xd1e82888fb235a 0x37ac1e68267072d 0x142418383470e4e 0x1834305856d0156)) (q (w 0x26c365805f0c1e 0x302c64340ab81da 0x1c9c64287a11cba 0x13248c6868281db) (w 0x9c6438ba9095e 0xe5e3658deb1816 0x1c6438e864513a1 0xf7e36587271bd6))))))) (q (q (q (q (q (q (w 0x9c04880051751 0x105407883d11b3a 0xc5c1ef82671c7a 0x1b2c3938deb026a) (w 0xca436e40918a12 0x2446fb8f211d96 0x3dfc1a34091a35a 0x37ac13380ec8653)) (q (w 0x24419480ed8e4e 0x31d4306860b0ada 0x26c365805f0c1e 0x1b7c46540918156) (w 0x133c47d88091102 0x46b401b89091222 0x3754465432997e6 0x2d3444087b511ba))) (q (q (w 0x3ba443f43479222 0x140048f1f004e 0x241435a8c4c8b37 0x3b636580ec8b3b) (w 0x232c45b816f14f9 0x24441a386b5189a 0x3b2c8d680371212 0x3b40b7c8fb0652)) (q (w 0x183c306860b0bc6 0x26c02f8c7501a6 0x2d8c10040ed8156 0x2fcc1a689110d6a) (w 0xf7c1338317072e 0x5bc3938deb15da 0x34c307856d0bc6 0xdc365805f18ea)))) (q (q (q (w 0x2ac305809b235a 0x2312048c0ed0122 0x18bc82b409b91ae 0x2ae344890d11ba) (w 0x182c48889131196 0x244a076c09100be 0x3fc3c4416f8122 0x8e461c89e12122)) (q (w 0x13f47678fcf0dfa 0x2214417887b1352 0x2fcc0248ccc81ff 0x1dac3958135016e) (w 0x388c069830701fe 0x22844408809235a 0xdc71191ad0daa 0x24c029907a81ff))) (q (q (w 0x1b54440880901fe 0x31d401b8e23235a 0x5bc076860b0122 0x2a7a029c9090022) (w 0x309c4668d8b0d22 0x388c02f805311a2 0x14e0b7860b0122 0x397407184130819)) (q (w 0x38e18183c11f7a 0x456c42c89a91a0d 0x4c2ea86cf01c6 0x3c1c49488c12046) (w 0x183c63a860d00a6 0x3b4305809100be 0x23b2009c03702de 0x38a029cecf076a))))) (q (q (q (q (w 0x1a2446540e38d9e 0x14e488805301ff 0x3b402f860f01c6 0x182c3068c750122) (w 0x26ec1ec88fa81c7 0x2c8428135911a 0xa2479d8b91098e 0x14c4888ecf0d9e)) (q (w 0x5bc711805f0ada 0x182c04880ed0026 0x3d0c785401381c6 0x4d47dc40538dfa) (w 0x388c48889131d96 0xc548ed805f0c16 0x5ec2d384d516fa 0x15b426384c50016))) (q (q (w 0x1672048c0130bbe 0x347446e40e38a3a 0x38c4bb88810f82 0x260c1cd819308ca) (w 0x8143228b3102ca 0x3d6a071c6890b36 0x365c79482c91046 0x282c0ed819311ba)) (q (w 0x8444082690f82 0xe447b280d1134e 0x3c340868901c6 0x244446586b51d96) (w 0x2df416f83150122 0x135426e84d923b6 0x36f4005817b0b4e 0x182c2b684c7098a)))) (q (q (q (w 0x177c02f860f18ea 0x345c47640918026 0x415445088fb11ba 0x38e4aa8ad081a3) (w 0x31d44e7844901a2 0x346305805f0122 0x1a24489836b1ea9 0x102420089111682)) (q (w 0x1ab483c81e11c46 0x34418a88cb12b6 0x31d430589cf0b42 0x3c04885df00be) (w 0x2d32068cecb0026 0x2ac61340ed81fe 0x3094765805f0dfa 0x220443d8a0b1352))) (q (q (w 0x34427e805f01da 0xc544ad89111c46 0x182c23f860b0026 0x147417780588157) (w 0x232c45088fb11da 0x11242d381671222 0x437c341828d0016 0x17c305872b0d96)) (q (w 0x2442b690650bbe 0x16600980ab2196 0x26a44868aab1225 0x244476780ed10f6) (w 0x16462180919c46 0x177c02f860b0156 0x1660098dbd0026 0x24618a895b0121)))))) (q (q (q (q (q (w 0x34842888aaf0ec9 0x13cc6198d0f0f36 0x153c24188fb1196 0x21ec3d68a0b0afe) (w 0x13442678885105e 0xdc440880917e6 0x2432048c091235a 0x24448840ab8d2e)) (q (w 0x1b5448840918156 0x24248d680370122 0x24435a89108123 0x17c00980590bc6) (w 0x4e3058c7501a6 0x94010854519e9 0x146483140918d96 0x225c3b9889c81a3))) (q (q (w 0x4c40140ed913e 0x5be63a8802826b 0x245c47790692035 0x140454267806e) (w 0x1600280cc8117 0x332046c0070119 0x1c06740cd800e 0xa6014800a800f)) (q (w 0x2a021c0430015 0xf400540398072 0x106020800a807b 0x2a022c0450015) (w 0x174005403b8076 0x32e065800a80bb 0x2a064c0c90015 0x1314617400b80c6)))) (q (q (q (w 0x33e31f8a7a80c7 0x842146c2890f65 0x1a4c68342118ba2 0xd1e140899c8653) (w 0x23a21b5c2851265 0x13fc5b04397850a 0x10262e8903287b3 0x3572209c0cb2255)) (q (w 0x1a6c65744c78d0e 0x14ce34385328b37 0x265204ec5030139 0x1a4c279459d89fe) (w 0x183e35b91bc8c1b 0x1ef2323c69912c1 0x9dc71c46a38d32 0x1b760048eba8d5b))) (q (q (w 0x475236fc63f20d5 0xdc530476b8d22 0x1ece373901c8f13 0x1aca3dec69517a5) (w 0x1a2466b46b38baa 0x227634b906090ff 0x392a459c1151b69 0xbb466148c38ab2)) (q (w 0x23a634c8f8491af 0x2a0a475c55920d9 0x3b947aa48ef8d2a 0x246e37d892c91ef) (w 0x18c2310c0090c41 0x13fc50746318ab2 0x24ce37d8e24925b 0x1d124b0c69b20dd))))) (q (q (q (q (w 0x3b7c479468f8d1e 0x23ce01b8bec8e8b 0x1ec24cac68d182d 0x1a1c3e447b18d1a) (w 0x16de34c85b68f93 0x18724cec6851495 0x1a2c3dc461da062 0x1a2e34590828f73)) (q (w 0x2ae23fccee10ff1 0x1a345f749a18d32 0x274634c8f5e934f 0x6d44f0d1990d05) (w 0x1c8c66c45bb8b76 0x21ec4d48de0941f 0x5f402e4a19956a 0x223c505860c9497))) (q (q (w 0x1d741d791ca949b 0xebe13b87350e62 0x1ac27485370da1 0x1b4633c86771396) (w 0x112c2248a4b0039 0x19dc03389c30b46 0x29ee63a89ca9497 0x29f62ba85771eb9)) (q (w 0x175c12f80db15e9 0x2eac0bf91989507 0x2aae37382b4954f 0x45e2558cb4712ed) (w 0x191c47787c30cde 0xbb413783a90336 0x1f0e28386aa8cdf 0x21c629088711b3d)))) (q (q (q (w 0x2ad63c1880509a1 0x223c404853b099d 0x2ae628c85d10ed6 0x2af655e8f511421) (w 0x2c2e4ea91ab103d 0x34f4598c56f0015 0x19ba59ace3b1ffe 0x2a1a337c62f0baa)) (q (w 0x364259bc6470ce6 0x2e540054b478a0e 0x2de608b808a96c7 0x2a5bdc2d51326) (w 0xa048a986830aea 0x264c08b8e129713 0x2e3e17e828105aa 0xbf414081b516f5))) (q (q (w 0x21c205813896f7 0x440598e491546 0x141c3bf806918e6 0x2a8e17e82811da2) (w 0x3fb25caced10ef9 0xf347a54ba9895e 0x160464e4bab99e2 0x3dd408880cc8b03)) (q (w 0x2ecc08880049767 0x56c8bb87628223 0xb540888341048a 0x100c17b83c1139a) (w 0x3a2217bc36f0506 0x19fc16847638502 0x10c01e80b285a3 0x23ec55888ca9767)))))))) (q (q (q (q (q (q (w 0x37e2558c90b116e 0x2f4e28e8d210bca 0x29b4444c8890651 0x9c7648b1e97db) (w 0x350c102911d1f6e 0x41943678ca12332 0x27c25f7c5730512 0x1a4c7804c0b8bba)) (q (w 0x249260bc8ed0df6 0x2fe45094c258336 0x309e2138c0097f3 0x409444c82eb1189) (w 0x23743618ff0985f 0x5a64c681689873 0x9c41a782ef0e5d 0x1cbe45088fb1196))) (q (q (w 0x39024c6c69b1aa5 0x93c79a4c6b850a 0x31f6319905c849f 0x234446290c30ebd) (w 0x3c41a0475f9192 0x321607281109907 0x22bc37d85d50ebd 0x25ac323475f91a2)) (q (w 0x323635d875e92d7 0x2cc264ec6cd0695 0x270c27285a9200e 0x139658b81870a6e) (w 0x19fc37384490b51 0x270c0c384e5056a 0x1be2272c537162e 0x3f446368cff0d42)))) (q (q (q (w 0x2a9c27484ed0896 0x3e4434f82ae995f 0x1b9c33b86f9030e 0x11247e88c6d003a) (w 0x32de657806b0896 0x1e3a598c5711661 0x139c59885a9055a 0x1e3e5538caf196e)) (q (w 0x13b42d084491555 0x1e3c4e1806b071a 0xe2c272478f954e 0x1e3e3c784e5962e) (w 0x32be33f91d90dcd 0x32de13b819b11dd 0x17b210bc281042d 0x29fc5964cc392aa))) (q (q (w 0x32bc15b476b8ed6 0x11243734a7f8566 0x61c62784eb0562 0x2e4c6584caf94fe) (w 0xe1412082ae99af 0x33661a682168483 0x33624c3c98708e1 0x17640ca4cd98092)) (q (w 0x339e2578608832b 0x13aa5c4cb891f0d 0x33d659885918b22 0x34664868627121d) (w 0xc4c2838e49191d 0xb9c71788ec991f 0x3c8c15988dd0506 0x59c5f991c10092))))) (q (q (q (q (w 0x2024484890b1576 0xdc3c488811072 0x97c0088313191e 0x29541d388dc9a9b) (w 0x59c0b8834d1762 0x2bd47368861024e 0x20e456387471576 0x367c4408883110e)) (q (w 0x353445082f31216 0x19ac48888fb04be 0x17742e7862d116e 0x24426a6cd190bb2) (w 0x173c3358d4d1562 0x243c68c85d90bba 0x18a631489129563 0x1c7c08c8e130f65))) (q (q (w 0x1c9c1e689f716f6 0x1da428847b3861a 0x242421f843d13ef 0x208c46e4d4d9b5a) (w 0x353445087b31aa7 0x2aec465816b02e2 0x20e450587ad0c9e 0x367c6ac888110f6)) (q (w 0x173c335890b0a3a 0x23b468c85d90bba 0x189455886290f42 0x199c2f28d2082d7) (w 0x177445b866b02d6 0x5ae48789111a32 0x219412083cb1a51 0x27947e143cb8502)))) (q (q (q (w 0x179639186c50a12 0x22dc47d886b1195 0x17948cc8b89121e 0x23b41e685e114be) (w 0x9c2598a0f07ae 0x1c8c3628dd71fde 0x5ac312857f15fa 0x34642ec890a8bcb)) (q (w 0x1dc67445e58bca 0x17942ee8d188c53 0x1434831874e8bcb 0x1eb410988291782) (w 0x1344402880b135e 0x1464465886d0092 0x23ec484862d10d6 0x19ac48788b71216))) (q (q (w 0x34642ee85d9006e 0x346452f82d117e6 0x12cc2f283070efe 0xf341eb802711da) (w 0x375c5078afd1fde 0x244c0b587230d8a 0x88467e42138c4a 0x1bcc185830d05a3)) (q (w 0x2b740ef8bad0dea 0x1c8c362806f0fde 0x34c4168430b804a 0x31e446242d1962e) (w 0x9bc4c645e59132 0x9bc4a547b385ca 0x234c45f88e505c6 0x156c34d89948fdf)))))) (q (q (q (q (w 0x451c02e80ae9017 0x47940ef40af8a0e 0x1b14037830b0efa 0x202c465430b8e46) (w 0x243c45b890b11ba 0x19ac2a2830b1017 0x1b146eb8afd0b9e 0x18944898a0f0e46)) (q (w 0x17642ee821302d6 0x325c168416b9a32 0x2fec8f28d992326 0x1c8c36283cf0622) (w 0xb4658e82628427 0x18320b5d11f02d5 0x22046c5430b88a6 0x2563498551012a))) (q (q (w 0xf3e4028a0919bd 0x3392432d0290fcd 0x2e4023486b861a 0x3354307494b80e6) (w 0x1c8c352460f9b7e 0x15d40058e08931b 0x202a4cac67f0aee 0x19ac489886b1886)) (q (w 0x297e519911f02d6 0x244a558c3170f85 0x2aee0b5911f19ca 0x232a56ec4b315f9) (w 0x114c1f6876d09f6 0x15ac2e381930f0e 0x267c27e830d0c4a 0x54c6004bad8e4e)))) (q (q (q (w 0x1a245e94c798b4e 0x304444c88ab0d36 0x2ac43358bad0fde 0xe6c51b87a1160e) (w 0x3bec39384b30e3e 0x171c3c3830d18f2 0x244c2b583030c4a 0x346488f8a5f1576)) (q (w 0x15ac62d471f82d6 0x1c7c69289128fdf 0x339238fcd19223e 0x1c7c48987272162) (w 0x337238fd11f02d6 0x28f433f82d5043a 0x314c60581af060a 0x28de18387c2843b))) (q (q (w 0x172a52fd11f1225 0x1a9c01382cd0966 0x283c39183dd0236 0x40c3a743dd95fa) (w 0x14342a9812706ca 0x1f4c3a386db0a22 0x154441488331376 0x4b412f82f30a3a)) (q (w 0x22dc488862d0a06 0xf7448788fb1142 0x19ac51b800f043a 0x1c7c68c816b0c4a) (w 0x12794be 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6936876269128998013175313805328408),(1,3689691126251171102738),(2,89620802142363),(3,107214867234971),(5,959373385405841557),(6,6937317024745069711352056777146409),(9,130307900358885),(10,224855228514332),(15,222656339492894),(20,13020446739),(26,15827531609519291531283),(27,1736821),(28,106663500800149),(29,106664641708181),(30,116011497177237),(31,633902378470293663220411883703),(32,106664641708183),(33,116011497177239),(34,116011497177243),(35,63475763668198435427893396),(40,2535603285633552143932917880659988),(41,115460902140264384138526838),(44,1067482319739986133),(45,12886147105),(46,959373384130699413),(47,1067482319739986101),(48,959373384130732181),(49,1031445275444158659),(54,534854480019694073211199348885),(55,16980074677),(56,954879131560116373),(65,873787398823288983),(66,3914975527546114269260367774613657),(68,873798943896756375),(69,89620802109591),(70,107214598766743),(72,140203504623791),(74,871548175663888964572884410393),(75,1153060608600219861),(76,579420018095510015956327317563),(77,9371810780640545595444),(78,1261043633482833940),(79,1139539913710649522),(84,70126220964840425878003848),(85,1884279),(87,4320673239034292190720052918665352),(100,873801142919995547),(101,873801142920011931),(102,107212988186779),(103,1148547663124029642),(104,1585315453050822687),(109,792306108288846555724913164332),(110,12544308436063486451741),(111,1585315451708350485),(113,1058471820607897787),(118,792339660444930361860221739032),(127,12080619637),(130,115465033918167734322659359),(131,15975159608603635302422),(136,10470252695),(144,292766414929125401),(147,128657156137071),(148,193519952306201),(154,8671005668466027520170),(160,13134604255219358687267),(168,139103993241793),(172,121510263480489),(177,139102718009525),(180,9445872505653001093288),(181,15705383023),(183,8671001154970526761116),(190,1062977070777606307),(196,1153048513569276057),(199,69823878622300145592844424),(202,129757876101316),(203,108203214782563847118331939),(206,886400735498763035597200547875),(210,63778437885496107359035550),(213,102816619552937),(214,70126220802706440843501704),(216,1148518522038804630),(222,10200997911),(225,1144028117692047542),(226,5192928245133132609799026356166697),(227,140753059111065),(228,8744797139563191902377),(231,633895727164406250445278077088),(239,77380661420827578235044022),(245,3800322046149255421993),(248,38387453538401382226673705),(249,229256563482677),(250,138553902006399),(251,75564874335441879278411949),(252,50581897404441),(255,1058450378587398298),(256,1540357528612962392),(259,1148534466165514392),(263,15532613406614914244649),(264,1612345298225913903),(265,77078356106904328266588341),(266,126037527299839698288935004),(267,103366375415956),(270,71939646596757716448125064),(278,1342104578082299938),(279,1914094719731540015),(281,874061836851331264239381446741),(282,11806208974138999431207),(283,38386272807148185243189276),(285,128452426897000134244384806),(286,1139516821349032104),(288,633901771793477300344723931296),(295,131405465510039),(297,11806208973588639588377),(298,111225234156640653428375580),(300,864791195288797241),(301,1657385142991560745),(304,104465887043750),(305,9445872513898197254300),(306,58337681405931763935813792),(307,5111746645579663416925184821362772),(323,77682892826207030642688150),(326,1058448729051619482),(328,1657430223371436073),(330,11363464596172608667668),(334,313097664459816564970450915824247752810549),(335,5071186778737607276167415532298391),(340,68614510215940685220487349),(356,767579045015889507946433273894),(360,633901773896644844668277391548),(372,77078245219249010892988589),(378,1139539913710731452),(379,1053948428227633333),(383,1040437629345521833),(384,869297544701878422),(389,188029844054104),(399,2373306874231524143006614653575193),(401,3947895998188773302313),(404,25636626542),(416,855787295844155546),(419,846777347407585433),(425,94905178138070439944405021),(427,2892097),(428,105565331325053),(430,37783211800348677456191513),(435,36876591411788274305744937),(437,99517145047188),(438,115758705980227952251953193),(445,68915856105527763876479064),(448,112163139592373),(449,8523224525002509721750),(451,139101912703165),(452,1139541013222138045),(455,5192923331761203860032088981323956),(456,1135012671898730676),(457,3187019),(459,8449626698791972552867),(464,1153061708313223390),(469,227057674862654),(471,427414925750045396263407443350053695242258),(472,8449581664444295094420),(474,9371756729744275439675),(475,15302484165),(478,23576414949485369715179550),(484,113262651236535),(485,633901771793477301444436885656),(487,187475256082454),(492,69827377668166),(494,9408979019155050913975),(495,140203504943297),(497,1144019871287689398),(498,193528878268448),(500,5152351067382543137367164389277866),(501,93700237387201062685180021),(503,58035154767076532647796800),(506,11806208975238779568157),(510,9334921801040624099485),(513,869297544702107805),(515,9482495752530923241638),(516,13134604254669602988077),(521,75566497675943613354492063),(544,178126521458757),(550,8560329705973794488478),(552,130307430449349),(575,138551351492760),(577,193519952699461),(591,8633895965198249590849),(592,38388006990243397802205209),(595,1031441426213814467),(596,15495760461860801429574),(598,75566645434563580304875690),(611,208915598762069),(612,14228807843),(621,210564664754202),(626,1139536614638919861),(634,209462871244822),(637,3246942239186923864089),(640,954865387798986817),(642,1531292598487392281),(647,100617462005783),(655,419269917953149663688965542064710037708820),(660,23623016525),(662,1531272257522278429),(663,4612181471566171217973),(664,4686004455216343588905),(665,1711436586065502285),(668,1126024163871621271),(669,8539208914970017890589487953256517),(670,139654017663206),(672,1126026914664079523),(673,2080991),(675,1126025815018348707),(691,11437553315291949621270),(704,51177630847327096981725268918852296754),(706,881444743842984925566052040722),(708,1603372184033337412),(709,31435797993686594593783844),(710,108203214782563847118823494),(711,70428378623756191166537896),(712,70428378623773785366085780),(713,140202229637301),(714,15906660549),(715,69825901297686),(717,188022394380319),(718,1540295950659657807),(731,68628656687126821508459115898359701527),(733,75566460949101296263512231),(745,7220825052122675318838446948319250),(749,1040457421292904614),(754,55012766304913394867011634),(757,1148544913807695977),(758,9408879935013969682610),(769,1071986469458493610),(770,569510453373561912382741987430),(774,188025011896390),(775,4612100385331193765929),(780,139103791751349),(781,9335124487216333217962),(782,310372747068467390952825149006305519484992),(784,581901944684940443942466732190),(788,15975173134245991538713),(792,13578415991794927706191),(798,70126220825224439517225110),(801,927847638929727662),(803,93695551328666912121307177),(806,71636972352453842398707867),(807,1603340297994412073),(808,9445872502353325154473),(809,1144045712696787135),(812,871606506408422804928934092825),(821,1917051),(823,4685936901221664596009),(826,15938536383718563266610),(837,69288058031466275426581993410924003349),(839,302093036513287634981631705113),(849,3800484176835083935785),(854,11437553315291949621273),(855,9445881521098727342267),(857,4612167960216727887913),(860,564558692994874791719801880617),(864,1144028117692047546),(872,42208080335360024797439923760531980469),(878,125908309844131),(879,77078245430942384246014138),(883,13020602547),(887,572015983528304678),(897,210015244632126),(898,1153061708313223358),(911,15705055343),(918,213859441066002),(919,7084360455806452932667),(920,216058464321554),(921,216059135492124),(922,218257487577106),(923,15385116046008651669554),(924,222655534088210),(925,231454110580806),(926,14966964375),(927,20273120547288536370527401496795299881),(928,4612140914429103874089),(929,3481957),(930,792351145461658711015782809702),(931,3547457),(932,227057674960958),(933,3252489),(934,213310356422684),(935,3947941027037617307676),(936,217708402933788),(937,8458710629300509256596044072370197),(938,222656205258780),(939,15495544262687186960406),(940,213860246470686),(941,75566645434563579096678556),(942,217708537167902),(943,569510453226042011784687075380),(944,93091568047714663261380649),(945,7600927854263769931926),(946,3925075449952871142580004537969310920960335890),(948,2804202369217804386331),(949,69825901404198),(950,12415664182),(951,126941159077133091793756210),(953,11806208975238712434729),(954,633901773896640339969205616837),(955,3547417),(956,3186971),(958,959366788336124057),(959,140751784042649),(960,15643388478539210440754),(961,15237560108917600305202),(963,130857387729094),(964,208921437380730),(965,15532708014096953131058),(966,15790962431128886853682),(967,139103590588597),(970,3252519),(971,56826890396704750543277495733033615378),(972,140204712665275),(973,6896266883173733652932181782749237),(974,3547433),(975,104584074122613847488815138),(976,140203706032315),(979,3514711),(980,3514715),(981,3547451),(982,3383643),(983,7969952822024561991833),(984,2474746156023767941341239402995753),(985,36876517584258142478704665),(986,3449141),(988,69958675696886884148716278478306713655),(989,3547445),(990,572020930927616055),(992,3449143),(993,127557644517529),(995,3547447),(996,229256563998805),(997,3383611),(998,3416379),(1000,2842939),(1001,3416411),(1002,9445872513899808063692),(1004,140751985352857),(1005,8154433775211216740500),(1011,1720444884563271739),(1012,15385134061507276718130),(1014,3219781),(1015,8707908164913420738729),(1017,1751956335375212610),(1018,3252551),(1019,75566534713559592830648482),(1020,4746559272451342502883809299480614),(1021,3219787),(1022,38387748726837308958367797),(1023,75566645434563580237725866),(1024,32039412254177979615510556),(1025,1062978718837366954),(1027,46733606690845),(1028,3449173),(1029,70730572982507517779066984),(1030,1040457421158785193),(1031,4650170900444703278973109591625411916160270354),(1032,2810177),(1034,231455117213718),(1036,1612358492500041798),(1038,31133566367625808347283497),(1039,1153060608600146101),(1041,22951682073),(1042,292173496603584993958035849254),(1046,3023201),(1047,3514721),(1048,38387748726843908242759733),(1051,3416421),(1052,3449189),(1053,93091568025199964062130212),(1055,1661887093284462633),(1057,3449191),(1058,3481959),(1061,3383659),(1062,3416427),(1064,3481963),(1067,98967523492005),(1071,1067481766225600674),(1072,11806208974138462511129),(1074,4686004455216343588889),(1075,9224444022773874507949),(1076,302077016844076556262427672617),(1077,140203303379125),(1078,68915560935102388437794964),(1079,4685869343928719056921),(1080,37783285817031645182205977),(1081,572020931531956274),(1082,623997346445266223230250221770),(1083,14020552415698735562811),(1084,76171551079744411008540867),(1086,309521886338780708079892103216),(1087,37783433282878050377572372),(1092,24764211310),(1093,864791194214563928),(1102,4501528028172660531250),(1110,3772944180076203940478927766036504),(1113,9408965506157010739355),(1121,13208400242012121243686),(1123,31905244872720457736527122280273903666),(1131,37783433282878050847334441),(1132,140202229637303),(1135,4665429634036735767131080534966334),(1140,13208922691454800551991),(1141,4058747622507420246057),(1143,314473646274547786197221392422),(1144,1135037413527748773),(1145,28254568468),(1146,14094366416893698367606),(1147,14094348402495188885626),(1148,792339660297410461262166843446),(1155,1135023667216302232),(1165,14094447508078491328630),(1166,574473396389772863569915166877),(1170,2474746160557239764895549119455270),(1174,4686022498753656176702),(1175,9224218816401206755482),(1176,11806781000569364742204),(1177,115461713797001428335509614),(1178,8449581680390569484436),(1179,1040457421293019305),(1180,9224444023324234260675),(1181,1711436586065240109),(1182,215509513912350),(1183,2877989338365145890834),(1184,4612235513111626817577),(1185,231460553277528),(1186,1153048513569521857),(1187,9335124487216131555484),(1188,139104127639708),(1189,63475763668198435024232471),(1190,30528513202539431115063314),(1191,2804202360970796040210),(1192,13208400240362920927270),(1193,75566313352630710262341819),(1194,13020651699),(1195,1139541013624758459),(1196,71335072983970160288563362),(1197,1148543812014375081),(1198,1126029114962755762),(1199,414377898653687833),(1200,36876517584272436398317593),(1201,11437553318590417354777),(1202,75566018042581648525205658),(1203,12544457070244822450261),(1204,427446162912244386470158854985494244532263),(1205,108504892618946119511457833),(1206,3800380596242677555223),(1207,1126025815018324131),(1208,1153060609606656203),(1209,2231322579063310815410740550508580),(1210,140752991887513),(1211,1711436586065338421),(1212,70126220964840976305021097),(1213,37783212003037051785543722),(1214,13355992209000575574090),(1215,1040444776640749731),(1216,13355992209000575574058),(1217,1071985917487964323),(1218,8560320698774942400676),(1219,11990861072357764194370),(1220,76171551066228664860909738),(1221,13134604255219493412900),(1222,140204712984792),(1223,3383655),(1224,6247232247504869747649090561540116),(1225,100617462005910),(1226,69823878820476672145793192),(1227,188023401283663),(1228,11806488200064876847145),(1229,69824894451734),(1230,7220847336252419068362902609297426),(1231,140752992379096),(1232,1029997245772269737249755029554),(1233,1148557009039884481),(1234,139103791751351),(1235,3434452248608184778661538516841426310284902418),(1236,3383679),(1237,76169189644264559319416897),(1238,127557845819561),(1239,3416405),(1240,139102718009528),(1241,869299193969549462),(1242,1148524020402397338),(1243,140753059193013),(1244,3137845),(1245,3416445),(1246,8117540287063797440665),(1247,38387748618745421350051899),(1248,140752992084137),(1249,139104127590556),(1250,1720444884832141359),(1251,14020088509750529499195),(1252,104465887043734),(1253,71335183677961896317067420),(1254,869297544769233046),(1255,972894631594852509),(1256,8539149485384212424323263120162850),(1257,1860056473280381007),(1258,9445872513899740963004),(1259,15638241382),(1260,1148521271623344282),(1261,292768064666525721),(1262,75566387153117803982659771),(1263,140751985451189),(1264,1126024165952209058),(1265,8117526774614708166811),(1266,140751985369269),(1267,193522435817504),(1268,113262516822174),(1269,3137889),(1270,9445881521098727342287),(1271,210015244730430),(1272,8781695141208057634985),(1273,9298131907781208932548),(1274,37783433264874647655456788),(1275,856691382817524615842103656482),(1276,38387748726842259378315332),(1277,9445872513898734166197),(1278,127557845835957),(1279,100617461874751),(1280,71939794188723605458084010),(1281,210019539738746),(1282,2080887),(1283,1058471820607840437),(1284,3383639),(1285,3449175),(1286,210564396286022),(1287,140204713033918),(1288,1720444884831707191),(1289,70126220964859117508559014),(1290,5213205735924504865740070982402244),(1291,3137917),(1292,572025879938293852),(1293,828762948695810071),(1294,140753059094681),(1295,9335110968719795970211),(1296,6247546713595395000950996790067250),(1297,1067482319874220235),(1298,210015244263479),(1299,631424986570280011743347818668),(1300,1148557008100139191),(1301,108205059456970668183699511),(1302,126455112343653),(1303,9445872513898734166173),(1304,1044962122512498852),(1305,15302197353),(1306,188023401283654),(1307,127557644509337),(1308,1153060608600088763),(1309,7121298996998348021926),(1310,70126220762173494508462216),(1311,70126220802705891154796680),(1312,3947941025937434574866),(1313,1558304301116776491),(1314,11806208973589176557600),(1315,11806208971939909074975),(1316,93696104744503220824875030),(1317,76473819401111319421853845),(1318,210565000265798),(1319,140751784124569),(1320,69219341984065531151794349),(1321,75566497806546353012359327),(1322,103366375415972),(1323,93696104744501571624558614),(1324,3023205),(1325,1153061708312854715),(1326,1032497610030232486351093956709),(1327,17047568495),(1328,208915598884980),(1329,140753059094697),(1330,824256599686430870),(1331,210015244697707),(1332,77380587633784203992539161),(1333,8560329682332281020552),(1334,1657385142991724585),(1335,188022394380313),(1336,75566202501015186701631644),(1337,1531307442364391477),(1338,93091014622876103306715156),(1339,36876591452319024033611826),(1340,71335294344899594626162860),(1341,71032952223058239023390876),(1342,127008827957397),(1343,8449568153646822359188),(1344,3137847),(1345,7464719046296732660641459125714985),(1346,38387896071083227223572518),(1347,108202919607636519910039593),(1348,1067478467288015010),(1349,193520221036569),(1350,1585317652074078233),(1351,619042261631404247767808622746),(1352,819750800968704165),(1353,61150978811081677047066368205723729968),(1354,190225914478684),(1355,93091568047718511887687716),(1356,35667591805199002915881010),(1357,196271349350507),(1358,37783433390979287056089120),(1359,1715941285204770926),(1360,38388006990271438771683388),(1361,1040448624193347737),(1362,9224227824150620053658),(1363,1139536614102032565),(1364,115154538245347964873383974),(1365,873801693950935188),(1366,68723839262745),(1367,4612217497065192120373),(1368,127557644591257),(1369,208915598835804),(1370,2474746160557239886508683923177492),(1371,210562651455520),(1372,4685995468910628634709),(1374,69823350890521),(1375,4686022498755334045766),(1376,14093884494345342033979),(1377,340320919218619889317385456994921993273506),(1378,1126024165750956213),(1379,3481969),(1380,1153061709319880926),(1381,14020088513049064382517),(1382,1071983720276967590),(1383,1058470171340398773),(1384,1058471820607840434),(1385,828762948696850495),(1386,9224435015574619766895),(1387,1616862093402620014),(1388,15237506059673549897787),(1389,33249297254936598777561120),(1390,1148557009173995719),(1391,4058752127208102871078),(1392,4058752127208774107206),(1393,1126024165750923445),(1394,9224412494276874133685),(1395,38387748699820661211217982),(1396,8523418196279832281269),(1397,2535603293492750608089669339357206),(1398,140202229637304),(1399,9445881521098995851486),(1400,4612167954170957701188),(1401,1603345245931348036),(1402,1657381842846228521),(1403,1711437685778710620),(1404,210015244755054),(1405,1396149973036736537),(1406,140204713033950),(1407,23576045938027306682605586),(1408,1071985917756334243),(1409,128658296316003),(1410,65289853518029062678151320),(1411,102266796671027),(1412,93696104744501571624558630),(1413,9445872513899740962997),(1414,77380661420835825511833774),(1415,4624914331826504083257258937614487),(1416,1531287651155091524),(1417,633901773896640328971605983412),(1418,12988048123841177313312),(1419,139103053717676),(1420,1076488965346123938),(1421,15495828038947439312925),(1422,130307833233565),(1423,1040435979809480854),(1424,15436079223),(1425,17047142519),(1426,115459500160690985425125494),(1427,11585127268431583174682),(1428,1657385142790397993),(1429,9261310487121687404713),(1430,1612358492500041766),(1431,881511235242692595684165124132),(1432,1031449123533267093),(1433,3121521),(1434,70126147105802139089674409),(1435,7261870194180952373618037546737705),(1436,122608902586519),(1437,1711437685778710588),(1438,140752857792681),(1439,1148548761762881719),(1440,1058450378654703779),(1441,210015244607591),(1442,13208364209916567019555),(1443,8006846301925039898773),(1444,4353683833214512447513),(1445,1026913084218613784),(1446,25502392436),(1447,572022031043592240),(1448,1071984270166999111),(1449,5132068671380819584135387197849762),(1450,9224227824150619938979),(1451,125356406562981),(1452,139104060186811),(1453,1026937270186041428),(1454,1896084169512755236),(1455,9445881521098928734398),(1456,572025878059065414),(1457,75566534655011149279830165),(1458,75566645439072129009705165),(1459,9335110951675620638893),(1460,9224444020573777477795),(1461,75566018042582198885171357),(1462,9224444022774277382349),(1463,9445602264933326889115),(1464,633902378470226107574183706792),(1465,38387748686306561579532329),(1466,1135019818925662388),(1467,11806208975238712434713),(1468,105014300442775),(1469,1040432131384565912),(1470,125908578402473),(1471,1711437685778292789),(1472,1148547113099608242),(1473,210015244214327),(1474,626466575439337518188859728020),(1475,1071984270166769859),(1476,619039843521447562077590167720),(1477,9335110974768183673018),(1478,4538295389689775177750),(1479,878302544799252632),(1480,1126029113754673330),(1481,98966449619093),(1482,1040448624126238873),(1483,93696104730990772742447142),(1484,1630370142498906186),(1485,945856920660845053127605305462),(1486,864791192536604731),(1487,115460902140264387829555322),(1488,1044962122311155878),(1489,8338932739496235008195),(1490,14020579440595034865756),(1491,71939757146614470708412578),(1492,14966939839),(1493,77380661420842974015078583),(1495,7859182271295569412253),(1496,364816861537484828),(1497,65289779658988574517436552),(1498,1026926279431888960),(1499,96718677547955176495046704),(1500,70126220951332925597876386),(1501,14094177265709348806774),(1502,193519952699424),(1503,454917993223741458),(1504,23220150301),(1505,11806208975238779543593),(1506,3137857),(1507,1531279404549447757),(1508,38387896071086526094024729),(1509,459408398442840082),(1510,1126029113553281187),(1511,115759148765143262889959477),(1512,7140254967138965451719742316576792),(1513,37783433399999681994252338),(1514,6896269359053812223692731379671093),(1515,1153060607123529834),(1516,69520245219352135603650710),(1517,140751716941976),(1518,13134604254669602922537),(1519,948298946683981548703988490290),(1520,1441187618913329177),(1521,856730073757130737513176973404),(1522,126035202699308347970510901),(1523,75566571647587285198217386),(1524,1274554981986754578),(1525,4650170900444703278971900186190451370537222171),(1526,572017632795435049),(1527,8707921675711229157559),(1528,572024230268043286),(1529,1736793),(1530,9445872513899808063691),(1531,633902377806125290579614507190),(1532,4706091025564679440164791304700072),(1533,140752857768105),(1534,1153060608600244453),(1535,2679109),(1536,70126147164355531113824418),(1537,38387748699797568849616922),(1538,127243944051482240654024754),(1539,13134550210372348321833),(1540,202317522337869),(1541,1071983720075288745),(1542,756688303973269527),(1543,11806208973589243666463),(1545,1035933475935215680),(1546,126035018231867608928903218),(1547,9298185936131316842623),(1548,227807566732758231721431154708),(1549,1144019870952112191),(1550,102266125508775),(1551,1139539913912131748),(1552,216060813664274),(1553,1153060609606778941),(1554,20273120547286420528810988784975274025),(1555,574473397570414029930474307746),(1556,1053967669210669108),(1557,1053968768722395188),(1558,12544200349672429494291),(1559,819754098428944425),(1560,1540295949652549651),(1561,1540295949652500499),(1562,14564368408),(1563,1126029113553248419),(1564,15385404277484918947899),(1565,11806488200064876847129),(1566,9335110974768183673000),(1567,626473226413129483444362313896),(1568,105565599555647),(1569,140203303379127),(1570,4612208471722250657818),(1571,2892123),(1572,188026622754904),(1573,65289078637663483025604744),(1574,563017031415988298),(1575,69218973125759544814043284),(1576,127243279892103603696345124),(1578,93696104703966975552249878),(1579,302093037177424473629817077810),(1580,1148521271623344298),(1582,1540347630994841670),(1583,1342104577746755623),(1584,8449491592453157134484),(1585,9224227823600260194458),(1586,208915598581820),(1587,77380587633858431631794363),(1588,11474424317880851775538),(1589,1126026914664194211),(1590,139101912670389),(1591,3800349060048760324114),(1592,7859159753297432559769),(1593,959370086871089305),(1594,130307900350620),(1595,122608432717980),(1596,70126147164355531113824423),(1597,66497856770734982150938772),(1598,215511728971806),(1599,3991994021096221501342555311041302974355963922),(1600,30528513202534483111411730),(1601,7010605014608973611157),(1602,10403111061),(1603,16040845470),(1604,9445881521098190209182),(1605,414377899324776473),(1606,69520318997319581516685364),(1607,959372285894140040),(1608,11437260579666835947545),(1609,4685765759488022167590),(1610,11806208974139200823337),(1611,140751783927961),(1612,869298094457921700),(1613,38388006873149807222235177),(1614,9408695264337355686042),(1615,93696436785893249061896230),(1616,1062978720179380399),(1617,103915862737067),(1618,5071186779644412537542002412568741),(1619,500952138650474169410240706564168744157212),(1620,131403519197352),(1621,36876517624813079113383977),(1622,75564985024913520991813802),(1623,69218973125759544478572692),(1624,5111786248175313583494465213120661),(1625,127558852329635),(1626,589329887152247247434874732706),(1627,2576168110282608124565479020224553),(1628,4686022469614584635414),(1629,127008090030249),(1630,1139541013222367445),(1631,1396151622304178207),(1632,5071181814584447868599470671544474),(1633,9408879935013969739963),(1634,9372022455321329320094),(1635,619041354937053067384743846050),(1636,8449599696438547734707),(1637,4685999976358949240894),(1638,1531292598688981012),(1639,188022193053721),(1640,959382731254735013),(1641,7084360440963784286267),(1643,5111786248175313583494465213104277),(1644,100617461145621),(1645,69520023853916902279889046),(1647,188025011896342),(1648,139103791751352),(1649,186925366026308),(1650,140203303379128),(1651,75566645434563581378683050),(1653,855784546461073431),(1654,4316871413709347971098),(1655,10403119255),(1656,1153061708111863998),(1657,68915708509054978382643348),(1658,70428378623773785366085813),(1659,1540295949652582425),(1660,1071985919434211494),(1661,591805464076872770557117251720),(1663,1130506872912519316),(1664,102266259726501),(1665,105565801291950),(1666,13826089157),(1667,210015244697710),(1668,130307430326466),(1669,9224367436838580076701),(1670,1747451636101980226),(1671,1540295949652893763),(1672,2878034384807786692636),(1673,569510453373624978173438951476),(1674,767592343199653063989620260905),(1675,562985691509088281),(1676,15705358447),(1677,1585315453050822685),(1678,93696104744503220824875046),(1679,1139539913106489500),(1680,68727664967754),(1681,1058449279075770522),(1682,140203236270249),(1683,1148557008704118959),(1685,1153061708111470767),(1686,9445872513899338309819),(1687,626469297404211242196864245941),(1688,15906611389),(1689,1062975419295498403),(1690,37783433332437438159093807),(1691,3137883),(1692,127008090005673),(1693,8744675526429528965284),(1694,1044961019980849315),(1695,112162871140533),(1696,574473397238305076012289163428),(1697,1062978718233223331),(1698,55315034644333737875931239),(1699,8486326532155280474271),(1700,7121289989799294681236),(1701,65288783480752204265234568),(1703,619027450555939877247706792103),(1704,572020930927640626),(1705,22952722457),(1706,140752992379033),(1707,125359560949957),(1708,37783433336941040001318980),(1709,13245334269154263154750),(1711,20771662180299868196784403212772540486),(1712,8560081976655388672039),(1714,4685954935412054540329),(1715,792352354387397244354023620664),(1716,4612235511463701569586),(1717,1724947384947671125),(1718,140752992379064),(1719,9445881521098123124919),(1720,1657385142991724589),(1721,8670825501939333505178),(1722,12544673243026936209428),(1723,93091568025198314727579668),(1725,1144052858314293432),(1726,574473093789347045242760929416),(1727,1724948484660822108),(1729,1026915284316119205),(1730,188025011871766),(1731,4624948992938567546805386831249571),(1732,108203214782563847118823462),(1733,208915733127253),(1734,9371756729744879419451),(1735,572013784303386662),(1736,878300893853974677),(1737,139654890045668),(1738,13826056355),(1739,93696104703966975753502742),(1741,1153047963746369704),(1742,65592047962335586729246868),(1743,25502392421),(1744,855785096552456355),(1745,15385107025613982179396),(1746,75566645439072129009541283),(1747,69219120713224584049213597),(1748,125355802558629),(1749,1914087021606346793),(1750,140202028310681),(1751,127008962707640),(1752,819753550150434983),(1753,93696437024588977114882086),(1755,127557644394649),(1756,6678523088336269287572),(1757,7859128224800700661913),(1758,125908376952985),(1759,11806479192865622122537),(1760,1126024165885100195),(1761,25502392405),(1762,810737553594581141),(1763,1148520721666203814),(1764,116012302827723),(1765,636377653274203274129148551321),(1766,193522435817552),(1767,846776247694729364),(1768,1139548160517701825),(1769,1126025815018397859),(1771,9445881522749269983391),(1772,619041354937035044741709250732),(1773,93696437024585678647124006),(1774,25636626494),(1775,131405465313438),(1777,14094177263506634489915),(1778,15385039471619571621956),(1779,574474002033287802400930152614),(1780,1076488969238724799),(1781,9445881521098995540143),(1782,9408884439713913954479),(1783,1076482920313839767),(1784,2474741204868073799700546520014898),(1785,619039539887923000384047759510),(1787,623991300118846993629502046260),(1788,37783433399999681121714226),(1789,23623016528),(1790,140752991985833),(1791,4746653363752714963177260807135316),(1792,38388006990271437563502651),(1793,4686036009554618622011),(1794,314473646569938915446151954482),(1795,4036784733249144069298292252220614951111057506),(1797,4686036008454704562231),(1798,11806479192865823457325),(1799,9371999958213174616116),(1800,9408965504507206656175),(1801,107212988154007),(1802,631420452913975509745004880040),(1803,13691871431),(1804,860289794953273506),(1805,619041959436878867652291281068),(1806,1126029113687449763),(1807,619041354937035039793302831266),(1808,1523835),(1809,17047715963),(1811,58035080853964261656289332),(1812,70126220825230486764150952),(1813,37783433390989183734743120),(1814,1067481769380061356),(1816,1067454278904684692),(1817,9298154414233064259756),(1818,9298154414233064259749),(1819,6198678034646481461301),(1822,77378373745326615627628704),(1823,1067477920552427668),(1824,1126026914664169635),(1825,127008090022057),(1826,1126026914664243363),(1827,77380587633836988806045844),(1830,125356406186101),(1831,76473782381494341534449819),(1832,7121285486749557342374),(1833,9408879925118163730598),(1834,1153060608197492923),(1835,626468994619286449688080244892),(1836,139101912670395),(1837,76473265985269513026232484),(1838,112163139592379),(1839,7859263338287885222045),(1840,8458022327384484437642323316613148),(1841,1148555359906414767),(1842,9445872513896586518699),(1844,208915598884924),(1845,302093036697795597120659955753),(1846,1441187619047546905),(1849,75566645443575728972800163),(1850,9408879931163934122159),(1851,1139534964633067698),(1852,9445872513899808071861),(1853,76473302896780855383597245),(1854,292766965087789081),(1855,9445768919010059288729),(1856,8781708641010212880551),(1857,8539196535569588030687157965742130),(1859,569521333927380453119035916406),(1861,77682080921732974277501078),(1862,1148544910854889647),(1863,1031425481885638804),(1864,1058470717337813140),(1865,97318457376933),(1866,70124781916130796891324552),(1868,1040432131384615062),(1870,1040435979809628329),(1871,131407411994782),(1872,8338874186103271219275),(1873,9224241334949502181530),(1874,9408668240539762811033),(1875,1148557008368713906),(1876,8117526774614708134039),(1877,140201558532279),(1878,186922681409561),(1879,77380661434362019100459201),(1880,13020618931),(1881,860287595661549730),(1882,1071983720276500646),(1883,1148547113099706558),(1884,6936804533563641110676),(1886,1022418282630906004),(1887,1126024165751013557),(1892,9224214307853038772375),(1893,15436529783),(1894,14228324441),(1895,17047535735),(1896,127007888580761),(1897,128658297356387),(1899,846776247694729380),(1900,7121289989799294681252),(1901,918840439138066596),(1902,1053968770869780564),(1904,864791196094103609),(1905,96720780940701468897820726),(1907,9224435015574619676847),(1908,140201558532283),(1910,1026926279431847985),(1911,139653413257335),(1912,69218530291297490912559260),(1913,1135019818925662394),(1915,1612347497383387177),(1916,139103590424745),(1917,13826056389),(1918,138553767395445),(1919,68915892985504563731906708),(1921,828762948898160788),(1922,932350688801276086),(1924,94905178138070439944429594),(1926,14228742341),(1927,8781650092016168157382),(1928,619041354937035041443644129442),(1929,41543162098845817585492202763215798434),(1930,918837140468826260),(1931,626468692719931498797232283835),(1932,139102718009527),(1934,1148557008905748670),(1938,36876517624813079381860393),(1939,9445881521098123108527),(1941,114856586777384762794213468),(1942,824258248953856148),(1943,995395035397914781),(1944,131407344877727),(1945,680113370909491288),(1947,9335110958272690364570),(1948,8707921672961711890605),(1949,1126024165750956215),(1950,8707723493685574607012),(1951,869298094323679380),(1952,129359564235799594768228405),(1953,14094348405790032707643),(1954,8412580091003115700287),(1955,9297996782744386895935),(1956,1148544913942151361),(1957,77380661420842974015127738),(1958,9224435015573008916643),(1959,628949104905095595074092613695),(1961,139654017630367),(1963,9224435015574619766959),(1964,70126220964859117508558887),(1965,7084369463003761303576),(1966,106663500767381),(1968,111229587984626990443200612),(1970,864793395117137981),(1971,792351145461577602233971179552),(1973,4746653350453054937645873344430104),(1974,12618626872300135972919),(1975,12618608857901358055479),(1976,8117540287063797244057),(1977,8486367067297953923135),(1978,106663500800151),(1979,1126024165751013559),(1980,927842140230459543),(1982,102762974726246480193552407),(1983,1126025815152615587),(1984,855784546460967062),(1985,6288071921743829599718045540401174),(1988,8523251547150365376687),(1989,5152351081589192621469306923368650),(1990,8486367065098930667583),(1991,8338770589565932830883),(1993,66799940656189649328455816),(1994,14094366441079263150198),(1995,9224421501476128989362),(1996,8560329687280150479014),(1997,115460828353285890277064804),(1998,115461049714214774791684214),(1999,9224227823600461521044),(2000,7822230227551531991077),(2001,1720503715952058490),(2002,990909030104211609),(2003,93700237387201062685180022),(2004,9224430504276464787645),(2006,1144019870682701883),(2007,68915892976495715209724052),(2008,5213153742139295070122232398553224),(2009,3136216739298148761629),(2011,113262516986039),(2012,115460902140262185115271286),(2013,115461713968143715424788598),(2016,1612349146718330947),(2019,873798943896707223),(2020,31132459499919444575199255),(2021,4686004478308906516542),(2022,107599010113662765448470569),(2023,1720501510016548926),(2024,9335178530961013440693),(2025,140203773485214),(2026,1071985916682657955),(2027,633901773896626827518304231602),(2028,841856053016797495743725871155),(2029,9224218816401005469850),(2030,1126025815152566435),(2031,13355969691002438377517),(2032,71032730672951778725888163),(2033,55617340003330373889319048),(2034,855786745887121574),(2035,126456052408487),(2036,3726625146794364149781),(2037,576945347238037414245242708116),(2041,42540427933788688937144552583939440820),(2042,7969853728537095381128),(2043,5111786262079620891676317857562780),(2044,1035953270701187124),(2045,11806780998369401077819),(2046,76473782516629821971726493),(2048,1053947876122378273),(2049,767593552125670840301001302066),(2052,767558489697981452630068764694),(2053,93696104699460626541756441),(2054,37782990615078320954892329),(2055,9371999958215322099796),(2056,139653682085999),(2057,619041052521121706996013637800),(2058,12655015938598263078962),(2059,1148555358832697527),(2060,5152351080682461322716897906999454),(2063,1135037413527888044),(2064,1144039657127600228),(2067,2474746160557239886508683923324978),(2069,96720264359761982035288117),(2070,77380587534774289812488357),(2071,111229587984633591405330484),(2072,864790095777169465),(2074,9372081023009688846360),(2075,127007754477737),(2076,140753059111093),(2077,1445691218473705497),(2078,9298194966421120737344),(2079,67103537305263849730162838),(2080,12214853751),(2081,38387896071086526026915865),(2082,75566571647587285131018405),(2084,8560329705974935437503),(2085,1153049062520029367),(2086,140751784050841),(2087,76473229051248967417012373),(2088,15436415081),(2089,623997346445266223230250295493),(2091,572025879938318391),(2093,11806780997268816257083),(2095,59489443474633438990111421988497457199),(2097,1585317652275404831),(2098,1058470171340398775),(2099,111233129390158788189265986),(2104,37783285758476052389650484),(2105,396352505296379929),(2106,628949709146617444208074522712),(2107,4612149943620537425979),(2108,574473698252265855907775398024),(2112,1062975421308903593),(2114,115461086585174478713471094),(2115,69520245214845787197161622),(2116,1657385142991724591),(2117,767561211552089131157102714933),(2118,842273746974982294),(2119,619040748813742612264443461786),(2121,15533180894256984653874),(2122,30225949706249594948968466),(2124,1031448571629945001),(2127,4612082381928203214873),(2129,138554371817629),(2130,14094366441079263117374),(2131,1787965339641208866),(2132,9408681751889541669027),(2138,14094456511972164558948),(2139,9298226471827102138524),(2140,72241877939066984071413896),(2141,1067478468093345957),(2142,1026924630970269861),(2144,8707908163811694452905),(2145,810740296265965623),(2146,111229661663485007850414145),(2147,70730646976620254123032614),(2148,70730646814490667537399846),(2149,140752857784489),(2150,4259921471595942880628721419778853610916642840),(2151,8486533698288767803528),(2152,767591740213023276102954287163),(2154,959367338091946137),(2155,138554371768477),(2156,9372081023009689075764),(2157,1153061707239137467),(2158,125908578279577),(2159,1126025815018365091),(2160,1044961022799544493),(2161,115461049885321323726422078),(2163,8486529178192841777176),(2164,38388006990271438771683390),(2166,864774695634264087),(2167,1067478468093321378),(2168,75564874330933331311657111),(2169,1724948484660822076),(2170,126459139391593),(2172,9298226494917047722164),(2173,12618527815103667175488),(2175,1657385142924615721),(2176,13355992209000575590442),(2178,1044962122311262374),(2180,77077507372001861356028054),(2181,1040435980078080169),(2182,76775423666717570975252678),(2183,1026920782679015475),(2184,139102986444987),(2185,25637503103),(2186,139103724642473),(2187,1139537712271311035),(2188,8560329705973794463902),(2189,9224218816400669827226),(2191,15704514671),(2192,93701122785877303921459262),(2193,93700163555185471024562238),(2194,1044962122311000235),(2195,1044962122311016623),(2196,1044962122311393487),(2198,345768427913101030253390793913674579034266),(2199,1711471770639220828),(2200,9408884439714182586563),(2204,8560329705972250853545),(2206,9224444022774008684714),(2207,8486533698288767803544),(2209,37783433332437440373948484),(2210,37783433323428591448916009),(2211,7969952822024763351198),(2214,7010587004609114628248),(2215,5071181814282179479670320838934679),(2216,574474000778877679640929181832),(2217,1126026914529992867),(2218,1126026914530025635),(2222,70126147164347284642406553),(2223,626473226302449032197855346844),(2225,855784546662342809),(2226,137453047791715),(2227,96722478149251443165265980),(2228,631420149132809441467375648930),(2229,9408897951063156179119),(2230,188026622509126),(2232,129208119845033),(2234,1071983720276615337),(2237,819750801170038951),(2238,1491063),(2242,9445881521098123075767),(2243,15385638502049541685340),(2244,50779496632310889619923003),(2248,208915598377013),(2249,1139548160517480629),(2252,14295916706),(2253,107214598815895),(2254,61662338072320388378099860),(2255,873797844385079445),(2256,909835989534924979),(2259,1058472918307455145),(2260,140752992010409),(2262,16913170525),(2263,125358553464925),(2264,8560329705972988944547),(2265,1031436477001932956),(2266,93091014622876103306788884),(2267,61662153604879651886669980),(2269,42208059943998700112592529993692856474),(2273,5152351081587569096297995543396522),(2275,14130777950053544157206),(2276,846819902358217600594992865368),(2278,1540356427087642679),(2279,57126431012800783123857500),(2280,138553297830061),(2281,138553297772700),(2285,125908578394281),(2288,70126220964843724479987874),(2290,77078356106901578279559349),(2291,9335124487216131694765),(2292,103669742715787666444828694),(2293,103669890568996971142897717),(2294,9408708773487305867414),(2295,70124080881306451792134280),(2296,130305014243502),(2297,1657383493657174057),(2298,9445872513899807809709),(2301,1044962122311295142),(2305,1736797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1825502 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195c3ac899d1a19 0x37ec68d80d1005a 0x1eb441784d10a22 0x11bc23488391012) (w 0x3134440887b110a 0x18b43158af1098e 0x243c48488b71222 0x46b45f9866b006e)) (q (w 0x19fc0518a6485e7 0x302c0d7821d0a12 0xbcc47d45539c86 0x346438f81270aa6) (w 0x18941ee862502d6 0x49e52f8d1902d6 0xbce3e38afb11b9 0x232c179881b1aa5))) (q (q (w 0x9bc6348d1c85e7 0x227c44d88990d36 0xbcc45243dd85e6 0xf7433485e50d1a) (w 0x1bc0c981b912ea 0x172c3c385570aee 0x94259912903be 0x46c353854505be)) (q (w 0x1b1450787230736 0x2b12179c66b15fa 0xbcc23f43dd95d2 0x5ac68c8a5f024e) (w 0x13ca2e5c71f0c4a 0x9ec13c8a0b1796 0x2d345e98d211102 0x1df446545e58d36)))) (q (q (q (w 0xdc344862b9da2 0x9bc3158bf28caf 0x1a6c32b8bd30bca 0x16b4335890f11ba) (w 0x24442e58d19024e 0x346452f812705e6 0x49e38f862502d6 0x5ae57e9049141d)) (q (w 0x9401085451c21 0x9477d42f38d9a 0x46640da8ba08b97 0x45422f2c67d098a) (w 0x90e10e8a3d0486 0x105c08683fd026d 0x1ca41868385081e 0x1dc03a893e87fb))) (q (q (w 0x18ae1888b7c881f 0x171a32bcfb70685 0xd0c8e183e90496 0x197e444865e8497) (w 0x11e2444cb750cad 0x267630086070962 0x1fdc102875b1a45 0x44c0024a3d8506)) (q (w 0x2674401888894bf 0xa245c89199040a 0x13a2444c6cf20ca 0x1a46574abb80ba) (w 0x2eb62ec8c3c95d3 0x139c03389491cad 0x38a5e9c4c509d2 0x15ac7ac4c118892))))) (q (q (q (q (w 0x2d765ae8880987b 0x33dc27b82531f91 0x20cc5058747146a 0x1a0a129c5031056) (w 0x367a51ac6cf12aa 0xe42754b5d96ba 0x29c41a488030af6 0xa240fe8b910cae)) (q (w 0x1b1c29b8b1706fa 0x30b484a8bde94e3 0x2c4427f85291a1e 0x20bc4478a0b1012) (w 0x2f9c30345299126 0x307c30588570b46 0x3e2c2ff4be78ada 0x24046098cb698a7))) (q (q (w 0x3082609c8b511b6 0x134e8a284d3005a 0x134c240843d08e1 0x18d4081893d0ff6) (w 0x202437e8701138a 0x2bdc43d89a91102 0x1b5450b8b2489a7 0x3084233893c942f)) (q (w 0x119e2ae80c30ed2 0x2c9611180f10039 0x316e46586891221 0x32de004857b1339) (w 0xb5a66ac05d09d5 0x1bd266ecf891ef2 0x33a636786f112ae 0x13a42758fa9089d)))) (q (q (q (w 0x2c2e3638b0a99fb 0x34362d190e10c3d 0x31fa68cc9af0a59 0x153a03ac12900ea) (w 0x2e4400544bd897a 0x60414082b318ff 0x110c5ff845a9a3b 0x13cc2408bbf0946)) (q (w 0x2e0a5ffc41f0a1a 0xb9444b4d29a38e 0x30be1498c2f1162 0x16426a6c31516f9) (w 0x2b4c19245918cfa 0x2402569c1e302b6 0x191439e4d538d2e 0x3dda6aec71b2212))) (q (q (w 0x41226b1c44909aa 0x1842764d79a252 0x36566ca81b89b03 0x37f26ccc43b09dd) (w 0x177c59a4db58e56 0x13ac3d791d2966b 0xc640348c71137a 0x37562ac8d6898e3)) (q (w 0x1b5c0b3834d1dad 0x378641a887b0b0e 0x38a26a4c2811a91 0x3a7c2e64c27984e) (w 0x1bc6524df58ae6 0x182c2d18c1f0d8e 0x32963638be70ae6 0x1dd25b7cb6f0221)))))) (q (q (q (q (q (w 0x1ca44f247758e46 0x442838c8f0efa 0xa041c28ed89c13 0x38be1448e509c4b) (w 0x2aaa668ccd11b75 0x13b4225844918da 0x19f48fd4aab89ca 0xdc8d686d49b77)) (q (w 0xa248d34e399376 0x180400d8c1c9c77 0x1a0c5d38a231c2e 0x18fc2e385c50d96) (w 0x140c27d4a238ae6 0x171456e816a89f7 0x23ec55688a082d7 0x198c5a64add9a4a))) (q (q (w 0x20a450589bb09e6 0x4b428185511056 0x114c56e88db0a3a 0x34942b98c0b0b8a) (w 0x2b7645085dd0c7e 0x46b447691991589 0x13ec0fc907311aa 0x2b7448288e70a06)) (q (w 0x171422986cb1142 0x302c2e381a90326 0x15cc31f816b1a4a 0x367c48544fb8bba) (w 0x13cc40988d59376 0x2b768be84f2920b 0x1ad436a88811416 0x2fcc2e2803708a6)))) (q (q (q (w 0x13ec768816b235a 0x17742b9863f1816 0x169c213898489f7 0x5ac27d8910930b) (w 0x13ee2ee863f0ae6 0x302e5ab90ef0c01 0xf3e616807d079d 0x84011865707d1)) (q (w 0x379c53e82b09c93 0x6bc74e82f91d32 0x9e485342f98502 0x379e0c18b1694fb) (w 0x26143958a270c3d 0x29c78684951c62 0x6146e5867b0506 0x4574054880d0fde))) (q (q (w 0x36bc2ec8a1d0ad6 0x88471e47ef8626 0x134c2884417882e 0x21ec4d487ad14ce) (w 0x14843588c4d0daa 0x271458d90cc89a7 0xdbc14182b08a43 0x6640d088bc8d63)) (q (w 0x105c33d91f48343 0x9061c282411c7a 0x1ffa20bc36f1ae5 0x321a513c609095e) (w 0x2de416a4a67822a 0x122c65b4b7985b2 0x23726b9c6cf1a86 0x244445b88fb1936))))) (q (q (q (q (w 0x18948e74c9b9196 0x2ae627f8ab89b97 0x38c647d8abd1141 0x40d2725cabd1131) (w 0x4022728d03d157a 0x66c10088a109e2 0x210c2da85b90ce6 0x1bf444787c11416)) (q (w 0x356c6c444f18336 0x356e2ac8d508b73 0x1f1c163819b116d 0x1e448585590cea) (w 0x362661788a104de 0x23fc45d866f119d 0xb9c59b466f923e 0x395e4408af6966f))) (q (q (w 0x1bca2dcc39b0b71 0x14d458b83870c2e 0x2d6e5ad89169ccf 0x5a65fe85df02d1) (w 0x3e0a1fac36107e9 0x13dc27f88fd0752 0x20245ea8bde97fb 0x146425e88cb111e)) (q (w 0x20bc5f9890909e6 0x282c01b878b1126 0x39be4898fb9111e 0x1482738c507114d) (w 0x204c414888d1046 0x35443f4878b0776 0x3a1655e88fe8a43 0x13e2744cc710ef9)))) (q (q (q (w 0x31bc2c644f98b6e 0x26e414a45b7968a 0x18ce3199088852b 0xb6416b81930b71) (w 0xf5484745b98d22 0x2aaa4dcc289004e 0x3d1a555ce5f00d6 0x13b272fc2830502)) (q (w 0x1302555caab0b42 0x2c24c84a70956 0x16a40c3817f003a 0x1394276806b1662) (w 0x112c255c037154e 0x1da2260c0371fa2 0xfcc1068d1108d6 0x1f8419383251782))) (q (q (w 0x1efc3e087cd0fa6 0x181a106c6690cca 0x1ec396446b8af6 0xcac0f681ef0eb2) (w 0x19a4332874d046e 0x7b40f7840e80f7 0xcae03380f6846f 0xdc553806b1555)) (q (w 0x142c03d4aab9386 0x1ee2348fdf1486 0x1bcc598c535070d 0x1b1401b87251346) (w 0x139455586f89347 0x1b244ee46f9806e 0x3a6e0c988ee9d2f 0x13944e1838d1555))))))) (q (q (q (q (q (q (w 0x12ae2558aab806e 0x19f48cc817f0b4d 0x46cc76d4ebb806e 0x20342718a7e9d83) (w 0x20360c28d390622 0xd620d4c1a91965 0x232c4fe8313061a 0x173c35589110d12)) (q (w 0x23b481d8bb69967 0x3a6c7c74bb791f6 0x2c53d801d024e 0xea45db8f1500d6) (w 0x22dc46e88fb04be 0xdc33486651142 0x3a6e28b888a976f 0x28c475d82ab09da))) (q (q (w 0x1a9c81c850709fa 0xaae01b86fb0e56 0x112c22485a1176d 0x40e412c90510ad6) (w 0x1a2446586fb0e56 0xaac01b85070b9e 0x173c34488cb20a2 0x2ee42e58a908557)) (q (w 0x1694224817f1742 0xaac2b580370b46 0x232c37d872b2072 0xaae2e790510d12) (w 0x24422d0cabd1161 0x238a155ccb30556 0x2f822e5c8a7155a 0x198c45084f71022)))) (q (q (q (w 0x27241aa807309fa 0x27842f6870d11da 0x40e41408b7b2332 0xdc28385cf06b2) (w 0x232c45b88fb0ad6 0x1a24155891320a2 0x1822155ccb31222 0x5c5d78c1d0cf6)) (q (w 0x49c2e38a7b159e 0x34f48cc856b0c4a 0x35222f6c037061a 0x478400589b307f6) (w 0x13dc2298073094e 0x2be44478a0b09e6 0x34f44db80370cc6 0x20464358913061a))) (q (q (w 0xaac82888cb0bda 0x173c2328cb309fa 0x44fa155c9110d12 0x316c4068311166a) (w 0xaae01b82ab1b7a 0x14fa471c1a92331 0x61453f4a319e5e 0x144253dc069061e)) (q (w 0x1a14485494b9296 0x2ede0fc88fe955b 0x1fec49e4c1d8a3a 0x1a14155890a8ff7) (w 0x175c2d042ab9222 0x244c1898bb51696 0x263435589ad13fa 0x168648585cf0c32))))) (q (q (q (q (w 0x243455e824311b9 0x1c8c48988a111f6 0x28cc007831114c6 0x242c2d085070ba2) (w 0xaac2e78619006e 0x242c34688ca8487 0x23ea121c2430b43 0x284c0c988dd150a)) (q (w 0xb7c48990510ad6 0x141c51b87c3131a 0x173c12186690cca 0xa522ebc0370556) (w 0x59c0248ac1069e 0x1b8c47685a509d2 0x3ac47bb8e770dc2 0x1a9450a89130892))) (q (q (w 0x15ac01b8663131a 0x244c05c8c02852b 0x39dc753804711da 0xb2c167844909c6) (w 0xa545098c79036a 0x40c4331831b0bca 0x3294093856b006e 0xe8c61d80ec852b)) (q (w 0x1d1c74b80ed91da 0x31e437e84d5112a 0x1aac3918a131226 0x49c47d82951ada) (w 0x4144465856b194a 0x90c33186650bae 0xa5601b82ab0b9e 0x223c3e08ddb0ed9)))) (q (q (q (w 0x23b436289130dfa 0x137c1c38e550dea 0x284c0c98c790896 0x49c16f90510ad6) (w 0x1ca40a88ce10d4a 0x198c332829507da 0xdc15585cf0486 0xb2e77c88fa852b)) (q (w 0x97412b874f1ed9 0xe743e288250f4e 0x13f43318b091c4e 0x23122ebc8dd059f) (w 0x142c56c46e19c4e 0x1f043e69003064e 0x19943f087df0fba 0x1d3a285c6690cce))) (q (q (w 0xfcc11a900104ba 0xd3c1ce850b148a 0x1b841a785d711ba 0x137c860450b89fa) (w 0xdc37885d7962e 0x9c793871c8dc3 0x3e428547dd8a8a 0x1b844e187dd01a6)) (q (w 0x49c16f88ed03be 0x25c35390cb1a5a 0x173c3628723131a 0xb2c77c80371b7a) (w 0x142e1558243052a 0x1b86489905b11d9 0x1d1c37086c91a59 0x25c8658f9d112a)))))) (q (q (q (q (q (w 0x244c6de86630cca 0x90c14a8ef90a16 0x2282370c0370556 0xdc27e8dbd0cb2) (w 0x231232cc9130486 0x27742d14abd9c96 0x3e742b588e30c16 0xdc33186651f72)) (q (w 0x2af25a5c6c91df2 0x20bc6de82cb0cb2 0x2d2c44a87471126 0xa542858913006e) (w 0x19662e782ab0486 0x350c22491991469 0xdc2b6860b0b46 0xdc4a985a2976b))) (q (q (w 0x7de79e81f692a7 0x7dc0df91ef07d1 0x166472c86f7162e 0x15ac33f86c90896) (w 0x139c6f385aa837f 0x374c01b8953037e 0x1ba46d341bf8d92 0xdc6e981bf1386)) (q (w 0x78c72441bf8d92 0x243c25c85e9034a 0x169422586eb0986 0x5ec230853d0b4e) (w 0x1a048cc84c511c6 0x223442681bf0cfa 0x199c33286591696 0x3be44898dbd001e)))) (q (q (q (w 0xa5436485430dc2 0x2ed4093850b006e 0xaac23285cf0486 0x2d4c0648cc0834b) (w 0x1b244e186170dd6 0xbbc45041bf8512 0x112c27680490a3e 0x175c37b851f9cb2)) (q (w 0x46644f0856f037e 0x3a543da88cb034e 0xc1414491db111e 0x49c0d286fd0356) (w 0x198c33286c9176a 0xb2c6de800f08ca 0xa5477c850b1226 0xdc15585cf0486))) (q (q (w 0x1d1c82d41a58dc2 0x185e3f385ab912a 0x244c1658dbd0cc6 0x90c14a8ef90a16) (w 0x69447680370556 0x29ac8939150834b 0x1a8448e42958ad6 0x31b44e586d10df2)) (q (w 0x19dc33d86c70d8a 0x1bc260844b0892 0x6942728aab0956 0xaac2e78465006e) (w 0x2aac26041a58486 0x13b2121c03709ca 0xe0422585a7055a 0x466475f42ab806e))))) (q (q (q (q (w 0x16942d1817f0892 0x46c48cc42cb806e 0x290c4c044ab898a 0x13960c98ba08983) (w 0x270c58b81571b01 0xdc2d190e10b4e 0x142e2f28f7682af 0x12aa32ccac7102d)) (q (w 0x2afc48944ab8ad6 0x129c37a84530e46 0x273c0ab8b2509fa 0x49c255868309da) (w 0x270c30a860b162e 0x19942d190e10b4e 0x11942b580370cc6 0x12ae3fc891282af))) (q (q (w 0x90c3328e1f0eea 0xdc225915f002e 0x11b46888ada8da3 0x239444d812d08d2) (w 0x23ec77081a5059e 0x77c3ee834d01f2 0x199425587230dea 0x1b44305812711da)) (q (w 0x64c0ae806109d2 0x34c4ee86831742 0x1124285844b22be 0x90c01b856b02ae) (w 0x1ca4517415d88ca 0x112c2b5915f02ba 0xc6a0aec03702ae 0x1aac2d287290306)))) (q (q (q (w 0x2c5c26f89c30d4a 0x1194121815d0a6e 0x15ac0ab84490a16 0x8c77d415d806e) (w 0x5f40208bb9015e 0x11242b58b170dd2 0x4428386a51562 0x457a020c0371b7a)) (q (w 0x57428380411ee2 0x1124285844b0d06 0x10601b856b02ae 0x1d1c47788f911d9) (w 0x1bac44a8f4f07d2 0xb7c2d281270dfa 0x54c5f389130e52 0x263435286ab0326))) (q (q (w 0x36ec47181b302b6 0x104340919909aa 0x90c0ab84490a16 0x19a433186650ad6) (w 0x3422020c465006e 0x23fa057c037098a 0x23bc64f809b0d1a 0x55e33486651442)) (q (w 0xc4c60d82c911b9 0x1ed43e0815700de 0x181c0938f9d111e 0xd346dd819302b6) (w 0x198c33280af0dee 0x466433e804108ca 0x1a94394898d1226 0xdc26c86ab05be)))))))) (q (q (q (q (q (q (q (w 0x55e55e88c8815f 0x413a0aec8e3006d 0x287c1f984ef069a 0x97c44a88d30e8e) (w 0x26c457870116e6 0x198c332868d1192 0x5f648980372332 0x238447f84e51925)) (q (w 0x19f4334831b02fa 0xdc4c68913098a 0x1aac16f86a50e52 0x4734470417d82ba) (w 0x189406d865e8307 0x325412f85c706a2 0x227c44b81930332 0x236a06dc6ad0592))) (q (q (w 0x1f043a380db1dc6 0x306c5dd888f112a 0x5f4037831311da 0x1ca416f815d015e) (w 0x263435286ab1226 0x19f402081a50cc6 0x2e7447788dc815f 0x36e12c86690cca)) (q (w 0x2c220aece7d11f5 0x57444f8f5b041a 0xdc8cc813f0cc6 0xdc28388dd04b2) (w 0x77c22680f911da 0x2c2c09380db1226 0xd3463686a108fa 0x1bc15a82b311da)))) (q (q (q (w 0x135c26286810cfa 0x46646dd81530326 0xdc05788e30a0e 0x23fc542891281b7) (w 0x1a9c346872311c2 0x96406d831b1196 0x141c02086690cca 0x2bc6dd819311c6)) (q (w 0x1e48f440db806e 0x57646788a50306 0x5743468b491131 0x23120aec6690cc6) (w 0x5740bec8e10d1a 0x36c670861905be 0x2bc2838dbb0326 0xdc2f280370082))) (q (q (w 0x36e007818e815f 0x872106c0410b41 0x3c39186c1049e 0x2e245318e9d1d32) (w 0x28dc4d2820d00de 0x8360578041006e 0x49c487807b1301 0x128c21085c50ae6)) (q (w 0x2f044cd84f308a6 0x282c3e687d3109a 0x2eec1bd888f111a 0x13f447686630cca) (w 0xada127cc1b1226 0x11142718c6d0b12 0x1a0c37391a10876 0x223c2e085c31072))))) (q (q (q (q (w 0x93c5dd837b19f6 0x1040d284650cc6 0x1864037820d015e 0x3c4d684fd0622) (w 0x298c3918913006e 0x260403d899a8593 0x1b9c48784191782 0x1a0c3e687d3109a)) (q (w 0x189432085c1111a 0x19941278bbb06f6 0x23b405780410cc6 0x306c48989ad09fa) (w 0x1bc1068a630e46 0xb240128e950936 0x93e188800f0c32 0x13b43508d090de1))) (q (q (w 0x13aa164c03709d2 0x2c5c2278e470d42 0x265400582c90a6a 0xdc33f85770aea) (w 0x13ac27e8e9a8593 0xa145dc84270c32 0xb2434186e7041a 0xdc0578041049e)) (q (w 0xa8c27086aa859f 0xb243418037059e 0xb3e0578041049e 0x244c1f4ce3111b9) (w 0xa8c3538723089b 0x186401b82cf09da 0x8341428bb9084e 0x93c16486830dce)))) (q (q (q (w 0x1f0a127c0af0082 0x93e01b824f0626 0xa16332894b0acd 0x2e48968083008d) (w 0xa1447681f70a22 0x1bb437487c10fa6 0x223c4468517162e 0x1740c68f9d09d2)) (q (w 0x19fc2bb85750ae6 0x141c0be86630cca 0x20e48980371da2 0x40bc32e868d1dd9) (w 0x3b44332880a850b 0x2b1c14242c9806e 0x17fc31286fd1122 0x119416486630cca))) (q (q (w 0xb7c48980831da2 0x141c4c686a50f86 0x93c05780371562 0x20e0d28041041a) (w 0x20c3748f711291 0x83405781a50592 0x141c3528041049e 0x3a144524083806e)) (q (w 0x1ca448981570d1a 0xc6a057c17d0e46 0x574111821f1ac2 0x1bcc29a8b17070e) (w 0xb7c0be80370de2 0x5741108d608447 0xa160be8037162e 0x5720edcf9903b5)))))) (q (q (q (q (q (w 0x1bd411381db0326 0xc6c0d490ef050a 0x3c11182df02fa 0x22ba0aec0af0d4e) (w 0x22620edc8bb0d1a 0x5f40c188230d1a 0x27040a8880a8447 0x93c04180af02ba)) (q (w 0xdc3328041041a 0x1bf44894041834a 0x316a041c6630cca 0x1904304420d8082) (w 0x1b9c1518934849f 0x22c2142c0370d06 0x306c47788db17da 0x3a04312863f1226))) (q (q (w 0x3c5415a82270c3e 0x54c0c9844b09ba 0x1a048cc8dbb1d76 0x27f416f830d050a) (w 0x119433486650d56 0x15ac1658041034a 0xa1601b820d101a 0xa8e01b84d51d75)) (q (w 0x1cac2f68a0d0105 0xb2623286630df6 0x18fc51191250c11 0x13b471682c91226) (w 0x169c15082a71ada 0x2ee4224845321c2 0x2b142a38ae50dce 0xa1427e82a30d06)))) (q (q (q (w 0xdc2b5880d0596 0xa16106804108ca 0x21ac488868506f5 0xa8601b850709fa) (w 0x2b141508aad20e9 0x141c27e8b89132a 0xa14020820d006e 0x23d456a80828543)) (q (w 0x114c2798a0b111e 0x198c34186e72342 0x130449142a39226 0x1f4c42691c9121e) (w 0x223c44685171416 0x2c09388f509da 0x23b415185750ae6 0x244c27e86630cca))) (q (q (w 0x10439581c91f62 0x6a4283800f0d4e 0x119410682850542 0xdbc1ee41c9806e) (w 0xdc020872b0392 0x23820e4c20d0d4e 0x1a1428e88a5176e 0x141c164c9110547)) (q (w 0x3a348a842cb806e 0xa840e4886b0596 0x3c142820d0082 0xb2a0e4c0370a0e) (w 0x2e22150c2fd061a 0x21ac1658e8d22a2 0xa8401b8507001e 0x454c7d88efe859f))))) (q (q (q (q (w 0x397c1b78dce87bb 0x239c03c899b1e8e 0x2b1483a44ab9156 0x244c01b84ab132a) (w 0xb3c39583dd155a 0x3c27e81c909c6 0xa8435380370a0e 0x726020820d050a)) (q (w 0x36ec26b81530565 0xa840e486812332 0xa141068041006e 0xb3e60e88a48393) (w 0x27f418683130591 0x83414281c90d56 0x176416440418082 0xc4c17e830d0082))) (q (q (w 0x208c32c8b288393 0x228448588b711f6 0xa1646e8127041b 0xc4c0e483dd9616) (w 0xdc34f830d05fa 0x72602085dd0bb2 0x34ba106c20d11b9 0x189443385ff162e)) (q (w 0x323c2328285041a 0x836008803702c6 0xa165c48b7b2331 0x440b18c8f041a) (w 0x177401b85d9132a 0x24420b1c1c90082 0x58c0e4c90b0d0a 0x46620b1c0410bb2)))) (q (q (q (w 0x8360348ae91d1e 0x12ae8cc800b09d1 0x13061eb914d13b1 0xda187c30f1d71) (w 0xda272c1630a0e 0xa1434e82cb07ba 0x17642ee84e502c6 0x2e9a1eec0370082)) (q (w 0x88458b45478c7e 0x39e4110c3fd13f6 0x176434e83dd0392 0x10401b816309ca) (w 0x1bcc59886f082c7 0x266c48943dd806e 0x1a3449044e580e6 0x1a34464458991a6))) (q (q (w 0x1042ec85a08b83 0x6c8e8404182c6 0x210c42e90fe82c7 0x13b22e1c667150e) (w 0x1bb41874659a332 0x672187c069162e 0x1da405e874f0c76 0x69433386630182)) (q (w 0x28ba05ec46908de 0xdc4d189c30a6e 0x1bcc65e86f4833b 0x1c940ce463b806e) (w 0x14443e88f08833b 0x19943b78843017a 0x375a05ec39d0cd2 0x3c7439187dd1bd2))))))) (q (q (q (q (q (q (w 0x22dc18f88a08cbf 0x24340d288fb121e 0x432c3bf90310082 0x90c020865f03be) (w 0x34b4476819d08ca 0x6763918037012e 0xdc73d86eb0d49 0x2374474890c863f)) (q (w 0x3402368d0dd17ce 0x3d5c3038c1f176a 0x1b441f446e18ada 0x223c4218243034a) (w 0x119402086631f72 0x1ca4332819d1226 0x19f42d143e98d4a 0x3b472c844b09ce))) (q (q (w 0x476c51b874711f6 0x3e8c46583e9112a 0x1a9439486ed0dc2 0x244c12180410cca) (w 0xc7c0ce8465006e 0xfcc1cd8fe487d3 0x266412f88dd11da 0x22dc0c9819b05da)) (q (w 0x1d1c47d890d0b6a 0x3e8c44788951086 0x19946e886f10d3e 0xd3448986670cc6) (w 0x232c09385df063e 0x237405e890c8da3 0x23ec076890f0efe 0x23b402988950e8e)))) (q (q (q (w 0x1bb41c38e590416 0x1b4428b8535162e 0x69433186651196 0xdc48982430082) (w 0x177c1a6819d08ca 0x306c19240bd87d2 0x223447687cd15a6 0x328c37e8e5913c2)) (q (w 0x1a7c225862503c6 0x3d5c61f85ff0c0e 0x2f42b6809702a2 0x199418f83e90bbe) (w 0x244c12186690cc6 0xd340ce8465006e 0x22dc4cc88fa817b 0x14c44a87470417))) (q (q (w 0xf7218fc6630cca 0x232c18f83878712 0x177c34e8d2d11da 0xe1a18fc0371226) (w 0x33dc03a43878e52 0x11a466f8d711142 0x2434487846f08da 0x210c563882f11f6)) (q (w 0x223c44888931416 0x198c33281271f46 0x244c02081a50cce 0xe2601b850709fa) (w 0xe1c1c4860b0dc1 0x90c02080bd063e 0x304a05ec19d08ca 0x1d7c6a58c2f2056))))) (q (q (q (q (w 0x22547bb8b9d0e8e 0x129c8cc88ed0022 0x1a7434f81390dfa 0x12d40fd81fd0bbe) (w 0x14dc58b80230c4a 0x314c2ff86070dc2 0x19942b6860b05ea 0xdc48982430cc6)) (q (w 0x23720fdc63b0e52 0x243445b908b23b6 0x243c237846d0522 0x1f0456388cb11f6) (w 0xe247d1888f1122 0x18ec39481fb024e 0x90c0ce8913017a 0x1040d284650cca))) (q (q (w 0x1ec6198034817b 0x7bc39680c10a92 0x17a43a68d111486 0x11bc2368bc11ae2) (w 0x198c487865d0cb6 0x282c44986690cce 0x223442687d30f9a 0x223c4488ac71812)) (q (w 0xd60d286651f46 0x1a34465806f11da 0x2f4020890b11f6 0x88203dc913024e) (w 0x16840cec729149e 0xdc03d872907ba 0x1a34468407b817a 0x2b6442c41fb923e)))) (q (q (q (w 0x1fc09181068443 0x1a343ac87691132 0x448c3a681ed03de 0x1f1c5e08fdf0bd2) (w 0x204c40d87d3109a 0x5f423784690446 0x6741e688ed0b12 0x19944d18dad0f32)) (q (w 0xe6c09380370cce 0x197c24d80bd1e3a 0x1d2083c04100f6 0x20bc27b8cf71fbe) (w 0x218c5058843109a 0x199c331885d10b6 0x18a41a98d108447 0x90e33486650f56))) (q (q (w 0x206c0948cf71761 0x197431982431066 0x4b41118d710cb6 0x243c450842108d2) (w 0x199c3318ae111f6 0x49c020890d034a 0x23b478289e509fa 0xe6c39185a100de)) (q (w 0x197c24d80bd1e3a 0x41e083804100f6 0x5f40fd896b1ded 0x1dfc2c481db05be) (w 0x141c3ec8c97209a 0xe6c08380370cd2 0x10403d87231e3a 0x3d4c1f3407b817a)))))) (q (q (q (q (q (w 0x7ee05e85a0820f 0x18943178a0f1225 0x30c060893e8447 0x128c2108231028e) (w 0x16d42d98325064e 0x223c44688430f9a 0x19a433386630cca 0x140c1004231834a)) (q (w 0x30241a888008487 0x23b42f182311782 0x2b1c44687d300de 0x16cc21084a31122) (w 0x223c0d286671086 0x1994486862f0dfe 0x2c2c39189130cc6 0x10403d81fb006e))) (q (q (w 0x2fc428788da8463 0x8c444f85031046 0x210c2da81931416 0x199c33286ff111e) (w 0x544486862f034a 0x2c2c39189130082 0x198c01b807b03f6 0x8c61d1891283f7)) (q (w 0x9840c98ad71659 0x3eb47b98f450c5e 0x2c2c47687231226 0x544331866500de) (w 0x23fa17ac39b006e 0x1fec238431f8b82 0x7ec17a85a0864f 0x1ee02080bd00f6)))) (q (q (q (w 0xdac18791991379 0x141c3ec80691c12 0x2f403d85a1006e 0x1d7c346866e80f7) (w 0x1f0a05ec66502fa 0xdc77e83130bc2 0x7ee0778fea82fb 0x1f0c0b1853f1c66)) (q (w 0x355c4f082830626 0x466427484eb0926 0x1a40be836b0a0e 0x467217acefd006e) (w 0x124c17a838103f6 0xdac8cc84e909d6 0xc4c03487c302fa 0x5f601b85071dfa))) (q (q (w 0x7ee28383130419 0x1ec0be803718b6 0x1c4c25c417d8082 0x2322106ceab0e22) (w 0x197217ac51d201a 0x23444698c2b107e 0xe061aa886886a7 0xe1e141820513c1)) (q (w 0xe1c476825f0701 0xdc33286891196 0x4c303891103c6 0x1ec02084650ada) (w 0x23b415082a88713 0xad4436834d10d2 0x19fc2bc857b0016 0x97c77e80370cca))))) (q (q (q (q (w 0xa860e08da903c6 0xe1c47683811355 0xdc33281e30542 0x3bf40e082b902fa) (w 0xa8603d838904be 0xaa648f86851251 0xb3e1f68685059d 0x2a2415a8d3109d1)) (q (w 0x19fc2bc857b0016 0x23ac31286090cfa 0x70401b82cf1246 0xae41f682cb1dfa) (w 0x124c0b38a30859f 0x189427484eb12e6 0x19f433f85790016 0xb3c303846b0c06))) (q (q (w 0x97c15082a90596 0xdc33383891dfa 0x1ec02081a508ca 0xa860be82b907da) (w 0x69415081270b85 0x2432150c041121a 0x198c80542a98082 0x2a1c42487c70cd2)) (q (w 0x49c0cd8667034a 0xaa6154817d1142 0x411453f84e30b51 0x15b40098607070e) (w 0x277c4db830d0bc2 0x42d2167c0371196 0x1a14333902106da 0x17fc31284f086db)))) (q (q (q (w 0x244c1b6856d0026 0x198c33282cf0e4e 0xae402081a508ca 0x1a24154817d0382) (w 0xa8447d8041121a 0x22ea150c07b1222 0x22da154c8c10d0a 0x5f4020800f219e)) (q (w 0x1ec0e482a10572 0x3fc03d89108543 0x384a150c2a1059f 0x2c121b6c00b1a8e) (w 0xdc2b7844915c6 0x33d403685908703 0x3ac47bb8f9719b6 0xdc8cc86ab0702))) (q (q (w 0xd2c122908e80db 0x83471a82d50703 0x40445f843898e4e 0x244c1eec4fd0cca) (w 0x3d400e84910712 0x350410b8c612072 0x119427682cf0b1e 0x15b4230806d00f6)) (q (w 0x3d7403991991eee 0x1047588cdb19de 0xb3a036c17d006e 0x3d7403685991e06) (w 0x46647588f7719b6 0x316a036c0370082 0x1ec036856f15c6 0x316a036c0372332))))))))) (q (q (q (q (q (q (q (q (w 0xdc03d806d166a 0x1b417e8c5a80db 0x43c44e4406d80f6 0x1cac6e383d702b6) (w 0xb3e17e828b072a 0x64c48786ef1219 0xb3c46c84071226 0x135c26e86a914a2)) (q (w 0x5fc74782af00d6 0x69448880ff05fa 0x15c40be807b0082 0xdc03690df0516) (w 0xe2617e8e8e859f 0x3aaa1f4c28b16f1 0x22a083c1070c8a 0x41c16e8cef18f6))) (q (q (w 0xe241f483030722 0x112c26e84d9003a 0x181c822815b0b52 0x350c7a685ff1eae) (w 0x437c14582cf0026 0x119401b806d0ae2 0x23740be807b0082 0x1ec4888aad0542)) (q (w 0x1b636788ec8083 0x242c47d8c411ac9 0x1fc203dc90f116e 0xecc476417d802a) (w 0x2e0c036871e8517 0x90c450406d95f2 0x17b427e88108487 0x282c12185d91b5e)))) (q (q (q (w 0xc34232806d111e 0x10433b867b2132 0x24447188c5b155a 0x1b4363911280db) (w 0x140c5378a0b111e 0x1b646e80411142 0x141c33d86791d11 0x10401b8c5b0543)) (q (w 0x36f42d042cf80da 0xe460368389806e 0x17643718a4b09d1 0xdc2838679133e) (w 0x11ae3948a4e880f 0xe441f584070b41 0x104036846b0d92 0x223c3e082cf006e))) (q (q (w 0x26f418787d88723 0xfae28386790efa 0x49c1f583910df9 0x199403682cf0d8e) (w 0x1b602080370cc6 0x1d1c1c4820b1195 0x49c47686fd112a 0x199436386c91e32)) (q (w 0x1b428380410cc6 0x2caa105cc5b006e 0x23ea167c3050bba 0x168443285d9134a) (w 0x1b433188a11196 0x316c36488ed0416 0x16ac7a143898082 0x82c0368663134a))))) (q (q (q (q (w 0x10462d86c911da 0x177c07643918712 0x22543a388fb1216 0x1a3447686631e86) (w 0x1bbc50d8bf087d7 0x243c48683030a06 0xe4446583eb1142 0x1b1c36481270712)) (q (w 0x694332820b18b6 0x82e03680410cf6 0x1ca41fe81d10795 0x27920e8c2fd1c4a) (w 0x3d7410b86e507ba 0x264c5c783e900e6 0x210c48685b50326 0x198c0e88f43111e))) (q (q (w 0x82c17e81a50cce 0x23b4363812700da 0xe2637d80410d92 0xdc1c490d51c11) (w 0x85a1c4c20b00da 0x2e3c1f48f5d225e 0x19942da81931326 0xbf40d286670cc6)) (q (w 0x223c421806d0416 0x1474486888d1376 0x7d40fd89110106 0x1bec1c480370416) (w 0xe26317890c8107 0x125c15540838106 0x2ebc76082b11396 0x336c3958e131eba)))) (q (q (q (w 0x72469e90991a8e 0x10433d86790cee 0xdc51b82fd0df6 0x1b410580832072) (w 0x23b401a88fa8723 0x1b1c3648619024e 0x82c02080830722 0x223c4a18438806b)) (q (w 0xac468384e30016 0x198c36386e5024e 0x19ec33c867708ca 0x28dc5bd82fd0082) (w 0xdc4fe84fd006a 0x20e036820b2072 0x9c749810b0819 0x11740db87630792))) (q (q (w 0x138c0058439171e 0x119401b8f3f1932 0xbf433d86790cee 0xe465bd8041059e) (w 0xdc27082ab0391 0xf2e02086790cee 0x3ebc4e58d310555 0x1cac5d783910796)) (q (w 0x27f481c8b7b0106 0x19e433b8037146e 0x82c17e86fb0cf6 0x1040368035059e) (w 0x20c2ec81c88107 0x3c6403d42ab806a 0x2e3c2df843909c6 0x2a8c5bd886d0016)))))) (q (q (q (q (q (w 0x176415586c70d92 0xbf401a82cf0106 0x119401b806d0416 0x10433d86790cee) (w 0x140c09689e6806b 0x243445b88fb04a6 0x24441b6813f1142 0x323c0e485d9195e)) (q (w 0x19e401b86630022 0x164c36688ed0d8a 0x279438682d713fa 0x19ec17e80351226) (w 0x2cd40e4406d8082 0x1b1401b82fd00da 0x1b602080351226 0x164c03682a108fd))) (q (q (w 0xd448986c5006e 0x345c47d406d8082 0x95203dc8dd1142 0x1544094825b0246) (w 0x147456c882710b2 0x228448888b7121e 0x49c27e81a50cce 0x23b403680370a0e)) (q (w 0x10436286cb0d9a 0x722036c0351226 0x19ec33b806d2132 0x10401a89130d8a) (w 0x20e18a895a80db 0x244c362806d18b5 0x1d3a01ac041006a 0x4a2020c1ed03ce)))) (q (q (q (w 0x1cca036cbc1188e 0x46c42d2412386b6 0x282427c41298ad6 0x6963348671131e) (w 0x5260a4814d0475 0x53625784b30dbd 0x7b601280210a89 0x2552105c2831959)) (q (w 0x25c0b4423ba342 0x1c64083871c812f 0xf345af41079a56 0x35e467841698d8a) (w 0x37ac1e68d5c84a7 0x2ea42ff42558d96 0x2bba150c6cb0e36 0x1b2c2ec825384a6))) (q (q (w 0x461408342ab8ada 0x2e2c32941078d96 0x6bc14484b505b6 0x15ac89c89f1126e) (w 0x4b454e435b8bb2 0x340c52a90788723 0x7740f0823f0152 0x2a60c285df0622)) (q (w 0x5ec224895513c1 0x13ec02c85a50b46 0x187a0bdc56d0bbe 0x169c113844700be) (w 0x3af415b86e72102 0x3c05387ef1b72 0xc440c2862b0152 0x49a053c5df0dba))))) (q (q (q (q (w 0x36a0c2c6250742 0xc1481b8b2b22a6 0x1c1409340db8bba 0x1d2c3ae41dd8c4a) (w 0xe868a9818e847f 0xf2e57a8a59180d 0x98a1eeccd90db1 0xe14120881f01de)) (q (w 0xfae3638729061a 0x184c0da82051b0d 0x1b242b98bef13c2 0x21f21fec28900de) (w 0x3a8a203c68504be 0xc0c4e683c116de 0x436c53387a0881b 0x4792223c727136a))) (q (q (w 0x1b148c9819d07d6 0xb4616886f2833b 0x31443f0885d1525 0x19743cf84408923) (w 0x189c5cc91011812 0x33401c44418d7e 0x137633e84e889b3 0x1b2472c8e4f2235)) (q (w 0x22da278c535162e 0x1b3435742918522 0x143e01a8cca89f3 0xb6a2c4c6cd2309) (w 0x141c05185530e22 0x6bc7219151001e 0x16462ee83051bda 0x29a1fccd1107f1)))) (q (q (q (w 0x32144e44593901a 0x85c47683d713b2 0x16922ccc34d06aa 0x4422d5c56d0026) (w 0x2cfc0dc45b381ce 0x219c3048e731c32 0x2b345b68e170bfe 0x18fc75b916b0f0e)) (q (w 0x17062b686cb0bb2 0x3e242ba8fc7229d 0xf0479d89cd0512 0x3b3c59191550606) (w 0x15ac2ec8ac28b87 0xf6c84745eda2aa 0xa4230fc6cd0042 0x22ba313c1f310b6))) (q (q (w 0x3f5217ac62705ea 0x3724303462787ae 0xe5469d86450432 0xacc0788ef31fee) (w 0x19f414086cb14aa 0x18ee0a981ba8c57 0x1824300848d11e1 0x36a431d82610e22)) (q (w 0x123670a867d0d96 0x27240dd811103fd 0x18ac07883d71b8e 0x38542468a550566) (w 0x9541ef448d8502 0x34523823e84ab 0x21243d3879d0e8e 0x45ea006c2e7108e))))))) (q (q (q (q (q (q (w 0x35c4220423f848a 0x21443d48b450c57 0x1e3462b884110b6 0x17442ac87e90f02) (w 0x11e430146658d32 0x189479982da8d5f 0x17747d8818e8da3 0x664477418f862a)) (q (w 0x35c28841998c6e 0x223c404852309a2 0x1d4a291c88d0fa6 0x223c26784d1087a) (w 0x1a4c4098a0b135e 0x1b762ac873e8c6f 0x11bc23481e7129d 0x1e0c2f385e904fa))) (q (q (w 0xdd420641e79096 0x1cc2dc440d8d92 0x1b86075813c88d3 0x1b8e2f08bab071d) (w 0xe8681b82cf0741 0x1b963918e311225 0x81a280c06f0a01 0x142472146f98996)) (q (w 0x273425b8dee8e0b 0x1c9c18185891c5e 0x21c446747198f42 0x388c2958d6a8e67) (w 0x289447d473f8da6 0x202472b474b91ba 0x1cfc3a589128e9b 0x49c54f86d48e97)))) (q (q (q (w 0x1d8e46a888c8ea7 0xa2a3bacd8b1225 0x144405c88dd082e 0xe6c3ba887b0f5a) (w 0x41043a987630e02 0x1b4c711852b0d0e 0x116c5b0428b9226 0xc5c65d855d09fa)) (q (w 0x29cc3fa88b71bf2 0x232c3ae84d304de 0x18d408188dd1216 0x21ec40487ad0a22) (w 0x14ac14585ad1102 0x271437e87010d0e 0x1b4c71190410ec6 0x1d2c4898d8b1226))) (q (q (w 0x116e1c486fc8517 0x244c269c6d31c46 0x244c29586871afe 0x1d32145c28b1dde) (w 0x1d2e489852b0d0e 0x35e01680d70189 0x1e1c22983d91225 0x388c59186fd0c4a)) (q (w 0xf6614589130da6 0x177c42b830d0d61 0x1b3c2d185a90c02 0x246c47b856d0026) (w 0x3bbc37e86251f76 0x133c024843b1226 0x1d2c1ec84ff199a 0x1b4c711852b0d0e))))) (q (q (q (q (w 0x244c3438d7f0516 0x3ab4465428b8a56 0x2c8422d43d99142 0x23cc4dd83dc88b7) (w 0x14ac343888f111a 0x132c14586d31c46 0x244c3698e2308b6 0x2c3c50189c887bb)) (q (w 0xa045bd85091b5e 0x8cc6e6445b85fa 0x11dc22e84b90976 0x33740da8fc70a86) (w 0x189488f89c904c2 0x281438086fd0736 0xa044898e2308b6 0x2fcc1ee828b05fa))) (q (q (w 0x1a1c6bf84cb0da6 0xbe222dc9130a56 0x36d474e85dd07f6 0x1b4c1ee845b1bfa) (w 0x49c1d542f98516 0x441443b857310f6 0x6bc1cd83c912f2 0xeae17f88ed0bba)) (q (w 0x21c05181ad004d 0xb6c33f91050e0a 0x46a439583ab1476 0xc1465d81af0bba) (w 0x284a0d6c9130da6 0x3f9416a8c170cfe 0x372c2e243ab9226 0x3f1c050845d010a)))) (q (q (q (w 0x23b4144830119ba 0x1a1c2848a05076a 0xc0c1d581b50d56 0x244c17c852b035a) (w 0x21614586d30996 0x15ac3a985c3182d 0x21433b867d0ae6 0x6b43698e230d0e)) (q (w 0x14ac489828b05f2 0x412c35240858996 0xa2c36980850e56 0x25400040858996) (w 0x274c505882f020a 0x2714440887b110a 0x388c3438a0515ee 0x1d8c5f985ad0572))) (q (q (w 0x132c14586d30a56 0x604289130bb2 0x1a1c57b874910f5 0x14ac48986d31c46) (w 0xed2000c0010736 0x232a042c8ed140a 0x2c8426940958a52 0x639f80011226)) (q (w 0x144408184a50779 0x1c0437e89c50a1a 0x15a050c9a90f5a 0x14445468d1b005a) (w 0x20243d6882f09a2 0x15e440887b110a 0x40e2958a8d1131 0x14148b3820f112d)))))) (q (q (q (q (q (w 0x20bc3a3810306c6 0x220444288871012 0x40e8188687169a 0x232445a817316b9) (w 0x40e08188ff1202 0x41647f8b5d1201 0x40e18383050205 0x13fc63288151101)) (q (w 0x1e6a0d6c2d700e6 0x13cc6fd8c31177e 0x40c0d6420f89fe 0x1e0c476826d07ae) (w 0x1a1c149820f155e 0x20bc4408a0b1012 0x1eb4288850d110a 0x14ac46c8c6510f6))) (q (q (w 0x2bfa081c0010d6a 0x21c48318d350b3a 0x233c46884ff09ee 0x1ad429586871192) (w 0x221441788811416 0xe7c0a441ad98ca 0x1cb406b84710c5a 0x1d9c3bc83930eb2)) (q (w 0x59c08280571a22 0x3ec024841d1e06 0x133c25e848301aa 0x220c3438a9d09a2) (w 0x221441788811012 0x1eb428880330a1a 0x1ad42958c6510f6 0x132c0d682fd17e6)))) (q (q (q (w 0x1e0c01981030572 0x21ec3d685110d0e 0x1ad429588d918ca 0x73453240d58002) (w 0x123403980491e5a 0x24427f84f709a2 0xa0417e89fd13ca 0x40c06a8ff91da6)) (q (w 0x220450588090d0e 0x446c86d318ca 0x41dc3b240d58a56 0x133c241802d01b2) (w 0x23cc47d8561153a 0x132c4fe89d717e6 0x144444088090d0e 0x14342128885105e))) (q (q (w 0x2364632887b0f5a 0x366000852b0d6a 0x13fc279879b1bf5 0x202406c88cb0207) (w 0x20bc29588811416 0x3542bf8c65110a 0x343c241800281b3 0x15fc13984ff19c6)) (q (w 0x47c1d888a0820b 0x23ec54e8049151a 0x232c17e8bf311e6 0x3643c18033020a) (w 0x1eb4417851101aa 0x21ec44288091416 0x1a1c2658c651102 0x446c86b50a56))))) (q (q (q (q (w 0x12410b88ca8067 0x23ea06ac4ff09a2 0x14ac34380d506c6 0xd5447d40d5869a) (w 0x144405c89d911da 0x14ac06a88050f5a 0xd3400088d90d6a 0x354055803281ab)) (q (w 0x18b40f4897a8067 0xe4c3ac80d708e2 0x110c00187eb0ef2 0x120c016841d01f6) (w 0x133c2868511097a 0x20243d6882f09a2 0x2a74440887b110a 0x1ad4295868718ca))) (q (q (w 0x36634b88a681ab 0x1dc43f6822f0885 0x107407e808115fe 0x1674619850d0902) (w 0x23cc3d684cf09ee 0x220c43d88091416 0x132c6328a9d1102 0xae435a852b0d0e)) (q (w 0x243404980ab09fa 0x48c47640fb8066 0x2e404089d90ee2 0x14442a8848101fa) (w 0x37427b8c330a1a 0x23cc3d6882f099e 0x21ec44288091416 0x14ac34384cb1102)))) (q (q (q (w 0x13f415c80010d6a 0xd3401980930156 0xd8c465408181f6 0x20c12a40dd8b32) (w 0x367c263890b121e 0x37447d87270102 0xcc284800101f6 0x16c2a840338996)) (q (w 0x20bc2658ecd00b7 0x2362040c52b110a 0x132c00080810a12 0x1ad429586870daa) (w 0x10ec22e8ea08103 0x1eb42678fc70a1a 0x21ec5f981b51012 0x337416b82d51102))) (q (q (w 0x19dc33c867b1566 0x14ac34384cb0e42 0xcc04083070d6a 0x117402140dd8002) (w 0x834140868318d6 0x47c25d88cb015a 0x15442a788d70092 0x4447d88b709a2)) (q (w 0x1ad434384cb17e6 0x3aac1e6839b060e 0x4019852b0e1a 0x49c14840fb8102) (w 0x119407d85730bd6 0x2b1c3d6882f0a1a 0x220c43d88851012 0x1a1c2c88ab31102)))))))) (q (q (q (q (q (w 0xf3401986b50a56 0x23ea07dc00101ba 0x49c2e78105a312 0x27b416786cb038e) (w 0x3741e68eab01f6 0x43438b3f11da 0x1d3a06ec0810066 0x4ac28687610646)) (q (w 0x23ec45b890f1196 0x21ec54e87b50f5a 0x23b40d78bf31102 0x3a9480b8f2b1eca) (w 0x19ec140828901f2 0x3aac66e802704da 0x39d406e863f0c92 0x1ad429586870996))) (q (q (w 0xcc04083070002 0x71c2de8ea481bb 0x3ee183870f190e 0x48e43d855b15b1) (w 0x23b43c4890f1216 0x33c452d8d6d024e 0xc1c35a852b0996 0xcc04080dd01f6)) (q (w 0x19b45ff412b8002 0x1444016890f15b2 0x282c3d684d1099e 0x2e94440887b1012) (w 0x1ad42958687024e 0xcc2658bf30b5a 0x2ce46ce414991da 0x119408f80b70dbe)))) (q (q (q (w 0x134428685510092 0x221440487ad105e 0x1c2c0f6888110f6 0x1b5400884cb17e6) (w 0x1ad429586870292 0x374000812b060e 0x2da0a4c0810066 0x13442a88049023e)) (q (w 0x22044428809105e 0x3f1c5c3869d0f12 0x337416b81b50966 0x440a482891b8e) (w 0xc1c35a852b0d0e 0x409580dd01f6 0xcc04084cb17e6 0x5242ee85528293))) (q (q (w 0x20406e80fb0996 0x409587270066 0x28cc09381048257 0x23b46b68bab2352) (w 0xf5c1e687130e2a 0x20418380dd0256 0xce00086870066 0x20608d8f050a89)) (q (w 0x120409385e30ec9 0xa442888d1b005a 0x1eb441784d1099e 0x22142108809158e) (w 0x3484440888310f6 0x14ac34384cb0f12 0x1a6c482802d8d6a 0x2fcc51988fb11ba))))) (w 0x132c040831d0312 0x40c9750066 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17046675541),(1,3689691126251171102738),(2,89620802142363),(3,107214867234971),(5,959373385405841557),(6,7281642570371838881210657738702889),(9,130307900358885),(10,224855228514332),(15,222656339492894),(20,13020446739),(22,3894638629537089791258232867004474),(25,12281946197),(26,958539),(27,1736821),(28,106663500800149),(29,106664641708181),(30,116011497177237),(31,633902378470293663220411883703),(32,3947941034184375779356),(33,116011497177239),(34,116011497177243),(35,63475763668198435427893396),(40,2535603285633552143932917880659988),(41,115460902140264384138526838),(43,7728281438769489518686487435550772),(44,1067482319739986133),(45,1585372632151982168),(46,959373384130699413),(47,1067482319739986101),(48,959373384130732181),(49,1031445275444158659),(54,48382471282713),(55,16980074677),(56,954879131560116373),(58,267919558468112002453007311688265211770068539757764631),(61,864791194214834235),(64,633895123808310098599735173205),(65,140203102052521),(66,1144016572014461044),(68,873798943896756375),(69,89620802109591),(70,107214598766743),(72,140203504623791),(74,948316476256020991405137297493),(75,140754468823269),(76,579420018095510015956327317563),(77,9371810780640545595444),(78,1261043633482833940),(79,1139539913710649522),(80,1022576860346033900865964163126),(83,9298190454025400787113),(84,8449473576404574814344),(85,1884279),(87,77682818989662004187431029),(94,569521333927362438720526475381),(100,873801142919995547),(101,873801142920011931),(102,107212988186779),(103,1148547663124029642),(104,1585315453050822687),(106,4612136432272100991036),(107,1270046982769172501),(108,126454038716440),(109,8523422683386248241304),(111,1585315451708350485),(113,1058471820607897787),(118,792339660444930361864583913525),(125,9408915964911372656793),(127,12080619637),(129,7140255034235307738596733495189557),(131,77380661353286230221521079),(136,10470252695),(144,292766414929125401),(145,14056914438956339920955),(147,1917039),(148,8707908164913420845219),(154,8671005668466027520170),(160,13134604255219358687267),(166,77078245430942385655374010),(168,139103993241793),(171,7084369478402897338420),(172,121510263480489),(174,42041906543572879505268166289869963381),(177,16913244333),(180,77380661434353223074324663),(181,9408979019155050914018),(183,8671001154970526761116),(189,77078245430941285472493737),(190,178675740147740),(193,1540356429101334628),(194,140754602934383),(196,1153048513569276057),(199,636371004071352799089283842184),(202,129757876101316),(203,108203214782563847118331939),(204,314473644503633332973248831529),(206,9408979013654875119784),(208,1035920276963319847),(210,8376927351593283015495780376436787),(212,127558852354211),(213,102816619552937),(216,1148518522038804630),(222,10200997911),(223,42706581401074455520852353478290686114),(225,1144028117692047542),(226,5192928245133132609799026356166697),(227,140753059111065),(228,16913301621),(231,633895727164406250445278077088),(232,9335101946125364928664),(237,1026919682362220584),(238,140754602672239),(239,77380661420827578235044022),(243,68623870028556839621334965430148890642),(245,3800322046149255421993),(246,1826991),(248,38387453538401382226673705),(249,229256563482677),(250,138553902006399),(251,619041353202865443284259807396),(252,50581897404441),(253,125908377051289),(255,1058450378587398298),(256,1540357528612962392),(259,1148534466165514392),(261,9224241336049013792938),(264,1612345298225913903),(265,77078356106904328266588341),(266,126037527299839698288935004),(270,71939646596757716448125064),(272,13614192581187109355579),(273,139100972507239),(278,1342104578082299938),(279,1914094719731540015),(280,139642339319867),(281,874061836851331264239381446741),(282,11806208974138999431207),(283,32341643664036842998800407),(285,909835989534859443),(286,1139516821349032104),(287,100067035119783),(288,77380587377133459514654880),(289,188031924879512),(293,345768427872632782156547433894475294195882),(295,75566534736084739538108586),(297,77380661420842974082556130),(298,77380661353286228275290280),(300,864791195288797241),(301,1657385142991560745),(304,104465887043750),(305,9445872513898197254300),(306,58337681405931763935813792),(307,5111746645579663416925184821362772),(322,619039843521447547234048868504),(323,77682892826207030642688150),(326,1058448729051619482),(328,1657430227263799400),(330,574474002143972770442814759048),(334,313097664459816564970450915824247752810549),(335,5071186778737607276167415532298391),(336,77380661366800328511209695),(337,8412580088805770371189),(340,1135032461698179112),(341,1153061708111864037),(356,9298185939429985812597),(357,9298185953174552494197),(359,138004212932777),(360,77380587633866129219944636),(372,77078245219249010892988589),(377,140203236221103),(378,58035080926042200082284603),(379,1053948428227633333),(383,1040437629345521833),(389,188029844054104),(391,77682818958153849293316249),(399,1026926280237293632),(403,32039412254177979615526942),(404,25636626542),(405,66498779238544706291056793),(416,855787295844155546),(419,846777347407585433),(425,579425458261482080967080673321),(427,2892097),(428,105565331325053),(429,5152358506811318336496582952034454),(430,37783211800348677456191513),(435,36876591411788274305744937),(437,99517145047188),(438,4665481626611654494922750465073301),(445,68915856105527763876479064),(448,619040748813742612263973699738),(449,8523224525002509721750),(451,75566534713559593233326251),(452,15436079215),(455,5192923331761203860032088981323956),(456,309521886338902319563817844761),(459,8449626698791972552867),(464,8523422683386248241288),(471,427414925750045396263407443350053695242258),(474,9371756729744275439675),(475,15302484165),(485,31435797912608605819281449),(487,38386789370037538998624275),(492,186929057562709),(495,140203504943297),(497,1144019871287689398),(498,193528878268448),(500,828762947891519640),(501,9335110963770651222184),(503,58035154767076532647796800),(506,11806208975238511108125),(508,6490564214786651974640307351568412),(510,626468692793727478442363379880),(513,869297544702107805),(515,309521885785378385868605554729),(516,13134604254669602988077),(518,1153060605781303479),(519,2877989338365145849879),(521,75566497675943613354492063),(523,8670839013837727244442),(544,61151830895069501846813119515803877410),(547,140200686084277),(550,139650863120536),(552,130307430449349),(563,2048768504766133258877871556116507),(564,30575956024755575214344294199477444631),(565,139102516682905),(575,138551351492760),(577,193519952699461),(584,348491517940266553748808664189905351868452),(591,8633895965198249590849),(592,38388006990243397802205209),(595,1031441426213814467),(596,15495760461860801429574),(597,8117540287062723698850),(598,75566645434563580304875690),(606,193520221225039),(608,77075957818478072257888408),(611,208915598762069),(612,14228807843),(620,729670011522867349),(621,210564664754202),(622,1022438076189417620),(626,139648110886974),(632,76472712510875411835805852),(634,209462871244822),(636,1153061707843354811),(637,140203505017001),(640,9335007364485741740097),(645,75566424055620297683386551),(647,572021481489129534),(655,230496074983088776414400732067715383686453755134877749),(656,172884214058017039307148309069337645735986),(657,14130755463393636425757),(660,948298946684053610696542953525),(662,1531272257522278429),(663,4612181471566171217973),(664,4686004455216343588905),(665,1711436586065502285),(668,1126024163871621271),(669,8539208914970017890589487953256517),(670,139654017663206),(672,1126026914664079523),(673,2080991),(675,631420452950751891107704324258),(681,71939646596768712168497321),(691,11437553315291949621270),(704,51177630847327096981725268918852296754),(706,881444743842984925566052040722),(708,1153061707239088311),(709,31435797993686594593783844),(710,108203214782563847118823494),(711,70428378623756191166537896),(712,77682892790171088945864873),(713,9298199470570504364201),(714,15906660549),(715,69825901297686),(717,188022394380319),(720,15302295669),(725,1058473471217803428),(729,12684845207),(731,59485346408086460724133205545735929874),(732,30575956024762526722328565548457975909),(733,75566460949101296263512231),(736,9408897950513266147496),(741,8486322012609848328257),(745,7220825052122675318838446948319250),(747,626468995062080378246763552937),(749,1040457421292904614),(754,1044962121438879927),(758,619039843558341050225277698216),(769,1071986469458493610),(770,569510453373561912382741987430),(774,188025011896390),(775,4612100385331193765929),(779,58035080853985706092535867),(780,139103791751349),(781,9335124487216333217962),(782,310372747068467390952825149006305519484992),(783,77077654918930103683768474),(784,581901944684940443942466732190),(787,9408911463508352622755),(788,15975173134245991538713),(789,500955798692416787676060131130874993844258),(792,13578415991794927706191),(793,1657381844389732399),(795,103670075027422262244081749),(797,1035923583082487973),(798,70126220825224439517225110),(801,927847638929727662),(803,93695551328666912121307177),(806,71636972352453842398707867),(807,1603340297994412073),(808,9445872502353325154473),(809,1144045712696787135),(811,75565464631252238319632554),(812,990909029164531860),(815,9408979025752254890190),(818,20273079967613141864494776289038098482),(821,1917051),(823,569521333927353424921450283063),(826,15938536383718563266610),(837,69288058031466275426581993410924003349),(839,302093036513287634981631705113),(849,3800484176835083935785),(854,11437553315291949621273),(855,71939794188732402624905386),(857,4612167960216727887913),(860,564558692994874791719801880617),(864,1144028117692047546),(872,591792769544069535412492648536),(878,20273120547288536370527403146062741545),(880,105563922038933),(881,2854842515468085665397157175324883564000346280),(882,1157564205341278263),(883,13020602547),(887,572015983528304678),(892,1148524019999506517),(897,210015244632126),(908,140200686084279),(911,15705055343),(918,213859441066002),(919,7084360455806452932667),(920,216058464321554),(921,4624835085830009410583435132960793),(922,218257487577106),(923,15385116046008651669554),(924,222655534088210),(925,231454110580806),(926,14966964375),(928,4612140914429103874089),(929,3481957),(930,792351145461658711015782809702),(931,3547457),(935,3947941027037617307676),(936,217708402933788),(937,70726846483467560496824412),(938,222656205258780),(939,15495544262687186960406),(941,75566645434563579096678556),(942,217708537167902),(943,569510453226042011784687075380),(946,3925075449952871142580004537969310920960335890),(948,2804202369217804386331),(949,69825901404198),(950,12415664182),(951,126941159077133091793756210),(953,11806208975238712434729),(955,3547417),(958,959366788336124057),(959,140751784042649),(960,15643388478539210440754),(961,15237560108917600305202),(963,130857387729094),(964,208921437380730),(965,15532708014096953131058),(966,15790962431128886853682),(967,139103590588597),(970,3252519),(971,56826890396704750543277495733033615378),(972,140204712665275),(976,140203706032315),(979,3514711),(980,3514715),(982,3383643),(983,7969952822024561991833),(984,2474746156023767941341239402995753),(985,36876517584258142478704665),(986,3449141),(988,69958675696886884148716278478306713655),(989,3547445),(990,572020930927616055),(992,3449143),(993,127557644517529),(995,3547447),(996,229256563998805),(997,3383611),(998,3416379),(1001,3416411),(1002,9445872513899808063692),(1004,140751985352857),(1005,8154433775211216740500),(1006,1153061709118292126),(1011,1720444884563271739),(1012,15385134061507276718130),(1017,1751956335375212610),(1019,75566534713559592830648482),(1022,38387748726837308958367797),(1023,75566645434563580237725866),(1025,1062978718837366954),(1027,46733606690845),(1028,3449173),(1029,70730572982507517779066984),(1030,1040457422299635881),(1031,4650170900444703278973109591625411916160270354),(1036,1612358492500041798),(1038,31133566367625808347283497),(1039,1153060608600146101),(1041,22951682073),(1042,292173496603584993958035849254),(1046,3023201),(1047,3514721),(1048,38387748726843908242759733),(1051,3416421),(1052,3449189),(1053,93091568025199964062130212),(1057,3449191),(1058,3481959),(1062,3416427),(1064,3481963),(1071,1067481766225600674),(1072,11806208974138462511129),(1074,4686004455216343588889),(1077,140203303379125),(1078,68915560935102388437794964),(1079,4685869343928719056921),(1081,572020931531956274),(1082,623997346445266223230250221770),(1084,76171551079744411008540867),(1087,37783433282878050377572372),(1092,5111751598851494436377526739067060),(1093,864791194214563928),(1102,4501528028172660531250),(1110,3772944180076203940478927766036504),(1113,9408965506157010739355),(1121,13208400242012121243686),(1123,31905244872720457736527122280273903666),(1131,37783433282878050847334441),(1135,4665429634036735767131080534966334),(1137,1044962121438879913),(1141,4058747622507420246057),(1154,1026889442436776006),(1155,1135023667216302232),(1165,14094447508078491328630),(1170,2474746160557239764895549119455270),(1174,4686022498753656176702),(1175,9224218816401206755482),(1176,11806781000569364742204),(1177,115461713797001428335509614),(1178,8449581680390569484436),(1180,9224444023324234260675),(1181,1711436586065240109),(1182,215509513912350),(1184,4612235513111626817577),(1186,1153048513569521857),(1187,9335124487216131555484),(1188,139104127639708),(1190,30528513202539431115063314),(1192,13208400240362920927270),(1194,13020651699),(1195,1139541013624758459),(1196,71335072983970160288563362),(1198,1126029114962755762),(1199,414377898653687833),(1200,36876517584272436398317593),(1201,11437553318590417354777),(1202,75566018042581648525205658),(1203,12544457070244822450261),(1204,427446162912244386470158854985494244532263),(1206,3800380596242677555223),(1207,1126025815018324131),(1208,1153060609606656203),(1210,140752991887513),(1211,1711436586065338421),(1214,13355992209000575574090),(1215,1040444776640749731),(1216,13355992209000575574058),(1217,1071985917487964323),(1218,8560320698774942441636),(1219,11990861072357764194370),(1220,76171551066228664860909738),(1221,13134604255219493412900),(1222,140204712984792),(1224,6247232247504869747649090561540116),(1225,100617462005910),(1227,188023401283663),(1229,69824894451734),(1230,75566571647587285265301674),(1232,1029997245772269737249755029554),(1234,139103791751351),(1235,3434452248608184778661538516841426310284902418),(1236,3383679),(1239,3416405),(1240,139102718009528),(1241,869299193969549462),(1244,619040749404038425371928182938),(1245,3416445),(1247,38387748618745421350051899),(1251,14020088509750529499195),(1252,104465887043734),(1254,869297544769233046),(1255,972894631594852509),(1256,8539149485384212424323263120162850),(1258,9445872513899740963004),(1259,15638241382),(1260,1148521271623344282),(1261,292768064666525721),(1262,75566387153117803982659771),(1263,140751985451189),(1264,1126024165952209058),(1265,8117526774614708166811),(1266,140751985369269),(1268,113262516822174),(1269,3137889),(1270,9445881521098727342287),(1271,210015244730430),(1273,9298131907781208932548),(1274,37783433264874647655456788),(1275,856691382817524615842103656482),(1276,38387748726842259378315332),(1279,100617461874751),(1280,71939794188723605458084010),(1283,1058471820607840437),(1284,3383639),(1285,3449175),(1287,140204713033918),(1288,1720444884831707191),(1290,5213205735924504865740070982402244),(1291,3894683212606545711337515946770524),(1292,572025879938293852),(1294,140753059094681),(1299,75566645434563581378576554),(1300,1148557008100139191),(1301,108205059456970668183699511),(1302,126455112343653),(1305,15302197353),(1306,1058470171340456123),(1307,127557644509337),(1308,1153060608600088763),(1310,5071191731404348237047982651048090),(1311,70126220802705891154796680),(1312,3947941025937434574866),(1313,1558304301116776491),(1314,11806208973589176557600),(1316,93696104744503220824875030),(1318,210565000265798),(1319,140751784124569),(1321,75566497806546353012359327),(1322,103366375415972),(1323,93696104744501571624558614),(1325,1153061708312854715),(1326,1032497610030232486351093956709),(1327,105014300475547),(1328,208915598884980),(1329,140753059094697),(1330,824256599686430870),(1332,77380587633784203992539161),(1334,1657385142991724585),(1335,188022394380313),(1336,5132034008454961652883081253052599),(1338,93091014622876103306715156),(1339,36876591452319024033611826),(1340,71335294344899594626162860),(1341,1031441424804290713),(1342,218257487749171),(1343,8449568153646822359188),(1344,3137847),(1345,7464719046296732660641459125714985),(1346,38387896071083227223572518),(1349,193520221036569),(1350,1585317652074078233),(1351,619042261631404247767808622746),(1352,819750800968704165),(1353,61150978811081677047066368205723729968),(1354,190225914478684),(1355,93091568047718511887687716),(1356,35667591805199002915881010),(1357,196271349350507),(1358,37783433390979287056089120),(1360,38388006990271438771683388),(1361,1040448624193347737),(1362,9224227824150620053658),(1363,1139536614102032565),(1364,115154538245347964873383974),(1367,4612217497065192120373),(1369,208915598835804),(1370,2474746160557239886508683923177492),(1371,210562651455520),(1372,572020931263504469),(1373,66498890031626629506416793),(1376,14093884494345342033979),(1379,3481969),(1380,1153061709319880926),(1381,14020088513049064382517),(1382,1071983720276967590),(1383,1058470171340398773),(1384,1058471820607840434),(1388,15237506059673549897787),(1390,188028702883910),(1391,4058752127208102871078),(1392,4058752127208774107206),(1394,9224412494276874133685),(1395,38387748699820661211217982),(1397,2535603293492750608089669339357206),(1398,140202229637304),(1400,4612167954170957701188),(1401,1603345245931348036),(1403,1711437685778710620),(1404,210015244755054),(1405,1396149973036736537),(1406,140204713033950),(1408,1071985917756334243),(1409,128658296316003),(1411,102266796671027),(1413,1153060608600088757),(1414,77380661420835825511833774),(1416,1531287651155091524),(1417,633901773896640328971605983412),(1418,12988048123841177313312),(1419,139103053717676),(1420,1076488965346123938),(1421,15495828038947439312925),(1422,130307833233565),(1423,1040435979809480854),(1424,15436079223),(1425,17047142519),(1427,11585127268431583174682),(1428,1657385142790397993),(1431,881511235242692595684165124132),(1433,3121521),(1434,8449568153646956716201),(1435,7261870194180952373619687216832553),(1436,122608902586519),(1437,1711437685778710588),(1438,140752857792681),(1439,1148548761762881719),(1440,1058450378654703779),(1441,210015244607591),(1442,13208364209916567019555),(1443,8006846301925039898773),(1446,25502392436),(1447,572022031043592240),(1448,1071984270166999111),(1450,9224227824150619938979),(1451,125356406562981),(1452,139104060186811),(1453,1035953272848670804),(1455,9445881521098928734398),(1457,75566534655011149279830165),(1458,75566645439072129009705165),(1459,9335110951675620638893),(1460,9224444020573777477795),(1461,75566018042582198885171357),(1464,633902378470226107574183706792),(1466,1135019818925662388),(1467,11806208975238712434713),(1469,1040432131384565912),(1470,125908578402473),(1471,1711437685778292789),(1472,1148547113099608242),(1473,210015244214327),(1474,626466575439337518188859728020),(1475,1071984270166769859),(1476,619039843521447562077590167720),(1478,4538295389689775177750),(1480,1126029113754673330),(1481,98966449619093),(1482,1040448624126238873),(1483,93696104730990772742447142),(1485,945856920660845053127605305462),(1487,115460902140264387829555322),(1489,8338932739496235008195),(1490,14020579440595034865756),(1493,77380661420842974015078583),(1494,9335110974218427859112),(1496,364816861537484828),(1497,65289779658988574517436552),(1500,70126220951332925597876386),(1502,193519952699424),(1503,454917993223741458),(1504,23220150301),(1505,11806208975238779543593),(1506,3137857),(1507,1531279404549447757),(1508,38387896071086526094024729),(1509,459408398442840082),(1510,1126029113553281187),(1511,115759148765143262889959477),(1512,7140254967138965451719742316576792),(1513,626468692387845065625761702041),(1514,6896269359053812223692731379671093),(1515,1153060607123529834),(1516,69520245219352135603650710),(1517,140751716941976),(1518,13134604254669602922537),(1519,948298946683981548703988490290),(1520,1441187618913329177),(1521,856730073757130737513176973404),(1522,126035202699308347970510901),(1523,76473782521135621226266792),(1524,1274554981986754578),(1525,4650170900444703278971900186190451370537222171),(1527,8707921675711229157559),(1528,572024230268043286),(1529,1736793),(1530,9445872513899808063691),(1531,633902377806125290579614507190),(1532,4706091025564679440164791304700072),(1533,140752857768105),(1534,56830784891726897396237474822609100822),(1535,57496047703875097035267761936404094994),(1536,70126147164355531113824418),(1538,127243944051482240654024754),(1539,13134550210372348321833),(1540,202317522337869),(1541,619041959399953867500881748130),(1542,756688303973269527),(1543,11806208973589243666463),(1544,8671001156070239936699),(1545,38219199552121186337030554409224331320),(1546,126035018231867608928903218),(1548,227807566732758231721431154708),(1549,1144019870952112191),(1552,216060813664274),(1553,1153060609606778941),(1554,20273120547286420528810988784975274025),(1555,38552297681425853346640671862313779362),(1556,1053967669210669108),(1558,12544200349672429494291),(1561,1540295949652500499),(1562,14564368408),(1563,1126029113553248419),(1564,15385404277484918947899),(1566,8560329707621316886567),(1567,626473226413129483444362313896),(1568,105565599555647),(1569,140203303379127),(1570,4612208471722250657818),(1572,188026622754904),(1573,65289078637663483025604744),(1574,563017031415988298),(1575,69218973125759544814043284),(1576,127243279892103603696345124),(1577,628949106528620769134520156362),(1578,93696104703966975552249878),(1579,302093037177424473629817077810),(1580,1148521271623344298),(1581,16912908405),(1582,1540347630994841670),(1583,1342104577746755623),(1585,9224227823600260194458),(1587,77380587633858431631794363),(1588,11474424317880851775538),(1589,1126026914664194211),(1590,139101912670389),(1591,3800349060048760324114),(1592,623987069653349679364358611097),(1593,959370086871089305),(1594,130307900350620),(1595,122608432717980),(1596,70126147164355531113824423),(1598,215511728971806),(1599,75566534654995205287329941),(1600,30528513202534483111411730),(1601,7010605014608973611157),(1603,16040845470),(1604,9445881521098190209182),(1605,414377899324776473),(1606,69520318997319581516685364),(1607,959372285894140040),(1608,11437260579666835947545),(1609,4685765759488022167590),(1610,11806208974139200823337),(1611,140751783927961),(1613,76169411005200041977569372),(1614,9408695264337355686042),(1615,93696436785893249061896230),(1616,1062978720179380399),(1618,9335110974768318029992),(1619,500952138650474169410240706564168744157212),(1620,131403519197352),(1621,36876517624813079113383977),(1624,5111786248175313583494465213120661),(1626,589329887152247247434874732706),(1627,9224435015573143109795),(1628,4686022469614584635414),(1629,127008090030249),(1631,1396151622304178207),(1633,9408879935013969739963),(1634,9372022455321329320094),(1635,619041354937053067384743846050),(1636,8449599696438547734707),(1639,188022193053721),(1640,7859263334439393239193),(1641,7084360440963784286267),(1642,65289853518029062610895001),(1643,5111786248175313583494465213104277),(1645,69520023853916902279889046),(1646,69823066997088299727077529),(1647,188025011896342),(1649,186925366026308),(1650,140203303379128),(1651,75566645434563581378683050),(1652,1153060608600146107),(1653,855784546461073431),(1654,4316871413709347971098),(1655,10403119255),(1656,1153061708111863998),(1657,68915708509054978382643348),(1660,1071985919434211494),(1661,591805464076872770557117251720),(1662,5071184301648123405571903937028244),(1663,1130506872912519316),(1665,105565801291950),(1666,13826089157),(1667,210015244697710),(1669,9224367436838580076701),(1670,76170960756909156876255428),(1671,1540295949652893763),(1672,2878034384807786692636),(1673,569510453373624978173438951476),(1674,767592343199653063989620260905),(1676,1878049428829806621),(1677,1585315453050822685),(1678,5071184297113470855272393300320418),(1679,1139539913106489500),(1680,68727664967754),(1681,1058449279075770522),(1682,140203236270249),(1683,1148557008704118959),(1684,571989592027619350),(1686,9445872513899338309819),(1688,15906611389),(1689,1062975419295498403),(1691,3137883),(1692,127008090005673),(1693,8744675526429528965284),(1694,1044961019980849315),(1695,112162871140533),(1697,1062978718233223331),(1698,55315034644333737875931239),(1699,8486326532155280474271),(1701,65288783480752204265234568),(1702,125908578476201),(1703,619027450555939877247706792103),(1704,572020930927640626),(1705,126456723071040),(1706,140752992379033),(1707,125359560949957),(1708,37783433336941040001318980),(1709,4685995468910628421682),(1711,20771662180299868196784403212772540486),(1713,75566313352632909486923959),(1715,792352354387397244354023620664),(1716,4612235511463701569586),(1718,140752992379064),(1719,9445881521098123124919),(1720,1657385142991724589),(1721,8707921670211926048931),(1722,12544673243026936209428),(1723,93091568025198314727579668),(1724,1044962122311393471),(1725,1144052858314293432),(1726,574473093789347045242760929416),(1729,1026915284316119205),(1730,188025011871766),(1732,37886689694411763864345830412215836725),(1734,9371756729744879419451),(1735,572013784303386662),(1736,878300893853974677),(1737,139654890045668),(1738,7600954874761418440871),(1739,93696104703966975753502742),(1740,990910679572709445),(1741,1153047963746369704),(1742,65592047962335586729246868),(1743,25502392421),(1744,855785096552456355),(1745,15385107025613982179396),(1746,75566645439072129009541283),(1749,1914087021606346793),(1750,140202028310681),(1751,127008962707640),(1752,819753550150434983),(1753,93696437024588977114882086),(1755,127557644394649),(1757,127558852698278),(1758,125908376952985),(1759,11806479192865622122537),(1760,1126024165885100195),(1761,25502392405),(1762,810737553594581141),(1763,1148520721666203814),(1770,37783433332437439501230130),(1771,9445881522749269983391),(1772,619041354937035044741709250732),(1773,93696437024585678647124006),(1774,25636626494),(1775,131405465313438),(1776,68458913339819164120602415364221739106),(1777,14094177263506634489915),(1778,15385039471619571621956),(1780,1076488969238724799),(1784,2474741204868073799700546520014898),(1785,619039539887923000384047759510),(1786,1058472919313989790),(1787,623991300118846993629502046260),(1788,37783433399999681121714226),(1789,23623016528),(1790,140752991985833),(1791,4746653363752714963177260807135316),(1792,38388006990271437563502651),(1793,4686036009554618622011),(1794,314473646569938915446151954482),(1795,4036784733249144069298292252220614951111057506),(1796,1139527815861174425),(1797,4686036008454704562231),(1798,11806479192865823457325),(1799,9371999958213174616116),(1800,9408965504507206656175),(1801,107212988154007),(1804,860289794953273506),(1805,619041959436878867652291281068),(1806,1126029113687449763),(1808,1523835),(1809,17047715963),(1812,70126220825230486764150952),(1813,37783433390989183734743120),(1815,869297544769233062),(1816,105563317854263),(1819,6198678034646481461301),(1820,1878139597306699898),(1821,1058472918575931561),(1822,77378373745326615627628704),(1823,1067477920552427668),(1824,1126026914664169635),(1825,127008090022057),(1826,1126026914664243363),(1828,628949104905095597822871683231),(1830,125356406186101),(1832,628949710770138101471513665591),(1833,9408879925118163730598),(1834,1153060608197492923),(1836,139101912670395),(1837,76473265985269513026232484),(1838,112163139592379),(1840,8458022327384484437642323316613148),(1841,1148555359906414767),(1842,9445872513896586518699),(1843,77380587633863379971121345),(1844,208915598884924),(1845,302093036697795597120659955753),(1846,1441187619047546905),(1847,5152301555825748371662802567217202),(1848,1035947225601851416),(1851,1139534964633067698),(1855,9445768919010059288729),(1857,8539196535569588030687157965742130),(1859,569521333927380453119035916406),(1861,77682080921732974277501078),(1863,1031425481885638804),(1864,1058470717337813140),(1866,70124781916130796891324552),(1868,1040432131384615062),(1871,131407411994782),(1873,9224241334949502181530),(1875,1148557008368713906),(1876,8117526774614708134039),(1877,140201558532279),(1878,186922681409561),(1879,77380661434362019100459201),(1881,860287595661549730),(1882,1071983720276500646),(1883,1148547113099706558),(1892,9224214307853038772375),(1893,15436529783),(1894,14228324441),(1895,17047535735),(1896,127007888580761),(1897,128658297356387),(1902,1053968770869780564),(1904,864791196094103609),(1907,9224435015574619676847),(1908,140201558532283),(1910,1026926279431847985),(1911,139653413257335),(1912,69218530291297490912559260),(1913,1135019818925662394),(1916,139103590424745),(1917,13826056389),(1918,138553767395445),(1921,828762948898160788),(1924,94905178138070439944429594),(1927,8781650092016168157382),(1928,619041354937035041443644129442),(1929,41543162098845817585492202763215798434),(1931,626468692719931498797232283835),(1932,139102718009527),(1934,1148557008905748670),(1938,36876517624813079381860393),(1944,131407344877727),(1947,9335110958272690364570),(1948,8707921672961711890605),(1951,869298094323679380),(1952,129359564235799594768228405),(1953,14094348405790032707643),(1956,1148544913942151361),(1957,77380661420842974015127738),(1961,139654017630367),(1963,9224435015574619766959),(1966,106663500767381),(1968,111229587984626990443200612),(1970,864793395117137981),(1971,792351145461577602233971179552),(1973,4746653350453054937645873344430104),(1975,12618608857901358055479),(1977,8486367067297953923135),(1978,106663500800151),(1982,102762974726246480193552407),(1983,1126025815152615587),(1984,855784546460967062),(1990,8486367065098930667583),(1993,66799940656189649328455816),(1994,14094366441079263150198),(1997,115460828353285890277064804),(1998,115461049714214774791684214),(1999,9224227823600461521044),(2000,7822230227551531991077),(2001,1720503715952058490),(2002,990909030104211609),(2003,93700237387201062685180022),(2009,3136216739298148761629),(2011,113262516986039),(2012,115460902140262185115271286),(2016,1612349146718330947),(2019,873798943896707223),(2021,4686004478308906516542),(2022,107599010113662765448470569),(2023,1720501510016548926),(2025,140203773485214),(2026,1071985916682657955),(2027,633901773896626827518304231602),(2028,841856053016797495743725871155),(2029,9224218816401005469850),(2030,1126025815152566435),(2032,71032730672951778725888163),(2033,55617340003330373889319048),(2034,855786745887121574),(2035,126456052408487),(2036,3726625146794364149781),(2041,42540427933788688937144552583939440820),(2042,7969853728537095381128),(2044,1035953270701187124),(2045,11806780998369401077819),(2046,76473782516629821971726493),(2048,1053947876122378273),(2055,9371999958215322099796),(2057,619041052521121706996013637800),(2058,12655015938598263078962),(2060,5152351080682461322716897906999454),(2063,1135037413527888044),(2067,2474746160557239886508683923324978),(2069,96720264359761982035288117),(2070,77380587534774289812488357),(2071,111229587984633591405330484),(2072,864790095777169465),(2074,9372081023009688846360),(2075,127007754477737),(2076,140753059111093),(2078,9298194966421120737344),(2079,67103537305263849730162838),(2081,38387896071086526026915865),(2082,75566571647587285131018405),(2086,140751784050841),(2088,15436415081),(2089,623997346445266223230250295493),(2091,572025879938318391),(2095,59489443474633438990111421988497457199),(2097,1585317652275404831),(2099,111233129390158788189265986),(2104,37783285758476052389650484),(2105,396352505296379929),(2112,1062975421308903593),(2114,115461086585174478713471094),(2115,69520245214845787197161622),(2118,842273746974982294),(2119,619040748813742612264443461786),(2121,15533180894256984653874),(2127,4612082381928203214873),(2129,138554371817629),(2130,14094366441079263117374),(2132,9408681751889541669027),(2139,9298226471827102138524),(2140,72241877939066984071413896),(2141,1067478468093345957),(2142,1026924630970269861),(2145,810740296265965623),(2146,111229661663485007850414145),(2147,70730646976620254123032614),(2148,70730646814490667537399846),(2149,140752857784489),(2152,767591740213023276102954287163),(2154,959367338091946137),(2155,138554371768477),(2156,9372081023009689075764),(2158,125908578279577),(2161,115461049885321323726422078),(2163,8486529178192841777176),(2164,38388006990271438771683390),(2166,864774695634264087),(2169,1724948484660822076),(2170,126459139391593),(2172,9298226494917047722164),(2173,12618527815103667175488),(2178,1044962122311262374),(2181,1040435980078080169),(2182,76775423666717570975252678),(2183,1026920782679015475),(2184,139102986444987),(2185,25637503103),(2186,139103724642473),(2187,1139537712271311035),(2188,8560329705973794463902),(2192,93701122785877303921459262),(2196,1044962122311393487),(2200,9408884439714182586563),(2206,9224444022774008684714),(2209,37783433332437440373948484),(2211,7969952822024763351198),(2217,1126026914529992867),(2218,1126026914530025635),(2225,855784546662342809),(2226,137453047791715),(2227,96722478149251443165265980),(2228,631420149132809441467375648930),(2229,9408897951063156179119),(2230,188026622509126),(2232,129208119845033),(2234,1071983720276615337),(2238,1491063),(2242,9445881521098123075767),(2243,15385638502049541685340),(2244,50779496632310889619923003),(2248,208915598377013),(2252,14295916706),(2253,107214598815895),(2255,873797844385079445),(2256,909835989534924979),(2259,1058472918307455145),(2260,140752992010409),(2262,16913170525),(2263,125358553464925),(2266,93091014622876103306788884),(2267,61662153604879651886669980),(2269,42208059943998700112592529993692856474),(2273,5152351081587569096297995543396522),(2285,125908578394281),(2291,9335124487216131694765),(2293,103669890568996971142897717),(2294,9408708773487305867414),(2296,130305014243502),(2297,1657383493657174057),(2305,1736797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1825502 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37e4487855b1215 0x12bc13b869b17ee 0x1f7447688dd0966 0x132c04087a1128a) (w 0xcc35a852b0d0e 0x438b87150236 0x3762e782908103 0x37450e8f651261)) (q (w 0x220c4438ac70e8e 0x13e429586871566 0xcc4ba8081030a 0x9dc60241058002) (w 0x220434d890f1216 0xf7c4a286d511ba 0x20427c88ed020a 0x1ad429586870996))) (q (q (w 0x372040c0330002 0x177409386d51666 0x8145d98a3481bb 0x15cc067860108ee) (w 0x435c09c8d4a820b 0x4167088027020a 0x41447683551261 0x3746e188870e8e)) (q (w 0x1a7447d80111fea 0x1b4c2ec85dd0d3e 0xcc35a852b0d0e 0x1c4c388870d0e4e) (w 0x3902082c0010102 0x45ac2e38eb31b62 0x1504759412b8ae6 0x20426580330e1a)))) (q (q (q (w 0x2ccc14841398002 0x171c2b58a330daa 0x132c09581270272 0xcc35a852b0d0e) (w 0x1c4c388870d0e4e 0x4ae08280010102 0x35a448282791795 0xa446e8d210d36)) (q (w 0x1a1c2ab85750ad6 0x132c5f985ad0d6a 0x237434d89048273 0x13ca0a4c4cb17e6) (w 0x6b634d87c91026 0x114c3e4881315b9 0x6a45f981390b8a 0x1ad426581050256))) (q (q (w 0x404087110066 0x20bc5ea81028103 0x221425188091416 0x1b546908d691102) (w 0x52446e917d04de 0x2fcc35a852b0d0e 0x87c65441058996 0x4ae18b84150822)) (q (w 0x287409cca331015 0x43c09580dd0312 0x1c6c4ba871d190e 0x1ad4295868719e2) (w 0x62604080330002 0x52447d91890059 0x49c01986871466 0x45b20e6c4cb17e6))))) (q (q (q (q (w 0xa9c44080ad1416 0x26146dd86831566 0x34f45dc81b908a6 0x7342b58bf90626) (w 0x14ac34384cb17e6 0x440c487270066 0x461a0f4c0010c96 0xd344148bf9154a)) (q (w 0x73454e85510ad6 0x7a408f810917e6 0x132c324864b004e 0xcc35a852b0d0e) (w 0x40c487270102 0x2b3454889848213 0x398c0e6856b0f0e 0x42401980010996))) (q (q (w 0x40c487270102 0x10843f987668213 0x41469080570946 0x1a1c36a814911f6) (w 0x2fcc2d686b50a56 0x1eb45ff40578996 0x2bc443d8c331ad2 0x1a6c56589f504de)) (q (w 0x237447d88cb121e 0x15c2c987c91026 0x132c369810917e6 0x16b401986b50a56) (w 0x15e00081890e4e 0x171c8948e631b29 0x18fc2b98eb70b8a 0x204019805709f6)))) (q (q (q (w 0x2ce465a40578002 0x31dc7ea82f3016a 0x33c30790d711da 0x23742868465116e) (w 0x3adc6e1887b0f5a 0x23ec008863f0ae6 0x177434f869d01ba 0x62439380570bb2)) (q (w 0x1ad429586870da6 0x15e04080330002 0x243c485855b1ad1 0x1ad42ec88dd04ee) (w 0xc5c67240818066 0x1c245a88adc81bb 0x7344408d551416 0x2fcc04080dd174a))) (q (q (w 0xcc29586870996 0x1b3447686cb0cee 0x2b72084c00100ae 0x22042e28a0b08a6) (w 0x4244ba8ba50e12 0x1b2c4768bf30102 0x132c02b86770d9a 0xcc000852b0d0e)) (q (w 0x6e46d88dc080af 0x222a040ce630b8e 0x15c766852b0106 0x42600080330996) (w 0x34e408481051195 0x15c01984cb0a12 0x3543368102820b 0x22144048a0b105e)))))) (q (q (q (q (q (w 0xfbc56583631102 0xcc35a852b1196 0x15fc02b84cb1d9a 0x42600084cb1e92) (w 0x43ec54681ad1135 0x22142298a0b105e 0x5fc36a8bb91102 0x3b3429586870b4e)) (q (w 0x127a0c4c56b0996 0x282444090fb098e 0x10ec26788051012 0x1ad429586870312) (w 0x15c2658ecd0066 0x1764084886b020a 0x1c4c04041098002 0x1b2c31f82ab0b82))) (q (q (w 0x132c2ec856b0212 0x20608280330002 0x3b34019852b1115 0x132c10380570996) (w 0x1cca082c0570002 0x23748be88a112be 0x3b34019852b0d0e 0x20402b81098996)) (q (w 0x1a6c2794057820a 0x282466788dc8103 0x22840198ead100a 0xc13c82c6820b) (w 0x20c45782eb0336 0x107424081090afe 0x1344267850d009a 0x206c4d787d30f8e)))) (q (q (q (w 0x333c03c83ef1026 0x41446288d1213e 0x1a1c2658ecd1142 0x3b2c00086b50a56) (w 0x40a026c03300ae 0x35440988291012 0x2b2c1b18e391102 0x1ad429584cb0da6)) (q (w 0x1594396410589fe 0x4bc1b4878501aa 0x115c02a804f17a2 0x204c27b80fd09e6) (w 0x13fc29588290aa2 0x2c6c49d8bd080ab 0x15426888091102 0x14ac34388131052))) (q (q (w 0x110a02ac4ff0d6a 0x14cc286841d02fa 0x1f4c68c84cf1276 0x1a1c02a89af1376) (w 0x15627f86b50a56 0x3b2c2bf8093020a 0x232c026803300ae 0x247a06ac057121a)) (q (w 0x14ac5658d9f00aa 0x2efc08140558d6a 0x41627f84f3185a 0x1e2c5578be901ad) (w 0x1544687810501fa 0x30b427b850d0a22 0x1eb441784d119c6 0x21ec44288091416))))) (q (q (q (q (w 0x14ac34380551102 0x1d7202ac4ff0d6a 0x8bc0d284a30b36 0x21ec6908a0b0f72) (w 0x37542e888811106 0x23447fc88cf1b3e 0x35427f8055118a 0x1a1c765804d0126)) (q (w 0x15c01986b50a56 0x15617188b4809b 0x24e44b835d1169 0x29f4441822f0eb9) (w 0x242c22b8d9f1baa 0x12f4068814911ba 0x29c11988fb121a 0x3b2c35a852b0622))) (q (q (w 0x111c141803300ae 0x2fcc369804d0002 0x1cec44040a78996 0xc7435a8789005a) (w 0x2fcc0268001088e 0x15c05390510996 0x111c47d8057121a 0x2016c04d0002)) (q (w 0x4aa053c04d0df2 0xa8464387170266 0x1c9c1ef80130ada 0x22dc792890e81a3) (w 0x34406ac8dd121a 0xb447685df01a3 0x1a1c35a803300ae 0x13400080a710d6)))) (q (q (q (w 0x9dc6ea890a8003 0x23b4000890d11ba 0x1ad40198057005a 0x243483888fa8003) (w 0xb44768ecb0526 0x40198057009a 0x12742528e2a8003 0xce52f8348805b)) (q (w 0x35d2026cb41040a 0x5fc7478d330092 0x49c55486d480af 0x17fc8f881e0814f) (w 0xac16240fd9816 0x41649a80e28057 0x8145a08b75196d 0x3a44b241098d9e))) (q (q (w 0x13a427584930a7e 0x9bc62a412f99ae 0x5f627e8c4e8293 0x13ba0c4cdab0f6d) (w 0x245c024804b1ce2 0x16043a8829b0e6a 0xd7c339855f0aba 0x20e4628858701c2)) (q (w 0xf2c42e843b090e 0xbb434685170cc2 0x247c0e08a2d02e6 0x704516818904be) (w 0xd342484189923e 0x24a436287230dea 0x5cc17685170a3a 0x69612f81c1145a))))))) (q (q (q (q (q (q (w 0x6b67b38c510fc1 0x2cbc60384cd1321 0xbb434688390f6a 0xeb45d841b982e6) (w 0x21741fb8b290472 0x543f881b90fc2 0xfb40d680e106be 0x97c0b982ed0382)) (q (w 0x694495854d090a 0x247c0c481c1145a 0x1afc3c5876e802b 0x6966448d6e8313) (w 0x11b43c58569075d 0x304061803508de 0x1f2c3d685110a1a 0x2f820d6c88110f6))) (q (q (w 0x197a0dcce6d0642 0x1b2c12941cd83be 0x2ec42aa41e98ae6 0x3d4c2588dde840f) (w 0x4482106c6070c02 0x21ec3e089a90e02 0x4488420f9102 0x87e1478fe0842f)) (q (w 0xb7206fc0df040d 0x93414683430b66 0x442103c2890492 0x1b241a1834b06fe) (w 0xbdc08884168467 0x8e61e089b30806 0xd12124c3c30c85 0x13b46c88b930076)))) (q (q (q (w 0xee8cc80190896 0x94e01a884d0bdd 0xa2432b85b30695 0x5fc156865884e7) (w 0xa2e69f844b0b52 0x1c948f681190349 0x187a147c6c5079a 0x12b4580429b822a)) (q (w 0x15ec5c08b6902c2 0x120b0c63f0d96 0x2d040ff811501ce 0xaae29b84f08543) (w 0xad415883090315 0x3aba0c5c36f0506 0x1c9473386c50e4a 0x27b458642ad8d8a))) (q (q (w 0xac636287251a4e 0xbb650081fd162d 0x1ba417642f78dee 0xd1c77842ed9472) (w 0xbe617d828118da 0xa046368347236d 0xae017802a85f7 0xbe63782750fd1)) (q (w 0x197213ac57b1b49 0xd8414c43019a22 0xc8613786648613 0x23f44668919122e) (w 0x46bc01b866b0a32 0x141c2f0898c8647 0xd1c18d8d9a868f 0x15f44f043478e46))))) (q (q (q (q (w 0xd7e6e28d9106bb 0x1a341b0c7e91341 0x13f433588cb04de 0x24044ed88a686c7) (w 0xda41b1890a86d3 0x325c770835f09de 0x12541918ecb068e 0xcb4769839b0936)) (q (w 0x2c7446e834d1cb2 0x13e438e81851bd2 0x33a437891850dea 0x1b243918afd1caa) (w 0xc8e28b911100de 0xd1e4898c971c61 0x2f41b1c26f1aa1 0x22445638347205e))) (q (q (w 0x49c35d82b90dfa 0x2f676989130d2a 0x174440c8b45005d 0x3e3404d88ff063e) (w 0x2f41d483b90776 0x223c421888d1da6 0x49c35d82b90dfa 0x23ea017c9130d2a)) (q (w 0x29f43d1409b8752 0x11bc0a18e05045a 0x156c7e589810b0e 0x242c28786950d76) (w 0x38c205ec90f0cba 0x26c05e8a3312ea 0x20e44268ac7005e 0x1bf4447888d1122)))) (q (q (q (w 0x49c48986bb0d2a 0x1a9c1828a32805f 0x2b1c14840bd8b9e 0x3f8c8cc41439122) (w 0x242c2c384ed02ce 0x36c1828ed306be 0x3c487850f0286 0x94444788391226)) (q (w 0x224456381270cba 0x49c4898703045b 0xd7c6d08658868f 0xca21b4c0db060a) (w 0xd1c1cd83690286 0x2374144877f017a 0x319c0938b1d005e 0x1b2418e8ce90de2))) (q (q (w 0x244c28b911100de 0x49c1948912805f 0x13bc52f84d8868f 0x78c1ea843b0692) (w 0x17a4703868d13f2 0x3b4c767890b1196 0x1bc3648ed10a0e 0x2c7409382891226)) (q (w 0x10ec11643938dd6 0x381c34689f90736 0x3b4c767890b1196 0x2134487839301b6) (w 0x2c741a3888d0286 0x1aec888806f0d92 0xe4e09382891226 0x1a743468d9913f1)))))) (q (q (q (q (q (w 0x3b3c1af890b1196 0x244c00780db1afa 0x10ec24c435f860a 0x179c34689f908ca) (w 0x3b4c767890b1196 0x340c25d835f1da2 0x2b1c0d5890f0cb6 0x22344488143109a)) (q (w 0xa24489911100de 0xdfc72c837d024e 0xe4c1a386c90dee 0xff21afc9130d76) (w 0xc1423443939c76 0xa44485890d17e2 0x2244563865b0a92 0xa241c486bb0dfa))) (q (q (w 0x44441af83931d9e 0xc8c01789130a2e 0x1b24391803e805f 0x8b41cd8368807f) (w 0x1bc46338b1d0286 0x49c144806f0d92 0x10347ca80bd0efe 0xfc767866b1226)) (q (w 0xd2472480cc845b 0x2784379857d0436 0x2c5c29b82ab06fa 0xa24364840d045a) (w 0x3c3c4dc40cd807e 0x10cc21b8a951fb6 0x14d415589e10afa 0xa2436485170dda)))) (q (q (q (w 0x22343e985430a7a 0x19ac48980cd1f2a 0x13b210dc03f1d9e 0x10b4116c4e7168e) (w 0xc8e00484c513c2 0x243a019c0330685 0x1b2401981e30bd2 0xda6093866b0512)) (q (w 0xe7e8b389811acd 0xb5416f8305060e 0x49c0f1815b065e 0xda41a688950e8e) (w 0xa24037832306ba 0x2234426821b0d92 0x3b3c33589131f2a 0x3b4c0668729007e))) (q (q (w 0xd76394840c819b 0x143421e8beb1195 0x146404a8f7d0a22 0x202450587d30c1a) (w 0xca4447888d0a46 0x1aec5f98bf10d26 0x1bc18e84cb006e 0x244c0008911024e)) (q (w 0x2b1c0a084408757 0x97441c87d3109a 0x27e4447888d1122 0x2d0c34886ef169e) (w 0x23f448c89170ba2 0xdc48983ab122a 0x115c001414186ba 0x1aec28c8094875b))))) (q (q (q (q (w 0x15fc7678fa31212 0x244c35d806f0282 0x44844141806e 0xe6c27243af9222) (w 0x442c1c184fd1b8e 0xc141448e43035e 0x1c8c674803e8707 0x242c6c7890c8763)) (q (w 0x299416b81930736 0x165c48643b9860a 0x2df45f983b900e6 0xec448983050512) (w 0xef61d781590706 0x9a46be8013053d 0x3a540d382d316ce 0xa7e36482890146))) (q (q (w 0x4c2b68f170b45 0x142414f82d70772 0x1bc0d583050512 0xef434e891306ba) (w 0xe0c1d8814119d2 0x35f20a0c3af02b2 0x242214fc37d1a06 0x3241a4438387b2)) (q (w 0x30fa1dcc5790bea 0xb6402184350856 0x182c34f85d9198e 0x25c5f3809f0ada) (w 0x1bc0a082891efe 0x255c1a443bd8d92 0x17821e1c6c91006 0x17fa1e4c3bd0282)))) (q (q (q (w 0x45c312834512ae 0x1b246778e1317e2 0x3c3a1e5c0730d76 0xb4c2ff8cdd0c22) (w 0xf2c0438df51d3e 0xa240218431086a 0xf2e5f985730d92 0x1434022851701ed)) (q (w 0x130c25c8465086a 0x72022c01906fe 0x1f4c022894916ca 0x1c409d8ddd111a) (w 0xf544f491e71896 0xb5c2de85bf0736 0x150c35d83cb05b2 0x1c8c34f869d1226))) (q (q (w 0xd74364806f0512 0x50400884c90ae6 0x114c5058c5c808b 0x19046ee8cf9111e) (w 0xf5c16680271226 0x1c61cd83d507a6 0x39644ab89710bfd 0x2dac13142d98d92)) (q (w 0x33ac5f843d98d92 0xf6416c86250b7a 0x1c467889130d76 0x2fcc2b985090d52) (w 0x1b244ae804519d2 0xb62038c3c90512 0xa2416a83d90b7a 0x3e4a1eecce90ae6)))))))) (q (q (q (q (q (q (q (w 0xf2c16c826301de 0x9c48985430c82 0xf741ea83d307ae 0x1146748071060e) (w 0x25742b984c90022 0x1b240a082890792 0x1c65268ddc808b 0x2fcc2e2826388a6)) (q (w 0xf5c88c89130c82 0x15cc022839b07aa 0x22840398f8085b3 0x23ec31b8c8b19be) (w 0xdc484890b1196 0xd7403782892406 0x18fc0b543c997e6 0xf2448943cb8ae6))) (q (q (w 0x1141de82d90796 0xf262648c3685b3 0x2432103c3d3040d 0x244c48589091572) (w 0xf4e01b83d70797 0x26340218f531c25 0xc1c2fc85090d06 0xf4c16e8fe50466)) (q (w 0x50414482070376 0xf2416c8045077a 0x1dac48640438d92 0x1cc16e81931216) (w 0xe2435d8bf317e2 0xf4c1448a0f1226 0x10e1de82d90086 0x321a022c7230b11)))) (q (q (q (w 0xf5c52d80450536 0xa2472283ab0e46 0x2520a0c0430d92 0x3b3c37e890d1572) (w 0x14640a0803f1226 0x49c335806f006e 0x10e1d789090086 0x87a04aca9b1f99)) (q (w 0x2544818bef2176 0x22d42bf80430526 0x2dfc8174095836a 0x223444889bb158e) (w 0x42dc02641418652 0x2fbc4ae90d72332 0x10c1448141024e 0x81c32a404d8da6))) (q (q (w 0x278410683968283 0xa243678059070e 0x43e41a042078086 0x2864487423390be) (w 0x13216cc8cb0d12 0x1aec5f8404d8d9e 0x243c52e890a870f 0x27241cd8703111a)) (q (w 0x1b3c093838700e6 0x2f46fe84fd050a 0x8e439586a90efe 0x244c021828905fa) (w 0x50c1a343898da6 0x2544644143824e 0x15cc02689e111fe 0xa2434981430d9e))))) (q (q (q (q (w 0x1dfc06d80bd1226 0x10c1c486d30e56 0xa24367895c809b 0x232c32788b6812b) (w 0x220441c890f1216 0x466404a8e4d169a 0xbfc1818e2f036a 0x1360218389009a)) (q (w 0x1cc04ac4fd17e1 0xc0c4e6871f1b5e 0x179456889130d76 0x2f614480430bb2) (w 0x1cac81c851d05b1 0x337a16cc6d31226 0xb6217fc8811416 0x17642f28ad1017a))) (q (q (w 0x1360218289009a 0x2b1c45b91f311f5 0x244c348891b1122 0x432c486890f0da6) (w 0x2f6369804d0e56 0x1642b682071111 0x1343698043017a 0x81e01a850c817b)) (q (w 0x26ec3e9851d169a 0x1cc4ff90d885b3 0x26a466f8acb1f9e 0x20a44138a0b1376) (w 0x4b428185511056 0x1cac28e877f21ce 0x1aec02180bd207a 0x2f602686d31226)))) (q (q (q (w 0xd345a08f751d45 0x2e44050887b0db2 0xc7476787530d9e 0x1aec02182890572) (w 0x27341e083ed1226 0x3934026851d0606 0x832050c0bd0472 0x1642b689e1040a)) (q (w 0x16602182890d9e 0xd2c76483730009 0xe021a3c15b16aa 0xd1c4f0856f1eea) (w 0x38bc1e080430512 0x4da1a3c303139a 0x5c1328dbd0216 0x91419b82090376))) (q (q (w 0x1aec04a8b7c8217 0xdc40be40959226 0x384c1a08bf11eba 0x244c03986bb19de) (w 0x5f624589f2826f 0x118c22480630872 0x8409b85071f8e 0x1b4c08581bb004a)) (q (w 0xd1c33c86770782 0x38bc02c8127012a 0x28402689cd00e6 0x18e05e83030086) (w 0x3e8c446851d0429 0x1b4c48986bb18b6 0x28402c806302b6 0xc0c1e08e2f0472)))))) (q (q (q (q (q (w 0x12e2026c04d017a 0x185432b84c308f6 0x396c29e84610dd6 0x243648e5500b2) (w 0x56c0a981b50556 0x24440af8e770a86 0x16602680430512 0x22443b58ac72189)) (q (w 0x49c7d190c9218e 0x18e87a89130d76 0x240446880151179 0x542dc8f60802b) (w 0x145423286090c4a 0xb4c16680b90a22 0x1f4c5638b411a46 0x834446889112ae))) (q (q (w 0x16487a8063210a 0x57c0ad81a71d9e 0x1aec1448193036a 0xd74364806f1226) (w 0xda200ac04d1222 0xaac36486f7163a 0x16676980430512 0x1ae204ac0cd0085)) (q (w 0x2541a5839b1786 0x1d1c02c834d06fe 0x3e544468895109a 0x244c35d8289024e) (w 0x24441ae86c900de 0x42f410f4095809a 0x1bc04a857b1a46 0x25600a804d1222)))) (q (q (q (w 0xb72050d0851f29 0xa241bf83310222 0x15ec0c8821e817b 0x1bc37b80590c26) (w 0x10c14482ab0d92 0x87a02cc88d109a 0x11044fc40cd8af6 0x76c45d8409117e)) (q (w 0x10c2658095115e 0x21343e990f5027e 0x223441b8891158e 0x16485e80cd017a) (w 0x244c35d86910142 0x54026891100de 0x23243278902812b 0x33404a88ff116a))) (q (q (w 0x223402c8837217a 0x244c35d86910142 0x134488835d00de 0x7c44934059802a) (w 0x5c68f4095824e 0x2f606690bd0322 0x240448f80951179 0x244c18e80bd00b2)) (q (w 0x2444155835d00de 0x540218289009a 0x24441af804280b3 0xbc54a83c2812b) (w 0x1f4c04a8c37040a 0x28dc3bf888d0b9e 0xb541f480a11f6e 0x1641828ecf0a86))))) (q (q (q (q (w 0xaac36489130d76 0x10c144804d1222 0x28cc0a1402f802a 0xe4c8aa903700b3) (w 0x24441ae86c9005e 0x142a017c043009a 0x414414840958bb2 0x244c7d18891158e)) (q (w 0xc146de83e88143 0x28609380a0819b 0x81409a81410c35 0x25bc04a80cd0142) (w 0x2400a802f0ae2 0x244c35d80430512 0x134488835d0d92 0x244c35d80a0802b))) (q (q (w 0x15ac8cc8ad106ba 0x10c144801513c2 0xbe02689110d92 0x1ed437b851f11f5) (w 0x177c44781bf0bae 0xc140d58dbd16fa 0x1aec465802f1f46 0x34b41ae806f1226)) (q (w 0x1b244f0856f0ad6 0x10c00a919915a2 0xbe02689110512 0x7f411481f704d5) (w 0x2561be86c90c26 0x15f4216821b09cd 0xa244f091990143 0x225a066c6c90086)))) (q (q (q (w 0x459c53a88b51792 0x22543da87471196 0xd341cd8fcf111e 0x3d741468d1f210e) (w 0x13a40248b9300c2 0x3345c88095162e 0x6342f08a372062 0x1bc48986bb0512)) (q (w 0x10c8cc835d0d92 0x1344888015005e 0x24045e488a6812b 0x189442185b51196) (w 0x64c7e7913d111e 0x42341a6839b065e 0x1847ae8d1f210e 0xd7403784e909ce))) (q (q (w 0x6ac4f085572332 0x2e4418286ab0b9e 0x33602186c90512 0x14d43748d5714e1) (w 0x13a402e80cc8217 0x244c35d8b910216 0x1b2414489e12332 0x24447678015005e)) (q (w 0x25418286a9009a 0x27848cc80a10086 0x1b240218289002a 0x256017804d1222) (w 0x86c191837f1ff9 0xa244f0806f0afa 0xa7a050c6c90086 0x3361ae806f0356))))))) (q (q (q (q (q (q (w 0x1894239848f0971 0xe1c146802709da 0x1cc67780891eba 0x244c72c80cd19b6) (w 0x3c2a184fd2332 0x28e434e86a10a0e 0xa240508b9108c2 0x244400a802f0d92)) (q (w 0x2560218095009a 0x1bdc030859509d9 0x27848cc80951a3e 0x5401780a11722) (w 0x13448886c90512 0x136c7e740958086 0x2d9c1a4839b0172 0x145c3768b1703fa))) (q (q (w 0xa240508a39012a 0x1b2448986bb0086 0xbc00a804d1222 0x25676880da802b) (w 0x2868cc85071575 0x2541c9835d00b1 0x10c00a802f00de 0x294a00ac04d1222)) (q (w 0x1924643873d163e 0x283c02283b11472 0xf5c36680430e46 0x1f7c428839e805f) (w 0x393436b82d91106 0x1a7c1a690f90b4a 0x162426081e302aa 0x1cf416f830704e6)))) (q (q (q (w 0x45546e382611ca6 0xa2458f8577036a 0x244435a871907ae 0x13600a86cd024e) (w 0x56c5aa85b31939 0x46459f40598d9a 0x371c183808b1e62 0x541eb828900b2)) (q (w 0x39c4598004819b 0xb740d88b551be6 0xf5c144804d019a 0x33600a802f0d9a) (w 0x461438d8413190d 0x4bc27686a1085a 0x272416b830719ae 0x466401783d70e32))) (q (q (w 0x1b34021828913c2 0x2c6473140db802a 0x1b3464e8c63211e 0x33bc2168ea88217) (w 0x36c8cc810b1eea 0x10c14480cd13c2 0x33600a86cd07ae 0x355c0dd8b750981)) (q (w 0x404c66b84ed0122 0x27840508b8115a2 0xbc1eb87192332 0x1b3414480cd1722) (w 0x42206dc043002a 0x3b244e48109a16e 0x7fc1028fd301ce 0x33406d86271682))))) (q (q (q (q (w 0x1c643668289005e 0x2622017c01507ae 0x3365a0857b040a 0xa2413080591391) (w 0xe6202cc01507ae 0x3a400240db81ea 0x16406d89d91166 0xaac0b180cd009a)) (q (w 0xf5c38c80430512 0x13601780150d9a 0x9140dd895d0411 0x2764074811105ba) (w 0xf5c366828918b2 0x6ec4ae908e80b3 0x27240888c9d048a 0x16407a80db04c2))) (q (q (w 0x1c64366828902c6 0x4664017801507ae 0x9a02cc043009a 0x12dc14d837d05d2) (w 0x283c0228b171472 0xbc02680590e46 0xf5c36680430512 0x28e401f402f802a)) (q (w 0xbc88580430e46 0x13da01fc01507ae 0x1164408a0b0156 0x13f402281c90db1) (w 0x3d429f849309d6 0x1361a686b50a2e 0x147435a80450db1 0x13427484fd0392)))) (q (q (q (w 0x3dd47ae89d9069a 0x46648858b9102f6 0xb5c03980432152 0xf5c144802f060a) (w 0xfc48880150d9a 0x5c0739168807f 0xb5c01f908f0222 0xbc18281ab2152)) (q (w 0xa2400a86cd07ae 0x122c24484ec802b 0x1b3c2fe892f1a7e 0xfe7e98cc4805f) (w 0x24bc3018e3f1a7d 0xcbc67940438d9e 0xbc01f804303fa 0x281c5b18047022e))) (q (q (w 0x2e4400a8bcd159e 0x39a2017c6cf0506 0x22344dd89110d6a 0x244c59186ff0087) (w 0x28f4312803f07b6 0x4664691834d06f2 0xe6c00a802f0cfa 0x1bc48886b50d9e)) (q (w 0x348c01e8b62805f 0x2e44017836f1e7e 0x40d2017c6cf0506 0x244472690d90f66) (w 0xf6711839b00ba 0x23c28387db0141 0x113c4f94045a332 0x11c022808f0a0e)))))) (q (q (q (q (q (w 0x28d42ab8573007a 0x4664017895501c6 0x23741e38151078a 0x393482b403d802a) (w 0x181c12786250026 0x15e423b83390c12 0x1b3c00a88dd1722 0x5444888249005e)) (q (w 0xf601e83c71226 0x5401f83db1ea5 0x466451a8573007a 0x45c06d91ba809b) (w 0x174050804702c6 0x1664aa9199002a 0x14740ab8acb11f5 0x244c35d8eef041e))) (q (q (w 0xe6c367891100b2 0x466451a8573005e 0x180a02cc03d002a 0x1b3c1238fdb12ae) (w 0x347c1978602819b 0x45c74880611292 0x3cdc58b80cd004e 0xf400a81c300b2)) (q (w 0x1348cc8a3512aa 0x3363918a38809b 0x23ea06dc87f11f5 0x450c467410b95d6) (w 0x335421d810b11a2 0x1cc765808f0a0e 0x155c8cc88dd008e 0x232a085c9110d6a)))) (q (q (q (w 0x2374085804901b6 0x42e28e89110d6a 0x1341ed80cd1222 0xf4017839b002a) (w 0x28d42b980e312aa 0x1ed46bb404da332 0x2bc447804902ae 0x1aec7e784ed1dc2)) (q (w 0x1bb448984890142 0x237451c80cd1cb2 0x28d42b980e3002a 0x42a088c34d2332) (w 0x444488805907b6 0x15cc02685fd0692 0x544aa80e3146a 0x4664017839b0d9e))) (q (q (w 0x83c5a6404d807a 0x244435a850701fe 0x27cc02cc0151646 0x11d421484771dd2) (w 0x1348cc802f0736 0x1ad410390e88217 0x332477e8b4c8223 0x26ec3e981110a2e)) (q (w 0x2c8c02c86fd111a 0x189401f83db1226 0x244435a810b0c12 0xf4017839b002a) (w 0x1345c883390af2 0x141c09d40598d9e 0x38c2085c10d228e 0x5446e8d1f0656))))) (q (q (q (q (w 0x2f8a088c0cd1226 0x42c08885170dd2 0x1aec380888d0fa6 0x28e406689131646) (w 0x46641cd801500b2 0xce41968579007a 0xf6367804d1722 0x1361028d311ae5)) (q (w 0x421402cc2d91119 0x1ad400a89131646 0x5ec2e0410b9222 0x289c088d0d70026) (w 0x42dc0858ee90c8a 0x8142bd8009005e 0xf469189570d9e 0x3bf431290568217))) (q (q (w 0xdcc0b789130eb6 0x24440858249078e 0xbc00a88dd12ae 0x8142bd86cf179a) (w 0x25fa085c03d1a46 0x15416140098012 0x64c465826f1b66 0x223c3e08009017a)) (q (w 0x1aec32a8707032a 0x3ba45ba89131646 0x200c24486250492 0x32dc6a182751dce) (w 0x814691804d0216 0xbc01e8bcd0af6 0xe6c367801511ba 0x70c06681108013)))) (q (q (q (w 0x5401f87ff144e 0x297c00c899d0226 0x1b3c19d8b910af6 0x4212017c009067a) (w 0x119428a87d3111a 0x244c00480b91306 0xf1c59181511c46 0x435a01ec015005e)) (q (w 0x92401e86410026 0x644ce802f02a2 0x2e4419e857b14be 0xbe36780090676) (w 0x244c77e836321b1 0x23740a883c71e7e 0xe4198839b002a 0x155c5c8919915a2))) (q (q (w 0xcec01789e10ae6 0x13b201ec6cf0012 0x15623c8d050916 0x2f677e829d21b1) (w 0x38fc00e8225056a 0x244c77780550c06 0x2b4419888dd1dd2 0xfc48889e10ae6)) (q (w 0x466401c80c90226 0xcf419d8b91005e 0xf400a86cf0012 0x42e89e84ec80ab) (w 0x14fc2398e3f0c05 0xfc08580c900aa 0x2b4400a8113007a 0xcec5c8803913c2))))))))) (q (q (q (q (q (q (q (w 0x2419e802f2332 0x70c35740558d9e 0x15406689490a6a 0x2b4401e803f0216) (w 0xbc8cc80390192 0xcec19e81131722 0x2636780150012 0x15b45b3853f0215)) (q (w 0x747ea91990cfe 0x13b2017c0090d9e 0x28d44a388790a7e 0x3f548cc86cf005e) (w 0x304489e402f8012 0x3f548cc86cf09da 0x342c017403d8012 0xbe00486cf007a))) (q (q (w 0xfe24b848b0c05 0x32c2017c03d005e 0x397433f85790072 0x28043008d3f1cb2) (w 0x14fa01ecfd50d9e 0x342c01f803d1292 0xf601780090d9e 0x141c6c88b931905)) (q (w 0x2554304842909ce 0x4664367867f0506 0xf401780091faa 0x2e4401c834a807b) (w 0x3f54367802f007a 0x47ac100402f8012 0x3bf435a803d9196 0x137437b84fd1222)))) (q (q (q (w 0x17d42ab88dd0142 0x3b2c568833519e6 0x2e4401c802f03fa 0x27842b980152332) (w 0xfe36780091faa 0x1ad427e85070079 0x124c4888efd09d6 0x33cc765803f162e)) (q (w 0x32401c8335003a 0x2b445c881fd11ba 0x27842b985572332 0x5436780091faa) (w 0x114023403d805e 0x9bc028403fa332 0x32c43d090d9206a 0xfc0248b6300ba))) (q (q (w 0x2e4400a88dd0046 0x27842b9919915a2 0x3d400e8517069a 0x1ad4367803d068a) (w 0xbc0fe8b171222 0x1aa201fc0091faa 0x472022c4050816 0x1e8402280518a86)) (q (w 0x2d8c7ae84e11962 0xf41a291991722 0x3f540fe8b170d9e 0x80c01f80270012) (w 0x9bc2904055805e 0x17677e86b521b2 0x172088d01509ed 0x2446e83ed082e))))) (q (q (q (q (w 0x244c48880151d96 0x72417f86d880bb 0x1cf427e87211226 0x15402384eb00e6) (w 0x244424986b5007e 0x145c07a8b17003a 0x2b445c8802f03fa 0xd141a68fd52332)) (q (w 0xfe00486cf007a 0x5446e809b1335 0x147402e40559226 0x464390805500bb) (w 0x46645688073011e 0xfc050803d0aae 0x15cc00a84fd1722 0x247ea86cf13c2))) (q (q (w 0x13f402e40559222 0x1e461a405d9222 0x32c43d0805c811f 0x2b4402a804716c6) (w 0x2e4401e85572332 0x3f5436789e10ae6 0x2f3c64640478012 0x1a8435d81d71f72)) (q (w 0x2bc6818b571226 0x1bc5078a3902a2 0x2374765800f008e 0x155c8cc8ad10406) (w 0x544f085731fce 0x28401e8345005e 0x3f543678b91007e 0x47401340478012)))) (q (q (q (w 0x150c09e80558972 0x17f41018a0f02a2 0x139c6ab848f007a 0x13a47ae806115a2) (w 0xbc02384612332 0x15cc01f8b910142 0x1b3c0048fd513c2 0x1142a1805480bb)) (q (w 0x118402e8b750f42 0x13a46ab848f1eba 0xfc02384ab09ce 0x15cc2fe803d068a) (w 0x1b3c5c889e115a2 0x3f5401782032332 0x122c2ff403d8012 0xfe27389f3092e))) (q (q (w 0x11e0a8804590f2 0xf44aa815110f1 0x4c80f40558d9e 0x3bc08e802708ba) (w 0x17dc24b823b003a 0x150c0a8833f0406 0x11c28385390f42 0x1b3c01781fd12aa)) (q (w 0x13b400a803d0cfe 0x247ea919900aa 0x7481f802680bb 0x1742ff847508ee) (w 0xcfc101805509da 0x141c29c87a10a86 0xbc0fe8955008e 0x1b3c0048fd52332)))))) (q (q (q (q (q (w 0x15600a803d0cfe 0x8ec22e801310e9 0x47401384770bfe 0x138c6c8801901d6) (w 0x11c283853900aa 0x540a887a10a86 0x3f5410191990d9e 0x2554141867f0012)) (q (w 0x11e017803d067e 0x244c59180130179 0x2e8c11d872108ba 0x5446e891110f2) (w 0x247ea91990d9e 0xf44aa82830cfe 0x4e01785f7008e 0x139c7dc84fd1499))) (q (q (w 0x1aec229842708ba 0x150c4898b231e1e 0x4c50782ed0c22 0x247ea9199002a) (w 0x11c01e833312aa 0x2f4a009c02f0bee 0xbb405780558a0e 0x2400a8efd1472)) (q (w 0xf419989550506 0x2bcc7b7405d805e 0x3ee444788391416 0x1a7407e8e290cde) (w 0x3ac27484fd0d42 0x15429c800f023a 0x244c59185430d76 0x23745078a3905da)))) (q (q (q (w 0x3f548cc86cf002a 0xccc141867f0012 0x4c0138047067e 0x111400e843b0406) (w 0x129c02e81fd2342 0xf44aa802f0bee 0x1b3c25391a120a6 0x17dc01e89550cfe)) (q (w 0x1a746134061805e 0x296c27d901f0143 0x118c29c811d0a86 0xfc00e850701de) (w 0x46643678015092e 0x19fc0048fd503fa 0x4c013833f0506 0x184213802f0406))) (q (q (w 0x188a05ec03d12aa 0x150c52d84fb0142 0x3644370811d0032 0x139c28384630a72) (w 0x1b3c00a80bd09da 0x247ea81fd2332 0x11c19f82830cfe 0xbc1018013004e)) (q (w 0xf44aa8061084e 0x3ac29c811c8033 0x25242a184ed00aa 0x109c00c8a0f05da) (w 0x54009802700c2 0x3f5410191990d9e 0xccc4aa867f0012 0x4e017803d067e))))) (q (q (q (q (w 0x172a00cc6cf05ed 0x3b2c02ac8fb1b12 0x9a40f08b871196 0x237452d86a10d3a) (w 0x244435a800f002a 0x3bc07584ec80c3 0x640308543023a 0x9c4e785070a72)) (q (w 0x11dc605805d003a 0x24e44ac8475085e 0x5402380130bfe 0x80c0fe91990d9e) (w 0xa0c33f80091faa 0xf419f833312aa 0x342c3264013805e 0x10a479c4019802e))) (q (q (w 0x28d2017c67f12aa 0xf63678955151e 0x244c18b83191935 0x442ee8c52808f) (w 0x11e02386ab016e 0x20e44858af31219 0x1760678b4d1102 0x466c0468023008e)) (q (w 0x3bf44888579002a 0x11e3678b910506 0x17677e805d1221 0x474013864103e9) (w 0x174030c9130a86 0x2c5c077804700bb 0x13a4082843b0a2e 0x5c5c88283139e)))) (q (q (q (w 0x4c01e85791eae 0x2fc2023c6cf0012 0x13f4312808d811e 0x23e46e89130d76) (w 0x28600a8013008e 0x1a740f080551195 0x4c438e82690d42 0x3bf426f80f7021e)) (q (w 0x1ad425391a116ae 0x19144888ecb08c6 0x28406680cf1fa6 0xccc0238507001e) (w 0x5446e86071eae 0xf45c882830af2 0x5c36780090026 0x17ec68584ec808f))) (q (q (w 0xf436780470852 0x142023c0090026 0x12d423180270c7e 0x4c01e8b910476) (w 0xb1a028c6cf0012 0x17202acc9f21da 0x17ec028843b0892 0xd0437b85390406)) (q (w 0x3c4079806701d6 0xa0c2bc8015008e 0x24009803d1722 0x7f41a040478d9e) (w 0x2f4c028c6ed162e 0x10a4273405d9472 0x1b3c1a086071312 0x382c48840678af2))))))) (q (q (q (q (q (q (w 0x18944898efd11ba 0x23442e88d5e8143 0x18fc6d680db119e 0x114c28b8efd0142) (w 0x111411d84e712b2 0x19c0fe85fb003a 0x17448886b50d36 0x23740248d910a0e)) (q (w 0xa0c2bc8625002a 0x4c01e80471722 0x1763678bcd0012 0x13a427584450a7d) (w 0x47c55b86fc80cf 0x18fc4898b2300c2 0x3d5c11d84b508c6 0x14fc0b1895908ea))) (q (q (w 0x1894004851709be 0x14e45c882830026 0x1ad400a85790d9e 0x72030c4fd1222) (w 0x28e200ec445005e 0x141c030402f80a2 0x7427584ed005e 0x2e445e6804700ba)) (q (w 0x1b3c0048013007a 0x139c0788b46803b 0x1124311402f89da 0x34c44ab802f088a) (w 0x742f98341044e 0x2401e8b910506 0x38c200ec6cf0026 0x3f4c489862302a2)))) (q (q (q (w 0x5c00c80c70a0e 0x24367801511ba 0x66009801d067e 0x21ec3d6851d0a21) (w 0x244435a8b4d005f 0xa0c00e80b91dfa 0x111422480191292 0x2d1a00cc6cf1722)) (q (w 0x6427684e701ca 0x1b3c5c88283003a 0x252424b853e8033 0x2e4419f80191a16) (w 0x66004801d0d9e 0x144c01ecd370df9 0x3344898b230d76 0x189400a85170a7e))) (q (q (w 0xa0c05c822d0026 0x181c214847508ca 0x2e4419f85790032 0x278a023c01d0d9e) (w 0x181c21480471a16 0x2e442bc833f0032 0x6600e80090d9e 0x32c7e98015011d)) (q (w 0xe451a84dd0026 0x1b3c5e68019003a 0x1cac28387d8808f 0x1bc7cf818b1ca2) (w 0x146489801511ba 0x2a8202ece590a7d 0x17429a89111dfa 0x244c00a8ecb00a2))))) (q (q (q (q (w 0xd0c0238517069a 0x32c2b985f91fa6 0x38c51a80c90072 0x2f3400e801912aa) (w 0x4c31280090d9e 0x2d0407381088033 0x367c0c1401d83fe 0xa2c00a84ef00d2)) (q (w 0x8c682867d009a 0x282c5a080e7000a 0x14543d488851042 0x2e435a8d4308ca) (w 0x2400c919903fe 0x360c2e482008073 0x1a7422f836b0566 0x13f428384d70d42))) (q (q (w 0x14544108a0b0072 0x546a1828b08ca 0x13426286810cfa 0x39c00280230172) (w 0xddc48886b503fe 0x2400c91991682 0x24344c59166800b 0x220444388390e8e)) (q (w 0xacc36b8a3302ce 0x135c35082c906d6 0x1ad48cc86810a0e 0xbc36b40239222) (w 0x8c27780690592 0x31d424a872b0c7e 0xd340098015000a 0x7fc05c804d01ce)))) (q (q (q (w 0x1b3c10589110d6a 0x46645a08d3f040a 0x24ca002c0090032 0x1c744898b230086) (w 0x1b3c00a820b000a 0xa8410280130c4a 0x248cc8b41069a 0xf428a40058032)) (q (w 0x1ad4312802388ca 0x43cc842402f9226 0x350a01ccc751c9a 0x244c5918039005e) (w 0x1ad4002801d07be 0xa8400980151222 0x2d0407380b9069a 0x2400c919903fe))) (q (q (w 0x350c35d8022800b 0x3344a489131646 0x7fc07380b9000a 0x189400c91991682) (w 0x1600a80090026 0x1436784c91799 0x27a42e68e6e8013 0x244c35d88dd0d2a)) (q (w 0x32d42e2401384da 0x4c0108e6f0033 0x1aec00a88dd0d2a 0x3082009c26d1226) (w 0x23f449e8d8500fa 0x3e6c50886350776 0x1e2c44686fd0e02 0x145441087d31416)))))) (q (q (q (q (q (w 0x2e406380270456 0x39dc13680130682 0x18242328435085e 0x1bc01b86cf0ffe) (w 0x182c4a489570012 0x5446e86950e52 0x1439189130d76 0x237434a8e6e8027)) (q (w 0x1c200ec9130d76 0x642298bf30136 0x2ae4468402191ba 0x74137910f119a) (w 0x244c01b88dd0042 0x1c8c03780150043 0x1400982030e52 0xee2009c60b0012))) (q (q (w 0x82011c6cf0cfe 0x54009c013004a 0x1c8c305806f000a 0x255c4a480230e52) (w 0x17cc8e140258012 0x255c3678015004a 0x4682012c7290e46 0x2fcc306402f88a2)) (q (w 0x223c505802f08a6 0x237434a860b0dfa 0x17c431289130d76 0x14391802512aa) (w 0x1c8c3948013002a 0x182c0378005002a 0x244ab89490046 0x8fc75983408027)))) (q (q (q (w 0x445c5078020804b 0x10bc30482030672 0x182c03786cf0b9a 0x252407480250046) (w 0x140098ce902b2 0x255400a800912ae 0x92423b8608804b 0x2554367823d0672)) (q (w 0xce46738ee88073 0xe400e8a5b15fa 0x1bc3678015004a 0x56400489570046) (w 0x25240098ce9000a 0x1914774402584da 0x2fcc131802e8073 0xe6c2f889550c16))) (q (q (w 0x17cc1a080391226 0x4c67480e912ae 0x9600280251292 0x1c0444788090705) (w 0xe6c0e18e3d062e 0xbe48986bb1646 0x5401782490041 0x26bc3d381028043)) (q (w 0x37c44d087c51056 0xb8427f86471d06 0x23fc467891f1176 0x3b2c01b8915221e) (w 0x3e844a688ae805f 0x1074240898b0ba6 0xdc3c18c57106a 0x12043b240398ab2))))) (q (q (q (q (w 0x2a0c0b8858b083a 0x22bc861863309fe 0xe413788cd1192 0x20ac42e85110a1a) (w 0xe62ac87e11042 0x3e844578bdd1901 0x2bcc4c5826f04f2 0x156401c88390f16)) (q (w 0xe6765802f006e 0x13fc17088371341 0x1a8c45c88b50b0a 0x2f1c21e85d2807b) (w 0x268441b89af1bca 0x232445790c309fe 0x19c401b803d119a 0xa401c890b007b))) (q (q (w 0xe6c06985e3063a 0x243487a8ee90936 0x17cc01087a116e2 0x3a41ec8fdb0692) (w 0x182c309815901de 0x252401186cf004a 0x33a428b800912ae 0x2374002806f0026)) (q (w 0x39844d04029802a 0x22e445a84ff05c2 0x66c5c640438d46 0x22bc86184ff00fa) (w 0xf402188cd1192 0xc9a01ec6711216 0x144428680bf0902 0x1e0462b8821045e)))) (q (q (w 0xe42ac827b0f16 0xa420c803d005e 0x178c46e831d121a 0x126c1cd80d3006e) (w 0x2dc487a8ecb1dd2 0xd242f980210f42 0x941ec86cf1fb6 0x145c077801501d2)) (w 0x255c30989490046 0x564305806f0012 0x4e002801319d2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1024085),(1,3689691126251171102738),(2,15772328123),(3,107214867234971),(4,15772115107),(5,959373385405841557),(6,7281642570371838881210657738702889),(9,139104127639739),(10,1532087),(12,71939609680754869359984802),(14,76775276002671545321685042),(15,222656339492894),(21,93696104730989123407618067),(22,37783433390985884394446923),(25,75564800543957036473540764),(26,958539),(27,1736821),(29,340320420534975343904798408951672243241112),(31,5111786262079620891689513607905476),(32,3947941034184375779356),(34,5111786262079620891689513607905475),(41,115460902140264384138526838),(42,6288022392050970567255386074005542),(43,6896603642157903033629613727907925),(44,25703719034),(45,1585372632151982168),(47,1067482319739986101),(49,76775423657708720171057190),(51,76170296588543662971125908),(54,48382471282713),(55,16980074677),(56,69824894517310),(58,267919558468112002453007311688265211770068539757764631),(61,864791194214834235),(64,188022394503223),(65,140203102052521),(66,1144016572014461044),(68,873798943896756375),(69,89620802109591),(70,65592084599093263264841783),(72,140203504623791),(73,3894638637698113962994570505936936),(74,8523422699879124074665),(75,140754468823269),(76,579420018095510015956327317563),(78,1261043633482833940),(79,1139539913710649522),(83,38882454480002282918663824649141059622),(84,8449473576404574814344),(85,1884279),(87,77682818989662004187431029),(103,1148547663124029642),(104,42373807886887908711878461364213022779),(106,70730646769477212460449851),(107,1270046982769172501),(108,126454038716440),(110,140203303379097),(111,871536386423223154727331282965),(118,792339660444930361864583913525),(125,9408915964911372656793),(127,12080619637),(129,7140255034235307738596733495189557),(131,77380661353286230221521079),(133,5071191731404422055563770478280852),(136,36876591452319024033447958),(144,292766414929125401),(145,14056914438956339920955),(147,1917039),(148,8707908164913420845219),(149,77380070868302693309612185),(156,8634103147278749728890),(164,93696104703966975753576470),(166,77078245430942385655374010),(168,139103993241793),(171,7084369478402897338420),(172,121510263480489),(174,42041906543572879505268166289869963381),(176,1148547113099608227),(180,77380661434353223074324663),(181,9408979019155050914018),(190,76170481069496849223213252),(193,1540356429101334628),(194,140754602934383),(196,2393611567662392969144584349638706),(199,636371004071352799089283842184),(202,129757876101316),(203,108203214782563847118331939),(204,314473644503633332973248831529),(206,9408979013654875119784),(208,1035920276963319847),(210,77380661420819881519407262),(212,127558852354211),(214,7727900152028131760538467650953266),(220,11806208973588236820505),(222,10200997911),(226,5192928245133132609799026356166697),(227,140753059111065),(228,16913301621),(230,5192928284428645689101614486864054),(231,633895727164406250445278077088),(232,9335101946125364928664),(237,1026919682362220584),(238,140754602672239),(239,77380661420827578235044022),(243,68623870028556839621334965430148890642),(244,1153061708111872231),(245,3800322046149255421993),(246,1826991),(249,229256563482677),(250,138553902006399),(252,50581897404441),(253,125908377051289),(256,1540357528612962392),(264,1612345298225913903),(265,77078356106904328266588341),(267,2064469),(270,71939646596757716448125064),(272,13614192581187109355579),(273,139100972507239),(279,1914094719731540015),(280,139642339319867),(281,41875489377714889277864888858234339482),(282,11806208974138999431207),(283,32341643664036842998800407),(286,1139516821349032104),(287,100067035119783),(288,77380587377133459514654880),(289,188031924879512),(293,345768427872632782156547433894475294195882),(297,126035018227360713317040170),(298,77380661353286228275290280),(300,864791195288797241),(301,1657385142991560745),(304,104465887043750),(307,5111746645579663416925184821362772),(322,619039843521447547234048868504),(323,77682892826207030642688150),(327,77078356057342739045867686),(328,1657430227263799400),(330,574474002143972770442814759048),(337,8412580088805770371189),(340,1135032461698179112),(342,1148557008570065089),(344,1148557008704356545),(357,9298185953174552494197),(359,138004212932777),(360,77380587633866129219944636),(364,27985420410),(377,140203236221103),(378,58035080926042200082284603),(380,9335083937774169399449),(381,76472085190970317695426713),(384,911157118211353374516385660956),(388,762606125446892033885715275796),(389,188029844054104),(391,77682818958153849293316249),(399,1026926280237293632),(400,20273079967613141864494776289038098485),(403,32039412254177979615526942),(404,25636626542),(425,579425458261482080967080673321),(427,2892097),(428,105565331325053),(429,5152358506811318336496582952034454),(432,166077403523370356972868255925599606333490),(435,36876591411788274305744937),(437,99517145047188),(438,4665481626611654494922750465073301),(445,68915856105527763876479064),(455,5192923331761203860032088981323956),(456,309521886338902319563817844761),(464,8523422683386248241288),(470,31133529546204052132741138),(471,2064596),(474,9371756729744275439675),(475,15302484165),(485,1144040764491858036),(487,38386789370037538998624275),(497,1144019871287689398),(498,193528878268448),(500,828762947891519640),(501,9335110963770651222184),(503,58035154767076532647796800),(506,11806208975238511108125),(508,6490564214786651974640307351568412),(515,309521885785378385868605554729),(516,13134604254669602988077),(519,2877989338365145849879),(544,61151830895069501846813119515803877410),(547,140200686084277),(550,139650863120536),(563,2048768504766133258877871556116507),(565,139102516682905),(575,138551351492760),(577,193519952699461),(591,8633895965198249590849),(592,38388006990243397802205209),(596,15495760461860801429574),(597,8117540287062723698850),(606,193520221225039),(612,14228807843),(634,209462871244822),(636,1153061707843354811),(637,140203505017001),(640,9335007364485741740097),(647,572021481489129534),(660,948298946684053610696542953525),(662,1531272257522278429),(663,4612181471566171217973),(664,4686004455216343588905),(668,1126024163871621271),(669,8539208914970017890589487953256517),(673,2080991),(675,631420452950751891107704324258),(681,71939646596768712168497321),(691,11437553315291949621270),(710,108203214782563847118823494),(711,70428378623756191166537896),(712,77682892790171088945864873),(715,69825901297686),(720,15302295669),(725,1058473471217803428),(731,59485346408086460724133205545735929874),(732,30575956024762526722328565548457975909),(733,75566460949101296263512231),(749,1040457421292904614),(754,1044962121438879927),(758,619039843558341050225277698216),(770,569510453373561912382741987430),(774,188025011896390),(779,58035080853985706092535867),(780,139103791751349),(782,310372747068467390952825149006305519484992),(784,581901944684940443942466732190),(788,15975173134245991538713),(789,500955798692416787676060131130874993844258),(792,13578415991794927706191),(795,103670075027422262244081749),(797,1035923583082487973),(798,70126220825224439517225110),(807,1603340297994412073),(808,9445872502353325154473),(809,1144045712696787135),(815,9408979025752254890190),(818,20273079967613141864494776289038098482),(821,1917051),(826,15938536383718563266610),(837,69288058031466275426581993410924003349),(839,302093036513287634981631705113),(854,11437553315291949621273),(857,4612167960216727887913),(864,1144028117692047546),(872,591792769544069535412492648536),(878,20273120547288536370527403146062741545),(880,105563922038933),(881,2854842515468085665397157175324883564000346280),(882,1157564205341278263),(883,13020602547),(919,7084360455806452932667),(920,216058464321554),(922,218257487577106),(923,15385116046008651669554),(924,222655534088210),(926,14966964375),(928,4612140914429103874089),(929,3481957),(930,792351145461658711015782809702),(931,3547457),(935,3947941027037617307676),(936,217708402933788),(938,222656205258780),(939,15495544262687186960406),(942,217708537167902),(943,569510453226042011784687075380),(948,2804202369217804386331),(950,12415664182),(953,11806208975238712434729),(955,3547417),(958,959366788336124057),(959,140751784042649),(960,15643388478539210440754),(963,130857387729094),(964,208921437380730),(965,15532708014096953131058),(966,15790962431128886853682),(967,139103590588597),(970,3252519),(971,56826890396704750543277495733033615378),(972,140204712665275),(980,3514715),(982,3383643),(983,7969952822024561991833),(984,2474746156023767941341239402995753),(986,3449141),(989,3547445),(990,572020930927616055),(992,3449143),(993,127557644517529),(995,3547447),(998,3416379),(1001,3416411),(1002,9445872513899808063692),(1004,140751985352857),(1006,1153061709118292126),(1011,1720444884563271739),(1012,15385134061507276718130),(1019,75566534713559592830648482),(1022,38387748726837308958367797),(1027,46733606690845),(1028,3449173),(1029,70730572982507517779066984),(1030,1040457422299635881),(1031,4650170900444703278973109591625411916160270354),(1038,31133566367625808347283497),(1039,1153060608600146101),(1041,22951682073),(1042,292173496603584993958035849254),(1046,3023201),(1047,3514721),(1048,38387748726843908242759733),(1052,3449189),(1053,93091568025199964062130212),(1057,3449191),(1058,3481959),(1062,3416427),(1064,3481963),(1072,11806208974138462511129),(1074,4686004455216343588889),(1078,68915560935102388437794964),(1079,4685869343928719056921),(1081,572020931531956274),(1093,864791194214563928),(1102,4501528028172660531250),(1110,3772944180076203940478927766036504),(1121,13208400242012121243686),(1123,31905244872720457736527122280273903666),(1131,37783433282878050847334441),(1135,4665429634036735767131080534966334),(1137,1044962121438879913),(1141,4058747622507420246057),(1155,1135023667216302232),(1170,2474746160557239764895549119455270),(1174,4686022498753656176702),(1176,11806781000569364742204),(1184,4612235513111626817577),(1186,1153048513569521857),(1188,139104127639708),(1192,13208400240362920927270),(1194,13020651699),(1198,1126029114962755762),(1200,36876517584272436398317593),(1201,11437553318590417354777),(1203,12544457070244822450261),(1204,427446162912244386470158854985494244532263),(1206,3800380596242677555223),(1210,140752991887513),(1211,1711436586065338421),(1214,13355992209000575574090),(1216,13355992209000575574058),(1219,11990861072357764194370),(1222,140204712984792),(1225,100617462005910),(1227,188023401283663),(1229,69824894451734),(1232,1029997245772269737249755029554),(1234,139103791751351),(1235,3434452248608184778661538516841426310284902418),(1236,3383679),(1239,3416405),(1240,139102718009528),(1245,3416445),(1247,38387748618745421350051899),(1251,14020088509750529499195),(1252,104465887043734),(1256,8539149485384212424323263120162850),(1258,9445872513899740963004),(1259,15638241382),(1262,75566387153117803982659771),(1263,140751985451189),(1264,1126024165952209058),(1266,140751985369269),(1269,3137889),(1271,210015244730430),(1275,856691382817524615842103656482),(1284,3383639),(1285,3449175),(1287,140204713033918),(1288,1720444884831707191),(1290,5213205735924504865740070982402244),(1291,3894683212606545711337515946770524),(1294,140753059094681),(1300,1148557008100139191),(1301,108205059456970668183699511),(1302,126455112343653),(1305,15302197353),(1307,127557644509337),(1311,70126220802705891154796680),(1312,3947941025937434574866),(1313,1558304301116776491),(1314,11806208973589176557600),(1316,93696104744503220824875030),(1319,140751784124569),(1322,103366375415972),(1323,93696104744501571624558614),(1328,208915598884980),(1329,140753059094697),(1332,77380587633784203992539161),(1334,1657385142991724585),(1335,188022394380313),(1339,36876591452319024033611826),(1340,71335294344899594626162860),(1341,1031441424804290713),(1342,218257487749171),(1343,8449568153646822359188),(1344,3137847),(1345,7464719046296732660641459125714985),(1346,38387896071083227223572518),(1349,193520221036569),(1353,61150978811081677047066368205723729968),(1355,93091568047718511887687716),(1356,35667591805199002915881010),(1361,1040448624193347737),(1363,1139536614102032565),(1370,2474746160557239886508683923177492),(1372,572020931263504469),(1376,14093884494345342033979),(1379,3481969),(1380,1153061709319880926),(1388,15237506059673549897787),(1391,4058752127208102871078),(1392,4058752127208774107206),(1394,9224412494276874133685),(1395,38387748699820661211217982),(1398,140202229637304),(1401,1603345245931348036),(1403,1711437685778710620),(1404,210015244755054),(1405,1396149973036736537),(1409,128658296316003),(1411,102266796671027),(1413,1153060608600088757),(1416,1531287651155091524),(1417,633901773896640328971605983412),(1418,12988048123841177313312),(1419,139103053717676),(1424,15436079223),(1425,17047142519),(1427,11585127268431583174682),(1428,1657385142790397993),(1434,8449568153646956716201),(1435,7261870194180952373619687216832553),(1437,1711437685778710588),(1438,140752857792681),(1442,13208364209916567019555),(1446,25502392436),(1452,139104060186811),(1453,1035953272848670804),(1455,9445881521098928734398),(1464,633902378470226107574183706792),(1467,11806208975238712434713),(1469,1040432131384565912),(1472,1148547113099608242),(1473,210015244214327),(1474,626466575439337518188859728020),(1475,1071984270166769859),(1476,619039843521447562077590167720),(1480,1126029113754673330),(1482,1040448624126238873),(1483,93696104730990772742447142),(1485,945856920660845053127605305462),(1487,115460902140264387829555322),(1490,14020579440595034865756),(1493,77380661420842974015078583),(1494,9335110974218427859112),(1496,364816861537484828),(1500,70126220951332925597876386),(1502,193519952699424),(1504,23220150301),(1506,3137857),(1508,38387896071086526094024729),(1511,115759148765143262889959477),(1515,1153060607123529834),(1516,69520245219352135603650710),(1517,140751716941976),(1519,948298946683981548703988490290),(1520,1441187618913329177),(1522,126035202699308347970510901),(1528,572024230268043286),(1529,1736793),(1530,9445872513899808063691),(1533,140752857768105),(1534,56830784891726897396237474822609100822),(1536,70126147164355531113824418),(1540,202317522337869),(1542,756688303973269527),(1543,11806208973589243666463),(1545,38219199552121186337030554409224331320),(1546,126035018231867608928903218),(1548,227807566732758231721431154708),(1549,1144019870952112191),(1553,1153060609606778941),(1554,20273120547286420528810988784975274025),(1556,1053967669210669108),(1564,15385404277484918947899),(1566,8560329707621316886567),(1568,105565599555647),(1569,140203303379127),(1570,4612208471722250657818),(1572,188026622754904),(1574,563017031415988298),(1579,302093037177424473629817077810),(1581,16912908405),(1583,1342104577746755623),(1588,11474424317880851775538),(1589,1126026914664194211),(1591,3800349060048760324114),(1592,623987069653349679364358611097),(1593,959370086871089305),(1596,70126147164355531113824423),(1598,215511728971806),(1599,75566534654995205287329941),(1603,16040845470),(1605,414377899324776473),(1607,959372285894140040),(1608,11437260579666835947545),(1609,4685765759488022167590),(1610,11806208974139200823337),(1611,140751783927961),(1615,93696436785893249061896230),(1616,1062978720179380399),(1618,9335110974768318029992),(1619,500952138650474169410240706564168744157212),(1621,36876517624813079113383977),(1627,9224435015573143109795),(1628,4686022469614584635414),(1629,127008090030249),(1631,1396151622304178207),(1633,9408879935013969739963),(1635,619041354937053067384743846050),(1640,7859263334439393239193),(1641,7084360440963784286267),(1645,69520023853916902279889046),(1650,140203303379128),(1652,1153060608600146107),(1654,4316871413709347971098),(1656,1153061708111863998),(1661,591805464076872770557117251720),(1662,5071184301648123405571903937028244),(1663,1130506872912519316),(1667,210015244697710),(1670,76170960756909156876255428),(1672,2878034384807786692636),(1673,569510453373624978173438951476),(1674,767592343199653063989620260905),(1677,1585315453050822685),(1678,5071184297113470855272393300320418),(1679,1139539913106489500),(1680,68727664967754),(1682,140203236270249),(1684,571989592027619350),(1686,9445872513899338309819),(1692,127008090005673),(1693,8744675526429528965284),(1694,1044961019980849315),(1698,55315034644333737875931239),(1699,8486326532155280474271),(1702,125908578476201),(1703,619027450555939877247706792103),(1704,572020930927640626),(1705,126456723071040),(1706,140752992379033),(1708,37783433336941040001318980),(1709,4685995468910628421682),(1711,20771662180299868196784403212772540486),(1713,75566313352632909486923959),(1718,140752992379064),(1720,1657385142991724589),(1724,1044962122311393471),(1725,1144052858314293432),(1734,9371756729744879419451),(1735,572013784303386662),(1737,139654890045668),(1739,93696104703966975753502742),(1742,65592047962335586729246868),(1743,25502392421),(1745,15385107025613982179396),(1750,140202028310681),(1751,127008962707640),(1753,93696437024588977114882086),(1755,127557644394649),(1757,127558852698278),(1758,125908376952985),(1759,11806479192865622122537),(1771,9445881522749269983391),(1772,619041354937035044741709250732),(1773,93696437024585678647124006),(1775,131405465313438),(1776,68458913339819164120602415364221739106),(1777,14094177263506634489915),(1784,2474741204868073799700546520014898),(1787,623991300118846993629502046260),(1788,37783433399999681121714226),(1789,23623016528),(1790,140752991985833),(1791,4746653363752714963177260807135316),(1792,38388006990271437563502651),(1793,4686036009554618622011),(1794,314473646569938915446151954482),(1796,1139527815861174425),(1798,11806479192865823457325),(1799,9371999958213174616116),(1804,860289794953273506),(1805,619041959436878867652291281068),(1806,1126029113687449763),(1808,1523835),(1816,105563317854263),(1819,6198678034646481461301),(1825,127008090022057),(1836,139101912670395),(1838,112163139592379),(1840,8458022327384484437642323316613148),(1842,9445872513896586518699),(1845,302093036697795597120659955753),(1846,1441187619047546905),(1855,9445768919010059288729),(1859,569521333927380453119035916406),(1861,77682080921732974277501078),(1868,1040432131384615062),(1875,1148557008368713906),(1877,140201558532279),(1882,1071983720276500646),(1893,15436529783),(1894,14228324441),(1895,17047535735),(1896,127007888580761),(1897,128658297356387),(1902,1053968770869780564),(1904,864791196094103609),(1908,140201558532283),(1910,1026926279431847985),(1911,139653413257335),(1913,1135019818925662394),(1916,139103590424745),(1917,13826056389),(1921,828762948898160788),(1924,94905178138070439944429594),(1928,619041354937035041443644129442),(1929,41543162098845817585492202763215798434),(1932,139102718009527),(1934,1148557008905748670),(1952,129359564235799594768228405),(1953,14094348405790032707643),(1957,77380661420842974015127738),(1970,864793395117137981),(1973,4746653350453054937645873344430104),(1977,8486367067297953923135),(1982,102762974726246480193552407),(1998,115461049714214774791684214),(2001,1720503715952058490),(2002,990909030104211609),(2003,93700237387201062685180022),(2009,3136216739298148761629),(2016,1612349146718330947),(2023,1720501510016548926),(2025,140203773485214),(2027,633901773896626827518304231602),(2028,841856053016797495743725871155),(2030,1126025815152566435),(2036,3726625146794364149781),(2041,42540427933788688937144552583939440820),(2042,7969853728537095381128),(2044,1035953270701187124),(2045,11806780998369401077819),(2048,1053947876122378273),(2055,9371999958215322099796),(2057,619041052521121706996013637800),(2060,5152351080682461322716897906999454),(2063,1135037413527888044),(2067,2474746160557239886508683923324978),(2069,96720264359761982035288117),(2070,77380587534774289812488357),(2075,127007754477737),(2076,140753059111093),(2081,38387896071086526026915865),(2082,75566571647587285131018405),(2086,140751784050841),(2088,15436415081),(2095,59489443474633438990111421988497457199),(2097,1585317652275404831),(2099,111233129390158788189265986),(2105,396352505296379929),(2112,1062975421308903593),(2121,15533180894256984653874),(2129,138554371817629),(2130,14094366441079263117374),(2140,72241877939066984071413896),(2145,810740296265965623),(2149,140752857784489),(2152,767591740213023276102954287163),(2154,959367338091946137),(2158,125908578279577),(2161,115461049885321323726422078),(2170,126459139391593),(2172,9298226494917047722164),(2178,1044962122311262374),(2182,76775423666717570975252678),(2183,1026920782679015475),(2184,139102986444987),(2185,25637503103),(2186,139103724642473),(2196,1044962122311393487),(2200,9408884439714182586563),(2217,1126026914529992867),(2225,855784546662342809),(2226,137453047791715),(2232,129208119845033),(2234,1071983720276615337),(2248,208915598377013),(2252,14295916706),(2255,873797844385079445),(2259,1058472918307455145),(2260,140752992010409),(2262,16913170525),(2266,93091014622876103306788884),(2285,125908578394281),(2305,1736797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1825502 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156434c81c50f61 0x265c6888a928043 0x1f7c409885b197e 0x3ecc60c868b0f7e) (w 0x8e13782e109fe 0x9bc011881d1169 0x340cb402591ba 0x77456f845918de)) (q (w 0x13c1cd83a7074a 0x13fc0cd8c19104a 0x23fc45d8eed05c2 0x23741378699004a) (w 0x16b404b90f5003a 0x72006c8dd04de 0x8445c401d8b5a 0x25c00688fd122a))) (q (q (w 0x2374137801d0e46 0x1bcc3ea834d08fa 0x2374137801d0e46 0x8647588ae801b) (w 0x1b3c00a800d1195 0x140098b5900de 0x9603788ca801b 0x1dec06b83090189)) (q (w 0xc408084250e6a 0x1ed43e985110a1a 0x2a14447888d0296 0xb845088cb90ffa) (w 0x203a014c6bb04de 0x107c0ca88ff0c6e 0x1fa4588852d0876 0xbe27f86bb135e)))) (q (q (q (w 0x1bf422986250031 0xbc409888d0c1a 0x13fc1e785731942 0xdc18e88fd1202) (w 0x340098b590012 0x2c8c46e802504de 0x1448986bb002a 0xc744898b230052)) (q (w 0x1401b801511ba 0x2fd40674009804a 0x340048723121a 0x2600980050d9e) (w 0x23ec006c0291195 0xdc00a88dd063a 0x33a439189131646 0x1bc00a800902b2))) (q (q (w 0x26002801316b2 0x1e5a00cc51911f9 0x740a2823517e6 0x2a5c17087fd1b66) (w 0xdc28c88cd04de 0x1fc44a87470f6a 0x282c3e08bfd00fa 0x1aec00c8a11111e)) (q (w 0x70446e869b1226 0x97c28c88b8803b 0x1d1c00e90c307e6 0x641d48a11112a) (w 0xd3439189130d76 0x2428b86f719d2 0x14367801511ba 0xebc0098b5900de))))) (q (q (q (q (w 0xc6c6b64005800a 0x146400640099aaa 0x1a540378037063a 0x244400a88dd1226) (w 0x3647d89090002 0x1ca41ba894505a1 0x24443648005001a 0x4e2006c9090002)) (q (w 0x1bc33580150012 0x24443918799000a 0x4e00689090002 0x409c3a18fe90b0d) (w 0x9bc2ad8c190f02 0x7e424f8899114a 0xa5a014c5190d36 0x19d481387bb0b06))) (q (q (w 0x2264452826f0ab6 0x1a6c0fc849f0052 0x237428c83ef0a32 0xdc002866b002a) (w 0xd34000891100de 0x46a44ba86f505be 0x2fcc00981590ca2 0x1b2400687990e46)) (q (w 0x3648480011222 0xefa009c0150899 0x1cc43eb804b013a 0x3e40d187930f2a) (w 0x365c64384190296 0x5ac4aa82c50292 0x155c8b287770f8e 0x1e441181111036)))) (q (q (q (w 0x19ac18e869b1142 0x1436481c10b5a 0x9bc37d85dd11c6 0x34768801511ba) (w 0x13f400984f91196 0x177469686a502ba 0x1b2476880151dc2 0x156c4544013801a)) (q (w 0xa60c188230f16 0x55c1378a0b015e 0x2c8c33586fd111e 0x1c8c4898005024e) (w 0x2852017c01511ba 0x238c77d8cfb0d42 0x3ad42ed9105001e 0x1540c9802f0ad6))) (q (q (w 0x223c3e0815704de 0x1c8c4898b230dfa 0x19ac46e81270026 0x5477085dd000a) (w 0xea009c00d1da2 0x3434774849721f2 0x330c4ee9131032a 0x3b44002872b0d9a)) (q (w 0x15ac00985dd001a 0x342ee81a911c6 0x9bc5058028805f 0x2d3444088cb0d36) (w 0x5446e891101fe 0x3b4400980050cd6 0xbe0178029801a 0x1540c9830b0bb5)))))) (q (q (q (q (q (w 0x1f04505815704de 0x1a6c7708f9d111e 0x65408a82328073 0x27746bc91290a8a) (w 0x1436682f309f2 0x244a01dc56b001a 0x5446e803b0072 0x6a476880050cd6)) (q (w 0xbc35284fd11c6 0xa4009800d0bba 0x5404688dc8027 0x49c27e80050cd6) (w 0x32ec014c913000a 0x3400983151a4a 0xbe02c86fc8027 0x19ac00a88dd0d2a))) (q (q (w 0x4c0378911024e 0x20a402d4039800a 0x111c16c851d0077 0x244427e80391226) (w 0x3b44009806f1a72 0x4e00680050cd6 0x244401cc01506b1 0x54006877d00de)) (q (w 0x49c017403d8026 0x111c48980438d2a 0x1433588dd007a 0xf60378911002a) (w 0x4c33580150271 0x1caa023c03d000a 0xca025c24b1cb2 0x12c39190a321f2)))) (q (q (q (w 0x46640948681000a 0x112c00a823f098a 0x36ec63c84d50d4a 0xf400985ed0ad6) (w 0xce02385d9001a 0xcc72e83ff1a9d 0x112c26a86a50d56 0x46646dd81b318f2)) (q (w 0xf400980150bda 0x11c2ec800d0ad6 0x1b240218910801b 0x19ac00686cd1226) (w 0x3600a88dd000a 0x232c1378cab121d 0x2f3c8714013806e 0x3b4c47d83a91196))) (q (q (w 0x343358913006e 0x564888800500de 0x237434c80011222 0x3bbc0174033802a) (w 0x3433580151226 0xbe00281271222 0x1aac006831120a1 0x282c100403d8b9e)) (q (w 0xf427e800d002a 0x223c465828318e6 0xd34002866b12ee 0xf644689bb1676) (w 0x11bc6a88a7d0ea1 0x246476e8ae70a4a 0x3841b2803d201e 0x3b2c0028af71676))))) (q (q (q (q (w 0x23741d486fb001a 0x22344dd8001002a 0x24840fd88a8807b 0x143c31c890c8087) (w 0xea400680050086 0x10e01b801511ba 0x1bec7078ae711a5 0x11c4b18042808f)) (q (w 0xf43338669006a 0x22343e089bb12ee 0x3b2c002866b111e 0x5446e83a9001a) (w 0x3b2c00290a4807b 0x49a021c00d002a 0x36f44574047800a 0x344688b3702ae))) (q (q (w 0x5446e83a907da 0x38c2025c8430f82 0xf4447804b03f6 0x19ac4dd8977008e) (w 0xea4021888d000a 0x242c1f6801511ba 0xd9413d8a408097 0x35445a28ae70a4e)) (q (w 0x245c76e8af71676 0x11c02580371232 0x347658005007a 0x26ec44788430002) (w 0x23741d48043111a 0x143c39b403d802a 0x941378127121e 0x3b2c1d48fcf111a)))) (q (q (q (w 0x19ac01e8911001a 0xf600a88dd000a 0xf4021c00d1219 0x11e13788ca807b) (w 0x13fc137856106c1 0x19ac46e88af117e 0x3400a8ecb000a 0x4c000891100de)) (q (w 0x19ac46e86512186 0x197c24d8723006e 0x3478e839b0d9a 0x24440378015000a) (w 0xb846f840138002 0x4c76988cf221e 0x24440378f1d0736 0xdc48689090002))) (q (q (w 0x14335801511ba 0x4e01e8913001a 0x1b343918d2d1215 0xd4c359890e8097) (w 0x242c006800503f6 0x244c009804b1222 0x175400a88dd007a 0x244445b803904be)) (q (w 0x244c1f680130096 0xfb41ac4039807a 0x242c00a80391b7a 0x244c009804b1222) (w 0x4e006890d007a 0x1bc45781db0641 0x22fc265857f0cd6 0x10c00a88dd11d6))))))) (q (q (q (q (q (q (w 0x18aa01cc0050026 0x356413c88510f5a 0x1994441887b10b6 0xaa46cf82d90a3a) (w 0x23ac45f80391222 0x15fc00a866b11ba 0x1400680131606 0x1409380430996)) (q (w 0xe60068013145a 0x168448783211195 0x132c335801511ba 0x15fc00281270086) (w 0x234a01ec06f0026 0x2d141378d710882 0x2b1c42887ad15e6 0x21ec41c88430f16))) (q (q (w 0x17445a688811106 0x3344638404b8d0a 0x28241218507009b 0x1a1402582831bc2) (w 0x19ac46e803d1222 0x3458180151d96 0xe42e881270996 0xe60098043000a)) (q (w 0x282c03782c117f9 0x223c48880630f82 0x37fc3808d510002 0x19ac46e89130752) (w 0x15fc1f680151d96 0x1400680131606 0x8201ec039006e 0x3964486847d0046)))) (q (q (q (w 0x49c1688519069a 0x244487a806f0e46 0x15fc00a88dd0002 0xe4002800d0026) (w 0xe4484803d0d9a 0x1eb470684408043 0x9e415f82bb10a2 0x220c43d87df10b6)) (q (w 0xb643328d59014e 0x49c2e891ad0f12 0x3b2c33588dd1222 0xdc0098b03002a) (w 0x3448b80051232 0xc8446640238072 0x245c011806f024e 0x19ac00a88dd1232))) (q (q (w 0xdc009800d000a 0x4943ab40238072 0x7c3aa807d0176 0x2d1462f87a50e72) (w 0x8bc4c08d7112a2 0x106c427885d1082 0x1e2c62b87e90f02 0x11f402385d11532)) (q (w 0xe6c24d82d11cb2 0xcc78e865f0e46 0x3b2c33588dd063a 0x4c581857f002a) (w 0x1bc0108037001a 0x244409380390d92 0x4e00280230002 0x10c0098005121d))))) (q (q (q (q (w 0x1c9c1e38b5e8027 0x7e00680050d9a 0x4c47d8025005e 0x35345768d928043) (w 0x3436988fb062a 0xc544d840238026 0x4c011891111f6 0x23ec00f80288047)) (q (w 0x85a011c0130046 0x8c0ac89092222 0x23ea011c01311f6 0x2c0c08140138026) (w 0x3dac7028a4f1dba 0x20bc57d850d006a 0x20243e08a0b0fa6 0x1c1c447888d1126))) (q (q (w 0x49c28b89130736 0x44443948799047a 0x3476580050cd6 0x5446e802104de) (w 0x298200ac0130046 0x22344dd80210d12 0x4c00f89131f46 0x2444002866b001a)) (q (w 0x1b0c16c4005802a 0x732006c00511da 0x4e00286c50e46 0x9dc68a8c0d0acd) (w 0x5600288ed11ba 0x23fc45d84a11149 0x18ec1268a0e803f 0x9844898a551222)))) (q (q (q (w 0xe6c1d1834d06aa 0x144768e6d10c2 0x14589402184be 0x13dc5de80748047) (w 0x2b1c4178fc11ae2 0x1f8c3f28a0b1086 0xd3c5f081210fc2 0x158409685030d2e)) (q (w 0x197c487849b1196 0x22847438097024e 0x1b0c3628723116e 0x414434b800511da) (w 0xa62818390804b 0xd5428e88a118b6 0x23b436180251222 0x25a012c90d000a))) (q (q (w 0x44647402f8e46 0x1644387821c8067 0x177418291a9001e 0x21b41b68cda8073) (w 0xd44b0403d8502 0x10e361855b12fa 0x10c47f878f08fd 0x295c481889f024e)) (q (w 0x1447688dd04b2 0x206c3e38813109a 0x15ac4f0404789ee 0x11c140828516f6) (w 0x24441658a60808f 0xca448980390e46 0x37f469c880d024e 0x282c4dd888f008e)))))) (q (q (q (q (q (w 0x23b436184f71026 0x6b436d4047800a 0x9dc36183550a3a 0x11c0de88dc8097) (w 0x46645728284809f 0x1cc0278b7b1d32 0x114c8864047808e 0x1c3448986c100e2)) (q (w 0x13e33b80050736 0x244c362800d1221 0x1cc27b8bf11026 0x1b0c81c804f1392) (w 0x49c2ec800511da 0x244428e805a809f 0x223c68389130d8a 0x2282028ca0b1056))) (q (q (w 0x13c46e805114de 0x10a027c047024e 0x41cc4098903109a 0xdec45081271046) (w 0x13c00288ed11ba 0x2c5411b89808087 0x282c426882f09ee 0xa4442e885b10c6)) (q (w 0x23ec487812d0d86 0x28cc093800511da 0x2c20c88a11216 0xb3c17e8b7b10da) (w 0x11c33d804f0086 0x11e28188a08087 0x2a8c5ca40438086 0x22b41aa8028809f)))) (q (q (q (w 0x1b14488851d11f6 0x23b43618b891466 0x2dec8cc81270072 0x13d2014c005009e) (w 0x14745d2845300e6 0x1c3448887871392 0x35b436284fd0e12 0x46640148ae51b5e)) (q (w 0x244c46e82fd16f6 0x10c33186930d36 0x23ea014c005009e 0x35b400f86851c02) (w 0x244439586930a3a 0x1fdc5c086c71226 0xa045bd91a72332 0x1402788ed05fa))) (q (q (w 0x285a00fc0290ae6 0x23b436189130392 0x7c46e869b000a 0x227a01cc9110a3a) (w 0x282c3a388231b7e 0x1b540498881110e 0xe427d82590546 0x1b0c02789110a3a)) (q (w 0x2374014800511da 0x1b945854039803e 0x2374014804f0072 0x1ec4884039803e) (w 0xe440685d9194a 0x13c4768029003e 0x380c47e401f800a 0x2952014c9110002))))) (q (q (q (q (w 0x10d46ec90450716 0x21b4032919f1292 0xa041898005175a 0xe681b86790cfa) (w 0x114c7fa869d2219 0x18340db86c107ce 0x1cc50589931392 0x49c1948bf1111e)) (q (w 0x132481b80110072 0x1447686c30cfa 0x244c00f8bf30626 0x2e1c8cf40398e46) (w 0x3fd4086869d015a 0xf9c00884530ca6 0x18340da81b70d82 0x282c4c989c91d32))) (q (q (w 0xca45f8888f00e6 0x1447686c3024e 0x244c00f8bf30626 0x10c363895c8087) (w 0xe639182810072 0xa9408f83e51a3d 0x1a7405980b500ca 0x10e18980111772)) (q (w 0x19405280070239 0x156901855080a3 0x72c003838d056d 0x188402880ad023a) (w 0x34e42ee91710b92 0xc4c00286e70086 0x2c9c1f880188087 0x376c08e80b90a22)))) (q (q (q (w 0x17140c986411bbe 0x1447686c31b76 0x17747454051823e 0x31ac021868280b3) (w 0xf8c2a186c700a2 0xdc46e87bd0aae 0x223c3e0807108a6 0x16444687d30f9a)) (q (w 0x224c4178055023e 0x266c03988ed1bc6 0x2fcc00280391836 0xc4c3918913003e) (w 0x1da40f2875c8087 0x2c9c192814f0e6a 0x153a028c2770d86 0xfc402884bf0a36))) (q (q (w 0x10c886849b11f6 0x1642e481931bb6 0x1f344178055023e 0x1cc03e807f0f82) (w 0x224c2ab842308a6 0x1c44cd888f111a 0x237460d8de30f7a 0x23b439189130072)) (q (w 0x2fcc1898037000a 0x259c6ce4039803e 0x242444780731012 0x145c48987e71336) (w 0x23b4363881f1e96 0x2fcc1898037000a 0xe43ec8975003e 0x29b42ad82208087)))))))) (q (q (q (q (q (q (q (w 0x146448788b71216 0x49c02cc90900a3 0x176519800511da 0x1b1c0218f4b0461) (w 0x14476811f00ba 0xe46aa8975003e 0x244c3638f4a8087 0x209c4d487e700ba)) (q (w 0x14476804300aa 0x35544ba801f17e6 0x23ea01cc8fb0072 0x3d2c2e7812700b2) (w 0x1b140e389751aaa 0x1a6c48988dd0e46 0x1447680390d26 0x6e447d4039803e))) (q (q (w 0x1d1c28888a1116e 0x16c41488330fa6 0x142469c89090a32 0x3b3400288ed0d86) (w 0x7c1d7801f0072 0x17a402085e6803f 0x10651982908073 0x106020882d00b5)) (q (w 0x20bc484851900b5 0x10e7668d071126 0x5e00b80651709 0x23b448986bd11bd) (w 0x1460d801f1d9e 0xdc70088fc80b3 0x244401991ad0002 0x982019c00511da)))) (q (q (q (w 0x19f46638d472032 0x5c8098e1d1292 0x16401986c71c12 0xc4c00f80051d9e) (w 0xdc1e540179226 0x16600f90d50067 0x35ec00085071211 0x3e9202ec3131222)) (q (w 0x325c1b5830f2332 0x1564485406180d2 0xca032c90d00c7 0x7c00b805d00c2) (w 0x119478882f8802f 0x146402b850d1f4e 0x202436380370626 0x22343e9888f0f82))) (q (q (w 0x420435e8b2100a6 0x5c0fd856d00be 0x14476801f1226 0xa400b81fb1212) (w 0x5c0fd8b21006e 0x7c00288ed1226 0x6c3088e1a802f 0x6e1f084af05f6)) (q (w 0x6146eb81ed0fba 0xc4c00286250446 0x25c00f8e7f0d96 0x9a014c0170e46) (w 0x7b408d87170036 0x1f42db401b8d96 0x210407c81110422 0x237461c8fd304ee))))) (q (q (q (q (w 0x23b436181071592 0x156434b8723000a 0x4444b688c2804f 0x237461c82771082) (w 0x6c5078fd322c6 0x2b8422c8457004e 0x1a5c48585590052 0x1447686c3121a)) (q (w 0x25c00f8e7f006e 0xc4c35385cf17e6 0x6e00b83af0e46 0x4664013cef319f9) (w 0x440e9836b056e 0x1a40fd904d0e46 0x6c64787c30a0e 0x1418980170d96))) (q (q (w 0xadc3408026802f 0x2a00dca7f0566 0x2e4469d8219196e 0x1477982a5072a) (w 0x112013c06b0d96 0x1b9c29c8007050e 0x2954157867f0d02 0x6c370806b004e)) (q (w 0x1e3658017000a 0x221400dc82f00b5 0x16ac013c1c90daa 0x7c00384fd0d3a) (w 0x1447686b7002e 0x9a003c9110a3a 0x147400288ed0d6e 0x29e43fb40299222)))) (q (q (q (w 0x15b40bf81870b46 0x13f434e802900be 0xa63658017003e 0x41148cc817d09cd) (w 0x17c2b6817f0b3e 0x31fa022c6cb000a 0x407c7894057854e 0x13ac27483b70926)) (q (w 0x6040bc919900ae 0x1435580450bc2 0x7c00380290d96 0x1c17e807a800f) (w 0x244400b800511da 0x545408b9e800f 0x244c0028c1b04b2 0x1e003872a802b))) (q (q (w 0x2fec35484fd004d 0x1447686b70622 0x82013c9110a3a 0x22dc445805b06ae) (w 0x147400f88a111f6 0x1ea022c4fd0053 0x14476804513ca 0x1c00b80271222)) (q (w 0xfa40a98f02800f 0x404c01e86ab09ae 0x27a013c2fd0bc2 0x1b1c1408027154e) (w 0x1af400b801f002a 0x1c58587231226 0x42a013c00511da 0x1b0470c869d2172)))))) (q (q (q (q (q (w 0x466468e800b0112 0x145c1f482610956 0x17442dc805b0326 0x310448585031b1e) (w 0x20bc007862f1142 0xa045c880531126 0x3b3c1888b350d8e 0x1447689130d7a)) (q (w 0x5c5858723089a 0x243400f8007004e 0x6c4494007803e 0x1b0c486869100a6) (w 0x244c766800511da 0x1544f587008017 0x228c1d18691025a 0x1b0c28c8019122e))) (q (q (w 0x23b4489800b1d9a 0x1c8c1d7400b800a 0x1c00b800b17b6 0x4342005c2fd003e) (w 0x6e3e0878b0ab2 0x1c0058501120d 0x22d2003c8fb002e 0x2e34c88ff0dba)) (q (w 0x98408b808b0079 0x210c2da81931326 0x244c3488053111e 0x7c769866b000a) (w 0x5e003812705fa 0x1c8c4898b210085 0x9c28489e4804f 0x9e0038127003e)))) (q (q (q (w 0x1d1c45b80211141 0x244c7678ac1112a 0x17842c78aa71d4e 0x14476903911f6) (w 0xbf4003801f024e 0x5a010c0270502 0x9c00f90510f1e 0x181200bc0210e46)) (q (w 0x1c8c48980171d9e 0x5e00f80050042 0x1c00f866b0029 0x7c00b8013002e) (w 0x11c0144015800e 0x113200ac0151222 0x7c1ac89110026 0x213c01c4017800e))) (q (q (w 0x86088878b00ee 0x21642c38d7102ed 0x1ce40f38791106a 0x86010827d04fe) (w 0x18a442d8bbd0601 0x214c42a884d105e 0x1b4010803512fa 0x2284487890b025a)) (q (w 0x23b434b8ae108ae 0x7043358293000a 0x13f448680219da6 0x298c354849b0b9e) (w 0x3c743918eab167a 0x7c47d80170622 0x5e0038015024e 0xb644148a8b1141))))) (q (q (q (q (w 0x23ec00b89110a3a 0x2a200bc0070cd6 0xc4400785df1a7a 0x140c0104027802a) (w 0x228448585d10c62 0x49c47d8027121a 0x2244563888f1086 0x19ac48980151736)) (q (w 0x7c00b8ecf000a 0x1ebc0334015800e 0x13415b91990dce 0x440e9836b00c2) (w 0x323c3e1850700d2 0x2372008c0150626 0x23b448980590f7a 0x3b4c01b8015000a))) (q (q (w 0x5e00f8011000e 0x20148318d1b194d 0x126c56c882710b2 0x5c362865f17e6) (w 0x23b448488fb121e 0x3b4c01b8127000a 0x1c008801f075e 0x165a00bc5cf0bbe)) (q (w 0x368a010cd4500e6 0x9f413f88130006 0xd34039818909ee 0x3f747eb839b19b6) (w 0x244c39186c51e3a 0x11f457084570042 0xa0405582f917e6 0x2424487856101aa)))) (q (q (q (w 0x19ac00288ed121a 0x1c09380150626 0x15fc2e78011006e 0xe00f80170bc2) (w 0xc488800104cd 0x7c00285cf002e 0xeb2001c011000e 0x24b47be827d04fe)) (q (w 0x243c25f88090e6e 0x165c2bf888f111a 0x23ec48683a3137e 0x244c0198ecf1a0e) (w 0x2fcc00089110e46 0x23b40018a1d1212 0x49c00a866b000a 0x7c0088037000e))) (q (q (w 0x20a2001c0112406 0x244428e805b001a 0x15ac6b18c00800f 0x460938040801b) (w 0x341c785170081 0x13f400386c522a6 0x140f486a5024e 0x360018a370bca)) (q (w 0x343918047000d 0xbd44884007946e 0x49c00288ed0006 0x1b8c28b8010801b) (w 0x1400687230d8a 0x4602385cf0006 0x1c8c34e83b7007d 0x2e040b08bab0a8e))))))) (q (q (q (q (q (q (w 0x15cc36580910c7e 0x1c2ec80050022 0x59410c8e648023 0x34371902d162e) (w 0x16ec1f4869f1e96 0x19f433c86812332 0x173c00180050022 0x22da006c0070bb2)) (q (w 0x242c47d88cb1282 0x343bf87231222 0x1b0c00180070bb2 0xed2003c00511da) (w 0x244c00186930b42 0x3600288ed000e 0xc002861711d9 0x28dc48988fb0d26))) (q (q (w 0x1e003800d0bb2 0x229c06c8e6b1149 0x3d0c5e280ec801b 0x1447689131d9e) (w 0x232c0018007004a 0x1452008c8fb0006 0x1dcc45b40158ed2 0x3f3c44a87471196)) (q (w 0x23b448986bd0746 0x1c47d8003000a 0x244400180fe802f 0x8600188ca803f) (w 0x31f42978d710ea1 0x158c2b287350e62 0x30c01082710f16 0x1a5c5e085110182)))) (q (q (q (w 0x2b1c44086c30b9e 0x271c43d87ad1106 0x7c28e800511da 0x5c391890d1222) (w 0x4451b877f11f6 0x3b444864007800e 0x229c7b990428023 0x1447686bd1202)) (q (w 0x177414a8094802f 0x243400fc3050006 0x460038011001e 0x7e768800f003d) (w 0x244428e81f30075 0x11c00288ed0e46 0x228443288fa804b 0x1447689131d9e))) (q (q (w 0xfe200fc007003e 0x20bc24187e108b2 0x3d0462b878b14ee 0x484036834f0ab2) (w 0x168448582ef025a 0x1b0c13888a111f6 0x1a9c86585cf0d2e 0xc023801f004a)) (q (w 0x23b40088007060a 0x334c485401f800a 0x1447687231222 0x36f464b80110006) (w 0x242a012c007003e 0x244c62085a11ab6 0xc00f8dbd004a 0x23b41388011000e))))) (q (q (q (q (w 0xe8c5e44007800a 0x1c46540118d7a 0x177431e40078006 0xd3c008401f860a) (w 0x212012c8fd1146 0x1cba013c003000a 0xc00288ed0a32 0x173c02888fa8053)) (q (w 0x1a9c4ba8d55024e 0x23b439186c51e96 0xce0008911000a 0x441405180872171) (w 0x1774183856b06b6 0x1c201cce43035e 0x7c16d84530736 0x154c01c83a10146))) (q (q (w 0x9c2ee81af1c86 0xa418380331226 0xdc00180011222 0x1c484800717e6) (w 0x26439b87de803f 0xa613880372056 0x227c48185610d1d 0x1a5c78e839b0052)) (q (w 0x1b0c138890d012e 0x1447680030a32 0x242400089110e46 0x23fc2ac861c8053) (w 0x225a019c9011aa6 0xa40198c8b001a 0x1b0c00189090a32 0x2282006c00511da)))) (q (q (q (w 0xa601085191916 0xa6482f840901bd 0x1d1c3a188451056 0x1e043c585d10f76) (w 0x4b417781210cea 0x228c5ad89150d2e 0x9c401b8029122e 0x1c766801f0d86)) (q (w 0x144768021069e 0x23fc2ac868e8053 0x227c47e80191aa6 0x8413880291202) (w 0x23b4003801f0d86 0x14248ed4019800a 0x7c010800d0032 0x15645ef400d800e))) (q (q (w 0x5c28c888f0f16 0x244c76780251e86 0x841388037001a 0x14476801f0d86) (w 0x2ae4294400d800e 0x5e28c86c31e86 0x243c1cd85610311 0x6600288ed1e3a)) (q (w 0x418c6fd84091761 0x1e044148743045e 0x25c48585591cc2 0x1c8c35385cf0032) (w 0xd3c40380171226 0x9c401b84ff11f6 0x1447686c30042 0x7c28c800d060e)))))) (q (q (q (q (q (w 0x24340008911000e 0x242400f80ab003e 0x8845944007800e 0x3646488cf11a6) (w 0x147446688d71171 0xe7436180030002 0x1c46e800511da 0x21043188968802f)) (q (w 0x10f43e7885d0f7e 0x315c00d87e9124a 0x7ac45c88bb0ab2 0x3fe46124019869e) (w 0x2c1c4868019115e 0x430c00288ed0d86 0x66001800711ba 0xe743618c691491))) (q (q (w 0x101a00dc5590d32 0xe7400186b71eca 0x1c46e800511da 0x400b88fc803f) (w 0x1c0178012802f 0xa600b8910804b 0x375c31280190015 0x940ef90f50fba)) (q (w 0x16b401487230d8a 0xc0038b0711ba 0x23b401b80270d86 0x2dc47f9400b800a) (w 0x1439186c50046 0xdc01380070006 0x1c8c00380030012 0xdc01380171222)))) (q (q (q (w 0x3b2c005890c802f 0x1b72005c007002e 0x1a6445a88ff063e 0x6846378a2a802f) (w 0x249403e8841033e 0x22ec2ac801b0fd2 0x5c86181eb03b6 0x3e46eb8d130c4a)) (q (w 0x275487a87dd069a 0x1b14012801303be 0xc0058b070e46 0x16b400288ed0d86) (w 0x2e00388dd0d32 0x3d940f987df1ff5 0x16b400589111bee 0xc00288ed000e))) (q (q (w 0x2dc409c400b921a 0x1f7c0f989110e46 0x23b43618003000e 0x622009c00b000a) (w 0xe3c45f85170ab6 0x23b439186c516e2 0x76c0058005160e 0x237434d88bb0006)) (q (w 0x157c2334017800e 0x14744638c45189a 0x95c34d80171222 0xfcc0ed88bb04ba) (w 0xd3c0098c0f192a 0x430c1ce86c3160e 0x14476800711ba 0x145c00640138006))))) (q (q (q (q (w 0x2dc4093838f1852 0x7c48887230d8a 0x430c00988cf115e 0x14476800711ba) (w 0x2dc2006c00b0006 0xd9c48889030e46 0x23fc34d82e30e82 0x237400688c9116a)) (q (w 0x1b0c0018007160e 0x36005800511da 0x3d9416c87df1261 0x3400487231222) (w 0x1447686c30016 0x1e5a004c0070006 0x51c2a5800b93a2 0xc942868a45046a))) (q (q (w 0x282c3e687d30e8e 0x223444a80310182 0x32e42988ced111e 0x306c58387e71926) (w 0xd448986bd1646 0x23748618009004e 0x23b41a78003000e 0x176461e400d800a)) (q (w 0x430c006875f150a 0xc0038b0711ba 0x23b400489130d7a 0x30f46ed400d800a) (w 0x223c60987c10bb2 0x232445a8b8305c6 0x306c46e8003001a 0x244c35e80071646)))) (q (q (q (w 0x3600288ed0012 0x1d1c64a83511505 0x224444a88cf158e 0x2e0c17381990a62) (w 0x1af400681db063e 0x244c60d8b23004e 0x2c1c46e88ed0012 0x260018005000e)) (q (w 0x20ea006c0051c41 0x36f40ec803702ce 0x177c00288ed0632 0xe74766800a8027) (w 0x34a403e807f0d2a 0xd3c11a888f1416 0x2e0c44a874705c2 0x11c505800a802f))) (q (q (w 0xfcc0a382510026 0x1d1c0c98235064a 0x1f454287b50f9a 0x223c446889500fe) (w 0x2c1c0068b831a52 0xe7400481c10006 0xb8400288ed069e 0x1c46e86950042)) (q (w 0x744df400b9216 0xc6405884fd0a0e 0x12434a86fb0012 0x2ec42b38073236a) (w 0x2c1c64f823507ea 0x5d43e08cbf0006 0x1ed4005868d1076 0x22543a38a45023e))))))))) (q (q (q (q (q (q (w 0x23b41ce834f1706 0x237401082e1000a 0x15745f24013800e 0x4c00b84cb134e) (w 0x223444a874707ea 0x240e080111706 0x2c1c8da802b193e 0xe743e086950006)) (q (w 0xd3c3da883b02da 0xb84346800511da 0x84005800711ba 0x2c44787e68017) (w 0x237400288ed0d2a 0x11644d0400b800e 0x1942e78ae10fd2 0x1a9c01b8bf3121a))) (q (q (w 0x2c1c0068319192e 0xe7434d82e10012 0x1f746eb862511ba 0x94362872303be) (w 0x1c44091911222 0x84476834f0006 0x460058913000a 0x17443f488410b6d)) (q (w 0x22943a2868d0ab2 0x303c58380250022 0x343e78f090186 0x1a6c17083f304ae) (w 0x23741ce87e116ee 0x77c3ee8dd70c4a 0x464448886c50e46 0xd3c00180071102)))) (q (q (q (w 0x244c002802111da 0x115425440118016 0x2ec428d80151a22 0x4004521874f03de) (w 0x189400884fb12ea 0x1b140ef87dd1bae 0x95c8c889110e46 0xfd452283f304ba)) (q (w 0x20844408325181e 0x2c1c00687cf0fc2 0xb841a7839d0012 0x2c48988dd0042) (w 0xc00288ed000e 0x17240ae90928023 0x13f404084530bb6 0x12c48886c5131a))) (q (q (w 0xc583800d1152 0x2e5c0c98afb1416 0xb8400887c10d36 0x1c46e839d0042) (w 0x13ec2ee800511da 0x4e00589130012 0x17242298bf309e5 0x3b4401b878b0aae)) (q (w 0x2c1c00685dd0026 0x64c50580090006 0x443e0869b172e 0x23741ce802105c2) (w 0x4e00288ed000e 0x243448585af0b19 0x565ad8db70b9e 0x437400a85a10f15))))) (q (q (q (q (w 0x3427984fd09fe 0x240018005160e 0x237434d88431416 0x1c8c4884015800e) (w 0x5e01b8689192e 0x5c3c585b11219 0x24583800d002a 0x2e5c00589130006)) (q (w 0xb8400887c10d36 0x1c46e839d0042 0x90c009800511da 0x1c0088a0b0026) (w 0x3c74489400391f6 0x1ab40a891150736 0x7cc3e3891115f6 0x1447688131036))) (q (q (w 0x1e41182e50006 0x367c48881510425 0x34940418ce51216 0x244a004c003062a) (w 0x26ec44780091706 0x23b427b88131416 0x1c465869b000a 0x1e02388a100f2)) (q (w 0xab4519819d1015 0x2442004c003001a 0x2434678800905b2 0x3244163839b0336) (w 0x206c48987c70e4e 0xbac27b886f1026 0x22dc02388a100f2 0x23b413b8003001a)))) (q (q (q (w 0x2374003869b000a 0x1df453d81f4800f 0x22340f988cb009e 0x244c48883b30e02) (w 0x1a6c0038dad08d6 0x3400288ed11ba 0x36f46c940078006 0x103a004c0031b5a)) (q (w 0x108413e84f7045e 0x357c4098883005a 0x367c69081dd1bf2 0x1c9c1e6851d05b2) (w 0x7242e885591226 0x14476890b03ea 0x2ac4868003001a 0x223457c400b9222))) (q (q (w 0x244c465862f03e6 0x22840058083166a 0x144768009008e 0x244400180070606) (w 0x14744fb4009921a 0x96c006800511da 0x2b1c7e081971812 0x223444888430fa6)) (q (w 0x244c3178af9111e 0x414445b80ab121a 0x3122005c9110012 0x19ec16c82d71026) (w 0x1c9c1e6825516be 0x1c181800d0016 0x2405589110006 0x7ec465400b808e)))))) (q (q (q (q (q (w 0x36b44898e3703ea 0x23b405580090016 0x264888003000a 0x36b40278c5b0769) (w 0x2e001800511da 0x27bc1cd8c491391 0x232c16c8813111a 0x3400288ed1c6e)) (q (w 0x2c0238911000e 0x48c6cf400b8012 0x774678890b121e 0x1c9c1e6851d0bb2) (w 0xc00288ed1886 0x100436891748023 0x13f40078a3f031e 0x17748d481af0352))) (q (q (w 0xc0c0068e431da2 0x2a007c9130006 0x44489800f0d26 0x2600389110012) (w 0x145c41d86c51845 0x1a4c56c87bb1226 0xd9c0b98835107a 0x1684178864f0ab6)) (q (w 0x44546b688b71216 0x9c40018729001a 0x2e00288ed1196 0x21cc446823704a5) (w 0x116422b911317e2 0x5a42b08ae11226 0x232c138800b121a 0x11c45085cf03a2)))) (q (q (q (w 0x11ac5eb89a5024e 0x23b400481510e52 0x1c181800d000a 0x142478c40078006) (w 0x2424000891111ba 0x2f62004c003000e 0x7b41478133039e 0x2407d81a50e7a)) (q (w 0x26945148a0f096e 0xfb446e876d079a 0x244436280030e52 0x2600389090002) (w 0x242c02485591569 0x177477c80ad121a 0x4cc20a812b03aa 0x1c7425b8c870e7a))) (q (q (w 0x1ca401b800d141e 0x23b413b86c50a32 0x2fcc18b80dd000a 0x448880030d36) (w 0x2e00480071212 0x8444a883270a19 0xaf442087a9087e 0x1e346f8902700fe)) (q (w 0x14642ac81110fd2 0x342007c89d0d36 0x2434007890b0106 0x9dc15c8037001a) (w 0x2fcc00288ed0012 0x126c1cd80dd0b9e 0x1ca400583d10fba 0x448886c50006))))) (q (q (q (q (w 0x202a007c0071212 0x1774158819d029a 0xf443ee800f128a 0x1406e85cf0016) (w 0x1b140018729001a 0x1c48480011222 0x232a005c0090572 0x1ca42848a6913be)) (q (w 0x448886c50006 0x228400480071212 0x21cc4c340098016 0x14ec60a848120ce) (w 0x133c7ec850d097a 0x20243e98ac7105e 0x223c44688911126 0x34348862f1a0e))) (q (q (w 0x244898519006e 0x18642e78385061a 0x244439489df09fa 0xc00389090002) (w 0x29467f82d08017 0x177412083eb0a12 0xe14005890d13ae 0x1ca4186861913be)) (q (w 0x1c48480011222 0x44546c6400b8006 0x244898003006e 0x1c48480011222) (w 0x3600288ed0016 0xed44188ef900c5 0x3448686910c5e 0x24489800b1196)))) (q (w 0xdc48480011222 0xc00288ed000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h43 h45 h48 h54 h56 h60 h64 h100 h107 h112 h120 h122 h123
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u109 := (R u45 Z2276 45)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have u41 := (R u57 (R u45 (R u43 Z2076 43) 45) 57)
  have good : Claims4 f s1825502 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1043,Z1622,Z2748⟩,⟨⟨(R Z495 u3 3),Z3876,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u121 Z1246 121),(R u6 Z1912 6),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z697 7),Z4096,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1407,(R u43 Z2227 43),(R (R Z3234 u47 47) u64 64)⟩,⟨Z882,Z1518,Z2551,Z3463⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3737,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1099 70),(R u1 Z1653 1),Z2804⟩,⟨⟨Z560,(R (R Z4020 u36 36) u100 100),Z560,Z560⟩,Z1297,(R u7 Z1968 7),(R u124 Z3097 124)⟩,⟨⟨Z745,Z4148,Z745,Z745⟩,Z1431,(R u45 Z2335 45),(R Z3263 u123 123)⟩,⟨Z916,Z1537,Z2586,Z3519⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3786,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1144 71),(R (R Z1715 u2 2) u36 36),Z2844⟩,⟨⟨(R u45 Z596 45),Z4046,(R u45 Z596 45),(R u45 Z596 45)⟩,Z1336,(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),(R u57 Z3123 57)⟩,⟨(R u1 Z795 1),Z1475,(R Z2380 u109 109),Z3333⟩,⟨Z951,Z1561,Z2633,Z3575⟩⟩,⟨⟨⟨Z454,Z3830,Z454,Z454⟩,(R Z1184 u8 8),(R (R (R Z1796 u67 67) u100 100) u107 107),(R (R u56 (R Z2885 u54 54) 56) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4070,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1376,Z2156,Z3186⟩,⟨(R u65 Z835 65),Z1493,(R u57 Z2499 57),Z3388⟩,⟨Z1003,Z1581,(R (R Z2696 u100 100) u120 120),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1053 u69 69),Z1628,Z2752⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,(R u121 Z1255 121),(R u70 Z1938 70),(R u57 Z2953 57)⟩,⟨⟨(R u71 Z714 71),(R (R Z4102 u36 36) u100 100),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1412,(R (R (R Z2271 u100 100) u107 107) u112 112),Z3239⟩,⟨(R Z892 u66 66),Z1523,(R Z2564 u54 54),Z3472⟩⟩,⟨⟨⟨Z368,Z3759,Z368,Z368⟩,Z1105,(R u65 Z1673 65),(R u56 Z2808 56)⟩,⟨⟨Z569,Z4027,Z569,Z569⟩,Z1307,(R Z1979 u47 47),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨(R u48 Z752 48),Z4156,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1453,(R u48 Z2340 48),(R u124 Z3303 124)⟩,⟨Z928,Z1541,(R Z2592 u122 122),Z3531⟩⟩,⟨⟨⟨Z421,Z3792,Z421,Z421⟩,(R u71 Z1152 71),Z1727,Z2849⟩,⟨⟨Z612,Z4050,Z612,Z612⟩,Z1347,(R (R Z2112 u107 107) u109 109),(R u121 Z3138 121)⟩,⟨(R u1 Z806 1),Z1479,(R u48 Z2446 48),Z3341⟩,⟨Z978,Z1565,(R Z2644 u123 123),Z3581⟩⟩,⟨⟨⟨Z463,Z3835,Z463,Z463⟩,(R (R Z1213 u72 72) u120 120),(R u45 Z1860 45),(R u57 Z2918 57)⟩,⟨⟨(R u70 Z668 70),Z4076,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1381,(R Z2166 u122 122),Z3198⟩,⟨Z847,Z1499,(R u57 Z2506 57),Z3415⟩,⟨Z1015,Z1585,(R Z2722 u54 54),Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3716,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1074 6),Z1636,Z2787⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3884,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u121 Z1261 121),(R u70 Z1946 70),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z723 71),(R (R Z4111 u36 36) u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u124 Z1416 124),(R (R u45 (R Z2299 u41 41) 45) u47 47),Z3246⟩,⟨(R Z897 u66 66),Z1529,Z2570,Z3495⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3763,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1122 7),(R u65 Z1681 65),(R u56 Z2812 56)⟩,⟨⟨Z576,Z4033,Z576,Z576⟩,(R Z1318 u122 122),(R u71 Z2000 71),(R u57 Z3106 57)⟩,⟨⟨Z768,Z4167,Z768,Z768⟩,Z1457,(R u48 Z2345 48),Z3319⟩,⟨Z935,Z1546,Z2610,Z3563⟩⟩,⟨⟨⟨Z433,Z3806,Z433,Z433⟩,Z1163,(R (R Z1745 u66 66) u100 100),(R Z2855 u120 120)⟩,⟨⟨(R (R Z632 u69 69) u109 109),Z4057,(R (R Z632 u69 69) u109 109),(R (R Z632 u69 69) u109 109)⟩,Z1359,(R Z2140 u41 41),(R Z3155 u109 109)⟩,⟨Z814,Z1483,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3375⟩,⟨Z990,Z1570,(R u56 Z2648 56),Z3595⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3841,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u57 Z1223 57),(R Z1875 u5 5),(R u57 Z2925 57)⟩,⟨⟨(R u70 Z676 70),Z4083,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1389,(R u43 Z2179 43),(R Z3205 u122 122)⟩,⟨Z858,Z1509,(R u121 Z2523 121),Z3424⟩,⟨(R Z1025 u5 5),Z1599,Z2729,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3722,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),Z1640,(R Z2800 u120 120)⟩,⟨⟨Z533,Z4016,Z533,Z533⟩,Z1292,Z1952,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z730 71),Z4118,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u124 Z1421 124),(R u48 (R u45 Z2330 45) 48),(R Z3258 u123 123)⟩,⟨Z903,Z1533,Z2577,Z3508⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3778,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),Z1687,Z2817⟩,⟨⟨Z580,Z4037,Z580,Z580⟩,Z1322,Z2005,(R u57 Z3116 57)⟩,⟨(R (R Z789 u72 72) u112 112),Z1465,(R (R Z2376 u109 109) u112 112),Z3325⟩,⟨(R Z945 u67 67),Z1552,Z2619,Z3569⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3826,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1174,(R u43 Z1763 43),(R u56 Z2878 56)⟩,⟨⟨(R u6 Z644 6),Z4063,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1372 u123 123),Z2148,(R Z3181 u64 64)⟩,⟨(R u65 Z828 65),Z1488,(R u57 Z2490 57),Z3382⟩,⟨Z999,Z1575,(R u124 Z2675 124),Z3610⟩⟩,⟨⟨⟨(R u43 Z484 43),Z3868,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u57 Z1231 57),(R (R Z1900 u69 69) u109 109),(R u121 Z2940 121)⟩,⟨⟨Z686,Z4089,Z686,Z686⟩,Z1403,(R u43 (R Z2194 u41 41) 43),(R Z3210 u122 122)⟩,⟨Z873,Z1513,(R u121 Z2531 121),Z3441⟩,⟨Z1035,(R Z1613 u64 64),Z2739,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3683,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1045,Z1623,Z2749⟩,⟨⟨Z501,Z3877,Z501,Z501⟩,(R u121 Z1249 121),(R u6 Z1918 6),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u7 Z700 7),Z4097,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u124 Z1408 124),(R u48 (R u43 Z2230 43) 48),(R (R Z3235 u47 47) u64 64)⟩,⟨Z884,Z1519,Z2557,Z3467⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3739,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1100 70),(R u1 Z1656 1),(R Z2805 u120 120)⟩,⟨⟨Z562,Z4021,Z562,Z562⟩,Z1298,(R u7 Z1971 7),(R u124 Z3098 124)⟩,⟨⟨(R u48 Z746 48),Z4151,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1440,(R u45 Z2336 45),(R u124 Z3291 124)⟩,⟨(R Z921 u3 3),Z1538,(R Z2588 u122 122),Z3521⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3787,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1146 71),(R (R Z1716 u2 2) u36 36),Z2845⟩,⟨⟨(R u45 Z599 45),Z4047,(R u45 Z599 45),(R u45 Z599 45)⟩,Z1344,(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),(R u57 (R u45 Z3124 45) 57)⟩,⟨(R u1 Z798 1),Z1476,(R (R (R Z2429 u107 107) u109 109) u112 112),Z3335⟩,⟨Z952,Z1562,Z2639,Z3577⟩⟩,⟨⟨⟨Z457,Z3831,Z457,Z457⟩,Z1194,(R (R (R Z1797 u67 67) u100 100) u107 107),(R u57 Z2914 57)⟩,⟨⟨(R u70 Z661 70),Z4071,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1377,Z2158,Z3187⟩,⟨(R u65 Z837 65),Z1494,(R u57 Z2502 57),Z3390⟩,⟨Z1004,Z1582,Z2700,Z3617⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3712,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1057,Z1629,Z2784⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3881,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u121 Z1257 121),(R u70 Z1940 70),(R u57 Z2954 57)⟩,⟨⟨(R u71 Z717 71),(R (R Z4106 u36 36) u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1413,(R u45 Z2285 45),Z3240⟩,⟨(R Z894 u66 66),Z1525,Z2565,Z3483⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3760,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1110,(R u65 Z1675 65),(R u56 Z2809 56)⟩,⟨⟨Z571,Z4030,Z571,Z571⟩,Z1309,(R u71 Z1991 71),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R u48 Z755 48),Z4157,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1454,(R u48 Z2341 48),(R (R Z3314 u112 112) u120 120)⟩,⟨Z929,Z1543,(R Z2593 u122 122),Z3539⟩⟩,⟨⟨⟨Z424,Z3801,Z424,Z424⟩,(R u71 Z1153 71),Z1736,Z2850⟩,⟨⟨Z618,(R (R Z4051 u36 36) u100 100),Z618,Z618⟩,Z1350,Z2117,(R u121 Z3142 121)⟩,⟨(R u1 Z808 1),Z1480,(R u48 Z2448 48),Z3353⟩,⟨Z980,Z1566,(R Z2645 u123 123),Z3589⟩⟩,⟨⟨⟨Z466,Z3837,Z466,Z466⟩,(R (R Z1214 u72 72) u120 120),(R u45 Z1863 45),(R u57 Z2919 57)⟩,⟨⟨(R u70 Z670 70),Z4077,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1383,(R Z2167 u122 122),Z3199⟩,⟨Z849,Z1500,(R u121 Z2516 121),Z3417⟩,⟨Z1017,Z1586,(R Z2723 u54 54),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3718,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1079 u54 54),Z1637,Z2788⟩,⟨⟨Z527,Z3885,Z527,Z527⟩,Z1269,(R u70 Z1949 70),(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨(R u71 Z726 71),(R (R Z4112 u36 36) u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u124 Z1417 124),(R (R u45 Z2300 45) u47 47),Z3247⟩,⟨Z898,Z1530,Z2571,Z3500⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3764,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1126 7),(R u65 Z1682 65),(R u56 Z2813 56)⟩,⟨⟨Z577,Z4034,Z577,Z577⟩,(R Z1319 u122 122),(R u71 Z2002 71),(R u57 Z3110 57)⟩,⟨Z771,Z1459,Z2346,Z3320⟩,⟨Z937,Z1547,Z2615,Z3564⟩⟩,⟨⟨⟨Z437,Z3808,Z437,Z437⟩,Z1168,Z1746,(R Z2856 u120 120)⟩,⟨⟨Z633,Z4058,Z633,Z633⟩,Z1365,(R Z2142 u41 41),Z3158⟩,⟨(R u65 Z821 65),Z1484,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3376⟩,⟨Z993,Z1571,Z2651,Z3596⟩⟩,⟨⟨⟨Z474,Z3854,Z474,Z474⟩,(R u57 Z1225 57),Z1881,(R u57 Z2927 57)⟩,⟨⟨(R u70 Z677 70),Z4084,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1392,(R (R u43 (R Z2191 u41 41) 43) u47 47),(R Z3206 u122 122)⟩,⟨Z860,Z1510,(R u121 Z2525 121),Z3427⟩,⟨(R Z1027 u5 5),(R Z1609 u64 64),Z2730,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3724,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),(R u1 Z1644 1),(R Z2801 u120 120)⟩,⟨⟨Z540,Z4017,Z540,Z540⟩,Z1293,Z1958,(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨(R u71 Z732 71),Z4121,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1422,(R u48 (R u45 Z2331 45) 48),(R Z3259 u123 123)⟩,⟨Z907,Z1534,Z2579,Z3509⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3780,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1132,Z1693,Z2819⟩,⟨⟨(R u45 Z587 45),Z4041,(R u45 Z587 45),(R u45 Z587 45)⟩,Z1324,Z2011,(R u57 (R u45 Z3117 45) 57)⟩,⟨(R (R Z790 u72 72) u112 112),Z1466,(R (R Z2377 u109 109) u112 112),Z3327⟩,⟨(R Z947 u67 67),Z1553,Z2624,Z3570⟩⟩,⟨⟨⟨Z450,Z3827,Z450,Z450⟩,(R u56 Z1176 56),(R (R Z1769 u3 3) u36 36),(R (R u56 (R Z2880 u54 54) 56) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4064,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1373 u123 123),Z2150,(R (R Z3182 u54 54) u64 64)⟩,⟨(R u65 Z830 65),Z1490,(R u57 Z2493 57),Z3384⟩,⟨Z1000,Z1576,Z2677,Z3613⟩⟩,⟨⟨⟨(R u43 Z487 43),Z3873,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u57 Z1232 57),(R (R Z1903 u69 69) u109 109),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z688 7),(R (R Z4090 u36 36) u100 100),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1404,(R (R u43 Z2195 43) u47 47),Z3211⟩,⟨Z875,Z1514,(R u121 Z2532 121),Z3445⟩,⟨Z1037,Z1617,Z2742,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,Z1625,Z2750⟩,⟨⟨Z503,Z3878,Z503,Z503⟩,(R u121 Z1251 121),(R u6 Z1920 6),(R u57 Z2951 57)⟩,⟨⟨(R u7 Z703 7),Z4100,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u124 Z1410 124),(R u48 Z2236 48),(R (R Z3236 u47 47) u64 64)⟩,⟨Z886,Z1520,(R Z2562 u54 54),Z3469⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3756,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1102 70),(R u1 Z1659 1),Z2806⟩,⟨⟨Z566,Z4025,Z566,Z566⟩,Z1301,(R u7 Z1974 7),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R u48 Z749 48),Z4152,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1450,(R u45 Z2337 45),Z3294⟩,⟨Z925,Z1539,(R Z2589 u122 122),Z3524⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3789,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1148 71),Z1724,Z2846⟩,⟨⟨(R Z601 u5 5),Z4048,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1345,(R u121 Z2098 121),(R u121 Z3132 121)⟩,⟨(R u1 Z802 1),Z1477,(R (R (R Z2430 u107 107) u109 109) u112 112),Z3337⟩,⟨Z973,Z1563,(R Z2641 u123 123),Z3578⟩⟩,⟨⟨⟨Z459,Z3832,Z459,Z459⟩,Z1200,Z1852,(R u57 Z2915 57)⟩,⟨⟨(R u70 Z664 70),Z4072,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1378,Z2161,Z3188⟩,⟨Z840,Z1496,(R u57 Z2503 57),Z3408⟩,⟨Z1006,Z1583,Z2712,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3713,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u6 Z1060 6),Z1634,Z2785⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3882,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R u121 Z1258 121),(R u70 Z1941 70),(R u57 Z2955 57)⟩,⟨⟨(R u71 Z720 71),(R (R Z4107 u36 36) u100 100),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u124 Z1414 124),(R (R u45 (R Z2297 u41 41) 45) u47 47),Z3241⟩,⟨(R Z895 u66 66),Z1526,(R Z2567 u54 54),Z3486⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3761,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1113 7),(R u65 Z1676 65),(R u56 Z2810 56)⟩,⟨⟨Z574,Z4031,Z574,Z574⟩,Z1312,(R u71 Z1997 71),(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨(R u48 Z758 48),Z4160,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1455,(R u48 Z2342 48),Z3317⟩,⟨Z931,Z1544,Z2594,Z3540⟩⟩,⟨⟨⟨Z425,Z3803,Z425,Z425⟩,(R u71 Z1155 71),(R (R Z1741 u66 66) u100 100),(R Z2853 u120 120)⟩,⟨⟨(R (R Z628 u69 69) u109 109),Z4052,(R (R Z628 u69 69) u109 109),(R (R Z628 u69 69) u109 109)⟩,Z1353,Z2135,(R u121 Z3144 121)⟩,⟨(R u1 Z809 1),Z1481,(R u48 Z2450 48),Z3372⟩,⟨Z981,Z1567,(R Z2646 u123 123),Z3591⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3839,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1216,(R u45 Z1866 45),(R u57 Z2920 57)⟩,⟨⟨(R u70 Z673 70),(R (R Z4078 u36 36) u100 100),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1386,(R Z2168 u122 122),Z3200⟩,⟨Z854,Z1507,(R u121 Z2519 121),Z3420⟩,⟨Z1019,Z1587,(R Z2724 u54 54),Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3719,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1086 70),Z1638,Z2796⟩,⟨⟨Z528,Z3886,Z528,Z528⟩,Z1290,(R u70 Z1950 70),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z727 71),Z4116,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u124 Z1419 124),(R (R u45 (R Z2302 u41 41) 45) u47 47),Z3253⟩,⟨Z899,Z1531,Z2573,Z3501⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3775,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u7 Z1127 7),(R u65 Z1684 65),(R u56 Z2814 56)⟩,⟨⟨Z578,Z4035,Z578,Z578⟩,(R Z1320 u122 122),(R u71 Z2003 71),(R u57 (R u45 Z3111 45) 57)⟩,⟨Z777,Z1462,Z2372,Z3321⟩,⟨Z939,Z1549,Z2616,Z3566⟩⟩,⟨⟨⟨Z440,Z3809,Z440,Z440⟩,(R u56 Z1170 56),(R u43 Z1757 43),(R Z2857 u120 120)⟩,⟨⟨(R u6 Z635 6),Z4061,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1370 u123 123),Z2145,(R (R Z3179 u54 54) u64 64)⟩,⟨(R u65 Z824 65),Z1485,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3378⟩,⟨Z996,Z1572,(R u56 Z2654 56),Z3603⟩⟩,⟨⟨⟨(R u43 Z478 43),Z3861,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 Z1226 57),Z1884,(R u57 (R Z2929 u41 41) 57)⟩,⟨⟨(R u70 Z679 70),Z4085,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1400 u60 60),(R (R u43 (R Z2192 u41 41) 43) u47 47),(R Z3207 u122 122)⟩,⟨Z863,Z1511,(R u121 Z2528 121),Z3434⟩,⟨(R Z1028 u5 5),(R Z1610 u64 64),Z2733,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3733,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1095 70),(R u1 Z1647 1),(R Z2802 u120 120)⟩,⟨⟨Z550,Z4018,Z550,Z550⟩,Z1294,(R u7 Z1962 7),(R u124 Z3095 124)⟩,⟨⟨Z735,Z4122,Z735,Z735⟩,Z1428,(R u48 (R u45 Z2332 45) 48),(R Z3260 u123 123)⟩,⟨Z911,Z1535,Z2580,Z3515⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3783,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1139 71),Z1701,Z2824⟩,⟨⟨(R u45 Z590 45),Z4042,(R u45 Z590 45),(R u45 Z590 45)⟩,Z1330,(R u56 (R u48 Z2019 48) 56),(R u57 Z3118 57)⟩,⟨(R (R Z791 u72 72) u112 112),Z1468,(R (R Z2378 u109 109) u112 112),Z3328⟩,⟨(R Z949 u67 67),Z1555,Z2627,Z3572⟩⟩,⟨⟨⟨Z451,Z3828,Z451,Z451⟩,(R u56 Z1178 56),Z1784,(R (R u56 (R Z2881 u54 54) 56) u64 64)⟩,⟨⟨(R u6 Z650 6),(R (R Z4065 u36 36) u100 100),(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1374 u123 123),Z2152,(R Z3183 u54 54)⟩,⟨(R u65 Z832 65),Z1491,(R u57 Z2496 57),Z3385⟩,⟨Z1001,Z1578,(R u124 Z2682 124),Z3614⟩⟩,⟨⟨⟨(R u43 Z490 43),Z3874,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u57 Z1234 57),Z1905,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z691 7),Z4091,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u124 Z1405 124),Z2223,(R (R Z3232 u47 47) u64 64)⟩,⟨Z878,Z1516,Z2537,Z3446⟩,⟨Z1039,Z1619,Z2745,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1051 u69 69),Z1626,Z2751⟩,⟨⟨Z506,Z3879,Z506,Z506⟩,(R u121 Z1252 121),(R u6 Z1923 6),(R u57 Z2952 57)⟩,⟨⟨(R Z709 u47 47),Z4101,(R Z709 u47 47),(R Z709 u47 47)⟩,(R u124 Z1411 124),(R u124 Z2265 124),(R Z3237 u47 47)⟩,⟨Z889,Z1522,(R Z2563 u54 54),Z3470⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3758,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1103 70),(R u65 Z1670 65),(R u56 Z2807 56)⟩,⟨⟨Z568,Z4026,Z568,Z568⟩,Z1303,(R u7 Z1977 7),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨Z751,Z4153,Z751,Z751⟩,Z1451,(R u45 Z2339 45),(R u124 Z3297 124)⟩,⟨Z926,Z1540,(R Z2591 u122 122),Z3530⟩⟩,⟨⟨⟨Z417,Z3791,Z417,Z417⟩,(R u71 Z1150 71),Z1725,Z2847⟩,⟨⟨Z609,Z4049,Z609,Z609⟩,Z1346,(R u121 Z2100 121),(R u121 Z3136 121)⟩,⟨(R u1 Z804 1),Z1478,(R (R (R Z2431 u107 107) u109 109) u112 112),Z3339⟩,⟨Z976,Z1564,(R Z2642 u123 123),Z3579⟩⟩,⟨⟨⟨Z460,Z3833,Z460,Z460⟩,(R (R Z1212 u72 72) u120 120),(R u45 Z1854 45),(R u57 Z2916 57)⟩,⟨⟨(R u70 Z667 70),Z4075,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1380,(R Z2164 u122 122),Z3192⟩,⟨Z845,Z1497,(R u57 Z2505 57),Z3412⟩,⟨Z1013,Z1584,(R Z2721 u54 54),Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3715,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1069 6),Z1635,Z2786⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3883,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u121 Z1260 121),(R u70 Z1944 70),(R u57 Z2956 57)⟩,⟨⟨(R u71 Z721 71),(R (R Z4108 u36 36) u100 100),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,(R (R u45 (R Z2298 u41 41) 45) u47 47),Z3245⟩,⟨(R Z896 u66 66),Z1528,Z2568,Z3491⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3762,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1116 7),(R u65 Z1679 65),(R u56 Z2811 56)⟩,⟨⟨Z575,Z4032,Z575,Z575⟩,(R Z1317 u122 122),(R u71 Z1999 71),Z3105⟩,⟨⟨(R Z760 u8 8),Z4161,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1456,(R u48 Z2343 48),Z3318⟩,⟨Z933,Z1545,Z2607,Z3546⟩⟩,⟨⟨⟨Z431,Z3805,Z431,Z431⟩,(R u71 Z1156 71),(R (R Z1742 u66 66) u100 100),(R Z2854 u120 120)⟩,⟨⟨(R (R Z631 u69 69) u109 109),Z4056,(R (R Z631 u69 69) u109 109),(R (R Z631 u69 69) u109 109)⟩,Z1356,(R Z2138 u41 41),(R u121 Z3149 121)⟩,⟨(R u1 Z811 1),Z1482,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3373⟩,⟨Z984,Z1569,Z2647,Z3593⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3840,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1220 57),(R u45 Z1869 45),(R u57 Z2923 57)⟩,⟨⟨(R u70 Z674 70),Z4079,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1387,(R Z2169 u122 122),Z3204⟩,⟨Z856,Z1508,(R u121 Z2522 121),Z3422⟩,⟨Z1022,Z1590,Z2726,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3721,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),Z1639,Z2797⟩,⟨⟨Z532,Z4015,Z532,Z532⟩,Z1291,(R u70 Z1951 70),(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨(R u71 Z729 71),Z4117,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u124 Z1420 124),Z2329,Z3257⟩,⟨Z902,Z1532,Z2574,Z3505⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3776,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),(R u65 Z1685 65),(R u56 Z2815 56)⟩,⟨⟨Z579,(R (R Z4036 u36 36) u100 100),Z579,Z579⟩,(R Z1321 u122 122),(R u71 Z2004 71),(R u57 Z3112 57)⟩,⟨(R (R Z787 u72 72) u112 112),Z1463,Z2374,Z3323⟩,⟨Z942,Z1550,Z2618,Z3568⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3823,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u56 Z1172 56),(R u43 Z1760 43),(R u56 Z2865 56)⟩,⟨⟨(R u6 Z638 6),Z4062,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1371 u123 123),Z2147,(R (R Z3180 u54 54) u64 64)⟩,⟨(R u65 Z826 65),Z1486,Z2488,Z3380⟩,⟨Z998,Z1573,(R u56 Z2660 56),Z3609⟩⟩,⟨⟨⟨(R u43 Z481 43),Z3866,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 Z1229 57),Z1890,(R u121 Z2939 121)⟩,⟨⟨Z682,Z4088,Z682,Z682⟩,Z1402,(R (R u43 (R Z2193 u41 41) 43) u47 47),(R Z3209 u122 122)⟩,⟨(R Z866 u2 2),Z1512,(R u121 Z2529 121),Z3439⟩,⟨Z1032,(R Z1612 u64 64),Z2736,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3735,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1097 70),(R u1 Z1650 1),(R Z2803 u120 120)⟩,⟨⟨Z557,Z4019,Z557,Z557⟩,Z1295,(R u7 Z1965 7),(R u124 Z3096 124)⟩,⟨⟨Z739,Z4147,Z739,Z739⟩,Z1430,(R u48 (R u45 Z2333 45) 48),(R Z3262 u123 123)⟩,⟨Z913,Z1536,Z2583,Z3517⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3784,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),Z1710,Z2843⟩,⟨⟨(R u45 Z593 45),Z4043,(R u45 Z593 45),(R u45 Z593 45)⟩,Z1333,(R u56 (R u48 Z2025 48) 56),(R u57 (R u45 Z3122 45) 57)⟩,⟨Z792,Z1471,(R (R Z2379 u109 109) u112 112),Z3331⟩,⟨(R Z950 u67 67),Z1558,Z2630,Z3574⟩⟩,⟨⟨⟨Z453,Z3829,Z453,Z453⟩,(R u56 Z1181 56),(R (R (R Z1794 u67 67) u100 100) u107 107),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u6 Z651 6),Z4066,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1375,Z2154,(R (R Z3184 u54 54) u64 64)⟩,⟨(R u65 Z834 65),Z1492,(R u57 Z2497 57),Z3386⟩,⟨Z1002,Z1579,(R u124 Z2688 124),Z3615⟩⟩,⟨⟨⟨(R u43 Z493 43),Z3875,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u57 Z1235 57),(R u6 Z1909 6),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z694 7),Z4095,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1406,(R u48 (R u43 Z2224 43) 48),(R Z3233 u64 64)⟩,⟨Z880,Z1517,Z2541,Z3462⟩,⟨Z1041,Z1620,Z2747,Z3666⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
