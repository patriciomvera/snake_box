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
private def s2223706 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15435874311) (lf 286739) (lf 286739)) (lf 4094042157) (lf 7181295691) (lf 140754468700348)) (node (node (lf 1695919) (lf 102266795671606) (lf 1695919) (lf 1695919)) (lf 101167217803412) (lf 729161) (lf 3211553)) (node (lf 3959660571) (lf 33539064504349) (lf 129757943210148) (lf 3408201)) (node (lf 11476967587) (lf 35737953509409) (lf 69826438291535) (lf 3473779))) (node (node (node (lf 303109) (lf 589841) (lf 303109) (lf 303109)) (lf 7449468971) (lf 14832738507) (lf 141304224751809)) (node (node (lf 10403094675) (lf 16644522042) (lf 10403094675) (lf 10403094675)) (lf 31339772813337) (lf 761885) (lf 3244331)) (node (lf 6241361941) (lf 139100906021045) (lf 7047274569) (lf 3359063)) (node (lf 99517413531813) (lf 1597507) (lf 1007715) (lf 3408255))) (node (node (node (lf 79790579942186610048679940) (lf 102264782405656) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719405) (lf 16040714439) (lf 3547567)) (node (node (lf 99516339658901) (lf 16912449608) (lf 99516339658901) (lf 99516339658901)) (lf 136901614297241) (lf 138553297895580) (lf 3408183)) (node (lf 4228112411) (lf 35738356244527) (lf 13355992209000575549482) (lf 3490145)) (node (lf 127004935774371) (lf 55531042054213) (lf 17249018089) (lf 12483338298))) (node (node (node (lf 1679517) (lf 126455112319016) (lf 1679517) (lf 1679517)) (lf 3557187603) (lf 120960776315076) (lf 3424531)) (node (node (lf 100615582834835) (lf 16644915306) (lf 100615582834835) (lf 100615582834835)) (lf 34638576115739) (lf 7181492323) (lf 3375425)) (node (lf 106113677910169) (lf 106115691405495) (lf 139104127590573) (lf 3391851)) (node (lf 58827831894059) (lf 56630151028807) (lf 1007723) (lf 17046683653)))) (node (node (node (node (lf 1335429) (lf 16912449543) (lf 1335429) (lf 1335429)) (lf 11611234469) (lf 129206509478091) (lf 210015244730478)) (node (node (lf 401425) (lf 125356540198966) (lf 401425) (lf 401425)) (lf 34638441930775) (lf 5973385241) (lf 3391779)) (node (lf 87421711769747) (lf 35738221977629) (lf 56631493189671) (lf 3162443)) (node (lf 55528088969251) (lf 11806208975238511067168) (lf 1144045712696787118) (lf 3449251))) (node (node (node (lf 1351813) (lf 15302008932) (lf 1351813) (lf 1351813)) (lf 91277957943850287122169894) (lf 15906611405) (lf 3162371)) (node (node (lf 46732801122323) (lf 116561118134336) (lf 46732801122323) (lf 46732801122323)) (lf 35737953542185) (lf 8389369885) (lf 3440943)) (node (lf 12684861595) (lf 106115557138589) (lf 7047258153) (lf 3490135)) (node (lf 6641602578041397330052) (lf 5033746499) (lf 8389566565) (lf 3539327))) (node (node (node (lf 756683911430455428) (lf 125354526933016) (lf 756683911430455428) (lf 756683911430455428)) (lf 35737416605737) (lf 5436448841) (lf 3178765)) (node (node (lf 6641530511650192507012) (lf 16644735060) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101716973658265) (lf 17047478430) (lf 3522871)) (node (lf 12819112095) (lf 35738356211743) (lf 130307900137643) (lf 3391845)) (node (lf 22542605918217) (lf 97926681115943859833552900) (lf 16712016057) (lf 1089608))) (node (node (node (lf 385041) (lf 139649252048936) (lf 385041) (lf 385041)) (lf 3959840803) (lf 990910679573102740) (lf 3277077)) (node (node (lf 18143619768329) (lf 139654889193596) (lf 18143619768329) (lf 18143619768329)) (lf 94905178124557991190806554) (lf 7181459491) (lf 3522881)) (node (lf 864779649745617040) (lf 140200686117047) (lf 1135037413527748780) (lf 3539307)) (node (lf 10994736881380318609451) (lf 98531217785703672605851654) (lf 1711436586065756252) (lf 11274616839)))) (node (node (node (node (lf 1597575) (lf 11275477032) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 128656686547147) (lf 210015244632126)) (node (node (lf 1450129) (lf 138550679928886) (lf 1450129) (lf 1450129)) (lf 11437233557518980268054) (lf 6241738779) (lf 3211559)) (node (lf 86871888846994) (lf 95509714830349899919622172) (lf 13208364209916567142438) (lf 3342667)) (node (lf 55528894308389) (lf 141300197744801) (lf 202317522337872) (lf 3391869))) (node (node (node (lf 319495) (lf 2031633) (lf 319495) (lf 319495)) (lf 16040468655) (lf 5436465223) (lf 3227907)) (node (node (lf 83417800140907063963435012) (lf 16644571200) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11511025036863824265240) (lf 8389369933) (lf 3244337)) (node (lf 12684861589) (lf 139100905971885) (lf 128108608659625) (lf 3440987)) (node (lf 30239321546787) (lf 13624713411) (lf 7852564533) (lf 10200743941))) (node (node (node (lf 630829) (lf 138548666662936) (lf 630829) (lf 630829)) (lf 91880723694654925561987088) (lf 14027440272) (lf 3293453)) (node (node (lf 30238247673875) (lf 128658162139236) (lf 30238247673875) (lf 30238247673875)) (lf 136902151184553) (lf 193520221224992) (lf 3391803)) (node (lf 14966841503) (lf 34638576148527) (lf 129758144315562) (lf 3539301)) (node (lf 89464347826477860678565896) (lf 125908377247941) (lf 141303956054201) (lf 15301910628))) (node (node (node (lf 9961593105864873607174) (lf 12080185396) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 93091568025198314593337380) (lf 22951952406) (lf 3277079)) (node (lf 84628054252196339615170568) (lf 103366643761306) (lf 13134550210374361710628) (lf 3195205)) (node (lf 6644080675) (lf 140200551866527) (lf 7449960527) (lf 3441009)) (node (lf 129205167055019) (lf 48933703852101) (lf 14020088513050675216444) (lf 12214255623)))) (node (node (node (node (lf 873787397950718084) (lf 12482723857) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719403) (lf 6241755211) (lf 1153061708313116862)) (node (node (lf 1812111379) (lf 116560715481146) (lf 1812111379) (lf 1812111379)) (lf 855785096552431766) (lf 1810525) (lf 3424553)) (node (lf 1946378261) (lf 106115557187741) (lf 1908841) (lf 3424597)) (node (lf 125905424130211) (lf 9445602264933595545760) (lf 202317119488048) (lf 3506557))) (node (node (node (lf 1368199) (lf 17046839422) (lf 1368199) (lf 1368199)) (lf 12819226791) (lf 7449731143) (lf 3416479)) (node (node (lf 117108257235091) (lf 15301640264) (lf 117108257235091) (lf 117108257235091)) (lf 101717107974297) (lf 139103053717709) (lf 3473717)) (node (lf 1302559) (lf 9298010295745849426076) (lf 1925227) (lf 3375457)) (node (lf 56628540153895) (lf 55530236715075) (lf 2039991) (lf 12080021509))) (node (node (node (lf 1679505) (lf 105564391079976) (lf 1679505) (lf 1679505)) (lf 864788446912544912) (lf 12544308438262711230484) (lf 3244303)) (node (node (lf 3691192343) (lf 128658296356966) (lf 3691192343) (lf 3691192343)) (lf 9150449853405433594024) (lf 6913040483) (lf 3195197)) (node (lf 2214830105) (lf 69823216705567) (lf 130307900350637) (lf 3457383)) (node (lf 8560118009301034107016) (lf 1630279) (lf 8389615675) (lf 2031621))) (node (node (node (lf 1433735) (lf 128654940913716) (lf 1433735) (lf 1433735)) (lf 93091568025198314593222676) (lf 1777753) (lf 3195163)) (node (lf 7969822186296669536392) (lf 35738222026797) (lf 130307766132901) (lf 3211591)) (node (lf 3422904355) (lf 9371806279240076607646) (lf 7449927727) (lf 3539313)) (node (lf 1417261) (lf 99135754527527676485861384) (lf 141304224522429) (lf 589831))))) (node (node (node (node (node (lf 548883) (lf 15436144742) (lf 548883) (lf 548883)) (lf 4094009381) (lf 7181262915) (lf 139104060407996)) (node (node (lf 927837191354318982) (lf 105565330604086) (lf 927837191354318982) (lf 927837191354318982)) (lf 103366241058964) (lf 729113) (lf 3244321)) (node (lf 3959676955) (lf 68723570860085) (lf 127558718357668) (lf 3424585)) (node (lf 93469629776035) (lf 96716463925156082222497824) (lf 69826438291503) (lf 3506547))) (node (node (node (lf 565253) (lf 1187912) (lf 565253) (lf 565253)) (lf 4228243495) (lf 15906480331) (lf 141304291885304)) (node (node (lf 84672462880915) (lf 138550948364346) (lf 84672462880915) (lf 84672462880915)) (lf 35737953558569) (lf 8389369941) (lf 3309867)) (node (lf 6241624093) (lf 139100906021037) (lf 7047274537) (lf 3408215)) (node (lf 125905692598437) (lf 4765294659) (lf 1007667) (lf 3441023))) (node (node (node (lf 79791760533807327459983364) (lf 105563317338136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 35737416622121) (lf 5436465225) (lf 3383707)) (node (node (lf 117108525703317) (lf 17046683720) (lf 117108525703317) (lf 117108525703317)) (lf 106115288703145) (lf 138553297830044) (lf 3424567)) (node (lf 4228112407) (lf 35738356244511) (lf 13355938164155175485482) (lf 3514795)) (node (lf 8486322024707295297670) (lf 55531042086981) (lf 17249018073) (lf 12885426181))) (node (node (node (lf 1679533) (lf 128654135607336) (lf 1679533) (lf 1679533)) (lf 3959873587) (lf 120960776315028) (lf 3178773)) (node (node (lf 819742003734659206) (lf 139653681234026) (lf 819742003734659206) (lf 819742003734659206)) (lf 94905178124558541550665770) (lf 6913024067) (lf 3408193)) (node (lf 106113677893785) (lf 106115691405487) (lf 1135037413930598604) (lf 3441003)) (node (lf 58827831861283) (lf 6912811079) (lf 8255266875) (lf 17046741118)))) (node (node (node (node (lf 1597573) (lf 16912539772) (lf 1597573) (lf 1597573)) (lf 12684992683) (lf 129206375243971) (lf 1720444884832075838)) (node (node (lf 663569) (lf 126456051843126) (lf 663569) (lf 663569)) (lf 30239992635415) (lf 5973286937) (lf 3522851)) (node (lf 102815008792731) (lf 68723839311925) (lf 13208364209916567371846) (lf 3195211)) (node (lf 55528894275619) (lf 11806208974138999439392) (lf 1144045712428351662) (lf 3187075))) (node (node (node (lf 1613957) (lf 15435874321) (lf 1613957) (lf 1613957)) (lf 11879702699) (lf 8707854109071898132676) (lf 3187075)) (node (node (lf 29139004497941) (lf 125357211287616) (lf 29139004497941) (lf 29139004497941)) (lf 35737953542169) (lf 6241820749) (lf 3457327)) (node (lf 14832345243) (lf 139101174472885) (lf 57731139051561) (lf 3539287)) (node (lf 8412490009117514285188) (lf 6644359235) (lf 8389566549) (lf 1089543))) (node (node (node (lf 237585) (lf 126454038577176) (lf 237585) (lf 237585)) (lf 3288703017) (lf 5436448841) (lf 3195149)) (node (node (lf 7822122132367603810436) (lf 138552693194836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136901614280873) (lf 6241787937) (lf 3178809)) (node (lf 14966595743) (lf 69823350956087) (lf 130857723322570) (lf 3424613)) (node (lf 89464347826477860678582308) (lf 117111747289283) (lf 16711884985) (lf 14227767301))) (node (node (node (lf 647185) (lf 100067638165556) (lf 647185) (lf 647185)) (lf 1482805) (lf 5973270551) (lf 3326229)) (node (lf 48932092846103) (lf 104466222637226) (lf 1876069) (lf 3547567)) (node (lf 1335331) (lf 140200686117039) (lf 1957999) (lf 3285391)) (node (lf 102815948431523) (lf 126457663250566) (lf 1711436586065756220) (lf 11275395112)))) (node (node (node (node (lf 1335443) (lf 12080021521) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 1679437) (lf 1720444884832075838)) (node (node (lf 1712273) (lf 139650191573046) (lf 1712273) (lf 1712273)) (lf 11437260579666835849238) (lf 190223699640394) (lf 3227943)) (node (lf 102265185861787) (lf 95509714830349899516968988) (lf 13208364209366475784230) (lf 3490127)) (node (lf 55528894341157) (lf 141300197728433) (lf 202317522337840) (lf 3416479))) (node (node (node (lf 581639) (lf 2031761) (lf 581639) (lf 581639)) (lf 11745452199) (lf 7449747535) (lf 3260675)) (node (node (lf 83418980732527781374738436) (lf 138551351017536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11511056563710617518104) (lf 8389369885) (lf 3375413)) (node (lf 14832345237) (lf 139100905971869) (lf 136904835899561) (lf 3490139)) (node (lf 56627600613411) (lf 111063963566275) (lf 7852433461) (lf 10201636888))) (node (node (node (lf 9887797121271134814212) (lf 139648178307096) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 106114751783081) (lf 1744981) (lf 3326221)) (node (node (lf 1677910035) (lf 16644866148) (lf 1677910035) (lf 1677910035)) (lf 136902151184537) (lf 193520221159456) (lf 3440955)) (node (lf 1318945) (lf 34638576148511) (lf 130857655943338) (lf 3359079)) (node (lf 8560081976655523119240) (lf 954875284410613892) (lf 1153058409375531192) (lf 15435874309))) (node (node (node (lf 1433745) (lf 116560312827956) (lf 1433745) (lf 1433745)) (lf 93091568025198314593337364) (lf 188022394503190) (lf 3375385)) (node (lf 84628054252200188107210760) (lf 104466155389082) (lf 107598678058756990325784612) (lf 3227973)) (node (lf 2886000675) (lf 9371810785588751548590) (lf 7449960495) (lf 3457393)) (node (lf 129205167022243) (lf 99135754527527676485877828) (lf 1711436585662906428) (lf 12482723847)))) (node (node (node (node (lf 1089541) (lf 12483436602) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 5436448837) (lf 141304359002361)) (node (node (lf 1812127763) (lf 125356808634426) (lf 1812127763) (lf 1812127763)) (lf 1515577) (lf 761941) (lf 3457321)) (node (lf 2214830101) (lf 139101174472891) (lf 7047274597) (lf 3473749)) (node (lf 99517413499043) (lf 9445602264933595480224) (lf 1007733) (lf 3539325))) (node (node (node (lf 1630343) (lf 92369177608216) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 12322920481182758551622) (lf 3449251)) (node (node (lf 99516339626131) (lf 15435874376) (lf 99516339626131) (lf 99516339626131)) (lf 136901614297269) (lf 139103053717661) (lf 3506485)) (node (lf 2214846487) (lf 9298023808193998979228) (lf 61030076801099) (lf 3408225)) (node (lf 56628540137507) (lf 55531042021443) (lf 2089191) (lf 12080685108))) (node (node (node (lf 1286277) (lf 11274879016) (lf 1286277) (lf 1286277)) (lf 3691421747) (lf 12544308436063486509076) (lf 3260687)) (node (node (lf 3691175955) (lf 16644882534) (lf 3691175955) (lf 3691175955)) (lf 9150449853405433495704) (lf 7181475939) (lf 3309885)) (node (lf 4362346525) (lf 69823216672815) (lf 139104127639757) (lf 3506535)) (node (lf 1400875) (lf 4899528771) (lf 8523833451) (lf 2031749))) (node (node (node (lf 1695879) (lf 16644472884) (lf 1695879) (lf 1695879)) (lf 103915996881045) (lf 729173) (lf 3244315)) (node (lf 7969822190145161576584) (lf 35738222026781) (lf 128108474179749) (lf 3227975)) (node (lf 6644129827) (lf 1581121) (lf 8523735119) (lf 3359091)) (node (lf 3288703019) (lf 1663051) (lf 139104127525053) (lf 1105992))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2031623) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11068316686594672508964) (lf 12175328513094859710530) (lf 1153060608667254972)) (node (node (lf 139273) (lf 12214403126) (lf 139273) (lf 139273)) (lf 846777897163456660) (lf 5973286937) (lf 3277089)) (node (lf 3959644179) (lf 68723570860077) (lf 129757741613220) (lf 3457353)) (node (lf 1351717) (lf 11806208975238779568176) (lf 140203773485287) (lf 3539315))) (node (node (node (lf 1122437) (lf 14228267092) (lf 1122437) (lf 1122437)) (lf 7449468967) (lf 14832738501) (lf 141304291885248)) (node (node (lf 1220629) (lf 139650460008506) (lf 1220629) (lf 1220629)) (lf 35737953558553) (lf 6241820701) (lf 3457325)) (node (lf 10805813403) (lf 139100906021021) (lf 57731273269289) (lf 3424599)) (node (lf 125906229469349) (lf 5033730115) (lf 811059) (lf 3473791))) (node (node (node (lf 79791760605864921497911300) (lf 10201137176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719401) (lf 5436465225) (lf 3178761)) (node (node (lf 117110136316053) (lf 125358553464916) (lf 117110136316053) (lf 117110136316053)) (lf 106115288703129) (lf 17047478478) (lf 3473719)) (node (lf 10805829787) (lf 69823350956091) (lf 13355992209000575352874) (lf 3539297)) (node (lf 1384489) (lf 97926090784102505085681668) (lf 17249018041) (lf 12885991488))) (node (node (node (lf 918828892453732484) (lf 16644374568) (lf 918828892453732484) (lf 918828892453732484)) (lf 3691405347) (lf 118761551593620) (lf 3195157)) (node (node (lf 1253401) (lf 16913465468) (lf 1253401) (lf 1253401)) (lf 94905178124558541550665754) (lf 6913024035) (lf 3440961)) (node (lf 725166411895472272) (lf 106115691405471) (lf 1135037413930598572) (lf 3457387)) (node (lf 10994520702001000833058) (lf 6912794691) (lf 1007675) (lf 139271)))) (node (node (node (node (lf 1204359) (lf 17046683655) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 129206509461699) (lf 210015244730430)) (node (node (lf 1187977) (lf 128655075131446) (lf 1187977) (lf 1187977)) (lf 11437260579666835947558) (lf 136903762026649) (lf 3309861)) (node (lf 102814874558611) (lf 68723570810925) (lf 13208364209916567371814) (lf 3244363)) (node (lf 29140078370853) (lf 141300197744825) (lf 7449944145) (lf 3219847))) (node (node (node (lf 73735) (lf 15436226662) (lf 73735) (lf 73735)) (lf 11879702695) (lf 1695823) (lf 3195139)) (node (node (lf 46732801155093) (lf 126456722931776) (lf 46732801155093) (lf 46732801155093)) (lf 31339638497305) (lf 8389369941) (lf 3178801)) (node (lf 12684894365) (lf 139101174472877) (lf 7047028777) (lf 3359067)) (node (lf 1368103) (lf 6644392003) (lf 8389566517) (lf 1187845))) (node (node (node (lf 368657) (lf 128653061865496) (lf 368657) (lf 368657)) (lf 4362477613) (lf 663629) (lf 3244301)) (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 136901614280857) (lf 5973352481) (lf 3227961)) (node (lf 12819095707) (lf 69823350956079) (lf 130857723322538) (lf 3457381)) (node (lf 89464347826474012186542088) (lf 125907840311491) (lf 141303956185305) (lf 14228168788))) (node (node (node (lf 647199) (lf 102266661453876) (lf 647199) (lf 647199)) (lf 33538930286629) (lf 22951952454) (lf 3162391)) (node (lf 48930482233365) (lf 104466222637210) (lf 13134604255219359170628) (lf 3457347)) (node (lf 2617548835) (lf 140200686117023) (lf 7449960551) (lf 3375473)) (node (lf 129205167038635) (lf 44535120453701) (lf 14020088513050675216444) (lf 12080021511)))) (node (node (node (node (lf 1597587) (lf 12080783412) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 5436448843) (lf 17249067247)) (node (node (lf 1204243) (lf 105565599039546) (lf 1204243) (lf 1204243)) (lf 11437260579116744491030) (lf 190223699640346) (lf 3375401)) (node (lf 1286173) (lf 106115557187765) (lf 16040927463) (lf 3375445)) (node (lf 88253503491431971867082756) (lf 7121298999747529801888) (lf 202317522141232) (lf 3441021))) (node (node (node (lf 1122439) (lf 16912449553) (lf 1122439) (lf 1122439)) (lf 12819226795) (lf 5302214727) (lf 3326211)) (node (node (lf 86321931657363) (lf 139650862661696) (lf 86321931657363) (lf 86321931657363)) (lf 106115288719541) (lf 68725718556749) (lf 3391797)) (node (lf 14832607389) (lf 7084401006900703232156) (lf 136355080093864) (lf 3539291)) (node (lf 30239724216359) (lf 1613893) (lf 2089209) (lf 11274616837))) (node (node (node (lf 1286289) (lf 98967321215016) (lf 1286289) (lf 1286289)) (lf 106114751766697) (lf 12544308438262711230532) (lf 3162383)) (node (node (lf 30238650343447) (lf 138553766936676) (lf 30238650343447) (lf 30238650343447)) (lf 136901614182553) (lf 193519952724000) (lf 3506491)) (node (lf 2214846489) (lf 69823216705591) (lf 139104127639781) (lf 3408231)) (node (lf 8560118005452542083208) (lf 1026932878448541828) (lf 8523849851) (lf 15436128358))) (node (node (node (lf 1695889) (lf 125356405981236) (lf 1695889) (lf 1695889)) (lf 93091568007182266614972436) (lf 188022394503190) (lf 3408153)) (node (lf 6789122479188201341064) (lf 1548349) (lf 13134604255219358924836) (lf 3342661)) (node (lf 3422871587) (lf 9371810785588751548574) (lf 8523735143) (lf 3482023)) (node (lf 837765199746654370) (lf 99135754527523827993837576) (lf 141304224653533) (lf 12483354682)))) (node (node (node (node (lf 73733) (lf 12885426193) (lf 73733) (lf 73733)) (lf 4228259887) (lf 6241755205) (lf 141304359002305)) (node (node (lf 3422773267) (lf 126456320278586) (lf 3422773267) (lf 3422773267)) (lf 35737953558581) (lf 761933) (lf 3522857)) (node (lf 4093911069) (lf 103916399665325) (lf 57731273498697) (lf 3490133)) (node (lf 125905692565667) (lf 9445602264933327044768) (lf 958563) (lf 3359103))) (node (node (node (lf 1122313) (lf 98966247473176) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 14027448519) (lf 3482023)) (node (node (lf 117108525670547) (lf 15704342600) (lf 117108525670547) (lf 117108525670547)) (lf 106115288719513) (lf 138553297895628) (lf 3522869)) (node (lf 4228128799) (lf 1564735) (lf 61030076604459) (lf 3440993)) (node (lf 56628540203047) (lf 46734412161093) (lf 2089143) (lf 12214255621))) (node (node (node (lf 1679493) (lf 116559507521576) (lf 1679493) (lf 1679493)) (lf 3959857203) (lf 121510599237829) (lf 3293455)) (node (node (lf 3691241495) (lf 138553901154406) (lf 3691241495) (lf 3691241495)) (lf 1531963) (lf 6778806339) (lf 3277119)) (node (lf 4362346521) (lf 69823216672799) (lf 139104127639725) (lf 3539303)) (node (lf 32438747504683) (lf 56629748359235) (lf 1040507) (lf 16912449541))) (node (node (node (lf 1433759) (lf 138550545711156) (lf 1433759) (lf 1433759)) (lf 103366442524836) (lf 5973385289) (lf 3277083)) (node (lf 7969822190145161560200) (lf 68723839311931) (lf 130307497435301) (lf 3342663)) (node (lf 87650737709102135901454371) (lf 35738356260897) (lf 8523735087) (lf 3391859)) (node (lf 3020251173) (lf 5167996995) (lf 140754468831452) (lf 14228185172))))) (node (node (node (node (node (lf 1204357) (lf 2031751) (lf 1204357) (lf 1204357)) (lf 11879686315) (lf 113813212455107) (lf 2089087)) (node (node (lf 270353) (lf 116560447045686) (lf 270353) (lf 270353)) (lf 1499191) (lf 5973385289) (lf 3326241)) (node (lf 10404224882845128286226) (lf 35738221977645) (lf 1892455) (lf 3490121)) (node (lf 29139809902627) (lf 11806208975238779568160) (lf 1076488969238724782) (lf 3252619))) (node (node (node (lf 1220741) (lf 15301640209) (lf 1220741) (lf 1220741)) (lf 7449600047) (lf 15906480325) (lf 141304291852480)) (node (node (lf 29138736029715) (lf 12885491776) (lf 29138736029715) (lf 29138736029715)) (lf 31339772715033) (lf 8389369933) (lf 3522861)) (node (lf 10537361557) (lf 106115557138605) (lf 7047258185) (lf 3473751)) (node (lf 125906229502117) (lf 6644342851) (lf 1666398940121808946) (lf 3506559))) (node (node (node (lf 684626317392527492) (lf 116558433779736) (lf 684626317392527492) (lf 684626317392527492)) (lf 4362477615) (lf 663631) (lf 3227913)) (node (node (lf 117110136348821) (lf 126458065109076) (lf 117110136348821) (lf 117110136348821)) (lf 136902151184565) (lf 14966964382) (lf 3506487)) (node (lf 10805829783) (lf 35738356211759) (lf 13355992207350703931434) (lf 3375461)) (node (lf 26940786663461) (lf 97926681079912863791333380) (lf 16712016089) (lf 589829))) (node (node (node (lf 253969) (lf 138549740404776) (lf 253969) (lf 253969)) (lf 3691405331) (lf 120960574849172) (lf 3227925)) (node (node (lf 18143619768341) (lf 17047683198) (lf 18143619768341) (lf 18143619768341)) (lf 94905178115550791936065562) (lf 7181459523) (lf 3506497)) (node (lf 864779649745649808) (lf 140200686117051) (lf 1067481769849749676) (lf 3506539)) (node (lf 10994736874783114616866) (lf 6912860231) (lf 2072701) (lf 10201653272)))) (node (node (node (node (lf 1335431) (lf 17046757502) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 113263389532354) (lf 1720444884832075838)) (node (node (lf 1319057) (lf 16644489270) (lf 1319057) (lf 1319057)) (lf 11437260579666835947542) (lf 16644776088) (lf 3162407)) (node (lf 102815008776339) (lf 68723570810909) (lf 13208337187768711561254) (lf 3260747)) (node (lf 55528357437477) (lf 141300197744817) (lf 7047094321) (lf 3375485))) (node (node (node (lf 188423) (lf 15704662122) (lf 188423) (lf 188423)) (lf 12819243183) (lf 5436465227) (lf 3219847)) (node (node (lf 46732801187861) (lf 128655746220096) (lf 46732801187861) (lf 46732801187861)) (lf 35737953443865) (lf 6241820701) (lf 3211569)) (node (lf 14832378013) (lf 139101174472861) (lf 136904835916005) (lf 3391835)) (node (lf 25841275035683) (lf 11880144576919061954627) (lf 7852564565) (lf 1187973))) (node (node (node (lf 630801) (lf 16644243480) (lf 630801) (lf 630801)) (lf 4362477609) (lf 663625) (lf 3260685)) (node (node (lf 17044108140563) (lf 126459138850916) (lf 17044108140563) (lf 17044108140563)) (lf 106115288604825) (lf 193520221225040) (lf 3359035)) (node (lf 12819095703) (lf 69823350956063) (lf 1071986469458493610) (lf 3506533)) (node (lf 89464347826477860678582280) (lf 125908377182403) (lf 141303956185273) (lf 15301640197))) (node (node (node (lf 647215) (lf 105565196386356) (lf 647215) (lf 647215)) (lf 93089501971846011145191444) (lf 188022394503190) (lf 3211543)) (node (lf 84628054252200188107210772) (lf 855787295844155546) (lf 13134604255219359170596) (lf 3178821)) (node (lf 2885984291) (lf 140200551866551) (lf 8523735147) (lf 3408241)) (node (lf 102816082649251) (lf 48933166964805) (lf 1711436586065559612) (lf 12080701492)))) (node (node (node (node (lf 1597603) (lf 12215001142) (lf 1597603) (lf 1597603)) (lf 15906349229) (lf 5167996997) (lf 141304358887615)) (node (node (lf 1543675923) (lf 12482838586) (lf 1543675923) (lf 1543675923)) (lf 12416639127) (lf 190223699492890) (lf 3408169)) (node (lf 2214830107) (lf 106115557187757) (lf 1071984270166769830) (lf 3391829)) (node (lf 99517145063587) (lf 9445602264933595545776) (lf 1657385142991847472) (lf 3473789))) (node (node (node (lf 1237127) (lf 17046683665) (lf 1237127) (lf 1237127)) (lf 16040452267) (lf 7449731147) (lf 3350935)) (node (node (lf 99516071190675) (lf 14227767368) (lf 99516071190675) (lf 99516071190675)) (lf 101717107974313) (lf 68725718556701) (lf 3424565)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 136355080077480) (lf 3318163)) (node (lf 56628003282983) (lf 46734143692867) (lf 2040039) (lf 11275378728))) (node (node (node (lf 1417361) (lf 100066832859176) (lf 1417361) (lf 1417361)) (lf 797232803100295312) (lf 12544200349672429617172) (lf 3211535)) (node (node (lf 2080579607) (lf 139653278580836) (lf 2080579607) (lf 2080579607)) (lf 7084382990303170461848) (lf 1585317652275527712) (lf 3522875)) (node (lf 4362346527) (lf 69823216705583) (lf 130307900350669) (lf 3424615)) (node (lf 8560118009301034123400) (lf 1026937276964839556) (lf 1024123) (lf 15704563818))) (node (node (node (lf 1302663) (lf 126455917625396) (lf 1302663) (lf 1302663)) (lf 93091568025196665124454420) (lf 22951804950) (lf 3522841)) (node (lf 7969714099905612644488) (lf 35738222026805) (lf 130307766132933) (lf 3162439)) (node (lf 6644097059) (lf 9371810785588483047582) (lf 7449927759) (lf 3506545)) (node (lf 1053937981860438178) (lf 99135754527527676485877768) (lf 141304224653501) (lf 12885426183)))) (node (node (node (node (lf 172037) (lf 12886089792) (lf 172037) (lf 172037)) (lf 3154468903) (lf 13758980293) (lf 141304358969537)) (node (node (lf 10109040946669330530323) (lf 128655343566906) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 31339772813353) (lf 1024093) (lf 3162411)) (node (lf 6241394717) (lf 103916399665309) (lf 57731273498665) (lf 3539285)) (node (lf 125906229436579) (lf 9445602263833815416992) (lf 958515) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 100065759117336) (lf 40134926082057) (lf 40134926082057)) (lf 26941189365801) (lf 16040714443) (lf 3514795)) (node (node (lf 117110136283283) (lf 2031688) (lf 117110136283283) (lf 117110136283283)) (lf 136902151184567) (lf 121510263619740) (lf 3359031)) (node (lf 2080595991) (lf 35738356244535) (lf 13355992209000575549514) (lf 3473761)) (node (lf 88859811084653856798556166) (lf 55530505183301) (lf 1892535) (lf 12214902838))) (node (node (node (lf 1417373) (lf 125355600674856) (lf 1417373) (lf 1417373)) (lf 3557187619) (lf 121510330671253) (lf 3326223)) (node (node (lf 84022336846697872777953286) (lf 139653412798566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34638710399003) (lf 6778806307) (lf 3350935)) (node (lf 87045020344130017658339344) (lf 96114251527134608856825886) (lf 139104127590605) (lf 3359083)) (node (lf 58827831877675) (lf 5302198343) (lf 8523833403) (lf 16912523388))) (node (node (node (lf 1695903) (lf 139650057355316) (lf 1695903) (lf 1695903)) (lf 103366442524820) (lf 5973385241) (lf 3178785)) (node (lf 1269787) (lf 33539064504365) (lf 129757943210180) (lf 3375433)) (node (lf 11208532131) (lf 35738356162593) (lf 69826438324327) (lf 3424627)) (node (lf 3288703013) (lf 7181279307) (lf 140754468831420) (lf 15301640199))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236a475c47b1191 0x152a476c8d30a36 0x18ec3ca48ef8762 0x23ce32b807091e3) (w 0x1c4316878d0cad 0x23de18585ea91eb 0xbb247cc3550c15 0x156c03248fb862a)) (q (w 0x1d4c28548fd8aba 0x24063cf86be91ff 0x1922481c78b0c51 0x241602986290f16) (w 0x18a40024907800a 0x24262b6850c8c53 0x14c317c62f0c95 0x19232bc6570c97))) (q (q (w 0x15342a982170846 0x243619288fc9217 0x241600281931209 0x141427f85330351) (w 0x24463218714921f 0x6e414649138e42 0xf0423e8454922b 0xa3a48cc59b122f)) (q (w 0x18f43a6491b81b2 0x247e0528458923b 0x6f447ac8f50009 0x1dd43ac49218376) (w 0x2482491c6c50eb3 0x17f2492c0dd01b6 0x1e7c34a49278846 0x24ae0e589298ea6)))) (q (q (q (w 0x1d7a496c5ad11ed 0x136c29f475f8f3e 0x24c626d8540925f 0x140c280842707a5) (w 0x79610c81e49267 0x192493c421124d 0x13642774935864e 0x24e62128064926f)) (q (w 0x118c232827f026a 0x1d4e3cf87529277 0xe7a49ec32b0bfd 0xf9c236493f8656) (w 0x1bee3c386fa9283 0x1e243d149438cb2 0x17fa4a3c725128b 0x18fc38349498aaa))) (q (q (w 0x253630e85fc9297 0x9e2367c6430d9d 0x1a4a137c26f0b3e 0x136427942798f0e) (w 0x253e3cf879c8d27 0x1bfa4a8c91d0d71 0x1e4c38b4953929e 0x255e3a186ba92ab)) (q (w 0x256e13a89598e3a 0x1924aec63f0e39 0x190435e432d865a 0x257e31c87548d7b) (w 0x23ea4b0c7490a1a 0x2404359496386ce 0x7c12d8275051a 0x7c22d49658042))))) (q (q (q (q (w 0x253c35949678046 0x25ae3c9879092d3 0x12ec4b6c56100c9 0x25be30085ff0972) (w 0x19234dc63d0d35 0xc84176497187a2 0x25d62bd860892e7 0x25de23684390c11)) (q (w 0x25e6321879d0c19 0xc6c176497b8d66 0x25fe12781d092fb 0x1b8233cc78d0cf1) (w 0x1a524c0c6bf0f3e 0x1e4c3a449839202 0x146422783f88e93 0x1ad24c2c023003a))) (q (q (w 0x10cc30449878f26 0x2446488879c9313 0x1c6426b863b0e79 0x263611c80829317) (w 0x18244c7c94f0e71 0xdbe1b782ec9323 0x13d24a9c9530c15 0x1f2a278c4f10b3a)) (q (w 0x136428544f592ce 0x23c438c49938aea 0x265e1f1846c932b 0x1a4a4ccc8f10d6d) (w 0x1d1a349c0230042 0x1e2434c499b929e 0x1a76320869c8d33 0x7424cec32b0c01)))) (q (q (q (w 0x160430441d18a5a 0x26862568456933f 0x115a380c7011309 0x2616011801f0936) (w 0x14842ba895307f1 0x254e011801d089e 0x268e38b87930e75 0x1f1a22bc98b08ad)) (q (w 0x113c26a495392a6 0x26962ee87e09317 0x3644d3c5b90f79 0x1c431b865e9353) (w 0x197e18a827c8c6f 0x2686011801f1341 0x26ae336878b0cfd 0x1b624d6c3e30a15))) (q (q (w 0x1dac36e46d98f1a 0x26a43ec46dd8cb6 0x3ee0a980fa9353 0xa024d7c34b134d) (w 0x31449d827f0426 0x25fa3d6c7ad0036 0x24ee010801d0a46 0x1eb43e5847d0f8d)) (q (w 0x12043e3497f859a 0x25fe23c897e9363 0x1f2c4b389110c19 0x26ca4dac48d1367) (w 0xb344d789b50f5a 0x133a4d7c9a90f62 0x1c5c31c89b38e76 0x1f1c4b384ad089e)))))) (q (q (q (q (q (w 0x1f824dac48d0f96 0x26be4d889af0b6a 0x1c0638b86390e01 0x15d44b389110c11) (w 0x16dc3d687d30f96 0x1f844d889b5059a 0x1ec4310861f0fba 0x26be4d787c31352)) (q (w 0x11b24dac79f0e41 0xf8c4c289b79226 0x12343e987cb0f8e 0x26124dcc5d30b6e) (w 0x12343e587c70e02 0x26a43d882cd1372 0x1ed40dc81cc8e03 0x1d3434987cf0a66))) (q (q (w 0x1c6c31c863d0d2e 0x1f4c3e589670e2e 0x16e42db87ad0f7a 0x25fc4dc85190e02) (w 0xb34010801d135e 0x254a38bc9a90f62 0x1f7431087c30696 0x1f4c3f087cb0b56)) (q (w 0x16dc2da87ad0f7a 0x26a43d882cd0b72 0x170e2e187171362 0xf8c28789290399) (w 0x14cc3da87c70372 0x1f4c3e585af0f9e 0x16dc3d685190f7a 0x8400e85d30b72)))) (q (q (q (w 0x1c9238dc59d059a 0x251c23647ad8f12 0x26e61f1860d135f 0x1ef43e987e10696) (w 0x26ee2dc85b70b6a 0x170c4bf87010e35 0x170e4d487b10e2e 0x740dc85250399)) (q (w 0xd2c30647018042 0x186c47b87dc8e2f 0x1e743ca87170fc2 0x1acc35b86430c76) (w 0x8400f825b04ea 0x18ee4d385c30f72 0x15d413a89690c11 0x16dc3de87d304b6))) (q (q (w 0x1f84010801f0b72 0x1ee431d87c30c3e 0x118231dc7d90b86 0x26ea38dc4ff0bea) (w 0x18843e187c70902 0x1ee431d85ad0fba 0x13d231dc7d90b86 0x259227ac479091a)) (q (w 0x1f4c3f081b90696 0x1f0c3da85b70b6a 0xb0416982d50f7a 0x1f1c38087b492cb) (w 0x146434987cf0a66 0x1d3438e84f50ba6 0x18e431e863f0d2e 0x9d435a86b90d76))))) (q (q (q (q (w 0x16dc3de87d304b6 0x8400f89650b72 0x170c3dc89a90f62 0x190c34a893a89eb) (w 0x6e41a5828d0d7e 0x16dc2da87d30fc2 0xb543de87c30f6a 0x26a43d882c105a6)) (q (w 0x1c04494850c8c73 0x1f1c3da81b90aea 0x14cc3de87d30fc2 0x16e42db85b50a32) (w 0x1f3c24686390ba6 0x167c2d985b10f96 0x1ee431d84f50b3a 0x1f644d487b10b86))) (q (q (w 0x170e4a7878e89eb 0x26c44a946398bd2 0x1ef43e987e10512 0x1f642dc85b70b6a) (w 0x1c8423644f589ea 0x16d44d2463b8c86 0x183227ac4f50fb2 0x1dd4382463d86aa)) (q (w 0x1ad610a80648c7f 0x9fa380c5dd0e2d 0xcbc30047058656 0x14b4293885e8e9b) (w 0x216c29488b88f63 0x10941e947b18f62 0x1f2e493840e8f7b 0x1c22196c32f0659)))) (q (q (q (w 0xd1430747098f16 0x100c1ff89068c1f 0x12542498101020a 0x9ca494c1df03c6) (w 0x18ac314493b815a 0x18ae05684588c53 0xe1a324c64900a5 0x2ac139495385ee)) (q (w 0x25a612d828e92cb 0x16443b6879f11fd 0x195c03848ff889e 0x18b63c6862c8caf) (w 0x19ca4bfc4db09d9 0x143a35fc6bf0f3e 0x15fc28649a58372 0xe6c18d881a934f))) (q (q (w 0x26ee22785989363 0x113c2c849bd849e 0x23c6478874a937f 0x208a4e0c1c70b25) (w 0x17aa4e1c591089e 0x16e440b48f191e2 0x190632086e8938b 0x262a374c3450c19)) (q (w 0x127c2f449c782ba 0x272e2b786089393 0x164a4e6c44f099d 0x1c8423849cf849e) (w 0x1c8606c86438c86 0x18aa4e8c0d908e1 0x26dc22c49d38b66 0x11b44898454936f))))))) (q (q (q (q (q (q (w 0x1df24eac3e30782 0x1b1a4ebc7230f26 0x276e39489d98e86 0x11524eec11b09a1) (w 0x1d5a4efc7a712ba 0x278e3d189e18f12 0x1e8c361c7890d85 0x1c5c4f3c28d13cb)) (q (w 0x257c3be49e98696 0x257e0dc85a70a1a 0x14324f5c4871399 0x250c03849ed8372) (w 0x272e2ed89ca9287 0x26c240dc2ed1035 0x1844304833d0bbe 0x24da4d8c091011e))) (q (q (w 0xa0a4f7c5b10322 0x138428549f1817e 0x25ac39d49f38ada 0x27de2e1860893eb) (w 0x1db24fcc0c501f9 0x16443cec79d0f3e 0x18224fec60913f7 0x240c33f49ff8aea)) (q (w 0x26d439c4903800a 0x176418185ec9403 0x281650084d09407 0x130a503c15d13a2) (w 0x1d02504c05900aa 0x263c2684a0b8e86 0x283e06680f4941b 0xa3232cc65900e1)))) (q (q (q (w 0x13fa508c28f124a 0x136c2774a138a62 0x23c163893e942b 0x276c147493f8122) (w 0xa944e8834b142f 0x26bc3044a1981b2 0x28762ba83e31437 0x1c7638e895704e5)) (q (w 0x16d44abc5b70b15 0x287e03980751066 0x243c19085c10bfd 0x5c1d881f509fe) (w 0x15542a6854b081e 0x15c3d7807500b2 0x113c1f9405780e6 0x1484039c48107c6))) (q (q (w 0x1ebe29089ac80eb 0x1e8c3c487571046 0x20b42b784e11396 0x20bc2da85b71072) (w 0x1dca02bca1f00ae 0xf6423647578eea 0x15bc4fd89ca905f 0x15e02b8832921f)) (q (w 0x206e19e83451035 0x287e18585ad0bd9 0x15402c80570985 0x15e4f1860880ab) (w 0x125430680ff1035 0x1e4c3a1872f0f4e 0x113c267873b0e82 0x17e424c88230902))))) (q (q (q (q (w 0x20e42ee8621103e 0x273202cca090c36 0x1dcc4e147418902 0x15d430687a50eea) (w 0x206e2db882d0a36 0x20a440d834b1389 0x25143bf481b8bba 0x13642ba85a71362)) (q (w 0x16dc40b882d04b6 0x20542d885dd0b72 0x20a440d881f127e 0x156504805900aa) (w 0x1d8402cc9290a81 0x20e240dc7930e5e 0x1c9a02ac0550b6a 0x11b4285893f8eb2))) (q (q (w 0x26c60c88274928b 0x182a02ac0551065 0x1d6428549c38bb6 0x1b2637586c8938b) (w 0x27363ca86c3051d 0x1c1a381c7890e05 0x27143d2470793b2 0x1d2e3c4874a938b)) (q (w 0x115238cc7890e31 0x16ac1e085e9132a 0x27661278598932b 0x1822504c5d50bd1) (w 0x24fc2364a218baa 0x288e12e8270927f 0x37c32d876b0ce1 0xac2334a2580e2)))) (q (q (q (w 0x275c2364a27804e 0x254413849d78b4e 0x19563c586549453 0x28ae26c84db11b1) (w 0x28a60c88a2913dd 0x28b612e825b1101 0x28be44c8917112d 0x28c6013802b08c9)) (q (w 0x133a4c6c0391319 0x169a519c3ef07da 0xcfc146477d8efa 0x140a51ac2a304c6) (w 0x32a499c9330056 0x28de140827d0262 0x164251cc47b08a9 0x10c42364a3b8a42))) (q (q (w 0x12e40324a3d89aa 0x27143054a3f8976 0x3642428472938b 0x290e4fd88f89483) (w 0x1342522c35d0c19 0x1cf425985ed023a 0x1f41b94a478f2a 0x285c520437386ea)) (q (w 0x13421bac59f01b2 0x17c2b34a178932 0xd144414a4980c2 0x293629489ce9497) (w 0x293e26c85750a19 0x159237bc78b0ded 0x242a2b1c56300c6 0x159617982eb0252)))))) (q (q (q (q (q (w 0x17ac485c96b0edd 0x120445b4a518b26 0x1e24392847094a7 0x54c26a47258f46) (w 0x514092816494ab 0x295e0f982ea824b 0xd7a52cc57f0c11 0x15dc2bc80710dba)) (q (w 0x6ec272850c86bf 0x1e4c3c885ea8dbb 0x296e2e185ea8f23 0x211a52ec94713a1) (w 0x175c4e44a5f81b2 0x29863ce85929393 0x1bc2531c31b0bfd 0x29413946f18f1a))) (q (q (w 0x87410d828c94cb 0x1bce3c386f294cf 0x944029862f0d5d 0x18b631680048c5f) (w 0x192534c4d91189 0xe641088429025e 0xc6c2ff8601072e 0x29b64b5872294d7)) (q (w 0x15d4537c5b7118d 0x2882538c61f119a 0x113c5388a2193f6 0x187c31088cd1196) (w 0x1dd439f461f916e 0x29ce26a8a718ee6 0x15d445b844f1441 0x29ac46585b7118e)))) (q (q (q (w 0x1f3441282d10c3e 0x194230fc5b5119a 0x9ca328c0530e6e 0xc3c13948258242) (w 0x89414640ab8156 0xc3c2f64225844e 0xe8c1e44a218966 0x7da1e4c3f707f2)) (q (w 0x19540384a6b841a 0x29d60f682ea8cab 0x232230fc61f1191 0x13fa53bc8c70b6e) (w 0x29e62ab854b083e 0x187c45b852114ed 0x1d863c987608c3f 0x1d9235bc7890d6d))) (q (q (w 0xa8448d47658eea 0x28ee2278a3a94ef 0x1e943ba8773116e 0x29ee0b1839e8ee7) (w 0x184253ec79d0c15 0x16dc46385750ee6 0x187c1b388cd067a 0x15bc3d189c28c3f)) (q (w 0x187e30f88c88ee7 0xaae0ae82ab070d 0x96253fc5570a01 0x23c0924207840e) (w 0x6a601481a8824b 0xf5a0d5c0290355 0xac1ea42598056 0xe601c81c287ab))))) (q (q (q (q (w 0xf4a0b3c08f02cd 0xdc07141c38056 0x596047816481c7 0x11a0f2c1fb03c9) (w 0x23c0b44047806a 0x5a60488256811f 0x322065c0270195 0xd402440c9804e)) (q (w 0xee01d83ea806b 0x1ef2024c09308a1 0x24410340938056 0x81e163865e8123) (w 0x24b212bc62114c5 0x7c05843d38baa 0x11600e80448163 0x10a020c01d0081))) (q (q (w 0x8c1e24043803a 0xf1e01183c6878b 0x6fa1ebc03307d1 0xbc06f41bf8062) (w 0x656010819481bf 0x23e2128c08904a1 0x7c05943e98bbe 0x57e043815e8167)) (q (w 0x280a1f5c51f13dd 0x146c52744518b5a 0x1ef62ef863c8cbf 0x2882307c5df0c1d) (w 0x16b405548f98b5a 0x23de2d488f68157 0x24824eac5af13a9 0xbc49249218062)))) (q (q (q (w 0x27be2d88a28924b 0x24a21afc57506bd 0x18c400249298bc6 0x18ce31980048c63) (w 0x14a002c6350009 0x193402946358c9e 0x14e32980528c9b 0x1c2327c65b00e1)) (q (w 0x198404f40718cba 0x194e345817c813f 0x8120bec68902f9 0x1a9c102465b8d4a) (w 0x19763548228840b 0xeba114c6ab0451 0x1c4c21d43af8dda 0x19863c085a68877))) (q (q (w 0x169a344c77b0b4d 0x1e0c2d3468b8efe 0x169e3c285a68d4b 0x8a232dc7750cb5) (w 0x1dd41d742298eea 0x1a9e3a18728875f 0x10ea354c7430e65 0x1bac33b443b8e86)) (q (w 0x1aae37586d68cef 0x812329c6eb0ca5 0x1e7c39642058dd6 0x1a263cf86888daf) (w 0x1cba368c7930da1 0x1e4c0be46eb8f26 0x1bb63c9877c82fb 0x1a2a04fc789013d)))))))) (q (q (q (q (q (q (q (w 0x1e2c336468b8f12 0x1a3e3c5868e8cdb 0x199234fc78b0d3d 0x1e3438546658f1a) (w 0x191e3c386468e17 0x1b32333c7870ccd 0x1e1c31846cd8f0e 0x1c3e3b5870e8c63)) (q (w 0x18d2319c76b0c65 0x1dac32746358ed6 0x1c639b80708c9f 0x1a1a335c6df0cd5) (w 0x1b7c00246878dbe 0x14e36f8052800b 0x6201bc0370031 0x1dc00c407b80f6))) (q (q (w 0x1e603c801880ef 0x6236fc7f50031 0x200c00c47138fd6 0x1cb63f380188e53) (w 0x62397c7ef0031 0x203c00c47338ff6 0x1d0e40380188e6f 0x623b5c80b0031)) (q (w 0x3404140198ffa 0x3e0078082801b 0x112008c0110105 0xb40204045805a) (w 0xb601680428083 0x102021c0850089 0x2140164041810a 0x1160128046805b)))) (q (q (q (w 0x24201ac0250069 0xd844be40478456 0x2163e086de8107 0x1ca2048c7b70e25) (w 0x1ecc39646df8faa 0x1ca63dd872e8e27 0x1cda396c7c90e65 0x1f6c3a1472f8fc6)) (q (w 0x1cde3ef876a8e67 0x264a00cc7cd0031 0x11f44ea47438a36 0x1dd628f89ee8ed7) (w 0x24da3bdca710b31 0x120c4e8418f831e 0x1dfe4c083848efb 0xcfc15181b9051a))) (q (q (w 0x8240d4478184c6 0x574157838a8f07 0x152c10685528f0b 0xcfc15183848aa7) (w 0xaa40c882708f0f 0x84c0d5478984ba 0x1e2e05f828104fe 0x15a23c1c1810f05)) (q (w 0x213a2b4c54b0aa6 0x17642f4478d8906 0x1e2e009878a8f27 0x1e7e232813308c1) (w 0x2292046c08d0069 0x13123efc5d90baa 0xa02262c4c900fe 0x2692264c029004e))))) (q (q (q (q (w 0x21a446f889309b2 0xfc1fb47e791ae 0x1c5c44047eb889e 0x25fc46b47ef912a) (w 0x15b429f47f591c6 0x18f44e5888c8ff7 0x183431e8a4a8ffb 0xd141aa88829007)) (q (w 0x1fbe40187ee900f 0x134a401c4e1134d 0x18f4446480b82ba 0x18f4473480f913e) (w 0x14124bec88f1142 0xca413f498187a2 0x111c32b4993818e 0x5640aa89a5889a))) (q (q (w 0x20c442784d1099e 0x15924d3c7d9100a 0x98c14649d583e6 0x280e2ef87ee93df) (w 0x1fba3c4c2f70f11 0xb7c24a4a218bba 0x292e38584049453 0x25ee1a2897b0f11)) (q (w 0x124c26e84db0809 0x104c35986d70d12 0x1c2c17a832d1446 0x26240a988f30732) (w 0xd6412e84cf09a2 0x288a527c60d06ae 0x1cec35b86eb1452 0x28a63068a4f0e7a)))) (q (q (q (w 0x125422c87190e61 0x1a140af81170236 0x133c26889890c9e 0x10e447a4a4f8936) (w 0x137426f84950132 0x1a2c375845908da 0x1cf439d87190f5a 0xd5c51482ad149e)) (q (w 0x644306860906b2 0x28a64bd825d0936 0x40c531c67f02bd 0x26408c80ad0c52) (w 0x137426f849509a2 0x2a0e17f89069503 0x2b413a895908b1 0x28a414d82bd109e))) (q (q (w 0x20cc3ed87d912fa 0x126c0c88831100a 0x22844bd88b104ba 0x282c540845892b3) (w 0x1e9c38c868b0dd6 0x25ec4ac87a30f42 0x239443d849b04ba 0x219440288d31142)) (q (w 0x239c2ee88c90fb2 0x18c4386495991d6 0x136428f895e92fb 0x16f42dd888f11b6) (w 0x228443d85e504ba 0x18642b5886511a6 0xf0c22a495992b2 0x1437e4a298956)))))) (q (q (q (q (q (w 0xcc21a8a8187ae 0x10143878684950b 0x13442178a8782be 0x11b44da8739099e) (w 0x2b40548103150a 0x136c1e083c3015e 0x124c26c84dd09be 0x115422c8789092a)) (q (w 0x261c37586ed12ce 0x2a2624d825d12aa 0x57c31ac6350d09 0x105405682ff1517) (w 0x11643c48a230202 0x257435e84950926 0x1a2c35285a70e62 0x2a36045819104ba))) (q (q (w 0x11641e080a91501 0x137426c803308aa 0x10545414a8189be 0x124c5118101020a) (w 0x1c7c36b86bd092a 0x137426f8a810e2a 0x10c40198191151a 0x26ac06f4a838116)) (q (w 0x4ec080810502be 0x1c64540868a9357 0xab44d584950e62 0x4ec541829f0552) (w 0x133c268843109ea 0x1c8c39d846d08e2 0x2a0e12e849b1512 0x18f4544c6ed0f41)))) (q (q (q (w 0x2a0a547c4d9151b 0x16e442b4a9188f6 0x216a549c7a10c7a 0x2a4c4aa84550782) (w 0x2a44434849b08f6 0x2a4e2dc88889523 0x289254ac7a10c7a 0x183431e8a2586ae)) (q (w 0xfb42678739129e 0x2a5e2368471086a 0x18341ab8345149d 0x1a9c4da87a70e72) (w 0x2a6e27283d69533 0xf1c37786f70c52 0x2a5c54fc435153b 0x40c20b8a9908da))) (q (q (w 0x124c1d380ad0152 0x1bb422a8459092a 0x11ec54a89550dd6 0x1ffc41388d70936) (w 0x209e12e8a910f9e 0x23f2548c5b9110d 0x2a562fe8601065e 0x101429583bf09e1)) (q (w 0x221a295c435150a 0x16dc2dc88c7151e 0x97441388cd118a 0x2a3e2dc886a904f) (w 0x2a863d08a998c7a 0x2a8e26c84df1509 0x2a14326851f031d 0x2a8c37682690c62))))) (q (q (q (q (w 0x137c3164aa58e92 0xb8421b88f30dda 0x1e9c306860906ae 0x414552846d0d4e) (w 0xf0c1dd81030202 0x115424a84930782 0x11ec55089550dd6 0x1ee43f688130936)) (q (w 0x21fc439885510ea 0x196a170c5e5104e 0xbd411e840503c2 0x1c2432a864b0752) (w 0x1a042378399073a 0x10bc0af89ab0cfe 0x133c2688153082a 0x40408187230e76))) (q (q (w 0x26c08b810688df 0x1c6451741178276 0x19f408b84950e62 0x10c409d82270c9e) (w 0x133c268860d0c12 0x1cec3d0846d08e2 0x126c40c87f30e46 0x45e44c847b0bba)) (q (w 0x126c08b8955145d 0x45e44c88a51136 0x1d7c02c42e185c2 0x16d417040598dae) (w 0x10d454042e192b2 0x259c236849b0926 0x1c643d6868b0dd6 0x97432dc7a30f42)))) (q (q (q (w 0x183454188688ebf 0x25c552475f8ebe 0xf041e183bb0236 0x11b4238849309a2) (w 0x1bac505845508b2 0x1e843d387190f5a 0x204c306849b0f46 0x21fc42a87b90fda)) (q (w 0x2a7a3afc47b0ebe 0x133c20b83ed0152 0x116423683ab0926 0x1a2c3758a0b08aa) (w 0x1e843d387190f5a 0x97430687f38f46 0x21d446b849b08f6 0x17943af87cf0ffe))) (q (q (w 0x1a2c26c8a6e8ebf 0x21cc306825d0f46 0x17943af88cd118a 0x215412e86ec8ebf) (w 0x22c0198aa51546 0x25c1d484170782 0x115426784d10236 0x259c24d84590926)) (q (w 0x11b423888c90dd6 0x1c643d68a0b11a6 0x18343d187a10f4e 0x17943af88eb11ce) (w 0x106c54e4117822e 0x116422a80a907da 0x1bd23afc3ab0862 0x1e023ffc3c7000a))))))) (q (q (q (q (q (q (w 0x2a0c4324819849e 0x209e47588c910f6 0x234a44dc75f099d 0x209e2f285b5104e) (w 0x209c4acc5b51141 0x45e170833d022e 0x12e447e832d0bfd 0x1352170ca950976)) (q (w 0xf5a413c08b010e 0xd5c30484391286 0x205c17049438066 0x288440788178f7e) (w 0x22d2407c2dd06aa 0x224c54a8967867e 0x203c3f1883911c6 0x136c2f284990b72))) (q (q (w 0x1d044a1480f8f42 0x18b404d84949357 0xd0435988f30dae 0x238c17088b50f12) (w 0x10c44d587e31072 0x50c413880f099e 0x11b4238803309ea 0x1794391873b0f42)) (q (w 0x136c26f84dd09b2 0x26ae1708a2a901f 0xb7c0af82ad1445 0x201c40b888c945f) (w 0x29be2dc881786aa 0x20e447182e11169 0x1e245378a838fc6 0x203e26d880f130e)))) (q (q (q (w 0x203c54ec5b711b9 0xab4059480f89b2 0xbfc13b8a23012e 0x974250849d0c92) (w 0x13440808a2e953f 0x19a43428a9f092a 0x182421c864f0caa 0x50c413803306ae)) (q (w 0xbfc333864c945f 0x36c51182750166 0x16e4449829f13a2 0x64412e84a1093a) (w 0xa7c2374aa189ea 0x9dc51180e70536 0x125424984d105be 0x1e24413819104ba))) (q (q (w 0x13d451788b51542 0xcc413878908e2 0x1acc35386a90f42 0x1bb433089d70e72) (w 0x179440786890d4a 0x11be0c8825d08a6 0x16dc513882d1355 0x19bc06f480f89b2)) (q (w 0xa7c15681030c5a 0x9dc51182e5012e 0xcc27a860105ea 0x1eb4368846d08e2) (w 0x18343d187a10d6e 0x137c26e819104ba 0x2a9612783848cdf 0xaa417b89870dc6))))) (q (q (q (q (w 0x136c3378a830f12 0x126426c8a9d0cdf 0x11c43068aa0954f 0x1acc35387a1104e) (w 0x1a2435286ed0e72 0x2a8612e8453154e 0x13d4082897d0a55 0x11c424a84930066)) (q (w 0x1d2c3d686eb08da 0x137426c87a30f42 0x1542295c4db09be 0x1b5c105849307f6) (w 0x1e2447e86b30bfe 0x1f8c54188e3147e 0x12ec02a852b0c1a 0x19be0c884db0cde))) (q (q (w 0x224c11281af0cb9 0xafc11e86550c52 0xe641cd86490536 0x24a417182f505fe) (w 0x40408283a91506 0x54c09d88b509ea 0x124c3068431082a 0x13443c48471092a)) (q (w 0x1b4c0198827099e 0x1a9c35486c10f42 0x1a2c4eb87390d66 0x19bc34486a50dda) (w 0x14ac345465d84ba 0x1974474860d0f46 0x17940c8846f1542 0x16dc430446f84ba)))) (q (q (q (w 0x218a337c4d90cbb 0xd1442c82e11396 0x19bc37687a10c1a 0x219c4bec8110f6e) (w 0x179412e846f10d2 0x10e4110865888df 0x40c0828a4d0c62 0x180417a82e505c6)) (q (w 0x88640987ed0f72 0x105421cc105120d 0x133c24a815b03f2 0x126450b8a3f0926) (w 0x1d5c505846d0442 0x1e9c3d686d10dd6 0x18343d187a10f4a 0x21e4170886f068a))) (q (q (w 0x169426e84df09b6 0x1fb440a87b90f76 0xd5454742219026 0x1a2c1318a8e942f) (w 0x285c3068a8f8f46 0x21fc42a887d0442 0xdca237c5e508de 0x14ac24c880f0b72)) (q (w 0x64419e82dd0c1a 0x18c435081e686e7 0xe1408282430492 0x1b3c37182e505c6) (w 0xaa417b86b3130e 0x1f844068a830f12 0x137412e833d06e6 0xdce33784db09be)))))) (q (q (q (q (q (w 0x21a42db83eb11bd 0x1bb43a387a10c1a 0xcf412e83730d12 0x18341108a8e86e7) (w 0xcf41b9887f10aa 0x1a2c26c8a9c8443 0x23a412e860d0f46 0x11bc19e822110fa)) (q (w 0x16dc44542218bca 0x18f430488170afe 0x26aa1b9c5e50c1a 0x203c02a85b71462) (w 0xdcc3d1868b114e 0x9742f2897b0b72 0x25f443440559186 0x179412e848100aa))) (q (q (w 0x1204438405588f2 0x1204460405580aa 0x19a202ac22100aa 0x11c2110c0b30c66) (w 0xb844704373945e 0x136c237c7db1066 0x239c432897b1162 0xdcc4eb452b8bca)) (q (w 0x1a9c34486b30e72 0x18341a286a50d52 0xdce12e86ed0f42 0xdcc334c481117d) (w 0x219422981910fb2 0xd5c32b466f91ce 0x14ac33746cf86b2 0x154472887b0bca)))) (q (q (q (w 0x15626282dd022e 0x22ac17089cb11a1 0x1f44414860d068a 0x19be2db88ce8a57) (w 0x20a417088d109c2 0xa34549480f8fa2 0xbdc5118385038e 0x203c45583450552)) (q (w 0x1adc361868b0c82 0x234c29587a30f52 0x217c43a88d704ba 0xb7408b805511aa) (w 0x11ba02ac4c50bca 0x18341a288b11396 0x1bb4262c7a1022f 0x45a295c25d0bca))) (q (q (w 0x26fc45f41178bca 0x205e1e783b2901f 0xd54414c5bf111d 0x235629689be90bf) (w 0x28f4267811f02bd 0x6d43418659088e 0x37406d828d0c62 0x16fc447829f13a2)) (q (w 0x1b0c12e847110be 0x1e9c50587a30f5a 0x236c41888050fb2 0x138427384e90cd2) (w 0x79a341c8b108de 0x198c34f862909ce 0x5bc0c682430166 0x288c1c28101020a))))) (q (q (q (q (w 0xaac13982e505c6 0x1a0c1a282a905ee 0x97422987d9100a 0x190426286d1130e) (w 0x14ac2f281170f52 0x634324411790ca 0x1d04250849d153e 0x18a437e866307ae)) (q (w 0x45c473416f800a 0x236208bc8e510f6 0x1f5441688ad05c2 0x16dc4e58575098b) (w 0x97437687a10c12 0x1a0e537860c8a57 0x22f43e4882305c1 0x131242fc8a70dfb))) (q (q (w 0x11b442f83e30b6e 0x131634187a30f5a 0x1e943ab88d51175 0x14ac27089cb0ade) (w 0x882262c4c50b6e 0x25c01983ab0202 0xb941558021030e 0x288c139846d08e2)) (q (w 0x1eb434586d10c82 0x1e8c3d087a90d6e 0xd1415482f70c1a 0x88612e8453098a) (w 0x1bb4262c7a10c11 0x1974295c4e10afe 0x1edc40882e110c6 0x37c14e82728cbb)))) (q (q (q (w 0x18cc33186710166 0x40c08081050c52 0xb9415583ab02f6 0x1904236847105c6) (w 0x1adc3d6868b0da2 0x18343d187a10f52 0x197442c834505ee 0x114c11087b50fd2)) (q (w 0xd54147417b84ba 0x5ee2f2817a8443 0x197615482f71549 0x14bc45d4671868a) (w 0xb4c2db884a8d07 0x1bf429586830ba6 0x93c15483848dfb 0x18343d4864110b6))) (q (q (w 0x1bf4453834505ee 0x1ad237ec25d0bca 0x140c27f879f0abe 0x120424186fc8d6b) (w 0x25120bdc17b08f2 0x1ede27086fd87c6 0x98c29585b710ed 0xb8443c85b910d6)) (q (w 0x21c2408c8150f76 0x2056297887707c6 0x6e413182a30519 0x16dc2dc887710d6) (w 0xd1430687a30d86 0x27ba408c81110de 0x204442a485f93ca 0x17f20bdc5e502f6))))))))) (q (q (q (q (q (q (q (q (w 0x238c3a085550932 0x275c4da84e10e72 0x237c46183e308da 0x84c51f48118a5e) (w 0x155428085fd0bfe 0x23561f188c290c7 0x238c4bec4e113ae 0x20442db88df10c6)) (q (w 0x26ae12e88390fc6 0x26ac4f7c4811185 0x5ee2f2817b10fe 0x217a4d5ca1d1181) (w 0x18f41aa829f0372 0x285e32087a890bf 0x16e4448885f1539 0x5ec43e886711d2))) (q (q (w 0x45e02a85e5022e 0x2b40548103152d 0x116422a84950926 0x1cec38c87ad0dd6) (w 0x200424d89eb0e7a 0x14bc46386831056 0x1a2c505889a82f7 0x1a0e3d187a70e32)) (q (w 0x22dc24d85750c12 0x1162517c03307c6 0x1e9c4ff4a318936 0x13d45174a6f8d4e) (w 0x5ec537846d08e2 0x18220bdc25d09d6 0x11ec5294947928e 0x294e5008740945f)))) (q (q (q (w 0x2054438849b08da 0x5ee517817b10e6 0x18f440ac5b91115 0x231c24d868314df) (w 0x13d42db803304ba 0x1a0e275846d08e2 0x1a9c3d385b714dd 0x12fa341c5e50d06)) (q (w 0x13fc2128a6f826a 0x2a0e2aa85fd0bfe 0x1a0c2958a1d1179 0x28bc12e8a830bca) (w 0x2c433586f48d07 0x4041f680e7078e 0x134404b83a307fe 0x11c42498495099e))) (q (q (w 0x282c22c845508da 0x1e9c38c87ad0dd6 0x126c54c87a30f42 0x1a0c43c887308f6) (w 0x13ac2f2817b1506 0x15d44c889ea8163 0x1cc449482e282f7 0x16dc46f43ed8da6)) (q (w 0x2a0c471897d0cd7 0x21fc23d825d1022 0x2c62f280b1119a 0x17f42ff892714dd) (w 0x2382341c5550a96 0x15ac34188118ade 0x126c44d46838c12 0x11c401984f51192))))) (q (q (q (q (w 0x1eb43458a0b08da 0x1a0c3d187a70e32 0x23ac43d825d09d6 0x2c447385e50162) (w 0x1a0e23d87f28163 0x18f444885b911c9 0x23a424d825d0d06 0x232c43e88090fba)) (q (w 0x15427581170162 0x8413a40558bca 0x1c2432440b1803e 0x10542178101080a) (w 0x124c24a852b09c6 0x10fc3e541178d16 0x14142a68551079e 0x15842ff82130416))) (q (q (w 0x1f2e0dc88028e13 0x15543848a3f0bf9 0x1fce12787848e13 0x6a237bc6f70ddd) (w 0x6a628184ff042a 0x1274224c449099d 0x6dc0d988f49137 0x264627386ec92fb)) (q (w 0x1e1c42982c11125 0x200432b4a8f8f0a 0x15bc2c8482b9056 0x113c4874a93889e) (w 0x18ae244862a921f 0x2a5e227848b099d 0x57a54ec487114d 0x14bc28149039206)))) (q (q (q (w 0x1012550c3b5153f 0x57c2698415085e 0x18b400286810e22 0xeb44bd84db09be) (w 0x63411f820492f7 0x18a432488f305fe 0x13a41ff84010c5a 0x1e8437587a91252)) (q (w 0x256c3154205875a 0xb7c139423f815a 0x1c7c36b86bd092a 0xab4056862b0e2a) (w 0x241a16fc49b04ba 0x40408283ad082a 0x1cec24a8493099e 0x1c544aa86d70d12))) (q (q (w 0x8fc3158187031a 0x8fe24d825d0912 0x17fa4adc6ab0f51 0x11342c84aa591fa) (w 0x2aa601f83f8954f 0x9ca0a5c14b0735 0x2aae12e8301015e 0x2ab617b8157070d)) (q (w 0x164c2c882451349 0x209c54584d0955f 0xbfc0c68a229563 0xb4c15f883e9567) (w 0x2ad62b788ae857f 0x1f442aa856f0fad 0x2ae62ba88ac956f 0x2ad63e288fd1569)))))) (q (q (q (q (q (w 0xb924c4c989099d 0x192c31682ff0136 0x1d1c2774abb84ba 0xcfc4494abd8d12) (w 0xb40e64abf916a 0x193431486470366 0x2b0605780a90c92 0x18b2512c3591449)) (q (w 0x21da561c4df09ba 0x4540af4ac58aea 0x1954107867f0672 0x54c2198399073a) (w 0x83e2688609099e 0x267a19cc5b9107d 0x1d64330439d935e 0x20fe05484588867))) (q (q (w 0x118a4cfc15f1479 0x26c2384a3d94ca 0x2acc0c389068137 0x16e43f84a659446) (w 0x2b1e04b84708fe3 0x1342224c4b10891 0x2b2e3cc8ac99416 0x2ae47c89990155)) (q (w 0x13ca4ccc00f0e65 0x23d2279c4d90a3e 0x61c0548437075a 0x9cc30484930d16) (w 0x1adc36b894f1446 0x1e3c3ec88051062 0xc0c25684510f2a 0x23241ab835904ba)))) (q (q (q (w 0x2b3e20b8a38959b 0x1c4402987e50009 0x14ec1d68acf080a 0x1824249868b086e) (w 0x2acc13981870152 0x253c0588a231556 0x1e3c38c86b70dae 0xc0c25684510f2a)) (q (w 0xd545668a9104ba 0x11444bc878e800b 0x16002853b893e 0x130c046812f01f9) (w 0x1f962318465084a 0x213c15e820f08f2 0x22c44478831100a 0x192c20a8492857b))) (q (q (w 0x10564c484cf11e6 0xaf407280ab0f1a 0x9cc05288051062 0x253c50580b11566) (w 0x1e3c3cc86b70dae 0xb7424f84510f2a 0x1412e83030bce 0xd5c1aa8359067a)) (q (w 0x46c53142bd868a 0x209c4c484d10caa 0x288415f87e48237 0x46c23c83390b72) (w 0x2942f382dd0fe2 0x1e64505878f129e 0xcc23a42bf88a2 0x209c268841501ce))))) (q (q (q (q (w 0x105604589a48673 0x122c07687f909a6 0x282c15f80ab0672 0x1e643d686d7129e) (w 0x127c22887950f1e 0xc0c0588ab304e6 0xd5c1aa835904ba 0x1600282bd068a)) (q (w 0x1435e879b1391 0xb7402a87df0a76 0x13440738470800b 0x215c2dc88648157) (w 0x14076c53b06aa 0x1602a82dd0fbe 0x1344267841b150d 0x2a6c23b42bd88aa))) (q (q (w 0x1964512862d0df6 0x10dc1d6810511e6 0x12043458493092a 0x253c5058609041e) (w 0x1e3c3cc87ad0dae 0x20c445884510f2a 0x179c24f87d9100a 0xcf412e82dd0fbe)) (q (w 0xab402a835706b2 0x1414d82a9053e 0x16e41078806857f 0xcf42f382dd104e) (w 0x1e3c4a7835706b2 0x83e22887991416 0x83c2dc84811109 0x1f7c15f87f1093e)))) (q (q (q (w 0xa7c14d82dd00aa 0x1600282ad0552 0x1416e87df0a75 0x1543ef80ed00aa) (w 0x13a4314400585ba 0x10bc33f82bd01db 0xeb426884cf02be 0xaf63a088c2841f)) (q (w 0x127c22887991416 0x57a002c055000a 0x5741c342bf8276 0x1e844b589c88673) (w 0x886131822088eb 0x1f961ac835711e5 0x127c43d86391531 0x1543ef800510fe))) (q (q (w 0x1041fb400585ba 0x974180896480ab 0x25962aa85048fe3 0x250a510c18704e9) (w 0x11b426a83ab089e 0x1aec4da86891416 0x15d430683590d66 0x1352531c5df0c12)) (q (w 0x2092543c15f134a 0x155430148258602 0xe9c20b84049523 0x1a2c37584550926) (w 0x293c39e873b0e32 0x1f9438588eb149f 0x201441889cb0af6 0xd5c1ac860904ba))))))) (q (q (q (q (q (q (w 0x126c2ef860d068a 0xb7c3064a999192 0x219454c88c90bbe 0x209612e88249533) (w 0x32609380a10191 0x2a6e0af864f0d09 0x250c20b852d1551 0x1bac23684930756)) (q (w 0x1cec38187ad0d16 0x192c24e89a70e7a 0x1f641ab8359134a 0x18242bd87e50aea) (w 0x177c30688051062 0x1fc2566c0e50f1a 0x56612e815914c6 0xeac4a180e903a1))) (q (q (w 0x1a6c4da846d08e2 0xdcc35c86b314c6 0x2b340c6824b1566 0xd6412e878d02b2) (w 0x15d441887d90c1a 0xab407285df0c12 0x2892074c86508a6 0x1bac24a8471020a)) (q (w 0x1cf439d849d0f5a 0xd142ef8a870c96 0xd5c32786850fca 0x1aac173415986b2) (w 0x12542a6873503b6 0x1284180810111fa 0x125a0e8c25d022a 0x2b1c20287230dd6)))) (q (q (q (w 0x9dc0598003020a 0x298c02882ff031a 0x272c31e825d02b2 0x57c3f2870b0cca) (w 0x15ec3278685068a 0x18341ac83570c12 0x74433480038bbe 0x20c44e588e101d2)) (q (w 0x1f643ed8833100a 0x18242b5886511ca 0x3a654c84530bbe 0x56624a8419092d) (w 0x23820c6c1010929 0x277413942e78aaa 0x1adc12e8301104a 0xbfe3d38a0b0f46))) (q (q (w 0x113c3a0811f09a9 0xaaa180c481023f 0x22fa155c34505ee 0x288431443738a5a) (w 0x127426a864901ce 0x1e8c35b89a7134a 0x20143ec87a71416 0x39e15680e51062)) (q (w 0x5bc0c381af0395 0xeac073806f048a 0x1bb423680d301ae 0x1e8412e878d08e2) (w 0x1e9c50587ad0d32 0x39441888050fb2 0x1adc1568ab30fe2 0x2944d8406f8f46))))) (q (q (q (q (w 0x126437984670792 0x2aa4267864d076a 0x1adc01f844f1136 0x1e9c50587a30e06) (w 0x1ba0b7c2ad08a6 0x114c2ef850706e6 0x11342cb406f90ca 0x39c31482450c92)) (q (w 0x34c06b84e509c6 0x1e843c684710dda 0x1e943ab87a30f5a 0x39441888050fb2) (w 0x1bc46d85750a46 0x97415687f11566 0x21943d186b70bbe 0x57c226863480df))) (q (q (w 0x39e26884cf0276 0x1e8c3d6806d133d 0x1352036c7a71416 0x1b41eb844f057e) (w 0x127432586810df2 0x1adc55982ff01ce 0x11b423887a71416 0x2aea036c7a30f5a)) (q (w 0x195406f83570002 0x57c33f86810cda 0x47c1ef84d50276 0xa7c45f844f1136) (w 0x11c423683ab00da 0x282c36887a30f5a 0x20c440287d90f4e 0x1e8412e86ed0a0e)))) (q (q (q (w 0x136c46940018bbe 0x12840c6406d91c2 0xdec334800081cf 0x1bc43280050c4e) (w 0x40c48184d28003 0x45c27284e3020a 0x177c37680e7092a 0x282c3d086eb0f46)) (q (w 0xd6417241178f4e 0x18a417a8105155e 0x127446986491522 0x136427284e30932) (w 0x1bb4073811711c2 0xdec29185750a56 0x1bac36885df0c4e 0x23943d287570f42))) (q (q (w 0x45e41888050fb2 0x148c2ba824b0b25 0x1bc00088db022e 0x1d5c12e800510ca) (w 0x28e2000c0e90f4a 0x15443c18505076a 0x25ec47088d30aaa 0xfec0828103040a)) (q (w 0x8fc3768493092a 0x177c12e8aab0936 0x1bac3d186b70e32 0x21943d38a0b0f42) (w 0x20c440287d911ca 0x1be00080e91192 0x154208bc9eb117d 0x83a0c6c5050f06)))))) (q (q (q (q (q (w 0x124c24a883f0206 0x97424d86ed01ce 0x1bac3d187190bbe 0x1f643d38a0b0f42) (w 0xab446488eb100a 0x4432806f0552 0x179c311400181d2 0x3f2000c001000a)) (q (w 0x113c554406f811a 0x6be2ef860c81d3 0x18840d785b9100d 0x226c0aa8656835f) (w 0x122c227820589aa 0x20742bd857d114e 0x23ca107c6210fee 0x554325824507be))) (q (q (w 0x135444d83f70b2e 0x122c01f844f0a5a 0x1e943ab8703114e 0x97405887a71416) (w 0x1e8c35b8ab30fe2 0xaac3fb881d055a 0xaac10787a90c82 0x190405887f11566)) (q (w 0x1e9c3d486b71416 0x97415681af0f46 0x2c600280010c42 0x229c24081d10005) (w 0x18244e5856b115e 0x1f1440f881d0fee 0x2c422985df0f86 0x1ba400280010c42)))) (q (q (q (w 0x26440f340b18bbe 0x2cc331869f0c52 0x6be2db88ac82ab 0x177c2dc888310be) (w 0x1ea432086710c42 0x2c600080050162 0x177c31e85b91121 0x122c296816e83a3)) (q (w 0x1adc3f88ab31182 0x97415681d10f46 0x1ce20b7c7dd106a 0xc073811f0dae) (w 0x114c2ef88c10902 0x5bc3ee88351012 0x3ea001c0010162 0x120423884d5019a))) (q (q (w 0x23446080fb889e 0x1e8c3d387ad1416 0x214424682d30006 0xe058800102de) (w 0x404082824302a9 0xb941558385030e 0x288c1398ab305c6 0x1ea435b86d10c82)) (q (w 0xaa430687a30f42 0xc459834505ee 0x114c05888090fba 0x293a001c5df04ba) (w 0x15ec479870b153a 0x272c1ac835705be 0x177c12e860d0c12 0x2c624d87f7103a))))) (q (q (q (q (w 0x282c0b7c9eb114d 0x22a424d80b10f4e 0xe144bc86e08163 0xd1417b82a9049e) (w 0x2c62ef86210162 0x1c4452784871181 0xd5c16f857b0c6e 0x183430489cb06b2)) (q (w 0x20d440485df04ba 0x23020e8c49b06f6 0x7443d38a0b13d6 0x2c446586250936) (w 0xe00080050006 0x87c0b981fd02a9 0xa744f48a2304e6 0xb94082810105c6))) (q (q (w 0x177c17b83450da2 0x3ec42d40b184ba 0x2c442b82c1011a 0x1904155883b091a) (w 0x1ea435b87ad1416 0x18343d187a10f4e 0xd143f487b50bbe 0x4433862110b2)) (q (w 0x2c62298003000a 0x282c24d89eb10b5 0xd142ef860d0f4e 0x2c442e862110b2) (w 0x4002800310ce 0x2c62db88148007 0x114207dc9b50dfd 0x15d40584155893e)))) (q (q (q (w 0x7462ef863d0c12 0x1e840f3c96b02a9 0xd5429d41d183a2 0x40e8800283fb) (w 0xe156893a8003 0x177c0e8ca5b0c19 0x3a4461420f8606 0xf6c23640e9876a)) (q (w 0x134211fc629043f 0x18c2090c15b0242 0x1934344824589ce 0xaaa156c4ab0557) (w 0xaae15684cf089a 0x239a156c8ef0385 0x138433542bf8002 0xb7e12e85e30d12))) (q (q (w 0x14b4372870301d1 0x123446188530f0a 0x3a6127846708c6 0x214c0a9848d00dd) (w 0x1b843c2838b151e 0x93c2aa88e305be 0x21a41548273014a 0x188445a82f704ba)) (q (w 0xb7e07d83f280df 0x113428c877b099d 0xeb40828a650a02 0x1b5c2498689092a) (w 0x416511818504ba 0x11340ab83410cad 0x133c2688385088e 0xbdc08287390dc2)))))))) (q (q (q (q (q (q (q (w 0x4161548ab3049e 0x4841c586410e89 0x12642f2810502b6 0x9cc052806f01d2) (w 0x20dc40687e104ba 0x22d412782a905ee 0x224a037c8690c42 0x261c37187870b72)) (q (w 0x22d412782f700de 0x3f2037c8690c42 0x2a3c4298153006a 0x21a441c87850716) (w 0x1be4f7806e806b 0x1bb4391823f1185 0x12ac3248a6509ce 0x2acc41b880d0fc2))) (q (q (w 0x97413980a91556 0xaa417b8a23030e 0x1152074c5e310d2 0x138438c88df1542) (w 0x1f8415586890e7a 0x230a082c837101a 0x3a4082873913d6 0x6140548ab30bc6)) (q (w 0x9741398a23030e 0x21a41548aab05ee 0x113c5058a5481d3 0x23446186e701fa) (w 0x14042e685cf006a 0x93c07488e30aaa 0x1bc466800310a6 0x61412e8273014a)))) (q (q (q (w 0x22d415482f71446 0x233423d88690c42 0xf8c335400380de 0x26d4461848708da) (w 0x1bc46680030d66 0xd6323864c8007 0x33423884cd0b31 0x6b4449833d0532)) (q (w 0x1e1c1c58a8f070a 0x1a6c4da86e30396 0x1ae435989870eae 0x235c0c887890a52) (w 0x93c15482f70006 0xe4348621116a 0x26ea037c47b1199 0xc15f40e98a5a))) (q (q (w 0xe000800511d2 0x1e64505849f0579 0xc3ef83030bd6 0xce2000c2dd0002) (w 0x6cc2864003868a 0x443d410589ca 0xabc0ae83888243 0x93c07488708367)) (q (w 0x18343d2875710aa 0x188443783450bbe 0x21fc002887d0242 0x2ac22c40058002) (w 0x2ae38c87ad1416 0x3a632f89c1126d 0x1b3a11fc3050bd5 0x8fc3c984b10966))))) (q (q (q (q (w 0x204c2bd85df0f72 0x92c2cc423f8fda 0x47c22486cf0497 0x1e5c3cc87571416) (w 0x1fb43dc8481047e 0x15ec227852d1026 0x21fc42a800510e2 0x14b42ef89fd0002)) (q (w 0x21fc42a8871089e 0x127c3a0411f8002 0x18343d38a0b10e2 0x443f811f0bbe) (w 0x12044cb4001800a 0x47e27086ec800b 0xb632a86450059 0x8fe019802f08e5))) (q (q (w 0x25b2155c76f0b21 0x15f430542bd8abe 0x22c0448596857f 0xc1648e866085ff) (w 0x14a41abc1911429 0xf264ae86a486b3 0x12863c786d70925 0x12c62bd83df1435)) (q (w 0x12ce013802b08d1 0x237c266c4e11211 0x264c49a44e791c6 0x119409a89708c6b) (w 0x984139463788c6 0x88c148463d814e 0xf4c0ca4223851e 0x1944357868d04a2)))) (q (q (q (w 0x107410d81230c96 0xbfc2c9820302da 0x197c07485e90bd6 0x1d5c49b84ed0d26) (w 0x1e943a589e112d6 0x17542d487a30f42 0x18242ba851b09b2 0x17aa074c5d50aea)) (q (w 0x6562d48123861a 0x13b2101c18b1209 0x105c1e243d3860a 0x1a062d282708ccb) (w 0xa3c11183490ca9 0x136c18283568d0b 0x694280468d8b62 0xbc411a8a6a8d27))) (q (q (w 0x6e44b046af85da 0x21a444983570dc3 0xb3416a82c110fe 0xb062b6851b09b6) (w 0xcfc47b80d91399 0xb4416a88b510a6 0xa6c181877510d2 0x98c2ec85b711be)) (q (w 0x2062181c5b91126 0x22d4434835785fa 0xc0c43f82c70596 0x16dc46f85b91126) (w 0xa340a1835e8607 0x240428682910287 0x6e43a3830b0ea6 0x146c26c83eb0eea)))))) (q (q (q (q (q (w 0x118c466435f84b6 0x17cc05280ad0932 0x247435e879704e6 0x26d44a046f38ea2) (w 0x9cc32486b30d0a 0x233423f80ad096e 0x17cc24c841d08c2 0x36441b880d0fc2)) (q (w 0x13b41da89370326 0x136412d830b0de6 0x233225bc5b10a36 0x1be605280ad08ca) (w 0x1adc4808795096d 0xed437c82730d66 0x214c18586f309da 0x21a416882d5116a))) (q (q (w 0x20dc406830306be 0x146c26c85cb0536 0x96c2d885b711be 0xbca181c5b91126) (w 0x32451f82ed0416 0x11ca1afc46508c2 0x11fc35989b511aa 0xb440c88868896f)) (q (w 0xc2c28188b511ae 0xa6c13a8273030a 0x16e4449825b0b92 0x82c19d46f38b5a) (w 0x2292381c2ed05e6 0xb4438188b5067e 0x6e419e80c910d2 0xa4414784650f3e)))) (q (q (q (w 0x1acc25b8901119a 0x237c14d88e90de6 0x36412d826b0b6e 0x214c37c85b91126) (w 0x140c46b46f38b96 0x9bc2d881850e07 0xa3c360898704e6 0x1c4612d833f05ee)) (q (w 0x16cc46b86b51199 0x1ad641c87e30b62 0x28fc064820d05e1 0x18ac46640c988ca) (w 0x17fc30084990192 0x25544c3827305ea 0x1be413588390fc6 0xdf4139473590a6))) (q (q (w 0x233423f84b701de 0x1b04147833d06be 0x1c4445287350cea 0x1f8c42980d90df2) (w 0x1ad412d826b1072 0x6140c8870286bf 0x1e0c09582f0896f 0x230a33ac503057a)) (q (w 0x1d3c344895d1232 0x235c26c83eb0e8e 0x20e43f188690cea 0x224c12d826b11be) (w 0xd7c45a46f98932 0x172c14d82d105aa 0x16e444985c90b8a 0x238a1afc5b711be))))) (q (q (q (q (w 0x1e7c0648aa50582 0x1be433a88cd11ae 0x16e441c87e30c02 0x9ac2db88df0b8a) (w 0xd7c2e585c90d6a 0x1dd415e88d68193 0x1f8c06482f5064a 0x16dc46f829b1072)) (q (w 0x21a42dc889304b6 0x92456040c986be 0x1dac0e584590776 0x1a6c4ae847b1472) (w 0x1ae435d88cd0826 0x28fc03280e50a3e 0x22d416b88d704e2 0xbd419183250932))) (q (q (w 0x17fc2fe825709fe 0x20343f187e10192 0x171414d8839106e 0x172c35a825b04d6) (w 0x237c2dc88930372 0xd7c43484b70b6e 0x23543f340c98b92 0x9c428f86b90eb2)) (q (w 0x17fc27f82f511ae 0x12dc46f889304b6 0xcbc4b3424990d2 0x235c48082bd051a) (w 0xbd413887750d66 0x6e412d88390fc6 0x15b43aa850c8583 0x179427086ed0a46)))) (q (q (q (w 0x214a16bc94911c6 0x2404169829101b2 0xfac17b8747116a 0xb0416b88d70eea) (w 0x12dc06488a50492 0x1ad41af88690372 0x17242e285cb0536 0x224c12d85b711be)) (q (w 0x4a419d40c98b72 0x6743c182eb05e6 0x235a094c5030352 0xcfc45281290eea) (w 0x1acc480828d067a 0x6e425b830b04e2 0xb541698869116a 0x32447486f30b5a))) (q (q (w 0x16dc46f85c90536 0x16e4449825b04d6 0x37406c802c8193 0x7341f183e7044a) (w 0x1a743f3850d0522 0x1d1c3a887531202 0x6e40c8851f09e6 0x96c41b880d10d2)) (q (w 0x237c26c84eb1126 0x12642eb85f0805b 0x6a618188e88253 0x11fc056871d08b5) (w 0xa4438383f48493 0x12140dc8525007e 0xb44429886901b2 0x224c12d829b05a6))))))) (q (q (q (w 0xf8c06483b50b72 0x28f2160c5b711be 0x16b44b589870252 0x1c8c23941298616) (w 0x121412488cd0252 0x16b412d885301b2 0x233216bc30b07c6 0xc2c09485f30946)) (q (w 0x172c14d82d3116a 0x16b42dc889304b6 0x2332179c96b11d2 0x16b418581290492) (w 0xb0616088c28253 0xbcc4298129116a 0x224c12d85cb0536 0x23a406483b50b72))) (q (w 0x22d416b88c28253 0xa440dc886905a2 0x172c14d885301b2 0x224c12d85b711be) (w 0x23a406483b50b72 0x16bc1290d82 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1144013272673845307),(1,96718751334932021290401817),(2,22952075337),(6,927837191354343568),(7,927837191689978000),(8,927848737300267152),(12,954869784503271508),(22,42207654271040872682297596181798649909),(26,9777116656828877504516),(27,873787398286360708),(28,1035927981531652258),(29,15436726471),(32,145138219417609),(33,145140367032329),(34,10201727113),(35,12886352043),(36,1712334),(41,15089778950057228369924),(42,6653284013773808877105283644850200),(43,197370861011054),(44,68623870008747078466885314909317414916),(54,136355147186275),(55,139652204839001),(56,14942214005766452543494),(57,1477237859294978116),(58,180326819766340),(59,873787398823231620),(60,873794545850138756),(61,932351786366419076),(65,1139516821147672730),(66,873800593164091450),(70,1376393),(71,105563922088088),(72,873790697559441448),(73,121510263562434),(77,188022394150931),(79,15532383704339938705427),(85,129672826834647182645829657),(88,16710942774),(89,10182981046451145187346),(100,9372067493516223168565),(101,954848893111279762),(111,10256632915856673923090),(113,100066162565266),(115,190223699370013),(116,69827377815653),(118,117571984006647109285625860),(125,2810185),(130,13208364209916566904867),(139,193530690240597),(141,4259921471595942816254629565594675559140597766),(143,15385134060407161151538),(144,9372062981119361843259),(145,14020088513050674896941),(146,10805797016),(148,126039888775858543626534965),(161,3456766608258268147179211189075609942132654086),(165,77379480572492335946268831),(170,208915598368821),(172,190223699517466),(175,10625612834976808796184),(178,88521290514584),(179,105563922088092),(180,97318457409704),(183,1585372628125392960),(189,4686022490507788853321),(190,126034132481866612198375459),(198,71335294358413143293984936),(199,107598678058758090038550569),(202,14020088513049668263981),(212,76776087826040122705223733),(213,1026915284316102818),(215,136902083395648),(217,11806208975237974138905),(223,10847144907794660253730),(225,116561924366530),(232,4686036011753641852988),(242,1342104578082299938),(243,229256563482677),(254,4686036011749816590389),(257,16783045073338545240328046391137976324),(258,3925050947628408009800819089209747487624052740),(259,1121502422638174372),(263,4686036008451483066421),(271,188022394527811),(272,11437553315291949621270),(273,11437233557518980341782),(274,11437481256048577101871),(276,128452426897000134244384806),(287,22951952391),(290,119989835645858775448993796),(292,287227781296902475438583332889),(293,1657381842846064681),(296,11215908654132681343016),(299,1139547610761666747),(300,125358554316997),(311,11363464596172608667668),(316,3252519),(341,228705801404496),(342,8781713157804651020485),(350,9335119980313271468164),(351,1720444884831682607),(352,9372067491866955726901),(363,76776087826040124450258997),(367,103669226351082535891025988),(368,77380587566300587587928196),(371,1139547061073256554),(383,202317522337809),(384,23622918173),(386,1607852144965992498),(406,9334971341736573534340),(412,11806208975238779568153),(427,4612149924927094841385),(428,13134604256868626243625),(439,1148521271623344282),(441,16643858473),(442,35363773763648727489634329),(462,4686022490507520368710),(471,15680173856103229587523),(482,11953868503918762827842),(483,11953940561512800755778),(484,1535794550928064562),(489,36876517611301183605473330),(490,125358017388738),(491,12027736546106405347394),(500,1720444884026351671),(501,1603338098971156521),(502,571694649324557965884052447931441430446084),(522,24482445145825900224364548),(537,1616859344220733490),(540,12629004745080765877029493596563226628),(541,15827801855187573358662),(548,1585335794217361481),(552,1711436584052023349),(555,27808540860943397254594580),(567,9445872512798752776298),(570,25703719028),(592,209465153126474),(600,572024228791574601),(601,120960776315013),(610,228706942402670),(612,12349513861),(614,1612347497450889254),(627,108208232855467520686882854),(632,1603338648727093284),(634,188421),(661,4686022497655621214258),(669,4686036011750017949749),(681,130857655943341),(689,138554371817700),(690,71939757092571824331554948),(692,9298230999068846948554),(723,1945622117018779698),(737,3137917),(775,1720444884026400827),(783,954869236425367636),(788,14351864145614343290884),(789,12544308438262509641753),(790,14499438098204019703812),(791,1541621601013594069809542570573828),(792,14647012050793696116740),(793,14794586003383372529668),(794,527424119073666837143614521476),(795,567041827846127606177008320644),(796,1724947384947867740),(797,27716681798),(798,93091568025198314593132563),(799,3481929),(800,3547457),(801,27716681750),(803,3252489),(804,14315015698961427202052),(805,14499483139698522718212),(806,14610163604140780027908),(807,14794640053176776130566),(808,14942204997467551956996),(809,130869835760325128897200163),(810,14351918195407746891782),(811,1582216129875072045039775274549252),(812,14610172612439680614406),(813,948298946610199073809754398770),(814,11806208975238712434729),(815,1612358492500041766),(816,1909593319999815730),(818,11953868503369007013954),(819,3252501),(820,2031705),(821,139654687866982),(822,3186967),(823,136904499314788),(824,11806488200064876847145),(827,3547417),(828,3219739),(832,93091568200840899285393444),(833,63639265039406808573343818752840482820),(834,64639999035156959577150164286625153030),(835,3350817),(836,1860053724098740274),(837,1896082521117704242),(838,36876185569907853813497897),(839,3186983),(841,1062977070777671849),(844,3449129),(845,3481897),(846,3547433),(847,3186987),(850,1927607718509297714),(851,3514711),(852,3514715),(853,3547451),(855,8744810636617775857818),(859,3449141),(862,3547445),(863,2547993),(865,3449143),(868,3547447),(870,3252537),(871,21103076649220553042591711637287256068),(872,3416379),(875,3383643),(876,3219773),(878,13208364209916567019555),(879,1035934577795940454),(880,107900688152732862616363049),(884,1720444884831707195),(885,3416411),(886,1878068122608222258),(888,3219781),(891,2679109),(893,3252551),(894,4058752127208774107209),(896,210015244263479),(898,1139516820946329748),(900,77380587566309385023127684),(901,3219787),(903,3285323),(905,873787398353469464),(907,1720444884831707191),(908,3449173),(909,77682819007702243636584644),(912,227055057166361),(914,25703415830),(916,873797294629208116),(918,106663500726344),(919,1144020968852832382),(921,136352462291090),(923,1135013769598091388),(928,23623073865),(929,1612358492500041798),(932,3416421),(933,3449189),(934,1153060607593291933),(937,3383655),(939,3481969),(940,3481959),(943,3791284591385815383177895771690444387791192068),(944,3416427),(946,3481963),(949,463926293131075657),(953,230905965535294),(958,22951682073),(959,11474167581912007639088),(960,31132238202054700417024041),(961,98967523492005),(965,8412674665499403288723),(966,16644243545),(968,1878069772278464572),(974,3137905),(975,118761551593629),(982,3449175),(983,1612349146651181129),(984,15302197353),(987,4058765638557747576905),(990,210015244214327),(997,108203546810446375008264233),(1010,118479416146543790858043398),(1013,99135754527523827993616409),(1015,14094177265709348806778),(1017,1441187618913329177),(1018,881490083394839401168898949188),(1021,13355992207351039672394),(1022,14094366414690984083515),(1023,2028429149014349121198275170451460),(1025,13208440772759567261734),(1027,864791192536604731),(1029,1585317651738533913),(1031,202326783410280),(1032,136355146358895),(1034,136904633532470),(1035,1031441426213814467),(1037,69288484006639536403337218439457587204),(1043,23623041041),(1044,16644890678),(1045,4665206772184756009858194104090628),(1047,22952861784),(1055,102762974726248130400395283),(1073,633901773343220001709067731076),(1101,193519952699465),(1141,16644735065),(1142,136354878750825),(1144,1607853794636234812),(1145,14462598659850004201478),(1146,1582191371073917402547305542893572),(1148,1711436586065240093),(1149,869299194237984922),(1150,9335119983611806351492),(1151,4058752127208773984326),(1152,3383607),(1155,1541626551262151142884897198227460),(1157,3121521),(1158,76473302905766062459060356),(1159,69826169864265),(1160,3137877),(1161,2810197),(1162,93695551328666912121307177),(1163,12544308443210781990985),(1165,11437260579666835947545),(1166,3481957),(1167,12544457070244822450261),(1168,2089281327771555914135819929124868),(1169,2941239),(1170,255039224581488759049312927748),(1171,140754468577483),(1172,856686849345624487141763497988),(1173,108504929485408270180204580),(1174,1711436586065338421),(1175,13355992209000575574090),(1176,13355992209000575574058),(1177,1044961021860004004),(1179,13134604255219493412900),(1180,8154348184274683953284),(1182,1153060608667033781),(1183,24092803142),(1186,4058752127208774107206),(1187,188574767988846),(1188,1153060608600219836),(1189,3514697),(1190,1148557009039884481),(1191,3383679),(1192,2924853),(1193,96716463925155532466724896),(1194,3416405),(1195,1144051210590470318),(1196,17114284090),(1197,3137851),(1199,2474741206983915426039616525189161),(1201,1148524020402397338),(1202,1139539913710534820),(1204,11437260579666835972118),(1205,3416445),(1207,77380587539278989488160900),(1209,1139515171880214682),(1210,210015244730447),(1211,14094852773213834510415),(1214,17115392637100354808231985657279463428),(1215,13134604256868827963460),(1216,1062975420436684964),(1217,2548009),(1218,186922882998277),(1219,3416373),(1220,115465402853049206768861263),(1221,193519952666656),(1222,927846537807249552),(1223,3137889),(1225,959372835851509917),(1226,37783433323425292645736521),(1227,188023401283657),(1228,74961001748459372992938128),(1229,3137893),(1230,1153060607593291957),(1232,1531292598688980997),(1233,2892117),(1236,1677910021),(1237,9297731038480199114840),(1238,13208364209916567371849),(1239,25703415878),(1241,228704593313872),(1242,3383639),(1243,4280059004650550509588),(1244,4686022490507520319550),(1245,202317119430704),(1246,1657381842376466473),(1247,202317522337865),(1249,1720444884026744894),(1250,314473646274736963222980051006),(1251,1585315452245516313),(1252,25502392436),(1253,25636626539),(1255,1657385142991724585),(1256,188022394380313),(1257,12544200349672429494297),(1258,71939757092571823861792900),(1259,4501528025423881486386),(1260,1657381842846228521),(1261,2810167),(1263,14130728428601732669508),(1264,3449191),(1265,3137895),(1266,3137847),(1267,14130485214428430483494),(1269,193520221200457),(1270,108202919607636519910039593),(1272,959370086870974611),(1273,1612347497450889286),(1274,3121505),(1275,209465488916590),(1276,65289853400927223680278664),(1277,210563859546192),(1279,210015244730471),(1280,2892119),(1281,14094177265709348806715),(1282,188572418900000),(1283,414379548592234521),(1284,1711437685778710620),(1285,3514721),(1286,210562651455520),(1287,6789122479188067024919),(1288,421967250374600801396880600083942023938052),(1289,1062976521021980841),(1290,13134604256868827963428),(1291,3137857),(1292,4685869347227254013977),(1294,572024229798281289),(1295,14020088513049064382517),(1297,93091568025199964062130212),(1299,14765695109),(1300,12544308443210513555533),(1301,128658296316003),(1302,102266795630643),(1303,1736793),(1304,1531287650886656020),(1305,1585317651268821061),(1306,11437274092114985426982),(1307,64079857656636174083702916),(1308,1531287651155091524),(1309,202317522329673),(1311,9335047913924214259844),(1312,1540271209433194521),(1313,38387896273771600412106807),(1314,1720444884831625247),(1315,15495828038947439312925),(1316,130307833233565),(1317,14499618266382263214146),(1318,1657385142790397993),(1320,37783433390989183734480944),(1321,23019094089),(1323,1058450378654703779),(1324,1720444884832051303),(1326,210562382749721),(1327,954846689523851287),(1328,210563859546160),(1331,11437233557518980358191),(1332,1026937270186041428),(1334,3121495),(1335,121510263619773),(1336,3023201),(1337,202865801560096),(1338,1058450378654703789),(1339,11437260579116945915929),(1340,1071985919501574349),(1341,77378373745326615895974041),(1342,1661898089676259390),(1343,1058473471150497956),(1344,462803294867183701495484650364979183525892),(1345,9445872505653202559188),(1346,252562438029986288850331385860),(1348,1724945735277625394),(1349,1541621599501957116888347532460036),(1350,38387896300789898232127538),(1352,1139539913710731452),(1353,1657394489042206793),(1354,77380587566304435878625412),(1355,193520221102105),(1357,1582186419313723367543556622385158),(1359,1121523316177797284),(1361,250093811617018186868392607748),(1362,77380587566286841209553028),(1363,202317522337869),(1366,96716463925155532466724895),(1368,58487898014120253227627536448999325700),(1370,626469295817466950897256751168),(1371,9335119927534766907492),(1372,1035933475935215680),(1374,36876517611301183605325860),(1375,9371810780636921716795),(1377,14499595759925105573892),(1378,1035926878865449012),(1379,188022394101779),(1380,235851418894368),(1381,209463139827744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2223706,get4 s2223706 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2223706 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1941d080b50e5d 0x23cc07b820d0c5a 0x15942808a7f13aa 0x15ac2bb803d02a6) (w 0xd1c4528185030e 0x33406d80dd067a 0x72c2c981cf0716 0xa4414684e70f02)) (q (w 0x6e4291830b049e 0xb541698869116a 0x1b8c3aa876f05ae 0x1f8409486970d82) (w 0x20e441b880d0fc6 0x237c2e485cb0536 0x16e4449825b0b6e 0x2d60d488d711d2))) (q (q (w 0xa3c094c33d05d9 0x229448082bd0256 0xbdc38a85ff0c02 0x2b4124845b05ea) (w 0x96c41c87e308fe 0x1784376418781b2 0xf8c24284730e46 0x218c47188c309c2)) (q (w 0x20e43f18187119a 0x61e06c83b504b6 0x28fc03284270bf9 0xa3c36485a68353) (w 0x6a216bc33f0bca 0xc120d4c323064a 0x146c47187f50bc2 0x17fc3008a3f0aba)))) (q (q (q (w 0x1f8c16b88a50352 0x235c26c83b51072 0xa3c1be80ee85af 0x1c5438f89010cee) (w 0x11fc056824908b6 0x96c0c382d7119a 0x25ba056c0d9076a 0x3be19f88a50352)) (q (w 0x233446183e306ea 0x2b42d885b311ae 0x20e43f182c1116a 0x224c2e485c50536) (w 0x3242db88df0b72 0x3bc14640ad816a 0x1494287875d0d92 0x16c446b88c307c6))) (q (q (w 0x96c41c87e30b3a 0x1d5428740ef8372 0x17841f185250dda 0x218c47188c309c2) (w 0x1f8c077802d11ae 0x6e41da825b1072 0x3be46f889310d2 0xab20c3c47d127d)) (q (w 0x15ac4718a790aaa 0x61c287851109c2 0x230c46683e30a4a 0x23342d9802d11ae) (w 0x21a445a81b901de 0x2b442982d505a6 0xa6c06483b5016a 0x16e444985c90b8a))))) (q (q (q (q (w 0x24e2016c5b711be 0x17fc2fe83310666 0xcc41998064815b 0xf941f388f4816b) (w 0x3cc1bf82928193 0x1a6c33b86c9039e 0xfc52087270e56 0x6e406c83e30a4a)) (q (w 0x61e062827e81df 0x155c03241a9859a 0x64c50a41cf8ab2 0x1b1c35389d08493) (w 0x1f5a149c0d9051e 0x14bc2aa86df0f6e 0x2400387d1156e 0x1a0a156c5190016))) (q (q (w 0x177424d87170cb6 0xb0623d87ab0036 0x11ec4e889130c55 0xbce344878e85af) (w 0xc0e25689950f91 0x130a182c7ad08d9 0xcee02d805d0bce 0x1f421afca53132d)) (q (w 0x1cec3a0437d8ed6 0x11ec1e0845512aa 0x1d021d0c5af06ff 0x28044f5445b931e) (w 0xf8c4f944b7932e 0x13ce12781ca89cf 0x159626e84df0c51 0x17fa2e4c34b0519)))) (q (q (q (w 0x299c2cb45f18c3a 0x18b61a18aac8c57 0x257a118c23102d1 0x1f6a32dc56d09c2) (w 0xb1c14046758b6a 0x1ae619582828d6b 0xbaa35dc0270052 0x36438946f38636)) (q (w 0x9c01486b48df3 0x1a36294868c8d6b 0xa4a381c0dd08e1 0x1ad439942938906) (w 0x1ad60058009000e 0x1c35a853b0e51 0x1efc1aa800b0012 0x19d43f187c10bbe))) (q (q (w 0x3e40b080e28a77 0x9400382d301fa 0x98c1494161804e 0xab2149c7c106aa) (w 0xdf436f42ad8742 0x126415685b70a06 0x1c01486010bfe 0xab6015800b0012)) (q (w 0xf8c1bec4d913ad 0x171c28186df0fa2 0x2400380290b6e 0x1f342d9802b0016) (w 0x58423c848d0f92 0x1f042ef82630f66 0x14ec39b86bb0e52 0x1efc00380090016)))))) (q (q (q (q (q (w 0xa4a1d0c6750fc6 0x1aec39483a10542 0x1cdc33a87e30f7e 0x1c004800b0a76) (w 0x2c00480070e66 0xcf407f82ec8527 0x177430683a1892a 0xd7406a828e8a77)) (q (w 0x1f8c2ea83028b8f 0x2a7c3ea43038cea 0xac01489b5132e 0x1ce408d84588057) (w 0x18341ad802b0e2a 0x12b43e48683148a 0xdec3d5801b01ca 0x1f8c2ea87bf04b6))) (q (q (w 0x81c39485ad0cea 0x2c01482930fb6 0xc0c3e88009000e 0x16b425682d68037) (w 0x1ca400d87130f7e 0xa414987db040e 0x6e00480070016 0xae07886bf0521)) (q (w 0x12ca00dc47b0035 0x17602d805d0986 0x1e8c2f682f50a75 0x1c8c3d6896b0dd6) (w 0x6419d8a268237 0x24003800b0036 0xa3c37583a08033 0x11c4391872b0d92)))) (q (q (q (w 0x96c15080d90bba 0x1f3415687c88037 0x1ca400d87b3091a 0x1c0058029040e) (w 0x188430084990012 0x6a156c4790636 0xab40b087130906 0x1ca433a87e30f7e)) (q (w 0x180424c8029040e 0x1cdc18d87db0c42 0x1c004800b0032 0x16cc16b40198526) (w 0x28642da87e28037 0x1f143df825b0906 0x2400387330032 0x51c07141618016))) (q (q (w 0xa4e2b789c2840f 0xab614e833f12a5 0xa3a16bc3df08d9 0x96c14e834901ba) (w 0xcee11d83768607 0x1021d0c2ed0109 0xbd41d04035806a 0x240038387055a)) (q (w 0x1f143df829d0016 0x59c0a481450032 0xc1c0f4404182a6 0x7fc1c241458ca6) (w 0x3da0b3c30704e2 0x9414780cd0082 0x1f1414e805b004e 0x5843d9825b0032))))) (q (q (q (q (w 0x113c2cb40258f7e 0xb043f14041849e 0x12343e685b30cea 0x1ecc00c87c50fb6) (w 0x16e3df825b02c2 0x1efc36187a30e01 0x19d43f180190f8a 0x19d438087e281ef)) (q (w 0x5863df80190f8a 0x5843d486410049 0x1f8c1a5805b01ee 0x643e287bf0cea) (w 0xbd419c8712804b 0x1f6c1408283059a 0xa0416686f880b7 0x2c00480070052))) (q (q (w 0xa3c01287bb004e 0x2400387330f7e 0x1b9402d40f78016 0x1c01480f70d86) (w 0x1f14013800b0012 0x16e01287bb0032 0x943dd829b0991 0x58623f89d081ef)) (q (w 0x1c4a02dc0f700b5 0xb2c16680910fe6 0xa043cd86410fb6 0xa40f4c28305ea) (w 0x2400c87c5004e 0x943dd80070016 0x127c3e685ab0be6 0xbd4190873700ba)))) (q (q (q (w 0x16c19f80850506 0x2c00480070052 0x643e287bf004e 0x17a202dc0250f76) (w 0x7a402d859f0b46 0x643e280270052 0x2c00480250f76 0xc84141405d800e)) (q (w 0xab6013802903d3 0x126425984a30f99 0x214156873700ba 0x1eec3df805b04c6) (w 0x1c004800b004a 0xe143c886e280b7 0x98c04282ad0e6e 0x3dc3df85a30b3e))) (q (q (w 0x244127828305ea 0x9c01482810596 0x2400380250f76 0x17600c87c50016) (w 0x1b0c372815d0705 0x1efc06c805d051e 0x1c4c14182f501ee 0xb2c048824f059a)) (q (w 0x1eec01380290502 0x2c0048007004a 0x1b9a02ec0190f8a 0x1cdc1c5849f1592) (w 0xcfc04282ad02ba 0x244389824f00ba 0xa0c16582cd05ea 0x2400380290502))))))) (q (q (q (q (q (q (w 0x1f143df80270016 0x3dc01287bb0032 0x1ac200cc05b08f2 0x64399402584f2) (w 0x1e0058009000e 0x16b4127830b14a1 0x1f6c2dc80068013 0x2e09e860c800f)) (q (w 0x241a00cc5dd0c19 0x9e49b818f0312 0xa61e183bb0405 0x6aa02dc38d12e5) (w 0x17613f82830596 0x592042c12b0221 0x8240fa4091825e 0x62620f840e81ef))) (q (q (w 0x1eda0c7c5dd0c11 0x109c1ea42038ada 0x4d409582ee84f3 0xb06003890c855b) (w 0x19219cc00711f9 0x1c1964065800e 0xe0e0038a36865b 0x1ea1d0c007147d)) (q (w 0x1c01b407b800e 0x1de0038076806f 0x275203cc00700f1 0x1c38444b3800e) (w 0x17ce0038a948993 0xb8231bc0070c6d 0x1c55242e1800e 0x73e00381ce8ca7)))) (q (q (q (w 0x2d215ec0070579 0x1c31a40b5800e 0x1e00380ac8c6b 0x195a056c3a308d9) (w 0x167434043a3849a 0x56c25784d08ceb 0x113425584ce8d03 0x96c14e828c889b)) (q (w 0x96c2d8837c8957 0x1014387867c86fb 0x2fc06381108d6b 0x1aae35587688d77) (w 0x195a02cc5e100b1 0x133c2688443023a 0x13f4141411d8892 0xffc29f444388ce))) (q (q (w 0x1802224c59d0b36 0x17fa35fc3390666 0x9a437646e58646 0x19f43188ac3020e) (w 0x89c327865911e6 0x10dc0a080990232 0x177424984950c1a 0x1920a0c6eb0b5e)) (q (w 0x1e9a134c429026a 0x11fc4e9464f8d52 0x87610e82be88ff 0x109c37cc21700c9) (w 0x9f428085030262 0xc7c03247078502 0x1c2613e831f863a 0xa0413e81310df1))))) (q (q (q (q (w 0x1c3e19082ea8df3 0xeca388c2b504fd 0x155c1e6854b0882 0x1c4e06284628883) (w 0x1c761ad857d0c21 0x182a38fca890031 0x2784273472993c6 0x253c4e547338ee2)) (q (w 0x1ccc2c847358eda 0x26ea399c56d0a42 0xd2c48d43818702 0x176417e85ea8e6f) (w 0x1d3e2d586388e8b 0x1d464da894f12ed 0x1152123c2470745 0xe8e2d584b5077a))) (q (q (w 0x1c5a1c0c38109a9 0x168c25ac7ad0f46 0x20ca3b4ca1913a2 0x170c50447758b6e) (w 0x29f4526477b8e02 0x5fc0d547818ade 0x1e1623d847082ff 0x28223c3c4d90a19)) (q (w 0x16bc48b478994da 0x18464f186108f23 0x7323c9c25b14ed 0x13ba3cdc2911306) (w 0x124a3d5c4df02da 0x96c14847b38dd6 0x1ede30e899c8f6b 0x143a3dcca0b09a9)))) (q (q (q (w 0x20ca3ddc3e3127e 0x7cc2a647bf8b6a 0x1f1619086028f83 0x288a3e4c1810355) (w 0xd2c25547cd92a2 0x7f62ea81fc8fa3 0x1f5606282c90501 0x1c5a3ebc3cf08cd)) (q (w 0x14b454947db8baa 0x1e5405587988fbf 0x18ec3b685908157 0x1cce22787328c77) (w 0x17f23f0c98f099d 0x1eb400247e38c42 0x15d42ee86090f46 0x1efc3ba8839105a))) (q (q (w 0xd2c0dc84aa8eeb 0x4c0cf83828f7f 0x1f9e2d086088707 0x208a3f4c31b0c01) (w 0x1fb64c687758eea 0x3c00680110dbd 0x60407b46df8eea 0xb62da802c81ef)) (q (w 0x20fa332c3a50cc9 0x148427347f18b66 0x1fce1d68aa289cf 0x39a3fac3a91509) (w 0x16c412440e78bca 0x1ba62ef86e88493 0x2a6a3fbc7d31055 0x101c2204087810e)))))) (q (q (q (q (q (w 0x11062ef87fc880f 0x14aa3fec03112f9 0xcc064452b8bb6 0x3be15180ee8193) (w 0x2a02010c0210051 0x16743af40298b3a 0x12f403084c08ebf 0x1dd40938064897b)) (q (w 0xd662d883588983 0x280a39bc2a50e6d 0x1214077481386f6 0x196e291865a81df) (w 0xf9c1f286c91421 0x206623d89d70b4e 0x62c2b6814504e1 0x249431886a30f0e))) (q (q (w 0x11c432c807101b6 0x1c8c19f83470692 0xf9c1f286bd0eb2 0x169c33086ed1032) (w 0x11ec28d84d906fa 0x27ca038c29d04b6 0xd1e2f081458866 0x133a1a4c2f30bd1)) (q (w 0x98c435437d88f6 0x1e8430946a390da 0x76c2a0481d8dda 0x17544fb8a08903f) (w 0x20961ec89449047 0x112e22583bf07e5 0x7da415c98f0c19 0x143a206c017081a)))) (q (q (q (w 0x2872292c1b90a4a 0x21fc2d0882d8902 0x1a9c00248338b6a 0x23fa41cc75b106b) (w 0xf8c2ba85211066 0x21dc43885b510fe 0x4cc13f48338b6e 0xc843298601107f)) (q (w 0x1afc2fe485d8eea 0x256445246bf8eea 0x17fc190885f8bba 0x8dc0fa48638bca) (w 0x217a457c5510a96 0x246c427485f8bca 0x1d1c48085a3111e 0x235427788d291ab))) (q (q (w 0x23b246ac5a10b36 0xcf42aa88d50b76 0x23542ee88e691ab 0x6ac02e82b70592) (w 0xa0c14d81f3030a 0x217c42e82ed05e2 0xce42ae812b0266 0x1afc43185550bf6)) (q (w 0x175c474485d8eea 0x168c50c485f8bba 0x15d4308865e90c7 0xb7e16f84728c23) (w 0x1532239c90b0b21 0xa1246ac7750672 0xcda477c217042a 0xa0431a8213026a))))) (q (q (q (q (w 0xc7a19bc775030e 0x14844e2431f8eea 0x18d62ce859b0aea 0x23de2cf834b051d) (w 0x1a4c28184270df1 0x266247ec775034a 0xa0a47fc7750022 0x2d42ff8903842a)) (q (w 0x31419b49058eea 0x241e0968186866f 0xbc4175814d0109 0xb063ba82c0810b) (w 0x19219cc7750671 0x1dd402240658eea 0xcb63ba832c808b 0x421d0c7750741))) (q (q (w 0x1dd400640118eea 0x3e3ba800e801b 0x1322259c7750965 0x1dd42f944c98eea) (w 0x24263ba8ab48be7 0xb8231bc7750c6d 0x1dd432942e18eea 0x73e3ba81ce8ca7)) (q (w 0x2d215ec7750579 0x1dd400340b58eea 0x1c1e3ba8706800f 0x1be2384c7750e11) (w 0x1dd413446f98eea 0x1dd615e898084d3 0xaf232bc3ff0cad 0x242e30085fd064a)))) (q (q (q (w 0xc96192832300c9 0x243618c831700c9 0x44248cc49f0a75 0x6ca492c2f1029a) (w 0x65c13e4935849e 0x24ee31082e09273 0x15e2bf80571005 0x267410a84290acd)) (q (w 0x200e195827d0bfe 0x17fc2fe84b90169 0x25061918a74927f 0xc9e194832700c9) (w 0x1924a1c0c104fd 0xe5c1cc8255025e 0x8ac0b4425585a2 0x10a41088065055a))) (q (q (w 0x83409282ee8457 0xe5c09782d300ca 0x10a4310822b0736 0x8ae13c8466824b) (w 0xbaa021c6450085 0x4439742ad903e 0xd841764645801a 0x180419782bc8e5f)) (q (w 0x10e24a8c94d103f 0x57401a41018202 0x684142403582b6 0x254e21283268873) (w 0x256603283271285 0x19120a2c4e10289 0xb0c1424645801e 0xd4c479495d834a)))))))) (q (q (q (q (q (q (q (w 0x128c46e435186a2 0x128e490828c86a7 0x248623d8483108d 0x9f414182c90195) (w 0x17f418d862692bf 0x266c27649618c06 0x234427088ce92cf 0x266c4e5496d9456)) (q (w 0x24e6165893892df 0x9f24b8c2c5030d 0x25e61938977856a 0x21dc43c84e710e1) (w 0x21dc438883910f3 0x31c0cd806492f7 0x16ac464497d92f2 0x8e40f781829303))) (q (q (w 0x8e62d6887a83df 0x16bc469498391ca 0x223c14e88b0931b 0x26560dc84cc9323) (w 0xb924ccc2c904fd 0x28a4cdc25d05ee 0x80c46f40bb8176 0xb92101c8e31186)) (q (w 0x267e450887b04ba 0x70a4d2c3270505 0x22820e1c41f0762 0x16ac43941218242) (w 0x16cc43e441f8b5a 0xa0a20fc41f1196 0x16a447249a7863e 0x2041bc49b191a6)))) (q (q (q (w 0x2716193827e9383 0x196a4e6c2b90501 0xadc14049d384c6 0x270603f89c093ab) (w 0x277609981350505 0x27aa31ac3e30c69 0x18d4438498f931e 0x154231ac87f10ee)) (q (w 0xb1c13f49e983da 0x15d42b788d893df 0x1e2c10380f891b3 0xd54448420781fa) (w 0x122446449f39146 0xf942364489909e 0x27f61aa888693ef 0x2202351ca2d0d45))) (q (q (w 0x21ea44ac8950696 0x9f2501c8d30b62 0x1ef444541a18342 0x28562ba8a11913a) (w 0x8de2a582370aa1 0x239250dc263111d 0x1445b49819302 0x265c4454a21918e)) (q (w 0x196c41d4a23910a 0x289e4e8884c944b 0x9f2515c9d11095 0x28543044a2d856e) (w 0x28de55f88a4942b 0x110622089cb113d 0x28d250bca170c1d 0x15d43074a358372))))) (q (q (q (q (w 0x19a441584ce947b 0x9f416680ca947f 0xd5c4494a418506 0x229446f8869116a) (w 0x21fc2d6800086af 0x27b44354a4d914a 0x29344744a4f90aa 0xfa414f89e6949b)) (q (w 0x22444f981b90aea 0x228c46e886710fa 0xd5c47443e98d46 0x162e11b858a86af) (w 0xb7e22783e305bd 0x222a4f9c31512e1 0x1962528c8ad0696 0x3bc4294245848a))) (q (q (w 0x21a44618893116a 0x15bc53040ef91be 0x1bc1014a559396 0x223c1a588b080df) (w 0x296e18f82ea8407 0x298e1f1847d1289 0x2322532c48d0e25 0x28d4453498d931a)) (q (w 0x225c42d88bb110a 0x26544918a3494d7 0x238c45a8893114a 0x26b2536c8df10d2) (w 0x82452d4a7589b2 0x201c51b4a5b934e 0xbc411a81f6900f 0x15fc4a24a7785da)))) (q (q (q (w 0x119c062848e8aff 0x3447f4a7988c2 0x2566162895891ff 0xbaa101c20311cd) (w 0x294218bc317041a 0x29fe30686090aea 0x142a02ac64700a9 0x304142464789c6)) (q (w 0xde0708036850b 0x2982070c7650f49 0x1f22530c60f049e 0xc428747c98412) (w 0x160c3c3450f8066 0x2d430141b7836e 0x16041f3850a9503 0x160605a86008a17))) (q (q (w 0x1a2252cc5db14b1 0x8d41764a8584ba 0x52e0a8814a846b 0x5464598a3d1145) (w 0x136449b802109d9 0x13b606089988043 0x28f645c8997119d 0x223a542c5e31509)) (q (w 0x248c2924a87946a 0x2a1c46d4a89946a 0x232c23f887c950f 0x271616189c4951f) (w 0x161a3fdc4e10ff5 0x21da2c3c07f00fa 0x246a43ac87509b2 0x6944ea4a93867e)))))) (q (q (q (q (q (w 0x2a56369899a93ab 0x21ea54cc2a70521 0x27f444c4a9b853e 0x2a7635386a493fb) (w 0x314166848d040d 0x11ce23985e8840f 0x2a7e46c856d11c5 0x235a547ca8f10a1)) (q (w 0x15d44744aa18aea 0x10ce21989ac9547 0x1152255c77f0955 0x25bc1ac477f8792) (w 0x22dc2d9887092df 0xca6194883e954b 0xf0626c83c10efd 0x32a41fc91f04fd))) (q (q (w 0x19248fc0a1024e 0xa945494aa98426 0x3dc2a84a9384c6 0x70e0e180f7846e) (w 0xd64ec824d0069 0x6e4362869b0395 0x9362848294846f 0x28b2284c19f0e0d)) (q (w 0x148c42d469b834a 0x108c2b347078a42 0x2766515888a8847 0x237c536852310d1) (w 0x183c4ad899a9457 0x70c280495b868a 0x13420e1c55509fe 0x1554280499b82ae)))) (q (q (q (w 0x1764179845094db 0xbce12e85b3095a 0x622134c21704d1 0x20420641898762) (w 0x103615a87048763 0x2a7a228c2dd100d 0x11f44cb44ad8a0e 0x2a0e2648a82900f)) (q (w 0x218a409c2dd1025 0x126c1be48638906 0x112e293844a86fb 0x6da52dc06314b5) (w 0x11ec22641b78a3e 0x24160318904889b 0x256a092c5fb0249 0x177c52145fb8bbe))) (q (q (w 0xe761f3839c92b7 0x26e225bc487096d 0xa7425549b98902 0x1d7e019875e8957) (w 0xd1a3c0c5db0f01 0x16c4010434789c2 0xfb62f083ec8043 0x1a0a00ec01d0069)) (q (w 0x209c08e40358b66 0x50600f8140823b 0x128a013c51f004d 0x128e14780dd01b6) (w 0x29d228fc5231329 0x49412b46838a3a 0x15e2ed8056824b 0x298238fc5dd0e3d))))) (q (q (q (q (w 0x16cc03849958ade 0x290e0c9893680e3 0x16cc05784af08b1 0xace1598272895f) (w 0x18ea530c3e513ad 0x1cb231dc51b0ada 0x360068011001e 0x3e42989d11125)) (q (w 0x462d089ab11d1 0x1cb646b855511c5 0x26ae1318a9d13a1 0x29d64e889db1525) (w 0x2a7e3d085b91421 0x7640ea822d0071 0x177c1318a8c8073 0xcf42b584b2845b))) (q (q (w 0x3ca259c60d0c12 0xf8c3f540438086 0x191e1f286468fd7 0x15631f80550cb1) (w 0x2a361c484cb0b29 0x19212fc25f0ffd 0x1c2413f81a70182 0xb2c47e4aab863e)) (q (w 0xb345554aad8a66 0x99e13386309557 0xd2557c91108b1 0xf2423f4ab384b6) (w 0x11fe4f3860a8793 0x140212cc42704b1 0xa744b449e78346 0xa74151885492d3)))) (q (q (q (w 0xab62fb82ac956b 0x1c1c430852d1175 0x22a44b488728e0f 0x219c3df8890956f) (w 0x1efe46e887d1166 0x224211ac23505e1 0x228c4598867146a 0x188409287e8946b)) (q (w 0x2aee4f089ec824b 0x2afe281821509fd 0x3a642580e91091 0x1542037c52100dd) (w 0x21fa560c1ed039e 0x17540e8402d805a 0x220c0b0884283a3 0x14342d0847e9593))) (q (q (w 0x1b1429181b90eb2 0x219c5518ab504b6 0x22cc448887d0f7e 0x12aa3dfc8dd11d2) (w 0x21a4185824f0372 0x237c45a889310fe 0x2b3629189ce8957 0x1fa2567c4e10a81)) (q (w 0x3844e14ad18c42 0x176c26d89c38a7e 0x176c4e14ad38ade 0x8ee11d85889387) (w 0x22420f5c1eb05e1 0x25a22c4c8b30696 0x2b244544ad58d86 0x22040b088409593))))))) (q (q (q (q (q (q (w 0x148c3f548419132 0x280426a47eb8906 0x2b6605c846495af 0x269c18e820905e1) (w 0x2b6e0ad8386863b 0x150a56ec52711a5 0x55c12345438b42 0x180c109850095bf)) (q (w 0x1402570c2bd00ca 0x1874170419d833a 0x29862718a6095c7 0x107620e841b099d) (w 0x2b9654080b51205 0x21ea2a1c5430a89 0x9a448145459322 0x26ec56f84d49207))) (q (q (w 0x275a1efc44f07be 0x136c4eb4adf84c6 0x2b7445f45e38bc6 0xc1e183838495bb) (w 0x221a573c75913d9 0x1044304ab7956e 0x2902574c8ad1176 0x85c1cd4a4193ba)) (q (w 0xa9442742178422 0x136c4b389ca95d7 0xf601e83f889b7 0x67c457842100c9) (w 0xfe60e78505034e 0x2206440815510d5 0x7fc0df802504a1 0x281a012c16d0436)))) (q (q (q (w 0x854032416d893e 0x7fe13f8709018e 0x259e19586210bfd 0xa8c0dc892b13d9) (w 0x123448380fc9257 0x264a07ec0c7059a 0x28042384907858e 0x90c1a081b295db)) (q (w 0x90e26386188367 0xd060cb832b12bd 0x131e46d84cd11c1 0x2322266c429097d) (w 0x9a449f495f9462 0x2bc60c3871315df 0x2bce24f849b1195 0x232257ac49b1189))) (q (q (w 0xf8447a4af78936 0x173430243dd87ba 0x69c03243e189fe 0x1bfc4da80048c0b) (w 0x237c0dc87b48dff 0x1e5436181431126 0x20dc40685e908e6 0x224c0dc829f04b6)) (q (w 0x50e46f85230b5a 0x1d023dac48d15b1 0x16c413949f593ea 0x2be60d0806495b3) (w 0x1c5c1a58ad50f45 0x1fbc094860c95ab 0xbd42f74129850e 0x127c24a80ff0252))))) (q (q (q (q (w 0x4a63ca87310baa 0x217c4748aa30c11 0x2ee08480ba95f7 0x2252084c2fd0bdd) (w 0xcea17eca3708a2 0xcee17882eb029a 0x28321fac0fb07e9 0x29d444988130936)) (q (w 0x114653a888702ba 0x8822f7c49b140d 0x23a244ac7a30d86 0x29743ed47698ed2) (w 0x28de24f88e8941b 0x214445987691121 0x28362418a0c8ed3 0x20b257ec4250985))) (q (q (w 0x1bfc3f545d58baa 0x20b62ba818e8fd7 0x12fa57fc2690a09 0x109414189dd08be) (w 0x2c0e06384429603 0x1192582c2c311f9 0x504304495392a6 0x120c3b441418bba)) (q (w 0x20e43a1476990a2 0x7b446a4b0787c6 0x120400648d580be 0x277e4ef87009613) (w 0x36443184b50f09 0x2c2e22789fa896b 0x20e44d685a11439 0x14842da86450aea)))) (q (q (q (w 0x3458485b70dbe 0x19162ee8a1c801b 0x2aea36fc94708e1 0x182c23f87a30b4a) (w 0x3447f49478372 0x2aee04384d091ff 0xce430149899312 0x6362aa818c9613)) (q (w 0x135a08fc5e1023d 0x29da586c15d0916 0x158409589dd033e 0x17fc3008949057a) (w 0x268c48b4b0f8642 0x229c2d7849b152e 0x14ea455c8ab1152 0x1cec39c86eb129e))) (q (q (w 0x245c54b88a6922f 0x188430d88b51086 0x7dc38749a38642 0x1abc088807d029a) (w 0x7fc05f80c70ab6 0xb2c49c81a104fe 0x249438742cb8642 0x1e2c3e480c7124b)) (q (w 0x1e2e190827d04fe 0x24e63d187ad0ef9 0x22d42ee89090c12 0x12ca484c6210c36) (w 0x31c4d381ab1272 0x2424030805f1492 0xb2c3c582bb1106 0x17744d184990f8a)))))) (q (q (q (q (q (w 0x186c45a88431156 0x245c0b742cb8c42 0xb340c388a90936 0x188419088b50596) (w 0xc84492416f8c36 0x1e403b800c8597 0xddc176400d80f6 0x152a088c111046a)) (q (w 0x19403f840b12ae 0x1f40fb8339001a 0x188430d85b90222 0xb2c13e81810412) (w 0xb3413f80c1016e 0x10a4300400d8642 0x824032800d0bfe 0x9fc06080b70596))) (q (q (w 0x3619082cd04fa 0x2904099818100b9 0x21410683a100ca 0x17fc3008429161e) (w 0x4cc02e41118642 0x284482478b80be 0x1e2c32980650d5e 0x18042148b0f0026)) (q (w 0x44608883210bfe 0x17421285cf09fd 0x32e065806504fe 0x4cc3c5c5c504fd) (w 0x29040c082090196 0x8242e2827c8197 0x17d404280cb0742 0x216088800d0642)))) (q (q (q (w 0x1f1402f820d0595 0x109c26040cb810a 0x1744455c46108c6 0x1aec13f490585e2) (w 0x1c3c178814d120a 0x32c04287c50642 0x8cc0eb46bb8222 0x6043e4855b03ee)) (q (w 0x173413e81ff008a 0x11c00683210ba2 0x118a0c0c1110c42 0x11820ebc339018e) (w 0x1f140eb8567084e 0x2143e286bb0302 0x13f423440cb8196 0x31c0ff81e90ba2))) (q (q (w 0xc8406582bd0abe 0x32e04287c50222 0x606190878b0221 0xe0c0cf85cf1265) (w 0x3448f8a77002e 0x155419080cb0222 0x60404287c50ac2 0x231c25a888a810b)) (q (w 0x75e2e281108303 0x606425818111bd 0x1c7c2ba828b0dbd 0x16bc30884d90bba) (w 0x2aba0fbc4b51092 0x222424d80190b5e 0x15d436f41f783ee 0x7fe4438a5f0bba))))) (q (q (q (q (w 0x17bc42941f783ee 0x24840fb8893119a 0xcf42db81818302 0x29448f82ed0b72) (w 0x2140b781d704fe 0x186c00683210196 0x1d041eb40858222 0x41c1d4867b0df6)) (q (w 0x266c24a84930862 0x32e340849b06fa 0x297c46385bf110d 0x282c23684710196) (w 0x1e843d387ad0dd6 0x32e2ee80190f46 0x22340fbc483140d 0x1bac24a4233909a))) (q (q (w 0x176c4e5828b8f42 0x204207854f0466 0x3fc087849906ee 0x82418e84630676) (w 0xaec2e88063042a 0x2fc4f8827f00ba 0x32a119c0150026 0xb7411980cb9242)) (q (w 0x296c02e4233812a 0x4c19089730142 0x1264503433b810a 0xaec2e8889308c6) (w 0xe0e24180bf04fe 0x1cf415d8719107d 0x16bc50384d11126 0x120c1c188cd0936)))) (q (q (q (w 0x8cc42988d702ba 0xc840b7833b067a 0x186c0428621001a 0xcf406542338222) (w 0x75c13f891f05da 0x214335809505ba 0xc8400681110c36 0x17441d084628197)) (q (w 0x2fc4f8827f034e 0x75e04281110642 0x8cc0eb80cb035d 0x2b92065c1110c42) (w 0x174031805f097e 0x6be04280130642 0x18c10684bf0f89 0xc841788a7700be))) (q (q (w 0x214050878a80bf 0x13fa119c1110642 0x2a442aa85c10126 0xc840eb823300be) (w 0x21400a80130222 0x141c2dc818080bf 0x186c00681af014a 0xcf4088816f0196)) (q (w 0xdda006c05f0676 0xf5423240cb8102 0x9fc02e85d100c6 0x5402f800d017e) (w 0xc8408880850026 0x1824113860c801b 0x5639280188027 0x17652280130239))))))))) (q (q (q (q (q (q (q (q (w 0x57c33f80ed0a81 0x17e24984d10806 0xba402f84910a85 0x98c1aa80dd01b6) (w 0x39c3b086d10ade 0x1e9c50587a10dd6 0x2a4c425405f9396 0x21644e88ad1116)) (q (w 0x230a076c5af0781 0x119a088c49b0ed6 0x2d4276411d818e 0x109c233416f80c2) (w 0xb0c13f89c504d2 0x228452e87bc8303 0x239c42781af911e 0x1ec03c88fe83af))) (q (q (w 0x264c1938af880f3 0x123c230407b8586 0x109c16181870852 0x1e2113c5b700f6) (w 0x16ec0eb407780ee 0x31423c85bf0b6e 0x109c214818108c2 0x1e6113831500f6)) (q (w 0x223c4af89130ef9 0x2944c68489109e 0x16fc13f8b050303 0x16dc19580790586) (w 0xb0c0c0827e844f 0x1e411385310656 0x23220c0c5bf0b6e 0x239a113caf7136e)))) (q (q (q (w 0x29411342338dbe 0xecc1ec8a2f131a 0x1dc13e82150846 0x2dc1a082bd04b2) (w 0x16dc19580790182 0xcac13f82c30302 0x5bc19c40b78586 0x23fa05bc181016e)) (q (w 0x175c472416f86ca 0x89e10a81aa8303 0x13fc0d383d100c9 0xdac47f42598a02) (w 0x12844e442bb86da 0x288219dc49f05d3 0x1eb438c8a2f1462 0xd9657d88dc8683))) (q (q (w 0x6c24c8ad106a5 0x2f403b4353918e 0x4942ad825486d7 0xc6c56882570c42) (w 0xc5c0958064824b 0x27ac45d436d85da 0x177430687a71416 0x1445e438391be)) (q (w 0x13642708a3d1292 0x44439643c18c42 0x16cc34585dd0bc2 0x21c2088c25704b6) (w 0x288c1e08111100e 0x230a088c00d0f5a 0xf5600283c18032 0x184c550894911b1))))) (q (q (q (q (w 0x139c39644238bba 0x1d641e0876b0846 0x4443d183d50e4e 0xd9c1b08383145e) (w 0x10a418d8255067a 0x12f431085b704ae 0x2c32088c61f0932 0x29c42674255889e)) (q (w 0x22dc517835e8783 0x16dc24c835f918e 0x1c8c4fb84a287ab 0x1c401a44238d82) (w 0x1c612d87010bba 0x12dc46f8a510705 0x230a1c1c2870b6a 0x22ec45380710b6a))) (q (q (w 0xe0c41087f90f8e 0x21dc25b887080e3 0x3424c85b700e2 0x1c61ea8111097a) (w 0x126425b85b91109 0x1c440a807107aa 0x10bc35a40718b6e 0x4464cd84cf020e)) (q (w 0xe0e45384b71159 0xbc4175814d06ed 0x22ec1bf88ce87ab 0x7921bfc8cf0b5e) (w 0x101452a89311252 0x10d431886a10e1a 0x125424982ff013a 0x1e9437587610eae)))) (q (q (q (w 0x143c30481750f42 0x197c2ba87430d16 0xf0c01189e10bba 0x12011c4d90776) (w 0x126c25b409d94a6 0x10c602088b485ff 0x11a6461873d0e81 0x120446f83e30609)) (q (w 0x124424f84688923 0x124423444a19186 0x1282234c8c30b6e 0x31407c44918b6e) (w 0x72a07cc48d059a 0x118a250c24f0a52 0x119225ac0c3026a 0x1fc06544bd884a))) (q (q (w 0x16dc03788de80ff 0x114c31088c31292 0x138407b88e280df 0x10941f18adf0a0a) (w 0x1f8c49388df1126 0x188446185b70b72 0x1794196855f08f6 0x21fc2d9831b114a)) (q (w 0x5b2037c06f0656 0x113c0a140cb8906 0x62421f854c8287 0x13fc28080f70f06) (w 0x13b651b874082db 0x23a40aa87991416 0x229427585390e5a 0x126423441559186)))))) (q (q (q (q (q (w 0x19403b80bd08c6 0xf441e781a30332 0x2f60aa84ff0a02 0x2f605e826b02d9) (w 0x2f4396849111d1 0x272205ec4eb0a72 0x5564748a3713ea 0x63a0b6c59d1385)) (q (w 0x1492234c4930c9e 0x1e74304450f9072 0x233451786448a9f 0x16dc46388b70b6a) (w 0xe7c11781688b83 0xb344a1422f8732 0x1736302827c8b8b 0x1f7a2e0c5c11191))) (q (q (w 0x1022e7c9cb0f3a 0x4d41fc40418a5a 0x155435f8949000e 0x2c0430143f9961e) (w 0x30415c827e8ba3 0x78418982e28bdf 0x194436786550db6 0x18162cf859b0c92)) (q (w 0x16742cd81df0a81 0xb9408186048c23 0x1b6c2cf859b0626 0xc4e32587e50ca2) (w 0x18162fe8a6f0bfd 0x186c46f82ff1185 0x1bc5568a2a8ca3 0x19441fc85b5001a)))) (q (q (q (w 0x1be2db85c10b72 0x184422484010625 0x1bac3b080e70926 0x17a224c7a10da2) (w 0x166c4e88a271252 0x2234308831280bf 0x111c2db88d900be 0x13d424d80e706fa)) (q (w 0x1e14420844d104e 0x1bac3b08a0b047e 0x1e843d387ad0da2 0x16ac2d984410f46) (w 0xfe41bd89210b82 0x17e037800d0c42 0x21422883e31089 0x11b44208ac90d86))) (q (q (w 0xbf430687a30f5a 0x248402f859b0c0e 0x17e2db806f001a 0x1c1c53586fd15d1) (w 0x70c46c8aad0b3a 0x1d5c3d186c3145e 0x3417e860d0f4a 0x70e03786070b36)) (q (w 0x14cc535849b13d5 0x1e9c3618a0b0386 0x166c2db860d0f46 0x181c00682fd0b82) (w 0xaf44b3406f80de 0xb34195827f0182 0x17e2dc805f00de 0x1102037c64f0925))))) (q (q (q (q (w 0x2bcc3a041c3931e 0xf8c23687ad0e7a 0x17042d588dd08fa 0x17042d5805f1182) (w 0x2b14531405f8b6e 0x14b42ce85b710ee 0x17c2e085b3154a 0x16741f1850e847f)) (q (w 0x8fc2da887e8627 0x8fe2e085b300be 0x166c23d8a1d1549 0x11062e085b310ee) (w 0x14cc2db8a8312f5 0x21fc2db844088a3 0x8fc42a84510c36 0x17c20f85c10b66))) (q (q (w 0x27444ed822080bf 0x1ba2110c0d9054e 0x1914337423f8fc2 0x170402f847d0b5e) (w 0x107c2da88d6883f 0x22e42e0805f0b5e 0x17e2e085af00be 0x107e30084cd0bfd)) (q (w 0x2382220c0e10a81 0x272c228c56b0a96 0x1bac21087a10c12 0x3fc095849500ca) (w 0x21ec3e284990b36 0x17c2e089810b66 0x1e9c505811688fb 0x11f44b9833d0c1a)))) (q (q (q (w 0x12642cd861d11ce 0x21ec58781a70f8a 0x17c4c689810b66 0x1bac211447d8b82) (w 0x23ac2dd88db0926 0x152c151842d07f6 0x185c1b8888f11fe 0xdbc53b8235067a)) (q (w 0x20c42cf859b12e6 0x694432819f0fb2 0x69c3e284990642 0x2c3c23e86271162) (w 0x17042d9887b131a 0x152a11ac05f1302 0x15b449544238c2a 0x16ec2de88db111e))) (q (q (w 0x13fc28c842311c2 0x4ac0328421084a 0x219412782350f8a 0x2c3c23e88b10c4e) (w 0x26340d281a71302 0x16740c285b310f6 0x24aa11ac05f0b82 0x236c447856d0a46)) (q (w 0x22c412785bb0b7a 0x21940c2859d0c3a 0x16cc43d8b0f034a 0x263411a855511c2) (w 0x108e02f85c11302 0xab424a86a90ecd 0x189c473838d0ade 0x3fc57b827f0846))))))) (q (q (q (q (q (q (w 0x157c35788e10982 0x2c3c19082350aaa 0x69c4c0859d0b36 0x17042d9887b033e) (w 0x63a11ac05f131a 0x16cc2cd849b0892 0x20143ec88310b56 0xab602f85c11142)) (q (w 0xab2211c1b908fd 0x11f611a844986f6 0x183c3d08af71035 0x20c42ce859b1162) (w 0x17c47388050fb2 0x239c11a88a108fa 0xfec234447d80be 0x23842aa80f715ee))) (q (q (w 0x26044c6859b08fa 0x11a602f88e7046a 0x124c375873b022d 0x155407b8af707f6) (w 0x239c234856f11c2 0x26342e089810b36 0x2a1a08bc23500be 0xa8c2dd88db046e)) (q (w 0x13fc28c85bd111e 0x22c4040824f0312 0x3dc2a6861d03ea 0x69c0c2855507f2) (w 0x26340d28865033e 0x8d445085b310f6 0x17c4c081170b82 0x15b42dd88da83eb)))) (q (q (q (w 0x45c0fa88e1046b 0x22fa0fac05f0ad6 0x167446d85230dfa 0x21ec4c681a510ca) (w 0x170447581f50b66 0x2a5c45f41f580be 0x45c2dd81f4846f 0xccc0608282822f)) (q (w 0x17042d9887b022e 0x9f2060c05f1302 0x45c4c0833305b6 0x17c2e085b310f6) (w 0xb2414240c18182 0x213c2448a0683eb 0x45c19980c103ea 0x16cc43d8af71162))) (q (q (w 0x17c2e0888f1302 0x22fc25b88da8183 0x141400386270b76 0x260408b8af7000f) (w 0x26342e085b310f6 0x263406082bd00be 0x952060c05f1302 0x7d637388bf1416)) (q (w 0x189a12ac5d10a09 0x22c2142cb0f06de 0xae44278af703ea 0x21ec060811704fa) (w 0x7d62e0805f0b66 0x1d5c2cc85190a05 0x115c26b83b50e7e 0xd0c17c82fb082a))))) (q (q (q (q (w 0x7d449a838b0366 0x247c0ae82851142 0xae4127884f0912 0x9f443280a50536) (w 0x20143ec8a2d0506 0x260457b88b1022e 0x17c43d80c1131a 0x1a060c5c10b66)) (q (w 0x2bdc0608333057a 0x16cc43d8981131a 0x1e08b805f0b82 0x1122060c56f12b5) (w 0x1c3db88e70ade 0x23842d9887b1302 0x2c3a0d9c05f0b82 0x15bc156405b80b6))) (q (q (w 0x1c1bd805f11ce 0x21ec003832b0be2 0x17c4c085c10b66 0xaf44ee81b283eb) (w 0x26044c688e103ea 0x16cc02f887b022e 0x17444b241b38b82 0x16c0d941f58aaa)) (q (w 0x9f4162891f03ea 0xcac08b898d134a 0x17042d9887b000e 0x239a02dc05f1302) (w 0x253454887c50386 0xf340498af7117e 0x16cc43d80070656 0x260402d855f0b82)))) (q (q (q (w 0x157c282805f131a 0x260408b898d00b6 0x1c195897700be 0x17c4c0887b022e) (w 0xdb2003c5c10b66 0xb2a02dc42904d2 0x7a417880a1024e 0x96c058405f8642)) (q (w 0x212a049c5b710ee 0x179444f40a186a6 0x28c03b41178bc2 0x6ce24d89de8147) (w 0x1a920e1c9fd1199 0x195a0fac5b104ba 0x289442542858802 0x54446e42ad909a))) (q (q (w 0x2b141a5894682a3 0x141c437885510fe 0xe842b086e485f3 0x28044e842fb9216) (w 0x9ec19a434389aa 0x230a19ac1310426 0xd4e45a8869137a 0xe7c1cb81490121)) (q (w 0x21bc1a5887e8123 0x13c42d488f08293 0x235c2d488e886db 0x14c07381e486df) (w 0x14e37786f50d3e 0x79612d81911579 0x291c52280131575 0x1c644a787510e76)))))) (q (q (q (q (q (w 0x194a1c5c71512aa 0x17f21e6c6010976 0xf3419182c10742 0xc8e24f88228583) (w 0x38a20ac0c51399 0x12344fc81470f6a 0xa02071c0f9059a 0x81c1e881871552)) (q (w 0xb3404680fd01c6 0xbd458440e3818a 0x14c405b869281f3 0x24fc47783a081fb) (w 0x51e06287b7058a 0x81e19580b70bfd 0xe5c097821100c9 0xb2a1cbc4290732))) (q (q (w 0x4cc1d080bf0412 0x23340e1820e8597 0x83e003889910e6 0x44224c8390f5d) (w 0x29aa008c5751182 0x1e8c36180850baa 0xbf442f87690c1a 0x54222bc55506ae)) (q (w 0x54646e8a3513ca 0x16e416682c708ad 0x1d145644457955a 0x1eb44b585c51082) (w 0x7443d187a105ea 0x54400385b9142a 0x217c17e835702a3 0x2bcc31c44698b72)))) (q (q (q (w 0x70a23ec0070c1a 0x217c23e8a150e9e 0x88442841c395e6 0x23a4451889110ce) (w 0x1e543d6800e8913 0x248424485e90386 0x1c234895915e6 0x47455685b910be)) (q (w 0x155422b86f909fa 0x4762ac81cf0aae 0xbf41ab879f02a1 0x9fc27e82c70b96) (w 0x474134813313ba 0x217c0e785b9155a 0x15d44f6411d8aaa 0x1e3c4a78a1482a3))) (q (q (w 0x1e8c2f483648387 0x29457983410f2a 0x241c163800704fe 0xc7c2aa885f039e) (w 0xf521a0c11d0aae 0x7cc0cf8a5703de 0x3be23e80ee83df 0x73c178812b1606)) (q (w 0xc7c3b48aad10be 0x155c08e8aab0aaa 0xeca178c341067a 0x3ba1abc4fd0076) (w 0x1dc1ab89a7018e 0x15241bb814f0176 0xcf403f82f103e2 0x1da4556885f039e))))) (q (q (q (q (w 0x2aac2aa831f03de 0x1fe08e83410aae 0xecc3ca83d90609 0x2bcc49084fd0bd2) (w 0x2c0c4d38077000e 0x4ac260810d0a92 0x73c03f82ed05d6 0x7bc3b4885f0ab2)) (q (w 0x4745558555063e 0x16d42dc83410aae 0x2ee0cf818280ff 0x11c44cb80d91089) (w 0x229a077c9d91446 0x32e42288850196 0x476459815d10a1 0x23020f7c3831151))) (q (q (w 0xba2178c8dd096e 0x52443542e98bae 0xc162c488e88293 0x7462d6830b03a1) (w 0x2ad40e882f910ed 0x222c2ba800883a3 0x12ac0e8886b10ae 0x96c14f84228013)) (q (w 0x21bc42c888303a3 0x12ac0048ab9115a 0xc8a004c85f0f7e 0x16b452882f98aea) (w 0x1c1c00483050292 0xc7e2aa85b500fe 0x24b43cb875706a5 0x524182831f116a)))) (q (q (q (w 0x217c03f87070012 0x50a004c5550b6a 0x21fc43488c3146e 0x2a5c043414390be) (w 0x200444584d3148a 0x15f42bd894f1416 0x11cc3c787990aea 0x52624f844f0bd2)) (q (w 0x5260a482f91175 0x26fa17cc7070b5a 0x2b14438831f8a9e 0x1c1c42f814305f2) (w 0xc7c46042f985ba 0xbe447488dd1546 0x4542aa870710be 0x241bd85b500fe))) (q (q (w 0x16b443642f9839e 0x70c44089c906aa 0x1fc17c8a4d07d2 0x70e2da855510be) (w 0x18320a1c14311d1 0x1fc000814308ea 0x70c004837b10be 0x293a000c5b50aaa)) (q (w 0x21fc43b8ac50e52 0x1fc000859d0b5a 0x155438381c310be 0x2a8c0e840018b6a) (w 0x21f446e889110ce 0x217c03f800111d2 0x60e185b50aaa 0x50e47485ad02a9)))))))) (q (q (q (q (q (q (q (w 0x70e3b6894f031d 0x1912000c5b90001 0x230442881d1890a 0x210a17cc8e911ba) (w 0x229a18fc83d125a 0xc7c2428871125a 0x1e843d6896b01de 0x221218fca7f0f46)) (q (w 0xc7c0164341800a 0x217c3b486250ba6 0x1fc00085330b6a 0x11d450a402d8aaa) (w 0xbe452b85ad017a 0x76442f8393071e 0x20cc2da85d30072 0x1e7c27e802d05a2))) (q (q (w 0x14cc03f81cf0aaa 0x21c2016c001008a 0x16b443f88770c8a 0x16340a440399392) (w 0x4543048ac50b5a 0x133c007807f039e 0x1e643d6894f1416 0x127c01c87950f1e)) (q (w 0xdec016847900fe 0x15542da82f910be 0x135424f811c801f 0x230201cc44f0e82) (w 0x1eb439e80390196 0xb423c800f01de 0x16a007c5b90aaa 0x253c50a860d067a)))) (q (q (q (w 0x12442d68a090f1e 0x1204008402d8932 0x4647488dd1182 0x217c3128833005a) (w 0x16d42dc84630ba6 0x3c24680c305aa 0x14cc03f81cf0aaa 0x24441b2400f8002)) (q (w 0x27fc463402d951e 0x1e3c4a780ab119a 0x1c072802d0bd2 0x2242016c85f15e6) (w 0x21f446583651566 0x217c57987dd1012 0x57c34386f48073 0x1074519813b078e))) (q (q (w 0x11c40168acb015a 0x1c23d845508da 0x1e543d6871915e6 0x83a016c7991416) (w 0xe42f4802d0c3e 0xdec2da885f0b72 0xb6579800709d6 0xcec24a82f30221)) (q (w 0x11b456380ad0ebe 0x10744f581ef10e2 0x1b5c3d684eb099e 0x11543cc8a0b0f1e) (w 0x1c645178459003e 0xb457980070f2a 0xbc2016caf305e2 0x2bcc003802d0bd2))))) (q (q (q (q (w 0x232a016caf306be 0x175c17840398bae 0x14e4579802d0072 0x45403f8001001e) (w 0x7fa000c555039e 0x231c42388b7090a 0x126c4cd402d919a 0x1fe15784f28073)) (q (w 0x1da04ac09500ed 0x43c03b40ab8172 0x2f608680768173 0x152a03bc0bf00ed) (w 0x146c52140bf8b0a 0x4262ec81088197 0xd0a086c4e10afd 0x2614014410f8906))) (q (q (w 0x4462d983c88053 0x1eea08ec5b103c9 0x148445f413b89b2 0x21920afc8db0293) (w 0x1e434941d986e6 0x15cc2b8824480f3 0x9620f2c5430a8e 0x2b5445841ef839e)) (q (w 0x9d20ffc87b111e 0x2b9a107c2610152 0x245423f86c50b42 0xaa412d834b0372) (w 0x1eb40028896848b 0x22942ba818f0f46 0x1daa130c89d0b6a 0x8c22a42a98936)))) (q (q (q (w 0x146c41687a30e32 0xb1c40140238936 0x218c49c871685e3 0xf3457786be85e7) (w 0xc7e502800485f3 0x148c122433b893e 0x16dc13042458aea 0x66e0cd828284c3)) (q (w 0x273a1a1c2b9030d 0x139c46843538386 0xd7e491891486af 0xd963e28b030579) (w 0xe842fa81a704a9 0x141212ac2fb06ca 0x69c25d82bd08be 0xe840d382830742))) (q (q (w 0xdce1e88a8086cb 0xf84458437788ce 0xdcc230850504f6 0xccc221437386ee) (w 0xdcc15e8377818e 0xe84198836486e7 0x197a1b9c37306cb 0x9fa1c1c82d13c6)) (q (w 0xe3e14081a70c6e 0xe4e2ed856f125d 0x23721e4c52f09fd 0xdbc0aa43cd9546) (w 0x237a1b7c8c302ab 0x127c45943d5895a 0x122c180820487c3 0xf562db83d4840b)))))) (q (q (q (q (q (w 0x2421f4c7b90dcd 0x2461d082690422 0x23621eac5b507a9 0x1c521eac3d50b6e) (w 0x3fc051441d8c86 0x34c47a4423819a 0x1124461444381ae 0xf542db88df09c2)) (q (w 0x109c05a444991c6 0x70e0e18596884f 0x15342a8843f081d 0x115e062838e881f) (w 0x16dc46682ff11bd 0x24ec0a144619186 0x38c43f81439186 0x11a622485b908c2))) (q (q (w 0x10c209dc1b90275 0x153434c856b0ee2 0x14b40c287830396 0x72e43488b5049e) (w 0x14141da86ff07e5 0x4ec46b80090396 0x16dc46f81b907c6 0x1124296844f08d2)) (q (w 0x21a414f88c30902 0x224c23080e310fe 0x1fac46f40098b72 0x2442988c30b6e) (w 0x97c01a400990d2 0x261422680ad0fe2 0x1eb438c8a3908f6 0x2b63d38a0b0f46)))) (q (q (q (w 0x5209dc58b0a95 0x31c15e41cb81b2 0xd940628466849f 0xe961d2840484bf) (w 0xe3a1f9c447099d 0xf5a218c45f08ba 0x1fcc21a83c70dee 0xe9c249846d082e)) (q (w 0xf5e44a87bc878f 0x1f412144178542 0xe6c0b482310102 0x20143ec88f480fb) (w 0x14500898a8103 0x237c46184790463 0x123442988b502ba 0x50c224424388c2))) (q (q (w 0x23f20a1c24308c2 0x50c43f81550a66 0x24ec00482d11186 0x16dc12184610892) (w 0x119425a8afc8287 0xb5406281870e26 0x90e275836e82ab 0x1c9c2bc857700a9)) (q (w 0x144a2815702ba 0x22d440688370462 0x230c1f1844f0902 0x136428d82431276) (w 0x11842248009038a 0xe84276405591be 0xdac31f84630e7e 0xf44290806500e6))))) (q (q (q (q (w 0x6640d183b5079e 0x3c28084ff1186 0x237c02a88d70a66 0x118422481430012) (w 0x87412840098b6e 0x1562db8830801f 0x25da039c5750385 0x8760d281438656)) (q (w 0x17fa118c0bd00c9 0xc6c3f4824380b6 0xf4405a828286d7 0x1ca1b7c36508ce) (w 0x1543fb80890116 0x134035804b009e 0x20c2039c06700d2 0x148441040898b6a))) (q (q (w 0x1fdc044883700e6 0x1ac025804f00aa 0x12e0338069009a 0x25ac0038af30bd1) (w 0x1fc406d841c809b 0x42c2058064809f 0x1560f981ed0172 0xe8446482ff117d)) (q (w 0x7b42dd860311b6 0x42c19c85ff0c36 0x19e1b882ed05d6 0x219447089d31141) (w 0x99a034c11711b6 0x1f9c289406b84ca 0x1e8c01880330aea 0x11dc39387590f5a)))) (q (q (q (w 0x2032017c033005e 0xbe402802f0b6a 0xbe01785b71001 0x2012018c61d040d) (w 0xa2400c402f805e 0x1bc3de403388e2 0x4c523898880df 0x284446f4073805e)) (q (w 0x22e50d88a08113 0x11e447587130f19 0x1e8c3d683408173 0x2c42da8009105a) (w 0x11ec01140b18b72 0x229c17988448047 0xbc02589288217 0x7ce02587fc822f))) (q (q (w 0x192201ac02f0069 0x12c32542078096 0xd06025864c84cf 0xdc6025802f0ca9) (w 0xe6e017804b0cb1 0x102e017804b11e5 0x18c220ec02f0c51 0xbc1f64449805e)) (q (w 0xbc31943ed8096 0x21e017808688bb 0x322230c02f1585 0xbc34240c98096) (w 0xbc01344698096 0x12c02c40278096 0xbc40c4059805e 0xbc2b244738096))))))) (q (q (q (q (q (w 0xbc025810088eb 0x12c01783508203 0x12c017802086a3 0xbc02582468043) (w 0x11f6025862e848f 0x128a242c02f0ffd 0x12c00e44898096 0x12c01783de803b)) (q (w 0xbc025814087bf 0xbc02583dc8283 0x176017805c87bb 0xa121c5c02f0715) (w 0x792142c04b005e 0x14a0f2c04b005e 0x12c10240538096 0x12c2214205805e))) (q (q (w 0xbc0564443805e 0x12460258a8a815b 0x1aa025c04b0101 0x11ac54c402f805e) (w 0x6e41f180ef108a 0x278428685110b4a 0x18243d186c30f5a 0x16e42db85750372)) (q (w 0x1ae05885b50012 0x216a040c7290f0d 0x1ac430883b03a2 0x1c1c2da885f0012) (w 0xdc4103406b8b6e 0x11ae20e820683a3 0x2bfa251c7951411 0x201c05644ab884a)))) (q (q (q (w 0xdfc3d187ad09b2 0xca419c437f90ea 0x12641bf82c7127a 0x18842db896d0be6) (w 0x267419482bc86ff 0xca631082c7127a 0xecc28181990145 0x11b422a83d9076a)) (q (w 0x174c0a7841108f2 0x1c429983791382 0xe5c1cf822f04a6 0x1eb438c85b50b72) (w 0x9a42db800108a6 0xb4416982ac829f 0x4cc097812b029e 0xaf42af80010ac2))) (q (q (w 0x53e31080b10b6e 0x3dc43c845b0159 0x95c2ff89270956 0x18842db814f0c0a) (w 0x13ac22987a313c2 0x207c2fe414f8652 0x8bc24c814e845f 0x17fa0a7c62106fe)) (q (w 0x12e41d0832d0ac2 0x2884117c22f04a7 0x231a12bc6210b6e 0x95c4b6893b14d2) (w 0x5840a742578b6e 0x184c3d187ad04ae 0x16d40588009103a 0xd541b5826084af))))) (q (q (q (q (w 0x2c42da8009067a 0x1eb40b042ad8c42 0x22405887a3029e 0x16e42db8575118e) (w 0xf5449d85b50012 0x98411682ad04ae 0x2262da80b10012 0xe7c2ba82d30141)) (q (w 0x107c5628169025e 0x3409288d506c6 0x17cc04480710636 0x95c2b583d51276) (w 0x2c42da80090b6e 0x22e2038c2ad0c42 0x25ea044c8cf06ae 0xbc2044c0890b62))) (q (q (w 0x224310822f1276 0xf5430987a313c2 0x16dc003893b045e 0xab431085b50012) (w 0xc2456d407180e2 0xeb422e867c8113 0x12740ac8493020e 0x81c059827305ee)) (q (w 0x28633181670112 0x22b4092c005114d 0x37406d80a1029f 0x1bac146828f02ee) (w 0x53a050c79308a6 0x21c2050c0a1053a 0x16dc43b8159800a 0x36c126847682c3)))) (q (q (q (w 0x1b0c27284e3083a 0x120445d41678f5a 0x36c20e83ab08da 0x22b43e8896902ee) (w 0x242db80a102ce 0x1b0c35b85b50162 0x1f0a050c68b0f5a 0x58405084f515aa)) (q (w 0x1eb42da80b10012 0x1e8c3d486410f42 0x16d400485b714fe 0x49452840a18b72) (w 0x1eb405081618696 0x16dc53f87a30162 0x2862dc85b50012 0x409d416780e2))) (q (q (w 0x10ec0c48401117a 0x16d42db842d088e 0x81c12383068003 0x12241b883af07fa) (w 0x174c38d83b50002 0x216c064853305aa 0x6ec0de80db0112 0xc0c4b4829d048a)) (q (w 0x18d43e3848d0fa2 0x19043d387a5108a 0x1b0c39b859d0f52 0x1eb40b380050162) (w 0x1c42db8a7f0f46 0x16e42da80090aea 0x3 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,42041886253730193680494468373477310514),(1,96718751334932021290401817),(2,22952075337),(3,1736821),(4,17047691390),(5,1720444884831445023),(6,139104932552885),(7,945878073062343710904634671144),(8,139654890045564),(9,210015244730415),(10,69824894451734),(12,25636626494),(13,414377898653687833),(14,911155303937171223786922713097),(16,881444743842984925566052040722),(17,572020931263504469),(18,3763424048353619796005),(19,59152998826988956211924557400631296004),(20,6896269359053812223692731379671093),(21,1784990711030321825157200134438920),(22,9371981933919195037780),(23,1787965339641208836),(24,9408979015304142561449),(25,14094852773211552555063),(26,948298946019862729402987462660),(27,873798943896707223),(28,1585315453050822687),(29,15436726471),(30,99136972084698533870510148),(32,1657385140911349801),(33,7870268199237872552337504540499990),(34,1245321),(35,12886352043),(36,1712334),(37,74956278805445373977673746),(38,1878139597306699898),(39,3394597273062701703187),(41,856752735212452638628373610500),(42,8670884048183659585691),(43,572015983528304678),(44,124825649640845720762671108),(45,1067474620675244219),(46,4259921471596003737761052689113708296524890116),(47,1139513522210029732),(50,13691617436),(51,9408979017502830321823),(52,74962034928263685053775927),(53,1135044006570557543),(54,136355147186275),(55,4686022484459266727991),(56,1139547607875403826),(57,4683676501636694043772521382469983175081967640),(58,180326819766340),(59,959373385405841557),(60,70126220964851971555500201),(61,959378883769442473),(62,633902376256414133104963551392),(63,89464347867006408832876569),(64,314473646274736963223181312038),(65,1139516821147672730),(66,93700237387201062685048934),(67,23576414872910430543773720),(68,11806208975238511108125),(69,136351925583923),(70,1376393),(71,105563922088088),(72,633901773416957429610569990296),(73,136901278089267),(74,13020446739),(77,188022394150931),(78,6912966729),(79,15532383704339938705427),(80,75263491448776159084314674),(81,873787398487720084),(85,959373384130699413),(86,948298946610194572409150439477),(88,2039862),(89,10182981046451145187346),(90,139101912670389),(91,9335119981415266427049),(92,136354207277145),(93,1031423831880024227),(94,873801142919995547),(95,1148547663124029642),(96,4685954937062328590391),(101,13134604254669602988077),(111,10256632915856673923090),(112,3137899),(113,9187437915495692828825),(115,23220150301),(116,8486529178192841777176),(118,302088503152144546215898980402),(119,1540357528612962392),(123,1062978718233215141),(124,1139539913106227261),(125,2810185),(126,9335092958717990576297),(128,22972025808632253532823556),(130,13208364209916566904867),(132,1711436584052072507),(133,864774699862261815),(134,4685954937063872331846),(135,43984156360729),(136,36875853474462535420100633),(139,12765628834748633014276),(141,103672288686263899444379740),(142,36876074875930963540877353),(143,1878064823469400114),(144,9372062984418702458996),(145,14020088513050674896941),(146,188029374095424),(148,15496985502535319003191),(160,1032557449865708255219884245013),(161,1139516820879220900),(162,36876517624813632090587186),(163,77380661434341675719106713),(164,16643858535),(165,9445737374571684036767),(167,188031924961344),(168,108203546796935026034794537),(170,76171514087164975011668121),(172,188028568789044),(175,16644882537),(176,103371643944115893367726135),(178,88521290514584),(179,76473745528539687521517618),(182,4685999976358949240894),(183,927847638929727662),(189,4686022490507788853321),(190,126034132481866612198375459),(191,1026915284316119205),(192,16913465467),(195,959370087072440473),(196,13826089157),(198,76473229091775317286486184),(199,25636626542),(202,14020088513049668263981),(205,846776247359135892),(206,1062977070777606307),(208,846777897163530409),(212,1121513417821560985),(213,1026915284316102818),(215,9150422830154710188057),(217,38387674813753077929615415),(219,13208440770560342220841),(223,10847144907794660253730),(225,572017632795557936),(229,572005535348875289),(231,130307900350620),(232,23576857594774246886965252),(235,9372062984418836545624),(236,16644374633),(242,7342534366232986308240097849524228),(243,229256563482677),(244,1139513522209980564),(245,846779545894019226),(247,8671014675665416265884),(249,255039224581425708654999519236),(250,15790962421781829738549),(251,50581897404441),(254,572025876112662581),(255,74960485185585410051358742),(257,1144050657680343103),(258,871533969051320869675686109188),(259,1747438439814627332),(263,93091568137788305277485075),(267,9445800424966601416864),(270,9335083931726855446697),(271,188022394527811),(272,4685869343928719056921),(273,11437233557518980341782),(274,11437481256048577101871),(275,1067478467288015010),(276,128452426897000134244384806),(277,8744783632613942771860),(278,572020930927616055),(279,1153060608197435585),(280,7527145383217088184475),(281,9372062949229632094230),(282,140204376449131),(283,193530690240537),(284,136351522463861),(285,1144045712696787135),(287,4685887374271825059899),(289,77380587503239197487497403),(291,23576857680345388586074116),(292,13134563722822712467501),(293,1657381842846064681),(295,9335119980317096976533),(296,11215908654132681343016),(297,9445872502353929347265),(298,9335083942722307317941),(300,8707908163812835369116),(303,9335083942722844139673),(304,16711630906),(307,1769956437951479812),(308,15906611389),(311,11363464596172608667668),(316,130307430326466),(322,32341532893492160984481796),(325,210564664754202),(329,210015244607550),(340,56631627522121),(341,228705801404496),(345,424723571548086910147900385797404736290836),(349,140201558548671),(350,139104127590556),(351,1720444884831682607),(352,1153060608600088763),(357,76472712510875412037148821),(363,188022394576969),(367,3837386686476617023510),(368,1153060608600088769),(371,1139547061073256554),(372,68727262117962),(377,69823350890521),(380,1153060608600088757),(381,1153060608197435579),(382,1144019870952112191),(383,6912909385),(384,23622918173),(385,1396151622304178207),(386,9372081002115880681535),(393,526977786150576169),(395,1067459227311104173),(398,7527113854721228750996),(399,463921345060216864),(401,69827377922158),(402,139101912670395),(403,112163139592373),(406,139101912703165),(410,864795044787560597),(411,623988580810597178802244591769),(412,139104127639708),(413,563006584176320544),(416,1783467236833591300),(417,959370087005331609),(419,4280126567442262048818),(420,4612235521360178937906),(424,1765453939111059511),(425,572017632795435049),(428,1603340297994412073),(431,108504892618946119511457833),(434,1139536614638919861),(437,1153060605781328059),(438,37783433336941037987790884),(439,9335083942721837367444),(440,213860246470686),(441,9335083942722575704128),(442,35363773763648727489634329),(443,76473302878761508870201501),(446,23623016528),(448,911230258223485097777289502777),(449,69825901404198),(453,56660919495873589183570936809113706520),(455,8449581680388824539284),(457,1630372891277959242),(459,77379997207428838781845688),(461,217708537167902),(462,572024229798281295),(464,139103053717676),(465,12544348968460132917321),(466,12175328513094859710533),(472,932356736383549611),(480,202866070061136),(482,11953868503918762827842),(483,471007622790105179924703736463027156959236),(484,1121526065091354820),(486,1144052859253260399),(489,36876517611301183605473330),(490,16712024175),(491,571989592027619350),(494,255037713608641146354984435716),(495,61151627471804742885188874239884886020),(496,138551350763584),(500,176477522493472),(501,1603338098971156521),(502,1039901975159874287974450872324),(505,193520221225039),(506,103669226351078687398985736),(508,1153060608600219829),(515,1058471820406661315),(517,215509513912350),(518,1139516820879220884),(519,1062978718367498410),(522,959367338091905177),(523,4685738737340367708182),(527,1153060607056380060),(529,873787398084059159),(531,1139541011074621621),(536,8449604198387833831605),(537,302092432493153738530226774066),(540,6936804533563641110676),(544,14130755460096376717354),(545,23576488659887274802208772),(548,1787965338231652356),(549,12101519024299509882950),(550,23623016525),(552,1117022463516860522),(555,8449581680388824539289),(560,1769970185537732612),(564,963211045193030827897044484118),(565,22972025741072761161400324),(567,9445872512798752776298),(569,20273079950279260567146877091962044420),(570,1751955787028250628),(574,188186230592479744849797677060),(575,314473646274547786197221392422),(578,247610980104290664208773824516),(580,6287802016356599351717242599784452),(584,188186230407953749620159610884),(592,89464237186550213114118180),(593,1891581670873530460),(599,1531272257522278429),(600,572024228791574601),(601,14094370921041806483578),(606,995414279200546964),(608,112161730027669),(610,228706942402670),(611,13208985778141923180582),(612,1153060608600219861),(621,4685995471109853323332),(627,196819762864201),(632,1603338648727093284),(634,188421),(644,1044961019980849315),(645,13208440771110232670287),(655,1612347497383387177),(658,108202661326181395658629161),(661,572020931531956274),(669,14094870821151811035228),(674,1116998272919437369),(681,130857655943341),(689,138554371817700),(692,9298230999068846948554),(704,1153060607593382069),(707,131407344877727),(723,1945622117018779698),(736,1736788),(737,3137917),(739,93696436745360302324047897),(740,93696436785893249061896230),(742,8449527623449400746140),(743,69826169610281),(753,35062796826967965484671026),(759,846777347407585433),(765,4685968426419324624922),(775,1720444884026400827),(776,13355969691002438377517),(789,7464694290217468974271420028043311),(790,11806208973589243666463),(794,9371981916322646179892),(795,8449581680389160009876),(796,1724947384947867740),(797,3948067158066706645062),(798,93091568025198314593132563),(799,3481929),(800,3547457),(802,69825901297737),(803,1612349146718330947),(807,3137883),(809,1153060608599883932),(813,36876517624813079113383977),(814,11806208975238712434729),(815,1612358492500041766),(816,1909593319999815730),(818,1459212463790161989),(819,3252501),(820,2031705),(822,3186967),(824,11806488200064876847145),(826,11363640238757300838436),(827,3547417),(828,3219739),(833,1612349146651205705),(836,1860053724098740274),(837,1896082521117704242),(838,4501487494674153619497),(839,3186983),(845,1031427681043259561),(846,3547433),(849,102266796671027),(851,3514711),(852,3514715),(853,2974011),(859,3449141),(860,1139516820744863892),(862,3547445),(865,3449143),(868,3547447),(870,3252537),(872,3416379),(875,3383643),(876,3219773),(878,13208364209916567019555),(879,572024230268043286),(880,107900688152732862616363049),(884,210015244263483),(885,3416411),(886,1878068122608222258),(888,3219781),(889,1139516821349032106),(894,4058752127208774107209),(895,22079660105),(896,210015244263479),(897,188022394380319),(898,1139516820946329748),(900,918837140670292132),(901,3219787),(903,1139515171880214698),(904,869298094457921684),(905,990910679572979865),(907,1720444884831707191),(908,3449173),(910,210015244181551),(911,572020930927640626),(912,227055057166361),(919,869298094726373530),(921,7181492297),(922,24764211307),(923,11437553318590417354777),(928,23623073865),(932,3416421),(933,3449189),(934,1153060607593291933),(937,3383655),(939,3481969),(940,3481959),(944,3416427),(946,3481963),(948,9372081002115880910972),(949,463926293131075657),(953,230905965535294),(954,9335083942723447980188),(957,4686036008453496381495),(958,22951682073),(959,302092432050377829318459424818),(960,4685954935412054540329),(962,22951927830),(964,1544804499566002268),(966,16644243545),(968,1531279404817883209),(969,1396149973036736537),(973,2109509264688748565458302802247688),(975,118761551593629),(981,13134604255219358687267),(982,3449175),(984,15302197353),(985,229256362426442),(987,1148557007965921461),(989,3837386691975181836326),(990,210015244214327),(992,1071986469458370723),(994,1139540462862295221),(996,125355802558629),(997,108203546810446375008264233),(998,107900909315479171452280868),(1000,11437553318590417379366),(1002,959366237774971033),(1003,1031445275242684564),(1005,1720444885033033783),(1014,113262516822174),(1015,14094177265709348806778),(1016,12544200349672429494291),(1017,30529029738405540388814852),(1018,30830375736082308503060484),(1019,569483248557709473859642834972),(1021,1630370142498906186),(1027,188023401259081),(1029,1585317651738533913),(1031,202326783410280),(1032,136355146358895),(1033,1720475121737015355),(1035,1031441426213814467),(1041,572025879938318428),(1042,7342299594476929957976),(1044,16644890678),(1045,194072326127678),(1046,25636626535),(1047,22952861784),(1049,16711581748),(1050,28790546505),(1070,1153060608599826555),(1071,17047715963),(1101,193519952699465),(1109,8744747601617900372123),(1111,8707921659766498492578),(1130,1139541563380555949),(1132,128658296529007),(1141,16644735065),(1142,136354878750825),(1147,93696437020085377554636822),(1148,1711436586065240093),(1149,869299194237984922),(1150,1044961019980849321),(1151,13825851550),(1152,3383607),(1153,1067474619869798548),(1157,1153060608197492923),(1158,112163139592379),(1159,69826169864265),(1164,14094870821151811035261),(1165,11437260579666835947545),(1166,3481957),(1171,140754468577483),(1175,13355992209000575574090),(1176,13355992209000575574058),(1179,13134604255219493412900),(1181,1139547610694721729),(1183,1153060608667197621),(1184,1139539911093215405),(1186,4058752127208774107206),(1188,1153060608600219836),(1189,3514697),(1190,1148557009039884481),(1191,3383679),(1192,9445881522747860549825),(1193,66801121486520940615868564),(1194,3416405),(1198,8449478083853298245780),(1200,9372085536505458294971),(1201,1148524020402397338),(1205,3416445),(1207,572015983326568489),(1208,959372836119945369),(1210,210015244730447),(1212,918840439138066596),(1214,64382827035356422594650261),(1215,13134604256868827963460),(1217,138555109572725),(1219,3416373),(1224,1116998272918429749),(1225,959372835851509917),(1226,4685954937061321957417),(1227,188023401283657),(1228,846776247090618516),(1231,777501304935034430072732221466),(1232,1531292598688980997),(1234,918840439003709588),(1235,918837140468826260),(1236,1677910021),(1237,36876517584272436398317593),(1238,13208364209916567371849),(1239,25703415878),(1240,138555109965941),(1241,228704593313872),(1242,3383639),(1244,572024229798158398),(1245,202317119430704),(1247,202317522337865),(1249,4685968449511686225982),(1250,918840439003750548),(1251,1585315452245516313),(1252,25502392436),(1253,25636626539),(1256,188022394380313),(1258,1031424932129874068),(1259,4501528025423881486386),(1262,121508182917277),(1264,3449191),(1267,1062977070777606313),(1268,1062978718233223341),(1269,193520221200457),(1270,108202919607636519910039593),(1271,1121502422705283220),(1273,959372836052836505),(1277,210563859546192),(1279,210015244730471),(1281,136354744139893),(1284,1711437685778710620),(1285,3514721),(1286,572025876515315737),(1287,6789122479188067024919),(1289,1062976521021980841),(1290,14094348402495188885626),(1291,1445725306756800571),(1292,4685869347227254013977),(1295,14020088513049064382517),(1296,188031925125204),(1300,12544308443210513555533),(1303,1736793),(1309,202317522329673),(1311,9150157084788997619774),(1314,1720444884831625247),(1315,15495828038947439312925),(1316,130307833233565),(1317,14499618266382263214146),(1322,69826169864240),(1324,210015244607591),(1328,4501528028172660531250),(1330,1121517267789979801),(1331,11437233557518980358191),(1333,93700237387201062685179976),(1334,1139539913912131748),(1337,202865801560096),(1338,396352505296379929),(1339,8633923006041897058458),(1340,1117013668162732213),(1341,77378373745326615895974041),(1342,1661898089676259390),(1343,14094348405793723768954),(1344,1139540462862434485),(1345,1153060608600244453),(1346,15237533081271313850421),(1347,93700901641122295193231401),(1348,255045269468908817517598138409),(1350,911220587038311619379467845680),(1352,1139539913710731452),(1353,1396151622572630041),(1354,126941712357858113074143258),(1355,193520221102105),(1357,1116991667460038697),(1358,1544801750182805554),(1359,15348812592089882681446),(1363,202317522337869),(1366,136904567070889),(1368,58487898014120253227627536448999325700),(1371,767586904509744824182049849366),(1375,127558718357677),(1376,8671001150021382283420),(1378,1035926878865449012),(1379,188022394101779),(1382,1657385142924615721),(1383,13355992209000575590442),(1385,572015983326740542),(1387,188572150399008),(1388,93091014622876103306788884),(1390,16644866153),(1392,9335097462319430074524),(1393,1148557008972718273),(1397,1116976274834137143),(1398,23690149910),(1400,77380587480732194064212121),(1401,16913170525),(1402,125358553464925),(1409,71637304411861566203797661),(1410,1044961020584829097),(1411,69825901404233),(1412,1139539913106489500),(1413,210563859546185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2223706 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x445c85b10c69 0x29fc3d187ad000a 0x1c40b385b90b6e 0xf52000c5b50012) (w 0x2a341c280c301f2 0x226c24c824708c6 0x22ec24087410962 0xc0c14e848d0112)) (q (w 0x43e988771096 0x1e8c36180b10e6e 0x1e9c50587a50eae 0x16dc53f87a90c82) (w 0x16e403885b50012 0x29fc3d187ad029e 0x16e42da80090b6e 0x1eb4058816100e2))) (q (q (w 0x242db8a7f0f46 0x62dc80710b6a 0x29940d485f915e1 0x42a044c48d059a) (w 0x2c400485751476 0x2243d287570b6a 0x40068089010a 0x16dc53f87a30d86)) (q (w 0x16e403885b50012 0x115406d84848003 0xbfc23d8785089a 0x1c57a88c50f9e) (w 0x2ab44dc8a6a810b 0x139427184d9010a 0x1eb436187190162 0x29fc3d38a0b0f46)))) (q (q (q (w 0x242dc82fd0b6e 0xf1a042c00d0b6a 0x126c0d980db0e82 0x231c456847b0f0a) (w 0x1eb405880850fa6 0x282c3d086eb0f46 0x1c2db8a7f0f4e 0x2162da80090b72)) (q (w 0x11ec454834b156d 0xa401a408988e2 0xfcc43887a30e32 0x2884236849b0e82) (w 0x1a2c3d38a0b145e 0x1eb404484f5000e 0x2453f87a30d86 0x4003868b010a))) (q (q (w 0x16dc0388a7f0f46 0x16d405880090b72 0x62da80090bba 0x18243d187ad02b1) (w 0x9840068093158a 0x42d1825b04c6 0x16d405880090b6e 0x16e42db80ee8003)) (q (w 0x12344a98a64801b 0x3402681a9018a 0x18243d187ad0f42 0x16d4000885f0012) (w 0x31425e8336801b 0x1aa014c71313e6 0xa4074884b155a 0x16d416380090b6e))))) (q (q (q (q (w 0x28bc3be80298002 0x1eb4058800d08f2 0x217c00486090f46 0x2302006c5b50002) (w 0x1eb400688dd000a 0x242db86090f46 0x3600085b510be 0x1344f78315153d)) (q (w 0x231c1c58459014a 0x217c05880090aea 0x1c00683cd06f6 0x44198a2f15e6) (w 0x2742026c5b70b6a 0x2bcc517804d0f12 0xf340588009000e 0x42da85b7001a))) (q (q (w 0xc5448c404d9066 0x1eb437587a3142a 0x242dc85b70e46 0x1ae00085b510be) (w 0xa42ba848d1095 0xf34026806b0efa 0x242db8833001a 0x3600080b10b6a)) (q (w 0x1cec3d0877d00e5 0x1bb4345835d0e46 0x6c01640298e3e 0x4c1cd402d81ca) (w 0x136401a8449148a 0xa41c589a109ca 0xe7412d85ad14c2 0x21a026ca2f009e)))) (q (q (q (w 0x1e8c523800b06b6 0x22dc3d6833b1372 0x16b41ce804d1442 0xdec004802d145e) (w 0xb639e80728017 0x1124186817104e1 0x11c41cd87f70512 0xb435b87ad05ae)) (q (w 0xe9c3068a450026 0x1e4422a83a3006a 0x6c027838b095e 0x1f4c46388bb0052) (w 0x16dc5798a2f0016 0x442f80090b72 0x2c412d837b0b6a 0x2ca005c00d0b5a))) (q (q (w 0x5c433a8275061e 0xe6c35b86670892 0x1834009802d0512 0x4e06d85ad04b6) (w 0x23e4091889b1561 0x1e843d3896b1416 0xb5c23887030026 0x127c2408029043e)) (q (w 0x172009c25b0b5a 0x1cf43d185ed0246 0x4c39187ad12d6 0x22ec24f85ad0902) (w 0xdec000885f0162 0x1f4c0058453001a 0x2e2da80090b6e 0x2c241811b13a1)))))) (q (q (q (q (q (w 0x2424f81fd04c2 0x16d4000885f0162 0x18e2005c00d0b5a 0x3424f882d0b5a) (w 0x442f800b0012 0x16dc008400b8b6a 0x2e000800b0b6a 0x11c43d687a30251)) (q (w 0x2c400480d90906 0x42a006c5b50016 0x210c425834b1372 0x217c05880090b6e) (w 0x342da800b0002 0x16d400580010ed2 0x2bcc3bd400d8b72 0x16d40048001000e))) (q (q (w 0x55407140118162 0x3424680010b72 0x127c50f8832801b 0x1e844b58011001a) (w 0x217c05880090fb6 0x282008c5b50002 0x34437825b0b5a 0x442da885f0162)) (q (w 0x492006c00b0002 0x3400384a30f5a 0x16dc00888ad07c2 0x16d4000800b0012) (w 0xc144dc88c0801b 0x217c005800d11ba 0x16e42da80090002 0xd9c1b540018b6e)))) (q (q (q (w 0x2a6c447400b8c3a 0x39c142400d90ca 0x4e04586888023 0x119a00dc3d51021) (w 0x10f4024402989fa 0x19403b842b102e 0x31c28281a7033e 0xf44003836508ce)) (q (w 0x6aa016c0071502 0x266413c8215002e 0x1c06284670506 0x1360ab82468093) (w 0x1a02ec0c3026d 0x2512035c2bd06ee 0x1c62ce8437086a 0x25342ff84b90659))) (q (q (w 0x21600380738c3a 0x1aa044c3350a09 0x1412035c00706ca 0x454235409381ee) (w 0xf441e78065012a 0x2c615b88fc8143 0x205c1ee816b00ed 0x6f428640b387b2)) (q (w 0x3262cf859d044a 0xdd2071c00111c9 0x40af40e987c6 0x16ec50688e681df) (w 0x3e6447884f1162 0x3bc03c800101c6 0x411c8519000e 0x2774261407981c6))))) (q (q (q (q (w 0x403c81d881df 0x36c06e804a80f3 0xa3414781b1036a 0x14b4432410b8b3e) (w 0x48e00081d88237 0x31416481a50501 0x1c03c8123024b 0x1e607180010472)) (q (w 0x1bac23884230929 0x166c39e873b0f5a 0x1e405881228253 0x38c28c80010472) (w 0x2c6385840a80f3 0x1e603c80011361 0xb92091c00115b9 0x1b440cb84710846))) (q (q (w 0x1e8c3d087d50f5a 0x2e423383cb0c1a 0xd1425c859f0b36 0x4ee00380c51162) (w 0x19dc36484690085 0x1df4087872b085e 0xa942cf878d02ba 0x10e42780d91162)) (q (w 0xb20a7c0011405 0xb6003836500d6 0x1ae091807907f6 0x2860ef81e30141) (w 0x1b8c1c2862d048d 0xcfc05082e30da2 0x6642df888f1322 0x148429688db10ca)))) (q (q (q (w 0x21ec3ec859f0b36 0x48c00388a100d6 0x100420180011162 0xcb4109811507fe) (w 0x13fc45f83d115c2 0xbd409185190a02 0x1e400088e10c06 0x3dc5364155800e)) (q (w 0x1e428c83fb02aa 0xf4427f41558246 0x1c0aa8603064a 0x55609180790a32) (w 0x140445f81a30235 0x1e40aa83a10002 0x46e00385190246 0x119a0aac19903b1))) (q (q (w 0x1e415e80070976 0x18020acc1230236 0xaf425d81590262 0x48c03c80070236) (w 0x4043b0861082b3 0x6c30785fb0f42 0x22c447087d911ce 0x5ac300832d0b76)) (q (w 0x57e48588a110f6 0x183c458832d0c01 0x6c2a087650f4a 0x57c05085bb11ce) (w 0x56445f852111b6 0x242c450840307fe 0x1ac3ec859d0b36 0x155447085610abe))))))) (q (q (q (q (q (q (w 0xaf400384bb0002 0x566091811b00f2 0x40404f80cf109d 0x119c05280c3050a) (w 0x15842cf80a10892 0x78c0f080070976 0x1f641a0855511c2 0x46c15e81150002)) (q (w 0x238204fc12300f2 0xffc04f40a18806 0x16742a080a10c22 0x46c2aa88e10b36) (w 0x33e000812300f2 0x1c09387d70179 0x1743c9884e82bf 0xbbc447833d0722))) (q (q (w 0x33c450815f0e5e 0x1b0c3b0854103b6 0x166c4e587a30f42 0x12ec035887b0b3a) (w 0x17dc00088e1057a 0x155400d800702b2 0x33e09180790236 0x33c000862702b1)) (q (w 0x2a52067c00111ce 0x77c0f1809f0202 0x1ac43d87d90b36 0x56430e88b10142) (w 0x155447080cf07fe 0x409180790236 0x150435582e2813f 0x167c2ce859b013e)))) (q (q (q (w 0x48c08d855511c2 0x33c30e88b105ee 0x1ac43d815900f2 0x16f4447406b8002) (w 0x1874458806b067e 0x40ac8079019e 0x48c2aa88e1046a 0x403c80cf0236)) (q (w 0x22840af8a7680d7 0x42aa856100d6 0x48c15e80070976 0x1e408d81590bee) (w 0x1464281815500d7 0x63a04fc1230002 0x239c00d80a18882 0x23842ce859b0b76))) (q (q (w 0x13f40c181db0aaa 0x22fc29688650382 0x1ac0a488db013e 0x409180790236) (w 0x6c0ed80a080d7 0x664536818311c2 0x16ec473859d0b36 0x11a03cc1c10002)) (q (w 0x60c0ea81d30586 0x65c3ea8045032e 0x400380791406 0x49407c40458382) (w 0x23944c189b1160a 0x16fc0008007008a 0x6b410680ba808b 0x294063802b00ca))))) (q (q (q (q (w 0xb6c06c803f134a 0x1c2cf884f0f1a 0x443285bf111e 0x422015c29b033e) (w 0x228424f88130b86 0x31416289a71162 0x14041e888bf0056 0x26c40cf85090a06)) (q (w 0x16fc00388e51306 0x11400085bb11ce 0x75c50780148057 0x18dc10182d908f2) (w 0xc941968131025a 0xf441d080650c06 0x1c27f819d011a 0x42dd88e70b7e))) (q (q (w 0xfec015802d008a 0x1e62e788be808f 0x11c2aa88e111ce 0x402288650b76) (w 0x272c47040478056 0x22843d184b3013f 0x1e344e882210f5a 0x239c050c84f0b36)) (q (w 0xe8205dc001111e 0x8ac067c0071206 0x5c00380bb018a 0x42a00bc0011406) (w 0x3e616b80bb843e 0x1e8c15186c30f5a 0xcac3f788b10406 0x239c2cd86030f8a)))) (q (q (q (w 0x17e40cd4109911e 0x22fa085c0070742 0x31408580b90212 0x5c0508007127e) (w 0x219401580471406 0x223c2dd88e7008a 0x239a00bc0010b7e 0x80c45888d30f02)) (q (w 0xae50186030656 0x213c54986c30ee5 0x238401588650276 0x228445788b10406) (w 0x1f1403182f50656 0x239c1fd8a810c06 0x119a015ca03111e 0x1c0628049084e))) (q (q (w 0x1b0c3d18018808b 0x167c45882030e6e 0x27a023c88f11ce 0x31c3d683390f46) (w 0x89c05c86b913a2 0x1144278047016e 0x16ec47380070056 0x450185bf111e)) (q (w 0xcf44a0801a8057 0x3640eb80150466 0x166c4b8884f0f1a 0x11644788e7000e) (w 0xc7447080111141 0x6d407f813f0aa2 0x125443287c911ee 0x33c141829b0b92)))))) (q (q (q (q (q (w 0x61c36186eb1332 0x213c3d187a1018a 0x11445882f30e02 0x12e41d080b503f2) (w 0x166c501802b0932 0x1f641fd80070b3e 0x16fc44785bb11ce 0x4a43a040118002)) (q (w 0xf3c22f88bf0cd2 0x1c24c83a1157e 0xae00080170022 0x17ec57080bd1141) (w 0x15ac23380ff07a2 0x205c28b80ab0146 0x1f4423681ad07b2 0x1e8c06686c30f5a))) (q (q (w 0x166c334871703fe 0x223c2dd88e7000e 0x44016887b0b7e 0x22c401583fb002e) (w 0x11c42740458002 0x42df85bb008a 0x25844e582e6808b 0x105c3d688a10f46)) (q (w 0x213c3c680d913a2 0x57c450404791ce 0x58c47081370182 0xaf42aa85f70186) (w 0xcb2024c06b000e 0x12427f860307a2 0x8bc02388bf089e 0xb443d802b008a)))) (q (q (q (w 0x239c1fd80070022 0x42df888f0b76 0xf44193402b802e 0x1c062897108ce) (w 0x140c13d8466808b 0x11e003832707a2 0x1840f7801b0465 0x16ec47380070b36)) (q (w 0xac4c189b10f1a 0x16fc447884f01b2 0x2c0c03240498002 0x27e00384ff157e) (w 0xf3c03b848f08c5 0x1140238049013e 0x26c44c18017000e 0x3e200bc0010056))) (q (q (w 0x219445f86690546 0x1eb439b884f024a 0x80c00c87a30d86 0x1c2cf80171162) (w 0x16fc44785bb11ce 0x401589b11306 0x1b0c3d680ba802f 0x28fc38b842f0f46)) (q (w 0x11615188bf0b36 0x1c09288650cd2 0x72a023c4990002 0x80c023884f0f1a) (w 0x223c2dd88e71162 0x962023c0010b7e 0xcf447d805b0256 0x228439586c91236))))) (q (q (q (q (w 0x1e34153822113a2 0x126003859f109e 0xb14134843109fd 0x2c14432804912e2) (w 0x260c4d88017008e 0x16fc473888f0056 0x5e00380010b76 0x26fa015c355147d)) (q (w 0x2382023c44f0782 0x269c2a588a1132a 0x109427d84f711ce 0x1c4c23285150b76) (w 0x31422b82c51162 0x219403583fb000e 0x400b89b10a62 0x109427d89a48093))) (q (q (w 0xe3c231846505b6 0x1c84339405b800e 0x36402d80a501e2 0x1e342df888f054e) (w 0x2194024884f007e 0x5c4d888bf0a62 0x36441440498002 0x68202dc001109e)) (q (w 0x2b8c470409f856e 0x88411188e7050a 0x7e43ec859f054e 0x1b2453a88b10742) (w 0x125408180e70e56 0x166c3be87230dd6 0x75a050c499000e 0x22c405088650062)))) (q (q (q (w 0x223c450884f14ea 0x2ae3db81d68143 0x2840558a751161 0x12445085bf111e) (w 0x28602d8001109e 0x724377866509e1 0x3cc23482910086 0x19dc364842f089e)) (q (w 0x1c8c395810f0e92 0x114c2cf877d02ba 0x22c4152806b000e 0x2692021c88f109e) (w 0xc5c2ad87c90982 0xcf4470870f11f6 0x1b243d1891b1396 0x2744153872b0f5a))) (q (q (w 0x1edc05b88e710ca 0x234c2cf87c50086 0x16c42783fb005a 0x444780490142) (w 0x3fc0f580108087 0x1df439186eb092a 0x223c02184990742 0xfec01680070b36)) (q (w 0x2841908001109e 0x43c685bf0092 0x10e16484388023 0x12e41d080b50a6e) (w 0x44062871300b7 0x1c0008049005a 0x112008c01707f6 0x31402d40458696)))))))) (q (q (q (q (q (q (q (w 0x1261fd802d000e 0xbd4190813b1141 0x239c31385810c02 0xb402485370b76) (w 0x44003848d07f6 0x2dc301405b802e 0x14dc02d80a18656 0x5c1fd802d0092)) (q (w 0x1260088007091a 0x1c0c073824b0509 0x15cc3d686eb0eae 0x11c39e873b0e7e) (w 0x29e447084990e82 0xa0427c84fb01ee 0xfec4f982c51142 0x1f6400380c500d6))) (q (q (w 0x239a023c8bf089e 0x22c424f80450b76 0x223c23c88e5008e 0x26c429888650b7e) (w 0x1c2468049002e 0x123c00840458022 0x1972008c001008a 0x22c44508345142e)) (q (w 0x223a022c32d064a 0x16fc450844f0056 0x126425d83a11582 0x239c2b580451522) (w 0x63405f854b07a2 0xfec003859b0aaa 0x219445f887b1306 0x5c0088a030a62)))) (q (q (q (w 0x1e4432402b8002 0xac47388e10a62 0x5c00880011406 0x167437e40118b76) (w 0xa4441a86c6802f 0x33414b888f0372 0x194432812b0146 0x167c0d381a5033e)) (q (w 0x117c1e8801111b6 0x10c414d83cf117e 0x494432402b800e 0xcfc0748a89109e) (w 0x1161f180070b3a 0x1c1e8802b01dd 0xf72015c3fb005a 0x27b4064853d02fa))) (q (q (w 0x1a543a989010a4a 0x73406a80d10d2e 0x1ac2cf859d0f36 0x11e01f81b9054e) (w 0x1412024c79f000d 0x12402dc4c30852 0x219409281a5091e 0x4446d80070626)) (q (w 0x223c01583fb005a 0x101c4704049917e 0x239c1ec803b021a 0x1e3403285bd102e) (w 0xfec06280c700ee 0x1c00888db00d6 0x239c52c88e08077 0x15ac3d185bd0a96))))) (q (q (q (q (w 0x9a400280170f5a 0x119423c848f0686 0x69c0cf88bf0076 0x4446d806b000e) (w 0x126024802b07f6 0xac02489dd00b5 0xfd2015c3fb005a 0x22fc3c6899707c6)) (q (w 0x213c45f803f076a 0x119a024c1a510ca 0x67c0d3802b0076 0x4b407a405b800e) (w 0x19401b82b90686 0xf3c024803b011a 0x6940cf805b07a2 0x236c0358007034e))) (q (q (w 0x57418f40378022 0x22fc3c689791162 0x239424f88db07a2 0xee0038415109e) (w 0xec024ca79000d 0xfec016802b006e 0xac024402d8022 0x1e3406c82de806f)) (q (w 0x4446d806b109e 0x22fc1da802d111e 0x114450403b806e 0x26944d3829b1162) (w 0x22fc01d80c50502 0x236c003803707a2 0xde016888f0022 0x1c4c45f84790f75)))) (q (q (q (w 0xee03580070b3a 0x15ac05980290a95 0x240429289ed0192 0x35406886950ea6) (w 0xfc470879b039a 0xfec2cf859d008e 0xa9c0c287d900d6 0x1c0dc803b109e)) (q (w 0x219400888db0056 0xb44478037034a 0x154c4704029917e 0xae4f687cb0ad6) (w 0xac3ac87a513fd 0x1ac1fd859d0b36 0x1df2015c01111b6 0x131c016c75b0d4e))) (q (q (w 0x213c008806b15c6 0x1c01489b1018a 0x61438488a0806f 0x1a74364807f150e) (w 0xfe46d888f0372 0x27b4263856b0aa5 0xb6c01f875d008b 0xac47380371162)) (q (w 0x1c2ce80c5109e 0x18c0dc806b07f6 0x4446d8865111e 0xfec2ce80448057) (w 0x4446d81b900d6 0x6140f488a0806f 0x1a7436484a1150e 0x6e415180370eba)))))) (q (q (q (q (q (w 0xa44d888d3111e 0x21201fc01111b6 0x239a022c7b7019e 0x1d643d2804513fe) (w 0xac01f88b1006e 0x26c400888db0b36 0xae44788650052 0x1d643d2859b0c11)) (q (w 0xa446985750cbe 0xde00888db0372 0x27b44f087711599 0x4446d806b0b3a) (w 0xb6c13f403f911e 0x17dc19c803b018e 0x15b447082f90a96 0x1edc458803f0ad6))) (q (q (w 0x6e41fd803711ce 0x4446d8865111e 0xa44d8802b0742 0x15d41a9402b800e) (w 0x4446d806b1162 0xea40f9403791ce 0x25141c180d701a6 0x213c2ba80710466)) (q (w 0xdc19589710172 0x1ac003859d0b36 0x26c400888db0fb2 0xde473802911a6) (w 0x1dc2ba88250765 0x1674206897d08be 0x4446d806b07f6 0xd0c3c685bd11ce)))) (q (q (q (w 0xa44d884b9016a 0x1ba4450403b800e 0x1ce4375894f0a76 0x22c40ae84d10e76) (w 0xd0c427878d0076 0xdc24c84b9016a 0x1c01585bd11ce 0xae43280291362)) (q (w 0x203a01bc1470121 0x18243d2875700d6 0x236c47385750b36 0x7426a403b8022) (w 0x1cf41fb844b1376 0x1c9c3d686ff0eae 0x19a422783e3000a 0x236c03588b1117e))) (q (q (w 0x7601488d30022 0xb0c3db861d006d 0xa44d88007003a 0x10a00ec03b0056) (w 0xae06283a10bf2 0xf8c00b863b08a1 0xfec45f8669089e 0x234c00888db00d6)) (q (w 0x1d3200bc029003a 0x1c04282bd0976 0x22fc2b589ac803b 0x1ac1fd859d0a96) (w 0x260c2aa801111b6 0x22fa00bc0171406 0x236c00b88e109ce 0x1445f40178022))))) (q (q (q (q (w 0x1d6c353801111b6 0x187400e4011802e 0x460008010802f 0x147a014c117159d) (w 0x2c4202403786be 0xfe24088448077 0x1160f081df0509 0xcf424b80ff11f5)) (q (w 0x1c8c45880150dd6 0x75c4e88a1901b2 0x181c008859f0b36 0x3943c6888f01ca) (w 0x6ba023c2390b7e 0x12607285bf0f1a 0x8da02dc55512c1 0x126424986eb0e76))) (q (q (w 0x442cd804900b6 0x11e303804711ca 0x1312024c0a504dd 0x124c46a86eb0ad6) (w 0x166c02d84990742 0x16e3038011000e 0x22c437587a10e2d 0x260c24f89f30926)) (q (w 0x16fc447805b11ca 0x213c00880070b36 0x1bc447405b808e 0x166c47285bf093e) (w 0x18e02d88a10022 0x614052800d04dd 0x1414233887b0a62 0x10fc0c4825f09fe)))) (q (q (q (w 0xb8c0ed854d0aa2 0x124c24c8a9105ea 0x1e8435b86d10dd6 0x223c1aa87bd0f46) (w 0x228403185550b7e 0x166c023884f00b6 0x11e00880070b3e 0x44c186270991)) (q (w 0x188402388e680b7 0x189a023c4c900b6 0x2a441e8832b0792 0x155402383651502) (w 0x5e411440478992 0xccc13f405b82ea 0xcf423940638266 0x236c14d807d09b2))) (q (q (w 0x1f642dd827f138a 0x1c2ff855d0852 0x252446982e11192 0x22c447885d025e) (w 0x4cc388812b12c6 0x1ae30e86010ca6 0x1d1c38a87f10041 0x4e1b4801311d6)) (q (w 0x44443282cf109d 0x1364447811d0043 0x17941cc85bd11b6 0x22842f2801304ba) (w 0x236c26c88c9000e 0x4c1b382ec8027 0x1ac43d85bb11da 0x234c08a812b025e))))))) (q (q (q (q (q (q (w 0x126417089490ca6 0x1862009c61d0c02 0xfaa035c5870296 0x59416788650dc2) (w 0x85c2de888f00d6 0x146c52485670422 0x236c2b684e109d6 0x196c010406b91c2)) (q (w 0x236c270888f04b6 0xaf425d88c90b7a 0x10a403588d3003a 0xe5c47085e10932) (w 0xb44f640218c3a 0x213c44788650a46 0x21ec16282b50586 0x236c2b684e10042))) (q (q (w 0x8630e839711c2 0x444034895d10f5 0xaf425d81331192 0x178424c861d003a) (w 0x223c47088db09c2 0x841b383690116 0x280c3c689aa805b 0xa6c01b88650586)) (q (w 0xb4524841f0122 0x236c27085e1109e 0x223c450833d11c2 0x841b383690116) (w 0x187430085ff0026 0xfb41368488805b 0x1a2c49b83e50d82 0x21ec5018347023e)))) (q (q (q (w 0x2924476841f028e 0x223c19e85e111a6 0xaec21683690116 0x15b402c8747005a) (w 0x138424c83671142 0x4c01088e111b6 0x1f6430e86010bfe 0x1d943988028805b)) (q (w 0xb400e86610d16 0x13842f084990fb2 0x228447088db0ada 0x841b383690116) (w 0x187430085ff0026 0x2b5c00240138b76 0x861ad82be803b 0x1992014c57b0815))) (q (q (w 0x2b3c553859300a6 0xb62f0856d0ff6 0x103c54882090741 0x13fc1e883cf065a) (w 0x19a201bc55514da 0x24ec46d40599276 0x1a432288be80d3 0x24ec47380591276)) (q (w 0x1f24387405995c6 0x31c03d838d03d2 0x155419c855b1326 0xb2c382406985c2) (w 0x7b44a0805f071a 0x24ec03489610742 0x5b202fcae305c2 0x2bc23540698022))))) (q (q (q (q (w 0x21c26a406b8152 0x1cf4125820480df 0x14a439387ad0eae 0x15f40da847e80e3) (w 0x116408c849480ef 0x1bac3d18719094a 0xeec0a040798f42 0x25543d1845508b2)) (q (w 0x14ea03dc7230f5a 0x41a03ec94f0dae 0x9a03fc0990232 0x1c541e1820f095e) (w 0x1a243bf891d0d7a 0x13640c886610b4e 0x11ec14f825b14c2 0x2161678a7a804f))) (q (q (w 0x47a046c44f047d 0xf4412f4091800e 0x1eac132828c8133 0x2ae1b1816e8153) (w 0x23fc20483b10461 0x1560f881ed00aa 0x94c057c61d12a1 0x7b41d040b18c3a)) (q (w 0x2de30180b385d6 0xae405a85ef0b99 0xf4427e8a808173 0x239a05dc46706de) (w 0x98445040098012 0x2fe0c78008817b 0x3060ab834f070d 0x1b7a061c9af0031)))) (q (q (q (w 0x4424940c98bba 0x25ac375849f1392 0x34e54e8470819f 0xfa06ac3e30185) (w 0x11429f403f8906 0x56c02640458a82 0x35e1f189d6809b 0x1802012c1c70049)) (q (w 0x1542a540e986ca 0x40c040558a9a 0x3c6000866881df 0x22fc464876b11a5) (w 0x2bac45840f38002 0x23b207bc001111e 0x446940f98002 0x41e00088da8207))) (q (q (w 0x213a084c0010a69 0x443d410b8002 0x43e000848e821b 0x188a088c001117d) (w 0x444741178002 0x46e00088e08233 0x22c208fc0010c4d 0x43ec41298002)) (q (w 0x4b600088648257 0x2582097c00108dd 0x409041318002 0x4ce00089828243) (w 0x1b209dc001133d 0x4025406d8002 0x22e000808a8097 0x32009c0010025)))))) (q (q (q (q (q (w 0x42a2400d8002 0x176c07089308003 0x41c08d810314b2 0x16c406540e191b2) (w 0x4fe24d87908197 0x952023c047000d 0x26a422141418642 0x7e00f806a828f)) (q (w 0x33a035c3650175 0x16bc01140bb8bae 0x76240801c8047 0x1da067c48b138d) (w 0x1784022407786b6 0x14e0fd8052808b 0x2b202ac7c100a9 0xa8c09640ad8b66))) (q (q (w 0x5c0a741498232 0xc6c121414b8266 0x1c2c1d241558d46 0x55c265840b0926) (w 0x55c0e841598836 0xc841a1415782b6 0x168c145860882bf 0x26604c80b882c3)) (q (w 0xbd4185860301c5 0x87c44d81008173 0x596088812b01e2 0x2f20b3c53113cd) (w 0x3c406b416986aa 0x35e00381070222 0xe620b5c2a10215 0x243405e40ab8156)))) (q (q (q (w 0x5b619e8355072a 0x14fc3b287a51395 0x5be2ed859d0022 0x1d8411e876f0b29) (w 0x176c4e1853f02da 0x165411e816c82e3 0x1d843d2876f0526 0x1cd42ca41758eca)) (q (w 0x5b62af816d047a 0x7ec10c83ff08f9 0x4ac1bd81710a82 0x5c60ba81150bb6) (w 0x1be078870300dd 0x86406d841903c9 0x135423882410922 0x3c403784cf0e06))) (q (q (w 0x282c2ca817109d2 0x1e943d387ad0eae 0x5d40b6860b0f46 0xaf42af811502c6) (w 0x4ac21681c506f6 0x5c62ed844f0216 0x5c407183230011 0xa6c08d801b02de)) (q (w 0xa84004800d0002 0x134a0b7c119021a 0x253c5058a45010e 0x127c504878f0f32) (w 0x10b41bd83230afa 0x4cc071844f022a 0x5bc0e7855501de 0x43415080090002))))) (q (q (q (q (w 0x4a0b7c1110232 0x4420b8c2bd065e 0x1e64505849f0e82 0x38c000814b1392) (w 0x40b7817582e2 0x5d60ba800082df 0x176c2ca816d14f9 0x5de227811082db)) (q (w 0xa6c1ca823d02da 0xaf40b1801b065e 0x46408682a10216 0x242aa811b0002) (w 0xdf42e0416d82ea 0x40b1814d00ba 0x1fb4417851680bb 0xa8408580f100ba))) (q (q (w 0x2142fa8119021a 0x1464290823d020e 0x44422789bf0b2a 0x1e9c3d687571416) (w 0x3430587a30f4a 0x42c15e801b065e 0x408c810d0542 0xcf4004811b0bb6)) (q (w 0x5d40b7816d0476 0xcf4306405d8aaa 0x73c00d8322810b 0xd5405e8319029b) (w 0xa6c04283990c1a 0x3bc00481190002 0x5d408b80e30266 0xbd4055408580ba)))) (q (q (q (w 0x25ac0f385eb017a 0x414d80850f42 0x4cc077810d02de 0x1740ba811701c6) (w 0x2140b1814c810b 0x402e813301c6 0x46408682a10216 0x3ca02ec1750012)) (q (w 0x17042dd81070936 0xa24238408580ba 0x62c08082e501e2 0x1c8c05e824909de) (w 0x1b4c3a383bf0772 0xf4c37682f50636 0x1784009868b0d12 0x214571812f00da))) (q (q (w 0x40c0a780010c3a 0x464086825b0256 0x21602e81230222 0x113c24f80bb1365) (w 0x2ae071811101e2 0x104c01d4085810a 0xfec4a78569148a 0x15ac2be857b09ba)) (q (w 0x208c1a482e90f1e 0x14e407180ef0bd2 0xc340c9836c8077 0x11c423b820707de) (w 0x25d438e828906e2 0x253c4da8019148a 0x16441f880c88033 0xd741f880148177))))))))) (q (q (q (q (q (q (q (w 0x15ec23e840b0b32 0x2ee13380bb0afa 0x2ec27780db08e9 0x17ac103826d09e2) (w 0x1d1c3c7876d032a 0xec25384a90032 0x38c077825b0256 0x6609181110ac6)) (q (w 0xee0788aed09a9 0xce406d8115010e 0x4ac1bd806d08c2 0x3a05dc0e50816) (w 0x1e8c27785990326 0x1984345891d0eae 0xdc435681770176 0x642ee812304b6))) (q (q (w 0x1740a78103021a 0xdec00681c50232 0x3e00080850012 0x17742be8b0b0041) (w 0x15ec4fd89748033 0x5dc2c840e3888a 0x2b1a077c05d0246 0x13bc13b846101e2)) (q (w 0x166412880250402 0x1a4434781770d5a 0x1eac0778575037e 0x1b0c3d68757052a) (w 0x1e8c3d2874b0d6e 0x3c1ae8a4501ba 0x96c095801901c6 0x4342ee81230222)))) (q (q (q (w 0x46402e814f0206 0x241bd800d038a 0x12a006c001010a 0x432007c0dd01b6) (w 0x3400cc11902d6 0x29140148608801b 0x15f401440218042 0x2442b682aa804b)) (q (w 0x249c21280930236 0x40c0578013065a 0x43412d852101da 0x121c227861d0232) (w 0x1cc2e0849b0222 0x1794055800d0002 0x16ec083800b017a 0x292a014c0ab0002))) (q (q (w 0x841de83b7086e 0x115424989cb0c12 0x1ce438c86eb129e 0x126c4f5873d0e76) (w 0xca025c4870bba 0x1cf439c87ad129e 0x46424c80f1099e 0x44422780290012)) (q (w 0x1bc0ee84908067 0xb5c26a889b05c6 0x3c417a83010e06 0x4ac072837b0c06) (w 0x444227810d04b6 0x1e8c3d685df06aa 0x1e9c50587a10da2 0x64000805d8f7a))))) (q (q (q (q (w 0xcc09880bd0232 0xa400480ab001a 0x160c0de80808003 0x20ac54b400d86b6) (w 0xaca00cc4990bba 0x1b34224809701b6 0x13bc07383410316 0x1acc35483db0492)) (q (w 0x178c34680d30e8e 0x2f412e8a8503ea 0x2400982f50636 0x1784095837b121e) (w 0x4c409040298a4e 0x2c42af83d11426 0x1b401440338972 0x14e420980330206))) (q (q (w 0x173c0964033821a 0x157c1e88a130012 0x3c4019814f002e 0x25c200bc11101ca) (w 0x17408c40338656 0xc6c00480bd0b7e 0x46c584833915c6 0xcc25c8061002e)) (q (w 0x17652c8008802f 0x26fc3bb8a0b019d 0x41c08581110ada 0x180a039c1290236) (w 0x59c1e883a1065a 0x4940a440819426 0x4a2042c0f706e6 0xc840c340978292)))) (q (q (q (w 0x3d41da803c81b7 0x135424c815308ce 0x113c4a58a0b0e82 0x4442278380807b) (w 0x38e198804281bb 0x39e07b829b030d 0x48c172803d0da9 0x22c05e82890bca)) (q (w 0x36c04281190222 0x28c07f82f501e2 0x33414d8281032e 0x119c07380b50796) (w 0x25c06280e30742 0x1cf406e403d81ee 0x48c39387ad0eae 0x4a4078808508e2))) (q (q (w 0x2c2446c403d807a 0x9f409382cb0b7e 0x2f419082ed04fe 0x32400a833d068a) (w 0x4a401e829b01e2 0xcc404f40858012 0xf42de8084812f 0x31c3ba80b4810b)) (q (w 0x4b44ea81a50d36 0x27e04c810b055e 0x16fc08380eb01a9 0x24088803d010a) (w 0x16f40948009068a 0xf40858321017a 0x44428e807281ab 0x27c2df81070206)))))) (q (q (q (q (q (w 0x4b404b83a11612 0xf4094810b055e 0x118a030c06101aa 0x31c13f4073821e) (w 0x25c03080b500ca 0xa6c08582af025a 0x44a030c129007a 0x25405180df0272)) (q (w 0x119c36583cb0cda 0x9ac0e281970562 0x39404280cd050e 0xe8419980b502be) (w 0xf41a184150426 0x26e204ac061018a 0x41c00481110bbe 0xa642df85bd067a))) (q (q (w 0x84c05e809502fe 0x18420a815f0686 0x27c14d8085019a 0x22201ec03d0252) (w 0xaf4540860307a2 0xd940358141018e 0x2f40ad804480c3 0xbd419083870182)) (q (w 0xf12022c34b0256 0x163c4bf80a900a6 0x57440580cf0712 0x10a029c40307fe) (w 0xe84029810b018a 0x47c02286010932 0x1b4095803d08a6 0x4b456980690c0e)))) (q (q (q (w 0x1e8c361874b0f02 0x19043d38a0b0dd6 0x1e843b089310f52 0x464094834b0526) (w 0x184081811b0bb6 0x29cc4df40438036 0x444091803f089e 0x14e2dd8106808b)) (q (w 0x2408d81110e66 0x43c45540438086 0x157404780c7026e 0xc843e280671612) (w 0x2c24063807280c3 0xbd41f4838680cf 0x44401f844f00ce 0x46419f810b02ba))) (q (q (w 0x4a401e8061017a 0x18602182f9023e 0x42c030849903ed 0x1d2030c1190252) (w 0xed4083800501f6 0x31408884670b76 0x44404e805280cf 0x47c03080670932)) (q (w 0x112021c04305f2 0x2408f801b01d2 0x16f4094810b02ba 0x285c00140458086) (w 0xe05e82f50036 0xc030c5bd0011 0x4a401e80450642 0x22001c10b0086))))) (q (q (q (q (w 0x48c2de803d921e 0x10c00180990222 0x16f408f40038236 0xe021800305f2) (w 0x46a021c24f00d5 0x2f2022c111121e 0x19e0948111011a 0xb04022c1230089)) (q (w 0xf7a034c11f0012 0x8fc3ab8a0b093a 0x113c06187a50f4e 0x44405e83450dd2) (w 0xce408a812b0252 0x2407880450bfa 0x1160348123023e 0x1a4022849900cd))) (q (q (w 0x2da022c0f10012 0x55a033c60d067a 0x1d242bc85770196 0x743918945093a) (w 0x141f184d9013a 0x4440818053089e 0x48c078812b0252 0x760228003021a)) (q (w 0x11600e811f05f5 0xb8c0ef81e302c9 0x1eb43688a0b0276 0x18343d187a10f4e) (w 0xbdc12e811b0bb6 0x2f41a28003021a 0x1160048129008a 0x74022811f0991)))) (q (q (q (w 0x41a034c5bb008b 0x46c08880690e66 0x4024846680d3 0xed428281850b7a) (w 0x261c31f80b900ea 0x27439187270932 0x41c088810d000a 0x11403485550b76)) (q (w 0xe001801d0252 0x164858499099d 0x7600489cb0235 0x12c42ca804d09a9) (w 0x282c3d28757089e 0x28bc22681110f4e 0xc2e081290256 0x2408d85db0036))) (q (q (w 0x7600e87a71416 0x152c105892700c9 0x17f44a481350a9a 0x16fc08c40458aaa) (w 0x1262ba81070e02 0x1e8c38c813f0221 0x17040948049009b 0x12600481030006)) (q (w 0x1fd4345834d00b5 0x26c12387f302b2 0x11b4268845507e6 0x1e45148039099e) (w 0x1e940958007145e 0x4fc3d38a0b0f5a 0x124c24a87a30e32 0xe62e087a10dd6))))))) (q (q (q (q (q (q (w 0xc2e0804d017d 0x2fa026c0490206 0x114024405b8092 0x11600e811f0ad6) (w 0x14e4004849b0071 0xc2e08129003a 0x16c0818507008a 0x2f201cc0090bba)) (q (w 0x282c32080050ce2 0x113c02087770ef2 0x4342988111025a 0xe41fc8a83145e) (w 0x7408f80090006 0x442002c0450252 0x17f424c85dd02f6 0x14083804d0aaa))) (q (q (w 0x2408f801d0b82 0x1fc24a40058006 0x764aa86eb08b2 0x44201cc3fb0f65) (w 0x17042dd810705fe 0x242001c0050006 0x16083811904b6 0x1f2020c0fd0005)) (q (w 0x19e400e40458936 0x177424d8a450042 0x16401580a0803b 0xa015c00305c2) (w 0xd8437940338066 0x20402c40498006 0x180a026c5550006 0xd94001832b0086)))) (q (q (q (w 0xc2df80588087 0x18c21084be80b7 0xcac2aa8a91115e 0xd9c0aa40638006) (w 0x196001861d0d46 0x9d2034c1091505 0x118413380a70326 0x171c01289be80d7)) (q (w 0x1e8c3d286c30eae 0x14418840258042 0x1b64230806b0c7a 0xc6c5848115004a) (w 0xc1bd85e705ba 0x14612d80090256 0x105c06884610049 0x261c3768051017a))) (q (q (w 0x242ee825b0256 0x444091890e804b 0x1c02585c080a3 0xc6c059802480d7) (w 0x5405e8723067a 0x434000841708e2 0x1ac07881230206 0x444004810b01b2)) (q (w 0x62012c0030232 0xc050805f02d2 0x640a780248033 0x44408c810b00d6) (w 0x44200cc5bb0012 0x15f4315402580d6 0x1e9400786c30eae 0x1ae3de83d70f46))))) (q (q (q (q (w 0x15f40e1821b08fd 0x2da039c5dd06b6 0xec19e813d0176 0x1ac05e800f002a) (w 0xc08184df09ba 0x1cc07885dd0962 0x94015810d04b6 0x1ae0918111089e)) (q (w 0x1c8c39d830100dd 0x12c4039806b0dda 0x48c001837b0bba 0x53c088844f01e2) (w 0x94015810d04b6 0xac196800101ca 0x2400c8025002e 0x5e08c80030b76))) (q (q (w 0x34c1df80d90051 0x17840a7825b07a6 0x1b401e8031021a 0x3c408880170236) (w 0x46408180030246 0x1e8c3de801c802f 0x170400387230f5a 0x193c0104019945e)) (q (w 0x17743f984610926 0x2f418d853a803b 0x1a2c11687310f46 0xc2ee849b003a) (w 0x16fc00b401d8256 0x16415485c0802f 0x8608380030222 0x1702012c103002e)))) (q (q (q (w 0x5c08381030046 0x44017852a8047 0x94432383930d62 0x1e840fd89e10ec2) (w 0x3452a80e10f46 0xc1bd85db1396 0x3e4081812b038a 0x9408d856d0232)) (q (w 0x4a006c017020e 0x4a014c0030656 0x92400f8ad905ea 0x247435e83c30dba) (w 0x169c1e9875507ca 0x170400281450cc2 0x15b426c8003000e 0x96c00085e1020e))) (q (q (w 0x1608c8029021a 0x24bc1a886f10cc9 0x1b043b280bd0912 0x114c00583e707ca) (w 0x10cc376866107a6 0x96c002814f028a 0x1784014810d0002 0x46c2b6800d0012)) (q (w 0x4ac0018119004a 0x5c08384d901f2 0x1d5c01640058206 0x5cc0fd86eb0ec2) (w 0x136c52a87a10f4a 0x174583805701c2 0x181c08180f90256 0x114c00b811b020e)))))) (q (q (q (q (q (w 0x442006c0250046 0xe4c3b189e10d06 0x9408d800d0022 0x5c08381030aea) (w 0x41a002c00500c2 0x299c037400d8b7e 0x1d5c50585950602 0x1e9c06c86c30f5a)) (q (w 0x32425887a30f4a 0x44407889cb089e 0x434000825b0bb6 0x41c00680410232) (w 0x46c00d81110e66 0x14001837b009a 0x20b432280ac801b 0x87408685dd0936))) (q (q (w 0x3451785c109d6 0x442008c0050006 0x4408c8019100e 0x442008c00d0b82) (w 0x16fc08c80178096 0x17040038011020e 0x138406b400d801a 0x24c2f281070236)) (q (w 0x108421280bd1426 0x16f4032832d0636 0x2bc0b880290026 0x1400680090162) (w 0x16fc01040058006 0x25bc08d400d8206 0x40c002812d001a 0x24da006c10d0012)))) (q (q (q (w 0x51c2384011800e 0x444b8803f0216 0x6dc08286470a16 0x1e8c3a587ad13c2) (w 0xcac002812d0c12 0x41c2ba84d90006 0x61408187b10b7e 0x1f2402480bd0bbe)) (q (w 0x3400280030286 0x1822006c5bd0012 0x15ac0b085c1006a 0x15407f84990742) (w 0xd8404189410c06 0x13ac09580030636 0x242ee800d0aaa 0x48402d80068023))) (q (q (w 0x4608680050022 0x4b400cc5cf0221 0x4400dc11b000a 0x1162008c5bd0012) (w 0x18c0228715145e 0x10c24c80070b82 0x29415a832b1522 0x50c0d3819f081a)) (q (w 0xa4004800d0006 0x6408d400d8022 0x440148009001a 0x11b2006c005025a) (w 0x12c03d804f003a 0x464004825b0936 0x1704003810d001a 0x179401340118206))))) (q (q (q (q (w 0x16ec0058107017a 0xc08180110936 0x4b400681190256 0x1704003810d000a) (w 0x46400b80088023 0x5e2e08007001a 0x14a005c00b0005 0x1409685e10cb6)) (q (w 0x434006811904b6 0x1a2003c017000e 0x1874003811b0b76 0x140018011002e) (w 0x177408e4007945e 0x21c39e83008023 0xec3d6807106ba 0x12c40078471002a))) (q (q (w 0x17740958111089e 0x1e8401c89e8801f 0x180c03384990742 0x562ee80030636) (w 0x3c426e84df001d 0x1ec42ee80770022 0x4001837b0206 0x46412d8005025a)) (q (w 0x3e004810d001a 0x542008c01b0011 0x11c3d1810713c2 0x2f409087bd0b3a) (w 0x155401b8519002a 0xc004800f0022 0x14096800d0232 0xbd43e6400f800e)))) (q (q (w 0x4c05e819106b2 0x52c005812f0206 0x1c007861d0162 0xc000812d021a) (w 0x5a000c00d000a 0x22003c0010052 0x4014811b00a2 0x2e00080070086)) (q (w 0x4b404582a71235 0x1e8c361800506aa 0x2f400681190f7a 0xc005800900be) (w 0x42c00080070052 0x2ac00080070066 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h43 h45 h48 h54 h56 h60 h64 h100 h107 h112 h120 h122 h123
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u45 (R u43 Z2076 43) 45) 57)
  have good : Claims4 f s2223706 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3967,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1071 6),(R u45 Z1866 45),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z313 71),Z4063,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1319 u89 89) u122 122),(R u48 (R u43 Z2228 43) 48),Z3470⟩,⟨(R u45 Z590 45),Z1487,(R (R Z2589 u113 113) u122 122),Z3653⟩,⟨(R u65 Z824 65),Z1604,Z2823,Z3839⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3991 u100 100),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1126 7),(R u70 Z1940 70),Z3303⟩,⟨⟨(R u65 Z399 65),(R Z4087 u60 60),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1378,(R u48 (R u45 Z2333 45) 48),Z3521⟩,⟨(R u6 Z651 6),Z1514,(R u56 Z2653 56),Z3716⟩,⟨Z882,Z1640,(R u57 Z2923 57),Z3882⟩⟩,⟨⟨⟨Z162,Z4018,Z162,Z162⟩,(R u56 Z1167 56),(R u71 Z2003 71),Z3339⟩,⟨⟨Z459,(R Z4111 u100 100),Z459,Z459⟩,Z1411,(R (R Z2378 u109 109) u112 112),Z3574⟩,⟨(R u7 Z700 7),Z1536,(R Z2722 u54 54),Z3762⟩,⟨Z928,Z1707,(R u123 Z3083 123),Z3912⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4042,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1226 57),(R (R Z2164 u105 105) u122 122),Z3405⟩,⟨⟨Z503,(R Z4159 u60 60),Z503,Z503⟩,Z1440,(R u57 Z2499 57),Z3614⟩,⟨Z771,Z1561,Z2797,Z3803⟩,⟨Z1019,Z1752,(R u57 (R u45 Z3122 45) 57),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3975,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1089 70),Z1881,(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4070,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1328,(R u48 Z2236 48),Z3479⟩,⟨Z607,Z1493,Z2610,Z3661⟩,⟨Z849,(R Z1612 u64 64),(R Z2856 u120 120),Z3861⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4002,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1132,(R u70 Z1951 70),Z3317⟩,⟨⟨Z431,Z4091,Z431,Z431⟩,Z1386,(R u45 Z2339 45),Z3539⟩,⟨(R u70 Z667 70),Z1519,(R u56 Z2660 56),Z3722⟩,⟨Z892,(R u1 Z1653 1),(R u57 Z2951 57),Z3886⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4025,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1174,(R u48 Z2022 48),Z3372⟩,⟨⟨Z468,(R Z4120 u60 60),Z468,Z468⟩,Z1415,(R (R (R Z2431 u107 107) u109 109) u112 112),Z3579⟩,⟨(R u71 Z720 71),Z1540,Z2736,Z3776⟩,⟨Z954,Z1718,(R u123 Z3087 123),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4047,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1234 57),(R Z2169 u122 122),Z3417⟩,⟨⟨Z532,Z4167,Z532,Z532⟩,Z1454,(R u57 Z2506 57),Z3619⟩,⟨(R Z790 u112 112),Z1567,(R Z2805 u120 120),Z3809⟩,⟨(R Z1028 u5 5),Z1769,(R (R Z3179 u54 54) u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3982,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1099 70),(R (R Z1902 u69 69) u109 109),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4075,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1346 u59 59),(R u45 Z2285 45),Z3500⟩,⟨(R (R Z628 u69 69) u109 109),Z1505,(R Z2619 u59 59),Z3670⟩,⟨Z860,Z1623,(R (R u56 (R Z2880 u54 54) 56) u64 64),Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4009 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1146 71),(R u7 Z1965 7),Z3321⟩,⟨⟨Z442,(R Z4099 u60 60),Z442,Z442⟩,(R Z1399 u60 60),(R u48 Z2343 48),Z3547⟩,⟨(R u70 Z676 70),Z1525,Z2677,Z3737⟩,⟨Z900,(R u65 Z1673 65),(R u57 Z2955 57),Z3903⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4030,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1184,(R (R (R Z2062 u100 100) u112 112) u120 120),Z3378⟩,⟨⟨Z477,Z4148,Z477,Z477⟩,Z1419,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3591⟩,⟨(R u71 Z732 71),Z1545,(R (R Z2751 u113 113) u125 125),Z3783⟩,⟨Z977,Z1736,Z3097,Z3926⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4051 u100 100),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1291,(R (R (R u43 (R Z2193 u41 41) 43) u47 47) u59 59),Z3427⟩,⟨Z551,(R (R Z1479 u89 89) u125 125),(R Z2564 u54 54),Z3633⟩,⟨(R u1 Z802 1),Z1576,(R u56 Z2809 56),Z3828⟩,⟨Z1045,Z1810,(R Z3183 u54 54),Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3987,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1113 7),(R u6 Z1914 6),(R Z3261 u125 125)⟩,⟨⟨(R u1 Z373 1),Z4079,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1369 u89 89),Z2329,Z3510⟩,⟨(R u6 Z638 6),Z1510,Z2647,Z3710⟩,⟨Z875,Z1636,(R (R u56 (R Z2885 u54 54) 56) u64 64),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4014,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1153 71),(R u7 Z1977 7),Z3331⟩,⟨⟨Z451,(R Z4106 u100 100),Z451,Z451⟩,Z1404,Z2372,Z3568⟩,⟨Z686,Z1532,Z2700,Z3758⟩,⟨Z907,Z1696,(R u123 (R u121 Z3029 121) 123),Z3907⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4035,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1213 u120 120),(R Z2140 u41 41),Z3385⟩,⟨⟨(R u43 Z484 43),Z4153,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1423,(R u57 Z2490 57),Z3599⟩,⟨(R u48 Z752 48),Z1550,Z2786,Z3789⟩,⟨Z1003,Z1746,(R u57 Z3112 57),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4058,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1295,Z2223,Z3443⟩,⟨Z577,Z1483,Z2580,Z3644⟩,⟨(R u1 Z809 1),Z1586,(R u56 Z2813 56),Z3832⟩,⟨Z1057,Z1825,Z3200,(R Z3955 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3968,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1074 6),(R u45 Z1869 45),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4064,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1320 u89 89) u122 122),(R u48 (R u43 Z2230 43) 48),Z3471⟩,⟨(R u45 Z596 45),Z1488,(R (R Z2591 u113 113) u122 122),Z3654⟩,⟨(R (R Z840 u89 89) u113 113),Z1608,Z2824,Z3840⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3992 u100 100),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1127 7),(R u70 Z1941 70),(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4088,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1380,(R u45 Z2335 45),Z3524⟩,⟨(R u6 Z653 6),Z1516,(R u56 Z2654 56),Z3718⟩,⟨Z884,(R u1 Z1644 1),(R u57 Z2925 57),Z3883⟩⟩,⟨⟨⟨Z163,Z4019,Z163,Z163⟩,Z1168,(R u48 Z2016 48),Z3341⟩,⟨⟨Z460,(R Z4112 u100 100),Z460,Z460⟩,Z1412,(R (R Z2379 u109 109) u112 112),Z3575⟩,⟨(R u7 Z703 7),Z1537,(R Z2723 u54 54),Z3763⟩,⟨Z950,Z1710,(R u123 Z3084 123),Z3913⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4043,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1229 57),(R (R Z2166 u105 105) u122 122),Z3412⟩,⟨⟨(R Z526 u107 107),Z4161,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1450,(R u57 Z2502 57),Z3615⟩,⟨Z777,Z1562,(R Z2800 u120 120),Z3805⟩,⟨Z1022,(R u43 Z1754 43),(R u57 Z3123 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3976,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1091 70),Z1884,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4071,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1336,(R u48 Z2241 48),Z3486⟩,⟨Z609,Z1494,(R Z2615 u59 59),Z3663⟩,⟨Z854,(R Z1613 u64 64),(R Z2857 u120 120),Z3866⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4003,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1139 71),Z1952,Z3318⟩,⟨⟨Z433,Z4095,Z433,Z433⟩,Z1387,(R u48 Z2340 48),Z3540⟩,⟨(R u70 Z668 70),Z1520,Z2663,Z3724⟩,⟨Z894,(R u1 Z1656 1),(R u57 Z2952 57),Z3897⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4026,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u56 Z1176 56),(R u56 Z2023 56),Z3373⟩,⟨⟨Z469,Z4121,Z469,Z469⟩,Z1416,(R u48 Z2450 48),Z3581⟩,⟨(R u71 Z721 71),Z1541,(R (R Z2747 u113 113) u125 125),Z3778⟩,⟨Z973,Z1724,(R u123 Z3088 123),Z3917⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4048,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1269,(R u43 Z2179 43),Z3420⟩,⟨Z537,(R (R Z1476 u89 89) u125 125),Z2541,Z3620⟩,⟨Z792,Z1569,Z2806,Z3823⟩,⟨Z1035,(R (R Z1797 u100 100) u107 107),(R (R Z3180 u54 54) u64 64),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1100 70),Z1905,(R (R Z3237 u47 47) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4076,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1347 u59 59),(R (R u45 (R Z2297 u41 41) 45) u47 47),Z3501⟩,⟨(R (R Z630 u69 69) u109 109),Z1507,(R Z2620 u59 59),Z3686⟩,⟨Z863,Z1628,(R (R u56 (R Z2881 u54 54) 56) u64 64),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4010 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1148 71),(R u7 Z1968 7),Z3323⟩,⟨⟨Z443,Z4100,Z443,Z443⟩,(R Z1400 u60 60),(R u48 Z2345 48),Z3563⟩,⟨(R u70 Z677 70),Z1526,Z2688,Z3739⟩,⟨Z902,(R (R Z1687 u105 105) u113 113),(R u57 Z2956 57),Z3904⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4031,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1194,Z2117,Z3380⟩,⟨⟨(R u43 Z478 43),(R Z4150 u60 60),(R u43 Z478 43),(R u43 Z478 43)⟩,Z1420,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3593⟩,⟨Z739,Z1546,(R (R Z2752 u113 113) u125 125),Z3784⟩,⟨Z1000,(R Z1741 u100 100),(R Z3104 u122 122),Z3927⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4052,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1292,(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3432⟩,⟨Z552,(R (R Z1480 u89 89) u125 125),Z2565,Z3635⟩,⟨(R u1 Z804 1),Z1582,(R u56 Z2810 56),Z3829⟩,⟨Z1048,Z1820,(R (R Z3184 u54 54) u64 64),Z3951⟩⟩⟩,⟨⟨⟨⟨Z35,Z3988,Z35,Z35⟩,(R u7 Z1116 7),(R u6 Z1918 6),Z3291⟩,⟨⟨(R u1 Z379 1),Z4083,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1375,(R u48 (R u45 Z2330 45) 48),Z3512⟩,⟨(R u6 Z644 6),Z1511,(R u56 Z2648 56),Z3712⟩,⟨Z876,Z1637,(R u57 Z2915 57),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4015,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1156 71),(R Z1979 u47 47),Z3333⟩,⟨⟨Z453,(R Z4107 u100 100),Z453,Z453⟩,Z1405,Z2374,Z3569⟩,⟨(R u7 Z691 7),Z1533,Z2712,Z3759⟩,⟨Z913,Z1701,(R u123 (R u121 Z3036 121) 123),Z3908⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4036 u100 100),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u57 Z1220 57),(R Z2141 u41 41),Z3386⟩,⟨⟨(R u43 Z490 43),(R Z4155 u60 60),(R u43 Z490 43),(R u43 Z490 43)⟩,Z1426,(R u57 Z2493 57),Z3603⟩,⟨(R u48 Z755 48),Z1552,Z2787,Z3791⟩,⟨Z1004,(R u43 Z1748 43),(R u57 Z3116 57),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4060 u60 60),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1312,(R u48 (R u43 Z2224 43) 48),Z3445⟩,⟨Z578,Z1484,Z2583,Z3645⟩,⟨(R u1 Z811 1),Z1587,(R u56 Z2814 56),Z3833⟩,⟨(R u6 Z1060 6),Z1852,Z3204,(R Z3956 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3973 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1079 u54 54),(R Z1875 u5 5),(R Z3210 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4065 u100 100),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1321 u122 122),(R u43 Z2232 43),Z3472⟩,⟨(R u45 Z599 45),Z1490,(R (R Z2592 u113 113) u122 122),Z3656⟩,⟨Z845,(R Z1609 u64 64),Z2843,Z3841⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3994,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1129 7),(R u70 Z1949 70),(R (R Z3314 u112 112) u120 120)⟩,⟨⟨Z421,Z4089,Z421,Z421⟩,Z1381,(R u45 Z2336 45),Z3531⟩,⟨(R u70 Z661 70),Z1517,Z2657,Z3719⟩,⟨Z886,(R u1 Z1647 1),(R u57 Z2927 57),Z3884⟩⟩,⟨⟨⟨Z164,(R Z4020 u100 100),Z164,Z164⟩,(R u56 Z1170 56),(R u56 Z2017 56),Z3351⟩,⟨⟨Z463,Z4116,Z463,Z463⟩,Z1413,(R (R (R Z2429 u107 107) u109 109) u112 112),Z3577⟩,⟨(R u71 Z714 71),Z1538,(R Z2724 u54 54),Z3764⟩,⟨Z951,Z1715,(R u123 Z3085 123),Z3914⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4045 u60 60),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1231 57),(R (R Z2167 u105 105) u122 122),Z3413⟩,⟨⟨Z527,(R Z4165 u60 60),Z527,Z527⟩,Z1451,(R u57 Z2503 57),Z3616⟩,⟨(R Z787 u112 112),Z1563,(R Z2801 u120 120),Z3806⟩,⟨(R Z1025 u5 5),(R u43 Z1760 43),(R u57 (R u45 Z3124 45) 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3977,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1093 70),Z1890,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4072,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1344 u59 59),Z2265,Z3495⟩,⟨Z612,Z1499,(R Z2616 u59 59),Z3665⟩,⟨Z856,Z1620,(R u56 Z2865 56),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4004,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1142 71),Z1958,Z3319⟩,⟨⟨Z437,Z4096,Z437,Z437⟩,Z1389,(R u48 Z2341 48),Z3545⟩,⟨(R u70 Z673 70),Z1522,(R u56 Z2666 56),Z3733⟩,⟨Z898,(R u1 Z1659 1),(R u57 Z2953 57),Z3900⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4027,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u56 Z1178 56),(R u56 (R u48 Z2025 48) 56),Z3375⟩,⟨⟨Z474,Z4122,Z474,Z474⟩,Z1417,(R u48 Z2453 48),Z3583⟩,⟨(R u71 Z726 71),Z1543,(R (R Z2748 u113 113) u125 125),Z3780⟩,⟨Z975,Z1725,Z3095,Z3918⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4049,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1280,(R (R (R u43 (R Z2191 u41 41) 43) u47 47) u59 59),Z3422⟩,⟨Z540,(R (R Z1477 u89 89) u125 125),(R Z2562 u54 54),Z3627⟩,⟨(R u1 Z795 1),Z1570,(R u56 Z2807 56),Z3826⟩,⟨Z1039,Z1800,(R Z3181 u64 64),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3984,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1102 70),(R u6 Z1909 6),(R u123 Z3242 123)⟩,⟨⟨Z368,Z4077,Z368,Z368⟩,(R Z1348 u59 59),(R (R u45 (R Z2299 u41 41) 45) u47 47),Z3508⟩,⟨Z633,Z1508,(R u123 Z2625 123),Z3707⟩,⟨Z866,Z1634,(R (R u56 (R Z2883 u54 54) 56) u64 64),Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4011,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1150 71),(R u7 Z1971 7),Z3327⟩,⟨⟨Z448,Z4101,Z448,Z448⟩,Z1402,Z2346,Z3564⟩,⟨(R u70 Z679 70),Z1528,(R (R Z2698 u100 100) u120 120),Z3741⟩,⟨Z903,Z1693,(R u123 (R u121 Z3026 121) 123),Z3905⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4032,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1200,(R Z2138 u41 41),Z3382⟩,⟨⟨Z480,Z4151,Z480,Z480⟩,Z1421,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3595⟩,⟨(R u48 Z746 48),Z1547,Z2784,Z3786⟩,⟨Z1001,(R Z1742 u100 100),(R u57 Z3106 57),Z3928⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4056,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1293,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3433⟩,⟨Z574,Z1481,(R Z2567 u54 54),Z3641⟩,⟨(R u1 Z806 1),Z1583,(R u56 Z2811 56),Z3830⟩,⟨(R Z1051 u69 69),Z1823,Z3198,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3989,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1118 7),(R u6 Z1923 6),Z3294⟩,⟨⟨(R u1 Z385 1),Z4084,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1376,(R u48 (R u45 Z2331 45) 48),Z3515⟩,⟨(R u6 Z647 6),Z1512,Z2650,Z3713⟩,⟨Z878,Z1638,(R u57 Z2916 57),Z3880⟩⟩,⟨⟨⟨Z141,Z4016,Z141,Z141⟩,Z1163,(R u71 Z1991 71),Z3335⟩,⟨⟨Z454,(R Z4108 u100 100),Z454,Z454⟩,Z1407,(R (R Z2376 u109 109) u112 112),Z3570⟩,⟨(R u7 Z694 7),Z1534,Z2716,Z3760⟩,⟨Z916,Z1704,(R u123 (R u121 Z3038 121) 123),Z3909⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4037,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u57 Z1223 57),Z2154,Z3388⟩,⟨⟨(R u43 Z493 43),Z4156,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1428,(R u57 Z2496 57),Z3610⟩,⟨(R u48 Z758 48),Z1553,Z2788,Z3792⟩,⟨Z1006,Z1749,(R u57 (R u45 Z3117 45) 57),Z3935⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4061,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1317 u89 89) u122 122),(R u43 Z2225 43),Z3446⟩,⟨Z579,Z1485,Z2586,Z3651⟩,⟨Z814,Z1590,(R u56 Z2815 56),Z3835⟩,⟨(R u6 Z1063 6),(R u45 Z1857 45),(R (R Z3205 u122 122) u125 125),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3974 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1086 70),Z1879,Z3211⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4066,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1322,(R u48 Z2234 48),Z3475⟩,⟨(R Z601 u5 5),Z1492,Z2594,Z3658⟩,⟨Z847,(R Z1610 u64 64),(R Z2855 u120 120),Z3854⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4001,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1130 7),(R u70 Z1950 70),(R (R Z3315 u112 112) u120 120)⟩,⟨⟨Z424,(R Z4090 u100 100),Z424,Z424⟩,Z1383,(R u45 Z2337 45),Z3534⟩,⟨(R u70 Z664 70),Z1518,(R u56 Z2659 56),Z3721⟩,⟨Z889,(R u1 Z1650 1),(R (R u57 (R Z2929 u41 41) 57) u59 59),Z3885⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4021,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u56 Z1172 56),(R u56 (R u48 Z2019 48) 56),Z3353⟩,⟨⟨Z466,Z4117,Z466,Z466⟩,Z1414,(R (R (R Z2430 u107 107) u109 109) u112 112),Z3578⟩,⟨(R u71 Z717 71),Z1539,(R Z2725 u54 54),Z3775⟩,⟨Z952,Z1716,(R u123 Z3086 123),(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4046,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1232 57),(R (R Z2168 u105 105) u122 122),Z3415⟩,⟨⟨Z528,(R Z4166 u60 60),Z528,Z528⟩,Z1453,(R u57 Z2505 57),Z3618⟩,⟨(R Z789 u112 112),Z1564,(R Z2802 u120 120),Z3808⟩,⟨(R Z1027 u5 5),(R u43 Z1763 43),Z3158,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3978,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1097 70),(R (R Z1900 u69 69) u109 109),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4074 u60 60),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1345 u59 59),(R (R (R Z2274 u100 100) u107 107) u112 112),Z3498⟩,⟨Z618,Z1500,(R Z2618 u59 59),Z3666⟩,⟨Z858,Z1622,(R u56 Z2878 56),Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4006,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1144 71),(R u7 Z1962 7),Z3320⟩,⟨⟨Z440,Z4097,Z440,Z440⟩,Z1392,(R u48 Z2342 48),Z3546⟩,⟨(R u70 Z674 70),Z1523,Z2675,Z3735⟩,⟨Z899,(R Z1661 u41 41),(R u57 Z2954 57),Z3902⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4029 u60 60),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u56 Z1181 56),(R u56 (R u48 Z2028 48) 56),Z3376⟩,⟨⟨Z475,Z4147,Z475,Z475⟩,Z1418,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3589⟩,⟨(R u71 Z729 71),Z1544,(R Z2750 u125 125),Z3782⟩,⟨Z976,Z1727,Z3096,Z3925⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4050,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1290,(R (R u43 (R Z2192 u41 41) 43) u47 47),Z3424⟩,⟨Z550,(R Z1478 u125 125),(R Z2563 u54 54),Z3632⟩,⟨(R u1 Z798 1),Z1573,(R u56 Z2808 56),Z3827⟩,⟨Z1041,Z1801,(R (R Z3182 u54 54) u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3986,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1103 70),(R u6 Z1912 6),Z3246⟩,⟨⟨(R u1 Z370 1),(R Z4078 u100 100),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u123 Z1358 123),(R (R u45 (R Z2302 u41 41) 45) u47 47),Z3509⟩,⟨(R u6 Z635 6),Z1509,(R Z2643 u113 113),Z3708⟩,⟨Z873,Z1635,(R (R u56 Z2884 56) u64 64),Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4013,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1152 71),(R u7 Z1974 7),Z3328⟩,⟨⟨Z450,(R Z4102 u100 100),Z450,Z450⟩,Z1403,Z2348,Z3566⟩,⟨Z682,Z1531,(R (R Z2699 u100 100) u120 120),Z3756⟩,⟨Z905,Z1695,(R u123 (R u121 Z3027 121) 123),Z3906⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4033,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1212 u120 120),(R Z2139 u41 41),Z3384⟩,⟨⟨(R u43 Z481 43),Z4152,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1422,(R (R u48 Z2461 48) u64 64),Z3596⟩,⟨(R u48 Z749 48),Z1549,Z2785,Z3787⟩,⟨Z1002,(R Z1745 u100 100),(R u57 (R u45 Z3111 45) 57),Z3930⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4057,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1294,(R (R (R u43 (R Z2196 u41 41) 43) u47 47) u59 59),Z3439⟩,⟨Z575,Z1482,Z2579,Z3642⟩,⟨(R u1 Z808 1),Z1585,(R u56 Z2812 56),Z3831⟩,⟨(R Z1053 u69 69),Z1824,Z3199,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3990,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1122 7),(R u70 Z1938 70),Z3297⟩,⟨⟨(R Z391 u41 41),Z4085,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1377,(R u48 (R u45 Z2332 45) 48),Z3517⟩,⟨(R u6 Z648 6),Z1513,Z2651,Z3715⟩,⟨Z880,Z1639,(R u57 Z2918 57),Z3881⟩⟩,⟨⟨⟨Z161,Z4017,Z161,Z161⟩,Z1164,(R u71 Z2000 71),Z3337⟩,⟨⟨Z457,(R (R Z4110 u60 60) u100 100),Z457,Z457⟩,Z1408,(R (R Z2377 u109 109) u112 112),Z3572⟩,⟨(R u7 Z697 7),Z1535,(R Z2721 u54 54),Z3761⟩,⟨Z921,Z1705,(R u123 (R u121 Z3040 121) 123),Z3910⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4041,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1225 57),Z2161,Z3390⟩,⟨⟨Z495,Z4157,Z495,Z495⟩,Z1431,(R u57 Z2497 57),Z3613⟩,⟨Z760,Z1558,Z2796,Z3801⟩,⟨Z1013,(R u43 Z1751 43),(R u57 Z3118 57),Z3936⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4062,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1318 u89 89) u122 122),(R u43 Z2227 43),Z3469⟩,⟨Z580,Z1486,(R (R Z2588 u113 113) u122 122),Z3652⟩,⟨(R u65 Z821 65),Z1595,Z2817,Z3837⟩,⟨(R u6 Z1069 6),(R u45 Z1860 45),(R (R Z3206 u122 122) u125 125),Z3965⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
