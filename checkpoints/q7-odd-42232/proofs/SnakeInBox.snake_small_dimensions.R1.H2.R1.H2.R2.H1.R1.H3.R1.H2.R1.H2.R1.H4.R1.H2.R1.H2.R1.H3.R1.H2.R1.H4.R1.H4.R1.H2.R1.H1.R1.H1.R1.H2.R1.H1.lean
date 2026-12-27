import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1866985 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138549740404776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243495) (lf 14966972619) (lf 9445818463007429755056)) (node (node (lf 10134659219) (lf 14362116182) (lf 10134659219) (lf 10134659219)) (lf 136902151184567) (lf 122060556427466) (lf 3350935)) (node (lf 981886983818403986) (lf 140200686117047) (lf 13134568226422339960868) (lf 3408215)) (node (lf 30239724216359) (lf 56630687948871) (lf 110016824868412175078228012) (lf 819205))) (node (node (node (lf 1220741) (lf 102266795671606) (lf 1220741) (lf 1220741)) (lf 35737416605737) (lf 121510599237829) (lf 136904835801273)) (node (node (lf 47832447000599) (lf 16912449636) (lf 47832447000599) (lf 47832447000599)) (lf 103916399583387) (lf 139103053766813) (lf 3293455)) (node (lf 2214846487) (lf 1581121) (lf 1908841) (lf 3539297)) (node (lf 127005875364007) (lf 99135754527527676485877828) (lf 69826572574823) (lf 13422878792))) (node (node (node (lf 7379382255801213173892) (lf 12483067962) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 837769598262853778) (lf 122609976533143) (lf 1153060608667254972)) (node (lf 7896026202252887867526) (lf 68723570860085) (lf 69825364451415) (lf 3211559)) (node (lf 35736342749209) (lf 9445602264933595545776) (lf 136905372803241) (lf 3457393)) (node (lf 1400875) (lf 58829979639883) (lf 131407411994831) (lf 12215001142))) (node (node (node (lf 1433735) (lf 139650862661696) (lf 1433735) (lf 1433735)) (lf 855785096552530086) (lf 119311441666201) (lf 141304359002353)) (node (lf 1269787) (lf 35738356244535) (lf 1144036915261587614) (lf 3350935)) (node (lf 11476983971) (lf 55531042054213) (lf 131407411765419) (lf 3473791)) (node (lf 1053944579064422562) (lf 14027432139) (lf 13577312605488510992432) (lf 126454038577176)))) (node (node (node (node (lf 1204359) (lf 12885426228) (lf 1204359) (lf 1204359)) (lf 16040468655) (lf 16040845519) (lf 991333)) (node (node (lf 12013723795) (lf 136353804124246) (lf 12013723795) (lf 12013723795)) (lf 136902151184537) (lf 122060489179290) (lf 3383707)) (node (lf 6241394717) (lf 105015911309471) (lf 1612345848116068390) (lf 3539287)) (node (lf 56628540137507) (lf 127007083520195) (lf 139104127639757) (lf 15704563818))) (node (node (node (lf 188423) (lf 117659958689846) (lf 188423) (lf 188423)) (lf 106114751783081) (lf 120960776315028) (lf 136904768684216)) (node (node (lf 84022336846697872777953286) (lf 136354877866086) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 102816351084699) (lf 1135028616763637916) (lf 3408153)) (node (lf 10805829787) (lf 11806208975238779568176) (lf 62129454243913) (lf 3424615)) (node (lf 1384489) (lf 128106595147973) (lf 69826438324327) (lf 1106020))) (node (node (node (lf 630801) (lf 138550948364346) (lf 630801) (lf 630801)) (lf 34638307581975) (lf 122060220711062) (lf 210015244501054)) (node (lf 84628054252200188107210772) (lf 106115557187757) (lf 69825364418591) (lf 3391797)) (node (lf 4362346525) (lf 9445602263833815416992) (lf 1080992019110232232) (lf 3252619)) (node (lf 58827831861283) (lf 129206509478091) (lf 140203773452495) (lf 1187940))) (node (node (node (lf 1695919) (lf 128656283091016) (lf 1695919) (lf 1695919)) (lf 855784546461073558) (lf 136903761928345) (lf 141304224751857)) (node (lf 50031738707987) (lf 35738356211759) (lf 1585318752055656528) (lf 3473729)) (node (lf 15235113123) (lf 918844288368394372) (lf 1071986469458493610) (lf 10201636888)) (node (lf 12684992683) (lf 14027432133) (lf 13577312604388730732592) (lf 139648178307096)))) (node (node (node (node (lf 1597587) (lf 14630469684) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 7583965263) (lf 1024053)) (node (node (lf 117108257235091) (lf 126458467762266) (lf 117108257235091) (lf 117108257235091)) (lf 1414164371881812010) (lf 8389369947) (lf 3244301)) (node (lf 14832345243) (lf 140200551833775) (lf 131407277777063) (lf 3490139)) (node (lf 96218610196643) (lf 127007486173379) (lf 1135039063399416012) (lf 17046741118))) (node (node (node (lf 1237127) (lf 128655075131446) (lf 1237127) (lf 1237127)) (lf 8855301943827497320592) (lf 1761367) (lf 141304224653533)) (node (node (lf 118208171548823) (lf 136355146301546) (lf 118208171548823) (lf 118208171548823)) (lf 846779546229620890) (lf 6376087631) (lf 3162395)) (node (lf 12819095707) (lf 106115691421881) (lf 62129454227497) (lf 3359083)) (node (lf 101716168335525) (lf 128107668906181) (lf 132507192090855) (lf 16643981319))) (node (node (node (lf 1679517) (lf 117660629778496) (lf 1679517) (lf 1679517)) (lf 11437260579666835849238) (lf 5973401625) (lf 141304358887647)) (node (lf 101715094462613) (lf 139100906021021) (lf 140202699612367) (lf 3424567)) (node (lf 864779649745649808) (lf 13624713411) (lf 1630363545496281162) (lf 3416479)) (node (lf 129204227498147) (lf 129206509461699) (lf 8855513644349823500462) (lf 10200973336))) (node (node (node (lf 401425) (lf 139651399532616) (lf 401425) (lf 401425)) (lf 31339772813337) (lf 1558297154291458122) (lf 1157564759124345024)) (node (lf 120407194837147) (lf 69823350956063) (lf 1585317652275527712) (lf 3342663)) (node (lf 55528357437477) (lf 1630279) (lf 62129722712165) (lf 12214902838)) (node (lf 15906250925) (lf 15906480325) (lf 141303419363561) (lf 109962437656616)))) (node (node (node (node (lf 172037) (lf 16107044916) (lf 172037) (lf 172037)) (lf 1450033) (lf 941365585509941392) (lf 2039929)) (node (node (lf 1237015) (lf 15435874404) (lf 1237015) (lf 1237015)) (lf 105016045559979) (lf 121510733455565) (lf 3162383)) (node (lf 12684861589) (lf 9371810785588751548574) (lf 1071984270166999206) (lf 3440993)) (node (lf 127005875314855) (lf 8486430125394151096454) (lf 1957999) (lf 1105972))) (node (node (node (lf 40134926082057) (lf 105565599039546) (lf 40134926082057) (lf 40134926082057)) (lf 12282388643) (lf 12617996333166656798742) (lf 140754468831452)) (node (node (lf 118209782145171) (lf 139654083887216) (lf 118209782145171) (lf 118209782145171)) (lf 35738222026797) (lf 8523604055) (lf 3522847)) (node (lf 14966841503) (lf 106115691323553) (lf 136904835915977) (lf 3285391)) (node (lf 8560081976655523119240) (lf 8560262138234951729288) (lf 140203907735783) (lf 10201735192))) (node (node (node (lf 385041) (lf 128655746220096) (lf 385041) (lf 385041)) (lf 105015777091751) (lf 119311441764553) (lf 140754603065534)) (node (lf 7969822190145161576596) (lf 1135012671898730668) (lf 1144036915530088654) (lf 3391803)) (node (lf 2886000675) (lf 15235375299) (lf 131407546245291) (lf 3359103)) (node (lf 129205167055019) (lf 1053955576194228418) (lf 62129856946225) (lf 109961363914776))) (node (node (node (lf 1450129) (lf 128657088397396) (lf 1450129) (lf 1450129)) (lf 35737953542185) (lf 1558297154224209946) (lf 3195139)) (node (lf 120409073901723) (lf 106115691405495) (lf 15772442819) (lf 3490121)) (node (lf 94569275629700) (lf 56630151028807) (lf 68726792478821) (lf 13422862408)) (node (lf 8707709976289488486564) (lf 7449731147) (lf 9445818464107210014928) (lf 11275108392))))) (node (node (node (node (node (lf 1204357) (lf 139649252048936) (lf 1204357) (lf 1204357)) (lf 11879702699) (lf 16040714443) (lf 1859763)) (node (node (lf 10403094675) (lf 126458199326806) (lf 10403094675) (lf 10403094675)) (lf 136901614297257) (lf 122060556427418) (lf 3449251)) (node (lf 2214830107) (lf 140200686117039) (lf 1892455) (lf 3424599)) (node (lf 56628003282983) (lf 98531217785703672605851654) (lf 139104396091627) (lf 1089636))) (node (node (node (lf 1351813) (lf 105565330604086) (lf 1351813) (lf 1351813)) (lf 62125695672361) (lf 121510599237781) (lf 140754200363224)) (node (node (lf 47830836371475) (lf 17046683748) (lf 47830836371475) (lf 47830836371475)) (lf 105015911276715) (lf 139103053717709) (lf 3326223)) (node (lf 4228128799) (lf 35738356162593) (lf 62129454243941) (lf 3391845)) (node (lf 6715398561535624495238) (lf 99135754527523827993837576) (lf 62129856897071) (lf 14228185172))) (node (node (node (lf 7379454313395251101828) (lf 126456320278586) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094074917) (lf 122060287959238) (lf 2089087)) (node (lf 7896026205551489900678) (lf 35738221977645) (lf 52232909938719) (lf 3309863)) (node (lf 2214846489) (lf 9445602264933595545760) (lf 132506789159081) (lf 3482023)) (node (lf 32438747504683) (lf 58829979607107) (lf 131407411994799) (lf 13422362641))) (node (node (node (lf 1695879) (lf 117661166649416) (lf 1695879) (lf 1695879)) (lf 855785096552530070) (lf 136903762043033) (lf 141304359002305)) (node (lf 17044376608787) (lf 35738356244527) (lf 6376104025) (lf 3375425)) (node (lf 12013854883) (lf 117111478853827) (lf 129207851638955) (lf 3506559)) (node (lf 1417261) (lf 13758980293) (lf 111225344864161882050265136) (lf 128653061865496)))) (node (node (node (node (lf 1335431) (lf 13422362676) (lf 1335431) (lf 1335431)) (lf 11745452199) (lf 8781650092566125297862) (lf 991285)) (node (node (lf 12013756563) (lf 138552827412566) (lf 12013756563) (lf 12013756563)) (lf 136901614182553) (lf 1810525) (lf 3227913)) (node (lf 10805813403) (lf 140200551866551) (lf 128108608643271) (lf 3359067)) (node (lf 56628540203047) (lf 118211393167559) (lf 139104127639725) (lf 16107217008))) (node (node (node (lf 319495) (lf 119858981978166) (lf 319495) (lf 319495)) (lf 106114751766697) (lf 118761551593620) (lf 1153058409375531192)) (node (node (lf 87421443301523) (lf 138553901154406) (lf 87421443301523) (lf 87421443301523)) (lf 855787295844221098) (lf 1135028616360984732) (lf 3424537)) (node (lf 12819112095) (lf 11806208975238779568160) (lf 62129454243881) (lf 3457383)) (node (lf 89464347826477860678582308) (lf 110514274869385) (lf 61030076833839) (lf 15436144742))) (node (node (node (lf 630789) (lf 139650460008506) (lf 630789) (lf 630789)) (lf 1396149973103861798) (lf 1777753) (lf 1720444884026638398)) (node (lf 84628054252200188107210760) (lf 106115557187741) (lf 122610245099727) (lf 3424565)) (node (lf 4362346521) (lf 4765294659) (lf 1117020816129196200) (lf 3449251)) (node (lf 102816082665643) (lf 129206375243971) (lf 140203773452463) (lf 15435874321))) (node (node (node (lf 927837191354318982) (lf 131954818023496) (lf 927837191354318982) (lf 927837191354318982)) (lf 1515577) (lf 1794139) (lf 141304224751809)) (node (lf 10404224882845128286226) (lf 35738356211743) (lf 1585318752055656480) (lf 3506497)) (node (lf 8338730055520019054755) (lf 954873085387358340) (lf 1062978719843958954) (lf 11275378728)) (node (lf 15906218155) (lf 14832771277) (lf 132507192107241) (lf 11274715176)))) (node (node (node (node (lf 1597603) (lf 819252) (lf 1597603) (lf 1597603)) (lf 16040452263) (lf 5436448841) (lf 827477)) (node (node (lf 117108525670547) (lf 128657491050586) (lf 117108525670547) (lf 117108525670547)) (lf 1414164371881811994) (lf 6241869853) (lf 3260685)) (node (lf 10805813397) (lf 140200551833759) (lf 127008828350631) (lf 3318163)) (node (lf 127004935774371) (lf 127008023044291) (lf 1135039063399415980) (lf 10201653272))) (node (node (node (lf 1368199) (lf 131953610063926) (lf 1368199) (lf 1368199)) (lf 8855301943827497287824) (lf 1540282755513507910) (lf 141304224653501)) (node (node (lf 118209782161559) (lf 138554169589866) (lf 118209782161559) (lf 118209782161559)) (lf 855786745484361882) (lf 8523604059) (lf 3195163)) (node (lf 14966579355) (lf 106115691421873) (lf 57731139051561) (lf 3391851)) (node (lf 101716168335497) (lf 119310502109321) (lf 140203907735787) (lf 16644104312))) (node (node (node (lf 1679533) (lf 119859653066816) (lf 1679533) (lf 1679533)) (lf 105015777091763) (lf 48934106505241) (lf 141304358756543)) (node (lf 119309428007063) (lf 139101174472877) (lf 140202699612319) (lf 3473719)) (node (lf 864779649745617040) (lf 15235326147) (lf 1630363545496281130) (lf 3473789)) (node (lf 129205167038635) (lf 129207314800843) (lf 9372026984762365821102) (lf 100065759117336))) (node (node (node (lf 663569) (lf 117661971955796) (lf 663569) (lf 663569)) (lf 35737953558569) (lf 1558297154291458074) (lf 1157563659344281792)) (node (lf 102814874558611) (lf 34638576148511) (lf 15772475619) (lf 3375433)) (node (lf 55528894308389) (lf 47833655337027) (lf 68727060930667) (lf 12483338298)) (node (lf 12684992677) (lf 15906611405) (lf 141303419347177) (lf 116559507521576)))) (node (node (node (node (lf 303109) (lf 16643981364) (lf 303109) (lf 303109)) (lf 35737416622121) (lf 1080978823360118928) (lf 141303956185305)) (node (node (lf 30238247673875) (lf 15704342628) (lf 30238247673875) (lf 30238247673875)) (lf 105016045559963) (lf 139103053766869) (lf 3211535)) (node (lf 14832345237) (lf 9371810785588751483038) (lf 1044962122311188646) (lf 3473761)) (node (lf 100617059360931) (lf 8486466154191170060422) (lf 62129856929895) (lf 12214919222))) (node (node (node (lf 79790579942186610048679940) (lf 109963645616186) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12282388627) (lf 1540282755446259734) (lf 140754468831420)) (node (node (lf 118209782210711) (lf 138555109113976) (lf 118209782210711) (lf 118209782210711)) (lf 35738222026781) (lf 6376054815) (lf 3178785)) (node (lf 8191210140627843104918) (lf 106115557171361) (lf 136904835915945) (lf 3375473)) (node (lf 8560118005452542083208) (lf 8560262142083443769480) (lf 140203907735759) (lf 11274616849))) (node (node (node (lf 647185) (lf 131954281152576) (lf 647185) (lf 647185)) (lf 105015642841239) (lf 136903762043093) (lf 140754602934462)) (node (lf 7969822186296669536392) (lf 1135012671898730652) (lf 1004422578034032798) (lf 3440955)) (node (lf 11208532131) (lf 1017924579749298371) (lf 130307900334251) (lf 3383707)) (node (lf 129205167022243) (lf 5436448843) (lf 62129722499121) (lf 117657945423896))) (node (node (node (lf 1712273) (lf 131955623329876) (lf 1712273) (lf 1712273)) (lf 35737953542169) (lf 122610379350219) (lf 3219847)) (node (lf 120409073868947) (lf 106115691405487) (lf 15772442787) (lf 3195211)) (node (lf 1368103) (lf 56630687899719) (lf 68727060930661) (lf 14228168788)) (node (lf 1433647) (lf 14966989007) (lf 9445818464107210014896) (lf 126455112319016))))) (node (node (node (node (node (lf 1335429) (lf 12214255668) (lf 1335429) (lf 1335429)) (lf 11879702695) (lf 14966972615) (lf 1851570)) (node (node (lf 12013707411) (lf 128657222615126) (lf 12013707411) (lf 12013707411)) (lf 136901614297241) (lf 999920078253801626) (lf 3514795)) (node (lf 6241361947) (lf 140200686117023) (lf 1612349146718330950) (lf 3473751)) (node (lf 56628540153895) (lf 98531217821735768159698950) (lf 132507057873101) (lf 15435874309))) (node (node (node (lf 1613957) (lf 109963377180726) (lf 1613957) (lf 1613957)) (lf 62126769446957) (lf 121510330671253) (lf 140754200363192)) (node (node (lf 47832446984211) (lf 128658296356966) (lf 47832446984211) (lf 47832446984211)) (lf 105015911276699) (lf 139103053717661) (lf 3162391)) (node (lf 2080595991) (lf 35737953509409) (lf 57731273498697) (lf 3424613)) (node (lf 8486285992611741450374) (lf 99135754527527676485877768) (lf 69826572574799) (lf 14362402902))) (node (node (node (lf 237585) (lf 128655343566906) (lf 237585) (lf 237585)) (lf 11363464596172608667668) (lf 122060287959190) (lf 210015244632158)) (node (lf 7896026205551422750854) (lf 35738221977629) (lf 69825364451407) (lf 3424553)) (node (lf 4362346527) (lf 9445602264933595480224) (lf 136904835670185) (lf 3506545)) (node (lf 58827831877675) (lf 12175328513094859710530) (lf 140203773485263) (lf 14362001425))) (node (node (node (lf 1433759) (lf 13422592072) (lf 1433759) (lf 1433759)) (lf 828762948696850582) (lf 136903762026697) (lf 141304358969585)) (node (lf 50031738724379) (lf 35738356244511) (lf 6376103969) (lf 3408193)) (node (lf 15235080355) (lf 117111747289283) (lf 1071986469458690250) (lf 3539327)) (node (lf 7315267629) (lf 14832738507) (lf 13577312605488510795824) (lf 131951596797976)))) (node (node (node (node (lf 1597575) (lf 14227767348) (lf 1597575) (lf 1597575)) (lf 12819226795) (lf 1712209) (lf 1024101)) (node (node (lf 801725406134829203) (lf 139652339056726) (lf 801725406134829203) (lf 801725406134829203)) (lf 864792845495894168) (lf 6241869909) (lf 3178765)) (node (lf 10537361557) (lf 140200551866543) (lf 128108608643239) (lf 3391835)) (node (lf 88858040197222780681601030) (lf 127008023060679) (lf 139104396091597) (lf 16644087928))) (node (node (node (lf 581639) (lf 12214632502) (lf 581639) (lf 581639)) (lf 7084346957107568115856) (lf 120960574849172) (lf 2072701)) (node (node (lf 100615582834835) (lf 139653412798566) (lf 100615582834835) (lf 100615582834835)) (lf 855787295844221082) (lf 1826911) (lf 3490073)) (node (lf 14966595743) (lf 11806208975238511067168) (lf 57731273269289) (lf 3506535)) (node (lf 89464347826477860678582280) (lf 119310502125705) (lf 69826438291535) (lf 15704580202))) (node (node (node (lf 9887797121271134814212) (lf 109964048269376) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1396149973103861782) (lf 5973401685) (lf 1720444884026638398)) (node (lf 84628054252200188107194376) (lf 139101174472891) (lf 140202699612375) (lf 3359031)) (node (lf 87045020344130017658339344) (lf 5033746499) (lf 1925227) (lf 3187075)) (node (lf 129204361732267) (lf 129207314784459) (lf 9372026984762366017742) (lf 16643981329))) (node (node (node (lf 139273) (lf 136352864600136) (lf 139273) (lf 139273)) (lf 35737953558581) (lf 52233044189259) (lf 141304224686273)) (node (lf 10404368998033204142098) (lf 69823350956087) (lf 1585318752055590944) (lf 3522881)) (node (lf 29139809902627) (lf 954875284410613892) (lf 1071985919098699946) (lf 425989)) (node (lf 11879686309) (lf 15906513101) (lf 141303419363565) (lf 100066832859176)))) (node (node (node (node (lf 873787397950718084) (lf 15435874356) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040583343) (lf 7583965261) (lf 827445)) (node (node (lf 117108525703317) (lf 131956025983066) (lf 117108525703317) (lf 117108525703317)) (lf 1414164371814563866) (lf 6241820749) (lf 3293453)) (node (lf 12684894365) (lf 7084410014100092207262) (lf 131407143297191) (lf 3375457)) (node (lf 100617059377319) (lf 127008023109831) (lf 1080994218401956012) (lf 11275395112))) (node (node (node (lf 1630343) (lf 138550679928886) (lf 1630343) (lf 1630343)) (lf 8855301943827363070096) (lf 1540282755513507862) (lf 141304224522429)) (node (node (lf 100615985488019) (lf 139653681234026) (lf 100615985488019) (lf 100615985488019)) (lf 1548349) (lf 6376087583) (lf 3408159)) (node (lf 12819095703) (lf 141300197744829) (lf 62129453998121) (lf 3457387)) (node (lf 128104447402121) (lf 128106595131529) (lf 132507192090831) (lf 16912539772))) (node (node (node (lf 918828892453732484) (lf 12885721152) (lf 918828892453732484) (lf 918828892453732484)) (lf 101717107957927) (lf 5973385289) (lf 140203773386943)) (node (lf 101715094446217) (lf 139101174472861) (lf 140202699579599) (lf 3506487)) (node (lf 864779649611399312) (lf 13624729795) (lf 1630363545428901930) (lf 3506557)) (node (lf 102816082649251) (lf 129207314768067) (lf 9372026984762097385646) (lf 102264782405656))) (node (node (node (lf 1187977) (lf 14227898452) (lf 1187977) (lf 1187977)) (lf 35737953558553) (lf 12765570287955624935450) (lf 3162371)) (node (lf 120409073885339) (lf 69823216705591) (lf 15504007363) (lf 3424585)) (node (lf 92370051022980) (lf 56629748359235) (lf 62129722712141) (lf 12885426181)) (node (lf 15906218149) (lf 1695823) (lf 132507057856721) (lf 117659019165736)))) (node (node (node (node (lf 565253) (lf 16912449588) (lf 565253) (lf 565253)) (lf 62125695688745) (lf 1080978823225868432) (lf 141303956185273)) (node (node (lf 47830433718291) (lf 16107044964) (lf 47830433718291) (lf 47830433718291)) (lf 103916399648939) (lf 121510733455517) (lf 3244303)) (node (lf 14832607389) (lf 9371810785588483047582) (lf 1071984270166769830) (lf 3490145)) (node (lf 127005338427555) (lf 8486466157489704943750) (lf 69826572574827) (lf 12483354682))) (node (node (node (lf 110512261243017) (lf 117660227125306) (lf 110512261243017) (lf 110512261243017)) (lf 12550824099) (lf 122610110881991) (lf 140754468700348)) (node (node (lf 6715326495144419672198) (lf 139654620758136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723839311931) (lf 8523603999) (lf 3244321)) (node (lf 1318945) (lf 141300197728417) (lf 128108608430249) (lf 3408241)) (node (lf 8560118009301034123400) (lf 1663051) (lf 140203907735727) (lf 426001))) (node (node (node (lf 9961593105864873607174) (lf 136352327729216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 100617327796375) (lf 119311441764505) (lf 140203706269886)) (node (lf 7969822190145161576584) (lf 1135012671898615964) (lf 1144036915530088606) (lf 3506491)) (node (lf 12013838499) (lf 1613893) (lf 131407411962059) (lf 3408255)) (node (lf 837765199746654370) (lf 7315497035) (lf 62129454063665) (lf 119856968712216))) (node (node (node (lf 1543675923) (lf 138552693194836) (lf 1543675923) (lf 1543675923)) (lf 31339638497305) (lf 122610379350171) (lf 3227907)) (node (lf 837756402579759250) (lf 106115691405471) (lf 1053968771877191842) (lf 3342667)) (node (lf 30239321546787) (lf 47834057990211) (lf 62129722662989) (lf 14362001413)) (node (lf 3288719399) (lf 16040730831) (lf 9445818464107209818288) (lf 128654135607336))))) (node (node (node (node (node (lf 1597573) (lf 12482723892) (lf 1597573) (lf 1597573)) (lf 12819243183) (lf 16040714439) (lf 1024121)) (node (node (lf 10403111059) (lf 131955757547606) (lf 10403111059) (lf 10403111059)) (lf 136902151184553) (lf 120960977551514) (lf 3547567)) (node (lf 4093911069) (lf 105015911309487) (lf 1612349146718330918) (lf 3490135)) (node (lf 56628003266595) (lf 118210990497987) (lf 132507057873069) (lf 15436128358))) (node (node (node (lf 73735) (lf 116560447045686) (lf 73735) (lf 73735)) (lf 62126769446953) (lf 120960776315076) (lf 140754200232120)) (node (node (lf 47832447049751) (lf 131956831289446) (lf 47832447049751) (lf 47832447049751)) (lf 105015911211163) (lf 995415378645057692) (lf 3375385)) (node (lf 86441664369572614550798358) (lf 96716463925156082222497824) (lf 57731273498665) (lf 3359079)) (node (lf 8486322024707295297670) (lf 99135754527527676485861384) (lf 69826572574767) (lf 819207))) (node (node (node (lf 368657) (lf 131953878499386) (lf 368657) (lf 368657)) (lf 1499191) (lf 118761685827734) (lf 210015244632126)) (node (lf 1253401) (lf 68723839311925) (lf 69825364418639) (lf 3506473)) (node (lf 2214830105) (lf 9445602264933327044768) (lf 1117024664621465800) (lf 3539313)) (node (lf 58827831894059) (lf 120410416455883) (lf 140203773485231) (lf 819217))) (node (node (node (lf 1695903) (lf 126457259802696) (lf 1695903) (lf 1695903)) (lf 855785096552431766) (lf 136903762026649) (lf 141304358969537)) (node (lf 50031738740763) (lf 69823350956091) (lf 6241853473) (lf 3440961)) (node (lf 12013887651) (lf 117111747322053) (lf 1071986469458690218) (lf 1106053)) (node (lf 7315365933) (lf 15906480331) (lf 13577312605488242360368) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 14362001460) (lf 1335443) (lf 1335443)) (lf 16040452267) (lf 5436465225) (lf 1024085)) (node (node (lf 1220629) (lf 14630551642) (lf 1220629) (lf 1220629)) (lf 1531963) (lf 6241869901) (lf 3195149)) (node (lf 12684861595) (lf 140200551866527) (lf 131407277777095) (lf 3440987)) (node (lf 88859811084653856798556166) (lf 118211393151171) (lf 139104396091565) (lf 16912523388))) (node (node (node (lf 1122439) (lf 126456051843126) (lf 1122439) (lf 1122439)) (lf 8855234388183685070992) (lf 990910679573102740) (lf 1711436585126035516)) (node (node (lf 118207768879251) (lf 131957099724906) (lf 118207768879251) (lf 118207768879251)) (lf 855787295844155546) (lf 6376087639) (lf 3522841)) (node (lf 10671579287) (lf 11806208974138999439392) (lf 62129454227529) (lf 3539303)) (node (lf 89464347826477860678565896) (lf 128106595147913) (lf 69826438291503) (lf 16107233392))) (node (node (node (lf 1417373) (lf 116561118134336) (lf 1417373) (lf 1417373)) (lf 1396146674501730326) (lf 5973401673) (lf 1720444884026638398)) (node (lf 84122774184073) (lf 139100906021037) (lf 122610245099679) (lf 3408183)) (node (lf 725166411895472272) (lf 13356277955) (lf 59930564976683) (lf 3219847)) (node (lf 102815948431523) (lf 120410416439491) (lf 9372026984762366017710) (lf 92369177608216))) (node (node (node (lf 270353) (lf 138551887888456) (lf 270353) (lf 270353)) (lf 31339772813353) (lf 52233044189211) (lf 141303956250817)) (node (lf 102815008792731) (lf 69823350956079) (lf 1585318751787155488) (lf 3547567)) (node (lf 29140078370853) (lf 954875284611965060) (lf 1941613) (lf 1089588)) (node (lf 12685025453) (lf 14832738501) (lf 132507192107185) (lf 105564391079976)))) (node (node (node (node (lf 73733) (lf 15704342580) (lf 73733) (lf 73733)) (lf 8781505959783715651750) (lf 7583965257) (lf 696373)) (node (node (lf 702645114753925252) (lf 139652607492186) (lf 702645114753925252) (lf 702645114753925252)) (lf 105016045559987) (lf 8389369941) (lf 3326221)) (node (lf 14832378013) (lf 9371810785588751548590) (lf 1071984270166999238) (lf 3408225)) (node (lf 127005338443943) (lf 7896134315035445444742) (lf 1135039063399170220) (lf 425991))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 12550856883) (lf 1540279456911376406) (lf 139104127525053)) (node (node (lf 118208171532435) (lf 138554572243056) (lf 118208171532435) (lf 118208171532435)) (lf 35738222026805) (lf 6376054863) (lf 3440927)) (node (lf 14966579351) (lf 106115691389105) (lf 136905372803303) (lf 3309933)) (node (lf 6789194545579406164104) (lf 7969930299079227113608) (lf 132507192090799) (lf 17046757502))) (node (node (node (lf 253969) (lf 126456722931776) (lf 253969) (lf 253969)) (lf 101717107957911) (lf 5973286937) (lf 140754603065566)) (node (lf 7969714099905612644488) (lf 864795044787617948) (lf 140202699579551) (lf 3522871)) (node (lf 1335331) (lf 15235342531) (lf 131407546245323) (lf 3539325)) (node (lf 129204361715875) (lf 981897982156300482) (lf 1974385) (lf 105563317338136))) (node (node (node (lf 1319057) (lf 126458065109076) (lf 1319057) (lf 1319057)) (lf 31339772715033) (lf 1558296054712582170) (lf 3187075)) (node (lf 102815008776339) (lf 69823216705583) (lf 15504007331) (lf 3457353)) (node (lf 94569074278532) (lf 47834058006599) (lf 62129722712109) (lf 12885991488)) (node (lf 15906349229) (lf 5302214727) (lf 141303419314353) (lf 119858042454056)))) (node (node (node (node (lf 1122437) (lf 17046683700) (lf 1122437) (lf 1122437)) (lf 62126769446959) (lf 1744981) (lf 141303956054201)) (node (node (lf 47830836387863) (lf 16643981412) (lf 47830836387863) (lf 47830836387863)) (lf 103916399648923) (lf 139103053766861) (lf 3260687)) (node (lf 8117414157133615939732) (lf 9371806279240076607646) (lf 1071983720075411622) (lf 3514795)) (node (lf 127005875298467) (lf 1646665) (lf 62129856929839) (lf 12886007872))) (node (node (node (lf 6198790635083801870468) (lf 119859250413626) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12550824083) (lf 122610110881943) (lf 139104060407996)) (node (node (lf 7895918115861830975622) (lf 139654889193596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33539064504365) (lf 52232909938767) (lf 3277089)) (node (lf 2214846493) (lf 7121298999747529801888) (lf 136905372803273) (lf 3441009)) (node (lf 8560118009301034107016) (lf 58829979623499) (lf 140203773485287) (lf 1187892))) (node (node (node (lf 1302663) (lf 138551351017536) (lf 1302663) (lf 1302663)) (lf 105015642742935) (lf 136903762043081) (lf 141304359002361)) (node (lf 7969822190145161560200) (lf 1564735) (lf 1144036915530023070) (lf 3522875)) (node (lf 15235063971) (lf 55530236715075) (lf 131407411962027) (lf 3441023)) (node (lf 1053937981860438178) (lf 6241787981) (lf 13577312605488510992464) (lf 10201366552))) (node (node (node (lf 1812127763) (lf 119861129461846) (lf 1812127763) (lf 1812127763)) (lf 35737953443865) (lf 122610245001371) (lf 3326211)) (node (lf 981871590655615122) (lf 140200686117051) (lf 59930162274341) (lf 3359063)) (node (lf 56627600613411) (lf 56630687883331) (lf 62129722662957) (lf 14362386518)) (node (lf 3154468903) (lf 13893198023) (lf 9445818464106941382832) (lf 131952670539816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1592460c0b3088d 0x172461c35306a2 0x1d3c34d48c58d36 0x231e000805d0cf2) (w 0x110a464c1890316 0xbd432348cb871a 0x233e2688480919b 0x162402a48d187a6)) (q (w 0x1c9c28245898b16 0x19d43a6868c91a7 0x15aa46ac001009a 0x246bc4f907aa) (w 0x166c28346758cea 0x13433d868e91b3 0x152347c69b0cf7 0x159c2b681f707ce))) (q (q (w 0x236e16885888d37 0x181246ec49f00a9 0x61412548df89e6 0x238e050824c91c3) (w 0x120a472c0fb0905 0x1caa473c2ad0272 0x23ae36988e98e86 0x23b62dd86610cad)) (q (w 0x23be187830d00d5 0x18e2478c29f0905 0x199432b48f387ce 0x23de10a806a91eb) (w 0x15b2398c75b0e61 0x15c42a945b18b62 0x23ee0ed856c91f3 0x23f62e5840700d5)))) (q (q (q (w 0x111247bc40711ed 0xf9447948ff88b6 0x240622c844691e7 0x1db4481c6150f01) (w 0x12fc1c08432920b 0x241e3a5875e897f 0x1a1437c49098e06 0x242e1b889008df3)) (q (w 0x189a486c38d1201 0x2446335890f8502 0x1892489c6630c71 0x245e33589158502) (w 0x112248cc3790a09 0x1d6c3ac491b899a 0x247e1b88446923b 0x152490c66b0c4d))) (q (q (w 0x16f4035492385a6 0x12b4222492589ae 0x24a62598648924f 0x189a495c45b088d) (w 0x116c314492d88b6 0x24c62518638925f 0x24ce29d82870c49 0x98a49ac3d30911)) (q (w 0x1d643244937846e 0x1d3c35949398d12 0x24ee176824a8d67 0x24f624582b50c79) (w 0xac2358c74d0d61 0x1b8a49fc31d041a 0x250e36689418eb6 0x1d7c34186d10495))))) (q (q (q (q (w 0x251e29f8622928b 0x1ab2483c9070c8d 0x163c02a46ad8e3e 0x1c8e3a887229293) (w 0x188a364c7510d91 0x844035494b8a6e 0x1964492865a929b 0x91436486a8924b)) (q (w 0x6c00c8017019a 0x253e48e87148d53 0xe3428b49518c8a 0x25562e4865692a7) (w 0x12e4324495789aa 0x8dc18582ac92b3 0x24de17c893692b7 0x14124aec37b0865))) (q (q (w 0x16344a4495f8b42 0x1b163a586c49293 0x18124b0c0fb0565 0xd3c1cc45138a26) (w 0x2596301856692c7 0x1a8a4b3c41709dd 0x1aea340c05d0d02 0x1412351c6a50e9a)) (q (w 0x4f406e46a586f6 0x25a611381ae8d77 0x1c0a4b5c75b0dfd 0x242421947038e96) (w 0x25be25c895912db 0xbb4324497186f6 0x23d24bac4b912e7 0xbd44ac49778b66)))) (q (q (q (w 0x1bde3a186f692f3 0x196a4bdc45d088d 0x128446e497d8602 0x149429387f091bb) (w 0x219c29987fa92ff 0x14cc3ff497f92fe 0xb4c46e498190d6 0x18f24c1c6390c76)) (q (w 0x260444e498585aa 0xd422487a49303 0x148c44149878062 0x14bc3fc49899102) (w 0x14c4432498b8a6a 0x26064c0898b0fe2 0xf5a4c6c3ef06d9 0xb54491498f91e6))) (q (q (w 0x26460cc81bc9247 0x25224c9c0890179 0x265631e863b094a 0x2654491858d1261) (w 0x13c16c466d8cda 0xf8c1b642d985b6 0xb9c32542db86a2 0xf0c1df88d48c97)) (q (w 0x11cc23880e501d2 0x19d2498c1c50392 0x1a3402646758cee 0x1a3615b832a8cef) (w 0x265e0a282eb0659 0x177c39d875b11a5 0x26661bd841711a7 0x19e2347c68f00b9)))))) (q (q (q (q (q (w 0x241c36846798e9e 0x2676176899b8496 0x1a9e366875b0d4d 0x1b36245835d0859) (w 0x2844cfc2e10499 0xd7c1b983a29343 0xe8e2d4850686bf 0x177a4d1c4170bd1)) (q (w 0x16a428249a5882e 0x1bb24d4c37b134f 0x13f430246878d0e 0x26ae33086388ddb) (w 0x1222494c2e71251 0x52c4b349ad87b2 0x26be0cf851e92cf 0x19124d8c28304c9))) (q (q (w 0x57c30249b38b3a 0x26de11385e0936b 0x10d20b4c1690c09 0x1c5427549b98142) (w 0x52c21a86ff0d12 0x89c0d646898142 0x26ee0b98244835b 0x26f6007801109f9)) (q (w 0x26fe383871f0da9 0x1a164d186850e89 0x1d7c4e0c74b0e51 0x1b463a586d09387) (w 0x25144b949c58ebe 0x105c274494585da 0x141a4e4c455138f 0x1d7c32249cb830a)))) (q (q (q (w 0xaca341c7290d06 0x18543e449cd8abe 0x26f430247c98f7e 0x25ee059897a939f) (w 0x11ca342c6850e39 0x166c28249d181c2 0x275614280dc93a7 0x1d644ebc75b0e75)) (q (w 0x1c524ecc5df0eb3 0xaa424449db92d6 0x1c724eec3d511ae 0x198c4be471d8e3e) (w 0x19244e2824c93bf 0x1cac28249e185ea 0x10cc382872b8e86 0xd1a4f2c37b13c7))) (q (q (w 0x1a7402e49e78c42 0x27a64b686448d3b 0x191a4f5c5a106f6 0x105c1d049ed85ce) (w 0x1d024f7c44f06f6 0x1d842f389f18e86 0x271e22789c693e7 0x148c4af89c30c91)) (q (w 0x27de498855293eb 0x18124fcc9f10dd1 0x27f61ab89fb8482 0x27fe1cc80110026) (w 0x195a500c8e90e09 0xab2501c6610b72 0x158c1594a05810e 0x1b5e37786d6940f))))) (q (q (q (q (w 0x1bd2504c4591195 0x19bc4a546f58e96 0x283633386269417 0x1aaa395c72b0ec1) (w 0x1d8c32246ab8e96 0x1c92507c7070e3e 0x8dc30247258e96 0x284e2df86569423)) (q (w 0x195a50ac2270bd1 0xc2c1344a178cbe 0x19ce17f86729433 0x116c409861710e9) (w 0x19844d585eb0c46 0x286e44088a1113e 0x464214845b1035 0x84012842c943b))) (q (q (w 0x203c50e8949143f 0x28764d5863d101a 0x288633086651175 0x288e45086151039) (w 0x12b425784831021 0xdec292810f13c6 0x2054409880b1292 0x188c22584650ede)) (q (w 0x17ac31e85b90b32 0x184c50e880d1356 0x223a512c81b1026 0x289e25684af0906) (w 0x1b5414189a11059 0x1c1c296871f0ff2 0xdec513843313c6 0x21543ef88651082)))) (q (q (q (w 0x112c13582d1021e 0x2524491846708ca 0x286c43a86230c4a 0x185444f87831132) (w 0x17ac2c68a250c2e 0x166451189ab0c7a 0x252250dca210b72 0xf62510c0210232)) (q (w 0x1d3434c4a2586a2 0x1d3608784868d33 0x11224ffc9ff0891 0x135c32d4a27826a) (w 0xfac2fe4a298626 0x1d9c4a480550c72 0xb4c16a833300d6 0xfac31c42d38606))) (q (q (w 0x10a2199c5f50832 0x185443a43eb88b6 0x28841f585f58c2e 0xc5410385fd0c6e) (w 0x184c49587a29457 0x24ae01880350f52 0xccc515831100d6 0x135426b82d30a7e)) (q (w 0x19943e486590cae 0x28b630b87a29457 0x28be146831100d6 0x17ec2ff858d0831) (w 0xa0c18a82070b1b 0x116c231845f145e 0xb4c51586250c46 0x195c32c84d509ae))))))) (q (q (q (q (q (q (w 0x17d2169c7c90cca 0x186450d4a2b88b6 0x286e3e482d30c5a 0x116c3d186130f51) (w 0xcc4182862700d6 0x1f242dd85bd0cb6 0x19b451643318cca 0xcc426b806b0ece)) (q (w 0x16f42dd87c905ae 0xcc650d811d05a6 0x196c09a88ff094d 0x14c495806b09ae) (w 0xb4c2dd85bd0662 0x286c08e86650f92 0x11241aa83d88663 0x1ac09881350912))) (q (q (w 0x133424f865b130e 0x19942188a1b0662 0x16f42dd85b30f92 0x117c4a342d385a6) (w 0x84012842a8663 0x1f242fa8767932a 0x23b2169c66505a6 0xc3432c47a389aa)) (q (w 0x25324c3c5bd1257 0x10f428e894d8066 0x252c29b865909ae 0x1f2433285b91406) (w 0x28ac1694a038f46 0x24943d187c911de 0x1ea43d187c90cca 0xcc44ff42d38c2a)))) (q (q (q (w 0x1f243d188ef1406 0x199426b81350626 0x23be3e487a300d6 0x252408e89951019) (w 0x1d9e22d876693ff 0x18dc3b3877b13fd 0x18642188613143a 0x163419985fd05a6)) (q (w 0x19943e487a30662 0x204c47782070b7a 0x1f24332892505a6 0xb8412543318f46) (w 0x1e64198433384e6 0xfb420c42d385a6 0x14a42b985de8663 0x188a1f6c4170b36))) (q (q (w 0x14c16b458d8cca 0x128c02a461980a2 0x241c3944767894a 0x1cae39586468e53) (w 0x1bfa3bdc9d91199 0x52c4dc832b1282 0x19418b46ff84ea 0x4e447f43178632)) (q (w 0x23cc02a4319826a 0x120c24081f7021e 0x23be24d863d0f47 0x241e028804f0b29) (w 0x208a0cfc19f04d1 0x2334323892585ce 0x276629889b69283 0x164a4ffc19904c1))))) (q (q (q (q (w 0x1a6a2c8c59100a6 0x164e15982ab021e 0x18a234dc3d106b5 0x275c3934a038a8a) (w 0x275e2fa880c8e4f 0x53a50dc5410c49 0x2812094c1290216 0x76c1554a05847e)) (q (w 0x28ae2d48644943b 0x28b601e846901b9 0xeea517c7590bc1 0xb3431d4a3186e2) (w 0x25964b282aa9467 0x10e233cc6790001 0x284138824f137e 0x1d043a1871a946b))) (q (q (w 0x13438986948e83 0x28de25e86488d2b 0x17251cc1eb03bd 0x74c15546998d32) (w 0x16142c380549477 0x28f609982ac8b0b 0x1cca085c10b0685 0x1d2c36547338ea2)) (q (w 0x1cd63a187348d97 0x238a3a1c34f0a35 0x17042b2474b84e2 0x180251fc3d309e6) (w 0x17fa520c5fb07fa 0x191a521c40907f6 0x14c16e4a458eb2 0x52c13d832a948f)))) (q (q (q (w 0x27fe11b89fe9493 0x289216dc02505b5 0x1dc0944a2587c6 0x5d601181748253) (w 0xdba0bbc02302ed 0x941b4436f804a 0xdb6012836c86d3 0x69a0d2c0330349)) (q (w 0x1dc0a841a78066 0x8e011817882a3 0x3120bcc0790461 0xcc0d140c58062) (w 0x30601880c08347 0x2fa061c0310185 0xc405e40bf8062 0x8c601a88f6817b))) (q (q (w 0x1020a7c077029d 0x1dc0aa4041805e 0xfe017803e82ab 0x8d203bc07702a5) (w 0x1e4119415380f2 0x8b603c822c8467 0x25a03cc079045d 0x1ec20d40218042)) (q (w 0x8be03d8418812f 0x10a11ac07b0839 0x941b5402f805e 0xdae01a83988087) (w 0xe5a1ccc0350735 0xd41ce4397806a 0xe7601889928737 0x258a012c0251319)))))) (q (q (q (q (q (w 0x1ec1984419806a 0xcc63358a3280f7 0xe0a01dc0170075 0xb41c24383805a) (w 0x636015818c870b 0x2a20c7c02b031d 0x1bc0a640298052 0x53627985b08153)) (q (w 0x28b220dc03511f9 0x8e40cf441d8516 0x16c604589ce833f 0x23ea464c02b1191) (w 0x19f400048f789f6 0x633f80008cfb 0x13233fc6930099 0x1a5c02646918d22))) (q (q (w 0x1a4e34f805c809b 0x49a02ec6a100b9 0x1ad409346978d6e 0x49e35c81268d3f) (w 0x1c42350c71f0e0d 0x1bbc35746b58e3e 0x1ade37786de8d5f 0x1c2a093c6ef024d)) (q (w 0x1d4436c46b98eb6 0x1b7e3a8870c8db3 0x1a2a377c74f0df5 0x1d2433e468b8e92) (w 0x19fe39c867e8cfb 0x172349c7390d25 0x1b84000405d8e26 0x136370804c8003)))) (q (q (q (w 0x52018c0310029 0xcc00a406380c6 0xd601a80148067 0x5202fc05f0029) (w 0x1e7400a406180c2 0x1bee3ca80148dc3 0x52383c7a90029 0x1e4c00a470b8f56)) (q (w 0x1c463cc80148e1b 0x52389c7a10029 0x1edc00a471f8f5a 0x1d263d980148e73) (w 0x523a7c7b50029 0x1e7c00a47518f36 0x1e4e3d280148eb7 0x1aa00ac7af0029))) (q (q (w 0x2c03540098012 0x36006806a8017 0x9e03680270075 0xfa01dc01f0081) (w 0x7c017403f803e 0xbe3b986e0803f 0x1c1a020c76b0df5 0x1e1c385406b8f06)) (q (w 0x1bee3b4870c8dc3 0x1c4a383c76f0e21 0x1e2438f470b8ef2 0x1c463c887388e1b) (w 0x1d3a389c78d0e91 0x1dc43a8471f8f1e 0x1d263bb875a8e73 0x523a7c77f0f25))))) (q (q (q (q (w 0x148c4af40158f16 0x13b43a085e88ea3 0x1da64a183288eb7 0xb8413981850496) (w 0x52c13f832e8ed7 0x15940f5856c8edf 0xb8413983288ee3 0x1dde29c86288ee7)) (q (w 0x1dc402a477988ca 0x1f7a3bfc47b093a 0x1fea3c3c82d050a 0xa1440247898a46) (w 0x1dc42cb478b8fa2 0xcc28f478d8aca 0x14407e478f806a 0xd441b2878c8f23))) (q (q (w 0x1e4e05c82628f1b 0x1dfe3e484990efd 0x1e56215811b084d 0x1e663ca84a9084d) (w 0x4c0b383d70ad9 0x15cc2bd889a8f37 0x7e03a801e8ae7 0xeda03ac4f50a2d)) (q (w 0x26fc127479d86ce 0x1e8609b80be8f3f 0x13823d2c4f90c09 0x13623d4c06300be) (w 0x138226cc4dd00ce 0x10242ea84dd80ca 0x175428784468f57 0x102426f8065026e)))) (q (q (q (w 0xe41d247ad89b2 0xbd432447af882e 0x1ed603284de8f67 0x15cc45785791139) (w 0x20e44b988208ae7 0x1ede09980fc8af3 0x23ee32487b31249 0x23f617382f51045)) (q (w 0x26e22bcc8fb0af1 0x4dc061492588a6 0xd401884468187 0x15b43b881dc92bf) (w 0x2636034840112c7 0x53a4c9c19d0a3d 0x4cc07f49cf825a 0x28ce0508438945b))) (q (q (w 0x104620a84110d1d 0x216a2c9c1db0b25 0xeea525c7ef0a62 0x321fdc3fb080a) (w 0x111a526c4d509ae 0x15a2527c42b069e 0x12bc44b41cd839a 0x12e443f488d911a)) (q (w 0x223644688978966 0x203a359c6b31189 0x1bc2528c811095e 0xfdc1c186f18002) (w 0x19fc35f4383805a 0x1a8c014467f8152 0x48407280e90152 0x1a8e11c81a48053)))))))) (q (q (q (q (q (q (q (w 0x18e431e82d50b11 0x1fc08180ea94a7 0x1cc44fb4a558242 0xa2431349f78d72) (w 0x296636b824a94af 0x223a3b5c2270ed5 0x18ea52dc881095e 0x129425185891246)) (q (w 0x14e43114a5394a6 0x295e2338a5694bb 0x189a52fc0e911a9 0x298e2338a61850a) (w 0x98a532c5370c49 0x8742f34a678c06 0x29a62038396843b 0xca2535c2f50499))) (q (q (w 0x1d92536c22704f2 0x25645248a6f8d0e 0x29ce08e84a694e3 0x1b6c38789310521) (w 0x29d638e84e88db7 0x29de457841710d1 0x1dba53cc1850745 0x2cc1314a7b844e)) (q (w 0x29fe113832894fb 0x123c540c41309d1 0x60c0bf88c69507 0x2a1e0598444950b) (w 0x116c3114a8988ba 0x105c2ce85de9517 0xe161a58384951b 0x2a3e256809911fd)))) (q (q (q (w 0x2a4620b845709d1 0x2332540c4951501 0x118c31348cd8b42 0x1ade35b87649527) (w 0xda402a83510e99 0x10a4216846507e2 0x1d360fb849b143e 0x121c54ac0830f6d)) (q (w 0x1d3408c805511e6 0x18e40fb8a1f11de 0x28923a6c49b0c7a 0x162431d48ef8802) (w 0x18f43d18638943f 0x121c54a842c8f47 0xb5449188f307e2 0x15f420a85de952b))) (q (q (w 0x2a6601c83a6952f 0x2a6e00680090065 0x2a7627d81d10acd 0x2204549c2891525) (w 0x12844c24a9f8fbe 0x2a861738854930b 0x2a8e44e859d1135 0x6ba552c5a110ad)) (q (w 0x111a038c06d00e2 0x2982230c461071a 0xb8441b4a6188c6 0x16244c14aa790c2) (w 0x2644934983930a 0x1b3c3ae824d0c92 0x5860b081dc8d9f 0x20621d0c3710741))))) (q (q (q (q (w 0x2052493c8170b3a 0x1e8a4c2c8190b42 0x126c31c863d152a 0x2aa603f8434952b) (w 0x14620b6c16d11a9 0x119c3ed48d58c06 0x2c0204aab88b6 0x3400587068083)) (q (w 0xcaa3dfc7bf0012 0x2abe15e8aad8296 0xe921f0c3e1045d 0x872207c40f06ee) (w 0x5cc3e3421d8b4e 0xe941c283a682e7 0x1b6437243858072 0x10b2559c2931563))) (q (q (w 0x20c0104ab5821a 0x66c1304ab7821a 0x2ae60d0851e8337 0xf7e27783df09d5) (w 0x1a4e05486930d7d 0x121a35fc133090d 0x3942394abb956e 0x2afe27d8604957b)) (q (w 0x4242774ac18472 0x4262278417138e 0x2922561c40509bd 0x2b1e1738ac5856e) (w 0x181255ec4931579 0x1afc2404ac98476 0xfac55b84828d7f 0xd3c1d483689597)))) (q (q (q (w 0x2a0c0a1868e959b 0xb9c3244acf89de 0x2b4e2b8885495a3 0xb9c536c2b714d9) (w 0x1ae635c871495ab 0x232a56bc0990d75 0x118c4ea48cb88be 0x11a43bb49d58166)) (q (w 0x104603984108eef 0x10a256cc3e3090d 0x11742144adb8936 0xdce1b9843288bb) (w 0x1a4256ec6870e41 0xb9c556468b8d16 0x2ab655b842c8d23 0xd4456fc3e306d1))) (q (q (w 0x5fe0bf850695c3 0x2b8e13f814b0659 0x66a572c2230bd1 0x115c1c2419b8472) (w 0x2b9e29b8628870b 0x1922574c2b714fd 0x2ba61738ae914de 0x191a038c17300e1)) (q (w 0x1a920b9c2f70b4e 0x9e457442f79382 0x2bae0fb82d695d3 0x27a2576c1ef00f1) (w 0x824f4c5a506ee 0x13044404aef8102 0x111c202841895e3 0x2c006803095e7)))))) (q (q (q (q (q (w 0x258e301896295eb 0x2bde0cc82830375 0xaaa57cc12f0179 0xaf43b54afb8616) (w 0xab40f482b295fb 0x2c0607a848695ff 0xb3c16883f100a9 0x1d3424d863d0c72)) (q (w 0x1541f886389607 0x2c1616782d10ece 0x231e1bf8381118d 0x121a096c12d02a1) (w 0x199c32d4b078802 0x18543834b0985fe 0x25744ed89c89617 0x274e1bd89d29393))) (q (q (w 0x1dca586c6110e3d 0x89c0d54b0f844e 0x2c4e14586269623 0x4cc1574b1588c6) (w 0x7642b34b178272 0x181e303871e9633 0x27a258dc60b0e0d 0x181c38944c7898e)) (q (w 0x27a614e81dc8c0f 0x41e19681070651 0x1c1a58ec0a70869 0x1b5c1274b0d961a) (w 0x2c8624d842c963f 0x28d2591c1a30a3d 0x18a251ac18506f6 0xb843464b258a76)))) (q (q (q (w 0x5bc0b6468d84da 0xbac053824c82db 0x77c158416f84da 0x76418682b285d7) (w 0x2ca610a831c964f 0x9a285c50b0c09 0x76415940278d16 0x2cae32f82dc8d17)) (q (w 0x2cb611384170bcd 0xca24a5c6651295 0x692100c20103fa 0x280421b4b2f8422) (w 0x1714268865c886f 0x120420485649663 0x2bde29d8af69667 0x10d259ac66b0c49))) (q (q (w 0x198432d4b37895e 0x2ce626086488cc3 0x9a259dc4c10869 0x2c6c3894b3d8176) (w 0x1458587828e27 0x6aa001c003000e 0x1122002c22102e2 0x12bc219400786d6)) (q (w 0x6ae09780be82e3 0x2c623c1c5bf0cb1 0x322585c4f30b86 0x12e427440c98142) (w 0x2c6e279851e9633 0xd120a7c117029d 0x108c1db4b3f8226 0xede08d84a7084a))))) (q (q (q (q (w 0x108e383861500d5 0x257a383c10f01f9 0x7bc0bc4b4188b6 0x27a60f489e89687) (w 0x19125a0c0031681 0xfc41b44b458982 0x2d2608c8020968f 0x4441574b4b885a)) (q (w 0xc46d4b4d823a 0x1626001858891b7 0x237202ac00300a9 0xc49148dd8006) (w 0x19b6001866c9247 0x26524a4c0031291 0xc2c249958006 0x1d9e00187668b0b))) (q (q (w 0xd23c7c0030f1d 0xc4af40358006 0xce001803292bf 0xc2031c00300c5) (w 0xc02f40318006 0x1dfe001877e80bf 0x1823d4c0030f51 0xc2c940618006)) (q (w 0x2a560018a948b27 0x260a54dc0031535 0xc3d149838006 0x294e0018a528f47) (w 0x2bd250fc003143d 0xc5824af58006 0xe0018b02960b 0x220a112c2250d1d)))) (q (q (q (w 0x1dac4034b0391c2 0x205440288191012 0x2843f04b4f8fd6 0x2c0c125824d030a) (w 0x1d9e3e4876696a3 0x278c5a9c59b102d 0x2064407852906f6 0x125458c4b559016)) (q (w 0x9b41254415882a 0x3400486fa892b 0x120a37dc7b90016 0x6c28047b9960e) (w 0x4dc05e401d803a 0x1ce2280ca09121a 0x1f040058009001a 0x2c1e33389328f83))) (q (q (w 0x2c662e583030cb1 0xc1432d4b578cc6 0x25225adc4d716b3 0x2d7631e863905a2) (w 0x2d7e1f9811d00a9 0x27925b0c45b084d 0x1ad43b14b6388a6 0x8f411f873896cb)) (q (w 0x2da60ed856a96cf 0xb843b98ab10521 0x994597826296d7 0x2b7e4618ade965f) (w 0x18925b6c5710aa1 0x6325b7c5410506 0x3120c6c05d0d86 0x2dc606f80dd0102))))))) (q (q (q (q (q (q (w 0x2d1a5b9c0890c09 0x14a45b14b7586a6 0x2de630a87be96ef 0x121a5bdc35306d1) (w 0xd4c1b64b7d81f6 0x2e060bd81b896ff 0xe6a5c1c1e50651 0xc944d1439b86ae)) (q (w 0x2e16113832e864b 0x238a5c3c3d50901 0x9fc4b44b8985da 0x10d24b4c5350072) (w 0x99a264c09f0992 0x892351c2630d46 0x17542b34225843e 0x2e36260895c9717))) (q (q (w 0xdaa5c7c5830c71 0x12cc4b94b9186aa 0x6f40ad81769727 0x29144ec415b837e) (w 0x1b5c49d4a458b3a 0x149c0c285070e5e 0x15fc33b4b9584e6 0x2a6427f89a2972f)) (q (w 0x1b1437a89f1035e 0x105c27787190e36 0xe413f814b044e 0x4401041af8a66) (w 0x2e6652b802089ff 0x19625cdc5a50bcd 0x199c52b4b9d85fe 0x2c7e58f872e973f)))) (q (q (q (w 0x23fa5d0c1630345 0x2c3a5d1c3eb0102 0x14d45464ba5857a 0x2e9e0078020951b) (w 0x18f25d4c4b91365 0x28c42194bab859a 0x2a6e0058a9a9463 0x1e3a4a6c7c91299)) (q (w 0x1f24004800d0016 0x6ae04381aa975b 0x2c004800d0e91 0x3437047498f92) (w 0x1b863e4800b0012 0x27a257cc08715f1 0xffc5c849e982ce 0x58610581609723))) (q (q (w 0x2c6a57dc23715f5 0x13ec5b44b1b8b7e 0x264e27b899296d3 0x274a5d7c5a90c8d) (w 0x10244c649d38a52 0xe0e1a68382931b 0x2a02207c44f081d 0x180c3cd4a8188aa)) (q (w 0x1e361a9878c8f37 0x2dda349c06f0d25 0xac5424b778b36 0x231e01688c6950b) (w 0x173a37fc4510dfd 0x1522e6c5cd00d2 0x1e4a2e7c7c9021a 0x9d45c447938476))))) (q (q (q (q (w 0x2a6e3e48a9a9713 0x4d41184bb18426 0x34004871e9767 0x174238fc7c90016) (w 0x171c32c4bb5842a 0x2ee62e28656976f 0xc445db4bbb89aa 0x2efe09b8bb0977b)) (q (w 0x9825e0c11905b9 0x148c3ff4195832a 0x20525e1c5050a4e 0x2bd25a9c81916a6) (w 0x2aba57ac7c90012 0x195a557c27505c2 0x2ece3e4865b1766 0x3f25e2c08701f9))) (q (q (w 0x2f1e24484810222 0x202440382bd169d 0x2f2e30a88409793 0xf624cfc26d133d) (w 0x5142084bcd87ca 0x2ae055805e979f 0x1efa5e8c5bb0cad 0x204a5e9c3130622)) (q (w 0x183440e4bd58c12 0x110a5ecc81317af 0x4c42414bdb8716 0x4bc5e24bdd8272) (w 0x2f7e2e5865c978b 0x14625f0c0b904d1 0xd541eb4be38a76 0x280421c4be587fe)))) (q (q (q (w 0x10e61bd845313a6 0x2f9e0c2852d0a11 0x1a8422784b912b9 0x19ac5ec4be98e5a) (w 0x260a5f5c2870c4e 0x7724c1c7c90cd6 0x15942b484fb041a 0x24006802e97db)) (q (w 0x772017c7c90016 0x2fbe2b58565041e 0x141a5f8c499090d 0x113c4ae4bf39386) (w 0x21f6309887c97eb 0x2f251ec1391479 0x4445e24bf78102 0x100c244891b0902))) (q (q (w 0x1f2400680409237 0x1f242c485668083 0x1684294872a978b 0x2fe6176824c8e57) (w 0x2fee45c82ed10b5 0x2ff632c8bb104d1 0x5da5ffc4ad0cb5 0x45c2144c0183e6)) (q (w 0x3016257895c9807 0x1f2424e849900a9 0x2c01a851c980f 0x1f2454d8009001a) (w 0x236e3e488da9813 0x1522c4c7c90b11 0x1f2411840558f92 0xee3e4803a8463)))))) (q (q (q (q (q (w 0x106a01fc7c9007d 0x1f2446e441b8f92 0x248e3e4892291bb 0x2522336c7c90cd9) (w 0x1f244ca49498f92 0x28863e48a20932b 0x29322c2c7c90b09 0x1f240064a4d8f92)) (q (w 0x263e48008801b 0x164a005c7c90015 0x1f2454a45938f92 0x1d363e4874c952b) (w 0x294a3d1c7c90f45 0x1f2450f4a538f92 0x2c163e48b04943f 0x2d72001c7c90005))) (q (q (w 0x1f245af4b5d8f92 0x183430888128f93 0xb3c0e782aa96bf 0x302e07f80550262) (w 0x24ea606cbd51035 0x2e0a49dc27302fa 0xbe413041e783ce 0x303e16787669707)) (q (w 0x152608c3bf0d1d 0x30561688c13859e 0xb2e16582c900a9 0x2a60bc5cb0cb1) (w 0x183444041d783ae 0x1464534851a9833 0x203c30a888094d3 0x306660c888a9837)))) (q (q (q (w 0x221260ec22715c5 0x19ac5294c1f8ae2 0x16a434183a29843 0x1a0e5f986448747) (w 0x16325f9c31117bd 0x18a2611c4650a7e 0x30962a284650506 0x110a51dc2cf1475)) (q (w 0xa0c01f4c2788b6 0xf3402a4c29850a 0x30ae241848101ea 0x2d8408c83f100a9) (w 0x17cc0fc4c2d87d6 0x16440fc4c2f8bee 0x3fc1e98c2f0466 0x30be034806700aa))) (q (q (w 0xd0c115811700a9 0x77a115c2870682 0x80c11e80790b06 0x1540888b4d055a) (w 0xaba101c3f303e2 0xa2402a81eb0252 0x80c1a28341022e 0x6e2094c3f30cd6)) (q (w 0x13b2101c16302ba 0x172c57a44ed92a2 0xc4413045838b92 0x14f428e49518342) (w 0x30c65a3842c8a7b 0x30ce27b84f50061 0x6f40dd81ed02f1 0x24005874e837b))))) (q (q (q (q (w 0x2401a4c35801a 0x112261bc393072a 0x145626b80bb0a2a 0x17fc2fc81f10459) (w 0x170c2e08af48bf3 0x4e410a800a8b83 0x3438845c38812 0x4e420482150012)) (q (w 0x30e617c82ac8e23 0x228a61dc3930a3d 0x170c3884c3d8c12 0x1c461898b3c8b87) (w 0x160c6198c3b0061 0x2cf6388826917c2 0xd22c1c0bb0b05 0x1e540104c3b8726))) (q (q (w 0xc4c0064c3f8856 0x11645ed4c418622 0x2f6e1a9842688b3 0x17a621c60d1131) (w 0x6845f04c458472 0x264a5f0c23b0012 0x6841348b3d0882 0x8e461d851e967b)) (q (w 0x2f840d08b3d0c06 0x77a59ec4d709aa 0x8dc1598a3d03d2 0x8e42114be18266) (w 0xe3429e4c478476 0x297e0728a5e8a7b 0x9a5e7cbcf0659 0x1972013c1490296)))) (q (q (q (w 0x28942434c498b7e 0x18244504c4b8f72 0x313e306806a989b 0x314e0068c518e3e) (w 0x315644f860d1175 0x3154305c60b17a9 0x22ee62688ba97ab 0x195a626c5f51819)) (q (w 0x19cc26884810806 0x315627b86048ce7 0x315e242829b0c7d 0x315c1e38c150c7d) (w 0x1834307887498af 0x183c43e88a08c1f 0x195c2a28c2e90fb 0xf1c201815f16f6))) (q (q (w 0xa6c07a84810c0a 0x8f400787b9054e 0x134462b867305fe 0x183e30788ba82bf) (w 0xa6c339c63f17a9 0x18fc43e48bb8f72 0x207a617c4870536 0x226262bc8a30c2a)) (q (w 0x30ba62cc89b0746 0xe8c4574c2f85b6 0x274a62dc8b9114e 0x222c45988ab17d2) (w 0x29bc60e4c5d917e 0xbe45b8802098bf 0x7e411983370672 0x221a19bc06900ce))))))))) (q (q (q (q (q (q (q (q (w 0x220a630c8b90972 0x12e44404c638972 0xcde4da833698cb 0xec41da85450852) (w 0xffc1b48055184e 0x4c0078481078e 0x1ee414d80f5054e 0xf1e11e88bb185e)) (q (w 0x21924dac60d1139 0x319e440889913a6 0x2d7c4378c5d116d 0x10a419b805498bb) (w 0xec41da854506ce 0x132c2008b6918ba 0xa9c0af800f078e 0x1ee414d863f01ea))) (q (q (w 0x8f445d8c2f18aa 0xcde61e88bc82bf 0x22fa1e3cb5f1445 0x26a443248bf96be) (w 0x30f644d88811132 0x222c45989a91155 0x1d7c4e08b5f10de 0xb7c29088bf0c92)) (q (w 0xa6c31f85370a7e 0x132c2568b690f72 0xda41f188cf0902 0x57c00988bb0a7e) (w 0x22ee268848482bf 0x183c31f83350c71 0x14407e88bb0636 0xb6c007801306da)))) (q (q (q (w 0x183e0af806900ce 0x183c487866b10f9 0x3f445d831f0636 0xb6c02180510762) (w 0x19c009800f06da 0x110a307c15f00d2 0x1f8245dc3b10752 0x210c42b8815158a)) (q (w 0x147c0b186049353 0x205c4e9880a98bb 0xfb2634c815101e 0x185444e43ed8e4e) (w 0x31b61d8842898d7 0xda402880fd0f71 0x19c0af8013001e 0x202c5f48c6898df))) (q (q (w 0x2054407881f1032 0x31ce08680fc98e3 0x19c00787b90852 0x57c3078c6f0762) (w 0xc4c188800a82bf 0x4e409884848c1f 0x3c07e848698df 0xdb416d8c6f00a2)) (q (w 0x8342b34c758026 0x16846314c77842a 0x318e324864718c2 0x21dc3f9859d1729) (w 0x209c427887510f6 0x270c53c47f390f2 0x226444d882d175e 0x15c445b48278ff2))))) (q (q (q (q (w 0x30bc63a4a799166 0xc34187800a98eb 0x31ee0ea816a98f3 0x31cc0288c6d06d1) (w 0x4c0078c4b01fa 0x31da63ac06518ea 0x31d663a8c7d89f6 0x15ce2b98a791141)) (q (w 0xe5a53cc22710a9 0x28421c443d887a 0x1f9451a888698ff 0x229c3ff886b1066) (w 0x1f9c63f8834946b 0x22cc455888b116e 0x31d40054c8190de 0xf1a63ac15f17ba))) (q (q (w 0x312c14d8c838c7e 0x2f740058c7d18ea 0xd3c021415f82be 0x443c84c758752) (w 0x31ca63ec04306de 0x194c31c4c738106 0x16c4383863e990b 0x19463e8c4d0a72)) (q (w 0x31f616d848710fa 0x34004879106d9 0x1e4464284848f23 0x321616d8c6f119e) (w 0xc6c626866b0c71 0x31bc63e887d190a 0x61446c4c7d85b6 0x2c8e29d8b22990b)))) (q (q (q (w 0x3ec643c95f0f51 0x5d40fc4c89890e 0x31f66178c7c9917 0x22644408c7f0fbd) (w 0x1834432882d1136 0x314263fcc81136a 0xe5a640c00d0012 0x31cc2144c8d869e)) (q (w 0x34004895e991f 0x323c2424c918996 0x4430c8368890b 0xcd456d80fd0762) (w 0x312c31c8c73021e 0x31f45ee83c70c7e 0x28941a88062991f 0xd4c5a087a89927))) (q (q (w 0x32561858bd50c0a 0x325e18688cf18a5 0x18464cc3530c09 0x2f7464a8c97063a) (w 0x120414d863f054a 0x57c62580fb1926 0x314a63ecc7d191e 0x32643d44c538996)) (q (w 0x31f417d82ff18a6 0xa9431f8c930902 0x323c62580fb0536 0xc52629c15f17ba) (w 0xadc1494c7d80d2 0xdec4e189a6991f 0x21b444488a9175e 0x152436c8bd1162)))))) (q (q (q (q (q (w 0x222604982d903f2 0x22f64148b030fe9 0x2c0e42185a1108d 0x2df2493c927103d) (w 0x120264ac0090802 0x2eba64bc8e51926 0x7345f64baf9386 0x1e442434c99842a)) (q (w 0x14c5f6479185b6 0x26342048b7f1937 0x31bc64c87910902 0x15145ea479185b6) (w 0x194c31c888902ea 0x31be103820d0606 0x227e44f86151035 0x31bc2704c9d8c16))) (q (q (w 0x31cc04084831202 0x1841d883a90852 0x32644618adf079a 0x1e445ee8069042a) (w 0x31b2637c15f18a6 0x12042418ae118e6 0x2b7c64d8368993f 0x2f744688c8095bf)) (q (w 0x2346637815f18a6 0x1440278b7b17dd 0x2fbe570848701fa 0xec41b18c910f51) (w 0x1e445ee88d117de 0x1ea6637815f18a6 0x10246398c6d15bd 0x1ea400880090f72)))) (q (q (q (w 0x314c3c88bdd193e 0xc6a3d4cc6f02be 0x18e464f83350ca6 0x2f7463787a90c7e) (w 0xcd6629815f0f22 0x182303c0090c0d 0x121a3c8c2151186 0xcd23d4c569054e)) (q (w 0x183438f48d1985e 0x1ac031829b0c7e 0x2e1c472848300c2 0x2f7419a8c5302be) (w 0x2fbe16783c695bf 0xec4214809300aa 0x3ec1e68ae10562 0x31dc3c887a90c06))) (q (q (w 0x314c0af8215041a 0x31423c8c8d1066a 0x195426888c30c72 0x3254629815f0ca6) (w 0x2f7419a8adf0f22 0x1a945a08c34985f 0x1b84327875f1382 0x15ac385860709e6)) (q (w 0x10242e182a7001a 0x2b843d484870b32 0x2f7464a84ad05be 0x170c1b18b0c8b87) (w 0x3254629815f0a42 0x2f7419a8adf0f22 0x1520afcc2f11a2 0xb3c168829b15b2))))) (q (q (q (q (w 0x57e19a815f0c7e 0xcd6088813101f9 0x442688c4113f5 0x19ac54945c38026) (w 0x96c1ce83170c0f 0xc7a12dc4470c0a 0x1384034831b1222 0x4e42e18c4d04b6)) (q (w 0xec419a887d0912 0x945bf836f0022 0x57c1f782db18ea 0x4c4512848884b7) (w 0xcd424442db80ce 0x22dc3b58800863f 0x212441a885f1156 0x1c7c0058c4e866b))) (q (q (w 0x2f521d8c00d0012 0x126c1e345c38936 0x96e0af825b0f23 0x1ea600880130481) (w 0x17a468c009189d 0xaf44044a93811a 0x18445e442bd8582 0x207415b83348583)) (q (w 0xb06160884910be 0x18219ac4090019 0x85432b4ad982d6 0x2d06634881895bf) (w 0xc7a5bfc37b0e55 0x203a18fc01107aa 0x206440a880b16fe 0x13ec5494b7f903e)))) (q (q (q (w 0x8f40ba4a938c06 0xb6e09c82da9793 0x15aa617c4cb15e9 0xa943024c4f83a6) (w 0x13440064c518912 0x4e419a4c53861a 0x31dc46182a70912 0xcd61a983510ad6)) (q (w 0x170e0af85c31899 0xbae183823705d5 0x31a6106820703f1 0xdb2636c53f06d1) (w 0x31be0af83ef0f22 0x30be6138c2f088d 0x21f2628cc5318a1 0x2f243024c7591ba))) (q (q (w 0xcc4167831d18d2 0x314463a887d1422 0x57c1f7836f0a8a 0xb6c1a983510b86) (w 0x1e4412d8c6f066a 0x16a4457415f82be 0x1674452425b914e 0x181212dc25b0b42)) (q (w 0x19c51242db8a1a 0x3f219ac481193e 0x126c012436f8012 0x211417388588b87) (w 0xda41f78480908b 0x2a84420487d95c2 0x2bd40cd895e9543 0x132c26784470f26))))))) (q (q (q (q (q (q (w 0x2f260d082688337 0x17a628c13318e5 0x327c2e78083153a 0x31442434c6f8906) (w 0x13ec0184c758902 0x320622386050172 0x324627d81d10ad5 0x326e223808112bd)) (q (w 0x328641c82ed1041 0xcd46258c510851 0x31461148340866b 0x1752622c23b1889) (w 0x327c6378ca380ca 0x31be24083d30852 0x327e42187b3105d 0x168441987b3108d))) (q (q (w 0x83c2b54c9f993e 0x2040184ca58aca 0x62c05288c6994f 0x231e53c87f88317) (w 0x20ba53cc119167d 0x42a59fc82512ba 0xb1c41c410b821e 0x179c0f285de9953)) (q (w 0x220c4dc87e083cb 0x121c2688a249957 0x2ec41334cad8906 0x2ec456c85d4995f) (w 0x2a9442d45d58ace 0x75e0eb85d4954b 0x10a22eac3d31665 0xbb441c4ad9812a)))) (q (q (q (w 0x210c17388569667 0x2a9e553884a9963 0xdaa659c0870061 0x11162228cb5880a) (w 0x99a2d4c5a91961 0x2112658ca9b15ea 0x21322d4c6490b52 0x1912422c83b05ce)) (q (w 0x1812552cad1154a 0x29bc4f64cb7988e 0xaf465488069973 0xcce0c28332857b) (w 0x20ba654c68714d9 0x28d265dc85705c2 0x21ac4438819089e 0x32f630a8814946b))) (q (q (w 0x15743024cbf9132 0x33065e588068abb 0x197c3a680250c71 0x31ca012c3c7193a) (w 0x31d46258a2500ce 0x21843b58836944b 0x212c45688b91006 0x33160d082609987)) (q (w 0x10a2663c5a11729 0x1a426e4cc998ea 0x311409b8b2e89bb 0x66c3d584e1153a) (w 0x1fe465488548337 0x2a9430a8765113a 0x330c5a78bcb11fa 0x100402a84ad0336))))) (q (q (q (q (w 0x14e463a811918de 0xda456d83350a8a 0xad430c8acd06da 0x186c30e86690cd6) (w 0xf1c2e186390c7e 0x960af8c9d004a 0x209a0cdcc7b0015 0xcd6416885505da)) (q (w 0x1ff21b6c1db0565 0x170e4578859170a 0x1eae42b82ed105d 0xcd2413cbfb1065) (w 0x205a3f9c7f30c26 0x1fcc62b4a9d8c2a 0x66c0ce800a8fe7 0x2fbc155419b89ee))) (q (q (w 0x8f4302419d839e 0x102428f4b8589ee 0x16745174bcb880a 0x2e143894a2f9366) (w 0x2fee0128c4b01f6 0x9461582cf0c7d 0x1c4c11f8604988b 0x31be5fd84f3004a)) (q (w 0x76c00580f90565 0x28fc5858c6f047a 0x28fe012815f17f6 0x2c2e41882ed10b1) (w 0x120c1f180f500a9 0x2df43894bfb8902 0x9464b88ef0e27 0x6760ce8bfa98df)))) (q (q (q (w 0xd9c6264c7b847a 0xf1c626c2cf00aa 0x2c0ea82ab1953 0x57c2a38c7b09a2) (w 0x3e4637823d147e 0x32b60128cad01ea 0x26ae65689ab078d 0x151a656c25b0c89)) (q (w 0x23bc24380f51952 0x57c51f8c6f18f6 0x151e1e3863f004a 0x31bc11e815f0339) (w 0x313431f419d804a 0x121c07a8a3f0a96 0xf1c012819d11de 0x6460c882168a97))) (q (q (w 0xbc4176818d0745 0x2174454886d05de 0x182c3d887cd1162 0x2c1fa84cb066e) (w 0xa842f885f70322 0x10c31f866d160a 0xf1c2a581a90a86 0x12b447784870d7e)) (q (w 0x940af8521033a 0x28fc4d58c6f02ae 0x31145ea418d8a8e 0x2c9c64a4191831a) (w 0x676269823f01f6 0x15aa19bc23d06d9 0x2e2a1b6c4870542 0xe8e11f829d00c2)))))) (q (q (q (q (q (w 0x2f522a1c23d1439 0x151e1b683e3182a 0x152e301847f140d 0xcda2a3c5470e26) (w 0x151c2fbcb6908fe 0x57c012818d0322 0x8fc586418d8ce6 0x2c320c8c47f055a)) (q (w 0x150c0c8847f96fa 0x15aa0c8c15f004a 0x239458645478552 0x57c2a1863f0322) (w 0xc1e34191804a 0x121c15085690be2 0x9429f8ae10086 0x18122a1c191031a))) (q (q (w 0x152c57085390746 0x942fb818d0802 0x942fb847f02be 0x67458643a382be) (w 0x17dc2a181910746 0x32220cec15f004a 0x15432f861b07c6 0x67416882cf0c72)) (q (w 0x634012815f0bee 0x66c0eb419d8322 0xf4c0128b0d09f6 0x19720cdc3e318da) (w 0x3e40f9819b0aba 0x120c6158c4511e2 0x6440ce88e50902 0x6460c6802502be)))) (q (q (q (w 0xe9a0cdc665130d 0x105c22789390de6 0x22b444188670f56 0x2fa461e419d914e) (w 0x185444088651146 0x31c45b88037033a 0xd7456d83671692 0x10c2a287f2806f)) (q (w 0xb3c02a8521006e 0x96c4f98644806f 0x10e45a8a77115e 0x209c42d826d0651) (w 0x21920cec8191066 0x28bc2f38571082e 0x1d944f88687033a 0x10c12d86450ec2))) (q (q (w 0x8640a9854518ae 0xdc265800b042e 0x31540b285cd04c2 0x19a4302812d190e) (w 0x18e432f861b0c3a 0xa841e38331059e 0x121c35f80f5053e 0x148425688ef16fa)) (q (w 0x6440c6802502be 0x2fea01bcc83056a 0x94641803717de 0x1754652800c804b) (w 0x25cc41840378d7e 0x26cc413404390b2 0x304a021c6490086 0x19120a9c63f06ca))))) (q (q (q (q (w 0x29e45cc415f8b52 0x64620485d2831b 0x1c1a0cec45b185d 0x121c35f8605053e) (w 0xd441a983c70c7e 0x271a012c0250022 0x305c00641d78e3a 0x147a10bc4d109a6)) (q (w 0xcfa10cc20f0416 0x204a14fc3450c3a 0xcfe2fa880d0c26 0x941e383458936) (w 0xe8e30a880e804b 0x22da23fc2cb055d 0x61462d44cb936a 0x150e3ff88a71066))) (q (q (w 0x28d22d4c1e90ad5 0x272c41445d598c2 0x2a9a2f8c7f51106 0x3e424445f591fa) (w 0x2bfc60345f7801a 0x3457a80068ce7 0x1c4e5c88448800f 0x12aa3d8c23716cd)) (q (w 0x1224603811d07ca 0x3ec4728aff055a 0x1f3616788dc8957 0x120a3f9c4d117a1) (w 0x8dc61c485d980e 0xb240f582aa90db 0x209c2d087aa8593 0x2ab2454c6490c8a)))) (q (q (q (w 0xc242ec85d180e 0x1cd43b040ad815a 0x49403f88c88e6b 0x177a03fcc8f133e) (w 0x1422092c8af14ee 0x152015c02d0056 0x16bc283402d83a6 0x3d401648b18306)) (q (w 0x102016c2ad0556 0x301c61540418012 0x12ae11f84aa9193 0x164e27d823d0b25) (w 0x1b43e2837b0749 0x2b44404406d80e6 0x180c1584073900e 0x1f1616781d3189e))) (q (q (w 0x11ee46e847b08fa 0x10b246ec0b3123d 0x2524510810f1896 0x126c4ca8b8f0c72) (w 0x72e0e582aa821f 0xac2478c20d0559 0xf842b448fd847a 0x76c0b543e18bfa)) (q (w 0x17f63b888c882d7 0x305248fc73316d9 0xf540304939879a 0x26ae1778410930f) (w 0x1d424dac0fb00c5 0x236c31e49c39386 0x12862c484a113e7 0x281e3af86d11711)))))))) (q (q (q (q (q (q (q (w 0xc250ecc750859 0x133432b4a21815e 0x13e41ea8036947f 0xc342c98060806f) (w 0x2da626983b096cf 0x19625c4c3130e3d 0x344d64b8b8622 0x441ec49ad86de)) (q (w 0x11f623e8672971f 0x19ce005800d00d5 0x1b63e5806d0f85 0x31ca2fec3d30bf9) (w 0x1f0e241842d0262 0x1f2e18784ab00bd 0xdec19988eb17cd 0x4ac09a80dc8667))) (q (q (w 0x196c10a8b889733 0x246e203891a9713 0x2f4603380650ba1 0x12225eac59b16d9) (w 0x19c00883cf01fa 0x2fee0338c7c81fb 0x21da609c9070c7d 0x1f8a5eac87517aa)) (q (w 0x238c3f14c2b8296 0x100c1ec4c2f910a 0x30e6398873a87b3 0x195c32d891b1769) (w 0x1e8e24d87a29237 0x311644c860d1155 0x278a626c0110179 0x31861bd8c5b889e)))) (q (q (q (w 0x942636c615100d 0x199c4be4251938a 0x19ce004867298df 0x31ce12d859b1169) (w 0x328a63dc3f30b2d 0x16844514c7d80ce 0x240354c89913a 0x1fe170807e80d7)) (q (w 0x1f4a3b4c7690929 0x22f264ac26f04fa 0x205a2f8c5f111d6 0x20644058b4107da) (w 0x22f62b88a4487db 0x1222522ca6f158d 0x20221ecc01107b2 0x328e40987eb13b2))) (q (q (w 0x32a64098571102d 0x2274661c6151031 0x21ce30b88729997 0x43401285891449) (w 0x186c2148483084e 0xf1c19f874d0936 0x14b43fc4ccd993a 0x33461458628999f)) (q (w 0x4c409a87130911 0x1f5a389c45f000e 0x2682669c26d04e2 0x33564a189a184ea) (w 0x256266bcbfb0cb9 0x189266ccac714de 0x9d43e84cdb8516 0x14ac2f84cd399a6))))) (q (q (q (q (w 0x17c644188870fea 0x1fc266ec6670c49 0x1ffa66fc86b0a56 0x14b666f852d0a52) (w 0x196c3f985bd0e25 0x171c3894cdf8cae 0x195c48d865b1776 0x3334333862319be)) (q (w 0x3b635880ec8e27 0x8ba439c873101d 0x18a2300c6011482 0xf9c2ca491b88c6) (w 0x2906655882e8b2b 0xb9c4f686b7191d 0x202c56387d88d6f 0xc4c4d64cab909a))) (q (q (w 0x61e0c38506935b 0x19dc46286750b46 0x7dc3e445a38cf6 0x10f6202843c8cf7) (w 0x334a3e4c49b084d 0xa3c2fa4cd38642 0x30162278c048beb 0x30b24d7c4f7135d)) (q (w 0x4e46294c2d83ee 0xc7e18f8b8698a7 0x2d9a639c50318e5 0x10945124b678b8e) (w 0x22c629388b0944b 0x4a220ac44d0829 0x1945f041298c6e 0x2f8627b8c5c8c6f)))) (q (q (q (w 0x9a59ec5cb1679 0x11544e44017802e 0x4066058100804f 0x1da222ac44f12e1) (w 0x140c1f6476984da 0x10e321804287db 0x15b463b83e717c9 0x253428f8bad041a)) (q (w 0x1e0c4ab865709ae 0x25c62df8a3f09e6 0x31ca4e4c67b1859 0x13e454945d78bae) (w 0x302e2958c849527 0x1f12292c5250d49 0x4a419847c58b16 0x18de09c86368253))) (q (q (w 0x5a59ec3111679 0x115c0d7401780de 0x406007810080df 0x336a0d7c64318c5) (w 0x21e2616c6690a82 0x15c44694c5d8b36 0x34005870a91a7 0x16f432c4c638012)) (q (w 0x31de1818c738cca 0x17ea5dbc303176d 0x1d2a03dc5ff00f6 0x14a435245fb937e) (w 0xa1c2a2862a8bff 0x276439389ca8c57 0xc446394c858a46 0x336e11d80be98e7)))))) (q (q (q (q (q (w 0x337e4dc89bf1341 0x208a670c7df105a 0x1f42671c7ef1816 0x339e3438ce5983a) (w 0x9d44d086a70191 0x8140d340c98296 0x164a0ddc1bf0376 0x192432282df0b32)) (q (w 0x9340c5843284eb 0x1b44381816f092a 0xa0c0d2418b84da 0x15b2353c26304d2) (w 0x2d9c27c8ce987aa 0x17da5b3c5c703b2 0x15146684ceb87aa 0x1d22676c46919a3))) (q (q (w 0x1f2a677c30d061e 0x1f2e03284d319d6 0x31e4187800d00d5 0xcdc3e5406b861a) (w 0x3ec59347cb81f2 0x19cc593cb67047e 0x18ea035c06b0f96 0x26c23e6c6390f9a)) (q (w 0xc8c2f34b67846e 0x5142774cf18c9a 0x1c6467884ee99e7 0x13aa678c75f0e7e) (w 0x27e41974147828e 0xbc44d54cf58bc2 0xcbc19682c3058a 0x9ec0a584ef0bba)))) (q (q (q (w 0x134c187865a8bbb 0x1ebe1bd87ae9357 0x179a67bc37f0a09 0x8dc1304cf9844a) (w 0x33e620b8cf899f7 0x1d2267ecaff03bd 0x33fe5938b310f96 0x2862680cadd09e1)) (q (w 0x3457a87c10f62 0x1f2c37047b19536 0x26da3e5cb271662 0x89c51747278e4e) (w 0x125e24b86889433 0xcd2681c25b0c99 0x227445187f90a56 0x30ac2e14d059132))) (q (q (w 0x8ac09445c390b2 0xb345d5849f0457 0x277224fc2ff0cce 0x2c0223dc03708f6) (w 0xf5423d85890c62 0x11ee11e823f12be 0x1f324eec94d04c9 0x7cc01144a18942)) (q (w 0x341e4f886d28f9b 0x1eac6818a2b1615 0x253c5154d039a06 0x15c4419494f89de) (w 0x932515c82d1062 0x32a440c4d0984da 0x343630a88049a17 0x343e13682730fd5))))) (q (q (q (q (w 0x34464528b950ff9 0x1fec4ecc57113b1 0x1ca44d34d13914e 0x269a68ac8991136) (w 0xc1c0ca49a7975e 0x1bc3fe4195846e 0x2ebe45788690fc6 0x2f0c42b8d131149)) (q (w 0x1d7c3b089c113e2 0x34525e1c25b1a06 0x20b443282ed0a52 0x96c44c8855113a) (w 0x52c20b894e9a27 0x227444d87df10ca 0x29dc277494f90aa 0x2f342414d159856))) (q (q (w 0x14d44334bcd8912 0x345e29688a70ff6 0x6f2501c2831405 0x345442c4a9b9536) (w 0x3466145891a9a2b 0x23ee47d8ca10c99 0x23ea348c6910fa1 0x29ac59948fb993e)) (q (w 0xfa404b4b33849a 0x1f7a1dcc3bb0772 0x8f455f43bb8c1a 0x23c647882b0957f) (w 0x29f264fc5411a31 0x2776059828513ba 0x4a633581291755 0x286e143866f1435)))) (q (q (q (w 0x1e043d387c70d1d 0x1940338cea8f8f 0x34762a486229a37 0x5da628c28718a1) (w 0x2de433941f583ea 0x333e667889896f3 0x219268fca9d1135 0x25824bfc97f199e)) (q (w 0x14ac4db4961847e 0xeee1dd87e6999f 0x1da20cac2830329 0x541638227030a) (w 0x24370871f0082 0x31e467787b1001a 0xc3c18682df0f7e 0x542bd8c84858f))) (q (q (w 0x24370871f0082 0x33bc3d8800d0ce6 0x1da6187830d18f2 0x348628c84070a35) (w 0x2ec628d8bb10a2d 0x174a4ffc28313fd 0x348e28d85170426 0x24ca692c66b1755)) (q (w 0x1cd432349338cd6 0x8c428c47358aa2 0x200a693cbb1129a 0xac2694c86114fe) (w 0x15c43ff41cf839e 0x291e0288a469a57 0x159a696caa31145 0x1f7a2c3c1d30b0e))))))) (q (q (q (q (q (q (w 0x204c440882d0e96 0x82c10785189a5f 0x82410285189a63 0x33f667e82b2840b) (w 0x34ce20284090a2d 0x19402f823f19f9 0x23ce4798b7c9a6b 0x342269bc31d19f9)) (q (w 0xe4428b4d398da2 0xc345ef43918b92 0xe5c2e5899297bf 0x1f9a4c9c0130016) (w 0x217c400886f00de 0x2ebe5d788589a77 0x3f269ec5b91811 0x3f624484810222))) (q (q (w 0x2d6633384d316b1 0x34fe006800b09f9 0x2f9a69ec5371a79 0x61413b80a1163e) (w 0xa043514b1f86f6 0x2c7c39c46a38602 0x1d3c69e86e10d46 0x318c37d8035033a)) (q (w 0x10457a800d0012 0x308c63b8a1b0016 0x2d645cf86670fe6 0x1cbc16f8a58806b) (w 0x302c32c818504ee 0x17443e080150e1a 0x10400686fb0dc2 0xd8c2328c3e833b)))) (q (q (q (w 0x127c63f46a3973e 0x12b426686a30482 0x67418180610cb6 0xd45ac8b9f0cce) (w 0x4544e7419d8c0a 0x3144114865b068e 0x45614386670606 0x195c05084ad0871)) (q (w 0x30d463180150e1a 0x1bec37085d10f82 0x116c2328115001a 0x199c0ce8287141a) (w 0x67601a8b59173e 0x133432c87a1195d 0x199c63783010502 0x14ac3d7422996b2))) (q (q (w 0x2edc5bc46a388a2 0x2e7c3338229033a 0x2c245e3419d96b2 0x6742688063079e) (w 0x134449a406396b2 0x279a0cecbb70012 0xf3e216842b029e 0xf3c39cc5910049)) (q (w 0x188c2328c7e879f 0x196410487a1879e 0x2f3418184ad099a 0x4401a8b9f0012) (w 0x8fc3a680851592 0x18c302808b033a 0xf623d7c66716b2 0x13443dc86570932))))) (q (q (q (q (w 0x18c045819d0f5e 0x18e3028b590cce 0x2edc00584d11771 0x1e8453c8020833b) (w 0x196425684cd0412 0xd45cf83030cb6 0x8f43a68239001e 0x2d64031819d0c0a)) (q (w 0x100c5e3419d8cce 0x2c26887a18cae 0x18c007823d033a 0x18e5ac86670c0a) (w 0x294c27d84f91619 0x2a520cec0630cce 0xf3a24fc667093e 0x31fc23283b9031a))) (q (q (w 0x12b426682090736 0x45432d8659007e 0x199c1148d3f0606 0x127c01a8b59173e) (w 0x1e8208ac19d00c6 0x199c08a84d11612 0x2edc4de411596b2 0x18c5ac86670012)) (q (w 0x18441f64063822a 0x2c7c3f341159886 0x22ac400886f106a 0xa1c23285f1022a) (w 0x171466e862304d6 0x1c4c66682df0b32 0x2c244be865b0cae 0x2e7c333806309a2)))) (q (q (q (w 0xec201ac49f006a 0xd458c849f16b2 0x13444aa40638cce 0x199c01a8063022b) (w 0x18942328548806b 0x188a031c28d0c4e 0x31fc0c6c4650a8a 0x1d344de8ac900c6)) (q (w 0x1334256803512c2 0x12b463f419d8cb6 0x18f40018b4a8453 0x133411443cf8936) (w 0x6741e783c68453 0x1f220cec215041e 0x119c1e382158006 0x1514146419d833a))) (q (q (w 0x8a423286230c4e 0xc34188874d006a 0x119c58982c08453 0xc34188874d0452) (w 0xd40ce86570cb2 0x8a65ba8024833b 0x18ba1f6c10f078d 0xfb40ce42bd857a)) (q (w 0x1c7c3088bd2833b 0x127e01a874d062a 0x119431185450ed1 0xf3c05084390e16) (w 0x542cd80350df6 0x1b8400680090016 0x85416344398f62 0x127c21c84671626)))))) (q (q (q (q (q (w 0x240058c350e1a 0x28fc25684d3001a 0xfb42e886570cb2 0x2c4a0cec035033a) (w 0x1e8c1e3443988ce 0x15b20cec19d09a2 0x15a424fcae116ea 0x119c146462f95c2)) (q (w 0xfb43a682c08e17 0x17143b442c1806a 0x1344163470d8b32 0xb1c3868656858f) (w 0xb0425083ed006a 0x185403542c7833a 0x2c9c1638b310f7e 0x67416089ab0942))) (q (q (w 0xc4c26883b080d7 0x94c2ae8bc68583 0x33342e286250012 0x2ef418982c10cae) (w 0x196c5988b6884a7 0x1ac5de874d04a6 0x2cc43d84253833a 0x2ef412989ab0616)) (q (w 0x1ae0ce806b048e 0x13ba129c74d078d 0x105c51982c193b6 0x54228814b06f6) (w 0x2437d8c3518c6 0x314c67787b10dc2 0xb1e25684cd09a2 0x1d2c36988e90d49)))) (q (q (q (w 0x1efc3a780150a52 0x1bec631800d000e 0x17143d886e10012 0xb7c16386570b32) (w 0x10e40c683ed006a 0x2afc59389ab00d6 0x1c642774007833a 0x54294841705ee)) (q (w 0x340a58457186a 0x166400486fb18c6 0x33fc3e584ad099a 0x1c32d86591662) (w 0x26ac2508b27157e 0x6341f6819d006a 0x1e129806b0872 0x221c4238cd5155d))) (q (q (w 0x10aa035c7e51066 0x197c1e3419d8122 0x1e92003c007058f 0xfb600880130482) (w 0x1f7a250c5291331 0x1a963e8855d8c2a 0x1b86405861510c9 0x44e0a881131805)) (q (w 0x17f424484f91369 0xf4e26885c507a6 0x32244c34f10f9 0x1f3a006c4d109a6) (w 0xc4432e45fd84f2 0x1fd44e387f08e1b 0x1c7e1638a628e27 0x98c4a881ab19f9))))) (q (q (q (q (w 0xc2c508823709ee 0x20428682648e9f 0x10ac61f823b1592 0x2e22286c0070c52) (w 0x3104307831311a2 0x45432d874d0cae 0x6f2307c0070c36 0x185446341998332)) (q (w 0x1da62f08ca3037b 0x31523d0c1e11915 0x1e8442e47af8472 0x16440cc823305b2) (w 0x183c312865f0cca 0x1c3d7803517e6 0x183e1888c168333 0x2400ac06f0029))) (q (q (w 0x1d240208c630ce6 0x186c307800d0df6 0x1344256853b0a6e 0x235466247a189a6) (w 0x194c3288cb10342 0x134426987a10c4a 0x1ebc01a850d0332 0x1c38f874f0076)) (q (w 0x18a456d87388333 0x194c533450d95ce 0x1e8464686251762 0x120435f88cf0356) (w 0x289428684211896 0x1ebc01a819915c2 0x666003871f0e9e 0x109c61f847d0955)))) (q (q (q (w 0x183c3d844ab8f92 0x12ac30f81151356 0x91c003830b046e 0x164444444ab850a) (w 0x1a447a81e10466 0x4401a8bcd07b2 0x241888bc883c3 0x2040f084d109a6)) (q (w 0x30fc24c8ab70476 0x5d43e484270856 0x26b20f0c0070f5e 0x217432d8053009e) (w 0xf66003860f022a 0x318c3398d3d0029 0x2437d87490082 0xf6425684d3001a))) (q (q (w 0x78430f81150c1e 0x1c3d780350956 0x1ec20f0c283050a 0x13442698b7d00c2) (w 0x13d45bd887d0932 0x1c3d782471422 0x187428d43d995c2 0x3104302865b04aa)) (q (w 0x122443e84f501fa 0x172c55c40fd95c2 0x9561b48b7b001a 0x33241b7861f0c1d) (w 0x954028849917e2 0x3f426884d3191a 0x1c0f08ae107b2 0x1e3450e40fd8332)))))))))) (q (q (q (q (q (q (w 0x2ef46398c070cbe 0x1e3c1ea89630ee2 0x16fc46f8ac91422 0x1c3d780fd09e6) (w 0x6663e483c681fb 0x26ac5bc41e188ce 0xb1c0038bdf022a 0x147427a843c84ab)) (q (w 0x2a6c0cb8be307b3 0x2c9431286650ca2 0x54631443d8a76 0x19cc37d87490082) (w 0x134c26884ad001a 0xc341638c16802b 0x1c5c28035002a 0x196457f8b2a8083))) (q (q (w 0x23c42e5830d0126 0x8fc07d8009011a 0x134400380350082 0x10f407e80c309a6) (w 0x1c01d84d109a6 0x1060f08255006a 0x134c020819b1a79 0x106003825509a2)) (q (w 0x2282061c2c704a5 0x104061419b9a76 0x20945d2883a8083 0x1a1c38982271346) (w 0x1d543ab89f10e3a 0x2132061c2bd0ea6 0x30c3aa885103ae 0x216a061c19b057a)))) (q (q (q (w 0x2992035c8b700d6 0x13d41cb419b8cca 0x94e2e48cd683c3 0x20ea12acc3916d9) (w 0x122641287d9155e 0x14bc255c14b0fbd 0x122420b85df09e2 0x143629789a48913)) (q (w 0x1a1c2448855109a 0x1d543ab89f10e3a 0x177a15ec2bd0ea6 0x105c29789a11a0e) (w 0x21bc45088490fce 0x122642f88351116 0x18410b861b00e9 0x2df400a85cb061a))) (q (q (w 0x2e1457080350842 0x197c39c4015800e 0x52030c6270c52 0x325c467843d191a) (w 0x119c01d8035170a 0x66c03084210d7e 0x560208ae1000e 0xb1c312874d0e71)) (q (w 0x104003819b002a 0x1064958c08802b 0x180c23e8aad19f9 0x172c32a841b1762) (w 0x119c30f86210082 0x134c2688007170a 0xec2030c0150332 0x187c08a89ab0f46))))) (q (q (q (q (w 0x85e0038bdf002a 0x66220dc1490655 0x1222030c061042e 0xf646934199857a) (w 0x196426983150422 0xba10bc1150cae 0x30d43a486fb0192 0x1f0c32d402f8f82)) (q (w 0x10b4047802f09a6 0x16642e581990916 0x1d342b9806b042e 0x119c30f8621022a) (w 0x3f400380350896 0x30a017c061002a 0x1ae03585731302 0x241cb81970a39))) (q (q (w 0x188c61f86510022 0x1344269806b0a76 0x3f40038035095a 0x109c24587c900c2) (w 0x445e6406b805e 0x1ac1298c3f156e 0x18407e8007006a 0x2c32035c02f0856)) (q (w 0x30e120860509ea 0x8cc03480651325 0x31540b3815d03f2 0xa2c04882d90186) (w 0x10ac2c88c0700d6 0xd401787c9084e 0x18400a80fd000e 0x16e410b858c805f)))) (q (q (q (w 0xbc035c6650a6e 0x3f4003803500c2 0x1042e583b0805f 0x188408a89ab0006) (w 0x1c01780150c3e 0x16440128bb08083 0x18624c849b16f6 0x194427a80330a39)) (q (w 0x1642019c6231762 0xe30e80250006 0x32340308b7d0065 0x2e1457084d109a6) (w 0xbc0018041000e 0xe442fb4033802a 0xcc5ef887d09ea 0x2b8400a80070006))) (q (q (w 0x1c020894b005e 0xdbc2e582168067 0x312c66480510c3e 0x32345d8806116f6) (w 0x1c01a84d109a6 0xc0198ae101fa 0x27ea001c015005e 0x21f4008801309ea)) (q (w 0xbc07e80070006 0xd4019806b0066 0x33aa001c0fd000e 0x8fc1e9878f001a) (w 0x16fc2798abf164e 0x261a006c00711be 0x2eb42168c75010a 0x1344269877f1326)))))) (q (q (q (q (w 0x1c46f85bf09e6 0x2c8a00ac003001a 0x2c6c28b8be10422 0x3124129831f072e) (w 0x159a017c5bf09e6 0x2eb46468219093e 0xbc26884d3002a 0xc27985bf001a)) (q (w 0xe003803501fa 0x23fc61382c71765 0x188a001c003099a 0x119429c800d858e) (w 0x32740018007002b 0x1e11e84228007 0x21344128b0f0fe1 0xce4fc8b0e805f))) (q (q (w 0x177a01ac1e10a39 0x10620b85511872 0x1eda030cb050c79 0x1ae2d887071826) (w 0xaaa061c90715d5 0x8f400581d518f2 0x3260a282248017 0x221443485251135)) (q (w 0x2ab424140fd914a 0x65e18681ca822b 0x21520ccc0850845 0x1f7c3fc88c70ede) (w 0x1c43dd41d5913a 0x30c31c40718f7a 0x32427740c38c7a 0x32620b83771346)))) (q (q (q (w 0x2152001c003067d 0x84640481e18c2a 0x226a10bcd0d1059 0x292c42a42198c26) (w 0x94e25d8b1c8483 0x1f6200bc017074d 0x88c2f042bd8296 0x41c5e742d98aee)) (q (w 0xdbe65d89a8863f 0x323a1c8c0f91799 0x27e460e43978db2 0xec62de8b8a874f) (w 0x196a1e9c5cb0cad 0x171c38643d98616 0x48c090824c887b 0x126c259883e8243))) (q (w 0x159c1f3856c8247 0x12260b386030f36 0x17425b837d0865 0x63c36086c30cf2) (w 0xbb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(1,2089179),(2,732891939054790170753278222374),(3,106665178718354),(4,113261375897747),(5,9408767322481753350302),(6,140204444549336),(10,1148554809681027273),(11,446467747149266606470211996186833167122465),(14,1603340847951945733),(15,13423149193),(16,85772108734610),(17,11544101029),(18,129758010237125),(19,34155954856781406699954249),(20,225324432140012057319794999319),(21,196819561537543),(22,71032472495102539003814066),(23,6490866307219403400784975361441851),(24,106663500767378),(25,111527576116377164813099049),(26,589329584920796856174912274598),(27,1062978719441445059),(29,13423018121),(31,11275534473),(32,34156213174257080894832713),(33,115461271264300344905031774),(38,15089778950057228369924),(42,13691617436),(46,31240734955747024382098370479569070210443013832708),(47,106663500832914),(48,9445872497405590020283),(49,5192913425218427386431338930569368),(53,5132043911673376553943994935263387),(54,99140403674553777119756305),(55,34155881069794665024528409),(56,1333157855658180625),(57,14094177265705657548852),(58,1071984270166769859),(59,105563922088088),(60,1080961229026328744),(61,77380144857964063674138800),(63,3501638963419682434023411454451053763412230148),(75,131955422773452),(84,10625612834976808796184),(85,873787398823288983),(86,873798943896707223),(94,819742003801809042),(95,963857191877664914),(96,963870386017198226),(97,77380587588830132409204922),(98,963870386419851410),(100,18481945347266432365480546561655249799253338523829283850338308),(118,14351972229807048187922),(126,108207494967681382668419178),(128,76472601789873624123146395),(131,11806208975238511067165),(132,12987016786332302778397),(133,9445602264933326889115),(135,1153060609002791125),(137,972894630386606238),(138,8191345281055881461912),(144,1396146674501689375),(145,76472712510874858656882746),(146,911196413097193766978170208360),(147,130869688240410236721250326),(148,9335174003719872667816),(150,122608432717980),(163,12986931216839937859609),(166,1085496718316355754),(167,121506840690840),(168,105563922088092),(169,626468994619286449688080244892),(170,105563922071704),(173,8560118009301235474568),(175,115461049885357062149365854),(176,102266125508775),(180,11946778787),(181,71032730672951778725888163),(182,12629004730224578821920678820347691012),(183,11437373174605322559519),(184,1540281106246066246),(185,1720444884227678255),(186,11275640994),(187,11544076450),(188,1080969475564880044),(191,13208364209916566904867),(195,13208364209916566954019),(197,4694447076246081615879312628216680117285552132),(198,1153058408100339881),(200,9372026984762365960366),(202,1121499123834806441),(203,9408686257138100986029),(204,106664641708181),(205,1148554810352263352),(206,972894630654976147),(207,1040435979809480854),(209,819750800968704162),(210,1035923583082487970),(211,1035927981531652258),(213,117658147291287),(214,732894659248564768110910160904),(215,14094393462682865885246),(221,574473698252265855907775398024),(222,864783495015604273),(229,7010609527555859275949),(230,8781713157803979694253),(231,6936818042713255731354),(234,96722920871109212194504764),(235,15827815373683909386313),(240,12885426229),(242,13577312605488242360365),(243,11806407135271785529389),(250,15906152610),(256,11806208974138999431207),(257,8560095491302897246344),(258,1044962122311016623),(264,1572928),(266,9445872513348911431893),(267,1490998),(268,15704342613),(270,111225861386504544165683241),(274,18776927656597554358921924727409786884),(276,1049463522445557957),(277,5192923331458492681681280641237179),(278,864788446912544936),(279,114912791199944),(280,131404995747998),(281,1080969475564880040),(282,131955422757064),(288,1080969474960334912),(296,14130485214428430385174),(297,1540279456911253535),(298,13614206093635862962250),(301,1080992568865448047),(314,14094370921041806483550),(335,75264229323048209081565344),(350,900803493190180897),(352,1544786355140821024),(355,17249067257),(356,8744625990132565426349),(357,112163139592379),(361,1148557009912471767),(364,111225344864161332294164521),(365,128108608241831),(373,579413671530262612657850040474),(379,15532653963203970785353),(395,1144019871287689398),(396,1121514519010992287),(399,435580206647277824011133123123935522635780),(402,911158025053409130018987515937),(408,1139547610761666747),(409,31133049917344037596487721),(410,579425458704555281634485403748),(411,1058450378587398298),(415,212),(418,16980353243),(431,812120101569158108182561185800),(436,112163609419970),(437,1035941177416278210),(438,584378731273521082861220241595),(439,792351145461658711013903351867),(441,12617996333166656823363),(449,30830375736082308503060484),(450,54504960150234700186573878032471498777),(456,70730351788226114873680031),(459,15384877325538365448218),(460,1035945575462789314),(461,1035952723227951303),(462,819753549076562071),(464,99139259480963673854910532),(465,14362124374),(467,13614206068893830946841),(472,1153061708514123951),(475,547235391496071458296798814344),(476,72544109439018734414512264),(477,16912678936),(483,252),(487,77380587629354282248241298),(489,1153061707843354799),(492,1153061707239088311),(495,1585318751787130912),(496,5192893617573557370555400063418538),(501,1121517267924459668),(502,129205704016054),(509,8560293671679284551816),(519,12101532534548770398216),(520,279798931323641768027426439172),(522,12987079847172446527565),(524,1035941177416278213),(525,11806208975238779568157),(526,9187383865151929393302),(529,13020446866),(539,1616840650576674838),(540,1153058408100077721),(542,1148547112495407279),(546,69521204589664904475590806),(554,572013783363952702),(556,999917329072120009),(558,990910129816936596),(560,1040449724912705686),(573,636377653421732208317019152563),(574,67405768890801585246396594),(575,7527140881267734954138),(578,549711876443434445575661502622),(580,8781708644858771955875),(586,11437274093764252966950),(587,309513422825124829384455675929),(592,4169459615997910245449),(597,83569595129889),(607,12618036867212637823055),(611,4685981949864469717065),(612,12618144951954359705625),(613,16913399920),(620,139652943790294),(622,139652943757487),(630,4685968442364458041376),(639,107212853936277),(640,69823399142073763710042258),(645,128108608413874),(646,13577312605488510967881),(649,127006949130407),(650,77077839584549566758051999),(662,1080973873006846055),(670,8781690628810659405990),(673,5152326321277028039691765195538526),(675,71335294344902343807885467),(677,71032767728592055201939643),(686,10200981528),(697,138554573144173),(700,14094177265709348806750),(705,9408915964910835785879),(706,132507057873052),(707,8892402629447102455981),(708,139104127639708),(710,1148554810352271576),(713,1071985916682657955),(714,1080994218401947820),(721,267897727131297790417200844082690896016707963490189316),(724,8707921672961711906989),(736,1076489519061254295),(737,6490965355116636272063490575269944),(742,1144046262788374758),(743,112161730027669),(746,5152326320067512005339270947733616),(747,1144042955796766823),(750,3925366737474835079510092910199989011526762500),(760,4868347821978718897564501338996792),(762,1144019870682701883),(764,633898146676441610717519790248),(765,12654858281820885524505),(766,6198790591647723200536),(767,13208377724013984276553),(768,77380144848956864285180080),(771,1139547609352380569),(773,121),(780,112712828297402),(789,9445854480807251943593),(791,1071985917353828522),(795,8634080632029593223327),(805,14093884489946221781051),(816,1148557009375445182),(822,139104395894977),(826,14351864145614343290884),(827,14315015698961427202052),(828,14499438098204019703812),(829,15906611389),(830,14647012050793696116740),(831,1541621599501957116888347532460036),(832,15089787958356128956422),(833,4685968447862754492454),(834,13023910282177444126768),(835,3547457),(836,28413151358217948490031129),(837,8670825501388973662362),(838,11806208973589176557600),(839,1582216129875072045039775274549252),(840,792327569009554493531392245812),(841,193137990638882247014594314246),(842,14942204997467551956996),(843,126940679326662691903455254),(844,14351918195407746891782),(845,8670987641972017627331),(846,14610172612439680614406),(847,125731753507048062728749078),(848,3514711),(849,99136086636478845958823961),(850,1245208),(851,616563659809334222686961025174),(852,26598581893041405328302085),(853,3449113),(854,3514649),(855,3547417),(856,3186971),(857,10441208451781321949190),(858,3514715),(859,4685968426419324624922),(860,2892123),(861,7969822186296669437985),(863,120960977551519),(866,3449129),(868,3416373),(869,3449141),(870,117107921231941),(871,125736255201705019729969207),(872,3449143),(875,3547447),(876,3416379),(877,571692156758394553084105021472792922603524),(879,3416411),(880,1638472),(886,1053968769662468258),(887,3219787),(888,12064467880474358890500),(890,3449161),(891,3481929),(892,3514697),(895,28412966787180675734102041),(897,3449175),(901,75263639117310942233673896),(904,9408807852129016660127),(910,3514721),(911,1148554808472821913),(913,3416421),(914,3449189),(915,108505261770028966407053353),(916,197370860912702),(917,4685981958109867327550),(920,3383659),(921,3416427),(922,4685968450062046019646),(928,3023201),(929,8560329705973190516902),(933,11437373172956055117849),(934,9445872513348911407290),(936,13208440776058035019846),(940,3137905),(941,279807093712971693394382684192),(947,139103053717676),(948,111228259710937055728861288),(949,34155954726159423440871465),(951,11806208974138462511129),(953,96716463916148333144834089),(955,1121523314298650777),(956,1121523315104096440),(957,314470926191660845254394208311),(961,1153061708111863998),(963,1121498018752151576),(964,8486258940773246214184),(965,1121498015665127448),(966,76171182144862936817508547),(968,14832853205),(969,968378385838825619),(970,118761551593629),(972,9298140916629932441796),(974,65289853509026811628535944),(975,1544765462204956694),(978,15772180658),(980,107214867447987),(981,8486367065098930667583),(982,76775645059172752191865048),(983,15503646883),(985,1720444882952609847),(986,1144036915530023087),(988,120960977592474),(994,9335110958272690364570),(995,30226023524740091458338844),(996,1139531116745236676),(998,12684951717),(1043,9372026958920352137279),(1058,7379562422875380580415),(1078,869298094726373530),(1081,14363033686),(1094,139652608213087),(1099,119861129764959),(1103,2031736),(1108,945862965659049147835735859294),(1112,13208440770560342220841),(1117,1049460773398061253),(1118,38387564218865824484016169),(1119,17047715966),(1120,972895730301067417),(1121,1071986469458452675),(1122,14462598659850004201478),(1123,864783495015989297),(1124,8670969634171584471212),(1125,1121523315708190921),(1126,14093884491596093153335),(1129,279807698286607007196224553030),(1131,1062978719374139562),(1132,13208377722364784074790),(1133,1139541013624758459),(1134,972895729294188615),(1135,15772475570),(1136,11437445230550160171049),(1137,11437373172956122243097),(1138,999920078253678739),(1139,66499000599488435621978266),(1140,3481959),(1141,2941239),(1142,1148557009375445199),(1143,128657827389637),(1144,846779546229661850),(1145,77380587498749892517912723),(1146,1148554810352320734),(1147,1071985917487964323),(1148,13355951676603929239594),(1149,945858734049574475075058393182),(1150,846779545692692634),(1151,1121518367436087446),(1152,968391031363518614),(1153,434181),(1154,5),(1155,131957302050973),(1156,3137879),(1157,968391031363125319),(1158,1040449725718405270),(1159,1153058408301600951),(1160,1139547609419489463),(1161,1148557009039884481),(1162,1153058409375342775),(1163,1139547610493231287),(1164,13208364209916567216201),(1165,1121523864993988761),(1166,3383679),(1167,15385093524711979917386),(1168,1139547609419489464),(1169,139101912703165),(1170,12617996332615961337881),(1171,1144046262451822644),(1172,1720444882751332411),(1174,1153058408234655928),(1175,1121523864994226360),(1176,57491281268285738268900803298793144324),(1177,1139547610426122409),(1179,869297544769233046),(1180,9335110967619613073595),(1181,11437553318590417281059),(1182,140754467659837),(1183,5152207466035754578351618797060250),(1184,14094177263506634424379),(1185,2629943),(1186,4685896368825085386790),(1187,1153058409979510985),(1188,139104396091548),(1190,113262516822174),(1191,39881586452628780439869239817187082328),(1193,8781695141208057897161),(1194,1153061707843354831),(1195,1153061707843297487),(1196,210015244443710),(1197,1148521271623344282),(1198,12618036868861905264713),(1199,972895730032459922),(1201,71939757146614470708412578),(1202,71939794188723605458084010),(1203,106389641513634774116737049),(1204,89464679944441726964629529),(1205,3383639),(1206,1724930340235698246),(1207,572005537026719806),(1208,1153061708111864023),(1209,1720444882952658999),(1210,1720444882482896951),(1211,1148554810352296158),(1212,1720444882482847799),(1213,968391031162069145),(1214,1153061707239137463),(1215,126457260343401),(1216,131954818482281),(1217,1139547610694770881),(1218,1080990362929848372),(1220,1035945569623547990),(1221,92366560895049),(1222,8670987650768714547362),(1223,9445872496305608679618),(1224,70126220762173494508462216),(1226,1153060609002741948),(1227,11806208971939909074975),(1229,4685968424769855873062),(1230,4685968426419123314726),(1231,11437274092114985525270),(1233,13577312604388730675248),(1234,13577312605488510992457),(1235,4685954937063872184382),(1236,96722551936237633608138814),(1239,1071983718196240547),(1240,9187302805307043135638),(1241,1720444884228071518),(1243,111225344864161882050142249),(1244,12617996333166656675865),(1245,93091014622876103306715156),(1247,2810167),(1248,3449191),(1249,14130777979743512600646),(1250,3137847),(1251,12987016786332638437449),(1252,1121526613773295805),(1253,13208364209916567019561),(1254,72241988714110318246510746),(1255,122606352302232),(1256,1558330689530331227),(1257,13208377722364716834889),(1258,9187446923243293974664),(1259,1736788),(1260,111225344864161332093001769),(1261,2892119),(1262,75263565298804501731590297),(1263,1148557008100139191),(1264,4685896365526550503446),(1265,33249297426092078463115334),(1266,33249297426092078463115337),(1268,103915862737067),(1269,38387564200847579227545673),(1270,1720444884026400827),(1271,99136086640991242619002948),(1272,3481969),(1273,9445872506752915439803),(1274,38387564200851427920756798),(1275,562164749229097569010686127702842412154884),(1276,3023169),(1278,7342682445530535313554),(1279,9187518984687434784937),(1280,2941271),(1281,1121515067961434281),(1282,855787295843999891),(1283,14130777965447310925849),(1284,1040453574143418569),(1285,1121528813870317761),(1286,1148554808674230456),(1287,188574767890526),(1288,15168135351),(1289,1153061708111864030),(1290,111225344855152482161532969),(1291,1148557009912447198),(1292,314470926117869365360868204585),(1295,1153060608599883932),(1296,968380583385440407),(1297,2064508),(1298,8634062631925674623125),(1299,999917328065355935),(1300,1153061706769293471),(1301,1080992565644075062),(1302,1004422574141300882),(1303,38387564223372725263777840),(1304,6937158553916768711460449942175831),(1306,4868347821979383043433439932842078),(1307,210015244238879),(1308,1067481766225600674),(1309,9335110951675620638893),(1310,1004406083547447455),(1312,846820508001854151458145681496),(1313,9445818460807802511536),(1314,14130777953352280350745),(1315,138552223989949),(1316,11806208975238779543577),(1318,1148540514955976878),(1319,7969961830873486770324),(1320,119861129502772),(1322,1270046982970499095),(1323,1153058408100274329),(1325,119861129543775),(1326,1153058409308422345),(1327,15121510078609214046209153087049875460),(1328,1153058408234410137),(1329,1153058408100192409),(1331,1022421581367271574),(1332,70126220951341722899071142),(1333,11437553315291949621270),(1334,96718234826099056934559785),(1335,3137857),(1336,38386604799001366425411609),(1337,995415378645057725),(1338,1932095923363184720),(1339,1080992566852010065),(1341,11806425149670160670745),(1342,7932955736791659724953),(1343,96718234826099057001693225),(1344,1585318751585804361),(1345,12986931216290182438985),(1346,2089281327771039405301756061679620),(1347,999917878961954969),(1348,999917329071923353),(1349,1153058409375523029),(1350,111225861386506745001091113),(1351,1121514519010205719),(1352,12987016786332638322713),(1353,8670992119180412764308),(1355,13577312605488242532429),(1356,812120101089506725772176728089),(1358,15704342629),(1359,9445854468156089352216),(1360,864793391560163391),(1361,1080992561953103972),(1362,115461271246285942704291899),(1363,9371810782839703584831),(1364,12617996333166656446483),(1365,1121515618521759768),(1368,2629947),(1369,1445689569273405466),(1370,990909029164490907),(1371,10403119253),(1373,990912328101986453),(1374,1558297154224087069),(1375,15772115107),(1376,15772082339),(1377,1144036915529965726),(1378,11806208975238712434713),(1379,11806488200064876847129),(1381,75263823616291722141278360),(1382,128106796474565),(1383,263406258423247665805147031770259453726347576322605060),(1384,1720444882952659003),(1385,864753258177847360),(1386,96718751551107552183230505),(1387,7969822186295729070103),(1388,990910679572783257),(1389,1139531116745236628),(1390,2892097),(1391,1153061707239121071),(1392,13624737989),(1393,11806208975237974138905),(1394,111225344855152482161369129),(1395,1121528813870317752),(1396,38387564160299237716172841),(1398,1080967826297438376),(1399,85772108750997),(1400,963840145957314651),(1401,69521462848593782441025686),(1403,9187518980837935972488),(1404,100065961246871),(1405,1148521271623344298),(1406,37783101291024319775170601),(1407,855786745484386458),(1408,990912328102273181),(1409,8855473085557985108026),(1410,9445872493556225515707),(1411,1148554809680863401),(1413,8633941017688607113279),(1415,96718234826097957422948393),(1416,732894659248564768110910160932),(1417,1153058408301404313),(1418,1153058408234295449),(1419,1004406083547381919),(1423,3800421132487614603289),(1424,1139531116543770772),(1426,1121523315305283753),(1428,9372022455321329320094),(1430,111225344864159680946511913),(1431,69520023853916902279889046),(1433,93698835407597418945372182),(1434,1139547610493231288),(1435,1540281106246066198),(1436,1720444882751512638),(1437,12618144953603694714902),(1438,9408879931715770310831),(1439,846820507485345285507501449270),(1440,108207716346633462725804084),(1441,1080969476370210990),(1442,1720444884026613847),(1443,130305551278274),(1444,103914050592914),(1446,995399983804268701),(1447,594280739175997867031116873780),(1448,767592345487454656394670039081),(1449,1080992568865316916),(1450,594281948913537227862619914292),(1451,1148557008704118959),(1453,1153061706769375391),(1454,1153060609002799291),(1455,125),(1456,1121517267924459716),(1457,33249297426092078395891737),(1458,3137883),(1459,9187320822454331687062),(1461,19647258443769187041361961),(1462,13355951676603929239626),(1463,1153058409979240617),(1464,534854781291855223646099546248),(1465,15167840403),(1466,130307363242181),(1467,34156102471267492534231065),(1468,13825851550),(1469,124808261599429),(1471,76775645018629908640284724),(1472,8560081976655388672039),(1473,7121285486749557342374),(1474,15503679651),(1475,1058467972988494019),(1477,1153061708312797359),(1478,103367843513966311968006217),(1479,1053955576194228371),(1480,126457461932231),(1481,1720444882751332407),(1482,38387453520386983717167145),(1483,960675626661704320010273554436),(1484,7969853728537095381128),(1485,111225861386504544165945392),(1486,1153061708312879291),(1487,1148554808472903833),(1488,819753550150434983),(1489,9187478468785342161043),(1491,89620667891861),(1492,1720444884228071511),(1493,1153060607593291963),(1495,4868357721268161746860063698231390),(1496,8560329705973794521246),(1497,1153061707239186583),(1498,8855513644349823500479),(1499,1153061708111552687),(1501,1153061708111732943),(1502,1153061708111470767),(1503,1076482920313839767),(1504,1135012671898615957),(1505,39881586526905183903981361512636465222),(1506,9335124487216131555484),(1509,1040455773703495846),(1512,1080995317913796767),(1514,109416273132223097295503434),(1515,16912261172),(1516,2064436),(1517,1022438076189417667),(1518,120960977461407),(1519,1148544913472184495),(1520,130857387475107),(1522,119860459299015),(1523,13208332667674530603049),(1524,1616862092127297609),(1525,1121515067424448564),(1526,71939794188730202729169068),(1527,12685107373),(1528,986405430141468826),(1530,1540287703718486089),(1531,819742003801809045),(1532,11437553318590484504598),(1533,932350688801276086),(1534,633902376736029476273035395222),(1535,140754602672223),(1536,12684927138),(1538,1540287703517159497),(1539,121510733455532),(1541,13208377722364716572713),(1542,2031668),(1543,1139532216055341243),(1544,145655974592827369775372087065332959723524),(1545,9335133493865227976861),(1546,139101912670395),(1547,1153061707843092655),(1548,16913186902),(1549,1753174),(1550,11806425149670294888473),(1551,8634040058946050105430),(1552,1139547610694721729),(1554,1121513418693992617),(1555,1121518367436087494),(1556,136901614297225),(1557,1053925882802479137),(1558,1139547611097014425),(1559,767593554413274295213503217719),(1560,8744747599967760695444),(1561,127008827957394),(1563,8523364145386782736542),(1564,3023211),(1565,1040449724778561682),(1566,886435798775245886820830740580),(1567,972894630654967954),(1570,16913317990),(1571,13020618931),(1573,1053963273782206618),(1574,878301993499820183),(1575,8707921672961711890605),(1578,15503605923),(1579,2080894),(1580,70730646521744047106408486),(1581,33249297426092078395891782),(1582,8634031051746929598548),(1583,14130714902957698392089),(1584,4058752127208505663561),(1586,117656267817055),(1587,108207347321663496534188132),(1588,8707723493685574607012),(1589,16107044917),(1590,12483076154),(1592,76775645036653104183443508),(1594,990912328102264981),(1597,1135039063399309484),(1598,1144046262788341919),(1600,71032361864182091096711346),(1601,15839494332),(1602,279807698323495990642088534057),(1603,9371950410921632088210),(1604,1144046254197366884),(1607,11584848046354197815322),(1608,1062978718233108643),(1609,1053953926456688786),(1610,819738698890780713),(1611,70730351792736861527957666),(1612,8707921659766834151599),(1613,7969961822627082551445),(1614,248),(1615,1121528812796190873),(1616,7084387493899240202298),(1617,111228259710937055728861236),(1618,1062978719843958959),(1619,106663500767381),(1620,128650444644404),(1621,96721445131574517659402299),(1622,14094393464882962882654),(1625,106663500800151),(1626,1035950523265114306),(1627,15168192695),(1628,1445725306756800571),(1630,15435874405),(1631,1884262),(1632,1523770),(1633,16107044965),(1634,8523251547150365376687),(1635,38387564200851425974476841),(1636,8117553799512148492474),(1637,1966192),(1639,111225344864161881983033385),(1640,1121515067961319577),(1641,83567246254135),(1644,38386604799001366358302745),(1645,7896030720696392024215),(1647,28413003779749664155688985),(1648,450656117170795977463153827899),(1649,886423103283045288725422334016),(1650,96719673888311237862129705),(1651,130871828292424512047579177),(1652,8781708649257691013290),(1654,136902687924377),(1656,8518926504459893220883204403757121),(1657,12986931214640378028063),(1658,2292184664666115886695801392857120),(1659,13208364209916567281731),(1660,33615797800456007090266513786885581535891198885892),(1661,855786745887121574),(1662,70729171052474814881349786),(1664,1445706063827042336),(1665,945858734197319567749109768286),(1666,628946084140262217374934302820),(1668,11437274093764252966934),(1669,131957099700276),(1670,12214640694),(1671,92363339276343),(1672,4746653350452132546393497867395127),(1673,4868357730335400649977847001940038),(1674,7140002462433784981621373026418776),(1675,1080990367829262441),(1676,1121523864993865881),(1677,8670969634170376511647),(1678,77380440014875343441166504),(1679,1917034),(1680,1044962122311262374),(1681,628946084140271246017618886854),(1682,1139547609687924923),(1683,8560329705973794463902),(1684,6491000004743129523869415578763320),(1685,8855193820048548208680),(1686,1144046262451822692),(1687,11437945196085938782270),(1688,1044962122311000235),(1689,1044962122311393487),(1690,70729318639943150436868250),(1691,42207735425443832538644666528216367258),(1692,15532451278127773425686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866985,get4 s1866985 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866985 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13820c7c3f3094d 0xd6a1bec4db0006 0x4dc1be435b8c06 0x127e29d86248933) (w 0x51a1d7c3af003d 0x19bc4a341478926 0x1e11f8006894f 0x2b146948ced0fd1)) (q (w 0x301225bc861056e 0x2e5a25dc6f312d6 0x119c0ce44cd8afa 0x10240d9853c833b) (w 0x2dc56d84df07f6 0x14044868a090102 0x2842288b368367 0x23fc65a844689a3))) (q (q (w 0x10ac61f80810022 0x15043348a8a89a7 0x44251836889b7 0x14065fb80bd0852) (w 0x19c09b8419184d 0x145e22d85010833 0x145c292caf311fd 0x14ec141853d89a6)) (q (w 0x63454586270872 0x116c292459188b6 0x2b6c24d8aba8a4b 0x6dc12e86048b63) (w 0x2dec0bc801302ee 0x84028804f06d2 0x211a0dbc0b90076 0x20622fbc83b1522)))) (q (q (q (w 0x17dc6558ac71522 0x1d8c3b2871d0d0e 0x1854404415f82be 0x8440af86a48c1f) (w 0x2dec4618a1118ae 0x122c251863106d2 0x137c03481b70852 0x197c26d84ad0f5a)) (q (w 0x2ec2c8861d0cd6 0x16c429d85250a2e 0x2ee22d854515c2 0x144251802107d5) (w 0x2e405d8c27159a 0x151429d85250a2e 0x57e2fa89a68177 0x1f943ea85f513e9))) (q (q (w 0x6de3f487e10fbe 0x151422d80bb09a5 0x32444af40bb8a76 0x27f44af451787da) (w 0x19144f681228ca3 0x2054684882e8ca7 0x1b444e085050f56 0x215a329c6530ebe)) (q (w 0x194c41c885902be 0xdac20288ff0132 0x145c12d86510026 0x197c290866b18ae) (w 0x18c422d8b9106e2 0x57e0298acd16c2 0x13b20e7c23d039d 0x12cc20b8a2f0646))))) (q (q (q (q (w 0x2c2c41588251456 0x177a191c2ed104e 0x219c45284170ae2 0x27044f88505114e) (w 0x214a1b5c75f0ec2 0x191432383230966 0x96c689836b0647 0x313c1ab895e86d7)) (q (w 0x175c46946519922 0x21c445688b5082e 0x19441b588b91146 0x1f24245863102be) (w 0x2e44566819d16c2 0x1484335845b06e2 0x145a0afc0530cbe 0x28b426f84010f8a))) (q (q (w 0x1f220cec04f0b12 0x16240ce836b804a 0x342442c419d809e 0x342c2b88a2b1616) (w 0x19461768d088a2f 0x19be405884d104a 0x20ca28bc5171349 0x209c42d88191a12)) (q (w 0x204c328882c8ce7 0x19cc28bc51710aa 0x1d8436889f10cde 0x315c12d8d030ebe) (w 0x2bc05884ad033a 0x57c22384430132 0x197c290866b08b6 0x138c1d08c2682bf)))) (q (q (q (w 0x24746818323095a 0x105c39f873b0dea 0x67612d866f0a2e 0xdc428287ab0c8d) (w 0x1d7c68184ad184e 0x96c36986d111d2 0xc8c0ce86728647 0xc8e30c863e833b)) (q (w 0x67462b43a1957e 0xd94012895f0742 0x24404c805507e2 0xfac1ae8525012a) (w 0x116c0af876716c2 0x57e290866b0cbe 0x275418c81b504cd 0x1e543e4812d09be))) (q (q (w 0x2a244bd8525080a 0x14ec05d815f0166 0x136c22d85450c3a 0x2ee2c8866b0cbe) (w 0x12da096c45b0a79 0x212c553899f1286 0x22e4430881f106e 0x208c5638820833b)) (q (w 0x1a1c59988050fa6 0x23ec3af87650da2 0x18d418e8a05033a 0x2f426f842900d2) (w 0x116c256813717ee 0x2f604c865f0cd6 0x20b441185230ca5 0x6d63398b33105e)))))) (q (q (q (q (q (w 0x22a4091c9410245 0x16640da86d10ebe 0x18140ce84fd039a 0x224004863115fe) (w 0x19ac0078ba3016e 0xdc422c80990cbe 0x48c68141cd984e 0x96c0da86d10ebe)) (q (w 0x18c464881cf033a 0x257c01084290c6a 0x4b432f866b08b6 0xc5a091caf90132) (w 0x240e6863511e2 0x48c5d180b70112 0xd8c335865f00aa 0x2f941b8845915f2))) (q (q (w 0x4b41b380bd184e 0x181427d89068013 0x5e410184a50c7e 0x2d246538bf700ca) (w 0x13c25283eb1746 0x2f461383ab0012 0x9ac2c8866b09b6 0x18a4141812d06c6)) (q (w 0x2605d8d1908b6 0x126c565813717ed 0xa0c68c800915b6 0x2622d80bb0c52) (w 0x11ec60a893f0059 0x21544fa885a805b 0x1a1c2fa836f158e 0x2de0db88fb0eca)))) (q (q (q (w 0x211c42087511085 0x204c4fa8818817b 0x2f42fa836f016e 0x1d7c3b289c10d0e) (w 0xb405bcc5711f6 0x16c42678ab711de 0x19ac32f845b15b6 0xb6256812d06ce)) (q (w 0x2dc60a80070559 0xb426f83190266 0x23fc1b8838b095a 0xd8c1b380091202) (w 0x164432f866b09b6 0x116c3148283025a 0x2da004c0bb1a32 0x2f9425684fd0f8a))) (q (q (w 0x326c47f860506e2 0x3c0088081010a 0x30fc2518767156e 0x245b0842b0f92) (w 0x1644335865f09b6 0x2ec31482831a32 0x10645fb400988b6 0x840078176805b)) (q (w 0x1d0a040c05100a6 0x6c4040836916f6 0x110c09b85008103 0x144c0dc40b7888e) (w 0x21426f806502f2 0x14402980211746 0x2dc1a7839506d2 0xfac57085b10102))))) (q (q (q (q (w 0xec33584db16c2 0x18a414180090366 0x34642c8865f08b6 0x340434640818176) (w 0x212c0a58457082e 0x21c43f4881f106e 0x2cca05ec8b910c2 0x1b9c3688579151e)) (q (w 0x2a42091c6e3123a 0x20943e988330966 0x1bac38e81231056 0x2241b48c3e833b) (w 0x116c61388ff0726 0x10ac0428c3e8113 0x4dc223839306d2 0x18140448d3309be))) (q (q (w 0x2a44665408588b6 0x1c7435285f71956 0x2f40ce80430ec6 0xe5425684df147a) (w 0x10ac6538c9b11fe 0x13cc27a84f716f6 0x126c31a80850c06 0x6cc040848b0946)) (q (w 0x346413582830012 0x197c33580bb0c52 0x2622d84db0b22 0x34e43af4081878e) (w 0xab2042c97305da 0x92a044caff1782 0xbb442940bb8bea 0x17d465040bd9056)))) (q (q (q (w 0xd2c378419d954e 0xe9454c83850136 0x1b4437a80cb1276 0x26e01c814b0d56) (w 0x321c02f8c970909 0x281c4ba405f9926 0x6ce61588588363 0x12a20dac4d10fbd)) (q (w 0x14c11641b7809e 0x13044f541cd845e 0x8be25d86a28407 0x1d8a12dc5491515) (w 0x16a402a434b94ea 0x47427c83ef06a2 0x15dc572436f8cf6 0xe2e483818e870b))) (q (q (w 0xe8622081371761 0x1ee03d81cd0bf1 0xfaa0e6c4ad0109 0x1d421d5c42b07de) (w 0x129a23dc37b17d2 0xc04133448588ca 0x283a25bc281094f 0x1a7a25dcb3b0982)) (q (w 0xb94261809f072e 0x266a0a0c0e70282 0x162431f4397830a 0x21942b88868899f) (w 0x52c22b84f089c7 0x2eec5ad8b7889e3 0xee2280c667176e 0xe3429c8a0907f6))))))) (q (q (q (q (q (q (w 0xfc42e743b988b6 0x219a1fdc4270852 0x144e3f088a712ce 0x1a2228bc3f1084d) (w 0x1a418e452388a2 0x1964204865a8a7b 0x3384420457997f6 0x21ea2c8c88110aa)) (q (w 0x185444745cf98ba 0x17de1898b788beb 0x17e63fe82831061 0x194626b84d516f1) (w 0x194e430800310a5 0x19be260896d1671 0x19ce59c89091675 0x121a344c6671229))) (q (q (w 0x4e451340f181e2 0x146469085d28d3f 0x147c34f894c8a33 0x743c045d39876) (w 0x17963a085e4803b 0x1fa43ee84bb0fb5 0x1a8e6998bb08d3f 0x1b065bc81a31795)) (q (w 0xe8622383a10885 0x108a0edc1db11f9 0x108a361cb8711ca 0x44402a40938126) (w 0x8aa164c2ad0592 0x13c2115c2cb0cd6 0x202440584f1882e 0x13a2378c8190fa2)))) (q (q (q (w 0x171c32846f38e82 0x305c26b8b788df7 0x2de2383c9570cb6 0x1c1c386c30f061a) (w 0x1d7c5c9470792ae 0xaac098831c8e27 0x28421b431d8562 0x226c416837b13a6)) (q (w 0x227443288990fbe 0x1ce61448920886f 0x1d0e1ca8d33184d 0x305433484a316b9) (w 0x25408e84288e93 0x1a2e183868a8e9f 0xd6a1ffc3ff0ad9 0x6e401d83ad0766))) (q (q (w 0x19c29e43ad8516 0x16d42db8b788767 0x4c27b8a688a7b 0x1b7635a86dc8b6b) (w 0x1d46596875913d9 0xd0c1a4820700f1 0x1d4e4df84d080f3 0x13c40a5846d09dd)) (q (w 0x1d5e204837c8eab 0x1dc632d865917a2 0x1d64546477f8cbe 0x14d4596478f9752) (w 0x11be23784f08f37 0x1e862bb81c50aa5 0x1e8e31c8a730c75 0x1eae050879f09a1))))) (q (q (q (q (w 0x1d4215ec2bd1099 0x2d9423947518a6a 0x9e25780268f5b 0x294425c8003103d) (w 0x28a45bc47b1901e 0x2b423dbcbbb177a 0x296c2c8434b8696 0x18f40c7863a8f77)) (q (w 0x1efe3a0879a831f 0x13c2398c7310dc5 0x29bc57146858d0a 0x1fe23e0c2e71252) (w 0x1d5c32c47c38c1a 0xfcc33d82c88f97 0x196c1828b788593 0x1f4e17887c6860b))) (q (q (w 0x203c3e8878b14f9 0xaac15a8ba90ede 0xbb44028237044e 0x206c40388bd05be) (w 0x1a1c39d891d0c2a 0x23e40e086090e8e 0x15c44db873d0e66 0x199c5ce46098a62)) (q (w 0x232c20483a08f17 0xe3622f8539071a 0x203c40284c119bd 0x1f444048811100e) (w 0x128c19f47dd903e 0x1fa6232833e8fcf 0x1f9c02a81ef0c02 0x18e431d811d0c46)))) (q (q (q (w 0x18543fc46018cd2 0x223a3f9c7eb0fcf 0x1d9c19f481b95e2 0xc2410c6010b1e) (w 0x4e432c4031816a 0x209e52188ec816b 0x2de41be85bd11e9 0x196409c86568b7b)) (q (w 0x202466f87d09057 0x1eea419c80f14a2 0x85c66088330c2a 0x18f416a800305a6) (w 0x2d745b786011292 0x188c2258c2d1042 0x18542c847bb8cd2 0x136c3ee888d0b23))) (q (q (w 0x188c2258c2d021e 0xb545ae8b6f0f76 0x252433488210c7a 0x108a26dc33f0c02) (w 0x1a44404408d811a 0x2b1c42a4691900e 0x1a4430a88410f0e 0x91c13587650d0e)) (q (w 0x2ce44074691851a 0x256444047bb9022 0x1a443dd86150fbb 0x16e45b188148d23) (w 0x8b4413807b0b32 0x1f4440583b10a66 0x185440f880f14a2 0x2d8c3fd47bb821e)))))) (q (q (q (q (q (w 0x1ec2cc85b912fe 0x12bc1d8822d104e 0x1fdc40187f10fea 0x1eee08787bb0f9e) (w 0x16e44bf8b631131 0x8b4413807b0b32 0x228c3c388650762 0x163c3dd8a5b1102)) (q (w 0x91c232845b021e 0xb543118467051a 0x189430089490c7a 0x1ee26d86691042) (w 0x2a8430782e718d9 0x119c03d8691045b 0xad45ae810f08b6 0x2524410863d05aa))) (q (q (w 0x188c31284db0c02 0x1a3a03dc33f0cd2 0x103c2648abd1506 0x1bd438186df0e3a) (w 0x1d743b1821b0442 0x1f0401c85330ebe 0x20243e8880b00e6 0x1db4408880f100e)) (q (w 0x18543f587bd0f2e 0x1d244ca42d5911a 0x43c19f43b18cd2 0x1854405410f8cd2) (w 0x1cb43508bf48993 0x14ce2fa881089b7 0x2f9c2c7c6150fd5 0x1ec2a084db06f6)))) (q (q (q (w 0x1ec29b8cbf1a1a 0xccc44c43a38746 0x2104440882d10aa 0x14dc2a083a30ff2) (w 0x1b8419f83b100f6 0x2022199c07b0a7e 0x207c40888051726 0x43c368875f0c2a)) (q (w 0x23821d1c33305a6 0x201440482ed1a1e 0x1ec2a0881f0fd6 0xccc16983a30c2a) (w 0xe8e03d8537197a 0xbb424a86d10e25 0x223c44c88a3030a 0x204c3fc882d10aa))) (q (q (w 0x150419982d30746 0xb4e087807b0a6e 0x2dc09b8bf70855 0x2b3205bc443088e) (w 0x344214842b0946 0xb4c25688ff0886 0x119c03d86690c4e 0xe8e04f8a848667)) (q (w 0x2654302861916f5 0x18ec30c87a2892b 0x107e20f833e89b7 0x1f7c0968b1f1101) (w 0x219444c8875105a 0x14fc29b85410ff2 0x18542dcc41f00f6 0x1f4458f880e8c03))))) (q (q (q (q (w 0x14fc29b812d0c02 0x14fc2dc84c900f6 0x16e42a0858f00f6 0xcfc2dc8d0d00f6) (w 0x16e403d8537197a 0xec61d8833e825b 0x295a199c3330259 0x4b6096833f0cd2)) (q (w 0x14cc09684af05a5 0xcfc1998c1b021e 0x14fc370412d825a 0x2a843ee42d380f6) (w 0x2e34381875f05aa 0x18543e842d5889e 0x14fc16a8c568667 0x19a40968a63021e))) (q (q (w 0x1ec2a082d31836 0x19842568c5a85ab 0xdec41583130b32 0x16e622986a48627) (w 0x334065807d0745 0xe413f814b06be 0x18543f5876d1012 0x1f1a03ec37b0a12)) (q (w 0xc9c209821b0442 0x5040a58abd074a 0x1fe442a803904fa 0x1b4352807d1026) (w 0x1bdc47486af0d0e 0x1c0438287090dbe 0x12b416f85b912ba 0xfd42dd88ed0cb2)))) (q (q (q (w 0x265415a83130b7a 0x14fc290837b05aa 0x306c334812d14c6 0x1ec2a0853705a6) (w 0x14cc03d8537197e 0xec4660833f021e 0x149412b849480db 0x275c22d862709a6)) (q (w 0x107c03d853f0a6e 0x19a4096806d14c2 0x19b419f406d8762 0x10144d7406d80da) (w 0x4e41be8579131a 0x13cc3c185bf1426 0x1f61e08c1080f7 0x150a087c65f0e0d))) (q (q (w 0x21e2096c8950966 0xe2c26d42198432 0x171c5bc421b8186 0x29b43e742218b8a) (w 0x9fc3f54257958a 0x9ec3f742d39012 0x1f42169c2d304fa 0xb4e16987d70bfa)) (q (w 0x202440c88bd1025 0x197c4b842d5902e 0xc9e17683968627 0x20243f5881f130a) (w 0x16844ce435f8a06 0xb4404380fe86f7 0x2ff41078afb0566 0x19642048bd10ba2)))))))) (q (q (q (q (q (q (q (w 0x21e11b830b07b2 0xcc417f83f30455 0x26e2115c65f1756 0x2de21c5c4ef13b6) (w 0x196c4aa83d3061e 0x1f8c3a98c2e872f 0xa2c24f43a3910a 0x305447983ce8763)) (q (w 0xcfc10a863d08ce 0x2f7467e4345868a 0x23943dc84dd09c2 0x8fe00180fb047e) (w 0x31620e8a030189 0x45217bc2f719e1 0x456256848115c2 0x1fb21e7c00318ad))) (q (q (w 0x204a209ca19010a 0x26420987eb0c12 0x187429d801f01ba 0x28442b786a30a42) (w 0x13d41b18153069e 0x2e1464b805f095a 0xf3c2ce828f0006 0x54456d8ab701f6)) (q (w 0x3d407c8d25068a 0x17e24d84271896 0x1fac00480c518e1 0x167403688130c12) (w 0x1fb40e688ba818b 0x2dc4004891b02be 0x15143f3415f80da 0x57c50886290452)))) (q (q (q (w 0x3d40a8805f018a 0xf3c07d80f91a4a 0x264001828f068a 0x312c55b80cf01a2) (w 0x57e56d849b084e 0x3194012856f145d 0x341429589d50c52 0x6a411386151132)) (q (w 0x1b406880cf02be 0x3d40a8805f018a 0x3e456d8ab71a4a 0x126c2138c4b01f6) (w 0x33e001828f079e 0x18a406e83b50451 0x34120afc2851422 0x185463341cd8c2a))) (q (q (w 0x12b4656875f1382 0x2420e8ae10902 0x314067815f039a 0x3e455b815100be) (w 0x2b6c62580f501f6 0xa3c0368003084e 0x17e1e7849b1a4a 0x31c42898615129d)) (q (w 0x2e1403a8422818b 0x1d8c38e80c480eb 0x6442028075195a 0x120425684dd06fa) (w 0x312c07d80f915c2 0x126c692806d0006 0x119c22d844b079e 0xd1402f84650c36))))) (q (q (q (q (w 0x845a48c1280eb 0x126c007823e8043 0x119c03a8b210042 0x126c036805f08b6) (w 0x84468f806d1996 0x2dea02fc49b1a4a 0x186c6998b750646 0xfac35f837d0cd6)) (q (w 0x119457084810e9a 0x126c02f8a2515b6 0x2b8435f848100d6 0x119424d8c4b00da) (w 0x1ae02f8a2515b6 0x1d608c81f305ad 0x1864062c7b9171d 0x126c63a8ab70042))) (q (q (w 0x2c843a6866b00da 0x1ac3e4846700be 0x2adc0628020819f 0xf9c3e4846700da) (w 0x2c8463a80cf0c7e 0xcfc24d805f00d6 0x17e4fc879a8043 0xd241a0812b029d)) (q (w 0x26440f6817680d7 0xe344a940c595ee 0x119c1458b24819f 0x57e01083c6829f) (w 0x64640482ed103d 0x31629d82830189 0x1a410480350409 0xa1c338403582f2)))) (q (q (q (w 0x2422d8a8b0c52 0x73609c8d2682f3 0x7b661d8441033d 0x8c411c823b0ba5) (w 0xe54543813913ba 0x7b2114c4631182 0x180c4ee41ed8f26 0xe540f681390452)) (q (w 0xa142318a871182 0x33c0578c3283db 0xcfa057c53908c2 0x119c31340cf88ce) (w 0xdf420088f68453 0x1ec415830d0d82 0x13cc2df87831426 0x8ee52b833e8463))) (q (q (w 0x133a11fca63067d 0x8424d8adb012a 0x2540a8432388ce 0x98c06e80db1732) (w 0x18f42528a1e81b7 0x236c3b3863881bb 0x246a1a0c0dd059e 0x8dc46080db075e)) (q (w 0x1592059c0b3050a 0x36e570878d168e 0x10a21c6c65f1a39 0x21421d7c095093a) (w 0xed6260882905da 0x20f43fa8afd10a1 0xf3e414888b1106 0x10d44ae80a10fb1)))))) (q (q (q (q (q (w 0x3021f3ca41167e 0x26dc42640c196e6 0x199c4874413934a 0x11065268442883b) (w 0x2c0a0c8c1911009 0x10f2230c645154a 0x10f6034806506fa 0x1f5c3e78a6d0fa9)) (q (w 0x9fc58844958fca 0x2fe00780be893b 0x3fa007c00f01fd 0x20c21140118022) (w 0x22e04584228107 0x108a07dc0fb0845 0x2e421140918122 0x3de07b84228173))) (q (q (w 0x82079c0f30845 0x8dc34540ff9306 0x127e07b8d348847 0x2ea260c15f1939) (w 0x311c64040bb848e 0x1376036877e89b7 0x25ba1c5c4510715 0x10c41f3444d889a)) (q (w 0x21e001808687cf 0x168a091c2470245 0x197c32c402b8056 0x142609b85c089c3) (w 0xc7c34c84cd1429 0x14c41138997020e 0xc9e13c83268a87 0x7bc0df803d15c1)))) (q (q (q (w 0x162403a82d7004a 0x126c3e48adb1992 0xebc14580210646 0x119c314403d88ce) (w 0x6fe234873880eb 0xc9a2cecbb3184d 0x2e429243278b42 0x9e24680268b47)) (q (w 0x17a42d386990999 0x14bc20b822519f2 0x12f625e8cf28b73 0x28522ddc46514b9) (w 0x119c27f45c18a6a 0x174e09a80be8ba3 0x1ea04dc09b0dcd 0x1ee4b887830602))) (q (q (w 0x24622fec2850eed 0x4bc00845ad8b5a 0x4bc00746019966 0xe4c623412f8c02) (w 0x19864e289788c03 0x147a334c06d078d 0x26bc05c825f09ea 0x19b622d833e84bf)) (q (w 0x28da345c3ef16f5 0x27c21a468f85e2 0x26448544c38986 0x1a8e3ac8b448d23) (w 0x13cc50846a5936e 0x1f4413b88048d5f 0x122c4984277992a 0xd7a383ccc10186))))) (q (q (q (q (w 0x202440a88051a1e 0x1c4e08c82ae86bf 0x2fdc62683690855 0x13fc5d38c9a8e5b) (w 0xa343368ae68e73 0xd7e321835e8e93 0x1dde4028b951025 0x20523bfc8eb11c1)) (q (w 0x1dde40487eb0eee 0x1d2440c8c5f0c8d 0x64440487eb0eee 0x26a3a4c7d10c86) (w 0x20642d28c1d082e 0x1d2422d8ae71302 0x202c0d88457101e 0x1db43cb85030ef2))) (q (q (w 0x343c32181910fd6 0xa343e888051012 0x19a41af409b867e 0x9445c9409b8136) (w 0x9440f81911022 0x2642a485f30cca 0x134c29286290c4e 0x202c58f880f08b6)) (q (w 0xa3440a81850fa2 0x20143f588091a1e 0x207c32f8bd6804b 0x189c29f8819198e) (w 0x9423288130c52 0x201440a828d1012 0x2072012c33f0fd6 0x1ec440f84970cbe)))) (q (q (q (w 0x112c22f880f0362 0x1de43148625101a 0x6c440f41918a72 0x1f4440282519012) (w 0x52c20b838a892f 0x204440c84af0a7f 0x202c24b80030336 0x201440487d10322)) (q (w 0x15ec2488684892f 0x189c409865f103a 0x66c40c80031022 0x6b41248c1c8923) (w 0x1aac36286870196 0x123437887190e42 0x14d4248845b101a 0x20640a58457044e))) (q (q (w 0xe4001819b1022 0x1f4440481911016 0x32c04d881e8197 0x1fac0128497101e) (w 0xa3440288091a1e 0xc343284025981a 0x2ea04dc6570cb2 0x1ce421540bb82f6)) (q (w 0xe941ae83710f2a 0x12e432940cb9532 0x13143594191895e 0x1f423b847101d6) (w 0x6b607c88e68337 0x120c243840116f1 0x152a0d6c1ad11e2 0x121c3dc8b7917ba))))))) (q (q (q (q (q (q (w 0x2b0436180fb0846 0x92611b87a51422 0x22ca1d2c4651861 0x11de45588b70b36) (w 0x1246433859b10d1 0x200224bc5d71159 0x42456744c58f86 0x249a2a5c457095e)) (q (w 0x86a2bdcd2d0c2a 0x1a1210dc65f0042 0x18543e885d7844e 0x95a2f9ccc30c1e) (w 0x1f3c3f584f115ba 0x342a329c7ff0fde 0x194c2f986ab8c2a 0x1484061848b0992))) (q (q (w 0xc2c660830105be 0x2d4a264c65f09c2 0x132429c85f38c2a 0x2272264c3c70b32) (w 0x194e44c889b0b36 0x75c37546b38a72 0x204c06182570916 0x215444e888110ca)) (q (w 0x12b426486b31982 0x2e2c328830105be 0x13841858a170cbe 0x194a0ebc3c70b32) (w 0x75c29d84c98be6 0x224c013888483af 0x75a013c59b0b9e 0x15ec1e3865f047e)))) (q (q (q (w 0x19ec0f8806a83af 0x26fc471423f8ece 0x1f4440285f389a2 0xb7c30a86b39022) (w 0x8413b859909c2 0x9bc1d147398b1e 0x205c3fe88931062 0x20b43a98d2e8747)) (q (w 0x8439c888f0fbe 0x1ce62cc84e105be 0x75c29d87499836 0xca23bbc3c70af6) (w 0x1c7434389c7127a 0x89c2e087450e8e 0x2e7c114880904d6 0x197c3098615101a))) (q (q (w 0x12b42c78571082e 0x166427082df142e 0x14ec60d8777153a 0x1f1a2c7c3c70af6) (w 0xe1412981091506 0x1b544f886a10e3a 0xe1620b844f0da6 0x119c089809101ad)) (q (w 0x147c27a84f7067e 0x934125809902f6 0x167c11d826f070a 0x163c44d87f91026) (w 0x1ddc202801f05be 0x14e41be83f51836 0x20ac50b84ad0a76 0x15ec2cc84e10cbe))))) (q (q (q (q (w 0x75c10b8521078e 0x8ee1e380210a66 0x332a126c5fb09a1 0x8ee29c86e10476) (w 0xadc4d189f90ee5 0x18543fc8855118e 0x215442c8571070b 0x1e9c3c087068b1f)) (q (w 0x17d430a82911136 0x1b1436c86df00e2 0x330401086e70dca 0xca42ec838480e3) (w 0x14842c782b700e2 0x138416f8a17095a 0xf1c32f8cc10b32 0x1b7c03e847080e3))) (q (q (w 0x1d6c39e8149028a 0x202411384170b82 0x204465487bd0f2e 0x1c43b688170fd6) (w 0x189c0f1826b042e 0x332c10d845b0ece 0x8429080c30916 0x26c29d81d7095a)) (q (w 0x19445ab81fb0cbe 0x16642bd8a170476 0x1c629c86e1078e 0x34520ebc49110d5) (w 0x21da11dc5130b36 0x166c42b43858b9e 0x1322248c85b10b2 0x190c2bd407180e2)))) (q (q (q (w 0x144e52289288993 0x194a2c7c66b0519 0x1d4c5a8459f8c1a 0x20bc32887fb1106) (w 0x285c48b8303050e 0x224413584e105be 0x8ea2e0c7e10006 0x1bac43b871d08ca)) (q (w 0x285c25689a90c2e 0x188c22584e105be 0x197c31285c10922 0x1664038859f08ee) (w 0x2d4c2648ccb092e 0x20bc12688828477 0x2d4c11d80870136 0x11dc27082df0cbe))) (q (q (w 0xc44885990b3e 0x1f842648ccb092e 0x1c432f8623019e 0x332c24b859f08ee) (w 0x9c0eb40cf8992 0xc231846708d2 0x1c423b865f0c46 0x132466584970b3e)) (q (w 0xe2c2fc4027819e 0x18940eb8a77045e 0x285c25680710cbe 0x1f8c2cc859f08ee) (w 0x9c0d980031126 0x132424b80cf0b36 0x185c5a941b39996 0x188c0d98465070a)))))) (q (q (q (q (q (w 0x167c23b80710cbe 0x6ce66584c9092e 0x6cc48b82870745 0x197c3128003110a) (w 0x11dc27082df00e2 0x132424b85990b3e 0x9c66580cf0b36 0x9c5458218804f)) (q (w 0x11dc32f80cf0b36 0x132403884970b3e 0x197c31140279996 0x43c22d821a819f) (w 0x1c4013857b019e 0xfac345842a8367 0x6cc1e341d788b6 0x199c33588be8367))) (q (q (w 0x1c40d9833f1516 0xf1c3a481b38992 0x1c430a88a30d12 0x1ce41e342198992) (w 0x86440f8689101e 0x8660d984c900e2 0x86410dc28900e9 0x2cd445f421980e2)) (q (w 0x1c410c8b07050e 0x86619f80270992 0x1b32117c28500e9 0x33454c84f1011e) (w 0x105c35686f90e3a 0xe429a814b08ae 0x101428e40cd84fe 0x4e43128b7904b2)))) (q (q (q (w 0x285c270865f0622 0x9c2bd83c70477 0xac2126c59900e2 0x28e424586df13a2) (w 0x13bc31d863d0e2e 0x52c5248417056a 0x1b5c3a58823104a 0x14fc40242598d0e)) (q (w 0x209213fc8091016 0x1c24268882312ce 0x1f7c13f82590e42 0x306c3598615111e) (w 0x259c42842598896 0x96213fc8630fb6 0x180c27b81a30762 0x101469985790a3a))) (q (q (w 0x18941be826b00d2 0x197c25682df0272 0xc50b80cf09c2 0x6cc2bd824d078e) (w 0x16640388ccb004e 0x1fa406740278432 0x1c40138a230af6 0x1941be8bde804f)) (q (w 0x2d7c013407180d2 0x68e0668744804f 0x2de20d9c52918c1 0x9361558309060e) (w 0xf5a12cc6a30bcd 0xa262b3856b0806 0x15a2007c131001d 0x244214430783d2))))) (q (q (q (q (w 0x111c09b872c870b 0x14921d8c45b184e 0xd44003440381a2 0x18143e4858906da) (w 0x119c24d83af0646 0x16240a9436d89e6 0x54e2148427012a 0x10aa202c0070c09)) (q (w 0x284415884fb0106 0xb3c11b81d30f4a 0xed405e44638ece 0x16bc1778728817b) (w 0x2f432343b59162 0x24e40d640bd8c8a 0xa22234c0fb090e 0x10aa009c01309f6))) (q (q (w 0xf5404642898122 0x3c608e811901e2 0xda223bc9f30c71 0xdbe214842b06de) (w 0x120635f837d0901 0x12461b184ff0855 0x732138c27113c1 0xf5400341cd9a66)) (q (w 0x13261a0874c892f 0x13c63e48ae10b61 0x147c2218509088d 0x1ef2284c4f30726) (w 0x16c02287c70c2a 0x11c024805700b2 0x11e13c832e808b 0x109a024c10b025d)))) (q (q (q (w 0x5740ba405786c6 0x16e11b8b8280b3 0xcfa085c4f70511 0x1bf41e2415d829e) (w 0x19c126831c865f 0x18543d3424d80ca 0x7c403c431d8f2e 0x4bc22340798692)) (q (w 0x9942e982608693 0x21340d887d88a3b 0x229429488688a3f 0x6444284125824a) (w 0x14d607f83c68323 0x2a1229fc1b10fa1 0x11433b457b808a 0x136022804c8b37))) (q (q (w 0x1a022cfc0450d29 0x1a622d7c31d008a 0x1a722e0c045063a 0x23122e7c31d008a) (w 0x19d22e9c31d008a 0xc7433e45d9863a 0x11418e86da8beb 0x17ee18e86788bf3)) (q (w 0x1042000c31d0001 0xc743494411863a 0xc7402289f68ca7 0xc740228a5e8ceb) (w 0x1fe022807e8cef 0x89618e80450449 0xaa2eec31d0bb9 0x1140c5402b808a))))))))) (q (q (q (q (q (q (q (q (w 0x11418e80c88317 0xc7e18e831e8193 0x17618e804500b9 0x5b6022831d02d9) (w 0x150a266c0450999 0x16e22a1c045063a 0x1f22dcc31d008a 0x152a03ec045063a)) (q (w 0x66a2a5c31d008a 0x1c1a0cdc045063a 0x19fa18ec045063a 0x6143414045808a) (w 0x28422984ba8cf3 0x219c44188910fc2 0x1fe4193881288a7 0x2282193c89910aa))) (q (q (w 0x19e233ec89d00da 0x6a468b8a350b42 0x106e162841a8cf3 0x218a33fc6151131) (w 0x134197451f8a3e 0x2152197c34d07ee 0x3b42cd41b18362 0x121a076c149028a)) (q (w 0x3c402a414581f6 0xab457f83cd066e 0x5a424f40f181f2 0xe4409c80f90566) (w 0x1afa19bc00700ce 0x4e409b847d01e2 0x120a078c337000e 0x3c607c80f10f22)))) (q (q (q (w 0x34e06980d10855 0x2c5a07cc30919f9 0x301c0e98c4f03ee 0x346c1ea84f90d7e) (w 0x2de2078c4c101e2 0x226207cc23701f2 0x190c6448aa30d5e 0x47e04a811e8273)) (q (w 0x278a184c073103d 0x248a19bc3f907ee 0x244c31d83918946 0x17da1e6c33f0cc6) (w 0x64c2da43118622 0xf5637785d28327 0xfe63ff8527114d 0xfe61fc85310f11))) (q (q (w 0x20143e882511835 0x33b400480cf17d6 0x202c3f584651406 0x185440c852f0a62) (w 0x94619f852100da 0x1f7c33581b118ad 0x33b40c680cf105a 0x11f619f84651406)) (q (w 0x315c1c5800314b5 0xe2e42a81b10296 0xec062882d1266 0x22640a781930fbe) (w 0x11f44328529082e 0x18b433e80091836 0x11f619f852104a2 0x1d9438e86870bb9))))) (q (q (q (q (w 0x330409c8b450ec6 0x296c60d851308a2 0x16c414683b9111e 0x204c3c0803f0fbe) (w 0x1fe429588990c52 0x315c128862d0cfa 0x188c3358241019e 0x148419f898108ca)) (q (w 0x133a241c06d08fa 0x3843e28767023e 0x223c0cd84731136 0xad416184e70646) (w 0xca42198cc1027a 0xe0c56a841b065a 0x60438186df0d0e 0x1d9405280a702fa))) (q (q (w 0x2144a2875f0eba 0xef419f84b912ea 0xbb4316867d0f02 0x5f4057888082fb) (w 0x231c24180c70f0e 0x315c335826b0482 0x33c31186291132 0x1fe44c584650a56)) (q (w 0x19f4409847d1302 0xcfc44f806d04a2 0x18b4290860b077a 0x1ed447f417d878e) (w 0x2b1c24a419b8a32 0x13ba120ccc105ce 0x2b7c32d42518bca 0x203a161c37d16f2)))) (q (q (q (w 0x72a1bec8050a7e 0x2ec28c41cb98d2 0xdf440440bb842e 0x223c0da882c86fb) (w 0x6d4050879e836b 0x1eac3e843838fbe 0x120e1c186151022 0x1d7c43287031461)) (q (w 0x964322840d082e 0x223c3e08cc10272 0x33c2d88c57111a 0x2154036817d077a) (w 0xfc60d87df08a2 0x231c3fc833f045e 0x121e48b862d0cfa 0x1bac4b4824303a9))) (q (q (w 0x119443280cd0d8e 0x1f7c03687f9090e 0x19f448b8855045e 0x90e19f862d0c2a) (w 0x3160628c250075 0x13cc0138ca90d49 0x20443e08cc11422 0x119406785b118ae)) (q (w 0x1fac03782271016 0x206440487b10fa2 0xef460d82431026 0x31448b806d02fa) (w 0xcfc64e822f0f5e 0x2044259806e8487 0x20243e887eb1016 0x1e6a24ac8131032)))))) (q (q (q (q (q (w 0x1f043a28cc10272 0x231c432888f019a 0x19f442a87df0ff2 0x16c462b84950c2a) (w 0xee4545845b0cbe 0xef4062803f0486 0xcfc117806d0c5a 0x90e64e87af122e)) (q (w 0x3482240c49b0901 0x127e03486051742 0x130620b86f31349 0x146607084730a65) (w 0x149e5358099011a 0x38469b80ab0119 0x33040e5853308e6 0x18c436886df0a4e))) (q (q (w 0x1d7424587670c6a 0x8402184290ebe 0x13d4279809102ea 0x85c036860309ee) (w 0x315c19f814f08ce 0x18fc0fc87668157 0x215458787f889ef 0x342c27b8615056a)) (q (w 0x81469887690ade 0xe240038cc10176 0x1a1c219844f0dc2 0x1d94368870313e2) (w 0x10c1b8875f0ec2 0x332c10b80271a46 0x1b410d807504d6 0x33c62b8c1b0972)))) (q (q (q (w 0xcfc0a7805908ce 0x185419688088087 0x1cdc27685810bb6 0x2af409d859f027a) (w 0xc5c04c890507ba 0x1da40708cc1033a 0x11cc0f18c4f0876 0x1c0c36f89f10d0e)) (q (w 0x1d941b8848b0ece 0x18fc3af875d0ec2 0x2de44f480bd0a36 0x32942b585991742) (w 0x1364665862d0aca 0x1204021854d0a66 0x18140a7849f077a 0x315c60d84b90156))) (q (q (w 0x188c03a826b00da 0xcfc10d8467019e 0x1660be8c9d0486 0x2ee3188ad90b11) (w 0x181424f804300b2 0x5f460d84b90156 0x9ac311814f0486 0x119c0678c5700ea)) (q (w 0x10e19f8c9d0436 0x2d1c0688393088d 0x119c3188b610852 0x186202cc0af067e) (w 0x2441b48c55047a 0x18fc06884470726 0xcfc2338b610852 0x32440cd40d1815e))))) (q (q (q (q (w 0xda414480d302c6 0x18143a183a10726 0x1d9c29984b30156 0x16406884a30936) (w 0x9ac62b8043015e 0x86c03a80cf0c46 0x90c03683bd08ce 0x24ba021c33f193a)) (q (w 0x2ae54580090b1e 0xdf430a81b10fbd 0x85c32f866b18ae 0x2e0414640d39836) (w 0x248c24181f303de 0x18ec251849b0ece 0x9ac10b833f0c72 0x120c0f88b8082c7))) (q (q (w 0x85c19f849b0ece 0xd601a81b88337 0x120c0dcc4c902bd 0x18f40fb803502f6) (w 0xa340c981f50336 0x58c135821700da 0x34c31285bb0076 0xd619f80ab1836)) (q (w 0x64e3c0807d1135 0x18543b6807d102d 0x178c0fe82230326 0x5f4387873f157a) (w 0x6d426883328327 0x19f20cdc533042e 0x26940f7c8190c2a 0x1b840cd870513e2)))) (q (q (q (w 0xd407f8c210432 0x16ec01d81630ade 0x2ac60d80d30c4a 0x18b403682430086) (w 0xf1c64e817d067e 0x58e20b838a8087 0x7c6037846d0bad 0x7ce19f849b1991)) (q (w 0x1a5a0fac5bf12c5 0x39c05382f30242 0x315c1e6856f0326 0x12bc6108cc10c8a) (w 0x9dc10b84830a66 0x1c0c3af87090dae 0xcfc3358a570336 0x1aa090c3c701fe))) (q (q (w 0x2eac09480790672 0x105c0908331059a 0x188422d8c1b0dc2 0x295c3f98b5f03de) (w 0xcfc61080270cd6 0x1e3c1d1406b878e 0xe745278c1b0dc2 0xb7c17e8c5709fe)) (q (w 0x4a4115856f120e 0x2d7c0f780070662 0x295c61080ff0fe6 0x1e619f83c70cd6) (w 0x7bc09084170dc1 0x308401387f316be 0x662090c3c7067e 0x2d1c483842b174e))))))) (q (q (q (q (q (q (w 0xe4431c4193867e 0x64a0fec33f0c76 0x308448880790f52 0xcfc1e3866b14ae) (w 0x18f41b2892280f3 0x32dc27f823f085a 0x180c03c862100d6 0x241c52b853b0a72)) (q (w 0xcfc610866b03fa 0x1e60218537078e 0xc0404c867318ad 0xb6c130826505be) (w 0x188422d806b1836 0x14dc29d85390896 0xcfc1e380ff0a66 0x30ba035c0790086))) (q (q (w 0x1b5c16f8c57151a 0x2eac164822b13e2 0x48437087050e12 0x2d7c0f784310336) (w 0x295c61080ff0fe6 0x19ac0fe856f067e 0x2da090c217078e 0x9ac0908c1b0a16)) (q (w 0x1e403589211222 0x14e419f866b14ae 0x10c1e385370a76 0x2dec251842880d7) (w 0x315427a810b0122 0x14e4146833f0c0a 0x10c1e3806b0a76 0x1f440f8880880f3)))) (q (q (q (w 0x942085c8131016 0x115c0a5868508da 0x1f7c42a88c7082e 0x5f4085861510ca) (w 0x27e453d410b8fe6 0x1f7c42a82b50f36 0x15bc27185710c76 0xf1c0138d1f0216)) (q (w 0x42e3f98b5f03de 0x14e403c828511be 0x14cc03585370a76 0xcfc1e3861d042a) (w 0x46427f40798086 0x42c06e861906de 0x14cc1428c47046e 0x48619f83c7042a))) (q (q (w 0x1d3c2c485a905ad 0x64e19f80dd0682 0x219442a805f161d 0x20240198ca280bf) (w 0x1fcc02f86150ae2 0x305425184268067 0xad40198cc1160a 0x1b02019c3c7067e)) (q (w 0x43c1cb8071162e 0xc52038c603047a 0x2ffc1e98c1b0632 0x1c418e84ad095e) (w 0x742a98b9318ae 0x1c9436f8733123a 0x26dc39f873d0e76 0x18ec3b3856f03d6))))) (q (q (q (q (w 0x7bc0be80330c7a 0x14cc10887f316be 0x9c10b833f042a 0x48414681931a3e) (w 0x180c29d85390a6e 0xf1c035861d00f2 0x1f42019c043077a 0x2b5419680990d76)) (q (w 0x1d9436886871666 0x14cc5c987c10ebe 0xbb41138cc103e6 0xf1c313865f18ae) (w 0x2fe456b832c80e3 0x1d7c3b286d10d0e 0xdb4013407985da 0x1e45c986470a66))) (q (q (w 0x197c62b82ed067e 0x1d8a03cc3c70c4e 0x21943ef8b93019a 0x942d886150a66) (w 0x85c687807100f2 0x1fcc113801f067e 0x197c62b8b5f03de 0x1efa038c3c70c4e)) (q (w 0x52c66084ef0272 0x1f7c20b84570a26 0x14cc30a84b310ca 0xf1c19f85b1092a) (w 0x1e63f98b5f03de 0x2a845368a6f1251 0x5f412c81391982 0x3322066c615044e)))) (q (q (q (w 0xcfc24d80210d5e 0x13cc05d85648243 0x14cc12c8599004e 0x7b460d84170242) (w 0x197c62b807100f2 0xef419f80330c4e 0x84411383c702fa 0x7bc29d87f300d6)) (q (w 0x14e43708b5f0a6e 0x33424a40338086 0x42c1a0807b18ae 0x14ec3f983c708d6) (w 0x116c60d84670c36 0xcc20b806b0422 0x7bc29c86e1067e 0x1c60218b5f0a6e))) (q (q (w 0x1c41a085910049 0x6e4299810b095e 0x186c22d84671836 0xf1c03580330896) (w 0xcfc29c853b0a6e 0xce305889f0086 0x1162021c053036d 0x105c3aa406b89aa)) (q (w 0x394559832a80e3 0x16ac0c340798576 0x39c33b80e500fa 0x2ee1df83c302fa) (w 0x2ec23986dd191d 0x23fa05dc5f91382 0x2ed4415410b8b3a 0x137432f806d0586)))))) (q (q (q (q (q (w 0x4e616f8cfa8243 0x2d0207ec57101f9 0x1d7c4e08c3d0c2a 0x1b4019817d195a) (w 0x3274010888d18ae 0x66c48489b2830f 0x24440f78d1f1836 0x84036862d037e)) (q (w 0x1f20c9c33f08ca 0x60c60e82c505e2 0x215462c87df03aa 0x342c2b887811132) (w 0x30943f9876905b2 0xcc0be833f0336 0x18b403681ef004e 0x327401085331a3e))) (q (q (w 0x330409c831e836f 0x2b54066827902f6 0x316446387870306 0xc9c44c8855066a) (w 0xb6468585710f02 0x31c66887f30ed2 0x347c2998c1b036e 0x9c316817d03de)) (q (w 0x64c19f84650042 0x1d844f8875f0e06 0xcc65687650d0e 0x22340c38c9d00da) (w 0x33664e8c570042 0x226419a88dd0a09 0x9c30387690ae2 0x7bc19f845b0012)))) (q (q (q (w 0x4e668f862d00da 0x60c60e82c50fa5 0x215462c87df03aa 0x1da468585711132) (w 0x27c416c87650d0e 0x347c3f98cad0ec2 0x85c4e58cbe830f 0x27c409c81871222)) (q (w 0x32b43af87611382 0x1fcc1e083bf0966 0x5f40f78d1f0a66 0x1b4013862d0066) (w 0x116c0048c570042 0x33664e833f019a 0x19d209cc6750e75 0x1cfc39d8725003a))) (q (q (w 0x1b7c55e41878ed2 0xb943b787c70dca 0x22645b580bb0f0e 0x15c42a782b70f02) (w 0x1d9c0f181871a16 0x5f466080c30916 0x12b449680270066 0x197c085865103f6)) (q (w 0x347c1df83c1019a 0x1fcc11380210a66 0x1b40f7833f0012 0x18e20c9cc9d0c5a) (w 0x6de19f863b181e 0xabc15580110115 0x6dc4e489070016 0x1b404d830d041e))))) (q (q (q (q (w 0x135c26a86510042 0x2e19f865f0216 0x5f40c98ad3030d 0x42c2568009004e) (w 0x347c31681ef067e 0x122c66080210a66 0x33432f800b0186 0xa7a045cc9d00da)) (q (w 0x241c27089cf0412 0x6fc1e683031392 0x42c2a486510116 0xcc19f80091516) (w 0x3274066865f00da 0x29c0a181268117 0x18542e086770fa2 0x34bc2cd81c70392))) (q (q (w 0x7455e87a10aa6 0x1c8c36f87330dae 0x12bc0cd87010e12 0x306c10b83c3077e) (w 0x33040f78d1f0a66 0x2e7c11583010ade 0x18b40be833f079a 0xb7c010806d004e)) (q (w 0x22c09083f509ba 0x26e0198c9d019a 0x6343f983a70ed1 0x20545b186e10287) (w 0x61e19f88090fa2 0x1f7c5b1814310c9 0x61c30a889910aa 0x7bc2998c1b095e)))) (q (q (q (w 0x1d040384143867e 0x2aac4288863134a 0x1c6232844b10fe 0x9c316817d0285) (w 0xb7c32f802100da 0x3274066808b09ba 0x302a0c3c09b0066 0x66e65f81938efe)) (q (w 0x347c3f9826b042e 0x10e4665822914c6 0x2ec42a41c9867e 0x15dc25787811132) (w 0xad42458cc10ae2 0x347c2998c1b1a16 0x18ec31c81b703de 0x26c0e481870ade))) (q (q (w 0x197c04584dd05be 0x18b40198021019a 0x1602045cc9d00da 0x1e40f1859f0e6e) (w 0x14cc66087670296 0x18b40dc83410c72 0x9ec3c0856f0a9a 0xcfc61088550fbe)) (q (w 0x79c19740799026 0x270434385050836 0x3224323875f0eca 0x9ec03c865f18ae) (w 0x1e0440988550fbe 0x30842a6806d02fa 0xf7464e833f0116 0x34c6128b7e80f3)))))))) (q (q (q (q (q (q (w 0x1a1c60e87f30012 0x315c2d086470eca 0x1f44036833f0cbe 0x2ee63e831a8137) (w 0x85c60d87b10a45 0x171432a83110216 0x1d9c0f485690176 0x37431c8c990916)) (q (w 0x20243e8809b0682 0xef42b780790c2a 0x22c610806d0066 0x50a04dcc9d067e) (w 0xcfc2cc86550216 0x61e1838bec819b 0x21520dbcce51011 0x1fcc0db861504ae))) (q (q (w 0x2fc36c89b10dca 0x27a40b081dd0522 0x2fe15a8cc10382 0x15b427c83a50851) (w 0x4640348bfb017e 0x16242c5867b0586 0x33441581871392 0x18b4019817d077a)) (q (w 0xd040dc8c2100da 0xcfc64e808b01ba 0x244f8876880d3 0x168432381430ec2) (w 0x5f40dc806918ae 0x3084036862d0066 0x26c64e833f0116 0x1b8461280d280d3)))) (q (q (q (w 0x27c43b489a50012 0x315c2d086470ec2 0x5f404d80690cbe 0x327419f808b1842) (w 0x6dc30a807880d3 0x30840be87f30ed2 0x1d844f8833f0116 0x168432387650d0e)) (q (w 0x26e64e865f18ae 0x34c22a8c250dc1 0x315c04d80091836 0x26e64e833f0cbe) (w 0x16642d084e118ad 0x17ec02583c4817f 0x3a407385d30dde 0xfdc1a681ff02b2))) (q (q (w 0x141c28282910526 0x1d7c3ae89c10db2 0x30a41db404b82fa 0x1b84533839b1526) (w 0x7a45b182170ad6 0x1d9c40487d10a46 0x1e431c86150916 0x306c0a181330ade)) (q (w 0x19445bc80970932 0x196c5ff85c70b8a 0x12c3238c5709c2 0x14cc66082b50c32) (w 0x26c0dc834101ba 0x18b4019817d077a 0x22c610854d00da 0x327403480bf067e))))) (q (q (q (q (w 0xf9a025c033197e 0x115c13f406988a2 0xd341ea83c480f3 0x27c42828a9707ee) (w 0x19143af87611382 0x5f430a8815130a 0xa0c26d8486812f 0xdc4130861d0c3e)) (q (w 0x2704283850502f6 0x226464486450ebe 0x92429984b3012e 0x8dc3d28a3b0ece) (w 0xbc417782ed042e 0x5f4321822d0682 0xb7c2a6806d0066 0xcfc0458c210422))) (q (q (w 0xf741e24097993a 0xd3446386ef19ea 0xcdc4f1818d0ba6 0x9ec0a584510dc2) (w 0x204c44c87df16c6 0x12b42cc854d02fa 0xb9417180dd056a 0x308410883411982)) (q (w 0x13842e386511836 0x315c16f865f0cb6 0x22c19f804b012e 0x33d204dc033193a) (w 0xb4c1e282270afa 0xd340c686ef0fe6 0xcdc4f186e10ba6 0x20540a5845116c6)))) (q (q (q (w 0x306c04d86150fa2 0xad432882e305ca 0x16642e384ad1982 0x138432d834101ba) (w 0x84404b8c570cbe 0xcc0be804b05be 0x32740458c210a9a 0x1b431681ef067e)) (q (w 0x115433f404b993a 0x197c62b809716fe 0x33445898c1b0dc2 0x332c19f84670012) (w 0xcc64e804b00da 0xd7c30a83268137 0x38c09340bf842e 0x1342d780a3027e))) (q (q (w 0x1bf460d87b10002 0xd341e2857f12f6 0x2a5c4db837107ee 0x27044f8850502fe) (w 0x191c3af87610eca 0x1db440a8985076a 0x60be833f0c2a 0x26dc0c181e7063d)) (q (w 0x27c434385070bce 0x1d7c3b087651382 0x226464482790c8e 0x2fc00087811026) (w 0x15340be8c57012e 0x84404d87f3044e 0xcfc0458c210066 0x3274036804b1996)))))) (w 0x3 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17047724107),(1,2089179),(2,732891939054790170753278222374),(3,13020651699),(4,1139547609352544425),(5,9408979025202498953403),(6,140204444549336),(7,981889733067243675),(8,981891931754954907),(9,8707921668563799457955),(10,1148554809681027273),(11,446467747149266606470211996186833167122465),(14,195720318353413),(15,13423149193),(16,139104932937947),(17,11544101029),(18,864791195288797236),(19,136905305702511),(20,225324432140012057319794999319),(21,3991987215448883033055079640190167665730535428),(22,41376886855392946000521438505370574997),(23,6490866307219403400784975361441851),(24,873798943896756375),(25,1892427),(26,76473745614136122686226584),(27,1062978719441445059),(29,13423018121),(30,626472923591306706336095740057),(31,11275534473),(32,34156213174257080894832713),(33,138553297944749),(34,188186230407953749620159610884),(35,96716463916145034140131360),(36,77379296105051598582145175),(37,16979787851),(42,13691617436),(43,990910679573143747),(44,636377653938322115420516458649),(45,869297544769233062),(46,465523227389857536287581480735079500234756),(47,4056957323861632809017453853466665),(48,9445872497405590020283),(49,5192913425218427386431338930569368),(52,846820507485345317393741307929),(53,1148536116775346377),(54,16980582641),(55,34155881069794665024528409),(56,2776739539500667988202850841962008036644667467),(57,14094177265705657548852),(58,1121523864859771033),(59,105563922088088),(60,58490372745425529627051004372560977945),(61,9445881512852389839031),(62,264946674236686412472698241028),(63,427446162526816703371998468560919648854020),(64,136903627808937),(65,106663500800149),(66,4685896368825018261526),(67,633902378470248627224138178743),(68,76169411041232687958540437),(69,16980459595),(70,7158138430403755819156),(72,959373384130699413),(73,959373384130732181),(77,16979927115),(84,10625612834976808796184),(85,76473745614127328002490520),(86,873798943896707223),(87,1121523315238314137),(89,5050854846393859201897285475958937),(90,1153061708313125023),(91,626462949805720937454579925144),(92,968380584794800279),(93,628946084324729658112633946286),(94,115460459517489109137350766),(95,72544035543942852164706417),(96,1017931175744962711),(97,77380587588830132409204922),(98,75264155626140057224888472),(100,275402446795499807081826725030768659699757971224625156),(101,3657616252251364802374689303518136850146598920),(103,1148557009912398040),(104,5132066195198583480570857867649177),(105,9482766001495994712216),(109,623994324130717185556929380549),(110,1153060608600088764),(118,222852179060216033545761734660),(120,120410818961567),(121,873801142919995547),(123,873801142920011931),(124,70729761348287922366070938),(125,986394983572717723),(126,7261682063566814304828549248163941),(127,139104932815041),(128,76472601789873624123146395),(131,11806208975238511067165),(132,12987016786332302778397),(133,9445881520548367491285),(135,9408979025202297626811),(137,972894630386606238),(138,8117553797862008225887),(143,66498779238544706291056793),(144,77078356174458872433131726),(145,6511270041899372307519077395922999),(146,7464521016093318549056308430864490),(148,9335174003719872667816),(150,42207857223901415029383594971591737448),(151,119857237680279),(156,7484481523201054326312723708076036),(160,27506272422468054115672089),(162,8117553791814291906722),(163,12986931216290182045721),(166,1085496718316355754),(167,1121523315103834265),(168,105563922088092),(169,626468692387845065625761702041),(170,105563922071704),(173,8560118009301235474568),(174,136904701190297),(175,16712024283),(177,529896369422898828311961985049),(180,11946778787),(181,71032730672951778725888163),(182,188186835202940982906828505092),(183,11437373174605322559519),(184,1540281106246066246),(185,1720444884227678255),(186,11275640994),(187,11544076450),(188,76775977105069128298438825),(191,13208364209916566904867),(197,573052621612070509750892654811606459629572),(198,1153058408100339881),(199,9445872496306011209884),(200,117660629852224),(201,34156102471249898267664425),(202,1121499123834806441),(203,9408686257138100986029),(204,106664641708181),(205,69517404073921084651921449),(206,1144019870952112191),(207,1040435979809480854),(209,111531265681371836065325081),(210,1035923583082487970),(211,1035927981531652258),(213,117658147291287),(214,8117553784117240676506),(215,14094393462682865885246),(216,7084121736438564184089),(217,4169459613248527196233),(218,12618554831201859567703),(221,574473698252265855907775398024),(222,864783495015604273),(223,1139547608412856473),(228,77380440014877543403561022),(229,71333560175305834697695396),(230,1044962122311393471),(231,846779545894019226),(234,96722920871109212194504764),(235,9187500984034565619860),(237,1058449279075770522),(240,12885426229),(242,13577312605488242360365),(246,1121523315238166681),(247,136905304801392),(250,631420452950751891107704324258),(256,11806208974138999431207),(257,38387564200845929960104009),(264,1572928),(267,1490998),(269,1121523864859844761),(270,111225861386504544165683241),(272,140203773485214),(274,279798025736176287515788148740),(276,1153058408100200601),(277,1148557009912078523),(278,105565599555647),(279,1121523864859762841),(280,633902377806125297176281530536),(281,1080969475564880040),(282,131955422757064),(285,77078356174461071590744247),(287,633901773416957429610569990296),(288,6490965342422693805181001135562805),(292,1058466873409495223),(294,76773873942032803291283615),(297,1540279456911253535),(298,13614206093635862962250),(301,633900564601858812921152864424),(303,71939609631215274062962839),(312,38386863026392951834222614),(314,14094370921041806483550),(315,100065759141929),(319,7139938079275577347052124557213782),(350,900825488791502881),(352,1544786355140821024),(353,1153061706702373022),(355,17249067257),(357,112163139592379),(361,105564391800889),(362,72544183117865198157201449),(373,579413671530262612657850040474),(379,172882219972599780439262411908601348694081),(386,9445881505703886594222),(388,14094456492185048825908),(392,140201558532279),(393,9408979025202566193367),(396,1121514519010992287),(401,9335174018015067340953),(402,911158025053409130018987515937),(408,1139547610761666747),(415,212),(416,1153060608600088763),(418,1153060609539662011),(420,8043753311867665350811),(421,38386863175029883291574331),(429,909835989534924979),(431,72544035543942852164706356),(436,112163609419970),(437,9335115478916895801557),(441,12617996333166656823363),(445,38387564200831634161197094),(446,7896071254741902942260),(449,539796868861478871686422388774),(450,8117540287062723543193),(454,631425893781194104570113491112),(459,1153061707843354811),(460,1035945575462789314),(462,819753549076562071),(469,9187451444438664585364),(470,338959789466915542880078902795948510199972),(471,986407079945412761),(472,616559127186155482906608713880),(473,1144028117692047542),(476,75264487748615772428640392),(477,16912678936),(483,252),(486,140204713017537),(487,5111736737222907958637723760074838),(492,1153061707239088311),(495,1585318751787130912),(496,5192893617573557370555400063418538),(499,846820507485345317393741316183),(501,1121517267924459668),(502,129205704016054),(508,1080990365681262693),(509,8744747601617900372123),(511,8781708649256885739690),(513,5050889508714959228579277362634901),(514,15168192699),(519,12101532534548770398216),(520,34155142983842989261160452),(521,911184322289079305327239561257),(522,12987079847172446527565),(524,616563660731806546457431105687),(526,1148554808674230455),(527,85),(529,1058448729051619482),(539,4868357730335400604925356241780823),(540,1153058408100077721),(542,1148547111958536367),(544,9408812373322172489902),(546,69521204589664904475590806),(550,572004987136688190),(553,4665494015381923354936838212862007),(558,990910129816936596),(560,115461271246285946663985246),(561,626468692424738553773247914167),(564,626468692387858565978746405026),(567,871543943316603068510611136537),(571,1153060608600146107),(573,4685981958111746515017),(574,139104932405353),(575,7527140881267734954138),(578,1121528812662235329),(580,8781708644858771955875),(584,7969952817077162311832),(586,594277112693713942223055216692),(587,1058466322579939507),(588,122609909481623),(590,732894659248564759864371609625),(592,4169459615997910245449),(595,9408708773487305867414),(597,83569595129889),(603,9408960980014240940182),(605,4685968440714922221590),(606,12987079833428081254431),(607,12618036867212637823055),(608,279807698323500490395237417033),(609,12617982822367774367769),(610,16912810024),(611,4685981949864469717065),(613,16913399920),(614,14315182367886666858500),(615,1139539913106489500),(616,1540281106178695193),(617,616563660768709048951132160152),(620,139652943790294),(621,8670942610373790417079),(622,77078356174458872433131710),(624,1148557009912447166),(625,1053952271551668296),(632,9335038908376978882712),(639,107212853936277),(640,1148554809949479105),(644,8671010164919097647270),(646,13577312605488510967881),(649,4685882858026404585497),(650,77077839584549566758051999),(651,1067474072463122637),(652,1558365328240263260),(654,64684320575458385446854808),(655,64684910911786844529688631),(658,75264118741675603815604374),(662,1080973873006846055),(665,1785946),(666,16711901377),(670,132507192090782),(673,33618105931666944952287266946092745903124066410500),(675,71335294344902343807885467),(677,479136349816036518173668291441835118895108),(686,10200981528),(697,138554573144173),(700,9445881497456609804470),(701,255039224581425708654999519236),(705,9408915964910835785879),(706,132507057873052),(707,8892402629447102455981),(708,139104127639708),(710,1148554810352271576),(711,77682819084239245764001944),(713,1071985916682657955),(714,1080994218401947820),(717,1747438439814627332),(721,5050889508714959228579277966860450),(726,13208440771110232514633),(732,500916747894216876435001891181195474206724),(733,1153058409308397769),(734,9408961006404600709278),(737,6490965355116636272063490575269944),(742,1144046262788374758),(743,217708537167902),(744,9187455946937571967125),(746,5152326320067512005339270947733616),(748,1751936541212688388),(760,4868347821978718897564501338996792),(761,3357699268671338635289),(762,1787965338231652356),(766,1121523314298642585),(767,13208377724013984276553),(768,1040449724778733747),(771,1139547609352380569),(772,314470926191656340004492754985),(775,12885729344),(789,9445854480807251943593),(791,1071985917353828522),(795,8634080632029593223327),(805,14093884489946221781051),(808,140202699579566),(809,23576414872910430543773720),(816,1400689308939542583),(820,2040049),(822,16711885015),(823,4685882870672667492414),(827,225328059175747842285173432324),(828,326709291889910627465090405099970954190889),(829,15906611389),(830,136897520074852),(831,15435874357),(835,3547457),(838,11806208973589176557600),(839,210015244263455),(840,968391031362478103),(845,8670987641972017627331),(847,628939434310033248108870303766),(851,616563659809334222686961025174),(852,26598581893041405328302085),(853,131957099700325),(855,129208119943351),(856,3186971),(857,65893172468435096575606836),(858,3514715),(859,4685968426419324624922),(860,2892123),(865,8670969634721742938274),(866,3449129),(868,3416373),(869,3449141),(871,125736255201705019729969207),(872,3449143),(875,3547447),(876,3416379),(879,3416411),(880,1638472),(886,1053968769662468258),(888,106394327464068236750585908),(890,3449161),(891,3481929),(893,1148549312391405783),(895,28412966787180675734102041),(897,3449175),(901,75263639117310942233673896),(902,140201558532283),(904,9408807852129016660127),(905,7010605014608973611157),(910,3514721),(911,1148554808472821913),(914,3449189),(915,108505261770028966407053353),(917,4685981958109867327550),(920,2974017),(921,3416427),(922,4685968450062046019646),(928,3023201),(933,11437373172956055117849),(936,38387564232361230203314217),(939,131406606549150),(940,3137905),(947,139103053717676),(949,34155954726159423440871465),(951,11806208974138462511129),(952,77380661375806427918680254),(956,1121523315104096440),(957,314470926191660845254394208311),(961,1153061708111863998),(965,1148554810150625467),(966,76171182144862936817508547),(968,14832853205),(970,118761551593629),(972,9298140916629932441796),(973,13577312605486161862697),(974,65289853509026811628535944),(978,15772180658),(982,1724930340504166426),(983,15503646883),(984,14362075188),(985,1720444882952609847),(987,1153061708111732919),(988,120960977592474),(994,9335110958272690364570),(995,30226023524740091458338844),(997,9445881506254179254430),(998,12684951717),(1017,1376296),(1037,981902375034585183),(1045,140754603065503),(1058,7379562422875380580415),(1078,869298094726373530),(1081,14363033686),(1094,139652608213087),(1099,119861129764959),(1120,972895730301067417),(1121,1071986469458452675),(1123,864783495015989297),(1124,8670969634171584471212),(1126,14093884491596093153335),(1131,1062978719374139562),(1132,13208377722364784074790),(1133,1139541013624758459),(1135,15772475570),(1140,3481959),(1144,846779546229661850),(1151,1121518367436087446),(1152,968391031363518614),(1153,434181),(1154,5),(1155,131957302050973),(1159,1153058408301600951),(1160,1139547609419489463),(1163,1139547610493231287),(1166,3383679),(1167,15385093524711979917386),(1168,1139547609419489464),(1170,12617996332615961337881),(1174,1153058408234655928),(1175,1121523864994226360),(1177,1139547610426122409),(1179,869297544769233046),(1186,4685896368825085386790),(1194,1153061707843354831),(1197,1148521271623344282),(1202,71939794188723605458084010),(1211,1148554810352296158),(1212,1720444882482847799),(1214,1153061707239137463),(1215,126457260343401),(1216,131954818482281),(1218,1080990362929848372),(1220,1035945569623547990),(1223,9445872496305608679618),(1227,11806208971939909074975),(1229,4685968424769855873062),(1234,13577312605488510992457),(1245,93091014622876103306715156),(1248,3449191),(1249,14130777979743512600646),(1251,12987016786332638437449),(1252,1121526613773295805),(1253,13208364209916567019561),(1254,72241988714110318246510746),(1259,1736788),(1260,111225344864161332093001769),(1263,1148557008100139191),(1265,33249297426092078463115334),(1266,33249297426092078463115337),(1271,99136086640991242619002948),(1272,3481969),(1279,9187518984687434784937),(1280,2941271),(1281,1121515067961434281),(1285,1121528813870317761),(1286,1148554808674230456),(1288,15168135351),(1289,1153061708111864030),(1291,1148557009912447198),(1296,968380583385440407),(1309,9335110951675620638893),(1315,138552223989949),(1316,11806208975238779543577),(1322,1270046982970499095),(1323,1153058408100274329),(1325,119861129543775),(1326,1153058409308422345),(1329,1153058408100192409),(1333,11437553315291949621270),(1334,96718234826099056934559785),(1335,3137857),(1336,38386604799001366425411609),(1341,11806425149670160670745),(1343,96718234826099057001693225),(1344,1585318751585804361),(1347,999917878961954969),(1348,999917329071923353),(1349,1153058409375523029),(1351,1121514519010205719),(1353,8670992119180412764308),(1355,13577312605488242532429),(1359,9445854468156089352216),(1362,115461271246285942704291899),(1364,12617996333166656446483),(1365,1121515618521759768),(1368,2629947),(1370,990909029164490907),(1371,10403119253),(1374,1558297154224087069),(1375,15772115107),(1376,15772082339),(1377,1144036915529965726),(1378,11806208975238712434713),(1382,128106796474565),(1386,96718751551107552183230505),(1392,13624737989),(1396,38387564160299237716172841),(1398,1080967826297438376),(1399,85772108750997),(1405,1148521271623344298),(1408,990912328102273181),(1415,96718234826097957422948393),(1418,1153058408234295449),(1428,9372022455321329320094),(1431,69520023853916902279889046),(1435,1540281106246066198),(1438,9408879931715770310831),(1441,1080969476370210990),(1442,1720444884026613847),(1443,130305551278274),(1446,995399983804268701),(1447,594280739175997867031116873780),(1450,594281948913537227862619914292),(1451,1148557008704118959),(1455,125),(1456,1121517267924459716),(1458,3137883),(1459,9187320822454331687062),(1462,13355951676603929239626),(1466,130307363242181),(1467,34156102471267492534231065),(1468,13825851550),(1469,124808261599429),(1474,15503679651),(1481,1720444882751332407),(1485,111225861386504544165945392),(1487,1148554808472903833),(1491,89620667891861),(1492,1720444884228071511),(1495,4868357721268161746860063698231390),(1498,8855513644349823500479),(1501,1153061708111732943),(1502,1153061708111470767),(1503,1076482920313839767),(1505,39881586526905183903981361512636465222),(1506,9335124487216131555484),(1514,109416273132223097295503434),(1516,2064436),(1517,1022438076189417667),(1520,130857387475107),(1527,12685107373),(1528,986405430141468826),(1530,1540287703718486089),(1533,932350688801276086),(1535,140754602672223),(1536,12684927138),(1538,1540287703517159497),(1539,121510733455532),(1545,9335133493865227976861),(1546,139101912670395),(1548,16913186902),(1549,1753174),(1550,11806425149670294888473),(1551,8634040058946050105430),(1552,1139547610694721729),(1554,1121513418693992617),(1555,1121518367436087494),(1563,8523364145386782736542),(1564,3023211),(1566,886435798775245886820830740580),(1570,16913317990),(1575,8707921672961711890605),(1579,2080894),(1583,14130714902957698392089),(1586,117656267817055),(1589,16107044917),(1592,76775645036653104183443508),(1597,1135039063399309484),(1598,1144046262788341919),(1601,15839494332),(1602,279807698323495990642088534057),(1607,11584848046354197815322),(1612,8707921659766834151599),(1614,248),(1615,1121528812796190873),(1617,111228259710937055728861236),(1618,1062978719843958959),(1619,106663500767381),(1620,128650444644404),(1622,14094393464882962882654),(1627,15168192695),(1628,1445725306756800571),(1630,15435874405),(1631,1884262),(1632,1523770),(1634,8523251547150365376687),(1637,1966192),(1639,111225344864161881983033385),(1641,83567246254135),(1644,38386604799001366358302745),(1645,7896030720696392024215),(1649,886423103283045288725422334016),(1651,130871828292424512047579177),(1652,8781708649257691013290),(1654,136902687924377),(1658,2292184664666115886695801392857120),(1659,13208364209916567281731),(1662,70729171052474814881349786),(1666,628946084140262217374934302820),(1669,131957099700276),(1671,92363339276343),(1672,4746653350452132546393497867395127),(1679,1917034),(1682,1139547609687924923),(1685,8855193820048548208680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1866985 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85c5a7876b0cfd 0x3745318cc1056a 0x332c000865f0682 0xcfc610821100da) (w 0x22c025809b0fe6 0x61e38033193a 0x31142b987271395 0x2b341d840338996)) (q (w 0x1064292404b87de 0x22e0b28604809b 0xc4204bc2390a39 0x7ba04dc0bb0b8a) (w 0x1fcc37082110ea2 0x1ecc5478a6a8147 0xb601685248177 0x1a41f3844f0fb1))) (q (q (w 0x3363358a5680d3 0x9ac3f982f50335 0x63410b81ef1a3e 0x2444335892114ba) (w 0x1b4316833f08ca 0x71c0e2807c81c7 0x2af435c814680fb 0x49e1ad800681d3)) (q (w 0x196a09fc2c117e9 0x26e5de86570136 0x194421f8213096d 0x277c48784e10ee2) (w 0x1e0a0a1c06d0602 0x26a0a3ca13039a 0x17fa04dc3d912ee 0x1d640b941619382)))) (q (q (q (w 0x166432b4165843a 0x2d843ca84a882e7 0xa2c03a417d88b6 0x3163d780c48307) (w 0xb65b0802d07d5 0x61e3478a6f132d 0x24dc17c804910d9 0x241c0c740498502)) (q (w 0x744009418f8c76 0x4e25187670936 0x126c60a8101039d 0x1a6a080c4a30ece) (w 0x125c0d6419b871e 0x126c26780f51602 0x104c4d287f081eb 0x6de1cb888c835b))) (q (q (w 0x12bc62b80030a65 0x439a41b98972 0x7360dc8882838b 0x73e032830f19f9) (w 0x19445bc80b111fd 0x31ec2b28ca50b8a 0x5f45b0805307ca 0x13411040538006)) (q (w 0x242026c05301b6 0x1340eb84f909f6 0x19442878c26809b 0xd0a029c5cb1516) (w 0xa1c2a440db95da 0x15a20bec92d1516 0x270c32241d187ae 0x2a1c46084ad06e2))))) (q (q (q (q (w 0x7763308a6a83af 0x79e2d381811335 0x1261a282cd0091 0x7a62a4807b0185) (w 0x16c49b8409177d 0x1e2c333828107b2 0xe5412f844880b7 0x180422441f18622)) (q (w 0x160c5bc85150e22 0x19420f9c5c90b96 0x6d444041fb967a 0x15e405a85bc83fb) (w 0x3c15840b58cca 0x2a2457788fe801f 0x1f2c4be420587d6 0x83e00084708413))) (q (q (w 0x126c07a8633006d 0x1de42c785ba806f 0x84e2bc812081eb 0x11a20a3c4f3028d) (w 0xd0424d8037000e 0xd9c0498054806f 0x5aa10ac4270852 0x15c10a416b847a)) (q (w 0x129c09b820880af 0x73a09bc3010cc6 0xffc24441338266 0x13ec46f8be102ce) (w 0x31f426f41678b7e 0x129408041cf8812 0x2d5c4aa83048203 0x2d5c32842098cc6)))) (q (q (q (w 0x25940e98766842b 0x176210cc3410c62 0x3b4266829502b2 0x3b62be857f0292) (w 0x323a0a4c76700ad 0x876170868d1562 0x12b40108abf0d85 0x26241368cf48447)) (q (w 0x6443d8877d044a 0x1cc41954225910e 0x21ec43c8bd504da 0x8945b0884f101a) (w 0x85c15a8c1507e2 0xe5c0b9856f05be 0x18e45ff83d90c7a 0x12c462b865f08ee))) (q (q (w 0x123425984b508da 0x88c2998493091e 0x349425684e50372 0x15220b9c06d0916) (w 0x10bc06780d50f3a 0x197c036822908ce 0x18e32f806d00c6 0x3565d384ff0dd9)) (q (w 0x88e225861516a9 0x215c3f086ff1105 0x88c21b8880844b 0x354217844b044a) (w 0x5cc031818d0872 0x101c1f8833f0216 0xad460a829705be 0x2ed41fe8907042e)))))) (q (q (q (q (q (w 0xf6431e83970cb6 0x197c50b84770c72 0x18e036848b1a4a 0x188c14184651301) (w 0x6b20b9c5210c4a 0x10ba111c76113e2 0x89623285bb01aa 0x35606280d50859)) (q (w 0x28445bd8365168d 0x2d1460d423996c2 0x31c211ec02718ae 0x53c121cc3d0c2a) (w 0x8e40368c5704a3 0x90e062824284af 0x1d7c11189c104ae 0x315c6928239047a))) (q (q (w 0x315a11cc06d004e 0x270400482510486 0x315c692875f0446 0x8f2121c06d004e) (w 0x18fc1688243040a 0x18b40f7806d0472 0x2afc2d1420580da 0x8e611b87a516c2)) (q (w 0x2612121c06d1995 0x306a128c5a10cfe 0x32fc322875f02c2 0x223412182510dc2) (w 0x1b423586af0472 0x18e245806318ae 0x21e036865f010d 0x89412180d50445)))) (q (q (q (w 0x18e4030856f120e 0x5cc5318027046e 0x1b462b8049195a 0x3560108087111a) (w 0x7ac158824d0021 0xb3c302863b09fa 0x3543b384a50202 0x21c01082370092)) (q (w 0x179c0de8d0a8023 0x8bc66585210bbe 0x8d42328a030922 0x23c407c840b081a) (w 0x13f41ab83590a32 0x129425181010c0a 0x9c11b848b0c6a 0x1b7c33584d90b9a))) (q (q (w 0x32b43b089f10eba 0x22340368c570022 0x10b2008c021010e 0xd4c06ac4270ba2) (w 0x3c15541738c0a 0x49461287fc801f 0x216445788a5199e 0x15bc00781c10aa6)) (q (w 0x9c01082370c7e 0x6c122412580da 0x280455440198032 0x71c0ff80eb11b2) (w 0x6e4f183810f8e 0x3ae295847d0fe5 0x33b446380470ff1 0x6c22884e70fbe))))) (q (q (q (q (w 0x1ac40d986e101d6 0x11e423881050b36 0x296c2ba85550aee 0x430a8d1f0aa2) (w 0x1b7c190806d004e 0x8429984310e66 0x11e33580488037 0x12632f8477010d)) (q (w 0x13e405c844509b5 0x56a075ca11157e 0xf62082c2cf1686 0x19407c415b8cbe) (w 0x1bc443406780ce 0x214444087f510c6 0x1be299869f0976 0x3e601382230479))) (q (q (w 0x19f444c852b0ff1 0x6ce1e3806d07f2 0x492045c2370115 0x11c036863f120e) (w 0x49619f82370202 0x332a0b4c23702d1 0xb7c16a827914fe 0x49415a81690566)) (q (w 0x1d9439989f10d0e 0x8dc656875d0ec2 0xf1c023806d18ae 0x76c3e6816a82d3) (w 0x5a6045816909f6 0x9a20e0c2751959 0x8dc168829b025e 0x13ec011816a838f)))) (q (q (q (w 0x40431f81250b16 0x1d74399833f046e 0x1fca011c76113e2 0x70401181c702d2) (w 0x22c1e38c5700da 0x12cc1e380470422 0x30f2011cc570a66 0xcfc013820501fa)) (q (w 0x2b041e3806d18ae 0x332c3af85211382 0x136404b81c1045e 0x246128283111a) (w 0x1b42998c570046 0xcfc11b83c70202 0x8ca011cb850116 0x162c0e981f90396))) (q (q (w 0x2cc008408b859e 0x22c27e81730922 0x11940ba8149009e 0x1814023806d184a) (w 0x109a04bc33f046e 0x13f41a984d30022 0x2ce19f82370c0a 0x1fbc3fa8a710f9d)) (q (w 0x1a1c37881d51376 0x1d8c3b286cb0e3a 0xad416f81af0ebe 0x329c21184cf0d4e) (w 0x18c0478ab70126 0x3ac3b384d90852 0xb4c05987a50116 0x8dc0ba8549045e))))))) (q (q (q (q (q (q (w 0x11c036853318ae 0xf1c0118097067e 0x220c53887e08117 0x1c7428386f110ae) (w 0x1d7c3b185991382 0xa640bd81af0c5e 0x1a9c5b382b505be 0x109c0498ca7099e)) (q (w 0x25c023806d0852 0x18a429081950012 0xcfc11b87a50506 0x128c5bd84628167) (w 0x10a404880b281d7 0x315c3d2806301d6 0x25c11b86050a66 0xf1c00484d90046))) (q (q (w 0x2f6a031c33f0116 0x2403184fd0022 0x8dc01186050116 0x304a031c3c7067e) (w 0x13f4008817305a2 0xcfc11b860500da 0x1b40ca81048023 0xfa4205408b808e)) (q (w 0x2de421685990792 0xc4653806f0846 0x22c59780990356 0x11c0368c57182a) (w 0xec26c888d0896 0xd0430d861f08ce 0x8dc00887a50732 0x116c1e38023012e)))) (q (q (q (w 0x10b2018c33f00c6 0x133c31f809316ea 0x1e9404b86050062 0x8c031845b0022) (w 0xc619f83c7046e 0xb7c07087ad035d 0x1d9c0e98a3b0562 0xd04018848b0c6a)) (q (w 0x18c22d888d0022 0x14cc62b833f046e 0x4601183c700da 0x29541ed86b10b35) (w 0x241427584e90206 0x11c4239871d0976 0x12cc5a287630d6a 0x1f8c30487de8063))) (q (q (w 0x18e3eb87cf1996 0x23fc22386371585 0x114460d806f8172 0x8c30284f50896) (w 0x9c0628063046e 0x11c19f80110d5e 0xa3c62b83c700da 0x1abc22d806e8117)) (q (w 0x8c302801109ea 0xc2037c33f046e 0x315c299828f0116 0x306c3b381e30916) (w 0x44357802700de 0xc61e3806d067e 0x2b4048846701b1 0x19c0a88031050a))))) (q (q (q (q (w 0x1d7436f847301c2 0x14cc62b8c1b168a 0x8c30284f5008e 0x443578027046e) (w 0x122c037888d00da 0xc61e3833f094a 0xe12033c14f0189 0xa6c131409188ce)) (q (w 0x1845ba861f0c7e 0x10a4216808d08ca 0x23619f82370c0a 0x75453889bb0fdd) (w 0x8142b7863f056a 0x315c11b826305be 0x260402382d30d5e 0x25e19f806700da))) (q (q (w 0x18e42b780f91995 0x260424a80970c3e 0x1d7c36584d908ca 0x18c5a287650d0e) (w 0x264046808f051e 0x306c048808b0976 0x9c62b804700de 0xc4299806d0d5e)) (q (w 0x181400884f500ce 0xf1c011833f046e 0x8144dd8d2a80c7 0x7540a48981092a) (w 0x136415a82cf0b86 0x1d94343875f0d96 0x23404782d3168a 0x24404584bb0132)))) (q (q (q (w 0x315c023806f1836 0x14cc03686af004e 0x18c11b860509ea 0x4403380310046) (w 0xbaa023c3c7067e 0x18fc15882ad03d6 0x2640468ab7008e 0xc4048808b0976)) (q (w 0x13d4013806f1836 0x8c30280110d5e 0x8dc62b83c700da 0x18da008c533067e) (w 0x17243ab8499033e 0x56c024834100a6 0xc2c19f865f09c2 0xb72011c011078e))) (q (q (w 0x4041e34031823a 0x11e011833f046e 0x82c0d288df03bd 0x256c088812f04d2) (w 0xc4185823715f6 0x8c008805b0086 0x65c5bc4031808e 0xd042048133059e)) (q (w 0x197c270815b0ece 0x8dc01180470062 0x8e008830b067e 0xcfc32f8341010d) (w 0x44185802313fe 0x8e0af8011878e 0x4401187910491 0xdc1e34011867e)))))) (q (q (q (q (q (w 0x8845944023957e 0xde22d83aa8063 0x31f2021cc21078d 0x44018830f0cd2) (w 0x11e20284f30086 0x83447888db0ad1 0x133c14c85688093 0x4d454980930b12)) (q (w 0x1f143b3804916f2 0x10c00883b3078e 0x11e0238405000e 0xf1c024c65f0681) (w 0x2d82023c04700a7 0xd0460a863507c6 0x11c2b182b1078e 0x34a02dc007080a))) (q (q (w 0x441a086350122 0x158c158805b078e 0x11e0038405008e 0x4ac089846700ed) (w 0x133c08f80d280b7 0x11c2031c0110682 0x122c318856b077a 0x1d7436f805b00c6)) (q (w 0x1244468c570c92 0x14cc16f83c70682 0xa5c27c80430046 0x16e02387a50546) (w 0xf44613870d09bd 0xc64018856d06aa 0x1e9427c82a300b6 0x8c0088043008e)))) (q (q (q (w 0x202c3cd87ea8047 0x2afc01140479012 0x10b4232862e8047 0xecc0e8405b8852) (w 0xf1c02485890946 0x3cc021803100b6 0x1e9455f80fb0106 0x8c15282a70262)) (q (w 0x28ec1e340238022 0xc601180550c06 0x161c3c684a90859 0x1540188405178a) (w 0xc6011805b169a 0x18e1f983e50ad1 0x222018c05b0062 0xb2c30184f90106))) (q (q (w 0x164c4b28567182a 0x16c2c484a880b7 0xc40118b4d00c6 0x13fc55b871280b7) (w 0x15b41a8842708ce 0xc40118603000e 0x20c159405b80b6 0x164c018805b0f4a)) (q (w 0x3ec15940318046 0x33a4003405b8f4a 0x164c018805b0c06 0xaa43d240318046) (w 0x2de420087b9028a 0x74c07888c9180e 0x156c641405b83b2 0x18e30280310542))))) (q (q (q (q (w 0x18c037c767078d 0x1ba031c03103a6 0x189a03bc03103a6 0xd02043c33b067a) (w 0x4422d83c701a6 0x164c3d280770122 0x4ec5bc40898046 0x13640aa808b8816)) (q (w 0x16c0ec84e11842 0x2dec1f480630ac6 0x10a46538093084e 0x22402b802d0732) (w 0x1e94048803103a6 0x1814279801100ee 0x22a046c0230b26 0x291c3c5808709b2))) (q (q (w 0x329c0168399011a 0x10a402b8b7b07d2 0x1dc0488089084e 0x13cc2b18063055a) (w 0x74c00887a50c0a 0x164c018805b03b2 0xf942b240578046 0x18e213879907e6)) (q (w 0x864069846702a5 0x8c00883c70682 0xc402b829d000e 0xf2c3ca805480ef) (w 0x145a043c5651186 0x1bc22e408987e6 0xd8c1a783b1012a 0x21c04480550f2a)))) (q (q (q (w 0x180c003807708b6 0x4401881d300ae 0x13c5a683fa8063 0x1de2c483c680af) (w 0x15644e482af00ae 0x21e22d80310046 0x313c46b83550691 0xaac1578603000e)) (q (w 0x116c0438bef03a6 0xd4462740898046 0x151a045c603000e 0x20c3d284f90796) (w 0x27042828c44811b 0x191464f875f12fe 0x12b437d8c57039e 0xe4c5bc80b111fe))) (q (q (w 0x13fc3b38371070e 0x49c0cd8ca517e2 0x13e41b283cb16c2 0x23401885990f4a) (w 0x21c0448055006e 0x2734202408f957e 0x2340478093800e 0x8c0448055006e)) (q (w 0x2260438abf0062 0x1104058840909bd 0x32942238443075e 0xd8c1a8834f0762) (w 0x116c3ca805109f2 0x144079809280a3 0x4455f80870112 0x10a2028c0310046)))))))) (q (q (q (q (q (q (q (w 0x2de2037c04f00de 0x45c093813b080e 0x329426c8c830842 0x15ac02d87a5053a) (w 0x1bc23380c1157e 0x8c018809309f2 0x14e02980510022 0xd442b08b4d0859)) (q (w 0x8c018809300a6 0x46408d8c8280a7 0x74c157405380a6 0x54c037c6350ece) (w 0x16c46b40878682 0x119c04383c680b7 0xc4049805309fe 0x22c02a40878046))) (q (q (w 0x1bc1a0408986ca 0x21c044842d078e 0xc404987a500a6 0x4642e840538046) (w 0x1c2a037c42d084e 0x10a40d38625075a 0x16dc2f685ef0bd6 0x165c0bb8119029a)) (q (w 0x1bc1b2805508fe 0xabc0fb867b11b6 0x1e9402985590aae 0xc401180110126) (w 0x14346654053957e 0x1c0c4f881fd0a3e 0x3084322875f0ec2 0x14f462b888d0b2e)))) (q (q (q (w 0x15c07784670442 0x4410b804f1602 0xaa402885990046 0xc42ab856f00a6) (w 0x1e941b2836300ee 0x109c08685d0809f 0x13e029804f085a 0x8c0278b4d00ed)) (q (w 0x13e02987a50552 0x223423a8b650c89 0x122c254804918ae 0x14cc02880310b32) (w 0x2afc02d80e101aa 0x15ac1a883cb077a 0x1e9415484f9009e 0x2d3455a404980a6))) (q (q (w 0x13c2b583510092 0x8c3d284f90552 0x27bc3f8404980a6 0x14b42ea86f50fea) (w 0x114c0dd875f0cf2 0x308430f861b017a 0x85c60083c70682 0x44279853d0b32)) (q (w 0x8c003855f0556 0x2234216835d18ae 0x3ec01880f70442 0x10a4232803b00a2) (w 0x2440298083080a 0x12a201dcabf0092 0x128c1e3404f982a 0x157c155803b009e))))) (q (q (q (q (w 0x1c20280f301f6 0x8c55f80530092 0x6da011c33f0062 0x14ec01a4031895a) (w 0xee19f814f0022 0xf1a024c01101a5 0x105c15e403b8076 0xec2027c4e909d6)) (q (w 0xdc2158369069e 0x24cc1e3403788b6 0x1f7a01dc03b00a3 0x14e40d8881124a) (w 0xc6417d8c37016d 0xec00881290c0e 0x15619f8b8508b6 0x12cc322822303dd))) (q (q (w 0x9c01d898100aa 0x1563168c570046 0x4402a80af01e9 0x1561e3833f0076) (w 0x15602a810f078d 0x154299802302bd 0x1b844d28cca80ab 0x71468f40579302)) (q (w 0x332c65181e105da 0x15c07a85390436 0x2234322876113e2 0xcfc008821718ae) (w 0x8402a80270076 0xca202dc023078e 0x173c054821f05d2 0x9ac0ab85f50d7a)))) (q (q (q (w 0x6d2037c2290122 0x5cc03780250c2a 0xb441678595024e 0x2941b88377056a) (w 0x13bc31e863900c2 0xdcc21a843304a6 0x122c249801d09a2 0x1c94381871d0d0e)) (q (w 0x1cfc3a287470982 0x15c2278ccb082e 0xc460d89810dc2 0x16c32f822b0b76) (w 0x1541e380210a66 0x8c0088217004e 0x76334803b067e 0xc649780d10155))) (q (q (w 0x231c11385710ff9 0x78413582ed0652 0xc40248ccb00ea 0x1d943438d0b056a) (w 0xec19884b30c8a 0x1b401380210a66 0x4410b865f18ae 0xcfc60a84a30c72)) (q (w 0x8c00e83c70ade 0x105c0de85e68063 0x27c468586e11996 0xcc425986450ec2) (w 0x1b401380210a66 0x18e4290865f18ae 0x15bc19f8c150946 0x14e4011801d078e)))))) (q (q (q (q (q (w 0x83a018c03b0062 0x1563ae803b8dbe 0x197c62b84b30c8a 0x18ec01385330916) (w 0xf1c03680210c7e 0xc400e856f0046 0xc6040833e803b 0x111c1c3834f09a5)) (q (w 0x740088007073a 0x124400786ec800f 0x241c0be81eb000e 0xcc40c787670632) (w 0xb343358d250252 0x8c1e380210c0e 0x1e3368031003a 0x1fe444c852b0065))) (q (q (w 0x18b43068855113a 0xc400e8011042e 0x3e0038023004e 0x74008800b1a09) (w 0x8c0188007078e 0x8c00583c68067 0x15c434882228017 0x34445c98bc3010a)) (q (w 0x315c259812d06be 0xcfc00882170016 0x84299801d0366 0xc4003800f078e) (w 0x183c0198023004e 0x1e33480070066 0x122c31f82b50035 0x22340b7820f120a)))) (q (q (q (w 0x1d7c3688ccb0c86 0x1d94343875d0dbe 0x85c176806d035e 0x14cc003801d0022) (w 0x342c2b780230042 0x226a005c02300da 0x1b4013800b038a 0x85c01183c705da)) (q (w 0x7444c400b8022 0x2e00388810016 0x10e443281630fbd 0x9b40c987f9031a) (w 0x332c44d88811026 0x85c26e865f05be 0x1c00e80230022 0x2c62b83c70642))) (q (q (w 0x7444c8669067e 0x2c00e8cbc8017 0x85c64287f2801f 0x332c005800f0022) (w 0x2c3558023004e 0x8c355401b8046 0x634370400b8016 0x128400380c70092)) (q (w 0x1f62018c023004e 0xce0038049031a 0xc40198ced0dc1 0x2c013800f0942) (w 0xf1c011801b1996 0xcfc33480071836 0x199c17f87708017 0x3e003801d0046))))) (q (q (q (q (w 0x1d7c3e8870309a1 0x203c6388b45037e 0x315c5ec80210a66 0x740088217001e) (w 0x20240118027000e 0x2482007c6690016 0x784007401b850e 0x6e1e3800b0036)) (q (w 0x216c3eb8b771099 0x21440c8885910ae 0x349411f83308063 0x1b401882870cd6) (w 0x2c003801d0046 0xf1c00d846508ce 0x2ea462b401b867e 0x23a416f876109ba))) (q (q (w 0x1b442d8ce30326 0x215c3f783c704de 0x74011885110b2 0x85c007800b000e) (w 0x193a005c01b0022 0x315c44682df00aa 0x4a401385330916 0x1b40108d250456)) (q (w 0x2c00d80070046 0x197c12d4007878e 0x9da005c1a900da 0xb7c5fd85f1173e) (w 0x9c00584dd0242 0x91c00383c700da 0x140460c400b8352 0x1612007c00b1842)))) (q (q (q (w 0x81c31783e10f2a 0x196422d8651041a 0x19942d980b51776 0xa32008c00712ee) (w 0x1524067892f009a 0x37200dc45b0022 0x1dac1e782b50cbe 0x4400d8851110e)) (q (w 0x1c660800b001e 0x84a005c1a9048e 0x1312007c0070cbe 0x116c036858d0a82) (w 0x2d84201802c8023 0xe3200dc45b0852 0x4422d83c70012 0x6c02584d28023))) (q (q (w 0x116c4968a8b162a 0x2c0088c1a8037 0xdc21284d28017 0x48c19f4011805a) (w 0x10e419f401d800e 0x2b542d08cb88043 0x1cf4000891e8047 0x154c03e8550805b)) (q (w 0x231c2b88bae8063 0x6b427184170bce 0x1d0402740339302 0x1e43ed40378066) (w 0x1d7c3b181610e3a 0x2152024c5a108c2 0x11443ec404b8956 0x15612a89a4809b))))))) (q (q (q (q (q (q (w 0x2204442888700e2 0x218a02dc02710c6 0x30e4018406188ae 0x20640d180468063) (w 0x11e3f5880b0fa2 0x9c023803718d5 0xdc42d40478cd2 0x2ffc061848b008e)) (q (w 0xf1c11d85c90622 0x51c31180270896 0xde1178669000e 0xda026c44f0099) (w 0x1843ed4037858e 0x11c108404d809a 0x7a42458c1b0372 0x19a400383c70cbe))) (q (q (w 0x2b840314047809a 0x1ec0fa865f0c36 0x10f42df88df02ce 0xc003804709e6) (w 0x5600a871f006e 0x2ba43248c5f0fa1 0x1fcc11681ef0422 0x330462b86690372)) (q (w 0xde3168c1b000e 0x19a42fe85bb0ce2 0xdc1e34047802a 0x12f42be85b8806f) (w 0x27c438e85e90212 0x1db440987610ec6 0x19242d28417089e 0x8443708ae9044e)))) (q (q (q (w 0x6e43f9822d0146 0x26043168ccb1836 0x5462b8669078e 0x5602380071982) (w 0x2740b6857b0939 0x6cc1ef837f086a 0x1c7465f84bf02e2 0x1bac36287030c22)) (q (w 0x50435480e90dce 0x6e40a5845114f6 0x31ac0038cc1056e 0x19a400185330aba) (w 0x11e60d82d3002a 0x315c5528a6f0481 0x18633480071982 0x5403080470fe5))) (q (q (w 0x1372023cc1b0372 0xad41e3865f01ba 0x89c60e876f05be 0xac2bd800480c3) (w 0x10d41ef837f013a 0x1c7425f84c302e2 0x1bac36287031382 0x3a440980610dce)) (q (w 0x1c66080030a66 0x14ac3b681b905a6 0x20643f58015102a 0x1f44228814b0cd2) (w 0x84401b8c1b008e 0xae33b8478800b 0x15fc015836b0a65 0x2a5c67b817f0ade))))) (q (q (q (q (w 0x16842f0876d1026 0x32fc0dc822715d2 0x42908c1b0fe6 0x1d7436f875f1382) (w 0xb9c0d7876113e2 0x19c40038cc10cd2 0x332c117846718ae 0x1453182110cd2)) (q (w 0x1453182c7002a 0x12f41bb85b8800b 0x1c74337848f0926 0x1d843b1853313e2) (w 0xb9c552834b007a 0x113c1638c570ce2 0x220c4338899082e 0x53c42b8785039a))) (q (q (w 0x19a40038cc10872 0x14033867e802b 0xae0028067102a 0x1243ec85131099) (w 0x330462b86690966 0x211466c4037800e 0x33043ec884d10c6 0x4540244047800e)) (q (w 0xdc299849b008e 0x19a40038c57078e 0xac0028067184a 0x26c60f805a806f) (w 0x19a425681b914b6 0x189c0018067184a 0x1414186250a42 0x4fc30a804a808f)))) (q (q (q (w 0x11c60d86e1082e 0x30940268037058e 0x10e201bc02b000a 0x11e0028037058e) (w 0x2a5c07380e50b71 0x218c44086b70b5a 0x1b82024c5a110a2 0x27c44818049180a)) (q (w 0x1d7c3b087031382 0xf42998897154a 0x14840238c570ce2 0x19a401b84390306) (w 0xac0028067184a 0x19a466580071982 0x197c21c87d0806f 0x202409f83c70296))) (q (q (w 0x105c407844f0f62 0xbda023c6691032 0x105c0238c57130a 0x1ec4405844f0a52) (w 0xdc404880f1032 0x1461280670056 0x2762002c33f0cd2 0x204c40b8d0b0272)) (q (w 0xec372402b9012 0x215415b81d4806f 0x1fcc01580370c2a 0x19a401380071982) (w 0xdc33481ee806f 0x30c25689050916 0x197c53187b70216 0x19a400380030a66)))))) (q (q (q (q (q (w 0xde31680050012 0x204c3b281d719cd 0x8b42d080230c8e 0x315c0f782110fe6) (w 0x1433480071982 0x24316845b006e 0x8e4eb83c7000a 0x111a01bc6691995)) (q (w 0x32dc1c9850904ba 0xee22d84f311be 0x1cec48e864b03c1 0x14cc25984950066) (w 0x3304278803b004e 0xee462b845b000e 0x19a40f68067007e 0x8c65f83c7000a))) (q (q (w 0x8c65f4033806e 0x7cc0f8865c8047 0x14019802303f6 0x5e2002c41f13ae) (w 0x8e19f86690a8a 0xa3466580af017d 0x8c19f8669125e 0x7ba019c00518ae)) (q (w 0xcc29c8b5f017e 0x143348c570046 0x263c4e48c988047 0x171c1f680dd09c2) (w 0x42c14686510392 0x84432f82e1125a 0x1c6608539078e 0xc00282170cd2)))) (q (q (q (w 0x34011833f00d6 0xcfc040802308be 0x315c1898026801b 0xf1c05d805f0047) (w 0x1b8c368891d0c2a 0x343348a6d0dce 0x1c66082b705c2 0x31ac002821704da)) (q (w 0x1fca019c669197e 0x8a019c0330102 0x27c448e879b0176 0x1b9c37486e30da2) (w 0x85c33480071982 0xc43cd4023800a 0x1db401388171a16 0x1c66086691032))) (q (q (w 0x133c00981988063 0x4a01bc0950b12 0x3742148a2100b2 0xfb401b80df01ae) (w 0x14cc01884f30c0a 0x41c15a813d0646 0x8c5878997065a 0x943f58227078e)) (q (w 0xb8422d801f1a1e 0x1410b80071982 0x3440586691032 0x4e01988150102) (w 0x1b441bc837500fd 0xdec017875f0e56 0x1b646658019119a 0x7436782b70d92))))) (q (q (q (q (w 0x116c3348d0f06be 0x140c0058c5705c2 0x85c009800d0862 0x760038cc1000a) (w 0x7400486710035 0x19a400985030016 0x342188005042e 0x1fca006c33f0422)) (q (w 0x37415a82110ed6 0x332c19f865f001e 0x1c6608669001a 0xf1c00282170a06) (w 0x271c370400f997e 0x306c06181b90916 0xf1c32f82310b76 0x332c19f86eb0e3a))) (q (q (w 0x1c334800d000a 0x2c3c3f94013801e 0x332c10b82b70026 0x19a40038cc1000a) (w 0x30c245802a8027 0xf1c32f8231004e 0x4c3b687b10fd6 0x140018ccb0a66)) (q (w 0x19a400680071982 0x150a007c211001e 0x41c15c84111736 0x27c43438531161e) (w 0x1d940c3876d1026 0x89c0f38ae90ec2 0x332c0dc897904e6 0x67460d87f30422)))) (q (q (q (w 0x19a4660800f18ae 0x340038005042e 0x2a0407680c8801f 0x53c406848d089a) (w 0xdcc08484ef102a 0x11ec4e3852f089e 0x1b644f8871d082e 0x1d8c052880b0e06)) (q (w 0x33b43af875d0ec2 0xdf4039894503ba 0x1c66082e1001e 0x1ec433488190eda) (w 0x1410b800d101e 0x53c02388148027 0x202c00dc613101a 0x315c00186b319da))) (q (q (w 0x3304170800f0026 0x203c0028217000e 0x3400d4013801a 0x6e0078ced1016) (w 0xd84540857f002d 0x53c277880d064a 0x205437a89f10e3a 0x11ec3af87610ec6)) (q (w 0x113c00d8c570612 0x33b440584170a5e 0x3c0d4800719a6 0x203c3d886691032) (w 0x5e0028217001a 0x204a009c0131025 0x582009c013002e 0x2194227805d0b42))))))))) (q (q (q (q (q (q (w 0xa44100815919da 0x29438186d90d0e 0x1d7c3ae8765014e 0x25e40ee89450fbe) (w 0x227463287810362 0x3c0d4800d1102 0x1c66082b705c2 0x85c334801304da)) (q (w 0x5e0098615000a 0x3c32f843910e5 0x6e00687db001a 0xf1c32f8021001d) (w 0x7e00b8c57003b 0xb843738ac50aba 0x4c6608005042e 0xd41e34021800e))) (q (q (w 0x574007853b000a 0x33c1dd4023801e 0x6242a2818b0896 0x8c00f87e100d2) (w 0x3c0dc874b0496 0x1b4400b8c5705c2 0x8436580190e06 0x9b40038cc1056e)) (q (w 0x6600282170026 0x134431846f04fd 0x1c741e3865f031a 0x29240a586eb043a) (w 0xb8400787db10e6 0x14cc00982b7042e 0x5c62b80031996 0x340038cc1000a)))) (q (q (q (w 0xf1a009c0190cd2 0x6400980c70036 0xa42009c01718ae 0x11432982bf0386) (w 0x1dd420a8253098e 0x1d7c381819d018e 0x113c27781090db2 0x33b442684170322)) (q (w 0x216c00788090eba 0x25e43b1871d0cd2 0x1c660801d18ae 0x85c006801310a2) (w 0x80c2994017800a 0x5c427803d002a 0xf1c676884d089e 0x3c003801d18ae))) (q (q (w 0x4c428866910b6 0x14bc42a4015801a 0x166431c856f134a 0xb0c027882b0916) (w 0x1c0c2bc89f10e32 0xb1c1e38b370e0a 0x9c462b80030a66 0x64440480071982)) (q (w 0x114400282170142 0x3442880150fae 0x19a4009885b073e 0x9c41638c568007) (w 0x213430b884f031a 0x543eb80a10006 0x4c40488510322 0x1410b800d001e))))) (q (q (q (q (w 0x315a001c0071982 0x17cc2ae400589ba 0x3629982170d66 0x3416f82f50009) (w 0x19ac49085bb04d6 0x11941e380ff1842 0xc0038cc10dc2 0xf1a002c2170862)) (q (w 0x14001800d819a 0x3e48883c6800b 0x14370800308ca 0x2e9c0cc86ec800b) (w 0xe1c1d487950856 0x1b5c12780991202 0x14844e581850e5e 0x140465f80270c46))) (q (q (w 0x199c2dd8a0d04d6 0x107410b8485173e 0x18ac3f984650006 0x306c23280030cce) (w 0x330461080e28027 0xf1c0018c57000e 0xcfc00286e10026 0x141cf8010800b)) (q (w 0x3c001800d08b6 0x30f2006c00308b6 0x32b43af89c10c2a 0x308463885330966) (w 0xe7c321806d001a 0xf1c48b8521000a 0x15c4029400f8006 0x14a438188850ef6)))) (q (q (q (w 0x1914229875f0406 0x332c013804d082e 0xc0368c21019a 0x14cc2598005073e) (w 0x33040078217001a 0x2792007c3c7000e 0x32fc00585290372 0x50c01382171996)) (q (w 0x1341e3806d1842 0x3c62b8667173e 0x141cf8003001a 0x14d4001400b867e) (w 0xe4065400b8016 0x3622b845b000a 0x2a7a007c2150411 0x1bd45b68417001a))) (q (q (w 0x40f787f31a3e 0x1b3c32387330ebe 0x9ac0078c5705ea 0x24840138981042e) (w 0x2433580cd1222 0x282c5af83c71842 0x1c660843108b6 0x2c002839f0006)) (q (w 0x794207854a8013 0x27c437b87190302 0xe438287030706 0x1f7c10b841703fa) (w 0x3fc06689110a66 0x22040028003078e 0x153401387810012 0x36002839f1302)))))) (q (q (q (q (w 0xc00680431135 0x205c0168056801b 0x141cf80271952 0x341e38c210c2a) (w 0x4da006c7f30006 0xc0410484e10a22 0x32a402a400f922e 0x12008c0051026)) (q (w 0x27c3e340138082 0x315c25d84c702ca 0x15bc2bb8575079a 0x18543ef80e90026) (w 0x347c20b81b90022 0x14cc01380011836 0x1c66080ff1842 0xe7c4c080090006))) (q (q (w 0x1fcc233844b000a 0xa000c3c7001a 0x2d143ed400d801e 0x1c54685891d04fa) (w 0x13420b84e90982 0x9f4555400f873e 0x24744d28b451a16 0x1438d871513e2)) (q (w 0x36c1a34011804e 0xa4c014869e8027 0x342c320827d056a 0x1b644f889a50ade) (w 0x3304326875d0ec2 0x91c3358321000e 0x9c007848b04ee 0x14cc62b801109de)))) (q (q (w 0x3084135892101fe 0xc066804d082e 0x1e0048005073e 0x6846628cdb04cd) (w 0x1c16f801300ca 0x223400884ef027a 0x1fcc13b800d18ae 0x3344908533009a)) (q (w 0xf1c07f8c210cd6 0x240058003082e 0x9ac002839f1302 0x1443348ccb0002) (w 0x327419f800b0006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h58 h64 h90 h105 h112 h114 h123 h125
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866985 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4046,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1127 7),(R u71 Z1999 71),Z2911⟩,⟨⟨(R u65 Z396 65),(R Z4125 u114 114),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1408,(R (R Z2323 u105 105) u125 125),Z3328⟩,⟨(R Z631 u69 69),Z1567,(R Z2564 u49 49),Z3718⟩,⟨Z903,Z1763,Z2778,(R Z3925 u114 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4063,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1174,Z2154,Z3098⟩,⟨⟨Z484,(R Z4151 u114 114),Z484,Z484⟩,Z1462,Z2365,Z3388⟩,⟨(R u7 Z691 7),Z1587,Z2647,Z3764⟩,⟨Z942,Z1820,Z2811,Z3956⟩⟩,⟨⟨⟨Z189,(R Z4083 u114 114),Z189,Z189⟩,(R Z1263 u90 90),Z2214,(R Z3210 u122 122)⟩,⟨Z524,Z1488,Z2394,Z3500⟩,⟨Z745,Z1635,Z2691,Z3829⟩,⟨Z1004,Z1866,Z2844,Z3986⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4101,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1370 u123 123),Z2258,Z3292⟩,⟨Z580,Z1535,(R Z2433 u112 112),Z3613⟩,⟨(R u65 Z830 65),Z1707,Z2742,Z3884⟩,⟨(R Z1056 u69 69),(R u70 Z1935 70),(R Z2881 u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4050 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1146 71),(R u71 Z2004 71),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u65 Z408 65),Z4129,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1420,(R (R Z2328 u105 105) u125 125),Z3341⟩,⟨(R u6 Z648 6),Z1572,(R (R Z2618 u49 49) u59 59),Z3724⟩,⟨Z913,Z1775,Z2787,Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4067,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1194,(R (R Z2166 u105 105) u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z495,Z4155,Z495,Z495⟩,Z1471,(R Z2379 u112 112),Z3433⟩,⟨(R u71 Z714 71),(R Z1609 u64 64),Z2653,Z3787⟩,⟨Z951,Z1828,Z2817,(R Z3966 u114 114)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4088,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1339,(R (R Z2222 u105 105) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z550,Z1509,Z2401,Z3564⟩,⟨(R u48 Z755 48),Z1639,(R Z2696 u114 114),Z3854⟩,⟨Z1022,Z1881,Z2849,(R Z4002 u114 114)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4108,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1374 u123 123),Z2269,Z3301⟩,⟨Z599,Z1539,(R (R u48 Z2456 48) u64 64),Z3617⟩,⟨(R u65 Z837 65),(R Z1742 u114 114),(R Z2750 u125 125),Z3904⟩,⟨(R u70 Z1091 70),(R u70 Z1944 70),(R Z2885 u64 64),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4054 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1153 71),(R u48 Z2019 48),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z451,Z4134,Z451,Z451⟩,(R (R Z1450 u25 25) u61 61),(R u48 Z2332 48),Z3375⟩,⟨(R u70 Z668 70),Z1578,Z2627,Z3739⟩,⟨Z925,Z1784,(R Z2800 u114 114),Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4072,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1213,Z2170,Z3198⟩,⟨⟨Z507,Z4159,Z507,Z507⟩,(R Z1479 u125 125),(R u48 Z2384 48),Z3441⟩,⟨(R u71 Z726 71),Z1614,Z2660,Z3801⟩,⟨Z979,Z1839,Z2833,Z3973⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4092,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1347 u59 59),(R u48 Z2230 48),Z3245⟩,⟨Z556,Z1517,Z2422,Z3575⟩,⟨(R Z789 u112 112),(R u65 Z1673 65),(R (R Z2721 u49 49) u61 61),Z3875⟩,⟨Z1037,Z1890,Z2855,(R Z4016 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4112,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1378,(R (R Z2297 u41 41) u61 61),(R Z3314 u112 112)⟩,⟨Z610,Z1544,(R (R u48 Z2461 48) u64 64),Z3651⟩,⟨Z858,Z1746,Z2754,Z3910⟩,⟨(R u70 Z1099 70),(R u70 Z1950 70),Z2890,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4059 u90 90),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1163,(R Z2059 u112 112),Z3052⟩,⟨⟨Z474,(R Z4147 u114 114),Z474,Z474⟩,Z1456,Z2360,Z3382⟩,⟨(R u70 Z676 70),Z1583,(R Z2642 u123 123),Z3760⟩,⟨Z933,Z1795,Z2806,(R Z3948 u90 90)⟩⟩,⟨⟨⟨Z161,Z4077,Z161,Z161⟩,(R u121 Z1257 121),(R Z2195 u59 59),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z516,Z4164,Z516,Z516⟩,Z1483,(R u48 Z2388 48),Z3467⟩,⟨(R u71 Z732 71),Z1621,Z2681,Z3823⟩,⟨Z1000,Z1849,Z2837,Z3980⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4097,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1353,Z2251,(R (R Z3259 u123 123) u125 125)⟩,⟨Z576,(R Z1529 u90 90),(R Z2429 u112 112),Z3591⟩,⟨(R u1 Z804 1),(R u65 Z1685 65),Z2730,Z3880⟩,⟨Z1045,(R Z1901 u69 69),Z2863,Z4020⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4118,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1386,(R (R Z2302 u41 41) u61 61),Z3319⟩,⟨Z622,Z1561,(R u121 Z2531 121),Z3658⟩,⟨(R (R Z897 u90 90) u114 114),Z1752,Z2758,Z3916⟩,⟨Z1105,(R u7 Z1974 7),Z2906,(R Z4041 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4047,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1139 71),(R u71 Z2000 71),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z399 65),Z4126,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1410,(R (R Z2325 u105 105) u125 125),Z3333⟩,⟨(R u6 Z635 6),Z1569,Z2594,Z3719⟩,⟨Z905,Z1769,Z2781,(R Z3926 u114 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4064,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1176,Z2156,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z487,(R Z4152 u114 114),Z487,Z487⟩,Z1465,Z2372,Z3390⟩,⟨(R u7 Z694 7),Z1595,Z2648,Z3776⟩,⟨Z945,Z1823,Z2813,Z3958⟩⟩,⟨⟨⟨Z190,Z4084,Z190,Z190⟩,(R u58 Z1287 58),(R (R Z2217 u105 105) u123 123),Z3211⟩,⟨Z525,Z1492,Z2395,Z3505⟩,⟨(R u48 Z746 48),Z1636,Z2692,Z3830⟩,⟨Z1006,Z1869,Z2845,Z3991⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4103,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1371 u123 123),Z2259,Z3294⟩,⟨Z581,Z1536,(R u48 Z2436 48),Z3614⟩,⟨(R u65 Z832 65),Z1721,Z2745,Z3885⟩,⟨Z1057,(R u70 Z1938 70),Z2882,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4051 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1148 71),Z2005,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u65 Z411 65),Z4130,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1421,Z2329,Z3353⟩,⟨(R u70 Z661 70),Z1573,Z2623,Z3733⟩,⟨Z916,Z1777,Z2788,Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4068,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1200,(R (R Z2167 u105 105) u122 122),(R Z3104 u122 122)⟩,⟨⟨Z501,Z4156,Z501,Z501⟩,(R Z1476 u125 125),(R Z2381 u112 112),Z3434⟩,⟨(R u71 Z720 71),(R Z1610 u64 64),Z2654,Z3789⟩,⟨Z973,Z1829,Z2819,Z3968⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4089,(R u6 Z260 6),(R u6 Z260 6)⟩,(R (R Z1344 u25 25) u59 59),Z2223,(R (R Z3235 u61 61) u64 64)⟩,⟨Z552,Z1510,Z2419,Z3566⟩,⟨(R u48 Z758 48),(R u1 Z1644 1),(R Z2697 u114 114),Z3861⟩,⟨Z1032,Z1884,Z2850,Z4003⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4109,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1375,Z2276,Z3303⟩,⟨(R Z601 u5 5),Z1540,(R (R u48 Z2458 48) u64 64),Z3618⟩,⟨Z840,(R Z1743 u114 114),(R Z2751 u125 125),Z3906⟩,⟨(R u70 Z1093 70),(R u70 Z1946 70),Z2886,(R Z4032 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4056 u90 90) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1155 71),(R u48 Z2022 48),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z454,Z4135,Z454,Z454⟩,(R (R Z1451 u25 25) u61 61),(R u48 Z2333 48),Z3376⟩,⟨(R u70 Z670 70),Z1579,Z2636,Z3756⟩,⟨Z928,Z1786,(R Z2801 u114 114),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4073,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1214,(R (R Z2191 u41 41) u59 59),Z3199⟩,⟨⟨Z510,Z4160,Z510,Z510⟩,(R Z1480 u125 125),(R u48 Z2385 48),Z3443⟩,⟨(R u71 Z727 71),Z1615,Z2663,Z3803⟩,⟨Z985,Z1840,Z2834,Z3974⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4093,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1349,Z2232,Z3247⟩,⟨Z563,Z1522,Z2424,Z3577⟩,⟨(R Z790 u112 112),(R u65 Z1676 65),(R (R Z2722 u49 49) u61 61),Z3877⟩,⟨Z1039,Z1892,Z2856,Z4017⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4113,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1380,(R (R Z2299 u41 41) u61 61),(R Z3316 u112 112)⟩,⟨Z612,Z1546,(R u121 Z2525 121),Z3652⟩,⟨Z860,Z1748,Z2755,Z3912⟩,⟨(R u70 Z1100 70),(R u70 Z1951 70),Z2896,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4060 u90 90),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1168,(R Z2061 u112 112),Z3095⟩,⟨⟨Z477,(R Z4148 u114 114),Z477,Z477⟩,Z1457,Z2361,Z3384⟩,⟨(R u70 Z677 70),Z1584,(R Z2644 u123 123),Z3761⟩,⟨Z935,Z1796,Z2807,Z3950⟩⟩,⟨⟨⟨Z162,Z4078,Z162,Z162⟩,(R u121 Z1258 121),(R (R Z2196 u41 41) u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z519,Z4165,Z519,Z519⟩,Z1484,(R u48 Z2389 48),Z3469⟩,⟨Z735,Z1625,Z2682,Z3826⟩,⟨Z1001,Z1850,Z2840,Z3981⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4098,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1360,Z2252,(R (R Z3260 u123 123) u125 125)⟩,⟨Z577,(R Z1530 u90 90),(R Z2430 u112 112),Z3593⟩,⟨(R u65 Z821 65),(R Z1687 u105 105),Z2733,Z3881⟩,⟨Z1048,(R u6 Z1909 6),Z2875,Z4022⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4119,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1387,Z2304,Z3320⟩,⟨Z625,Z1562,(R u121 Z2532 121),Z3663⟩,⟨Z898,Z1754,Z2764,Z3918⟩,⟨Z1110,(R u71 Z1993 71),Z2907,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4048 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1142 71),(R u71 Z2002 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z402 65),Z4127,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1411,(R Z2326 u125 125),Z3337⟩,⟨(R u6 Z642 6),Z1570,(R (R Z2615 u49 49) u59 59),Z3721⟩,⟨Z907,Z1772,Z2782,Z3927⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4065,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1178,Z2161,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z490,Z4153,Z490,Z490⟩,Z1466,Z2374,Z3422⟩,⟨(R u7 Z697 7),Z1604,Z2650,Z3778⟩,⟨Z947,Z1824,Z2814,Z3960⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4085,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1290 u25 25),(R (R Z2219 u105 105) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z526,Z1493,Z2396,Z3510⟩,⟨(R u48 Z749 48),Z1637,Z2693,Z3831⟩,⟨Z1013,(R Z1875 u5 5),Z2846,Z3995⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4106 u114 114),(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1372 u123 123),Z2263,Z3295⟩,⟨Z590,Z1537,(R u48 Z2439 48),Z3615⟩,⟨(R u65 Z834 65),Z1724,(R Z2747 u125 125),Z3886⟩,⟨(R u6 Z1073 6),(R u70 Z1940 70),(R Z2883 u64 64),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4052 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1150 71),Z2011,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R Z417 u105 105),Z4131,(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1422 u90 90),(R u48 Z2330 48),Z3372⟩,⟨(R u70 Z664 70),Z1575,Z2624,Z3735⟩,⟨Z919,Z1780,Z2793,Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4070 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1210,(R (R Z2168 u105 105) u122 122),Z3158⟩,⟨⟨Z503,Z4157,Z503,Z503⟩,(R Z1477 u125 125),Z2382,Z3437⟩,⟨(R u71 Z721 71),(R Z1612 u64 64),Z2657,Z3791⟩,⟨Z976,Z1834,Z2823,Z3970⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4090,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1345 u25 25) u59 59),(R u48 Z2224 48),(R (R Z3236 u59 59) u64 64)⟩,⟨Z553,Z1511,Z2420,Z3572⟩,⟨Z760,(R u1 Z1653 1),Z2700,Z3866⟩,⟨Z1034,Z1886,Z2853,Z4009⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4110,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1376,Z2278,Z3305⟩,⟨(R Z602 u5 5),Z1541,(R (R u48 Z2459 48) u64 64),Z3619⟩,⟨Z847,(R Z1744 u114 114),(R Z2752 u125 125),(R Z3907 u90 90)⟩,⟨(R u70 Z1095 70),(R u70 Z1947 70),Z2887,Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4057 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1156 71),(R u48 Z2025 48),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z460,Z4136,Z460,Z460⟩,(R (R Z1454 u25 25) u61 61),(R u48 Z2340 48),Z3378⟩,⟨(R u70 Z673 70),Z1581,Z2639,Z3758⟩,⟨Z929,Z1789,(R Z2802 u114 114),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4075,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1215,(R (R Z2193 u41 41) u59 59),Z3200⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,Z1481,(R u48 Z2386 48),Z3462⟩,⟨(R u71 Z729 71),Z1617,Z2666,Z3806⟩,⟨Z987,Z1841,Z2835,Z3976⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4095 u114 114),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1350,(R u48 Z2234 48),Z3257⟩,⟨Z567,Z1523,Z2425,Z3578⟩,⟨(R Z791 u112 112),(R u65 Z1679 65),(R (R Z2726 u49 49) u61 61),Z3878⟩,⟨Z1041,Z1895,Z2857,Z4018⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4116 u114 114),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1381,(R Z2300 u61 61),Z3317⟩,⟨Z616,Z1547,(R u121 Z2528 121),Z3654⟩,⟨(R (R Z895 u90 90) u114 114),Z1749,Z2756,Z3913⟩,⟨(R u70 Z1102 70),Z1958,Z2897,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4061 u90 90),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1170,(R Z2063 u112 112),Z3096⟩,⟨⟨Z478,(R Z4149 u114 114),Z478,Z478⟩,Z1459,Z2362,Z3385⟩,⟨(R u70 Z679 70),Z1585,(R Z2645 u123 123),Z3762⟩,⟨Z937,Z1798,Z2808,Z3952⟩⟩,⟨⟨⟨Z187,Z4080,Z187,Z187⟩,(R u121 Z1260 121),Z2201,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z521,Z4166,Z521,Z521⟩,Z1485,(R u48 Z2392 48),Z3471⟩,⟨Z739,Z1629,Z2683,Z3827⟩,⟨Z1002,Z1852,Z2841,(R Z3983 u90 90)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4099,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1362,Z2253,(R (R Z3263 u123 123) u125 125)⟩,⟨Z578,(R Z1533 u90 90),(R Z2431 u112 112),Z3595⟩,⟨(R u65 Z826 65),Z1693,Z2738,Z3882⟩,⟨(R Z1051 u69 69),(R u6 Z1915 6),Z2878,Z4023⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4121,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1389,Z2306,Z3321⟩,⟨(R Z627 u69 69),Z1563,(R Z2537 u114 114),Z3670⟩,⟨Z900,Z1757,Z2765,Z3919⟩,⟨(R u7 Z1116 7),(R u71 Z1994 71),Z2909,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4049 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1144 71),(R u71 Z2003 71),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u65 Z405 65),Z4128,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1419,(R (R Z2327 u105 105) u125 125),Z3339⟩,⟨(R u6 Z647 6),Z1571,(R (R Z2616 u49 49) u59 59),Z3722⟩,⟨Z911,Z1774,Z2783,Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4066,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1181,(R (R Z2164 u105 105) u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z493,Z4154,Z493,Z493⟩,Z1468,(R Z2377 u112 112),Z3432⟩,⟨Z709,Z1608,Z2651,Z3784⟩,⟨Z950,Z1825,Z2815,(R Z3965 u114 114)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4086,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1322,(R (R Z2220 u105 105) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z527,Z1494,Z2399,Z3514⟩,⟨(R u48 Z752 48),Z1638,(R Z2694 u114 114),Z3832⟩,⟨Z1019,Z1880,Z2847,(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4107,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1373 u123 123),Z2265,Z3297⟩,⟨Z596,Z1538,(R u48 Z2448 48),Z3616⟩,⟨(R u65 Z835 65),Z1730,(R Z2748 u125 125),Z3898⟩,⟨(R u6 Z1077 6),(R u70 Z1941 70),(R Z2884 u64 64),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4053 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1152 71),(R u48 Z2016 48),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z421,(R Z4133 u114 114),Z421,Z421⟩,Z1428,(R u48 Z2331 48),Z3373⟩,⟨(R u70 Z667 70),Z1576,Z2626,Z3737⟩,⟨Z921,Z1783,Z2794,Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4071,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1212,(R Z2169 u122 122),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z504,Z4158,Z504,Z504⟩,(R Z1478 u125 125),(R u48 Z2383 48),Z3439⟩,⟨(R u71 Z723 71),(R Z1613 u64 64),Z2659,Z3792⟩,⟨Z977,Z1835,Z2824,Z3972⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4091,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1346 u25 25) u59 59),(R u48 Z2228 48),(R (R Z3237 u59 59) u61 61)⟩,⟨Z555,Z1516,Z2421,Z3574⟩,⟨(R Z787 u112 112),(R u65 Z1670 65),Z2710,Z3868⟩,⟨Z1035,Z1889,Z2854,Z4015⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4111,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1377,Z2280,Z3308⟩,⟨Z609,Z1543,(R (R u48 Z2460 48) u64 64),Z3620⟩,⟨Z856,(R Z1745 u114 114),Z2753,(R Z3908 u90 90)⟩,⟨(R u70 Z1097 70),(R u70 Z1949 70),Z2889,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4058 u90 90),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1158,(R u48 Z2028 48),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R Z468 u90 90),Z4139,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1455,(R u48 Z2341 48),Z3380⟩,⟨(R u70 Z674 70),Z1582,(R Z2641 u123 123),Z3759⟩,⟨Z931,Z1794,(R Z2805 u114 114),(R Z3947 u90 90)⟩⟩,⟨⟨⟨Z141,Z4076,Z141,Z141⟩,(R u121 Z1255 121),(R (R Z2194 u41 41) u59 59),Z3204⟩,⟨⟨Z513,Z4163,Z513,Z513⟩,Z1482,(R u48 Z2387 48),Z3463⟩,⟨(R u71 Z730 71),Z1618,Z2678,Z3816⟩,⟨Z998,Z1847,Z2836,Z3978⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4096,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1351,(R u48 Z2241 48),(R (R Z3258 u123 123) u125 125)⟩,⟨Z575,(R Z1528 u90 90),Z2427,Z3579⟩,⟨Z792,(R u65 Z1682 65),Z2729,Z3879⟩,⟨Z1043,(R Z1900 u69 69),Z2859,Z4019⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4117,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1383,(R (R Z2301 u41 41) u61 61),Z3318⟩,⟨Z618,Z1549,(R u121 Z2529 121),Z3656⟩,⟨(R (R Z896 u90 90) u114 114),Z1751,Z2757,Z3914⟩,⟨(R u70 Z1103 70),(R u7 Z1971 7),Z2903,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4062 u90 90),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1172,Z2117,Z3097⟩,⟨⟨Z481,(R Z4150 u114 114),Z481,Z481⟩,Z1460,Z2363,Z3386⟩,⟨Z682,Z1586,(R Z2646 u123 123),Z3763⟩,⟨Z939,Z1799,Z2810,Z3954⟩⟩,⟨⟨⟨Z188,Z4081,Z188,Z188⟩,(R u121 Z1261 121),Z2203,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,Z1486,Z2393,Z3472⟩,⟨(R u48 Z743 48),Z1634,Z2690,Z3828⟩,⟨Z1003,Z1860,Z2843,(R Z3984 u90 90)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4100,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1365,Z2257,Z3291⟩,⟨Z579,Z1534,(R Z2432 u112 112),Z3596⟩,⟨(R u65 Z828 65),Z1696,Z2739,Z3883⟩,⟨(R Z1053 u69 69),(R u6 Z1920 6),(R Z2880 u64 64),(R Z4025 u114 114)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4123,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1392,Z2317,Z3327⟩,⟨(R Z628 u69 69),Z1564,Z2560,Z3716⟩,⟨Z902,Z1760,Z2766,Z3920⟩,⟨(R u7 Z1122 7),(R u71 Z1997 71),Z2910,Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
