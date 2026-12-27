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
private def s1091938 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 101716973658265) (lf 130857387475110) (lf 1089636)) (node (lf 30238247673875) (lf 9371810785588483047582) (lf 131407411994831) (lf 105565330604086)) (node (lf 2214830105) (lf 129206509478091) (lf 141304358969537) (lf 17046683748)) (node (lf 3288703019) (lf 136903761928345) (lf 3547567) (lf 3288703019))) (node (node (lf 581639) (lf 104466155389082) (lf 136905372803273) (lf 17046683655)) (node (lf 1253401) (lf 13624713411) (lf 13577312605488242360368) (lf 12483067962)) (node (lf 99517413531813) (lf 8707854109071898132676) (lf 3482023) (lf 99517413531813)) (node (lf 11745452199) (lf 6241869901) (lf 3473751) (lf 11745452199))) (node (node (lf 9961593105864873607174) (lf 139101174472861) (lf 62129722712165) (lf 117657945423896)) (node (lf 10404368998033204142098) (lf 56630687899719) (lf 141303956185305) (lf 117661166649416)) (node (lf 127005875314855) (lf 5436448841) (lf 3178773) (lf 127005875314855)) (node (lf 103916265447589) (lf 6376054815) (lf 3457383) (lf 103916265447589))) (node (node (lf 1543675923) (lf 140200686117051) (lf 62129856929871) (lf 138549740404776)) (node (lf 14832345237) (lf 128106595147973) (lf 1153060608667254972) (lf 14362116182)) (node (lf 1400875) (lf 1540279456911376406) (lf 3359031) (lf 1400875)) (node (lf 35737953558581) (lf 1585318752055656528) (lf 3219847) (lf 35737953558581)))) (node (node (node (lf 1335443) (lf 136901614182553) (lf 57731273498665) (lf 17046741118)) (node (lf 47832447000599) (lf 35738222010401) (lf 140203773452495) (lf 119858981978166)) (node (lf 725166411895472272) (lf 129207314768067) (lf 141303956250817) (lf 139653412798566)) (node (lf 11611234469) (lf 51133398212635) (lf 3342663) (lf 11611234469))) (node (node (lf 1630343) (lf 35738222026781) (lf 1080992019110232232) (lf 688145)) (node (lf 84628054252200188107194376) (lf 1663171) (lf 132507057856689) (lf 138550948364346)) (node (lf 30239321546787) (lf 7449862223) (lf 3178761) (lf 30239321546787)) (node (lf 16040452263) (lf 8389369941) (lf 3490139) (lf 16040452263))) (node (node (lf 1433759) (lf 1564735) (lf 59930565189677) (lf 138548666662936)) (node (lf 837756402579759250) (lf 98531217821735768159698950) (lf 140754200363192) (lf 131954818023496)) (node (lf 127005875364007) (lf 1080978823360118928) (lf 3244315) (lf 127005875364007)) (node (lf 103366241058964) (lf 140202699612375) (lf 3391851) (lf 103366241058964))) (node (node (lf 10403094675) (lf 140200686117023) (lf 62129856897071) (lf 105565196386356)) (node (lf 86441664369572614550798358) (lf 128107668906181) (lf 210015244501054) (lf 138552827412566)) (node (lf 58827831861283) (lf 5973401685) (lf 3506487) (lf 58827831861283)) (node (lf 35737953542185) (lf 1585317652275527712) (lf 3383707) (lf 35737953542185)))) (node (node (node (lf 172037) (lf 1414164371881811994) (lf 62129454227529) (lf 688135)) (node (lf 47832447049751) (lf 11806208974138999439392) (lf 8855513644349823500462) (lf 131953610063926)) (node (lf 11476967587) (lf 13758980293) (lf 3162371) (lf 138554572243056)) (node (lf 12684992677) (lf 122610379350171) (lf 3457353) (lf 12684992677))) (node (node (lf 110512261243017) (lf 103916399665325) (lf 1630363545496281130) (lf 17046683665)) (node (lf 7969822190145161576584) (lf 97926681115943859833552900) (lf 9445818463007429755056) (lf 117660629778496)) (node (lf 56628540153895) (lf 16040714443) (lf 3195149) (lf 56628540153895)) (node (lf 62126769446959) (lf 121510666272924) (lf 3473761) (lf 62126769446959))) (node (node (lf 139273) (lf 35738356211759) (lf 139104127639757) (lf 102265856147496)) (node (lf 10805813403) (lf 8486466154191170060422) (lf 1711436585126035516) (lf 819284)) (node (lf 89464347826474012186542088) (lf 1761427) (lf 3375401) (lf 89464347826474012186542088)) (node (lf 11437260579666835849238) (lf 140202699579551) (lf 3441009) (lf 11437260579666835849238))) (node (node (lf 1220629) (lf 140200551866543) (lf 61030076833839) (lf 12080414772)) (node (lf 10671579287) (lf 8560262142083443769480) (lf 140754603065566) (lf 131956025983066)) (node (lf 129205167038635) (lf 5973401625) (lf 3522875) (lf 129205167038635)) (node (lf 101717107974297) (lf 1612349146718330950) (lf 3506559) (lf 101717107974297)))) (node (node (node (lf 1613957) (lf 104466222637226) (lf 136905372803303) (lf 1106020)) (node (lf 118209782145171) (lf 9445602263833815416992) (lf 62129722695729) (lf 109963645616186)) (node (lf 29139809902627) (lf 14832771277) (lf 3227907) (lf 29139809902627)) (node (lf 4228259887) (lf 14698504347) (lf 3391829) (lf 4228259887))) (node (node (lf 1417373) (lf 139100906021021) (lf 130857723322538) (lf 102264782405656)) (node (lf 50029725442067) (lf 47833655337027) (lf 1024085) (lf 131954281152576)) (node (lf 100616656707747) (lf 8781650092566125297862) (lf 3211535) (lf 100616656707747)) (node (lf 62126769446953) (lf 8523604059) (lf 3375461) (lf 62126769446953))) (node (node (lf 1187977) (lf 69823216705591) (lf 1080994218401956012) (lf 117659019165736)) (node (lf 10805813397) (lf 48933166964805) (lf 140754468831452) (lf 16643981396)) (node (lf 128105521160359) (lf 12544200349672429617172) (lf 3457325) (lf 128105521160359)) (node (lf 101167352037526) (lf 1144036915530023070) (lf 3539313) (lf 101167352037526))) (node (node (lf 99516339658901) (lf 7084410014100092207262) (lf 132507192058031) (lf 136351522422836)) (node (lf 14966841503) (lf 58829979639883) (lf 141304359002361) (lf 15704342628)) (node (lf 129205167022243) (lf 48933972287513) (lf 3440961) (lf 129205167022243)) (node (lf 136901614297241) (lf 130857454854342) (lf 688133) (lf 136901614297241))))) (node (node (node (node (lf 1204359) (lf 136901614280873) (lf 1908841) (lf 15436128358)) (node (lf 47830433718291) (lf 9371806279240076607646) (lf 131407411994799) (lf 109963377180726)) (node (lf 4362346525) (lf 129206375243971) (lf 141304358904001) (lf 128658296356966)) (node (lf 3288703013) (lf 119311374549144) (lf 3342661) (lf 3288703013))) (node (node (lf 1122439) (lf 1548349) (lf 136905372803241) (lf 17046757502)) (node (lf 84628054144109948558278664) (lf 1614019) (lf 13577312604388730732592) (lf 126456320278586)) (node (lf 774711505958748292) (lf 5436465223) (lf 3514795) (lf 774711505958748292)) (node (lf 12819226795) (lf 8389369947) (lf 3490135) (lf 12819226795))) (node (node (lf 1302663) (lf 139100905971885) (lf 68727060930667) (lf 10201366552)) (node (lf 120409073885339) (lf 56630687883331) (lf 141303956185273) (lf 13422592072)) (node (lf 100617059360931) (lf 7583965261) (lf 3326231) (lf 100617059360931)) (node (lf 103366442524836) (lf 69825364451415) (lf 3506535) (lf 103366442524836))) (node (node (lf 1812127763) (lf 106115691372703) (lf 62129856929839) (lf 139649252048936)) (node (lf 14832607389) (lf 119311039013063) (lf 2089087) (lf 126458199326806)) (node (lf 32438613270563) (lf 122610110881991) (lf 3408183) (lf 32438613270563)) (node (lf 35737953558569) (lf 1585318752055656480) (lf 3391869) (lf 35737953558569)))) (node (node (node (lf 1597603) (lf 7084382990303170461848) (lf 62129454243913) (lf 12080021511)) (node (lf 30238650327059) (lf 11806208975238779568176) (lf 140203773452463) (lf 12214632502)) (node (lf 864779649745649808) (lf 981897982156300482) (lf 1157564759124410560) (lf 131957099724906)) (node (lf 12684992683) (lf 1558297154291458122) (lf 3375433) (lf 12684992683))) (node (node (lf 40134926082057) (lf 68723839311931) (lf 61030211084363) (lf 1187924)) (node (lf 84122774184073) (lf 46734143692867) (lf 9445818464107210014896) (lf 139650460008506)) (node (lf 56627600613411) (lf 14027448519) (lf 3211529) (lf 56627600613411)) (node (lf 16040583343) (lf 6241820701) (lf 3375457) (lf 16040583343))) (node (node (lf 1695903) (lf 35738356244535) (lf 62129722662989) (lf 139648178307096)) (node (lf 981871590655615122) (lf 127008023060679) (lf 140754200232120) (lf 139651399532616)) (node (lf 6715398561535624495238) (lf 1080978823360086160) (lf 3277083) (lf 6715398561535624495238)) (node (lf 1396149973103861798) (lf 140202699612367) (lf 3285391) (lf 1396149973103861798))) (node (node (lf 1220755) (lf 105015911309487) (lf 69826572574799) (lf 109963242962996)) (node (lf 10805829787) (lf 128106595131529) (lf 1720444884026638398) (lf 139652339056726)) (node (lf 102816082665643) (lf 48934106603593) (lf 3522871) (lf 102816082665643)) (node (lf 35737953443865) (lf 59930162274341) (lf 3408255) (lf 35737953443865)))) (node (node (node (lf 1122437) (lf 105016045559979) (lf 62129454227497) (lf 1106004)) (node (lf 84023517546408279781031942) (lf 141300197744829) (lf 9372026984762365821102) (lf 138550679928886)) (node (lf 11476983971) (lf 14832738507) (lf 3187075) (lf 139654083887216)) (node (lf 15906218149) (lf 14832853195) (lf 3490121) (lf 15906218149))) (node (node (lf 6198790635083801870468) (lf 103916399665309) (lf 131407546245291) (lf 92369177608216)) (node (lf 7969822190145161560200) (lf 109964384813188) (lf 991333) (lf 12885721152)) (node (lf 56628003266595) (lf 14966972615) (lf 3244301) (lf 56628003266595)) (node (lf 35737416605737) (lf 1826911) (lf 3490145) (lf 35737416605737))) (node (node (lf 270353) (lf 35738356211743) (lf 139104127639725) (lf 105564391079976)) (node (lf 10537361557) (lf 8486466157489704943750) (lf 141304224653501) (lf 15435874388)) (node (lf 89464347826477860678582280) (lf 1794243) (lf 3424553) (lf 89464347826477860678582280)) (node (lf 101717107859607) (lf 1144036915530088654) (lf 3457393) (lf 101717107859607))) (node (node (lf 46731190542357) (lf 140200551866527) (lf 69826438291535) (lf 126455917625396)) (node (lf 12819095707) (lf 8560262142083443753096) (lf 140754603065534) (lf 138553095848026)) (node (lf 102816082649251) (lf 48934106505241) (lf 3350935) (lf 102816082649251)) (node (lf 136901614297269) (lf 1612349146718330918) (lf 3539327) (lf 136901614297269)))) (node (node (node (lf 73735) (lf 104466222637210) (lf 132506789404873) (lf 15436144742)) (node (lf 118209782210711) (lf 4765294659) (lf 13577312605488510992464) (lf 12482936890)) (node (lf 55528357437477) (lf 15906513101) (lf 3326211) (lf 55528357437477)) (node (lf 91277957943850287122169894) (lf 999920078253801626) (lf 3359063) (lf 91277957943850287122169894))) (node (node (lf 1679517) (lf 106115557138589) (lf 129758144315562) (lf 105563317338136)) (node (lf 50031738724379) (lf 56629748359235) (lf 827477) (lf 138551351017536)) (node (lf 127004935774371) (lf 1712209) (lf 3260687) (lf 127004935774371)) (node (lf 91882494649641645491191824) (lf 6376087583) (lf 3359079) (lf 91882494649641645491191824))) (node (node (lf 1319057) (lf 106115691405495) (lf 1957999) (lf 11275108392)) (node (lf 12684894365) (lf 99135754527527676485877828) (lf 140754468831420) (lf 16912449620)) (node (lf 128104447402121) (lf 1761367) (lf 3522861) (lf 128104447402121)) (node (lf 855785096552431766) (lf 1144036915261587614) (lf 3252619) (lf 855785096552431766))) (node (node (lf 702645114753925252) (lf 9371810785588751548590) (lf 140203907735759) (lf 138550545711156)) (node (lf 8191210140627843104918) (lf 58829979607107) (lf 141304359002353) (lf 16107044964)) (node (lf 837765199746654370) (lf 5973286937) (lf 3473729) (lf 837765199746654370)) (node (lf 106115288703145) (lf 130857454854310) (lf 1089620) (lf 106115288703145))))) (node (node (node (node (lf 1335431) (lf 136901614280857) (lf 62129454243941) (lf 16107217008)) (node (lf 30238650343447) (lf 1581121) (lf 140203773485263) (lf 12214501430)) (node (lf 4362346521) (lf 129207314784459) (lf 141304224751857) (lf 131956831289446)) (node (lf 7315267629) (lf 1794139) (lf 3211591) (lf 7315267629))) (node (node (lf 1237127) (lf 35738222026805) (lf 132506789159081) (lf 12080021521)) (node (lf 84628054252200188107210772) (lf 13624729795) (lf 132507192107217) (lf 128655343566906)) (node (lf 810742502202318980) (lf 5302214727) (lf 3547567) (lf 810742502202318980)) (node (lf 16040452267) (lf 6241869853) (lf 3539287) (lf 16040452267))) (node (node (lf 1433735) (lf 139100905971869) (lf 62129722712141) (lf 126454038577176)) (node (lf 120409073901723) (lf 56630687948871) (lf 141303956054201) (lf 126457259802696)) (node (lf 127005338427555) (lf 7583965257) (lf 3424537) (lf 127005338427555)) (node (lf 103366442524820) (lf 69825364418639) (lf 3539303) (lf 103366442524820))) (node (node (lf 1234000593027235859) (lf 140200686117047) (lf 69826572574823) (lf 100067638165556)) (node (lf 2214846487) (lf 119310502125705) (lf 210015244632158) (lf 128657222615126)) (node (lf 58827831877675) (lf 999917878962077846) (lf 3424567) (lf 58827831877675)) (node (lf 35737953558553) (lf 1585318752055590944) (lf 3416479) (lf 35737953558553)))) (node (node (node (lf 873787397950718084) (lf 1531963) (lf 62129454243881) (lf 12080701492)) (node (lf 47830836371475) (lf 11806208975238779568160) (lf 9372026984762366017742) (lf 126456051843126)) (node (lf 2886000675) (lf 1679437) (lf 1157564759124345024) (lf 136355146301546)) (node (lf 15906218155) (lf 1558297154291458074) (lf 3408201) (lf 15906218155))) (node (node (lf 79790579942186610048679940) (lf 106115557187765) (lf 61030211084331) (lf 819217)) (node (lf 119307280507029) (lf 46734412161093) (lf 9445818464107209818288) (lf 109964048269376)) (node (lf 30239724216359) (lf 14966989007) (lf 3227913) (lf 30239724216359)) (node (lf 1450033) (lf 139103053766861) (lf 3408225) (lf 1450033))) (node (node (lf 1695919) (lf 35738356244511) (lf 62129722662957) (lf 98967321215016)) (node (lf 1286173) (lf 7896134315035445444742) (lf 136904768684216) (lf 14362001492)) (node (lf 8486285992611741450374) (lf 1794263) (lf 3522847) (lf 8486285992611741450374)) (node (lf 1396149973103861782) (lf 140202699612319) (lf 3375473) (lf 1396149973103861782))) (node (node (lf 10403111059) (lf 105015911309471) (lf 69826572574767) (lf 12080283700)) (node (lf 12819112095) (lf 7969930299079227113608) (lf 1720444884026638398) (lf 14630551642)) (node (lf 102815948431523) (lf 48934106603545) (lf 3391803) (lf 102815948431523)) (node (lf 106115288719541) (lf 13134568226422339960868) (lf 3441023) (lf 106115288719541)))) (node (node (node (lf 1220741) (lf 105016045559963) (lf 57731139051561) (lf 14362402902)) (node (lf 100615985504407) (lf 9445602264933595545776) (lf 9372026984762097385646) (lf 139650191573046)) (node (lf 93469629776035) (lf 15906480331) (lf 3195139) (lf 138555109113976)) (node (lf 15906349229) (lf 14832853147) (lf 3195211) (lf 15906349229))) (node (node (lf 7379454313395251101828) (lf 139100906021045) (lf 130307900137643) (lf 98966247473176)) (node (lf 1269787) (lf 112163408068740) (lf 991317) (lf 126456722931776)) (node (lf 56628540137507) (lf 16040714439) (lf 3260685) (lf 56628540137507)) (node (lf 62125695672361) (lf 6376087639) (lf 3514795) (lf 62125695672361))) (node (node (lf 401425) (lf 69823350956087) (lf 139104396091597) (lf 109962437656616)) (node (lf 12684861595) (lf 1646665) (lf 141304224522429) (lf 15704342612)) (node (lf 89464347826477860678565896) (lf 1794195) (lf 3457321) (lf 89464347826477860678565896)) (node (lf 104465954168998) (lf 1004422578034032798) (lf 3482023) (lf 104465954168998))) (node (node (lf 83417800140907063963435012) (lf 140200551833775) (lf 140203907735787) (lf 128654940913716)) (node (lf 12819095703) (lf 1663051) (lf 140754602934462) (lf 139652607492186)) (node (lf 129204361715875) (lf 5973385289) (lf 3375425) (lf 129204361715875)) (node (lf 136902151184567) (lf 1612345848116068390) (lf 12080685108) (lf 136902151184567)))) (node (node (node (lf 188423) (lf 855787295844155546) (lf 136904835915977) (lf 16107233392)) (node (lf 6715326495144419672198) (lf 5033730115) (lf 13577312605488510992432) (lf 117660227125306)) (node (lf 99517145063587) (lf 14832738501) (lf 3350935) (lf 99517145063587)) (node (lf 12819243183) (lf 1810525) (lf 3408215) (lf 12819243183))) (node (node (lf 1679533) (lf 139101174472885) (lf 130857655943338) (lf 109961363914776)) (node (lf 50031738740763) (lf 47834058006599) (lf 827445) (lf 139650862661696)) (node (lf 100617059377319) (lf 5436465225) (lf 3326223) (lf 100617059377319)) (node (lf 7084346957107568115856) (lf 6376054863) (lf 3408231) (lf 7084346957107568115856))) (node (node (lf 1450129) (lf 106115691405487) (lf 62129856929895) (lf 126455112319016)) (node (lf 14832378013) (lf 99135754527527676485877768) (lf 140754468700348) (lf 17046683732)) (node (lf 128104447385737) (lf 1540282755513507910) (lf 3522863) (lf 128104447385737)) (node (lf 104465886920854) (lf 6241853521) (lf 3449251) (lf 104465886920854))) (node (node (lf 810733704834072708) (lf 9371810785588751548574) (lf 140203907735727) (lf 139650057355316)) (node (lf 1318945) (lf 12175328513094859710530) (lf 141304359002305) (lf 16643981412)) (node (lf 1053937981860438178) (lf 136903762043081) (lf 3506497) (lf 1053937981860438178)) (node (lf 106115288703129) (lf 127558852591782) (lf 14362386518) (lf 106115288703129))))) (node (node (node (node (lf 1597575) (lf 136902151184537) (lf 57731273498697) (lf 16912523388)) (node (lf 47830836387863) (lf 35738356162593) (lf 140203773485231) (lf 117659958689846)) (node (lf 87045020344130017658339344) (lf 129207314800843) (lf 141304224751809) (lf 136354877866086)) (node (lf 90673421238059478307651620) (lf 52233044189259) (lf 3227975) (lf 90673421238059478307651620))) (node (node (lf 1368199) (lf 35738222026797) (lf 136904835670185) (lf 12080783412)) (node (lf 84628054252200188107210760) (lf 1630403) (lf 132507057856721) (lf 131953878499386)) (node (lf 1368103) (lf 7449731147) (lf 3383707) (lf 1368103)) (node (lf 12819226791) (lf 6241820749) (lf 3391835) (lf 12819226791))) (node (node (lf 1695879) (lf 7084401006900703232156) (lf 62129722712109) (lf 128653061865496)) (node (lf 120409073868947) (lf 98530627489893313900199942) (lf 140754200363224) (lf 128656283091016)) (node (lf 127005875298467) (lf 941365585509941392) (lf 3522841) (lf 127005875298467)) (node (lf 101167217803412) (lf 69825364418591) (lf 3359083) (lf 101167217803412))) (node (node (lf 10134659219) (lf 140200686117039) (lf 62129856897103) (lf 102266661453876)) (node (lf 4228112407) (lf 128106595147913) (lf 210015244632126) (lf 131955757547606)) (node (lf 58827831894059) (lf 1777753) (lf 3473719) (lf 58827831894059)) (node (lf 31339772715033) (lf 1585318751787155488) (lf 3359103) (lf 31339772715033)))) (node (node (node (lf 73733) (lf 1414164371881812010) (lf 57731273269289) (lf 13422878792)) (node (lf 47832446984211) (lf 11806208975238511067168) (lf 9372026984762366017710) (lf 128655075131446)) (node (lf 11208532131) (lf 100344827939109294114947140) (lf 1157564758855909568) (lf 139653681234026)) (node (lf 15906250925) (lf 1558297154224209946) (lf 3424585) (lf 15906250925))) (node (node (lf 79791760533807327459983364) (lf 139101174472891) (lf 1630363545496281162) (lf 1187940)) (node (lf 7969714099905612644488) (lf 55531042054213) (lf 9445818464106941382832) (lf 12885590080)) (node (lf 56628003282983) (lf 13893198023) (lf 3178765) (lf 56628003282983)) (node (lf 62125695688745) (lf 139103053766813) (lf 3440993) (lf 62125695688745))) (node (node (lf 927837191354318982) (lf 69823350956091) (lf 139104396091627) (lf 100066832859176)) (node (lf 6241394717) (lf 8486430125394151096454) (lf 1153058409375531192) (lf 14630469716)) (node (lf 8486322024707362447494) (lf 1761475) (lf 3277089) (lf 8486322024707362447494)) (node (lf 1396146674501730326) (lf 140202699579599) (lf 3408241) (lf 1396146674501730326))) (node (node (lf 1237139) (lf 140200551866551) (lf 69826438324327) (lf 117659824472116)) (node (lf 14966595743) (lf 8560262138234951729288) (lf 141304358756543) (lf 126458467762266)) (node (lf 129204227498147) (lf 5973401673) (lf 3506491) (lf 129204227498147)) (node (lf 101717107974313) (lf 1892455) (lf 3473791) (lf 101717107974313)))) (node (node (node (lf 1351813) (lf 103916399583387) (lf 62129453998121) (lf 819207)) (node (lf 118209782161559) (lf 9445602264933595480224) (lf 1974385) (lf 105565599039546)) (node (lf 1351717) (lf 14027432133) (lf 3219847) (lf 139654620758136)) (node (lf 1433647) (lf 14967070875) (lf 3391821) (lf 1433647))) (node (node (lf 9887797121271134814212) (lf 139100906021037) (lf 130857723322570) (lf 100065759117336)) (node (lf 50029859676187) (lf 1630279) (lf 1024101) (lf 128655746220096)) (node (lf 56628540203047) (lf 16040845519) (lf 3162383) (lf 56628540203047)) (node (lf 62126769446957) (lf 6376087631) (lf 3539297) (lf 62126769446957))) (node (node (lf 663569) (lf 69823350956063) (lf 139104396091565) (lf 11274977320)) (node (lf 14832345243) (lf 44535120453701) (lf 139104127525053) (lf 16107044948)) (node (lf 128104447402149) (lf 119861130313874) (lf 3522857) (lf 128104447402149)) (node (lf 104465954168982) (lf 1144036915530088606) (lf 3506545) (lf 104465954168982))) (node (node (lf 99516071190675) (lf 140200551833759) (lf 140203907735783) (lf 131953475846196)) (node (lf 14966579351) (lf 58829979623499) (lf 140203706269886) (lf 15435874404)) (node (lf 129205167055019) (lf 5973385241) (lf 3408193) (lf 129205167055019)) (node (lf 136901614297257) (lf 131407277777063) (lf 13422862408) (lf 136901614297257)))) (node (node (node (lf 319495) (lf 103366643761306) (lf 136904835915945) (lf 16912539772)) (node (lf 7895918115861830975622) (lf 5033746499) (lf 13577312605488510795824) (lf 119859250413626)) (node (lf 99517413499043) (lf 15906611405) (lf 3449251) (lf 99517413499043)) (node (lf 16040468655) (lf 6241869909) (lf 3424599) (lf 16040468655))) (node (node (lf 918828892453732484) (lf 139101174472877) (lf 1941613) (lf 10201235480)) (node (lf 50031738707987) (lf 56630151028807) (lf 696373) (lf 13422461000)) (node (lf 127005338443943) (lf 7583965263) (lf 3424531) (lf 127005338443943)) (node (lf 8855301943827497320592) (lf 8523604055) (lf 3424615) (lf 8855301943827497320592))) (node (node (lf 1712273) (lf 106115691405471) (lf 69826572574827) (lf 131952670539816)) (node (lf 12684861589) (lf 99135754527527676485861384) (lf 139104060407996) (lf 119861129461846)) (node (lf 8560118009301034123400) (lf 1540282755513507862) (lf 3178801) (lf 8560118009301034123400)) (node (lf 1515577) (lf 6241787937) (lf 3187075) (lf 1515577))) (node (node (lf 1237015) (lf 9371810785588751483038) (lf 140203773485287) (lf 102266795671606)) (node (lf 4362346527) (lf 120410416455883) (lf 141304358969585) (lf 16912449636)) (node (lf 1053944579064430763) (lf 136903762043033) (lf 3522881) (lf 1053944579064430763)) (node (lf 136902151184565) (lf 1071984270166769830) (lf 819205) (lf 136902151184565))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c6625984b50da1 0x1c6e1a783510019 0x14e238ec5390081 0x402085150bc2) (w 0x4de09a81370a2b 0x86a38fc25909cd 0x114401f4721845a 0x16ec1f8472388a6)) (q (w 0x14442ef852e8e4b 0x2393c001006e 0x11741f945118a22 0xdc28b85308e53) (w 0xfa298c5390a2f 0x10e421e8195062a 0x1cae11c87228a73 0x72a396c3ad007d))) (q (q (w 0x17542e0472f8262 0xfcc399c5670e63 0x23c09b47358396 0x13ec27840918122) (w 0x9c4027413788f6 0x5ac10e473784e6 0x1ce618a84d882d7 0x13a39dc4ff09e1)) (q (w 0x17a42e3473d8356 0x4ec20f83fc8b8f 0x1d0622084308e7f 0x1cf23a1c1790879) (w 0xc4c39c473d866a 0x1d160f981d88e73 0x13222c3c5db0b0d 0x17b2284c1ff0a12)))) (q (q (q (w 0x1d262cf87478bba 0xb141ae832907e1 0x148e29185928653 0x13222c9c1f50995) (w 0x17a42f3474b83ea 0x1d3e10184cc8e9b 0x17e22ccc5e50b31 0x13a3a8c5ff0976)) (q (w 0x7623a9c3d108fa 0x7b40eb475583ee 0x1d661dc84e88eaf 0x13223adc37d098d) (w 0x5040ec475d83fe 0x178e2f285e28ebf 0x75a290c5210aa9 0x8d410d455583e6))) (q (q (w 0x1d8e12a81ca8ec3 0x15d23b2c4270e9d 0x72a2bac5610bd2 0x1d9e2f6851f0aca) (w 0x139a3b4c421098d 0x115c01f47478e8e 0x1db60ff84ca8ed7 0x132a3b7c1270e89)) (q (w 0x1064263477183e6 0x1dd60d3804e8ee7 0x1d4e279875309e9 0x13943bbc74d0b55) (w 0x1dee16583f88ef3 0xf3c3bec48909e1 0x1e061df84e88eff 0xfca3c1c2c106b9))))) (q (q (q (q (w 0x1daa3c2c465080a 0x69c13f476b88aa 0x17742a9478781f2 0x1e2623984e48aa7) (w 0x13722abc5250aad 0x7cc266478b847a 0x15462a881508f1b 0x1e3e2dd85e90b15)) (q (w 0x1476020851d0a79 0xfa29ec22d0385 0xb041f8479188aa 0x91412187908f27) (w 0x1e560dc81548f23 0x132a3cbc5e90b35 0x17742cf4799840a 0x1e763a4835c8f37))) (q (q (w 0x1e7e16083bf0f02 0x127a3d0c25509d1 0x11d439d449f887e 0x1e8e09381d88e77) (w 0x16423d2c2050991 0x4e40ec45918baa 0x1ea611e81c48f4f 0x1952396c3af0e59)) (q (w 0x19723d5c4070812 0x1eae3d586c5082a 0x1eb636484150cbd 0x136426d823f0e59) (w 0x1ebe12084dc847f 0x1b8a3d6c7ad0df5 0x12ba3d8c6e1080a 0x104432d447988f2)))) (q (q (q (w 0x104c36147b3882e 0x1eb63d687b30caa 0x71a3d9c31d0569 0xad20e9c10f03a6) (w 0x1c9a150c2a10622 0x2ec05f82fb05ee 0x5a41c6838b0f6b 0x144c28847b782ca)) (q (w 0x144e29780368a23 0x94e07f8253051d 0x126c2e685e90e49 0x1c9604481ce8a5f) (w 0x1592298c5310081 0x1d1e12a81cb0e8e 0x13223dcc4f909b1 0x7323ddc4190a0a))) (q (q (w 0x1efe04487bd8496 0x128a3e0c46f07e5 0x11bc1f847c3868a 0x15fa3e3c2c10f8b) (w 0x13ec26c45258a4a 0x1f2627d84da8aff 0x13223acc24f0eb1 0xd5406447cb8406)) (q (w 0x1f3e22f84e48f9b 0x12723e8c3b507c1 0x2241af47d38372 0x18ac25d862e8fab) (w 0x149c2d583e28c57 0x224082835f0b36 0x168c2da85688a4f 0x13b612c84ec8b37)))))) (q (q (q (q (q (w 0x17b4317c5dd0b7d 0x15962ee85648faf 0x1d9e12a87670f41 0xdd43ecc34507c1) (w 0x1f7609883f28fb7 0x13923efc37d0999 0x147e2df851f0bda 0x13ca2dfc37f0f31)) (q (w 0x72c1f9824908b6 0xfc22b0c5610b76 0x7e405847e188ba 0x1f962f185ac8fc7) (w 0x179c3f3c5e90b99 0x16aa3f4c49b0bcf 0x16d42d947eb8f2e 0x1fb63bb83e28b67))) (q (q (w 0xfc217ec7cf05f9 0x16843f7c5d50b82 0x1fce16087f186ba 0x1fd6004800b06ad) (w 0x1f5412a859b0399 0x13923fbc08903ca 0x119416087f98f3a 0x1ff612784e68ff7)) (q (w 0x1f3a2e9c5d50ba5 0xdbc3ec47ff8fd2 0x20062e9857a8fb3 0x13ee27d847709e1) (w 0x7322b5c5810ad5 0x17742c748038aca 0x201628084ca8b1f 0x15123f7c7ef0bdd)))) (q (q (q (w 0x17c427245458bba 0x128a403c5a30b6a 0x13e427848098372 0x19c425f86d09017) (w 0x19b42fd8790901b 0x19c2407c57f09ba 0x14da3c8c6010f22 0xf4427a45378bbe)) (q (w 0xc6426c45df84ee 0x129e2538811868e 0x204e25f84bd0da1 0x12ac2578455068d) (w 0x12962528810902b 0x204630984bb0c31 0x4da3b4c37d0ed1 0x9c42794137879e))) (q (q (w 0x9c3ba481788fa 0xf441b183ff0eeb 0x13ec3b9841909e6 0x4dc31584ff08ee) (w 0x11de25d865686c7 0x1b4a40cc4bb0d09 0x90c0de481b8976 0x1cd2258c7c90962)) (q (w 0x195c39ac1eb0262 0x1abc36986850c7e 0x9a412487ab0976 0xdfc278845b04ee) (w 0x1da41a782cf06ca 0xf441b180f509fe 0x1eae09b862b009e 0x80c3e4c4bb0cd9))))) (q (q (q (q (w 0x204c3d584230992 0x80c33847ab89fe 0x154240ec4230992 0x4542b081170bd2) (w 0x1c6c098802b081e 0x1b0c321865b02fe 0x115c300868b0dee 0x13240ef820b0962)) (q (w 0x13c1e8873b0ed2 0x20740a781370c56 0x53e1b184ff1026 0x1bdc32187350cb5) (w 0x53c20186b30d16 0xd941bf87ab103a 0x116c252834f059e 0x9a413b80f509e2))) (q (q (w 0x13fc3b4804f07a2 0x1cdc124881306c6 0x14c20a7c62b026e 0x83c19382f7044e) (w 0x1edc1c583f3017a 0x15b42d385c1071a 0x159c1ce85e50baa 0x72c37c84dd0ac6)) (q (w 0x4c42278791019a 0x196c256876b03c6 0x185c31686f70d42 0x1bb4359868b0bfe) (w 0x5fe20184a70c02 0x82e16c82d707c1 0x82c1f681170391 0xe74070866d0d7e)))) (q (q (q (w 0x38c201876909ba 0x203c2fd843f0ed6 0x16ac2e083f50976 0x159c2f485d50b72) (w 0x92440981cb0ac2 0x129c25684030766 0x13c409b8769102a 0x67423e84ff0c56)) (q (w 0x18ea105c131029e 0x78c0f384cb06fe 0x99c27f820b03be 0x20540bf8477029e) (w 0x99c13a84f10766 0x53c0cb847d033a 0x204c1a682490e6e 0x18ac3b4813706c6))) (q (q (w 0x20540bf881909fe 0x99c13a84f10766 0x53c0cb847d033a 0x204c1a682490e6e) (w 0x18ac3b4813706c6 0xd8c0bf881b09fe 0x1cdc124834d1026 0xecc13a8267032e)) (q (w 0x13c409b8769102a 0x67423e84ff0c56 0x67440a8423029e 0x1da4315814f08fa) (w 0x13fc3a9813709fe 0x1f2a09bc1370c56 0x204409b414f8846 0x78c12581ca826f))))))) (q (q (q (q (q (q (w 0x82e18d834682ff 0x71c0e180df00f5 0x102c221849a859f 0x9fa16bc34508ba) (w 0x13bc3c342d981f2 0xd1e1b281d703b2 0x36408580ed03ad 0xb9c1a384ca86c7)) (q (w 0x7e404b83630162 0xec01e8246868f 0xd8e3f784e6848f 0xfb6044837306c1) (w 0x9ea23bc7e90e3d 0x116213dc27d0092 0x1a0213ec03b0072 0x1c7c27384a5849e))) (q (q (w 0x12c620987d2894f 0x14a22a8c14103a9 0x14e2294c0410a6e 0x356110821901aa) (w 0x1b4229cc5e30b9d 0x109c3ef45618966 0x16e63f385ba8ac7 0x167c1af45bb8936)) (q (w 0x1014368459f8bba 0x178e409866c8b83 0x4222b0c5610db1 0x1392068c0eb01a2) (w 0x4d41f940eb88de 0x1c6e3a487d48bd3 0x2c239ac0890c7d 0x127239bc0310702)))) (q (q (q (w 0xadc178473b8bce 0x110436a47498676 0x1e4621384c88ea7 0x109c267c381099d) (w 0x1f7e11784da8f57 0x1b6c3f3c4b70da1 0xe8e1d186ce901f 0xac2408c3c306b9)) (q (w 0xa6e16e82df0536 0x102158c18d02f9 0x5c410c45378a6e 0x17262f285c8902b) (w 0x139a2e0c5c10da5 0x179c27348198492 0xa8600c82a0903b 0x48a068c05b01a1))) (q (q (w 0x6415a4123802e 0x536013814c856b 0x492085c05b0215 0x1740df4017802e) (w 0x52e013814a824b 0x27204fc025013d 0xa439e409d804a 0x16e02d8108837f)) (q (w 0x6f2019c0230065 0x5403e405d80ba 0x5600a807a80fb 0xd203dc05f0691) (w 0x6415940238046 0x42601482d0806b 0xb4a0dec0290599 0x17c1a542b38052))))) (q (q (q (q (w 0x6600c87b2859b 0x1f7a02fc05f0415 0x4403a420b8a0e 0xb6007802c8023) (w 0xb22017c00f005d 0x8416340758042 0x24e00e80928043 0x6ea083c053020d)) (q (w 0x82439b41bb80aa 0xb2610487aa858f 0x200ec01d0121 0x146c00040918a32) (w 0xb4629a80368003 0x10201bc533006d 0x14fc03240418a76 0x3a62a680e880cb))) (q (q (w 0x61a169c559030d 0x15740cd41878ab6 0xc3e2cb830e8337 0x168a169c5d505a5) (w 0x16d42d443498b6a 0x14662c085468697 0x3a228dc5810ae1 0x16040c340e98b02)) (q (w 0x66e2c0819a830f 0x169a299c5e50ad9 0x179418745358bca 0x1962ee8064861f) (w 0x14b229dc5e10b29 0x176c048452d8bb6 0xb462e582d08123 0x150a020c5cb0081)))) (q (q (q (w 0x15cc000453f8ae6 0x96012800c8003 0x32023c0470019 0xa40064027804e) (w 0x10e021800c8053 0x32022c0450019 0x186c00645438c32 0x1536306800c8a8f)) (q (w 0x322acc60f0019 0x187c006455b8c46 0x15b6309800c8abb 0x322b8c6150019) (w 0xc027400d8c3a 0x16002804e8007 0xb2003c007009d 0x6c017402d8036))) (q (q (w 0xb6028802c8037 0xca00dc0510035 0x4c011402f8026 0x8e30085428027) (w 0x1532019c6030a8d 0x17dc2ac404f8bea 0x150e304855a80a3 0x15b22a3c6070ab9)) (q (w 0x17f42b8454d8bf6 0x36302800c8ab3 0x54c00d83710fa9 0xa2a2adc1e30262) (w 0x78c09881cb0aea 0x7ac148455d8496 0x63421e4291820a 0x78c145456d886e)))))) (q (q (q (q (q (w 0x107426645718496 0x7140c881228ae7 0x9c2004191838e 0xec06445818052) (w 0x7ac0f186368b2b 0x193c0f286328b2f 0x16400945978b2e 0x16607b809e8027)) (q (w 0x168e023804307b5 0xf4e1eb804b07a5 0x12541ebc04907b5 0x96427445a7866e) (w 0x1a5c3d0867e8b53 0x172e22e842e8b6b 0x129627485a90949 0x16a612782590d01))) (q (q (w 0x1002252c4a50b69 0x6a408a45b5828a 0xcfc29845d5834a 0x5e406a45db8686) (w 0x194c20986b881ab 0xcb419982f08bbb 0x1bac1da86f4865b 0xee41df86de8bc3)) (q (w 0x90439145e18bc2 0xb4a120c4d909ba 0x42c142d38892 0x11260dc855c8003) (w 0x157637083b50dd9 0x160e02b805307cd 0x1c9a2f2c41d098d 0x7e426545f5817e)))) (q (q (q (w 0x6cc0b282d28bef 0x12820d9c11b044e 0x7a414541af835e 0x14942f942d38372) (w 0xda41b786be8bfb 0x11943bc87da8c07 0x181e2d983e08c0b 0xa42304c1310f81)) (q (w 0x25c0eb460d8372 0xe841a083e08c1f 0x4bc09585148683 0xd1422f849a8c27) (w 0xd141bd83e08c2b 0x146e28d85f28c33 0x126a30dc72309b5 0xb7a30ec44b0686))) (q (q (w 0xc01342df8056 0x3fc146461f800e 0xe042f24623844a 0x1c9e1d787ae8dbf) (w 0x1be239bc24f0d65 0x1ad239ec6fb08be 0xdf42f247ab88ca 0x1ece1bf85f68f5f)) (q (w 0x1f7e35e824b0d29 0x1c9e3938723047d 0xd7a40fc11302f5 0x11943394821877e) (w 0x18c1af48238cee 0x2096030835e80c7 0x13a1d1c3a90745 0x189c0018007000a))))) (q (q (q (q (w 0x189e082828c8753 0x14cc2bb48278456 0x20a61fc86e28aef 0x10608380410a9d) (w 0xf9a083c0bb0719 0xdbc1a287d9019e 0x41e1d28106819f 0xb4a2a7c24f09d1)) (q (w 0xaac03a4225844a 0x1f8a169c2df05ba 0x15ca3f1c09706fe 0x10743bd45738702) (w 0xb4e01582d28ef7 0x176a2c5c7970b15 0x1fbc3c4405780ae 0xd722edc473057e))) (q (q (w 0x162c16d42b98572 0x1e2629285b68b17 0x189a296c52d006d 0x113424e4627849e) (w 0x7ac082828e889b 0x1fbe0da84a28f2f 0x13943e784650e05 0x11ac15e87f89057)) (q (w 0x1400380248ff3 0x14f60fe853c905b 0x27a417c1f303a9 0x1d140ea806704da) (w 0x68c158483183e6 0x882158c21b043e 0xfa0c5c21b0316 0xaca419c243048a)))) (q (q (q (w 0x742159c2a70656 0x15ac0a980a7050e 0x16842d285210a32 0xb04207802b07da) (w 0xb720e8c1310112 0xefc25242878f1e 0x17ec25d86008657 0x14663c4828c87db)) (q (w 0x1f6a2fdc41d0379 0x1f82300c7830fd6 0x6e42b847898582 0x1f6e1da87d88f1f) (w 0x188a1e2c3c50ff1 0x12dc2a34623849a 0x1fe62b581ce8a8f 0x86a41ac4bf0a99))) (q (q (w 0x13a41c68249016a 0x52c20048378772 0x20ee20f84cc9073 0x20f60bb82710441) (w 0x10e241fc1ab0501 0x14b401648418342 0x210e1a284a08a5b 0x14143b948458372)) (q (w 0x212611a81c8908f 0x140e281826509e5 0x492425c1a70299 0x141c2644125833a) (w 0x213e1da835e909b 0xd7a428c3c309d1 0x1fc3d148538786 0x5340d488408f47)))))))) (q (q (q (q (q (q (q (w 0x215604d81dc9083 0x3a605e824d01d1 0x292126c47f09e5 0xefc1f040a58112) (w 0x216625d854c90af 0x216e1df83690fed 0x7140e482030245 0x216642c802290bb)) (q (w 0x5ea42fc0d70195 0x20d402748618312 0x20d61e184e4809f 0x1c8a395c3ed0e55) (w 0xfb401f472387da 0x1cb61f6872c807f 0xb3a3b5c3ed0ed5 0xfb42c042cf87da))) (q (q (w 0xa61f680288b03 0x11a013c3ed004d 0xfb4012404787da 0x10e1f68042804b) (w 0x1122d1c3ed0b45 0xfb406a404587da 0x9061f6824081ab 0x8fa30fc3ed0c3d)) (q (w 0xfb4393423f87da 0x186e1f6861a8e4f 0x20ca416c3ed1059 0x6dc29843ed87da) (w 0x71c03582ce9067 0xbcc15982ee90c7 0x76407a809e8567 0x99c279486583aa)))) (q (q (q (w 0x21a627e88678916 0x9a61e8826909e9 0x10ba09fc13f07f5 0x1372435c44505ee) (w 0x1daa436c723048a 0x21be26e84d90472 0xba438c34b0be1 0xfa439c203040a)) (q (w 0x8cc01f4875832a 0x37c43a42318462 0x10ea06fc1c70386 0x15dc107423382f2) (w 0x75a2bbc24b0ae2 0x10ba425c1d91096 0x8d410c442f8882 0x21de0fb84c890eb))) (q (q (w 0x4143f648798846 0x21f6063821e90f7 0x5660ee815903ad 0x21fe0e38067059d) (w 0x1e5601581eb0f29 0xf1e04383c706bd 0x220614081130441 0x1e82419c1b11065)) (q (w 0x207425848838772 0x15ac3b1481d88be 0x102409883f30b8a 0x43c091488583c6) (w 0x20861b48820910f 0x6a444c0170229 0xfac3e1401b8a56 0x163c2e9815505be))))) (q (q (q (q (w 0xf9c2d785b10aa6 0x7ac08281b9068a 0x13aa0aac4150056 0x13f43c543eb8fae) (w 0xbce21382f2882b 0xb2295c13903a9 0x8d426f402d8a52 0x223608881229117)) (q (w 0x18523fcc7f90b89 0x244254615882e 0x762447c2cf10fe 0x752448c09703e2) (w 0xefc3e7426f84de 0x29c3d181509127 0x13723d1c5450aa6 0x1430f4895845e))) (q (q (w 0x1dd631587748c3f 0xc00380050b01 0x1c01948978c56 0x226631580050006) (w 0x207a430c11110c1 0x11fc20041a18342 0x226e23784e6903f 0x1023c4c40b0f11)) (q (w 0x7c309404180a6 0x7460f181d0803f 0x123a169c37905a5 0xcaa246c48d009a) (w 0xdcc0e8432b850a 0xdce315861e83a3 0xc40af448f8352 0x187e07a81be8c27)))) (q (q (q (w 0x1e0a44ec1ab0921 0xb0415783450b16 0x13ca157c369080a 0x1214278458b890e) (w 0x9d42c5489f879e 0x4f609e81d49143 0xfc420484050cbd 0x18ac001882c9147)) (q (w 0x101c20286c8905b 0x1b603680c8880f 0x7860f081e90c9d 0x6f20f4c3690fa1) (w 0x58421847d18612 0x229e2598670914b 0x1b2454c0c3043d 0x122c27b406d81e2))) (q (q (w 0xcbc152830a89ef 0x4c420783f4854b 0x22ae1df87fa865f 0xd241b783bf0f05) (w 0x141c39348ad8b86 0x21b426c47278c56 0xfb430d486d8c56 0x22be31583ad075e)) (q (w 0x10ec21b81a502f5 0x22c612a84ea82f7 0xfae23283eb0f09 0x22ce27587d707e5) (w 0x1b6a45ac36f0f05 0xcf416e48b78976 0x187c1fd433d857e 0x187e31581d907fa)))))) (q (q (q (q (q (w 0xfc39683050735 0x18ac11c8237042a 0x18ac39184389173 0x1e40fe81c49177) (w 0x8c6315823083fb 0xd8a04ec3510139 0x1ae21b1c4650816 0x13d245ec71304aa)) (q (w 0x64c0e448bf8766 0x18ac1f684db1183 0x23161da87829187 0x1c002802907fd) (w 0x231e31583730006 0x86442fc0f310bd 0x18ac39548c9843e 0x1c8e31587228e57))) (q (q (w 0x6fa01fc62b007d 0x18ac01741bf8c56 0x1cb6315872c805f 0xd1a3b5c62b0ed5) (w 0x18ac00343478c56 0xe3158002800f 0x352002c62b0009 0x18ac12040d58c56)) (q (w 0x8fe315823e8483 0xfb230dc62b0c35 0x18ac43743ed8c56 0x37e31580de90df) (w 0x19e2315c62b10e5 0x8dc01f4679914e 0x3cc06548738472 0x13ca465c21f114f)))) (q (q (q (w 0x5d400248cd8916 0x189c2fe888282eb 0x115622a83ec8c4f 0x70a467c4dd09b2) (w 0x6e43cb48d1823a 0x11bc28f87c091a7 0x213620e884c8a3f 0x10a240ac2371029)) (q (w 0x23563d287990702 0xce1a983550065 0x235e21e856d0341 0x63c01f80d70435) (w 0x34410e418f863e 0x374103803f031a 0x141c0c78297052a 0x1de41f240d1863e))) (q (q (w 0x63e00980b081bb 0x7560a4827503a9 0xb3c00a80390245 0xa560f7813c843b) (w 0x1d7a14bc0e10029 0x142ac43e583de 0x15422acc0070006 0x229410c475f83de)) (q (w 0xc00385428ef3 0x229625d86dc8a87 0x1c022c3c587006d 0x98c0ee48d98966) (w 0x9dc42a409b8136 0x2ec2fa41398272 0x40c082852c8177 0x90c22b84da83bb))))) (q (q (q (q (w 0x115e002854284c7 0x11c6097847107e5 0x22a2259c4b30dfd 0x8e401f452d8462) (w 0xc5c17083388a87 0x1c522fac2b5006a 0x204c33c44b38966 0xe6c10a84de8cf3)) (q (w 0xbfc43984de842b 0xddc32042ff842a 0xdc431f46418d9a 0x1b42320c64106d2) (w 0x1bfa25bc4b70972 0x215625b8715916e 0x12ca454c3cb05fe 0xbfe17f84b3896e))) (q (q (w 0x137c26c822f0a1d 0xce2287c8a90966 0x19f245bc233091a 0x22ca46dc701097a) (w 0x2376382870b08de 0xfac36984bf0ce5 0x1be428f86f691bf 0x49c46d88dd11be)) (q (w 0x137c00b8213022a 0xecc25b87151116 0xb8420e8427116e 0xd401e83170466) (w 0x92420182b50542 0xb8628788a90016 0x1c4c382851f0e15 0x1c5623787f08a1f)))) (q (q (q (w 0x234a454c8ad0f11 0x191444985fd8bfa 0x1ad4371865d0e06 0xefc37348b78e12) (w 0xefc37148dd8e26 0x23861df86e091bf 0x19ea471c1311165 0x70a37fc6ff097a)) (q (w 0x80c46848e58406 0x14f40f8828091a3 0x12c0e181c9002a 0x142c256453d809a) (w 0x12dc37f405d80ba 0x12de46c8716895b 0x11ee1e5847b0be9 0x1c64386851f0e0d))) (q (q (w 0x84c08a8127096e 0x14f425642138766 0x84e004821309be 0x222c10f822d00b9) (w 0xe5c10980170222 0x109423d82ff066e 0xf418b82330836 0xad415080350076)) (q (w 0xb84026800b0806 0x174210803480bb 0x1bda02ec2e10016 0x1b0a109c6f908de) (w 0x1be437086f70f8e 0xb861e5839a845b 0x12cc26f829309b1 0xec06482e104fe))))))) (q (q (q (q (q (q (w 0xa84004800b056a 0xa4e02e804d0096 0xa4c2c9850710a9 0x324170828304fe) (w 0xa8401a803b05d2 0x12c0058009056a 0x1b4a02ec05d009a 0x19ca141c6d50a3e)) (q (w 0x197435186b5044a 0xb8625e86fa8527 0xbfe07c80f30735 0xe6c27784d910a9) (w 0xf6a20dc0090192 0x3241cd841b069a 0xa8417f803b0012 0x106e02e800b056a))) (q (q (w 0x10960d581a30871 0x237a23dc4bf0d35 0x13a427388dd08ca 0x195c22f8884896f) (w 0x1abc36886d70da6 0x1822285c6d50d0a 0x1a2c44d853d8fae 0x17d632d86f70df2)) (q (w 0x215232ec21510a9 0x222c33c46739116 0x222c44446ff90aa 0x5cc37f842710aa) (w 0x197407c80050eea 0xad41508035007a 0x17620d805d0016 0x1aca20dc1730229)))) (q (q (q (w 0xd54022465d8372 0x13bc26c46ff86a6 0x12ec25a86fc8e0f 0x17437f45618ac2) (w 0xc2ca82b48e1b 0xd540234595800e 0x1c1c1cd471786a6 0xa8417f87170b2a)) (q (w 0x158428384d88b2b 0x1c3442a859504fe 0x165615082ff00ba 0x20e2383c1310e51) (w 0xd542d1470d883e 0x13bc02e8353069a 0xa8442a821509b2 0x8040e2405d8b2a))) (q (q (w 0x9e60268278842b 0x1ab435a87890d71 0x11743f844ef8d62 0x1c4c37587090582) (w 0x1baa2cac70f0d96 0x1f1e36e86cb06d6 0x226a41cc493112d 0x6ac21b48898fae)) (q (w 0x23661aa80429137 0x2376210841d0929 0x622a3c5470045 0x17602e88e786a6) (w 0x38e07080e30391 0x1b7436982c106c5 0x23a635f86d70d9a 0x1252475c4bf0cf9))))) (q (q (q (q (w 0x10e621c843b060e 0x71224ac42502e2 0x11bc38548ed83fe 0x117c38148ef8e0a) (w 0x1aca381c8ef08ca 0x93c35b48ef8496 0x1cdc35048f18d4a 0x23ce12c86848e6f)) (q (w 0x83a0b7c16f0875 0x4840e1451b8a36 0x10dc0d2843a91eb 0x5d419b839a834b) (w 0x92c35740c98192 0x23e6033802491ef 0x160644b85b50b01 0x1a1232ec65d0cb5))) (q (q (w 0x11ec33348f791ee 0x17562ea86fe88f7 0x1b4c36688b50d7d 0x195c30686ae91f7) (w 0x61424d460d8c7e 0x1f5432241858942 0x7bc0e148fd8dc6 0x1eae3d586b883df)) (q (w 0xe6a47fc3bf0d39 0x1ad2078c0f701e2 0x1aaa480c6a3049e 0x110c24e47df8fbe) (w 0x240623789009207 0xdce1b9882d03b5 0x2406274890111e1 0x1392482c60f111d)))) (q (q (q (w 0x5fa483c54f0f56 0x81400a417f8262 0x1b32484c1c90386 0x180e30186c106ea) (w 0x1b0635084bb0d35 0x158427c801909b1 0x5fc332490b90aa 0x1a52486c64d0cd2)) (q (w 0x1c4c33186bd0892 0x17d2487c6ab0e12 0x32212cc68b04b2 0x10ec1aa88dd0096) (w 0x3260d2843702f6 0xf5a442c4651109 0x229438043d7809a 0xfcc41086e29223))) (q (q (w 0x20ac2f6879b0c5e 0x143c48887030506 0x24141d985a711ae 0x1b409388870736) (w 0x1b62aa882f00fe 0x12ec141c7370be9 0x243c20180c90a16 0x1074036841d084e)) (q (w 0x1742018035084e 0x141c28284c31216 0xc44121822309b2 0x158426f824507da) (w 0xad2036c8550032 0x137c283806d048e 0x158442a801909b2 0x32620d800480db)))))) (q (q (q (q (q (w 0x6600c867300d9 0x32608e813b0191 0x1a2c35982550be9 0xc460bc8220848f) (w 0x106e35a82550d19 0x12b2287c8bd0d21 0x10c41c45f58032 0x19e2339c045008e)) (q (w 0x107401a46798032 0x1b1c455870a8d6b 0x1af40e8864a8d8f 0x198c36586eb0d2a) (w 0x106c45b41d18e12 0x1ee425646638e0a 0x1c223dcc6790032 0x12ec12346638cc6))) (q (q (w 0x12f433a482b8a16 0x75c41588da8ceb 0x42c059809f1057 0x3c4415409f80fa) (w 0x82c26c84c3013e 0x17420187b90bea 0x1ad41aa834d00da 0xbac174803b0542)) (q (w 0x19e401a84270842 0x13a02ec2b50032 0xd54150805d0466 0x100200cc06d0032) (w 0x1cea027c333066e 0x88202ec7cf08be 0x1c0c272406d818a 0x2ce10b843a813f)))) (q (q (q (w 0x1e4a078c4ff102d 0x22b41164217915a 0x8b637086c30e02 0x19da119c7c70b29) (w 0x1e8434742a185c2 0x1e8434542b58d6e 0x1f3c28742e18d66 0x139215ac4e9056a)) (q (w 0x23bc35042e99202 0x1a14392863e85d7 0x1b441bc86428b2b 0x13bc35b43798d86) (w 0x17d619b849289df 0x5aa00cc3530031 0x3fc38e416b846e 0x1a0c0bf86ac8cf3))) (q (q (w 0x195634c86550d8a 0x19c2347c507047d 0x1ad6409866d0976 0x1b5c362c4bb0df5) (w 0xa401283648e4b 0x1c0c10b80508e77 0x115c00288990ab2 0x42624681090672)) (q (w 0x115e32b81310d09 0x62a3dcc3450d7d 0x1f74343418b872a 0x1f7a3e3c6590dc6) (w 0xa0c38047df8b52 0x6647380188507 0x205e36588430e25 0x86c10f81a302f9))))) (q (q (q (q (w 0x14dc2af81ba9057 0x9b413580048377 0x210e11b872c8abf 0x139428784650835) (w 0x44c420441b89d2 0x143c0a184388a1f 0xefc35841439082 0x1a4221cc2e90ffa)) (q (w 0x1c2a287c6a70e3e 0x223238fc7050f82 0xc1419048418312 0x5c60b8803e911b) (w 0x22661df834d0d61 0x86c10c80c302e1 0x22ae1f684de82e3 0x5c60b888150a85))) (q (q (w 0xa3a2a1c32307e1 0xfc2029c05300aa 0xfa239c473058a 0xc1421d452d8a5a) (w 0x153c33448b78a5a 0x1f341cd46678cce 0x22f60d1821a8f9b 0x22de0918111116d)) (q (w 0x36e06c80db0389 0x1c8a457c8af10d9 0x222c10ac21500f2 0x85426f48d7846a) (w 0x8f447a872c842b 0xefc45841fb83f6 0xebc39584dc91cf 0xf24278472b8e46)))) (q (q (q (w 0x9c406a804491df 0x29608280a481ab 0x196c359817f0d15 0x1b343c986be91eb) (w 0x1e0c37049018da6 0x29432149058dee 0x29635986e10d16 0x242e00280070045)) (q (w 0x1a12020c0e50081 0xcba072c4570396 0x2c2487c17f0e66 0x562058c0ed01ea) (w 0x720acc373012a 0x124248401d8586 0x4840f743738096 0x15b2248c72d09aa))) (q (q (w 0x19922b6c72d0726 0x11742174913897e 0x9e60258278922b 0x245636889150da5) (w 0x10bc371845d0dcd 0x173248bc6e10dce 0x114c0b745c78b8e 0x13420b7c72d0726)) (q (w 0xe4e11587d30a72 0x159431787930ca9 0x1b5423786dc8a73 0x84e109870088df) (w 0x3aa32ac8f30d35 0x43c01347d78fae 0x242e001890a91e7 0x20bc07a842504fd))))))))) (q (q (q (q (q (q (q (q (w 0x1d120a1c1430e8a 0x9de13b848f105a 0x1d1247cc8f90321 0x1e4c3664919804a) (w 0x222439447938c5e 0x1d142aa81270492 0xa1e14383f09237 0x197c348853d0a1d)) (q (w 0x1174387450f8e16 0x7fc402453d8e06 0x13c413c889c8cbf 0x14e43e3427989ea) (w 0x119438045398c5e 0x115426e46918df6 0x98c39688ce88ab 0x1e443242638a0a))) (q (q (w 0x134c06f81c5021e 0x50c42c84510e46 0x22bc131835506a6 0xefc47141438e4e) (w 0x1a0432987ab0b52 0x1d9a2d4c6bd0d62 0x2384345813103c6 0x221434246538e02)) (q (w 0x1c2e32984bb0dba 0x1eae32b84bb0cb5 0x16a620185a90e16 0x194433f88850d2d) (w 0x16a62d486ab0d42 0x1c9c26187250286 0x2154131834d115e 0x64c396470b8ac2)))) (q (q (q (w 0x37e3c5831f01be 0x1f1e0f9868f0a0e 0xd3403f88210dcd 0x18bc38f81270e8a) (w 0x1c0c3fe85ed0f36 0x1a9c38986d70d72 0x1f1c38582630806 0x1aba38fc56110aa)) (q (w 0x191a402c6b30976 0x14943e988d30882 0x1ff42f785f30ba6 0x110440e4647849e) (w 0x191e32388a4903b 0x1cdc32185fd0ff9 0x20143d586470e02 0x6e4220805c8bfb))) (q (q (w 0x19443528697077e 0x191e34e86ab0d42 0x1fc2cf45fd8bfa 0x10e41b4891b0bda) (w 0x1ac435786b71132 0x208437244398d7a 0x208448b459f8daa 0xfb419082f5122a)) (q (w 0xbb405581c509aa 0x128421f833b0032 0x1fc20181b90fa6 0x195c41086588033) (w 0x1d1403f859f0032 0xfc41f982b7024e 0x1e6c31785c90ba6 0x1ff42f685eb0bde))))) (q (q (q (q (w 0x10a41c081f30806 0x10e4488826311aa 0x1f1c20186470bfa 0x1c7c00cc2630a7a) (w 0x1c2c2b08855069a 0x1c4c381850e8157 0x1cb40c981c285db 0x141c0ff80de8873)) (q (w 0xd342d440df8d1e 0x1c2c05582ed01be 0x158442a82630806 0xbb617f87cc8157) (w 0x215413184bb0dad 0x143e13186fb0ac2 0x1ac22cfc56110aa 0x16a623286ad042e))) (q (q (w 0x24022fec88d1155 0x191e2f6862f0976 0x11942d486518ffa 0xefc157468f8f8e) (w 0x1a7434d86990d57 0x100c452868f0d6f 0x1a3e42a8561084e 0x1c0439b879f0dc1)) (q (w 0x109c301868f0d86 0xd342b088550f8e 0x1ada347c59f0156 0x8b445285a90ca2) (w 0x191c253453d8a7a 0x85c34c45a988ca 0x229423285a90d3a 0x23843fd86e0842f)))) (q (q (q (w 0x180c10b86c30e02 0x1e2a287c50f0e4e 0x8b20fdc50703f6 0x12ec37b4217842e) (w 0x1a3c323c6d3045b 0x2ae05586468ca3 0x85e28781fb042d 0x2ac213834d0c8e)) (q (w 0x158420186510b3e 0x12f43e440ab90aa 0x2ae05586b48b3f 0x24022fbc3810bed) (w 0x194635f86cd115a 0x17b415a84a711fd 0x212a15ac7030a72 0x64c26d45398132))) (q (q (w 0x1a3e1d6872d07da 0x13d426c827d05d9 0x7cc44742ed89f2 0x1a3c46a80df04f2) (w 0x13d444e833105da 0x13e413188af1016 0x1ade42a85610156 0x1adc0fd81ef04f1)) (q (w 0xbb41d6868f07da 0x98c457889d0662 0x158427c84f51016 0x2ae35a80ab10aa) (w 0x209a0f7c4bb0d15 0x82426641fb83ca 0x1a4069801485db 0x219447982ce81a7)))))) (q (q (q (q (q (w 0x1b0a167c35506a6 0x7ec34243318816 0x1efa0fdc6af11ee 0x7cc26446b783ca) (w 0x1c2e2ba86b68dcb 0x1abc342863f104e 0x1abc31f81e50d9a 0x10ea38fc8f70d0a)) (q (w 0x7720d2c1a510c2 0x13220dbc809036e 0x102c3c941dd8a02 0x1cd4366478b88ca) (w 0x215413186b48e6b 0x7fc0f982788f27 0x13243c986b5115e 0x9e642a80ab09f2))) (q (q (w 0x196a285c50b0db9 0x194e25d86b30ca6 0xa0a331c50b0cc6 0x131c1be87ad0976) (w 0x1f2c06f850b0cc6 0x1e4c13c80ab0d6a 0x101c328428390aa 0x1b4c36e846f0da2)) (q (w 0x194625d870088df 0x2ac14187a50d69 0x198e37286b48507 0x1332141c0ab0506) (w 0x78407247ab86fe 0x2432072c6af0cda 0x149414980e5097e 0x129c2f685f30aca)))) (q (q (q (w 0xfca072c47b0fbe 0x18dc3218405003a 0x12ec370401d8c8a 0xa4e0f982ce83c3) (w 0x1aca23dc4bb0c85 0x12ec35046378976 0xad610b82b48f7f 0xad615a84050661)) (q (w 0xad4198c3810999 0xad610289110e4a 0x71408f80ad1095 0x1cb424884cd0386) (w 0x1162248c20509aa 0x1adc3424459862a 0x135636686af0c7e 0x1a941df871b1125))) (q (q (w 0x1a7435386390cfe 0x1adc37047c78c82 0x12ec359868b0c86 0x129c2f6856509aa) (w 0x1e4c48887030f8e 0x215414182790a0e 0x1f1e1a686b50526 0x1ad23e4c0891041)) (q (w 0xa0c28387c7056a 0x2ac42a879304f2 0x6c401642b58c8e 0xf042e888170372) (w 0x8cc143862f077a 0x102c1608789068a 0x1af438986cb08ba 0x1c2431086310e1e))))) (q (q (q (q (w 0x22b4356402d8dd6 0x1a62119c6b109de 0xef634e86a51152 0x1ae4364824f0f3d) (w 0x14f21e0c6a70dce 0x1b1c3c486c3080a 0x1c0c3fe85ed0c5e 0x11bc0f083c10466)) (q (w 0xb432383c1077a 0x7e426683670702 0x1e4c13c80ab056a 0x28442a82830a0e) (w 0x81435a402d8f8e 0x2ac3e3802d0f56 0x8ce13c8910805b 0xb1400e86b703dd))) (q (q (w 0x20842c1835d0ea2 0x18bc2b28465077e 0x1f24340401d8f36 0x17b43cd801d0c76) (w 0x119425385f10b66 0x17b42b284d503c2 0x762328641094e 0x1a342f6879b11f9)) (q (w 0x1f7c00e84b711be 0x1c6c45842838c82 0x18e433f8465077e 0xa0c351869d0d2e) (w 0x1e4c32087250526 0x1ad411982790e4e 0xcc215ac855005a 0x2ac35a82b5040a)))) (q (q (q (w 0x180c1e08704856b 0x1a6435586a0858b 0xa0a198c69b0d3a 0xad416286b50526) (w 0xb439382790466 0x16a2149c79310aa 0x143a1dec6c3080e 0xb1419883bd0816)) (q (w 0x12c16643c18e4e 0x9142fe83050f9a 0x85401a84d307da 0xf04248814306a6) (w 0x22bc1988293040a 0xad416280ab0d6a 0xb439382790466 0xd34323879310aa))) (q (q (w 0x11a409983f2805b 0x145c289871d0a22 0x50e0f687a88157 0x23120f6c20d0fbd) (w 0x121c06a423386de 0x9e61b5878281ab 0x7a2106c20d0655 0x6ac13b41e9873e)) (q (w 0xa4e01e88c284ef 0x6ea068c4d701a1 0xdd4300405580aa 0x56610081588377) (w 0xd1a100c36f0f3d 0x22d42ad42b58702 0x3e00781b6858b 0x10f421283150549))))))) (q (q (q (q (q (q (w 0x1dd420088970346 0x9343bf84f107a2 0x1c1a0dbc47f11de 0x8ec0fe42a5881a) (w 0x346068820a83fb 0xb3a105c0090a71 0xdec0aa423b869a 0x56614a815882ab)) (q (w 0x132a167c42710ed 0xcae0fb82cf0706 0x14ba198c45d0da9 0xd1e202845d0882) (w 0x1421b7c0050a99 0x1460018007000a 0xf9c21f800f0f85 0xe741d384d905ba))) (q (q (w 0xabc1a281bb0c5a 0x16842c885d30582 0x3e13c879b0b5e 0xf6c07b80ef058d) (w 0xe040188427065a 0x13fc23e84f281df 0xc003836e84f3 0xdbe133858a858f)) (q (w 0x1402882af0045 0x12aa001c003000e 0x234a003c4af00be 0x80c2b286570af2) (w 0x1e94264863f09aa 0x1f72028c8f70d5e 0x17e20284b10b72 0x1afc3dc82c1068d)))) (q (q (q (w 0x109c32b43478d9a 0x1abc342805100be 0x20bc0d484f280a3 0x11041a3805104ea) (w 0x22bc36a86d108ba 0x1b6c13184f90dae 0xf2c1e682c70fce 0x3bc22b4051805a)) (q (w 0x17b43c586bf0506 0x1b5c1d983eb0a9e 0x17e35786dd049e 0xfac02f8127105d) (w 0x1abc36e824f0766 0x1b441eb82d90dae 0x19b4028880f04c6 0x14a2028c02d1026))) (q (q (w 0x15e419482c504a6 0x159429087310692 0x5fc0f185670ad2 0x1ada02fc40d0372) (w 0x19c20d4c7d50b36 0x18d4164866b055e 0x65c02f864d0352 0x19a433b83a90cca)) (q (w 0x17e1b486250c16 0x12ec361800f0df5 0xabc359400f86d2 0x109c00786b90d5a) (w 0x3e10184c90806 0xabe32181a90d15 0x18dc1b482c58976 0x3e02f800f11aa))))) (q (q (q (q (w 0x78202fc2030f21 0x9d4001400f801e 0xb3c19586c502b2 0x8ea001c4f90dca) (w 0xc0acc1f311aa 0xf3427c800f0d6a 0xa52001c3b30796 0x19bc2ac815904ea)) (q (w 0x13e4007800309f2 0xecc1e583cd10aa 0x392001c793005a 0x1fdc335863501de) (w 0x19dc332820106d2 0xecc33e86691046 0x74328400f83da 0xef4365401d81de))) (q (q (w 0x1b1400e82170816 0x1e4c001800f10aa 0x3e409802d00a2 0x204c02880030ca5) (w 0x3bc10b400f801e 0x5fc32c87b10506 0x1a1c20d85ed0aca 0x19bc37586b10dce)) (q (w 0xb41d98855001e 0x204c02887930006 0x17b43cd8820801f 0x93c3c0807f003b) (w 0x19dc35c87130aaa 0x49c1f5880c81cb 0x1e6c410807f03b6 0x19a412786670bda)))) (q (q (q (w 0xb640fb83b30cfa 0x1c5c41640ef87ae 0x14ac077855501ee 0xf5c16c80e503ee) (w 0x3be3c98003005a 0x133428688bb0031 0x16403c80ad0ee2 0x534004811303a6)) (q (w 0x1ad40f9882f0aaa 0x1e4c2d380e501de 0xb400183d705b2 0x1661f586e08033) (w 0x1b9c417824f024e 0x6433786eb0d62 0xc1eb82d9001e 0xecc40980510f26))) (q (q (w 0xe32386c1005a 0x1ad4007c0df10a9 0x11542bf40038006 0xe00185608033) (w 0x5dc06a83090879 0x109c176402d890e 0x31c41e40518702 0x210c26d402d805a)) (q (w 0x102c2dd40d589b2 0x37e22e83450f12 0x39628b867907cd 0x13d2077c10107c5) (w 0xfc207bc3cd04e6 0x20cc250414d8586 0x6c41474159868a 0x127c26f417784a2)))))) (q (q (q (q (q (w 0xa2c147822307be 0x81426741d3873a 0xfc061882a83b7 0x9c48c42178462) (w 0xa02118c35506a6 0x1d841a986ff11b2 0x1cb446b825181a6 0x8d41018121038a)) (q (w 0x64c24a881484e7 0x9ce11882730246 0x21240e1820504a1 0x8c6118823504e6) (w 0x8c41a983550a8d 0x22da118c0030d6a 0x30c3918909092a 0x8d443a88d1043e))) (q (q (w 0x8c442a81790012 0x22ba118c0030d6a 0x1ad4118885509f2 0x94613188548463) (w 0x422118c6b50462 0x34011840500a2 0xd4c37f8033072e 0x34c18d8003018a)) (q (w 0x85c415888b062a 0x23940e281210e5a 0x3600182350406 0x7cc425835311f1) (w 0xce38184ea8047 0x1c0432d840d048d 0x142c25d86f70df6 0x8c400680230213)))) (q (q (q (w 0x195a006c3550d6a 0x1b5c36e86d5103a 0x2152011c6af0da2 0x228c46f400d801a) (w 0xce381803311c2 0x1c2438987e10e1d 0x1e6c39885ed0066 0x100c15b83610b42)) (q (w 0x8c266833906d2 0xe5c03f80ad0636 0x222c18a82490abe 0x14b443a821f0e8a) (w 0x47c088810f0e5a 0x7cc0e181c50476 0x8d44688231091a 0xce00686b50006))) (q (q (w 0x234401982310211 0x3435a8003046a 0x1cb408f8908801b 0x2152019c009075e) (w 0x21f4484400d801a 0x9f4396868f031a 0x8d427c84db09ba 0xc35a800d10aa)) (q (w 0x13fc0a7400d8462 0x1ad4128800c815b 0x4260f086cc801b 0x3635a800f001a) (w 0x762007c4bf0cdd 0x352087c025004e 0x25c3d3411f8e56 0x8c60c98016842f))))) (q (q (q (q (w 0x3aa006c34d0019 0x21ca123c3e70eee 0x1992128c4df0642 0x12fc3344273897a) (w 0xa0e44487c484eb 0x211209ec26b0279 0x1b0c32d87cf0bce 0x9ae3d686fb0df2)) (q (w 0xa5621f84d30ef1 0x15a13ac2750d5d 0x1dc435a425784ae 0x18fc0f286848587) (w 0x8243d542c98d5e 0x1eaa16cc427059f 0xc5c03d42ed840a 0x18fa03dc2f105de))) (q (q (w 0x18f2177c37506f6 0xbc617786bf06ee 0x1daa184c50510f1 0x141406a886f075e) (w 0x13a218ac85501ab 0x22f410f431790f6 0x141c06888948637 0x185c316853081a3)) (q (w 0x96435043218bfe 0x98613084f484b3 0x75a194c4f910a9 0xcae0fb87550eea) (w 0x11206cc0d90531 0x1161aa817306a6 0x210448443478442 0x86c10c80c3018e)))) (q (q (q (w 0xd8633a86f8818f 0x4f21d4c40d0fa5 0x20b4195413d83ee 0x824309432b827a) (w 0x12ec4854209884e 0x6f401383fc875f 0xfec19a83fc877b 0x6f439f83bc866b)) (q (w 0x123c1fc43bd883e 0xd4c1de43c187fa 0x1e7447343bd86aa 0x62e0c5872c87af) (w 0x15421dec3bd0019 0x2cc1cd43df83ee 0x5c4228830509be 0x1334172815e8167))) (q (q (w 0x5c61df83d682bf 0xb9636686dd0d0a 0x244c46d8171001d 0x824320827505ca) (w 0x124c024819f0192 0x4ec15b83fb08b6 0x2cc1a986730e7e 0xf7c1de841f06aa)) (q (w 0x1b2007c18b001a 0x32620085810226 0xe6412888750461 0x124c1a380450baa) (w 0x6f401a86730192 0xd5400782cd06a6 0x231a01ac00d0166 0xfec0a2811300da)))))))) (q (q (q (q (q (q (q (w 0x8dc43a801680db 0x124c02285d50432 0x10741a9867300da 0x341aa80b3006a) (w 0x117c36a4017801e 0x21cc06386b4806b 0x215400b83ad001e 0x5e470826a801f)) (q (w 0x18dc00b874704e5 0x31a022c45f0bc6 0x11c35a823511a2 0xd4c42a800f06aa) (w 0x141c44a400f869a 0x3c06888548167 0x9c01483fc801f 0x3e18a800e8053))) (q (q (w 0x762063c3530051 0x1c9c08f82810986 0x9433980270086 0xd5406383530dfe) (w 0x87c0618722804b 0x22e40b7817909be 0x87c11a86b4804f 0x3400780250226)) (q (w 0x31e0d584928187 0xfec3ba80c50185 0x340128027018e 0x11447540c3801e) (w 0xd8413a82a10b2e 0xe6c39c84c1015e 0x8d4439807d075a 0x44c10f80230472)))) (q (q (q (w 0x31407a80ed024e 0x6f42c0840104be 0x30c20f841d0026 0x157c1a68027018e) (w 0x341aa80250016 0xfea012c00f0492 0x1161e08775037e 0xa61a983550051)) (q (w 0x1c5c012c02510a9 0x21cc0b6821e80fb 0x5a057c3ad0e5a 0x244401186370976) (w 0x194425d873c802f 0x107c20e80170046 0x9241408147066a 0xd34012804d0096))) (q (q (w 0x3c03e800d004e 0x2cc1ca80ae801f 0x1d0a007c07d001e 0x3c42a40178902) (w 0x5e1838016801f 0x9636d83690dd1 0x1c02007c315001d 0x165436640278e7a)) (q (w 0xd601a86d680fb 0x1c5c1cb81471101 0x34027804d0096 0x6f42da404f801e) (w 0x88402281ab083a 0x168a061c00502e6 0xd540078353069a 0x1b42fd80c8818f))))) (q (q (q (q (w 0x12407c83110926 0x2c1a683970186 0x340278355018e 0xcdc1fc404f801e) (w 0xc54027406d8666 0xccc386806c809f 0xe4441c85f5015e 0x344059825b04ba)) (q (w 0x13c007800d10aa 0x2be420821e80db 0xd342d1801707b5 0x34036835306aa) (w 0x1c842564017801e 0x3e4062804f01a2 0x12b2007c00f002e 0x3c20c80d50a12))) (q (q (w 0x1b5a007c00d009e 0x202c42a40178c1a 0x13da036c489009f 0xebc16340b384e2) (w 0x3c05987170187 0x36c08540c5801a 0x3140368004818f 0x16007800d0166)) (q (w 0x15ca036c20302bd 0xca446640b3840a 0x341e580c304e2 0x3da002c00f000a) (w 0x1600780050652 0x1542062c21d0321 0x3260a081f70c3e 0xcba068c483027d)))) (q (q (q (w 0x4c40f380890ff2 0x10a426440d58582 0x1b0c30c864281ef 0x42e38588d281f3) (w 0x1922089c5750f2d 0x1ba433086a90216 0x122c09f410b8d26 0x4c62e3849a823f)) (q (w 0x20ca09fc19508b1 0x7c40eb414581fe 0x22ac1f688c082bf 0x197414886b282db) (w 0x5be37d86430cb6 0x5ae396839102d5 0x47a0b8c7b90dad 0x13e4407411f883e))) (q (q (w 0x215427c84dc82e7 0x1f643c7839d0446 0x175c2ec85b30a4a 0xd1408f86571012) (w 0x17c32b418b8d9a 0x1b6c2bc84f911a6 0x1cd4164871f1006 0x62c35f80b30c7e)) (q (w 0x62e357868511ee 0x62a0cac1f303a9 0x62e0ca86d10882 0x178a0cfc0b30c81) (w 0xecc36a869b0316 0x1584002800d0792 0x4a415e85148317 0xae41ae8253011e)))))) (q (q (q (q (q (w 0x1e6c29281cd0396 0x78c2e885d90aca 0x136c1118576811f 0x1f0c422843f085a) (w 0x1974345824b011e 0x18b430b86c30cb6 0x215425d84f90bfe 0x47c3df81e10c6e)) (q (w 0x1f2a047c195032e 0xb1431b41298652 0x23c05987bf03c2 0x62c35a81950766) (w 0x158400683c9000a 0x23c0cf8602811f 0x158400683c90d6a 0x23c25d86f8811f))) (q (q (w 0x1eb2047c7250316 0x1774359411f823e 0x195c27c87ca8317 0x1c7c20986db032f) (w 0x67e201869b0da2 0x23c35a84030251 0x6a432741298ac2 0x104c15741bd8c66)) (q (w 0x104c32c41bd837a 0x4a40c581bd0dc2 0x2cc320819f0f7e 0x141d986b5032a) (w 0x1584006808f023e 0x11e2047c7250792 0x1dcc1ff800705c6 0x13fc20c81a7033a)))) (q (q (q (w 0x11f42b0800d04f2 0x12ca003c3cb011e 0x1372047c00710d2 0x13f4133822f02d6) (w 0xf2404780030966 0x14044334003800e 0xe0038003001a 0x207c21e841d0fa1)) (q (w 0xf240d381a3008a 0x3424383cd0796 0x11620f80d0800f 0xc00381730499) (w 0x1bfa047c561001a 0x34600684870b6a 0x2cc10284c1031d 0x1fc33d80fd07f6))) (q (q (w 0x734112828f024e 0x16942b585250396 0x42c06882b706ba 0x198412581e30372) (w 0x1ba435d86a90d26 0xb41e483b30e22 0x13e42808279090e 0x340228007049a)) (q (w 0x23c25c80030ac2 0xfec26181d4805b 0x1c12684870292 0x12e40124045801a) (w 0x13e40478045005a 0x15840068007049a 0xf3406183c90006 0x89c14540038796))))) (q (q (q (q (w 0x1e02988330a2e 0x342458003009d 0xbac34540258ac2 0x111c0da849c805b) (w 0x13e04a815e808b 0x192029c463035d 0x171c3a04065811a 0x110423181670fa6)) (q (w 0x23e1f886d2811b 0x136426e813f05fd 0x1df401280c2812b 0x1584006800309f2) (w 0x1044098842e804b 0x1b5c36881710d7e 0x90c01940d18daa 0x10c04a86b50e5a))) (q (q (w 0x13d427d835306aa 0xc405847f09f2 0x21540128561001a 0x9607189088007) (w 0x180a019c41f0f95 0x7a04ac3670bca 0x141c26d410b829a 0xc7c1d8411f847a)) (q (w 0xf5400183da8253 0x1eb41c0878c8263 0x107c064413f8806 0x52617380128193) (w 0xe8c379839f0db5 0xd3c47981c282bf 0x1b441cf86ec82cf 0x84412806482d7)))) (q (q (q (w 0xdc02b85850122 0x60414f83890a2e 0xe843a085cb021a 0xc8c1ee879b074a) (w 0xe940774021868a 0xaec15f8514806f 0x2241b8884e80af 0x147c47888b280cb)) (q (w 0x3be11584d08113 0x1b3a086c1ed0395 0x60637681738976 0x20fa0c5c22b0db5) (w 0x63e10f821901e6 0x6561c1884710a9 0x8140cec7bb10a9 0x11ec31f4195832a))) (q (q (w 0x8341cf87ec833f 0x4140d486950d12 0x149a0d1c1a90d0a 0x1a5c34f81a7873e) (w 0x6be34e869b0cfe 0x6bc08481a31009 0x98c0cf85e10c82 0x14240ca80b310aa)) (q (w 0x35c05741958832 0x8d426d876b01c6 0x2154057c50510de 0x1fb444140d7832a) (w 0x1a2c38081958772 0x1bb20d1c1050976 0x1b3a0d1c1a30976 0x68c34286dd032a))))))) (q (q (q (q (q (q (w 0x1424402819f020a 0xd9c131841905da 0x35e06b8855108e 0xc27f801902bd) (w 0x189c3674019873a 0x1a1431f86dd0d36 0x141446741958d5e 0x3120cfc39d10aa)) (q (w 0x1fea033c19100ce 0x181c2f840c58786 0x183c07680c68323 0x35a063c2050fc6) (w 0x35e0ce819f03e6 0x20bc3ab814700cd 0x14ec17e406783fe 0xaac19280750b0a))) (q (q (w 0xb7c16e838b055a 0x16ac2c785350e9a 0xac30c85af0b5a 0x190c32d83450772) (w 0xd6c25d86c30e02 0xcc24b87ad07de 0xe7c2df87af05e2 0x3b622387ee80eb)) (q (w 0x2a405181e70125 0x40405c8073016e 0x162429f80ed0a2e 0x163c2e982d30b0a) (w 0x16c417b82f90a8a 0x18641c5838d0b5e 0x24e0158345073e 0x22fc0f382770d15)))) (q (q (q (w 0x151427880a90efe 0x40403983e90b5e 0x196c015839f05e2 0x190c3d786c30066) (w 0x161a039c3b30b7e 0xb7c16980ed055a 0x16bc2d8858f0ba6 0x59423184308147)) (q (w 0x162428b851d088e 0xb7c16982ad0b0a 0xab4222830e816f 0x3b4029832105ee) (w 0x1a8405b858f0ba2 0xfa408286b304c2 0xeec1db80730146 0x14d42e480930766))) (q (q (w 0x125c3d683ef06b6 0x18b42ff839f05e2 0x196c2df86430c2e 0x1d40db86f90066) (w 0x1ce3d786c3068a 0xeec1db81010641 0xfa40768053055a 0x16b42e782df01f2)) (q (w 0x125c3d680730b1a 0x16fc321839f05e2 0x6dc37c80330cb6 0x1ebc361834500ea) (w 0x47c13e812880e7 0x15e41474093882a 0xf0c40340a38aca 0x80c26540b790a6))))) (q (q (q (q (w 0x3b622e83a88173 0xd9207cc7530da1 0x224404b815b0292 0x25e176837f018e) (w 0x406082837b07d1 0xdbc44f82690185 0xcb403d41478a02 0x56e46588748293)) (q (w 0xbca0cfc5071009 0x2c414041a38062 0xbb40ab815d1122 0x8141b381a30c06) (w 0x5c425d86c28163 0x5741c081a282bb 0xc6405883e1068a 0x5f410a803f063a))) (q (q (w 0x86c42081110312 0xe3405a821f0636 0x70c28284f90a0e 0x8d410281c500f2) (w 0x17c42d985eb0a6a 0x5760b388908163 0x59e10286cd0d0a 0xb820aec20502b9)) (q (w 0x4220d1c3b90976 0x68e0b381a302ba 0x14402787d90d05 0x14d442080cb0b5a) (w 0x92441b88750ec2 0x2c43d081a310a2 0x70c002819f0a0e 0x8140e2807700f2)))) (q (q (q (w 0xac20d1c3b9046a 0x17244688295114e 0x220c12a85eb0046 0x1dc0cf84f90a0e) (w 0x1c8c36a8505006a 0x71403c839d1116 0x141cf8235040a 0x126c02881708047)) (q (w 0x17bc0dc85d30cae 0x8c0b3883500ba 0x10fc39180350daa 0x68c1ce839f1116) (w 0x1dc03c819f0a0a 0xee411a8205038a 0x104402886be8047 0x1414011839f027e))) (q (q (w 0x5ac0b9800502d6 0x2c40c04023800a 0x57427c85e10046 0x8d400281c500ee) (w 0x8e2828725040a 0x21d410f826d0195 0x13c0654035846a 0x924275404f90be)) (q (w 0x10dc22d804f0436 0x5f439182150606 0x17840118841027a 0x44408784f902ba) (w 0x1dc01a8189007e 0x71403c81c3000a 0x13e44888235040a 0xd627c89108047)))))) (q (q (q (q (q (w 0x1cea027c23502b5 0xd3c023804307b2 0x71403b800506fe 0xa0410d4043840a) (w 0x2102023c0cb0636 0x2c439240cb9076 0xe7402185e10302 0x5f4391888b0a0a)) (q (w 0x13e401180470092 0x70c08881890a0e 0x1e40028077009e 0x139411a8205038a) (w 0x1c8c181843708b6 0x1784023804902fa 0x13e401180350086 0x21640c4803f0a0e))) (q (q (w 0x1403c804f0222 0x8140e280770386 0xc7c26e4023846a 0x62401f802309b6) (w 0x1403c8077009e 0x8d410281c3038a 0x384088885c8047 0x23240c6803f004a)) (q (w 0x8d426d84dd063e 0xe4070885c806b 0xac403482928087 0x24021861b007e) (w 0x8d426d84dd063e 0xfc0028034807f 0x10c00a885c806b 0x232401281110312)))) (q (q (q (w 0x13e40118235001e 0x1341854025806a 0xec13e8281087a 0x63c027800b01e6) (w 0x21040918875043e 0x23ea01fc2350326 0x15143cd80a50976 0x178420d86410bda)) (q (w 0x1b4c42d868c8087 0x10c0e840478dc6 0x21641a782a30566 0x10cc0bc814b07f6) (w 0x34c13e821f0636 0xfc0e4890900e2 0x7cc31584c3098a 0x8c11a81df0406))) (q (q (w 0x222c28284f90a0e 0xfe01a8005004a 0x10e32280470e11 0x11e0f7885b08f5) (w 0x1a1439a8465016d 0x11c024c6cf0dae 0x1bd40d3864a808f 0x190402386950dba)) (q (w 0x10e08480430bc2 0x10a023c0cb069e 0x13041a782a707f2 0x1baa021c005008e) (w 0x7a2023c6e700b2 0x1bb4026c5f10b66 0x11941f584eb0da2 0x1360268850809f))))) (q (q (q (q (w 0x244402786f10dae 0x20a2023c5e1008e 0x1c2437786d3009a 0x55c0a0833b008e) (w 0x20c41e98339024e 0x9b4195834f054e 0x210412488590086 0x86c2198179086a)) (q (w 0x54069827d043e 0x67c01f81c3038a 0x8d4012888b000a 0xd428284f90046) (w 0x20744698642800b 0xd427c800e802b 0xe41d8816c8047 0x2411a885d007a))) (q (q (w 0x140358023000a 0x1acc15786a0800b 0xcc436b40238dc2 0xd61e18714804b) (w 0xe61e883cf0185 0x8a01fc1a10879 0x1b82021c1f303fe 0x11e011864306da)) (q (w 0x107c026c5070eb9 0x1660b883e0809f 0x1a638083b90dd9 0xfe23f803f103d) (w 0x1d6a02dc0db00b5 0xd140804071884e 0x1e6320852680ef 0x1e0a052c0050d69)))) (q (q (q (w 0x1b3430187db0fd6 0x30a058c6bf0d9e 0x1dfc27a88cd07a2 0x34e13e84da8197) (w 0x1b8437d81bb0ded 0x3ce30e815881b7 0x1b3c36b83b50161 0x206c211835b0976)) (q (w 0x36c36140b1883e 0xd6c058855d0da2 0x2c61ce841f0846 0x36e27c83b90db9) (w 0x174c07f810301e5 0x176c48385ef01ba 0x5c435786dd08ca 0x141c27c80db0d36))) (q (q (w 0x1b44369880f000a 0x17e436786d70d7e 0x341ce86110c52 0x1bec30286c281bb) (w 0xffa079c22d0e02 0x9fc09281ab00da 0x50443f80f50242 0x2cc21383e50ebe)) (q (w 0xd3c42c406d833a 0x150c24d40f586a2 0x25a081c40508ce 0x7e430788910f0e) (w 0xe3c1a5856e812f 0x146c273410f8422 0x11fc11186dd049e 0x24484816108b6)))))))))) (q (w 0x5ec0d2843b086e 0x1434d803d0076 0x26228811f0d5e 0xfdc09d82ed002d) (w 0x15c444886848223 0x47432b80170372 0x1abc3fa8111022a 0x178dae)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11990680904179520684036),(1,2089179),(2,139104932552885),(3,35901702239992659190927823656884683787388370075652),(4,626472924181683588635993481300),(6,16711991515),(7,139654688628923),(8,10182836931263069331474),(9,13423149193),(10,792327569009770692152431984681),(11,29232809516106063042906235473575351774656300810299),(12,1148554810351853661),(13,215509111078921),(14,1724948482110431254),(15,2089281327771039405301756061679620),(16,11623760832073026240460198493763882310267426529509857911708633974007971844),(17,529896372116492793978941063256),(18,1080992560879296596),(19,1144046262451822692),(20,127558852763810),(22,864793395251150911),(23,11275534473),(25,1153058409308135593),(26,314469112581547969281692196934),(27,12986931216290182045721),(28,140202699579566),(31,77077692010589831262847148),(32,193137990638882245914814242822),(33,5050849885867956800943153702748248),(34,111225344864161332294164521),(35,529896372116492793978941063253),(36,39881261968734420798584067784599855188),(38,1139547610493231285),(39,9335174024610794873001),(40,136902687924377),(41,111225344850648882534015017),(42,277322145214811609954594832390),(43,17115291237433247915540746219387142148),(44,106394327464014356654260308),(45,828761848044306584),(46,38387564223372725263777840),(47,1153058407294869673),(49,12617996333166656446483),(50,1540281106178695193),(51,616563962151501118733152485528),(52,139652607279199),(54,42208039758151441987300254151406428329),(56,1153058408234557609),(57,5192913422497790745817587712221269),(58,5192925807338940236856298293649493),(59,12987016785231851560985),(60,529884279463690378421696127001),(61,72544109439018734414512264),(62,93699647046336009430564902),(68,4746559272449313045757337442959398),(70,279806791481548300089664331817),(71,13208904645170453708870),(72,14647012050793696116740),(73,631425893781194106769270907061),(74,1153058409308405849),(75,628948803522208935405306683545),(77,968380035039019167),(78,968373986047230103),(79,14094393464882962882654),(81,11474167581911739138080),(82,16980582587),(85,267897727131297790417200844082690896016707963490189316),(86,1148554810351853737),(87,9335174030107950358696),(88,75264229449164392615977047),(89,1121523314298626201),(91,4685968440714922221590),(92,1153058408301502633),(93,15121510078609214046209153087049875460),(97,13825851550),(98,38387564200845929960104009),(99,75263565235754107149688968),(100,136904701305001),(101,1153061707843297470),(103,12987016786332302778397),(104,72544183153884652414599242),(105,9445872508402115510429),(106,3800421132487614603289),(107,9372067518258322251944),(108,77378373745326615895974037),(109,9482766001488008011860),(110,5213195834822079092888481179697236),(111,4169450608248899690569),(113,121508182917277),(114,32154084276096882158113042413897479027959986700292),(116,1072084487135500449676905406486),(117,1720444883825385566),(118,111225344855154132972478505),(119,14020088505352482988091),(120,1148554810351902895),(121,628946083992553106212995694677),(122,1761442),(123,77380440014875342367293608),(124,128650444644436),(128,12986922203042607013913),(129,111234383782268798545731663),(131,1558297154224087069),(132,1753174),(133,3991983132060480004077042327381809062998048772),(134,767599598230850711266051678246),(135,28413114401665662056882202),(137,11474167581911202209817),(143,1139547610761666741),(145,94569275629730),(148,130306960736412),(152,122609909481630),(155,1148557009912471767),(156,9408807852128412655775),(159,75264487532424295596892265),(161,1139516820879220884),(162,18776927656597554358935435526291898372),(163,1148554809949479105),(164,72544109470549429364244616),(166,13208364209916567281731),(167,1153058409979224233),(170,34155881069794665024528409),(175,16913219677),(181,14630551645),(183,96722920871109212194504764),(184,131954817794129),(186,1058459173606678686),(187,96718234826095758131191840),(189,8707921659766498492578),(191,11437445232199628939305),(194,13577312605488242360365),(195,130870204740245898366631972),(197,1134953289948307515),(200,1724930340504141904),(202,5152271839219955063518778886684728),(203,77078356174457769632104488),(205,130870278536229392593797158),(206,136905372786872),(210,1062978718233215141),(212,28413003779749664155688985),(217,128452316392185424108691497),(219,1153061708111864023),(221,34155954856781406699954249),(233,61150978803611114779619886986185605168),(237,9445854489603344867481),(238,1148554809747972280),(244,1585317102452645968),(253,96721149938618495740108825),(254,106115020071065),(256,572013783363952702),(260,9187383869000824176793),(261,8486470648993630453907),(265,1144042963648503908),(267,7932928714643200041113),(278,15435874389),(281,1540287703517159497),(285,986389485746299032),(287,1153060608667246785),(288,1153060608600146113),(291,38387342839918694712868896),(297,11806208971939909074975),(299,21103786545936685854403128440490344452),(300,579425458483194352749970784356),(305,1139547611097424053),(311,1148520721666203814),(317,1144019871287689398),(321,4685954937063872184382),(323,272378244514519280773090557960),(331,121506236637330),(333,446504301243718766543898334137896784691204),(338,13208377722364716572713),(346,5050896936354752182968313261006997),(348,12617996333166656823363),(353,140754200232119),(356,864791194214498361),(359,1121523864993865881),(360,14794631044877875544068),(363,13577366650333239763017),(364,1121514518205505689),(372,115461049885357062149365854),(373,864793389747920951),(374,1121523864993964185),(375,10201276489),(376,13423018073),(388,1139547611097129129),(395,38386863175029882284916761),(400,30226023524740091458338844),(404,17249067257),(407,13208332667674530603049),(414,99135754595086069345624072),(416,12986931216290182438985),(420,3514711),(433,4685981958109867327550),(441,1080995317913796767),(444,109961364144217),(457,2535581008154782303482700324364329),(482,4685981949864469717065),(483,12618144951954359705625),(489,139652943790294),(498,1040432131384615062),(501,38387564200851427920691238),(502,139101912670389),(530,129758144225455),(535,13355951676603929239626),(540,76473302842732160417726645),(548,34155954726159423440871465),(550,111225344864159682825420845),(555,819747498071064615),(568,13208350699117684842537),(569,13208440771110232580175),(571,314470926191660845254394208311),(594,14094177265709348806750),(598,2064564),(600,111225344864161881848815657),(618,93699647091388502942318651),(630,14093884489946221731895),(641,1148550412104114359),(644,1121528813937238197),(648,14351864145614343290884),(649,14315015698961427202052),(651,14499483139698522718212),(652,13023694084103609974816),(655,4685954937063872380966),(656,3481897),(657,3514697),(658,3547457),(665,3416379),(666,3416411),(667,14351918195407746891782),(674,3449113),(679,1720444882952659003),(681,3449129),(683,3547433),(686,119861129543775),(688,248),(689,1121514518205628585),(690,3449143),(693,3547447),(694,1139541563380834523),(697,1121523314298650777),(711,3449161),(713,1153058408301600951),(716,3416405),(717,2810167),(719,1474661),(729,3514721),(735,1153058408234393753),(736,126451421356116),(740,3416427),(745,3481969),(749,4685941425714630352969),(751,1153061706769293471),(754,1153058409308422345),(755,3137905),(756,13208364209916567019555),(763,1153058407294886041),(769,14362935385),(772,108203546810446375008264233),(774,96721149875582946310258748),(778,111225861386506745001091113),(781,1153060608599883932),(782,13577312605488242532429),(785,11806208973589243666463),(791,3449191),(800,14362542169),(810,837769594772553791),(814,864783495015989297),(815,1148554808674230453),(817,140754200363191),(840,1144046254197366884),(858,180),(879,1153058409308299417),(882,1153058409375260853),(908,121),(910,14462598659850004201478),(913,139104127639708),(915,1139547610694770881),(916,13208377722364784074790),(919,11437445230550160171049),(920,3481959),(921,2941239),(923,864793391560163391),(924,140754468577483),(928,13355951676603929239594),(930,1121496924677259414),(932,8560262138230790037575),(933,1153058409375342775),(934,3383679),(935,1121523865061073065),(940,1720444882751332411),(942,1153058409375342773),(945,11437553318590484504614),(946,1121515067961417897),(947,4685896368825085386790),(948,1153058409979502793),(949,139104396091548),(950,1153058408301600949),(951,1121496924677128231),(952,1153058408301519029),(953,1153058409979633880),(957,1121527164602867913),(960,210015244443710),(962,13208440776058035019814),(966,1121523865061089461),(970,732894659248600801855731433497),(971,11806208975237974138905),(972,1153058408301502617),(973,3449175),(974,1724930340235698246),(977,573066081850701901132260924682485511692296),(978,1153058409375244441),(982,131954818482281),(983,1153058409308414153),(985,1153058408234410137),(986,17780270328606021274209971364564090884),(987,57491281268285738268900803298793144324),(988,109958746767441),(990,11437274092115052650518),(992,13208440772759567261734),(993,13577312604388730675248),(994,13208440772759567261766),(997,1153058409375244457),(999,1720444884228071518),(1003,1616862092395864158),(1005,12987016785233059700809),(1006,13208364209916567019561),(1008,13208377722364784074822),(1010,3121505),(1012,14130714927699797540944),(1016,33249297426092078463115334),(1017,33249297426092078463115337),(1018,14631485603),(1022,1720444884026400827),(1023,314470926191660846905272549456),(1024,3023169),(1028,111225344855152482161532969),(1029,1148557009912447198),(1032,12618144953603694714950),(1036,210019539738734),(1047,1121500773102297254),(1049,18776927656597554358921924727409786884),(1053,1121523315305283753),(1056,11476992165),(1058,111225344864159680946511913),(1059,1139547611097522392),(1062,9335174024611331842232),(1064,1720444882751512638),(1066,252),(1067,12987079835627641561168),(1068,13020446866),(1069,4685864854623414050841),(1073,101167217803416),(1077,13355951676603929157709),(1078,1153060608600146101),(1079,1153060609002799291),(1080,3137883),(1089,1720444882751332407),(1091,94569275646117),(1095,69520023853918551547347096),(1097,1720444884228071511),(1101,1062978718233256111),(1103,1153061708111732943),(1104,1153061708111470767),(1109,1139540462862434485),(1111,1153060608600137909),(1117,1139541563380416668),(1128,1121499673456353443),(1129,11806425149670294888473),(1130,77380440014875341092094105),(1134,76775977100566077822804142),(1136,117656267817055),(1140,76775645018629908640464958),(1142,1121502422705283220),(1146,93698835389605563578744891),(1147,864791189650923579),(1153,111225787599531549674766384),(1154,103371644043150002978750537),(1155,115461271246285942704291899),(1159,31132533394999174846930985),(1165,5050773132073072317546843935146087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1091938,get4 s1091938 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1091938 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15cc07e87b907cd 0x9ec26a836701f6 0x48c0e083e51076 0x8140ca40fb8d36) (w 0x3ec0e381df03e6 0x21641e9806f00d6 0x120c061801701ea 0x2d410781611176)) (q (w 0x159429985b30a4a 0x17ac2f885f3021e 0x1b5c2a7824f0bda 0x141411180db0dba) (w 0x1ce426f86cf09f2 0xc4c1818301060a 0x1a6c357800905ea 0xec35a8005023e))) (q (q (w 0x2642a8451007a 0xd5a00bc3490465 0x71c447806b056a 0x1ae213800d03e6) (w 0x145c0a988d30035 0x89c11485210af2 0x78c22485670aca 0x1a1422b88f702fe)) (q (w 0x195c0dc85f90c52 0xaa40bd401b8d5e 0x109446e400b8016 0x1ce445d882f09f2) (w 0x69442088870602 0x1401d803d08a2 0x6c005806b084e 0x100c21384210dae)))) (q (q (q (w 0xf416a86d3061a 0x1144002869b023e 0x1e341c0888e8037 0x13e439c403b83e6) (w 0x220c22d86dd086e 0x159439885ed07e6 0x1a1422b817f0ace 0x1b4c32b84090076)) (q (w 0x1a6c368800d0d9e 0x114408f86af000a 0x2442a86b50036 0x80c02888628077) (w 0x135201dc6b50076 0x159403781270e8a 0xdf41c0835707d6 0x241c266824f0bda))) (q (q (w 0x36c0e086dd0dae 0x1ce426f84f90a0a 0xec0d283130606 0x1b4400686cf0da6) (w 0x47c35780050d36 0x215435a801b08a2 0x14426a401b8012 0x5fc32b82030ac6)) (q (w 0x1dba01dc6850d5e 0x93c47483eb0132 0x1b3c36986dd0772 0x5d2035c6d7001a) (w 0x5ec24287f50272 0x13e439c84370876 0x218a037c451007a 0x21641ab811d042e))))) (q (q (q (q (w 0xc24368806f00d6 0x1a6c00d8009001a 0x2c0f9811f0d5e 0xf442a8451000a) (w 0x7ac08b87a28017 0xbc4431802b020a 0x17b436680970c7e 0x1b7412787590402)) (q (w 0x103c0f986af0d36 0x11d4214403d8d7e 0x13e439c86e5086e 0x1b4c0058657007a) (w 0x6c004800d0d9e 0x2154228811f000a 0x1ce444d84f28017 0x1b7440584f90072))) (q (q (w 0x1b343ee888308b6 0x159416087310bda 0x5fc207890f0ace 0x2400686cf0da6) (w 0x1434d801b0d7e 0x2154228811f0d5e 0x1da01ec00b0d0a 0x18fc16481050a32)) (q (w 0x88c058810906fe 0x136c26586d7073a 0x13e405684d90f96 0x1a6c47b86af0d7e) (w 0x162035c203000a 0x53c265839d06ce 0x1442037c20309b2 0x144c07f80e90116)))) (q (q (q (w 0x176c2f482bb1066 0x11941b184a1030a 0x141436b81710816 0x174c2d9810700de) (w 0x17c42f9862f0a6a 0x12942f685eb0bde 0x195c03586dd0772 0x2c34288f7007a)) (q (w 0x1408f869b0d5e 0xc342fc86290c22 0x2400686cf0da6 0x6c35f885508a2) (w 0xe940a240098d6a 0x184402c83e70682 0x1afc36b85f90c52 0x374455400b82e2))) (q (q (w 0x174c24d843f0d6a 0x102c06d84e50bde 0x3436986cf08ca 0x1afc36b84f90dba) (w 0xb3a00dc50502e2 0x1c38e403d883e 0x1284251846b0896 0x4b408382530f5a)) (q (w 0x1d9c29a85d30a4a 0x17ac2f785f303c6 0x1a6c32a84a50d0a 0x1b4435a8005018e) (w 0xf432b80130372 0x18a430882f10c06 0x1b5c27c86dd0bf2 0x14140b885070d5e)))))) (q (q (q (q (q (w 0x1e06d80090036 0x1f0c24d846b0015 0x1641ce84df087e 0x17bc2f885d30b66) (w 0x141f6869b0a9e 0x1b7436886b50822 0x141c35786d709f2 0x36c28281710d7e)) (q (w 0x1ff2003c009000e 0x1b32005c8450bce 0x215c3a7863f06fe 0x195c2d9841f0202) (w 0x116c3fe800b0be2 0x1b74455839d0ada 0x1abc28286d709f2 0x4e002869b0a0e))) (q (q (w 0xa202cc7e90ff9 0x1b32014c41f11a2 0x17343a68781069a 0x10fc01486571012) (w 0x1afc368841102e2 0x93c1f685050dae 0x6c35a80050d36 0x1b7428386af0012)) (q (w 0xa600386cf09f2 0x116c01e800b0cad 0x4c2b682f10c06 0x1c36780291156) (w 0x1ad420880050d36 0x1afc0b8801b0da2 0x1b5c27c86dd0012 0x1e28386af0a0a)))) (q (q (q (w 0x1b3442b83670ec9 0x6e432b82030ac6 0x17c42e985b30942 0x1a6c1ce87fd0bde) (w 0x2435a80051156 0x141436b84f90dba 0x2e00385070d5e 0x1352009c0db0715)) (q (w 0x195c101806d0ac6 0x93c059863f11a6 0x6e36e86af0d36 0xa7c419844d0155) (w 0xe3400980bf017a 0x23c36780db020e 0x1b4400d800d0da6 0x18bc29a85d30a4a))) (q (q (w 0x17ac2f785f30aca 0x1a6c1ce87fd0bda 0xd0c35a80051156 0x18a4308800b067e) (w 0x13e436e80090bf2 0x141c35785050dae 0x6c2e0400b800e 0x1b5c28384f9000a)) (q (w 0x17b42b280070a0a 0x4e35a85f30a4a 0x1b7436780db09ca 0x1ff2014c00b09f2) (w 0xa4007869b0026 0x1abc27c86dd0016 0x21c31f400b8a0e 0x1b3410480ff01d2))))) (q (q (q (q (w 0x18742b181ad1066 0x80c06d8127093a 0x1b3c3c284050206 0x12c400686d30cae) (w 0x18bc2e985250036 0x17b42f785f30aca 0x1ad4002869b0ffa 0x10fc39180cd0da2)) (q (w 0x17e431486110016 0x141436b84f90dba 0x2e00385070d5e 0x1a6c320879d0a9d) (w 0x1b341df80050166 0x1dec1fc82b70d6a 0x116c23286d3083a 0x1b5c35780070016))) (q (q (w 0x13e428285070dba 0x1abc1da81a8800f 0x1d74366863f0d0a 0x1ebc04a86df0dca) (w 0x1e431f400b883a 0x7140f982050d0a 0x1b3c35a86cd076a 0x28c01d400f873a)) (q (w 0x6e40ef810511ee 0x195c0e2863f0ee2 0x3c03885bf06fa 0x1b3c00586d30d5e) (w 0x384476400f8d6a 0x38435a800f0027 0x80c0e2400f8dae 0xfb4436861b01c2)))) (q (q (q (w 0xa600380090d6a 0x174431f85530f29 0x195c0e28809040a 0x38421f86af0052) (w 0x3c35f841102e2 0x21b4002869b0c36 0x113c36b86d1115e 0x2435a83ed09b6)) (q (w 0x38408b88ed000e 0x1ad443683ed0c36 0x186c07180070012 0x1c35a83ed10da) (w 0x166c03240078012 0x1a1431f86cd00fa 0x2622b868503ce 0x1eda003c00710a9))) (q (q (w 0x14d42e487410042 0x17b42f581b10506 0x22402e824f00b2 0x36c36e86af120e) (w 0x18a430884f90a0e 0x3436786d50bf2 0x215435a80050d36 0x101400380f9004a)) (q (w 0x3e36986d10dae 0x1b540b883b90ffd 0x9436b800d0d9e 0x3e4010c0070da6) (w 0x1b4436b8405000e 0xc24007805f0da6 0xf9a014c6b510aa 0x18fc03b8105070e))))))) (q (q (q (q (q (q (w 0x1b342eb837f0b66 0x1abc06880df0936 0x1b7401dc1710126 0x17c1b386bf0052) (w 0x3e4202800f0ee2 0x1b5418486d7004a 0x3436786d3000e 0xa642a86b50da2)) (q (w 0x94367803b0da9 0x1b4436b840501f2 0x17c26583670d7e 0xee10186d3001a) (w 0xf635a800f0171 0x158c1c080490d99 0x1b7401e83670042 0x3c07c84050076))) (q (q (w 0x1b4c00680070dae 0x1ad410186d110aa 0x14143e540218052 0x215435a80210846) (w 0x18fc00486568043 0xdf421086630013 0x3436786d30702 0x6cc3da40298042)) (q (w 0x1abc095838b071a 0x140c1fa80190d36 0x1cc436886b5015e 0x16742d0845b0a6a) (w 0x21541da82330fe2 0x1b742fc86290c22 0x1afc20782c1006a 0x8432b86d30052)))) (q (q (q (w 0x3436783670d9a 0x170a00cc0070daa 0x64342832f002e 0x1b3c36986cd0582) (w 0x1afc0108657001a 0xe427a40178052 0x1d8c34d86dd01e2 0x92407380550496)) (q (w 0x1cbc0e781990306 0x15ac19e815302a2 0x170c2e285230aae 0x103c1b384970c22) (w 0x115c01486bf0056 0x18fc34281e70da6 0x8432b801706fe 0x1b7409b88548033))) (q (q (w 0x1b5434280190c12 0xa435f840f000e 0x5c01086570da6 0x1b7407586d48033) (w 0x12a414c4035800e 0x26c14b84e100b6 0x1ad41058143047a 0xe642a874b03ea)) (q (w 0x21bc33686230d35 0x1841ce8745003e 0x29c05483e300fe 0xe435781eb020a) (w 0x17cc2a285b30a4a 0x49c01a85ed0be2 0x1f143e082bf0576 0x1c36a85f90c52))))) (q (q (q (q (w 0xac369840f06ce 0xa435f837f0c7e 0x1b741dc80210cae 0x1b3c00c8855026e) (w 0xee43eb8017001a 0x5c42a81370dba 0x1b3c36980070daa 0x1ccc0864017801a)) (q (w 0x1a1422b869b0c12 0x7cc00281ff0dba 0x100c42a86b5026e 0x1b5426584c703be) (w 0x8432b86d3000e 0x1e640044019802e 0x6400b800d0d9e 0xb0c35a80210da6))) (q (q (w 0x141442a4017802e 0x660078017802e 0x91c01b825711a5 0x1afa014c3b9020a) (w 0xa4422863f0bee 0x111c2e985b30a4a 0x1742f785f10be6 0xb0c1b383b90f9e)) (q (w 0x184431784710032 0x3436786d50bf2 0x1b4c2068007004a 0x1b7401086570372) (w 0x6600b86d70d5e 0x642f683b90f9d 0x3436786d50dba 0x6600b86d7000e)))) (q (q (q (w 0x13cc1b983370261 0x12c2014c4f909ea 0x1b4407c87971002 0xb0435f85f70c7e) (w 0x1ad43b883670fe2 0x1b341da80290492 0x1c012800d0d9e 0x1b5c0dc86d3081a)) (q (w 0x13e40108657002e 0x1b5407c80ec806b 0x20bc35a40398dae 0x1ca446981270492) (w 0x17442ec862f0a4a 0xd43d9863f0072 0x103400386d509f2 0x1b4c01086570dae))) (q (q (w 0x1b6400b86af0032 0x9bc0938728806b 0xe4c2e8869b0c5e 0x57c0f984431206) (w 0x6401a84ad0db6 0x1c012800d0daa 0x1abc0dc86d3081a 0x8432b80170dae)) (q (w 0xe436940198db2 0xa9431785d10d5e 0x1c36a80190d0a 0x1b5c01086570da6) (w 0x200cc6d9002e 0x73c14d81190102 0x155c2b5886b02a2 0x170c2e285c90a46)))))) (q (q (q (q (q (w 0xa1c15282bb0b7a 0x19b434284570056 0x7d431f82f10b3e 0x18440ef820703fe) (w 0x103400386d50bf2 0x1ee407b86bf0cae 0x1b5c00380250032 0x343678021002e)) (q (w 0x27a000c6d90da6 0xb5c1dc85cd0e9a 0x141c28086db0dba 0x436b86d30daa) (w 0x3436780070d7e 0x636c8019002e 0xdc1e380830155 0x17dc1b3863f016e))) (q (q (w 0x17e431486110b26 0x21ac2f885b30f36 0x11cc0a685eb0b92 0xee43e785ed0c5e) (w 0x1b3400780070daa 0x174c022851f08ae 0x1b3c1dc87cf0bde 0x195c36b840d001a)) (q (w 0x5c01286d50042 0x1dc2012c0070da6 0x941be86b5001e 0x1b541dc851f08ae) (w 0x103400686cf000e 0x8432b80170dae 0x197c35a400f8da6 0x9940148854804b)))) (q (q (q (w 0x941be83810012 0x64000800f0dba 0x1b4c3678021002e 0x636c8007001a) (w 0xc42a80930d69 0x3e36c80070013 0x1a143a6881900cd 0x1eb430a84770b9a)) (q (w 0x1a6c32b86bf0f72 0x142df804f0f5e 0x215435a80f90a0e 0x3c36e845f0002) (w 0x1b6400386d5092e 0x224c2f38614802f 0x213432b86bf0033 0x1ad407c81ff009e))) (q (q (w 0x3c36e800110aa 0x1b6400386d5092e 0x2152007c0170d9a 0x117c3fe869b014a) (w 0x1abc36c80070daa 0x105c4224017801e 0x1ee4208849a8043 0x3e4002801b0d7e)) (q (w 0x138c00086d10d6a 0x1b6400386d508be 0x174c2f68565001e 0x5c2f985250bde) (w 0x234c31f401790aa 0x6e06585bf0492 0x1f6c1da83a501c9 0xd1400d86cd0c06))))) (q (q (q (q (w 0x1b3c2fc86290c22 0x59400dc6bf0006 0x21ac217874105f2 0x17642e485b30a4a) (w 0x1b3c25885cf0bae 0x13e407c841d0006 0x1a6c04680170dba 0x195c42a86b5000a)) (q (w 0x1b4400786af083e 0x1c36a84030002 0x46c0c340258db2 0xd0400d822702ca) (w 0x16cc29285bf0c06 0x5542eb85d90c7e 0x118440583b30f86 0x1a6c046802508b6))) (q (q (w 0x195c27c80050372 0x215436886b501f2 0x100c20e841f0d7e 0x436c80070daa) (w 0xc367800f0d5e 0x3ba00dc0170dba 0x57c22187db0fca 0x1b3427c86bf0db6)) (q (w 0x1b5417687a50166 0x1abc36c8001000e 0x1b7400186cf001e 0x65a003c01b002e) (w 0x7ec47b86db11a6 0x13e40c540258d5e 0x9406486e50c1a 0x195a012c63f0d5e)))) (q (q (q (w 0x13e422d87cb0042 0x1dc1d9815f1016 0x15f42e985b307ce 0xd1417780250af6) (w 0x1abc31f81050006 0x1afc194800a804b 0x436c8007004a 0x1b7400186cf001e)) (q (w 0x2152003c01b002e 0x1b64003869b000a 0x2c1c140078d6a 0x98c06b86cf026e) (w 0x141420c814f0f4a 0x1b5c052869b108e 0x1ad436c8001000e 0x111c055400190aa))) (q (q (w 0x2fc19282fb0862 0xe341c587b7017a 0x10c2003c86b07e2 0x2005c44702ca) (w 0x4dc38040018e32 0x3542f686e11106 0x1acc47a86430aca 0x53c3b687990cb6)) (q (w 0x1435082630dda 0x14143b986f70d16 0x12d437e85050586 0x12ec36188550d6a) (w 0x441ac400f8002 0x14dc00f8541053a 0x2f405f8327025e 0xe341c5810707ea)))))))) (q (q (q (q (q (q (w 0x16842cc85350e62 0x24143f982c10b3a 0x1e940ce84030dee 0xe0c2ae80a1040a) (w 0x185c2ff84bf0212 0x1435086ed0c5a 0x1b0c1ba826302d6 0x1ad40a7865b001e)) (q (w 0x12d437e88550a0a 0xc5a008c0010976 0x47a00bc6b30e6e 0x3640e2401b889e) (w 0x136c11e876b0952 0x5c28481ff047a 0xdfc38080690c86 0xdd40078011026e))) (q (q (w 0x5ac00285050d86 0x215425a86fd04c6 0x3e00084bb0d6a 0x17b4380821309d9) (w 0x1e6c0ee801b033a 0x28403280470086 0x1435082630dda 0x1bf428286e50d16)) (q (w 0x461b484bb096a 0x157400881db0c85 0x3c21087690212 0x215435a82630a0a) (w 0x425d84b50dfa 0x460ff884c801f 0x425d800f0df5 0xba4438838a801f)))) (q (q (q (w 0x27200dc39f0772 0x52403d83650096 0xf9c0678040803f 0x174c2d9835f00a6) (w 0x17b42f785f10f36 0xd1420b836b1126 0x7600e8892804b 0x3c24b81470011)) (q (w 0x22842ef80c28053 0xab4419402b913e 0x15c1f882db08ce 0x21404081350452) (w 0x72c147828d02ee 0x163c31785250f7a 0x1dc2d785b70aca 0x185c2ff8345020a))) (q (q (w 0x215400286a10c5a 0x102c00084bb0d6a 0xb401ac1e5001e 0x1bdc1ce802b0d16) (w 0x190c00281b710da 0x215427c85bf06f2 0xa435982d50d6a 0x1ca015c0010976)) (q (w 0xde00186ed09f2 0xbac000839f0069 0x190c00186ed000a 0xb5427c85bf06f2) (w 0xa401b86f70d66 0x12ec00788550d6a 0x5a405d40358002 0x9241118211041e))))) (q (q (q (q (w 0xaec21f882f09b6 0x21ac005849b024e 0x17242e987290fc2 0x16b42d8862f0a66) (w 0x5ac1a280770b5e 0x117420580350d16 0xac37c80370dee 0x16fc32180290d66)) (q (w 0x3c00184f90dda 0x1a8431686170bfe 0x12ec35a8855000a 0x5ac07940298002) (w 0x642015c00d00d2 0xd63ac83b9073e 0x1bb201bc1910a9d 0xd141ba8035069a))) (q (q (w 0x1ad442a80050d42 0x12ec01487010d66 0x137201ac00f0002 0x1d4376823f0872) (w 0x7fc11e85070056 0x425d8029006a 0x1ad442a800f092e 0x6432d402985aa)) (q (w 0x1c9c027843f0df2 0x66283800d047e 0x7f4012861b0df1 0xb5430b83830142) (w 0x3c084836b078a 0x215435a823d050a 0x1db400084bb0cb6 0xf0c06286f7009e)))) (q (q (q (w 0x3c28380190dda 0xdac25d86b510aa 0x6600080290212 0x17c42d9816b0fb5) (w 0xa4084838510a2 0x1400c8737001e 0x425d86b510aa 0x2440b182d0804b)) (q (w 0x18c06085490a96 0x74a015c211041e 0x89c144832108da 0xf9c07f88330056) (w 0x174c2d985250572 0xe9c1d5879b0a66 0x17ac2f785f10be6 0xd143c080370bda))) (q (q (w 0x18b430b85ff11c2 0x4241b583c50d42 0x1cdc359800f0052 0x9435a80050032) (w 0x6642a80010976 0x2408f8453007d 0x1ad4002800f092e 0x10dc37c402590aa)) (q (w 0x8421f845b0856 0xbd401286b31012 0x1eb41ae838b056e 0x1e6c29a85d30cb6) (w 0x16bc2d685b10066 0xd140dd83e1045a 0x13e4376855d02d6 0x12ec00c87010006)))))) (q (q (q (q (q (w 0x1ad442a800f092e 0xa4084836b05aa 0x1fc48d40198002 0xdf4084801d04b2) (w 0x17c026876d0806 0x141c002800f0df2 0x6436180110dee 0x425d86b510aa)) (q (w 0x904009861a8023 0x1c02009c507047a 0x125c00980090022 0x12ec35a8855001e) (w 0x91406940098002 0xdf42ae83e28023 0x4142be87710b66 0x190c0b7868b06ee))) (q (q (w 0x125c37b88d50892 0x8a009c6b30cb6 0x1ebc37283670aba 0x7620e80b30bca) (w 0x88c26e812909b5 0x440b5801d0026 0x125c00184f900be 0x215400286a1001e)) (q (w 0x2400c86c30d6a 0x66a008c0010976 0x2ec29b84990266 0xbe40038431017a) (w 0x1edc1c6851305f6 0x5ac435801b020e 0x1bdc00686ed00d2 0x1cdc31686170bfe)))) (q (q (q (w 0x14d42f6862f0be6 0x1ff42f585c90016 0x1be400486b30e02 0x1ad442a80050d42) (w 0x3c24b8011004e 0x8a003c0010976 0x80c2b1806d11c2 0x190c00a83770cb6)) (q (w 0x17cc29280070166 0x1c0401387370ffa 0x3c24b86f90022 0x1ad442a80050d42) (w 0x2435980190d86 0x7a003c0010976 0xdf41658765005e 0x1074345885b0dc2))) (q (q (w 0x5ac00b400b8c86 0x1e341be823b11c2 0x3c24b800b03e6 0x215400486b3000a) (w 0x2cc3218377083a 0x12ec00c86c30d6a 0x13e400e400b8002 0x1400587010006)) (q (w 0x6436186b510aa 0xe00480010976 0x7cc016811311e9 0x88c30d80e1038a) (w 0x197446a80130c86 0x13e4436805f0cb6 0x1acc00286a1092e 0xddc00b400b8dee))))) (q (q (q (w 0x11cc08540118976 0x4fc084865b07e6 0x18b42ff809700a2 0x18bc37b84970d22) (w 0xe3405f80bd0bda 0x1acc3ac85eb0a6a 0x4432186ed0d42 0x1c005870100d2)) (q (w 0x5ac00780190d86 0x140048003001a 0x425d86b510aa 0x20443a481e88027) (w 0xb64018810906d2 0xe0400988f5084e 0x1e6c2d980110c86 0x1d642f685f10aca))) (q (q (w 0x5ac005870100d2 0xc37b800d0dda 0x215400286a1001e 0x1acc00c86c30d6a) (w 0x1c00084bb0012 0xac2 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h48 h58 h64 h105 h106 h112 h114 h123 h125
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1091938 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1415,(R (R Z2646 u113 113) u123 123),(R Z3926 u114 114)⟩,⟨Z477,Z1585,Z2844,Z4064⟩,⟨(R u48 Z752 48),Z1881,Z3297,(R Z4152 u114 114)⟩,⟨(R u6 Z1060 6),Z2269,Z3620,(R u6 Z1060 6)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1480 u89 89) u125 125),Z2690,Z3977⟩,⟨Z527,(R u65 Z1673 65),(R Z2884 u64 64),(R Z4083 u114 114)⟩,⟨Z882,Z1952,Z3335,Z882⟩,⟨(R u71 Z1148 71),(R u48 Z2331 48),Z3721,(R u71 Z1148 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1523,Z2754,Z4022⟩,⟨(R Z602 u5 5),Z1754,Z3095,Z4103⟩,⟨Z933,(R u48 Z2022 48),Z3412,Z933⟩,⟨Z1306,(R u48 Z2389 48),Z3789,Z1306⟩⟩,⟨⟨(R u1 Z370 1),Z1564,Z2809,Z4046⟩,⟨(R u70 Z677 70),Z1828,(R Z3210 u122 122),(R Z4125 u114 114)⟩,⟨Z1004,(R (R Z2194 u41 41) u59 59),Z3572,Z1004⟩,⟨Z1376,(R (R u48 Z2456 48) u64 64),Z3868,Z1376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1421,Z2651,Z3938⟩,⟨Z484,Z1599,Z2849,Z4068⟩,⟨(R Z787 u112 112),Z1895,Z3308,Z4157⟩,⟨(R u70 Z1089 70),Z2285,Z3651,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1484,(R Z2696 u114 114),(R Z3993 u106 106)⟩,⟨Z553,(R u105 (R u65 Z1684 65) 105),Z2898,Z4088⟩,⟨Z900,(R u7 Z1978 7),Z3351,Z900⟩,⟨(R u71 Z1155 71),(R u48 Z2341 48),Z3739,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z311 71),Z1534,Z2760,Z4030⟩,⟨(R Z627 u69 69),Z1772,(R (R Z3100 u122 122) u123 123),Z4109⟩,⟨Z942,(R Z2061 u112 112),Z3445,Z942⟩,⟨(R (R Z1320 u89 89) u122 122),Z2420,Z3803,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z399 65),Z1570,Z2813,Z4050⟩,⟨Z709,Z1839,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4130⟩,⟨Z1022,(R u48 Z2224 48),Z3578,Z1022⟩,⟨Z1386,(R (R u48 Z2461 48) u64 64),Z3881,Z1386⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z1451 u25 25) u61 61),Z2659,(R Z3957 u106 106)⟩,⟨Z493,(R Z1613 u64 64),Z2855,Z4073⟩,⟨(R u65 Z824 65),(R u70 Z1938 70),Z3317,Z4163⟩,⟨(R u70 Z1100 70),Z2306,Z3656,(R u70 Z1100 70)⟩⟩,⟨⟨Z187,Z1512,(R (R Z2722 u49 49) u61 61),Z4013⟩,⟨Z578,Z1718,Z2911,Z4092⟩,⟨Z907,(R u71 Z2000 71),Z3373,Z907⟩,⟨Z1172,(R (R Z2377 u106 106) u112 112),Z3761,Z1172⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1539,Z2787,Z4034⟩,⟨(R u70 Z661 70),Z1796,(R (R Z3182 u61 61) u64 64),(R (R Z4116 u106 106) u114 114)⟩,⟨Z975,(R u121 (R u105 Z2106 105) 121),Z3508,Z975⟩,⟨(R Z1347 u59 59),Z2427,Z3828,(R Z1347 u59 59)⟩⟩,⟨⟨Z421,Z1575,Z2819,(R Z4056 u114 114)⟩,⟨(R u71 Z723 71),Z1850,(R (R Z3258 u123 123) u125 125),Z4136⟩,⟨Z1039,(R u48 Z2230 48),Z3596,Z1039⟩,⟨Z1404,(R (R Z2615 u49 49) u59 59),Z3885,Z1404⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1476 u89 89) u125 125),Z2678,(R Z3966 u114 114)⟩,⟨Z516,Z1639,Z2872,Z4078⟩,⟨Z847,(R u70 Z1946 70),Z3321,Z847⟩,⟨(R u7 Z1118 7),(R u105 Z2320 105),Z3708,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 Z277 70),Z1517,(R (R Z2748 u113 113) u125 125),Z4018⟩,⟨Z587,Z1748,(R u58 (R u57 Z2952 57) 58),Z4098⟩,⟨Z926,Z2005,Z3384,Z926⟩,⟨Z1181,(R u48 Z2385 48),Z3775,Z1181⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1547,(R Z2802 u114 114),Z4038⟩,⟨(R u70 Z670 70),Z1801,(R (R Z3205 u122 122) u125 125),(R Z4120 u106 106)⟩,⟨Z986,(R Z2139 u41 41),Z3531,Z986⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z2432 u112 112),Z3832,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z459,Z1581,Z2839,Z4060⟩,⟨(R u71 Z732 71),Z1866,Z3291,(R Z4148 u114 114)⟩,⟨Z1048,Z2238,Z3616,Z1048⟩,⟨Z1411,(R (R Z2641 u113 113) u123 123),(R Z3917 u106 106),Z1411⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1416,Z2647,Z3928⟩,⟨Z478,Z1586,Z2845,Z4065⟩,⟨(R u48 Z755 48),Z1884,Z3299,Z4153⟩,⟨(R u6 Z1069 6),(R (R Z2271 u106 106) u112 112),Z3641,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1481,Z2691,Z3978⟩,⟨Z549,(R u105 (R u65 Z1675 65) 105),(R Z2885 u64 64),Z4084⟩,⟨(R Z894 u114 114),(R u7 Z1965 7),Z3337,(R Z894 u114 114)⟩,⟨(R u71 Z1150 71),(R u48 Z2332 48),Z3722,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z308 71),Z1525,Z2755,(R Z4025 u114 114)⟩,⟨Z616,Z1760,Z3096,(R Z4106 u114 114)⟩,⟨Z935,(R u48 Z2025 48),Z3430,Z935⟩,⟨(R (R Z1317 u89 89) u122 122),Z2394,Z3791,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z379 1),Z1566,Z2810,Z4047⟩,⟨(R u70 Z679 70),Z1830,Z3211,Z4126⟩,⟨Z1009,Z2201,Z3574,Z1009⟩,⟨Z1380,(R (R u48 Z2458 48) u64 64),Z3874,Z1380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1422,Z2653,Z3947⟩,⟨Z486,(R Z1609 u64 64),Z2850,(R Z4070 u114 114)⟩,⟨(R Z789 u112 112),(R Z1900 u69 69),(R Z3313 u112 112),Z4158⟩,⟨(R u70 Z1091 70),(R (R Z2297 u41 41) u61 61),Z3652,(R u70 Z1091 70)⟩⟩,⟨⟨Z161,Z1485,Z2703,(R Z3994 u106 106)⟩,⟨Z555,Z1695,Z2907,Z4089⟩,⟨Z902,(R u71 Z1991 71),Z3352,Z902⟩,⟨(R u71 Z1156 71),(R u48 Z2342 48),Z3758,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z312 71),Z1535,Z2765,Z4031⟩,⟨(R Z628 u69 69),Z1780,(R (R Z3101 u122 122) u123 123),Z4112⟩,⟨Z945,(R Z2062 u112 112),Z3446,Z945⟩,⟨(R (R Z1344 u25 25) u59 59),Z2422,Z3823,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z1571,Z2814,Z4051⟩,⟨(R u71 Z714 71),Z1841,(R (R Z3236 u59 59) u64 64),Z4131⟩,⟨Z1032,Z2225,Z3579,Z1032⟩,⟨Z1392,Z2560,Z3882,Z1392⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1456,Z2660,(R Z3958 u106 106)⟩,⟨Z500,Z1617,Z2856,Z4075⟩,⟨(R u65 Z830 65),(R u70 Z1940 70),Z3318,Z4164⟩,⟨(R u70 Z1102 70),(R u105 Z2307 105),Z3658,(R u70 Z1102 70)⟩⟩,⟨⟨Z188,Z1513,Z2730,Z4015⟩,⟨Z579,(R (R Z1743 u106 106) u114 114),(R u58 (R u57 Z2948 57) 58),(R Z4095 u114 114)⟩,⟨Z911,(R u71 Z2002 71),Z3375,Z911⟩,⟨Z1174,Z2382,Z3762,Z1174⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1540,Z2788,Z4035⟩,⟨(R u70 Z664 70),Z1798,Z3199,(R Z4117 u106 106)⟩,⟨Z976,(R u121 (R u105 Z2107 105) 121),Z3510,Z976⟩,⟨Z1356,(R Z2429 u112 112),Z3829,Z1356⟩⟩,⟨⟨Z434,Z1576,Z2823,Z4057⟩,⟨(R u71 Z726 71),Z1851,(R (R Z3259 u123 123) u125 125),Z4138⟩,⟨Z1041,Z2232,Z3613,Z1041⟩,⟨Z1405,(R (R Z2616 u49 49) u59 59),Z3886,Z1405⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1477 u89 89) u125 125),Z2679,Z3968⟩,⟨Z519,(R u1 Z1644 1),(R Z2880 u64 64),(R Z4079 u106 106)⟩,⟨Z858,(R u70 Z1947 70),Z3327,Z858⟩,⟨Z1132,(R Z2326 u125 125),Z3716,Z1132⟩⟩,⟨⟨(R u70 Z278 70),Z1519,(R (R Z2751 u113 113) u125 125),Z4019⟩,⟨Z590,Z1749,(R u58 (R u57 Z2954 57) 58),Z4100⟩,⟨Z928,Z2011,Z3386,Z928⟩,⟨Z1187,(R u48 Z2386 48),Z3784,Z1187⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1561,Z2806,(R Z4041 u114 114)⟩,⟨(R u70 Z673 70),Z1820,(R (R Z3206 u122 122) u125 125),(R Z4121 u106 106)⟩,⟨Z987,Z2170,Z3534,Z987⟩,⟨(R Z1373 u123 123),(R Z2433 u112 112),Z3854,(R Z1373 u123 123)⟩⟩,⟨⟨(R Z469 u106 106),Z1582,Z2840,Z4061⟩,⟨Z735,Z1869,Z3292,(R Z4149 u114 114)⟩,⟨(R Z1051 u69 69),(R u48 Z2241 48),Z3617,(R Z1051 u69 69)⟩,⟨Z1412,(R (R Z2642 u113 113) u123 123),(R Z3918 u106 106),Z1412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1417,Z2648,Z3932⟩,⟨Z480,Z1587,Z2846,(R Z4066 u106 106)⟩,⟨(R u48 Z758 48),Z1886,Z3301,Z4154⟩,⟨(R u6 Z1073 6),Z2276,Z3644,(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1482,Z2692,Z3983⟩,⟨Z550,(R u65 Z1679 65),Z2888,Z4085⟩,⟨(R Z897 u114 114),(R u7 Z1971 7),Z3339,(R Z897 u114 114)⟩,⟨(R u71 Z1152 71),(R u48 Z2333 48),Z3724,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z309 71),Z1526,Z2756,Z4026⟩,⟨Z622,Z1763,Z3097,Z4107⟩,⟨Z937,(R u48 Z2028 48),Z3434,Z937⟩,⟨(R (R Z1318 u89 89) u122 122),Z2399,Z3792,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z1567,Z2811,Z4048⟩,⟨(R u7 Z691 7),Z1834,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4127⟩,⟨Z1013,(R Z2221 u123 123),Z3575,Z1013⟩,⟨Z1381,(R (R u48 Z2459 48) u64 64),Z3875,Z1381⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1428,Z2654,Z3948⟩,⟨Z487,(R Z1610 u64 64),Z2853,Z4071⟩,⟨(R u1 Z804 1),Z1905,(R Z3314 u112 112),Z4159⟩,⟨(R u70 Z1093 70),(R (R Z2299 u41 41) u61 61),Z3653,(R u70 Z1093 70)⟩⟩,⟨⟨Z162,Z1508,Z2704,(R Z4001 u114 114)⟩,⟨Z557,Z1704,Z2909,Z4090⟩,⟨Z903,(R u71 Z1993 71),Z3353,Z903⟩,⟨Z1163,Z2363,Z3759,Z1163⟩⟩,⟨⟨(R u71 Z313 71),Z1537,Z2766,Z4032⟩,⟨Z633,Z1794,(R (R Z3102 u122 122) u123 123),(R Z4113 u106 106)⟩,⟨Z947,(R u121 (R u105 Z2102 105) 121),Z3467,Z947⟩,⟨(R (R Z1345 u25 25) u59 59),Z2424,Z3826,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u65 Z405 65),Z1572,Z2815,(R Z4052 u106 106)⟩,⟨(R u71 Z720 71),Z1847,(R (R Z3237 u59 59) u61 61),(R Z4133 u114 114)⟩,⟨Z1035,Z2227,Z3591,Z1035⟩,⟨Z1402,(R Z2564 u49 49),Z3883,Z1402⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1457,Z2663,Z3960⟩,⟨Z506,Z1635,Z2857,Z4076⟩,⟨(R (R Z840 u89 89) u113 113),(R u70 Z1941 70),Z3319,Z4165⟩,⟨(R u70 Z1103 70),(R u105 Z2309 105),Z3663,(R u70 Z1103 70)⟩⟩,⟨⟨Z190,Z1514,Z2736,Z4016⟩,⟨Z580,(R (R Z1744 u106 106) u114 114),(R u58 (R u57 Z2949 57) 58),Z4096⟩,⟨Z913,(R u71 Z2003 71),Z3376,Z913⟩,⟨Z1176,(R u48 Z2383 48),Z3763,Z1176⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1541,Z2793,Z4036⟩,⟨(R u70 Z667 70),Z1799,Z3200,(R Z4118 u106 106)⟩,⟨Z977,(R u121 (R u105 Z2109 105) 121),Z3512,Z977⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z2430 u112 112),Z3830,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z442,Z1578,Z2834,Z4058⟩,⟨(R u71 Z729 71),Z1852,(R (R Z3260 u123 123) u125 125),Z4139⟩,⟨Z1043,(R u48 Z2234 48),Z3614,Z1043⟩,⟨Z1408,(R (R Z2618 u49 49) u59 59),Z3908,Z1408⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1478 u125 125),Z2681,Z3972⟩,⟨Z521,(R u1 Z1647 1),(R Z2881 u64 64),Z4080⟩,⟨Z873,(R u70 Z1949 70),Z3328,Z873⟩,⟨(R u71 Z1144 71),Z2329,Z3718,(R u71 Z1144 71)⟩⟩,⟨⟨(R u70 Z279 70),Z1520,(R (R Z2752 u113 113) u125 125),Z4020⟩,⟨Z596,Z1751,(R u58 (R u57 Z2955 57) 58),Z4101⟩,⟨Z929,(R u48 Z2016 48),Z3390,Z929⟩,⟨Z1210,(R u48 Z2387 48),Z3786,Z1210⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1562,Z2807,Z4042⟩,⟨(R u70 Z674 70),Z1824,(R (R Z3207 u122 122) u125 125),(R Z4122 u106 106)⟩,⟨Z993,(R (R Z2191 u41 41) u59 59),Z3543,Z993⟩,⟨(R (R Z1374 u89 89) u123 123),(R u48 Z2446 48),Z3861,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R Z472 u106 106),Z1583,Z2841,Z4062⟩,⟨Z739,(R Z1875 u5 5),Z3294,(R Z4150 u114 114)⟩,⟨(R Z1053 u69 69),Z2257,Z3618,(R Z1053 u69 69)⟩,⟨Z1413,(R (R Z2644 u113 113) u123 123),Z3920,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1420,Z2650,Z3936⟩,⟨Z481,Z1595,Z2847,Z4067⟩,⟨Z760,Z1892,Z3303,Z4155⟩,⟨Z1079,Z2278,Z3645,Z1079⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1483,Z2693,Z3984⟩,⟨Z552,(R u105 (R u65 Z1681 65) 105),Z2897,Z4086⟩,⟨Z898,(R u7 Z1974 7),Z3341,Z898⟩,⟨(R u71 Z1153 71),(R u48 Z2340 48),Z3735,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z310 71),Z1528,Z2757,Z4027⟩,⟨Z625,Z1768,(R (R Z3099 u122 122) u123 123),Z4108⟩,⟨Z939,(R Z2059 u112 112),Z3439,Z939⟩,⟨(R (R Z1319 u89 89) u122 122),Z2401,Z3801,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z396 65),Z1569,Z2812,Z4049⟩,⟨(R u7 Z703 7),Z1835,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4128⟩,⟨Z1019,Z2223,Z3577,Z1019⟩,⟨Z1383,(R (R u48 Z2460 48) u64 64),Z3880,Z1383⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z1450 u25 25) u61 61),Z2657,Z3956⟩,⟨Z490,(R Z1612 u64 64),Z2854,Z4072⟩,⟨(R u65 Z821 65),Z1926,(R Z3315 u112 112),Z4161⟩,⟨(R u70 Z1099 70),(R (R Z2302 u41 41) u61 61),Z3654,(R u70 Z1099 70)⟩⟩,⟨⟨Z163,Z1511,(R (R Z2721 u49 49) u61 61),(R Z4002 u114 114)⟩,⟨Z575,Z1707,Z2910,(R Z4091 u106 106)⟩,⟨Z905,(R u71 Z1997 71),Z3372,Z905⟩,⟨Z1170,Z2365,Z3760,Z1170⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1538,Z2781,Z4033⟩,⟨(R u6 Z648 6),Z1795,(R Z3104 u122 122),(R Z4114 u106 106)⟩,⟨Z949,(R u121 (R u105 Z2104 105) 121),Z3472,Z949⟩,⟨(R (R Z1346 u25 25) u59 59),Z2425,Z3827,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z1573,Z2817,Z4053⟩,⟨(R u71 Z721 71),Z1849,Z3247,Z4134⟩,⟨Z1037,(R u48 Z2228 48),Z3595,Z1037⟩,⟨Z1403,Z2594,Z3884,Z1403⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1462,Z2666,(R Z3965 u114 114)⟩,⟨Z510,Z1637,Z2859,Z4077⟩,⟨Z845,(R u70 Z1944 70),Z3320,Z4166⟩,⟨Z1110,(R u105 Z2315 105),Z3672,Z1110⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1516,(R (R Z2747 u113 113) u125 125),Z4017⟩,⟨Z584,Z1746,(R u58 (R u57 Z2951 57) 58),Z4097⟩,⟨Z916,(R u71 Z2004 71),Z3382,Z916⟩,⟨Z1178,(R u48 Z2384 48),Z3764,Z1178⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1544,Z2794,(R Z4037 u106 106)⟩,⟨(R u70 Z668 70),Z1800,Z3204,(R Z4119 u106 106)⟩,⟨Z981,(R (R u105 Z2112 105) u106 106),Z3515,Z981⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z2431 u112 112),Z3831,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z450,Z1579,Z2837,Z4059⟩,⟨(R u71 Z730 71),Z1860,(R (R Z3263 u123 123) u125 125),(R Z4147 u114 114)⟩,⟨Z1045,(R u48 Z2236 48),Z3615,Z1045⟩,⟨Z1410,Z2627,Z3916,Z1410⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1479 u89 89) u125 125),Z2682,Z3976⟩,⟨Z522,(R u1 Z1653 1),(R Z2883 u64 64),Z4081⟩,⟨Z876,(R u70 Z1951 70),Z3333,Z876⟩,⟨(R u71 Z1146 71),(R u48 Z2330 48),Z3719,(R u71 Z1146 71)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1522,Z2753,(R Z4021 u106 106)⟩,⟨Z599,Z1752,(R u58 (R u57 Z2956 57) 58),(R Z4102 u106 106)⟩,⟨Z931,(R u48 Z2019 48),Z3405,Z931⟩,⟨Z1213,(R u48 Z2388 48),Z3787,Z1213⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1563,Z2808,Z4044⟩,⟨(R u70 Z676 70),Z1825,(R (R Z3209 u122 122) u125 125),Z4123⟩,⟨Z1002,(R (R Z2193 u41 41) u59 59),Z3545,Z1002⟩,⟨Z1375,(R u48 Z2450 48),Z3866,Z1375⟩⟩,⟨⟨Z474,Z1584,Z2843,Z4063⟩,⟨(R u48 Z749 48),Z1880,Z3295,(R Z4151 u114 114)⟩,⟨(R Z1054 u69 69),Z2259,Z3619,(R Z1054 u69 69)⟩,⟨Z1414,(R Z2645 u123 123),(R Z3925 u114 114),Z1414⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
