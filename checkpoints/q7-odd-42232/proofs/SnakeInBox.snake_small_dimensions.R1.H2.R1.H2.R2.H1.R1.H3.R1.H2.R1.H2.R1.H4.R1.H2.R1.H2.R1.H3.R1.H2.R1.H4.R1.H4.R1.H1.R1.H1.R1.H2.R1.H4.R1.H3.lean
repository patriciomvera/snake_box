import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3522881) (lf 286739) (lf 286739)) (node (lf 97318121824393) (lf 131954818023496) (lf 97318121824393) (lf 97318121824393)) (lf 112713432342723) (lf 12986944728738600517664)) (node (node (lf 1695879) (lf 3539327) (lf 1695879) (lf 1695879)) (lf 106114751783081) (lf 6241755205) (lf 8389501005)) (node (node (lf 84628054252196339615170568) (lf 16107233392) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136902151184565) (lf 1540279456911376406) (lf 1892567)) (node (node (lf 8191210140627843104918) (lf 119858042454056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956087) (lf 51133398294605) (lf 9482770504547611443392))) (node (node (node (lf 172037) (lf 3424597) (lf 172037) (lf 172037)) (node (lf 129205167038635) (lf 128657222615126) (lf 129205167038635) (lf 129205167038635)) (lf 113812943986883) (lf 8302034753247350751392)) (node (node (lf 10403094675) (lf 13422862408) (lf 10403094675) (lf 10403094675)) (lf 103916265447573) (lf 6375989323) (lf 69826572574823)) (node (node (lf 7969714099905612644488) (lf 12483436602) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911211163) (lf 48934106505241) (lf 1040475)) (node (node (lf 8264866511433774596240) (lf 126455917625396) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551866543) (lf 139103053766861) (lf 3227913))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 12685025453) (lf 138553498501216) (lf 12685025453) (lf 12685025453)) (lf 114912455614601) (lf 991335)) (node (node (lf 117110136283283) (lf 16912523388) (lf 117110136283283) (lf 117110136283283)) (lf 12282290327) (lf 62128917192783) (lf 131407411994799)) (node (node (lf 981871590655615122) (lf 15704662122) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570810909) (lf 136903762043081) (lf 8523604031)) (node (node (lf 95119098552483) (lf 136351656640566) (lf 95119098552483) (lf 95119098552483)) (lf 106115691389089) (lf 53332690034775) (lf 3162391))) (node (node (node (lf 1417373) (lf 3449251) (lf 1417373) (lf 1417373)) (node (lf 12819243183) (lf 139654889193596) (lf 12819243183) (lf 12819243183)) (lf 129206509478091) (lf 8121098281)) (node (node (lf 87421443301523) (lf 12886007872) (lf 87421443301523) (lf 87421443301523)) (lf 66524279119913) (lf 1744981) (lf 141303419347121)) (node (node (lf 12684861589) (lf 117657945423896) (lf 12684861589) (lf 12684861589)) (lf 139101174472861) (lf 9150593986187843141784) (lf 141304358904033)) (node (node (lf 127005338443943) (lf 116561118134336) (lf 127005338443943) (lf 127005338443943)) (lf 9445602263833815416992) (lf 140202833862871) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 117661971955796) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 918844288368394372) (lf 141302345490653)) (node (node (lf 927837191354318982) (lf 1187845) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833321) (lf 15906480331) (lf 132507057873069)) (node (node (lf 119307280507029) (lf 16912539772) (lf 119307280507029) (lf 119307280507029)) (lf 106115288604825) (lf 14564384919) (lf 2039929)) (node (node (lf 35736342732825) (lf 131952670539816) (lf 35736342732825) (lf 35736342732825)) (lf 69823216672815) (lf 68725987057749) (lf 3219847))) (node (node (node (lf 1220741) (lf 3408215) (lf 1220741) (lf 1220741)) (node (lf 129205167022243) (lf 139652339056726) (lf 129205167022243) (lf 129205167022243)) (lf 127007486189767) (lf 9445746396616225063072)) (node (node (lf 29138736029715) (lf 14630469637) (lf 29138736029715) (lf 29138736029715)) (lf 103366442524836) (lf 14027448523) (lf 110620845065368920025317422)) (node (node (lf 7969822190145161560200) (lf 13422960712) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855787295844155546) (lf 53332287332377) (lf 745531)) (node (node (lf 1335331) (lf 138550545711156) (lf 1335331) (lf 1335331)) (lf 9371810785588751548574) (lf 123709890928797) (lf 3244301))) (node (node (node (lf 6198790635083801870468) (lf 3391845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906349229) (lf 136354877866086) (lf 15906349229) (lf 15906349229)) (lf 119310502109321) (lf 7584145481)) (node (node (lf 117110136348821) (lf 1105937) (lf 117110136348821) (lf 117110136348821)) (lf 31339772813353) (lf 101553901283135817486237712) (lf 9372026984762366017742)) (node (node (lf 2214830101) (lf 16644186232) (lf 2214830101) (lf 2214830101)) (lf 106115557187757) (lf 136904298930389) (lf 17249067199)) (node (node (lf 774711505958748292) (lf 109963645616186) (lf 774711505958748292) (lf 774711505958748292)) (lf 141300197744801) (lf 53332690001951) (lf 3375385))) (node (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (lf 16040452267) (lf 120410416439491) (lf 13355938164705535279146)) (node (node (lf 118208171548823) (lf 14228185172) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023577) (lf 1531272257522401300) (lf 1153054011731837104)) (node (node (lf 1302559) (lf 128653061865496) (lf 1302559) (lf 1302559)) (lf 9298023808194401697964) (lf 122610379350171) (lf 141304224751841)) (node (node (lf 127005875298467) (lf 126456722931776) (lf 127005875298467) (lf 127005875298467)) (lf 5033746499) (lf 122610245099679) (lf 3506485)))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 828759099802173576) (lf 128657088397396) (lf 828759099802173576) (lf 828759099802173576)) (lf 47833655337027) (lf 123710025113761)) (node (node (lf 401425) (lf 10201636888) (lf 401425) (lf 401425)) (lf 8855234388183685070992) (lf 14832738501) (lf 139104396091565)) (node (node (lf 101715631349909) (lf 10201735192) (lf 101715631349909) (lf 101715631349909)) (lf 7084382990303170461848) (lf 53332287348821) (lf 16711884985)) (node (node (lf 123705863954589) (lf 100067638165556) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117051) (lf 105181121517887267174711324) (lf 3416479))) (node (node (node (lf 73735) (lf 3539287) (lf 73735) (lf 73735)) (node (lf 3288703013) (lf 131956025983066) (lf 3288703013) (lf 3288703013)) (lf 8486466157489772093574) (lf 6912794663)) (node (node (lf 46732801155093) (lf 15436128358) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 13893198023) (lf 132507192090799)) (node (node (lf 102814874558611) (lf 14362484822) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026805) (lf 53332287234073) (lf 141304224522429)) (node (node (lf 11476967587) (lf 109963377180726) (lf 11476967587) (lf 11476967587)) (lf 1581121) (lf 139103053717661) (lf 3162383))) (node (node (node (lf 368657) (lf 3211631) (lf 368657) (lf 368657)) (node (lf 4228259887) (lf 136355146301546) (lf 4228259887) (lf 4228259887)) (lf 936859236700815496) (lf 6912811049)) (node (node (lf 1237015) (lf 11274616839) (lf 1237015) (lf 1237015)) (lf 35737953558553) (lf 132506252353743) (lf 9372022478413690945710)) (node (node (lf 6241624093) (lf 17046839422) (lf 6241624093) (lf 6241624093)) (lf 103916399665309) (lf 136903762026649) (lf 1153061708313116862)) (node (node (lf 30239724199971) (lf 123157785346106) (lf 30239724199971) (lf 30239724199971)) (lf 141300197728433) (lf 69825364418639) (lf 3277083))) (node (node (node (lf 647199) (lf 3441021) (lf 647199) (lf 647199)) (lf 8781505959783715651750) (lf 981897982156300482) (lf 130857723322570)) (node (node (lf 7896026205551489900678) (lf 14630838362) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107974297) (lf 990910679573102740) (lf 1153054011597390000)) (node (node (lf 12819112095) (lf 139648178307096) (lf 12819112095) (lf 12819112095)) (lf 9298023808193998979228) (lf 122060556427418) (lf 141304224555201)) (node (node (lf 8486322024707295297670) (lf 138551351017536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13624729795) (lf 8265145767599913156766) (lf 3506487)))) (node (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 139652204838996) (lf 102816082665643) (lf 102816082665643)) (lf 56630687883331) (lf 141302345441489)) (node (node (lf 1450129) (lf 12214255621) (lf 1450129) (lf 1450129)) (lf 1387141674337476644) (lf 1695823) (lf 1135037413930401964)) (node (node (lf 119309428007061) (lf 12080783412) (lf 119309428007061) (lf 119309428007061)) (lf 1531963) (lf 53332287348809) (lf 1024107)) (node (node (lf 123705863938201) (lf 116560312827956) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117039) (lf 123709890977949) (lf 3547567))) (node (node (node (lf 1122439) (lf 3277151) (lf 1122439) (lf 1122439)) (node (lf 11611234469) (lf 126458870415456) (lf 11611234469) (lf 11611234469)) (lf 99135164195684672269221896) (lf 131407143297191)) (node (node (lf 99516071190675) (lf 16107217008) (lf 99516071190675) (lf 99516071190675)) (lf 1396146674501730326) (lf 16040714439) (lf 140203907735759)) (node (node (lf 120407194820755) (lf 15033573472) (lf 120407194820755) (lf 120407194820755)) (lf 35738221977629) (lf 119311441764553) (lf 140754468700348)) (node (node (lf 3557072931) (lf 123157516910646) (lf 3557072931) (lf 3557072931)) (lf 11806208975238779568160) (lf 9298167940976811278492) (lf 3293455))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (node (lf 7449468967) (lf 138554572243056) (lf 7449468967) (lf 7449468967)) (lf 50032947060803) (lf 991305)) (node (node (lf 47832446984211) (lf 12214255623) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136281) (lf 132506252353737) (lf 141303419363537)) (node (node (lf 14832345243) (lf 102264782405656) (lf 14832345243) (lf 14832345243)) (lf 106115557138605) (lf 136903761928345) (lf 141304359002305)) (node (node (lf 96218610196643) (lf 136351925076026) (lf 96218610196643) (lf 96218610196643)) (lf 9445602264933595545776) (lf 123710025195727) (lf 3162411))) (node (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (lf 91882494582086001678942224) (lf 5167996997) (lf 130857655943338)) (node (node (lf 48930482233367) (lf 15436144742) (lf 48930482233367) (lf 48930482233367)) (lf 101717107875993) (lf 990910679573102740) (lf 2039991)) (node (node (lf 14966579355) (lf 105564391079976) (lf 14966579355) (lf 14966579355)) (lf 35738356244511) (lf 1810525) (lf 141303419248833)) (node (node (lf 97318121824421) (lf 119860189937736) (lf 97318121824421) (lf 97318121824421)) (lf 5704818755) (lf 9371950412022486253726) (lf 3375425))))) (node (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 101716168335497) (lf 136352864600136) (lf 101716168335497) (lf 101716168335497)) (lf 117111478853827) (lf 12986944728738332016672)) (node (node (lf 1433759) (lf 1105925) (lf 1433759) (lf 1433759)) (lf 132503030849705) (lf 14027432139) (lf 8389500973)) (node (node (lf 84628054252200188107210760) (lf 16643981319) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101716973658265) (lf 12617996333166656798742) (lf 1892535)) (node (node (lf 1318945) (lf 123156577386536) (lf 1318945) (lf 1318945)) (lf 69823350956079) (lf 68725718605909) (lf 3162371))) (node (node (node (lf 303109) (lf 3490133) (lf 303109) (lf 303109)) (node (lf 102816082649251) (lf 131955757547606) (lf 102816082649251) (lf 102816082649251)) (lf 118210990497987) (lf 9445746397716005191840)) (node (node (lf 10403111059) (lf 14228168788) (lf 10403111059) (lf 10403111059)) (lf 101716973625493) (lf 6375989319) (lf 69826438324327)) (node (node (lf 7969822190145161576596) (lf 12885426193) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855787295844155546) (lf 66526426882073) (lf 1040443)) (node (node (lf 8265006124671624773776) (lf 128654940913716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866527) (lf 139103053766813) (lf 3260681))) (node (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15906250925) (lf 139653010145376) (lf 15906250925) (lf 15906250925)) (lf 119310502125705) (lf 843849)) (node (node (lf 99516339658901) (lf 17046683653) (lf 99516339658901) (lf 99516339658901)) (lf 855785096552431766) (lf 53331750395977) (lf 140203773485263)) (node (node (lf 981886983952629915) (lf 16107044881) (lf 981886983952629915) (lf 981886983952629915)) (lf 95509714830349899919622172) (lf 119311441666201) (lf 1720444884026638398)) (node (node (lf 99517145063587) (lf 138550679928886) (lf 99517145063587) (lf 99517145063587)) (lf 141300197744825) (lf 69825498701915) (lf 3211543))) (node (node (node (lf 1679517) (lf 3473785) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 120410282221763) (lf 7583899689)) (node (node (lf 100615582834835) (lf 13422362631) (lf 100615582834835) (lf 100615582834835)) (lf 66524279119897) (lf 51132995510293) (lf 132507057660081)) (node (node (lf 14832345237) (lf 119856968712216) (lf 14832345237) (lf 14832345237)) (lf 139100905971885) (lf 1794139) (lf 141304358904001)) (node (node (lf 127005875314855) (lf 117660629778496) (lf 127005875314855) (lf 127005875314855)) (lf 1597507) (lf 123710025162911) (lf 3391797)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 828759099802173604) (lf 119860995244116) (lf 828759099802173604) (lf 828759099802173604)) (lf 954875284410613892) (lf 123710025179345)) (node (node (lf 1187857) (lf 1089553) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 14027432133) (lf 139104127639757)) (node (node (lf 119307817394327) (lf 17046683655) (lf 119307817394327) (lf 119307817394327)) (lf 136902151184553) (lf 14430036119) (lf 206716306915384)) (node (node (lf 53330676293661) (lf 136350717116456) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405495) (lf 53332555767837) (lf 3227907))) (node (node (node (lf 1351813) (lf 3424599) (lf 1351813) (lf 1351813)) (node (lf 837765199746654370) (lf 123159932829786) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023060679) (lf 892965)) (node (node (lf 46732801122323) (lf 14630821978) (lf 46732801122323) (lf 46732801122323)) (lf 103366442524820) (lf 14027448519) (lf 132507192090855)) (node (node (lf 10404224882845128286226) (lf 14227767313) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366643761306) (lf 66526426865737) (lf 2072701)) (node (node (lf 2617548835) (lf 139650057355316) (lf 2617548835) (lf 2617548835)) (lf 9371810785588751483038) (lf 139103322218701) (lf 3260685))) (node (node (node (lf 7379382255801213173892) (lf 3457381) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 138553901154406) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013001) (lf 7584145449)) (node (node (lf 6641530511650192507012) (lf 1187975) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339772813337) (lf 114912858317001) (lf 9372026984762366017710)) (node (node (lf 6241394717) (lf 16912449553) (lf 6241394717) (lf 6241394717)) (lf 106115557187741) (lf 123709622493337) (lf 17114718399)) (node (node (lf 810742502000967812) (lf 116560715481146) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115557171361) (lf 69825498701903) (lf 3408153))) (node (node (node (lf 385041) (lf 3219847) (lf 385041) (lf 385041)) (lf 12819226791) (lf 129206509461699) (lf 131407546245323)) (node (node (lf 100615985488019) (lf 14362001415) (lf 100615985488019) (lf 100615985488019)) (lf 66524279021593) (lf 121510599237781) (lf 1085498367919390896)) (node (node (lf 6375858207) (lf 131951596797976) (lf 6375858207) (lf 6375858207)) (lf 9298023808194401697948) (lf 121510733373595) (lf 141304224751809)) (node (node (lf 6715398561535624495238) (lf 128655746220096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1450199766641705027) (lf 140202699612367) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 1597575) (lf 1597575)) (node (lf 828759099802157192) (lf 131955623329876) (lf 828759099802157192) (lf 828759099802157192)) (lf 47834058006599) (lf 123709890961617)) (node (node (lf 663569) (lf 11275378728) (lf 663569) (lf 663569)) (lf 8855301943827497320592) (lf 15906480325) (lf 1135039063399416012)) (node (node (lf 119307817394325) (lf 11274616849) (lf 119307817394325) (lf 119307817394325)) (lf 9150449853405433594024) (lf 48934106603593) (lf 141303956054201)) (node (node (lf 106113677910169) (lf 102266661453876) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372719) (lf 123709890978005) (lf 3449251))) (node (node (node (lf 188423) (lf 3391835) (lf 188423) (lf 188423)) (node (lf 4094042157) (lf 136354072559706) (lf 4094042157) (lf 4094042157)) (lf 8486466157489704943750) (lf 61029808136231)) (node (node (lf 46732801187861) (lf 15704342533) (lf 46732801187861) (lf 46732801187861)) (lf 1499191) (lf 14966972619) (lf 140203907735783)) (node (node (lf 120407060603027) (lf 14630469649) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311931) (lf 66526963769369) (lf 139104127525053)) (node (node (lf 11476983971) (lf 116560447045686) (lf 11476983971) (lf 11476983971)) (lf 35738356260897) (lf 9298167940976811344076) (lf 3211535))) (node (node (node (lf 630801) (lf 3285391) (lf 630801) (lf 630801)) (node (lf 7449485359) (lf 138554169589866) (lf 7449485359) (lf 7449485359)) (lf 972888033719779464) (lf 991345)) (node (node (lf 47830433718291) (lf 11275395112) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023607) (lf 123709085556937) (lf 1974385)) (node (node (lf 10805813403) (lf 92369177608216) (lf 10805813403) (lf 10805813403)) (lf 139100906021045) (lf 136904298930377) (lf 141304359002361)) (node (node (lf 56628540137507) (lf 126456320278586) (lf 56628540137507) (lf 56628540137507)) (lf 141300197728417) (lf 69825364418591) (lf 3277089))) (node (node (node (lf 647215) (lf 3473789) (lf 647215) (lf 647215)) (lf 1450033) (lf 1053955576194228418) (lf 130857723322538)) (node (node (lf 7896026205551422750854) (lf 15033171975) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297269) (lf 120960776315028) (lf 2089209)) (node (node (lf 14966595743) (lf 98967321215016) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 999920078253801626) (lf 141303956250849)) (node (node (lf 1384489) (lf 139650862661696) (lf 1384489) (lf 1384489)) (lf 111063963566275) (lf 9371954918371161194654) (lf 3522871)))) (node (node (node (node (lf 873787397950718084) (lf 3342673) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204361732267) (lf 119861129461846) (lf 129204361732267) (lf 129204361732267)) (lf 56630687948871) (lf 123709622460577)) (node (node (lf 1712273) (lf 12214902838) (lf 1712273) (lf 1712273)) (lf 1387141674337476628) (lf 5436465223) (lf 1135039063399170220)) (node (node (lf 101715631349897) (lf 12214255633) (lf 101715631349897) (lf 101715631349897)) (lf 105016045559979) (lf 66526963769431) (lf 1024091)) (node (node (lf 123708011454621) (lf 117659824472116) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117023) (lf 121510733455565) (lf 3383707))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 12684992683) (lf 128657893703776) (lf 12684992683) (lf 12684992683)) (lf 119310502125765) (lf 15503777959)) (node (node (lf 117108257235091) (lf 16643981317) (lf 117108257235091) (lf 117108257235091)) (lf 11437260579666835849238) (lf 16040845519) (lf 140203907735727)) (node (node (lf 120409073901723) (lf 15435874321) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311925) (lf 136903762043093) (lf 139104060407996)) (node (node (lf 29140078370853) (lf 126456051843126) (lf 29140078370853) (lf 29140078370853)) (lf 11806208975238511067168) (lf 9298154428528259072156) (lf 3326223))) (node (node (node (lf 1679505) (lf 3375481) (lf 1679505) (lf 1679505)) (node (lf 7449600047) (lf 139654083887216) (lf 7449600047) (lf 7449600047)) (lf 12175328513094859710530) (lf 991273)) (node (node (lf 47832447049751) (lf 12214919222) (lf 47832447049751) (lf 47832447049751)) (lf 35737953542185) (lf 8265082710607389065360) (lf 141303419363505)) (node (node (lf 10805813397) (lf 105563317338136) (lf 10805813397) (lf 10805813397)) (lf 106115557138589) (lf 9150593986187843240136) (lf 141304358969585)) (node (node (lf 100616656707747) (lf 138550948364346) (lf 100616656707747) (lf 100616656707747)) (lf 9445602264933595545760) (lf 140202833862875) (lf 3211569))) (node (node (node (lf 1695889) (lf 3408255) (lf 1695889) (lf 1695889)) (lf 97318524526761) (lf 5436448837) (lf 1941613)) (node (node (lf 48930482233365) (lf 15704342535) (lf 48930482233365) (lf 48930482233365)) (lf 136901614297241) (lf 1761367) (lf 2089191)) (node (node (lf 12819095703) (lf 109962437656616) (lf 12819095703) (lf 12819095703)) (lf 69823350956091) (lf 53332555817045) (lf 9482770506747171700960)) (node (node (lf 101716168335525) (lf 123158724870216) (lf 101716168335525) (lf 101716168335525)) (lf 46734412161093) (lf 1843297) (lf 3408193))))) (node (node (node (node (node (lf 548899) (lf 3457347) (lf 548899) (lf 548899)) (node (lf 101716168319113) (lf 138551887888456) (lf 101716168319113) (lf 101716168319113)) (lf 117111747289283) (lf 12986944727638820388896)) (node (node (lf 1695903) (lf 1089543) (lf 1695903) (lf 1695903)) (lf 132504104607919) (lf 13758980293) (lf 139104396091627)) (node (node (lf 84628054252200188107194376) (lf 16644104312) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614280873) (lf 1540282755446259734) (lf 1761463)) (node (node (lf 53328528793625) (lf 126455112319016) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956063) (lf 51133398294557) (lf 3187075))) (node (node (node (lf 565253) (lf 3539285) (lf 565253) (lf 565253)) (node (lf 129204361715875) (lf 136353804124246) (lf 129204361715875) (lf 129204361715875)) (lf 127007083520195) (lf 9445746397716005126304)) (node (node (lf 84672462880915) (lf 14362001413) (lf 84672462880915) (lf 84672462880915)) (lf 103915996881045) (lf 7449731143) (lf 69826438291535)) (node (node (lf 7969822186296669536392) (lf 12886089792) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104466222637226) (lf 53332287332425) (lf 876635)) (node (node (lf 8265006124671624741008) (lf 131953475846196) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551833775) (lf 123709890928845) (lf 3178765))) (node (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12684992677) (lf 128658296356966) (lf 12684992677) (lf 12684992677)) (lf 119311039013061) (lf 843817)) (node (node (lf 117108525703317) (lf 17046741118) (lf 117108525703317) (lf 117108525703317)) (lf 1515577) (lf 62128917192781) (lf 140203773485231)) (node (node (lf 981886983818403986) (lf 16107315312) (lf 981886983818403986) (lf 981886983818403986)) (lf 95509714816837451367415836) (lf 136903762043033) (lf 17249067247)) (node (node (lf 99517413499043) (lf 139650191573046) (lf 99517413499043) (lf 99517413499043)) (lf 106115691323553) (lf 53332690001999) (lf 3227927))) (node (node (node (lf 1679533) (lf 3506553) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 129206375243971) (lf 8120770601)) (node (node (lf 118207768879251) (lf 13422878792) (lf 118207768879251) (lf 118207768879251)) (lf 35737953443865) (lf 1531274456747122756) (lf 141303419117745)) (node (node (lf 14832607389) (lf 123155503644696) (lf 14832607389) (lf 14832607389)) (lf 139100905971869) (lf 12765570287955624935450) (lf 141304358772929)) (node (node (lf 100617059360931) (lf 119859653066816) (lf 100617059360931) (lf 100617059360931)) (lf 4765294659) (lf 122610245099727) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 1597573) (lf 1597573)) (node (lf 792726454291169416) (lf 123159530176596) (lf 792726454291169416) (lf 792726454291169416)) (lf 954875284611965060) (lf 141302345490649)) (node (node (lf 139273) (lf 1187973) (lf 139273) (lf 139273)) (lf 132504104607913) (lf 14832771277) (lf 139104127639725)) (node (node (lf 101715094462601) (lf 17046757502) (lf 101715094462601) (lf 101715094462601)) (lf 136902151184537) (lf 999917878962077846) (lf 17249018073)) (node (node (lf 53330676293657) (lf 138549740404776) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405487) (lf 68725987057741) (lf 3326211))) (node (node (node (lf 1613957) (lf 3473751) (lf 1613957) (lf 1613957)) (node (lf 1053937981860438178) (lf 126458467762266) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7896134315035445444742) (lf 195720318058532)) (node (node (lf 29139004497941) (lf 15033475168) (lf 29139004497941) (lf 29139004497941)) (lf 101167217803412) (lf 14966989007) (lf 140203907735787)) (node (node (lf 102815008792731) (lf 14228267092) (lf 102815008792731) (lf 102815008792731)) (lf 104466155389082) (lf 66526426865689) (lf 1711436585126035516)) (node (node (lf 2886000675) (lf 102266795671606) (lf 2886000675) (lf 2886000675)) (lf 9371810785588483047582) (lf 139103322218653) (lf 3293453))) (node (node (node (lf 7379454313395251101828) (lf 3457383) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 139653412798566) (lf 1433647) (lf 1433647)) (lf 972891882211819716) (lf 8121016393)) (node (node (lf 7822122132367603810436) (lf 10200743943) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524279136309) (lf 123709085573321) (lf 9372026984762365821102)) (node (node (lf 4093878293) (lf 16912621692) (lf 4093878293) (lf 4093878293)) (lf 139101174472891) (lf 136903762026697) (lf 17114587327)) (node (node (lf 1368103) (lf 117660227125306) (lf 1368103) (lf 1368103)) (lf 141300197728441) (lf 69825498701855) (lf 3490073))) (node (node (node (lf 647185) (lf 3391869) (lf 647185) (lf 647185)) (lf 16040452263) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 118209782145171) (lf 14362402902) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719541) (lf 121510330671253) (lf 9445818464107209818288)) (node (node (lf 10805829787) (lf 136349643374616) (lf 10805829787) (lf 10805829787)) (lf 9298023808194401632412) (lf 122060556427466) (lf 141304224686305)) (node (node (lf 8486322021408760414342) (lf 131954281152576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 13356277955) (lf 140202699612319) (lf 3408183)))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 10994520702001000833058) (lf 136353669906516) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687899719) (lf 141302345474265)) (node (node (lf 1187977) (lf 12080021509) (lf 1187977) (lf 1187977)) (lf 8855301943827363070096) (lf 15906611405) (lf 1135039063399415980)) (node (node (lf 101715094446217) (lf 11275477032) (lf 101715094446217) (lf 101715094446217)) (lf 9150449853405433594008) (lf 66526426882133) (lf 140754200232120)) (node (node (lf 123708011454623) (lf 105565196386356) (lf 123708011454623) (lf 123708011454623)) (lf 106115691372703) (lf 123709890977997) (lf 3482023))) (node (node (node (lf 319495) (lf 3277149) (lf 319495) (lf 319495)) (node (lf 4094009381) (lf 138553095848026) (lf 4094009381) (lf 4094009381)) (lf 1646665) (lf 1612349146650951718)) (node (node (lf 83417800140907063963435012) (lf 15704563818) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1396149973103861798) (lf 16040714443) (lf 132507192058063)) (node (node (lf 120409073885339) (lf 14630920282) (lf 120409073885339) (lf 120409073885339)) (lf 33539064504349) (lf 66526426767385) (lf 140754468831452)) (node (node (lf 93469629776035) (lf 117659958689846) (lf 93469629776035) (lf 93469629776035)) (lf 35738221944865) (lf 8265136760400524181660) (lf 3244303))) (node (node (node (lf 9887797121271134814212) (lf 3342703) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3154468903) (lf 139653681234026) (lf 3154468903) (lf 3154468903)) (lf 972891882211819656) (lf 925769)) (node (node (lf 47830836387863) (lf 12080021511) (lf 47830836387863) (lf 47830836387863)) (lf 31339772715033) (lf 132505178579145) (lf 141303419363565)) (node (node (lf 10537361557) (lf 98966247473176) (lf 10537361557) (lf 10537361557)) (lf 139100906021037) (lf 123709622395033) (lf 141304359002353)) (node (node (lf 56628540203047) (lf 128655343566906) (lf 56628540203047) (lf 56628540203047)) (lf 141300197630113) (lf 105785658228184424664121374) (lf 3211559))) (node (node (node (lf 9961593105864873607174) (lf 3506557) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446957) (lf 1053962173398221003) (lf 1071986469458493610)) (node (node (lf 1253401) (lf 15033491552) (lf 1253401) (lf 1253401)) (lf 106115288719529) (lf 118761551593620) (lf 2040039)) (node (node (lf 10671579287) (lf 100066832859176) (lf 10671579287) (lf 10671579287)) (lf 35738356244535) (lf 120960977551514) (lf 141303956250817)) (node (node (lf 26940786663433) (lf 116561655005256) (lf 26940786663433) (lf 26940786663433)) (lf 1613893) (lf 9371954918371161129118) (lf 3277117)))) (node (node (node (node (lf 1089541) (lf 3375445) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 123159664394326) (lf 102815948431523) (lf 102815948431523)) (lf 98531217785703672605851654) (lf 141302345375905)) (node (node (lf 1543675923) (lf 12483338298) (lf 1543675923) (lf 1543675923)) (lf 1387139475112755220) (lf 6376005711) (lf 1957999)) (node (node (lf 119309428072601) (lf 12215001142) (lf 119309428072601) (lf 119309428072601)) (lf 105016045559963) (lf 53332287348761) (lf 1024059)) (node (node (lf 123708011454617) (lf 119858847760436) (lf 123708011454617) (lf 123708011454617)) (lf 105015911309487) (lf 139103053766869) (lf 3178761))) (node (node (node (lf 1368199) (lf 3342687) (lf 1368199) (lf 1368199)) (node (lf 15906218155) (lf 131956428636256) (lf 15906218155) (lf 15906218155)) (lf 110514274869385) (lf 130857387475110)) (node (node (lf 99516339626131) (lf 16644087928) (lf 99516339626131) (lf 99516339626131)) (lf 12416639143) (lf 8781650092566125297862) (lf 140203773485287)) (node (node (lf 120409073868947) (lf 15436226662) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311917) (lf 119311441764505) (lf 1153060608667254972)) (node (node (lf 3557105701) (lf 128655075131446) (lf 3557105701) (lf 3557105701)) (lf 11806208974138999439392) (lf 9298167940976408625308) (lf 3178773))) (node (node (node (lf 1286277) (lf 3408249) (lf 1286277) (lf 1286277)) (node (lf 11879702699) (lf 138555109113976) (lf 11879702699) (lf 11879702699)) (lf 12175328519692063703115) (lf 598057)) (node (node (lf 84022336846697872777953286) (lf 12483354682) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737953542169) (lf 8855378520966094717072) (lf 132507191877809)) (node (node (lf 12684894365) (lf 109961363914776) (lf 12684894365) (lf 12684894365)) (lf 139101174472885) (lf 8265118743802991411352) (lf 141304358969569)) (node (node (lf 127004935774371) (lf 139650460008506) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933595480224) (lf 123710025195679) (lf 3244337))) (node (node (node (lf 1302663) (lf 3441023) (lf 1302663) (lf 1302663)) (lf 106114751783085) (lf 6241787981) (lf 8389501035)) (node (node (lf 84626873552489231146975240) (lf 15704580202) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106115288703145) (lf 1540282755513507910) (lf 2089175)) (node (node (lf 14966579351) (lf 116559507521576) (lf 14966579351) (lf 14966579351)) (lf 35738356211759) (lf 53332555817037) (lf 9482770506747171569856)) (node (node (lf 92919941079177) (lf 126457259802696) (lf 92919941079177) (lf 92919941079177)) (lf 5704851525) (lf 53332690051105) (lf 3440961))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490115) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716705222793) (lf 139651399532616) (lf 101716705222793) (lf 101716705222793)) (lf 117111747322053) (lf 123710025212121)) (node (node (lf 1695919) (lf 1106053) (lf 1695919) (lf 1695919)) (lf 106114751766697) (lf 14832738507) (lf 132507057873101)) (node (node (lf 88520954929301) (lf 16912449543) (lf 88520954929301) (lf 88520954929301)) (lf 136901614280857) (lf 122610110881991) (lf 1144050660230742198)) (node (node (lf 53330676293663) (lf 128654135607336) (lf 53330676293663) (lf 53330676293663)) (lf 69823216705591) (lf 53332555767885) (lf 3195139))) (node (node (node (lf 1122437) (lf 3359063) (lf 1122437) (lf 1122437)) (node (lf 129205167055019) (lf 138552827412566) (lf 129205167055019) (lf 129205167055019)) (lf 118211393167559) (lf 9445746397715736690848)) (node (node (lf 1220629) (lf 14362386518) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 7449862223) (lf 69826438291503)) (node (node (lf 7969822190145161576584) (lf 13422362641) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104466222637210) (lf 66526963769429) (lf 876603)) (node (node (lf 8265006124671490523280) (lf 136351522422836) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9371810785588751548590) (lf 139103322218709) (lf 3195149))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218149) (lf 131956831289446) (lf 15906218149) (lf 15906218149)) (lf 114912455598217) (lf 8121098343)) (node (node (lf 117110136316053) (lf 1187847) (lf 117110136316053) (lf 117110136316053)) (lf 35737953558581) (lf 62128917192777) (lf 140203773452463)) (node (node (lf 1286173) (lf 16643981329) (lf 1286173) (lf 1286173)) (lf 106115557187765) (lf 123709622493385) (lf 17249067231)) (node (node (lf 99517413531813) (lf 105565599039546) (lf 99517413531813) (lf 99517413531813)) (lf 141300197744817) (lf 69825498701911) (lf 3277079))) (node (node (node (lf 918828892453732484) (lf 3539321) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226795) (lf 129207314784459) (lf 1925227)) (node (node (lf 100615985504407) (lf 14227767303) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023593) (lf 1531274456747122708) (lf 1153054011731837136)) (node (node (lf 8117414157133615939732) (lf 126454038577176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084401006900703232156) (lf 122610379350219) (lf 141304224751857)) (node (node (lf 127005338427555) (lf 123158187999296) (lf 127005338427555) (lf 127005338427555)) (lf 5033730115) (lf 140202699612375) (lf 3473717)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 126458065109076) (lf 828755251310133384) (lf 828755251310133384)) (lf 1630279) (lf 141302345490641)) (node (node (lf 270353) (lf 10200743941) (lf 270353) (lf 270353)) (lf 7084346957107568115856) (lf 15906513101) (lf 139104396091597)) (node (node (lf 119309428007063) (lf 10200743953) (lf 119309428007063) (lf 119309428007063)) (lf 136901614182553) (lf 1777753) (lf 17249018041)) (node (node (lf 87045020344130017658339344) (lf 139649252048936) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405471) (lf 105181121531399715726917660) (lf 3350935))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (node (lf 1053944579064430763) (lf 128657491050586) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8486430125394151096454) (lf 1892455)) (node (node (lf 46731190542357) (lf 15435874309) (lf 46731190542357) (lf 46731190542357)) (lf 103366241058964) (lf 16040730831) (lf 132507192090831)) (node (node (lf 120407194837147) (lf 14362001425) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 66526963769417) (lf 141304224653533)) (node (node (lf 11208532131) (lf 105565330604086) (lf 11208532131) (lf 11208532131)) (lf 9371806279240076607646) (lf 139103053717709) (lf 3326221))) (node (node (node (lf 237585) (lf 3391851) (lf 237585) (lf 237585)) (node (lf 3288719399) (lf 131957099724906) (lf 3288719399) (lf 3288719399)) (lf 7969930299079227113608) (lf 8121016361)) (node (node (lf 7822230220957683957892) (lf 10201653272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737953558569) (lf 132505178595529) (lf 9372026984762097385646)) (node (node (lf 6241361941) (lf 17046683665) (lf 6241361941) (lf 6241361941)) (lf 103916399665325) (lf 119311307448473) (lf 140203773386943)) (node (node (lf 56628540153895) (lf 119859250413626) (lf 56628540153895) (lf 56628540153895)) (lf 106115557105825) (lf 69825364451415) (lf 3522841))) (node (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (lf 16040583343) (lf 129207314768067) (lf 131407411765419)) (node (node (lf 7896026202252887867526) (lf 14630469639) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107974313) (lf 120960776315076) (lf 1153054011731607728)) (node (node (lf 10805829783) (lf 138548666662936) (lf 10805829783) (lf 10805829783)) (lf 9298010295745849426076) (lf 999920078253801626) (lf 141304224686273)) (node (node (lf 8486322024707362447494) (lf 136352327729216) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 13624713411) (lf 9371954918371161194702) (lf 3424567)))) (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 96218878664867) (lf 138552693194836) (lf 96218878664867) (lf 96218878664867)) (lf 47834057990211) (lf 141302345474257)) (node (node (lf 1319057) (lf 12080685108) (lf 1319057) (lf 1319057)) (lf 1482805) (lf 8707854109071898132676) (lf 1080994218401956012)) (node (node (lf 119307280490633) (lf 12080021521) (lf 119307280490633) (lf 119307280490633)) (lf 9150449853405433495704) (lf 48934106603545) (lf 1040509)) (node (node (lf 106113677893785) (lf 109963242962996) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117047) (lf 139103322218715) (lf 3514795))) (node (node (node (lf 581639) (lf 3342685) (lf 581639) (lf 581639)) (node (lf 11879686315) (lf 139652607492186) (lf 11879686315) (lf 11879686315)) (lf 40136939708425) (lf 16040911015)) (node (node (lf 86321931657363) (lf 16107044869) (lf 86321931657363) (lf 86321931657363)) (lf 1396149973103861782) (lf 14966972615) (lf 132507192058031)) (node (node (lf 102815008776339) (lf 15033171985) (lf 102815008776339) (lf 102815008776339)) (lf 35738221977645) (lf 123709622509781) (lf 140754468831420)) (node (node (lf 1351717) (lf 119858981978166) (lf 1351717) (lf 1351717)) (lf 11806208975238779568176) (lf 9298167940976811344028) (lf 3260687))) (node (node (node (lf 1286289) (lf 3482023) (lf 1286289) (lf 1286289)) (node (lf 4228243495) (lf 136355548954736) (lf 4228243495) (lf 4228243495)) (lf 972891882211803272) (lf 925737)) (node (node (lf 47832447000599) (lf 12080701492) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136297) (lf 132506252353741) (lf 132507192107185)) (node (node (lf 12684861595) (lf 100065759117336) (lf 12684861595) (lf 12684861595)) (lf 139100906021021) (lf 136904298930329) (lf 141304359002337)) (node (node (lf 88859811084653856798556166) (lf 131953878499386) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7121298999747529801888) (lf 123710025195735) (lf 3309863))) (node (node (node (lf 1302673) (lf 3359103) (lf 1302673) (lf 1302673)) (lf 62126769446953) (lf 1679437) (lf 129758144315562)) (node (node (lf 18143619768341) (lf 15435874311) (lf 18143619768341) (lf 18143619768341)) (lf 106115288719513) (lf 120960574849172) (lf 2040023)) (node (node (lf 12819095707) (lf 102265856147496) (lf 12819095707) (lf 12819095707)) (lf 35738356244527) (lf 122060489179290) (lf 141303956119745)) (node (node (lf 3288670247) (lf 117661166649416) (lf 3288670247) (lf 3288670247)) (lf 46734412128323) (lf 9371954918370892693662) (lf 3350935)))) (node (node (node (node (lf 73733) (lf 3391829) (lf 73733) (lf 73733)) (node (lf 129204227498147) (lf 126458199326806) (lf 129204227498147) (lf 129204227498147)) (lf 98531217821735768159698950) (lf 9445746397716005191888)) (node (node (lf 10134659219) (lf 12885991488) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608667668) (lf 5302214727) (lf 69826572574827)) (node (node (lf 6789122479188201341064) (lf 12482723857) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399583387) (lf 66526426882121) (lf 1040491)) (node (node (lf 7084274890716363292816) (lf 123157382692916) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911309471) (lf 121510733455517) (lf 3211529))) (node (node (node (lf 1630343) (lf 3375457) (lf 1630343) (lf 1630343)) (node (lf 11879686309) (lf 136354475212896) (lf 11879686309) (lf 11879686309)) (lf 119311039013063) (lf 925799)) (node (node (lf 117108525670547) (lf 16912449541) (lf 117108525670547) (lf 117108525670547)) (lf 105015642742935) (lf 1712209) (lf 131407411994831)) (node (node (lf 837756402579759250) (lf 15704342545) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570810925) (lf 123709622509769) (lf 2089087)) (node (node (lf 3557138469) (lf 131953610063926) (lf 3557138469) (lf 3557138469)) (lf 106115691421857) (lf 1826911) (lf 3277077))) (node (node (node (lf 1417349) (lf 3424633) (lf 1417349) (lf 1417349)) (node (lf 11879702695) (lf 139654620758136) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 8121098313)) (node (node (lf 84023517438318590189256710) (lf 12885426183) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524816023605) (lf 8855446076609906966672) (lf 141303419347153)) (node (node (lf 14832378013) (lf 116558433779736) (lf 14832378013) (lf 14832378013)) (lf 139101174472877) (lf 9150593986187843240088) (lf 141304358969537)) (node (node (lf 100617059377319) (lf 109964048269376) (lf 100617059377319) (lf 100617059377319)) (lf 9445602264933327044768) (lf 123710025162959) (lf 3309873))) (node (node (node (lf 1433735) (lf 3506559) (lf 1433735) (lf 1433735)) (lf 132503030849709) (lf 7315529805) (lf 8389533805)) (node (node (lf 84628054252200188107210772) (lf 16107044871) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288703129) (lf 1540282755513507862) (lf 2089143)) (node (node (lf 14966841503) (lf 117659019165736) (lf 14966841503) (lf 14966841503)) (lf 35738356211743) (lf 68725987057755) (lf 9482770506746634698944)) (node (node (lf 101716705222823) (lf 128656283091016) (lf 101716705222823) (lf 101716705222823)) (lf 5704884293) (lf 12986944728738600517712) (lf 3506497))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28545128511147d 0x149c28a8a1c94c7 0x282428d8a0c94cb 0x291a531ca6314ca) (w 0x295a532c6410ca6 0x29a65248a678c7e 0xb4c4ca4a6b94ca 0xb7c4c84a6d859a)) (q (w 0x27ea537ca6d135e 0x27da538c51b0a3e 0x29c65388a1d0a5e 0x26bc539c2e712e9) (w 0x29de16f89ae94eb 0x28f253cc0c709e9 0xb4c4f64a7b8ca6 0x28fa53ec70b0c8e))) (q (q (w 0x1e4c4384a7f8ca6 0x2a0e3d980749503 0x1d43c3886b0f65 0x74c0ea8a85800e) (w 0x2a2623483f2950f 0x15b2545c347064d 0x2a3e2368a8d8bd6 0x2a46346868b00cd)) (q (w 0x1d543a98a7f1479 0x2a4e3798a3e94ff 0x1a3c54aca3d0ca6 0x22b410c8067152f) (w 0xe8409a83251272 0x2a5254cc71f1486 0x15b422f80670d22 0x22b454c80890bd6)))) (q (q (q (w 0x4d409d893911ea 0x1faa54cc71f1486 0x21a43d24a9b90f2 0x1c54ec0550f06) (w 0x2a862378676953f 0x2902551c783000d 0x1e243d34aa59522 0x1ecc3d3c0550f13)) (q (w 0x1b1436180888f67 0xd542338066954f 0x1c5c3908a411456 0x29aa554c939115a) (w 0x6dc0da4aab8ea6 0x191c5494aad839a 0x1ab435e8a3d1472 0x28ac3908a430ce6))) (q (q (w 0x28ac09a8a908d7b 0x19dc38b87211482 0x22436184b51486 0x24e447a88ad04de) (w 0xe845214a9382ee 0x28ac0448721155f 0x24e447a846f08d6 0x29043a987389563)) (q (w 0x1c8438d81591486 0x6d2559ca2b0282 0x2241238ab584d6 0x2acc09a846d00ce) (w 0x19e42448ab10036 0xc940bb8a930ce6 0x2ac645688f51272 0x2a4c339868514f5))))) (q (q (q (q (w 0x28ac38d8a41064a 0x2aba558cab1147e 0x11b452080890e2e 0x2a4c33986791522) (w 0x2ac409d8135064a 0x2abe49c88f5115a 0x19ca558ca7f0e6d 0x1c6c5498a411522)) (q (w 0x4f40988a2b064a 0x2a4e49c88ad155e 0x28ac35e871b1549 0x2a4c0ab8939115a) (w 0x92424480668d7b 0x19da552c6730cf2 0x1c5c5548a411522 0x4ec5528aa71486))) (q (q (w 0x22b454981570d7a 0xcaa35ec93911ea 0x2a4e33b8a9106ae 0x1c5c52083571551) (w 0x2904549832b1553 0x1af449c88ad0e2e 0xd5c1aa80669527 0x1194515871b1482)) (q (w 0x2abe49c88ad08de 0xcb2559c3571521 0x2a4c52186bd0746 0x2ae61d0832c956f) (w 0x1c6c515846d0112 0x1af44568ab31482 0x2adc55386790ce6 0x23d449c8a931486)))) (q (q (q (w 0x19a35ec6bd0656 0x16842ba4a938b42 0x28ac1ab8067156f 0x22b438b87211482) (w 0x1af418f82211272 0x1c0df8a9c9577 0x2af63cd881c953b 0x2afe51e863f1471)) (q (w 0x2a5654a86ad0ce1 0x2b063c887e30535 0x24e44568ab31529 0x22254acabb1486) (w 0x15dc561c5ed0bd6 0x2a54520871b1456 0x23d418f8abb1486 0x2a5635e82271272))) (q (q (w 0x290455b85a300cd 0x15d45618a430e2e 0x2ade49c88f5115a 0x1c84521874d064d) (w 0x89c1108ab71456 0xc9a55bca950d7a 0x1c845218aa70746 0x2a5455b85771456)) (q (w 0x2aee33888f51272 0x1bcc562c6fb14d5 0x290455d8685158f 0x28ac3908a430e36) (w 0x19c255bcab70aee 0x24e445681591522 0x2aec3a287369577 0x24e445681591522)))))) (q (q (q (q (q (w 0x2aaa55dcab7152a 0x1cec39c86fb0d0a 0x2a5654a8abb1557 0x15b455dc4950ce1) (w 0x4d45618aa700ce 0x290438d8a2b0276 0x24e447a88ad152a 0x2adc35e82270442)) (q (w 0x168425d856c952b 0x22454880670ce2 0x2904515813b026a 0x2a5452187170e42) (w 0x24e447a88ad156e 0x2a5635e82270442 0x139c553cabd104d 0x2af60588ab789fe))) (q (q (w 0x212a564c0d7056d 0x4f42b847958f2a 0x11bc561801b1097 0x1c5c38d8a431456) (w 0x8a449c88f5115a 0x2b2e54a86bd044e 0x2b36193817f0ae1 0x2b3e39b8749064d)) (q (w 0x4f41d18165064d 0x6c04480671596 0x28ac237846d08ce 0x22b438b871b1486) (w 0x8a4110893911ea 0x2b2e54a86bd044e 0x121c0338159159d 0x19b41108939115a)))) (q (q (q (w 0x2b2c52086bd152a 0x1af454a866d0e76 0x2592567cacb1482 0x29c05880a501c2) (w 0x21743c887e30536 0x26e43aa82df14fa 0x1cd451f8a631472 0x22437986fb0dfe)) (q (w 0x19c4cf848708c2 0xd5c1a9801b13ce 0xcbc557831f069a 0x24e447a88ad159e) (w 0x19b411382290442 0x2b2c52086bd152a 0x2b3253ec4e109f6 0x224033813d0b46))) (q (q (w 0x11bc23684670036 0x22b43908aa91456 0x8a4110893911ea 0x290454a86bd044e) (w 0x69c0c04aa99596 0x13dc3a3809f0176 0x19c23084850112 0xc6c1a683570036)) (q (w 0x1cec39a8aaf063e 0x88449c88f5115a 0x2a5433682270452 0x29045548a430d7a) (w 0x16c403344619596 0x24e44568461090e 0x290454a86bd0442 0x29f450e44619596))))) (q (q (q (q (w 0x28345548a430dfa 0x29c273446188c2 0x213642b884c8d7b 0x28f253ec86f10b9) (w 0x1a445354a958c7e 0x1bcc37d87490e6e 0x19c1aa871f1486 0x168449c88ad0b46)) (q (w 0x1c6452087251456 0xfca554c4611476 0x2abe272840f07ea 0x2aa4192823d1561) (w 0x19c1aa871f1486 0x168449c88ad0b46 0x1c6452087251456 0x290a554c4611476))) (q (q (w 0x1c64520871f14fe 0x222558c4611476 0xca2565c3a30742 0x4ec0444acf8432) (w 0xc94193821915a3 0x28ac49c88f506aa 0x28ec38c8a410e4a 0x9a45684ad388c2)) (q (w 0x24e447a8325064e 0x118451d87251456 0x2b56244873495a3 0xd5c03387450ada) (w 0x24e44568ad315a2 0x1c6452087251456 0x118451d871f1486 0x12d42b647459552)))) (q (q (q (w 0x1c94515874515a3 0x1d1655484611476 0x23d43a28ad11595 0x290c3928a2b1272) (w 0x2aa42308a3b0e3e 0x28e435d8a948e8b 0x28ac3a28ac30d8e 0x290c47a89390e4a)) (q (w 0x1b1e2308a3b0e3e 0x19c3a2c4890ae9 0xc9c39a835706aa 0x23d456183a114fe) (w 0x24e43928a2b1552 0x290438f8a43115a 0x2a562308a3b0e32 0x1c645208a990e75))) (q (q (w 0x1c945158a951552 0x1cd254cc4611476 0xd540338ab1152e 0x1c6452088ad1532) (w 0x1c7c52189391552 0x1c945158a95026a 0x1d4254ac4611476 0x1c7c521831d14fe)) (q (w 0x1c645208a950d8e 0x28ac2b884611476 0x2aa42308a3b0e4a 0x29fc39c46c7952a) (w 0x1c7c5218aa90d8e 0x118451d87191482 0x1b1e114867888c3 0xf8253fc48715a9))))))) (q (q (q (q (q (q (w 0x29f43f14a9586ba 0x2a5e35986ee94fb 0x202a54ac2ed1529 0x218443e480b90b2) (w 0x8414e4a999056 0x21e443b4aa98046 0x2ac6437881e90ef 0x19a561c8470fd1)) (q (w 0x21743854acb86be 0x2b4e40f8ad18f22 0x1c0456ac641115d 0x2b66146821095af) (w 0x11bc2bb4adb8616 0x2b4656887e295bb 0x1c0c56a4adf853a 0x2b86568829895ab))) (q (q (w 0x1e6c571c85b0e15 0x2b9e15a87eb15cb 0x13a2574ca9b0fc1 0x21b2575c0250042) (w 0x16bc39a486d90de 0x2bbe20284ee95db 0x2bc62f2846d0aed 0xc9a579c6b30dd1)) (q (w 0xa341ef4af586a6 0x2be61a6832695ef 0x1ff257dc17f0759 0xee257ec85f10c2) (w 0x1e4c42f4aff865e 0x1fac43c87f89603 0x2c0e20384ee8ff3 0x211c3e64b058b4a)))) (q (q (q (w 0x19a583c8650f9b 0x21bc4244b098d22 0x1f8e43787e29093 0x1e4c4214b0b8ff6) (w 0x2c3e1358088961b 0x1f92588c877107d 0x1a3c5844a819502 0x2c5634786f09627)) (q (w 0x229258bc6f71149 0x1ce2452c8bb15ae 0x4f41964ad786ba 0x2c6e1a9873a9633) (w 0x2c7640f886f1081 0x226258fc67b0c59 0x2c5e58b80d70df2 0x1e3e03a878f0f75))) (q (q (w 0x2c5c45247bb907a 0xbf414683d6907b 0x2c861a382a8914b 0x2b7a591c4ed055d) (w 0x22ea56fc0230042 0x20f406b889915aa 0x2c7c39d483d962e 0x2c5e12282ac95ab)) (q (w 0x209a58fc3070e29 0x2a9c27e4b2590f2 0x20ae430882a964f 0x1b9a594ca9909f9) (w 0x13f2595c4d90d56 0x1cea596c79b104e 0x2ac442e4b2f8b42 0x94e12983ba9663))))) (q (q (q (q (w 0x83a408c8571021 0xb4c3854b3383b2 0x2cde16f870a966b 0x2c2259cc28d07b1) (w 0xaaa584c15f092a 0x15543134b3b86ba 0xc240ce8126967b 0x1ae426786ee967f)) (q (w 0x12d425486ee9683 0x2a4e2d18a929687 0x2d16321864512f5 0x2d144fe865d1309) (w 0x280432e8988968b 0x28a429d8a18968f 0x1cdc1af8a929693 0xd8439c4b4b8e6a))) (q (q (w 0x1a3c5498067169b 0x22825a7cb4b0d22 0x1a643784b518cba 0x2d4e02c805b0136) (w 0x287a5aac6b31279 0x195c4bd4b578c7e 0x102a5a3cb470caa 0x16b434c4b598922)) (q (w 0x2b2a5adc49500ce 0x78c1084acb86c2 0x2c4a5afc2f516bb 0x2d8639c87370b62) (w 0x2d84565868f15d9 0x1841b44aed8ede 0x1214205436986d6 0x21a4409436b87de)))) (q (q (q (w 0x251432a89289027 0x2d96058829a96c7 0x25121cbc39707bd 0xe5c48e4b678ca6) (w 0x2da620a84fc872f 0x1142551c7851545 0x25125b5c40f07ea 0x19644944b6d8caa)) (q (w 0x2dc6498853f16df 0x24725b9c0b109cd 0x1c2a5bac21103c6 0x1e9402a4b7785c6) (w 0x2643aa8a968f4b 0xcc414c4a978136 0x190449e4b7985be 0x2df619883b896f7))) (q (q (w 0x13a25bfc18d0c05 0x2b414d4b818162 0x2e1631f89449707 0x8d611a82310779) (w 0x1e1a3d9c7b300e9 0x10dc080478790d6 0xb1415c44378a02 0x35c380893090d7)) (q (w 0x2e2638f8950970f 0x1fae3f588790f91 0xdd415b48798206 0x1c2a5c6c0d71717) (w 0xbb41f04b8f858a 0x2e4e37c891c9723 0x18fc5cac6f51279 0x1e663cc8800972f)))))) (q (q (q (q (q (w 0x25432d82131229 0x2b4414f48018132 0x2e6e3aa87349733 0x15da5cec7550e6d) (w 0x1c0c49e4b9f88e6 0x2e8e32989489743 0x1da43b68b671291 0x2e9e2cb8738974b)) (q (w 0x2dd25d4cb6f1291 0x26404a82c505b2 0x6160c2860296eb 0x2dba5d5cb971289) (w 0x2c943f04bad8aaa 0x2ec62e085fe975f 0xa6a5d9c3fd09c9 0x11544944baf975e))) (q (q (w 0x2ede06b84fe976b 0x216a569cad309cd 0x145455b4bb9964a 0x27c07986f91292) (w 0x24c403b88cb014e 0x25422b4bbb81a2 0xff44944bbd8136 0x13941fa8bbd177f)) (q (w 0x13fc413879b103a 0x2ef606889310a2a 0x1be407883070251 0x232c5dd8bbd1292) (w 0x2eee04b809500ee 0x2e5615c81cf1729 0x103c494840b089d 0x20bc27f85050a26)))) (q (q (q (w 0x24545ca87f10f2e 0x27c09482c5061e 0x223448e80f3002e 0x25403b88cb00b6) (w 0x24b4498809b012e 0x33c094479781a2 0x22343cb80e305f6 0xbee04b809500ae)) (q (w 0xbec48885171579 0x2eec48c80d11262 0xbee49685790b7e 0x244442d8b8f0251) (w 0x209c05380b10f36 0x252428a84ff156e 0x2545dd891905f6 0x24c42df8579012e))) (q (q (w 0x252217dc0d1125a 0x63430047978de6 0x1e6c41f8600956f 0x63427f8abd904e) (w 0x2edc5c94b9581ae 0x2c9e59384e69727 0x165c5ddc7171299 0x2ef64a885f70bf2)) (q (w 0x2f0603d80770de6 0x1c2c3008b0d10bd 0x2b4a586c2e9031a 0x49c09082c5014e) (w 0x24945e1cb0d1222 0x24e42fb85bd0eb2 0x1dc02d80570c12 0x15e404b809500f6))))) (q (q (q (q (w 0x252428a82fb0b7e 0x2f1649689311782 0x145404b80951785 0x103c3328bb49787) (w 0x20743cd882709fa 0xc24053891509ce 0x25c04a81270242 0xe5a332c5150136)) (q (w 0x26404b82c505b2 0x2edc37f891c872f 0x216c3cd8827176b 0x199448883970e16) (w 0x24e42fb8bc3124a 0x16fc2bc807b00ee 0x2f044a4851505f6 0x2f0e5e2892d1262))) (q (q (w 0xd74490871d1299 0xbb41ef83e10716 0x139c48e80b11232 0x1e44413881f176e) (w 0x25c42d885d0f36 0x2dea176c5150132 0x1c2c175891516ea 0x244417689310a2a)) (q (w 0xbec2df85790cca 0x24b44988bc11292 0x49c48842ed978a 0x25c04a82c505d2) (w 0xfd42278bbe8ccb 0x207c27e84e5081e 0x21743cd8791104e 0x1454332870b10b6)))) (q (q (q (w 0x2f041768949124a 0x26c04a860705f6 0x24b449885bf0af2 0x13f45b584e485db) (w 0x1e6c3c88827103e 0x26c04a885b10ba 0x2a9c27242fb8a22 0x181e20a83fd09fa)) (q (w 0x199641788470fe1 0x1c2a5b5c40f1659 0x14442df857905f6 0x13f217dc919059a) (w 0x1e44413881f155e 0x2abe42d885d0f36 0xbee4a482fb1239 0x1ef405a81490c01))) (q (q (w 0xf9400387830f0a 0x13f427284e7013a 0x209c40f884309fe 0x217c3cd87910f26) (w 0x231c444885b10ba 0x1e0e14b80f50a22 0x2e3c1ef8b351249 0x6a3c2c099012e)) (q (w 0x29c3c180a50352 0x207c27f84e701a2 0x2abc3cd8791104e 0xbec3c2885b10ba) (w 0x25242ad855f123a 0x1bcc3a386ff0e9a 0x2f0c28885670ad2 0x223417689390be2)))))))) (q (q (q (q (q (q (q (w 0x15e403d80771196 0x2ef449689310b7e 0x16ea176c07b00ee 0x16c02b85bd0bae) (w 0x25c54a42fb85da 0xba438545bb8132 0x1c844a8474d8a5a 0x2b4a3c2c9350f07)) (q (w 0x1fba3c9c52d0162 0x1bdc4a4479b90c2 0x1fbe26385fe8f7b 0x2c414e485f8a4a) (w 0x10ac2a08454952b 0x24f22a0c09b012a 0x18fc49e4aaf8c8e 0x25422a45418a82))) (q (q (w 0x207c5d94b8f8136 0x15045d147918f22 0x150617686551252 0x26c04c87670ddd) (w 0x1bbc39786ea903f 0x25025d1c09b0132 0x19044a44b899712 0x1bc449e8767177b)) (q (w 0x26c04c8ba30d56 0x15044a28b890d0a 0x179c2da42fb85f6 0x15c17682fb0bc2) (w 0x31c18b405780b6 0x2a5c5bd42ed8626 0x15062998b0c85f7 0xa622f0c0c1055d)))) (q (q (q (w 0x169c2fa4b0d837a 0x15c03d80770b3a 0x2f0643688408beb 0x25425e1c65f1251) (w 0x17d44a68bc58e2e 0x19c25e3c6fd0beb 0x169c2f84bc98d9e 0x15c03d80770b3a)) (q (w 0x2c9441f4057978e 0x1ab404c8b52978f 0x15c04d80990dde 0x2d9c2fa87470bea) (w 0x2e7a02bc5f50f2e 0x2dea2fac017027a 0x211c42247978856 0x209c1698ae4908b))) (q (q (w 0xbac5ba8914904f 0x2c46588860095cb 0x24f25a9c65f1289 0x19345aa4b758c86) (w 0x1c6c4a64b558dde 0x2efa5e6c9351797 0xe5c4924bbf8aaa 0x24742dd8918872f)) (q (w 0xba416c82e3124a 0x1ed63da80748b77 0x2edc1c08665056d 0xa6a5e7c0d705a2) (w 0x13f2411c8231586 0x2cc42724ac3978e 0x1fbe28c87ee9663 0x1e165e687530f09))))) (q (q (q (q (w 0x1ec34286d11745 0x26c04c86f100f2 0x1cfc3c28bcd17a3 0x1e165cb89450dea) (w 0x1e145e9c6f312a1 0x115c20184328f0b 0x254465807b08aa 0x2dec4a44bd58136)) (q (w 0x2a5c3c14bd78f0a 0x2d9c5e6893517ae 0xf5a3c1c7851292 0x28c5cf47858612) (w 0x200c3f94a97802e 0x24c43808b7a8fe7 0x20825e6c9310f7a 0x1dcc5c2482190c2))) (q (q (w 0x24a25c2c6f5127a 0x2f5649e864917aa 0x2f5e4a686f31789 0x2f5c3b386f517a1) (w 0x3dc2734bd18de6 0x2eae5e88baa81ef 0x1c7c4a04bd1977a 0x1bec5d189510d56)) (q (w 0x2f4449e8653128a 0x2eec5d1cbab1292 0x2f5e37d895097a3 0x13da5e8c93d17a2) (w 0x2c4a5ecc029005a 0x11ca5edc02902c2 0x21a43d84bdd87de 0x2f7e0ab85748f63)))) (q (q (q (w 0x2f8637986fd1449 0xd9a5f1c9050111 0x14945d94be58482 0xa401684f497cf) (w 0xa0c35d86ee97d3 0x2c3e01e8b0e97d7 0x136a5f6c3750569 0x5840664bef891e)) (q (w 0x13925f8c2ad0552 0x1941b34bf38a22 0x126c27e4bf580c6 0x15025fbc5c50c06) (w 0x16b40334bf98b86 0x16bc0334bfb8b56 0x20c1d34bfd8b62 0x29fc03343a78752))) (q (q (w 0x15c42b6824902ae 0x2ffe2ce87390753 0x300603180610d2d 0x1a52404c8691011) (w 0x2a92349c69300ca 0x1a56196832502ae 0x1bba601c641141d 0x682602c77909b2)) (q (w 0x2852603c16d02a6 0x6dc14c4c099806 0x303611483249817 0x2eda607cc07064d) (w 0x15640934a999532 0x6cc1924c11808e 0x3056023811e9827 0x1c5260bc1b10395)))))) (q (q (q (q (q (w 0xd3439b4c198ab2 0x307619783249837 0xad260fc2270649 0x1f6a610c251049e) (w 0xf723c4c0550f12 0x1e1c00347db981e 0x303e0b983de8f0f 0x308e374848f0ddd)) (q (w 0x13f2612c61b0de1 0x20ec3d64c278b9e 0xd0414d47ad80aa 0x96415a4341815a) (w 0x18cc15a425984b6 0x30a611e822c84b7 0xc923d8c7b100e9 0x1a240334c2b8442))) (q (q (w 0x2c2439c4c2d8d0e 0x5e41934b098e6e 0x30c63298a14985f 0x1bd4618475f8ebe) (w 0x30d63208a149867 0x286461bc717142d 0x18fc37a8a0e9873 0x30f63ba8c3b9426)) (q (w 0x1d7e3b1875f1425 0x3022427c86f109d 0x194c5094c09987a 0x30f4620ca15187f) (w 0x30f43b78c36987b 0x1f923afc75f1432 0x19b42ba47e590c2 0x284c31f8a0e90c3)))) (q (q (q (w 0x30fa621c28d187b 0xc2450a87db180a 0x1d7c49683d90616 0x284c6198c3c8fb7) (w 0x1f6c61fc28d1867 0x1d7c6118c328fb7 0x24b4451834b00ce 0x1d7e61f87db0692)) (q (w 0x283c37a86591429 0x1d7c3edc9f50c86 0xc2c62183d88ebf 0x30d66048a0f186a) (w 0x1bc434387191421 0x18fc509828d09aa 0xd2c1a48a1700ce 0x283c6048c35069a))) (q (q (w 0x4a2604c92d1146 0x1bd46044c35808e 0x310e580870a987f 0x286261fcc3f1881) (w 0x1c7c5084c418e2e 0x1acc3558a19188b 0x1f6c604875f187e 0x1f6e1658ac88ebf)) (q (w 0x302623686bf0ce1 0x30fe37484af0de1 0x311e25d84ad0ddd 0x19c2624c19707c1) (w 0x1a1439b4c4b88da 0xd3458483e0989b 0xa343ba8c37189f 0x24b4451830b1876))))) (q (q (q (q (w 0x30c43af83911432 0x11c0934c319426 0x1d7c1c88c40986f 0x285c3b78c4e9877) (w 0xa3449688a31876 0x1c845054c419862 0x30ec50b8b4f189f 0x228c6188c410786)) (q (w 0x1d7c1c88a19125a 0x30c603283708ebf 0x30ee0c682dd0771 0x2eda620c2370525) (w 0x71c1164c518a46 0xb41b54c538386 0x2f762428bdc86d7 0x722603c097180d))) (q (q (w 0xac0e541c98056 0x1036016840c8397 0x102a204c02d0811 0xf40f8440b805a) (w 0x7b601e81ec83e3 0xa4a0d1c0970345 0xec07942938132 0x7ae01e81ea81e7)) (q (w 0x3ba0f7c03d03dd 0xec07840ef8076 0x68604b81a081e3 0x69a025c0390095) (w 0xe402441a7812e 0x69604b81a48093 0xa520cfc097033d 0x26414742958132)))) (q (q (q (w 0xa4604c8290851f 0x332067c029019d 0xa406540cd8052 0x137604d84dc8197) (w 0x136a26fc09b09bd 0xe402644db8136 0x10be01f842e809b 0x10b2218c03f0861)) (q (w 0xfc219442d807e 0x2d660168b588867 0x31025f7c09b17dd 0xc045904c418132) (w 0x306e3b58c1a9643 0x2d260bc239182d 0x7c02240b58042 0x132604984c8808b))) (q (q (w 0x1072021c01f0085 0xdc20f441d806e 0x75e01a81d6883f 0x63a06ec03301b9) (w 0x24413c418f811e 0x37e01980de84f3 0x2b7a59bc51b166d 0xc3c6084adf859a)) (q (w 0x30661878c189823 0x2c225a7c76f169d 0xd45434b09812e 0x315624a8066950f) (w 0x1a3c5c78b000d 0x1eac02a40078f1a 0x1ea63d480548f1b 0x1d202ac7af00a9))))))) (q (q (q (q (q (q (w 0x1ee403a47ab8f6e 0x1ebe40383ea80eb 0xfae42b880507d5 0x1eba3dbc847105d) (w 0x200c3e747af908e 0x1f3e43788328f73 0x1f623e0c8690f81 0x21643d047d990d2)) (q (w 0x1f1642c87c48f43 0x1e8a3c5c8590f15 0x214c40647a390a6 0x1e36429878c9007) (w 0x1d23d5c8530f55 0x1fdc00340759076 0x1563fb8054800f 0x6a01dc03b0035))) (q (q (w 0x220c00d40818102 0xbe017801a8fef 0x6a01cc0390035 0xfc00d403d807a) (w 0x1f603e801a807f 0x6a03fc07f0035 0x232c00d48059192 0x2036478801a900f)) (q (w 0x6a417c8dd0035 0x23e400d483391a6 0x211e467801a9077 0x6a429c8d70035) (w 0x23f400d485791ca 0x21a6486801a90b3 0x6a437c9050035 0x242400d488391ea)))) (q (q (q (w 0x232e46d801a9193 0x6a467c8e10035 0x23b400d48d391d2 0x6e480801a91af) (w 0x222007c00f0111 0x4c04440118022 0x22644380888027 0x10a022c0310089)) (q (w 0x23402240438062 0x10e0468042808b 0x122025c0270095 0x9c0264049804e) (w 0x221e12e8c40809b 0x1fda46dc02b182d 0x221401747f7803a 0xe60138038805f))) (q (q (w 0x201a402c88b1009 0x22340444807911a 0x22361c58af88113 0x20ba406c8ab1019) (w 0x224c419482f913a 0x20ee458883a9067 0x214a423c891108d 0x228442b4853912e)) (q (w 0x216645a885890af 0x21ba434c8c510d1 0x22b4441486f917a 0x22ae46088c89107) (w 0x233a45ac89b1195 0x228c46948c1913e 0x232e45388d69193 0x181a00dc8b90035))))) (q (q (q (q (w 0x1fe41db46078a26 0xdd416781cf056a 0x19c411e8678919f 0x235e23783f291a7) (w 0x23761ba82cf076d 0x13ba16dc2db1619 0x11bc23385670812 0xaac12281c891c3)) (q (w 0x23a606088e5855a 0x159c2cf88d300cd 0x19c4469869a91db 0x289428e896c91e3) (w 0x5447448f5947e 0xfbc20288f091d3 0x20342bf888291f3 0x220c28d88ca91fb))) (q (q (w 0x146c29989609203 0x242611b8672920b 0x243638d871d139d 0x23b602b859b11d9) (w 0x2be627a816309dd 0x241450e852312c9 0x13604a804c920b 0x23d260bc17d01e5)) (q (w 0x101c22748f5920a 0x25b42988a02889f 0x14cc4ae4531947e 0x14d44b2490593f6) (w 0x14c629889050a5e 0x2772482c6650571 0x17da620c71d0e2e 0x17ba62bc08100fa)))) (q (q (q (w 0xab22f7c5f3010a 0x17da2f9c02b0052 0x316625d86cf0106 0x26ba62dc179027d) (w 0x28ba62ec37b070e 0x3c262fc71b0e32 0x12cc1f94c6182fa 0x1c644ea4c63896e)) (q (w 0x30b43384c658e3a 0x8a4616867298cf 0x9a413681b498d3 0x31b60b981a098d7) (w 0x140a637c65b131d 0xd6c155450381ae 0x1c6442c4c718192 0x31d622286ea98e7))) (q (q (w 0x1eca63bc641143d 0x1a5263cc4c50982 0xccc1db4c7b8452 0x12dc22a4c7d86ea) (w 0x86c33a44ad895a 0x28a42e08a3698ff 0x171c50d4c819486 0x173c50e4c838b86)) (q (w 0x32066408c831456 0x320e3918721139d 0x25d216dc33105b5 0x26424b9c973059a) (w 0x25ce4b982d705c2 0x266a4bac65b12ed 0x2602642c99d0b82 0x196c4bf4c878cb6)))))) (q (q (q (q (q (w 0x32263228a4892ff 0x322e2c383ff09c9 0x127c20e8007101d 0x1be44dc4007806e) (w 0x1ed63e287b4901f 0x1cd439c83611521 0x1c8c3948a368f8b 0x323464189dc991b)) (q (w 0x324613b88ce991f 0x2032649c65b1309 0x24d4009800f0022 0x2a445658736926b) (w 0x24c0478602992b 0x1bd43228a4c992f 0x26ea64dc98f1933 0xc3438a4c9d8dea))) (q (q (w 0x328637a8a4c993f 0x27d2651cbb7137d 0x27ea652c5110a32 0x32966528a0d0a26) (w 0x216a5b5cb6b10b5 0x2dac3854b2d965a 0x329e58e84e496d7 0xa62654c6f91385)) (q (w 0x130c2ff41bb8376 0xa6a2bec57d1957 0x23dc3d94cad8662 0x14a45b94caf9276) (w 0x32ce2bd8bb29963 0x28c2655c5871955 0x1e9a65aca2d0c7e 0x2f7a65bc58b0b0e)))) (q (q (q (w 0x124c204806707de 0x2f6427984f70a9a 0x316a5efc2490b3a 0x19c53f85750142) (w 0x2f645ff8bdf02c2 0x167439c87350492 0x2ffe2598bdc97bf 0x325265cca910e6d)) (q (w 0x1f163e285a10b46 0xea639c83a90e69 0x3256009800f0079 0xa6a65dc17307b9) (w 0x61c1dc4cbd8166 0x87c3394cbf8662 0x2c2e585829a9983 0x22c2661c0b11876))) (q (q (w 0x168c5a64cc58dea 0x332637b8a22998f 0x332e1fe80ab09d1 0x37a666c5270e15) (w 0x1ed615b82590f6a 0x2b4a1fbc3f709c9 0x194c4c44ccf8156 0x334e32c897a99a3)) (q (w 0x271266ac82309cd 0xdd44e24cd78df2 0xcc46614cd993e6 0x33763918c6e99b7) (w 0x337464ccc9914bd 0x8aa66ec723131e 0x32dc6584cdf8366 0x338e3918a6099c3))))) (q (q (q (q (w 0x1ce2672c5c709fd 0x33a62bc8ce7865e 0x139a675c4a509f9 0x1bdc4754ced8156) (w 0x33c632d890299df 0x3272679c65b128d 0x20f40804c9d8df2 0x226200fc021003e)) (q (w 0x14cc5bb489995be 0x33d6008886e95bf 0x326267bc0111065 0x4a264cc98f0cb6) (w 0x146c5144cf982be 0x4c008885299f7 0xee2429c919001e 0x136a67ec333031a))) (q (q (w 0x11fc3d94cff8906 0x340605f816688ff 0x2a0a19ac3351705 0x211464b4b83996e) (w 0x1c045164d0390ca 0x292a683cc811a0b 0x19845184d098c9e 0x340e681870a9a17)) (q (w 0x34360aa80a10195 0x343e301847d0c01 0x63e0c787ab0fa5 0x26323e9c1790ae9) (w 0xcc461d4d118cb6 0x345626285fe9a27 0x32023e9c7d30ad9 0x18fc4f44d178dee)))) (q (q (q (w 0x336e16e8cda9a33 0x31e268dc6f9137d 0x1c044754c798126 0x2a06540829a9a3b) (w 0x37a68fc59d09e5 0x14e4277409d813a 0x62c0a786009a43 0x348e20884fc829f)) (q (w 0x1022692cd0d09ed 0xeea693c3ef090a 0x2682694c2e5031a 0x3dc27f4d2b8c7e) (w 0x295a07bc82b1042 0x1392696c6570cb6 0xcc28045818b02 0x26c3134d2f806e))) (q (q (w 0x169c2794d31812e 0x26c02b86289a67 0x169c27c4057812e 0x34d6014802d1146) (w 0x325202bc0571a61 0x262a2efc5e30bbe 0x10b22f1cd2d19a2 0x13ca668c3f10962)) (q (w 0xb745b24d2d8b26 0x34c63dc883096cb 0x13fa69bcbb90e15 0x29f414d4d398a2a) (w 0x29f629680b116ee 0x289269dc28b07b9 0xea69ec5350a42 0x348269fc0110026))))))))) (q (q (q (q (q (q (q (q (w 0x11c2294d41880e 0x3516054829a9a87 0xae26a3c4110a01 0x2a0a6a4c2b704ae) (w 0xdc3d384a302d6 0x2a760dc8a9c9a97 0x24e4008800f1105 0x353e23089d09a9b)) (q (w 0x1ca44e84d518e3a 0x5cc0cf4d5388c2 0x15c447085749aab 0x238669685931a1a) (w 0xadc6a4837f0f61 0xcac1338c289aaf 0x6b410a4c29864e 0xccc64841ad84aa))) (q (q (w 0x2c427a8a18842b 0x18fc5264255814e 0xcb2648c6f50667 0x2ff46acc3270476) (w 0x356e27a84ef1a1a 0x10540208453140d 0x1f342808101081e 0x145c3f087e9164a)) (q (w 0xc2c0de898e9abb 0xa7414d833b13e6 0x8ec1b84d5f858a 0x27726b0c327065a) (w 0xc2c6b089f306ea 0x73c1b98d0d131e 0xae415b84f515f2 0x1f846ae8a9b1432)))) (q (q (q (w 0x29341628a611abe 0x271406b82970dea 0x95437b8a290df2 0x1fb26afc71112e2) (w 0xcc415b8ac19582 0x8f41954d6386ea 0x359627a8bfd1a1a 0x28646b3c51716e5)) (q (w 0x1cdc39c85791aca 0x2ac43f1829b065e 0x95414b8951118a 0xecc14d4d6592e2) (w 0x286428b8d5d01fe 0x1fb415b83731ab6 0x358c4ee8d650f96 0x23144b880d704aa))) (q (q (w 0x263a12ac29712a2 0x35765268d5b8c8a 0xc2c187825513e5 0x28a43878711058a) (w 0x293437c89c50dee 0x18fc52d42558dea 0x326a6b2cb611ac7 0xc3c6ad425584aa)) (q (w 0x1bd452682551abe 0x62413c83bc84ab 0x1e7c3d087a70fba 0x62407e47a18676) (w 0x81c22a4189815a 0x136420186f10866 0x63428b8a431432 0x28a416280fd0202))))) (q (q (q (q (w 0xfac25085048fbb 0x12643ee80a91546 0x6243d387a51506 0x296c50387a1008a) (w 0x190c31881d306fe 0x19ec33f86830d02 0x18b415c8d49056e 0x2a6c59287cd0ff6)) (q (w 0x1f843f487e30f2a 0x242c46182990fce 0x29341fa82c5129e 0x29844f9833b03e6) (w 0x11723d0ca2901ae 0x1ebc250845d8e36 0x20543c584190a0a 0x19f434080550f52))) (q (q (w 0x1c6422e44a18f6e 0x20543c584190f5e 0x1cb222ec0550f52 0x14742ea47af8af2) (w 0xfac282850108b2 0x11743d58a871072 0x140a1f5c7b701ae 0x28da22cc51d0b8a)) (q (w 0x290c696845d8e36 0x18c41bf83eb08b2 0x1e6c15c8d49056e 0x12843d7887110e6) (w 0x253c48588c30f6e 0x18ac3d743eb81ae 0x286427983eb10ea 0x29c05880ad0152)))) (q (q (q (w 0x2a60df81b90676 0x296c056c4d90c51 0x1c3c3888c910f5e 0x357418589f30676) (w 0x126454143eb8dea 0x1a0452d87a70fba 0x290c1f5867b0cfe 0x62407e8183031a)) (q (w 0x1c444a7890b1186 0x21c43f487cd0e1e 0xadc1bf8d490fca 0xcec14d87e11536) (w 0x27cc187897101ae 0x28a412a8d5d0616 0x271416286f50dee 0xfb421940fd8df2))) (q (q (w 0x10d402280fc8313 0xfae37a8d5d03e6 0x290c250c4d908a9 0x355c24c84590312) (w 0x3f41f580410f3a 0x296c3218631140e 0x2a6c59282b91922 0x6fc054829b0fc2)) (q (w 0x25c419d80d70f42 0x3574185830f13e6 0x1c44162894f1216 0x293437b8a290e1e) (w 0xfd437c89c50dea 0x13a2054ca6104aa 0x3f628b80b11046 0x32c21f5c1350ae9)))))) (q (q (q (q (q (w 0xc2c6ae44598af6 0x124c03345038dea 0x1ce439a835506ae 0x1cd2315cbdf0b3a) (w 0xd5c5fe80670926 0x27746b2863186aa 0x2544462862b191a 0xadc1d980fe8cff)) (q (w 0x20744128a9b0f72 0x2c407e84e90f43 0xfd433f8a190a2e 0xb1428189f301ae) (w 0x271437b8a290e1e 0x95437a8a4d0df2 0xc3c6ae40a98152 0x2a637a80a912e2))) (q (q (w 0x9561b1836500cd 0x140e20c841b1509 0x19fe03180610d31 0x1cb23d5c0c70555) (w 0x315219ec683067a 0x1cdc39c80c3048e 0x68a341c2ab0552 0x2d4441947af82e6)) (q (w 0x48408f8559061e 0x9c006800b0012 0x12cc2ba47dd8052 0x2edc5538cb0902b) (w 0x4743ee48258a22 0xfe454f410f821e 0x20e605987dd87fe 0x139467681bf0372)))) (q (q (q (w 0x18145e0872c90e7 0x180243ac18d0676 0x2f060c68b73163a 0x1a143384c558a22) (w 0x2da45e3885e9923 0x4940b781a29abf 0x145c5e74d658252 0x2c45d78bb69ad3)) (q (w 0x18fc41d4baf8a2e 0x237613b88dc9ad7 0x10ba6b5cd6b0035 0x190441d442f810a) (w 0x35be14682129adb 0x35c60bf81790651 0x35ba6b9c4d908ad 0x22826b7c0270056))) (q (q (w 0x196c4194d758cb2 0x35e61c082b49aef 0x143c07c81211121 0x60c0688029004e) (w 0x35f62ce84f69af7 0x19ca6bfcbd91191 0xcdc14c4d81844e 0xe4c1614d83837e)) (q (w 0x17043f7439383be 0x361e34e87429b0b 0x139a6c4c20d1125 0x139a0a6c151029a) (w 0x5341dc814b0292 0x11ec23e84e48293 0x54628a84e6829b 0x29f223ec57909cd))))) (q (q (q (q (w 0xde465f4d8b85c6 0x363631f801a997f 0x1bec6c7cd6d10dd 0x3400580090de6) (w 0x364e666886e9b23 0x2c00486fb1ad9 0x194c00d4d6d801a 0x13fa6cbc86f1b2b)) (q (w 0x202c20e4d9981b6 0x22611380889b37 0x364446287231139 0x367e17e8d769b3b) (w 0x34d26d0c5551ae9 0x2c00488c90a92 0x1bdc4654d35801a 0x14ee29d8be89b47))) (q (q (w 0x2a126d2c5a717b1 0x14543854da78822 0x9c6b98b509b53 0x1dbc59c4dab805a) (w 0xc246b78d949673 0x36b6006800b0012 0xd0c3fac78d0fe9 0xb40148d7c8687)) (q (w 0x36be390880c9afb 0x3400580091afa 0x36ce2bc8ad29b63 0x228c29680b10e72) (w 0x194c45c876f1b62 0x22ac1a68dad108e 0x2314006800b0012 0x226c1668d9d1b22)))) (q (q (q (w 0x364438b88c49b5b 0x2ee42804dad9b5a 0x12640444db18e16 0x246d68d768113) (w 0xa9a24cc00d0016 0x126444b83471b3e 0x3400580090056 0x35ba153cd9d0052)) (q (w 0x22e432288930616 0xa9c45e8cc50c7e 0x12663ba8714854f 0xae241fca9b107d) (w 0x1ce2080c1010fd6 0xcbc19d88ab0ed2 0x35be006800b0012 0x60c462875d0c45))) (q (q (w 0x1f3415b80ff0702 0x16fc3f087e91536 0x2c428b8baf0536 0xb401484f91146) (w 0x1bdc45380d7058e 0xa9c44f833b1136 0x145c4118b729b3b 0x13d446448238162)) (q (w 0xa46ce85791046 0x1bdc45382c7005a 0x34455833b1136 0xa9c44f80090016) (w 0x2c943e684369b3b 0x3f414d87e10fd2 0x228c45080fd8162 0x367428785490aa6))))))) (q (q (q (q (q (q (w 0x2c00488ab0676 0xa9c44f82c7001a 0x226c37b88a701ae 0x3f628b80fc886f) (w 0xb1c6b787a108f9 0x226c06b82a7113e 0x10dc69a85170162 0x188a23ec6f7114e)) (q (w 0x1f342a980ff0306 0x16fc2bc87e910ae 0x2ebc411829b01fa 0x34d4058851708fa) (w 0x229c06b84370ed2 0x3400580090dee 0x226c153889f058e 0x162c19b8d4a81fb))) (q (q (w 0x352427f85010b0e 0x2c945b9829b056e 0x1f2455887e31536 0x7405880ff0f96) (w 0x227c0c682c71116 0x226c06b851d054e 0x11f637988c4886f 0x35f440685c1179e)) (q (w 0x2428e84371192 0x22b444d800d0016 0x368c153889f01fa 0x188e006800b0012) (w 0x14ec3cd8ac9114d 0x330c1dc88c90ffa 0x22b40c6889b058e 0x188c455833b01fa)))) (q (q (q (w 0x227c004800b001a 0x14a466a40fd854e 0x14ee19d80b10b12 0x3f4311c38108f9) (w 0x3f644d82a7113e 0x1cb4302849d08fd 0x222c442801d0a82 0x31ca23fc18d0a66)) (q (w 0x1e9c09d8a830112 0xc9c23f858d11fa 0xdf41bf882f064a 0x30ec11a837306ea) (w 0xcec1a083710532 0x17c02e801d0e56 0xb1c14b888b110a 0x1f8c436818d0bf6))) (q (q (w 0x1e64432884510ba 0xa9c44f8b7710ce 0x3f443785331136 0x226006800b0012) (w 0x232a11ac5c118a1 0x228c21b847f8dfa 0xe04462857917b2 0x3444d82a7113e)) (q (w 0x32c221bc0090016 0x14cc5bb885d1562 0x2407e886f086e 0x11fa3d0c00d0016) (w 0x23246be880d0b82 0x231421b85410f42 0x226c153889f0702 0x22445580fd10de))))) (q (q (q (q (w 0x10de004800b001a 0x15042e186fb1189 0x35f45ec880d0af2 0x41445880b11192) (w 0x82441981f5039e 0xad41dd81cd04e6 0x1e6404488ab086e 0x21944338a9b0f9a)) (q (w 0x14cc0c68b7710b6 0x227c16380270056 0xa5c15380f5062a 0x2407e886f1136) (w 0x22aa044c00d0016 0x2c0048da50e36 0x7d604488ad001a 0x351c34081ab153d))) (q (q (w 0xa646a283410572 0x2a6c592872d067a 0x216c06b886d0fc6 0x2ddc45088a710ba) (w 0xcec28785470a6e 0x35f42c988ab09e2 0xa400e81f5101a 0xb1c4458885005a)) (q (w 0x21bc44d82a7113e 0x34005800901fa 0x29f20fac089115a 0x191c00d43418676) (w 0x7d43c988a2886f 0x226c16380fd10de 0x2c00682a7113e 0x29f46bf41f58012)))) (q (q (q (w 0x11fe006800b0012 0xcbc39c876d1b29 0x22b40fa857908fe 0xb1c07e886f0112) (w 0x2c153889f1136 0x35d223fc009001a 0xb401484f10a8e 0x22ac1a088c90af2)) (q (w 0xb1c07e886f08fe 0x3400582a7113e 0x22445681f50012 0x5bc07940899136) (w 0x9c00481250252 0x9c6b940fd8052 0x196445c8857005a 0x3400580090ca6))) (q (q (w 0x34005800910de 0x5be193882e805b 0x2df20fac2730419 0xeea1a0c2c706ea) (w 0x104c27e41f583ea 0x2bf41dc447f8ba2 0x7dc6c445d18e16 0x9cc0e680270056)) (q (w 0x1e8619c8cbc8f27 0xb1c1bf80db056d 0x21bc6d0802c8f93 0x2244006800b0012) (w 0x1f8c586402d8112 0x23f62cb8d6f0fda 0x23f415a81cf1989 0x3f41878833058e)))))) (q (q (q (q (q (w 0x22444884fb0aae 0xe04006800b0012 0xb4153889f1136 0x3400580091b5e) (w 0x29f638b88aa91fb 0x34005800911fa 0x2ae2016c02d08fa 0x9bc1d6447d844e)) (q (w 0x2a7e320886e91fb 0x232c37b87011b1d 0x24006800b005a 0x2a6c3c982b4805b) (w 0x1514437870b10b6 0x240688d7b0242 0xa4013800d0016 0xee41db80891122))) (q (q (w 0xa9c44f889b058e 0x2bf65f488c89573 0x21bc385850f0a4e 0x243f988670dee) (w 0x2c36456800d0016 0x1c2c43387991571 0x484287854510de 0x2458682b701a2)) (q (w 0xa4013800d0016 0x226c153889f058e 0x2c3601680891122 0x10e40e984a3083d) (w 0xfec1fb80430f0e 0x1e8c40184c31956 0x1f0c3e38cb70f4e 0x222c442801d01be)))) (q (q (q (w 0x22840f98ccb0087 0x48408f85430626 0xad41dd80d1030e 0x2a6c4228799056e) (w 0x21944338ab11022 0x1c2c42e886310b6 0xa5c01480270a4e 0x226c153889f058e)) (q (w 0xb445680891122 0x2fa21fbc70909f6 0x89c19643fb8a7a 0x219c37b8d92883f) (w 0x48406882b70fe6 0x130e19b829a8873 0x1ed454180ab196e 0x2244458885003a))) (q (q (w 0x1f8c1c0802d115a 0x216c54d825910ba 0xa9c44f889b058e 0x1a9438088b08f47) (w 0x1e8c0c381f48f6b 0x13ec013802b0f6a 0x219c3cc802d115a 0x216c54d82b5039a)) (q (w 0xa9c44f8381058e 0x30845c141f59136 0x172c1dc83bb066e 0x7d43a185cd0bfa) (w 0xadc068811f0626 0x219c43b8a9b0f32 0x1514437870b10b6 0xa4013801d0a1e))))) (q (q (q (q (w 0xb1c14b888b110a 0x1740d180891122 0x23141c0802d115a 0xa9c44f889b0dfa) (w 0x10e4004800b001a 0x22441638029004e 0x22b402e81a30112 0x227c44d8381005a)) (q (w 0x2c37e88c5054e 0x10a0fac009001a 0x22840f986010b9a 0xfdc2a18313076a) (w 0x34419b8121023e 0x1e6415b82b51572 0x2ac44088a9b108a 0x218c42d886510ce))) (q (q (w 0x2b4c38580b310ba 0x244378527199e 0xa4013800d0016 0x22444882c7052e) (w 0x22b402e81a309f6 0x1bf44628381005a 0x7d4153889f1136 0xfec46441f58dee)) (q (w 0x34005800903ea 0x2bfa0fac0891122 0x20bc43383270f32 0xe0429387230e16) (w 0x1bf437b88c510de 0xb1c006800b0012 0x228c456889f1136 0x5b40b8818307f6)))) (q (q (q (w 0xb401380290242 0x22440fa80e9054e 0xcbc0b743b58112 0x2c00483b90682) (w 0x227c44d82c7001a 0x60c55c416f854e 0x216c54d816f056e 0x143c38588670f32)) (q (w 0x241da854510de 0x226c163800d0016 0xa9c0448891113e 0xe0437e88c487ef) (w 0x226c193832f07ee 0x10a1fbc2a7113e 0x15e46678ab9066e 0x1c840f9880d0ae2))) (q (q (w 0xad4462811f0626 0x5fc1d18171056e 0xa401383f706e6 0x22840b484fb052e) (w 0x218c4088ab10a86 0x2194422885b1536 0x1f8c3d088670f32 0x143c456870b10ba)) (q (w 0x241da854510de 0xfec451800d0016 0x224401681f501d2 0x227c44d82c70112) (w 0x32cc4064043854e 0x150c45080430276 0xb1c385885d1562 0x22b40fa83fb1146)))))))) (q (q (q (q (q (q (q (w 0x143c153889f005a 0x22441da854510de 0x3400580090112 0x60c58640439136) (w 0x22741ba83310682 0x1c2c43387990086 0xed4287854510de 0xb1c006800b0012)) (q (w 0x2244153889f1136 0x1e4c1db40438112 0xad4433879903eb 0x146c385885b1536) (w 0x227c163802d115a 0x10c453889b054e 0x2a0c0e8878a876b 0x1e9c3d484130822))) (q (q (w 0x20342e0857d09fa 0xcec19b88ab1afa 0x2c00e8009076a 0x2c944458885001a) (w 0xad43e48865108a 0x216c54d82b701b2 0xb4456851b0e16 0x226c153889f058e)) (q (w 0x17421dac043114e 0xfde28d83390316 0x5c41fdc16d02dd 0xed2208c1830346) (w 0xa9c44f82c707ee 0x34005800910de 0x10c453802d115a 0x8c41db43b59136)))) (q (q (q (w 0xc92118c3370532 0xcdc0dd44398742 0x34420881208377 0x1740148027056e) (w 0x2244153889f058e 0x104644d802d0112 0x156a2a2c43516a1 0x1514449830f076a)) (q (w 0xb40448891086a 0x364446283810086 0xed6153889f1136 0xac2ac820d0625) (w 0x2244488297004e 0xed44504545854e 0x98413583b58a8a 0x3cc1d68121023e))) (q (q (w 0xa401380090346 0x3644044889100ba 0x1516153802d0086 0x5ec09083b5023d) (w 0x22444880270052 0x22c21dac54502e2 0x1a74319840f0c7a 0x2c943a182b509fa)) (q (w 0x1c2c42d88771536 0xa3c187855b90de 0x340058009076a 0x22b42e382c700be) (w 0x226c6c888c50702 0x227c0168043114e 0x143c08f8083054e 0x9c014817b0242))))) (q (q (q (q (w 0x15140b880891122 0x21bc433870a80bf 0x7ac15a830f0fe6 0x47c287805f039a) (w 0x20c0bd81710242 0x3400580090a8a 0x22441638029004e 0x364446283810112)) (q (w 0x17e153889f1136 0x219c59b87111179 0xb1c0e682b50fe6 0xa9c44f889b0702) (w 0xb44568d91118a 0x22420f5c043114e 0x7ac2ad8089021e 0xb1c006800b0012))) (q (q (w 0xa9c44f889b0702 0x22b46c888c50b8e 0x143c02188a7005a 0x60c1fd81a2821f) (w 0xadc068811f03d7 0x216c4338a9b0f32 0xb1c02e8029004e 0xe0401680891122)) (q (w 0x227c44d8d91118a 0x369a1dac05f054e 0xa6423f84fd0356 0xcbc3fe87e51056) (w 0x20bc12c832702de 0x7400487230e86 0x222c442800d0016 0x2284287805f0b8e)))) (q (q (q (w 0xed459b88bd0ab2 0x36415a87c9115a 0x47c0d1816d0306 0x23141c082b701a2) (w 0x229c44f82c71b22 0x2244013889b0086 0x17408780290112 0x5ba1fdc2a7005a)) (q (w 0x5b41fd88810f32 0x34408f81830346 0x1740148027056e 0x231402f8381058e) (w 0xa9c44f810f1b22 0x226c01680891122 0x2a0c0c1825282df 0x34406d87a7023e))) (q (q (w 0x11fc65582310e86 0x1ff443e814909fe 0x2ac43f187b7108a 0x5bc3f687f10f36) (w 0x15442ac88a31142 0x43c1da8b37117a 0xa4013801d0a1e 0x2244163888b110a)) (q (w 0x227c44d83810112 0x364446285c7054e 0x10c453802d115a 0x3440f58120821f) (w 0x35f4451851109fe 0x1ff44558721101a 0x1fc43cd87170f6e 0x9c006800b0012)))))) (q (q (q (q (q (w 0x224448805d0052 0xa9c44f889b0702 0x22b46c888c50b8e 0x17c02188a7005a) (w 0x6ec65b405d821e 0x18041878a831066 0x2cdc28888bd17ee 0x20ac58088451146)) (q (w 0x1ff43ff8d7d0fca 0x96420888ab101a 0x243a187170e42 0x2214006800b003a) (w 0xb445685c71116 0x4840c187c901fa 0xe0402e82b701a2 0x227c1638d91118a))) (q (q (w 0x226c02188a7054e 0x22444880270052 0x1e64208401d821e 0x43c02e801d1102) (w 0x226c6c888c50702 0x7d200ec2a7113e 0xa401582af065e 0x7444b82a7113e)) (q (w 0x232a016c89b056a 0x73c06b88b10e02 0xc141838833108e 0x2c004802b055a) (w 0x7444b8029001a 0x10e44d82b5056e 0x2c004874d15f9 0x176153889f001a)))) (q (q (q (w 0x17444883031aed 0x2c004802b055a 0x7444b8029001a 0x2c04021886f00bb) (w 0x2c004802d0ffa 0x36ac456402d801a 0xedc13b818d1172 0xcbc41988470772)) (q (w 0xab41578305060e 0x1ff4433805d117a 0xac016879b0fe6 0xa4006800b0012) (w 0x7444b82a7113e 0x225c16285f2805b 0x145c5db4043803a 0xb6021802c80bb))) (q (q (w 0x226c1538623113d 0xe046b688c480bf 0x21bc44d82a7113e 0x24016805f80be) (w 0xaba016c00d0016 0x35c15d4089865e 0xd4c15740fd908e 0xac38882ac821f)) (q (w 0xb400e88970052 0x24005805e82df 0x1964437405f801a 0x24005800d02de) (w 0xa401580888377 0x832014c01d112e 0x22b2044c0270056 0x150c29f8847031a))))) (q (q (q (q (w 0x227c006800b0012 0x21ba0f5c02d054e 0x2c004816f1aee 0xc0c07e41f5801a) (w 0x7d40448213039a 0x6ec42b81eb114e 0xa41db83b904e6 0x216c4338a9b0f32)) (q (w 0x227c013802b0e16 0x10c00e8897054e 0x17c44d802d0a1e 0x2c004816f10de) (w 0x93c1db401d801a 0xa60d58298804f 0x19c2013c257004d 0xb62b6802b8976))) (q (q (w 0x3fa021c5c109fd 0x12fc228405f831a 0x20ec37c8a9e8113 0x24005801d0e06) (w 0x103c0444009801a 0x10542e084fc8017 0x7619f8ae0801b 0x3fa044c6c11b01)) (q (w 0x6e414e40fd81ae 0x5be287870a81ff 0x6ae28084a309fd 0x20ec0ddc6ab0c79) (w 0x2401e803f0c82 0xffc1fc8a9c83d7 0x93e19d872c83eb 0x17fa129c7570e69)))) (q (q (q (w 0xc140e442578b8e 0x58c13bc2ab055e 0xd7458483e0853b 0xaa2153c0090ede) (w 0xa9c146828b0392 0x5640a042a786ba 0xc046cf886e867f 0x57c0d042a7854e)) (q (w 0xfee0ad83dc876b 0xbf443786611065 0x57c39c44118602 0x10441f0447f86ba) (w 0xa9c00d835d08fe 0xa9c208801a88ff 0x1a5c12382a88823 0x32e41538737092a))) (q (q (w 0xd74208880708fe 0x10461ae87390012 0x58c5fe86830199 0x201c15482ab047e) (w 0x10441ae8ad70012 0xa44121873688ff 0x1fc208847f05fa 0x104600482a706ba)) (q (w 0x1dac43782a71b29 0x8e411542a78822 0x169c3b687348823 0x128e0ab813e88ff) (w 0x174229fcc430ff9 0x11c22a2c2e9031a 0x153c090455b890a 0x17ce2a780ca8afb))))))) (q (q (q (q (q (q (w 0x215a204c4930811 0x112311c83b0c86 0x130c0828ce10f3e 0x2aca261c0b1031a) (w 0x2454846338012 0x1c460048aa48d07 0x2a4a033c00900cd 0x245a747938012)) (q (w 0x1e8e0048aca8f43 0x2c4a3dac00915d9 0x245ad47b78012 0x1fc60048b608f8f) (w 0x30b23ffc00917e1 0x2434a48038012 0x20460048bfa8d2b 0x2c22431c00917f9))) (q (q (w 0x2401f48858012 0xf6004803c807f 0xea040c0090101 0x2403e403b8012) (w 0x222e00488ec80fb 0x315a448c00918cd 0x2403f48938012 0x225e0048c7a80ff)) (q (w 0x325244dc00918d1 0x245a5489d8012 0x1f1600487c4913f 0x32e21d4c0090751) (w 0x2469f48a18012 0x177e00485de9147 0x18c212ac00904a9 0x2431546318012)))) (q (q (q (w 0xf961f284fc8013 0x2d9a00ec1bf0039 0x58406542fb85f6 0x62c2c586008c57) (w 0x13142c38256914f 0x131616382b484af 0x44009800f108d 0x2c7427348479222)) (q (w 0x22b628880b3114e 0x50240ac8150ae1 0x18a2458c0c10192 0x1bc245cc4d90ef2) (w 0x22d245ec76f051a 0x2474008800f0026 0x13642a3861e918b 0x1a0c1b2873891db))) (q (q (w 0x1cd41ab87b69523 0xd5439b4a938e72 0x2a4c2d688110f6e 0x2a7e0a98140953b) (w 0x2a9624a816500cd 0x2ace2ae804908a1 0x2ae618283070091 0xcb40b2823b00cd)) (q (w 0x2ad434a4acb864e 0x19a55ac66b048e 0xd440334aed8492 0x2bfe1548afd869e) (w 0xab4154816115d9 0x2c26114867695db 0x21ca586c0170199 0x2eca439cab10b12))))) (q (q (q (q (w 0x1d042ea4b138a56 0x2d2e1a983248bab 0x1ba25a7c3610d05 0x62422b4b51851a) (w 0x7741064b5b88aa 0x2dde06384f296c3 0x214c10882e11229 0x3cc063880703d2)) (q (w 0x24440938129013e 0x1dc03d82c515ca 0x26404b809500f2 0x171c310893883d3) (w 0xb8604d80970b7e 0x102c0f48b2d0e15 0x115422b840f07da 0x13ec04d809500b6))) (q (q (w 0x19045e882e1127a 0x27c079405b96de 0x842094c129024e 0x26404a81e305f2) (w 0x25143b68bba83c7 0x146c49c80570ca6 0x7a65eb805b80b6 0x207a170c76116cd)) (q (w 0x7c4106481f8d66 0x2e0e09e857496fb 0x160c49c85db1269 0x1e403b807b0b12) (w 0x2f4640c84c89767 0xcaa5ecc33b0535 0x1d5c39c4be9827a 0x2b5e3b78ad697e3)))) (q (q (q (w 0x16e2eb805b1261 0x18825fdc5970f05 0x16e04d809700b6 0x2db25fecbfb0e69) (w 0x24a45fe8b890d0a 0x2d8a5b6c0570aa6 0x24a45b68b75103e 0x252240fc0570aa6)) (q (w 0x41217dc81f05f6 0x1e1c0a5879f008a 0x3fc1fc81f5037a 0x2c45b984e9053e) (w 0x24a42aa891101a6 0x143c463808b1112 0x1f3442e87e31562 0x1ce4197865910ca))) (q (q (w 0x15c2878b2509fe 0x25c5fd86250b7e 0x1c2c40f89490136 0x207c4a480570a1e) (w 0x52e2878ae2820b 0x414496854716dd 0x207c4a480570296 0xd4c3918920820b)) (q (w 0x1ce44a881051232 0x15c5b88bfb05f6 0x2442082c81f1292 0x252408285bb175a) (w 0x15b2082c057103e 0xe04564414b88de 0x4165d28104853f 0x1eec2ea42fb9796)))))) (q (w 0x352456481ab02d6 0x24742ddc0d7176e 0x216c54d8b250dfe 0x24944a482e90e9a) (w 0x1c5c4a887650eba 0x17ec463808b05f6 0x244428b8105129a 0x2fb979a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,252562438029986288850331385860),(4,77380587629354282248609936),(5,905331286368460871),(6,103366958043229176145305673),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,1080970574069645424),(14,4612231002364569886765),(15,1261056277933662213),(19,11806208974138999431207),(20,11363464596172608692259),(21,1062978719642673354),(22,8707921669664318021834),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,12618009845614873600022),(34,145140367032329),(36,92369178460297),(37,109961364504713),(38,13423149193),(42,15089778950057228369924),(43,140752589619345),(45,68010194907122398661697657),(46,12617996332616766644249),(47,693275741697858330437659836436),(51,112161730035856),(58,14942214005766452543494),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,1062978720179380399),(78,10256777031044749778965),(84,1144051206965936181),(86,77380144799410672119652512),(90,10182836931263069331474),(101,810733705035423890),(102,954848893111279762),(103,954862087519248530),(110,10256632915856673923090),(111,10256777031044749778962),(119,963870386017198226),(120,963870386419859607),(121,963870386419851410),(123,1042373926229648409414894624793),(126,693273021577830176428665282580),(127,1387139475112747028),(128,217894373905014531829954412552),(130,16980385937),(135,1139513522209980564),(148,534854781291855223646099546248),(164,841895944026637555944877654045),(165,1058467972988494019),(166,1531272257522507853),(167,106389051217824414873919509),(168,12544330956260780974100),(183,206722749636664),(194,106389051217824415880568857),(196,1035945575865442501),(199,1582186419313723367543556622385158),(207,864779649745649816),(208,1008894837821505688),(209,1008911880453079196),(210,1008911880453079192),(211,1008911880453062808),(213,1540279456911450134),(214,1342104577746755623),(221,1085496718316322982),(228,94569275629730),(229,98967590576290),(235,10847144907794660253730),(241,1040432130579177617),(244,1040450270910160983),(245,8892389096103936671865),(246,1035927981128999074),(247,1035927981531660455),(248,1035927981531652258),(250,1724175668055445663579429754945540),(266,37783101291024319775170601),(280,96725429056287803458363437),(282,103367622126015829621792793),(295,14020088505352482988085),(297,1148557009039925468),(298,1139522868595826832),(299,871548175221081536211844767821),(300,1396176911138742319),(301,93695846661227923003342903),(315,9187325324954648723604),(316,11216124826914795126824),(327,864788446912544936),(328,1080961229026328744),(329,1080969475564880044),(330,1080969475564863656),(334,75263786578667493039292573),(335,93696436884977388733521945),(339,9334926305739763105938),(365,1387144423317872681),(368,1157565307067441273),(374,74961259993875254596665493),(381,1157548809494077525),(409,139653412798577),(410,11363460092572981239833),(414,1711436584052072493),(415,995415375020777618),(416,11806208973589176557600),(417,2515206977083842388215272709423108),(436,1135012671898730676),(437,14228742341),(457,7121271975400382472342),(459,77380660947902329770156057),(467,1144019871287689398),(468,9445872498505571590288),(474,1008927823371681944),(498,12617996333166656790595),(501,990912328102273181),(507,299610809168213918172934742045),(509,77378373754336014173970581),(516,130305551278274),(517,116561924366530),(518,116561924391109),(520,837765199679496354),(526,12027736546106405347394),(527,1058450378587496602),(534,963883583378350274),(535,1035937878814245023),(536,1035945575865450695),(537,1035945575865442498),(539,8855310942778535387239),(540,1148521271623278762),(551,65289853509026811628535944),(556,12544222869319833788441),(558,139652607492221),(560,15033917536),(574,1148547110146531482),(575,1139543212715417813),(588,1121528812863496376),(592,8892344072204908544136),(593,851282594758877330),(598,1004421478052601992),(609,254446342055318571857957577284502445893746767322808324),(610,11437274093764252966950),(612,12396716465226540220488),(621,1008921229322191048),(622,1080978823360118984),(623,1080987069898670284),(641,17115575191167699038926681480905146372),(664,1117015866313211993),(669,37782510914149167575506969),(671,176479737151544),(672,4464548966684787482649),(674,36573585108045337685622809),(685,981897982089142466),(702,64382716206256697879199880),(704,12544195846072802320452),(733,465557787480014661265181231861147428323334),(744,36573252963067570082480160),(751,68010305569549354142023824),(752,959370086870974611),(753,16644964520),(759,1144037465621479638),(761,65592084932391524614971538),(762,70730351788226115544768659),(771,3800452668132514504777),(785,1035937878478438546),(789,851279295821291666),(792,77380587467212599424671888),(793,9335119983614021296272),(818,2810167),(831,138554371817629),(833,1139541013624488080),(841,138554573168874),(842,8781708629464334024848),(862,1531305793096974421),(867,1071985917487964323),(904,8781708628913437245584),(930,1067474072664383642),(934,1693419986049572889),(943,954869236425367636),(961,14832844945),(962,58337681405927365620793497),(963,14499438098204019703812),(964,11252856182725641633796),(965,14647012050793696116740),(966,14794631044877875544068),(967,15089787958356128956422),(968,1878051628054650953),(969,1139532216457855120),(970,3481957),(971,968384434159100025),(972,3547457),(973,3449143),(976,1139543211574304912),(977,1139522868864327824),(978,14315015698961427202052),(979,14499483139698522718212),(980,14610163604140780027908),(981,959370087072440473),(982,14942204997467551956996),(983,1008928924963709084),(984,14351918195407746891782),(985,1582216129875072045039775274549252),(986,1139543211171651728),(987,1139543212781961360),(988,3547417),(990,14429593720),(992,3186967),(994,9445872505652329848976),(995,8744810656961022754960),(996,11437373174605322559519),(998,3514649),(999,3416411),(1001,120960977551519),(1004,3186987),(1005,11437373172956055117849),(1006,1724175665335251888982071854546948),(1009,3416373),(1010,3449141),(1013,2547993),(1015,106389641527148872808980553),(1016,9445872508950462038160),(1017,3547447),(1018,11695578040494670872580),(1019,106663500726277),(1020,2629943),(1023,7822248249101095469202),(1024,101166076797049),(1025,1085497818096042128),(1026,106663500726289),(1027,106663500726417),(1028,3187015),(1029,3252551),(1030,981891382267494490),(1031,136904230830134),(1032,1139534415615328400),(1033,3187019),(1034,120960977592474),(1040,3449173),(1041,27808503967444253914079257),(1042,240188780772717486579110027289),(1043,1544801198547673143),(1045,3449175),(1047,873800593164091450),(1049,873790697559441448),(1052,14124447072712326717601454937149063172),(1053,1035934577795940454),(1054,1677910021),(1055,2892087),(1058,3514721),(1059,927837191354384408),(1060,3416421),(1061,999920078253678739),(1062,3481959),(1063,3416427),(1065,927840490963058740),(1067,900826588974825544),(1068,1053948976305422442),(1071,106389641527148872808964169),(1072,8744815157811736830106),(1073,1139532216055201936),(1076,1144020968852832382),(1077,1396217593001721878),(1078,3416445),(1079,1116999371088609400),(1081,567611759179171131060178413560187211268100),(1082,2535568624824790168057856701931545),(1083,3383679),(1084,93997229354213564211183624),(1089,1008912980031717472),(1090,1153060609002537121),(1091,131954281685163),(1093,8781708647608557986005),(1094,1139516821147672730),(1096,8892402629445491589264),(1097,76775054691294352141205650),(1099,8781708629464333967504),(1100,819721658540924933),(1101,72846562340409221231902864),(1102,7600842276523591581840),(1103,9445872506202085662864),(1104,9445872505650249171088),(1105,7600842271575050961040),(1106,72844901930781155104465056),(1107,106389051217824416216391709),(1109,1135013769598091388),(1110,240188780772717486579781115933),(1112,8043739782374401204373),(1114,873798394140835894),(1116,72846082657525255842046112),(1118,9335137998563561709737),(1120,873803891698974784),(1122,927841590474686518),(1124,954869784503271508),(1125,963876983758012502),(1127,31132238202054700417024041),(1129,130857655943341),(1131,1058466322244468931),(1133,12080996517),(1134,96718234826097957422948393),(1136,581899828622128851009372848280),(1138,828761848514101396),(1140,959367887847751827),(1142,77380144799411771899814089),(1144,9298240007917838893258),(1146,1117015867252736089),(1148,76171182144862936817508547),(1150,9372022455321329320094),(1152,67707741978670179422249049),(1154,1544765462204956694),(1156,1071986469458288813),(1158,14631256189),(1178,981897980142665818),(1209,819754099503210553),(1210,102265856663610),(1215,117659019452502),(1329,1117015867253227609),(1330,16108011641),(1331,136355548954727),(1332,136355549855864),(1333,16644964582),(1334,864790092622274615),(1335,864791196093849657),(1336,1008923977697927257),(1337,6715371514092491055158),(1338,7084369471803746623542),(1339,7084369445960928378933),(1340,972894630655205529),(1341,131956428709984),(1342,1135013769598091391),(1343,140754468577483),(1344,1715904447135522836),(1345,14462598659850004201478),(1346,1582191371073917402547305542893572),(1347,2089281327771555914135819929124868),(1348,986402131136774339),(1349,869299194237984922),(1350,1148538865957069002),(1351,1148547112361484495),(1352,77380587575319883282817168),(1353,9445872508950931792016),(1354,11363577186163292930073),(1355,70730351788226115544473747),(1356,14130629347210839908377),(1357,3383607),(1358,9445872508951267336336),(1359,981873240057274514),(1360,1062978719374139562),(1361,14351864145614343290884),(1362,1067474620406661264),(1363,2810197),(1364,169328549208069),(1365,1148557008972775612),(1366,93469427425317),(1367,126453568970865),(1368,3416405),(1369,37222785694764054411108282397271195792),(1370,4807512969243795235155753087295632),(1371,106389051217826615440973849),(1372,1121498024188706953),(1373,1071985918763180234),(1374,12654903335411828588576),(1375,131956832206944),(1376,1400652473219588116),(1377,1589822351414583366),(1378,17114792176),(1379,2089200),(1380,11437373172956122243097),(1381,8154379719369760653456),(1382,8117553784117240520858),(1383,7010609527555657932954),(1384,169882667384888),(1385,4464526445387645911060),(1386,13135221312145821564964),(1387,1139543211641413813),(1388,8892199939422498898056),(1389,9187564022331767832712),(1390,1058467972921188506),(1391,1693419986854780953),(1392,4464508415594027458596),(1394,1040411236636237849),(1395,4464508416693539102758),(1396,2548021),(1397,186922882998277),(1398,8744675526429528850576),(1399,990910679573176515),(1400,1058466323385409690),(1401,9445881516151260635312),(1402,1139515171880214682),(1403,77380144655278989221634208),(1404,118761551593629),(1405,9371950397727291392174),(1406,918838240383246480),(1407,7527113856371033145488),(1408,3449209),(1409,990910679573176521),(1410,1013428677710029001),(1411,3088665),(1412,1062978718233223331),(1413,1445688469493293076),(1414,954870333856481429),(1415,927846537807249552),(1416,14130642861308592717856),(1417,1531290399934160969),(1418,9445872508950126633136),(1419,851281496790900884),(1420,986392784549527699),(1421,1139540462862295221),(1422,2892117),(1423,1153058408301502617),(1424,1121502422638174372),(1425,8154420255614765015204),(1426,3383639),(1427,28413151358217949832331284),(1428,1724930340235698246),(1429,77380144848958515364765897),(1430,1697908742471475270),(1431,1139540462795333820),(1432,1697907642959831108),(1433,6789190041979644567688),(1434,1693419986250899511),(1435,13872496532316647596085),(1436,76473450290568017609162921),(1437,1139516820946329748),(1438,77379554490082916455153817),(1439,68010047216050380687458440),(1440,9445881516149314232496),(1441,1153054009651191984),(1442,15436677288),(1443,16107765928),(1444,9372067505057135509588),(1445,1139515171880214698),(1446,1153060607593291933),(1447,9335119983614289748112),(1448,9445818464107209695401),(1449,131951127109705),(1450,633902378027382622375491084361),(1451,126458199416918),(1452,121510263562434),(1453,69521204585165703364550792),(1454,8523224525002375504008),(1455,8523265057399021838472),(1456,8523188488507969790088),(1458,11363577191111565156377),(1459,16107315321),(1460,12618036868861905264713),(1461,7342349128574266171448),(1467,990910679572979865),(1468,11363739320698083385380),(1469,15436226681),(1470,569507430690105025281710637192),(1471,106389051217824415880847385),(1472,12544182333623511719961),(1473,990912328102273171),(1474,141303956119697),(1475,1040411232206790679),(1477,11437274092115052650518),(1478,93694961046369001632358425),(1479,118760746303633),(1480,77378373745326066475860128),(1481,103372344708673130715602969),(1482,240188780772721991278920130585),(1483,16711295089),(1484,36573252940546272940818452),(1485,1148557009375559900),(1486,1148557009375559868),(1487,70730351788226115544826010),(1488,12282110054),(1489,16980353169),(1491,1153060607929049276),(1492,16644636817),(1493,16711917713),(1495,232759024658444849163868217369),(1496,106389051208818866430599248),(1497,9408843860031757328469),(1498,103372566069602015230222361),(1499,12617996333166656675865),(1500,3088727),(1501,16912621695),(1502,16644186215),(1503,8302012198410808631365),(1504,240188780772721990179408486425),(1505,109960894554225),(1506,17046839421),(1507,2892119),(1508,628946084214071732560241180846),(1510,1187926),(1511,38386863157014934019563545),(1512,14462751801482010001480),(1513,16711295102),(1514,8486475169087945318513),(1515,15503335550),(1516,11363757335096391540756),(1517,9335137999112042094736),(1518,128656686538949),(1519,77380587629354282248519824),(1520,17113743446),(1521,9150512897751291920504),(1522,7084401006900703273116),(1523,1531277205794627657),(1524,986391685037899923),(1525,9445881516149381128361),(1526,11437274092115052650534),(1527,1067476271016558792),(1528,1148557008301686972),(1529,12544222869869724082244),(1530,923343489412317364),(1531,106398090135931332913127456),(1532,38387859321730061505667097),(1535,128657827389637),(1536,131957302050973),(1537,126458065264724),(1538,8892402623947866644656),(1539,123156108107928),(1540,1062978720179642575),(1541,1387199398966394933),(1542,1058450378654703779),(1543,77379480572492335677833375),(1544,9187383865151929393302),(1545,855787295844130979),(1546,60755311598650549368701076),(1547,1004420376862843026),(1548,1153058407294771353),(1549,1139547610761666747),(1550,104466155388989),(1551,1058450378654703791),(1552,1396146674501820463),(1553,1153054011731583152),(1554,77380144848953016866701473),(1555,12618144953603694714950),(1556,8744810636617775857818),(1557,1058450378654703789),(1559,1004407183126257823),(1560,9298082356639026282652),(1561,16107864148),(1562,65289410679062857581273236),(1563,65289410679062857581273238),(1564,139654889898068),(1565,96717644530288698296016921),(1566,131956832108628),(1567,1153054011597381808),(1568,17047175293),(1570,128657088569428),(1571,1153054010724966576),(1572,77378373745326615895974041),(1573,1071986469458632911),(1574,1153060609002922172),(1575,119860995547220),(1577,8633891473697612832933),(1578,240188780772717486579781115929),(1580,76775645059171102991573206),(1581,1004404981955256466),(1582,864791192536604731),(1583,15705260157),(1584,1004420376862851223),(1585,122609439637699),(1586,15704998013),(1589,131403384914083),(1590,1008928922883293336),(1591,139649252049017),(1592,959372835851509917),(1593,1053948976305422461),(1594,72846562344929316084162736),(1595,126458199482454),(1596,2292152470062705267505270049783812),(1598,96718677547955176495046704),(1599,8781713157803979694253),(1600,1144037465285902431),(1601,14631256191),(1602,8043744285420178628660),(1603,119858042708058),(1604,136354877866025),(1605,1531277205526192205),(1606,17047437371),(1607,17047437498),(1608,1139543212849717450),(1609,126455112474726),(1611,1585320401457315857),(1612,17047027838),(1613,139654688211070),(1614,16710942774),(1615,1153058408301600921),(1616,139654687866982),(1617,846823529135496283452978421785),(1618,1008922878186037335),(1619,1589821251902939204),(1620,138555176222774),(1622,11363487115820214427668),(1623,4665206772184756009858194104090628),(1626,131956832157786),(1627,118780540864369113610452996),(1629,77379480572492335946268831),(1631,96717644530287048760139807),(1632,1071986469458256035),(1635,1153060607526183069),(1636,136905304703062),(1638,1693419986855043128),(1639,36573400640615595303673875),(1640,117661368910023),(1641,109962438058024),(1642,27808540860932401333182484),(1643,139654687866934),(1644,9371810780636921716795),(1645,29319587364915352709799961),(1646,17047027771),(1647,837765199746654375),(1649,139654889177147),(1650,12618144956902229598230),(1651,140754468700221),(1652,140754467659837),(1653,12618072897658924228687),(1654,12544200349672429494291),(1655,16710811655),(1656,16643334151),(1657,16643334161),(1658,614080526323379183558149144696),(1659,510089935508051612032952303656),(1660,66801121355896757796634760),(1661,9371909829042063024217),(1662,792319407653467451461401509913),(1663,1008921229322182856),(1664,66498779238544706291056787),(1665,4464548966684518973457),(1666,119861196669018),(1667,9371954915614596522074),(1668,1135033558257049641),(1669,1080983765457256489),(1670,98966449619093),(1671,12986944728738331992096),(1672,138549740404857),(1673,96717644530288698228908057),(1674,106389641527148872808988749),(1675,1144051209583935583),(1676,126456723021888),(1677,136905304703030),(1678,15502852103),(1679,1139531116745236628),(1680,990910129817329860),(1681,12617996333166656823363),(1682,8117526766917053014168),(1683,13624737989),(1684,96717644530288697490612249),(1685,126455917715508),(1686,1013430327178862740),(1687,188022394642439),(1688,2810137),(1689,1139534415280119956),(1691,188574365057080),(1692,12618117933655130808342),(1693,77380144655278989490102432),(1694,1117010361305341977),(1696,990910129817362633),(1697,7969898772232433639577),(1700,1396146674501804054),(1702,8265069193209423577184),(1703,15033172026),(1704,15033409632),(1705,15033172059),(1706,1004408280825692312),(1707,7890624882221308542132586534797318),(1708,104466155413658),(1709,139649252048999),(1710,139653413142654),(1711,2292167330180651074162833566113865),(1712,76169411041232688092774554),(1713,139654083887207),(1714,554662426678488025538321612936),(1715,12544200349122673680409),(1716,38386863152510234880565273),(1717,1080990367426560146),(1720,1004406083547381919),(1724,11437553318590484504614),(1728,1071986469458370735),(1729,1387144423116546093),(1730,106389641527147773230243913),(1731,1720506457818644542),(1733,544982288182976537),(1734,1080970574069645415),(1738,1080970574069645433),(1739,1117024662003662994),(1740,12617996333166656675871),(1741,14647174204573161676866),(1748,1693419986183954488),(1752,4464508430438373982230),(1753,8154005864518749978644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e463808b0b75 0xa7a253c4a719d5 0xb44058833b1582 0x175637c83ac8b77) (w 0x2ed23cfc1051775 0x25445e689110a2e 0x1eee42d8b250f3e 0x17ec4a482d90115)) (q (w 0x216c59285631536 0x24745e689110a2e 0x25c31287830dfe 0x25443dd85bf0136) (w 0x18945d582fb0f3e 0x26c04b87bb0b7e 0x145c3c8408b85f6 0x1e444148b928f23))) (q (q (w 0x189449485bf1766 0x26c04b8bab0aa6 0x244428b8105129a 0x254417d8057179a) (w 0xe5c38547918f3e 0x22c3c889490e9a 0xbec4888bcd0a2e 0x2d52045c79f12a2)) (q (w 0x1554494809b0132 0x22c02b85571292 0x15544a4892916a6 0xbee04580570aae) (w 0x1d744a485151799 0x78c48e439785f6 0x217449e8915166a 0x139455886470cc2)))) (q (q (q (w 0x24943b089450116 0xbec3ae89490eca 0x78e0458bbf072e 0x25140f181e9155d) (w 0x2f343ae89490ec2 0xb4c15d41e385f6 0x18842aa8bc283d3 0x25240f185791766)) (q (w 0xbec3b0875d128a 0x4144a6809b012e 0x4144a68bc50116 0x24b42c987828117) (w 0x151c5d441058116 0x22c49680570a92 0x78e00a813e80af 0x2f5215dc6590f79))) (q (q (w 0x1dcc4a282bb0dea 0x19644a4854900ae 0x9e215dc08b125a 0xb8402b42fb8f12) (w 0x24a42a38b8e85c3 0x1e5c045892d0576 0x1dc4a8805b0bf2 0x26c31082e100f6)) (q (w 0x24a42a38105012e 0x16e045892d0576 0x15c02d8b851291 0x16e0f8820880af) (w 0x22e3298b971291 0x1d9c04bc6850e69 0x1c7c4a08717129a 0x41604589451756))))) (q (q (q (q (w 0x8a433986ab16f5 0x15c4237813d100e 0x24d45d186850ada 0x25342df89411242) (w 0x1d0c38f87230e42 0x1e403b807b0e2e 0x24c215dc91d0702 0x24f449484550856)) (q (w 0x190432c850f0a36 0xaec43e8b010e16 0x254082894905a6 0x247402b89390136) (w 0x1df215dc08b128a 0x26437786eb0d0a 0x1c7c4a080570136 0x25141d8873f0e12))) (q (q (w 0xb8615d869d0116 0x84c10881af0395 0x84c0d78210872f 0x2eea215c099012a) (w 0xb844a486ef0ece 0x22c4a282bb0d3a 0x3392045c09b0132 0x10ac0e5409b8a22)) (q (w 0xb8637c808a8577 0x10ae4a486411741 0x2d9a045c08b05c2 0x22c4928ba315ae) (w 0x10aa170c1051292 0xb845dd442b820a 0xc2415d880085c3 0x249402c865b122a)))) (q (q (q (w 0xb8408289490116 0x24e456f891100b3 0x214c082894900ae 0x1ec03c807705c2) (w 0x7345c3886a80af 0x2540db8801041a 0x15c42d8a9b0132 0x190449e865b122a)) (q (w 0x10ac48e81051292 0xc92045c0591222 0x734490820d11b6 0xadc15c8373070e) (w 0x22c14c832f170e 0x24f448e891115ca 0x19042158059122a 0x216c3f18a9b0cb6))) (q (q (w 0xb84429805710ba 0x1dc03d81051292 0x15e04c809500f2 0x15c5e9405997ae) (w 0x15e02c893d177a 0xee41de825104f1 0x153c0638c3480b3 0x5406740778606)) (q (w 0x1ee114867280f3 0xd12045c54f09e5 0x6c40e440958fea 0x41628d80428133) (w 0xab2128c3810989 0x32a15dc0c70606 0xcec57042e1802a 0xb1c14c434585be)))))) (q (q (q (q (q (w 0x10ae2c48bf2870f 0x2272310c34d0e71 0x15c58746618022 0x1d7605d80a48e9b) (w 0x4400780131181 0x4c41d476580ae 0x1e0e02b8011001e 0x337a208c1b10821)) (q (w 0x1bcc054478984ca 0x1e4629b8d328153 0x1a1c9c2f50725 0xb7429d400787d2) (w 0x14ee4578cae87d3 0x2eba0c7c08f031d 0x1cfc66e47978596 0x3de28b80f68f3f))) (q (q (w 0x7d2281c0370a05 0x8443940238046 0x16cc03185b68043 0x1b2404386ca83eb) (w 0x15c0aa80668b67 0xa7e168829e8b6f 0x1982364c6571309 0x1b2e136866180ae)) (q (w 0x84a3ddc0470421 0x122c20547bd808e 0x10cc3fac45308aa 0x201e322898c9003) (w 0x44009800f1155 0x18fc52c481f80ae 0x21ae3218a049077 0x292a439cac11591)))) (q (q (q (w 0x5841b8483b9076 0x56c02381249113 0x17a44ec1a3034a 0x2f0202fc0b105ba) (w 0x12442de48c18a52 0xdac2bb856d02b2 0x12a424184de918f 0x245624685bc9223)) (q (w 0x18fc48cc65513f9 0x24863218a00923b 0x2496322863f1311 0x249649286c9148d) (w 0x228e02b800f1145 0x265a494cd2b1349 0x24b64d289a10c92 0x24c6321863f1401))) (q (q (w 0x24e6168837519f9 0x16f249ec0a3027d 0x56409f494180c2 0x25da4a2c5770ada) (w 0x18fc4e941bd837a 0x14445d8494993ae 0x25462438472929b 0x115c22a83ed16b1)) (q (w 0x187c186830b0092 0x15c26c85530932 0x19c55a807e955f 0x11bc2338135027a) (w 0x7741074ab580ae 0x2b5e31f89a49583 0x30d256fc4a919fd 0x81c0244ae3861e))))) (q (q (q (q (w 0x292572cb5b00ae 0x19044d04b0f82f6 0x2d56023855e96a7 0x26425b1c0470411) (w 0x4d41954b6785b2 0x5fc0bb857096db 0x24f60ba893c96df 0x19c2cc812f0ae1)) (q (w 0x11c25b8c05708ce 0x12625b9c4b107e2 0x268456b8b758616 0x1dac3e24b7b8dea) (w 0x2a4439a47c580ae 0x9544504a9180ae 0x2e1602b85a10b46 0x2e1e4eb87291461))) (q (q (w 0x323432986f31465 0xc6439b8685170e 0x2e263948a91170a 0x2a445c286f31919) (w 0x1ab43238b86971f 0x323437d8a2d0632 0x2e3c51986710e52 0x2e2412a8733090e)) (q (w 0x15c5488b850e52 0x3c009882e9713 0x27625c7c0570022 0x1bec4e986470de6) (w 0x121c33886ad170e 0x2e1464189dd04aa 0x2e2439b83531522 0x2b1c4ee4b8780ae)))) (q (q (q (w 0x1a145c48b851906 0x2b125c4ca91170e 0x1c8452f4b938d0a 0x1c845184b979466) (w 0x2e5c3298a5b1743 0xcac11482771726 0x1a340ac81631712 0x2e1c34287330d06)) (q (w 0x2e1e02b8a91170a 0x29645c4c71714b5 0x1c5c3908a349727 0x2e5c22e8a60972f) (w 0x2e962e38bce9747 0x15d25d4c3810e85 0x14645b44bab8b36 0x16942d48066975b))) (q (q (w 0x1940e545a580ae 0x2ebe00b80150816 0x24f25d8c17f185d 0x4c67b4bb382b2) (w 0x119c2b94bb580ae 0xd5418e80670f26 0x19ca2b9c05706ae 0xaaa5ddc0570d06)) (q (w 0x2bf25dec0c305fe 0xe044f64afd80ae 0x17b45f14bbf94b6 0x33d25e0c0570bd6) (w 0xaba5e1c0570026 0x95439b8bc5848e 0x9140e54bcb80ae 0x167c2cd8066979b))))))) (q (q (q (q (q (q (w 0xfc31e4bcf80ae 0x198400780130022 0x10a431e4bd380ae 0x5dc19f4bd58d6a) (w 0x18ca19fc32b064a 0x15c341463380ae 0x1c4602b87108d07 0x12a033c05700cd)) (q (w 0x15c024404b80ae 0x1e4e02b87928093 0x1e8a3d0c0570f41 0x15c3da47a380ae) (w 0x1ede02b87b68f6b 0x1fc23e3c0570f8d 0x15c5ed47f180ae 0x200e02b880297af))) (q (q (w 0x204234ac0570d29 0x15c431481180ae 0x4e02b801290c7 0x42007c057001d) (w 0x15c448401180ae 0x225e02b88969123 0x227a44dc0571135 0x15c5ef489f80ae)) (q (w 0xea602b83a897b7 0x177a450c0571141 0x15c12a45df80ae 0x18c602b863084ab) (w 0x2a4a004c0570011 0x15c54e4a9380ae 0x2ace02b8ab2953b 0x2bb257fc05715fd)))) (q (q (q (w 0x15c5654aed80ae 0x2ae602b8ab89597 0x2d3a552c0571549 0x1904649405780ae) (w 0xd5410e8324969f 0x2f7e0a0806702ee 0x26144b3807713f9 0x288a5f1c9a1141e)) (q (w 0x1db454e4bfb8ca6 0xaa417682ae953b 0x2ff63aa8a9285db 0x218a556caad0569) (w 0xd540334c2d86aa 0x19a621c357185f 0x5021a5c34b0692 0x94a628c32b02ee))) (q (q (w 0x8940084c578b4e 0x288c3238a1e844b 0x31a6347825498cf 0xaa263dc7390e6a) (w 0x8ec1174c938386 0xff4653894c845f 0x16bc12a4c958af6 0x31a4653c7370e6a)) (q (w 0x1c944e74cab8fe2 0x355430f4caf8e4e 0xb644d74cb18c52 0xb4c4ab4cb385d2) (w 0x2fc2659ccb312b6 0xd546154bf18b4e 0x4d423380669857 0x19a65cc5710ada))))) (q (q (q (q (w 0x1eda65ec35b06b2 0xd4c58d82ab0186 0xa1c0af80669987 0x331618583d907b6) (w 0x19c665c159064d 0xc9266fc4950486 0x57c0338ce1847a 0x12543b58cdf07ba)) (q (w 0x17c0df834299bf 0x1e5c2c4858b0b0e 0x6fe41280d7152a 0xd0e35882830dd5) (w 0x14325b8c5dd16e1 0x16942794ce5884e 0x8fc1484ceb8a96 0x83c11f82928523))) (q (q (w 0x1e7402242938422 0x3c00888ca808b 0x5740cf479d8026 0x33d6007803e9197) (w 0x33de35987630ea1 0x1bbc3738243051d 0x5fc137801099fb 0x4c4344d2b8976)) (q (w 0x12ec1378d35801e 0x202c3d44d3f82fe 0x34fe6958d3e9017 0xee26a2c18d1485) (w 0x11bc3384d478676 0x355614082089a97 0x1826306860909dd 0x32e27a8af90195)))) (q (q (q (w 0x8b2669c65b19a5 0x5e41968bb10476 0x32ae3aa8caa9adb 0xac26b7c36b08a1) (w 0x14f45bb4d73838e 0x170428d84fc8a7b 0x2cf626c8b3c9aeb 0xfca560c1c31581)) (q (w 0x35de20084510906 0x143c568cad10535 0x35ee27b84ef014e 0x205640a8bdd0ae9) (w 0x35f61b186910e6d 0xf641ee82f70341 0x165c446838b0276 0xbde3c9835f0b46))) (q (q (w 0x28a2446c0111a69 0x149c28a8a430bae 0x5d405180f29a6b 0x362613583ac9aff) (w 0x200c5b6cafd16d9 0x22426c7c6730d0e 0xfca6c8c06708ce 0x4f465c80810922)) (q (w 0x8a457885e50972 0x32e26c9c4670442 0x8842f28d931576 0x36343c14d9388ce) (w 0x4ec09e80131b3b 0x364433884950aea 0x1c0403184671b26 0x364e11082270452)))))) (q (q (q (q (q (w 0xcaa543ca870569 0x19a6cfc13502c2 0x194c52c4da186ae 0x282429489609b47) (w 0x145c4b24da5943a 0x14745064da78a22 0x36966d28da712be 0xaa415783030199)) (q (w 0x29643298a5c9b4f 0x290c67d8a5e9b57 0x28942e38a3e99f7 0x36be38c8a509b5b) (w 0x10ae521842b1431 0x36d638b871914a9 0x28a2215c42b1451 0x36de5218a190a22))) (q (q (w 0x281c52d86491499 0x291c20a8a009b73 0x36f63248a4a9b77 0x28f26dfc71f1489) (w 0x370652d8a230b8e 0x298451385c71481 0x201e4038a4a9b87 0x29626e2c3050551)) (q (w 0x324a6deca051b7a 0x30ec4b44dc7860a 0x1c7c23089eb1346 0x1eaa6e4c8670f32) (w 0x1c7c5294dcb85fe 0x1e8c39d4dcd8e2e 0x2974684898c9b9f 0x28f466d896a9a13)))) (q (q (q (w 0x37464eb89ed134a 0x27a44d08d1312cd 0x33a6e9ca3913a6 0x3756092812702b6) (w 0x280c5128519147d 0x55409f4dd794e2 0x376e31f89d69bb3 0x15ba6eeccdd1291)) (q (w 0x28626efc17f02ee 0x37345304d359a6a 0x9bc13386729bc3 0x379639189da9bc7) (w 0x36d46f04de79882 0x25f6322897c9b6b 0x194c52d4de1941e 0xe841d180109bd3))) (q (q (w 0x37b611181b49bd7 0x141c2164def84d6 0x27c416d898c8a0f 0x293216dc9db1352) (w 0x29726f8ca070c86 0x1c9c5294df39b5e 0x37626facc6513b6 0x37a452f4dd98142)) (q (w 0x27743938a549bef 0x1c8c38f89d49bf3 0x29da6fccdf91bf7 0xb1c4f74a7794da) (w 0x287253bca771382 0x3c00d4dfd8a4a 0x29145d68a209bff 0x2c94230871f13fe))))) (q (q (q (q (w 0x380618182aa975b 0x2764701c65313ad 0x271416689aa9c0b 0x38260de89929c0f) (w 0x382e5ee83ef0101 0x27d450786491425 0x7e00f888e9c1b 0x297a447ccbd055d)) (q (w 0x38464ec8e0f8e46 0x384e4c7864b1499 0x385600784b31705 0x212c70bce0b0ad9) (w 0xcce1998a5a9c33 0x4fa70dcafd055d 0x289a70ec15902ee 0xaaa70fca410a36))) (q (q (w 0x29403e4e21997a 0xab2711c17b02ee 0x14544b04e2585e2 0xf0c3134e278a5a) (w 0xbbc15643c18782 0x58c0b282ae9c53 0x38b62cc80669c57 0x26ac4f988c112e1)) (q (w 0x2772717ca431432 0x1c744ec4e3199ba 0x19c425d86ce9c67 0x5ec4514e358ace) (w 0xc8619085769c6f 0x1b3a71cc0810d9d 0x884339867708da 0x1f6c4b74e3b9bc6)))) (q (q (q (w 0x38f651389a91386 0xeb40bd817f0a19 0x10bc1d64e3f8e0a 0x28ea217c7051c7e) (w 0x19da71fca210b8e 0x176425e4e418442 0x391618082aa9c87 0x391e52386a3149d)) (q (w 0x391c350869f1489 0x391e2c98b588d3f 0x1bb2724c00f027d 0x16745ac46ed850a) (w 0x258428f895c9c97 0x393e0bc8dd89c9b 0x1f2728cdd9055d 0x393c2ba4e539982))) (q (q (w 0x394c0334e558ada 0x7ba729c12f0272 0x7140da82ad057a 0x8961128672857b) (w 0x395e4e383811359 0x39662ee85d90021 0x27b272dc4b517b9 0x397e4f48e5d8c7e)) (q (w 0xaa2730c63f137d 0x19045254e63838e 0x49418481a29ccb 0x7040da4e678afa) (w 0x26a45c0896e9cd3 0x19043c14b81942e 0x1e0c0088d8c9cd7 0x1c8c4e94e6d801e)))))))) (q (q (q (q (q (q (q (w 0x39c639189d69cdf 0x255a739ce6f0d42 0x19da73ac2cd05c6 0x28e273bc67104d2) (w 0x194c4df4e798b12 0xc5c4724e7b9382 0x27e04f803a9cfb 0x39fe0ea80d90a05)) (q (w 0x3a064f68375137d 0x2f7472d85eb0ea1 0xf741848c069d07 0x1fc1154e8587b2) (w 0xfea743c0610266 0xc4c08f43fb82c2 0x3a2e38e89cc9d13 0x389c504852312bd))) (q (q (w 0x285428b896c9c4f 0x254a746ce27144a 0x2edc4b34e8f8c96 0x17642b64e91943e) (w 0x31642b64e9388da 0x3a5e17782a89d2b 0x3a665c787231119 0x3a6e4d582df13e5)) (q (w 0x3a764e885c71399 0x92a015c46d0055 0x11b40164e9f84fa 0x3a8606284f2805b) (w 0x272a6d6cdad14bd 0x3a8e4ed89d10b12 0x2dda66cccd913b9 0x148c4fb4ea58a96)))) (q (q (q (w 0x33269ece4d1a7a 0x393615782a9060e 0x39e65078e791495 0x32944fb8dfd1411) (w 0x27a41ba89ba994b 0x27cc10a89c49bfb 0x27745268a5b131e 0x39dc0168bc8842b)) (q (w 0x3a9e0428dd89793 0x3aa672a881517ba 0x1b3a10ac21514c1 0x42755c6711cee) (w 0x17742b74ded9bda 0x1624508456f8276 0xabc08c82a89d5b 0x3ac6114832c9d5f))) (q (q (w 0x3ace4f483811375 0x6d25dfcbbf137d 0x79c0084eb5843a 0xe044f541e79bda) (w 0x4d40334ded937a 0x15b42b884851d6f 0x1aec3b186ec9d73 0x3aee0ec82708ddb)) (q (w 0x17b409e847d1c29 0x15d418f86769d7b 0x3b061408eba9d7f 0x1f4c0168e770025) (w 0xb4c16b89789d87 0x190c5244a7594ea 0xe044f74ec59406 0x86474f4ec79382))))) (q (q (q (q (w 0x10146174e9f8692 0x128c7284c2f8e76 0x27fc32e89869ca3 0xc9412e83d88cbb) (w 0x3b2e31f8bbe9d93 0x3b261a383011d91 0x288c4df879712d5 0x3ab451d4ecd9426)) (q (w 0x17642ee80129d5b 0x3b4610e832c9d9f 0x227a567c355159d 0xd2c194489f8ed6) (w 0x3b5611d86769da7 0x3b5e145834b0495 0x3b6601f803b0a19 0x19a76dcafd1c99))) (q (q (w 0x1347444d3b9a76 0x317662e8cd8809b 0x15da744c7191489 0xdc276ec0130276) (w 0x99c1164edf848a 0x2502770c3270656 0x11a4009494180ca 0x3b8e1228bce88d3)) (q (w 0x1582772cd59179d 0x3b9e27784f7018e 0x3ba623686af0ce1 0x307a716c5951c59) (w 0x1ac46c04c1f9bc6 0x1e7428f88569dd7 0x3bb60088013001e 0x3ad25e1c00f1785)))) (q (q (q (w 0x13ba777c3491826 0x16f22f9c4f70be6 0x2f3c7168165090e 0x212c6ac83270aee) (w 0x118c0334ef1827a 0x3bce2b8856d026a 0x3aaa77acbcf09ed 0x11bc1f986710972)) (q (w 0x9c409d80109def 0x1c7c71f4ef9865a 0xe740084bad975a 0xd543c94e3f873e) (w 0x281420a8a269df7 0x3bf609a8370882b 0x297a77fcbcf0ae1 0xd246704ec79d8e))) (q (q (w 0x3bd60648ef499c3 0x26664cc82cd1365 0x265e4cb82cd1361 0x23d2780c1590aed) (w 0x3c0e2878a6314f2 0x29e2071c0e30075 0x17742b84a798a9e 0x3c1e06084f69e0b)) (q (w 0x254e17382e912a5 0xfa784c46300fd 0x164c4764f0b8846 0x5b40a9819e91db) (w 0x3c3e3b6873c9e1b 0x32e204cc2390131 0x8840334f118f26 0x353e3918d4e9e27)))))) (q (q (q (q (q (w 0xc9c19281351e25 0x3c5e40b84c89e2b 0x368278cc2550e75 0x125a6d0cf151856) (w 0x3c5da4f1b89aa 0x23c04883ba9e3b 0x101c2cd84969e3f 0x3c86343846709aa)) (q (w 0x32e2791cafd1e29 0xe745e14f25979e 0xe3c5e14f27873e 0x13240c24f29871a) (w 0x1543d3881b1506 0x225c6a5886e830b 0x4ec6ac8efe9037 0x95439c4d4b9786))) (q (q (w 0x8840e3824a9e57 0x19a796c34f0512 0x4d42bb4b6d96da 0x2bf40b182b09e5f) (w 0x119c33b42b180ce 0x2c3c0074f3196da 0x16244414b0f9de2 0x58c0334f339192)) (q (w 0x2c2279bc4671e6b 0x11bc4694f3988ce 0xc240ce83e09e77 0x70410f824a9e7b) (w 0x4435882249e7f 0xd3c7314f419dd2 0x3cb63448f2c9e87 0x264a7a2c34b1e29)))) (q (q (q (w 0x2f3c1f54f478e46 0x21bc344880308de 0xf721f5c8971036 0x31fa40dc34b071a) (w 0x353263fc8030d62 0xd7c39e4d4d8026 0x205427b435f8d22 0x1cd43db8bd702ae)) (q (w 0x3d262ce87f1012e 0xc9a7a5c2190649 0x3ca41934f4d84ce 0x32ee0bf8cba9e53) (w 0x2234434822717d1 0x6c47984f419e82 0x1a1c79c4f4f8392 0x3d462a78b769e73))) (q (q (w 0x1cf41f081970f6d 0x2f5c39a4f538ede 0x3d5631f8a2297af 0x3d5e2ca84d30c3d) (w 0x3d664ac871d12dd 0xada7adc2290369 0x236c1044f5d859a 0x15441b858e8413)) (q (w 0x163e0ec8d5480ab 0x19a41bc8d31e49 0x2e145484d55838e 0x117c2318432970b) (w 0x3d863b88ba69ebf 0x218609a886116d9 0x2eec33b84b50d9d 0x9ee346888704f6))))) (q (q (q (q (w 0x3d8e4f482df1341 0x13ba7b2c5c71751 0x4f40404f678a9e 0x9940d981f09ed3) (w 0x1cbc14383d89ed7 0x8845f44f6d8f26 0x137c25786709edf 0x18cc39c4f719222)) (q (w 0x3dce34185a30c67 0x21a2055c0ab0045 0x3dd61108f6f1542 0xea045c0c50115) (w 0x3c46440e581ca 0x3dde1d18deb0026 0x1d42745ce8b144d 0x38027bcc39b0bda))) (q (q (w 0x18477a4f7b8186 0x2eec11d8b9c9deb 0x3b0a7bec0610d5a 0x1e4c5cd4ec388de) (w 0x376427b4f7d9efa 0x196c5da4f7f8ae2 0x225c03f4bb5801e 0x66c3124f818742)) (q (w 0x3e160c680fc9f07 0x27ac51d8969137a 0x39240098b9e9f0f 0x3e1e7c38a20973f) (w 0x270c5138f8512dd 0x294a7c4c9f11482 0x15a47724ead9d5a 0x285c28a8a269dcb)))) (q (q (q (w 0x3e362bc85749f17 0x3df27c7c8031dd1 0x11b441b4f7d8d0a 0x3e3c7808a8e906f) (w 0x3b9475e4f0188da 0x2f0435d83a107d6 0x13dc0bb8dd887d7 0x121c2bb4ebd8ae2)) (q (w 0x3e4e22f80669f23 0x39260b681531c91 0x3e561d18ef100f9 0x3e5e35d83990ea1) (w 0x285c5138d671351 0x3e6e14383d69f33 0x388255dc4671575 0x5ec0934e2185fa))) (q (q (w 0x8ec1b6412782e2 0x11b4478436d8e22 0x3e7e23688d29f3b 0x2a5c2bb84870ae1) (w 0x2dc42b640a38146 0x1b0c6254a979c5a 0x3e860e38e969897 0x3e8e2cb87570751)) (q (w 0x3e964f582d31379 0x68a7d3c65313d9 0x6344b44fa982a6 0x12d42394fab9476) (w 0x3ebe39389869f5b 0x2aa7d8cabb11e1 0x2ecc2bb40ab8166 0xb244d34bb38ada))))))) (q (q (q (q (q (q (w 0x3a8c2e386068593 0x27344e589c913a2 0x3ed60d7803c9f67 0xaba7dbc649140d) (w 0x281a7dcc23f0482 0x37fa7ddca1907fa 0x15242774dff8022 0x25c27dfc5931f7b)) (q (w 0x208e50c8a291046 0x25ba7e0c4950d35 0x221c02d4f999f32 0x281a02dc8db0436) (w 0x190c4e44fc38c86 0x31a663487389f8b 0x1d9c6be879318f5 0x3f2632289829f8f))) (q (q (w 0x263a7e5c64512ed 0x3eb42bb4fcd8cae 0x37445094fad802e 0x3f3e21984509ba3) (w 0x1bc27e8cde714c1 0x200c2de8fd3891a 0x5940af83e09fab 0x3f4e24a8fd29faf)) (q (w 0x3f5e7e98fd70b79 0x3f427ecc7231431 0x1c5c4ed4fd19882 0x292a7eec9dd1fb7) (w 0xaaa7efc9d30e3a 0x55406646bd8d7a 0x1c8c6b14fe18142 0x3f8e7378a4c9ac7)))) (q (q (q (w 0xf7a7f2c6f31fa1 0x9b413586ef0c36 0x84410981af03e2 0x91c612461b851a) (w 0x6bc5e681cb07c2 0x309614682110426 0x1b427f3c6431361 0x3fa637886ef0d12)) (q (w 0x67c042808315ca 0x189c30f815f1c5a 0x391a572c77309b2 0xfb622b845507da) (w 0x136459e861f0236 0x12c42194b3d8ee6 0x3fae1b5844d07e2 0x2e325abcb571445))) (q (q (w 0x187422b4b8d85a2 0x35fc2a980471822 0x3fb62b6857106d6 0x327a1f6c61707d9) (w 0x262264fc7770aae 0x2cf45724fef8c8a 0x2cf63b985530e2a 0x19da7f8c7f91719)) (q (w 0x32da7f9ce770822 0x2fdc1de8a8304ea 0x1f8c59288450ff6 0xde41bb87e10fd2) (w 0xb7466d8b6519aa 0xcc4288818d0162 0x1fa6187871484eb 0x1fa258fc557163d))))) (q (q (q (q (w 0x15645714cb78aae 0x2c4165887295c7 0x15624080548163 0x1206500864b12f5) (w 0x120432886491311 0x26b42e38d688903 0x27344e389dd12b2 0x37e2325c9cb13a2)) (q (w 0x30fc26d46518de6 0x3f2451c48738de2 0x1cdc120887292f7 0x16842d187930f6e) (w 0x1c54225821299b7 0x208e39188229ad3 0x208c7fac7231355 0x33743788d69058a))) (q (q (w 0xcbc2bc87a10c96 0x336c37b8241048a 0x1cdc3c98fc70b2e 0x192e3b380970d0a) (w 0x6d42b580a50071 0x114c08681150cee 0x30642ac81ef0e2a 0x1ac41228e4b0c96)) (q (w 0x90461f84330dd2 0x2a842cb8cdb0dee 0x1cdc04b87930476 0x194437c86850ece) (w 0x192e3798fe5021b 0xdee4f6837b1ba1 0x1a5a411c4b108a9 0x3a444dd4cdb8912)))) (q (q (q (w 0x25ac6e08ca29ad3 0x3faa651cda51446 0x37462ac856d1222 0x19da748cfb714b5) (w 0x3dc402d845706d6 0x1cc4397827b1e7e 0x37442d085a30f26 0x1be40238c190f8a)) (q (w 0xcca02dc30f0ab2 0x275a13dc6f30c96 0x3ede31f837b86f6 0x287c4d0827512cd) (w 0x24ec5078a3913d2 0x3edc4e988af11ee 0x19443e2864b06f6 0x377213ac27b1fca))) (q (q (w 0x1944325827500b6 0x2ea213ac6f31fca 0x26b435085c71532 0x27444e689c712b2) (w 0x39c437c872313a6 0x9ec3e2864b1b4a 0x38e21bdcfe50ca2 0x714550867300fe)) (q (w 0xaac15480b90472 0x37443c987310e5e 0x9d45c2837b060e 0x194432586f31fca) (w 0x9ec31f8e7084eb 0x9d473889190c96 0xea213ac64b04f6 0xdee3b4827b8b2e)))))) (q (q (q (q (q (w 0x3f941bd86f704e9 0xdee32089e884eb 0x29421a2c0210689 0x2912325c2750e4e) (w 0x190452648af8c82 0xe0c35387429233 0x1a9e3238a588707 0x180254cc27514d5)) (q (w 0x33526e8c5c9030e 0x17426eec0b30b16 0x1ef21bcc379030e 0x92455245d18612) (w 0x156e1f7855a8f7b 0x34fa54fc16d153d 0x1cfc6f3474f8e9e 0x141e25b8506954b))) (q (q (w 0x29da69ec7091a79 0x16742774a77852e 0x379e2ed8fa29a7f 0xd7a71cc7631f2d) (w 0xc6462e435f8ede 0x3628c800c98bb 0x3a1a28cce151095 0x1b147c04e15826a)) (q (w 0x144e2898b689d0f 0x22a63fc06118fd 0xb7c1fb408b8b3e 0x2e9628e8ba487ef) (w 0x17a4a6c57b1299 0x13b4754405f8a52 0x3b5e0328ed69d53 0x3c02764c38d1d91)))) (q (q (q (w 0x144412b4f018bd6 0x22b62c588ac84af 0x2aba5e5c0651795 0x19b455a4aaf8eea) (w 0x1cce3998cde956b 0x151266fc0831ad9 0x4c73645458a36 0x39b63de8f6c9adb)) (q (w 0x37721f6c61507d9 0x14946af46158a22 0x2f7e5ef81448a4b 0x2c3a6afc54f1ccd) (w 0x21840334b0f827a 0x30963bc8c2490c3 0x6120dfc2cb037d 0xb742614185992e))) (q (q (w 0x36c06c8a868987 0x204463d4a87856e 0x2ef264bc76d1afa 0x1ccc60d4bbd86b6) (w 0x337e0bf8cde8e67 0x32525efc01517bd 0x11c6af4c958a22 0xde628d83789abf)) (q (w 0x192a0dfc511037d 0x9d44ec8e0f1efa 0x1c7413a8a5d1532 0x139a325c27513b2) (w 0x162c2734a998166 0x135458a4ddd8166 0x276438e8a5c962b 0x272460c8fca9ccf))))) (q (q (q (q (w 0x31544ac875b0c0e 0x3a8c7ee89d10b7e 0x1c744e689cb138e 0x1c746ed475b8e56) (w 0x2c94289475b8eb6 0x43467145138fc2 0x3db6325875b0de6 0x3db44ed86f30219)) (q (w 0x2322086c64b0eb6 0x33a4412475b8022 0x4442b4ce98f2e 0x304242bc00f0026) (w 0x12b42fb817d02e6 0x358a7b6c559008e 0x376c0868d638de6 0x4c3ad410d821a))) (q (q (w 0x2edc4e2475b801e 0x1c746714f8192e2 0x3e5e6b3897099c7 0x3e8e3d086f319c5) (w 0x3ede18685590931 0x3f2e41286f91359 0x3f2c4ac8fb71f65 0x274475186f313ba)) (q (w 0x16fc7d189cd1396 0x1f146fc4ea38f42 0x3a8c6ed86f319c6 0x2932086c64b021a) (w 0x3a8e4e986f30e46 0x2fbc374410d821a 0x5fc6074bef8dde 0xc2c1468c470bee)))) (q (q (q (w 0xa0c3744c0f8eea 0x27cc5b289709f47 0x3ece054871496cb 0x2dd27e5c7231451) (w 0x2d6a612c30b184a 0x13645ba8fdd8092 0x176c6714fe58aa6 0x3fde325810d1fd7)) (q (w 0x37e27fcc5530159 0x1da42cb87350d0a 0x1c5437c83109ff7 0x154c3918fb28623) (w 0x144c5b24ffd8ed2 0x155c7e58723140e 0x3f647fe84dd0c52 0x2fd41b3815d1ff6))) (q (q (w 0x1ce4124832f052e 0x13763b485970e6a 0x154c31483cb0e29 0x1e8c24789310797) (w 0x1cd439c84dd0f42 0x16fc7fb85970ed2 0x192c08685db0bb2 0x1da47fc8dda89bb)) (q (w 0x9241b3815d1f8a 0x165c3b487350e72 0x144e4ee8297154a 0x190c24783cb1391) (w 0x165c44f8f610f46 0x27742898777154a 0x192c08685db09ba 0x192c08685db1fc6))))))))) (q (q (q (q (q (q (q (q (w 0xf2e1858714821b 0x29ac3938f7d14a1 0x2764707871d14ba 0x74c28144dd821a) (w 0x1f2426284fd03a7 0x3fd2281ca9b164a 0x144e3798ce31f8e 0x192e5db86651719)) (q (w 0x358a332c72314b5 0x3102289c4dd0a26 0x376c7e389db0de6 0x3a8c26e85131326) (w 0xb5406b89048a27 0x263c4b88f81039e 0x144c71941cf938a 0x1e4c6348b9a85ab))) (q (q (w 0x3f2482c7551afa 0x6341688b8d0fd6 0x29744828a6a8fd7 0x144c26e89a705aa) (w 0x83c12f81f085ab 0xb54707425f8426 0x3fd216ac51313b2 0x9d226ec2750bb6)) (q (w 0x2a446fc45139fd6 0x176c28985970ed2 0x2d6a26ec4dd04ea 0x154c26c87151572) (w 0x376c7e285138ee6 0x264c13a85d913a6 0x8a403e427589ba 0x1c5c40f44dd88de)))) (q (q (q (w 0x11b47978f8e9573 0x2ae055829896cb 0x242c41087e50856 0x290c2c48cd5129e) (w 0x356a215ca191b6e 0x281c300818315c6 0xa625cdc0a70c0e 0x13143f687e30042)) (q (w 0x17143d881d506fa 0xcf45cd86810f4a 0x210c4388dd10e5a 0xb1c66a86150856) (w 0x253c48588c31452 0x25c419d85891b6e 0x335c50c8a4307d2 0x8638b8a4d13e6))) (q (q (w 0x7540e943e98de6 0x33b43e484c509fa 0x74e410879b1056 0x2a6c2818003150d) (w 0x205c264814d103a 0xe0c3a186a50f62 0x210c43e85ff1ba2 0xe04288860703a6)) (q (w 0x39fc27e4003858e 0x20ac3e484c5056e 0x32e20a6c2c70f36 0x1d0c34e889b00c2) (w 0x22ac0d4814d10fa 0xc2bc884b0296 0x241c45f86d30702 0x373465485111296))))) (q (q (q (q (w 0x292c50b89f11b86 0xfa45138a611482 0x536379870905aa 0x74e4d487171355) (w 0x2920a6c6f3029a 0x224c5d88d591112 0x3ac42bc87d308de 0x252c4e18dcd0006)) (q (w 0x285c4f888bf120e 0x289c5308a411496 0x1be42df86d30042 0x17dc0bc817d02fe) (w 0x1c2416a86f3029a 0x270a010c6f303a6 0x289c36986f90006 0x22fc4f88a4114c2))) (q (q (w 0xe6e1894b120e 0x15e42ba81351f1d 0x285c6e6846d0006 0xb541f48a611496) (w 0x74c01086f30e12 0x1edc39b40038de6 0x2a4c2d085a31886 0xb5400187670043)) (q (w 0x25047e040038e12 0x74e0018c3c829b 0xfa6527863f1489 0x3dda215c7170665) (w 0x11bc33c46158742 0x1a0636282271d0e 0x1d9240bc46f1db9 0x3e52438c3a10746)))) (q (q (q (w 0x2e6e04185ed102e 0x11f25fac13b1d62 0x2fd223ec681027a 0x10ac41d46818746) (w 0x32a600186f318d3 0x335e39a8efb0e6d 0x2a1e1c082c7150d 0x13f420d84191a36)) (q (w 0x250c45b879b1056 0x1be45df44198a22 0x16e7b6805a99c7 0x30ec68783370309) (w 0x1a9402d896b031a 0x32a421a8ce30e86 0xe0c47f88b7147a 0x1bcc6e08a4714b6))) (q (q (w 0x1c7c52789310006 0x10643fe884310fa 0x22b42888a4714b6 0x1bcc0e98a3d1b82) (w 0xc5238fef0006 0x17c69884fe830b 0x18fc0c2405f8a22 0x17c06b8c9c8833)) (q (w 0x1c7c522805b12ce 0x28e452685c713fa 0x61c301405b8caa 0x106402d86c880bf) (w 0xc3798ca9030a 0x397c0018b5703a6 0xe00189290006 0x2ea2022c0450205)))))) (q (q (q (q (q (w 0x8b202dca611b86 0x15ac19441859ab2 0x19c09a8ee0830f 0x1a2c43041d395fa) (w 0x71c20cc7931636 0x91c71d8c2a916f 0xaa245bc8b70392 0x2e1445b8ba98e1e)) (q (w 0x38d446348b786a6 0x11bc5e48ef71cee 0x2e1663185f6918f 0x3f04249814b0fa6) (w 0x231e23788c70d36 0xc6c2338f350555 0x4f465c8ef10aee 0x1a6c7e087449953))) (q (q (w 0x2ec42338afc99c7 0x32a401585f71d56 0x35ac09e8ce31e62 0xb5418281c7118e) (w 0x38ec1924d1b8e12 0x72404c8247048a 0x346e38482d51a36 0x338c2bb802b1d55)) (q (w 0x119c4638d6b027a 0x19a698cafd069e 0x1b3c05e8d639576 0x231c042807d16de) (w 0xc9c1108227075a 0xabc1838fe10656 0x22dc68d8d310552 0x1c2416a80030df2)))) (q (q (q (w 0x393471d8f4e918f 0x371c19581350d06 0x8a400a83531696 0xc4638c691a37) (w 0x1752463c70905aa 0x3dbc615807f00fa 0x2fa220cc3530832 0x175604c81c9048a)) (q (w 0x119c0528c610aed 0x34c609e8afd0542 0x11f40088deb17e9 0x231e37988c697eb) (w 0x3c8a53eca7d10d1 0x4c1d68f8f00c6 0x27c402d89c29afb 0x27cc0c6897080b7))) (q (q (w 0x354430087171bb7 0x20ac421887d00b6 0x10c47b68da509fa 0x124434e88d7081e) (w 0x16fc5d88afd1576 0x2143e98edd0af2 0x3f1c38482d51afa 0x10c62378003118e)) (q (w 0x383e35882271b1d 0x1be47e3843114f9 0xb5400188c71c1e 0x38405244318e12) (w 0x31845874e358172 0x32a2587c13d014a 0x2c3c1528be91762 0x32a609e80851c6a))))) (q (q (q (q (w 0x146419387bd1dd1 0x146609e83ad001e 0x2c9402d87171f01 0x16e273881d10ee) (w 0x1a742bc85bf1872 0x119c6c88ebf0aee 0x2bfc05381610d0e 0x32a46d28b0f1b8a)) (q (w 0x4f428c80851c6a 0x3f1c1828f2d0862 0xc4638e0f0df2 0x25ea218c70905aa) (w 0x29c6f08b270a22 0x103c7ea870f11ca 0x38ac57e849111ae 0x72414785bf1762))) (q (q (w 0x2142bc89411dba 0x29f42378d7d0fa6 0x231c70786f91f8e 0x10c438482d50006) (w 0x16fc02d8de094fb 0x2e0c2bb869d0af2 0x2bfc03284671b22 0x2c3c05e80a71b4a)) (q (w 0x1464042813d1c6a 0x3f545b7405b9c1e 0x34c47b78327051e 0x2c3c05e805b0e1e) (w 0x14642ea80851c6a 0x383c2188a7d027a 0x3f1c38482d50df2 0x2bf202dc003118e)))) (q (q (q (w 0x4409d832b1e72 0x8a47078d8f0d5e 0x2f4379805a817b 0x1c2416a8003118e) (w 0x15b45c2889280b7 0x2c6c24984890276 0x71c3c981d31dc2 0x1c2416a83531b8a)) (q (w 0x18404c8eda83a7 0x10c6770832b00ca 0x357428cc69f0e85 0x1756273881d10ee) (w 0x17542e38e131b81 0x144438788e5014e 0x2c6c39b857912f6 0x7245a5824706e6))) (q (q (w 0x10c409a8e4d0132 0xd4c02d81d31bc2 0x74e38482d50006 0x30a411c8ba90e6d) (w 0x74c09e8be91dc2 0xb54001835300b6 0x24746dd41d38e12 0x171c28c443189fa)) (q (w 0x16c0e98db48bab 0x11342ac8ab283a7 0x21f4219882b0862 0x377c1d685d5010e) (w 0x2d2c249848f06e6 0x7140d88b6d19b6 0x5458d8c011c9a 0x16c6f085110032))))))) (q (q (q (q (q (q (w 0x371c37c897b0b8e 0xc38482d506a6 0x714726443183a6 0x1a7e00a85a30f26) (w 0xd4c34f84310665 0x74c38482d50006 0x10c67e68a5a83a7 0x74e02d81d31b69)) (q (w 0x74a34fc93113f9 0x1bcc6da41d38de6 0xc0e98fc700b6 0x1e0c3228f1c80b7) (w 0x22dc7e38d1a83a7 0x1c5c51348b79f8e 0x1c2416a88b7118f 0xe02d8a290006))) (q (q (w 0xc45bc71f1441 0x1e72001c05b1452 0xa02dcbf51736 0x11b42ba40038de6) (w 0x1f8c3dc81be91cb 0x6fe02e88291062 0x1bcc00187c518d1 0x171c58885d48f73)) (q (w 0xf841b98183123b 0x18842bc834d07b2 0x328a498c5110ed6 0x21f441580f71d1e) (w 0x171c28885d5123a 0x35a207bc30d0616 0x175407b887d1056 0x24c4186873306e6)))) (q (q (q (w 0x1dac31085790b8e 0xbdc3dc83330a22 0x188444f87930486 0xc38482d50ed6) (w 0x30640d040f7987a 0x39b44fd83e1071e 0x28f44bd86550616 0x331c3c9824301ee)) (q (w 0x1dac44f834d0c42 0x36d4001870905aa 0x6fc4b740f78f72 0x3da0dfc94b1386) (w 0x1c5c52540f78de6 0x21aa186ca4d05ef 0x22fc6e181bf1f6e 0x1c5c7a041bf9352))) (q (q (w 0x15c434483490276 0x3f5c0a58b651972 0x1dd4146830b181e 0x1c5c50345d58f42) (w 0x3edc38b81ce8f73 0x181c2ea85110f72 0x171c6ad41cf8b12 0xc640df85d5039e)) (q (w 0xc3d0870905aa 0x3b5a0dfc0f70df2 0x32e411481c10d12 0x3f5c425814b1106) (w 0x1dd4146830b181e 0xb540df8fc90f42 0x6fe07b80030e12 0xb540df875f12f9))))) (q (q (q (q (w 0x6820dfc0030e12 0xf8433084db0f76 0xd2409d8eeb0de2 0x15c403280610d12) (w 0x303c7eb8b651972 0x1e843ba828d0616 0x1e840df830c839f 0x1e846da800301ee)) (q (w 0x6fe379800301ee 0x3f8419581cf0131 0xd1c1558b211f6e 0x1c5c7ba41cf8602) (w 0x21ac2ea81c90d12 0x2c843d080bd039e 0x314c04c41cf868e 0x21ac32187b88bab))) (q (q (w 0x17541958fe11f6e 0x3b2459087a1039e 0xd1c15580f70eea 0xc180870905aa) (w 0x3dc3d0830d037e 0x2d5c07bc6f30006 0x6fc3d088c6837f 0x1bcc07b8a290006)) (q (w 0x3de0c38e408007 0x10320c3cf7319ad 0x9241b841bf8926 0x146438f8dec839f) (w 0x103616382b6861b 0x15c2261c5290985 0x27f228cc57712a2 0x120452389850cc6)))) (q (q (q (w 0x1c8c72b87428903 0x122c26f45d59ce6 0x8323dcc45508a6 0x1eda435c1cd036e) (w 0x98c14748838b46 0xcaa131c6f10dce 0x231e09a889f9e9a 0xa48ec1df0421)) (q (w 0x1ccc31040038dee 0x7c410847338ed6 0x23ec49f87b29263 0x155c0cf47b39166) (w 0x29fc312861f0ade 0x18841ab8c43091e 0x1da42cb8ba719ae 0x20c042881691f7))) (q (q (w 0x3bc4758807c902f 0x26ea4a8c8170276 0x4ec782497b9cc2 0x29f67658eb292fb) (w 0x52c71687bd1c81 0x38b465c4ab388de 0x2c4631f8a4e961f 0x259c5b6c63f12d5)) (q (w 0x36f438b8df0970b 0x2e9e00188fb1737 0xc5cd8769030d 0x26c43cb895c981f) (w 0x24b4766865513ee 0x1fa4240492d9c1a 0xcbc1a9892d0aae 0x1be400187690e72)))))) (q (q (q (q (q (w 0x303c6da8ba70b7e 0x12042cb8b9a8903 0x9f440d44818006 0x436086827484fb) (w 0x9d600187090902 0x231442385bb10a5 0x207c3ce875b111a 0x3bcc03f44818eca)) (q (w 0x86642582230432 0x155e3128f0d0ae1 0x27144d5879712e1 0x1bba2ddca191452) (w 0x6446b0475b84c2 0x2a7477880ef0302 0x4ec3b98cb70df2 0x1fa67f389ba8f2f))) (q (q (w 0x285c4d480b112dd 0x1fa438b881b944e 0x2a605489aa8fd3 0x184c19787150fd2) (w 0xa241108fe90656 0x1be454e8571152e 0x4ec0428773196e 0xc13a879706e6)) (q (w 0x8f40e7832a8f2f 0x38b414486e9125b 0x2a743b9897d0b32 0x2143cb86d10276) (w 0xc923cbc2750006 0x30fc11e89f7839e 0x155c2cc8e2d0512 0x1e5c1d6848109a2)))) (q (q (q (w 0x1dcc65b86f9153a 0x3fa22abc00304ea 0x15c471686130512 0x188a3cbc0850276) (w 0x71c0e18e2d1de6 0x1e5c1d68ef10ffe 0x2a742ab83050e2a 0x9d43b98cb70df2)) (q (w 0x4d476f45578006 0x1b2c1968325041a 0x188e041808704d2 0x3d2a3cbcacb0ae1) (w 0x1ffe09a8067039e 0x188c7d18c230f2e 0x32dc0258a9d0506 0x9d42ab80030ee6))) (q (q (w 0x38b465c8698952f 0x3e8c611820d048e 0x2a7454b88fd1b12 0x1dcc65b804b0df2) (w 0x155c14180830006 0x38b47794a9784ea 0x7640e38ef100fe 0xc1410882131b12)) (q (w 0x155c0418283152e 0x32dc02586f9153a 0x155e00182750ee6 0x2a5e40f87171119) (w 0x358419682270cfd 0x188c7d18c230ffe 0x188e54e87730506 0xcac19787e90b75))))) (q (q (q (q (w 0x8341238067026a 0x36241338fa31846 0x12c311837311fa 0x17642ee8a970506) (w 0x1be465b85570b7e 0x9d40018a9d0ee6 0x182c13686ee84cf 0x99c18287150422)) (q (w 0x17642ee8a970506 0x1dcc65b804b0aae 0x99e13a8003153a 0x74a2abc6450f05) (w 0x73a0e9c5d90bba 0x99c5a245bb826a 0xc2c30d8b7484cf 0x32dc025460b8ee6))) (q (q (w 0x99c5a28773184a 0x15d230dc2750006 0x38b4312431f863e 0x1764377828b078a) (w 0x6747f043c589a2 0x188e1a38a8b07b6 0x3f84195860b0131 0x188c1c58c9f0096)) (q (w 0x2c841a383010556 0x9d43b982670c36 0xc384810d0006 0x9d62ee895084cf) (w 0xd5c62184d31961 0x154c3b485970e72 0x23ec60c81d28c17 0x39640f841d38ed2)))) (q (q (q (w 0xc3c1f682931fda 0xa4e0018047196e 0xa4c1f6c42b100d 0x1be4133800303a6) (w 0x2acc2ca8f1483a7 0xa4e00185d90296 0x303475885bb1611 0x11b477882931ad6)) (q (w 0x182c13a8d6d0bb2 0xa4e001826703a6 0x133421084691c85 0x27c41c0881a8b77) (w 0x182c1498db48c37 0x74e001826703a6 0x7b400c84330899 0x134c249831f04e2))) (q (q (w 0x310c2d98cdb052a 0x1cd40c38c1906aa 0x154c3b485970e72 0x21c37c800304ce) (w 0x187409441ed83a6 0x11c65b830f16b6 0x7b41f682938aa6 0x21c37c82670006)) (q (w 0x24a20f6c1d30106 0x30f45c28a7d0162 0x307414acb5712f6 0x7b40e982270df2) (w 0x182c1998dcd0666 0x74e001826703da 0xa4a0f6c717100d 0xc3c09383ad010e)))))))) (q (q (q (q (q (q (q (w 0x2e02149c553008e 0x1fb45588f9900aa 0x1f6c28b8339066e 0x270c4d4896f0c36) (w 0x22fc530894b13e2 0x2c202aca27142e 0x27144d589710676 0x2c650c8a2913e6)) (q (w 0xa5472f833b1251 0x158c30580550162 0xdcc13380030bf6 0x1d1202ac6f903a6) (w 0x1ce439a8c43063a 0xa4c1f687690b2e 0xc0e986f900aa 0x1da441d405584ce))) (q (q (w 0x10ac2a983050e2a 0x15602a82670006 0x2492058c5dd1971 0x1ac4377405580aa) (w 0x74e60c82070902 0x3fe42ca85691595 0x74c149c3110236 0x9d459e85d916b6)) (q (w 0x1be438a8a9d09b2 0x99c2a980550ee6 0x1d6c1d641d38006 0x2cf42ee827591fa) (w 0x1dcc37c84d903a6 0x74e001826700aa 0x1bc4134867f13ed 0x306410384810dde)))) (q (q (q (w 0x17642ee8b5b0526 0x1c5454e84d9167a 0x154c02a87730df2 0x74e0e9800304ce) (w 0x9d42ee81710c4d 0x2c7c2ec8ae4840f 0x1be410381d30a26 0x1543b984d90e2a)) (q (w 0x15600182670aa6 0x16542698e9316b5 0xf2c64f80491e8a 0x99c02a87770aa6) (w 0x16ec6b641d38006 0x19c7778e9f1ad6 0xc9409d813511b6 0x3bc47ab834b0f2e))) (q (q (w 0x1ccc0e986930b66 0xc3bb82670aa6 0x231c03341d380aa 0x134c308834b04fa) (w 0xf2c64f8fdc840f 0x81c134c7770aa6 0x74c2ec85dd1ada 0xc02a877704ce)) (q (w 0x13341e0871483a7 0xe3c1c68d6d0bb2 0x1ddc133855303a6 0xcaa0e9c00300aa) (w 0xaac04c819d1fc2 0xc04764829107c2 0xf2c0e98b21068e 0x1543bb82670aa6))))) (q (q (q (q (w 0x176455741d38006 0x1540e98fb71fca 0x1c24086800304ce 0x90477e40558006) (w 0x43677c8325065a 0x11320e9c6f700a9 0x1dcc65b42078962 0x9f618787ba84cf)) (q (w 0x74a148c6430f05 0x2ca47b241d38de6 0x88407b42938b8e 0x310c3c985a30d06) (w 0x69c0c040f78b42 0x3e442fa429581de 0xc7e10e832a863b 0x212a1e0c0631861))) (q (q (w 0x19ca18ec13d063a 0x28a21e5c2210d12 0x25c21f6ca191f2e 0x28a44d589c50fb6) (w 0x120637a81d28857 0x270a0c2c1850659 0x612289c9f10702 0x123426f45178106)) (q (w 0x16ee3598bd289bf 0x34fa2fac6c10cf1 0x1fe46a340098012 0xc147a1460b856e) (w 0x1ef41238b228c23 0x18767f889388c37 0x13ca311c0d70c15 0x2ec27a47339caa)))) (q (q (q (w 0x1b2631f86c88e8b 0x13ca3adca81049d 0x1fa60d1815b02be 0x1ffe00780130071) (w 0x206e2f586c3106d 0x20de2f585ed0025 0x13bc0658ee51de1 0x1fa4094483b9a7e)) (q (w 0x1d6e19d875a8fd3 0xa561d1813b0529 0x3c442584eb0149 0x22fe00b813d1f2a) (w 0x386c1a782390655 0x62e0c583b8918f 0x11cc28c80631279 0x31cc40f48fb9766))) (q (q (w 0x24a638c8a5c924b 0x19f6528867d14b9 0x3b923c2c1930f09 0x1d547a449398742) (w 0x25d638e8974927b 0xb6e3f18c6505b5 0x289c4f88b8d1385 0xf5c0fd824a92f7)) (q (w 0x19644cb424b850e 0x29f6659870a93ef 0x1baa540c1390a31 0x18c439c4a97846e) (w 0xcc416f8d7a955f 0x88c6f583249567 0x91c3754ae58022 0x3a22584c2890426)))))) (q (q (q (q (q (w 0x19644fe4b1f8c82 0x1bec594c6411647 0x2cf637d86f31d8a 0x27fa5a2c0111249) (w 0x399474487190c86 0x8dc1208be893ff 0x3eb42bb84a90dd6 0x84a5c0c13d063a)) (q (w 0x280a5cdc289038e 0x1ae46a54ba78c86 0x1d8c71c83910ea2 0x19345004bb38de6) (w 0x2a5c33a4be98c8e 0x303e37f88c4952f 0x1cea60ec6411fbd 0x30962ce868d06aa))) (q (q (w 0x394a618cd250ae1 0x15c4233812f1006 0x3c9261cc14b0ada 0x1a045e14c3d8796) (w 0x26ec7c289e898a7 0x31a651c8be3143e 0x31ce1e683d30251 0xfca651c54f09e1)) (q (w 0x21243164ca9884a 0x331e57e8ae4996f 0x26844f48ab313a5 0x335e2a089f09567) (w 0x3f60c682d101f9 0x356266dc653149d 0x22fa68dc3a30276 0x2cf429c854f002a)))) (q (q (q (w 0x10e610c8438917f 0x30c2692c3a11e95 0xc2461b4c319ece 0x34c66188b3c986f) (w 0x351e25883f10a31 0x270451287eb12d9 0x1fae51f89d913de 0x2d9e73a8b6712a9)) (q (w 0x352e53b8a6f134d 0x82a6adc6c51115 0x11b44a24d69862a 0x153c3a24d6b810a) (w 0x206c340800e8e8b 0x2f163de8bc49037 0x424bdc97b13b5 0x356e2f685eb1ab6))) (q (q (w 0x35b60338c25027d 0x35f612482470bc1 0x399c559c6411565 0xa141cc83fa9b13) (w 0x227c37d8d890ec6 0x13dc2a7862b02aa 0x2cf437984ef0be6 0x292a2f9cac7127a)) (q (w 0x18ae3208a450e32 0x17ca6c4cb8d12d9 0xc4c09145f39272 0x17cc6fa4dbb9abe) (w 0x2d122f9cac7127a 0x2b1c49e85f3106e 0xc4a2f9c5ed0bd6 0x305c091857d008e))))) (q (q (q (q (w 0x32244c54dbd8a9e 0x36ba6e2cb4f1913 0x764403c807169e 0x88c76f810d03ce) (w 0x24f41d08ae5026a 0x2b1c35d85ed0bd6 0x24f46fa88150de6 0x2cf4201807f158e)) (q (w 0x3384399410d8be6 0x1bbc37484450d32 0x4343b182850732 0x2ffc59e8407127a) (w 0x43656386bb0be6 0x7961d281e504e1 0x82a111c3a11da1 0x9c613f81d90382))) (q (q (w 0x28944f78d891381 0x1fb442e8a7d13b2 0x23d418a827105b6 0x371216dc7af1b7a) (w 0xb6c37d83991d82 0x9fc10b81e50446 0x167c5e7856909da 0x179c35d807f021a)) (q (w 0x100c3798ac7127a 0x1e0a086cb3d0be6 0x4345e086410b76 0x17b42f58ac70de6) (w 0x88e3208c68821b 0x32cc43287cd0cb6 0x1bec37f8df314fa 0x10d427080a7052e)))) (q (q (q (w 0x1bcc7818ac7127a 0x2cf453c81a10bce 0x43427b8ef50bda 0xf7c15083dc85b7) (w 0xb6c3b182850732 0x29e40d08ac709ee 0x43477a85ed167a 0x319466b8a4085b7)) (q (w 0x319452e43a59eb2 0xd641ee43a5874a 0x24e41d287630732 0xb6c2bc8bcf04fe) (w 0x1bcc2df8ac7127a 0x17b459e8a790342 0x18f216dc10d1dea 0x19045e045f38d66))) (q (q (w 0x17ac2f687830de6 0x1984008803f0be6 0x17ac56382db106e 0x1bb418b42db8bda) (w 0x19fc15584450386 0x316c25187331ca2 0x1bcc40a8f510dfe 0x3aa45ff8ac7127a)) (q (w 0x101c201807f198e 0x19fe2f585ed167a 0x305c223857d0749 0x223c0f286eb0f5e) (w 0x9fc0e28217178a 0x19fc2bc859f179e 0x1aec03f8cc71d52 0x16fc563893d0de6))))))) (q (q (q (q (q (q (w 0x4342f685eb0bce 0x2cf416d84070806 0x19042f98782821b 0x2f043308011007e) (w 0x1bcc16d8403021a 0x17b42f58ac7167a 0x122437683c0821b 0xe84193847309aa)) (q (w 0x24f459e813d1706 0x37d20f2c017158e 0x79410bcac7127a 0x17ac08685ed001e) (w 0x1bcc3a283a483cb 0x15e42df893d167a 0x43400781e51272 0xb6e56385eb0bda))) (q (q (w 0x1ef41ee874518d9 0xb6c3b183990dd2 0x7942cf8bcf04fe 0x43400786bb167a) (w 0xb6e56385eb0bda 0x15a405286ff18c1 0xb6c78380c114f2 0xb6e08685e7167a)) (q (w 0x8321e0c9751a21 0x24e46fa45f3808e 0x4342f585ed001e 0x7960f28ac7127a) (w 0x9fc5e287470dd1 0x3c35d8f51179e 0x2b1c59e85eb0bda 0x19fe08681e50182)))) (q (q (q (w 0x19c13f8d7d18e9 0x20545c187330266 0x19fc1d246ed880e 0x24e42bc85bf127a) (w 0x1aec5ff81e50dda 0x17ac2f6800f05b6 0x1bcc59e8ac7021a 0x2f143b186e8874b)) (q (w 0x1bb45e783a504fe 0xb6c5ff81e50182 0x17b4086800f0d76 0x43659e8ac70bd6) (w 0x29dc3ad41e59a62 0x269c52e867d13de 0x13d4053862b05b7 0x21d44b643a58a9e))) (q (q (w 0x269c52e867d13de 0x112c1098b4f147e 0xe9447a83151076 0x1ef476f86eb097e) (w 0xe8437f86fd1a4a 0x1bcc59e893d0df6 0x15e40868e390d76 0x7945e7827f0b3e)) (q (w 0x153c6a143a5958e 0x3d64632897a8897 0x399c53e885b1536 0x112c33ec6fd11ea) (w 0x1bfc71c893d1b8a 0x167c09f8d470df6 0x20c08683a5128a 0x1bcc59e8ac703ca))))) (q (q (q (q (w 0x68c2a78dba8cff 0x14646ec867d0ddb 0x1bfc33f80170146 0x38e40f2859f074a) (w 0x43459e80870106 0x28e3798ac7127a 0x113a103c4cf040d 0x11cc01f87ff09aa)) (q (w 0x4ec23482070022 0xe962b685711096 0xb6a227c0131689 0x3cc09142db969e) (w 0xb6c37e8313014e 0x115c22680470852 0x153c0d1844f099e 0x4ec1d18aca85b7))) (q (q (w 0x15e449e82da8cff 0x153c1d286ff0b3e 0x2b1c59e86f30146 0x81c2bb42db821a) (w 0xb6a103c31d027a 0xe942cd82070cfe 0x43459e8ac70a9e 0x63431142db8146)) (q (w 0x12f42b5832a874b 0x1bac22181cf047a 0x110e26782891612 0x12422884291b89) (w 0x188c22180ca8c47 0x2f3c2cf844f099e 0x22fc10340cb862a 0x81e563893d167a)))) (q (q (q (w 0x28c49e867f0195 0x1bfc10382db0b36 0x2cf4563810d03ca 0xa5422740cb8de6) (w 0x1bf410380cb0d72 0xb6c0f2859f0dfe 0x28c0868ac7127a 0xfc08e84528197)) (q (w 0xf6400987ff0342 0xd2468d83dd15ca 0x30c42cf8bcf0516 0xe4410387510d72) (w 0x2b1c06587630dfe 0x37d4051810d167a 0x3d8a051cac7127a 0x2a045cf40cb8c82))) (q (q (w 0xa2c5a08b9e823b 0x3dfc2cf8bcf0b36 0x2b1c3b18b3d1ef2 0x115402388068343) (w 0x31d427941e58a9e 0x2cf419282490482 0x3ae470c821d158e 0x2a6c58f8e3c852b)) (q (w 0xe9216dca7d10b6 0x27bc4b689c114ee 0x28fc4d38a5d144a 0x343414a837305b6) (w 0x133c37e81e511ea 0x15c45ee84b10df6 0x1bcc563893d0ada 0x43437f8b3d0146)))))) (q (q (q (q (w 0x3cc4968b8083cb 0x2b1c49e86fd1afe 0x9c46e242958dfe 0x3712138c31500fe) (w 0x133c25e843d1612 0x15ac37d8271089e 0x2b1c49e8ef11ab2 0x101c33f8bcf0806)) (q (w 0x1bfc3798315167a 0x1bec16d8df284e3 0x1bf447a827106e6 0x13b433f82950dda) (w 0x1bfc0f2859f179e 0x1bcc563893d021a 0x79659e80a3080e 0x15dc18e813b1689))) (q (q (w 0x79472d86bb0d72 0x100c0868ac7127a 0x79610b8b3d0146 0x2d3a10bc0470af9) (w 0x15dc5e7828b1d0a 0xe4467b8e830ada 0x2cf4203834b1766 0x1a62138cac70ec6)) (q (w 0x133c5a086e70516 0xa563b18e5b17ba 0x28c0f282711be9 0x28e0868ac7127a) (w 0xa0c75d8f0915f9 0x2f0a0f2c2190872 0x3d7c22842199cd6 0x79457e804909aa)))) (q (q (w 0x1bcc37d82190872 0x3c1c7a8856d158e 0x15c409d8b3d1a42 0x8665e9821883cb) (w 0x4ec37981e50742 0x1f3411141e58ae2 0xb146f9870b10ca 0x124731822383e6)) (q (w 0x12c4228806715fa 0x794267845f0df6 0x2b1c49e843509c2 0x301c2b682970de6) (w 0x348477a85711ea2 0x29c277850f167a 0x43437f80a309ee 0x796563893d1bea))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1121522766086627540),(3,30830375736082308503060484),(4,9445872513348911431893),(5,905331286368460871),(6,12618036870511374032969),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,4612231002364569886765),(15,1261091464453488645),(16,1153060609002791099),(17,210470662604424519479910858758),(19,11806208974138999431207),(20,11363464596172608692259),(21,1062978719642771663),(22,1062978719441445071),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,12618009845614873600022),(34,7870268199237872552337504540499990),(36,11275534473),(37,13423018121),(38,41210124826677110246065858751696650388),(42,9372067512210203263188),(43,1139541013624791229),(44,6491123774564741343056225133461536),(45,5172638441743448329912429539868758),(46,12617996332616766644249),(47,106389051217824415880847391),(51,13691617436),(58,14942214005766452543494),(59,7859218298442515480729),(60,954862087989067925),(61,1071986469458370723),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,1062978720179380399),(69,986405429872664729),(74,2515206976177037316018260806860804),(75,1153060609002922204),(76,11476992165),(77,12618144956902162472982),(78,10256777031044749778965),(79,106663500767381),(81,9408893443064676917428),(84,1144051206966378622),(85,6247192628587577255094402257387526),(86,77380144799410672119652512),(88,71032693928104960407732383),(90,10182836931263069331474),(94,8892389109849510027427),(101,1035933479492067385),(102,954848893111279762),(103,954862087519248530),(110,10256632915856673923090),(111,10256777031044749778962),(113,873798943896707223),(114,968380583385440407),(119,963870386017198226),(120,963870386419859607),(121,963870386419851410),(123,9335110968720198451387),(126,693275741697957414579277602836),(127,1387139475112747028),(128,217894373905014531829954412552),(130,12618117935304666701846),(134,9408893443064945402069),(135,1139513522209980564),(142,38884422113920804367122569278765891731),(147,7969853728537095381128),(148,534854781291855223646099546248),(164,841895944026637555944877654045),(165,1058467972988494019),(166,9298240007367345021140),(167,106389051217824414873919509),(168,12544330956260780974100),(183,206722749636664),(194,8633932013241286017178),(195,1153060608600137915),(196,1035945575865442501),(197,96717644530288698296041501),(199,193137990638882247014594314246),(207,864779649745649816),(208,42373970158552904395549608834734964910),(209,1008911880453079196),(210,1008911880453079192),(211,1008911880453062808),(213,1540279456911450134),(214,1342104577746755623),(221,1085496718316322982),(222,837761893560393765),(223,130306356609221),(228,94569275629730),(229,98967590576290),(231,9298226471827102138524),(233,136904634491092),(235,10847144907794660253730),(241,837759151493054619),(242,5172603779120301378830558501044416),(243,8523323606392395554974),(244,93696215424967663082061846),(245,8892389096103936671865),(246,138553901514879),(247,1035927981531660455),(248,1035927981531652258),(250,1135030266232520916),(259,5172593871973025137965891168157843),(260,55617229322867031479206024),(266,5152356033651359663286203113078910),(267,64382716246792943017574548),(268,1117023563297439902),(273,12656157509236687130992667357772549461754153984576674823831572),(274,8781713157804248031390),(279,1053946229137195179),(280,96725429056287803458363437),(282,103367622126015829621792793),(293,4787126568747871563520468321624224),(295,14020088505352482988085),(296,11437553318590417379366),(297,1148557009039925468),(298,139101912670389),(299,106390158108042179646234701),(300,1396176911138742319),(301,93695846661227923003342903),(303,69520023849408354581758088),(305,77380144848943669340111016),(307,1121528813467279513),(308,616563661100745935929900343489),(312,5172593872577598755268592297058491),(314,633902075795927727517377937566),(315,9187325324954648723604),(316,11216124826914795126824),(317,1153060607929073883),(318,9187383869000824176793),(327,864788446912544936),(328,1035941175671111753),(329,314470019017590707026997551159),(330,5172638443557390416618939987042497),(334,75263786578667493039292573),(335,11437553330685716389913),(339,9334926305739763105938),(344,66800678647564632935727268),(349,959366237774971033),(350,569507128384858642279975641236),(356,9150395774467387613225),(362,8486488679886760657016),(368,810737553594581141),(374,614082641869839596455638401188),(379,138553901178982),(381,2271818057305997054198241195851780),(390,945858734197319567749109768286),(392,77380439906768059247165592),(399,846779545894019226),(400,8191340768108928786603),(409,139654084739198),(410,11363460092572981239833),(414,1711436584052072493),(415,8154442768665032343698),(416,11806208973589176557600),(417,8892393622246639657129),(418,567611759665971245376400723029940806746118),(421,112163139592379),(431,1139543211641413805),(436,1135012671898730676),(437,14228742341),(438,76171108344352201986490524),(444,299610809168213917073624465439),(445,126456723087424),(449,14093884486097931083823),(451,11363487116369903132708),(457,869295345141883030),(459,6789212563826609037448),(467,1144019871287689398),(468,1153060607727730907),(474,1008927823371681944),(480,138550948724857),(482,633898146676410091568448938175),(485,1085498367852109997),(498,12617996333166656790595),(500,131957100691562),(501,5172628540037113112642078031437944),(502,841876001399765426124029132853),(507,36573585103541738058194973),(509,9445602264932790018197),(516,130305551278274),(517,116561924366530),(518,11437274093764252966934),(520,102266259726501),(522,9298122893429356421191),(524,42208120932365974873882577360414744738),(526,12027736546106405347394),(527,1058450378587496602),(533,767599599042507517036168462398),(534,963883583378350274),(535,5152301557035522822577316953579694),(536,139654084231294),(537,1035945575865442498),(539,8855310942778535387239),(549,7859218307790176329881),(556,12544222869319833788441),(558,139652607492221),(560,15033917536),(564,986399931912011934),(574,1148547112294113455),(575,1139543212715417813),(576,16711901396),(588,1121528812863496376),(592,8892344072204908544136),(593,851282594758877330),(595,1540292101362344015),(598,1004421478052601992),(609,3791545958151199986923238489114099800038572036),(610,11437274093764252966950),(612,12396716465226540220488),(621,1008921229322191048),(622,71032472490597288967921810),(623,1080987070704001230),(641,37726159629942449138181486633992902017572480876548),(643,1004422027338637506),(649,9298023804342151118911),(651,8633932013240480686234),(652,8634076146023695663258),(658,279805582297442758076450644041),(664,1117015866313211993),(669,569483248557709473859642834972),(670,990910129817165977),(671,176479737151544),(672,4464548966684787482649),(674,36573585103541738058252313),(683,1035941175671111721),(685,119860593516741),(695,8302025745497400500383),(697,76473229060259465408258235),(702,64382716206256697879199880),(704,12544195846072802320452),(711,58337459986447837324140680),(722,123709890928812),(729,1144046262788374758),(731,112161730027669),(733,9408924972109486473374),(744,7416460409127688241305),(746,945858734049574475075058393182),(751,8302039254095380144290),(752,959370086870974611),(753,16644964520),(759,1144037465621479638),(761,7416383844085530919065),(762,1058472919582498986),(771,3800452668132514504777),(772,1157548814259364036),(773,309504657153562303408113975318),(776,1121499123700572329),(778,9408794353975390855252),(781,8744752103567186632877),(782,37782510923156367031590937),(784,1153060607593291963),(789,138554170458233),(792,9445872493556225515707),(793,9445872506752915439803),(805,28413003779749664155688985),(808,16712024250),(814,128656283598954),(816,113261375971486),(818,139654083772475),(830,5172638445673010691010485269479576),(832,77078319217912082282799263),(833,139104127639708),(841,138554573168874),(842,1071985916682657962),(847,131956832010312),(851,1135039055815188583),(862,102765631471777038054654037),(867,1071985917487964323),(868,15436415089),(869,131405465313438),(904,1071985916615409820),(921,8117553799512148492474),(934,113262516822174),(935,131406606360702),(942,959351393294139539),(943,954869236425367636),(946,927847088032825408),(961,1035941175671111782),(962,58337681405927365620785305),(963,14499438098204019703812),(964,102266125508775),(965,14647012050793696116740),(966,14794631044877875544068),(967,15089787958356128956422),(968,1139534415213011092),(969,139103053766828),(970,3481957),(971,8191340769208373305498),(972,3547457),(973,3449143),(974,963883581633183830),(975,11275329595),(976,139104395944129),(977,139101912703165),(978,14315015698961427202052),(979,14499483139698522718212),(980,14610163604140780027908),(981,959370087072440473),(982,14942204997467551956996),(984,14351918195407746891782),(985,579387977797812130688010534940),(986,139104395894977),(987,139104396091548),(988,72543814291113555061686408),(989,7416419876731041923225),(990,15906611389),(992,3186967),(994,1139547610694770881),(995,1067481769648562348),(996,11437373174605322559519),(998,3514649),(999,3416411),(1001,120960977551519),(1004,3186987),(1005,11437373172956055117849),(1006,1724175665335251888982071854546948),(1009,3416373),(1010,3449141),(1012,37222765412354752400533893656572272776),(1013,41210611658979982150685777033261940756),(1015,106389641527148872808980553),(1016,1153060609002741948),(1017,3547447),(1018,7969948313477736579208),(1019,106663500726277),(1020,2629943),(1023,927837191622869129),(1024,569517707961695456360910045320),(1025,132507057873052),(1026,106663500726289),(1027,1135043461244567720),(1028,3187015),(1029,12064512921968861904900),(1030,981891382267494490),(1031,136904230830134),(1032,139103322218668),(1033,3187019),(1034,1053963273782206618),(1035,8670969634170376511647),(1037,631425591033135781908982382739),(1039,1135020367473262716),(1040,3449173),(1041,7969930302378097582216),(1042,240188780772717486579110027289),(1043,1544801198547673143),(1045,3449175),(1047,873800593164091450),(1049,873790697559441448),(1051,1148540515224412334),(1052,14124447072712326717601454937149063172),(1054,1677910021),(1055,2892087),(1058,3514721),(1059,927837191354384408),(1060,3416421),(1061,999920078253678739),(1062,3481959),(1063,3416427),(1065,927840490963058740),(1067,927851486079336520),(1068,1053948976305422442),(1071,106389641527148872808964169),(1072,586854611130726402679532593324),(1073,139103053717676),(1076,1144020968852832382),(1077,792726452276879397),(1078,3416445),(1079,1116999371088609400),(1080,9408767324681045237824),(1081,77380144848952466238668976),(1083,3383679),(1084,93997229354213564211183624),(1089,1139543212782493915),(1090,1153060609002537121),(1091,131954281685163),(1092,9298023808193998979221),(1093,8781708647608557986005),(1094,1144027566728003710),(1096,1085498367852232860),(1097,76775054691294352141205650),(1099,1071985916682657955),(1100,819721658540924933),(1101,8892402629444485013660),(1102,4543794602070552273357612181078166),(1103,103366643802266),(1104,1153060608599883932),(1105,113261375897751),(1106,72844901930781155104465056),(1107,106389051217824416216391709),(1109,1135013769598091388),(1110,29319919505400516070252573),(1111,128658296479850),(1112,8043739782374401204373),(1114,873798394140835894),(1115,128657222787158),(1116,72846082657525255842046112),(1118,9335137998563561709737),(1120,29319919527918514207105049),(1122,927841590474686518),(1123,7527113854721228750996),(1124,954869784503271508),(1125,864795043109781656),(1127,31132238202054700417024041),(1129,130857655943341),(1131,1058466322244468931),(1133,12080996517),(1134,96718234826097957422948393),(1136,581899828622128851009372848280),(1138,1058466873409659034),(1140,959367887847751827),(1142,77380144799411771832705225),(1144,9298240007917838893258),(1146,1117015867252736089),(1148,76171182144862936817508547),(1149,70730351788226114873671831),(1150,9372022455321329320094),(1152,67707741978670179422249049),(1154,1148557009375420597),(1156,1071986469458288813),(1158,14631256189),(1160,131956429430987),(1162,9298167940976408666268),(1164,139653412798585),(1166,6789226074625692475528),(1168,131954818023527),(1170,623992509561211466720308609170),(1172,138555109081195),(1176,569508035374384771429181964424),(1178,981897980142665818),(1182,1148557009375420629),(1184,1135030266232471725),(1188,131956831895610),(1190,12986944727088997507152),(1192,76170997605355808047456415),(1193,756688308402659385),(1209,819754099503210553),(1210,102265856696441),(1214,1013430877135790239),(1215,117659019452502),(1227,7379517383580169338937),(1228,7822239241349198676025),(1275,900819993112813625),(1279,1135035764394492025),(1329,1117015867253227609),(1330,16108011641),(1331,136355548954727),(1332,136355549855864),(1333,16644964582),(1334,864790092622274615),(1335,864791196093849657),(1336,1008923977697927257),(1337,6715371514092491055158),(1338,864791195288543289),(1340,959377234703327385),(1341,131956428709984),(1342,13872816334623797616728),(1343,140754468577483),(1345,14462598659850004201478),(1346,1582191371073917402547305542893572),(1347,421971238565700394553513316454088336080900),(1348,986402131136774339),(1349,869299194237984922),(1350,1148538865957069002),(1351,1148547112361484495),(1352,1153060608600146101),(1353,1153060609002799291),(1354,11363577186163292930073),(1355,72846562344939212158615725),(1356,12544200349672429494301),(1357,3383607),(1358,139104395993275),(1359,119857573224594),(1360,1062978719374139562),(1361,14351864145614343290884),(1362,16912957567),(1363,2810197),(1364,169328549208069),(1365,1148557008972775612),(1366,93698023647239650167676965),(1367,9445872497405590020283),(1368,3416405),(1369,569518916850549517551039578233),(1370,71637525768281353465749659),(1371,106389051217826615440973849),(1372,1135020367473262719),(1373,1071985918763294925),(1374,12654903335411828588576),(1375,131956832206944),(1376,8523224523902394065032),(1377,1589822351414583366),(1378,17114792176),(1379,2089200),(1380,11437373172956122243097),(1382,8117553784117240520858),(1383,9334908288042316177562),(1384,4464508415594027458580),(1385,4464526445387645911060),(1386,13135221312145821564964),(1387,131953475772468),(1388,8892199939422498898056),(1389,9187564022331767832712),(1390,1058467972921188506),(1391,123159329726664),(1392,4464508415594027458596),(1393,9187383865151929393300),(1395,4464508416693539102758),(1396,2548021),(1397,186922882998277),(1398,1067465274222354596),(1399,990910679573176515),(1400,1058466323385409690),(1401,9445881516151260635312),(1402,1139515171880214682),(1403,77380144655278989221634208),(1404,118761551593629),(1405,9371950397727291392174),(1406,112162871140533),(1407,918837140670292132),(1408,3449209),(1409,990910679573176521),(1410,1013428677710029001),(1411,3088665),(1412,72846562218810382696652936),(1413,1445688469493293076),(1414,954870333856481429),(1415,8670983146620136677548),(1416,131957099675751),(1417,1531290399934160969),(1418,9445872508949925273776),(1419,851281496790900884),(1420,986392784549527699),(1421,1139540462862295221),(1422,2892117),(1424,1121502422638174372),(1425,126457259958374),(1426,3383639),(1427,28413151358217949832331284),(1428,15436677241),(1429,77380144848958515364765897),(1430,1697908742471475270),(1431,1139540462795333820),(1432,1697907642959831108),(1433,6789190041979644567688),(1434,1693419986250899511),(1435,13872496532316647596085),(1436,76473450290568017609162921),(1437,1139516820946329748),(1438,2089160),(1439,68010047216050380687458440),(1440,9445881516149314232496),(1441,1153054009651191984),(1443,16107765928),(1444,9372067505057135509588),(1445,1139515171880214698),(1446,1153060607593291933),(1447,15436415097),(1448,9445818464107209695401),(1449,126455917781044),(1450,614085967338297850455674658953),(1451,131956832125014),(1452,121510263562434),(1453,69521204585165703364550792),(1454,8523224525002375504008),(1455,8523265057399021838472),(1456,8523188488507969790088),(1457,60755311630180695435149465),(1458,8892389111500925165755),(1459,819754098429468729),(1460,12618036868861905264713),(1461,7342349128574266171448),(1462,131951596724248),(1463,120960977461407),(1464,8670983144969795371167),(1465,119860459299015),(1466,1121528812863496361),(1467,990910679572979865),(1468,11363739320698083385380),(1469,9187451432341821792308),(1470,569507430690105025281710637192),(1471,106389051217824415880847385),(1473,990912328102273171),(1474,131956831617048),(1475,140754468823221),(1476,139654083879024),(1477,11437274092115052650518),(1478,11437373174605591011353),(1479,927843789497942074),(1480,77378373745326066475860128),(1481,139654890127472),(1482,240188780772721991278920130585),(1483,16913219711),(1484,36573252940546272940818452),(1485,8892159405376853581960),(1486,1148557009375559868),(1487,4746633558828223189341617905713308),(1488,131956026105968),(1489,17047716058),(1490,4685909891719199383577),(1491,136352864600167),(1492,1157562006049824932),(1493,986405430141468826),(1494,1022609203096682760757489131647),(1495,954871434978828435),(1496,122608164495519),(1498,927837192025522297),(1499,12617996333166656675865),(1500,3088727),(1501,1139541563380416668),(1502,106115020071065),(1503,9372026958920352137279),(1504,9408956492909703970936),(1505,1117005968963780728),(1506,1067474619869798548),(1507,2892119),(1508,628946084214071732561180844234),(1509,1153060604975882388),(1510,103915929772194),(1511,121510733455532),(1512,14462751801482010001480),(1513,1071983718733037726),(1514,1085494517682479270),(1515,9445872508950931808405),(1516,11363757335096391540756),(1517,9445872513348911407290),(1518,128656686538949),(1519,9335034398176925941915),(1520,17113743446),(1521,569500778867573644611941629976),(1522,7084401006900703273116),(1523,1531277205794627657),(1524,131954818097255),(1525,9445881516149381128361),(1526,11437274092115052650534),(1527,77380144857959665627627696),(1528,1148557008301629628),(1529,12544222869869724082244),(1530,77078319217912082282799267),(1531,106398090135931332913127456),(1532,38387859321730061505667097),(1533,131955757621334),(1534,1148557009375428795),(1535,128657827389637),(1536,131957302050973),(1537,126458065264724),(1538,8892402623947866644656),(1539,123156108107928),(1540,1062978720179642575),(1541,1387199398966394933),(1542,1058450378654703779),(1543,1148531166355374134),(1544,9187383865151929393302),(1545,855787295844130979),(1546,60755311598650549368701076),(1548,1153058407294771353),(1549,1139547610761666747),(1550,138553901662329),(1551,1062978717293699247),(1552,1396146674501820463),(1553,1153054011731583152),(1554,9335110967620284145837),(1555,12618144953603694714950),(1556,8744810636617775857818),(1557,1139539911093215405),(1558,1139532216055341243),(1559,626468994619286449688080244892),(1560,67103500542409781271888052),(1561,16107864148),(1562,65289410679062857581273236),(1563,65289410719595254227607702),(1564,72846562340428466511110303),(1565,96717644530288698296016921),(1566,72846562340428466443952315),(1567,1153054011597381808),(1568,17047175293),(1569,139101912670395),(1570,128657088569428),(1571,1153054010724966576),(1572,77378373745326615895974041),(1573,1148547663123931343),(1574,1153060609002922172),(1575,119860995547220),(1576,65893504672012992762839186),(1577,5172638445673047561988331200168056),(1578,240188780772717486579781115929),(1579,1148557009039925461),(1580,76775645059171102991573206),(1582,1144019870682701883),(1583,15705260157),(1585,122609439637699),(1586,15704998013),(1587,1080990368768401494),(1589,131403384914083),(1591,139649252049017),(1592,959372835851509917),(1593,5213114122920103227108708471480456),(1594,72846562344929316084162736),(1595,126458199482454),(1596,2292152470062705267505270049783812),(1597,1153060609002799285),(1598,96718677547955176495046704),(1599,1085496716369977517),(1600,1144037465285902431),(1601,14631256191),(1602,8043744285420178628660),(1603,119858042708058),(1604,136354878259320),(1605,1531277205526192205),(1606,17047437371),(1607,17047437498),(1608,1139543212849717450),(1609,846777897163497635),(1610,3579078225700204445769),(1611,139104395993269),(1612,17047027838),(1613,139654688211070),(1614,16710942774),(1615,136904298733721),(1616,139654687866982),(1617,8117526769666905809044),(1618,1008923978503880793),(1619,1153060608667197621),(1620,1040442578087477443),(1621,1148557009375371445),(1622,11363487115820214427668),(1623,14631256171),(1624,633893310309008307953239031960),(1625,864791194214801465),(1626,131956832157786),(1627,229255422705700),(1628,8670969634721742938284),(1629,9445737374571684036767),(1630,112163139592373),(1631,96717644530287048760139807),(1632,1071986469458256035),(1633,76473450412163558012264601),(1634,633900563900765432433706762409),(1635,77076621977828118691602590),(1636,136905304703062),(1637,995399983871516829),(1638,1693419986855043128),(1639,36573400640615595303673875),(1640,117661368910023),(1641,13423149177),(1642,27808540860932401333182484),(1644,9371810782839703584831),(1645,131957099798634),(1646,17047027771),(1647,1053964920901877919),(1648,1067459227311104173),(1649,9298240007367009075354),(1650,8191327264457946112150),(1651,140754468700221),(1652,5192923285514625536350110685241369),(1653,1013427025690697876),(1654,12544200349672429494291),(1655,16710811655),(1656,16643334151),(1657,16643334161),(1658,7600954881358488158366),(1659,9408924972110560370878),(1660,66801121355896757796634760),(1661,9372063005311704744025),(1662,77380144857950868594868392),(1663,1008921229322182856),(1664,66498779238544706291056787),(1665,4464548966684518973457),(1666,119861196669018),(1667,9371954915614596522074),(1668,1135043460975624316),(1669,1080983765457256489),(1670,98966449619093),(1671,12986944728738331992096),(1672,138549740404857),(1673,96717644530288698228908057),(1674,106389641527148872808988749),(1675,1144051209583935583),(1676,126456723021888),(1677,1148538314053492895),(1678,15502852103),(1679,1139531116745236628),(1680,990910129817329860),(1681,12617996333166656823363),(1682,1148521271623278765),(1683,13624737989),(1684,96717644530288697490612249),(1685,131406606360739),(1686,1013430327178862740),(1687,188022394642439),(1689,1139534415280119956),(1690,76775017779790702137253977),(1691,188574365057080),(1692,12618117933655130808342),(1693,633898145421887363423929630876),(1694,963880281621602393),(1695,1139531116745236676),(1696,990910129817362633),(1698,9371954865034578108441),(1700,1396146674501804054),(1701,1116998272919437369),(1702,1008919577906888800),(1703,15033426016),(1704,15033409632),(1705,15033172059),(1706,918833841128644764),(1707,7890624882221308542132586534797318),(1708,104466155413658),(1709,77077691974571481013854371),(1710,139653413142654),(1711,4543787174429467893747834472808596),(1712,76169411041232688092774554),(1713,8781708646508911755420),(1714,554662426678488025538321612936),(1715,12544200349122673680409),(1716,5030513005693466264223096761516184),(1717,8670969634171181809810),(1718,5132031527738884601685400620327058),(1719,7822356347589263671432),(1720,1004406083547381919),(1721,6936804533563641110676),(1722,12618117935304666701894),(1723,923348437818695816),(1724,11437553318590484504614),(1725,66498779274552056322916405),(1727,117659959255191),(1728,1071986469458370735),(1729,1387144423116546093),(1730,106389641527147773230243913),(1731,1720506457818644542),(1733,544982288182976537),(1734,1080970574069645415),(1735,72846562340426815028764842),(1736,8892402629446632571036),(1737,71939757223191609037250731),(1738,1080970574069645433),(1739,1117024662003662994),(1740,12617996333166656675871),(1741,14647174204573161676866),(1742,594280739692542725493554921618),(1743,986391134141128853),(1744,9335110967619680190651),(1745,138554572243065),(1746,1008923978503487577),(1747,64080005230591513344573586),(1748,1693419986183954488),(1749,138555110064252),(1750,9372063005311704694879),(1752,4464508430438373982230),(1753,8154005864518749978644),(1754,17047716074),(1755,9371954913422955495513),(1756,1144046262184116350),(1759,128658296528998),(1760,9372026976514685665375),(1761,9372081019710214209631),(1763,1121499673456353443),(1764,62644615939866587940555991799411753020),(1765,959372836119945369),(1766,16913350783),(1767,1139540462862434497),(1768,106389051208817217095868447),(1769,6490940593293536096501609198829630),(1770,534854176828936405283429826696),(1771,1117015867253129305),(1773,9371810764144247578657),(1774,12544222867670566346781),(1777,129758144225455),(1778,138550948388988),(1779,140204712927451),(1780,139654083887225),(1782,8633941017688607113279),(1783,860290344910356643),(1784,139653413404798),(1785,138555110015096),(1786,16913350842),(1787,139654621692030),(1788,17047568570),(1789,15704998015),(1790,8486367065097252626491),(1791,8855365003568129228912),(1792,846776247090618516),(1793,131953878573114),(1794,136355549495354),(1795,9371765743541136859193),(1796,837768498012176421),(1797,1053953926456688786),(1800,139654621249656),(1802,8080547696631610581147),(1803,70730351792736861527752850),(1804,70730351792736861527957666),(1805,918837140468826260),(1806,995400533492850834),(1807,9298167937122211668057),(1808,918840439003750548),(1809,873803341943267476),(1810,824258248618221716),(1811,963886878691369049),(1812,824258248953856148),(1813,121508182917277),(1814,123709890977964),(1815,5152286700545276938076911628435548),(1816,139650460352638),(1817,136351925117048),(1819,113262516879511),(1820,1148550411030372527),(1823,927846539149631651),(1824,1062978718233223341),(1826,1121502422705283220),(1827,1013431426891686082),(1828,927843789497966747),(1829,1139532216458059970),(1830,75263454537274165730443410),(1831,122608030015637),(1832,6863004037123065208978),(1833,589330793994154389098380648603),(1835,7084387493899240202298),(1837,131407344656581),(1838,131954281078848),(1839,131956831944768),(1840,131953609990198),(1841,846777897163530409),(1842,138553901154425),(1843,138555109621880),(1844,779216205366214819),(1845,1035941175671111801),(1847,126456320483430),(1848,131953878622320),(1851,129758144315567),(1852,9298194964223439454301),(1853,136355549462582),(1854,614076294640320205283031974036),(1856,8855301946572114747451),(1861,138552827920470),(1862,1117010369560379481),(1864,1144046260170244199),(1865,1058469622255935695),(1866,5152326322788185503389830497353930),(1867,846777347407683748),(1868,1144027567533441182),(1869,9371810779537410564153),(1870,8265105217605241397306),(1872,990910679572783257),(1874,1013430876733087897),(1875,113811936993429),(1876,8634062631925674623125),(1878,9298212978621948969053),(1879,977384485380456601),(1880,1058450378587398298),(1881,8486367065098930667583),(1882,842268249215500451),(1883,986400481130938523),(1884,8191345281054807646380),(1886,67103500542409780936302778),(1887,71335294317890092899213499),(1889,1062978719441445059),(1890,136354878521464),(1891,9372062987717371166783),(1895,1013432526403297454),(1897,7527140881267734954138),(1898,1062978718233239725),(1900,8191327264457073377426),(1903,9298023808193998921884),(1904,8633923006041897058458),(1905,995415928467857573),(1906,8228243272802927886523),(1907,614085967448978315447620894901),(1908,1085497268340744399),(1909,1085497268340482223),(1910,64685132308756622771953753),(1914,986405429537317021),(1915,628946084214071732561113546947),(1919,999919528095088794),(1920,1148550411903000783),(1923,990909029164687507),(1925,968384434159239314),(1926,105563922063512),(1927,9335137998564702781628),(1928,9335110969269954240684),(1929,1058458075168858268),(1930,8670956115124821655739),(1931,14315177848892333588552),(1932,1139540462862434485),(1933,72846488485888830205403332),(1934,927837192025522216),(1935,1441187619047669777),(1936,8892389109851255054537),(1937,8670956115124821647541),(1938,8670969634171584471212),(1939,9150512907099087233144),(1940,74961001743963471893184632),(1941,1153060607593382069),(1942,8892389092256921264297),(1945,67707668191693884584075357),(1947,8670965130571285889173),(1949,1071985918628880557),(1950,77379554359467530467483801),(1951,71335294173751263377039523),(1953,842274297536159913),(1954,8670956115125022998715),(1955,102266662019124),(1956,1153060609002791125),(1960,990909029500231833),(1961,626470505776470891033460605081),(1962,131955757473878),(1965,1058448727910678691),(1966,11437526295343385714710),(1967,8486488679886291034311),(1971,990909029500354713),(1972,8080606256072827879579),(1973,126456052408487),(1976,8855500134100294574284),(1981,846776247090651289),(1982,1148557009375551707),(1984,846827760376045096232773419095),(1985,77379554490089513994952861),(1987,381155135414117435458204955352388755456020),(1988,381158126177107951518918988928169990881300),(1989,9298122900026426335321),(1990,120410080493661),(1991,1085496717511090332),(1993,986402131472122012),(1997,58337681405931763935813792),(1998,76171182144862937220243660),(1999,1071985918628978861),(2000,846777347407716521),(2002,8633941017688204460089),(2003,131954281226304),(2004,1008911880453079195),(2005,8634085116382598930465),(2007,128654135222312),(2008,76171182144862937354559690),(2009,1153058408301051957),(2010,106663836426386),(2011,1121528811856863385),(2012,99517682000020),(2013,1144030867007455301),(2014,1121520017039073476),(2015,1121520016971964612),(2016,1135039063399309484),(2017,139651399532647),(2023,569517103277397695814929236104),(2024,17047716026),(2025,1153054010590732464),(2029,138550948388922),(2036,5192925804921051672627443257426093),(2041,1062978718233215141),(2044,77380440019376194557911200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2176902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7407e8b071669 0x211c3b28bc31a9a 0x37d4379813b181e 0x29c0f286bb0d72) (w 0x13bc27b8d210a1e 0x4342b88ac7127a 0x7960518b3d1ea2 0xaa417680a70445)) (q (w 0x2bf437d81c5055e 0x138470c8eb90dfe 0x15c46038297086a 0x23d4563893d080e) (w 0x3d4408681e50dfa 0x88e37980a3167a 0x71c144801516f9 0x394209fc067027e))) (q (q (w 0x4fc0998e0b0386 0x4fe5ee8087010a 0xc5c15588e90945 0x2b1c37986ff027e) (w 0x2f740428b3d080e 0x13cc22486fb1d52 0x3d440f282231d52 0x43459e856d0ae2)) (q (w 0x4c492413f8146 0x1c647c341e5998e 0x88e43287cd1f12 0xb141118a7d1be5) (w 0x13ac22b80491cc6 0x1baa111c8f5014e 0x88c70d8bc5047e 0x2bf469281e5099e)))) (q (q (q (w 0x81c37e81e50d72 0x2bf437f8d1b1a4a 0x4343798ac7127a 0x29e409f859b179e) (w 0x19f20f2cb3d0146 0x79459e80a314f2 0x1bfc3798ac7127a 0xe401d857c83cb)) (q (w 0x71409e81a3062e 0x231c68d82ab038e 0x1bcc57e86ff1c36 0x111c3754207967a) (w 0x2e7c2be8bc504fe 0x166c5e7859f0346 0x88e20188fb09da 0x71415e822f055d))) (q (q (w 0x4e40b6807d00ee 0x146411180830df6 0x100c2768207158e 0x2f3c2cd8b3d03ca) (w 0x434051813f0b3e 0x2f147dc86ea8273 0x13b45638139099e 0x4fc5e78b3d03ca)) (q (w 0x319468441398146 0x1ae42bb8e4900ee 0x4e43598e5b0d76 0x81c3798ac7127a) (w 0x2cf40f2840309da 0x4fc2cf8bcf0b36 0x24f433e810d0146 0x13b410386f3158e))))) (q (q (q (q (w 0x166c59e81e50806 0x28c09f859f179e 0x1b747e741398dfe 0xf7423480490d72) (w 0x4ec4528cf70ea2 0x1d8c71c8391068e 0x4fe59e8a79158e 0x1bc4228828d0091)) (q (w 0x79626a84891ebe 0x1acc0f28cbd1a75 0x301c09f81a11d7a 0x3bd471c856d0ae2) (w 0x2cf40518a790dfa 0x43456381390ec6 0x7961da83dc827f 0x88e1ac83911a36))) (q (q (w 0xe6c1ec82fd100d 0x88c0d08b9f0d66 0x166c14583591682 0x3bd453c813f179e) (w 0x28c3798b3d127a 0x2b1c09c87631c72 0x38741ee413f821a 0xa2c5a0811d1c92)) (q (w 0x15b42bb859f179e 0x101c1388cbd052a 0x38e43b1813f0806 0x2cf408680a30272) (w 0xf62051cac7127a 0x211a086c3dd0222 0x12fc2a7884516fe 0x1c2c228845310ca)))) (q (q (q (w 0x1ffc480803f14da 0x20dc6078d4d0eca 0xfac23e8bf51036 0x2cf456380a3127a) (w 0x17ac2f385bf0de6 0x3d9c59e41118bda 0x4e60998d00823b 0x13dc0538ab30fd5)) (q (w 0x47437f88f50df6 0x47608885e70de6 0x104411b820d1769 0x19d45e086610ffe) (w 0x356c2b3880318fe 0x44408e859f179e 0x1bcc56380a30d5a 0x39aa088c5ed0bd6))) (q (q (w 0xfac23e811d97a6 0x1bcc56380a30d5a 0x1ba209fc5ed0bd6 0x686401806704fe) (w 0x842111c3c11911 0x2fac14181d9088e 0x4e437d807f0446 0x100c2f681a5062a)) (q (w 0x24f409f83690222 0x1bcc3a381a10dfe 0x28c3568b3d1e42 0x1d1c0d0808b158e) (w 0x2cf40518f210d5a 0x440f54139958e 0x17ac0518bc1001e 0x100c3798ac70bda)))))) (q (q (q (q (q (w 0x31fa088cb3d0222 0x4e409fcbcf0ace 0x4460518ac70222 0x4e653e8cb710b9) (w 0x29244e088cf1315 0x6dc09c89d913de 0x1bec155832f15da 0x2fac33d8273062e)) (q (w 0xfd422286e70dde 0x6840648ef509e6 0x3d4447a87470dfe 0x2cf45638f210d5a) (w 0x11f408885e70de6 0x28c563813f0146 0x44408e8bc08223 0x1bcc56380a30d5a))) (q (q (w 0x13ca088c5ed0bd6 0x167c1fd84f7088a 0xa141cc81a10dde 0x1d8c59e8f210d5a) (w 0x1ab408e4139958e 0x1ba208ecac70272 0x4745e0413f8516 0x17ac2f681110272)) (q (w 0x3072088c6f30146 0x24f405186fb08fa 0x1bcc733411d958e 0x28c563847d127a) (w 0x1bcc10c411d823a 0x1ab461c811d151e 0x4e60518111158e 0x68656386ad1879)))) (q (q (q (w 0x7665c7871d103d 0x7ae563893d1e02 0x866267846d152d 0x44408e81a103d5) (w 0x3843ae41eb8146 0x82c4ba8d088447 0x104411b8223062a 0x399c37f867303e2)) (q (w 0x7ac03e8e530df6 0x2cf4790893d0342 0x3cec08e81110de6 0x1ab42cf88031982) (w 0x4e45e78ac70146 0x13b427584528223 0x206c10387ff007e 0x474790893d0d02))) (q (q (w 0x200c10c8cc11e76 0x1ab409c8bcf0b3e 0x44459e8ac70146 0x47449e81d88343) (w 0x2f3c2cf88030432 0x2b1c05186ad0272 0x17820ecc1a1167a 0x1f41b686730822)) (q (w 0x24f408881a103b2 0x200c6608f3b023a 0x2b1c05186ad0b3e 0x4fa088c139179e) (w 0x2f3c40181110ec6 0x28c35681390b3e 0x1d8447640a3958e 0x2cf456380a30bb6))))) (q (q (q (q (w 0x1e4c2b48ace8147 0x47632c8a008223 0x2b1409cc6fb03a5 0x28c09c413f8146) (w 0x276432c89c88343 0x764393865c83b3 0xe840888bfc83b3 0x44437d89fe8223)) (q (w 0x7ae37d8ec5027e 0x1d545f7828303b1 0x7ac09f86bb0bd6 0x18aa0ecc1eb1bea) (w 0x37cc09f81110df6 0x274a088c13f0222 0xb540f5c6410e4e 0x28c2f386fb0222))) (q (q (w 0xdd406c8502840f 0x27544d189bd1a72 0x22cc49f89eb148a 0x1c2c42d8207164a) (w 0x241460186ff14de 0x4fc531824d0b7e 0x179c051811105aa 0x4446fa42078df6)) (q (w 0xa0c4354207840e 0x3ebc0238b79098a 0x193c4b087e31536 0xdd46c5885d10b6) (w 0x29bc4da83310e16 0x287c48286ff1336 0x28c50489cd13c6 0x44416a82071d16)))) (q (q (q (w 0x28c53186fb03b2 0x446379813f0bce 0x2edc06d858b031d 0x270c20d85ff0c06) (w 0x13f438c8a4b1482 0x2c944228d391a5e 0x4fe1d8885b10ca 0x32f4124815d06dd)) (q (w 0x63e1ec83df0696 0x211451d8ead0bfd 0xb143858865027e 0x1bbc25f8c03031e) (w 0xa1437f8c230dd2 0x2b143d086bb0ec6 0x4441cc824d0b7e 0x179c37d80a314c6))) (q (q (w 0x4fc37d8c66827f 0x1c64513418f8bce 0x4fc510818f0f42 0x3ca209fc5e70222) (w 0x1ba41a58ce11d6e 0x1aec3b182851846 0x4fc52482d514ce 0x17ac2f380a30df6)) (q (w 0x28c09c81110732 0x4fe7be8ac48223 0x307416a418f8222 0x1bec0c7811108fa) (w 0x28e2088c0a30bce 0x1bcc088418f8c82 0x2f042dd8d948223 0x17ac41b800f0022))))))) (q (q (q (q (q (q (w 0x2f0473581110bda 0x68408885eb0bda 0x1aec3aa87508223 0x7664888d6e8343) (w 0x98437488830751 0x29ac35d87550342 0x29ca0d0c1110df6 0x17246cc420785a6)) (q (w 0x68423e862a8417 0x68460e42198df6 0x37ca10cc6fb0432 0x1bec10c82d508fa) (w 0x68605184fb0342 0x1132117c6530239 0xdac48881d916aa 0x986293818e849b))) (q (q (w 0x2f82138c6551405 0x28c09c81a10432 0x68632982708273 0x4760d0811d14ad) (w 0x1ec455180d90355 0xcc28088ea8343 0x1b4c56241ab806e 0x863aa80208433)) (q (w 0x1bec10c8641148e 0x1bec45786fb03d6 0x8640108a5683d7 0x1bec05181eb05aa) (w 0x7ae11c822c8043 0xadc56480d90169 0x322c19e878d0f7e 0x18aa05ac86d1562)))) (q (q (q (w 0x37ca10cc6fb0042 0x3522010c2190042 0x1e943c581a101b2 0xb344d241a18f52) (w 0x6bc0f84219937e 0xb5213fc5d104e3 0x4fc01042858df6 0x3c443a48c2a827f)) (q (w 0x2aec2de4187830e 0xa5637d8e6a8517 0x44401089510272 0x2aec78a42bd827e) (w 0x1b0c6258a8f0f7a 0x2d215ec021057a 0x201401787f7068a 0x2b4c00780110026))) (q (q (w 0x1e640a4885b1536 0x2ac4169837310ce 0xe444388b3510ba 0xe8c40f80a30c2a) (w 0x4c0088d4d1e66 0x298c40f88c5001e 0xe8c051813f0272 0xc8433c402f857a)) (q (w 0xaf43a5802f08da 0x358a017c0210222 0x2a342bb8941026a 0x16c05ac6c308da) (w 0x28c09f86ff005e 0xbe01081390222 0xbc0c380b518a5 0x8409c81110146))))) (q (q (q (q (w 0x16e21b8782805f 0x847be86fb14c9 0x8437d8c1c8043 0x541154021805e) (w 0x11b47cf86791ad6 0x1f8c05584e4816b 0x8414240ab9562 0x374a010c0a3005e)) (q (w 0x1bf4010402f9bfa 0x28e09d85188043 0x3932088c6ad1589 0x1bcc01041399c56) (w 0x843b08a6a8043 0x176c13d413f8df6 0x1aec35341498042 0x52452e86fb1496))) (q (q (w 0x842ed83a10ea2 0x379c0104187827e 0x2b120c3c1871bea 0x176c1d087510d76) (w 0x29aa13dc13f0042 0x9ec63242859c72 0x1d846d14187830e 0x15c213dc0210eae)) (q (w 0xe8c09d87970b2a 0x399215ec0210bb6 0x9ee13d81490df6 0xb565278657130d) (w 0x1bec010876114c9 0x25e4175895a85b7 0x3c008885885d7 0x54c7c943158026)))) (q (q (q (w 0x38b4312856d0ae2 0x1ae437386ef0486 0x54e01085db09a2 0x61e0c382bd0529) (w 0x1bec0c3815314d5 0x9ec3958df505b6 0x843ab892882a7 0x37ca0c3c15314a2)) (q (w 0x54e0a981870292 0x1a04009800f00b5 0x16e23e86fb17ea 0x3da20c3c0131bfd) (w 0x1b1c58785771e76 0x11b436180210bb6 0x2d604386c3016a 0x16c35683cb161d))) (q (q (w 0x16e0a480210bb6 0x9ee34489090dd1 0x1bec02d81491839 0x176c05a8153027e) (w 0x314a02dc1530042 0x4fe02d815308fa 0x38ca15ec2d112d9 0x1d5c09fca5d027e)) (q (w 0x4fa16dc05b0042 0x2d402d82db0292 0x1bcc01085db02a6 0x16e38f8a4e8043) (w 0x1c7c52f40b594b6 0x29420a4c653027f 0x52601081490ca6 0x2d209fc13f14a1)))))) (q (q (q (q (q (w 0x2d20a4c0210292 0x2d20a9c6530042 0xb6438540b58ca6 0x82e1058a2885b7) (w 0x25c43cd87fd1875 0x13f218ec9ab0856 0x1e1c03a85c5082e 0xc860eb87d50fae)) (q (w 0xcf63f886d50e75 0x2bfc064824700cd 0x2f6c240436b8556 0xe6618280a886df) (w 0x1cdc39a85ab04a9 0x320429243a18ed2 0x189a1d2c5fb1452 0x2a1d4c4af0976))) (q (q (w 0x2fcc6ba85ff07ea 0x21945588b25108a 0x2e28a885d10b6 0x30521dac4251aed) (w 0x31021e0c0e10326 0x2cec1558a61068e 0xf3c10843d98612 0x11c01d8fb5182a)) (q (w 0x306453543eb8612 0xc24155828d07a2 0x21c2f8828487f7 0x155438381f10042) (w 0x47c61a85090582 0xa16184804715c6 0x142c219801701e5 0x21c1368c230f72)))) (q (q (q (w 0x1152208c2c103e2 0x78431d86610996 0x42e023810b0822 0x132c25e81490bdd) (w 0x19843888c23049a 0x1bec0f086370c76 0x30641ac83470f12 0x4942a1835b1abe)) (q (w 0x64c15583d30216 0xab40e181f9033a 0x52602383091c42 0x93624986f114d5) (w 0x114425c8c2314d5 0x93633084cb049a 0x1c1c01085f10ea1 0x93404381df04da))) (q (q (w 0x42c09285430292 0x64c1df83d31832 0xaac7108047033a 0xc2415681f90386) (w 0xa1404181f08217 0x47c16082ad0386 0x31d20a4c0470612 0x132c3bd84510926)) (q (w 0xf041d7866107be 0x18dc31d8d7707d6 0x15540a486fb03c2 0x2b8c08f8c350582) (w 0x2cec02381f90216 0x70c15583471c42 0x368a085c309055a 0x18f435f8df30e2e))))) (q (q (q (q (w 0xed401d41498852 0xf640a488a301c2 0x70c7108b3b0df6 0x3064140828d055a) (w 0x8441e7811f07a2 0xc2415580470216 0xc24085821107f6 0x76c107410b808e)) (q (w 0xec07981498386 0x77e1468a6a83b7 0x93665e8d7300cd 0x115422981970916) (w 0xa161848047186a 0xa04108874d07ad 0x7c2160c0870106 0xb0410883d7057e))) (q (q (w 0x426084810a857f 0xb06525864114b9 0xd6621484cb08a1 0xd6e0f082810421) (w 0x122c65e8f9b00cd 0x1094061845508a6 0x5ec0c9807d186a 0x11c560810901c2)) (q (w 0x1c0407940e18612 0x10a414280b90e06 0x11c1ad80e11146 0xafa070c1090612) (w 0x100465e8067050e 0x109c3fa4285813e 0x70c599801103b6 0xa0448e41db8032)))) (q (q (q (w 0x108421188a301e6 0x76c04f828508a6 0x31c05c80c3020e 0x3840848309008e) (w 0x1cec6fa40f38216 0x123424783271fe6 0x71c15283f100ce 0x27c142825f08a6)) (q (w 0x2145ad817502f6 0x3a407080e7008e 0x3cc0c98c350186 0x2002073c1090612) (w 0x64c03b80e70032 0x11c079808501d2 0x369a03bc0e10212 0x34e2070c1c306ba))) (q (q (w 0x65c61a40e79772 0x16d2074c3090186 0x100422940f3892a 0x71c14385d0820f) (w 0x41c0bac0670213 0x31c07480e1054e 0xc2403b81250172 0x1dac5354107808e)) (q (w 0xa04212835d021a 0xa9c0c984210026 0x2e406380e901c2 0x30dc0238309024a) (w 0x9f4535410d80ee 0xa04212810d0e9a 0x30dc0c984210026 0x31c07480e1054e)))))))) (q (q (q (q (q (q (q (w 0x11c18481250172 0x9ac59c410d80ee 0x4c140810d0f76 0x30dc0c981070842) (w 0x3a407082a706ba 0x1dc09280b9018e 0x17da070c0470612 0x3552083c5f10042)) (q (w 0xe4c380825f1aee 0x43608380190026 0x1dc09280c70fe9 0x420edc0470612) (w 0x76a13ec1c30b1e 0x64c59f80e9021a 0x11c1848077186e 0x2cfc083827d1e16))) (q (q (w 0x11c18481250172 0x12b403b8c370326 0x108401e410d808e 0x8442e88455035e) (w 0xc24023828d099e 0xc2409280b914d6 0x24c20edc077008e 0x306463983d51b8e)) (q (w 0xc2402381db0df2 0x21c03b8c370326 0x1154265817483b7 0x76c07480470852) (w 0x5d6086807719ca 0x76e28684231db1 0xa162b6891516b5 0xc8c24786751be9)))) (q (q (q (w 0x1d34365826500ce 0x97c10881c7054a 0x4c1c9828116b6 0x10941f88285153e) (w 0x64c13e81db007e 0x31c070810d02ea 0x49405c8b3f01d2 0x1dc61b80470612)) (q (w 0x122c5cd806681c3 0x97e5ad84530f72 0x31c1ad80130fe9 0x64c0238309024a) (w 0x3840ba8077186e 0x9f40ed80e104be 0x2e40c9810d02ea 0x49459f80e9186e))) (q (q (w 0x38603b8309008e 0x1eec22884010079 0xc24023828d09aa 0xc240238b9b00ce) (w 0x3842ac8a6b007b 0x3a6023830904fa 0x1354375849308a1 0xa0410886cb14d6)) (q (w 0x3a405c800f049a 0x3842ac8309008e 0x11c13f821081d3 0xe543c2410d8612) (w 0x77c2e8810d054a 0x47c04180e10ab2 0x1dc02383090326 0x30c0cb8c14824b))))) (q (q (q (q (w 0x2e420bac0770612 0x1bfc152803d0ef6 0x84408685d1035e 0x1564184804703be) (w 0x49407480870aaa 0x42c08980b902ea 0x190473c40e981c2 0x2932089cab109ce)) (q (w 0x49627e86410b8e 0x63c09281131051 0x162459341139806 0x285452e8a3f1b5a) (w 0x31dc51241138226 0x2fac08641138226 0xa3408986ff0ec6 0x3a4207843f14d6))) (q (q (w 0x153c2aa85590a1e 0x1eea074c0e10a86 0x29c0854113851a 0x156453540e981d2) (w 0x12342da412581c2 0x1e843db8f53117a 0x153c2aa8309051a 0x4941ae817501c2)) (q (w 0x76465440e981d2 0x11c074854f0aaa 0x3842ac8d9701c2 0x3a418480471582) (w 0x63e2008d96824b 0x63c09284251b2d 0x11c56080e10ab2 0x42403380e90612)))) (q (q (q (w 0x2e408540e182ea 0x124c37540e181c2 0x42e26a83590d6a 0x2e401e84251f69) (w 0x42c3308193023e 0x3841468ad90ba2 0xd6c560810900ce 0x11c03b817501d2)) (q (w 0x7740e5403d8612 0xa341848ad90ba2 0x36d203bc047007a 0x38622886d90ce6) (w 0x38431c843f1611 0x153c08f80cf175e 0x49c0bd839b0ede 0x8e4122824b07c2))) (q (q (w 0x64c03b8061048e 0xa3456c85d10cc2 0x11c184835b007a 0x2ebc31d845080ef) (w 0x47c0e58061019e 0x1984093817b0a9e 0xf1c1e482110ba2 0x11c184835b007a)) (q (w 0x83c14381ca81c3 0x37ec6fb40e98422 0x18ec31b81d90cf2 0xe6c0708c1900ee) (w 0x3a4330838f0456 0xf4023830906b6 0x174412283e08213 0x19840c98109050e)))))) (q (q (q (q (q (w 0xc241ad803d01d2 0x33d2070c0e1008e 0x3a622a8127084a 0x3a42a7855501c1) (w 0x386023830906b6 0x13e2074c17d020d 0x1ef46534109880e 0x4963d58b770217)) (q (w 0x1cdc39a83551021 0x5d66a98a2a824f 0x297a0c7c6431941 0x10a0d7c18f0cb2) (w 0x32b2021c0d70a3a 0x398c03341cb85ba 0x1c7c3908a2e83b3 0xbc0e58e5c83b7))) (q (q (w 0x22043cc887d0fca 0xbc56b8b850baa 0x175444087991292 0x72e6218326805f) (w 0x77e1988b0b0681 0x27cc4d58bd914c1 0x5740b681a28457 0x1764266861e82db)) (q (w 0x356444483268347 0x93662e82b48497 0x258450e8ab713c5 0x26dc1c089e484bf) (w 0x336462e8e5684fb 0xc940bb88fc84ff 0x15ec5ca42818656 0x270c5d28a60850b)))) (q (q (q (w 0x2e344e842a793e2 0xafe4f389b912ca 0x27aa153c2a712dd 0x1842dc42dd9f56) (w 0xd062a48d2c8647 0x26da1c9c7211389 0xe5638d89c50042 0xe6e4998021129d)) (q (w 0x12441f78ed500cd 0x67a1d7c7bd02ca 0x12b430f862702be 0x29820cfcb5b010a) (w 0x33321daca190b12 0x3243c843bf85a6 0x39c6d443c18f6e 0xa9e1538a2681cf))) (q (q (w 0x36d45e786ab0795 0x9c410943c79746 0x2d6c37287bb04e3 0xc3c3f480850106) (w 0xf262a880471832 0x20ca1e7c6411785 0x191c5e143d395b2 0xf5e3b78c4c87ab)) (q (w 0xf6603082211775 0x1c844558da11019 0x1c8c41783ad0e2e 0x4c0078011111a) (w 0xfae38188b487bf 0x4c008800f166a 0x3bb4250890087df 0x4c007803f0072))))) (q (q (q (q (w 0xb5c1f543fb8022 0xfae0098011001e 0xfac4198ad91b29 0x4400780390cc2) (w 0x61a1f5c2c50026 0x1e0c323864f07a6 0x3c01c866107d6 0xf4e16280130022)) (q (w 0x36521f5c3ef1cd5 0x4c287870107f6 0x21ba1f7c00f0022 0x4c00783ef0dea) (w 0xfee14883ef8022 0x1e741e4851d108d 0x2dd422a84d91a9a 0x1e0c32288330df2))) (q (q (w 0xfc01c87f507de 0x143c0088013001e 0x363437b83fb10ae 0x1e0c0088013001e) (w 0xfbc3c183cf07de 0x169c124825287df 0x169c04b43fb97e2 0x10462a984a08803)) (q (w 0x2b6c78e86f50aad 0x4c008800f0072 0x1bd4148441b8cc2 0xa443fa88568523) (w 0x4c007803f0072 0x17045ca44218022 0x8449a857b084f 0x15644238ba5111a)))) (q (q (q (w 0x35341f788c90842 0x215c208841b0eca 0x3c01f80390522 0x23143ce80110026) (w 0x1c84446441b8df2 0x2ae221bc6f30843 0x15c427981551ada 0x167455c4439801e)) (q (w 0x10f421c8e16887b 0x22342038437101a 0x106c2a686f308a6 0xa4442b8411020e) (w 0x4c007803f0072 0x3672148c6f70022 0x4400982910dea 0x2a544234291801e))) (q (q (w 0xbf418481b710a6 0x1984108820d058a 0x4c008800f0072 0x106e1468c048073) (w 0x2f0a1eac29107a9 0x108414ac291052a 0x10de341873a8843 0x18f43c140f781ee)) (q (w 0xfc33086a10873 0x22340088013001e 0x39aa21ec69d052a 0x198421e81870376) (w 0x4c0078011007e 0x10e221ec2911786 0x1a7421e83150d46 0x4c007803f0cc2))))))) (q (q (q (q (q (q (w 0x10e614a888d0022 0x10f614a871f1119 0x2cba01cc0391191 0x1c5c4558da10d16) (w 0x4c008800f06e6 0xe221fc295111a 0x16fc7888287184a 0x10fc38b87431156)) (q (w 0x1f8c0098011001e 0x1c2c42d887710ba 0x2f0c14a888d07de 0x10e421e83150522) (w 0x1084391882f101a 0x3c0088295111a 0xd3455c40398026 0x3c391882f0072))) (q (q (w 0xa5444680130022 0xe61488bc307a6 0x1c043c18291079d 0x3da1e7c5c70f3a) (w 0x1a2c2d084671d7e 0x203418a8da100c6 0x1d0c390871f06e6 0x4c008800f1d32)) (q (w 0x1c0c73540f78e7e 0x4c008800f116a 0xfaa1e9c2911786 0xfbc07b887d1602) (w 0xf3c1488bc30eca 0x8321e7cab90072 0x41c78843eb846e 0x17ec45a870507b2)))) (q (q (q (w 0x1cfc74c8ab90d3a 0x4c390880d079e 0x1c7c18a800f0022 0x3c446c981068843) (w 0xeb41ec869507be 0x203418a84210566 0x2ae474c87210e3e 0x1cfc0098011001e)) (q (w 0xf3c34e85fb0072 0x2f0c1f7870a879f 0x1d941e982d30522 0xf4e1488bc30072) (w 0x19840dd871f0629 0x44009800f007e 0x30ac587880c87bf 0x1e7441785bf0b9e))) (q (q (w 0x1b34380872301ee 0xfc330863d0d3a 0x1cfc0088013001e 0x21dc1e78d4d07be) (w 0xacc1d683d310b6 0x20ba01fc0390e7e 0x440078723153a 0xf540c382b38026)) (q (w 0xf3c6a6803f0f06 0xf3c1598d4c807f 0x1cec3468cb8830f 0x1a8407b85bf0ae6) (w 0x1cfc1d587030f06 0x30ac58742b38b2e 0x1c84417880d0566 0x1a8407b87230b7e))))) (q (q (q (q (w 0x1c7c18a87030f06 0x21dc1e78d4d0072 0xfc45a83d310b6 0x3c00981870036) (w 0x2232007cab90022 0xc82007c00f052a 0x3c5da401181b2 0x2f9a007c2911786)) (q (w 0x8b45a5401b963a 0x30a40a0808302ee 0xdac06080c90d16 0xc146e38e630556) (w 0x31445a5403f86a6 0x27b437a8d1881ef 0x32520c3c7670ed6 0x1bd41994295898e))) (q (q (w 0x3da18ac7670567 0x1f414840f786a6 0xc9a190c08100fe 0xf3e0a0889f075a) (w 0x119433886f50d9d 0xc8403380850ece 0xf3c041822d0d06 0x8e43b587530df2)) (q (w 0x2e407b82a90362 0xaac06187ab0902 0x1ce2190c353060e 0x19c1908737092a) (w 0x30c05c80f70472 0x1eac15482ab0902 0x9da190c353060e 0x19c09c81630362)))) (q (q (q (w 0x125419f823d10c6 0xf3e1a987370e72 0x2f2a14ec0610539 0x22840338c290142) (w 0x1ce424a8015053a 0x12021e9c3530e6e 0xf4c1e783d58b3a 0x9da1e7c3530e72)) (q (w 0x6c411c829d019a 0x8e45d440cd8272 0xf5419f80cd10c6 0x3361e7832106a6) (w 0xd4c032870f06d5 0x4e60668b1b079e 0x13bc27984930b6d 0x124c3868d3e867f))) (q (q (w 0x1c3c155836b1162 0xd4c5a5832b02ee 0xf4e1e780cd1636 0x1a2c11682650421) (w 0xdac02581b10132 0xd4c389854d0552 0x1d9c3b588870642 0x324341422d879e)) (q (w 0x1a0c06484f284cb 0x34fc01f8b4687bf 0x1d9c1ef86970926 0x115a1efc3cf1636) (w 0x123c69f803f0092 0x9da01fc3210926 0x19c34b80c90452 0xf4c11683df007e)))))) (q (q (q (q (q (w 0x2c6c1e7876706a6 0x28c201fc139019a 0x28e2066c7210d42 0x293450f89bb174a) (w 0x2e945b6413992ce 0x8b439089b6845b 0x28dc1428970845b 0x5d411689c51432)) (q (w 0x3d5409c8c811b4a 0x120437a86f70272 0xc8401f81870df2 0xf3c3b387530ed2) (w 0x4e638189b6807f 0x1c844b18ba5136d 0x8b43908a2a845b 0x10645ff422d8df2))) (q (q (w 0xf544258b831e0e 0xf3c3a9876b0902 0x9de01f8017002a 0x271427985791729) (w 0x30415582f30e26 0x208435e42858a3a 0x18044e2884305e6 0xa1450c857b172a)) (q (w 0x28dc4b8818d0a3a 0xd4c0c3822d1486 0x9dc640803f0642 0xfe1e787690ea6) (w 0xfc51487211435 0x1bdc13b83cf0ea6 0x3360668742807f 0x13ba0c3c0870759)))) (q (q (q (w 0x16b4450422d8926 0x30644c442778e72 0x1c2a142ca0112d6 0x1ddc38a42f38a46) (w 0xc2457b43cf8602 0xf7e2d3873887a7 0xcc01a82b911b1 0x27cc01089e487df)) (q (w 0x3d4220cc7230e52 0x152c6994421979e 0x277a21ec0c70873 0x17cc6b4443f8cb2) (w 0x297438b8a5e8887 0x26ec5c68966888b 0x3a223c9d313d2 0x3e02224c6b70d6a))) (q (q (w 0x113e51483ed154e 0x1be402582710421 0x155461b42718aa2 0x2dc45b94455833a) (w 0x11a632c8a0688bf 0x1aac52f86ef09b2 0x31f43fc824c88fb 0x58c08f8e26891f)) (q (w 0x18a42ef817d0b4a 0x200c37181910c4e 0x1c0451444a18a1e 0x1b9c26c8a070a3e) (w 0x2e8a250c6ab0942 0x1aac251c67116e2 0x35c08f8970895f 0x8ac15c80a701a2))))) (q (q (q (q (w 0x2ec431244b1938a 0xac60c883510562 0x28a42bc85df0c49 0xac44d584b1049e) (w 0x1a1c40186e30322 0x1f8c54d84af0cf6 0x2cd442e885b10da 0x1284530848f13ba)) (q (w 0x27144f982d3039a 0x310a0c8ca5f04e6 0x1b9c39e87890906 0x1a1440886730ce2) (w 0x7fc0fc82010322 0xa0c14486ab03ba 0x646381847d051a 0x7e634384d70dcd))) (q (q (w 0x2e8a0ffc56f1745 0x27740ff82019c5a 0x19c43428a610e3a 0x7e40c881bb08be) (w 0x64623e82890d56 0x6644658f0d064d 0x18942ec8ba283ff 0x1c744ee820103fe)) (q (w 0x1344373868514c2 0x19c0c8800f075a 0xa34144828303f2 0x64638186ab08fa) (w 0xa0c0078c091745 0x1b8414486ab0946 0x3a4c5d141f98eda 0x3a820ffc6890402)))) (q (q (q (w 0x148c50c89710b4a 0x302a158c50f0a2a 0x10b44d584430676 0x17d45b983f110c2) (w 0x3c0f081bb044e 0x277410087e303fe 0xac4385885d0e3a 0x1c0451488030d12)) (q (w 0x27cc38189c505a6 0x7e435586eb0ef2 0x6443b68a6114be 0x7fc0588ba283ff) (w 0x1a24100871d13ba 0x7e453086ab0dd6 0x1392058c1910eda 0x13bc50c8fbb0b06))) (q (q (w 0x19a0ffca370ab6 0x15c470a800f0436 0x7fc61c814b044a 0x147c385885d1562) (w 0x13643398671140e 0x183c30c86df09a2 0x1c0451480b10c2e 0xb4c3b68a610d56)) (q (w 0x297c0c8877913e6 0x15d2058c703138a 0x135c375412f825e 0x6440fc80b10d0e) (w 0x120c33840b18d56 0x1aac34386eb0297 0x83417e88da8323 0x136c339844115b2))))))))) (q (q (q (q (q (q (q (q (w 0x1bac0c881bb0956 0x27720fcc28d0d56 0x2a6c15c41ff9e8a 0xb6406b82f310b6) (w 0x12a467f807712e2 0x297c38086711452 0x1aac3758703138a 0x2c40fc81cd051a)) (q (w 0x8062348a5e83f3 0x10ac38e837303fd 0x30344ee41ff9dea 0x10ac434871d06e6) (w 0x83606480bf02c2 0x10ec15c81cd0375 0x7fc201820d09e6 0x35c179885b1536))) (q (q (w 0x2f3c045897105b2 0xa340c88703138a 0x17441f6408b9452 0x4d419589ab11b6) (w 0x29c620832f1c42 0x28641da81510e5a 0x21b438d8a370116 0xa340c88a611562)) (q (w 0xf44b8408b9452 0x1c2c0c8c2d91c0e 0x33ec100808b10ba 0x19ec40186890e02) (w 0x271452f877d03f2 0x22e0588a430e06 0x6ee03182551ef5 0x286451b8c810015)))) (q (q (q (w 0x290c2bc88630f26 0xa4008400b9452 0x27741268b8b004e 0x2c39d832f1886) (w 0x2a6c59287990f92 0x217442d88670fc6 0x11c0dd89ab166e 0x7cc4a7890b1186)) (q (w 0x27144f982d31486 0x2e03080631452 0xd94621827f0639 0x4603189f3065e) (w 0x1e4c50c8c8101cd 0x35c008873b10c6 0x290c030800b12e2 0x28a44e289f305a6))) (q (q (w 0x2e3441f86048017 0xf6437589dd097e 0x15e424380670512 0x460c686850ce2) (w 0x364451b8d370469 0x19cc008873b0476 0x4652f82d30d0a 0x120c6408b6b08a1)) (q (w 0x297c0338d91090a 0x33ec51486850ce2 0x17cc0e68ae683f3 0xa241ec823904fe) (w 0x444b8804703f2 0x19cc521862f0016 0x27cc16986850d56 0x271452f808b0ede))))) (q (q (q (q (w 0x1c0467d8a290e06 0x2a008c2010162 0x2b7c033870119f6 0x18bc52f86710906) (w 0x1b9c5a880b10e06 0x1aac00886e90512 0xc0c0618c148017 0xcec0c689ab12e2)) (q (w 0x5ec0b883b70776 0x13742ad408b86e6 0x28642a7822309e2 0x8ac0c6834512e2) (w 0x5840b283bd1356 0x22c193832f06a2 0x217443387e30f32 0x1c040968cfb166a))) (q (q (w 0x19c42548adf001e 0x290c4a7890b0ce6 0xa0c13986e70162 0x297c5a889f305a6) (w 0x2c5308703138a 0x44374828900ce 0x1c744ee41f98d56 0x7fc0a581f883ff)) (q (w 0x1aac373800b14c2 0x1c0467d400b8022 0x224a0a5ca5f0e16 0x15c444b8b190bd2) (w 0x93c1db857906e6 0x363c00789ab0676 0x1174236846f026a 0x2984401867b0cda)))) (q (q (q (w 0x219c3cc885d10da 0x7e635586850296 0x15da0ffcf8d0e59 0x3c8c13a820182fe) (w 0x7e40ff833b1356 0x1a1c00882830dc6 0x21b438d8a37026a 0x27cc169814b10ba)) (q (w 0x2c438189c514be 0x200c3428a610cf6 0x2145f7420d8016 0x26ac79183ad0116) (w 0x19e411381ff0676 0x1c6c51b813513e6 0x302a045ca611486 0x227c4d58443065e))) (q (q (w 0x2b7c0fc8d8f03c2 0x834377808b0cda 0x1e643f186870022 0x1c6c51b813510ce) (w 0xb4c0a5885d10da 0x1c0c4e28a5f13e6 0x298433d80b10d56 0x22e00588030d0a)) (q (w 0x74610858d05f5 0x1c044d58cfb049e 0x253c461866d1b1e 0x2a6c40181470da6) (w 0x21b438d8a3710b6 0x297c169814b10ba 0x298433d8a430d56 0x8041d6401d8d0a)))))) (q (q (q (q (q (w 0x7fc19d89ab1e46 0x22c00e8679044e 0x21b438d8a37026a 0x27cc169814b10ba) (w 0x27143558a5f03e6 0x1a1c33d80b10e06 0x2c3428a611006 0x16fc69a85fe803b)) (q (w 0x28dc2ba8577179e 0x28dc7c68a610e36 0x10aa045ca610e36 0x363c194870106e6) (w 0x2d0c3368adf00ee 0x1c6c51b81350116 0x216c4328a9b108a 0x1a244018a430e06))) (q (q (w 0x1a1c1a5868514c2 0x1aac14686ef097e 0x52c0c88a068117 0x297c00e808b0cb2) (w 0x440588703138a 0x1a145308c410016 0x1fc007400b8016 0x32f40ec40118102)) (q (w 0x4200ec2fd18e2 0x194c518401180fa 0x1fe1c7800e80fb 0x20635f86c1001d) (w 0x722045c38f0649 0x16a427940b1848e 0x148450141478192 0x52e69e8a2512da)))) (q (q (q (w 0x6464b585231445 0x10940ecc4030899 0x7041f58e6883c3 0x7fe3bc8f8283f3) (w 0xc92100c2290655 0xd2c193420d869a 0x13bc27984071a1a 0x2fe05f80108447)) (q (w 0xc9c670815900cd 0x28b43908a4c844b 0x30643908fc28457 0xd3466283910456) (w 0x1dac37a8c1b092a 0x25c211ac48103ea 0x33141c882350e42 0x1dac60d8495069a))) (q (q (w 0x26aa11ac48103ea 0x208422c824d8e42 0x26ac37b844e849f 0x8ac127887d019a) (w 0x16d40af83e1051a 0xdcc1c8838b0616 0x306c24a834d198a 0x7d401f876b0dea)) (q (w 0x14a407a84810af2 0xe4468b875f046a 0x306c24a834d198a 0x354c24081f50ed6) (w 0x286c4128962846b 0x19244fc86f71832 0x28ac4db8d171462 0xa341158235133a))))) (q (q (q (q (w 0xe2c1c8815f07c2 0x125466286f50b6a 0xc2c1a68c1b0ed6 0x7d401f85790ebe) (w 0x120468b42358902 0x2e54504424f8de6 0x1bdc4af8da51366 0x28342bc8c190df2)) (q (w 0x36145e38b6884eb 0x282c5068a09194a 0x15e450786f713ea 0x8d44f082751426) (w 0x9d637a8481049e 0x279451588c112c5 0x2a9c02e4283933a 0x267c50e89651ace))) (q (q (w 0x33a45ca899480bb 0x259c4128a1e8563 0x23044f142fb9342 0xbea158c2b11336) (w 0xfc2bc805d0c7e 0xac424081f512d6 0xfc2bc8da500ba 0x93c11a848103ea)) (q (w 0xac637b86f504ea 0x28e450e860713f5 0xbf61d28a5a85f7 0xbf617e871f1621) (w 0x291a18ec85f1445 0xc745b48a2d1b0a 0x20745588b251082 0xbec34f83fd09ca)))) (q (q (q (w 0x1bdc6528c190dee 0x15e437a82b11832 0xac613a824f0902 0x6e303801b0639) (w 0x15e400d86f91361 0x6e1588275049e 0x291c50f829513f9 0x9d4240801b145a)) (q (w 0x264462a89b48037 0x306437c8957135e 0xa5437a801a852b 0x12040fa803f0af2) (w 0xac413a824f046a 0x1bd43038a388037 0x6c407427593f6 0x255a00dc6f70562))) (q (q (w 0x286214ac9911182 0x282c37982b18e42 0x181c51642fb8902 0xc7639089f91436) (w 0x281c51486071499 0x306437a86f3063a 0x12042bc824f0dee 0x20944ad431d85f6)) (q (w 0xcee4f18995135e 0x1cdc37384d51885 0x25a21a2c6850d5a 0x3ecc2ae83450e4a) (w 0x20944b18721089e 0x12040fa8da50af2 0x2e9437989aa868b 0x7d401f834512aa))))))) (q (q (q (q (q (q (w 0x23044b043458902 0xfc19d83451336 0xa542bc848103ea 0x1bdc37c831d0676) (w 0xfc11a824f0036 0xbec240857903ea 0x17460c82748037 0xbec00d89b9143a)) (q (w 0x15e412786f90dee 0x6e24081f5007e 0xb1c55880ab09cd 0x253202ec94f1216) (w 0x116c260849f1586 0x11e41f387a51026 0x2f1c6e840ab8a22 0x322c3c6424f8416))) (q (q (w 0x1594127812b0fa2 0x296c02e83370156 0x1f3c6408721129e 0x14446ee8ced15d6) (w 0x1d4c0ba8ab117e6 0x15e400d81f50ece 0x27ca055c3190902 0x7d43a980ab0e42)) (q (w 0x2ae24082350036 0x2ac095c7211451 0x12040fa801b0ea6 0x296c3f78a068157) (w 0x3440c18c110e42 0x4ac28884ff0c02 0x320405588291082 0x7d43b3875302ea)))) (q (q (q (w 0x2ae24085790036 0x33606686f51459 0xe04066412b90f6 0x2a1c405841c819b) (w 0x95c2ff82310936 0x1e6427e83e50fde 0x22043cd882b108a 0x2fcc066887d10fe)) (q (w 0xe040958ab10fc6 0x28dc16388ad0a22 0x24cc4f28a311436 0x5d464080ab1152) (w 0x6c0fa87670ea6 0x2ae2408579046a 0x1d4c0558393136d 0x2ae24081f50036))) (q (q (w 0x1d4c05582b11415 0x1be424081f50036 0x3363928a0a8157 0xc9a095c4df16b5) (w 0x21c1d681291f52 0x11c2ac812b010a 0x5dc1d64129861e 0x281a0bbc32b064a)) (q (w 0x8aa127c9f90e42 0x4a4333824f05fa 0x8d42bc80cd02ea 0x6c39887530ece) (w 0x1be4055848103ea 0x9344ce40ab8dea 0x6c3a9803f0156 0xa0a055c48103ea))))) (q (q (q (q (w 0x38bc6278c810e42 0xfc2bc8c810156 0x7d400d8753046a 0x36da00dc6f70902) (w 0x154c7d940ab8dee 0x138471740cd8ed2 0x4a651b8a430af6 0x227404284330f71)) (q (w 0x11c6ea8c11002e 0xecc02e41f58ab2 0x1fcc42182b70c02 0x13fc41488311056) (w 0x271416381f501a2 0x2ac60c86f90ece 0x334521857b0252 0x28dc37b8a291356))) (q (q (w 0x13841d886f503a6 0x15340e98c8c80bb 0x277418a86f50e2a 0x113a094c305007e) (w 0x27cc3b586f91832 0x28dc640857b00ba 0x26ac06680ab1486 0x120427086f70252)) (q (w 0xcca02ec39909c2 0x4a44d58fb30ece 0x17450c854d0dea 0xeaa055cdb900bb) (w 0x13ca066c085010e 0x107a094c0c502ca 0x12d433b41f5873a 0x246452f422b8ce6)))) (q (q (q (w 0x6be0d78a06846b 0x3a0c3c085030d 0x41a126c6af0d62 0x30c67c424f8976) (w 0x171c01089aa84af 0x1cda13ac99b190a 0x3c3a079c73901e6 0x155431442838b4e)) (q (w 0x1ef41124295833a 0x1c0c5a74225892a 0x6743bc83e08563 0x2840aa80f685f7) (w 0x5561a9810f0656 0x1bd43b38f490005 0x1c5464180a88007 0xc2da854d0153))) (q (q (w 0xe3b386f310e6 0xc2cb86130151 0x95462182410de2 0x1cd439b816500ce) (w 0xd9a001c6f30ece 0x2a60b282630036 0x306c1468c831ab9 0x1d9c37986f50152)) (q (w 0x1cd42d08c828153 0x2772131c03f0ece 0x2a401f8263191a 0x16ac2d085af091a) (w 0x1cdc00180651fa6 0xe37987670e6a 0x357200dc01b1bf1 0x6c37986f503b6)))))) (q (q (q (q (q (w 0x1e4c34287c70de6 0x6e001869110c6 0x32bc4ea8729145d 0xee075803a807f) (w 0x1942052c0a50021 0x1d9c00d8a930d0a 0x20c36840038006 0x2f5c699401b810a)) (q (w 0x1c42054c7f10b4e 0x16d41af40eb8476 0xf82131c06500c2 0x16ac3d142fd910a) (w 0xc762bd8be6862b 0xcce36186c5001d 0x7ba19dc7251469 0x1c9451b41ef84d6))) (q (q (w 0x294a135c1db14aa 0x9aa19dcc5f0676 0x1c7c4d543458de6 0x1c7c4f9435f9346) (w 0x1c7c218439393d6 0x1c7c1f442d585aa 0xc16a86f50156 0x2ae1a280211b6a)) (q (w 0x58412282a506cd 0xa9e1538a40854b 0x208a16ac4490c79 0x349c5ee84a9008e) (w 0xe960e08212868b 0x2ddc7008ee30559 0xab61828551018e 0x1534138808717dd)))) (q (q (q (w 0xc2c5ba8775051a 0xec60108df08757 0x10da1dac0c71ac9 0x2ac2ce8d1f018a) (w 0x1c435443bd8aa2 0x310c738406f80de 0x28c469f83bd080e 0x15643a98a5b0e42)) (q (w 0x1ce42d888a080e3 0x1c4322828487c3 0x10d437a8a4701ea 0x49402a8c8c80e3) (w 0x275c18385590de6 0x199207ac6f50642 0xc8407a89d70ea6 0x1c8452d40f589f6))) (q (q (w 0x1c40e98a310ea6 0x1c847d941258dea 0x1c40e98a31024a 0x156437a80f5134a) (w 0x2e22038ccc914b2 0x28c207ac0710042 0x1c603880f50e36 0x3d647c84090ce1)) (q (w 0x1bd452380711241 0x3d669380f480e3 0x28c2092c0c71c49 0x1c6c5c982858042) (w 0x167c279432194b2 0x9643a143e5818a 0xa146e043898712 0xa1627d85fb0b82))))) (q (q (q (q (w 0x1674060823901ed 0x36a207bc16310c6 0x1b1a1f3c5151662 0x36a21f4ceb11a56) (w 0x421f5c515165a 0x147421341338266 0x107e2898a6087db 0x3ba00ac0150281)) (q (w 0x5c0a040ef802e 0x51600b81448283 0x4200bc017019d 0x4f400840a18142) (w 0x2e605c8010819f 0x4205dc0bb0021 0x3b400840b7816e 0x4de09b801081db))) (q (q (w 0x42098c1310021 0x1f1405540118182 0x15601080548183 0x145a09ec6ab1121) (w 0x147407e4427826e 0xf1e1e38fd081fb 0x2f220efc2c703bd 0x8477b42c78042)) (q (w 0xf267db83c88857 0x274a216c021085d 0x846fc442f8c82 0x110605380a48863) (w 0x32ec1ee826f0071 0x1f1c0ff819b0976 0x1bc434286910f6e 0xe614684d90836)))) (q (q (q (w 0x16746e787810e69 0x7fe3918e028337 0x27243b686851655 0x190432c89d713a6) (w 0x3ac13b43dd8ca6 0x1ab404b85ad1022 0x8448689db158e 0x27643b4836e81d7)) (q (w 0x3aa1b7cc8307ba 0x3ae1b789dd0eae 0x276c7e880211219 0xfe218803e86df) (w 0x349a075c36f01d6 0xd9c1208213008e 0x34fc68f8733054a 0xf9418783bd0b3a))) (q (q (w 0xc7ed436f8aa2 0x2a421dec94913ba 0x32085c3e10216 0xef21eec5c1157a) (w 0x15fc1ee43bd8de6 0xef637a83bc87bb 0x273202fc5cd00bd 0x33b441c44318e02)) (q (w 0xf4a22cc15109ca 0x10020cec19d0ef2 0x145459a43d38eda 0x116e22486ea8803) (w 0x11763748c3f0da1 0x117e2f485e5001d 0x11e61c7813b064d 0x1de414684d90de1)))))))) (q (q (q (q (q (q (w 0x123e17887aa88fb 0xed20ecc42303b1 0x152438a43b58606 0x9bc71b449f8ee6) (w 0x7e60ee81f88943 0x166c2ba8ec3019d 0x3c8c05e84670d0e 0x128e09d8acc817b)) (q (w 0x15c42ba84b3001d 0x2932251c4a3113e 0x1c2463786410016 0x12ae35586728953) (w 0x2a12257c0b90149 0x952069c0d501a6 0x3ef41ef83a10926 0x2e8a06ac5a70ed2))) (q (q (w 0x1bdc0cf43a18902 0x154c0cfc0490dea 0x33f2258c4d90ee6 0x12e60c480870972) (w 0x1b4436b82370ced 0x33f41d484711fd2 0x21c04185f8846f 0xd046758627046e)) (q (w 0x12e420881150236 0x13643798403080e 0x1bd425885530e2a 0x115a08dc7730dee) (w 0x136408d84f5022a 0x12c42a987730e2a 0xc37983a0822b 0x1b240384115822a)))) (q (q (q (w 0x67c37a81150237 0x11c4469419f8aa6 0x134c3498fc11c8e 0x3545ac4237899a) (w 0x2c3415740d5846e 0x64201829d0162 0x186c7e042378f7a 0x3542d982770816)) (q (w 0x1ef426986f3046e 0x1c746f240d58dea 0xa0410ac3bd042a 0x2c342d3869311a6) (w 0x2c403382af047a 0x643de86f3053a 0x354229843307e2 0x1bd418886f90dee))) (q (q (w 0x13342698553022a 0x3a06ac049033e 0x8de192839f073a 0x20c0508ab50281) (w 0x5dc1958def11a6 0xabc10a83250502 0x184123823d0492 0x3cac10ac6930d36)) (q (w 0x35437a83110df2 0x134c2a981150de6 0x240e940d5833e 0x9de37a86c88013) (w 0x1c608a80d500e2 0xacc08a82771741 0x1b3a06ac1150de6 0x7bc609427798d6))))) (q (q (q (q (w 0x9dc6608ea91d6a 0xa84151801100ce 0x46c18841ef828e 0x3efc1a0840303de) (w 0x45437980d503a6 0x67c26684d30e2a 0x154c37c86f500e2 0x19dc25a847080e3)) (q (w 0x1c4410040d58ce6 0x31c58b87aa822b 0x46e18381d30842 0x288a0cfc40f08a5) (w 0x25ac4f689bf171a 0x9140b0806683df 0x35600c80d48503 0x25f214ec0bb09e9))) (q (q (w 0x11bc05242a38b26 0x4be0b28161025e 0xf82183c6330e69 0x15b2188c307185a) (w 0x3d121cec7d3020e 0xe3473b83a988ce 0x11bc654842a87c3 0xe661cc8c9a87e3)) (q (w 0x102e156804b1735 0x73402088790571 0x33c0e08eb50426 0x358468684f50806) (w 0x18444d5860b06e6 0xb4430e818d13ba 0xf244b8851d01ae 0x29844e286f71452)))) (q (q (q (w 0x2dd44f98a430512 0x840018c9b0a9a 0x2f3c2c983990083 0x167c1d880210df2) (w 0x8415984810dea 0x434043812a8383 0x190429d412b808e 0x249a210c7030573)) (q (w 0x1bcc4a7442b8cb2 0x1ef42a388b88867 0x63c503445388fa 0x63c02e83a0831f) (w 0xec451b44719936 0x27cc0c68a4d07ba 0x13845a48a0712e2 0x15342a88a430a1e))) (q (q (w 0x3a421d8ca6108e2 0xc1eeca4d0a9a 0x11c21d8c4710762 0x9b413843dd87ba) (w 0xf741468adb0756 0x12c64d83b10616 0xec6238854d0aa2 0xec21eec31117b5)) (q (w 0x1d3c6c843b18dea 0x32430880bd1e4a 0x1f2c3f18bd91356 0xb4437b8a2901fa) (w 0x27cc0018a611486 0x13cc0538c9b16ea 0x70437c89c50762 0x4ec5b7832c817b)))))) (q (q (w 0x3bac05d82910452 0xf944018ec3005a 0x70427980bd12e2 0xa2479f402d8762) (w 0x2ec1b4880300ce 0x2dd400182ad07ca 0x1be4020840a817b 0x2712020c6f5060a)) (q (w 0x19a07ec6f903be 0x3f44d580c90082 0x11bc05e8971031a 0xb44ee873308ce) (w 0x290c0e084f3014e 0x326c1d88b7513e6 0xc6da80031746 0x5b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16980582641),(3,30830375736082308503060484),(4,9445872513349649653976),(5,76775940216086230847529086),(6,12618036870511374032969),(7,13825851550),(8,959373385405841557),(9,113262785314974),(10,981874339568910491),(11,954870335467126933),(13,1144045712696983711),(14,959378883769442473),(15,1261091464453488645),(16,2089179),(17,210470662604424519479910858758),(19,11806208974138999431207),(20,11363464596172608692259),(21,1062978719642771663),(22,9372067518257852751998),(23,326709292092714917671011406231817329295380),(28,633901773564549390001686151337),(29,873798943896756375),(30,905329640121639065),(31,1917114),(33,12618009845614806229017),(34,7870268199237872552337504540499990),(36,11275534473),(37,13423018121),(38,41210124826677110246065858751696650388),(42,1121522765751042260),(43,1139541013624791229),(44,6491123774564741343056225133461536),(45,131957099847792),(46,9372085537052864880766),(47,106390158035979637336055839),(51,13691617436),(55,13503521126143666995231),(56,9445854485755054260392),(58,14942214005766452543494),(59,72846303955395498699202713),(60,954862087989067925),(61,1071986469458370723),(62,131956026056794),(63,927847638929727662),(64,131407411994782),(68,1062978720179380399),(69,869298094726267039),(74,2515206976177037316018260806860804),(75,1153060609002922204),(76,11476992165),(77,12618144956902162472982),(78,10256777031044749778965),(79,106663500767381),(80,106663500800149),(81,70730351788226114873680031),(82,873787398487720084),(84,9445872508951267573973),(85,2040042),(86,77380144799410672119652512),(88,130303403532450),(90,139654084771961),(91,873787398689071253),(92,873797844385079445),(93,959373384130699413),(95,959373384130732181),(96,139104932815041),(101,1035933479492067385),(102,1144028117692047546),(103,986394983572717723),(105,14456936645532034035208933836733857796),(106,8707921668563799457955),(110,10256632915856673923090),(111,10256777031044749778962),(112,4685751663766974756696949605548185),(113,873798943896707223),(114,968380583385440407),(115,4464535452037144838166),(116,1008928926440472727),(117,15101018170),(118,968380584794800279),(119,963877534856052887),(120,963870386419859607),(121,77380587516763741741351068),(122,76171182144862936817533125),(123,76472712510875412037148821),(127,1387139475112747028),(128,217894373905014531829954412552),(130,12618117935304666701846),(131,1008928926440472734),(132,8117540287063462060180),(133,1153060608600088757),(134,569513173714973525922396053657),(135,1139513522209980564),(136,140204377497835),(137,72845197092194933510815897),(138,71939757079051679130943642),(141,9187514497031665524889),(142,16644964552),(146,959367338091905177),(147,1153060608667295931),(148,972894630185246873),(149,2676402520824108869725505876921004481817419929),(151,581898014126351560573459841174),(152,873801142919995547),(153,986394981894955163),(155,873801142920011931),(156,127008223477814),(158,1085496718316355740),(159,139654621642872),(160,981891931754954907),(162,981891933634003099),(163,1013428677709832349),(164,6789226077374068842632),(165,1117010368755073113),(166,9298240007367345021140),(167,106389051217824414873919509),(168,12544330956260780974100),(169,131957100601465),(170,9335034388832285180068),(182,1008911882332151963),(183,206722749636664),(186,15034171488),(187,76773873942032803559751850),(194,8633932013241286017178),(195,1144028117692047542),(196,1035945575865442501),(197,96717644530288698296041501),(199,139654688473214),(200,8855401009271846862937),(205,5152358511949659006336762260398284),(206,8892344059559786389657),(207,972888033585070151),(208,2096685877483642310338304965106838032386533840699581841412),(209,77379554481081765521383625),(210,1008911880453079192),(211,1008911880453062808),(213,188030850367495),(214,1342104577746755623),(215,17047289982),(221,1139510222869733529),(222,837761893560393765),(223,130306356609221),(228,94569275629730),(229,1139522868662984858),(231,9298226471827102138524),(233,136904634491092),(235,10847144907794660253730),(236,7969961830874359603395),(237,15705260159),(240,8523368656685273522371),(241,837759151493054619),(242,5192851522472700311601660032172184),(243,8523323606392395554974),(244,93696215424967663082061846),(245,1053937981793280162),(246,138553901514879),(247,767595367802183902929842208827),(248,1035927981531652258),(250,1058448729051619482),(252,1040426633021120648),(255,131953878622329),(256,1058449279075770522),(259,819747499278868537),(260,55617229322867031479206024),(261,846827761556519607416551563295),(262,1139516821349032106),(266,345768760524454977894249222448466793767080),(267,64382716246792943017574548),(268,8855256909476933795897),(273,4462664967283055132442980735418520),(274,1067474620675244219),(277,129758144356522),(278,1067474072463122637),(279,16107765881),(280,96725429056287803458363437),(282,139654621610110),(283,927844889882189994),(293,76169411041232688092758165),(294,132507192090782),(295,1076483471210889374),(296,11437553318590417379366),(297,1148557009039925468),(298,139101912670389),(299,66801121355909952204644488),(300,1396176911138742319),(301,93695846661227923003342903),(303,7139962842307603423298379156488278),(304,1035951067718426709),(305,76473450430195000831123629),(306,9335119983615631859861),(307,1121528813467279513),(308,616563661100745935929900343489),(309,17047568602),(312,5050889509319422138379444520599721),(314,963869282814124084),(315,76775645059171101783130275),(316,11216124826914795126824),(317,1153054011731828909),(318,8043645207329901330495),(319,1144019870952112191),(320,112162870960277),(321,9335137998564702724284),(322,1080925489730412631),(325,623993719557077371455807324316),(327,864788446912544936),(329,314470019017590707026997551159),(330,77379554481075717200683161),(334,7969952814328316182681),(335,11437553330685716389913),(337,1013430326977323167),(338,864795044787560597),(339,628949710548714122194229330044),(344,12282298489),(345,139654688800894),(348,569488990955352643348222689308),(349,959366237774971033),(350,9150269673678358126647),(351,767590531287221683572158758999),(352,138555109982332),(355,72544257098552912425738442),(356,9150395774467387613225),(362,1085494517078212766),(365,1693419986250817561),(366,8634085138375918829601),(368,810737553594581141),(373,7084306412612870471737),(374,614082641869839596455638401188),(377,1693419986183716889),(379,138553901178982),(381,72846082535912671599263897),(382,77380587593311189900656816),(387,1153060608600146107),(390,945858734197319567749109768286),(392,1153060608600088763),(394,1139534415615500477),(398,1531277205727518793),(399,846779545894019226),(400,16913399920),(401,9298167940976811278509),(409,140203773485214),(410,11363460092572981239833),(413,16913350874),(414,9335138000213634621628),(415,8744747601617900372123),(416,1121520016971964564),(417,8892393622246639657129),(418,8634049115629234233497),(421,112163139592379),(428,8523328119890110873736),(429,8523265057948710543496),(431,139653681676340),(437,71636714043979869497786549),(438,76171108344352201986490524),(439,5132066190059984538305297040875673),(444,299610809168213917073624465439),(445,126456723087424),(449,14093884486097931083823),(451,11363487116369903132708),(452,115463853326531619587547183),(457,139653681774656),(458,100064014868534),(459,6789212563826609037448),(460,139654688350334),(461,8456454161),(462,8265132257350786859210),(464,139654890201300),(466,6789194547778630738056),(467,1144019871287689398),(468,8670956114575267184827),(469,616566986126437288467179774121),(471,1058467421688979645),(474,4543794605697329718690700487499912),(478,16711630906),(479,13872496532316513378359),(480,76473450488745644479127733),(482,633898146676410091568448938175),(483,9372081029057204691157),(484,41377109999040112410042352507618140313),(485,1085498367852109997),(487,1121520016770474165),(489,1139543212648308949),(490,139104932831451),(491,1139543212648046780),(492,1139541563380555949),(494,9445872513349985198293),(495,1153060607929000124),(496,8707921669112817213615),(498,986407079945412761),(499,4464526444837890195512),(500,8670974128423617978522),(501,4464535452037144952888),(502,29319845736439719253172249),(503,170436516577287),(504,72544257098546863836528835),(507,36573585103541738058194973),(509,1148557008301629613),(512,13872496526818955239479),(516,130305551278274),(518,11437274093764252966934),(520,9187564039926101622920),(522,9298122893429356421191),(524,12885426235),(525,8892402623947866644649),(526,12027736546106405347394),(527,9372081002115880681535),(528,453122627262526897507705012252),(531,8633950029289935356063),(533,13422764049),(534,4665496491867018454036535141982382),(535,126456320434234),(536,127006075961402),(537,16711139345),(539,1139539913106489500),(540,1139534415078301844),(542,1139534415078531225),(543,109964048670784),(544,873787398487719957),(545,5030535291636561755099159722246308),(546,139654890193016),(547,767592344675951105515920867415),(548,132507192058014),(549,7859218307790176329881),(551,42207329826767848812338004704327565365),(553,596755108872124920433382596768),(554,8301940162808614428822),(556,3791291395703702687276300729927334575166504964),(557,8892393620047616409758),(558,633902075796053851399305691310),(559,122610245099694),(560,15033917536),(564,139651399532665),(572,986394433884217503),(574,8892393616748611903657),(575,1139543212715417813),(583,959370087005331609),(588,1121528812863496376),(591,1121528813467639992),(592,131405465510039),(593,990912327162749082),(595,1540292101362344015),(596,1144046812274868345),(597,1085497268340842666),(598,1004421478052601992),(599,7158151941202637955222),(609,3791545958151199986923238489114099800038572036),(610,11437274093764252966950),(612,12396716465226540220488),(643,1004422027338637506),(664,1117015866313211993),(669,569483248557709473859642834972),(670,990910129817165977),(671,176479737151544),(672,4464548966684787482649),(674,36573585103541738058252313),(704,12544195846072802320452),(722,123709890928812),(731,112161730027669),(753,16644964520),(759,1144037465621479638),(771,3800452668132514504777),(772,1157548814259364036),(784,1153060607593291963),(792,9445872493556225515707),(805,28413003779749664155688985),(833,139104127639708),(842,1071985916682657962),(867,1071985917487964323),(904,1071985916615409820),(921,8117553799512148492474),(962,58337681405927365620785305),(964,102266125508775),(966,14794631044877875544068),(967,15089787958356128956422),(968,1139534415213011092),(970,3481957),(972,3547457),(973,3449143),(975,11275329595),(976,139104395944129),(977,139101912703165),(978,14315015698961427202052),(979,14499483139698522718212),(980,14610163604140780027908),(981,959370087072440473),(982,14942204997467551956996),(984,14351918195407746891782),(985,579387977797812130688010534940),(986,139104395894977),(987,139104396091548),(989,7416419876731041923225),(990,15906611389),(992,3186967),(998,3514649),(1001,120960977551519),(1004,3186987),(1005,11437373172956055117849),(1006,1724175665335251888982071854546948),(1009,3416373),(1010,3449141),(1016,1153060609002741948),(1017,3547447),(1025,132507057873052),(1028,3187015),(1032,139103322218668),(1034,1053963273782206618),(1035,8670969634170376511647),(1040,3449173),(1043,1544801198547673143),(1045,3449175),(1054,1677910021),(1058,3514721),(1060,3416421),(1062,3481959),(1063,3416427),(1073,139103053717676),(1083,3383679),(1093,8781708647608557986005),(1096,1085498367852232860),(1100,819721658540924933),(1101,8892402629444485013660),(1103,103366643802266),(1107,106389051217824416216391709),(1115,128657222787158),(1118,9335137998563561709737),(1131,1058466322244468931),(1134,96718234826097957422948393),(1136,581899828622128851009372848280),(1138,1058466873409659034),(1144,9298240007917838893258),(1146,1117015867252736089),(1148,76171182144862936817508547),(1150,9372022455321329320094),(1160,131956429430987),(1164,139653412798585),(1190,12986944727088997507152),(1192,76170997605355808047456415),(1193,756688308402659385),(1209,819754099503210553),(1215,117659019452502),(1227,7379517383580169338937),(1228,7822239241349198676025),(1275,900819993112813625),(1329,1117015867253227609),(1330,16108011641),(1332,136355549855864),(1333,16644964582),(1336,1008923977697927257),(1338,864791195288543289),(1341,131956428709984),(1342,13872816334623797616728),(1343,140754468577483),(1345,14462598659850004201478),(1348,986402131136774339),(1349,869299194237984922),(1353,1153060609002799291),(1356,12544200349672429494301),(1357,3383607),(1358,139104395993275),(1360,1062978719374139562),(1362,16912957567),(1364,169328549208069),(1365,1148557008972775612),(1366,93698023647239650167676965),(1367,9445872497405590020283),(1368,3416405),(1370,71637525768281353465749659),(1373,1071985918763294925),(1375,131956832206944),(1376,8523224523902394065032),(1379,2089200),(1384,4464508415594027458580),(1385,4464526445387645911060),(1386,13135221312145821564964),(1390,1058467972921188506),(1392,4464508415594027458596),(1396,2548021),(1398,1067465274222354596),(1399,990910679573176515),(1400,1058466323385409690),(1401,9445881516151260635312),(1402,1139515171880214682),(1404,118761551593629),(1405,9371950397727291392174),(1406,112162871140533),(1407,918837140670292132),(1408,3449209),(1409,990910679573176521),(1410,1013428677710029001),(1412,72846562218810382696652936),(1417,1531290399934160969),(1418,9445872508949925273776),(1421,1139540462862295221),(1424,1121502422638174372),(1425,126457259958374),(1426,3383639),(1427,28413151358217949832331284),(1428,15436677241),(1435,13872496532316647596085),(1438,2089160),(1446,1153060607593291933),(1447,15436415097),(1448,9445818464107209695401),(1449,126455917781044),(1451,131956832125014),(1453,69521204585165703364550792),(1454,8523224525002375504008),(1455,8523265057399021838472),(1456,8523188488507969790088),(1457,60755311630180695435149465),(1458,8892389111500925165755),(1459,819754098429468729),(1466,1121528812863496361),(1467,990910679572979865),(1469,9187451432341821792308),(1474,131956831617048),(1475,140754468823221),(1478,11437373174605591011353),(1483,16913219711),(1484,36573252940546272940818452),(1485,8892159405376853581960),(1486,1148557009375559868),(1489,17047716058),(1490,4685909891719199383577),(1491,136352864600167),(1493,986405430141468826),(1494,1022609203096682760757489131647),(1500,3088727),(1501,1139541563380416668),(1502,106115020071065),(1503,9372026958920352137279),(1510,103915929772194),(1511,121510733455532),(1512,14462751801482010001480),(1514,1085494517682479270),(1516,11363757335096391540756),(1518,128656686538949),(1519,9335034398176925941915),(1520,17113743446),(1521,569500778867573644611941629976),(1522,7084401006900703273116),(1524,131954818097255),(1526,11437274092115052650534),(1528,1148557008301629628),(1531,106398090135931332913127456),(1532,38387859321730061505667097),(1533,131955757621334),(1534,1148557009375428795),(1535,128657827389637),(1536,131957302050973),(1537,126458065264724),(1546,60755311598650549368701076),(1548,1153058407294771353),(1551,1062978717293699247),(1552,1396146674501820463),(1554,9335110967620284145837),(1555,12618144953603694714950),(1558,1139532216055341243),(1559,626468994619286449688080244892),(1560,67103500542409781271888052),(1561,16107864148),(1565,96717644530288698296016921),(1569,139101912670395),(1570,128657088569428),(1571,1153054010724966576),(1572,77378373745326615895974041),(1579,1148557009039925461),(1580,76775645059171102991573206),(1585,122609439637699),(1591,139649252049017),(1596,2292152470062705267505270049783812),(1597,1153060609002799285),(1600,1144037465285902431),(1603,119858042708058),(1605,1531277205526192205),(1606,17047437371),(1607,17047437498),(1608,1139543212849717450),(1609,846777897163497635),(1611,139104395993269),(1612,17047027838),(1613,139654688211070),(1614,16710942774),(1615,136904298733721),(1617,8117526769666905809044),(1620,1040442578087477443),(1621,1148557009375371445),(1624,633893310309008307953239031960),(1625,864791194214801465),(1626,131956832157786),(1628,8670969634721742938284),(1629,9445737374571684036767),(1630,112163139592373),(1631,96717644530287048760139807),(1632,1071986469458256035),(1633,76473450412163558012264601),(1637,995399983871516829),(1638,1693419986855043128),(1639,36573400640615595303673875),(1640,117661368910023),(1641,13423149177),(1642,27808540860932401333182484),(1645,131957099798634),(1646,17047027771),(1647,1053964920901877919),(1649,9298240007367009075354),(1651,140754468700221),(1653,1013427025690697876),(1655,16710811655),(1656,16643334151),(1657,16643334161),(1661,9372063005311704744025),(1665,4464548966684518973457),(1666,119861196669018),(1667,9371954915614596522074),(1668,1135043460975624316),(1669,1080983765457256489),(1670,98966449619093),(1671,12986944728738331992096),(1672,138549740404857),(1673,96717644530288698228908057),(1674,106389641527148872808988749),(1678,15502852103),(1679,1139531116745236628),(1680,990910129817329860),(1681,12617996333166656823363),(1683,13624737989),(1684,96717644530288697490612249),(1686,1013430327178862740),(1689,1139534415280119956),(1695,1139531116745236676),(1696,990910129817362633),(1698,9371954865034578108441),(1701,1116998272919437369),(1703,15033426016),(1704,15033409632),(1705,15033172059),(1706,918833841128644764),(1707,7890624882221308542132586534797318),(1708,104466155413658),(1710,139653413142654),(1720,1004406083547381919),(1721,6936804533563641110676),(1722,12618117935304666701894),(1724,11437553318590484504614),(1725,66498779274552056322916405),(1727,117659959255191),(1728,1071986469458370735),(1729,1387144423116546093),(1731,1720506457818644542),(1733,544982288182976537),(1741,14647174204573161676866),(1743,986391134141128853),(1745,138554572243065),(1748,1693419986183954488),(1749,138555110064252),(1750,9372063005311704694879),(1752,4464508430438373982230),(1753,8154005864518749978644),(1754,17047716074),(1759,128658296528998),(1761,9372081019710214209631),(1763,1121499673456353443),(1764,62644615939866587940555991799411753020),(1765,959372836119945369),(1766,16913350783),(1771,1117015867253129305),(1773,9371810764144247578657),(1774,12544222867670566346781),(1777,129758144225455),(1780,139654083887225),(1782,8633941017688607113279),(1783,860290344910356643),(1787,139654621692030),(1792,846776247090618516),(1794,136355549495354),(1795,9371765743541136859193),(1796,837768498012176421),(1800,139654621249656),(1805,918837140468826260),(1807,9298167937122211668057),(1809,873803341943267476),(1812,824258248953856148),(1813,121508182917277),(1814,123709890977964),(1816,139650460352638),(1823,927846539149631651),(1824,1062978718233223341),(1826,1121502422705283220),(1829,1139532216458059970),(1831,122608030015637),(1839,131956831944768),(1840,131953609990198),(1842,138553901154425),(1847,126456320483430),(1848,131953878622320),(1851,129758144315567),(1853,136355549462582),(1854,614076294640320205283031974036),(1856,8855301946572114747451),(1862,1117010369560379481),(1865,1058469622255935695),(1866,5152326322788185503389830497353930),(1867,846777347407683748),(1869,9371810779537410564153),(1870,8265105217605241397306),(1872,990910679572783257),(1874,1013430876733087897),(1875,113811936993429),(1879,977384485380456601),(1880,1058450378587398298),(1881,8486367065098930667583),(1882,842268249215500451),(1889,1062978719441445059),(1890,136354878521464),(1891,9372062987717371166783),(1895,1013432526403297454),(1897,7527140881267734954138),(1903,9298023808193998921884),(1904,8633923006041897058458),(1906,8228243272802927886523),(1907,614085967448978315447620894901),(1908,1085497268340744399),(1919,999919528095088794),(1929,1058458075168858268),(1930,8670956115124821655739),(1931,14315177848892333588552),(1932,1139540462862434485),(1933,72846488485888830205403332),(1935,1441187619047669777),(1939,9150512907099087233144),(1942,8892389092256921264297),(1947,8670965130571285889173),(1949,1071985918628880557),(1950,77379554359467530467483801),(1951,71335294173751263377039523),(1953,842274297536159913),(1954,8670956115125022998715),(1955,102266662019124),(1956,1153060609002791125),(1960,990909029500231833),(1965,1058448727910678691),(1966,11437526295343385714710),(1973,126456052408487),(1976,8855500134100294574284),(1984,846827760376045096232773419095),(1989,9298122900026426335321),(1991,1085496717511090332),(1998,76171182144862937220243660),(1999,1071985918628978861),(2000,846777347407716521),(2002,8633941017688204460089),(2003,131954281226304),(2008,76171182144862937354559690),(2011,1121528811856863385),(2015,1121520016971964612),(2024,17047716026),(2025,1153054010590732464),(2041,1062978718233215141),(2044,77380440019376194557911200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2176902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xacc01680030741 0x2ec1d28066805b 0x10618783e5008e 0x15243b983990e29) (w 0x1741d082b3005a 0x128a016cc9b031e 0x1694581405d826a 0x151c58240bd80ce)) (q (w 0x297c2548df681fb 0x3904716418f805a 0xcaa0e0c46f1d86 0xa4667181df8442) (w 0xbea156c02d1bed 0x1e8c1eb42b385fe 0x974241828f05a3 0x19c437486e704f6))) (q (q (w 0x97635586850ce6 0x40a13dc6f519e5 0x100c277410381ae 0x9ec322853a851f) (w 0x144036804f00a6 0x14ea13dc06900d6 0x71c67542fb8c7e 0x250a15dc0c70576)) (q (w 0x144210430f8ca6 0x1ac0348053009e 0xf4215436980da 0x246a1ccc27b1226) (w 0x243c16c83a186d2 0x2d7415c43998732 0x14432c8927008e 0x1ac0348053009e)))) (q (q (q (w 0x244c14682c500da 0x243c166891b04f6 0xc3c1cc891705c6 0x248c16983a085c7) (w 0x193429d42e385c6 0x17042e3839a8733 0xe86171870a8737 0xe6c1d2c2e31a05)) (q (w 0x14ec32389428763 0x49c11287388817 0x252a093c771069a 0x248c09384218e2e) (w 0x49e1b4891b0702 0xe6c49787010571 0x14409389370c06 0x14c047804f0126))) (q (q (w 0x2114036806b00d2 0x23404781028127 0x2361b4891b05c6 0x40e4a786fb0571) (w 0x14c02780510126 0x24e036806b00d2 0x24e04988650741 0x14c02780510205)) (q (w 0x40e036806b00d2 0x148c6bf8455121d 0xda413d891309f6 0x11f41128222824f) (w 0x14ec31f8943033a 0xc9c093892f0e02 0x248c07e801d0696 0xda448d81030702))))) (q (q (q (q (w 0x9ec48980930a1e 0x1a4035806d009e 0x250a07ec05100a6 0x1c0429d863f0226) (w 0x146c487892f0612 0x248c07e89370a66 0xda448d81030702 0x13c13d89130126)) (q (w 0x14c034806b00da 0x67420540fd80a2 0x24dc497890f0e02 0x24ac29385150a5a) (w 0x1a4029804f00a2 0x9ec489806d00d6 0x24c08183811246 0x14ea089c3691236))) (q (q (w 0x243c380819d17d2 0x147c29a8937125e 0x44c07e89270a5e 0x24c08183811246) (w 0x1a4029804f00a2 0x9ec489806d00d6 0xe62049c3691236 0x14fc78f40fd8e02)) (q (w 0x1c5c4a7410385c6 0xe941cd892f0dfa 0x188411287368227 0x1dc4914127869a) (w 0x1e6404683bb121e 0x1c2c43288670f9a 0x244c1718091011e 0x2a74210408d84f6)))) (q (q (q (w 0x23428d8937033b 0x253c049842b17aa 0xc3c380892f0df6 0x13c02982b8811b) (w 0x1a4035805100da 0x1eea046c08d0127 0x6744a142238612 0x24bc28d89370ca6)) (q (w 0x24c37d8701129e 0x13c02880fc8127 0x1b4035806900a6 0x11243bc83c481fb) (w 0x252c0898936833b 0x197c4a187a1033a 0x3f438387211266 0xe3c00783690e12))) (q (q (w 0x248c1c8894f071a 0xe9207ec3730206 0x1e8449b89330b86 0x253c38b894b153a) (w 0xdcc08189230722 0x1eca089c08d0126 0x10a431e86bf0e3e 0x44c4a186471276)) (q (w 0x3c4a780fd124e 0x248c1c6838f0722 0x2341b980930206 0x1a4029804f00a2) (w 0x253a046c06d00d6 0x23448f86fb0e46 0xe434787a2811b 0x23415c403988fa)))))) (q (q (q (q (q (w 0x144036804f00a6 0x88a046c06900d6 0x146c1d84093851a 0x23c1c083ba81fb) (w 0xda448d82e30122 0x24612d8742811f 0x253c3cd87fd011d 0xb8c48f86fb17da)) (q (w 0x2340e683691236 0xe449186411276 0x9ec4898659124e 0x2a7432989430eda) (w 0x23621086531286 0x24ec04686fb129d 0x1c04497408d8c82 0x24dc320893b01fa))) (q (q (w 0x1bd44a3408d811a 0x14c17d408f811a 0x1ac028806d009e 0x23c001894300d2) (w 0x10cc210808d128e 0x2f32027c08d128e 0xf44108821303ba 0x1a145a8825c80a3)) (q (w 0x262a029c6ab0ede 0x14c5248645117a 0x1e8c342800309aa 0x1ae0018ec480d3) (w 0x14c03580690e6d 0x5da034c6850ede 0x1ae0418085046e 0x4dc096846500cd)))) (q (q (q (w 0x442036c2290442 0x1a0c33887370ea6 0xc9c192806d025a 0x9d44cf406d8746) (w 0x23e09980a4811b 0x141207ec63f11fd 0x23cc2e38033006e 0x18d2081c0211216)) (q (w 0x44601a80370d42 0x23fc0018717120d 0x40c416884d0222 0x32c2081c0211216) (w 0x3fe40d1815b04d2 0x164c1a0854909b2 0x402088c77303a6 0x233408888e30a42))) (q (q (w 0x13ec01a80310066 0x127c1628341014e 0xc60e986f911b2 0x237c1f78ae917b1) (w 0xc47528c9f11aa 0x127c48382c50df2 0xd0405385930006 0x1da4004403183a6)) (q (w 0x3f2004c1d30a92 0xc631781030062 0xc407ec6411205 0xc439088ee8063) (w 0xc4379890a8063 0x8a41b6403181fa 0xc467741018e22 0x40e16688d88063))))) (q (q (q (q (w 0x23da018c03101f9 0x23da07ec0310dea 0x23da089c0310df6 0x238a096c0310e06) (w 0x3f448181338cb2 0x67607e8cf0826f 0x14540d541a391a2 0x6ae07e890311d6)) (q (w 0xb4c0e9c70311b1 0xc447b80fd1206 0x23545af81028423 0x84446f803d051a) (w 0x1c0402388eb1b52 0x234447380fd1206 0x4cc01888f7033a 0x23fa081c0fd1206))) (q (q (w 0x240c08181338ca6 0x1c040d5410381fa 0xc447b885b164a 0x40e08181ab91ce) (w 0x6ac38582d903a5 0x2334296803111ee 0x239c07e89030206 0x3f432989028207)) (q (w 0x4a431883668357 0x169c5f8843d09de 0x4a62a5875707f6 0x23bc483876d1e91) (w 0x2cdc39088f30e2e 0x1fcc433810311d6 0x3f448182d307de 0x242c380812d11b2)))) (q (q (q (w 0x23dc0d588ff0226 0x146c6d841138062 0x3f44818033006e 0xc447b8d1d006f) (w 0x6ac15d88f28357 0xb4c081811311aa 0x3f4481812d11b2 0x219c1798d1c8227)) (q (w 0x233401888f70fe6 0x240c09688d905a6 0x1bec48541ab81fa 0xcc0d581e90702) (w 0x44c01888f7006a 0x3f4481812d11b2 0x189a019c19d11a2 0x11240ca84531976))) (q (q (w 0xa343bc84d90836 0xcc46f803111ee 0x4cc09b81030a8e 0xd60d180fd1206) (w 0x347401a803711e5 0x74a01ac03111ee 0xc447b88d5059a 0xc601a80fd1206)) (q (w 0xb64468803d1199 0xc409688d905ae 0xcc46f8137006a 0x13d2018c0fd1206) (w 0x31c6e58cbd080e 0x1c744bb40338a9e 0xf41ae898d068e 0x31bc1318b96806b))))))) (q (q (q (q (q (q (w 0x194c4c486fb0566 0x263c38f8986806f 0x261401b80211542 0x724058823f0c82) (w 0xcc17f82a90132 0xaac05c803d006a 0x2d3a019c03505fe 0x1c5c4c74037807a)) (q (w 0x1c844c740b18042 0x2c207ec03d0df6 0x3f44c040b1807a 0xde01e80370162) (w 0x1e845ce805304d5 0x194c5a789890d1e 0x71401e8bbd00ce 0xdc4c682ff0552))) (q (q (w 0x196c01e80350066 0xd638b83948067 0x76a01bc72913b9 0x190c17b4053970e) (w 0x2c438b8a048163 0xc379802d0163 0x40e2c9805481fb 0x1dcc1338fb700e1)) (q (w 0x3f637a80fc80e3 0xa34358854d04e1 0x44e1d58b750616 0x4b637987170059) (w 0x3272099cc2500cd 0x4b44e180031cc2 0xf5402e412d8df2 0x1a3419f405d86ae)))) (q (q (q (w 0x34fc69382c70aea 0x2ac2ce83dd0e1a 0x1bdc37a80550006 0x3e742368e94826f) (w 0x3d141c6838f001e 0x65637986f70dea 0x1b1c27b8a890141 0xe7462c84b70926)) (q (w 0x119c5d58cb9058e 0x154379819500ca 0x3f440cac6f70dea 0x68e39183bc833b) (w 0x1bcc01686f50161 0xfc406740b1826e 0x13b41958247038a 0x6547228099179e))) (q (q (w 0x126406083471642 0x1bd402a854d0602 0x2c40558fd10dee 0x2c0a09bc6f30182) (w 0x7409b41958b36 0x154058854d032a 0x67200ec6f70dea 0x1bdc02a80ab0226)) (q (w 0x4de37980c10dea 0x1e6c7cf887d1b0d 0xdcc1c687db001e 0xef41a584791e2a) (w 0xa1c0958b850e46 0x2afc2e38137179e 0x1be40898b7b16ae 0x2ac09686f3005a))))) (q (q (q (q (w 0x154058854d032a 0x7600e86f70dea 0x1bcc00e81ed0059 0x4ca00ec6f50182) (w 0x1bdc37a805500ba 0xb40f681a300bb 0x15340ca80ab0de6 0x1bdc37a80550162)) (q (w 0x44e38b82a68183 0x74060802d0792 0x1bdc37980550162 0x2e12095c6f50df2) (w 0x397c5ab8c19174a 0xb40958abf0efe 0x1bd4058812d0de6 0x4ae060801d0dee))) (q (q (w 0x34342b885bf005d 0x347c02e80a706de 0x30409580030b3a 0x2ac379802d0df2) (w 0x154058854d032a 0xbe00e86f70dea 0x167478c82651a3d 0x1be408d811280bb)) (q (w 0x2ac0ca805d005a 0x153401786f3003a 0x1bdc37a80550162 0xbe1268890803b) (w 0x238469381470fa6 0x6242a480490822 0x1547df81031d26 0x3f202ec6f70dea)))) (q (q (q (w 0x238202ec05d00e2 0x99c24f8111060a 0x1bd402a854900ba 0x9dc050405d8dee) (w 0x19cc233824b0502 0xb1c6f18c1f07c2 0xd0400486f31d86 0xa8c007822700ba)) (q (w 0x1bdc0818e9300aa 0x9bc47840718dea 0x9241488f15156a 0x367c038849300ce) (w 0xef4151800f044e 0x24379802d0f3e 0x3a4c02a8fbf0682 0x17437a86f70206))) (q (q (w 0xc0410a40a1803a 0x19c12482470552 0x1bcc37c86f50926 0x71413b8cc08163) (w 0xb1c008846700ce 0x2840a380b11d86 0x3efc1a080090de6 0x40c74980550a92)) (q (w 0x7402e86f50dee 0x2bfc13b836c8143 0x4423381c31b8e 0x1bcc76182c7079e) (w 0x40c74983410012 0x1542a4814700ba 0x2c618286f70dea 0x2c42498d5515d9)))))) (q (q (q (q (q (w 0x15247df8147060a 0x2c637b86f500aa 0x10468684a31549 0x40c01680f511f2) (w 0x28405883410a92 0x1a6c12182490de6 0x1bdc02a8fbf0926 0x7402e86f50012)) (q (w 0x9bc78a87328083 0x92402086cf0cd6 0x2437984930d36 0x3a4c02a85491f7e) (w 0x17437a86f70206 0x1c40d14009803a 0xb405080b10012 0x26055801d0de6))) (q (q (w 0x1e9a00ec04f0f49 0x13c3d44041809e 0x17602787ac80ab 0x1d2038c04f0f19) (w 0x1e3a03ac031009e 0x1ec2050c031009e 0x2a0a055c04f0062 0x31e2058c031009e)) (q (w 0xc46ab40c18062 0x13c01140f5809e 0x13c04a40238062 0x3f602784c2812b) (w 0x40e018804f0341 0x446018804f0fb9 0x44e027803108b1 0xc6018804f01a5)))) (q (q (q (w 0x62a027c22d00cd 0x111c50f40d38672 0x4ae15f8a1c8237 0xb437a87211969) (w 0x2e8c00186f30012 0x49a001c6f30012 0x2702093c7590722 0x4b64b9898b0592)) (q (w 0x36b42e080211465 0x15d2099ca3f144a 0x4bc0334137819e 0xc9c6ac84671d62) (w 0x334c09f41478276 0x4642a78117041e 0x205427784f705c2 0x36d209fc0210276))) (q (q (w 0x4ec0bf813f15ea 0x109c0d881b30042 0x11cc031813b065a 0x28c0bf8ee50fa6) (w 0x1f4a051c009010a 0x5fc0be8ee5028e 0x1c5c6fb413f8146 0x8438382a70956)) (q (w 0x342438b8d5c8313 0x1c0421681f10886 0x29427580bb0312 0x914151817b0106) (w 0x242ce834f0482 0xe3c03587bd073e 0x8842b880211ab2 0x28c09d813f1dfe))))) (q (q (q (q (w 0x8d438b82c08313 0x19cc0c481b50c6e 0x1ac12287bd0012 0x35641c780a30442) (w 0x15c42ce8eff0042 0xc4a004c13b027e 0x28e09181210406 0x29444d182cd1379)) (q (w 0x6260108db4827f 0x88472082491ae1 0x205c23787d3179e 0x6560c4818b8012) (w 0x6542ce8cdf0ae1 0x62c00480190276 0x25611980948013 0x3c6a0c5cf471355))) (q (q (w 0x6562d7868f080e 0x288a022c0f50089 0x3a8434140f5850a 0x44279419d8e5e) (w 0x68e1818d728343 0x1cea0d5c1c31c51 0x19419141b39886 0x218c39881a2836b)) (q (w 0x14e40ec41a3818e 0x766348828283a7 0x29a20f4c3c10505 0x20c08341ed8df6) (w 0x19045164203810e 0xc37d8a330423 0x1cac5d1871b042b 0x10940fc829c8447)))) (q (q (q (w 0x12340338641143e 0x13bc57c844b08ae 0x289a112c97f008e 0x286c27985b10e36) (w 0xf1a116c3e5018a 0x2bca0dac1b50042 0x286c3908a290eaa 0x100c0da86911c96)) (q (w 0x19c1448641143e 0x2ea0dac407045a 0x19c0da84f303f2 0x11c2018407045a) (w 0x8945fd8641143e 0x2640bb41b592fe 0xc0c12b83b483f3 0x143c0da4225808e))) (q (q (w 0x1c2447a8a6314e2 0x8b66a88e1e836b 0x5d211bc1b50a36 0x1c2453182370b3a) (w 0x5d211bc1b50a36 0x2d6a0bac1b50a36 0x66c7c784ab0db2 0x1a0c10f8cc10e6a)) (q (w 0x66e010806100ca 0xd141ce84ad0ad9 0x347c20180bb0336 0x23d402381751a7e) (w 0x29c43848a63046e 0x8dc27941758a1e 0x260c0ba822c8337 0x66a0bac1b50a36)))))))) (q (q (q (q (q (q (q (w 0x101c03380c50a1e 0x23d4531817514e2 0x135453d419b8e12 0x13c4062806708ae) (w 0x8dc47a80470336 0x29c43848a631306 0x5d40da851b0a1e 0x87c06a41758cb6)) (q (w 0x3562d788630b3a 0x16746218bdf063d 0x6420cdc5af10c6 0xf7c0ba41918ca6) (w 0xc7c0a98bde836b 0x11c5b041538176 0x29ac6f4879f045b 0x90c12381531c0a))) (q (q (w 0x30040c886970176 0x6d43b68bf10e12 0x54e201849302ea 0x54c34180c50321) (w 0x13bc0ba81b50eda 0x54e0ba85a70a1e 0x6d60ba85a70e75 0x52c06287b70239)) (q (w 0x54e38481b502a6 0x169c0b08249009d 0x27b416989be809f 0x3d607a8a3c836b) (w 0x3a11bc0ab1e2d 0xffc2c0423f88da 0x95e0ad81a68487 0x312211fc23f0ce9)))) (q (q (q (w 0x1d43ef425b8612 0xc32c8a3280eb 0x7541be82b484bb 0x98e4a982ea83ab) (w 0x1a14339831b0e6d 0x99e6168bfc84cb 0x29744e182db12dd 0xc32089c084d3)) (q (w 0x19644e042719376 0x19644d842758006 0x99e13387f084ef 0x19a13dc0031cf5) (w 0x13bc2798407017e 0x32045e78c30817f 0x5ac07342818b7e 0x8420b5c0db056e))) (q (q (w 0x190451942838e02 0xa2651682858006 0x28cc32087031459 0x1f451942918006) (w 0x1bfc4db429d8006 0xc6410a8c8e8547 0xace1bf80b0854f 0xf42a782251ea1)) (q (w 0xae657781a0844b 0x1f203fc38d00fd 0x12ec00742bf8da6 0x28d2163c26f02fe) (w 0x2a744e742c98446 0xb4c09c42d7854e 0x34ca09cc0031466 0x2fc462b8547009e))))) (q (q (q (q (w 0x4e609c8210809f 0x2fa0d0c28f0341 0xb5c51a40bf851e 0x28cc15f8a310446) (w 0x1c040ba42238006 0x66e2d8819a851f 0x188215fc35d07ad 0x1dbc1a680f31996)) (q (w 0x88c39189cf0f6a 0xa1451686fb146e 0x112413281da81e7 0xa743b780f3071e) (w 0x1bec51b8723139e 0x2e8a079c285145a 0x3cc16441db8df6 0x2cdc1418a1a81e7))) (q (q (w 0x88c51580f313ca 0x2242132c0031466 0x2e74621835714fe 0xa1635687550d0a) (w 0x99a164ca7f0ce1 0x32ac14e42678eaa 0xb6e655807c85af 0x1f2171c0c71c01)) (q (w 0x5d2175c7390eaa 0x88c0018a330506 0x84439581da8507 0x2f420edc0031466) (w 0x1a1413542118082 0xa740ed8a351956 0x2c6c16b8c8e853b 0xa760ed8a35053a)))) (q (q (q (w 0x28cc0ed82db1469 0x71c64342db8006 0x28cc16d8c8f021e 0x28d414e88630006) (w 0x8840aa42db83b6 0x218c647826b01ee 0xb6c0ed8a35053a 0x5560ed8a3505ae)) (q (w 0x279456982d30545 0x554505852701e6 0xc51982231456 0x2e1c3aa8a30853b) (w 0xd4c4e7803f11ba 0x1e640ed8a35065e 0x88c51583bf10ce 0x55450580f313ca))) (q (q (w 0x342a151c0031466 0x260415187390eaa 0xa742bc81db146a 0x28cc37f89b7014e) (w 0x2d8c4b142a38006 0xee41db818d04e6 0x2fb41ba82a3039a 0x273c19782a1054a)) (q (w 0x2a6c1698b1b0e76 0x27e4433879910b6 0x28d414e857907fa 0x217455884e903b6) (w 0x279437f89b7077e 0x88c515852701e6 0x282c05380031466 0x1a2c01f42a182aa)))))) (q (q (q (q (q (w 0xbac151c35304aa 0xa742bc80031466 0xa840ed8a35014e 0x15e409c8ad2853b) (w 0x14c3c086851636 0xa7451b8c8f04d6 0x28d407989e5014e 0x554505852703b6)) (q (w 0xc51982231456 0x34a404a83b88273 0x1504302874108f6 0x26044b1818d015e) (w 0xa5c45482ef05e2 0x21944228ad3191a 0x2ac427288670f32 0xaac1628ccd10ba))) (q (q (w 0x15e44f2813906a6 0x14c3c086851636 0x323c13580f3146e 0x282c29381db146a) (w 0x28cc1118a2b02aa 0x2240fc40958006 0x28cc4c0864f145a 0x9ac3428c8f0006)) (q (w 0x7e607981db146a 0xeec2e582330421 0x2c4c64586050772 0x258c0c680af0a82) (w 0x25413e81f91c02 0x2b4c55888450f32 0x15e442e886510ce 0x1a141628b1b199a)))) (q (q (q (w 0x43c3c082ab0da6 0x323c135805306a6 0x3cc4f288a9146e 0x282c29381db146a) (w 0x28cc1118a2b02aa 0x14e10a81390006 0x34c14d8741029d 0xa4413e40958672)) (q (w 0x2be0798215146e 0x84c61082f9136d 0x2bc1db827304f2 0x6dc0c68963008e) (w 0x88c515829900b2 0x28cc07989e505be 0x2a6c42e87e30006 0x994433879910b6))) (q (q (w 0x26043698053133a 0xe240ea8d06815f 0x3cc4f282df0446 0x2a6c43b80031466) (w 0x14c4ce826510b6 0xe0a069c215146e 0x1c0c3828a2d1902 0x3cc4f280d3136e)) (q (w 0x99442d88770446 0x85451b8053133a 0x1a946828a1a81a7 0x28ac2e58743094e) (w 0x216c59288770446 0x28dc029899d04ca 0x17c055410f842a 0x1b4c069810f0422))))) (q (q (q (q (w 0x28dc04a88a9003a 0x21144338799042a 0x99442e87e310ca 0x28cc029899d05be) (w 0x28ac07989e50006 0x2fdc50d405f8446 0x9f41d980ab0e0a 0x2bc069805f070a)) (q (w 0x7402e865b0fbe 0x25442d8b251152 0x219c3cc8215146e 0x21743f18865108a) (w 0x14c4ce82df04ca 0x3cc4f280031466 0x9744fc82231456 0x17e16f8d8280bb))) (q (q (w 0x9ac34284ab0511 0x8840ed8a35042a 0x310c505873b10c6 0x1a1402e84771916) (w 0x88c51582a7139e 0x17c10a826b1562 0x28d4132885d0fc6 0x2794029899d03b6)) (q (w 0x1f40018a3301e6 0x14e14180031466 0x1c2a02ec863017d 0xb452f407d851e) (w 0x2be1de89d8805b 0xdc205fcafd06d5 0xd2c0ef40d382ca 0x23f2079c59b179e)))) (q (q (q (w 0x10c4ad410f8666 0x6c40f5404393c6 0x53e01082148273 0xb4320807d1499) (w 0x29408b855e80fb 0x105446b844d08a2 0x18d20aac003081e 0x21340e686710d3a)) (q (w 0x13f4162882d0586 0x1244246815507d6 0x289c3e9880300ce 0x117c0ba8147025e) (w 0x35642df85dd02fa 0x254450b83271d62 0x20c1cf80090276 0xc3818a4b14ba))) (q (q (w 0x51e22f8b64825f 0xc52e87031cc9 0xb6460a896e82ab 0x6fc62383e70786) (w 0x2bec631828d07ea 0x289c52e8f15014a 0x15dc2bc8fd1028e 0x5544e1808708da)) (q (w 0x57c0b181651dd2 0x29846e688e51f1e 0x57e0018a171746 0x26a432c803d1409) (w 0x34407880e7059a 0x285c78a815f15f6 0x3e3c55d888b02ca 0x2142df8a2711ca))))))) (q (q (q (q (q (q (w 0x21c0a3846d0aee 0x270c5d18a5d1fa2 0xc5308dcd02aa 0x373452e86af1a22) (w 0x2b4201ec00314c2 0x2bf44f889a905be 0x128c053832f0696 0x15d4233846f014a)) (q (w 0xc0108fd114ba 0xb340aa89c2828f 0x5560018a5d1352 0xba44f8838b1515) (w 0x55405c896f04d2 0x21747c58fd115a6 0x289c05381511562 0x5460018a1714ba))) (q (q (w 0x1fc16385d90515 0x54456e80171516 0x5e0108fd102c6 0xf42ec814d0055) (w 0xfaa015cadd0042 0xebc1f9840f02aa 0xac03f83271516 0x2942378add0b7e)) (q (w 0x285c0108fd114ba 0x5360018147144e 0x534196822708bd 0x51c015807f15ba) (w 0x3b4a0a6c0211fa2 0x57e1138e77092a 0x5520a6c14d0149 0x2b4c578807f1516)))) (q (q (q (w 0x3f4452e8a17002e 0xc05385790042 0x3f440a380f3029a 0x57c00940178042) (w 0x2b74015817d00fe 0x51e0108fd108de 0x289c4e182cd01cd 0x25bc2df845f01c6)) (q (w 0x89c2438d8b0aee 0xcb47a289a9065e 0x34452e8a8b064e 0x53600180211fa2) (w 0x197c4d480331409 0x29642df80e7059a 0x270c0788577144e 0xe3c2368af1007a))) (q (q (w 0x51c0a6807f0716 0x3440108fd114ba 0xea2019c003142e 0x3c6472857500fe) (w 0x5c07880f30065 0x36aa00bc0211fa2 0x4d409d802f0006 0x11bc0108fd1005f)) (q (w 0x1ef4087832881e3 0x89c0fa8e770cf2 0x5c56e85e908be 0x640108fd101e2) (w 0x9bc19440f188de 0x3b3c0e082210492 0x41a079c24f1c5a 0x3cec4458e2d0056))))) (q (q (q (q (w 0x640108fd101e6 0x11c117402b95ba 0x270c08f898d025e 0xa4c05382c505ce) (w 0x1a742078b2707d6 0x1ef41d7867107e6 0x29042a0832712de 0x17740b9817d142e)) (q (w 0x16fc015800902fe 0x297400b8add13e2 0x15e40108fd114c2 0x3c4513846f0032) (w 0x3f44237802f0006 0xf4007402b8042 0x5940ac889f0402 0x3604007402f9fa2))) (q (q (w 0x226c40180cf007a 0x847e8802b005e 0x1ef40448a64805f 0x3f4452e800f113e) (w 0xbe0018021005e 0x270a01ec0bb02a1 0x34407184ff104e 0x15044b7803d014a)) (q (w 0x289c2df85d91482 0xbc2368af10aee 0x15e452e801713e2 0xbe00180210056) (w 0x3f4401782290229 0x15044b7402f8042 0x27c457880e31b86 0x23c019800f030e)))) (q (q (q (w 0x227c78a82011482 0x5942cc81630b3e 0x15e452e802f00c6 0xc0108fd10056) (w 0x33c2b586c6805f 0xac0108fd1005e 0x29741268da2805f 0xc0108fd10276)) (q (w 0xcc4488fb08067 0x847e881350ad6 0x35c413780128067 0x88472082490652) (w 0x149c50b40138976 0x29747168bcf1482 0x4c79d403d8006 0x2b742ba802b007a))) (q (q (w 0x4e0108fd108de 0x88419582490ced 0x23e38b818e8057 0x117c07480a502a2) (w 0x2f3c163832d044e 0xfa409b85791c5a 0x847e8802b0976 0x2a6c556402b8aee)) (q (w 0x100428a885b15c2 0x286451489f31356 0x352c38b8035005a 0x5bc05140358006) (w 0x362c3f9896f10ce 0x26a450b89c31af2 0x352c52e8a6113e2 0x8d2051c003039a)))))) (q (q (q (q (q (w 0x28c38b80350e02 0x847e880791d6a 0x840c740358006 0x7c42218d0880f3) (w 0x33542958a050e02 0x29744d48a1702a2 0x29405380790e2e 0x34c76f8241006a)) (q (w 0x352c2b8857902ca 0x3c0048171073e 0x1284163832f15fa 0xcac6f1837300fe) (w 0x11b4337866b065a 0x847e8802b08ce 0xc6c33940098006 0xae0b0824b039e))) (q (q (w 0x4841028f5b0149 0x143c4c6896f0246 0x3440fb818301f2 0xedc1dc870b039a) (w 0x1fec42e82b51eba 0xa6c3f087e31536 0xc52e80211fa2 0x3e2c6968e1e806b)) (q (w 0x143c07d896f01ca 0x1ff443383b90e16 0x344206879b0fe6 0xc01a8a5d014a) (w 0x37bc57d8570806b 0x28e0108fd11d62 0x1c041fa8af91f15 0x19043ca8a4b0c5a)))) (q (q (q (w 0xe1c57087e70a1e 0x59433d80a3036e 0xac01a810100f6 0x847e8841f1386) (w 0x26a452e832f0012 0x38fa015c00313e2 0xd63638eb108da 0x289c4728523005d)) (q (w 0xec076896f001e 0xd40fa8a5d01c6 0xc0108fd10012 0xc6c1cf823e8077) (w 0x2940b0824b039e 0xac0fa80350076 0xae00480211fa2 0x1b1c09b803d002d))) (q (q (w 0x3f441a4834b08ce 0x110200bc0090042 0x15dc0178ad302fa 0x4dc50b8579007a) (w 0xd442338bab0202 0x3f44015834f15fa 0x8400b8a5d0012 0xec257402b8006)) (q (w 0x25bc4d489c3006a 0xac17482df05a6 0x3f4452e801713e2 0x23c00180090042) (w 0x1c5c03c40178042 0x15dc79b80a48057 0xba01ac17f02f6 0x3c5788a630056))))) (q (q (q (q (w 0x128c7168bcf006a 0xc9c19582010442 0x3f440048017113e 0x4a004c0030042) (w 0x260108009011e 0xcc76188031b45 0x2409a871714ba 0x63c00180211fa2)) (q (w 0x194c19040138042 0x3f44004813b049a 0xc22240178042 0xeb200bc021002e) (w 0x2ad4236807f1c7e 0x5c33c869500f6 0x4ec00980cf0452 0x260108fd10012))) (q (q (w 0x24029871b0581 0x28442a40138006 0x2e8c37d8012802f 0x62419d40098012) (w 0xc2f140098012 0x860018ba68027 0x32cc4e082bd13dd 0xb2412a402b8006)) (q (w 0x1a143aa86ad0e6e 0xd9c11d8bba805f 0xbc14286ad02ca 0x1e8a017c755012e) (w 0x1a145ce802f0592 0xbe00486ad0eaa 0x2922019c00314d5 0xc38340358006)))) (q (q (q (w 0xf6001896c8077 0x285203cc003134d 0xc531408f8006 0x2860018a24812f) (w 0x280a051c0030ac1 0xc52e40d38006 0x3a60018a5681cb 0x2942076c0031381)) (q (w 0xc3c040f18006 0x3e600189ee81e7 0x28fa07dc0031175 0xc4c541018006) (w 0x4560018316821f 0x14c2090c00311e9 0xc6eb41238006 0x4de0018cfa825f))) (q (q (w 0x3a320a3c00305d9 0xc534414d8006 0x5560018ee682a3 0x1320afc0031d8d) (w 0xc793404d8006 0x596001844282c7 0x4720a5c0030295 0xc005411d8006)) (q (w 0x5be0018e108017 0x7b20b8c0031cf9 0xc09941738006 0x4b6001812c8267) (w 0x4fa0bec0031a95 0x1c0c0be40038006 0x2e1c00440cb8196 0x5fe1518008827f))))))))) (q (q (q (q (q (q (q (q (w 0xb20c3ce9b0059 0x266404741899c0e 0x6de4cb80d28363 0x2a0dfcfa501e1) (w 0x16bc6a0400b805e 0x6d60da80e88383 0xe20e7c89901f5 0xbbc0a440398ee2)) (q (w 0x9601281108293 0x1aa018c83d0061 0x151c05e406b8116 0x2f6601808e8117) (w 0x113a054c76d0151 0xf340284111829a 0x536233805280a3 0x14a0eac46f00a5))) (q (q (w 0x11b402941db8bca 0x7b62cb805283d7 0x14a0f8c5d700a5 0x177402941f78bb2) (w 0x8162f4805283f3 0x14a108c5a100a5 0x1674029421588c6 0x4ee09d80528447)) (q (w 0x14a09ac13500a5 0x168c02942278ad6 0x8be2b380528453 0x14a067c0cf00a5) (w 0x15b402942338ae2 0x14e2ba8052846b 0x50a11fc5630bdd 0x158c23a41438ac6)))) (q (q (q (w 0x5062b181408483 0x51200ac5630029 0xaec11241458ac6 0x926090825e844b) (w 0x43a054c54b0151 0x81e10380ed059e 0x92e37d8b5300f1 0x3c212ec53909e5)) (q (w 0x43a12fc14f0e4a 0x1c1405042658c8a 0x9ae1a9848e84d3 0x8ca139c6430069) (w 0x3c20c2c1850406 0x1c0413942798e3e 0x153c581427d81a6 0xa1613c802c8507))) (q (q (w 0x2ffc5ee8ea70465 0x8d472780528513 0x9ce13980d28517 0x97c147c71f0059) (w 0x8443d1429181e2 0x3a149c7370e6a 0x4ca0edc20503b6 0x191401a42058e02)) (q (w 0xa7608787030533 0x20e041813900d5 0x4e6195889f0271 0x17fa150c21100cd) (w 0x8a415042a38992 0xa9619880ae8543 0x2c6a153c2cb0079 0x33c11942bb83da))))) (q (q (q (q (w 0xb060f68234857b 0x14a10cc6530431 0x116c08642c7826a 0xb261468087099e) (w 0x2c24267807704e1 0x1ad403b4271808e 0x24c146826d021a 0xa3413883968127)) (q (w 0x2d9c04982c5008e 0x8640be812d01da 0x53411a410d81da 0x43413a81b684db) (w 0x6de0f58670821b 0x14a12dc36104b5 0x8040b380b703aa 0x15c0cb8229026a))) (q (q (w 0x1c8407880af0d06 0x624004871f0e46 0x15e563817d0432 0x4345b382a700f1) (w 0x1edc3b7825a816f 0x15c0048197851a 0x15e0be812d016e 0x19a049c09316a1)) (q (w 0x19c41e5825b829a 0x4341668b5284e3 0x1cf41438810821b 0xb2213ac7711e7a) (w 0x5f44fb8077010a 0x4b40868057016e 0x96c33840778432 0x4362df8234810b)))) (q (q (q (w 0x3b4a0dbc6bf036d 0x884720807f044e 0xa5426987a28433 0x96e3b88275062a) (w 0x15c39e834d007d 0x1e24107427582fa 0x9d4107cff30cee 0x1cf41a68047058a)) (q (w 0x15c08e825b1222 0x1940be812d016e 0x54603b815084eb 0x53214ac7270005) (w 0x2bc24b82950e52 0x5f402b873d069a 0xfa13ac27500ee 0x15c02382c5041e))) (q (q (w 0x9d4242812d016e 0x1cf41a68065023a 0x2ba107c17d00ae 0xd340c482758e46) (w 0x30540bd83db0df6 0x3c5938193014e 0x2840998097081e 0x1c041ad845106b2)) (q (w 0x123424881b102a2 0xb1410785790b5e 0x15c08e825b008e 0x1dc0be812d016e) (w 0x624390821082f7 0x64e0be817b0eb2 0xa0d8cf6b0411 0x14421b82098e3e)))))) (q (q (q (q (q (w 0x1d640c48063008e 0x4b40a8817d02f6 0x14605b811d0326 0x3dc400780e10f09) (w 0x386023835b036e 0x6c40a8c22b0431 0x82479f80e102de 0x96c0238077058a)) (q (w 0x1e8c05b8057023a 0x8a403382870e7e 0x1c840be812d00a2 0x2de03b81730312) (w 0xca070c7210445 0x2dc39d412d8e02 0x15c0be80510f46 0x75433840518012))) (q (q (w 0x1a4392800280af 0x5f4028871b01ca 0x8240c4400380ee 0x22001c003029e) (w 0x5f4028800300d2 0x226c067400380ee 0x42028c13500ae 0x35ec1af40779926)) (q (w 0x7fc0658aaf060e 0x1ce439a832f02fe 0x2de111873f01e6 0x1c62c880711069) (w 0x7fc09a843719b5 0x1c8411182330e3e 0x12cc03f81ca81cb 0x10dc3458135058e)))) (q (q (q (w 0x32a20b9c2230e76 0x5cc66d417b8806 0x2dc38f80e503fe 0xd340ff40e58e42) (w 0x2de39080b701ca 0x8401a803904c9 0x58439d4021806a 0x1a5c033886309e6)) (q (w 0x3961be82b2806b 0x5ce1038a7501f1 0x9da0bec43f01f1 0xd4c3d5417f85a6) (w 0x64e0bf843e8313 0xb14015818904e9 0xac0b982250326 0x5cc112817e8313))) (q (q (w 0x5cc112817d0056 0x32ac08e417d8056 0x8940c4802d02ff 0xae0be802b02e6) (w 0x183412786710509 0x14c11a873502f2 0x13dc12a8d270926 0x13ec16282ab09e6)) (q (w 0xcfc58d41738446 0x349c14580531e86 0x31c11180a302aa 0x1014304823482ab) (w 0x1ce403b80670912 0x88c1a98f430576 0x53412a417d8192 0xa2c38f80f1086e))))) (q (q (q (q (w 0xb94087815502fa 0x5cc06480c7007a 0x13ec07c82c50446 0x5560168721005a) (w 0x9a20b9c3631f41 0x5560bf802b02aa 0xaac27b840704a9 0x64e38180328313)) (q (w 0xd4c14541b19956 0xa12103c73914fe 0x81c0798195029a 0x32404580670e42) (w 0x218c0d8802d0312 0x55401582c502e6 0x95443181088313 0x31c247854f048a))) (q (q (w 0x43c172803d024a 0x3e401581550312 0x19c0e382628213 0x123c15582a90192) (w 0x42401582c504aa 0x18c045811c82ab 0x19664b815500ca 0x4220c4c4071945)) (q (w 0x16bc063818919a6 0x41c11a420782aa 0x1bfc71180cd0286 0x5b408f81fd0586) (w 0x121420280e3014a 0x14f410381c309ee 0x494063826b091e 0x194031802b058a)))) (q (q (q (w 0x13ca052c1550b5e 0x52415c40cd8146 0x12e2d7804b0146 0xdea071c64117c5) (w 0x98c0f980e305d2 0x18c0d3829709c2 0x5540258703086a 0x424052826300ca)) (q (w 0x1edc079402b8056 0x257417489de8097 0x55401581c10cb2 0x3aba015c109014a) (w 0x102400c81bb0392 0x660638b7709ee 0x53a031c3ed17c1 0x9d2032c02d0e4a))) (q (q (w 0x3dc0b840a59636 0x1cc44318f2d028e 0x38e34280d50216 0xa4434280e10149) (w 0x28a052ccab005a 0xcfc27b86fd0806 0x59c70d81c30262 0x2fc0d280c9022a)) (q (w 0x1b421b868d0d16 0x192a036c3531636 0xf405081210266 0x3e403680af0dfa) (w 0xa4408580f301da 0x15e4031406d814a 0x3b407c803d00da 0x42c079814f0202))))))) (q (q (q (q (q (q (w 0x472031c0a50522 0x68c009406d9ea2 0xa44085806300da 0x349c11a4063814a) (w 0x1c8469984f70c1a 0x1b63ab802d0b4e 0x1c84052c14d0515 0x32421b835304aa)) (q (w 0x1d5c01685a700da 0x1b6148810b00c6 0xabc15581c30229 0x22a05fc4370192) (w 0x2fc07bc36306ca 0x169c03685470342 0x18c21e829100c6 0x3c4655828e80c7))) (q (q (w 0x2fe079873880db 0x1b6031806d0362 0x1b4083c353007d 0x5f2084cc9700db) (w 0x1dc77080830282 0x5cc74b81c30556 0x3a5a03bcbf105de 0x68432b810f0386)) (q (w 0x47e074811d0a8e 0xd9404581090239 0x18c084811f06c6 0x325c08e406d80da) (w 0x3c439282228213 0x38439d406d80da 0x47e6558685005a 0x49608586ff01e5)))) (q (q (q (w 0xaac1778663021d 0x4942d384370192 0x1b4069811f01d2 0x3e8414e40d380c6) (w 0x3cc342873b10c6 0x1bfc031806d0216 0x6ac009411f80c6 0x151c21b81a10192)) (q (w 0x34c08f85a707a6 0x622036c06d00c6 0xd4c0b740d3818e 0x18e031806d0dfe) (w 0x13bc06485370095 0x1c84163406d89ee 0x349c3808919007e 0x1cec079806d0f6e))) (q (q (w 0x472036c0630e72 0x62036c06d03d2 0x1edc06480cd0d22 0x1b439d873901e6) (w 0x1b60f789d68033 0x2c8a00cc1090031 0x62066c6410e06 0x1a1408e401982fe)) (q (w 0x11a200cc0190e76 0x170c514411f8e42 0x47c11141258b82 0x5c200cc0630032) (w 0x4c670d811f838e 0x4c208fc11f055d 0x4c62d788630336 0x47e15781c5023d))))) (q (q (q (q (w 0x3a00cc17f0031 0x22445dd846b0436 0x5140c04133849a 0x69c07180ef074e) (w 0x16c408580f30266 0x169c111823f10c6 0x1c846ed860081c7 0x21c0f3803281df)) (q (w 0x71410e806b02ee 0x151c0d080c90116 0x4ce2d38a9d0032 0x2a7409980770025) (w 0xa2427740778192 0x194c03641338516 0x5063908de880db 0x151c03180770266))) (q (q (w 0x22c0ec80190b4e 0x90203bc0190192 0x22e0f0817b099e 0x1cea05bc0b70559) (w 0x18c05b81438f6e 0x1c8415640b78192 0x44045803a828b 0x13ac2d780190336)) (q (w 0x1dc05b8223028a 0x4ac09280ee8117 0x2dc2bc82230116 0x216c4328a9b108a) (w 0x18c53e80770242 0x64a045c0770242 0x3be064808b0286 0x50e50e81250491)))) (q (q (q (w 0x21140a1819f184d 0x48442d8865164a 0x3e840248c6f0e16 0x88c43184ed09d6) (w 0x48404580ef0af2 0x64031802b00ee 0xc7c03580148093 0x7a40964015843a)) (q (w 0x12c39d40778092 0x1dc05b404b8e72 0x133c12083f280ef 0x66c008842303a6) (w 0xfc27682230382 0x640248077025a 0x169c2a384f28093 0x14c5ff823280ef))) (q (q (w 0x2de03b80be8117 0x4540fd863d0075 0x13dc21d82af0556 0xbbc158403b89e6) (w 0x18c19e803b0556 0x97400c8049016e 0x271201dc0490032 0x50c4f9897107da)) (q (w 0x2a6c42287210256 0x4c4385885b10ca 0x88c2bc80630056 0x1c8463740b78242) (w 0x1dc03180b71f42 0x218c11180190092 0x1c1408f40b78076 0x12401d8863016e)))))) (q (q (q (q (q (w 0xec7a880188077 0x2de3908c988093 0xec17180490446 0xec6558ac68077) (w 0x6403b80f28077 0x32439d86850216 0xea024c03b086e 0x259a024c0491556)) (q (w 0x19044f48a3917f2 0x18c0718701031e 0x4411185a70af2 0x124085872f01aa) (w 0x78401940778076 0x4403b8cab1ee2 0x169c2d7801909d6 0x124085872f01aa))) (q (q (w 0x124431811f0076 0x218c7d08b4e8023 0x18c02480110e06 0x3cc2558b4e8023) (w 0x18c02485a70e5e 0x31c15780990216 0x6600882e30076 0xb8c00c8cab0025)) (q (w 0x2e3451440118022 0x3dc084401993ba 0x4cc279403b8022 0x1de3808b288093) (w 0x271204cc1070021 0x664f989710032 0x78c0ed834302e1 0x13cc0bc848b0146)))) (q (q (q (w 0xa2c11a805309ee 0xd4c2d78365029a 0x3cc00882550d16 0x2fe01d80990216) (w 0x216c54d87210031 0x1c840c740198e16 0x2fe04c80bf018f 0x65409080190299)) (q (w 0xec07980bf0382 0x18c01580990216 0x66008825506a6 0x32ac00880f70239) (w 0x3a044eb40bf8032 0x5fc00c40c98ca6 0x25ac2a28a2281ab 0x10a071c653147a))) (q (q (w 0x26bc4f3870b1772 0x32407140438242 0x2fc06a81c10086 0xac00c814f1956) (w 0x9541a9832f00c6 0x1c8c4b840198022 0x294279404392b2 0xee2052c5af0092)) (q (w 0x1e6402187211a8a 0x104c01840bf90ce 0x17046ba81051a46 0x281c5148a4306ee) (w 0x2fc021872113ba 0xc642d8b250246 0xc4064c419138d 0xae40d480a50e16))))) (q (q (q (q (w 0xcbc031802b0146 0x4412a85af06a6 0x64382803b0246 0xa2c0a6803e8063) (w 0x101c2d7835309ee 0x29600882550062 0x6345fb82370c05 0x1b4c1bb8379024a)) (q (w 0x3cc4ee8a291486 0x10c01f810b0e42 0x219405f8b25108a 0x18c015870b10b6) (w 0x10d423b8353065e 0x95401881c10242 0x324052803b0022 0x640d8801106a6))) (q (q (w 0x5e412686708033 0x16bc0a6823500a6 0x42c07980c70d16 0x4412a803b0132) (w 0x16bc00c80d302fe 0x8ca008c01104aa 0x169c3c881f11a1a 0xae54e803e8033)) (q (w 0xee08e803187a6 0x34cc021cd0d0115 0x29f2031c5a709de 0x50403140998322) (w 0x18e01d85470022 0x10dc100806100b9 0xd54170805c80c3 0x176686806102c2)))) (q (q (q (w 0x151c2d3806d09e6 0x216c54d80630076 0x18609680110132 0x29c02e82a50535) (w 0x1f8c38f80f11a66 0x151c2d3829f0fda 0x6201ec079007a 0xb401e80a10e42)) (q (w 0xc03080f901da 0x13ca00cc03b0022 0x1364658862902b6 0xec2a380190eda) (w 0x349c33b40198b4e 0x47405480188077 0x2f74086830c807b 0x216c043887703ce))) (q (q (w 0x1c2c0358177002a 0x54c123823d0176 0x310c01a84030e76 0x10e414184ef018a) (w 0x642a580030b4e 0x12200ac011007a 0x152c2d380150e42 0x6740d940158032)) (q (w 0x4a01ac3110506 0x2ec5f28033045a 0x19c2018437048a 0x10e414184ef018a) (w 0xd42a585a70022 0x642a585a7002a 0xa1400acde9007a 0x169c01a82748093)))))))) (q (q (q (q (q (q (w 0xb401e80190a96 0x560968049002a 0x18a40cc87b708fd 0xf400a876d09b2) (w 0x562d380190a96 0x6600a804f0239 0x2a6c32086fb0235 0xc0a5870b10b6)) (q (w 0x1bf400c8a9d0022 0xf4c094825f002a 0x2b201ac0150032 0x1edc0ae80350a8e) (w 0x2fc412987570032 0x14a00ac5a7002a 0x5840ab84f71a4e 0xc40c980148033))) (q (q (w 0x13bc06280a2802b 0xc609a808b09ee 0x28c686808b09dd 0x2eb40ee863c806b) (w 0x334410a80bb007b 0xe5c37286db092e 0x32c385885b19a6 0x13bc08c8117025e)) (q (w 0xf46694049806a 0x4bc065870b10b6 0x80c007824f096e 0x30bc11a813b0176) (w 0xd40248d270116 0x4743db8a930022 0xc40258c4306aa 0xf40264035802a)))) (q (q (q (w 0x141c12780cd1afe 0x8d40b6813b019e 0x28c693808b185e 0x12c01a84f309ee) (w 0x216c08e80310f6e 0x5409780cb0e16 0xa1423487210022 0x14409d824c8063)) (q (w 0xf60a68053006b 0xf2024c4650ce1 0x2ec27b404d8e42 0x1ec0248f811a4e) (w 0x29343558703027a 0x281c5148125001a 0x216c592804d1486 0xf409780cb0e16))) (q (q (w 0x34390802c801b 0x1cec6218357007a 0x5400880310d0a 0x360d780e1023a) (w 0x32c5cc4031807e 0x337470480af1326 0x28c08b81190426 0xec27b84ef014e)) (q (w 0xd9c5f2823b048a 0x1a1439d832f0032 0x47400a812f0022 0x660188223001a) (w 0x3400c80370e42 0x18046878070801b 0x9f403b800c8033 0x101c140400d801a))))) (q (q (q (q (w 0x4d402583551886 0x88c00885bf0466 0xde01e8c428063 0x1cea01dc0151a9d) (w 0xc440798685006e 0x441af40378446 0xc9a024c015006e 0x136111804b026a)) (q (w 0x13dc68682e10309 0x310c1ab84070506 0xdc1118011009a 0x310c062804a809b) (w 0x12e2a7828309e6 0xb74027c3370031 0x1c7c6e48393012a 0xec00f804d06e6))) (q (q (w 0x1f3442287990092 0x217443288670fc6 0x1cac0ba80310e16 0xdc00880cb09c2) (w 0x5400682230096 0x348402184f2803f 0xdc025801f0a72 0x3400a80110446)) (q (w 0xda00fc2790e42 0x7e00a801f0e42 0xdcc1fb804f1875 0x12c4b8818d009a) (w 0x138439582230062 0x27cc46180111356 0xb400a81751486 0x1c0c48c40319452)))) (q (q (q (w 0x63c52a4037938a 0x211400680310e4a 0x1f4433879910ca 0x4400a801f030e) (w 0xc438089188063 0x3a7200fc01f005a 0x85c4ac40318e46 0x60c0c681bd014e)) (q (w 0x34400c8ae10536 0x13fc04a805f065e 0x1a144e689c70e76 0x2aa40ff8d4f0e46) (w 0x88c01f80310316 0x7c00684e10e56 0x216c592885d0fc6 0x219c3cc8865108a))) (q (q (w 0x5406581750e16 0x274a018c7210022 0x7c39186410e02 0x7c13a40318062) (w 0x171403a40318062 0xcd400c805906ee 0x153c4b8818d1a26 0x1384395822309e6)) (q (w 0x1ca465f83311186 0x7cc5218a29026e 0x211415686d31c62 0x17c433879910ca) (w 0x1f8c14d80a7005a 0xcc400a807d10ba 0x61c4d589dd13e6 0x1ca411140198022)))))) (q (q (q (q (w 0x29c00c853909e6 0x1f442e87e30536 0x27744f98331002a 0xc400881871356) (w 0x2b1a006c00d003e 0x32008c00d04ce 0xbc01940158df6 0x44006803f0033)) (q (w 0x5c354400d802a 0x560b582590023 0x19c15e81350401 0xb040a681d51886) (w 0x1a0c042401783da 0x174c06d80e6803f 0xee39180ea8063 0x1afc007813b0465))) (q (q (w 0xf6400b40438d82 0x3a00bc1ed0086 0x1b0435f804303f2 0x2ac1be80dc8087) (w 0x4d444f40498f82 0xf6400f800f06ae 0x5c02181f903ee 0x2d4142401783da)) (q (w 0x12e381827a8087 0x10c39080170065 0x12741f540178076 0x5c156404d8936) (w 0x19047594017953a 0x1463208dbe809f 0x63a02cc017007d 0x5e02c80170076)))) (q (q (w 0x10ba01dc5851531 0xd4c39b40598e46 0x742c38d1480bb 0x5c53d4061914e) (w 0x129454d801480c7 0x6d41df83eb10b6 0x3d45118703137e 0x10c3178667002e)) (w 0x1c04031800d1426 0xd7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,12215287865),(3,30830375736082308503060484),(4,252),(5,1085496718316085374),(6,16980287680),(7,13825851550),(8,33854018603831621241389086),(9,1966248),(10,421970241827304671885168372638911010635831),(11,17047724257),(12,17114685670),(13,1144045712696983711),(14,1747438439814627332),(15,9335124487212507562074),(16,9335137995266167677048),(17,3136257270044453732370),(18,3136257265096450080786),(19,11806208974138999431207),(20,11363464596172608692259),(21,139104396067041),(22,17046683768),(23,17114734827),(24,38387859276690214592372767),(25,1966310),(26,8892393622245230207066),(27,139646433435702),(28,9335137992515777994921),(29,12544195846072802123805),(30,72846488553451071154380890),(31,1917114),(32,1769956437951479812),(33,17047617770),(34,3456996636646288197883287512002318699426160662),(36,963140927015868811993476685842),(37,16108019766),(38,4464503925739973369912),(39,8486367065098930823231),(40,128658296529017),(41,120959836307546),(42,1783467236833591300),(43,1071986469458436186),(44,126456320483449),(45,131957099847792),(46,1153060608666984629),(47,1387175210046103597),(48,64474697483552674021829718098949013508),(49,1144053409680138336),(50,8456700011),(51,13691617436),(52,1139543212648046712),(53,5152358509531475127499161504440385),(55,13503521126143666995231),(60,12080578612),(61,1071986469458370723),(63,113262651236539),(64,131407411994782),(65,9371999935123900637343),(68,1062978720179380399),(70,1008923976355536948),(71,14228062292),(72,7748648029806490263139349709652023),(73,633898146602515014587224760473),(75,123159665344601),(77,12618144956902162472982),(78,10256777031044749778965),(79,106663500767381),(80,14362280022),(85,213860246470686),(87,12483231802),(88,215509513912350),(91,17047027803),(92,873797844385079445),(94,15436775508),(96,279803768318201326599764410372),(99,17047576667),(101,105565196853305),(111,10256777031044749778962),(114,1765453939245310007),(115,4464535452037144838166),(116,16107110512),(118,12214796342),(120,15704457322),(121,1157564758318907584),(122,1080987070233444447),(124,12885884992),(125,983045),(126,462835199969628904653715635878186010746884),(127,1387139475112747028),(128,15033368672),(129,31243054233247672175441756324571937805213538418692),(135,11275272232),(136,5152261941744122169474854089883701),(137,56494644220228533257190894036402323460),(146,1144031959606616155),(147,140204712665275),(150,1966295),(156,1053945679448416410),(157,102815008776282),(159,17181794485),(166,129206375243866),(167,2089050),(168,4787230565080937023368633322389594),(175,1144019870683168831),(177,927846539149631608),(178,497709930947489960241403314340),(199,17047576702),(203,9335137999112310694041),(214,1342104577746755623),(215,17047289982),(219,1062978720179544154),(223,1053947878135644217),(229,1139522868662984858),(231,100061464141829),(235,10847144907794660253730),(239,1058449279075852442),(242,5192851522472700311601660032172184),(245,129206509461594),(250,1058448729051619482),(256,1058449279075770522),(258,127008626376799),(261,846827761556519607416551563295),(262,1139516821349032106),(264,139103053652058),(275,121509659238490),(276,139103053258842),(279,122610379219034),(280,96725429056287803458363437),(281,122060555894874),(289,1531273906991308877),(293,17114234932),(296,11437553318590417379366),(298,139101912670389),(299,1008911880453030037),(300,1396176911138742319),(303,17114677368),(304,1035951067718426709),(310,1058467972988379226),(312,72846562344939210748952666),(313,15436677240),(314,12483289208),(319,1144019870952112191),(322,17047568504),(329,1153060608667033690),(332,15436021801),(336,139103053381722),(337,58492846981491014088483058670518239304),(342,17047617662),(350,8191345267310241005658),(351,1139543212648046773),(355,990902981246558298),(360,1139543212648136897),(362,1085494517078212766),(382,77380587593311189900656816),(387,1153060608600146107),(398,1531277205727518793),(445,126456723087424),(452,115463853326531619587547183),(467,1144019871287689398),(479,13872496532316513378359),(492,1139541563380555949),(499,4464526444837890195512),(501,4464535452037144952888),(526,12027736546106405347394),(536,127006075961402),(539,1139539913106489500),(544,873787398487719957),(558,633902075796053851399305691310),(560,15033917536),(595,1540292101362344015),(610,11437274093764252966950),(731,112161730027669),(771,3800452668132514504777),(833,139104127639708),(972,3547457),(973,3449143),(977,139101912703165),(986,139104395894977),(987,139104396091548),(998,3514649),(1004,3186987),(1009,3416373),(1010,3449141),(1028,3187015),(1040,3449173),(1045,3449175),(1058,3514721),(1060,3416421),(1063,3416427),(1083,3383679),(1107,106389051217824416216391709),(1115,128657222787158),(1164,139653412798585),(1190,12986944727088997507152),(1341,131956428709984),(1357,3383607),(1368,3416405),(1376,8523224523902394065032),(1385,4464526445387645911060),(1386,13135221312145821564964),(1392,4464508415594027458596),(1405,9371950397727291392174),(1408,3449209),(1418,9445872508949925273776),(1421,1139540462862295221),(1426,3383639),(1428,15436677241),(1438,2089160),(1446,1153060607593291933),(1447,15436415097),(1448,9445818464107209695401),(1485,8892159405376853581960),(1503,9372026958920352137279),(1537,126458065264724),(1552,1396146674501820463),(1561,16107864148),(1569,139101912670395),(1570,128657088569428),(1597,1153060609002799285),(1605,1531277205526192205),(1608,1139543212849717450),(1612,17047027838),(1633,76473450412163558012264601),(1638,1693419986855043128),(1639,36573400640615595303673875),(1651,140754468700221),(1703,15033426016),(1705,15033172059),(1706,918833841128644764),(1741,14647174204573161676866),(1753,8154005864518749978644),(1774,12544222867670566346781),(1777,129758144225455),(1780,139654083887225),(1782,8633941017688607113279),(1792,846776247090618516),(1813,121508182917277),(1847,126456320483430),(1848,131953878622320),(1904,8633923006041897058458),(1929,1058458075168858268),(1932,1139540462862434485),(1984,846827760376045096232773419095),(2003,131954281226304),(2025,1153054010590732464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2176902 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3d43a18703177d 0x5c0358701055a 0x2c041df804a80d7 0x34509806b10fa) (w 0x2252025c65300c6 0x8a41834063839e 0x3e9a035c3d9003e 0x4fa025c0330096)) (q (w 0x1b6021801701e6 0x1c84391806b015d 0x10c025869d00d7 0x1c600b82ad01e6) (w 0x1d600b804b0409 0x310c337821100a5 0x4ec029c327065a 0x1ac36086bf001e))) (q (q (w 0x1c8c1b980af0e42 0x3cc15680750e86 0x12c0218071002e 0x4ec0b1805280e3) (w 0xa2029c0810d7e 0x105c2bc810319ce 0x5a406080ab0bfe 0x208464588a70102)) (q (w 0x1e6c076825109fa 0x1e4001823100c2 0x1f94440879900da 0x20ac050805302be) (w 0x2bc079806b10fa 0x10c15687210e46 0x21fc42280fb012e 0x3a4006808f00e2)))) (q (q (q (w 0x1d402580f90202 0x8042204029802e 0x9419783e309d2 0x1cc0e88027083a) (w 0x13f409d862f0052 0x3b406c879b04a2 0xc11880611012 0x22043cc806d00f2)) (q (w 0x344029815f0fca 0x1c8439180af0136 0x1d445388210caa 0x284047887f108a) (w 0x1ac040800d012e 0x21f4415804301e6 0x3e408080e900e2 0x5c156804b01f6))) (q (q (w 0x84413640038e02 0xe0018032804b 0x22da013c0171a9d 0x14438080270b8e) (w 0x10e0068c448053 0x13f43a184a50029 0x28840df8ded137a 0x21dc54d8b250e3e)) (q (w 0xaaa00ac52710b6 0xd4c77082110b6e 0x1c7c0df404b9986 0xc3698015199a) (w 0xa438187010c5e 0x560288043004e 0x15ec293831d0545 0x2194422885d1562))))) (q (q (q (q (w 0x63406b8044804f 0x21943e6885b1536 0x2e6c560804a8053 0xa44b880470606) (w 0x196464c8a0703e6 0x5c52185270006 0x2714169800d1432 0x44a014c01513e6)) (q (w 0x13141dd81d10bfa 0x10405580e51842 0x2346ee805f003a 0x28a410585c50052) (w 0x2c9454d87e31186 0xfc433879910b6 0x149c42e8ab11916 0x3450c80171486))) (q (q (w 0x544f989c505a6 0x3552014c7030e02 0x330c15480c30422 0x10e1a983031c02) (w 0xa600a80291231 0x1c0c7c080431931 0x2c9400187011452 0x149c014803f10b6)) (q (w 0x5450c80171486 0x10e00a8919001a 0x19ec0b286db0e79 0xb5431e86690106) (w 0xedc0e681ad065e 0x1246108259098a 0x1c20b85790162 0x2ac400181030226)))) (q (q (q (w 0x1e645928a9b109e 0x1c9c31780cb10ce 0x1f64020840f10b6 0x21743f1805f003a) (w 0x138c56a400781b2 0x13419785ff0af2 0x6e407f841d15c2 0x27141058007000a)) (q (w 0x196c3818a0701fa 0x744048c990cb2 0x39c1f589dd00be 0x230c5148c8b0e4e) (w 0x1f8c558884914aa 0x1f3442d8b2510ba 0x21944228029114e 0x28644f98a430a4e))) (q (q (w 0x26ac00b80cb001a 0x1c0431780150086 0x2ac432c80fc800b 0x21943e6885d0fc6) (w 0x540028918800f 0x1600a8a550e4a 0x290c00283bf006d 0x3400a89f31432)) (q (w 0x37a002c285002e 0x24400840018002 0x1d0c1f584a704b2 0x28ea008c5c70062) (w 0x60200aca110a4e 0x3c05c809f04ae 0x8e410d83a7055e 0x89c00f8271043e)))))) (q (q (q (q (q (w 0x95478c8229045e 0x324402b8673029a 0x1a1400b86ab036e 0x3c4a00ec003000a) (w 0x2c6c19582290422 0x7e342803506a6 0x1400f801d00b1 0x8a415e401d8006)) (q (w 0x9c4621832715f6 0x15c01a808900f6 0x1a143558671029a 0x272a00fc0050006) (w 0x4421840298e46 0x1b4c6a78723135a 0x7c014827f0cce 0x2a6c43b8003000a))) (q (q (w 0x32c385885b164a 0x7e0068017003a 0xa600f800d1805 0x1734119809d1b65) (w 0x40eb40318b7e 0xc43a1838900de 0x1f54428865b000e 0x377411880410f86)) (q (w 0x322c00882b5056e 0x2ac403189bb1342 0x2a6c43b885d0fc6 0x219c3cc885b164a) (w 0x1b4c01486410e16 0x7c00e80cb0cce 0x140018685006a 0x7c027801708c2)))) (q (q (q (w 0x7c02c801f06f6 0x2f2000c005031e 0x3400080970e02 0x25c3808261002e) (w 0x600b800d0002 0x94119822900cd 0x7ac11482c6800f 0xe7c110800f00ce)) (q (w 0x7d462183270656 0x46108803c801f 0x3e3428035001e 0x400787031cdd) (w 0x63c3208003000a 0x77c0034001800a 0x1e34280351886 0x1c0e58de315f5))) (q (q (w 0x140018685006a 0xc00286850022 0x1e000802d04ea 0xb4003800f04e9) (w 0x600280030002 0x600080c70009 0x53c3298725149d 0x56409c40038002)) (q (w 0xd4c02e87b71c56 0xc3aa803f18f6 0x1bfc00040038002 0x1e0178c32800b) (w 0xcc007c6fb0001 0x4001802f0023 0x5e37e80008007 0x64001825f0001))))) (q (q (q (q (w 0xca001c001001e 0x400c800f0056 0x1c94508400f801e 0x1540268d9a8033) (w 0x2b844228337129a 0xfe4011886507d6 0x33342e080b307fe 0x196456983e7199e)) (q (w 0x15ec45989eb1442 0x643208d530e4a 0x92c00780170196 0x40a7800d0006) (w 0x53c3928014802f 0x4006800f002e 0x9c02685fe802b 0x219442280f51446))) (q (q (w 0x2ac412186530af6 0x2064380870b10ba 0x18c121805f0082 0x2174558803b0fc6) (w 0x92c017870b1aa6 0xbc0038fa7029e 0x5e01780330196 0x5c003852714f5)) (q (w 0x40068015005e 0xe0028003001e 0x4008802f04bd 0x1fc10640018006) (w 0x10dc16381eb0cda 0xe000834d0e76 0x1a0c033822102a1 0xc00082290422)))) (q (q (q (w 0x194c02d80038e42 0x1bec6f486531ce2 0xa845a640058066 0x1e14986910f6e) (w 0xe459480210001 0x36380812d0002 0x3e3808b2904e5 0xa343b78b1505a1)) (q (w 0x9bc0f240118002 0x2d4422e873d0036 0xa343b78b150f46 0xa8439c40158002) (w 0x1dbc58a87a30e42 0x543488001051a 0x1c04006800f0022 0xb2006c12d0dfa))) (q (q (w 0x1c0437e800d1232 0x3e3828092801b 0x4b43b7819704e6 0x2ca4380800d0002) (w 0x340cb800f0e02 0x36000812d0ede 0xb43918003015d 0x192001c6fb000a)) (q (w 0xc07880050e3e 0x1a001c033000a 0xbf2003c0010ede 0x1cd2007c0010ede) (w 0x3c3d1868f1fa6 0xbd414680010ede 0xa007c0030002 0x563908011800e))))))) (q (q (q (w 0x4443038093140d 0x290c526857b024a 0x2c3428a191356 0x343da82bf005e) (w 0x2952005c0010ede 0x54008800b0e4a 0xfa00bc00f0006 0x2c0008017024e)) (q (w 0xc00a800f0022 0x49c017803e8017 0xc006800b1452 0x6ba005c0150002) (w 0x2c01c8015167a 0xa62001c0030002 0x1bec5a7400b8df6 0x3400180b6801b))) (q (w 0x1600280070006 0x1a40094007850a 0x140018001000e 0xc005810e8003) (w 0x48001000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h50 h52 h58 h59 h61 h64 h114 h123
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z983,Z4109,Z983,Z983⟩,Z1720,(R Z2458 u64 64)⟩,⟨⟨(R u71 Z310 71),Z3886,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1194,(R u6 Z1923 6),(R u50 Z2770 50)⟩,⟨⟨Z551,Z3972,Z551,Z551⟩,Z1414,(R (R Z2194 u41 41) u59 59),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z735,Z4039,Z735,Z735⟩,Z1541,Z2334,Z3315⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3710,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1039,Z4127,Z1039,Z1039⟩,Z1773,Z2483⟩,⟨⟨(R u65 Z399 65),Z3916,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1307,(R u7 Z1973 7),Z2811⟩,⟨⟨Z575,Z3988,Z575,Z575⟩,Z1468,Z2232,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z787,Z4057,Z787,Z787⟩,Z1575,Z2363,Z3353⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨(R u70 Z1097 70),Z4145,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1832,(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨Z457,Z3936,Z457,Z457⟩,(R u123 Z1368 123),Z2019,Z2845⟩,⟨⟨(R Z628 u69 69),Z4006,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1500,Z2257,(R u61 Z3227 61)⟩,⟨⟨Z872,Z4074,Z872,Z872⟩,Z1619,Z2383,Z3422⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3861,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1144 71),Z4167,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1881,(R u52 Z2665 52)⟩,⟨⟨Z501,Z3954,Z501,Z501⟩,Z1390,Z2117,Z2900⟩,⟨⟨(R u70 Z676 70),Z4022,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1523,Z2274,Z3298⟩,⟨⟨Z931,Z4091,Z931,Z931⟩,Z1639,Z2414,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z998,Z4113,Z998,Z998⟩,(R Z1742 u114 114),Z2464⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3900,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1202,(R u70 Z1941 70),Z2783⟩,⟨⟨Z557,Z3976,Z557,Z557⟩,Z1418,(R u123 Z2206 123),Z3052⟩,⟨⟨Z751,Z4044,Z751,Z751⟩,Z1552,Z2341,Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3718,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1048,Z4131,Z1048,Z1048⟩,Z1778,Z2487⟩,⟨⟨Z424,Z3921,Z424,Z424⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1988 71),Z2829⟩,⟨⟨Z579,Z3992,Z579,Z579⟩,(R Z1478 u125 125),Z2236,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z792,Z4061,Z792,Z792⟩,Z1583,Z2368,Z3375⟩⟩,⟨⟨⟨Z188,Z3776,Z188,Z188⟩,⟨(R u70 Z1103 70),Z4155,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1840,(R u52 Z2653 52)⟩,⟨⟨Z466,Z3941,Z466,Z466⟩,Z1377,Z2034,Z2853⟩,⟨⟨(R u6 Z644 6),Z4010,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1509,Z2261,(R u123 Z3244 123)⟩,⟨⟨(R Z894 u114 114),Z4078,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1623,Z2389,Z3432⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3866,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1152 71),Z1889,(R Z2723 u49 49)⟩,⟨⟨Z507,Z3958,Z507,Z507⟩,Z1394,(R (R Z2141 u41 41) u58 58),(R Z2907 u116 116)⟩,⟨⟨Z686,Z4027,Z686,Z686⟩,Z1529,Z2306,Z3302⟩,⟨⟨Z939,Z4096,Z939,Z939⟩,(R u1 Z1653 1),Z2421,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1002 u116 116),Z4118,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1748,Z2470⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3904,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1212,(R u70 Z1949 70),Z2794⟩,⟨⟨Z565,Z3980,Z565,Z565⟩,Z1422,Z2224,(R u123 Z3088 123)⟩,⟨⟨Z769,Z4048,Z769,Z769⟩,Z1564,Z2354,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3724,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1069 6),Z4136,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1797,(R u52 Z2604 52)⟩,⟨⟨Z437,Z3928,Z437,Z437⟩,(R Z1321 u122 122),(R u71 Z1997 71),Z2836⟩,⟨⟨Z612,Z3996,Z612,Z612⟩,Z1482,Z2241,Z3200⟩,⟨⟨(R u65 Z824 65),Z4065,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1587,Z2374,Z3382⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3820,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1118 7),Z4159,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1848 u116 116),(R u52 Z2657 52)⟩,⟨⟨Z474,Z3945,Z474,Z474⟩,Z1381,Z2045,Z2858⟩,⟨⟨(R u6 Z653 6),Z4014,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1513,Z2265,(R Z3261 u125 125)⟩,⟨⟨Z909,Z4082,Z909,Z909⟩,Z1628,Z2399,Z3446⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3876,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1158,(R Z1900 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z525,Z3962,Z525,Z525⟩,Z1404,(R Z2165 u105 105),(R Z2911 u116 116)⟩,⟨⟨(R u71 Z720 71),Z4031,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1533,(R (R Z2325 u105 105) u125 125),Z3306⟩,⟨⟨Z950,Z4100,Z950,Z950⟩,(R u65 Z1679 65),Z2430,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z4122,Z1032,Z1032⟩,Z1760,Z2478⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3909,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1291 u25 25) u58 58),Z1958,(R Z2804 u114 114)⟩,⟨⟨Z569,Z3984,Z569,Z569⟩,Z1428,Z2228,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z778,Z4052,Z778,Z778⟩,Z1569,Z2359,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3754,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1089 70),Z4141,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1821,Z2639⟩,⟨⟨Z450,Z3932,Z450,Z450⟩,(R (R Z1346 u25 25) u59 59),(R u71 Z2003 71),Z2840⟩,⟨⟨Z619,Z4000,Z619,Z619⟩,Z1493,Z2251,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u50 Z854 50),Z4069,(R u50 Z854 50),(R u50 Z854 50)⟩,(R Z1610 u64 64),Z2379,Z3388⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3854,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1129 7),Z4163,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1857,(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨Z490,Z3949,Z490,Z490⟩,Z1385,Z2054,Z2893⟩,⟨⟨(R u70 Z668 70),Z4018,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1518,Z2269,Z3294⟩,⟨⟨Z925,Z4087,Z925,Z925⟩,Z1635,Z2410,Z3517⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3881,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1186,(R u6 Z1912 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z534,Z3968,Z534,Z534⟩,Z1409,(R Z2169 u122 122),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u71 Z727 71),Z4035,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1537,Z2329,Z3310⟩,⟨⟨Z978,Z4104,Z978,Z978⟩,(R u50 Z1701 50),Z2434,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z985,Z4110,Z985,Z985⟩,Z1721,(R Z2460 u64 64)⟩,⟨⟨(R u71 Z311 71),Z3896,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1196,(R u70 Z1935 70),(R u50 Z2771 50)⟩,⟨⟨Z552,Z3973,Z552,Z552⟩,Z1415,(R Z2195 u59 59),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z739,Z4040,Z739,Z739⟩,Z1543,Z2335,Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3713,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1041,Z4128,Z1041,Z1041⟩,Z1774,Z2484⟩,⟨⟨(R u65 Z405 65),Z3918,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1309,(R u7 Z1976 7),Z2817⟩,⟨⟨Z576,Z3989,Z576,Z576⟩,(R Z1475 u89 89),Z2233,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z789,Z4058,Z789,Z789⟩,Z1576,Z2365,Z3355⟩⟩,⟨⟨⟨Z162,Z3760,Z162,Z162⟩,⟨(R u70 Z1099 70),Z4146,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1834,(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨Z459,Z3937,Z459,Z459⟩,(R Z1369 u89 89),Z2022,Z2846⟩,⟨⟨(R Z630 u69 69),Z4007,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1505,Z2258,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z873,Z4075,Z873,Z873⟩,Z1620,Z2385,Z3424⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3862,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),Z1883,(R u52 Z2666 52)⟩,⟨⟨Z503,Z3955,Z503,Z503⟩,Z1391,Z2135,Z2901⟩,⟨⟨(R u70 Z677 70),Z4023,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1525,Z2276,Z3299⟩,⟨⟨Z933,Z4092,Z933,Z933⟩,Z1640,Z2415,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z999 u116 116),Z4114,(R Z999 u116 116),(R Z999 u116 116)⟩,(R Z1744 u114 114),Z2466⟩,⟨⟨Z315,Z3901,Z315,Z315⟩,Z1204,(R u70 Z1944 70),Z2787⟩,⟨⟨Z560,Z3977,Z560,Z560⟩,Z1419,(R u123 Z2216 123),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z755,Z4045,Z755,Z755⟩,Z1561,Z2342,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3719,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1051 u69 69),Z4132,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1780,(R u52 (R u50 Z2554 50) 52)⟩,⟨⟨Z431,Z3922,Z431,Z431⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1991 71),Z2833⟩,⟨⟨(R Z601 u5 5),Z3993,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1479 u89 89) u125 125),Z2237,Z3158⟩,⟨⟨(R u1 Z795 1),Z4062,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1584,Z2369,Z3376⟩⟩,⟨⟨⟨Z189,Z3780,Z189,Z189⟩,⟨Z1105,Z4156,Z1105,Z1105⟩,Z1843,(R u52 Z2654 52)⟩,⟨⟨Z468,Z3942,Z468,Z468⟩,Z1378,Z2038,Z2854⟩,⟨⟨(R u6 Z648 6),Z4011,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1510,Z2262,(R u123 Z3255 123)⟩,⟨⟨(R Z896 u114 114),Z4079,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1625,Z2390,Z3433⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3868,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1153 71),Z1890,Z2729⟩,⟨⟨Z512,Z3959,Z512,Z512⟩,Z1395,Z2156,(R Z2908 u116 116)⟩,⟨⟨(R u7 Z706 7),Z4028,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1530,Z2311,Z3303⟩,⟨⟨Z945,Z4097,Z945,Z945⟩,(R (R Z1661 u41 41) u49 49),Z2422,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1003 u116 116),Z4119,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1751,Z2472⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3906,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1213,(R u70 Z1950 70),(R Z2800 u114 114)⟩,⟨⟨Z566,Z3981,Z566,Z566⟩,Z1423,Z2225,Z3097⟩,⟨⟨Z771,Z4049,Z771,Z771⟩,Z1565,Z2356,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1071 6),Z4137,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1798,Z2613⟩,⟨⟨Z440,Z3929,Z440,Z440⟩,Z1322,(R u71 Z1999 71),Z2837⟩,⟨⟨Z613,Z3997,Z613,Z613⟩,Z1485,Z2242,Z3204⟩,⟨⟨(R u65 Z830 65),Z4066,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1590,Z2376,Z3384⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3823,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1120 7),Z4160,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1849 u116 116),(R u52 (R u50 Z2658 50) 52)⟩,⟨⟨Z478,Z3946,Z478,Z478⟩,Z1382,Z2048,Z2859⟩,⟨⟨(R u70 Z661 70),Z4015,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1514,Z2266,Z3291⟩,⟨⟨Z913,Z4084,Z913,Z913⟩,Z1629,Z2401,Z3472⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3877,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1163,(R Z1901 u69 69),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z526,Z3963,Z526,Z526⟩,Z1405,(R (R Z2166 u105 105) u122 122),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u71 Z721 71),Z4032,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1534,(R Z2326 u125 125),Z3307⟩,⟨⟨Z951,Z4101,Z951,Z951⟩,(R (R Z1687 u105 105) u113 113),Z2431,Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3696,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1034,Z4123,Z1034,Z1034⟩,Z1763,Z2479⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3910,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1292 u25 25) u58 58),(R u7 Z1965 7),(R Z2805 u114 114)⟩,⟨⟨Z570,Z3985,Z570,Z570⟩,Z1456,Z2229,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z781,Z4053,Z781,Z781⟩,Z1570,Z2360,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1091 70),Z4142,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1827,(R u123 Z2640 123)⟩,⟨⟨Z451,Z3933,Z451,Z451⟩,(R Z1347 u59 59),(R u71 Z2004 71),Z2841⟩,⟨⟨Z622,Z4003,Z622,Z622⟩,Z1494,Z2252,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z856,Z4071,Z856,Z856⟩,(R Z1612 u64 64),Z2380,Z3390⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3858,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1130 7),Z4164,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1875 u5 5),(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨Z493,Z3950,Z493,Z493⟩,Z1386,Z2059,Z2894⟩,⟨⟨(R u70 Z670 70),Z4019,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1519,Z2270,Z3295⟩,⟨⟨Z926,Z4088,Z926,Z926⟩,Z1636,Z2411,Z3546⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3882,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1190,(R u6 Z1918 6),Z2753⟩,⟨⟨Z540,Z3969,Z540,Z540⟩,Z1411,Z2170,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u71 Z729 71),Z4036,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1538,Z2330,Z3311⟩,⟨⟨Z979,Z4105,Z979,Z979⟩,Z1704,Z2435,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3627,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z991,Z4111,Z991,Z991⟩,Z1724,(R Z2461 u64 64)⟩,⟨⟨(R u71 Z312 71),Z3897,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1198,(R u70 Z1938 70),Z2781⟩,⟨⟨Z553,Z3974,Z553,Z553⟩,Z1416,(R (R Z2196 u41 41) u59 59),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z746,Z4042,Z746,Z746⟩,Z1544,Z2336,Z3318⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3715,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1043,Z4129,Z1043,Z1043⟩,Z1775,Z2485⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3919,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1312,(R u7 Z1977 7),Z2823⟩,⟨⟨Z577,Z3990,Z577,Z577⟩,(R (R Z1476 u89 89) u125 125),Z2234,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z790,Z4059,Z790,Z790⟩,Z1578,Z2366,Z3372⟩⟩,⟨⟨⟨Z164,Z3762,Z164,Z164⟩,⟨(R u70 Z1100 70),Z4153,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1836,(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨Z460,Z3938,Z460,Z460⟩,Z1375,Z2025,Z2847⟩,⟨⟨(R Z631 u69 69),Z4008,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1506,Z2259,(R u123 Z3242 123)⟩,⟨⟨Z876,Z4076,Z876,Z876⟩,Z1621,Z2387,Z3425⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3863,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),Z1884,(R u52 Z2667 52)⟩,⟨⟨Z504,Z3956,Z504,Z504⟩,Z1392,(R (R Z2138 u41 41) u58 58),Z2905⟩,⟨⟨(R u70 Z679 70),Z4024,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1526,(R Z2298 u41 41),Z3300⟩,⟨⟨Z935,Z4093,Z935,Z935⟩,(R u1 Z1644 1),Z2419,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1000 u116 116),Z4115,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R Z1745 u114 114),Z2467⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3902,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1207,(R u70 Z1946 70),Z2788⟩,⟨⟨Z561,Z3978,Z561,Z561⟩,Z1420,(R Z2218 u105 105),(R u123 Z3084 123)⟩,⟨⟨Z758,Z4046,Z758,Z758⟩,Z1562,Z2343,Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3721,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1053 u69 69),Z4134,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1794,(R (R u50 (R Z2566 u49 49) 50) u58 58)⟩,⟨⟨Z433,Z3924,Z433,Z433⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1993 71),Z2834⟩,⟨⟨Z609,Z3994,Z609,Z609⟩,(R (R Z1480 u89 89) u125 125),Z2239,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4063,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1585,Z2371,Z3378⟩⟩,⟨⟨⟨Z190,Z3789,Z190,Z190⟩,⟨Z1110,Z4157,Z1110,Z1110⟩,(R Z1846 u116 116),(R u52 Z2655 52)⟩,⟨⟨Z469,Z3943,Z469,Z469⟩,Z1379,Z2042,Z2856⟩,⟨⟨(R u6 Z650 6),Z4012,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1511,Z2263,(R u123 Z3256 123)⟩,⟨⟨Z898,Z4080,Z898,Z898⟩,Z1626,Z2392,Z3437⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3874,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1155 71),Z1892,Z2736⟩,⟨⟨Z516,Z3960,Z516,Z516⟩,Z1402,Z2161,Z2909⟩,⟨⟨(R u71 Z714 71),Z4029,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1531,(R (R Z2323 u105 105) u125 125),Z3304⟩,⟨⟨Z948,Z4098,Z948,Z948⟩,(R u65 Z1670 65),Z2424,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1025 u5 5),Z4120,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1754,Z2473⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3907,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1215,(R u70 Z1951 70),(R Z2801 u114 114)⟩,⟨⟨Z567,Z3982,Z567,Z567⟩,Z1424,Z2226,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z775,Z4050,Z775,Z775⟩,Z1566,Z2357,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3746,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1074 6),Z4138,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1799,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z442,Z3930,Z442,Z442⟩,(R (R Z1344 u25 25) u59 59),(R u71 Z2000 71),Z2838⟩,⟨⟨Z616,Z3998,Z616,Z616⟩,Z1487,Z2243,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4067,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1601,Z2377,Z3385⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3825,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1122 7),Z4161,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1850 u116 116),(R u52 (R u50 Z2659 50) 52)⟩,⟨⟨Z481,Z3947,Z481,Z481⟩,Z1383,Z2049,Z2887⟩,⟨⟨(R u70 Z664 70),Z4016,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1516,Z2267,Z3292⟩,⟨⟨Z916,Z4085,Z916,Z916⟩,Z1633,Z2406,Z3500⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3878,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1178,(R Z1902 u69 69),(R Z2750 u125 125)⟩,⟨⟨Z527,Z3964,Z527,Z527⟩,Z1406,(R (R Z2167 u105 105) u122 122),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u71 Z723 71),Z4033,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1535,(R (R Z2327 u105 105) u125 125),Z3308⟩,⟨⟨Z957,Z4102,Z957,Z957⟩,Z1693,Z2432,Z3602⟩⟩⟩,⟨⟨⟨⟨Z35,Z3707,Z35,Z35⟩,⟨Z1035,Z4124,Z1035,Z1035⟩,Z1769,Z2481⟩,⟨⟨(R u1 Z370 1),Z3912,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1293 u25 25) u58 58),(R u7 Z1967 7),Z2806⟩,⟨⟨Z572,Z3986,Z572,Z572⟩,Z1457,Z2230,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z784,Z4054,Z784,Z784⟩,Z1571,Z2361,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3757,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1093 70),Z4143,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1829,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z453,Z3934,Z453,Z453⟩,(R u123 Z1357 123),Z2005,Z2843⟩,⟨⟨Z625,Z4004,Z625,Z625⟩,Z1496,Z2253,(R Z3210 u122 122)⟩,⟨⟨(R u50 Z860 50),Z4072,(R u50 Z860 50),(R u50 Z860 50)⟩,(R Z1613 u64 64),Z2381,Z3412⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3859,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1139 71),Z4165,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1876 u5 5),(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨Z495,Z3952,Z495,Z495⟩,Z1387,Z2060,Z2895⟩,⟨⟨(R u70 Z673 70),Z4020,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1520,Z2271,Z3296⟩,⟨⟨Z928,Z4089,Z928,Z928⟩,Z1637,Z2412,Z3547⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3883,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1191,(R u6 Z1920 6),(R u50 Z2758 50)⟩,⟨⟨Z548,Z3970,Z548,Z548⟩,Z1412,(R (R Z2191 u41 41) u59 59),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u71 Z730 71),Z4037,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1539,Z2331,Z3313⟩,⟨⟨Z980,Z4107,Z980,Z980⟩,(R u50 Z1707 50),Z2439,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3629,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z994,Z4112,Z994,Z994⟩,Z1730,Z2462⟩,⟨⟨(R u71 Z313 71),Z3898,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1200,(R u70 Z1940 70),Z2782⟩,⟨⟨Z554,Z3975,Z554,Z554⟩,Z1417,Z2201,(R u123 Z3050 123)⟩,⟨⟨Z749,Z4043,Z749,Z749⟩,Z1547,Z2340,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3716,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1045,Z4130,Z1045,Z1045⟩,Z1777,Z2486⟩,⟨⟨Z421,Z3920,Z421,Z421⟩,(R Z1316 u89 89),(R u7 Z1978 7),Z2824⟩,⟨⟨Z578,Z3991,Z578,Z578⟩,(R (R Z1477 u89 89) u125 125),Z2235,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z791,Z4060,Z791,Z791⟩,Z1582,Z2367,Z3373⟩⟩,⟨⟨⟨Z187,Z3763,Z187,Z187⟩,⟨(R u70 Z1102 70),Z4154,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1838,(R u52 Z2652 52)⟩,⟨⟨Z463,Z3940,Z463,Z463⟩,Z1376,Z2028,Z2850⟩,⟨⟨Z633,Z4009,Z633,Z633⟩,Z1508,Z2260,(R u123 Z3243 123)⟩,⟨⟨Z882,Z4077,Z882,Z882⟩,Z1622,Z2388,Z3427⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3864,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1150 71),Z1886,Z2700⟩,⟨⟨Z506,Z3957,Z506,Z506⟩,Z1393,(R (R Z2140 u41 41) u58 58),(R Z2906 u116 116)⟩,⟨⟨Z682,Z4026,Z682,Z682⟩,Z1528,Z2304,Z3301⟩,⟨⟨Z937,Z4094,Z937,Z937⟩,(R u1 Z1647 1),Z2420,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1001 u116 116),Z4117,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1746,Z2469⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3903,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1210,(R u70 Z1947 70),Z2793⟩,⟨⟨Z563,Z3979,Z563,Z563⟩,Z1421,Z2223,(R u123 Z3085 123)⟩,⟨⟨Z760,Z4047,Z760,Z760⟩,Z1563,Z2353,Z3328⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,⟨(R Z1054 u69 69),Z4135,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1795,Z2594⟩,⟨⟨Z434,Z3927,Z434,Z434⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1994 71),Z2835⟩,⟨⟨Z610,Z3995,Z610,Z610⟩,Z1481,Z2240,Z3198⟩,⟨⟨(R u65 Z821 65),Z4064,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1586,Z2372,Z3380⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3803,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1116 7),Z4158,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1847,(R u52 Z2656 52)⟩,⟨⟨Z472,Z3944,Z472,Z472⟩,Z1380,Z2043,Z2857⟩,⟨⟨(R u6 Z651 6),Z4013,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1512,Z2264,Z3257⟩,⟨⟨Z907,Z4081,Z907,Z907⟩,Z1627,Z2394,Z3439⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3875,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1156 71),Z1895,Z2742⟩,⟨⟨Z524,Z3961,Z524,Z524⟩,Z1403,(R (R Z2164 u105 105) u122 122),(R Z2910 u116 116)⟩,⟨⟨(R u71 Z717 71),Z4030,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1532,(R Z2324 u105 105),Z3305⟩,⟨⟨Z949,Z4099,Z949,Z949⟩,(R u65 Z1673 65),Z2429,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,Z4121,Z1031,Z1031⟩,Z1757,Z2475⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3908,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1269,Z1952,(R Z2802 u114 114)⟩,⟨⟨Z568,Z3983,Z568,Z568⟩,Z1426,Z2227,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z777,Z4051,Z777,Z777⟩,Z1567,Z2358,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3749,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1086 70),Z4139,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1803,(R u123 Z2638 123)⟩,⟨⟨Z448,Z3931,Z448,Z448⟩,(R (R Z1345 u25 25) u59 59),(R u71 Z2002 71),Z2839⟩,⟨⟨Z618,Z3999,Z618,Z618⟩,Z1492,Z2250,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z845,Z4068,Z845,Z845⟩,(R Z1609 u64 64),Z2378,Z3386⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3830,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1127 7),Z4162,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1851 u116 116),(R u52 (R u50 Z2660 50) 52)⟩,⟨⟨Z484,Z3948,Z484,Z484⟩,Z1384,Z2051,Z2889⟩,⟨⟨(R u70 Z667 70),Z4017,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1517,Z2268,Z3293⟩,⟨⟨Z921,Z4086,Z921,Z921⟩,Z1634,Z2409,Z3505⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3880,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1181,Z1905,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z528,Z3967,Z528,Z528⟩,Z1407,(R (R Z2168 u105 105) u122 122),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u71 Z726 71),Z4034,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1536,(R (R Z2328 u105 105) u125 125),Z3309⟩,⟨⟨(R u52 Z958 52),Z4103,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1698,Z2433,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3708,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1037,Z4126,Z1037,Z1037⟩,Z1772,Z2482⟩,⟨⟨(R u65 Z396 65),Z3914,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1295 u58 58),(R u7 Z1971 7),Z2808⟩,⟨⟨Z574,Z3987,Z574,Z574⟩,Z1462,Z2231,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z786,Z4055,Z786,Z786⟩,Z1572,Z2362,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3758,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1095 70),Z4144,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1830,(R u52 (R u50 Z2648 50) 52)⟩,⟨⟨Z454,Z3935,Z454,Z454⟩,Z1365,Z2011,Z2844⟩,⟨⟨(R Z627 u69 69),Z4005,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1499,Z2254,Z3211⟩,⟨⟨(R u50 Z863 50),Z4073,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1616,Z2382,Z3417⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3860,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1142 71),Z4166,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,(R u52 Z2664 52)⟩,⟨⟨Z496,Z3953,Z496,Z496⟩,Z1388,Z2061,Z2899⟩,⟨⟨(R u70 Z674 70),Z4021,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1522,Z2272,Z3297⟩,⟨⟨Z929,Z4090,Z929,Z929⟩,Z1638,Z2413,Z3550⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3885,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1193,(R u6 Z1921 6),(R u50 Z2764 50)⟩,⟨⟨Z550,Z3971,Z550,Z550⟩,Z1413,(R (R Z2193 u41 41) u59 59),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u71 Z732 71),Z4038,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1540,Z2332,Z3314⟩,⟨⟨Z982,Z4108,Z982,Z982⟩,(R u50 Z1710 50),(R Z2456 u64 64),Z3618⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
