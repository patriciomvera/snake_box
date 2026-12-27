import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2475951 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 819205) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 8560262142083443753096) (lf 59930565189709)) (node (node (lf 139273) (lf 15033171985) (lf 139273) (lf 139273)) (lf 11363464596172608667668) (lf 8855378520966094717072) (lf 16711884985)) (node (node (lf 7969822186296669536392) (lf 123157516910646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1548349) (lf 122060556427418) (lf 3162383)) (node (node (lf 8264866511433774596240) (lf 15033204832) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691421873) (lf 12986944728738332016672) (lf 3424597))) (node (node (node (lf 1220741) (lf 12080021511) (lf 1220741) (lf 1220741)) (lf 7315234853) (lf 129207314768067) (lf 1135039063399416012)) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (lf 31339772813337) (lf 14295802005) (lf 1153060608667254972)) (node (node (lf 120407194820755) (lf 136351925076026) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187757) (lf 68725987057693) (lf 3277089)) (node (node (lf 88255274378863047984037892) (lf 138554572243056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13624729795) (lf 59930162274341) (lf 3391845))) (node (node (node (lf 6198790635083801870468) (lf 819207) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468971) (lf 14832771277) (lf 13577312605488510795824)) (node (node (lf 6641530511650192507012) (lf 105564391079976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524279021593) (lf 53332287332377) (lf 141304358969537)) (node (node (lf 10805813397) (lf 119860189937736) (lf 10805813397) (lf 10805813397)) (lf 69823350956091) (lf 9298154428528259072156) (lf 3391797)) (node (lf 1384489) (lf 954873085387358340) (lf 66527500738633) (lf 3408249))) (node (node (node (lf 253969) (lf 12080021521) (lf 253969) (lf 253969)) (lf 106114751783085) (lf 13893198023) (lf 2072757)) (node (node (lf 84628054252200188107210772) (lf 116560312827956) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9150449853405433594024) (lf 136903761928345) (lf 3227907)) (node (node (lf 12819095707) (lf 139652204838996) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 123710025195679) (lf 3522881)) (node (lf 128105521225897) (lf 99135754527527676485877768) (lf 136904835670185) (lf 1187845)))) (node (node (node (node (lf 1204359) (lf 16107044869) (lf 1204359) (lf 1204359)) (lf 129205167022243) (lf 58829979607107) (lf 68727060930661)) (node (node (lf 1187977) (lf 15704342545) (lf 1187977) (lf 1187977)) (lf 4228325431) (lf 51133264076869) (lf 1153058409375531192)) (node (node (lf 50029859676187) (lf 136351656640566) (lf 50029859676187) (lf 50029859676187)) (lf 33539064504349) (lf 1810525) (lf 3293455)) (node (node (lf 11208532131) (lf 138553498501216) (lf 11208532131) (lf 11208532131)) (lf 141300197744801) (lf 123710025113761) (lf 3424599))) (node (node (node (lf 188423) (lf 12483354682) (lf 188423) (lf 188423)) (lf 15906218155) (lf 5167996997) (lf 1135039063399170220)) (node (node (lf 46732801122323) (lf 116558433779736) (lf 46732801122323) (lf 46732801122323)) (lf 66524816023607) (lf 1777753) (lf 141304358756543)) (node (node (lf 981871590655615122) (lf 116561118134336) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021045) (lf 123709890977997) (lf 3227943)) (node (node (lf 810742502000967812) (lf 139654889193596) (lf 810742502000967812) (lf 810742502000967812)) (lf 46734412128323) (lf 1603340847750348836) (lf 3539301))) (node (node (node (lf 368657) (lf 16107044871) (lf 368657) (lf 368657)) (lf 12819243183) (lf 15906611405) (lf 141303419314385)) (node (node (lf 1237015) (lf 119858042454056) (lf 1237015) (lf 1237015)) (lf 136901614297269) (lf 66526963769417) (lf 141304224751841)) (node (node (lf 14832607389) (lf 131954818023496) (lf 14832607389) (lf 14832607389)) (lf 96114251522628260181950494) (lf 53332690034767) (lf 3522869)) (node (lf 89464347790445215167578120) (lf 47834058006599) (lf 66528037642281) (lf 3506553))) (node (node (node (lf 9961593105864873607174) (lf 12482723857) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607919) (lf 1712209) (lf 991319)) (node (node (lf 88520954929301) (lf 12080414772) (lf 88520954929301) (lf 88520954929301)) (lf 11584834534455803985946) (lf 1117015867454455960) (lf 3482023)) (node (node (lf 14966841503) (lf 15704342614) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 140202699612319) (lf 3211591)) (node (lf 8560118005452542083208) (lf 110514274869385) (lf 1630363545496281162) (lf 12080021509)))) (node (node (node (node (lf 1597587) (lf 16912523388) (lf 1597587) (lf 1597587)) (lf 1053944578930204834) (lf 120410416455883) (lf 68726792429645)) (node (node (lf 1204243) (lf 16643981329) (lf 1204243) (lf 1204243)) (lf 104465954168998) (lf 1531274456545656852) (lf 208915598639164)) (node (node (lf 50031738707987) (lf 109963645616186) (lf 50031738707987) (lf 50031738707987)) (lf 35738221977645) (lf 53332555816989) (lf 3211543)) (node (node (lf 1351717) (lf 16643981412) (lf 1351717) (lf 1351717)) (lf 9445602264933595545760) (lf 141302345375905) (lf 3440987))) (node (node (node (lf 1237127) (lf 13422878792) (lf 1237127) (lf 1237127)) (lf 12684992677) (lf 7315497029) (lf 13503584176538449985582)) (node (node (lf 83418980732527781374738436) (lf 128653061865496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737953542169) (lf 48934106603545) (lf 140754602934462)) (node (node (lf 2214830101) (lf 12885721152) (lf 2214830101) (lf 2214830101)) (lf 9298023808194401697964) (lf 139103053766869) (lf 3424553)) (node (lf 11342766243) (lf 55531042054213) (lf 1900710) (lf 3342701))) (node (node (node (lf 1417361) (lf 16912449543) (lf 1417361) (lf 1417361)) (lf 855780697969082534) (lf 6376005711) (lf 1085497268139327664)) (node (node (lf 100615985504407) (lf 131952670539816) (lf 100615985504407) (lf 100615985504407)) (lf 101717107875993) (lf 123709622493385) (lf 141303419248833)) (node (node (lf 4228128799) (lf 14227783764) (lf 4228128799) (lf 4228128799)) (lf 140200686117051) (lf 69825498701911) (lf 3522875)) (node (lf 97318121824421) (lf 13893181639) (lf 16175145161) (lf 3375485))) (node (node (node (lf 1302663) (lf 13422362641) (lf 1302663) (lf 1302663)) (lf 8855234388183685070992) (lf 62128917192781) (lf 712759)) (node (node (lf 88520954929289) (lf 138550545711156) (lf 88520954929289) (lf 88520954929289)) (lf 105016045559963) (lf 1558297154291458074) (lf 3178761)) (node (node (lf 35736342732825) (lf 17046683734) (lf 35736342732825) (lf 35736342732825)) (lf 1581121) (lf 1843297) (lf 3424585)) (node (lf 58827831877675) (lf 114912455598217) (lf 15839617194) (lf 12885991488)))) (node (node (node (node (lf 172037) (lf 10200743943) (lf 172037) (lf 172037)) (lf 3020251173) (lf 129207314784459) (lf 132507057873101)) (node (node (lf 10134659219) (lf 17046683665) (lf 10134659219) (lf 10134659219)) (lf 104465886920854) (lf 14564368533) (lf 17249050861)) (node (node (lf 102814874558611) (lf 123157785346106) (lf 102814874558611) (lf 102814874558611)) (lf 68723570810925) (lf 53332555767885) (lf 3490073)) (node (node (lf 29140078370853) (lf 136355146301546) (lf 29140078370853) (lf 29140078370853)) (lf 4765294659) (lf 9445746397716005126304) (lf 3473761))) (node (node (node (lf 40134926082057) (lf 1106006) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 13758980293) (lf 62129722695761)) (node (node (lf 117110136283283) (lf 139648178307096) (lf 117110136283283) (lf 117110136283283)) (lf 66524279119897) (lf 66526426882121) (lf 141304359002337)) (node (node (lf 10805813403) (lf 138551351017536) (lf 10805813403) (lf 10805813403)) (lf 1564735) (lf 123709890928845) (lf 3195179)) (node (lf 11745419427) (lf 112713432342723) (lf 1908841) (lf 3441009))) (node (node (node (lf 1417373) (lf 10200743953) (lf 1417373) (lf 1417373)) (lf 62126769446957) (lf 7449862223) (lf 2072825)) (node (node (lf 819742003734659206) (lf 100067638165556) (lf 819742003734659206) (lf 819742003734659206)) (lf 106115288604825) (lf 136903762026649) (lf 3162371)) (node (node (lf 10805829783) (lf 128657088397396) (lf 10805829783) (lf 10805829783)) (lf 140200686117039) (lf 69825364451415) (lf 3350935)) (node (lf 128105521160359) (lf 48933703852101) (lf 15638012073) (lf 3473789))) (node (node (node (lf 1695903) (lf 704529) (lf 1695903) (lf 1695903)) (lf 1387141674337476644) (lf 132506252353743) (lf 17249018073)) (node (node (lf 119307280490633) (lf 109963377180726) (lf 119307280490633) (lf 119307280490633)) (lf 104466222637210) (lf 122610379350171) (lf 3195149)) (node (node (lf 87046200935750735069642768) (lf 131956025983066) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11806208975238779568160) (lf 53332555735073) (lf 3195211)) (node (lf 102816082665643) (lf 8560262142083443769540) (lf 1941613) (lf 704517))))) (node (node (node (node (node (lf 1204357) (lf 1089636) (lf 1204357) (lf 1204357)) (lf 102816082649251) (lf 1663051) (lf 59930565189677)) (node (node (lf 270353) (lf 15033573472) (lf 270353) (lf 270353)) (lf 12685090997) (lf 8855446076609906966672) (lf 141303956185305)) (node (node (lf 7969822190145161576584) (lf 12214632502) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738222026805) (lf 999920078253801626) (lf 3211535)) (node (node (lf 8265006124671624773776) (lf 128657893703776) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691389105) (lf 12986944727638820388896) (lf 3473749))) (node (node (node (lf 1351813) (lf 12080701492) (lf 1351813) (lf 1351813)) (lf 11879686315) (lf 981897982156300482) (lf 1135039063399415980)) (node (node (lf 29138736029715) (lf 102264782405656) (lf 29138736029715) (lf 29138736029715)) (lf 66524279136309) (lf 990910679573102740) (lf 2089087)) (node (node (lf 120409073901723) (lf 138550948364346) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187741) (lf 68725718556749) (lf 3227941)) (node (node (lf 99517145063587) (lf 139654083887216) (lf 99517145063587) (lf 99517145063587)) (lf 111063963566275) (lf 1603340847951945796) (lf 3424613))) (node (node (node (lf 7379382255801213173892) (lf 1106020) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243495) (lf 15906513101) (lf 13577312604388730732592)) (node (node (lf 7822122132367603810436) (lf 109962437656616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288719541) (lf 66526426865737) (lf 141304358904033)) (node (node (lf 14832378013) (lf 123158724870216) (lf 14832378013) (lf 14832378013)) (lf 35738356211759) (lf 9298167940976408625308) (lf 3424565)) (node (lf 26940786663461) (lf 954875284410613892) (lf 66527500738601) (lf 3424633))) (node (node (node (lf 385041) (lf 12080783412) (lf 385041) (lf 385041)) (lf 132503030849709) (lf 14966972619) (lf 1745077)) (node (node (lf 84628054252196339615170568) (lf 12080300084) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 9150449853405433594008) (lf 1117015867454554312) (lf 3350935)) (node (node (lf 14966579355) (lf 14630469718) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 140202833862863) (lf 3547567)) (node (lf 6789194545579406164104) (lf 99135754527527676485861384) (lf 1117024664621220008) (lf 1187973)))) (node (node (node (node (lf 1335431) (lf 16107217008) (lf 1335431) (lf 1335431)) (lf 837765199746654370) (lf 12175256455500821782594) (lf 62129722662989)) (node (node (lf 1319057) (lf 15704662122) (lf 1319057) (lf 1319057)) (lf 105015777091751) (lf 1531274456747122756) (lf 2072701)) (node (node (lf 32437539397651) (lf 138550679928886) (lf 32437539397651) (lf 32437539397651)) (lf 68723570860085) (lf 53332555817045) (lf 3326223)) (node (node (lf 11476967587) (lf 139653010145376) (lf 11476967587) (lf 11476967587)) (lf 141300197728441) (lf 141302345474265) (lf 3490135))) (node (node (node (lf 319495) (lf 12885426183) (lf 319495) (lf 319495)) (lf 11879686309) (lf 5436448837) (lf 69826572574827)) (node (node (lf 29139004497941) (lf 10201251864) (lf 29139004497941) (lf 29139004497941)) (lf 66524279136297) (lf 53332287348821) (lf 17181958366)) (node (node (lf 981886983952629915) (lf 12885606464) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021037) (lf 139103322218715) (lf 3309863)) (node (lf 810742502202318980) (lf 55530505150531) (lf 13134568226422339960868) (lf 3359083))) (node (node (node (lf 630801) (lf 16107233392) (lf 630801) (lf 630801)) (lf 11745452199) (lf 8707854109071898132676) (lf 141303419314353)) (node (node (lf 84022336846697872777953286) (lf 123156577386536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106115288719529) (lf 53332287234073) (lf 141303956250849)) (node (node (lf 8117414157133615939732) (lf 136352864600136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691405495) (lf 69825498701915) (lf 3359035)) (node (lf 89464347826474012186542088) (lf 12027628456416746422278) (lf 62129453998121) (lf 3539321))) (node (node (node (lf 1302673) (lf 12483436602) (lf 1302673) (lf 1302673)) (lf 132504104607917) (lf 53331750412361) (lf 991287)) (node (node (lf 84122774184073) (lf 128654940913716) (lf 84122774184073) (lf 84122774184073)) (lf 1414164371881812010) (lf 1794139) (lf 3514795)) (node (node (lf 1318945) (lf 16107044950) (lf 1318945) (lf 1318945)) (lf 7084410014100092207262) (lf 1008928926708908190) (lf 3227975)) (node (lf 8560118009301034123400) (lf 114912455614601) (lf 1630363545496281130) (lf 12080685108)))) (node (node (node (node (lf 1597603) (lf 17046741118) (lf 1597603) (lf 1597603)) (lf 1053944579064422562) (lf 129206509478091) (lf 68726792429613)) (node (node (lf 1543675923) (lf 16644186232) (lf 1543675923) (lf 1543675923)) (lf 104465954168982) (lf 121510599237829) (lf 1711436585126035516)) (node (node (lf 10404368998033204142098) (lf 116560715481146) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738221977629) (lf 51133398294605) (lf 3277079)) (node (node (lf 29139809902627) (lf 16912449636) (lf 29139809902627) (lf 29139809902627)) (lf 9445602264933595480224) (lf 9445746397716005191888) (lf 3318163))) (node (node (node (lf 1368199) (lf 14227767303) (lf 1368199) (lf 1368199)) (lf 15906218149) (lf 7315628109) (lf 1974385)) (node (node (lf 99516071190675) (lf 131951596797976) (lf 99516071190675) (lf 99516071190675)) (lf 66524816023605) (lf 53332287348809) (lf 17114579134)) (node (node (lf 6241394717) (lf 128655746220096) (lf 6241394717) (lf 6241394717)) (lf 9298023808194401697948) (lf 121510733455517) (lf 3457321)) (node (lf 100617059377319) (lf 55531042086981) (lf 15570878630) (lf 3285391))) (node (node (node (lf 1679505) (lf 16912539772) (lf 1679505) (lf 1679505)) (lf 1450033) (lf 7449747535) (lf 1153054011597390000)) (node (node (lf 100615985488019) (lf 136350717116456) (lf 100615985488019) (lf 100615985488019)) (lf 136901614297257) (lf 136904298930389) (lf 9482770506747171569856)) (node (node (lf 6375596059) (lf 119860995244116) (lf 6375596059) (lf 6375596059)) (lf 106115691372719) (lf 53332690001951) (lf 3277117)) (node (lf 128104447402149) (lf 13893165251) (lf 16175145129) (lf 3391869))) (node (node (node (lf 1433735) (lf 13422960712) (lf 1433735) (lf 1433735)) (lf 8855301943827497320592) (lf 62128917192777) (lf 2039929)) (node (node (lf 119307280507017) (lf 139650057355316) (lf 119307280507017) (lf 119307280507017)) (lf 103916399583387) (lf 12765570287955624935450) (lf 3211529)) (node (node (lf 53330676293661) (lf 123159932829786) (lf 53330676293661) (lf 53330676293661)) (lf 35737953509409) (lf 53332690051105) (lf 3457353)) (node (lf 58827831894059) (lf 128107668906181) (lf 129758144315562) (lf 13422862408)))) (node (node (node (node (lf 303109) (lf 10201653272) (lf 303109) (lf 303109)) (lf 7315234859) (lf 120410416439491) (lf 132507057873069)) (node (node (lf 10403094675) (lf 17046839422) (lf 10403094675) (lf 10403094675)) (lf 1515577) (lf 14832804037) (lf 17249050845)) (node (node (lf 120407060603027) (lf 12483067962) (lf 120407060603027) (lf 120407060603027)) (lf 68723570810909) (lf 68725987057749) (lf 3195163)) (node (node (lf 55528357437477) (lf 138554169589866) (lf 55528357437477) (lf 55528357437477)) (lf 5033730115) (lf 9445746397715736690848) (lf 3490145))) (node (node (node (lf 79790579942186610048679940) (lf 14630469639) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719403) (lf 14832738507) (lf 62129722499121)) (node (node (lf 99516339658901) (lf 98967321215016) (lf 99516339658901) (lf 99516339658901)) (lf 35737953443865) (lf 66526426882073) (lf 141304359002305)) (node (node (lf 10537361557) (lf 139650862661696) (lf 10537361557) (lf 10537361557)) (lf 35738356244535) (lf 123709890928797) (lf 3178801)) (node (lf 12282290339) (lf 117111478853827) (lf 66528037642341) (lf 3457393))) (node (node (node (lf 1679517) (lf 10201735192) (lf 1679517) (lf 1679517)) (lf 62126769446953) (lf 14027448523) (lf 2040021)) (node (node (lf 1253401) (lf 102266661453876) (lf 1253401) (lf 1253401)) (lf 136902151184553) (lf 136904298930377) (lf 3187075)) (node (node (lf 12819112095) (lf 131955623329876) (lf 12819112095) (lf 12819112095)) (lf 140200686117023) (lf 52232909938719) (lf 3408193)) (node (lf 128104447402121) (lf 44535120437257) (lf 136905372803273) (lf 3506557))) (node (node (node (lf 1695919) (lf 1187926) (lf 1695919) (lf 1695919)) (lf 1387141674337476628) (lf 132505178579145) (lf 17249018041)) (node (node (lf 6789122479188201341064) (lf 116560447045686) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855787295844155546) (lf 121510733373595) (lf 3244301)) (node (node (lf 123708011454623) (lf 136354072559706) (lf 123708011454623) (lf 123708011454623)) (lf 11806208975238779502624) (lf 12986944728738600517712) (lf 3440973)) (node (lf 129204361732267) (lf 7969930299079227113608) (lf 62129722712165) (lf 1089622))))) (node (node (node (node (node (lf 1335429) (lf 15704342533) (lf 1335429) (lf 1335429)) (lf 129204361715875) (lf 58829979623499) (lf 68726792478797)) (node (node (lf 401425) (lf 819217) (lf 401425) (lf 401425)) (lf 846777897163456660) (lf 8855446076609906933904) (lf 141303956185273)) (node (node (lf 7969822190145161560200) (lf 128655075131446) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723839311931) (lf 120960977551514) (lf 3244303)) (node (node (lf 8265006124671624741008) (lf 131956428636256) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 141300197744825) (lf 141302345490653) (lf 3490133))) (node (node (node (lf 1613957) (lf 12214255623) (lf 1613957) (lf 1613957)) (lf 11611234469) (lf 1053955576194228418) (lf 1080994218401956012)) (node (node (lf 29139004465171) (lf 105563317338136) (lf 29139004465171) (lf 29139004465171)) (lf 35737953558569) (lf 6376054807) (lf 8523735135)) (node (node (lf 120409073868947) (lf 139650460008506) (lf 120409073868947) (lf 120409073868947)) (lf 103916399665325) (lf 68725718556701) (lf 3162407)) (node (node (lf 774711505958748292) (lf 138555109113976) (lf 774711505958748292) (lf 774711505958748292)) (lf 1613893) (lf 1603340847951945764) (lf 3457381))) (node (node (node (lf 7379454313395251101828) (lf 15704342535) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702699) (lf 14832738501) (lf 141303419347177)) (node (node (lf 7822230220957683957892) (lf 116559507521576) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101717107974313) (lf 48933972287513) (lf 141304358904001)) (node (node (lf 12684861589) (lf 13422592072) (lf 12684861589) (lf 12684861589)) (lf 35738356211743) (lf 1826911) (lf 3473717)) (node (lf 89462576903014139050622984) (lf 954875284611965060) (lf 57731139051561) (lf 3449251))) (node (node (node (lf 647185) (lf 12214255633) (lf 647185) (lf 647185)) (lf 106114751783081) (lf 14966972615) (lf 138555109834932)) (node (node (lf 84628054252200188107210760) (lf 119858847760436) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9150449853405299277976) (lf 1008925627771322520) (lf 3416479)) (node (node (lf 12819095703) (lf 15033172054) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 140202833862815) (lf 3178821)) (node (lf 8560118009301034123428) (lf 114912455614661) (lf 1925227) (lf 10201636888)))) (node (node (node (node (lf 1597575) (lf 16643981317) (lf 1597575) (lf 1597575)) (lf 1053937981860438178) (lf 12175328513094859710530) (lf 62129722662957)) (node (node (lf 1450129) (lf 16107044881) (lf 1450129) (lf 1450129)) (lf 105015777091735) (lf 1531274456747122708) (lf 208915598770268)) (node (node (lf 50031738724379) (lf 139650191573046) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860077) (lf 53332555817037) (lf 3522835)) (node (node (lf 11476983971) (lf 15704342628) (lf 11476983971) (lf 11476983971)) (lf 7121298999747529801888) (lf 123709622460577) (lf 3359067))) (node (node (node (lf 581639) (lf 12886007872) (lf 581639) (lf 581639)) (lf 12685025453) (lf 6241787981) (lf 62129856929871)) (node (node (lf 46732801155093) (lf 123155503644696) (lf 46732801155093) (lf 46732801155093)) (lf 66524279136281) (lf 48934106603593) (lf 17181958334)) (node (node (lf 2214830107) (lf 119859653066816) (lf 2214830107) (lf 2214830107)) (lf 139100906021021) (lf 123709890977949) (lf 3375401)) (node (lf 1368103) (lf 55531042021443) (lf 15637995687) (lf 3391851))) (node (node (node (lf 9887797121271134814212) (lf 16643981319) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226795) (lf 1695823) (lf 1153054011597586640)) (node (node (lf 87421443301523) (lf 11275108392) (lf 87421443301523) (lf 87421443301523)) (lf 106115288719513) (lf 66526963769369) (lf 141303956250817)) (node (node (lf 2214846491) (lf 138551887888456) (lf 2214846491) (lf 2214846491)) (lf 106115691405487) (lf 53332690034719) (lf 3391803)) (node (lf 89464347826477860678582280) (lf 12027664488512300269574) (lf 66527500509225) (lf 3187075))) (node (node (node (lf 1433745) (lf 12885426193) (lf 1433745) (lf 1433745)) (lf 132504104607913) (lf 62128917192783) (lf 1040471)) (node (node (lf 101715094462613) (lf 131953475846196) (lf 101715094462613) (lf 101715094462613)) (lf 1414164371881811994) (lf 52232909840411) (lf 3547567)) (node (node (lf 35736342749209) (lf 16643981398) (lf 35736342749209) (lf 35736342749209)) (lf 9371810785588483047582) (lf 1144037465621381278) (lf 3375433)) (node (lf 8560118009301034107016) (lf 128107668906183) (lf 1630362445917274154) (lf 12214902838)))) (node (node (node (node (lf 873787397950718084) (lf 1187847) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 120410282221763) (lf 110016382146554406048989228)) (node (node (lf 1812111379) (lf 16912449553) (lf 1812111379) (lf 1812111379)) (lf 101167352037526) (lf 14832836821) (lf 1711436585126035516)) (node (node (lf 102815008792731) (lf 12482953274) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311925) (lf 68725718605909) (lf 3375385)) (node (node (lf 55528088969251) (lf 17046683748) (lf 55528088969251) (lf 55528088969251)) (lf 9445602264933327044768) (lf 8302034753247350751392) (lf 3408225))) (node (node (node (lf 1630343) (lf 14228185172) (lf 1630343) (lf 1630343)) (lf 15906349229) (lf 100344827939109294114947140) (lf 62129856913489)) (node (node (lf 117108257235091) (lf 136349643374616) (lf 117108257235091) (lf 117108257235091)) (lf 31339638497305) (lf 66526963769431) (lf 141304359002361)) (node (node (lf 4093878293) (lf 131954281152576) (lf 4093878293) (lf 4093878293)) (lf 9298023808194401632412) (lf 139103053766861) (lf 3506473)) (node (lf 11745435815) (lf 97926090784102505085681668) (lf 15570878630) (lf 3342703))) (node (node (node (lf 1286277) (lf 17046683655) (lf 1286277) (lf 1286277)) (lf 62126769446959) (lf 7449731147) (lf 1153054011328954544)) (node (node (lf 711652314142883974) (lf 138549740404776) (lf 711652314142883974) (lf 711652314142883974)) (lf 136901614297241) (lf 123709622493337) (lf 9482770506746634698944)) (node (node (lf 6375858207) (lf 123159530176596) (lf 6375858207) (lf 6375858207)) (lf 106115691372703) (lf 69825498701903) (lf 3244351)) (node (lf 101716705222823) (lf 927851487757353094) (lf 16712016073) (lf 3416479))) (node (node (node (lf 1695879) (lf 14227767313) (lf 1695879) (lf 1695879)) (lf 8855301943827497287824) (lf 123709085573321) (lf 1693419987324829752)) (node (node (lf 88520954912905) (lf 102266795671606) (lf 88520954912905) (lf 88520954912905)) (lf 105015911211163) (lf 1558297154224209946) (lf 3227913)) (node (node (lf 53330676293657) (lf 14630551642) (lf 53330676293657) (lf 53330676293657)) (lf 96716463925156082222497824) (lf 53332690018337) (lf 3490121)) (node (lf 58827831861283) (lf 128106595131529) (lf 129758144315562) (lf 14227767301)))) (node (node (node (node (lf 565253) (lf 11274616839) (lf 565253) (lf 565253)) (lf 3288703013) (lf 129206509461699) (lf 139104127639757)) (node (node (lf 10403111059) (lf 92369177608216) (lf 10403111059) (lf 10403111059)) (lf 35737953558581) (lf 121510330671253) (lf 17249050813)) (node (node (lf 120409073885339) (lf 128655343566906) (lf 120409073885339) (lf 120409073885339)) (lf 95509714816837451367415836) (lf 53332555767837) (lf 3244315)) (node (node (lf 55528894308389) (lf 139653681234026) (lf 55528894308389) (lf 55528894308389)) (lf 13356277955) (lf 9445746396616225063072) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 14630838362) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719399) (lf 15906480331) (lf 13577312605488510992464)) (node (node (lf 117108525703317) (lf 100066832859176) (lf 117108525703317) (lf 117108525703317)) (lf 66524816023593) (lf 53332287332425) (lf 141304358969585)) (node (node (lf 12684861595) (lf 116561655005256) (lf 12684861595) (lf 12684861595)) (lf 35738356244527) (lf 8265136760400524181660) (lf 3211569)) (node (lf 12282355879) (lf 117111747322053) (lf 62129454227529) (lf 3482023))) (node (node (node (lf 1679533) (lf 11274616849) (lf 1679533) (lf 1679533)) (lf 91880723694654925561987088) (lf 14027448519) (lf 2039989)) (node (node (lf 18143619768341) (lf 105565196386356) (lf 18143619768341) (lf 18143619768341)) (lf 136902151184537) (lf 123709622395033) (lf 3195139)) (node (node (lf 14966595743) (lf 136353669906516) (lf 14966595743) (lf 14966595743)) (lf 105015911309487) (lf 123710025195727) (lf 3440961)) (node (lf 128105521160357) (lf 99135754527527676485877828) (lf 136905372803241) (lf 3539325))) (node (node (node (lf 927837191354318982) (lf 14630469649) (lf 927837191354318982) (lf 927837191354318982)) (lf 1387139475112755220) (lf 132506252353737) (lf 16712016089)) (node (node (lf 7969714099905612644488) (lf 12214517814) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366643761306) (lf 122610245001371) (lf 3260685)) (node (node (lf 123708011454617) (lf 138553095848026) (lf 123708011454617) (lf 123708011454617)) (lf 11806208975238511067168) (lf 12986944728738600517664) (lf 3375445)) (node (lf 102815948431523) (lf 8560226109437932765320) (lf 68727060930667) (lf 14630821978))))) (node (node (node (node (node (lf 1597573) (lf 15704563818) (lf 1597573) (lf 1597573)) (lf 129205167055019) (lf 58829979639883) (lf 68726792478765)) (node (node (lf 663569) (lf 1187940) (lf 663569) (lf 663569)) (lf 1499191) (lf 1744981) (lf 141303956054201)) (node (node (lf 1269787) (lf 131953610063926) (lf 1269787) (lf 1269787)) (lf 33539064504365) (lf 122060489179290) (lf 3260687)) (node (node (lf 2885984291) (lf 136354475212896) (lf 2885984291) (lf 2885984291)) (lf 106115691323553) (lf 141302345490649) (lf 3359063))) (node (node (node (lf 73735) (lf 12214919222) (lf 73735) (lf 73735)) (lf 12684992683) (lf 1679437) (lf 1135037413930401964)) (node (node (lf 46731190509587) (lf 109961363914776) (lf 46731190509587) (lf 46731190509587)) (lf 35737953558553) (lf 12617996333166656798742) (lf 8523604031)) (node (node (lf 837756402579759250) (lf 109964048269376) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665309) (lf 123709890978005) (lf 3211559)) (node (node (lf 810740302977712260) (lf 139654620758136) (lf 810740302977712260) (lf 810740302977712260)) (lf 55530236715075) (lf 1603338648727093284) (lf 3506533))) (node (node (node (lf 237585) (lf 15704580202) (lf 237585) (lf 237585)) (lf 11879702695) (lf 15906480325) (lf 141303419347121)) (node (node (lf 7822230220957885309060) (lf 11274993704) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101717107974297) (lf 66526426865689) (lf 141304358772929)) (node (node (lf 14832345237) (lf 128656283091016) (lf 14832345237) (lf 14832345237)) (lf 96114251527134608588390430) (lf 53332690034775) (lf 3506485)) (node (lf 89464347826477860678582308) (lf 1630279) (lf 66528037642313) (lf 3473785))) (node (node (node (lf 385055) (lf 12215001142) (lf 385055) (lf 385055)) (lf 132503030849705) (lf 999913480378728646) (lf 1040505)) (node (node (lf 84628054252200188107194376) (lf 123157382692916) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1531963) (lf 1117015867454554264) (lf 3449251)) (node (node (lf 14966579351) (lf 819286) (lf 14966579351) (lf 14966579351)) (lf 140200551833775) (lf 140202699612367) (lf 3162439)) (node (lf 8560081976655523119240) (lf 128106595147973) (lf 61030211084363) (lf 11275378728)))) (node (node (node (node (lf 1335443) (lf 16644087928) (lf 1335443) (lf 1335443)) (lf 1053944579064430763) (lf 113813212455107) (lf 68727060930637)) (node (node (lf 1712273) (lf 16107315312) (lf 1712273) (lf 1712273)) (lf 105015642742935) (lf 1531272257522401300) (lf 208915598770236)) (node (node (lf 50031738740763) (lf 105565599039546) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860061) (lf 68725987057755) (lf 3227925)) (node (node (lf 93469629776035) (lf 16107044964) (lf 93469629776035) (lf 93469629776035)) (lf 9445602264933595545776) (lf 141302345441441) (lf 3391835))) (node (node (node (lf 1122439) (lf 13422362631) (lf 1122439) (lf 1122439)) (lf 15906250925) (lf 6241755205) (lf 62129856929839)) (node (node (lf 46732801187861) (lf 10201366552) (lf 46732801187861) (lf 46732801187861)) (lf 35737953542185) (lf 66526426882133) (lf 140754602934462)) (node (node (lf 1946378261) (lf 123158187999296) (lf 1946378261) (lf 1946378261)) (lf 106115557138605) (lf 121510733455565) (lf 3408169)) (node (lf 10846928735012546469894) (lf 55530505183301) (lf 1900742) (lf 3457387))) (node (node (node (lf 1286289) (lf 16644104312) (lf 1286289) (lf 1286289)) (lf 12819226791) (lf 5436465227) (lf 1153054011597586608)) (node (node (lf 100615582834835) (lf 128654135607336) (lf 100615582834835) (lf 100615582834835)) (lf 136902151184567) (lf 66526426767385) (lf 141303956119745)) (node (node (lf 2214846487) (lf 139651399532616) (lf 2214846487) (lf 2214846487)) (lf 106115691405471) (lf 53332690001999) (lf 3440955)) (node (lf 89464347826477860678565896) (lf 13490512067) (lf 16712081641) (lf 3219847))) (node (node (node (lf 1695889) (lf 12886089792) (lf 1695889) (lf 1695889)) (lf 7084346957107568115856) (lf 53331750395977) (lf 1040439)) (node (node (lf 119307280507029) (lf 136351522422836) (lf 119307280507029) (lf 119307280507029)) (lf 1414163272302936090) (lf 1558297154291458122) (lf 3383707)) (node (node (lf 53330676293663) (lf 16912449622) (lf 53330676293663) (lf 53330676293663)) (lf 9371806279240076607646) (lf 1144036915530023070) (lf 3408201)) (node (lf 1400875) (lf 128107132035269) (lf 15839617226) (lf 12483338298)))) (node (node (node (node (lf 73733) (lf 1187975) (lf 73733) (lf 73733)) (lf 3288703019) (lf 129206375243971) (lf 139104396091627)) (node (node (lf 1234000593027235859) (lf 16912621692) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 855785096552431766) (lf 14564368581) (lf 1711436585126035516)) (node (node (lf 120407194837147) (lf 119859250413626) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311917) (lf 51133398294557) (lf 3408153)) (node (node (lf 55528894275619) (lf 131957099724906) (lf 55528894275619) (lf 55528894275619)) (lf 9445602263833815416992) (lf 9445746397716005191840) (lf 3440993))) (node (node (node (lf 1122313) (lf 704519) (lf 1122313) (lf 1122313)) (lf 8707709976289488486564) (lf 14027432139) (lf 62129856716849)) (node (node (lf 117108525670547) (lf 138548666662936) (lf 117108525670547) (lf 117108525670547)) (lf 66524279119913) (lf 53332287348761) (lf 141304359002353)) (node (node (lf 85837127663781805736280084) (lf 136352327729216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298023808193998979228) (lf 139103053766813) (lf 3522857)) (node (lf 12282306727) (lf 97926681079912863791333380) (lf 1622182) (lf 3408241))) (node (node (node (lf 1417349) (lf 17046757502) (lf 1417349) (lf 1417349)) (lf 35737416605737) (lf 6375989319) (lf 9445818463007429755056)) (node (node (lf 819742003801809030) (lf 139649252048936) (lf 819742003801809030) (lf 819742003801809030)) (lf 136902151184565) (lf 119311307448473) (lf 9482761497348356702400)) (node (node (lf 10805829787) (lf 14227898452) (lf 10805829787) (lf 10805829787)) (lf 140200686117047) (lf 69825498701855) (lf 3309887)) (node (lf 97318121824393) (lf 1646665) (lf 16712016041) (lf 3441021))) (node (node (node (lf 1433759) (lf 14228267092) (lf 1433759) (lf 1433759)) (lf 1482805) (lf 132505178595529) (lf 17249018089)) (node (node (lf 119307817394325) (lf 105565330604086) (lf 119307817394325) (lf 119307817394325)) (lf 104466222637226) (lf 122610379350219) (lf 3178765)) (node (node (lf 87045020344130017658339344) (lf 128657491050586) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11806208975238779568176) (lf 53332689952801) (lf 3162443)) (node (lf 10994520702001000833058) (lf 128107132035209) (lf 15772237994) (lf 14228168788)))) (node (node (node (node (lf 1122437) (lf 11275395112) (lf 1122437) (lf 1122437)) (lf 4094009381) (lf 129207314800843) (lf 139104127639725)) (node (node (lf 84672462880915) (lf 98966247473176) (lf 84672462880915) (lf 84672462880915)) (lf 31339772813353) (lf 14832803989) (lf 141304224653533)) (node (node (lf 102815008776339) (lf 131953878499386) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187765) (lf 68725987057741) (lf 3490077)) (node (node (lf 55528894341157) (lf 136355548954736) (lf 55528894341157) (lf 55528894341157)) (lf 13624713411) (lf 59930430971973) (lf 3375461))) (node (node (node (lf 110512261243017) (lf 15033171975) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 14027432133) (lf 13577312605488510992432)) (node (node (lf 117110136316053) (lf 102265856147496) (lf 117110136316053) (lf 117110136316053)) (lf 66524816023577) (lf 66526963769429) (lf 141304358969569)) (node (node (lf 14832345243) (lf 13422477384) (lf 14832345243) (lf 14832345243)) (lf 35738356244511) (lf 9298167940976811278492) (lf 3375413)) (node (lf 6715398561535624495238) (lf 918844288368394372) (lf 62129454227497) (lf 3252619))) (node (node (node (lf 918828892453732484) (lf 11275477032) (lf 918828892453732484) (lf 918828892453732484)) (lf 91882494582086001678942224) (lf 14966989007) (lf 2072789)) (node (node (lf 48930482233365) (lf 109963242962996) (lf 48930482233365) (lf 48930482233365)) (lf 136901614182553) (lf 136904298930329) (lf 3219847)) (node (node (lf 10671579287) (lf 138552693194836) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 140202833862875) (lf 3473729)) (node (lf 101716705222793) (lf 99135754491495030974873608) (lf 132506789159081) (lf 3383707))) (node (node (node (lf 1187857) (lf 14630920282) (lf 1187857) (lf 1187857)) (lf 1387141674136010772) (lf 8265082710607389065360) (lf 16712016057)) (node (node (lf 7969822190145161576596) (lf 119858981978166) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104466155389082) (lf 122060556427466) (lf 3326221)) (node (node (lf 7084274890716363292816) (lf 139652607492186) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11806208974138999439392) (lf 12986944728738600452128) (lf 3391829)) (node (lf 129204227498147) (lf 8560262142083443769480) (lf 68726792478821) (lf 15033475168))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25744b684ab130d 0x12fc25789649357 0x254425a8954897f 0x237225fc9ab097e) (w 0x250a4d5c2a30552 0x24fa25cc4b50972 0x12e625c89650992 0x23dc264c2bd1179)) (q (w 0x26be15988f6935b 0x26c635c866912c9 0x1a344d9c6e70fad 0x26de3818068936b) (w 0x1a436e87cf0e05 0x106c1d149b98002 0x26f61d889429377 0x26c632c89b1130d))) (q (q (w 0x18244dfc3150d1d 0x270e18f82f89383 0x107c4e2c56709fd 0x187c30e805e938f) (w 0x1b643e686f68c3b 0x2726000861f809a 0x24e5c4210be9 0x1b7c37c46d98db2)) (q (w 0x1c0c37cc04d0dbf 0x8d421e805e939b 0x17a4e7c5f10bee 0x67c30f49d18a6a) (w 0x1ba43d2461f8002 0x2756092850093a7 0x1e844ebc7d50f81 0x276e35b86aa93b3)))) (q (q (q (w 0x1aaa4eec43d0a09 0x1f7c3d549df8d7a 0x17a44f0c7d10f57 0x17a24f1c5ff137e) (w 0x17ec2f549e58bfe 0x27a610485f693cf 0x27ae3bb87cd0ec9 0x169a0fbc23b03ed)) (q (w 0xc2c13c49ed8762 0x27c62e885b493df 0x1daa4ebc9d70e81 0x19d2382c7050f7e) (w 0x1bac3ba476b8f8e 0x6c00c827c8eeb 0x1bbe377874a93e7 0x1ca23a5c9f30fd1))) (q (q (w 0x143c34847298f7e 0x27de4e9874493eb 0x1d1a4fcc7d50efd 0x9f43c289fb8f3a) (w 0x1e943de878293fb 0x1e124ffc48f0f4b 0xb1414a46eb8dd6 0x1f543a0827c9403)) (q (w 0x1d2637687489407 0xa5a502c5270a01 0xa4a503c2cb06ae 0xd444e14a098586) (w 0x28363ea87d29417 0x1ba43994a0f8f82 0x284e18286909423 0x1d7a50ac2c90525))))) (q (q (q (q (w 0xca417c46e98dd2 0x1c0c3e7871a942f 0x1d72381c0690226 0x1f0a38dc7c30f8a) (w 0x1ba41be4a198dce 0x1e7438c46e98e66 0x1cce3ea87a08e33 0x1d6c50dc7d50e81)) (q (w 0x287e3738796943b 0x2802510c24f00f9 0xd8417c4a01836e 0x28960db85b09447) (w 0x1e02513c34b0525 0x26cc3a14a299366 0x28b61ab8a089457 0x1cc2517ca2b0d21))) (q (q (w 0x1bb439b47318f8a 0x28c609282fe8e6f 0x28ce3bf87d50f29 0xbb251ac54709e1) (w 0x1b8c3854a378616 0x1dfc24746e380d2 0x1e1a385c7c10dca 0x1f143c447878fbe)) (q (w 0x28e63ea872e8f13 0x1f0251dc1b70529 0x28fe33a8a3d93f2 0x16da385c70b0ce9) (w 0x1ef43b94a41835a 0x290e2e885b08ee7 0x16ba51cca390e81 0xd5c3574a4587a2)))) (q (q (q (w 0x292623b8654948f 0x2742525c3590d61 0x171446849d18a6e 0xe40734a4d9292) (w 0x29344c74a4f856a 0x253c2e28994949b 0x23c313865694a3 0x2332529c05100a6)) (q (w 0x251252ac5cb0b7a 0x293452a88c30b7e 0x295622283c2949b 0xa4252bc4db12c9) (w 0x6e42d84a598596 0x29760db81ea94b7 0x1641984a5f8596 0x10e41e143318666))) (q (q (w 0x1f343bb4333873e 0x67415a827c8eef 0x27dc2d24a61815a 0x29960ce8a6114c7) (w 0x44420484051391 0x7d427884ef021a 0x1e942454a6783e2 0xec4535c5a314d3)) (q (w 0x168c4da87a294db 0x29be056827a936b 0x21ea538c3150d21 0x29d64498a738cd2) (w 0x1b6253bc5ff0d19 0x27fc2d146d98db6 0xec42de80ad0db7 0x21cc42d888f0bfe)))))) (q (q (q (q (q (w 0x21dc4318a53110e 0x197433e84db09be 0x23453988930cb6 0x294e44b84a91116) (w 0x19e453cc6691125 0x168a529c87b14a6 0x29f62e08a7b8762 0x123253fc6671135)) (q (w 0x138442d8a81815a 0x16f453d4a838952 0x1e043d18a8310e6 0x223c34687d70dce) (w 0x19f433c88630cae 0x17fc53988930cba 0x14c02888870c4e 0x146c445808f011a))) (q (q (w 0x1b9e5298883112e 0xd5c529c1b714b1 0x219c42f889b14e7 0xa8c15b866710de) (w 0x219a151c6750566 0xe4a541c1eb036e 0x196c53a4a8586a2 0x1b9e3738877150f)) (q (w 0x22c1c986bb14fd 0x2a2632c8893011a 0xd5c545c66b10cd 0x224c333889b151b) (w 0x217c52f8a8a951f 0x22415185b90b86 0x19645474a5f811a 0x6744f64a899512)))) (q (q (q (w 0x17442e9887310be 0x2a243734a8f8b72 0x216c16c885e9513 0x9ec13c80ad033a) (w 0x1d0454683950536 0x1f04372808d0116 0x2a34356474194be 0x1bde37b804c94bf)) (q (w 0xc0434e874114fd 0x196444984a91512 0x21dc443866110c6 0x19d23a0c6e70cbe) (w 0x27641514a898566 0x223c43985fb14fa 0x6dc0f385d30bb2 0x2240c8819d10be))) (q (q (w 0x2a2444942a3811a 0x276633088630cb2 0x223c54786b70cad 0x1e842d285f90bf6) (w 0xa8c4ec87c10dca 0x199c335889b10ce 0x1964449808f011a 0x197c43b866110c6)) (q (w 0x1952151c88b110e 0x29fc047808d0d6e 0xa8c2dc85bb111e 0xa8e32c8893110e) (w 0x1e86159830304f1 0x1b9c3a082a310dd 0xc0c1bc42a38952 0x1d06056848e8dcf))))) (q (q (q (q (w 0x87e10f821d06fd 0x1b72445c9cd00d1 0x2ac07046dd8f9e 0x17fc347417182e2) (w 0x27661d8848e939b 0x180630083b30b45 0x190a53fc3af0b45 0x11cc31e4a8988e6)) (q (w 0x2a3e2eb885e951b 0x1a524d9c9b30f45 0x2a4628d848d1452 0x1d82549c66d1135) (w 0x109428346ed8dda 0x2a5633388928ec3 0x21ea54bc42509fd 0x6ec2db4a998cda))) (q (q (w 0xa6c1568a829537 0x2972541c08d0112 0x2a76046808905a6 0x122a54fc5470af5) (w 0x157c2cc4aa18762 0x2a9612d863e9547 0x221a553c1750af9 0x287c3e14aa99542)) (q (w 0x21ec32c8a788f87 0x150c2af8540943f 0x2a4c029804f143e 0x27dc4f64aab90f6) (w 0x224a556c19d04f2 0x11cc2bd4aaf8cb2 0x9f2559c4bd1563 0x13045534ab5815a)))) (q (q (q (w 0x1c163828068956f 0x169255cc5cf0ca9 0x28343ca4abb833a 0x2afe2be8691157b) (w 0x196c4494ac1862a 0x1b943e9868c9587 0x2aac3348ac28dcb 0xc2c34847d390f6)) (q (w 0xd5c16783949557 0x2b0e360808d0116 0x17aa562c66b1125 0x17ec2d249e193c2) (w 0x2b263a1827a958f 0x2b2e00881250ec1 0x1e6a566c5fd0d19 0x2a0c42f479b8f3a))) (q (q (w 0x1f0c33a4a838582 0x14f23e1c1750afa 0x12560278053092a 0x162c3e986ab1525) (w 0x27ec13d4495892a 0x1f0433a458b8f0a 0x27ee51f848c8f0b 0x166a24ac49510f5)) (q (w 0x11cc1ee4a3f8d72 0x1b26364859a9527 0x226a3ddc7bd0f75 0x19a433688930d7e) (w 0x2b462678674959f 0x284c507ca0f0ce9 0x2b5650c867495a7 0x133e4e084cf141d))))))) (q (q (q (q (q (q (w 0x166c507cacf10f5 0x22c02780530a7e 0x14fe3e9808f092a 0x23c04685f90ca1) (w 0x2ac62598ab095af 0x17aa29fc65f0a7d 0x2a5444d4ad994ce 0x14f42a08a3f0d92)) (q (w 0x13c02984950a7e 0x12563e9808f0116 0x1dc229ec09d05f1 0x196c2a1453f8f8a) (w 0x1f5c3e28ac88d93 0x2a561b586b28ee3 0x16923d1c7c50f45 0x16f43468ac99366))) (q (q (w 0x121c567854295b7 0x1964029887b009e 0x2b7632d8876959f 0x166c3644acf959e) (w 0x23c045804f00a6 0xa8c32c8acf0fa6 0x226c2a88ab28547 0x1ad43554acf911e)) (q (w 0x1f543ca8acf15bf 0x12cc1d8848b0efe 0x14ac298888310ee 0x21ec24a87d30a12) (w 0x175443988870b9e 0x18f437287b6959f 0x13c2b886c88dcb 0x29b2570cacf00a6)))) (q (q (q (w 0x220c2938877095a 0x2b3c44b860915c2 0x1754443888f10e6 0x21ec28485b90b9e) (w 0x1afc3554a6d892a 0x18a43658654959f 0x16bc1ea84210bde 0x1e063e2878095c3)) (q (w 0x2b8e3468a290915 0x2b82572c6090762 0x205c037805307ae 0x29b4047808d00a2) (w 0x14615184950a56 0xffc20083cf0785 0x149c028887309b6 0x23c04487e300a6))) (q (q (w 0x1b22028ca6d092a 0x13c02980510cb2 0xa8e12d864280a3 0x169a24ac3610531) (w 0x1c4a295c48b0f4a 0x1a406587070f66 0x1aac1a886d68d93 0xe7c21247138d66)) (q (w 0x168c4fb82788f4b 0x1f3438047e3833a 0x205e427807c8e03 0x14aa536c3690d5d) (w 0x2b9e0ce8ae18762 0x2b82574c4bd1541 0x1ab2570c19d097a 0xcc5104aeb86c6))))) (q (q (q (q (w 0x1f543bf848a9443 0x29ae25e8a6a8eff 0x2bb648e83051265 0x2bbe1aa80d10525) (w 0x1892578c4ab0915 0xa62312c05b00b2 0x19ac47e4af38376 0x19c448a4af58cd2)) (q (w 0x19b44864af791ea 0x19c44b84af991fa 0x2a9257ccaf90cde 0x6dc1484afb8b7e) (w 0x1d9e3e6876695fb 0x1886310805d0c45 0xbfc17b813d139d 0x2bfe50687b68c47))) (q (q (w 0x1a22580c63f0d1e 0x18245804b038bc2 0x2c1e10482f6960b 0x1a32584c67111f5) (w 0x13840814b0b8a1e 0x63417b4b0d807e 0x2c4601f80fa961f 0x312589c18b0351)) (q (w 0x1a2258ac09b0276 0x1cf22f0c5e109c2 0x1b7e12e804d0dbe 0x239ec50f1599) (w 0x19c44a846dd8dba 0x193c2218654962f 0x16362c686568887 0x1a3a32bc50f12a5)))) (q (q (q (w 0xc6c3484b198bfa 0x1c040344b1b8a42 0x186430d805e8e03 0x2c7e0b182f8963b) (w 0xe42590c1f904a1 0x1f543d64b238272 0x1d0e3e287428f5b 0x1eba3e2c03f0209)) (q (w 0x107c2f747af8f7a 0x2c9622f86548f7b 0x150c593c05d066d 0xac41bc4b298292) (w 0x88c1394b2b82ea 0xcce0128332965b 0x2c523d2c4390f49 0x8c0d34b158042))) (q (q (w 0x69601181a4834f 0xf120d4c0230351 0x941df43c5804a 0xf0e01283c2877f) (w 0x6aa0c1c08b0305 0x23413941ab8046 0x31e01080c684e7 0x6fa06cc03101b1)) (q (w 0xc406b41bf8066 0x35601880d481af 0x7da0c0c08b0301 0xbc02141f7842e) (w 0x10601780408087 0x5fa0c2c08b0309 0x23413a417f8116 0x9be046826e842f)))))) (q (q (q (q (q (w 0x312138c08d04e1 0x8406140c58042 0x30601080c08187 0x120a13ac08f0901) (w 0x23c23f4481811e 0xbe017804488ff 0xf52022c0250781 0x23c24243c1806a)) (q (w 0x120e0128a5487ab 0x2cb2242c5d71539 0x8945894a55811a 0xee00b803a953b) (w 0xed201ec0170079 0x741db43b5803a 0xf2e01683ca876f 0x6ba1e6c02d0799))) (q (q (w 0xa406541af8056 0x68600d81a08197 0x2c212ec08504b9 0x1ae44d840b18032) (w 0x5e604181789363 0x97a0bbc08302ed 0x1b14525425f810a 0x2bbe1668aee9497)) (q (w 0x1782586c2df1619 0xac40b845e185be 0x2b6e3048ada82e3 0x2556c5c51559) (w 0x1bf402640018dc2 0x1bee37d804c8dc3 0x1a2026c6ff0099 0x1c2403446fd8e0e)))) (q (q (q (w 0x25e386809680d3 0x10d209bc71f026d 0x1e743c544358ef6 0x4de3ce81368dff) (w 0x25a383c7630ea1 0x1f7c3c640978ec6 0x1c363ea874c8e13 0x1c9238fc7d50f1d)) (q (w 0x1f3c39c47258f9a 0x1d363e787788e73 0x1c3a37ac7bf0de9 0x1efc391470f8f7e) (w 0x63df80008e47 0x1bf2370c7b30dc1 0x1e4c03446fd8f66 0x1363ac804c80d3))) (q (q (w 0x52018c0310029 0xcc00a407580ea 0xd601a80148067 0x52038c0710029) (w 0x20f400a407380e6 0x1d6641480148ea3 0x523b1c81f0029 0x206c00a47799086)) (q (w 0x1e2e41180148ef7 0x523c6c8310029 0x215c00a478f908e 0x1e7642780148f27) (w 0x523d9c8530029 0x20b400a47bf904e 0x1f3e41a80148f9b 0x523eac8390029))))) (q (q (q (q (w 0x2403e40159096 0x2e005807c8013 0xea006c00d00f9 0x9c01e403b804e) (w 0xee040803a807b 0x10a01ec0810079 0x7c0204043803e 0xbe00f802e8083)) (q (w 0x2a7203ec24514a9 0x1ff43a847df8046 0x1d663f787588ea3 0x1de23b1c7e70ec5) (w 0x1f943bd47799006 0x1e2e3f5878a8ef7 0x1e3a3c6c7f30f19 0x204c3c9478f900e))) (q (q (w 0x1e76407879c8f27 0x1efa3d9c8110f65 0x1fc43e647bf8fda 0x1f3e3fb87ce8f9b) (w 0x523eac7fb0fa9 0x12ac54840159016 0x1ff60cd85a48fdf 0x201e0ba82bb06fd)) (q (w 0x20462f782290bed 0x206e19d82a506ed 0x207e157819d04f1 0x13dc299881100bd) (w 0x209e0ce89ee9047 0x20a644f82d511b1 0x20b62f788110c51 0x20c601a80330b6d)))) (q (q (q (w 0x1a3a41ac05b024d 0x182441388399456 0x12dc45a483d8616 0x178a421c98712da) (w 0x211e2d885b707da 0x12d625a84cd1155 0x8bc425c2230be1 0x14bc411484f84e2)) (q (w 0x12ec45648238fa6 0x263225ac4b512ca 0xba429c5fd0c12 0x17244c8402f8112) (w 0x12d442148578b7e 0x29560b380d49087 0x15b2548c6450bdd 0x15b254ec07500e2))) (q (q (w 0x17fc4c74b1380ee 0x168a429c853132e 0x168c4ca4b2d8bfe 0x2cc60b18126965f) (w 0x2cce4ce85ff1329 0x143c4bb4b2f965e 0x117c1ea4b359306 0x35e0b380d687ab)) (q (w 0x2cde23284630745 0x16ba59cc5c30f85 0x20441054b3b8ba2 0x2cf603d84630bee) (w 0x16da59fcb1d0bdd 0x143c4bf4b418372 0x17fc4814b439316 0x11b44454b45920a)))))))) (q (q (q (q (q (q (q (w 0x8243114b4788e2 0x23042df89349693 0x117c23283fe9697 0x261c287897a969b) (w 0x2d460fd85f2969f 0x262c4b8854712fd 0x152c2a8896296a7 0x25cc2ac896496ab)) (q (w 0x207a5a9cb5316aa 0x151c4a84b558606 0x238a5abc95512a6 0x122a5acc8e50a8e) (w 0x259a5adc5190766 0x2d7e4ca8b5d8cda 0x25845b0c66d12a1 0x2d9633688e296c7))) (q (q (w 0x1eae38487ab15b1 0x34004800b0ea1 0x151c4ba475190fe 0x160243fc98112ce) (w 0xf8256cc0870106 0x4444e44b6788e6 0x2dae064829296d3 0xdda5b6c671120d)) (q (w 0x222a5b7c25b055e 0x142c2464b7188d6 0x12ac259893c96e7 0x2554256894296eb) (w 0x299c1754b7596ea 0x26e2533c74f0f22 0x66413c4b77829a 0x2dee12d837696f3)))) (q (q (q (w 0x18f2237c46f0af5 0x22725bec4730c56 0x13045404b7f815a 0x11cc265857a9703) (w 0x2e162e289ec9707 0x2e02237c51908dd 0x26425c3c0ad13fa 0x118c3d24b898762)) (q (w 0x1c0e12087029717 0xf8a5c6c19d0b55 0x240194b8f8072 0x2bc13d4b91801a) (w 0xde25cac3091727 0x17c25cbc30302de 0x287413d4b9983fe 0x2e760568b2b1737))) (q (q (w 0x26325cfc3411261 0x25a25d0c98f0c56 0x16aa5d1c96b0c56 0x12ac2464ba58762) (w 0xea61d4848a974f 0x2e725d4c58b0919 0x6341054b9d8606 0x293c2bc83e29757)) (q (w 0x130401c83b11542 0x1bac3a28773015a 0x260a2bcc7470e32 0x1b723a3c9850c56) (w 0x23b21d4c6f70752 0x26da527c8eb0c56 0x12321d4c7010752 0x2bc13f4bad8152))))) (q (q (q (q (w 0x11ae2358580975f 0x2ec63ed879b0af9 0x2c25d9c00b0f39 0x2c3b140b1812a) (w 0x195e28d8656976b 0x24006800b0f15 0x5d41bc4bb790c6 0x2dc0a54bb9860a)) (q (w 0x1a3c10d82ea8297 0x7bc2f8421b861a 0x2a40a98702861b 0x54e13d82ed05d6) (w 0xb40138b67105d 0x2d9e386875a8e07 0x2eee09d809b0181 0x15f25dec1bd0b6d))) (q (q (w 0x1c82216c581085a 0x2f060bb8bbf8dfa 0x23325e1c1630a09 0x4342784bc58b76) (w 0x2f2642b88d2978f 0x2f1a5e5c3031655 0x2f0c27f4bc78a22 0xe741f383be9787)) (q (w 0x2f3e5988504979b 0xd045b7c30316dd 0x2e761588b9c97a3 0x15ea5a3c087168d) (w 0x29ba5e9caab157a 0x28ac5554bd5856a 0x2f66050810097af 0x18f20bccbbf02f1)))) (q (q (q (w 0x1bea5dfc4710862 0x2f6e30686f58dea 0xefa5d8cbb11555 0xdf25eec39f0872) (w 0x1a321bec2bb02ea 0xabc49b4bdf957a 0x144c2454be1856e 0xecc3058b8c8a27)) (q (w 0x2ebe1848bae97c7 0x2f96045808f0b35 0x22c04787d30b39 0x1e8c2d247d397ca) (w 0x2b1e0ce8ac697cb 0x2f9e1d084610781 0x29ba5f4c5bf158d 0x9541bb4a6f8562))) (q (q (w 0x1c1e38387dc97d7 0x2fb63e8870909dd 0x255a5f7c6090c79 0xb340824bf18cb6) (w 0xf8c4384bf382fa 0x264a5fac0870102 0x5f40824bf78762 0x2c006803097f3)) (q (w 0x28e051827a97f7 0x2ff60db82d303d1 0x2ffe18585151751 0x184e18c86130d1d) (w 0x17a30fc1970c3d 0x140428381490876 0xed621483b49803 0x1eda601c15d02fd)))))) (q (q (q (q (q (w 0x301e57d8c058e66 0xbfa604c19d17c9 0x2a02605c2f9044e 0x11f42ce4c0d8962) (w 0x304623e83fe981f 0x12c4056858b091d 0x304e08e85048b17 0x2e0260ac4b10e81)) (q (w 0x1643134c178a16 0x67c2d24c1980b6 0x307633887fa9837 0xdaa60fc15d0305) (w 0x118c2824c2182c2 0x309633687fa9847 0x309e1d983ad1391 0x176c3b18aad0fe5))) (q (q (w 0x1c00280030bba 0x30ae5ef8ab09853 0x5d45408a330af9 0x5640c14a818956) (w 0xdda616c1050202 0x16fc12d8be50eba 0x96c40d4c2f833a 0x30a661488029037)) (q (w 0x9ea618c7d70d1d 0xc5455648399072 0x30d660487629867 0x18244df87d70bae) (w 0x1b3c36587f1002a 0x16e400380050006 0x30e62ea878c986f 0x30ee508825b038d)))) (q (q (q (w 0x7a40f6824704e5 0x15e02b801f0046 0x15e60ce857904f9 0x276a61ec6690ff5) (w 0xd5c3564c3f8ac6 0x310e10385f09883 0x1aba622c5471561 0x9941284c478abe)) (q (w 0x312e35c86aa9893 0x28f651e85090919 0x2ffa5cbc33f172d 0x1b043564bff815a) (w 0x2fe626f8bf8989b 0x162a627c5230d19 0x1fec3bd87f30762 0x1400184df09b6))) (q (q (w 0x1b843a94c51800e 0x1d4e23085b68dc3 0x2e12629c1bf0b6d 0x176c3444c55833a) (w 0x67456d4c578d9a 0x15e6056857898b3 0x11aa62dc6090d2d 0x13045d4446b8a9e)) (q (w 0x153e18a80ad0a36 0x1b9a62ec33705f1 0x2e4a373c29d0676 0x83417e43138626) (w 0x81c1b182fe9727 0x1d6c5068a7098bf 0x318e19c86b298c3 0x16c201dc6f50075))))) (q (q (q (q (w 0x146c5554c658ba6 0x2de61888b7898cf 0x12323f6cc1d0fd9 0x14543484c1d8a2a) (w 0x90c11e837698d3 0x31ae3628c40847b 0x1a3c636ca0d0eb5 0x2c02638c37718df)) (q (w 0x9ca639c25b062a 0xd5c57e4c758492 0x31e633487d498ef 0x7c01185d717f9) (w 0x146c24540238fda 0xd5c6264bfd8762 0x30f440787ed18f7 0x31fe01187e698fb))) (q (q (w 0x1e2c63e87f1055e 0x1c61e880f0cba 0x204a407c0050006 0x1e72407c80f184a) (w 0xc0028c3d987a 0xd843564c81800e 0x320632d8c809907 0x154010801f1859)) (q (w 0x15632c87b28043 0x1fc44078c2d8a9e 0x19743c58c810fee 0x32160028003000e) (w 0x1d64643c6bd1905 0x1f5c62d8aab1016 0xc5428d8af10f02 0x1fcc1d886590f66)))) (q (q (q (w 0x1f9401084e10ff6 0x15c46128813190a 0x200c64087f70fe2 0x1c32e878b0fda) (w 0x30d2010c0050006 0x18244e087d70046 0x200c00380050006 0x8c614880a8047)) (q (w 0x1e2c18a86890b72 0x1400180070cba 0x1e2c18a880318a2 0x1400180070cba) (w 0x32043fb80210ffe 0x1d8a3f9c80f0fe2 0x5402b80230b7e 0x200c3f986cb186e))) (q (q (w 0x1c32e878b0fe2 0x843ff80050006 0x1c002800300aa 0x1c0028003187a) (w 0x15635b86ac8043 0x1ab202bc51b15c9 0x204a3c5c3570d76 0x860108c2518fa)) (q (w 0x1fce18d80ab0501 0x1e723fdc7d714e1 0x84169881398f2 0x1c00280030fda) (w 0x6b42d847e78fce 0x96c2df81c7184b 0x30a6401819d101e 0x202c23e8c2d0ffd))))))) (q (q (q (q (q (q (w 0x9400f84011852 0x1e342ea8a030e5e 0x1c00180050762 0x9dc06d81c105ca) (w 0x1f9c0ce83710042 0x1a040568803101e 0x9dc06d81c105ca 0x7e3f383710042)) (q (w 0x961d889ff18a9 0x27f4056801f091d 0x200c40787e7033a 0x286c530401f815a) (w 0x1d8c2e186750f82 0x1f3416782cb0f3a 0x1c0028003003e 0x200c010880f0fda))) (q (q (w 0x1a062e98a24803f 0x30223b1c5bb0ce9 0x57c06a47e78b7e 0x203e64087ce9017) (w 0xc0038005003e 0x1fac1648c3c803f 0xc01087ed003e 0x30f200fc007000a)) (q (w 0x8400f87e505aa 0xc00380050fda 0x865eb89ee803f 0x1c0028003101d) (w 0x1dec25887d48fcb 0x1c002800305aa 0x1fb63f2801f0fda 0x1fc400a85bf0045)))) (q (q (q (w 0x1400186cf0d96 0x1f5200ac803000e 0x1c0028003095a 0x1ecc00a86891872) (w 0x1400187ed0cb2 0x1f9400f84a9000e 0xc25587d4802b 0x31fa011c007000a)) (q (w 0x7c01187ff002a 0x12bc3ea40158fca 0x1f9400a879d0047 0x7c00380050006) (w 0x1e7401187f6802b 0x14001865d0cc6 0x543f5801f000e 0x162ee86888007))) (q (q (w 0x92003c4db18ad 0x65c13e4015815a 0xb2c1a58afc803f 0x66c0ca89c88047) (w 0xecc1d6861e804b 0x1a5e18a86968c3f 0x1e4a3f2c5510af5 0x20c23c9c79d0cce)) (q (w 0x50c0c047eb8006 0x896112820a8303 0x108a3f6c13d024d 0x135c07e47f18872) (w 0x1ffe22383be8fef 0x2a8a1dbc765076d 0x18723b2c08f0116 0xc4e7461d8006))))) (q (q (q (q (w 0x17e001805e9007 0x2c72407c00313a1 0xc31148318006 0xd600180348c47) (w 0x1d2019c0030065 0xc01840758006 0x1c600180708063 0x2cfa411c0031045)) (q (w 0xc54e49c98006 0x1ce0018072939f 0x2e424e8c0031691 0xc5fd49fd8006) (w 0xe0018c0093ff 0x218a501c2591115 0x1f2c3768bcb0cc2 0x2a7626682bf0ec6))) (q (q (w 0x2a8e0b9851d0af9 0x2c00680090ef5 0x28cc246477b90b6 0x28ce25580af1546) (w 0x185258ecc230a01 0xd2026c04d0f62 0x16bc2d883cf0376 0x16aa3d8c5d10c2b)) (q (w 0x167259fc01d0036 0x1efa5a4c47d0da2 0x219c0058009001a 0x2e461ac86ac8f7f) (w 0xd6c3574bd78d76 0x18463088a7e97f7 0x174c600c1b50b61 0x11f426885929847)))) (q (q (q (w 0x11240a4805e9853 0x29ee2fd8a7a985b 0x17a371c6e30f69 0x123a3dac325064e) (w 0x17ec2f44c358f02 0x6745318b54986f 0x7441c64a638b8a 0xbe40c68139034a)) (q (w 0xb0c142829105ee 0x270a0e8c0590696 0x7461a581d10276 0x414081809901b1) (w 0x30f658781be9873 0x2a16046808b1509 0xec431e8c050b45 0x28345664c5188e6))) (q (q (w 0x31e6092850498b7 0x2b3253dc5bd14f5 0x31b41bc4c7d8a36 0x320628a868c98ff) (w 0x26d2642c5fd15c5 0x157c3a849b58c12 0x1bc28d85151106 0x9ea644c06d00d6)) (q (w 0x17fc2d24c8b862a 0x323e09282fc991b 0x2a22648c16d06f1 0x7642f1437386e6) (w 0x13fa649c5b70b5e 0x116431e4c958842 0xc5c1bb4c9788a2 0x3266182868e862f)))))) (q (q (q (q (q (w 0x2aa264dc0ad0501 0x288c4354aa98962 0x31a450981070602 0x1e0438487d709e2) (w 0x32243a88aa90efa 0x1d94439886f0a8a 0x14426d8ac30b32 0x19a4338889310ce)) (q (w 0x283c3e98a991136 0x22c036806b00de 0x216c50f8897011e 0x23455c405190f6) (w 0x17e42f74751811e 0x21ec26f8a788ecb 0x280a028c0510fa6 0x283c0284a0384aa))) (q (q (w 0x40c04c80c480a3 0x22c044804f020a 0x22e2928690809f 0x21dc3e984d314e9) (w 0x2b5a028ca0f00a2 0x134e304888f0b9e 0x153a292c2d501a9 0x6ac0c7454f8562)) (q (w 0x218a507c1bb0fa7 0x1bcc01e4a798cba 0x16845444aa98df2 0x14fc3dd81cf171e) (w 0x16043cb87990e62 0xaec0ba825b08e6 0x21ea2d0c5c50072 0x197444947318ce2)))) (q (q (q (w 0xab615082ad10c6 0x16c243dc4cd0ec5 0x2ae60d68a750baa 0xafc42f8c7710dd) (w 0x225a56bc29b0582 0x1bb45dc8c778cc2 0x21ac437887b0f96 0xce41b08357111e)) (q (w 0xb140f582910ba6 0x220c0d6808d0112 0x2a6444d8ad700a2 0xd845e5886a9913) (w 0x327602888830672 0xde418a865f112d 0x327e028888302ea 0xf6c37d819f0b4d))) (q (q (w 0x1fc3f08581085a 0xf6e2e080511106 0xf7412f8bbf0df1 0x115c228837f043e) (w 0x1a418187a108b2 0x1d541ed81550692 0x1cac39287290e76 0x327c12181af0e4e)) (q (w 0x3940b880ad10ee 0x327414c80c901c2 0x1dcc38c879b0dda 0x1f2c3998a1b0f76) (w 0x2b443e087c70f92 0x205403f87e102ea 0x14444184cb035a 0x2ae443985c1050e))))) (q (q (q (q (w 0x2edc54c889b15ae 0x1b4035885f1912 0xd5c52c407f80de 0x226c03f886f01c3) (w 0x1fe42f81ad1532 0xde4435830518ed 0xa5419c836105ca 0x1bb407280c90532)) (q (w 0x2b443e487cb0e32 0x6b406d837102ea 0x19cc02888830996 0x2a6444d8ad70b82) (w 0x21cc03f80390382 0x197c43b40e59572 0x220c4138579112e 0x178c2d8417180a2))) (q (q (w 0x2a6444d8a850d8a 0x6bc1c586ac835f 0x19cc50d817110d6 0x2b5c55c88730b82) (w 0xa441618bb70382 0x6b454c889b06ae 0x1b403580e510de 0x132c3c2807f00de)) (q (w 0x2b5c2e080511106 0x2a6444d8ab910e6 0x225c30482a280ff 0x151429f8adf0f72) (w 0x223c23985a107c2 0x16dc2d883c70b9e 0x14444184cb035a 0x2a6444d8ac310de)))) (q (q (q (w 0x121442f80390b8a 0x2ae4439807f1126 0x39632c889680ff 0x21ec01c8a8f1125) (w 0x132c29f8a1907c2 0x16c403f8867055a 0x11cc0d685b7078e 0x1444418ab910e6)) (q (w 0x70c5d28adc82e3 0x220c43984730c86 0x16c42eb885f00a2 0x134c07241af835a) (w 0x1dbc39981af01cb 0x175c42f803907c2 0x16dc1e385b10996 0x2ae44398473035a))) (q (q (w 0x5c43dc80511106 0x1b8c3184171911e 0x219c0b88ac4835f 0x173c562417180fe) (w 0x219c0d685b102e2 0x16e42d8407f80fe 0x1d4203fc1ad00fe 0x224c44781718d7a)) (q (w 0x2a6444d85c10b7a 0x67433188628387 0x97e4e9876a8487 0x169453e824310ed) (w 0x17e40b888930386 0x19542e9885f0ca6 0x2340478a991136 0x174c42f82c104be))))))))) (q (q (q (q (q (q (q (q (w 0x132c047808d0caa 0x224c0e180511106 0x23654c889b02e2 0x14444184cb17f9) (w 0x90c33188768487 0xe40e5819d10c6 0x27e435b889700fe 0x2b443e38a110f82)) (q (w 0x224c362886f057e 0x23454c889b02e2 0x2894545407f8386 0x1fc42f85d3011b) (w 0x2a6444d81711126 0xe4046885e80ff 0x1dcc2d783c707c2 0x132c5418ad10f8e))) (q (q (w 0x14444184730386 0x219a046c07f111e 0x2a6444d866b14e6 0xf5c03f808d0bc6) (w 0x1514355408d8ce6 0x1f243cd85810487 0x1b5c0ba82bf15a2 0x2a6444d808d10de)) (q (w 0x19cc23981c30996 0x144441807f111e 0xd8454e886a811b 0x226c04686b30672) (w 0x1e6c2c085451532 0x70c15f8ad10f92 0x223c23981750996 0x2a2c028888300fe)))) (q (q (q (w 0x21bc35d8a5e84bf 0x2a6444d808d04be 0x26d212fcaaf011b 0x2b74156c3b10a36) (w 0x234449825f112e 0x220c0e1807f111e 0x1cc4433407f80a2 0xf0c200408d890a)) (q (w 0x14c2d783cf09ce 0x14e028808f0112 0x21ec3e08a1b1569 0x174442f888f033a) (w 0x19cc15c80530bb2 0x220c03f887301b6 0x226543887700a2 0x2a1c43b85bf14c9))) (q (q (w 0x224c0b8888f01ca 0x23e54c889b0112 0x224c047808d10bd 0x23653c80898112) (w 0x1fc43980db00a5 0x1a32029c08d150e 0x2a1c43b851b0c12 0x223c43d87c1141a)) (q (w 0x176442f82c10ba2 0x224c03f887300a6 0x31dc0288883011a 0x1ab2029c08910c6) (w 0x3024618407f86a2 0x8242f84089862a 0x23e370831c811b 0x206a0e1c29f0fc5))))) (q (q (q (q (w 0x39453a425f98da 0xae632e8a7481cb 0x138443b805710e5 0x14444184a909b2) (w 0x15e53a805310b6 0x1a5c0ce85bf1591 0xb7416f886f10be 0x220c43b804f0a36)) (q (w 0x394029885b00a2 0x1b403582b9176e 0x223c53a805700de 0x29d432d8a1f112e) (w 0x29d454c889b02e2 0x146185868e809f 0x9ea029c3051035 0x20e202bc0ad0542))) (q (q (w 0x172c5be406b8616 0x1be1b0829080db 0x39618a829d04f1 0x221a0b8c51b15e1) (w 0x19b44b7404f809e 0x197c25f42b99352 0x2c4fe431d8ce6 0xe2e0278a208693)) (q (w 0x234a1edc0b5013d 0xb5416888c70cd2 0x11460db88d2885b 0x24840e38a3916a9) (w 0x267c17c885704b6 0x26440ce86b70d3a 0x242222bc66111de 0x16c2242c90b0cb2)))) (q (q (q (w 0x19ec33f86ad0516 0x134e3348671090a 0x24006800b0fd5 0x10b445a44d9809e) (w 0x19a41d88aad0b16 0x17642d846318536 0x1b8646984510cd7 0x1e2c17246e38cd2)) (q (w 0x1bd238cc1c10cc2 0x73c151803d08e2 0x1ea439987370f6e 0x96c0ce85fb158e) (w 0x58c23184d88deb 0x266462186b30bde 0xc4c49082f90dea 0x20344488b5516f2))) (q (q (w 0xf1c2a284a68627 0xa642db86b30192 0x28443c381c7035a 0x96c18987450e7e) (w 0x261c25f899f10ae 0x1ae435b86990d3a 0x67432f895d0d5a 0x19a44c8866111de)) (q (w 0x4b43068aa88627 0x16945f181cf05da 0x2844377875b06ea 0x286c42b825b13a6) (w 0x2d544cf87450e7e 0xa2c4908a430606 0x24dc189833906c2 0x67438c80db059a)))))) (q (q (q (q (q (w 0x224414d83d70dc6 0x197c4ae8991101a 0x1a76334866111de 0x11cc1ee83c71925) (w 0x1ab435b89b1133e 0x1dd4181892106c2 0x27b416687a7126e 0x23bc0ce87190b8a)) (q (w 0x25744a583b10cc2 0x352371c9910cbe 0xbe414c815f0a7a 0xc0c490853d86c2) (w 0x114421682cb126e 0x18c418086e311a6 0x23bc34e894b095a 0x197c330899112ba))) (q (q (w 0x19c424284d3134a 0xac42c542cb8cd2 0x142c29f8a6689a7 0x25ec4cc83dd0a8e) (w 0x261c27f85ef08e6 0x1aac35c869b0d32 0xf1c2328461133e 0x28942db85b90ba6)) (q (w 0x134c45a80cf13fe 0xd9c49089370606 0x1bc19c836906ae 0x234c2288afd052a) (w 0x21341658671090a 0x1984477880d1122 0x257425689910762 0x13c33489a50cbe)))) (q (q (q (w 0x71c12d899e89a7 0x1bc35681ad0d6e 0x2f845aa892106c2 0x1984477819d126e) (w 0x1cdc3a4878b1322 0x6742e289ed0f52 0xb2c338848509a6 0x23bc32f895d1322)) (q (w 0x134e33489a50cc2 0x36c2c5c09d1015 0x2f84356831308ae 0xa4c14881ad08a2) (w 0x24dc269866111de 0x121416589a50f16 0x267a189c6690ce2 0x2cec3a285b91876))) (q (q (w 0x6745f08b550b5e 0x6b41c5845107a2 0xd844908369126e 0x17e418644578cd2) (w 0x16941758999061b 0x1cfc4e986ef158e 0x6745aa88570e8a 0x2892318c3031322)) (q (w 0x18c437046998bb2 0x248422b8a43133e 0x24dc189833906c2 0x23bc269894b0f16) (w 0x12144d286611322 0x2892189c6690ce2 0x291426c44578bae 0x2534318c5d509a7))))) (q (q (q (q (w 0x115c46a82af155a 0xd9c1b089230606 0x11944fe469b86d2 0x1acc33b81670b5e) (w 0x6f40dd804f0d5a 0x24e234ec2930522 0x23c434e83570d36 0x196432e899312be)) (q (w 0x121416583130cb6 0x1f32165c6710cd2 0x13c0058009001a 0x24bc32b852a8627) (w 0x158c2b383b1095a 0x19dc2ea86ab124e 0x196c49482cb0b72 0xab4497469b9262))) (q (q (w 0x293449386bf126a 0x11941e886ab13be 0x674189869b0b5e 0xb2c49489311182) (w 0x277c4a443138cb6 0x252234dc46507a2 0x1a6c2d785cf0baa 0x9e43a187d71382)) (q (w 0xc540ce82af155a 0x1a7615688ca8d37 0x234435588c30ac6 0x16e42e786770baa) (w 0x1afc34e88d08dc3 0x1aac4ef88c3149a 0x1b842d7846507a2 0x11942d7469b8d36)))) (q (q (q (w 0x1b864ef85cf0d3b 0x244c4ad82af1079 0x1b8e32d8bf1118a 0x26044ba855d159d) (w 0x1d6c5068c6718d2 0x233448d898f16de 0x136437086e30d36 0x534445469b862a)) (q (w 0xecc0cd8241025a 0x169417682eb06f6 0x1e8c37786ed0b46 0x2c043eb87d10fba) (w 0x16fc12d83051932 0x218447488db0c12 0x23b445d87e91042 0x197432d869b11c2))) (q (q (w 0x1a6e26c86e1089a 0x115c34d831311b9 0xda41ab836706c2 0xc4e19c865d0596) (w 0x175434dcae511f1 0x24042d786570956 0x23ec2b184650ace 0xf4434d46f58ce2)) (q (w 0x24042d7851b0956 0x1bd435586bf0cee 0x240c16586e1120e 0x1b8632d867111f6) (w 0x23e437ac2af1559 0x175c2ea8315117a 0xe2c1ac85b111ee 0x28407f471989b2))))))) (q (q (q (q (q (q (w 0x18245ce87ef1142 0x19ec33c89071202 0x1aac4ef83150d7e 0x5a40b288f715ee) (w 0x1c641ad836502b6 0x240c19c82cb0dc2 0xc4c46c865b11f6 0x892189c65d0ce2)) (q (w 0x92c5d5418b8316 0xed61cd83b4844b 0x2f8a237c4bd08dd 0xabc5bc46e18b7e) (w 0x11ae259846a8e33 0x2f02392c2bf0f85 0x133459c47278106 0x187e00d861e8e53))) (q (q (w 0x15e2012c01b0049 0x16f415645798b8a 0x1cae1578c2e855b 0x306a398c5bd18a1) (w 0x1334392473f8c06 0x1ca615e87288e4b 0x1a322bcc2b50af1 0x13c1a447518cae)) (q (w 0x17e42f788528693 0x3400487b28eab 0xe423b5c04f0016 0xd9c356478585ba) (w 0x5160a283368f67 0x1f0e02782070c45 0x13fc09f84450a85 0x12023e6c3330a0e)))) (q (q (q (w 0x150a240c45b086e 0x141c27f813f0882 0x14544b947e18902 0x24a23f1c65712aa) (w 0x244ff46e38dc6 0x12f454947e9809e 0x24c23f7c5bd0762 0x1824405c8e914e2)) (q (w 0x216e04e8126902b 0x246a42fc0ad00d5 0x150a431c91f0c12 0x4fc093486780b2) (w 0x1b8a435c50709fe 0x5941b546e38cb6 0x246c0ce88be90df 0x197418988e290e7))) (q (q (w 0x220e2558a9e90ef 0x32444f882901fd 0x129c0b580dd0ce2 0x1aca414c0a10afa) (w 0x10ec21248878626 0x23cc2a28886911f 0x227a443c65d0cda 0x129c41480dd09c2)) (q (w 0x1bfc1e388870afa 0xec446f84ab091a 0x146c47186eb15e2 0x196c470865911e2) (w 0x16ba37fc65d11d2 0x10841e048298cee 0x23cc18986ac910f 0x63a449c65d0cda))))) (q (q (q (q (w 0x1afc44948978372 0x224e32e866d11e6 0x226e0c48c490355 0x1aca44fc65d16c9) (w 0x21de44f88f310ee 0x1bfe3ed879b0dfd 0x16c42d784650715 0x224c47149b182d2)) (q (w 0x224a4fec8e71127 0x15dc09b48938cba 0x4440538bc7061e 0x1d3436e81f70816) (w 0x8ec5a389b70e72 0xeb40c3821908da 0x18042d2863d0c7e 0x1e8c3ed85ff136a))) (q (q (w 0x1f4438487bb0fae 0x1f643d789e713ca 0x27f209bc51b14ee 0x23c432d88e10a36) (w 0x16c20fbc65d0cb2 0xab446f430f837a 0x26c42e785d511da 0x2384474889311ce)) (q (w 0x197432c88f10cb6 0x15de2de89b48817 0x16bc30486ff0d19 0x239c35e867711da) (w 0x227c47988930d5a 0x196447888e90816 0x26c20fbc1f70cba 0x5a4149440b8b9e)))) (q (q (q (w 0x1ce616786ff82ce 0x26d23a6c2d315f9 0x19dc2c94893874a 0xf042d7489f8cfa) (w 0x19740fb887693cb 0x336066807083ef 0x10243bc4ad15c9 0x1a320efc04f03be)) (q (w 0x59404f49fd9452 0x23bc33488e2943f 0x47417e4a2183ee 0x5a40b085009473) (w 0x216e0af885a948b 0xf0452cc01101a9 0x25a52fc07700f6 0x1be436e80a70216))) (q (q (w 0x4c20e820c812f 0x11841d08422814f 0xb6c36680048217 0x82e126820a800b) (w 0x2c004800d0eb1 0x14bc2824759809e 0x14e429d805e94cf 0x5a458f4539809e)) (q (w 0x29d609f885a8a77 0x29e6027800d1769 0xff41fc84e10081 0x29da53ec04f0baa) (w 0x52419a4a838a36 0x1ed602787b4866b 0x165c2cd844104e9 0x2a1e38c86f8950b)))))) (q (q (q (q (q (w 0x13c2b38569102d 0x13c0068bb2902f 0x28e15880a29517 0x17a547c2310351) (w 0x2a4e02785330a5e 0x90612a82410c81 0x290c2d783d10715 0x2a6601a85b484ab)) (q (w 0xd24004800d0016 0xf442da4a9d809e 0x1bea556c5d1153f 0x9f42d381350862) (w 0x47402f443184f2 0x13c17b82f90402 0x2ad60fb8990955f 0x2ae64c986591321))) (q (q (w 0x200a30ec04f0c39 0x13c02f4803809e 0x10e027804280bf 0x203a020c04f0081) (w 0x13c418480f809e 0x188e02786229063 0x22006c04f0019 0x13c0054009809e)) (q (w 0x272602789c88017 0x27fa4e8c04f13a1 0x13c00149ff809e 0x13e0278c2c8007) (w 0x1aca561c34b0521 0x170c4b34ac58ac6 0x2b26202888a958f 0xcae196832b00bd)))) (q (q (q (w 0xcb6191832100bd 0x6440d187a111c5 0x2b5e0f7818e8f43 0x259a56ec2050015) (w 0x96c1be4af18c12 0x2c7e50689f486fb 0x1aca59cca0d1425 0x89c19a4b4786ce)) (q (w 0x3c40758595050a 0x63c03e81e301e6 0xaf447188c70346 0x1b0c35c896d0566) (w 0x3ae495829b0d7e 0x174c078c6610dad 0xacc15e88e3118e 0x3262079c92b0ce6))) (q (q (w 0x96c3aa8a8915fe 0x2b7c4b588c712de 0x3cc4b686bd08ae 0x245435580eb12ca) (w 0xa441ab892b00de 0x16c42dc845d08c2 0x1f5406a83d1127e 0xa543f485b707a6)) (q (w 0x209a075c29b168e 0x164a079cbe913ee 0x9e20d1c59d1806 0x8920f1c377143a) (w 0x17a19ac5f71022 0x140427f811d0832 0x2dbe1ad86ac943b 0x1aca5bcc24704e1))))) (q (q (q (q (w 0x6941424b7d86c2 0x4a402c80bb034b 0x8325d5c2c71446 0x4a436b82ff1522) (w 0xc9418f83270652 0x159c2b184631756 0xf4c5be86ad0b5e 0x2bf40dd83490062)) (q (w 0xa4c06880cf037a 0x25c4163836100de 0xc7e33386690ce6 0xc96333866912e1) (w 0x4e40c1858f0d55 0xdda194c10101f6 0xc1412d82ed16ce 0x198459d896f12d6))) (q (q (w 0xce4194802f118e 0xda44958915036e 0x28b416382950526 0x2cc067809f020e) (w 0x16409e81a49757 0x4ae1b485670256 0xca45d583d1005d 0x2cc007809f0256)) (q (w 0xda41c581b7145a 0xb1c06782950526 0x3ec2c784e28257 0x4aa0d2c02f0202) (w 0x6dc49588c7057a 0xc94516831f0cd2 0x4ae16380cf052a 0x12fa2c7c71b0ce9)))) (q (q (q (w 0x326433a896f147e 0x1cbc5088a0d0f8e 0x96c4b481cd0bf6 0xe8c4b58967083a) (w 0x3d41fa83f71676 0x19cc01b802f01f2 0xaf41e985af0b72 0xfea07cc669118e)) (q (w 0xfde23a84670666 0x276c36185410b25 0x116c20d840f0bc6 0x119c2c886aa9757) (w 0x40c0c183f71756 0x3e405d85af0ce6 0x2454516892b017e 0xe2c1e98669063e))) (q (q (w 0xda409581bb0066 0x28ec14a81ad0526 0x1c2a07cc325058e 0x16621fbc3a3074a) (w 0x178c4ed86c30a82 0xfdc22d841b081e 0xaf42dc867309c6 0x12a43348951118e)) (q (w 0x258c4fc8b7287ef 0xe8c3b1841b0f82 0xfcc4b5896512ce 0x3dc1fb8b3b09ba) (w 0xaf42d780f90952 0x28b44958a3b118e 0xf4c4a880bb0142 0xcc14983690716)))))))) (q (q (q (q (q (q (q (w 0xb1c14a812b0376 0x3de33480bf064a 0x30d44b787d714ed 0x25a44b386610a16) (w 0x259425f8963074a 0x158c2b38b37167a 0x28418f867301ee 0xa4c1b4838b12a2)) (q (w 0xa5409581bb0066 0x19a405f8325058e 0x12fc28589fa81ef 0x19a44a8867312ca) (w 0x5ac37481cc81f3 0x40407f825b006e 0x16e459d84dd12d6 0x1aaa01bc2bd0b5e))) (q (q (w 0x24ac3398037034a 0x138c0804037918e 0x1b5c35541a5805e 0x69459d8661039b) (w 0x25ba01bc673006e 0x19d43e086611672 0x259425f89630a16 0x254401b85630ace)) (q (w 0x231c15e80f70cc6 0x16bc2dc89151256 0xda4019838b07a6 0x28ec0d681bb0672) (w 0x19cc51682950526 0xc9418f82c70cd2 0xe9459b40378256 0x19d43e089f90916)))) (q (q (q (w 0x259425f89630a16 0xaf433985630ace 0x198c359866912a2 0x16e433488c71256) (w 0x25ac449896681ef 0x25442858c6b166e 0x2594330896f0b72 0x198c2b389630ac6)) (q (w 0x4ac4ff80f70cd2 0x16bc2db828f037a 0x1acc192803701a2 0xdc19285b7051e) (w 0xa4207bc5b7036e 0x3da0d2c1bd06ce 0xc940d289ff07a6 0xdc068812b058e))) (q (q (w 0x19d451e850281ef 0x19a44a880f912c6 0x25bc2848ad281f3 0x130c07c8a3f0b2a) (w 0x3bc074812712a2 0x245405080bb017e 0x31a44b140bb8cd2 0x1984435830112de)) (q (w 0x28344f68191050a 0x130c33a87c10e66 0x3a63318950817f 0x3ac05d8967017e) (w 0x1194230892b127e 0x16e41ab83d108ba 0x6ec2d882910b6e 0x6944ff80f700ea))))) (q (q (q (q (w 0xc94095803701a2 0xde33482c7063e 0x25bc4b185151425 0x198c330850712a2) (w 0x2fe22e83c08177 0x2ee3e08a0d0175 0x245406a809d15a2 0xdc45582bf16fa)) (q (w 0x2ec33a40eb8cd2 0x2d1c3f484751086 0x245406a809d0ce6 0xdc45582bf16fa) (w 0x2ee33480eb127e 0xf44077cb470fd1 0x1f5c2638ad481ef 0x119c07740f992a2))) (q (q (w 0x3ac49f80bb01ee 0xa3c35940bb8cd2 0x3dc1e040eb8b6e 0x4405d80eb08c2) (w 0x259a05dc03701aa 0xf443f440ef8b82 0x3bc49f8b4701d6 0x24ac1ab86b281d7)) (q (w 0x2ee33480eb0176 0xe34635822b04e1 0x15f4180816b050a 0x1f24506879b0d22) (w 0x258c28786750f82 0x158c2b3884312ca 0x6944b782c10fd2 0x294c1618661118e)))) (q (q (q (w 0x19a4455867306ae 0x151401b80d50132 0x146c07440eb8176 0x3a207bc5450e4a) (w 0x4ae2af89630a2a 0xe9434684a301f1 0x259c4b589b50c12 0x1ab42c386c30b0a)) (q (w 0x25bc07b89650256 0x2ec06a80990cc2 0x22ac075892b057e 0x16da075c0370cd2) (w 0xa3c3f480f788ca 0x2ee05d80eb06ce 0x6dc55681a50fd1 0x16ec463896b058a))) (q (q (w 0x259c077893f0b86 0x2c2a05dc6690176 0x8ac13940eb941a 0x1d6a077c1eb03d2) (w 0x3e61828bb9163e 0x13342e4858f06f9 0x1734269893e8257 0x1ca44b3431f8b72)) (q (w 0x24ac4b7850f07ef 0xcf44db440f92ca 0x87c04786f9067e 0x284437681c706fe) (w 0x1f1c3e585110a1a 0x172412d86750e4a 0x1a2c35b896b0256 0x258c0ba86ad081e)))))) (q (q (q (q (q (w 0x24ac463884312ca 0x22ac3fc8879106e 0x6f41a4844d0ace 0x1acc2a281ad0ce6) (w 0x28b401b82770cd2 0xa4c162829b0532 0x2b141a4408f8176 0x2ec14c808f037a)) (q (w 0x41c58e8a9c811f 0x284c17685b90a12 0x2864506870d0cea 0x3e43ae875b12c6) (w 0x276c4b783051772 0x19a448a83390d52 0x16e454e440f857e 0x258c50c85670cea))) (q (q (w 0x24545dc80f90eba 0x2c3ea44cd857e 0xfda286c00d0012 0x14342b389630a16) (w 0x13344b7865f12a2 0x25ac20786ab0a8a 0xafc50088c70256 0x22ac495884312ca)) (q (w 0x28b401b86690ce6 0xd9c1b083390176 0x96c580412b811e 0x8ec0b6888a87ef) (w 0xddc1bc81330866 0x284c64c821b05d6 0x1f2c506870d0dda 0x24fa099c3050f82)))) (q (q (q (w 0x131c074416d95a2 0x25bc0998ac70cea 0x11342b188c71896 0x24542868a01057e) (w 0x1fe443c88371256 0xd841b3812b1156 0x2ec516808f0672 0x2bf2047c0370cd2)) (q (w 0xda435940bb858a 0xbe2095c08f01d3 0x284c34889150602 0x143c2be8795141a) (w 0x210c4b2896302ea 0x15140b185650ad2 0xdc45586730256 0x4ae334808f06d2))) (q (q (w 0x8ac14286630185 0xe343628b7900b2 0x10842f740c38722 0x17e44b48963058b) (w 0x28343478b1913ea 0x210c4b286750f82 0x2de42e483950d8e 0x231c160867312d6)) (q (w 0x1ac21c8c6691156 0xcbc1c8840f8d8a 0x6ec01880c30602 0x59c06981590522) (w 0x4ac4958a090586 0xda433480bb006e 0x19844b74037811e 0x9ba01bc669006e))))) (q (q (q (q (w 0x23e32a864d045e 0x199c334803712e1 0x30e1a582f8806f 0x4ae1aa835309b1) (w 0x19d20acc1b70b69 0xd7c26c432f93ae 0xbc07e435386ba 0xc541bc435585a2)) (q (w 0x10ce53983248723 0x13361b480d1052d 0x168c1ee863b06ed 0xec439987730dda) (w 0x259c3e087c70f96 0x25ac1e385b90cea 0x19a463285b70b62 0xd8448a83030986))) (q (q (w 0x24ac0db83250672 0x1aca1eec6690866 0x16d41e0851188ca 0x288c48a458f8ba6) (w 0x286c13d83010606 0x25ac2e386750f82 0x4404e858f0b23 0x10b445580d5015a)) (q (w 0xc941ee82990522 0x24ac26181b70382 0xf76334893f0866 0x22ac0568c650b21) (w 0xda414c815f01a2 0x130c219892b07ba 0x6dc1928669127e 0xda4069829887bb)))) (q (q (q (w 0x6dc33583dc8867 0x6dc070892a87bb 0xc9433483dd0566 0x28821eec0371442) (w 0x10b406a44c3806e 0x1dc1b381a515e6 0x1a641e0458f801e 0x10b406a80790026)) (q (w 0x16dc00781c115fa 0x2b5c1754591836e 0x1f443a186ef0f42 0xc0c4b389c10fae) (w 0xd841ab89151256 0x31944b585910672 0x254432f896f036e 0xc941ee84c30cd2))) (q (q (w 0xf442dc816c8b23 0x113409985b70b62 0xda445589150a1a 0x10b4495833906c2) (w 0xa5450382990536 0x163c32f896f0b22 0x21e43fc81b70382 0xf741928951106e)) (q (w 0x9045bb41338cd2 0xbb41bc83d9074e 0x168c33a819705d6 0x2f943dd86ef0dda) (w 0x1f443ee87a31432 0x18244e087d70fb2 0x1fac49f89670122 0x16c41e983d10b72))))))) (q (q (q (q (q (q (w 0x2454286844d0b6e 0xce41b0836706d2 0x25ac41b88790ff2 0xc9433481b718ca) (w 0x5b626183150566 0x17644b384cf127d 0x22ac51282b30b72 0x7040b68afd085a)) (q (w 0x6dc632896b0266 0x19a44a8865f12de 0x312a099c3dd0986 0x176454f416d8ac6) (w 0x384099892a8483 0x4ce3348325036e 0x3214ac2d10999 0xa62159c36706d2))) (q (q (w 0xb3414b43798366 0xf660838a22852f 0x1441eec70705d9 0xcbc5aa442d8616) (w 0x1ab41b384d8865f 0x133628a8a708987 0x259a267c83d12cd 0x89c106458f833a)) (q (w 0x16460b182ff0a76 0x16665f485fb180d 0x17361b485650d65 0x312c48a84cf12dd) (w 0x5440bc44cf96fa 0xdfc229813101be 0x1bb433a82a306ee 0x1f643ee8a190f76)))) (q (q (q (w 0x26fc63988390fae 0x24ac18a825b15e2 0x1ab435c86c712de 0x158c286823906ce) (w 0x21e42b885cd099e 0xdc47182b7106e 0x231c4b585c9064a 0x69206fc6690266)) (q (w 0x3520a8c4b5059a 0x288c14c82cd024a 0x1a3c48a830100de 0x19d43e08a0d00a2) (w 0x15ac35686d702a2 0x1ec03b81bd06ce 0xdc47182b70ce6 0x231c4b585c9064a))) (q (q (w 0x1a2c06f86690266 0x14ec2b3850c82a3 0x2c2c48a830112c6 0x259a267c0510d1e) (w 0x238c3d1863b9576 0x231c4b585c9006e 0xc72333c6690266 0x544267431d81be)) (q (w 0x2594192803711c6 0x199c3eb866901be 0x1f04399863a82a3 0x5444b7831d0cea) (w 0x172401b88e3056e 0x19a409988c712d6 0x4d438780b082a3 0x13d433a887b0912))))) (q (q (q (q (w 0x9f413c843109de 0x286c38f87c70b4e 0x1fe43978a110e66 0x25942e482b710f2) (w 0x231c0ce854501be 0x183401b88e30266 0x25a42fc85ef0806 0x5444b589670bf6)) (q (w 0x6b414c40b18cd2 0x24ac12d80b1038e 0x59c35689630d76 0xadc19283690ad2) (w 0x4cc463819d0b92 0x18244b7803711c6 0x19a40a8896b12ce 0x4d606782e48163))) (q (q (w 0x81403982990522 0x10840de836717ae 0x118c058856b0a1a 0x25bc4b485f10bde) (w 0x17e44b386090bf6 0xc9401b867302a2 0x37c334896b0266 0x96c2c781e28163)) (q (w 0xd5c48a892b0606 0x2c43598b7d0672 0xdc47182b712d6 0x19a41928133118e) (w 0x143c3de89628163 0x17fc01085f912d2 0xc7c4b3819d0112 0x231c01b88e3056e)))) (q (q (q (w 0x24544ed896f0266 0x2594362892b16fa 0xda428686ab0d86 0xc9405886b306ce) (w 0xcbc4b340df8cd2 0x158c18f8b3b0972 0xda448a850d08ca 0x54615b836106ce)) (q (w 0x14243d880b50945 0x12a425c84b5097e 0x169c33a8691074a 0x1d0c4e987c10fae) (w 0x67440f87451436 0x1b0c15b86730b86 0x1ab435b896f062a 0x4cc46380df02a2))) (q (q (w 0xc940588c6b1256 0x259c334803711c6 0xccc1fe40378cd2 0xde01b8af48163) (w 0x2da206fc2bd16f5 0x4c43934133821a 0x1a43ab834682a3 0x5cc0ba803a80d3)) (q (w 0x2c743d285048077 0x67415781ca840b 0x57c04e80d88397 0xc7e127836c863b) (w 0xc9602f84191391 0x8da197c65f0785 0x40417081e103ba 0x165406c805f02fe)))))) (q (q (q (q (w 0x12841fa82f5023a 0xefc58e84d10cc6 0x13fc208845b0666 0x1e4009800f0dae) (w 0xd1e2b3835106c2 0xdc484867112d9 0x24a428d892e87fb 0x2692218c9bf0d1a)) (q (w 0xd1c3554489806e 0xbc458e43478ace 0x10441974347868e 0x146c642432f89fe) (w 0x25444b58969096b 0x130445544cf92ca 0x22b22c7c96512a2 0x25522d3c4ab0962))) (q (q (w 0x163c2d388a9096e 0x169e2ea80448b1f 0x4c2b3832f068e 0x159c19783470cb6) (w 0x2fa4462432f8026 0x17260dd8af8868f 0x6242db463b831e 0x260231dc63b0ccf)) (q (w 0x15444c046698a36 0x1ac61a58af88cd7 0xcbc27f84650c75 0x261a374cb1d05ea) (w 0x18ea385c96d0aa2 0x2c7417a86e908c2 0x12d44c3432f865e 0x12d64cf899912ba)))) (q (w 0x262c4b084ab12e1 0x25ac2a889848c77 0x19ac4b346e99346 0x1c3e01b89a68cd7) (w 0x1b4e13786d30ca5 0x4c19785d10089 0xe4b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696116740),(1,999919526484476058),(2,1121528812863496361),(3,9187564039926101582008),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,30528623955072463600427033),(15,11363649243757330849812),(16,4612100382032457539620),(17,106115422937257),(18,2048711556803578913924463196241926),(23,13423149193),(24,106663500767378),(25,106663836401810),(26,109414427410578),(27,121),(29,1967581918086851471303006681636868),(30,145140366901257),(32,11275534473),(33,13423018121),(34,116561655931074),(38,2271899778577775211282198008299524),(39,130306960498860),(40,1711436585125765173),(41,96718677764131257345040425),(42,140204713058494),(43,11363577188362450542617),(47,13691617436),(52,2555776748051376639547262783062022),(53,4612172439626495467540),(54,911162256478263255050549272617),(55,1148520721666203814),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,131954281685163),(63,140754602696891),(68,37782916828106973918961705),(69,1711436583582269469),(70,129758144192675),(71,77380144830929270830645416),(75,4828646273487268707177574572442548048733716484),(81,11363487116369768685587),(83,7637866384454172639403),(88,70125519893996081396629640),(93,104465887043753),(95,114912388505794),(96,810733705035423890),(97,869298094726373530),(98,954862087519248530),(99,954862087519273109),(101,10256632915856673923090),(102,873787398823288983),(106,86871620378770),(107,122607761555607),(108,100066162565266),(111,96718530190178667869995049),(112,1148524020133863590),(114,11363757335096324431908),(116,140202632208543),(117,1878069771338784859),(119,594281343638898662748470952072),(120,9482743478550726705333),(121,309519165923807309774526521385),(123,14966972582),(124,309514329630070912962005499929),(133,119860459299015),(149,113262651236535),(153,15121510078609214046209153087049875460),(154,614076294751009683522016436371),(155,1393950400817067627923708945881330515504578564),(162,9298023808193998979221),(165,66498779238544706291056787),(168,193137990638882247014325854214),(169,1925044882429983957060518835195988198909772343714011807750),(172,127556637876393),(182,140204712927439),(184,12544348973408069525572),(187,10625612834976808796184),(188,1947304454500553425822304321011718),(191,864779649745649816),(192,1008927823371681944),(193,1008911880453079196),(194,1008911880453079192),(197,102266259726501),(208,10773348923201055662114),(209,633893310309008307953239031960),(210,140200082071727),(211,98967322140834),(212,98967590576290),(213,98967590600869),(215,311994441502471184922318077958),(223,819750800968704162),(225,267426484283500700389784068137),(229,732891939054790169103742320648),(230,77078319276470423518953664),(232,7121289991998452179101),(239,101716705083529),(241,19647332235249631598346276),(251,2039860),(258,1053963273782206618),(261,860289794953273506),(267,1080969475564880040),(269,14020939695025891532845),(271,11806208971939237896224),(274,102266125508775),(286,11806208974138999431207),(288,113812943741094),(289,17181958239),(298,1085495067035558046),(302,11215908654132681343016),(303,115154353575221052337217577),(311,864788446912544936),(312,1080961229026328744),(313,1080969475564880044),(314,1080978823360118984),(330,9408663729243554046105),(331,7121298996997542584470),(337,111225344855152482161532969),(342,4612194980717128228937),(345,1148531167764930743),(348,17047715964),(354,129758144454851),(357,17113776215),(390,15771476011),(391,15570755759),(393,140204444213335),(395,96718677547956825762431021),(398,12215083159),(399,9371810785588482990238),(402,1085496717510803612),(404,42373645536000795622800534196689469576),(405,139101912670395),(406,112163139592379),(407,39881627099160495289006533789678526627),(408,1135012671898730676),(409,14228742341),(410,129206173778087),(419,881477387238245305429388853301),(420,113261375971486),(425,113262516986039),(426,534850550088384564190698979476),(441,7464206541237527701206335371026465),(444,855784546259771542),(446,96718234970215894479085593),(453,113262516822174),(456,96718677547956825762471968),(468,254426609642326730393683722865885989214686525366779908),(474,1459212463790161989),(475,14315123802947623362626),(479,112163609419970),(480,113263121064130),(481,116561924366530),(482,116561924391109),(485,1468216364308684866),(486,1468220762757849154),(490,1080987070838218952),(492,1148521271623344155),(493,959351393294139539),(494,1715905546915635226),(507,309519166034519324153791086633),(510,2031798),(517,136905372721343),(519,1148550411030372542),(534,4612172441275964235802),(536,114856217959603475984515125),(537,1148518521434792083),(538,126941195970631135958483012),(545,1153054011328929968),(552,1116993324109987880),(555,16711606441),(565,12986944724889437282336),(567,12986944728738130665545),(575,1008921229322191048),(576,131956429430987),(577,121510263562434),(578,100063880609846),(580,16913465468),(586,1148520721598955670),(602,5030631863654896791303547031060548),(604,123158725075033),(607,136354475966553),(609,1153061706165313694),(612,6715371514092491055158),(614,14020088496006164389941),(615,594281949282526164626564628548),(617,127556839129246),(620,13825851550),(646,113261375897686),(648,140201625706686),(649,12544195846072802320452),(658,9187311815254338625682),(661,31435797966662797806305316),(668,123709890928812),(669,122608164495519),(670,9408686257138436456600),(671,3449161),(679,4612122914324849532953),(699,4612194980716792586308),(700,30528955996465790372356121),(709,10403119255),(710,633898146602654643770208157857),(711,123159530635353),(712,70730388551099426396192927),(716,34156213169750180115161129),(720,2292162378420493914619087646171161),(723,1121524414548582594),(740,17047019683),(742,140202833535135),(752,1153058407294771353),(768,13134563722822712729677),(776,13134644787616005333065),(777,1711436584655953965),(778,127556839202962),(782,139104127639708),(783,2048733840631423137338152290746374),(784,138554573168874),(785,129205368479914),(786,131957302050973),(792,136902687965342),(797,1144037464882528345),(811,981901275388715101),(819,13288906915),(820,1008875042719375445),(821,123153825955935),(832,16174735529),(843,14020088505352482988085),(844,13490380969),(845,4056932568687735245241479412228150),(846,15571083471),(856,139650930303163),(868,1582161660512826952449269436645382),(873,345768760504175043868223324966925504970920),(876,14351864145614343290884),(877,32644834507274265884655636),(878,14499438098204019703812),(879,1541621601013594069809542570573828),(880,107598567364772951683932201),(881,616566682197683740852770996277),(882,37783101322573159686963280),(883,11806208973589176557600),(884,1144046261780742239),(885,3514709),(886,3547457),(887,3383611),(890,30528513220560428238020649),(891,14315015698961427202052),(892,14499483139698522718212),(893,14610163604140780027908),(894,14794640053176776130566),(895,122607896027295),(896,14351918195407746891782),(897,99139296414993015154343943),(898,12064521930267762491398),(899,3121467),(900,3383643),(901,1117015861414002783),(902,3416379),(903,17047683198),(905,77078319276470423518953659),(908,1387144422915153961),(909,3088705),(911,3416411),(913,3252517),(914,39216952221852482886414150581179867299),(917,279807093602160608068915077161),(920,34156213174253781890277449),(921,3416421),(923,3547433),(924,1121518915715260575),(926,14020088508102268952667),(927,13134563722822712467501),(928,12544182333623511719961),(929,3449141),(931,8855491120847215517792),(932,3547445),(933,169336870731781),(934,136901949841577),(936,14020507397294648033377),(937,13893197990),(938,131954952347757),(940,927843789497942074),(944,70730351788226115544826010),(946,15772237933),(947,3187015),(949,1135020367473262716),(952,1715904447135522836),(953,3481929),(954,3514697),(955,3187019),(956,106663500726372),(957,927837191354384408),(959,1878051628054650948),(960,3449173),(962,77380439803184168842821785),(963,3383639),(964,3449175),(965,140204712665271),(966,900826588974825544),(967,1053948976305422442),(969,1144050657814397074),(973,3514721),(974,1116999371088609400),(977,3449189),(978,128656686538949),(981,562164749229097569010686127702842412154884),(982,3416427),(983,3481963),(985,140754602614959),(986,112162871140533),(989,3481969),(990,129758144454863),(991,927841590474686518),(993,129205368479919),(994,65289410679062857581273236),(998,9298167941526634266821),(999,954869784503271508),(1001,6641602579141110317219),(1007,12080996517),(1008,76171182081805395611517137),(1009,1008926177526521949),(1010,106390158035981836896362576),(1011,15532667476201741656105),(1012,113261375897751),(1013,13020446866),(1014,851282594758877330),(1015,99136086627477145067790406),(1016,981897982089142466),(1017,93091900048575592447320089),(1019,64382716206256697879199880),(1021,1891580569146892341),(1022,13134568226422339772457),(1023,130305551278274),(1025,129205301231772),(1027,96717644530287597978984473),(1029,14020390286112150290524),(1031,139103053766828),(1032,15772237997),(1033,136352462291090),(1034,114855037223830736052527196),(1035,9408956492909703970936),(1037,96718234826097957422948393),(1039,11363649248705603084329),(1041,1058468522811416789),(1043,93091900251240875556249641),(1044,17249018054),(1046,1135039063264952522),(1048,132507057873052),(1050,923340188796805266),(1054,37783101282013821784203305),(1057,136354475475033),(1059,1117024663547216038),(1061,129758144110765),(1063,1080993115064877224),(1065,131957099831405),(1067,136347026006057),(1069,102265051635863),(1071,37782916742515490650759193),(1073,1080966173539803194),(1075,9298167940976408625325),(1077,8191340768108593004690),(1079,7084410014100092207255),(1081,837761893560393765),(1083,37783101282031965806698569),(1087,123159932862559),(1089,106389051208818866363474000),(1091,8670956116225205797063),(1093,1582216129875072045039775274549252),(1095,1053963822665654466),(1099,96218677280931),(1101,477902285782204572036498759843),(1103,9187528011130492125392),(1237,864790092622274615),(1238,7084369471803746623542),(1239,7084369445960928378933),(1240,15571083455),(1241,3121509),(1242,4612194982366664163396),(1243,14462598659850004201478),(1244,1582191371073917402547305542893572),(1245,986402131136774339),(1246,8265042120479133573189),(1247,1711436585125814325),(1248,14020088508101866037301),(1249,869299194237984922),(1250,1148538865957069002),(1251,1148547112361484495),(1252,132506923384988),(1253,1062978719374139562),(1254,1711436585059000380),(1255,9371954918369550155922),(1256,129205368479907),(1257,3481957),(1258,999920078253678739),(1260,12544240882069075992596),(1261,140204713058526),(1262,1067474072664383642),(1263,140204444623070),(1264,1715931938416320554),(1265,37782990628594068243357749),(1266,127557174886594),(1267,13355951676603929239594),(1268,129206173786275),(1269,2711877),(1270,13134550210373489336356),(1271,11363757331797856657444),(1272,132504641650854),(1273,169328549208069),(1274,1711436584387829820),(1275,2924853),(1276,3416405),(1278,187475122028636),(1281,18776927656597554358921924727409786884),(1282,1013431976647631002),(1284,869299193969549462),(1285,1148524020402397338),(1286,3416445),(1287,6752319073480032452771),(1288,3481897),(1289,1711436584052072507),(1290,1121500773102297238),(1291,1139515171880214682),(1293,3416373),(1294,8670969634721742938284),(1295,860274950338150547),(1296,1474612),(1297,1148521271623344282),(1298,15570755753),(1299,869297544769233046),(1300,3121493),(1301,3121461),(1302,1148524020133961878),(1303,169882935853116),(1304,986392784549527699),(1305,240188780772717486579781115933),(1306,12765583798754507153434),(1307,11585118262331840045082),(1308,986391685037899933),(1309,101167352062102),(1312,1622055),(1313,16174882982),(1314,120960977461407),(1315,1153061707239137463),(1316,9445818460806728720560),(1317,1148550411030372527),(1318,131954818482281),(1319,8855491096657959706676),(1320,1144024264971460649),(1322,122605748281490),(1323,1121515617716535382),(1324,107212988154007),(1325,15570690211),(1326,8560118013149794607240),(1327,900829338626359447),(1328,11363649259700249501721),(1329,32644723700696387932299305),(1330,32644834507272614469509145),(1331,986405430141468826),(1332,1607835650412421188),(1333,267426484283631322373177286724),(1334,1153061707239055519),(1335,11363577191111565156377),(1336,1711436584052072501),(1337,140200686051497),(1338,121508518387863),(1339,1711436585059000412),(1340,7600842277073078861864),(1341,13134590746069744394313),(1342,9187415407944057520296),(1343,13134568226422340034633),(1344,240188780772717486579781115929),(1345,14020088504803331416149),(1346,633897843965326329546490314912),(1347,7971749568271295158981466295238660),(1348,111225344855152483302449200),(1349,9150512897751291936888),(1350,111225344864161882050404425),(1351,103915929772194),(1352,1157557611157856458),(1353,121510733455532),(1354,77077212219594732180193438),(1355,70730351792736862132076738),(1356,1044941777319248018),(1357,13289054371),(1358,127557174673566),(1359,127557242003622),(1360,12544240884268300673097),(1361,106389051217824416216391709),(1362,111225344864161882050142249),(1363,106389051217826615440973849),(1364,188188648259570457581031858180),(1365,1711436584052023349),(1367,8670956115124821655739),(1368,106389641527148872808980553),(1369,106389641527148872808964169),(1370,8053882932),(1371,106389051217826615239647257),(1372,8322482276),(1373,13134568226422339837993),(1374,3121505),(1375,37782510954696409776357408),(1376,309514329740872988888255602720),(1377,869297544769233062),(1380,145655974592827369775372087065332959723524),(1381,70730351788226115544768659),(1382,1711436585461702748),(1383,140204444491998),(1388,1585320401457315857),(1389,4612194980716792586276),(1390,1058459173606678686),(1391,140204713124062),(1392,257522057127387094765193830441),(1393,4612172457770585071684),(1394,37783101282031965873807433),(1395,257522056942901639629588832297),(1396,12544240887017348177993),(1397,140754602647727),(1398,8633941019887496151101),(1399,106115154305177),(1401,104465886896278),(1402,1491065),(1403,12483739706),(1404,2080950),(1405,111225344864161881848815657),(1406,104465954169001),(1407,3121521),(1409,9445854480807251869865),(1410,37783101322570960462118960),(1411,1058450378654703779),(1412,116560447070292),(1413,1711436585126076507),(1414,9187383865151929393302),(1415,855787295844130979),(1416,60755311598650549368701076),(1417,1144037465621381295),(1418,116560313409685),(1419,14227767351),(1420,1711436585461702716),(1421,1711436584387518493),(1422,120960977592474),(1424,7010605017908716609702),(1425,77378373754336014710841499),(1426,9445818460807802511536),(1427,9298082356639026282652),(1428,76170591772478738653487284),(1429,96717644530288698296016921),(1430,13134644789265474297924),(1431,107603769945603031427776580),(1432,1004404981955256466),(1433,1144042956669296749),(1434,8634085152667758051421),(1437,16174883014),(1438,1058468521871622306),(1439,1603340847951945733),(1440,13288988835),(1441,9371954915616207380573),(1442,1053942376752324662),(1443,140202632208559),(1444,72846082657525255842046112),(1445,8855301938875063902272),(1446,8560293671679284551816),(1447,9150593986731625611357),(1448,1062978718233125037),(1449,139653010899039),(1450,11363649248705535975465),(1451,1008926177526276180),(1452,981883681323606068),(1453,12544240887017079742541),(1454,1040484),(1455,2080868),(1456,14228119636),(1457,17047388244),(1458,12080635956),(1459,2629947),(1461,104465954168855),(1462,131953610063959),(1463,140754602696863),(1464,132043018340425329124535490640242781765636),(1466,1008922878186037335),(1470,140202632241335),(1471,6198790602642570936341),(1472,12544222869869589602329),(1473,106389641527148872808865817),(1474,13134536690777708634148),(1475,29319845709401078253256729),(1476,1116958683990401093),(1477,128657827389637),(1478,107598382910851808959569961),(1479,812120101089506725772176728089),(1480,140754602696879),(1481,70729097265496320885670042),(1482,11363577187812761837597),(1483,96717644530287048760139807),(1484,129758144077987),(1485,1445688469493293076),(1486,29319587364915352709799961),(1487,864760954154901563),(1488,1080992561953103972),(1489,1080992561953103958),(1490,107598382910851810100584484),(1491,12544222869869724082196),(1492,27808540860932401333182484),(1494,12544200349672429494291),(1495,11363577187812560371741),(1496,309514329740872988887852949536),(1499,927840490963058740),(1501,98966449619093),(1502,13289054383),(1505,120960977551519),(1506,756671265435885608),(1507,12765583799854018551837),(1508,1116985074618605673),(1509,96717644530288698228908057),(1510,128106796474565),(1511,67405731997307390244651154),(1512,96718751551107552183230505),(1513,309514329740872988889262284853),(1514,11363577188362316226585),(1515,140204712665263),(1516,7969822186296669437973),(1517,656142376997500772385088995332),(1518,13624737989),(1519,194072191795292),(1520,1116998264529788969),(1522,1896074823731028004),(1523,13624737991),(1524,13134590746069744132137),(1525,96718234826099057001693231),(1526,1715923141249425482),(1527,111225787599531549473415248),(1528,16710926420),(1529,68010047216058077268836488),(1530,12101964889459450740753),(1531,1134975281523138629),(1532,75263934175139728844816520),(1533,1153061707239137439),(1535,309512516130751096919064748057),(1536,15570690217),(1538,3023205),(1540,15532644956004581548073),(1541,104466155413658),(1542,12544200349122673680409),(1543,77380144799410672119652512),(1544,72846340934460285912662152),(1545,990912328102273181),(1546,12544177830023884349465),(1547,12544222869319833788441),(1548,138554371817629),(1550,12544348970109601751060),(1551,1008928924963709084),(1552,7084410014100092207259),(1553,16174669993),(1554,1900583),(1555,16783227622449898147299546207893897220),(1556,77380144799411771899814089),(1557,309519165960682802767305826377),(1561,309515538334565629152750641193),(1563,13355951676603929239626),(1564,65288783480752204265234568),(1566,57430913249739798144680103),(1567,1148557009375469775),(1568,140754602696887),(1569,129758144192687),(1570,106389641527147773230243913),(1571,1153061707440677054),(1573,140204712927454),(1574,140204444229822),(1575,1711436585125978189),(1577,891812793455804578),(1578,13134536690777708732457),(1579,9187564034978299257016),(1580,37783101282031964866912297),(1581,1878069771674411100),(1582,623979815249778180857082904730),(1583,1148547110146531482),(1584,1445724206037213237),(1585,17114579007),(1587,14020088499304699224117),(1588,1711436583985127484),(1589,140203907358903),(1590,3121473),(1591,176480005750844),(1592,37782916652445147639250992),(1593,309519166034519324153791029289),(1594,1080969476504428716),(1596,990912328102273171),(1597,140204444229815),(1598,14020088508102268952661),(1599,14056711752231344865312),(1600,1711436585126027349),(1601,140754602647735),(1602,37783101309053563638030404),(1603,1148554810351902903),(1605,11363757335096391540756),(1606,13134644789265474297892),(1607,986391685037899923),(1608,96716463925156082222358553),(1610,1058467972988494019),(1611,13577312604388730855503),(1612,1711436585125814331),(1613,93090424327065744601022489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475951,get4 s2475951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xefa393c36107f9 0x13fc20887298ba2 0x1ca23abc32f0026 0x1ec00986d300ba) (w 0x157422f86b10cbe 0x1c943ab832f0e4e 0xcbc2e7832f0ba6 0x1b4e2b38502865f)) (q (w 0xf0c02d81270a09 0x1e4199800f0026 0x19a44ab4725865e 0x7361ab81cc8cd3) (w 0x23b44c28b9d1165 0x312394c91f126a 0x50608081030282 0xff20e1c30b0385))) (q (q (w 0x13fc230865b1536 0x2c723abc7250ace 0x3c1df805b024e 0x1d8e03c832f0026) (w 0x252c4b684b3130d 0x4ec09344b98972 0x198c2ec8a0e8277 0x2c740938059041e)) (q (w 0x1e403d836f001e 0x1c943ab87630f7a 0xd9c005420f865e 0x584281432f86d2) (w 0x4c022436f82d2 0xdf6376837c8e4b 0xccc1b78b410015 0x1c96107872507ce)))) (q (q (q (w 0x14123abc24d0be1 0x17ec4d042f185e2 0xd9400547639336 0x80c0c747a186c6) (w 0xdc33789088f63 0x19bc48147c78e1e 0x214c3b189928f93 0x16c09382048ec7)) (q (w 0x1dc009800f077e 0x1f2c1f38b408f97 0x1f5612d89308f97 0x25aa3e5c7570f95) (w 0x2a41cc9070ce2 0x1f2e1078a450f96 0x2c1b1835d0f8d 0x83e3e5820f148a))) (q (q (w 0x24ec59789b31381 0x1f2e4ca88f31346 0x21ee498831511d1 0x83e392865b041d) (w 0x1c961f3839d0089 0xfbe1f7843f0789 0x1141e280111069 0x24e45aa88d4887f)) (q (w 0x2692449c92311e2 0x16da25ac4bf096a 0x19b44b649d78e4a 0x275e12789d693f7) (w 0x269a09dc09b0275 0x262a4fdc03713f6 0x253c4d489a3055a 0x133a4ffc99512c2))))) (q (q (q (q (w 0x20d41e144cf8cda 0x2714282800d0012 0xccc28248358666 0x10fc2ea89fa9403) (w 0xccc1b788351402 0x26ac4d7483593ae 0x242414e89369357 0x19c428649ab9356)) (q (w 0x26be4e287bf0a1b 0x2806199836f06c2 0x281e00480371515 0x173c507ca0113f5) (w 0x13fa50cc83513ae 0x12f44b24a3d8666 0x133c2ea893f147f 0xae43e58b630cda))) (q (q (w 0x169c006855d0cba 0xdbc1d285b90696 0x28045078a3d0666 0x169e2eb8c5286df) (w 0x280450c836f15f1 0x1a821b7c9d7106a 0x69c11b42f185e2 0xbc435489fa8f97)) (q (w 0x20d4199836f09fe 0x20d41b782f10cee 0xcc411b42f18666 0x192c2ef86c5034e) (w 0xca414585b686df 0xd5c0e6859502fe 0xdbc1fe81610276 0x17c331865b0d56)))) (q (q (q (w 0xfcc1fa809d0236 0x11841df80750426 0x10e41cf845b00f6 0x81410784ff0f4a) (w 0x214c216436f85e2 0xfd632d83fc87e7 0xfd221cc39d0b6d 0x28dc510483586ce)) (q (w 0x168c3cf86ef0cc6 0x1dac3c787790bfe 0x20d400680090eb2 0x41c0b0836f0ace) (w 0xce41d285b9040a 0x23ba1b7c2f1041e 0x214c01b8921085a 0xe741e044898912))) (q (q (w 0x27ea3c7c3e70ed7 0xfcc47748358cb6 0x275e49089a507e7 0x267c47785fb00a1) (w 0x26444908999134a 0x41c33184889403 0x2604036898e8913 0x1b64a2898d119a)) (q (w 0x20d2507c87311b5 0xbc432f82f106de 0x1e941cf807486df 0x28f61b088349433) (w 0x1ca4d7c363135d 0x26bc1b6831f0872 0x49450c8a45147a 0xbc41b7820f040a)))))) (q (q (q (q (q (w 0xd2c1a88af885e3 0xdaa178c36f05e2 0xa34082431f80f6 0xc0c176428d81fa) (w 0x253c256897086df 0x26be17689208873 0x23ca1f9c3f31241 0x118c63c4a19949e)) (q (w 0xccc2f74a3d8012 0x294e3ab82f0949f 0x24556c0350b6d 0x271c1c5800d158b) (w 0x294c10782f1148a 0x294e5ee85ee841f 0xbc4527820f1069 0x37e38d80de841f))) (q (q (w 0x49a178c38b0b6d 0xbc238dc13f02c2 0x1c6c28381690ace 0xf142ea89fb0022) (w 0x111419987250906 0x93c2db4835841e 0x5843d28506949f 0x1c6c2834ac780f2)) (q (w 0x2b461b383fc8e37 0x20d2569c037102d 0x24c241ac20f0936 0x237256ac91b1426) (w 0xbaa56bc30b060a 0x22aa578caab0e0e 0x17a257c4c7095e 0x108438d44c78a5a)))) (q (q (q (w 0x2aac477452d8022 0x2b5c578471b9242 0x24142fe890695e3 0x1c9e39388349603) (w 0x25bc41ac6711215 0x1c9e39389fa963b 0x17d2563c169158d 0x159c0064b1f8402)) (q (w 0xd745c94b2f86c6 0x9341248236966f 0x2da62ea83c49673 0x126c393820f088a) (w 0x29dc576420f841e 0xff2393cad50d22 0x2dde1288b73837a 0x49c00780090422))) (q (q (w 0x299c32585690ace 0x1ab4359805b00ba 0x17445ee83bf008a 0x240934a67841e) (w 0x194e134865296f3 0x13fa5bdc19d11e1 0x2e4e5ee83bf088a 0x298a5cecb9f1235)) (q (w 0x269449b88ef0bfe 0x26444cc894b11a6 0x299c4fd4b9f9242 0x2eae0de829894cf) (w 0x25a20b1c1630275 0x2e640384bb38cda 0x13fc0b18504976b 0xa4409a803082c7))))) (q (q (q (q (w 0x2ed402f41358532 0x294a5dac1170242 0x17c2529ca670ba2 0xc2c1774a6795ba) (w 0x5ee0bd8b489773 0x1f1a174c70d05d1 0x2dcc2db4b498376 0x27ec3598ad3177f)) (q (w 0x294c2f183e7041e 0x2f0624d848294a7 0x1e3c5f1c1b50b6d 0x27ec359856715a6) (w 0x27ea529c20f14a6 0x1425fec20f0d66 0x7ec2f84c038c12 0x40416c8182980f))) (q (q (w 0x299c03942d98fee 0x30b619d89289837 0x1faa617c0990061 0x30d626c8c319682) (w 0x23ea3eac7d51199 0x146c4a84c2d985a 0x2b644404c3b92ca 0x2c8e09e8b2295b3)) (q (w 0x22a2624c315121d 0x12be25789510976 0x25b44ae84b11169 0x159c3d244af895e) (w 0x8da25dc5010a0a 0x57c281426184c2 0x1c2e38589a698a3 0x244a628c16718a1)))) (q (q (q (w 0x314e49189190a36 0x18fa632c09d0061 0x3b414c463f8bfa 0x284c49a40ed8522) (w 0x1a3457685fd123e 0x3443f44aed8d22 0x2b5c62488da98ef 0x236c538890e9893)) (q (w 0x311a644c69115ae 0x146c4c24c478d7e 0x30ec4b74c939342 0x24fc51f8950993b) (w 0x26cc2d14a3f96ea 0x327e34286ac96eb 0x1120e1c6090385 0x294c650c5d50cb6))) (q (q (w 0x1a1416a81a294a7 0x328e1858bd48347 0x8143d280790275 0x6f41484ca582c6) (w 0x68e57c81a3194f 0x352589c07b1625 0x1ec400540d598a2 0x2cb44d989cc8f63)) (q (w 0x314628d8958965b 0x32a649885ff1265 0x2c62655c20905fd 0x324c4ad4cad862a) (w 0x268431589a89927 0x2dee5bd88d4995f 0x2c620e9c1d304a1 0x63a4f0c5fd13c2))))))) (q (q (q (q (q (q (w 0x159c61a4cb183fa 0x1ec40dc800a9967 0x13fc65989fa8f63 0xccc3928c791786) (w 0x1e3c61a472594a6 0x32c2659c6b30ace 0x7f417b82311692 0x4742f183bd00be)) (q (w 0x2bf43e34b49840a 0x6c407b87b103ba 0x1e4c5a485d91726 0x81409181251966) (w 0x776529820f0e4a 0x27143c78c3115a5 0x27ec2e88bdd18f2 0x294c0ee85d11726))) (q (q (w 0x1c964ea881283bb 0xccc0b384a1013d 0x204c0928c79147a 0x7745298c430e4a) (w 0x128609182fe8667 0x310c19982090016 0x294c10781dd0f7a 0xcce362865283bb)) (q (w 0x15a40928c5f1479 0x77665081dc8ca7 0x2302392c6bd15d5 0xaae4d682a90556) (w 0x74e0fc81d3046d 0x16da0d9c1b304a1 0x7e413047938496 0xe745df42618642)))) (q (q (q (w 0x27ec5e18567001a 0x178a3e3c1dd073e 0x674462481397c6 0x18ac39849ad91c2) (w 0xe340ec82509693 0x1b5c35641d984ca 0x30c61728292977f 0x7741cf87c709fd)) (q (w 0x255c26288ae8f8f 0x12c44534ca1928a 0x173c3e34cb3895a 0x2f3e02d8bce996b) (w 0x25644588cb30029 0x251c467896911d6 0xbdc122838e9967 0x29545d58af8996f))) (q (q (w 0x19f42ce817d14ab 0x196c1f786cf0022 0xfbc33e81a29973 0x346238505023a) (w 0x196c1cf8bc30aba 0x83c3e38c471972 0xe7c5e1855d001a 0x196c3e341a383ba)) (q (w 0x27fc51f84ce87df 0x133e1d282b90baa 0x2622623cc511305 0x25344af89931692) (w 0xfbc2674b499336 0xe7c65a85ef0f8e 0xba0d1c1a303ba 0x15e445b43ef8baa))))) (q (q (q (q (w 0x257c46a89931312 0x19dc3564579929a 0x1f1c10781a318a3 0x15742b0800c8347) (w 0x32e432d84ce9973 0x1dc21f8504899f 0x2d244d0443f8baa 0x196c21f4b498ec6)) (q (w 0xe7c2f787c7099e 0x10fe0d18cb503ba 0x2cc402d865b0789 0x68c21f85d50976) (w 0xe7c2f787c70022 0x15e447841a383ba 0x19640d184fe878b 0x68e0ee839f0f8e))) (q (q (w 0x77627c8c0b1525 0x83c52984450786 0x30243eb420f8346 0xff45de88168787) (w 0x83c1ce803713f6 0xe4c342838c841f 0x2da432d820e887f 0x83e10781a3088a)) (q (w 0x259c25dc6711205 0x15e619682fa899f 0x1f1e4aa84731279 0x294e49b831511dd) (w 0x141a598c7a30f2d 0x2ff265ac00d0246 0x168c036420f841e 0x1f5c3ec87a30f76)))) (q (q (q (w 0x111424d8b6880db 0xcda0d1c20f0346 0x174433420f8462 0x126e20d800c888b) (w 0xa5a20dc41b00e9 0x14a426342978696 0x219e0048a8a898f 0xe605800305f1)) (q (w 0x131c0a4843b0a85 0x302c17c85071526 0x17a545c12513aa 0x140427f811d082a) (w 0x2ff62b386aa96d3 0x250a20dc41b1389 0x1ca65dc93d0a36 0x31e265ec4fd0746))) (q (q (w 0x32ec4a64cbf884a 0x330654985009977 0xa6414882cd01a9 0xb3619680c281ab) (w 0x141a661c30b05d5 0x33c018413f827e 0xfde18283f6998b 0xafe15e82bf1139)) (q (w 0x30a2663c19d1919 0x4e40bf4c298a4e 0xc6c0454cc982ae 0x95e12b83168117) (w 0x112a18bc00914f1 0x106423d83bd0a5e 0x2a4c50e431b8c32 0x2744162879c94f3)))))) (q (q (q (q (q (w 0x2a2c50f8008858b 0x332e2108810943f 0x1092666c7bd14cd 0x26cc3094ccf80ea) (w 0x2a4c60946138e7e 0x1e7430d88310842 0x160a162c9d1058a 0xe4a609c0870106)) (q (w 0x2d421c9c32d069a 0x7e417b4cd19062 0x335612682f899a7 0x29e251cca39023a) (w 0x49403a4a799022 0x33661008c8e99af 0x32744958a131229 0x2b5c3474c9d92de))) (q (q (w 0xd8c4e8807299b7 0x24a4541892e99bb 0x19a462385ff1932 0x1d82629c72718a6) (w 0x266a3b0cb79001a 0x343bc4c47988e 0xd9c43347798016 0x326418682ea99bf)) (q (w 0xc361828a0d0e1a 0x29e2670c8310f79 0x4fc4e34a79883e 0x194a09fc41f19c2) (w 0x205c1b182c503ba 0x194e21d8506858b 0x33861b28a8b00e1 0x24d2671c44909fd)))) (q (q (q (w 0x1a444318609060a 0x40a56acad50d1a 0x20b2672c15b02ca 0x7343594ce7883e) (w 0x33a620f8810839b 0x291a5fdc6c717f5 0x1aec3554ceb8d8e 0x23645c088a08d77)) (q (w 0xc7a676c90111f6 0x337c359431f80f2 0xf7266fc1cd0b9a 0xf761828c990676) (w 0x33be1ac835b10cd 0x29d627f8a750a0d 0x238a678cb751505 0x1bd6463892b0dea))) (q (q (w 0x253a3bcc0090ef1 0x10dc13a4cf38762 0x33de224862899eb 0x33e60ce82af0041) (w 0x228267dc6711179 0x240267ec29f056a 0x1ca44ad4cff8cde 0x22ec57d88dc8e53)) (q (w 0x16644b44d0191d2 0x259c471892b118e 0x341658a80fa9a07 0x6a41cb82330b19) (w 0x7ac0f68189151e 0xb74344426d84da 0x25421cbc6cf09be 0xc7c359458d9612))))) (q (q (q (q (w 0xa8c12c803a951f 0x137c16f86889613 0x2aac5148c0c9a0f 0x1cc62fd87309a13) (w 0x154c685c16f0af9 0x2bc28e8ba89a1b 0x20c042837e9753 0x13e11a804e9a1f)) (q (w 0x29a1cfc39f0fe1 0x9dc4d540a780f6 0x26ae2af8c4a8fe3 0x3252597c169165d) (w 0x28f44ea452d8a5a 0x2fee2b28bfa947b 0x952625c05919a1 0x142c44142558ba2))) (q (q (w 0xd561aa80fe9107 0x329200ac4c50029 0x159c09f449d893a 0x28ce28e8a32827f) (w 0x1642371c6e303ed 0x5c01d459180ee 0x32961a68cb68077 0x226a5d4c4ab1751)) (q (w 0x135c16c489b8fbe 0x287e0928a1e85b3 0xca2136c6d104d9 0x293403643298276) (w 0x2c2600b8b0880db 0x42a0a9c45902a5 0x9342fb8757087a 0x5a41c585b709b2)))) (q (q (q (w 0x1aac2af85630d5a 0xc9c0e844598d7e 0xc9e0b4859083a3 0x168201dc0830075) (w 0x226c0d445918996 0x226e13b8af08b43 0x123216cc03f05b1 0xcfc1b74af1815e)) (q (w 0x9fc15781a0996f 0x1b6439180a904f6 0x1bd20d0c6f70df6 0x1f3a37ac93f0606) (w 0x2c3c646fb8016 0x1ab2391c009001a 0x3437d478d8d7a 0x19c448646fb8012))) (q (q (w 0xb742708c568f9f 0x27f64fe8c0c98af 0x33464988a6f115d 0x344649d8a6f1171) (w 0x9b616d826d0009 0x2c0a607c4db181d 0x19c44824b0385b6 0x203c34f8b509a27)) (q (w 0x33bc3564b5189ee 0x30e2677c6c517fa 0x8240384d1589be 0x4c1064d178842) (w 0x51c50f8d17084a 0x2ca4222854305fa 0x48c28085070876 0x51404f4d1780ee)))))))) (q (q (q (q (q (q (q (w 0x1f0a68cc53b1816 0x111467b47c386c6 0x337421085f69a37 0x108465a4cdd840e) (w 0x1dc2b48ce11a3b 0x317a670c1231956 0x338262fccdd024a 0x147c5014cdd86ca)) (q (w 0x154c2c0451f8a42 0x1f1c5448a0302de 0x21d43fa8a3f127a 0x402290c9551066) (w 0x6640e74101863a 0x66637886f7007a 0x1efa378cc0b0419 0x12561a487e9092a))) (q (q (w 0x27723dfc4fb05f5 0x33824eec62919ee 0x338662f800b0f42 0x2c7a3b8c7710d21) (w 0x8d44ee47bf8f7e 0x8d611a8336963f 0x6aa19bc2330355 0x166446a4cf78462)) (q (w 0x266c47889391342 0x141c44785008b33 0x260c65688e6911f 0x347e49789851312) (w 0xddc2378aa31405 0x12f43ae8797172e 0x29ec4c1446f8606 0x1e5e4c089851286)))) (q (q (q (w 0x1a3c62385ff0cd1 0x17fc475468f8d22 0x311e33788f8972f 0x15e266accd505f9) (w 0x1c465a820d0876 0x348603c80770246 0x200442088851115 0x2114444888a9a47)) (q (w 0x1643144805900a 0x1e468b484580b6 0x222e1a886ae9113 0x347603b80791a39) (w 0x48c5458cab00e1 0xa743b84cab9a3a 0x349e2638a1c9a4b 0x1b3c0be84df0b2d))) (q (q (w 0xb740be8d148b2f 0x7e45b480729a2b 0x25c2694c9d50406 0x278c4b74d2b8f9e) (w 0x25a449588e312ce 0x34b62638b6893c7 0x6a2669ccd300bd 0x8b417b4d2f8466)) (q (w 0x2eda137c26f0446 0x1de439186fb002a 0x22da18bc77b062e 0x253447888d5002a) (w 0x10a37dc95f1326 0x1b2c2ee826d1a0e 0x9b6659898c8087 0x23da391c5611955))))) (q (q (q (q (w 0x1dee49587798ce2 0x2ede02e85291439 0x177636585dd1a0d 0x1252659c4ad0a55) (w 0x11842d7450d8a1a 0x187410087be9a0f 0x14d4195880f0a6e 0x30d40c684a08a6b)) (q (w 0x175430a45378b6e 0x6342508a9c8c3b 0x262a250c5b10372 0x18ac4ac47478e8e) (w 0x203e1e08c348f7f 0x3400580351869 0x34c65458cab1886 0x34ce33f8ca715f1))) (q (q (w 0x1ec43f583a10b5e 0x136469482f7041e 0xc08e8a8b09fe 0x34d632c865d1a2e) (w 0x13641258d330b61 0x345c69a8b2905ee 0x1d2699c6590cba 0x34d64ea8c9513a2)) (q (w 0x235c45c80151329 0x34de4b0894f11e6 0x16c269cca9b15f1 0xa4457c4d3b8b92) (w 0x1e424d84fe9a7b 0x2e944a34d3f80f6 0x83c2e48cb0974b 0x47402f81fd05ee)))) (q (q (q (w 0x2fc230844b0a06 0x1144ea80751a72 0x34cc69a86211a7e 0x1ef429a8d1a841f) (w 0x197432c820e8a6b 0x16c433f8d3c841f 0x2ca417b820d031a 0x19741078535088a)) (q (w 0x18c4699807b0cb2 0x83e699807b00f2 0xd42d985d5101d 0x28741908b070066) (w 0x48c10789d5192a 0xc8417b45b38a02 0x168250ecd2916d2 0x109432e87b100ba))) (q (q (w 0x16cc26c8a1d0fd6 0x275427f85010246 0x30f42db45a1841e 0x118454d85d7065a) (w 0x16ce03d8d070822 0xcb4225845d0b5d 0x24fa50ec5b1161e 0xec45b04b078cda)) (q (w 0xc04347806d160e 0x2d865a48b5d0ec6 0x17c225845d0b6d 0x2d8458782f703fa) (w 0x27fc0228a1d0bae 0x34e2022c6590c42 0x140c08e804507a2 0x34d469f87eb0b66)))))) (q (q (q (q (q (w 0x11610789d50b42 0x11432c8d1b1a61 0x6d413281e48a07 0xec44d645a185b6) (w 0x1684526806d191a 0x2c1c3eb87a30352 0x2ecc5a48b5d14ee 0x1d8c2d783cf13fe)) (q (w 0x256c3e387e48b43 0x2c1c1d8895112aa 0x1a343ed806d0f36 0x28fc4ff8b4916ba) (w 0x19742d085d70baa 0x14243f58d21001a 0x2a2c02284450ec6 0x1b6281820f0cb2))) (q (q (w 0x16bc1e0861d15f1 0xf0429b45038026 0x1b400985030baa 0x26ea036c6591516) (w 0x1fac3e6850387a6 0x16865b089fe8a6f 0x16842d9c3d114f9 0x2c3c0d8832d0882)) (q (w 0x120e00984830cb2 0xb741c7c677071d 0x9c42d0843f0302 0x120c2d885d70baa) (w 0x1e403d85350a6e 0x2a2c022844500da 0xbea022c20f0cb2 0x173c2d7406d9652)))) (q (q (q (w 0x16bc1d080348303 0xcc54c420f89fe 0x112422086508067 0x4742d88543048e) (w 0x6041d08cb50a0e 0x2a2c2e78033041e 0x48c001443f8cb2 0x10fc52d800b0883)) (q (w 0x172403a443f8b9e 0x10fc2d885af07a6 0x11432c8a8b0b9e 0x10fe1c585b0808b) (w 0x11421f865d1111 0x1c440744498cb2 0x150c3ab8147143e 0x140421d84211a36))) (q (q (w 0x175432c80450a0e 0x325468d89ca8907 0x48c09282f5101e 0x175432c80450906) (w 0xe8452785a68907 0x11145948425166e 0x196428385010876 0x197402284490906)) (q (w 0x13641ae8af88877 0x10ee022843b0246 0x10ec1a7834d09b1 0x197468b443b808a) (w 0x120e21f834f0893 0x310a29ac0450cb2 0x112400587b1066e 0x175c21d86590cba))))) (q (q (q (q (w 0x111454b43378a6a 0x11243d881ab00ba 0x10ec19b80130cba 0xcde32c85350bae) (w 0xcdc1a7834d0015 0x2b2a19bc0450876 0x346c27f443b8ca6 0x2cda224c7bd083e)) (q (w 0x4944ea84451652 0x1e41b684490a6e 0xcdc32c865d00f6 0x49429b4449808a) (w 0x14d619b86590a0e 0x341c29bc4610b4d 0x114224834b0a6a 0x2a6a224c33700f6))) (q (q (w 0xbd43e9453588c2 0x197427f8507088a 0x6ec29a85b10bae 0x1ec03c804506da) (w 0x1ac432c8449066e 0x107c4f442f5808a 0x8340a48c8e866f 0x120a224c4450a86)) (q (w 0xbd432c80450b9e 0x141c1e98cd68907 0x120c2d0cd070b5e 0x25ba30ec2f50b9e) (w 0x2c9a329c9890956 0x194c4af475780b6 0xbf468284e48ca7 0xe1c1c183810d12)))) (q (q (q (w 0x36432e86cd0caa 0x63405f802f06da 0x134c2d781b10376 0x296c24180790b62) (w 0x11430e800f0026 0x2752022c2f50b9e 0x1c8a05fc1250876 0x8d455742f586be)) (q (w 0x2be417a843f1a62 0x2edc32e8d2700b2 0x20b217ac0450cb2 0x2a2c019835f8842) (w 0xd3c17a436d887e 0x19645db836d0e46 0x137c2cd42f5808a 0x287c0ad80c70cee))) (q (q (w 0x1dc68e872300e2 0x349c02c865d0cb2 0xd7e1af87ea869f 0x3364004804f1885) (w 0x9d41a7835f13aa 0x11432c8bb71a4e 0x1ec217ac2f50baa 0xd3e6558d310466)) (q (w 0x10fc091880305f9 0x19646938059069e 0xd3e17a8209008a 0x2c3d882331885) (w 0x19dc33e8a8502b6 0xd3c2ea89d11a4e 0x2ae217ac04505ea 0x2e844ca434f8b32))))))) (q (q (q (q (q (q (w 0xe060de8af886db 0xa6414882d514bd 0x1dc21f838115f2 0xd41d083cf196a) (w 0xe0617a85af017e 0xd741c1c15b09b1 0x329c0918348870f 0xe1c17f843b8522)) (q (w 0x2a14263822715f2 0x19dc33e867f113e 0x196432e875704ea 0xa241c5d5008a) (w 0xe0a1c3c3870876 0x3322001c00319aa 0xe1c0018b150202 0x19dc33e867f150a))) (q (q (w 0x17542eb802f008a 0xbea001c4830cba 0x131c2d381f91672 0x188428385010742) (w 0x175c32e81a70cb2 0xe02080c0bf0fd6 0xb3408040038006 0x98419084d90246)) (q (w 0x1fac0018d2d00ba 0x175c32e80bf034e 0x196417a83810c42 0x10fc2504003808a) (w 0x406009888f0246 0xbee4d4866f0909 0x240a190cc8d1749 0x24321c0c66f0b4a)))) (q (q (q (w 0x1d0c1c0893b01ca 0xbec34687d70f46 0x9d4652889f0a12 0x2a1402e8231070e) (w 0x19dc33e867f0356 0x4042dc85d70baa 0x48c00587b10322 0x19740fb8763111e)) (q (w 0x11432c82f50ce6 0x16c2001c0030026 0x186c2f841898312 0x8c669381ab8402) (w 0x1b2c116804f0c9d 0x2fc10780331a5a 0xc2e780450462 0x6060c08002841f))) (q (q (w 0x1dc0fc843f05ed 0xe840c0422d8b9e 0x34b4107822d196a 0x173c11880bf0066) (w 0x8c408080450006 0xe02280030b9e 0x33a405fc4c709fd 0x33444ab4101883e)) (q (w 0x235c57d89948303 0xf4c2d7420f9346 0x8c62d08002845b 0x24ea13ac66d13c5) (w 0x1f643dd8275041e 0x83e3b1834f0d1a 0x253a13ac66d1745 0x25c44d189a910ee))))) (q (q (q (q (w 0x83c17ac36d04ea 0x141c284840316c6 0x1964339812513aa 0x140c3f585d50bae) (w 0x196411886210346 0xc32e80450202 0xffc5818040841f 0x8c61cb86cf09b6)) (q (w 0x2a2c283834b0a6d 0x68c28187eb024a 0x196410785a10c42 0x114001810100f6) (w 0x2d7a17dcd3b041f 0x1a343eb87a30b4a 0x2d8c17a8763069e 0x7f42e4818f0322))) (q (q (w 0x4043398509098e 0x11432c820f0cba 0xbec2eb85d50b72 0x116c44f41018006) (w 0xbec080818f89fe 0x229a080c003008a 0xbd61d8893f181a 0x168a1a7c7bf12b5)) (q (w 0xbd63d1878105ea 0x22cc46880151291 0xe0e4ad8381931e 0xcb40fe86b105ed) (w 0x1141078529098e 0x11417d818f0202 0xe0c47641018006 0x193411780be831f)))) (q (q (q (w 0x1b2c23c8d070caa 0x11400181010b9e 0x2ca41068c8e8007 0x140c4e78a3d088a) (w 0x1ec03c86210346 0x140c4e740458aba 0x20b468d8447147a 0x1ec03c80450f7a)) (q (w 0x11942d784630aba 0x3dc2e4865d0006 0x16c2022c6590006 0x91c2d840bf8496) (w 0x329c2928baa8203 0x136405f8a3115f2 0x1140018561087e 0x32e4004803283fb))) (q (q (w 0x108401a420f8ac2 0xd610385f71462 0x136217dc6f105fd 0x2c4c0228003064e) (w 0xe1e0fe83838006 0xf4e0b381691a31 0x10845e18b2905f1 0xffe0b483d30066)) (q (w 0x7f432e80030246 0x114001856d070e 0x32f417f41fd83fa 0xc3c98a4f1462) (w 0xe1e0fe86210346 0x2be433f835d0521 0x11426c83870b5a 0x7f6001856103fa)))))) (q (q (q (q (q (w 0x33521aec56109b1 0x81c2fb84fd163e 0x7f41ae83879886 0xe0c0fec0450006) (w 0x2f0c68d85ee86bb 0x48c1e980710842 0x7f41ae838709b2 0x7f632e80450006)) (q (w 0x12820c4c1890f61 0x199a0c4c18902d2 0x175400987b10782 0xc02281fd0312) (w 0xd7437f8af886bb 0xc0fe81890cfe 0x16f44a74045808a 0x1120c4c9a3132a))) (q (q (w 0x8d417b40458cb2 0x404365864f1832 0x10fc006856d017e 0x28c20fec5cf0d3a) (w 0xcc004835d817e 0x1a7432c843f03fa 0x11419385cf0cba 0xd454e41fd8006)) (q (w 0x15841ff4327887e 0x6ac192811d064e 0x196432e81fd0b5e 0xc02285cf0d3a) (w 0x59c5798af88357 0x6ac52d800b02d2 0xc02285cf0d3a 0x1141cb8a54808b)))) (q (q (q (w 0x15b405f8a310006 0xc34e843f09b2 0x13f420a85788357 0xd340fec7930746) (w 0xd3406a8af8864f 0x114001855d09b2 0x4419385ad0742 0x13640d586210346)) (q (w 0x131c02280030aba 0xf043c98a3081ab 0xd3413080d50fd6 0x114001855d09b2) (w 0x19740d386210baa 0x15b206ac1ab0bae 0x30c0df42618a06 0x15b45898b6101ee))) (q (q (w 0x9843f5812513fe 0x175c022800301aa 0x6ac31081a30baa 0x1ec467b8ca481ab) (w 0x172407b426189b2 0x35433b867f04c2 0x175c02280030cba 0x83a06ac6590356)) (q (w 0x16bc4e8855d006a 0x345201ac55d087e 0xd243f48317052e 0x175c2ea8387005e) (w 0x197432c855d006a 0x6ae34e856c806b 0xd2c16782f3071d 0x6fc2fb884f13ba))))) (q (q (q (q (w 0x3dc23187bd19d2 0x136432c83870bae 0x196401a81ab070e 0xd6001804501aa) (w 0xe1c01a83370015 0xd606a86590006 0x11406ac73915f1 0xe4a01ac003006a)) (q (w 0x9a432a84430b12 0x6ac005820e8357 0xc34e856d0d3a 0x11401a85cf0d9a) (w 0x6ae03b82fa806b 0x11401a80d50005 0xd62fd872a8007 0x1163ab8b29197d))) (q (q (w 0xc06ac55f159d 0x8b421f86b2841f 0xd1a130c0030066 0x1f5c3d184cf05ea) (w 0x1bec0c7826d0d1a 0x19ec27f81410a12 0x1d8c01781f70cf2 0x60c07e4297949a)) (q (w 0x3ea07ec11d162a 0xa5c35542f38d0e 0x134c56f83371a0e 0xc06c85b10362) (w 0x229a14bc2610016 0x250c49388c306fa 0xc5e3468ae50fba 0xa5a193caff0545)))) (q (q (q (w 0xd8c35942978cba 0x104456f8448866f 0x27540048507083e 0xc19b800f024a) (w 0x140c56f87cc868f 0xcdc26c800300ea 0xd3610783470006 0xd1c14b86770d55)) (q (w 0xa5e1078003066e 0xdf603983cf0b5d 0xc14b85670a1a 0xce00680328707) (w 0x60417a8a7b1975 0xc043eb87a30e86 0x9b40fb82f70862 0x29343b188390df6))) (q (q (w 0x3f460f82f285eb 0x141207ec11d162a 0xbd42c6406d80da 0x6d4017806d01fa) (w 0xe842d880bf0cba 0x317c03985af0d5a 0x3642b3803306c6 0x83c00182970706)) (q (w 0x1ad4575803280db 0xc14b856700da 0x1b63d084a08067 0xcc004836306b9) (w 0xc14b856700da 0x29ec60282a28067 0xd24556406d8bf6 0x67446f40fd801a))))))))) (q (q (q (q (q (q (q (q (w 0xbce53d83211186 0x1d0c179818111d1 0x60658c87d70f46 0x274c3ec8a831a3d) (w 0x1d8c0c0887b05e6 0x255c2c888a88303 0x255449488c5127a 0x20e437d826d0302)) (q (w 0x1a0c342865d0282 0xd8c62f86ad0d6a 0x159c2a2820f01fa 0x17542eb802f0b72) (w 0xc14b80d90066 0x2c1e08b4081b3 0xd8c62840fd8026 0x175407e80d90012))) (q (q (w 0xc14b85670066 0x366360807e8067 0xc3c24a41418006 0xa1c00182610ace) (w 0x6920c0c1410066 0xd342b38495193e 0xcc1b082870302 0x16c20c0c0030282)) (q (w 0xd840dd806f193e 0x317c164804484c3 0x1ab424a86b5034a 0x4941a382f90ace) (w 0xd8413081810022 0x5041078033050e 0x2ff454e40338006 0xcc2e786bd0e4a)))) (q (q (q (w 0xd9422040338006 0xe00180330ad2 0x2a72019c3a10b5d 0x19c448041418b9e) (w 0x147a107c9650303 0x16042c18a890aa6 0x11cc3ca87b708d6 0x9b62b38a7884c3)) (q (w 0x23b414bc3151a49 0x15a400642f3920e 0x14d466742f58ace 0x1f2a190c86b0936) (w 0xd9c5d542138426 0xd36150806a868f 0x141c00983a10b4d 0x1dc3598161111e))) (q (q (w 0x223c01985068027 0x2a721aec6b302c2 0x6d42da438395d6 0x8b61168cb4870f) (w 0x216a1c7c56713c9 0x29d4212888f00b6 0x2d544fb8be88727 0xffe01b899087a7)) (q (w 0xe0a218c037133d 0x159c2b4855f0dae 0x77221dc65f0cb6 0xcb417b444186a2) (w 0xbd401980bf0896 0x157c1ea8621071e 0x10ec32f844106a2 0x26442ff89a48877))))) (q (q (q (q (w 0x11fc32844419332 0xbdc08e82350eae 0x198c05f810105fe 0x2a7436286b70d52) (w 0x15a42af843b0706 0x2df41fe42358ace 0x8d632d82350707 0x8d42b3876b0b5d)) (q (w 0x2e4c5ee822c8877 0x8b611a843b066e 0x13e40fc85790dad 0x7e6549852f0a62) (w 0xcb413281d300bd 0x197c31086d70896 0x2f8c1d08505023a 0x7e411685e307aa))) (q (q (w 0x196c2af83630d5a 0x74c1e085b683a7 0x196c2f18567036a 0x74e32d8ad3045a) (w 0x68c3ff8be305e9 0x196c2f181d30f1e 0x281a0e9c567045a 0x6c43a941f98836)) (q (w 0xe0a0fcc1f901fa 0x17a0e9c65b03a6 0x112c2d6811d1642 0x8d60d183a30a0a) (w 0x13f41d0879305fd 0x192c3228649046a 0x8b459782f50d5a 0x198c3ab422d83a6)))) (q (q (q (w 0x49463c8cd5084a 0x197c57580730d8a 0x74c32d822d15a6 0x74e2b4856701fa) (w 0x2bd20eec36303b9 0x77440b8495050e 0x196c2b3856903a6 0x36281800c83a7)) (q (w 0x74e0e9865b0705 0x7762b3856909b1 0x29e4359836509b1 0x74e0e98c5f03ba) (w 0x76635681d90dad 0x8b6491836f1271 0x8b44df842d121d 0x275a116ca0d0e1a))) (q (q (w 0x1fc411687c10cea 0xce41ac82b31442 0x16409c821103b2 0x141408381270fda) (w 0xf041d086630022 0x3f42f1876317c6 0x157c25c85670ad2 0x74c32f865b0b72)) (q (w 0x8b632d8ad283b3 0x76632d81d915a5 0x261c4cf8c2b1349 0x1d8c01b894b12da) (w 0x76411ac5090a62 0x76632d855f0a8a 0x234c49080f311dd 0xdc4cc8991134a)))))) (q (q (q (q (q (w 0x4e4218838d0536 0x49c3f681b50dae 0x141433185b10cbe 0xbd401986ad0202) (w 0x74c1c7843f0022 0x196c2af85690ace 0x206c46141d983b2 0x16d2132c92711f2)) (q (w 0x8d40ec42b396e6 0x76632d855f0a8a 0x94409380590421 0x441d085ad0a0a) (w 0xdc6778b9e846b 0x74c1eac663065b 0x196c0ec865f0ba6 0x1c9c44989928837))) (q (q (w 0x2e4221dca1b141a 0x5cc5b844438d8a 0x18442be857b1a1a 0x1f5c3ed87a30f36) (w 0x26444d289370e4e 0x22444a5896d130e 0x110c01b880d109a 0x3ea223c4b90472)) (q (w 0x198c17084e90272 0x6f42518127063a 0x16c40b18505073a 0xbc00880330b5e) (w 0xcc1e082b28067 0x196c2af8c0103a6 0x159c20d8a9d0886 0x234a159c1d90ad2)))) (q (q (q (w 0xdc4a589910b8a 0x14245498215088e 0x106c54e8c010566 0x15a42b3854503a6) (w 0x76432f865b0abe 0xd6432f86d683b3 0xace32d86b30d56 0x1abc0b0800903f1)) (q (w 0x16da0fcc5e317fa 0x13a423080fb03b6 0xc7409d84a309b2 0x7341ad83850712) (w 0x197c0fc86d70d66 0x196c2f181d30566 0x76427f8bdd0a02 0x76e56886b281f7))) (q (q (w 0x1d4c26c431d8cb6 0x1acc0b0836b036e 0x7e4363850109fe 0x13fc28080fb063a) (w 0x196c2f181d903a6 0x1aac1ac86d681f7 0x7341fe41f98d66 0x3ec2988527063b)) (q (w 0xf5207dc65b03b2 0x3ec2e9865b0cbe 0x58421f40fb83a6 0x16f44c843858a02) (w 0xdc4a5899f0713 0x13fc6838384873b 0x3ec0ec83858d66 0x341c24485068837))))) (q (q (q (q (w 0x7e436b835b153a 0x1acc19c86ab0cb6 0x1126600836a888f 0x74c2838161144a) (w 0x112e0ec86b301f6 0x6dc54e84610b69 0x1126359844906ce 0x112a22dc07906b9)) (q (w 0x3ec22d81d30892 0x2a3c21f444b83b2 0x112c1ea446b8d66 0x74c35584470d8a) (w 0x14c432d80fb03b2 0x171c4a243d58836 0x24dc1ee89088837 0xf54293838487bb))) (q (q (w 0x16ba07dc0fb03b2 0x2f3c1af41d99026 0xf0432f80110842 0x7740e9865b03b2) (w 0x15a407e80fb1046 0x934356435f8ace 0x17c21c2c5f71522 0xe2c12586ad0c8a)) (q (w 0xe1421083c10b6e 0xe14019838e870b 0x208c1af84431846 0x196c2b3856903ba) (w 0x1362019c0fb03a6 0x271c28082b302c2 0xd6c26c42b38d66 0x14c467481f90dae)))) (q (q (q (w 0x1aac359865b1526 0x6fa159c2b303f3 0xda42f88cc103fe 0x93c2e9864502c2) (w 0xf042db85af0716 0x1aac29682b3027e 0x3ec0e980330d66 0x5841e082f08067)) (q (w 0x28144e38c950d66 0x3ec01985270abe 0x196c32f87128067 0x80c3d082f681f7) (w 0x5bc501413f8016 0x7fe1a8840e83a7 0x23bc4d78b671655 0x17cc11186508407))) (q (q (w 0x45c4188bb485e3 0x325427f85010832 0x7962ec81e4822f 0x7f61dd83cf03f9) (w 0xd4605a84d70945 0xe8a1adca3919a5 0xfb42d8435f879e 0x1cc61a81b9071f)) (q (w 0x58c251835f00e7 0xf562ec8c008747 0xfb6217842b0af5 0xf5409f8cf70f61) (w 0x1f644e6413f8f3a 0xbe42f683010f5e 0x31e409281ef0806 0x7f436b440f9462))))))) (q (q (q (q (q (q (w 0x159c01986ad027e 0x196c40b83630ad2 0x205c1b189a5081e 0x196c4c8899f0bf6) (w 0x196c01b89990cbe 0x205c1ea8032827f 0x1e8c5f488d30cb6 0x4fc32f8a010fae)) (q (w 0x26444778999133e 0x234a09fc65b006e 0x1e8c5f481fd87aa 0x14c44d28a770fae) (w 0x205c019813f0a12 0x26444778999133e 0x4fe331865b006e 0x1c409340fb81f6))) (q (q (w 0xfca207c05b082a 0x197c01b89a518c6 0x4fc32d8501020e 0xe8444740fb81f6) (w 0x7341fa43f388c2 0x196c07d8531027e 0x104426c40fb8cc6 0xfea09fc55f066e)) (q (w 0x11d41e8859501ea 0xcdc006813f084a 0x128c3318bbb09fe 0x48c01984d10a4e) (w 0x3d607d855f140a 0x4ec091c1610d65 0x134425180f50277 0x157c2938033140a)))) (q (q (q (w 0x68c68340f581f6 0x13fc31080f50f4a 0x3ec293855f0cbe 0xbd41a48ac481eb) (w 0x159c07a8c5f19c2 0x225a07dc65f0ad2 0x17c56e8a670466 0x2f421084190fd6)) (q (w 0x135c1a884a30746 0x586210835e827f 0x92c05f85d9108d 0xcde0b185f70946) (w 0x35c5de81bd071d 0x1ce24c8073013e 0x1fac02c89dd14cd 0xd3445a40c18182))) (q (q (w 0x23bc49089a51212 0x301c2fc8347006e 0x30405b809900be 0x106403984a30142) (w 0x196c09f833709fa 0x3ec32f85690ace 0xcc07a81dd02c2 0xd9c1bc40998cc6)) (q (w 0x18a42108c1a816f 0x30602d8059105a 0x26604c882301e9 0x26604c82b301e9) (w 0x3ee03b8c5f024d 0x7743f583e714b5 0xeec2b48567186a 0x30d209fc0330132))))) (q (q (q (q (w 0x271c522843f179a 0xeec07a81f90d66 0x26409f8033077a 0x1f544038930827f) (w 0x263c4c088af119a 0x10fc5e685b682c3 0x2fc2f841dd8716 0x170c46841a38346)) (q (w 0x8bc1148b768567 0x197c0ee81a30c52 0x196c2b385690012 0xcc04c83bd01ea) (w 0x29140ee413f827e 0x3d40fc86b3138e 0x26409f8033077a 0x1dc06080fa8133))) (q (q (w 0x196c0918a068183 0x197c29389c70182 0x3d404c855f140a 0x128c0ee86b28183) (w 0x1344060809b0242 0x10640198a05138e 0x2642af852709fe 0x99c0d9409981ea)) (q (w 0x17440dc837c8137 0x2dc61840c19486 0x2640608032816f 0xb6417080fe81eb) (w 0x196c07a8ad281f7 0x1fdc01f82e081eb 0x11041ee412181fe 0x48e01b8921134a)))) (q (q (q (w 0x11ec21e83330ead 0x31e41b182f9084a 0x26432f8033024a 0xd9c05b413f8022) (w 0x30bc03984a2816f 0x196c1fa80b70b16 0xcc1a88011001e 0x159c07a85690012)) (q (w 0x15a407a80090886 0xff2039c0990ace 0x127c04f865b019e 0x6ce07a807309f2) (w 0x35c0dcc1bd1485 0xcc24f809f0366 0x3d4004807309f2 0x198c04c85670ad2))) (q (q (w 0xfa45de82e080e7 0x35e3fb80ff05b2 0x125c06b80b70245 0x2e2c0b1865b183e) (w 0x197c09f809d020e 0xcc03982050236 0x159c2b480f50012 0x15a407a80090886)) (q (w 0x79a04ec0990ace 0x194205bc1b5007e 0x16d412883e50452 0x98c0198367037a) (w 0x2741fe80991526 0x159c2b4800900e6 0xcc04c85d101ea 0x1aca039c6630cb6)))))) (q (q (q (q (q (w 0x26403b803304aa 0x3ea06bc073013b 0xe0a07ac18309ae 0x128a07dc65b00e6) (w 0x22d2091c4d70276 0x269449b8a530406 0x1acc19c8037130e 0x3ec09181070cbe)) (q (w 0x1cc28080330cb6 0x4ee1f985068247 0x2642e8845b1529 0xcc07d80d700e6) (w 0x11dc1e883f8827f 0x6cc07487608367 0x1cc04c85d1027e 0x14bc29980fb01ae))) (q (q (w 0x35e01984d70246 0x2f2a09fc1b7153d 0x24dc45a871b18da 0x261c4778921134a) (w 0x77619c80370367 0x142406b865b0cbe 0x1cc35980fb0246 0x48e36286aa81af)) (q (w 0x35e03980d70132 0x174427f8d070f49 0x1cc01980d70132 0x1e42e884d283f3) (w 0xe4c07a420380f6 0xa3c1ed40f5863e 0x119c27d8a9f0642 0xa343b083e907e2)))) (q (q (q (w 0x2b1c0c180f506ce 0x196c04c85d10d66 0xcc1de83bb00e6 0x124c29980fb093a) (w 0x1aca07ac0d703f2 0x7e428480f503ba 0x3ec32d865f00e6 0x3ee0ff809881eb)) (q (w 0x2924326826b0c4d 0x60e36287a508ee 0x29245bc8ac70d5d 0x141c2998a9304d6) (w 0x1b1407d818309fe 0x35c1de80f51496 0xcc04c85d10cbe 0xb12039c66300e6))) (q (q (w 0x196c04c8073006e 0x191c12285f081af 0x20c4603832481eb 0xcc26b84a3017a) (w 0x46c0a540bd8132 0x197c06b83310182 0x2f40c280990066 0xff205ec56900e6)) (q (w 0x7ec11b81a70136 0x2f4418805f199a 0x1cc18d865b01ea 0x35c19885690066) (w 0x2b4c35480990cbe 0x1ecc1fe40bd8cb6 0x2b4c05e865b0183 0x312c56940bd8cb6))))) (q (q (q (q (w 0x1cc05e8a9309ee 0x234a05ec65b0132 0x1f5c3a18b551802 0x24dc0d185f91932) (w 0x23bc4908991134a 0x35c32d85d1006e 0x1cc01980bd0cbe 0x2f6331822d0132)) (q (w 0x193a06bc4430131 0x35c56940f584d6 0x27405ec65b017a 0x26408b8a06813b) (w 0x271c32d809d017a 0x337454e40d780e6 0xbc207dc65f04da 0x20c45038477083e))) (q (q (w 0x27406b8a930a66 0x196c01980990ba2 0x2d4090414b80e6 0xda443781b309ae) (w 0xdc359833902b6 0x197c07d814b00e2 0x2f432d80330ba2 0x2e646658509013a)) (q (w 0x26403985331062 0x1aca04ec0d71526 0x2ed405c809f02ca 0xc6c04e814b00e2) (w 0x2e6466580bd0066 0x26403985331062 0x3d2038c0d71526 0x2a4c41880710d8a)))) (q (q (q (w 0xcc2e880d70a66 0x30a2038c09900e6 0x264038855f0d86 0xcac1ad40338066) (w 0x1ce3cb895480e3 0xf8c2c08b090c85 0x1ccc3ba879b0f6e 0x29ec2fd83b10f4e)) (q (w 0x24dc4c8895d08e6 0x252c4cc899f130e 0x109c25f80371122 0x16e4019854500e2) (w 0x1c61b18bbf06c6 0x1c404ccb730b61 0x7840d283fc80e3 0x2d61148210813b))) (q (q (w 0x16dc1e0809d0469 0x3f403885e3036a 0x1a8204ec5670ad2 0x141409387ed0c4a) (w 0x7641e083a10022 0x27435485670ad2 0x302038c0710132 0x1c603880998dae)) (q (w 0x25745588b3114f5 0x267c4c3896d1322 0x256a04ec94b1332 0xdc04e40b98f8e) (w 0xcc2a280710a12 0x2762ec838680e3 0x73c53287191551 0x1bac39b874916b6)))))))) (q (q (q (q (q (q (q (w 0xabc12d87a70f52 0x22444068be9033a 0x28cc0fe88570bf6 0x25b449b899112ba) (w 0x26644cf898711de 0xcc25f8545006e 0x7f2038c07107ae 0x74c2c040bd9576)) (q (w 0x30623983c91512 0x1c41fe80f10f65 0x35e2eb8c0080e3 0x1632078ca63118a) (w 0x3c449e85d5061e 0x238449489570bf6 0x3d616481a481e3 0x256448980f10b1a))) (q (q (w 0x3c601980710006 0x246c45f847300d9 0x3043f7406d9232 0x209448085190a3a) (w 0x643388aa117ea 0x1bac3ba879b0f6e 0xec43d387330db6 0x1de425d85fb14f6)) (q (w 0x3ee33888f88183 0x1b448740c18182 0x2a2412d88d480db 0x1f643db8cdb1a3e) (w 0x2f4a07ec9d30e66 0x23a44c984730cd2 0x24e2090ca7b00e6 0x274c07e87d919b6)))) (q (q (q (w 0x1b63b1806d0242 0x230c65d8cf91299 0x237c4a289271222 0x1bd448a406d80da) (w 0x304471892b12ce 0x35c03686b50f66 0x1ad43d98af680db 0x274c3ec8a831246)) (q (w 0x17ec06b88730b4a 0x30648c88db1236 0x240c46c83d31179 0x231c181803481fb) (w 0xcec33888e312ce 0x35c187877b01fa 0x1b42ea80c1006b 0x12ac48a406d8a8a))) (q (q (w 0x12ac0c040c19232 0x17ec19d872a81fb 0x259c46388fd0606 0x30407e88e31256) (w 0x28fc2ea80d7061e 0x3014544406d80da 0xc32e806c81fb 0x1b6078803300e2)) (q (w 0xce4078c6b50d59 0xabc41e81e31336 0x48612d8303033a 0x48447580f51a25) (w 0xc48e80d7119e 0x49e4c689690066 0x23ac09080d7119d 0x24ca090c91d1266))))) (q (q (q (q (w 0x1b6038806d024e 0x1692093c0f516d9 0x1ecc4e986b50ec6 0x6745aa89070e8a) (w 0x23b406b88d10ce2 0x247c093898f12d6 0xc036896b126a 0x22fa036c0710066)) (q (w 0x52e48d80d70b7e 0xd20c1cb4b1261 0x263201ac14b0b72 0x1b432e80350242) (w 0xd601980710006 0x1b64b385bf118d 0x1f5c35a8c531341 0x2d5448387430f66))) (q (q (w 0x23b406b88d10ce2 0x263c48f896b126a 0xc01a896b024e 0x257201ac03300e2) (w 0x1543324071806e 0xdc490412186c6 0xd9c02a832c824f 0xd4611812107fa)) (q (w 0x11466a41218066 0xcc1b1812500aa 0x1aa432740458022 0x1f7c0d482510466) (w 0x26c05a86508297 0x79417183eb06ce 0x2740a580b703ce 0x26e52d8267036a)))) (q (q (q (w 0xff40de83670269 0xdf400880450136 0x159c09085d114b6 0x33c44cc4045806a) (w 0x252c4d284410762 0x252c46985c5130e 0x308c1ff8071006e 0xd402286610066)) (q (w 0x13c21e8c788137 0x9143da847b0ca2 0xd8c0928a3105f2 0x3241e384a6809f) (w 0x1e240de834713e2 0x269462987d707fa 0x13c25f803712da 0x26c2e88a5b06fa))) (q (q (w 0xd42a280450cc2 0x146c64440458066 0x114205878c809f 0xcc0384035806a) (w 0x1c61e584a6808b 0x9437b80930ece 0x264464683ad0336 0x20342dc85d911a6)) (q (w 0x26e4a58891109a 0x323204eca5b06f9 0x2d61d685bf004a 0x2441ea88d31322) (w 0x11b4098809b013a 0xfb42bd857d1296 0x1e243cd848d1562 0x1f5c3ed87a30f02)))))) (q (q (q (q (q (w 0x26942fe851b0d1a 0x26644cf8987096a 0x11401b884d1122 0x2f5c22184bf0a8a) (w 0x25b2022c033006a 0x2e42022c045006e 0xd601a80450d82 0x17644c887ef1295)) (q (w 0x5ac1aa40459802 0x16040b188b50192 0x11cc2108a6f094e 0xc0c50d87870f32) (w 0x1dcc271894b0782 0x1764477876f0eda 0x159c2a280bb008a 0x25744b68987097e))) (q (q (w 0xd9c62f89210066 0x6f42db83c70b62 0x2f6c05e4045806a 0x1b840e78807007a) (w 0x286c4e98a110eb6 0x2f845aa819d0e8a 0x19844778a330606 0x234c2f1825b07ae)) (q (w 0x2d442d88991008a 0x15141fe87b3037a 0x24dc4c38891101a 0x267c01a8c5f1242) (w 0xcc01b895d12da 0x16e46008bc8808b 0x26401b899f008a 0x6f41c285b0808b)))) (q (q (q (w 0x159c02283fd0372 0x2ad2022c0350ad2 0x2aac34680998c12 0x11b4364409b9242) (w 0x15f4049814f01ba 0x1e6c24684a70af6 0x1f5c3ed87810f12 0xa1c5de83c70136)) (q (w 0x267c4d2851b07fa 0x22444c3896d12ba 0x15142218037109a 0x2f5c25f8c5f0472) (w 0x1160198035008a 0x16dc2fb85d5110d 0x159c127824d087e 0xc343ad40938ad2))) (q (q (w 0x23ec616881b0137 0x244c35a895f060a 0x256c06b88c518be 0x1ab436089290f1a) (w 0xcc02280350126 0xabc41e8956816f 0x231405b80f511c2 0x244c4ad892912be)) (q (w 0x1ad4360878d18be 0xcc06b80930d5a 0x2c7205bc035008a 0x11404986ad0d6a) (w 0x26c02940bd806a 0x26e48088cb0676 0x24433880290d91 0x17541e3809d094e))))) (q (q (q (q (w 0x11a42368a7d02ea 0x15ec2be83a504ca 0x5c456c8d0d1562 0x1e043c4879b0dda) (w 0x284c3eb87db0fba 0x35c11c809b0a36 0x2bdc3bc8b6d060a 0x1e3435686c1016e)) (q (w 0xd462f80450126 0x97a048c0bd0a8a 0x23f44b588c7060a 0x2bdc048892b193a) (w 0x1b043c68c5f017a 0x35c04986ad0d6a 0x24601a80450066 0x1ab40de86770b61))) (q (q (w 0x26c4c2409d8126 0x14c463409b925e 0x12ac49588fd12d6 0x336c3ee86ed0136) (w 0x2fc2f8865d0bf2 0x28fc06086530baa 0x35c05b809d0122 0x1e3435686c10d6a)) (q (w 0xd462f80450126 0x2c55640358066 0xd417a83490012 0x21aa005c5670ad2) (w 0xd600885b70742 0x2c2022c00b03b5 0xaa426440918902 0x26e2dd841a8127)))) (q (q (q (w 0x11aa04ec3c70fdd 0x1aac1b383590cee 0x24aa058c0770d66 0xc05840b78ce2) (w 0x11601980450016 0x2c64aa89bd1301 0x252a05ecb891295 0x234a04dc09b0712)) (q (w 0x263a060c857178a 0x3d6060899f0566 0x902090c00b0705 0x54c2374125836e) (w 0x1ea43d186ef0e92 0x252c3988a7b0f3e 0x2034226812518c6 0xc0c4c38891109a))) (q (q (w 0x3a44334135926e 0xc0c4c38ba9026a 0x27454d40e9926e 0x1e9c06780310eea) (w 0xd44a58a7b1476 0x22d414a8867024a 0x1144074829b0562 0x2c27583d311a6)) (q (w 0xcc4ae8987008a 0x23ba01ac921126e 0x26644c880350cc2 0xff4090803712da) (w 0x1aec00589db0862 0x2c35540358016 0xda422489c4813b 0x95405e40e98d66))))))) (q (q (q (w 0x122c1fe81cd06d2 0x248450987d70f02 0x257428d86b30242 0xdc4c38937134a) (w 0x2c01984bf006a 0xc1c08982ee826b 0x437b871d03e2 0x48c18e40018db2)) (q (w 0xd60058035026a 0x1acc089c36909b1 0x52e0c681be826b 0x33a454882250b61) (w 0xff20a7c41f0bee 0x54e0058045026a 0x1dbc181810705d1 0x24dc3f788ef0da6))) (q (q (w 0x1aec4c886610d3e 0xce4490803312ba 0x18a420f85f703de 0x16dc1e383d11296) (w 0x17dc671899f044a 0x107c3de8ce9029e 0x261c35986ab02a6 0x2c01a8121006e)) (w 0x6b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,234972470026251241507785255614542907455784168672247812),(1,136903896236219),(2,1121528812863496361),(3,9187564039926101582008),(4,113261375897747),(5,140202766754011),(6,986396083621314718),(9,5172631013801497707597131838570655),(10,3726625148993387438105),(15,11363649243757330849812),(16,4612100382032457539620),(17,106115422937257),(18,2048711556803578913924463196241926),(23,13423149193),(24,106663500767378),(25,17114554581),(26,140204377374939),(27,121),(29,29319255323512129057988617),(30,145140366901257),(32,11275534473),(33,75264524615074074403963049),(34,140202766721199),(38,2271899778577775211282198008299524),(39,114855037250882571191722069),(40,1711436585125765173),(41,96718677764131257345040425),(42,140204713058494),(43,11363577188362450542617),(47,13691617436),(52,2555776748051376639547262783062022),(53,4612172439626495467540),(54,92366560895062),(55,1148520721666203814),(56,6937391249767489132686006022586390),(57,107603253436822849469349984),(58,113812473921682),(62,131954281685163),(63,140754602696891),(68,37782916828106973918961705),(69,1711436583582212125),(70,129758144192675),(71,77380144830929270830645416),(72,594281344819616400200514977928),(73,819747499278868537),(75,4828646273487268707177574572442548048733716484),(76,563015931703173172),(77,136352864542825),(78,140754602950875),(81,11363487116369768685587),(83,932356736383549611),(88,1008922878186094661),(90,32519805381012908415419984993208384177039665659910),(91,12885426231),(92,8855446078258770772049),(93,104465887043753),(94,1117002666804420677),(95,15570690219),(96,136350717059177),(97,869298094726373530),(98,954862087519248530),(99,954862087519273109),(101,10256632915856673923090),(102,873787398823288983),(106,140204444491995),(107,16711540905),(108,140204444229819),(111,113945723119687133609558057),(112,1148524020133863590),(114,11363757335096324431908),(116,42373848434384117079741107441803649193),(117,1878069771338784859),(118,855784545655660693),(119,594281343638898662748470952072),(120,140204713124030),(121,309519165923807309774526521385),(122,136355549347945),(123,14966972582),(124,309514329630070912962005499929),(125,109963377303624),(126,107900798851212253072007216),(128,15570706607),(133,119860459299015),(137,1148531167496429742),(139,8892389111500992372895),(145,140203907596481),(146,113812943855785),(147,16644522042),(149,113262651236535),(153,15121510078609214046209153087049875460),(154,1148539964596084910),(155,1393950400817067627923708945881330515504578564),(157,1053964373293850778),(159,1044948926493810857),(160,1121528812192252062),(162,9298023808193998979221),(165,819750801170038951),(167,9482711950604220620986),(168,193137990638882247014325854214),(172,127556637876393),(176,792354168956826382205434232892),(177,990912328102264981),(182,140204712927439),(184,12544348973408069525572),(187,10625612834976808796184),(188,1947304454500553425822304321011718),(189,72846082657525255842046111),(191,864779649745649816),(192,123157516910679),(193,1080969474960334912),(196,1144046260170244201),(197,102266259726501),(199,72543371497183896128389232),(204,35444715357133872064206818748589053145730460549124),(208,230482097533652512476831975637010251160857320529903620),(210,140200082071727),(213,8633932013240480686234),(215,311994441502471184922318077958),(223,819750800968704162),(225,2535581006341135157495995430248489),(229,732891939054790169103742320648),(230,77078319276470423518953655),(232,869297544702107805),(237,140204377358511),(239,101716705083529),(251,2039860),(257,16174932169),(261,860289794953273506),(263,15033876576),(265,39216972425023949205077171292744253602),(267,1080969475564880040),(269,14020939695025891532845),(271,11806208971939237896224),(274,102266125508775),(280,75264192573685146215563457),(286,11806208974138999431207),(289,17181958239),(298,132504641593502),(299,96718677547956825762406441),(302,11215908654132681343016),(304,311299575980064445014509315929850713220237959570178052),(311,7084405511049885106344),(312,1080961229026328744),(313,1080969475564880044),(314,131957099847791),(331,4612100385330925314068),(337,111225344855152482161532969),(341,864791195288543289),(342,4612194980717128228937),(348,17047715964),(351,756688308402659385),(357,17113776215),(358,918840439406518426),(377,594266231623165875646714355732),(381,8633932013241286017178),(391,15570755759),(393,140204444213335),(395,20463253258517268583593743324072510823245757980734),(399,932350688801276086),(403,115154353768900026979328041),(404,42373645536001401044954545242768588936),(407,1148531167496429731),(408,1135012671898730676),(410,129206173778087),(423,8855491114250145751124),(425,113262516986039),(430,77077655121616279996842143),(431,111064164892867),(438,1144046262451822692),(439,11584848046354197815322),(441,7464206541237527701206335371026465),(448,72542928631195542101860405),(453,113262516822174),(456,96718677547956825762471968),(459,1121523865665151129),(462,136355549610089),(463,119860593516741),(468,254426609642326730393683722865885989214686525366779908),(474,1459212463790161989),(475,14315123802947623362626),(479,112163609419970),(480,113263121064130),(481,14056905430107817418793),(482,623989487468050383928588173436),(486,1468220762757849154),(489,34156102462244348481675305),(492,1148521271623344155),(502,12986944728738331992133),(503,136904835399817),(507,309519166034519324153791078441),(510,2031798),(511,2031716),(517,136905372721343),(519,66196252703304158041825426),(534,4612172441275964235802),(536,16644964464),(537,1148518521434792083),(538,126941195970631135958483012),(540,1144024264971329621),(541,1032518163724583890795063738460),(543,127557174812830),(544,1135043461243666541),(546,1135030266232471725),(552,1116993324109987880),(555,16711606441),(556,140204444573921),(578,100063880609846),(599,136353670168665),(604,136354475868249),(605,12214632535),(607,136354475966553),(609,1153061706165313694),(614,14020088496006164389941),(615,1491044),(617,127556839129246),(620,13825851550),(648,140201625706686),(649,12544195846072802320452),(656,275402448033332739016036784511001556278659608018952220),(661,31435797966662797806305316),(662,8670969634170376544442),(666,113813078073507),(668,123709890928812),(669,122608164495519),(670,9408686257138436456600),(671,3449161),(679,4612122914324849532953),(699,4612194980716792586308),(711,123159530635353),(715,9187491980684071280793),(729,9187415411242793730216),(742,140202833535135),(750,1121528813467279513),(752,1153058407294771353),(768,13134563722822712729677),(776,13134644787616005333065),(777,4612167960768899620909),(778,127556839202962),(783,2048733840631423137338152290746374),(784,138554573168874),(785,129205368479914),(792,136902687965342),(797,1144037464882528345),(799,111225787599531549674766384),(811,981901275388715101),(821,123153825955935),(832,16174735529),(839,114857251076368393546211388),(843,14020088505352482988085),(844,13490380969),(845,4056932568687735245241479412228150),(846,15571083471),(876,14351864145614343290884),(877,32644834507274265884655636),(878,14499438098204019703812),(879,1541621601013594069809542570573828),(881,75264487572959441022066772),(882,37783101322573159686963280),(883,11806208973589176557600),(884,1144046261780742239),(885,3514709),(886,3547457),(887,3383611),(891,14315015698961427202052),(892,14499483139698522718212),(894,14794640053176776130566),(895,122607896027295),(896,14351918195407746891782),(897,99139296414993015154343943),(898,12064521930267762491398),(899,3121467),(900,3383643),(901,1144050659827318879),(902,3416379),(903,17047683198),(911,3416411),(916,4868332966094153579178642782421054),(921,3416421),(923,3547433),(926,14020088508102268952667),(927,13134563722822712467501),(928,12544182333623511719961),(929,3449141),(931,9372026982012914884704),(933,169336870731781),(934,136901949841577),(936,14020507397294648033377),(938,131954952347757),(939,1135019818925662388),(940,927843789497942074),(945,138554573144173),(946,15772237933),(952,4612100382582213353492),(953,3481929),(954,3514697),(955,3187019),(956,105565330792512),(959,1878051628054650948),(960,3449173),(962,77380439803184168842821785),(963,3383639),(964,3449175),(965,140204712665271),(966,140204444623038),(973,3514721),(977,3449189),(981,562164749229097569010686127702842412154884),(982,3416427),(983,3481963),(985,140754602614959),(986,112162871140533),(989,3481969),(990,129758144454863),(993,140203504656559),(994,65289410679062857581273236),(996,12214853732),(998,9298167941526634266821),(999,139650191573079),(1007,12080996517),(1008,76171182081805395611517137),(1009,1008926177526521949),(1011,15532667476201741656105),(1012,113261375897751),(1013,13020446866),(1015,99136086627477145067790406),(1016,1116998272918429749),(1017,93091900048575592447320089),(1021,1891580569146892341),(1022,13134568226422339772457),(1025,129205301231772),(1026,579387977797812130688010534940),(1029,14020390286112150290524),(1032,15772237997),(1034,114855037223830736052527196),(1039,11363649248705603084329),(1043,93091900251240875556249641),(1044,17249018054),(1048,132507057873052),(1050,138550679928919),(1052,16107618416),(1054,37783101282013821784203305),(1057,136354475475033),(1058,138554573168797),(1061,129758144110765),(1065,131957099831405),(1071,37782916742515490650759193),(1073,1080966173539803194),(1075,1117005968963780728),(1077,8191340768108593004690),(1083,37783101282031965806698569),(1085,864790092891062333),(1087,123159932862559),(1089,12986944727088997507152),(1093,1153061707239137467),(1095,8634076146023695663258),(1101,58033051441885882312204330),(1237,140204712927451),(1238,7822230227551531991077),(1239,94909827262544455701856282),(1240,15571083455),(1241,3121509),(1242,4612194982366664163396),(1243,14462598659850004201478),(1244,1582191371073917402547305542893572),(1247,1711436585125814325),(1248,14020088508101866037301),(1249,869299194237984922),(1252,132506923384988),(1257,3481957),(1260,12544240882069075992596),(1261,140204713058526),(1263,140204444623070),(1264,4612194985665601437738),(1267,13355951676603929239594),(1268,129206173786275),(1269,2711877),(1270,13134550210373489336356),(1271,11363757331797856657444),(1273,169328549208069),(1274,1711436584387829820),(1276,3416405),(1277,2081016),(1278,37782916774056083151298585),(1279,76776087785529172307804286),(1281,18776927656597554358921924727409786884),(1284,869299193969549462),(1285,1148524020402397338),(1286,3416445),(1287,837768498012176421),(1288,3481897),(1289,1711436584052072507),(1290,1121500773102297238),(1291,1139515171880214682),(1292,9372026982009962094644),(1293,3416373),(1296,1474612),(1297,1148521271623344282),(1298,15570755753),(1299,869297544769233046),(1300,3121493),(1301,3121461),(1302,1148524020133961878),(1303,169882935853116),(1305,29319919505400516070252573),(1306,12765583798754507153434),(1307,11585118262331840045082),(1309,101167352062102),(1311,123159531028569),(1312,1622055),(1313,16174882982),(1315,1153061707239137463),(1318,131954818482281),(1320,1144024264971460649),(1321,9150449850652828827709),(1323,1121515617716535382),(1324,107212988154007),(1326,8560118013149794607240),(1328,11363649259700249501721),(1332,1607835650412421188),(1333,267426484283631322373177286724),(1334,1153061707239055519),(1336,1711436584052072501),(1337,140200686051497),(1338,999919527357005975),(1341,13134590746069744394313),(1342,9187415407944057520296),(1343,13134568226422340034633),(1344,240188780772717486579781115929),(1347,7971749568271295158981466295238660),(1348,111225344855152483302449200),(1350,111225344864161882050404425),(1351,9408839390521487474870),(1357,13289054371),(1360,12544240884268300673097),(1361,106389051217824416216391709),(1362,111225344864161882050142249),(1363,106389051217826615440973849),(1365,1711436584052023349),(1368,106389641527148872808980553),(1369,106389641527148872808964169),(1371,106389051217826615239647257),(1372,8322482276),(1373,13134568226422339837993),(1374,3121505),(1375,37782510954696409776357408),(1376,309514329740872988888255602720),(1377,869297544769233062),(1380,145655974592827369775372087065332959723524),(1382,1711436585461702748),(1386,14020606465495427686492),(1387,864790092890742843),(1389,4612194980716792586276),(1391,140204713124062),(1392,257522057127387094765193830441),(1393,4612172457770585071684),(1394,37783101282031965873807433),(1395,257522056942901639629588832297),(1396,12544240887017348177993),(1397,140754602647727),(1398,114856808354493030586097756),(1399,106115154305177),(1400,12544200349672429494301),(1401,104465886896278),(1404,2080950),(1405,111225344864161881848815657),(1406,104465954169001),(1407,3121521),(1408,8855491097757337100342),(1409,9445854480807251943593),(1410,37783101322570960462118960),(1413,1711436585126076507),(1414,9187383865151929393302),(1415,855787295844130979),(1416,60755311598650549368701076),(1418,116560313409685),(1419,14227767351),(1421,1711436584387518493),(1422,16912924796),(1425,9445602264933326889115),(1426,9445818460807802511536),(1430,4612167960768899743804),(1433,1144042956669296749),(1434,8634085152667758051421),(1437,16174883014),(1438,1058468521871622306),(1439,1603340847951945733),(1441,9371954915616207380573),(1442,1053942376752324662),(1443,140202632208559),(1446,8560293671679284551816),(1447,9150593986731625611357),(1449,139653010899039),(1450,11363649248705535975465),(1451,1008926177526276180),(1452,981883681323606068),(1454,1040484),(1455,2080868),(1457,17047388244),(1458,12080635956),(1461,104465954168855),(1463,140754602696863),(1466,1715930838636208196),(1469,9297969753449839763493),(1470,140202632241335),(1471,6198790602642570936341),(1472,12544222869869589602329),(1473,106389641527148872808865817),(1474,13134536690777708634148),(1475,29319845709401078253256729),(1478,107598382910851808959569961),(1479,812120101089506725772176728089),(1480,140754602696879),(1482,11363577187812761837597),(1483,8633886943155789275188),(1485,1445688469493293076),(1486,864793391560163391),(1491,12544222869869724082196),(1494,12544200349672429494291),(1495,11363577187812560371741),(1496,309514329740872988887852949536),(1497,15704514666),(1500,11585118260682169860122),(1501,98966449619093),(1504,14832672962),(1507,12765583799854018551837),(1512,96718751551107552183230505),(1514,11363577188362316226585),(1516,7969822186296669437973),(1519,194072191795292),(1520,1116998264529788969),(1522,1896074823731028004),(1523,13624737991),(1524,13134590746069744132137),(1525,96718234826099057001693231),(1526,1715923141249425482),(1527,111225787599531549473415248),(1528,16710926420),(1529,68010047216058077268836488),(1531,1134975281523138629),(1532,75263934175139728844816520),(1533,140202833617055),(1534,140754602909903),(1535,309512516130751096919064748057),(1536,15570690217),(1537,14020088508101865988149),(1540,15532644956004581548073),(1541,104466155413658),(1542,12544200349122673680409),(1543,77380440019376194557911200),(1544,72846340934460285912662152),(1545,1585320401323098129),(1546,12544177830023884349465),(1547,12544222869319833788441),(1550,12544348970109601751060),(1552,7084410014100092207259),(1554,1900583),(1555,16783227622449898147299546207893897220),(1561,309515538334565629152750641193),(1563,13355951676603929239626),(1564,65288783480752204265234568),(1565,1008922873152905302),(1567,1148557009375469775),(1568,140754602696887),(1569,129758144192687),(1570,106389641527147773230243913),(1571,109963377631304),(1572,864793395117137981),(1574,140204444229822),(1575,1711436585125978189),(1578,13134536690777708732457),(1579,1121528811856863385),(1580,37783101282031964866912297),(1581,1878069771674411100),(1582,623979815249778180857082904730),(1584,1445724206037213237),(1586,106663500800151),(1587,14020088499304699224117),(1588,1711436583985127484),(1589,140203907358903),(1590,3121473),(1591,176480005750844),(1592,37782916652445147639250992),(1593,309519166034519324153791029289),(1594,1080969476504428716),(1595,927842140230459543),(1597,140204444229815),(1598,14020088508102268952661),(1599,14056711752231344865312),(1600,1711436585126027349),(1601,140754602647735),(1602,37783101309053563638030404),(1603,1148554810351902903),(1605,11363757335096391540756),(1606,13134644789265474297892),(1608,96716463925156082222358553),(1609,9298240000219713241181),(1611,13577312604388730855503),(1612,1711436585125814331),(1613,93090424327065744601022489),(1616,954873082366689369),(1617,93091900179183281316896793),(1619,104465954169007),(1620,1053947874310463552),(1622,14020088508102268690485),(1623,9372081028500267327595),(1625,257522056942897136029961584676),(1627,11584848044704527540250),(1633,11585118262331840045098),(1634,873798943896707223),(1635,107599010113662765448470569),(1636,105563922063512),(1637,129207314702509),(1643,8080606256072827879579),(1645,14020390286112150356027),(1647,631425591512845708366682972280),(1649,1067475172176011466),(1650,7969853728537095381128),(1651,9298240006267497734348),(1653,1148541614937350327),(1654,841866934382196247516467134518),(1657,9371846778645937561669),(1658,1080978823360110792),(1661,100066833129512),(1662,819738698890780713),(1663,123157517164640),(1664,911181903994965917928767979572),(1665,70729244807920410675757142),(1667,15570952395),(1668,37782326455726625052336153),(1669,106389051217826615440973855),(1671,1441187618913452049),(1672,762647838073574119013219794997),(1674,75263934175138629668774024),(1677,9298240007367345021140),(1681,30226023524740091458338844),(1683,8670983146620136677548),(1685,17047142526),(1687,130304208838818),(1691,76774611865835098239860862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2090c6711155 0x2c35941538cb2 0xebc0b98520830b 0x26d43dd879b04c2) (w 0x16f43ec87db141a 0x255c49e8aed0c5a 0x257c4ac892912b6 0x21d4419895512a2)) (q (w 0x66e51f87630fea 0x246c4918ae51221 0xc5c1e241a3923e 0x1d8c16a82d3031e) (w 0x10b41e2418f947e 0x28ec017832903ee 0xd401980030016 0x23a20d3c10702a6))) (q (q (w 0x22bc1e289671a12 0x69c16a82d3031e 0x4ec2308a750cba 0x1b041b583390782) (w 0x1f340068763030a 0x28fc0d180450016 0xd400181530d7a 0x103c212413b8066)) (q (w 0x85c109418f8012 0xc2eb80e8834f 0xcc40d340e98066 0x46c02f80e90cba) (w 0x13fc0c780750822 0x188401980030a02 0x223c0c7886a81d3 0xc5c0b040098012)))) (q (q (q (w 0x10ec1e2875b15ae 0x33c2da87290bae 0x51c32e809f051e 0x1d420884fb0a86) (w 0x2a6c074800908ce 0xdac19c81a30276 0x1d8c00181850d82 0x3435e87e1147e)) (q (w 0x1140a9800b0f9a 0x1b92004c033006a 0x2e449e819b0b7a 0x244af895b12ae) (w 0x1d8c36080330006 0x260a980350d7a 0x13fc0748535065d 0x1f3400680090a12))) (q (q (w 0xdac35e81530016 0xc02281850d82 0x1143188033006a 0xd72004c09d006a) (w 0x1acc1b480790026 0x2601a80090016 0x2a3a006c3a10781 0xcc0018bfd0d82)) (q (w 0x14c63686928027 0xf044144075860a 0xc359852d0026 0xd400580090d56) (w 0x338c67340138066 0x27609a841f0f7a 0x111468d82250be1 0x4c2ea85b10a02))))) (q (q (q (q (w 0x54c4ef809d1842 0x2435986ab0d82 0xd400180450016 0x15a453640098066) (w 0x242af81da8017 0xc0c5ca81a08027 0x1163078c4e806b 0x27e4c88a7b1295)) (q (w 0x1b0c2af8cdf07f9 0x2e601b80090d72 0x219c05c800b07f9 0x168a005c0370026) (w 0x4e2fe8601016a 0x5e204fc125013d 0xbac0f9814d025a 0xddc1bd82bb05da))) (q (q (w 0x1bb404f88d304b6 0x1f443ee87a30dde 0x24841828c990fae 0x1acc19c83fd06c2) (w 0x2244426855f0ae2 0x24dc005844d12ba 0x267c2fe80330d8e 0x2435c89a50d86)) (q (w 0x2c5fe80371332 0x141c6658cd68067 0x242af89e91a4e 0x212c327409f883e) (w 0x1b0c04e40b58c36 0x1b1c359807906d6 0x26ac2af807b0d56 0xcc005809f0012)))) (q (q (q (w 0x2c06a80088017 0x2e05e895c8013 0xce4b08cf31329 0xc5412d8c6106ed) (w 0x27e32c89a8813b 0x14aa05cca2515f1 0x10e436d40cf833a 0x3564ca89610066)) (q (w 0x3a62b580090ad9 0x142c4af411b82ce 0x4b63f1897d1312 0x6742df860917c9) (w 0x4ee3a18d10826b 0x235c0ce8a5113d9 0xdc43d1813b0bba 0x4ee1eb8961132a))) (q (q (w 0x4ee09d8315013d 0x235c05cc5d70171 0x26544d18609171a 0xe5a0a3c3d70066) (w 0x262c09d893b0b9e 0x258426288b9097a 0x6240a389a882a7 0xf5c3d181530cb2)) (q (w 0x168c304809e828f 0x26543d189a30312 0x34da0a9c3d70066 0x24ec02185cf072e) (w 0x54c1eb82770276 0x122c28d809e8277 0xcc0a3813b1316 0x1c3c3c0896107ae)))))) (q (q (q (q (q (w 0xc0c5cd86e68277 0x302c0a282f8828f 0x54e0808654828b 0x22ac4b28aa71255) (w 0x5e65fb894c82c3 0x25da0c2cc1d091e 0x6264ba897d0bfe 0x242a0c7cb331351)) (q (w 0x19c44b1419b968a 0x19c44b241a191fe 0x69e33689648347 0x258a0d4c4630235) (w 0x6ce4b2896f0a1e 0x2e320dac6711141 0x240a0dcc68d1366 0x2447f41d394f6))) (q (q (w 0x7662a88547121a 0x23fc4968c6b12f1 0x136c58141db8012 0x50c0bf41dd8d9e) (w 0x26a20bfc5930b36 0x15020f0c9610a36 0x176c60841498292 0x142c5c341e389b6)) (q (w 0x79e117827283cb 0x7e60ba84cb0b05 0x24120fdc6091615 0x6d445541d383a6) (w 0x7f61d888a6836b 0x1d020ffc31f0d59 0x1a22102c4c50762 0x84e16b82118d9e)))) (q (q (q (w 0x85e26c85630d55 0x17da114c7090fa1 0x4fc26c422d844a 0x24b209fc36706d2) (w 0x9c2117c93b0012 0x16e418742238446 0x234409289488467 0x10ca11ac5c30b82)) (q (w 0x8d446884d9036e 0x8d64cf898f0b86 0x6dc092843309b1 0x26e11a809b0182) (w 0x151c0ba850f1581 0x22cc4c289a1096e 0x4964bc896b11da 0x235211ac1fb1015))) (q (q (w 0x207a11cc9930b7e 0x3404457889d062a 0x15f431a863902ea 0x1d0c3dd879b0af6) (w 0x8d43eb87d90fb6 0x16fc46442358a8e 0x16fc465424192ea 0x16fc44e424f9302)) (q (w 0x12dc11a4251915e 0x93c03682510a1e 0x1ad409282390482 0x1ab40c180090d7e) (w 0xa4c50a82cf05aa 0x134c04d836901a6 0x28941198a4d0c2a 0x544b3406d8b72))))) (q (q (q (q (w 0x22ac463893f12a2 0x194421b89c88137 0x26a202dc05b0c32 0x152c4ba41838d1a) (w 0x16ba119c9951302 0x16da11ac43d0216 0x19b44554239845a 0x143c5f68b0a8483)) (q (w 0x32045148c1c849f 0x7e623981f884bf 0x9861b2836309b1 0x2ba44c742638d5a) (w 0x17ec06a42659292 0x3564d18995133a 0x326a133c65b12c1 0x10f4211426b862a))) (q (q (w 0x1be2136c5f10bee 0x1a32138c6dd0756 0x2af4622428d97da 0x11940b384d8852b) (w 0x158c2b284d88553 0x37e06f86748567 0x23ca162c16901d1 0x238c5ac85510012)) (q (w 0xb5e2b184d88593 0x24420fec1fd1151 0x2fec16b42d993da 0x17fc46642d7948e) (w 0x7dc47742e1919e 0xc6069803085c7 0x22944608015124d 0x1ab40b486aa81a7)))) (q (q (q (w 0xbae16a8af885d3 0x30fc02a87b30225 0x7960ce81e485db 0x238a177c66d1255) (w 0x5447c409b8136 0x236445e88fb1142 0xbd6177893a85e3 0x2a6a102c2051139)) (q (w 0x3a40ff8b3d08ca 0x7fe35686ab02d2 0x24ba181c4071591 0x13e49c8929009e) (w 0x246a183c22909e1 0x228c48888bf002a 0x18240dc40159226 0x270409a87d68373))) (q (q (w 0x172c1d881b8861b 0xc5e25e8ae48373 0x96c2fd80fd17d1 0xbc448140fd8b96) (w 0x2405c42f18cde 0x1402184e48637 0x24040ec88fc800b 0x17d4085809083b3)) (q (w 0x91c13981e700ba 0x1f60f681e900fa 0x29aa048c6591341 0x79e28583b10b8a) (w 0xc545388a2b103d 0x10fa123c50f03db 0x19b44b5427382d2 0x9e218fc9a3063b))))))) (q (q (q (q (q (q (w 0x19744764321945e 0x234422b8838864b 0x29c43eb874316aa 0x2614287891f064a) (w 0x268436089350d7e 0x263c00489790d6a 0x1f5c3c082648653 0x1fa428885ae8657)) (q (w 0xd840de829301a2 0x1d541e140d180de 0x46c476846314e2 0x263c35988d10cba) (w 0x3440db82930b72 0x20e416a806f06c2 0x26844c2850f0652 0x1b0435a86bf126a))) (q (q (w 0x29c2068c00912f2 0x1a2447685d50656 0x244bc850f0cba 0x34432d895b05aa) (w 0x1e043fd88ec8653 0xca427082650cba 0x25e4287865b12b6 0x175434442658012)) (q (w 0x20e2195c4e10653 0x20e2132c98504ca 0x34413289351882 0xbc16b8c3884cb) (w 0x17542eb8b9117f6 0x137c16e839702fa 0x23442dc8cc685af 0x20e416a84570d12)))) (q (q (q (w 0x24d44df87d70f46 0x1d8c476898f05ae 0x137c22c865d132e 0x24434580d104ca) (w 0x244bc4091863e 0x8e6408823881a3 0x15c42a380d10dd1 0x99660084d281a3)) (q (w 0x235c47982b510bd 0xb5e49289611172 0x85a0f0c1e11315 0x24ba10bc7b306d2) (w 0x24d2196c8cb18e6 0x2a944934125824a 0x2bfc544432f951a 0xcde36086aa8667))) (q (q (w 0x49219dc0911165 0x151c4b741258122 0x2d1a1a3c97d1312 0xd2603d807701d2) (w 0x4a21a6c50b1a15 0x44094400f801e 0x4600880c48253 0x1faa059c0b30fd5)) (q (w 0x4643f540c5823e 0x47e13b81f68233 0x9aa0d5c0c50355 0xa740a3426b8562) (w 0x276157809c828f 0xd4602887071985 0x16942d1819704e1 0x248c32c812684e3))))) (q (q (q (q (w 0x1ecc15986ae86ab 0x2a413e435b842e 0xd761d88c1484fb 0x22fc1238c4d121d) (w 0x241898457122e 0x246c0fb866d124a 0xdc4908919122a 0x1a321aac8f506aa)) (q (w 0xec4659436b90c6 0x315c2ee8911141e 0xdde1cb85b91236 0x247c43b832b1221) (w 0xdde48d86cf06ee 0x247c1868457117d 0x1964491891b03ee 0x16e42ed82d886f3))) (q (q (w 0x1b2c2ee8689141e 0x29c43eb87a306f2 0xb5426f8377121e 0x7dc32e835511ea) (w 0x248c32d89131236 0x1400a42d98cb2 0xdac48782cf000e 0x30343c087d714e2)) (q (w 0xd5447a82d91146 0x196449181f70cba 0x1d62002c65b1226 0xf442c9815302ba) (w 0x78c26d847d181e 0x7dc32d8041002a 0x1a22003c5cf0d96 0x173c00382d509be)))) (q (q (q (w 0x115c28483550d96 0x33d40b1400791ea 0x157401781050b3a 0x137c2cb832b02fa) (w 0x136c19441058d9e 0xb3c3678105002a 0x115c0038379121e 0x142848515122e)) (q (w 0x248c0fb835511ea 0x1632d89130cb2 0x2a22003c1bb0061 0x183412c877f0f6e) (w 0x5625e85bd0762 0xa8a018c4ad14d1 0xf0c34641058b96 0x2454338800482c7))) (q (q (w 0x78e23182c4800b 0x7fa108c2cf0421 0x134a12cc6ad06ae 0xb1623e86d102a6) (w 0xb662d880b50449 0x4a2093c005024d 0x3a094cc6502be 0x270c094c12902be)) (q (w 0x744161834b144e 0x1fe362807e83a3 0xb0e2e884770c99 0x48a194c0370881) (w 0x48e362864d08be 0xd5645885ff115d 0xdae478865d0881 0x235445b82b50582)))))) (q (q (q (q (q (w 0xde65cb88e886ef 0xad416081f70881 0xb061bb835505c2 0xabc220865d06f1) (w 0x17fc4998355857a 0xd54498437785c2 0xdaa1aac2e106ee 0x235449c82bd055e)) (q (w 0x197419442bd86aa 0x19b400489a886ab 0x123c0508bf9025a 0xa6c4b784ad0916) (w 0x27b43d386eb12be 0x196c2e2895f02f2 0x110462b802f129a 0xd544788b7b056e))) (q (q (w 0xb043b1899311aa 0x17fc4ab4179857a 0x117426c435592b2 0x2bbc326830f0b5e) (w 0x66c22086cd0b9e 0x17e41bc829f056e 0xb8415e82c10ec6 0x259a0bcc65d02f2)) (q (w 0xca215ec9690bfe 0x17fc4c1417982f2 0xdae336818e8583 0xdde30385ff1a45) (w 0x193a160c2c11301 0x63a134c4d904d2 0x117c0a0437d8cde 0x277c356864d06d2)))) (q (q (q (w 0x5062e786bd0f66 0x66a1c1c4c117fd 0x1a2c15e867108ae 0x63c33682bc870b) (w 0x8ca0c7c68b0012 0x1024277854513be 0x181432d8355006a 0x1c244c68841110a)) (q (w 0x8840ce81930e86 0xc843eb87d10036 0x63c0c4850f13ea 0xb84185857110a6) (w 0xd6345838502f2 0x17e40918b6f04d1 0xaf41b588530d9a 0x173c01a8ca90d16))) (q (q (w 0x1a2c194403590a6 0x5662e981588247 0x1974002803506f1 0x17e40a08122806b) (w 0x1a2c15e836b10a6 0x5e615986aa8247 0x63e361818995d6 0x1af4327810102f1)) (q (w 0xdc22085cf0bf2 0x98a080c8530d16 0xd435e86ab08be 0x1af432681010582) (w 0xdc22085cf0bf2 0x66c1be88530d16 0x10a01ac68b0246 0x31fc348410183ba))))) (q (q (q (q (w 0x249c04488de8247 0x231a044c9451186 0x14433687d70fce 0xae45ae8b650c12) (w 0x64e18e80050d46 0x238a0c4c6bf0311 0x1afc356419b8cba 0x8ce18988fc8443)) (q (w 0x1afc26782170441 0x25ac0798968842f 0xa7c0fb426992de 0x1aac2058268857b) (w 0x19c415e81f70cb2 0x116410b86bf0442 0x231a0c4c189000a 0x1aac4d885d70ce2))) (q (q (w 0x6260c486bf0d5a 0x1aac15987b30465 0x130a10bc6bf0d5a 0x85a110c16d05d2) (w 0x182464c41898312 0xc2c17b8004842f 0xc3446b42338602 0xaf628a89b484d3)) (q (w 0x243447981c31345 0x268a0e1c9a9132a 0x26a449d899504d2 0xcec60b88ec84d3) (w 0x196c00142c192f2 0xca628d8b8685c3 0x8be2a38551045d 0x190c10e823f0dbd)))) (q (q (q (w 0x2eec0a243558c7a 0xdae004831e828b 0x17c21bcc5d914b9 0x27ac20642d985b2) (w 0x15e185805686fb 0xcc002865d0385 0xc6c46b86590006 0x17542dc865b0012)) (q (w 0xe1632e8a188387 0xe1e2ea865b13fd 0x34dc5f980a101a9 0x19740fb867d04d2) (w 0x175401783870cb6 0x1c1206ac5b90bae 0x3444b543878a9a 0x1f6c3cd857d01a3))) (q (q (w 0x5d42658b0b0a1e 0x25244bc8935130a 0x2b321c4c33b1342 0xe3e04483338666) (w 0x264c4a680fd11e1 0xe3e12d838f0727 0x24e44938c5911b9 0x24e21c7c38f1262)) (q (w 0x23921d1c92d0a1e 0x224287897501fa 0x2261c783a30726 0xe3e156865b1189) (w 0x22446a88c3119a 0x24bc18688e68113 0x2244c488cb1302 0x17542dc8389023e)))))))) (q (q (q (q (q (q (q (w 0xc9a044c7630bae 0x24cc4c181fb08e6 0x26344a388cf12ee 0x16e404489971336) (w 0x2263b185d70baa 0x24cc193c30d03ed 0xdb44cb899b119e 0x9a40fb43898312)) (q (w 0x175c1c4862b0727 0x62418f80890312 0x2fa41c240898112 0xb745fc43859346) (w 0x124426280a11172 0x258401985150916 0xe143d386eb0cb6 0xe164bf894f06da))) (q (q (w 0x2b6c0ce86631431 0x253c1c28b4313fe 0x175c01789a311ae 0xe161b680890baa) (w 0x256a192ccc70649 0x1a3428a83898cb6 0x25e419289d30fb2 0xdb41c2862b11a2)) (q (w 0xc963b185d70b72 0x25e44c281e70711 0xf321b6c189131e 0x2e0c6098399070e) (w 0xf845c78703188a 0x1f5c3ed853f0f36 0xe4239850f159a 0x7dc15a80f2870b)))) (q (q (q (w 0xe141c3c98101e7 0x36400281890b72 0x6242658386870b 0xe1606c8005070a) (w 0x25d21c3c67111fd 0x18b4317838501e6 0x3ce06c800506da 0x25d4156865b12a5)) (q (w 0x23821b6c18912e6 0x2b6c0ce865b0cba 0x5421c2c50f03ce 0x15ec2c181850a9a) (w 0x1f6c25e87810f36 0x196c3a889570fae 0x11cc28783851082 0x7da0a8c36d06e2))) (q (q (w 0x274c3ec86950616 0x54432d812d00e6 0x3cc19d862d0c5e 0x140c487630baa) (w 0x1ce044832501b2 0x1f5c3d18be903ed 0x25044a1894503f6 0x6242ea80731292)) (q (w 0xe3c4654073864a 0x1cc46888c3119a 0x175c2ea83250312 0x79c32d895e80e7) (w 0x253465781891312 0x1cc4be899311aa 0x1ce3b185d70baa 0xd3c47585150371))))) (q (q (q (q (w 0x233c4a3865b0cba 0x25dc4ce8997131a 0x260c18b89588113 0x2240c4865b166a) (w 0x265c4cd898d128e 0x1ce2eb85d500e6 0x1cc0048bb31339 0x18ac1b580728113)) (q (w 0x3540e140898112 0x196403980090112 0x22618184ee80e7 0x1432d838312b5) (w 0x244bc833b01b2 0x22206ac189130a 0x1bb4359821f0a8a 0xce41a183450e12))) (q (q (w 0xc8409187d10fba 0xc540ba8a710156 0xa8406a893505e6 0x22344048849120e) (w 0x6244c2850f0676 0x2684476800912f2 0x9d44d1865d0cb2 0x153c1c44089932e)) (q (w 0x23b40448c7b126a 0x261432c89a10cba 0x9d419d89a30312 0x1acc2a2857e8113) (w 0xe441bf83390c6e 0x1e6c376831502ea 0x2ae15887db0fba 0x2cd206acc5b0f29)))) (q (q (q (w 0x2652079ca71195a 0x17f403a40fd81fa 0x54663d8cfa80eb 0x1aaa0c2c46515bd) (w 0x1b040dcc6ad1362 0x70c32c89fe8387 0x79e13a80730cb6 0x9d410fc4571a55)) (q (w 0x267407e8a188543 0x22413a894f11ae 0x24ec3a382a10cba 0xeda07ec1e704ea) (w 0x18d4009c7010026 0x220c551834d012a 0x1c243cd848d09e2 0x102420287a30f02))) (q (q (w 0xa343eb87d10fb6 0x32142a385fd18fa 0x25044a6862f0c5a 0x21c449e893f1186) (w 0xcca146c947105e 0x179c08242a18bfa 0x1e6438f87bb09de 0x25f41a38c450f2a)) (q (w 0x96c2e582a112de 0xa5463e410588e6 0x231446388c911aa 0x2632082c12d020a) (w 0x4144ac899b15ca 0x4160968a3f051a 0x24e411780d51561 0x414499892b124e)))))) (q (q (q (q (q (w 0x2c464240d5825a 0x3544c4898312aa 0x3f40048089025a 0x79c32d8457147e) (w 0x2b944ba40d58cb2 0x41632d812d12a6 0x19c45068b011615 0x4142878c450f2a)) (q (w 0x2406a86590966 0x35407d808901fa 0x3ec06a820e81f7 0x35606a8659106a) (w 0x3ee4a88ae512cd 0x25bc49f865b147e 0x196400480d50366 0x25ba06ac08901fa))) (q (q (w 0x121207dc93f01f6 0x3c207ec6730ce2 0x27a078cadf04e6 0x4fc05d410584ea) (w 0xda40d580048177 0x23541e983cf0376 0x16bc2d8830f09a6 0x24e40fb84571572)) (q (w 0x41463d86591336 0x224039867301fa 0x1bfc35940fd81aa 0xc3c269867b06d2) (w 0x35403981058372 0xdc434582750726 0xc9c25d41ab81fa 0x6ae0d580fd0112)))) (q (q (q (w 0x235c33881051179 0x35413a80730356 0x235c0a888c08357 0x25fc0e1892c82a3) (w 0x24340e188f683cf 0x6ac13a80730ce2 0x4bc0a6801284e7 0x15f42048635012a)) (q (w 0x93c44183ed09e2 0x18bc1eb81e716a6 0x321444c88550c5a 0x4ac5b584a68027) (w 0x11a453e85b3078e 0x13620a6c2cf0af6 0x329c1488293000e 0x29f42d983cf0256))) (q (q (w 0x197416b4007859e 0x160c098817701b6 0x1bf4390800708d2 0x4c001814d0aa6) (w 0x1c243cd83a5091a 0x32143d187810f12 0x18ec3eb87d10fb6 0x24ec0f0818312c2)) (q (w 0x196c08288551132 0x1e345862f0c5a 0x1c4ce8c7b1265 0x3f40d5815104e6) (w 0x1cc13a808901aa 0x1d1c0e1892e800f 0x1cc0d58853000e 0x4fc3a6400781fa))))) (q (q (q (q (w 0x1cc3a381810027 0x100209fc00701aa 0x138401f83a508d2 0x33b4255848b1106) (w 0x1e6c33888ff11f6 0x3cc3eb87db0f02 0x196c3f1801304ee 0x1de20a6c1f70012)) (q (w 0x35400380130386 0x3f4044814d00e6 0x1cc06a8007027e 0x1c22b87ce81fb) (w 0x3ca003c0fd04ea 0x258c28788e30156 0x22ac32e89650012 0x2f62055c92b12e2))) (q (q (w 0xa5c0d883cf019a 0x7dc07785af09a6 0x138416f803f01ae 0x22406a80730156) (w 0x25c400489630a1e 0x1c495896504ea 0x238c18689668157 0x24ac05588c70112)) (q (w 0x23f2044c65d000e 0x1cc0e18089020a 0x1c13a897101aa 0x22432c896e8113) (w 0x62404f4007800e 0x9a2044c275000e 0x2434345818908ae 0x9d404481f70312)))) (q (q (q (w 0x289469b4089800e 0x1b3c32e868909b6 0x22416783970cb6 0x62413a8073121a) (w 0x6244b88671000e 0x23ca003c275000e 0x54c04740898276 0x2ae2ed86cb08fa)) (q (w 0x5ea066c35305ed 0xb141e784011782 0x11f462b82310082 0x1062ea84db0156) (w 0x7dc57c821104d1 0x10426d85d50cb2 0x1f5c32e808881ab 0xc4bf85150d1a))) (q (q (w 0x253c32d860912c2 0x1f5c02840ef81aa 0x253c32e81f70112 0x3bc32d800501aa) (w 0x2264ca809f0c12 0x35426f865d1a6d 0xe5c619893a813f 0x19644d4894f1a6e)) (q (w 0xa6c06a865d12c2 0x7dc4ca85cf0d12 0x2244d186cb013e 0x1dc2044c65b11ae) (w 0x23ca04fc0050616 0x253c25e865d019e 0x78401989951316 0x294424380890cb2))))))) (q (q (q (q (q (q (w 0x12019c26711ae 0xca44b040cf85c2 0xad432c865b1352 0x674044898b1172) (w 0x235c4ca865d11e6 0x16fc304816281ab 0x196c4d189a903c2 0x22406a8c570cb2)) (q (w 0x235c4ca865d11e6 0x7840f640338066 0x24ec32c89a90cb6 0x197447980890066) (w 0x84a019c8d7132a 0x31dc149408989b6 0x15341a640d5994e 0x11b42a4857a81df))) (q (q (w 0x44662829281fb 0x115c0194011818e 0x31e0048af90012 0x17602e80590a81) (w 0x2192082c0091075 0xad402b885d08ae 0x21940a3886c8277 0x21742eb8457072e)) (q (w 0x4ec42c8d23033a 0x124185827b04fe 0x1840258083008e 0x336a09dc06500c6) (w 0x17741cb80910c12 0xfbc108413f8bae 0xa7c436886517f2 0x21744138b550536)))) (q (q (q (w 0x286c5068277027e 0x2b442c888509be 0xdc448813b0142 0x2aac50d851b1102) (w 0x1824442413b941a 0xdc32d8890828f 0x4ee09d8875029b 0x330c0f785f10069)) (q (w 0x28344df83410bf2 0x4b455541518e1a 0x209c5bf89ac82a7 0xc2c13d89ef04ee) (w 0x24ac1ae88a482c7 0x5de26d84df124e 0x2b4460813f1149 0x1a2414d827b104e))) (q (q (w 0x24d42e786cb02ee 0x13c49489311806 0xc2c345827705ce 0x54450d8a0d13f2) (w 0x58c05688ae809f 0xa6c16d82dd04f6 0x2f54468413f8616 0x5462e785d70676)) (q (w 0x241a0bbc9d91185 0x2f540bb8a250086 0x27e413b80ad00ae 0x54434484db0952) (w 0x286c09f86cf0616 0x300c0a883970482 0x286c506830b16ba 0xad44624057809e))))) (q (q (q (q (w 0x40409fc8a902c6 0x300c4ad85cf072e 0x13c50d8a0d04ee 0x15e02b895700ae) (w 0x1b34080c5cf05b1 0x255c601868f12b6 0x1a2c17380510bf2 0x15c0278a0d0616)) (q (w 0x1a3c2fc82d882c7 0xc2c34582e700a2 0x300c0a8805702ef 0xc2c50d8163141a) (w 0x1a2c6498aaa82a3 0x15c601815102f7 0x300c0bd86cd141a 0x13e02b804f141a))) (q (q (w 0x58c0278c671301 0x13e32d8a0d00ae 0x6240a94057818e 0x31e02b8a0d0d16) (w 0x31c4bf8c6912c1 0x15c0278a0d0616 0x25ea02bc65b009f 0xd640bc40c7806e)) (q (w 0x20344dc41518d5a 0x14544ba4153909a 0x1b1c0a8416392ae 0x14430483fe82a3) (w 0x128a0bcca0d00ae 0x87c019417b874a 0x4242a684f28067 0x1cec3bb8701081a)))) (q (q (q (w 0x42610e835504ba 0x29020c0c0371121 0x1cdc1ef81c9078e 0x2e343d387a90eea) (w 0x225443a86090762 0x196c0ce888d10e2 0x7dc2e785d50cb2 0x16e40428081010e)) (q (w 0x11c69181810307 0x12c030806300ca 0x196444841ab8092 0x30243dc41e1806e) (w 0x84e0d585b083cf 0x224442c8c5710e1 0xadc15a85c510da 0x2040e281c9055e))) (q (q (w 0x8d20e2c19d010a 0x17dc2f88831023a 0x1cbc09d886905fa 0x225410981ad038a) (w 0x6ac691886103c2 0x1840318065008e 0xdd208ec0490096 0xce4191886d055e)) (q (w 0x1d7c43486231006 0x20c3978a110276 0x7120e4c301010a 0x348c08e81c9184a) (w 0x18402580470092 0x22540d5806500c6 0x21d208ec86103c2 0x21f463481c98cb6)))))) (q (q (q (q (q (w 0x283401b889105c2 0x16c40d681c50e5e 0x6ac0f088950602 0x89c0d585b1044a) (w 0x12c02380491a46 0x2184032806300c2 0xabc6874213823a 0x4a210fca110ebe)) (q (w 0x1b3451382319646 0xdc44882e1059e 0x4ec434834b0186 0x16c40d681c50e5e) (w 0x9060f088950356 0x9044368315043d 0x6b40c681bf038a 0x6ac0e085b1017e))) (q (q (w 0x47443081e1112a 0x79a08ec8850426 0x11c69185bf0c12 0x12c030806300ca) (w 0x218408e888d0092 0x16fc32181e1112a 0x4744468d230c12 0x12c02380870092)) (q (w 0x214032806300c2 0x60432e81e1112a 0x6ae32e8180823b 0x184025804706ed) (w 0x343a0d6c06500c6 0x71618a82af18de 0x3074434800310f9 0x39c38b89f90276)))) (q (q (q (w 0x21c443a80ad098a 0xe5c020865b10b2 0x2062e780810106 0x12ac28d8bdf1825) (w 0x2212073c1c90107 0x39c44083970306 0x21b415a885910f2 0x2fa4442413b838a)) (q (w 0x1c32087b90f46 0x2140438081111a 0x4ec0e2886d0382 0x18408e8805035a) (w 0x1940258063008e 0x39c43c40818092 0x20140d680811102 0x12c031804700c2))) (q (q (w 0x474430804900ca 0x196444a40478356 0x11e0c080470093 0x20a025c11900bd) (w 0x53443a8879028e 0x224444c81891102 0x6e2030c88d006e 0x175c03080638d7a)) (q (w 0xdc448804710ba 0xdc44880491132 0x115c33788648093 0xdc448804710ba) (w 0xfc03e40478092 0x16bc0c280f08093 0x19622b81b480c3 0x66a03ec65b0b1d))))) (q (q (q (q (w 0x19c43ca8a0d14e2 0x3e400240818a1e 0x7e449f84d306ca 0x1acc4ef833912d6) (w 0x1f404081610a8a 0x70c06b850f0ce2 0x19415381890bae 0x70c05b81890346)) (q (w 0x1d94585407d8bae 0x283438f84ef0806 0x5d425b857d0f2a 0x23dc48088fd0a1e) (w 0x70c22b807d03b2 0x68403281890bae 0x115c58e84570012 0x240a032c5d700c2))) (q (q (w 0x19c447d807d8d36 0x28fc58e80fb0103 0x20e0048189025a 0x1243ef8d2f0be1) (w 0x18c19d865d0106 0x19406d865b05be 0x115c2d881b100c2 0x175c00481890386)) (q (w 0x18640a868c8093 0x2e2032c07d1215 0x19644bd407d8092 0x45420b805e8107) (w 0x17e1048201018a 0x1ab2042c2c911cd 0x21e2e886550492 0x20fa05bc0371099)))) (q (q (q (w 0x15642a380330312 0x36e336885481af 0x1e542bd40e78312 0x35c082885481e3) (w 0x1e1c06bc4a70cda 0x196442881710efa 0x20dc2568029005a 0x3e641988410762)) (q (w 0x20dc07c80e7107d 0x167c34b40f98cb6 0x21440e5851b02e2 0x210422b8659103a) (w 0x1df441b802b004e 0x196c419872d0fa2 0x2102015c83f03ee 0x2ac4df88490c12))) (q (q (w 0x197422b88511042 0x3e4417802b0cb2 0x2092015c3710fa2 0xae41b802b0ce2) (w 0xcaa06dc0db106d 0x305c40c810585ba 0x20ec410865b1066 0x36c004865d0d82)) (q (w 0x1df407c882f107e 0x38a06dc02b1056 0x206467e80ad0962 0x207441082111066) (w 0x22426d865b072e 0xac41580db03ba 0x20dc01380290e2a 0x9e07c882f0baa))))))))) (q (q (q (q (q (q (q (q (w 0x35a015c0e7106d 0x20fc32d88330956 0x20dc01387870056 0x9e05b8029005a) (w 0x992014c2450445 0xd4346402b8bb2 0x177462b80aa805b 0x24bc117892a8113)) (q (w 0x35e02386f6816f 0x1c0206dc0470df1 0x26da073c047004e 0x1b6207cc027008e) (w 0x9c36e4115804e 0x9c02383a88233 0x9c023861e823b 0x9c0238024825b))) (q (q (w 0x9c02387aa804b 0x51e0238a868277 0x25e0138047012d 0x4de0238027026d) (w 0x4ce01380470265 0x1a6023802700d1 0x53601380471405 0x20b8c0470331)) (q (w 0x309a000c047004e 0x6ba0c0c027008e 0x9c20c1c047004e 0xc0a0c2c047004e) (w 0x1320ccc047004e 0x11c0a9404d808e 0x9c023810882a7 0x11e07380d6804f)))) (q (q (q (w 0xbfa084c11501ad 0x25ea08ac3950052 0x25b438585470012 0x30406f419b930e) (w 0x532060c673119a 0xd9c08940df82de 0x53619f81988227 0x231c4b481b300e9)) (q (w 0x1d647e892b12de 0x5be0f981f10331 0x66603d807701d1 0x68635681e30bdd) (w 0xca0d1c65d11c9 0x6b64b181ab8cda 0x20e4be86730105 0x6be4b18457070d))) (q (q (w 0x6c6304825b18e1 0x6ce367817d0f09 0x289c1a582310185 0x173c0e141b5859e) (w 0x258c33881da8383 0x70e0d6863306e2 0x674010865b0cad 0x173c0474021855e)) (q (w 0x14575826308be 0x6244b989df0042 0x19644be81ad0d7a 0x23940e1892d12ea) (w 0x860d788c90cba 0x24b4010832712f1 0x70e0d788c912ea 0x23fa0e2c1ad01b2))))) (q (q (q (q (w 0x1441e829f18f6 0x6bc4648975038a 0x6b40e1802112f2 0x31c010c0830346) (w 0x1744043808e8107 0x3a40ae8102810f 0x7aa047cb4d0236 0x40a063c1e90456)) (q (w 0x1002081c15702be 0x5ea08dc5df08f6 0x2a3446141578142 0x1aac5a9415f865e) (w 0xcc004802082f7 0x25a40d1c5510a8e 0x15140bd41ad9306 0x70e0d38032835f))) (q (q (w 0xb840d741c58012 0x72603e8192835f 0x1a2c00480330cba 0x15140bd81ad035e) (w 0x19b432e8d0282f7 0x5ec2f280070636 0x5ee374803316a6 0x68e46581a3118d)) (q (w 0x4720bdc24302f5 0x15d40f981f50f02 0x1d6c12b81310152 0x27c091889b0fae) (w 0x155c2aa8057055e 0x25944718c3b18ce 0xd043368b630ff2 0xc01980051892)))) (q (q (q (w 0x196c0d180b70012 0x47632e8084813f 0x15cc091c1ed0cd5 0xabc336839112ca) (w 0x15c3ad86810346 0xcc1a0865d010a 0x2dc57c854513be 0x33c0bd854513be)) (q (w 0x15140bd89df16a6 0x2434086d480af 0x27a067c0570d16 0x48a04fc0cf0cba) (w 0xc3c26c81170a12 0x173c32e814f010a 0x33c0d1809f035a 0x15c34586d50a8a))) (q (q (w 0x2dc004803305c2 0x42204fc00915f2 0x2542054c0a9015e 0x61c05480af8cb6) (w 0x278420284090432 0x17f400386710bd2 0x1f643d78315035a 0xa744f98c8b01ca)) (q (w 0x1f5c3a1845703b2 0x2dc010808501e6 0x1a2c02b86bd024a 0x197404f8b530092) (w 0x33e09e81288153 0x472068c0d11309 0x1af406880b7061a 0x2a40d1805716a6)))))) (q (q (q (q (q (w 0x15e04f887f013e 0x4dc04fc65b16c5 0x19b43fc89650aae 0x68c2df8007035a) (w 0x3443518b530636 0x197434581c88153 0xcdc0198b530006 0x22aa05bc0570a8a)) (q (w 0x68c09f866d14c2 0xf043a18c5700fa 0x5dc210841f0fae 0x2d411285f70cd6) (w 0x173c2d785b1010a 0x1405b86cd0cba 0xcdc5a980330006 0x2d632d854500ae))) (q (q (w 0x2a605a80a90cd5 0x15c2a286cd0d55 0xe6c00040b78066 0x155c04a81f50852) (w 0x17a45d785a904fe 0x1fe44b2842d06a2 0x1e8c3a187af0dde 0x1a9c3528b63033a)) (q (w 0x1f643e881a30cda 0xd418d866b0fae 0x14042830b0d1e 0x2d4c27580030cba) (w 0x6b434580b70d46 0x35a000c65b016a 0xa24073874b172a 0x21451b815500d2)))) (q (q (q (w 0x1f5c3a18b5706e2 0x101420387d10dde 0x7cc01085e909da 0x1f643d785eb03e2) (w 0x2432d87e3159a 0x6b406885fd000e 0x1b044458005016a 0x151400080a90066)) (q (w 0xcb2000c65d00ae 0x15e0bc87b702be 0x15c45d83f711b9 0x1af42e781b880af) (w 0x216125814a80d3 0x16bc1e883cf04da 0x25ba054c0090b62 0xbe205ac2b90596))) (q (q (w 0x19740c940b7818a 0x102062c00308ae 0x196405a404183ba 0x10140f8810881a3) (w 0x62457c40e58812 0x45e10288c281e7 0x15da08ec1890355 0x250c24389810162)) (q (w 0x18245ba41238a2a 0x260405885bd1382 0x24bc4a1848711ce 0x261403481c28163) (w 0x82058c65d0162 0x48e4c281c50246 0x70c09181c10161 0x69c031898a8163))))) (q (q (q (q (w 0x33fa091c0b10bb6 0x240198487018a 0x2a2062c1230d16 0x1b0434440a98092) (w 0x232c186892f059e 0x83c32e801311ce 0x260409189850162 0x239a09bc9650356)) (q (w 0x1384456865d13fa 0x3143f1813714ae 0x260430480b1090e 0x2c42ea8123130a) (w 0x2004559804c8163 0x1f1445740c5928a 0x1e540148c17018a 0x1e4438f838d0f02))) (q (q (w 0x4a433c84f10272 0x6d41198107162a 0xb3c513834b0186 0x197403081fb008a) (w 0xc641808b1b0d1a 0x146c01685e50d22 0x1400180210a96 0xc7c24381f718ce)) (q (w 0xcac49f40298066 0x116019866d05aa 0x91c02284571139 0x7dc34586d505ea) (w 0xcc33689670042 0x8460b88aa80c3 0xd7a061c0330cda 0x30c662893f0772)))) (q (q (q (w 0xd2c16682ff031a 0x1841678a271586 0x2acc0fb8c170cda 0x1f5c3c0865d0582) (w 0x13bc20187db0f36 0x152c28d84f1020e 0x1c2401980030042 0x2c457c80290fa2)) (q (w 0x115c0c94029890e 0x2be4345865d0066 0x28fc55040298052 0xbbc3668c57008a) (w 0x19b45af88c703da 0x1e04243802908ae 0x7dc0198c670fae 0x22ac57c80b10a36))) (q (q (w 0x1f5c3c08b810cda 0x2c4019851b18ce 0xad40f2406183ee 0x2c45af88ab118e) (w 0x14001802103ee 0xcc336848700c2 0x2b82030caf908ae 0xbbc36680450b8a)) (q (w 0x1845af88c703da 0x2be4058851b08ae 0xcc33681f70052 0x24c415689268053) (w 0x2adc49a4045926a 0x4c53e40618676 0x1692061c3c70baa 0x4c128889d004a))))))) (q (q (q (q (q (q (w 0x22bc45386090baa 0x249c06184a68027 0x11cc009817501ba 0xe9404a87890f46) (w 0x13bc245839b0852 0x1f4438484f1025e 0x843eb8781091a 0x11a42be80290012)) (q (w 0x163c00081610af6 0x146c3ed879b090e 0x1a403040138162 0x1f6c3cd80290026) (w 0x31ec058851b0002 0x17e40a040138052 0x7ec43d40258d1a 0x84634868b024a))) (q (q (w 0x31ec00980250012 0x47c058851b0052 0x9635980288027 0x230c04e865d11bd) (w 0xd5c19c8631124e 0x428d8ab306d2 0xa435e80910162 0x2b543ed879b0026)) (q (w 0x2c428d86bd08ae 0x941ab8b7d168e 0x9601486ab0052 0xa2030c11301a9) (w 0x1a7406a40698d5a 0x4c16a80690cee 0x15c0484069804a 0x115c2dc85cf00e6)))) (q (q (q (w 0xd4195865d0372 0x1aa4002825905aa 0x94034836106ae 0x3ea009c0290026) (w 0x1a2c012c0650ce2 0x121c51f851b00af 0x121c51f805680cb 0x1d40508ba680af)) (q (w 0x59400280ff161a 0xf441c5836502b6 0x1b0433d85af0b62 0x18c04880a90012) (w 0x340a034c5d509c2 0xcac2f082dd0626 0x1d443eb878100d2 0x18c00380350122))) (q (q (w 0x121c34585d50152 0xa400480b10a36 0x112034c65d0026 0x2afc002831501b2) (w 0x339461c816b1762 0x6e42e7867f0cfa 0xa4058851b005e 0x28fc00081f70026)) (q (w 0x242000c069090e 0x175c4d889df004a 0x2c428d868b0002 0x121c51f80130052) (w 0x15c048400180d2 0x2c428d80010d7a 0x603480130052 0x2c43c680650121))))) (q (q (q (q (w 0x9600080130052 0x22f447b8afb1205 0xb43ec87bb0ce2 0x197428d80351a06) (w 0x24400980a9000e 0xa401285d500c6 0x1b0408240078162 0xfc04786b2808b)) (q (w 0x1384000800705be 0xa401280450baa 0x33b460b81208003 0x7dc3a887d70f02) (w 0x84058851b090e 0x400980078012 0x19740148049006a 0x20e4040809a804b))) (q (q (w 0x2c428d85cf0baa 0x4243858f0026 0x20e2012c65d004a 0xa4058806300ca) (w 0x1a022c0250026 0x2a401a865d0002 0x11401280130052 0x113c22a86e48003)) (q (w 0x7400c8490800f 0x2c940ef8b4c8027 0x6623e807902fe 0x5743ab8149181d) (w 0xc0c4856f0a76 0x176c34480190cba 0x6626d80890d96 0x33240a1815b18b9)))) (q (q (q (w 0x164c2cd817f00ba 0x1b2c32e80410032 0xc26d808908fa 0x227409a88ae8033) (w 0x674463401d8676 0x74606826b12ce 0x29c43eb87810e86 0x231c186892a803b)) (q (w 0x474000402592ce 0xa401281f68053 0x1a2c24380190122 0x9447140298002) (w 0x40c480330cda 0x23b400e8934804b 0x8428a8029004a 0x121c00c865d0006))) (q (q (w 0x62405c80010d16 0x3cc00040198002 0x136c2ea8210803b 0x660008019003a) (w 0x2e400ec1930065 0x40c4865d0032 0xb4c57c40198d16 0x176c34480410156)) (q (w 0x136c0c480190d96 0x17142d140198002 0x6d406940298762 0x29c463480050602) (w 0x8428a80191556 0xc0400181b48083 0x121c5558691000a 0x4ac149404583ee)))))) (q (q (q (q (q (w 0xd407187bd0192 0x13c03587170bf2 0x1140b18003000a 0x7dc0568487059e) (w 0x2f4410d804c808b 0xc2f28005173a 0x26fc0108523006a 0xcc49884cd14e2)) (q (w 0x22c3ae874f1002 0x40c481f70fae 0x1141784049890e 0xcc3eb80490d9e) (w 0x121c65080010312 0xad400c89450072 0xe646681f7115e 0x840018ca30009))) (q (q (w 0xe43c08743183a 0x22bc65088cd015a 0xe60fb8019090e 0x1e043a18bd5022d) (w 0x1418580390032 0x1160fb84870006 0x17e401a86cb0201 0xcc6018051063a)) (q (w 0x140fb80010312 0x1f5a001c4870006 0x11601c8003008a 0x1144538c551139) (w 0x6400187d70f46 0x229a001c03903ee 0x602022c19d170a 0xa0413e87f30632)))) (q (q (q (w 0x2b415a8491003e 0x4c08b819d008a 0x4e3d187810e86 0xe04365804105e1) (w 0x4c3eb8c810c12 0xe400180210a2a 0x121c00081890066 0x2282001c1f70032)) (q (w 0xcc056866f08ae 0xc0fb80010312 0x182402188b28027 0x1f5c2668c81114a) (w 0x40fe84910f02 0x8428a81f70032 0x4c24380030636 0xe603e8034803f))) (q (q (w 0x97c2628457188d 0xcc009801f0072 0x8400c80010312 0x97a009c0030636) (w 0x22bc65080ad0072 0xc18d80210026 0xe0fb8019090e 0x62401984570f91)) (q (w 0x19bc0e940138002 0x6403e8457188e 0x182464087d70f46 0xc2ee80910026) (w 0x624019831b0042 0xc8c00840138002 0xd2c0d98bf90376 0xb540c980251586))))) (q (q (q (q (w 0x62401984870d16 0x64009802f0002 0x452008c0030122 0x5f416e8ce50206) (w 0x740128d150d9e 0x426f81890d16 0x24400c8013005e 0x1a22008c0110006)) (q (w 0x4436585cf05d6 0x40c4800309be 0x341c00640018cba 0x5c00d81ce8007) (w 0x5642328112801b 0x1212008c9db0d5a 0x196c33988fb0002 0x4641d385a28027))) (q (q (w 0x6600080d0802f 0xbda00ec0090105 0xacc36b401f819e 0x104c053804a8043) (w 0x81c100805f09b2 0xbe06782fe804b 0x1b0c0434039819a 0x4c413d404188fa)) (q (w 0x102420281088087 0xce01989a6808b 0x2d8a002c0051241 0x256c64380b50002) (w 0x2fc446281f7061a 0x115c32c80b50002 0x24a406c8b628093 0x196405a80010092)))) (q (q (q (w 0x6340178b0e8093 0x12632d8048805f 0x640248b170025 0x12633880128033) (w 0x62025c1970089 0x5bc2f440198cb6 0x5cc06f404d8bd6 0x2d4000809e809f)) (q (w 0x173c03180518cb2 0x2d400086e280af 0x15c00c84570cb2 0x405740198092) (w 0x6600c8659016a 0x196c0688001162d 0x462080128003 0x600c80510d82))) (q (q (w 0x2664088810d0089 0x4e000880d1242 0x435680210d65 0x17c401285ee8033) (w 0x83402c81288043 0x9bc328402585f6 0x26cc663404980fe 0x234c4c388ef0e7a)) (q (w 0x44d289991322 0xbec012801e80a3 0x26445298b2c803f 0xdc00089a51332) (w 0x2c2c2a28306804b 0x63c4c38b4f16fa 0x15e00080090106 0x14402cc1d10031)))))))) (q (q (q (q (q (q (w 0x3d400480830566 0x110402b899f036e 0x2bcc17d8107134a 0x41b08299037a) (w 0x3da02bc03716fa 0x664074801f005e 0xd840048b7d02ce 0x51202ec057031e)) (q (w 0x176405f405f81da 0x14f41728757077e 0x128c037807714b2 0x161412586c700be) (w 0xe45be81990b0e 0x2402b836100f6 0x18e00086651906 0x18c16880f50049))) (q (q (w 0x199402f84a3074a 0x1614125806f00ba 0x2df40cc86c70b0e 0x15c1b0807b0072) (w 0x960008c830012 0x9416382830a79 0x1ec01c824b00de 0x9602b83610012)) (q (w 0xd84012805d00b1 0xacc67540398012 0x16407a805080b3 0x20c4cf801901c2) (w 0x9400f802f00ba 0xe4004836100ae 0xd6a00fc0370002 0x2d3c27740258d86)))) (q (q (q (w 0x24041819b134a 0xe84136402f8002 0xe2c12685b70bee 0x2435581690566) (w 0x401283fc8073 0x940d089da804b 0xff2028c6170d6e 0x401b893718d6)) (q (w 0xff41ec84f080af 0x400480830336 0x234c40f88ee80b3 0x16434083010f6a) (w 0x2d3c4c8861907fa 0x1f4438487d70e86 0x9402b89871616 0x269400480830bf2))) (q (q (w 0x16601b800100a2 0x191411a822d0b61 0x2430d805903fe 0x16602b8371004a) (w 0x2d3c01782291425 0x400489a51242 0x1440128057006e 0x17602c85ef0806)) (q (w 0x2c42001c0030b5d 0x198c08d84e70166 0xaa40ae81d703aa 0x16c3ab84370092) (w 0xe7c08580b70d66 0x2cec26983cf04c2 0x241018a430ba2 0x15c1b88051004a))))) (q (q (q (q (w 0x174621808d0bde 0x1a42024c00100b2 0x26945a7802f0452 0x6fc5118301006e) (w 0xc5f385d30b6e 0x14401280090092 0x8462185ef0806 0x402c805d011a)) (q (w 0x12600089fb0013 0x2642028c0010bc5 0x445a40578002 0x16e000895c80b3) (w 0x25b202ec001097d 0x44a5405f8002 0x19600086d680c7 0x1992034c0011349))) (q (q (w 0x44cf406b8002 0x1d6000890880e7 0x24da03bc0011331 0x440640798002) (w 0x1f6000898680f7 0x210a03fc00111a5 0x45f040818002 0x22600084508107)) (q (w 0xff2045c0010971 0x4257408f8002 0x25600089ae8123 0x1fc204dc00113f5) (w 0x4529409d8002 0x29e00081cc813f 0x10c2054c0010881 0x405e40ab8002)))) (q (q (q (w 0x2e000800a815b 0x54a057c0010739 0x40cd40b18002 0x600080f4816f) (w 0xde40638c7515f9 0xfe01f85d9036e 0x1e205cc03700fd 0x1adc17640bd806e)) (q (w 0x30e01b807a817f 0x2ba2062c6b90441 0x176405d40c78a16 0x32659f81848177) (w 0x5c2066c5c515cd 0x6c013400d801a 0x3e275800e8037 0x82008c6b70021))) (q (q (w 0x6c3214021811a 0x1d4152807e8037 0xe435640278126 0x6201cc6b902da) (w 0xc1405e408d9802 0x15c15f80c08127 0x24c05586091262 0x2cc0938091016a)) (q (w 0x89c0db828b050a 0x82c0c585b70cc6 0xce4230841d0a6a 0xacc00c84d916fa) (w 0x240a880390b9a 0xe62fc85f10bde 0x19405381a91459 0x2412c86610123)))))) (q (q (q (q (w 0x285c04840938bde 0x24c64183610042 0x17e42f780090072 0xdc04c80728043) (w 0x1ecc0cc86b9016a 0x28840048021168e 0x8401a80b48043 0x1cc2fd80568043)) (q (w 0x1984010403580ee 0x174c03f40219442 0x117c031864d019a 0x6640b484d90586) (w 0x142c35b89db00aa 0x23c010807d003a 0x17405480350bf2 0x197c02d4021890e))) (q (q (w 0x13d2010c0a90042 0x1fa01cc0f9021e 0xb8c04e80830d02 0x15c010809a8123) (w 0x2a405f809a8043 0x8601a8021011e 0x11cc28780eb01e1 0x1cc03e80b70116)) (q (w 0x35a01ac06900c6 0x1ec07380b1014a 0x24e30480568117 0xa204cc1ef06a1) (w 0x15c02d800b0062 0x26a014c02100c6 0x3942f540318d46 0x1794010807b0bd2)))) (q (q (q (w 0x9c1558078814b 0x2a63368032804f 0xfa058c0bb0001 0x182c53f403f85a2) (w 0xabc044806e817b 0x1be510829b011e 0x114064862d0071 0x1dc010807b014a)) (q (w 0xdbc0a684f48073 0x2f1c03d80390222 0x18bc026403980ee 0xcf45f5404580ce) (w 0x1140cb8038809b 0x1eb42d2873f178e 0x1ec399870d0e3e 0x160201cc0770042))) (q (q (w 0xe43ca87b706e6 0xe623980570042 0x10a022c10f196d 0xdc03b40438612) (w 0x2961d9851280cf 0x20c02c803f00fd 0x27603c82b1013a 0x205fc51715e1)) (q (w 0x1ff2060c5b9144a 0x100c21a40c98c06 0xf1c01d82390c16 0x1e543f783e30b06) (w 0x1e0c4fc87810ee6 0x2bc0638473002a 0x142c02b8063015a 0x560048073003a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16107503721),(1,15570919624),(2,12483231802),(3,37783101313563760603553867),(4,17114734827),(5,116561655300165),(6,528167417006699324610930960604385333444632),(7,734173611150237787),(8,1148557009375125673),(9,579412157863798495400436187163),(10,42373909227133286783778143105125457960),(11,7971868420187912174633014056337412),(12,9408974516652250480814),(13,151403794983923315560139193958539291183291247408333066705993793573),(14,2089050),(15,1148556459149582519),(16,15704457325),(17,106115422937257),(18,17114734817),(19,105565331456057),(20,70729982767728961916690473),(21,13490266270),(22,208922913775708),(23,12766295455465487663178),(24,127),(25,17046683768),(26,76171182081793294338981979),(27,121),(28,21375799644501278795953264001272104717963149910069),(30,145140366901257),(31,8855342484471084818585),(32,9408924968810616193192),(33,11363460092572981272605),(34,11584965141593776889887),(35,23576857594774246886965252),(36,1974507),(37,17780473192320975083411272971956928516),(38,96718234826097957422956591),(39,279803768207655981692475416580),(40,131957033337000),(41,96718677764131257345040425),(42,140204713058494),(43,983140),(44,10201530392),(45,14228062292),(46,15034122329),(47,983126),(48,1148531167026667673),(49,13422755912),(50,1157563658807279808),(51,1917034),(52,16912449656),(53,16913170612),(54,140203840168041),(55,9408681749686289702969),(56,6937391249767489132686006022586390),(57,16107110512),(58,12214796342),(59,15704457322),(60,12885884992),(61,983045),(62,15033368672),(63,11275272232),(64,15033630809),(65,105556941905961),(66,100067035119783),(67,77380661380295731948552360),(68,100616522104872),(69,19940002152909658126813678543464284181),(70,77078319240437226305732777),(71,182),(72,1085473075393134649),(73,68727530725485),(74,11585393013795148234778),(75,71952436469305585431718447393812955140),(76,6309349482539877097525),(77,254),(78,8855342484466856042549),(79,864790092891226173),(81,11363487116369768685587),(82,12544240883718544859213),(83,9408974516654398226615),(84,17046634583),(85,1966192),(87,16107765865),(88,9408920452015641239657),(89,873797844385079445),(90,2064508),(91,15033368671),(92,1376296),(93,1148528418180473001),(94,13134590744420476887113),(95,12544195846072802123805),(96,16107626601),(97,5),(98,140204712927415),(99,12544240887017281069129),(100,13134563722822712401961),(101,10256632915856673923090),(109,1769956437951479812),(115,213860246470686),(119,106389051204313617334280223),(124,215509513912350),(126,106389641527147773230252111),(150,30528513202539431115063314),(153,225328059175747842285173432324),(157,8376907545761727824966402764660740),(163,973113960970617084836604772356),(168,17114603713),(171,990910679572062229),(193,4649079464412796272670),(210,140200082071727),(216,309519165702284252952962465833),(223,819750800968704162),(253,14020088508101866299483),(255,9445881512851920126138),(257,16174932169),(267,14020088508101866037307),(284,129206173876410),(286,11806208974138999431207),(291,37782658542159247035506729),(295,4612172460519766843466),(298,132504641593502),(300,9445881512851920076983),(304,140201558532283),(337,111225344855152482161532969),(340,122608902586519),(345,140202833862830),(350,37783101295547712759570500),(369,12080578612),(372,17181958303),(387,1715923141249425434),(390,4612194980714980483113),(400,4612100382582213353508),(408,1135012671898730676),(410,129206173778087),(420,140202766426287),(429,140754602959031),(446,11990861072357764194370),(474,1459212463790161989),(507,309519166034519324153791078441),(620,13825851550),(668,123709890928812),(742,140202833535135),(768,13134563722822712729677),(776,13134644787616005333065),(777,4612167960768899620909),(784,138554573168874),(799,111225787599531549674766384),(844,13490380969),(882,37783101322573159686963280),(886,3547457),(887,3383611),(900,3383643),(929,3449141),(963,3383639),(965,140204712665271),(973,3514721),(977,3449189),(983,3481963),(989,3481969),(993,140203504656559),(1058,138554573168797),(1083,37783101282031965806698569),(1089,12986944727088997507152),(1242,4612194982366664163396),(1248,14020088508101866037301),(1261,140204713058526),(1267,13355951676603929239594),(1271,11363757331797856657444),(1276,3416405),(1284,869299193969549462),(1285,1148524020402397338),(1293,3416373),(1296,1474612),(1305,29319919505400516070252573),(1306,12765583798754507153434),(1313,16174882982),(1336,1711436584052072501),(1337,140200686051497),(1341,13134590746069744394313),(1344,240188780772717486579781115929),(1348,111225344855152483302449200),(1350,111225344864161882050404425),(1357,13289054371),(1363,106389051217826615440973849),(1373,13134568226422339837993),(1393,4612172457770585071684),(1406,104465954169001),(1410,37783101322570960462118960),(1478,107598382910851808959569961),(1494,12544200349672429494291),(1500,11585118260682169860122),(1523,13624737991),(1524,13134590746069744132137),(1527,111225787599531549473415248),(1547,12544222869319833788441),(1563,13355951676603929239626),(1570,106389641527147773230243913),(1589,140203907358903),(1601,140754602647735),(1606,13134644789265474297892),(1608,96716463925156082222358553),(1611,13577312604388730855503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475951 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xee04d80c5011d 0x3bc07e80cb00e1 0x1cb439a87870f36 0xf402f80b7039e) (w 0x51c37987110ed2 0xfc03f800104b6 0x4b41d6808f050e 0x2eb4245805900c6)) (q (w 0x2fc0528c17018e 0x1e403d89f91436 0x7403e850b00ae 0xc4406d407180e6) (w 0xf4073823d0de6 0x6740e7800d038e 0x11c4027803f00fe 0x220c2be806300b2))) (q (q (w 0x17c05b8c451502 0x3f403c80ef00f6 0x3603e80730a16 0x18c02c803f0001) (w 0x28cc6228a81001a 0x1e54047805f016e 0x1cc038872f0eb6 0x16c285805700f2)) (q (w 0x18a006c01d00fa 0x1f44fc80c704aa 0x21c014403d803a 0x23c008805f00fe) (w 0xf43ca857b08d2 0x1544ed82e90a8a 0x288400686b70012 0x16c28580570cc2)))) (q (q (q (w 0xec01b807d0cbe 0xe2006c09b003a 0x1cc03180af002a 0x16400880b7007e) (w 0x20c15880b9000a 0x2884006806f011e 0xec03e80790cc2 0x7432f803700b6)) (q (w 0x197c01d805d0136 0x36047809b0f16 0x1aa008c01d0135 0x21dc02f4015801a) (w 0x7428a869900c6 0x232014c00d00d2 0x342ec802b06ca 0xe600686208057))) (q (q (w 0x19201dc00d0661 0x34034403d801a 0x13e00680a6807f 0x211202ac00d0169) (w 0x3400c405d801a 0x7e006801e8033 0xd2017c00d005d 0xe9c00d400d801a)) (q (w 0xed200dc473017a 0xd6214839b06fa 0x143c64b8007049d 0x2a2411f801a80cb) (w 0x1eec28789b5151a 0x16943e887090fb2 0x18240fd87d70f46 0x18c34c808e8037))))) (q (q (q (q (w 0x2aec03f80650036 0x1f5c3ec87a30f76 0x24039860903f6 0xfc00e82e30bca) (w 0x8c009401b86e2 0x2dc047802f09e2 0x2aec2d2807f032e 0x1f5c3e887a30e12)) (q (w 0x8403b802d0c26 0x143c17180570036 0x1f401f809b003a 0xac0ff401b806e) (w 0x1cc01e8609001a 0x8e00e803f0012 0xbc278801f0025 0x1c2401180b7011e))) (q (q (w 0x1f4403f819f032e 0x27c53882470642 0xb8c02b801b00f2 0xfc04d801d0a1e) (w 0x23a00dc03700fa 0x12a004c0090182 0x27bc0868111033e 0xbc278801f000a)) (q (w 0x143c03d80b7011e 0x1dc03e803f003a 0x1f5c3e887430e12 0x15c00d8009005a) (w 0x26c00e850f05c6 0x2601b807d007e 0x16403180a3002d 0x5e03d84d509a2)))) (q (q (q (w 0x6e00480250135 0x23c011cc6b0135 0x9401b8090804b 0xc1c346401b8036) (w 0x55c2d540258a2a 0x8540cf853904fe 0x12e204808a8057 0x2fa45c680070069)) (q (w 0x121c171807f0002 0x1cc02b8609002a 0x3114539803f0036 0x1c243cd805f005e) (w 0x1f5c3e887db0f46 0x26c00e850f03f6 0x23c039803f00ae 0x1e01b807d0036))) (q (q (w 0x1e00381510135 0x1acc2c385850945 0x10ac023403586b6 0xdfc321862d0086) (w 0x1d0c304807b160a 0x1143ec87bb0fae 0x1bbc0188033003a 0x1f74376804d0fa2)) (q (w 0x6c03982e31382 0xfc003809f00f2 0x101c0254043806e 0x1eec5f78c370856) (w 0xfc4e087d90f5e 0x1e400d807305c6 0x2ee2023c007006e 0x8dc0f785ed0026)))))) (q (q (q (q (q (w 0x3e400b84a30a72 0x10c12980470c5a 0x2400a80770072 0x2843ec87af0e86) (w 0x1e8c30485a3074a 0x74022803b0fae 0x1f4437780310066 0x1f743768005009a)) (q (w 0x1cc17180571382 0x1c04f80790036 0x17da009c037007e 0x1a645f383390132) (w 0x1400985b7006a 0xc34044807f002a 0x9e40cf81970322 0x27c3a1827b0142))) (q (q (w 0xe9401880330012 0x1f5c3d186090b46 0xb8c01f80571382 0xdc03c801b00e6) (w 0xd8401a4013800e 0xcc2d183a50026 0x182400480150062 0x1d0c13d80a10f46)) (q (w 0x6c03989c10fae 0x27c171805700f2 0x1b401b803f000e 0xdc01880330036) (w 0xce457e4009811e 0x65c1d38133012a 0xac2d285a30c22 0x13543d187430dde)))) (q (q (q (w 0x270400687d70fa2 0x5402b80af0c12 0x1ec002809b003a 0xa6c039803f013e) (w 0x16400d809d00c6 0x1fc04780790562 0x1c17180090106 0x1bc04d400d806e)) (q (w 0xdc03c8009001a 0x263318007800e 0x290a006c33f1921 0x80c0304013836e) (w 0x5e1638006802b 0x1a00dca09000d 0x282c003402b8166 0xce05d80068063))) (q (q (w 0x62003c0b1000d 0x20455340358f86 0xdc05b807d00b2 0xdc02480208073) (w 0x26c00b80148043 0x10405440158072 0x1a343ed879b002a 0x1e4004805b0a2a)) (q (w 0x15401b805f0026 0x4e01080230022 0x2c02f84ad15c5 0x1454010801300c6) (w 0xdc004805b0022 0x2ac009c08f00aa 0x16c00582bc802b 0xdc02a801500ae))))) (q (q (q (q (w 0x15401b80928017 0xa40474021802a 0x16c01b80150136 0x8e01b80570012) (w 0x100c00d82a90471 0xd2401786a9007a 0xdc009804f04b2 0x7ec3e88709011e)) (q (w 0x26c00e805700fa 0x6e00a803700aa 0x5ac147802b01fd 0x10741bd85b71536) (w 0x136419c83d108ce 0x5c0d280190566 0x54403c825b09ba 0x4c2e6802300fe))) (q (q (w 0x60a00bc015006e 0x16415d800d009a 0x11a42298075002e 0x1eec37682a300a6) (w 0xc141fb87d90fba 0x6c0a88079042e 0x8c000807f0bca 0x26c35180570c12)) (q (w 0x15401b8015000a 0xc19a40018026 0x8c00080510b62 0x41c01840018026) (w 0x320c02f803d146a 0xdc009807d003a 0x1a343e88709011e 0x4004805b0a2a)))) (q (q (q (w 0x15c304809b003a 0xe01b801500aa 0xc0a880350001 0x3a006c0130136) (w 0x6fc2f882fd00ba 0xd941b1801d010a 0xd8401381b10602 0x1fc00683390002)) (q (w 0xc0a880790046 0xdc00980570136 0x142001c055002a 0xc2db85b107a2) (w 0x26c000800d04c2 0x19c000c0130046 0x156c04b80f88007 0x4cc012800d894a))) (q (q (w 0x1403f80c9032a 0x17c047801f0066 0x18044da8c8d075a 0x18c3ee862f0c5a) (w 0xb43eb87a314f6 0x2402d80570a2a 0x8402a80110186 0x404d80370006)) (q (w 0x1c047400f802a 0x29ec031800f000f 0x145401687d70f46 0x4402b800900b6) (w 0x4c04d8055006e 0x3e00080150006 0x2e05780090015 0x4ea00bc01f011d))))))) (q (q (w 0x1f7402f8005001a 0x26d41d686e50856 0x279c11d81870fa2 0x32343dd863f043a) (w 0x30dc20387d70f46 0x145401687d90f5e 0x3c02b800900b6 0x8402a80110186)) (q (w 0x400a80370006 0x1c000809b002e 0x4400580130136 0x26) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h58 h59 h64 h107 h114 h115 h119 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475951 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3925 u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1039,Z1851,Z2759⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3999,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1295 u58 58),Z2060,(R u122 Z3094 122)⟩,⟨⟨Z577,Z4069,Z577,Z577⟩,Z1481,(R (R Z2325 u105 105) u125 125),Z3382⟩,⟨⟨Z787,(R Z4140 u114 114),Z787,Z787⟩,Z1615,(R Z2460 u64 64),Z3710⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3947,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1076 6),Z1895,(R Z2800 u114 114)⟩,⟨⟨Z421,Z4017,Z421,Z421⟩,Z1378,(R u122 Z2163 122),(R Z3208 u125 125)⟩,⟨⟨Z619,Z4087,Z619,Z619⟩,Z1509,Z2345,Z3472⟩,⟨⟨Z868,Z4163,Z868,Z868⟩,(R u65 Z1679 65),Z2560,Z3776⟩⟩,⟨⟨⟨Z188,(R Z3965 u114 114),Z188,Z188⟩,(R u7 Z1126 7),(R u70 Z1946 70),(R Z2883 u64 64)⟩,⟨⟨Z468,Z4035,Z468,Z468⟩,Z1395,Z2236,Z3297⟩,⟨⟨(R u70 Z670 70),Z4104,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1538,Z2380,Z3564⟩,⟨Z951,(R Z1743 u114 114),Z2661,Z3859⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3983,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1191,(R u71 Z1997 71),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z550,Z4052,Z550,Z550⟩,Z1423,Z2269,Z3321⟩,⟨⟨(R u71 Z726 71),Z4122,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1573,Z2412,Z3619⟩,⟨Z995,Z1824,Z2693,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1048,Z1869,Z2764⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4005,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u59 Z1329 59),Z2128,(R Z3103 u123 123)⟩,⟨⟨Z584,Z4074,Z584,Z584⟩,Z1487,Z2329,Z3388⟩,⟨⟨(R u65 Z821 65),Z4145,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1623,Z2470,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3952,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1093 70),(R u6 Z1912 6),(R Z2805 u114 114)⟩,⟨⟨Z431,Z4021,Z431,Z431⟩,Z1382,Z2223,Z3247⟩,⟨⟨(R Z628 u69 69),Z4091,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1514,Z2357,Z3501⟩,⟨⟨(R Z896 u114 114),Z4167,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1698,(R (R Z2566 u49 49) u58 58),Z3783⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3971,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1144 71),(R u70 Z1951 70),Z2902⟩,⟨⟨Z474,Z4039,Z474,Z474⟩,Z1405,Z2240,Z3302⟩,⟨⟨(R u70 Z679 70),Z4109,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1560,Z2384,Z3570⟩,⟨Z974,Z1751,Z2665,Z3863⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3987,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1198,Z2011,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z554,(R Z4056 u114 114),Z554,Z554⟩,(R Z1449 u25 25),(R Z2274 u107 107),Z3335⟩,⟨⟨(R u71 Z732 71),(R Z4127 u107 107),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1579,Z2424,Z3644⟩,⟨Z1001,Z1829,(R (R Z2721 u49 49) u61 61),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1055 u69 69),Z1880,Z2770⟩,⟨⟨Z368,Z4009,Z368,Z368⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2142 u41 41) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z599,Z4078,Z599,Z599⟩,Z1492,Z2333,Z3424⟩,⟨⟨Z845,(R Z4150 u114 114),Z845,Z845⟩,Z1636,Z2481,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3956,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1100 70),(R u6 Z1924 6),(R Z2832 u51 51)⟩,⟨⟨Z443,Z4027,Z443,Z443⟩,Z1387,Z2227,(R (R Z3262 u119 119) u123 123)⟩,⟨⟨(R u6 Z644 6),(R Z4095 u114 114),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1529,Z2361,Z3510⟩,⟨(R u115 Z928 115),Z1707,(R (R (R u115 (R Z2642 u113 113) 115) u119 119) u123 123),Z3817⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3975,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1158 u119 119),(R u7 Z1967 7),(R Z2908 u119 119)⟩,⟨⟨Z506,Z4044,Z506,Z506⟩,Z1409,Z2260,Z3310⟩,⟨⟨(R u7 Z694 7),(R Z4113 u107 107),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1564,Z2388,Z3596⟩,⟨Z978,(R u115 Z1778 115),(R u115 Z2679 115),Z3873⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3991,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1212,Z2025,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z558,Z4061,Z558,Z558⟩,Z1457,(R (R Z2299 u41 41) u61 61),Z3351⟩,⟨⟨Z751,(R Z4131 u107 107),Z751,Z751⟩,Z1587,Z2435,Z3654⟩,⟨Z1013,Z1838,(R (R (R Z2748 u113 113) u119 119) u125 125),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3943,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1063 6),Z1886,Z2782⟩,⟨⟨(R u65 Z396 65),Z4013,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1374 u89 89) u123 123),(R u122 Z2159 122),(R u122 Z3195 122)⟩,⟨⟨Z612,Z4082,Z612,Z612⟩,Z1499,Z2340,Z3437⟩,⟨⟨Z856,Z4159,Z856,Z856⟩,(R u1 Z1644 1),Z2485,Z3761⟩⟩,⟨⟨⟨Z161,(R Z3960 u107 107),Z161,Z161⟩,Z1110,(R u70 Z1938 70),Z2871⟩,⟨⟨Z457,Z4031,Z457,Z457⟩,Z1391,Z2231,Z3293⟩,⟨⟨(R u70 Z661 70),Z4100,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1534,Z2366,Z3519⟩,⟨(R u115 Z937 115),Z1720,Z2647,Z3828⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3979,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1178,(R u7 Z1978 7),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R Z526 u107 107),Z4048,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1418,Z2265,Z3317⟩,⟨⟨(R u71 Z717 71),Z4118,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1569,Z2394,Z3613⟩,⟨Z986,Z1810,(R u115 Z2683 115),Z3877⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3995 u107 107),(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1291 u25 25) u58 58),Z2045,(R u122 Z3090 122)⟩,⟨⟨Z568,Z4065,Z568,Z568⟩,(R (R Z1477 u89 89) u125 125),Z2306,Z3373⟩,⟨⟨Z761,Z4136,Z761,Z761⟩,(R Z1610 u64 64),Z2450,Z3663⟩,⟨Z1032,Z1846,Z2753,(R Z3919 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3926 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1041,Z1852,Z2760⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4000,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u122 Z1308 122),Z2061,Z3095⟩,⟨⟨Z578,(R Z4070 u114 114),Z578,Z578⟩,Z1482,(R Z2326 u125 125),Z3384⟩,⟨⟨Z789,Z4142,Z789,Z789⟩,Z1618,(R Z2461 u64 64),Z3712⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3948,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1086 70),(R Z1900 u69 69),(R Z2801 u114 114)⟩,⟨⟨Z424,Z4018,Z424,Z424⟩,Z1379,(R Z2165 u105 105),Z3211⟩,⟨⟨Z622,Z4088,Z622,Z622⟩,Z1510,Z2346,Z3491⟩,⟨⟨Z873,Z4164,Z873,Z873⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2562 u49 49) u58 58),Z3778⟩⟩,⟨⟨⟨Z189,(R Z3966 u114 114),Z189,Z189⟩,(R u7 Z1127 7),(R u70 Z1947 70),(R Z2885 u64 64)⟩,⟨⟨Z469,Z4036,Z469,Z469⟩,Z1402,Z2237,Z3298⟩,⟨⟨(R u70 Z674 70),Z4105,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1539,Z2381,Z3566⟩,⟨Z952,(R Z1744 u114 114),Z2662,Z3860⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3984,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1193,(R u71 Z1999 71),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z551,(R Z4053 u107 107),Z551,Z551⟩,Z1424,(R Z2270 u107 107),Z3328⟩,⟨⟨(R u71 Z727 71),(R Z4123 u107 107),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1575,Z2416,Z3620⟩,⟨Z998,Z1825,(R Z2699 u114 114),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3932,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1051 u69 69),(R Z1874 u5 5),Z2765⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4006,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1353,(R (R Z2138 u41 41) u58 58),Z3158⟩,⟨⟨Z586,Z4075,Z586,Z586⟩,Z1488,Z2330,Z3390⟩,⟨⟨(R u65 Z824 65),Z4146,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1626,Z2473,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3953,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1095 70),(R u6 Z1918 6),Z2808⟩,⟨⟨Z433,(R Z4022 u107 107),Z433,Z433⟩,Z1384,Z2224,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨⟨(R Z630 u69 69),(R Z4092 u107 107),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1516,Z2358,Z3505⟩,⟨(R Z897 u114 114),Z1699,(R Z2567 u58 58),Z3801⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3972,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1148 71),Z1952,Z2903⟩,⟨⟨Z495,Z4040,Z495,Z495⟩,Z1406,Z2241,Z3307⟩,⟨⟨Z682,Z4110,Z682,Z682⟩,Z1561,Z2385,Z3589⟩,⟨Z975,(R Z1769 u51 51),Z2666,Z3864⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3988,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1204,Z2016,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z555,Z4058,Z555,Z555⟩,(R (R Z1450 u25 25) u61 61),Z2276,Z3337⟩,⟨⟨Z739,(R Z4128 u107 107),Z739,Z739⟩,Z1581,(R Z2430 u107 107),Z3645⟩,⟨Z1002,Z1832,(R (R Z2722 u49 49) u61 61),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3938,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1056 u69 69),Z1881,Z2771⟩,⟨⟨(R u1 Z370 1),Z4010,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1371 u89 89) u123 123),Z2154,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z602 u5 5),Z4079,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1493,Z2334,Z3427⟩,⟨⟨Z847,(R Z4151 u114 114),Z847,Z847⟩,Z1637,Z2482,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3957,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1102 70),(R u6 Z1925 6),Z2859⟩,⟨⟨Z450,Z4028,Z450,Z450⟩,Z1388,Z2228,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨⟨(R u6 Z648 6),Z4097,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1530,Z2362,Z3512⟩,⟨Z929,Z1710,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3823⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3976,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1163,(R u7 Z1968 7),(R Z2909 u119 119)⟩,⟨⟨Z512,Z4045,Z512,Z512⟩,Z1410,Z2261,Z3313⟩,⟨⟨(R u7 Z701 7),Z4114,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1565,Z2389,Z3602⟩,⟨Z981,(R u115 Z1784 115),(R u115 Z2680 115),Z3874⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3992,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1213,Z2028,Z3052⟩,⟨⟨Z562,Z4062,Z562,Z562⟩,Z1462,(R Z2300 u61 61),Z3352⟩,⟨⟨Z755,Z4132,Z755,Z755⟩,Z1604,Z2439,Z3656⟩,⟨Z1019,Z1839,(R (R Z2750 u119 119) u125 125),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3944,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1067 6),Z1889,Z2783⟩,⟨⟨(R u65 Z399 65),Z4014,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1375,(R u122 Z2160 122),(R u122 Z3196 122)⟩,⟨⟨Z613,(R Z4083 u114 114),Z613,Z613⟩,Z1500,Z2341,Z3443⟩,⟨⟨Z858,Z4160,Z858,Z858⟩,(R u1 Z1647 1),Z2486,Z3762⟩⟩,⟨⟨⟨Z162,Z3961,Z162,Z162⟩,(R u7 Z1113 7),(R u70 Z1940 70),Z2875⟩,⟨⟨Z459,Z4032,Z459,Z459⟩,Z1392,Z2233,Z3294⟩,⟨⟨(R u70 Z664 70),Z4101,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1535,Z2368,Z3545⟩,⟨(R u115 Z939 115),Z1721,Z2658,Z3829⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3980,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1181,(R u71 Z1988 71),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z527,Z4049,Z527,Z527⟩,Z1419,Z2266,Z3318⟩,⟨⟨(R u71 Z720 71),Z4119,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1570,Z2395,Z3615⟩,⟨Z987,Z1812,Z2690,Z3878⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3996 u107 107),(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1292 u25 25) u58 58),Z2049,(R u122 Z3091 122)⟩,⟨⟨Z574,Z4066,Z574,Z574⟩,(R Z1478 u125 125),Z2311,Z3375⟩,⟨⟨Z775,Z4137,Z775,Z775⟩,(R Z1611 u64 64),(R Z2456 u64 64),Z3674⟩,⟨Z1034,Z1847,Z2754,(R Z3920 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3929,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1043,Z1860,Z2761⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4001 u114 114),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1316 u89 89),Z2062,Z3096⟩,⟨⟨Z579,Z4072,Z579,Z579⟩,Z1485,(R (R Z2327 u105 105) u125 125),Z3385⟩,⟨⟨Z790,Z4143,Z790,Z790⟩,Z1620,Z2464,Z3713⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3949,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1089 70),(R Z1901 u69 69),(R Z2802 u114 114)⟩,⟨⟨Z427,Z4019,Z427,Z427⟩,Z1380,(R u59 Z2189 59),(R u59 Z3228 59)⟩,⟨⟨Z625,Z4089,Z625,Z625⟩,Z1512,Z2348,Z3498⟩,⟨⟨(R Z894 u114 114),Z4165,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1693,(R (R Z2563 u49 49) u58 58),Z3780⟩⟩,⟨⟨⟨Z190,Z3969,Z190,Z190⟩,(R u71 Z1139 71),(R u70 Z1949 70),Z2896⟩,⟨⟨Z472,Z4037,Z472,Z472⟩,Z1403,Z2238,Z3299⟩,⟨⟨(R u70 Z676 70),(R Z4106 u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1540,Z2382,Z3568⟩,⟨Z972,(R Z1745 u114 114),Z2663,Z3861⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3985,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1194,(R u71 Z2002 71),(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨Z552,Z4054,Z552,Z552⟩,Z1427,(R Z2271 u107 107),Z3331⟩,⟨⟨(R u71 Z729 71),(R Z4124 u107 107),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1576,Z2418,Z3632⟩,⟨Z999,Z1826,Z2700,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3933,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1053 u69 69),(R Z1875 u5 5),Z2766⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4007,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1354,(R (R Z2140 u41 41) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z590,Z4076,Z590,Z590⟩,Z1490,Z2331,Z3410⟩,⟨⟨(R u65 Z830 65),(R Z4148 u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1634,Z2479,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3954,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1097 70),(R u6 Z1920 6),Z2809⟩,⟨⟨Z437,Z4024,Z437,Z437⟩,Z1385,Z2225,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨⟨(R u6 Z635 6),Z4093,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1517,Z2359,Z3508⟩,⟨Z898,Z1701,(R u115 Z2630 115),Z3803⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3973,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1150 71),Z1958,(R Z2906 u119 119)⟩,⟨⟨Z501,(R Z4041 u114 114),Z501,Z501⟩,Z1407,Z2242,Z3308⟩,⟨⟨(R u7 Z688 7),Z4111,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1562,Z2386,Z3591⟩,⟨Z976,(R Z1772 u51 51),Z2667,Z3866⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3989,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1207,Z2019,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z556,Z4059,Z556,Z556⟩,(R (R Z1451 u25 25) u61 61),Z2291,Z3339⟩,⟨⟨Z745,(R Z4129 u107 107),Z745,Z745⟩,Z1585,(R Z2433 u107 107),Z3652⟩,⟨Z1003,Z1833,(R (R Z2725 u49 49) u61 61),Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3940,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1057,Z1883,Z2776⟩,⟨⟨(R u1 Z373 1),Z4011,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1372 u89 89) u123 123),(R u122 Z2155 122),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z609,(R Z4080 u107 107),Z609,Z609⟩,Z1494,Z2335,Z3432⟩,⟨⟨Z849,(R Z4152 u114 114),Z849,Z849⟩,Z1638,Z2483,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3958,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1103 70),Z1926,Z2865⟩,⟨⟨Z451,Z4029,Z451,Z451⟩,Z1389,Z2229,Z3291⟩,⟨⟨(R u6 Z650 6),Z4098,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1531,Z2363,Z3514⟩,⟨(R u115 Z931 115),Z1715,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3825⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3977,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1172,(R u7 Z1974 7),(R Z2910 u119 119)⟩,⟨⟨(R Z522 u107 107),Z4046,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1411,Z2262,Z3314⟩,⟨⟨(R u7 Z706 7),Z4115,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1566,Z2390,Z3609⟩,⟨Z982,(R Z1794 u107 107),(R u115 Z2681 115),Z3875⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3993,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1214,Z2042,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z564,Z4063,Z564,Z564⟩,Z1468,(R (R Z2302 u41 41) u61 61),Z3353⟩,⟨⟨Z758,(R Z4133 u114 114),Z758,Z758⟩,Z1608,Z2442,Z3658⟩,⟨Z1022,Z1841,(R (R Z2751 u113 113) u125 125),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3945,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1069 6),Z1890,Z2787⟩,⟨⟨(R u65 Z405 65),Z4015,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1376,Z2161,(R u122 Z3197 122)⟩,⟨⟨Z616,Z4085,Z616,Z616⟩,Z1506,Z2342,Z3445⟩,⟨⟨Z860,Z4161,Z860,Z860⟩,(R u65 Z1670 65),Z2487,Z3763⟩⟩,⟨⟨⟨Z163,Z3962,Z163,Z163⟩,(R u7 Z1116 7),(R u70 Z1941 70),(R Z2880 u64 64)⟩,⟨⟨Z460,Z4033,Z460,Z460⟩,Z1393,Z2234,Z3295⟩,⟨⟨(R u70 Z667 70),Z4102,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1536,Z2377,Z3546⟩,⟨(R u115 Z942 115),Z1730,Z2659,Z3830⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3981,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1184,(R u71 Z1991 71),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z528,Z4050,Z528,Z528⟩,Z1420,Z2267,Z3319⟩,⟨⟨(R u71 Z721 71),Z4120,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1571,Z2410,Z3616⟩,⟨Z992,Z1820,Z2691,Z3879⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3997,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1293 u25 25) u58 58),Z2054,(R u122 Z3092 122)⟩,⟨⟨Z575,(R Z4067 u107 107),Z575,Z575⟩,(R (R Z1479 u89 89) u125 125),Z2317,Z3376⟩,⟨⟨Z784,Z4138,Z784,Z784⟩,(R Z1612 u64 64),(R Z2458 u64 64),Z3707⟩,⟨Z1035,Z1848,Z2755,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3930,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1045,Z1866,Z2762⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4002 u114 114),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1322,Z2117,Z3097⟩,⟨⟨Z580,Z4073,Z580,Z580⟩,Z1486,(R (R Z2328 u105 105) u125 125),Z3386⟩,⟨⟨(R u1 Z798 1),Z4144,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1621,Z2467,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3950,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1091 70),Z1905,(R Z2804 u114 114)⟩,⟨⟨Z428,Z4020,Z428,Z428⟩,Z1381,(R Z2192 u41 41),(R u59 Z3230 59)⟩,⟨⟨(R Z627 u69 69),Z4090,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1513,Z2356,Z3500⟩,⟨⟨(R Z895 u114 114),Z4166,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1696,(R (R Z2565 u49 49) u58 58),Z3782⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3970,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1142 71),(R u70 Z1950 70),Z2900⟩,⟨⟨Z473,(R Z4038 u107 107),Z473,Z473⟩,Z1404,Z2239,Z3300⟩,⟨⟨(R u70 Z677 70),Z4108,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1559,Z2383,Z3569⟩,⟨Z973,Z1746,Z2664,Z3862⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3986,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1196,(R Z2005 u119 119),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z553,Z4055,Z553,Z553⟩,Z1428,(R Z2272 u107 107),Z3333⟩,⟨⟨(R u71 Z730 71),(R (R Z4125 u107 107) u114 114),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1578,Z2422,Z3642⟩,⟨Z1000,Z1828,Z2703,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3934,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1054 u69 69),Z1879,Z2767⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4008,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1365,(R (R Z2141 u41 41) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z596,Z4077,Z596,Z596⟩,Z1491,Z2332,Z3415⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4149 u114 114),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1635,Z2480,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3955,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1099 70),(R u6 Z1923 6),Z2810⟩,⟨⟨Z440,(R Z4025 u114 114),Z440,Z440⟩,Z1386,Z2226,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u6 Z638 6),Z4094,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1518,Z2360,Z3509⟩,⟨(R Z923 u51 51),Z1705,(R (R (R u115 (R Z2641 u113 113) 115) u119 119) u123 123),Z3806⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3974,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1153 71),(R u7 Z1962 7),(R Z2907 u119 119)⟩,⟨⟨Z503,Z4043,Z503,Z503⟩,Z1408,Z2243,Z3309⟩,⟨⟨(R u7 Z691 7),Z4112,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1563,Z2387,Z3593⟩,⟨Z977,(R u115 Z1775 115),(R u115 Z2678 115),Z3868⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3990,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1210,Z2022,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z557,Z4060,Z557,Z557⟩,(R (R Z1453 u25 25) u61 61),(R (R Z2297 u41 41) u61 61),Z3341⟩,⟨⟨Z749,(R Z4130 u107 107),Z749,Z749⟩,Z1586,(R Z2434 u107 107),Z3653⟩,⟨Z1004,Z1837,(R (R (R Z2747 u113 113) u119 119) u125 125),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3942,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1060 6),Z1884,Z2781⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4012,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R Z1373 u123 123),(R u122 Z2157 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z610,Z4081,Z610,Z610⟩,Z1496,Z2336,Z3433⟩,⟨⟨Z854,Z4158,Z854,Z854⟩,Z1639,Z2484,Z3760⟩⟩,⟨⟨⟨Z141,(R Z3959 u107 107),Z141,Z141⟩,Z1105,(R u70 Z1935 70),Z2869⟩,⟨⟨Z454,Z4030,Z454,Z454⟩,Z1390,Z2230,Z3292⟩,⟨⟨Z656,Z4099,Z656,Z656⟩,Z1533,Z2365,Z3515⟩,⟨(R u115 Z933 115),Z1716,(R (R (R u115 (R Z2646 u113 113) 115) u119 119) u123 123),Z3827⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3978,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1174,(R u7 Z1976 7),Z2911⟩,⟨⟨(R Z525 u107 107),Z4047,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1414,Z2264,Z3316⟩,⟨⟨(R u71 Z714 71),(R Z4116 u114 114),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1567,Z2392,Z3611⟩,⟨Z983,Z1799,(R u115 Z2682 115),Z3876⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3994,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1269,Z2043,(R u122 Z3089 122)⟩,⟨⟨Z566,Z4064,Z566,Z566⟩,(R (R Z1476 u89 89) u125 125),Z2304,Z3372⟩,⟨⟨Z760,Z4135,Z760,Z760⟩,(R Z1609 u64 64),Z2444,Z3661⟩,⟨(R Z1025 u5 5),Z1844,(R (R (R Z2752 u113 113) u119 119) u125 125),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3946,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1074 6),Z1892,Z2788⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4016,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1377,(R u122 Z2162 122),Z3198⟩,⟨⟨Z618,Z4086,Z618,Z618⟩,Z1508,Z2343,Z3456⟩,⟨⟨Z863,Z4162,Z863,Z863⟩,(R u65 Z1673 65),Z2553,Z3775⟩⟩,⟨⟨⟨Z187,Z3963,Z187,Z187⟩,(R u7 Z1120 7),(R u70 Z1944 70),(R Z2881 u64 64)⟩,⟨⟨Z463,Z4034,Z463,Z463⟩,Z1394,Z2235,Z3296⟩,⟨⟨(R u70 Z668 70),(R Z4103 u107 107),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1537,Z2379,Z3563⟩,⟨Z945,(R Z1742 u114 114),Z2660,Z3854⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3982,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1186,(R u71 Z1993 71),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z540,Z4051,Z540,Z540⟩,Z1421,Z2268,Z3320⟩,⟨⟨(R u71 Z723 71),Z4121,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1572,Z2411,Z3617⟩,⟨Z994,Z1822,Z2692,Z3881⟩⟩,⟨⟨⟨Z315,Z3998,Z315,Z315⟩,(R (R Z1294 u25 25) u58 58),Z2059,(R u122 Z3093 122)⟩,⟨⟨Z576,Z4068,Z576,Z576⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2323 u105 105) u125 125),Z3380⟩,⟨⟨Z786,Z4139,Z786,Z786⟩,(R Z1613 u64 64),(R Z2459 u64 64),Z3708⟩,⟨Z1037,Z1850,Z2758,Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
